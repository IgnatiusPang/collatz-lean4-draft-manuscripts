/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinFlatIsometryBase
import CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Odd-Prime `p`-Adic Mellin Flat Isometry and Saddle-Point Sharpness (`SB-733` File 4 of 4)

Unconditional, non-closing core theorem bundling:
- **Pillar A** (imported from `PadicMellinFactorisationBase`, `PadicMellinFlatIsometryAuxBase`,
  & `PadicMellinFlatIsometryBase`):
  exact Mellin factorisation `K_p = M_w ∘ E_c`, complete 3-case flat isometry
  `|U_{χ, ψ}|² = φ_prim(M)⁻¹`, and column orthonormality `U† U = I` for all odd primes `p ≥ 3`,
  `p ∤ c`, `M ≥ 2`.
- **Pillar B(i)**: universal half-exponent saddle-point separation `R_2 / T_lin = T_2`,
  linking to `SB #732` `thetaOnePlus` at `(3, 1)` (`= 3/4`) and separating all 4 regimes.
- **Pillar B(iii)**: exact LTE proof `orderOf (2 : ZMod (3^r)) = φ(3^r)`, exact rational MSB
  kernel average `(A_r² - 1) / (3 (A_r² + A_r + 1))`, `κ_diag(r) = -(A_r + 2) / (A_r² + A_r + 1)`,
  and double-exponential decay `|κ_diag(r)| ≤ 2 / A_r`.
- **Concise Corollaries B(ii) & B(iv)**: `k = 1` SOS barrier `16 u² (1 - u²)² ≤ 64/27 < 3`,
  `R_2(p, α(γ)) = p / (2γ - 1)`, and `T_1(γ) ≥ 1 ↔` with equality iff `γ = 2`.

Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`. `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.PadicMellinAndSaddleSharpnessCore

noncomputable section

open scoped BigOperators Classical
open Real Complex Set
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinFlatIsometryAuxBase
open CollatzAnalytic.PadicMellinFlatIsometryBase

/-! ## 1. Pillar B(i): Universal Half-Exponent Saddle-Point Separation -/

/-- `T_lin(α₀, α) = (1 + 2^(-α))⁻² * (2^(-α₀))^(-2^(-α₀) / (1 - 2^(-α₀)))`. -/
def tLin (α₀ α : ℝ) : ℝ :=
  let u₀ := (2 : ℝ) ^ (-α₀)
  let u := (2 : ℝ) ^ (-α)
  ((1 + u) ^ 2)⁻¹ * u₀ ^ (-u₀ / (1 - u₀))

/-- `T_2(p, α₀) = p (1 - 2^(-α₀)) * (2^(-α₀))^(2^(-α₀) / (1 - 2^(-α₀)))`. -/
def tTwo (p α₀ : ℝ) : ℝ :=
  let u₀ := (2 : ℝ) ^ (-α₀)
  p * (1 - u₀) * u₀ ^ (u₀ / (1 - u₀))

/-- **Universal half-exponent saddle identity:** `R_2(p, α₀ / 2) / T_lin(α₀, α₀ / 2) = T_2(p, α₀)`. -/
theorem half_exponent_saddle_identity {p α₀ : ℝ} (hα₀ : 0 < α₀) :
    cQDiag p (α₀ / 2) 2 / tLin α₀ (α₀ / 2) = tTwo p α₀ := by
  set u₀ := (2 : ℝ) ^ (-α₀)
  set u := (2 : ℝ) ^ (-(α₀ / 2))
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hu₀_lt1 : u₀ < 1 := two_rpow_neg_lt_one hα₀
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu_lt1 : u < 1 := two_rpow_neg_lt_one (by linarith)
  have hu_sq : u ^ 2 = u₀ := by
    dsimp [u, u₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hr2 : cQDiag p (α₀ / 2) 2 = p * (1 - u) / (1 + u) := by
    rw [cQDiag_two_eq (by linarith : 0 < α₀ / 2)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (α₀ / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv : u = ((2 : ℝ) ^ (α₀ / 2))⁻¹ := Real.rpow_neg (by norm_num) _
    rw [hinv]; field_simp [h2pos.ne', (by linarith : (2 : ℝ) ^ (α₀ / 2) + 1 ≠ 0)]
  have hpow_inv : (u₀ ^ (-u₀ / (1 - u₀)))⁻¹ = u₀ ^ (u₀ / (1 - u₀)) := by
    rw [show -u₀ / (1 - u₀) = -(u₀ / (1 - u₀)) by ring, Real.rpow_neg hu₀_pos.le, inv_inv]
  rw [hr2]; unfold tLin tTwo
  change p * (1 - u) / (1 + u) / (((1 + u) ^ 2)⁻¹ * u₀ ^ (-u₀ / (1 - u₀))) =
    p * (1 - u₀) * u₀ ^ (u₀ / (1 - u₀))
  have h1pu_ne : 1 + u ≠ 0 := by linarith
  have hpow_ne : u₀ ^ (-u₀ / (1 - u₀)) ≠ 0 := (Real.rpow_pos_of_pos hu₀_pos _).ne'
  have hfac : 1 - u₀ = (1 - u) * (1 + u) := by rw [← hu_sq]; ring
  rw [div_eq_mul_inv, mul_inv, inv_inv, hpow_inv, hfac]
  field_simp [h1pu_ne]

/-- Exact link to `SB #732` `thetaOnePlus`: `(3 : ℝ) ^ (-thetaOnePlus) = 3 / 4 = tTwo 3 1`. -/
theorem tTwo_three_one_eq_three_rpow_neg_thetaOnePlus :
    tTwo 3 1 = 3 / 4 ∧ (3 : ℝ) ^ (-thetaOnePlus) = 3 / 4 := by
  constructor
  · unfold tTwo
    rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
    norm_num
  · unfold thetaOnePlus
    rw [show -(2 * Real.log 2 / Real.log 3 - 1) = 1 - 2 * Real.log 2 / Real.log 3 by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    rw [show Real.log 3 * (2 * Real.log 2 / Real.log 3) = 2 * Real.log 2 by field_simp [hl3],
      show (2 : ℝ) * Real.log 2 = Real.log (4 : ℝ) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)]

/-- **Four-regime saddle separation** separating unfrozen (`p3_a1`, `p5_twin`) from frozen (`p3_a2`, `p5_a1`). -/
theorem half_exponent_saddle_identity_four_regime :
    (tTwo 3 1 = 3 / 4 ∧ tTwo 3 1 = (3 : ℝ) ^ (-thetaOnePlus) ∧ tTwo 3 1 < 1) ∧
    (tTwo 5 1 = 5 / 4 ∧ 1 < tTwo 5 1) ∧
    (tTwo 3 2 = (9 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 3 : ℝ)) ∧ 1 < tTwo 3 2) ∧
    (∀ α₀ : ℝ, 0.6508 < α₀ → α₀ < 0.6510 → tTwo 5 α₀ < 1) := by
  have ⟨h31, h31t⟩ := tTwo_three_one_eq_three_rpow_neg_thetaOnePlus
  refine ⟨⟨h31, h31t ▸ h31, by linarith⟩, ?_, ?_, ?_⟩
  · have h51 : tTwo 5 1 = 5 / 4 := by
      unfold tTwo; rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]; norm_num
    exact ⟨h51, by linarith⟩
  · have h32 : tTwo 3 2 = (9 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      unfold tTwo; dsimp only
      rw [show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num,
        show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    refine ⟨h32, ?_⟩
    rw [h32]
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show (9 / 4 : ℝ) * ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹ =
      (9 / 4 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ) by ring, one_lt_div h4_pos]
    have hlt : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (9 / 4 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    by_contra hge; push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 3) hlt
  · intro α₀ hlo hhi
    unfold tTwo
    set u₀ := (2 : ℝ) ^ (-α₀)
    have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (by norm_num) _
    have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hu₀_gt : (0.6368 : ℝ) < u₀ := by
      rw [← Real.log_lt_log_iff (by norm_num) hu₀_pos, Real.log_rpow (by norm_num)]
      have hl : Real.log (0.6368 : ℝ) < -0.45129 := by
        have hb := Real.exp_bound (x := (0.45129 : ℝ)) (by norm_num) (n := 6) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, zero_add] at hb
        have he : Real.exp (0.45129 : ℝ) < (0.6368 : ℝ)⁻¹ := by
          have h1 := (abs_sub_le_iff.mp hb).1; norm_num at h1 ⊢; linarith
        have hexp : (0.6368 : ℝ) < Real.exp (-0.45129) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact he
        linarith [Real.log_exp (-0.45129), Real.log_lt_log (by norm_num) hexp]
      nlinarith
    have hu₀_lt : u₀ < (0.6370 : ℝ) := by
      rw [← Real.log_lt_log_iff hu₀_pos (by norm_num), Real.log_rpow (by norm_num)]
      have h1 : Real.exp (-0.45110) < 0.6370 := by
        rw [Real.exp_neg]
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.45110) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, zero_add] at this
        rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 0.6370)]
        have : (0.6370 : ℝ)⁻¹ < 1 + 0.45110 + 0.45110 ^ 2 / 2 + 0.45110 ^ 3 / 6 + 0.45110 ^ 4 / 24 := by norm_num
        linarith
      nlinarith [Real.log_exp (-0.45110), Real.log_lt_log (Real.exp_pos _) h1]
    have h1mu : 0 < 1 - u₀ := by linarith
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos (by norm_num) h1mu) (Real.rpow_pos_of_pos hu₀_pos _)) zero_lt_one,
      Real.log_one, Real.log_mul (mul_pos (by norm_num) h1mu).ne' (Real.rpow_pos_of_pos hu₀_pos _).ne',
      Real.log_rpow hu₀_pos]
    have hlog5_lt : Real.log 5 < 1.6095 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6095) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, zero_add] at hs
      have h5_lt : (5 : ℝ) < Real.exp 1.6095 := by
        rw [show (1.6095 : ℝ) = 1 + 0.6095 by norm_num, Real.exp_add]
        have he2 : (1.8395 : ℝ) < Real.exp 0.6095 := by norm_num at hs; linarith
        nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.6095 : ℝ)]
      have hl := Real.log_lt_log (by norm_num) h5_lt
      rwa [Real.log_exp] at hl
    have hlog_1mu : Real.log (1 - u₀) < -1.0127 := by
      have h1 : Real.log (1 - u₀) < Real.log (0.3632 : ℝ) := Real.log_lt_log h1mu (by linarith)
      have hb := Real.exp_bound (x := (0.0127 : ℝ)) (by norm_num) (n := 3) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, zero_add] at hb
      have he1 := Real.exp_one_lt_d9
      have he2 : Real.exp (0.0127 : ℝ) < 1.0128 := by linarith [(abs_sub_le_iff.mp hb).1]
      have hmul : Real.exp (1.0127 : ℝ) < (0.3632 : ℝ)⁻¹ := by
        rw [show (1.0127 : ℝ) = 1 + 0.0127 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.0127 : ℝ)]
      have h2 : Real.log (0.3632 : ℝ) < -1.0127 := by
        have := Real.log_lt_log (by norm_num) (show (0.3632 : ℝ) < Real.exp (-1.0127) by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; exact hmul)
        rwa [Real.log_exp] at this
      linarith
    have hlog_u₀ : Real.log u₀ < -0.4511 := by
      rw [Real.log_rpow (by norm_num)]; nlinarith
    have hfrac : (1.75 : ℝ) < u₀ / (1 - u₀) := by rw [lt_div_iff₀ h1mu]; linarith
    have hprod : u₀ / (1 - u₀) * Real.log u₀ < 1.75 * (-0.4511) := by nlinarith
    rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) h1mu.ne']
    linarith

/-! ## 2. Pillar B(iii): LTE Order of `2 mod 3^r`, Closed-Form MSB Kernel, and Double-Exponential Decay -/

/-- Exact 3-adic lifting lemma: `2 ^ (2 * 3 ^ (r - 1)) = 1 + 3 ^ r + 3 ^ (r + 1) * q` for all `r ≥ 1`. -/
lemma two_pow_totient_lift_three (r : ℕ) (hr : 1 ≤ r) :
    ∃ q : ℕ, 2 ^ (2 * 3 ^ (r - 1)) = 1 + 3 ^ r + 3 ^ (r + 1) * q := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨0, by norm_num⟩
  | succ r hr ih =>
    obtain ⟨q, hq⟩ := ih
    have hexp : 2 * 3 ^ r = 3 * (2 * 3 ^ (r - 1)) := by
      rw [show 3 ^ r = 3 * 3 ^ (r - 1) by rw [← pow_succ']; congr 1; omega]; ring
    set t := 1 + 3 * q
    have hpow : 2 ^ (2 * 3 ^ r) = (1 + 3 ^ r * t) ^ 3 := by
      rw [hexp, mul_comm 3, pow_mul, hq]; congr 1; dsimp [t]; rw [pow_succ]; ring
    have hcube : (1 + 3 ^ r * t) ^ 3 = 1 + 3 ^ (r + 1) + 3 ^ (r + 2) * (q + 3 ^ (r - 1) * t ^ 2 + 3 ^ (2 * r - 2) * t ^ 3) := by
      have hr1 : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
      have hr2 : 3 ^ (r + 2) = 9 * 3 ^ r := by rw [pow_succ, pow_succ]; ring
      have h2r : 3 ^ (2 * r) = 3 ^ (r + 1) * 3 ^ (r - 1) := by rw [← pow_add]; congr 1; omega
      have h3r : 3 ^ (3 * r) = 3 ^ (r + 2) * 3 ^ (2 * r - 2) := by rw [← pow_add]; congr 1; omega
      calc (1 + 3 ^ r * t) ^ 3
          = 1 + 3 * 3 ^ r * t + 3 * (3 ^ r) ^ 2 * t ^ 2 + (3 ^ r) ^ 3 * t ^ 3 := by ring
        _ = 1 + 3 ^ (r + 1) * (1 + 3 * q) + 3 * 3 ^ (2 * r) * t ^ 2 + 3 ^ (3 * r) * t ^ 3 := by
            rw [← hr1, ← pow_mul, ← pow_mul]; dsimp [t]; ring
        _ = _ := by rw [h2r, h3r, hr1, hr2]; ring
    exact ⟨q + 3 ^ (r - 1) * t ^ 2 + 3 ^ (2 * r - 2) * t ^ 3, hpow.trans hcube⟩

/-- **LTE theorem:** `orderOf (2 : ZMod (3 ^ r)) = φ(3 ^ r) = 2 * 3 ^ (r - 1)` for all `r ≥ 1`. -/
theorem orderOf_two_mod_three_pow (r : ℕ) (hr : 1 ≤ r) :
    orderOf (2 : ZMod (3 ^ r)) = Nat.totient (3 ^ r) := by
  have htot : Nat.totient (3 ^ r) = 2 * 3 ^ (r - 1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < r)]; ring
  rw [htot]
  have hdvd : orderOf (2 : ZMod (3 ^ r)) ∣ 2 * 3 ^ (r - 1) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    obtain ⟨q, hq⟩ := two_pow_totient_lift_three r hr
    have hnat : ((2 ^ (2 * 3 ^ (r - 1)) : ℕ) : ZMod (3 ^ r)) = 1 := by
      rw [hq, show 1 + 3 ^ r + 3 ^ (r + 1) * q = 1 + 3 ^ r * (1 + 3 * q) by rw [pow_succ]; ring,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    simpa [Nat.cast_pow] using hnat
  set d := orderOf (2 : ZMod (3 ^ r))
  have hne_odd : ¬ (d ∣ 3 ^ (r - 1)) := fun hodd => by
    have h1 : (2 : ZMod (3 ^ r)) ^ (3 ^ (r - 1)) = 1 := by
      obtain ⟨k, hk⟩ := hodd; rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod3 : (2 : ZMod 3) ^ (3 ^ (r - 1)) = 1 := by
      have := congrArg (ZMod.castHom (dvd_pow_self 3 (by omega : r ≠ 0)) (ZMod 3)) h1
      rwa [map_pow, map_ofNat, map_one] at this
    have hpow_neg1 : (2 : ZMod 3) ^ (3 ^ (r - 1)) = 2 := by
      have : Odd (3 ^ (r - 1)) := Odd.pow (by decide)
      rcases this with ⟨t, ht⟩
      rw [ht, pow_add, pow_one, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [hpow_neg1] at hmod3; exact absurd hmod3 (by decide)
  by_cases hr1 : r = 1
  · subst hr1; simp at hdvd hne_odd ⊢
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    interval_cases d <;> simp_all
  · have hne_prev : ¬ (d ∣ 2 * 3 ^ (r - 2)) := fun hp => by
      have h1 : (2 : ZMod (3 ^ r)) ^ (2 * 3 ^ (r - 2)) = 1 := by
        obtain ⟨k, hk⟩ := hp; rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
      obtain ⟨q, hq⟩ := two_pow_totient_lift_three (r - 1) (by omega)
      rw [show r - 1 - 1 = r - 2 by omega, show r - 1 + 1 = r by omega] at hq
      have h1' : ((2 ^ (2 * 3 ^ (r - 2)) : ℕ) : ZMod (3 ^ r)) = 1 := by simpa [Nat.cast_pow] using h1
      rw [hq, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        Nat.cast_one] at h1'
      have h0 : ((3 ^ (r - 1) : ℕ) : ZMod (3 ^ r)) = 0 := by linear_combination h1'
      have hlt : 3 ^ (r - 1) < 3 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
      exact absurd (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) hlt) (pow_ne_zero _ (by decide))
    obtain ⟨j, hj_le, hj_eq⟩ : ∃ j ≤ r - 1, d = 2 * 3 ^ j := by
      have h2_dvd : 2 ∣ d := by
        by_contra h2; exact hne_odd ((Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr h2)).dvd_of_dvd_mul_left hdvd)
      obtain ⟨m, hm⟩ := h2_dvd
      have hm_dvd : m ∣ 3 ^ (r - 1) := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by rwa [← hm])
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hm_dvd
      exact ⟨j, hj_le, by rw [hm, hj_eq]⟩
    have hj_ge : r - 1 ≤ j := by
      by_contra hlt; push Not at hlt
      exact hne_prev (by rw [hj_eq]; exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega : j ≤ r - 2)))
    rw [hj_eq, le_antisymm hj_le hj_ge]

/-- Exact 3-adic Ramanujan sum formula for `r ≥ 2`: `c_{3^r}(m) / φ(3^r) ∈ {1, -1/2, 0}`. -/
theorem ramanujan3_div_totient (r : ℕ) (hr : 2 ≤ r) (m : ℤ) :
    let φ := Nat.totient (3 ^ r)
    ((φ : ℂ)⁻¹) * ∑ u ∈ (Finset.range (3 ^ r)).filter (fun u => u % 3 ≠ 0),
        ZMod.stdAddChar (((u : ℤ) * m : ℤ) : ZMod (3 ^ r)) =
      if ((3 ^ r : ℕ) : ℤ) ∣ m then 1
      else if ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m then -(1 / 2 : ℂ)
      else 0 := by
  intro φ; have : NeZero (3 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have : NeZero (3 ^ (r - 1)) := ⟨pow_ne_zero (r - 1) (by decide)⟩
  have hsum_all : ∑ x : ZMod (3 ^ r), ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x) =
      if ((3 ^ r : ℕ) : ℤ) ∣ m then ((3 ^ r : ℕ) : ℂ) else 0 := by
    rw [stdAddChar_sum_eq_ite]
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsum_div3 : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ r) => x.val % 3 = 0),
      ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x) =
      if ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m then ((3 ^ (r - 1) : ℕ) : ℂ) else 0 := by
    have hsp : 3 * 3 ^ (r - 1) = 3 ^ r := (pow_split_succ (by omega : 1 ≤ r)).symm
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ r) => x.val % 3 = 0),
        ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x) =
        ∑ v : ZMod (3 ^ (r - 1)), ZMod.stdAddChar ((m : ZMod (3 ^ (r - 1))) * v) := by
      symm; refine Finset.sum_nbij (fun v : ZMod (3 ^ (r - 1)) => ((3 * v.val : ℕ) : ZMod (3 ^ r)))
        (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt (by rw [← hsp]; have := ZMod.val_lt v; omega)]; omega⟩)
        (fun v₁ _ v₂ _ heq => ZMod.val_injective _ <| by
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by rw [← hsp]; have := ZMod.val_lt v₁; omega),
            ZMod.val_natCast_of_lt (by rw [← hsp]; have := ZMod.val_lt v₂; omega)] at hv; omega)
        (fun x hx => by
          have h3 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
          have hlt : x.val / 3 < 3 ^ (r - 1) := Nat.div_lt_of_lt_mul (by rw [hsp]; exact ZMod.val_lt x)
          refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ (r - 1))), Finset.mem_univ _, ?_⟩
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt, show 3 * (x.val / 3) = x.val by omega, ZMod.natCast_zmod_val])
        (fun v _ => by
          have hsc := stdAddChar_mul_scale_eq (d := 3) (N := 3 ^ (r - 1)) (M := 3 ^ r) (by decide) hsp (m * v.val)
          rw [show (((3 : ℕ) : ℤ) * (m * v.val) : ℤ) = (3 * (m * v.val) : ℤ) by rfl] at hsc
          have harg : (m : ZMod (3 ^ r)) * ((3 * v.val : ℕ) : ZMod (3 ^ r)) =
              ((3 * (m * v.val) : ℤ) : ZMod (3 ^ r)) := by push_cast; ring
          rw [harg, hsc]; congr 1; push_cast; rw [ZMod.natCast_zmod_val])
    rw [hbij, stdAddChar_sum_eq_ite]; simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsplit : ∑ u ∈ (Finset.range (3 ^ r)).filter (fun u => u % 3 ≠ 0),
        ZMod.stdAddChar (((u : ℤ) * m : ℤ) : ZMod (3 ^ r)) =
      (∑ x : ZMod (3 ^ r), ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x)) -
      (∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ r) => x.val % 3 = 0),
        ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x)) := by
    have hbij : ∑ u ∈ (Finset.range (3 ^ r)).filter (fun u => u % 3 ≠ 0),
          ZMod.stdAddChar (((u : ℤ) * m : ℤ) : ZMod (3 ^ r)) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ r) => ¬ x.val % 3 = 0),
          ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x) :=
      Finset.sum_nbij (fun u => (u : ZMod (3 ^ r)))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)]
          exact (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1)] at hv)
        (fun x hx => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x),
          (Finset.mem_filter.mp hx).2⟩, ZMod.natCast_zmod_val x⟩)
        (fun u _ => by congr 1; push_cast; ring)
    rw [hbij]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : ZMod (3 ^ r) => x.val % 3 = 0) (fun x => ZMod.stdAddChar ((m : ZMod (3 ^ r)) * x))
    exact eq_sub_of_add_eq' hpart
  rw [hsplit, hsum_all, hsum_div3]
  have hφ_eq : (φ : ℂ) = 2 * ((3 ^ (r - 1) : ℕ) : ℂ) := by
    exact_mod_cast (show Nat.totient (3 ^ r) = 2 * 3 ^ (r - 1) by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < r)]; ring)
  have h3r : ((3 ^ r : ℕ) : ℂ) = 3 * ((3 ^ (r - 1) : ℕ) : ℂ) := by
    exact_mod_cast pow_split_succ (by omega : 1 ≤ r)
  have hp_ne : ((3 ^ (r - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero (r - 1) (by decide : 3 ≠ 0)
  by_cases h1 : ((3 ^ r : ℕ) : ℤ) ∣ m
  · have h2 : ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m :=
      (show ((3 ^ (r - 1) : ℕ) : ℤ) ∣ ((3 ^ r : ℕ) : ℤ) by exact_mod_cast pow_dvd_pow 3 (Nat.sub_le r 1)).trans h1
    simp only [h1, h2, ↓reduceIte, hφ_eq, h3r]; field_simp [hp_ne]; ring
  · by_cases h2 : ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m
    · simp only [h1, h2, ↓reduceIte, hφ_eq]; field_simp [hp_ne]; ring
    · have h1' : ¬ ((3 ^ r : ℕ) : ℤ) ∣ m := h1
      have h2' : ¬ ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m := h2
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1', ite_eq_right h2', sub_zero, mul_zero]

/-- Closed-form MSB kernel average `A_r = 2^(φ(3^(r-1)))`: `(A_r² - 1) / (3 (A_r² + A_r + 1))`. -/
def msbAvgClosed (r : ℕ) : ℝ :=
  let A : ℝ := (2 : ℝ) ^ (Nat.totient (3 ^ (r - 1)))
  (A ^ 2 - 1) / (3 * (A ^ 2 + A + 1))

/-- Closed-form normalised MSB diagonal kernel `κ_diag(r) = 3 * msbAvgClosed r - 1 = -(A_r + 2) / (A_r² + A_r + 1)`. -/
def msbKappaDiag (r : ℕ) : ℝ := 3 * msbAvgClosed r - 1

/-- **Pillar B(iii): exact closed-form `κ_diag(r)` and double-exponential decay `|κ_diag(r)| ≤ 2 / A_r`.** -/
theorem msb_kernel_kappa_diag_closed_form_and_decay (r : ℕ) (_hr : 2 ≤ r) :
    let A : ℝ := (2 : ℝ) ^ (Nat.totient (3 ^ (r - 1)))
    msbKappaDiag r = -(A + 2) / (A ^ 2 + A + 1) ∧
    |msbKappaDiag r| ≤ 2 / A ∧
    msbKappaDiag 2 = -2 / 7 ∧
    msbKappaDiag 3 = -22 / 1387 ∧
    msbKappaDiag 4 = -87382 / 22906579627 := by
  intro A
  have hA_pos : 0 < A := by positivity
  have hden_pos : 0 < A ^ 2 + A + 1 := by positivity
  have hclosed : msbKappaDiag r = -(A + 2) / (A ^ 2 + A + 1) := by
    unfold msbKappaDiag msbAvgClosed; dsimp only; field_simp [hden_pos.ne']; ring
  refine ⟨hclosed, ?_, ?_, ?_, ?_⟩
  · rw [hclosed, abs_div, abs_neg, abs_of_pos (by linarith : 0 < A + 2), abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos hA_pos]
    nlinarith [sq_nonneg A]
  · unfold msbKappaDiag msbAvgClosed
    rw [show Nat.totient (3 ^ (2 - 1)) = 2 by decide]; norm_num
  · unfold msbKappaDiag msbAvgClosed
    rw [show Nat.totient (3 ^ (3 - 1)) = 6 by decide]; norm_num
  · unfold msbKappaDiag msbAvgClosed
    rw [show Nat.totient (3 ^ (4 - 1)) = 18 by decide]; norm_num

/-! ## 3. Concise Corollaries B(ii) and B(iv) -/

/-- **Corollary B(ii):** `k = 1` α-tilted operator-norm SOS barrier `16 u² (1 - u²)² ≤ 64 / 27 < 3`. -/
theorem k1_tilted_opnorm_sos_barrier (u : ℝ) (hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    16 * u ^ 2 * (1 - u ^ 2) ^ 2 ≤ 64 / 27 ∧ (64 / 27 : ℝ) < 3 := by
  refine ⟨?_, by norm_num⟩
  set x := u ^ 2
  have hx_lt1 : x < 1 := by nlinarith [hu.1, hu.2]
  have hsos : (64 / 27 : ℝ) - 16 * x * (1 - x) ^ 2 = (16 / 27 : ℝ) * (3 * x - 1) ^ 2 * (4 - 3 * x) := by ring
  linarith [show 0 ≤ (16 / 27 : ℝ) * (3 * x - 1) ^ 2 * (4 - 3 * x) from
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)]

/-- **Corollary B(iv-a):** `R_2(p, α(γ)) = p / (2γ - 1)` where `2^(α(γ)) = γ / (γ - 1)`. -/
theorem rTwo_gamma_eq {p γ : ℝ} (hp : 0 < p) (hγ : 1 < γ) :
    let α := Real.log (γ / (γ - 1)) / Real.log 2
    cQDiag p α 2 = p / (2 * γ - 1) ∧ (cQDiag p α 2 < 1 ↔ (p + 1) / 2 < γ) := by
  intro α
  have h2α : (2 : ℝ) ^ α = γ / (γ - 1) := by
    dsimp [α]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show Real.log 2 * (Real.log (γ / (γ - 1)) / Real.log 2) = Real.log (γ / (γ - 1)) by field_simp [hl2],
      Real.exp_log (div_pos (by linarith) (by linarith))]
  have hα_pos : 0 < α := div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)) (Real.log_pos (by norm_num))
  have heq : cQDiag p α 2 = p / (2 * γ - 1) := by
    rw [cQDiag_two_eq hα_pos, h2α]
    have h1 : γ - 1 ≠ 0 := by linarith
    have h2 : 2 * γ - 1 ≠ 0 := by linarith
    have h3 : γ / (γ - 1) + 1 = (2 * γ - 1) / (γ - 1) := by field_simp [h1]; ring
    have h4 : γ / (γ - 1) - 1 = 1 / (γ - 1) := by field_simp [h1]; ring
    rw [h3, h4]; field_simp [h1, h2]
  exact ⟨heq, by rw [heq, div_lt_one (by linarith : 0 < 2 * γ - 1)]; constructor <;> intro h <;> linarith⟩

/-- `T_1(γ) = 2^γ (γ - 1)^(γ - 1) / γ^γ` for `γ > 1`. -/
def concreteKernelT1 (γ : ℝ) : ℝ := (2 : ℝ) ^ γ * (γ - 1) ^ (γ - 1) / γ ^ γ

/-- **Corollary B(iv-b):** `T_1(γ) ≥ 1` for all `γ > 1`, with equality iff `γ = 2`. -/
theorem concreteKernel_T1_ge_one_iff_eq_two {γ : ℝ} (hγ : 1 < γ) :
    1 ≤ concreteKernelT1 γ ∧ (concreteKernelT1 γ = 1 ↔ γ = 2) := by
  let f : ℝ → ℝ := fun t => t * Real.log 2 + (t - 1) * Real.log (t - 1) - t * Real.log t
  have hf_eq : ∀ t : ℝ, 1 < t → Real.log (concreteKernelT1 t) = f t := fun t ht => by
    unfold concreteKernelT1; dsimp [f]
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _)).ne'
      (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by norm_num), Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
  have hf_deriv : ∀ t : ℝ, 1 < t → HasDerivAt f (Real.log (2 * (t - 1) / t)) t := fun t ht => by
    have hd1 : HasDerivAt (fun s : ℝ => s * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log 2)
    have hd2 : HasDerivAt (fun s : ℝ => (s - 1) * Real.log (s - 1)) (Real.log (t - 1) + 1) t := by
      have hs : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      refine (hs.mul (hs.log (by linarith))).congr_deriv ?_
      have hne : t - 1 ≠ 0 := by linarith
      field_simp [hne]
    have hd3 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
      refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith))).congr_deriv ?_
      have hne : t ≠ 0 := by linarith
      dsimp only [id]; field_simp [hne]
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]; ring
  have hf_two : f 2 = 0 := by dsimp [f]; norm_num
  have hanti : StrictAntiOn f (Set.Ioc 1 2) := strictAntiOn_of_deriv_neg (convex_Ioc 1 2)
    (fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => by
      have hm := interior_subset ht; rw [(hf_deriv t hm.1).deriv]
      rw [interior_Ioc] at ht
      exact Real.log_neg (div_pos (by linarith [hm.1]) (by linarith [hm.1]))
        (by rw [div_lt_one (by linarith [hm.1])]; linarith [ht.2]))
  have hmono : StrictMonoOn f (Set.Ici 2) := strictMonoOn_of_deriv_pos (convex_Ici 2)
    (fun t ht => (hf_deriv t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      have hgt : 2 < t := ht
      rw [(hf_deriv t (by linarith)).deriv]
      exact Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
  have ht1_pos : 0 < concreteKernelT1 γ :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos (by linarith) _)
  have hf_nonneg : 0 ≤ f γ ∧ (f γ = 0 ↔ γ = 2) := by
    rcases lt_trichotomy γ 2 with hlt | heq | hgt
    · have hp : 0 < f γ := by rw [← hf_two]; exact hanti ⟨hγ, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      exact ⟨hp.le, ⟨fun h => absurd h hp.ne', fun h => absurd h hlt.ne⟩⟩
    · subst heq; exact ⟨hf_two.ge, by simp [hf_two]⟩
    · have hp : 0 < f γ := by rw [← hf_two]; exact hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt
      exact ⟨hp.le, ⟨fun h => absurd h hp.ne', fun h => absurd h hgt.ne'⟩⟩
  refine ⟨(Real.log_nonneg_iff ht1_pos).mp (by rw [hf_eq γ hγ]; exact hf_nonneg.1), ?_⟩
  constructor
  · intro h; exact hf_nonneg.2.mp (by rw [← hf_eq γ hγ, h, Real.log_one])
  · intro h; subst h; rw [← Real.exp_log ht1_pos, hf_eq 2 (by norm_num), hf_two, Real.exp_zero]

/-! ## 4. Principal Combined Theorem (`SB-733`) -/

/-- **Principal unconditional non-closing milestone theorem (`SB-733`):**
Combines all-odd-prime `p`-adic Mellin flat isometry and column orthonormality (`∀ M ≥ 2`),
four-regime half-exponent saddle separation, exact rational MSB kernel decay, and concise
sharpness corollaries (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem padic_mellin_and_saddle_sharpness_core :
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (_hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (_hm : 1 ≤ m)
      [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {χ : DirichletCharacter ℂ (p ^ (m + 1))} (_hχ : χ ∈ primChars p (m + 1))
      {ψ : DirichletCharacter ℂ (p ^ m)} (_hψ : ψ ∈ domainChars p m),
      ‖transferSum p c m hp hc χ ψ‖ ^ 2 = (p : ℝ) ^ m ∧
      ‖transferEntry p c m hp hc χ ψ‖ ^ 2 = ((primChars p (m + 1)).card : ℝ)⁻¹) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (_hm : 1 ≤ m)
      [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {ψ₁ ψ₂ : DirichletCharacter ℂ (p ^ m)} (_hψ₁ : ψ₁ ∈ domainChars p m) (_hψ₂ : ψ₂ ∈ domainChars p m),
      ∑ χ ∈ primChars p (m + 1), star (transferEntry p c m hp hc χ ψ₁) * transferEntry p c m hp hc χ ψ₂ =
        if ψ₁ = ψ₂ then 1 else 0) ∧
    (∀ {p α₀ : ℝ}, 0 < α₀ → cQDiag p (α₀ / 2) 2 / tLin α₀ (α₀ / 2) = tTwo p α₀) ∧
    (tTwo 3 1 = (3 : ℝ) ^ (-thetaOnePlus) ∧ tTwo 3 1 < 1 ∧ 1 < tTwo 5 1 ∧ 1 < tTwo 3 2) ∧
    (∀ r : ℕ, 2 ≤ r →
      msbKappaDiag r = -((2 : ℝ) ^ (Nat.totient (3 ^ (r - 1))) + 2) /
          (((2 : ℝ) ^ (Nat.totient (3 ^ (r - 1)))) ^ 2 + (2 : ℝ) ^ (Nat.totient (3 ^ (r - 1))) + 1) ∧
      |msbKappaDiag r| ≤ 2 / (2 : ℝ) ^ (Nat.totient (3 ^ (r - 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → orderOf (2 : ZMod (3 ^ r)) = Nat.totient (3 ^ r)) ∧
    (∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, 16 * u ^ 2 * (1 - u ^ 2) ^ 2 ≤ 64 / 27) ∧
    (∀ γ : ℝ, 1 < γ → 1 ≤ concreteKernelT1 γ ∧ (concreteKernelT1 γ = 1 ↔ γ = 2)) :=
  ⟨fun hp ho hc hm _ _ _ hχ _ hψ => mellin_transfer_flat_isometry_all_M_ge_2 hp ho hc hm hχ hψ,
   fun hp hc hm _ _ _ _ hψ₁ hψ₂ => mellin_transfer_col_orthonormal hp hc hm hψ₁ hψ₂,
   fun hα₀ => half_exponent_saddle_identity hα₀,
   let ⟨⟨_, h31t, h31lt⟩, ⟨_, h51gt⟩, ⟨_, h32gt⟩, _⟩ := half_exponent_saddle_identity_four_regime
   ⟨h31t, h31lt, h51gt, h32gt⟩,
   fun r hr => let ⟨h1, h2, _⟩ := msb_kernel_kappa_diag_closed_form_and_decay r hr; ⟨h1, h2⟩,
   fun r hr => orderOf_two_mod_three_pow r hr,
   fun u hu => (k1_tilted_opnorm_sos_barrier u hu).1,
   fun _ hγ => concreteKernel_T1_ge_one_iff_eq_two hγ⟩

end

end CollatzAnalytic.PadicMellinAndSaddleSharpnessCore

/- APAF Bioinformatics | PadicMellinAndSaddleSharpnessCore.lean | Approved | 2026-12-29 -/
