/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.UniformIntegrable
import CollatzAnalytic.KrasikovThreeAdicHaarSpaceBase

/-!
# Kirchhoff Martingale Convergence & Small-Ball Vanishing on `ℤ_3^×` (`#650` Base 3b)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) ergodic theorems on `(Ω3, μ3)`:

1. `kirchhoffOp_pos_one_mul2_le_two_mul` & `kirchhoffWeight_mul2_le_two_mul`:
   `(1 / 2) * h_r^{(c)}(2y) ≤ h_r^{(c)}(y)` for all `3 ∤ c`, `r ≥ 1`, `y : ℕ`.
2. `martingale_kirchhoffProcess` & `uniformIntegrable_kirchhoffProcess`:
   `H c n ω = h_{n+1}^{(c)}(digitProj (n + 1) ω)` is a uniformly integrable positive martingale
   via `kirchhoffWeightParam_fibreAvg` and `#624`'s uniform `L^{3/2}` bound.
3. `p3_kirchhoffWeight_small_ball_vanishing`:
   By `×2`-ergodicity of `μ3` (`ergodic_mul2Omega3`), `0 < H_∞` a.e., yielding uniform
   small-ball vanishing for `normalizedSyracuseDensity 3 c 1 M`.
-/

namespace CollatzAnalytic.KrasikovThreeAdicHaarErgodicBase

noncomputable section

open scoped BigOperators Classical ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Real Topology
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovThreeAdicHaarSpaceBase

/-! ## 1. Exact Doubling Inequality `h_r^{(c)}(2y) ≤ 2 h_r^{(c)}(y)` for All `3 ∤ c` -/

private lemma kirchhoff_row_per {r : ℕ} {f : ℕ → ℝ} (z : ℤ) :
    let Q : ℤ := (3 : ℤ) ^ r
    let P : ℕ := 2 * 3 ^ r
    (∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * (z + 3 * Q) - 1
      if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0) =
    (∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * z - 1
      if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0) := by
  intro Q P
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  have hnum_eq : (2 : ℤ) ^ a * (z + 3 * Q) - 1 = ((2 : ℤ) ^ a * z - 1) + 3 * ((2 : ℤ) ^ a * Q) := by ring
  rw [hnum_eq, show (((2 : ℤ) ^ a * z - 1) + 3 * ((2 : ℤ) ^ a * Q)) % 3 = ((2 : ℤ) ^ a * z - 1) % 3 by omega]
  by_cases h3 : ((2 : ℤ) ^ a * z - 1) % 3 = 0
  · have hdiv : (((2 : ℤ) ^ a * z - 1) + 3 * ((2 : ℤ) ^ a * Q)) / 3 =
        ((2 : ℤ) ^ a * z - 1) / 3 + (2 : ℤ) ^ a * Q := by omega
    rw [hdiv, show intModThreePow r (((2 : ℤ) ^ a * z - 1) / 3 + (2 : ℤ) ^ a * Q) =
        intModThreePow r (((2 : ℤ) ^ a * z - 1) / 3) from intModThreePow_add_mul r _ ((2 : ℤ) ^ a)]
  · simp [h3]

private lemma kirchhoff_row_per_mul {r : ℕ} {f : ℕ → ℝ} (z k : ℤ) :
    let Q : ℤ := (3 : ℤ) ^ r
    let P : ℕ := 2 * 3 ^ r
    (∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * (z + k * (3 * Q)) - 1
      if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0) =
    (∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * z - 1
      if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0) := by
  intro Q P
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [show z + ((n : ℤ) + 1) * (3 * Q) = (z + (n : ℤ) * (3 * Q)) + 3 * Q by ring,
          kirchhoff_row_per, ih]
  | pred n ih =>
      rw [show z + (-(n : ℤ) - 1) * (3 * Q) = (z + (-(n : ℤ)) * (3 * Q)) - 3 * Q by ring]
      have h := kirchhoff_row_per (r := r) (f := f) (z + (-(n : ℤ)) * (3 * Q) - 3 * Q)
      change _ = _ at h
      rw [sub_add_cancel] at h
      exact h.symm.trans ih

lemma kirchhoffOp_pos_one_mul2_le_two_mul {r : ℕ} {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    kirchhoffOp 1 r f (2 * y) ≤ 2 * kirchhoffOp 1 r f y := by
  set Q : ℤ := (3 : ℤ) ^ r
  set P : ℕ := 2 * 3 ^ r
  have hP_pos : 1 ≤ P := by dsimp [P]; have := pow_pos (by decide : 0 < 3) r; omega
  have h2P_gt1 : (1 : ℝ) < (2 : ℝ) ^ P := one_lt_pow₀ (by norm_num) (by omega)
  have h2P_mod : ((2 : ℤ) ^ P) % ((3 : ℤ) ^ (r + 1)) = 1 := by
    have hcop : Nat.Coprime 2 (3 ^ (r + 1)) := (by decide : Nat.Coprime 2 3).pow_right (r + 1)
    have hphi : Nat.totient (3 ^ (r + 1)) = P := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < r + 1)]; dsimp [P]; ring
    have hnat : 2 ^ P % 3 ^ (r + 1) = 1 := by
      have hm : 2 ^ Nat.totient (3 ^ (r + 1)) % 3 ^ (r + 1) = 1 % 3 ^ (r + 1) :=
        Nat.ModEq.pow_totient hcop
      rw [hphi] at hm
      exact hm.trans (Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : r + 1 ≠ 0) (by decide : 1 < 3)))
    have hZ : (((2 ^ P % 3 ^ (r + 1)) : ℕ) : ℤ) = (1 : ℤ) := by exact_mod_cast hnat
    simpa [Int.natCast_emod] using hZ
  let row : ℤ → ℝ := fun z =>
    ∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * z - 1
      if num % 3 = 0 ∧ intModThreePow r (num / 3) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0
  have hrow_per : ∀ z k : ℤ, row (z + k * (3 * Q)) = row z := fun z k => kirchhoff_row_per_mul z k
  have h2y_eq : ∀ z : ℤ, row (2 * z) ≤ 2 * row z := fun z => by
    dsimp [row]
    have hsplit_l : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_r : Finset.Icc 1 P = insert 1 (Finset.Icc 2 P) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hsplit_l, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    conv_rhs => rw [hsplit_r, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · have hdvd : (3 : ℤ) ^ (r + 1) ∣ ((2 : ℤ) ^ P - 1) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h2P_mod]; norm_num)
      rcases hdvd with ⟨q, hq⟩
      have hnumP : (2 : ℤ) ^ P * (2 * z) - 1 = (2 * z - 1) + 3 * (2 * z * q * Q) := by
        have hQpow : (3 : ℤ) ^ (r + 1) = 3 * Q := by dsimp [Q]; rw [pow_succ']
        rw [hQpow] at hq; linear_combination (2 * z) * hq
      rw [show (2 : ℤ) ^ 1 * z - 1 = 2 * z - 1 by ring, hnumP,
          show ((2 * z - 1) + 3 * (2 * z * q * Q)) % 3 = (2 * z - 1) % 3 by omega]
      by_cases hcond : (2 * z - 1) % 3 = 0 ∧ intModThreePow r ((2 * z - 1) / 3) % 3 ≠ 0
      · have hmod : intModThreePow r (((2 * z - 1) + 3 * (2 * z * q * Q)) / 3) =
            intModThreePow r ((2 * z - 1) / 3) := by
          rw [show ((2 * z - 1) + 3 * (2 * z * q * Q)) / 3 = (2 * z - 1) / 3 + (2 * z * q) * Q by omega]
          exact intModThreePow_add_mul r _ _
        rw [hmod, ite_eq_left hcond, ite_eq_left hcond]
        have hfnn := hf (intModThreePow r ((2 * z - 1) / 3))
        have hwt : (3 : ℝ) * (2 : ℝ) ^ (P - P) / ((2 : ℝ) ^ P - 1) ≤
            2 * ((3 : ℝ) * (2 : ℝ) ^ (P - 1) / ((2 : ℝ) ^ P - 1)) := by
          have hden : 0 < (2 : ℝ) ^ P - 1 := sub_pos.mpr h2P_gt1
          have h2P_eq : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
            conv_lhs => rw [show P = (P - 1) + 1 by omega, pow_succ']
          rw [Nat.sub_self, pow_zero, mul_one,
              show 2 * ((3 : ℝ) * (2 : ℝ) ^ (P - 1) / ((2 : ℝ) ^ P - 1)) =
                3 * (2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1) by rw [h2P_eq]; ring]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        nlinarith [hfnn, hwt]
      · have hnc : ¬ ((2 * z - 1) % 3 = 0 ∧
            intModThreePow r (((2 * z - 1) + 3 * (2 * z * q * Q)) / 3) % 3 ≠ 0) := fun hc =>
          hcond ⟨hc.1, by
            have hmod : intModThreePow r (((2 * z - 1) + 3 * (2 * z * q * Q)) / 3) =
                intModThreePow r ((2 * z - 1) / 3) := by
              rw [show ((2 * z - 1) + 3 * (2 * z * q * Q)) / 3 = (2 * z - 1) / 3 + (2 * z * q) * Q by omega]
              exact intModThreePow_add_mul r _ _
            exact hmod ▸ hc.2⟩
        rw [ite_eq_right hnc, ite_eq_right hcond, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ => a + 1)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun b hb => ⟨b - 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by simp only [Finset.mem_Icc] at hb; omega⟩)
        (fun a ha => ?_)
      simp only [Finset.mem_Icc] at ha
      have hpow : (2 : ℤ) ^ a * (2 * z) - 1 = (2 : ℤ) ^ (a + 1) * z - 1 := by rw [pow_succ]; ring
      rw [hpow]
      split_ifs
      · rw [show P - a = (P - (a + 1)) + 1 by omega, pow_succ']; ring
      · ring
  have hsum_eq : ∑ j ∈ Finset.range 3, row ((((2 * y) % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q) =
      ∑ j ∈ Finset.range 3, row (2 * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q)) := by
    let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
    let s : ℤ := ((2 * (y % 3 ^ r)) / 3 ^ r : ℕ)
    have hshift : ∀ j : ℕ, (((2 * y) % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q =
        2 * ym + ((j : ℤ) - s) * Q := fun j => by
      have hm : (2 * y) % 3 ^ r = (2 * (y % 3 ^ r)) % 3 ^ r := Nat.mul_mod_mod 2 y (3 ^ r) |> Eq.symm
      have hd : (2 * (y % 3 ^ r) / 3 ^ r) * 3 ^ r + (2 * (y % 3 ^ r)) % 3 ^ r = 2 * (y % 3 ^ r) := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have hZ : (((2 * y) % 3 ^ r : ℕ) : ℤ) = 2 * ym - s * Q := by
        rw [hm]; dsimp [ym, s, Q]
        have hadd : ((2 * (y % 3 ^ r) % 3 ^ r : ℕ) : ℤ) + ((2 * (y % 3 ^ r) / 3 ^ r : ℕ) : ℤ) * (3 : ℤ) ^ r =
            2 * ((y % 3 ^ r : ℕ) : ℤ) := by exact_mod_cast (by linarith [hd] : _)
        linarith
      linarith
    have h1 : ∑ j ∈ Finset.range 3, row ((((2 * y) % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q) =
        ∑ j ∈ Finset.range 3, row (2 * ym + (j : ℤ) * Q) := by
      refine Finset.sum_bij (fun j _ => (((j : ℤ) - s) % 3).toNat)
        (fun j _ => Finset.mem_range.mpr (by omega))
        (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun k hk => by simp only [Finset.mem_range] at hk; exact ⟨(((k : ℤ) + s) % 3).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun j _ => ?_)
      rw [hshift j]
      have hdiff : (j : ℤ) - s = ((((j : ℤ) - s) % 3).toNat : ℤ) + (((j : ℤ) - s) / 3) * 3 := by omega
      have harg : 2 * ym + ((j : ℤ) - s) * Q =
          (2 * ym + ((((j : ℤ) - s) % 3).toNat : ℤ) * Q) + (((j : ℤ) - s) / 3) * (3 * Q) := by
        calc 2 * ym + ((j : ℤ) - s) * Q
            = 2 * ym + (((((j : ℤ) - s) % 3).toNat : ℤ) + (((j : ℤ) - s) / 3) * 3) * Q := by rw [← hdiff]
          _ = _ := by ring
      rw [harg, hrow_per]
    have h2 : ∑ j ∈ Finset.range 3, row (2 * ym + (j : ℤ) * Q) =
        ∑ j ∈ Finset.range 3, row (2 * (ym + (j : ℤ) * Q)) := by
      have hp1 : row (2 * ym + 1 * Q) = row (2 * (ym + 2 * Q)) := by
        have := hrow_per (2 * (ym + 2 * Q)) (-1)
        rwa [show 2 * (ym + 2 * Q) + (-1 : ℤ) * (3 * Q) = 2 * ym + 1 * Q by ring] at this
      have hp2 : row (2 * ym + 2 * Q) = row (2 * (ym + 1 * Q)) := by congr 1; ring
      simp only [Finset.sum_range_succ, Finset.range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_mul, add_zero]
      rw [hp1, hp2]; ring
    exact h1.trans h2
  change (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, row ((((2 * y) % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q) ≤
         2 * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, row (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q))
  rw [hsum_eq]
  calc (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, row (2 * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q))
      ≤ (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, 2 * row (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2y_eq _) (by norm_num)
    _ = 2 * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, row (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * Q)) := by
          rw [← Finset.mul_sum]; ring

private lemma exists_mulModThreePow_eq {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    ∃ z : ℕ, mulModThreePow c r z = y % 3 ^ r ∧ (y % 3 ≠ 0 → z % 3 ≠ 0) := by
  have hcop : Nat.Coprime (intModThreePow r c) (3 ^ r) := by
    refine ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr ?_).symm.pow_right r
    intro hd; have h3 := intModThreePow_mod_three hr c
    have : intModThreePow r c % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hinv := Nat.gcd_eq_gcd_ab (intModThreePow r c) (3 ^ r)
  let inv : ℤ := Nat.gcdA (intModThreePow r c) (3 ^ r)
  have hZ : (c * (intModThreePow r (inv * (y : ℤ)) : ℤ)) % (3 : ℤ) ^ r = (y : ℤ) % (3 : ℤ) ^ r := by
    rw [intModThreePow_coe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        Int.mul_emod c, (intModThreePow_coe r c).symm]
    have heq_mul : (intModThreePow r c : ℤ) * (inv * (y : ℤ) % (3 : ℤ) ^ r) % (3 : ℤ) ^ r =
        ((intModThreePow r c : ℤ) * (inv * (y : ℤ))) % (3 : ℤ) ^ r := by
      rw [Int.mul_emod (intModThreePow r c : ℤ), Int.emod_emod, ← Int.mul_emod]
    rw [heq_mul, show (intModThreePow r c : ℤ) * (inv * (y : ℤ)) = ((intModThreePow r c : ℤ) * inv) * (y : ℤ) by ring]
    have h1 : ((intModThreePow r c : ℤ) * inv) % (3 : ℤ) ^ r = 1 % (3 : ℤ) ^ r := by
      have hbez : (1 : ℤ) = (intModThreePow r c : ℤ) * inv + (3 : ℤ) ^ r * Nat.gcdB (intModThreePow r c) (3 ^ r) := by
        simpa [show Nat.gcd (intModThreePow r c) (3 ^ r) = 1 from hcop, inv] using hinv
      simpa [Int.add_mul_emod_self_left] using (congrArg (· % (3 : ℤ) ^ r) hbez).symm
    rw [Int.mul_emod, h1, ← Int.mul_emod, one_mul]
  refine ⟨intModThreePow r (inv * (y : ℤ)), ?_, ?_⟩
  · unfold mulModThreePow
    have houter : intModThreePow r (c * (intModThreePow r (inv * (y : ℤ)) : ℤ)) =
        ((c * (intModThreePow r (inv * (y : ℤ)) : ℤ)) % (3 : ℤ) ^ r).toNat := rfl
    rw [houter, hZ]
    have := Int.toNat_of_nonneg (Int.emod_nonneg (y : ℤ) (by positivity : (3 : ℤ) ^ r ≠ 0))
    exact_mod_cast (by rw [this, Int.natCast_emod]; push_cast; rfl :
      (((y : ℤ) % (3 : ℤ) ^ r).toNat : ℤ) = ((y % 3 ^ r : ℕ) : ℤ))
  · intro hy3 hz3
    have h3eq := congrArg (· % (3 : ℤ)) hZ
    have hd3 : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
    rw [Int.emod_emod_of_dvd _ hd3, Int.emod_emod_of_dvd _ hd3, Int.mul_emod,
        show (intModThreePow r (inv * (y : ℤ)) : ℤ) % 3 = 0 by exact_mod_cast hz3,
        mul_zero, Int.zero_emod] at h3eq
    exact hy3 (by exact_mod_cast h3eq.symm)

theorem kirchhoffWeight_mul2_le_two_mul {c : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    kirchhoffWeight c r (2 * y) ≤ 2 * kirchhoffWeight c r y := by
  have hpos1 : ∀ z : ℕ, kirchhoffWeight 1 r (2 * z) ≤ 2 * kirchhoffWeight 1 r z := fun z => by
    have hnn : ∀ x, 0 ≤ kirchhoffWeight 1 r x := fun x => by
      rw [← kirchhoffWeightParam_at_one]; exact kirchhoffWeightParam_nonneg one_pos x
    have h1 := kirchhoffOp_pos_one_mul2_le_two_mul (r := r) hnn z
    rwa [kirchhoffWeight_fixed hr (by decide : (1 : ℤ) % 3 ≠ 0),
         kirchhoffWeight_fixed hr (by decide : (1 : ℤ) % 3 ≠ 0)] at h1
  obtain ⟨z, hz, _⟩ := exists_mulModThreePow_eq hr hc y
  have h2eq : mulModThreePow c r (2 * z) = (2 * y) % 3 ^ r := by
    unfold mulModThreePow at hz ⊢
    have hZ : (c * ((2 * z : ℕ) : ℤ)) % (3 : ℤ) ^ r = (2 * (y : ℤ)) % (3 : ℤ) ^ r := by
      rw [show (c * ((2 * z : ℕ) : ℤ)) = 2 * (c * (z : ℤ)) by push_cast; ring,
          Int.mul_emod, ← intModThreePow_coe r (c * (z : ℤ)), hz, Int.natCast_emod,
          show ((y : ℤ) % (3 ^ r : ℕ)) = (y : ℤ) % (3 : ℤ) ^ r by push_cast; rfl,
          ← Int.mul_emod]
    unfold intModThreePow; rw [hZ]
    have := Int.toNat_of_nonneg (Int.emod_nonneg (2 * (y : ℤ)) (by positivity : (3 : ℤ) ^ r ≠ 0))
    exact_mod_cast (by rw [this, Int.natCast_emod]; push_cast; rfl :
      (((2 * (y : ℤ)) % (3 : ℤ) ^ r).toNat : ℤ) = (((2 * y) % 3 ^ r : ℕ) : ℤ))
  have hmod_w : ∀ x, kirchhoffWeight c r (x % 3 ^ r) = kirchhoffWeight c r x := fun x => by
    rw [← kirchhoffWeightParam_at_one, ← kirchhoffWeightParam_at_one]
    exact kirchhoffWeightParam_mod_eq c 1 hr x
  rw [← hmod_w (2 * y), ← h2eq, ← hmod_w y, ← hz,
      kirchhoffWeight_odd_c_conjugacy hr hc (2 * z), kirchhoffWeight_odd_c_conjugacy hr hc z]
  exact hpos1 z

/-! ## 2. Kirchhoff Martingale Convergence & Small-Ball Vanishing -/

def kirchhoffProcess (c : ℤ) (n : ℕ) (ω : Ω3) : ℝ :=
  kirchhoffWeight c (n + 1) (digitProj (n + 1) ω)

private lemma integrable_kirchhoffProcess (c : ℤ) (n : ℕ) :
    Integrable (kirchhoffProcess c n) μ3 :=
  integrable_comp_digitProj (kirchhoffWeight c (n + 1))

private lemma setIntegral_kirchhoffProcess_succ {c : ℤ} (hc : c % 3 ≠ 0) (n : ℕ)
    {t : Set Ω3} (ht : MeasurableSet[ℱ3 n] t) :
    ∫ ω in t, kirchhoffProcess c (n + 1) ω ∂μ3 = ∫ ω in t, kirchhoffProcess c n ω ∂μ3 := by
  rcases ht with ⟨B, _, rfl⟩
  let S := (coprimeClasses (n + 1)).filter (fun u => u ∈ B)
  have hpre : digitProj (n + 1) ⁻¹' B = ⋃ u ∈ S, {ω : Ω3 | digitProj (n + 1) ω = u} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, S, exists_prop]
    exact ⟨fun h => ⟨digitProj (n + 1) ω, ⟨digitProj_mem_coprimeClasses (by omega) ω, h⟩, rfl⟩,
      fun ⟨_, ⟨_, hu⟩, heq⟩ => heq ▸ hu⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun u => {ω : Ω3 | digitProj (n + 1) ω = u}) :=
    fun u₁ _ u₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  have hmeas : ∀ u ∈ S, MeasurableSet {ω : Ω3 | digitProj (n + 1) ω = u} :=
    fun u _ => digitProj_measurable (n + 1) (measurableSet_singleton u)
  rw [hpre, integral_biUnion_finset S hmeas hdisj (fun _ _ => (integrable_kirchhoffProcess c (n + 1)).integrableOn),
      integral_biUnion_finset S hmeas hdisj (fun _ _ => (integrable_kirchhoffProcess c n).integrableOn)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_mem := (Finset.mem_filter.mp hu).1
  have hu_lt := (mem_coprimeClasses_iff.mp hu_mem).1
  have hcyl_split : {ω : Ω3 | digitProj (n + 1) ω = u} =
      ⋃ d : Fin 3, {ω : Ω3 | digitProj (n + 2) ω = u + d.val * 3 ^ (n + 1)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨ω (n + 1), by simp only [digitProj, h]⟩
    · rintro ⟨d, hd⟩
      have := digitProj_mod_eq (by omega : 1 ≤ n + 1) ω
      rw [hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt] at this
      exact this.symm
  have hd_disj : Pairwise fun d₁ d₂ : Fin 3 =>
      Disjoint {ω : Ω3 | digitProj (n + 2) ω = u + d₁.val * 3 ^ (n + 1)}
               {ω : Ω3 | digitProj (n + 2) ω = u + d₂.val * 3 ^ (n + 1)} :=
    fun d₁ d₂ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (Fin.ext
      (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 3) _)
        (Nat.add_left_cancel ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2)))))
  have hcard_rel : ((coprimeClasses (n + 2)).card : ℝ) = 3 * ((coprimeClasses (n + 1)).card : ℝ) := by
    rw [coprimeClasses_card (by omega), coprimeClasses_card (by omega),
        show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ']; push_cast; ring
  have hL : ∫ ω in {ω | digitProj (n + 1) ω = u}, kirchhoffProcess c (n + 1) ω ∂μ3 =
      ((coprimeClasses (n + 1)).card : ℝ)⁻¹ * fibreAvg (n + 2) (kirchhoffWeight c (n + 2)) u := by
    have hmeas_d : ∀ d : Fin 3, MeasurableSet {ω : Ω3 | digitProj (n + 2) ω = u + d.val * 3 ^ (n + 1)} :=
      fun d => digitProj_measurable (n + 2) (measurableSet_singleton _)
    rw [hcyl_split, integral_iUnion hmeas_d hd_disj (integrable_kirchhoffProcess c (n + 1)).integrableOn]
    have hterm : ∀ d : Fin 3,
        ∫ ω in {ω | digitProj (n + 2) ω = u + d.val * 3 ^ (n + 1)}, kirchhoffProcess c (n + 1) ω ∂μ3 =
        ((coprimeClasses (n + 2)).card : ℝ)⁻¹ * kirchhoffWeight c (n + 2) (u + d.val * 3 ^ (n + 1)) := fun d => by
      have hmem_d : u + d.val * 3 ^ (n + 1) ∈ coprimeClasses (n + 2) := by
        refine mem_coprimeClasses_iff.mpr ⟨by
          have hpow : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
          nlinarith [d.isLt, hu_lt, hpow], ?_⟩
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _),
            add_zero, Nat.mod_mod]
        exact (mem_coprimeClasses_iff.mp hu_mem).2
      have hcg := setIntegral_congr_fun (μ := μ3) (hmeas_d d)
        (f := kirchhoffProcess c (n + 1))
        (g := fun _ => kirchhoffWeight c (n + 2) (u + d.val * 3 ^ (n + 1)))
        (fun ω hω => by
          have heq_p : n + 1 + 1 = n + 2 := by omega
          unfold kirchhoffProcess; rw [heq_p, Set.mem_ofPred_eq.mp hω])
      rw [hcg, setIntegral_const, smul_eq_mul, Measure.real, mu3_digitProj_singleton (by omega) hmem_d,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hterm, tsum_fintype, Fin.sum_univ_three, hcard_rel]
    unfold fibreAvg
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul,
      show n + 2 - 1 = n + 1 by omega, Nat.mod_eq_of_lt hu_lt]
    ring
  have hR : ∫ ω in {ω | digitProj (n + 1) ω = u}, kirchhoffProcess c n ω ∂μ3 =
      ((coprimeClasses (n + 1)).card : ℝ)⁻¹ * kirchhoffWeight c (n + 1) u := by
    have hmeas_u : MeasurableSet {ω : Ω3 | digitProj (n + 1) ω = u} :=
      digitProj_measurable (n + 1) (measurableSet_singleton u)
    have hcg := setIntegral_congr_fun (μ := μ3) hmeas_u
      (f := kirchhoffProcess c n) (g := fun _ => kirchhoffWeight c (n + 1) u)
      (fun ω hω => by unfold kirchhoffProcess; rw [Set.mem_ofPred_eq.mp hω])
    rw [hcg, setIntegral_const, smul_eq_mul, Measure.real, mu3_digitProj_singleton (by omega) hu_mem,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hfib : fibreAvg (n + 2) (kirchhoffWeight c (n + 2)) u = kirchhoffWeight c (n + 1) u := by
    have h := kirchhoffWeightParam_fibreAvg (c := c) (s := 1) (r := n + 1) one_pos (by omega) hc u
    have heq : n + 1 + 1 = n + 2 := by omega
    rw [heq] at h
    have hfun : ParametricKirchhoffOperatorBase.kirchhoffWeightParam c 1 (n + 2) =
        kirchhoffWeight c (n + 2) := funext fun y => kirchhoffWeightParam_at_one c (n + 2) y
    rwa [hfun, kirchhoffWeightParam_at_one] at h
  rw [hL, hR, hfib]

lemma martingale_kirchhoffProcess {c : ℤ} (hc : c % 3 ≠ 0) :
    Martingale (kirchhoffProcess c) ℱ3 μ3 := by
  have hadapt : StronglyAdapted ℱ3 (kirchhoffProcess c) := fun n => by
    have h1 : Measurable[⊤, inferInstance] (kirchhoffWeight c (n + 1)) := fun _ _ => trivial
    have h2 : Measurable[ℱ3 n, ⊤] (digitProj (n + 1)) := comap_measurable (digitProj (n + 1))
    exact (h1.comp h2).stronglyMeasurable
  refine ⟨hadapt, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ3.le i)
    (integrable_kirchhoffProcess c j)
    (fun _ _ _ => (integrable_kirchhoffProcess c i).integrableOn) ?_ (hadapt i).aestronglyMeasurable).symm
  intro s hs _
  induction hij with
  | refl => rfl
  | @step k hik ih =>
      exact ih.trans (setIntegral_kirchhoffProcess_succ hc k (ℱ3.mono hik s hs)).symm

lemma uniformIntegrable_kirchhoffProcess {c : ℤ} (hc : c % 3 ≠ 0) :
    UniformIntegrable (kirchhoffProcess c) 1 μ3 := by
  obtain ⟨C32, hC32_pos, hlp⟩ :=
    kirchhoffWeight_all_c_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (integrable_kirchhoffProcess c n).aestronglyMeasurable) fun ε hε => ?_
  by_cases hε_top : ε = ∞
  · refine ⟨0, fun n => by simp [hε_top]⟩
  let εr : ℝ := ε.toReal
  have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  let Cval : ℝ := (C32 / εr) ^ (2 : ℕ)
  have hC_pos : 0 < Cval := by positivity
  let C : ℝ≥0 := ⟨Cval, hC_pos.le⟩
  refine ⟨C, fun n => ?_⟩
  have hnn : ∀ ω : Ω3, 0 ≤ kirchhoffProcess c n ω := fun ω => by
    unfold kirchhoffProcess; rw [← kirchhoffWeightParam_at_one]
    exact kirchhoffWeightParam_nonneg one_pos _
  have hpt : ∀ ω : Ω3, ‖({ω' : Ω3 | C ≤ ‖kirchhoffProcess c n ω'‖₊}.indicator (kirchhoffProcess c n)) ω‖ ≤
      Cval ^ (-(1 / 2 : ℝ)) * (kirchhoffProcess c n ω) ^ (3 / 2 : ℝ) := fun ω => by
    by_cases hω : C ≤ ‖kirchhoffProcess c n ω‖₊
    · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hnn ω)]
      have hge : Cval ≤ kirchhoffProcess c n ω := by
        have h' : (C : ℝ) ≤ ‖kirchhoffProcess c n ω‖ := hω
        rwa [Real.norm_of_nonneg (hnn ω)] at h'
      have hpos : 0 < kirchhoffProcess c n ω := hC_pos.trans_le hge
      have hmul := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC_pos.le hge (by norm_num : (0 : ℝ) ≤ 1 / 2)) hpos.le
      rw [← Real.rpow_add_one hpos.ne', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hmul
      calc kirchhoffProcess c n ω
          = Cval ^ (-(1 / 2 : ℝ)) * (Cval ^ (1 / 2 : ℝ) * kirchhoffProcess c n ω) := by
              rw [← mul_assoc, ← Real.rpow_add hC_pos]; norm_num
        _ ≤ Cval ^ (-(1 / 2 : ℝ)) * (kirchhoffProcess c n ω) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hC_pos.le _)
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg (hnn ω) _)
  have hm_set : MeasurableSet {ω' : Ω3 | C ≤ ‖kirchhoffProcess c n ω'‖₊} :=
    measurableSet_le measurable_const
      ((measurable_of_countable (kirchhoffWeight c (n + 1))).comp (digitProj_measurable (n + 1))).nnNorm
  have hind_int : Integrable (({ω' : Ω3 | C ≤ ‖kirchhoffProcess c n ω'‖₊}.indicator (kirchhoffProcess c n))) μ3 :=
    (integrable_kirchhoffProcess c n).indicator hm_set
  have hle_int : ∫ ω, ‖({ω' : Ω3 | C ≤ ‖kirchhoffProcess c n ω'‖₊}.indicator (kirchhoffProcess c n)) ω‖ ∂μ3 ≤ εr := by
    calc ∫ ω, ‖({ω' : Ω3 | C ≤ ‖kirchhoffProcess c n ω'‖₊}.indicator (kirchhoffProcess c n)) ω‖ ∂μ3
        ≤ ∫ ω, Cval ^ (-(1 / 2 : ℝ)) * (kirchhoffProcess c n ω) ^ (3 / 2 : ℝ) ∂μ3 :=
            integral_mono hind_int.norm
              ((integrable_comp_digitProj (fun y => (kirchhoffWeight c (n + 1) y) ^ (3 / 2 : ℝ))).const_mul _) hpt
      _ = Cval ^ (-(1 / 2 : ℝ)) * coprimeMean (n + 1) (fun y => (kirchhoffWeight c (n + 1) y) ^ (3 / 2 : ℝ)) := by
            rw [integral_const_mul]; congr 1
            exact integral_digitProj_eq_coprimeMean (by omega) (fun y => (kirchhoffWeight c (n + 1) y) ^ (3 / 2 : ℝ))
      _ ≤ Cval ^ (-(1 / 2 : ℝ)) * C32 :=
            mul_le_mul_of_nonneg_left (hlp (by omega) hc) (Real.rpow_nonneg hC_pos.le _)
      _ = εr := by
            dsimp [Cval]
            rw [← Real.rpow_natCast (C32 / εr) 2, ← Real.rpow_mul (div_pos hC32_pos hεr).le]
            norm_num; rw [Real.rpow_neg_one, inv_div]; field_simp [hC32_pos.ne']
  rw [eLpNorm_one_eq_lintegral_eNorm hind_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hind_int,
      ← ENNReal.ofReal_toReal hε_top]
  exact ENNReal.ofReal_le_ofReal hle_int

/-- **`a.e.` Positivity of the Kirchhoff Martingale Limit & Uniform Small-Ball Vanishing.** -/
theorem p3_kirchhoffWeight_small_ball_vanishing {c : ℤ} (hc : c % 3 ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : ℕ,
        (((coprimeModP 3 (1 + M)).filter
          (fun r => normalizedSyracuseDensity 3 c 1 M r < δ)).card : ℝ) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤ ε := by
  have hc_ndvd : ¬ ((3 : ℤ) ∣ c) := fun hd => hc (Int.emod_eq_zero_of_dvd hd)
  have hmart := martingale_kirchhoffProcess hc
  have hui := uniformIntegrable_kirchhoffProcess hc
  let Hinf : Ω3 → ℝ := ℱ3.limitProcess (kirchhoffProcess c) μ3
  have hlim_ae : ∀ᵐ ω ∂μ3, Tendsto (fun n => kirchhoffProcess c n ω) atTop (𝓝 (Hinf ω)) :=
    hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have hlim_L1 : Tendsto (fun n => eLpNorm (kirchhoffProcess c n - Hinf) 1 μ3) atTop (𝓝 0) :=
    hmart.submartingale.tendsto_eLpNorm_one_limitProcess hui
  have hHinf_int : Integrable Hinf μ3 :=
    memLp_one_iff_integrable.mp (hmart.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt)
  have hHinf_meas : Measurable Hinf :=
    (ℱ3.stronglyMeasurable_limitProcess.mono (iSup_le fun n => ℱ3.le n)).measurable
  have hHinf_nn : ∀ᵐ ω ∂μ3, 0 ≤ Hinf ω := by
    filter_upwards [hlim_ae] with ω hω
    exact ge_of_tendsto' hω fun n => by
      unfold kirchhoffProcess; rw [← kirchhoffWeightParam_at_one]; exact kirchhoffWeightParam_nonneg one_pos _
  have hHinf_int_eq : ∫ ω, Hinf ω ∂μ3 = 1 := by
    have hmean1 : ∀ n : ℕ, ∫ ω, kirchhoffProcess c n ω ∂μ3 = 1 := fun n => by
      unfold kirchhoffProcess
      rw [integral_digitProj_eq_coprimeMean (by omega), coprimeMean_kirchhoffWeight (by omega) hc]
    have ht : Tendsto (fun n => ∫ ω, kirchhoffProcess c n ω ∂μ3) atTop (𝓝 (∫ ω, Hinf ω ∂μ3)) := by
      refine Metric.tendsto_atTop.mpr fun η hη => ?_
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))
      refine ⟨N, fun n hn => ?_⟩
      have hdiff_int : Integrable (kirchhoffProcess c n - Hinf) μ3 :=
        (integrable_kirchhoffProcess c n).sub hHinf_int
      rw [Real.dist_eq, ← integral_sub (integrable_kirchhoffProcess c n) hHinf_int]
      calc |∫ ω, (kirchhoffProcess c n ω - Hinf ω) ∂μ3|
          ≤ ∫ ω, ‖kirchhoffProcess c n ω - Hinf ω‖ ∂μ3 := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun ω => kirchhoffProcess c n ω - Hinf ω)
        _ = (eLpNorm (kirchhoffProcess c n - Hinf) 1 μ3).toReal := by
              rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
                  ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int,
                  ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
              rfl
        _ < η := by
              simpa [ENNReal.toReal_ofReal hη.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN n hn)
    exact tendsto_nhds_unique ht (by simp [hmean1])
  have hmul2_le : ∀ᵐ ω ∂μ3, Hinf (mul2Omega3 ω) ≤ 2 * Hinf ω := by
    filter_upwards [hlim_ae, measurePreserving_mul2Omega3.quasiMeasurePreserving.ae hlim_ae] with ω hω hω2
    refine le_of_tendsto_of_tendsto' hω2 (hω.const_mul 2) fun n => ?_
    unfold kirchhoffProcess
    rw [digitProj_mul2Omega3_mod (by omega)]
    have hmod : kirchhoffWeight c (n + 1) ((2 * digitProj (n + 1) ω) % 3 ^ (n + 1)) =
        kirchhoffWeight c (n + 1) (2 * digitProj (n + 1) ω) := by
      rw [← kirchhoffWeightParam_at_one, ← kirchhoffWeightParam_at_one]
      exact kirchhoffWeightParam_mod_eq c 1 (by omega) _
    rw [hmod]; exact kirchhoffWeight_mul2_le_two_mul (by omega) hc _
  have hZ_meas : MeasurableSet {ω : Ω3 | Hinf ω = 0} := hHinf_meas (measurableSet_singleton 0)
  have hZ_inv : mul2Omega3 ⁻¹' {ω : Ω3 | Hinf ω = 0} =ᵐ[μ3] {ω : Ω3 | Hinf ω = 0} := by
    have hle_m : μ3 ({ω | Hinf ω = 0} \ (mul2Omega3 ⁻¹' {ω | Hinf ω = 0})) = 0 := by
      have hset_eq : ({ω | Hinf ω = 0} \ (mul2Omega3 ⁻¹' {ω | Hinf ω = 0})) =
          {ω | ¬ (Hinf ω = 0 → Hinf (mul2Omega3 ω) = 0)} := by ext ω; simp
      rw [hset_eq, ← ae_iff]
      filter_upwards [hmul2_le, measurePreserving_mul2Omega3.quasiMeasurePreserving.ae hHinf_nn] with ω hle hnn h0
      linarith
    have hpre_eq : μ3 (mul2Omega3 ⁻¹' {ω | Hinf ω = 0}) = μ3 {ω | Hinf ω = 0} :=
      measurePreserving_mul2Omega3.measure_preimage hZ_meas.nullMeasurableSet
    have hdiff_eq : μ3 ((mul2Omega3 ⁻¹' {ω | Hinf ω = 0}) \ {ω | Hinf ω = 0}) = 0 := by
      have h1 := measure_inter_add_sdiff (μ := μ3) {ω | Hinf ω = 0} (hZ_meas.preimage measurable_mul2Omega3)
      have h2 := measure_inter_add_sdiff (μ := μ3) (mul2Omega3 ⁻¹' {ω | Hinf ω = 0}) hZ_meas
      rw [hle_m, add_zero] at h1; rw [Set.inter_comm] at h2
      rw [hpre_eq] at h2
      have hfin : μ3 {ω | Hinf ω = 0} ≠ ∞ := measure_ne_top _ _
      rw [h1] at h2
      exact (ENNReal.add_right_inj hfin).mp (h2.trans (add_zero _).symm)
    exact ae_eq_set.mpr ⟨hdiff_eq, hle_m⟩
  have hZ_zero : μ3 {ω : Ω3 | Hinf ω = 0} = 0 := by
    rcases ergodic_mul2Omega3 hZ_meas hZ_inv with h0 | h1
    · exact h0
    · exfalso
      have hae0 : Hinf =ᵐ[μ3] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        change μ3 {ω | Hinf ω = 0}ᶜ = 0
        rw [measure_compl hZ_meas (measure_ne_top _ _), h1, measure_univ, tsub_self]
      have : ∫ ω, Hinf ω ∂μ3 = 0 := by rw [integral_congr_ae hae0]; simp
      linarith [hHinf_int_eq]
  intro ε hε
  have hzero_lim : Tendsto (fun m : ℕ => μ3 {ω | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)}) atTop (𝓝 0) := by
    have hanti : Antitone (fun m : ℕ => {ω | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)}) := fun m n hmn ω hω => by
      have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
      exact hω.trans h2
    have hmeas_m : ∀ m : ℕ, NullMeasurableSet {ω | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)} μ3 := fun m =>
      (hHinf_meas measurableSet_Iic).nullMeasurableSet
    have hinter : μ3 (⋂ m : ℕ, {ω | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)}) = 0 := by
      have hnull_union : μ3 ({ω | ¬ 0 ≤ Hinf ω} ∪ {ω | Hinf ω = 0}) = 0 :=
        measure_union_null (ae_iff.mp hHinf_nn) hZ_zero
      refine measure_mono_null (fun ω hω => ?_) hnull_union
      by_cases hnn : 0 ≤ Hinf ω
      · right
        have hall : ∀ m : ℕ, Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1) := Set.mem_iInter.mp hω
        have hle0 : Hinf ω ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hall
        exact le_antisymm hle0 hnn
      · left; exact hnn
    have ht := tendsto_measure_iInter_atTop hmeas_m hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter] at ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (μ3 {ω | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)}).toReal ≤ ε / 2 := by
    rcases (hzero_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 2)))).exists with ⟨m, hm⟩
    exact ⟨m, (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr hm.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩
  set δ₀ : ℝ := (1 : ℝ) / (2 * ((m : ℝ) + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ M ≥ M₀, (μ3 {ω | δ₀ ≤ |kirchhoffProcess c M ω - Hinf ω|}).toReal ≤ ε / 2 := by
    obtain ⟨M₀, hN⟩ := Filter.eventually_atTop.mp
      (hlim_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ₀ * (ε / 2)))))
    refine ⟨M₀, fun M hM => ?_⟩
    have hdiff_int : Integrable (kirchhoffProcess c M - Hinf) μ3 :=
      (integrable_kirchhoffProcess c M).sub hHinf_int
    have hmark := mul_meas_ge_le_lintegral₀ hdiff_int.aestronglyMeasurable.eNorm (ENNReal.ofReal δ₀)
    have hset : {ω | δ₀ ≤ |kirchhoffProcess c M ω - Hinf ω|} =
        {ω | ENNReal.ofReal δ₀ ≤ ‖(kirchhoffProcess c M - Hinf) ω‖ₑ} := by
      ext ω; simp only [Set.mem_ofPred_eq, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
    rw [hset]
    have hlt_l : ∫⁻ ω, ‖(kirchhoffProcess c M - Hinf) ω‖ₑ ∂μ3 ≤ ENNReal.ofReal (δ₀ * (ε / 2)) := by
      have := (hN M hM).le
      rwa [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable] at this
    have hle1 : ENNReal.ofReal δ₀ * μ3 {ω | ENNReal.ofReal δ₀ ≤ ‖kirchhoffProcess c M ω - Hinf ω‖ₑ} ≤
        ENNReal.ofReal δ₀ * ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_mul hδ₀_pos.le]
      exact hmark.trans hlt_l
    have hle2 : μ3 {ω | ENNReal.ofReal δ₀ ≤ ‖(kirchhoffProcess c M - Hinf) ω‖ₑ} ≤ ENNReal.ofReal (ε / 2) := by
      have hm := mul_le_mul_of_nonneg_left hle1 (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal δ₀)⁻¹)
      rwa [← mul_assoc, ← mul_assoc,
           ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ₀_pos).ne' ENNReal.ofReal_ne_top,
           one_mul, one_mul] at hm
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr hle2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hfin_pos : ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M), 0 < normalizedSyracuseDensity 3 c 1 M r := fun M r hr => by
    obtain ⟨z, hz, hz3⟩ := exists_mulModThreePow_eq (by omega : 1 ≤ 1 + M) hc r
    have hmod_w : kirchhoffWeight c (1 + M) (r % 3 ^ (1 + M)) = kirchhoffWeight c (1 + M) r := by
      rw [← kirchhoffWeightParam_at_one, ← kirchhoffWeightParam_at_one]
      exact kirchhoffWeightParam_mod_eq c 1 (by omega) r
    have hkw_pos : 0 < kirchhoffWeight c (1 + M) r := by
      rw [← hmod_w, ← hz, kirchhoffWeight_odd_c_conjugacy (by omega) hc z,
          kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec (1 + M) (by omega) z]
      exact mul_pos (by norm_num) (towerEigVec_pos (by omega : 1 ≤ 1 + M) (hz3 (coprimeModP_mem_iff.mp hr).2)).2.2
    exact lt_of_lt_of_le (mul_pos (by norm_num) hkw_pos)
      (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc_ndvd M r hr).1
  have hex_fin : ∀ K : ℕ, ∃ δ_fin : ℝ, 0 < δ_fin ∧
      ∀ M < K, ∀ r ∈ coprimeModP 3 (1 + M), δ_fin ≤ normalizedSyracuseDensity 3 c 1 M r := fun K => by
    induction K with
    | zero => exact ⟨1, one_pos, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
        obtain ⟨d1, hd1, h1⟩ := ih
        have hne := coprimeModP_nonempty (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + N)
        let d2 := (coprimeModP 3 (1 + N)).inf' hne (normalizedSyracuseDensity 3 c 1 N)
        refine ⟨min d1 d2, lt_min hd1 ((Finset.lt_inf'_iff hne).mpr (hfin_pos N)), fun M hM r hr => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hM) with rfl | hlt
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hr)
        · exact (min_le_left _ _).trans (h1 M hlt r hr)
  obtain ⟨δ_fin, hδ_fin, hfin_le⟩ := hex_fin M₀
  refine ⟨min ((3 / 4 : ℝ) * δ₀) δ_fin, lt_min (by positivity) hδ_fin, fun M => ?_⟩
  by_cases hM : M < M₀
  · have hemp : (coprimeModP 3 (1 + M)).filter
        (fun r => normalizedSyracuseDensity 3 c 1 M r < min ((3 / 4 : ℝ) * δ₀) δ_fin) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r hr => not_lt.mpr ((min_le_right _ _).trans (hfin_le M hM r hr))
    rw [hemp]; simp [hε.le]
  · push Not at hM
    have hcop_eq : coprimeModP 3 (1 + M) = coprimeClasses (1 + M) := by
      ext r; simp [coprimeModP_mem_iff, mem_coprimeClasses_iff]
    have hcard_le : ((coprimeModP 3 (1 + M)).filter
        (fun r => normalizedSyracuseDensity 3 c 1 M r < min ((3 / 4 : ℝ) * δ₀) δ_fin)).card ≤
        ((coprimeClasses (1 + M)).filter (fun r => kirchhoffWeight c (1 + M) r < δ₀)).card := by
      rw [← hcop_eq]
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨hr_m, hr_lt⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr_m, by
        linarith [(p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc_ndvd M r hr_m).1,
          hr_lt.trans_le (min_le_left _ _)]⟩
    have hmu_eq : (μ3 {ω : Ω3 | kirchhoffProcess c M ω < δ₀}).toReal =
        (((coprimeClasses (1 + M)).filter (fun r => kirchhoffWeight c (1 + M) r < δ₀)).card : ℝ) /
        ((coprimeClasses (1 + M)).card : ℝ) := by
      have hset : {ω : Ω3 | kirchhoffProcess c M ω < δ₀} =
          {ω : Ω3 | digitProj (1 + M) ω ∈ {r | kirchhoffWeight c (1 + M) r < δ₀}} := by
        ext ω; unfold kirchhoffProcess; rw [show M + 1 = 1 + M by omega]; rfl
      rw [hset, mu3_digitProj_preimage (by omega), ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      simp only [Set.mem_ofPred_eq]
    have hsub_set : (((coprimeModP 3 (1 + M)).filter
        (fun r => normalizedSyracuseDensity 3 c 1 M r < min ((3 / 4 : ℝ) * δ₀) δ_fin)).card : ℝ) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤ (μ3 {ω : Ω3 | kirchhoffProcess c M ω < δ₀}).toReal := by
      rw [hmu_eq, hcop_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
    have hcov : {ω : Ω3 | kirchhoffProcess c M ω < δ₀} ⊆
        {ω : Ω3 | Hinf ω ≤ (1 : ℝ) / ((m : ℝ) + 1)} ∪
          {ω : Ω3 | δ₀ ≤ |kirchhoffProcess c M ω - Hinf ω|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 2 * δ₀ := by dsimp [δ₀]; field_simp
      have h2 := (abs_lt.mp hnot.2).1
      linarith [show kirchhoffProcess c M ω < δ₀ from hω, hnot.1, h1, h2]
    have hmu_le : (μ3 {ω : Ω3 | kirchhoffProcess c M ω < δ₀}).toReal ≤ ε := by
      have hm_le := (measure_mono (μ := μ3) hcov).trans (measure_union_le _ _)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hm_le
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
      linarith [htr, hm, hM₀ M hM]
    exact hsub_set.trans hmu_le

end

end CollatzAnalytic.KrasikovThreeAdicHaarErgodicBase

/- APAF Bioinformatics | KrasikovThreeAdicHaarErgodicBase.lean | Approved | 2026-12-24 -/
