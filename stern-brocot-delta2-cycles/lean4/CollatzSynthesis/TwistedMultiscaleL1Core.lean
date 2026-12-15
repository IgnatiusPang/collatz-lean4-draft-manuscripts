/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedSection6ParsevalCore
import CollatzSynthesis.TwistedSection6StepDecay

/-!
# `CollatzSynthesis.TwistedMultiscaleL1Core`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

/-- Canonical drift slice `F_s = {a < 3s + 1 | 7s ≤ 4a ∧ 4a ≤ 9s}` for `M = 3s + 1`. -/
def canonicalDriftSlice (s : ℕ) : Finset ℕ :=
  (Finset.range (3 * s + 1)).filter (fun a => 7 * s ≤ 4 * a ∧ 4 * a ≤ 9 * s)

/-- Centred DFT angle `θ_r ∈ [-π, π]` representing `2π r / M (mod 2π)`. -/
def centeredDFTAngle (M r : ℕ) : ℝ :=
  if 2 * r ≤ M then 2 * Real.pi * (r : ℝ) / (M : ℝ)
  else 2 * Real.pi * ((r : ℝ) - (M : ℝ)) / (M : ℝ)

/-- Finite-`M` discrete Fourier transform of a real halving-sum profile `c : ℕ → ℝ`. -/
def sliceDFT (M : ℕ) (c : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.range M,
    (c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))

/-- Direct `boundedTuples`-based joint probability mass of `(l.sum = a, off_s(l) = w)` for `a ≤ M`. -/
def boundedJointLaw (s M a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  if a ≤ M then
    (((boundedTuples M s).filter
      (fun l => l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w)).card : ℝ) *
      (1 / 2 : ℝ) ^ a
  else 0

/-- Marginal halving-sum weight `q(a) = ∑ w, p(a, w)`. -/
def syrSliceQ (s : ℕ) (_F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) (a : ℕ) : ℝ :=
  ∑ w : ZMod (3 ^ s), p a w

/-- Marginal residue weight `π_F(w) = ∑_{a ∈ F} p(a, w)`. -/
def syrSlicePi (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) (w : ZMod (3 ^ s)) : ℝ :=
  ∑ a ∈ F, p a w

theorem boundedJointLaw_nonneg (s M a : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ boundedJointLaw s M a w := by
  unfold boundedJointLaw
  split_ifs <;> positivity

private lemma t22L1_norm_twistedStepChar_le_one (θ : ℝ) : ‖twistedStepChar θ‖ ≤ 1 := by
  have hsq : ‖twistedStepChar θ‖ ^ 2 ≤ 1 ^ 2 := by
    rw [twisted_geometric_characteristic_modulus_and_gaussian_decay.2.1 θ, one_pow]
    exact div_le_one_of_le₀ (by linarith [Real.cos_le_one θ]) (by linarith [Real.cos_le_one θ])
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp hsq

private lemma t22L1_projMod3Pow_add_kernel (j r : ℕ) (w : ZMod (3 ^ (j + 1))) :
    projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      projMod3Pow (j + 1) j (Nat.le_succ j) w := by
  rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma t22L1_step_l1_contraction (j : ℕ) (θ : ℝ) {C_step : ℝ}
    (hstep : ∑ w : ZMod (3 ^ (j + 1)),
      ‖syrTwistedDist (j + 1) θ w -
        (1 / 3 : ℂ) * twistedStepChar θ *
          syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
      C_step / (((j + 1 : ℕ) : ℝ) ^ 2)) :
    ∑ w : ZMod (3 ^ (j + 1)), ‖syrTwistedDist (j + 1) θ w‖ ≤
      ‖twistedStepChar θ‖ * (∑ u : ZMod (3 ^ j), ‖syrTwistedDist j θ u‖) +
        C_step / (((j + 1 : ℕ) : ℝ) ^ 2) := by
  let proj := projMod3Pow (j + 1) j (Nat.le_succ j)
  have htri : ∀ w : ZMod (3 ^ (j + 1)),
      ‖syrTwistedDist (j + 1) θ w‖ ≤
        ‖(1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖ +
          ‖syrTwistedDist (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖ := fun w => by
    have h := norm_add_le ((1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w))
      (syrTwistedDist (j + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w))
    rwa [add_sub_cancel] at h
  have hsum_proj : ∑ w : ZMod (3 ^ (j + 1)),
      ‖(1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖ =
      ‖twistedStepChar θ‖ * ∑ u : ZMod (3 ^ j), ‖syrTwistedDist j θ u‖ := by
    have hpt : ∀ w, ‖(1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖ =
        (‖twistedStepChar θ‖ / 3) * ‖syrTwistedDist j θ (proj w)‖ := fun w => by
      rw [norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    have h3u : ∑ w : ZMod (3 ^ (j + 1)), ‖syrTwistedDist j θ (proj w)‖ =
        3 * ∑ u : ZMod (3 ^ j), ‖syrTwistedDist j θ u‖ := by
      have hmrg : ∀ u : ZMod (3 ^ j),
          (marginal3C (j + 1) j (Nat.le_succ j)
            (fun w => (‖syrTwistedDist j θ (proj w)‖ : ℂ)) u).re =
          3 * ‖syrTwistedDist j θ u‖ := by
        intro u
        let w₀ : ZMod (3 ^ (j + 1)) := (u.val : ZMod (3 ^ (j + 1)))
        have hpw₀ : proj w₀ = u := by simp [proj, w₀]
        have hfib := congrArg Complex.re
          (sum_fiber_eq_marginal3C j (fun w => (‖syrTwistedDist j θ (proj w)‖ : ℂ)) w₀)
        rw [hpw₀, Complex.re_sum] at hfib
        have hconst : ∀ r ∈ Finset.range 3,
            ((‖syrTwistedDist j θ (proj (w₀ + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))))‖ : ℂ)).re =
            ‖syrTwistedDist j θ u‖ := fun r _ => by
          rw [t22L1_projMod3Pow_add_kernel, hpw₀, Complex.ofReal_re]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfib
        push_cast at hfib; exact hfib.symm
      calc ∑ w : ZMod (3 ^ (j + 1)), ‖syrTwistedDist j θ (proj w)‖
          = ∑ u : ZMod (3 ^ j), (marginal3C (j + 1) j (Nat.le_succ j)
              (fun w => (‖syrTwistedDist j θ (proj w)‖ : ℂ)) u).re := by
            unfold marginal3C
            simp_rw [Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hite : (∑ u : ZMod (3 ^ j),
                (if proj w = u then (‖syrTwistedDist j θ (proj w)‖ : ℂ) else 0).re) =
                ∑ u : ZMod (3 ^ j), if u = proj w then ‖syrTwistedDist j θ (proj w)‖ else 0 :=
              Finset.sum_congr rfl fun u _ => by
                by_cases h1 : proj w = u
                · simp [h1]
                · have h2 : u ≠ proj w := fun h => h1 h.symm
                  simp [h1, h2]
            rw [hite, Finset.sum_ite_eq' Finset.univ]; simp
        _ = 3 * ∑ u : ZMod (3 ^ j), ‖syrTwistedDist j θ u‖ := by
            simp_rw [hmrg, ← Finset.mul_sum]
    rw [h3u]; ring
  calc ∑ w : ZMod (3 ^ (j + 1)), ‖syrTwistedDist (j + 1) θ w‖
      ≤ (∑ w : ZMod (3 ^ (j + 1)), ‖(1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖) +
          ∑ w : ZMod (3 ^ (j + 1)), ‖syrTwistedDist (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist j θ (proj w)‖ := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun w _ => htri w
    _ ≤ ‖twistedStepChar θ‖ * (∑ u : ZMod (3 ^ j), ‖syrTwistedDist j θ u‖) +
          C_step / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hsum_proj]; exact add_le_add le_rfl hstep

/-- **Unconditional Multiscale `k₀ = s / 2` `L¹` Sub-Gaussian Decay.** -/
theorem unconditional_twisted_multiscale_l1_gaussian :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (s : ℕ), 1 ≤ s → ∀ (θ : ℝ), |θ| ≤ Real.pi →
      ∑ w : ZMod (3 ^ s), ‖syrTwistedDist s θ w‖ ≤
        Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) + 4 * C_step / (s : ℝ) := by
  obtain ⟨C_step, hCs_pos, hstep⟩ := unconditional_twisted_liftDiffC_l1_inv_sq_decay
  refine ⟨C_step, hCs_pos, fun s hs θ hθ => ?_⟩
  let L : ℕ → ℝ := fun k => ∑ w : ZMod (3 ^ k), ‖syrTwistedDist k θ w‖
  have htel : ∀ k₀ d : ℕ,
      L (k₀ + d) ≤ ‖twistedStepChar θ‖ ^ d * L k₀ +
        ∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2) := by
    intro k₀ d; induction d with
    | zero => simp
    | succ d ih =>
      have hc := t22L1_step_l1_contraction (k₀ + d) θ (hstep θ (k₀ + d))
      change L (k₀ + d + 1) ≤ ‖twistedStepChar θ‖ * L (k₀ + d) +
        C_step / (((k₀ + d + 1 : ℕ) : ℝ) ^ 2) at hc
      have hmul := mul_le_mul_of_nonneg_left ih (norm_nonneg (twistedStepChar θ))
      rw [mul_add, ← mul_assoc, ← pow_succ'] at hmul
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hτ1 : ‖twistedStepChar θ‖ *
          (∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2)) ≤
          ∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_of_le_one_left hsum_nn (t22L1_norm_twistedStepChar_le_one θ)
      rw [Nat.add_succ, Finset.sum_range_succ]
      linarith
  set k₀ : ℕ := s / 2
  set d : ℕ := s - k₀
  have hkd : k₀ + d = s := by omega
  have h2d : s ≤ 2 * d := by omega
  have hLk0 : L k₀ ≤ 1 := sum_norm_syrTwistedDist_le_one k₀ θ
  have hmain := htel k₀ d
  rw [hkd] at hmain
  have hterm1 : ‖twistedStepChar θ‖ ^ d * L k₀ ≤
      Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
    have h1 : ‖twistedStepChar θ‖ ^ d * L k₀ ≤ ‖twistedStepChar θ‖ ^ d :=
      mul_le_of_le_one_right (by positivity) hLk0
    have hgauss := twisted_geometric_characteristic_modulus_and_gaussian_decay.2.2 θ hθ
    have hτ_sq : ‖twistedStepChar θ‖ ^ 2 ≤ Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2)) :=
      hgauss.1.trans hgauss.2
    have hsq_le : (‖twistedStepChar θ‖ ^ d) ^ 2 ≤
        (Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ 2 := by
      have hlhs : (‖twistedStepChar θ‖ ^ d) ^ 2 = (‖twistedStepChar θ‖ ^ 2) ^ d := by
        rw [← pow_mul, mul_comm, pow_mul]
      rw [hlhs]
      calc (‖twistedStepChar θ‖ ^ 2) ^ d
          ≤ (Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ d :=
            pow_le_pow_left₀ (by positivity) hτ_sq d
        _ = Real.exp (-((8 * (d : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-((4 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hsd : (s : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast h2d
            have hc_nn : 0 ≤ θ ^ 2 / (9 * Real.pi ^ 2) := by positivity
            have := mul_le_mul_of_nonneg_right (by linarith : 4 * (s : ℝ) ≤ 8 * (d : ℝ)) hc_nn
            linarith [show (4 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2 =
              (4 * (s : ℝ)) * (θ ^ 2 / (9 * Real.pi ^ 2)) by ring,
              show (8 * (d : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2 =
              (8 * (d : ℝ)) * (θ ^ 2 / (9 * Real.pi ^ 2)) by ring]
        _ = (Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    exact h1.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq_le)
  have hterm2 : (∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2)) ≤
      4 * C_step / (s : ℝ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hpt : ∀ i ∈ Finset.range d,
        C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * C_step / ((s : ℝ) ^ 2) := by
      intro i _
      have h2kr : (s : ℝ) / 2 ≤ ((k₀ + i + 1 : ℕ) : ℝ) := by
        have : (s : ℝ) ≤ 2 * ((k₀ + i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * (k₀ + i + 1))
        linarith
      have hsq : ((s : ℝ) ^ 2) / 4 ≤ ((k₀ + i + 1 : ℕ) : ℝ) ^ 2 := by
        calc ((s : ℝ) ^ 2) / 4 = ((s : ℝ) / 2) ^ 2 := by ring
          _ ≤ ((k₀ + i + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2kr 2
      calc C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2)
          ≤ C_step / (((s : ℝ) ^ 2) / 4) := div_le_div_of_nonneg_left hCs_pos.le (by positivity) hsq
        _ = 4 * C_step / ((s : ℝ) ^ 2) := by ring
    have hd_le : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : d ≤ s)
    calc ∑ i ∈ Finset.range d, C_step / (((k₀ + i + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ _i ∈ Finset.range d, 4 * C_step / ((s : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (d : ℝ) * (4 * C_step / ((s : ℝ) ^ 2)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (s : ℝ) * (4 * C_step / ((s : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = 4 * C_step / (s : ℝ) := by field_simp [hs_pos.ne']
  exact hmain.trans (add_le_add hterm1 hterm2)

theorem centeredDFTAngle_abs_and_exp (M r a : ℕ) (hM : 1 ≤ M) (hr : r < M) :
    |centeredDFTAngle M r| ≤ Real.pi ∧
      Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) =
        Complex.exp (((centeredDFTAngle M r * (a : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_neC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold centeredDFTAngle
  split_ifs with h2r
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ hM_pos]
      have hr2 : 2 * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2r
      nlinarith [Real.pi_pos]
    · congr 1; push_cast; field_simp [hM_neC]
  · have hgt : (M : ℝ) < 2 * (r : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h2r
    have hr_lt : (r : ℝ) < (M : ℝ) := by exact_mod_cast hr
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hM_pos.le),
        ← neg_div, div_le_iff₀ hM_pos]
      nlinarith [Real.pi_pos]
    · have harg : 2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ) =
          (((2 * Real.pi * ((r : ℝ) - (M : ℝ)) / (M : ℝ) * (a : ℝ) : ℝ) : ℂ) * Complex.I) +
            (a : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_neC]; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem dft_gaussian_sum_le (s : ℕ) (hs : 1 ≤ s) :
    let M := 3 * s + 1
    (1 / (M : ℝ)) * (∑ r ∈ Finset.range M,
      Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2))) ≤
      12 / Real.sqrt (s : ℝ) := by
  intro M
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hM_le_4s : (M : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast (show 3 * s + 1 ≤ 4 * s by omega)
  have hhalf_sum : ∀ S_sub : Finset ℕ,
      (∃ f : ℕ → ℕ, Set.InjOn f S_sub ∧ ∀ r ∈ S_sub,
        f r ∈ Finset.range M ∧
          (centeredDFTAngle M r) ^ 2 = 4 * Real.pi ^ 2 * (f r : ℝ) ^ 2 / (M : ℝ) ^ 2) →
      (∑ r ∈ S_sub, Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2))) ≤
        18 * Real.sqrt (s : ℝ) := by
    intro S_sub ⟨f, hinj, hf⟩
    have hrew : (∑ r ∈ S_sub,
        Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2))) ≤
        ∑ k ∈ Finset.range M, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) := by
      have hpt : ∀ r ∈ S_sub,
          Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2)) ≤
            Real.exp (-((f r : ℝ) ^ 2 / (18 * (s : ℝ)))) := by
        intro r hr
        rw [(hf r hr).2]
        apply Real.exp_le_exp.mpr
        have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        have heq : (2 * (s : ℝ) / (9 * Real.pi ^ 2)) *
            (4 * Real.pi ^ 2 * (f r : ℝ) ^ 2 / (M : ℝ) ^ 2) =
            (8 * (s : ℝ) * (f r : ℝ) ^ 2) / (9 * (M : ℝ) ^ 2) := by field_simp [hpi_ne]; ring
        rw [heq]
        have hden : 9 * (M : ℝ) ^ 2 ≤ 9 * (4 * (s : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_pos.le hM_le_4s 2) (by norm_num)
        have hdiv : (f r : ℝ) ^ 2 / (18 * (s : ℝ)) ≤
            (8 * (s : ℝ) * (f r : ℝ) ^ 2) / (9 * (M : ℝ) ^ 2) := by
          calc (f r : ℝ) ^ 2 / (18 * (s : ℝ))
              = (8 * (s : ℝ) * (f r : ℝ) ^ 2) / (9 * (4 * (s : ℝ)) ^ 2) := by
                field_simp [hs_pos.ne']; ring
            _ ≤ (8 * (s : ℝ) * (f r : ℝ) ^ 2) / (9 * (M : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        linarith
      calc ∑ r ∈ S_sub, Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2))
          ≤ ∑ r ∈ S_sub, Real.exp (-((f r : ℝ) ^ 2 / (18 * (s : ℝ)))) := Finset.sum_le_sum hpt
        _ = ∑ k ∈ S_sub.image f, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) :=
            (Finset.sum_image
              (f := fun k : ℕ => Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ))))) hinj).symm
        _ ≤ ∑ k ∈ Finset.range M, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩; exact (hf r hr).1)
              (fun _ _ _ => Real.exp_nonneg _)
    refine hrew.trans ?_
    set K₀ : ℕ := 5 * (Nat.sqrt s + 1)
    have hK₀_r : Real.sqrt (s : ℝ) ≤ (Nat.sqrt s + 1 : ℝ) := by
      have hlt : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt s).le
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩).trans_eq (by push_cast; rfl)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
    have hK₀_ub : (K₀ : ℝ) ≤ 10 * Real.sqrt (s : ℝ) := by
      have hns : (Nat.sqrt s : ℝ) ≤ Real.sqrt (s : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le s)
      dsimp [K₀]; push_cast; linarith
    have hpt_rat : ∀ k : ℕ, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) ≤
        1 / (1 + (k : ℝ) ^ 2 / (18 * (s : ℝ))) := fun k => by
      have hx : 0 ≤ (k : ℝ) ^ 2 / (18 * (s : ℝ)) := by positivity
      have hexp := Real.add_one_le_exp ((k : ℝ) ^ 2 / (18 * (s : ℝ)))
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by linarith)).mpr (by linarith)
    by_cases hMK : M ≤ K₀ + 1
    · calc ∑ k ∈ Finset.range M, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ))))
          ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (k : ℝ) ^ 2 / (18 * (s : ℝ)) := by positivity
              linarith)
        _ = (M : ℝ) := by simp
        _ ≤ (K₀ : ℝ) + 1 := by exact_mod_cast hMK
        _ ≤ 18 * Real.sqrt (s : ℝ) := by linarith
    · have hK_lt : K₀ + 1 ≤ M := by omega
      have hpart : Finset.range M = Finset.range (K₀ + 1) ∪ Finset.Ico (K₀ + 1) M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (K₀ + 1)) (Finset.Ico (K₀ + 1) M) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hhead : ∑ k ∈ Finset.range (K₀ + 1), Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) ≤
          (K₀ : ℝ) + 1 := by
        calc ∑ k ∈ Finset.range (K₀ + 1), Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ))))
            ≤ ∑ _k ∈ Finset.range (K₀ + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => Real.exp_le_one_iff.mpr (by
                have : 0 ≤ (k : ℝ) ^ 2 / (18 * (s : ℝ)) := by positivity
                linarith)
          _ = (K₀ : ℝ) + 1 := by simp
      have htail_pt : ∀ k ∈ Finset.Ico (K₀ + 1) M,
          Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) ≤
            (18 * (s : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        intro k hk
        have hk_ge : K₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by dsimp [K₀] at hk_ge; omega : 0 < k)
        have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by dsimp [K₀] at hk_ge; omega : 0 < k - 1)
        have h1 : 1 / (1 + (k : ℝ) ^ 2 / (18 * (s : ℝ))) ≤ (18 * (s : ℝ)) / ((k : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h18_ne : (18 * (s : ℝ)) ≠ 0 := by positivity
          rw [one_mul, mul_add, mul_one, mul_div_cancel₀ _ h18_ne]; linarith
        have h2 : 1 / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by dsimp [K₀] at hk_ge; omega : 1 ≤ k), Nat.cast_one]
          rw [hsub] at hkm1_pos ⊢
          rw [div_sub_div _ _ hkm1_pos.ne' hk_pos.ne']
          have hprod : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          rw [show (1 * (k : ℝ) - ((k : ℝ) - 1) * 1) = (1 : ℝ) by ring]
          exact one_div_le_one_div_of_le (mul_pos hkm1_pos hk_pos) hprod
        calc Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ))))
            ≤ (18 * (s : ℝ)) * (1 / ((k : ℝ) ^ 2)) := by
              linarith [(hpt_rat k).trans h1, show (18 * (s : ℝ)) / ((k : ℝ) ^ 2) =
                (18 * (s : ℝ)) * (1 / ((k : ℝ) ^ 2)) by ring]
          _ ≤ (18 * (s : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have htel_ico : ∀ n : ℕ, K₀ + 1 ≤ n →
          ∑ k ∈ Finset.Ico (K₀ + 1) n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
            1 / (K₀ : ℝ) - 1 / ((n - 1 : ℕ) : ℝ) := by
        intro n hn; induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ih, show (m + 1 - 1 : ℕ) = m by omega]; ring
      have htail : ∑ k ∈ Finset.Ico (K₀ + 1) M, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ)))) ≤
          4 * Real.sqrt (s : ℝ) := by
        calc ∑ k ∈ Finset.Ico (K₀ + 1) M, Real.exp (-((k : ℝ) ^ 2 / (18 * (s : ℝ))))
            ≤ (18 * (s : ℝ)) * ∑ k ∈ Finset.Ico (K₀ + 1) M,
                (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum htail_pt
          _ = (18 * (s : ℝ)) * (1 / (K₀ : ℝ) - 1 / ((M - 1 : ℕ) : ℝ)) := by rw [htel_ico M hK_lt]
          _ ≤ (18 * (s : ℝ)) / (K₀ : ℝ) := by
              have : 0 ≤ (18 * (s : ℝ)) * (1 / ((M - 1 : ℕ) : ℝ)) := by positivity
              rw [mul_sub, mul_one_div]; linarith
          _ ≤ 4 * Real.sqrt (s : ℝ) := by
              have hK5 : 5 * Real.sqrt (s : ℝ) ≤ (K₀ : ℝ) := by dsimp [K₀]; push_cast; linarith [hK₀_r]
              rw [div_le_iff₀ (by linarith [Real.sqrt_pos.mpr hs_pos])]
              nlinarith [Real.mul_self_sqrt hs_pos.le]
      linarith
  let S_lo := (Finset.range M).filter (fun r => 2 * r ≤ M)
  let S_hi := (Finset.range M).filter (fun r => ¬ 2 * r ≤ M)
  have hpart : Finset.range M = S_lo ∪ S_hi := by
    ext r; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hr => by by_cases h : 2 * r ≤ M <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr ⟨hr, h⟩],
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hlo := hhalf_sum S_lo
    ⟨id, fun _ _ _ _ h => h, fun r hr => ⟨(Finset.mem_filter.mp hr).1, by
      unfold centeredDFTAngle; simp [(Finset.mem_filter.mp hr).2]; ring⟩⟩
  have hhi := hhalf_sum S_hi
    ⟨fun r => M - r, fun r₁ h₁ r₂ h₂ heq => by
      dsimp at heq
      have := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1; dsimp [M] at *; omega,
     fun r hr => ⟨Finset.mem_range.mpr (by
        rcases Finset.mem_filter.mp hr with ⟨hrM, hnot⟩
        have := Finset.mem_range.mp hrM; dsimp [M] at *; omega), by
      rcases Finset.mem_filter.mp hr with ⟨hrM, hnot⟩
      unfold centeredDFTAngle; simp only [hnot, ↓reduceIte]
      rw [Nat.cast_sub (Finset.mem_range.mp hrM).le]; ring⟩⟩
  rw [hpart, Finset.sum_union hdisj]
  have h3s_le : 3 * (s : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ hM_pos (Real.sqrt_pos.mpr hs_pos)]
  nlinarith [hlo, hhi, Real.mul_self_sqrt hs_pos.le, Real.sqrt_pos.mpr hs_pos]

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | TwistedMultiscaleL1Core.lean | Approved | 2026-12-07 -/
