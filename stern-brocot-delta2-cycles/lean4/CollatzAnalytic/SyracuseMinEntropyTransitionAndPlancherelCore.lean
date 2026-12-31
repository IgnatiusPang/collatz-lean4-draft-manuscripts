/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseMinEntropyTransitionBase
import CollatzAnalytic.SyracusePlancherelAutocorrelationBase
import CollatzAnalytic.SyracuseFourthMomentBase
import CollatzAnalytic.SyracuseFibreOscillationBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Tactic

/-!
# Syracuse Min-Entropy Transition, Plancherel Autocorrelation, and Oscillation Core (`SB #753`)

Unconditional, non-closing (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`)
bundle theorem uniting Pillars 1, 2, 3a, and 3b of `SB #753` together with multi-foil separation
witnesses (`3x + 1` subcritical/critical/supercritical regimes and trivial cycle `1`, `3x + 5`
cycles `1` and `5`, `3x - 1` cycles `5` and `17`, and `5x + 1` cycle `13` plus `twinRootS 5`
slope separation).

Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`,
zero legacy `#613/#614/#689` hubs.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Explicit Odd-Map Step Helpers for Multi-Foil Witnesses -/

/-- Exact odd affine map step `n ↦ (a * n + c) / 2^v` on `ℤ`. -/
private def oddAffStep (a c : ℤ) (v : ℕ) (n : ℤ) : ℤ := (a * n + c) / (2 ^ v : ℤ)

/-- Helper verifying `(a * n + c) = 2^v * m` for exact odd-map transition proofs. -/
private lemma oddAffStep_eq_of_mul {a c n m : ℤ} {v : ℕ} (h : a * n + c = (2 ^ v : ℤ) * m) :
    oddAffStep a c v n = m := by
  unfold oddAffStep; rw [h, Int.mul_ediv_cancel_left _ (by positivity)]

/-! ## Section 2: Multi-Foil and Non-Vacuity Witnesses -/

/-- Foil 1: `3x + 1` regime trichotomy across subcritical (`α = 1/50, 1/10, 1/2`),
critical (`α = log_2(3/2)`), and supercritical (`α = 3/4, 1`), plus the trivial cycle `1`. -/
theorem sb753_foil_3x1_regime_trichotomy :
    ((1 / 50 : ℝ) < syracuseAlphaCrit ∧ 3 < syracuseGamma (1 / 50) ∧ 3 / syracuseGamma (1 / 50) < 1) ∧
    ((1 / 10 : ℝ) < syracuseAlphaCrit ∧ 3 < syracuseGamma (1 / 10) ∧ 3 / syracuseGamma (1 / 10) < 1) ∧
    ((1 / 2 : ℝ) < syracuseAlphaCrit ∧ 3 < syracuseGamma (1 / 2) ∧ 3 / syracuseGamma (1 / 2) < 1) ∧
    (syracuseGamma syracuseAlphaCrit = 3 ∧ 3 / syracuseGamma syracuseAlphaCrit = 1) ∧
    (syracuseAlphaCrit < (3 / 4 : ℝ) ∧ 1 < 3 / syracuseGamma (3 / 4)) ∧
    (syracuseAlphaCrit < (1 : ℝ) ∧ 1 < 3 / syracuseGamma 1) ∧
    (oddAffStep 3 1 2 1 = 1 ∧ 3 * (1 : ℤ) + 1 = 4) := by
  have hsub : ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      α < syracuseAlphaCrit ∧ 3 < syracuseGamma α ∧ 3 / syracuseGamma α < 1 := fun α hα hle => by
    have ⟨hlt, hgam⟩ := subcritical_half_band α hα hle
    exact ⟨hlt, hgam, (div_lt_one (by linarith)).mpr hgam⟩
  have hci := critical_point_identities
  have h34_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 2 / 3 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hpow4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = 1 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    by_contra h; push Not at h
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) h 4
    rw [hpow4] at this; norm_num at this
  have h34_sup : syracuseAlphaCrit < (3 / 4 : ℝ) := two_rpow_neg_lt_two_thirds_iff.mp h34_lt
  have h1_sup : syracuseAlphaCrit < (1 : ℝ) := hci.2.1
  refine ⟨hsub (1 / 50) (by norm_num) (by norm_num),
    hsub (1 / 10) (by norm_num) (by norm_num),
    hsub (1 / 2) (by norm_num) (by norm_num),
    ⟨hci.2.2.2.1, by rw [hci.2.2.2.1]; norm_num⟩,
    ⟨h34_sup, (supercritical_exponential_blowup (3 / 4) h34_sup).1⟩,
    ⟨h1_sup, (supercritical_exponential_blowup 1 h1_sup).1⟩,
    ⟨oddAffStep_eq_of_mul (by norm_num), by norm_num⟩⟩

/-- Foil 2: Carry-sign and residue separation (`3x + 5` with `3 ∤ 5` has positive odd cycles `1`
and `5`; `3x - 1` with `3 ∤ -1` has non-trivial positive odd cycles `5 → 7 → 5` and
`17 → 25 → 37 → 55 → 41 → 61 → 91 → 17`). -/
theorem sb753_foil_3x5_and_3x_neg1_cycles :
    (¬ ((3 : ℤ) ∣ 5) ∧ oddAffStep 3 5 3 1 = 1 ∧ oddAffStep 3 5 2 5 = 5) ∧
    (¬ ((3 : ℤ) ∣ -1) ∧
      oddAffStep 3 (-1) 1 5 = 7 ∧ oddAffStep 3 (-1) 2 7 = 5 ∧
      oddAffStep 3 (-1) 1 17 = 25 ∧ oddAffStep 3 (-1) 1 25 = 37 ∧
      oddAffStep 3 (-1) 1 37 = 55 ∧ oddAffStep 3 (-1) 2 55 = 41 ∧
      oddAffStep 3 (-1) 1 41 = 61 ∧ oddAffStep 3 (-1) 1 61 = 91 ∧
      oddAffStep 3 (-1) 4 91 = 17) := by
  exact ⟨⟨by decide, oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num)⟩,
    ⟨by decide,
      oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num),
      oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num),
      oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num),
      oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num),
      oddAffStep_eq_of_mul (by norm_num)⟩⟩

/-- Foil 3: `5x + 1` slope separation via `TwinRootElementaryBoundsBase`: at the unique twin root
`s_*(5) ∈ (0, 1)`, `5 * (1 - 2^{-s_*(5)}) = (5 / 2)^{s_*(5)} > 1`, strictly opposite to every
subcritical `p = 3` point `3 * (1 - 2^{-α}) < 1`, plus the literal `5x + 1` cycle
`13 → 33 → 83 → 13`. -/
theorem sb753_foil_5x1_slope_separation :
    0 < twinRootS 5 ∧ twinRootS 5 < 1 ∧
    (2 : ℝ) ^ twinRootS 5 - 1 = (5 : ℝ) ^ (twinRootS 5 - 1) ∧
    5 * (1 - (2 : ℝ) ^ (-twinRootS 5)) = ((5 : ℝ) / 2) ^ twinRootS 5 ∧
    1 < 5 * (1 - (2 : ℝ) ^ (-twinRootS 5)) ∧
    (∀ α : ℝ, 0 < α → α < syracuseAlphaCrit → 3 * (1 - (2 : ℝ) ^ (-α)) < 1) ∧
    (oddAffStep 5 1 1 13 = 33 ∧ oddAffStep 5 1 1 33 = 83 ∧ oddAffStep 5 1 5 83 = 13) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have h2s_pos : 0 < (2 : ℝ) ^ twinRootS 5 := Real.rpow_pos_of_pos (by norm_num) _
  have heq_slope : 5 * (1 - (2 : ℝ) ^ (-twinRootS 5)) = ((5 : ℝ) / 2) ^ twinRootS 5 := by
    have hpow : (5 : ℝ) * ((2 : ℝ) ^ twinRootS 5 - 1) = (5 : ℝ) ^ twinRootS 5 := by
      rw [hs.2.2.1]; norm_num; rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 5), Real.rpow_one]
      field_simp [(by norm_num : (5 : ℝ) ≠ 0)]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2), ← hpow]
    field_simp [h2s_pos.ne']
  have hgt1 : 1 < 5 * (1 - (2 : ℝ) ^ (-twinRootS 5)) := by
    rw [heq_slope]; exact Real.one_lt_rpow (by norm_num) hs.1
  have hp3_sub : ∀ α : ℝ, 0 < α → α < syracuseAlphaCrit → 3 * (1 - (2 : ℝ) ^ (-α)) < 1 :=
    fun α hα hcrit => by
      have hz := two_rpow_neg_gt_two_thirds_iff.mpr hcrit; linarith
  exact ⟨hs.1, hs.2.1, hs.2.2.1, heq_slope, hgt1, hp3_sub,
    ⟨oddAffStep_eq_of_mul (by norm_num), oddAffStep_eq_of_mul (by norm_num),
      oddAffStep_eq_of_mul (by norm_num)⟩⟩

/-- Non-vacuity witness instantiating the pure-`Finset` `R_∞` and `R_2` shell transfer lemmas
on `S = Finset.range 4`, `G = Finset.range 3`, uniform weight `1/4`, and indicator `f`. -/
theorem sb753_shell_transfer_nonvacuity :
    ∃ (S G : Finset ℕ) (w f : ℕ → ℝ),
      S.Nonempty ∧ G ⊆ S ∧ (∀ x ∈ S, 0 ≤ w x) ∧ ∑ x ∈ S, w x = 1 ∧
      (0 < (1 - (1 : ℝ) * (1 / 4)) * 1 ∧ (1 - (1 : ℝ) * (1 / 4)) * 1 ≤ ∑ x ∈ S, w x * f x) ∧
      (0 < (1 - Real.sqrt ((1 : ℝ) * (1 / 4))) * 1 ∧
        (1 - Real.sqrt ((1 : ℝ) * (1 / 4))) * 1 ≤ ∑ x ∈ S, w x * f x) := by
  let S : Finset ℕ := Finset.range 4
  let G : Finset ℕ := Finset.range 3
  let w : ℕ → ℝ := fun _ => 1 / 4
  let f : ℕ → ℝ := fun x => if x < 3 then 1 else 0
  have hS : S.Nonempty := ⟨0, by decide⟩
  have hGS : G ⊆ S := Finset.range_mono (by decide)
  have hw_nn : ∀ x ∈ S, 0 ≤ w x := fun _ _ => by dsimp [w]; norm_num
  have hw_sum : ∑ x ∈ S, w x = 1 := by simp [S, w]
  have hf_nn : ∀ x ∈ S, 0 ≤ f x := fun _ _ => by dsimp [f]; split_ifs <;> norm_num
  have hf_good : ∀ x ∈ G, (1 : ℝ) ≤ f x := fun x hx => by
    have : x < 3 := Finset.mem_range.mp hx; simp [f, this]
  have hbad : ((S \ G).card : ℝ) ≤ (1 / 4 : ℝ) * (S.card : ℝ) := by
    have hc : (S \ G).card = 1 := by decide
    have hcs : S.card = 4 := by decide
    rw [hc, hcs]; norm_num
  have hinf := shell_r_inf_uniform_floor S G w f 1 (1 / 4) 1 hS hGS hw_nn hw_sum
    (fun _ _ => by simp [S, w]) hf_nn hf_good hbad (by norm_num) (by norm_num) (by norm_num)
  have hr2 := shell_r2_cs_uniform_floor S G w f 1 (1 / 4) 1 hS hGS hw_nn hw_sum
    (by simp [S, w]; norm_num) hf_nn hf_good hbad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨S, G, w, f, hS, hGS, hw_nn, hw_sum, hinf, hr2⟩

/-! ## Section 3: Principal Bundle Theorem (`SB #753`) -/

/-- Principal `SB #753` bundle theorem integrating:
1. Pillar 1: min-entropy critical transition at `α = log_2(3/2)` (`SyracuseMinEntropyTransitionBase`);
2. Pillar 2: zero-leakage Plancherel affine autocorrelation & real-cone pullback blowup
   (`SyracusePlancherelAutocorrelationBase`);
3. Pillar 3a: exact finite-`M` primitive fourth moment, strict third/fourth bounds, asymptotic
   limit `E_4(2^{-α})`, and zero-`native_decide` rational `k_0 = 2` certificate
   (`SyracuseFourthMomentBase`);
4. Pillar 3b: three-element fibre oscillation exact bound, exact finite-`M` `k = 1` formula,
   and universal all-`k` fibre-oscillation limit strictly exceeding `2 / (1 + 2^{-α}) > 1`
   (`SyracuseFibreOscillationBase`);
5. Multi-foil and non-vacuity witnesses (`3x + 1`, `3x + 5`, `3x - 1`, `5x + 1` via
   `TwinRootElementaryBoundsBase`, and concrete `Finset` shell transfers).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem sb753_syracuse_min_entropy_plancherel_and_oscillation_core :
    -- Pillar 1: critical transition at α = log_2(3/2)
    (0 < syracuseAlphaCrit ∧ syracuseAlphaCrit < 1 ∧
      (2 : ℝ) ^ (-syracuseAlphaCrit) = 2 / 3 ∧
      syracuseGamma syracuseAlphaCrit = 3 ∧
      syracuseMinEntropy syracuseAlphaCrit = Real.log 3) ∧
    (∀ α : ℝ, 0 < α → α < syracuseAlphaCrit →
      3 < syracuseGamma α ∧ Real.log 3 < syracuseMinEntropy α ∧
        (∀ L : ℕ, 1 ≤ L → ∀ a : Fin L → ℕ, (∀ i, 1 ≤ a i) →
          (3 : ℝ) ^ L * syracuseWordWeight α a ≤ (3 / syracuseGamma α) ^ L ∧
            (3 / syracuseGamma α) ^ L < 1) ∧
        Tendsto (fun L : ℕ =>
          ∑ t : Fin L, (3 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1))
          atTop (nhds 0)) ∧
    ((∀ L : ℕ, (3 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit (L := L) (fun _ => 1) = 1) ∧
      (∀ L : ℕ, ∑ t : Fin L,
          (3 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit (fun i => if i = t then 2 else 1) =
        (2 / 3 : ℝ) * (L : ℝ)) ∧
      (∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1)) ∧
      (∀ M : ℕ, 1 ≤ M →
        873 / 665 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1)) ∧
      (∀ c₀ : ℝ, 0 < c₀ →
        (∀ M : ℕ, 2 ≤ M →
          c₀ ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 11)) →
        ∀ M : ℕ, 2 ≤ M →
          1 + (16 / 81 : ℝ) * c₀ * ((M - 2 : ℕ) : ℝ) ≤
            normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1))) ∧
    (∀ α : ℝ, syracuseAlphaCrit < α →
      1 < 3 / syracuseGamma α ∧
        (∀ M : ℕ, (3 / syracuseGamma α) ^ M ≤
          normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1)) ∧
        Tendsto (fun M : ℕ => normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1))
          atTop atTop) ∧
    (∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        (minSyracuseDensity 3 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ)))) ∧
    -- Pillar 2: zero-leakage Plancherel affine autocorrelation & real-cone pullback blowup
    (∀ M : ℕ, 2 ≤ M → ∀ δ : ℕ → ℝ, ZeroFibreSum3 M δ →
      (∀ m' : ℕ, 3 ∣ m' → syracusePreSpectrum M δ m' = 0) ∧
      (∀ m' : ℕ, syracusePreSpectrum M δ (m' + 3 ^ M) = syracusePreSpectrum M δ m') ∧
      (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 2 =
        (9 / ((2 * 3 ^ M : ℕ) : ℝ)) * affineAutocorr3 M δ 1) ∧
      (∑ m' ∈ primModes3Pow (M + 1), ‖syracusePreSpectrum M δ m'‖ ^ 4 =
        (81 / ((2 * 3 ^ M : ℕ) : ℝ) ^ 3) * ∑ t ∈ subH3Pow M, (affineAutocorr3 M δ t) ^ 2) ∧
      affineAutocorr3 M δ (1 + 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1 ∧
      affineAutocorr3 M δ (1 + 2 * 3 ^ M) = -(1 / 2) * affineAutocorr3 M δ 1) ∧
    (∀ M : ℕ, 2 ≤ M →
      let δ_pull : ℕ → ℝ := fun w => (chi3Pow (M + 1) 1 ((3 * w + 1) % 3 ^ (M + 1))).re
      (∀ w, -1 ≤ δ_pull w ∧ δ_pull w ≤ 1) ∧ ZeroFibreSum3 M δ_pull ∧
      0 < affineAutocorr3 M δ_pull 1 ∧ kurtosisPre2 M δ_pull = (1 / 2 : ℝ) * (3 : ℝ) ^ (M - 1)) ∧
    -- Pillar 3a: exact finite-M fourth moment, strict bounds, limit, and k_0 = 2 cert
    (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
      let z : ℝ := (2 : ℝ) ^ (-α)
      let n : ℕ := 2 * 3 ^ (M - 1)
      let t : ℝ := z ^ n
      primMeanLam4 M α = eFour z * ((1 - t ^ 2) / (1 + t + t ^ 2) -
        (n : ℝ) * ((1 - z ^ 2) / (1 + z ^ 2)) * (t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2))) ∧
    (∀ α : ℝ, 0 < α →
      (∀ M : ℕ, 1 ≤ M → primMeanLam4 M α < eFour ((2 : ℝ) ^ (-α))) ∧
      (∀ M : ℕ, 1 ≤ M → primMeanLam3 M α < Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α)))) ∧
      Tendsto (fun M : ℕ => primMeanLam4 M α) atTop (nhds (eFour ((2 : ℝ) ^ (-α))))) ∧
    ((123279 / 125000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 50 : ℝ)) ∧
      (2 : ℝ) ^ (-(1 / 50 : ℝ)) ≤ (986233 / 1000000 : ℝ) ∧
      729 * 30 * (eTwo ((2 : ℝ) ^ (-(1 / 50 : ℝ))) * eFour ((2 : ℝ) ^ (-(1 / 50 : ℝ)))) ≤
        (1123 / 1250 : ℝ) ^ 6 ∧
      (728180 / 1000000 : ℝ) ≤
        (9791 / 10000 - (1123 / 1250) * (139 / 5000) / (1 - 1123 / 1250)) / (1007 / 1000)) ∧
    -- Pillar 3b: three-element fibre oscillation, exact k = 1, and universal all-k limit > 1
    (∀ M : ℕ, 2 ≤ M → ∀ α : ℝ, 0 < α →
      let z := (2 : ℝ) ^ (-α); let n := 2 * 3 ^ (M - 1)
      syracuseFibreOscTheta 1 M α =
        ((1 - z ^ (2 * n)) / (1 + z ^ n + z ^ (2 * n))) * syracuseMaxRowSumS2b α) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, 0 < α →
      (∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta k M α ≤ maxSyracuseDensity k α) ∧
      Tendsto (fun M : ℕ => syracuseFibreOscTheta k M α) atTop (nhds (maxSyracuseDensity k α)) ∧
      (k = 1 → maxSyracuseDensity 1 α = syracuseMaxRowSumS2b α ∧
        2 / (1 + (2 : ℝ) ^ (-α)) < syracuseMaxRowSumS2b α) ∧
      (2 ≤ k → syracuseMod9LowerBound α ≤ maxSyracuseDensity k α ∧
        2 / (1 + (2 : ℝ) ^ (-α)) < syracuseMod9LowerBound α) ∧
      1 < 2 / (1 + (2 : ℝ) ^ (-α))) ∧
    -- Multi-foil witnesses (3x + 1, 3x + 5, 3x - 1, and 5x + 1 twin-root slope separation)
    (oddAffStep 3 1 2 1 = 1 ∧ oddAffStep 3 5 2 5 = 5 ∧
      oddAffStep 3 (-1) 1 5 = 7 ∧ oddAffStep 3 (-1) 2 7 = 5 ∧
      1 < 5 * (1 - (2 : ℝ) ^ (-twinRootS 5)) ∧
      oddAffStep 5 1 1 13 = 33 ∧ oddAffStep 5 1 1 33 = 83 ∧ oddAffStep 5 1 5 83 = 13) := by
  have hcert := z50_rational_k0_2_cert
  have hf1 := sb753_foil_3x1_regime_trichotomy
  have hf2 := sb753_foil_3x5_and_3x_neg1_cycles
  have hf3 := sb753_foil_5x1_slope_separation
  exact ⟨critical_point_identities,
    fun α hα hcrit =>
      let hsc := subcritical_strict_contraction α hα hcrit
      ⟨hsc.1, hsc.2.1, hsc.2.2, subcritical_one_defect_tendsto_zero α hα hcrit⟩,
    ⟨critical_all_one_word_eq_one, critical_one_defect_word_sum_eq,
      critical_syracuse_neg_one_growth.1, critical_syracuse_neg_one_growth.2.1,
      critical_syracuse_neg_one_growth.2.2⟩,
    fun α hcrit => supercritical_exponential_blowup α hcrit,
    fun α hα => p3_fekete_bddAbove hα,
    fun M hM δ hδ =>
      let hp := parseval_l2_and_plancherel_l4 M hM δ hδ
      let hc := fibre_coset_autocorr_and_kurtosis M hM δ hδ
      ⟨fun m' hm' => zero_non_primitive_leakage M hM δ hδ m' hm',
        fun m' => quadratic_symmetry M hM δ m',
        hp.1, hp.2, hc.1, hc.2.1⟩,
    fun M hM => real_cone_pullback_blowup M hM,
    fun M hM α hα => exact_finite_M_fourth_moment M hM hα,
    fun α hα => strict_fourth_and_third_moment_bounds hα,
    ⟨hcert.1, hcert.2.1, hcert.2.2.2.1, hcert.2.2.2.2.2⟩,
    fun M hM α hα => k1_exact_finite_M_oscillation M hM hα,
    fun k hk α hα => universal_all_k_oscillation_limit_gt_one k hk hα,
    ⟨hf1.2.2.2.2.2.2.1, hf2.1.2.2, hf2.2.2.1, hf2.2.2.2.1,
      hf3.2.2.2.2.1, hf3.2.2.2.2.2.2.1, hf3.2.2.2.2.2.2.2.1, hf3.2.2.2.2.2.2.2.2⟩⟩

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseMinEntropyTransitionAndPlancherelCore.lean | Approved | 2026-12-31
-/
