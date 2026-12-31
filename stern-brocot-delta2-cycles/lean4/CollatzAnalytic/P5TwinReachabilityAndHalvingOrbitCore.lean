/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.P5TwinFullUnitReachabilityBase
import CollatzAnalytic.P5TwinHalvingOrbitNonShieldingBase
import CollatzAnalytic.P5TwinFeketeBinaryAndHolderEscapeBase
import Mathlib.Tactic

/-!
# `p = 5` Twin-Root Full-Unit Reachability, Halving-Orbit Non-Shielding, and Hölder Escape Core (`SB #754`)

Unconditional, non-closing (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`)
bundle theorem uniting Pillars 1, 2, and 3 of `SB #754`:
1. Pillar 1 (`P5TwinFullUnitReachabilityBase`): elementary LTE proof of `ord_{5^k}(2) = 4 * 5^(k-1)`,
   full-unit doubling-orbit surjectivity, strict positivity of the one-step normalised kernel
   `p5StepKernel`, absence of proper backward-trapped subshifts, strict positivity of
   `minSyracuseDensity 5 c α M` for all `M`, and `kirchhoffLamP 5 (twinRootS 5) = 1` blocking
   `TMinSubinvariant 5 c k (twinRootS 5)`.
2. Pillar 2 (`P5TwinHalvingOrbitNonShieldingBase`): mod-25 hit set `{3, 8, 18, 23}` and global-min
   entry confinement `{6, 11, 16, 21}`, exact `6`-step and `7`-step halving-orbit identities
   `2^(6 α)` and `2^(7 α)`, unconditional coarse-bulk non-shielding (`p5CoarseBulk25`),
   elementary rational brackets on `twinRootS 5` and `2^(6 * twinRootS 5)`, and two-sided
   comparability between `normalizedSyracuseDensity` and `hStatIter`.
3. Pillar 3 (`P5TwinFeketeBinaryAndHolderEscapeBase`): `p5_twin` non-vacuity and `BddAbove`,
   binary Fekete dichotomy (`= 1` reusing `odd_prime_uniform_floor_implies_fekete_eq_one`, and
   `< 1` from sub-unit exponential decay without `hpos`), pure-`Finset` Markov/transfer escape
   floor, pure-`Finset` Hölder `L^q` bulk-escape lower bound, `q = 3/2, q' = 3` threshold
   equivalence, and sharp finite two-point Paley-Zygmund zero-set witness.
4. Multi-foil separation theorems (`p = 5` vs `p = 7` dead coset; `5x + 1` critical twin root
   and literal cycles `1 -> 3 -> 1`, `13 -> 33 -> 83 -> 13` vs `3x + 1` subcritical `α = 1/2`,
   `3x + 5`, and `3x - 1`) and concrete non-vacuity witnesses.

Attribution: credits `rStation collatz_489` and `collatz_491` by `cassian_mahler` for the prose
`5x + 1` Kontorovich-Lagarias lower exponent `>= s_*(5)`, while noting that `p5_twin` `Q1` and
the forward upper exponent `< 1` remain open.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`,
zero `KrasikovBellmanMartingaleQuotientBase`, zero legacy `#613/#614/#689` hubs.
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Multi-Foil Separation and Non-Vacuity Theorems -/

/-- Foil 1: `p = 5` full-unit reachability and strictly positive `minSyracuseDensity` across
all `M` versus `p = 7` dead-coset collapse (`ord_7(2) = 3 < 6`, `minSyracuseDensity 7 1 α 1 = 0`,
and `feketeKrasikovFloor 7 α = 0`, instantiated at `α = twinRootS 5`). -/
theorem sb754_foil_p5_vs_p7_dead_coset :
    let _ : NeZero (5 ^ 1) := ⟨by decide⟩
    let _ : NeZero (7 ^ 1) := ⟨by decide⟩
    (orderOf (2 : ZMod (5 ^ 1)) = 4 ∧
      (∀ m₀ ≥ 1, ∀ r ∈ coprimeModP 5 (m₀ + 1), ∀ u ∈ coprimeModP 5 m₀,
        0 < p5StepKernel m₀ 1 (twinRootS 5) r u) ∧
      (∀ M : ℕ, 0 < minSyracuseDensity 5 1 (twinRootS 5) M)) ∧
    (orderOf (2 : ZMod (7 ^ 1)) = 3 ∧
      minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have h5_ord := (orderOf_two_zmod_five_pow 1 le_rfl).1
  have h7_ord : orderOf (2 : ZMod (7 ^ 1)) = 3 := by
    have hpow3 : (2 : ZMod (7 ^ 1)) ^ 3 = 1 := by decide
    have hne1 : (2 : ZMod (7 ^ 1)) ^ 1 ≠ 1 := by decide
    have hne2 : (2 : ZMod (7 ^ 1)) ^ 2 ≠ 1 := by decide
    have hdvd : orderOf (2 : ZMod (7 ^ 1)) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    have hle : orderOf (2 : ZMod (7 ^ 1)) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf (2 : ZMod (7 ^ 1)) :=
      Nat.pos_of_dvd_of_pos hdvd (by decide)
    interval_cases h : orderOf (2 : ZMod (7 ^ 1))
    · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (7 ^ 1))) hne1
    · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (7 ^ 1))) hne2
    · rfl
  have hp7 := p7_dead_coset_fekete_zero hs.1
  exact ⟨⟨by simpa using h5_ord,
      fun m₀ hm₀ r hr u hu => p5_one_step_full_unit_reachability m₀ hm₀ 1 (by decide)
        (twinRootS 5) hs.1 r hr u hu,
      fun M => p5_minSyracuseDensity_pos_all 1 (by decide) (twinRootS 5) hs.1 M⟩,
    ⟨h7_ord, hp7.1, hp7.2⟩⟩

/-- Foil 2: `5x + 1` critical twin root (`kirchhoffLamP 5 (twinRootS 5) = 1`, literal cycles
`1 -> 3 -> 1` and `13 -> 33 -> 83 -> 13`) versus `3x + 1` subcritical (`α = 1/2`:
`1 < kirchhoffLamP 3 (1/2)`, trivial cycle `1 -> 1`), `3x + 5` (`3 ∤ 5`, cycles `1 -> 1`,
`5 -> 5`), and `3x - 1` (`3 ∤ -1`, cycles `5 -> 7 -> 5` and `17 -> ... -> 17`). -/
theorem sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles :
    (kirchhoffLamP 5 (twinRootS 5) = 1 ∧
      5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (3 : ℤ) + 1 = 2 ^ 4 * 1 ∧
      5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
      5 * (83 : ℤ) + 1 = 2 ^ 5 * 13) ∧
    (1 < kirchhoffLamP 3 (1 / 2) ∧ 3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
    (¬ ((3 : ℤ) ∣ 5) ∧ 3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5) ∧
    (¬ ((3 : ℤ) ∣ -1) ∧
      3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5 ∧
      3 * (17 : ℤ) - 1 = 2 ^ 1 * 25 ∧ 3 * (25 : ℤ) - 1 = 2 ^ 1 * 37 ∧
      3 * (37 : ℤ) - 1 = 2 ^ 1 * 55 ∧ 3 * (55 : ℤ) - 1 = 2 ^ 2 * 41 ∧
      3 * (41 : ℤ) - 1 = 2 ^ 1 * 61 ∧ 3 * (61 : ℤ) - 1 = 2 ^ 1 * 91 ∧
      3 * (91 : ℤ) - 1 = 2 ^ 4 * 17) := by
  have hlam5 : kirchhoffLamP 5 (twinRootS 5) = 1 :=
    (p5_twin_kirchhoff_lam_eq_one_and_not_tmin).1
  have hlam3 : 1 < kirchhoffLamP 3 (1 / 2) := by
    unfold kirchhoffLamP
    have h2_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2_gt1 : 1 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hden_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) - 1 := by linarith
    rw [one_lt_div hden_pos]
    have h3_eq : (3 : ℝ) ^ ((1 / 2 : ℝ) - 1) = ((3 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    have h3_pos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h3_sq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by nlinarith
    have h3_lt : (3 : ℝ) ^ (1 / 2 : ℝ) < 2 := by nlinarith
    have hinv_gt : (1 / 2 : ℝ) < ((3 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by simpa [one_div] using h3_pos) (by simpa [one_div] using h3_lt)
    push_cast; rw [h3_eq]; linarith
  refine ⟨⟨hlam5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨hlam3, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete non-vacuity witnesses instantiating Pillars 1, 2, and 3:
`m₀ = 1` reachability (`p = 5`, `c = 1`, `α = twinRootS 5`), `M = 1, r = 11 -> w = 4`
mod-25 halving-orbit non-shielding, and `N = 8, a = 1, q = 3/2, q' = 3` sharp Paley-Zygmund
two-point zero-set ceiling (`B_{3/2} = 2`, vanishing on `7 / 8` of points). -/
theorem sb754_nonvacuity_witnesses :
    (0 < p5StepKernel 1 1 (twinRootS 5) 1 1 ∧
      0 < minSyracuseDensity 5 1 (twinRootS 5) 1) ∧
    (11 ∈ coprimeModP 5 2 ∧ mul2PowP 5 2 6 11 = 4 ∧ 4 ∈ p5CoarseBulk25 2 ∧
      hStatIter 5 1 (twinRootS 5) 1 4 =
        (2 : ℝ) ^ (6 * twinRootS 5) * hStatIter 5 1 (twinRootS 5) 1 11) ∧
    ((∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) = 8) ∧
      (∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) ^ (3 / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * 8) ∧
      ((Finset.range 8).filter (fun w => (if w < 1 then (8 : ℝ) else 0) = 0)).card = 7) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have h1 := p5_reachability_nonvacuity_witness
  have h11 : 11 ∈ coprimeModP 5 2 := by decide
  have hm6 : mul2PowP 5 2 6 11 = 4 := by decide
  have h4b : 4 ∈ p5CoarseBulk25 2 := by decide
  have horb := (normalized_and_hStatIter_halving_orbit_exact 1 le_rfl (twinRootS 5) hs.1
    11 h11 (by decide)).2
  rw [hm6] at horb
  have hconj : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by
    rw [Real.holderConjugate_iff]; norm_num
  have hpz := paley_zygmund_two_point_zero_set_sharpness 1 8 (by decide) (by decide) (3 / 2) 3 hconj
  have hB2 : ((8 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3) = 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [div_one, this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hB3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hS : (Finset.range 8).card = 8 := Finset.card_range 8
  have hmean : ∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) = 8 := by
    have h := hpz.2.1; dsimp only at h; simp [hS] at h ⊢
  have hLq : ∑ w ∈ Finset.range 8, (if w < 1 then (8 : ℝ) else 0) ^ (3 / 2 : ℝ) =
      (2 : ℝ) ^ (3 / 2 : ℝ) * 8 := by
    have h := hpz.2.2.1; dsimp only at h
    rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
      show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hB2, hS] at h
    simpa using h
  have hcard : ((Finset.range 8).filter (fun w => (if w < 1 then (8 : ℝ) else 0) = 0)).card = 7 := by
    have h := hpz.2.2.2.1; dsimp only at h
    rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
      show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hS, hB2, hB3] at h
    norm_num at h; exact_mod_cast h
  exact ⟨⟨h1.2.2.1, h1.2.2.2.2⟩, ⟨h11, hm6, h4b, horb⟩, ⟨hmean, hLq, hcard⟩⟩

/-! ## Section 2: Principal Bundle Theorem (`SB #754`) -/

/-- Principal `SB #754` bundle theorem uniting:
1. Pillar 1 (`P5TwinFullUnitReachabilityBase`): LTE proof of `ord_{5^k}(2) = 4 * 5^(k-1)`,
   full-unit doubling-orbit surjectivity, strict positivity of `p5StepKernel`, no proper
   backward-trapped subshift, `0 < minSyracuseDensity 5 c α M` for all `M`, and
   `kirchhoffLamP 5 (twinRootS 5) = 1` blocking `TMinSubinvariant`;
2. Pillar 2 (`P5TwinHalvingOrbitNonShieldingBase`): mod-25 hit/entry confinement, exact
   `6`-step and `7`-step halving-orbit scaling `2^(6 α)` / `2^(7 α)`, unconditional
   coarse-bulk non-shielding, elementary rational brackets on `twinRootS 5` and
   `2^(6 * twinRootS 5)`, and two-sided `hStatIter` comparability;
3. Pillar 3 (`P5TwinFeketeBinaryAndHolderEscapeBase`): `p5_twin` non-vacuity and `BddAbove`,
   binary Fekete dichotomy (`= 1` reusing `odd_prime_uniform_floor_implies_fekete_eq_one`, and
   `< 1` from sub-unit decay with zero `hpos`), `q = 3/2, q' = 3` Hölder critical threshold,
   and sharp finite two-point Paley-Zygmund zero-set witness;
4. Multi-foil separation (`p = 5` vs `p = 7` dead coset; `5x + 1` vs `3x + 1`, `3x + 5`,
   `3x - 1`) and concrete non-vacuity witnesses.

Credits `rStation collatz_489` and `collatz_491` by `cassian_mahler` for the prose `5x + 1`
Kontorovich-Lagarias lower exponent `>= s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem sb754_p5_twin_reachability_halving_orbit_and_holder_escape_core :
    -- Pillar 1: full-unit reachability and LTE order of 2 mod 5^k
    (∀ k : ℕ, 5 ^ (k + 1) ∣ 2 ^ (4 * 5 ^ k) - 1 ∧ ¬ (5 ^ (k + 2) ∣ 2 ^ (4 * 5 ^ k) - 1)) ∧
    (∀ k : ℕ, 1 ≤ k →
      let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      orderOf (2 : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) ∧
      ordTwoModPow 5 k (by decide) = 4 * 5 ^ (k - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r ∈ coprimeModP 5 k, ∀ s ∈ coprimeModP 5 k,
      ∃ j < Nat.totient (5 ^ k), mul2PowP 5 k j r = s) ∧
    (∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0,
      ∀ r ∈ coprimeModP 5 (m₀ + 1), ∀ u ∈ coprimeModP 5 m₀,
        0 < p5StepKernel m₀ c α r u) ∧
    (∀ m₀ ≥ 1, ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0,
      ∀ S ⊆ coprimeModP 5 m₀, S.Nonempty → S ≠ coprimeModP 5 m₀ →
        ∀ r ∈ coprimeModP 5 (m₀ + 1), ∃ u ∈ coprimeModP 5 m₀ \ S,
          0 < p5StepKernel m₀ c α r u) ∧
    (∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ α > 0, ∀ M : ℕ, 0 < minSyracuseDensity 5 c α M) ∧
    (kirchhoffLamP 5 (twinRootS 5) = 1 ∧
      ∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) → ∀ k ≥ 2, ¬ TMinSubinvariant 5 c k (twinRootS 5)) ∧
    -- Pillar 2: mod-25 halving-orbit non-shielding, brackets, and comparability
    (∀ k ≥ 2, ∀ r₀ ∈ coprimeModP 5 (k - 1), oddChildModP 5 1 k r₀ % 25 ∈ p5Mod25HitSet) ∧
    (∀ M ≥ 1, ∀ α > 0, ∀ r ∈ coprimeModP 5 (1 + M), r % 25 = 11 →
      normalizedSyracuseDensity 5 1 α M (mul2PowP 5 (1 + M) 6 r) =
        (2 : ℝ) ^ (6 * α) * normalizedSyracuseDensity 5 1 α M r ∧
      hStatIter 5 1 α M (mul2PowP 5 (1 + M) 6 r) =
        (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r) ∧
    (∀ k ≥ 2, ∀ α > 0, ∀ f : ℕ → ℝ, (∀ u ∈ coprimeModP 5 (k - 1), 0 ≤ f u) →
      ∀ r_min ∈ coprimeModP 5 k,
        (∀ r ∈ coprimeModP 5 k, klCycleSum 5 1 k α f r_min ≤ klCycleSum 5 1 k α f r) →
        0 < klCycleSum 5 1 k α f r_min → r_min % 25 ∈ p5Mod25EntrySet) ∧
    (∀ M ≥ 1, ∀ α > 0,
      (∃ w ∈ p5CoarseBulk25 (1 + M),
        normalizedSyracuseDensity 5 1 α M w ≤ (2 : ℝ) ^ (6 * α) * minSyracuseDensity 5 1 α M) ∧
      (∀ r_min ∈ coprimeModP 5 (1 + M), r_min % 25 = 11 →
        (∀ r ∈ coprimeModP 5 (1 + M), hStatIter 5 1 α M r_min ≤ hStatIter 5 1 α M r) →
        mul2PowP 5 (1 + M) 6 r_min ∈ p5CoarseBulk25 (1 + M) ∧
          mul2PowP 5 (1 + M) 6 r_min % 25 = 4 ∧
          hStatIter 5 1 α M (mul2PowP 5 (1 + M) 6 r_min) =
            (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r_min) ∧
      (∀ r_min ∈ coprimeModP 5 (1 + M),
        (∀ r ∈ coprimeModP 5 (1 + M), hStatIter 5 1 α M r_min ≤ hStatIter 5 1 α M r) →
        ∃ w ∈ p5CoarseBulk25 (1 + M),
          hStatIter 5 1 α M w ≤ (2 : ℝ) ^ (6 * α) * hStatIter 5 1 α M r_min)) ∧
    ((6509 / 10000 : ℝ) < twinRootS 5 ∧ twinRootS 5 < (6510 / 10000 : ℝ) ∧
      (1498 / 100 : ℝ) < (2 : ℝ) ^ (6 * twinRootS 5) ∧
      (2 : ℝ) ^ (6 * twinRootS 5) < (1499 / 100 : ℝ)) ∧
    (∀ α > 0, ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ M : ℕ, ∀ r ∈ coprimeModP 5 (1 + M),
        c_lo * normalizedSyracuseDensity 5 1 α M r ≤ hStatIter 5 1 α M r ∧
        hStatIter 5 1 α M r ≤ c_hi * normalizedSyracuseDensity 5 1 α M r) ∧
    -- Pillar 3: binary Fekete dichotomy and sharp Hölder threshold
    (0 < twinRootS 5 ∧ twinRootS 5 < 1 ∧
      BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        (minSyracuseDensity 5 1 (twinRootS 5) M.1) ^ ((1 : ℝ) / (M.1 : ℝ)))) ∧
    ((∃ l : ℝ, 0 < l ∧
        ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP 5 (1 + M),
          l ≤ normalizedSyracuseDensity 5 1 (twinRootS 5) M r) →
      feketeKrasikovFloor 5 (twinRootS 5) = 1) ∧
    (∀ C c : ℝ, 0 < C → 0 < c → c < 1 →
      (∀ M : ℕ, 1 ≤ M → minSyracuseDensity 5 1 (twinRootS 5) M ≤ C * c ^ M) →
      feketeKrasikovFloor 5 (twinRootS 5) ≤ c ∧ feketeKrasikovFloor 5 (twinRootS 5) < 1) ∧
    (∀ B η : ℝ, 0 < B → η ≤ 1 →
      ((1 - η) ^ ((1 : ℝ) / 3) * B < 1 ↔ 1 - B ^ (-(3 : ℝ)) < η)) ∧
    -- Multi-foil separation (p = 5 vs p = 7 dead coset; 5x + 1 vs 3x + 1, 3x + 5, 3x - 1)
    (minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0 ∧
      1 < kirchhoffLamP 3 (1 / 2) ∧
      5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧
      5 * (83 : ℤ) + 1 = 2 ^ 5 * 13 ∧ 3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧
      3 * (7 : ℤ) - 1 = 2 ^ 2 * 5 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5) :=
  ⟨two_pow_five_pow_lte,
    orderOf_two_zmod_five_pow,
    mul2PowP_five_surjective_on_units,
    p5_one_step_full_unit_reachability,
    p5_no_proper_backward_trapped_subshift,
    p5_minSyracuseDensity_pos_all,
    p5_twin_kirchhoff_lam_eq_one_and_not_tmin,
    oddChildModP_five_mod25_mem_hitSet,
    normalized_and_hStatIter_halving_orbit_exact,
    p5_global_min_entry_confinement,
    p5_coarse_bulk_non_shielding_unconditional,
    p5_twin_root_and_six_step_multiplier_bracket,
    p5_hStatIter_comparability,
    ⟨p5_twin_nonvacuity_and_bddAbove.1,
      p5_twin_nonvacuity_and_bddAbove.2.1,
      p5_twin_nonvacuity_and_bddAbove.2.2.2⟩,
    p5_twin_uniform_floor_implies_fekete_eq_one,
    p5_twin_subunit_decay_implies_fekete_lt_one,
    fun _ _ hB hη => holder_three_halves_threshold_iff hB hη,
    ⟨sb754_foil_p5_vs_p7_dead_coset.2.2.1,
      sb754_foil_p5_vs_p7_dead_coset.2.2.2,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.2.1.1,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.1.2.1,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.1.2.2.2.1,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.1.2.2.2.2.2,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.2.2.2.2.1,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.2.2.2.2.2.1,
      sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles.2.2.1.2.2⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinReachabilityAndHalvingOrbitCore.lean | Approved | 2026-12-31 -/
