/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCTwoWindowFixedSliceFourierBase
import PostTaoBridge.OddCTwoWindowParametricStitchBase

/-!
# Odd-`c` Two-Window Parametric Stitch Core (`PT #338`)

End-to-end, `MeasureTheory`-free, `Mathlib.NumberTheory.Padics`-free, `sorryAx`-free,
`native_decide`-free synthesis uniting:
- Pillar 1 (`PostTaoBridge.OddCTwoWindowFixedSliceFourierBase`): additive character orthogonality,
  Plancherel Window-1 x Window-2 bilinear pairing, lossless convex fixed-`k` slice Cauchy-Schwarz
  reduction (`1 = 1` tight DC equality), atypical-`k` tail split, arbitrary-`β` pointwise decay
  reduction, exact `+c <-> -c` fixed-`k` slice duality, universal odd-`u` 3-step same-weight
  coalescence, adjacent `(0, 1) <-> (1, 0)` switching shift, and `cPartial` exponent algebra.
- Pillar 2 (`PostTaoBridge.OddCTwoWindowParametricStitchBase`): parametric polynomial-loss
  `FixedBarrierPolyC` interface, `odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly` and
  `collatzStep_beyond_cramer_of_fixed_barrier_poly` (reusing `PT #335` and `PT #337` with zero
  Tao/B-spline/Wu reproof), Wave 115 P1 super-linear Shaik rank-budget and horizon bridge, live
  `PT #336` `cPartialCramer` clearance brackets and arbitrary-small `β = 1 / K` clearance, and
  literal `collatzShortcutC` two-step commutator witnesses (`W121-KC-1`).

Principal exported declaration:
`PostTaoBridge.OddCTwoWindowParametricStitchCore.odd_c_two_window_parametric_stitch_core`.

## External Attribution
- rStation `collatz_55`, `collatz_67` (Fourier Wren), `collatz_93`, `collatz_102` (Lyapunov Weaver),
  `collatz_448`, `collatz_484` (Joseph Avitia), `collatz_498`, and `post/235`: prose fixed-barrier
  Subspace Theorem / effective `abc` exponents past `0.05004447` and `B = 4` / Gowers `U^∞`
  obstructions.
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`).
- Idris Ali Shaik (`doi:10.5281/zenodo.23132901`, `SSRN 7290240`, `aiXiv:2610.02411`,
  `LossTransport.lean`).
- Lech Mazur (`aiXiv:2609.01706`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`,
  `24143728`, `24665380`), Akram Younso (`hexagon:2612.01860v1`),
  Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
  Maxwell Siegel and Rory O'Dwyer (`arXiv:2609.33018`), and Terence Tao (`arXiv:1909.03562`).

## Closure Posture
- `collatz_conjecture_closed = false`
- `wall3_q1_closed_ours = false`
- `unconditional_c_prime_gt_cramer_achieved = false`
This module formalises the conditional two-window parametric bridge and exact structural/foil
identities; proving uniform exponential slice decay unconditionally on `3x + 1` remains open.
-/

namespace PostTaoBridge.OddCTwoWindowParametricStitchCore

open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCTier3SharpCramerHeadlineCore
open PostTaoBridge.OddCTwoWindowFixedSliceFourierBase
open PostTaoBridge.OddCTwoWindowParametricStitchBase

/-! ## Section 1: Pillar 1 <-> Pillar 2 Exponent Bridge & Arbitrary-`β = 1/K` Upgrade -/

/-- Exact compatibility linking Pillar 2's `cPartialCramer` to Pillar 1's `cPartial` centred at
`PT #336`'s `cramerPowerSavingCeiling`. -/
lemma cPartialCramer_eq_cPartial (α β ε : ℝ) :
    cPartialCramer α β ε = cPartial cramerPowerSavingCeiling α β ε := by
  unfold cPartialCramer cPartial
  ring

/-- Combined lossless convex slice Cauchy-Schwarz + atypical-`k` tail split + uniform pointwise
decay bound at any modulus `2 ^ m2` with `m2 ≤ 2 * γ0 * q`. -/
theorem lossless_tail_split_of_pointwise_decay {q m2 : ℕ} {lam C0 γ0 : ℝ}
    (hlam : 0 ≤ lam) (hC0 : 0 ≤ C0) (hγ0 : 0 < γ0)
    (hm2 : (m2 : ℝ) ≤ 2 * γ0 * (q : ℝ))
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2))
    (good : Finset ℕ) (hsub : good ⊆ Finset.range (q + 1))
    (hdecay : ∀ k ∈ good, ∀ v : ZMod (2 ^ m2), v ≠ 0 →
      ‖sliceSum (2 ^ m2) q k y0 v‖ ≤
        C0 * (Nat.choose q k : ℝ) * (2 : ℝ) ^ (-(γ0 * (q : ℝ)))) :
    1 + rOff (2 ^ m2) q lam y0 ≤
      (2 ^ m2 : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) + (1 + C0 ^ 2) := by
  have hgood_bound :
      ∑ k ∈ good, pWeight q lam k * (1 + rSlice (2 ^ m2) q k y0) ≤ 1 + C0 ^ 2 := by
    have hstep1 : ∑ k ∈ good, pWeight q lam k * (1 + rSlice (2 ^ m2) q k y0) ≤
        ∑ k ∈ good, pWeight q lam k * (1 + C0 ^ 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hk))
      have hr := arbitrary_beta_pointwise_decay_to_eps_zero hkq y0 C0 γ0 hC0 hγ0 hm2 (hdecay k hk)
      exact mul_le_mul_of_nonneg_left (by linarith) (pWeight_nonneg hlam)
    have hsum_le : ∑ k ∈ good, pWeight q lam k ≤ 1 := by
      calc ∑ k ∈ good, pWeight q lam k
          ≤ ∑ k ∈ Finset.range (q + 1), pWeight q lam k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pWeight_nonneg hlam
        _ = 1 := sum_pWeight_eq_one hlam
    calc ∑ k ∈ good, pWeight q lam k * (1 + rSlice (2 ^ m2) q k y0)
        ≤ (∑ k ∈ good, pWeight q lam k) * (1 + C0 ^ 2) := by
          rw [Finset.sum_mul]; exact hstep1
      _ ≤ 1 * (1 + C0 ^ 2) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 1 + C0 ^ 2 := one_mul _
  have htail := atypical_k_tail_split hlam y0 good hsub hgood_bound
  have hcs := lossless_convex_fixed_k_slice_cs hlam y0
  have hcast : ((2 ^ m2 : ℕ) : ℝ) = (2 ^ m2 : ℝ) := by push_cast; rfl
  rw [hcast] at htail
  exact hcs.trans htail

/-- End-to-end arbitrary-small-`β = 1 / K` (`K ≥ 10`) pointwise-decay-to-`PT #337` upgrade bridge
for general odd `c ≥ 1` with `3 ∤ c`. -/
theorem arbitrary_small_beta_decay_upgrade_odd_c
    {c K q m2 deg L0 : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hK : 10 ≤ K)
    {lam C0 γ0 ε C : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C0) (hγ0 : 0 < γ0)
    (hβ_le : (1 / (K : ℝ)) ≤ 2 * γ0) (hm2_β : (m2 : ℝ) ≤ (1 / (K : ℝ)) * (q : ℝ))
    (hε0 : 0 ≤ ε) (hεlt : ε < cramerPowerSavingCeiling) (hC : 0 < C)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2))
    (good : Finset ℕ) (hsub : good ⊆ Finset.range (q + 1))
    (hdecay : ∀ k ∈ good, ∀ v : ZMod (2 ^ m2), v ≠ 0 →
      ‖sliceSum (2 ^ m2) q k y0 v‖ ≤
        C0 * (Nat.choose q k : ℝ) * (2 : ℝ) ^ (-(γ0 * (q : ℝ))))
    (hB : FixedBarrierPolyC c C deg (cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2) L0) :
    (1 + rOff (2 ^ m2) q lam y0 ≤
      (2 ^ m2 : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) + (1 + C0 ^ 2)) ∧
    (cramerPowerSavingCeiling < cPartialCramer 0 (1 / (K : ℝ)) ε ∧
      cPartialCramer 0 (1 / (K : ℝ)) ε < (1 / 10 : ℝ)) ∧
    (∀ η : ℝ, 0 < η → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K_bd * (N0 : ℝ) ^ (-(cPartialCramer 0 (1 / (K : ℝ)) ε - η)) * (X : ℝ)) := by
  have hm2 : (m2 : ℝ) ≤ 2 * γ0 * (q : ℝ) :=
    hm2_β.trans (mul_le_mul_of_nonneg_right hβ_le (Nat.cast_nonneg q))
  have hslice := lossless_tail_split_of_pointwise_decay hlam hC0 hγ0 hm2 y0 good hsub hdecay
  have hclear := pt336_arbitrary_small_beta_clearance hK hε0 hεlt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcp_pos : 0 < cPartialCramer 0 (1 / (K : ℝ)) ε :=
    cramerPowerSavingCeiling_pos.trans hclear.1
  have hrate_pos : 0 < cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2 := mul_pos hcp_pos hl2
  have hdiv : cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2 / Real.log 2 =
      cPartialCramer 0 (1 / (K : ℝ)) ε := by field_simp [hl2.ne']
  have hrate_lt : cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2 / Real.log 2 < (1 / 10 : ℝ) := by
    rw [hdiv]; exact hclear.2
  have hstitch := odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly
    hc_odd hc3 hC deg hrate_pos hrate_lt hB
  refine ⟨hslice, hclear, fun η hη => ?_⟩
  obtain ⟨K_bd, hKbd, hbd⟩ := hstitch η hη
  refine ⟨K_bd, hKbd, fun N0 hN0 X hX => ?_⟩
  simpa only [hdiv] using hbd N0 hN0 X hX

/-- End-to-end Wave 121 arbitrary-small-`β = 1 / K` (`K ≥ 10`) pointwise-decay-to-`PT #337`
upgrade bridge for `3x + 1`: simultaneously exports the lossless convex slice + tail bound,
strict `cPartialCramer` clearance between `cramerPowerSavingCeiling` and `1 / 10`, and the
`PT #337` power-saving upgrade on both `ExcShortcutC 1` and literal `collatzStep`. -/
theorem arbitrary_small_beta_decay_upgrade_to_pt337
    {K q m2 deg L0 : ℕ} (hK : 10 ≤ K)
    {lam C0 γ0 ε C : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C0) (hγ0 : 0 < γ0)
    (hβ_le : (1 / (K : ℝ)) ≤ 2 * γ0) (hm2_β : (m2 : ℝ) ≤ (1 / (K : ℝ)) * (q : ℝ))
    (hε0 : 0 ≤ ε) (hεlt : ε < cramerPowerSavingCeiling) (hC : 0 < C)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2))
    (good : Finset ℕ) (hsub : good ⊆ Finset.range (q + 1))
    (hdecay : ∀ k ∈ good, ∀ v : ZMod (2 ^ m2), v ≠ 0 →
      ‖sliceSum (2 ^ m2) q k y0 v‖ ≤
        C0 * (Nat.choose q k : ℝ) * (2 : ℝ) ^ (-(γ0 * (q : ℝ))))
    (hB : FixedBarrierPolyC 1 C deg (cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2) L0) :
    (1 + rOff (2 ^ m2) q lam y0 ≤
      (2 ^ m2 : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) + (1 + C0 ^ 2)) ∧
    (cramerPowerSavingCeiling < cPartialCramer 0 (1 / (K : ℝ)) ε ∧
      cPartialCramer 0 (1 / (K : ℝ)) ε < (1 / 10 : ℝ)) ∧
    (∀ η : ℝ, 0 < η → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC 1 N0)).card : ℝ) ≤
        K_bd * (N0 : ℝ) ^ (-(cPartialCramer 0 (1 / (K : ℝ)) ε - η)) * (X : ℝ)) ∧
    (∀ η : ℝ, 0 < η → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K_bd * (N0 : ℝ) ^ (-(cPartialCramer 0 (1 / (K : ℝ)) ε - η)) * (X : ℝ)) := by
  obtain ⟨hslice, hclear, hsc⟩ := arbitrary_small_beta_decay_upgrade_odd_c
    (c := 1) (by decide) (by decide) hK hlam hC0 hγ0 hβ_le hm2_β hε0 hεlt hC y0 good hsub hdecay hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcp_pos : 0 < cPartialCramer 0 (1 / (K : ℝ)) ε :=
    cramerPowerSavingCeiling_pos.trans hclear.1
  have hdiv : cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2 / Real.log 2 =
      cPartialCramer 0 (1 / (K : ℝ)) ε := by field_simp [hl2.ne']
  have hrate_lt : cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2 / Real.log 2 < (1 / 10 : ℝ) := by
    rw [hdiv]; exact hclear.2
  have hcol := collatzStep_beyond_cramer_of_fixed_barrier_poly hC deg (mul_pos hcp_pos hl2) hrate_lt hB
  refine ⟨hslice, hclear, hsc, fun η hη => ?_⟩
  obtain ⟨K_bd, hKbd, hbd⟩ := hcol η hη
  refine ⟨K_bd, hKbd, fun N0 hN0 X hX => ?_⟩
  simpa only [hdiv] using hbd N0 hN0 X hX

/-! ## Section 2: Concrete `Wave121Target` Clearance Instantiation -/

/-- Concrete `Wave121Target` (`β = 1/10`, `ε = 1/25`): verifies
`cramerPowerSavingCeiling < 505 / 10000 < 50546 / 1000000 < cPartialCramer 0 (1/10) (1/25) < 50547 / 1000000 < 1/10`
and upgrades any matching `FixedBarrierPolyC` shell bound strictly past `505 / 10000` on literal
`collatzStep`. -/
theorem wave121_target_pt338_clearance :
    (cramerPowerSavingCeiling < (505 / 10000 : ℝ) ∧
      (505 / 10000 : ℝ) < (50546 / 1000000 : ℝ) ∧
      (50546 / 1000000 : ℝ) < cPartialCramer 0 (1 / 10) (1 / 25) ∧
      cPartialCramer 0 (1 / 10) (1 / 25) < (50547 / 1000000 : ℝ) ∧
      (50547 / 1000000 : ℝ) < (1 / 10 : ℝ)) ∧
    ((0 : ℝ) < cPartial cramerPowerSavingCeiling 0 (1 / 10) (1 / 25) -
        cramerPowerSavingCeiling) ∧
    (∀ (C : ℝ) (deg L0 : ℕ), 0 < C →
      FixedBarrierPolyC 1 C deg (cPartialCramer 0 (1 / 10) (1 / 25) * Real.log 2) L0 →
      ∀ η : ℝ, 0 < η → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K_bd * (N0 : ℝ) ^ (-(cPartialCramer 0 (1 / 10) (1 / 25) - η)) * (X : ℝ)) := by
  have ⟨_, hhi⟩ := cramerPowerSavingCeiling_rational_bounds
  have hw := pt336_beta_ladder_brackets.2.2.2.2
  have hlt_505 : cramerPowerSavingCeiling < (505 / 10000 : ℝ) := by linarith
  have hgap : (0 : ℝ) < cPartial cramerPowerSavingCeiling 0 (1 / 10) (1 / 25) -
      cramerPowerSavingCeiling := by
    rw [← cPartialCramer_eq_cPartial]; linarith
  refine ⟨⟨hlt_505, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩, hgap, ?_⟩
  intro C deg L0 hC hB η hη
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcp_pos : 0 < cPartialCramer 0 (1 / 10) (1 / 25) := by linarith
  have hdiv : cPartialCramer 0 (1 / 10) (1 / 25) * Real.log 2 / Real.log 2 =
      cPartialCramer 0 (1 / 10) (1 / 25) := by field_simp [hl2.ne']
  have hrate_lt : cPartialCramer 0 (1 / 10) (1 / 25) * Real.log 2 / Real.log 2 < (1 / 10 : ℝ) := by
    rw [hdiv]; linarith
  obtain ⟨K_bd, hKbd, hbd⟩ :=
    collatzStep_beyond_cramer_of_fixed_barrier_poly hC deg (mul_pos hcp_pos hl2) hrate_lt hB η hη
  refine ⟨K_bd, hKbd, fun N0 hN0 X hX => ?_⟩
  simpa only [hdiv] using hbd N0 hN0 X hX

/-! ## Section 3: 7/7 Multi-Foil Witnesses, `c = 3` Scaling, Duality & Principal Bundle -/

/-- Literal `5x + 1` shortcut step used exclusively for the slope-foil minimal-cycle witnesses. -/
def shortcut5x1 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- Universal `c = 3` scaling ideal: `T_3^[k](3 * n) = 3 * T_1^[k](n)` for all `k, n : ℕ`. -/
theorem c_eq_three_scaling_ideal (k n : ℕ) :
    (collatzShortcutC 3)^[k] (3 * n) = 3 * (collatzShortcutC 1)^[k] n := by
  have hstep : ∀ x : ℕ, collatzShortcutC 3 (3 * x) = 3 * collatzShortcutC 1 x := fun x => by
    unfold collatzShortcutC
    by_cases hx : x % 2 = 0
    · have h3 : (3 * x) % 2 = 0 := by omega
      simp [hx, h3]; omega
    · have h1 : x % 2 = 1 := by omega
      have h3 : (3 * x) % 2 = 1 := by omega
      simp [h1, h3]; omega
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, ih]

/-- Axiom-free 7/7 multi-foil minimal-cycle witnesses (`3x+1@1`, `3x+5@19,23`, `3x-1@5,17`,
`5x+1@13,17`), plus literal `collatzStep` period-2 witness on `3x+1@1`. -/
theorem multi_foil_7_of_7_cycles :
    ((collatzShortcutC 1)^[2] 1 = 1 ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
    ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
    ((shortcutStepInt (-1))^[3] 5 = 5 ∧ (shortcutStepInt (-1))^[11] 17 = 17) ∧
    ((shortcut5x1)^[7] 13 = 13 ∧ (shortcut5x1)^[7] 17 = 17) := by
  decide

/-- Concrete non-trivial `+1 <-> -1` fixed-`k` slice duality witness on `ZMod 4`, `q = 2, k = 1`,
`a = 3, c = ±1`: on `sliceWords 2 1 = {(0, 1), (1, 0)}`, `yPos` takes distinct values `{2, 1}`
and `yNeg` takes `{1, 2}`, satisfying `yNeg w + yPos w = 3 = 3^1` identically. -/
theorem fixed_k_duality_concrete_witness :
    let yPos : (Fin 2 → Bool) → ZMod 4 := fun w => if w 0 then (1 : ZMod 4) else (2 : ZMod 4)
    let yNeg : (Fin 2 → Bool) → ZMod 4 := fun w => if w 0 then (2 : ZMod 4) else (1 : ZMod 4)
    (1 + 2 = 3 ^ 1 ∧ 2 + 1 = 3 ^ 1) ∧
    (∀ v : ZMod 4, ‖sliceSum 4 2 1 yNeg v‖ = ‖sliceSum 4 2 1 yPos v‖) := by
  refine ⟨by norm_num, fun v => ?_⟩
  exact fixed_k_sign_duality_spectrum (a := 3)
    (yPos := fun w => if w 0 then (1 : ZMod 4) else (2 : ZMod 4))
    (yNeg := fun w => if w 0 then (2 : ZMod 4) else (1 : ZMod 4))
    (fun w _ => by cases w 0 <;> decide) v

/-- Non-vacuity and closure-posture bundle uniting `7/7` foils, `c = 3` scaling ideal,
3-step same-weight coalescence (`4, 5 -> 2` and `-1` foil `4, 3 -> 1`), concrete `+1 <-> -1`
fixed-`k` slice duality, W121-KC-1 commutator witnesses, `FixedBarrierPolyC` non-vacuity via
`PT #327`, and the honest closure posture flag `collatz_conjecture_closed = false`. -/
theorem pt338_nonvacuity_and_foil_bundle
    {epsB : ℝ} (hepsB0 : 0 < epsB) (hepsBlt : epsB < cramerFixedBarrierCeiling) :
    let collatz_conjecture_closed : Prop := False
    let wall3_q1_closed_ours : Prop := False
    (((collatzShortcutC 1)^[2] 1 = 1 ∧
        PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
      ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
      ((shortcutStepInt (-1))^[3] 5 = 5 ∧ (shortcutStepInt (-1))^[11] 17 = 17) ∧
      ((shortcut5x1)^[7] 13 = 13 ∧ (shortcut5x1)^[7] 17 = 17)) ∧
    (∀ k n : ℕ, (collatzShortcutC 3)^[k] (3 * n) = 3 * (collatzShortcutC 1)^[k] n) ∧
    ((shortcutStepInt 1)^[3] 4 = 2 ∧ (shortcutStepInt 1)^[3] 5 = 2 ∧
      (shortcutStepInt (-1))^[3] 4 = 1 ∧ (shortcutStepInt (-1))^[3] 3 = 1) ∧
    (∀ v : ZMod 4,
      ‖sliceSum 4 2 1 (fun w => if w 0 then (2 : ZMod 4) else (1 : ZMod 4)) v‖ =
        ‖sliceSum 4 2 1 (fun w => if w 0 then (1 : ZMod 4) else (2 : ZMod 4)) v‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, FixedBarrierPolyC 1 C 1 (cramerFixedBarrierCeiling - epsB) L0) ∧
    ((¬ collatz_conjecture_closed) ∧ (¬ wall3_q1_closed_ours)) := by
  refine ⟨multi_foil_7_of_7_cycles, c_eq_three_scaling_ideal, ?_, ?_, ?_, ⟨not_false, not_false⟩⟩
  · have h1 := three_step_same_weight_coalescence 1 1 (by decide) (by decide)
    have hm := three_step_same_weight_coalescence (-1) 1 (by decide) (by decide)
    exact ⟨by simpa using h1.1, by simpa using h1.2, by simpa using hm.1, by simpa using hm.2⟩
  · exact fixed_k_duality_concrete_witness.2
  · exact (nonvacuity_cramer_instantiates_beyond_cramer_stitch hepsB0 hepsBlt).1

/-- **Principal Exported Theorem (`PT #338`):**
`PostTaoBridge.OddCTwoWindowParametricStitchCore.odd_c_two_window_parametric_stitch_core`.

Bundles:
1. Exact Pillar 1 lossless convex fixed-`k` slice Cauchy-Schwarz reduction (`1 = 1` tight DC),
2. Exact Pillar 1 `+c <-> -c` fixed-`k` slice spectral invariance and odd-`u` 3-step coalescence,
3. Exact Pillar 1 <-> Pillar 2 `cPartialCramer` compatibility and `PT #336` arbitrary-small
   `β = 1 / K` (`K ≥ 10`) strict clearance ladder,
4. Concrete `Wave121Target` (`β = 1/10, ε = 1/25, c' > 505 / 10000 > cramerPowerSavingCeiling`)
   clearance and literal `collatzStep` upgrade,
5. Parametric `FixedBarrierPolyC` master stitch on both odd-`c` shortcut and literal `collatzStep`
   (reusing `PT #335` and `PT #337`),
6. Axiom-free `collatzShortcutC` two-step commutator witnesses (`W121-KC-1`) and `7/7` multi-foil
   minimal-cycle witnesses with `c = 3` scaling ideal, and
7. Non-vacuity of `FixedBarrierPolyC` via `PT #327` with honest closure flags
   `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem odd_c_two_window_parametric_stitch_core :
    (∀ (M q : ℕ) [NeZero M] (lam : ℝ), 0 ≤ lam → ∀ y0 : (Fin q → Bool) → ZMod M,
      weightedY M q lam y0 0 = 1 ∧
      1 + rOff M q lam y0 ≤
        ∑ k ∈ Finset.range (q + 1), pWeight q lam k * (1 + rSlice M q k y0)) ∧
    (∀ (M q k a : ℕ) [NeZero M] (yPos yNeg : (Fin q → Bool) → ZMod M),
      (∀ w ∈ sliceWords q k, yNeg w + yPos w = ((a ^ k : ℕ) : ZMod M)) →
      ∀ v : ZMod M, ‖sliceSum M q k yNeg v‖ = ‖sliceSum M q k yPos v‖) ∧
    (∀ c u : ℤ, c % 2 = 1 → u % 2 = 1 →
      (shortcutStepInt c)^[3] (4 * u) = (3 * u + c) / 2 ∧
      (shortcutStepInt c)^[3] (4 * u + c) = (3 * u + c) / 2) ∧
    (∀ α β ε : ℝ, cPartialCramer α β ε = cPartial cramerPowerSavingCeiling α β ε) ∧
    (∀ (K : ℕ), 10 ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε < cramerPowerSavingCeiling →
      cramerPowerSavingCeiling < cPartialCramer 0 (1 / (K : ℝ)) ε ∧
      cPartialCramer 0 (1 / (K : ℝ)) ε < (1 / 10 : ℝ)) ∧
    (cramerPowerSavingCeiling < (505 / 10000 : ℝ) ∧
      (505 / 10000 : ℝ) < (50546 / 1000000 : ℝ) ∧
      (50546 / 1000000 : ℝ) < cPartialCramer 0 (1 / 10) (1 / 25) ∧
      cPartialCramer 0 (1 / 10) (1 / 25) < (50547 / 1000000 : ℝ) ∧
      (50547 / 1000000 : ℝ) < (1 / 10 : ℝ)) ∧
    (∀ (c : ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (C rate : ℝ), 0 < C → ∀ (deg : ℕ), 0 < rate → rate / Real.log 2 < (1 / 10 : ℝ) →
      ∀ (L0 : ℕ), FixedBarrierPolyC c C deg rate L0 →
      ∀ eps : ℝ, 0 < eps → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K_bd * (N0 : ℝ) ^ (-(rate / Real.log 2 - eps)) * (X : ℝ)) ∧
    (∀ (C rate : ℝ), 0 < C → ∀ (deg : ℕ), 0 < rate → rate / Real.log 2 < (1 / 10 : ℝ) →
      ∀ (L0 : ℕ), FixedBarrierPolyC 1 C deg rate L0 →
      ∀ eps : ℝ, 0 < eps → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K_bd * (N0 : ℝ) ^ (-(rate / Real.log 2 - eps)) * (X : ℝ)) ∧
    (∀ (K q m2 deg L0 : ℕ), 10 ≤ K →
      ∀ (lam C0 γ0 ε C : ℝ), 0 ≤ lam → 0 ≤ C0 → 0 < γ0 →
      (1 / (K : ℝ)) ≤ 2 * γ0 → (m2 : ℝ) ≤ (1 / (K : ℝ)) * (q : ℝ) →
      0 ≤ ε → ε < cramerPowerSavingCeiling → 0 < C →
      ∀ (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (good : Finset ℕ),
      good ⊆ Finset.range (q + 1) →
      (∀ k ∈ good, ∀ v : ZMod (2 ^ m2), v ≠ 0 →
        ‖sliceSum (2 ^ m2) q k y0 v‖ ≤
          C0 * (Nat.choose q k : ℝ) * (2 : ℝ) ^ (-(γ0 * (q : ℝ)))) →
      FixedBarrierPolyC 1 C deg (cPartialCramer 0 (1 / (K : ℝ)) ε * Real.log 2) L0 →
      (1 + rOff (2 ^ m2) q lam y0 ≤
        (2 ^ m2 : ℝ) * (∑ k ∈ Finset.range (q + 1) \ good, pWeight q lam k) + (1 + C0 ^ 2)) ∧
      (cramerPowerSavingCeiling < cPartialCramer 0 (1 / (K : ℝ)) ε ∧
        cPartialCramer 0 (1 / (K : ℝ)) ε < (1 / 10 : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ K_bd : ℝ, 0 < K_bd ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
          (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
          K_bd * (N0 : ℝ) ^ (-(cPartialCramer 0 (1 / (K : ℝ)) ε - η)) * (X : ℝ))) ∧
    ((2 % 2 = 0 ∧ (2 / 2) % 2 = 1 ∧ 1 % 2 = 1 ∧ collatzShortcutC 1 1 % 2 = 0 ∧
        (collatzShortcutC 1)^[2] 2 = 2 ∧ (collatzShortcutC 1)^[2] 1 = 1 ∧
        4 * (collatzShortcutC 1)^[2] 2 + 3 * 1 =
          3 * 2 + 4 * (collatzShortcutC 1)^[2] 1 + 1) ∧
      (2 % 2 = 0 ∧ (2 / 2) % 2 = 1 ∧ 1 % 2 = 1 ∧ collatzShortcutC 5 1 % 2 = 0 ∧
        (collatzShortcutC 5)^[2] 2 = 4 ∧ (collatzShortcutC 5)^[2] 1 = 2 ∧
        4 * (collatzShortcutC 5)^[2] 2 + 3 * 1 =
          3 * 2 + 4 * (collatzShortcutC 5)^[2] 1 + 5)) ∧
    (((collatzShortcutC 1)^[2] 1 = 1 ∧
        PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[3] 1 = 1) ∧
      ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23) ∧
      ((shortcutStepInt (-1))^[3] 5 = 5 ∧ (shortcutStepInt (-1))^[11] 17 = 17) ∧
      ((shortcut5x1)^[7] 13 = 13 ∧ (shortcut5x1)^[7] 17 = 17)) ∧
    (∀ k n : ℕ, (collatzShortcutC 3)^[k] (3 * n) = 3 * (collatzShortcutC 1)^[k] n) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ,
      FixedBarrierPolyC 1 C 1 (cramerFixedBarrierCeiling / 2) L0) := by
  refine ⟨fun M q _ lam hlam y0 => ⟨weightedY_zero_dc_tight hlam y0,
      lossless_convex_fixed_k_slice_cs hlam y0⟩,
    fun M q k a _ yPos yNeg hdual v => fixed_k_sign_duality_spectrum yPos yNeg hdual v,
    three_step_same_weight_coalescence,
    cPartialCramer_eq_cPartial,
    fun _ hK _ hε0 hεlt => pt336_arbitrary_small_beta_clearance hK hε0 hεlt,
    wave121_target_pt338_clearance.1,
    fun _ hc hc3 _ _ hC deg hr hlt _ hB =>
      odd_c_shortcut_beyond_cramer_of_fixed_barrier_poly hc hc3 hC deg hr hlt hB,
    fun _ _ hC deg hr hlt _ hB =>
      collatzStep_beyond_cramer_of_fixed_barrier_poly hC deg hr hlt hB,
    fun _ _ _ _ _ hK _ _ _ _ _ hlam hC0 hγ0 hβ hmb hε0 hεlt hC y0 good hsub hdec hB => by
      obtain ⟨hs, hc, _, hcol⟩ :=
        arbitrary_small_beta_decay_upgrade_to_pt337 hK hlam hC0 hγ0 hβ hmb hε0 hεlt hC y0 good hsub hdec hB
      exact ⟨hs, hc, hcol⟩,
    collatzShortcutC_commutator_witnesses,
    multi_foil_7_of_7_cycles,
    c_eq_three_scaling_ideal,
    ?_⟩
  have hc_pos : 0 < cramerFixedBarrierCeiling := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := cramerPowerSavingCeiling_pos
    unfold cramerPowerSavingCeiling at h1
    exact (div_pos_iff_of_pos_right hl2).mp h1
  have hnv := (nonvacuity_cramer_instantiates_beyond_cramer_stitch
    (epsB := cramerFixedBarrierCeiling / 2) (by linarith) (by linarith)).1
  rwa [show cramerFixedBarrierCeiling - cramerFixedBarrierCeiling / 2 =
    cramerFixedBarrierCeiling / 2 by ring] at hnv

end PostTaoBridge.OddCTwoWindowParametricStitchCore

/- APAF Bioinformatics | OddCTwoWindowParametricStitchCore.lean | Approved | 2026-12-31 -/
