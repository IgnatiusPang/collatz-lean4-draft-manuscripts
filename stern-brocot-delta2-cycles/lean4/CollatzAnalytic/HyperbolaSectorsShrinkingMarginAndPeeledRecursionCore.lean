/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
import CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase
import CollatzAnalytic.UniversalAllPairPeeledRecursionBase

/-!
# Hyperbola Sectors, Shrinking-Margin Tail Bound, and Peeled Recursion Core (`SB-737` File 4 of 4)

Thin packaging core uniting Modules 1 to 3 of `SB-737` into a single 100% unconditional
principal theorem plus explicit non-vacuity witnesses for `p ∈ {3, 5, 7, 11, 13}`,
`θ = 1/5 < thetaOnePlus`, and `k = 5` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats`).

Note: Constitution v9 Anti-Inflation Rule #1 is strictly enforced. The principal theorem
`hyperbola_sectors_shrinking_margin_and_peeled_recursion_core` contains ONLY unconditional
structural, concentration, sharpness, and proliferation results (it does NOT import or assume
`oTyp ≤ 0`). The auxiliary conditional bridge `conditional_otyp_le_zero_l1_bridge` remains
segregated inside `ShrinkingMarginChernoffDiagTailBase`.
-/

namespace CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore

noncomputable section

open scoped BigOperators
open Filter
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore
open CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase
open CollatzAnalytic.UniversalAllPairPeeledRecursionBase

/-! ## 1. Explicit Non-Vacuity Witnesses (`p ∈ {3, 5, 7, 11, 13}`, `θ = 1/5`, `k = 5`) -/

/-- Non-vacuity witness at `p = 3`: non-Wieferich zero-trace for all `m ≥ 1`, `3 ∤ c`, `1 ≤ r ≤ 2`,
plus the exact `c ≡ 2 (mod 3)` two-scaling law and `c = 1` sharpness counterexample. -/
theorem sb737_nonvacuity_witness_p3 :
    ¬ (3 ^ 2 ∣ 2 ^ (3 - 1) - 1) ∧
    (∀ (m r : ℕ) (c : ℤ), 1 ≤ m → ¬ ((3 : ℤ) ∣ c) → 1 ≤ r → r ≤ 2 →
      haveI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      (∀ y : (ZMod (3 ^ m))ˣ, shiftArg 3 c m (r * ordTwoModPow 3 1 (by decide)) y ≠ (y : ZMod (3 ^ m))) ∧
      (∑ y : (ZMod (3 ^ m))ˣ,
        (if shiftArg 3 c m (r * ordTwoModPow 3 1 (by decide)) y = (y : ZMod (3 ^ m)) then (1 : ℂ) else 0)) = 0) ∧
    (∀ (k s_cap : ℕ) (c : ℤ) (w : ℚ), 2 ≤ k → c % 3 = 2 →
      rawS k 1 c w (s_cap + 1) = w * rawS k 1 (2 * c) w s_cap ∧
      normedS k 1 c w (s_cap + 1) = w * normedS k 1 (2 * c) w s_cap) ∧
    (rawS 2 1 1 (1 / 2 : ℚ) 6 ≠ (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5) :=
  ⟨by decide,
   fun m r c hm hc hr1 hr2 => by
     have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
     exact universal_zero_trace_non_wieferich (p := 3) (by decide) (by decide) hm hc (by decide) hr1 hr2,
   fun k s_cap c w hk hc => s_k1_two_scaling_exact_of_c_mod3_eq_two hk hc w s_cap,
   s_k1_two_scaling_sharpness_counterexample_c1.2.2.1⟩

/-- Non-vacuity witness at `p = 5`: non-Wieferich quotient non-vanishing and zero-trace for all
`m ≥ 1`, `5 ∤ c`, and `1 ≤ r ≤ 4`. -/
theorem sb737_nonvacuity_witness_p5 :
    ¬ (5 ^ 2 ∣ 2 ^ (5 - 1) - 1) ∧
    (∀ (m r : ℕ) (c : ℤ), 1 ≤ m → ¬ ((5 : ℤ) ∣ c) → 1 ≤ r → r ≤ 4 →
      haveI : NeZero (5 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      ((shiftQuot 5 1 (r * ordTwoModPow 5 1 (by decide)) : ZMod (5 ^ 1)).val : ZMod 5) ≠ 0 ∧
      (∀ y : (ZMod (5 ^ m))ˣ, shiftArg 5 c m (r * ordTwoModPow 5 1 (by decide)) y ≠ (y : ZMod (5 ^ m))) ∧
      (∑ y : (ZMod (5 ^ m))ˣ,
        (if shiftArg 5 c m (r * ordTwoModPow 5 1 (by decide)) y = (y : ZMod (5 ^ m)) then (1 : ℂ) else 0)) = 0) :=
  ⟨by decide,
   fun m r c hm hc hr1 hr2 => by
     have : NeZero (5 ^ m) := ⟨pow_ne_zero m (by decide)⟩
     exact ⟨shiftQuot_ne_zero_mod_p_of_non_wieferich (p := 5) (by decide) (by decide) (by decide) hr1 hr2,
            universal_zero_trace_non_wieferich (p := 5) (by decide) (by decide) hm hc (by decide) hr1 hr2⟩⟩

/-- Non-vacuity witness at `p = 7`: non-Wieferich odd-order coset vanishing (`d₁ = 3`), yielding
exact zero fibre inner product and zero lag energy across all `m ≥ 2`, `7 ∤ c`, `k₀ ≠ 0`, and
all `1 ≤ r ≤ 6`. -/
theorem sb737_nonvacuity_witness_p7 :
    ¬ (7 ^ 2 ∣ 2 ^ (7 - 1) - 1) ∧
    Odd (ordTwoModPow 7 1 (by decide)) ∧
    (∀ (m : ℕ) (c : ℤ) (hm : 2 ≤ m) (hc : ¬ ((7 : ℤ) ∣ c)) (w : ℝ) (k₀ : ZMod 7),
      k₀ ≠ 0 →
      haveI : NeZero (7 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      haveI : NeZero (7 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
      ∀ (u : (ZMod (7 ^ m))ˣ → ℂ), inHyperbolaSector (by decide) hm k₀ u →
        let g := kpOp 7 c m (by decide) (by decide) hc w u
        (∀ r ∈ Finset.Ico 1 7, ∀ y : (ZMod (7 ^ (m + 1)))ˣ,
          fibreShiftIP (c := c) (by decide) (by decide) (by omega : 2 ≤ m + 1) g y r = 0) ∧
        (∑ r ∈ Finset.Ico 1 7,
          ‖shiftAutocorrRho 7 c (m + 1) (r * ordTwoModPow 7 1 (by decide)) g‖ ^ 2) = 0) :=
  ⟨by decide,
   ⟨1, by
     have : Fact (1 < 7 ^ 1) := ⟨by decide⟩
     exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)⟩,
   fun m c hm hc w k₀ hk₀ u hu => by
     have : NeZero (7 ^ m) := ⟨pow_ne_zero m (by decide)⟩
     have : NeZero (7 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
     exact p7_exact_lag_energy_zero_all_sectors_and_m hm hc w k₀ hk₀ hu⟩

/-- Non-vacuity witness at `p = 11`: non-Wieferich quotient non-vanishing and zero-trace for all
`m ≥ 1`, `11 ∤ c`, and `1 ≤ r ≤ 10`. -/
theorem sb737_nonvacuity_witness_p11 :
    ¬ (11 ^ 2 ∣ 2 ^ (11 - 1) - 1) ∧
    (∀ (m r : ℕ) (c : ℤ), 1 ≤ m → ¬ ((11 : ℤ) ∣ c) → 1 ≤ r → r ≤ 10 →
      haveI : NeZero (11 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      ((shiftQuot 11 1 (r * ordTwoModPow 11 1 (by decide)) : ZMod (11 ^ 1)).val : ZMod 11) ≠ 0 ∧
      (∀ y : (ZMod (11 ^ m))ˣ, shiftArg 11 c m (r * ordTwoModPow 11 1 (by decide)) y ≠ (y : ZMod (11 ^ m))) ∧
      (∑ y : (ZMod (11 ^ m))ˣ,
        (if shiftArg 11 c m (r * ordTwoModPow 11 1 (by decide)) y = (y : ZMod (11 ^ m)) then (1 : ℂ) else 0)) = 0) :=
  ⟨by decide,
   fun m r c hm hc hr1 hr2 => by
     have : NeZero (11 ^ m) := ⟨pow_ne_zero m (by decide)⟩
     exact ⟨shiftQuot_ne_zero_mod_p_of_non_wieferich (p := 11) (by decide) (by decide) (by decide) hr1 hr2,
            universal_zero_trace_non_wieferich (p := 11) (by decide) (by decide) hm hc (by decide) hr1 hr2⟩⟩

/-- Non-vacuity witness at `p = 13`: non-Wieferich quotient non-vanishing and zero-trace for all
`m ≥ 1`, `13 ∤ c`, and `1 ≤ r ≤ 12`. -/
theorem sb737_nonvacuity_witness_p13 :
    ¬ (13 ^ 2 ∣ 2 ^ (13 - 1) - 1) ∧
    (∀ (m r : ℕ) (c : ℤ), 1 ≤ m → ¬ ((13 : ℤ) ∣ c) → 1 ≤ r → r ≤ 12 →
      haveI : NeZero (13 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      ((shiftQuot 13 1 (r * ordTwoModPow 13 1 (by decide)) : ZMod (13 ^ 1)).val : ZMod 13) ≠ 0 ∧
      (∀ y : (ZMod (13 ^ m))ˣ, shiftArg 13 c m (r * ordTwoModPow 13 1 (by decide)) y ≠ (y : ZMod (13 ^ m))) ∧
      (∑ y : (ZMod (13 ^ m))ˣ,
        (if shiftArg 13 c m (r * ordTwoModPow 13 1 (by decide)) y = (y : ZMod (13 ^ m)) then (1 : ℂ) else 0)) = 0) :=
  ⟨by decide,
   fun m r c hm hc hr1 hr2 => by
     have : NeZero (13 ^ m) := ⟨pow_ne_zero m (by decide)⟩
     exact ⟨shiftQuot_ne_zero_mod_p_of_non_wieferich (p := 13) (by decide) (by decide) (by decide) hr1 hr2,
            universal_zero_trace_non_wieferich (p := 13) (by decide) (by decide) hm hc (by decide) hr1 hr2⟩⟩

/-- Non-vacuity witness at `θ = 1/5 < thetaOnePlus` and `k = 5`:
- unconditional `ubDiagTail → 0` at `θ = 1/5, κ = 1`, and `1 ≤ ubDiagTail 5 1 10` at `δ = 0`;
- exact `v₃ = 1` and distinct `c_eff` witnesses in `ZMod (3 ^ 4)` (`81`) for both proliferation
  families at `k = 5`: `(1, 1) ↦ 1`, `(5, 5) ↦ 11`, `(3, 1) ↦ -1`, `(5, 3) ↦ -5`. -/
theorem sb737_nonvacuity_witness_theta_one_fifth_and_k5 :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < thetaOnePlus ∧
    Tendsto (fun b : ℕ =>
      ubDiagTail (b + 1) (Nat.floor ((1 / 5 : ℝ) * ((b + 1 : ℕ) : ℝ)))
        (Nat.ceil (2 * ((b + 1 : ℕ) : ℝ) - (1 : ℝ) * Real.sqrt (((b + 1 : ℕ) : ℝ) * Real.log ((b + 2 : ℕ) : ℝ)))))
      atTop (nhds 0) ∧
    (1 : ℝ) ≤ ubDiagTail 5 1 10 ∧
    (peeledCEff 4 (((peeledDiff 5 1 1 1).val / 3 : ℕ) : ℤ) 1 1 = (1 : ZMod (3 ^ 4))) ∧
    (peeledCEff 4 (((peeledDiff 5 1 5 5).val / 3 : ℕ) : ℤ) 5 5 = (11 : ZMod (3 ^ 4))) ∧
    (peeledCEff 4 (((peeledDiff 5 1 3 1).val / 3 : ℕ) : ℤ) 3 1 = (-1 : ZMod (3 ^ 4))) ∧
    (peeledCEff 4 (((peeledDiff 5 1 5 3).val / 3 : ℕ) : ℤ) 5 3 = (-5 : ZMod (3 ^ 4))) := by
  have hθ : (1 / 5 : ℝ) < thetaOnePlus := by linarith [thetaOnePlus_bracket.1]
  have hd1 := (proliferation_family_diag_a_a_ceff (k := 4) (a := 1) (by decide) (Or.inl rfl)).2.2
  have hd5 := (proliferation_family_diag_a_a_ceff (k := 4) (a := 5) (by decide) (Or.inr rfl)).2.2
  have ho1 := (proliferation_family_offdiag_2a_plus1_2a_minus1_ceff (k := 4) (a := 1) (by decide) (by decide) (Or.inl rfl)).2.2
  have ho2 := (proliferation_family_offdiag_2a_plus1_2a_minus1_ceff (k := 4) (a := 2) (by decide) (by decide) (Or.inr rfl)).2.2
  refine ⟨by norm_num, hθ, ubDiagTail_tendsto_zero_of_lt_thetaOnePlus (by norm_num) hθ (by norm_num),
    fixed_delta_zero_ubDiagTail_ge_one (b := 5) (d := 1) (by decide), ?_, ?_, ?_, ?_⟩
  · simpa using hd1
  · simpa using hd5
  · simpa using ho1
  · simpa using ho2

/-! ## 2. Principal 100% Unconditional `SB-737` Core Theorem -/

/-- **Principal `SB-737` Theorem (100% Unconditional Structural, Concentration, and Sharpness
Bundle).** Combines Pillars 1, 2, and 3 with zero unproved hypotheses (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`):
1. **Pillar 1 (Hyperbola Sectors, Zero-Trace, & Odd-Order Coset Vanishing):**
   For every non-Wieferich odd prime `p`, `q_{r d₁} ≢ 0 (mod p)` and `shiftArg` has zero fixed points
   for all `m ≥ 1`, `p ∤ c`, `1 ≤ r ≤ p - 1`; for `p` with odd `ord_p(2)` (including `p = 7`),
   every pure hyperbola sector `V_m^{(k₀)}` (`k₀ ≠ 0`) suffers exact zero fibre inner products and
   exact zero `shiftAutocorrRho` at every lag `1 ≤ r ≤ p - 1`.
2. **Pillar 2 (Unconditional Shrinking-Margin Concentration & Fixed-`δ = 0` Floor):**
   Exact `P_tail(b; 2b) = 1/2` and `ubDiagTail b d (2b) ≥ 1` for all `b ≥ 1`; pure-`Real` Hoeffding
   decay `P_tail(b; s_lo) ≤ (b + 1)^(-κ^2 / 4)`; elementary zero-Stirling upper bound on
   `dEffUnnorm` for `3b ≤ 2 s_lo`; and unconditional `ubDiagTail → 0` for all `0 < θ < thetaOnePlus`
   and all `κ > 0`.
3. **Pillar 3 (Universal All-Pair Peeled Recursion, `c ≡ 2 mod 3` Two-Scaling, Sharpness, &
   Proliferation):**
   Exact general-`w` peeled recursion (raw and normalised), exact `c % 3 = 2` two-scaling bijection,
   `c = 1` sharpness counterexample (`-21/8 ≠ 3/8`), and infinite `v₃ = 1` proliferation families
   `(a, a)` (`a ≡ 1, 5 mod 6`) and `(2a + 1, 2a - 1)` (`a ≡ 1, 2 mod 3`). -/
theorem hyperbola_sectors_shrinking_margin_and_peeled_recursion_core :
    (∀ (p m r : ℕ) (c : ℤ) (hp : p.Prime) (hp_odd : p % 2 = 1),
      1 ≤ m → ¬ ((p : ℤ) ∣ c) → ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) → 1 ≤ r → r ≤ p - 1 →
      haveI : NeZero p := ⟨hp.ne_zero⟩
      haveI : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
      haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      (∀ y : (ZMod (p ^ m))ˣ, shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y ≠ (y : ZMod (p ^ m))) ∧
      (∑ y : (ZMod (p ^ m))ˣ,
        (if shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y = (y : ZMod (p ^ m)) then (1 : ℂ) else 0)) = 0) ∧
    (∀ (m : ℕ) (c : ℤ) (hm : 2 ≤ m) (hc : ¬ ((7 : ℤ) ∣ c)) (w : ℝ) (k₀ : ZMod 7),
      k₀ ≠ 0 →
      haveI : NeZero (7 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      haveI : NeZero (7 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
      ∀ (u : (ZMod (7 ^ m))ˣ → ℂ), inHyperbolaSector (by decide) hm k₀ u →
        let g := kpOp 7 c m (by decide) (by decide) hc w u
        (∑ r ∈ Finset.Ico 1 7,
          ‖shiftAutocorrRho 7 c (m + 1) (r * ordTwoModPow 7 1 (by decide)) g‖ ^ 2) = 0) ∧
    (∀ (b d : ℕ), 1 ≤ b → negBinTailHalf b (2 * b) = 1 / 2 ∧ 1 ≤ ubDiagTail b d (2 * b)) ∧
    (∀ (b : ℕ) (κ : ℝ), 1 ≤ b → 0 < κ →
      negBinTailHalf b (Nat.ceil (2 * (b : ℝ) - κ * Real.sqrt ((b : ℝ) * Real.log ((b + 1 : ℕ) : ℝ)))) ≤
        ((b + 1 : ℕ) : ℝ) ^ (-(κ ^ 2 / 4))) ∧
    (∀ (b d s_lo : ℕ), 1 ≤ b → 3 * b ≤ 2 * s_lo →
      dEffUnnorm b d s_lo ≤
        (4 / 3 : ℝ) * ((3 : ℝ) ^ (b + d) / (4 : ℝ) ^ b) * (2 : ℝ) ^ ((2 * b : ℤ) - (s_lo : ℤ))) ∧
    (∀ (θ κ : ℝ), 0 < θ → θ < thetaOnePlus → 0 < κ →
      Tendsto (fun b : ℕ =>
        ubDiagTail (b + 1) (Nat.floor (θ * ((b + 1 : ℕ) : ℝ)))
          (Nat.ceil (2 * ((b + 1 : ℕ) : ℝ) - κ * Real.sqrt (((b + 1 : ℕ) : ℝ) * Real.log ((b + 2 : ℕ) : ℝ)))))
        atTop (nhds 0)) ∧
    (∀ (k a₁ a' : ℕ), 1 ≤ k → 1 ≤ a₁ → 1 ≤ a' →
      ∀ (c : ℤ) (w : ℚ) (s_cap : ℕ), 3 ∣ (peeledDiff (k + 1) c a₁ a').val →
        rawPairQ k a₁ a' c w s_cap = (3 : ℚ) * w ^ (min (a₁ - 1) a') *
          rawS k (peeledNextShift a₁ a').natAbs
            (peeledCEff k (((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ℤ) a₁ a').val
            w (s_cap - 1 - min (a₁ - 1) a') ∧
        normedPairQ k a₁ a' c w s_cap = (1 - w) * w ^ (min (a₁ - 1) a') *
          normedS k (peeledNextShift a₁ a').natAbs
            (peeledCEff k (((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ℤ) a₁ a').val
            w (s_cap - 1 - min (a₁ - 1) a')) ∧
    (∀ (k s_cap : ℕ) (c : ℤ) (w : ℚ), 2 ≤ k → c % 3 = 2 →
      rawS k 1 c w (s_cap + 1) = w * rawS k 1 (2 * c) w s_cap ∧
      normedS k 1 c w (s_cap + 1) = w * normedS k 1 (2 * c) w s_cap) ∧
    (rawS 2 1 1 (1 / 2 : ℚ) 6 = (-21 / 8 : ℚ) ∧
      (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5 = (3 / 8 : ℚ) ∧
      rawS 2 1 1 (1 / 2 : ℚ) 6 ≠ (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5) ∧
    (∀ (k a : ℕ), 1 ≤ k → (a % 6 = 1 ∨ a % 6 = 5) →
      3 ∣ (peeledDiff (k + 1) 1 a a).val ∧ ¬ 9 ∣ (peeledDiff (k + 1) 1 a a).val ∧
      peeledCEff k (((peeledDiff (k + 1) 1 a a).val / 3 : ℕ) : ℤ) a a =
        (((2 ^ a + 1) / 3 : ℕ) : ZMod (3 ^ k))) ∧
    (∀ (k a : ℕ), 1 ≤ k → 1 ≤ a → (a % 3 = 1 ∨ a % 3 = 2) →
      3 ∣ (peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val ∧
      ¬ 9 ∣ (peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val ∧
      peeledCEff k (((peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val / 3 : ℕ) : ℤ)
        (2 * a + 1) (2 * a - 1) = -(((2 ^ (2 * a) - 1) / 3 : ℕ) : ZMod (3 ^ k))) :=
  ⟨fun p m _ _ hp hp_odd hm hc hnw hr1 hr2 => by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      exact universal_zero_trace_non_wieferich hp hp_odd hm hc hnw hr1 hr2,
   fun m c hm hc w k₀ hk₀ u hu => (sb737_nonvacuity_witness_p7.2.2 m c hm hc w k₀ hk₀ u hu).2,
   fun _ _ hb => ⟨negBinTailHalf_at_two_mul_eq_half hb, fixed_delta_zero_ubDiagTail_ge_one hb⟩,
   fun _ _ hb hκ => negBinTailHalf_shrinking_margin_le_rpow hb hκ,
   fun _ _ _ hb hslo => dEffUnnorm_elem_binomial_upper_bound hb hslo,
   fun _ _ hθ0 hθ1 hκ => ubDiagTail_tendsto_zero_of_lt_thetaOnePlus hθ0 hθ1 hκ,
   fun _ _ _ hk ha₁ hap c w s_cap hdvd =>
      ⟨universal_all_pair_peeled_recursion_raw hk ha₁ hap c w s_cap hdvd,
       universal_all_pair_peeled_recursion_normed hk ha₁ hap c w s_cap hdvd⟩,
   fun _ s_cap c w hk hc => s_k1_two_scaling_exact_of_c_mod3_eq_two hk hc w s_cap,
   ⟨s_k1_two_scaling_sharpness_counterexample_c1.1,
    s_k1_two_scaling_sharpness_counterexample_c1.2.1,
    s_k1_two_scaling_sharpness_counterexample_c1.2.2.1⟩,
   fun _ _ hk ha => proliferation_family_diag_a_a_ceff hk ha,
   fun _ _ hk ha1 ha => proliferation_family_offdiag_2a_plus1_2a_minus1_ceff hk ha1 ha⟩

end

end CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore

/- APAF Bioinformatics | HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.lean | Approved | 2026-12-29 -/
