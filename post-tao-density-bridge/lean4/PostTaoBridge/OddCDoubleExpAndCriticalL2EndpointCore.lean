/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCTwistedProposition117Core
import PostTaoBridge.OddCSharpCriticalLpTransferCore
import PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
import PostTaoBridge.OddCExplicitQuantNatDensityRateCore

/-!
# Unconditional Double-Exponential Twisted Decay & Track A5 Critical `L^2` Endpoint (`PT #299`)

Upgrades `PT #298`'s qualitative `AllLevelTwistedFourierDecay` to quantitative double-exponential
decay `DoubleExpTwistedFourierDecay` and discharges all remaining conditional Track A5 critical
`L^2` / double-exponential `L^p` theorems inside `PostTaoBridge`:

1. **`tao_twisted_proposition_1_17_double_exp_uncond`** and
   **`tao_twisted_proposition_1_17_double_exp_c_uncond`**:
   bounds the explicit tower height `C_out(A)` of
   `OddCTwistedProposition117Core.tao_twisted_proposition_1_17_c_explicit` by `exp(exp(c₀ * A))`
   for all `A ≥ 1`, with `c₀` independent of `A` and `c`.
2. **`odd_c_critical_l2_subpoly_endpoint_uncond`** and
   **`odd_c_double_exp_critical_lp_asymptotic_uncond`**:
   zero-premise Track A5 critical `p = 2` sub-polynomial endpoint and double-exponential
   `p ∈ [3/2, 2)` asymptotic dyadic-shell transfer uniformly across all odd `c : ℕ` (`3 ∤ c`).
3. **`odd_c_stationary_lp_double_exp_uncond`**,
   **`odd_c_twisted_slice_diff_lp_envelope_double_exp_uncond`**, and
   **`odd_c_twisted_liftDiffC_l1_double_exp_decay_uncond`**:
   zero-premise double-exponential stationary `L^{q₁}`, slice-difference `L^p` envelope, and
   projective lift-difference `L^1` bounds across all `c : ℤ` (`3 ∤ c`).
4. **`odd_c_sharp_critical_lp_uncond`** (`PT #255` zero-premise) and
   **`odd_c_periodic_frontier_and_quant_rate_uncond`** /
   **`odd_c_subexp_quarter_loglog_rate_uncond`** (`PT #256` zero-premise corollaries).
5. **`odd_c_double_exp_and_critical_l2_endpoint_core`** (`PT #299`):
   principal verification bundle preserving `3x + 5` trap-cycle witnesses `{1, 19, 23}`,
   `c = 3` degeneracy witness, and `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`. Natural-density-`1` theorems and critical `L^2`
shell transfers do not exclude zero-density cycles or divergent orbits.
-/

namespace PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LocalLimitBase
open PostTaoBridge.OddCSection7Proposition117Core
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCSharpCriticalLpTransferCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore
open PostTaoBridge.OddCExplicitQuantNatDensityRateCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCTwistedProposition117Core

noncomputable section

/-! ## 1. Tower-Height Bound & Unconditional `DoubleExpTwistedFourierDecay` -/

private lemma two_pow_le_exp_of_nat_le {m : ℕ} {y : ℝ} (hmy : (m : ℝ) ≤ y) :
    (2 : ℝ) ^ m ≤ Real.exp y := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
    _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
    _ = Real.exp (m : ℝ) := by rw [mul_one]
    _ ≤ Real.exp y := Real.exp_le_exp.mpr hmy

private lemma tower_c_out_le_double_exp (K1 A : ℕ) (hA1 : 1 ≤ A) :
    let R_stage : ℕ := 128 * K1 * (A + 1) + 1
    let P_exp : ℕ := 32 * A + 32
    let T_req : ℕ := max (100 + kc710C) (2 ^ (P_exp + 24 + Nat.ceil c1_710C) + 4 * R_stage + 40)
    let L_cut : ℕ := 2 * (T_req ^ 4 + 2)
    let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
    let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
    let B1 : ℕ := 100 + kc710C + Nat.ceil c1_710C + 2048 * K1 + 200
    let B2 : ℕ := 4 * B1 + 2
    let B3 : ℕ := B2 + 5
    C_out ≤ Real.exp (Real.exp (((B3 + 2 : ℕ) : ℝ) * (A : ℝ))) := by
  intro R_stage P_exp T_req L_cut N₀ C_out B1 B2 B3
  have hB1_big : 200 ≤ B1 := by dsimp [B1]; omega
  -- Step 1: `T_req ≤ 2 ^ (B1 * A)`
  have h_e_le : P_exp + 24 + Nat.ceil c1_710C ≤ B1 * A - 1 := by
    have hcoeff : 32 + 56 + Nat.ceil c1_710C ≤ B1 - 1 := by dsimp [B1]; omega
    have hmul : (32 + 56 + Nat.ceil c1_710C) * A ≤ (B1 - 1) * A := Nat.mul_le_mul_right A hcoeff
    have h1 : P_exp + 24 + Nat.ceil c1_710C ≤ (32 + 56 + Nat.ceil c1_710C) * A := by
      dsimp [P_exp]
      have : 56 + Nat.ceil c1_710C ≤ (56 + Nat.ceil c1_710C) * A :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hsub : (B1 - 1) * A ≤ B1 * A - 1 := by
      rw [Nat.sub_mul, one_mul]
      exact Nat.sub_le_sub_left hA1 (B1 * A)
    omega
  have h_4R_le : 4 * R_stage + 40 ≤ 2 ^ (B1 * A - 1) := by
    have hR : 4 * R_stage + 40 ≤ B1 * A - 1 := by
      have hA_plus : A + 1 ≤ 2 * A := by omega
      have h1 : 4 * R_stage + 40 ≤ (1024 * K1 + 45) * A := by
        dsimp [R_stage]; nlinarith
      have hcoeff : 1024 * K1 + 45 ≤ B1 - 1 := by dsimp [B1]; omega
      have hmul : (1024 * K1 + 45) * A ≤ (B1 - 1) * A := Nat.mul_le_mul_right A hcoeff
      have hsub : (B1 - 1) * A ≤ B1 * A - 1 := by
        rw [Nat.sub_mul, one_mul]
        exact Nat.sub_le_sub_left hA1 (B1 * A)
      omega
    exact hR.trans (Nat.lt_two_pow_self.le)
  have hT_le : T_req ≤ 2 ^ (B1 * A) := by
    refine max_le ?_ ?_
    · have h1 : 100 + kc710C ≤ B1 * A :=
        (by dsimp [B1]; omega : 100 + kc710C ≤ B1).trans (Nat.le_mul_of_pos_right B1 (by omega))
      exact h1.trans (Nat.lt_two_pow_self.le)
    · have hpos : 1 ≤ B1 * A := Nat.mul_pos (by omega) (by omega)
      calc 2 ^ (P_exp + 24 + Nat.ceil c1_710C) + 4 * R_stage + 40
          = 2 ^ (P_exp + 24 + Nat.ceil c1_710C) + (4 * R_stage + 40) := by omega
        _ ≤ 2 ^ (B1 * A - 1) + 2 ^ (B1 * A - 1) :=
            Nat.add_le_add (Nat.pow_le_pow_right (by decide) h_e_le) h_4R_le
        _ = 2 ^ (B1 * A - 1 + 1) := by rw [pow_succ]; ring
        _ = 2 ^ (B1 * A) := by rw [Nat.sub_add_cancel hpos]
  -- Step 2: `L_cut ≤ 2 ^ (B2 * A)`
  have hL_le : L_cut ≤ 2 ^ (B2 * A) := by
    have hT4 : T_req ^ 4 ≤ 2 ^ (4 * B1 * A) :=
      calc T_req ^ 4 ≤ (2 ^ (B1 * A)) ^ 4 := Nat.pow_le_pow_left hT_le 4
        _ = 2 ^ (B1 * A * 4) := by rw [← pow_mul]
        _ = 2 ^ (4 * B1 * A) := by ring_nf
    have h2_le : 2 ≤ 2 ^ (4 * B1 * A) :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 * B1 * A) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hexp : 4 * B1 * A + 2 ≤ B2 * A := by dsimp [B2]; nlinarith
    calc L_cut = 2 * (T_req ^ 4 + 2) := rfl
      _ ≤ 2 * (2 ^ (4 * B1 * A) + 2 ^ (4 * B1 * A)) := Nat.mul_le_mul_left 2 (Nat.add_le_add hT4 h2_le)
      _ = 2 ^ (4 * B1 * A + 2) := by ring_nf
      _ ≤ 2 ^ (B2 * A) := Nat.pow_le_pow_right (by decide) hexp
  -- Step 3: `16 * L_cut + 64 ≤ 2 ^ (B3 * A)`
  have h16L_le : 16 * L_cut + 64 ≤ 2 ^ (B3 * A) := by
    have hB2_ge : 2 ≤ B2 * A := by dsimp [B2]; nlinarith
    have h16 : 16 * L_cut ≤ 2 ^ (B2 * A + 4) :=
      calc 16 * L_cut ≤ 16 * 2 ^ (B2 * A) := Nat.mul_le_mul_left 16 hL_le
        _ = 2 ^ 4 * 2 ^ (B2 * A) := by norm_num
        _ = 2 ^ (B2 * A + 4) := by rw [← pow_add]; congr 1; omega
    have h64 : 64 ≤ 2 ^ (B2 * A + 4) :=
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (B2 * A + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : B2 * A + 5 ≤ B3 * A := by dsimp [B3]; nlinarith
    calc 16 * L_cut + 64 ≤ 2 ^ (B2 * A + 4) + 2 ^ (B2 * A + 4) := Nat.add_le_add h16 h64
      _ = 2 ^ (B2 * A + 5) := by ring_nf
      _ ≤ 2 ^ (B3 * A) := Nat.pow_le_pow_right (by decide) hexp
  -- Step 4: `N₀ ^ A + 2 ^ (32 * A + 1) + 2 ≤ 2 ^ (2 ^ ((B3 + 2) * A))`
  have hnat_C : N₀ ^ A + 2 ^ (32 * A + 1) + 2 ≤ 2 ^ (2 ^ ((B3 + 2) * A)) := by
    have hN0_pow : N₀ ^ A ≤ 2 ^ (2 ^ ((B3 + 1) * A)) := by
      have hexp : (16 * L_cut + 64) * A ≤ 2 ^ ((B3 + 1) * A) :=
        calc (16 * L_cut + 64) * A ≤ 2 ^ (B3 * A) * 2 ^ A :=
              Nat.mul_le_mul h16L_le (Nat.lt_two_pow_self.le)
          _ = 2 ^ ((B3 + 1) * A) := by rw [← pow_add]; congr 1; ring
      calc N₀ ^ A = (2 ^ (16 * L_cut + 64)) ^ A := rfl
        _ = 2 ^ ((16 * L_cut + 64) * A) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ ((B3 + 1) * A)) := Nat.pow_le_pow_right (by decide) hexp
    have htail_le : 2 ^ (32 * A + 1) + 2 ≤ 2 ^ (2 ^ ((B3 + 1) * A)) := by
      have h2_le : 2 ≤ 2 ^ (32 * A + 1) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (32 * A + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h34_le : 32 * A + 2 ≤ 2 ^ ((B3 + 1) * A) := by
        have hlin : 32 * A + 2 ≤ (B3 + 1) * A := by dsimp [B3, B2]; nlinarith
        exact hlin.trans (Nat.lt_two_pow_self.le)
      calc 2 ^ (32 * A + 1) + 2 ≤ 2 ^ (32 * A + 1) + 2 ^ (32 * A + 1) := Nat.add_le_add_left h2_le _
        _ = 2 ^ (32 * A + 2) := by ring_nf
        _ ≤ 2 ^ (2 ^ ((B3 + 1) * A)) := Nat.pow_le_pow_right (by decide) h34_le
    have hexp_top : 2 ^ ((B3 + 1) * A) + 1 ≤ 2 ^ ((B3 + 2) * A) := by
      have h1 : 1 ≤ 2 ^ ((B3 + 1) * A) := Nat.one_le_pow _ 2 (by decide)
      calc 2 ^ ((B3 + 1) * A) + 1 ≤ 2 ^ ((B3 + 1) * A) + 2 ^ ((B3 + 1) * A) := Nat.add_le_add_left h1 _
        _ = 2 ^ ((B3 + 1) * A + 1) := by ring_nf
        _ ≤ 2 ^ ((B3 + 2) * A) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc N₀ ^ A + 2 ^ (32 * A + 1) + 2
        = N₀ ^ A + (2 ^ (32 * A + 1) + 2) := by omega
      _ ≤ 2 ^ (2 ^ ((B3 + 1) * A)) + 2 ^ (2 ^ ((B3 + 1) * A)) := Nat.add_le_add hN0_pow htail_le
      _ = 2 ^ (2 ^ ((B3 + 1) * A) + 1) := by ring_nf
      _ ≤ 2 ^ (2 ^ ((B3 + 2) * A)) := Nat.pow_le_pow_right (by decide) hexp_top
  -- Step 5: convert `2 ^ (2 ^ ((B3 + 2) * A)) ≤ exp(exp((B3 + 2) * A))`
  refine max_le (Real.one_le_exp (Real.exp_nonneg _)) ?_
  have hcast : (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2 ≤ (2 : ℝ) ^ (2 ^ ((B3 + 2) * A)) := by
    exact_mod_cast hnat_C
  have hinner : ((2 ^ ((B3 + 2) * A) : ℕ) : ℝ) ≤ Real.exp (((B3 + 2 : ℕ) : ℝ) * (A : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact two_pow_le_exp_of_nat_le (le_of_eq (Nat.cast_mul (B3 + 2) A))
  exact hcast.trans (two_pow_le_exp_of_nat_le hinner)

/-- **Unconditional `DoubleExpTwistedFourierDecay` (`PT #299`):**
Closes `DoubleExpStationaryLp.DoubleExpTwistedFourierDecay` unconditionally by bounding the
explicit tower height in `OddCTwistedProposition117Core.tao_twisted_proposition_1_17_c_explicit`
by `exp(exp(c₀ * A))` for all `A ≥ 1`. -/
theorem tao_twisted_proposition_1_17_double_exp_uncond : DoubleExpTwistedFourierDecay := by
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le
      whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  let B1 : ℕ := 100 + kc710C + Nat.ceil c1_710C + 2048 * K1 + 200
  let B2 : ℕ := 4 * B1 + 2
  let B3 : ℕ := B2 + 5
  refine ⟨((B3 + 2 : ℕ) : ℝ), by positivity, fun A hA1 N m hN1 hNm ξ hξ θ => ?_⟩
  have h1 := tao_twisted_proposition_1_17_c_explicit 1 (by decide) K1 A hK1_le N m hN1 hNm ξ hξ θ
  have heq : syracTwistedCharAtC 1 θ N m ξ = syracTwistedCharAt θ N m ξ := by
    rw [syracTwistedCharAtC_eq]; simp
  rw [heq] at h1
  have hC := tower_c_out_le_double_exp K1 A hA1
  exact h1.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- **Unconditional Odd-`c` `DoubleExpTwistedFourierDecayC c` (`c % 3 ≠ 0`).** -/
theorem tao_twisted_proposition_1_17_double_exp_c_uncond (c : ℤ) (hc : c % 3 ≠ 0) :
    DoubleExpTwistedFourierDecayC c :=
  (doubleExpTwistedFourierDecayC_iff c hc).mpr tao_twisted_proposition_1_17_double_exp_uncond

/-! ## 2. Zero-Premise Track A5 Critical `L^2` Endpoint & Double-Exp `L^p` Transfers -/

/-- **Unconditional Track A5 Odd-`c` Critical `p = 2` Sub-Polynomial Endpoint:**
Eliminates the `DoubleExpTwistedFourierDecay` premise from
`OddCSharpCriticalLpTransferCore.odd_c_critical_l2_subpoly_asymptotic_shell_density_bound`,
uniformly across all odd `c : ℕ` (`3 ∤ c`) with `c`-independent `C_0, C_1`. -/
theorem odd_c_critical_l2_subpoly_endpoint_uncond :
    ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              C_0 * δ ^ (1 / 2 : ℝ) *
                Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε :=
  odd_c_critical_l2_subpoly_asymptotic_shell_density_bound
    tao_twisted_proposition_1_17_double_exp_uncond

/-- **Unconditional Explicit Double-Exp Critical `L^p` (`p ∈ [3/2, 2)`) Asymptotic Transfer.** -/
theorem odd_c_double_exp_critical_lp_asymptotic_uncond :
    ∃ c_tr : ℝ, 0 < c_tr ∧ ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p) + ε :=
  odd_c_double_exp_critical_lp_asymptotic_explicit
    tao_twisted_proposition_1_17_double_exp_uncond

/-- **Unconditional Odd-`c` Double-Exp Stationary `L^{q₁}` Bound (`q₁ ∈ [3/2, 2)`).** -/
theorem odd_c_stationary_lp_double_exp_uncond :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 →
      ∀ s : ℕ, 1 ≤ s →
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
          Real.exp (Real.exp (c₂ / (2 - q₁))) :=
  odd_c_stationary_lp_uniform_double_exp tao_twisted_proposition_1_17_double_exp_uncond

/-- **Unconditional Odd-`c` Double-Exp Slice-Difference `L^p` Envelope (`p ∈ [3/2, 2)`).** -/
theorem odd_c_twisted_slice_diff_lp_envelope_double_exp_uncond :
    ∃ c_env : ℝ, 0 < c_env ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      let η : ℝ := (2 - p) / (4 * p ^ 2)
      ∀ s : ℕ, 16 ≤ s →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
          Real.exp (Real.exp (c_env / (2 - p))) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) :=
  odd_c_twisted_slice_diff_lp_envelope_double_exp tao_twisted_proposition_1_17_double_exp_uncond

/-- **Unconditional Odd-`c` Double-Exp Twisted Lift-Difference `L^1` Decay.** -/
theorem odd_c_twisted_liftDiffC_l1_double_exp_decay_uncond :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p_deg : ℕ, 1 ≤ p_deg →
      ∀ (θ : ℝ) (j : ℕ),
        ∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDistC c (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDistC c j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
          Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
  odd_c_twisted_liftDiffC_l1_double_exp_decay tao_twisted_proposition_1_17_double_exp_uncond

/-! ## 3. Zero-Premise `PT #255` & `PT #256` Instantiations -/

/-- **Zero-Premise `PT #255` Sharp Critical `L^p` (`p ∈ (1, 2)`) & `L^{4/3}` Ratio Bundle.** -/
theorem odd_c_sharp_critical_lp_uncond :
    (∃ C_ratio : ℝ, 0 < C_ratio ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
        else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ))) ≤
        C_ratio) ∧
    (∀ p : ℝ, 1 < p → p < 2 →
      let γ : ℝ := (2 - p) / (128 * p ^ 2)
      ∃ K_base : ℕ, 2000 ≤ K_base ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
        ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
          (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) K_base + v ≤ K →
            ∀ (δ : ℝ), 0 < δ →
              (∀ a < v,
                logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                  (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                  C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
          (∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
            (∀ᶠ N in Filter.atTop,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                (monoNatEnvelope f)) N ≤ δ) →
            ∀ᶠ K in Filter.atTop,
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                2 * C_p * δ ^ (1 - 1 / p) + ε)) := by
  have h := odd_c_sharp_critical_lp_and_l2_endpoint_core tao_twisted_proposition_1_17_uncond
  exact ⟨h.1, h.2.1⟩

/-- **Zero-Premise `PT #256` Periodic-Seed Natural-Density-`0` & Explicit `f(N)` Rate Bundle.** -/
theorem odd_c_periodic_frontier_and_quant_rate_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ((HasDyadicShellDecay (periodicSeedSetC c) ∧ HasNaturalDensityZero (periodicSeedSetC c)) ∧
      (HasDyadicShellDecay (periodicSeedSetAboveC c) ∧
        HasNaturalDensityZero (periodicSeedSetAboveC c))) ∧
    (∀ (r : ℕ), 1 ≤ r →
      let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
      ∃ (N₀ : ℕ) (C_eff : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧
        ∀ N : ℕ, N₀ ≤ N →
          natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
            C_eff / (Real.log (Real.log (N : ℝ))) ^ r) := by
  have h := odd_c_periodic_frontier_and_explicit_quant_nat_density_core
    tao_twisted_proposition_1_17_uncond hc_odd hc3
  exact ⟨h.1, h.2.2.2.1⟩

/-- **Zero-Premise `O_r(1 / (log (log N))^r)` Finite-`N` Rate for `f(n) = exp((log n)^(1/4))`.** -/
theorem odd_c_subexp_quarter_loglog_rate_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
    ∃ (N₀ : ℕ) (C_eff : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (N : ℝ))) ^ r :=
  odd_c_subexp_quarter_explicit_loglog_finite_N_rate
    tao_twisted_proposition_1_17_uncond hc_odd hc3 r hr

/-! ## 4. Principal Zero-Premise Verification Bundle (`PT #299`) -/

/-- **Principal Zero-Premise Verification Bundle (`PT #299`):**
Unites unconditional `DoubleExpTwistedFourierDecay` and `DoubleExpTwistedFourierDecayC c`,
the zero-premise Track A5 critical `p = 2` sub-polynomial endpoint, double-exponential stationary
`L^{q₁}` and slice-difference `L^p` envelope bounds, zero-premise `PT #255` sharp critical `L^p`
transfers, zero-premise `PT #256` periodic-seed natural-density-`0` and `O_r(1 / (log log N)^r)`
finite-`N` rates, `3x + 5` trap-cycle witnesses `{1, 19, 23}`, `c = 3` degeneracy, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_double_exp_and_critical_l2_endpoint_core :
    DoubleExpTwistedFourierDecay ∧
    (∀ c : ℤ, c % 3 ≠ 0 → DoubleExpTwistedFourierDecayC c) ∧
    (∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              C_0 * δ ^ (1 / 2 : ℝ) *
                Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 →
      ∀ s : ℕ, 1 ≤ s →
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
          Real.exp (Real.exp (c₂ / (2 - q₁)))) ∧
    (∃ c_env : ℝ, 0 < c_env ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      let η : ℝ := (2 - p) / (4 * p ^ 2)
      ∀ s : ℕ, 16 ≤ s →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * syrSliceDiffEnvelopeC c s w) ^ p) ^ (1 / p) ≤
          Real.exp (Real.exp (c_env / (2 - p))) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      HasNaturalDensityZero (periodicSeedSetC c) ∧
      HasNaturalDensityZero (periodicSeedSetAboveC c) ∧
      ∀ (r : ℕ), 1 ≤ r →
        let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
        ∃ (N₀ : ℕ) (C_eff : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧
          ∀ N : ℕ, N₀ ≤ N →
            natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
              C_eff / (Real.log (Real.log (N : ℝ))) ^ r) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      collatzOrbitAbsMinC 5 1 ≤ 1 ∧ collatzOrbitAbsMinC 5 19 ≤ 19 ∧
      collatzOrbitAbsMinC 5 23 ≤ 23 ∧
      ((collatzShortcutInt 5)^[3] 1 = 1 ∧ (collatzShortcutInt 5)^[5] 19 = 19 ∧
        (collatzShortcutInt 5)^[5] 23 = 23) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC 5 n ≤ 23 →
        (collatzOrbitAbsMinC 5 n : ℝ) < f n) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨tao_twisted_proposition_1_17_double_exp_uncond,
   tao_twisted_proposition_1_17_double_exp_c_uncond,
   odd_c_critical_l2_subpoly_endpoint_uncond,
   odd_c_stationary_lp_double_exp_uncond,
   odd_c_twisted_slice_diff_lp_envelope_double_exp_uncond,
   fun hc_odd hc3 =>
     let h := odd_c_periodic_frontier_and_quant_rate_uncond hc_odd hc3
     ⟨h.1.1.2, h.1.2.2, h.2⟩,
   five_trap_witnesses_compatible_with_nat_density_one,
   ⟨proposition_117_five_trap_and_c3_witness.2.2.1.1,
    proposition_117_five_trap_and_c3_witness.2.2.1.2⟩,
   ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore

/- APAF Bioinformatics | OddCDoubleExpAndCriticalL2EndpointCore.lean | Approved | 2026-12-27 -/
