/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7StageTailCore
import PostTaoBridge.OddCTwistedProposition71Base
import PostTaoBridge.OddCSuperOrliczNaturalDensityCore

/-!
# Unconditional Odd-`c` Twisted Proposition 1.17 & Zero-Premise Tao Remark 1.16 Closure

Closes `AllLevelTwistedFourierDecayC c` (for every `c : ℤ` with `c % 3 ≠ 0`),
`AllLevelTwistedFourierDecay` (`c = 1`), and the **100% zero-premise unconditional odd-`c`
Tao Remark 1.16 theorem** inside `PostTaoBridge`:

1. `tao_twisted_proposition_1_17_c_explicit` & `tao_twisted_proposition_1_17_c`:
   discharges `hstage` via `OddCSection7StageTailCore.stage_whiteCount_le_inv_two_pow_c`,
   combining with `OddCTwistedProposition71Base.tao_twisted_proposition_7_1_c` and
   `OddCSection7Proposition117Core.stageProdC_expect_le_one`.
2. `tao_twisted_proposition_1_17_uncond : AllLevelTwistedFourierDecay`:
   discharges `AllLevelTwistedFourierDecay` unconditionally with standard axioms only
   (`[propext, Classical.choice, Quot.sound]`).
3. `odd_c_tao_remark_1_16_unconditional`:
   for every odd `c : ℕ` with `c % 2 = 1` and `c % 3 ≠ 0` and every diverging `f : ℕ → ℝ`,
   proves `HasDyadicShellDecay`, `HasNaturalDensityZero`, and
   `HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)` with zero extra
   hypotheses, alongside `SyracuseFirstPassageStabilizationC c` and `TaoTheorem13HarmonicC (c : ℤ)`.
4. `odd_c_twisted_tao_remark_1_16_core`:
   principal verification bundle preserving the `3x + 5` trap-cycle witnesses `{1, 19, 23}`,
   `c = 3` degeneracy witness, and recording `collatz_conjecture_closed = false` (natural
   density `1` for arbitrary diverging `f`, NOT all-`n` convergence).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTwistedProposition117Core

open scoped BigOperators
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LocalLimitBase
open PostTaoBridge.OddCSection7StageTailCore
open PostTaoBridge.OddCSection7Proposition117Core
open PostTaoBridge.OddCTwistedProposition71Base
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore

noncomputable section
open Classical

/-- Explicit unconditional bound for `‖syracTwistedCharAtC c θ N m ξ‖` (`c % 3 ≠ 0`). -/
theorem tao_twisted_proposition_1_17_c_explicit (c : ℤ) (hc : c % 3 ≠ 0)
    (K1 A : ℕ) (hK1_le : whiteBeta ^ K1 ≤ 1 / 2) :
    let R_stage : ℕ := 128 * K1 * (A + 1) + 1
    let P_exp : ℕ := 32 * A + 32
    let T_req : ℕ := max (100 + kc710C) (2 ^ (P_exp + 24 + Nat.ceil c1_710C) + 4 * R_stage + 40)
    let L_cut : ℕ := 2 * (T_req ^ 4 + 2)
    let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
    let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
    ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAtC c θ N m ξ‖ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := by
  intro R_stage P_exp T_req L_cut N₀ C_out N m hN1 hNm ξ hξ θ
  have hred := syracTwistedCharAtC_norm_le_shift c θ hNm ξ
  by_cases hN_small : N < N₀
  · have h1 := norm_syracTwistedShiftCharC_le_one c θ N 0 0 N ξ
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hN_pos.le (by exact_mod_cast hN_small.le) A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hmax : (N₀ : ℝ) ^ A ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) + 2 by positivity])
        (le_max_right _ _)
    exact hred.trans (h1.trans (hrpow.trans
      (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hN_pos.le _))))
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      by_contra hnot
      have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 N + 1 ≤ 16 * L_cut + 64)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, T_req ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) :=
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N :=
              Nat.pow_le_pow_right (by decide) (by dsimp [q] at hLcut_le_q ⊢; omega)
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s :=
        Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (stageK N s)
        have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 (stageK N s) + 1 ≤ L_cut)
        omega
      have hT4 : T_req ^ 4 ≤ Nat.log 2 (stageK N s) + 2 := by dsimp [L_cut] at hLcut_log; omega
      have hT2 : T_req ^ 2 ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) :=
        Nat.le_sqrt.mpr (by calc T_req ^ 2 * T_req ^ 2 = T_req ^ 4 := by ring
          _ ≤ Nat.log 2 (stageK N s) + 2 := hT4)
      exact Nat.le_sqrt.mpr (by calc T_req * T_req = T_req ^ 2 := by ring
        _ ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) := hT2)
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := N - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← stageT_eq_two_mul_stageSumM N q]; have := stageT_add_stageK N q; omega
    have hN_split : 2 * m_tot + rem = N := by omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := tao_twisted_proposition_7_1_c c θ N 0 0 m_tot rem R_total (by omega) ξ
    rw [hN_split] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProdC c N ξ R_stage W q) ≤ 1 :=
      stageProdC_expect_le_one hN1 hξ fun s hs ζ hζ =>
        stage_whiteCount_le_inv_two_pow_c hc (L₀ := 0) hζ (stageT_add_stageK N s) rfl
          (by omega) (hstage_req s hs)
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) :=
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A (by dsimp [q]; omega)
        _ = 16 * A * (q + 1) := by ring
    have h_pt_markov : ∀ cs, cs.length = m_tot → (∀ d ∈ cs, 2 ≤ d) →
        (if whiteCountC c N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * stageProdC c N ξ R_stage W q cs := fun cs hlen _ => by
      by_cases hwc : whiteCountC c N 0 0 ξ cs < R_total
      · rw [ite_eq_left hwc]
        have hgd := stageGoodCountC_mul_R_le_whiteCountC c N ξ R_stage q cs (le_of_eq hlen.symm)
        have hgd_lt : stageGoodCountC c N ξ R_stage q cs < (q + 1) / 4 := by
          by_contra hnot
          have := Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot); omega
        set g := stageGoodCountC c N ξ R_stage q cs
        have hexp_nat : E_low + g ≤ P_exp * (q - g) :=
          stage_nat_exponent_ineq rfl h_Elow_le (by omega) hq_ge
        have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
        rw [stageProdC_eq_pow]
        change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
        rw [show W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) by dsimp [W]; rw [← pow_mul],
          show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
          show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div],
          show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
            (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
        exact (one_le_div (by positivity)).mpr h2pow
      · rw [ite_eq_right hwc]
        exact mul_nonneg (by positivity) (stageProdC_bounds c N ξ R_stage W hW1 q cs).1
    have hmarkov_mono := geomPairTupleExpect_mono_of_bd m_tot (W ^ q)
      (fun cs => if whiteCountC c N 0 0 ξ cs < R_total then (1 : ℝ) else 0)
      (fun cs => (1 / 2 : ℝ) ^ E_low * stageProdC c N ξ R_stage W q cs)
      (fun _ _ _ => by split_ifs <;> norm_num) h_pt_markov
      (fun cs _ _ => (mul_le_mul_of_nonneg_left (stageProdC_bounds c N ξ R_stage W hW1 q cs).2
        (by positivity)).trans (mul_le_of_le_one_left (pow_nonneg (by linarith) q)
        (pow_le_one₀ (by norm_num) (by norm_num))))
    rw [geomPairTupleExpect_mul_const] at hmarkov_mono
    have hmarkov_le := hmarkov_mono.trans (mul_le_of_le_one_right (by positivity) hexp_one)
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low :=
      (pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le
        (stage_nat_kr_ineq rfl h_Elow_le hq_ge)).trans
        ((by rw [pow_mul] : whiteBeta ^ (K1 * E_low) = (whiteBeta ^ K1) ^ E_low).trans_le
          (pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_Cout : (2 : ℝ) ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) by positivity])
        (le_max_right _ _)
    calc ‖syracTwistedCharAtC c θ N m ξ‖
        ≤ ‖syracTwistedShiftCharC c θ N 0 0 N ξ‖ := hred
      _ ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot (fun cs => if whiteCountC c N 0 0 ξ cs < R_total then 1 else 0) := htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_Cout (Real.rpow_nonneg hN_pos.le _)

/-- **Unconditional Odd-`c` Twisted Proposition 1.17 (`AllLevelTwistedFourierDecayC c`).** -/
theorem tao_twisted_proposition_1_17_c (c : ℤ) (hc : c % 3 ≠ 0) :
    AllLevelTwistedFourierDecayC c := by
  intro A
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le
      whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  exact ⟨_, by positivity,
    tao_twisted_proposition_1_17_c_explicit c hc K1 A (hK_β_le K1 (le_max_right _ _))⟩

/-- **Unconditional `AllLevelTwistedFourierDecay`** (closes the single remaining analytic
hypothesis inside `PostTaoBridge.TwistedComplexZModFourier`). -/
theorem tao_twisted_proposition_1_17_uncond : AllLevelTwistedFourierDecay := by
  intro A
  obtain ⟨C, hC, hbd⟩ := tao_twisted_proposition_1_17_c 1 (by decide) A
  refine ⟨C, hC, fun N m hN1 hNm ξ hξ θ => ?_⟩
  have h1 := hbd N m hN1 hNm ξ hξ θ
  have heq : syracTwistedCharAtC 1 θ N m ξ = syracTwistedCharAt θ N m ξ := by
    rw [syracTwistedCharAtC_eq]; simp
  rwa [heq] at h1

/-- **100% Zero-Premise Unconditional Odd-`c` Tao Remark 1.16 Theorem:**
For every odd `c : ℕ` with `c % 2 = 1` and `c % 3 ≠ 0` and every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)` holds unconditionally
(alongside quantitative Super-Orlicz shell transfer, `SyracuseFirstPassageStabilizationC c`,
`TaoTheorem13HarmonicC (c : ℤ)`, `3x + 5` trap-cycle compatibility `{1, 19, 23}`, and explicit
`collatz_conjecture_closed = false`). -/
theorem odd_c_tao_remark_1_16_unconditional {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ r : ℕ, 1 ≤ r → ∃ C_Green_r : ℝ, 0 < C_Green_r ∧
      ∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → oddCPreExhaustionFloor c + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
              (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
              2 / (2 : ℝ) ^ v) ∧
    SyracuseFirstPassageStabilizationC c ∧
    TaoTheorem13HarmonicC (c : ℤ) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNaturalDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC (c : ℤ) n ≤ 23 →
        (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  odd_c_tao_nat_density_one_closure_core tao_twisted_proposition_1_17_uncond hc_odd hc3

/-- **Principal Zero-Premise Verification Bundle (`PT #291`–`#297`):**
Bundles unconditional `AllLevelTwistedFourierDecay`, `AllLevelTwistedFourierDecayC c` (`c % 3 ≠ 0`),
unconditional odd-`c` Tao Remark 1.16 natural density `1` for every odd `c ≥ 1` with `3 ∤ c`,
`3x + 5` trap-cycle witnesses `{1, 19, 23}`, `c = 3` degeneracy, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_twisted_tao_remark_1_16_core :
    AllLevelTwistedFourierDecay ∧
    (∀ c : ℤ, c % 3 ≠ 0 → AllLevelTwistedFourierDecayC c) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n)) ∧
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      collatzOrbitAbsMinC 5 1 ≤ 1 ∧ collatzOrbitAbsMinC 5 19 ≤ 19 ∧
      collatzOrbitAbsMinC 5 23 ≤ 23 ∧
      ((collatzShortcutInt 5)^[3] 1 = 1 ∧ (collatzShortcutInt 5)^[5] 19 = 19 ∧
        (collatzShortcutInt 5)^[5] 23 = 23) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → collatzOrbitAbsMinC 5 n ≤ 23 →
        (collatzOrbitAbsMinC 5 n : ℝ) < f n) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨tao_twisted_proposition_1_17_uncond,
   tao_twisted_proposition_1_17_c,
   fun hc_odd hc3 f hf => ((odd_c_tao_remark_1_16_unconditional hc_odd hc3).2.2.2.1 f hf).2.2,
   five_trap_witnesses_compatible_with_nat_density_one,
   ⟨proposition_117_five_trap_and_c3_witness.2.2.1.1,
    proposition_117_five_trap_and_c3_witness.2.2.1.2⟩,
   ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCTwistedProposition117Core

/- APAF Bioinformatics | OddCTwistedProposition117Core.lean | Approved | 2026-12-26 -/
