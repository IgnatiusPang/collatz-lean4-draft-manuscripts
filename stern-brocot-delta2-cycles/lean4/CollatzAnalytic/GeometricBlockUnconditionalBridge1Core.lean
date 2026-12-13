/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DualClockAlmostLinearBridge1Core
import CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore

/-!
# Unconditional Quadratic-Block Bridge 1 Decay, `3^(L/2)` Barrier, & `L^(-4)` Reduction (`Track 45A`)

Establishes four unconditional and structural advances for `Bridge 1`:

1. **Unconditional `q ≠ 0` Depth Bound (`unconditional_q_nonzero_depth_bound`):**
   Whenever `circDist L ξ < 2^(L/2 - 1)` and `Nat.log 3 (circDist L ξ) < a ≤ 3 * r` with
   `r < L / 6`, any stubborn state forces `q ≠ 0`, yielding the unconditional lower bound
   `(2 : ℤ)^(L - 3*r) ≤ 160 * 2^(6*r + 2) * |s₀|` with zero external conjectures.
2. **Unconditional `q ≠ 0` Quadratic-Block Contraction & Uniform `tiltedTransferDP → 0`:**
   On blocks `B(r) = 32 * (6 * r + 2)^2 + 1`, proves unconditional contraction `1 - 1 / 4860000`
   per block (`unconditional_q_nonzero_quadratic_block_contraction`) and iterates along
   `quadR r₀ k ≤ (2000 * r₀)^(2^k)` (polylogarithmic in `L` for fixed `k`) to prove unconditionally:
   `∀ D ≥ 1, ∀ ε > 0, ∃ L₀, ∀ L ≥ L₀, ∀ ξ ≠ 0, circDist L ξ < L^D → tiltedTransferDP L ξ ≤ ε`
   (`unconditional_poly_band_tiltedTransferDP_tendsto_zero`).
3. **Unconditional High-Frequency `3^(L/2)` Barrier (`high_freq_three_pow_half_stubborn_barrier`):**
   Certifies that `ξ_hi = (3 : ZMod (2 ^ L)) ^ (L / 2)` keeps every `(r, a)` in the mean-strip
   box unconditionally inside `IsStubbornState L ξ_hi r a`, explaining why any Bridge 1 proof
   must exploit low-pass `circDist L ξ < L^D` beyond `q ≠ 0`.
4. **Sharpened `L^(-4)` Polynomial-Band Bridge 1 Closure (`poly_tail_four_closes_bridge1_post_meander`):**
   Shows `PolyBandTiltedFourthDecay` (`tiltedTransferDP ≤ C / L^4` on `circDist L ξ < L^2`)
   already implies `swap3Avg = O(L^(-5/2))`, `cellTV (a_half L) = O(L^(-1/2))`, `w1Dist = O(L^(-1/2))`,
   and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity.
-/

namespace CollatzAnalytic.GeometricBlockUnconditionalBridge1Core

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic CollatzAnalytic.BilinearCarryConvolutionEnergy CollatzAnalytic.Swap3DualValuationTrigBound CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore
  CollatzAnalytic.LowPassFourierCore CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore CollatzAnalytic.SwapHypercubeCellTransportContraction
  CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore CollatzAnalytic.ThreeStepBinomialCorridorCore
  CollatzAnalytic.SwapGridConstantZCore CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore CollatzAnalytic.DeterministicCrossingCore
  CollatzAnalytic.CramerSupermartingaleAndStripThinningCore CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
  CollatzAnalytic.EffectiveCorridorBridge1ClosureCore CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
  CollatzAnalytic.LadderLockPathAndZ3DualityBase CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore CollatzAnalytic.PathConstrainedNonZeroQBase CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
  CollatzAnalytic.CramerBinomialFourthMomentEscapeBase CollatzAnalytic.DiffusiveGamblersRuinBridge1Core CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase CollatzAnalytic.DualClockAlmostLinearBridge1Core
  CollatzAnalytic.DeterministicThreeFreeExhaustionBase CollatzAnalytic.ABCBridge1ReductionCore CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore

/-! ## 1. Unconditional `q ≠ 0` Depth Bound & Quadratic-Block Contraction -/

/-- **Unconditional `q ≠ 0` Depth Bound (`Track 45A`):**
Whenever `circDist L ξ < 2^(L/2 - 1)` and `Nat.log 3 (circDist L ξ) < a ≤ 3 * r` with `r < L / 6`,
any stubborn state forces `q ≠ 0` and `(2 : ℤ)^(L - 3*r) ≤ 160 * 2^(6*r + 2) * |s₀|`. -/
theorem unconditional_q_nonzero_depth_bound {L r a : ℕ} (hr6 : r < L / 6) (ha : a ≤ 3 * r)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2 - 1))
    (hlog : Nat.log 3 (circDist L ξ) < a) (hst : IsStubbornState L ξ r a) :
    (2 : ℤ) ^ (L - 3 * r) ≤ 160 * (2 : ℤ) ^ (6 * r + 2) *
      |srem (L - 3 * r) (proj3Residue L ξ r a)| := by
  have hrL : 3 * r ≤ L := by omega
  have hdist_M : circDist L ξ < 2 ^ (L - 3 * r) :=
    lt_of_lt_of_le (hdist.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
      (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r))
  have hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt hrL ξ hξ hdist_M
  have hnz := dgr_q0_elim_of_log_lt hrL ξ hs_ne hst hlog
  obtain ⟨q, ⟨hq_eq, _, _⟩, _⟩ := stubborn_q_duality_and_q0_burnin_cap hrL ξ hs_ne hst.2.1
  let M := L - 3 * r; let s := srem M (proj3Residue L ξ r a)
  let v := padicValNat 3 s.natAbs; let u := threeFreePart s
  have htf := threeFreePart_spec hs_ne
  have hq0 : q ≠ 0 := fun hqz => hnz ⟨hst, by
    have h1 : (3 : ℤ) ^ (a + 1 + v) * u = srem L ξ := by rw [hq_eq, hqz, mul_zero, zero_add]
    calc (3 : ℤ) ^ (a + 1) * s = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ v * u) := by rw [htf.1]
      _ = (3 : ℤ) ^ (a + 1 + v) * u := by rw [pow_add]; ring
      _ = srem L ξ := h1⟩
  have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hcd_le : (circDist L ξ : ℤ) ≤ (2 : ℤ) ^ (M - 1) := by
    exact_mod_cast (hdist.le.trans (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega : L / 2 - 1 ≤ M - 1)))
  have hcd_eq : |srem L ξ| = (circDist L ξ : ℤ) := by rw [Int.abs_eq_natAbs, acorr_srem_natAbs_eq_circDist]
  have h2M_split : (2 : ℤ) ^ M = 2 * (2 : ℤ) ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
  have h2M_lb : (2 : ℤ) ^ (M - 1) ≤ |(2 : ℤ) ^ M * q + srem L ξ| := by
    have htri : (2 : ℤ) ^ M * |q| - |srem L ξ| ≤ |(2 : ℤ) ^ M * q + srem L ξ| := by
      have h1 := abs_add_le ((2 : ℤ) ^ M * q + srem L ξ) (-srem L ξ)
      rw [show ((2 : ℤ) ^ M * q + srem L ξ) + (-srem L ξ) = (2 : ℤ) ^ M * q by ring,
        abs_mul, abs_of_nonneg (by positivity), abs_neg] at h1
      exact sub_le_iff_le_add.mpr h1
    have hq_mul : (2 : ℤ) ^ M ≤ (2 : ℤ) ^ M * |q| := by nlinarith only [hq1, show (0 : ℤ) ≤ (2 : ℤ) ^ M by positivity]
    linarith only [htri, hq_mul, hcd_eq, hcd_le, h2M_split]
  have h3s_eq : |(2 : ℤ) ^ M * q + srem L ξ| = (3 : ℤ) ^ (a + 1) * |s| := by
    rw [show (2 : ℤ) ^ M * q + srem L ξ = (3 : ℤ) ^ (a + 1) * s by
      calc (2 : ℤ) ^ M * q + srem L ξ = (3 : ℤ) ^ (a + 1 + v) * u := hq_eq.symm
        _ = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ v * u) := by rw [pow_add]; ring
        _ = (3 : ℤ) ^ (a + 1) * s := by rw [htf.1], abs_mul, abs_of_nonneg (by positivity)]
  have h3a_le : (3 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (6 * r + 2) := by
    have h34 : 3 ^ (a + 1) ≤ 4 ^ (a + 1) := Nat.pow_le_pow_left (by decide) _
    have h42 : 4 ^ (a + 1) = 2 ^ (2 * (a + 1)) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
    have h2p : 2 ^ (2 * (a + 1)) ≤ 2 ^ (6 * r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast h34.trans (h42 ▸ h2p)
  have hpow_mul : (2 : ℤ) ^ (M - 1) ≤ (2 : ℤ) ^ (6 * r + 2) * |s| :=
    (h3s_eq ▸ h2M_lb).trans (mul_le_mul_of_nonneg_right h3a_le (abs_nonneg _))
  linarith only [h2M_split, hpow_mul, show (0 : ℤ) ≤ (2 : ℤ) ^ (6 * r + 2) * |s| by positivity]

/-- **Unconditional `q ≠ 0` Quadratic-Block Contraction (`Track 45A`):**
For `T = 6 * r + 2` and `B = 32 * T^2 + 1`, any post-burn-in start state `(r, a)` obeys
`tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000` with zero external hypotheses. -/
theorem unconditional_q_nonzero_quadratic_block_contraction {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2 - 1))
    (hRB : r + (32 * (6 * r + 2) ^ 2 + 1) + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hlog : Nat.log 3 (circDist L ξ) < a) :
    tailPathSum L ξ (32 * (6 * r + 2) ^ 2 + 4) r a (fun _ => 1) ≤ 1 - 1 / 4860000 := by
  let T := 6 * r + 2
  let B := 32 * T ^ 2 + 1
  change tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000
  have hdist_half : circDist L ξ < 2 ^ (L / 2) :=
    lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have htail2 : tailPathSum L ξ (B + 3) r a
      (fun ω => if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤ 47 / 48 := by
    by_cases hst : IsStubbornState L ξ r a
    · have hdep0 := unconditional_q_nonzero_depth_bound (by omega : r < L / 6) ha ξ hξ hdist hlog hst
      have hpt : ∀ ω : Fin (B + 3) → Fin 4,
          (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤
            (if -((T : ℝ)) ≤ cramerCenteredWalk B
                (fun i : Fin B => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩) then 1 else 0) := fun ω => by
        split_ifs with hg0 hwalk
        · exact le_rfl
        · exfalso
          let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
          have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
            rw [pathA_take_eq B t a ω ht]
            exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r a ω hg0 t ht
          have hstrip := (stubborn_b_step_one_sided_lower_strip_and_v3_cap (T := T) ξ hξ hdist_half
            (by dsimp [B, T]; omega : r + B ≤ L / 6) ω' hall).2 hdep0
          exact hwalk hstrip
        · exact zero_le_one
        · exact le_rfl
      have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
      have h2 := tailPathSum_prefix_drop3 L ξ B r a
        (fun ω' => if -((T : ℝ)) ≤ cramerCenteredWalk B ω' then (1 : ℝ) else 0)
        (fun _ => by split_ifs <;> norm_num) ha
      have h3 := tailPathSum_le_cramerPathProb L ξ B r a
        (fun ω' => if -((T : ℝ)) ≤ cramerCenteredWalk B ω' then (1 : ℝ) else 0)
        (fun _ => by split_ifs <;> norm_num)
      have h4 := dgr_sum_filter_ite (cramerPathProb B) (fun ω' : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω')
      exact h1.trans (h2.trans (h3.trans (h4.trans_le (cramer_one_sided_lower_escape_one_48th T))))
    · have hzero : ∀ ω : Fin (B + 3) → Fin 4, (if greedyNSCount L ξ (B + 3) r a ω = 0 then (1 : ℝ) else 0) ≤ 0 := fun ω => by
        have hg_pos : 1 ≤ greedyNSCount L ξ (B + 3) r a ω := by
          unfold greedyNSCount; simp only [hst, not_false_eq_true, ↓reduceIte]; omega
        simp [Nat.ne_of_gt hg_pos]
      have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hzero
      have hz_eq : tailPathSum L ξ (B + 3) r a (fun _ => (0 : ℝ)) = 0 := by
        simpa using tailPathSum_const_mul L ξ 0 (B + 3) r a (fun _ => 1)
      rw [hz_eq] at h1; linarith only [h1]
  have hc₀_pos : (0 : ℝ) < (1 - 1 / 101250 : ℝ) := by norm_num
  have hpt : ∀ ω : Fin (B + 3) → Fin 4,
      (1 : ℝ) ≤ (1 - 1 / 101250 : ℝ) * (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ)) +
        (1 / 101250 : ℝ) * (if greedyNSCount L ξ (B + 3) r a ω = 0 then 1 else 0) := fun ω => by
    by_cases hg0 : greedyNSCount L ξ (B + 3) r a ω = 0
    · simp [hg0]
    · have hpow : (1 - 1 / 101250 : ℝ) ^ greedyNSCount L ξ (B + 3) r a ω ≤ (1 - 1 / 101250 : ℝ) := by
        simpa using pow_le_pow_of_le_one hc₀_pos.le (by norm_num) (Nat.one_le_iff_ne_zero.mpr hg0)
      have hdiv : (1 : ℝ) ≤ (1 - 1 / 101250 : ℝ) * ((1 - 1 / 101250 : ℝ) ^ greedyNSCount L ξ (B + 3) r a ω)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (pow_pos hc₀_pos _)]; exact hpow
      rw [zpow_neg, zpow_natCast]; simp only [hg0, ↓reduceIte, mul_zero, add_zero]; exact hdiv
  have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
  rw [tailPathSum_add, tailPathSum_const_mul, tailPathSum_const_mul] at h1
  have hsm := greedy_three_spaced_supermartingale_le_one L ξ (B + 3) r a (by dsimp [B, T]; omega) ha
  have hsm_mul : (1 - 1 / 101250 : ℝ) * tailPathSum L ξ (B + 3) r a
      (fun ω => (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ))) ≤ (1 - 1 / 101250 : ℝ) :=
    (mul_le_mul_of_nonneg_left hsm hc₀_pos.le).trans_eq (mul_one _)
  linarith only [h1, hsm_mul, htail2]

/-! ## 2. Unconditional Quadratic Iteration & Uniform `tiltedTransferDP L ξ → 0` -/

/-- Canonical quadratic-block slice schedule `r_{k+1} = r_k + 32 * (6 * r_k + 2)^2 + 4`. -/
def quadR (r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | k + 1 => quadR r₀ k + 32 * (6 * quadR r₀ k + 2) ^ 2 + 4

lemma quadR_mono (r₀ : ℕ) : ∀ k : ℕ, r₀ ≤ quadR r₀ k
  | 0 => le_rfl
  | k + 1 => by
      have hk := quadR_mono r₀ k
      change r₀ ≤ quadR r₀ k + 32 * (6 * quadR r₀ k + 2) ^ 2 + 4
      exact le_trans hk (by omega)

lemma two_thousand_mul_quadR_le {r₀ : ℕ} (hr₀ : 2 ≤ r₀) : ∀ k : ℕ,
    2000 * quadR r₀ k ≤ (2000 * r₀) ^ (2 ^ k)
  | 0 => by simp [quadR]
  | k + 1 => by
      have ih := two_thousand_mul_quadR_le hr₀ k
      have hk_ge : 2 ≤ quadR r₀ k := le_trans hr₀ (quadR_mono r₀ k)
      have hstep : quadR r₀ k + 32 * (6 * quadR r₀ k + 2) ^ 2 + 4 ≤ 2000 * (quadR r₀ k) ^ 2 := by
        have h1 : quadR r₀ k + 32 * (6 * quadR r₀ k + 2) ^ 2 + 4 =
            1152 * (quadR r₀ k) ^ 2 + 769 * quadR r₀ k + 132 := by ring
        rw [h1]; nlinarith only [hk_ge]
      calc 2000 * quadR r₀ (k + 1)
          = 2000 * (quadR r₀ k + 32 * (6 * quadR r₀ k + 2) ^ 2 + 4) := rfl
        _ ≤ 2000 * (2000 * (quadR r₀ k) ^ 2) := Nat.mul_le_mul_left 2000 hstep
        _ = (2000 * quadR r₀ k) ^ 2 := by ring
        _ ≤ ((2000 * r₀) ^ (2 ^ k)) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = (2000 * r₀) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

lemma unconditional_quadR_multi_block_pow {L : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2 - 1)) :
    ∀ (k r a : ℕ), quadR r k ≤ L / 6 → a ≤ 3 * r → Nat.log 3 (circDist L ξ) < a →
      tailPathSum L ξ (quadR r k - r) r a (fun _ => 1) ≤ (1 - 1 / 4860000 : ℝ) ^ k
  | 0, r, a, _, ha, _ => by
      have hsub : quadR r 0 - r = 0 := by simp [quadR]
      rw [hsub, pow_zero]
      exact tailPathSum_le_one_of_le L ξ 0 r a ha
  | k + 1, r, a, hk_hi, ha, hlog_lt => by
      let blk := 32 * (6 * r + 2) ^ 2 + 4
      let r₁ := r + blk
      have hquad_shift : ∀ m : ℕ, quadR r (m + 1) = quadR r₁ m := by
        intro m; induction m with
        | zero => rfl
        | succ m hm =>
            change quadR r (m + 1) + 32 * (6 * quadR r (m + 1) + 2) ^ 2 + 4 =
              quadR r₁ m + 32 * (6 * quadR r₁ m + 2) ^ 2 + 4
            rw [hm]
      have hm := quadR_mono r₁ k
      have hsub_eq : quadR r (k + 1) - r = blk + (quadR r₁ k - r₁) := by
        rw [hquad_shift k]; dsimp [r₁] at hm ⊢; omega
      rw [hsub_eq, tailPathSum_split]
      have hrec : ∀ ω₁ : Fin blk → Fin 4,
          tailPathSum L ξ (quadR r₁ k - r₁) (r + blk) (pathA a ω₁ blk) (fun _ => 1) ≤
            (1 - 1 / 4860000 : ℝ) ^ k := fun ω₁ => by
        have hpa_ge : a ≤ pathA a ω₁ blk := by
          have := pathA_mono a ω₁ (Nat.zero_le blk) le_rfl
          have h0 : pathA a ω₁ 0 = a := rfl
          linarith only [this, h0]
        have hpa_le : pathA a ω₁ blk ≤ 3 * (r + blk) := by
          have := pathA_le_add_three_mul a ω₁ blk le_rfl; omega
        have hk1_hi : quadR r₁ k ≤ L / 6 := by rwa [← hquad_shift k]
        exact unconditional_quadR_multi_block_pow ξ hξ hdist k r₁ (pathA a ω₁ blk)
          hk1_hi hpa_le (lt_of_lt_of_le hlog_lt hpa_ge)
      have h1 := tailPathSum_le_of_le L ξ blk r a _ _ hrec
      rw [show (fun _ : Fin blk → Fin 4 => (1 - 1 / 4860000 : ℝ) ^ k) =
          (fun _ => (1 - 1 / 4860000 : ℝ) ^ k * 1) from funext fun _ => by simp,
        tailPathSum_const_mul] at h1
      have hr1_le : r₁ ≤ quadR r (k + 1) := by rw [hquad_shift k]; exact quadR_mono r₁ k
      have hRB : r + (32 * (6 * r + 2) ^ 2 + 1) + 3 ≤ L / 6 := by
        have : r₁ = r + (32 * (6 * r + 2) ^ 2 + 1) + 3 := by dsimp [r₁, blk]; omega
        omega
      have hblk := unconditional_q_nonzero_quadratic_block_contraction ξ hξ hdist hRB ha hlog_lt
      have hpow_nn : 0 ≤ (1 - 1 / 4860000 : ℝ) ^ k := by positivity
      calc tailPathSum L ξ blk r a (fun ω₁ =>
              tailPathSum L ξ (quadR r₁ k - r₁) (r + blk) (pathA a ω₁ blk) (fun _ => 1))
          ≤ (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ blk r a (fun _ => 1) := h1
        _ ≤ (1 - 1 / 4860000 : ℝ) ^ k * (1 - 1 / 4860000 : ℝ) :=
            mul_le_mul_of_nonneg_left hblk hpow_nn
        _ = (1 - 1 / 4860000 : ℝ) ^ (k + 1) := (pow_succ (1 - 1 / 4860000 : ℝ) k).symm

private lemma gbub_pow_succ_le_two_pow (E : ℕ) :
    ∃ K₀ : ℕ, 17 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K → (K + 1) ^ E ≤ 2 ^ K := by
  by_cases hE0 : E = 0
  · subst hE0; exact ⟨17, le_rfl, fun K _ => by simpa using Nat.one_le_pow K 2 (by decide)⟩
  · have hE1 : 1 ≤ E := Nat.one_le_iff_ne_zero.mpr hE0
    let C₁ : ℝ := ((2 * E + 1 : ℕ) : ℝ) ^ E
    have hC1_pos : 0 < C₁ := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / C₁ by positivity) (by norm_num : (7 / 8 : ℝ) < 1)
    let K₀ := max 17 (2 * E + N)
    refine ⟨K₀, le_max_left _ _, fun K hK => ?_⟩
    have hK_ge : 2 * E ≤ K := by have : 2 * E + N ≤ K₀ := le_max_right _ _; omega
    have hK_N : N ≤ K := by have : 2 * E + N ≤ K₀ := le_max_right _ _; omega
    have hstep : ∀ t : ℕ, ((2 * E + t + 1 : ℕ) : ℝ) ^ E ≤ C₁ * (7 / 4 : ℝ) ^ t := by
      intro t; induction t with
      | zero => simp [C₁]
      | succ t ih =>
          let m := 2 * E + t + 1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hrat : ((m + 1 : ℕ) : ℝ) ^ E / (m : ℝ) ^ E ≤ (7 / 4 : ℝ) := by
            rw [← div_pow]
            have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
              push_cast; field_simp [hm_pos.ne']
            have hexp : (1 + 1 / (m : ℝ)) ^ E ≤ Real.exp ((E : ℝ) / (m : ℝ)) := by
              have hle := Real.add_one_le_exp (1 / (m : ℝ))
              rw [add_comm] at hle
              calc (1 + 1 / (m : ℝ)) ^ E ≤ (Real.exp (1 / (m : ℝ))) ^ E :=
                    pow_le_pow_left₀ (by positivity) hle E
                _ = Real.exp ((E : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ E).symm
                _ = Real.exp ((E : ℝ) / (m : ℝ)) := by ring_nf
            have hhalf : (E : ℝ) / (m : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hm_pos (by norm_num)]
              exact_mod_cast (by dsimp [m]; omega : E * 2 ≤ 1 * m)
            have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
                rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
              exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
            rw [h1]; exact hexp.trans ((Real.exp_le_exp.mpr hhalf).trans hexp_half)
          have hmul : ((m + 1 : ℕ) : ℝ) ^ E ≤ (7 / 4 : ℝ) * (m : ℝ) ^ E := by
            rwa [div_le_iff₀ (by positivity)] at hrat
          have hcast : 2 * E + (t + 1) + 1 = m + 1 := by dsimp [m]; omega
          calc ((2 * E + (t + 1) + 1 : ℕ) : ℝ) ^ E = ((m + 1 : ℕ) : ℝ) ^ E := by rw [hcast]
            _ ≤ (7 / 4 : ℝ) * (m : ℝ) ^ E := hmul
            _ ≤ (7 / 4 : ℝ) * (C₁ * (7 / 4 : ℝ) ^ t) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = C₁ * (7 / 4 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
    have hK_eq : K = 2 * E + (K - 2 * E) := by omega
    have hmain : ((K + 1 : ℕ) : ℝ) ^ E ≤ C₁ * (7 / 4 : ℝ) ^ (K - 2 * E) := by
      simpa [← hK_eq] using hstep (K - 2 * E)
    have h74_mono : (7 / 4 : ℝ) ^ (K - 2 * E) ≤ (7 / 4 : ℝ) ^ K :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le K (2 * E))
    have h78_mono : (7 / 8 : ℝ) ^ K ≤ (7 / 8 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_N
    have hpow_split : (7 / 4 : ℝ) ^ K = (7 / 8 : ℝ) ^ K * (2 : ℝ) ^ K := by
      rw [← mul_pow]; norm_num
    have hcomb : ((K + 1 : ℕ) : ℝ) ^ E ≤ (2 : ℝ) ^ K := calc
      ((K + 1 : ℕ) : ℝ) ^ E ≤ C₁ * (7 / 4 : ℝ) ^ K := hmain.trans (mul_le_mul_of_nonneg_left h74_mono hC1_pos.le)
      _ = (C₁ * (7 / 8 : ℝ) ^ K) * (2 : ℝ) ^ K := by rw [hpow_split, mul_assoc]
      _ ≤ (C₁ * (7 / 8 : ℝ) ^ N) * (2 : ℝ) ^ K := by gcongr
      _ ≤ 1 * (2 : ℝ) ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : C₁ * (7 / 8 : ℝ) ^ N < C₁ * (1 / C₁) := mul_lt_mul_of_pos_left hN hC1_pos
          have h2 : C₁ * (1 / C₁) = 1 := by field_simp [hC1_pos.ne']
          linarith only [h1, h2]
      _ = (2 : ℝ) ^ K := one_mul _
    exact_mod_cast hcomb

/-- **Unconditional Uniform Polynomial-Band Decay `tiltedTransferDP L ξ → 0` (`Track 45A`):**
Without any external conjecture (`abc`, Ridout, or Baker), for every fixed polynomial degree `D ≥ 1`
and `ε > 0`, `tiltedTransferDP L ξ ≤ ε` uniformly across all `0 < circDist L ξ < L^D`
for sufficiently large `L`. -/
theorem unconditional_poly_band_tiltedTransferDP_tendsto_zero :
    ∀ D : ℕ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → tiltedTransferDP L ξ ≤ ε := by
  intro D hD ε hε
  have hq_pos : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk_pow⟩ := exists_pow_lt_of_lt_one hq_pos (by norm_num : (1 - 1 / 4860000 : ℝ) < 1)
  obtain ⟨r_cut, hr_pow⟩ := exists_pow_lt_of_lt_one hq_pos (by norm_num : (91 / 100 : ℝ) < 1)
  let P : ℕ := 2 ^ k
  obtain ⟨K_pow, _, hpow_exp⟩ := gbub_pow_succ_le_two_pow (2 * P + 4)
  let C_m : ℕ := max 64 (max (4 * D + 10) (max r_cut (48000 * (D + 2))))
  let K_min : ℕ := max K_pow (max 60 (4 * C_m + 20))
  let L_big : ℕ := 2 ^ K_min
  have h64 : 64 ≤ L_big := le_trans (by decide : 64 ≤ 2 ^ 6)
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 6 ≤ 60)
      (le_trans (le_max_left _ _) (le_max_right K_pow _))))
  refine ⟨L_big, h64, fun L hL ξ hξ hdist => ?_⟩
  have hL64 : 64 ≤ L := h64.trans hL
  have hLne : L ≠ 0 := by omega
  have hK_log : K_min ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) hLne).mpr hL
  let M_L := Nat.log 2 L + 1
  have hM17 : 17 ≤ Nat.log 2 L := by
    have : 60 ≤ K_min := le_trans (le_max_left _ _) (le_max_right K_pow _); omega
  have hM4 : M_L ^ 4 ≤ L := (dgr_log_cube_le_pow2 (Nat.log 2 L) hM17).trans (Nat.pow_log_le_self 2 hLne)
  have hPow2P4 : M_L ^ (2 * P + 4) ≤ L :=
    (hpow_exp (Nat.log 2 L) (le_trans (le_max_left _ _) hK_log)).trans (Nat.pow_log_le_self 2 hLne)
  have hC_le : C_m ≤ M_L := by
    have : 4 * C_m + 20 ≤ K_min := le_trans (le_max_right _ _) (le_max_right K_pow _); omega
  have hLD_half : L ^ D < 2 ^ (L / 2 - 1) := by
    have hlt2 : L < 2 ^ M_L := Nat.lt_pow_succ_log_self (by decide) L
    have hpowD : L ^ D < (2 ^ M_L) ^ D := Nat.pow_lt_pow_left hlt2 (by omega)
    rw [← pow_mul] at hpowD
    have hD_le : D ≤ M_L := by
      have : 4 * D + 10 ≤ C_m := le_trans (le_max_left _ _) (le_max_right 64 _); omega
    have h4D : M_L * D ≤ M_L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left M_L hD_le
    have hsq : 4 * M_L ^ 2 ≤ L / 2 - 1 := by
      have hM2 : 16 ≤ M_L ^ 2 := by
        have h4 : 4 ≤ M_L := by omega
        calc 16 = 4 * 4 := by decide
          _ ≤ M_L * M_L := Nat.mul_le_mul h4 h4
          _ = M_L ^ 2 := (sq M_L).symm
      have h16m : 16 * M_L ^ 2 ≤ M_L ^ 4 := by
        calc 16 * M_L ^ 2 ≤ M_L ^ 2 * M_L ^ 2 := Nat.mul_le_mul_right _ hM2
          _ = M_L ^ 4 := by ring
      omega
    exact lt_of_lt_of_le hpowD (Nat.pow_le_pow_right (by decide) (by omega))
  have hdist_half : circDist L ξ < 2 ^ (L / 2 - 1) := hdist.trans hLD_half
  let r₀ := max 2 (2 * D * M_L)
  have hr₀_ge2 : 2 ≤ r₀ := le_max_left _ _
  have hr₀_rcut : r_cut ≤ r₀ := by
    have h1 : r_cut ≤ C_m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h3 : M_L ≤ 2 * D * M_L := by nlinarith only [hD, show 1 ≤ M_L by omega]
    exact le_trans h1 (le_trans hC_le (h3.trans (le_max_right 2 _)))
  have h2000_r0 : 2000 * r₀ ≤ M_L ^ 2 := by
    have hcm1 : 48000 * (D + 2) ≤ C_m :=
      le_trans (le_max_right r_cut _) (le_trans (le_max_right (4 * D + 10) _) (le_max_right 64 _))
    have hM1 : 1 ≤ M_L := by omega
    have hr0_ub : 2000 * r₀ ≤ 48000 * (D + 2) * M_L := by
      have h20 : 2000 * 2 ≤ 48000 * (D + 2) * M_L := by nlinarith only [hD, hM1]
      have h21 : 2000 * (2 * D * M_L) ≤ 48000 * (D + 2) * M_L := by nlinarith only [hD, hM1]
      rcases le_total 2 (2 * D * M_L) with hle | hle
      · rw [show r₀ = 2 * D * M_L by exact max_eq_right hle]; exact h21
      · rw [show r₀ = 2 by exact max_eq_left hle]; exact h20
    have h2 : 48000 * (D + 2) * M_L ≤ M_L * M_L := Nat.mul_le_mul_right M_L (hcm1.trans hC_le)
    rw [sq]; exact hr0_ub.trans h2
  have hquad_le : quadR r₀ k ≤ L / 6 := by
    have hpow := two_thousand_mul_quadR_le hr₀_ge2 k
    have hpow2 : (2000 * r₀) ^ P ≤ M_L ^ (2 * P) := by
      calc (2000 * r₀) ^ P ≤ (M_L ^ 2) ^ P := Nat.pow_le_pow_left h2000_r0 P
        _ = M_L ^ (2 * P) := by rw [← pow_mul]
    have h12000 : 12000 * M_L ^ (2 * P) ≤ M_L ^ (2 * P + 4) := by
      have h64_M : 64 ≤ M_L := le_trans (le_max_left _ _) hC_le
      have h12_4 : 12000 ≤ M_L ^ 4 := by
        calc 12000 ≤ 64 ^ 4 := by decide
          _ ≤ M_L ^ 4 := Nat.pow_le_pow_left h64_M 4
      calc 12000 * M_L ^ (2 * P) ≤ M_L ^ 4 * M_L ^ (2 * P) := Nat.mul_le_mul_right _ h12_4
        _ = M_L ^ (2 * P + 4) := by rw [← pow_add, Nat.add_comm]
    have h12_L : 12000 * quadR r₀ k ≤ L := by
      calc 12000 * quadR r₀ k = 6 * (2000 * quadR r₀ k) := by ring
        _ ≤ 6 * ((2000 * r₀) ^ P) := Nat.mul_le_mul_left 6 hpow
        _ ≤ 6 * M_L ^ (2 * P) := Nat.mul_le_mul_left 6 hpow2
        _ ≤ 12000 * M_L ^ (2 * P) := by omega
        _ ≤ M_L ^ (2 * P + 4) := h12000
        _ ≤ L := hPow2P4
    omega
  let R := L / 6
  have hr0_le_R : r₀ ≤ R := le_trans (quadR_mono r₀ k) hquad_le
  have hR3 : 3 * R ≤ L := by dsimp [R]; omega
  have hdp_le : tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) :=
    (tiltedTransferDP_le_sliceMass ξ hR3).trans_eq (tiltedSliceMass_eq_tailPathSum L ξ R)
  have hsplit_r0 : tailPathSum L ξ R 0 0 (fun _ => 1) =
      tailPathSum L ξ r₀ 0 0 (fun ω₁ => tailPathSum L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) (fun _ => 1)) := by
    have h1 := tailPathSum_split L ξ r₀ (R - r₀) 0 0
    rwa [show r₀ + (R - r₀) = R by omega, Nat.zero_add] at h1
  have hsplit_pt : ∀ ω₁ : Fin r₀ → Fin 4,
      tailPathSum L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) (fun _ => 1) ≤
        (if 2 * pathA 0 ω₁ r₀ < 3 * r₀ then 1 else 0) + (1 - 1 / 4860000 : ℝ) ^ k := fun ω₁ => by
    have ha1_le : pathA 0 ω₁ r₀ ≤ 3 * r₀ := by
      have := pathA_le_add_three_mul 0 ω₁ r₀ le_rfl; omega
    by_cases hlt : 2 * pathA 0 ω₁ r₀ < 3 * r₀
    · simp only [hlt, ↓reduceIte]
      have hle1 := tailPathSum_le_one_of_le L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) ha1_le
      linarith only [hle1, show (0 : ℝ) ≤ (1 - 1 / 4860000 : ℝ) ^ k by positivity]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hlog_b : Nat.log 3 (circDist L ξ) < pathA 0 ω₁ r₀ := by
        have hlt2 : L < 2 ^ M_L := Nat.lt_pow_succ_log_self (by decide) L
        have hpow_cd : circDist L ξ < (2 ^ M_L) ^ D := hdist.trans (Nat.pow_lt_pow_left hlt2 (by omega))
        rw [← pow_mul] at hpow_cd
        have h23 : 2 ^ (D * M_L) ≤ 3 ^ (D * M_L) := Nat.pow_le_pow_left (by decide) _
        have hcd_3 : circDist L ξ < 3 ^ (D * M_L) := by rw [mul_comm] at hpow_cd; exact hpow_cd.trans_le h23
        have hcd_pos : circDist L ξ ≠ 0 := Nat.ne_of_gt (abc_circDist_pos ξ hξ)
        have hlog3 : Nat.log 3 (circDist L ξ) < D * M_L := (Nat.log_lt_iff_lt_pow (by decide) hcd_pos).mpr hcd_3
        have hr0_ge_2DM : 2 * (D * M_L) ≤ r₀ := by rw [← mul_assoc]; exact le_max_right _ _
        have hp_ge : 3 * r₀ ≤ 2 * pathA 0 ω₁ r₀ := Nat.le_of_not_lt hlt
        omega
      have hk_len : quadR r₀ k - r₀ ≤ R - r₀ := Nat.sub_le_sub_right hquad_le r₀
      have htr := tailPathSum_truncate hk_len ξ ha1_le
      have hmblk := unconditional_quadR_multi_block_pow ξ hξ hdist_half k r₀ (pathA 0 ω₁ r₀)
        hquad_le ha1_le hlog_b
      exact htr.trans hmblk
  have h1 := tailPathSum_le_of_le L ξ r₀ 0 0 _ _ hsplit_pt
  rw [tailPathSum_add] at h1
  have htail_eq : tailPathSum L ξ r₀ 0 0 (fun _ => (1 - 1 / 4860000 : ℝ) ^ k) =
      (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ r₀ 0 0 (fun _ => 1) := by
    simpa [mul_one] using tailPathSum_const_mul L ξ ((1 - 1 / 4860000 : ℝ) ^ k) r₀ 0 0 (fun _ => 1)
  rw [htail_eq] at h1
  have hr0_one : tailPathSum L ξ r₀ 0 0 (fun _ => 1) ≤ 1 := tailPathSum_le_one_of_le L ξ r₀ 0 0 (by omega)
  have hterm2 : (1 - 1 / 4860000 : ℝ) ^ k * tailPathSum L ξ r₀ 0 0 (fun _ => 1) ≤
      (1 - 1 / 4860000 : ℝ) ^ k := (mul_le_mul_of_nonneg_left hr0_one (by positivity)).trans_eq (mul_one _)
  have hcher : tailPathSum L ξ r₀ 0 0 (fun ω₁ => if 2 * pathA 0 ω₁ r₀ < 3 * r₀ then 1 else 0) ≤
      (91 / 100 : ℝ) ^ r_cut :=
    (cramer_left_tail_chernoff_91_100 L r₀ ξ).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr₀_rcut)
  have hsum_R : tailPathSum L ξ R 0 0 (fun _ => 1) ≤ (91 / 100 : ℝ) ^ r_cut + (1 - 1 / 4860000 : ℝ) ^ k := by
    rw [hsplit_r0]; linarith only [h1, hterm2, hcher]
  linarith only [hdp_le, hsum_R, hk_pow, hr_pow]

/-! ## 3. Unconditional High-Frequency `3^(L/2)` Barrier -/

private lemma gbub_srem_pow_three {M d : ℕ} (hd : 160 * (3 : ℤ) ^ d ≤ (2 : ℤ) ^ M) :
    srem M ((3 : ZMod (2 ^ M)) ^ d) = (3 : ℤ) ^ d := by
  have hM1 : 1 ≤ M := by
    by_contra h0; have hm0 : M = 0 := by omega
    subst hm0; have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ d := by exact_mod_cast Nat.one_le_pow d 3 (by decide)
    linarith only [hd, h1]
  have h3_pos : (0 : ℤ) ≤ (3 : ℤ) ^ d := by exact_mod_cast Nat.zero_le (3 ^ d)
  have hhalf : 2 * |(3 : ℤ) ^ d| < (2 : ℤ) ^ M := by
    rw [abs_of_nonneg h3_pos]
    have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ d := by exact_mod_cast Nat.one_le_pow d 3 (by decide)
    linarith only [hd, h1]
  have hdvd : (2 : ℤ) ^ M ∣ srem M ((3 : ZMod (2 ^ M)) ^ d) - (3 : ℤ) ^ d := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp ?_
    rw [Int.cast_sub, srem_cast_zmod]; push_cast; rw [sub_self]
  have habs_lt : |srem M ((3 : ZMod (2 ^ M)) ^ d) - (3 : ℤ) ^ d| < (2 : ℤ) ^ M := by
    have h1 := abs_two_mul_srem_le M ((3 : ZMod (2 ^ M)) ^ d)
    have htri := abs_sub (srem M ((3 : ZMod (2 ^ M)) ^ d)) ((3 : ℤ) ^ d)
    linarith only [h1, htri, hhalf]
  rcases hdvd with ⟨m, hm⟩
  have hm0 : m = 0 := by
    by_contra hne
    have h2p : (0 : ℤ) < (2 : ℤ) ^ M := by exact_mod_cast pow_pos (by decide : 0 < 2) M
    have hge : (2 : ℤ) ^ M ≤ |srem M ((3 : ZMod (2 ^ M)) ^ d) - (3 : ℤ) ^ d| := by
      rw [hm, abs_mul, abs_of_pos h2p]; exact le_mul_of_one_le_right h2p.le (Int.one_le_abs hne)
    linarith only [habs_lt, hge]
  rw [hm0, mul_zero] at hm; exact eq_of_sub_eq_zero hm

/-- **Unconditional High-Frequency `3^(L/2)` Barrier (`Track 45A`):**
For `ξ_hi := (3 : ZMod (2 ^ L)) ^ (L / 2)`, every `(r, a)` in the cushioned mean strip
(`a + 5 ≤ L / 2`, `160 * 3^(L/2 - (a + 1)) ≤ 2^(L - 3*r)`) has exact residual
`srem (L - 3*r) (proj3Residue L ξ_hi r a) = 3^(L/2 - (a + 1))` and stays unconditionally in
`IsStubbornState L ξ_hi r a`. Moreover at `L ≥ 60`, `a = L / 2 - 5` satisfies this on every `r ≤ L / 6`. -/
theorem high_freq_three_pow_half_stubborn_barrier {L : ℕ} (hL : 60 ≤ L) :
    let ξ_hi : ZMod (2 ^ L) := (3 : ZMod (2 ^ L)) ^ (L / 2)
    ξ_hi ≠ 0 ∧
    (∀ r a : ℕ, 3 * (r + 1) ≤ L → a + 5 ≤ L / 2 → IsThreeStepCushioned r a →
      160 * (3 : ℤ) ^ (L / 2 - (a + 1)) ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ_hi r a) = (3 : ℤ) ^ (L / 2 - (a + 1)) ∧
      IsStubbornState L ξ_hi r a) ∧
    (∀ r : ℕ, r ≤ L / 6 → IsStubbornState L ξ_hi r (L / 2 - 5)) := by
  intro ξ_hi
  have hξ_ne : ξ_hi ≠ 0 := fun hzero => by
    have hdvd : 2 ^ L ∣ 3 ^ (L / 2) := (ZMod.natCast_eq_zero_iff (3 ^ (L / 2)) (2 ^ L)).mp (by simpa [ξ_hi] using hzero)
    have hcop : Nat.Coprime (2 ^ L) (3 ^ (L / 2)) := (by decide : Nat.Coprime 2 3).pow L (L / 2)
    have h2_eq1 : 2 ^ L = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have h60 : 2 ^ 60 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hstrip : ∀ r a : ℕ, 3 * (r + 1) ≤ L → a + 5 ≤ L / 2 → IsThreeStepCushioned r a →
      160 * (3 : ℤ) ^ (L / 2 - (a + 1)) ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ_hi r a) = (3 : ℤ) ^ (L / 2 - (a + 1)) ∧
      IsStubbornState L ξ_hi r a := fun r a hr1 ha5 hcush hbox => by
    let d := L / 2 - (a + 1)
    let M := L - 3 * r
    have hproj_eq : ∀ (r' a' : ℕ), 3 * r' ≤ L → a' + 1 ≤ L / 2 →
        proj3Residue L ξ_hi r' a' = (3 : ZMod (2 ^ (L - 3 * r'))) ^ (L / 2 - (a' + 1)) := by
      intro r' a' _ ha'
      unfold proj3Residue
      let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r'))) (ZMod (2 ^ (L - 3 * r')))
      change f (ξ_hi * (inv3ZMod L) ^ (a' + 1)) = _
      have hf3 : f ξ_hi = (3 : ZMod (2 ^ (L - 3 * r'))) ^ (L / 2) := by
        dsimp [ξ_hi]; rw [map_pow, map_ofNat]
      have hmul_f : f (ξ_hi * (inv3ZMod L) ^ (a' + 1)) = f ξ_hi * f ((inv3ZMod L) ^ (a' + 1)) :=
        map_mul f _ _
      rw [hmul_f, hf3, map_pow, threeStep_castHom_inv3 (Nat.sub_le L (3 * r'))]
      have hsplit : L / 2 = (L / 2 - (a' + 1)) + (a' + 1) := by omega
      conv_lhs => rw [hsplit, pow_add, mul_assoc, inv3_pow_cancel, mul_one]
    have hs0_eq : srem M (proj3Residue L ξ_hi r a) = (3 : ℤ) ^ d := by
      rw [hproj_eq r a (by omega) (by omega)]; exact gbub_srem_pow_three hbox
    let M₁ := L - 3 * (r + 1)
    have hbox₁ : 160 * (3 : ℤ) ^ (L / 2 - (a + 4)) ≤ (2 : ℤ) ^ M₁ := by
      have hd_eq : L / 2 - (a + 1) = (L / 2 - (a + 4)) + 3 := by omega
      have h2M_eq : (2 : ℤ) ^ M = 8 * (2 : ℤ) ^ M₁ := by
        have hM_split : M = M₁ + 3 := by dsimp [M, M₁]; omega
        rw [hM_split, pow_add]; ring
      rw [hd_eq, pow_add] at hbox
      have hnonneg : (0 : ℤ) ≤ (3 : ℤ) ^ (L / 2 - (a + 4)) := by exact_mod_cast Nat.zero_le _
      linarith only [hbox, h2M_eq, hnonneg]
    have hs1_eq : srem M₁ (proj3Residue L ξ_hi (r + 1) (a + 3)) = (3 : ℤ) ^ (L / 2 - (a + 4)) := by
      rw [hproj_eq (r + 1) (a + 3) hr1 (by omega)]
      simpa [show a + 3 + 1 = a + 4 by ring] using gbub_srem_pow_three hbox₁
    refine ⟨hs0_eq, hcush, ?_, ?_, ?_, ?_⟩
    · rw [hs0_eq, abs_of_nonneg (by positivity)]; exact hbox
    · rw [hs0_eq]
      have hd4 : L / 2 - (a + 1) = 4 + (d - 4) := by dsimp [d]; omega
      conv_rhs => rw [show d = L / 2 - (a + 1) from rfl, hd4, pow_add]
      exact ⟨(3 : ℤ) ^ (d - 4), by norm_num⟩
    · rw [hs0_eq, hs1_eq]
      have hd3 : d = 3 + (L / 2 - (a + 4)) := by dsimp [d]; omega
      rw [hd3, pow_add]; norm_num
    · rw [hs1_eq, abs_of_nonneg (by positivity)]
      linarith only [hbox₁, show (0 : ℤ) ≤ (3 : ℤ) ^ (L / 2 - (a + 4)) by positivity]
  refine ⟨hξ_ne, hstrip, fun r hr => ?_⟩
  have h5_le : (L / 2 - 5) + 5 ≤ L / 2 := by omega
  have hr1 : 3 * (r + 1) ≤ L := by omega
  have hcush : IsThreeStepCushioned r (L / 2 - 5) := by
    unfold IsThreeStepCushioned
    have hpow2 : 2 ^ (3 * (r + 2) + 2) ≤ 2 ^ (L / 2 + 8) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_32 : 2 ^ (L / 2 + 8) < 3 ^ (L / 2 - 5) := by
      have hdiv_step : ∀ m : ℕ, 30 ≤ m → 2 ^ (m + 8) < 3 ^ (m - 5) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
            have h2m : 2 ^ ((m + 1) + 8) = 2 * 2 ^ (m + 8) := by
              rw [show (m + 1) + 8 = (m + 8) + 1 by omega, pow_succ, mul_comm]
            have h3m : 3 ^ ((m + 1) - 5) = 3 * 3 ^ (m - 5) := by
              rw [show (m + 1) - 5 = (m - 5) + 1 by omega, pow_succ, mul_comm]
            rw [h2m, h3m]; omega
      exact hdiv_step (L / 2) (by omega)
    exact lt_of_le_of_lt hpow2 hpow_32
  have hbox : 160 * (3 : ℤ) ^ (L / 2 - ((L / 2 - 5) + 1)) ≤ (2 : ℤ) ^ (L - 3 * r) := by
    have hd_le : L / 2 - ((L / 2 - 5) + 1) ≤ 4 := by omega
    have h3_4 : (3 : ℤ) ^ (L / 2 - ((L / 2 - 5) + 1)) ≤ 81 := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hd_le).trans (by decide : 3 ^ 4 ≤ 81)
    have hM_30 : 30 ≤ L - 3 * r := by omega
    have h2_30 : (2 : ℤ) ^ 30 ≤ (2 : ℤ) ^ (L - 3 * r) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hM_30
    linarith only [h3_4, h2_30, show (160 : ℤ) * 81 ≤ (2 : ℤ) ^ 30 by decide]
  exact (hstrip r (L / 2 - 5) hr1 h5_le hcush hbox).2

/-! ## 4. Sharpened `L^(-4)` Polynomial-Band Bridge 1 Closure Reduction -/

/-- Polynomial-band `L^(-4)` decay hypothesis for `tiltedTransferDP` (`circDist L ξ < L^2`). -/
def PolyBandTiltedFourthDecay : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
    circDist L ξ < L ^ 2 → tiltedTransferDP L ξ ≤ C / (L : ℝ) ^ 4

/-- `√L`-scale logarithmic depth parameter `a_half L = max 1 (Nat.log 3 (Nat.sqrt L))`. -/
def a_half (L : ℕ) : ℕ :=
  max 1 (Nat.log 3 (Nat.sqrt L))

private lemma gbub_a_half_bounds {L : ℕ} (hL : 64 ≤ L) :
    1 ≤ a_half L ∧ (3 ^ a_half L : ℝ) ≤ Real.sqrt (L : ℝ) ∧ Real.sqrt (L : ℝ) ≤ 3 * (3 ^ a_half L : ℝ) := by
  have hsq8 : 8 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have hlog1 : 1 ≤ Nat.log 3 (Nat.sqrt L) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hmax : a_half L = Nat.log 3 (Nat.sqrt L) := by unfold a_half; omega
  have h3_le : 3 ^ a_half L ≤ Nat.sqrt L := by rw [hmax]; exact Nat.pow_log_le_self 3 (by omega)
  have hsq_lt : Nat.sqrt L < 3 ^ (a_half L + 1) := by rw [hmax]; exact Nat.lt_pow_succ_log_self (by decide) (Nat.sqrt L)
  have hsqrt_le : (Nat.sqrt L : ℝ) ≤ Real.sqrt (L : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (show (Nat.sqrt L) ^ 2 ≤ L by rw [sq]; exact Nat.sqrt_le L)
  have hlt_sqrt : Real.sqrt (L : ℝ) ≤ (Nat.sqrt L : ℝ) + 1 := by
    have hlt_nat : L < (Nat.sqrt L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt L
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hlt_nat.le⟩
  have hsq_le_3a : (Nat.sqrt L : ℝ) + 1 ≤ 3 * (3 ^ a_half L : ℝ) := by
    exact_mod_cast (by rwa [pow_succ, mul_comm] at hsq_lt : Nat.sqrt L + 1 ≤ 3 * 3 ^ a_half L)
  exact ⟨by unfold a_half; omega, (by exact_mod_cast h3_le : (3 ^ a_half L : ℝ) ≤ _).trans hsqrt_le,
    hlt_sqrt.trans hsq_le_3a⟩

private lemma gbub_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
  rw [Real.rpow_neg hx, one_div, Real.sqrt_eq_rpow]
  norm_num

private lemma gbub_rpow_neg_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 2 : ℝ)) = Real.sqrt x / x ^ 3 := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h52 : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two, Real.sqrt_eq_rpow]
  rw [Real.rpow_neg (le_of_lt hx), h52]; field_simp [hx.ne', hsq_pos.ne']; linarith only [hsq]

/-- **Sharpened `L^(-4)` Bridge 1 Closure (`Track 45A`):**
`PolyBandTiltedFourthDecay` implies `swap3Avg = O(L^(-5/2))` on `circDist L ξ < L^2`,
`cellTV (a_half L) = O(L^(-1/2))`, `w1Dist = O(L^(-1/2))`, and unconditional-form
Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity. -/
theorem poly_tail_four_closes_bridge1_post_meander (h4 : PolyBandTiltedFourthDecay) :
    (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 2 →
        swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 / 2 : ℝ))) ∧
    (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
      cellTV (a_half L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor (((1 / 2 : ℝ) / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  rcases h4 with ⟨C, hC_pos, L₁, hL1⟩
  obtain ⟨c₀, hc₀_pos, hspitz⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  let C_avg := C / c₀
  have hCavg_pos : 0 < C_avg := div_pos hC_pos hc₀_pos
  let L_cut := max 64 L₁
  have havg : ∀ L : ℕ, L_cut ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 2 →
      swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 / 2 : ℝ)) := fun L hL ξ hξ hdist => by
    have hL64 : 64 ≤ L := le_trans (le_max_left _ _) hL
    have hL1' : L₁ ≤ L := le_trans (le_max_right _ _) hL
    have hdp := hL1 L hL1' ξ hξ hdist
    have hsp := hspitz L (by omega)
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hdp_swap : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (C / (L : ℝ) ^ 4) :=
      (swap3TransferDP_le_two_pow_binEntropy_mul_tilted (by omega) ξ).trans (mul_le_mul_of_nonneg_left hdp h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (C / (L : ℝ) ^ 4)) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_swap hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
      _ = (C / c₀) * (Real.sqrt (L : ℝ) / (L : ℝ) ^ 3) := by
          field_simp [hc₀_pos.ne', h2H_pos.ne', hLr_pos.ne']
      _ = C_avg * (L : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [gbub_rpow_neg_five_halves hLr_pos]
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_half L : ℝ) + cellTV (a_half L) L (ballotProbH 1 1 L) + (3 ^ a_half L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, Real.sqrt (L : ℝ) * term L
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
  let C_tail : ℝ := 12 + 2 * C_avg
  let C_tv : ℝ := max C_tail C_pref + 1
  have hCtv_pos : 0 < C_tv := by positivity
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail / Real.sqrt (L : ℝ) := fun L hL => by
    have hL64 : 64 ≤ L := le_trans (le_max_left _ _) hL
    have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
    have hL2_le : L ^ 2 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)) hL8
    let R := L ^ 2
    let H := 2 ^ L / L
    have hH1 : 1 ≤ H := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hL2_le, hL64])
    have hHL_mul : H * L ≤ 2 ^ L := Nat.div_mul_le_self _ _
    have h2L_le : 2 ^ L ≤ 2 * H * L := by
      have hdiv : 2 ^ L < (H + 1) * L := by rw [mul_comm]; exact Nat.lt_mul_div_succ (2 ^ L) (by omega)
      have hH2 : H + 1 ≤ 2 * H := by omega
      exact le_trans hdiv.le (Nat.mul_le_mul_right L hH2)
    obtain ⟨ha1, h3a_le, hsq_le⟩ := gbub_a_half_bounds hL64
    have hHL : H + (2 ^ L + 3 ^ a_half L - 1) / 3 ^ a_half L + 1 ≤ 2 ^ L := by
      have hH_quarter : H ≤ 2 ^ L / 64 := Nat.div_le_div_left hL64 (by decide)
      have h3a_ge3 : 3 ≤ 3 ^ a_half L :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have hdiv3 : (2 ^ L + 3 ^ a_half L - 1) / 3 ^ a_half L ≤ 2 ^ L / 3 + 1 :=
        le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a_half L) (by positivity))
          (Nat.add_le_add_right (Nat.div_le_div_left h3a_ge3 (by decide)) 1)
      have h2L100 : 100 ≤ 2 ^ L := le_trans (by decide : 100 ≤ 64 ^ 8) (le_trans (Nat.pow_le_pow_left hL64 8) hL8)
      omega
    let ε := C_avg * (L : ℝ) ^ (-(5 / 2 : ℝ))
    have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 (by nlinarith only [hL64])
      hL2_le hHL (sum_ballotLiftIndH_one_pos L) ε (by positivity) (havg L hL)
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLr_pos
    have hsq_sq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hLr_pos.le
    have hsq_inv : 1 / Real.sqrt (L : ℝ) = Real.sqrt (L : ℝ) / (L : ℝ) := by
      field_simp [hLr_pos.ne', hsq_pos.ne']; linarith only [hsq_sq]
    have ht1 : 2 / (3 ^ a_half L : ℝ) ≤ 6 / Real.sqrt (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsq_pos]; linarith only [hsq_le]
    have ht2 : (3 ^ a_half L : ℝ) / (2 ^ L : ℝ) ≤ 1 / Real.sqrt (L : ℝ) := by
      have h2L_ge : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by exact_mod_cast hL2_le
      calc (3 ^ a_half L : ℝ) / (2 ^ L : ℝ) ≤ Real.sqrt (L : ℝ) / (L : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) h3a_le (by positivity) h2L_ge
        _ ≤ Real.sqrt (L : ℝ) / (L : ℝ) := div_le_div_of_nonneg_left hsq_pos.le hLr_pos
            (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega))
        _ = 1 / Real.sqrt (L : ℝ) := hsq_inv.symm
    have ht3a : ((3 ^ a_half L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 1 / Real.sqrt (L : ℝ) := by
      have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hLr_pos]; exact_mod_cast (by nlinarith only [hHL_mul])
      calc ((3 ^ a_half L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ))
          = (3 ^ a_half L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ Real.sqrt (L : ℝ) * (1 / (L : ℝ)) := mul_le_mul h3a_le hH_div (by positivity) hsq_pos.le
        _ = 1 / Real.sqrt (L : ℝ) := by rw [mul_one_div, hsq_inv]
    have ht3b : ((3 ^ a_half L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ 1 / Real.sqrt (L : ℝ) := by
      calc ((3 ^ a_half L : ℝ) / 2) * (1 / (2 ^ L : ℝ))
          = (1 / 2 : ℝ) * ((3 ^ a_half L : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ 1 * (1 / Real.sqrt (L : ℝ)) := mul_le_mul (by norm_num) ht2 (by positivity) (by norm_num)
        _ = 1 / Real.sqrt (L : ℝ) := one_mul _
    have ht3c : ((3 ^ a_half L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 1 / Real.sqrt (L : ℝ) := by
      have hdiv : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hLr_pos]
        exact_mod_cast (by dsimp [R]; nlinarith only [h2L_le] : 2 ^ L * L ≤ 2 * (H * R))
      calc ((3 ^ a_half L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
          ≤ (Real.sqrt (L : ℝ) / 2) * (2 / (L : ℝ)) := mul_le_mul (by linarith only [h3a_le]) hdiv (by positivity) (by positivity)
        _ = Real.sqrt (L : ℝ) / (L : ℝ) := by field_simp [hLr_pos.ne']
        _ = 1 / Real.sqrt (L : ℝ) := hsq_inv.symm
    have ht4 : (1 + (3 ^ a_half L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤
        2 * C_avg / Real.sqrt (L : ℝ) := by
      have hfac : 1 + (3 ^ a_half L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
        have hsqrt8 : (8 : ℝ) ≤ Real.sqrt (L : ℝ) := by
          rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL64)
        have hadd : (3 ^ a_half L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) =
            ((3 ^ a_half L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ))) + ((3 ^ a_half L : ℝ) / (2 ^ L : ℝ)) := by ring
        have hpart1 : (3 ^ a_half L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) ≤ 1 / Real.sqrt (L : ℝ) := by
          have := ht3a; linarith only [this, show ((3 ^ a_half L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) =
            (3 ^ a_half L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) by ring]
        have hinv1 : 1 / Real.sqrt (L : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hsqrt8])
        linarith only [hadd, hpart1, ht2, hinv1]
      have hRe : (R : ℝ) * ε = C_avg / Real.sqrt (L : ℝ) := by
        dsimp [R, ε]; rw [gbub_rpow_neg_five_halves hLr_pos]
        calc ((L ^ 2 : ℕ) : ℝ) * (C_avg * (Real.sqrt (L : ℝ) / (L : ℝ) ^ 3))
            = C_avg * (Real.sqrt (L : ℝ) / (L : ℝ)) := by push_cast; field_simp [hLr_pos.ne']
          _ = C_avg / Real.sqrt (L : ℝ) := by rw [← hsq_inv]; ring
      calc (1 + (3 ^ a_half L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε
          ≤ 2 * ((R : ℝ) * ε) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = 2 * C_avg / Real.sqrt (L : ℝ) := by rw [hRe]; ring
    dsimp [term, C_tail]
    have hsplit : ((3 ^ a_half L : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
        ((3 ^ a_half L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
          ((3 ^ a_half L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
          ((3 ^ a_half L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
    rw [hsplit] at hcell
    have h12 : (12 + 2 * C_avg) / Real.sqrt (L : ℝ) = 12 / Real.sqrt (L : ℝ) + 2 * C_avg / Real.sqrt (L : ℝ) := by ring
    have hsum10 : 6 / Real.sqrt (L : ℝ) + 1 / Real.sqrt (L : ℝ) + 1 / Real.sqrt (L : ℝ) +
        1 / Real.sqrt (L : ℝ) + 1 / Real.sqrt (L : ℝ) ≤ 12 / Real.sqrt (L : ℝ) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
    linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, h12, hsum10]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ)) := fun L hL => by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLr
    rw [gbub_rpow_neg_half hLr.le, mul_one_div]
    by_cases hcut : L_cut ≤ L
    · exact (htail_bound L hcut).trans (div_le_div_of_nonneg_right (by dsimp [C_tv]; linarith [le_max_left C_tail C_pref]) hsq_pos.le)
    · have hnn : ∀ i ∈ Finset.Ico 2 L_cut, 0 ≤ Real.sqrt (i : ℝ) * term i := fun i _ =>
        mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
      have hle : Real.sqrt (L : ℝ) * term L ≤ C_pref :=
        Finset.single_le_sum hnn (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_le hcut⟩)
      have ht : term L ≤ C_pref / Real.sqrt (L : ℝ) := (le_div_iff₀ hsq_pos).mpr (by linarith only [hle])
      have hC : C_pref ≤ C_tv := by dsimp [C_tv]; linarith [le_max_right C_tail C_pref]
      exact ht.trans (div_le_div_of_nonneg_right hC hsq_pos.le)
  have hcell_w1 : ∀ L : ℕ, 2 ≤ L →
      cellTV (a_half L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ)) := fun L hL => by
    have ht := hterm_all L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_half L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_half L) hwL
    have hnn1 : 0 ≤ 2 / (3 ^ a_half L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_half L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at ht
    exact ⟨by linarith only [ht, hnn1, hnn2], by linarith only [ht, h1, h2]⟩
  have hpost := (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1
    C_tv (1 / 2 : ℝ) a_half hCtv_pos (by norm_num) hterm_all
  exact ⟨⟨C_avg, hCavg_pos, L_cut, le_max_left _ _, havg⟩, ⟨C_tv, hCtv_pos, hcell_w1⟩, hpost⟩

end CollatzAnalytic.GeometricBlockUnconditionalBridge1Core

-- APAF Bioinformatics | GeometricBlockUnconditionalBridge1Core.lean | Approved | 2026-12-13
