/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase
import CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase
import CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase

/-!
# `SB-741` Core: `p = 3` `Term_(1,2)` Self-Similarity, Remainder Doubling, `DE-0646(a)`/`DE-0647(b,c)` Barriers, and Universal `k`-Step Lag Pullback Identity

Thin unconditional packaging core uniting Modules M1, M2, and M3 of milestone `SB-741`:
1. **M1 (`SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase`):** Exact `orderOf (2 : ZMod (3 ^ m))`,
   `g12Real3`-seeded shell chain `gP3Seq` (`gP3Seq 1 = g12Real3`, `gP3Seq 2 = g23Real3`,
   `gP3Seq 3 = g34Real3`), exact doubling identity `g(2y) = q⁻¹ g(y)` on `y ≡ 1 (mod 3)`,
   `Term_(1,2)` self-similarity recursion, remainder weight closed form `p3WRem / p3LambdaK`,
   strict positivity/monotonicity/limit `q^3 (2 - q^2) / (1 - q^2)^2`, exact `(1,4)` and `(3,2)`
   remainder doubling reductions, and the `g12Real3` vs `primShell` seed distinction at `q = 1/2`.
2. **M2 (`SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase`):** Universal `DE-0647(c)` `H_CS`
   equivalence/failure/asymptotic-failure theorems, exact `k = 2` `g12Real3` failure witnesses at
   `q ∈ {1/2, 2/3, 3/4}` and `H_REL` non-vacuity pass witnesses at `q ∈ {1/4, 1/2}`, universal
   `DE-0646(a)` causal `ℓ_suf = 1` sign-flip and signed `r_spike` theorems, sound integer interval
   DP `intervalDpOAvgEll1_sound`, and certified `(k = 4, d = 2, s_lo = 10)` witnesses at `q = 7/8`
   and `q = 4/5` (with external dual-interpreter 486-unit enclosure boundary documented explicitly).
3. **M3 (`PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase`):** Iterated transfer `kpIterOp`,
   adjoint `kpAdjIterOp`, projection `projVM`, and `qLagPullbackOp`; left projection cancellation
   on `V_{m + 1}`; universal `k`-step lag pullback identity `⟨K_p^k f, T_{r d₁} K_p^k f⟩ =
   ⟨f, Q_{m₀ + k + 1, r}^{(k)} f⟩`; shell iteration `g_{j + k + 2} = K_p^k g_{j + 2}`; exact
   `p = 5, M = 2` level-0 discrepancy (`4505/13981`, `-27496/13981` at `r = 13`) and `M = 4`
   `w = 1/2` witnesses (`‖g₁‖² = 23/45`, `‖g₂‖² = 12512/11439`, algebraic `Q₂`/`Q₃` pullbacks);
   and `DE-0647(b)` multi-lag tail-budget framing on `p ∈ {7, 23}`.

**Honest non-closure:** `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689`/`ChernoffExpTail` hubs,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase
open CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
open CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase
open CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase
open CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase

/-- Explicit `p = 3` non-vacuity witness spanning `k ∈ {2, 3, 4}` at `q ∈ {1/4, 1/2, 2/3, 3/4}`:
    exact `Term_(1,2)` recursion, remainder splitting, `(1,4)` and `(3,2)` doubling reductions,
    `g12Real3` vs `primShell` seed distinction, `DE-0647(c)` `H_CS` failures, and `H_REL` passes. -/
theorem sb741_nonvacuity_witness_p3_k2_k3_k4 :
    (p3Term12 2 (1 / 2) = p3LambdaK 2 (1 / 2) * p3Lag1 1 (1 / 2) ∧
      p3Lag1 2 (1 / 2) = p3Term12 2 (1 / 2) + p3RemK 2 (1 / 2) ∧
      p3Term12 3 (1 / 2) = p3LambdaK 3 (1 / 2) * p3Lag1 2 (1 / 2) ∧
      p3Lag1 3 (1 / 2) = p3Term12 3 (1 / 2) + p3RemK 3 (1 / 2) ∧
      p3Term12 4 (1 / 4) = p3LambdaK 4 (1 / 4) * p3Lag1 3 (1 / 4) ∧
      p3Lag1 4 (1 / 4) = p3Term12 4 (1 / 4) + p3RemK 4 (1 / 4)) ∧
    (p3AffineCorr 2 8 5 (gP3Seq (1 / 2) 1) = (1 / 2 : ℝ) * p3AffineCorr 2 4 5 (gP3Seq (1 / 2) 1) ∧
      p3AffineCorr 2 8 5 (gP3Seq (1 / 2) 1) = (1 / 2 : ℝ) ^ 2 * p3AffineCorr 2 8 10 (gP3Seq (1 / 2) 1) ∧
      p3AffineCorr 3 8 5 (gP3Seq (1 / 2) 2) = (1 / 2 : ℝ) * p3AffineCorr 3 4 5 (gP3Seq (1 / 2) 2) ∧
      p3AffineCorr 4 8 5 (gP3Seq (1 / 4) 3) = (1 / 4 : ℝ) * p3AffineCorr 4 4 5 (gP3Seq (1 / 4) 3)) ∧
    (haarNormSq3 2 (g12Real3 (1 / 2)) = 20 / 21 ∧ haarNormSq3 3 (g23Real3 (1 / 2)) = 53300 / 67963 ∧
      haarNormSq3 2 (g12KpReal3 (1 / 2)) = 20 / 63 ∧ haarNormSq3 3 (g23KpReal3 (1 / 2)) = 62740 / 203889) ∧
    (¬ hcsClosureProp (p3K2WRem (1 / 2)) (p3K2Lambda2 (1 / 2)) |p3K2Lag1Prev (1 / 2) / haarNormSq3 2 (g12Real3 (1 / 2))| ∧
      ¬ hcsClosureProp (p3K2WRem (2 / 3)) (p3K2Lambda2 (2 / 3)) |p3K2Lag1Prev (2 / 3) / haarNormSq3 2 (g12Real3 (2 / 3))| ∧
      ¬ hcsClosureProp (p3K2WRem (3 / 4)) (p3K2Lambda2 (3 / 4)) |p3K2Lag1Prev (3 / 4) / haarNormSq3 2 (g12Real3 (3 / 4))|) ∧
    (hcsClosureProp (p3K2WRem (1 / 4)) (p3K2Lambda2 (1 / 4)) |p3K2Lag1Prev (1 / 4) / haarNormSq3 2 (g12Real3 (1 / 4))| ∧
      p3K2HRelRatio (1 / 4) < 1 ∧ p3K2HRelRatio (1 / 2) < 1) :=
  ⟨⟨p3Term12_eq_lambda_mul_lag1_prev (by decide) (by norm_num),
    p3Lag1_eq_term12_add_rem (by decide) (by norm_num) (by norm_num),
    p3Term12_eq_lambda_mul_lag1_prev (by decide) (by norm_num),
    p3Lag1_eq_term12_add_rem (by decide) (by norm_num) (by norm_num),
    p3Term12_eq_lambda_mul_lag1_prev (by decide) (by norm_num),
    p3Lag1_eq_term12_add_rem (by decide) (by norm_num) (by norm_num)⟩,
    ⟨(p3_corr32_eq_doubling_4z5_and_8z10 (by decide) (by norm_num)).1,
      (p3_corr32_eq_doubling_4z5_and_8z10 (by decide) (by norm_num)).2,
      (p3_corr32_eq_doubling_4z5_and_8z10 (by decide) (by norm_num)).1,
      (p3_corr32_eq_doubling_4z5_and_8z10 (by decide) (by norm_num)).1⟩,
    p3_g12_seed_vs_primShell_distinction_q_half,
    ⟨de0647c_hcs_failure_witnesses_k2_q_half_23_34.1.2.2.2,
      de0647c_hcs_failure_witnesses_k2_q_half_23_34.2.1.2.2.2,
      de0647c_hcs_failure_witnesses_k2_q_half_23_34.2.2.2.2.2⟩,
    ⟨hrel_nonvacuity_pass_witnesses_k2_q_quarter_half.1.1,
      hrel_nonvacuity_pass_witnesses_k2_q_quarter_half.1.2.2.2,
      hrel_nonvacuity_pass_witnesses_k2_q_quarter_half.2.2.2.2⟩⟩

/-- Explicit `p = 5, M = 4, w = 1/2` non-vacuity witness uniting `M = 2` level-0 discrepancy,
    exact `g₁`/`g₂` norms and subspace membership, and algebraic `Q₂`/`Q₃` pullback identities. -/
theorem sb741_nonvacuity_witness_p5_m4_whalf :
    let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
    let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
    let g3 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 2
    let g4 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 3
    let k3g1 := kpIterOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 0 3 g1
    (inVM 5 1 g1 ∧ haarNormSq g1 = 23 / 45 ∧ inVM 5 2 g2 ∧ haarNormSq g2 = 12512 / 11439) ∧
    (kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 ≠ g2 ∧
      haarNormSq (fun z => g2 z - kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 z) = 4505 / 13981) ∧
    (g3 = kpOp 5 1 2 (by decide) (by decide) (by decide) (1 / 2) g2 ∧
      g4 = kpIterOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 1 2 g2 ∧
      haarInner g4 (shiftedTildeOp 5 1 4 (1 * ordTwoModPow 5 1 (by decide)) g4) =
        haarInner g2 (qLagPullbackOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 1 2 1 g2) ∧
      haarInner k3g1 (shiftedTildeOp 5 1 4 (1 * ordTwoModPow 5 1 (by decide)) k3g1) =
        haarInner g1 (qLagPullbackOp 5 1 (by decide) (by decide) (by decide) (1 / 2) 0 3 1 g1)) :=
  ⟨p5_m4_whalf_exact_g1_g2_norm2_witness,
    ⟨p5_m2_kp_g1_ne_g2_witness.2.2.2, p5_m2_kp_g1_ne_g2_witness.2.2.1⟩,
    p5_m4_whalf_exact_q2_q3_pullback_witnesses⟩

/-- Explicit `DE-0646(a)` non-vacuity witness at `(k = 4, d = 2, s_lo = 10, q = 7/8)` and compact
    fallback `q = 4/5`, certifying `0 < o_avg(1)` and exact signed `r_spike(9) < -4.75`. -/
theorem sb741_nonvacuity_witness_de0646a_q78 :
    (∃ oPre : ℕ → ℝ, 0 < oPre 9 ∧ 0 < causalGPre (7 / 8) 4 8 oPre ∧
      0 < causalGPre (7 / 8) 4 9 oPre ∧ 0 < causalOAvgEll1 (7 / 8) 4 10 oPre ∧
      446 / 100 < causalRSpike (7 / 8) 4 8 oPre ∧ causalRSpike (7 / 8) 4 9 oPre < -475 / 100) ∧
    (∃ oPre : ℕ → ℝ, 0 < oPre 9 ∧ 0 < causalGPre (4 / 5) 4 9 oPre ∧
      449799 / (10 ^ 10 : ℝ) < causalOAvgEll1 (4 / 5) 4 10 oPre) :=
  de0646a_witness_nonvacuity_q78_and_q45

/-- Principal unconditional `SB-741` theorem bundle uniting Modules M1, M2, and M3:
    exact `p = 3` doubling, `Term_(1,2)` self-similarity recursion, remainder weight closed form /
    monotonicity / limit, `(1,4)` and `(3,2)` reductions, `DE-0647(c)` `H_CS` equivalence and
    asymptotic failure, `DE-0646(a)` sign-flip / signed `r_spike` / sound interval DP, universal
    `k`-step lag pullback projection identity, primitive-shell iteration `g_{j + k + 2} = K_p^k g_{j + 2}`,
    exact `p = 5, M = 4` witnesses, and `DE-0647(b)` multi-lag tail-budget framing on `p ∈ {7, 23}`
    (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem p3_term12_self_similarity_remainder_doubling_and_de0647_barriers_core :
    -- M1: doubling, Term_(1,2) recursion, remainder closed form/limit, (1,4)/(3,2) reductions
    (∀ {k : ℕ}, 1 ≤ k → ∀ {q : ℝ}, q ≠ 0 → ∀ {y : ℕ}, y % 3 = 1 →
      gP3Seq q k ((2 * y) % 3 ^ (k + 1)) = q⁻¹ * gP3Seq q k y) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ {q : ℝ}, 0 < q → q < 1 →
      p3Term12 k q = p3LambdaK k q * p3Lag1 (k - 1) q ∧ p3Lag1 k q = p3Term12 k q + p3RemK k q) ∧
    (∀ (k : ℕ) {q : ℝ}, 0 < q → q < 1 →
      p3WRem k q / p3LambdaK k q = q * (((1 - q ^ (2 * 3 ^ k)) / (1 - q ^ 2)) ^ 2 - 1)) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < p3WRem k q / p3LambdaK k q) ∧
      StrictMonoOn (fun q => p3WRem k q / p3LambdaK k q) (Set.Ioo (0 : ℝ) 1)) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 →
      Filter.Tendsto (fun k : ℕ => p3WRem k q / p3LambdaK k q) Filter.atTop
        (nhds (q ^ 3 * (2 - q ^ 2) / (1 - q ^ 2) ^ 2))) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ {q : ℝ}, q ≠ 0 →
      p3AffineCorr k 8 5 (gP3Seq q (k - 1)) = q * p3AffineCorr k 4 5 (gP3Seq q (k - 1)) ∧
      p3AffineCorr k 8 5 (gP3Seq q (k - 1)) = q ^ 2 * p3AffineCorr k 8 10 (gP3Seq q (k - 1))) ∧
    -- M2: DE-0647(c) H_CS barrier + DE-0646(a) sign-flip, signed r_spike, and interval DP soundness
    (∀ {wRem lam normSq lagPrev : ℝ}, 0 < normSq → 0 < lam →
      ((wRem * normSq < |lam * lagPrev|) ↔ hcsClosureProp wRem lam |lagPrev / normSq|)) ∧
    (∀ {rho1 wRem lam : ℕ → ℝ} {L : ℝ}, 0 < L → (∀ᶠ k in Filter.atTop, 0 < lam k) →
      Filter.Tendsto (fun k => |rho1 k|) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => wRem k / lam k) Filter.atTop (nhds L) →
      ∀ᶠ k in Filter.atTop, ¬ hcsClosureProp (wRem k) (lam k) |rho1 k|) ∧
    (∀ (q : ℝ) {k sLo : ℕ}, k < sLo → ∀ (oPre : ℕ → ℝ),
      causalOAvgEll1 q k sLo oPre = (1 - q) * causalGPre q k (sLo - 1) oPre + q ^ (sLo - k) * oPre k) ∧
    (∀ {q : ℝ} {k m : ℕ} (oPre : ℕ → ℝ), 0 < q → 0 < causalGPre q k (m - 1) oPre → 0 < oPre m →
      causalRSpike q k m oPre < 0 ∧ |causalRSpike q k m oPre| = oPre m / (q * causalGPre q k (m - 1) oPre)) ∧
    (∀ {q : ℝ} {k sLo S : ℕ}, k < sLo → 0 ≤ q → q ≤ 1 → ∀ (lo : ℕ → ℤ) (oPre : ℕ → ℝ),
      (∀ m, k ≤ m → m < sLo → (lo m : ℝ) / (S : ℝ) ≤ oPre m) →
      0 < intervalDpOAvgEll1 q k sLo S lo → 0 < causalOAvgEll1 q k sLo oPre) ∧
    -- M3: left projection cancellation, universal k-step lag pullback, shell iteration, DE-0647(b) framing
    (∀ {p : ℕ}, p.Prime → ∀ {m : ℕ} [NeZero (p ^ (m + 1))] {f g : (ZMod (p ^ (m + 1)))ˣ → ℂ},
      inVM p (m + 1) f → haarInner f (projVM p m g) = haarInner f g) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) (m₀ k r : ℕ),
      let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩
      let _ : NeZero (p ^ (m₀ + 1)) := ⟨pow_ne_zero (m₀ + 1) hp.pos.ne'⟩
      let _ : NeZero (p ^ (m₀ + k + 1)) := ⟨pow_ne_zero (m₀ + k + 1) hp.pos.ne'⟩
      ∀ {f : (ZMod (p ^ (m₀ + 1)))ˣ → ℂ}, inVM p (m₀ + 1) f →
        haarInner (kpIterOp p c hp hp_odd hc w m₀ k f)
          (shiftedTildeOp p c (m₀ + k + 1) (r * ordTwoModPow p 1 hp_odd)
            (kpIterOp p c hp hp_odd hc w m₀ k f)) =
        haarInner f (qLagPullbackOp p c hp hp_odd hc w m₀ k r f)) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ}, 0 < w → w < 1 → ∀ (j k : ℕ),
      primShell p c hp hp_odd hc w (j + 1 + k) =
        kpIterOp p c hp hp_odd hc w (j + 1) k (primShell p c hp hp_odd hc w (j + 1))) ∧
    (∀ (p rMin d₁ dCod : ℕ) (w : ℝ) (etaR : ℕ → ℝ),
      multiLagTailBudget rMin d₁ dCod w etaR < muMargin p w ↔
        ∑ r ∈ Finset.Icc 1 rMin, etaR r < muMargin p w - trivTailBound rMin d₁ dCod w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((76 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((74 : ℝ) / 200)) →
      0 < muMargin 7 w - trivTailBound 4 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((79 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) →
      0 < muMargin 23 w - trivTailBound 3 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w) :=
  ⟨fun hk _ hq _ hy => gP3Seq_doubling_eq_inv_q_mul hk hq hy,
    fun hk _ hq0 hq1 => ⟨p3Term12_eq_lambda_mul_lag1_prev hk hq0.ne', p3Lag1_eq_term12_add_rem hk hq0 hq1⟩,
    fun k _ hq0 hq1 => p3WRem_div_lambda_eq_closed_form k hq0 hq1,
    fun hk => p3WRem_div_lambda_pos_and_strictMono_q hk,
    fun hq0 hq1 => p3WRem_div_lambda_tendsto_asymp hq0 hq1,
    fun hk _ hq => p3_corr32_eq_doubling_4z5_and_8z10 hk hq,
    fun hn hl => de0647c_hcs_iff_hcsClosureProp hn hl,
    fun hL hl hr hrt => de0647c_hcs_asymptotic_failure_of_tendsto_zero hL hl hr hrt,
    fun q _ _ hk oPre => causalOAvgEll1_eq_gPre_add_base q hk oPre,
    fun oPre hq0 hg ho => de0646a_rSpike_sign_flip_and_abs oPre hq0 hg ho,
    fun hk hq0 hq1 lo oPre hle hp => intervalDpOAvgEll1_sound hk hq0 hq1 lo oPre hle hp,
    fun hp _ _ _ _ hf => haarInner_projVM_left_of_inVM hp hf,
    fun hp hp_odd hc w m₀ k r _ hf => haarInner_kpIter_shift_eq_qLagPullback hp hp_odd hc w m₀ k r hf,
    fun hp hp_odd hc _ hw0 hw1 j k => statH_primShell_eq_kpIter_of_ge_two hp hp_odd hc hw0 hw1 j k,
    de0647b_multilag_tail_budget_formula_and_p7_p23_framing.1,
    de0647b_multilag_tail_budget_formula_and_p7_p23_framing.2.1,
    de0647b_multilag_tail_budget_formula_and_p7_p23_framing.2.2.1⟩

end

end CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore

/- APAF Bioinformatics | P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.lean | Approved | 2026-12-29 -/
