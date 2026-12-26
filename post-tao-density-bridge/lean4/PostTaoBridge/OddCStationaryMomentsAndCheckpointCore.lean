/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCModularTwistedTransferCore
import PostTaoBridge.OddCWindowedSuffixCheckpointCore
import PostTaoBridge.OddCSharpCriticalLpTransferCore

/-!
# Odd-`c` Stationary `L^{q₁}`, Super-Orlicz Moments, Double-Exp Step Decay, & Checkpoint Bridge

Track `1A-vi` (`PT #257`): extends `UnconditionalPolynomialNaturalDensity.lean`,
`SuperOrliczStationaryBound.lean`, `DoubleExpStationaryLp.lean`, and bridges
`OddCWindowedSuffixCheckpointCore.lean` (`#235`) uniformly across odd `c` (`3 ∤ c`) with
`c`-independent analytic constants via `mulOddCEquiv` (`collatz_conjecture_closed = false`):

1. **Exact `3`-adic unit-scaling equivalences (`Section 1`):**
   `allLevelTwistedFourierDecayC_iff`, `doubleExpTwistedFourierDecayC_iff`, `projMod3Pow_mulOddC`,
   and exact `c`-invariance of stationary `L^{q₁}` and super-Orlicz moments.
2. **Uniform odd-`c` stationary `L^{q₁}` (`q₁ ∈ (1, 2)`) & super-Orlicz bounds (`Section 2`):**
   `odd_c_stationary_lp_uniform_bound_of_twisted_fourier`,
   `odd_c_stationary_super_orlicz_uniform_bound`,
   `odd_c_stationary_superOrliczPsi_uniform_bound`, single-`c` corollaries under
   `AllLevelTwistedFourierDecayC c`, and the `p ∈ (1, 5/4)` polynomial dyadic-shell transfer
   specialisation `odd_c_unconditional_polynomial_full_dyadic_shell_transfer_bound`.
3. **Odd-`c` double-exponential twisted step decay (`Section 3`):**
   `syrTwistedDistC`, `syrTwistedDistC_mul`, `sum_norm_syrTwistedDistC_le_one`,
   `odd_c_twisted_liftDiffC_l1_double_exp_decay`, and single-`c` double-exponential stationary
   `L^{q₁}` corollary (complementing `OddCModularTwistedTransferCore.odd_c_stationary_lp_uniform_double_exp`).
4. **Windowed-suffix checkpoint & joint across-`S` fibre bridge (`Section 4`):**
   `syracuse_joint_across_sum_pointwise_fiber_bound_odd_c_of_log`,
   `c_one_joint_fiber_threshold_sharp`, and `checkpoint_window_good_exists_fiber_cap_odd_c`
   coupling `checkpoint_window_telescoping_and_tail_bound_odd_c` with the `c`-free `3`-value lock
   and `115 * 2 ^ (m - k)` pointwise fibre cap inside the checkpoint window.
-/

namespace PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCWindowedSuffixCheckpointCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSharpCriticalLpTransferCore

noncomputable section

/-! ## 1. Exact `3`-Adic Unit-Scaling Equivalences & Moment Invariance -/

/-- Inverse odd-`c` (`3 ∤ c`) unit scaling preserves non-divisibility by `3` in `ZMod (3 ^ N)`. -/
lemma not_three_dvd_mulOddCEquiv_symm {N : ℕ} (hN : 1 ≤ N) {c : ℤ} (hc : c % 3 ≠ 0)
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ ((mulOddCEquiv c N hc).symm ξ).val := by
  intro h3
  set ξ' := (mulOddCEquiv c N hc).symm ξ
  have hmul : ξ' * (c : ZMod (3 ^ N)) = ξ := by
    rw [mul_comm]
    exact (mulOddCEquiv c N hc).apply_symm_apply ξ
  have h3pow : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
  have h3prod : 3 ∣ ξ'.val * (c : ZMod (3 ^ N)).val := dvd_mul_of_dvd_left h3 _
  have hval : ξ.val = (ξ'.val * (c : ZMod (3 ^ N)).val) % 3 ^ N := by
    rw [← hmul, ZMod.val_mul]
  exact hξ (by rw [hval]; exact (Nat.dvd_mod_iff h3pow).mpr h3prod)

/-- For `3 ∤ c`, `AllLevelTwistedFourierDecayC c` is equivalent to `AllLevelTwistedFourierDecay`. -/
theorem allLevelTwistedFourierDecayC_iff (c : ℤ) (hc : c % 3 ≠ 0) :
    AllLevelTwistedFourierDecayC c ↔ AllLevelTwistedFourierDecay := by
  constructor
  · intro hdec A
    obtain ⟨C, hC_pos, hbd⟩ := hdec A
    refine ⟨C, hC_pos, fun N m hN1 hNm ξ hξ θ => ?_⟩
    let ξ' := (mulOddCEquiv c N hc).symm ξ
    have hξ' : ¬ 3 ∣ ξ'.val := not_three_dvd_mulOddCEquiv_symm hN1 hc hξ
    have hmul : ξ' * (c : ZMod (3 ^ N)) = ξ := by
      rw [mul_comm]
      exact (mulOddCEquiv c N hc).apply_symm_apply ξ
    have heq := syracTwistedCharAtC_eq c θ N m ξ'
    rw [hmul] at heq
    rw [← heq]
    exact hbd N m hN1 hNm ξ' hξ' θ
  · intro hdec
    exact allLevelTwistedFourierDecay_transfer hdec c hc

/-- For `3 ∤ c`, `DoubleExpTwistedFourierDecayC c` is equivalent to `DoubleExpTwistedFourierDecay`. -/
theorem doubleExpTwistedFourierDecayC_iff (c : ℤ) (hc : c % 3 ≠ 0) :
    DoubleExpTwistedFourierDecayC c ↔ DoubleExpTwistedFourierDecay := by
  constructor
  · intro hdec2
    obtain ⟨c₀, hc0_pos, hbd⟩ := hdec2
    refine ⟨c₀, hc0_pos, fun A hA1 N m hN1 hNm ξ hξ θ => ?_⟩
    let ξ' := (mulOddCEquiv c N hc).symm ξ
    have hξ' : ¬ 3 ∣ ξ'.val := not_three_dvd_mulOddCEquiv_symm hN1 hc hξ
    have hmul : ξ' * (c : ZMod (3 ^ N)) = ξ := by
      rw [mul_comm]
      exact (mulOddCEquiv c N hc).apply_symm_apply ξ
    have heq := syracTwistedCharAtC_eq c θ N m ξ'
    rw [hmul] at heq
    rw [← heq]
    exact hbd A hA1 N m hN1 hNm ξ' hξ' θ
  · intro hdec2
    exact doubleExpTwistedFourierDecay_transfer hdec2 c hc

/-- Compatibility of `projMod3Pow` with multiplication by `c : ℤ`. -/
theorem projMod3Pow_mulOddC (c : ℤ) (k₀ k₁ : ℕ) (hk : k₀ ≤ k₁) (w : ZMod (3 ^ k₁)) :
    projMod3Pow k₁ k₀ hk ((c : ZMod (3 ^ k₁)) * w) =
      (c : ZMod (3 ^ k₀)) * projMod3Pow k₁ k₀ hk w := by
  unfold projMod3Pow
  rw [map_mul, map_intCast]

/-- Exact invariance of the normalised stationary `L^{q₁}` moment under odd-`c` (`3 ∤ c`) scaling. -/
theorem stationarySyracuseMeasureC_lp_eq (c : ℤ) (hc : c % 3 ≠ 0) (q₁ : ℝ) (s : ℕ) :
    (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ =
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ := by
  congr 1
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w)) ^ q₁ = _
  rw [stationarySyracuseMeasureC_mul c s hc w]

/-- Exact invariance of the stationary super-Orlicz moment under odd-`c` (`3 ∤ c`) scaling. -/
theorem stationarySyracuseMeasureC_superOrlicz_eq (c : ℤ) (hc : c % 3 ≠ 0) (r s : ℕ) :
    ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasureC c s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w)) ^ r =
      ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasure s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasure s w)) ^ r := by
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w) *
      (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s ((c : ZMod (3 ^ s)) * w))) ^ r = _
  rw [stationarySyracuseMeasureC_mul c s hc w]

/-- Exact equivalence between the `superOrliczPsi` average and the weighted log-power sum. -/
theorem stationarySyracuseMeasureC_superOrliczPsi_eq_weighted (c : ℤ) (r s : ℕ) :
    (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        superOrliczPsi r ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) =
      ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasureC c s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w)) ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold superOrliczPsi
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  field_simp [h3pos.ne']

/-! ## 2. Uniform Odd-`c` Stationary `L^{q₁}` (`q₁ ∈ (1, 2)`) & Super-Orlicz Bounds -/

/-- **Uniform Odd-`c` Stationary `L^{q₁}` Bound (`q₁ ∈ (1, 2)`):**
Lifts `UnconditionalPolynomialNaturalDensity.stationary_lp_uniform_bound_of_twisted_fourier`
uniformly across every `c : ℤ` with `c % 3 ≠ 0` and a `c`-independent constant `C_stat > 0`. -/
theorem odd_c_stationary_lp_uniform_bound_of_twisted_fourier
    (hdec_all : AllLevelTwistedFourierDecay)
    (q₁ : ℝ) (hq1 : 1 < q₁) (hq2 : q₁ < 2) :
    ∃ C_stat : ℝ, 0 < C_stat ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤ C_stat := by
  obtain ⟨C_stat, hCs_pos, hbd⟩ :=
    stationary_lp_uniform_bound_of_twisted_fourier hdec_all q₁ hq1 hq2
  refine ⟨C_stat, hCs_pos, fun c hc s hs => ?_⟩
  rw [stationarySyracuseMeasureC_lp_eq c hc q₁ s]
  exact hbd s hs

/-- Single-`c` corollary of `odd_c_stationary_lp_uniform_bound_of_twisted_fourier` assuming only
`AllLevelTwistedFourierDecayC c`. -/
theorem odd_c_stationary_lp_uniform_bound_of_twisted_fourier_c
    (c : ℤ) (hc : c % 3 ≠ 0) (hdec_c : AllLevelTwistedFourierDecayC c)
    (q₁ : ℝ) (hq1 : 1 < q₁) (hq2 : q₁ < 2) :
    ∃ C_stat : ℝ, 0 < C_stat ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤ C_stat := by
  obtain ⟨C_stat, hCs_pos, hbd⟩ :=
    odd_c_stationary_lp_uniform_bound_of_twisted_fourier
      ((allLevelTwistedFourierDecayC_iff c hc).mp hdec_c) q₁ hq1 hq2
  exact ⟨C_stat, hCs_pos, fun s hs => hbd c hc s hs⟩

/-- **Uniform Odd-`c` Stationary Super-Orlicz Bound (`∀ r ≥ 1`):**
Lifts `SuperOrliczStationaryBound.stationary_super_orlicz_uniform_bound` uniformly across every
`c : ℤ` with `c % 3 ≠ 0` and a `c`-independent constant `C_Orlicz > 0`. -/
theorem odd_c_stationary_super_orlicz_uniform_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasureC c s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w)) ^ r ≤ C_Orlicz := by
  obtain ⟨C_Orlicz, hCo_pos, hbd⟩ := stationary_super_orlicz_uniform_bound hdec_all r hr
  refine ⟨C_Orlicz, hCo_pos, fun c hc s hs => ?_⟩
  rw [stationarySyracuseMeasureC_superOrlicz_eq c hc r s]
  exact hbd s hs

/-- Equivalent `superOrliczPsi` average form of `odd_c_stationary_super_orlicz_uniform_bound`. -/
theorem odd_c_stationary_superOrliczPsi_uniform_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        superOrliczPsi r ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ≤ C_Orlicz := by
  obtain ⟨C_Orlicz, hCo_pos, hbd⟩ := odd_c_stationary_super_orlicz_uniform_bound hdec_all r hr
  refine ⟨C_Orlicz, hCo_pos, fun c hc s hs => ?_⟩
  rw [stationarySyracuseMeasureC_superOrliczPsi_eq_weighted c r s]
  exact hbd c hc s hs

/-- Single-`c` corollary of `odd_c_stationary_super_orlicz_uniform_bound` assuming only
`AllLevelTwistedFourierDecayC c`. -/
theorem odd_c_stationary_super_orlicz_uniform_bound_of_twisted_fourier_c
    (c : ℤ) (hc : c % 3 ≠ 0) (hdec_c : AllLevelTwistedFourierDecayC c)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ s : ℕ, 1 ≤ s →
      ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasureC c s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w)) ^ r ≤ C_Orlicz := by
  obtain ⟨C_Orlicz, hCo_pos, hbd⟩ :=
    odd_c_stationary_super_orlicz_uniform_bound
      ((allLevelTwistedFourierDecayC_iff c hc).mp hdec_c) r hr
  exact ⟨C_Orlicz, hCo_pos, fun s hs => hbd c hc s hs⟩

/-- **Odd-`c` Polynomial Full Dyadic-Shell Transfer (`p ∈ (1, 5/4)`):**
Direct specialisation of `odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound`
(`PT #255`) matching the `p ∈ (1, 5/4)` regime of
`UnconditionalPolynomialNaturalDensity.unconditional_polynomial_full_dyadic_shell_transfer_bound`,
with `c`-independent analytic constants across all odd `c : ℕ` (`3 ∤ c`). -/
theorem odd_c_unconditional_polynomial_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp54 : p < 5 / 4) :
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    ∃ K_base : ℕ, 2000 ≤ K_base ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) K_base + v ≤ K →
          ∀ (δ : ℝ), 0 < δ →
            (∀ a < v,
              logDensityAt (collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
                (2 ^ (K - a + 1) - 1) ≤ δ) →
            dyadicShellDensity (collatzExceptionalSetC (c : ℤ) f) K ≤
              2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v := by
  have hp2 : p < 2 := by linarith
  obtain ⟨K_base, hKb, C_p, hCp, C_tail, hCt, hbd⟩ :=
    odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound hdec_all p hp1 hp2
  exact ⟨K_base, hKb, C_p, hCp, C_tail, hCt, fun {c} hc_odd hc3 => (hbd hc_odd hc3).2⟩

/-! ## 3. Odd-`c` Double-Exponential Twisted Step Decay (`DoubleExpStationaryLp.lean`) -/

/-- Odd-`c` twisted Syracuse offset distribution on `ZMod (3 ^ j)`. -/
def syrTwistedDistC (c : ℤ) (j : ℕ) (θ : ℝ) (w : ZMod (3 ^ j)) : ℂ :=
  geomTupleExpect j (fun l =>
    if syracIterOffsetC (c : ZMod (3 ^ j)) (halfMod3Pow j) l = w then
      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)
    else 0)

/-- Exact `3`-adic unit-scaling invariance of `syrTwistedDistC` for `3 ∤ c`. -/
theorem syrTwistedDistC_mul (c : ℤ) (j : ℕ) (hc : c % 3 ≠ 0) (θ : ℝ) (w : ZMod (3 ^ j)) :
    syrTwistedDistC c j θ ((c : ZMod (3 ^ j)) * w) = syrTwistedDist j θ w := by
  unfold syrTwistedDistC syrTwistedDist
  refine geomTupleExpect_congr_len j _ _ fun l _ _ => ?_
  have hiff :
      syracIterOffsetC (c : ZMod (3 ^ j)) (halfMod3Pow j) l = (c : ZMod (3 ^ j)) * w ↔
        syracIterOffset (halfMod3Pow j) l = w := by
    rw [syracIterOffsetC_eq_mul]
    constructor
    · intro heq
      exact (mulOddCEquiv c j hc).injective heq
    · intro heq
      rw [heq]
  simp only [hiff]

/-- Uniform `L^1` contraction `∑ w, ‖syrTwistedDistC c j θ w‖ ≤ 1` for all `3 ∤ c`. -/
theorem sum_norm_syrTwistedDistC_le_one (c : ℤ) (j : ℕ) (hc : c % 3 ≠ 0) (θ : ℝ) :
    ∑ w : ZMod (3 ^ j), ‖syrTwistedDistC c j θ w‖ ≤ 1 := by
  rw [← Equiv.sum_comp (mulOddCEquiv c j hc)]
  have hrew :
      (∑ w : ZMod (3 ^ j), ‖syrTwistedDistC c j θ (mulOddCEquiv c j hc w)‖) =
        ∑ w : ZMod (3 ^ j), ‖syrTwistedDist j θ w‖ :=
    Finset.sum_congr rfl fun w _ => by
      change ‖syrTwistedDistC c j θ ((c : ZMod (3 ^ j)) * w)‖ = _
      rw [syrTwistedDistC_mul c j hc θ w]
  rw [hrew]
  exact sum_norm_syrTwistedDist_le_one j θ

/-- **Odd-`c` Double-Exponential Twisted Lift-Difference `L^1` Decay (`∀ c % 3 ≠ 0`):**
Lifts `DoubleExpStationaryLp.twisted_liftDiffC_l1_double_exp_decay` uniformly across every
`c : ℤ` with `c % 3 ≠ 0` and a `c`-independent constant `c₁ > 0`. -/
theorem odd_c_twisted_liftDiffC_l1_double_exp_decay
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p_deg : ℕ, 1 ≤ p_deg →
      ∀ (θ : ℝ) (j : ℕ),
        ∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDistC c (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDistC c j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
          Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
  obtain ⟨c₁, hc1_pos, hbd⟩ := twisted_liftDiffC_l1_double_exp_decay hdec2
  refine ⟨c₁, hc1_pos, fun c hc p_deg hp1 θ j => ?_⟩
  rw [← Equiv.sum_comp (mulOddCEquiv c (j + 1) hc)]
  have hrew :
      (∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDistC c (j + 1) θ (mulOddCEquiv c (j + 1) hc w) -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDistC c j θ
                (projMod3Pow (j + 1) j (Nat.le_succ j) (mulOddCEquiv c (j + 1) hc w))‖) =
        ∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDist (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ :=
    Finset.sum_congr rfl fun w _ => by
      change ‖syrTwistedDistC c (j + 1) θ ((c : ZMod (3 ^ (j + 1))) * w) -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDistC c j θ
              (projMod3Pow (j + 1) j (Nat.le_succ j) ((c : ZMod (3 ^ (j + 1))) * w))‖ = _
      rw [syrTwistedDistC_mul c (j + 1) hc θ w,
        projMod3Pow_mulOddC c j (j + 1) (Nat.le_succ j) w,
        syrTwistedDistC_mul c j hc θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)]
  rw [hrew]
  exact hbd p_deg hp1 θ j

/-- Single-`c` double-exponential stationary `L^{q₁}` bound assuming only
`DoubleExpTwistedFourierDecayC c` (complementing the uniform
`OddCModularTwistedTransferCore.odd_c_stationary_lp_uniform_double_exp`). -/
theorem odd_c_stationary_lp_uniform_double_exp_of_c
    (c : ℤ) (hc : c % 3 ≠ 0) (hdec2c : DoubleExpTwistedFourierDecayC c) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
        Real.exp (Real.exp (c₂ / (2 - q₁))) := by
  obtain ⟨c₂, hc2_pos, hbd⟩ :=
    odd_c_stationary_lp_uniform_double_exp ((doubleExpTwistedFourierDecayC_iff c hc).mp hdec2c)
  exact ⟨c₂, hc2_pos, fun q₁ hq_lo hq_hi s hs => hbd c hc q₁ hq_lo hq_hi s hs⟩

/-! ## 4. Windowed-Suffix Checkpoint & Joint Across-`S` Fibre Bridge -/

/-- Logarithmic-threshold form of `syracuse_joint_across_sum_pointwise_fiber_bound_odd_c`
(`Nat.log 2 c + 6 ≤ k` replaces the explicit `16 * c ≤ 2 ^ (k - 1)` condition). -/
theorem syracuse_joint_across_sum_pointwise_fiber_bound_odd_c_of_log
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (m s k y : ℕ) (hk_log : Nat.log 2 c + 6 ≤ k) (hkm : k < m) (hs : 1 ≤ s)
    (hy : y ∈ oddDyadicShell (k + 1)) :
    let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
    (∀ u ∈ oddDyadicShell (m + 1),
      Nat.iterate (syrOddStepC c) s u = y →
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
      (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3)) ∧
    (((oddDyadicShell (m + 1)).filter (fun u =>
        Nat.iterate (syrOddStepC c) s u = y ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)).card ≤
      115 * 2 ^ (m - k)) :=
  syracuse_joint_across_sum_pointwise_fiber_bound_odd_c hc_odd hc3 m s k y
    (by omega) (sixteen_mul_le_two_pow_of_log_le (by omega) hk_log) hkm hs hy

/-- Sharpness check: at `c = 1`, `16 * c ≤ 2 ^ (k - 1)` holds tightly at `k = 5`, matching
`WindowedSuffixCheckpoint.syracuse_joint_across_sum_pointwise_fiber_bound`. -/
lemma c_one_joint_fiber_threshold_sharp :
    16 * (1 : ℕ) ≤ 2 ^ (5 - 1) ∧ ¬ (16 * (1 : ℕ) ≤ 2 ^ (4 - 1)) := by
  decide

/-- **Windowed-Suffix Checkpoint Coupled to `c`-Free Joint Across-`S` Fibre Cap:**
Directly links `checkpoint_window_telescoping_and_tail_bound_odd_c` and
`syracuse_joint_across_sum_pointwise_fiber_bound_odd_c` on the same dyadic shell
`oddDyadicShell (m + 1)` for every odd `c ≥ 1` (`3 ∤ c`), `4096 ≤ m`, and
`Nat.log 2 c + 6 ≤ k < m`. -/
theorem checkpoint_window_good_exists_fiber_cap_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (m k : ℕ) (hm : 4096 ≤ m) (hk_log : Nat.log 2 c + 6 ≤ k) (hkm : k < m) :
    let q := m / 22
    let t := 10 * q
    let w := m / 512
    let W := 8 * w
    let S := oddDyadicShell (m + 1)
    let E_bad := S.filter (fun u => ¬ (
      (∀ s ∈ Finset.Icc (t - W) t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
        (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
      (∃ s ∈ Finset.Icc (t - W) t,
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))
    (E_bad.card : ℝ) ≤
      ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ∧
    ∀ u ∈ S \ E_bad,
      ∃ s ∈ Finset.Icc (t - W) t,
        (2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum ∧
        ∀ y ∈ oddDyadicShell (k + 1), Nat.iterate (syrOddStepC c) s u = y →
          let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
          (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3) ∧
          (S.filter (fun v =>
            Nat.iterate (syrOddStepC c) s v = y ∧
            syracuseTupleC (syrHalvingTupleC c s v) < 16 * 2 ^ (syrHalvingTupleC c s v).sum)).card ≤
            115 * 2 ^ (m - k) := by
  intro q t w W S E_bad
  refine ⟨checkpoint_window_telescoping_and_tail_bound_odd_c hc_odd m hm, fun u hu => ?_⟩
  rw [Finset.mem_sdiff] at hu
  have hgood :
      (∀ s ∈ Finset.Icc (t - W) t,
        2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
        (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
      (∃ s ∈ Finset.Icc (t - W) t,
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) := by
    by_contra hnot
    exact hu.2 (Finset.mem_filter.mpr ⟨hu.1, hnot⟩)
  obtain ⟨s, hs_mem, hC_lt⟩ := hgood.2
  have hs_pos : 1 ≤ s := by
    have hlo := (Finset.mem_Icc.mp hs_mem).1
    dsimp [t, W, w, q] at hlo
    omega
  refine ⟨s, hs_mem, hgood.1 s hs_mem, hC_lt, fun y hy hy_eq => ?_⟩
  have hfib :=
    syracuse_joint_across_sum_pointwise_fiber_bound_odd_c_of_log
      hc_odd hc3 m s k y hk_log hkm hs_pos hy
  exact ⟨hfib.1 u hu.1 hy_eq hC_lt, hfib.2⟩

/-! ## 5. Principal Declaration (`PT #257`, Track `1A-vi`) -/

/-- **Principal Declaration (`PT #257`, Track `1A-vi`):**
Uniform odd-`c` (`3 ∤ c`) bundle lifting:
1. Exact `3`-adic unit-scaling equivalences `AllLevelTwistedFourierDecayC c ↔ AllLevelTwistedFourierDecay`
   and `DoubleExpTwistedFourierDecayC c ↔ DoubleExpTwistedFourierDecay`.
2. `c`-independent stationary `L^{q₁}` bound (`∀ q₁ ∈ (1, 2)`, `∀ c : ℤ` with `3 ∤ c`, `∀ s ≥ 1`).
3. `c`-independent stationary super-Orlicz bound (`∀ r ≥ 1`, `∀ c : ℤ` with `3 ∤ c`, `∀ s ≥ 1`)
   in both weighted log-power and `superOrliczPsi` average forms.
4. `c`-independent double-exponential twisted lift-difference `L^1` decay (`syrTwistedDistC`)
   and stationary `L^{q₁}` (`q₁ ∈ [3/2, 2)`) bound under `DoubleExpTwistedFourierDecay`.
5. Windowed-suffix checkpoint failure tail coupled directly to the `c`-free `3`-value lock and
   `115 * 2 ^ (m - k)` joint across-`S` pointwise fibre cap for every odd `c ≥ 1` (`3 ∤ c`) and
   `Nat.log 2 c + 6 ≤ k < m`, with `c = 1` sharpness witness and `collatz_conjecture_closed = false`. -/
theorem odd_c_stationary_moments_double_exp_and_checkpoint_core
    (hdec_all : AllLevelTwistedFourierDecay) :
    (∀ (c : ℤ), c % 3 ≠ 0 →
      (AllLevelTwistedFourierDecayC c ↔ AllLevelTwistedFourierDecay) ∧
      (DoubleExpTwistedFourierDecayC c ↔ DoubleExpTwistedFourierDecay)) ∧
    (∀ q₁ : ℝ, 1 < q₁ → q₁ < 2 →
      ∃ C_stat : ℝ, 0 < C_stat ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤ C_stat) ∧
    (∀ r : ℕ, 1 ≤ r →
      ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        (∑ w : ZMod (3 ^ s),
          stationarySyracuseMeasureC c s w *
            (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasureC c s w)) ^ r ≤ C_Orlicz) ∧
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          superOrliczPsi r ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ≤ C_Orlicz)) ∧
    (DoubleExpTwistedFourierDecay →
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ p_deg : ℕ, 1 ≤ p_deg →
        ∀ (θ : ℝ) (j : ℕ),
          ∑ w : ZMod (3 ^ (j + 1)),
            ‖syrTwistedDistC c (j + 1) θ w -
              (1 / 3 : ℂ) * twistedStepChar θ *
                syrTwistedDistC c j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
            Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / (((j + 1 : ℕ) : ℝ) ^ p_deg)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 →
        ∀ s : ℕ, 1 ≤ s →
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            ((3 : ℝ) ^ s * stationarySyracuseMeasureC c s w) ^ q₁ ≤
            Real.exp (Real.exp (c₂ / (2 - q₁))))) ∧
    (∀ (c m k : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 4096 ≤ m → Nat.log 2 c + 6 ≤ k → k < m →
      let q := m / 22
      let t := 10 * q
      let w := m / 512
      let W := 8 * w
      let S := oddDyadicShell (m + 1)
      let E_bad := S.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc (t - W) t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc (t - W) t,
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))
      (E_bad.card : ℝ) ≤
        ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ∧
      ∀ u ∈ S \ E_bad,
        ∃ s ∈ Finset.Icc (t - W) t,
          (2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
            (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum ∧
          ∀ y ∈ oddDyadicShell (k + 1), Nat.iterate (syrOddStepC c) s u = y →
            let S₀ := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (k + 1))
            (syrHalvingTupleC c s u).sum ∈ Finset.Icc (S₀ + 1) (S₀ + 3) ∧
            (S.filter (fun v =>
              Nat.iterate (syrOddStepC c) s v = y ∧
              syracuseTupleC (syrHalvingTupleC c s v) < 16 * 2 ^ (syrHalvingTupleC c s v).sum)).card ≤
              115 * 2 ^ (m - k)) ∧
    ((16 * (1 : ℕ) ≤ 2 ^ (5 - 1) ∧ ¬ (16 * (1 : ℕ) ≤ 2 ^ (4 - 1))) ∧
      syrOddStepC 5 1 = 1 ∧ 16 * 17 ≤ 2 ^ 9) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨fun c hc => ⟨allLevelTwistedFourierDecayC_iff c hc,
      doubleExpTwistedFourierDecayC_iff c hc⟩,
    odd_c_stationary_lp_uniform_bound_of_twisted_fourier hdec_all,
    fun r hr => ?_,
    fun hdec2 => ⟨odd_c_twisted_liftDiffC_l1_double_exp_decay hdec2,
      odd_c_stationary_lp_uniform_double_exp hdec2⟩,
    fun _ m k hc_odd hc3 hm hk_log hkm =>
      checkpoint_window_good_exists_fiber_cap_odd_c hc_odd hc3 m k hm hk_log hkm,
    ⟨c_one_joint_fiber_threshold_sharp, syrOddStepC_five_one, by decide⟩,
    ⟨false, rfl⟩⟩
  obtain ⟨C_Orlicz, hCo_pos, hbd⟩ := odd_c_stationary_super_orlicz_uniform_bound hdec_all r hr
  refine ⟨C_Orlicz, hCo_pos, fun c hc s hs => ⟨hbd c hc s hs, ?_⟩⟩
  rw [stationarySyracuseMeasureC_superOrliczPsi_eq_weighted c r s]
  exact hbd c hc s hs

end
end PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

/- APAF Bioinformatics | OddCStationaryMomentsAndCheckpointCore.lean | Approved | 2026-12-26 -/
