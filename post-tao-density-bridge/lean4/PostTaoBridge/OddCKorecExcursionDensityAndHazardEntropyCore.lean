/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PostTaoBridge.OddCKorecPowerDensityAndGlobalMinBase
import PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore

/-!
# Odd-`c` Korec Excursion Density, Global `M_α(c)`, & Harmonic Hazard-Entropy Core (`#249`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Block 6 Wall-2 core across **every odd `c ≥ 1`
with `3 ∤ c`**, pairing:

1. **`W2-B1` (from `OddCKorecPowerDensityAndGlobalMinBase`):**
   Sharp all-`γ ∈ (log 3 / log 4, 1]` Korec-Chernoff explicit finite-`N` power-saving natural
   density `natDensity (oddCKorecExcursionSet c γ) N ≤ C * N^(-(1 - β))` (direct geometric shell
   sum, zero `2x` exponent loss), `OddCMinBound c (Nat.floor (n^γ))` inclusion bridge, global
   `M_α(c)` `σ = 19/20` summability & `O(X^{19/20})` counting, explicit `3x + 5` witnesses
   `1, 19, 23 ∈ M_1(5)`, and `5x + 1` threshold contrast `log 3 / log 4 < 1 < log 5 / log 4`.
2. **`W2-B2` (paired strictly with `W2-B1`; NOT a standalone `5x + 1` falsifier):**
   On every non-periodic odd-`c` (`3 ∤ c`) Syracuse orbit, defines the normalised harmonic
   probability law `p_k^{(N)} = c P_N / (3 R_N P_{N+k})`, survival tail
   `Q_k^{(N)} = P_N R_{N+k} / (R_N P_{N+k})`, and discrete hazard `h_k^{(N)} = c / (3 R_{N+k})`,
   proving:
   - `∑' k, p_k^{(N)} = 1`, `Q_k^{(N)} = ∑' j, p_{k+j}^{(N)} → 0`, `h_k^{(N)} ∈ (0, 1/3)`, and
     `Q_{k+1}^{(N)} = (1 - h_k^{(N)}) Q_k^{(N)}`.
   - Strict geometric tail dominance `Q_k^{(N)} > (2/3)^k` (`∀ k ≥ 1`) and
     `∑_{m=1}^K Q_m^{(N)} > 2 (1 - (2/3)^K)` (`∀ K ≥ 1`).
   - Exact finite-truncation Shannon-entropy telescoping identity
     `H_K^{(N)} - Q_K^{(N)} log Q_K^{(N)} = ∑_{k=0}^{K-1} p_k^{(N)} (H_nat(h_k^{(N)}) / h_k^{(N)})`.
   - Exact derivative `d/dh [H_nat(h) / h] = log(1 - h) / h^2 < 0` on `(0, 1)`, strict
     monotonicity, lower bound `≥ log(27/4) * (1 - Q_K^{(N)}) + Δ₀(N)`, and
     `H_K^{(N)} > log(27/4)` for all sufficiently large `K`.
   - Honest `5x + 1` scaling record: `H_nat(1/5) / (1/5) = log(3125/256)`.
3. **Principal Declaration `#249`:**
   `odd_c_korec_excursion_density_global_min_and_hazard_entropy_core`.

Note: standalone unconditional analytic theorem; does **not** close the Collatz conjecture.
-/

namespace PostTaoBridge.OddCKorecExcursionDensityAndHazardEntropyCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCSubUnitEntropyBootstrapBase
open PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore
open PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore
open PostTaoBridge.OddCKorecPowerDensityAndGlobalMinBase

/-! ## 1. Normalised Harmonic Law, Discrete Hazard, & Entropy Helper -/

/-- Normalised harmonic occupation probability `p_k^{(N)} = c P_N / (3 R_N P_{N+k})`. -/
def oddCHarmonicProb (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N k : ℕ) : ℝ :=
  (c : ℝ) * oddCSyrPot c hstep N / (3 * oddCSyrRem c hstep N * oddCSyrPot c hstep (N + k))

/-- Discrete survival tail `Q_k^{(N)} = P_N R_{N+k} / (R_N P_{N+k})`. -/
def oddCHarmonicTail (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N k : ℕ) : ℝ :=
  oddCSyrPot c hstep N * oddCSyrRem c hstep (N + k) /
    (oddCSyrRem c hstep N * oddCSyrPot c hstep (N + k))

/-- Discrete hazard rate `h_k^{(N)} = c / (3 R_{N+k})`. -/
def oddCHarmonicHazard (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N k : ℕ) : ℝ :=
  (c : ℝ) / (3 * oddCSyrRem c hstep (N + k))

/-- Natural-log binary Shannon entropy `H_nat(h) = -(h log h + (1 - h) log(1 - h))`. -/
def shannonBinNat (h : ℝ) : ℝ :=
  -(h * Real.log h + (1 - h) * Real.log (1 - h))

/-- Finite-truncation Shannon entropy `H_K^{(N)} = ∑_{k < K} -p_k^{(N)} log p_k^{(N)}`. -/
def oddCHarmonicTruncEnt (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    -(oddCHarmonicProb c hstep N k * Real.log (oddCHarmonicProb c hstep N k))

/-- Exact derivative and strict antitonicity of `h ↦ H_nat(h) / h` on `(0, 1)`, plus exact
evaluations at `1/3` (`log(27/4)`) and `1/5` (`log(3125/256)` for honest `5x + 1` scaling note). -/
theorem shannonBinNat_div_self_deriv_and_evals :
    (∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun x : ℝ => shannonBinNat x / x) (Real.log (1 - h) / h ^ 2) h) ∧
    StrictAntiOn (fun x : ℝ => shannonBinNat x / x) (Set.Ioo (0 : ℝ) 1) ∧
    shannonBinNat (1 / 3 : ℝ) / (1 / 3 : ℝ) = Real.log (27 / 4 : ℝ) ∧
    shannonBinNat (1 / 5 : ℝ) / (1 / 5 : ℝ) = Real.log (3125 / 256 : ℝ) := by
  have hderiv : ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun x : ℝ => shannonBinNat x / x) (Real.log (1 - h) / h ^ 2) h := by
    intro h ⟨hh0, hh1⟩
    have h1h : 0 < 1 - h := sub_pos.mpr hh1
    have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log h + 1) h := by
      have hm := (hasDerivAt_id h).mul (Real.hasDerivAt_log hh0.ne')
      exact (show HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log h + h * h⁻¹) h from hm).congr_deriv
        (by rw [one_mul, mul_inv_cancel₀ hh0.ne'])
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) h := by
      have hm := (hasDerivAt_const h (1 : ℝ)).sub (hasDerivAt_id h)
      exact (show HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) h from hm).congr_deriv (by ring)
    have hlog_sub : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - h)⁻¹) h := by
      have hm := (Real.hasDerivAt_log h1h.ne').comp h hsub
      exact (show HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - h)⁻¹ * (-1)) h from hm).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - h) - 1) h := by
      have hm := hsub.mul hlog_sub
      exact (show HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - h) + (1 - h) * (-(1 - h)⁻¹)) h from hm).congr_deriv
        (by field_simp [h1h.ne']; ring)
    have hd_num : HasDerivAt shannonBinNat (Real.log (1 - h) - Real.log h) h := by
      have hm := (hd1.add hd2).neg
      exact (show HasDerivAt shannonBinNat (-(Real.log h + 1 + (-Real.log (1 - h) - 1))) h from hm).congr_deriv
        (by ring)
    have hd_q := hd_num.div (hasDerivAt_id h) hh0.ne'
    exact (show HasDerivAt (fun x : ℝ => shannonBinNat x / x)
      (((Real.log (1 - h) - Real.log h) * h - shannonBinNat h * 1) / h ^ 2) h from hd_q).congr_deriv
      (by unfold shannonBinNat; field_simp [hh0.ne']; ring)
  have hanti : StrictAntiOn (fun x : ℝ => shannonBinNat x / x) (Set.Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · intro h hh; exact (hderiv h hh).continuousAt.continuousWithinAt
    · intro h hh
      rw [interior_Ioo] at hh
      rw [(hderiv h hh).deriv]
      exact div_neg_of_neg_of_pos (Real.log_neg (sub_pos.mpr hh.2) (by linarith [hh.1]))
        (pow_pos hh.1 2)
  have heval3 : shannonBinNat (1 / 3 : ℝ) / (1 / 3 : ℝ) = Real.log (27 / 4 : ℝ) := by
    unfold shannonBinNat
    conv_rhs =>
      rw [show (27 / 4 : ℝ) = (3 : ℝ) ^ 3 / (2 : ℝ) ^ 2 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
        show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv,
        show (2 / 3 : ℝ) = (2 : ℝ) / (3 : ℝ) by norm_num, Real.log_div (by norm_num) (by norm_num)]
    push_cast; ring
  have heval5 : shannonBinNat (1 / 5 : ℝ) / (1 / 5 : ℝ) = Real.log (3125 / 256 : ℝ) := by
    unfold shannonBinNat
    conv_rhs =>
      rw [show (3125 / 256 : ℝ) = (5 : ℝ) ^ 5 / (2 : ℝ) ^ 8 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
        show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num, Real.log_inv,
        show (4 / 5 : ℝ) = (2 : ℝ) ^ 2 / (5 : ℝ) by norm_num,
        Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast; ring
  exact ⟨hderiv, hanti, heval3, heval5⟩

/-! ## 2. Exact Harmonic-Occupation Hazard Law & Finite-Truncation Shannon-Entropy Floor (`W2-B2`) -/

/-- **Exact Harmonic-Occupation Hazard Law & Finite-Truncation Shannon-Entropy Floor (`0` Axioms).**
Paired strictly with `W2-B1` (and `#247`/`#248`'s `> 415/1000` ascent density); scales to
`log(3125/256)` on `5x + 1` and is therefore not a standalone `5x + 1` falsifier. -/
theorem odd_c_harmonic_hazard_and_shannon_entropy_floor
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) :
    let p := oddCHarmonicProb c hstep N
    let Q := oddCHarmonicTail c hstep N
    let h := oddCHarmonicHazard c hstep N
    let H := oddCHarmonicTruncEnt c hstep N
    let Δ₀ := p 0 * (shannonBinNat (h 0) / h 0 - Real.log (27 / 4 : ℝ))
    (∀ k : ℕ, 0 < p k ∧ 0 < Q k ∧ 0 < h k ∧ h k < 1 / 3 ∧
      p k / Q k = h k ∧ Q k - Q (k + 1) = p k ∧ Q (k + 1) = (1 - h k) * Q k) ∧
    Q 0 = 1 ∧
    Summable p ∧ ∑' k : ℕ, p k = 1 ∧
    Tendsto Q atTop (𝓝 0) ∧
    (∀ k : ℕ, Summable (fun j : ℕ => p (k + j)) ∧ ∑' j : ℕ, p (k + j) = Q k) ∧
    (∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) ^ k < Q k) ∧
    (∀ K : ℕ, 1 ≤ K → 2 * (1 - (2 / 3 : ℝ) ^ K) < ∑ m ∈ Finset.Icc 1 K, Q m) ∧
    (∀ K : ℕ, H K - Q K * Real.log (Q K) =
      ∑ k ∈ Finset.range K, p k * (shannonBinNat (h k) / h k)) ∧
    0 < Δ₀ ∧
    (∀ K : ℕ, 1 ≤ K →
      Real.log (27 / 4 : ℝ) * (1 - Q K) + Δ₀ ≤ H K - Q K * Real.log (Q K)) ∧
    (∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Real.log (27 / 4 : ℝ) < H K) := by
  intro p Q h H Δ₀
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  obtain ⟨hR_gt, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨hdiff, hRP_zero, hharm, _⟩ :=
    odd_c_exact_harmonic_potential_and_remainder_series hc_pos hc_odd hc3 hodd hinj hstep
  have hR_pos : ∀ t : ℕ, 0 < oddCSyrRem c hstep t := fun t => lt_trans hc_p (hR_gt t)
  have hP_pos : ∀ t : ℕ, 0 < oddCSyrPot c hstep t := fun t => by
    unfold oddCSyrPot; linarith [show (0 : ℝ) < (u t : ℝ) by exact_mod_cast (hodd t).1, hR_pos t]
  have hstep_all : ∀ k : ℕ, 0 < p k ∧ 0 < Q k ∧ 0 < h k ∧ h k < 1 / 3 ∧
      p k / Q k = h k ∧ Q k - Q (k + 1) = p k ∧ Q (k + 1) = (1 - h k) * Q k := fun k => by
    have hPN := hP_pos N
    have hRN := hR_pos N
    have hPk := hP_pos (N + k)
    have hRk := hR_pos (N + k)
    have hp_pos : 0 < p k := by dsimp [p, oddCHarmonicProb]; positivity
    have hQ_pos : 0 < Q k := by dsimp [Q, oddCHarmonicTail]; positivity
    have hh_pos : 0 < h k := by dsimp [h, oddCHarmonicHazard]; positivity
    have hh_lt : h k < 1 / 3 := by
      dsimp [h, oddCHarmonicHazard]
      exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith [hR_gt (N + k)])
    have hpQ : p k / Q k = h k := by
      dsimp [p, Q, h, oddCHarmonicProb, oddCHarmonicTail, oddCHarmonicHazard]
      field_simp [hPN.ne', hRN.ne', hPk.ne', hRk.ne']
    have hQdiff : Q k - Q (k + 1) = p k := by
      have hd := hdiff (N + k)
      dsimp [Q, p, oddCHarmonicTail, oddCHarmonicProb]
      rw [show N + (k + 1) = N + k + 1 by omega]
      calc oddCSyrPot c hstep N * oddCSyrRem c hstep (N + k) /
              (oddCSyrRem c hstep N * oddCSyrPot c hstep (N + k)) -
            oddCSyrPot c hstep N * oddCSyrRem c hstep (N + k + 1) /
              (oddCSyrRem c hstep N * oddCSyrPot c hstep (N + k + 1))
          = (oddCSyrPot c hstep N / oddCSyrRem c hstep N) *
              (oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k) -
               oddCSyrRem c hstep (N + k + 1) / oddCSyrPot c hstep (N + k + 1)) := by ring
        _ = (oddCSyrPot c hstep N / oddCSyrRem c hstep N) *
              (((c : ℝ) / 3) * (1 / oddCSyrPot c hstep (N + k))) := by rw [hd]
        _ = (c : ℝ) * oddCSyrPot c hstep N /
              (3 * oddCSyrRem c hstep N * oddCSyrPot c hstep (N + k)) := by ring
    have hQrec : Q (k + 1) = (1 - h k) * Q k := by
      have hp_eq : p k = h k * Q k := (div_eq_iff hQ_pos.ne').mp hpQ
      linarith
    exact ⟨hp_pos, hQ_pos, hh_pos, hh_lt, hpQ, hQdiff, hQrec⟩
  have hQ0 : Q 0 = 1 := by
    dsimp [Q, oddCHarmonicTail]
    field_simp [(hR_pos N).ne', (hP_pos N).ne']
  obtain ⟨hs_harm, ht_harm⟩ := hharm N
  have hp_eq_sc : ∀ k : ℕ, p k = ((c : ℝ) * oddCSyrPot c hstep N / (3 * oddCSyrRem c hstep N)) *
      (1 / oddCSyrPot c hstep (N + k)) := fun k => by
    dsimp [p, oddCHarmonicProb]; ring
  have hs_p : Summable p := (hs_harm.mul_left _).congr fun k => (hp_eq_sc k).symm
  have ht_p : ∑' k : ℕ, p k = 1 := by
    rw [tsum_congr hp_eq_sc, tsum_mul_left, ht_harm]
    field_simp [hc_p.ne', (hP_pos N).ne', (hR_pos N).ne']
  have hQ_zero : Tendsto Q atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ => oddCSyrRem c hstep (N + k) / oddCSyrPot c hstep (N + k))
        atTop (𝓝 0) :=
      (hRP_zero.comp (tendsto_add_atTop_nat N)).congr fun k => by dsimp; rw [add_comm]
    have h1 := hshift.const_mul (oddCSyrPot c hstep N / oddCSyrRem c hstep N)
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    dsimp [Q, oddCHarmonicTail]; ring
  have htail_sum : ∀ k : ℕ, Summable (fun j : ℕ => p (k + j)) ∧ ∑' j : ℕ, p (k + j) = Q k := fun k => by
    have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, p (k + j) = Q k - Q (k + M) := fun M => by
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Finset.sum_range_succ, ih, show k + (M + 1) = k + M + 1 by omega]
          linarith [(hstep_all (k + M)).2.2.2.2.2.1]
    have htend : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, p (k + j)) atTop (𝓝 (Q k)) := by
      have hsh : Tendsto (fun M : ℕ => Q (k + M)) atTop (𝓝 0) :=
        (hQ_zero.comp (tendsto_add_atTop_nat k)).congr fun M => by dsimp; rw [add_comm]
      simpa [sub_zero] using (tendsto_const_nhds.sub hsh).congr fun M => (hpart M).symm
    have hhs : HasSum (fun j : ℕ => p (k + j)) (Q k) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun j => (hstep_all (k + j)).1.le) _).mpr htend
    exact ⟨hhs.summable, hhs.tsum_eq⟩
  have hQ_gt_geom : ∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) ^ k < Q k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
        have hrec := (hstep_all k).2.2.2.2.2.2
        have h1h : (2 / 3 : ℝ) < 1 - h k := by linarith [(hstep_all k).2.2.2.1]
        by_cases hk0 : k = 0
        · subst hk0; rw [pow_one, hrec, hQ0, mul_one]; exact h1h
        · have hih := ih (by omega)
          rw [pow_succ', hrec]
          exact mul_lt_mul'' h1h hih (by norm_num) (by positivity)
  have hQ_occ : ∀ K : ℕ, 1 ≤ K → 2 * (1 - (2 / 3 : ℝ) ^ K) < ∑ m ∈ Finset.Icc 1 K, Q m := fun K hK => by
    have hsum_geom : ∑ m ∈ Finset.Icc 1 K, (2 / 3 : ℝ) ^ m = 2 * (1 - (2 / 3 : ℝ) ^ K) := by
      induction K with
      | zero => omega
      | succ K ih =>
          by_cases hK0 : K = 0
          · subst hK0; simp; norm_num
          · have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih (by omega), pow_succ]; ring
    rw [← hsum_geom]
    exact Finset.sum_lt_sum (fun m hm => (hQ_gt_geom m (Finset.mem_Icc.mp hm).1).le)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, hQ_gt_geom 1 le_rfl⟩
  have htel_ent : ∀ K : ℕ, H K - Q K * Real.log (Q K) =
      ∑ k ∈ Finset.range K, p k * (shannonBinNat (h k) / h k) := fun K => by
    induction K with
    | zero => simp [H, oddCHarmonicTruncEnt, hQ0]
    | succ K ih =>
        have ⟨hpK, hQK, hhK, hhK1, hpQ, _, hQrec⟩ := hstep_all K
        have hp_eq : p K = h K * Q K := (div_eq_iff hQK.ne').mp hpQ
        have h1h_pos : 0 < 1 - h K := by linarith
        have hH_succ : H (K + 1) = H K - p K * Real.log (p K) := by
          dsimp [H, oddCHarmonicTruncEnt]; rw [Finset.sum_range_succ]; ring
        have hstep_ent :
            -(p K * Real.log (p K)) - Q (K + 1) * Real.log (Q (K + 1)) + Q K * Real.log (Q K) =
              p K * (shannonBinNat (h K) / h K) := by
          rw [hQrec, hp_eq,
              Real.log_mul hhK.ne' hQK.ne',
              Real.log_mul h1h_pos.ne' hQK.ne']
          unfold shannonBinNat
          field_simp [hhK.ne']; ring
        rw [Finset.sum_range_succ, ← ih, hH_succ]
        linarith
  obtain ⟨_, hanti, heval3, _⟩ := shannonBinNat_div_self_deriv_and_evals
  have hgt_log274 : ∀ k : ℕ, Real.log (27 / 4 : ℝ) < shannonBinNat (h k) / h k := fun k => by
    have ⟨_, _, hh0, hh1, _, _, _⟩ := hstep_all k
    rw [← heval3]
    exact hanti ⟨hh0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hh1
  have hΔ₀_pos : 0 < Δ₀ := mul_pos (hstep_all 0).1 (sub_pos.mpr (hgt_log274 0))
  have hpart_p : ∀ K : ℕ, ∑ k ∈ Finset.range K, p k = 1 - Q K := fun K => by
    induction K with
    | zero => simp [hQ0]
    | succ K ih => rw [Finset.sum_range_succ, ih]; linarith [(hstep_all K).2.2.2.2.2.1]
  have hfloor_ent : ∀ K : ℕ, 1 ≤ K →
      Real.log (27 / 4 : ℝ) * (1 - Q K) + Δ₀ ≤ H K - Q K * Real.log (Q K) := fun K hK => by
    rw [htel_ent K, ← hpart_p K, Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.range K,
        (p k * (shannonBinNat (h k) / h k) - Real.log (27 / 4 : ℝ) * p k) ≥ Δ₀ := by
      have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      calc Δ₀ = p 0 * (shannonBinNat (h 0) / h 0) - Real.log (27 / 4 : ℝ) * p 0 := by
              dsimp [Δ₀]; ring
        _ ≤ ∑ k ∈ Finset.range K,
              (p k * (shannonBinNat (h k) / h k) - Real.log (27 / 4 : ℝ) * p k) :=
            Finset.single_le_sum
              (f := fun k => p k * (shannonBinNat (h k) / h k) - Real.log (27 / 4 : ℝ) * p k)
              (fun k _ => by
                have := mul_lt_mul_of_pos_left (hgt_log274 k) (hstep_all k).1
                linarith) h0
    rw [Finset.sum_sub_distrib] at hsplit
    linarith
  have hlarge : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Real.log (27 / 4 : ℝ) < H K := by
    have ht_qlog : Tendsto (fun K : ℕ => Q K * Real.log (Q K) - Real.log (27 / 4 : ℝ) * Q K)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => Q K * Real.log (Q K)) atTop (𝓝 0) :=
        Real.continuous_mul_log.tendsto 0 |>.comp hQ_zero |>.congr (fun _ => rfl) |>.trans
          (by simp)
      have h2 : Tendsto (fun K : ℕ => Real.log (27 / 4 : ℝ) * Q K) atTop (𝓝 0) := by
        simpa using hQ_zero.const_mul (Real.log (27 / 4 : ℝ))
      simpa using h1.sub h2
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (ht_qlog.eventually (lt_mem_nhds (neg_lt_zero.mpr hΔ₀_pos)))
    refine ⟨max 1 K₁, fun K hK => ?_⟩
    have hf := hfloor_ent K (le_trans (le_max_left _ _) hK)
    have hsm := hK₁ K (le_trans (le_max_right _ _) hK)
    linarith
  exact ⟨hstep_all, hQ0, hs_p, ht_p, hQ_zero, htail_sum, hQ_gt_geom, hQ_occ,
    htel_ent, hΔ₀_pos, hfloor_ent, hlarge⟩

/-! ## 3. Principal Declaration `#249` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#249` (`odd_c_korec_excursion_density_global_min_and_hazard_entropy_core`):**
Unconditional (`0` axioms; `collatz_conjecture_closed = false`) Block 6 Wall-2 bundle across
every odd `c ≥ 1` with `3 ∤ c`:
1. **`W2-B1`:** Sharp all-`γ ∈ (log 3 / log 4, 1]` Korec-Chernoff explicit finite-`N`
   power-saving natural density `natDensity (oddCKorecExcursionSet c γ) N ≤ C * N^(-(1 - β))`
   (direct geometric shell sum, zero `2x` exponent loss) and `OddCMinBound c (Nat.floor (n^γ))`
   inclusion bridge.
2. **`W2-B1`:** Global `M_α(c)` `σ = 19/20` summability & `O(X^{19/20})` counting (direct
   `c k / (3 α 2^k) → 0`), explicit `3x + 5` cycle minima `1, 19, 23 ∈ M_1(5)`, and `5x + 1`
   threshold contrast `log 3 / log 4 < 1 < log 5 / log 4`, `log 2 / log 5 < 1/2 < log 2 / log 3`.
3. **`W2-B2` (paired strictly with `W2-B1`; NOT a standalone `5x + 1` falsifier, scales to
   `log(3125/256)` on `5x + 1`):** Normalised harmonic occupation law `p_k^{(N)}`, discrete hazard
   `h_k^{(N)} ∈ (0, 1/3)`, geometric tail dominance `Q_k^{(N)} > (2/3)^k`, exact finite-truncation
   Shannon-entropy telescoping identity, `d/dh [H_nat(h)/h] = log(1 - h)/h^2 < 0`, and
   `H_K^{(N)} > log(27/4)` for all sufficiently large `K`. -/
theorem odd_c_korec_excursion_density_global_min_and_hazard_entropy_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ {γ β : ℝ}, Real.log 3 / Real.log 4 < γ → γ ≤ 1 →
      binaryEntropyC (γ * (Real.log 2 / Real.log 3)) < β → β < 1 →
      ∃ C : ℝ, 0 < C ∧
        (∀ N : ℕ, 1 ≤ N →
          natDensity (oddCKorecExcursionSet c γ) N ≤ C * (N : ℝ) ^ (-(1 - β))) ∧
        HasDyadicShellDecay (oddCKorecExcursionSet c γ) ∧
        HasNaturalDensityZero (oddCKorecExcursionSet c γ) ∧
        (∀ N : ℕ, 1 ≤ N →
          natDensity {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ γ)) n} N ≤
            C * (N : ℝ) ^ (-(1 - β)))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ {α : ℝ}, 0 < α →
      ∃ C : ℝ, 0 < C ∧
        (∀ X : ℕ, 1 ≤ X →
          (natCount (oddCGlobalMinSet c α) X : ℝ) ≤ C * (X : ℝ) ^ (19 / 20 : ℝ)) ∧
        Summable (fun n : ℕ =>
          if n ∈ oddCGlobalMinSet c α then (1 : ℝ) / (n : ℝ) ^ (19 / 20 : ℝ) else 0)) ∧
    (1 ∈ oddCGlobalMinSet 5 1 ∧ 19 ∈ oddCGlobalMinSet 5 1 ∧ 23 ∈ oddCGlobalMinSet 5 1) ∧
    (Real.log 3 / Real.log 4 < 1 ∧ 1 < Real.log 5 / Real.log 4 ∧
      Real.log 2 / Real.log 5 < 1 / 2 ∧ 1 / 2 < Real.log 2 / Real.log 3) ∧
    (shannonBinNat (1 / 3 : ℝ) / (1 / 3 : ℝ) = Real.log (27 / 4 : ℝ) ∧
      shannonBinNat (1 / 5 : ℝ) / (1 / 5 : ℝ) = Real.log (3125 / 256 : ℝ)) ∧
    (∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
      ∀ {u : ℕ → ℕ}, (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c), ∀ N : ℕ,
        let p := oddCHarmonicProb c hstep N
        let Q := oddCHarmonicTail c hstep N
        let h := oddCHarmonicHazard c hstep N
        let H := oddCHarmonicTruncEnt c hstep N
        let Δ₀ := p 0 * (shannonBinNat (h 0) / h 0 - Real.log (27 / 4 : ℝ))
        (∀ k : ℕ, 0 < p k ∧ 0 < Q k ∧ 0 < h k ∧ h k < 1 / 3 ∧
          p k / Q k = h k ∧ Q k - Q (k + 1) = p k ∧ Q (k + 1) = (1 - h k) * Q k) ∧
        ∑' k : ℕ, p k = 1 ∧ Tendsto Q atTop (𝓝 0) ∧
        (∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) ^ k < Q k) ∧
        (∀ K : ℕ, 1 ≤ K → 2 * (1 - (2 / 3 : ℝ) ^ K) < ∑ m ∈ Finset.Icc 1 K, Q m) ∧
        (∀ K : ℕ, H K - Q K * Real.log (Q K) =
          ∑ k ∈ Finset.range K, p k * (shannonBinNat (h k) / h k)) ∧
        0 < Δ₀ ∧
        (∀ K : ℕ, 1 ≤ K →
          Real.log (27 / 4 : ℝ) * (1 - Q K) + Δ₀ ≤ H K - Q K * Real.log (Q K)) ∧
        (∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Real.log (27 / 4 : ℝ) < H K)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun {c} hc {γ β} hγl hγh hβ hβ1 => odd_c_korec_excursion_finite_N_natDensity hc hγl hγh hβ hβ1,
   fun {c} hc {α} hα => odd_c_global_min_nineteen_twentieths_summable hc hα,
   cycle3x5_minima_mem_global_min,
   three_x_plus_c_vs_five_x_plus_one_threshold_contrast,
   ⟨shannonBinNat_div_self_deriv_and_evals.2.2.1, shannonBinNat_div_self_deriv_and_evals.2.2.2⟩,
   fun hc_pos hc_odd hc3 _ hodd hinj hstep N => by
     obtain ⟨hstep_all, _, _, ht_p, hQ0, _, hQg, hQocc, htel, hΔ, hfl, hlg⟩ :=
       odd_c_harmonic_hazard_and_shannon_entropy_floor hc_pos hc_odd hc3 hodd hinj hstep N
     exact ⟨hstep_all, ht_p, hQ0, hQg, hQocc, htel, hΔ, hfl, hlg⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCKorecExcursionDensityAndHazardEntropyCore

/- APAF Bioinformatics | OddCKorecExcursionDensityAndHazardEntropyCore.lean | Approved | 2026-12-26 -/
