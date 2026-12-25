/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore

/-!
# Odd-`c` Exact Relative-Excess Tail Identity, Drop-Band Cap, & Infinite Strict-Ballot Rays (`#246`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Wall-2 upgrades across **every odd `c ≥ 1`
with `3 ∤ c`** on top of `#241` and `#245`:

1. **`odd_c_exact_relative_excess_tail_series`:**
   For `P_t := u_t + R_t = α_c(u) · 3^t / 2^{S_t}` and `f_t := (R_t - c) / P_t`, proves the
   exact zero-slack telescoping identity
   `f_t - f_{t+1} = (c / 3) · (2^{a_t} - 2) / P_t`, `f_t → 0`, and
   `f_N = (c / 3) · ∑' k, (2^{a_{N+k}} - 2) / P_{N+k}`.
2. **`odd_c_tail_drop_band_sub_unit_cap`:**
   Every finite set `F` of future drop indices (`2 ≤ a_{N+k}`, `P_{N+k} ≤ M · P_N`) obeys
   `F.card ≤ (3 M / (2 c)) · (R_N - c)`; when `R_N - c < 2 c / (3 M)`, `F = ∅` (forcing an
   immediate `a = 1` run until `P_{N+k} > M · P_N`).
3. **`odd_c_potential_suffix_min_infinite_strict_ballot_ray`:**
   Every non-periodic odd-`c` orbit admits a strictly increasing sequence of strict suffix minima
   `τ : ℕ → ℕ` of `P_t`, each launching an **infinite strict-ballot ray**
   `∀ k ≥ 1, 2^{S_{τ i + k} - S_{τ i}} < 3^k` with exact potential identity
   `2^{S_{τ i + k} - S_{τ i}} · P_{τ i + k} = 3^k · P_{τ i}`.
4. **Principal Declaration `#246`:**
   `odd_c_exact_tail_identity_infinite_ballot_ray_and_drop_band_core`.
-/

namespace PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCAscRunSuffixMinBase
open PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore
open PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore
open PostTaoBridge.OddCSubUnitEntropyBootstrapBase

/-! ## 1. Archimedean Potential & Exact Zero-Slack Relative-Excess Tail Series -/

/-- Exact Archimedean potential `P_t = u_t + R_t = α_c(u) · 3^t / 2^{S_t}`. -/
def oddCSyrPot (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) : ℝ :=
  (u t : ℝ) + oddCSyrRem c hstep t

/-- Exact relative excess `f_t = (R_t - c) / (u_t + R_t)`. -/
def oddCSyrRelExcess (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) : ℝ :=
  (oddCSyrRem c hstep t - (c : ℝ)) / oddCSyrPot c hstep t

lemma oddCSyrPot_eq_alpha_ratio (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) :
    oddCSyrPot c hstep t = oddCSyrAlpha c hstep * ((3 : ℝ) ^ t / (2 : ℝ) ^ oddCSyrSum hstep t) := by
  unfold oddCSyrPot oddCSyrRem; ring

lemma oddCSyrPot_step (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) :
    (2 : ℝ) ^ oddCSyrExp hstep t * oddCSyrPot c hstep (t + 1) = 3 * oddCSyrPot c hstep t := by
  rw [oddCSyrPot_eq_alpha_ratio, oddCSyrPot_eq_alpha_ratio]
  unfold oddCSyrSum
  rw [Finset.sum_range_succ, pow_add, pow_succ']
  have h2S : (2 : ℝ) ^ (∑ x ∈ Finset.range t, oddCSyrExp hstep x) ≠ 0 := by positivity
  have h2a : (2 : ℝ) ^ oddCSyrExp hstep t ≠ 0 := by positivity
  field_simp [h2S, h2a]; rw [pow_add]; ring

lemma oddCSyrPot_add_eq (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t k : ℕ) :
    (2 : ℝ) ^ (oddCSyrSum hstep (t + k) - oddCSyrSum hstep t) * oddCSyrPot c hstep (t + k) =
      (3 : ℝ) ^ k * oddCSyrPot c hstep t := by
  have hmono : oddCSyrSum hstep t ≤ oddCSyrSum hstep (t + k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Nat.zero_le _
  induction k with
  | zero => simp
  | succ k ih =>
      have hmk : oddCSyrSum hstep t ≤ oddCSyrSum hstep (t + k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Nat.zero_le _
      have hs : oddCSyrSum hstep (t + (k + 1)) - oddCSyrSum hstep t =
          (oddCSyrSum hstep (t + k) - oddCSyrSum hstep t) + oddCSyrExp hstep (t + k) := by
        unfold oddCSyrSum at hmk ⊢
        rw [show t + (k + 1) = t + k + 1 by omega, Finset.sum_range_succ]
        omega
      rw [hs, pow_add, mul_assoc, show t + (k + 1) = t + k + 1 by omega, oddCSyrPot_step,
          show (2 : ℝ) ^ (oddCSyrSum hstep (t + k) - oddCSyrSum hstep t) * (3 * oddCSyrPot c hstep (t + k)) =
            3 * ((2 : ℝ) ^ (oddCSyrSum hstep (t + k) - oddCSyrSum hstep t) * oddCSyrPot c hstep (t + k)) by ring,
          ih hmk, pow_succ']; ring

/-- **Exact Zero-Slack Relative-Excess Tail Series (`0` Axioms, All Odd `c ≥ 1, 3 ∤ c`).** -/
theorem odd_c_exact_relative_excess_tail_series
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ t : ℕ, 0 < oddCSyrPot c hstep t ∧
      0 < oddCSyrRelExcess c hstep t ∧ oddCSyrRelExcess c hstep t < 1) ∧
    (∀ t : ℕ, oddCSyrRelExcess c hstep t - oddCSyrRelExcess c hstep (t + 1) =
      ((c : ℝ) / 3) * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / oddCSyrPot c hstep t)) ∧
    Tendsto (oddCSyrRelExcess c hstep) atTop (𝓝 0) ∧
    (∀ N : ℕ,
      let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / oddCSyrPot c hstep (N + k)
      Summable w ∧
      oddCSyrRelExcess c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, w k) := by
  obtain ⟨hR_gt, _, hE_rec, _, _, _, _, hrel_zero, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hP_pos : ∀ t : ℕ, 0 < oddCSyrPot c hstep t := fun t => by
    unfold oddCSyrPot
    have hu_p : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hodd t).1
    linarith [hR_gt t]
  have hf_bounds : ∀ t : ℕ, 0 < oddCSyrRelExcess c hstep t ∧ oddCSyrRelExcess c hstep t < 1 := fun t => by
    unfold oddCSyrRelExcess
    have hu_p : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hodd t).1
    have hE_p : 0 < oddCSyrRem c hstep t - (c : ℝ) := by linarith [hR_gt t]
    refine ⟨div_pos hE_p (hP_pos t), (div_lt_one (hP_pos t)).mpr ?_⟩
    unfold oddCSyrPot; linarith
  have hf_diff : ∀ t : ℕ, oddCSyrRelExcess c hstep t - oddCSyrRelExcess c hstep (t + 1) =
      ((c : ℝ) / 3) * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / oddCSyrPot c hstep t) := fun t => by
    unfold oddCSyrRelExcess
    have hPt := (hP_pos t).ne'
    have hPt1 := (hP_pos (t + 1)).ne'
    have h2a : (2 : ℝ) ^ oddCSyrExp hstep t ≠ 0 := by positivity
    have hPst := oddCSyrPot_step c hstep t
    have hEst := hE_rec t
    have heq_next : (oddCSyrRem c hstep (t + 1) - (c : ℝ)) / oddCSyrPot c hstep (t + 1) =
        ((2 : ℝ) ^ oddCSyrExp hstep t * (oddCSyrRem c hstep (t + 1) - (c : ℝ))) /
        ((2 : ℝ) ^ oddCSyrExp hstep t * oddCSyrPot c hstep (t + 1)) := by
      field_simp [hPt1, h2a]
    rw [heq_next, hEst, hPst]
    field_simp [hPt]; ring
  have hf_tend : Tendsto (oddCSyrRelExcess c hstep) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => (hf_bounds t).1.le) (fun t => ?_) hrel_zero
    unfold oddCSyrRelExcess oddCSyrPot
    have hE_p : 0 ≤ oddCSyrRem c hstep t - (c : ℝ) := by linarith [hR_gt t]
    have hden_le : (u t : ℝ) + (c : ℝ) ≤ (u t : ℝ) + oddCSyrRem c hstep t := by linarith [hR_gt t]
    exact div_le_div_of_nonneg_left hE_p (by positivity) hden_le
  have htail : ∀ N : ℕ,
      let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / oddCSyrPot c hstep (N + k)
      Summable w ∧ oddCSyrRelExcess c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, w k := fun N => by
    intro w
    have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k => by
      dsimp [w]
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (oddCSyrExp_spec hstep (N + k)).1)
      exact div_nonneg (sub_nonneg.mpr h1) (hP_pos (N + k)).le
    have hpart : ∀ K : ℕ,
        ((c : ℝ) / 3) * ∑ k ∈ Finset.range K, w k =
          oddCSyrRelExcess c hstep N - oddCSyrRelExcess c hstep (N + K) := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hd := hf_diff (N + K)
          have hidx : N + (K + 1) = N + K + 1 := by omega
          rw [hidx]; dsimp [w]; linarith
    have hlim_part : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, w k) atTop
        (𝓝 ((3 / (c : ℝ)) * oddCSyrRelExcess c hstep N)) := by
      have heq_fn : (fun K : ℕ => ∑ k ∈ Finset.range K, w k) =
          fun K => (3 / (c : ℝ)) * (oddCSyrRelExcess c hstep N - oddCSyrRelExcess c hstep (N + K)) := by
        funext K; have := hpart K; field_simp [hc_p.ne'] at this ⊢; linarith
      rw [heq_fn]
      have hshift : Tendsto (fun K : ℕ => oddCSyrRelExcess c hstep (N + K)) atTop (𝓝 0) :=
        hf_tend.comp (by simpa only [add_comm] using tendsto_add_atTop_nat N)
      simpa [sub_zero] using (tendsto_const_nhds.sub hshift).const_mul (3 / (c : ℝ))
    have hhs : HasSum w ((3 / (c : ℝ)) * oddCSyrRelExcess c hstep N) :=
      (hasSum_iff_tendsto_nat_of_nonneg hw_nn _).mpr hlim_part
    refine ⟨hhs.summable, ?_⟩
    rw [hhs.tsum_eq]; field_simp [hc_p.ne']
  exact ⟨fun t => ⟨hP_pos t, (hf_bounds t).1, (hf_bounds t).2⟩, hf_diff, hf_tend, htail⟩

/-! ## 2. Exact Drop-Band Sub-Unit Count Cap & Immediate Ascent Exclusion -/

/-- **Universal Odd-`c` Drop-Band Sub-Unit Cap (`0` Axioms):**
Every finite set `F` of future drop indices `k` with `2 ≤ a_{N+k}` and `P_{N+k} ≤ M · P_N`
satisfies `F.card ≤ (3 M / (2 c)) · (R_N - c)`. Whenever `R_N - c < 2 c / (3 M)`, `F = ∅`
and every future step inside the band `{P_{N+k} ≤ M · P_N}` is strictly ascending (`a = 1`). -/
theorem odd_c_tail_drop_band_sub_unit_cap
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    {N : ℕ} {M : ℝ} (hM : 1 ≤ M) (F : Finset ℕ)
    (hdrop : ∀ k ∈ F, 2 ≤ oddCSyrExp hstep (N + k) ∧
      oddCSyrPot c hstep (N + k) ≤ M * oddCSyrPot c hstep N) :
    (F.card : ℝ) ≤ (3 * M / (2 * (c : ℝ))) * (oddCSyrRem c hstep N - (c : ℝ)) ∧
    (oddCSyrRem c hstep N - (c : ℝ) < 2 * (c : ℝ) / (3 * M) → F = ∅) := by
  obtain ⟨hPb, _, _, htail⟩ :=
    odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hws, hf_eq⟩ := htail N
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hPN_p : 0 < oddCSyrPot c hstep N := (hPb N).1
  have hM_p : 0 < M := by linarith
  let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / oddCSyrPot c hstep (N + k)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k => by
    dsimp [w]
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (oddCSyrExp_spec hstep (N + k)).1)
    exact div_nonneg (sub_nonneg.mpr h1) (hPb (N + k)).1.le
  have hlb : (F.card : ℝ) * (2 / (M * oddCSyrPot c hstep N)) ≤ ∑' k : ℕ, w k := by
    calc (F.card : ℝ) * (2 / (M * oddCSyrPot c hstep N))
        = ∑ _k ∈ F, (2 / (M * oddCSyrPot c hstep N)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ F, w k := Finset.sum_le_sum fun k hk => by
            obtain ⟨h2a, hple⟩ := hdrop k hk
            dsimp [w]
            have hnum : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2 := by
              have : (4 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) :=
                      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2a
              linarith
            exact div_le_div₀ (by positivity) hnum (hPb (N + k)).1 hple
      _ ≤ ∑' k : ℕ, w k := hws.sum_le_tsum F (fun k _ => hw_nn k)
  have hcap : (F.card : ℝ) ≤ (3 * M / (2 * (c : ℝ))) * (oddCSyrRem c hstep N - (c : ℝ)) := by
    have h1 : ((c : ℝ) / 3) * ((F.card : ℝ) * (2 / (M * oddCSyrPot c hstep N))) ≤
        (oddCSyrRem c hstep N - (c : ℝ)) / oddCSyrPot c hstep N := by
      rw [show (oddCSyrRem c hstep N - (c : ℝ)) / oddCSyrPot c hstep N = oddCSyrRelExcess c hstep N from rfl,
          hf_eq]
      exact mul_le_mul_of_nonneg_left hlb (by positivity)
    have h2 : (2 * (c : ℝ) / (3 * M)) * (F.card : ℝ) ≤ oddCSyrRem c hstep N - (c : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hPN_p.le
      rw [div_mul_cancel₀ _ hPN_p.ne'] at hm
      have hsimp : ((c : ℝ) / 3) * ((F.card : ℝ) * (2 / (M * oddCSyrPot c hstep N))) *
          oddCSyrPot c hstep N = (2 * (c : ℝ) / (3 * M)) * (F.card : ℝ) := by
        field_simp [hPN_p.ne', hM_p.ne']
      linarith [hm, hsimp]
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * M / (2 * (c : ℝ)))
    have hcancel : (3 * M / (2 * (c : ℝ))) * ((2 * (c : ℝ) / (3 * M)) * (F.card : ℝ)) = (F.card : ℝ) := by
      field_simp [hM_p.ne', hc_p.ne']
    linarith [hmul, hcancel]
  refine ⟨hcap, fun hlt => ?_⟩
  have hlt1 : (F.card : ℝ) < 1 := by
    calc (F.card : ℝ)
        ≤ (3 * M / (2 * (c : ℝ))) * (oddCSyrRem c hstep N - (c : ℝ)) := hcap
      _ < (3 * M / (2 * (c : ℝ))) * (2 * (c : ℝ) / (3 * M)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 1 := by field_simp [hM_p.ne', hc_p.ne']
  have h0 : F.card = 0 := by
    have : F.card < 1 := by exact_mod_cast hlt1
    omega
  exact Finset.card_eq_zero.mp h0

/-! ## 3. Infinitely Many Strict Suffix Minima & Infinite Strict-Ballot Rays -/

/-- **Infinite Strict-Ballot Rays at Potential Suffix Minima (`0` Axioms, All Odd `c ≥ 1, 3 ∤ c`):**
Every non-periodic odd-`c` Syracuse orbit contains a strictly increasing sequence `τ : ℕ → ℕ`
of strict suffix minima of `P_t = u_t + R_t`, each initiating an infinite strict-ballot ray
`∀ k ≥ 1, 2^{S_{τ i + k} - S_{τ i}} < 3^k` with exact potential coupling
`2^{S_{τ i + k} - S_{τ i}} · P_{τ i + k} = 3^k · P_{τ i}`. -/
theorem odd_c_potential_suffix_min_infinite_strict_ballot_ray
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ K : ℝ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → K < oddCSyrPot c hstep t) ∧
    (∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i : ℕ, oddCSyrPot c hstep (τ i) < oddCSyrPot c hstep (τ (i + 1))) ∧
      (∀ i k : ℕ, 1 ≤ k →
        oddCSyrPot c hstep (τ i) < oddCSyrPot c hstep (τ i + k) ∧
        (2 : ℝ) ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) *
          oddCSyrPot c hstep (τ i + k) = (3 : ℝ) ^ k * oddCSyrPot c hstep (τ i) ∧
        2 ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) < 3 ^ k)) := by
  obtain ⟨hR_gt, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  have hunbd : ∀ K : ℝ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → K < oddCSyrPot c hstep t := fun K => by
    let B : ℕ := Nat.ceil (max K 0) + 1
    have hpre_fin : {t : ℕ | u t < B}.Finite := by
      refine Set.Finite.of_finite_image (f := u) ?_ (hinj.injOn)
      refine (Finset.range B).finite_toSet.subset ?_
      rintro _ ⟨t, ht, rfl⟩; exact Finset.mem_range.mpr ht
    obtain ⟨N, hN⟩ := hpre_fin.bddAbove
    refine ⟨N + 1, fun t ht => ?_⟩
    have hge : B ≤ u t := by
      by_contra hlt; push Not at hlt
      exact absurd (hN hlt) (by omega)
    have hKB : K < (B : ℝ) := by
      have h1 : max K 0 ≤ (Nat.ceil (max K 0) : ℝ) := Nat.le_ceil _
      have h2 : K ≤ max K 0 := le_max_left _ _
      dsimp [B]; push_cast; linarith
    have huR : (B : ℝ) ≤ (u t : ℝ) := by exact_mod_cast hge
    unfold oddCSyrPot; linarith [hR_gt t, hKB, huR]
  -- Every `N` admits a strict suffix minimum `t ≥ N` of `oddCSyrPot`
  have hex_min : ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ ∀ k : ℕ, 1 ≤ k →
      oddCSyrPot c hstep t < oddCSyrPot c hstep (t + k) := fun N => by
    obtain ⟨M, hM⟩ := hunbd (oddCSyrPot c hstep N + 1)
    let L : ℕ := max (M + 1) (N + 1)
    let S : Finset ℕ := Finset.Ico N L
    have hS_ne : S.Nonempty := ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨t, htS, ht_le⟩ := Finset.exists_min_image S (oddCSyrPot c hstep) hS_ne
    -- Pick the LARGEST index attaining the minimum on `[N, L)` to guarantee strictness!
    let mins := S.filter fun s => oddCSyrPot c hstep s ≤ oddCSyrPot c hstep t
    have hmins_ne : mins.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨htS, le_rfl⟩⟩
    let tstar := mins.max' hmins_ne
    have hts_mem := Finset.mem_filter.mp (Finset.max'_mem mins hmins_ne)
    have hts_Ico := Finset.mem_Ico.mp hts_mem.1
    refine ⟨tstar, hts_Ico.1, fun k hk => ?_⟩
    by_cases hin : tstar + k < L
    · have hmem' : tstar + k ∈ S := Finset.mem_Ico.mpr ⟨by omega, hin⟩
      by_contra hnot; push Not at hnot
      have hle_t : oddCSyrPot c hstep (tstar + k) ≤ oddCSyrPot c hstep t := hnot.trans hts_mem.2
      have hmax_ge : tstar + k ≤ tstar :=
        Finset.le_max' mins (tstar + k) (Finset.mem_filter.mpr ⟨hmem', hle_t⟩)
      omega
    · have hgt_M : M ≤ tstar + k := by omega
      have hN_mem : N ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hts_le_N : oddCSyrPot c hstep tstar ≤ oddCSyrPot c hstep N :=
        hts_mem.2.trans (ht_le N hN_mem)
      linarith [hM (tstar + k) hgt_M, hts_le_N]
  let τ : ℕ → ℕ := Nat.rec (hex_min 0).choose (fun _ prev => (hex_min (prev + 1)).choose)
  have hτ_spec : ∀ i : ℕ, ∀ k : ℕ, 1 ≤ k →
      oddCSyrPot c hstep (τ i) < oddCSyrPot c hstep (τ i + k) := fun i => by
    cases i with
    | zero => exact (hex_min 0).choose_spec.2
    | succ i => exact (hex_min (τ i + 1)).choose_spec.2
  have hτ_succ : ∀ i : ℕ, τ i < τ (i + 1) := fun i => by
    have := (hex_min (τ i + 1)).choose_spec.1; dsimp [τ] at this ⊢; omega
  have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ hτ_succ
  refine ⟨hunbd, τ, hτ_strict, fun i => ?_, fun i k hk => ?_⟩
  · have hlt := hτ_succ i
    simpa [Nat.add_sub_cancel' hlt.le] using hτ_spec i (τ (i + 1) - τ i) (by omega)
  · have hlt := hτ_spec i k hk
    have heq := oddCSyrPot_add_eq c hstep (τ i) k
    have hP_pos : 0 < oddCSyrPot c hstep (τ i) := by
      unfold oddCSyrPot
      have : (0 : ℝ) < (u (τ i) : ℝ) := by exact_mod_cast (hodd (τ i)).1
      linarith [hR_gt (τ i)]
    have hpow_lt : (2 : ℝ) ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) < (3 : ℝ) ^ k := by
      by_contra hge; push Not at hge
      have h1 : (3 : ℝ) ^ k * oddCSyrPot c hstep (τ i) <
          (2 : ℝ) ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) *
          oddCSyrPot c hstep (τ i + k) :=
        mul_lt_mul_of_pos_left hlt (by positivity) |>.trans_le'
          (mul_le_mul_of_nonneg_right hge hP_pos.le)
      linarith [heq, h1]
    exact ⟨hlt, heq, by exact_mod_cast hpow_lt⟩

/-! ## 4. Suffix-Min `o(u_N^{19/20})` Drop-Band Cap & All-`L` Shortcut Strict-Ballot Ray -/

/-- **Suffix-Minimum `o(u_N^{19/20})` Drop-Band Cap (`0` Axioms, All Odd `c ≥ 1, 3 ∤ c`):**
Combines `#243`'s exact lower tail bound with `#245`'s `E_N = o(u_N^{19/20})` along suffix minima
of `u`: for every `ε > 0`, eventually at every `u`-suffix minimum `N`, every altitude multiplier
`M ≥ 1`, and every finite set `F` of future drop indices (`2 ≤ a_{N+k}`, `u_{N+k} ≤ M * u_N`),
`(F.card : ℝ) ≤ ε * M * (u N : ℝ) ^ (19 / 20 : ℝ)`. -/
theorem odd_c_suffix_min_drop_band_sub_unit_cap
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ m : ℕ, N ≤ m → u N ≤ u m) →
      ∀ {M : ℝ}, 1 ≤ M → ∀ F : Finset ℕ,
        (∀ k ∈ F, 2 ≤ oddCSyrExp hstep (N + k) ∧ (u (N + k) : ℝ) ≤ M * (u N : ℝ)) →
        (F.card : ℝ) ≤ ε * M * (u N : ℝ) ^ (19 / 20 : ℝ) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have h19 := binaryEntropyC_log3_two_lt_nineteen_twentieths
  obtain ⟨_, _, hmah⟩ :=
    unconditional_odd_c_suffix_min_power_tail_and_mahler_excess hc_pos hc_odd hc3 h19 (by norm_num)
  obtain ⟨_, _, ho⟩ := hmah hodd hinj hstep
  obtain ⟨_, _, hosc⟩ := odd_c_drop_step_remainder_oscillation hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨_, _, htail_all⟩ := hosc
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ho ((2 * (c : ℝ) / 3) * ε) (by positivity)
  refine ⟨N₀, fun N hN hmin {M} hM F hF => ?_⟩
  have huN_p : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have hM_p : 0 < M := by linarith
  have hpow_id : (u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) = (u N : ℝ) ^ (19 / 20 : ℝ) := by
    calc (u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ)))
        = (u N : ℝ) ^ (1 : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) := by rw [Real.rpow_one]
      _ = (u N : ℝ) ^ ((1 : ℝ) + -(1 - (19 / 20 : ℝ))) := (Real.rpow_add huN_p _ _).symm
      _ = (u N : ℝ) ^ (19 / 20 : ℝ) := by norm_num
  have hE_le : oddCSyrRem c hstep N - (c : ℝ) ≤
      (2 * (c : ℝ) / 3) * ε * (u N : ℝ) ^ (19 / 20 : ℝ) := by
    have hm := (div_le_iff₀ huN_p).mp (hN₀ N hN hmin)
    have hrew : (2 * (c : ℝ) / 3) * ε * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ))) * (u N : ℝ) =
        (2 * (c : ℝ) / 3) * ε * ((u N : ℝ) * (u N : ℝ) ^ (-(1 - (19 / 20 : ℝ)))) := by ring
    rw [hrew, hpow_id] at hm; linarith
  obtain ⟨hws, hlo, _⟩ := htail_all N
  let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / ((u (N + k) : ℝ) + (c : ℝ))
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k => by
    dsimp [w]
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (oddCSyrExp_spec hstep (N + k)).1
    exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
  have hlb : (F.card : ℝ) * (2 / (M * ((u N : ℝ) + (c : ℝ)))) ≤ ∑' k : ℕ, w k := by
    calc (F.card : ℝ) * (2 / (M * ((u N : ℝ) + (c : ℝ))))
        = ∑ _k ∈ F, (2 / (M * ((u N : ℝ) + (c : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ F, w k := Finset.sum_le_sum fun k hk => by
            obtain ⟨h2a, hule⟩ := hF k hk
            dsimp [w]
            have hnum : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2 := by
              have : (4 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + k) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2a
              linarith
            have hden : (u (N + k) : ℝ) + (c : ℝ) ≤ M * ((u N : ℝ) + (c : ℝ)) := by nlinarith
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
      _ ≤ ∑' k : ℕ, w k := hws.sum_le_tsum F (fun k _ => hw_nn k)
  have huc_p : (0 : ℝ) < (u N : ℝ) + (c : ℝ) := by positivity
  have h1 : (2 * (c : ℝ) / (3 * M)) * (F.card : ℝ) ≤ oddCSyrRem c hstep N - (c : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ (c : ℝ) / 3)
    have hchain := hmul.trans hlo
    have hsc := mul_le_mul_of_nonneg_right hchain huc_p.le
    rw [div_mul_cancel₀ _ huc_p.ne'] at hsc
    have hsimp : ((c : ℝ) / 3) * ((F.card : ℝ) * (2 / (M * ((u N : ℝ) + (c : ℝ))))) *
        ((u N : ℝ) + (c : ℝ)) = (2 * (c : ℝ) / (3 * M)) * (F.card : ℝ) := by
      field_simp [huc_p.ne', hM_p.ne']
    linarith [hsc, hsimp]
  have h2 := h1.trans hE_le
  have hsc2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * M / (2 * (c : ℝ)))
  have hcancelL : (3 * M / (2 * (c : ℝ))) * ((2 * (c : ℝ) / (3 * M)) * (F.card : ℝ)) = (F.card : ℝ) := by
    field_simp [hM_p.ne', hc_p.ne']
  have hcancelR : (3 * M / (2 * (c : ℝ))) * ((2 * (c : ℝ) / 3) * ε * (u N : ℝ) ^ (19 / 20 : ℝ)) =
      ε * M * (u N : ℝ) ^ (19 / 20 : ℝ) := by field_simp [hc_p.ne']
  linarith [hsc2, hcancelL, hcancelR]

private lemma shortcut_iterate_odd_step_decomp
    {c : ℕ} {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) :
    ∀ t : ℕ, ∃ k e : ℕ,
      Nat.iterate (collatzShortcutC c) t (u N) = 2 ^ e * u (N + k) ∧
      ((Finset.range t).filter (fun j => shortcutParityWordC c (u N) j = true)).card = k ∧
      oddCSyrSum hstep (N + k) - oddCSyrSum hstep N = t + e := by
  intro t; induction t with
  | zero => exact ⟨0, 0, by simp [Nat.iterate]⟩
  | succ t ih =>
      obtain ⟨k, e, heq, hones, hsum⟩ := ih
      have hmono : oddCSyrSum hstep N ≤ oddCSyrSum hstep (N + k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Nat.zero_le _
      cases e with
      | zero =>
          have hiter_odd : Nat.iterate (collatzShortcutC c) t (u N) = u (N + k) := by
            simpa using heq
          have hw_t : shortcutParityWordC c (u N) t = true := by
            unfold shortcutParityWordC; rw [hiter_odd]
            simp [(hodd (N + k)).2]
          have hspec := oddCSyrExp_spec hstep (N + k)
          set a := oddCSyrExp hstep (N + k)
          have hnext : Nat.iterate (collatzShortcutC c) (t + 1) (u N) = 2 ^ (a - 1) * u (N + (k + 1)) := by
            rw [Function.iterate_succ_apply', hiter_odd]
            unfold collatzShortcutC
            rw [ite_eq_right (by have := (hodd (N + k)).2; omega)]
            have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
              conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
            have hmul : 3 * u (N + k) + c = 2 * (2 ^ (a - 1) * u (N + (k + 1))) := by
              rw [show N + (k + 1) = N + k + 1 by omega, ← hspec.2, hpa, mul_assoc]
            omega
          refine ⟨k + 1, a - 1, hnext, ?_, ?_⟩
          · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hw_t,
                Finset.card_insert_of_notMem (by simp), hones]
          · unfold oddCSyrSum at hmono hsum ⊢
            rw [show N + (k + 1) = N + k + 1 by omega, Finset.sum_range_succ]
            have ha1 : 1 ≤ a := hspec.1
            omega
      | succ e =>
          have hpow : 2 ^ (e + 1) * u (N + k) = 2 * (2 ^ e * u (N + k)) := by rw [pow_succ', mul_assoc]
          have hw_t : shortcutParityWordC c (u N) t = false := by
            unfold shortcutParityWordC; rw [heq, hpow]; simp
          have hnext : Nat.iterate (collatzShortcutC c) (t + 1) (u N) = 2 ^ e * u (N + k) := by
            rw [Function.iterate_succ_apply', heq, hpow]
            unfold collatzShortcutC; rw [ite_eq_left (by omega)]
            exact Nat.mul_div_cancel_left _ (by decide)
          refine ⟨k, e, hnext, ?_, ?_⟩
          · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by simp [hw_t]), hones]
          · omega

/-- **All-`t ≥ 1` Shortcut Strict-Ballot Ray & All-`L` `ascRunCount` Logarithmic Floor (`0` Axioms):**
Along every sufficiently large strict `oddCSyrPot` suffix minimum `N` (with `∀ m ≥ N, 3 * c ≤ u m`),
the shortcut parity word `shortcutParityWordC c (u N)` obeys `2^t < 3^{m_t}` for **all `t ≥ 1`**
and `(1 / log(33/20) - η) * log L ≤ ascRunCount L` for all sufficiently large `L` (no Wu cap!). -/
theorem odd_c_infinite_shortcut_strict_ballot_ray_and_ascRun_floor
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ N_c : ℕ, ∀ N : ℕ, N_c ≤ N →
      (∀ k : ℕ, 1 ≤ k → oddCSyrPot c hstep N < oddCSyrPot c hstep (N + k)) →
      (∀ t : ℕ, 1 ≤ t →
        2 ^ t < 3 ^ ((Finset.range t).filter (fun j => shortcutParityWordC c (u N) j = true)).card) ∧
      (∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (1 / Real.log ascRunBase - η) * Real.log (L : ℝ) ≤
          (ascRunCount L (shortcutParityWordC c (u N)) : ℝ)) := by
  have hpre_fin : {t : ℕ | u t < 3 * c}.Finite := by
    refine Set.Finite.of_finite_image (f := u) ?_ hinj.injOn
    refine (Finset.range (3 * c)).finite_toSet.subset ?_
    rintro _ ⟨t, ht, rfl⟩; exact Finset.mem_range.mpr ht
  obtain ⟨M_c, hM_c⟩ := hpre_fin.bddAbove
  refine ⟨M_c + 1, fun N hN hmin => ?_⟩
  have hge3c : ∀ m : ℕ, N ≤ m → 3 * c ≤ u m := fun m hm => by
    by_contra hlt; push Not at hlt; exact absurd (hM_c hlt) (by omega)
  have hballot : ∀ t : ℕ, 1 ≤ t →
      2 ^ t < 3 ^ ((Finset.range t).filter (fun j => shortcutParityWordC c (u N) j = true)).card := by
    intro t ht
    obtain ⟨k, e, _, hones, hsum⟩ := shortcut_iterate_odd_step_decomp hodd hstep N t
    rw [hones]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      have h0 : oddCSyrSum hstep (N + 0) - oddCSyrSum hstep N = 0 := by simp
      omega
    · have hlt := hmin k hk
      have heq := oddCSyrPot_add_eq c hstep N k
      obtain ⟨hPb, _, _, _⟩ := odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
      have hpow_lt : (2 : ℝ) ^ (oddCSyrSum hstep (N + k) - oddCSyrSum hstep N) < (3 : ℝ) ^ k := by
        by_contra hge; push Not at hge
        have h1 : (3 : ℝ) ^ k * oddCSyrPot c hstep N <
            (2 : ℝ) ^ (oddCSyrSum hstep (N + k) - oddCSyrSum hstep N) * oddCSyrPot c hstep (N + k) :=
          (mul_lt_mul_of_pos_left hlt (by positivity)).trans_le'
            (mul_le_mul_of_nonneg_right hge (hPb N).1.le)
        linarith [heq, h1]
      have hnat_lt : 2 ^ (t + e) < 3 ^ k := by rw [hsum] at hpow_lt; exact_mod_cast hpow_lt
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ t + e)).trans_lt hnat_lt
  refine ⟨hballot, fun η hη => ?_⟩
  have hlog_b : 0 < Real.log ascRunBase := Real.log_pos (by unfold ascRunBase; norm_num)
  set C₀ : ℝ := Real.log (40 * (Real.log (u N : ℝ) / Real.log 2 + 2))
  set L₀ : ℕ := max 2 (Nat.ceil (Real.exp (max C₀ 0 / (η * Real.log ascRunBase))) + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hstay : ∀ t ≤ L, 3 * c ≤ Nat.iterate (collatzShortcutC c) t (u N) := fun t _ => by
    obtain ⟨k, e, heq, _, _⟩ := shortcut_iterate_odd_step_decomp hodd hstep N t
    rw [heq]
    have h1p : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    exact (hge3c (N + k) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hbd := odd_c_step_horizon_le_of_ascRun hc_pos hc_odd L (u N) (hge3c N le_rfl) hstay
  have hL_ge2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hlog_L : Real.log (L : ℝ) ≤ C₀ + (ascRunCount L (shortcutParityWordC c (u N)) : ℝ) * Real.log ascRunBase := by
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hbd
    have hpos_C : 0 < 40 * (Real.log (u N : ℝ) / Real.log 2 + 2) := by
      have : 0 ≤ Real.log (u N : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (hodd N).1)) (Real.log_pos (by norm_num)).le
      linarith
    rwa [Real.log_mul hpos_C.ne' (pow_ne_zero _ (by unfold ascRunBase; norm_num)), Real.log_pow] at hl
  have hC_le : C₀ ≤ η * Real.log ascRunBase * Real.log (L : ℝ) := by
    have hL_gt : Real.exp (max C₀ 0 / (η * Real.log ascRunBase)) ≤ (L : ℝ) := by
      have h1 : Nat.ceil (Real.exp (max C₀ 0 / (η * Real.log ascRunBase))) + 1 ≤ L :=
        (le_max_right _ _).trans hL
      have h2 := Nat.le_ceil (Real.exp (max C₀ 0 / (η * Real.log ascRunBase)))
      have h3 : (Nat.ceil (Real.exp (max C₀ 0 / (η * Real.log ascRunBase))) : ℝ) + 1 ≤ (L : ℝ) := by
        exact_mod_cast h1
      linarith
    have hl := Real.log_le_log (Real.exp_pos _) hL_gt
    rw [Real.log_exp] at hl
    have hm := (div_le_iff₀ (mul_pos hη hlog_b)).mp hl
    linarith [le_max_left C₀ 0, hm]
  rw [show (1 / Real.log ascRunBase - η) * Real.log (L : ℝ) =
      (Real.log (L : ℝ) - η * Real.log ascRunBase * Real.log (L : ℝ)) / Real.log ascRunBase by
        field_simp [hlog_b.ne'],
      div_le_iff₀ hlog_b]
  linarith [hlog_L, hC_le]

/-! ## 5. Principal Declaration `#246` -/

/-- **Principal Declaration `#246` (`odd_c_exact_tail_identity_infinite_ballot_ray_and_drop_band_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) Wall-2 odd-`c` exact
relative-excess tail series, universal drop-band sub-unit count cap & ascent exclusion,
suffix-minimum `o(u_N^{19/20})` drop-band cap, infinitely many global strict suffix minima
launching infinite strict-ballot rays, and all-`L` `ascRunCount` logarithmic lower bounds. -/
theorem odd_c_exact_tail_identity_infinite_ballot_ray_and_drop_band_core
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ t : ℕ, 0 < oddCSyrPot c hstep t ∧
      0 < oddCSyrRelExcess c hstep t ∧ oddCSyrRelExcess c hstep t < 1) ∧
    (∀ t : ℕ, oddCSyrRelExcess c hstep t - oddCSyrRelExcess c hstep (t + 1) =
      ((c : ℝ) / 3) * (((2 : ℝ) ^ oddCSyrExp hstep t - 2) / oddCSyrPot c hstep t)) ∧
    Tendsto (oddCSyrRelExcess c hstep) atTop (𝓝 0) ∧
    (∀ N : ℕ,
      let w : ℕ → ℝ := fun k => ((2 : ℝ) ^ oddCSyrExp hstep (N + k) - 2) / oddCSyrPot c hstep (N + k)
      Summable w ∧ oddCSyrRelExcess c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, w k) ∧
    (∀ {N : ℕ} {M : ℝ}, 1 ≤ M → ∀ F : Finset ℕ,
      (∀ k ∈ F, 2 ≤ oddCSyrExp hstep (N + k) ∧
        oddCSyrPot c hstep (N + k) ≤ M * oddCSyrPot c hstep N) →
      (F.card : ℝ) ≤ (3 * M / (2 * (c : ℝ))) * (oddCSyrRem c hstep N - (c : ℝ)) ∧
      (oddCSyrRem c hstep N - (c : ℝ) < 2 * (c : ℝ) / (3 * M) → F = ∅)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ m : ℕ, N ≤ m → u N ≤ u m) →
      ∀ {M : ℝ}, 1 ≤ M → ∀ F : Finset ℕ,
        (∀ k ∈ F, 2 ≤ oddCSyrExp hstep (N + k) ∧ (u (N + k) : ℝ) ≤ M * (u N : ℝ)) →
        (F.card : ℝ) ≤ ε * M * (u N : ℝ) ^ (19 / 20 : ℝ)) ∧
    (∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i : ℕ, oddCSyrPot c hstep (τ i) < oddCSyrPot c hstep (τ (i + 1))) ∧
      (∀ i k : ℕ, 1 ≤ k →
        oddCSyrPot c hstep (τ i) < oddCSyrPot c hstep (τ i + k) ∧
        (2 : ℝ) ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) *
          oddCSyrPot c hstep (τ i + k) = (3 : ℝ) ^ k * oddCSyrPot c hstep (τ i) ∧
        2 ^ (oddCSyrSum hstep (τ i + k) - oddCSyrSum hstep (τ i)) < 3 ^ k)) ∧
    (∃ N_c : ℕ, ∀ N : ℕ, N_c ≤ N →
      (∀ k : ℕ, 1 ≤ k → oddCSyrPot c hstep N < oddCSyrPot c hstep (N + k)) →
      (∀ t : ℕ, 1 ≤ t →
        2 ^ t < 3 ^ ((Finset.range t).filter (fun j => shortcutParityWordC c (u N) j = true)).card) ∧
      (∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (1 / Real.log ascRunBase - η) * Real.log (L : ℝ) ≤
          (ascRunCount L (shortcutParityWordC c (u N)) : ℝ))) := by
  obtain ⟨hb, hd, ht, hs⟩ := odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨_, hray⟩ := odd_c_potential_suffix_min_infinite_strict_ballot_ray hc_odd hc3 hodd hinj hstep
  exact ⟨hb, hd, ht, hs,
    fun hM F hF => odd_c_tail_drop_band_sub_unit_cap hc_pos hc_odd hc3 hodd hinj hstep hM F hF,
    odd_c_suffix_min_drop_band_sub_unit_cap hc_pos hc_odd hc3 hodd hinj hstep,
    hray,
    odd_c_infinite_shortcut_strict_ballot_ray_and_ascRun_floor hc_pos hc_odd hc3 hodd hinj hstep⟩

end

end PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore

/- APAF Bioinformatics | OddCInfiniteBallotRayAndExactTailCore.lean | Approved | 2026-12-24 -/
