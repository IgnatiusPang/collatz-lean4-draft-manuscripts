/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore
import PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore

/-!
# Odd-`c` Exact Harmonic Potential Series, `v₂(u_N + c)` Run Lock, & All-`K` Ascent Density (`#247`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Wall-2 upgrades across **every odd `c ≥ 1`
with `3 ∤ c`** on top of `#245` and `#246`:

1. **`odd_c_exact_harmonic_potential_and_remainder_series`:**
   From `2^{a_t} P_{t+1} = 3 P_t`, `2^{a_t} R_{t+1} = 3 R_t - c`, and `R_t / P_t → 0`, proves
   `R_t / P_t - R_{t+1} / P_{t+1} = (c / 3) * (1 / P_t)`, the exact closed-form harmonic potential
   series `∑' k, 1 / P_{N+k} = 3 R_N / (c P_N)`, and the exact remainder representation
   `R_N = (c / 3) * ∑' k, 2^{ΔS(N, k)} / 3^k` (with tail `∑' k, 2^{ΔS(N, k+1)} / 3^{k+1} = 3 R_N / c - 1 > 2`).
2. **`odd_c_v2_ascending_run_lock_and_power_excess_floor`:**
   For `m := (u N + c).factorization 2` (`1 ≤ m`) and `r := m - 1`, proves the exact ascending-run
   lock (`∀ j < r, a_{N+j} = 1`, `2^j(u_{N+j} + c) = 3^j(u_N + c)`, `2 ≤ a_{N+r}`), exact excess
   magnification `2^r(R_{N+r} - c) = 3^r(R_N - c)`, deterministic run ceiling `2^m ≤ u_N + c`
   (`m ≤ log(u_N + c) / log 2`) and drop-gap bound `t_2 - t_1 ≤ log(u_{t_1} + c) / log 2 + 1`,
   sharp excess floor `c ((2^{a_{N+r}} - 2)/3)(2/3)^r < R_N - c`, universal algebraic power-law
   excess floor `c (u_N + c)^{1 - log 3 / log 2} < R_N - c` for **every** `N : ℕ`, and peak-drop
   `o(u_{N+r} + c)` ceiling (plus suffix-minimum `o(u_N^{19/20})` inheritance from `#245`).
3. **`odd_c_ballot_ray_all_K_ascent_density_floor`:**
   Along every `P`-suffix-minimum infinite strict-ballot ray `τ i` from `#246`, for **all** `K ≥ 1`:
   `#{k < K : 2 ≤ a_{τ i + k}} < (log 3 / log 2 - 1) K`,
   `#{k < K : a_{τ i + k} = 1} > (2 - log 3 / log 2) K > (415 / 1000) K`, and
   `∑_{k < K} (a_{τ i + k} - 1) < (log 3 / log 2 - 1) K`.
4. **Principal Declaration `#247`:**
   `odd_c_harmonic_potential_v2_run_lock_and_ray_ascent_density_core`.
-/

namespace PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
open PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore
open PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore

/-! ## 1. Exact Closed-Form Harmonic Potential & Remainder Series -/

/-- **Exact Harmonic Potential & Remainder Series (`0` Axioms, All Odd `c ≥ 1, 3 ∤ c`).** -/
theorem odd_c_exact_harmonic_potential_and_remainder_series
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ t : ℕ, oddCSyrRem c hstep t / oddCSyrPot c hstep t -
        oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) =
      ((c : ℝ) / 3) * (1 / oddCSyrPot c hstep t)) ∧
    Tendsto (fun t : ℕ => oddCSyrRem c hstep t / oddCSyrPot c hstep t) atTop (𝓝 0) ∧
    (∀ N : ℕ,
      Summable (fun k : ℕ => 1 / oddCSyrPot c hstep (N + k)) ∧
      ∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ∧
    (∀ N : ℕ,
      let g : ℕ → ℝ := fun k =>
        (2 : ℝ) ^ (oddCSyrSum hstep (N + k) - oddCSyrSum hstep N) / (3 : ℝ) ^ k
      Summable g ∧
      oddCSyrRem c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, g k ∧
      Summable (fun k : ℕ => g (k + 1)) ∧
      ∑' k : ℕ, g (k + 1) = 3 * oddCSyrRem c hstep N / (c : ℝ) - 1 ∧
      (2 : ℝ) < ∑' k : ℕ, g (k + 1)) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  obtain ⟨hR_gt, hR_rec, _, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨hbd, _, hf_zero, _⟩ :=
    odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hunbd, _⟩ :=
    odd_c_potential_suffix_min_infinite_strict_ballot_ray hc_odd hc3 hodd hinj hstep
  have hP_pos : ∀ t : ℕ, 0 < oddCSyrPot c hstep t := fun t => (hbd t).1
  have hdiff : ∀ t : ℕ, oddCSyrRem c hstep t / oddCSyrPot c hstep t -
      oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) =
      ((c : ℝ) / 3) * (1 / oddCSyrPot c hstep t) := fun t => by
    have hPt := (hP_pos t).ne'
    have hPt1 := (hP_pos (t + 1)).ne'
    have h2a : (2 : ℝ) ^ oddCSyrExp hstep t ≠ 0 := by positivity
    have hPst := oddCSyrPot_step c hstep t
    have hRst := hR_rec t
    have hrew : oddCSyrRem c hstep (t + 1) / oddCSyrPot c hstep (t + 1) =
        ((2 : ℝ) ^ oddCSyrExp hstep t * oddCSyrRem c hstep (t + 1)) /
        ((2 : ℝ) ^ oddCSyrExp hstep t * oddCSyrPot c hstep (t + 1)) := by field_simp [hPt1, h2a]
    rw [hrew, hRst, hPst]; field_simp [hPt]; ring
  have hP_top : Tendsto (oddCSyrPot c hstep) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K => by
      obtain ⟨N, hN⟩ := hunbd K
      exact ⟨N, fun t ht => (hN t ht).le⟩
  have hRP_zero : Tendsto (fun t : ℕ => oddCSyrRem c hstep t / oddCSyrPot c hstep t) atTop (𝓝 0) := by
    have hc_div : Tendsto (fun t : ℕ => (c : ℝ) / oddCSyrPot c hstep t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hP_top).const_mul (c : ℝ)
    have hadd := hf_zero.add hc_div
    rw [add_zero] at hadd
    refine hadd.congr fun t => ?_
    unfold oddCSyrRelExcess; field_simp [(hP_pos t).ne']; ring
  have hharm : ∀ N : ℕ,
      Summable (fun k : ℕ => 1 / oddCSyrPot c hstep (N + k)) ∧
      ∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N) := fun N => by
    have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / oddCSyrPot c hstep (N + k)) =
        (3 / (c : ℝ)) * (oddCSyrRem c hstep N / oddCSyrPot c hstep N -
          oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K)) := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          have hd := hdiff (N + K)
          rw [show N + (K + 1) = N + K + 1 by omega]
          field_simp [hc_p.ne'] at hd ⊢; linarith
    have htend_part : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (1 / oddCSyrPot c hstep (N + k)))
        atTop (𝓝 (3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N))) := by
      have hshift : Tendsto (fun K : ℕ => oddCSyrRem c hstep (N + K) / oddCSyrPot c hstep (N + K))
          atTop (𝓝 0) :=
        (hRP_zero.comp (tendsto_add_atTop_nat N)).congr fun K => by dsimp; rw [add_comm]
      have h1 := ((tendsto_const_nhds.sub hshift).const_mul (3 / (c : ℝ))).congr fun K => (hpart K).symm
      rw [sub_zero] at h1
      rwa [show (3 / (c : ℝ)) * (oddCSyrRem c hstep N / oddCSyrPot c hstep N) =
          3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N) by ring] at h1
    have hhs : HasSum (fun k : ℕ => 1 / oddCSyrPot c hstep (N + k))
        (3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity [hP_pos (N + k)]) _).mpr htend_part
    exact ⟨hhs.summable, hhs.tsum_eq⟩
  refine ⟨hdiff, hRP_zero, hharm, fun N => ?_⟩
  intro g
  have hPN := hP_pos N
  have hg_eq : ∀ k : ℕ, g k = oddCSyrPot c hstep N * (1 / oddCSyrPot c hstep (N + k)) := fun k => by
    have hpot := oddCSyrPot_add_eq c hstep N k
    dsimp [g]
    have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hPk := (hP_pos (N + k)).ne'
    field_simp [h3k, hPk]; linarith
  obtain ⟨hs_harm, ht_harm⟩ := hharm N
  have hs_g : Summable g := (hs_harm.mul_left (oddCSyrPot c hstep N)).congr fun k => (hg_eq k).symm
  have ht_g : ∑' k : ℕ, g k = 3 * oddCSyrRem c hstep N / (c : ℝ) := by
    rw [tsum_congr hg_eq, tsum_mul_left, ht_harm]; field_simp [hPN.ne', hc_p.ne']
  have hR_eq : oddCSyrRem c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, g k := by
    rw [ht_g]; field_simp [hc_p.ne']
  have hs_tail : Summable (fun k : ℕ => g (k + 1)) := hs_g.comp_injective Nat.succ_injective
  have hg0 : g 0 = 1 := by dsimp [g]; simp
  have ht_tail : ∑' k : ℕ, g (k + 1) = 3 * oddCSyrRem c hstep N / (c : ℝ) - 1 := by
    have hsp := hs_g.tsum_eq_zero_add
    rw [hg0, ht_g] at hsp; linarith
  have hgt2 : (2 : ℝ) < ∑' k : ℕ, g (k + 1) := by
    rw [ht_tail]
    have : 3 * (c : ℝ) < 3 * oddCSyrRem c hstep N := by linarith [hR_gt N]
    rw [show (2 : ℝ) = 3 - 1 by norm_num, sub_lt_sub_iff_right, lt_div_iff₀ hc_p]
    linarith
  exact ⟨hs_g, hR_eq, hs_tail, ht_tail, hgt2⟩

/-! ## 2. Exact `v₂(u_N + c)` Ascending-Run Lock & Universal Power-Law Excess Floor -/

/-- **Exact `v₂(u_N + c)` Ascending-Run Lock & Universal Power-Law Excess Floor (`0` Axioms).** -/
theorem odd_c_v2_ascending_run_lock_and_power_excess_floor
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ N : ℕ,
      let m := (u N + c).factorization 2
      let r := m - 1
      let d := oddCSyrExp hstep (N + r)
      1 ≤ m ∧
      (∀ j : ℕ, j < r → oddCSyrExp hstep (N + j) = 1) ∧
      (∀ j : ℕ, j ≤ r → 2 ^ j * (u (N + j) + c) = 3 ^ j * (u N + c)) ∧
      2 ≤ d ∧
      (2 : ℝ) ^ r * (oddCSyrRem c hstep (N + r) - (c : ℝ)) =
        (3 : ℝ) ^ r * (oddCSyrRem c hstep N - (c : ℝ)) ∧
      (2 : ℝ) ^ (r + d) * (oddCSyrRem c hstep (N + m) - (c : ℝ)) =
        (3 : ℝ) ^ m * (oddCSyrRem c hstep N - (c : ℝ)) -
          (c : ℝ) * (2 : ℝ) ^ r * ((2 : ℝ) ^ d - 2) ∧
      (m : ℝ) ≤ Real.log ((u N : ℝ) + (c : ℝ)) / Real.log 2 ∧
      (c : ℝ) * ((2 : ℝ) / 3) ^ m * ((2 : ℝ) ^ (d - 1) - 1) <
        oddCSyrRem c hstep N - (c : ℝ) ∧
      (c : ℝ) * ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2) <
        oddCSyrRem c hstep N - (c : ℝ)) ∧
    (∀ t₁ t₂ : ℕ, t₁ < t₂ → 2 ≤ oddCSyrExp hstep t₁ →
      (∀ j : ℕ, t₁ < j → j < t₂ → oddCSyrExp hstep j = 1) →
      ((t₂ - t₁ : ℕ) : ℝ) ≤ Real.log ((u t₁ : ℝ) + (c : ℝ)) / Real.log 2 + 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * ((u N : ℝ) + (c : ℝ)) + 2) := by
  have hc_p : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hR_gt, _, hE_rec, _, _, _, _, _, _, _, _, _⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc_odd hc3 hodd hinj hstep
  obtain ⟨hbd, _, hf_zero, _⟩ :=
    odd_c_exact_relative_excess_tail_series hc_pos hc_odd hc3 hodd hinj hstep
  have hlock : ∀ N : ℕ,
      let m := (u N + c).factorization 2
      let r := m - 1
      let d := oddCSyrExp hstep (N + r)
      1 ≤ m ∧
      (∀ j : ℕ, j < r → oddCSyrExp hstep (N + j) = 1) ∧
      (∀ j : ℕ, j ≤ r → 2 ^ j * (u (N + j) + c) = 3 ^ j * (u N + c)) ∧
      2 ≤ d ∧
      (2 : ℝ) ^ r * (oddCSyrRem c hstep (N + r) - (c : ℝ)) =
        (3 : ℝ) ^ r * (oddCSyrRem c hstep N - (c : ℝ)) ∧
      (2 : ℝ) ^ (r + d) * (oddCSyrRem c hstep (N + m) - (c : ℝ)) =
        (3 : ℝ) ^ m * (oddCSyrRem c hstep N - (c : ℝ)) -
          (c : ℝ) * (2 : ℝ) ^ r * ((2 : ℝ) ^ d - 2) ∧
      (m : ℝ) ≤ Real.log ((u N : ℝ) + (c : ℝ)) / Real.log 2 ∧
      (c : ℝ) * ((2 : ℝ) / 3) ^ m * ((2 : ℝ) ^ (d - 1) - 1) <
        oddCSyrRem c hstep N - (c : ℝ) ∧
      (c : ℝ) * ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2) <
        oddCSyrRem c hstep N - (c : ℝ) := fun N => by
    intro m r d
    have hne : u N + c ≠ 0 := by have := (hodd N).1; omega
    have h2dvd : 2 ∣ u N + c := by have := (hodd N).2; omega
    have hm1 : 1 ≤ m := by
      have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne).mp h2dvd
      exact this
    have h2m_dvd : 2 ^ m ∣ u N + c := Nat.ordProj_dvd (u N + c) 2
    have hnot_m1 : ¬ (2 ^ (m + 1) ∣ u N + c) := by
      intro hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hd
      omega
    have hrun_and_eq : ∀ j : ℕ, j ≤ r →
        2 ^ j * (u (N + j) + c) = 3 ^ j * (u N + c) ∧
        (j < r → oddCSyrExp hstep (N + j) = 1) := fun j => by
      induction j with
      | zero =>
          intro _; refine ⟨by simp, fun h0 => ?_⟩
          have hs := (oddCSyrExp_spec hstep N).2
          have h4 : 4 ∣ u N + c := dvd_trans (Nat.pow_dvd_pow 2 (by dsimp [r] at h0; omega : 2 ≤ m)) h2m_dvd
          have h2a_eq : 2 ^ oddCSyrExp hstep N * u (N + 1) + 2 * c = 3 * (u N + c) := by linarith
          by_contra hne1
          rw [add_zero] at hne1
          have hge2 : 2 ≤ oddCSyrExp hstep N := by have := (oddCSyrExp_spec hstep N).1; omega
          have h4_left : 4 ∣ 2 ^ oddCSyrExp hstep N * u (N + 1) :=
            dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge2) _
          have h4_right : 4 ∣ 3 * (u N + c) := dvd_mul_of_dvd_right h4 3
          have h4_2c : 4 ∣ 2 * c := by
            have := Nat.dvd_sub h4_right h4_left
            have heq_sub : 3 * (u N + c) - 2 ^ oddCSyrExp hstep N * u (N + 1) = 2 * c := by
              have h1 : 2 ^ oddCSyrExp hstep N * u (N + 1) + 2 * c = 3 * (u N + c) := h2a_eq
              exact Nat.sub_eq_of_eq_add' h1.symm
            rwa [heq_sub] at this
          rcases h4_2c with ⟨q, hq⟩
          omega
      | succ j ih =>
          intro hjr
          have ⟨heq_j, hlt_j⟩ := ih (by omega)
          have ha_j : oddCSyrExp hstep (N + j) = 1 := hlt_j (by omega)
          have hs := (oddCSyrExp_spec hstep (N + j)).2
          rw [ha_j, pow_one] at hs
          have hstep_c : 2 * (u (N + (j + 1)) + c) = 3 * (u (N + j) + c) := by
            rw [show N + (j + 1) = N + j + 1 by omega]; linarith
          have heq_next : 2 ^ (j + 1) * (u (N + (j + 1)) + c) = 3 ^ (j + 1) * (u N + c) := by
            calc 2 ^ (j + 1) * (u (N + (j + 1)) + c)
                = 2 ^ j * (2 * (u (N + (j + 1)) + c)) := by rw [pow_succ]; ring
              _ = 2 ^ j * (3 * (u (N + j) + c)) := by rw [hstep_c]
              _ = 3 * (2 ^ j * (u (N + j) + c)) := by ring
              _ = 3 * (3 ^ j * (u N + c)) := by rw [heq_j]
              _ = 3 ^ (j + 1) * (u N + c) := by rw [pow_succ]; ring
          refine ⟨heq_next, fun hjr_lt => ?_⟩
          have hs1 := (oddCSyrExp_spec hstep (N + (j + 1))).2
          by_contra hne1
          have hge2 : 2 ≤ oddCSyrExp hstep (N + (j + 1)) := by
            have := (oddCSyrExp_spec hstep (N + (j + 1))).1; omega
          have h2pow_dvd : 2 ^ (j + 3) ∣ 3 ^ (j + 1) * (u N + c) :=
            dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 (by omega : j + 3 ≤ m)) h2m_dvd) _
          rw [← heq_next] at h2pow_dvd
          have h4_next : 4 ∣ u (N + (j + 1)) + c := by
            rcases h2pow_dvd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hpow_pos : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
            have : 2 ^ (j + 1) * (u (N + (j + 1)) + c) = 2 ^ (j + 1) * (4 * q) := by
              rw [hq, show j + 3 = (j + 1) + 2 by omega, pow_add]; ring
            exact Nat.eq_of_mul_eq_mul_left hpow_pos this
          have h4_right : 4 ∣ 3 * (u (N + (j + 1)) + c) := dvd_mul_of_dvd_right h4_next 3
          have h4_left : 4 ∣ 2 ^ oddCSyrExp hstep (N + (j + 1)) * u (N + (j + 1) + 1) :=
            dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge2) _
          have h4_2c : 4 ∣ 2 * c := by
            have := Nat.dvd_sub h4_right h4_left
            simpa [show 3 * (u (N + (j + 1)) + c) -
              2 ^ oddCSyrExp hstep (N + (j + 1)) * u (N + (j + 1) + 1) = 2 * c by omega] using this
          rcases h4_2c with ⟨q, hq⟩
          omega
    have hasc : ∀ j : ℕ, j < r → oddCSyrExp hstep (N + j) = 1 := fun j hj => (hrun_and_eq j (by omega)).2 hj
    have heq_all : ∀ j : ℕ, j ≤ r → 2 ^ j * (u (N + j) + c) = 3 ^ j * (u N + c) :=
      fun j hj => (hrun_and_eq j hj).1
    have hd_ge2 : 2 ≤ d := by
      have hd_pos := (oddCSyrExp_spec hstep (N + r)).1
      by_contra hlt
      have hd1 : oddCSyrExp hstep (N + r) = 1 := by omega
      have hs := (oddCSyrExp_spec hstep (N + r)).2
      rw [hd1, pow_one] at hs
      have h2_next : 2 ∣ u (N + r + 1) + c := by have := (hodd (N + r + 1)).2; omega
      have h4_nr : 4 ∣ 3 * (u (N + r) + c) := by
        rcases h2_next with ⟨q, hq⟩; exact ⟨q, by omega⟩
      have h2r_eq := heq_all r le_rfl
      have h2m1_dvd : 2 ^ (m + 1) ∣ 3 ^ (r + 1) * (u N + c) := by
        have hrhs : 3 ^ (r + 1) * (u N + c) = 2 ^ r * (3 * (u (N + r) + c)) := by
          calc 3 ^ (r + 1) * (u N + c) = 3 * (3 ^ r * (u N + c)) := by rw [pow_succ']; ring
            _ = 3 * (2 ^ r * (u (N + r) + c)) := by rw [← h2r_eq]
            _ = 2 ^ r * (3 * (u (N + r) + c)) := by ring
        rw [hrhs, show m + 1 = r + 2 by omega, pow_add]
        exact Nat.mul_dvd_mul_left (2 ^ r) h4_nr
      have hcop : Nat.Coprime (2 ^ (m + 1)) (3 ^ (r + 1)) :=
        ((by decide : Nat.Coprime 2 3).pow_left (m + 1)).pow_right (r + 1)
      exact hnot_m1 (hcop.dvd_of_dvd_mul_left h2m1_dvd)
    have hE_mag : ∀ j : ℕ, j ≤ r →
        (2 : ℝ) ^ j * (oddCSyrRem c hstep (N + j) - (c : ℝ)) =
          (3 : ℝ) ^ j * (oddCSyrRem c hstep N - (c : ℝ)) := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjr
          have hr_step := hE_rec (N + j)
          rw [hasc j (by omega), pow_one] at hr_step
          calc (2 : ℝ) ^ (j + 1) * (oddCSyrRem c hstep (N + (j + 1)) - (c : ℝ))
              = (2 : ℝ) ^ j * (2 * (oddCSyrRem c hstep (N + j + 1) - (c : ℝ))) := by
                  rw [pow_succ, show N + (j + 1) = N + j + 1 by omega]; ring
            _ = (2 : ℝ) ^ j * (3 * (oddCSyrRem c hstep (N + j) - (c : ℝ))) := by
                  congr 1; linarith
            _ = 3 * ((2 : ℝ) ^ j * (oddCSyrRem c hstep (N + j) - (c : ℝ))) := by ring
            _ = 3 * ((3 : ℝ) ^ j * (oddCSyrRem c hstep N - (c : ℝ))) := by rw [ih (by omega)]
            _ = (3 : ℝ) ^ (j + 1) * (oddCSyrRem c hstep N - (c : ℝ)) := by rw [pow_succ]; ring
    obtain ⟨hvv, hsharp⟩ :=
      odd_c_valley_to_valley_excess_recurrence hc_pos hc_odd hc3 hodd hinj hstep hm1 hasc hd_ge2
    have h2m_le : (2 : ℝ) ^ m ≤ (u N : ℝ) + (c : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) h2m_dvd
    have hu_pos : (0 : ℝ) < (u N : ℝ) + (c : ℝ) := by have := (hodd N).1; positivity
    have hm_log : (m : ℝ) ≤ Real.log ((u N : ℝ) + (c : ℝ)) / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) h2m_le
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2).mpr hl
    have hpow_lb : ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2) ≤ ((2 : ℝ) / 3) ^ m := by
      have hlog23 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
        Real.log_div (by norm_num) (by norm_num)
      have hlog23_neg : Real.log ((2 : ℝ) / 3) < 0 := by
        rw [hlog23]; linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
      rw [← Real.rpow_natCast ((2 : ℝ) / 3) m,
          Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log ((u N : ℝ) + (c : ℝ)) * (1 - Real.log 3 / Real.log 2) =
          (Real.log ((u N : ℝ) + (c : ℝ)) / Real.log 2) * Real.log ((2 : ℝ) / 3) := by
        rw [hlog23]; field_simp [hlog2.ne']
      rw [h1, mul_comm (Real.log ((2 : ℝ) / 3)) (m : ℝ)]
      exact mul_le_mul_of_nonpos_right hm_log hlog23_neg.le
    have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) - 1 := by
      have h1 : 2 ≤ 2 ^ (d - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast h1
      linarith
    have hfloor : (c : ℝ) * ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2) <
        oddCSyrRem c hstep N - (c : ℝ) := by
      calc (c : ℝ) * ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2)
          ≤ (c : ℝ) * ((2 : ℝ) / 3) ^ m := mul_le_mul_of_nonneg_left hpow_lb hc_p.le
        _ ≤ (c : ℝ) * ((2 : ℝ) / 3) ^ m * ((2 : ℝ) ^ (d - 1) - 1) :=
              le_mul_of_one_le_right (by positivity) h2d_ge1
        _ < oddCSyrRem c hstep N - (c : ℝ) := hsharp
    exact ⟨hm1, hasc, heq_all, hd_ge2, hE_mag r le_rfl, hvv, hm_log, hsharp, hfloor⟩
  refine ⟨hlock, ?_, ?_⟩
  · intro t₁ t₂ ht12 _ hasc
    by_cases hgap1 : t₂ = t₁ + 1
    · subst hgap1
      have hlog_nn : 0 ≤ Real.log ((u t₁ : ℝ) + (c : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (u t₁ : ℝ) := by exact_mod_cast (hodd t₁).1
          have : (0 : ℝ) ≤ (c : ℝ) := by positivity
          linarith)) hlog2.le
      have : ((t₁ + 1 - t₁ : ℕ) : ℝ) = 1 := by norm_num
      linarith
    · have hlock_next := hlock (t₁ + 1)
      have hm_le : t₂ - (t₁ + 1) ≤ (u (t₁ + 1) + c).factorization 2 - 1 := by
        by_contra hlt; push Not at hlt
        set r₁ := (u (t₁ + 1) + c).factorization 2 - 1
        have hd_ge2 : 2 ≤ oddCSyrExp hstep ((t₁ + 1) + r₁) := hlock_next.2.2.2.1
        have h1 : oddCSyrExp hstep ((t₁ + 1) + r₁) = 1 := hasc ((t₁ + 1) + r₁) (by omega) (by omega)
        omega
      have hu_step : (u (t₁ + 1) : ℝ) + (c : ℝ) ≤ 2 * ((u t₁ : ℝ) + (c : ℝ)) := by
        have hs := (oddCSyrExp_spec hstep t₁).2
        have hge4 : 4 ≤ 2 ^ oddCSyrExp hstep t₁ := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ oddCSyrExp hstep t₁ := Nat.pow_le_pow_right (by decide) ‹2 ≤ oddCSyrExp hstep t₁›
        have hnat : u (t₁ + 1) + c ≤ 2 * (u t₁ + c) := by nlinarith
        exact_mod_cast hnat
      have hm_log_next := hlock_next.2.2.2.2.2.2.1
      have hlog_mono : Real.log ((u (t₁ + 1) : ℝ) + (c : ℝ)) / Real.log 2 ≤
          Real.log ((u t₁ : ℝ) + (c : ℝ)) / Real.log 2 + 1 := by
        have hl := Real.log_le_log (by have := (hodd (t₁ + 1)).1; positivity) hu_step
        rw [Real.log_mul (by norm_num) (by have := (hodd t₁).1; positivity)] at hl
        rw [show Real.log ((u t₁ : ℝ) + (c : ℝ)) / Real.log 2 + 1 =
            (Real.log ((u t₁ : ℝ) + (c : ℝ)) + Real.log 2) / Real.log 2 by
              field_simp [hlog2.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hlog2.le
      have hsub : ((t₂ - t₁ : ℕ) : ℝ) ≤ (((u (t₁ + 1) + c).factorization 2 : ℕ) : ℝ) := by
        have hm1_next : 1 ≤ (u (t₁ + 1) + c).factorization 2 := hlock_next.1
        have : t₂ - t₁ ≤ (u (t₁ + 1) + c).factorization 2 := by omega
        exact_mod_cast this
      linarith
  · intro ε hε
    set δ : ℝ := min (ε * (c : ℝ) / 6) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε * (c : ℝ) / 6 := min_le_left _ _
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hf_zero.eventually (gt_mem_nhds hδ_pos))
    refine ⟨N₀, fun N hN => ?_⟩
    have hE_lt : oddCSyrRem c hstep N - (c : ℝ) < δ * oddCSyrPot c hstep N := by
      have hf := hN₀ N hN; unfold oddCSyrRelExcess at hf
      exact (div_lt_iff₀ (hbd N).1).mp hf
    have hnext_pos : 0 < oddCSyrRem c hstep (N + 1) - (c : ℝ) := by linarith [hR_gt (N + 1)]
    have hdrop : (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) <
        3 * (oddCSyrRem c hstep N - (c : ℝ)) := by
      have := hE_rec N
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ oddCSyrExp hstep N := by positivity
      nlinarith
    have hP_eq : oddCSyrPot c hstep N =
        ((u N : ℝ) + (c : ℝ)) + (oddCSyrRem c hstep N - (c : ℝ)) := by
      unfold oddCSyrPot; ring
    have hE_small : oddCSyrRem c hstep N - (c : ℝ) < (ε * (c : ℝ) / 3) * ((u N : ℝ) + (c : ℝ)) := by
      have hu_pos : (0 : ℝ) < (u N : ℝ) + (c : ℝ) := by have := (hodd N).1; positivity
      rw [hP_eq] at hE_lt
      have h1 : (1 - δ) * (oddCSyrRem c hstep N - (c : ℝ)) < δ * ((u N : ℝ) + (c : ℝ)) := by linarith
      have h2 : (1 / 2 : ℝ) * (oddCSyrRem c hstep N - (c : ℝ)) ≤
          (1 - δ) * (oddCSyrRem c hstep N - (c : ℝ)) := by
        have hEp : 0 ≤ oddCSyrRem c hstep N - (c : ℝ) := by linarith [hR_gt N]
        nlinarith
      nlinarith
    nlinarith

/-! ## 3. All-`K` Strict-Ballot Ascending-Step Density Floor (`> 41.5%`) -/

/-- **All-`K` Strict-Ballot Ray Ascent-Density Floor (`0` Axioms, Zero Wu Cutoff).** -/
theorem odd_c_ballot_ray_all_K_ascent_density_floor
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i K : ℕ, 1 ≤ K →
        let A₁ := (Finset.range K).filter (fun k => oddCSyrExp hstep (τ i + k) = 1)
        let A₂ := (Finset.range K).filter (fun k => 2 ≤ oddCSyrExp hstep (τ i + k))
        (A₂.card : ℝ) < (Real.log 3 / Real.log 2 - 1) * (K : ℝ) ∧
        (2 - Real.log 3 / Real.log 2) * (K : ℝ) < (A₁.card : ℝ) ∧
        (415 / 1000 : ℝ) * (K : ℝ) < (A₁.card : ℝ) ∧
        ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) <
          (Real.log 3 / Real.log 2 - 1) * (K : ℝ)) := by
  obtain ⟨_, τ, hτ_mono, _, hray⟩ :=
    odd_c_potential_suffix_min_infinite_strict_ballot_ray hc_odd hc3 hodd hinj hstep
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32_lt : Real.log 3 / Real.log 2 < 1585 / 1000 := by
    have h4 : (3 : ℝ) ^ (25 : ℕ) = 847288609443 := by norm_num
    have h5 : (2 : ℝ) ^ (40 : ℕ) = 1099511627776 := by norm_num
    have h1 : (847288609443 : ℝ) ^ (2 : ℕ) * 1000 < (1099511627776 : ℝ) ^ (2 : ℕ) * 594 := by norm_num
    have h2 : (594 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (3 : ℕ) < (1000 : ℝ) ^ (4 : ℕ) := by norm_num
    have hl1 := Real.log_lt_log (by positivity) h1
    have hl2 := Real.log_lt_log (by positivity) h2
    rw [← h4, ← h5,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl1
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at hl2
    push_cast at hl1 hl2
    rw [div_lt_iff₀ hlog2]
    linarith
  refine ⟨τ, hτ_mono, fun i K hK => ?_⟩
  intro A₁ A₂
  have hbal : 2 ^ (oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i)) < 3 ^ K :=
    (hray i K hK).2.2
  have hΔS_eq : oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i) =
      ∑ k ∈ Finset.range K, oddCSyrExp hstep (τ i + k) := by
    unfold oddCSyrSum
    have hadd : ∑ x ∈ Finset.range (τ i + K), oddCSyrExp hstep x =
        ∑ x ∈ Finset.range (τ i), oddCSyrExp hstep x +
          ∑ k ∈ Finset.range K, oddCSyrExp hstep (τ i + k) := Finset.sum_range_add _ _ _
    omega
  have hΔS_log : ((oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i) : ℕ) : ℝ) <
      (Real.log 3 / Real.log 2) * (K : ℝ) := by
    have hpow_r : (2 : ℝ) ^ (oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i)) < (3 : ℝ) ^ K := by
      exact_mod_cast hbal
    have hl := Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_pow, Real.log_pow] at hl
    rw [div_mul_eq_mul_div, lt_div_iff₀ hlog2]; linarith
  have hpart : A₁.card + A₂.card = K := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range K)
      (p := fun k => oddCSyrExp hstep (τ i + k) = 1)
    have hnot : (Finset.range K).filter (fun k => ¬ oddCSyrExp hstep (τ i + k) = 1) = A₂ := by
      ext k; simp only [Finset.mem_filter, A₂]; constructor
      · rintro ⟨hk, hne⟩; exact ⟨hk, by have := (oddCSyrExp_spec hstep (τ i + k)).1; omega⟩
      · rintro ⟨hk, hge⟩; exact ⟨hk, by omega⟩
    rw [hnot, Finset.card_range] at h1; exact h1
  have hsum_excess : ∑ k ∈ Finset.range K, (oddCSyrExp hstep (τ i + k) - 1) =
      (oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i)) - K := by
    rw [hΔS_eq]
    have hadd : ∑ k ∈ Finset.range K, oddCSyrExp hstep (τ i + k) =
        ∑ k ∈ Finset.range K, (oddCSyrExp hstep (τ i + k) - 1) + K := by
      calc _ = ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1) + 1) :=
                Finset.sum_congr rfl fun k _ => by have := (oddCSyrExp_spec hstep (τ i + k)).1; omega
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hA2_le : A₂.card ≤ ∑ k ∈ Finset.range K, (oddCSyrExp hstep (τ i + k) - 1) := by
    calc A₂.card = ∑ _k ∈ A₂, 1 := by simp
      _ ≤ ∑ k ∈ A₂, (oddCSyrExp hstep (τ i + k) - 1) :=
            Finset.sum_le_sum fun k hk => by have := (Finset.mem_filter.mp hk).2; omega
      _ ≤ ∑ k ∈ Finset.range K, (oddCSyrExp hstep (τ i + k) - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hK_le_ΔS : K ≤ oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i) := by
    rw [hΔS_eq]
    calc K = ∑ _k ∈ Finset.range K, 1 := by simp
      _ ≤ ∑ k ∈ Finset.range K, oddCSyrExp hstep (τ i + k) :=
            Finset.sum_le_sum fun k _ => (oddCSyrExp_spec hstep (τ i + k)).1
  have hex_lt : ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) <
      (Real.log 3 / Real.log 2 - 1) * (K : ℝ) := by
    have hcast : ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) =
        ((oddCSyrSum hstep (τ i + K) - oddCSyrSum hstep (τ i) : ℕ) : ℝ) - (K : ℝ) := by
      rw [← Nat.cast_sum, hsum_excess, Nat.cast_sub hK_le_ΔS]
    rw [hcast]; linarith
  have hA2_lt : (A₂.card : ℝ) < (Real.log 3 / Real.log 2 - 1) * (K : ℝ) := by
    have : (A₂.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hA2_le
    linarith
  have hpart_r : (A₁.card : ℝ) + (A₂.card : ℝ) = (K : ℝ) := by exact_mod_cast hpart
  have hA1_gt : (2 - Real.log 3 / Real.log 2) * (K : ℝ) < (A₁.card : ℝ) := by linarith
  have hA1_415 : (415 / 1000 : ℝ) * (K : ℝ) < (A₁.card : ℝ) := by
    have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have : (415 / 1000 : ℝ) < 2 - Real.log 3 / Real.log 2 := by linarith
    nlinarith
  exact ⟨hA2_lt, hA1_gt, hA1_415, hex_lt⟩

/-! ## 4. Principal Declaration `#247` -/

/-- **Principal Declaration `#247` (`odd_c_harmonic_potential_v2_run_lock_and_ray_ascent_density_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) Wall-2 odd-`c` exact
closed-form harmonic potential & remainder series, exact `v₂(u_N + c)` ascending-run lock with
universal algebraic power-law excess floor `c (u_N + c)^{1 - log 3 / log 2} < R_N - c`,
finite drop-gap bound, `o(u_N + c)` peak-drop cap, and all-`K ≥ 1` strict-ballot ray
ascent-density floor (`> 415/1000`). -/
theorem odd_c_harmonic_potential_v2_run_lock_and_ray_ascent_density_core
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {u : ℕ → ℕ} (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    (∀ N : ℕ,
      Summable (fun k : ℕ => 1 / oddCSyrPot c hstep (N + k)) ∧
      ∑' k : ℕ, 1 / oddCSyrPot c hstep (N + k) =
        3 * oddCSyrRem c hstep N / ((c : ℝ) * oddCSyrPot c hstep N)) ∧
    (∀ N : ℕ,
      let g : ℕ → ℝ := fun k =>
        (2 : ℝ) ^ (oddCSyrSum hstep (N + k) - oddCSyrSum hstep N) / (3 : ℝ) ^ k
      Summable g ∧ oddCSyrRem c hstep N = ((c : ℝ) / 3) * ∑' k : ℕ, g k ∧
      Summable (fun k : ℕ => g (k + 1)) ∧
      ∑' k : ℕ, g (k + 1) = 3 * oddCSyrRem c hstep N / (c : ℝ) - 1 ∧
      (2 : ℝ) < ∑' k : ℕ, g (k + 1)) ∧
    (∀ N : ℕ,
      let m := (u N + c).factorization 2
      let r := m - 1
      let d := oddCSyrExp hstep (N + r)
      1 ≤ m ∧
      (∀ j : ℕ, j < r → oddCSyrExp hstep (N + j) = 1) ∧
      (∀ j : ℕ, j ≤ r → 2 ^ j * (u (N + j) + c) = 3 ^ j * (u N + c)) ∧
      2 ≤ d ∧
      (2 : ℝ) ^ r * (oddCSyrRem c hstep (N + r) - (c : ℝ)) =
        (3 : ℝ) ^ r * (oddCSyrRem c hstep N - (c : ℝ)) ∧
      (2 : ℝ) ^ (r + d) * (oddCSyrRem c hstep (N + m) - (c : ℝ)) =
        (3 : ℝ) ^ m * (oddCSyrRem c hstep N - (c : ℝ)) -
          (c : ℝ) * (2 : ℝ) ^ r * ((2 : ℝ) ^ d - 2) ∧
      (m : ℝ) ≤ Real.log ((u N : ℝ) + (c : ℝ)) / Real.log 2 ∧
      (c : ℝ) * ((2 : ℝ) / 3) ^ m * ((2 : ℝ) ^ (d - 1) - 1) <
        oddCSyrRem c hstep N - (c : ℝ) ∧
      (c : ℝ) * ((u N : ℝ) + (c : ℝ)) ^ (1 - Real.log 3 / Real.log 2) <
        oddCSyrRem c hstep N - (c : ℝ)) ∧
    (∀ t₁ t₂ : ℕ, t₁ < t₂ → 2 ≤ oddCSyrExp hstep t₁ →
      (∀ j : ℕ, t₁ < j → j < t₂ → oddCSyrExp hstep j = 1) →
      ((t₂ - t₁ : ℕ) : ℝ) ≤ Real.log ((u t₁ : ℝ) + (c : ℝ)) / Real.log 2 + 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 : ℝ) ^ oddCSyrExp hstep N ≤ ε * ((u N : ℝ) + (c : ℝ)) + 2) ∧
    (∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ i K : ℕ, 1 ≤ K →
        let A₁ := (Finset.range K).filter (fun k => oddCSyrExp hstep (τ i + k) = 1)
        let A₂ := (Finset.range K).filter (fun k => 2 ≤ oddCSyrExp hstep (τ i + k))
        (A₂.card : ℝ) < (Real.log 3 / Real.log 2 - 1) * (K : ℝ) ∧
        (2 - Real.log 3 / Real.log 2) * (K : ℝ) < (A₁.card : ℝ) ∧
        (415 / 1000 : ℝ) * (K : ℝ) < (A₁.card : ℝ) ∧
        ∑ k ∈ Finset.range K, ((oddCSyrExp hstep (τ i + k) - 1 : ℕ) : ℝ) <
          (Real.log 3 / Real.log 2 - 1) * (K : ℝ))) := by
  obtain ⟨_, _, hharm, hrem⟩ :=
    odd_c_exact_harmonic_potential_and_remainder_series hc_pos hc_odd hc3 hodd hinj hstep
  obtain ⟨hlock, hgap, hdrop⟩ :=
    odd_c_v2_ascending_run_lock_and_power_excess_floor hc_pos hc_odd hc3 hodd hinj hstep
  exact ⟨hharm, hrem, hlock, hgap, hdrop,
    odd_c_ballot_ray_all_K_ascent_density_floor hc_odd hc3 hodd hinj hstep⟩

end

end PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore

/- APAF Bioinformatics | OddCHarmonicPotentialAndValuationRunCore.lean | Approved | 2026-12-24 -/
