/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` Local Descent, Layer-Cake Critical Exponent, & AP Equidistribution (`PT #306` Base)

Clean-room Lean `v4.36.0` foundations adapting structural descent interfaces
(`banthia2026-density-local`, Apache-2.0) to arbitrary odd-`c` shortcut maps
`collatzShortcutC c`:

1. Finite layer-cake identity `cesaroMeanNat m N = ∑_{B < N} natDensity (tailExceedSet m B) N`.
2. Exact critical tail-exponent dichotomy:
   - sub-critical `0 < γ < 1`: `cesaroMeanNat m N ≤ (C / (1 - γ)) * N^(1 - γ)`;
   - critical `γ = 1` (`o(1/B)`): `cesaroMeanNat m N / log N → 0`;
   - super-critical `γ > 1`: uniform `cesaroMeanNat m N ≤ C * (1 + 1 / (γ - 1))`.
3. Converse fixed-ceiling and linear-in-`log N` escape-cost contradictions.
4. Odd-`c` tail-invariant dyadic-stratum arithmetic-progression equidistribution across
   every `2^k` and `2^(k+1) * i + 2^k` (`v₂ = k`) stratum.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero `PT #298`
or legacy hub imports.
-/

namespace PostTaoBridge.OddCLocalDescentAndCriticalExponentBase

open scoped BigOperators Classical Topology
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Finite Layer-Cake Identity -/

/-- Cesàro mean `(1 / N) * ∑_{1 ≤ n ≤ N} m n`. -/
noncomputable def cesaroMeanNat (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1), (m n : ℝ)

/-- Upper tail set `{n | B < m n}`. -/
def tailExceedSet (m : ℕ → ℕ) (B : ℕ) : Set ℕ :=
  {n : ℕ | B < m n}

lemma cesaroMeanNat_nonneg (m : ℕ → ℕ) (N : ℕ) : 0 ≤ cesaroMeanNat m N := by
  unfold cesaroMeanNat
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

lemma tail_natDensity_le_one (m : ℕ → ℕ) (B N : ℕ) :
    natDensity (tailExceedSet m B) N ≤ 1 := by
  unfold natDensity natCount
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hc : ((Finset.Ico 1 (N + 1)).filter (· ∈ tailExceedSet m B)).card ≤ N := by
      calc ((Finset.Ico 1 (N + 1)).filter (· ∈ tailExceedSet m B)).card
          ≤ (Finset.Ico 1 (N + 1)).card := Finset.card_filter_le _ _
        _ = N := by simp [Nat.card_Ico]
    exact (div_le_one (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))).mpr (by exact_mod_cast hc)

/-- Finite layer-cake sum identity for any `m` bounded by `N` on `{1, ..., N}`. -/
theorem layer_cake_sum_eq_tail_sum {m : ℕ → ℕ} {N : ℕ}
    (hle : ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N) :
    ∑ n ∈ Finset.Ico 1 (N + 1), (m n : ℝ) =
      ∑ B ∈ Finset.range N, (natCount (tailExceedSet m B) N : ℝ) := by
  have hterm : ∀ n ∈ Finset.Ico 1 (N + 1),
      (m n : ℝ) = ∑ B ∈ Finset.range N, if n ∈ tailExceedSet m B then (1 : ℝ) else 0 := by
    intro n hn
    have hmn : m n ≤ N := hle n hn
    have hfilt : (Finset.range N).filter (fun B => n ∈ tailExceedSet m B) = Finset.range (m n) := by
      ext B
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      simp only [tailExceedSet, Set.mem_ofPred_eq]
      omega
    rw [Finset.sum_boole, hfilt, Finset.card_range]
  calc ∑ n ∈ Finset.Ico 1 (N + 1), (m n : ℝ)
      = ∑ n ∈ Finset.Ico 1 (N + 1),
          ∑ B ∈ Finset.range N, if n ∈ tailExceedSet m B then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl hterm
    _ = ∑ B ∈ Finset.range N,
          ∑ n ∈ Finset.Ico 1 (N + 1), if n ∈ tailExceedSet m B then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ B ∈ Finset.range N, (natCount (tailExceedSet m B) N : ℝ) :=
        Finset.sum_congr rfl fun B _ => by simp [natCount, Finset.sum_boole]

/-- Cesàro mean expressed as the finite sum of upper-tail natural densities. -/
theorem cesaroMeanNat_eq_sum_tail_natDensity {m : ℕ → ℕ} {N : ℕ}
    (hle : ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N) :
    cesaroMeanNat m N = ∑ B ∈ Finset.range N, natDensity (tailExceedSet m B) N := by
  unfold cesaroMeanNat natDensity
  rw [layer_cake_sum_eq_tail_sum hle, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

/-! ## 2. Sub-Critical, Critical (`γ = 1`), & Super-Critical Tail-Exponent Dichotomy -/

/-- Elementary MVT step bound for sub-critical exponents `0 < γ < 1`. -/
lemma rpow_subcritical_step_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ) ^ (-γ) ≤
      (((B + 1 : ℕ) : ℝ) ^ (1 - γ) - (B : ℝ) ^ (1 - γ)) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [Nat.cast_zero, Real.zero_rpow h1γ.ne']
    simp only [zero_add, Nat.cast_one, Real.one_rpow, sub_zero]
    exact (one_le_div h1γ).mpr (by linarith)
  · have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hlt : (B : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hderiv : ∀ x ∈ Set.Icc (B : ℝ) ((B + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - γ)) ((1 - γ) * x ^ (-γ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
      simpa [show (1 - γ) - 1 = -γ by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hx_pos.ne')
    have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - γ)) (Set.Icc (B : ℝ) ((B + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => t ^ (1 - γ))
        (Set.Ioo (B : ℝ) ((B + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (1 - γ)) hlt hcont hdiff
    have hc_deriv : deriv (fun t : ℝ => t ^ (1 - γ)) c = (1 - γ) * c ^ (-γ) :=
      (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
    rw [hc_deriv, show ((B + 1 : ℕ) : ℝ) - (B : ℝ) = 1 by push_cast; ring, div_one] at hslope
    have hc_pos : 0 < c := lt_trans hB_pos hc.1
    have hmono : ((B + 1 : ℕ) : ℝ) ^ (-γ) ≤ c ^ (-γ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos γ)
        (Real.rpow_le_rpow hc_pos.le hc.2.le hγ0.le)
    rw [le_div_iff₀ h1γ]
    linarith [mul_le_mul_of_nonneg_left hmono h1γ.le]

/-- Sub-critical tail decay `O((B + 1)^(-γ))` (`0 < γ < 1`) yields `O(N^(1 - γ))` mean. -/
theorem cesaroMeanNat_le_of_subcritical_tail {m : ℕ → ℕ} {N : ℕ} {C γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC : 0 ≤ C)
    (hle : ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N)
    (htail : ∀ B < N, natDensity (tailExceedSet m B) N ≤ C * ((B + 1 : ℕ) : ℝ) ^ (-γ)) :
    cesaroMeanNat m N ≤ (C / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  rw [cesaroMeanNat_eq_sum_tail_natDensity hle]
  calc ∑ B ∈ Finset.range N, natDensity (tailExceedSet m B) N
      ≤ ∑ B ∈ Finset.range N, C * ((B + 1 : ℕ) : ℝ) ^ (-γ) :=
        Finset.sum_le_sum fun B hB => htail B (Finset.mem_range.mp hB)
    _ ≤ ∑ B ∈ Finset.range N,
          C * ((((B + 1 : ℕ) : ℝ) ^ (1 - γ) - (B : ℝ) ^ (1 - γ)) / (1 - γ)) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (rpow_subcritical_step_le hγ0 hγ1 B) hC
    _ = (C / (1 - γ)) * ∑ B ∈ Finset.range N,
          (((B + 1 : ℕ) : ℝ) ^ (1 - γ) - (B : ℝ) ^ (1 - γ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ = (C / (1 - γ)) * ((N : ℝ) ^ (1 - γ) - ((0 : ℕ) : ℝ) ^ (1 - γ)) := by
        rw [Finset.sum_range_sub (fun B : ℕ => (B : ℝ) ^ (1 - γ)) N]
    _ = (C / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
        rw [Nat.cast_zero, Real.zero_rpow h1γ.ne', sub_zero]

/-- Elementary harmonic bound `∑_{B < N} 1 / (B + 1) ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ B ∈ Finset.range N, (1 : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hrhs : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Critical `ε / (B + 1)` tail bound for `B ≥ B₀` yields `B₀ + ε (1 + log N)` mean. -/
theorem cesaroMeanNat_le_of_inv_tail {m : ℕ → ℕ} {N B₀ : ℕ} {ε : ℝ}
    (hN : 1 ≤ N) (hε : 0 ≤ ε)
    (hle : ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N)
    (htail : ∀ B, B₀ ≤ B → B < N →
      natDensity (tailExceedSet m B) N ≤ ε / ((B + 1 : ℕ) : ℝ)) :
    cesaroMeanNat m N ≤ (B₀ : ℝ) + ε * (1 + Real.log (N : ℝ)) := by
  rw [cesaroMeanNat_eq_sum_tail_natDensity hle]
  calc ∑ B ∈ Finset.range N, natDensity (tailExceedSet m B) N
      ≤ ∑ B ∈ Finset.range N, ((if B < B₀ then (1 : ℝ) else 0) +
          ε * ((1 : ℝ) / ((B + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun B hB => ?_
        have hBN : B < N := Finset.mem_range.mp hB
        by_cases hlt : B < B₀
        · simp only [hlt, ↓reduceIte]
          have h1 := tail_natDensity_le_one m B N
          have h2 : 0 ≤ ε * ((1 : ℝ) / ((B + 1 : ℕ) : ℝ)) := by positivity
          linarith
        · simp only [hlt, ↓reduceIte, zero_add]
          have hge : B₀ ≤ B := by omega
          rw [show ε * ((1 : ℝ) / ((B + 1 : ℕ) : ℝ)) = ε / ((B + 1 : ℕ) : ℝ) by ring]
          exact htail B hge hBN
    _ = (∑ B ∈ Finset.range N, if B < B₀ then (1 : ℝ) else 0) +
          ε * ∑ B ∈ Finset.range N, (1 : ℝ) / ((B + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (B₀ : ℝ) + ε * (1 + Real.log (N : ℝ)) := by
        have hhead : (∑ B ∈ Finset.range N, if B < B₀ then (1 : ℝ) else 0) ≤ (B₀ : ℝ) := by
          rw [Finset.sum_boole]
          have hsub : (Finset.range N).filter (fun B => B < B₀) ⊆ Finset.range B₀ :=
            fun B hB => Finset.mem_range.mpr (Finset.mem_filter.mp hB).2
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range B₀)
        exact add_le_add hhead (mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hN) hε)

/-- Critical-exponent theorem: `o(1 / (B + 1))` upper tails imply `cesaroMeanNat m N / log N → 0`. -/
theorem cesaroMeanNat_div_log_tendsto_zero_of_little_o_inv {m : ℕ → ℕ}
    (hle : ∀ N, ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N)
    (ho : ∀ ε > 0, ∃ B₀ : ℕ, ∀ N ≥ 2, ∀ B, B₀ ≤ B → B < N →
      natDensity (tailExceedSet m B) N ≤ ε / ((B + 1 : ℕ) : ℝ)) :
    Tendsto (fun N : ℕ => cesaroMeanNat m N / Real.log (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨B₀, hB₀⟩ := ho (δ / 3) (by linarith)
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound_log : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ (B₀ : ℝ) / (δ / 3) ≤ Real.log (N : ℝ) ∧ 3 ≤ Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hlog_atTop.eventually_ge_atTop ((B₀ : ℝ) / (δ / 3)),
      hlog_atTop.eventually_ge_atTop 3] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hbound_log
  obtain ⟨N₀, hN₀⟩ := hbound_log
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, hlogB, hlog3⟩ := hN₀ N hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hmean := cesaroMeanNat_le_of_inv_tail (by omega) (by linarith : (0 : ℝ) ≤ δ / 3)
    (hle N) (hB₀ N hN2)
  have hnn : 0 ≤ cesaroMeanNat m N / Real.log (N : ℝ) :=
    div_nonneg (cesaroMeanNat_nonneg m N) hlog_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h1 : (B₀ : ℝ) ≤ (δ / 3) * Real.log (N : ℝ) := by
    rwa [div_le_iff₀ (by linarith : (0 : ℝ) < δ / 3), mul_comm] at hlogB
  have h2 : (δ / 3) * (1 + Real.log (N : ℝ)) < (2 * δ / 3) * Real.log (N : ℝ) := by
    have : 1 + Real.log (N : ℝ) < 2 * Real.log (N : ℝ) := by linarith
    have := mul_lt_mul_of_pos_left this (by linarith : 0 < δ / 3)
    linarith
  have hlt : cesaroMeanNat m N < δ * Real.log (N : ℝ) := by linarith
  exact (div_lt_iff₀ hlog_pos).mpr hlt

/-- Elementary MVT step bound for super-critical exponents `γ > 1`. -/
lemma rpow_supercritical_step_le {γ : ℝ} (hγ1 : 1 < γ) {B : ℕ} (hB : 1 ≤ B) :
    ((B + 1 : ℕ) : ℝ) ^ (-γ) ≤
      ((B : ℝ) ^ (1 - γ) - ((B + 1 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
  have hγm1 : 0 < γ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hlt : (B : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hderiv : ∀ x ∈ Set.Icc (B : ℝ) ((B + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -(t ^ (1 - γ))) ((γ - 1) * x ^ (-γ)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hx_pos.ne')).neg
    have hEq : -((1 - γ) * x ^ ((1 - γ) - 1)) = (γ - 1) * x ^ (-γ) := by
      rw [show (1 - γ) - 1 = -γ by ring]; ring
    exact hEq ▸ hd
  have hcont : ContinuousOn (fun t : ℝ => -(t ^ (1 - γ))) (Set.Icc (B : ℝ) ((B + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => -(t ^ (1 - γ)))
      (Set.Ioo (B : ℝ) ((B + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => -(t ^ (1 - γ))) hlt hcont hdiff
  have hc_deriv : deriv (fun t : ℝ => -(t ^ (1 - γ))) c = (γ - 1) * c ^ (-γ) :=
    (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
  rw [hc_deriv, show ((B + 1 : ℕ) : ℝ) - (B : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hB_pos hc.1
  have hmono : ((B + 1 : ℕ) : ℝ) ^ (-γ) ≤ c ^ (-γ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos γ)
      (Real.rpow_le_rpow hc_pos.le hc.2.le hγ_pos.le)
  rw [le_div_iff₀ hγm1]
  linarith [mul_le_mul_of_nonneg_left hmono hγm1.le]

/-- Super-critical tail decay `O((B + 1)^(-γ))` (`γ > 1`) yields uniform `O(1)` mean. -/
theorem cesaroMeanNat_le_of_supercritical_tail {m : ℕ → ℕ} {N : ℕ} {C γ : ℝ}
    (hN : 1 ≤ N) (hγ1 : 1 < γ) (hC : 0 ≤ C)
    (hle : ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N)
    (htail : ∀ B < N, natDensity (tailExceedSet m B) N ≤ C * ((B + 1 : ℕ) : ℝ) ^ (-γ)) :
    cesaroMeanNat m N ≤ C * (1 + 1 / (γ - 1)) := by
  have hγm1 : 0 < γ - 1 := by linarith
  rw [cesaroMeanNat_eq_sum_tail_natDensity hle]
  calc ∑ B ∈ Finset.range N, natDensity (tailExceedSet m B) N
      ≤ ∑ B ∈ Finset.range N, C * ((B + 1 : ℕ) : ℝ) ^ (-γ) :=
        Finset.sum_le_sum fun B hB => htail B (Finset.mem_range.mp hB)
    _ = C * ∑ B ∈ Finset.range N, ((B + 1 : ℕ) : ℝ) ^ (-γ) := (Finset.mul_sum ..).symm
    _ ≤ C * (1 + 1 / (γ - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        rw [Finset.sum_range_succ']
        simp only [zero_add, Nat.cast_one, Real.one_rpow]
        have htail_sum : ∑ j ∈ Finset.range k, ((j + 1 + 1 : ℕ) : ℝ) ^ (-γ) ≤ 1 / (γ - 1) := by
          calc ∑ j ∈ Finset.range k, ((j + 1 + 1 : ℕ) : ℝ) ^ (-γ)
              ≤ ∑ j ∈ Finset.range k,
                  (((j + 1 : ℕ) : ℝ) ^ (1 - γ) - ((j + 2 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) :=
                Finset.sum_le_sum fun j _ => rpow_supercritical_step_le hγ1 (by omega)
            _ = (1 / (γ - 1)) * ∑ j ∈ Finset.range k,
                  (((j + 1 : ℕ) : ℝ) ^ (1 - γ) - ((j + 2 : ℕ) : ℝ) ^ (1 - γ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = (1 / (γ - 1)) * (((1 : ℕ) : ℝ) ^ (1 - γ) - ((k + 1 : ℕ) : ℝ) ^ (1 - γ)) := by
                have ht := Finset.sum_range_sub (fun j : ℕ => -(((j + 1 : ℕ) : ℝ) ^ (1 - γ))) k
                have heq : (∑ j ∈ Finset.range k,
                    (((j + 1 : ℕ) : ℝ) ^ (1 - γ) - ((j + 2 : ℕ) : ℝ) ^ (1 - γ))) =
                    ∑ j ∈ Finset.range k,
                      (-(((j + 1 + 1 : ℕ) : ℝ) ^ (1 - γ)) - -(((j + 1 : ℕ) : ℝ) ^ (1 - γ))) :=
                  Finset.sum_congr rfl fun _ _ => by ring
                rw [heq, ht]; simp only [zero_add, Nat.cast_one, Real.one_rpow]; ring
            _ ≤ 1 / (γ - 1) := by
                have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - γ) := by positivity
                have : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) ^ (1 - γ) ≤ 1 := by linarith
                simp only [Nat.cast_one, Real.one_rpow]
                nlinarith [one_div_pos.mpr hγm1]
        linarith

/-! ## 3. Converse Fixed-Ceiling & Escape-Cost Principles -/

/-- Density `1` below a fixed ceiling `M` rules out any persistent positive avoidance density. -/
theorem fixed_ceiling_of_positive_avoidance_density {m : ℕ → ℕ} {M : ℕ}
    (h1 : Tendsto (fun N : ℕ => natDensity {n : ℕ | m n < M} N) atTop (𝓝 1)) :
    ¬ ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ natDensity {n : ℕ | M ≤ m n} N := by
  rintro ⟨δ, hδ, N₀, hN₀⟩
  rw [Metric.tendsto_atTop] at h1
  obtain ⟨N₁, hN₁⟩ := h1 δ hδ
  let N := max (max N₀ N₁) 1
  have hN_pos : 0 < N := by omega
  have hnear := hN₁ N (by omega)
  rw [Real.dist_eq, abs_lt] at hnear
  have hge := hN₀ N (by omega)
  have hsum : natDensity {n : ℕ | m n < M} N + natDensity {n : ℕ | M ≤ m n} N = 1 := by
    unfold natDensity natCount
    rw [← add_div, div_eq_one_iff_eq (by exact_mod_cast hN_pos.ne')]
    have hdisj : Disjoint ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | m n < M}))
        ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | M ≤ m n})) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 => by
        have hlt : m n < M := (Finset.mem_filter.mp hn1).2
        have hge' : M ≤ m n := (Finset.mem_filter.mp hn2).2
        omega
    have hunion : ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | m n < M})) ∪
        ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | M ≤ m n})) = Finset.Ico 1 (N + 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hm : m n < M <;> [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, by omega⟩]
    have hcard : ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | m n < M})).card +
        ((Finset.Ico 1 (N + 1)).filter (· ∈ {n : ℕ | M ≤ m n})).card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]; omega
    exact_mod_cast (show _ = N by convert hcard)
  linarith

/-- Sub-logarithmic Cesàro mean `m_avg(N) / log N → 0` forbids any `c₀ log N - C₁` lower bound. -/
theorem no_linear_log_escape_of_sublog_average {m : ℕ → ℕ}
    (h0 : Tendsto (fun N : ℕ => cesaroMeanNat m N / Real.log (N : ℝ)) atTop (𝓝 0)) :
    ¬ ∃ c₀ > 0, ∃ C₁ : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        c₀ * Real.log (N : ℝ) - C₁ ≤ cesaroMeanNat m N := by
  rintro ⟨c₀, hc₀, C₁, N₀, hN₀⟩
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N₁, hN₁⟩ := h0 (c₀ / 2) (by linarith)
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      max N₀ N₁ ≤ N ∧ 2 ≤ N ∧ (2 * |C₁| / c₀) + 1 ≤ Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (max N₀ N₁), eventually_ge_atTop (2 : ℕ),
      hlog_atTop.eventually_ge_atTop ((2 * |C₁| / c₀) + 1)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hNmax, _, hlog_ge⟩ := hev.exists
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have : 0 ≤ 2 * |C₁| / c₀ := by positivity
    linarith
  have hnear := hN₁ N (by omega)
  rw [Real.dist_eq, sub_zero, abs_lt] at hnear
  have hesc := hN₀ N (by omega)
  have hC1_le : C₁ ≤ (c₀ / 2) * Real.log (N : ℝ) := by
    have h1 : |C₁| ≤ (c₀ / 2) * Real.log (N : ℝ) := by
      have hmul : (2 * |C₁| / c₀) * (c₀ / 2) ≤ Real.log (N : ℝ) * (c₀ / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have heq : (2 * |C₁| / c₀) * (c₀ / 2) = |C₁| := by field_simp
      linarith
    exact (le_abs_self C₁).trans h1
  have hlt := (div_lt_iff₀ hlog_pos).mp hnear.2
  linarith

/-! ## 4. Clean-Room Odd-`c` Tail-Invariant Dyadic-Stratum AP Equidistribution -/

/-- `F` is invariant under `collatzShortcutC c` for all inputs `x ≥ M`. -/
def EventuallyShortcutInvariantC (c M : ℕ) (F : Set ℕ) : Prop :=
  ∀ x : ℕ, M ≤ x → (collatzShortcutC c x ∈ F ↔ x ∈ F)

lemma eventuallyShortcutInvariantC_two_mul {c M : ℕ} {F : Set ℕ}
    (hF : EventuallyShortcutInvariantC c M F) {x : ℕ} (hx : M ≤ x) :
    2 * x ∈ F ↔ x ∈ F := by
  have hstep : collatzShortcutC c (2 * x) = x := by
    unfold collatzShortcutC
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have := hF (2 * x) (by omega)
  rw [hstep] at this
  exact this.symm

lemma eventuallyShortcutInvariantC_pow2_mul {c M : ℕ} {F : Set ℕ}
    (hF : EventuallyShortcutInvariantC c M F) (k : ℕ) {x : ℕ} (hx : M ≤ x) :
    2 ^ k * x ∈ F ↔ x ∈ F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by rw [pow_succ', mul_assoc]
    have hge : M ≤ 2 ^ k * x := le_trans hx (Nat.le_mul_of_pos_left x (Nat.two_pow_pos k))
    rw [hmul, eventuallyShortcutInvariantC_two_mul hF hge, ih]

/-- Counting elements divisible by `2^k` in `{1, ..., N}` is bounded within `M` of `natCount F (N / 2^k)`. -/
theorem ap_pow2_count_diff_le_of_invariant {c M : ℕ} {F : Set ℕ}
    (hF : EventuallyShortcutInvariantC c M F) (k N : ℕ) :
    |(apCount F (2 ^ k) 0 N : ℝ) - (natCount F (N / 2 ^ k) : ℝ)| ≤ (M : ℝ) := by
  let q := N / 2 ^ k
  let S₁ := (Finset.Ico 1 (q + 1)).filter (fun x => 2 ^ k * x ∈ F)
  let S₂ := (Finset.Ico 1 (q + 1)).filter (fun x => x ∈ F)
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hcard_eq : apCount F (2 ^ k) 0 N = S₁.card := by
    unfold apCount apFinset
    have hbij : (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ k = 0 % 2 ^ k) =
        (Finset.Ico 1 (q + 1)).image (fun x => 2 ^ k * x) := by
      ext n
      rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      simp only [Nat.zero_mod]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, hmod⟩
        have hdvd : 2 ^ k ∣ n := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨x, rfl⟩ := hdvd
        have hx1 : 1 ≤ x := by nlinarith
        have hxq : x ≤ q := (Nat.le_div_iff_mul_le hpow_pos).mpr (by nlinarith)
        exact ⟨x, Finset.mem_Ico.mpr ⟨hx1, by omega⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_Ico] at hx
        have hxq : x ≤ N / 2 ^ k := by dsimp [q] at hx; omega
        have hmul : x * 2 ^ k ≤ N := (Nat.le_div_iff_mul_le hpow_pos).mp hxq
        exact ⟨⟨by nlinarith, by nlinarith⟩, Nat.mul_mod_right _ _⟩
    rw [hbij, Finset.filter_image, Finset.card_image_of_injective _ (mul_right_injective₀ hpow_pos.ne')]
  have hdiff_sub : (S₁ \ S₂).card ≤ M ∧ (S₂ \ S₁).card ≤ M := by
    have hbound : ∀ (A : Finset ℕ), (∀ x ∈ A, x ∈ Finset.Ico 1 (q + 1) ∧ x < M) → A.card ≤ M := by
      intro A hA
      have hsub : A ⊆ Finset.range M := fun x hx => Finset.mem_range.mpr (hA x hx).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    refine ⟨hbound (S₁ \ S₂) fun x hx => ?_, hbound (S₂ \ S₁) fun x hx => ?_⟩
    · have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
      have h2 := (Finset.mem_sdiff.mp hx).2
      refine ⟨h1.1, by by_contra hge; exact h2 (Finset.mem_filter.mpr
        ⟨h1.1, (eventuallyShortcutInvariantC_pow2_mul hF k (by omega)).mp h1.2⟩)⟩
    · have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
      have h2 := (Finset.mem_sdiff.mp hx).2
      refine ⟨h1.1, by by_contra hge; exact h2 (Finset.mem_filter.mpr
        ⟨h1.1, (eventuallyShortcutInvariantC_pow2_mul hF k (by omega)).mpr h1.2⟩)⟩
  rw [hcard_eq]
  change |(S₁.card : ℝ) - (S₂.card : ℝ)| ≤ (M : ℝ)
  have hu1 : (S₁.card : ℤ) - (S₂.card : ℤ) = ((S₁ \ S₂).card : ℤ) - ((S₂ \ S₁).card : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
    have h2 := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at h2
    omega
  have hr : (S₁.card : ℝ) - (S₂.card : ℝ) = ((S₁ \ S₂).card : ℝ) - ((S₂ \ S₁).card : ℝ) := by
    exact_mod_cast hu1
  rw [hr, abs_le]
  constructor
  · have : (S₂ \ S₁).card ≤ M := hdiff_sub.2; linarith [show (0 : ℝ) ≤ (S₁ \ S₂).card by positivity,
      show ((S₂ \ S₁).card : ℝ) ≤ M by exact_mod_cast this]
  · have : (S₁ \ S₂).card ≤ M := hdiff_sub.1; linarith [show (0 : ℝ) ≤ (S₂ \ S₁).card by positivity,
      show ((S₁ \ S₂).card : ℝ) ≤ M by exact_mod_cast this]

/-- Specialisation of `ap_pow2_count_diff_le_of_invariant` to even integers (`k = 1`). -/
theorem ap_even_count_diff_le_of_invariant {c M : ℕ} {F : Set ℕ}
    (hF : EventuallyShortcutInvariantC c M F) (N : ℕ) :
    |(apCount F 2 0 (2 * N) : ℝ) - (natCount F N : ℝ)| ≤ (M : ℝ) := by
  simpa using ap_pow2_count_diff_le_of_invariant hF 1 (2 * N)

/-- Every `2^k ∣ n` progression has the same limiting natural density `p` as `F`. -/
theorem tail_invariant_pow2_zero_ap_tendsto {c M : ℕ} {F : Set ℕ} {p : ℝ}
    (hF : EventuallyShortcutInvariantC c M F)
    (hp : Tendsto (fun N : ℕ => natDensity F N) atTop (𝓝 p)) (k : ℕ) :
    Tendsto (fun N : ℕ => apDensity F (2 ^ k) 0 N) atTop (𝓝 p) := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq_atTop : Tendsto (fun N : ℕ => N / 2 ^ k) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr
      ⟨b * 2 ^ k, fun N hN => (Nat.le_div_iff_mul_le hpow_pos).mpr hN⟩
  have hsz_eq : ∀ N : ℕ, apSize (2 ^ k) 0 N = N / 2 ^ k := fun N => by
    have := apSize_eq_closed_form (by omega : 1 ≤ 2 ^ k) 0 N
    simpa using this
  have herr : Tendsto (fun N : ℕ => (M : ℝ) / ((N / 2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hq_atTop))
  have hdiff : Tendsto (fun N : ℕ => apDensity F (2 ^ k) 0 N - natDensity F (N / 2 ^ k))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hq_atTop.eventually_ge_atTop (1 : ℕ)] with N hq1
    have hq_pos : (0 : ℝ) < ((N / 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hq1
    rw [Real.norm_eq_abs]
    unfold apDensity natDensity
    rw [hsz_eq N, ← sub_div, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right (ap_pow2_count_diff_le_of_invariant hF k N) hq_pos.le
  have hsum := hdiff.add (hp.comp hq_atTop)
  simp only [zero_add, Function.comp_apply, sub_add_cancel] at hsum
  exact hsum

/-- Every fixed 2-adic valuation stratum `2^k ∣ n` and `v₂(n) = k` (`n ≡ 2^k mod 2^(k+1)`) has density `p`. -/
theorem tail_invariant_pow2_stratum_ap_tendsto {c M : ℕ} {F : Set ℕ} {p : ℝ}
    (hF : EventuallyShortcutInvariantC c M F)
    (hp : Tendsto (fun N : ℕ => natDensity F N) atTop (𝓝 p)) (k : ℕ) :
    Tendsto (fun N : ℕ => apDensity F (2 ^ k) 0 N) atTop (𝓝 p) ∧
      Tendsto (fun N : ℕ => apDensity F (2 ^ (k + 1)) (2 ^ k) N) atTop (𝓝 p) := by
  have hk := tail_invariant_pow2_zero_ap_tendsto hF hp k
  have hk1 := tail_invariant_pow2_zero_ap_tendsto hF hp (k + 1)
  refine ⟨hk, ?_⟩
  have hsplit_any : ∀ (G : Set ℕ) (N : ℕ),
      apCount G (2 ^ (k + 1)) (2 ^ k) N + apCount G (2 ^ (k + 1)) 0 N = apCount G (2 ^ k) 0 N := by
    intro G N
    unfold apCount apFinset
    have hlt : 2 ^ k < 2 ^ (k + 1) := by
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [pow_succ]; omega
    have hdisj : Disjoint
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ (k + 1) = 2 ^ k % 2 ^ (k + 1))).filter (· ∈ G))
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ (k + 1) = 0 % 2 ^ (k + 1))).filter (· ∈ G)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
        have m1 := h1.1.2; have m2 := h2.1.2
        rw [Nat.mod_eq_of_lt hlt] at m1
        rw [Nat.zero_mod] at m2
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
    have hunion :
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ (k + 1) = 2 ^ k % 2 ^ (k + 1))).filter (· ∈ G)) ∪
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ (k + 1) = 0 % 2 ^ (k + 1))).filter (· ∈ G)) =
        ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 ^ k = 0 % 2 ^ k)).filter (· ∈ G) := by
      ext n
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Nat.zero_mod, Nat.mod_eq_of_lt hlt]
      constructor
      · rintro (⟨⟨hn, hm⟩, hmem⟩ | ⟨⟨hn, hm⟩, hmem⟩)
        · refine ⟨⟨hn, ?_⟩, hmem⟩
          have hd : 2 ^ k ∣ n := ⟨2 * (n / 2 ^ (k + 1)) + 1, by
            calc n = 2 ^ (k + 1) * (n / 2 ^ (k + 1)) + n % 2 ^ (k + 1) :=
                  (Nat.div_add_mod n _).symm
              _ = 2 ^ k * (2 * (n / 2 ^ (k + 1)) + 1) := by rw [hm, pow_succ]; ring⟩
          exact Nat.mod_eq_zero_of_dvd hd
        · refine ⟨⟨hn, ?_⟩, hmem⟩
          have hd : 2 ^ k ∣ n := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) (Nat.dvd_of_mod_eq_zero hm)
          exact Nat.mod_eq_zero_of_dvd hd
      · rintro ⟨⟨hn, hm⟩, hmem⟩
        obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
        rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · refine Or.inr ⟨⟨hn, ?_⟩, hmem⟩
          rw [show 2 ^ k * (r + r) = 2 ^ (k + 1) * r by rw [pow_succ']; ring]
          exact Nat.mul_mod_right _ _
        · refine Or.inl ⟨⟨hn, ?_⟩, hmem⟩
          rw [show 2 ^ k * (2 * r + 1) = 2 ^ k + 2 ^ (k + 1) * r by rw [pow_succ']; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit : ∀ N : ℕ,
      apCount F (2 ^ (k + 1)) (2 ^ k) N + apCount F (2 ^ (k + 1)) 0 N = apCount F (2 ^ k) 0 N :=
    hsplit_any F
  have hsz_sum : ∀ N : ℕ,
      apSize (2 ^ (k + 1)) (2 ^ k) N + apSize (2 ^ (k + 1)) 0 N = apSize (2 ^ k) 0 N := by
    intro N
    have hu := hsplit_any Set.univ N
    simpa [apCount, apSize] using hu
  have htarget := (hk.const_mul (2 : ℝ)).sub hk1
  rw [show 2 * p - p = p by ring] at htarget
  have hratio_err : Tendsto (fun N : ℕ =>
      (apDensity F (2 ^ (k + 1)) (2 ^ k) N) -
        (2 * apDensity F (2 ^ k) 0 N - apDensity F (2 ^ (k + 1)) 0 N)) atTop (𝓝 0) := by
    have hq_atTop : Tendsto (fun N : ℕ => N / 2 ^ (k + 1)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr
        ⟨b * 2 ^ (k + 1), fun N hN => (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hN⟩
    have hvan : Tendsto (fun N : ℕ => (4 : ℝ) / ((N / 2 ^ (k + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hq_atTop)
    refine squeeze_zero_norm' ?_ hvan
    filter_upwards [hq_atTop.eventually_ge_atTop (1 : ℕ)] with N hq1
    set q := N / 2 ^ (k + 1)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hsz1 : apSize (2 ^ (k + 1)) 0 N = q := by
      simpa [q] using apSize_eq_closed_form (Nat.one_le_pow (k + 1) 2 (by decide)) 0 N
    have hsz0 : apSize (2 ^ k) 0 N = 2 * q ∨ apSize (2 ^ k) 0 N = 2 * q + 1 := by
      have hs := apSize_eq_closed_form (Nat.one_le_pow k 2 (by decide)) 0 N
      simp only [Nat.zero_mod, ↓reduceIte] at hs
      have hdiv_eq : q = (N / 2 ^ k) / 2 := by
        show N / 2 ^ (k + 1) = (N / 2 ^ k) / 2
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (N / 2 ^ k) 2
      have hlt2 := Nat.mod_lt (N / 2 ^ k) (by decide : 0 < 2)
      omega
    have hsz2 : apSize (2 ^ (k + 1)) (2 ^ k) N = q ∨ apSize (2 ^ (k + 1)) (2 ^ k) N = q + 1 := by
      have := hsz_sum N; omega
    have hcnt : (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) =
        (apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ) := by
      have hnat : apCount F (2 ^ (k + 1)) (2 ^ k) N + apCount F (2 ^ (k + 1)) 0 N =
          apCount F (2 ^ k) 0 N := hsplit N
      have hreal : (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) +
          (apCount F (2 ^ (k + 1)) 0 N : ℝ) = (apCount F (2 ^ k) 0 N : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hc1_bd : (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) ≤ (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) := by
      exact_mod_cast apCount_le_apSize F (2 ^ (k + 1)) (2 ^ k) N
    have hc0_bd : (apCount F (2 ^ k) 0 N : ℝ) ≤ (apSize (2 ^ k) 0 N : ℝ) := by
      exact_mod_cast apCount_le_apSize F (2 ^ k) 0 N
    rw [Real.norm_eq_abs]
    unfold apDensity
    rw [hsz1, hcnt]
    have hs0_pos : (0 : ℝ) < (apSize (2 ^ k) 0 N : ℝ) := by
      rcases hsz0 with h | h <;> (rw [h]; positivity)
    have hs2_pos : (0 : ℝ) < (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) := by
      rcases hsz2 with h | h <;> (rw [h]; positivity)
    have hd2 : |(apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) / (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) -
        (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := by
      rcases hsz2 with h | h
      · rw [h, sub_self, abs_zero]; positivity
      · rw [h]
        have hpos1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
        have heq : (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) / ((q + 1 : ℕ) : ℝ) -
            (apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) / (q : ℝ) =
            -((apCount F (2 ^ (k + 1)) (2 ^ k) N : ℝ) / (((q + 1 : ℕ) : ℝ) * (q : ℝ))) := by
          field_simp; push_cast; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        rw [h] at hc1_bd
        exact (div_le_div_of_nonneg_right hc1_bd (by positivity)).trans_eq (by field_simp)
    have hd0 : |2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
        (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) := by
      rcases hsz0 with h | h
      · rw [h, show (2 : ℝ) * ((apCount F (2 ^ k) 0 N : ℝ) / ((2 * q : ℕ) : ℝ)) =
            (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ) by push_cast; field_simp, sub_self, abs_zero]
        positivity
      · rw [h]
        have hpos1 : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by positivity
        have heq : 2 * ((apCount F (2 ^ k) 0 N : ℝ) / ((2 * q + 1 : ℕ) : ℝ)) -
            (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ) =
            -((apCount F (2 ^ k) 0 N : ℝ) / (((2 * q + 1 : ℕ) : ℝ) * (q : ℝ))) := by
          field_simp; push_cast; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        rw [h] at hc0_bd
        exact (div_le_div_of_nonneg_right hc0_bd (by positivity)).trans_eq (by field_simp)
    have htri : |((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) /
          (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) -
        (2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
          (apCount F (2 ^ (k + 1)) 0 N : ℝ) / (q : ℝ))| ≤
        |((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) /
            (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) -
          ((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) / (q : ℝ)| +
        |2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
          (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ)| := by
      have := abs_sub_le
        (((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) /
          (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ))
        (((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) / (q : ℝ))
        (2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
          (apCount F (2 ^ (k + 1)) 0 N : ℝ) / (q : ℝ))
      have heq : (((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) / (q : ℝ)) -
          (2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
            (apCount F (2 ^ (k + 1)) 0 N : ℝ) / (q : ℝ)) =
          -(2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
            (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ)) := by ring
      rw [heq, abs_neg] at this
      exact this
    have hd2' := hd2; rw [hcnt] at hd2'
    calc |((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) /
            (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) -
          (2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
            (apCount F (2 ^ (k + 1)) 0 N : ℝ) / (q : ℝ))|
        ≤ |((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) /
              (apSize (2 ^ (k + 1)) (2 ^ k) N : ℝ) -
            ((apCount F (2 ^ k) 0 N : ℝ) - (apCount F (2 ^ (k + 1)) 0 N : ℝ)) / (q : ℝ)| +
          |2 * ((apCount F (2 ^ k) 0 N : ℝ) / (apSize (2 ^ k) 0 N : ℝ)) -
            (apCount F (2 ^ k) 0 N : ℝ) / (q : ℝ)| := htri
      _ ≤ 1 / (q : ℝ) + 1 / (q : ℝ) := add_le_add hd2' hd0
      _ ≤ 4 / (q : ℝ) := by
          rw [show (1 : ℝ) / (q : ℝ) + 1 / (q : ℝ) = 2 / (q : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hq_pos.le
  have hfinal := hratio_err.add htarget
  simp only [zero_add, sub_add_cancel] at hfinal
  exact hfinal

/-- Even (`2i`) and odd (`2i + 1`) arithmetic progressions both share the limiting density `p`. -/
theorem tail_invariant_even_odd_ap_tendsto {c M : ℕ} {F : Set ℕ} {p : ℝ}
    (hF : EventuallyShortcutInvariantC c M F)
    (hp : Tendsto (fun N : ℕ => natDensity F N) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => apDensity F 2 0 N) atTop (𝓝 p) ∧
      Tendsto (fun N : ℕ => apDensity F 2 1 N) atTop (𝓝 p) := by
  have h0 := tail_invariant_pow2_stratum_ap_tendsto hF hp 0
  have h1 := tail_invariant_pow2_stratum_ap_tendsto hF hp 1
  exact ⟨by simpa using h1.1, by simpa using h0.2⟩

end PostTaoBridge.OddCLocalDescentAndCriticalExponentBase

/- APAF Bioinformatics | OddCLocalDescentAndCriticalExponentBase.lean | Approved | 2026-12-28 -/
