/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzSynthesis.DensityAndOrbitMin
import CollatzSynthesis.FirstPassageBijection
import CollatzSynthesis.FirstPassageStabilizationMain

/-!
# `CollatzSynthesis.TaoTheorem13Harmonic`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter Topology CollatzLean CollatzAnalytic
noncomputable section
open Classical

private theorem logWeight_le_prefix_add (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (M₀ : ℕ) (himp : ∀ n, M₀ + 1 ≤ n → P n → Q n) (N : ℕ) :
    (logWeight P N : ℝ) ≤ (harmonic M₀ : ℝ) + (logWeight Q N : ℝ) := by
  have hsplit_q : logWeight P N ≤ harmonic M₀ + logWeight Q N := by
    rcases Nat.le_total N M₀ with hNM | hMN
    · have h1 : logWeight P N ≤ harmonic N := logWeight_le_harmonic P N
      have h2 : harmonic N ≤ harmonic M₀ := by
        rw [← logWeight_true N, ← logWeight_true M₀]
        unfold logWeight
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) ?_
        intro _ _ _; positivity
      have h3 : 0 ≤ logWeight Q N := logWeight_nonneg Q N
      linarith
    · have hsplit : N = M₀ + (N - M₀) := by omega
      have hsum1 :
          ∑ i ∈ Finset.range M₀, (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            harmonic M₀ := by
        rw [← logWeight_true M₀]
        unfold logWeight
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : P (i + 1)
        · simp [h]
        · simp only [h, ↓reduceIte]; positivity
      have hterm_bad : ∀ j : ℕ,
          (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
        intro j
        by_cases hp : P (M₀ + j + 1)
        · have hq : Q (M₀ + j + 1) := himp (M₀ + j + 1) (by omega) hp
          simp [hp, hq]
        · simp only [hp, ↓reduceIte]
          by_cases hq : Q (M₀ + j + 1)
          · simp only [hq, ↓reduceIte]; positivity
          · simp [hq]
      have hsum2 :
          ∑ j ∈ Finset.range (N - M₀),
              (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            logWeight Q N := by
        have h1 :
            ∑ j ∈ Finset.range (N - M₀),
                (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
              ∑ j ∈ Finset.range (N - M₀),
                (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) :=
          Finset.sum_le_sum fun j _ => hterm_bad j
        have hnn : 0 ≤ ∑ i ∈ Finset.range M₀,
            (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) := by
          refine Finset.sum_nonneg fun i _ => ?_
          by_cases h : Q (i + 1)
          · simp only [h, ↓reduceIte]; positivity
          · simp [h]
        have hQ_eq :
            (∑ i ∈ Finset.range M₀, (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)) +
              ∑ j ∈ Finset.range (N - M₀),
                (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) =
              logWeight Q N := by
          unfold logWeight
          conv_rhs => rw [hsplit, Finset.sum_range_add]
        linarith
      have hP_eq :
          logWeight P N =
            (∑ i ∈ Finset.range M₀, (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)) +
              ∑ j ∈ Finset.range (N - M₀),
                (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
        unfold logWeight
        conv_lhs => rw [hsplit, Finset.sum_range_add]
      linarith
  exact_mod_cast hsplit_q

private theorem tendsto_div_harmonic_zero_of_prefix (P : ℕ → Prop) [DecidablePred P]
    (hbd : ∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ → Prop) (_ : DecidablePred Q) (M₀ N₁ : ℕ),
      (∀ n, M₀ + 1 ≤ n → P n → Q n) ∧
      (∀ N ≥ N₁, (logWeight Q N : ℝ) ≤ (ε / 2) * (harmonic N : ℝ))) :
    Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨Q, _, M₀, N₁, himp, hN₁⟩ := hbd ε hε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonic_atTop (4 * (harmonic M₀ : ℝ) / ε))
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hharm_pos : (0 : ℝ) < (harmonic N : ℝ) := by
    exact_mod_cast harmonic_pos_of_pos hN_pos
  have hle_split := logWeight_le_prefix_add P Q M₀ himp N
  have hQ_bd : (logWeight Q N : ℝ) ≤ (ε / 2) * (harmonic N : ℝ) := hN₁ N hN1
  have hM_bd : (harmonic M₀ : ℝ) ≤ (ε / 4) * (harmonic N : ℝ) := by
    have hhm := hN₂ N hN2
    calc
      (harmonic M₀ : ℝ) = (ε / 4) * (4 * (harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ (ε / 4) * (harmonic N : ℝ) := mul_le_mul_of_nonneg_left hhm (by linarith)
  have hnum_bd : (logWeight P N : ℝ) ≤ (3 * ε / 4) * (harmonic N : ℝ) := by linarith
  have hnum_nn : 0 ≤ (logWeight P N : ℝ) := by exact_mod_cast logWeight_nonneg P N
  have hdiv_nn : 0 ≤ (logWeight P N : ℝ) / (harmonic N : ℝ) := div_nonneg hnum_nn hharm_pos.le
  have hdiv_le : (logWeight P N : ℝ) / (harmonic N : ℝ) ≤ 3 * ε / 4 :=
    (div_le_iff₀ hharm_pos).mpr hnum_bd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  linarith

private theorem tendsto_nat_floor_sub_one {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => Nat.floor (f n) - 1) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B => ?_
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf ((B + 1 : ℕ) : ℝ))
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
  have hle : ((B + 1 : ℕ) : ℝ) ≤ f n := hM n hn
  have hfl : B + 1 ≤ Nat.floor (f n) := Nat.le_floor hle
  omega

/-- Harmonic-normalized form of **Tao (2022), Theorem 1.3** for arbitrary real-valued
    `f : ℕ → ℝ` with `f(N) → +∞`: exceptions to `Col_min(N) < f(N)` have logarithmic density `0`. -/
theorem tao_theorem_1_3_harmonic (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ => (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0) := by
  apply tendsto_div_harmonic_zero_of_prefix
  intro ε hε
  let g : ℕ → ℕ := fun n => Nat.floor (f n) - 1
  have hg : Filter.Tendsto g Filter.atTop Filter.atTop := tendsto_nat_floor_sub_one hf
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (2 : ℝ))
  obtain ⟨N₁, hN₁⟩ := tao_almost_bounded_orbits g hg (ε / 2) (by linarith)
  refine ⟨fun n => ¬ ∃ k, iterCollatz k n ≤ g n, inferInstance, M₀, N₁, ?_, hN₁⟩
  intro n hn hp ⟨k, hk⟩
  apply hp
  rw [collatzMin_lt_real_iff]
  refine ⟨k, ?_⟩
  have hf2 : (2 : ℝ) ≤ f n := hM₀ n (by omega)
  have hfl2 : 2 ≤ Nat.floor (f n) := Nat.le_floor hf2
  have hk_real : (iterCollatz k n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hk
  have hg_real : (g n : ℝ) + 1 = (Nat.floor (f n) : ℝ) := by
    dsimp [g]
    have hcast : Nat.floor (f n) - 1 + 1 = Nat.floor (f n) := by omega
    exact_mod_cast hcast
  have hfl_le : (Nat.floor (f n) : ℝ) ≤ f n := Nat.floor_le (by linarith)
  linarith

/-- **Tao (2022), Lemma 2.1 (forward affine identity):**
    `2 ^ sumSyracuseVal m n * iterSyracuse m n = 3^m * n + S_m(a)`. -/
theorem tao_lemma_2_1_forward (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n =
      3 ^ m * n + syracIterScaledNat (sumSyracuseVal m n) (syracuseValTuple m n).reverse :=
  forward_syracuse_scaled_eq m n

end
end CollatzSynthesis

/- APAF Bioinformatics | TaoTheorem13Harmonic.lean | Approved | 2026-12-07 -/
