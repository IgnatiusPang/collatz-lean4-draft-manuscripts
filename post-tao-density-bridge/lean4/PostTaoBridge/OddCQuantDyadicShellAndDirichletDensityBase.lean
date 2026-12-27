/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.OddCQuantShortIntervalAndArithProgBase

/-!
# Odd-`c` Dyadic-Interval, Harmonic-Tail, & Dirichlet-Density Base (`PT #305` Base)

Exact definitions and analytic transfer inequalities supporting
`OddCQuantDyadicShellAndDirichletDensityCore` (`PT #305`):

1. `dyadicIntervalDensity`, `logWeightTail`, `dirichletWeight`, `dirichletNorm`, and
   `dirichletDensityAt`, unifying natural (`σ = 0`), power-weighted (`0 < σ < 1`),
   harmonic (`σ = 1`), and convergent (`σ > 1`) densities.
2. Exact two-shell covering of every integer dyadic interval `(N, 2N]` (`dyadicIntervalDensity ≤ 3η`).
3. Two-sided shell bounds and exact `(2^(1 - σ) - 1)` geometric cancellation yielding the
   blowup-free transfer `dirichletDensityAt E σ N ≤ 2 * 2^(-(1 - σ)(L - M)) + 4 * η`.
4. Telescoping inverse-square tail `∑_{j < m} 1 / (K + j)^2 ≤ 2 / K` (`K ≥ 2`).
5. Sharp `sparseDyadicUnion` barrier for every `σ ∈ [0, 1)`, showing logarithmic density `0`
   does not force Dirichlet density `0` at any `σ ∈ [0, 1)`.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `PT #298`, zero legacy hub imports, and zero
`maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCQuantShortIntervalAndArithProgBase

/-! ## 1. Core Definitions & Specialisations (`σ = 0`, `σ = 1`) -/

/-- Finite density of `E` on the integer dyadic interval `(N, 2N]`. -/
noncomputable def dyadicIntervalDensity (E : Set ℕ) (N : ℕ) : ℝ :=
  shortIntDensity E N N

/-- Infinite dyadic-shell harmonic tail `∑'_{j ≥ 0} ∑_{n ∈ E ∩ [2^(K+j), 2^(K+j+1))} 1 / n`. -/
noncomputable def logWeightTail (E : Set ℕ) (K : ℕ) : ℝ :=
  ∑' j : ℕ, ∑ n ∈ dyadicShell E (K + j), (1 : ℝ) / (n : ℝ)

/-- Dirichlet / power-weighted partial sum `∑_{1 ≤ n ≤ N, n ∈ E} n^(-σ)`. -/
noncomputable def dirichletWeight (E : Set ℕ) (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (N + 1), if n ∈ E then (n : ℝ) ^ (-σ) else 0

/-- Dirichlet normalisation `∑_{1 ≤ n ≤ N} n^(-σ)`. -/
noncomputable def dirichletNorm (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (N + 1), (n : ℝ) ^ (-σ)

/-- Finite Dirichlet density approximant `dirichletWeight E σ N / dirichletNorm σ N`. -/
noncomputable def dirichletDensityAt (E : Set ℕ) (σ : ℝ) (N : ℕ) : ℝ :=
  dirichletWeight E σ N / dirichletNorm σ N

lemma dirichletWeight_nonneg (E : Set ℕ) (σ : ℝ) (N : ℕ) : 0 ≤ dirichletWeight E σ N :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma dirichletNorm_nonneg (σ : ℝ) (N : ℕ) : 0 ≤ dirichletNorm σ N :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma dirichletNorm_pos (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < dirichletNorm σ N := by
  have h1 : (1 : ℝ) ≤ dirichletNorm σ N := by
    calc (1 : ℝ) = ((1 : ℕ) : ℝ) ^ (-σ) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) ^ (-σ))
          (fun _ _ => by positivity) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  linarith

lemma dirichletWeight_mono (E : Set ℕ) (σ : ℝ) {a b : ℕ} (hab : a ≤ b) :
    dirichletWeight E σ a ≤ dirichletWeight E σ b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hab 1))
    (fun _ _ _ => by split_ifs <;> positivity)

lemma dirichletNorm_mono (σ : ℝ) {a b : ℕ} (hab : a ≤ b) : dirichletNorm σ a ≤ dirichletNorm σ b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hab 1))
    (fun _ _ _ => by positivity)

lemma dirichletWeight_le_norm (E : Set ℕ) (σ : ℝ) (N : ℕ) :
    dirichletWeight E σ N ≤ dirichletNorm σ N :=
  Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; positivity]

lemma dirichletWeight_eq_logWeight (E : Set ℕ) (N : ℕ) : dirichletWeight E 1 N = logWeight E N :=
  Finset.sum_congr rfl fun _ _ => by rw [Real.rpow_neg_one, one_div]

lemma dirichletNorm_eq_logNorm (N : ℕ) : dirichletNorm 1 N = logNorm N :=
  Finset.sum_congr rfl fun _ _ => by rw [Real.rpow_neg_one, one_div]

/-- At `σ = 0`, `dirichletDensityAt` recovers `natDensity` identically. -/
theorem dirichletDensityAt_zero_eq_natDensity (E : Set ℕ) (N : ℕ) :
    dirichletDensityAt E 0 N = natDensity E N := by
  unfold dirichletDensityAt dirichletWeight dirichletNorm natDensity natCount
  simp only [neg_zero, Real.rpow_zero, Finset.sum_boole, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one]
  rw [show N + 1 - 1 = N by omega]

/-- At `σ = 1`, `dirichletDensityAt` recovers `logDensityAt` identically. -/
theorem dirichletDensityAt_one_eq_logDensityAt (E : Set ℕ) (N : ℕ) :
    dirichletDensityAt E 1 N = logDensityAt E N := by
  unfold dirichletDensityAt logDensityAt
  rw [dirichletWeight_eq_logWeight, dirichletNorm_eq_logNorm]

/-- Universal `[0, 1]` range of `dirichletDensityAt`. -/
theorem dirichletDensityAt_bounds (E : Set ℕ) (σ : ℝ) (N : ℕ) :
    0 ≤ dirichletDensityAt E σ N ∧ dirichletDensityAt E σ N ≤ 1 := by
  unfold dirichletDensityAt
  exact ⟨div_nonneg (dirichletWeight_nonneg E σ N) (dirichletNorm_nonneg σ N),
    div_le_one_of_le₀ (dirichletWeight_le_norm E σ N) (dirichletNorm_nonneg σ N)⟩

/-- Exact complement identity `dirichletDensityAt Eᶜ σ N = 1 - dirichletDensityAt E σ N`. -/
theorem dirichletDensityAt_complement (E : Set ℕ) (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dirichletDensityAt Eᶜ σ N = 1 - dirichletDensityAt E σ N := by
  have hpos : 0 < dirichletNorm σ N := dirichletNorm_pos σ hN
  unfold dirichletDensityAt
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
  unfold dirichletWeight dirichletNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : n ∈ E <;> simp [h]

/-! ## 2. Shared Dyadic Partition & Two-Shell Interval Covering -/

/-- Partition of `{1, ..., 2^K - 1}` into disjoint dyadic shells `[2^k, 2^(k+1))`. -/
lemma ico_one_two_pow_eq_dyadic_biUnion (K : ℕ) :
    Finset.Ico 1 (2 ^ K) = (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
    omega

/-- Pairwise disjointness of dyadic shells `[2^k, 2^(k+1))`. -/
lemma pairwiseDisjoint_dyadic_shells (K : ℕ) :
    (Finset.range K : Set ℕ).PairwiseDisjoint (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun n hi hj => ?_
  rw [Finset.mem_Ico] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt; omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt; omega

lemma dirichletWeight_two_pow_sub_one_eq (E : Set ℕ) (σ : ℝ) (K : ℕ) :
    dirichletWeight E σ (2 ^ K - 1) = ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) := by
  unfold dirichletWeight
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), ico_one_two_pow_eq_dyadic_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_dyadic_shells K)]
  exact Finset.sum_congr rfl fun k _ => by rw [dyadicShell, Finset.sum_filter]

lemma dirichletNorm_two_pow_sub_one_eq (σ : ℝ) (K : ℕ) :
    dirichletNorm σ (2 ^ K - 1) = ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell Set.univ k, (n : ℝ) ^ (-σ) := by
  have hEq : dirichletNorm σ (2 ^ K - 1) = dirichletWeight Set.univ σ (2 ^ K - 1) := by
    unfold dirichletNorm dirichletWeight; simp
  exact hEq.trans (dirichletWeight_two_pow_sub_one_eq Set.univ σ K)

lemma logWeight_two_pow_sub_one_eq_shells (E : Set ℕ) (K : ℕ) :
    logWeight E (2 ^ K - 1) = ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) := by
  rw [← dirichletWeight_eq_logWeight, dirichletWeight_two_pow_sub_one_eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Real.rpow_neg_one, one_div]

lemma logWeight_mono_le (E : Set ℕ) {a b : ℕ} (hab : a ≤ b) : logWeight E a ≤ logWeight E b := by
  rw [← dirichletWeight_eq_logWeight, ← dirichletWeight_eq_logWeight]; exact dirichletWeight_mono E 1 hab

lemma logNorm_mono_le {a b : ℕ} (hab : a ≤ b) : logNorm a ≤ logNorm b := by
  rw [← dirichletNorm_eq_logNorm, ← dirichletNorm_eq_logNorm]; exact dirichletNorm_mono 1 hab

/-- Every integer dyadic interval `(N, 2N]` (`N ≥ 1`) is covered by two consecutive shells. -/
theorem dyadicInterval_subset_two_shells {N : ℕ} (hN : 1 ≤ N) :
    shortIntFinset N N ⊆
      Finset.Ico (2 ^ Nat.log 2 N) (2 ^ (Nat.log 2 N + 1)) ∪
        Finset.Ico (2 ^ (Nat.log 2 N + 1)) (2 ^ (Nat.log 2 N + 2)) := by
  intro n hn
  rw [shortIntFinset, Finset.mem_Ioc] at hn
  have hlo : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hhi : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have h2N : N + N < 2 ^ (Nat.log 2 N + 2) := by
    rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega, pow_succ]; omega
  rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
  omega

/-- Direct two-shell density transfer: `dyadicIntervalDensity E N ≤ 3 * η`. -/
theorem dyadicIntervalDensity_le_two_shell_bound (E : Set ℕ) {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : 0 ≤ η)
    (hk : dyadicShellDensity E (Nat.log 2 N) ≤ η)
    (hk1 : dyadicShellDensity E (Nat.log 2 N + 1) ≤ η) :
    dyadicIntervalDensity E N ≤ 3 * η := by
  set k := Nat.log 2 N
  have hsub : (shortIntFinset N N).filter (· ∈ E) ⊆
      dyadicShell E k ∪ dyadicShell E (k + 1) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hm := dyadicInterval_subset_two_shells hN hn.1
    rw [Finset.mem_union] at hm ⊢
    exact hm.imp (fun h => Finset.mem_filter.mpr ⟨h, hn.2⟩)
      (fun h => Finset.mem_filter.mpr ⟨h, hn.2⟩)
  have hcard : shortIntCount E N N ≤ (dyadicShell E k).card + (dyadicShell E (k + 1)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hck : ((dyadicShell E k).card : ℝ) ≤ η * (2 : ℝ) ^ k :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hk
  have hck1 : ((dyadicShell E (k + 1)).card : ℝ) ≤ η * (2 : ℝ) ^ (k + 1) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp hk1
  have hpow : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold dyadicIntervalDensity shortIntDensity
  rw [div_le_iff₀ hN_pos]
  calc (shortIntCount E N N : ℝ)
      ≤ ((dyadicShell E k).card : ℝ) + ((dyadicShell E (k + 1)).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ η * (2 : ℝ) ^ k + η * (2 : ℝ) ^ (k + 1) := add_le_add hck hck1
    _ = 3 * η * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    _ ≤ 3 * η * (N : ℝ) := mul_le_mul_of_nonneg_left hpow (by linarith)

/-! ## 3. Dirichlet Shell Weights, Norm Bounds, & Blowup-Free Transfer -/

/-- Exact two-sided Dirichlet weight comparison on each dyadic shell `[2^k, 2^(k+1))`. -/
theorem dirichlet_shell_weight_bounds (E : Set ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * dyadicShellDensity E k ≤
        ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) ∧
      ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) ≤
        (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * dyadicShellDensity E k := by
  have hterm : ∀ n ∈ dyadicShell E k,
      (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ)) ≤ (n : ℝ) ^ (-σ) ∧
        (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ * (k : ℝ)) := by
    intro n hn
    rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide)) hn.1.1)
    have hlo : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn.1.1
    have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn.1.2.le
    have hpow_lo : ((2 : ℝ) ^ (k + 1)) ^ (-σ) = (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hpow_hi : ((2 : ℝ) ^ k) ^ (-σ) = (2 : ℝ) ^ (-σ * (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    exact ⟨hpow_lo ▸ Real.rpow_le_rpow_of_nonpos hn_pos hhi (by linarith),
      (Real.rpow_le_rpow_of_nonpos h2k_pos hlo (by linarith)).trans_eq hpow_hi⟩
  have hsum_lo : ((dyadicShell E k).card : ℝ) * ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ))) ≤
      ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun n hn => (hterm n hn).1
  have hsum_hi : ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) ≤
      ((dyadicShell E k).card : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun n hn => (hterm n hn).2
  have hsplit : (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) = (2 : ℝ) ^ k * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hden_lo : (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * dyadicShellDensity E k =
      ((dyadicShell E k).card : ℝ) * ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ))) := by
    unfold dyadicShellDensity; rw [hsplit]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc (2 : ℝ) ^ (-σ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-σ * (k : ℝ))) * (((dyadicShell E k).card : ℝ) / (2 : ℝ) ^ k)
        = ((2 : ℝ) ^ k / (2 : ℝ) ^ k) * (((dyadicShell E k).card : ℝ) * ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ)))) := by ring
      _ = ((dyadicShell E k).card : ℝ) * ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ * (k : ℝ))) := by
          rw [div_self hne, one_mul]
  have hden_hi : (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * dyadicShellDensity E k =
      ((dyadicShell E k).card : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
    unfold dyadicShellDensity; rw [hsplit]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc (2 : ℝ) ^ k * (2 : ℝ) ^ (-σ * (k : ℝ)) * (((dyadicShell E k).card : ℝ) / (2 : ℝ) ^ k)
        = ((2 : ℝ) ^ k / (2 : ℝ) ^ k) * (((dyadicShell E k).card : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ))) := by ring
      _ = ((dyadicShell E k).card : ℝ) * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
          rw [div_self hne, one_mul]
  exact ⟨hden_lo ▸ hsum_lo, hsum_hi.trans_eq hden_hi.symm⟩

private lemma dyadicShellDensity_univ (k : ℕ) : dyadicShellDensity Set.univ k = 1 := by
  unfold dyadicShellDensity
  have hsh : dyadicShell Set.univ k = Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
    ext x; simp [dyadicShell]
  rw [hsh, Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega,
    Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

private lemma geom_sum_two_rpow (α : ℝ) (hα : α ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ (α * (k : ℝ)) =
      ((2 : ℝ) ^ (α * (m : ℝ)) - 1) / ((2 : ℝ) ^ α - 1) := by
  have hr_ne : (2 : ℝ) ^ α ≠ 1 := by
    intro h
    have hl := congrArg Real.log h
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one] at hl
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact hα (by nlinarith)
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (α * (k : ℝ)) = ((2 : ℝ) ^ α) ^ k := fun k => by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hpow]
  rw [geom_sum_eq hr_ne]

private lemma dirichletNorm_two_pow_sub_one_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (k : ℕ) :
    dirichletNorm σ (2 ^ (k + 1) - 1) ≤
      (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ))) := by
  have h1s : 0 < 1 - σ := by linarith
  set r : ℝ := (2 : ℝ) ^ (1 - σ)
  have hr_pos : 0 < r := by positivity
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) h1s
  have hden1 : 0 < r - 1 := by linarith
  have hinv_eq : (2 : ℝ) ^ (-(1 - σ)) = r⁻¹ := Real.rpow_neg (by norm_num) (1 - σ)
  have hden2 : 0 < 1 - r⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hr_gt1]
  have hnum_eq : (2 : ℝ) ^ ((1 - σ) * ((k + 1 : ℕ) : ℝ)) = r * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
  have hrew : (2 : ℝ) ^ ((1 - σ) * ((k + 1 : ℕ) : ℝ)) / (r - 1) =
      (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ))) := by
    rw [hnum_eq, hinv_eq]
    have hmul : r * (1 - r⁻¹) = r - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hr_pos.ne']
    rw [div_eq_div_iff hden1.ne' hden2.ne', ← hmul]; ring
  calc dirichletNorm σ (2 ^ (k + 1) - 1)
      = ∑ m ∈ Finset.range (k + 1), ∑ n ∈ dyadicShell Set.univ m, (n : ℝ) ^ (-σ) :=
        dirichletNorm_two_pow_sub_one_eq σ (k + 1)
    _ ≤ ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ ((1 - σ) * (m : ℝ)) :=
        Finset.sum_le_sum fun m _ => by
          have hb := (dirichlet_shell_weight_bounds Set.univ hσ0 m).2
          rwa [dyadicShellDensity_univ, mul_one] at hb
    _ = ((2 : ℝ) ^ ((1 - σ) * ((k + 1 : ℕ) : ℝ)) - 1) / (r - 1) :=
        geom_sum_two_rpow (1 - σ) h1s.ne' (k + 1)
    _ ≤ (2 : ℝ) ^ ((1 - σ) * ((k + 1 : ℕ) : ℝ)) / (r - 1) :=
        div_le_div_of_nonneg_right (by linarith) hden1.le
    _ = (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ))) := hrew

/-- Two-sided Dirichlet normalisation bounds for `0 ≤ σ < 1`. -/
theorem dirichletNorm_bounds_sub_one {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {N : ℕ} (hN : 1 ≤ N) :
    let L := Nat.log 2 N
    (1 ≤ L → (2 : ℝ) ^ (-σ) * (∑ k ∈ Finset.range L, (2 : ℝ) ^ ((1 - σ) * (k : ℝ))) ≤
        dirichletNorm σ N) ∧
      dirichletNorm σ N ≤ (N : ℝ) ^ (1 - σ) / (1 - (2 : ℝ) ^ (-(1 - σ))) := by
  dsimp only
  have h1s : 0 < 1 - σ := by linarith
  have hpow_le : 2 ^ Nat.log 2 N - 1 ≤ N :=
    le_trans (Nat.sub_le _ 1) (Nat.pow_log_le_self 2 (by omega))
  have hN_le : N ≤ 2 ^ (Nat.log 2 N + 1) - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  constructor
  · intro _hL
    have hsum : (2 : ℝ) ^ (-σ) * (∑ k ∈ Finset.range (Nat.log 2 N), (2 : ℝ) ^ ((1 - σ) * (k : ℝ))) ≤
        dirichletNorm σ (2 ^ Nat.log 2 N - 1) := by
      rw [Finset.mul_sum, dirichletNorm_two_pow_sub_one_eq σ (Nat.log 2 N)]
      refine Finset.sum_le_sum fun k _ => ?_
      have h := (dirichlet_shell_weight_bounds Set.univ hσ0 k).1
      rwa [dyadicShellDensity_univ, mul_one] at h
    exact hsum.trans (dirichletNorm_mono σ hpow_le)
  · have h1 : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2L_le_N : (2 : ℝ) ^ ((1 - σ) * (Nat.log 2 N : ℝ)) ≤ (N : ℝ) ^ (1 - σ) := by
      calc (2 : ℝ) ^ ((1 - σ) * (Nat.log 2 N : ℝ)) = ((2 : ℝ) ^ Nat.log 2 N) ^ (1 - σ) := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
        _ ≤ (N : ℝ) ^ (1 - σ) := Real.rpow_le_rpow (by positivity) h1 h1s.le
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - σ)) := by
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -(1 - σ) < 0)]
    exact ((dirichletNorm_mono σ hN_le).trans (dirichletNorm_two_pow_sub_one_le hσ0 hσ1 (Nat.log 2 N))).trans
      (div_le_div_of_nonneg_right h2L_le_N hden_pos.le)

/-- Uniform convergent upper bound on `dirichletNorm σ N` for `σ > 1`. -/
theorem dirichletNorm_upper_super_one {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    dirichletNorm σ N ≤ 1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
  have h1s : 1 - σ < 0 := by linarith
  have h2_lt1 : (2 : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h1s
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
  have hN_le : N ≤ 2 ^ (Nat.log 2 N + 1) - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have h1 : dirichletNorm σ (2 ^ (Nat.log 2 N + 1) - 1) ≤
      ∑ k ∈ Finset.range (Nat.log 2 N + 1), (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) := by
    rw [dirichletNorm_two_pow_sub_one_eq σ (Nat.log 2 N + 1)]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := (dirichlet_shell_weight_bounds Set.univ (by linarith : 0 ≤ σ) k).2
    rwa [dyadicShellDensity_univ, mul_one] at h
  have h2 := geom_sum_two_rpow (1 - σ) h1s.ne (Nat.log 2 N + 1)
  have h3 : ((2 : ℝ) ^ ((1 - σ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) - 1) / ((2 : ℝ) ^ (1 - σ) - 1) ≤
      1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
    have hpos_p : 0 < (2 : ℝ) ^ ((1 - σ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by positivity
    rw [show (2 : ℝ) ^ (1 - σ) - 1 = -(1 - (2 : ℝ) ^ (1 - σ)) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact (dirichletNorm_mono σ hN_le).trans (h1.trans (h2.le.trans h3))

/-- **Blowup-Free Dirichlet Density Transfer (`0 ≤ σ < 1`):**
exact `(2^(1 - σ) - 1)` geometric-series cancellation removes all `(1 - σ)⁻¹` blowup. -/
theorem dirichletDensityAt_two_piece_transfer (E : Set ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {M N : ℕ} (hN : 2 ≤ N) (hM : M ≤ Nat.log 2 N) {η : ℝ} (hη : 0 ≤ η)
    (hshell : ∀ k, M ≤ k → k ≤ Nat.log 2 N → dyadicShellDensity E k ≤ η) :
    dirichletDensityAt E σ N ≤
      2 * (2 : ℝ) ^ (-(1 - σ) * ((Nat.log 2 N - M : ℕ) : ℝ)) + 4 * η := by
  set L := Nat.log 2 N
  have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by simpa using hN)
  have h1s : 0 < 1 - σ := by linarith
  have hN_le : N ≤ 2 ^ (L + 1) - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  set S_L : ℝ := ∑ k ∈ Finset.range L, (2 : ℝ) ^ ((1 - σ) * (k : ℝ))
  set S_M : ℝ := ∑ k ∈ Finset.range M, (2 : ℝ) ^ ((1 - σ) * (k : ℝ))
  set S_L1 : ℝ := ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ ((1 - σ) * (k : ℝ))
  have hSL_ge1 : 1 ≤ S_L := by
    calc (1 : ℝ) = (2 : ℝ) ^ ((1 - σ) * ((0 : ℕ) : ℝ)) := by simp
      _ ≤ S_L := Finset.single_le_sum (f := fun k : ℕ => (2 : ℝ) ^ ((1 - σ) * (k : ℝ)))
          (fun _ _ => by positivity) (Finset.mem_range.mpr hL1)
  have hden_lb : (2 : ℝ) ^ (-σ) * S_L ≤ dirichletNorm σ N :=
    (dirichletNorm_bounds_sub_one hσ0 hσ1 (by omega : 1 ≤ N)).1 hL1
  have h2sig_pos : 0 < (2 : ℝ) ^ (-σ) := by positivity
  have hden_pos : 0 < (2 : ℝ) ^ (-σ) * S_L := mul_pos h2sig_pos (by linarith)
  have hnum_ub : dirichletWeight E σ N ≤ S_M + η * S_L1 := by
    have hsplit : ∑ k ∈ Finset.range (L + 1), ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) =
        (∑ k ∈ Finset.range M, ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ)) +
          (∑ k ∈ Finset.Ico M (L + 1), ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ)) := by
      simp only [Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le M) (by omega : M ≤ L + 1)).symm
    have hhead : ∑ k ∈ Finset.range M, ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) ≤ S_M :=
      Finset.sum_le_sum fun k _ => by
        have h := (dirichlet_shell_weight_bounds E hσ0 k).2
        have hd1 : dyadicShellDensity E k ≤ 1 := by
          unfold dyadicShellDensity dyadicShell
          have hc : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ E)).card ≤ 2 ^ k :=
            (Finset.card_filter_le _ _).trans_eq (by simp [Nat.pow_succ, Nat.mul_two])
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
        exact h.trans (mul_le_of_le_one_right (by positivity) hd1)
    have htail : ∑ k ∈ Finset.Ico M (L + 1), ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) ≤ η * S_L1 := by
      calc ∑ k ∈ Finset.Ico M (L + 1), ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Finset.Ico M (L + 1), η * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) :=
            Finset.sum_le_sum fun k hk => by
              have ⟨hkM, hkL⟩ := Finset.mem_Ico.mp hk
              have hb := (dirichlet_shell_weight_bounds E hσ0 k).2
              have hd := hshell k hkM (Nat.lt_succ_iff.mp hkL)
              calc ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ)
                  ≤ (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * dyadicShellDensity E k := hb
                _ ≤ (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) * η :=
                    mul_le_mul_of_nonneg_left hd (by positivity)
                _ = η * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) := mul_comm _ _
        _ ≤ ∑ k ∈ Finset.range (L + 1), η * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
              Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ => by positivity)
        _ = η * S_L1 := (Finset.mul_sum _ _ _).symm
    calc dirichletWeight E σ N
        ≤ dirichletWeight E σ (2 ^ (L + 1) - 1) := dirichletWeight_mono E σ hN_le
      _ = ∑ k ∈ Finset.range (L + 1), ∑ n ∈ dyadicShell E k, (n : ℝ) ^ (-σ) :=
          dirichletWeight_two_pow_sub_one_eq E σ (L + 1)
      _ ≤ S_M + η * S_L1 := by rw [hsplit]; exact add_le_add hhead htail
  have hhead_ratio : S_M / ((2 : ℝ) ^ (-σ) * S_L) ≤
      2 * (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) := by
    have hSM_eq := geom_sum_two_rpow (1 - σ) h1s.ne' M
    have hSL_eq := geom_sum_two_rpow (1 - σ) h1s.ne' L
    set a : ℝ := (2 : ℝ) ^ ((1 - σ) * (M : ℝ))
    set b : ℝ := (2 : ℝ) ^ ((1 - σ) * ((L - M : ℕ) : ℝ))
    set r : ℝ := (2 : ℝ) ^ (1 - σ)
    have hr_sub_pos : 0 < r - 1 := by
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) h1s]
    have hab : (2 : ℝ) ^ ((1 - σ) * (L : ℝ)) = a * b := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' hM]
    have hb_ge1 : 1 ≤ b := Real.one_le_rpow (by norm_num) (by positivity)
    have hfrac : S_M / S_L ≤ (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) := by
      rw [show S_M = (a - 1) / (r - 1) from hSM_eq,
        show S_L = (a * b - 1) / (r - 1) by rw [← hab]; exact hSL_eq]
      have hab_pos : 0 < a * b - 1 := by
        have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
        have hL_gt : 1 < (2 : ℝ) ^ ((1 - σ) * (L : ℝ)) :=
          Real.one_lt_rpow (by norm_num) (mul_pos h1s (by exact_mod_cast hL1))
        linarith
      rw [div_div_div_cancel_right₀ hr_sub_pos.ne',
        show (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) = b⁻¹ by
          rw [show -(1 - σ) * ((L - M : ℕ) : ℝ) = -((1 - σ) * ((L - M : ℕ) : ℝ)) by ring,
            Real.rpow_neg (by norm_num)],
        div_le_iff₀ hab_pos, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < b)]
      nlinarith
    have h2s_le2 : ((2 : ℝ) ^ (-σ))⁻¹ ≤ 2 := by
      rw [Real.rpow_neg (by norm_num), inv_inv]
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1.le
    calc S_M / ((2 : ℝ) ^ (-σ) * S_L) = ((2 : ℝ) ^ (-σ))⁻¹ * (S_M / S_L) := by field_simp
      _ ≤ 2 * (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) :=
          mul_le_mul h2s_le2 hfrac (by positivity) (by norm_num)
  have htail_ratio : η * S_L1 / ((2 : ℝ) ^ (-σ) * S_L) ≤ 4 * η := by
    have hSL1_eq : S_L1 = 1 + (2 : ℝ) ^ (1 - σ) * S_L := by
      dsimp only [S_L1, S_L]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      rw [add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
    have hSL1_le : S_L1 ≤ (1 + (2 : ℝ) ^ (1 - σ)) * S_L := by
      rw [hSL1_eq]; nlinarith
    have hfac : (1 + (2 : ℝ) ^ (1 - σ)) / (2 : ℝ) ^ (-σ) ≤ 4 := by
      rw [div_le_iff₀ h2sig_pos]
      have h3 : (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have h4 : (2 : ℝ) ^ σ ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1.le
      have h5 : (2 : ℝ) ^ (1 - σ) = 2 * (2 : ℝ) ^ (-σ) := by
        conv_lhs => rw [show 1 - σ = 1 + (-σ) by ring]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have h6 : 1 ≤ 2 * (2 : ℝ) ^ (-σ) := by nlinarith
      linarith
    calc η * S_L1 / ((2 : ℝ) ^ (-σ) * S_L)
        ≤ η * ((1 + (2 : ℝ) ^ (1 - σ)) * S_L) / ((2 : ℝ) ^ (-σ) * S_L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSL1_le hη) hden_pos.le
      _ = η * ((1 + (2 : ℝ) ^ (1 - σ)) / (2 : ℝ) ^ (-σ)) := by
          have : S_L ≠ 0 := by linarith
          field_simp
      _ ≤ η * 4 := mul_le_mul_of_nonneg_left hfac hη
      _ = 4 * η := mul_comm _ _
  calc dirichletDensityAt E σ N
      ≤ (S_M + η * S_L1) / ((2 : ℝ) ^ (-σ) * S_L) :=
        div_le_div₀ (by positivity) hnum_ub hden_pos hden_lb
    _ = S_M / ((2 : ℝ) ^ (-σ) * S_L) + η * S_L1 / ((2 : ℝ) ^ (-σ) * S_L) := add_div _ _ _
    _ ≤ 2 * (2 : ℝ) ^ (-(1 - σ) * ((L - M : ℕ) : ℝ)) + 4 * η :=
        add_le_add hhead_ratio htail_ratio

/-! ## 4. Telescoping Inverse-Square Tail & `sparseDyadicUnion` `σ`-Barrier -/

/-- Telescoping tail bound `∑_{j < m} 1 / (K + j)^2 ≤ 2 / K` for all `K ≥ 2`. -/
theorem sum_inv_sq_tail_le_two_div {K m : ℕ} (hK : 2 ≤ K) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
  have htele : ∀ t : ℕ,
      ∑ j ∈ Finset.range t, (1 : ℝ) / ((K + j : ℕ) : ℝ) ^ 2 ≤
        1 / ((K - 1 : ℕ) : ℝ) - 1 / ((K + t - 1 : ℕ) : ℝ) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hp1 : (0 : ℝ) < ((K + t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K + t - 1 by omega)
      have hp2 : (0 : ℝ) < ((K + t : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + t by omega)
      have hstep : (1 : ℝ) / ((K + t : ℕ) : ℝ) ^ 2 ≤
          1 / ((K + t - 1 : ℕ) : ℝ) - 1 / ((K + t : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((K + t - 1 : ℕ) : ℝ) = ((K + t : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K + t)]; push_cast; rfl
        nlinarith [hcast]
      rw [show K + (t + 1) - 1 = K + t by omega]; linarith
  have h1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < K - 1 by omega))
      (by exact_mod_cast (show 0 < K by omega)), one_mul]
    have : K ≤ 2 * (K - 1) := by omega
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ 1 / ((K + m - 1 : ℕ) : ℝ) := by positivity
  linarith [htele m]

/-- **All-`σ` Sharpness of `sparseDyadicUnion` (`0 ≤ σ < 1`):**
generalises `DyadicShellNaturalDensity.dyadic_shell_weighted_barrier_sharpness` from `σ = 0`
(`1 / 2`) to every `σ ∈ [0, 1)`. Hence `HasLogDensityZero` does not imply
`dirichletDensityAt E σ → 0` for any `σ ∈ [0, 1)`. -/
theorem sparseDyadicUnion_dirichlet_barrier {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (j : ℕ) :
    (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ ≤
        dirichletDensityAt sparseDyadicUnion σ (2 ^ (2 ^ j + 1) - 1) ∧
      0 < (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ := by
  have h1s : 0 < 1 - σ := by linarith
  have hnum_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - σ)) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -(1 - σ) < 0)]
  refine ⟨?_, div_pos hnum_pos (by positivity)⟩
  set k := 2 ^ j
  set N := 2 ^ (k + 1) - 1
  have hN_ge1 : 1 ≤ N := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    omega
  have hshell_eq : dyadicShell sparseDyadicUnion k = Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
    ext n; simp only [dyadicShell, Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hn; exact ⟨j, hn.1, hn.2⟩
  have hwt_lb : (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) ≤
      dirichletWeight sparseDyadicUnion σ N := by
    have h1 := (dirichlet_shell_weight_bounds sparseDyadicUnion hσ0 k).1
    have hd1 : dyadicShellDensity sparseDyadicUnion k = 1 := by
      unfold dyadicShellDensity
      rw [hshell_eq, Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega,
        Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    rw [hd1, mul_one] at h1
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    calc (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ))
        ≤ ∑ n ∈ dyadicShell sparseDyadicUnion k, (n : ℝ) ^ (-σ) := h1
      _ ≤ ∑ m ∈ Finset.range (k + 1), ∑ n ∈ dyadicShell sparseDyadicUnion m, (n : ℝ) ^ (-σ) :=
          Finset.single_le_sum (f := fun m : ℕ => ∑ n ∈ dyadicShell sparseDyadicUnion m, (n : ℝ) ^ (-σ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hmem
      _ = dirichletWeight sparseDyadicUnion σ N := (dirichletWeight_two_pow_sub_one_eq _ σ (k + 1)).symm
  have hnorm_ub : dirichletNorm σ N ≤
      (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ))) :=
    dirichletNorm_two_pow_sub_one_le hσ0 hσ1 k
  have hnorm_pos : 0 < dirichletNorm σ N := dirichletNorm_pos σ hN_ge1
  unfold dirichletDensityAt
  have hcancel : (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ =
      ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ))) /
        ((2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ)))) := by
    have hp1 : (2 : ℝ) ^ ((1 - σ) * (k : ℝ)) ≠ 0 := by positivity
    have hp2 : (2 : ℝ) ^ σ ≠ 0 := by positivity
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) σ]
    field_simp [hp1, hp2, hnum_pos.ne']
  calc (1 - (2 : ℝ) ^ (-(1 - σ))) / (2 : ℝ) ^ σ
      = ((2 : ℝ) ^ (-σ) * (2 : ℝ) ^ ((1 - σ) * (k : ℝ))) /
          ((2 : ℝ) ^ ((1 - σ) * (k : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - σ)))) := hcancel
    _ ≤ dirichletWeight sparseDyadicUnion σ N / dirichletNorm σ N :=
        div_le_div₀ (dirichletWeight_nonneg _ _ _) hwt_lb hnorm_pos hnorm_ub

end PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase

/- APAF Bioinformatics | OddCQuantDyadicShellAndDirichletDensityBase.lean | Approved | 2026-12-27 -/
