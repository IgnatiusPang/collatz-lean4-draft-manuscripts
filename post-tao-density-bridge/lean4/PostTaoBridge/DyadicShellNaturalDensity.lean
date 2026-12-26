/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dyadic-Shell Obstruction Bridging Logarithmic Density (Tao 2022) to Natural Density (`B01`)

Formalises the exact analytic bridge and sharp counterexample separating Tao's logarithmic density
zero (`logDensityAt E N → 0`) from natural density zero (`natDensity E N → 0`) via dyadic shells
`dyadicShell E k = E ∩ [2^k, 2^(k+1))`:

1. **`dyadic_shell_logWeight_bounds`:**
   On every dyadic shell `[2^k, 2^(k+1))`, harmonic mass satisfies
   `dyadicShellDensity E k / 2 ≤ logWeight_shell E k ≤ dyadicShellDensity E k`, and
   `K / 2 ≤ logNorm (2^K - 1) ≤ K`.
2. **`logDensity_zero_implies_cesaro_dyadic_shell_zero`:**
   `HasLogDensityZero E` forces the Cesàro average `(1 / K) ∑_{k < K} dyadicShellDensity E k → 0`.
3. **`dyadic_shell_decay_implies_natural_density_zero`:**
   Conversely, uniform dyadic-shell decay `dyadicShellDensity E k → 0` implies full
   **natural density** `HasNaturalDensityZero E` (`natCount E N / N → 0`).
4. **`dyadic_shell_weighted_barrier_sharpness`:**
   The sparse dyadic-shell union `sparseDyadicUnion = ⋃ j, [2^(2^j), 2^(2^j + 1))`
   satisfies `HasLogDensityZero sparseDyadicUnion` yet fails `HasNaturalDensityZero`
   (`natDensity ≥ 1/2` infinitely often), proving dyadic-shell decay is a sharp necessary and
   sufficient upgrade from logarithmic density to natural density.
5. **`tao_interface_collatz_orbit_natural_density_criterion`:**
   Standalone Syracuse / Collatz-shortcut orbit infimum interface `collatzOrbitMin` showing
   that dyadic-shell decay of `collatzExceptionalSet f` upgrades almost-all trajectories from
   logarithmic density to full natural density `1`.
-/

namespace PostTaoBridge.DyadicShellNaturalDensity

open scoped BigOperators Classical

/-! ## 1. Harmonic Weights, Natural Density, & Dyadic Shells -/

/-- Harmonic partial sum `∑_{1 ≤ n ≤ N, n ∈ E} 1 / n`. -/
noncomputable def logWeight (E : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (N + 1), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0

/-- Full harmonic normalisation `H_N = ∑_{1 ≤ n ≤ N} 1 / n`. -/
noncomputable def logNorm (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ)

/-- Finite logarithmic density approximant `logWeight E N / logNorm N`. -/
noncomputable def logDensityAt (E : Set ℕ) (N : ℕ) : ℝ :=
  logWeight E N / logNorm N

/-- Natural counting function `|E ∩ {1, ..., N}|`. -/
noncomputable def natCount (E : Set ℕ) (N : ℕ) : ℕ :=
  ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card

/-- Natural density approximant `|E ∩ {1, ..., N}| / N`. -/
noncomputable def natDensity (E : Set ℕ) (N : ℕ) : ℝ :=
  (natCount E N : ℝ) / (N : ℝ)

/-- Dyadic shell `E ∩ [2^k, 2^(k+1))`. -/
noncomputable def dyadicShell (E : Set ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ E)

/-- Shell density `|E ∩ [2^k, 2^(k+1))| / 2^k ∈ [0, 1]`. -/
noncomputable def dyadicShellDensity (E : Set ℕ) (k : ℕ) : ℝ :=
  ((dyadicShell E k).card : ℝ) / (2 : ℝ) ^ k

/-- Logarithmic density zero (`logDensityAt E N → 0`). -/
def HasLogDensityZero (E : Set ℕ) : Prop :=
  Filter.Tendsto (fun N : ℕ => logDensityAt E N) Filter.atTop (nhds 0)

/-- Natural density zero (`natDensity E N → 0`). -/
def HasNaturalDensityZero (E : Set ℕ) : Prop :=
  Filter.Tendsto (fun N : ℕ => natDensity E N) Filter.atTop (nhds 0)

/-- Uniform dyadic-shell decay (`dyadicShellDensity E k → 0`). -/
def HasDyadicShellDecay (E : Set ℕ) : Prop :=
  Filter.Tendsto (fun k : ℕ => dyadicShellDensity E k) Filter.atTop (nhds 0)

/-- Sparse dyadic shell family `⋃ j, [2^(2^j), 2^(2^j + 1))`. -/
def sparseDyadicUnion : Set ℕ :=
  {n : ℕ | ∃ j : ℕ, 2 ^ (2 ^ j) ≤ n ∧ n < 2 ^ (2 ^ j + 1)}

/-- Standard Collatz shortcut map `n / 2` (even) or `(3n + 1) / 2` (odd). -/
def collatzShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Infimum value attained along the forward `collatzShortcut` orbit of `n`. -/
noncomputable def collatzOrbitMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = m}

/-- Exceptional set of positive integers whose Collatz orbit infimum exceeds `f n`. -/
def collatzExceptionalSet (f : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ)}

/-! ## 2. Dyadic Shell Harmonic Bounds & Partitioning -/

private lemma shell_sum_eq_filter (E : Set ℕ) (k : ℕ) :
    (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0) =
      ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) := by
  unfold dyadicShell
  rw [Finset.sum_filter]

private lemma ico_one_two_pow_eq_biUnion (K : ℕ) :
    Finset.Ico 1 (2 ^ K) = (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
    omega

private lemma pairwiseDisjoint_dyadic_icos (K : ℕ) :
    (Finset.range K : Set ℕ).PairwiseDisjoint (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr ?_
  intro n hi hj
  rw [Finset.mem_Ico] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
    omega

private lemma logWeight_two_pow_sub_one_eq (E : Set ℕ) {K : ℕ} (_hK : 1 ≤ K) :
    logWeight E (2 ^ K - 1) = ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) := by
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
  have hsub : 2 ^ K - 1 + 1 = 2 ^ K := Nat.sub_add_cancel hpos
  unfold logWeight
  rw [hsub, ico_one_two_pow_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_dyadic_icos K)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact shell_sum_eq_filter E k

private lemma dyadicShell_univ_eq (m : ℕ) :
    dyadicShell Set.univ m = Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
  unfold dyadicShell
  ext x
  simp

/-- **Two-Sided Harmonic Comparison on Dyadic Shells:**
on `[2^k, 2^(k+1))`, shell harmonic weight lies in `[d_k / 2, d_k]`, and `H_{2^K - 1} ∈ [K / 2, K]`. -/
theorem dyadic_shell_logWeight_bounds (E : Set ℕ) (k K : ℕ) :
    (dyadicShellDensity E k / 2 ≤ ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) ∧
      ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) ≤ dyadicShellDensity E k) ∧
    ((1 ≤ K → (K : ℝ) / 2 ≤ logNorm (2 ^ K - 1)) ∧
      (1 ≤ K → logNorm (2 ^ K - 1) ≤ (K : ℝ))) := by
  have hterm : ∀ n ∈ dyadicShell E k,
      (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) / (n : ℝ) ∧
      (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
    intro n hn
    rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide)) hn.1.1)
    have hlo : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn.1.1
    have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn.1.2.le
    exact ⟨one_div_le_one_div_of_le hn0 hhi, one_div_le_one_div_of_le (by positivity) hlo⟩
  have hsum_lo : ((dyadicShell E k).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
      ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun n hn => (hterm n hn).1
  have hsum_hi : (∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ)) ≤
      ((dyadicShell E k).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun n hn => (hterm n hn).2
  have hden_lo : dyadicShellDensity E k / 2 =
      ((dyadicShell E k).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    unfold dyadicShellDensity
    rw [pow_succ]
    ring
  have hden_hi : dyadicShellDensity E k =
      ((dyadicShell E k).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
    unfold dyadicShellDensity
    ring
  refine ⟨⟨hden_lo ▸ hsum_lo, hsum_hi.trans_eq hden_hi.symm⟩, ?_⟩
  have huniv_lo : ∀ m : ℕ, (1 : ℝ) / 2 ≤ ∑ n ∈ dyadicShell Set.univ m, (1 : ℝ) / (n : ℝ) := by
    intro m
    rw [dyadicShell_univ_eq m]
    have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
      simp [Nat.pow_succ, Nat.mul_two]
    have hm_term : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ m) (2 ^ (m + 1)),
        (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (1 : ℝ) / (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide)) hn.1)
      exact one_div_le_one_div_of_le hn0 (by exact_mod_cast hn.2.le)
    have hs := Finset.sum_le_sum hm_term
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat] at hs
    have hlo_eq : (2 : ℝ) ^ m * ((1 : ℝ) / (2 : ℝ) ^ (m + 1)) = 1 / 2 := by
      rw [pow_succ]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    exact hlo_eq ▸ hs
  have huniv_hi : ∀ m : ℕ, (∑ n ∈ dyadicShell Set.univ m, (1 : ℝ) / (n : ℝ)) ≤ 1 := by
    intro m
    rw [dyadicShell_univ_eq m]
    have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
      simp [Nat.pow_succ, Nat.mul_two]
    have hm_term : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ m := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn.1)
    have hs := Finset.sum_le_sum hm_term
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat] at hs
    have h1 : (2 : ℝ) ^ m * ((1 : ℝ) / (2 : ℝ) ^ m) = 1 := mul_one_div_cancel (by positivity)
    exact hs.trans_eq h1
  have hnorm_eq : ∀ hK : 1 ≤ K,
      logNorm (2 ^ K - 1) = ∑ m ∈ Finset.range K, ∑ n ∈ dyadicShell Set.univ m, (1 : ℝ) / (n : ℝ) := by
    intro hK
    have hw := logWeight_two_pow_sub_one_eq Set.univ hK
    have hln : logNorm (2 ^ K - 1) = logWeight Set.univ (2 ^ K - 1) := by
      unfold logNorm logWeight
      refine Finset.sum_congr rfl fun n _ => ?_
      simp
    exact hln.trans hw
  constructor
  · intro hK
    rw [hnorm_eq hK]
    have hs := Finset.sum_le_sum fun m (_ : m ∈ Finset.range K) => huniv_lo m
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hs
  · intro hK
    rw [hnorm_eq hK]
    have hs := Finset.sum_le_sum fun m (_ : m ∈ Finset.range K) => huniv_hi m
    simpa [Finset.sum_const, nsmul_eq_mul] using hs

/-! ## 3. Logarithmic Density Zero -> Cesàro Dyadic-Shell Decay -/

/-- **Cesàro Dyadic-Shell Decay under Logarithmic Density Zero:**
for `1 ≤ K`, `(∑ k < K, dyadicShellDensity E k) / K ≤ 2 * logDensityAt E (2^K - 1)`.
Hence `HasLogDensityZero E` forces the Cesàro average of dyadic-shell densities to tend to `0`. -/
theorem logDensity_zero_implies_cesaro_dyadic_shell_zero (E : Set ℕ)
    (hlog : HasLogDensityZero E) :
    Filter.Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, dyadicShellDensity E k) / (K : ℝ))
      Filter.atTop (nhds 0) := by
  have hbd : ∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, dyadicShellDensity E k) / (K : ℝ) ≤
        2 * logDensityAt E (2 ^ K - 1) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hsum_lo : (1 / 2 : ℝ) * (∑ k ∈ Finset.range K, dyadicShellDensity E k) ≤
        logWeight E (2 ^ K - 1) := by
      rw [logWeight_two_pow_sub_one_eq E hK, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := (dyadic_shell_logWeight_bounds E k K).1.1
      linarith
    have hnorm_pos : 0 < logNorm (2 ^ K - 1) := by
      have hn := (dyadic_shell_logWeight_bounds E 0 K).2.1 hK
      linarith
    have hnorm_hi : logNorm (2 ^ K - 1) ≤ (K : ℝ) := (dyadic_shell_logWeight_bounds E 0 K).2.2 hK
    have hdiv : logWeight E (2 ^ K - 1) / (K : ℝ) ≤ logDensityAt E (2 ^ K - 1) := by
      unfold logDensityAt
      exact div_le_div_of_nonneg_left
        (by unfold logWeight; exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity)
        hnorm_pos hnorm_hi
    have hmul : (∑ k ∈ Finset.range K, dyadicShellDensity E k) / (K : ℝ) ≤
        2 * (logWeight E (2 ^ K - 1) / (K : ℝ)) := by
      rw [div_le_iff₀ hKpos]
      have : 2 * (logWeight E (2 ^ K - 1) / (K : ℝ)) * (K : ℝ) = 2 * logWeight E (2 ^ K - 1) := by
        field_simp
      rw [this]
      linarith
    exact hmul.trans (by linarith)
  have hpow_tend : Filter.Tendsto (fun K : ℕ => 2 ^ K - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun K hK => ?_⟩
    have h1 : b + 1 ≤ 2 ^ (b + 1) := by
      induction b with
      | zero => decide
      | succ b ih =>
        have : 2 ^ (b + 2) = 2 ^ (b + 1) + 2 ^ (b + 1) := by rw [pow_succ, mul_two]
        have hp : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by decide)
        omega
    have h2 : 2 ^ (b + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
    omega
  have hrhs_tend : Filter.Tendsto (fun K : ℕ => 2 * logDensityAt E (2 ^ K - 1))
      Filter.atTop (nhds 0) := by
    have hc := hlog.comp hpow_tend
    simpa using hc.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend ?_ ?_
  · refine Filter.Eventually.of_forall fun K => ?_
    exact div_nonneg (Finset.sum_nonneg fun k _ => by unfold dyadicShellDensity; positivity)
      (Nat.cast_nonneg K)
  · rw [Filter.eventually_atTop]
    exact ⟨1, hbd⟩

/-! ## 4. Uniform Dyadic-Shell Decay -> Natural Density Zero -/

private lemma natCount_le_sum_dyadicShell (E : Set ℕ) {N K : ℕ} (hN : N < 2 ^ K) :
    natCount E N ≤ ∑ k ∈ Finset.range K, (dyadicShell E k).card := by
  have hsub : (Finset.Ico 1 (N + 1)).filter (· ∈ E) ⊆
      (Finset.range K).biUnion (dyadicShell E) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hn2 : n < 2 ^ K := by omega
    have hmem : n ∈ Finset.Ico 1 (2 ^ K) := Finset.mem_Ico.mpr ⟨hn.1.1, hn2⟩
    rw [ico_one_two_pow_eq_biUnion, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨k, hk, hnk⟩
    rw [Finset.mem_biUnion]
    exact ⟨k, hk, Finset.mem_filter.mpr ⟨hnk, hn.2⟩⟩
  unfold natCount
  calc
    ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card
        ≤ ((Finset.range K).biUnion (dyadicShell E)).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range K, (dyadicShell E k).card := Finset.card_biUnion_le

/-- Geometric series identity `∑ k ∈ Finset.range m, (2 : ℝ)^k = 2^m - 1`. -/
lemma sum_two_pow_range (m : ℕ) : (∑ k ∈ Finset.range m, (2 : ℝ) ^ k) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma dyadic_shell_tail_geometric_sum (E : Set ℕ) {k₀ M : ℕ} {η : ℝ}
    (hk₀ : k₀ ≤ M) (hη : 0 ≤ η)
    (hdecay : ∀ k, k₀ ≤ k → dyadicShellDensity E k ≤ η) :
    ((∑ k ∈ Finset.range M, (dyadicShell E k).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k₀ + η * (2 : ℝ) ^ M := by
  have hsplit : ∑ k ∈ Finset.range M, ((dyadicShell E k).card : ℝ) =
      (∑ k ∈ Finset.range k₀, ((dyadicShell E k).card : ℝ)) +
      (∑ k ∈ Finset.Ico k₀ M, ((dyadicShell E k).card : ℝ)) := by
    have h1 := Finset.sum_range_add_sum_Ico (fun k => ((dyadicShell E k).card : ℝ)) hk₀
    exact h1.symm
  have hhead : (∑ k ∈ Finset.range k₀, ((dyadicShell E k).card : ℝ)) ≤ (2 : ℝ) ^ k₀ := by
    have hcard : ∀ k, ((dyadicShell E k).card : ℝ) ≤ (2 : ℝ) ^ k := by
      intro k
      have hc : (dyadicShell E k).card ≤ 2 ^ k := by
        calc
          (dyadicShell E k).card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
            Finset.card_filter_le _ _
          _ = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast hc
    calc
      (∑ k ∈ Finset.range k₀, ((dyadicShell E k).card : ℝ))
          ≤ ∑ k ∈ Finset.range k₀, (2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hcard k
      _ = (2 : ℝ) ^ k₀ - 1 := sum_two_pow_range k₀
      _ ≤ (2 : ℝ) ^ k₀ := by linarith
  have htail : (∑ k ∈ Finset.Ico k₀ M, ((dyadicShell E k).card : ℝ)) ≤ η * (2 : ℝ) ^ M := by
    have hterm : ∀ k ∈ Finset.Ico k₀ M, ((dyadicShell E k).card : ℝ) ≤ η * (2 : ℝ) ^ k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_bd := hdecay k hk.1
      unfold dyadicShellDensity at hk_bd
      exact (div_le_iff₀ (by positivity)).mp hk_bd
    have hsub : Finset.Ico k₀ M ⊆ Finset.range M := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact Finset.mem_range.mpr hk.2
    calc
      (∑ k ∈ Finset.Ico k₀ M, ((dyadicShell E k).card : ℝ))
          ≤ ∑ k ∈ Finset.Ico k₀ M, η * (2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range M, η * (2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg hη (by positivity)
      _ = η * ∑ k ∈ Finset.range M, (2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ = η * ((2 : ℝ) ^ M - 1) := by rw [sum_two_pow_range M]
      _ ≤ η * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_left (by linarith) hη
  have hcast : ((∑ k ∈ Finset.range M, (dyadicShell E k).card : ℕ) : ℝ) =
      ∑ k ∈ Finset.range M, ((dyadicShell E k).card : ℝ) := by
    push_cast; rfl
  linarith [hcast, hsplit, hhead, htail]

/-- **Dyadic-Shell Decay Upgrades to Full Natural Density Zero:**
if `dyadicShellDensity E k → 0`, then `natDensity E N → 0` as `N → ∞`. -/
theorem dyadic_shell_decay_implies_natural_density_zero (E : Set ℕ)
    (hdecay : HasDyadicShellDecay E) : HasNaturalDensityZero E := by
  rw [HasNaturalDensityZero, Metric.tendsto_atTop]
  intro ε hε
  rw [HasDyadicShellDecay, Metric.tendsto_atTop] at hdecay
  obtain ⟨k₀, hk₀⟩ := hdecay (ε / 4) (by linarith)
  have hdecay_le : ∀ k, k₀ ≤ k → dyadicShellDensity E k ≤ ε / 4 := by
    intro k hk
    have hdist := hk₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold dyadicShellDensity; positivity)] at hdist
    exact hdist.le
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 : ℝ) ^ (k₀ + 1) / ε)
  refine ⟨max (2 ^ k₀) (N₁ + 1), fun N hN => ?_⟩
  have hN_ge_pow : 2 ^ k₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt_N1 : N₁ < N := lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_trans (le_max_right _ _) hN)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN_ge_pow
  let K := Nat.log 2 N
  have hK_ge : k₀ ≤ K := (Nat.le_log_iff_pow_le (by decide) hN_pos.ne').mpr hN_ge_pow
  have hN_lt_pow : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hpow_le_N : 2 ^ K ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hcount : natCount E N ≤ ∑ k ∈ Finset.range (K + 1), (dyadicShell E k).card :=
    natCount_le_sum_dyadicShell E hN_lt_pow
  have hsum_real := dyadic_shell_tail_geometric_sum E (Nat.le_trans hK_ge (Nat.le_succ K))
    (by linarith : 0 ≤ ε / 4) hdecay_le
  have hbound_num : (natCount E N : ℝ) ≤ (2 : ℝ) ^ k₀ + (ε / 4) * (2 : ℝ) ^ (K + 1) :=
    le_trans (by exact_mod_cast hcount) hsum_real
  have h2K1_le_2N : (2 : ℝ) ^ (K + 1) ≤ 2 * (N : ℝ) := by
    rw [pow_succ, mul_comm _ (2 : ℝ)]
    have hK_R : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast hpow_le_N
    linarith
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hbound_div : natDensity E N ≤ (2 : ℝ) ^ k₀ / (N : ℝ) + ε / 2 := by
    unfold natDensity
    rw [div_le_iff₀ hN_posR]
    calc
      (natCount E N : ℝ) ≤ (2 : ℝ) ^ k₀ + (ε / 4) * (2 : ℝ) ^ (K + 1) := hbound_num
      _ ≤ (2 : ℝ) ^ k₀ + (ε / 4) * (2 * (N : ℝ)) := by nlinarith
      _ = ((2 : ℝ) ^ k₀ / (N : ℝ) + ε / 2) * (N : ℝ) := by field_simp; ring
  have hhead_lt : (2 : ℝ) ^ k₀ / (N : ℝ) < ε / 2 := by
    have hlt1 : (2 : ℝ) ^ (k₀ + 1) / ε < (N : ℝ) := lt_trans hN₁ (by exact_mod_cast hN_gt_N1)
    rw [div_lt_iff₀ hN_posR]
    have hmul : (2 : ℝ) ^ (k₀ + 1) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt1
    rw [pow_succ] at hmul
    linarith
  have hnn : 0 ≤ natDensity E N := by unfold natDensity; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-! ## 5. Sharpness Barrier: Log-Density Zero Does NOT Imply Natural Density Zero -/

private lemma nat_log_pow_two_sub_one (j : ℕ) : 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ j + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ, Nat.mul_two]
  omega

private lemma mem_sparseDyadicUnion_of_pow (j n : ℕ)
    (hlo : 2 ^ (2 ^ j) ≤ n) (hhi : n < 2 ^ (2 ^ j + 1)) : n ∈ sparseDyadicUnion :=
  ⟨j, hlo, hhi⟩

private lemma dyadicShell_sparseDyadicUnion_empty_of_ne (k : ℕ)
    (hne : ∀ j : ℕ, k ≠ 2 ^ j) : dyadicShell sparseDyadicUnion k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn.2 with ⟨j, hjlo, hjhi⟩
  rcases Nat.lt_or_gt_of_ne (hne j) with hlt | hlt
  · have : 2 ^ (k + 1) ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have : 2 ^ (2 ^ j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt
    omega

private lemma logWeight_sparseDyadicUnion_le (K : ℕ) :
    logWeight sparseDyadicUnion (2 ^ K - 1) ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · unfold logWeight; simp
  · rw [logWeight_two_pow_sub_one_eq sparseDyadicUnion hK]
    have hsplit : ∀ k ∈ Finset.range K,
        (∑ n ∈ dyadicShell sparseDyadicUnion k, (1 : ℝ) / (n : ℝ)) ≤
          if ∃ j ≤ Nat.log 2 K, k = 2 ^ j then 1 else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hex : ∃ j : ℕ, k = 2 ^ j
      · rcases hex with ⟨j, rfl⟩
        have hj_le : j ≤ Nat.log 2 K := by
          have hk2 : 2 ^ j < K := hk
          by_contra hnot
          have hgt : Nat.log 2 K + 1 ≤ j := Nat.lt_of_not_le hnot
          have hpow : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by decide) K
          have hpow2 : 2 ^ (Nat.log 2 K + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
          omega
        split_ifs with hcond
        · exact (dyadic_shell_logWeight_bounds sparseDyadicUnion (2 ^ j) K).1.2.trans (by
            unfold dyadicShellDensity
            have hcard : (dyadicShell sparseDyadicUnion (2 ^ j)).card ≤ 2 ^ (2 ^ j) := by
              calc
                (dyadicShell sparseDyadicUnion (2 ^ j)).card
                    ≤ (Finset.Ico (2 ^ (2 ^ j)) (2 ^ (2 ^ j + 1))).card := Finset.card_filter_le _ _
                _ = 2 ^ (2 ^ j) := by simp [Nat.pow_succ, Nat.mul_two]
            rw [div_le_one (by positivity)]
            exact_mod_cast hcard)
        · exfalso; exact hcond ⟨j, hj_le, rfl⟩
      · push Not at hex
        have hempty := dyadicShell_sparseDyadicUnion_empty_of_ne k hex
        rw [hempty, Finset.sum_empty]
        split_ifs <;> norm_num
    have hsum1 := Finset.sum_le_sum hsplit
    have hsum2 : (∑ k ∈ Finset.range K, if ∃ j ≤ Nat.log 2 K, k = 2 ^ j then (1 : ℝ) else 0) ≤
        ((Finset.range (Nat.log 2 K + 1)).image (2 ^ ·)).card := by
      have himg : (Finset.range K).filter (fun k => ∃ j ≤ Nat.log 2 K, k = 2 ^ j) ⊆
          (Finset.range (Nat.log 2 K + 1)).image (2 ^ ·) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rcases hk.2 with ⟨j, hj, rfl⟩
        rw [Finset.mem_image]
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hsum_eq : (∑ k ∈ Finset.range K, if ∃ j ≤ Nat.log 2 K, k = 2 ^ j then (1 : ℝ) else 0) =
          (((Finset.range K).filter (fun k => ∃ j ≤ Nat.log 2 K, k = 2 ^ j)).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hsum_eq]
      exact_mod_cast Finset.card_le_card himg
    have hcard_le : ((Finset.range (Nat.log 2 K + 1)).image (2 ^ ·)).card ≤ Nat.log 2 K + 1 :=
      (Finset.card_image_le).trans (by simp)
    exact hsum1.trans (hsum2.trans (by exact_mod_cast hcard_le))

private lemma logWeight_mono (E : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    logWeight E a ≤ logWeight E b := by
  unfold logWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hab 1)) ?_
  intro n _ _
  split_ifs <;> positivity

private lemma logNorm_mono {a b : ℕ} (hab : a ≤ b) : logNorm a ≤ logNorm b := by
  unfold logNorm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hab 1))
    fun n _ _ => by positivity

private lemma nat_log_two_le_two_pow_half (t : ℕ) : Nat.log 2 (2 ^ t) = t :=
  Nat.log_pow (by decide) t

private lemma nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ, Nat.mul_two]
    omega

private lemma nat_sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have hstep : 2 * s + 1 ≤ s * s := by nlinarith
    have hmul : (s + 1) * (s + 1) ≤ 2 * (s * s) := by linarith
    calc
      (s + 1) * (s + 1) ≤ 2 * (s * s) := hmul
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 1) := by rw [pow_succ, mul_comm _ 2]

/-- **Sharp Dyadic-Shell Barrier Separating Tao Logarithmic Density from Natural Density:**
`sparseDyadicUnion = ⋃ j, [2^(2^j), 2^(2^j + 1))` has logarithmic density `0`, yet its natural
density along `N_j = 2^(2^j + 1) - 1` stays bounded below by `1 / 2`. -/
theorem dyadic_shell_weighted_barrier_sharpness :
    HasLogDensityZero sparseDyadicUnion ∧
    (∀ j : ℕ, (1 / 2 : ℝ) ≤ natDensity sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1)) ∧
    ¬ HasNaturalDensityZero sparseDyadicUnion := by
  have hnat_lb : ∀ j : ℕ, (1 / 2 : ℝ) ≤ natDensity sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) := by
    intro j
    let m := 2 ^ (2 ^ j)
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
    have hN_eq : 2 ^ (2 ^ j + 1) - 1 = 2 * m - 1 := by
      dsimp [m]; rw [pow_succ, mul_comm _ 2]
    have hsub : Finset.Ico m (2 * m) ⊆
        (Finset.Ico 1 (2 ^ (2 ^ j + 1) - 1 + 1)).filter (· ∈ sparseDyadicUnion) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_Ico]
      have h2m_eq : 2 ^ (2 ^ j + 1) - 1 + 1 = 2 * m := by omega
      have hhi_n : n < 2 ^ (2 ^ j + 1) := by
        dsimp [m] at hn
        rw [pow_succ, mul_comm _ 2]
        exact hn.2
      rw [h2m_eq]
      exact ⟨⟨le_trans hm_pos hn.1, hn.2⟩,
        mem_sparseDyadicUnion_of_pow j n hn.1 hhi_n⟩
    have hcard : m ≤ natCount sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) := by
      unfold natCount
      calc
        m = (Finset.Ico m (2 * m)).card := by simp [Nat.two_mul]
        _ ≤ ((Finset.Ico 1 (2 ^ (2 ^ j + 1) - 1 + 1)).filter (· ∈ sparseDyadicUnion)).card :=
          Finset.card_le_card hsub
    have hN_pos : 0 < 2 ^ (2 ^ j + 1) - 1 := by omega
    have hden_le : ((2 ^ (2 ^ j + 1) - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hleN : 2 ^ (2 ^ j + 1) - 1 ≤ 2 * m := by omega
      exact_mod_cast hleN
    unfold natDensity
    rw [le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have hm_real : (m : ℝ) ≤ (natCount sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hlog_zero : HasLogDensityZero sparseDyadicUnion := by
    rw [HasLogDensityZero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := exists_nat_gt (6 / ε)
    let t := max t₀ 4
    let K₀ := 2 ^ t
    refine ⟨2 ^ K₀, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    let K := Nat.log 2 N
    have hK_ge_K₀ : K₀ ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN_pos.ne').mpr hN
    have hK_ge_1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by decide)) hK_ge_K₀
    have hpow_le_N : 2 ^ K - 1 ≤ N := le_trans (Nat.sub_le _ 1) (Nat.pow_log_le_self 2 hN_pos.ne')
    have hN_lt_pow : N ≤ 2 ^ (K + 1) - 1 := by
      have hltK : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      exact Nat.le_sub_one_of_lt hltK
    have hwt_hi : logWeight sparseDyadicUnion N ≤ ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) :=
      (logWeight_mono sparseDyadicUnion hN_lt_pow).trans (logWeight_sparseDyadicUnion_le (K + 1))
    have hnorm_lo : (K : ℝ) / 2 ≤ logNorm N :=
      ((dyadic_shell_logWeight_bounds sparseDyadicUnion 0 K).2.1 hK_ge_1).trans
        (logNorm_mono hpow_le_N)
    have hnorm_pos : 0 < logNorm N := lt_of_lt_of_le (by positivity) hnorm_lo
    let s := Nat.log 2 K
    have hK_ne : K ≠ 0 := by omega
    have hs_ge_t : t ≤ s := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_ne).mpr hK_ge_K₀
    have hs_ge_4 : 4 ≤ s := le_trans (le_max_right _ _) hs_ge_t
    have h2s_le_K : 2 ^ s ≤ K := Nat.pow_log_le_self 2 hK_ne
    have hlogK1_le : Nat.log 2 (K + 1) ≤ s + 1 := by
      have hK_lt : K < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) K
      by_cases heq : K + 1 = 2 ^ (s + 1)
      · rw [heq, nat_log_two_le_two_pow_half]
      · have hlt : K + 1 < 2 ^ (s + 1) := by omega
        exact Nat.le_succ_of_le (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt))
    have hnum_le : ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 2 := by
      have : Nat.log 2 (K + 1) + 1 ≤ s + 2 := by omega
      exact_mod_cast this
    have hratio : logDensityAt sparseDyadicUnion N ≤ 2 * ((s : ℝ) + 2) / (K : ℝ) := by
      unfold logDensityAt
      calc
        logWeight sparseDyadicUnion N / logNorm N
            ≤ ((s : ℝ) + 2) / ((K : ℝ) / 2) :=
          div_le_div₀ (by positivity) (hwt_hi.trans hnum_le) (by positivity) hnorm_lo
        _ = 2 * ((s : ℝ) + 2) / (K : ℝ) := by ring
    have hs2_le_3s : s + 2 ≤ 3 * s := by omega
    have hK_ge_2pow : 2 ^ s ≤ K := h2s_le_K
    have hpow_div : (2 : ℝ) ^ s = (2 : ℝ) * (2 : ℝ) ^ (s - 1) := by
      rcases s with _ | s
      · omega
      · rw [Nat.succ_sub_one, pow_succ, mul_comm _ 2]
    have hs_real : 0 < (s : ℝ) := by positivity
    have ht_real : 0 < (t : ℝ) := by positivity
    have hst_le_K : s * t ≤ K := le_trans (Nat.mul_le_mul_left s hs_ge_t)
      (le_trans (nat_sq_le_two_pow s hs_ge_4) h2s_le_K)
    have hlt_eps : 2 * ((s : ℝ) + 2) / (K : ℝ) < ε := by
      have h1 : 2 * ((s : ℝ) + 2) ≤ 6 * (s : ℝ) := by exact_mod_cast (by omega : 2 * (s + 2) ≤ 6 * s)
      have h2 : 2 * ((s : ℝ) + 2) / (K : ℝ) ≤ (6 * (s : ℝ)) / ((s : ℝ) * (t : ℝ)) := by
        refine div_le_div₀ (by positivity) h1 (by positivity) ?_
        exact_mod_cast hst_le_K
      have h3 : (6 * (s : ℝ)) / ((s : ℝ) * (t : ℝ)) = 6 / (t : ℝ) := by field_simp
      have h4 : 6 / (t : ℝ) < ε := by
        have ht_gt : (6 / ε : ℝ) < (t : ℝ) := lt_of_lt_of_le ht₀ (by exact_mod_cast le_max_left t₀ 4)
        exact (div_lt_iff₀ ht_real).mpr ((div_lt_iff₀ hε).mp ht_gt |>.trans_eq (mul_comm _ _))
      exact lt_of_le_of_lt (h2.trans_eq h3) h4
    have hnn : 0 ≤ logDensityAt sparseDyadicUnion N := by
      unfold logDensityAt
      exact div_nonneg (by unfold logWeight; exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity)
        hnorm_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hratio.trans_lt hlt_eps
  refine ⟨hlog_zero, hnat_lb, ?_⟩
  intro hnat
  rw [HasNaturalDensityZero, Metric.tendsto_atTop] at hnat
  obtain ⟨N₀, hN₀⟩ := hnat (1 / 4) (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, N₀ ≤ 2 ^ (2 ^ j + 1) - 1 := by
    refine ⟨N₀, ?_⟩
    have h1 : N₀ + 1 ≤ 2 ^ (N₀ + 1) := nat_le_two_pow_self (N₀ + 1)
    have h2 : N₀ ≤ 2 ^ N₀ := nat_le_two_pow_self N₀
    have h3 : 2 ^ (N₀ + 1) ≤ 2 ^ (2 ^ N₀ + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h2 1)
    omega
  have hdist := hN₀ _ hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold natDensity; positivity)] at hdist
  have hlb := hnat_lb j
  linarith

/-! ## 6. Tao 2022 Collatz-Orbit Natural-Density Interface -/

/-- **Tao 2022 Orbit-Infimum Natural-Density Criterion:**
for any threshold function `f : ℕ → ℝ`, dyadic-shell decay of `collatzExceptionalSet f`
upgrades Tao's logarithmic density `1` almost-everywhere bound to **natural density** `1`
(`HasNaturalDensityZero (collatzExceptionalSet f)`). -/
theorem tao_interface_collatz_orbit_natural_density_criterion (f : ℕ → ℝ)
    (hshell : HasDyadicShellDecay (collatzExceptionalSet f)) :
    HasNaturalDensityZero (collatzExceptionalSet f) :=
  dyadic_shell_decay_implies_natural_density_zero (collatzExceptionalSet f) hshell

end PostTaoBridge.DyadicShellNaturalDensity
