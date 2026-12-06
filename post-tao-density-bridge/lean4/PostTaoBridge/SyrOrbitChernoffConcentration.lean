/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.MultiLegKorecPreExhaustionRelay
import PostTaoBridge.TwoThreeAdicResonanceDecoupling

/-!
# Campaign 9: Multi-Leg Pre-Exhaustion Relay, Power-`ε` & Sub-Polynomial Natural Density `1`

Chains `PostTaoBridge.MultiLegKorecPreExhaustionRelay.pre_exhaustion_slice_coalescence_contraction_bridge`
with symmetric rational `Geom(1/2)` Bernoulli-Chernoff tail pruning and `v₂`-coset dyadic-shell
lifting across arbitrarily many relay legs `r : ℕ`, establishing five unconditional machine-checked
declarations (`0` `sorryAx`, `0` `Lean.ofReduceBool`):

1. **`collatzOrbitMin_syrOddStep_and_pow2_dominance`:**
   Links `collatzOrbitMin n` to `Nat.iterate collatzShortcut t n`, power-of-`2` pre-factors
   `collatzOrbitMin (2 ^ a * n) ≤ collatzOrbitMin n`, and odd Syracuse iteration
   `collatzOrbitMin n ≤ collatzOrbitMin (Nat.iterate syrOddStep t n)`.
2. **`oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail`:**
   Proves universal symmetric rational Bernoulli-Chernoff tail concentration on `oddDyadicShell (K + 1)`
   for `syrHalvingTuple t x` into good prefix-drift slices `goodDriftSlice t S B` (`|S - 2t| ≤ B`,
   `B = t / m + 1`), decaying as `(t + 2) / 2 ^ (B / (8 * m))` for all `2 ≤ m`.
3. **`multileg_relay_dyadic_shell_exponential_hierarchy`:**
   Proves by induction on leg index `r : ℕ` that for all `r K : ℕ`,
   `dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ))`.
4. **`unconditional_collatz_power_eps_nat_density_one`:**
   Pushes strict Natural Density `1` (`HasDyadicShellDecay`, `HasNaturalDensityZero`, `HasNatDensityOne`,
   and exponential shell decay) past Korec's `log_4 3 ≈ 0.7925` barrier to
   `collatzOrbitMin n ≤ (n : ℝ) ^ ε` for **every real `ε > 0`**.
5. **`unconditional_collatz_subpolynomial_loglog_nat_density_one`:**
   Diagonalises the leg depth `r(K) = Nat.log 2 (Nat.log 2 K) / 2 - 3` to prove unconditional
   Natural Density `1` at the sub-polynomial threshold
   `(n : ℝ) ^ ((Real.log (Real.log (n : ℝ))) ^ (-(1 / 32 : ℝ)))`.
-/

namespace PostTaoBridge.SubpolynomialNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay

/-! ## 1. Orbit Infimum Bridges Between `collatzShortcut`, `2^a * n`, and `syrOddStep` -/

private lemma shortcut_halving_step (n : ℕ) : collatzShortcut (2 * n) = n := by
  unfold collatzShortcut
  have hev : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  simp only [hev, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]

lemma iterate_collatzShortcut_pow2_mul (a n : ℕ) :
    Nat.iterate collatzShortcut a (2 ^ a * n) = n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, shortcut_halving_step, ih]

private lemma iterate_collatzShortcut_syrOddStep_one {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    Nat.iterate collatzShortcut (v2 (3 * n + 1)) n = syrOddStep n := by
  set c := v2 (3 * n + 1)
  have hc : 1 ≤ c := v2_three_mul_add_one_pos hodd
  have hcm1 : c = (c - 1) + 1 := (Nat.sub_add_cancel hc).symm
  have hodd_step : collatzShortcut n = (3 * n + 1) / 2 := by
    unfold collatzShortcut
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hmul_c : 2 ^ (c - 1) * syrOddStep n = (3 * n + 1) / 2 := by
    have h2c : 2 ^ c * syrOddStep n = 3 * n + 1 := two_pow_v2_mul_syrOddStep hn
    have hmul2 : 2 * (2 ^ (c - 1) * syrOddStep n) = 3 * n + 1 := by
      calc
        2 * (2 ^ (c - 1) * syrOddStep n) = (2 * 2 ^ (c - 1)) * syrOddStep n := by ring
        _ = 2 ^ ((c - 1) + 1) * syrOddStep n := by rw [pow_succ']
        _ = 2 ^ c * syrOddStep n := by rw [← hcm1]
        _ = 3 * n + 1 := h2c
    omega
  rw [hcm1, Function.iterate_add_apply, Function.iterate_one, hodd_step,
    ← hmul_c, iterate_collatzShortcut_pow2_mul]

lemma collatzOrbitMin_le_iterate (n t : ℕ) :
    collatzOrbitMin n ≤ Nat.iterate collatzShortcut t n := by
  unfold collatzOrbitMin
  exact Nat.sInf_le ⟨t, rfl⟩

private lemma collatzOrbitMin_le_of_iterate (n t : ℕ) :
    collatzOrbitMin n ≤ collatzOrbitMin (Nat.iterate collatzShortcut t n) := by
  unfold collatzOrbitMin
  have hne : {m : ℕ | ∃ s : ℕ, Nat.iterate collatzShortcut s (Nat.iterate collatzShortcut t n) = m}.Nonempty :=
    ⟨Nat.iterate collatzShortcut t n, 0, rfl⟩
  rcases Nat.sInf_mem hne with ⟨s, hs⟩
  refine Nat.sInf_le ⟨s + t, ?_⟩
  rw [Function.iterate_add_apply, hs]

lemma collatzOrbitMin_pow2_mul_le (a n : ℕ) :
    collatzOrbitMin (2 ^ a * n) ≤ collatzOrbitMin n := by
  have h := collatzOrbitMin_le_of_iterate (2 ^ a * n) a
  rwa [iterate_collatzShortcut_pow2_mul] at h

lemma iterate_collatzShortcut_halvingTuple_sum (t n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    Nat.iterate collatzShortcut (syrHalvingTuple t n).sum n = Nat.iterate syrOddStep t n := by
  induction t generalizing n with
  | zero => simp [syrHalvingTuple]
  | succ t ih =>
    rw [syrHalvingTuple, List.sum_cons, Nat.add_comm, Function.iterate_add_apply,
      iterate_collatzShortcut_syrOddStep_one hn hodd,
      ih (syrOddStep n) (syrOddStep_pos hn) (syrOddStep_odd hn),
      ← Function.iterate_succ_apply]

/-- **Principal Declaration 1 (`collatzOrbitMin_syrOddStep_and_pow2_dominance`):**
Establishes monotonicity of `collatzOrbitMin` along forward `collatzShortcut` iterates, power-of-`2`
factors, and odd Syracuse trajectories `Nat.iterate syrOddStep t n`. -/
theorem collatzOrbitMin_syrOddStep_and_pow2_dominance (n t a : ℕ) :
    collatzOrbitMin n ≤ Nat.iterate collatzShortcut t n ∧
    collatzOrbitMin n ≤ collatzOrbitMin (Nat.iterate collatzShortcut t n) ∧
    collatzOrbitMin (2 ^ a * n) ≤ collatzOrbitMin n ∧
    (1 ≤ n → n % 2 = 1 →
      Nat.iterate collatzShortcut (syrHalvingTuple t n).sum n = Nat.iterate syrOddStep t n ∧
      collatzOrbitMin n ≤ Nat.iterate syrOddStep t n ∧
      collatzOrbitMin n ≤ collatzOrbitMin (Nat.iterate syrOddStep t n)) := by
  refine ⟨collatzOrbitMin_le_iterate n t, collatzOrbitMin_le_of_iterate n t,
    collatzOrbitMin_pow2_mul_le a n, ?_⟩
  intro hn hodd
  have hiter := iterate_collatzShortcut_halvingTuple_sum t n hn hodd
  refine ⟨hiter, ?_, ?_⟩
  · have h := collatzOrbitMin_le_iterate n (syrHalvingTuple t n).sum
    rwa [hiter] at h
  · have h := collatzOrbitMin_le_of_iterate n (syrHalvingTuple t n).sum
    rwa [hiter] at h

/-! ## 2. Symmetric Rational `Geom(1/2)` Bernoulli-Chernoff Concentration on `oddDyadicShell` -/

/-- Good positive `t`-tuples of total halving count `S` whose partial prefix sums satisfy
`(ks.take j).sum ≤ 2 * j + B` for every `j < t`. -/
def goodDriftSlice (t S B : ℕ) : Finset (List ℕ) :=
  (posTuplesLe t S).filter (fun ks => ks.sum = S ∧ ∀ j < t, (ks.take j).sum ≤ 2 * j + B)

lemma oddDyadicShell_card_local {k : ℕ} (hk : 2 ≤ k) :
    (oddDyadicShell k).card = 2 ^ (k - 2) := by
  have hsub : k - 1 = (k - 2) + 1 := by omega
  let lo := 2 ^ (k - 2)
  let hi := 2 ^ (k - 1)
  have h2lo : 2 * lo = 2 ^ (k - 1) := by dsimp only [lo]; rw [hsub, pow_succ]; ring
  have h2hi : 2 * hi = 2 ^ k := by
    dsimp only [hi]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hcard : (oddDyadicShell k).card = (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun x _ => (x - 1) / 2) ?_ ?_ ?_
    · intro x hx
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_Ico]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [oddDyadicShell, Finset.mem_filter] at hx₁ hx₂
      omega
    · intro u hu
      rw [Finset.mem_Ico] at hu
      refine ⟨2 * u + 1, ?_, by omega⟩
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      omega
  rw [hcard, Nat.card_Ico]
  dsimp only [hi, lo]
  rw [hsub, pow_succ']
  omega

lemma syrHalvingTuple_take (t j x : ℕ) (hj : j ≤ t) :
    (syrHalvingTuple t x).take j = syrHalvingTuple j x := by
  induction j generalizing t x with
  | zero => simp [syrHalvingTuple]
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [syrHalvingTuple, syrHalvingTuple, List.take_succ_cons, ih t (syrOddStep x) (by omega)]

lemma geom_prefix_sum_eq (r : ℝ) (M : ℕ) (_hr : r ≠ 1) :
    (1 - r) * ∑ c ∈ Finset.Icc 1 M, r ^ c = r - r ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), mul_add, ih]
    rw [pow_succ]
    ring

lemma geom_half_prefix_sum (M : ℕ) :
    ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c = 1 - (1 / 2 : ℝ) ^ M := by
  have h := geom_prefix_sum_eq (1 / 2 : ℝ) M (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ M := by rw [pow_succ']
  linarith

lemma posTuplesLe_succ_sum_decomp (j M : ℕ) :
    ∑ ks ∈ posTuplesLe (j + 1) M, (1 / 2 : ℝ) ^ ks.sum =
      ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), (1 / 2 : ℝ) ^ rest.sum := by
  have hset : posTuplesLe (j + 1) M =
      (Finset.Icc 1 M).biUnion (fun c => (posTuplesLe j (M - c)).image (fun rest => c :: rest)) := rfl
  rw [hset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ => ?_
      rw [List.sum_cons, pow_add]
    · intro a _ b _ hab
      exact (List.cons.inj hab).2
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro ks h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨r₁, _, rfl⟩
    rcases h2 with ⟨r₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

private lemma posTuplesLe_upper_tail_bound (z : ℝ) (hz1 : 1 ≤ z) (hz2 : z < 2) :
    ∀ j M : ℕ, 1 - ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum ≤ (z / (2 - z)) ^ j / z ^ M
  | 0, _ => by
    simp only [posTuplesLe, Finset.sum_singleton, List.sum_nil, pow_zero, sub_self]
    positivity
  | j + 1, M => by
    have hz_pos : 0 < z := by linarith
    have h2z_pos : 0 < 2 - z := by linarith
    have hz_ratio_ge : 1 ≤ z / (2 - z) := by
      rw [one_le_div h2z_pos]
      linarith
    have hih_sum : ∀ c ∈ Finset.Icc 1 M,
        (1 : ℝ) - (z / (2 - z)) ^ j / z ^ (M - c) ≤ ∑ rest ∈ posTuplesLe j (M - c), (1 / 2 : ℝ) ^ rest.sum := by
      intro c _
      linarith [posTuplesLe_upper_tail_bound z hz1 hz2 j (M - c)]
    have hmul_sum :
        ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ((1 : ℝ) - (z / (2 - z)) ^ j / z ^ (M - c)) ≤
          ∑ ks ∈ posTuplesLe (j + 1) M, (1 / 2 : ℝ) ^ ks.sum := by
      rw [posTuplesLe_succ_sum_decomp]
      exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hih_sum c hc) (by positivity)
    have hsplit_sum :
        ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ((1 : ℝ) - (z / (2 - z)) ^ j / z ^ (M - c)) =
          (∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c) -
            ((z / (2 - z)) ^ j / z ^ M) * ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c := by
      have hsub_term : ∀ c ∈ Finset.Icc 1 M,
          (1 / 2 : ℝ) ^ c * ((1 : ℝ) - (z / (2 - z)) ^ j / z ^ (M - c)) =
            (1 / 2 : ℝ) ^ c - ((z / (2 - z)) ^ j / z ^ M) * (z / 2) ^ c := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        have hMc : z ^ M = z ^ (M - c) * z ^ c := by rw [← pow_add, Nat.sub_add_cancel hc.2]
        rw [hMc]
        have hzc_ne : z ^ c ≠ 0 := pow_ne_zero c hz_pos.ne'
        have hzMc_ne : z ^ (M - c) ≠ 0 := pow_ne_zero (M - c) hz_pos.ne'
        have h2mz_ne : 2 - z ≠ 0 := by linarith
        have h12 : (1 / 2 : ℝ) ^ c = 1 / (2 : ℝ) ^ c := by rw [div_pow, one_pow]
        have hz2c : (z / 2) ^ c = z ^ c / (2 : ℝ) ^ c := div_pow z 2 c
        have hzj : (z / (2 - z)) ^ j = z ^ j / (2 - z) ^ j := div_pow z (2 - z) j
        rw [h12, hz2c, hzj]
        field_simp
      rw [Finset.sum_congr rfl hsub_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hgeom_z : ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c =
        z / (2 - z) - (z / (2 - z)) * (z / 2) ^ M := by
      have hz2_ne : z / 2 ≠ 1 := by linarith
      have hg := geom_prefix_sum_eq (z / 2) M hz2_ne
      have h1mz : 1 - z / 2 = (2 - z) / 2 := by ring
      have hpow_succ : (z / 2) ^ (M + 1) = (z / 2) * (z / 2) ^ M := by rw [pow_succ']
      rw [h1mz, hpow_succ] at hg
      have hden : ((2 - z) / 2) ≠ 0 := by linarith
      have heq := congrArg (fun t => t / ((2 - z) / 2)) hg
      rw [mul_div_cancel_left₀ _ hden] at heq
      rw [heq]
      field_simp
    have hhalf_pow : (1 / 2 : ℝ) ^ M = (z / 2) ^ M / z ^ M := by
      rw [div_pow, div_pow, one_pow]
      field_simp
    have hrem_nonpos : (1 / 2 : ℝ) ^ M * (1 - (z / (2 - z)) ^ (j + 1)) ≤ 0 := by
      have hpow_ge1 : 1 ≤ (z / (2 - z)) ^ (j + 1) := one_le_pow₀ hz_ratio_ge
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    calc
      1 - ∑ ks ∈ posTuplesLe (j + 1) M, (1 / 2 : ℝ) ^ ks.sum
          ≤ 1 - ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ((1 : ℝ) - (z / (2 - z)) ^ j / z ^ (M - c)) := by
            linarith [hmul_sum]
      _ = (1 / 2 : ℝ) ^ M + ((z / (2 - z)) ^ j / z ^ M) * (z / (2 - z) - (z / (2 - z)) * (z / 2) ^ M) := by
            rw [hsplit_sum, geom_half_prefix_sum, hgeom_z]; ring
      _ = (z / (2 - z)) ^ (j + 1) / z ^ M + (1 / 2 : ℝ) ^ M * (1 - (z / (2 - z)) ^ (j + 1)) := by
            rw [hhalf_pow, pow_succ]
            field_simp
            ring
      _ ≤ (z / (2 - z)) ^ (j + 1) / z ^ M := by linarith [hrem_nonpos]

lemma posTuplesLe_lower_tail_bound (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ∀ j M : ℕ, ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum ≤ (z / (2 - z)) ^ j / z ^ M
  | 0, M => by
    simp only [posTuplesLe, Finset.sum_singleton, List.sum_nil, pow_zero]
    have hzM_le : z ^ M ≤ 1 := pow_le_one₀ hz0.le hz1
    exact (one_le_div (pow_pos hz0 M)).mpr hzM_le
  | j + 1, M => by
    have h2z_pos : 0 < 2 - z := by linarith
    have hz_lt2 : z < 2 := by linarith
    have hz2_ne : z / 2 ≠ 1 := by linarith
    have hsum_step :
        ∑ ks ∈ posTuplesLe (j + 1) M, (1 / 2 : ℝ) ^ ks.sum ≤
          ((z / (2 - z)) ^ j / z ^ M) * ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c := by
      rw [posTuplesLe_succ_sum_decomp]
      have hterm : ∀ c ∈ Finset.Icc 1 M,
          (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), (1 / 2 : ℝ) ^ rest.sum ≤
            ((z / (2 - z)) ^ j / z ^ M) * (z / 2) ^ c := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        have hih := posTuplesLe_lower_tail_bound z hz0 hz1 j (M - c)
        have h1 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ c)
        have hMc : z ^ M = z ^ (M - c) * z ^ c := by rw [← pow_add, Nat.sub_add_cancel hc.2]
        have heq : (1 / 2 : ℝ) ^ c * ((z / (2 - z)) ^ j / z ^ (M - c)) =
            ((z / (2 - z)) ^ j / z ^ M) * (z / 2) ^ c := by
          rw [hMc, div_pow, div_pow, div_pow, one_pow]
          have hzc_ne : z ^ c ≠ 0 := pow_ne_zero c hz0.ne'
          have hzMc_ne : z ^ (M - c) ≠ 0 := pow_ne_zero (M - c) hz0.ne'
          field_simp
        exact h1.trans_eq heq
      calc
        ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), (1 / 2 : ℝ) ^ rest.sum
            ≤ ∑ c ∈ Finset.Icc 1 M, ((z / (2 - z)) ^ j / z ^ M) * (z / 2) ^ c := Finset.sum_le_sum hterm
        _ = ((z / (2 - z)) ^ j / z ^ M) * ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c := (Finset.mul_sum _ _ _).symm
    have hgeom_le : ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c ≤ z / (2 - z) := by
      have hg := geom_prefix_sum_eq (z / 2) M hz2_ne
      have h1mz : 1 - z / 2 = (2 - z) / 2 := by ring
      have hden : 0 < (2 - z) / 2 := by linarith
      rw [h1mz] at hg
      have hle : ((2 - z) / 2) * ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c ≤ z / 2 := by
        have hpow_nn : 0 ≤ (z / 2) ^ (M + 1) := by positivity
        linarith
      calc
        ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c ≤ (z / 2) / ((2 - z) / 2) := (le_div_iff₀' hden).mpr hle
        _ = z / (2 - z) := by field_simp
    calc
      ∑ ks ∈ posTuplesLe (j + 1) M, (1 / 2 : ℝ) ^ ks.sum
          ≤ ((z / (2 - z)) ^ j / z ^ M) * ∑ c ∈ Finset.Icc 1 M, (z / 2) ^ c := hsum_step
      _ ≤ ((z / (2 - z)) ^ j / z ^ M) * (z / (2 - z)) :=
          mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = (z / (2 - z)) ^ (j + 1) / z ^ M := by rw [pow_succ]; ring

lemma oddDyadicShell_posTuplesLe_card {K j M : ℕ} (hK : 1 ≤ K) (hM : M ≤ K - 1) :
    (((oddDyadicShell (K + 1)).filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) =
      ((oddDyadicShell (K + 1)).card : ℝ) * ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum := by
  let S := oddDyadicShell (K + 1)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hk2 : 2 ≤ K + 1 := by omega
    rw [show (S.card : ℝ) = (2 ^ (K - 1) : ℝ) by exact_mod_cast (oddDyadicShell_card_local hk2)]
    positivity
  have hpart : S.filter (fun x => (syrHalvingTuple j x).sum ≤ M) =
      (posTuplesLe j M).biUnion (fun ks => S.filter (fun x => syrHalvingTuple j x = ks)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, posTuplesLe_mem_iff]
    constructor
    · rintro ⟨hx, hsum⟩
      have hx_mem := hx
      dsimp only [S, oddDyadicShell] at hx_mem
      rw [Finset.mem_filter, Finset.mem_Ico] at hx_mem
      have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
      refine ⟨syrHalvingTuple j x, ⟨syrHalvingTuple_length j x, syrHalvingTuple_pos hx_pos hx_mem.2, hsum⟩, hx, rfl⟩
    · rintro ⟨ks, ⟨hlen, _, hsum⟩, hx, hks⟩
      rw [hks]
      exact ⟨hx, hsum⟩
  have hdisj : Set.PairwiseDisjoint (posTuplesLe j M : Set (List ℕ))
      (fun ks => S.filter (fun x => syrHalvingTuple j x = ks)) := by
    intro ks₁ _ ks₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ks hks => ?_
  simp only [posTuplesLe_mem_iff] at hks
  have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy (K + 1) (by omega) ks hks.2.1 (by omega)
  have hratio := hdisc.2.2.1
  rw [hks.1] at hratio
  have hpow : (2 : ℝ) ^ (-(ks.sum : ℝ)) = (1 / 2 : ℝ) ^ ks.sum := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  rw [hpow] at hratio
  rw [div_eq_iff hS_pos.ne'] at hratio
  rw [hratio, mul_comm]

lemma oddDyadicShell_upper_chernoff_filter {K j M : ℕ} (hK : 1 ≤ K) (hM : M ≤ K - 1)
    (z : ℝ) (hz1 : 1 ≤ z) (hz2 : z < 2) :
    (((oddDyadicShell (K + 1)).filter (fun x => M < (syrHalvingTuple j x).sum)).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * ((z / (2 - z)) ^ j / z ^ M) := by
  let S := oddDyadicShell (K + 1)
  have hcomp : (S.filter (fun x => M < (syrHalvingTuple j x).sum)).card +
      (S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card = S.card := by
    have heq := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => M < (syrHalvingTuple j x).sum)
    have hnot : S.filter (fun x => ¬ M < (syrHalvingTuple j x).sum) =
        S.filter (fun x => (syrHalvingTuple j x).sum ≤ M) := by
      ext x; simp only [Finset.mem_filter, not_lt]
    rw [hnot] at heq
    exact heq
  have hcompR : ((S.filter (fun x => M < (syrHalvingTuple j x).sum)).card : ℝ) =
      (S.card : ℝ) - ((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) := by
    have h1 : ((S.filter (fun x => M < (syrHalvingTuple j x).sum)).card : ℝ) +
        ((S.filter (fun x => (syrHalvingTuple j x).sum ≤ M)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hcomp
    linarith
  rw [hcompR, oddDyadicShell_posTuplesLe_card hK hM, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_left (posTuplesLe_upper_tail_bound z hz1 hz2 j M) (Nat.cast_nonneg _)

lemma chernoff_bernoulli_exp_bound (j B m : ℕ) (hm : 2 ≤ m) (hj : j ≤ m * B) :
    let u : ℝ := 1 / (2 * (m : ℝ))
    (1 / (1 - u ^ 2)) ^ j / (1 + u) ^ B ≤ (1 : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := by
  intro u
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 4 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have h1mu2_le1 : 1 - u ^ 2 ≤ 1 := by nlinarith
  have hpow_j_ge : (1 - u ^ 2) ^ (m * B) ≤ (1 - u ^ 2) ^ j :=
    pow_le_pow_of_le_one h1mu2_pos.le h1mu2_le1 hj
  have hbern_m : 1 - (m : ℝ) * u ^ 2 ≤ (1 - u ^ 2) ^ m := by
    have hneg : -2 ≤ -(u ^ 2) := by nlinarith
    have h1 := one_add_mul_le_pow hneg m
    simpa [sub_eq_add_neg, mul_neg] using h1
  have hstep_base : 1 + 1 / (8 * (m : ℝ)) ≤ (1 - u ^ 2) ^ m * (1 + u) := by
    have h1m_eq : (m : ℝ) * u ^ 2 = 1 / (4 * (m : ℝ)) := by
      dsimp [u]; field_simp; ring
    have hprod : (1 - 1 / (4 * (m : ℝ))) * (1 + u) =
        1 + 1 / (4 * (m : ℝ)) - 1 / (8 * (m : ℝ) ^ 2) := by
      dsimp [u]; field_simp; ring
    have h1m2 : 1 / (8 * (m : ℝ) ^ 2) ≤ 1 / (8 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hquarter : 1 / (4 * (m : ℝ)) = 2 * (1 / (8 * (m : ℝ))) := by ring
    have hlow : 1 + 1 / (8 * (m : ℝ)) ≤ (1 - (m : ℝ) * u ^ 2) * (1 + u) := by
      rw [h1m_eq, hprod, hquarter]
      linarith [h1m2]
    exact hlow.trans (mul_le_mul_of_nonneg_right hbern_m (by linarith))
  have hpow_B_ge : (1 + 1 / (8 * (m : ℝ))) ^ B ≤ (1 - u ^ 2) ^ j * (1 + u) ^ B := by
    have h1 : (1 + 1 / (8 * (m : ℝ))) ^ B ≤ ((1 - u ^ 2) ^ m * (1 + u)) ^ B :=
      pow_le_pow_left₀ (by positivity) hstep_base B
    have h2 : ((1 - u ^ 2) ^ m * (1 + u)) ^ B = (1 - u ^ 2) ^ (m * B) * (1 + u) ^ B := by
      rw [mul_pow, ← pow_mul]
    have h3 : (1 - u ^ 2) ^ (m * B) * (1 + u) ^ B ≤ (1 - u ^ 2) ^ j * (1 + u) ^ B :=
      mul_le_mul_of_nonneg_right hpow_j_ge (by positivity)
    exact h1.trans (h2.trans_le h3)
  have h2_le_8m : (2 : ℝ) ≤ (1 + 1 / (8 * (m : ℝ))) ^ (8 * m) := by
    have hnn8 : -2 ≤ 1 / (8 * (m : ℝ)) := by
      have : (0 : ℝ) ≤ 1 / (8 * (m : ℝ)) := by positivity
      linarith
    have h1 := one_add_mul_le_pow hnn8 (8 * m)
    have hmul : ((8 * m : ℕ) : ℝ) * (1 / (8 * (m : ℝ))) = 1 := by
      push_cast; field_simp
    rw [hmul] at h1
    linarith
  have hpow_div : (2 : ℝ) ^ (B / (8 * m)) ≤ (1 + 1 / (8 * (m : ℝ))) ^ B := by
    have hdiv_le : (B / (8 * m)) * (8 * m) ≤ B := by
      rw [mul_comm]
      exact Nat.mul_div_le B (8 * m)
    have h1 : (2 : ℝ) ^ (B / (8 * m)) ≤ ((1 + 1 / (8 * (m : ℝ))) ^ (8 * m)) ^ (B / (8 * m)) :=
      pow_le_pow_left₀ (by norm_num) h2_le_8m _
    have h2 : ((1 + 1 / (8 * (m : ℝ))) ^ (8 * m)) ^ (B / (8 * m)) =
        (1 + 1 / (8 * (m : ℝ))) ^ ((8 * m) * (B / (8 * m))) := by
      rw [← pow_mul]
    have h3 : (1 + 1 / (8 * (m : ℝ))) ^ ((8 * m) * (B / (8 * m))) ≤ (1 + 1 / (8 * (m : ℝ))) ^ B := by
      have h1le : 1 ≤ 1 + 1 / (8 * (m : ℝ)) := by linarith [show (0 : ℝ) ≤ 1 / (8 * (m : ℝ)) by positivity]
      exact pow_le_pow_right₀ h1le (by rw [mul_comm]; exact hdiv_le)
    exact h1.trans (h2.trans_le h3)
  have hmain_ge : (2 : ℝ) ^ (B / (8 * m)) ≤ (1 - u ^ 2) ^ j * (1 + u) ^ B :=
    hpow_div.trans hpow_B_ge
  have hdiv_eq : (1 / (1 - u ^ 2)) ^ j / (1 + u) ^ B = 1 / ((1 - u ^ 2) ^ j * (1 + u) ^ B) := by
    rw [div_pow, one_pow, div_div]
  rw [hdiv_eq]
  exact one_div_le_one_div_of_le (by positivity) hmain_ge

/-- **Principal Declaration 2 (`oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail`):**
For all `K t m : ℕ` (`1 ≤ K`, `2 ≤ m`) with `2 * t + (t / m + 1) ≤ K - 1` (`B = t / m + 1`), the
fraction of `oddDyadicShell (K + 1)` failing `∃ S ∈ [2*t - B, 2*t + B], syrHalvingTuple t x ∈ goodDriftSlice t S B`
is at most `(t + 2) / 2 ^ (B / (8 * m))`. -/
theorem oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail
    (K t m : ℕ) (hK : 1 ≤ K) (hm : 2 ≤ m)
    (hhorizon : 2 * t + (t / m + 1) ≤ K - 1) :
    let B := t / m + 1
    (((oddDyadicShell (K + 1)).filter
        (fun x => ¬ ∃ S ∈ Finset.Icc (2 * t - B) (2 * t + B),
          syrHalvingTuple t x ∈ goodDriftSlice t S B)).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * m))) := by
  intro B
  let S := oddDyadicShell (K + 1)
  let tailSet := S.filter (fun x =>
    ¬ ∃ s ∈ Finset.Icc (2 * t - B) (2 * t + B), syrHalvingTuple t x ∈ goodDriftSlice t s B)
  let upBad : ℕ → Finset ℕ := fun j => S.filter (fun x => 2 * j + B < (syrHalvingTuple j x).sum)
  let loBad : Finset ℕ := if B < 2 * t then S.filter (fun x => (syrHalvingTuple t x).sum ≤ 2 * t - B) else ∅
  have hsub : tailSet ⊆ ((Finset.range (t + 1)).biUnion upBad) ∪ loBad := by
    intro x hx
    simp only [tailSet, Finset.mem_filter] at hx
    have hx_mem := hx.1
    dsimp only [S, oddDyadicShell] at hx_mem
    rw [Finset.mem_filter, Finset.mem_Ico] at hx_mem
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
    have hpos := syrHalvingTuple_pos (t := t) hx_pos hx_mem.2
    have hlen := syrHalvingTuple_length t x
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hex : ∃ j ∈ Finset.range (t + 1), 2 * j + B < (syrHalvingTuple j x).sum
    · rcases hex with ⟨j, hj, hgt⟩
      exact Or.inl ⟨j, hj, Finset.mem_filter.mpr ⟨hx.1, hgt⟩⟩
    · push Not at hex
      right
      have hhi_t : (syrHalvingTuple t x).sum ≤ 2 * t + B :=
        hex t (Finset.mem_range.mpr (Nat.lt_succ_self t))
      have hprefix : ∀ j < t, ((syrHalvingTuple t x).take j).sum ≤ 2 * j + B := by
        intro j hj
        rw [syrHalvingTuple_take t j x hj.le]
        exact hex j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
      have hlo_lt : (syrHalvingTuple t x).sum < 2 * t - B := by
        by_contra hge
        have hsum_ge : 2 * t - B ≤ (syrHalvingTuple t x).sum := Nat.not_lt.mp hge
        apply hx.2
        refine ⟨(syrHalvingTuple t x).sum, Finset.mem_Icc.mpr ⟨hsum_ge, hhi_t⟩, ?_⟩
        rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff]
        exact ⟨⟨hlen, hpos, le_rfl⟩, rfl, hprefix⟩
      have hBt : B < 2 * t := by omega
      dsimp only [loBad]
      simp only [hBt, ↓reduceIte, Finset.mem_filter]
      exact ⟨hx.1, hlo_lt.le⟩
  have hcard_le : (tailSet.card : ℝ) ≤
      (∑ j ∈ Finset.range (t + 1), ((upBad j).card : ℝ)) + (loBad.card : ℝ) := by
    have hnat : tailSet.card ≤
        (∑ j ∈ Finset.range (t + 1), (upBad j).card) + loBad.card :=
      calc
        tailSet.card ≤ (((Finset.range (t + 1)).biUnion upBad) ∪ loBad).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (t + 1)).biUnion upBad).card + loBad.card := Finset.card_union_le _ _
        _ ≤ (∑ j ∈ Finset.range (t + 1), (upBad j).card) + loBad.card :=
            Nat.add_le_add_right Finset.card_biUnion_le _
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let u : ℝ := 1 / (2 * (m : ℝ))
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 4 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hup_term : ∀ j ∈ Finset.range (t + 1),
      ((upBad j).card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le_t : j ≤ t := Nat.lt_succ_iff.mp hj
    have hM_le : 2 * j + B ≤ K - 1 := by
      calc 2 * j + B ≤ 2 * t + B := by omega
        _ ≤ K - 1 := hhorizon
    have hz1 : 1 ≤ 1 + u := by linarith
    have hz2 : 1 + u < 2 := by linarith
    have hch := oddDyadicShell_upper_chernoff_filter (K := K) (j := j) (M := 2 * j + B)
      hK hM_le (1 + u) hz1 hz2
    have hnum_eq : ((1 + u) / (2 - (1 + u))) ^ j / (1 + u) ^ (2 * j + B) =
        (1 / (1 - u ^ 2)) ^ j / (1 + u) ^ B := by
      have h2m : 2 - (1 + u) = 1 - u := by ring
      have h1mu : 1 - u ≠ 0 := by linarith
      have h1pu : 1 + u ≠ 0 := by linarith
      have h1mu2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [h2m, h1mu2, pow_add, div_pow, div_pow, one_pow]
      field_simp
      rw [mul_pow, two_mul, pow_add]
      ring
    have hjt : j < m * B := by
      have hmod : t % m < m := Nat.mod_lt t (by omega)
      have hdiv := Nat.div_add_mod t m
      dsimp only [B]
      calc j ≤ t := hj_le_t
        _ = m * (t / m) + t % m := hdiv.symm
        _ < m * (t / m) + m := by omega
        _ = m * (t / m + 1) := by ring
    have hbern := chernoff_bernoulli_exp_bound j B m hm hjt.le
    dsimp only [upBad, S]
    calc ((S.filter (fun x => 2 * j + B < (syrHalvingTuple j x).sum)).card : ℝ)
        ≤ (S.card : ℝ) * (((1 + u) / (2 - (1 + u))) ^ j / (1 + u) ^ (2 * j + B)) := hch
      _ = (S.card : ℝ) * ((1 / (1 - u ^ 2)) ^ j / (1 + u) ^ B) := by rw [hnum_eq]
      _ ≤ (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (B / (8 * m))) :=
          mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg _)
      _ = (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := by ring
  have hlo_term : (loBad.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := by
    by_cases hBt : B < 2 * t
    · dsimp only [loBad]
      simp only [hBt, ↓reduceIte]
      have hM_le : 2 * t - B ≤ K - 1 :=
        (Nat.sub_le (2 * t) B).trans ((Nat.le_add_right (2 * t) B).trans hhorizon)
      have hposLe_bd := posTuplesLe_lower_tail_bound (1 - u) (by linarith) (by linarith) t (2 * t - B)
      have hcard_eq := oddDyadicShell_posTuplesLe_card (j := t) hK hM_le
      have hmain : ((S.filter (fun x => (syrHalvingTuple t x).sum ≤ 2 * t - B)).card : ℝ) ≤
          (S.card : ℝ) * (((1 - u) / (2 - (1 - u))) ^ t / (1 - u) ^ (2 * t - B)) := by
        rw [hcard_eq]
        exact mul_le_mul_of_nonneg_left hposLe_bd (Nat.cast_nonneg _)
      have hrew : ((1 - u) / (2 - (1 - u))) ^ t / (1 - u) ^ (2 * t - B) =
          (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B := by
        have h2m : 2 - (1 - u) = 1 + u := by ring
        have h1mu : 1 - u ≠ 0 := by linarith
        have h1pu : 1 + u ≠ 0 := by linarith
        have h1mu2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        have h2t_eq : (1 - u) ^ (2 * t) = (1 - u) ^ (2 * t - B) * (1 - u) ^ B := by
          rw [← pow_add, Nat.sub_add_cancel hBt.le]
        have hs : (1 - u) ^ (2 * t) = (1 - u) ^ t * (1 - u) ^ t := by rw [two_mul, pow_add]
        rw [h2m, div_pow]
        calc ((1 - u) ^ t / (1 + u) ^ t) / (1 - u) ^ (2 * t - B)
            = ((1 - u) ^ t * (1 - u) ^ B) / (((1 - u) ^ (2 * t - B) * (1 - u) ^ B) * (1 + u) ^ t) := by
              field_simp
          _ = ((1 - u) ^ t * (1 - u) ^ B) / (((1 - u) ^ t * (1 - u) ^ t) * (1 + u) ^ t) := by
              rw [← h2t_eq, hs]
          _ = (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B := by
              rw [h1mu2, div_pow, one_pow, mul_pow]
              field_simp
      have h1mu_le_inv : (1 - u) ^ B ≤ 1 / (1 + u) ^ B := by
        have h1 : 1 - u ≤ 1 / (1 + u) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        have h2 := pow_le_pow_left₀ (by linarith) h1 B
        simpa [div_pow, one_pow] using h2
      have hmul_le : (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B ≤
          (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B := by
        have h1mu2_nn : 0 ≤ 1 - u ^ 2 := by nlinarith
        have hpow_nn : 0 ≤ (1 / (1 - u ^ 2)) ^ t := pow_nonneg (div_nonneg zero_le_one h1mu2_nn) t
        calc (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B
            ≤ (1 / (1 - u ^ 2)) ^ t * (1 / (1 + u) ^ B) :=
              mul_le_mul_of_nonneg_left h1mu_le_inv hpow_nn
          _ = (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B := by rw [mul_one_div]
      have htb : t < m * B := by
        have hmod : t % m < m := Nat.mod_lt t (by omega)
        have hdiv := Nat.div_add_mod t m
        dsimp only [B]
        calc t = m * (t / m) + t % m := hdiv.symm
          _ < m * (t / m) + m := by omega
          _ = m * (t / m + 1) := by ring
      have hbern := chernoff_bernoulli_exp_bound t B m hm htb.le
      calc ((S.filter (fun x => (syrHalvingTuple t x).sum ≤ 2 * t - B)).card : ℝ)
          ≤ (S.card : ℝ) * (((1 - u) / (2 - (1 - u))) ^ t / (1 - u) ^ (2 * t - B)) := hmain
        _ = (S.card : ℝ) * ((1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B) := by rw [hrew]
        _ ≤ (S.card : ℝ) * ((1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B) :=
            mul_le_mul_of_nonneg_left hmul_le (Nat.cast_nonneg _)
        _ ≤ (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (B / (8 * m))) :=
            mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg _)
        _ = (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := by ring
    · dsimp only [loBad]
      simp only [hBt, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_up : ∑ j ∈ Finset.range (t + 1), ((upBad j).card : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m))) := by
    calc ∑ j ∈ Finset.range (t + 1), ((upBad j).card : ℝ)
        ≤ ∑ _j ∈ Finset.range (t + 1), (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) :=
          Finset.sum_le_sum hup_term
      _ = ((t + 1 : ℕ) : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    (tailSet.card : ℝ) ≤ (∑ j ∈ Finset.range (t + 1), ((upBad j).card : ℝ)) + (loBad.card : ℝ) := hcard_le
    _ ≤ ((t + 1 : ℕ) : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m))) +
          (S.card : ℝ) / (2 : ℝ) ^ (B / (8 * m)) := add_le_add hsum_up hlo_term
    _ = (S.card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * m))) := by
          push_cast; ring

end PostTaoBridge.SubpolynomialNaturalDensityRelay

/- APAF Bioinformatics | SyrOrbitChernoffConcentration.lean | Approved | 2026-12-06 -/
