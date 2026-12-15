/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF

/-!
# `CollatzAnalytic.Section7PascalCore`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- Exact closed-form partial sum for `∑ k < N, (k + 1) * r ^ k`. -/
theorem sum_range_coe_add_one_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) ^ 2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) =
      1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1)]
    ring

/-- Elementary Bernoulli inequality `1 + N * δ ≤ (1 + δ)^N` for `0 ≤ δ`. -/
theorem one_add_nat_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
  induction N with
  | zero => simp
  | @succ N ih =>
    calc
      1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + (N : ℝ) * δ) * (1 + δ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hsq : 0 ≤ (N : ℝ) * δ * δ := mul_nonneg (mul_nonneg hNnn hδ) hδ
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      _ ≤ (1 + δ) ^ N * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (N + 1) := (pow_succ (1 + δ) N).symm

/-- Polynomial-times-exponential decay: `((N : ℝ) ^ d) * r ^ N → 0` for `0 ≤ r < 1`. -/
theorem tendsto_nat_pow_mul_pow_zero (d : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Tendsto (fun N : ℕ => (N : ℝ) ^ d * r ^ N) atTop (nhds 0) := by
  induction d with
  | zero =>
    intro r hr0 hr1
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  | @succ d ih =>
    intro r hr0 hr1
    by_cases hrz : r = 0
    · subst hrz
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
      have hN0 : N ≠ 0 := by omega
      simp [zero_pow hN0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
      set s : ℝ := (r + 1) / 2
      have hrs : r < s := by dsimp [s]; linarith
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s < 1 := by dsimp [s]; linarith
      set δ : ℝ := s / r - 1
      have hδ_pos : 0 < δ := by
        have h1 : 1 < s / r := (one_lt_div hr_pos).mpr hrs
        linarith
      have hten : Tendsto (fun N : ℕ => ((N : ℝ) ^ d * s ^ N) / δ) atTop (nhds 0) := by
        simpa [zero_div] using (ih s hs0 hs1).div_const δ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
        (fun N => by positivity) (fun N => ?_)
      have hber := one_add_nat_mul_le_pow hδ_pos.le N
      have hsr : 1 + δ = s / r := by dsimp [δ]; ring
      rw [hsr] at hber
      have hpow_ne : r ^ N ≠ 0 := (pow_pos hr_pos N).ne'
      have hmul_N : (N : ℝ) * r ^ N ≤ s ^ N / δ := by
        have h1 : (N : ℝ) * δ ≤ (s / r) ^ N := by linarith
        have h2 : (N : ℝ) * δ * r ^ N ≤ (s / r) ^ N * r ^ N :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 N)
        rw [div_pow, div_mul_cancel₀ _ hpow_ne] at h2
        exact (le_div_iff₀ hδ_pos).mpr (by linarith)
      calc
        (N : ℝ) ^ (d + 1) * r ^ N = (N : ℝ) ^ d * ((N : ℝ) * r ^ N) := by
          rw [pow_succ]; ring
        _ ≤ (N : ℝ) ^ d * (s ^ N / δ) :=
          mul_le_mul_of_nonneg_left hmul_N (pow_nonneg (Nat.cast_nonneg N) d)
        _ = ((N : ℝ) ^ d * s ^ N) / δ := by ring

private theorem tendsto_nat_add_one_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) atTop (nhds 0) := by
  have h1 := tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have hsum : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * r ^ N + (N : ℝ) ^ 0 * r ^ N) atTop (nhds 0) := by
    simpa using h1.add h0
  refine hsum.congr fun N => ?_
  push_cast; ring

theorem hasSum_coe_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) (1 / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hr1))
  have hten_N1 := tendsto_nat_add_one_mul_pow_zero hr0 hr1
  have hten_N : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1).mul_const r
  have hnum : Tendsto (fun N : ℕ =>
      (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2)
      atTop (nhds (1 / (1 - r) ^ 2)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hten_N1).add hten_N).div_const ((1 - r) ^ 2)
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_mul_pow r N, mul_div_cancel_left₀ _ hne]

/-- Equivalence between `ℕ × ℕ` and `{v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}`. -/
def holdSupportEquiv : (ℕ × ℕ) ≃ {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1} where
  toFun p := ⟨![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)], by simp⟩
  invFun v := ((v.1 0 - 1).toNat, (v.1 1 - 3).toNat)
  left_inv p := by ext <;> simp
  right_inv v := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · have := v.2.1; simp; omega
    · have := v.2.2; simp; omega

/-- Local Finset sum swap with `tsum` for real functions. -/
theorem tsum_finset_sum' {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsum_j : Summable (f j) := hf j (Finset.mem_insert_self j s)
    have hsum_s : Summable (fun a => ∑ i ∈ s, f i a) :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun a : α => ∑ i ∈ insert j s, f i a) = fun a => f j a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hj]
    rw [hfn, hsum_j.tsum_add hsum_s, Finset.sum_insert hj,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Exact closed-form partial sum for `∑ k < N, (k + 1)^2 * r ^ k`. -/
private theorem sum_range_coe_add_one_sq_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) ^ 3 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) =
      1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1), pow_succ r (N + 2)]
    ring

private theorem tendsto_nat_add_one_sq_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N) atTop (nhds 0) := by
  have h2 := tendsto_nat_pow_mul_pow_zero 2 r hr0 hr1
  have h1 := (tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1).const_mul 2
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have hsum : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N + 2 * ((N : ℝ) ^ 1 * r ^ N) + (N : ℝ) ^ 0 * r ^ N)
      atTop (nhds 0) := by simpa using (h2.add h1).add h0
  refine hsum.congr fun N => ?_
  push_cast; ring

private theorem hasSum_coe_add_one_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) ((1 + r) / (1 - r) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt hr1))
  have h2 := tendsto_nat_pow_mul_pow_zero 2 r hr0 hr1
  have h1 := tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have htA : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N) atTop (nhds 0) :=
    tendsto_nat_add_one_sq_mul_pow_zero hr0 hr1
  have htB : Tendsto (fun N : ℕ => (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1)) atTop (nhds 0) := by
    have hcomb := (((h2.const_mul 2).add (h1.const_mul 2)).sub h0).mul_const r
    simpa [pow_succ, add_mul, sub_mul, mul_assoc] using
      hcomb.congr (fun N => by simp [pow_succ]; ring)
  have htC : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ (N + 2)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (h2.mul_const (r ^ 2)).congr (fun N => by simp [pow_succ]; ring)
  have hnum : Tendsto (fun N : ℕ =>
      (1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2)) / (1 - r) ^ 3)
      atTop (nhds ((1 + r) / (1 - r) ^ 3)) := by
    simpa using (((tendsto_const_nhds.sub htA).add htB).sub htC).div_const ((1 - r) ^ 3)
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_sq_mul_pow r N, mul_div_cancel_left₀ _ hne]

/-- Tao's `Pascal` weight on `ℕ`: `(b - 1) / 2 ^ b` for `b ≥ 2`, `0` otherwise. -/
def pascalW (b : ℕ) : ℝ :=
  if 2 ≤ b then ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b else 0

theorem pascalW_nonneg (b : ℕ) : 0 ≤ pascalW b := by
  unfold pascalW
  split_ifs <;> positivity

@[simp] theorem pascalW_zero : pascalW 0 = 0 := by unfold pascalW; norm_num

@[simp] theorem pascalW_one : pascalW 1 = 0 := by unfold pascalW; norm_num

@[simp] theorem pascalW_three : pascalW 3 = 1 / 4 := by unfold pascalW; norm_num

theorem hasSum_pascalW : HasSum pascalW 1 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalW i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => pascalW (k + 2)) =
      fun k => (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    ext k
    unfold pascalW
    rw [if_pos (by omega), pow_add]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hbase using 1
  norm_num

theorem hasSum_mul_pascalW : HasSum (fun b : ℕ => (b : ℝ) * pascalW b) 4 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * pascalW i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * pascalW (k + 2)) =
      fun k => (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) +
        (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    ext k
    unfold pascalW
    rw [if_pos (by omega), pow_add]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    push_cast
    ring
  rw [hfn]
  have hsq := (hasSum_coe_add_one_sq_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hlin := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hsq.add hlin using 1
  norm_num

/-- Tao's conditioned distribution `Pascal'` on `ℕ`: `Pascal` conditioned on `b ≠ 3`. -/
def pascalPrimeW (b : ℕ) : ℝ :=
  if b = 3 then 0 else (4 / 3 : ℝ) * pascalW b

theorem pascalPrimeW_nonneg (b : ℕ) : 0 ≤ pascalPrimeW b := by
  unfold pascalPrimeW
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (pascalW_nonneg b)

@[simp] theorem pascalPrimeW_three : pascalPrimeW 3 = 0 := by unfold pascalPrimeW; simp

@[simp] theorem pascalPrimeW_two : pascalPrimeW 2 = 1 / 3 := by
  unfold pascalPrimeW pascalW; norm_num

@[simp] theorem pascalPrimeW_four : pascalPrimeW 4 = 1 / 4 := by
  unfold pascalPrimeW pascalW; norm_num

@[simp] theorem pascalPrimeW_five : pascalPrimeW 5 = 1 / 6 := by
  unfold pascalPrimeW pascalW; norm_num

theorem pascalW_eq_split (b : ℕ) :
    pascalW b = (3 / 4 : ℝ) * pascalPrimeW b + (if b = 3 then (1 / 4 : ℝ) else 0) := by
  unfold pascalPrimeW
  split_ifs with hb
  · subst hb; simp
  · ring

theorem hasSum_pascalPrimeW : HasSum pascalPrimeW 1 := by
  have hsplit : pascalPrimeW =
      fun b : ℕ => (4 / 3 : ℝ) * (pascalW b - if b = 3 then (1 / 4 : ℝ) else 0) := by
    ext b
    rw [pascalW_eq_split b]
    ring
  rw [hsplit]
  have h3 : HasSum (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) else 0) (1 / 4) := hasSum_ite_eq 3 (1 / 4)
  convert (hasSum_pascalW.sub h3).mul_left (4 / 3 : ℝ) using 1
  norm_num

theorem hasSum_mul_pascalPrimeW : HasSum (fun b : ℕ => (b : ℝ) * pascalPrimeW b) (13 / 3) := by
  have hsplit : (fun b : ℕ => (b : ℝ) * pascalPrimeW b) =
      fun b : ℕ => (4 / 3 : ℝ) * ((b : ℝ) * pascalW b - if b = 3 then (3 / 4 : ℝ) else 0) := by
    ext b
    rw [pascalW_eq_split b]
    by_cases hb : b = 3
    · subst hb; norm_num
    · simp [hb]; ring
  rw [hsplit]
  have h3 : HasSum (fun b : ℕ => if b = 3 then (3 / 4 : ℝ) else 0) (3 / 4) := hasSum_ite_eq 3 (3 / 4)
  convert (hasSum_mul_pascalW.sub h3).mul_left (4 / 3 : ℝ) using 1
  norm_num

/-- Exponential moment bound at `ρ = 25 / 24`: `(3/4) * ∑ b, pascalPrimeW b * (25 / 24) ^ b ≤ 9 / 10`. -/
private theorem hasSum_pascalPrimeW_exp :
    ∃ M : ℝ, HasSum (fun b : ℕ => pascalPrimeW b * (25 / 24 : ℝ) ^ b) M ∧ (3 / 4 : ℝ) * M ≤ 9 / 10 := by
  set rho : ℝ := 25 / 24
  have hpas_rho : HasSum (fun b : ℕ => pascalW b * rho ^ b) (625 / 529) := by
    rw [← hasSum_nat_add_iff' 2]
    have h01 : ∑ i ∈ Finset.range 2, pascalW i * rho ^ i = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, sub_zero]
    have hfn : (fun k : ℕ => pascalW (k + 2) * rho ^ (k + 2)) =
        fun k => (625 / 2304 : ℝ) * (((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ k) := by
      ext k
      unfold pascalW
      rw [if_pos (by omega)]
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]
      dsimp [rho]
      calc
        ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) * (25 / 24 : ℝ) ^ (k + 2)
          = ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (25 / 24 : ℝ)) ^ (k + 2) := by rw [mul_pow]; ring
        _ = ((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ (k + 2) := by norm_num
        _ = (625 / 2304 : ℝ) * (((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ k) := by rw [pow_add]; norm_num; ring
    rw [hfn]
    have hsum := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 25 / 48)
      (by norm_num : (25 / 48 : ℝ) < 1)).mul_left (625 / 2304 : ℝ)
    convert hsum using 1
    norm_num
  have h3 : HasSum (fun b : ℕ => (if b = 3 then (1 / 4 : ℝ) else 0) * rho ^ b)
      ((1 / 4 : ℝ) * rho ^ 3) := by
    have h3' := hasSum_ite_eq 3 ((1 / 4 : ℝ) * rho ^ 3)
    convert h3' using 1
    ext b
    split_ifs with hb
    · subst hb; rfl
    · simp
  have hprime_fn : (fun b : ℕ => pascalPrimeW b * rho ^ b) =
      fun b => (4 / 3 : ℝ) * (pascalW b * rho ^ b - (if b = 3 then (1 / 4 : ℝ) else 0) * rho ^ b) := by
    ext b
    rw [pascalW_eq_split b]
    by_cases hb : b = 3
    · subst hb; simp [pascalPrimeW]
    · simp [hb]; ring
  set M : ℝ := (4 / 3 : ℝ) * (625 / 529 - (1 / 4 : ℝ) * rho ^ 3)
  refine ⟨M, ?_, ?_⟩
  · rw [hprime_fn]
    exact (hpas_rho.sub h3).mul_left (4 / 3 : ℝ)
  · dsimp [M, rho]
    norm_num

/-- Exact finite-range swap for Cauchy partial sums on `ℕ`. -/
private theorem sum_range_conv_swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ L ∈ Finset.range N, ∑ a ∈ Finset.range (L + 1), f a * g (L - a) =
      ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : ∑ a ∈ Finset.range (N + 1), f a * ∑ b ∈ Finset.range (N + 1 - a), g b =
        (∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N + 1 - a), g b) +
          f N * ∑ b ∈ Finset.range (N + 1 - N), g b := Finset.sum_range_succ _ N
    rw [hsplit]
    have hrest : ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N + 1 - a), g b =
        (∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b) +
          ∑ a ∈ Finset.range N, f a * g (N - a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haN : a < N := Finset.mem_range.mp ha
      rw [show N + 1 - a = (N - a) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [hrest, Finset.sum_range_succ (fun a => f a * g (N - a))]
    simp [Nat.sub_self]
    ring

/-- Nonnegative Cauchy convolution preserves `HasSum`. -/
private theorem hasSum_conv_of_nonneg {f g : ℕ → ℝ} {A B : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun L : ℕ => ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (A * B) := by
  have hten_f : Tendsto (fun M : ℕ => ∑ a ∈ Finset.range M, f a) atTop (nhds A) := hf.tendsto_sum_nat
  have hten_g : Tendsto (fun M : ℕ => ∑ b ∈ Finset.range M, g b) atTop (nhds B) := hg.tendsto_sum_nat
  have hten_half : Tendsto (fun N : ℕ => (∑ a ∈ Finset.range (N / 2), f a) *
      (∑ b ∈ Finset.range (N / 2), g b)) atTop (nhds (A * B)) := by
    have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨2 * M, fun N hN => by omega⟩
    exact (hten_f.comp hdiv).mul (hten_g.comp hdiv)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun L => Finset.sum_nonneg fun a _ => mul_nonneg (hf_nn a) (hg_nn _))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hten_half tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · rw [sum_range_conv_swap, Finset.sum_mul]
    have hsub : Finset.range (N / 2) ⊆ Finset.range N := Finset.range_mono (by omega)
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      mul_nonneg (hf_nn a) (Finset.sum_nonneg fun b _ => hg_nn b))
    have ha_lt : a < N / 2 := Finset.mem_range.mp ha
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun b _ _ => hg_nn b) (hf_nn a)
  · rw [sum_range_conv_swap]
    have hsum_g_le : ∀ M, ∑ b ∈ Finset.range M, g b ≤ B := fun M =>
      (hg.summable.sum_le_tsum _ fun b _ => hg_nn b).trans_eq hg.tsum_eq
    have hsum_f_le : ∑ a ∈ Finset.range N, f a ≤ A :=
      (hf.summable.sum_le_tsum (Finset.range N) fun a _ => hf_nn a).trans_eq hf.tsum_eq
    have hB_nn : 0 ≤ B := hg.nonneg hg_nn
    calc
      ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b
        ≤ ∑ a ∈ Finset.range N, f a * B :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsum_g_le _) (hf_nn a)
      _ = (∑ a ∈ Finset.range N, f a) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_right hsum_f_le hB_nn

/-- Linear-weighted nonnegative Cauchy convolution: `∑ L, L * (f * g)(L) = μ_f * B + A * μ_g`. -/
private theorem hasSum_mul_conv_of_nonneg {f g : ℕ → ℝ} {A B μf μg : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf : HasSum f A) (hg : HasSum g B)
    (hmf : HasSum (fun n : ℕ => (n : ℝ) * f n) μf)
    (hmg : HasSum (fun n : ℕ => (n : ℝ) * g n) μg) :
    HasSum (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (μf * B + A * μg) := by
  have hfn : (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) =
      fun L => (∑ a ∈ Finset.range (L + 1), ((a : ℝ) * f a) * g (L - a)) +
        ∑ a ∈ Finset.range (L + 1), f a * (((L - a : ℕ) : ℝ) * g (L - a)) := by
    ext L
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hcast : (L : ℝ) = (a : ℝ) + ((L - a : ℕ) : ℝ) := by exact_mod_cast (by omega : L = a + (L - a))
    rw [hcast]
    ring
  rw [hfn]
  have h1 := hasSum_conv_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (hf_nn n)) hg_nn hmf hg
  have h2 := hasSum_conv_of_nonneg hf_nn (fun n => mul_nonneg (Nat.cast_nonneg n) (hg_nn n)) hf hmg
  exact h1.add h2

/-- Exact `r`-fold convolution of `Pascal'` on `ℕ`: probability that `r` independent `Pascal'` steps sum to `L`. -/
def pascalPrimeConv : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | r + 1, L => ∑ b ∈ Finset.range (L + 1), pascalPrimeW b * pascalPrimeConv r (L - b)

@[simp] theorem pascalPrimeConv_zero_zero : pascalPrimeConv 0 0 = 1 := by simp [pascalPrimeConv]

@[simp] theorem pascalPrimeConv_one_eq (L : ℕ) : pascalPrimeConv 1 L = pascalPrimeW L := by
  unfold pascalPrimeConv
  rw [Finset.sum_eq_single L]
  · simp
  · intro b hb_mem hb
    have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
    have hsub : L - b ≠ 0 := by omega
    simp [pascalPrimeConv, hsub]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) hnot

theorem pascalPrimeConv_nonneg (r L : ℕ) : 0 ≤ pascalPrimeConv r L := by
  induction r generalizing L with
  | zero => unfold pascalPrimeConv; split_ifs <;> norm_num
  | @succ r ih =>
    unfold pascalPrimeConv
    exact Finset.sum_nonneg fun b _ => mul_nonneg (pascalPrimeW_nonneg b) (ih _)

theorem pascalPrimeConv_support {r L : ℕ} (h : pascalPrimeConv r L ≠ 0) : 2 * r ≤ L := by
  induction r generalizing L with
  | zero => simp
  | @succ r ih =>
    unfold pascalPrimeConv at h
    obtain ⟨b, hb_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
    have hpw : pascalPrimeW b ≠ 0 := left_ne_zero_of_mul hterm
    have hconv : pascalPrimeConv r (L - b) ≠ 0 := right_ne_zero_of_mul hterm
    have hb2 : 2 ≤ b := by
      unfold pascalPrimeW pascalW at hpw
      by_contra hlt
      simp [show ¬ 2 ≤ b by omega] at hpw
    have hr := ih hconv
    omega

theorem hasSum_pascalPrimeConv (r : ℕ) : HasSum (pascalPrimeConv r) 1 := by
  induction r with
  | zero =>
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    ext L; simp [pascalPrimeConv, eq_comm]
  | @succ r ih =>
    have hconv := hasSum_conv_of_nonneg pascalPrimeW_nonneg (pascalPrimeConv_nonneg r)
      hasSum_pascalPrimeW ih
    have hfn : pascalPrimeConv (r + 1) =
        fun L => ∑ a ∈ Finset.range (L + 1), pascalPrimeW a * pascalPrimeConv r (L - a) := rfl
    rw [hfn]
    simpa [mul_one] using hconv

theorem hasSum_mul_pascalPrimeConv (r : ℕ) :
    HasSum (fun L : ℕ => (L : ℝ) * pascalPrimeConv r L) ((r : ℝ) * (13 / 3)) := by
  induction r with
  | zero =>
    have hz : (fun L : ℕ => (L : ℝ) * pascalPrimeConv 0 L) = fun _ => 0 := by
      ext L
      by_cases hL : L = 0 <;> simp [pascalPrimeConv, hL]
    rw [hz]
    simpa using hasSum_zero
  | @succ r ih =>
    have hconv := hasSum_mul_conv_of_nonneg pascalPrimeW_nonneg (pascalPrimeConv_nonneg r)
      hasSum_pascalPrimeW (hasSum_pascalPrimeConv r) hasSum_mul_pascalPrimeW ih
    have hfn : (fun L : ℕ => (L : ℝ) * pascalPrimeConv (r + 1) L) =
        fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), pascalPrimeW a * pascalPrimeConv r (L - a) := rfl
    rw [hfn]
    convert hconv using 1
    push_cast; ring

/-- Exponential Chernoff bound on `pascalPrimeConv r L` at `ρ = 25 / 24`. -/
private theorem pascalPrimeConv_mul_exp_le :
    ∃ M : ℝ, 0 ≤ M ∧ (3 / 4 : ℝ) * M ≤ 9 / 10 ∧
      ∀ r L : ℕ, pascalPrimeConv r L * (25 / 24 : ℝ) ^ L ≤ M ^ r := by
  obtain ⟨M, hM_sum, hM_bd⟩ := hasSum_pascalPrimeW_exp
  have hM_nn : 0 ≤ M := hM_sum.nonneg fun b => mul_nonneg (pascalPrimeW_nonneg b) (by positivity)
  refine ⟨M, hM_nn, hM_bd, fun r => ?_⟩
  induction r with
  | zero =>
    intro L
    unfold pascalPrimeConv
    split_ifs with hL <;> simp [hL]
  | @succ r ih =>
    intro L
    unfold pascalPrimeConv
    rw [Finset.sum_mul]
    have hterm_le : ∀ b ∈ Finset.range (L + 1),
        pascalPrimeW b * pascalPrimeConv r (L - b) * (25 / 24 : ℝ) ^ L ≤
          (pascalPrimeW b * (25 / 24 : ℝ) ^ b) * M ^ r := by
      intro b hb_mem
      have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
      have hpow : (25 / 24 : ℝ) ^ L = (25 / 24 : ℝ) ^ b * (25 / 24 : ℝ) ^ (L - b) := by
        rw [← pow_add, Nat.add_sub_of_le hb_le]
      rw [hpow]
      have h1 : pascalPrimeW b * pascalPrimeConv r (L - b) * ((25 / 24 : ℝ) ^ b * (25 / 24 : ℝ) ^ (L - b)) =
          (pascalPrimeW b * (25 / 24 : ℝ) ^ b) * (pascalPrimeConv r (L - b) * (25 / 24 : ℝ) ^ (L - b)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (ih (L - b)) (mul_nonneg (pascalPrimeW_nonneg b) (by positivity))
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [← Finset.sum_mul]
    have hsum_le : ∑ b ∈ Finset.range (L + 1), pascalPrimeW b * (25 / 24 : ℝ) ^ b ≤ M :=
      (hM_sum.summable.sum_le_tsum _ fun b _ => mul_nonneg (pascalPrimeW_nonneg b) (by positivity)).trans_eq
        hM_sum.tsum_eq
    simpa [pow_succ'] using mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hM_nn r)

/-- Tao's 2D holding-time PMF `Hold = (j, b_{[1,j]})` on `ℤ²` (`j ≥ 1`, `L ≥ 3`). -/
def holdPMF (v : Fin 2 → ℤ) : ℝ :=
  if 1 ≤ v 0 ∧ 3 ≤ v 1 then
    (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (v 0 - 1).toNat *
      pascalPrimeConv (v 0 - 1).toNat (v 1 - 3).toNat
  else 0

theorem holdPMF_nonneg (v : Fin 2 → ℤ) : 0 ≤ holdPMF v := by
  unfold holdPMF
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pascalPrimeConv_nonneg _ _)
  · exact le_rfl

theorem holdPMF_support {v : Fin 2 → ℤ} (h : holdPMF v ≠ 0) :
    1 ≤ v 0 ∧ 3 ≤ v 1 ∧ 2 * v 0 + 1 ≤ v 1 := by
  unfold holdPMF at h
  split_ifs at h with hv
  · have hconv : pascalPrimeConv (v 0 - 1).toNat (v 1 - 3).toNat ≠ 0 := right_ne_zero_of_mul h
    have hsup := pascalPrimeConv_support hconv
    refine ⟨hv.1, hv.2, ?_⟩
    omega
  · contradiction

theorem tsum_hold_subtype {f : (Fin 2 → ℤ) → ℝ}
    (hf_zero : ∀ v, ¬ (1 ≤ v 0 ∧ 3 ≤ v 1) → f v = 0) :
    ∑' v : Fin 2 → ℤ, f v =
      ∑' p : ℕ × ℕ, f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] := by
  have h1 : ∑' v : Fin 2 → ℤ, f v = ∑' x : {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}, f x.1 :=
    (tsum_congr fun v => by
      dsimp [Set.indicator]
      split_ifs with hv
      · rfl
      · exact hf_zero v hv).trans (tsum_subtype {v : Fin 2 → ℤ | 1 ≤ v 0 ∧ 3 ≤ v 1} f).symm
  rw [h1, ← holdSupportEquiv.tsum_eq]
  rfl

/-- Helper lemma: finite sum over `ℕ × ℕ` of a nonnegative summable fibered product. -/
private theorem hasSum_hold_fibers {A S : ℝ} (w : ℕ → ℝ) (hw_nn : ∀ r, 0 ≤ w r)
    (f : ℕ → ℕ → ℝ) (hf_nn : ∀ r L, 0 ≤ f r L)
    {M : ℕ → ℝ} (hf_sum : ∀ r, HasSum (f r) (M r))
    (hm_sum : HasSum (fun r => w r * M r) S) :
    HasSum (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) S := by
  have hrow : ∀ r : ℕ, HasSum (fun L : ℕ => w r * f r L) (w r * M r) := fun r =>
    (hf_sum r).mul_left (w r)
  have hrow_sum : ∀ r : ℕ, Summable (fun L : ℕ => w r * f r L) := fun r => (hrow r).summable
  have htot_sum : Summable (fun r : ℕ => ∑' L : ℕ, w r * f r L) := by
    simpa [fun r => (hrow r).tsum_eq] using hm_sum.summable
  have hprod : Summable (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (hw_nn p.1) (hf_nn p.1 p.2)).mpr
      ⟨hrow_sum, htot_sum⟩
  refine hprod.hasSum_iff.mpr ?_
  rw [hprod.tsum_prod' hrow_sum]
  simp_rw [fun r => (hrow r).tsum_eq]
  exact hm_sum.tsum_eq

theorem holdPMF_isDiscretePMF : IsDiscretePMF 2 holdPMF := by
  refine ⟨holdPMF_nonneg, ?_⟩
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hgeom : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * 1) 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
    convert hg using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    pascalPrimeConv pascalPrimeConv_nonneg hasSum_pascalPrimeConv hgeom
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp

/-- Helper identity for `∑ r, (1/4) * (3/4)^r * r = 3`. -/
private theorem hasSum_geom4_coe_mul :
    HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (r : ℝ)) 3 := by
  have h1 := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hdiff := h1.sub h0
  have hfn : (fun r : ℕ => (1 / 4 : ℝ) * (((r + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r) -
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r) = fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (r : ℝ) := by
    ext r; push_cast; ring
  rw [hfn] at hdiff
  convert hdiff using 1
  norm_num

theorem holdPMF_mean_zero : pmfMean holdPMF 0 = 4 := by
  unfold pmfMean
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hm : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * ((r : ℝ) + 1)) 4 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
    convert hasSum_geom4_coe_mul.add hg using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    (fun r L => ((r : ℝ) + 1) * pascalPrimeConv r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConv_nonneg r L))
    (fun r => by
      simpa [mul_one] using (hasSum_pascalPrimeConv r).mul_left ((r : ℝ) + 1))
    hm
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp; ring

theorem holdPMF_mean_one : pmfMean holdPMF 1 = 16 := by
  unfold pmfMean
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hm : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * ((r : ℝ) * (13 / 3) + 3)) 16 := by
    have hA := hasSum_geom4_coe_mul.mul_left (13 / 3 : ℝ)
    have hB := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (3 / 4 : ℝ)
    convert hA.add hB using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    (fun r L => ((L : ℝ) + 3) * pascalPrimeConv r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConv_nonneg r L))
    (fun r => by
      have h1 := hasSum_mul_pascalPrimeConv r
      have h2 := (hasSum_pascalPrimeConv r).mul_left (3 : ℝ)
      convert h1.add h2 using 1
      · ext L; ring
      · ring)
    hm
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp; ring

theorem holdPMF_hasExpTail :
    HasExpTail holdPMF (Real.log (25 / 24) / 2) ((1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3) := by
  set c₀ : ℝ := Real.log (25 / 24) / 2
  set C₀ : ℝ := (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨hc₀_pos, hC₀_pos, fun v => ?_⟩
  by_cases hv : holdPMF v = 0
  · rw [hv]
    exact mul_nonneg hC₀_pos.le (Real.exp_pos _).le
  · obtain ⟨hv0, hv1, hv_sup⟩ := holdPMF_support hv
    obtain ⟨M, hM_nn, hM_bd, hconv_bd⟩ := pascalPrimeConv_mul_exp_le
    set r : ℕ := (v 0 - 1).toNat
    set S : ℕ := (v 1 - 3).toNat
    have hr_cast : (r : ℤ) + 1 = v 0 := by dsimp [r]; omega
    have hS_cast : (S : ℤ) + 3 = v 1 := by dsimp [S]; omega
    have hnorm_le : intVecL2Norm v ≤ 2 * (v 1 : ℝ) := by
      have hv_le : (v 0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : v 0 ≤ v 1)
      have hv0_nn : (0 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 0)
      have hv1_nn : (0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 1)
      unfold intVecL2Norm vecL2Norm
      rw [Fin.sum_univ_two]
      have hsq : (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 ≤ (2 * (v 1 : ℝ)) ^ 2 := by nlinarith
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by linarith)])
    have hexp_ge : ((25 / 24 : ℝ) ^ (S + 3))⁻¹ ≤ Real.exp (-c₀ * intVecL2Norm v) := by
      have hv1_eq : (v 1 : ℝ) = ((S + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : v 1 = (S : ℤ) + 3)
      have harg : -(2 * c₀ * ((S + 3 : ℕ) : ℝ)) ≤ -c₀ * intVecL2Norm v := by
        rw [← hv1_eq]
        nlinarith [hc₀_pos]
      refine le_trans ?_ (Real.exp_le_exp.mpr harg)
      have h2c : 2 * c₀ = Real.log (25 / 24) := by dsimp [c₀]; ring
      rw [h2c]
      have hneg : -(Real.log (25 / 24) * ((S + 3 : ℕ) : ℝ)) = -(((S + 3 : ℕ) : ℝ) * Real.log (25 / 24)) := by
        ring
      rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hconv_rS := hconv_bd r S
    have hpow_r : ((3 / 4 : ℝ) * M) ^ r ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by norm_num) hM_nn) (le_trans hM_bd (by norm_num))
    have hhold_eq : holdPMF v = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * pascalPrimeConv r S := by
      unfold holdPMF
      simp [hv0, hv1, r, S]
    rw [hhold_eq]
    have hpos_pow : (0 : ℝ) < (25 / 24 : ℝ) ^ S := by positivity
    calc
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * pascalPrimeConv r S
        ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (M ^ r * ((25 / 24 : ℝ) ^ S)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_mul_inv_iff₀ hpos_pow).mpr (by simpa [mul_comm] using hconv_rS)
      _ = (1 / 4 : ℝ) * ((3 / 4 : ℝ) * M) ^ r * ((25 / 24 : ℝ) ^ S)⁻¹ := by
          rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) * 1 * ((25 / 24 : ℝ) ^ S)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r (by norm_num)) (by positivity)
      _ = C₀ * ((25 / 24 : ℝ) ^ (S + 3))⁻¹ := by
          dsimp [C₀]; rw [pow_add]; field_simp
      _ ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v) := mul_le_mul_of_nonneg_left hexp_ge hC₀_pos.le

theorem holdPMF_isNonDegenerate : IsNonDegenerate holdPMF := by
  have hp0 : holdPMF ![1, 3] ≠ 0 := by unfold holdPMF; norm_num
  have hp1 : holdPMF ![2, 5] ≠ 0 := by unfold holdPMF; norm_num
  have hp2 : holdPMF ![2, 7] ≠ 0 := by unfold holdPMF; norm_num
  have hp3 : holdPMF ![2, 8] ≠ 0 := by unfold holdPMF; norm_num
  rintro ⟨H, a, hne_top, hmem⟩
  have h0 := hmem _ hp0
  have h1 := hmem _ hp1
  have h2 := hmem _ hp2
  have h3 := hmem _ hp3
  have he1 : ![0, 1] ∈ H := by
    convert H.sub_mem h3 h2 using 1
    ext i; fin_cases i <;> simp
  have he0 : ![1, 0] ∈ H := by
    have hdiff := H.sub_mem h1 h0
    have hsub := H.sub_mem hdiff (H.zsmul_mem he1 2)
    convert hsub using 1
    ext i; fin_cases i <;> simp
  apply hne_top
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • ![(1 : ℤ), 0] + x 1 • ![(0 : ℤ), 1] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact H.add_mem (H.zsmul_mem he0 (x 0)) (H.zsmul_mem he1 (x 1))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7PascalCore.lean | Approved | 2026-12-07 -/
