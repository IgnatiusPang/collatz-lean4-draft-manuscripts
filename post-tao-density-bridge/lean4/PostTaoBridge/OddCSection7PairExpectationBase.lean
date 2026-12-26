/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PostTaoBridge.TwistedComplexZModFourier

/-!
# Odd-`c` Section 7 Pair-Sum Expectation & Diagonal Truncation Base (`PT #285`)

Standalone `c`-independent real pair-sum geometric expectation infrastructure ported from the
bottom half of `CollatzAnalytic.Section7TriangleGeometry` and the diagonal truncation helper of
`CollatzAnalytic.Section7WhiteContraction`, reusing `geomExpect` from `TwistedComplexZModFourier`
with zero duplicated definitions or private helpers:

1. **`geomPairExpect` & `geomPairTupleExpect`:**
   Real pair-sum `c = a₁ + a₂` expectation `∑_{s ≥ 0} (s + 1) * 2^(-(s+2)) * g (s + 2)` and its
   iterated `m`-tuple extension, with summability, normalisation `geomPairExpect_const_one`,
   linearity `geomPairExpect_mul_left`, non-negativity, and uniform upper bounds.
2. **`sum_diag_eq_tri`, `summable_half_pow_shift`, & `tsum_half_pow_succ_one`:**
   Diagonal-to-triangle summation identity over any `AddCommMonoid` and geometric tail bounds.
3. **`pair_sq_sub_sqTrunc_le`, `pair_sqTrunc_sub_tri_le`, & `norm_geomExpect_pair_le_diag`:**
   Exact complex double-`geomExpect` square-to-triangle truncation bounds yielding the diagonal
   triangle inequality `‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤ ∑' s, ...`.
4. **`pair_expectation_normalisation_witness`:**
   Verifies exact leading weights (`1/4` at `s = 0`, `1/4` at `s = 1`, `3/16` at `s = 2`) and
   `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7PairExpectationBase

open scoped BigOperators
open PostTaoBridge.TwistedPrefixGoodInjectivity

noncomputable section

/-! ## 1. Real Pair-Sum Geometric Expectations -/

/-- Real pair-sum `d = a₁ + a₂` expectation `∑_{s ≥ 0} (s + 1) * 2^(-(s+2)) * g (s + 2)`. -/
def geomPairExpect (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)

/-- Iterated i.i.d. pair-sum expectation over `m`-tuples `List ℕ` (`d_j ≥ 2`). -/
def geomPairTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomPairExpect (fun d => geomPairTupleExpect m (fun ds => G (d :: ds)))

theorem summable_diag_pair_weights (K : ℝ) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * K) := by
  have h1 : Summable (fun s : ℕ => (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
    have hpow : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
      have hratio : Summable (fun s : ℕ => (s : ℝ) * (1 / 2 : ℝ) ^ s) := by
        have hdom : Summable (fun s : ℕ => 2 * (3 / 4 : ℝ) ^ s) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
        refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
        have hlin : (s : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ s := by
          induction s with
          | zero => norm_num
          | succ s ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (s : ℝ) * (1 / 2 : ℝ) ^ s
            ≤ (2 * (3 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
      have hconst : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [add_mul, one_mul] using hratio.add hconst
    exact hpow.mul_left (|K| / 4)
  refine Summable.of_norm_bounded_eventually_nat h1 (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 2)), pow_add]
  have heq : ((s + 1 : ℝ) * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ 2)) * |K| =
      (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s) := by ring
  exact le_of_eq heq

theorem geomPairExpect_const_one : geomPairExpect (fun _ => 1) = 1 := by
  unfold geomPairExpect
  have hdiag : ∀ M : ℕ,
      ∑ s ∈ Finset.range M, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2) =
        1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show M + 1 + 1 = M + 2 by omega, pow_succ']
      push_cast; ring
  have hsumm : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (1 : ℝ)) :=
    summable_diag_pair_weights 1
  have htend := hsumm.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun M : ℕ => 1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun M : ℕ => (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1))
        Filter.atTop (nhds 0) := by
      have hdom : ∀ M : ℕ, 0 ≤ (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ∧
          (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ 2 * (3 / 4 : ℝ) ^ M := by
        intro M
        refine ⟨by positivity, ?_⟩
        have hlin : (M + 2 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ M := by
          induction M with
          | zero => norm_num
          | succ M ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        calc ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1)
            ≤ (4 * (3 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (M + 1) :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ M := by
              rw [pow_succ' (1 / 2 : ℝ) M,
                show (3 / 4 : ℝ) ^ M = (3 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M by
                  rw [← mul_pow]; norm_num]
              ring
      have hgeom : Filter.Tendsto (fun M : ℕ => 2 * (3 / 4 : ℝ) ^ M) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          (2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun M => (hdom M).1) (fun M => (hdom M).2)
    simpa using tendsto_const_nhds.sub h0
  have heq_seq :
      (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1) =
        fun M : ℕ => 1 - ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1) := by
    funext M; simpa [mul_one] using hdiag M
  rw [heq_seq] at htend
  exact tendsto_nhds_unique htend htend2

theorem geomPairExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomPairExpect (fun a => c * g a) = c * geomPairExpect g := by
  unfold geomPairExpect
  have h : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (c * g (s + 2))) =
      fun s : ℕ => c * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    funext s; ring
  rw [h, tsum_mul_left]

theorem tsum_diag_pair_const (C : ℝ) :
    (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
  have h := geomPairExpect_mul_left C (fun _ => 1)
  rw [geomPairExpect_const_one, mul_one] at h
  exact h

theorem geomPairExpect_le_const (C : ℝ) (_hC : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ d, 2 ≤ d → 0 ≤ g d ∧ g d ≤ C) : geomPairExpect g ≤ C := by
  unfold geomPairExpect
  have hsum1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights C)
      (Filter.Eventually.of_forall fun s => ?_)
    have hsg := hg (s + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsg.1]
    exact mul_le_mul_of_nonneg_left hsg.2 (by positivity)
  have hts := hsum1.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hg (s + 2) (by omega)).2 (by positivity))
    (summable_diag_pair_weights C)
  exact hts.trans_eq (tsum_diag_pair_const C)

theorem geomPairExpect_nonneg (g : ℕ → ℝ) (hg : ∀ d, 2 ≤ d → 0 ≤ g d) :
    0 ≤ geomPairExpect g :=
  tsum_nonneg fun s => mul_nonneg (by positivity) (hg (s + 2) (by omega))

theorem geomPairTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ ds, ds.length = m → (∀ d ∈ ds, 2 ≤ d) → 0 ≤ G ds) :
    0 ≤ geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ hd => by simp at hd)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_nonneg _ fun d hd => ih fun ds hlen h2 => ?_
    exact hG (d :: ds) (by simp [hlen]) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ ds, ds.length = m → (∀ d ∈ ds, 2 ≤ d) → 0 ≤ G ds ∧ G ds ≤ C) :
    geomPairTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ hd => by simp at hd)).2
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_le_const C hC _ fun d hd => ?_
    refine ⟨geomPairTupleExpect_nonneg ?_, ih _ ?_⟩
    · intro ds hlen h2
      exact (hG (d :: ds) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
    · intro ds hlen h2
      exact hG (d :: ds) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

/-! ## 2. Diagonal Summation & Geometric Tail Bounds -/

theorem sum_diag_eq_tri {α : Type*} [AddCommMonoid α] (M : ℕ) (G : ℕ → ℕ → α) :
    ∑ s ∈ Finset.range M, ∑ i ∈ Finset.range (s + 1), G i (s - i) =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit_left :
        ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M + 1 - k₁), G k₁ k₂ =
          (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂) +
            ∑ k₁ ∈ Finset.range M, G k₁ (M - k₁) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      have hk_lt : k₁ < M := Finset.mem_range.mp hk₁
      rw [show M + 1 - k₁ = (M - k₁) + 1 by omega, Finset.sum_range_succ]
    have htail_m : ∑ k₂ ∈ Finset.range (M + 1 - M), G M k₂ = G M 0 := by
      rw [show M + 1 - M = 1 by omega, Finset.sum_range_one]
    have hdiag_split : ∑ i ∈ Finset.range (M + 1), G i (M - i) =
        (∑ i ∈ Finset.range M, G i (M - i)) + G M 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [hsplit_left, htail_m, hdiag_split, add_assoc]

theorem summable_half_pow_shift (c : ℝ) (k : ℕ) :
    Summable (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) := by
  have : (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) =
      fun r : ℕ => (c * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_add]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tsum_half_pow_succ_one : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
  have h1 : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_succ' (1 / 2 : ℝ) r]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_range_half_pow_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
    summable_half_pow_shift 1 1
  have hts : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using tsum_half_pow_succ_one
  simpa [one_mul] using (hs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq hts

theorem geomExpect_norm_le_one (f : ℕ → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖geomExpect f‖ ≤ 1 := by
  unfold geomExpect
  have hsn : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) * f (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_half_pow_shift 1 1)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)
  refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
  have hts := hsn.tsum_le_tsum (fun k => by
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)) (summable_half_pow_shift 1 1)
  have h1 : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using tsum_half_pow_succ_one
  exact hts.trans_eq h1

/-! ## 3. Square-to-Triangle Truncation & Diagonal Norm Bound -/

theorem pair_sq_sub_sqTrunc_le (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) -
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
        (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1))‖ ≤
      (1 / 2 : ℝ) ^ N := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have hinner : ∀ k₁ : ℕ,
      (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) = ∑' k₂ : ℕ, G k₁ k₂ := by
    intro k₁
    unfold geomExpect
    rw [← tsum_mul_left]
    congr 1; funext k₂
    dsimp [G]
    rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, pow_add]
    ring
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ k₁ : ℕ,
      ‖(1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) -
        ∑ k₂ ∈ Finset.range N, G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
    intro k₁
    rw [hinner k₁]
    have hsk : Summable (fun k₂ : ℕ => G k₁ k₂) := by
      refine Summable.of_norm_bounded (g := fun k₂ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₂ + (k₁ + 2)))
        (summable_half_pow_shift 1 (k₁ + 2)) fun k₂ => ?_
      rw [one_mul, show k₂ + (k₁ + 2) = k₁ + k₂ + 2 by omega]
      exact hG_bd k₁ k₂
    have hdiff_tail : (∑' k₂ : ℕ, G k₁ k₂ - ∑ k₂ ∈ Finset.range N, G k₁ k₂) =
        ∑' r : ℕ, G k₁ (r + N) := by
      rw [← hsk.sum_add_tsum_nat_add N]; ring
    rw [hdiff_tail]
    have hdom_r : Summable (fun r : ℕ => ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) :=
      summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1
    have htail_sum : Summable (fun r : ℕ => ‖G k₁ (r + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom_r
      refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    refine le_trans (norm_tsum_le_tsum_norm htail_sum) ?_
    refine le_trans (htail_sum.tsum_le_tsum (fun r => ?_) hdom_r) ?_
    · refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    · rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one,
        show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
  refine le_trans (Finset.sum_le_sum fun k₁ _ => hterm k₁) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)

theorem pair_sqTrunc_sub_tri_le (G : ℕ → ℕ → ℂ)
    (hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2)) (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂) -
      (∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)‖ ≤
      3 * (1 / 2 : ℝ) ^ N := by
  let sqTrunc : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
  let triSum : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
  have hsplit_2N :
      triSum = (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) +
        ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ :=
    (Finset.sum_range_add_sum_Ico (fun k₁ => ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)
      (by omega : N ≤ 2 * N)).symm
  have hsq_split :
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) - sqTrunc =
        ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂ := by
    dsimp [sqTrunc]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk_lt : k₁ < N := Finset.mem_range.mp hk₁
    have hcon := Finset.sum_range_add_sum_Ico (fun k₂ => G k₁ k₂) (by omega : N ≤ 2 * N - k₁)
    rw [← hcon]; ring
  rw [norm_sub_rev]
  change ‖triSum - sqTrunc‖ ≤ 3 * (1 / 2 : ℝ) ^ N
  rw [hsplit_2N, add_sub_right_comm, hsq_split]
  refine le_trans (norm_add_le _ _) ?_
  have htail1 : ‖∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤
      (1 / 2 : ℝ) ^ N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hrow : ∀ k₁, ‖∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤
        (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
      intro k₁
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂) ?_)
      have hs_ico : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) ≤
          ∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
        by_cases hle : N ≤ 2 * N - k₁
        · have hmap : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) =
              ∑ r ∈ Finset.range ((2 * N - k₁) - N),
                ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
            refine Finset.sum_bij (fun k₂ _ => k₂ - N) ?_ ?_ ?_ ?_
            · intro k₂ hk₂; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₂; omega)
            · intro a ha b hb h
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro r hr; have := Finset.mem_range.mp hr
              exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k₂ hk₂; have := Finset.mem_Ico.mp hk₂
              rw [← pow_add, show (k₁ + N + 1) + (k₂ - N + 1) = k₁ + k₂ + 2 by omega]
          rw [hmap]
          exact (summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1).sum_le_tsum _
            (fun _ _ => by positivity)
        · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
          exact tsum_nonneg fun _ => by positivity
      exact hs_ico.trans_eq (by
        rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one,
          show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add])
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)
  have htail2 : ‖∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤
      2 * (1 / 2 : ℝ) ^ N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hrow : ∀ k₁, ‖∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) := by
      intro k₁
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂) ?_)
      have hfac : ∑ k₂ ∈ Finset.range (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) =
          (1 / 2 : ℝ) ^ (k₁ + 1) * ∑ k₂ ∈ Finset.range (2 * N - k₁), (1 / 2 : ℝ) ^ (k₂ + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, pow_add]
      rw [hfac]
      exact mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le (2 * N - k₁))
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    have hmap : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
        (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
      have hbij : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
          ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + N + 1) := by
        refine Finset.sum_bij (fun k₁ _ => k₁ - N) ?_ ?_ ?_ ?_
        · intro k₁ hk₁; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₁; omega)
        · intro a ha b hb h
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro r hr; have := Finset.mem_range.mp hr
          exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k₁ hk₁; have := Finset.mem_Ico.mp hk₁; rw [Nat.sub_add_cancel this.1]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show r + N + 1 = N + (r + 1) by omega, pow_add]
    rw [hmap]
    have hle1 : (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ N :=
      mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le N)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  linarith

theorem norm_geomExpect_pair_le_diag (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) :
    ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤
      ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]; rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have houter_sum : Summable (fun k₁ : ℕ =>
      (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) := by
    refine Summable.of_norm_bounded (g := fun k₁ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₁ + 1))
      (summable_half_pow_shift 1 1) fun k₁ => ?_
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (geomExpect_norm_le_one _ fun a₂ => hF _ a₂)
  have hRHS_sum : Summable (fun s : ℕ =>
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ ≤ (s + 1 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      simpa using Finset.sum_le_sum (s := Finset.range (s + 1)) fun i _ => hF (i + 1) (s + 1 - i)
    calc (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖
        ≤ (1 / 2 : ℝ) ^ (s + 2) * (s + 1 : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1 := by ring
  let sq (N : ℕ) : ℂ :=
    ∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)
  have hsq_tend : Filter.Tendsto (fun N : ℕ => ‖sq N‖) Filter.atTop
      (nhds ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖) :=
    houter_sum.hasSum.tendsto_sum_nat.norm
  have hsq_le : ∀ N : ℕ, ‖sq N‖ ≤
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N := by
    intro N
    let sqTrunc : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
    let triSum : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
    have h1 := pair_sq_sub_sqTrunc_le F hF N
    have h2 := pair_sqTrunc_sub_tri_le G hG_bd N
    have h3 : ‖triSum‖ ≤
        ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
      have htri_eq : triSum = ∑ s ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (s + 1), G i (s - i) :=
        (sum_diag_eq_tri (2 * N) G).symm
      rw [htri_eq]
      refine le_trans (norm_sum_le _ _) ?_
      have hterm_s : ∀ s : ℕ, ‖∑ i ∈ Finset.range (s + 1), G i (s - i)‖ =
          (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
        intro s
        have hfac_s : ∑ i ∈ Finset.range (s + 1), G i (s - i) =
            (1 / 2 : ℂ) ^ (s + 2) * ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < s + 1 := Finset.mem_range.mp hi
          dsimp [G]
          rw [show i + (s - i) + 2 = s + 2 by omega, show s - i + 1 = s + 1 - i by omega]
        rw [hfac_s, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      simp_rw [hterm_s]
      exact hRHS_sum.sum_le_tsum (Finset.range (2 * N)) (fun _ _ => by positivity)
    have hnorm_sq_tri : ‖sq N‖ ≤ ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by
      calc ‖sq N‖ = ‖(sq N - sqTrunc) + ((sqTrunc - triSum) + triSum)‖ := by ring_nf
        _ ≤ ‖sq N - sqTrunc‖ + ‖(sqTrunc - triSum) + triSum‖ := norm_add_le _ _
        _ ≤ ‖sq N - sqTrunc‖ + (‖sqTrunc - triSum‖ + ‖triSum‖) :=
            add_le_add le_rfl (norm_add_le _ _)
        _ = ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by ring
    change ‖sq N - sqTrunc‖ ≤ (1 / 2 : ℝ) ^ N at h1
    change ‖sqTrunc - triSum‖ ≤ 3 * (1 / 2 : ℝ) ^ N at h2
    linarith
  have hRHS_tend : Filter.Tendsto (fun N : ℕ =>
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N)
      Filter.atTop
      (nhds (∑' s : ℕ,
        (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (4 : ℝ)
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hsq_tend hRHS_tend (Filter.Eventually.of_forall hsq_le)

/-! ## 4. Principal Summary & Normalisation Witness -/

/-- **PT `#285` (`odd_c_section7_pair_expectation_core`):**
Bundles the real pair-sum geometric expectation normalisation, tuple bounds, diagonal-to-triangle
summation identity, diagonal norm bound for double `geomExpect`, and exact leading pair weights
(`s = 0 ↦ 1/4`, `s = 1 ↦ 1/4`, `s = 2 ↦ 3/16`). -/
theorem odd_c_section7_pair_expectation_core :
    geomPairExpect (fun _ => 1) = 1 ∧
    (∀ (m : ℕ) (C : ℝ), 0 ≤ C → ∀ G : List ℕ → ℝ,
      (∀ ds, ds.length = m → (∀ d ∈ ds, 2 ≤ d) → 0 ≤ G ds ∧ G ds ≤ C) →
      geomPairTupleExpect m G ≤ C) ∧
    (∀ (F : ℕ → ℕ → ℂ), (∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) →
      ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤
        ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) *
          ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) ∧
    (((0 : ℝ) + 1) * (1 / 2 : ℝ) ^ 2 = 1 / 4 ∧
      ((1 : ℝ) + 1) * (1 / 2 : ℝ) ^ 3 = 1 / 4 ∧
      ((2 : ℝ) + 1) * (1 / 2 : ℝ) ^ 4 = 3 / 16) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨geomPairExpect_const_one, geomPairTupleExpect_le_const, norm_geomExpect_pair_le_diag,
   ⟨by norm_num, by norm_num, by norm_num⟩, ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7PairExpectationBase

/- APAF Bioinformatics | OddCSection7PairExpectationBase.lean | Approved | 2026-12-26 -/
