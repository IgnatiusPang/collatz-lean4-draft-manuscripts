/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction

/-!
# `CollatzAnalytic.TwistedProposition71`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

/-- Shifted `len`-step Syracuse characteristic function twisted by `exp(i * θ * l.sum)`. -/
def syracTwistedShiftChar (θ : ℝ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  geomTupleExpect len (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ L *
        syracIterOffset (halfMod3Pow n) l))

/-- Top-level `m`-step Syracuse characteristic function at scale `3 ^ N` twisted by `exp(i * θ * l.sum)`. -/
def syracTwistedCharAt (θ : ℝ) (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l))

/-- Uniform superpolynomial Fourier decay predicate across all levels `1 ≤ N ≤ m`, primitive
    frequencies `¬ 3 ∣ ξ.val`, and real halving-sum twists `θ : ℝ`. -/
def AllLevelTwistedFourierDecay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAt θ N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

private theorem twProp71_summable_half_pow_shift (c : ℝ) (k : ℕ) :
    Summable (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) := by
  have hfn : (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) =
      fun r : ℕ => (c * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_add]; ring
  rw [hfn]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem twProp71_tsum_half_pow_succ_one :
    (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
  have hfn : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) =
      fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_succ' (1 / 2 : ℝ) r]
  rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem twProp71_sum_range_half_pow_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
    twProp71_summable_half_pow_shift 1 1
  have hts : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using twProp71_tsum_half_pow_succ_one
  simpa [one_mul] using (hs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq hts

private theorem twProp71_summable_diag_pair_weights (K : ℝ) :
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
        calc (s : ℝ) * (1 / 2 : ℝ) ^ s ≤ (2 * (3 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
      have hconst : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hadd := hratio.add hconst
      simpa [add_mul, one_mul] using hadd
    exact hpow.mul_left (|K| / 4)
  refine Summable.of_norm_bounded_eventually_nat h1 (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 2)), pow_add]
  have heq : ((s + 1 : ℝ) * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ 2)) * |K| =
      (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s) := by ring
  exact le_of_eq heq

private theorem twProp71_geomExpect_norm_le_one (f : ℕ → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖geomExpect f‖ ≤ 1 := by
  unfold geomExpect
  have hsn : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) * f (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (twProp71_summable_half_pow_shift 1 1)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)
  refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
  have hts := hsn.tsum_le_tsum (fun k => by
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)) (twProp71_summable_half_pow_shift 1 1)
  have h1 : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using twProp71_tsum_half_pow_succ_one
  exact hts.trans_eq h1

private theorem twProp71_geomTupleExpect_norm_le_one (k : ℕ) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = k → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect k G‖ ≤ 1 := by
  induction k generalizing G with
  | zero => exact hG [] rfl
  | succ k ih =>
    simp only [geomTupleExpect]
    exact twProp71_geomExpect_norm_le_one _ fun a => ih _ fun l hl => hG (a :: l) (by simp [hl])

theorem norm_syracTwistedShiftChar_le_one (θ : ℝ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftChar θ n t L len ξ‖ ≤ 1 := by
  refine twProp71_geomTupleExpect_norm_le_one len _ fun l _ => ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_stdChar, one_mul]

private theorem twProp71_geomTupleExpect_append_c (a b : ℕ) (G : List ℕ → ℂ) :
    geomTupleExpect (a + b) G =
      geomTupleExpect a (fun l₁ => geomTupleExpect b (fun l₂ => G (l₁ ++ l₂))) := by
  induction a generalizing G with
  | zero => simp only [zero_add, List.nil_append, geomTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect]
    unfold geomExpect
    congr 1; funext r; congr 1
    exact ih (fun l => G ((r + 1) :: l))

private theorem twProp71_exp_twist_add (θ : ℝ) (a b : ℕ) :
    Complex.exp (((θ * ((a + b : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ * (b : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem syracTwistedCharAt_norm_le_shift (θ : ℝ) {N m : ℕ} (hNm : N ≤ m)
    (ξ : ZMod (3 ^ N)) :
    ‖syracTwistedCharAt θ N m ξ‖ ≤ ‖syracTwistedShiftChar θ N 0 0 N ξ‖ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  let tailTwist : ℂ := geomTupleExpect r (fun l₂ =>
    Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I))
  have htail_bd : ‖tailTwist‖ ≤ 1 :=
    twProp71_geomTupleExpect_norm_le_one r _ fun l₂ _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hfac : syracTwistedCharAt θ N (N + r) ξ =
      syracTwistedShiftChar θ N 0 0 N ξ * tailTwist := by
    unfold syracTwistedCharAt syracTwistedShiftChar
    rw [twProp71_geomTupleExpect_append_c N r _]
    have hcongr :
        geomTupleExpect N (fun l₁ => geomTupleExpect r (fun l₂ =>
          Complex.exp (((θ * ((l₁ ++ l₂).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) (l₁ ++ l₂)))) =
        geomTupleExpect N (fun l₁ => tailTwist *
          (Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℝ) * Complex.I) *
            stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ 0 * (halfMod3Pow N) ^ 0 *
              syracIterOffset (halfMod3Pow N) l₁))) := by
      refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ => ?_
      have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
        norm_cast; rw [ZMod.natCast_self]
      have hin :
          (fun l₂ : List ℕ =>
            Complex.exp (((θ * ((l₁ ++ l₂).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) (l₁ ++ l₂))) =
          fun l₂ =>
            (Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ 0 * (halfMod3Pow N) ^ 0 *
                syracIterOffset (halfMod3Pow N) l₁)) *
              Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
        funext l₂
        rw [List.sum_append, twProp71_exp_twist_add, syracIterOffset_append, hl₁]
        simp [h3z]
        ring
      rw [hin, geomTupleExpect_mul_left]
      dsimp [tailTwist]
      ring
    rw [hcongr, geomTupleExpect_mul_left, mul_comm]
  rw [hfac, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) htail_bd

private theorem twProp71_sum_diag_eq_tri {α : Type*} [AddCommMonoid α] (M : ℕ) (G : ℕ → ℕ → α) :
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

private theorem twProp71_pair_sq_sub_sqTrunc_le (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1)
    (N : ℕ) :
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
      ‖(1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) - ∑ k₂ ∈ Finset.range N, G k₁ k₂‖ ≤
        (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
    intro k₁
    rw [hinner k₁]
    have hsk : Summable (fun k₂ : ℕ => G k₁ k₂) := by
      refine Summable.of_norm_bounded (g := fun k₂ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₂ + (k₁ + 2)))
        (twProp71_summable_half_pow_shift 1 (k₁ + 2)) fun k₂ => ?_
      rw [one_mul, show k₂ + (k₁ + 2) = k₁ + k₂ + 2 by omega]
      exact hG_bd k₁ k₂
    have hsp := hsk.sum_add_tsum_nat_add N
    have hdiff_tail : (∑' k₂ : ℕ, G k₁ k₂ - ∑ k₂ ∈ Finset.range N, G k₁ k₂) = ∑' r : ℕ, G k₁ (r + N) := by
      rw [← hsp]; ring
    rw [hdiff_tail]
    have hdom_r : Summable (fun r : ℕ => ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) :=
      twProp71_summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1
    have htail_sum : Summable (fun r : ℕ => ‖G k₁ (r + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom_r
      refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    refine le_trans (norm_tsum_le_tsum_norm htail_sum) ?_
    refine le_trans (htail_sum.tsum_le_tsum (fun r => ?_) hdom_r) ?_
    · refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    · rw [tsum_mul_left, twProp71_tsum_half_pow_succ_one, mul_one,
        show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
  refine le_trans (Finset.sum_le_sum fun k₁ _ => hterm k₁) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (twProp71_sum_range_half_pow_succ_le N)

private theorem twProp71_pair_sqTrunc_sub_tri_le (G : ℕ → ℕ → ℂ)
    (hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2)) (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂) -
      (∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)‖ ≤
      3 * (1 / 2 : ℝ) ^ N := by
  let sqTrunc : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
  let triSum : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
  have hsplit_2N :
      triSum = (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) +
        ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ := by
    dsimp [triSum]
    exact (Finset.sum_range_add_sum_Ico (fun k₁ => ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)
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
  have hsub_eq : triSum - sqTrunc =
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂) +
        ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ := by
    rw [hsplit_2N, add_sub_right_comm, hsq_split]
  rw [norm_sub_rev]
  change ‖triSum - sqTrunc‖ ≤ 3 * (1 / 2 : ℝ) ^ N
  rw [hsub_eq]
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
            · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro r hr; have := Finset.mem_range.mp hr
              exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k₂ hk₂
              have := Finset.mem_Ico.mp hk₂
              rw [← pow_add, show (k₁ + N + 1) + (k₂ - N + 1) = k₁ + k₂ + 2 by omega]
          rw [hmap]
          exact (twProp71_summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1).sum_le_tsum _
            (fun _ _ => by positivity)
        · have hem : Finset.Ico N (2 * N - k₁) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          rw [hem, Finset.sum_empty]
          exact tsum_nonneg fun _ => by positivity
      have htsum_eq : (∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) =
          (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
        rw [tsum_mul_left, twProp71_tsum_half_pow_succ_one, mul_one,
          show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
      exact hs_ico.trans_eq htsum_eq
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (twProp71_sum_range_half_pow_succ_le N)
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
      exact mul_le_of_le_one_right (by positivity) (twProp71_sum_range_half_pow_succ_le (2 * N - k₁))
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    have hmap : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
        (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
      have hbij : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
          ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + N + 1) := by
        refine Finset.sum_bij (fun k₁ _ => k₁ - N) ?_ ?_ ?_ ?_
        · intro k₁ hk₁; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₁; omega)
        · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro r hr; have := Finset.mem_range.mp hr
          exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k₁ hk₁; have := Finset.mem_Ico.mp hk₁; rw [Nat.sub_add_cancel this.1]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show r + N + 1 = N + (r + 1) by omega, pow_add]
    rw [hmap]
    have hle1 : (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ N :=
      mul_le_of_le_one_right (by positivity) (twProp71_sum_range_half_pow_succ_le N)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  linarith

private theorem twProp71_norm_geomExpect_pair_le_diag (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) :
    ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤
      ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]; rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have houter_sum : Summable (fun k₁ : ℕ =>
      (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) := by
    refine Summable.of_norm_bounded (g := fun k₁ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₁ + 1))
      (twProp71_summable_half_pow_shift 1 1) fun k₁ => ?_
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (twProp71_geomExpect_norm_le_one _ fun a₂ => hF _ a₂)
  have hRHS_sum : Summable (fun s : ℕ =>
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) := by
    refine Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ ≤ (s + 1 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      have := Finset.sum_le_sum (s := Finset.range (s + 1)) fun i _ => hF (i + 1) (s + 1 - i)
      simpa using this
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
    have h1 := twProp71_pair_sq_sub_sqTrunc_le F hF N
    have h2 := twProp71_pair_sqTrunc_sub_tri_le G hG_bd N
    have h3 : ‖triSum‖ ≤
        ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
      have htri_eq : triSum = ∑ s ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (s + 1), G i (s - i) :=
        (twProp71_sum_diag_eq_tri (2 * N) G).symm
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
        _ ≤ ‖sq N - sqTrunc‖ + (‖sqTrunc - triSum‖ + ‖triSum‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by ring
    change ‖sq N - sqTrunc‖ ≤ (1 / 2 : ℝ) ^ N at h1
    change ‖sqTrunc - triSum‖ ≤ 3 * (1 / 2 : ℝ) ^ N at h2
    linarith
  have hRHS_tend : Filter.Tendsto (fun N : ℕ =>
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N)
      Filter.atTop (nhds (∑' s : ℕ,
        (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (4 : ℝ)
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hsq_tend hRHS_tend (Filter.Eventually.of_forall hsq_le)

private theorem twProp71_stdChar_mul_three_pow {n t : ℕ} (ht : t ≤ n) (z : ZMod (3 ^ n)) :
    stdChar (3 ^ n) ((3 : ZMod (3 ^ n)) ^ t * z) =
      stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) z) := by
  have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  have : NeZero (3 ^ (n - t)) := ⟨pow_ne_zero (n - t) (by norm_num)⟩
  have hleft : ((3 : ZMod (3 ^ n)) ^ t * z) = ((3 ^ t * z.val : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    push_cast; rfl
  have hright : projMod3Pow n (n - t) (Nat.sub_le n t) z = (z.val : ZMod (3 ^ (n - t))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  rw [hleft, hright, stdChar_natCast_eq_pow, pow_mul, stdChar_natCast_eq_pow]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  have h3nt : ((3 ^ (n - t) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero (n - t) (by omega))
  have h3_split : ((3 ^ n : ℕ) : ℂ) = ((3 ^ t : ℕ) : ℂ) * ((3 ^ (n - t) : ℕ) : ℂ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [h3_split]
  field_simp [h3nt]

/-- **Pair-Sum Diagonal Phase Invariance (`syracTwistedShiftChar_pair_le_expect`):**
    Grouping consecutive geometric halving steps `(a₁, a₂) = (i + 1, s + 1 - i)` along fixed
    pair sums `s + 2` factors out the `i`-independent unit-modulus twist `exp(i * θ * (s + 2))`,
    leaving `geomPairFactor` identical to the untwisted case. -/
theorem syracTwistedShiftChar_pair_le_expect (θ : ℝ) (n t L m rem : ℕ) (ht : t ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftChar θ n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ *
        ‖syracTwistedShiftChar θ n (t + 2) (L + c) (2 * m + rem) ξ‖) := by
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + a₁)) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
      syracTwistedShiftChar θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp :
      syracTwistedShiftChar θ n t L (2 * (m + 1) + rem) ξ =
        geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂)) := by
    unfold syracTwistedShiftChar
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpect]
    congr 1; funext a₁; congr 1; funext a₂
    have hcongr :
        geomTupleExpect (2 * m + rem) (fun l =>
          Complex.exp (((θ * ((a₁ :: a₂ :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
              syracIterOffset (halfMod3Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpect (2 * m + rem) (fun l =>
          (Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂))) *
            (Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
                syracIterOffset (halfMod3Pow n) l))) := by
      refine geomTupleExpect_congr_len (2 * m + rem) _ _ fun l _ => ?_
      have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
      have hsum_eq : (a₁ :: a₂ :: l).sum = (a₁ + a₂) + l.sum := by
        simp [List.sum_cons, add_assoc]
      have hch : stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
            syracIterOffset (halfMod3Pow n) (a₁ :: a₂ :: l)) =
          stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
              syracIterOffset (halfMod3Pow n) l) := by
        rw [← stdChar_add, ← stdChar_add]
        congr 1
        simp only [syracIterOffset_cons, pow_add, pow_succ]
        ring
      rw [hsum_eq, twProp71_exp_twist_add, hch]
      ring
    rw [hcongr, geomTupleExpect_mul_left]
    rfl
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := by
    intro a₁ a₂
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      norm_stdChar, norm_stdChar, one_mul, one_mul, one_mul]
    exact norm_syracTwistedShiftChar_le_one θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpair_bd := twProp71_norm_geomExpect_pair_le_diag F hF_bd
  rw [← hdecomp] at hpair_bd
  have hterm_s : ∀ s : ℕ,
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ =
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (geomPairFactor n (n - t) L (s + 2) ξ *
            ‖syracTwistedShiftChar θ n (t + 2) (L + (s + 2)) (2 * m + rem) ξ‖) := by
    intro s
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
        (Complex.exp (((θ * ((s + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + (s + 2))) *
          syracTwistedShiftChar θ n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
          ∑ i ∈ Finset.range (s + 1),
            stdChar (3 ^ (n - t))
              (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < s + 1 := Finset.mem_range.mp hi
      have hpair_add : (i + 1) + (s + 1 - i) = s + 2 := by omega
      have hsum_i : L + (i + 1) + (s + 1 - i) = L + (s + 2) := by omega
      have hst : stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1))) =
          stdChar (3 ^ (n - t))
            (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
        rw [show ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1)) =
          (3 : ZMod (3 ^ n)) ^ t * (ξ * (halfMod3Pow n) ^ (L + i + 1)) by rw [add_assoc]; ring]
        exact twProp71_stdChar_mul_three_pow ht _
      dsimp [F]
      rw [hpair_add, hsum_i, hst]
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      norm_stdChar, one_mul, one_mul]
    have hk_le : n - t ≤ n := Nat.sub_le n t
    have hgf : geomPairFactor n (n - t) L (s + 2) ξ =
        ((s + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (s + 1),
          stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ := by
      unfold geomPairFactor
      have hnot_lt : ¬ (s + 2 < 2) := by omega
      simp only [hnot_lt, ↓reduceIte, hk_le, ↓reduceDIte]
      rw [show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring, show s + 2 - 1 = s + 1 by omega]
    rw [hgf]
    have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hs1_ne]
  refine hpair_bd.trans_eq ?_
  unfold geomPairExpect
  congr 1; funext s; exact hterm_s s

private theorem twProp71_tsum_diag_pair_const (C : ℝ) :
    (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
  have h := geomPairExpect_mul_left C (fun _ => 1)
  rw [geomPairExpect_const_one, mul_one] at h
  exact h

theorem geomPairExpect_white_step_bound {n k L R' : ℕ} (hk_le : k ≤ n) (hk13 : 13 ≤ k)
    (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))|)
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ R' + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hrho_le1 : whiteRho ≤ 1 := whiteRho_pos_lt_one.2.le
  have hrho_nn : 0 ≤ whiteRho := whiteRho_pos_lt_one.1.le
  let wFactor : ℕ → ℝ := fun c => if c = 3 then whiteRho else 1
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactor n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactor_nonneg n k L (s + 2) ξ
    have hgf1 := geomPairFactor_le_one n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤
        wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) := by
    intro s
    have hwf : geomPairFactor n k L (s + 2) ξ ≤ wFactor (s + 2) := by
      dsimp [wFactor]
      split_ifs with h3
      · have hs1 : s = 1 := by omega
        subst hs1
        exact geomPairFactor_white_three_le hk13 hk_le ξ hwhite
      · exact geomPairFactor_le_one _ _ _ _ _
    have hwf1 : wFactor (s + 2) ≤ 1 := by
      dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
    have hwf0 : 0 ≤ wFactor (s + 2) := by
      dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
    have hind0 := (hind_bd (s + 2) (by omega)).1
    have hrest0 := (hrest_bd (s + 2) (by omega)).1
    calc geomPairFactor n k L (s + 2) ξ * rest (s + 2)
        ≤ wFactor (s + 2) * rest (s + 2) := mul_le_mul_of_nonneg_right hwf hrest0
      _ ≤ wFactor (s + 2) * (whiteBeta ^ R' + ind (s + 2)) := mul_le_mul_of_nonneg_left (hrec s) hwf0
      _ = wFactor (s + 2) * whiteBeta ^ R' + wFactor (s + 2) * ind (s + 2) := by ring
      _ ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) :=
        add_le_add le_rfl (mul_le_of_le_one_left hind0 hwf1)
  have ha_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) :=
    Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights (whiteBeta ^ R'))
      (Filter.Eventually.of_forall fun s => by
        have hwf0 : 0 ≤ wFactor (s + 2) := by
          dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
        have hwf1 : wFactor (s + 2) ≤ 1 := by
          dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
        have hbp : 0 ≤ whiteBeta ^ R' := pow_nonneg whiteBeta_pos_lt_one.1.le R'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hwf0 hbp)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbp hwf1) (by positivity))
  have hb_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn :
      (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R') +
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) :=
    hadd_fn ▸ ha_sum.add hb_sum
  have hts := hsum_geom.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab_sum
  have hfirst : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (wFactor (s + 2) * whiteBeta ^ R')) = whiteBeta ^ (R' + 1) := by
    have hs_1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R') :=
      twProp71_summable_diag_pair_weights _
    have hsub_eq :
        (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
          fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R' -
            if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0 := by
      funext s
      by_cases hs1 : s = 1
      · subst hs1; simp [wFactor]; ring
      · have hs3 : s + 2 ≠ 3 := by omega
        simp [wFactor, hs1, hs3]
    rw [hsub_eq]
    have hs_ite : Summable (fun s : ℕ =>
        if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun b hb => by
        have hne : b ≠ 1 := fun h => hb (Finset.mem_singleton.mpr h)
        simp [hne]
    rw [hs_1.tsum_sub hs_ite, twProp71_tsum_diag_pair_const (whiteBeta ^ R'),
      tsum_ite_eq 1 _, pow_succ' whiteBeta R']
    unfold whiteBeta; ring
  have hmul_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) +
          geomPairExpect ind := by
    rw [hadd_fn, ha_sum.tsum_add hb_sum]
    rfl
  exact hts.trans_eq (hmul_rhs.trans (by rw [hfirst]))

theorem geomPairExpect_nonwhite_step_bound {n k L R' : ℕ} (ξ : ZMod (3 ^ n))
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactor n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactor_nonneg n k L (s + 2) ξ
    have hgf1 := geomPairFactor_le_one n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2) := fun s =>
    le_trans (mul_le_of_le_one_left (hrest_bd (s + 2) (by omega)).1
      (geomPairFactor_le_one _ _ _ _ _)) (hrec s)
  have ha : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1)) :=
    twProp71_summable_diag_pair_weights _
  have hb : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (twProp71_summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (whiteBeta ^ (R' + 1) + ind (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) :=
    hadd_fn ▸ ha.add hb
  have hts := hsum_geom.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab
  have hsplit_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
        whiteBeta ^ (R' + 1) + geomPairExpect ind := by
    rw [hadd_fn, ha.tsum_add hb, twProp71_tsum_diag_pair_const (whiteBeta ^ (R' + 1))]
    rfl
  exact hts.trans_eq hsplit_rhs

end
end CollatzAnalytic

/- APAF Bioinformatics | TwistedProposition71.lean | Approved | 2026-12-07 -/
