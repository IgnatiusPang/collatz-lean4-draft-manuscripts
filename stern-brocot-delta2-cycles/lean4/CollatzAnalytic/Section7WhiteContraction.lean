/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.Section7TriangleGeometry

/-!
# `CollatzAnalytic.Section7WhiteContraction`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

private theorem pair_sqTrunc_sub_tri_le (G : ℕ → ℕ → ℂ) (hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2))
    (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂) -
      (∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)‖ ≤ 3 * (1 / 2 : ℝ) ^ N := by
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
  have htail1 : ‖∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hrow : ∀ k₁, ‖∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
      intro k₁
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂) ?_
      have hs_ico : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) ≤
          ∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
        by_cases hle : N ≤ 2 * N - k₁
        · have hmap : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) =
              ∑ r ∈ Finset.range ((2 * N - k₁) - N), ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
            refine Finset.sum_bij (fun k₂ _ => k₂ - N) ?_ ?_ ?_ ?_
            · intro k₂ hk₂; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₂; omega)
            · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro r hr; have := Finset.mem_range.mp hr; exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k₂ hk₂
              have := Finset.mem_Ico.mp hk₂
              rw [← pow_add, show (k₁ + N + 1) + (k₂ - N + 1) = k₁ + k₂ + 2 by omega]
          rw [hmap]
          exact (summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1).sum_le_tsum _ (fun _ _ => by positivity)
        · have : Finset.Ico N (2 * N - k₁) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          rw [this, Finset.sum_empty]
          exact tsum_nonneg fun _ => by positivity
      have htsum_eq : (∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) =
          (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
        rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one, show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
      exact hs_ico.trans_eq htsum_eq
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)
  have htail2 : ‖∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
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
        · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro r hr; have := Finset.mem_range.mp hr; exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k₁ hk₁; have := Finset.mem_Ico.mp hk₁; rw [Nat.sub_add_cancel this.1]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show r + N + 1 = N + (r + 1) by omega, pow_add]
    rw [hmap]
    have hle1 : (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ N :=
      mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le N)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  linarith

private theorem norm_geomExpect_pair_le_diag (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) :
    ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤
      ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]; rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have houter_sum : Summable (fun k₁ : ℕ => (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) := by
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
      have := Finset.sum_le_sum (s := Finset.range (s + 1)) fun i _ => hF (i + 1) (s + 1 - i)
      simpa using this
    calc
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖
          ≤ (1 / 2 : ℝ) ^ (s + 2) * (s + 1 : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1 := by ring
  let sq (N : ℕ) : ℂ := ∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)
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
      calc
        ‖sq N‖ = ‖(sq N - sqTrunc) + ((sqTrunc - triSum) + triSum)‖ := by ring_nf
        _ ≤ ‖sq N - sqTrunc‖ + ‖(sqTrunc - triSum) + triSum‖ := norm_add_le _ _
        _ ≤ ‖sq N - sqTrunc‖ + (‖sqTrunc - triSum‖ + ‖triSum‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by ring
    change ‖sq N - sqTrunc‖ ≤ (1 / 2 : ℝ) ^ N at h1
    change ‖sqTrunc - triSum‖ ≤ 3 * (1 / 2 : ℝ) ^ N at h2
    linarith
  have hRHS_tend : Filter.Tendsto (fun N : ℕ =>
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N)
      Filter.atTop (nhds (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (4 : ℝ)
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hsq_tend hRHS_tend (Filter.Eventually.of_forall hsq_le)

/-- Pair-average contraction factor at level `k` (`k ≤ n`) for pair sum `c = a₁ + a₂ ≥ 2`. -/
def geomPairFactor (n k L c : ℕ) (ξ : ZMod (3 ^ n)) : ℝ :=
  if c < 2 then 1 else
    if hk : k ≤ n then
      ((c - 1 : ℝ)⁻¹) *
        ‖∑ i ∈ Finset.range (c - 1),
          stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖
    else 1

theorem geomPairFactor_nonneg (n k L c : ℕ) (ξ : ZMod (3 ^ n)) :
    0 ≤ geomPairFactor n k L c ξ := by
  unfold geomPairFactor
  split_ifs with hc hk
  · norm_num
  · have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hc
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
  · norm_num

theorem geomPairFactor_le_one (n k L c : ℕ) (ξ : ZMod (3 ^ n)) :
    geomPairFactor n k L c ξ ≤ 1 := by
  unfold geomPairFactor
  split_ifs with hc hk
  · exact le_rfl
  · have hc2 : 2 ≤ c := Nat.le_of_not_lt hc
    have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
    have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    have hsum : ‖∑ i ∈ Finset.range (c - 1),
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ ≤ (c : ℝ) - 1 := by
      refine le_trans (norm_sum_le _ _) ?_
      have h1 : ∑ i ∈ Finset.range (c - 1),
          ‖stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ = (c : ℝ) - 1 := by
        simp [norm_stdChar, Nat.cast_sub (by omega : 1 ≤ c)]
      exact le_of_eq h1
    rw [inv_mul_le_one₀ hpos]
    exact hsum
  · exact le_rfl

/-- **White-Step `c = 3` Contraction (`geomPairFactor_white_three_le`):**
    whenever `13 ≤ k ≤ n` and `(n, k, L + 2)` is WHITE (`¬ isBlack n k (L + 2) ξ`),
    `geomPairFactor n k L 3 ξ ≤ whiteRho`. -/
theorem geomPairFactor_white_three_le {n k L : ℕ} (_hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))|) :
    geomPairFactor n k L 3 ξ ≤ whiteRho := by
  unfold geomPairFactor
  rw [if_neg (by omega), dif_pos hk]
  have hsum2 : (∑ i ∈ Finset.range (3 - 1),
      stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))) =
      stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1))) +
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1))) := by
    rw [show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, show ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) by norm_num]
  have hdiff_sub : projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1)) -
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)) =
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)) := by
    rw [← map_sub]
    congr 1
    rw [add_zero, show L + 1 + 1 = L + 2 by omega]
    calc
      ξ * (halfMod3Pow n) ^ (L + 1) - ξ * (halfMod3Pow n) ^ (L + 2)
          = ξ * (halfMod3Pow n) ^ L * (halfMod3Pow n - (halfMod3Pow n) ^ 2) := by
            rw [pow_add, pow_add, pow_one]; ring
      _ = ξ * (halfMod3Pow n) ^ L * (halfMod3Pow n) ^ 2 := by rw [halfMod3Pow_sub_sq]
      _ = ξ * (halfMod3Pow n) ^ (L + 2) := by rw [pow_add, mul_assoc]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hpow3 : ((3 ^ k : ℕ) : ℝ) ≤
      (3 ^ 12 : ℝ) * ((|symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
    have h1 : ((3 ^ k : ℕ) : ℝ) = (3 ^ 12 : ℝ) * (3 : ℝ) ^ (k - 12) := by
      push_cast
      rw [← pow_add, show 12 + (k - 12) = k by omega]
    have h2 : (3 : ℝ) ^ (k - 12) ≤ ((|symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
      exact_mod_cast hwhite
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) 12]
  rw [← hdiff_sub] at hpow3
  have hnorm_add := stdChar_mod_sub_eq_norm_add_le
    (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1)))
    (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)))
    hpow3
  calc
    (2 : ℝ)⁻¹ * ‖stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1))) +
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)))‖
        ≤ (2 : ℝ)⁻¹ * (2 * whiteRho) := mul_le_mul_of_nonneg_left hnorm_add (by norm_num)
    _ = whiteRho := by ring

private theorem stdChar_mul_three_pow {n t : ℕ} (ht : t ≤ n) (z : ZMod (3 ^ n)) :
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

/-- Number of genuine white points `isWhite n (n - (t + 2 * j)) (L + C_j + 2) ξ` (`13 ≤ k`) along `cs`. -/
def whiteCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | c :: cs =>
    (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs

private theorem whiteCount_cons (n t L : ℕ) (ξ : ZMod (3 ^ n)) (c : ℕ) (cs : List ℕ) :
    whiteCount n t L ξ (c :: cs) =
      (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs := rfl

private theorem norm_syracIterShiftChar_le_one (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L len ξ‖ ≤ 1 :=
  geomTupleExpect_norm_le_one len _ fun _ _ => le_of_eq (norm_stdChar _ _)

private theorem tsum_diag_pair_const (C : ℝ) :
    (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
  have h := geomPairExpect_mul_left C (fun _ => 1)
  rw [geomPairExpect_const_one, mul_one] at h
  exact h

private theorem syracIterShiftChar_pair_le_expect (n t L m rem : ℕ) (ht : t ≤ n) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ *
        ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖) := by
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + a₁)) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
        syracIterShiftChar n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp :
      syracIterShiftChar n t L (2 * (m + 1) + rem) ξ =
        geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂)) := by
    unfold syracIterShiftChar
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpect]
    congr 1; funext a₁; congr 1; funext a₂
    have hcongr :
        geomTupleExpect (2 * m + rem) (fun l =>
          stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
            syracIterOffset (halfMod3Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpect (2 * m + rem) (fun l =>
          (stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂))) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
              syracIterOffset (halfMod3Pow n) l)) := by
      refine geomTupleExpect_congr_len (2 * m + rem) _ _ fun l _ => ?_
      have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
      rw [← stdChar_add, ← stdChar_add]
      congr 1
      simp only [syracIterOffset_cons, pow_add, pow_succ]
      ring
    rw [hcongr, geomTupleExpect_mul_left, mul_assoc]
    dsimp only [F, syracIterShiftChar]
    ring
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := by
    intro a₁ a₂
    dsimp [F]
    rw [norm_mul, norm_mul, norm_stdChar, norm_stdChar, one_mul, one_mul]
    exact norm_syracIterShiftChar_le_one n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpair_bd := norm_geomExpect_pair_le_diag F hF_bd
  rw [← hdecomp] at hpair_bd
  have hterm_s : ∀ s : ℕ,
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ =
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (geomPairFactor n (n - t) L (s + 2) ξ *
            ‖syracIterShiftChar n (t + 2) (L + (s + 2)) (2 * m + rem) ξ‖) := by
    intro s
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
        (stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + (s + 2))) *
          syracIterShiftChar n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
          ∑ i ∈ Finset.range (s + 1),
            stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < s + 1 := Finset.mem_range.mp hi
      have hsum_i : L + (i + 1) + (s + 1 - i) = L + (s + 2) := by omega
      have hst : stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1))) =
          stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
        rw [show ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1)) =
          (3 : ZMod (3 ^ n)) ^ t * (ξ * (halfMod3Pow n) ^ (L + i + 1)) by rw [add_assoc]; ring]
        exact stdChar_mul_three_pow ht _
      dsimp [F]
      rw [hsum_i, hst]
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_stdChar, one_mul]
    have hk_le : n - t ≤ n := Nat.sub_le n t
    have hgf : geomPairFactor n (n - t) L (s + 2) ξ =
        ((s + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (s + 1),
          stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ := by
      unfold geomPairFactor
      rw [if_neg (by omega), dif_pos hk_le]
      rw [show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring, show s + 2 - 1 = s + 1 by omega]
    rw [hgf]
    have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hs1_ne]
  refine hpair_bd.trans_eq ?_
  unfold geomPairExpect
  congr 1; funext s; exact hterm_s s

private theorem geomPairExpect_white_step_aux {n k L R' : ℕ} (hk_le : k ≤ n) (hk13 : 13 ≤ k)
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
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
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
      geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) := by
    intro s
    have hwf : geomPairFactor n k L (s + 2) ξ ≤ wFactor (s + 2) := by
      dsimp [wFactor]
      split_ifs with h3
      · have hs1 : s = 1 := by omega
        subst hs1
        exact geomPairFactor_white_three_le hk13 hk_le ξ hwhite
      · exact geomPairFactor_le_one _ _ _ _ _
    have hwf1 : wFactor (s + 2) ≤ 1 := by dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
    have hwf0 : 0 ≤ wFactor (s + 2) := by dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
    have hind0 := (hind_bd (s + 2) (by omega)).1
    have hrest0 := (hrest_bd (s + 2) (by omega)).1
    calc
      geomPairFactor n k L (s + 2) ξ * rest (s + 2)
          ≤ wFactor (s + 2) * rest (s + 2) := mul_le_mul_of_nonneg_right hwf hrest0
      _ ≤ wFactor (s + 2) * (whiteBeta ^ R' + ind (s + 2)) := mul_le_mul_of_nonneg_left (hrec s) hwf0
      _ = wFactor (s + 2) * whiteBeta ^ R' + wFactor (s + 2) * ind (s + 2) := by ring
      _ ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) :=
        add_le_add le_rfl (mul_le_of_le_one_left hind0 hwf1)
  have ha_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights (whiteBeta ^ R'))
      (Filter.Eventually.of_forall fun s => by
        have hwf0 : 0 ≤ wFactor (s + 2) := by dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
        have hwf1 : wFactor (s + 2) ≤ 1 := by dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
        have hbp : 0 ≤ whiteBeta ^ R' := pow_nonneg whiteBeta_pos_lt_one.1.le R'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hwf0 hbp)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbp hwf1) (by positivity))
  have hb_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn :
      (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R') +
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) :=
    hadd_fn ▸ ha_sum.add hb_sum
  have hts := hsum_geom.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab_sum
  have hfirst : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
      whiteBeta ^ (R' + 1) := by
    have hs_1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R') :=
      summable_diag_pair_weights _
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
    have hs_ite : Summable (fun s : ℕ => if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun b hb => by
        rw [if_neg fun h => hb (Finset.mem_singleton.mpr h)]
    rw [hs_1.tsum_sub hs_ite, tsum_diag_pair_const (whiteBeta ^ R'), tsum_ite_eq 1 _, pow_succ' whiteBeta R']
    unfold whiteBeta; ring
  have hmul_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) +
          geomPairExpect ind := by
    rw [hadd_fn, ha_sum.tsum_add hb_sum]
    rfl
  exact hts.trans_eq (hmul_rhs.trans (by rw [hfirst]))

private theorem geomPairExpect_nonwhite_step_aux {n k L R' : ℕ} (ξ : ZMod (3 ^ n))
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactor n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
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
    le_trans (mul_le_of_le_one_left (hrest_bd (s + 2) (by omega)).1 (geomPairFactor_le_one _ _ _ _ _)) (hrec s)
  have ha : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1)) :=
    summable_diag_pair_weights _
  have hb : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) :=
    hadd_fn ▸ ha.add hb
  have hts := hsum_geom.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab
  have hsplit_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
        whiteBeta ^ (R' + 1) + geomPairExpect ind := by
    rw [hadd_fn, ha.tsum_add hb, tsum_diag_pair_const (whiteBeta ^ (R' + 1))]
    rfl
  exact hts.trans_eq hsplit_rhs

/-- **Renewal Supermartingale Reduction (`norm_syracIterChar_shift_le_pair_expect`):**
    reduces `‖syracIterShiftChar n t L (2 * m + rem) ξ‖` directly to `whiteBeta^R + ℙ(whiteCount < R)`. -/
theorem norm_syracIterChar_shift_le_pair_expect (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) := by
  induction m generalizing t L R with
  | zero =>
    have hbd1 : ‖syracIterShiftChar n t L (2 * 0 + rem) ξ‖ ≤ 1 :=
      norm_syracIterShiftChar_le_one n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      have h0 : 0 ≤ geomPairTupleExpect 0 (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      simp only [geomPairTupleExpect, whiteCount, Nat.zero_lt_succ, ↓reduceIte]
      have h0 : 0 ≤ whiteBeta ^ (R' + 1) := pow_nonneg whiteBeta_pos_lt_one.1.le _
      linarith
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      have hbd1 : ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ 1 :=
        norm_syracIterShiftChar_le_one n t L (2 * (m + 1) + rem) ξ
      have h0 : 0 ≤ geomPairTupleExpect (m + 1) (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      have hpair := syracIterShiftChar_pair_le_expect n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun c => ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => if whiteCount n t L ξ (c :: cs) < R' + 1 then 1 else 0)
      have hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1 := fun c _ =>
        ⟨norm_nonneg _, norm_syracIterShiftChar_le_one n (t + 2) (L + c) (2 * m + rem) ξ⟩
      have hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1 := fun c _ =>
        ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
         geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩
      change ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ * rest c) at hpair
      change ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ whiteBeta ^ (R' + 1) + geomPairExpect ind
      by_cases hw : isWhite n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk13, hwhite⟩
        refine le_trans hpair (geomPairExpect_white_step_aux hk_le hk13 ξ hwhite rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) R' (by omega)
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwt : isWhite n (n - t) (L + 2) ξ := ⟨hk_le, hk13, hwhite⟩
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) = 1 + whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            rw [whiteCount_cons, if_pos hwt]
          rw [hwc_eq]
          by_cases hc : whiteCount n (t + 2) (L + (s + 2)) ξ cs < R'
          · rw [if_pos hc, if_pos (by omega)]
          · rw [if_neg hc, if_neg (by omega)]
        have hcongr : geomPairTupleExpect m (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec
      · refine le_trans hpair (geomPairExpect_nonwhite_step_aux ξ rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) (R' + 1) (by omega)
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) = whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            rw [whiteCount_cons, if_neg hw, zero_add]
          rw [hwc_eq]
        have hcongr : geomPairTupleExpect m (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec

/-- Superpolynomial decay predicate for `syracIterCharAt` across all levels `1 ≤ N ≤ m`. -/
def AllLevelFourierDecay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7WhiteContraction.lean | Approved | 2026-12-07 -/
