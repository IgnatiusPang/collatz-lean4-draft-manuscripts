/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase
import CollatzAnalytic.SharpK00SubcriticalDecayBase

/-!
# Subcritical `000`-Free Exponential Decay & Shared 2D Helpers (`#621` Base 3a)

Proves shared Lipschitz/Fourier/interior-point helpers and Theorem 1 of `#621` (`0` axioms):
`no000_subcritical_sharp_band_and_fourier_exp_decay` for every `α ∈ [0, rhoCritNo000)`.

Honest scope: subcritical `000`-free half of `#621`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.No000SubcriticalDecayBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.SharpK00PhaseTransitionBase
open CollatzAnalytic.SharpK00SubcriticalDecayBase
open CollatzAnalytic.K00K000StarsAndBarsBase
open CollatzAnalytic.K00K000RaneyAndGfBase
open CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase

/-! ## 1. Shared Lipschitz & Fourier Helpers -/

lemma sliceRate2D_lipschitz_box {δ m₁ r₂₁ r₃₁ m₂ r₂₂ r₃₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm₁ : δ ≤ m₁ ∧ m₁ ≤ 1) (hr₂₁ : δ ≤ r₂₁ ∧ r₂₁ ≤ 1) (hr₃₁ : δ ≤ r₃₁ ∧ r₃₁ ≤ 1)
    (hd₁ : δ ≤ r₂₁ - r₃₁) (ha₁ : δ ≤ 1 - m₁ - 2 * r₂₁ + r₃₁) (hb₁ : δ ≤ 2 * m₁ - 1 + r₂₁)
    (hm₂ : δ ≤ m₂ ∧ m₂ ≤ 1) (hr₂₂ : δ ≤ r₂₂ ∧ r₂₂ ≤ 1) (hr₃₂ : δ ≤ r₃₂ ∧ r₃₂ ≤ 1)
    (hd₂ : δ ≤ r₂₂ - r₃₂) (ha₂ : δ ≤ 1 - m₂ - 2 * r₂₂ + r₃₂) (hb₂ : δ ≤ 2 * m₂ - 1 + r₂₂) :
    |sliceRate2D m₁ r₂₁ r₃₁ - sliceRate2D m₂ r₂₂ r₃₂| ≤
      20 * (|Real.log δ| + 1) * (|m₁ - m₂| + |r₂₁ - r₂₂| + |r₃₁ - r₃₂|) := by
  set K := |Real.log δ| + 1
  have hK : 0 ≤ K := by positivity
  have t1 := abs_mul_log_sub_le hδ0 hδ1 hm₁.1 hm₁.2 hm₂.1 hm₂.2
  have t2 := abs_mul_log_sub_le hδ0 hδ1 hb₁ (by linarith) hb₂ (by linarith)
  have t3 := abs_mul_log_sub_le hδ0 hδ1 ha₁ (by linarith) ha₂ (by linarith)
  have t4 := abs_mul_log_sub_le hδ0 hδ1 hr₂₁.1 hr₂₁.2 hr₂₂.1 hr₂₂.2
  have t5 := abs_mul_log_sub_le hδ0 hδ1 hd₁ (by linarith) hd₂ (by linarith)
  have t6 := abs_mul_log_sub_le hδ0 hδ1 hr₃₁.1 hr₃₁.2 hr₃₂.1 hr₃₂.2
  have hs2 : |(2 * m₁ - 1 + r₂₁) - (2 * m₂ - 1 + r₂₂)| ≤ 2 * |m₁ - m₂| + |r₂₁ - r₂₂| := by
    rw [show (2 * m₁ - 1 + r₂₁) - (2 * m₂ - 1 + r₂₂) = 2 * (m₁ - m₂) + (r₂₁ - r₂₂) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hs3 : |(1 - m₁ - 2 * r₂₁ + r₃₁) - (1 - m₂ - 2 * r₂₂ + r₃₂)| ≤
      |m₁ - m₂| + 2 * |r₂₁ - r₂₂| + |r₃₁ - r₃₂| := by
    rw [show (1 - m₁ - 2 * r₂₁ + r₃₁) - (1 - m₂ - 2 * r₂₂ + r₃₂) =
        (-(m₁ - m₂) + (-2 * (r₂₁ - r₂₂))) + (r₃₁ - r₃₂) by ring]
    have h1 := abs_add_le (-(m₁ - m₂) + (-2 * (r₂₁ - r₂₂))) (r₃₁ - r₃₂)
    have h2 := abs_add_le (-(m₁ - m₂)) (-2 * (r₂₁ - r₂₂))
    rw [abs_neg, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)] at h2
    linarith
  have hs5 : |(r₂₁ - r₃₁) - (r₂₂ - r₃₂)| ≤ |r₂₁ - r₂₂| + |r₃₁ - r₃₂| := by
    rw [show (r₂₁ - r₃₁) - (r₂₂ - r₃₂) = (r₂₁ - r₂₂) + -(r₃₁ - r₃₂) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have htri : |sliceRate2D m₁ r₂₁ r₃₁ - sliceRate2D m₂ r₂₂ r₃₂| ≤
      |m₁ * Real.log m₁ - m₂ * Real.log m₂| +
      |(2 * m₁ - 1 + r₂₁) * Real.log (2 * m₁ - 1 + r₂₁) - (2 * m₂ - 1 + r₂₂) * Real.log (2 * m₂ - 1 + r₂₂)| +
      |(1 - m₁ - 2 * r₂₁ + r₃₁) * Real.log (1 - m₁ - 2 * r₂₁ + r₃₁) -
        (1 - m₂ - 2 * r₂₂ + r₃₂) * Real.log (1 - m₂ - 2 * r₂₂ + r₃₂)| +
      |r₂₁ * Real.log r₂₁ - r₂₂ * Real.log r₂₂| +
      2 * |(r₂₁ - r₃₁) * Real.log (r₂₁ - r₃₁) - (r₂₂ - r₃₂) * Real.log (r₂₂ - r₃₂)| +
      |r₃₁ * Real.log r₃₁ - r₃₂ * Real.log r₃₂| := by
    unfold sliceRate2D
    set a1 := m₁ * Real.log m₁ - m₂ * Real.log m₂
    set a2 := (2 * m₁ - 1 + r₂₁) * Real.log (2 * m₁ - 1 + r₂₁) - (2 * m₂ - 1 + r₂₂) * Real.log (2 * m₂ - 1 + r₂₂)
    set a3 := (1 - m₁ - 2 * r₂₁ + r₃₁) * Real.log (1 - m₁ - 2 * r₂₁ + r₃₁) -
      (1 - m₂ - 2 * r₂₂ + r₃₂) * Real.log (1 - m₂ - 2 * r₂₂ + r₃₂)
    set a4 := r₂₁ * Real.log r₂₁ - r₂₂ * Real.log r₂₂
    set a5 := (r₂₁ - r₃₁) * Real.log (r₂₁ - r₃₁) - (r₂₂ - r₃₂) * Real.log (r₂₂ - r₃₂)
    set a6 := r₃₁ * Real.log r₃₁ - r₃₂ * Real.log r₃₂
    have heq : (m₁ * Real.log m₁ - (2 * m₁ - 1 + r₂₁) * Real.log (2 * m₁ - 1 + r₂₁) -
        (1 - m₁ - 2 * r₂₁ + r₃₁) * Real.log (1 - m₁ - 2 * r₂₁ + r₃₁) +
        r₂₁ * Real.log r₂₁ - 2 * (r₂₁ - r₃₁) * Real.log (r₂₁ - r₃₁) - r₃₁ * Real.log r₃₁) -
      (m₂ * Real.log m₂ - (2 * m₂ - 1 + r₂₂) * Real.log (2 * m₂ - 1 + r₂₂) -
        (1 - m₂ - 2 * r₂₂ + r₃₂) * Real.log (1 - m₂ - 2 * r₂₂ + r₃₂) +
        r₂₂ * Real.log r₂₂ - 2 * (r₂₂ - r₃₂) * Real.log (r₂₂ - r₃₂) - r₃₂ * Real.log r₃₂) =
        ((((a1 + (-a2)) + (-a3)) + a4) + (-2 * a5)) + (-a6) := by dsimp only [a1, a2, a3, a4, a5, a6]; ring
    rw [heq]
    have h1 := abs_add_le ((((a1 + (-a2)) + (-a3)) + a4) + (-2 * a5)) (-a6)
    have h2 := abs_add_le (((a1 + (-a2)) + (-a3)) + a4) (-2 * a5)
    have h3 := abs_add_le ((a1 + (-a2)) + (-a3)) a4
    have h4 := abs_add_le (a1 + (-a2)) (-a3)
    have h5 := abs_add_le a1 (-a2)
    rw [abs_neg] at h1 h4 h5
    rw [show |-2 * a5| = 2 * |a5| by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring] at h2
    linarith
  nlinarith [t1, t2, t3, t4, t5, t6, hs2, hs3, hs5, hK,
    abs_nonneg (m₁ - m₂), abs_nonneg (r₂₁ - r₂₂), abs_nonneg (r₃₁ - r₃₂)]

lemma fourier_from_band_subset {L : ℕ} {S : Finset (Fin L → Bool)} {ε B : ℝ}
    (hband : ((S.filter (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
      (S.card : ℝ) ≤ B) (r : ZMod (2 ^ L)) :
    ‖(∑ w ∈ S.filter (fun w => finOnes L w = ballotMinM L), addCharB L (r * zPreimage L w)) /
      (S.card : ℂ)‖ ≤ B := by
  have hsub : S.filter (fun w => finOnes L w = ballotMinM L) ⊆
      S.filter (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊) :=
    fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by have := (Finset.mem_filter.mp hw).2; omega⟩
  have htri : ‖∑ w ∈ S.filter (fun w => finOnes L w = ballotMinM L), addCharB L (r * zPreimage L w)‖ ≤
      ((S.filter (fun w => finOnes L w = ballotMinM L)).card : ℝ) := by
    calc _ ≤ ∑ w ∈ _, ‖addCharB L (r * zPreimage L w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ _, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_addCharB _ _
      _ = _ := by simp
  rw [norm_div, Complex.norm_natCast]
  exact ((div_le_div_of_nonneg_right htri (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _))).trans hband

lemma exists_interior_m_gt_a0_gen {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hderiv : HasDerivAt f d alphaBallot) {hi : ℝ} (hhi : alphaBallot < hi) :
    ∃ m₁ : ℝ, alphaBallot < m₁ ∧ m₁ < hi ∧ f alphaBallot < f m₁ := by
  have ht : Filter.Tendsto (fun s : ℝ => (f (alphaBallot + s) - f alphaBallot) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hsm : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s ∧ s < hi - alphaBallot := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hhi))] with s h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨s, hspos, hs1, hs2⟩ := ((ht.eventually (lt_mem_nhds hd)).and hsm).exists
  exact ⟨alphaBallot + s, lt_add_of_pos_right _ hs1, by linarith,
    sub_pos.mp ((div_pos_iff_of_pos_right hs1).mp hspos)⟩

lemma two_pow_lt_three_pow_floor_m {L : ℕ} {m₁ : ℝ}
    (hL_m1 : 2 / (m₁ - alphaBallot) ≤ (L : ℝ)) (hm₁_gt : alphaBallot < m₁) :
    2 ^ L < 3 ^ ⌊m₁ * (L : ℝ)⌋₊ := by
  have h1 : 2 ≤ (m₁ - alphaBallot) * (L : ℝ) := (div_le_iff₀' (by linarith)).mp hL_m1
  have hmL_lo : m₁ * (L : ℝ) - 1 < (⌊m₁ * (L : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (m₁ * (L : ℝ))]
  have ha_m : alphaBallot * (L : ℝ) < (⌊m₁ * (L : ℝ)⌋₊ : ℝ) := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl : (L : ℝ) * Real.log 2 < (⌊m₁ * (L : ℝ)⌋₊ : ℝ) * Real.log 3 := by
    change (Real.log 2 / Real.log 3) * (L : ℝ) < _ at ha_m
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3] at ha_m; linarith
  have : (2 : ℝ) ^ L < (3 : ℝ) ^ ⌊m₁ * (L : ℝ)⌋₊ := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]; exact hl
  exact_mod_cast this

/-! ## 2. Theorem 1: Subcritical `000`-Free Exponential Decay (`α ∈ [0, rhoCritNo000)`) -/

private lemma exists_interior_m_no000 {α : ℝ} (hαp : 0 < α) (hαlt : α < rhoCritNo000) :
    ∃ m₁ : ℝ, alphaBallot < m₁ ∧ m₁ < 1 - 2 * α ∧
      sliceRateNo000 alphaBallot α < sliceRateNo000 m₁ α := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha_pos : 0 < 1 - a₀ - 2 * α := by
    have := alphaBallot_bracket.2; have := hαlt.trans rhoCritNo000_decimal_bracket.2; linarith
  have hb_pos : 0 < 2 * a₀ - 1 + α := by linarith [alphaBallot_gt_half]
  set x₁ := (1 - a₀ - α) / (2 * a₀ - 1 + α)
  set x₂ := α / (1 - a₀ - 2 * α)
  have hdm_gt1 : 1 < x₁ * (1 + x₁) / (1 + x₂) := by
    rw [no000_saddle_dm_factor_eq ha_pos hb_pos, one_lt_div (by positivity)]
    have := (gammaStar2D_no000_pos_iff hαp.le).mpr hαlt
    unfold gammaStar2D at this; linarith
  have h1 := Real.hasDerivAt_mul_log ha₀_0.ne'
  have h2 := hasDerivAt_mul_log_lin 2 (α - 1) a₀ (by linarith)
  have h3 := hasDerivAt_mul_log_lin (-1) (1 - 2 * α) a₀ (by linarith)
  have hsum := ((h1.sub h2).sub h3).sub (hasDerivAt_const a₀ (α * Real.log α))
  have hval : (Real.log a₀ + 1) - 2 * (Real.log (2 * a₀ + (α - 1)) + 1) -
      -1 * (Real.log (-1 * a₀ + (1 - 2 * α)) + 1) - 0 = Real.log (x₁ * (1 + x₁) / (1 + x₂)) := by
    rw [no000_saddle_dm_factor_eq ha_pos hb_pos,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul ha₀_0.ne' (by positivity), Real.log_pow,
      show 2 * a₀ + (α - 1) = 2 * a₀ - 1 + α by ring,
      show -1 * a₀ + (1 - 2 * α) = 1 - a₀ - 2 * α by ring]
    push_cast; ring
  have hfun : (fun m : ℝ => sliceRateNo000 m α) =
      fun m => m * Real.log m - (2 * m + (α - 1)) * Real.log (2 * m + (α - 1)) -
        (-1 * m + (1 - 2 * α)) * Real.log (-1 * m + (1 - 2 * α)) - α * Real.log α := by
    ext m; unfold sliceRateNo000; ring_nf
  rw [show (sliceRateNo000 alphaBallot α) = _ from rfl]
  have hd : HasDerivAt (fun m : ℝ => sliceRateNo000 m α) (Real.log (x₁ * (1 + x₁) / (1 + x₂))) a₀ := by
    rw [hfun]; exact hsum.congr_deriv hval
  exact exists_interior_m_gt_a0_gen (Real.log_pos hdm_gt1) hd (by linarith)

/-- **Theorem 1 of `#621` (`0` Axioms, `Side A`):** For every `α ∈ [0, rhoCritNo000)`, both the
linear boundary-band density and uniform all-frequency boundary-slice Fourier contribution inside
`no000BallotFinset L ⌊α L⌋₊` decay exponentially. -/
theorem no000_subcritical_sharp_band_and_fourier_exp_decay (α : ℝ)
    (hα0 : 0 ≤ α) (hαlt : α < rhoCritNo000) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      ((((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
        ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C * (1 - η) ^ L) ∧
      (∀ r : ZMod (2 ^ L),
        ‖(∑ w ∈ no000BoundaryFinset L ⌊α * (L : ℝ)⌋₊, addCharB L (r * zPreimage L w)) /
          ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖ ≤ C * (1 - η) ^ L) := by
  by_cases hαz : α = 0
  · subst hαz
    obtain ⟨C₁, hC₁, h1⟩ := k00_bounded_linear_band_exponential_vanishing 0
    obtain ⟨C₂, hC₂, h2⟩ := k00_bounded_boundary_fourier_uniform_exponential_vanishing 0
    refine ⟨1 / 100, by norm_num, 1 / 40, by norm_num, by norm_num, max C₁ C₂, by positivity, fun L hL => ?_⟩
    have heq_set : no000BallotFinset L ⌊(0 : ℝ) * (L : ℝ)⌋₊ = k00BallotFinset L 0 := by
      ext w; simp only [no000BallotFinset, k00BallotFinset, Finset.mem_filter,
        zero_mul, Nat.floor_zero, Nat.le_zero]
      constructor
      · rintro ⟨hb, _, h2⟩; exact ⟨hb, h2⟩
      · rintro ⟨hb, h2⟩
        refine ⟨hb, ?_, h2⟩
        have h00 := (countZeroZero_eq_zero_iff_isZeroZeroFree L w).mp h2
        unfold countZeroZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi; have hlt : i + 2 < L := by have := Finset.mem_range.mp hi; omega
        simp only [hlt, ↓reduceDIte, not_and]
        intro ha hb'; exact absurd (h00 ⟨i, by omega⟩ (show i + 1 < L by omega) ha) (by simp [hb'])
    have hε0 : ⌊(1 / 100 : ℝ) * (L : ℝ)⌋₊ = L / 100 := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor
      · have : (100 : ℝ) * ((L / 100 : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (by have := Nat.div_mul_le_self L 100; omega : 100 * (L / 100) ≤ L)
        linarith
      · have : (L : ℝ) < (100 : ℝ) * (((L / 100 : ℕ) : ℝ) + 1) := by
          exact_mod_cast (by have := Nat.div_add_mod L 100; have := Nat.mod_lt L (by decide : 0 < 100); omega : L < 100 * (L / 100 + 1))
        linarith
    have hbd_eq : no000BoundaryFinset L ⌊(0 : ℝ) * (L : ℝ)⌋₊ = k00BoundaryFinset L 0 := by
      unfold no000BoundaryFinset k00BoundaryFinset; rw [heq_set]
    rw [heq_set, hbd_eq, hε0, show (1 - (1 / 40 : ℝ)) = 39 / 40 by norm_num]
    exact ⟨(h1 L hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun r => (h2 L hL r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha_pos : 0 < 1 - a₀ - 2 * α := by
    have := alphaBallot_bracket.2; have := hαlt.trans rhoCritNo000_decimal_bracket.2; linarith
  have hb_pos : 0 < 2 * a₀ - 1 + α := by linarith [alphaBallot_gt_half]
  set x₁ := (1 - a₀ - α) / (2 * a₀ - 1 + α)
  set x₂ := α / (1 - a₀ - 2 * α)
  have hx₁ : 0 < x₁ := div_pos (by linarith) hb_pos
  have hx₂ : 0 < x₂ := div_pos hαp ha_pos
  have hdm_gt1 : 1 < x₁ * (1 + x₁) / (1 + x₂) := by
    rw [no000_saddle_dm_factor_eq ha_pos hb_pos, one_lt_div (by positivity)]
    have := (gammaStar2D_no000_pos_iff hαp.le).mpr hαlt; unfold gammaStar2D at this; linarith
  have hdr_gt1 : 1 < x₁ / (x₂ * (1 + x₂)) := by
    rw [no000_saddle_dr_factor_eq hαp ha_pos hb_pos, one_lt_div (by positivity)]
    have := rhoPeakNo000_spec.2.2.2 α hαp.le (hαlt.trans rhoPeakNo000_spec.1).le
    have := hαlt.trans rhoPeakNo000_spec.1
    nlinarith [rhoPeakNo000_spec.2.2.1, alphaBallot_bracket.2, rhoPeakNo000_spec.2.1]
  have hdm_log : 0 < Real.log (x₁ * (1 + x₁) / (1 + x₂)) := Real.log_pos hdm_gt1
  have hdr_log : 0 < Real.log (x₁ / (x₂ * (1 + x₂))) := Real.log_pos hdr_gt1
  obtain ⟨m₁, hm₁_gt, hm₁_lt, hgap_pos⟩ := exists_interior_m_no000 hαp hαlt
  set gap := sliceRateNo000 m₁ α - sliceRateNo000 a₀ α
  have hgap : 0 < gap := sub_pos.mpr hgap_pos
  set ε : ℝ := min (gap / (4 * Real.log (x₁ * (1 + x₁) / (1 + x₂)))) ((1 - a₀ - 2 * α) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le_gap : ε * Real.log (x₁ * (1 + x₁) / (1 + x₂)) ≤ gap / 4 := by
    have hmin : ε ≤ gap / (4 * Real.log (x₁ * (1 + x₁) / (1 + x₂))) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hmin hdm_log.le
    field_simp [hdm_log.ne'] at hmul; linarith
  set γ : ℝ := gap / 4
  have hγ_pos : 0 < γ := by positivity
  set η : ℝ := 1 - Real.exp (-γ)
  have hη_pos : 0 < η := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)]
  have hη_lt1 : η < 1 := by linarith [Real.exp_pos (-γ)]
  set δ : ℝ := min (min α m₁) (min (1 - m₁ - 2 * α) (2 * m₁ - 1 + α)) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - m₁ - 2 * α := by linarith
    have : 0 < 2 * m₁ - 1 + α := by linarith [alphaBallot_gt_half]
    have : 0 < m₁ := lt_trans ha₀_0 hm₁_gt
    positivity
  have hδ_le1 : δ ≤ 1 := by
    have : δ ≤ α / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have := hαlt.trans rhoCritNo000_decimal_bracket.2; linarith
  set Lip := 12 * (|Real.log δ| + 1)
  set C_up : ℝ := max ((1 + x₁) * (x₁ * (1 + x₁) / (1 + x₂))) 1
  set C_asym : ℝ := C_up * Real.exp (Lip * 2)
  obtain ⟨Cp, hCp_pos, hpoly⟩ := poly_mul_pow_le_const_pow 5
    (r := Real.exp (-3 * γ)) (s := Real.exp (-γ)) (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith))
  set L₀ : ℕ := max 8 (Nat.ceil (4 / δ) + Nat.ceil (2 / α) + Nat.ceil (2 / (m₁ - a₀)) +
    Nat.ceil (4 / (1 - m₁ - 2 * α)) + 4)
  set C_big : ℝ := max (C_asym * Cp) ((1 - η) ^ L₀)⁻¹
  have hsr_nn : 0 ≤ sliceRateNo000 a₀ α := (sliceRateNo000_bounds_in_simplex ha₀_0 hαp ha_pos hb_pos).1
  have hmain : ∀ L : ℕ, 2 ≤ L →
      (((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
        ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C_big * (1 - η) ^ L := by
    intro L hL
    have hcard_pos := no000BallotFinset_card_pos L ⌊α * (L : ℝ)⌋₊
    by_cases hsmall : L < L₀
    · have hle1 : (((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hcard_pos)).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      have hpow_ge : (1 - η) ^ L₀ ≤ (1 - η) ^ L :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hsmall.le
      calc _ ≤ 1 := hle1
        _ = ((1 - η) ^ L₀)⁻¹ * (1 - η) ^ L₀ := by field_simp [show (1 - η) ^ L₀ ≠ 0 by positivity]
        _ ≤ C_big * (1 - η) ^ L := mul_le_mul (le_max_right _ _) hpow_ge (by positivity) (by positivity)
    have hL_ge : L₀ ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    set K := ⌊α * (L : ℝ)⌋₊
    set mL := ⌊m₁ * (L : ℝ)⌋₊
    have hK_ge1 : 1 ≤ K := Nat.le_floor (by
      have hceil_le : (Nat.ceil (2 / α) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 / α) ≤ L)
      have := (div_le_iff₀' hαp).mp ((Nat.le_ceil (2 / α)).trans hceil_le)
      norm_num; linarith)
    have h4d_L : 4 / (L : ℝ) ≤ δ := (div_le_iff₀ hL_pos).mpr ((div_le_iff₀' hδ_pos).mp
      ((Nat.le_ceil (4 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ L))))
    have h1_4_a1 : 4 ≤ (1 - m₁ - 2 * α) * (L : ℝ) := (div_le_iff₀' (by linarith : 0 < 1 - m₁ - 2 * α)).mp
      ((Nat.le_ceil (4 / (1 - m₁ - 2 * α))).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - m₁ - 2 * α)) ≤ L)))
    have hmL_gt : 2 ^ L < 3 ^ mL := two_pow_lt_three_pow_floor_m
      ((Nat.le_ceil (2 / (m₁ - a₀))).trans (by exact_mod_cast (by omega : Nat.ceil (2 / (m₁ - a₀)) ≤ L))) hm₁_gt
    have hδ_a : δ ≤ α / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hδ_m : δ ≤ m₁ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have hδ_1 : δ ≤ (1 - m₁ - 2 * α) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hδ_2 : δ ≤ (2 * m₁ - 1 + α) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hm_diff := abs_floor_div_sub_le (L := L) m₁ (lt_trans ha₀_0 hm₁_gt).le (by omega)
    have hk_diff := abs_floor_div_sub_le (L := L) α hαp.le (by omega)
    have h16 := (div_le_iff₀ hL_pos).mp h4d_L
    have hm_r := abs_le.mp hm_diff; have hk_r := abs_le.mp hk_diff
    have h1d : 1 / (L : ℝ) ≤ δ / 4 := by
      have := div_le_div_of_nonneg_right h4d_L (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show 4 / (L : ℝ) / 4 = 1 / (L : ℝ) by ring]
    have hlip := sliceRateNo000_lipschitz_box
      (m₁ := (mL : ℝ) / (L : ℝ)) (r₁ := (K : ℝ) / (L : ℝ)) (m₂ := m₁) (r₂ := α)
      hδ_pos hδ_le1
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    have hlo_b : Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α) / ((L + 1 : ℝ) ^ 3) ≤
        ((no000BallotFinset L K).card : ℝ) := by
      have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
      have hmL_hi : (mL : ℝ) ≤ m₁ * (L : ℝ) := Nat.floor_le (mul_nonneg (lt_trans ha₀_0 hm₁_gt).le hL_pos.le)
      have hmL_lo : m₁ * (L : ℝ) - 1 < (mL : ℝ) := by linarith [Nat.lt_floor_add_one (m₁ * (L : ℝ))]
      have hK_lo : α * (L : ℝ) - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (α * (L : ℝ))]
      have hm_lt : mL < L := by exact_mod_cast (by nlinarith only [hmL_hi, hm₁_lt, hαp, hL_pos] : (mL : ℝ) < (L : ℝ))
      have ha_n : 1 ≤ L - mL - 2 * K := by
        have h2kl : 2 * K ≤ L - mL := by
          exact_mod_cast (by rw [Nat.cast_sub hm_lt.le]; push_cast
                             nlinarith only [hmL_hi, hK_hi, h1_4_a1] : (2 * K : ℝ) ≤ ((L - mL : ℕ) : ℝ))
        exact_mod_cast (by rw [Nat.cast_sub h2kl, Nat.cast_sub hm_lt.le]; push_cast
                           nlinarith only [hmL_hi, hK_hi, h1_4_a1] : (1 : ℝ) ≤ ((L - mL - 2 * K : ℕ) : ℝ))
      have hb_n : 1 ≤ 2 * mL + K - L := by
        have hleL : L ≤ 2 * mL + K := by
          exact_mod_cast (by nlinarith only [hmL_lo, hK_lo, h16, hδ_2, hL_pos] : (L : ℝ) ≤ 2 * (mL : ℝ) + (K : ℝ))
        exact_mod_cast (by rw [Nat.cast_sub hleL]; push_cast
                           nlinarith only [hmL_lo, hK_lo, h16, hδ_2, hL_pos] : (1 : ℝ) ≤ ((2 * mL + K - L : ℕ) : ℝ))
      have hran := raney_no000BallotFinset_lower_bound (by omega : 1 ≤ L) hmL_gt (le_refl K)
      have hslice := no000_slice_end1_card_ge_exp_sliceRate (by omega : 1 ≤ L) hm_lt hK_ge1 ha_n hb_n
      have hsum2 : |(mL : ℝ) / (L : ℝ) - m₁| + |(K : ℝ) / (L : ℝ) - α| ≤ 2 / (L : ℝ) := by
        linarith [hm_diff, hk_diff, show 1 / (L : ℝ) + 1 / (L : ℝ) = 2 / (L : ℝ) by ring]
      have hle_e := mul_le_mul_of_nonneg_left (abs_le.mp (hlip.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity)))).1 hL_pos.le
      have hrw : (L : ℝ) * -(Lip * (2 / (L : ℝ))) = -Lip * 2 := by field_simp [hL_pos.ne']
      have hlip_e : -Lip * 2 + (L : ℝ) * sliceRateNo000 m₁ α ≤
          (L : ℝ) * sliceRateNo000 ((mL : ℝ) / (L : ℝ)) ((K : ℝ) / (L : ℝ)) := by linarith
      have hran_r : ((slice2DEnd1 L mL K 0).card : ℝ) / (L + 1 : ℝ) ≤ ((no000BallotFinset L K).card : ℝ) := by
        rw [div_le_iff₀' (by positivity)]
        exact_mod_cast hran.trans (Nat.mul_le_mul_right _ (by omega : L ≤ L + 1))
      calc Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α) / ((L + 1 : ℝ) ^ 3)
          = Real.exp (-Lip * 2 + (L : ℝ) * sliceRateNo000 m₁ α) / ((L + 1 : ℝ) ^ 2) / (L + 1 : ℝ) := by
            rw [Real.exp_add]; field_simp
        _ ≤ ((slice2DEnd1 L mL K 0).card : ℝ) / (L + 1 : ℝ) :=
            div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlip_e) (by positivity)).trans hslice) (by positivity)
        _ ≤ _ := hran_r
    set M := ballotMinM L + ⌊ε * (L : ℝ)⌋₊
    set band := (no000BallotFinset L K).filter (fun w => finOnes L w ≤ M)
    have hup_b : (band.card : ℝ) ≤
        ((L + 1 : ℝ) ^ 2) * C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) := by
      have hsub : band ⊆ (Finset.range (M + 1)).biUnion
          (fun m => (Finset.range (K + 1)).biUnion (fun k => k00k000Slice L m k 0)) := by
        intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hwm⟩
        rcases Finset.mem_filter.mp hwb with ⟨_, h3, h2⟩
        exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, h3⟩⟩⟩
      have hcard_le : (band.card : ℝ) ≤
          ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), ((k00k000Slice L m k 0).card : ℝ) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_biUnion_le (s := Finset.range (M + 1))
          (t := fun m => (Finset.range (K + 1)).biUnion (fun k => k00k000Slice L m k 0))
        have h3 : ∑ m ∈ Finset.range (M + 1), ((Finset.range (K + 1)).biUnion (fun k => k00k000Slice L m k 0)).card ≤
            ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), (k00k000Slice L m k 0).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        exact_mod_cast h1.trans (h2.trans h3)
      have ha_L : 4 ≤ (1 - a₀ - 2 * α) * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_right (show 1 - m₁ - 2 * α ≤ 1 - a₀ - 2 * α by linarith) hL_pos.le
        linarith [h1_4_a1]
      have hM_lt : M < L := by
        have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := (ballotMinM_real_approx (by omega : 1 ≤ L)).2
        have hfl := Nat.floor_le (mul_nonneg hε_pos.le hL_pos.le)
        have hε_le : ε ≤ (1 - a₀ - 2 * α) / 2 := min_le_right _ _
        have hMR : (M : ℝ) = (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast rfl
        have h1 := mul_le_mul_of_nonneg_right hε_le hL_pos.le
        have h2 := mul_pos hαp hL_pos
        exact_mod_cast (by linarith : (M : ℝ) < (L : ℝ))
      have hterm : ∀ m ∈ Finset.range (M + 1), ∀ k ∈ Finset.range (K + 1),
          ((k00k000Slice L m k 0).card : ℝ) ≤ C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) := by
        intro m hm k hk
        have hm' : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hk' : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        refine (no000_slice_card_le_exp_gfVal (by omega) (by omega) hx₁ hx₂).trans ?_
        rw [gfValNo000_affine_diff _ _ a₀ α x₁ x₂ hx₁ hx₂, sliceRateNo000_eq_saddle_gf ha₀_0 hαp ha_pos hb_pos]
        have hm_ub : (m : ℝ) / (L : ℝ) - a₀ ≤ ε + 1 / (L : ℝ) := by
          have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := (ballotMinM_real_approx (by omega : 1 ≤ L)).2
          have hfl := Nat.floor_le (mul_nonneg hε_pos.le hL_pos.le)
          have hmR : (m : ℝ) ≤ (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm'
          rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, add_mul, one_div_mul_cancel hL_pos.ne']
          linarith
        have hr_ub : (k : ℝ) / (L : ℝ) - α ≤ 0 := by
          have := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
          linarith [(div_le_iff₀ hL_pos).mpr ((Nat.cast_le.mpr hk').trans this)]
        have hmul_ub : (L : ℝ) * (sliceRateNo000 a₀ α + ((m : ℝ) / (L : ℝ) - a₀) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
              ((k : ℝ) / (L : ℝ) - α) * Real.log (x₁ / (x₂ * (1 + x₂)))) ≤
            Real.log (x₁ * (1 + x₁) / (1 + x₂)) + (L : ℝ) * (sliceRateNo000 a₀ α + gap / 4) := by
          have h1' := mul_le_mul_of_nonneg_right hm_ub hdm_log.le
          have h2' := mul_nonpos_of_nonpos_of_nonneg hr_ub hdr_log.le
          have h4' : (L : ℝ) * ((ε + 1 / (L : ℝ)) * Real.log (x₁ * (1 + x₁) / (1 + x₂))) =
              Real.log (x₁ * (1 + x₁) / (1 + x₂)) + (L : ℝ) * (ε * Real.log (x₁ * (1 + x₁) / (1 + x₂))) := by
            field_simp [hL_pos.ne']; ring
          have h5' := mul_le_mul_of_nonneg_left (show sliceRateNo000 a₀ α +
              ((m : ℝ) / (L : ℝ) - a₀) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
              ((k : ℝ) / (L : ℝ) - α) * Real.log (x₁ / (x₂ * (1 + x₂))) ≤
              sliceRateNo000 a₀ α + (ε + 1 / (L : ℝ)) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) by linarith) hL_pos.le
          have h6' := mul_le_mul_of_nonneg_left hε_le_gap hL_pos.le
          dsimp only [γ] at h6'; linarith [h5', h4', h6']
        calc (1 + x₁) * Real.exp _ ≤ (1 + x₁) * Real.exp (Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
                (L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_ub) (by positivity)
          _ = ((1 + x₁) * (x₁ * (1 + x₁) / (1 + x₂))) * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) := by
              rw [Real.exp_add, Real.exp_log (by positivity)]; ring
          _ ≤ C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hM_le : (M + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ L + 1)
      have hK_le : (K + 1 : ℝ) ≤ (L + 1 : ℝ) := by
        have hfl := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
        have hα1 : α < 1 := lt_trans (hαlt.trans rhoCritNo000_decimal_bracket.2) (by norm_num)
        have := mul_le_mul_of_nonneg_right hα1.le hL_pos.le
        linarith [hfl, this]
      calc (band.card : ℝ)
          ≤ ∑ _m ∈ Finset.range (M + 1), ∑ _k ∈ Finset.range (K + 1),
              (C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4))) :=
            hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => hterm m hm k hk)
        _ = (M + 1 : ℝ) * (K + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4))) := by simp; ring
        _ ≤ (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) := by
            have hpr : (M + 1 : ℝ) * (K + 1 : ℝ) ≤ (L + 1 : ℝ) ^ 2 := by
              rw [sq]; exact mul_le_mul hM_le hK_le (by positivity) (by positivity)
            exact (mul_le_mul_of_nonneg_right hpr (by positivity)).trans_eq (by ring)
    have hexp_ratio : Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) /
        (Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α)) =
        Real.exp (Lip * 2) * (Real.exp (-3 * γ)) ^ L := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; dsimp only [γ, gap]; ring
    calc (band.card : ℝ) / ((no000BallotFinset L K).card : ℝ)
        ≤ ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4))) /
            (Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α) / ((L + 1 : ℝ) ^ 3)) :=
          div_le_div₀ (by positivity) hup_b (by positivity) hlo_b
      _ = C_asym * ((L + 1 : ℝ) ^ 5 * (Real.exp (-3 * γ)) ^ L) := by
          rw [div_div_eq_mul_div,
            show ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) * (L + 1 : ℝ) ^ 3) /
                (Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α)) =
              C_up * (L + 1 : ℝ) ^ 5 *
                (Real.exp ((L : ℝ) * (sliceRateNo000 a₀ α + gap / 4)) /
                  (Real.exp (-Lip * 2) * Real.exp ((L : ℝ) * sliceRateNo000 m₁ α))) by ring,
            hexp_ratio]; dsimp only [C_asym]; ring
      _ ≤ C_asym * (Cp * (Real.exp (-γ)) ^ L) := mul_le_mul_of_nonneg_left (hpoly L) (by positivity)
      _ = (C_asym * Cp) * (1 - η) ^ L := by rw [show 1 - η = Real.exp (-γ) by ring]; ring
      _ ≤ C_big * (1 - η) ^ L := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact ⟨ε, hε_pos, η, hη_pos, hη_lt1, C_big, by positivity, fun L hL =>
    ⟨hmain L hL, fun r => fourier_from_band_subset (hmain L hL) r⟩⟩

end

end CollatzAnalytic.No000SubcriticalDecayBase

/- APAF Bioinformatics | No000SubcriticalDecayBase.lean | Approved | 2026-12-23 -/
