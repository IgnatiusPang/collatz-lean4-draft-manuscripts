/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.LowPassBallotTeleportationAndMartingale

/-!
# Discrete Wasserstein-1 Metric on `[0, 1]` & Exact Real-Line Prepending Lift (`WassersteinIntervalCore`)

Supporting core for `CollatzAnalytic.WassersteinPrependingContraction`:
1. Discrete Kantorovich-Rubinstein Wasserstein-1 distance `w1Dist L w` on `[0, 1]` (`gridPt L x = x.val / 2^L`)
   against the uniform dyadic lattice `unifGrid L g`, with zero Fourier transforms.
2. Exact real-line 3-branch prepending lift algebra (`oddBranchR`, `oddPrependLift_gridPt_eq`,
   `mulTwoLift_gridPt_eq`) showing that `oddPrependLift L x / 2^(L+1) = (x / 2^L + r_L(x)) / 3 - 1 / (3 * 2^(L+1))`
   with `r_L(x) < 3` depending strictly on `x.val % 3`.
3. General dyadic-grid refinement comparison lemmas (`abs_unifGrid_succ_sub_le`,
   `abs_threeBranch_unifGrid_sub_le`) and 1-Lipschitz tent-function bounds (`tentFunc`, `unifGrid_tentFunc_le`).
4. Mod-3 residue total variation / `L²` masses and `ballotProbH` probability weights.
-/

namespace CollatzAnalytic.WassersteinIntervalCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.LowPassBallotTeleportationAndMartingale

/-! ## 1. Discrete Kantorovich-Rubinstein `W₁` Metric on `[0, 1]` -/

/-- `1`-Lipschitz predicate on `[0, 1]`. -/
def IsOneLip (g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |g a - g b| ≤ |a - b|

/-- Dyadic grid point `x.val / 2 ^ L` in `[0, 1]`. -/
noncomputable def gridPt (L : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  (x.val : ℝ) / (2 ^ L : ℝ)

lemma gridPt_mem_Icc (L : ℕ) (x : ZMod (2 ^ L)) :
    0 ≤ gridPt L x ∧ gridPt L x ≤ 1 := by
  unfold gridPt
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) h2L.le, ?_⟩
  rw [div_le_one h2L]
  exact_mod_cast le_of_lt x.val_lt

/-- Expectation of `g` under weight function `w` on `ZMod (2 ^ L)`. -/
noncomputable def expectGrid (L : ℕ) (w : ZMod (2 ^ L) → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ x : ZMod (2 ^ L), w x * g (gridPt L x)

/-- Uniform expectation `(1 / 2^L) ∑ x, g (gridPt L x)` on `ZMod (2 ^ L)`. -/
noncomputable def unifGrid (L : ℕ) (g : ℝ → ℝ) : ℝ :=
  (1 / (2 ^ L : ℝ)) * ∑ x : ZMod (2 ^ L), g (gridPt L x)

/-- Probability weight predicate on `ZMod (2 ^ L)`. -/
def IsProbWeight (L : ℕ) (w : ZMod (2 ^ L) → ℝ) : Prop :=
  (∀ x : ZMod (2 ^ L), 0 ≤ w x) ∧ (∑ x : ZMod (2 ^ L), w x) = 1

/-- Discrete Kantorovich-Rubinstein Wasserstein-1 distance `w1Dist L w` to uniform grid. -/
noncomputable def w1Dist (L : ℕ) (w : ZMod (2 ^ L) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ g : ℝ → ℝ, IsOneLip g ∧ r = |expectGrid L w g - unifGrid L g| }

lemma expectGrid_sub_unifGrid_le_one {L : ℕ} {w : ZMod (2 ^ L) → ℝ} (hw : IsProbWeight L w)
    {g : ℝ → ℝ} (hg : IsOneLip g) :
    |expectGrid L w g - unifGrid L g| ≤ 1 := by
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hwsum : ∑ x : ZMod (2 ^ L), w x = 1 := hw.2
  have hunif_sum : ∑ y : ZMod (2 ^ L), (1 / (2 ^ L : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp [h2L.ne']
  have hdiff : expectGrid L w g - unifGrid L g =
      ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L),
        w x * (1 / (2 ^ L : ℝ)) * (g (gridPt L x) - g (gridPt L y)) := by
    unfold expectGrid unifGrid
    have hL : (∑ x : ZMod (2 ^ L), w x * g (gridPt L x)) =
        ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), w x * (1 / (2 ^ L : ℝ)) * g (gridPt L x) := by
      calc (∑ x : ZMod (2 ^ L), w x * g (gridPt L x))
          = (∑ x : ZMod (2 ^ L), w x * g (gridPt L x)) * ∑ y : ZMod (2 ^ L), (1 / (2 ^ L : ℝ)) := by
              rw [hunif_sum, mul_one]
        _ = ∑ x : ZMod (2 ^ L), (w x * g (gridPt L x)) * ∑ y : ZMod (2 ^ L), (1 / (2 ^ L : ℝ)) :=
              Finset.sum_mul _ _ _
        _ = ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), w x * (1 / (2 ^ L : ℝ)) * g (gridPt L x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
    have hR : (1 / (2 ^ L : ℝ)) * (∑ y : ZMod (2 ^ L), g (gridPt L y)) =
        ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), w x * (1 / (2 ^ L : ℝ)) * g (gridPt L y) := by
      calc (1 / (2 ^ L : ℝ)) * ∑ y : ZMod (2 ^ L), g (gridPt L y)
          = (∑ x : ZMod (2 ^ L), w x) * ((1 / (2 ^ L : ℝ)) * ∑ y : ZMod (2 ^ L), g (gridPt L y)) := by
              rw [hwsum, one_mul]
        _ = ∑ x : ZMod (2 ^ L), w x * ((1 / (2 ^ L : ℝ)) * ∑ y : ZMod (2 ^ L), g (gridPt L y)) :=
              Finset.sum_mul _ _ _
        _ = ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), w x * (1 / (2 ^ L : ℝ)) * g (gridPt L y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hdiff]
  calc |∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L),
          w x * (1 / (2 ^ L : ℝ)) * (g (gridPt L x) - g (gridPt L y))|
      ≤ ∑ x : ZMod (2 ^ L), |∑ y : ZMod (2 ^ L),
          w x * (1 / (2 ^ L : ℝ)) * (g (gridPt L x) - g (gridPt L y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L),
          |w x * (1 / (2 ^ L : ℝ)) * (g (gridPt L x) - g (gridPt L y))| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), w x * (1 / (2 ^ L : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          have hx := gridPt_mem_Icc L x
          have hy := gridPt_mem_Icc L y
          have hlip := hg _ _ hx.1 hx.2 hy.1 hy.2
          have hgap : |gridPt L x - gridPt L y| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw.1 x) (by positivity))]
          calc w x * (1 / (2 ^ L : ℝ)) * |g (gridPt L x) - g (gridPt L y)|
              ≤ w x * (1 / (2 ^ L : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (hlip.trans hgap) (mul_nonneg (hw.1 x) (by positivity))
            _ = w x * (1 / (2 ^ L : ℝ)) := mul_one _
    _ = 1 := by
          simp_rw [← Finset.mul_sum, hunif_sum, mul_one, hwsum]

lemma w1Dist_bddAbove {L : ℕ} {w : ZMod (2 ^ L) → ℝ} (hw : IsProbWeight L w) :
    BddAbove { r : ℝ | ∃ g : ℝ → ℝ, IsOneLip g ∧ r = |expectGrid L w g - unifGrid L g| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact expectGrid_sub_unifGrid_le_one hw hg

lemma w1Dist_nonneg (L : ℕ) (w : ZMod (2 ^ L) → ℝ) : 0 ≤ w1Dist L w := by
  by_cases hb : BddAbove { r : ℝ | ∃ g : ℝ → ℝ, IsOneLip g ∧ r = |expectGrid L w g - unifGrid L g| }
  · refine le_csSup hb ⟨fun _ => 0, fun _ _ _ _ _ _ => by simp, ?_⟩
    simp [expectGrid, unifGrid]
  · unfold w1Dist
    rw [Real.sSup_of_not_bddAbove hb]

lemma abs_expectGrid_sub_unifGrid_le_w1Dist {L : ℕ} {w : ZMod (2 ^ L) → ℝ}
    (hw : IsProbWeight L w) {g : ℝ → ℝ} (hg : IsOneLip g) :
    |expectGrid L w g - unifGrid L g| ≤ w1Dist L w :=
  le_csSup (w1Dist_bddAbove hw) ⟨g, hg, rfl⟩

lemma w1Dist_le_of_forall {L : ℕ} {w : ZMod (2 ^ L) → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hfor : ∀ g : ℝ → ℝ, IsOneLip g → |expectGrid L w g - unifGrid L g| ≤ B) :
    w1Dist L w ≤ B := by
  refine csSup_le ⟨0, ⟨fun _ => 0, fun _ _ _ _ _ _ => by simp, by simp [expectGrid, unifGrid]⟩⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  exact hfor g hg

lemma expectGrid_sub_const {L : ℕ} {w : ZMod (2 ^ L) → ℝ} (hw : IsProbWeight L w)
    (g : ℝ → ℝ) (c : ℝ) :
    expectGrid L w (fun t => g t - c) = expectGrid L w g - c := by
  unfold expectGrid
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]

lemma unifGrid_sub_const (L : ℕ) (g : ℝ → ℝ) (c : ℝ) :
    unifGrid L (fun t => g t - c) = unifGrid L g - c := by
  unfold unifGrid
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_sub]
  push_cast
  field_simp [h2L.ne']

/-! ## 2. Exact Real-Line 3-Branch Prepending Lift Algebra -/

/-- Exact mod-`3` carry branch `r_L(x) ∈ {0, 1, 2}` for `oddPrependLift L x`. -/
def oddBranchR (L : ℕ) (x : ZMod (2 ^ L)) : ℕ :=
  if (L + 1) % 2 = 1 then (2 + 2 * x.val) % 3 else (1 + x.val) % 3

lemma oddBranchR_lt_three (L : ℕ) (x : ZMod (2 ^ L)) : oddBranchR L x < 3 := by
  unfold oddBranchR
  split_ifs <;> omega

lemma oddBranchR_depends_only_on_mod3 (L : ℕ) {x₁ x₂ : ZMod (2 ^ L)}
    (hmod : x₁.val % 3 = x₂.val % 3) :
    oddBranchR L x₁ = oddBranchR L x₂ := by
  unfold oddBranchR
  split_ifs <;> omega

lemma two_pow_mod_three (n : ℕ) :
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      split_ifs at ih with hk <;>
        (by_cases hnext : (k + 1) % 2 = 0 <;> simp [hnext] <;> omega)

lemma three_dvd_oddPrepend_num (L : ℕ) (x : ZMod (2 ^ L)) :
    1 ≤ 2 * x.val + oddBranchR L x * 2 ^ (L + 1) ∧
    3 ∣ (2 * x.val + oddBranchR L x * 2 ^ (L + 1) - 1) := by
  have hpow := two_pow_mod_three (L + 1)
  unfold oddBranchR
  split_ifs with h1
  · have hmod2 : (L + 1) % 2 ≠ 0 := by omega
    simp only [hmod2, ↓reduceIte] at hpow
    have hr_pos : 0 < (2 + 2 * x.val) % 3 ∨ 0 < x.val := by omega
    have hge1 : 1 ≤ 2 * x.val + (2 + 2 * x.val) % 3 * 2 ^ (L + 1) := by
      rcases hr_pos with hr | hx
      · have h2p : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow (L + 1) 2 (by decide)
        nlinarith
      · omega
    refine ⟨hge1, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod : (2 * x.val + (2 + 2 * x.val) % 3 * 2 ^ (L + 1)) % 3 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod ((2 + 2 * x.val) % 3), hpow]
      omega
    omega
  · have hmod2 : (L + 1) % 2 = 0 := by omega
    simp only [hmod2, ↓reduceIte] at hpow
    have hr_pos : 0 < (1 + x.val) % 3 ∨ 0 < x.val := by omega
    have hge1 : 1 ≤ 2 * x.val + (1 + x.val) % 3 * 2 ^ (L + 1) := by
      rcases hr_pos with hr | hx
      · have h2p : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow (L + 1) 2 (by decide)
        nlinarith
      · omega
    refine ⟨hge1, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod : (2 * x.val + (1 + x.val) % 3 * 2 ^ (L + 1)) % 3 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod ((1 + x.val) % 3), hpow]
      omega
    omega

lemma oddPrependLift_val_eq (L : ℕ) (x : ZMod (2 ^ L)) :
    3 * (oddPrependLift L x).val + 1 = 2 * x.val + oddBranchR L x * 2 ^ (L + 1) := by
  obtain ⟨hge1, hdvd⟩ := three_dvd_oddPrepend_num L x
  let num : ℕ := 2 * x.val + oddBranchR L x * 2 ^ (L + 1) - 1
  let y : ℕ := num / 3
  have hy3 : 3 * y = num := Nat.mul_div_cancel' hdvd
  have hlt_num : num < 3 * 2 ^ (L + 1) := by
    have hxlt : x.val < 2 ^ L := x.val_lt
    have hrlt : oddBranchR L x ≤ 2 := Nat.lt_succ_iff.mp (oddBranchR_lt_three L x)
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
    have hrmul : oddBranchR L x * 2 ^ (L + 1) ≤ 2 * 2 ^ (L + 1) := Nat.mul_le_mul_right _ hrlt
    dsimp [num]
    omega
  have hylt : y < 2 ^ (L + 1) := by omega
  have h3_zmod : (3 : ZMod (2 ^ (L + 1))) * (y : ZMod (2 ^ (L + 1))) = mulTwoLift L x - 1 := by
    have hnat : 3 * y + 1 = 2 * x.val + oddBranchR L x * 2 ^ (L + 1) := by
      dsimp [num] at hy3; omega
    have h2z : ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 1))) = 0 := ZMod.natCast_self _
    have hcast : (3 : ZMod (2 ^ (L + 1))) * (y : ZMod (2 ^ (L + 1))) + 1 = mulTwoLift L x := by
      have hz := congrArg (fun n : ℕ => (n : ZMod (2 ^ (L + 1)))) hnat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hz
      rw [h2z, mul_zero, add_zero] at hz
      simpa [mulTwoLift] using hz
    linear_combination hcast
  have hy_eq : (y : ZMod (2 ^ (L + 1))) = oddPrependLift L x := by
    have hmul := congrArg (inv3ZMod (L + 1) * ·) h3_zmod
    rw [← mul_assoc, mul_comm (inv3ZMod (L + 1)) 3, three_inv3_cancel, one_mul] at hmul
    exact hmul
  have hval : (oddPrependLift L x).val = y := by
    rw [← hy_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
  rw [hval]
  dsimp [num] at hy3
  omega

lemma oddPrependLift_gridPt_eq (L : ℕ) (x : ZMod (2 ^ L)) :
    gridPt (L + 1) (oddPrependLift L x) =
      (gridPt L x + (oddBranchR L x : ℝ)) / 3 - 1 / (3 * (2 ^ (L + 1) : ℝ)) := by
  have hnat : (3 : ℝ) * ((oddPrependLift L x).val : ℝ) + 1 =
      2 * (x.val : ℝ) + (oddBranchR L x : ℝ) * (2 ^ (L + 1) : ℝ) := by
    exact_mod_cast oddPrependLift_val_eq L x
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have h2L1 : (2 ^ (L + 1) : ℝ) = 2 * (2 ^ L : ℝ) := by rw [pow_succ]; ring
  unfold gridPt
  rw [h2L1] at hnat ⊢
  field_simp [h2L.ne']
  linarith

lemma mulTwoLift_gridPt_eq (L : ℕ) (x : ZMod (2 ^ L)) :
    gridPt (L + 1) (mulTwoLift L x) = gridPt L x := by
  unfold gridPt
  rw [mulTwoLift_val, pow_succ]
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  push_cast
  field_simp [h2L.ne']

/-! ## 3. Uniform Grid Refinement & Tent Function Bounds -/

/-- General grid-refinement comparison between resolution `N` and resolution `m * N`. -/
lemma abs_fineGrid_sub_coarseGrid_le (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {g : ℝ → ℝ} (hg : IsOneLip g) :
    |(1 / ((m * N : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m * N), g ((j : ℝ) / ((m * N : ℕ) : ℝ)) -
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g ((k : ℝ) / (N : ℝ))| ≤
      ((m - 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmN_pos : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hN
  let P := Finset.range N ×ˢ Finset.range m
  have hbij : ∑ j ∈ Finset.range (m * N), g ((j : ℝ) / ((m * N : ℕ) : ℝ)) =
      ∑ p ∈ P, g (((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun p _ => m * p.1 + p.2) ?_ ?_ ?_ ?_
    · intro ⟨k, i⟩ hp
      simp only [P, Finset.mem_product, Finset.mem_range] at hp ⊢
      nlinarith
    · intro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
      simp only [P, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have heq' : m * k₁ + i₁ = m * k₂ + i₂ := heq
      have hk : k₁ = k₂ := by
        have h1 := congrArg (· / m) heq'
        simpa only [Nat.mul_add_div hm, Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, add_zero] using h1
      have hi : i₁ = i₂ := by
        have h2 := congrArg (· % m) heq'
        simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] using h2
      subst hk; subst hi; rfl
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨(j / m, j % m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hj),
        Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩, Nat.div_add_mod j m⟩
    · intro _ _; rfl
  have hcoarse : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g ((k : ℝ) / (N : ℝ)) =
      (1 / ((m * N : ℕ) : ℝ)) * ∑ p ∈ P, g ((p.1 : ℝ) / (N : ℝ)) := by
    have hP : ∑ p ∈ P, g ((p.1 : ℝ) / (N : ℝ)) =
        (m : ℝ) * ∑ k ∈ Finset.range N, g ((k : ℝ) / (N : ℝ)) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [hP]
    push_cast
    field_simp [hm_pos.ne', hN_pos.ne']
  rw [hbij, hcoarse, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m * N : ℕ) : ℝ))]
  calc (1 / ((m * N : ℕ) : ℝ)) *
        |∑ p ∈ P, (g (((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ)) - g ((p.1 : ℝ) / (N : ℝ)))|
      ≤ (1 / ((m * N : ℕ) : ℝ)) *
          ∑ p ∈ P, |g (((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ)) - g ((p.1 : ℝ) / (N : ℝ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((m * N : ℕ) : ℝ)) * ∑ _p ∈ P, (((m - 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
        simp only [P, Finset.mem_product, Finset.mem_range] at hp
        have ha0 : (0 : ℝ) ≤ ((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) := by positivity
        have ha1 : ((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hmN_pos]
          exact_mod_cast (by nlinarith : m * p.1 + p.2 ≤ m * N)
        have hb0 : (0 : ℝ) ≤ (p.1 : ℝ) / (N : ℝ) := by positivity
        have hb1 : (p.1 : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hN_pos]; exact_mod_cast le_of_lt hp.1
        have hlip := hg _ _ ha0 ha1 hb0 hb1
        have hgap : ((m * p.1 + p.2 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) - (p.1 : ℝ) / (N : ℝ) =
            (p.2 : ℝ) / ((m * N : ℕ) : ℝ) := by
          push_cast; field_simp [hm_pos.ne', hN_pos.ne']; ring
        have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) / ((m * N : ℕ) : ℝ) := by positivity
        rw [hgap, abs_of_nonneg hp2_nn] at hlip
        refine hlip.trans (div_le_div_of_nonneg_right ?_ hmN_pos.le)
        exact_mod_cast (by omega : p.2 ≤ m - 1)
    _ = ((m - 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, mul_comm N m]
        field_simp [hmN_pos.ne']

lemma unifGrid_eq_range (L : ℕ) (g : ℝ → ℝ) :
    unifGrid L g = (1 / (2 ^ L : ℝ)) * ∑ k ∈ Finset.range (2 ^ L), g ((k : ℝ) / (2 ^ L : ℝ)) := by
  unfold unifGrid
  congr 1
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro x₁ _ x₂ _ h; exact ZMod.val_injective (2 ^ L) h
  · intro k hk
    have hlt : k < 2 ^ L := Finset.mem_range.mp hk
    exact ⟨(k : ZMod (2 ^ L)), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]⟩
  · intro _ _; rfl

lemma abs_unifGrid_succ_sub_le (L : ℕ) {g : ℝ → ℝ} (hg : IsOneLip g) :
    |unifGrid (L + 1) g - unifGrid L g| ≤ 1 / (2 ^ (L + 1) : ℝ) := by
  rw [unifGrid_eq_range (L + 1), unifGrid_eq_range L]
  have h2p : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
  have hLpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have h := abs_fineGrid_sub_coarseGrid_le 2 (2 ^ L) (by decide) hLpos hg
  rw [← h2p] at h
  norm_cast at h ⊢

lemma abs_threeBranch_unifGrid_sub_le (L : ℕ) {g : ℝ → ℝ} (hg : IsOneLip g) :
    |(1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, unifGrid L (fun t => g ((t + (r : ℝ)) / 3))) -
      unifGrid (L + 1) g| ≤ 1 / (2 ^ L : ℝ) := by
  have hLpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have hL1pos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow (L + 1) 2 (by decide)
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hsum_eq : (1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, unifGrid L (fun t => g ((t + (r : ℝ)) / 3))) =
      (1 / ((3 * 2 ^ L : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ)) := by
    simp_rw [unifGrid_eq_range L]
    have hmul_sum : (∑ r ∈ Finset.range 3, (1 / (2 ^ L : ℝ)) *
        ∑ k ∈ Finset.range (2 ^ L), g (((k : ℝ) / (2 ^ L : ℝ) + (r : ℝ)) / 3)) =
        (1 / (2 ^ L : ℝ)) * ∑ r ∈ Finset.range 3,
          ∑ k ∈ Finset.range (2 ^ L), g (((k : ℝ) / (2 ^ L : ℝ) + (r : ℝ)) / 3) :=
      (Finset.mul_sum _ _ _).symm
    rw [hmul_sum, ← mul_assoc]
    have hcoef : (1 / 3 : ℝ) * (1 / (2 ^ L : ℝ)) = 1 / ((3 * 2 ^ L : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcoef]
    congr 1
    symm
    let Q := Finset.range 3 ×ˢ Finset.range (2 ^ L)
    calc ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ))
        = ∑ p ∈ Q, g (((p.1 * 2 ^ L + p.2 : ℕ) : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ)) := by
            symm
            refine Finset.sum_bij (fun p _ => p.1 * 2 ^ L + p.2) ?_ ?_ ?_ ?_
            · intro ⟨r, k⟩ hp; simp only [Q, Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith
            · intro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ heq
              simp only [Q, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              have heq' : r₁ * 2 ^ L + k₁ = r₂ * 2 ^ L + k₂ := heq
              have hr : r₁ = r₂ := by
                have h1 := congrArg (· / 2 ^ L) heq'
                rw [mul_comm r₁ (2 ^ L), mul_comm r₂ (2 ^ L)] at h1
                simpa only [Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, add_zero] using h1
              have hk : k₁ = k₂ := by
                have h2 := congrArg (· % 2 ^ L) heq'
                rw [mul_comm r₁ (2 ^ L), mul_comm r₂ (2 ^ L)] at h2
                simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.2, Nat.mod_eq_of_lt hp₂.2] using h2
              subst hr; subst hk; rfl
            · intro s hs; simp only [Finset.mem_range] at hs
              refine ⟨(s / 2 ^ L, s % 2 ^ L),
                Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [mul_comm] at hs; exact Nat.div_lt_of_lt_mul hs),
                  Finset.mem_range.mpr (Nat.mod_lt _ hLpos)⟩,
                Nat.div_add_mod' s (2 ^ L)⟩
            · intro _ _; rfl
      _ = ∑ r ∈ Finset.range 3, ∑ k ∈ Finset.range (2 ^ L), g (((k : ℝ) / (2 ^ L : ℝ) + (r : ℝ)) / 3) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
            congr 1; push_cast; field_simp [h2L.ne']; ring
  let fine : ℝ := (1 / ((6 * 2 ^ L : ℕ) : ℝ)) *
    ∑ j ∈ Finset.range (6 * 2 ^ L), g ((j : ℝ) / ((6 * 2 ^ L : ℕ) : ℝ))
  have hfine1 : |fine - (1 / ((3 * 2 ^ L : ℕ) : ℝ)) *
      ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ))| ≤
      1 / ((6 * 2 ^ L : ℕ) : ℝ) := by
    have h := abs_fineGrid_sub_coarseGrid_le 2 (3 * 2 ^ L) (by decide) (by omega) hg
    have h6 : 2 * (3 * 2 ^ L) = 6 * 2 ^ L := by ring
    rw [h6] at h
    exact h.trans_eq (by simp)
  have hfine2 : |fine - unifGrid (L + 1) g| ≤ 2 / ((6 * 2 ^ L : ℕ) : ℝ) := by
    rw [unifGrid_eq_range (L + 1)]
    have h := abs_fineGrid_sub_coarseGrid_le 3 (2 ^ (L + 1)) (by decide) hL1pos hg
    have h6 : 3 * 2 ^ (L + 1) = 6 * 2 ^ L := by rw [pow_succ]; ring
    have hnum : ((3 - 1 : ℕ) : ℝ) / ((6 * 2 ^ L : ℕ) : ℝ) = 2 / ((6 * 2 ^ L : ℕ) : ℝ) := by norm_num
    rw [h6] at h
    have h' := h.trans_eq hnum
    simpa [fine] using h'
  rw [hsum_eq]
  have htri : |(1 / ((3 * 2 ^ L : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ)) - unifGrid (L + 1) g| ≤
      |fine - (1 / ((3 * 2 ^ L : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ))| +
      |fine - unifGrid (L + 1) g| := by
    calc _ = |(fine - unifGrid (L + 1) g) - (fine - (1 / ((3 * 2 ^ L : ℕ) : ℝ)) *
              ∑ s ∈ Finset.range (3 * 2 ^ L), g ((s : ℝ) / ((3 * 2 ^ L : ℕ) : ℝ)))| := by
              ring_nf
      _ ≤ |fine - unifGrid (L + 1) g| + |fine - _| := abs_sub _ _
      _ = _ := add_comm _ _
  have hcomb : 1 / ((6 * 2 ^ L : ℕ) : ℝ) + 2 / ((6 * 2 ^ L : ℕ) : ℝ) ≤ 1 / (2 ^ L : ℝ) := by
    push_cast; field_simp [h2L.ne']; norm_num
  linarith

/-! ## 4. 1-Lipschitz Tent Function & Dyadic Interval Bound -/

/-- `1`-clipped tent function equal to `1` on `[2^(-M), 2^(1-M)]` and `0` outside `[2^(-M)-δ, 2^(1-M)+δ]`. -/
noncomputable def tentFunc (M : ℕ) (δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (1 - (max 0 (1 / (2 ^ M : ℝ) - t) + max 0 (t - 2 / (2 ^ M : ℝ))) / δ)

lemma tentFunc_nonneg (M : ℕ) (δ t : ℝ) : 0 ≤ tentFunc M δ t := le_max_left _ _

lemma tentFunc_le_one (M : ℕ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : tentFunc M δ t ≤ 1 := by
  unfold tentFunc
  refine max_le (by norm_num) ?_
  have hnum : 0 ≤ max 0 (1 / (2 ^ M : ℝ) - t) + max 0 (t - 2 / (2 ^ M : ℝ)) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  linarith [div_nonneg hnum hδ.le]

lemma tentFunc_eq_one_on_dyadic (M : ℕ) {t : ℝ}
    (hlo : 1 / (2 ^ M : ℝ) ≤ t) (hhi : t ≤ 2 / (2 ^ M : ℝ)) :
    tentFunc M δ t = 1 := by
  unfold tentFunc
  have h1 : max 0 (1 / (2 ^ M : ℝ) - t) = 0 := max_eq_left (by linarith)
  have h2 : max 0 (t - 2 / (2 ^ M : ℝ)) = 0 := max_eq_left (by linarith)
  rw [h1, h2, add_zero, zero_div, sub_zero]
  norm_num

lemma tentFunc_eq_zero_of_lt (M : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ 1 / (2 ^ M : ℝ) - δ) :
    tentFunc M δ t = 0 := by
  unfold tentFunc
  have h1 : δ ≤ max 0 (1 / (2 ^ M : ℝ) - t) := le_trans (by linarith) (le_max_right _ _)
  have h2 : 0 ≤ max 0 (t - 2 / (2 ^ M : ℝ)) := le_max_left _ _
  have hdiv : 1 ≤ (max 0 (1 / (2 ^ M : ℝ) - t) + max 0 (t - 2 / (2 ^ M : ℝ))) / δ :=
    (one_le_div hδ).mpr (by linarith)
  exact max_eq_left (by linarith)

lemma tentFunc_eq_zero_of_gt (M : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 2 / (2 ^ M : ℝ) + δ ≤ t) :
    tentFunc M δ t = 0 := by
  unfold tentFunc
  have h1 : 0 ≤ max 0 (1 / (2 ^ M : ℝ) - t) := le_max_left _ _
  have h2 : δ ≤ max 0 (t - 2 / (2 ^ M : ℝ)) := le_trans (by linarith) (le_max_right _ _)
  have hdiv : 1 ≤ (max 0 (1 / (2 ^ M : ℝ) - t) + max 0 (t - 2 / (2 ^ M : ℝ))) / δ :=
    (one_le_div hδ).mpr (by linarith)
  exact max_eq_left (by linarith)

lemma tentFunc_scaled_isOneLip (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsOneLip (fun t => δ * tentFunc M δ t) := by
  intro a b _ _ _ _
  let A : ℝ := 1 / (2 ^ M : ℝ)
  let B : ℝ := 2 / (2 ^ M : ℝ)
  have hAB : A < B := by
    have hpos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
    dsimp [A, B]; exact div_lt_div_of_pos_right (by norm_num) hpos
  let φ : ℝ → ℝ := fun t => max 0 (A - t) + max 0 (t - B)
  have hφ_piece : ∀ t : ℝ, (t ≤ A → φ t = A - t) ∧
      (A ≤ t → t ≤ B → φ t = 0) ∧ (B ≤ t → φ t = t - B) := by
    intro t; dsimp [φ]
    refine ⟨fun ht => ?_, fun htA htB => ?_, fun ht => ?_⟩
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
  have hφ_lip : |φ a - φ b| ≤ |a - b| := by
    by_cases haA : a ≤ A
    · have haB : a ≤ B := le_trans haA hAB.le
      rw [(hφ_piece a).1 haA]
      by_cases hbA : b ≤ A
      · rw [(hφ_piece b).1 hbA, show A - a - (A - b) = -(a - b) by ring, abs_neg]
      · by_cases hbB : b ≤ B
        · rw [(hφ_piece b).2.1 (le_of_not_ge hbA) hbB, sub_zero,
            abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [(hφ_piece b).2.2 (le_of_not_ge hbB), abs_of_nonpos (by linarith : a - b ≤ 0), abs_le]
          constructor <;> linarith
    · by_cases haB : a ≤ B
      · rw [(hφ_piece a).2.1 (le_of_not_ge haA) haB]
        by_cases hbA : b ≤ A
        · rw [(hφ_piece b).1 hbA, zero_sub, abs_neg,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · by_cases hbB : b ≤ B
          · rw [(hφ_piece b).2.1 (le_of_not_ge hbA) hbB, sub_zero, abs_zero]
            exact abs_nonneg _
          · rw [(hφ_piece b).2.2 (le_of_not_ge hbB), zero_sub, abs_neg,
              abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have haB_le : B ≤ a := le_of_not_ge haB
        rw [(hφ_piece a).2.2 haB_le]
        by_cases hbA : b ≤ A
        · rw [(hφ_piece b).1 hbA, abs_of_nonneg (by linarith : 0 ≤ a - b), abs_le]
          constructor <;> linarith
        · by_cases hbB : b ≤ B
          · rw [(hφ_piece b).2.1 (le_of_not_ge hbA) hbB, sub_zero,
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [(hφ_piece b).2.2 (le_of_not_ge hbB), show a - B - (b - B) = a - b by ring]
  have hmul : ∀ t : ℝ, δ * tentFunc M δ t = max 0 (δ - φ t) := by
    intro t
    unfold tentFunc
    dsimp [φ, A, B]
    rw [mul_max_of_nonneg _ _ hδ.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hδ.ne']
  change |δ * tentFunc M δ a - δ * tentFunc M δ b| ≤ |a - b|
  rw [hmul a, hmul b]
  have hdiff : |(max 0 (δ - φ a)) - (max 0 (δ - φ b))| ≤ |(δ - φ a) - (δ - φ b)| := by
    rcases le_total 0 (δ - φ a) with ha | ha <;> rcases le_total 0 (δ - φ b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  calc |(max 0 (δ - φ a)) - (max 0 (δ - φ b))|
      ≤ |(δ - φ a) - (δ - φ b)| := hdiff
    _ = |φ a - φ b| := by rw [show (δ - φ a) - (δ - φ b) = -(φ a - φ b) by ring, abs_neg]
    _ ≤ |a - b| := hφ_lip

lemma unifGrid_tentFunc_le (K M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    unifGrid (K + M) (tentFunc M δ) ≤
      1 / (2 ^ M : ℝ) + 2 * δ + 2 / (2 ^ (K + M) : ℝ) := by
  let N : ℕ := 2 ^ (K + M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let lo : ℤ := Int.ceil ((1 / (2 ^ M : ℝ) - δ) * (N : ℝ))
  let hi : ℤ := Int.floor ((2 / (2 ^ M : ℝ) + δ) * (N : ℝ))
  let W : Finset (ZMod N) := Finset.univ.filter (fun x : ZMod N =>
    lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ hi)
  have h2N : (2 : ℝ) ^ (K + M) = (N : ℝ) := by dsimp [N]; norm_cast
  have hsplit : ∑ x : ZMod N, tentFunc M δ (gridPt (K + M) x) =
      ∑ x ∈ W, tentFunc M δ (gridPt (K + M) x) := by
    refine (Finset.sum_subset (Finset.subset_univ W) fun x _ hx => ?_).symm
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have hxr : (x.val : ℝ) < (1 / (2 ^ M : ℝ) - δ) * (N : ℝ) := by
        by_contra hge
        have hle : lo ≤ (x.val : ℤ) := Int.ceil_le.mpr (not_lt.mp hge)
        omega
      have hgx : gridPt (K + M) x ≤ 1 / (2 ^ M : ℝ) - δ := by
        unfold gridPt; rw [h2N]
        exact (div_le_iff₀ hN_pos).mpr (by linarith)
      exact tentFunc_eq_zero_of_lt M hδ hgx
    · have hxr : (2 / (2 ^ M : ℝ) + δ) * (N : ℝ) < (x.val : ℝ) := by
        by_contra hle
        have hfl : (x.val : ℤ) ≤ hi := Int.le_floor.mpr (not_lt.mp hle)
        omega
      have hgx : 2 / (2 ^ M : ℝ) + δ ≤ gridPt (K + M) x := by
        unfold gridPt; rw [h2N]
        exact (le_div_iff₀ hN_pos).mpr (by linarith)
      exact tentFunc_eq_zero_of_gt M hδ hgx
  have hsum_le : ∑ x ∈ W, tentFunc M δ (gridPt (K + M) x) ≤ (W.card : ℝ) := by
    calc ∑ x ∈ W, tentFunc M δ (gridPt (K + M) x)
        ≤ ∑ _x ∈ W, (1 : ℝ) := Finset.sum_le_sum fun x _ => tentFunc_le_one M hδ _
      _ = (W.card : ℝ) := by simp
  have hW_card : (W.card : ℝ) ≤ (1 / (2 ^ M : ℝ) + 2 * δ) * (N : ℝ) + 2 := by
    have hsub : W ⊆ (Finset.Icc lo hi).image (fun z : ℤ => ((z.toNat : ℕ) : ZMod N)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      refine Finset.mem_image.mpr ⟨(x.val : ℤ), Finset.mem_Icc.mpr hx.2, ?_⟩
      rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
    have hcard_nat : W.card ≤ (hi + 1 - lo).toNat := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
      rw [Int.card_Icc]
    have hcard_real : (W.card : ℝ) ≤ max ((hi + 1 - lo : ℤ) : ℝ) 0 := by
      have hc : (W.card : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := by exact_mod_cast hcard_nat
      rcases le_total 0 (hi + 1 - lo) with hpos | hneg
      · have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hpos
        have hr : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast this
        linarith [le_max_left ((hi + 1 - lo : ℤ) : ℝ) 0]
      · have : (hi + 1 - lo).toNat = 0 := Int.toNat_eq_zero.mpr hneg
        rw [this, Nat.cast_zero] at hc
        exact hc.trans (le_max_right _ _)
    have hlo_ge : (1 / (2 ^ M : ℝ) - δ) * (N : ℝ) ≤ (lo : ℝ) := Int.le_ceil _
    have hhi_le : (hi : ℝ) ≤ (2 / (2 ^ M : ℝ) + δ) * (N : ℝ) := Int.floor_le _
    have hgap : (hi : ℝ) + 1 - (lo : ℝ) ≤ (1 / (2 ^ M : ℝ) + 2 * δ) * (N : ℝ) + 2 := by
      have hdiff : (2 / (2 ^ M : ℝ) + δ) * (N : ℝ) - (1 / (2 ^ M : ℝ) - δ) * (N : ℝ) =
          (1 / (2 ^ M : ℝ) + 2 * δ) * (N : ℝ) := by ring
      linarith
    have hpos_rhs : 0 ≤ (1 / (2 ^ M : ℝ) + 2 * δ) * (N : ℝ) + 2 := by positivity
    refine hcard_real.trans (max_le ?_ hpos_rhs)
    push_cast at *; linarith
  have hmain : (1 / (N : ℝ)) * ∑ x : ZMod N, tentFunc M δ (gridPt (K + M) x) ≤
      1 / (2 ^ M : ℝ) + 2 * δ + 2 / (N : ℝ) := by
    rw [hsplit]
    calc (1 / (N : ℝ)) * ∑ x ∈ W, tentFunc M δ (gridPt (K + M) x)
        ≤ (1 / (N : ℝ)) * (W.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ)) * ((1 / (2 ^ M : ℝ) + 2 * δ) * (N : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hW_card (by positivity)
      _ = 1 / (2 ^ M : ℝ) + 2 * δ + 2 / (N : ℝ) := by
          field_simp [hN_pos.ne']
  simpa [unifGrid, N] using hmain

/-! ## 5. Mod-3 Residue Masses & Probability Normalisation -/

/-- Total weight on residue class `r (mod 3)`. -/
noncomputable def mod3Mass (L : ℕ) (w : ZMod (2 ^ L) → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => x.val % 3 = r), w x

/-- Total weight on odd-branch shift `oddBranchR L x = r`. -/
noncomputable def mod3BranchMass (L : ℕ) (w : ZMod (2 ^ L) → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => oddBranchR L x = r), w x

/-- Total variation distance on `ZMod 3` relative to uniform `(1/3, 1/3, 1/3)`. -/
noncomputable def mod3TV (L : ℕ) (w : ZMod (2 ^ L) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ Finset.range 3, |mod3Mass L w r - 1 / 3|

/-- Squared `L²` distance on `ZMod 3` relative to uniform `(1/3, 1/3, 1/3)`. -/
noncomputable def mod3L2Sq (L : ℕ) (w : ZMod (2 ^ L) → ℝ) : ℝ :=
  ∑ r ∈ Finset.range 3, (mod3Mass L w r - 1 / 3) ^ 2

lemma sum_mod3BranchMass {L : ℕ} {w : ZMod (2 ^ L) → ℝ} (hw : IsProbWeight L w) :
    ∑ r ∈ Finset.range 3, mod3BranchMass L w r = 1 := by
  unfold mod3BranchMass
  rw [← Finset.sum_biUnion]
  · have huniv : (Finset.range 3).biUnion (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => oddBranchR L x = r)) =
        Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨oddBranchR L x, oddBranchR_lt_three L x, rfl⟩⟩
    rw [huniv, hw.2]
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)

/-- Normalised strict-ballot probability weight for general height `numH / denH`. -/
noncomputable def ballotProbH (numH denH L : ℕ) : ZMod (2 ^ L) → ℝ :=
  fun x => ballotLiftIndH numH denH L x / (∑ y : ZMod (2 ^ L), ballotLiftIndH numH denH L y)

lemma ballotLiftIndH_nonneg (numH denH L : ℕ) (x : ZMod (2 ^ L)) :
    0 ≤ ballotLiftIndH numH denH L x := by
  unfold ballotLiftIndH
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma ballotProbH_isProbWeight {numH denH L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH numH denH L y) :
    IsProbWeight L (ballotProbH numH denH L) := by
  refine ⟨fun x => div_nonneg (ballotLiftIndH_nonneg numH denH L x) hpos.le, ?_⟩
  unfold ballotProbH
  rw [← Finset.sum_div, div_self hpos.ne']

lemma ballotProbH_eq_even_odd_mixture {L numH denH : ℕ} (hH : 2 * denH < numH)
    (_hpos : 0 < ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y) :
    let M₀ : ℝ := ∑ x : ZMod (2 ^ L), ballotLiftIndH numH (2 * denH) L x
    let M₁ : ℝ := ∑ x : ZMod (2 ^ L), ballotLiftIndH (3 * numH) (2 * denH) L x
    M₀ + M₁ = ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y ∧
    (∀ x : ZMod (2 ^ L),
      ballotProbH numH denH (L + 1) (mulTwoLift L x) =
        ballotLiftIndH numH (2 * denH) L x / (M₀ + M₁)) ∧
    (∀ x : ZMod (2 ^ L),
      ballotProbH numH denH (L + 1) (oddPrependLift L x) =
        ballotLiftIndH (3 * numH) (2 * denH) L x / (M₀ + M₁)) := by
  have htele := prepending_disjoint_lift_and_fourier_teleportation L numH denH hH
  have hdisj : Disjoint (Finset.image (mulTwoLift L) Finset.univ)
      (Finset.image (oddPrependLift L) Finset.univ) := by
    rw [Finset.disjoint_left]
    rintro y hy0 hy1
    rcases Finset.mem_image.mp hy0 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨x₂, _, heq⟩
    exact mulTwoLift_ne_oddPrependLift L x₁ x₂ heq.symm
  have hunion : Finset.image (mulTwoLift L) Finset.univ ∪
      Finset.image (oddPrependLift L) Finset.univ = (Finset.univ : Finset (ZMod (2 ^ (L + 1)))) := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (mulTwoLift_inj L),
      Finset.card_image_of_injective _ (oddPrependLift_inj L),
      Finset.card_univ, ZMod.card, ZMod.card, pow_succ]
    ring
  have hsum : (∑ x : ZMod (2 ^ L), ballotLiftIndH numH (2 * denH) L x) +
      (∑ x : ZMod (2 ^ L), ballotLiftIndH (3 * numH) (2 * denH) L x) =
      ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y := by
    calc _ = (∑ x : ZMod (2 ^ L), ballotLiftIndH numH denH (L + 1) (mulTwoLift L x)) +
            (∑ x : ZMod (2 ^ L), ballotLiftIndH numH denH (L + 1) (oddPrependLift L x)) := by
            congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
            · exact (htele.1 x).symm
            · exact (htele.2.1 x).symm
      _ = (∑ y ∈ Finset.image (mulTwoLift L) Finset.univ, ballotLiftIndH numH denH (L + 1) y) +
            (∑ y ∈ Finset.image (oddPrependLift L) Finset.univ, ballotLiftIndH numH denH (L + 1) y) := by
            rw [Finset.sum_image (fun x₁ _ x₂ _ h => mulTwoLift_inj L h),
              Finset.sum_image (fun x₁ _ x₂ _ h => oddPrependLift_inj L h)]
      _ = _ := by rw [← Finset.sum_union hdisj, hunion]
  refine ⟨hsum, fun x => ?_, fun x => ?_⟩
  · unfold ballotProbH; rw [htele.1 x, hsum]
  · unfold ballotProbH; rw [htele.2.1 x, hsum]

end CollatzAnalytic.WassersteinIntervalCore

/- APAF Bioinformatics | WassersteinIntervalCore.lean | Approved | 2026-12-10 -/
