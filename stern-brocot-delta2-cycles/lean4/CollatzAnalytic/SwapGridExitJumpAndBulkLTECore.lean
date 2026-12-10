/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import CollatzAnalytic.SwapGridConstantZCore

/-!
# Supporting Core: Swap-Grid Exit-Jump & Bulk `2`-Adic LTE `m_C ≥ 2` (`Track 28A`)

Isolates the unconditional arithmetic and trigonometric gains along the upper boundary of
constant-`Z` components on `B_{k, 1/20}` and bulk `2`-adic Lifting-the-Exponent (`k = 1`):
1. `srem_step_div3_of_not_dvd` & `abs_srem_exit_jump_bounds`: at any bad point `(r, a)` (`4 ≤ L - 2r`)
   with `3 ∤ srem(L - 2r, gridResidue L k r a)`, stepping `(r, a) → (r + 1, a + 1)` lands in
   `[4/15, 2/5] * 2^(L - 2r - 2)`.
2. `abs_cos_exit_jump_le`: forced cosine contraction `|cos(...)| ≤ cos(4π/15) ≤ 67/100`.
3. `two_pow_dvd_three_pow_sub_one_bound`: pure `2`-adic LTE bound `2^M ∣ 3^v - 1 → 2^M ≤ 4 * v`
   for all `v ≥ 1`, paired with `¬ (8 ∣ 3^v + 1)`.
4. `bulk_interior_k1_mC_ge_two`: for `k = 1`, any bulk interior component (`Z_C ≠ -1`, `4 * L < 2^M`)
   cannot have `|Z_C| = 3^v` (`m_C ≥ 2`).
-/

namespace CollatzAnalytic.SwapGridExitJumpAndBulkLTECore

open Real
open CollatzAnalytic.SwapGridConstantZCore

/-! ## 1. Deterministic Exit-Jump Along Upper Boundary `3 ∤ srem` -/

lemma srem_step_div3_of_not_dvd {L k r a : ℕ}
    (hbad : IsBadGridPoint L k r a) (hM4 : 4 ≤ L - 2 * r)
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 2 * r) (gridResidue L k r a))) :
    let q : ℤ := (2 : ℤ) ^ (L - 2 * (r + 1))
    let u : ℤ := srem (L - 2 * r) (gridResidue L k r a)
    let u' : ℤ := srem (L - 2 * (r + 1)) (gridResidue L k (r + 1) (a + 1))
    3 * u' = u + q ∨ 3 * u' = u - q := by
  intro q u u'
  have hM_eq : L - 2 * r = (L - 2 * (r + 1)) + 2 := by omega
  have hM_le : L - 2 * (r + 1) ≤ L - 2 * r := by omega
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hdvd2 : q ∣ 3 ^ a * (3 * u' - u) := by
    let Z : ℤ := zGrid L k r a
    let Z' : ℤ := zGrid L k (r + 1) (a + 1)
    have hZ_eq : Z = (3 : ℤ) ^ a * u := rfl
    have hZ'_eq : Z' = (3 : ℤ) ^ (a + 1) * u' := rfl
    have hdvd_sub : q ∣ Z' - Z := by
      have hsub : Z' - Z = (Z' + (k : ℤ)) - (Z + (k : ℤ)) := by ring
      rw [hsub]
      refine dvd_sub (zGrid_add_k_dvd_two_pow L k (r + 1) (a + 1)) ?_
      exact dvd_trans (pow_dvd_pow (2 : ℤ) hM_le) (zGrid_add_k_dvd_two_pow L k r a)
    have hmul : Z' - Z = (3 : ℤ) ^ a * (3 * u' - u) := by
      rw [hZ'_eq, hZ_eq, pow_succ]; ring
    rwa [hmul] at hdvd_sub
  have hcop : IsCoprime q ((3 : ℤ) ^ a) := by
    rw [Int.isCoprime_iff_nat_coprime]
    have h1 : (2 : ℤ).natAbs = 2 := rfl
    have h2 : (3 : ℤ).natAbs = 3 := rfl
    change Nat.Coprime (((2 : ℤ) ^ (L - 2 * (r + 1))).natAbs) (((3 : ℤ) ^ a).natAbs)
    rw [Int.natAbs_pow, Int.natAbs_pow, h1, h2]
    exact Nat.Coprime.pow (L - 2 * (r + 1)) a (by decide)
  have hdvd_diff : q ∣ 3 * u' - u := hcop.dvd_of_dvd_mul_left hdvd2
  rcases hdvd_diff with ⟨m, hm⟩
  have hu_le : 5 * |u| ≤ q := by
    have hb := hbad.2
    have h2pow : (2 : ℤ) ^ (L - 2 * r) = 4 * q := by
      dsimp [q]; rw [hM_eq, pow_add]; ring
    change 20 * |u| ≤ (2 : ℤ) ^ (L - 2 * r) at hb
    linarith
  have hu'_le : 2 * |u'| ≤ q := abs_two_mul_srem_le _ _
  have hqm_bound : |q * m| < 2 * q := by
    have h1 : |3 * u' - u| ≤ 3 * |u'| + |u| := by
      have htri : |3 * u' - u| ≤ |3 * u'| + |u| := abs_sub (3 * u') u
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at htri
      exact htri
    change 3 * u' - u = q * m at hm
    rw [hm] at h1
    linarith
  have hm_abs : |m| < 2 := by
    rw [abs_mul, abs_of_pos hq_pos] at hqm_bound
    nlinarith
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
    rcases abs_cases m with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> omega
  rcases hm_cases with rfl | rfl | rfl
  · right; linarith
  · exfalso
    apply hndvd3
    refine ⟨u', ?_⟩
    linarith
  · left; linarith

lemma abs_srem_exit_jump_bounds {L k r a : ℕ}
    (hbad : IsBadGridPoint L k r a) (hM4 : 4 ≤ L - 2 * r)
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 2 * r) (gridResidue L k r a))) :
    let q : ℤ := (2 : ℤ) ^ (L - 2 * (r + 1))
    let u' : ℤ := srem (L - 2 * (r + 1)) (gridResidue L k (r + 1) (a + 1))
    4 * q ≤ 15 * |u'| ∧ 5 * |u'| ≤ 2 * q := by
  intro q u'
  have hstep := srem_step_div3_of_not_dvd hbad hM4 hndvd3
  have hM_eq : L - 2 * r = (L - 2 * (r + 1)) + 2 := by omega
  have hu_le : 5 * |srem (L - 2 * r) (gridResidue L k r a)| ≤ q := by
    have hb := hbad.2
    have h2pow : (2 : ℤ) ^ (L - 2 * r) = 4 * q := by
      dsimp [q]; rw [hM_eq, pow_add]; ring
    linarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let u : ℤ := srem (L - 2 * r) (gridResidue L k r a)
  change 3 * u' = u + q ∨ 3 * u' = u - q at hstep
  have h3u' : |3 * u'| = 3 * |u'| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
  have hlo : 4 * q ≤ 5 * (3 * |u'|) := by
    rcases hstep with hadd | hsub
    · have htri : q ≤ |u + q| + |u| := by
        have : q = (u + q) - u := by ring
        calc q ≤ |q| := le_abs_self q
          _ = |(u + q) - u| := by rw [← this]
          _ ≤ |u + q| + |u| := abs_sub (u + q) u
      rw [← hadd, h3u'] at htri
      linarith
    · have htri : q ≤ |u - q| + |u| := by
        have : q = u - (u - q) := by ring
        calc q ≤ |q| := le_abs_self q
          _ = |u - (u - q)| := by rw [← this]
          _ ≤ |u| + |u - q| := abs_sub u (u - q)
          _ = |u - q| + |u| := add_comm _ _
      rw [← hsub, h3u'] at htri
      linarith
  have hhi : 5 * (3 * |u'|) ≤ 6 * q := by
    rcases hstep with hadd | hsub
    · have htri : |u + q| ≤ |u| + q := by
        calc |u + q| ≤ |u| + |q| := abs_add_le u q
          _ = |u| + q := by rw [abs_of_pos hq_pos]
      rw [← hadd, h3u'] at htri
      linarith
    · have htri : |u - q| ≤ |u| + q := by
        calc |u - q| ≤ |u| + |q| := abs_sub u q
          _ = |u| + q := by rw [abs_of_pos hq_pos]
      rw [← hsub, h3u'] at htri
      linarith
  exact ⟨by linarith, by linarith⟩

theorem abs_cos_exit_jump_le {L k r a : ℕ}
    (hbad : IsBadGridPoint L k r a) (hM4 : 4 ≤ L - 2 * r)
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 2 * r) (gridResidue L k r a))) :
    let M' := L - 2 * (r + 1)
    let u' : ℤ := srem M' (gridResidue L k (r + 1) (a + 1))
    |Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ))| ≤ Real.cos (4 * Real.pi / 15) ∧
      |Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ))| ≤ (68 : ℝ) / 100 := by
  intro M' u'
  obtain ⟨hlo, hhi⟩ := abs_srem_exit_jump_bounds hbad hM4 hndvd3
  have hq_pos : (0 : ℝ) < (2 ^ M' : ℝ) := by positivity
  have hloR : 4 * (2 ^ M' : ℝ) ≤ 15 * |(u' : ℝ)| := by exact_mod_cast hlo
  have hhiR : 5 * |(u' : ℝ)| ≤ 2 * (2 ^ M' : ℝ) := by exact_mod_cast hhi
  let θ : ℝ := Real.pi * |(u' : ℝ)| / (2 ^ M' : ℝ)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_lo : 4 * Real.pi / 15 ≤ θ := by
    dsimp [θ]
    rw [div_le_div_iff₀ (by norm_num) hq_pos]
    have hm := mul_le_mul_of_nonneg_left hloR hpi_pos.le
    linarith
  have hθ_hi : θ ≤ 2 * Real.pi / 5 := by
    dsimp [θ]
    rw [div_le_div_iff₀ hq_pos (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hhiR hpi_pos.le
    linarith
  have hcos_abs_eq : |Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ))| = Real.cos θ := by
    have habs : Real.cos (Real.pi * (u' : ℝ) / (2 ^ M' : ℝ)) = Real.cos θ := by
      rcases abs_choice (u' : ℝ) with hpos | hneg
      · dsimp [θ]; rw [hpos]
      · dsimp [θ]; rw [hneg, mul_neg, neg_div, Real.cos_neg]
    rw [habs, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hle_cos : Real.cos θ ≤ Real.cos (4 * Real.pi / 15) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hθ_lo
  have hcos_num : Real.cos (4 * Real.pi / 15) ≤ (68 : ℝ) / 100 := by
    let α : ℝ := 4 * Real.pi / 15
    have hα_pos : 0 ≤ α := by dsimp [α]; positivity
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hα_le1 : |α| ≤ 1 := by
      rw [abs_of_nonneg hα_pos]
      dsimp [α]; linarith
    have hcb := Real.cos_bound (x := α) hα_le1
    have hcos_taylor : Real.cos α ≤ 1 - α ^ 2 / 2 + α ^ 4 * (5 / 96) := by
      rw [abs_of_nonneg hα_pos] at hcb
      linarith [(abs_sub_le_iff.mp hcb).1]
    have hα_lo : (4 * 3.1415 / 15 : ℝ) ≤ α := by dsimp [α]; linarith
    have hα_hi : α ≤ (4 * 3.1416 / 15 : ℝ) := by dsimp [α]; linarith
    have hsq_lo : (4 * 3.1415 / 15 : ℝ) ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hα_lo 2
    have hfour_hi : α ^ 4 ≤ (4 * 3.1416 / 15 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hα_pos hα_hi 4
    linarith
  rw [hcos_abs_eq]
  exact ⟨hle_cos, hle_cos.trans hcos_num⟩

/-! ## 2. Bulk `2`-Adic Lifting-the-Exponent (`m_C ≥ 2` for `k = 1`) -/

private lemma three_pow_two_mul_mod_eight (k : ℕ) : 3 ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    norm_num

lemma three_pow_add_one_mod_eight_ne_zero (v : ℕ) : (3 ^ v + 1) % 8 ≠ 0 := by
  rcases Nat.even_or_odd v with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h : v = 2 * k := by omega
    rw [h, Nat.add_mod, three_pow_two_mul_mod_eight k]
    norm_num
  · have h : v = 2 * k + 1 := by omega
    rw [h, pow_succ, Nat.add_mod, Nat.mul_mod, three_pow_two_mul_mod_eight k]
    norm_num

lemma not_eight_dvd_three_pow_add_one (v : ℕ) : ¬ (8 ∣ 3 ^ v + 1) := by
  intro hdvd
  exact three_pow_add_one_mod_eight_ne_zero v (Nat.mod_eq_zero_of_dvd hdvd)

private lemma four_dvd_three_pow_sub_one_iff_even (w : ℕ) :
    (4 ∣ 3 ^ w - 1) ↔ Even w := by
  rcases Nat.even_or_odd w with ⟨k, hk⟩ | ⟨k, hk⟩
  · constructor
    · intro _; exact ⟨k, hk⟩
    · intro _
      have hw : w = 2 * k := by omega
      have hmod8 := three_pow_two_mul_mod_eight k
      have hge : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ 3 (by decide)
      rw [hw]
      omega
  · constructor
    · intro hdvd
      have hw : w = 2 * k + 1 := by omega
      have hmod8 := three_pow_two_mul_mod_eight k
      have hdiv := Nat.div_add_mod (3 ^ (2 * k)) 8
      rw [hmod8] at hdiv
      have h3w : 3 ^ w = 3 * (8 * (3 ^ (2 * k) / 8) + 1) := by
        rw [hw, pow_succ, mul_comm, hdiv]
      rcases hdvd with ⟨q, hq⟩
      omega
    · intro hev
      exfalso
      rcases hev with ⟨m, hm⟩
      omega

private lemma dvd_left_of_two_pow_dvd_mul {M A B : ℕ}
    (hdvd : 2 ^ M ∣ A * B) (hnot8 : ¬ (8 ∣ B)) :
    2 ^ (M - 2) ∣ A := by
  by_cases hM2 : M ≤ 2
  · have hsub : M - 2 = 0 := by omega
    rw [hsub, pow_zero]
    exact one_dvd A
  · have hMgt : 2 < M := Nat.lt_of_not_ge hM2
    by_cases h2B : 2 ∣ B
    · rcases h2B with ⟨C, rfl⟩
      have hdvd1 : 2 ^ (M - 1) ∣ A * C := by
        have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, show A * (2 * C) = 2 * (A * C) by ring] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      by_cases h2C : 2 ∣ C
      · rcases h2C with ⟨D, rfl⟩
        have hD_odd : D % 2 = 1 := by
          by_contra h0
          have h2D : 2 ∣ D := by omega
          rcases h2D with ⟨E, rfl⟩
          exact hnot8 ⟨E, by ring⟩
        have hdvd2 : 2 ^ (M - 2) ∣ A * D := by
          have hpow : 2 ^ (M - 1) = 2 * 2 ^ (M - 2) := by
            conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ, mul_comm]
          rw [hpow, show A * (2 * D) = 2 * (A * D) by ring] at hdvd1
          exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd1
        have hcop : Nat.Coprime (2 ^ (M - 2)) D :=
          Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hD_odd)
        exact hcop.dvd_of_dvd_mul_right hdvd2
      · have hC_odd : C % 2 = 1 := by omega
        have hcop : Nat.Coprime (2 ^ (M - 1)) C :=
          Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hC_odd)
        have hdvd1A := hcop.dvd_of_dvd_mul_right hdvd1
        exact dvd_trans (pow_dvd_pow 2 (by omega : M - 2 ≤ M - 1)) hdvd1A
    · have hB_odd : B % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ M) B :=
        Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hB_odd)
      have hdvdA := hcop.dvd_of_dvd_mul_right hdvd
      exact dvd_trans (pow_dvd_pow 2 (by omega : M - 2 ≤ M)) hdvdA

private lemma dvd_left_of_two_pow_dvd_mul_not4 {M A B : ℕ}
    (hdvd : 2 ^ M ∣ A * B) (hnot4 : ¬ (4 ∣ B)) :
    2 ^ (M - 1) ∣ A := by
  by_cases hM1 : M ≤ 1
  · have hsub : M - 1 = 0 := by omega
    rw [hsub, pow_zero]; exact one_dvd A
  · have hMgt : 1 < M := Nat.lt_of_not_ge hM1
    by_cases h2B : 2 ∣ B
    · rcases h2B with ⟨C, rfl⟩
      have hC_odd : C % 2 = 1 := by
        by_contra h0
        have h2C : 2 ∣ C := by omega
        rcases h2C with ⟨D, rfl⟩
        exact hnot4 ⟨D, by ring⟩
      have hdvd1 : 2 ^ (M - 1) ∣ A * C := by
        have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, show A * (2 * C) = 2 * (A * C) by ring] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      have hcop : Nat.Coprime (2 ^ (M - 1)) C :=
        Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hC_odd)
      exact hcop.dvd_of_dvd_mul_right hdvd1
    · have hB_odd : B % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ M) B :=
        Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hB_odd)
      exact dvd_trans (pow_dvd_pow 2 (by omega : M - 1 ≤ M)) (hcop.dvd_of_dvd_mul_right hdvd)

theorem two_pow_dvd_three_pow_sub_one_bound :
    ∀ v M : ℕ, 1 ≤ v → 2 ^ M ∣ 3 ^ v - 1 → 2 ^ M ≤ 4 * v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro M hv1 hdvd
    rcases Nat.even_or_odd v with ⟨w, hw⟩ | ⟨k, hk⟩
    · have hv_eq : v = 2 * w := by omega
      have hw1 : 1 ≤ w := by omega
      have hwl : w < v := by omega
      have hfact : 3 ^ v - 1 = (3 ^ w - 1) * (3 ^ w + 1) := by
        rw [hv_eq, two_mul, pow_add]
        have hge : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
        zify [hge, show 1 ≤ 3 ^ w * 3 ^ w by nlinarith]
        ring
      rw [hfact] at hdvd
      rcases Nat.even_or_odd w with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hnot4 : ¬ (4 ∣ 3 ^ w + 1) := by
          have hw2 : w = 2 * u := by omega
          rw [hw2]
          have hmod8 := three_pow_two_mul_mod_eight u
          omega
        have hdvd_w := dvd_left_of_two_pow_dvd_mul_not4 hdvd hnot4
        have hih := ih w hwl (M - 1) hw1 hdvd_w
        have hpow_le : 2 ^ M ≤ 2 * 2 ^ (M - 1) := by
          cases M with
          | zero => decide
          | succ m => rw [pow_succ, mul_comm]; exact le_refl _
        omega
      · have hnot4_sub : ¬ (4 ∣ 3 ^ w - 1) := by
          intro h4
          have hev := (four_dvd_three_pow_sub_one_iff_even w).mp h4
          rcases hev with ⟨m, hm⟩
          omega
        have hnot8_add : ¬ (8 ∣ 3 ^ w + 1) := not_eight_dvd_three_pow_add_one w
        have hdvd_sub := dvd_left_of_two_pow_dvd_mul hdvd hnot8_add
        have hM_le3 : M ≤ 3 := by
          by_contra hgt
          have hge4 : 2 ≤ M - 2 := by omega
          have h4_dvd : 4 ∣ 3 ^ w - 1 :=
            dvd_trans (pow_dvd_pow 2 hge4) hdvd_sub
          exact hnot4_sub h4_dvd
        have h2M_le8 : 2 ^ M ≤ 8 :=
          le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) hM_le3) (by decide)
        omega
    · have hnot4 : ¬ (4 ∣ 3 ^ v - 1) := by
        intro h4
        have hev := (four_dvd_three_pow_sub_one_iff_even v).mp h4
        rcases hev with ⟨m, hm⟩
        omega
      have hM_le1 : M ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ M := by omega
        exact hnot4 (dvd_trans (pow_dvd_pow 2 hge2) hdvd)
      have h2M_le2 : 2 ^ M ≤ 2 :=
        le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) hM_le1) (by decide)
      omega

theorem bulk_interior_k1_mC_ge_two {L r a : ℕ}
    (hbad : IsBadGridPoint L 1 r a) (ha : a ≤ 2 * r)
    (hne : zGrid L 1 r a ≠ -1) (hbulk : 4 * L < 2 ^ (L - 2 * r)) :
    ∀ v : ℕ, |zGrid L 1 r a| ≠ (3 : ℤ) ^ v := by
  intro v habs
  let M := L - 2 * r
  let Z := zGrid L 1 r a
  change 4 * L < 2 ^ M at hbulk
  change |Z| = (3 : ℤ) ^ v at habs
  have hv_lt : v < L := by
    by_contra hv_ge
    have h2r_le_L : 2 * r < L := hbad.1
    have hZ_bnd := isBadGridPoint_abs_zGrid_le hbad
    have hpow3 : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) ha
    have hpow2 : (2 : ℤ) ^ M ≤ (3 : ℤ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
    have hprod : (3 : ℤ) ^ a * (2 : ℤ) ^ M ≤ (3 : ℤ) ^ L := by
      calc (3 : ℤ) ^ a * (2 : ℤ) ^ M
          ≤ (3 : ℤ) ^ (2 * r) * (3 : ℤ) ^ M := mul_le_mul hpow3 hpow2 (by positivity) (by positivity)
        _ = (3 : ℤ) ^ (2 * r + M) := (pow_add 3 (2 * r) M).symm
        _ = (3 : ℤ) ^ L := by congr 1; dsimp [M]; omega
    have hpow3L : (3 : ℤ) ^ L ≤ (3 : ℤ) ^ v := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt hv_ge)
    have h3L_pos : (0 : ℤ) < (3 : ℤ) ^ L := by positivity
    linarith
  have hdvd_Z : (2 : ℤ) ^ M ∣ Z + 1 := by
    simpa using zGrid_add_k_dvd_two_pow L 1 r a
  rcases le_or_gt 0 Z with hZ_nn | hZ_neg
  · rw [abs_of_nonneg hZ_nn] at habs
    rw [habs] at hdvd_Z
    have hdvdN : 2 ^ M ∣ 3 ^ v + 1 := by exact_mod_cast hdvd_Z
    have hM_ge3 : 3 ≤ M := by
      by_contra hlt
      have h2M_le4 : 2 ^ M ≤ 4 := le_trans (pow_le_pow_right₀ (by decide) (by omega : M ≤ 2)) (by decide)
      have hL1 : 1 ≤ L := by dsimp [M] at *; omega
      omega
    exact not_eight_dvd_three_pow_add_one v (dvd_trans (pow_dvd_pow 2 hM_ge3) hdvdN)
  · rw [abs_of_neg hZ_neg] at habs
    have hZ_eq : Z = -((3 : ℤ) ^ v) := by linarith
    have hv1 : 1 ≤ v := by
      by_contra hv0
      have hv_eq0 : v = 0 := by omega
      rw [hv_eq0, pow_zero] at hZ_eq
      exact hne hZ_eq
    have hdvd_neg : (2 : ℤ) ^ M ∣ (3 : ℤ) ^ v - 1 := by
      have heq : (3 : ℤ) ^ v - 1 = -(Z + 1) := by linarith [hZ_eq]
      rw [heq]; exact hdvd_Z.neg_right
    have hdvdN : 2 ^ M ∣ 3 ^ v - 1 := by
      have hge1 : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by decide)
      exact_mod_cast hdvd_neg
    have h2M_le : 2 ^ M ≤ 4 * v := two_pow_dvd_three_pow_sub_one_bound v M hv1 hdvdN
    omega

end CollatzAnalytic.SwapGridExitJumpAndBulkLTECore

-- APAF Bioinformatics | SwapGridExitJumpAndBulkLTECore.lean | Approved | 2026-12-10
