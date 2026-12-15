/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7Proposition117Main
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.Section6ParsevalSplit
import CollatzAnalytic.Section6StepOscillation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# `CollatzAnalytic.Section6FineScaleDecay`
-/

namespace CollatzAnalytic

noncomputable section

private theorem sum_projMod3Pow_eq_mul_sum {k₁ k₀ : ℕ} (hk : k₀ ≤ k₁) (g : ZMod (3 ^ k₀) → ℝ) :
    have := neZero_three_pow k₁
    have := neZero_three_pow k₀
    ∑ w : ZMod (3 ^ k₁), g (projMod3Pow k₁ k₀ hk w) =
      ((3 ^ (k₁ - k₀) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ k₀), g u := by
  have := neZero_three_pow k₁
  have := neZero_three_pow k₀
  have hfw := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ZMod (3 ^ k₁))))
    (t := (Finset.univ : Finset (ZMod (3 ^ k₀))))
    (f := fun w => g (projMod3Pow k₁ k₀ hk w)) (g := projMod3Pow k₁ k₀ hk)
    (fun _ _ => Finset.mem_univ _)
  have hfib : ∀ u : ZMod (3 ^ k₀),
      (∑ w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u),
        g (projMod3Pow k₁ k₀ hk w)) = ((3 ^ (k₁ - k₀) : ℕ) : ℝ) * g u := by
    intro u
    have hconst :
        (∑ w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u),
          g (projMod3Pow k₁ k₀ hk w)) =
        ∑ _w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u), g u := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.mp hw).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hset :
        (Finset.univ.filter fun w : ZMod (3 ^ k₁) => projMod3Pow k₁ k₀ hk w = u) =
        (Finset.range (3 ^ (k₁ - k₀))).image
          (fun r => (u.val : ZMod (3 ^ k₁)) + ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁))) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hw
        let w₀ : ZMod (3 ^ k₁) := (u.val : ZMod (3 ^ k₁))
        have hpw0 : projMod3Pow k₁ k₀ hk w₀ = u := by
          dsimp [w₀]
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) u.val
          change projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u
          rw [hm, ZMod.natCast_zmod_val]
        have hdiff : projMod3Pow k₁ k₀ hk (w - w₀) = 0 := by rw [map_sub, hw, hpw0, sub_self]
        have hdvd : ((3 ^ k₀ : ℕ) : ℤ) ∣ ((w - w₀).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 := map_natCast (projMod3Pow k₁ k₀ hk) (w - w₀).val
          rw [ZMod.natCast_zmod_val] at h1
          simpa using h1.symm.trans hdiff
        obtain ⟨r, hr_eq⟩ := Int.ofNat_dvd.mp hdvd
        have hr_lt : r < 3 ^ (k₁ - k₀) := by
          have hlt : 3 ^ k₀ * r < 3 ^ k₁ := by rw [← hr_eq]; exact ZMod.val_lt _
          have hk1 : 3 ^ k₁ = 3 ^ k₀ * 3 ^ (k₁ - k₀) := by
            rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [hk1] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨r, hr_lt, ?_⟩
        have hcast : ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = w - w₀ := by
          rw [← hr_eq, ZMod.natCast_zmod_val]
        dsimp [w₀] at hcast ⊢
        rw [hcast]; ring
      · rintro ⟨r, _, rfl⟩
        rw [map_add]
        have h1 : projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u := by
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) u.val
          change projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u
          rw [hm, ZMod.natCast_zmod_val]
        have h2 : projMod3Pow k₁ k₀ hk ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = 0 := by
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) (3 ^ k₀ * r)
          change projMod3Pow k₁ k₀ hk ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = 0
          rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [h1, h2, add_zero]
    have hinj : Set.InjOn (fun r => (u.val : ZMod (3 ^ k₁)) + ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)))
        (Finset.range (3 ^ (k₁ - k₀))) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hlt1 := Finset.mem_range.mp hr₁
      have hlt2 := Finset.mem_range.mp hr₂
      have hsub := add_left_cancel heq
      have hval := congrArg ZMod.val hsub
      have hk1 : 3 ^ k₁ = 3 ^ k₀ * 3 ^ (k₁ - k₀) := by rw [← pow_add, Nat.add_sub_cancel' hk]
      have hm1 : 3 ^ k₀ * r₁ < 3 ^ k₁ := by
        rw [hk1]; exact Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos (by decide) k₀)
      have hm2 : 3 ^ k₀ * r₂ < 3 ^ k₁ := by
        rw [hk1]; exact Nat.mul_lt_mul_of_pos_left hlt2 (pow_pos (by decide) k₀)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
      exact Nat.mul_left_cancel (pow_pos (by decide) k₀) hval
    rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine hfw.symm.trans ?_
  simp_rw [hfib, ← Finset.mul_sum]

/-- **Milestone M3 Main Theorem (`syracIterDist_fine_scale_osc_decay`):**
    Fine-scale `3`-adic pushforward distributions `syracIterDist m k₁` decouple at rate
    `O_A(k₀ ^ (-A))` across all scales `1 ≤ k₀ ≤ k₁ ≤ m` in total variation (`ℓ¹`). -/
theorem syracIterDist_fine_scale_osc_decay :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
      have := neZero_three_pow k₁
      have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ k₁),
        |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
        C * (k₀ : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C_dec, hC_pos, hdec⟩ := tao_proposition_1_17 (40 * A + 200)
  have hdec' : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) := by
    intro N m hN hm ξ hndvd
    exact hdec N m hN hm ξ hndvd
  obtain ⟨C_step, hC_step_pos, hstep⟩ :=
    geomRealTupleExpect_triangle_split_step A hC_pos hdec'
  have hIco_sum : ∀ k₀ k₁ : ℕ, 60 ≤ k₀ → k₀ ≤ k₁ →
      ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤
        ((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
    intro k₀ k₁ hk60 hk01
    have hsplit_pow : ∀ j ∈ Finset.Ico k₀ k₁,
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤
          (k₀ : ℝ) ^ (-(A : ℝ)) * (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 := by
      intro j hj
      have hj_lo : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_ge1 : 1 ≤ j := by omega
      have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hpowA : ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) =
          ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj1_pos.le, Real.rpow_natCast,
          Real.rpow_natCast, pow_add, mul_inv]
      have hleA : ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hk0_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hk0_pos _)
          (pow_le_pow_left₀ hk0_pos.le (by exact_mod_cast (by omega : k₀ ≤ j + 1)) _)
      have hj2_le : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 := by
        have hsub : ((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹ = ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
          rw [inv_sub_inv hj_pos.ne' hj1_pos.ne', mul_comm ((j : ℝ)) _]
          push_cast; field_simp [hj_pos.ne', hj1_pos.ne']; ring
        have hj_le_succ : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        have hmul_le : (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hj_le_succ hj1_pos.le
        have h1 : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos hj_pos hj1_pos) hmul_le
        rw [hsub]
        exact le_trans h1 (le_mul_of_one_le_right (by positivity) (by norm_num))
      rw [hpowA]
      exact le_trans (mul_le_mul_of_nonneg_right hleA (by positivity))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj2_le (by positivity))
    calc ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.Ico k₀ k₁,
            (k₀ : ℝ) ^ (-(A : ℝ)) * (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 :=
          Finset.sum_le_sum hsplit_pow
      _ = 2 * (k₀ : ℝ) ^ (-(A : ℝ)) *
            ∑ j ∈ Finset.Ico k₀ k₁, (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * (k₀ : ℝ) ^ (-(A : ℝ)) * (((k₀ : ℝ)⁻¹) - ((k₁ : ℝ)⁻¹)) := by
          congr 1
          have hneg :
              ∑ j ∈ Finset.Ico k₀ k₁, (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) =
                - ∑ j ∈ Finset.Ico k₀ k₁, (((j + 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hneg, sum_Ico_telescope (fun j : ℕ => ((j : ℝ)⁻¹)) hk01]
          ring
      _ ≤ 2 * (k₀ : ℝ) ^ (-(A : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hk0_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
          have hk0_inv : ((k₀ : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hk0_ge1
          have hk1_inv : 0 ≤ ((k₁ : ℝ)⁻¹) := by positivity
          linarith
      _ ≤ ((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
          have h2ge1 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ k₀) (-(A : ℝ))]
  let C : ℝ := max (C_step * (2 * 2 ^ A)) (2 * (60 : ℝ) ^ A)
  refine ⟨C, by positivity, fun k₀ k₁ m hk0 hk01 hk1m => ?_⟩
  have := neZero_three_pow k₁
  have := neZero_three_pow k₀
  by_cases hk60 : 60 ≤ k₀
  · have htelescope : ∀ w : ZMod (3 ^ k₁),
        syracIterDist m k₁ w -
          (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) =
        ∑ j ∈ Finset.Ico k₀ k₁,
          if hj : j + 1 ≤ k₁ then
            (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
              liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)
          else 0 := by
      intro w
      let g : ℕ → ℝ := fun j =>
        if hj : j ≤ k₁ then
          (1 / (3 : ℝ) ^ (k₁ - j)) * syracIterDist m j (projMod3Pow k₁ j hj w)
        else 0
      have hterm : ∀ j ∈ Finset.Ico k₀ k₁,
          (if hj : j + 1 ≤ k₁ then
            (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
              liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)
          else 0) = g (j + 1) - g j := by
        intro j hj
        have hj_mem := Finset.mem_Ico.mp hj
        have hj_lt : j < k₁ := hj_mem.2
        have hj_le : j ≤ k₁ := by omega
        have hj1_le : j + 1 ≤ k₁ := hj_lt
        have hproj :
            projMod3Pow (j + 1) j (Nat.le_succ j) (projMod3Pow k₁ (j + 1) hj1_le w) =
              projMod3Pow k₁ j hj_le w := by
          rw [← ZMod.natCast_zmod_val w]
          simp only [projMod3Pow, map_natCast]
        dsimp [g]
        simp only [hj_le, hj1_le, ↓reduceDIte]
        have hpow_sub : (1 / (3 : ℝ) ^ (k₁ - (j + 1))) * (1 / 3 : ℝ) = 1 / (3 : ℝ) ^ (k₁ - j) := by
          have hex : k₁ - j = k₁ - (j + 1) + 1 := by omega
          rw [hex, pow_succ]; ring
        have hlift_eq :
            liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj1_le w) =
              syracIterDist m (j + 1) (projMod3Pow k₁ (j + 1) hj1_le w) -
                (1 / 3 : ℝ) * syracIterDist m j (projMod3Pow k₁ j hj_le w) := by
          dsimp only [liftDiff]
          rw [marginal3_syracIterDist (Nat.le_succ j), hproj,
            ← syracIterDist_eq_of_le (m := m) (k := j + 1) (by omega) _,
            syracIterDist_eq_of_le (m := j + 1) (k := j) (by omega) _,
            ← syracIterDist_eq_of_le (m := m) (k := j) (by omega) _]
        rw [hlift_eq, mul_sub, ← mul_assoc, hpow_sub]
      rw [Finset.sum_congr rfl hterm, sum_Ico_telescope g hk01]
      have hg0 : g k₀ = (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
        dsimp [g]; simp [hk01]
      have hg1 : g k₁ = syracIterDist m k₁ w := by
        dsimp [g]; simp [projMod3Pow]
      rw [hg0, hg1]
    have hsum_bd :
        ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          ∑ j ∈ Finset.Ico k₀ k₁,
            ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := by
      have hpt : ∀ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          ∑ j ∈ Finset.Ico k₀ k₁,
            if hj : j + 1 ≤ k₁ then
              (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
            else 0 := by
        intro w
        rw [htelescope w]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        split_ifs with hj
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · simp
      calc ∑ w : ZMod (3 ^ k₁),
            |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
              syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
          ≤ ∑ w : ZMod (3 ^ k₁), ∑ j ∈ Finset.Ico k₀ k₁,
              if hj : j + 1 ≤ k₁ then
                (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                  |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
              else 0 :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = ∑ j ∈ Finset.Ico k₀ k₁, ∑ w : ZMod (3 ^ k₁),
              if hj : j + 1 ≤ k₁ then
                (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                  |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
              else 0 :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.Ico k₀ k₁,
              ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : j + 1 ≤ k₁ := (Finset.mem_Ico.mp hj).2
            simp only [hj1, ↓reduceDIte]
            rw [← Finset.mul_sum, sum_projMod3Pow_eq_mul_sum hj1
              (fun u => |liftDiff j (syracIterDist (j + 1) (j + 1)) u|)]
            have h3pos : (3 : ℝ) ^ (k₁ - (j + 1)) ≠ 0 := by positivity
            push_cast
            field_simp [h3pos]
    calc ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
        ≤ ∑ j ∈ Finset.Ico k₀ k₁,
            ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := hsum_bd
      _ ≤ ∑ j ∈ Finset.Ico k₀ k₁, C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj => hstep j (by have := (Finset.mem_Ico.mp hj).1; omega)
      _ = C_step * ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_step * (((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left (hIco_sum k₀ k₁ hk60 hk01) hC_step_pos.le
      _ ≤ C * (k₀ : ℝ) ^ (-(A : ℝ)) := by
          have hC : C_step * (2 * 2 ^ A) ≤ C := le_max_left _ _
          have hr : 0 ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hC hr]
  · have htri :
        ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤ 2 := by
      have hpt : ∀ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          syracIterDist m k₁ w +
            (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
        intro w
        have h1 := abs_sub (syracIterDist m k₁ w)
          ((1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w))
        rw [abs_of_nonneg (syracIterDist_nonneg m k₁ w),
          abs_of_nonneg (mul_nonneg (by positivity) (syracIterDist_nonneg m k₀ _))] at h1
        exact h1
      have hm_sum : (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          ∑ w : ZMod (3 ^ k₁), syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) = 1 := by
        rw [sum_projMod3Pow_eq_mul_sum hk01 (syracIterDist m k₀), syracIterDist_sum_eq_one m k₀, mul_one]
        have h3ne : (3 : ℝ) ^ (k₁ - k₀) ≠ 0 := by positivity
        push_cast; field_simp [h3ne]
      calc ∑ w : ZMod (3 ^ k₁),
            |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
              syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
          ≤ ∑ w : ZMod (3 ^ k₁),
              (syracIterDist m k₁ w +
                (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = (∑ w : ZMod (3 ^ k₁), syracIterDist m k₁ w) +
              (1 / (3 : ℝ) ^ (k₁ - k₀)) *
                ∑ w : ZMod (3 ^ k₁), syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 1 + 1 := by rw [syracIterDist_sum_eq_one, hm_sum]
        _ = 2 := by norm_num
    have hk0_60 : (k₀ : ℝ) ^ A ≤ (60 : ℝ) ^ A :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k₀ ≤ 60)) A
    have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
    have h2_le : (2 : ℝ) ≤ (2 * (60 : ℝ) ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hk0_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hk0_pos A)]
      nlinarith
    have hC : 2 * (60 : ℝ) ^ A ≤ C := le_max_right _ _
    have hr : 0 ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by positivity
    calc ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
        ≤ 2 := htri
      _ ≤ (2 * (60 : ℝ) ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := h2_le
      _ ≤ C * (k₀ : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right hC hr

/-- **Tao (2022), Proposition 1.14 (`tv-bound` - Fine-scale mixing of `n`-Syracuse offsets):**
    Superpolynomial `ℓ¹` total-variation decay `O_A(k₀ ^ (-A))` across all scales `1 ≤ k₀ ≤ k₁ ≤ m`. -/
theorem tao_proposition_1_14 :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
      have := neZero_three_pow k₁
      have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ k₁),
        |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
        C * (k₀ : ℝ) ^ (-(A : ℝ)) :=
  syracIterDist_fine_scale_osc_decay

end
end CollatzAnalytic

/- APAF Bioinformatics | Section6FineScaleDecay.lean | Approved | 2026-12-07 -/
