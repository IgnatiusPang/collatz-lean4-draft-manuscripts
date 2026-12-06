/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TandemRunWitnessCert

namespace CollatzAnalytic.MultiBlockTandemRunFiniteness

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.RenormalizedBroxCascade
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

/-! ## 4. Route-3 Solenoidal `ℤ₂ × ℤ₃` Weak-* Horseshoe Barrier & Four-Term Synthesis -/

private lemma two_pow_sub_three_pow_int_coprime_two {S m : ℕ} (hS : 1 ≤ S) :
    IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ m) 2 := by
  obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le' hS
  have h2 : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by rw [pow_succ']; omega
  have h3 : ((3 : ℤ) ^ m) % 2 = 1 := by
    induction m with
    | zero => norm_num
    | succ a ih => rw [pow_succ']; omega
  set D : ℤ := (2 : ℤ) ^ (S' + 1) - (3 : ℤ) ^ m
  have hmod : D % 2 ≠ 0 := by omega
  exact ⟨1, -(D / 2), by omega⟩

private lemma two_pow_sub_three_pow_int_coprime_three {S m : ℕ} (hm : 1 ≤ m) :
    IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ m) 3 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h3 : ((3 : ℤ) ^ (m' + 1)) % 3 = 0 := by rw [pow_succ']; omega
  have h2 : ((2 : ℤ) ^ S) % 3 = 1 ∨ ((2 : ℤ) ^ S) % 3 = 2 := by
    induction S with
    | zero => norm_num
    | succ s ih => rw [pow_succ']; rcases ih with h | h <;> omega
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (m' + 1)
  have hmod : D % 3 ≠ 0 := by omega
  rcases show D % 3 = 1 ∨ D % 3 = 2 by omega with h1 | h2
  · exact ⟨1, -(D / 3), by omega⟩
  · exact ⟨2, -(2 * (D / 3) + 1), by omega⟩

private lemma isUnit_int_zmod_of_coprime {D : ℤ} {M : ℕ} (hcop : Nat.Coprime D.natAbs M) :
    IsUnit (D : ZMod M) := by
  have hu : IsUnit ((D.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq D with hpos | hneg
  · have hc : (D : ZMod M) = ((D.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hpos]
      simp
    rwa [hc]
  · have hc : (D : ZMod M) = -((D.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hneg]
      simp
    rw [hc]
    exact hu.neg

private lemma rational_point_zmod_two_pow_inj (S : ℕ) :
    ∀ u v : List Bool, u.length = S → v.length = S →
      (shortcutWordDrift u : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes u : ℤ) : ZMod (2 ^ S))⁻¹ =
        (shortcutWordDrift v : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes v : ℤ) : ZMod (2 ^ S))⁻¹ →
      u = v := by
  induction S with
  | zero =>
    intro u v hu hv _
    rw [List.length_eq_zero_iff] at hu hv
    rw [hu, hv]
  | succ S ih =>
    intro u v hu hv heq
    cases u with
    | nil => simp at hu
    | cons bu us =>
      cases v with
      | nil => simp at hv
      | cons bv vs =>
        have hus : us.length = S := by simpa using hu
        have hvs : vs.length = S := by simpa using hv
        have hunit : ∀ w : List Bool,
            IsUnit ((((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ (S + 1)))) := by
          intro w
          have hcop2 : Nat.Coprime (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes w).natAbs) 2 := by
            have hc := Int.isCoprime_iff_nat_coprime.mp
              (two_pow_sub_three_pow_int_coprime_two (S := S + 1) (m := shortcutOnes w) (Nat.succ_pos S))
            simpa using hc
          exact isUnit_int_zmod_of_coprime (hcop2.pow_right (S + 1))
        set z : ZMod (2 ^ (S + 1)) :=
          (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) *
            (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1)))⁻¹
        have hzu : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1))) * z =
            (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) := by
          dsimp only [z]
          rw [mul_left_comm, ZMod.mul_inv_of_unit _ (hunit _), mul_one]
        have hzv : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bv :: vs) : ℤ) : ZMod (2 ^ (S + 1))) * z =
            (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) := by
          rw [heq]
          rw [mul_left_comm, ZMod.mul_inv_of_unit _ (hunit _), mul_one]
        have h2pow_zero : ((2 : ZMod (2 ^ (S + 1))) ^ (S + 1)) = 0 := by
          norm_cast
          exact ZMod.natCast_self _
        have heq_u : ((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) * z +
            (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) = 0 := by
          have hsub : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1))) =
              -((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [h2pow_zero, zero_sub]
          rw [hsub, neg_mul] at hzu
          linear_combination -hzu
        have heq_v : ((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) * z +
            (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) = 0 := by
          have hsub : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bv :: vs) : ℤ) : ZMod (2 ^ (S + 1))) =
              -((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [h2pow_zero, zero_sub]
          rw [hsub, neg_mul] at hzv
          linear_combination -hzv
        set n := z.val
        have hn_cast : (n : ZMod (2 ^ (S + 1))) = z := ZMod.natCast_zmod_val z
        have hdvd_u : (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us)) := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hc : ((3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us) : ℕ) : ZMod (2 ^ (S + 1))) =
              ((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) * z +
                (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [hn_cast]
          rw [hc, heq_u]
        have hdvd_v : (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs)) := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hc : ((3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs) : ℕ) : ZMod (2 ^ (S + 1))) =
              ((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) * z +
                (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [hn_cast]
          rw [hc, heq_v]
        have h2_dvd_u : 2 ∣ (3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us)) :=
          dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hdvd_u
        have h2_dvd_v : 2 ∣ (3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs)) :=
          dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hdvd_v
        have h3_odd : ∀ m, 3 ^ m % 2 = 1 := fun m => by
          induction m with
          | zero => decide
          | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
        have hb_eq : bu = bv := by
          cases bu <;> cases bv <;>
            simp only [shortcutOnes, shortcutWordDrift, Bool.false_eq_true, ↓reduceIte, zero_add] at h2_dvd_u h2_dvd_v
          · rfl
          · exfalso
            have hu_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_u
            have hv_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_v
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes us), Nat.mul_mod] at hu_m
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes vs),
              Nat.add_mod (3 ^ shortcutOnes vs), h3_odd (shortcutOnes vs), Nat.mul_mod] at hv_m
            omega
          · exfalso
            have hu_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_u
            have hv_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_v
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes us),
              Nat.add_mod (3 ^ shortcutOnes us), h3_odd (shortcutOnes us), Nat.mul_mod] at hu_m
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes vs), Nat.mul_mod] at hv_m
            omega
          · rfl
        subst hb_eq
        congr 1
        have hstep_z : ∀ (w : List Bool),
            (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w)) →
            (2 : ℕ) ^ S ∣ (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w) := by
          intro w hd
          have h2_dvd : 2 ∣ (3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w)) :=
            dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hd
          have hmul2 : 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w) =
              3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w) := by
            cases bu
            · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add, shortcutWordDrift]
              have hn_even : n % 2 = 0 := by
                have hm := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
                simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add, shortcutWordDrift] at hm
                rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes w), Nat.mul_mod] at hm
                omega
              have hs_eq : 2 * shortcutStep n = n := by unfold shortcutStep; simp [hn_even]; omega
              calc 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w)
                  = 3 ^ shortcutOnes w * (2 * shortcutStep n) + 2 * shortcutWordDrift w := by ring
                _ = 3 ^ shortcutOnes w * n + 2 * shortcutWordDrift w := by rw [hs_eq]
            · simp only [shortcutOnes, ↓reduceIte, shortcutWordDrift]
              have hn_odd : n % 2 = 1 := by
                have hm := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
                simp only [shortcutOnes, ↓reduceIte, shortcutWordDrift] at hm
                rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes w),
                  Nat.add_mod (3 ^ shortcutOnes w), h3_odd (shortcutOnes w), Nat.mul_mod] at hm
                omega
              have hs_eq : 2 * shortcutStep n = 3 * n + 1 := by
                unfold shortcutStep; simp [hn_odd]; omega
              calc 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w)
                  = 3 ^ shortcutOnes w * (2 * shortcutStep n) + 2 * shortcutWordDrift w := by ring
                _ = 3 ^ shortcutOnes w * (3 * n + 1) + 2 * shortcutWordDrift w := by rw [hs_eq]
                _ = 3 ^ (1 + shortcutOnes w) * n + (3 ^ shortcutOnes w + 2 * shortcutWordDrift w) := by
                    rw [Nat.add_comm 1 (shortcutOnes w), pow_succ]; ring
          rw [← hmul2, pow_succ'] at hd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
        have hdu_S := hstep_z us hdvd_u
        have hdv_S := hstep_z vs hdvd_v
        set n' := shortcutStep n
        have hz_eq_inv : ∀ w : List Bool, w.length = S →
            (2 : ℕ) ^ S ∣ (3 ^ shortcutOnes w * n' + shortcutWordDrift w) →
            (shortcutWordDrift w : ZMod (2 ^ S)) *
                (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))⁻¹ =
              (n' : ZMod (2 ^ S)) := by
          intro w hw hdw
          have hunit_S : IsUnit ((((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))) := by
            rcases Nat.eq_zero_or_pos S with rfl | hS_pos
            · exact isUnit_int_zmod_of_coprime (by simp)
            · have hcop2 : Nat.Coprime (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w).natAbs) 2 := by
                have hc := Int.isCoprime_iff_nat_coprime.mp
                  (two_pow_sub_three_pow_int_coprime_two (S := S) (m := shortcutOnes w) hS_pos)
                simpa using hc
              exact isUnit_int_zmod_of_coprime (hcop2.pow_right S)
          have hmod0 : ((3 ^ shortcutOnes w * n' + shortcutWordDrift w : ℕ) : ZMod (2 ^ S)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdw
          have h2S_0 : (2 : ZMod (2 ^ S)) ^ S = 0 := by
            norm_cast
            exact ZMod.natCast_self _
          have hdw_eq : (shortcutWordDrift w : ZMod (2 ^ S)) =
              (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S)) * (n' : ZMod (2 ^ S)) := by
            push_cast at hmod0 ⊢
            rw [h2S_0, zero_sub, neg_mul]
            linear_combination hmod0
          rw [hdw_eq, mul_comm ((((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))),
            mul_assoc, ZMod.mul_inv_of_unit _ hunit_S, mul_one]
        apply ih us vs hus hvs
        rw [hz_eq_inv us hus hdu_S, hz_eq_inv vs hvs hdv_S]

/-- **Route-3 Solenoidal `ℤ₂ × ℤ₃` Weak-* Horseshoe Barrier:**
1. **(a) Solenoidal Dense Periodic Embedding:** For every word `w` (`1 ≤ w.length`, `1 ≤ shortcutOnes w`),
   `Nat.Coprime ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w).natAbs 6`, so the rational
   periodic point `x* = d_w / (2^S - 3^m)` embeds into `ZMod (2^K) × ZMod (3^K)` for every
   `K ≥ 1`, and for every `S : ℕ` the map `w ↦ x*(w) mod 2^S` is injective on all `2^S` words of
   length `S`.
2. **(b) Occupation Density Decay:** On any primitive `S`-cycle with `x₀ ≥ 1`, every height cut
   `H : ℕ` satisfies `((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H`,
   forcing occupation density `≤ H / S → 0` as `S → ∞`. -/
theorem solenoidal_z2_z3_weak_star_horseshoe_barrier :
    (∀ (w : List Bool), 1 ≤ w.length → 1 ≤ shortcutOnes w →
      Nat.Coprime ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w).natAbs 6 ∧
      ∀ K : ℕ, 1 ≤ K →
        ∃ (z₂ : ZMod (2 ^ K)) (z₃ : ZMod (3 ^ K)),
          (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ K)) * z₂ =
            (shortcutWordDrift w : ZMod (2 ^ K)) ∧
          (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (3 ^ K)) * z₃ =
            (shortcutWordDrift w : ZMod (3 ^ K))) ∧
    (∀ (S : ℕ) (u v : List Bool), u.length = S → v.length = S →
      (shortcutWordDrift u : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes u : ℤ) : ZMod (2 ^ S))⁻¹ =
        (shortcutWordDrift v : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes v : ℤ) : ZMod (2 ^ S))⁻¹ →
      u = v) ∧
    (∀ (S x₀ H : ℕ), 1 ≤ S → 1 ≤ x₀ →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      ((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H ∧
      (((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card : ℝ) / (S : ℝ) ≤
        (H : ℝ) / (S : ℝ)) ∧
    (∀ H : ℕ, Filter.Tendsto (fun S : ℕ => (H : ℝ) / (S : ℝ)) Filter.atTop (nhds 0)) := by
  refine ⟨?_, rational_point_zmod_two_pow_inj, ?_, ?_⟩
  · intro w hw hones
    set D : ℤ := (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w
    have hcop2 : Nat.Coprime D.natAbs 2 := by
      have hc := Int.isCoprime_iff_nat_coprime.mp
        (two_pow_sub_three_pow_int_coprime_two (S := w.length) (m := shortcutOnes w) hw)
      simpa using hc
    have hcop3 : Nat.Coprime D.natAbs 3 := by
      have hc := Int.isCoprime_iff_nat_coprime.mp
        (two_pow_sub_three_pow_int_coprime_three (S := w.length) (m := shortcutOnes w) hones)
      simpa using hc
    have hcop6 : Nat.Coprime D.natAbs 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide]
      exact hcop2.mul_right hcop3
    refine ⟨hcop6, fun K _ => ?_⟩
    have hunit2 : IsUnit (D : ZMod (2 ^ K)) := isUnit_int_zmod_of_coprime (hcop2.pow_right K)
    have hunit3 : IsUnit (D : ZMod (3 ^ K)) := isUnit_int_zmod_of_coprime (hcop3.pow_right K)
    refine ⟨(shortcutWordDrift w : ZMod (2 ^ K)) * (D : ZMod (2 ^ K))⁻¹,
      (shortcutWordDrift w : ZMod (3 ^ K)) * (D : ZMod (3 ^ K))⁻¹, ?_, ?_⟩
    · rw [mul_left_comm, ZMod.mul_inv_of_unit _ hunit2, mul_one]
    · rw [mul_left_comm, ZMod.mul_inv_of_unit _ hunit3, mul_one]
  · intro S x₀ H hS hx hcyc hprim
    set F := (Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)
    have hinj : Set.InjOn (fun t => iterShortcut t x₀) (F : Set ℕ) := by
      intro a ha b hb hab
      exact primitive_cycle_orbit_injOn hcyc hprim
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    have himg_sub : F.image (fun t => iterShortcut t x₀) ⊆ Finset.Icc 1 H := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have htf := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨iterShortcut_pos hx t, htf.2⟩
    have hcard_le : F.card ≤ H := by
      calc F.card = (F.image (fun t => iterShortcut t x₀)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 H).card := Finset.card_le_card himg_sub
        _ = H := by simp
    refine ⟨hcard_le, ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  · intro H
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Four-Term `{2, 3}`-Unit Subsum Degeneracy & Route-2 vs Route-3 / LZ Frontier Synthesis:**
1. Exact degenerate four-term `{2, 3}`-unit identity `(3 : ℤ)^2 - 2^3 - 3^1 + 2^1 = 0` and its
   infinite `(2^a * 3^b)`-scaled family.
2. Unconditional Route-2 `r ≤ (1046 / 1000) * log₂(S / L)` multi-block tandem-run cycle exclusion
   via `TwoLogMeasureSharp` (`κ = 14`, `K = 15 * 10^55`).
3. Route-3 solenoidal weak-* horseshoe barrier (`2^S` `ZMod (2^S)` periodic points vs occupation
   density `≤ H / S → 0`).
4. Super-logarithmic Lempel–Ziv / block-run frontier witness (`w5300` at `S = 5300`, `1800`
   circuits, `3` slopes). -/
theorem four_term_two_three_unit_subsum_and_lz_frontier_synthesis :
    ((3 : ℤ) ^ 2 - (2 : ℤ) ^ 3 - (3 : ℤ) ^ 1 + (2 : ℤ) ^ 1 = 0) ∧
    (∀ a b : ℕ,
      (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 2) - (2 : ℤ) ^ (a + 3) * (3 : ℤ) ^ b -
        (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1) + (2 : ℤ) ^ (a + 1) * (3 : ℤ) ^ b = 0) ∧
    (∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (Real.log ((S : ℝ) / (maxBlockLen runs : ℝ)) / Real.log 2) →
        M₀ ≤ (S : ℝ) / (maxBlockLen runs : ℝ) → False) ∧
    (∀ (S x₀ H : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      ((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H) ∧
    (w5300.length = 5300 ∧ shortcutOnes w5300 = 3000 ∧ 3 ^ 3000 < 2 ^ 5300 ∧
      (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
        (∀ k, IsCollatzStep (wordAt w5300 (k % 5300)) (x k) (x (k + 1))) → False)) := by
  have hroute2 := (universal_multiblock_tandem_run_cycle_bound
    (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55) (by positivity) (by norm_num)
    pade_kappa14_hasLogMeasure).2
  have hbar := solenoidal_z2_z3_weak_star_horseshoe_barrier
  have hwit := three_block_non_stern_brocot_tandem_exclusion_witness
  refine ⟨by norm_num, ?_, hroute2, fun S x₀ H hS hx hcyc hprim => (hbar.2.2.1 S x₀ H hS hx hcyc hprim).1,
    hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.2.2.2.2.1⟩
  intro a b
  have heq : (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 2) - (2 : ℤ) ^ (a + 3) * (3 : ℤ) ^ b -
      (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1) + (2 : ℤ) ^ (a + 1) * (3 : ℤ) ^ b =
      (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((3 : ℤ) ^ 2 - (2 : ℤ) ^ 3 - (3 : ℤ) ^ 1 + (2 : ℤ) ^ 1) := by
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [heq]
  norm_num

end CollatzAnalytic.MultiBlockTandemRunFiniteness
