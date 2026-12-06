/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TandemRunHeightStep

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

private lemma runsWord_height_cascade
    (S x₀ offset : ℕ) (hS : 2 < S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (L : ℕ) (hL_lt : L < S)
    (runs : List (List Bool × ℕ))
    (hruns_mem : ∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length ≤ L ∧ 1 ≤ p.2)
    (hstep : ∀ k < (runsWord runs).length,
      IsCollatzStep (wordAt (runsWord runs) k)
        (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀)) :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2
    Real.log (iterShortcut (offset + (runsWord runs).length) x₀ : ℝ) / Real.log 2 ≤
      γ ^ runs.length * u₀ + 6 * (L : ℝ) * γ ^ runs.length ∧
    ((runsWord runs).length : ℝ) ≤
      (runs.length : ℝ) * (γ ^ runs.length * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
  set γ : ℝ := Real.log 3 / Real.log 2
  set u₀ : ℝ := Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_ge_3_2 : (3 / 2 : ℝ) ≤ γ := by
    have hlt : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [γ]
    rw [le_div_iff₀ hlog2_pos]
    norm_num at hlt
    linarith
  have hγ_ge_1 : 1 ≤ γ := le_trans (by norm_num) hγ_ge_3_2
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  induction runs generalizing offset with
  | nil =>
    simp only [runsWord, List.flatMap_nil, List.length_nil, Nat.add_zero, pow_zero, one_mul,
      CharP.cast_eq_zero, zero_mul, le_refl, and_true]
    have hu0_nn : 0 ≤ Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 := by
      refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
      exact_mod_cast iterShortcut_pos hx offset
    dsimp only [u₀]
    linarith
  | cons p rest ih =>
    have hu0_nn : 0 ≤ u₀ := by
      dsimp only [u₀]
      refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
      exact_mod_cast iterShortcut_pos hx offset
    rcases p with ⟨B, e⟩
    have hp := hruns_mem (B, e) (by simp)
    have hB_pos : 1 ≤ B.length := hp.1
    have hB_le : B.length ≤ L := hp.2.1
    have he_pos : 1 ≤ e := hp.2.2
    have hB_lt : B.length < S := lt_of_le_of_lt hB_le hL_lt
    have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length B e
    have hlen_cons : (runsWord ((B, e) :: rest)).length = e * B.length + (runsWord rest).length := by
      rw [runsWord_cons, List.length_append, hrep_len]
    have hrep_step : ∀ k < (repeatBlock B e).length,
        IsCollatzStep (wordAt (repeatBlock B e) k)
          (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀) := by
      intro k hk
      have hk' : k < (runsWord ((B, e) :: rest)).length := by
        rw [hlen_cons]; omega
      have hs := hstep k hk'
      rw [runsWord_cons, wordAt_append_lt hk] at hs
      exact hs
    have hB_step : ∀ k < B.length,
        IsCollatzStep (wordAt B k) (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀) := by
      intro k hk
      have hk' : k < (repeatBlock B e).length := by
        rw [hrep_len]
        have h1 : B.length ≤ e * B.length := Nat.le_mul_of_pos_left B.length he_pos
        omega
      have hs := hrep_step k hk'
      have h1e : repeatBlock B e = B ++ repeatBlock B (e - 1) := by
        obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he_pos
        rfl
      rw [h1e, wordAt_append_lt hk] at hs
      exact hs
    have hΔ_ne := primitive_cycle_proper_block_offset_ne_zero S x₀ offset hS hx hcyc hprim
      B hB_pos hB_lt hB_step
    have hrun := arbitrary_block_tandem_run_step B e (fun k => iterShortcut (offset + k) x₀)
      hB_pos he_pos (iterShortcut_pos hx offset)
      (fun k hk => by
        rw [show offset + (k + 1) = offset + k + 1 by ring]
        exact hrep_step k hk)
      hΔ_ne
    have hΔ_ub := delta_abs_le_two_pow_two_len B (fun k => iterShortcut (offset + k) x₀)
      (iterShortcut_pos hx offset)
      (fun k hk => by
        rw [show offset + (k + 1) = offset + k + 1 by ring]
        exact hB_step k hk)
    simp only [Nat.add_zero] at hrun hΔ_ub
    have h2e_le : 2 ^ (e * B.length) ≤ 2 ^ (2 * B.length) * iterShortcut offset x₀ :=
      le_trans hrun.2.1 hΔ_ub
    have hlen_run_real : ((e * B.length : ℕ) : ℝ) ≤
        Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ) := by
      have hR : ((2 ^ (e * B.length) : ℕ) : ℝ) ≤
          ((2 ^ (2 * B.length) * iterShortcut offset x₀ : ℕ) : ℝ) := by exact_mod_cast h2e_le
      have hxoff_pos : (0 : ℝ) < (iterShortcut offset x₀ : ℝ) := by
        exact_mod_cast iterShortcut_pos hx offset
      have hl := Real.log_le_log (by positivity) hR
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
        Nat.cast_mul, Real.log_mul (by positivity) hxoff_pos.ne',
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      have h1 : ((e * B.length : ℕ) : ℝ) * Real.log 2 ≤
          Real.log (iterShortcut offset x₀ : ℝ) + 2 * (B.length : ℝ) * Real.log 2 := by
        push_cast at hl ⊢; linarith
      rw [← le_div_iff₀ hlog2_pos] at h1
      have hdiv_eq : (Real.log (iterShortcut offset x₀ : ℝ) + 2 * (B.length : ℝ) * Real.log 2) /
          Real.log 2 = Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ) := by
        field_simp [hlog2_pos.ne']
      have hB_leR : (B.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hB_le
      linarith
    have hlog_step1 : Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2 ≤
        γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ)) := by
      have hB_leR : (B.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hB_le
      have h1 : Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2 ≤
          γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := hrun.2.2
      have h2 : γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) ≤
          γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact le_trans h1 h2
    have hrest_step : ∀ k < (runsWord rest).length,
        IsCollatzStep (wordAt (runsWord rest) k)
          (iterShortcut (offset + e * B.length + k) x₀)
          (iterShortcut (offset + e * B.length + k + 1) x₀) := by
      intro k hk
      have hk' : e * B.length + k < (runsWord ((B, e) :: rest)).length := by
        rw [hlen_cons]; omega
      have hs := hstep (e * B.length + k) hk'
      rw [runsWord_cons, wordAt_append_ge (by omega : (repeatBlock B e).length ≤ e * B.length + k),
        hrep_len, Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have ih_rest := ih (offset + e * B.length)
      (fun q hq => hruns_mem q (by simp [hq])) hrest_step
    dsimp only at ih_rest
    set u₁ := Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2
    have hcons_len_real : ((runsWord ((B, e) :: rest)).length : ℝ) =
        (e * B.length : ℝ) + ((runsWord rest).length : ℝ) := by
      rw [hlen_cons]; push_cast; rfl
    have hpow_succ : γ ^ (rest.length + 1) = γ ^ rest.length * γ := pow_succ γ rest.length
    have hstep_comb : γ ^ rest.length * u₁ + 6 * (L : ℝ) * γ ^ rest.length ≤
        γ ^ (rest.length + 1) * u₀ + 6 * (L : ℝ) * γ ^ (rest.length + 1) := by
      have h1 : γ ^ rest.length * u₁ ≤ γ ^ rest.length * (γ * (u₀ + 2 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_step1 (by positivity)
      have h2 : γ ^ rest.length * (γ * (u₀ + 2 * (L : ℝ))) + 6 * (L : ℝ) * γ ^ rest.length =
          γ ^ (rest.length + 1) * u₀ + (2 * γ + 6) * (L : ℝ) * γ ^ rest.length := by
        rw [hpow_succ]; ring
      have h3 : (2 * γ + 6) ≤ 6 * γ := by linarith
      have h4 : (2 * γ + 6) * (L : ℝ) * γ ^ rest.length ≤ 6 * γ * (L : ℝ) * γ ^ rest.length := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right h3 hL_nn
      have h5 : 6 * γ * (L : ℝ) * γ ^ rest.length = 6 * (L : ℝ) * γ ^ (rest.length + 1) := by
        rw [hpow_succ]; ring
      linarith
    refine ⟨?_, ?_⟩
    · rw [hlen_cons, ← Nat.add_assoc, List.length_cons]
      exact le_trans ih_rest.1 hstep_comb
    · rw [hcons_len_real, List.length_cons]
      have hγ_pow_mono : γ ^ rest.length ≤ γ ^ (rest.length + 1) := by
        rw [hpow_succ]; exact le_mul_of_one_le_right (by positivity) hγ_ge_1
      have hhead_le : ((e * B.length : ℕ) : ℝ) ≤
          γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ) := by
        have h1 : u₀ ≤ γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by
          have h11 : 1 ≤ γ ^ (rest.length + 1) := one_le_pow₀ hγ_ge_1
          have h12 : u₀ ≤ u₀ + 6 * (L : ℝ) := by linarith
          calc u₀ ≤ u₀ + 6 * (L : ℝ) := h12
            _ = 1 * (u₀ + 6 * (L : ℝ)) := (one_mul _).symm
            _ ≤ γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right h11 (by linarith)
        linarith
      have htail_le : ((runsWord rest).length : ℝ) ≤
          (rest.length : ℝ) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
        have h1 : γ ^ rest.length * (u₁ + 6 * (L : ℝ)) ≤
            γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by
          calc γ ^ rest.length * (u₁ + 6 * (L : ℝ))
              = γ ^ rest.length * u₁ + 6 * (L : ℝ) * γ ^ rest.length := by ring
            _ ≤ γ ^ (rest.length + 1) * u₀ + 6 * (L : ℝ) * γ ^ (rest.length + 1) := hstep_comb
            _ = γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by ring
        have h2 : γ ^ rest.length * (u₁ + 6 * (L : ℝ)) + 2 * (L : ℝ) ≤
            γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ) := by linarith
        have h3 : (rest.length : ℝ) * (γ ^ rest.length * (u₁ + 6 * (L : ℝ)) + 2 * (L : ℝ)) ≤
            (rest.length : ℝ) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        exact le_trans ih_rest.2 h3
      have hadd_le : ((e * B.length : ℕ) : ℝ) + ((runsWord rest).length : ℝ) ≤
          ((rest.length : ℝ) + 1) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
        linarith
      push_cast at hadd_le ⊢
      exact hadd_le

private lemma isCollatzStep_to_genAffine_local {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : IsGenAffineStep 2 3 1 b (u : ℤ) (v : ℤ) := by
  unfold IsCollatzStep at hs
  unfold IsGenAffineStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact_mod_cast hs.2
  · simp only [↓reduceIte] at hs ⊢; exact_mod_cast hs.2

private lemma real_log_rpow_bound_aux {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 20 * x ^ ((1 : ℝ) / 20) := by
  have hx0 : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hx0 _
  have hle := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx0] at hle
  linarith

/-- **Universal Multi-Block Tandem-Run Cycle Bound & Asymptotic Exclusion:**
For any logarithmic linear-form measure `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`),
1. There exists `C_run > 0` such that along any primitive `S`-periodic positive shortcut
   cycle (`2 < S`) partitioned into `r ≥ 1` arbitrary proper block runs `w = B_1^{e_1} ++ ... ++ B_r^{e_r}`
   (`1 ≤ |B_i| < S`, `L = max_i |B_i|`),
   `(S : ℝ) ≤ C_run * r * (Real.log 3 / Real.log 2) ^ r * (Real.log S / Real.log 2 + L)`.
2. There exists `M₀ ≥ 1` such that whenever `M₀ ≤ (S : ℝ) / (L : ℝ)` and
   `r ≤ (1046 / 1000) * (Real.log (S / L) / Real.log 2)`, no such cycle exists. -/
theorem universal_multiblock_tandem_run_cycle_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ))
    (hmeas : HasLogMeasure 2 3 C κ) :
    (∃ C_run : ℝ, 0 < C_run ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (S : ℝ) ≤ C_run * (runs.length : ℝ) * (Real.log 3 / Real.log 2) ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) ∧
    (∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (Real.log ((S : ℝ) / (maxBlockLen runs : ℝ)) / Real.log 2) →
        M₀ ≤ (S : ℝ) / (maxBlockLen runs : ℝ) →
        False) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set γ : ℝ := Real.log 3 / Real.log 2
  have hγ_ge_1 : 1 ≤ γ := by
    rw [one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hγ_lt_2 : γ < 2 := by
    dsimp only [γ]
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log 3 < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hK_ge_1 : 1 ≤ K := by
    have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hC_pos hC_le
    exact_mod_cast hKR
  set A₀ : ℝ := Real.log (K : ℝ) / Real.log 2 + ((κ + 1 : ℕ) : ℝ) + 6
  have hA0_pos : 0 < A₀ := by
    dsimp only [A₀]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_1
    have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
    positivity
  set C_run : ℝ := 32 * (A₀ + 2)
  have hCrun_pos : 0 < C_run := by dsimp only [C_run]; positivity
  have hbound :
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (S : ℝ) ≤ C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
    intro S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep
    set w := runsWord runs
    have hper_x : ∀ k, iterShortcut (k + S) x₀ = iterShortcut k x₀ :=
      iterShortcut_periodic_add hcyc
    have hstep_mod : ∀ k, IsCollatzStep (wordAt w (k % w.length))
        (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
      intro k
      have hk_lt : k % w.length < S := by rw [hw_len]; exact Nat.mod_lt k (by omega)
      have hs := hstep (k % w.length) hk_lt
      rw [hw_len] at hs ⊢
      have hkm : iterShortcut (k % S) x₀ = iterShortcut k x₀ :=
        (iterShortcut_periodic_mod hcyc k).symm
      have hkm1 : iterShortcut (k % S + 1) x₀ = iterShortcut (k + 1) x₀ := by
        rw [iterShortcut_succ_right, iterShortcut_succ_right, hkm]
      rwa [hkm, hkm1] at hs
    have hw_ones : 1 ≤ shortcutOnes w := by
      by_contra h0
      have h0' : shortcutOnes w = 0 := by omega
      have hblk := list_block_eq w (fun k => iterShortcut k x₀) (by rwa [hw_len])
      rw [hw_len, h0', pow_zero, one_mul] at hblk
      have hdw0 : shortcutWordDrift w = 0 := by
        have hw_false : ∀ u : List Bool, shortcutOnes u = 0 → ∀ b ∈ u, b = false := by
          intro u hu
          induction u with
          | nil => simp
          | cons b bs ih =>
            simp only [shortcutOnes] at hu
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hu
              intro x hx'
              rcases List.mem_cons.mp hx' with rfl | hmem
              · rfl
              · exact ih hu x hmem
            · simp at hu
        have hd_zero : ∀ u : List Bool, (∀ b ∈ u, b = false) → shortcutWordDrift u = 0 := by
          intro u hu
          induction u with
          | nil => simp [shortcutWordDrift]
          | cons b bs ih =>
            have hb : b = false := hu b (by simp)
            subst hb
            simp [shortcutWordDrift, ih (fun x hx' => hu x (by simp [hx']))]
        exact hd_zero w (hw_false w h0')
      rw [hdw0, Nat.cast_zero, add_zero] at hblk
      have hcyc' : iterShortcut S x₀ = x₀ := hcyc
      have h0x : iterShortcut 0 x₀ = x₀ := rfl
      rw [hcyc', h0x] at hblk
      have h2S : (2 : ℤ) ^ S = 1 := by
        have hxpos : (0 : ℤ) < (x₀ : ℤ) := by exact_mod_cast hx
        nlinarith
      have h2S_gt : (1 : ℤ) < (2 : ℤ) ^ S := by
        have h1 : 1 < 2 ^ S := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast h1
      omega
    have hratio : 3 ^ shortcutOnes w < 2 ^ w.length := by
      have hblk := list_block_eq w (fun k => iterShortcut k x₀) (by rwa [hw_len])
      have h0x : iterShortcut 0 x₀ = x₀ := rfl
      change (2 : ℤ) ^ w.length * (iterShortcut w.length x₀ : ℤ) =
          (3 : ℤ) ^ shortcutOnes w * (iterShortcut 0 x₀ : ℤ) + (shortcutWordDrift w : ℤ) at hblk
      rw [hw_len, hcyc, h0x] at hblk
      have hdw_pos : 1 ≤ shortcutWordDrift w := by
        have hdw_fn : ∀ u : List Bool, 1 ≤ shortcutOnes u → 1 ≤ shortcutWordDrift u := by
          intro u hu
          induction u with
          | nil => simp [shortcutOnes] at hu
          | cons b bs ih =>
            cases b
            · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at hu
              simp only [shortcutWordDrift]
              have := ih hu
              omega
            · simp only [shortcutWordDrift]
              have hp : 1 ≤ 3 ^ shortcutOnes bs := Nat.one_le_pow _ _ (by decide)
              omega
        exact hdw_fn w hw_ones
      have h32 : (3 : ℤ) ^ shortcutOnes w * (x₀ : ℤ) < (2 : ℤ) ^ S * (x₀ : ℤ) := by
        have hd : (0 : ℤ) < (shortcutWordDrift w : ℤ) := by exact_mod_cast hdw_pos
        linarith
      have hnat : 3 ^ shortcutOnes w * x₀ < 2 ^ S * x₀ := by exact_mod_cast h32
      rw [hw_len]
      exact Nat.lt_of_mul_lt_mul_right hnat
    have hmin_poly := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3) (K := K) (κ := κ)
      (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio
      (fun k => iterShortcut k x₀) (iterShortcut_pos hx)
      (by simpa [hw_len] using hper_x)
      (fun k => isCollatzStep_to_genAffine_local (hstep_mod k))
    obtain ⟨r₀, hr₀_lt, _, h3xr₀_le⟩ := hmin_poly
    have hxr₀_le : iterShortcut r₀ x₀ ≤ K * S ^ (κ + 1) := by
      rw [hw_len] at h3xr₀_le; omega
    obtain ⟨runs', hruns'_le, hruns'_pos, hruns'_mem, hruns'_word⟩ :=
      rotateWordLeft_runs_split runs r₀ (fun p hp =>
        let h := hruns_mem p hp; ⟨h.1, h.2.2⟩) hr₀_lt
    have hL_lt : maxBlockLen runs < S := by
      have hL_le : maxBlockLen runs ≤ S - 1 := by
        unfold maxBlockLen
        apply foldl_max_le_of_all (by omega)
        intro x hx'
        rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
        have hlt := (hruns_mem p hp).2.1
        omega
      omega
    have hruns'_len : (runsWord runs').length = S := by
      rw [hruns'_word, rotateWordLeft_length, hw_len]
    have hruns'_step : ∀ k < (runsWord runs').length,
        IsCollatzStep (wordAt (runsWord runs') k)
          (iterShortcut (r₀ + k) x₀) (iterShortcut (r₀ + k + 1) x₀) := by
      intro k hk
      have hk_w : k < w.length := by
        change k < (runsWord runs).length
        rw [hw_len, ← hruns'_len]; exact hk
      have hwat : wordAt (runsWord runs') k = wordAt w ((r₀ + k) % w.length) := by
        rw [hruns'_word]
        change wordAt (rotateWordLeft r₀ (runsWord runs)) k =
          wordAt (runsWord runs) ((r₀ + k) % (runsWord runs).length)
        rw [wordAt_rotateWordLeft r₀ hk_w, Nat.add_comm k r₀]
      rw [hwat]
      simpa [Nat.add_assoc] using hstep_mod (r₀ + k)
    have hcas := runsWord_height_cascade S x₀ r₀ hS hx hcyc hprim (maxBlockLen runs) hL_lt
      runs' hruns'_mem hruns'_step
    dsimp only at hcas
    rw [hruns'_len] at hcas
    have hu0_le : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 ≤
        A₀ * (Real.log (S : ℝ) / Real.log 2) := by
      have hR : (iterShortcut r₀ x₀ : ℝ) ≤ (K : ℝ) * (S : ℝ) ^ (κ + 1) := by
        exact_mod_cast hxr₀_le
      have hx_posR : (0 : ℝ) < (iterShortcut r₀ x₀ : ℝ) := by
        exact_mod_cast iterShortcut_pos hx r₀
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge_1
      have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      have hl := Real.log_le_log hx_posR hR
      rw [Real.log_mul hK_posR.ne' (by positivity), Real.log_pow] at hl
      have hlogS_ge_1 : 1 ≤ Real.log (S : ℝ) / Real.log 2 := by
        rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ S))
      have h1 : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 ≤
          Real.log (K : ℝ) / Real.log 2 + ((κ + 1 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) := by
        rw [div_le_iff₀ hlog2_pos]
        have heq : (Real.log (K : ℝ) / Real.log 2 +
            ((κ + 1 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2)) * Real.log 2 =
            Real.log (K : ℝ) + ((κ + 1 : ℕ) : ℝ) * Real.log (S : ℝ) := by
          field_simp [hlog2_pos.ne']
        linarith
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hK_ge_1)) hlog2_pos.le
      dsimp only [A₀]
      nlinarith
    have hL_nn : (0 : ℝ) ≤ (maxBlockLen runs : ℝ) := Nat.cast_nonneg _
    have hS_log_nn : 0 ≤ Real.log (S : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S))) hlog2_pos.le
    have h1 : γ ^ runs'.length * (Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ)) +
          2 * (maxBlockLen runs : ℝ) ≤
        γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
      have h_inner : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ) ≤
          A₀ * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
        have hA0_ge6 : 6 ≤ A₀ := by
          dsimp only [A₀]
          have hlogK_nn : 0 ≤ Real.log (K : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hK_ge_1)) hlog2_pos.le
          linarith [show (0 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) by positivity]
        nlinarith
      have h1_le_g : 1 ≤ γ ^ runs'.length := one_le_pow₀ hγ_ge_1
      have hmul := mul_le_mul_of_nonneg_left h_inner (by positivity : 0 ≤ γ ^ runs'.length)
      have h2_le : 2 * (maxBlockLen runs : ℝ) ≤
          γ ^ runs'.length * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) := by
        have h2a : (maxBlockLen runs : ℝ) ≤ Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ) := by
          linarith
        calc 2 * (maxBlockLen runs : ℝ)
            ≤ 1 * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) := by linarith
          _ ≤ γ ^ runs'.length * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) :=
              mul_le_mul_of_nonneg_right h1_le_g (by positivity)
      linarith
    have hr'_le : (runs'.length : ℝ) ≤ 4 * (runs.length : ℝ) := by
      have h1 : runs'.length ≤ 4 * runs.length := by omega
      exact_mod_cast h1
    have hγ_pow_le : γ ^ runs'.length ≤ 8 * γ ^ runs.length := by
      have h1 : γ ^ runs'.length ≤ γ ^ (runs.length + 3) :=
        pow_le_pow_right₀ hγ_ge_1 hruns'_le
      have h2 : γ ^ (runs.length + 3) = γ ^ 3 * γ ^ runs.length := by
        rw [pow_add]; ring
      have h3 : γ ^ 3 ≤ 8 := by
        have : γ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hγ_lt_2.le 3
        linarith
      have h4 : γ ^ 3 * γ ^ runs.length ≤ 8 * γ ^ runs.length :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hcomb1 : (runs'.length : ℝ) *
          (γ ^ runs'.length * (Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ)) +
            2 * (maxBlockLen runs : ℝ)) ≤
        (runs'.length : ℝ) *
          (γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have hcomb2 : (runs'.length : ℝ) *
          (γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) ≤
        C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
      dsimp only [C_run]
      have hfac_nn : 0 ≤ (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
        positivity
      have hm := mul_le_mul hr'_le hγ_pow_le (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm hfac_nn
      linarith
    exact le_trans hcas.2 (le_trans hcomb1 hcomb2)
  refine ⟨⟨C_run, hCrun_pos, hbound⟩, ?_⟩
  have hlog_g_lt : Real.log γ < (3 / 4 : ℝ) * Real.log 2 := by
    have h58 : γ < 8 / 5 := by
      dsimp only [γ]
      rw [div_lt_iff₀ hlog2_pos]
      have hl : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hl
      norm_num at hl
      linarith
    have h85 : Real.log ((8 / 5 : ℝ) ^ 4) < Real.log ((2 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h85
    have hγ_pos : 0 < γ := div_pos hlog3_pos hlog2_pos
    have hl : Real.log γ < Real.log (8 / 5) := Real.log_lt_log hγ_pos h58
    norm_num at h85
    linarith
  set B_const : ℝ := C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) + 1
  have hB_pos : 1 ≤ B_const := by
    dsimp only [B_const]
    linarith [show (0 : ℝ) ≤ C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) by
      positivity]
  set M₀ : ℝ := max 2 (B_const ^ 10)
  have hM0_ge_2 : 2 ≤ M₀ := le_max_left _ _
  refine ⟨M₀, by linarith, ?_⟩
  intro S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep hr_le hM_ge
  have hbd := hbound S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep
  set L : ℕ := maxBlockLen runs
  have hL_pos : 1 ≤ L := maxBlockLen_pos runs
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_ge1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  set M : ℝ := (S : ℝ) / (L : ℝ)
  have hM_ge2 : 2 ≤ M := le_trans hM0_ge_2 hM_ge
  have hM_pos : 0 < M := by linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hγr_le : γ ^ runs.length ≤ M ^ ((4 : ℝ) / 5) := by
    have hr_nn : (0 : ℝ) ≤ (runs.length : ℝ) := Nat.cast_nonneg _
    have hγ_pos : 0 < γ := by positivity
    rw [← Real.rpow_natCast γ runs.length, Real.rpow_def_of_pos hγ_pos,
      Real.rpow_def_of_pos hM_pos]
    apply Real.exp_le_exp.mpr
    have hlog_g_nn : 0 ≤ Real.log γ := Real.log_nonneg hγ_ge_1
    have h1 : (runs.length : ℝ) * Real.log γ ≤
        ((1046 / 1000 : ℝ) * (Real.log M / Real.log 2)) * ((3 / 4 : ℝ) * Real.log 2) := by
      exact mul_le_mul hr_le hlog_g_lt.le hlog_g_nn (by positivity)
    have h2 : ((1046 / 1000 : ℝ) * (Real.log M / Real.log 2)) * ((3 / 4 : ℝ) * Real.log 2) =
        (3138 / 4000 : ℝ) * Real.log M := by
      field_simp [hlog2_pos.ne']; ring
    have h3 : (3138 / 4000 : ℝ) * Real.log M ≤ (4 / 5 : ℝ) * Real.log M := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hlogM_nn
    linarith
  have hlogSL_le : Real.log (S : ℝ) / Real.log 2 + (L : ℝ) ≤
      (Real.log M / Real.log 2 + 3) * (L : ℝ) := by
    have hS_eq : (S : ℝ) = M * (L : ℝ) := by
      dsimp only [M]; field_simp [hL_posR.ne']
    have hlogS : Real.log (S : ℝ) = Real.log M + Real.log (L : ℝ) := by
      rw [hS_eq, Real.log_mul hM_pos.ne' hL_posR.ne']
    have hlogL_le : Real.log (L : ℝ) ≤ (L : ℝ) := by
      have := Real.log_le_sub_one_of_pos hL_posR
      linarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogL_div : Real.log (L : ℝ) / Real.log 2 ≤ 2 * (L : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := hL_posR.le
      nlinarith
    have hdiv_le : Real.log M / Real.log 2 ≤ (Real.log M / Real.log 2) * (L : ℝ) :=
      le_mul_of_one_le_right (div_nonneg hlogM_nn hlog2_pos.le) hL_ge1R
    rw [hlogS, add_div]
    linarith
  have hlogM_rpow : Real.log M ≤ 20 * M ^ ((1 : ℝ) / 20) :=
    real_log_rpow_bound_aux (by linarith)
  have hM_rpow1 : 1 ≤ M ^ ((1 : ℝ) / 20) := Real.one_le_rpow (by linarith) (by norm_num)
  have hRHS_bound : C_run * (runs.length : ℝ) * γ ^ runs.length *
        (Real.log (S : ℝ) / Real.log 2 + (L : ℝ)) ≤
      (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) := by
    have hterm_r : (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
      have h1 : Real.log M / Real.log 2 ≤ (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
        rw [div_eq_mul_inv, show (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) =
            (20 * M ^ ((1 : ℝ) / 20)) * (Real.log 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right hlogM_rpow (inv_nonneg.mpr hlog2_pos.le)
      have h2 : (1046 / 1000 : ℝ) * (Real.log M / Real.log 2) ≤
          (1046 / 1000 : ℝ) * ((20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      linarith
    have hterm_log : Real.log M / Real.log 2 + 3 ≤
        (20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20) := by
      have h1 : Real.log M / Real.log 2 ≤ (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
        rw [div_eq_mul_inv, show (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) =
            (20 * M ^ ((1 : ℝ) / 20)) * (Real.log 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right hlogM_rpow (inv_nonneg.mpr hlog2_pos.le)
      linarith
    have hrpow_sum : M ^ ((1 : ℝ) / 20) * M ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 20) =
        M ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      congr 1; norm_num
    have h1 : C_run * (runs.length : ℝ) * γ ^ runs.length ≤
        C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5) := by
      apply mul_le_mul _ hγr_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hterm_r hCrun_pos.le
    have h2 : Real.log (S : ℝ) / Real.log 2 + (L : ℝ) ≤
        ((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ) := by
      exact le_trans hlogSL_le (mul_le_mul_of_nonneg_right hterm_log hL_posR.le)
    have h3 : C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (L : ℝ)) ≤
        (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
          (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
          (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ)) =
        (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) := by
      dsimp only [B_const]
      calc (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
            (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ))
          = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3)) *
              (M ^ ((1 : ℝ) / 20) * M ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 20)) * (L : ℝ) := by ring
        _ = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3)) *
              M ^ ((9 : ℝ) / 10) * (L : ℝ) := by rw [hrpow_sum]
        _ = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) + 1 - 1) *
              M ^ ((9 : ℝ) / 10) * (L : ℝ) := by ring
    exact le_trans h3 (le_of_eq h4)
  have hB_lt_M10 : B_const - 1 < M ^ ((1 : ℝ) / 10) := by
    have hB_nn : 0 ≤ B_const := by linarith
    have hM_ge_B10 : B_const ^ (10 : ℝ) ≤ M := by
      have h1 : B_const ^ (10 : ℕ) ≤ M := le_trans (le_max_right _ _) hM_ge
      simpa [Real.rpow_natCast] using h1
    have h1 : (B_const ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) ≤ M ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) hM_ge_B10 (by norm_num)
    rw [← Real.rpow_mul hB_nn, show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
    exact lt_of_lt_of_le (sub_one_lt B_const) h1
  have hstrict : (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) < (S : ℝ) := by
    have h1 : (B_const - 1) * M ^ ((9 : ℝ) / 10) < M ^ ((1 : ℝ) / 10) * M ^ ((9 : ℝ) / 10) :=
      mul_lt_mul_of_pos_right hB_lt_M10 (Real.rpow_pos_of_pos hM_pos _)
    have h2 : M ^ ((1 : ℝ) / 10) * M ^ ((9 : ℝ) / 10) = M := by
      rw [← Real.rpow_add hM_pos, show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one]
    rw [h2] at h1
    have h3 : (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) < M * (L : ℝ) :=
      mul_lt_mul_of_pos_right h1 hL_posR
    have h4 : M * (L : ℝ) = (S : ℝ) := by dsimp only [M]; field_simp [hL_posR.ne']
    exact lt_of_lt_of_eq h3 h4
  exact absurd (le_trans hbd hRHS_bound) (not_le_of_gt hstrict)


end CollatzAnalytic.MultiBlockTandemRunFiniteness
