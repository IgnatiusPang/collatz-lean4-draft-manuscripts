/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BroxCircuitLogCascade

namespace CollatzAnalytic.RenormalizedBroxCascade

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

private theorem circuit_valley_partition (U V : List Bool)
    (circuits : List (ℕ × ℕ)) (r₀ : ℕ) (hr₀ : r₀ < (circuitWord U V circuits).length) :
    ∃ j < circuits.length,
      circuitValleyOffset U V circuits j ≤ r₀ ∧
      r₀ < circuitValleyOffset U V circuits (j + 1) := by
  induction circuits generalizing r₀ with
  | nil => simp [circuitWord] at hr₀
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    have hw_len : (circuitWord U V ((b, a) :: rest)).length =
        (b * V.length + a * U.length) + (circuitWord U V rest).length := by
      simp [circuitWord, List.length_append, repeatBlock_length, Nat.add_assoc]
    by_cases hlt : r₀ < b * V.length + a * U.length
    · refine ⟨0, by simp, by simp [circuitValleyOffset], by simpa [circuitValleyOffset] using hlt⟩
    · have hr₀' : r₀ - (b * V.length + a * U.length) < (circuitWord U V rest).length := by
        omega
      obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := ih (r₀ - (b * V.length + a * U.length)) hr₀'
      refine ⟨j + 1, by simp; omega, ?_, ?_⟩
      · simp only [circuitValleyOffset]; omega
      · simp only [circuitValleyOffset]; omega

private theorem repeatBlock_sup_all_boundaries (V : List Bool)
    (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) (b k : ℕ) (hk : k ≤ b)
    (x : ℕ → ℕ)
    (hstep : ∀ t < (repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock V b) t) (x t) (x (t + 1))) :
    x 0 ≤ x (k * V.length) := by
  have hpref : ∀ t < (repeatBlock V k).length,
      IsCollatzStep (wordAt (repeatBlock V k) t) (x t) (x (t + 1)) := by
    intro t ht
    have hsplit : repeatBlock V b = repeatBlock V k ++ repeatBlock V (b - k) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      exact repeatBlock_add V k d
    have ht' : t < (repeatBlock V b).length := by
      rw [hsplit, List.length_append]; omega
    have hs := hstep t ht'
    have hwat : wordAt (repeatBlock V b) t = wordAt (repeatBlock V k) t := by
      rw [hsplit, wordAt_append_lt ht]
    rwa [hwat] at hs
  exact repeatBlock_sup_strict_inc V hV_len hV_ones hV_sup k x hpref

private theorem repeatBlock_sub_all_boundaries (U : List Bool)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (a k : ℕ) (hk : k ≤ a)
    (x : ℕ → ℕ)
    (hstep : ∀ t < (repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock U a) t) (x t) (x (t + 1)))
    (hdescent : shortcutWordDrift U ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x (a * U.length)) :
    x (a * U.length) ≤ x (k * U.length) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsplit : repeatBlock U (k + d) = repeatBlock U k ++ repeatBlock U d := repeatBlock_add U k d
  have hsuf : ∀ t < (repeatBlock U d).length,
      IsCollatzStep (wordAt (repeatBlock U d) t) (x (k * U.length + t))
        (x (k * U.length + t + 1)) := by
    intro t ht
    have hlen_k : (repeatBlock U k).length = k * U.length := repeatBlock_length U k
    have ht' : k * U.length + t < (repeatBlock U (k + d)).length := by
      rw [hsplit, List.length_append, hlen_k]; omega
    have hs := hstep (k * U.length + t) ht'
    have hwat : wordAt (repeatBlock U (k + d)) (k * U.length + t) = wordAt (repeatBlock U d) t := by
      rw [hsplit, wordAt_append_ge (by omega : (repeatBlock U k).length ≤ k * U.length + t),
        hlen_k, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hdesc' : (shortcutWordDrift U : ℤ) ≤
      ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (k * U.length + d * U.length) : ℤ) := by
    have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
        (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
      rw [Nat.cast_sub hU_sub.le]; push_cast; rfl
    have hz : ((shortcutWordDrift U : ℕ) : ℤ) ≤
        (((2 ^ U.length - 3 ^ shortcutOnes U) * x ((k + d) * U.length) : ℕ) : ℤ) := by
      exact_mod_cast hdescent
    push_cast [hsub_cast, Nat.add_mul] at hz
    exact hz
  have hdec := repeatBlock_sub_noninc U hU_sub d (fun t => x (k * U.length + t))
    (fun t ht => by rw [show k * U.length + (t + 1) = k * U.length + t + 1 by ring]; exact hsuf t ht)
    hdesc'
  simpa [Nat.add_mul] using hdec

private theorem wordAt_repeatBlock_mod (B : List Bool) (n q s : ℕ)
    (hs : s < B.length) (hq : q < n) :
    wordAt (repeatBlock B n) (q * B.length + s) = wordAt B s := by
  induction q generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_mul, Nat.zero_add, repeatBlock]
      exact wordAt_append_lt hs
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hqm : q < m := by omega
      simp only [repeatBlock, Nat.succ_mul]
      rw [show q * B.length + B.length + s = B.length + (q * B.length + s) by ring,
        wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih m hqm

theorem circuit_cycle_exists_valley_le_mul_min
    (U V : List Bool) (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (_hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1)))
    (hdescent : ∀ j < circuits.length,
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (j + 1)))
    (r₀ : ℕ) (hr₀ : r₀ < (circuitWord U V circuits).length) :
    ∃ j₀ < circuits.length,
      x (circuitValleyOffset U V circuits j₀) ≤ 2 ^ max U.length V.length * x r₀ := by
  set w := circuitWord U V circuits
  obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := circuit_valley_partition U V circuits r₀ hr₀
  set b := (circuits[j]).1
  set a := (circuits[j]).2
  have hj_succ := circuitValleyOffset_succ_add (U := U) (V := V) hj_lt
  set off := circuitValleyOffset U V circuits j
  set t := r₀ - off
  have ht_eq : r₀ = off + t := by omega
  have ht_lt : t < b * V.length + a * U.length := by
    rw [hj_succ] at hj_lt2
    dsimp only [off, b, a, t] at *
    omega
  have hstep_mod : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk
    have hs := hstep k
    rwa [Nat.mod_eq_of_lt hk] at hs
  have hslice := circuitWord_step_slice circuits j hj_lt x hstep_mod
  by_cases hV_half : t < b * V.length
  · set q := t / V.length
    set s := t % V.length
    have hs_lt : s < V.length := Nat.mod_lt t hV_len
    have hq_lt : q < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ht_decomp : t = q * V.length + s := by
      have h := Nat.div_add_mod t V.length
      rw [Nat.mul_comm] at h; exact h.symm
    have hback := isCollatzStep_backward_pow hstep s (off + q * V.length)
    have hr₀_eq' : off + q * V.length + s = r₀ := by omega
    rw [hr₀_eq'] at hback
    have h2_le : 2 ^ s ≤ 2 ^ max U.length V.length :=
      Nat.pow_le_pow_right (by decide) (le_trans hs_lt.le (le_max_right _ _))
    have hmid_le : x (off + q * V.length) ≤ 2 ^ max U.length V.length * x r₀ :=
      le_trans hback (Nat.mul_le_mul_right _ h2_le)
    have hVb_step : ∀ u < (repeatBlock V b).length,
        IsCollatzStep (wordAt (repeatBlock V b) u) (x (off + u)) (x (off + u + 1)) := by
      intro u hu
      have hu' : u < (repeatBlock V b ++ repeatBlock U a).length := by
        rw [List.length_append]; omega
      have hs := hslice u hu'
      rwa [wordAt_append_lt hu] at hs
    have hinc := repeatBlock_sup_all_boundaries V hV_len hV_ones hV_sup b q hq_lt.le
      (fun u => x (off + u)) (fun u hu => by
        rw [show off + (u + 1) = off + u + 1 by ring]; exact hVb_step u hu)
    simp only [Nat.add_zero] at hinc
    exact ⟨j, hj_lt, le_trans hinc hmid_le⟩
  · set t' := t - b * V.length
    have ht'_lt : t' < a * U.length := by omega
    set q := t' / U.length
    set s := t' % U.length
    have hs_lt : s < U.length := Nat.mod_lt t' hU_len
    have hq_lt : q < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ht'_decomp : t' = q * U.length + s := by
      have h := Nat.div_add_mod t' U.length
      rw [Nat.mul_comm] at h; exact h.symm
    set d := U.length - s
    have hd_le : d ≤ U.length := Nat.sub_le _ _
    have hfwd := isCollatzStep_forward_pow hx_pos hstep d r₀
    have h2_le : 2 ^ d ≤ 2 ^ max U.length V.length :=
      Nat.pow_le_pow_right (by decide) (le_trans hd_le (le_max_left _ _))
    have hstep_pos : off + b * V.length + (q + 1) * U.length = r₀ + d := by
      have : r₀ = off + b * V.length + t' := by omega
      rw [this, ht'_decomp]
      dsimp only [d]
      rw [Nat.succ_mul]
      omega
    have hq1_le : q + 1 ≤ a := by omega
    have hUa_step : ∀ u < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) u) (x (off + b * V.length + u))
          (x (off + b * V.length + u + 1)) := by
      intro u hu
      have hVb_len : (repeatBlock V b).length = b * V.length := repeatBlock_length V b
      have hu' : b * V.length + u < (repeatBlock V b ++ repeatBlock U a).length := by
        rw [List.length_append, hVb_len]; omega
      have hs := hslice (b * V.length + u) hu'
      rw [wordAt_append_ge (by omega : (repeatBlock V b).length ≤ b * V.length + u),
        hVb_len, Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have hdesc_j : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (off + b * V.length + a * U.length) := by
      have h := hdescent j hj_lt
      rwa [hj_succ, ← Nat.add_assoc] at h
    have hdec := repeatBlock_sub_all_boundaries U hU_sub a (q + 1) hq1_le
      (fun u => x (off + b * V.length + u))
      (fun u hu => by
        rw [show off + b * V.length + (u + 1) = off + b * V.length + u + 1 by ring]
        exact hUa_step u hu)
      hdesc_j
    have hnext_valley : x (circuitValleyOffset U V circuits (j + 1)) ≤
        2 ^ max U.length V.length * x r₀ := by
      rw [hj_succ]
      have : x (off + (b * V.length + a * U.length)) ≤ x (off + b * V.length + (q + 1) * U.length) := by
        simpa [Nat.add_assoc] using hdec
      rw [hstep_pos] at this
      exact le_trans this (le_trans hfwd (Nat.mul_le_mul_right _ h2_le))
    by_cases hj_last : j + 1 < circuits.length
    · exact ⟨j + 1, hj_last, hnext_valley⟩
    · have hj_eq : j + 1 = circuits.length := by omega
      have h0_eq : x (circuitValleyOffset U V circuits 0) =
          x (circuitValleyOffset U V circuits (j + 1)) := by
        rw [hj_eq, circuitValleyOffset_len, circuitValleyOffset]
        have hper0 := hx_per 0
        simpa [Nat.zero_add] using hper0.symm
      refine ⟨0, hc_ne, ?_⟩
      rwa [h0_eq]

theorem isCollatzStep_to_genAffine {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : IsGenAffineStep 2 3 1 b (u : ℤ) (v : ℤ) := by
  unfold IsCollatzStep at hs
  unfold IsGenAffineStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact_mod_cast hs.2
  · simp only [↓reduceIte] at hs ⊢
    exact_mod_cast hs.2

private theorem level0_cycle_min_at_valley
    (circuits : List (ℕ × ℕ)) (_hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hstep : ∀ k < (circuitWord [false] [true] circuits).length,
      IsCollatzStep (wordAt (circuitWord [false] [true] circuits) k) (x k) (x (k + 1)))
    (r₀ : ℕ) (hr₀ : r₀ < (circuitWord [false] [true] circuits).length)
    (hmin : ∀ k, x r₀ ≤ x k) :
    ∃ j₀ < circuits.length, x (circuitValleyOffset [false] [true] circuits j₀) = x r₀ := by
  obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := circuit_valley_partition [false] [true] circuits r₀ hr₀
  set off := circuitValleyOffset [false] [true] circuits j
  set b := (circuits[j]).1
  set a := (circuits[j]).2
  have hne_j := hne (circuits[j]) (List.getElem_mem hj_lt)
  have hj_succ := circuitValleyOffset_succ_add (U := [false]) (V := [true]) hj_lt
  simp only [List.length_singleton, mul_one] at hj_succ
  have hslice := circuitWord_step_slice circuits j hj_lt x hstep
  by_cases h0 : r₀ = off
  · exact ⟨j, hj_lt, by rw [h0]⟩
  · exfalso
    by_cases hV_half : r₀ - off < b
    · have hk_prev : 0 < r₀ - off := by omega
      set u := r₀ - off - 1
      have hu_lt : u < b := by omega
      have hu_len : u < (repeatBlock [true] b).length := by
        rw [repeatBlock_length, List.length_singleton, mul_one]; exact hu_lt
      have hu_tot : u < (repeatBlock [true] b ++ repeatBlock [false] a).length := by
        rw [List.length_append]; omega
      have hs := hslice u hu_tot
      have hwat : wordAt (repeatBlock [true] b ++ repeatBlock [false] a) u = true := by
        rw [wordAt_append_lt hu_len]
        have h1 := wordAt_repeatBlock_mod [true] b u 0 (by decide) hu_lt
        rw [List.length_singleton, Nat.mul_one, Nat.add_zero] at h1
        rw [h1]; decide
      rw [hwat] at hs
      simp only [IsCollatzStep, ↓reduceIte] at hs
      have hoff_u : off + u + 1 = r₀ := by dsimp only [u]; omega
      rw [hoff_u] at hs
      have hx_u : 1 ≤ x (off + u) := hx_pos (off + u)
      have hmin_u : x r₀ ≤ x (off + u) := hmin (off + u)
      linarith [hs.2]
    · set u := r₀ - off - b
      have hu_lt : u < a := by omega
      have hVb_len : (repeatBlock [true] b).length = b := by
        rw [repeatBlock_length, List.length_singleton, mul_one]
      have hu_tot : b + u < (repeatBlock [true] b ++ repeatBlock [false] a).length := by
        rw [List.length_append, hVb_len, repeatBlock_length, List.length_singleton, mul_one]
        omega
      have hs := hslice (b + u) hu_tot
      have hwat : wordAt (repeatBlock [true] b ++ repeatBlock [false] a) (b + u) = false := by
        have hge : (repeatBlock [true] b).length ≤ b + u := by omega
        rw [wordAt_append_ge hge, hVb_len, Nat.add_sub_cancel_left]
        have h1 := wordAt_repeatBlock_mod [false] a u 0 (by decide) hu_lt
        rw [List.length_singleton, Nat.mul_one, Nat.add_zero] at h1
        rw [h1]; decide
      rw [hwat] at hs
      simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs
      have hoff_bu : off + (b + u) = r₀ := by omega
      rw [hoff_bu] at hs
      have hxr : 1 ≤ x r₀ := hx_pos r₀
      have hmin_n : x r₀ ≤ x (r₀ + 1) := hmin (r₀ + 1)
      linarith [hs.2]

/-- **Parameterized Effective Brox (`brox2000`) Cycle Theorem (Level 0):**
for **any** logarithmic linear-form measure `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`) and **any**
positive `w.length`-periodic `IsCollatzStep` cycle on `w = circuitWord [false] [true] circuits`
(`1 ≤ m := circuits.length`, `∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`, `3^|w|₁ < 2^|w|`):
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (K * w.length ^ (κ + 1) + 1)`. -/
theorem gen_measure_effective_brox_level0_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false] [true] circuits) <
      2 ^ (circuitWord [false] [true] circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord [false] [true] circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord [false] [true] circuits)
        (k % (circuitWord [false] [true] circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((K * w.length ^ (κ + 1) + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  have h0_mem : circuits[0] ∈ circuits := List.getElem_mem hc_ne
  have hw_ones : 1 ≤ shortcutOnes w := by
    rw [level0_circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hne p (by simp)
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  have hmin_poly := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3) (K := K) (κ := κ)
    (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio x hx_pos hx_per
    (fun k => isCollatzStep_to_genAffine (hstep k))
  obtain ⟨r₀, hr₀_lt, hr₀_min, h3xr₀_le⟩ := hmin_poly
  have hxr₀_le : x r₀ ≤ K * w.length ^ (κ + 1) := by omega
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := level0_cycle_min_at_valley circuits hc_ne hne x hx_pos
    hstep_w r₀ hr₀_lt hr₀_min
  set off := circuitValleyOffset [false] [true] circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord [false] [true] c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset [false] [true] j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hx'_pos : 1 ≤ x' 0 := hx_pos off
  have hstay : ∀ k ≤ w'.length, x' 0 ≤ x' k := fun k _ => by
    dsimp only [x']; rw [Nat.add_zero, hj₀_eq]; exact hr₀_min (off + k)
  have hstep' : ∀ k < w'.length, IsCollatzStep (wordAt w' k) (x' k) (x' (k + 1)) := by
    intro k hk
    have hk_w : k < w.length := by omega
    have hwat : wordAt w' k = wordAt w ((off + k) % w.length) := by
      rw [hw'_eq, wordAt_rotateWordLeft off hk_w, Nat.add_comm k off]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  have hnon := nonperiodic_level0_stopping_time_circuit_lower_bound c' hc'_ne hc'_pos x' hx'_pos
    hstay hstep'
  dsimp only at hnon
  rw [hw'_len, hc'_len] at hnon
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hγ_nn : 0 ≤ (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by positivity
  have hx0_le : x' 0 + 1 ≤ K * w.length ^ (κ + 1) + 1 := by
    have hx0_eq : x' 0 = x r₀ := by simpa [x'] using hj₀_eq
    omega
  have hx0_posR : (0 : ℝ) < ((x' 0 + 1 : ℕ) : ℝ) := by positivity
  have hlog_le : Real.log ((x' 0 + 1 : ℕ) : ℝ) ≤
      Real.log ((K * w.length ^ (κ + 1) + 1 : ℕ) : ℝ) :=
    Real.log_le_log hx0_posR (by exact_mod_cast hx0_le)
  have hfac_nn : 0 ≤ 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by
    positivity
  exact le_trans hnon (mul_le_mul_of_nonneg_left hlog_le hfac_nn)

/-- **Unconditional Effective Brox (`brox2000`) Cycle Theorem:**
using only our machine-checked Padé/Rhin measure (`TwoLogMeasureSharp`, `κ = 14`, `K = 15 * 10^55`),
every positive `w.length`-periodic Collatz trajectory on `w = circuitWord [false] [true] circuits`
(`1 ≤ m := circuits.length`, `3^|w|₁ < 2^|w|`) satisfies:
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (5 * 10^55 * w.length^15 + 1)`.
Equivalently, every non-trivial cycle requires `m ≥ (2.17 - o(1)) * log S`. -/
theorem effective_brox_level0_cycle_bound
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false] [true] circuits) <
      2 ^ (circuitWord [false] [true] circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord [false] [true] circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord [false] [true] circuits)
        (k % (circuitWord [false] [true] circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((5 * 10 ^ 55 * w.length ^ 15 + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  have h0_mem : circuits[0] ∈ circuits := List.getElem_mem hc_ne
  have hw_ones : 1 ≤ shortcutOnes w := by
    rw [level0_circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hne p (by simp)
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  obtain ⟨r₀, hr₀_lt, hr₀_min, hxr₀_le⟩ :=
    baker_rhin_cycle_min_poly_bound w hw_ones hratio x hx_per hstep
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := level0_cycle_min_at_valley circuits hc_ne hne x hx_pos
    hstep_w r₀ hr₀_lt hr₀_min
  set off := circuitValleyOffset [false] [true] circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord [false] [true] c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset [false] [true] j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hstay : ∀ k ≤ w'.length, x' 0 ≤ x' k := fun k _ => by
    dsimp only [x']; rw [Nat.add_zero, hj₀_eq]; exact hr₀_min (off + k)
  have hstep' : ∀ k < w'.length, IsCollatzStep (wordAt w' k) (x' k) (x' (k + 1)) := by
    intro k hk
    have hk_w : k < w.length := by omega
    have hwat : wordAt w' k = wordAt w ((off + k) % w.length) := by
      rw [hw'_eq, wordAt_rotateWordLeft off hk_w, Nat.add_comm k off]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  have hnon := nonperiodic_level0_stopping_time_circuit_lower_bound c' hc'_ne hc'_pos x'
    (hx_pos off) hstay hstep'
  dsimp only at hnon
  rw [hw'_len, hc'_len] at hnon
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0_le : x' 0 + 1 ≤ 5 * 10 ^ 55 * w.length ^ 15 + 1 := by
    have hx0_eq : x' 0 = x r₀ := by simpa [x'] using hj₀_eq
    omega
  have hlog_le : Real.log ((x' 0 + 1 : ℕ) : ℝ) ≤
      Real.log ((5 * 10 ^ 55 * w.length ^ 15 + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hx0_le)
  have hfac_nn : 0 ≤ 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by
    positivity
  exact le_trans hnon (mul_le_mul_of_nonneg_left hlog_le hfac_nn)

/-! ## 4. Universal Level-`n` Stern–Brocot Renormalised Brox Cycle Cascade -/

theorem periodic_circuit_lowerSB_valley_floors
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1))) :
    ∀ r < circuits.length,
      2 ^ (V.length - 1) * 3 ^ ((circuits[r]!).2 * shortcutOnes U) + shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1)) ∧
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1)) := by
  intro r hr
  have hget_r : circuits[r]! = circuits[r] := by simp [hr]
  rw [hget_r]
  set w := circuitWord U V circuits
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  set off := circuitValleyOffset U V circuits r
  set b_r := (circuits[r]).1
  set a_r := (circuits[r]).2
  have hne_r := hne _ (List.getElem_mem hr)
  have hj_succ := circuitValleyOffset_succ_add (U := U) (V := V) hr
  set nxt := (r + 1) % circuits.length
  have hnxt_lt : nxt < circuits.length := Nat.mod_lt _ hc_ne
  set b_next := (circuits[nxt]).1
  set x_sub : ℕ → ℕ := fun k => x (off + b_r * V.length + k)
  have hstep_win : ∀ k < (repeatBlock U a_r ++ repeatBlock V b_next).length,
      IsCollatzStep (wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k)
        (x_sub k) (x_sub (k + 1)) := by
    intro k hk
    have hUa_len : (repeatBlock U a_r).length = a_r * U.length := repeatBlock_length U a_r
    have hVb_next_len : (repeatBlock V b_next).length = b_next * V.length :=
      repeatBlock_length V b_next
    by_cases hk1 : k < a_r * U.length
    · have hslice := circuitWord_step_slice circuits r hr x hstep_w
      have hVb_len : (repeatBlock V b_r).length = b_r * V.length := repeatBlock_length V b_r
      have hidx : b_r * V.length + k < (repeatBlock V b_r ++ repeatBlock U a_r).length := by
        rw [List.length_append, hVb_len, hUa_len]; omega
      have hs := hslice (b_r * V.length + k) hidx
      have hwat_l : wordAt (repeatBlock V b_r ++ repeatBlock U a_r) (b_r * V.length + k) =
          wordAt (repeatBlock U a_r) k := by
        rw [wordAt_append_ge (by omega : (repeatBlock V b_r).length ≤ b_r * V.length + k),
          hVb_len, Nat.add_sub_cancel_left]
      have hwat_r : wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k =
          wordAt (repeatBlock U a_r) k := by
        rw [wordAt_append_lt (by omega : k < (repeatBlock U a_r).length)]
      rw [hwat_l] at hs
      rw [hwat_r]
      simpa [x_sub, Nat.add_assoc] using hs
    · set t := k - a_r * U.length
      have ht_lt : t < b_next * V.length := by
        rw [List.length_append, hUa_len, hVb_next_len] at hk
        omega
      have hwat_r : wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k =
          wordAt (repeatBlock V b_next) t := by
        rw [wordAt_append_ge (by omega : (repeatBlock U a_r).length ≤ k), hUa_len]
      rw [hwat_r]
      by_cases hr1 : r + 1 < circuits.length
      · have hnxt_eq : nxt = r + 1 := Nat.mod_eq_of_lt hr1
        have hslice_n := circuitWord_step_slice circuits (r + 1) hr1 x hstep_w
        have hb_n_eq : b_next = (circuits[r + 1]).1 := by simp [b_next, hnxt_eq]
        have ht_len : t < (repeatBlock V b_next).length := by rw [hVb_next_len]; exact ht_lt
        have ht_tot : t < (repeatBlock V (circuits[r + 1]).1 ++
            repeatBlock U (circuits[r + 1]).2).length := by
          rw [List.length_append, repeatBlock_length, ← hb_n_eq]; omega
        have hs := hslice_n t ht_tot
        have hwat_l : wordAt (repeatBlock V (circuits[r + 1]).1 ++
            repeatBlock U (circuits[r + 1]).2) t = wordAt (repeatBlock V b_next) t := by
          rw [← hb_n_eq, wordAt_append_lt ht_len]
        rw [hwat_l] at hs
        have hpos1 : circuitValleyOffset U V circuits (r + 1) + t = off + b_r * V.length + k := by
          have ht_add : a_r * U.length + t = k := Nat.add_sub_of_le (Nat.le_of_not_lt hk1)
          rw [hj_succ]
          dsimp only [off, b_r, a_r] at ht_add ⊢
          omega
        have hpos2 : circuitValleyOffset U V circuits (r + 1) + t + 1 =
            off + b_r * V.length + (k + 1) := by
          rw [hpos1]; ring
        dsimp only [x_sub]
        rw [← hpos1, ← hpos2]
        exact hs
      · have hr1_eq : r + 1 = circuits.length := by omega
        have hnxt_eq : nxt = 0 := by simp [nxt, hr1_eq]
        have hslice0 := circuitWord_step_slice circuits 0 hc_ne x hstep_w
        have hb_n_eq : b_next = (circuits[0]).1 := by simp [b_next, hnxt_eq]
        have ht_len : t < (repeatBlock V b_next).length := by rw [hVb_next_len]; exact ht_lt
        have ht_tot : t < (repeatBlock V (circuits[0]).1 ++
            repeatBlock U (circuits[0]).2).length := by
          rw [List.length_append, repeatBlock_length, ← hb_n_eq]; omega
        have hs := hslice0 t ht_tot
        have hwat_l : wordAt (repeatBlock V (circuits[0]).1 ++
            repeatBlock U (circuits[0]).2) t = wordAt (repeatBlock V b_next) t := by
          rw [← hb_n_eq, wordAt_append_lt ht_len]
        rw [hwat_l] at hs
        simp only [circuitValleyOffset, Nat.zero_add] at hs
        have hlen_succ : off + (b_r * V.length + a_r * U.length) = w.length := by
          dsimp only [off, b_r, a_r]
          rw [← hj_succ, hr1_eq, circuitValleyOffset_len]
        have ht_add : a_r * U.length + t = k := Nat.add_sub_of_le (Nat.le_of_not_lt hk1)
        have hpos1 : off + b_r * V.length + k = t + w.length := by omega
        have hpos2 : off + b_r * V.length + (k + 1) = (t + 1) + w.length := by omega
        dsimp only [x_sub]
        rw [hpos1, hpos2, hx_per t, hx_per (t + 1)]
        exact hs
  have hne_nxt := hne _ (List.getElem_mem (Nat.mod_lt (r + 1) hc_ne))
  have hm := multirun_lower_sternBrocot_valley_bounds U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt a_r b_next hne_r.2 hne_nxt.1 x_sub hstep_win
  have hy_eq : x_sub (a_r * U.length) = x (circuitValleyOffset U V circuits (r + 1)) := by
    dsimp only [x_sub]; rw [hj_succ, Nat.add_assoc]
  rw [hy_eq] at hm
  exact ⟨hm.1, hm.2.1⟩

theorem multirun_circuit_cascade_aux
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1)))
    (W_cap : ℕ)
    (hW0_cap : (3 ^ shortcutOnes V - 2 ^ V.length) * x 0 + shortcutWordDrift V ≤ W_cap) :
    let w := circuitWord U V circuits
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    let DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
    (w.length : ℝ) ≤
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3)) := by
  set w := circuitWord U V circuits
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  set γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
  set DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  have hfloors := periodic_circuit_lowerSB_valley_floors U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt circuits hc_ne hne x hx_per hstep
  have hcas := circuit_valley_log_cascade U V circuits hc_ne hV_len hV_ones hU_sub hV_sup
    hne x hstep_w (fun r hr => (hfloors r hr).2)
  have hγ_ge_1 : 1 ≤ γV := hcas.1
  have hlogW0_pos : 0 < Real.log (W (x 0) : ℝ) := hcas.2.1
  have hW0_pos : 0 < W (x 0) := by
    dsimp only [W]
    have hdV : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
    omega
  have hlogW_cap : Real.log (W (x 0) : ℝ) ≤ Real.log (W_cap : ℝ) :=
    Real.log_le_log (by exact_mod_cast hW0_pos) (by exact_mod_cast hW0_cap)
  have hlogWcap_nn : 0 ≤ Real.log (W_cap : ℝ) := le_trans hlogW0_pos.le hlogW_cap
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hDU_posR : (0 : ℝ) < (DU : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU_sub
  have hDU_ge_1 : (1 : ℝ) ≤ (DU : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU_sub
  have hlogDU_nn : 0 ≤ Real.log (DU : ℝ) := Real.log_nonneg hDU_ge_1
  have hU1_log3_pos : (0 : ℝ) < (shortcutOnes U : ℝ) * Real.log 3 :=
    mul_pos (by exact_mod_cast hU_ones) hlog3_pos
  have hterm : ∀ r ∈ Finset.range circuits.length,
      (((circuits[r]!).1 * V.length + (circuits[r]!).2 * U.length : ℕ) : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3) := by
    intro r hr
    have hr_lt : r < circuits.length := Finset.mem_range.mp hr
    have hget : circuits[r]! = circuits[r] := by simp [hr_lt]
    rw [hget]
    set b_r := (circuits[r]).1
    set a_r := (circuits[r]).2
    have hbr_log := hcas.2.2.2 r hr_lt
    rw [hget] at hbr_log
    have hγ_pow_r : γV ^ r ≤ γV ^ (circuits.length - 1) := pow_le_pow_right₀ hγ_ge_1 (by omega)
    have hbr_real : (b_r : ℝ) * (V.length : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 := by
      refine (le_div_iff₀ hlog2_pos).mpr ?_
      have h1 := le_trans hbr_log (mul_le_mul_of_nonneg_right hγ_pow_r hlogW0_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hlogW_cap (by positivity : 0 ≤ γV ^ (circuits.length - 1))
      exact le_trans h1 h2
    have hfl_r := (hfloors r hr_lt).1
    rw [hget] at hfl_r
    have h3pow_le : 3 ^ (a_r * shortcutOnes U) ≤ DU * W (x (circuitValleyOffset U V circuits (r + 1))) := by
      have h1_le : 1 ≤ 2 ^ (V.length - 1) := Nat.one_le_pow _ _ (by decide)
      have hW_ge_y : x (circuitValleyOffset U V circuits (r + 1)) ≤
          W (x (circuitValleyOffset U V circuits (r + 1))) := by
        dsimp only [W]
        have hd : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
        have hdiff : 1 ≤ 3 ^ shortcutOnes V - 2 ^ V.length := by omega
        nlinarith
      have hDU_eq : DU = 2 ^ U.length - 3 ^ shortcutOnes U := rfl
      rw [← hDU_eq] at hfl_r
      have ha_eq : circuits[r].2 = a_r := rfl
      rw [ha_eq] at hfl_r
      have hle_pow : 3 ^ (a_r * shortcutOnes U) ≤ 2 ^ (V.length - 1) * 3 ^ (a_r * shortcutOnes U) := by
        simpa using Nat.mul_le_mul_right (3 ^ (a_r * shortcutOnes U)) h1_le
      have h3le : 3 ^ (a_r * shortcutOnes U) ≤ DU * x (circuitValleyOffset U V circuits (r + 1)) := by
        omega
      exact le_trans h3le (Nat.mul_le_mul_left DU hW_ge_y)
    have hW_nxt_pos : 0 < W (x (circuitValleyOffset U V circuits (r + 1))) := by
      dsimp only [W]
      have hd : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
      omega
    have hlog3_pow : (a_r : ℝ) * (shortcutOnes U : ℝ) * Real.log 3 ≤
        Real.log (DU : ℝ) + Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
      have hpowR : ((3 ^ (a_r * shortcutOnes U) : ℕ) : ℝ) ≤
          (DU : ℝ) * (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
        exact_mod_cast h3pow_le
      have hW_posR : (0 : ℝ) < (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
        exact_mod_cast hW_nxt_pos
      have hl := Real.log_le_log (by positivity) hpowR
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
        Real.log_mul hDU_posR.ne' hW_posR.ne'] at hl
      linarith
    have hlogW_nxt : Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) := by
      by_cases hr1 : r + 1 < circuits.length
      · have hw1 := hcas.2.2.1 (r + 1) hr1.le
        have hγ_pow1 : γV ^ (r + 1) ≤ γV ^ (circuits.length - 1) :=
          pow_le_pow_right₀ hγ_ge_1 (by omega)
        have h1 := le_trans hw1 (mul_le_mul_of_nonneg_right hγ_pow1 hlogW0_pos.le)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hlogW_cap (by positivity))
      · have hr1_eq : r + 1 = circuits.length := by omega
        have hx_cyc : x (circuitValleyOffset U V circuits (r + 1)) = x 0 := by
          rw [hr1_eq, circuitValleyOffset_len]
          simpa using hx_per 0
        rw [hx_cyc]
        have h1_le_γ : 1 ≤ γV ^ (circuits.length - 1) := one_le_pow₀ hγ_ge_1
        calc Real.log (W (x 0) : ℝ) ≤ 1 * Real.log (W_cap : ℝ) := by linarith
          _ ≤ γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le_γ hlogWcap_nn
    have har_real : (a_r : ℝ) * (U.length : ℝ) ≤
        (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
          ((shortcutOnes U : ℝ) * Real.log 3) := by
      have ha_le : (a_r : ℝ) ≤
          (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3) := by
        refine (le_div_iff₀ hU1_log3_pos).mpr ?_
        calc (a_r : ℝ) * ((shortcutOnes U : ℝ) * Real.log 3)
            = (a_r : ℝ) * (shortcutOnes U : ℝ) * Real.log 3 := by ring
          _ ≤ Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) := by linarith
      calc (a_r : ℝ) * (U.length : ℝ)
          ≤ ((Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
              ((shortcutOnes U : ℝ) * Real.log 3)) * (U.length : ℝ) :=
              mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg _)
        _ = (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
              ((shortcutOnes U : ℝ) * Real.log 3) := by ring
    push_cast
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hlen_sum : (w.length : ℝ) =
      ∑ r ∈ Finset.range circuits.length,
        (((circuits[r]!).1 * V.length + (circuits[r]!).2 * U.length : ℕ) : ℝ) := by
    dsimp only [w]
    rw [circuitWord_length, list_sum_map_eq_finset_sum, Nat.cast_sum]
  linarith

end CollatzAnalytic.RenormalizedBroxCascade
