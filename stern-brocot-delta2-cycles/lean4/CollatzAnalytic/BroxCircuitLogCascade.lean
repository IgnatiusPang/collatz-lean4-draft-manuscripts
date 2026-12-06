/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BroxMultiRunBlockAlgebra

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

/-! ## 2. Circuit Word Decomposition & Trajectory-Local `Real.log` Cascade -/

/-- Concatenate alternating `V^b ++ U^a` circuits into a single shortcut parity word. -/
def circuitWord (U V : List Bool) : List (ℕ × ℕ) → List Bool
  | [] => []
  | (b, a) :: rest => repeatBlock V b ++ repeatBlock U a ++ circuitWord U V rest

/-- Step offset of the `r`-th valley (`r = circuits.length` is total word length). -/
def circuitValleyOffset (U V : List Bool) : List (ℕ × ℕ) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | (b, a) :: rest, r + 1 => b * V.length + a * U.length + circuitValleyOffset U V rest r

private theorem circuitWord_append (U V : List Bool) (c₁ c₂ : List (ℕ × ℕ)) :
    circuitWord U V (c₁ ++ c₂) = circuitWord U V c₁ ++ circuitWord U V c₂ := by
  induction c₁ with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.cons_append, circuitWord, ih, List.append_assoc]

theorem circuitWord_length (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    (circuitWord U V circuits).length =
      (circuits.map fun p => p.1 * V.length + p.2 * U.length).sum := by
  induction circuits with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [circuitWord, List.length_append, repeatBlock_length, ih, List.map_cons,
      List.sum_cons, Nat.add_assoc]

theorem circuitWord_shortcutOnes (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    shortcutOnes (circuitWord U V circuits) =
      (circuits.map fun p => p.1 * shortcutOnes V + p.2 * shortcutOnes U).sum := by
  induction circuits with
  | nil => simp [circuitWord, shortcutOnes]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [circuitWord, shortcutOnes_append, repeatBlock_shortcutOnes, ih, List.map_cons,
      List.sum_cons, Nat.add_assoc]

private theorem circuitValleyOffset_le_len (U V : List Bool) (circuits : List (ℕ × ℕ)) (r : ℕ) :
    circuitValleyOffset U V circuits r ≤ (circuitWord U V circuits).length := by
  induction circuits generalizing r with
  | nil => cases r <;> simp [circuitValleyOffset, circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    cases r with
    | zero => simp [circuitValleyOffset]
    | succ r =>
      have ih' := ih r
      simp only [circuitValleyOffset, circuitWord, List.length_append, repeatBlock_length]
      omega

theorem circuitValleyOffset_len (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    circuitValleyOffset U V circuits circuits.length = (circuitWord U V circuits).length := by
  induction circuits with
  | nil => simp [circuitValleyOffset, circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.length_cons, circuitValleyOffset, circuitWord, List.length_append,
      repeatBlock_length, ih, Nat.add_assoc]

theorem circuitValleyOffset_succ_add {U V : List Bool} {circuits : List (ℕ × ℕ)} {r : ℕ}
    (hr : r < circuits.length) :
    circuitValleyOffset U V circuits (r + 1) =
      circuitValleyOffset U V circuits r +
        ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length) := by
  induction circuits generalizing r with
  | nil => simp at hr
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    cases r with
    | zero =>
      simp [circuitValleyOffset]
    | succ r =>
      simp only [List.length_cons] at hr
      have ih' := ih (by omega : r < rest.length)
      simp only [circuitValleyOffset, List.getElem_cons_succ]
      omega

private theorem circuitWord_slice_eq {U V : List Bool} :
    ∀ (circuits : List (ℕ × ℕ)) (r : ℕ), r < circuits.length →
      ∃ pref suf : List Bool,
        pref.length = circuitValleyOffset U V circuits r ∧
        circuitWord U V circuits =
          pref ++ (repeatBlock V (circuits[r]!).1 ++ repeatBlock U (circuits[r]!).2) ++ suf := by
  intro circuits
  induction circuits with
  | nil => intro r hr; simp at hr
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    intro r hr
    cases r with
    | zero =>
      refine ⟨[], circuitWord U V rest, rfl, ?_⟩
      simp [circuitWord, List.append_assoc]
    | succ r =>
      simp only [List.length_cons] at hr
      obtain ⟨pref', suf', hpref', hsplit'⟩ := ih r (by omega)
      refine ⟨repeatBlock V b ++ repeatBlock U a ++ pref', suf', ?_, ?_⟩
      · simp only [circuitValleyOffset, List.length_append, repeatBlock_length, hpref', Nat.add_assoc]
      · simp only [circuitWord, hsplit', List.getElem!_cons_succ, List.append_assoc]

theorem circuitWord_step_slice {U V : List Bool} (circuits : List (ℕ × ℕ)) (r : ℕ)
    (hr : r < circuits.length) (x : ℕ → ℕ)
    (hstep : ∀ k < (circuitWord U V circuits).length,
      IsCollatzStep (wordAt (circuitWord U V circuits) k) (x k) (x (k + 1))) :
    ∀ k < (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2).length,
      IsCollatzStep
        (wordAt (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2) k)
        (x (circuitValleyOffset U V circuits r + k))
        (x (circuitValleyOffset U V circuits r + k + 1)) := by
  obtain ⟨pref, suf, hpref, hsplit⟩ := circuitWord_slice_eq (U := U) (V := V) circuits r hr
  have hget : circuits[r]! = circuits[r] := by simp [hr]
  rw [hget] at hsplit
  intro k hk
  have hlt_tot : circuitValleyOffset U V circuits r + k < (circuitWord U V circuits).length := by
    rw [hsplit, List.length_append, List.length_append, hpref]
    omega
  have hwat : wordAt (circuitWord U V circuits) (circuitValleyOffset U V circuits r + k) =
      wordAt (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2) k := by
    rw [hsplit, ← hpref, List.append_assoc pref, wordAt_append_ge (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, wordAt_append_lt hk]
  have hs := hstep (circuitValleyOffset U V circuits r + k) hlt_tot
  rwa [hwat] at hs

theorem repeatBlock_sup_strict_inc (V : List Bool) (_hV_len : 1 ≤ V.length)
    (hV_ones : 1 ≤ shortcutOnes V) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) :
    ∀ k (x : ℕ → ℕ),
      (∀ t < (repeatBlock V k).length,
        IsCollatzStep (wordAt (repeatBlock V k) t) (x t) (x (t + 1))) →
      x 0 ≤ x (k * V.length) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hstep
    have hhead : ∀ t < V.length, IsCollatzStep (wordAt V t) (x t) (x (t + 1)) := by
      intro t ht
      have hs := hstep t (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (V ++ repeatBlock V k) t) (x t) (x (t + 1)) at hs
      rwa [wordAt_append_lt ht] at hs
    have htail : ∀ t < (repeatBlock V k).length,
        IsCollatzStep (wordAt (repeatBlock V k) t) (x (V.length + t)) (x (V.length + t + 1)) := by
      intro t ht
      have hs := hstep (V.length + t) (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (V ++ repeatBlock V k) (V.length + t))
        (x (V.length + t)) (x (V.length + t + 1)) at hs
      rw [wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have h1 := list_block_step_eq V x hhead
    have hd_pos : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
    have hx_inc : x 0 ≤ x V.length := by
      have hV_supZ : (2 : ℤ) ^ V.length < (3 : ℤ) ^ shortcutOnes V := by exact_mod_cast hV_sup
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ V.length := by positivity
      have hmul : (2 : ℤ) ^ V.length * (x 0 : ℤ) ≤ (2 : ℤ) ^ V.length * (x V.length : ℤ) := by
        nlinarith
      exact_mod_cast le_of_mul_le_mul_left hmul h2pos
    have hx_tail := ih (fun t => x (V.length + t)) htail
    rw [show V.length + k * V.length = (k + 1) * V.length by ring] at hx_tail
    exact le_trans hx_inc hx_tail

theorem repeatBlock_sub_noninc (U : List Bool) (_hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) :
    ∀ a (x : ℕ → ℕ),
      (∀ t < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) t) (x t) (x (t + 1))) →
      (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (a * U.length) : ℤ) →
      x (a * U.length) ≤ x 0 := by
  intro a
  induction a with
  | zero => intro x _ _; simp
  | succ a ih =>
    intro x hstep hpos_exit
    have hhead : ∀ t < U.length, IsCollatzStep (wordAt U t) (x t) (x (t + 1)) := by
      intro t ht
      have hs := hstep t (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (U ++ repeatBlock U a) t) (x t) (x (t + 1)) at hs
      rwa [wordAt_append_lt ht] at hs
    have htail : ∀ t < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) t) (x (U.length + t)) (x (U.length + t + 1)) := by
      intro t ht
      have hs := hstep (U.length + t) (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (U ++ repeatBlock U a) (U.length + t))
        (x (U.length + t)) (x (U.length + t + 1)) at hs
      rw [wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have hpos_exit' : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (U.length + a * U.length) : ℤ) := by
      simpa [Nat.succ_mul, Nat.add_comm (a * U.length)] using hpos_exit
    have ih_tail := ih (fun t => x (U.length + t)) htail hpos_exit'
    have hshift_a := repeatBlock_lagarias_shift_eq U a (fun t => x (U.length + t)) (fun t ht => by
      rw [show U.length + (t + 1) = U.length + t + 1 by ring]; exact htail t ht)
    have h0_exit : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) := by
      have h2_pos : (0 : ℤ) ≤ (2 : ℤ) ^ (a * U.length) := by positivity
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (a * shortcutOnes U) := by positivity
      have hlhs_nn : 0 ≤ (2 : ℤ) ^ (a * U.length) *
          (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (U.length + a * U.length) : ℤ) -
            (shortcutWordDrift U : ℤ)) :=
        mul_nonneg h2_pos (by linarith)
      rw [hshift_a, Nat.add_zero] at hlhs_nn
      have hnonneg : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
          (shortcutWordDrift U : ℤ) := by nlinarith
      linarith
    have h1 := list_block_step_eq U x hhead
    have h1_shift := local_block_lagarias_shift_eq U x hhead
    have h0_entry : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) := by
      have h2_pos : (0 : ℤ) ≤ (2 : ℤ) ^ U.length := by positivity
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ shortcutOnes U := by positivity
      have hlhs_nn : 0 ≤ (2 : ℤ) ^ U.length *
          (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
            (shortcutWordDrift U : ℤ)) := mul_nonneg h2_pos (by linarith)
      rw [h1_shift] at hlhs_nn
      have hnonneg : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ) := by nlinarith
      linarith
    have hx_dec : x U.length ≤ x 0 := by
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ U.length := by positivity
      have hmul : (2 : ℤ) ^ U.length * (x U.length : ℤ) ≤ (2 : ℤ) ^ U.length * (x 0 : ℤ) := by
        linarith
      exact_mod_cast le_of_mul_le_mul_left hmul h2pos
    have hx_tail' : x ((a + 1) * U.length) ≤ x U.length := by
      simpa [Nat.succ_mul, Nat.add_comm (a * U.length)] using ih_tail
    exact le_trans hx_tail' hx_dec

private theorem single_circuit_valley_log_step
    (U V : List Bool) (b a : ℕ)
    (_hb : 1 ≤ b) (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock V b ++ repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock V b ++ repeatBlock U a) k) (x k) (x (k + 1)))
    (hdescent : shortcutWordDrift U ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * x (b * V.length + a * U.length)) :
    let W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    2 ^ (b * V.length) ≤ W (x 0) ∧
    (b : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) ∧
    Real.log (W (x (b * V.length + a * U.length)) : ℝ) ≤ γV * Real.log (W (x 0) : ℝ) := by
  have hVb_len : (repeatBlock V b).length = b * V.length := repeatBlock_length V b
  have hUa_len : (repeatBlock U a).length = a * U.length := repeatBlock_length U a
  have hVb_step : ∀ k < (repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock V b) k) (x k) (x (k + 1)) := by
    intro k hk
    have hk' : k < (repeatBlock V b ++ repeatBlock U a).length := by rw [List.length_append]; omega
    have hs := hstep k hk'
    rwa [wordAt_append_lt hk] at hs
  have hUa_step : ∀ k < (repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock U a) k) (x (b * V.length + k))
        (x (b * V.length + k + 1)) := by
    intro k hk
    have hk' : b * V.length + k < (repeatBlock V b ++ repeatBlock U a).length := by
      rw [List.length_append, hVb_len]; omega
    have hs := hstep (b * V.length + k) hk'
    rw [wordAt_append_ge (by omega : (repeatBlock V b).length ≤ b * V.length + k),
      hVb_len, Nat.add_sub_cancel_left] at hs
    simpa [Nat.add_assoc] using hs
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  have hdV_pos : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
  have hW_pos : ∀ z, 0 < W z := fun z => by dsimp only [W]; omega
  have hshift_V := repeatBlock_lagarias_shift_eq V b x hVb_step
  have hdiv2_V := repeatBlock_lagarias_div_two_pow V b x hVb_step
  have hV_cast : ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℤ) =
      (3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length := by
    rw [Nat.cast_sub hV_sup.le]; push_cast; rfl
  have hW_neg : ∀ z : ℕ, (W z : ℤ) =
      -(((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (z : ℤ) - (shortcutWordDrift V : ℤ)) := by
    intro z; dsimp only [W]; push_cast [hV_cast]; ring
  have hdiv_W0 : 2 ^ (b * V.length) ∣ W (x 0) := by
    have hZ : ((2 ^ (b * V.length) : ℕ) : ℤ) ∣ (W (x 0) : ℤ) := by
      rw [hW_neg]; exact dvd_neg.mpr hdiv2_V
    exact Int.natCast_dvd.mp hZ
  have hpow_le_W0 : 2 ^ (b * V.length) ≤ W (x 0) := Nat.le_of_dvd (hW_pos (x 0)) hdiv_W0
  have hW_eq : (2 : ℝ) ^ (b * V.length) * (W (x (b * V.length)) : ℝ) =
      (3 : ℝ) ^ (b * shortcutOnes V) * (W (x 0) : ℝ) := by
    have hZ : (2 : ℤ) ^ (b * V.length) * (W (x (b * V.length)) : ℤ) =
        (3 : ℤ) ^ (b * shortcutOnes V) * (W (x 0) : ℤ) := by
      rw [hW_neg (x (b * V.length)), hW_neg (x 0)]
      have hh := congrArg Neg.neg hshift_V
      linarith [hh]
    exact_mod_cast hZ
  have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
      (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    rw [Nat.cast_sub hU_sub.le]; push_cast; rfl
  have hy_le_p : x (b * V.length + a * U.length) ≤ x (b * V.length) := by
    have hdec := repeatBlock_sub_noninc U hU_sub a (fun k => x (b * V.length + k))
      (fun k hk => by rw [show b * V.length + (k + 1) = b * V.length + k + 1 by ring]; exact hUa_step k hk)
      (by
        have hdz : (shortcutWordDrift U : ℤ) ≤
            ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) *
              (x (b * V.length + a * U.length) : ℤ) := by exact_mod_cast hdescent
        rwa [hsub_cast] at hdz)
    simpa only [Nat.add_zero] using hdec
  have hW_y_le_p : W (x (b * V.length + a * U.length)) ≤ W (x (b * V.length)) := by
    dsimp only [W]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hy_le_p) _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0_posR : (0 : ℝ) < (W (x 0) : ℝ) := by exact_mod_cast hW_pos (x 0)
  have hlog_pow : (b : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) := by
    have hpowR : ((2 ^ (b * V.length) : ℕ) : ℝ) ≤ (W (x 0) : ℝ) := by exact_mod_cast hpow_le_W0
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hlog
    linarith
  have hlog_step : Real.log (W (x (b * V.length + a * U.length)) : ℝ) ≤
      Real.log (W (x (b * V.length)) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hW_pos _) (by exact_mod_cast hW_y_le_p)
  have hlog_eq : Real.log (W (x (b * V.length)) : ℝ) =
      Real.log (W (x 0) : ℝ) +
        (b : ℝ) * ((shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2) := by
    have hWp_posR : (0 : ℝ) < (W (x (b * V.length)) : ℝ) := by exact_mod_cast hW_pos _
    have hlog := congrArg Real.log hW_eq
    rw [Real.log_mul (by positivity) hWp_posR.ne',
      Real.log_mul (by positivity) hW0_posR.ne',
      Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul] at hlog
    linarith
  have hdiff_pos : 0 ≤ (shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2 := by
    have hsupR : (2 : ℝ) ^ V.length < (3 : ℝ) ^ shortcutOnes V := by exact_mod_cast hV_sup
    have hl := Real.log_le_log (by positivity) hsupR.le
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hV_lenR_pos : (0 : ℝ) < (V.length : ℝ) * Real.log 2 := by
    have hV1 : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast hV_len
    exact mul_pos hV1 hlog2_pos
  have hb_le : (b : ℝ) ≤ Real.log (W (x 0) : ℝ) / ((V.length : ℝ) * Real.log 2) :=
    (le_div_iff₀ hV_lenR_pos).mpr (by linarith)
  have hmul_b := mul_le_mul_of_nonneg_right hb_le hdiff_pos
  have hcomb : Real.log (W (x 0) : ℝ) +
      (Real.log (W (x 0) : ℝ) / ((V.length : ℝ) * Real.log 2)) *
        ((shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2) =
      ((shortcutOnes V : ℝ) * Real.log 3 / ((V.length : ℝ) * Real.log 2)) *
        Real.log (W (x 0) : ℝ) := by
    field_simp
    ring
  refine ⟨hpow_le_W0, hlog_pow, ?_⟩
  linarith

/-- **Trajectory-Local Circuit Valley `Real.log` Cascade:**
for any trajectory `x` executing `circuitWord U V circuits` (`∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`)
with descent condition `d_U ≤ D_U * y_{r+1}` at every circuit exit `r < circuits.length`:
for every `r < circuits.length`, setting `y_r := x (circuitValleyOffset U V circuits r)` and
`W(z) := (3^|V|₁ - 2^|V|) * z + d_V`, `γ_V := (|V|₁ * log 3) / (|V| * log 2)`:
1. `Real.log (W y_r) ≤ γ_V ^ r * Real.log (W (x 0))`;
2. `((circuits[r]).1 : ℝ) * |V| * log 2 ≤ γ_V ^ r * Real.log (W (x 0))`;
3. `1 ≤ γ_V` and `0 < Real.log (W (x 0))`. -/
theorem circuit_valley_log_cascade
    (U V : List Bool) (circuits : List (ℕ × ℕ))
    (hc_ne : 1 ≤ circuits.length)
    (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (circuitWord U V circuits).length,
      IsCollatzStep (wordAt (circuitWord U V circuits) k) (x k) (x (k + 1)))
    (hdescent : ∀ r < circuits.length,
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1))) :
    let W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    1 ≤ γV ∧
    0 < Real.log (W (x 0) : ℝ) ∧
    (∀ r ≤ circuits.length,
      Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) ≤ γV ^ r * Real.log (W (x 0) : ℝ)) ∧
    (∀ r < circuits.length,
      ((circuits[r]!).1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ γV ^ r * Real.log (W (x 0) : ℝ)) := by
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  set γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV_lenR_pos : (0 : ℝ) < (V.length : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hV_len) hlog2_pos
  have hγ_ge_1 : 1 ≤ γV := by
    have hsupR : (2 : ℝ) ^ V.length < (3 : ℝ) ^ shortcutOnes V := by exact_mod_cast hV_sup
    have hl := Real.log_le_log (by positivity) hsupR.le
    rw [Real.log_pow, Real.log_pow] at hl
    exact (one_le_div hV_lenR_pos).mpr hl
  have hW_lt : ∀ r ≤ circuits.length,
      Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) ≤
        γV ^ r * Real.log (W (x 0) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp [circuitValleyOffset]
    | succ r ih =>
      have hr_lt : r < circuits.length := by omega
      have ih' := ih hr_lt.le
      have hne_r := hne (circuits[r]) (List.getElem_mem hr_lt)
      have hstep_r := circuitWord_step_slice circuits r hr_lt x hstep
      have hdesc_r : shortcutWordDrift U ≤
          (2 ^ U.length - 3 ^ shortcutOnes U) *
            x (circuitValleyOffset U V circuits r +
              ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length)) := by
        rw [← circuitValleyOffset_succ_add hr_lt]
        exact hdescent r hr_lt
      have hsing := single_circuit_valley_log_step U V (circuits[r]).1 (circuits[r]).2
        hne_r.1 hV_len hV_ones hU_sub hV_sup
        (fun k => x (circuitValleyOffset U V circuits r + k))
        (fun k hk => by
          rw [show circuitValleyOffset U V circuits r + (k + 1) =
            circuitValleyOffset U V circuits r + k + 1 by ring]
          exact hstep_r k hk)
        (by simpa [Nat.add_assoc] using hdesc_r)
      have hγ_nn : 0 ≤ γV := le_trans (by norm_num) hγ_ge_1
      have hstep_log : Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) ≤
          γV * Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) := by
        rw [circuitValleyOffset_succ_add hr_lt]
        exact hsing.2.2
      calc Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ)
          ≤ γV * Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) := hstep_log
        _ ≤ γV * (γV ^ r * Real.log (W (x 0) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih' hγ_nn
        _ = γV ^ (r + 1) * Real.log (W (x 0) : ℝ) := by
            rw [pow_succ]; ring
  have hlogW0_pos : 0 < Real.log (W (x 0) : ℝ) := by
    have h0_lt : 0 < circuits.length := hc_ne
    set p := circuits[0]
    have hne0 := hne p (List.getElem_mem h0_lt)
    have hstep0 := circuitWord_step_slice circuits 0 h0_lt x hstep
    have hdesc0 : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) *
          x (circuitValleyOffset U V circuits 0 + (p.1 * V.length + p.2 * U.length)) := by
      rw [← circuitValleyOffset_succ_add h0_lt]
      exact hdescent 0 h0_lt
    have hsing0 := single_circuit_valley_log_step U V p.1 p.2
      hne0.1 hV_len hV_ones hU_sub hV_sup
      (fun k => x (circuitValleyOffset U V circuits 0 + k))
      (fun k hk => by
        rw [show circuitValleyOffset U V circuits 0 + (k + 1) =
          circuitValleyOffset U V circuits 0 + k + 1 by ring]
        exact hstep0 k hk)
      (by simpa [Nat.add_assoc] using hdesc0)
    have hb_posR : (0 : ℝ) < (p.1 : ℝ) * (V.length : ℝ) * Real.log 2 := by
      have hp1 : (0 : ℝ) < (p.1 : ℝ) * (V.length : ℝ) :=
        mul_pos (by exact_mod_cast hne0.1) (by exact_mod_cast hV_len)
      exact mul_pos hp1 hlog2_pos
    have hlog_p : (p.1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) := by
      dsimp only [W]
      simpa [circuitValleyOffset] using hsing0.2.1
    exact lt_of_lt_of_le hb_posR hlog_p
  have hbr_bound : ∀ r < circuits.length,
      ((circuits[r]!).1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ γV ^ r * Real.log (W (x 0) : ℝ) := by
    intro r hr
    have hget : circuits[r]! = circuits[r] := by simp [hr]
    rw [hget]
    have hne_r := hne (circuits[r]) (List.getElem_mem hr)
    have hstep_r := circuitWord_step_slice circuits r hr x hstep
    have hdesc_r : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) *
          x (circuitValleyOffset U V circuits r +
            ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length)) := by
      rw [← circuitValleyOffset_succ_add hr]
      exact hdescent r hr
    have hsing := single_circuit_valley_log_step U V (circuits[r]).1 (circuits[r]).2
      hne_r.1 hV_len hV_ones hU_sub hV_sup
      (fun k => x (circuitValleyOffset U V circuits r + k))
      (fun k hk => by
        rw [show circuitValleyOffset U V circuits r + (k + 1) =
          circuitValleyOffset U V circuits r + k + 1 by ring]
        exact hstep_r k hk)
      (by simpa [Nat.add_assoc] using hdesc_r)
    exact le_trans hsing.2.1 (hW_lt r hr.le)
  exact ⟨hγ_ge_1, hlogW0_pos, hW_lt, hbr_bound⟩

theorem list_sum_map_eq_finset_sum {α : Type*} [Inhabited α] (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ r ∈ Finset.range l.length, f l[r]! := by
  induction l with
  | nil => simp
  | cons a as ih =>
    calc (List.map f (a :: as)).sum
        = f a + (as.map f).sum := rfl
      _ = (∑ r ∈ Finset.range as.length, f as[r]!) + f a := by rw [ih, add_comm]
      _ = ∑ r ∈ Finset.range (a :: as).length, f (a :: as)[r]! := by
          rw [List.length_cons, Finset.sum_range_succ']
          congr 1

theorem level0_circuitWord_shortcutOnes (circuits : List (ℕ × ℕ)) :
    shortcutOnes (circuitWord [false] [true] circuits) = (circuits.map Prod.fst).sum := by
  rw [circuitWord_shortcutOnes]
  congr 1
  induction circuits with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.map_cons, shortcutOnes, List.cons.injEq]
    exact ⟨by simp, ih⟩

/-- **Problem II Bridge — Non-Periodic Stopping-Time / Divergence Circuit Lower Bound:**
for **any** positive trajectory (`1 ≤ x 0`, no periodicity assumption) starting at `x 0` and
executing `w = circuitWord [false] [true] circuits` (`1 ≤ m := circuits.length`,
`∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`) without dropping below `x 0` (`∀ k ≤ w.length, x 0 ≤ x k`):
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (x 0 + 1)`.
Equivalently, any non-dropping trajectory of length `S` executes at least
`Ω(log (S / log₂ (x 0 + 1)))` `[1^b, 0^a]` circuits. -/
theorem nonperiodic_level0_stopping_time_circuit_lower_bound
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx0 : 1 ≤ x 0)
    (hstay : ∀ k ≤ (circuitWord [false] [true] circuits).length, x 0 ≤ x k)
    (hstep : ∀ k < (circuitWord [false] [true] circuits).length,
      IsCollatzStep (wordAt (circuitWord [false] [true] circuits) k) (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((x 0 + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  set A := shortcutOnes w
  have hpow_le := collatz_list_pow_le_succ_mul w (x 0) x (fun k hk => hstay k hk.le) hstep
  have hx_end : x 0 ≤ x w.length := hstay w.length le_rfl
  have h3x : 3 * x 0 + 1 ≤ 4 * x 0 := by omega
  have hpow_four : 2 ^ w.length * (x 0) ^ A * x 0 ≤ (4 * x 0) ^ A * x 0 := by
    have hmul_l : 2 ^ w.length * (x 0) ^ A * x 0 ≤ 2 ^ w.length * (x 0) ^ A * x w.length :=
      Nat.mul_le_mul_left _ hx_end
    have hmul_r : (3 * x 0 + 1) ^ A * x 0 ≤ (4 * x 0) ^ A * x 0 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3x A)
    exact le_trans hmul_l (le_trans hpow_le hmul_r)
  have h4x_eq : (4 * x 0) ^ A * x 0 = 2 ^ (2 * A) * ((x 0) ^ A * x 0) := by
    rw [Nat.mul_pow, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]; ring
  have hxpow_pos : 0 < (x 0) ^ A * x 0 := Nat.mul_pos (Nat.pow_pos hx0) hx0
  have h2_le : 2 ^ w.length ≤ 2 ^ (2 * A) := by
    rw [h4x_eq, Nat.mul_assoc] at hpow_four
    exact Nat.le_of_mul_le_mul_right hpow_four hxpow_pos
  have hw_le_2A : w.length ≤ 2 * A := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_le
  have hcas := circuit_valley_log_cascade [false] [true] circuits hc_ne (by decide)
    (by decide : 1 ≤ shortcutOnes [true]) (by decide) (by decide) hne x hstep
    (fun r _ => by simp [shortcutWordDrift])
  have hγ_ge_1 : 1 ≤ Real.log 3 / Real.log 2 := by simpa [shortcutOnes] using hcas.1
  have hlogW0_nn : 0 ≤ Real.log ((x 0 + 1 : ℕ) : ℝ) := by
    have h1 : 0 < Real.log ((((3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
        shortcutWordDrift [true] : ℕ) : ℝ)) := hcas.2.1
    have hW : ((3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
        shortcutWordDrift [true]) = x 0 + 1 := by
      simp [shortcutOnes, shortcutWordDrift]
    rw [hW] at h1
    exact h1.le
  have hsum_ones : (A : ℝ) * Real.log 2 ≤
      (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((x 0 + 1 : ℕ) : ℝ) := by
    have hA_sum : A = ∑ r ∈ Finset.range circuits.length, (circuits[r]!).1 := by
      dsimp only [A, w]
      rw [level0_circuitWord_shortcutOnes circuits, list_sum_map_eq_finset_sum]
    have hterm : ∀ r ∈ Finset.range circuits.length,
        ((circuits[r]!).1 : ℝ) * Real.log 2 ≤
          (Real.log 3 / Real.log 2) ^ (circuits.length - 1) * Real.log ((x 0 + 1 : ℕ) : ℝ) := by
      intro r hr
      have hr_lt : r < circuits.length := Finset.mem_range.mp hr
      have hbr := hcas.2.2.2 r hr_lt
      have hW : (3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
          shortcutWordDrift [true] = x 0 + 1 := by
        simp [shortcutOnes, shortcutWordDrift]
      have hr_le : r ≤ circuits.length - 1 := by omega
      have hpow_mono : (Real.log 3 / Real.log 2) ^ r ≤
          (Real.log 3 / Real.log 2) ^ (circuits.length - 1) :=
        pow_le_pow_right₀ hγ_ge_1 hr_le
      have hbr' : ((circuits[r]!).1 : ℝ) * Real.log 2 ≤
          (Real.log 3 / Real.log 2) ^ r * Real.log ((x 0 + 1 : ℕ) : ℝ) := by
        simpa [shortcutOnes, shortcutWordDrift, List.length_singleton, Nat.cast_one, mul_one] using hbr
      exact le_trans hbr' (mul_le_mul_of_nonneg_right hpow_mono hlogW0_nn)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul] at hsum_le
    have hsum_eq : (∑ r ∈ Finset.range circuits.length, ((circuits[r]!).1 : ℝ)) = (A : ℝ) := by
      calc (∑ r ∈ Finset.range circuits.length, ((circuits[r]!).1 : ℝ))
          = ((∑ r ∈ Finset.range circuits.length, (circuits[r]!).1 : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
        _ = (A : ℝ) := by rw [← hA_sum]
    rw [hsum_eq] at hsum_le
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw_leR : (w.length : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hw_le_2A
  calc (w.length : ℝ) * Real.log 2
      ≤ (2 * (A : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hw_leR hlog2_pos.le
    _ = 2 * ((A : ℝ) * Real.log 2) := by ring
    _ ≤ 2 * ((circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
          Real.log ((x 0 + 1 : ℕ) : ℝ)) := by linarith
    _ = 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
          Real.log ((x 0 + 1 : ℕ) : ℝ) := by ring

/-! ## 3. Rotation, Step Bounds & Unconditional Effective Brox (`brox2000`) -/

def rotateCircuits (j : ℕ) (circuits : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  circuits.drop j ++ circuits.take j

theorem rotateCircuits_length (j : ℕ) (circuits : List (ℕ × ℕ)) :
    (rotateCircuits j circuits).length = circuits.length := by
  simp only [rotateCircuits, List.length_append, List.length_drop, List.length_take]
  omega

theorem mem_rotateCircuits_iff {j : ℕ} {circuits : List (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ rotateCircuits j circuits ↔ c ∈ circuits := by
  unfold rotateCircuits
  constructor
  · intro hc
    rcases List.mem_append.mp hc with hd | ht
    · exact List.mem_of_mem_drop hd
    · exact List.mem_of_mem_take ht
  · intro hc
    have hsplit : circuits.take j ++ circuits.drop j = circuits := List.take_append_drop j circuits
    have hc' : c ∈ circuits.take j ++ circuits.drop j := by rwa [hsplit]
    rcases List.mem_append.mp hc' with ht | hd
    · exact List.mem_append.mpr (Or.inr ht)
    · exact List.mem_append.mpr (Or.inl hd)

private theorem circuitValleyOffset_eq_take_length (U V : List Bool) :
    ∀ (j : ℕ) (circuits : List (ℕ × ℕ)), j ≤ circuits.length →
      circuitValleyOffset U V circuits j = (circuitWord U V (circuits.take j)).length
  | 0, _, _ => by simp [circuitValleyOffset, circuitWord]
  | _ + 1, [], hj => by simp at hj
  | j + 1, (b, a) :: rest, hj => by
    simp only [List.length_cons] at hj
    have ih := circuitValleyOffset_eq_take_length U V j rest (by omega)
    simp only [circuitValleyOffset, List.take_succ_cons, circuitWord, List.length_append,
      repeatBlock_length, ih, Nat.add_assoc]

theorem rotateWordLeft_circuitValleyOffset (U V : List Bool)
    (j : ℕ) (circuits : List (ℕ × ℕ)) (hj : j ≤ circuits.length) :
    rotateWordLeft (circuitValleyOffset U V circuits j) (circuitWord U V circuits) =
      circuitWord U V (rotateCircuits j circuits) := by
  have hsplit : circuitWord U V circuits =
      circuitWord U V (circuits.take j) ++ circuitWord U V (circuits.drop j) := by
    rw [← circuitWord_append, List.take_append_drop]
  rw [circuitValleyOffset_eq_take_length U V j circuits hj]
  conv_lhs => rw [hsplit]
  rw [rotateWordLeft_length_append, ← circuitWord_append]
  rfl

private theorem isCollatzStep_le_two_mul {b : Bool} {u v : ℕ} (hu : 1 ≤ u)
    (hs : IsCollatzStep b u v) : v ≤ 2 * u := by
  unfold IsCollatzStep at hs
  cases b <;> simp at hs <;> omega

private theorem isCollatzStep_prev_le_two_mul {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : u ≤ 2 * v := by
  unfold IsCollatzStep at hs
  cases b <;> simp at hs <;> omega

theorem isCollatzStep_forward_pow {w : ℕ → Bool} {x : ℕ → ℕ}
    (hx_pos : ∀ k, 1 ≤ x k) (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ d k : ℕ, x (k + d) ≤ 2 ^ d * x k := by
  intro d
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    have h1 := isCollatzStep_le_two_mul (hx_pos (k + d)) (hstep (k + d))
    have h2 := ih k
    rw [← Nat.add_assoc, pow_succ]
    calc x (k + d + 1) ≤ 2 * x (k + d) := h1
      _ ≤ 2 * (2 ^ d * x k) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ d * 2 * x k := by ring

theorem isCollatzStep_backward_pow {w : ℕ → Bool} {x : ℕ → ℕ}
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ d k : ℕ, x k ≤ 2 ^ d * x (k + d) := by
  intro d
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    have h1 := ih k
    have h2 := isCollatzStep_prev_le_two_mul (hstep (k + d))
    rw [← Nat.add_assoc, pow_succ]
    calc x k ≤ 2 ^ d * x (k + d) := h1
      _ ≤ 2 ^ d * (2 * x (k + d + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ d * 2 * x (k + d + 1) := by ring


end CollatzAnalytic.RenormalizedBroxCascade
