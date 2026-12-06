/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BroxEffectiveStepBounds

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

/-- **Universal Level-`n` Stern–Brocot Renormalised Brox Cycle Cascade:**
for **any** lower Stern–Brocot convergent pair `(U, V)` (`1 ≤ |U|₁`, `1 ≤ |V|₁`, `3^|U|₁ < 2^|U|`,
`2^|V| < 3^|V|₁`, `d_U < 2^(|V|-1) * 3^|U|₁`), **any** two-logarithm measure `HasLogMeasure 2 3 C κ`
(`0 < C ≤ K`), and **any** positive `w.length`-periodic trajectory on `w = circuitWord U V circuits`
(`1 ≤ m := circuits.length`, `∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`, `3^|w|₁ < 2^|w|`):
with `W_cap := (3^|V|₁ - 2^|V|) * (2 ^ max |U| |V| * (K * w.length ^ (κ + 1))) + d_V`,
`γ_V := (|V|₁ * log 3) / (|V| * log 2)`, and `D_U := 2^|U| - 3^|U|₁`:
`w.length ≤ m * (γ_V^(m-1) * log W_cap / log 2 + |U| * (log D_U + γ_V^(m-1) * log W_cap) / (|U|₁ * log 3))`. -/
theorem renormalized_sternBrocot_brox_cycle_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord U V circuits) <
      2 ^ (circuitWord U V circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord U V circuits
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    let DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
    let W_cap := (3 ^ shortcutOnes V - 2 ^ V.length) *
      (2 ^ max U.length V.length * (K * w.length ^ (κ + 1))) + shortcutWordDrift V
    (w.length : ℝ) ≤
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3)) := by
  set w := circuitWord U V circuits
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hw_ones : 1 ≤ shortcutOnes w := by
    dsimp only [w]; rw [circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hne0 := hne p (by simp)
      have hpos_p : 1 ≤ p.1 * shortcutOnes V := Nat.mul_pos hne0.1 hV_ones
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  obtain ⟨r₀, hr₀_lt, _, h3xr₀_le⟩ := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3)
    (K := K) (κ := κ) (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio x hx_pos
    hx_per (fun k => isCollatzStep_to_genAffine (hstep k))
  have hxr₀_le : x r₀ ≤ K * w.length ^ (κ + 1) := by omega
  have hfloors := periodic_circuit_lowerSB_valley_floors U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt circuits hc_ne hne x hx_per hstep
  obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := circuit_cycle_exists_valley_le_mul_min U V circuits hc_ne
    hU_len hV_len hV_ones hU_sub hV_sup hne x hx_pos hx_per hstep (fun r hr => (hfloors r hr).2)
    r₀ hr₀_lt
  set off := circuitValleyOffset U V circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord U V c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset U V j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hx'_per : ∀ k, x' (k + w'.length) = x' k := fun k => by
    dsimp only [x']
    rw [hw'_len, ← Nat.add_assoc, hx_per]
  have hstep' : ∀ k, IsCollatzStep (wordAt w' (k % w'.length)) (x' k) (x' (k + 1)) := by
    intro k
    have hw_pos : 0 < w.length := Nat.lt_of_lt_of_le hw_ones (shortcutOnes_le_length w)
    have hmod_lt : k % w'.length < w.length := by rw [← hw'_len]; exact Nat.mod_lt k (by omega)
    have hwat : wordAt w' (k % w'.length) = wordAt w ((off + k) % w.length) := by
      calc wordAt w' (k % w'.length)
          = wordAt (rotateWordLeft off w) (k % w'.length) := by rw [hw'_eq]
        _ = wordAt w (((k % w'.length) + off) % w.length) := wordAt_rotateWordLeft off hmod_lt
        _ = wordAt w ((off + k) % w.length) := by
            rw [hw'_len, Nat.add_comm (k % w.length) off, Nat.add_mod_mod]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  set W_cap := (3 ^ shortcutOnes V - 2 ^ V.length) *
    (2 ^ max U.length V.length * (K * w.length ^ (κ + 1))) + shortcutWordDrift V
  have hW0_cap : (3 ^ shortcutOnes V - 2 ^ V.length) * x' 0 + shortcutWordDrift V ≤ W_cap := by
    dsimp only [x', W_cap]
    rw [Nat.add_zero]
    have hmul : x off ≤ 2 ^ max U.length V.length * (K * w.length ^ (κ + 1)) :=
      le_trans hj₀_le (Nat.mul_le_mul_left _ hxr₀_le)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul) _
  have hcas := multirun_circuit_cascade_aux U V hsb hU_ones hV_ones hU_sub hV_sup hdrift_lt
    c' hc'_ne hc'_pos x' hx'_per hstep' W_cap hW0_cap
  dsimp only at hcas
  rwa [hw'_len, hc'_len] at hcas

/-- **Level-2 Unconditional `{01, 011}^*` Renormalised Brox Cycle Exclusion (`γ₂ ≈ 1.05664`):**
every positive periodic Collatz cycle in `{[false, true], [false, true, true]}^*` violating the
Level-2 Renormalised Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem mech01_011_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false, true] [false, true, true] circuits) <
      2 ^ (circuitWord [false, true] [false, true, true] circuits).length)
    (hlt :
      let w := circuitWord [false, true] [false, true, true] circuits
      let γV := ((2 : ℝ) * Real.log 3) / ((3 : ℝ) * Real.log 2)
      let W_cap : ℕ := 1 * (8 * (15 * 10 ^ 55 * w.length ^ 15)) + 10
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (2 : ℝ) * (Real.log ((1 : ℕ) : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((1 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord [false, true] [false, true, true] circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord [false, true] [false, true, true] circuits)
          (k % (circuitWord [false, true] [false, true, true] circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hsb : IsLowerSternBrocotPair [false, true] [false, true, true] := .right (.left .base)
  have hspecs : shortcutOnes [false, true] = 1 ∧ shortcutOnes [false, true, true] = 2 ∧
      3 ^ 1 < 2 ^ ([false, true] : List Bool).length ∧
      2 ^ ([false, true, true] : List Bool).length < 3 ^ 2 ∧
      shortcutWordDrift [false, true] < 2 ^ (3 - 1) * 3 ^ 1 ∧
      shortcutWordDrift [false, true, true] = 10 ∧
      2 ^ ([false, true] : List Bool).length - 3 ^ 1 = 1 ∧
      3 ^ 2 - 2 ^ ([false, true, true] : List Bool).length = 1 ∧
      2 ^ max ([false, true] : List Bool).length ([false, true, true] : List Bool).length = 8 := by
    decide
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure [false, true] [false, true, true] hsb
    (by omega) (by omega) (by rw [hspecs.1]; exact hspecs.2.2.1)
    (by rw [hspecs.2.1]; exact hspecs.2.2.2.1) (by rw [hspecs.1]; exact hspecs.2.2.2.2.1)
    circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  have hlen2 : ([false, true] : List Bool).length = 2 := rfl
  have hlen3 : ([false, true, true] : List Bool).length = 3 := rfl
  rw [hspecs.1, hspecs.2.1, hspecs.2.2.2.2.2.1, hspecs.2.2.2.2.2.2.1,
    hspecs.2.2.2.2.2.2.2.1, hspecs.2.2.2.2.2.2.2.2, hlen2, hlen3] at hbd
  norm_num at hbd hlt
  linarith

/-- **Level-3 Unconditional `{c27List, c19List}^*` Renormalised Brox Cycle Exclusion (`γ₃ ≈ 1.00103`):**
every positive periodic Collatz cycle in `{c27List, c19List}^*` violating the Level-3 Renormalised
Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem c27_c19_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord c27List c19List circuits) <
      2 ^ (circuitWord c27List c19List circuits).length)
    (hlt :
      let w := circuitWord c27List c19List circuits
      let γV := ((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)
      let DU : ℕ := 2 ^ 27 - 3 ^ 17
      let W_cap : ℕ := (3 ^ 12 - 2 ^ 19) *
        (2 ^ 27 * (15 * 10 ^ 55 * w.length ^ 15)) + shortcutWordDrift c19List
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord c27List c19List circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord c27List c19List circuits)
          (k % (circuitWord c27List c19List circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hs := c27_c19_list_specs
  have hsb : IsLowerSternBrocotPair c27List c19List := cf_tower_levels_sternBrocot_witnesses.2.1
  have h19_sup : 2 ^ c19List.length < 3 ^ shortcutOnes c19List := by
    rw [hs.2.2.1, hs.2.2.2.1]; decide
  have hdrift_lt : shortcutWordDrift c27List < 2 ^ (c19List.length - 1) * 3 ^ shortcutOnes c27List := by
    rw [hs.2.1, hs.2.2.1]
    have h1 := hs.2.2.2.2.2.2.2
    omega
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c27List c19List hsb
    (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1) h19_sup hdrift_lt
    circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1] at hbd
  simp only [show max 27 19 = 27 by decide, show 14 + 1 = 15 by decide, Nat.cast_ofNat] at hbd
  linarith

/-- **Level-4 Unconditional `{c485List, c84List}^*` Renormalised Brox Cycle Exclusion (`γ₄ ≈ 1.000036`):**
every positive periodic Collatz cycle in `{c485List, c84List}^*` violating the Level-4 Renormalised
Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem c485_c84_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord c485List c84List circuits) <
      2 ^ (circuitWord c485List c84List circuits).length)
    (hlt :
      let w := circuitWord c485List c84List circuits
      let γV := ((53 : ℝ) * Real.log 3) / ((84 : ℝ) * Real.log 2)
      let DU : ℕ := 2 ^ 485 - 3 ^ 306
      let W_cap : ℕ := (3 ^ 53 - 2 ^ 84) *
        (2 ^ 485 * (15 * 10 ^ 55 * w.length ^ 15)) + shortcutWordDrift c84List
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (485 : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((306 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord c485List c84List circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord c485List c84List circuits)
          (k % (circuitWord c485List c84List circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hs := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
  have h84_ones : shortcutOnes c84List = 53 := (fastOnesDrift_fst c84List).symm.trans hs.2.2.2.1
  have h485_dr : shortcutWordDrift c485List = (fastOnesDrift c485List).2 :=
    (fastOnesDrift_snd c485List).symm
  have hsb : IsLowerSternBrocotPair c485List c84List := cf_tower_levels_sternBrocot_witnesses.2.2
  have hdrift_lt : shortcutWordDrift c485List <
      2 ^ (c84List.length - 1) * 3 ^ shortcutOnes c485List := by
    rw [hs.2.2.1, show 84 - 1 = 83 by decide, h485_ones, h485_dr]
    have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hs.2.2.2.2.1
    have h92_pos : 0 < 2 ^ 92 * (2 ^ 485 - 3 ^ 306) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hD_pos
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left h92_pos) hs.2.2.2.2.2.2.2.2
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c485List c84List hsb
    (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
    (by rw [hs.1, h485_ones]; exact hs.2.2.2.2.1)
    (by rw [hs.2.2.1, h84_ones]; exact hs.2.2.2.2.2.1)
    hdrift_lt circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  rw [hs.1, h485_ones, hs.2.2.1, h84_ones] at hbd
  simp only [show max 485 84 = 485 by decide, show 14 + 1 = 15 by decide, Nat.cast_ofNat] at hbd
  linarith

private lemma mul_pow_split (k b m n s : ℕ) (h : m + n = s) :
    k * b ^ s = (k * b ^ m) * b ^ n := by
  subst h
  rw [Nat.pow_add, Nat.mul_assoc]

private lemma le_three_mul (n : ℕ) : n ≤ 3 * n := by omega

private lemma two_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  simpa only [pow_one] using this

private lemma two_pow_mul_eq (a b c : ℕ) (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by
  subst h
  rw [← Nat.pow_add]

private lemma two_pow_add_one_le (n : ℕ) : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
  rw [Nat.pow_succ, mul_two]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _

private lemma two_pow_double_lt (n m : ℕ) (h : n + 1 < m) : 2 ^ n + 2 ^ n < 2 ^ m := by
  rw [← two_mul, ← Nat.pow_succ']
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) h

private lemma two_pow_sq (n m : ℕ) (h : n * 2 = m) : (2 ^ n) ^ 2 = 2 ^ m := by
  subst h
  rw [← Nat.pow_mul]

private lemma nat_sq_lt_two_pow_double (a n m : ℕ) (h : a < 2 ^ n) (hm : n * 2 < m) :
    a ^ 2 < 2 ^ m :=
  lt_trans (lt_of_lt_of_eq (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    (two_pow_sq n (n * 2) rfl)) (two_pow_lt_two_pow hm)

private lemma pow2_mul20_eq (n m : ℕ) (h : n + 19 = m) :
    2 ^ n * 2 ^ 20 = 2 * 2 ^ m := by
  subst h
  have h20 : 2 ^ 20 = 2 ^ 19 * 2 := by decide
  rw [h20, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]

private lemma real_log_two_pow (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

private theorem level0_nonvacuity_witness_aux :
    (let c0 : List (ℕ × ℕ) := [(630, 370)]
     let w0 := circuitWord [false] [true] c0
     w0.length = 1000 ∧ shortcutOnes w0 = 630 ∧ 2 ^ 27 < cycleDen w0 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w0.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w0 (k % w0.length)) (x k) (x (k + 1))) → False) := by
  set c0 : List (ℕ × ℕ) := [(630, 370)]
  set w0 := circuitWord [false] [true] c0
  have hw0_len : w0.length = 1000 := by
    dsimp only [w0, c0]; rw [circuitWord_length]; decide
  have hw0_ones : shortcutOnes w0 = 630 := by
    dsimp only [w0, c0]; rw [level0_circuitWord_shortcutOnes]; decide
  have hpow0 : 3 ^ 630 < 2 ^ 1000 ∧ 2 ^ 27 < 2 ^ 1000 - 3 ^ 630 := by
    have h21 : 3 ^ 21 * 4 < 5 * 2 ^ 33 := by decide
    have hcub : 64 * 3 ^ 63 < 125 * 2 ^ 99 := by
      have h1 := Nat.pow_lt_pow_left h21 (by decide : 3 ≠ 0)
      have hl : (3 ^ 21 * 4) ^ 3 = 64 * 3 ^ 63 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm _ 64]
      have hr : (5 * 2 ^ 33) ^ 3 = 125 * 2 ^ 99 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hl, hr] at h1
      exact h1
    have h63_sharp : 128 * 3 ^ 63 < 125 * 2 ^ 100 := by
      have h2 := Nat.mul_lt_mul_of_pos_left hcub (by decide : 0 < 2)
      have hl : 2 * (64 * 3 ^ 63) = 128 * 3 ^ 63 := by ring
      have hr : 2 * (125 * 2 ^ 99) = 125 * 2 ^ 100 := by
        rw [mul_left_comm, ← Nat.pow_succ']
      rw [hl, hr] at h2
      exact h2
    have h63 : 3 ^ 63 < 2 ^ 100 := by
      have h1 : 125 * 3 ^ 63 < 128 * 3 ^ 63 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      have h2 := lt_trans h1 h63_sharp
      exact Nat.lt_of_mul_lt_mul_left h2
    have h567 : 3 ^ 567 < 2 ^ 900 := by
      have h1 := Nat.pow_lt_pow_left h63 (by decide : 9 ≠ 0)
      rw [show (567 : ℕ) = 63 * 9 by rfl, show (900 : ℕ) = 100 * 9 by rfl, Nat.pow_mul, Nat.pow_mul]
      exact h1
    have h630_sharp : 128 * 3 ^ 630 < 125 * 2 ^ 1000 := by
      have h1 := Nat.mul_lt_mul'' h63_sharp h567
      rw [mul_pow_split 128 3 63 567 630 rfl, mul_pow_split 125 2 100 900 1000 rfl]
      exact h1
    have h630 : 3 ^ 630 < 2 ^ 1000 := by
      have h1 : 125 * 3 ^ 630 < 128 * 3 ^ 630 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h630_sharp)
    have hgap : 2 ^ 27 < 2 ^ 1000 - 3 ^ 630 := by
      have h27 : 128 * 2 ^ 27 < 3 * 2 ^ 1000 := by
        have h34 : 128 * 2 ^ 27 = 2 ^ 34 := by
          rw [show (128 : ℕ) = 2 ^ 7 by rfl, ← Nat.pow_add]
        have hlt : 2 ^ 34 < 2 ^ 1000 := two_pow_lt_two_pow (a := 34) (b := 1000) (by decide)
        have hmul : 2 ^ 1000 ≤ 3 * 2 ^ 1000 := le_three_mul (2 ^ 1000)
        rw [h34]
        exact lt_of_lt_of_le hlt hmul
      have hsum : 128 * (3 ^ 630 + 2 ^ 27) < 128 * 2 ^ 1000 := by
        calc 128 * (3 ^ 630 + 2 ^ 27)
            = 128 * 3 ^ 630 + 128 * 2 ^ 27 := mul_add 128 (3 ^ 630) (2 ^ 27)
          _ < 125 * 2 ^ 1000 + 3 * 2 ^ 1000 := Nat.add_lt_add h630_sharp h27
          _ = 128 * 2 ^ 1000 := by rw [← add_mul]
      have hlt := Nat.lt_of_mul_lt_mul_left hsum
      exact Nat.lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hlt)
    exact ⟨h630, hgap⟩
  have hden0 : 2 ^ 27 < cycleDen w0 := by
    unfold cycleDen; rw [hw0_len, hw0_ones]; exact hpow0.2
  refine ⟨hw0_len, hw0_ones, hden0, ?_⟩
  intro x hx_per hstep
  have hbd := effective_brox_level0_cycle_bound c0 (by decide)
    (fun c hc => by simp only [c0, List.mem_singleton] at hc; subst hc; decide)
    (by rw [hw0_len, hw0_ones]; exact hpow0.1) x hx_per hstep
  dsimp only at hbd
  rw [hw0_len] at hbd
  simp only [c0, List.length_singleton, Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at hbd
  have h10_54 : 10 ^ 54 < 2 ^ 180 := by
    have h1 := Nat.pow_lt_pow_left (by decide : 10 ^ 3 < 2 ^ 10) (by decide : 18 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    exact h1
  have h1000_15 : 1000 ^ 15 < 2 ^ 150 := by
    have h1 := Nat.pow_lt_pow_left (by decide : 1000 < 2 ^ 10) (by decide : 15 ≠ 0)
    rw [← Nat.pow_mul] at h1
    exact h1
  have h50 : 50 * 10 ^ 54 < 2 ^ 186 := by
    have h1 := Nat.mul_lt_mul_of_pos_left h10_54 (by decide : 0 < 50)
    have h2 : 50 * 2 ^ 180 < 64 * 2 ^ 180 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    have h3 : 64 * 2 ^ 180 = 2 ^ 186 := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← Nat.pow_add]
    exact h3 ▸ lt_trans h1 h2
  have hprod : 5 * 10 ^ 55 * 1000 ^ 15 < 2 ^ 336 := by
    have heq : 5 * 10 ^ 55 * 1000 ^ 15 = (50 * 10 ^ 54) * 1000 ^ 15 := by
      rw [show (55 : ℕ) = 1 + 54 by rfl, Nat.pow_add, pow_one, ← mul_assoc 5 10 (10 ^ 54),
        show (5 * 10 : ℕ) = 50 by rfl]
    have h2 := Nat.mul_lt_mul'' h50 h1000_15
    rw [heq]
    exact lt_of_lt_of_eq h2 (two_pow_mul_eq 186 150 336 rfl)
  have hbase : 5 * 10 ^ 55 * 1000 ^ 15 + 1 < 2 ^ 337 :=
    lt_of_lt_of_le (Nat.add_lt_add_right hprod 1) (two_pow_add_one_le 336)
  have hpow_nat : (5 * 10 ^ 55 * 1000 ^ 15 + 1) ^ 2 < 2 ^ 1000 :=
    nat_sq_lt_two_pow_double (5 * 10 ^ 55 * 1000 ^ 15 + 1) 337 1000 hbase (by decide)
  have hl := Real.log_lt_log (Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos _))) (Nat.cast_lt.mpr hpow_nat)
  rw [Nat.cast_pow, Real.log_pow, real_log_two_pow 1000] at hl
  have h2R : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h1000R : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  rw [h2R, h1000R] at hl
  rw [h1000R] at hbd
  change 2 * Real.log ((5 * 10 ^ 55 * 1000 ^ 15 + 1 : ℕ) : ℝ) < 1000 * Real.log 2 at hl
  linarith

private theorem level3_nonvacuity_witness_aux :
    (let c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
     let w3 := circuitWord c27List c19List c3
     w3.length = 2198 ∧ shortcutOnes w3 = 1384 ∧ 2 ^ 27 < cycleDen w3 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w3.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w3 (k % w3.length)) (x k) (x (k + 1))) → False) := by
  set c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
  set w3 := circuitWord c27List c19List c3
  have hs := c27_c19_list_specs
  have hw3_len : w3.length = 2198 := by
    dsimp only [w3, c3]; rw [circuitWord_length, hs.1, hs.2.2.1]; decide
  have hw3_ones : shortcutOnes w3 = 1384 := by
    dsimp only [w3, c3]; rw [circuitWord_shortcutOnes, hs.2.1, hs.2.2.2.1]; decide
  have hpow3 : 3 ^ 1384 < 2 ^ 2198 ∧ 2 ^ 27 < 2 ^ 2198 - 3 ^ 1384 := by
    have h3_17_33 : 3 ^ 17 * 33 < 2 ^ 32 := by decide
    have h33_23 : 2 * 32 ^ 23 < 33 ^ 23 := by decide
    have h23 : 2 * (3 ^ 17) ^ 23 < 2 ^ (23 * 27) := by
      have h1 : 2 * 32 ^ 23 * (3 ^ 17) ^ 23 < 33 ^ 23 * (3 ^ 17) ^ 23 :=
        Nat.mul_lt_mul_of_pos_right h33_23 (by positivity)
      have h2 : (3 ^ 17 * 33) ^ 23 < (2 ^ 32) ^ 23 := Nat.pow_lt_pow_left h3_17_33 (by decide)
      have hl1 : 2 * 32 ^ 23 * (3 ^ 17) ^ 23 = (2 * (3 ^ 17) ^ 23) * (2 ^ 5) ^ 23 := by
        rw [show (32 : ℕ) = 2 ^ 5 by rfl]; ring
      have hr1 : 33 ^ 23 * (3 ^ 17) ^ 23 = (3 ^ 17 * 33) ^ 23 := by
        rw [Nat.mul_pow, mul_comm]
      have hr2 : (2 ^ 32) ^ 23 = (2 ^ (23 * 27)) * (2 ^ 5) ^ 23 := by
        have h5 : (2 ^ 32) ^ 23 = (2 ^ 27 * 2 ^ 5) ^ 23 := by
          rw [← Nat.pow_add]
        rw [h5, Nat.mul_pow, ← Nat.pow_mul, mul_comm 27 23]
      rw [hl1, hr1] at h1
      rw [hr2] at h2
      exact Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2)
    have h17 : (3 ^ 17) ^ 17 < 2 ^ (17 * 27) := by
      have h1 := Nat.pow_lt_pow_left hs.2.2.2.2.1 (by decide : 17 ≠ 0)
      have h2 : (2 ^ 27) ^ 17 = 2 ^ (17 * 27) := by rw [← Nat.pow_mul, mul_comm 27 17]
      exact lt_of_lt_of_eq h1 h2
    have h680 : 2 * 3 ^ 680 < 2 ^ 1080 := by
      have h1 := Nat.mul_lt_mul'' h23 h17
      have hl : 2 * 3 ^ 680 = (2 * (3 ^ 17) ^ 23) * (3 ^ 17) ^ 17 := by
        rw [mul_assoc (2 : ℕ) ((3 ^ 17) ^ 23) ((3 ^ 17) ^ 17), ← pow_add,
          show (23 + 17 : ℕ) = 40 by rfl, ← Nat.pow_mul, show (17 * 40 : ℕ) = 680 by rfl]
      have hr : 2 ^ 1080 = 2 ^ (23 * 27) * 2 ^ (17 * 27) := by
        rw [← Nat.pow_add]
      rw [hl, hr]
      exact h1
    have h12 : 3 ^ 12 < 2 ^ 20 := by decide
    have h692 : 3 ^ 692 < 2 ^ 1099 := by
      have h1 := Nat.mul_lt_mul'' h680 h12
      rw [← mul_pow_split 2 3 680 12 692 rfl, pow2_mul20_eq 1080 1099 rfl] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have h1384 : 3 ^ 1384 < 2 ^ 2198 := by
      have h1 := Nat.pow_lt_pow_left h692 (by decide : 2 ≠ 0)
      have hl : 3 ^ 1384 = (3 ^ 692) ^ 2 := by rw [← Nat.pow_mul]
      have hr : 2 ^ 2198 = (2 ^ 1099) ^ 2 := by rw [← Nat.pow_mul]
      rw [hl, hr]
      exact h1
    have hgap : 2 ^ 27 < 2 ^ 2198 - 3 ^ 1384 := by
      have h1099 : 2 ≤ 2 ^ 1099 := two_le_two_pow 1099 (by decide)
      have h27 : 2 ^ 27 < 2 ^ 1099 := two_pow_lt_two_pow (a := 27) (b := 1099) (by decide)
      set k := 2 ^ 1099 - 1
      have hk1 : k + 1 = 2 ^ 1099 := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) h1099)
      have hk_pos : 1 ≤ k := by omega
      have hle : 3 ^ 692 ≤ k := by omega
      have hsq : (3 ^ 692) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
      have h3eq : 3 ^ 1384 = (3 ^ 692) ^ 2 := by rw [← Nat.pow_mul]
      have h2198 : 2 ^ 2198 = (k + 1) ^ 2 := by rw [hk1, ← Nat.pow_mul]
      have hquad : k ^ 2 + (k + 1) < (k + 1) ^ 2 := by
        rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]
        omega
      omega
    exact ⟨h1384, hgap⟩
  have hden3 : 2 ^ 27 < cycleDen w3 := by
    unfold cycleDen; rw [hw3_len, hw3_ones]; exact hpow3.2
  refine ⟨hw3_len, hw3_ones, hden3, ?_⟩
  have hlt3 :
      (c3.length : ℝ) *
        ((((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)) ^ (c3.length - 1) *
            Real.log (((3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * w3.length ^ 15)) +
              shortcutWordDrift c19List : ℕ) : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) +
            (((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)) ^ (c3.length - 1) *
              Real.log (((3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * w3.length ^ 15)) +
                shortcutWordDrift c19List : ℕ) : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < (w3.length : ℝ) := by
    rw [hw3_len]
    simp only [c3, List.length_cons, List.length_nil, Nat.add_one_sub_one, pow_one]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_lb : (0.692 : ℝ) < Real.log 2 := by
      have hexp2 : (Real.exp 1) ^ 9 < (2 : ℝ) ^ 13 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        have h3 : (2.7182818286 : ℝ) ^ 9 < (2 : ℝ) ^ 13 := by norm_num
        exact lt_trans h2 h3
      have h13 : 9 < 13 * Real.log 2 := by
        have hl := Real.log_lt_log (by positivity) hexp2
        rw [Real.log_pow, Real.log_exp, Real.log_pow] at hl
        simpa using hl
      linarith
    have hdiff_log : 12 * Real.log 3 - 19 * Real.log 2 ≤ (7153 : ℝ) / 524288 := by
      have hpos : (0 : ℝ) < (531441 : ℝ) / 524288 := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have h12 : Real.log ((531441 : ℝ) / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (531441 : ℝ) = 3 ^ 12 by norm_num,
          show (524288 : ℝ) = 2 ^ 19 by norm_num,
          Real.log_pow, Real.log_pow]
        ring
      linarith
    set γ := ((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)
    have hγ_ub : γ < 1.002 := by
      have hden_pos : (0 : ℝ) < 19 * Real.log 2 := mul_pos (by norm_num) hlog2_pos
      have h1 : γ - 1 = (12 * Real.log 3 - 19 * Real.log 2) / (19 * Real.log 2) := by
        dsimp only [γ]; field_simp [hden_pos.ne']
      have hstep1 : (7153 : ℝ) / 524288 < (0.002 : ℝ) * (19 * 0.692) := by norm_num
      have hstep2 : (0.002 : ℝ) * (19 * 0.692) < (0.002 : ℝ) * (19 * Real.log 2) := by linarith
      have hnum_le : 12 * Real.log 3 - 19 * Real.log 2 < (0.002 : ℝ) * (19 * Real.log 2) :=
        lt_of_le_of_lt hdiff_log (lt_trans hstep1 hstep2)
      have h2 : γ - 1 < 0.002 := h1 ▸ (div_lt_iff₀ hden_pos).mpr hnum_le
      linarith
    have hlog3_gt : 3 * Real.log 2 < 2 * Real.log 3 := by
      have hl := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
      rw [Real.log_pow, Real.log_pow] at hl
      exact hl
    have hdc19 : shortcutWordDrift c19List < 2 ^ 30 := by
      rw [← fastOnesDrift_snd c19List]
      decide
    set Wcap3 : ℕ := (3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15)) +
      shortcutWordDrift c19List
    have h10_54' : 10 ^ 54 < 2 ^ 180 := by
      have h1 := Nat.pow_lt_pow_left (by decide : 10 ^ 3 < 2 ^ 10) (by decide : 18 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      exact h1
    have h150' : 15 * 10 ^ 55 < 2 ^ 188 := by
      have heq : 15 * 10 ^ 55 = 150 * 10 ^ 54 := by
        rw [show (55 : ℕ) = 1 + 54 by rfl, Nat.pow_add, ← mul_assoc]; rfl
      have h1 := Nat.mul_lt_mul_of_pos_left h10_54' (by decide : 0 < 150)
      have h2 : 150 * 2 ^ 180 < 256 * 2 ^ 180 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      have h3 : 256 * 2 ^ 180 = 2 ^ 188 := by
        rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_add]
      rw [heq]
      exact h3 ▸ lt_trans h1 h2
    have h2198_15 : 2198 ^ 15 < 2 ^ 180 := by
      have h1 := Nat.pow_lt_pow_left (by decide : 2198 < 2 ^ 12) (by decide : 15 ≠ 0)
      rwa [← Nat.pow_mul] at h1
    have h312 : 3 ^ 12 - 2 ^ 19 < 2 ^ 13 := by decide
    have hWcap_lt : Wcap3 < 2 ^ 412 := by
      have hprod1 : 15 * 10 ^ 55 * 2198 ^ 15 < 2 ^ 368 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul'' h150' h2198_15) (two_pow_mul_eq 188 180 368 rfl)
      have hprod2 : 2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15) < 2 ^ 395 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hprod1 (by decide)) (two_pow_mul_eq 27 368 395 rfl)
      have hprod3 : (3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15)) < 2 ^ 408 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul'' h312 hprod2) (two_pow_mul_eq 13 395 408 rfl)
      have h230 : 2 ^ 30 < 2 ^ 408 := two_pow_lt_two_pow (a := 30) (b := 408) (by decide)
      have h2408 : 2 ^ 408 + 2 ^ 408 < 2 ^ 412 := two_pow_double_lt 408 412 (by decide)
      exact lt_trans (Nat.add_lt_add hprod3 (lt_trans hdc19 h230)) h2408
    have hWcap_pos : 0 < Wcap3 := by
      dsimp only [Wcap3]
      have h531 : 0 < 3 ^ 12 - 2 ^ 19 := by decide
      have h2198_pos : 0 < 2198 ^ 15 := Nat.pow_pos (by decide)
      have h10_pos : 0 < 10 ^ 55 := Nat.pow_pos (by decide)
      have h15_pos : 0 < 15 * 10 ^ 55 * 2198 ^ 15 :=
        Nat.mul_pos (Nat.mul_pos (by decide) h10_pos) h2198_pos
      have h27_pos : 0 < 2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) h15_pos
      exact Nat.add_pos_left (Nat.mul_pos h531 h27_pos) _
    have hWcap_log : Real.log (Wcap3 : ℝ) < 412 * Real.log 2 := by
      have hpos : (0 : ℝ) < (Wcap3 : ℝ) := Nat.cast_pos.mpr hWcap_pos
      have hl := Real.log_lt_log hpos (Nat.cast_lt.mpr hWcap_lt)
      rw [real_log_two_pow 412, show ((412 : ℕ) : ℝ) = 412 by norm_num] at hl
      exact hl
    have hDU_lt : 2 ^ 27 - 3 ^ 17 < 2 ^ 23 := by decide
    have hDU_log : Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) < 23 * Real.log 2 := by
      have hltR : ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) < (2 : ℝ) ^ 23 := by exact_mod_cast hDU_lt
      have hl := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow] at hl
    have hWcap_log_nn : 0 ≤ Real.log (Wcap3 : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hWcap_pos)
    have hmul_W : γ * Real.log (Wcap3 : ℝ) < (1.002 : ℝ) * (412 * Real.log 2) :=
      mul_lt_mul' hγ_ub.le hWcap_log hWcap_log_nn (by norm_num)
    have hmul_W2 : γ * Real.log (Wcap3 : ℝ) < 413 * Real.log 2 :=
      lt_trans hmul_W (by linarith : (1.002 : ℝ) * (412 * Real.log 2) < 413 * Real.log 2)
    have hterm1 : γ * Real.log (Wcap3 : ℝ) / Real.log 2 < 413 :=
      (div_lt_iff₀ hlog2_pos).mpr hmul_W2
    have hterm2 : (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) +
        γ * Real.log (Wcap3 : ℝ)) / ((17 : ℝ) * Real.log 3) < 462 := by
      have hden : (0 : ℝ) < (17 : ℝ) * Real.log 3 := by positivity
      refine (div_lt_iff₀ hden).mpr ?_
      have hsum_log : Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ) <
          436 * Real.log 2 := by
        linarith
      have h27 : (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) <
          (27 : ℝ) * (436 * Real.log 2) := mul_lt_mul_of_pos_left hsum_log (by norm_num)
      linarith
    have hcomb : ((2 : ℕ) : ℝ) *
        (γ * Real.log (Wcap3 : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < ((2198 : ℕ) : ℝ) := by
      have hsum : γ * Real.log (Wcap3 : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) /
            ((17 : ℝ) * Real.log 3) < 413 + 462 := add_lt_add hterm1 hterm2
      have h2mul : ((2 : ℕ) : ℝ) * (413 + 462) < ((2198 : ℕ) : ℝ) := by norm_num
      exact lt_trans (mul_lt_mul_of_pos_left hsum (by positivity)) h2mul
    exact hcomb
  exact c27_c19_renormalized_brox_no_cycle c3 (by decide)
    (fun c hc => by simp only [c3, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> decide)
    (by rw [hw3_len, hw3_ones]; exact hpow3.1) hlt3

/-- **Non-Vacuity Witnesses (`> 2^27`, zero `native_decide`):**
exhibits explicit infinite-regime exclusions at both Level 0 (`S = 1000, A = 630, m = 1`) and
Level 3 `{c27List, c19List}^*` (`S = 2198, A = 1384, m = 2`), verifying `2^27 < cycleDen w`
and strict cycle exclusion for both witnesses. -/
theorem renormalized_brox_nonvacuity_witness :
    (let c0 : List (ℕ × ℕ) := [(630, 370)]
     let w0 := circuitWord [false] [true] c0
     w0.length = 1000 ∧ shortcutOnes w0 = 630 ∧ 2 ^ 27 < cycleDen w0 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w0.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w0 (k % w0.length)) (x k) (x (k + 1))) → False) ∧
    (let c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
     let w3 := circuitWord c27List c19List c3
     w3.length = 2198 ∧ shortcutOnes w3 = 1384 ∧ 2 ^ 27 < cycleDen w3 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w3.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w3 (k % w3.length)) (x k) (x (k + 1))) → False) :=
  ⟨level0_nonvacuity_witness_aux, level3_nonvacuity_witness_aux⟩



