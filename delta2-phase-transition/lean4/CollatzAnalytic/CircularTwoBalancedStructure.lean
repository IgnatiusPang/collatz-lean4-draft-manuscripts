/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.MyhillDeltaTwoStructure
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.SturmianDiscrepancyCycles

/-!
# Circular `Δ(w) ≤ 2` Structure, Pure Pigeonhole Spread-4 Clamp & `{10, 110, 1110}^*` Parsing

Establishes the Route 1 structural results connecting strict spread `< 4` (`x_max < 4 * x_min`),
global circular Myhill balance discrepancy `Δ(w) ≤ 2`, and `{10, 110, 1110}^*` block structure:

1. **Pure Pigeonhole Primitive-Cycle Clamp (`primitive_cycle_odd_count_le`,
   `primitive_strict_spread_four_forces_global_delta_le_two`):**
   Eliminates all external verification bounds (`2^71`, etc.) from the spread-4 → `Δ ≤ 2` bridge:
   every primitive positive periodic Collatz trajectory with `x_max < 4 * x_min` satisfies
   `2 * |w|₁ ≤ 3 * x_min + 1`, forcing `spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + 2`
   for **every** window length `k ≤ |w|` and all offsets `r₁, r₂`.
2. **Three-Letter `{10, 110, 1110}^*` Parsing & `{110, 1110}^*` Exclusion
   (`strict_spread_four_parses_three_letter`, `no_cycle_in_110_1110_subshift`):**
   Every strict-spread-`< 4` circular word rotates into `{10, 110, 1110}^*`, while `{110, 1110}^*`
   admits zero positive periodic trajectories (`2^S < 3^A`).
3. **Circular `Δ(w) ≤ 2` Coexistence Obstruction (`delta_le_two_forbids_1110111_and_0101010`,
   `delta_le_two_forbids_double1110_and_triple10`):**
   No `Δ(w) ≤ 2` circular word can contain both `1110111` (weight `6` in length `7`) and
   `0101010` (weight `3` in length `7`), splitting `{10, 110, 1110}^*` orbits into two disjoint
   forbidden-factor classes.
-/

namespace CollatzAnalytic.CircularTwoBalancedStructure

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzAnalytic.MyhillDeltaTwoStructure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds

/-! ## 1. Pure Pigeonhole Primitive-Cycle Bound & Unconditional Spread-4 Clamp -/

private theorem bitAt_eq_wordAt_mod {w : List Bool} (hw : 1 ≤ w.length) (r : ℕ) :
    bitAt w r = wordAt w (r % w.length) := by
  unfold bitAt
  have hlen : 0 < (rotateWordLeft r w).length := by
    rw [rotateWordLeft_length]; omega
  cases hrot : rotateWordLeft r w with
  | nil => rw [hrot] at hlen; simp at hlen
  | cons b bs =>
    have hw0 : wordAt (rotateWordLeft r w) 0 = b := by rw [hrot]; rfl
    have hwa := wordAt_rotateWordLeft r (w := w) (i := 0) (by omega)
    rw [Nat.zero_add] at hwa
    simpa [List.headD, ← hwa] using hw0.symm

private theorem bitAt_add_len (w : List Bool) (k : ℕ) :
    bitAt w (k + w.length) = bitAt w k := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    simp [bitAt]
  · rw [bitAt_eq_wordAt_mod (by omega), bitAt_eq_wordAt_mod (by omega), Nat.add_mod_right]

private theorem spanWeight_bitAt_le_shortcutOnes {w : List Bool} (hw : 1 ≤ w.length)
    {k : ℕ} (hk : k ≤ w.length) (r : ℕ) :
    spanWeight (bitAt w) k r ≤ shortcutOnes w := by
  rw [← onesTotal_eq_shortcutOnes]
  unfold spanWeight onesTotal
  let f : ℕ → ℕ := fun i => (r + i) % w.length
  have hinj : Set.InjOn f ↑((Finset.range k).filter (fun i => bitAt w (r + i) = true)) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    have h1 : w.length * ((r + i) / w.length) + (r + i) % w.length = r + i :=
      Nat.div_add_mod (r + i) w.length
    have h2 : w.length * ((r + j) / w.length) + (r + j) % w.length = r + j :=
      Nat.div_add_mod (r + j) w.length
    have hij' : (r + i) % w.length = (r + j) % w.length := hij
    have hdiff : (r + i) / w.length = (r + j) / w.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (r + i) / w.length + 1 ≤ (r + j) / w.length := hlt
        nlinarith [hi.1, hj.1]
      · have hle : (r + j) / w.length + 1 ≤ (r + i) / w.length := hgt
        nlinarith [hi.1, hj.1]
    nlinarith
  have hsub :
      ((Finset.range k).filter (fun i => bitAt w (r + i) = true)).image f ⊆
        (Finset.range w.length).filter (fun m => wordAt w m = true) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [← bitAt_eq_wordAt_mod hw (r + i)]
    exact hi.2
  calc
    ((Finset.range k).filter (fun i => bitAt w (r + i) = true)).card
        = (((Finset.range k).filter (fun i => bitAt w (r + i) = true)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range w.length).filter (fun m => wordAt w m = true)).card :=
          Finset.card_le_card hsub

/-- **Elementary Pigeonhole Odd-Count Bound on Primitive Cycles:**
in any primitive positive periodic Collatz cycle confined to `[x_min, x_max]` with
`x_max < 4 * x_min`, all `|w|₁` odd iterates are distinct odd integers in `[x_min, x_max]`,
forcing `2 * |w|₁ ≤ 3 * x_min + 1`. -/
-- [Manuscript: Section 2, Lemma (lem:pigeonhole-odd)]
theorem primitive_cycle_odd_count_le (w : List Bool) (_hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (x_min x_max : ℕ)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hprim : ∀ i j, i < w.length → j < w.length → x i = x j → i = j)
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max)
    (hx_lt : x_max < 4 * x_min) :
    2 * shortcutOnes w ≤ 3 * x_min + 1 := by
  rw [← onesTotal_eq_shortcutOnes]
  unfold onesTotal
  let oddSet := (Finset.range w.length).filter (fun i => wordAt w i = true)
  have hinj : Set.InjOn (fun i => x i / 2) ↑oddSet := by
    intro i hi j hj hij
    simp only [oddSet, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    have hsi := hstep i
    have hsj := hstep j
    rw [Nat.mod_eq_of_lt hi.1, hi.2] at hsi
    rw [Nat.mod_eq_of_lt hj.1, hj.2] at hsj
    simp only [IsCollatzStep, ↓reduceIte] at hsi hsj
    rcases hsi.1 with ⟨ti, hti⟩
    rcases hsj.1 with ⟨tj, htj⟩
    have hij' : x i / 2 = x j / 2 := hij
    have hxeq : x i = x j := by omega
    exact hprim i j hi.1 hj.1 hxeq
  have himg : oddSet.image (fun i => x i / 2) ⊆ Finset.Icc (x_min / 2) (x_max / 2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc]
    have hb := hbounds i
    exact ⟨Nat.div_le_div_right hb.1, Nat.div_le_div_right hb.2⟩
  have hcard : oddSet.card ≤ (Finset.Icc (x_min / 2) (x_max / 2)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  dsimp [oddSet] at hcard
  rw [Nat.card_Icc] at hcard
  have hle_div : x_min / 2 ≤ x_max / 2 := Nat.div_le_div_right (by have := hbounds 0; omega)
  have hdm_min := Nat.div_add_mod x_min 2
  have hdm_max := Nat.div_add_mod x_max 2
  rcases Nat.mod_two_eq_zero_or_one x_min with hm0 | hm1 <;> omega

/-- **Pure Pigeonhole Spread-4 Clamp (Zero External Verification Bounds):**
every primitive positive `w.length`-periodic Collatz trajectory with `1 ≤ x_min` and strict spread
`x_max < 4 * x_min` unconditionally satisfies `spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + 2`
for **every** window length `k ≤ w.length` and all offsets `r₁, r₂`. -/
-- [Manuscript: Section 2, Proposition 2.3 (prop:spread-four-clamp)]
theorem primitive_strict_spread_four_forces_global_delta_le_two
    (w : List Bool) (hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (x_min x_max : ℕ) (hx_min_pos : 1 ≤ x_min)
    (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hprim : ∀ i j, i < w.length → j < w.length → x i = x j → i = j)
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max)
    (hx_lt : x_max < 4 * x_min)
    (k : ℕ) (hk : k ≤ w.length) (r₁ r₂ : ℕ) :
    spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + 2 := by
  by_cases hx_small : x_min ≤ 8
  · obtain ⟨r_min, _, _⟩ :=
      Finset.exists_min_image (Finset.range w.length) x ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hr_le31 : x r_min ≤ 31 := by
      have hb := (hbounds r_min).2
      omega
    have hstep_syr : ∀ t r, x (r + t) = syracuseIter t (x r) := by
      intro t
      induction t with
      | zero => intro r; rfl
      | succ t ih =>
        intro r
        rw [show r + (t + 1) = (r + 1) + t by ring, ih (r + 1), syracuseIter]
        have hs := hstep r
        unfold IsCollatzStep at hs
        unfold syracuseNext
        cases hb : wordAt w (r % w.length)
        · rw [hb] at hs
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          rcases hs with ⟨⟨u, hu⟩, hmul⟩
          have hm : x r % 2 = 0 := by omega
          simp only [hm, Nat.zero_ne_one, ↓reduceIte]
          rw [show x (r + 1) = x r / 2 by omega]
        · rw [hb] at hs
          simp only [↓reduceIte] at hs
          rcases hs with ⟨⟨u, hu⟩, hmul⟩
          have hm : x r % 2 = 1 := by omega
          simp only [hm, ↓reduceIte]
          rw [show x (r + 1) = (3 * x r + 1) / 2 by omega]
    obtain ⟨t, _, ht1⟩ := syracuse_reaches_one_le_146 (hx_pos r_min) (by omega)
    have h1 : x (r_min + t) = 1 := by rw [hstep_syr, ht1]
    have h12 : ∀ m, syracuseIter m 1 = 1 ∨ syracuseIter m 1 = 2 := by
      intro m
      have hnext : ∀ u, u = 1 ∨ u = 2 → syracuseNext u = 1 ∨ syracuseNext u = 2 := by
        intro u hu; rcases hu with rfl | rfl <;> decide
      have hgen : ∀ n u, u = 1 ∨ u = 2 → syracuseIter n u = 1 ∨ syracuseIter n u = 2 := by
        intro n; induction n with
        | zero => intro u hu; exact hu
        | succ n ihn => intro u hu; exact ihn (syracuseNext u) (hnext u hu)
      exact hgen m 1 (Or.inl rfl)
    have hper_mul : ∀ q r, x (r + q * w.length) = x r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [show r + (q + 1) * w.length = (r + q * w.length) + w.length by ring, hx_per, ih]
    have hx_le2 : ∀ j, x j = 1 ∨ x j = 2 := by
      intro j
      have hge : r_min + t ≤ j + (j + r_min + t + 1) * w.length := by nlinarith
      have hshift : x j = x (r_min + t + (j + (j + r_min + t + 1) * w.length - (r_min + t))) := by
        rw [show r_min + t + (j + (j + r_min + t + 1) * w.length - (r_min + t)) =
          j + (j + r_min + t + 1) * w.length by omega, hper_mul]
      rw [hshift, hstep_syr, h1]
      exact h12 _
    have hS_le2 : w.length ≤ 2 := by
      by_contra hgt2
      have h0 : (0 : ℕ) < w.length := by omega
      have h1_lt : 1 < w.length := by omega
      have h2_lt : 2 < w.length := by omega
      rcases hx_le2 0 with h01 | h02 <;>
        rcases hx_le2 1 with h11 | h12' <;>
        rcases hx_le2 2 with h21 | h22
      · have := hprim 0 1 h0 h1_lt (by omega); omega
      · have := hprim 0 1 h0 h1_lt (by omega); omega
      · have := hprim 0 2 h0 h2_lt (by omega); omega
      · have := hprim 1 2 h1_lt h2_lt (by omega); omega
      · have := hprim 1 2 h1_lt h2_lt (by omega); omega
      · have := hprim 0 2 h0 h2_lt (by omega); omega
      · have := hprim 0 1 h0 h1_lt (by omega); omega
      · have := hprim 0 1 h0 h1_lt (by omega); omega
    have hsw : spanWeight (bitAt w) k r₁ ≤ k := by
      clear * -; induction k with
      | zero => simp [spanWeight_zero]
      | succ k ih => rw [spanWeight_succ]; cases bitAt w (r₁ + k) <;> simp <;> omega
    omega
  · have hx9 : 9 ≤ x_min := by omega
    have hones := primitive_cycle_odd_count_le w hw_len x x_min x_max hstep hprim hbounds hx_lt
    by_contra hnot
    have hdiff : spanWeight (bitAt w) k r₂ + 3 ≤ spanWeight (bitAt w) k r₁ := by omega
    have hstep_bit : ∀ j, IsCollatzStep (bitAt w j) (x j) (x (j + 1)) := by
      intro j
      rw [bitAt_eq_wordAt_mod hw_len j]
      exact hstep j
    have hpump :=
      pythagorean_comma_myhill_spread_pump (bitAt w) x x_min x_max k r₁ r₂ 3 hstep_bit hbounds hdiff
    set W : ℕ := spanWeight (bitAt w) k r₂
    have hW_le : W ≤ shortcutOnes w := spanWeight_bitAt_le_shortcutOnes hw_len hk r₂
    have h27W : 27 * W ≤ 14 * (3 * x_min) := by omega
    have hxmax_sq : x_max ^ 2 ≤ 16 * x_min ^ 2 := by nlinarith
    have h27 : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := by
      calc 27 * (3 * x_min) ^ W * x_min ^ 2
          ≤ (3 * x_min + 1) ^ W * x_max ^ 2 := by simpa using hpump
        _ ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := Nat.mul_le_mul_left _ hxmax_sq
    have hxsq_pos : 0 < x_min ^ 2 := by positivity
    have h27' : 27 * (3 * x_min) ^ W ≤ 16 * (3 * x_min + 1) ^ W := by
      have hre : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (16 * (3 * x_min + 1) ^ W) * x_min ^ 2 := by
        linarith
      exact Nat.le_of_mul_le_mul_right hre hxsq_pos
    have h27R : (27 : ℝ) * ((3 * x_min : ℕ) : ℝ) ^ W ≤
        (16 : ℝ) * ((3 * x_min + 1 : ℕ) : ℝ) ^ W := by exact_mod_cast h27'
    have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by positivity
    have hbase_le : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) ≤
        Real.exp (1 / (3 * (x_min : ℝ))) := by
      have heq : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) =
          1 + 1 / (3 * (x_min : ℝ)) := by
        push_cast; field_simp
      rw [heq, add_comm]
      exact Real.add_one_le_exp _
    have hpow_le : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W ≤
        Real.exp ((W : ℝ) / (3 * (x_min : ℝ))) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase_le W
      rw [← Real.exp_nat_mul] at h1
      simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h1
    have hW_div : (W : ℝ) / (3 * (x_min : ℝ)) ≤ (14 / 27 : ℝ) := by
      have h27WR : (27 : ℝ) * (W : ℝ) ≤ 14 * (3 * (x_min : ℝ)) := by exact_mod_cast h27W
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_14_27 : Real.exp (14 / 27 : ℝ) < (27 / 16 : ℝ) := by
      have hpow27 : (Real.exp (14 / 27 : ℝ)) ^ 27 < ((27 / 16 : ℝ) ^ 27) := by
        rw [← Real.exp_nat_mul]
        have h1 : Real.exp ((27 : ℕ) * (14 / 27 : ℝ)) = Real.exp ((14 : ℕ) * (1 : ℝ)) := by
          congr 1; norm_num
        rw [h1, Real.exp_nat_mul]
        have he := Real.exp_one_lt_d9
        have hp14 : (Real.exp 1) ^ 14 < (2.7182818286 : ℝ) ^ 14 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
        have hnum : (2.7182818286 : ℝ) ^ 14 < (27 / 16 : ℝ) ^ 27 := by norm_num
        linarith
      by_contra hge
      push Not at hge
      have hpow_ge : ((27 / 16 : ℝ) ^ 27) ≤ (Real.exp (14 / 27 : ℝ)) ^ 27 :=
        pow_le_pow_left₀ (by positivity) hge 27
      linarith
    have hratio_lt : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W < (27 / 16 : ℝ) :=
      lt_of_le_of_lt (le_trans hpow_le (Real.exp_le_exp.mpr hW_div)) hexp_14_27
    rw [div_pow] at hratio_lt
    have h3xW_pos : (0 : ℝ) < ((3 * x_min : ℕ) : ℝ) ^ W := by positivity
    rw [div_lt_iff₀ h3xW_pos] at hratio_lt
    linarith

/-! ## 2. Three-Letter `{10, 110, 1110}^*` Parsing & Unconditional `{110, 1110}^*` Closure -/

/-- Block `110` (`U_3`). -/
def block110 : List Bool := [true, true, false]

/-- Block `1110` (`V_4`). -/
def block1110 : List Bool := [true, true, true, false]

/-- Block `10` (`B_2`). -/
def block10 : List Bool := [true, false]

/-- Inductive membership in the 3-letter Syracuse alphabet `{10, 110, 1110}^*`. -/
inductive InThreeLetterSubshift : List Bool → Prop
  | nil : InThreeLetterSubshift []
  | b10 {t} : InThreeLetterSubshift t → InThreeLetterSubshift (block10 ++ t)
  | b110 {t} : InThreeLetterSubshift t → InThreeLetterSubshift (block110 ++ t)
  | b1110 {t} : InThreeLetterSubshift t → InThreeLetterSubshift (block1110 ++ t)

/-- **Unconditional `{110, 1110}^*` Subshift Closure:**
every non-empty word `w ∈ {110, 1110}^*` satisfies `2^|w| < 3^|w|₁`, admitting no
positive periodic Collatz trajectory. -/
-- [Manuscript: Section 2, Proposition 2.4(1) (prop:three-letter-structure)]
theorem no_cycle_in_110_1110_subshift (s : List Bool) (hs : s ≠ []) :
    let w := asyncBlocksWord block110 block1110 s
    2 ^ w.length < 3 ^ shortcutOnes w ∧
    ∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
      False := by
  intro w
  have hc_pos : 1 ≤ s.count false + s.count true := by
    cases s with
    | nil => contradiction
    | cons b bs => cases b <;> simp <;> omega
  have hw_len : w.length = 3 * s.count false + 4 * s.count true := by
    dsimp [w]; rw [asyncBlocksWord_length]; rfl
  have hw_ones : shortcutOnes w = 2 * s.count false + 3 * s.count true := by
    dsimp [w]; rw [asyncBlocksWord_shortcutOnes]; rfl
  have h2_lt_3 : 2 ^ w.length < 3 ^ shortcutOnes w := by
    rw [hw_len, hw_ones, pow_add, pow_add, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
    have h32 : (2 ^ 3 : ℕ) < 3 ^ 2 := by decide
    have h43 : (2 ^ 4 : ℕ) < 3 ^ 3 := by decide
    rcases (by omega : 1 ≤ s.count false ∨ 1 ≤ s.count true) with hf | ht
    · have h1 : (2 ^ 3) ^ s.count false < (3 ^ 2) ^ s.count false :=
        Nat.pow_lt_pow_left h32 (by omega)
      have h2 : (2 ^ 4) ^ s.count true ≤ (3 ^ 3) ^ s.count true :=
        Nat.pow_le_pow_left h43.le _
      have hpos : 0 < (2 ^ 4) ^ s.count true := Nat.pow_pos (by decide)
      calc (2 ^ 3) ^ s.count false * (2 ^ 4) ^ s.count true
          < (3 ^ 2) ^ s.count false * (2 ^ 4) ^ s.count true := Nat.mul_lt_mul_of_pos_right h1 hpos
        _ ≤ (3 ^ 2) ^ s.count false * (3 ^ 3) ^ s.count true := Nat.mul_le_mul_left _ h2
    · have h1 : (2 ^ 3) ^ s.count false ≤ (3 ^ 2) ^ s.count false :=
        Nat.pow_le_pow_left h32.le _
      have h2 : (2 ^ 4) ^ s.count true < (3 ^ 3) ^ s.count true :=
        Nat.pow_lt_pow_left h43 (by omega)
      have hpos : 0 < (3 ^ 2) ^ s.count false := Nat.pow_pos (by decide)
      calc (2 ^ 3) ^ s.count false * (2 ^ 4) ^ s.count true
          ≤ (3 ^ 2) ^ s.count false * (2 ^ 4) ^ s.count true := Nat.mul_le_mul_right _ h1
        _ < (3 ^ 2) ^ s.count false * (3 ^ 3) ^ s.count true := Nat.mul_lt_mul_of_pos_left h2 hpos
  refine ⟨h2_lt_3, ?_⟩
  intro x hx_per hstep
  have hones_pos : 1 ≤ shortcutOnes w := by omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hones_pos x hstep
  have hblk := collatz_block_eq_wordC w.length (wordAt w) x
    (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using hstep k)
  rw [onesTotal_eq_shortcutOnes, wordC_eq_shortcutWordDrift,
    show x w.length = x 0 by simpa using hx_per 0] at hblk
  have hx0 := hx_pos 0
  have hle : 3 ^ shortcutOnes w * x 0 ≤ 2 ^ w.length * x 0 := by omega
  have hratio_le := Nat.le_of_mul_le_mul_right hle hx0
  omega

private theorem list_getElem!_eq_wordAt {l : List Bool} {i : ℕ} (hi : i < l.length) :
    l[i]! = wordAt l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < bs.length := by simp at hi; omega
      simpa [wordAt] using ih hi'

private theorem head_true_of_no00 {l : List Bool}
    (hno00 : ∀ i, i + 1 < l.length → ¬ (l[i]! = false ∧ l[i + 1]! = false))
    (k : ℕ) (hk : k + 1 < l.length) (hfalse : l[k]! = false) :
    l[k + 1]! = true := by
  cases h : l[k + 1]!
  · exfalso; exact hno00 k hk ⟨hfalse, h⟩
  · rfl

private theorem list_parse_three_letter :
    ∀ n : ℕ, ∀ l : List Bool, l.length ≤ n →
      (∀ i, i + 1 < l.length → ¬ (l[i]! = false ∧ l[i + 1]! = false)) →
      (∀ i, i + 3 < l.length →
        ¬ (l[i]! = true ∧ l[i + 1]! = true ∧ l[i + 2]! = true ∧ l[i + 3]! = true)) →
      (l = [] ∨ (l[0]! = true ∧ l[l.length - 1]! = false)) →
      InThreeLetterSubshift l := by
  intro n
  induction n with
  | zero =>
    intro l hlen _ _ _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact .nil
  | succ n ih =>
    intro l hlen hno00 hno1111 hends
    cases l with
    | nil => exact .nil
    | cons a l1 =>
      have hends' : a = true ∧ (a :: l1)[(a :: l1).length - 1]! = false := by
        rcases hends with hnil | h
        · simp at hnil
        · simpa using h
      have ha : a = true := hends'.1
      subst ha
      cases l1 with
      | nil =>
        have hlast := hends'.2
        simp at hlast
      | cons b l2 =>
        cases b
        · -- `true :: false :: l2`
          have htail := ih l2 (by simp at hlen; omega)
            (fun i hi => by
              have := hno00 (i + 2) (by simp at hi ⊢; omega)
              simpa using this)
            (fun i hi => by
              have := hno1111 (i + 2) (by simp at hi ⊢; omega)
              simpa using this)
            (by
              cases l2 with
              | nil => left; rfl
              | cons c cs =>
                right
                have hc : (true :: false :: c :: cs)[2]! = true :=
                  head_true_of_no00 hno00 1 (by simp) rfl
                have hc' : c = true := by simpa using hc
                have hlast := hends'.2
                simp only [List.length_cons, Nat.add_sub_cancel] at hlast ⊢
                exact ⟨by simpa using hc', by simpa using hlast⟩)
          simpa [block10] using InThreeLetterSubshift.b10 htail
        · -- `true :: true :: l2`
          cases l2 with
          | nil =>
            have hlast := hends'.2
            simp at hlast
          | cons c l3 =>
            cases c
            · -- `true :: true :: false :: l3`
              have htail := ih l3 (by simp at hlen; omega)
                (fun i hi => by
                  have := hno00 (i + 3) (by simp at hi ⊢; omega)
                  simpa using this)
                (fun i hi => by
                  have := hno1111 (i + 3) (by simp at hi ⊢; omega)
                  simpa using this)
                (by
                  cases l3 with
                  | nil => left; rfl
                  | cons d ds =>
                    right
                    have hd : (true :: true :: false :: d :: ds)[3]! = true :=
                      head_true_of_no00 hno00 2 (by simp) rfl
                    have hd' : d = true := by simpa using hd
                    have hlast := hends'.2
                    simp only [List.length_cons, Nat.add_sub_cancel] at hlast ⊢
                    exact ⟨by simpa using hd', by simpa using hlast⟩)
              simpa [block110] using InThreeLetterSubshift.b110 htail
            · -- `true :: true :: true :: l3`
              cases l3 with
              | nil =>
                have hlast := hends'.2
                simp at hlast
              | cons d l4 =>
                cases d
                · -- `true :: true :: true :: false :: l4`
                  have htail := ih l4 (by simp at hlen; omega)
                    (fun i hi => by
                      have := hno00 (i + 4) (by simp at hi ⊢; omega)
                      simpa using this)
                    (fun i hi => by
                      have := hno1111 (i + 4) (by simp at hi ⊢; omega)
                      simpa using this)
                    (by
                      cases l4 with
                      | nil => left; rfl
                      | cons e es =>
                        right
                        have he : (true :: true :: true :: false :: e :: es)[4]! = true :=
                          head_true_of_no00 hno00 3 (by simp) rfl
                        have he' : e = true := by simpa using he
                        have hlast := hends'.2
                        simp only [List.length_cons, Nat.add_sub_cancel] at hlast ⊢
                        exact ⟨by simpa using he', by simpa using hlast⟩)
                  simpa [block1110] using InThreeLetterSubshift.b1110 htail
                · exfalso
                  have h4 := hno1111 0 (by simp)
                  simp at h4

/-- **Strict-Spread-`< 4` Three-Letter Alphabet Parsing (`{10, 110, 1110}^*`):**
every `w.length`-periodic positive Collatz trajectory with `x_max < 4 * x_min` rotates to a
concatenation of blocks from `{10, 110, 1110}` (`InThreeLetterSubshift (rotateWordLeft r w)`). -/
-- [Manuscript: Section 2, Proposition 2.4(2) (prop:three-letter-structure)]
theorem strict_spread_four_parses_three_letter
    (w : List Bool) (hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (x_min x_max : ℕ)
    (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max)
    (hx_lt : x_max < 4 * x_min) :
    ∃ r < w.length, InThreeLetterSubshift (rotateWordLeft r w) := by
  have hx_min_pos : 1 ≤ x_min := by
    have := (hbounds 0).1; have := hx_pos 0; omega
  have hstep_bit : ∀ j, IsCollatzStep (bitAt w j) (x j) (x (j + 1)) := by
    intro j; rw [bitAt_eq_wordAt_mod hw_len j]; exact hstep j
  have hno00 := strict_spread_four_forbids_double_zero (bitAt w) x x_min x_max hx_min_pos hx_lt hstep_bit hbounds
  have hno1111 := spread_four_forbids_quadruple_one (bitAt w) x x_min x_max hx_min_pos hx_lt.le hstep_bit hbounds
  have hex0 : ∃ r0 < w.length, bitAt w r0 = false := by
    by_contra hall
    push Not at hall
    have hones_eq : shortcutOnes w = w.length := by
      rw [← onesTotal_eq_shortcutOnes]
      unfold onesTotal
      have hfilt : (Finset.range w.length).filter (fun i => wordAt w i = true) = Finset.range w.length := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hi
        have hba := bitAt_eq_wordAt_mod hw_len i
        rw [Nat.mod_eq_of_lt hi] at hba
        rw [← hba]
        have := hall i hi
        cases hbi : bitAt w i <;> simp_all
      rw [hfilt, Finset.card_range]
    have hblk := collatz_block_eq_wordC w.length (wordAt w) x
      (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using hstep k)
    rw [onesTotal_eq_shortcutOnes, hones_eq, show x w.length = x 0 by simpa using hx_per 0] at hblk
    have hx0 := hx_pos 0
    have hpow_lt : 2 ^ w.length < 3 ^ w.length :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    have hmul_lt : 2 ^ w.length * x 0 < 3 ^ w.length * x 0 :=
      Nat.mul_lt_mul_of_pos_right hpow_lt hx0
    omega
  obtain ⟨r0, hr0_lt, hr0_false⟩ := hex0
  set r := (r0 + 1) % w.length
  refine ⟨r, Nat.mod_lt _ (by omega), ?_⟩
  set w' := rotateWordLeft r w
  have hw'_len : w'.length = w.length := rotateWordLeft_length r w
  have hw'_bit : ∀ i < w.length, w'[i]! = bitAt w (r0 + 1 + i) := by
    intro i hi
    rw [list_getElem!_eq_wordAt (by rw [hw'_len]; exact hi)]
    dsimp [w']
    rw [wordAt_rotateWordLeft r hi, ← bitAt_eq_wordAt_mod hw_len]
    have hmod : (i + r) % w.length = (r0 + 1 + i) % w.length := by
      dsimp [r]
      rw [Nat.add_mod i ((r0 + 1) % w.length), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_comm i (r0 + 1)]
    rw [bitAt_eq_wordAt_mod hw_len, hmod, ← bitAt_eq_wordAt_mod hw_len]
  refine list_parse_three_letter w'.length w' le_rfl ?_ ?_ ?_
  · intro i hi
    rw [hw'_len] at hi
    rw [hw'_bit i (by omega), hw'_bit (i + 1) (by omega)]
    simpa [Nat.add_assoc] using hno00 (r0 + 1 + i)
  · intro i hi
    rw [hw'_len] at hi
    rw [hw'_bit i (by omega), hw'_bit (i + 1) (by omega), hw'_bit (i + 2) (by omega),
      hw'_bit (i + 3) (by omega)]
    simpa [Nat.add_assoc] using hno1111 (r0 + 1 + i)
  · right
    refine ⟨?_, ?_⟩
    · rw [hw'_bit 0 (by omega), Nat.add_zero]
      have h00 := hno00 r0
      cases h1 : bitAt w (r0 + 1) <;> simp_all
    · rw [hw'_len, hw'_bit (w.length - 1) (by omega)]
      have heq : r0 + 1 + (w.length - 1) = r0 + w.length := by omega
      rw [heq, bitAt_add_len, hr0_false]

/-! ## 3. Circular `Δ(w) ≤ 2` Forbidden-Pattern Coexistence Obstruction -/

private theorem spanWeight_seven_eq (w : List Bool) (r : ℕ) :
    spanWeight (bitAt w) 7 r =
      (if bitAt w r then 1 else 0) +
      (if bitAt w (r + 1) then 1 else 0) +
      (if bitAt w (r + 2) then 1 else 0) +
      (if bitAt w (r + 3) then 1 else 0) +
      (if bitAt w (r + 4) then 1 else 0) +
      (if bitAt w (r + 5) then 1 else 0) +
      (if bitAt w (r + 6) then 1 else 0) := by
  simp only [spanWeight_succ, spanWeight_zero, zero_add, Nat.add_zero, Nat.add_assoc]

/-- **Circular `Δ(w) ≤ 2` Coexistence Obstruction (`1110111` vs `0101010`):**
no circular word satisfying `Δ_7(w) ≤ 2` (`spanWeight (bitAt w) 7 r₁ ≤ spanWeight (bitAt w) 7 r₂ + 2`)
can contain both a `1110111` length-`7` window (weight `6`) and a `0101010` length-`7` window
(weight `3`). -/
-- [Manuscript: Section 2, Proposition 2.4(3) (prop:three-letter-structure)]
theorem delta_le_two_forbids_1110111_and_0101010 (w : List Bool)
    (hdelta : ∀ r₁ r₂, spanWeight (bitAt w) 7 r₁ ≤ spanWeight (bitAt w) 7 r₂ + 2)
    (h1110111 : ∃ r₁,
      bitAt w r₁ = true ∧ bitAt w (r₁ + 1) = true ∧ bitAt w (r₁ + 2) = true ∧
      bitAt w (r₁ + 3) = false ∧
      bitAt w (r₁ + 4) = true ∧ bitAt w (r₁ + 5) = true ∧ bitAt w (r₁ + 6) = true)
    (h0101010 : ∃ r₂,
      bitAt w r₂ = false ∧ bitAt w (r₂ + 1) = true ∧ bitAt w (r₂ + 2) = false ∧
      bitAt w (r₂ + 3) = true ∧ bitAt w (r₂ + 4) = false ∧ bitAt w (r₂ + 5) = true ∧
      bitAt w (r₂ + 6) = false) :
    False := by
  obtain ⟨r₁, a0, a1, a2, a3, a4, a5, a6⟩ := h1110111
  obtain ⟨r₂, b0, b1, b2, b3, b4, b5, b6⟩ := h0101010
  have hw1 : spanWeight (bitAt w) 7 r₁ = 6 := by
    rw [spanWeight_seven_eq, a0, a1, a2, a3, a4, a5, a6]; rfl
  have hw2 : spanWeight (bitAt w) 7 r₂ = 3 := by
    rw [spanWeight_seven_eq, b0, b1, b2, b3, b4, b5, b6]; rfl
  have hle := hdelta r₁ r₂
  omega

/-- **Block-Level Corollary (`1110 · 1110` vs `0 · 10 · 10 · 10`):**
any `Δ_7(w) ≤ 2` circular word containing consecutive `1110` blocks (`11101110`) cannot contain
the alternating pattern `0101010` (three consecutive `10` blocks preceded by `0`), and vice versa. -/
theorem delta_le_two_forbids_double1110_and_triple10 (w : List Bool)
    (hdelta : ∀ r₁ r₂, spanWeight (bitAt w) 7 r₁ ≤ spanWeight (bitAt w) 7 r₂ + 2)
    (hd1110 : ∃ r₁, ∀ k < 8, bitAt w (r₁ + k) = (block1110 ++ block1110)[k]!)
    (ht10 : ∃ r₂, ∀ k < 7, bitAt w (r₂ + k) = ([false] ++ block10 ++ block10 ++ block10)[k]!) :
    False := by
  obtain ⟨r₁, hr₁⟩ := hd1110
  obtain ⟨r₂, hr₂⟩ := ht10
  apply delta_le_two_forbids_1110111_and_0101010 w hdelta
  · refine ⟨r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [block1110] using hr₁ 0 (by decide)
    · simpa [block1110] using hr₁ 1 (by decide)
    · simpa [block1110] using hr₁ 2 (by decide)
    · simpa [block1110] using hr₁ 3 (by decide)
    · simpa [block1110] using hr₁ 4 (by decide)
    · simpa [block1110] using hr₁ 5 (by decide)
    · simpa [block1110] using hr₁ 6 (by decide)
  · refine ⟨r₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [block10] using hr₂ 0 (by decide)
    · simpa [block10] using hr₂ 1 (by decide)
    · simpa [block10] using hr₂ 2 (by decide)
    · simpa [block10] using hr₂ 3 (by decide)
    · simpa [block10] using hr₂ 4 (by decide)
    · simpa [block10] using hr₂ 5 (by decide)
    · simpa [block10] using hr₂ 6 (by decide)

end CollatzAnalytic.CircularTwoBalancedStructure

#print axioms CollatzAnalytic.CircularTwoBalancedStructure.primitive_cycle_odd_count_le
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.primitive_strict_spread_four_forces_global_delta_le_two
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.no_cycle_in_110_1110_subshift
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.strict_spread_four_parses_three_letter
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.delta_le_two_forbids_1110111_and_0101010
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.delta_le_two_forbids_double1110_and_triple10
