/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCShaikEnvelopeBase

/-!
# Odd-`c` Shaik Loss-Filtered First-Passage Transport & Rank-Scaled Budget (`PT-325` Stage 1B, File 4/6)

Standalone, `MeasureTheory`-free, `PT #298`-free generalisation of Idris Ali Shaik's
`FirstPassage.lean`, `LossTransport.lean`, `NestedRecertification.lean`, and `RankScaledLoss.lean`
from `c = 1` to every odd integer `c ≥ 1`.

## Key Odd-`c` Scaling
- The reverse odd-step loss scales linearly with `c`:
  `reverseLossC c n i = c / (2 * orbitC c (i + 1) n)`.
- For every odd `c ≥ 1` and odd `x ≥ 1`, `2 * collatzShortcutC c x = 3 * x + c > max (2 * x) c`,
  so `collatzShortcutC_gt_of_odd` and `0 ≤ reverseLossC ≤ 1` hold unconditionally.
- The rank-scaled reverse-loss budget scales linearly to `c * (q + 2) / r`.
- `reverseScaleC`, `lossFiltered_oddCount_rigidity_c`, and the transport formula (given `D / Y ≤ 1/3`)
  are otherwise identical to `c = 1`.

## External Attribution
- Idris Ali Shaik (`FirstPassageLinearTransport`, commit `7239f88`).
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `collatz-fixed-barrier-power-saving`, tag `r8`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikLossTransportBase

open scoped BigOperators
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase

noncomputable section

/-! ## 1. Odd-`c` First-Passage Reversal Algebra -/

/-- `h` is the first time the odd-`c` shortcut orbit of `n` enters `[0, Y]`. -/
def IsFirstPassageC (c Y n h : ℕ) : Prop :=
  orbitC c h n ≤ Y ∧ ∀ j : ℕ, j < h → Y < orbitC c j n

theorem collatzShortcutC_gt_of_odd {c x : ℕ} (hc : c % 2 = 1) (hodd : x % 2 = 1) :
    x < collatzShortcutC c x := by
  have hstep := two_mul_collatzShortcutC_of_odd hc hodd
  omega

theorem firstPassageC_final_even {c Y n k : ℕ} (hc : c % 2 = 1)
    (hfp : IsFirstPassageC c Y n (k + 1)) :
    orbitC c k n % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (orbitC c k n) with heven | hodd
  · exact heven
  · have hprev : Y < orbitC c k n := hfp.2 k (by omega)
    have hland : orbitC c (k + 1) n ≤ Y := hfp.1
    have hstep := two_mul_collatzShortcutC_of_odd hc hodd
    rw [← orbitC_succ] at hstep
    omega

/-- Division-free first-passage landing band `Y < 2 * y` and `y ≤ Y`. -/
theorem firstPassageC_band {c Y n h : ℕ} (hc : c % 2 = 1) (hh : 0 < h)
    (hfp : IsFirstPassageC c Y n h) :
    Y < 2 * orbitC c h n ∧ orbitC c h n ≤ Y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have heven := firstPassageC_final_even hc hfp
  have hstep : 2 * orbitC c (k + 1) n = orbitC c k n := by
    simpa [orbitC_succ] using two_mul_collatzShortcutC_of_even heven
  have hprev : Y < orbitC c k n := hfp.2 k (by omega)
  exact ⟨by simpa [Nat.succ_eq_add_one] using (show Y < 2 * orbitC c (k + 1) n by omega),
    by simpa [Nat.succ_eq_add_one] using hfp.1⟩

/-- Reverse correction factor for one odd-`c` step. -/
def reverseOddFactorC (c x : ℕ) : ℚ := 1 - (c : ℚ) / (2 * (x : ℚ))

/-- Step factor at time `i`; even states contribute `1`. -/
def reverseStepFactorC (c n i : ℕ) : ℚ :=
  if (parityBitC c n i : ℕ) = 1 then reverseOddFactorC c (orbitC c (i + 1) n) else 1

/-- Product of reverse factors through time `h`. -/
def reverseProductC (c n h : ℕ) : ℚ :=
  ∏ i ∈ Finset.range h, reverseStepFactorC c n i

theorem reverseProductC_succ (c n h : ℕ) :
    reverseProductC c n (h + 1) = reverseProductC c n h * reverseStepFactorC c n h := by
  simp [reverseProductC, Finset.prod_range_succ]

theorem reverse_step_scaled_c {c n : ℕ} (hc : c % 2 = 1) (hn : 0 < n) :
    (3 : ℚ) ^ (n % 2) * (n : ℚ) =
      2 * (collatzShortcutC c n : ℚ) *
        (if n % 2 = 1 then reverseOddFactorC c (collatzShortcutC c n) else 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · simp only [heven, pow_zero, one_mul, (by decide : ¬(0 = 1)), ↓reduceIte, mul_one]
    exact_mod_cast (two_mul_collatzShortcutC_of_even (c := c) heven).symm
  · have hspos : (collatzShortcutC c n : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (collatzShortcutC_pos (c := c) hn))
    have hstepQ : (2 : ℚ) * (collatzShortcutC c n : ℚ) = (3 : ℚ) * (n : ℚ) + (c : ℚ) := by
      exact_mod_cast two_mul_collatzShortcutC_of_odd hc hodd
    simp only [hodd, pow_one, ↓reduceIte, reverseOddFactorC]
    calc
      (3 : ℚ) * (n : ℚ) = 2 * (collatzShortcutC c n : ℚ) - (c : ℚ) := by linarith
      _ = 2 * (collatzShortcutC c n : ℚ) *
          (1 - (c : ℚ) / (2 * (collatzShortcutC c n : ℚ))) := by field_simp [hspos]

theorem reverse_product_scaled_c {c n : ℕ} (hc : c % 2 = 1) (hn : 0 < n) (h : ℕ) :
    (3 : ℚ) ^ (oddCountC c n h) * (n : ℚ) =
      (2 : ℚ) ^ h * (orbitC c h n : ℚ) * reverseProductC c n h := by
  induction h with
  | zero => simp [reverseProductC]
  | succ h ih =>
    have hlocal : (3 : ℚ) ^ (parityBitC c n h : ℕ) * (orbitC c h n : ℚ) =
        2 * (orbitC c (h + 1) n : ℚ) * reverseStepFactorC c n h := by
      simpa [reverseStepFactorC, parityBitC, orbitC_succ] using
        reverse_step_scaled_c hc (orbitC_pos c h hn)
    rw [oddCountC_succ, reverseProductC_succ]
    calc
      (3 : ℚ) ^ (oddCountC c n h + (parityBitC c n h : ℕ)) * (n : ℚ) =
          (3 : ℚ) ^ (parityBitC c n h : ℕ) * ((3 : ℚ) ^ (oddCountC c n h) * (n : ℚ)) := by
        rw [pow_add]; ring
      _ = (3 : ℚ) ^ (parityBitC c n h : ℕ) *
            ((2 : ℚ) ^ h * (orbitC c h n : ℚ) * reverseProductC c n h) := by rw [ih]
      _ = (2 : ℚ) ^ h * ((3 : ℚ) ^ (parityBitC c n h : ℕ) * (orbitC c h n : ℚ)) *
            reverseProductC c n h := by ring
      _ = (2 : ℚ) ^ h * (2 * (orbitC c (h + 1) n : ℚ) * reverseStepFactorC c n h) *
            reverseProductC c n h := by rw [hlocal]
      _ = (2 : ℚ) ^ (h + 1) * (orbitC c (h + 1) n : ℚ) *
            (reverseProductC c n h * reverseStepFactorC c n h) := by rw [pow_succ]; ring

theorem reverse_product_identity_c {c n : ℕ} (hc : c % 2 = 1) (hn : 0 < n) (h : ℕ) :
    (n : ℚ) =
      ((2 : ℚ) ^ h * (orbitC c h n : ℚ) / (3 : ℚ) ^ (oddCountC c n h)) *
        reverseProductC c n h := by
  have hthree : (3 : ℚ) ^ (oddCountC c n h) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hthree).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using reverse_product_scaled_c hc hn h

/-- One-step odd-`c` reverse loss `c / (2 * orbitC c (i + 1) n)` on odd steps, `0` on even steps. -/
def reverseLossC (c n i : ℕ) : ℚ :=
  if (parityBitC c n i : ℕ) = 1 then (c : ℚ) / (2 * (orbitC c (i + 1) n : ℚ)) else 0

theorem reverseStepFactorC_eq_one_sub_reverseLossC (c n i : ℕ) :
    reverseStepFactorC c n i = 1 - reverseLossC c n i := by
  by_cases hodd : (parityBitC c n i : ℕ) = 1
  · simp [reverseStepFactorC, reverseOddFactorC, reverseLossC, hodd]
  · simp [reverseStepFactorC, reverseLossC, hodd]

theorem reverseProductC_eq_prod_loss (c n h : ℕ) :
    reverseProductC c n h = ∏ i ∈ Finset.range h, (1 - reverseLossC c n i) := by
  simp [reverseProductC, reverseStepFactorC_eq_one_sub_reverseLossC]

theorem firstPassageC_odd_following_gt {c Y n h i : ℕ} (hc : c % 2 = 1)
    (hfp : IsFirstPassageC c Y n h) (hi : i < h) (hodd : (parityBitC c n i : ℕ) = 1) :
    Y < orbitC c (i + 1) n := by
  have hprev : Y < orbitC c i n := hfp.2 i hi
  have hinc := collatzShortcutC_gt_of_odd hc (hodd : orbitC c i n % 2 = 1)
  simpa [orbitC_succ] using hprev.trans hinc

theorem reverseLossC_nonneg (c n i : ℕ) : 0 ≤ reverseLossC c n i := by
  by_cases hodd : (parityBitC c n i : ℕ) = 1
  · simp only [reverseLossC, hodd, ↓reduceIte]; positivity
  · simp [reverseLossC, hodd]

theorem reverseLossC_le_one {c n : ℕ} (hc : c % 2 = 1) (hn : 0 < n) (i : ℕ) :
    reverseLossC c n i ≤ 1 := by
  by_cases hodd : (parityBitC c n i : ℕ) = 1
  · simp only [reverseLossC, hodd, ↓reduceIte]
    have hstep := two_mul_collatzShortcutC_of_odd hc (hodd : orbitC c i n % 2 = 1)
    rw [← orbitC_succ] at hstep
    have hdenpos : (0 : ℚ) < 2 * (orbitC c (i + 1) n : ℚ) := by
      have : 0 < orbitC c (i + 1) n := orbitC_pos c (i + 1) hn
      positivity
    apply (div_le_one hdenpos).2
    exact_mod_cast (by omega : c ≤ 2 * orbitC c (i + 1) n)
  · simp [reverseLossC, hodd]

theorem reverseLossC_le_firstPassage {c Y n h i : ℕ} (hc : c % 2 = 1)
    (hY : 0 < Y) (hfp : IsFirstPassageC c Y n h) (hi : i < h) :
    reverseLossC c n i ≤ (c : ℚ) / (2 * (Y : ℚ)) := by
  by_cases hodd : (parityBitC c n i : ℕ) = 1
  · simp only [reverseLossC, hodd, ↓reduceIte]
    have hnext := firstPassageC_odd_following_gt hc hfp hi hodd
    have hdenpos : (0 : ℚ) < 2 * (Y : ℚ) := by positivity
    have hdenle : (2 : ℚ) * (Y : ℚ) ≤ 2 * (orbitC c (i + 1) n : ℚ) := by
      exact_mod_cast (by omega : 2 * Y ≤ 2 * orbitC c (i + 1) n)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg c) hdenpos hdenle
  · simp only [reverseLossC, hodd, ↓reduceIte]; positivity

/-- Elementary finite-product inequality `1 - ∑ u_i ≤ ∏ (1 - u_i)` for `u_i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hua := hu a (by simp)
    have hus : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi => hu i (by simp [hi])
    have hsum : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi => (hus i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 - (u a + ∑ i ∈ s, u i) ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by nlinarith [hua.1]
      _ ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
        mul_le_mul_of_nonneg_left (ih hus) (sub_nonneg.mpr hua.2)

theorem reverseProductC_le_one {c n : ℕ} (hc : c % 2 = 1) (hn : 0 < n) (h : ℕ) :
    reverseProductC c n h ≤ 1 := by
  induction h with
  | zero => simp [reverseProductC]
  | succ h ih =>
    rw [reverseProductC_succ, reverseStepFactorC_eq_one_sub_reverseLossC]
    have hlo : 0 ≤ 1 - reverseLossC c n h := sub_nonneg.mpr (reverseLossC_le_one hc hn h)
    have hhi : 1 - reverseLossC c n h ≤ 1 := by linarith [reverseLossC_nonneg c n h]
    nlinarith [show 0 ≤ reverseProductC c n h by
      rw [reverseProductC_eq_prod_loss]
      exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (reverseLossC_le_one hc hn i)]

theorem reverseProductC_bounds {c Y n h : ℕ} (hc : c % 2 = 1)
    (hn : 0 < n) (hY : 0 < Y) (hfp : IsFirstPassageC c Y n h) :
    1 - (c : ℚ) * (h : ℚ) / (2 * (Y : ℚ)) ≤ reverseProductC c n h ∧
      reverseProductC c n h ≤ 1 := by
  have hloss : ∀ i ∈ Finset.range h, 0 ≤ reverseLossC c n i ∧ reverseLossC c n i ≤ 1 :=
    fun i _ => ⟨reverseLossC_nonneg c n i, reverseLossC_le_one hc hn i⟩
  have hsum : ∑ i ∈ Finset.range h, reverseLossC c n i ≤
      (c : ℚ) * (h : ℚ) / (2 * (Y : ℚ)) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range h, ((c : ℚ) / (2 * (Y : ℚ))) :=
        Finset.sum_le_sum fun i hi =>
          reverseLossC_le_firstPassage hc hY hfp (Finset.mem_range.mp hi)
      _ = (c : ℚ) * (h : ℚ) / (2 * (Y : ℚ)) := by simp; ring
  rw [reverseProductC_eq_prod_loss]
  exact ⟨by linarith [one_sub_sum_le_prod _ _ hloss],
    by rw [← reverseProductC_eq_prod_loss]; exact reverseProductC_le_one hc hn h⟩

/-- Uncorrected reverse scale `2 ^ h * y / 3 ^ s` (`c`-independent formula). -/
def reverseScaleC (c n h : ℕ) : ℚ :=
  (2 : ℚ) ^ h * (orbitC c h n : ℚ) / (3 : ℚ) ^ (oddCountC c n h)

theorem reverseScaleC_nonneg (c n h : ℕ) : 0 ≤ reverseScaleC c n h := by
  unfold reverseScaleC; positivity

theorem reverseScaleC_three_le_of_same_landing {c n₁ n₂ h y : ℕ}
    (hy₁ : orbitC c h n₁ = y) (hy₂ : orbitC c h n₂ = y)
    (hs : oddCountC c n₁ h < oddCountC c n₂ h) :
    3 * reverseScaleC c n₂ h ≤ reverseScaleC c n₁ h := by
  let N : ℚ := (2 : ℚ) ^ h * (y : ℚ)
  let d₁ : ℚ := (3 : ℚ) ^ (oddCountC c n₁ h)
  let d₂ : ℚ := (3 : ℚ) ^ (oddCountC c n₂ h)
  have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp [d₂]; positivity
  have hpow : 3 * d₁ ≤ d₂ := by
    have hp : (3 : ℚ) ^ (oddCountC c n₁ h + 1) ≤ (3 : ℚ) ^ (oddCountC c n₂ h) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [d₁, d₂, pow_succ, mul_comm] using hp
  simp only [reverseScaleC, hy₁, hy₂]
  change 3 * (N / d₂) ≤ N / d₁
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hd₂ hd₁).2 (by
    have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ N by dsimp [N]; positivity)
    linarith)

/-! ## 2. Loss-Filtered Arbitrary-Target Transport -/

/-- Cardinality of a finite union is bounded by the sum of member cardinalities. -/
theorem card_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) :
    (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card :=
  Finset.card_biUnion_le

theorem finset_card_le_one_add_span (s : Finset ℕ) (hs : s.Nonempty) :
    (s.card : ℚ) ≤ 1 + (s.max' hs : ℚ) - (s.min' hs : ℚ) := by
  let a := s.min' hs
  let b := s.max' hs
  have hab : a ≤ b := by
    rcases hs with ⟨x, hx⟩
    exact (s.min'_le x hx).trans (s.le_max' x hx)
  have hcardNat : s.card ≤ b + 1 - a := by
    simpa using Finset.card_le_card (show s ⊆ Finset.Icc a b from
      fun x hx => Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩)
  have hcast : (s.card : ℚ) ≤ ((b + 1 - a : ℕ) : ℚ) := by exact_mod_cast hcardNat
  rw [Nat.cast_sub (by omega), Nat.cast_add] at hcast
  norm_num at hcast
  linarith

/-- Sum of exact odd-`c` reverse losses through time `h`. -/
def reverseLossTotalC (c n h : ℕ) : ℚ := ∑ i ∈ Finset.range h, reverseLossC c n i

/-- Reverse loss rescaled by the landing threshold `Y`. -/
def scaledReverseLossC (c Y n h : ℕ) : ℚ := (Y : ℚ) * reverseLossTotalC c n h

theorem one_sub_div_le_reverseProductC_of_scaledLoss {c Y n h : ℕ} {D : ℚ}
    (hc : c % 2 = 1) (hn : 0 < n) (hY : 0 < Y) (hloss : scaledReverseLossC c Y n h ≤ D) :
    1 - D / (Y : ℚ) ≤ reverseProductC c n h := by
  have hYQ : (0 : ℚ) < Y := by exact_mod_cast hY
  have htotal : reverseLossTotalC c n h ≤ D / (Y : ℚ) :=
    (le_div_iff₀ hYQ).2 (by simpa [scaledReverseLossC, mul_comm] using hloss)
  have hprod : 1 - reverseLossTotalC c n h ≤ reverseProductC c n h := by
    rw [reverseLossTotalC, reverseProductC_eq_prod_loss]
    exact one_sub_sum_le_prod _ _ fun i _ => ⟨reverseLossC_nonneg c n i, reverseLossC_le_one hc hn i⟩
  linarith

/-- Loss-filtered tagged fiber inside `dyadicShell M`. -/
def lossFilteredTaggedFiberC (c M Y h y : ℕ) (D : ℚ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter fun n =>
    IsFirstPassageC c Y n h ∧ orbitC c h n = y ∧ scaledReverseLossC c Y n h ≤ D

@[simp] theorem mem_lossFilteredTaggedFiberC {c M Y h y n : ℕ} {D : ℚ} :
    n ∈ lossFilteredTaggedFiberC c M Y h y D ↔
      n ∈ dyadicShell M ∧ IsFirstPassageC c Y n h ∧ orbitC c h n = y ∧
        scaledReverseLossC c Y n h ≤ D := by
  classical
  simp [lossFilteredTaggedFiberC, and_assoc]

/-- Odd-count rigidity inside one loss-filtered tagged fiber (`D / Y ≤ 1/3`). -/
theorem lossFiltered_oddCount_rigidity_c {c M Y h y n₁ n₂ : ℕ} {D : ℚ}
    (hc : c % 2 = 1)
    (hn₁ : n₁ ∈ lossFilteredTaggedFiberC c M Y h y D)
    (hn₂ : n₂ ∈ lossFilteredTaggedFiberC c M Y h y D)
    (hY : 0 < Y) (hsmall : D / (Y : ℚ) ≤ 1 / 3) :
    oddCountC c n₁ h = oddCountC c n₂ h := by
  have hm₁ := mem_lossFilteredTaggedFiberC.mp hn₁
  have hm₂ := mem_lossFilteredTaggedFiberC.mp hn₂
  have hpos₁ : 0 < n₁ := lt_of_lt_of_le (pow_pos (by omega) M) (mem_dyadicShell.mp hm₁.1).1
  have hpos₂ : 0 < n₂ := lt_of_lt_of_le (pow_pos (by omega) M) (mem_dyadicShell.mp hm₂.1).1
  have hP₁lo := one_sub_div_le_reverseProductC_of_scaledLoss hc hpos₁ hY hm₁.2.2.2
  have hP₂lo := one_sub_div_le_reverseProductC_of_scaledLoss hc hpos₂ hY hm₂.2.2.2
  have hP₁hi := reverseProductC_le_one hc hpos₁ h
  have hP₂hi := reverseProductC_le_one hc hpos₂ h
  have hfac : (2 / 3 : ℚ) ≤ 1 - D / (Y : ℚ) := by linarith
  have hid₁ : (n₁ : ℚ) = reverseScaleC c n₁ h * reverseProductC c n₁ h := by
    simpa [reverseScaleC] using reverse_product_identity_c hc hpos₁ h
  have hid₂ : (n₂ : ℚ) = reverseScaleC c n₂ h * reverseProductC c n₂ h := by
    simpa [reverseScaleC] using reverse_product_identity_c hc hpos₂ h
  rcases lt_trichotomy (oddCountC c n₁ h) (oddCountC c n₂ h) with hs | hs | hs
  · have hscale := reverseScaleC_three_le_of_same_landing hm₁.2.2.1 hm₂.2.2.1 hs
    have hlo : (2 / 3 : ℚ) * reverseScaleC c n₁ h ≤ n₁ := by
      rw [hid₁]
      nlinarith [reverseScaleC_nonneg c n₁ h, hfac.trans hP₁lo]
    have hhi : (n₂ : ℚ) ≤ reverseScaleC c n₂ h := by
      rw [hid₂]
      nlinarith [reverseScaleC_nonneg c n₂ h, hP₂hi]
    have h2 : 2 * n₂ ≤ n₁ := by exact_mod_cast (by nlinarith : (2 : ℚ) * n₂ ≤ n₁)
    have hlt := (mem_dyadicShell.mp hm₁.1).2
    have hge := (mem_dyadicShell.mp hm₂.1).1
    rw [pow_succ] at hlt; omega
  · exact hs
  · have hscale := reverseScaleC_three_le_of_same_landing hm₂.2.2.1 hm₁.2.2.1 hs
    have hlo : (2 / 3 : ℚ) * reverseScaleC c n₂ h ≤ n₂ := by
      rw [hid₂]
      nlinarith [reverseScaleC_nonneg c n₂ h, hfac.trans hP₂lo]
    have hhi : (n₁ : ℚ) ≤ reverseScaleC c n₁ h := by
      rw [hid₁]
      nlinarith [reverseScaleC_nonneg c n₁ h, hP₁hi]
    have h2 : 2 * n₁ ≤ n₂ := by exact_mod_cast (by nlinarith : (2 : ℚ) * n₁ ≤ n₂)
    have hlt := (mem_dyadicShell.mp hm₂.1).2
    have hge := (mem_dyadicShell.mp hm₁.1).1
    rw [pow_succ] at hlt; omega

/-- Cardinality of one loss-filtered odd-`c` tagged fiber. -/
theorem lossFilteredTaggedFiberC_bound {c M Y h y : ℕ} {D : ℚ}
    (hc : c % 2 = 1) (hY : 0 < Y) (hD : 0 ≤ D) (hsmall : D / (Y : ℚ) ≤ 1 / 3) :
    ((lossFilteredTaggedFiberC c M Y h y D).card : ℚ) ≤
      1 + 3 * D * (2 : ℚ) ^ M / (Y : ℚ) := by
  classical
  by_cases hf : (lossFilteredTaggedFiberC c M Y h y D).Nonempty
  · rcases hf with ⟨n₀, hn₀⟩
    let A : ℚ := reverseScaleC c n₀ h
    let ε : ℚ := D / (Y : ℚ)
    have hmem₀ := mem_lossFilteredTaggedFiberC.mp hn₀
    have hA0 : 0 ≤ A := reverseScaleC_nonneg c n₀ h
    have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
    have hbounds : ∀ n ∈ lossFilteredTaggedFiberC c M Y h y D,
        (1 - ε) * A ≤ (n : ℚ) ∧ (n : ℚ) ≤ A := by
      intro n hn
      have hmem := mem_lossFilteredTaggedFiberC.mp hn
      have hnpos : 0 < n := lt_of_lt_of_le (pow_pos (by omega) M) (mem_dyadicShell.mp hmem.1).1
      have hcount := lossFiltered_oddCount_rigidity_c hc hn hn₀ hY hsmall
      have hscale : reverseScaleC c n h = A := by
        simp only [A, reverseScaleC, hmem.2.2.1, hmem₀.2.2.1, hcount]
      have hid : (n : ℚ) = A * reverseProductC c n h := by
        rw [← hscale]; simpa [reverseScaleC] using reverse_product_identity_c hc hnpos h
      have hpLo := one_sub_div_le_reverseProductC_of_scaledLoss hc hnpos hY hmem.2.2.2
      have hpHi := reverseProductC_le_one hc hnpos h
      exact ⟨by rw [hid]; nlinarith, by rw [hid]; nlinarith⟩
    have hn₀lt : (n₀ : ℚ) < (2 : ℚ) ^ (M + 1) := by
      exact_mod_cast (mem_dyadicShell.mp hmem₀.1).2
    have hAupper : A < (3 / 2 : ℚ) * (2 : ℚ) ^ (M + 1) := by
      have hlo := (hbounds n₀ hn₀).1
      have hfac : (2 / 3 : ℚ) ≤ 1 - ε := by dsimp [ε]; linarith
      nlinarith
    let s := lossFilteredTaggedFiberC c M Y h y D
    have hmax := (hbounds (s.max' ⟨n₀, hn₀⟩) (Finset.max'_mem _ _)).2
    have hmin := (hbounds (s.min' ⟨n₀, hn₀⟩) (Finset.min'_mem _ _)).1
    have hcard := finset_card_le_one_add_span s ⟨n₀, hn₀⟩
    have hmul : ε * A ≤ ε * ((3 / 2 : ℚ) * (2 : ℚ) ^ (M + 1)) :=
      mul_le_mul_of_nonneg_left hAupper.le hε0
    have heq : ε * ((3 / 2 : ℚ) * (2 : ℚ) ^ (M + 1)) = 3 * D * (2 : ℚ) ^ M / (Y : ℚ) := by
      dsimp [ε]; rw [pow_succ]; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf]; simp; positivity

/-- All odd-`c` first-passage sources in `dyadicShell M` hitting `B` with scaled loss `≤ D`. -/
def lossFilteredTransportedSourcesC (c M Y H : ℕ) (B : Finset ℕ) (D : ℚ) : Finset ℕ := by
  classical
  exact (Finset.range H).biUnion fun t =>
    B.biUnion fun y => lossFilteredTaggedFiberC c M Y (t + 1) y D

@[simp] theorem mem_lossFilteredTransportedSourcesC {c M Y H n : ℕ} {B : Finset ℕ} {D : ℚ} :
    n ∈ lossFilteredTransportedSourcesC c M Y H B D ↔
      n ∈ dyadicShell M ∧
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧ IsFirstPassageC c Y n h ∧
          orbitC c h n ∈ B ∧ scaledReverseLossC c Y n h ≤ D := by
  classical
  constructor
  · intro hn
    unfold lossFilteredTransportedSourcesC at hn
    rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hn⟩
    rcases Finset.mem_biUnion.mp hn with ⟨y, hy, hn⟩
    have htag := mem_lossFilteredTaggedFiberC.mp hn
    exact ⟨htag.1, t + 1, by omega, Finset.mem_range.mp ht, htag.2.1,
      by simpa [htag.2.2.1] using hy, htag.2.2.2⟩
  · rintro ⟨hShell, h, hpos, hhH, hfp, hB, hloss⟩
    unfold lossFilteredTransportedSourcesC
    refine Finset.mem_biUnion.mpr ⟨h - 1, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨orbitC c h n, hB, ?_⟩
    simpa [show h - 1 + 1 = h by omega] using
      (mem_lossFilteredTaggedFiberC.mpr ⟨hShell, hfp, rfl, hloss⟩ :
        n ∈ lossFilteredTaggedFiberC c M Y h (orbitC c h n) D)

/-- Uniform odd-`c` loss-filtered arbitrary-target transport bound. -/
theorem lossFiltered_arbitraryTarget_transport_uniform_c
    {c M Y H : ℕ} (hc : c % 2 = 1) (B : Finset ℕ) {D : ℚ}
    (hY : 0 < Y) (hD : 0 ≤ D) (hsmall : D / (Y : ℚ) ≤ 1 / 3) (hYM : Y < 2 ^ M) :
    ((lossFilteredTransportedSourcesC c M Y H B D).card : ℚ) ≤
      (H : ℚ) * (1 + 3 * D) * (2 : ℚ) ^ M / (Y : ℚ) * (B.card : ℚ) := by
  classical
  let K : ℚ := 1 + 3 * D * (2 : ℚ) ^ M / (Y : ℚ)
  have hcardNat : (lossFilteredTransportedSourcesC c M Y H B D).card ≤
      ∑ t ∈ Finset.range H, ∑ y ∈ B,
        (lossFilteredTaggedFiberC c M Y (t + 1) y D).card := by
    unfold lossFilteredTransportedSourcesC
    exact (card_biUnion_le_sum _ _).trans
      (Finset.sum_le_sum fun _ _ => card_biUnion_le_sum _ _)
  have hcardQ : ((lossFilteredTransportedSourcesC c M Y H B D).card : ℚ) ≤
      ∑ t ∈ Finset.range H, ∑ y ∈ B,
        ((lossFilteredTaggedFiberC c M Y (t + 1) y D).card : ℚ) := by
    exact_mod_cast hcardNat
  have hbase : ((lossFilteredTransportedSourcesC c M Y H B D).card : ℚ) ≤
      (H : ℚ) * K * (B.card : ℚ) := by
    calc
      ((lossFilteredTransportedSourcesC c M Y H B D).card : ℚ) ≤
          ∑ t ∈ Finset.range H, ∑ y ∈ B,
            ((lossFilteredTaggedFiberC c M Y (t + 1) y D).card : ℚ) := hcardQ
      _ ≤ ∑ _t ∈ Finset.range H, ∑ _y ∈ B, K :=
        Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => lossFilteredTaggedFiberC_bound hc hY hD hsmall
      _ = (H : ℚ) * K * (B.card : ℚ) := by simp; ring
  have hYQ : (0 : ℚ) < Y := by exact_mod_cast hY
  have hratio : (1 : ℚ) ≤ (2 : ℚ) ^ M / (Y : ℚ) :=
    (le_div_iff₀ hYQ).2 (by simpa using (by exact_mod_cast hYM.le : (Y : ℚ) ≤ (2 : ℚ) ^ M))
  have hK : K ≤ (1 + 3 * D) * (2 : ℚ) ^ M / (Y : ℚ) := by
    calc
      K = 1 + 3 * D * (2 : ℚ) ^ M / (Y : ℚ) := rfl
      _ ≤ (2 : ℚ) ^ M / (Y : ℚ) + 3 * D * (2 : ℚ) ^ M / (Y : ℚ) :=
        add_le_add_left hratio _
      _ = (1 + 3 * D) * (2 : ℚ) ^ M / (Y : ℚ) := by ring
  calc
    _ ≤ ((H : ℚ) * (B.card : ℚ)) * K := by linarith
    _ ≤ ((H : ℚ) * (B.card : ℚ)) * ((1 + 3 * D) * (2 : ℚ) ^ M / (Y : ℚ)) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

/-! ## 3. Nested First-Passage Re-Certification & Rank-Scaled Loss Budget -/

theorem IsFirstPassageC.nested {c Ylo Yhi n t h : ℕ}
    (hthreshold : Ylo < Yhi) (hhi : IsFirstPassageC c Yhi n t)
    (hlo : IsFirstPassageC c Ylo (orbitC c t n) h) :
    IsFirstPassageC c Ylo n (t + h) := by
  refine ⟨by rw [Nat.add_comm, orbitC_add]; exact hlo.1, ?_⟩
  intro j hj
  by_cases hjt : j < t
  · exact hthreshold.trans (hhi.2 j hjt)
  · rw [show j = (j - t) + t by omega, orbitC_add]
    exact hlo.2 (j - t) (by omega)

theorem parityBitC_add (c n k j : ℕ) :
    parityBitC c n (k + j) = parityBitC c (orbitC c k n) j := by
  apply Fin.ext
  simp [parityBitC, add_comm k j, orbitC_add]

theorem reverseLossC_add (c n k j : ℕ) :
    reverseLossC c n (k + j) = reverseLossC c (orbitC c k n) j := by
  simp [reverseLossC, parityBitC_add, show k + j + 1 = (j + 1) + k by omega, orbitC_add]

theorem reverseLossTotalC_add (c n k h : ℕ) :
    reverseLossTotalC c n (k + h) =
      reverseLossTotalC c n k + reverseLossTotalC c (orbitC c k n) h := by
  unfold reverseLossTotalC
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => reverseLossC_add c n k j

theorem scaledReverseLossC_add_rescaled {c Ylo Yhi : ℕ} (n k h : ℕ) (hYhi : 0 < Yhi) :
    scaledReverseLossC c Ylo n (k + h) =
      (Ylo : ℚ) / (Yhi : ℚ) * scaledReverseLossC c Yhi n k +
        scaledReverseLossC c Ylo (orbitC c k n) h := by
  have hne : (Yhi : ℚ) ≠ 0 := by exact_mod_cast hYhi.ne'
  rw [scaledReverseLossC, reverseLossTotalC_add]
  simp only [scaledReverseLossC]
  field_simp [hne]

theorem scaledReverseLossC_le_half_time {c Y n h : ℕ} (hc : c % 2 = 1)
    (hY : 0 < Y) (hfp : IsFirstPassageC c Y n h) :
    scaledReverseLossC c Y n h ≤ (c : ℚ) * (h : ℚ) / 2 := by
  have hsum : reverseLossTotalC c n h ≤ (c : ℚ) * (h : ℚ) / (2 * (Y : ℚ)) := by
    unfold reverseLossTotalC
    calc
      _ ≤ ∑ _i ∈ Finset.range h, ((c : ℚ) / (2 * (Y : ℚ))) :=
        Finset.sum_le_sum fun i hi =>
          reverseLossC_le_firstPassage hc hY hfp (Finset.mem_range.mp hi)
      _ = (c : ℚ) * (h : ℚ) / (2 * (Y : ℚ)) := by simp; ring
  have hYne : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  calc
    scaledReverseLossC c Y n h ≤ (Y : ℚ) * ((c : ℚ) * (h : ℚ) / (2 * (Y : ℚ))) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg Y)
    _ = (c : ℚ) * (h : ℚ) / 2 := by field_simp [hYne]

theorem rankWeight_nat (q d : ℕ) : q + (d + 1) + 2 ≤ 2 ^ d * (q + 3) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      q + (d + 1 + 1) + 2 ≤ 2 * (q + (d + 1) + 2) := by omega
      _ ≤ 2 * (2 ^ d * (q + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * (q + 3) := by rw [pow_succ]; ring

theorem rankWeight_div (q d : ℕ) :
    ((q + (d + 1) + 2 : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) ≤ ((q + 3 : ℕ) : ℚ) / 2 := by
  have hq : ((q + (d + 1) + 2 : ℕ) : ℚ) ≤ ((2 ^ d * (q + 3) : ℕ) : ℚ) := by
    exact_mod_cast rankWeight_nat q d
  calc
    _ ≤ ((2 ^ d * (q + 3) : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) :=
      div_le_div_of_nonneg_right hq (by positivity)
    _ = ((q + 3 : ℕ) : ℚ) / 2 := by
      push_cast; rw [pow_succ]; field_simp [pow_ne_zero d (by norm_num : (2 : ℚ) ≠ 0)]

/-- One rank-scaled loss step with linear factor `c` preserves budget `c * (q + 2) / r`. -/
theorem scaledReverseLossC_rank_step {c q d m n k h : ℕ} {r : ℚ}
    (hc : c % 2 = 1) (hr : 0 < r)
    (hprevious : scaledReverseLossC c (2 ^ (q + d + 1)) n k ≤
      (c : ℚ) * ((q + d + 3 : ℕ) : ℚ) / r)
    (hlocalFP : IsFirstPassageC c (2 ^ q) (orbitC c k n) h)
    (hhm : h ≤ m) (hm : (m : ℚ) ≤ ((q + 1 : ℕ) : ℚ) / r) :
    scaledReverseLossC c (2 ^ q) n (k + h) ≤ (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r := by
  rw [scaledReverseLossC_add_rescaled (Ylo := 2 ^ q) (Yhi := 2 ^ (q + d + 1)) n k h (by positivity)]
  have hratio : ((2 ^ q : ℕ) : ℚ) / ((2 ^ (q + d + 1) : ℕ) : ℚ) = 1 / (2 : ℚ) ^ (d + 1) := by
    push_cast; rw [show q + d + 1 = q + (d + 1) by omega, pow_add]
    field_simp [pow_ne_zero q (by norm_num : (2 : ℚ) ≠ 0)]
  have hlocal : scaledReverseLossC c (2 ^ q) (orbitC c k n) h ≤
      (c : ℚ) * ((q + 1 : ℕ) : ℚ) / (2 * r) := by
    have hl0 := scaledReverseLossC_le_half_time hc (by positivity) hlocalFP
    have hhq : (h : ℚ) ≤ m := by exact_mod_cast hhm
    have hcm := mul_le_mul_of_nonneg_left (hhq.trans hm) (Nat.cast_nonneg c)
    have hhalf := mul_le_mul_of_nonneg_left hcm (by norm_num : (0 : ℚ) ≤ 1 / 2)
    linarith [show (1 / 2 : ℚ) * ((c : ℚ) * (((q + 1 : ℕ) : ℚ) / r)) =
      (c : ℚ) * ((q + 1 : ℕ) : ℚ) / (2 * r) by ring]
  have hold := mul_le_mul_of_nonneg_left hprevious
    (show 0 ≤ 1 / (2 : ℚ) ^ (d + 1) by positivity)
  have hw := mul_le_mul_of_nonneg_left
    ((div_le_div_iff_of_pos_right hr).2 (rankWeight_div q d)) (Nat.cast_nonneg c)
  rw [hratio]
  calc
    _ ≤ (1 / (2 : ℚ) ^ (d + 1)) * ((c : ℚ) * ((q + d + 3 : ℕ) : ℚ) / r) +
        (c : ℚ) * ((q + 1 : ℕ) : ℚ) / (2 * r) := add_le_add hold hlocal
    _ ≤ (c : ℚ) * ((((q + 3 : ℕ) : ℚ) / 2) / r) +
        (c : ℚ) * ((q + 1 : ℕ) : ℚ) / (2 * r) := by
      apply add_le_add_left
      refine le_trans ?_ hw
      have heq : q + d + 3 = q + (d + 1) + 2 := by omega
      rw [heq]; apply le_of_eq; ring
    _ = (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r := by
      field_simp [ne_of_gt hr]; push_cast; ring

/-- Finite semantic chain of certified odd-`c` first-passage blocks. -/
inductive CertifiedRankChainC (c : ℕ) (r : ℚ) (n : ℕ) : ℕ → ℕ → Prop
  | first {q m h : ℕ} (hfp : IsFirstPassageC c (2 ^ q) n h)
      (hhm : h ≤ m) (hm : (m : ℚ) ≤ ((q + 1 : ℕ) : ℚ) / r) :
      CertifiedRankChainC c r n h q
  | next {t qprev q m h : ℕ} (hchain : CertifiedRankChainC c r n t qprev)
      (hgap : q < qprev) (hfp : IsFirstPassageC c (2 ^ q) (orbitC c t n) h)
      (hhm : h ≤ m) (hm : (m : ℚ) ≤ ((q + 1 : ℕ) : ℚ) / r) :
      CertifiedRankChainC c r n (t + h) q

theorem CertifiedRankChainC.directFirstPassage {c : ℕ} {r : ℚ} {n t q : ℕ}
    (hchain : CertifiedRankChainC c r n t q) : IsFirstPassageC c (2 ^ q) n t := by
  induction hchain with
  | first hfp _ _ => exact hfp
  | next _ hgap hfp _ _ ih =>
    exact ih.nested (Nat.pow_lt_pow_right (by omega) hgap) hfp

theorem CertifiedRankChainC.scaledReverseLossC_le {c : ℕ} (hc : c % 2 = 1)
    {r : ℚ} (hr : 0 < r) {n t q : ℕ} (hchain : CertifiedRankChainC c r n t q) :
    scaledReverseLossC c (2 ^ q) n t ≤ (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r := by
  induction hchain with
  | @first q m h hfp hhm hm =>
    have hl := scaledReverseLossC_le_half_time hc (by positivity) hfp
    have hhq : (h : ℚ) ≤ m := by exact_mod_cast hhm
    have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
    have h1 : (c : ℚ) * (h : ℚ) / 2 ≤ (c : ℚ) * (((q + 1 : ℕ) : ℚ) / r) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hhq.trans hm) hc0) (by norm_num)
    have h2 : (c : ℚ) * (((q + 1 : ℕ) : ℚ) / r) / 2 ≤ (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r := by
      have hq : ((q + 1 : ℕ) : ℚ) / 2 ≤ ((q + 2 : ℕ) : ℚ) := by push_cast; linarith
      have hdiv := mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hr).2 hq) hc0
      have heq : (c : ℚ) * (((q + 1 : ℕ) : ℚ) / r) / 2 =
          (c : ℚ) * (((q + 1 : ℕ) : ℚ) / 2 / r) := by ring
      rw [heq]; linarith [show (c : ℚ) * (((q + 2 : ℕ) : ℚ) / r) = (c : ℚ) * ((q + 2 : ℕ) : ℚ) / r by ring]
    exact hl.trans (h1.trans h2)
  | @next t qprev q m h _ hgap hfp hhm hm ih =>
    let d : ℕ := qprev - q - 1
    have hqprev : qprev = q + d + 1 := by dsimp [d]; omega
    rw [hqprev] at ih
    exact scaledReverseLossC_rank_step hc hr
      (by simpa [show q + d + 1 + 2 = q + d + 3 by omega] using ih) hfp hhm hm

end

end PostTaoBridge.OddCShaikLossTransportBase
