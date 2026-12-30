/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat
import CollatzAnalytic.Section7P5HoldPMFAndStopBase
import CollatzAnalytic.Section7P5StopChernoff
import CollatzAnalytic.Section7P5StopLemma77
import CollatzAnalytic.Section7P5Vertical
import CollatzAnalytic.Section7StripCovering

/-!
# `CollatzAnalytic.Section7P5RenewalAndStrip`

Stage B (3b of 8) for `SB #729`: exact `pascalConvQ0` / `stopAtQ0` renewal diagonal
identity yielding pointwise local bounds on `geomPairTupleExpectQ0`, `p = 5` vertical
concentration after a wall, and strip-hit covering bound `strip_hit_prob_le_p5`.

Exports: `geomPairTupleExpectQ0_take`, `geomPairTupleExpectQ0_finset_sum_le`,
`pascalConvQ0`, `stopAtQ0_diag_eq_p3_pascalConvQ0`, `geomPairTupleExpectQ0_sum_eq_le`,
`wall_symRep_preserved_p5`, `vertical_concentration_after_wall_p5`,
`badStripSetP5`, `stripHitEvP5`, `strip_hit_prob_le_p5`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Zero Bochner integrals, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-! ## 1. Tuple Helpers and Exact Renewal Diagonal Bound for `geomPairTupleExpectQ0` -/

theorem geomPairTupleExpectQ0_take {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (j m : ℕ) (hjm : j ≤ m) (f : List ℕ → ℝ) :
    geomPairTupleExpectQ0 q₀ m (fun cs => f (cs.take j)) = geomPairTupleExpectQ0 q₀ j f := by
  induction j generalizing m f with
  | zero =>
    simp only [List.take_zero, geomPairTupleExpectQ0]
    exact geomPairTupleExpectQ0_const hq0 hq1 m (f [])
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [geomPairTupleExpectQ0, List.take_succ_cons]
      exact congrArg (geomPairExpectQ0 q₀) (funext fun c => ih m' (by omega) (fun l => f (c :: l)))

theorem geomPairTupleExpectQ0_finset_sum_le {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) {α : Type*}
    (S : Finset α) (m : ℕ) (F : α → List ℕ → ℝ) (hF0 : ∀ a cs, 0 ≤ F a cs) (hF1 : ∀ a cs, F a cs ≤ 1) :
    geomPairTupleExpectQ0 q₀ m (fun cs => ∑ a ∈ S, F a cs) ≤
      ∑ a ∈ S, geomPairTupleExpectQ0 q₀ m (F a) := by
  induction S using Finset.induction_on with
  | empty => simp [geomPairTupleExpectQ0_const hq0 hq1]
  | @insert a s has ih =>
    rw [geomPairTupleExpectQ0_congr_len q₀ m _ (fun cs => F a cs + ∑ b ∈ s, F b cs) fun cs _ _ => Finset.sum_insert has,
      geomPairTupleExpectQ0_add_of_bd hq0 hq1 m ((s.card : ℝ) + 1) (F a) (fun cs => ∑ b ∈ s, F b cs)
        (fun cs _ _ => ⟨hF0 a cs, (hF1 a cs).trans (by linarith [Nat.cast_nonneg (α := ℝ) s.card])⟩)
        (fun cs _ _ => ⟨Finset.sum_nonneg fun b _ => hF0 b cs,
          (Finset.sum_le_card_nsmul _ _ 1 fun b _ => hF1 b cs).trans (by simp)⟩),
      Finset.sum_insert has]
    linarith

/-- `j`-fold exact convolution of `pascalWQ0 q₀`. -/
def pascalConvQ0 (q₀ : ℝ) : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | j + 1, L => ∑ b ∈ Finset.range (L + 1), pascalWQ0 q₀ b * pascalConvQ0 q₀ j (L - b)

private theorem geomPairTupleExpectQ0_sum_eq_pascalConvQ0 {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) (j L₀ : ℕ) :
    geomPairTupleExpectQ0 q₀ j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) = pascalConvQ0 q₀ j L₀ := by
  induction j generalizing L₀ with
  | zero =>
    by_cases h : L₀ = 0
    · subst h; simp [geomPairTupleExpectQ0, pascalConvQ0]
    · simp [geomPairTupleExpectQ0, pascalConvQ0, h, Ne.symm h]
  | succ j ih =>
    rw [geomPairTupleExpectQ0, geomPairExpectQ0_eq_pascal_tsum, pascalConvQ0]
    have hfn : (fun b : ℕ => pascalWQ0 q₀ b * geomPairTupleExpectQ0 q₀ j (fun cs => if (b :: cs).sum = L₀ then (1 : ℝ) else 0)) =
        fun b => if b ∈ Finset.range (L₀ + 1) then pascalWQ0 q₀ b * pascalConvQ0 q₀ j (L₀ - b) else 0 := by
      ext b; by_cases hb : b ≤ L₀
      · rw [ite_eq_left (Finset.mem_range.mpr (by omega))]; congr 1
        rw [geomPairTupleExpectQ0_congr_len q₀ j _ (fun cs => if cs.sum = L₀ - b then (1 : ℝ) else 0) fun cs _ _ => by
          simp only [List.sum_cons]
          by_cases h : cs.sum = L₀ - b
          · simp [h, show b + (L₀ - b) = L₀ by omega]
          · simp [h, show b + cs.sum ≠ L₀ by omega]]
        exact ih (L₀ - b)
      · rw [ite_eq_right (by rw [Finset.mem_range]; omega)]
        rw [geomPairTupleExpectQ0_congr_len q₀ j _ (fun _ => (0 : ℝ)) fun cs _ _ => by
          change (if b + cs.sum = L₀ then (1 : ℝ) else 0) = 0; exact ite_eq_right (by omega),
          geomPairTupleExpectQ0_const hq0 hq1, mul_zero]
    rw [hfn, tsum_eq_sum fun b hb => ite_eq_right hb]
    exact Finset.sum_congr rfl fun b hb => ite_eq_left hb

private theorem pascalConvQ0_nonneg {q₀ : ℝ} (hq0 : 0 ≤ q₀) (j L : ℕ) : 0 ≤ pascalConvQ0 q₀ j L := by
  induction j generalizing L with
  | zero => simp only [pascalConvQ0]; split_ifs <;> norm_num
  | succ j ih => exact Finset.sum_nonneg fun b _ => mul_nonneg (pascalWQ0_nonneg hq0 b) (ih _)

private theorem conv_pascalPrime_step (q₀ : ℝ) (k a L : ℕ) (ha1 : 1 ≤ a) :
    (∑ c ∈ Finset.range (L + 1), (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ c *
      ∑ b ∈ Finset.range (L - c + 1),
        (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
          ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0)) =
    ∑ b ∈ Finset.range (L + 1),
      (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - b) *
        ((1 - p3Q0 q₀) ^ a * pascalPrimeConvQ0 q₀ a (b - 3)) else 0) := by
  have hrhs_eq : ∑ b ∈ Finset.range (L + 1),
        (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - b) *
          ((1 - p3Q0 q₀) ^ a * pascalPrimeConvQ0 q₀ a (b - 3)) else 0) =
      ∑ b ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
        (if c + 3 ≤ b then (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ c *
          (p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - b) *
            ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - c - 3))) else 0) :=
    Finset.sum_congr rfl fun b hb => by
      have hbL : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      by_cases h3 : 3 ≤ b
      · rw [ite_eq_left h3]
        have hstep : pascalPrimeConvQ0 q₀ a (b - 3) =
            ∑ c ∈ Finset.range (b - 2), pascalPrimeWQ0 q₀ c * pascalPrimeConvQ0 q₀ (a - 1) (b - 3 - c) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pascalPrimeConvQ0]
          exact Finset.sum_congr (by ext c; simp; omega) fun _ _ => rfl
        rw [hstep, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter,
          show (Finset.range (L + 1)).filter (fun c => c + 3 ≤ b) = Finset.range (b - 2) by
            ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        exact Finset.sum_congr rfl fun c hc => by
          have hc_lt : c < b - 2 := Finset.mem_range.mp hc
          rw [show (1 - p3Q0 q₀) ^ a = (1 - p3Q0 q₀) * (1 - p3Q0 q₀) ^ (a - 1) by
            conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ'],
            show b - c - 3 = b - 3 - c by omega]; ring
      · rw [ite_eq_right h3]; exact (Finset.sum_eq_zero fun c _ => ite_eq_right (by omega)).symm
  rw [hrhs_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcL : c ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
  rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.range (L + 1)),
    show (∑ b ∈ Finset.range (L - c + 1), (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ c *
        if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
          ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) =
      ∑ b ∈ (Finset.range (L - c + 1)).filter (3 ≤ ·), (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ c *
        (p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
          ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3))) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp]
  exact Finset.sum_bij (fun b _ => b + c)
    (fun b hb => by simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun b hb => ⟨b - c, by simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega,
      by simp only [Finset.mem_filter, Finset.mem_range] at hb; omega⟩)
    (fun b _ => by
      have h1 : L - c - b = L - (b + c) := by omega
      have h2 : b - 3 = b + c - c - 3 := by omega
      rw [h1, h2])

private theorem pascalConvQ0_eq_last_three {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (k L : ℕ) :
    pascalConvQ0 q₀ k L =
      (1 - p3Q0 q₀) ^ k * pascalPrimeConvQ0 q₀ k L +
        ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.range (L + 1),
          (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - b) *
            ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) := by
  induction k generalizing L with
  | zero => simp [pascalConvQ0, pascalPrimeConvQ0]
  | succ k ih =>
    rw [pascalConvQ0]
    have hsplit : ∑ c ∈ Finset.range (L + 1), pascalWQ0 q₀ c * pascalConvQ0 q₀ k (L - c) =
        (1 - p3Q0 q₀) * (∑ c ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ c * pascalConvQ0 q₀ k (L - c)) +
          (if 3 ≤ L then p3Q0 q₀ * pascalConvQ0 q₀ k (L - 3) else 0) := by
      simp_rw [pascalWQ0_eq_split q₀ hq0 hq1, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun c _ => by ring
      · by_cases h3 : 3 ≤ L
        · rw [ite_eq_left h3, Finset.sum_eq_single 3]
          · simp
          · intro c _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [ite_eq_right h3]; exact Finset.sum_eq_zero fun c hc => by simp [show c ≠ 3 by have := Finset.mem_range.mp hc; omega]
    rw [hsplit]
    have h1 : (1 - p3Q0 q₀) * (∑ c ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ c * pascalConvQ0 q₀ k (L - c)) =
        (1 - p3Q0 q₀) ^ (k + 1) * pascalPrimeConvQ0 q₀ (k + 1) L +
          ∑ a ∈ Finset.Icc 2 (k + 1), ∑ b ∈ Finset.range (L + 1),
            (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k + 1 - a) (L - b) *
              ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) := by
      have hexp : ∑ c ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ c * pascalConvQ0 q₀ k (L - c) =
          (∑ c ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ c * ((1 - p3Q0 q₀) ^ k * pascalPrimeConvQ0 q₀ k (L - c))) +
            ∑ c ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ c *
              ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.range (L - c + 1),
                (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
                  ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by rw [ih (L - c), mul_add]
      rw [hexp, mul_add]; congr 1
      · rw [pascalPrimeConvQ0, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [pow_succ']; ring
      · rw [show Finset.Icc 2 (k + 1) = (Finset.Icc 1 k).image (· + 1) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
          · intro ⟨ha, hb⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨y, ⟨ha, hb⟩, rfl⟩; exact ⟨by omega, by omega⟩,
          Finset.sum_image fun _ _ _ _ h => by omega, Finset.mul_sum]
        have hinner : ∑ c ∈ Finset.range (L + 1), (1 - p3Q0 q₀) * (pascalPrimeWQ0 q₀ c *
              ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.range (L - c + 1),
                (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
                  ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0)) =
            ∑ c ∈ Finset.range (L + 1), ∑ a ∈ Finset.Icc 1 k, (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ c *
              ∑ b ∈ Finset.range (L - c + 1),
                (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k - a) (L - c - b) *
                  ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        rw [hinner, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a ha => by
          simpa [show k + 1 - (a + 1) = k - a by omega] using conv_pascalPrime_step q₀ k a L (Finset.mem_Icc.mp ha).1
    rw [h1, add_assoc]; congr 1
    rw [show Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    rw [add_comm]; congr 1
    by_cases h3 : 3 ≤ L
    · rw [ite_eq_left h3, Finset.sum_eq_single 3]
      · simp [pascalPrimeConvQ0]
      · intro b _ hne; by_cases hb3 : 3 ≤ b
        · simp [hb3, pascalPrimeConvQ0, show b - 3 ≠ 0 by omega]
        · simp [hb3]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right h3]; exact (Finset.sum_eq_zero fun b hb => ite_eq_right (by have := Finset.mem_range.mp hb; omega)).symm

private theorem stopPreQ0_coord1_nonneg {q₀ : ℝ} {m R : ℕ} {w : Fin 2 → ℤ}
    (hw : stopPreQ0 q₀ m R w ≠ 0) : 0 ≤ w 1 := by
  induction m generalizing w with
  | zero =>
    unfold stopPreQ0 at hw
    split_ifs at hw with hr
    · rw [hr.2]; simp
    · exact (hw rfl).elim
  | succ m ih =>
    rw [stopPreQ0] at hw; split_ifs at hw
    · by_contra hlt; refine hw ((tsum_congr fun u => ?_).trans tsum_zero)
      split_ifs
      · by_cases hh : holdPMFQ0 q₀ u = 0
        · simp [hh]
        · have hu1 := (holdPMFQ0_support hh).2.1
          by_cases hs : stopPreQ0 q₀ m R (w - u) = 0
          · simp [hs]
          · have := ih hs; simp at this; omega
      · rfl
    · contradiction

private theorem sum_stopPreQ0_eq_p3_pascalConvQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (R k L : ℕ) (hk : k < R) :
    (∑ m ∈ Finset.range R, stopPreQ0 q₀ m R ![(k : ℤ), (L : ℤ)]) =
      if k = 0 then (if L = 0 then 1 else 0)
      else if 3 ≤ L then p3Q0 q₀ * pascalConvQ0 q₀ (k - 1) (L - 3) else 0 := by
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    cases k with
    | zero =>
      rw [Finset.sum_eq_single 0]
      · by_cases hL : L = 0 <;> simp [stopPreQ0, show 1 ≤ R by omega, hL,
          show ![(0 : ℤ), (0 : ℤ)] = 0 by ext i; fin_cases i <;> rfl]
      · intro m _ hm; by_contra hne
        have := (stopPreQ0_support hne).1; simp at this; omega
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ k' =>
      have hk_lt : ((k' + 1 : ℕ) : ℤ) < (R : ℤ) := by exact_mod_cast hk
      have hterm : ∀ m ∈ Finset.range R, stopPreQ0 q₀ m R ![((k' + 1 : ℕ) : ℤ), (L : ℤ)] =
          if m = 0 then 0 else ∑' u : Fin 2 → ℤ,
            if 1 ≤ u 0 then stopPreQ0 q₀ (m - 1) R (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0 :=
        fun m _ => by cases m with
          | zero =>
            have hne0 : ![((k' + 1 : ℕ) : ℤ), (L : ℤ)] ≠ 0 := fun h => by
              have h0 := congrFun h 0; simp at h0; omega
            simp only [stopPreQ0, ↓reduceIte, hne0, and_false]
          | succ m' =>
            rw [stopPreQ0, ite_eq_left (by simpa using hk_lt)]
            simp
      rw [Finset.sum_congr rfl hterm]
      have hsum_shift : ∑ m ∈ Finset.range R, (if m = 0 then (0 : ℝ) else
            ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPreQ0 q₀ (m - 1) R (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0) =
          ∑ m ∈ Finset.range R, ∑' u : Fin 2 → ℤ,
            if 1 ≤ u 0 then stopPreQ0 q₀ m R (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0 := by
        cases R with
        | zero => omega
        | succ R' =>
          rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, Finset.sum_range_succ]
          have hz : (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPreQ0 q₀ R' (R' + 1) (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0) = 0 := by
            refine (tsum_congr fun u => ?_).trans tsum_zero
            split_ifs with hu
            · by_cases hs : stopPreQ0 q₀ R' (R' + 1) (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) = 0
              · rw [hs, zero_mul]
              · have := (stopPreQ0_support hs).1; simp at this; omega
            · rfl
          rw [hz, add_zero]; exact Finset.sum_congr rfl fun m _ => by simp
      rw [hsum_shift]
      have hfin : ∀ m ∈ Finset.range R,
          (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPreQ0 q₀ m R (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0) =
            ∑ a ∈ Finset.Icc 1 (k' + 1), ∑ b ∈ Finset.range (L + 1),
              stopPreQ0 q₀ m R ![((k' + 1 - a : ℕ) : ℤ), ((L - b : ℕ) : ℤ)] * holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] := fun m _ => by
        let S := Finset.Icc 1 (k' + 1) ×ˢ Finset.range (L + 1)
        have hsupp : ∀ u : Fin 2 → ℤ,
            (if 1 ≤ u 0 then stopPreQ0 q₀ m R (![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - u) * holdPMFQ0 q₀ u else 0) ≠ 0 →
            u ∈ S.image (fun p : ℕ × ℕ => ![(p.1 : ℤ), (p.2 : ℤ)]) := fun u hu => by
          by_cases h1 : 1 ≤ u 0
          · rw [ite_eq_left h1] at hu
            have hs_ne := left_ne_zero_of_mul hu
            have hs := stopPreQ0_support hs_ne
            have hnn := stopPreQ0_coord1_nonneg hs_ne
            have hh := holdPMFQ0_support (right_ne_zero_of_mul hu)
            refine Finset.mem_image.mpr ⟨((u 0).toNat, (u 1).toNat),
              Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by simp at hs; omega⟩,
                Finset.mem_range.mpr (by simp at hnn; omega)⟩,
              by ext i; fin_cases i <;> simp <;> omega⟩
          · rw [ite_eq_right h1] at hu; exact absurd rfl hu
        rw [tsum_eq_sum fun u hu => by by_contra hne; exact hu (hsupp u hne),
          Finset.sum_image fun p₁ _ p₂ _ heq => Prod.ext (Int.ofNat.inj (by simpa using congrFun heq 0))
            (Int.ofNat.inj (by simpa using congrFun heq 1)), Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha_lo := (Finset.mem_Icc.mp ha).1; have ha_hi := (Finset.mem_Icc.mp ha).2
        have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        rw [ite_eq_left (by simp; exact ha_lo),
          show ![((k' + 1 : ℕ) : ℤ), (L : ℤ)] - ![(a : ℤ), (b : ℤ)] = ![((k' + 1 - a : ℕ) : ℤ), ((L - b : ℕ) : ℤ)] by
            ext i; fin_cases i <;> simp <;> omega]
      rw [Finset.sum_congr rfl hfin, Finset.sum_comm]
      have hmid : ∑ a ∈ Finset.Icc 1 (k' + 1), ∑ m ∈ Finset.range R, ∑ b ∈ Finset.range (L + 1),
            stopPreQ0 q₀ m R ![((k' + 1 - a : ℕ) : ℤ), ((L - b : ℕ) : ℤ)] * holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] =
          ∑ a ∈ Finset.Icc 1 (k' + 1), ∑ b ∈ Finset.range (L + 1),
            (if k' + 1 - a = 0 then if L - b = 0 then 1 else 0
              else if 3 ≤ L - b then p3Q0 q₀ * pascalConvQ0 q₀ (k' + 1 - a - 1) (L - b - 3) else 0) *
              holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] :=
        Finset.sum_congr rfl fun a ha => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_mul, ih (k' + 1 - a) (by have := (Finset.mem_Icc.mp ha).1; omega) (L - b) (by omega)]
      rw [hmid]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases h3L : 3 ≤ L
      · rw [ite_eq_left h3L, Nat.add_sub_cancel, pascalConvQ0_eq_last_three hq0 hq1 k' (L - 3), mul_add, Finset.mul_sum,
          show Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        congr 1
        · simp only [Nat.sub_self, ↓reduceIte]
          rw [Finset.sum_eq_single L]
          · simp [holdPMFQ0, h3L]; rw [show ((L : ℤ) - 3).toNat = L - 3 by omega]; ring
          · intro b hb hne; have := Finset.mem_range.mp hb; simp [show L - b ≠ 0 by omega]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · refine Finset.sum_congr rfl fun a ha => ?_
          have ha_lo := (Finset.mem_Icc.mp ha).1; have ha_hi := (Finset.mem_Icc.mp ha).2
          have hne0 : k' + 1 - a ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, show k' + 1 - a - 1 = k' - a by omega, Finset.mul_sum]
          have hr_filt : ∑ b ∈ Finset.range (L + 1),
              (if 3 ≤ L - b then p3Q0 q₀ * pascalConvQ0 q₀ (k' - a) (L - b - 3) else 0) * holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] =
              ∑ b ∈ (Finset.range (L + 1)).filter (fun b => 3 ≤ b ∧ b ≤ L - 3),
                (p3Q0 q₀ * pascalConvQ0 q₀ (k' - a) (L - b - 3)) * holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun b hb => by
              have hbL := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
              by_cases hb3 : 3 ≤ b
              · by_cases hbl : b ≤ L - 3
                · rw [ite_eq_left (by omega), ite_eq_left ⟨hb3, hbl⟩]
                · rw [ite_eq_right (by omega), ite_eq_right (fun h => hbl h.2), zero_mul]
              · by_cases hh : holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] = 0
                · simp [hh]
                · exact absurd (holdPMFQ0_support hh).2.1 (by simp [hb3])
          have hl_filt : ∑ b ∈ Finset.range (L - 3 + 1),
              p3Q0 q₀ * (if 3 ≤ b then p3Q0 q₀ * pascalConvQ0 q₀ (k' - a) (L - 3 - b) *
                ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) else 0) =
              ∑ b ∈ (Finset.range (L + 1)).filter (fun b => 3 ≤ b ∧ b ≤ L - 3),
                p3Q0 q₀ * (p3Q0 q₀ * pascalConvQ0 q₀ (k' - a) (L - 3 - b) *
                  ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3))) := by
            rw [show (Finset.range (L + 1)).filter (fun b => 3 ≤ b ∧ b ≤ L - 3) =
                (Finset.range (L - 3 + 1)).filter (3 ≤ ·) by
              ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.sum_filter]
            exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          rw [hr_filt, hl_filt]; exact Finset.sum_congr rfl fun b hb => by
            have ⟨hb3, _⟩ := (Finset.mem_filter.mp hb).2
            rw [show holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] =
              p3Q0 q₀ * ((1 - p3Q0 q₀) ^ (a - 1) * pascalPrimeConvQ0 q₀ (a - 1) (b - 3)) by
                unfold holdPMFQ0; simp [hb3, ha_lo]; rw [show ((b : ℤ) - 3).toNat = b - 3 by omega]; ring,
              show L - 3 - b = L - b - 3 by omega]; ring
      · rw [ite_eq_right h3L]
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        have hbL := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        by_cases hh : holdPMFQ0 q₀ ![(a : ℤ), (b : ℤ)] = 0
        · rw [hh, mul_zero]
        · exact absurd (holdPMFQ0_support hh).2.1 (by simp; omega)

theorem stopAtQ0_diag_eq_p3_pascalConvQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (j L₀ : ℕ) :
    stopAtQ0 q₀ (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] = p3Q0 q₀ * pascalConvQ0 q₀ j L₀ := by
  have h1 := sum_stopPreQ0_eq_p3_pascalConvQ0 hq0 hq1 (j + 2) (j + 1) (L₀ + 3) (by omega)
  have heq_pre : ∀ (mm R₁ R₂ : ℕ) (w : Fin 2 → ℤ), w 0 < (R₁ : ℤ) → R₁ ≤ R₂ →
      stopPreQ0 q₀ mm R₁ w = stopPreQ0 q₀ mm R₂ w := fun mm => by
    induction mm with
    | zero =>
      intro R₁ R₂ w hw hR; unfold stopPreQ0
      by_cases h0 : w = 0
      · subst h0; simp only [Pi.zero_apply] at hw
        have h1R : 1 ≤ R₁ := by omega
        simp [h1R, show 1 ≤ R₂ by omega]
      · simp [h0]
    | succ mm ihm =>
      intro R₁ R₂ w hw hR
      rw [stopPreQ0, stopPreQ0, ite_eq_left hw, ite_eq_left (by omega)]
      refine tsum_congr fun u => ?_; split_ifs with hu1
      · congr 1; exact ihm R₁ R₂ (w - u) (by simp; omega) hR
      · rfl
  have hsplit : ∀ m ∈ Finset.range (j + 1), stopPreQ0 q₀ (m + 1) (j + 2) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] =
      ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m (j + 1) w * holdPMFQ0 q₀ (![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] - w) := fun m _ => by
    rw [stopPreQ0, ite_eq_left (by simp)]
    let v : Fin 2 → ℤ := ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)]
    let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := ⟨fun w => v - w, fun u => v - u,
      fun w => by ext i; simp [sub_sub_cancel], fun u => by ext i; simp [sub_sub_cancel]⟩
    have hflip : (∑' w, stopPreQ0 q₀ m (j + 1) w * holdPMFQ0 q₀ (v - w)) =
        ∑' u, stopPreQ0 q₀ m (j + 1) (v - u) * holdPMFQ0 q₀ u := by
      rw [← e.tsum_eq (fun u => stopPreQ0 q₀ m (j + 1) (v - u) * holdPMFQ0 q₀ u)]
      exact tsum_congr fun w => by simp [e, sub_sub_cancel]
    change (∑' u, if 1 ≤ u 0 then stopPreQ0 q₀ m (j + 2) (v - u) * holdPMFQ0 q₀ u else 0) =
      ∑' w, stopPreQ0 q₀ m (j + 1) w * holdPMFQ0 q₀ (v - w)
    rw [hflip]; refine tsum_congr fun u => ?_
    by_cases hu : 1 ≤ u 0
    · rw [ite_eq_left hu]; congr 1
      have hlt : (v - u) 0 < ((j + 1 : ℕ) : ℤ) := by
        change v 0 - u 0 < ((j + 1 : ℕ) : ℤ); simp [v]; omega
      exact (heq_pre m (j + 1) (j + 2) (v - u) hlt (by omega)).symm
    · rw [ite_eq_right hu]; by_cases hh : holdPMFQ0 q₀ u = 0
      · rw [hh, mul_zero]
      · exact absurd (holdPMFQ0_support hh).1 hu
  have hzero0 : stopPreQ0 q₀ 0 (j + 2) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] = 0 := by
    have hne0 : ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] ≠ 0 := fun h => by
      have h0 := congrFun h 0; simp at h0; omega
    simp only [stopPreQ0, hne0, and_false, ↓reduceIte]
  rw [Finset.sum_range_succ', hzero0, add_zero] at h1
  simp only [Nat.succ_ne_zero, ↓reduceIte, le_add_iff_nonneg_left, Nat.zero_le, Nat.add_sub_cancel] at h1
  have hcon : (∑ m ∈ Finset.range (j + 1), stopPreQ0 q₀ (m + 1) (j + 2) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)]) =
      stopAtQ0 q₀ (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
    rw [stopAtQ0, ite_eq_left (by simp)]
    exact Finset.sum_congr rfl hsplit
  linarith

/-- **Pointwise local bound on `geomPairTupleExpectQ0 q₀ j (sum = L₀)`** from `tao_lemma_7_7_p5_stop`. -/
theorem geomPairTupleExpectQ0_sum_eq_le {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j L₀ : ℕ,
      geomPairTupleExpectQ0 q₀ j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
        7 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG (j + 1) (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hp3_lo := (p3Q0_bounds_p5 hlo hhi).1
  obtain ⟨c, C, hc, hC, hpt, _⟩ := tao_lemma_7_7_p5_stop hlo hhi
  refine ⟨c, C, hc, hC, fun j L₀ => ?_⟩
  rw [geomPairTupleExpectQ0_sum_eq_pascalConvQ0 hq0.le hq1 j L₀]
  have hdiag := stopAtQ0_diag_eq_p3_pascalConvQ0 hq0 hq1 j L₀
  have hbd := hpt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)]
  rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ j + 1))] at hbd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, sub_self, abs_zero, mul_zero,
    Real.exp_zero, mul_one] at hbd
  have hpc_nn := pascalConvQ0_nonneg hq0.le j L₀
  have hlow : (1 / 7 : ℝ) * pascalConvQ0 q₀ j L₀ ≤ stopAtQ0 q₀ (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
    rw [hdiag]; exact mul_le_mul_of_nonneg_right hp3_lo hpc_nn
  have hbd' : stopAtQ0 q₀ (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] ≤
      C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|) := by
    push_cast at hbd ⊢; exact hbd
  linarith [hlow, hbd']

/-! ## 2. Vertical Concentration After a Wall and Strip Covering for `p = 5` -/

theorem wall_symRep_preserved_p5 {n k_x l_x j : ℕ} (hk11 : 11 ≤ k_x - 2 * j) (hk : k_x ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) (hb : isBlackP5 n k_x l_x ξ)
    (hj_dx : 5 * j ≤ pointVal2P5 n k_x l_x ξ) :
    symRepAtP5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ) ξ = sgnUnitAtP5 n k_x l_x ξ ∧
      (symRepAtP5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ) ξ).natAbs % 2 = 1 ∧
      |symRepAtP5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ) ξ| < (5 : ℤ) ^ (k_x - 2 * j - 8) := by
  set d_x := pointVal2P5 n k_x l_x ξ; set l_wall := pointWallP5 n k_x l_x ξ
  set r := symRepAtP5 n k_x l_x ξ; set sgnU := sgnUnitAtP5 n k_x l_x ξ
  obtain ⟨hsgn_mul, hu_odd, _⟩ := two_pow_mul_sgnUnit_p5 (l := l_x) (by omega) hk hξ
  have hpow52 : (5 : ℤ) ^ (2 * j) ≤ (2 : ℤ) ^ d_x := by
    exact_mod_cast (show 5 ^ (2 * j) ≤ 2 ^ d_x from
      calc 5 ^ (2 * j) = 25 ^ j := by rw [pow_mul]; norm_num
        _ ≤ 32 ^ j := Nat.pow_le_pow_left (by decide) j
        _ = 2 ^ (5 * j) := by rw [show 32 = 2 ^ 5 by decide, ← pow_mul]
        _ ≤ 2 ^ d_x := Nat.pow_le_pow_right (by decide) hj_dx)
  have hsgn_bd : |sgnU| < (5 : ℤ) ^ (k_x - 2 * j - 8) := by
    have heq_r : (2 : ℤ) ^ d_x * |sgnU| = |r| := by
      have hm : (2 : ℤ) ^ d_x * sgnU = r := hsgn_mul
      rw [← hm, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) d_x)]
    have hk_eq : (5 : ℤ) ^ (k_x - 8) = (5 : ℤ) ^ (2 * j) * (5 : ℤ) ^ (k_x - 2 * j - 8) := by
      rw [← pow_add, show 2 * j + (k_x - 2 * j - 8) = k_x - 8 by omega]
    exact lt_of_mul_lt_mul_left (by nlinarith [(isBlackP5_iff_symRepAtP5.mp hb).2.2, abs_nonneg sgnU] :
      (5 : ℤ) ^ (2 * j) * |sgnU| < (5 : ℤ) ^ (2 * j) * (5 : ℤ) ^ (k_x - 2 * j - 8)) (by positivity)
  have hk2j : k_x - 2 * j ≤ n := by omega
  have : NeZero (5 ^ k_x) := neZero_five_pow k_x
  have : NeZero (5 ^ (k_x - 2 * j)) := neZero_five_pow (k_x - 2 * j)
  have hz_eq : (sgnU : ZMod (5 ^ (k_x - 2 * j))) = projMod5Pow n (k_x - 2 * j) hk2j (ξ * (halfMod5Pow n) ^ l_wall) := by
    let ψ : ZMod (5 ^ k_x) →+* ZMod (5 ^ (k_x - 2 * j)) := ZMod.castHom (pow_dvd_pow 5 (by omega)) _
    have hrz : (r : ZMod (5 ^ (k_x - 2 * j))) = projMod5Pow n (k_x - 2 * j) hk2j (ξ * (halfMod5Pow n) ^ l_x) := by
      have h1 := congrArg ψ (symRep_zmod (5 ^ k_x) (projMod5Pow n k_x hk (ξ * (halfMod5Pow n) ^ l_x)))
      rw [projMod5Pow_comp (by omega) hk, map_intCast] at h1; simpa [r, symRepAtP5, hk] using h1
    have hm : (2 : ZMod (5 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (5 ^ (k_x - 2 * j))) = (r : ZMod (5 ^ (k_x - 2 * j))) := by
      have := congrArg (Int.cast : ℤ → ZMod (5 ^ (k_x - 2 * j))) hsgn_mul; push_cast at this; exact this
    have hinv : (halfMod5Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (5 ^ (k_x - 2 * j))) ^ d_x = 1 := by
      rw [← mul_pow, mul_comm (halfMod5Pow (k_x - 2 * j)) 2]
      have h2h : (2 : ZMod (5 ^ (k_x - 2 * j))) * halfMod5Pow (k_x - 2 * j) = 1 := two_mul_halfMod5Pow (k_x - 2 * j)
      simpa only [mul_comm j 2] using (congrArg (· ^ d_x) h2h).trans (one_pow d_x)
    calc (sgnU : ZMod (5 ^ (k_x - 2 * j)))
        = ((halfMod5Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (5 ^ (k_x - 2 * j))) ^ d_x) * (sgnU : ZMod (5 ^ (k_x - 2 * j))) := by rw [hinv, one_mul]
      _ = (halfMod5Pow (k_x - 2 * j)) ^ d_x * projMod5Pow n (k_x - 2 * j) hk2j (ξ * (halfMod5Pow n) ^ l_x) := by rw [mul_assoc, hm, hrz]
      _ = _ := by rw [map_mul, map_pow, projMod5Pow_halfMod5Pow n (k_x - 2 * j) hk2j, map_mul, map_pow, projMod5Pow_halfMod5Pow n (k_x - 2 * j) hk2j]; dsimp [l_wall, pointWallP5]; rw [pow_add]; ring
  have h2small : 2 * |sgnU| < (5 : ℤ) ^ (k_x - 2 * j) := by
    rw [show (5 : ℤ) ^ (k_x - 2 * j) = 5 ^ 8 * (5 : ℤ) ^ (k_x - 2 * j - 8) by rw [← pow_add, show 8 + (k_x - 2 * j - 8) = k_x - 2 * j by omega]]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 5) (k_x - 2 * j - 8)]
  have hsym : symRepAtP5 n (k_x - 2 * j) l_wall ξ = sgnU := by
    simp only [symRepAtP5, hk2j, ↓reduceDIte]; rw [← hz_eq]; exact symRep_eq_of_abs_lt _ _ h2small
  have hu_abs : sgnU.natAbs = oddPartAtP5 n k_x l_x ξ := by dsimp [sgnU, sgnUnitAtP5, oddPartAtP5]; split_ifs <;> simp
  exact ⟨hsym, by rw [hsym, hu_abs]; exact hu_odd, by rw [hsym]; exact hsgn_bd⟩

theorem vertical_concentration_after_wall_p5 {n k₁ k₂ l_wall t₁ t₂ T S H : ℕ}
    (hk₁11 : 11 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) (hH : k₂ - k₁ ≤ H)
    (ht₁1 : 1 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂1 : 1 ≤ t₂) (ht₂T : t₂ ≤ T)
    (hS_cond : T + 3 * H ≤ S) {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val)
    (hb₁ : isBlackP5 n k₁ (l_wall + t₁) ξ) (hb₂ : isBlackP5 n k₂ (l_wall + t₂) ξ)
    (hS₁ : S ≤ pointVal2P5 n k₁ (l_wall + t₁) ξ) (hS₂ : S ≤ pointVal2P5 n k₂ (l_wall + t₂) ξ)
    (hu_odd : (symRepAtP5 n k₁ l_wall ξ).natAbs % 2 = 1)
    (hu_eq : symRepAtP5 n k₁ l_wall ξ = symRepAtP5 n k₂ l_wall ξ)
    (hu_bd : |symRepAtP5 n k₁ l_wall ξ| < (5 : ℤ) ^ (k₁ - 8)) :
    k₂ - k₁ < T := by
  have : NeZero (5 ^ k₁) := neZero_five_pow k₁; have : NeZero (5 ^ k₂) := neZero_five_pow k₂
  set u := symRepAtP5 n k₁ l_wall ξ; set r₁ := symRepAtP5 n k₁ (l_wall + t₁) ξ; set r₂ := symRepAtP5 n k₂ (l_wall + t₂) ξ
  have hk₁n : k₁ ≤ n := hk₁₂.trans hk₂n
  have hdvd1 : (5 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - u := by
    have hz : (((2 : ℤ) ^ t₁ * r₁ - u : ℤ) : ZMod (5 ^ k₁)) = 0 := by
      push_cast; exact sub_eq_zero.mpr (two_pow_shift_symRepAtP5_zmod hk₁n ξ)
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ k₁)).mp hz
  have hdvd2_5 : (5 : ℤ) ^ k₂ ∣ (2 : ℤ) ^ t₂ * r₂ - u := by
    have hz : (((2 : ℤ) ^ t₂ * r₂ - u : ℤ) : ZMod (5 ^ k₂)) = 0 := by
      push_cast; exact sub_eq_zero.mpr (by simpa [u, hu_eq] using two_pow_shift_symRepAtP5_zmod hk₂n ξ (l := l_wall) (t := t₂))
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ k₂)).mp hz
  have hdvd5 : (5 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ := by
    simpa using dvd_sub hdvd1 (dvd_trans (pow_dvd_pow 5 hk₁₂) hdvd2_5)
  have h2dvd_r : ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → S ≤ pointVal2P5 n k l ξ → (2 : ℤ) ^ S ∣ symRepAtP5 n k l ξ :=
    fun {k l} hk1 hkn hSk => by
      obtain ⟨hs, _, _⟩ := two_pow_mul_sgnUnit_p5 (l := l) hk1 hkn hξ
      rw [← hs]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hSk) _
  have hdvd2 : (2 : ℤ) ^ S ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    dvd_sub (dvd_mul_of_dvd_right (h2dvd_r (by omega) hk₁n hS₁) _) (dvd_mul_of_dvd_right (h2dvd_r (by omega) hk₂n hS₂) _)
  have hprod_dvd : (2 : ℤ) ^ S * (5 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    ((by decide : IsCoprime (2 : ℤ) 5).pow).mul_dvd hdvd2 hdvd5
  have hr1_bd := (isBlackP5_iff_symRepAtP5.mp hb₁).2.2
  have hr2_bd := (isBlackP5_iff_symRepAtP5.mp hb₂).2.2
  have hdiff_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| < (2 : ℤ) ^ S * (5 : ℤ) ^ k₁ := by
    have htri := abs_sub ((2 : ℤ) ^ t₁ * r₁) ((2 : ℤ) ^ t₂ * r₂)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t₁),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t₂)] at htri
    have h5_le : (5 : ℤ) ^ (k₂ - 8) ≤ (2 : ℤ) ^ (3 * H) * (5 : ℤ) ^ (k₁ - 8) := by
      rw [show k₂ - 8 = (k₂ - k₁) + (k₁ - 8) by omega, pow_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) (by norm_num : (5 : ℤ) ≤ 2 ^ 3) _).trans
          ((by rw [← pow_mul] : ((2 : ℤ) ^ 3) ^ (k₂ - k₁) = (2 : ℤ) ^ (3 * (k₂ - k₁))) ▸
            pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
    have h2T1 : (2 : ℤ) ^ t₁ * |r₁| ≤ (2 : ℤ) ^ T * (5 : ℤ) ^ (k₁ - 8) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) ht₁T) hr1_bd.le (abs_nonneg r₁) (by positivity)
    have h2T2 : (2 : ℤ) ^ t₂ * |r₂| ≤ (2 : ℤ) ^ T * ((2 : ℤ) ^ (3 * H) * (5 : ℤ) ^ (k₁ - 8)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) ht₂T) (hr2_bd.le.trans h5_le) (abs_nonneg r₂) (by positivity)
    have h5_8 : 2 * (5 : ℤ) ^ (k₁ - 8) < (5 : ℤ) ^ k₁ := by
      rw [show (5 : ℤ) ^ k₁ = 5 ^ 8 * (5 : ℤ) ^ (k₁ - 8) by rw [← pow_add, show 8 + (k₁ - 8) = k₁ by omega]]
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 5) (k₁ - 8)]
    have h2S : (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (3 * H)) ≤ 2 * (2 : ℤ) ^ S := calc
      (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (3 * H))
        ≤ (2 : ℤ) ^ T * (2 * (2 : ℤ) ^ (3 * H)) := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T, one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) (n := 3 * H)]
      _ = 2 * (2 : ℤ) ^ (T + 3 * H) := by rw [pow_add]; ring
      _ ≤ 2 * (2 : ℤ) ^ S := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hS_cond) (by norm_num)
    calc |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂|
        ≤ (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (3 * H)) * (5 : ℤ) ^ (k₁ - 8) := by linarith
      _ ≤ (2 * (2 : ℤ) ^ S) * (5 : ℤ) ^ (k₁ - 8) := mul_le_mul_of_nonneg_right h2S (by positivity)
      _ = (2 : ℤ) ^ S * (2 * (5 : ℤ) ^ (k₁ - 8)) := by ring
      _ < (2 : ℤ) ^ S * (5 : ℤ) ^ k₁ := mul_lt_mul_of_pos_left h5_8 (by positivity)
  have heq_zero : (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ = 0 := by
    by_contra hne
    have hda : (2 : ℤ) ^ S * (5 : ℤ) ^ k₁ ∣ |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| := by
      rcases abs_choice ((2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂) with h | h <;> [exact h.symm ▸ hprod_dvd; exact h.symm ▸ hprod_dvd.neg_right]
    linarith [Int.le_of_dvd (abs_pos.mpr hne) hda]
  have hr1_eq : (2 : ℤ) ^ t₁ * r₁ = (2 : ℤ) ^ t₂ * r₂ := sub_eq_zero.mp heq_zero
  have h5_k2_le : (5 : ℤ) ^ k₂ ≤ |(2 : ℤ) ^ t₁ * r₁ - u| := by
    rw [hr1_eq]
    have hne : (2 : ℤ) ^ t₂ * r₂ - u ≠ 0 := fun hz => by
      have heq_u : (2 : ℤ) ^ t₂ * r₂ = u := sub_eq_zero.mp hz
      have := congrArg Int.natAbs heq_u
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ t₂).natAbs = 2 ^ t₂ by
        rw [show (2 : ℤ) ^ t₂ = ((2 ^ t₂ : ℕ) : ℤ) by push_cast; rfl]; exact Int.natAbs_natCast _] at this
      have : 2 ∣ u.natAbs := dvd_trans (dvd_pow_self 2 (by omega : t₂ ≠ 0)) ⟨r₂.natAbs, this.symm⟩
      omega
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases abs_choice ((2 : ℤ) ^ t₂ * r₂ - u) with h | h
      · exact h.symm ▸ hdvd2_5
      · exact h.symm ▸ hdvd2_5.neg_right)
  have hup : |(2 : ℤ) ^ t₁ * r₁ - u| < ((2 : ℤ) ^ T + 1) * (5 : ℤ) ^ (k₁ - 8) := by
    have htri := abs_sub ((2 : ℤ) ^ t₁ * r₁) u
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t₁)] at htri
    have hm1 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ht₁T) hr1_bd.le (abs_nonneg r₁) (by positivity)
    linarith
  by_contra hge; push Not at hge
  have h5T : (2 : ℤ) ^ T + 1 ≤ (5 : ℤ) ^ (k₂ - k₁) := by
    have h1 : (2 : ℤ) ^ T ≤ (4 : ℤ) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
    have h2 : (4 : ℤ) ^ T + 1 ≤ (5 : ℤ) ^ T := by
      cases hT : T with
      | zero => omega
      | succ m =>
        clear hT ht₁T ht₂T hS_cond hup hge h1
        induction m with
        | zero => norm_num
        | succ m ih =>
          calc (4 : ℤ) ^ (m + 1 + 1) + 1 = 4 * (4 : ℤ) ^ (m + 1) + 1 := by rw [pow_succ]; ring
            _ ≤ 5 * ((4 : ℤ) ^ (m + 1) + 1) := by linarith [pow_pos (by norm_num : (0 : ℤ) < 4) (m + 1)]
            _ ≤ 5 * (5 : ℤ) ^ (m + 1) := by linarith
            _ = (5 : ℤ) ^ (m + 1 + 1) := by rw [pow_succ]; ring
    exact (by linarith : (2 : ℤ) ^ T + 1 ≤ (5 : ℤ) ^ T).trans (pow_le_pow_right₀ (by norm_num) hge)
  have h5k2 : ((2 : ℤ) ^ T + 1) * (5 : ℤ) ^ (k₁ - 8) ≤ (5 : ℤ) ^ k₂ := by
    rw [show k₂ = (k₂ - k₁) + k₁ by omega, pow_add]
    exact mul_le_mul h5T (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  linarith

def badStripSetP5 (n k_x l_x T D_y j_lo j_hi : ℕ) (ξ : ZMod (5 ^ n)) : Finset ℕ :=
  (Finset.Icc j_lo j_hi).filter fun j =>
    ∃ t ∈ Finset.Icc 1 T,
      isBlackP5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ + t) ξ ∧
        D_y ≤ pointVal2P5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ + t) ξ

def stripHitEvP5 (n k_x l_x T C_max D_y j_lo j_hi : ℕ) (ξ : ZMod (5 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧
    ∃ j ∈ badStripSetP5 n k_x l_x T D_y j_lo j_hi ξ,
      ∃ t ∈ Finset.Icc 1 T, (rem.take j).sum = pointVal2P5 n k_x l_x ξ + t

theorem strip_hit_prob_le_p5 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {n k_x l_x T C_max D_y m_rem j_lo j_hi : ℕ} {ξ : ZMod (5 ^ n)}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h12D : 12 ≤ D_y)
    (hstep : j_hi - j_lo ≤ D_y / 12) (hjm : j_hi ≤ m_rem) (hm11 : 2 * m_rem + 11 ≤ k_x)
    (hj_lo_dx : pointVal2P5 n k_x l_x ξ / 12 ≤ j_lo) (hj_hi_dx : 5 * j_hi ≤ pointVal2P5 n k_x l_x ξ)
    (hξ : ¬ 5 ∣ ξ.val) (hb : isBlackP5 n k_x l_x ξ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpectQ0 q₀ j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      7 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * taoG (j + 1) (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
      if stripHitEvP5 n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
      14 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2P5 n k_x l_x ξ / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set d_x := pointVal2P5 n k_x l_x ξ; set Bset := badStripSetP5 n k_x l_x T D_y j_lo j_hi ξ
  by_cases hne : Bset.Nonempty
  · set j₀ := Bset.min' hne; have hj₀_mem := Finset.min'_mem Bset hne
    have hj₀_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
    let L_win : Finset ℕ := Finset.Icc (d_x + 1 - T * C_max) (d_x + T)
    have hL_card : L_win.card ≤ T * (C_max + 1) := by rw [Nat.card_Icc, show T * (C_max + 1) = T * C_max + T by ring]; omega
    have hmono : geomPairTupleExpectQ0 q₀ m_rem (fun rem => if stripHitEvP5 n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpectQ0 q₀ m_rem (fun rem => ∑ L₀ ∈ L_win, if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) :=
      geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_rem ((L_win.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => by
          by_cases hcond : stripHitEvP5 n k_x l_x T C_max D_y j_lo j_hi ξ rem
          · simp only [hcond, ↓reduceIte]
            rcases hcond with ⟨hsm, j, hj_mem, t, ht_mem, hsum_j⟩
            have hj_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
            have hj₀_le_j : j₀ ≤ j := Finset.min'_le Bset j hj_mem
            have hj_diff : j - j₀ < T := by
              rcases (Finset.mem_filter.mp hj₀_mem).2 with ⟨t₁, ht₁, hb₁, hS₁⟩
              rcases (Finset.mem_filter.mp hj_mem).2 with ⟨t₂, ht₂, hb₂, hS₂⟩
              have hw1 := wall_symRep_preserved_p5 (by omega : 11 ≤ k_x - 2 * j) hk hξ hb (by omega)
              have hw2 := wall_symRep_preserved_p5 (by omega : 11 ≤ k_x - 2 * j₀) hk hξ hb (by omega)
              have hvc := vertical_concentration_after_wall_p5 (k₁ := k_x - 2 * j) (k₂ := k_x - 2 * j₀)
                (l_wall := pointWallP5 n k_x l_x ξ) (t₁ := t₂) (t₂ := t₁) (T := T) (S := D_y) (H := 2 * (D_y / 12))
                (by omega) (by omega) (by omega) (by omega) (Finset.mem_Icc.mp ht₂).1 (Finset.mem_Icc.mp ht₂).2
                (Finset.mem_Icc.mp ht₁).1 (Finset.mem_Icc.mp ht₁).2 (by omega) hξ hb₂ hb₁ hS₂ hS₁
                hw1.2.1 (hw1.1.trans hw2.1.symm) hw1.2.2
              omega
            have hdrop_le : ((rem.drop j₀).take (j - j₀)).sum ≤ T * C_max :=
              (List.sum_le_length_nsmul _ C_max fun x hx => hsm x (List.mem_of_mem_drop (List.mem_of_mem_take hx))).trans
                (by
                  rw [smul_eq_mul]
                  exact Nat.mul_le_mul_right C_max
                    ((List.length_take_le (j - j₀) (rem.drop j₀)).trans hj_diff.le))
            have htake_eq : (rem.take j).sum = (rem.take j₀).sum + ((rem.drop j₀).take (j - j₀)).sum := by
              have h1 : rem.take (j₀ + (j - j₀)) = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) := List.take_add
              rw [Nat.add_sub_cancel' hj₀_le_j] at h1; rw [h1, List.sum_append]
            have ht_bd := Finset.mem_Icc.mp ht_mem
            exact (by simp : (1 : ℝ) ≤ if (rem.take j₀).sum = (rem.take j₀).sum then 1 else 0).trans
              (Finset.single_le_sum (f := fun L₀ => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          · simp only [hcond, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num).trans (by simp))
    have hsum_le := hmono.trans (geomPairTupleExpectQ0_finset_sum_le hq0 hq1 L_win m_rem _
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hterm_le : ∀ L₀ ∈ L_win, geomPairTupleExpectQ0 q₀ m_rem (fun rem => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
        14 * C * ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := fun L₀ _ => by
      have htk := geomPairTupleExpectQ0_take hq0 hq1 j₀ m_rem (hj₀_bd.2.trans hjm) (fun l => if l.sum = L₀ then (1 : ℝ) else 0)
      rw [htk]
      have hG2 : taoG (j₀ + 1) (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j₀ + 1 : ℕ) : ℝ)|) ≤ 2 := by
        unfold taoG; rw [ite_eq_right (Nat.succ_ne_zero j₀)]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j₀ + 1 : ℕ) : ℝ)|) ^ 2 / ((j₀ + 1 : ℕ) : ℝ))),
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (c * |(L₀ + 3 : ℝ) - (2 / (1 - q₀)) * ((j₀ + 1 : ℕ) : ℝ)|)))]
      have hrp := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (by omega : d_x / 12 + 1 ≤ j₀ + 1) : ((d_x / 12 : ℕ) : ℝ) + 1 ≤ (j₀ + 1 : ℝ)) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hpt' := hpt j₀ L₀
      calc _ ≤ 7 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * 2 := hpt'.trans (mul_le_mul_of_nonneg_left hG2 (mul_nonneg (by linarith only [hC]) (Real.rpow_nonneg (by positivity) _)))
        _ = 14 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrp (by linarith only [hC])
    exact (hsum_le.trans (Finset.sum_le_card_nsmul _ _ _ hterm_le)).trans (by
      rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hL_card : (L_win.card : ℝ) ≤ ((T * (C_max + 1) : ℕ) : ℝ))
        (mul_nonneg (by linarith only [hC]) (Real.rpow_nonneg (by positivity) _))).trans_eq (by ring))
  · have hzero : geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
        if stripHitEvP5 n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) = 0 := by
      have hc := geomPairTupleExpectQ0_congr_len q₀ m_rem
        (fun rem => if stripHitEvP5 n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0)
        (fun _ => 0) fun rem _ _ => ite_eq_right fun ⟨_, j, hj, _⟩ => by
          have hemp : Bset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hjb : j ∈ Bset := hj
          rw [hemp] at hjb; exact Finset.notMem_empty j hjb
      exact hc.trans (geomPairTupleExpectQ0_const hq0 hq1 m_rem 0)
    rw [hzero]
    exact mul_nonneg (mul_nonneg (by linarith only [hC]) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by positivity) _)

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5RenewalAndStrip.lean | Approved | 2026-12-28 -/
