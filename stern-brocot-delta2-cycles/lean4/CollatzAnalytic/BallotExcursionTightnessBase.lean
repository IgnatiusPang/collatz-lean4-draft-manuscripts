/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.ExactTwoSidedBallotOrderBase

/-!
# Uniform Ballot Excursion Carry-Ratio Tightness (`#610` Base 4A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the actual
unweighted Collatz strict-ballot tree `C_L`:
1. Exact prefix-suffix decomposition of `finWordC L w / 3 ^ finOnes L w`, elementary convergent
   sums, and prefix-suffix splitting bijection `card_ballot_bit_true_split`.
2. **Theorem 4A (`uniform_ballot_excursion_carry_ratio_expectation_le`):** Uniform upper bound
   `E_{C_L}[C_L / 3^{m_L}] ≤ C_exc` for all `L ≥ 1`, plus Markov corollary
   `almost_all_sharp_adelic_zero_wrap_coupling`.

Honest scope: does **not** clear permanent boundary spikes `3^{m_0 - O(1)}` on pruned depths,
cross `#595`'s linear `δ = 0.06` `L^2` ceiling (`96.693%`), or close `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`
on `C_L^{aper}`.
-/

namespace CollatzAnalytic.BallotExcursionTightnessBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.ExactTwoSidedBallotOrderBase

/-! ## 1. Exact Carry-Ratio Expansion & Elementary Convergent Sums -/

/-- Exact telescoping expansion of `wordC k f / 3 ^ onesTotal k f`. -/
lemma wordC_div_three_pow_eq_sum (k : ℕ) (f : ℕ → Bool) :
    (wordC k f : ℝ) / (3 : ℝ) ^ onesTotal k f =
      ∑ t ∈ Finset.range k,
        if f t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t f + 1) else 0 := by
  induction k with
  | zero => simp [wordC, onesTotal]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, wordC_succ, onesTotal_succ]
      cases hfk : f k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      | true =>
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
            pow_succ]
          have hne : (3 : ℝ) ^ onesTotal k f ≠ 0 := by positivity
          field_simp [hne]

/-- Corollary for finite words `w : Fin L → Bool`. -/
lemma finWordC_div_three_pow_eq_sum (L : ℕ) (w : Fin L → Bool) :
    (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w =
      ∑ t ∈ Finset.range L,
        if extWord L w t = true then
          (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1)
        else 0 :=
  wordC_div_three_pow_eq_sum L (extWord L w)

/-- Telescoping upper bound `∑_{k=0}^{N-1} 1 / ((k + 1) √(k + 1)) ≤ 3`. -/
lemma sum_inv_mul_sqrt_le_three (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ≤ 3 := by
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) ≤
        3 - 2 / Real.sqrt ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep : 1 / ((((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) ≤
            2 / Real.sqrt ((n : ℝ) + 1) - 2 / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := by
          set a := Real.sqrt ((n : ℝ) + 1)
          set b := Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)
          have ha : 0 < a := by positivity
          have hb : 0 < b := by positivity
          have ha2 : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hb2 : b ^ 2 = ((n + 1 : ℕ) : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hdiff : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
          have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
          rw [show ((((n + 1 : ℕ) : ℝ) + 1) * b) = b ^ 3 by rw [← hb2]; ring]
          rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          have hfac : 2 * (b - a) * (b + a) = 2 := by nlinarith only [hdiff]
          have hmul : 2 * (b - a) * b ^ 3 ≥ 1 * (a * b) := by
            have hb_ge1 : (1 : ℝ) ≤ b := Real.le_sqrt_of_sq_le (by push_cast; linarith)
            have hba_eq : 2 * (b - a) = 2 / (b + a) := by
              field_simp [show b + a ≠ 0 by positivity]; linarith
            have hb3 : 2 * b ^ 3 ≥ (b + a) * (a * b) := by
              have hb2_ge : b ^ 2 ≥ a * b := by nlinarith only [hab, hb]
              have h2b : 2 * b ≥ b + a := by linarith
              nlinarith only [hb2_ge, h2b, hb, ha]
            rw [hba_eq, div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
            linarith
          nlinarith only [hmul]
        linarith
  cases N with
  | zero => simp
  | succ n =>
      have h := htel n
      have hnn : 0 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
      linarith

/-- Symmetric `3/2`-convolution bound for `L ≥ 2`. -/
lemma sum_split_three_halves_le {L : ℕ} (hL : 2 ≤ L) :
    ∑ t ∈ Finset.Ico 1 L,
        1 / ((((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
             (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) ≤
      36 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun t =>
    1 / ((((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
         (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ)))
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 L) (fun t => 2 * t ≤ L) f).symm
  rw [hpart]
  have hscale : ∀ x : ℕ, (L + 1 : ℕ) ≤ 3 * x →
      1 / ((x : ℝ) * Real.sqrt (x : ℝ)) ≤ 6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
    intro x hx
    have hxr : ((L : ℝ) + 1) ≤ 3 * (x : ℝ) := by exact_mod_cast hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ 2 * Real.sqrt (x : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hx_pos.le]; linarith
    nlinarith only [hxr, hsq, Real.sqrt_nonneg ((L : ℝ) + 1), Real.sqrt_nonneg (x : ℝ), hx_pos]
  have hleft : ∑ t ∈ (Finset.Ico 1 L).filter (fun t => 2 * t ≤ L), f t ≤
      18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
    calc _ ≤ ∑ t ∈ (Finset.Ico 1 L).filter (fun t => 2 * t ≤ L),
              (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
                (1 / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have h2t : 2 * t ≤ L := (Finset.mem_filter.mp ht).2
            have hs := hscale (L - t) (by omega)
            have hmul_eq : f t = (1 / (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) *
                (1 / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) := by
              dsimp only [f]; rw [one_div_mul_one_div, mul_comm]
            rw [hmul_eq]
            exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
            ∑ t ∈ Finset.range L, 1 / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2)
              (fun _ _ _ => by positivity)
      _ ≤ (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * 3 :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three L) (by positivity)
      _ = 18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by ring
  have hright : ∑ t ∈ (Finset.Ico 1 L).filter (fun t => ¬ 2 * t ≤ L), f t ≤
      18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
    set R := (Finset.Ico 1 L).filter (fun t => ¬ 2 * t ≤ L)
    calc _ ≤ ∑ t ∈ R,
              (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
                (1 / ((((L - t - 1 : ℕ) : ℝ) + 1) * Real.sqrt (((L - t - 1 : ℕ) : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hlt : t < L := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
            have h2t : L < 2 * t := not_le.mp (Finset.mem_filter.mp ht).2
            have hs := hscale (t + 1) (by omega)
            have hsub_eq : (((L - t - 1 : ℕ) : ℝ) + 1) = ((L - t : ℕ) : ℝ) := by
              have : L - t - 1 + 1 = L - t := by omega
              exact_mod_cast this
            have hmul_eq : f t = (1 / (((t + 1 : ℕ) : ℝ) * Real.sqrt ((t + 1 : ℕ) : ℝ))) *
                (1 / ((((L - t - 1 : ℕ) : ℝ) + 1) * Real.sqrt (((L - t - 1 : ℕ) : ℝ) + 1))) := by
              dsimp only [f]; rw [hsub_eq, Nat.cast_add, Nat.cast_one, one_div_mul_one_div]
            rw [hmul_eq]
            exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
            ∑ t ∈ R, 1 / ((((L - t - 1 : ℕ) : ℝ) + 1) * Real.sqrt (((L - t - 1 : ℕ) : ℝ) + 1)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
            ∑ k ∈ Finset.range L, 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : Set.InjOn (fun t => L - t - 1) (R : Set ℕ) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha1 : 1 ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
              have ha2 : a < L := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
              have hb1 : 1 ≤ b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
              have hb2 : b < L := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
              omega
            rw [← Finset.sum_image (f := fun k : ℕ => 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))) hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
            have ht_ge : 1 ≤ t := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
            have ht_lt : t < L := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
            exact Finset.mem_range.mpr (by omega)
      _ ≤ (6 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * 3 :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three L) (by positivity)
      _ = 18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by ring
  have hsum18 : 18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) +
      18 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) =
      36 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by ring
  exact (add_le_add hleft hright).trans hsum18.le

/-- Exact telescoping bound `∑_{d=0}^{N-1} (d + 2)(d + 3) / 3^{d+1} ≤ 5`. -/
lemma sum_quad_three_pow_le (N : ℕ) :
    ∑ d ∈ Finset.range N, ((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1) ≤ 5 := by
  have htel : ∀ n : ℕ,
      ∑ d ∈ Finset.range n, ((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1) =
        19 / 4 - ((n : ℝ) ^ 2 / 2 + 3 * (n : ℝ) + 19 / 4) / (3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ (3 : ℝ) n]
        push_cast
        have hne : (3 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hne]; ring
  rw [htel N]
  have hnn : 0 ≤ ((N : ℝ) ^ 2 / 2 + 3 * (N : ℝ) + 19 / 4) / (3 : ℝ) ^ N := by positivity
  linarith

/-- Exact prefix-suffix splitting bijection when bit `t` is `true` (`1 ≤ t < L`). -/
lemma card_ballot_bit_true_split {L t m mL : ℕ} (htL : t < L) :
    ((ballotFinset 0 0 L).filter (fun w =>
      extWord L w t = true ∧ onesTotal t (extWord L w) = m ∧ finOnes L w = mL)).card =
    ballotPrefixCount t m * ballotSegmentCount (t + 1) (m + 1) (L - (t + 1)) mL := by
  set P := (ballotFinset 0 0 t).filter (fun u => finOnes t u = m)
  set Q := (Finset.univ : Finset (Fin (L - (t + 1)) → Bool)).filter (fun v =>
    (∀ k : Fin (L - (t + 1)),
      2 ^ (t + 1 + k.val + 1) < 3 ^ (m + 1 + onesTotal (k.val + 1) (extWord (L - (t + 1)) v))) ∧
    m + 1 + finOnes (L - (t + 1)) v = mL)
  change _ = P.card * Q.card
  rw [← Finset.card_product]
  have hones_pref : ∀ (w : Fin L → Bool) (k : ℕ), k ≤ t →
      onesTotal k (extWord t (fun i : Fin t => w ⟨i.val, by omega⟩)) =
      onesTotal k (extWord L w) := by
    intro w k hk
    induction k with
    | zero => simp [onesTotal]
    | succ k ih =>
        rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
        simp [extWord, show k < t by omega, show k < L by omega]
  have hones_suf : ∀ (w : Fin L → Bool) (k : ℕ), k ≤ L - (t + 1) →
      onesTotal (t + 1 + k) (extWord L w) =
        onesTotal (t + 1) (extWord L w) +
        onesTotal k (extWord (L - (t + 1)) (fun i : Fin (L - (t + 1)) => w ⟨t + 1 + i.val, by omega⟩)) := by
    intro w k hk
    induction k with
    | zero => simp [onesTotal]
    | succ k ih =>
        have hk1 : k < L - (t + 1) := by omega
        have hk2 : t + 1 + k < L := by omega
        have hbit : extWord L w (t + 1 + k) =
            extWord (L - (t + 1)) (fun i : Fin (L - (t + 1)) => w ⟨t + 1 + i.val, by omega⟩) k := by
          simp [extWord, hk1, hk2]
        rw [show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega,
          onesTotal_succ (t + 1 + k), ih (by omega), onesTotal_succ k, hbit]
        exact Nat.add_assoc _ _ _
  refine Finset.card_bij
    (fun w _ => (fun i : Fin t => w ⟨i.val, by omega⟩,
                 fun i : Fin (L - (t + 1)) => w ⟨t + 1 + i.val, by omega⟩)) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwB, hbt, hm, hmL⟩
    have hw_bal : ∀ s : Fin L, 2 ^ (s.val + 1) < 3 ^ onesTotal (s.val + 1) (extWord L w) := by
      simpa [ballotFinset, IsShiftedStrictBallot, zero_add] using hwB
    have hmt1 : onesTotal (t + 1) (extWord L w) = m + 1 := by
      rw [onesTotal_succ, hbt, hm]; simp
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add]
      intro s
      rw [hones_pref w (s.val + 1) (by omega)]
      exact hw_bal ⟨s.val, by omega⟩
    · unfold finOnes; rw [hones_pref w t le_rfl, hm]
    · intro k
      have hk := hw_bal ⟨t + 1 + k.val, by omega⟩
      have hs := hones_suf w (k.val + 1) (by omega)
      rw [hmt1] at hs
      simpa only [hs, show t + 1 + k.val + 1 = t + 1 + (k.val + 1) by omega] using hk
    · unfold finOnes
      have hs := hones_suf w (L - (t + 1)) le_rfl
      rw [hmt1, show t + 1 + (L - (t + 1)) = L by omega] at hs
      change m + 1 + onesTotal (L - (t + 1)) _ = mL
      rw [← hs]; exact hmL
  · intro w₁ hw₁ w₂ hw₂ heq
    have hb1 := (Finset.mem_filter.mp hw₁).2.1
    have hb2 := (Finset.mem_filter.mp hw₂).2.1
    have hp := congrArg Prod.fst heq
    have hq := congrArg Prod.snd heq
    funext i
    by_cases h1 : i.val < t
    · exact congrFun hp ⟨i.val, h1⟩
    · by_cases h2 : i.val = t
      · have he1 : w₁ i = true := by
          have : extWord L w₁ t = true := hb1
          simp only [extWord, htL, ↓reduceDIte] at this
          convert this using 2; exact Fin.ext h2
        have he2 : w₂ i = true := by
          have : extWord L w₂ t = true := hb2
          simp only [extWord, htL, ↓reduceDIte] at this
          convert this using 2; exact Fin.ext h2
        rw [he1, he2]
      · have hj : i.val - (t + 1) < L - (t + 1) := by omega
        have := congrFun hq ⟨i.val - (t + 1), hj⟩
        simpa [show t + 1 + (i.val - (t + 1)) = i.val by omega] using this
  · rintro ⟨u, v⟩ huv
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases Finset.mem_filter.mp hu with ⟨huB, hum⟩
    rcases Finset.mem_filter.mp hv with ⟨_, hvB, hvm⟩
    let w : Fin L → Bool := fun i =>
      if h1 : i.val < t then u ⟨i.val, h1⟩
      else if h2 : i.val = t then true
      else v ⟨i.val - (t + 1), by omega⟩
    have hw_pref : (fun i : Fin t => w ⟨i.val, by omega⟩) = u := by
      funext i; dsimp only [w]; simp [i.isLt]
    have hw_suf : (fun i : Fin (L - (t + 1)) => w ⟨t + 1 + i.val, by omega⟩) = v := by
      funext i; dsimp only [w]
      have h1 : ¬ (t + 1 + i.val < t) := by omega
      have h2 : ¬ (t + 1 + i.val = t) := by omega
      simp [h1, h2]
    have hw_bit : extWord L w t = true := by
      simp only [extWord, htL, ↓reduceDIte]; dsimp only [w]; simp
    have hw_m : onesTotal t (extWord L w) = m := by
      rw [← hones_pref w t le_rfl, hw_pref]; exact hum
    have hw_mt1 : onesTotal (t + 1) (extWord L w) = m + 1 := by
      rw [onesTotal_succ, hw_bit, hw_m]; simp
    have hw_mL : finOnes L w = mL := by
      unfold finOnes
      have hs := hones_suf w (L - (t + 1)) le_rfl
      rw [hw_mt1, hw_suf, show t + 1 + (L - (t + 1)) = L by omega] at hs
      rw [hs]; exact hvm
    have hw_bal : w ∈ ballotFinset 0 0 L := by
      simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add]
      intro s
      by_cases h1 : s.val < t
      · have hs := (Finset.mem_filter.mp huB).2 ⟨s.val, h1⟩
        simp only [zero_add] at hs
        have hp := hones_pref w (s.val + 1) (by omega)
        rw [hw_pref] at hp; rw [← hp]; exact hs
      · by_cases h2 : s.val = t
        · rw [h2, hw_mt1]
          by_cases ht0 : t = 0
          · subst ht0; simp [show m = 0 by rw [← hw_m]; simp [onesTotal]]
          · have hprev := (Finset.mem_filter.mp huB).2 ⟨t - 1, by omega⟩
            simp only [zero_add, show t - 1 + 1 = t by omega] at hprev
            change 2 ^ t < 3 ^ finOnes t u at hprev
            rw [hum] at hprev
            rw [pow_succ 2 t, pow_succ 3 m]; omega
        · have hj : s.val - (t + 1) < L - (t + 1) := by omega
          have hvk := hvB ⟨s.val - (t + 1), hj⟩
          have hs := hones_suf w (s.val - (t + 1) + 1) (by omega)
          rw [hw_mt1, hw_suf] at hs
          have hidx1 : t + 1 + (s.val - (t + 1) + 1) = s.val + 1 := by omega
          have hidx2 : t + 1 + (s.val - (t + 1)) + 1 = s.val + 1 := by omega
          rw [hidx1] at hs; rw [hidx2] at hvk
          rwa [hs]
    exact ⟨w, Finset.mem_filter.mpr ⟨hw_bal, hw_bit, hw_m, hw_mL⟩, Prod.ext hw_pref hw_suf⟩

/-! ## 2. Theorem 4A: Uniform Excursion Tightness & Almost-All Sharp Adelic Coupling -/

/-- Explicit finite uniform excursion constant for `E_{C_L}[C_L / 3^{m_L}]`. -/
def cExcursionConst : ℝ :=
  1 + 64000000 * 7680000 * 5 * 27 * 36 * 24

/-- **Theorem 4A (`0` Axioms, Uniform Ballot Excursion Carry-Ratio Tightness):**
For every `L ≥ 1`, `(∑_{w ∈ C_L} finWordC L w / 3 ^ finOnes L w) / |C_L| ≤ cExcursionConst`. -/
theorem uniform_ballot_excursion_carry_ratio_expectation_le :
    ∃ C_exc : ℝ, 0 < C_exc ∧ ∀ L : ℕ, 1 ≤ L →
      (∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w) /
        (ballotCount 0 0 L : ℝ) ≤ C_exc := by
  refine ⟨cExcursionConst, by unfold cExcursionConst; norm_num, fun L hL => ?_⟩
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  by_cases hL1 : L = 1
  · subst hL1
    rw [div_le_iff₀ hcnt_pos]
    calc _ ≤ ∑ _w ∈ ballotFinset 0 0 1, (1 : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [finWordC_div_three_pow_eq_sum, Finset.sum_range_one]
            cases extWord 1 w 0
            · simp
            · simp [onesTotal]; norm_num
      _ = (ballotCount 0 0 1 : ℝ) := by simp [ballotCount]
      _ ≤ cExcursionConst * (ballotCount 0 0 1 : ℝ) := by
            have : (1 : ℝ) ≤ cExcursionConst := by unfold cExcursionConst; norm_num
            nlinarith only [this, hcnt_pos]
  · have hL2 : 2 ≤ L := by omega
    rw [div_le_iff₀ hcnt_pos]
    have hswap : ∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w =
        ∑ t ∈ Finset.range L, ∑ w ∈ ballotFinset 0 0 L,
          if extWord L w t = true then
            (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1)
          else 0 := by
      simp_rw [finWordC_div_three_pow_eq_sum]; exact Finset.sum_comm
    rw [hswap, show Finset.range L = insert 0 (Finset.Ico 1 L) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have ht0 : ∑ w ∈ ballotFinset 0 0 L,
        (if extWord L w 0 = true then (2 : ℝ) ^ 0 / (3 : ℝ) ^ (onesTotal 0 (extWord L w) + 1) else 0) ≤
        (ballotCount 0 0 L : ℝ) := by
      calc _ ≤ ∑ _w ∈ ballotFinset 0 0 L, (1 : ℝ) := by
              refine Finset.sum_le_sum fun w _ => ?_
              cases extWord L w 0
              · simp
              · simp [onesTotal]; norm_num
        _ = (ballotCount 0 0 L : ℝ) := by simp [ballotCount]
    set p := alphaCollatz
    set q := 1 - p
    set m0 := ballotMinM L
    have hp_pos : 0 < p := alphaCollatz_pos
    have hq_pos : 0 < q := by linarith [alphaCollatz_lt_one]
    have hwt0_pos : 0 < p ^ m0 * q ^ (L - m0) := mul_pos (pow_pos hp_pos m0) (pow_pos hq_pos _)
    have hterm_t : ∀ t ∈ Finset.Ico 1 L,
        p ^ m0 * q ^ (L - m0) * ∑ w ∈ ballotFinset 0 0 L,
          (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) ≤
        (64000000 * 7680000 * 5 * 27) /
          ((((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
           (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have htL : t < L := (Finset.mem_Ico.mp ht).2
      set mt := ballotMinM t
      have hmt_le_t : mt ≤ t := ballotMinM_le_self_of_pos ht1
      have hm0_le_L : m0 ≤ L := ballotMinM_le_self_of_pos hL
      have hpart_t : ∑ w ∈ ballotFinset 0 0 L,
          (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) =
          ∑ d ∈ Finset.range (t - mt + 1), ∑ dL ∈ Finset.range (L - m0 + 1),
            ((ballotPrefixCount t (mt + d) *
              ballotSegmentCount (t + 1) (mt + d + 1) (L - (t + 1)) (m0 + dL) : ℕ) : ℝ) *
              ((2 : ℝ) ^ t / (3 : ℝ) ^ (mt + d + 1)) := by
        have hfilt : ∑ w ∈ ballotFinset 0 0 L,
            (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) =
            ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => extWord L w t = true),
              (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) :=
          (Finset.sum_filter _ _).symm
        rw [hfilt]
        have hbi : (ballotFinset 0 0 L).filter (fun w => extWord L w t = true) =
            (Finset.range (t - mt + 1)).biUnion (fun d =>
              (Finset.range (L - m0 + 1)).biUnion (fun dL =>
                (ballotFinset 0 0 L).filter (fun w =>
                  extWord L w t = true ∧ onesTotal t (extWord L w) = mt + d ∧ finOnes L w = m0 + dL))) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hwB, hbt⟩
            have hwt := (Finset.mem_filter.mp hwB).2 ⟨t - 1, by omega⟩
            have hmt_le : mt ≤ onesTotal t (extWord L w) :=
              ballotMinM_le_of_lt (by simpa [zero_add, show t - 1 + 1 = t by omega] using hwt)
            have ht_le : onesTotal t (extWord L w) ≤ t := onesTotal_le_len_seg t _
            have hwL := (Finset.mem_filter.mp hwB).2 ⟨L - 1, by omega⟩
            have hm0_le : m0 ≤ finOnes L w :=
              ballotMinM_le_of_lt (by simpa [finOnes, zero_add, show L - 1 + 1 = L by omega] using hwL)
            have hL_le : finOnes L w ≤ L := onesTotal_le_len_seg L _
            exact ⟨onesTotal t (extWord L w) - mt, by omega,
              finOnes L w - m0, by omega, hwB, hbt, by omega, by omega⟩
          · rintro ⟨_, _, _, _, hwB, hbt, _, _⟩; exact ⟨hwB, hbt⟩
        rw [hbi, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun dL _ => ?_
            have hconst : ∀ w ∈ (ballotFinset 0 0 L).filter (fun w =>
                extWord L w t = true ∧ onesTotal t (extWord L w) = mt + d ∧ finOnes L w = m0 + dL),
                (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) =
                (2 : ℝ) ^ t / (3 : ℝ) ^ (mt + d + 1) := fun w hw => by
              rw [(Finset.mem_filter.mp hw).2.2.1]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
              card_ballot_bit_true_split htL]
          · intro a _ b _ hne
            exact Finset.disjoint_left.mpr fun w h1 h2 => hne (by
              have := (Finset.mem_filter.mp h1).2.2.2
              have := (Finset.mem_filter.mp h2).2.2.2; omega)
        · intro a _ b _ hne
          refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
          rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hw1⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hw2⟩
          have := (Finset.mem_filter.mp hw1).2.2.1
          have := (Finset.mem_filter.mp hw2).2.2.1; omega
      rw [hpart_t, Finset.mul_sum]
      set Dden : ℝ := (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
          (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))
      have hterm_dd : ∀ d ∈ Finset.range (t - mt + 1), ∀ dL ∈ Finset.range (L - m0 + 1),
          p ^ m0 * q ^ (L - m0) *
            (((ballotPrefixCount t (mt + d) *
              ballotSegmentCount (t + 1) (mt + d + 1) (L - (t + 1)) (m0 + dL) : ℕ) : ℝ) *
              ((2 : ℝ) ^ t / (3 : ℝ) ^ (mt + d + 1))) ≤
          (64000000 * 7680000 / Dden) *
            (((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1)) *
            (((dL : ℝ) + 2) * ((2 : ℝ) / 3) ^ dL) := by
        intro d hd dL hdL
        set m := mt + d
        set mL := m0 + dL
        have hm_le_t : m ≤ t := by have := Finset.mem_range.mp hd; omega
        have hmL_le_L : mL ≤ L := by have := Finset.mem_range.mp hdL; omega
        by_cases hvalid : m + 1 ≤ mL ∧ mL - (m + 1) ≤ L - (t + 1)
        · have hbal_t : 2 ^ t < 3 ^ m :=
            lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM t) (Nat.pow_le_pow_right (by decide) (by omega))
          have hbal_L : 2 ^ L < 3 ^ mL :=
            lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM L) (Nat.pow_le_pow_right (by decide) (by omega))
          have hbal_t1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
            rw [pow_succ 2 t, pow_succ 3 m]; omega
          have hpref := weighted_ballotPrefixCount_le ht1 hbal_t hm_le_t
          have hseg := weighted_ballotSegmentCount_le (t₀ := t + 1) (m₀ := m + 1)
            (N := L - (t + 1)) (m₁ := mL) hvalid.1 hvalid.2
            (sub_pos.mpr ((two_pow_lt_three_pow_iff_alpha_mul_lt (t + 1) (m + 1)).mp hbal_t1))
            (by rw [show t + 1 + (L - (t + 1)) = L by omega]
                exact sub_pos.mpr ((two_pow_lt_three_pow_iff_alpha_mul_lt L mL).mp hbal_L))
          have hratio_3 : (2 : ℝ) ^ t / (3 : ℝ) ^ (m + 1) ≤ 1 / (3 : ℝ) ^ (d + 1) := by
            have hlt_r : (2 : ℝ) ^ t ≤ (3 : ℝ) ^ mt := by
              exact_mod_cast (two_pow_lt_three_pow_ballotMinM t).le
            rw [show m + 1 = mt + (d + 1) by omega, pow_add 3 mt (d + 1)]
            calc (2 : ℝ) ^ t / ((3 : ℝ) ^ mt * (3 : ℝ) ^ (d + 1))
                ≤ (3 : ℝ) ^ mt / ((3 : ℝ) ^ mt * (3 : ℝ) ^ (d + 1)) :=
                  div_le_div_of_nonneg_right hlt_r (by positivity)
              _ = 1 / (3 : ℝ) ^ (d + 1) := by field_simp [show (3 : ℝ) ^ mt ≠ 0 by positivity]
          have hwt_eq : p ^ m0 * q ^ (L - m0) =
              p * (q / p) ^ dL * (p ^ m * q ^ (t - m)) *
              (p ^ (mL - (m + 1)) * q ^ (L - (t + 1) - (mL - (m + 1)))) := by
            rw [div_pow, show mL = m0 + dL by rfl]
            have hp_exp : 1 + m + (mL - (m + 1)) = m0 + dL := by omega
            have hq_exp : dL + (t - m) + (L - (t + 1) - (mL - (m + 1))) = L - m0 := by omega
            have hnum_p : p * p ^ m * p ^ (mL - (m + 1)) = p ^ m0 * p ^ dL := by
              have h1p : p * p ^ m = p ^ (1 + m) := by rw [pow_add p 1 m, pow_one]
              rw [h1p, ← pow_add, hp_exp, pow_add]
            have hnum_q : q ^ dL * q ^ (t - m) * q ^ (L - (t + 1) - (mL - (m + 1))) = q ^ (L - m0) := by
              rw [← pow_add, ← pow_add, hq_exp]
            field_simp [hp_pos.ne']
            calc p ^ m0 * q ^ (L - m0) * p ^ dL
                = (p ^ m0 * p ^ dL) * q ^ (L - m0) := by ring
              _ = (p * p ^ m * p ^ (mL - (m + 1))) *
                    (q ^ dL * q ^ (t - m) * q ^ (L - (t + 1) - (mL - (m + 1)))) := by
                  rw [hnum_p, hnum_q]
              _ = _ := by ring
          have hslack_t : (m : ℝ) - p * (t : ℝ) + 1 ≤ (d : ℝ) + 2 := by
            have hmt_hi : (mt : ℝ) ≤ p * (t : ℝ) + 1 := by
              have hpos := ballotMinM_pos t
              have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt t (mt - 1)).not.mp
                (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow t))
              rw [Nat.cast_sub hpos, Nat.cast_one] at hnlt; linarith
            dsimp only [m]; push_cast; linarith
          have hslack_t1 : ((m + 1 : ℕ) : ℝ) - p * ((t + 1 : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 3 := by
            push_cast; linarith
          have hslack_L : (mL : ℝ) - p * ((t + 1 + (L - (t + 1)) : ℕ) : ℝ) + 1 ≤ (dL : ℝ) + 2 := by
            rw [show t + 1 + (L - (t + 1)) = L by omega]
            have hm0_hi : (m0 : ℝ) ≤ p * (L : ℝ) + 1 := by
              have hpos := ballotMinM_pos L
              have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt L (m0 - 1)).not.mp
                (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow L))
              rw [Nat.cast_sub hpos, Nat.cast_one] at hnlt; linarith
            dsimp only [mL]; push_cast; linarith
          have hqp_le : (q / p) ^ dL ≤ ((2 : ℝ) / 3) ^ dL :=
            pow_le_pow_left₀ (div_nonneg hq_pos.le hp_pos.le) one_sub_alpha_div_alpha_lt_two_thirds.le dL
          have hN1_eq : ((L - (t + 1) : ℕ) : ℝ) + 1 = ((L - t : ℕ) : ℝ) := by
            have : L - (t + 1) + 1 = L - t := by omega
            exact_mod_cast this
          have hseg' : p ^ (mL - (m + 1)) * q ^ (L - (t + 1) - (mL - (m + 1))) *
              (ballotSegmentCount (t + 1) (m + 1) (L - (t + 1)) mL : ℝ) ≤
              7680000 * ((d : ℝ) + 3) * ((dL : ℝ) + 2) /
                (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ)) := by
            refine hseg.trans ?_
            rw [hN1_eq]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (by linarith) hslack_L (by
              rw [show t + 1 + (L - (t + 1)) = L by omega]
              have := (two_pow_lt_three_pow_iff_alpha_mul_lt L mL).mp hbal_L; linarith) (by positivity)
          have hpref' : p ^ m * q ^ (t - m) * (ballotPrefixCount t m : ℝ) ≤
              64000000 * ((d : ℝ) + 2) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) :=
            hpref.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
          rw [Nat.cast_mul]
          have hrearr : p ^ m0 * q ^ (L - m0) *
              ((ballotPrefixCount t m : ℝ) *
                (ballotSegmentCount (t + 1) (m + 1) (L - (t + 1)) mL : ℝ) *
                ((2 : ℝ) ^ t / (3 : ℝ) ^ (m + 1))) =
              p * (q / p) ^ dL * ((2 : ℝ) ^ t / (3 : ℝ) ^ (m + 1)) *
              (p ^ m * q ^ (t - m) * (ballotPrefixCount t m : ℝ)) *
              (p ^ (mL - (m + 1)) * q ^ (L - (t + 1) - (mL - (m + 1))) *
                (ballotSegmentCount (t + 1) (m + 1) (L - (t + 1)) mL : ℝ)) := by
            rw [hwt_eq]; ring
          rw [hrearr]
          calc _ ≤ 1 * ((2 : ℝ) / 3) ^ dL * (1 / (3 : ℝ) ^ (d + 1)) *
                    (64000000 * ((d : ℝ) + 2) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1))) *
                    (7680000 * ((d : ℝ) + 3) * ((dL : ℝ) + 2) /
                      (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) := by
                  have h1 : p * (q / p) ^ dL ≤ 1 * ((2 : ℝ) / 3) ^ dL :=
                    mul_le_mul (by linarith [alphaCollatz_lt_one]) hqp_le (by positivity) zero_le_one
                  have h2 := mul_le_mul h1 hratio_3 (by positivity) (by positivity)
                  have h3 := mul_le_mul h2 hpref' (by positivity) (by positivity)
                  exact mul_le_mul h3 hseg' (by positivity) (by positivity)
            _ = (64000000 * 7680000 / Dden) *
                  (((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1)) *
                  (((dL : ℝ) + 2) * ((2 : ℝ) / 3) ^ dL) := by
                dsimp only [Dden]
                have hd1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
                have hd2 : (0 : ℝ) < Real.sqrt ((t : ℝ) + 1) := by positivity
                have hd3 : (0 : ℝ) < ((L - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - t)
                have hd4 : (0 : ℝ) < Real.sqrt ((L - t : ℕ) : ℝ) := by positivity
                field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne', show (3 : ℝ) ^ (d + 1) ≠ 0 by positivity]
        · have hzero : ballotSegmentCount (t + 1) (m + 1) (L - (t + 1)) mL = 0 := by
            unfold ballotSegmentCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _ ⟨_, hsum⟩
            have hle := onesTotal_le_len_seg (L - (t + 1)) (extWord (L - (t + 1)) v)
            change m + 1 + onesTotal (L - (t + 1)) _ = mL at hsum
            omega
          rw [hzero, mul_zero, Nat.cast_zero, zero_mul, mul_zero]
          positivity
      calc _ ≤ ∑ d ∈ Finset.range (t - mt + 1), ∑ dL ∈ Finset.range (L - m0 + 1),
                (64000000 * 7680000 / Dden) *
                  (((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1)) *
                  (((dL : ℝ) + 2) * ((2 : ℝ) / 3) ^ dL) := by
              refine Finset.sum_le_sum fun d hd => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun dL hdL => hterm_dd d hd dL hdL
        _ = (64000000 * 7680000 / Dden) *
              (∑ d ∈ Finset.range (t - mt + 1), ((d : ℝ) + 2) * ((d : ℝ) + 3) / (3 : ℝ) ^ (d + 1)) *
              (∑ dL ∈ Finset.range (L - m0 + 1), ((dL : ℝ) + 2) * ((2 : ℝ) / 3) ^ dL) := by
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (64000000 * 7680000 / Dden) * 5 * 27 := by
              have h1 := sum_quad_three_pow_le (t - mt + 1)
              have h2 := sum_lin_two_thirds_le (L - m0 + 1)
              have h3 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
              have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 64000000 * 7680000 / Dden)
              linarith
        _ = (64000000 * 7680000 * 5 * 27) / Dden := by ring
    have htail_wt : p ^ m0 * q ^ (L - m0) *
        ∑ t ∈ Finset.Ico 1 L, ∑ w ∈ ballotFinset 0 0 L,
          (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) ≤
        (64000000 * 7680000 * 5 * 27 * 36) / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ t ∈ Finset.Ico 1 L,
                (64000000 * 7680000 * 5 * 27) /
                  ((((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
                   (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) := Finset.sum_le_sum hterm_t
        _ = (64000000 * 7680000 * 5 * 27) *
              ∑ t ∈ Finset.Ico 1 L,
                1 / ((((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) *
                     (((L - t : ℕ) : ℝ) * Real.sqrt ((L - t : ℕ) : ℝ))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (64000000 * 7680000 * 5 * 27) * (36 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (sum_split_three_halves_le hL2) (by norm_num)
        _ = _ := by ring
    have hbin_lb := pBin_ballotMinM_ge_const_div_sqrt hL2
    unfold pBin at hbin_lb
    have hchoose_le : (Nat.choose L m0 : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) := by
      obtain ⟨_, _, hord⟩ := exact_two_sided_ballot_card_order
      exact (hord L hL2).1
    have hden_lb : (1 : ℝ) / (24 * ((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) ≤
        p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) := by
      have h1 : (Nat.choose L m0 : ℝ) / ((L : ℝ) + 1) ≤ (ballotCount 0 0 L : ℝ) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)).trans hchoose_le
      calc (1 : ℝ) / (24 * ((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))
          = (1 / (24 * Real.sqrt ((L : ℝ) + 1))) / ((L : ℝ) + 1) := by
              rw [div_div]; congr 1; ring
        _ ≤ (p ^ m0 * q ^ (L - m0) * (Nat.choose L m0 : ℝ)) / ((L : ℝ) + 1) :=
            div_le_div_of_nonneg_right hbin_lb (by positivity)
        _ = p ^ m0 * q ^ (L - m0) * ((Nat.choose L m0 : ℝ) / ((L : ℝ) + 1)) := by ring
        _ ≤ p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hwt0_pos.le
    have htail : ∑ t ∈ Finset.Ico 1 L, ∑ w ∈ ballotFinset 0 0 L,
          (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) ≤
        (64000000 * 7680000 * 5 * 27 * 36 * 24) * (ballotCount 0 0 L : ℝ) := by
      have hsq_pos : 0 < ((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1) := by positivity
      have h2 : (1 : ℝ) / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) ≤
          24 * (p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hden_lb (by norm_num : (0 : ℝ) ≤ 24)
        have heq : 24 * (1 / (24 * ((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) =
            1 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by field_simp
        linarith
      have hcomb : p ^ m0 * q ^ (L - m0) *
            ∑ t ∈ Finset.Ico 1 L, ∑ w ∈ ballotFinset 0 0 L,
              (if extWord L w t = true then (2 : ℝ) ^ t / (3 : ℝ) ^ (onesTotal t (extWord L w) + 1) else 0) ≤
          p ^ m0 * q ^ (L - m0) * ((64000000 * 7680000 * 5 * 27 * 36 * 24) * (ballotCount 0 0 L : ℝ)) := by
        calc _ ≤ (64000000 * 7680000 * 5 * 27 * 36) * (1 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) := by
                have := htail_wt; rw [show (64000000 * 7680000 * 5 * 27 * 36) / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) =
                  (64000000 * 7680000 * 5 * 27 * 36) * (1 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) by ring] at this
                exact this
          _ ≤ (64000000 * 7680000 * 5 * 27 * 36) *
                (24 * (p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = _ := by ring
      exact le_of_mul_le_mul_left hcomb hwt0_pos
    unfold cExcursionConst; linarith

/-- **Markov Corollary (`0` Axioms, Almost-All Sharp `O(1 / 2^L)` Adelic Zero-Wrap Coupling):** -/
theorem almost_all_sharp_adelic_zero_wrap_coupling {C_exc ε : ℝ} (hC : 0 < C_exc)
    (hε0 : 0 < ε) (_hε1 : ε < 1) {L : ℕ} (hL : 1 ≤ L)
    (hexc : (∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w) /
      (ballotCount 0 0 L : ℝ) ≤ C_exc) :
    (1 - ε) * (ballotCount 0 0 L : ℝ) ≤
      (((ballotFinset 0 0 L).filter (fun w =>
        0 < (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ∧
        (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ≤
          C_exc / (ε * (2 : ℝ) ^ L))).card : ℝ) := by
  set good := (ballotFinset 0 0 L).filter (fun w =>
    0 < (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ∧
    (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L ≤
      C_exc / (ε * (2 : ℝ) ^ L))
  set bad := (ballotFinset 0 0 L).filter (fun w => (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w > C_exc / ε)
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hbad_le : (bad.card : ℝ) ≤ ε * (ballotCount 0 0 L : ℝ) := by
    have hsum_le : ∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w ≤
        C_exc * (ballotCount 0 0 L : ℝ) := (div_le_iff₀ hcnt_pos).mp hexc
    have hmark : (C_exc / ε) * (bad.card : ℝ) ≤
        ∑ w ∈ bad, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w := by
      calc _ = ∑ _w ∈ bad, (C_exc / ε) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.le
    have hsub : ∑ w ∈ bad, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w ≤
        ∑ w ∈ ballotFinset 0 0 L, (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have h1 : (C_exc / ε) * (bad.card : ℝ) ≤ C_exc * (ballotCount 0 0 L : ℝ) :=
      hmark.trans (hsub.trans hsum_le)
    have h2 : C_exc * (bad.card : ℝ) ≤ C_exc * (ε * (ballotCount 0 0 L : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hε0.le
      have heq : ε * (C_exc / ε * (bad.card : ℝ)) = C_exc * (bad.card : ℝ) := by
        field_simp [hε0.ne']
      linarith
    exact le_of_mul_le_mul_left h2 hC
  have hcomp_sub : (ballotFinset 0 0 L) \ good ⊆ bad := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwB, hnot⟩
    have ⟨hex, _, _, hdp, _⟩ := z3Output_exact_and_no_wrap hL hwB
    have hdiff_eq : (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w -
        ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L =
        ((finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w) / (2 : ℝ) ^ L := by
      have hex_r : (2 : ℝ) ^ L * (z3Output L w : ℝ) =
          (3 : ℝ) ^ finOnes L w * ((zPreimage L w).val : ℝ) + (finWordC L w : ℝ) := by
        exact_mod_cast hex
      field_simp [show (3 : ℝ) ^ finOnes L w ≠ 0 by positivity,
        show (2 : ℝ) ^ L ≠ 0 by positivity]
      linarith
    have hgt : C_exc / (ε * (2 : ℝ) ^ L) <
        (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w - ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hwB, hdp, hle⟩)
    rw [hdiff_eq] at hgt
    have hgt2 : C_exc / ε < (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w := by
      have hmul := mul_lt_mul_of_pos_right hgt (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
      have hl : C_exc / (ε * (2 : ℝ) ^ L) * (2 : ℝ) ^ L = C_exc / ε := by
        field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
      have hr : (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w / (2 : ℝ) ^ L * (2 : ℝ) ^ L =
          (finWordC L w : ℝ) / (3 : ℝ) ^ finOnes L w := by
        field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
      linarith
    exact Finset.mem_filter.mpr ⟨hwB, hgt2⟩
  have hcard_split : good.card + ((ballotFinset 0 0 L) \ good).card = ballotCount 0 0 L := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]; rfl
  have hcard_r : (good.card : ℝ) + (bad.card : ℝ) ≥ (ballotCount 0 0 L : ℝ) := by
    have hle : ((ballotFinset 0 0 L) \ good).card ≤ bad.card := Finset.card_le_card hcomp_sub
    have : ballotCount 0 0 L ≤ good.card + bad.card := by omega
    exact_mod_cast this
  linarith


end

end CollatzAnalytic.BallotExcursionTightnessBase

/- APAF Bioinformatics | BallotExcursionTightnessBase.lean | Approved | 2026-12-20 -/
