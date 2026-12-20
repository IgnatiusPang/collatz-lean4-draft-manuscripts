/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotSlackConcentrationBase
import CollatzAnalytic.DiscreteMartingaleBallotStoppingBase

/-!
# Three-Segment Split & Exact Two-Sided Order of `|C_L|` (`#610` Base 3)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero Stirling)
on the actual unweighted Collatz strict-ballot tree `C_L`:
1. `weighted_ballotSegmentCount_le`: 3-segment martingale + reversed-suffix + central-binomial
   upper bound
   `α^(m₁ - m₀) (1 - α)^(N - (m₁ - m₀)) * ballotSegmentCount t₀ m₀ N m₁ ≤
    7680000 * (x₀ + 1) * (x₁ + 1) / ((N + 1) * √(N + 1))`.
2. **Theorem 3A (`weighted_ballotPrefixCount_le` & `weighted_ballot_product_sum_le`):**
   Sharp `(t + 1)^(-3/2)` prefix bound and `((L - t) + 1)^(-3/2)` suffix bound (zero `Nat`
   subtraction hazards).
3. **Theorem 3B (`exact_two_sided_ballot_card_order`):**
   Exact two-sided asymptotic order matching `#608`'s Raney lower bound:
   `C(L, m_min(L)) / L ≤ |C_L| ≤ cBallotHi * C(L, m_min(L)) / L` for all `L ≥ 2`.
-/

namespace CollatzAnalytic.ExactTwoSidedBallotOrderBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.DiscreteMartingaleBallotStoppingBase

/-! ## 1. Prefix & Segment Strict-Ballot Counts -/

/-- Exact number of strict-ballot prefixes of length `t` with exactly `m` ones. -/
def ballotPrefixCount (t m : ℕ) : ℕ :=
  ((ballotFinset 0 0 t).filter (fun w => finOnes t w = m)).card

/-- Exact number of length-`N` paths from `(t₀, m₀)` to `(t₀ + N, m₁)` staying strictly inside
the ballot cone `2^s < 3^m` for every intermediate step `t₀ + 1..t₀ + N`. -/
def ballotSegmentCount (t₀ m₀ N m₁ : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin N → Bool)).filter (fun w =>
    (∀ k : Fin N, 2 ^ (t₀ + k.val + 1) < 3 ^ (m₀ + onesTotal (k.val + 1) (extWord N w))) ∧
    m₀ + finOnes N w = m₁)).card

lemma onesTotal_le_len_seg (n : ℕ) (f : ℕ → Bool) : onesTotal n f ≤ n := by
  induction n with
  | zero => simp [onesTotal]
  | succ n ih => rw [onesTotal_succ]; split_ifs <;> omega

/-- Reversed-complement of a binary word of length `n`. -/
def revCompWord {n : ℕ} (w : Fin n → Bool) : Fin n → Bool :=
  fun j => !(w ⟨n - 1 - j.val, by omega⟩)

lemma revCompWord_invol {n : ℕ} (w : Fin n → Bool) :
    revCompWord (revCompWord w) = w := by
  funext i; unfold revCompWord; simp [show n - 1 - (n - 1 - i.val) = i.val by omega]

lemma revCompWord_inj {n : ℕ} : Function.Injective (@revCompWord n) :=
  fun _ _ h => by have := congrArg revCompWord h; rwa [revCompWord_invol, revCompWord_invol] at this

private lemma onesTotal_add_extWord {n : ℕ} (w : Fin n → Bool) (a b : ℕ) (hab : a + b ≤ n) :
    onesTotal (a + b) (extWord n w) =
      onesTotal a (extWord n w) + onesTotal b (extWord b (fun i => w ⟨a + i.val, by omega⟩)) := by
  induction b with
  | zero => simp [onesTotal]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, onesTotal_succ, onesTotal_succ, ih (by omega)]
      have h1 : extWord n w (a + b) = w ⟨a + b, by omega⟩ := by
        simp [extWord, show a + b < n by omega]
      have h2 : extWord (b + 1) (fun i => w ⟨a + i.val, by omega⟩) b = w ⟨a + b, by omega⟩ := by
        simp [extWord]
      have hpref : onesTotal b (extWord (b + 1) (fun i => w ⟨a + i.val, by omega⟩)) =
          onesTotal b (extWord b (fun i => w ⟨a + i.val, by omega⟩)) := by
        have hgen : ∀ m : ℕ, m ≤ b →
            onesTotal m (extWord (b + 1) (fun i => w ⟨a + i.val, by omega⟩)) =
            onesTotal m (extWord b (fun i => w ⟨a + i.val, by omega⟩)) := by
          intro m hm; induction m with
          | zero => simp [onesTotal]
          | succ m ih' =>
              rw [onesTotal_succ, onesTotal_succ, ih' (by omega)]
              simp [extWord, show m < b by omega, show m < b + 1 by omega]
        exact hgen b le_rfl
      rw [h1, h2, hpref]
      by_cases hbit : w ⟨a + b, by omega⟩ = true <;> simp [hbit, add_assoc]

lemma onesTotal_extWord_eq_card_filter {n k : ℕ} (hk : k ≤ n) (w : Fin n → Bool) :
    onesTotal k (extWord n w) =
      ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < k ∧ w i = true)).card := by
  induction k with
  | zero => simp [onesTotal]
  | succ k ih =>
      rw [onesTotal_succ, ih (by omega)]
      have hlt : k < n := by omega
      have hsp : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k + 1 ∧ w i = true) =
          (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k ∧ w i = true) ∪
          (if w ⟨k, hlt⟩ = true then {⟨k, hlt⟩} else ∅) := by
        ext i
        by_cases hwk : w ⟨k, hlt⟩ = true
        · simp only [hwk, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, hwi⟩
            by_cases h : i.val < k
            · exact Or.inl ⟨h, hwi⟩
            · have hik : i = ⟨k, hlt⟩ := Fin.ext (by dsimp only; omega)
              exact Or.inr hik
          · rintro (⟨hi, hwi⟩ | rfl)
            · exact ⟨by omega, hwi⟩
            · exact ⟨Nat.lt_succ_self k, hwk⟩
        · rw [ite_eq_right hwk, Finset.union_empty]
          constructor
          · intro hi
            rcases Finset.mem_filter.mp hi with ⟨hu, h1, h2⟩
            have hne : i.val ≠ k := fun he => hwk ((Fin.ext he : i = ⟨k, hlt⟩) ▸ h2)
            exact Finset.mem_filter.mpr ⟨hu, by omega, h2⟩
          · intro hi
            rcases Finset.mem_filter.mp hi with ⟨hu, h1, h2⟩
            exact Finset.mem_filter.mpr ⟨hu, by omega, h2⟩
      rw [hsp]
      by_cases hwk : w ⟨k, hlt⟩ = true
      · simp [extWord, hlt, hwk, Finset.card_union_of_disjoint]
      · have hf : extWord n w k = false := by
          simp only [extWord, hlt, ↓reduceDIte]; exact Bool.eq_false_iff.mpr hwk
        simp [hwk, hf]

lemma onesTotal_revCompWord_add {n j : ℕ} (hj : j ≤ n) (w : Fin n → Bool) :
    onesTotal j (extWord n (revCompWord w)) + finOnes n w =
      j + onesTotal (n - j) (extWord n w) := by
  have hpref : onesTotal (n - j) (extWord n w) +
      ((Finset.univ : Finset (Fin n)).filter (fun i => n - j ≤ i.val ∧ w i = true)).card =
      finOnes n w := by
    rw [onesTotal_extWord_eq_card_filter (by omega : n - j ≤ n) w,
      show finOnes n w = ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card by
        simpa [finOnes, Fin.isLt] using onesTotal_extWord_eq_card_filter le_rfl w]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < n - j ∧ w i = true))
        ((Finset.univ : Finset (Fin n)).filter (fun i => n - j ≤ i.val ∧ w i = true)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.1
        have := (Finset.mem_filter.mp h2).2.1; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h; by_cases hlt : i.val < n - j <;> [exact Or.inl ⟨hlt, h⟩; exact Or.inr ⟨by omega, h⟩]
  have hsuf : onesTotal j (extWord n (revCompWord w)) +
      ((Finset.univ : Finset (Fin n)).filter (fun i => n - j ≤ i.val ∧ w i = true)).card = j := by
    rw [onesTotal_extWord_eq_card_filter hj (revCompWord w)]
    have hbij : ((Finset.univ : Finset (Fin n)).filter (fun i => n - j ≤ i.val ∧ w i = true)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ revCompWord w i = false)).card := by
      refine Finset.card_bij (fun i _ => ⟨n - 1 - i.val, by omega⟩) ?_ ?_ ?_
      · intro i hi
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        unfold revCompWord; simp [show n - 1 - (n - 1 - i.val) = i.val by omega, h2]
      · intro a _ b _ h
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro k hk
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
        refine ⟨⟨n - 1 - k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩,
          Fin.ext (by dsimp only; omega)⟩
        unfold revCompWord at h2; cases hw : w ⟨n - 1 - k.val, by omega⟩ <;> simp_all
    rw [hbij]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ revCompWord w i = true))
        ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ revCompWord w i = false)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2; simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    have heq_u : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ revCompWord w i = true) ∪
        (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ revCompWord w i = false) =
        (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases revCompWord w i <;> simp
    rw [heq_u]
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩) |>.trans
      (Finset.card_range j)
  omega

lemma card_fin_ones_eq_choose (n k : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun w => finOnes n w = k)).card =
      Nat.choose n k := by
  refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin n)).filter (fun i => w i = true))
    ?_ ?_ ?_ |>.trans (by rw [Finset.card_powersetCard, Finset.card_fin])
  · intro w hw
    have hw' : finOnes n w = k := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have := onesTotal_extWord_eq_card_filter le_rfl w
    have hcard_eq : ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card =
        onesTotal n (extWord n w) := by
      simpa [Fin.isLt] using this.symm
    exact hcard_eq.trans hw'
  · intro u _ v _ heq
    funext i
    have h := congrArg (fun S : Finset (Fin n) => i ∈ S) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp⟩
    have := onesTotal_extWord_eq_card_filter le_rfl (fun i : Fin n => decide (i ∈ S))
    have hf : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < n ∧ decide (i ∈ S) = true) = S := by
      ext i; simp [Fin.isLt]
    rw [hf, hcard] at this; exact this

/-! ## 2. Three-Segment Split Upper Bound (`7680000`) -/

/-- Exact 3-segment weighted upper bound on `ballotSegmentCount t₀ m₀ N m₁`. -/
theorem weighted_ballotSegmentCount_le {t₀ m₀ N m₁ : ℕ}
    (hm_le : m₀ ≤ m₁) (hstep : m₁ - m₀ ≤ N)
    (hx0 : 0 < (m₀ : ℝ) - alphaCollatz * (t₀ : ℝ))
    (hx1 : 0 < (m₁ : ℝ) - alphaCollatz * ((t₀ + N : ℕ) : ℝ)) :
    alphaCollatz ^ (m₁ - m₀) * (1 - alphaCollatz) ^ (N - (m₁ - m₀)) *
        (ballotSegmentCount t₀ m₀ N m₁ : ℝ) ≤
      7680000 * (((m₀ : ℝ) - alphaCollatz * (t₀ : ℝ)) + 1) *
        (((m₁ : ℝ) - alphaCollatz * ((t₀ + N : ℕ) : ℝ)) + 1) /
        (((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1)) := by
  set p := alphaCollatz
  set q := 1 - p
  have hp0 : (1 : ℝ) / 4 ≤ p := by linarith [three_fifths_lt_alphaCollatz]
  have hp1 : p ≤ (3 : ℝ) / 4 := by linarith [alphaCollatz_lt_two_thirds]
  have hq0 : (1 : ℝ) / 4 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ (3 : ℝ) / 4 := by dsimp only [q]; linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  set x₀ : ℝ := (m₀ : ℝ) - p * (t₀ : ℝ)
  set x₁ : ℝ := (m₁ : ℝ) - p * ((t₀ + N : ℕ) : ℝ)
  set wt : ℕ → ℕ → ℝ := fun n k => p ^ k * q ^ (n - k)
  by_cases hN3 : N < 3
  · have htriv : wt N (m₁ - m₀) * (ballotSegmentCount t₀ m₀ N m₁ : ℝ) ≤ 1 := by
      have hcard_le : ballotSegmentCount t₀ m₀ N m₁ ≤ Nat.choose N (m₁ - m₀) := by
        unfold ballotSegmentCount
        calc _ ≤ ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => finOnes N w = m₁ - m₀)).card :=
                Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have := (Finset.mem_filter.mp hw).2.2; omega⟩
          _ = Nat.choose N (m₁ - m₀) := card_fin_ones_eq_choose N (m₁ - m₀)
      calc wt N (m₁ - m₀) * (ballotSegmentCount t₀ m₀ N m₁ : ℝ)
          ≤ pBin p N (m₁ - m₀) := by
              unfold pBin; dsimp only [wt, q]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (by positivity)
        _ ≤ ∑ k ∈ Finset.range (N + 1), pBin p N k :=
              Finset.single_le_sum (fun k _ => pBin_nonneg hp_pos.le (by linarith) N k)
                (Finset.mem_range.mpr (by omega))
        _ = 1 := sum_pBin_eq_one p N
    have hden_le : ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) ≤ 6 := by
      have hN1 : (N : ℝ) + 1 ≤ 3 := by exact_mod_cast (by omega : N + 1 ≤ 3)
      have hsq : Real.sqrt ((N : ℝ) + 1) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      nlinarith only [hN1, hsq]
    have hnum_ge : 6 ≤ 7680000 * (x₀ + 1) * (x₁ + 1) := by nlinarith only [hx0, hx1]
    have hden_pos : (0 : ℝ) < ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) := by positivity
    exact htriv.trans ((le_div_iff₀ hden_pos).mpr (by linarith))
  · push Not at hN3
    set n₁ : ℕ := N / 3
    set n₂ : ℕ := N / 3
    set n₃ : ℕ := N - n₁ - n₂
    have hn1_pos : 1 ≤ n₁ := by dsimp only [n₁]; omega
    have hn2_pos : 1 ≤ n₂ := by dsimp only [n₂]; omega
    have hn3_pos : 1 ≤ n₃ := by dsimp only [n₃, n₁, n₂]; omega
    have hn_sum : n₁ + n₂ + n₃ = N := by omega
    set S1 : Finset (Fin n₁ → Bool) := Finset.univ.filter (fun u =>
      ∀ k : Fin n₁, 0 < x₀ + (onesTotal (k.val + 1) (extWord n₁ u) : ℝ) - p * ((k.val + 1 : ℕ) : ℝ))
    set S3 : Finset (Fin n₃ → Bool) := Finset.univ.filter (fun v =>
      ∀ k : Fin n₃, 0 < x₁ + (onesTotal (k.val + 1) (extWord n₃ v) : ℝ) - q * ((k.val + 1 : ℕ) : ℝ))
    set segSet := (Finset.univ : Finset (Fin N → Bool)).filter (fun w =>
      (∀ k : Fin N, 2 ^ (t₀ + k.val + 1) < 3 ^ (m₀ + onesTotal (k.val + 1) (extWord N w))) ∧
      m₀ + finOnes N w = m₁)
    let split1 : (Fin N → Bool) → (Fin n₁ → Bool) := fun w i => w ⟨i.val, by omega⟩
    let split2 : (Fin N → Bool) → (Fin n₂ → Bool) := fun w i => w ⟨n₁ + i.val, by omega⟩
    let split3 : (Fin N → Bool) → (Fin n₃ → Bool) := fun w i => w ⟨n₁ + n₂ + i.val, by omega⟩
    have hsplit_ones : ∀ w : Fin N → Bool,
        finOnes N w = finOnes n₁ (split1 w) + finOnes n₂ (split2 w) + finOnes n₃ (split3 w) := by
      intro w
      have h1 : finOnes N w = onesTotal (n₁ + n₂) (extWord N w) + finOnes n₃ (split3 w) := by
        have h := onesTotal_add_extWord w (n₁ + n₂) n₃ (by omega)
        have hf : onesTotal (n₁ + n₂ + n₃) (extWord N w) = finOnes N w := by
          unfold finOnes; rw [hn_sum]
        rw [hf] at h; exact h
      have h2 : onesTotal (n₁ + n₂) (extWord N w) = finOnes n₁ (split1 w) + finOnes n₂ (split2 w) := by
        have := onesTotal_add_extWord w n₁ n₂ (by omega)
        have hf1 : onesTotal n₁ (extWord N w) = finOnes n₁ (split1 w) := by
          unfold finOnes
          have hgen : ∀ k : ℕ, k ≤ n₁ → onesTotal k (extWord N w) = onesTotal k (extWord n₁ (split1 w)) := by
            intro k hk; induction k with
            | zero => simp [onesTotal]
            | succ k ih =>
                rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                have ha : extWord N w k = w ⟨k, by omega⟩ := by simp [extWord, show k < N by omega]
                have hb : extWord n₁ (split1 w) k = w ⟨k, by omega⟩ := by
                  simp [extWord, show k < n₁ by omega, split1]
                rw [ha, hb]
          exact hgen n₁ le_rfl
        rw [hf1] at this; exact this
      omega
    have hmem_S1 : ∀ w ∈ segSet, split1 w ∈ S1 := by
      intro w hw
      have hw1 := (Finset.mem_filter.mp hw).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
      have hk := (two_pow_lt_three_pow_iff_alpha_mul_lt _ _).mp (hw1 ⟨k.val, by omega⟩)
      have heq_o : onesTotal (k.val + 1) (extWord N w) = onesTotal (k.val + 1) (extWord n₁ (split1 w)) := by
        have hgen : ∀ j : ℕ, j ≤ n₁ → onesTotal j (extWord N w) = onesTotal j (extWord n₁ (split1 w)) := by
          intro j hj; induction j with
          | zero => simp [onesTotal]
          | succ j ih =>
              rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
              simp [extWord, show j < N by omega, show j < n₁ by omega, split1]
        exact hgen (k.val + 1) (by omega)
      rw [heq_o] at hk; dsimp only [x₀]; push_cast at hk ⊢; linarith
    have hmem_S3 : ∀ w ∈ segSet, revCompWord (split3 w) ∈ S3 := by
      intro w hw
      have ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
      have hidx : n₁ + n₂ + (n₃ - (k.val + 1)) = N - (k.val + 1) := by omega
      have hbal : 2 ^ (t₀ + (N - (k.val + 1))) <
          3 ^ (m₀ + onesTotal (N - (k.val + 1)) (extWord N w)) := by
        have hlt := hw1 ⟨N - (k.val + 1) - 1, by omega⟩
        have he1 : t₀ + (N - (k.val + 1) - 1) + 1 = t₀ + (N - (k.val + 1)) := by omega
        have he2 : N - (k.val + 1) - 1 + 1 = N - (k.val + 1) := by omega
        rwa [he1, he2] at hlt
      have hk_r := (two_pow_lt_three_pow_iff_alpha_mul_lt _ _).mp hbal
      have hpref_sum : onesTotal (N - (k.val + 1)) (extWord N w) =
          finOnes n₁ (split1 w) + finOnes n₂ (split2 w) +
          onesTotal (n₃ - (k.val + 1)) (extWord n₃ (split3 w)) := by
        rw [← hidx]
        have h1 := onesTotal_add_extWord w (n₁ + n₂) (n₃ - (k.val + 1)) (by omega)
        have h2 : onesTotal (n₃ - (k.val + 1)) (extWord (n₃ - (k.val + 1))
            (fun i => w ⟨n₁ + n₂ + i.val, by omega⟩)) =
            onesTotal (n₃ - (k.val + 1)) (extWord n₃ (split3 w)) := by
          have hgen : ∀ j : ℕ, j ≤ n₃ - (k.val + 1) →
              onesTotal j (extWord (n₃ - (k.val + 1)) (fun i => w ⟨n₁ + n₂ + i.val, by omega⟩)) =
              onesTotal j (extWord n₃ (split3 w)) := by
            intro j hj; induction j with
            | zero => simp [onesTotal]
            | succ j ih =>
                rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                simp [extWord, show j < n₃ - (k.val + 1) by omega, show j < n₃ by omega, split3]
          exact hgen _ le_rfl
        have h3 := onesTotal_add_extWord w n₁ n₂ (by omega)
        have hf1 : onesTotal n₁ (extWord N w) = finOnes n₁ (split1 w) := by
          unfold finOnes
          have hgen : ∀ j : ℕ, j ≤ n₁ → onesTotal j (extWord N w) = onesTotal j (extWord n₁ (split1 w)) := by
            intro j hj; induction j with
            | zero => simp [onesTotal]
            | succ j ih =>
                rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                simp [extWord, show j < N by omega, show j < n₁ by omega, split1]
          exact hgen n₁ le_rfl
        have hf2 : onesTotal n₂ (extWord n₂ (fun i => w ⟨n₁ + i.val, by omega⟩)) = finOnes n₂ (split2 w) := rfl
        rw [h1, h2, h3, hf1, hf2]
      have hrev := onesTotal_revCompWord_add (by omega : k.val + 1 ≤ n₃) (split3 w)
      have htot := hsplit_ones w
      have hsub_o : m₁ - (m₀ + onesTotal (N - (k.val + 1)) (extWord N w)) +
          onesTotal (k.val + 1) (extWord n₃ (revCompWord (split3 w))) = k.val + 1 := by
        have h1 : m₀ + onesTotal (N - (k.val + 1)) (extWord N w) ≤ m₁ := by
          rw [hpref_sum, ← hw2, htot]
          have : onesTotal (n₃ - (k.val + 1)) (extWord n₃ (split3 w)) ≤ finOnes n₃ (split3 w) := by
            unfold finOnes
            have hmono : ∀ a b : ℕ, a ≤ b → onesTotal a (extWord n₃ (split3 w)) ≤
                onesTotal b (extWord n₃ (split3 w)) := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | step _ ih' => rw [onesTotal_succ]; split_ifs <;> omega
            exact hmono _ _ (by omega)
          omega
        omega
      have hsub_o_r : (m₁ : ℝ) - ((m₀ : ℝ) + (onesTotal (N - (k.val + 1)) (extWord N w) : ℝ)) +
          (onesTotal (k.val + 1) (extWord n₃ (revCompWord (split3 w))) : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by
        have hle : m₀ + onesTotal (N - (k.val + 1)) (extWord N w) ≤ m₁ := by omega
        have hc : ((m₁ - (m₀ + onesTotal (N - (k.val + 1)) (extWord N w)) : ℕ) : ℝ) =
            (m₁ : ℝ) - ((m₀ : ℝ) + (onesTotal (N - (k.val + 1)) (extWord N w) : ℝ)) := by
          rw [Nat.cast_sub hle, Nat.cast_add]
        rw [← hc, ← Nat.cast_add, hsub_o]
      have hN_sub : ((N - (k.val + 1) : ℕ) : ℝ) = (N : ℝ) - ((k.val + 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      have hk_r' : p * ((t₀ : ℝ) + (N : ℝ) - ((k.val : ℝ) + 1)) <
          (m₀ : ℝ) + (onesTotal (N - (k.val + 1)) (extWord N w) : ℝ) := by
        rw [Nat.cast_add, hN_sub] at hk_r; push_cast at hk_r; linarith
      dsimp only [x₁, q]
      push_cast at hsub_o_r ⊢
      linarith
    have hcard_bound : ∀ u₁ ∈ S1, ∀ v₃ ∈ S3,
        (segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃)).card ≤
          Nat.choose n₂ ((m₁ - m₀) - finOnes n₁ u₁ - finOnes n₃ (revCompWord v₃)) := by
      intro u₁ _ v₃ _
      set k2 := (m₁ - m₀) - finOnes n₁ u₁ - finOnes n₃ (revCompWord v₃)
      have hsub : (segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃)).image split2 ⊆
          (Finset.univ : Finset (Fin n₂ → Bool)).filter (fun u₂ => finOnes n₂ u₂ = k2) := by
        intro u₂ hu₂
        rcases Finset.mem_image.mp hu₂ with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h3⟩
        have hm := (Finset.mem_filter.mp hwS).2.2
        have htot := hsplit_ones w
        have hs3 : split3 w = revCompWord v₃ := by rw [← h3, revCompWord_invol]
        rw [h1, hs3] at htot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [k2]; omega⟩
      have hinj : Set.InjOn split2
          (segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃) : Set (Fin N → Bool)) := by
        intro w₁ hw₁ w₂ hw₂ h2
        have ⟨h1₁, h3₁⟩ := (Finset.mem_filter.mp hw₁).2
        have ⟨h1₂, h3₂⟩ := (Finset.mem_filter.mp hw₂).2
        have hs3 : split3 w₁ = split3 w₂ := revCompWord_inj (h3₁.trans h3₂.symm)
        funext i
        by_cases hi1 : i.val < n₁
        · have := congrFun (h1₁.trans h1₂.symm) ⟨i.val, hi1⟩; simpa [split1] using this
        · by_cases hi2 : i.val < n₁ + n₂
          · have := congrFun h2 ⟨i.val - n₁, by omega⟩
            simpa [split2, show n₁ + (i.val - n₁) = i.val by omega] using this
          · have := congrFun hs3 ⟨i.val - (n₁ + n₂), by omega⟩
            simpa [split3, show n₁ + n₂ + (i.val - (n₁ + n₂)) = i.val by omega] using this
      calc _ = ((segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃)).image split2).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin n₂ → Bool)).filter (fun u₂ => finOnes n₂ u₂ = k2)).card :=
              Finset.card_le_card hsub
        _ = Nat.choose n₂ k2 := card_fin_ones_eq_choose n₂ k2
    have hcov : segSet ⊆ (S1 ×ˢ S3).biUnion
        (fun p13 => segSet.filter (fun w => split1 w = p13.1 ∧ revCompWord (split3 w) = p13.2)) := by
      intro w hw
      exact Finset.mem_biUnion.mpr ⟨(split1 w, revCompWord (split3 w)),
        Finset.mem_product.mpr ⟨hmem_S1 w hw, hmem_S3 w hw⟩, Finset.mem_filter.mpr ⟨hw, rfl, rfl⟩⟩
    have hpair_wt : ∀ u₁ ∈ S1, ∀ v₃ ∈ S3,
        wt N (m₁ - m₀) * ((segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃)).card : ℝ) ≤
          (wt n₁ (finOnes n₁ u₁)) * (q ^ finOnes n₃ v₃ * p ^ (n₃ - finOnes n₃ v₃)) * (32 / Real.sqrt ((n₂ : ℝ) + 1)) := by
      intro u₁ hu₁ v₃ hv₃
      set o1 := finOnes n₁ u₁
      set o3 := finOnes n₃ (revCompWord v₃)
      set k2 := (m₁ - m₀) - o1 - o3
      have hrv_o : o3 + finOnes n₃ v₃ = n₃ := by
        have h1 := onesTotal_revCompWord_add le_rfl (revCompWord v₃)
        rw [revCompWord_invol, Nat.sub_self, show onesTotal 0 (extWord n₃ (revCompWord v₃)) = 0 by simp [onesTotal],
          add_zero] at h1
        have h2 : onesTotal n₃ (extWord n₃ v₃) = finOnes n₃ v₃ := rfl
        have h3 : finOnes n₃ (revCompWord v₃) = o3 := rfl
        rw [h2, h3] at h1; omega
      by_cases hvalid : o1 + o3 ≤ m₁ - m₀ ∧ k2 ≤ n₂
      · have hwt_prod : wt N (m₁ - m₀) =
            wt n₁ o1 * (q ^ (finOnes n₃ v₃) * p ^ (n₃ - finOnes n₃ v₃)) * wt n₂ k2 := by
          dsimp only [wt]
          have ho1_le : o1 ≤ n₁ := onesTotal_le_len_seg n₁ _
          have ho3_le : o3 ≤ n₃ := onesTotal_le_len_seg n₃ _
          have hp_e : m₁ - m₀ = o1 + (n₃ - finOnes n₃ v₃) + k2 := by omega
          have hq_e : N - (m₁ - m₀) = (n₁ - o1) + finOnes n₃ v₃ + (n₂ - k2) := by omega
          rw [hq_e, hp_e, pow_add, pow_add, pow_add, pow_add]; ring
        have hmid := pBin_le_const_div_sqrt hp0 hp1 n₂ k2
        have hcb : ((segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃)).card : ℝ) ≤
            (Nat.choose n₂ k2 : ℝ) := by exact_mod_cast hcard_bound u₁ hu₁ v₃ hv₃
        calc wt N (m₁ - m₀) * _
            ≤ wt N (m₁ - m₀) * (Nat.choose n₂ k2 : ℝ) :=
              mul_le_mul_of_nonneg_left hcb (by positivity)
          _ = wt n₁ o1 * (q ^ (finOnes n₃ v₃) * p ^ (n₃ - finOnes n₃ v₃)) * pBin p n₂ k2 := by
              rw [hwt_prod]; unfold pBin; dsimp only [wt, q]; ring
          _ ≤ wt n₁ o1 * (q ^ (finOnes n₃ v₃) * p ^ (n₃ - finOnes n₃ v₃)) *
              (32 / Real.sqrt ((n₂ : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hmid (by positivity)
      · have hemp : segSet.filter (fun w => split1 w = u₁ ∧ revCompWord (split3 w) = v₃) = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h3⟩
          have hm := (Finset.mem_filter.mp hwS).2.2
          have htot := hsplit_ones w
          have hs3 : split3 w = revCompWord v₃ := by rw [← h3, revCompWord_invol]
          rw [h1, hs3] at htot
          have ho2_le : finOnes n₂ (split2 w) ≤ n₂ := onesTotal_le_len_seg n₂ _
          apply hvalid; constructor <;> omega
        rw [hemp]; simp; positivity
    have hsum1 : ∑ u₁ ∈ S1, wt n₁ (finOnes n₁ u₁) ≤ 200 * (x₀ + 1) / Real.sqrt ((n₁ : ℝ) + 1) := by
      have he := weighted_pos_paths_eq_walkSurviveProb p n₁ x₀
      dsimp only [wt, q, S1] at he ⊢
      rw [he]; exact walkSurviveProb_le_const_div_sqrt hp0 hp1 n₁ x₀ hx0.le
    have hsum3 : ∑ v₃ ∈ S3, q ^ finOnes n₃ v₃ * p ^ (n₃ - finOnes n₃ v₃) ≤
        200 * (x₁ + 1) / Real.sqrt ((n₃ : ℝ) + 1) := by
      have he := weighted_pos_paths_eq_walkSurviveProb q n₃ x₁
      have h1q : 1 - q = p := by dsimp only [q]; ring
      rw [h1q] at he
      dsimp only [S3]; rw [he]; exact walkSurviveProb_le_const_div_sqrt hq0 hq1 n₃ x₁ hx1.le
    have hprod_den : ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) ≤
        6 * (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1)) := by
      have h1 : (N : ℝ) + 1 ≤ 3 * ((n₁ : ℝ) + 1) := by exact_mod_cast (by omega : N + 1 ≤ 3 * (n₁ + 1))
      have h2 : (N : ℝ) + 1 ≤ 3 * ((n₂ : ℝ) + 1) := by exact_mod_cast (by omega : N + 1 ≤ 3 * (n₂ + 1))
      have h3 : (N : ℝ) + 1 ≤ 3 * ((n₃ : ℝ) + 1) := by exact_mod_cast (by omega : N + 1 ≤ 3 * (n₃ + 1))
      have hsq : ((N : ℝ) + 1) ^ 3 ≤ 36 * (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1)) := by
        have h12 : ((N : ℝ) + 1) ^ 2 ≤ 9 * (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1)) := by
          nlinarith only [h1, h2, (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
        have h123 : ((N : ℝ) + 1) ^ 3 ≤ 27 * (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1)) := by
          nlinarith only [h12, h3, (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
        have hnn_p : 0 ≤ ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) := by positivity
        linarith
      have hlhs_sq : (((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1)) ^ 2 = ((N : ℝ) + 1) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hrhs_sq : (6 * (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1))) ^ 2 =
          36 * (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1)) := by
        have hs1 : Real.sqrt ((n₁ : ℝ) + 1) ^ 2 = (n₁ : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hs3 : Real.sqrt ((n₃ : ℝ) + 1) ^ 2 = (n₃ : ℝ) + 1 := Real.sq_sqrt (by positivity)
        calc (6 * (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1))) ^ 2
            = 36 * (Real.sqrt ((n₁ : ℝ) + 1) ^ 2 * Real.sqrt ((n₂ : ℝ) + 1) ^ 2 * Real.sqrt ((n₃ : ℝ) + 1) ^ 2) := by ring
          _ = 36 * (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1)) := by
              rw [show n₂ = n₁ from rfl, hs1, hs3]
      nlinarith only [hlhs_sq, hrhs_sq, hsq,
        (show 0 ≤ ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) by positivity),
        (show 0 ≤ 6 * (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1)) by positivity)]
    have hmain : wt N (m₁ - m₀) * (segSet.card : ℝ) ≤
        (200 * (x₀ + 1) / Real.sqrt ((n₁ : ℝ) + 1)) *
        (200 * (x₁ + 1) / Real.sqrt ((n₃ : ℝ) + 1)) *
        (32 / Real.sqrt ((n₂ : ℝ) + 1)) := by
      calc wt N (m₁ - m₀) * (segSet.card : ℝ)
          ≤ wt N (m₁ - m₀) * ∑ p13 ∈ S1 ×ˢ S3,
              ((segSet.filter (fun w => split1 w = p13.1 ∧ revCompWord (split3 w) = p13.2)).card : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ = ∑ p13 ∈ S1 ×ˢ S3, wt N (m₁ - m₀) *
              ((segSet.filter (fun w => split1 w = p13.1 ∧ revCompWord (split3 w) = p13.2)).card : ℝ) :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ p13 ∈ S1 ×ˢ S3,
              wt n₁ (finOnes n₁ p13.1) * (q ^ finOnes n₃ p13.2 * p ^ (n₃ - finOnes n₃ p13.2)) *
              (32 / Real.sqrt ((n₂ : ℝ) + 1)) :=
              Finset.sum_le_sum fun p13 hp13 =>
                hpair_wt p13.1 (Finset.mem_product.mp hp13).1 p13.2 (Finset.mem_product.mp hp13).2
        _ = (∑ u₁ ∈ S1, wt n₁ (finOnes n₁ u₁)) *
            (∑ v₃ ∈ S3, q ^ finOnes n₃ v₃ * p ^ (n₃ - finOnes n₃ v₃)) *
            (32 / Real.sqrt ((n₂ : ℝ) + 1)) := by
              rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u₁ _ => by rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul hsum1 hsum3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
              (by positivity)
    refine hmain.trans ?_
    have hrw : (200 * (x₀ + 1) / Real.sqrt ((n₁ : ℝ) + 1)) *
        (200 * (x₁ + 1) / Real.sqrt ((n₃ : ℝ) + 1)) *
        (32 / Real.sqrt ((n₂ : ℝ) + 1)) =
        1280000 * (x₀ + 1) * (x₁ + 1) /
          (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1)) := by ring
    rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcoeff : 1280000 * 6 = (7680000 : ℝ) := by norm_num
    have hmul : 1280000 * (x₀ + 1) * (x₁ + 1) * (((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1)) ≤
        1280000 * (x₀ + 1) * (x₁ + 1) *
          (6 * (Real.sqrt ((n₁ : ℝ) + 1) * Real.sqrt ((n₂ : ℝ) + 1) * Real.sqrt ((n₃ : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hprod_den (by positivity)
    linarith

/-! ## 3. Theorems 3A & 3B: Prefix Bound, Suffix Bound, & Exact Two-Sided Order of `|C_L|` -/

/-- **Theorem 3A (Prefix Bound, `0` Axioms):**
For every `t ≥ 1`, `2^t < 3^m`, `m ≤ t`:
`α^m (1 - α)^(t - m) * ballotPrefixCount t m ≤ 64000000 * (m - α t + 1) / ((t + 1) √(t + 1))`. -/
theorem weighted_ballotPrefixCount_le {t m : ℕ} (ht : 1 ≤ t) (hballot : 2 ^ t < 3 ^ m) (hm_le : m ≤ t) :
    alphaCollatz ^ m * (1 - alphaCollatz) ^ (t - m) * (ballotPrefixCount t m : ℝ) ≤
      64000000 * (((m : ℝ) - alphaCollatz * (t : ℝ)) + 1) /
        (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
  set p := alphaCollatz
  set q := 1 - p
  have hp_pos : 0 < p := alphaCollatz_pos
  have hq_pos : 0 < q := by linarith [alphaCollatz_lt_two_thirds]
  have hm1 : 1 ≤ m := by
    by_contra h0; push Not at h0
    have : m = 0 := by omega
    subst this; simp at hballot
  have hx1 : 0 < (m : ℝ) - p * (t : ℝ) := by
    have := (two_pow_lt_three_pow_iff_alpha_mul_lt t m).mp hballot; linarith
  have hstep_eq : ballotPrefixCount t m = ballotSegmentCount 1 1 (t - 1) m := by
    cases t with
    | zero => omega
    | succ k =>
        unfold ballotPrefixCount ballotSegmentCount
        rw [Nat.add_sub_cancel]
        refine Finset.card_bij (fun w _ => fun i : Fin k => w i.succ) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwB, hwm⟩
          have hw_bal : ∀ s : Fin (k + 1), 2 ^ (s.val + 1) < 3 ^ onesTotal (s.val + 1) (extWord (k + 1) w) := by
            simpa [ballotFinset, IsShiftedStrictBallot, zero_add] using hwB
          have hw0 : w 0 = true := by
            have h0 := hw_bal ⟨0, by omega⟩
            simp only [Nat.zero_add, onesTotal_succ, show onesTotal 0 (extWord (k + 1) w) = 0 by simp [onesTotal],
              extWord, Nat.zero_lt_succ, ↓reduceDIte] at h0
            cases hb : w 0 <;> simp_all
          have hsplit : w = consWord true (fun i : Fin k => w i.succ) := by
            funext i; cases i using Fin.cases with
            | zero => exact hw0
            | succ j => rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_, ?_⟩
          · have hs := hw_bal ⟨s.val + 1, by omega⟩
            rw [hsplit, onesTotal_extWord_cons_succ true] at hs
            have h1 : 1 + s.val + 1 = s.val + 1 + 1 := by omega
            rw [h1]; exact hs
          · have h1 := onesTotal_extWord_cons_succ true (fun i : Fin k => w i.succ) k
            rw [← hsplit] at h1
            change 1 + onesTotal k (extWord k (fun i : Fin k => w i.succ)) = m
            rw [show (1 : ℕ) = if true then 1 else 0 from rfl, ← h1]; exact hwm
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw0 : ∀ w ∈ (ballotFinset 0 0 (k + 1)).filter (fun w => finOnes (k + 1) w = m), w 0 = true := by
            intro w hw
            have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 ⟨0, by omega⟩
            simp only [zero_add, onesTotal_succ,
              show onesTotal 0 (extWord (k + 1) w) = 0 by simp [onesTotal],
              extWord, Nat.zero_lt_succ, ↓reduceDIte] at h0
            cases hb : w 0 <;> simp_all
          funext i; cases i using Fin.cases with
          | zero => exact (hw0 w₁ hw₁).trans (hw0 w₂ hw₂).symm
          | succ j => exact congrFun heq j
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, hu_bal, hum⟩
          refine ⟨consWord true u, Finset.mem_filter.mpr ⟨?_, ?_⟩, by funext i; simp [consWord]⟩
          · rw [ballotFinset, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (isShiftedStrictBallot_cons_iff true u).mpr ⟨by norm_num, ?_⟩⟩
            intro s
            have hs := hu_bal s
            rw [show (0 + if true = true then 1 else 0) = 1 from rfl,
              show 1 + (s.val + 1) = 1 + s.val + 1 by omega]
            exact hs
          · have h1 := onesTotal_extWord_cons_succ true u k
            unfold finOnes; rw [h1]; exact hum
  have hseg := weighted_ballotSegmentCount_le (t₀ := 1) (m₀ := 1) (N := t - 1) (m₁ := m)
    hm1 (by omega) (by simp; linarith [alphaCollatz_lt_one])
    (by rw [show 1 + (t - 1) = t by omega]; exact hx1)
  rw [← hstep_eq, show 1 + (t - 1) = t by omega,
    show (t - 1) - (m - 1) = t - m by omega,
    show ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) by rw [Nat.cast_sub ht, Nat.cast_one]; ring] at hseg
  have hpow : p ^ m * q ^ (t - m) = p * (p ^ (m - 1) * q ^ (t - m)) := by
    have hpm : p ^ m = p * p ^ (m - 1) := by
      have : p ^ ((m - 1) + 1) = p * p ^ (m - 1) := pow_succ' p (m - 1)
      rwa [show (m - 1) + 1 = m by omega] at this
    rw [hpm]; ring
  have hx0_le : ((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1 ≤ 2 := by
    simp; linarith [alphaCollatz_pos]
  have hden_cmp : ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) ≤
      4 * ((t : ℝ) * Real.sqrt (t : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_add : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by linarith
    have hsq : Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt (t : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
    nlinarith only [ht_add, hsq, Real.sqrt_nonneg (t : ℝ), ht1]
  have hleft : p ^ m * q ^ (t - m) * (ballotPrefixCount t m : ℝ) ≤
      p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ) := by
    rw [hpow]
    have h1 : p * (p ^ (m - 1) * q ^ (t - m)) * (ballotPrefixCount t m : ℝ) =
        p * (p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ)) := by ring
    rw [h1]; nlinarith only [alphaCollatz_lt_one,
      (show 0 ≤ p ^ (m - 1) * q ^ (t - m) * (ballotPrefixCount t m : ℝ) by positivity)]
  refine hleft.trans (hseg.trans ?_)
  have hnum_le : 7680000 * (((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1) * (((m : ℝ) - p * (t : ℝ)) + 1) ≤
      15360000 * (((m : ℝ) - p * (t : ℝ)) + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx0_le (by norm_num : (0 : ℝ) ≤ 7680000))
      (by linarith : 0 ≤ (m : ℝ) - p * (t : ℝ) + 1)
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) * Real.sqrt (t : ℝ) := by positivity
  calc 7680000 * (((1 : ℕ) : ℝ) - p * ((1 : ℕ) : ℝ) + 1) * (((m : ℝ) - p * (t : ℝ)) + 1) /
        ((t : ℝ) * Real.sqrt (t : ℝ))
      ≤ 15360000 * (((m : ℝ) - p * (t : ℝ)) + 1) / ((t : ℝ) * Real.sqrt (t : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le ht_pos.le
    _ ≤ 64000000 * (((m : ℝ) - p * (t : ℝ)) + 1) / (((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) := by
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hden_cmp (by linarith : 0 ≤ 15360000 * ((m : ℝ) - p * (t : ℝ) + 1))
        have h2 : (4 : ℝ) * 15360000 ≤ 64000000 := by norm_num
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (by linarith : 0 ≤ (m : ℝ) - p * (t : ℝ) + 1) ht_pos.le)
        linarith

/-- Elementary telescoping sum `∑_{d=0}^N (d + 2) * (2/3)^d ≤ 27`. -/
lemma sum_lin_two_thirds_le (N : ℕ) :
    ∑ d ∈ Finset.range N, ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d ≤ 27 := by
  have htel : ∀ n : ℕ,
      ∑ d ∈ Finset.range n, ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d =
        12 - (3 * (n : ℝ) + 12) * ((2 : ℝ) / 3) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [htel N]
  have hnn : 0 ≤ (3 * (N : ℝ) + 12) * ((2 : ℝ) / 3) ^ N := by positivity
  linarith

/-- **Theorem 3B (`0` Axioms, Exact Two-Sided Asymptotic Order of `|C_L|`):**
There exists `cBallotHi > 0` such that for all `L ≥ 2`,
`C(L, m_min(L)) / L ≤ |C_L| ≤ cBallotHi * C(L, m_min(L)) / L`. -/
theorem exact_two_sided_ballot_card_order :
    ∃ cBallotHi : ℝ, 0 < cBallotHi ∧ ∀ L : ℕ, 2 ≤ L →
      (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) ∧
      (ballotCount 0 0 L : ℝ) ≤ cBallotHi * (Nat.choose L (ballotMinM L) : ℝ) / (L : ℝ) := by
  refine ⟨24 * 64000000 * 27, by norm_num, fun L hL => ?_⟩
  set p := alphaCollatz
  set q := 1 - p
  set m0 := ballotMinM L
  have hlo : (Nat.choose L m0 : ℝ) / (L : ℝ) ≤ (ballotCount 0 0 L : ℝ) := by
    have hm0_le : m0 ≤ L := ballotMinM_le_self_of_pos (by omega : 1 ≤ L)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))]
    exact_mod_cast (by simpa only [mul_comm] using
      raney_strict_ballot_choose_lower_bound (by omega : 1 ≤ L) hm0_le (two_pow_lt_three_pow_ballotMinM L))
  have hpart : (ballotCount 0 0 L : ℝ) =
      ∑ d ∈ Finset.range (L - m0 + 1), (ballotPrefixCount L (m0 + d) : ℝ) := by
    have hnat : ballotCount 0 0 L = ∑ d ∈ Finset.range (L - m0 + 1), ballotPrefixCount L (m0 + d) := by
      unfold ballotCount ballotPrefixCount
      have hbi : ballotFinset 0 0 L = (Finset.range (L - m0 + 1)).biUnion
          (fun d => (ballotFinset 0 0 L).filter (fun w => finOnes L w = m0 + d)) := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hw
          have hlast := (Finset.mem_filter.mp hw).2 ⟨L - 1, by omega⟩
          have hm_ge : m0 ≤ finOnes L w :=
            ballotMinM_le_of_lt (by simpa [finOnes, show L - 1 + 1 = L by omega] using hlast)
          have hm_le : finOnes L w ≤ L := onesTotal_le_len_seg L _
          exact ⟨finOnes L w - m0, by omega, hw, by omega⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hwB, hwm⟩
          exact ⟨⟨finOnes L w - m0, by
            have hlast := (Finset.mem_filter.mp hwB).2 ⟨L - 1, by omega⟩
            have hm_ge : m0 ≤ finOnes L w :=
              ballotMinM_le_of_lt (by simpa [finOnes, show L - 1 + 1 = L by omega] using hlast)
            have hm_le : finOnes L w ≤ L := onesTotal_le_len_seg L _
            omega, hwB, by omega⟩, hwm⟩
        · rintro ⟨⟨_, _, hwB, _⟩, hwm⟩; exact ⟨hwB, hwm⟩
      · intro a _ b _ hne
        exact Finset.disjoint_left.mpr fun w h1 h2 =>
          hne (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    exact_mod_cast hnat
  have hratio_lt : q / p < (2 : ℝ) / 3 := one_sub_alpha_div_alpha_lt_two_thirds
  have hwt_sum : p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) ≤
      64000000 * 27 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by
    rw [hpart, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.range (L - m0 + 1),
        p ^ m0 * q ^ (L - m0) * (ballotPrefixCount L (m0 + d) : ℝ) ≤
          (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := by
      intro d hd
      have hd_le : m0 + d ≤ L := by
        have hm0_le : m0 ≤ L := ballotMinM_le_self_of_pos (by omega : 1 ≤ L)
        have := Finset.mem_range.mp hd; omega
      have hbal : 2 ^ L < 3 ^ (m0 + d) :=
        lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM L) (Nat.pow_le_pow_right (by decide) (by omega))
      have hp_bd := weighted_ballotPrefixCount_le (by omega : 1 ≤ L) hbal hd_le
      have hwt_eq : p ^ m0 * q ^ (L - m0) = (q / p) ^ d * (p ^ (m0 + d) * q ^ (L - (m0 + d))) := by
        have hp_ne : p ≠ 0 := alphaCollatz_pos.ne'
        rw [div_pow, pow_add p m0 d, show L - m0 = (L - (m0 + d)) + d by omega, pow_add q _ d]
        field_simp [hp_ne]
      have hslack : ((m0 + d : ℕ) : ℝ) - p * (L : ℝ) + 1 ≤ (d : ℝ) + 2 := by
        have hm0_hi : (m0 : ℝ) ≤ p * (L : ℝ) + 1 := by
          have hpos := ballotMinM_pos L
          have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt L (m0 - 1)).not.mp
            (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow L))
          rw [Nat.cast_sub hpos, Nat.cast_one] at hnlt; linarith
        push_cast; linarith
      have hq_nn : 0 ≤ q := by linarith [alphaCollatz_lt_one]
      have hp_nn : 0 ≤ p := alphaCollatz_pos.le
      have hpow_le : (q / p) ^ d ≤ ((2 : ℝ) / 3) ^ d :=
        pow_le_pow_left₀ (div_nonneg hq_nn hp_nn) hratio_lt.le d
      have hp_bd_nn : 0 ≤ alphaCollatz ^ (m0 + d) * (1 - alphaCollatz) ^ (L - (m0 + d)) *
          (ballotPrefixCount L (m0 + d) : ℝ) :=
        mul_nonneg (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg hq_nn _)) (Nat.cast_nonneg _)
      calc p ^ m0 * q ^ (L - m0) * (ballotPrefixCount L (m0 + d) : ℝ)
          = (q / p) ^ d * (p ^ (m0 + d) * q ^ (L - (m0 + d)) * (ballotPrefixCount L (m0 + d) : ℝ)) := by
              rw [hwt_eq]; ring
        _ ≤ ((2 : ℝ) / 3) ^ d * (64000000 * (((m0 + d : ℕ) : ℝ) - p * (L : ℝ) + 1) /
              (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) :=
              mul_le_mul hpow_le hp_bd hp_bd_nn (by positivity)
        _ ≤ ((2 : ℝ) / 3) ^ d * (64000000 * ((d : ℝ) + 2) /
              (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
              (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := by ring
    calc _ ≤ ∑ d ∈ Finset.range (L - m0 + 1),
              (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
                (((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d) := Finset.sum_le_sum hterm
      _ = (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) *
            ∑ d ∈ Finset.range (L - m0 + 1), ((d : ℝ) + 2) * ((2 : ℝ) / 3) ^ d :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (64000000 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1))) * 27 :=
            mul_le_mul_of_nonneg_left (sum_lin_two_thirds_le _) (by positivity)
      _ = 64000000 * 27 / (((L : ℝ) + 1) * Real.sqrt ((L : ℝ) + 1)) := by ring
  have hbin_lb := pBin_ballotMinM_ge_const_div_sqrt hL
  unfold pBin at hbin_lb
  have hwt_pos : 0 < p ^ m0 * q ^ (L - m0) := by
    exact mul_pos (pow_pos alphaCollatz_pos m0) (pow_pos (by linarith [alphaCollatz_lt_one]) _)
  have hhi : (ballotCount 0 0 L : ℝ) ≤ (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) / (L : ℝ) := by
    have hL_le_L1 : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
    have h1 : (p ^ m0 * q ^ (L - m0)) * (ballotCount 0 0 L : ℝ) * (L : ℝ) *
        (24 * Real.sqrt ((L : ℝ) + 1)) ≤ 24 * 64000000 * 27 := by
      have hsq : 0 < Real.sqrt ((L : ℝ) + 1) := by positivity
      have hLp : 0 < (L : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (mul_pos hLp hsq)] at hwt_sum
      nlinarith only [hwt_sum, hL_le_L1, hsq, (show 0 ≤ p ^ m0 * q ^ (L - m0) * (ballotCount 0 0 L : ℝ) by positivity)]
    have h2 : (1 : ℝ) ≤ 24 * Real.sqrt ((L : ℝ) + 1) * (p ^ m0 * q ^ (L - m0) * (Nat.choose L m0 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hbin_lb; linarith
    have h3 : (ballotCount 0 0 L : ℝ) * (L : ℝ) * (p ^ m0 * q ^ (L - m0)) ≤
        (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) * (p ^ m0 * q ^ (L - m0)) := by
      have hpos : 0 < Real.sqrt ((L : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 24 * 64000000 * 27)
      nlinarith only [h1, h2, hpos]
    have h4 : (ballotCount 0 0 L : ℝ) * (L : ℝ) ≤ (24 * 64000000 * 27) * (Nat.choose L m0 : ℝ) :=
      le_of_mul_le_mul_right h3 hwt_pos
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))).mpr h4
  exact ⟨hlo, hhi⟩

end

end CollatzAnalytic.ExactTwoSidedBallotOrderBase

/- APAF Bioinformatics | ExactTwoSidedBallotOrderBase.lean | Approved | 2026-12-20 -/
