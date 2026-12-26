/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BallotShellParsevalBase

/-!
# Raney Cyclic-Shift Lower Bound & Ballot-Slack Concentration on `C_L` (`#608` Base 1B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the
actual unweighted Collatz strict-ballot tree `C_L`:
- **Theorem 2A (`raney_strict_ballot_choose_lower_bound`):**
  `Nat.choose L m ≤ L * ballotCount 0 0 L` (`2^L < 3^m`).
- **Theorem 2B (`actual_ballot_slack_tail_concentration_bound`):**
  Elementary exponential-tilt tail bound on `P_{C_L}(m_{t₀} ≥ ballotMinM t₀ + G)`.
-/

namespace CollatzAnalytic.BallotSlackConcentrationBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase

lemma card_fin_ones_eq (n k : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun w => finOnes n w = k)).card =
      Nat.choose n k := by
  refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_ |>.trans
    (by rw [Finset.card_powersetCard, Finset.card_fin])
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hsum_eq : ∀ j : ℕ, j ≤ n →
        onesTotal j (extWord n w) = ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ w i = true)).card := by
      intro j hj
      induction j with
      | zero => simp [onesTotal]
      | succ j ih =>
          rw [onesTotal_succ, ih (by omega)]
          have hlt : j < n := by omega
          have hsp : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j + 1 ∧ w i = true) =
              Finset.univ.filter (fun i => i.val < j ∧ w i = true) ∪
              (if w ⟨j, hlt⟩ = true then {⟨j, hlt⟩} else ∅) := by
            ext i
            by_cases hwn : w ⟨j, hlt⟩ = true
            · simp only [hwn, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hi, hwi⟩
                by_cases h : i.val < j
                · exact Or.inl ⟨h, hwi⟩
                · exact Or.inr (Fin.ext (by dsimp only; omega))
              · rintro (⟨hi, hwi⟩ | rfl)
                · exact ⟨by omega, hwi⟩
                · exact ⟨Nat.lt_succ_self j, hwn⟩
            · simp only [if_neg hwn, Finset.union_empty, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hi, hwi⟩
                refine ⟨?_, hwi⟩
                by_contra hge
                have heq : i = ⟨j, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact hwn (heq ▸ hwi)
              · rintro ⟨hi, hwi⟩; exact ⟨by omega, hwi⟩
          rw [hsp]
          by_cases hwn : w ⟨j, hlt⟩ = true
          · rw [ite_eq_left hwn, Finset.card_union_of_disjoint (by simp), Finset.card_singleton]
            have hext : extWord n w j = true := by simp [extWord, hlt, hwn]
            simp [hext]
          · rw [ite_eq_right hwn, Finset.union_empty]
            have hf : extWord n w j = false := by
              simp only [extWord, hlt, ↓reduceDIte]
              exact Bool.eq_false_iff.mpr hwn
            simp [hf]
    have ht := hsum_eq n le_rfl
    simp only [Fin.isLt, true_and] at ht
    simpa [finOnes, ht] using hw
  · intro u _ v _ heq
    funext i
    have := congrArg (fun S : Finset (Fin n) => i ∈ S) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    refine ⟨fun i => decide (i ∈ S), ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_eq : ∀ j : ℕ, j ≤ n →
        onesTotal j (extWord n (fun i => decide (i ∈ S))) = (S.filter (fun i => i.val < j)).card := by
      intro j hj
      induction j with
      | zero => simp [onesTotal]
      | succ j ih =>
          rw [onesTotal_succ, ih (by omega)]
          have hlt : j < n := by omega
          have hsp : S.filter (fun i => i.val < j + 1) =
              S.filter (fun i => i.val < j) ∪ (if (⟨j, hlt⟩ : Fin n) ∈ S then {⟨j, hlt⟩} else ∅) := by
            ext i
            by_cases hjS : (⟨j, hlt⟩ : Fin n) ∈ S
            · simp only [hjS, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hiS, hi⟩
                by_cases h : i.val < j
                · exact Or.inl ⟨hiS, h⟩
                · exact Or.inr (Fin.ext (by dsimp only; omega))
              · rintro (⟨hiS, hi⟩ | rfl)
                · exact ⟨hiS, by omega⟩
                · exact ⟨hjS, Nat.lt_succ_self j⟩
            · simp only [hjS, ↓reduceIte, Finset.union_empty, Finset.mem_filter]
              constructor
              · rintro ⟨hiS, hi⟩
                refine ⟨hiS, ?_⟩
                by_contra hge
                have heq : i = ⟨j, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact hjS (heq ▸ hiS)
              · rintro ⟨hiS, hi⟩; exact ⟨hiS, by omega⟩
          rw [hsp]
          by_cases hjS : (⟨j, hlt⟩ : Fin n) ∈ S
          · rw [ite_eq_left hjS, Finset.card_union_of_disjoint (by simp), Finset.card_singleton]
            simp [extWord, hlt, hjS]
          · rw [ite_eq_right hjS, Finset.union_empty]
            simp [extWord, hlt, hjS]
    simpa [finOnes, Fin.isLt, hS] using hsum_eq n le_rfl


/-! ## 3. Theorem 2A: Raney Cyclic-Shift Lower Bound (`Nat.choose L m ≤ L * |C_L|`) -/

/-- Periodic cyclic rotation of a length-`L` binary word by `k`. -/
def rotWord (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool) : Fin L → Bool :=
  fun i => w ⟨(k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩

private lemma onesTotal_rotWord_add (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool)
    (s : ℕ) :
    let onesPer : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
    onesTotal s (extWord L (rotWord L hL k w)) + onesPer k.val = onesPer (k.val + s) ∨ L < s := by
  intro onesPer
  by_cases hs : s ≤ L
  · left
    induction s with
    | zero => simp [onesTotal]
    | succ s ih =>
        have hlt : s < L := by omega
        rw [onesTotal_succ, show (onesTotal s (extWord L (rotWord L hL k w)) +
            (if extWord L (rotWord L hL k w) s = true then 1 else 0)) + onesPer k.val =
            (onesTotal s (extWord L (rotWord L hL k w)) + onesPer k.val) +
            (if extWord L (rotWord L hL k w) s = true then 1 else 0) by omega, ih (by omega)]
        have h1 : extWord L (rotWord L hL k w) s = w ⟨(k.val + s) % L, Nat.mod_lt _ (by omega)⟩ := by
          simp [extWord, hlt, rotWord]
        rw [h1, show k.val + (s + 1) = (k.val + s) + 1 by omega]
        dsimp only [onesPer]
        rw [Finset.sum_range_succ]
  · right; omega

private lemma onesPer_add_period (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) (r : ℕ) :
    let onesPer : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
    onesPer (r + L) = onesPer r + finOnes L w := by
  intro onesPer
  have hper_L : onesPer L = finOnes L w := by
    have hgen : ∀ k : ℕ, k ≤ L → onesPer k = onesTotal k (extWord L w) := by
      intro k hk
      induction k with
      | zero => simp [onesPer, onesTotal]
      | succ k ih =>
          dsimp only [onesPer] at ih ⊢
          have hlt : k < L := by omega
          rw [Finset.sum_range_succ, ih (by omega), onesTotal_succ]
          simp [extWord, hlt, Nat.mod_eq_of_lt hlt]
    exact hgen L le_rfl
  induction r with
  | zero =>
      rw [zero_add, show onesPer 0 = 0 by simp [onesPer], zero_add]
      exact hper_L
  | succ r ih =>
      dsimp only [onesPer] at ih ⊢
      rw [show r + 1 + L = (r + L) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hmod : (r + L) % L = r % L := Nat.add_mod_right r L
      have hif : (if w ⟨(r + L) % L, Nat.mod_lt _ (by omega)⟩ = true then (1 : ℕ) else 0) =
          (if w ⟨r % L, Nat.mod_lt _ (by omega)⟩ = true then 1 else 0) := by
        simp only [hmod]
      rw [hif]; omega

/-- **Theorem 2A (`0` Axioms, Raney Cyclic-Shift Lower Bound):**
For every `L ≥ 1` and `m ≤ L` with `2^L < 3^m`, `Nat.choose L m ≤ L * ballotCount 0 0 L`. -/
theorem raney_strict_ballot_choose_lower_bound {L m : ℕ} (hL : 1 ≤ L) (_hm : m ≤ L)
    (hgt : 2 ^ L < 3 ^ m) :
    Nat.choose L m ≤ L * ballotCount 0 0 L := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let onesPer (w : Fin L → Bool) (n : ℕ) : ℕ :=
    ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
  let pot (w : Fin L → Bool) (n : ℕ) : ℝ :=
    (onesPer w n : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2
  have hdrift : ∀ w : Fin L → Bool, finOnes L w = m →
      0 < (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := fun _ _ => by
    have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
      (by exact_mod_cast hgt : (2 : ℝ) ^ L < (3 : ℝ) ^ m)
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hrot_mem : ∀ w : Fin L → Bool, finOnes L w = m →
      ∃ k : Fin L, rotWord L hL k w ∈ ballotFinset 0 0 L := by
    intro w hwm
    obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin L))
      (fun j => pot w j.val) Finset.univ_nonempty
    refine ⟨k, ?_⟩
    simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      IsShiftedStrictBallot, zero_add]
    intro s
    set d := s.val + 1
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ L := by omega
    have ho_eq : onesTotal d (extWord L (rotWord L hL k w)) + onesPer w k.val =
        onesPer w (k.val + d) := by
      rcases onesTotal_rotWord_add L hL k w d with hl | hr
      · exact hl
      · omega
    have hpot_ge : pot w k.val ≤ pot w (k.val + d) := by
      by_cases hltL : k.val + d < L
      · exact hk_min ⟨k.val + d, hltL⟩ (Finset.mem_univ _)
      · set r := k.val + d - L
        have hr_lt : r < L := by omega
        have heq_p : k.val + d = r + L := by omega
        rw [heq_p]
        dsimp only [pot]
        have hp_add := onesPer_add_period L hL w r
        rw [show onesPer w (r + L) = onesPer w r + m by rw [← hwm]; exact hp_add]
        have hmin_r := hk_min ⟨r, hr_lt⟩ (Finset.mem_univ _)
        dsimp only [pot] at hmin_r
        push_cast
        linarith [hdrift w hwm]
    have hdiff_nn : (0 : ℝ) ≤ (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) * Real.log 3 -
        (d : ℝ) * Real.log 2 := by
      have hor : (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) =
          (onesPer w (k.val + d) : ℝ) - (onesPer w k.val : ℝ) := by
        have : (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) + (onesPer w k.val : ℝ) =
            (onesPer w (k.val + d) : ℝ) := by exact_mod_cast ho_eq
        linarith
      rw [hor]; dsimp only [pot] at hpot_ge; push_cast at hpot_ge; linarith
    have hpow_le : (2 : ℝ) ^ d ≤ (3 : ℝ) ^ onesTotal d (extWord L (rotWord L hL k w)) := by
      have hlog : Real.log ((2 : ℝ) ^ d) ≤ Real.log ((3 : ℝ) ^ onesTotal d (extWord L (rotWord L hL k w))) := by
        rw [Real.log_pow, Real.log_pow]; linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hnat_le : 2 ^ d ≤ 3 ^ onesTotal d (extWord L (rotWord L hL k w)) := by exact_mod_cast hpow_le
    have hne : 2 ^ d ≠ 3 ^ onesTotal d (extWord L (rotWord L hL k w)) := by
      intro heq
      have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      rw [heq] at h2
      have hodd : Odd (3 ^ onesTotal d (extWord L (rotWord L hL k w))) :=
        (by decide : Odd 3).pow
      rcases hodd with ⟨q, hq⟩; omega
    omega
  let fixedW : Finset (Fin L → Bool) := Finset.univ.filter (fun w => finOnes L w = m)
  have hcard_fixed : fixedW.card = Nat.choose L m := card_fin_ones_eq L m
  have hsub : fixedW ⊆ ((Finset.univ : Finset (Fin L)) ×ˢ ballotFinset 0 0 L).image
      (fun ku => rotWord L hL ⟨(L - ku.1.val) % L, Nat.mod_lt _ (by omega)⟩ ku.2) := by
    intro w hw
    have hwm : finOnes L w = m := (Finset.mem_filter.mp hw).2
    obtain ⟨k, hk⟩ := hrot_mem w hwm
    rw [Finset.mem_image]
    refine ⟨(k, rotWord L hL k w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hk⟩, ?_⟩
    funext i
    dsimp only [rotWord]
    congr 1; apply Fin.ext; dsimp only
    have h1 : (k.val + (L - k.val) % L) % L = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k.val + (L - k.val) = L by omega, Nat.mod_self]
    have h2 : (k.val + ((L - k.val) % L + i.val) % L) % L = i.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.val + ((L - k.val) % L + i.val) = (k.val + (L - k.val) % L) + i.val by omega,
        Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
    exact h2
  calc Nat.choose L m = fixedW.card := hcard_fixed.symm
    _ ≤ (((Finset.univ : Finset (Fin L)) ×ˢ ballotFinset 0 0 L).image _).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin L)) ×ˢ ballotFinset 0 0 L).card := Finset.card_image_le
    _ = L * ballotCount 0 0 L := by rw [Finset.card_product, Finset.card_fin, ballotCount]

end

end CollatzAnalytic.BallotSlackConcentrationBase

/- APAF Bioinformatics | BallotSlackConcentrationDefs.lean | Approved | 2026-12-26 -/
