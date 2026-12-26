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

private lemma card_fin_ones_eq (n k : ℕ) :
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


/-! ## 4. Theorem 2B: Elementary Exponential-Tilt Ballot-Slack Concentration -/

private lemma exp_le_one_add_sq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (by decide : 0 < 3)
  have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num [Nat.factorial]
  rw [hsum] at h
  have hrem : |u| ^ 3 * (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ))) =
      (2 / 9 : ℝ) * |u| ^ 3 := by
    norm_num [Nat.factorial]; ring
  rw [hrem] at h
  have h3 : |u| ^ 3 ≤ |u| ^ 2 := by
    have : 0 ≤ |u| ^ 2 := sq_nonneg _
    nlinarith [hu]
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hup := (abs_le.mp h).2
  have h1 : (2 / 9 : ℝ) * |u| ^ 3 ≤ (2 / 9 : ℝ) * u ^ 2 := by
    rw [← hsq]; linarith
  nlinarith [sq_nonneg u]

private lemma binomial_mgf_tilt_le {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - p) * Real.exp (-η * p) + p * Real.exp (η * (1 - p)) ≤ Real.exp (η ^ 2 / 4) := by
  have h1 : |-η * p| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hη0, abs_of_nonneg hp0]
    nlinarith
  have h2 : |η * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hη0, abs_of_nonneg (by linarith)]
    nlinarith
  have he1 := exp_le_one_add_sq_of_abs_le_one h1
  have he2 := exp_le_one_add_sq_of_abs_le_one h2
  have hcomb : (1 - p) * Real.exp (-η * p) + p * Real.exp (η * (1 - p)) ≤
      1 + η ^ 2 * p * (1 - p) := by
    nlinarith [mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ 1 - p),
      mul_le_mul_of_nonneg_left he2 hp0]
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  exact hcomb.trans (by
    have hstep : 1 + η ^ 2 * p * (1 - p) ≤ 1 + η ^ 2 / 4 := by nlinarith [sq_nonneg η]
    exact hstep.trans (by linarith [Real.add_one_le_exp (η ^ 2 / 4)]))

private lemma binomial_mode_lower_bound {L m : ℕ} (hL : 1 ≤ L) (hm : m ≤ L) :
    (1 : ℝ) / ((L : ℝ) + 1) ≤
      (Nat.choose L m : ℝ) * ((m : ℝ) / (L : ℝ)) ^ m * (1 - (m : ℝ) / (L : ℝ)) ^ (L - m) := by
  set p : ℝ := (m : ℝ) / (L : ℝ)
  let term (k : ℕ) : ℝ := (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    dsimp only [p]; rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hm
  have hsum : ∑ k ∈ Finset.range (L + 1), term k = 1 := by
    have h := add_pow p (1 - p) L
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [term]; ring
  have hmax : ∀ k ∈ Finset.range (L + 1), term k ≤ term m := by
    have hinc : ∀ k : ℕ, k < m → term k ≤ term (k + 1) := by
      intro k hk
      dsimp only [term]
      have hkL : k < L := by omega
      have hch : (Nat.choose L (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (Nat.choose L k : ℝ) * ((L - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq L k
      have hstep : (k + 1 : ℝ) * (1 - p) ≤ (L - k : ℝ) * p := by
        dsimp only [p]
        have hLp : (0 : ℝ) < (L : ℝ) := by positivity
        field_simp [hLp.ne']
        have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
        nlinarith
      have hch_r : (Nat.choose L (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose L k : ℝ) * ((L : ℝ) - (k : ℝ)) := by
        simpa [Nat.cast_sub hkL.le] using hch
      have hmul : (Nat.choose L k : ℝ) * (1 - p) ≤ (Nat.choose L (k + 1) : ℝ) * p := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (Nat.choose L k : ℝ) * ((k : ℝ) + 1) * (1 - p) ≤
            (Nat.choose L k : ℝ) * ((L : ℝ) - (k : ℝ)) * p := by
          have := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (Nat.choose L k))
          linarith
        rw [← hch_r] at h1
        exact le_of_mul_le_mul_right (by linarith) hk1_pos
      have hpow : p ^ k * (1 - p) ^ (L - (k + 1)) ≥ 0 := by positivity
      calc (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k)
          = ((Nat.choose L k : ℝ) * (1 - p)) * (p ^ k * (1 - p) ^ (L - (k + 1))) := by
              rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ]; ring
        _ ≤ ((Nat.choose L (k + 1) : ℝ) * p) * (p ^ k * (1 - p) ^ (L - (k + 1))) :=
              mul_le_mul_of_nonneg_right hmul hpow
        _ = (Nat.choose L (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (L - (k + 1)) := by
              rw [pow_succ]; ring
    have hdec : ∀ k : ℕ, m ≤ k → k < L → term (k + 1) ≤ term k := by
      intro k hmk hkL
      dsimp only [term]
      have hch : (Nat.choose L (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose L k : ℝ) * ((L : ℝ) - (k : ℝ)) := by
        have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq L k)
        simpa [Nat.cast_sub hkL.le] using this
      have hstep : (L - k : ℝ) * p ≤ (k + 1 : ℝ) * (1 - p) := by
        dsimp only [p]
        have hLp : (0 : ℝ) < (L : ℝ) := by positivity
        field_simp [hLp.ne']
        have hmk_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
        have hmL_r : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm
        nlinarith
      have hmul : (Nat.choose L (k + 1) : ℝ) * p ≤ (Nat.choose L k : ℝ) * (1 - p) := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (Nat.choose L k : ℝ) * ((L : ℝ) - (k : ℝ)) * p ≤
            (Nat.choose L k : ℝ) * ((k : ℝ) + 1) * (1 - p) := by
          have := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (Nat.choose L k))
          linarith
        rw [← hch] at h1
        exact le_of_mul_le_mul_right (by linarith) hk1_pos
      have hpow : p ^ k * (1 - p) ^ (L - (k + 1)) ≥ 0 := by positivity
      calc (Nat.choose L (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (L - (k + 1))
          = ((Nat.choose L (k + 1) : ℝ) * p) * (p ^ k * (1 - p) ^ (L - (k + 1))) := by
              rw [pow_succ]; ring
        _ ≤ ((Nat.choose L k : ℝ) * (1 - p)) * (p ^ k * (1 - p) ^ (L - (k + 1))) :=
              mul_le_mul_of_nonneg_right hmul hpow
        _ = (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k) := by
              rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ]; ring
    intro k hk
    have hkL : k ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases hkm : k ≤ m
    · have hchain : ∀ d : ℕ, d ≤ m → term (m - d) ≤ term m := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
            have hlt : m - (d + 1) < m := by omega
            have hsucc : m - (d + 1) + 1 = m - d := by omega
            exact (hinc (m - (d + 1)) hlt).trans (by rw [hsucc]; exact ih (by omega))
      simpa [show m - (m - k) = k by omega] using hchain (m - k) (by omega)
    · have : ∀ j : ℕ, m ≤ j → j ≤ L → term j ≤ term m := fun j hmj hjL => by
        induction j, hmj using Nat.le_induction with
        | base => exact le_rfl
        | succ j hmj ihj => exact (hdec j hmj (by omega)).trans (ihj (by omega))
      exact this k (by omega) hkL
  have h1 : (1 : ℝ) ≤ ((L : ℝ) + 1) * term m := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (L + 1), term k := hsum.symm
      _ ≤ ∑ _k ∈ Finset.range (L + 1), term m := Finset.sum_le_sum hmax
      _ = ((L : ℝ) + 1) * term m := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith


private lemma choose_step_le_three_fifths {L m : ℕ} (hm : ballotMinM L ≤ m) :
    (Nat.choose L (m + 1) : ℝ) ≤ (3 / 5 : ℝ) * (Nat.choose L m : ℝ) := by
  by_cases hmL : L ≤ m
  · have h0 : Nat.choose L (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]; positivity
  · have hch : (Nat.choose L (m + 1) : ℝ) * ((m : ℝ) + 1) =
        (Nat.choose L m : ℝ) * ((L - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq L m
    have hsl : 5 * (L - m) ≤ 3 * (m + 1) := by
      have h0 := five_mul_sub_ballotMinM_le L
      omega
    have hsl_r : 5 * ((L - m : ℕ) : ℝ) ≤ 3 * ((m : ℝ) + 1) := by exact_mod_cast hsl
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsl_r (Nat.cast_nonneg (Nat.choose L m))]

private lemma choose_add_le_pow_three_fifths {L k : ℕ} :
    (Nat.choose L (ballotMinM L + k) : ℝ) ≤
      (3 / 5 : ℝ) ^ k * (Nat.choose L (ballotMinM L) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show ballotMinM L + (k + 1) = (ballotMinM L + k) + 1 by omega, pow_succ']
      calc (Nat.choose L (ballotMinM L + k + 1) : ℝ)
          ≤ (3 / 5 : ℝ) * (Nat.choose L (ballotMinM L + k) : ℝ) :=
              choose_step_le_three_fifths (Nat.le_add_right _ _)
        _ ≤ (3 / 5 : ℝ) * ((3 / 5 : ℝ) ^ k * (Nat.choose L (ballotMinM L) : ℝ)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 5 : ℝ) * (3 / 5 : ℝ) ^ k * (Nat.choose L (ballotMinM L) : ℝ) := by ring

private lemma binom_tail_chernoff {t₀ m₀ : ℕ} {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀) ≤
      Real.exp (-η * ((m₀ : ℝ) - (t₀ : ℝ) * p) + η ^ 2 * (t₀ : ℝ) / 4) := by
  by_cases hm : t₀ < m₀
  · rw [Nat.choose_eq_zero_of_lt hm]
    simpa only [Nat.cast_zero, zero_mul] using (Real.exp_pos _).le
  · have hm_le : m₀ ≤ t₀ := by omega
    have h1 : (Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀) *
          Real.exp (η * ((m₀ : ℝ) - (t₀ : ℝ) * p)) ≤
        ∑ j ∈ Finset.range (t₀ + 1),
          (Nat.choose t₀ j : ℝ) * (p * Real.exp (η * (1 - p))) ^ j *
            ((1 - p) * Real.exp (-η * p)) ^ (t₀ - j) := by
      have hterm : (Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀) *
            Real.exp (η * ((m₀ : ℝ) - (t₀ : ℝ) * p)) =
          (Nat.choose t₀ m₀ : ℝ) * (p * Real.exp (η * (1 - p))) ^ m₀ *
            ((1 - p) * Real.exp (-η * p)) ^ (t₀ - m₀) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have he : Real.exp ((m₀ : ℝ) * (η * (1 - p))) * Real.exp (((t₀ - m₀ : ℕ) : ℝ) * (-η * p)) =
            Real.exp (η * ((m₀ : ℝ) - (t₀ : ℝ) * p)) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hm_le]; ring
        calc _ = (Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀) *
              (Real.exp ((m₀ : ℝ) * (η * (1 - p))) * Real.exp (((t₀ - m₀ : ℕ) : ℝ) * (-η * p))) := by
                rw [he]
          _ = _ := by ring
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun j => (Nat.choose t₀ j : ℝ) * (p * Real.exp (η * (1 - p))) ^ j *
          ((1 - p) * Real.exp (-η * p)) ^ (t₀ - j))
        (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) _))
          (pow_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) _))
        (Finset.mem_range.mpr (by omega))
    have hsum_eq : ∑ j ∈ Finset.range (t₀ + 1),
          (Nat.choose t₀ j : ℝ) * (p * Real.exp (η * (1 - p))) ^ j *
            ((1 - p) * Real.exp (-η * p)) ^ (t₀ - j) =
        ((1 - p) * Real.exp (-η * p) + p * Real.exp (η * (1 - p))) ^ t₀ := by
      rw [add_comm ((1 - p) * Real.exp (-η * p)), add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmgf : ((1 - p) * Real.exp (-η * p) + p * Real.exp (η * (1 - p))) ^ t₀ ≤
        Real.exp (η ^ 2 * (t₀ : ℝ) / 4) := by
      calc _ ≤ (Real.exp (η ^ 2 / 4)) ^ t₀ :=
            pow_le_pow_left₀ (by positivity) (binomial_mgf_tilt_le hp0 hp1 hη0 hη1) t₀
        _ = Real.exp ((t₀ : ℝ) * (η ^ 2 / 4)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (η ^ 2 * (t₀ : ℝ) / 4) := by congr 1; ring
    have hbd := h1.trans (hsum_eq.le.trans hmgf)
    have hmul := mul_le_mul_of_nonneg_right hbd
      (Real.exp_pos (-(η * ((m₀ : ℝ) - (t₀ : ℝ) * p)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    convert hmul using 2; ring

/-- **Theorem 2B (`0` Axioms, Elementary Exponential-Tilt Ballot-Slack Concentration):**
For every `L ≥ 1`, `t₀ ≤ L`, `G ≥ 4`, and `0 ≤ η ≤ 1`,
`P_{C_L}(m_{t₀} ≥ ballotMinM t₀ + G)` satisfies the explicit Raney + Chernoff tail bound. -/
theorem actual_ballot_slack_tail_concentration_bound {L t₀ G : ℕ} {η : ℝ}
    (hL : 1 ≤ L) (ht₀ : t₀ ≤ L) (hG : 4 ≤ G) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (((ballotFinset 0 0 L).filter
        (fun w => ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w))).card : ℝ) /
      (ballotCount 0 0 L : ℝ) ≤
      (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
      (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
        Real.exp (-η * ((G : ℝ) / 2 - 1) + η ^ 2 * (t₀ : ℝ) / 4) := by
  set S := (ballotFinset 0 0 L).filter (fun w => ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w))
  set S₁ := S.filter (fun w => ballotMinM L + G / 2 ≤ finOnes L w)
  set S₂ := S.filter (fun w => ¬ (ballotMinM L + G / 2 ≤ finOnes L w))
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hcard_split : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun w => ballotMinM L + G / 2 ≤ finOnes L w)).symm
  have hraney : (Nat.choose L (ballotMinM L) : ℝ) ≤ (L : ℝ) * (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast raney_strict_ballot_choose_lower_bound hL (ballotMinM_le_self_of_pos hL)
      (two_pow_lt_three_pow_ballotMinM L)
  have hS1_bd : (S₁.card : ℝ) / (ballotCount 0 0 L : ℝ) ≤
      (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) := by
    have hcov : S₁.card ≤ ∑ m ∈ Finset.Icc (ballotMinM L + G / 2) L, Nat.choose L m := by
      have hbi : S₁ ⊆ (Finset.Icc (ballotMinM L + G / 2) L).biUnion
          (fun m => Finset.univ.filter (fun w : Fin L → Bool => finOnes L w = m)) := by
        intro w hw
        have h1 := (Finset.mem_filter.mp hw).2
        have hle : finOnes L w ≤ L := MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.onesTotal_le_len L (extWord L w)
        exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_Icc.mpr ⟨h1, hle⟩, by simp⟩
      calc S₁.card ≤ _ := Finset.card_le_card hbi
        _ ≤ ∑ m ∈ Finset.Icc (ballotMinM L + G / 2) L, _ := Finset.card_biUnion_le
        _ = _ := Finset.sum_congr rfl fun m _ => card_fin_ones_eq L m
    have hsum_bd : (∑ m ∈ Finset.Icc (ballotMinM L + G / 2) L, (Nat.choose L m : ℝ)) ≤
        ((L : ℝ) + 1) * ((3 / 5 : ℝ) ^ (G / 2) * (Nat.choose L (ballotMinM L) : ℝ)) := by
      calc _ ≤ ∑ _m ∈ Finset.Icc (ballotMinM L + G / 2) L,
            ((3 / 5 : ℝ) ^ (G / 2) * (Nat.choose L (ballotMinM L) : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hge := (Finset.mem_Icc.mp hm).1
            rw [show m = ballotMinM L + (m - ballotMinM L) by omega]
            exact (choose_add_le_pow_three_fifths (L := L) (k := m - ballotMinM L)).trans
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (Nat.cast_nonneg _))
        _ = ((Finset.Icc (ballotMinM L + G / 2) L).card : ℝ) *
              ((3 / 5 : ℝ) ^ (G / 2) * (Nat.choose L (ballotMinM L) : ℝ)) := by simp
        _ ≤ ((L : ℝ) + 1) * ((3 / 5 : ℝ) ^ (G / 2) * (Nat.choose L (ballotMinM L) : ℝ)) := by
            have hcrd : (Finset.Icc (ballotMinM L + G / 2) L).card ≤ L + 1 := by
              rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcrd) (by positivity)
    rw [div_le_iff₀ hcnt_pos]
    have hS1_nat : (S₁.card : ℝ) ≤
        ∑ m ∈ Finset.Icc (ballotMinM L + G / 2) L, (Nat.choose L m : ℝ) := by
      exact_mod_cast hcov
    calc (S₁.card : ℝ) ≤ ((L : ℝ) + 1) * ((3 / 5 : ℝ) ^ (G / 2) * (Nat.choose L (ballotMinM L) : ℝ)) :=
          hS1_nat.trans hsum_bd
      _ ≤ ((L : ℝ) + 1) * ((3 / 5 : ℝ) ^ (G / 2) * ((L : ℝ) * (ballotCount 0 0 L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraney (by positivity)) (by positivity)
      _ = (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) * (ballotCount 0 0 L : ℝ) := by ring
  have hS2_bd : (S₂.card : ℝ) / (ballotCount 0 0 L : ℝ) ≤
      (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
        Real.exp (-η * ((G : ℝ) / 2 - 1) + η ^ 2 * (t₀ : ℝ) / 4) := by
    set s := L - t₀
    have hLs : t₀ + s = L := by omega
    set E := Real.exp (-η * ((G : ℝ) / 2 - 1) + η ^ 2 * (t₀ : ℝ) / 4)
    let pairs := Finset.Ico (ballotMinM L) (ballotMinM L + G / 2) ×ˢ Finset.Icc (ballotMinM t₀ + G) t₀
    have hpair_bd : ∀ pm ∈ pairs,
        (((S₂.filter (fun w => finOnes L w = pm.1 ∧ onesTotal t₀ (extWord L w) = pm.2)).card : ℝ)) ≤
        (L : ℝ) * ((L : ℝ) + 1) * E * (ballotCount 0 0 L : ℝ) := by
      intro ⟨mL, m₀⟩ hpm
      simp only [pairs, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hpm
      rcases hpm with ⟨⟨hmL_lo, hmL_hi⟩, ⟨hm0_lo, hm0_hi⟩⟩
      by_cases hmL_le : mL ≤ L
      swap
      · have hemp : S₂.filter (fun w => finOnes L w = mL ∧ onesTotal t₀ (extWord L w) = m₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h1 _
          have hle : finOnes L w ≤ L := MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.onesTotal_le_len L (extWord L w)
          omega
        rw [hemp]; simp; positivity
      by_cases hm0_leL : m₀ ≤ mL
      swap
      · have hemp : S₂.filter (fun w => finOnes L w = mL ∧ onesTotal t₀ (extWord L w) = m₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h1 h2
          have hmono : onesTotal t₀ (extWord L w) ≤ finOnes L w := by
            have : ∀ k : ℕ, t₀ + k ≤ L → onesTotal t₀ (extWord L w) ≤ onesTotal (t₀ + k) (extWord L w) := by
              intro k hk; induction k with
              | zero => simp
              | succ k ih =>
                  rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, onesTotal_succ]
                  have := ih (by omega); split_ifs <;> omega
            simpa [finOnes, hLs] using this s (by omega)
          omega
        rw [hemp]; simp; positivity
      have hcard_pair : (S₂.filter (fun w => finOnes L w = mL ∧ onesTotal t₀ (extWord L w) = m₀)).card ≤
          Nat.choose t₀ m₀ * Nat.choose s (mL - m₀) := by
        let prefixW (w : Fin L → Bool) : Fin t₀ → Bool := fun i => w ⟨i.val, by omega⟩
        let suffixW (w : Fin L → Bool) : Fin s → Bool := fun i => w ⟨t₀ + i.val, by omega⟩
        have hones_pre : ∀ w : Fin L → Bool,
            finOnes t₀ (prefixW w) = onesTotal t₀ (extWord L w) := by
          intro w
          have hgen : ∀ k : ℕ, k ≤ t₀ →
              onesTotal k (extWord t₀ (prefixW w)) = onesTotal k (extWord L w) := by
            intro k hk; induction k with
            | zero => simp [onesTotal]
            | succ k ih =>
                rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                have h1 : k < t₀ := by omega
                have h2 : k < L := by omega
                simp [extWord, h1, h2, prefixW]
          exact hgen t₀ le_rfl
        have hones_suf : ∀ w : Fin L → Bool,
            onesTotal t₀ (extWord L w) + finOnes s (suffixW w) = finOnes L w := by
          intro w
          have hgen : ∀ k : ℕ, k ≤ s →
              onesTotal t₀ (extWord L w) + onesTotal k (extWord s (suffixW w)) =
                onesTotal (t₀ + k) (extWord L w) := by
            intro k hk; induction k with
            | zero => simp [onesTotal]
            | succ k ih =>
                rw [onesTotal_succ, show t₀ + (k + 1) = (t₀ + k) + 1 by omega, onesTotal_succ]
                have h1 : k < s := by omega
                have h2 : t₀ + k < L := by omega
                have heq_b : extWord s (suffixW w) k = extWord L w (t₀ + k) := by
                  simp [extWord, h1, h2, suffixW]
                rw [heq_b]
                have := ih (by omega)
                split_ifs <;> omega
          simpa [finOnes, hLs] using hgen s le_rfl
        have hsub : S₂.filter (fun w => finOnes L w = mL ∧ onesTotal t₀ (extWord L w) = m₀) ⊆
            ((Finset.univ.filter (fun u : Fin t₀ → Bool => finOnes t₀ u = m₀)) ×ˢ
             (Finset.univ.filter (fun v : Fin s → Bool => finOnes s v = mL - m₀))).image
            (fun uv => fun i => appendWord uv.1 uv.2 ⟨i.val, by omega⟩) := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2⟩
          rw [Finset.mem_image]
          refine ⟨(prefixW w, suffixW w), ?_, ?_⟩
          · rw [Finset.mem_product]
            constructor
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hones_pre, h2]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have htot := hones_suf w; omega
          · funext i
            dsimp only [appendWord, prefixW, suffixW]
            split_ifs with h
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_image_le
          _ = Nat.choose t₀ m₀ * Nat.choose s (mL - m₀) := by
              rw [Finset.card_product, card_fin_ones_eq, card_fin_ones_eq]
      set p : ℝ := (mL : ℝ) / (L : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hmL_le)
      have hmode := binomial_mode_lower_bound hL hmL_le
      have hgap : (G : ℝ) / 2 - 1 ≤ (m₀ : ℝ) - (t₀ : ℝ) * p := by
        have hdrift := mul_ballotMinM_le_add (t₀ := t₀) hL
        have hmL_r : (mL : ℝ) ≤ (ballotMinM L : ℝ) + (G : ℝ) / 2 := by
          have h1 : mL ≤ ballotMinM L + G / 2 := by omega
          have h2 : ((G / 2 : ℕ) : ℝ) ≤ (G : ℝ) / 2 := by
            have : 2 * (G / 2) ≤ G := by omega
            have : (2 : ℝ) * ((G / 2 : ℕ) : ℝ) ≤ (G : ℝ) := by exact_mod_cast this
            linarith
          have h1r : (mL : ℝ) ≤ (ballotMinM L : ℝ) + ((G / 2 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hLp : (0 : ℝ) < (L : ℝ) := by positivity
        have ht0L : (t₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht₀
        have hd_r : (t₀ : ℝ) * (ballotMinM L : ℝ) ≤ (L : ℝ) * (ballotMinM t₀ : ℝ) + (t₀ : ℝ) := by
          exact_mod_cast hdrift
        have htp : (t₀ : ℝ) * p ≤ (ballotMinM t₀ : ℝ) + 1 + (G : ℝ) / 2 := by
          dsimp only [p]
          rw [mul_div_assoc', div_le_iff₀ hLp]
          nlinarith only [hmL_r, hd_r, ht0L, show (0 : ℝ) ≤ (t₀ : ℝ) by positivity,
            show (0 : ℝ) ≤ (G : ℝ) by positivity]
        have hm0_r : (ballotMinM t₀ : ℝ) + (G : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0_lo
        linarith
      have hch1 : (Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀) ≤ E := by
        refine (binom_tail_chernoff hp0 hp1 hη0 hη1).trans (Real.exp_le_exp.mpr ?_)
        nlinarith only [hη0, hgap]
      have hch2 : (Nat.choose s (mL - m₀) : ℝ) * p ^ (mL - m₀) * (1 - p) ^ (s - (mL - m₀)) ≤ 1 := by
        have h := add_pow p (1 - p) s
        rw [show p + (1 - p) = 1 by ring, one_pow] at h
        by_cases hsub : mL - m₀ ≤ s
        · calc _ ≤ ∑ j ∈ Finset.range (s + 1),
                (Nat.choose s j : ℝ) * p ^ j * (1 - p) ^ (s - j) :=
              Finset.single_le_sum
                (f := fun j => (Nat.choose s j : ℝ) * p ^ j * (1 - p) ^ (s - j))
                (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
                  (pow_nonneg (by linarith) _))
                (Finset.mem_range.mpr (by omega))
            _ = 1 := by
              have hs_eq := h.symm
              refine (Finset.sum_congr rfl fun j _ => by ring).trans hs_eq
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; norm_num
      have hprod_le : (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
            p ^ mL * (1 - p) ^ (L - mL) ≤ E := by
        by_cases hs_ok : mL - m₀ ≤ s
        · have heq : (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
              p ^ mL * (1 - p) ^ (L - mL) =
              ((Nat.choose t₀ m₀ : ℝ) * p ^ m₀ * (1 - p) ^ (t₀ - m₀)) *
              ((Nat.choose s (mL - m₀) : ℝ) * p ^ (mL - m₀) * (1 - p) ^ (s - (mL - m₀))) := by
            have hp_e : m₀ + (mL - m₀) = mL := by omega
            have hq_e : (t₀ - m₀) + (s - (mL - m₀)) = L - mL := by omega
            calc (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
                  p ^ mL * (1 - p) ^ (L - mL)
                = (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
                  p ^ (m₀ + (mL - m₀)) * (1 - p) ^ ((t₀ - m₀) + (s - (mL - m₀))) := by
                    rw [hp_e, hq_e]
              _ = _ := by rw [pow_add, pow_add]; ring
          rw [heq]
          have hnn : 0 ≤ (Nat.choose s (mL - m₀) : ℝ) * p ^ (mL - m₀) * (1 - p) ^ (s - (mL - m₀)) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
              (pow_nonneg (by linarith) _)
          nlinarith only [hch1, hch2, hnn, (Real.exp_pos (-η * ((G : ℝ) / 2 - 1) + η ^ 2 * (t₀ : ℝ) / 4)).le]
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hs_ok)]
          simpa only [Nat.cast_zero, mul_zero, zero_mul] using (Real.exp_pos _).le
      have hraney_mL : (Nat.choose L mL : ℝ) ≤ (L : ℝ) * (ballotCount 0 0 L : ℝ) := by
        exact_mod_cast raney_strict_ballot_choose_lower_bound hL hmL_le
          (lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM L) (Nat.pow_le_pow_right (by decide) hmL_lo))
      have hden_pos : (0 : ℝ) < p ^ mL * (1 - p) ^ (L - mL) := by
        have h1 : 0 < (Nat.choose L mL : ℝ) * (p ^ mL * (1 - p) ^ (L - mL)) :=
          lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((L : ℝ) + 1)) (by rwa [← mul_assoc])
        exact pos_of_mul_pos_right h1 (Nat.cast_nonneg _)
      have hratio : (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) ≤
          ((L : ℝ) + 1) * E * (Nat.choose L mL : ℝ) := by
        have hleft_le : (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
            (p ^ mL * (1 - p) ^ (L - mL)) ≤
            ((L : ℝ) + 1) * E * (Nat.choose L mL : ℝ) * (p ^ mL * (1 - p) ^ (L - mL)) := by
          have hl : (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) *
              (p ^ mL * (1 - p) ^ (L - mL)) ≤ E := by rwa [← mul_assoc]
          have hr : E ≤ ((L : ℝ) + 1) * E *
              ((Nat.choose L mL : ℝ) * p ^ mL * (1 - p) ^ (L - mL)) := by
            have := mul_le_mul_of_nonneg_right hmode (by positivity : 0 ≤ ((L : ℝ) + 1) * E)
            have hcancel : (1 : ℝ) / ((L : ℝ) + 1) * (((L : ℝ) + 1) * E) = E := by
              field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
            linarith
          linarith
        exact le_of_mul_le_mul_right hleft_le hden_pos
      calc ((S₂.filter (fun w => finOnes L w = mL ∧ onesTotal t₀ (extWord L w) = m₀)).card : ℝ)
          ≤ (Nat.choose t₀ m₀ : ℝ) * (Nat.choose s (mL - m₀) : ℝ) := by exact_mod_cast hcard_pair
        _ ≤ ((L : ℝ) + 1) * E * (Nat.choose L mL : ℝ) := hratio
        _ ≤ ((L : ℝ) + 1) * E * ((L : ℝ) * (ballotCount 0 0 L : ℝ)) :=
            mul_le_mul_of_nonneg_left hraney_mL (by positivity)
        _ = (L : ℝ) * ((L : ℝ) + 1) * E * (ballotCount 0 0 L : ℝ) := by ring
    have hcov2 : S₂ ⊆ pairs.biUnion
        (fun pm => S₂.filter (fun w => finOnes L w = pm.1 ∧ onesTotal t₀ (extWord L w) = pm.2)) := by
      intro w hw
      have hS := (Finset.mem_filter.mp hw).1
      have hlt_mL : ¬ (ballotMinM L + G / 2 ≤ finOnes L w) := (Finset.mem_filter.mp hw).2
      have hwB := (Finset.mem_filter.mp hS).1
      have hm0_ge : ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w) := (Finset.mem_filter.mp hS).2
      have hmL_ge : ballotMinM L ≤ finOnes L w := by
        simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          IsShiftedStrictBallot, zero_add] at hwB
        have hlast := hwB ⟨L - 1, by omega⟩
        exact ballotMinM_le_of_lt (by simpa [finOnes, show L - 1 + 1 = L by omega] using hlast)
      have hm0_le : onesTotal t₀ (extWord L w) ≤ t₀ := MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.onesTotal_le_len t₀ (extWord L w)
      exact Finset.mem_biUnion.mpr ⟨(finOnes L w, onesTotal t₀ (extWord L w)),
        Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hmL_ge, by omega⟩,
          Finset.mem_Icc.mpr ⟨hm0_ge, hm0_le⟩⟩,
        Finset.mem_filter.mpr ⟨hw, rfl, rfl⟩⟩
    rw [div_le_iff₀ hcnt_pos]
    by_cases hGL : G / 2 ≤ L + 1
    · calc (S₂.card : ℝ)
          ≤ ∑ pm ∈ pairs, ((S₂.filter (fun w => finOnes L w = pm.1 ∧
              onesTotal t₀ (extWord L w) = pm.2)).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
        _ ≤ ∑ _pm ∈ pairs, ((L : ℝ) * ((L : ℝ) + 1) * E * (ballotCount 0 0 L : ℝ)) :=
              Finset.sum_le_sum hpair_bd
        _ = (pairs.card : ℝ) * ((L : ℝ) * ((L : ℝ) + 1) * E * (ballotCount 0 0 L : ℝ)) := by simp
        _ ≤ ((L : ℝ) + 1) ^ 2 * ((L : ℝ) * ((L : ℝ) + 1) * E * (ballotCount 0 0 L : ℝ)) := by
              have hcp : (pairs.card : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
                have hc1 : (Finset.Ico (ballotMinM L) (ballotMinM L + G / 2)).card ≤ L + 1 := by
                  rw [Nat.card_Ico]; omega
                have hc2 : (Finset.Icc (ballotMinM t₀ + G) t₀).card ≤ L + 1 := by
                  rw [Nat.card_Icc]; omega
                have : pairs.card ≤ (L + 1) * (L + 1) := by
                  rw [Finset.card_product]; exact Nat.mul_le_mul hc1 hc2
                rw [sq]; exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hcp (by positivity)
        _ = (L : ℝ) * ((L : ℝ) + 1) ^ 3 * E * (ballotCount 0 0 L : ℝ) := by ring
    · have hemp : S₂ = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        have hS := (Finset.mem_filter.mp hw).1
        have hm0_ge := (Finset.mem_filter.mp hS).2
        have hm0_le := MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.onesTotal_le_len t₀ (extWord L w)
        omega
      rw [hemp]; simp; positivity
  rw [hcard_split, add_div]
  exact add_le_add hS1_bd hS2_bd

end

end CollatzAnalytic.BallotSlackConcentrationBase

/- APAF Bioinformatics | BallotSlackConcentrationBase.lean | Approved | 2026-12-20 -/
