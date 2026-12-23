/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotSlackConcentrationBase
import CollatzAnalytic.PrunedBoundaryRigidityBase
import CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

/-!
# Cyclic-Shift `k_00` Raney Lower Bounds & Stirling-Free Binomial Saddle Base (`#620` Base)

Provides the exact lower-bound and saddle-point machinery for the sharp two-sided `k_00` phase
transition at `ρ* ≈ 0.0956425305` on actual unweighted `C_L`:

1. **`cycZeroZero` & `rotWord` invariance:** Cyclic `00`-pair counter satisfying
   `countZeroZero ≤ cycZeroZero ≤ countZeroZero + 1` and exact invariance under `rotWord`.
2. **Three Raney cyclic-shift lower bounds:**
   - `raney_k00Slice_ballot_card_le` (fixed ones count `m`, `2^L < 3^m`)
   - `raney_k00BallotFinset_lower_bound`
   - `raney_k00BoundaryFinset_lower_bound`
   - `raney_k00PrunedBoundary_lower_bound` (pruned depths `isFreeDepth (L - 1) = false`)
3. **Stirling-free binomial max-term lower bound (`choose_ge_rpow_entropy`):**
   `N^N / (r^r * (N - r)^(N - r) * (N + 1)) ≤ Nat.choose N r` for `1 ≤ r < N`.
4. **Exact log-rate `sliceRate`, saddle identities, & finite-`L` slice lower bound
   (`k00_slice_card_ge_exp_sliceRate`).**

Honest scope: foundational base for `#620`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

/-! ## 1. Cyclic `00`-Pair Counter & `rotWord` Invariance -/

/-- Number of cyclic adjacent `false, false` pairs on `Z / L Z`. -/
def cycZeroZero (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter
    (fun i => w i = false ∧ w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = false)).card

private def rotAdd (L : ℕ) (hL : 1 ≤ L) (k i : Fin L) : Fin L :=
  ⟨(k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩

private def rotSub (L : ℕ) (hL : 1 ≤ L) (k i : Fin L) : Fin L :=
  ⟨(L - k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩

lemma rotAdd_rotSub (L : ℕ) (hL : 1 ≤ L) (k i : Fin L) :
    rotAdd L hL k (rotSub L hL k i) = i := by
  apply Fin.ext; dsimp only [rotAdd, rotSub]
  have h1 : (k.val + (L - k.val)) % L = 0 := by
    rw [show k.val + (L - k.val) = L by omega, Nat.mod_self]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show k.val + (L - k.val + i.val) = (k.val + (L - k.val)) + i.val by omega,
    Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

lemma rotSub_rotAdd (L : ℕ) (hL : 1 ≤ L) (k i : Fin L) :
    rotSub L hL k (rotAdd L hL k i) = i := by
  apply Fin.ext; dsimp only [rotAdd, rotSub]
  have h1 : (L - k.val + k.val) % L = 0 := by
    rw [show L - k.val + k.val = L by omega, Nat.mod_self]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show L - k.val + (k.val + i.val) = (L - k.val + k.val) + i.val by omega,
    Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

lemma rotWord_rotSub_rotWord (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool) :
    rotWord L hL ⟨(L - k.val) % L, Nat.mod_lt _ (by omega)⟩ (rotWord L hL k w) = w := by
  funext i; dsimp only [rotWord]
  have h1 : (k.val + (L - k.val) % L) % L = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k.val + (L - k.val) = L by omega, Nat.mod_self]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show k.val + ((L - k.val) % L + i.val) = (k.val + (L - k.val) % L) + i.val by omega,
    Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

lemma finOnes_rotWord (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool) :
    finOnes L (rotWord L hL k w) = finOnes L w := by
  have hsum : ∀ u : Fin L → Bool,
      finOnes L u = ∑ i : Fin L, (if u i = true then 1 else 0) := by
    intro u; unfold finOnes
    have hgen : ∀ n ≤ L, onesTotal n (extWord L u) =
        ∑ j ∈ Finset.range n, (if extWord L u j = true then 1 else 0) := by
      intro n _; induction n with
      | zero => simp [onesTotal]
      | succ r ih => rw [onesTotal_succ, Finset.sum_range_succ, ih (by omega)]
    rw [hgen L le_rfl, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [extWord, i.isLt]
  rw [hsum, hsum]
  exact Fintype.sum_equiv
    { toFun := rotAdd L hL k
      invFun := rotSub L hL k
      left_inv := rotSub_rotAdd L hL k
      right_inv := rotAdd_rotSub L hL k }
    _ _ (fun i => rfl)

lemma cycZeroZero_rotWord (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool) :
    cycZeroZero L hL (rotWord L hL k w) = cycZeroZero L hL w := by
  unfold cycZeroZero
  refine Finset.card_bij (fun i _ => rotAdd L hL k i) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
    have hnext : (⟨(k.val + (i.val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨((rotAdd L hL k i).val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [rotAdd]
      rw [Nat.add_mod k.val ((i.val + 1) % L), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((k.val + i.val) % L) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have h2' : w ⟨(k.val + (i.val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩ = false := by
      dsimp only [rotWord] at h2; exact h2
    rw [hnext] at h2'; exact h2'
  · intro i₁ _ i₂ _ heq
    have := congrArg (rotSub L hL k) heq
    rwa [rotSub_rotAdd, rotSub_rotAdd] at this
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, h1, h2⟩
    refine ⟨rotSub L hL k j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      rotAdd_rotSub L hL k j⟩
    · simpa [rotWord, rotAdd, rotSub,
        show (k.val + (L - k.val + j.val) % L) % L = j.val by
          have := congrArg Fin.val (rotAdd_rotSub L hL k j); exact this] using h1
    · have hnext : (⟨(k.val + ((rotSub L hL k j).val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only [rotSub]
        calc (k.val + ((L - k.val + j.val) % L + 1) % L) % L
            = (k.val + ((L - k.val + j.val) % L + 1)) % L := by
                rw [Nat.add_mod k.val, Nat.mod_mod, ← Nat.add_mod]
          _ = (((L - k.val + j.val) % L) + (k.val + 1)) % L := by congr 1; omega
          _ = ((L - k.val + j.val) + (k.val + 1)) % L := by
                rw [Nat.add_mod ((L - k.val + j.val) % L), Nat.mod_mod, ← Nat.add_mod]
          _ = (L + (j.val + 1)) % L := by congr 1; omega
          _ = (j.val + 1) % L := Nat.add_mod_left _ _
      dsimp only [rotWord]; rw [hnext]; exact h2

private lemma countZeroZero_eq_fin_card (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) :
    countZeroZero L w =
      ((Finset.univ : Finset (Fin L)).filter
        (fun i => i.val < L - 1 ∧ w i = false ∧
          w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = false)).card := by
  unfold countZeroZero
  refine Finset.card_bij (fun i hi => ⟨i, by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega⟩)
    ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hcond⟩
    have hil : i < L - 1 := Finset.mem_range.mp hir
    have hlt : i + 1 < L := by omega
    simp only [hlt, ↓reduceDIte] at hcond
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hcond.1, ?_⟩
    simpa [Nat.mod_eq_of_lt hlt] using hcond.2
  · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hlt, h1, h2⟩
    have hlt1 : j.val + 1 < L := by omega
    refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩, Fin.ext rfl⟩
    simp only [hlt1, ↓reduceDIte]
    exact ⟨h1, by simpa [Nat.mod_eq_of_lt hlt1] using h2⟩

lemma countZeroZero_le_cycZeroZero (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) :
    countZeroZero L w ≤ cycZeroZero L hL w := by
  rw [countZeroZero_eq_fin_card L hL w]; unfold cycZeroZero
  exact Finset.card_le_card fun i hi => by
    rcases Finset.mem_filter.mp hi with ⟨_, _, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩

lemma cycZeroZero_le_countZeroZero_add_one (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) :
    cycZeroZero L hL w ≤ countZeroZero L w + 1 := by
  rw [countZeroZero_eq_fin_card L hL w]; unfold cycZeroZero
  set A := (Finset.univ : Finset (Fin L)).filter
    (fun i => i.val < L - 1 ∧ w i = false ∧ w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = false)
  have hsub : (Finset.univ : Finset (Fin L)).filter
      (fun i => w i = false ∧ w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = false) ⊆
      insert ⟨L - 1, by omega⟩ A := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, h1, h2⟩
    by_cases hlt : i.val < L - 1
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1, h2⟩)
    · have heq : i = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ## 2. Raney Cyclic-Shift Witness & Three Lower Bounds -/

private lemma onesTotal_rotWord_add_local (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool)
    {s : ℕ} (hs : s ≤ L) :
    let onesPer : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
    onesTotal s (extWord L (rotWord L hL k w)) + onesPer k.val = onesPer (k.val + s) := by
  intro onesPer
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
      dsimp only [onesPer]; rw [Finset.sum_range_succ]

private lemma onesPer_add_period_local (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) (r : ℕ) :
    let onesPer : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
    onesPer (r + L) = onesPer r + finOnes L w := by
  intro onesPer
  have hper_L : onesPer L = finOnes L w := by
    have hgen : ∀ k ≤ L, onesPer k = onesTotal k (extWord L w) := by
      intro k hk; induction k with
      | zero => simp [onesPer, onesTotal]
      | succ k ih =>
          dsimp only [onesPer] at ih ⊢
          have hlt : k < L := by omega
          rw [Finset.sum_range_succ, ih (by omega), onesTotal_succ]
          simp [extWord, hlt, Nat.mod_eq_of_lt hlt]
    exact hgen L le_rfl
  induction r with
  | zero => rw [zero_add, show onesPer 0 = 0 by simp [onesPer], zero_add]; exact hper_L
  | succ r ih =>
      dsimp only [onesPer] at ih ⊢
      rw [show r + 1 + L = (r + L) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Nat.add_mod_right]; omega

lemma exists_rotWord_mem_ballotFinset {L m : ℕ} (hL : 1 ≤ L) (hgt : 2 ^ L < 3 ^ m)
    {w : Fin L → Bool} (hw : finOnes L w = m) :
    ∃ k : Fin L, rotWord L hL k w ∈ ballotFinset 0 0 L := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let onesPer (n : ℕ) : ℕ :=
    ∑ i ∈ Finset.range n, if w ⟨i % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
  let pot (n : ℕ) : ℝ := (onesPer n : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2
  have hdrift : 0 < (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
      (by exact_mod_cast hgt : (2 : ℝ) ^ L < (3 : ℝ) ^ m)
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin L))
    (fun j => pot j.val) Finset.univ_nonempty
  refine ⟨k, ?_⟩
  simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add]
  intro s
  set d := s.val + 1
  have ho_eq : onesTotal d (extWord L (rotWord L hL k w)) + onesPer k.val = onesPer (k.val + d) :=
    onesTotal_rotWord_add_local L hL k w (by omega : d ≤ L)
  have hpot_ge : pot k.val ≤ pot (k.val + d) := by
    by_cases hltL : k.val + d < L
    · exact hk_min ⟨k.val + d, hltL⟩ (Finset.mem_univ _)
    · set r := k.val + d - L
      have hr_lt : r < L := by omega
      rw [show k.val + d = r + L by omega]
      dsimp only [pot]
      have hp_add : onesPer (r + L) = onesPer r + m := by
        rw [← hw]; exact onesPer_add_period_local L hL w r
      rw [hp_add]
      have hmin_r := hk_min ⟨r, hr_lt⟩ (Finset.mem_univ _)
      dsimp only [pot] at hmin_r; push_cast; linarith
  have hdiff_nn : (0 : ℝ) ≤ (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) * Real.log 3 -
      (d : ℝ) * Real.log 2 := by
    have hor : (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) =
        (onesPer (k.val + d) : ℝ) - (onesPer k.val : ℝ) := by
      have : (onesTotal d (extWord L (rotWord L hL k w)) : ℝ) + (onesPer k.val : ℝ) =
          (onesPer (k.val + d) : ℝ) := by exact_mod_cast ho_eq
      linarith
    rw [hor]; dsimp only [pot] at hpot_ge; push_cast at hpot_ge; linarith
  have hnat_le : 2 ^ d ≤ 3 ^ onesTotal d (extWord L (rotWord L hL k w)) := by
    have hlog : Real.log ((2 : ℝ) ^ d) ≤ Real.log ((3 : ℝ) ^ onesTotal d (extWord L (rotWord L hL k w))) := by
      rw [Real.log_pow, Real.log_pow]; linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hne : 2 ^ d ≠ 3 ^ onesTotal d (extWord L (rotWord L hL k w)) := by
    intro heq
    have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    rw [heq] at h2
    rcases (by decide : Odd 3).pow (n := onesTotal d (extWord L (rotWord L hL k w))) with ⟨q, hq⟩
    omega
  omega

/-- **Raney cyclic-shift lower bound on a fixed-`m` slice of `k00BallotFinset L K`.** -/
theorem raney_k00Slice_ballot_card_le {L m K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hgt : 2 ^ L < 3 ^ m) :
    (k00Slice L m (K - 1)).card ≤
      L * ((k00BallotFinset L K).filter (fun w => finOnes L w = m)).card := by
  let target := (k00BallotFinset L K).filter (fun w => finOnes L w = m)
  have hsub : k00Slice L m (K - 1) ⊆
      ((Finset.univ : Finset (Fin L)) ×ˢ target).image
        (fun ku => rotWord L hL ⟨(L - ku.1.val) % L, Nat.mod_lt _ (by omega)⟩ ku.2) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwm, hwz⟩
    obtain ⟨k, hk⟩ := exists_rotWord_mem_ballotFinset hL hgt hwm
    have hrot_m : finOnes L (rotWord L hL k w) = m := (finOnes_rotWord L hL k w).trans hwm
    have hrot_z : countZeroZero L (rotWord L hL k w) ≤ K := by
      have h1 := countZeroZero_le_cycZeroZero L hL (rotWord L hL k w)
      rw [cycZeroZero_rotWord] at h1
      have h2 := cycZeroZero_le_countZeroZero_add_one L hL w
      omega
    have hmem : rotWord L hL k w ∈ target :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk, hrot_z⟩, hrot_m⟩
    exact Finset.mem_image.mpr
      ⟨(k, rotWord L hL k w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
        rotWord_rotSub_rotWord L hL k w⟩
  calc (k00Slice L m (K - 1)).card
      ≤ (((Finset.univ : Finset (Fin L)) ×ˢ target).image _).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin L)) ×ˢ target).card := Finset.card_image_le
    _ = L * target.card := by rw [Finset.card_product, Finset.card_fin]

theorem raney_k00BallotFinset_lower_bound {L m K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hgt : 2 ^ L < 3 ^ m) :
    (k00Slice L m (K - 1)).card ≤ L * (k00BallotFinset L K).card :=
  (raney_k00Slice_ballot_card_le hL hK hgt).trans
    (Nat.mul_le_mul_left L (Finset.card_filter_le _ _))

theorem raney_k00BoundaryFinset_lower_bound {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    (k00Slice L (ballotMinM L) (K - 1)).card ≤ L * (k00BoundaryFinset L K).card := by
  simpa [k00BoundaryFinset] using
    raney_k00Slice_ballot_card_le hL hK (two_pow_lt_three_pow_ballotMinM L)

private lemma countZeroZero_snoc_true {n : ℕ} (u : Fin n → Bool) :
    countZeroZero (n + 1) (Fin.snoc (α := fun _ => Bool) u true) = countZeroZero n u := by
  unfold countZeroZero
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hsub1 : (n + 1) - 1 = n := by omega
    have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.range_add_one]
    rw [hsub1, hrange, Finset.filter_insert]
    have hlast_f : ¬ (if h : (n - 1) + 1 < n + 1 then
        Fin.snoc (α := fun _ => Bool) u true ⟨n - 1, by omega⟩ = false ∧
        Fin.snoc (α := fun _ => Bool) u true ⟨(n - 1) + 1, h⟩ = false else false) := by
      have hlt : (n - 1) + 1 < n + 1 := by omega
      simp only [hlt, ↓reduceDIte, not_and]
      intro _
      have heq : (⟨(n - 1) + 1, hlt⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [heq, Fin.snoc_last]; decide
    rw [ite_eq_right hlast_f]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    have hil : i < n - 1 := Finset.mem_range.mp hi
    have h1 : i + 1 < n := by omega
    have h2 : i + 1 < n + 1 := by omega
    have hin : i < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    have ha : Fin.snoc (α := fun _ => Bool) u true ⟨i, by omega⟩ = u ⟨i, hin⟩ := by
      have hi_eq : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hin⟩ := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc]
    have hb : Fin.snoc (α := fun _ => Bool) u true ⟨i + 1, h2⟩ = u ⟨i + 1, h1⟩ := by
      have hi_eq : (⟨i + 1, h2⟩ : Fin (n + 1)) = Fin.castSucc ⟨i + 1, h1⟩ := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc]
    rw [ha, hb]

private lemma finOnes_snoc_true {n : ℕ} (u : Fin n → Bool) :
    finOnes (n + 1) (Fin.snoc (α := fun _ => Bool) u true) = finOnes n u + 1 := by
  unfold finOnes
  have hpre : ∀ r ≤ n,
      onesTotal r (extWord (n + 1) (Fin.snoc (α := fun _ => Bool) u true)) = onesTotal r (extWord n u) := by
    intro r hr; induction r with
    | zero => rfl
    | succ j ih =>
        rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
        have hj : j < n := by omega
        have h1 : extWord (n + 1) (Fin.snoc (α := fun _ => Bool) u true) j = u ⟨j, hj⟩ := by
          simp only [extWord, show j < n + 1 by omega, ↓reduceDIte]
          have hj_eq : (⟨j, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hj⟩ := Fin.ext rfl
          rw [hj_eq, Fin.snoc_castSucc]
        have h2 : extWord n u j = u ⟨j, hj⟩ := by simp [extWord, hj]
        rw [h1, h2]
  rw [onesTotal_succ, hpre n le_rfl]
  have hlast : extWord (n + 1) (Fin.snoc (α := fun _ => Bool) u true) n = true := by
    simp only [extWord, show n < n + 1 by omega, ↓reduceDIte]
    have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [this, Fin.snoc_last]
  simp [hlast]

/-- **Raney cyclic-shift lower bound on pruned boundary slice (`isFreeDepth (L - 1) = false`).** -/
theorem raney_k00PrunedBoundary_lower_bound {L K : ℕ} (hL : 2 ≤ L) (hK : 1 ≤ K)
    (hpruned : isFreeDepth (L - 1) = false) :
    (k00Slice (L - 1) (ballotMinM L - 1) (K - 1)).card ≤
      (L - 1) * ((prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ K)).card := by
  cases L with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at hpruned ⊢
    have hstep := ballotMinM_succ_eq n
    have hnot_free : ¬ (isFreeDepth n = true) := by rw [hpruned]; decide
    have hm_eq : ballotMinM (n + 1) = ballotMinM n + 1 := by rw [hstep, ite_eq_right hnot_free]
    have hprev_gt : 2 ^ n < 3 ^ (ballotMinM (n + 1) - 1) := by
      rw [show ballotMinM (n + 1) - 1 = ballotMinM n by omega]
      exact two_pow_lt_three_pow_ballotMinM n
    have h1 := raney_k00Slice_ballot_card_le (by omega : 1 ≤ n) hK hprev_gt
    refine h1.trans (Nat.mul_le_mul_left n ?_)
    set src := (k00BallotFinset n K).filter (fun u => finOnes n u = ballotMinM (n + 1) - 1)
    set dst := (prunedBoundaryFinset (n + 1)).filter (fun w => countZeroZero (n + 1) w ≤ K)
    let lift (u : Fin n → Bool) : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) u true
    have hcard_le : src.card ≤ (src.image lift).card := by
      refine le_of_eq (Finset.card_image_of_injective src ?_).symm
      intro u₁ u₂ heq
      funext j
      have := congrArg (fun f : Fin (n + 1) → Bool => f j.castSucc) heq
      simpa [lift] using this
    refine hcard_le.trans (Finset.card_le_card ?_)
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨hub, hum⟩
    rcases Finset.mem_filter.mp hub with ⟨hubal, huz⟩
    have hones_w : finOnes (n + 1) (lift u) = ballotMinM (n + 1) := by
      dsimp only [lift]; rw [finOnes_snoc_true, hum]; omega
    have hzz_w : countZeroZero (n + 1) (lift u) ≤ K := by
      dsimp only [lift]; rw [countZeroZero_snoc_true]; exact huz
    have hlast_w : extWord (n + 1) (lift u) n = true := by
      simp only [extWord, show n < n + 1 by omega, ↓reduceDIte, lift]
      have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [this, Fin.snoc_last]
    have hbal_w : lift u ∈ ballotFinset 0 0 (n + 1) := by
      simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add] at hubal ⊢
      intro s
      by_cases hs : s.val < n
      · have hpre : onesTotal (s.val + 1) (extWord (n + 1) (lift u)) =
            onesTotal (s.val + 1) (extWord n u) := by
          have hgen : ∀ r ≤ n,
              onesTotal r (extWord (n + 1) (lift u)) = onesTotal r (extWord n u) := by
            intro r hr; induction r with
            | zero => rfl
            | succ j ih =>
                rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                have hj : j < n := by omega
                have h1' : extWord (n + 1) (lift u) j = u ⟨j, hj⟩ := by
                  simp only [extWord, show j < n + 1 by omega, ↓reduceDIte, lift]
                  have hj_eq : (⟨j, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hj⟩ := Fin.ext rfl
                  rw [hj_eq, Fin.snoc_castSucc]
                rw [h1', show extWord n u j = u ⟨j, hj⟩ by simp [extWord, hj]]
          exact hgen (s.val + 1) (by omega)
        rw [hpre]; exact hubal ⟨s.val, hs⟩
      · have hsn : s.val = n := by omega
        rw [hsn, show onesTotal (n + 1) (extWord (n + 1) (lift u)) = finOnes (n + 1) (lift u) from rfl, hones_w]
        exact two_pow_lt_three_pow_ballotMinM (n + 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbal_w, hones_w, by simpa using hlast_w⟩, hzz_w⟩

/-! ## 3. Stirling-Free Binomial Max-Term Lower Bound -/

/-- **Stirling-free binomial max-term lower bound:**
`N^N / (r^r * (N - r)^(N - r) * (N + 1)) ≤ Nat.choose N r` for all `1 ≤ r < N`. -/
theorem choose_ge_rpow_entropy {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) / (N + 1 : ℝ) ≤
      (Nat.choose N r : ℝ) := by
  set x : ℝ := (r : ℝ) / ((N - r : ℕ) : ℝ)
  have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hx_pos : 0 < x := div_pos hr_pos hNr_pos
  let f : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * x ^ j
  have hstep_le : ∀ j < r, f j ≤ f (j + 1) := fun j hj => by
    dsimp only [f]
    have hpas : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
      have h : Nat.choose N (j + 1) * (j + 1) = Nat.choose N j * (N - j) :=
        Nat.choose_succ_right_eq N j
      exact_mod_cast (by linarith : (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j)
    have hmul_cmp : ((j + 1 : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) * x := by
      dsimp only [x]; rw [mul_div_assoc', le_div_iff₀ hNr_pos]
      have hnat : (j + 1) * (N - r) ≤ (N - j) * r := by
        zify [show r ≤ N by omega, show j ≤ N by omega]; nlinarith
      exact_mod_cast hnat
    have hnn : 0 ≤ (Nat.choose N j : ℝ) * x ^ j := by positivity
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcmp := mul_le_mul_of_nonneg_right hmul_cmp hnn
    rw [pow_succ']
    calc (Nat.choose N j : ℝ) * x ^ j
        = (((j + 1 : ℕ) : ℝ) * ((Nat.choose N j : ℝ) * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by
          field_simp
      _ ≤ ((((N - j : ℕ) : ℝ) * x) * ((Nat.choose N j : ℝ) * x ^ j)) / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hcmp hj1_pos.le
      _ = ((((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * (x * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by ring
      _ = ((((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * (x * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by
          rw [hpas]
      _ = (Nat.choose N (j + 1) : ℝ) * (x * x ^ j) := by field_simp
  have hstep_ge : ∀ j, r ≤ j → j < N → f (j + 1) ≤ f j := fun j hge hlt => by
    dsimp only [f]
    have hpas : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
      have h : Nat.choose N (j + 1) * (j + 1) = Nat.choose N j * (N - j) :=
        Nat.choose_succ_right_eq N j
      exact_mod_cast (by linarith : (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j)
    have hmul_cmp : ((N - j : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) := by
      dsimp only [x]; rw [mul_div_assoc', div_le_iff₀ hNr_pos]
      have hnat : (N - j) * r ≤ (j + 1) * (N - r) := by
        zify [show r ≤ N by omega, show j ≤ N by omega]; nlinarith
      exact_mod_cast hnat
    have hnn : 0 ≤ (Nat.choose N j : ℝ) * x ^ j := by positivity
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcmp := mul_le_mul_of_nonneg_right hmul_cmp hnn
    rw [pow_succ']
    calc (Nat.choose N (j + 1) : ℝ) * (x * x ^ j)
        = ((((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * (x * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by
          field_simp
      _ = ((((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * (x * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by
          rw [hpas]
      _ = ((((N - j : ℕ) : ℝ) * x) * ((Nat.choose N j : ℝ) * x ^ j)) / ((j + 1 : ℕ) : ℝ) := by ring
      _ ≤ (((j + 1 : ℕ) : ℝ) * ((Nat.choose N j : ℝ) * x ^ j)) / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hcmp hj1_pos.le
      _ = (Nat.choose N j : ℝ) * x ^ j := by field_simp
  have hmax : ∀ j ≤ N, f j ≤ f r := by
    intro j hj
    by_cases hle : j ≤ r
    · have hgen : ∀ d, j + d ≤ r → f j ≤ f (j + d) := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact (ih (by omega)).trans (hstep_le (j + d) (by omega))
      simpa [show j + (r - j) = r by omega] using hgen (r - j) (by omega)
    · have hgen : ∀ d, r + d ≤ N → f (r + d) ≤ f r := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact (hstep_ge (r + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [show r + (j - r) = j by omega] using hgen (j - r) (by omega)
  have hsum : (1 + x) ^ N ≤ (N + 1 : ℝ) * f r := by
    have hexp : (x + 1) ^ N = ∑ j ∈ Finset.range (N + 1), f j := by
      have h := add_pow x 1 N
      rw [h]; exact Finset.sum_congr rfl fun j _ => by dsimp only [f]; ring
    rw [show 1 + x = x + 1 by ring, hexp]
    calc ∑ j ∈ Finset.range (N + 1), f j
        ≤ ∑ _j ∈ Finset.range (N + 1), f r :=
          Finset.sum_le_sum fun j hj => hmax j (by have := Finset.mem_range.mp hj; omega)
      _ = (N + 1 : ℝ) * f r := by simp [Finset.sum_const, nsmul_eq_mul]
  have hident : (1 + x) ^ N / x ^ r = (N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r)) := by
    have h1x : 1 + x = (N : ℝ) / ((N - r : ℕ) : ℝ) := by
      dsimp only [x]
      have hNsub : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
      field_simp [hNr_pos.ne']; linarith
    rw [h1x, show x = (r : ℝ) / ((N - r : ℕ) : ℝ) from rfl, div_pow, div_pow]
    have hsplit : ((N - r : ℕ) : ℝ) ^ N = ((N - r : ℕ) : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit]; field_simp [hr_pos.ne', hNr_pos.ne']
  rw [← hident, div_le_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℝ))]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < x ^ r)]
  calc (1 + x) ^ N ≤ (N + 1 : ℝ) * ((Nat.choose N r : ℝ) * x ^ r) := hsum
    _ = (Nat.choose N r : ℝ) * (N + 1 : ℝ) * x ^ r := by ring

/-! ## 4. Exact Log-Rate `sliceRate`, Saddle Identities, & Finite-`L` Slice Lower Bound -/

/-- Exact exponential growth rate of `|k00Slice L (m*L) (r*L)|` on the simplex
`1 - m - r > 0`, `2m - 1 + r > 0`, `r > 0`. -/
def sliceRate (m r : ℝ) : ℝ :=
  m * Real.log m + (1 - m) * Real.log (1 - m)
    - 2 * (1 - m - r) * Real.log (1 - m - r)
    - (2 * m - 1 + r) * Real.log (2 * m - 1 + r)
    - r * Real.log r

lemma sliceRate_eq_saddle_gf {m r : ℝ} (hm0 : 0 < m) (_hm1 : m < 1)
    (hr0 : 0 < r) (ha : 0 < 1 - m - r) (hb : 0 < 2 * m - 1 + r) :
    let x := (1 - m - r) / (2 * m - 1 + r)
    let y := r / (1 - m - r)
    m * Real.log (1 + x) + (1 - m) * Real.log (1 + y) - (1 - m - r) * Real.log x - r * Real.log y =
      sliceRate m r := by
  intro x y
  have h1x : 1 + x = m / (2 * m - 1 + r) := by dsimp only [x]; rw [one_add_div hb.ne']; congr 1; ring
  have h1y : 1 + y = (1 - m) / (1 - m - r) := by dsimp only [y]; rw [one_add_div ha.ne']; congr 1; ring
  rw [h1x, h1y, show x = (1 - m - r) / (2 * m - 1 + r) from rfl,
    show y = r / (1 - m - r) from rfl,
    Real.log_div hm0.ne' hb.ne',
    Real.log_div (by linarith) ha.ne',
    Real.log_div ha.ne' hb.ne',
    Real.log_div hr0.ne' ha.ne']
  unfold sliceRate; ring

lemma saddle_dm_factor_eq {m r : ℝ} (hm1 : m < 1) (ha : 0 < 1 - m - r) (hb : 0 < 2 * m - 1 + r) :
    let x := (1 - m - r) / (2 * m - 1 + r)
    let y := r / (1 - m - r)
    x * (1 + x) / (1 + y) = m * (1 - m - r) ^ 2 / ((1 - m) * (2 * m - 1 + r) ^ 2) := by
  intro x y
  have h1x : 1 + x = m / (2 * m - 1 + r) := by dsimp only [x]; rw [one_add_div hb.ne']; congr 1; ring
  have h1y : 1 + y = (1 - m) / (1 - m - r) := by dsimp only [y]; rw [one_add_div ha.ne']; congr 1; ring
  rw [h1x, h1y]; dsimp only [x]
  field_simp [hb.ne', ha.ne', (show 1 - m ≠ 0 by linarith)]

lemma saddle_dr_factor_eq {m r : ℝ} (hr0 : 0 < r) (ha : 0 < 1 - m - r) :
    let x := (1 - m - r) / (2 * m - 1 + r)
    let y := r / (1 - m - r)
    x / y = (1 - m - r) ^ 2 / (r * (2 * m - 1 + r)) := by
  intro x y; dsimp only [x, y]
  by_cases hb : 2 * m - 1 + r = 0
  · simp [hb]
  · field_simp [hr0.ne', ha.ne', hb]

lemma saddle_dr_num_sub_den (m r : ℝ) :
    (1 - m - r) ^ 2 - r * (2 * m - 1 + r) = (1 - m) ^ 2 - r := by ring

/-- Exact finite-`L` lower bound on `|k00Slice L m k|` via `choose_ge_rpow_entropy` and the
shift identities `C(m + 1, r₁) ≥ C(m, r₁)` and `(L - m) * C(L - m - 1, k) = (L - m - k) * C(L - m, k)`. -/
theorem k00_slice_card_ge_exp_sliceRate {L m k : ℕ} (hL : 1 ≤ L) (hm : m < L)
    (hk1 : 1 ≤ k) (ha : 1 ≤ L - m - k) (hb : 1 ≤ 2 * m + k - L)
    (hsum : L - m - k < m) :
    Real.exp ((L : ℝ) * sliceRate ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ))) / ((L + 1 : ℝ) ^ 3) ≤
      ((k00Slice L m k).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hLm1 : 1 ≤ L - m := by omega
  have hk_lt_Lm : k < L - m := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hch1 : (Nat.choose m (L - m - k) : ℝ) ≤ (Nat.choose (m + 1) (L - m - k) : ℝ) := by
    exact_mod_cast Nat.choose_le_succ m (L - m - k)
  have hch2 : (Nat.choose (L - m) k : ℝ) / (L + 1 : ℝ) ≤ (Nat.choose (L - m - 1) k : ℝ) := by
    have hmul : (L - m) * Nat.choose (L - m - 1) k = (L - m - k) * Nat.choose (L - m) k := by
      have hsub : L - m - 1 + 1 = L - m := by omega
      have h3 := Nat.choose_symm_of_eq_add (show L - m = (L - m - k) + k by omega)
      have h4 := Nat.choose_symm_of_eq_add (show L - m - 1 = (L - m - k - 1) + k by omega)
      have h5 := Nat.add_one_mul_choose_eq (L - m - 1) (L - m - k - 1)
      rw [hsub, show L - m - k - 1 + 1 = L - m - k by omega] at h5
      rw [h3, h4] at h5
      linarith
    have hle_mul : Nat.choose (L - m) k ≤ (L + 1) * Nat.choose (L - m - 1) k := by
      calc Nat.choose (L - m) k
          ≤ (L - m - k) * Nat.choose (L - m) k := Nat.le_mul_of_pos_left _ (by omega)
        _ = (L - m) * Nat.choose (L - m - 1) k := hmul.symm
        _ ≤ (L + 1) * Nat.choose (L - m - 1) k := Nat.mul_le_mul_right _ (by omega)
    exact (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast hle_mul)
  have he1 := choose_ge_rpow_entropy (N := m) (r := L - m - k) ha hsum
  have he2 := choose_ge_rpow_entropy (N := L - m) (r := k) hk1 hk_lt_Lm
  have hden1 : (m + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ L + 1)
  have hden2 : ((L - m : ℕ) + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : L - m + 1 ≤ L + 1)
  have hprod_le :
      (((m : ℝ) ^ m * ((L - m : ℕ) : ℝ) ^ (L - m)) /
        (((L - m - k : ℕ) : ℝ) ^ (L - m - k) * ((m - (L - m - k) : ℕ) : ℝ) ^ (m - (L - m - k)) *
          ((k : ℝ) ^ k * ((L - m - k : ℕ) : ℝ) ^ (L - m - k)))) / ((L + 1 : ℝ) ^ 3) ≤
      ((k00Slice L m k).card : ℝ) := by
    rw [exact_k00_slice_card_eq_choose_mul L m k hm]; push_cast
    have h1 := ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden1).trans he1).trans hch1
    have h2 := (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden2).trans he2) (by positivity : (0 : ℝ) ≤ L + 1)).trans hch2
    have hm_le := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine le_trans ?_ hm_le
    apply le_of_eq; field_simp
  refine le_trans ?_ hprod_le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_eq
  set aN : ℕ := L - m - k
  set bN : ℕ := m - aN
  have hpos_m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpos_Lm : (0 : ℝ) < ((L - m : ℕ) : ℝ) := by exact_mod_cast hLm1
  have hpos_a : (0 : ℝ) < (aN : ℝ) := by exact_mod_cast ha
  have hpos_b : (0 : ℝ) < (bN : ℝ) := by exact_mod_cast (by omega : 0 < bN)
  have hpos_k : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog_eq :
      (L : ℝ) * sliceRate ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) =
      (m : ℝ) * Real.log (m : ℝ) + ((L - m : ℕ) : ℝ) * Real.log ((L - m : ℕ) : ℝ)
        - 2 * (aN : ℝ) * Real.log (aN : ℝ)
        - (bN : ℝ) * Real.log (bN : ℝ)
        - (k : ℝ) * Real.log (k : ℝ) := by
    have h1m : 1 - (m : ℝ) / (L : ℝ) = ((L - m : ℕ) : ℝ) / (L : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp [hL_pos.ne']
    have ha_eq : ((L - m : ℕ) : ℝ) / (L : ℝ) - (k : ℝ) / (L : ℝ) = (aN : ℝ) / (L : ℝ) := by
      dsimp only [aN]; rw [Nat.cast_sub (by omega : k ≤ L - m)]; field_simp [hL_pos.ne']
    have hb_eq : 2 * ((m : ℝ) / (L : ℝ)) - 1 + (k : ℝ) / (L : ℝ) = (bN : ℝ) / (L : ℝ) := by
      have : bN = 2 * m + k - L := by dsimp only [bN, aN]; omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; field_simp [hL_pos.ne']; ring
    unfold sliceRate
    rw [h1m, ha_eq, hb_eq,
      Real.log_div hpos_m.ne' hL_pos.ne',
      Real.log_div hpos_Lm.ne' hL_pos.ne',
      Real.log_div hpos_a.ne' hL_pos.ne',
      Real.log_div hpos_b.ne' hL_pos.ne',
      Real.log_div hpos_k.ne' hL_pos.ne']
    have hsum_coeff : (m : ℝ) + ((L - m : ℕ) : ℝ) - 2 * (aN : ℝ) - (bN : ℝ) - (k : ℝ) = 0 := by
      rw [Nat.cast_sub (by omega : m ≤ L),
        show (aN : ℝ) = (L : ℝ) - (m : ℝ) - (k : ℝ) by dsimp only [aN]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
        show (bN : ℝ) = 2 * (m : ℝ) + (k : ℝ) - (L : ℝ) by
          have : bN = 2 * m + k - L := by dsimp only [bN, aN]; omega
          rw [this, Nat.cast_sub (by omega)]; push_cast; ring]
      ring
    have hsub_eq :
        (m : ℝ) * (Real.log (m : ℝ) - Real.log (L : ℝ)) +
          ((L - m : ℕ) : ℝ) * (Real.log ((L - m : ℕ) : ℝ) - Real.log (L : ℝ)) -
          2 * (aN : ℝ) * (Real.log (aN : ℝ) - Real.log (L : ℝ)) -
          (bN : ℝ) * (Real.log (bN : ℝ) - Real.log (L : ℝ)) -
          (k : ℝ) * (Real.log (k : ℝ) - Real.log (L : ℝ)) =
        (m : ℝ) * Real.log (m : ℝ) + ((L - m : ℕ) : ℝ) * Real.log ((L - m : ℕ) : ℝ) -
          2 * (aN : ℝ) * Real.log (aN : ℝ) - (bN : ℝ) * Real.log (bN : ℝ) -
          (k : ℝ) * Real.log (k : ℝ) -
          ((m : ℝ) + ((L - m : ℕ) : ℝ) - 2 * (aN : ℝ) - (bN : ℝ) - (k : ℝ)) * Real.log (L : ℝ) := by
      ring
    field_simp [hL_pos.ne']
    rw [hsub_eq, hsum_coeff, zero_mul, sub_zero]
  rw [hlog_eq]
  have he : ∀ (n : ℕ), (0 : ℝ) < (n : ℝ) → Real.exp ((n : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ n := fun n hn => by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn, Real.rpow_natCast]
  rw [show (m : ℝ) * Real.log (m : ℝ) + ((L - m : ℕ) : ℝ) * Real.log ((L - m : ℕ) : ℝ)
        - 2 * (aN : ℝ) * Real.log (aN : ℝ) - (bN : ℝ) * Real.log (bN : ℝ) - (k : ℝ) * Real.log (k : ℝ) =
      ((m : ℝ) * Real.log (m : ℝ) + ((L - m : ℕ) : ℝ) * Real.log ((L - m : ℕ) : ℝ)) -
        ((aN : ℝ) * Real.log (aN : ℝ) + (bN : ℝ) * Real.log (bN : ℝ) +
          ((k : ℝ) * Real.log (k : ℝ) + (aN : ℝ) * Real.log (aN : ℝ))) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    he m hpos_m, he (L - m) hpos_Lm, he aN hpos_a, he bN hpos_b, he k hpos_k]

end

end CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

/- APAF Bioinformatics | K00CyclicShiftAndBinomLowerBase.lean | Approved | 2026-12-23 -/
