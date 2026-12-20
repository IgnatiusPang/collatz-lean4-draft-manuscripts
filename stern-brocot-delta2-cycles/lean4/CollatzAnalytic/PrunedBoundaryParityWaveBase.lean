/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.PrunedBoundaryRigidityBase

/-!
# Exact Odd-Frequency Parity-Wave Identity on `P_{L-1}` (`#614` Base 5B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) that at every pruned depth `L ≥ 2` (`isFreeDepth (L - 1) = false`)
and every odd frequency `r`, `ballotFourierSum 0 0 L r` collapses identically onto the
parity wave over `{w ∈ C_{L-1} : m(w) = ballotMinM (L - 1)}`.
-/

namespace CollatzAnalytic.PrunedBoundaryParityWaveBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.PrunedBoundaryRigidityBase

/-! ## 4. Exact Odd-Frequency Parity-Wave Identity on `P_{L-1}` -/

/-- Exact odd-frequency parity-wave identity: at every pruned depth `L ≥ 2`
(`isFreeDepth (L - 1) = false`) and every odd `r`, `ballotFourierSum 0 0 L r` collapses
onto the parity wave over `prunedBoundaryFinset (L - 1)`. -/
theorem pruned_boundary_parity_wave_odd_freq_identity
    {L : ℕ} (hL : 2 ≤ L) (hpruned : isFreeDepth (L - 1) = false)
    {r : ZMod (2 ^ L)} (hr_odd : Odd r.val) :
    ballotFourierSum 0 0 L r =
      ∑ w ∈ (ballotFinset 0 0 (L - 1)).filter (fun w => finOnes (L - 1) w = ballotMinM (L - 1)),
        (if Odd (z3Output (L - 1) w) then (1 : ℂ) else -1) *
          addCharB L (r * ((zPreimage (L - 1) w).val : ZMod (2 ^ L))) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hL_eq : L = (L - 1) + 1 := by omega
  set n := L - 1
  have hn1 : 1 ≤ n := by omega
  have hm_step : ballotMinM L = ballotMinM n + 1 := by
    have h := ballotMinM_succ_eq n
    rw [show n + 1 = L by omega, hpruned] at h
    exact h
  have h3_gt_L : 2 ^ L < 3 ^ (ballotMinM n + 1) := by
    rw [← hm_step]; exact two_pow_lt_three_pow_ballotMinM L
  have h3_le_L : 3 ^ ballotMinM n ≤ 2 ^ L := by
    by_contra hgt; push Not at hgt
    have := ballotMinM_le_of_lt hgt
    omega
  let pref : (Fin L → Bool) → (Fin n → Bool) := fun w i => w ⟨i.val, by omega⟩
  have hpref_mem : ∀ w ∈ ballotFinset 0 0 L, pref w ∈ ballotFinset 0 0 n := by
    intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    have heq : onesTotal (s.val + 1) (extWord n (pref w)) = onesTotal (s.val + 1) (extWord L w) := by
      have : ∀ k : ℕ, k ≤ n → onesTotal k (extWord n (pref w)) = onesTotal k (extWord L w) := fun k hk => by
        induction k with
        | zero => rfl
        | succ j ih =>
            rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
            simp [extWord, pref, show j < n by omega, show j < L by omega]
      exact this (s.val + 1) (by omega)
    rw [heq]; exact (Finset.mem_filter.mp hw).2 ⟨s.val, by omega⟩
  have hC_step : ∀ w : Fin L → Bool,
      finWordC L w = if w ⟨n, by omega⟩ = true
        then 3 * finWordC n (pref w) + 2 ^ n else finWordC n (pref w) := by
    intro w
    have hcp : wordC n (extWord n (pref w)) = wordC n (extWord L w) := by
      have : ∀ k : ℕ, k ≤ n → wordC k (extWord n (pref w)) = wordC k (extWord L w) := fun k hk => by
        induction k with
        | zero => rfl
        | succ j ih =>
            rw [wordC_succ, wordC_succ, ih (by omega)]
            simp [extWord, pref, show j < n by omega, show j < L by omega]
      exact this n le_rfl
    have hws : finWordC L w = wordC (n + 1) (extWord L w) := by unfold finWordC; rw [show n + 1 = L by omega]
    rw [hws, wordC_succ, ← hcp]
    have hbit : extWord L w n = w ⟨n, by omega⟩ := by simp [extWord, show n < L by omega]
    rw [hbit]; rfl
  have hm_ext : ∀ w : Fin L → Bool,
      finOnes L w = finOnes n (pref w) + if w ⟨n, by omega⟩ = true then 1 else 0 := by
    intro w
    have hmp : onesTotal n (extWord n (pref w)) = onesTotal n (extWord L w) := by
      have : ∀ k : ℕ, k ≤ n → onesTotal k (extWord n (pref w)) = onesTotal k (extWord L w) := fun k hk => by
        induction k with
        | zero => rfl
        | succ j ih =>
            rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
            simp [extWord, pref, show j < n by omega, show j < L by omega]
      exact this n le_rfl
    have hws : finOnes L w = onesTotal (n + 1) (extWord L w) := by unfold finOnes; rw [show n + 1 = L by omega]
    rw [hws, onesTotal_succ, ← hmp]
    have hbit : extWord L w n = w ⟨n, by omega⟩ := by simp [extWord, show n < L by omega]
    rw [hbit]; rfl
  -- For any w' ∈ C_n, extending by bit b ∈ {false, true}: compute addCharB L (r * zPreimage L ext).
  let extB : (Fin n → Bool) → Bool → (Fin L → Bool) := fun w' b i =>
    if h : i.val < n then w' ⟨i.val, h⟩ else b
  have hpref_extB : ∀ w' b, pref (extB w' b) = w' := fun w' b => by
    funext i; dsimp only [pref, extB]; simp [i.isLt]
  have hlast_extB : ∀ w' b, extB w' b ⟨n, by omega⟩ = b := fun w' b => by
    dsimp only [extB]; simp
  have hbij : ballotFourierSum 0 0 L r =
      ∑ w' ∈ ballotFinset 0 0 n,
        ((if ballotMinM n < finOnes n w' then addCharB L (r * zPreimage L (extB w' false)) else 0) +
          addCharB L (r * zPreimage L (extB w' true))) := by
    unfold ballotFourierSum
    rw [← Finset.sum_fiberwise_of_maps_to hpref_mem]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    have hfib : (ballotFinset 0 0 L).filter (fun w => pref w = w') =
        (if ballotMinM n < finOnes n w' then {extB w' false, extB w' true} else {extB w' true}) := by
      have hm_ge : ballotMinM n ≤ finOnes n w' := by
        have h := (Finset.mem_filter.mp hw').2 ⟨n - 1, by omega⟩
        simp only [zero_add, show n - 1 + 1 = n by omega] at h
        exact ballotMinM_le_of_lt h
      have hmem_t : extB w' true ∈ ballotFinset 0 0 L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
        by_cases htn : s.val + 1 ≤ n
        · have heq : onesTotal (s.val + 1) (extWord L (extB w' true)) = onesTotal (s.val + 1) (extWord n w') := by
            have : ∀ k : ℕ, k ≤ n → onesTotal k (extWord L (extB w' true)) = onesTotal k (extWord n w') := fun k hk => by
              induction k with
              | zero => rfl
              | succ j ih =>
                  rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                  simp [extWord, extB, show j < n by omega, show j < L by omega]
            exact this (s.val + 1) htn
          rw [heq]; exact (Finset.mem_filter.mp hw').2 ⟨s.val, by omega⟩
        · have ht_eq : s.val + 1 = L := by omega
          rw [ht_eq]; simp only [zero_add]
          change 2 ^ L < 3 ^ finOnes L (extB w' true)
          rw [hm_ext, hpref_extB, hlast_extB]; simp only [↓reduceIte]
          exact lt_of_lt_of_le h3_gt_L (Nat.pow_le_pow_right (by decide) (by omega))
      have hmem_f_iff : extB w' false ∈ ballotFinset 0 0 L ↔ ballotMinM n < finOnes n w' := by
        constructor
        · intro hf
          have h := (Finset.mem_filter.mp hf).2 ⟨L - 1, by omega⟩
          simp only [zero_add, show L - 1 + 1 = L by omega] at h
          change 2 ^ L < 3 ^ finOnes L (extB w' false) at h
          rw [hm_ext, hpref_extB, hlast_extB] at h; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
          by_contra hle; push Not at hle
          have : 3 ^ finOnes n w' ≤ 2 ^ L :=
            (Nat.pow_le_pow_right (by decide) hle).trans h3_le_L
          omega
        · intro hlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
          by_cases htn : s.val + 1 ≤ n
          · have heq : onesTotal (s.val + 1) (extWord L (extB w' false)) = onesTotal (s.val + 1) (extWord n w') := by
              have : ∀ k : ℕ, k ≤ n → onesTotal k (extWord L (extB w' false)) = onesTotal k (extWord n w') := fun k hk => by
                induction k with
                | zero => rfl
                | succ j ih =>
                    rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
                    simp [extWord, extB, show j < n by omega, show j < L by omega]
              exact this (s.val + 1) htn
            rw [heq]; exact (Finset.mem_filter.mp hw').2 ⟨s.val, by omega⟩
          · have ht_eq : s.val + 1 = L := by omega
            rw [ht_eq]; simp only [zero_add]
            change 2 ^ L < 3 ^ finOnes L (extB w' false)
            rw [hm_ext, hpref_extB, hlast_extB]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact lt_of_lt_of_le h3_gt_L (Nat.pow_le_pow_right (by decide) (by omega))
      ext w; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwL, hpw⟩
        have hw_eq : w = extB w' (w ⟨n, by omega⟩) := by
          funext i; dsimp only [extB]; split_ifs with hi
          · exact congrFun hpw ⟨i.val, hi⟩
          · have hi_lt : i.val < L := i.isLt
            have : i = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]
        cases hb : w ⟨n, by omega⟩
        · rw [hb] at hw_eq; rw [hw_eq] at hwL ⊢
          have hlt := hmem_f_iff.mp hwL
          simp [hlt]
        · rw [hb] at hw_eq; rw [hw_eq]
          split_ifs <;> simp
      · intro hmem
        split_ifs at hmem with hlt
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hmem_f_iff.mpr hlt, hpref_extB w' false⟩
          · exact ⟨hmem_t, hpref_extB w' true⟩
        · simp only [Finset.mem_singleton] at hmem
          subst hmem; exact ⟨hmem_t, hpref_extB w' true⟩
    rw [hfib]
    split_ifs with hlt
    · have hne : extB w' false ≠ extB w' true := fun h => by
        have := congrFun h ⟨n, by omega⟩; simp [extB] at this
      simp [Finset.sum_pair hne]
    · simp
  -- Cancel interior pairs (m > ballotMinM n) and evaluate boundary terms (m = ballotMinM n).
  have hterm_t : ∀ w' ∈ ballotFinset 0 0 n,
      addCharB L (r * zPreimage L (extB w' true)) =
        (if Odd (z3Output n w') then (1 : ℂ) else -1) *
          addCharB L (r * ((zPreimage n w').val : ZMod (2 ^ L))) := by
    intro w' hw'
    have hcons := (z3Output_exact_and_no_wrap hn1 hw').1
    have h2L_eq : 2 ^ L = 2 * 2 ^ n := by rw [show L = n + 1 by omega, pow_succ']
    set b : ℕ := if Odd (z3Output n w') then 0 else 1
    have hmod_ok : (zPreimage L (extB w' true)) =
        ((zPreimage n w').val : ZMod (2 ^ L)) + (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)) := by
      have h3m_eq : (3 : ZMod (2 ^ L)) ^ finOnes L (extB w' true) *
          (((zPreimage n w').val : ZMod (2 ^ L)) + (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L))) +
          (finWordC L (extB w' true) : ZMod (2 ^ L)) = 0 := by
        rw [hm_ext, hpref_extB, hlast_extB, hC_step, hpref_extB, hlast_extB]
        simp only [↓reduceIte]
        have hnat : 3 ^ (finOnes n w' + 1) * ((zPreimage n w').val + b * 2 ^ n) +
            (3 * finWordC n w' + 2 ^ n) =
            2 ^ n * (3 * z3Output n w' + 3 ^ (finOnes n w' + 1) * b + 1) := by
          rw [pow_succ]; nlinarith [hcons]
        have h2_dvd : 2 ∣ (3 * z3Output n w' + 3 ^ (finOnes n w' + 1) * b + 1) := by
          have h3o : Odd (3 ^ (finOnes n w' + 1)) := Odd.pow (by decide)
          dsimp only [b]; split_ifs with ho
          · rcases ho with ⟨k, hk⟩; exact ⟨3 * k + 2, by omega⟩
          · rw [Nat.not_odd_iff_even] at ho
            rcases ho with ⟨k, hk⟩; rcases h3o with ⟨j, hj⟩
            exact ⟨3 * k + j + 1, by omega⟩
        have h2L_dvd : 2 ^ L ∣ (3 ^ (finOnes n w' + 1) * ((zPreimage n w').val + b * 2 ^ n) +
            (3 * finWordC n w' + 2 ^ n)) := by
          rw [hnat, h2L_eq, mul_comm 2 (2 ^ n)]; exact mul_dvd_mul_left (2 ^ n) h2_dvd
        have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2L_dvd
        push_cast at h0 ⊢; exact h0
      have hz := three_pow_mul_zPreimage L (extB w' true)
      have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L (extB w' true) *
          (zPreimage L (extB w' true) - (((zPreimage n w').val : ZMod (2 ^ L)) +
            (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)))) = 0 := by
        linear_combination hz - h3m_eq
      have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
        rw [mul_comm]; exact three_mul_inv_zmod L
      have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L (extB w' true) * ·) hdiff
      simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
      exact sub_eq_zero.mp hmul
    rw [hmod_ok, mul_add, addCharB_add]
    have hhalf : addCharB L (r * ((b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)))) =
        if Odd (z3Output n w') then 1 else -1 := by
      dsimp only [b]; split_ifs with ho
      · simp [addCharB_zero]
      · simp only [Nat.cast_one, one_mul]
        have harg : r * ((2 ^ n : ℕ) : ZMod (2 ^ L)) = ((r.val * 2 ^ n : ℕ) : ZMod (2 ^ L)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [harg, addCharB_natCast]; unfold e2Pow
        have h2L_c : ((2 ^ L : ℕ) : ℂ) = 2 * ((2 ^ n : ℕ) : ℂ) := by exact_mod_cast h2L_eq
        rw [h2L_c, Nat.cast_mul]
        have hsimp : 2 * ↑Real.pi * Complex.I *
            ((r.val : ℂ) * ((2 ^ n : ℕ) : ℂ) / (2 * ((2 ^ n : ℕ) : ℂ))) =
            (r.val : ℂ) * (↑Real.pi * Complex.I) := by
          have : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ n ≠ 0)
          field_simp [this]
        rw [hsimp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        exact hr_odd.neg_one_pow
    rw [hhalf, mul_comm]
  have hterm_f : ∀ w' ∈ ballotFinset 0 0 n,
      addCharB L (r * zPreimage L (extB w' false)) =
        (if Odd (z3Output n w') then (-1 : ℂ) else 1) *
          addCharB L (r * ((zPreimage n w').val : ZMod (2 ^ L))) := by
    intro w' hw'
    have hcons := (z3Output_exact_and_no_wrap hn1 hw').1
    have h2L_eq : 2 ^ L = 2 * 2 ^ n := by rw [show L = n + 1 by omega, pow_succ']
    set b : ℕ := if Odd (z3Output n w') then 1 else 0
    have hmod_ok : (zPreimage L (extB w' false)) =
        ((zPreimage n w').val : ZMod (2 ^ L)) + (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)) := by
      have h3m_eq : (3 : ZMod (2 ^ L)) ^ finOnes L (extB w' false) *
          (((zPreimage n w').val : ZMod (2 ^ L)) + (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L))) +
          (finWordC L (extB w' false) : ZMod (2 ^ L)) = 0 := by
        rw [hm_ext, hpref_extB, hlast_extB, hC_step, hpref_extB, hlast_extB]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hnat : 3 ^ finOnes n w' * ((zPreimage n w').val + b * 2 ^ n) + finWordC n w' =
            2 ^ n * (z3Output n w' + 3 ^ finOnes n w' * b) := by nlinarith [hcons]
        have h2_dvd : 2 ∣ (z3Output n w' + 3 ^ finOnes n w' * b) := by
          have h3o : Odd (3 ^ finOnes n w') := Odd.pow (by decide)
          dsimp only [b]; split_ifs with ho
          · rcases ho with ⟨k, hk⟩; rcases h3o with ⟨j, hj⟩; exact ⟨k + j + 1, by omega⟩
          · rw [Nat.not_odd_iff_even] at ho; rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have h2L_dvd : 2 ^ L ∣ (3 ^ finOnes n w' * ((zPreimage n w').val + b * 2 ^ n) + finWordC n w') := by
          rw [hnat, h2L_eq, mul_comm 2 (2 ^ n)]; exact mul_dvd_mul_left (2 ^ n) h2_dvd
        have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2L_dvd
        push_cast at h0 ⊢; exact h0
      have hz := three_pow_mul_zPreimage L (extB w' false)
      have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L (extB w' false) *
          (zPreimage L (extB w' false) - (((zPreimage n w').val : ZMod (2 ^ L)) +
            (b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)))) = 0 := by
        linear_combination hz - h3m_eq
      have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
        rw [mul_comm]; exact three_mul_inv_zmod L
      have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L (extB w' false) * ·) hdiff
      simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
      exact sub_eq_zero.mp hmul
    rw [hmod_ok, mul_add, addCharB_add]
    have hhalf : addCharB L (r * ((b : ZMod (2 ^ L)) * ((2 ^ n : ℕ) : ZMod (2 ^ L)))) =
        if Odd (z3Output n w') then -1 else 1 := by
      dsimp only [b]; split_ifs with ho
      · simp only [Nat.cast_one, one_mul]
        have harg : r * ((2 ^ n : ℕ) : ZMod (2 ^ L)) = ((r.val * 2 ^ n : ℕ) : ZMod (2 ^ L)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [harg, addCharB_natCast]; unfold e2Pow
        have h2L_c : ((2 ^ L : ℕ) : ℂ) = 2 * ((2 ^ n : ℕ) : ℂ) := by exact_mod_cast h2L_eq
        rw [h2L_c, Nat.cast_mul]
        have hsimp : 2 * ↑Real.pi * Complex.I *
            ((r.val : ℂ) * ((2 ^ n : ℕ) : ℂ) / (2 * ((2 ^ n : ℕ) : ℂ))) =
            (r.val : ℂ) * (↑Real.pi * Complex.I) := by
          have : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ n ≠ 0)
          field_simp [this]
        rw [hsimp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        exact hr_odd.neg_one_pow
      · simp [addCharB_zero]
    rw [hhalf, mul_comm]
  rw [hbij]
  have hsum_simp : ∑ w' ∈ ballotFinset 0 0 n,
        ((if ballotMinM n < finOnes n w' then addCharB L (r * zPreimage L (extB w' false)) else 0) +
          addCharB L (r * zPreimage L (extB w' true))) =
      ∑ w' ∈ ballotFinset 0 0 n,
        if finOnes n w' = ballotMinM n then
          (if Odd (z3Output n w') then (1 : ℂ) else -1) *
            addCharB L (r * ((zPreimage n w').val : ZMod (2 ^ L)))
        else 0 := by
    refine Finset.sum_congr rfl fun w' hw' => ?_
    have hm_ge : ballotMinM n ≤ finOnes n w' := by
      have h := (Finset.mem_filter.mp hw').2 ⟨n - 1, by omega⟩
      simp only [zero_add, show n - 1 + 1 = n by omega] at h; exact ballotMinM_le_of_lt h
    rw [hterm_t w' hw']
    by_cases heq : finOnes n w' = ballotMinM n
    · simp [heq]
    · have hlt : ballotMinM n < finOnes n w' := by omega
      simp only [hlt, ↓reduceIte, heq, hterm_f w' hw']
      split_ifs <;> ring
  rw [hsum_simp, Finset.sum_filter]

end

end CollatzAnalytic.PrunedBoundaryParityWaveBase

/- APAF Bioinformatics | PrunedBoundaryParityWaveBase.lean | Approved | 2026-12-20 -/
