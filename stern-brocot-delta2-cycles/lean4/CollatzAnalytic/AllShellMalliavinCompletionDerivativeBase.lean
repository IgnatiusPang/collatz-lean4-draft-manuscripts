/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.ActualBallotShortIntervalVarianceBase

/-!
# All-Shell Malliavin Completion-Derivative & Dyadic-Shell Parseval (`#615` Base 3)

Generalises `#614`'s `v = 0` odd-frequency parity-wave identity to **every** dyadic shell
`v < L` (`t = L - v`, `0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`ballotCompletion_mono_succ`:** monotonicity `D_L(t, m) ≤ D_L(t, m + 1)`.
2. **`all_shell_malliavin_parity_wave_identity` (`Side A`):**
   For every `L ≥ 2`, `v ≤ L - 2` (`t = L - v`), and odd `s : ZMod (2 ^ t)`,
   `ballotFourierSum 0 0 L ((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))` equals the completion-derivative
   weighted parity wave over `ballotFinset 0 0 (t - 1)`.
3. **`exact_dyadic_shell_parseval_and_partition` (`Side A`):**
   Exact closed-form dyadic-shell `L²` energy for every `v < L` and complete partition
   `∑ v ∈ Finset.range L, dyadicShellL2 L v = 2 ^ L / |C_L| - 1`.

Honest scope: exact `Side A` structural decomposition; does **not** cross `#595`'s `96.693%`
unsigned `L^2` ceiling or close `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`.
-/

namespace CollatzAnalytic.AllShellMalliavinCompletionDerivativeBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.TreeLaplaceRecursionAndBilinearSplitBase

/-! ## 1. Completion Counts & Monotonicity -/

/-- Exact strict-ballot completion count `D_L(t, m)` from depth `t` with `m` ones. -/
def ballotCompletion (L t m : ℕ) : ℕ :=
  if ballotMinM t ≤ m then ballotCount t m (L - t) else 0
lemma ballotCompletion_mono_succ (L t m : ℕ) :
    ballotCompletion L t m ≤ ballotCompletion L t (m + 1) := by
  unfold ballotCompletion
  split_ifs with h1 h2
  · exact ballotCount_mono_m t (L - t) (Nat.le_succ m)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl
lemma ballotCompletion_diff_eq_shellCountDiff (L t m : ℕ) :
    ((ballotCompletion L t (m + 1) - ballotCompletion L t m : ℕ) : ℤ) =
      shellCountDiff L t m := by
  have hmono := ballotCompletion_mono_succ L t m
  rw [Nat.cast_sub hmono]
  unfold ballotCompletion shellCountDiff
  have hiff1 : 2 ^ t < 3 ^ (m + 1) ↔ ballotMinM t ≤ m + 1 :=
    ⟨ballotMinM_le_of_lt, fun h =>
      lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM t) (Nat.pow_le_pow_right (by decide) h)⟩
  have hiff0 : 2 ^ t < 3 ^ m ↔ ballotMinM t ≤ m :=
    ⟨ballotMinM_le_of_lt, fun h =>
      lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM t) (Nat.pow_le_pow_right (by decide) h)⟩
  by_cases h1 : ballotMinM t ≤ m + 1 <;> by_cases h0 : ballotMinM t ≤ m
  · simp [h1, h0, hiff1.mpr h1, hiff0.mpr h0]
  · simp [h1, h0, hiff1.mpr h1, mt hiff0.mp h0]
  · omega
  · simp [h1, h0, mt hiff1.mp h1, mt hiff0.mp h0]

/-- Exact dyadic-shell `L²` energy `E_v(L) = ∑_{v₂(r) = v, r ≠ 0} ‖ballotNu 0 0 L r‖²`. -/
def dyadicShellL2 (L v : ℕ) : ℝ :=
  ∑ r ∈ (Finset.univ : Finset (ZMod (2 ^ L))).filter (fun r => r ≠ 0 ∧ multiplicity 2 r.val = v),
    ‖ballotNu 0 0 L r‖ ^ 2

/-! ## 2. Exact All-Shell Malliavin Parity-Wave Identity -/

private lemma addCharB_lift_scale {L t v : ℕ} (htv : t + v = L) (s : ZMod (2 ^ t))
    (z : ZMod (2 ^ L)) :
    addCharB L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)) * z) =
      addCharB t (s * ((z.val : ℕ) : ZMod (2 ^ t))) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [show ((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)) * z =
      ((s.val * 2 ^ v * z.val : ℕ) : ZMod (2 ^ L)) by push_cast; rw [ZMod.natCast_zmod_val],
    show s * ((z.val : ℕ) : ZMod (2 ^ t)) = ((s.val * z.val : ℕ) : ZMod (2 ^ t)) by
      push_cast; rw [ZMod.natCast_zmod_val],
    addCharB_natCast, addCharB_natCast]
  unfold e2Pow; congr 1
  have h2L : ((2 ^ L : ℕ) : ℂ) = ((2 ^ t : ℕ) : ℂ) * ((2 ^ v : ℕ) : ℂ) := by
    exact_mod_cast (by rw [← htv, pow_add] : 2 ^ L = 2 ^ t * 2 ^ v)
  have h2v_ne : ((2 ^ v : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ v ≠ 0)
  have h2t_ne : ((2 ^ t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ t ≠ 0)
  rw [h2L]; push_cast; field_simp [h2v_ne, h2t_ne]

private lemma zPreimage_prefix_mod {L t : ℕ} (htL : t ≤ L) (w : Fin L → Bool) :
    (zPreimage L w).val % 2 ^ t = (zPreimage t (fun i => w ⟨i.val, by omega⟩)).val := by
  set u : Fin t → Bool := fun i => w ⟨i.val, by omega⟩
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hsplit : ∃ mu mv cu cv : ℕ,
      finOnes L w = mu + mv ∧ mu = finOnes t u ∧
      finWordC L w = 3 ^ mv * cu + 2 ^ t * cv ∧ cu = finWordC t u := by
    have hstep : ∀ k : ℕ, k ≤ L - t →
        ∃ mv cv : ℕ,
          onesTotal (t + k) (extWord L w) = finOnes t u + mv ∧
          wordC (t + k) (extWord L w) = 3 ^ mv * finWordC t u + 2 ^ t * cv := by
      intro k hk
      induction k with
      | zero =>
          refine ⟨0, 0, ?_, ?_⟩
          · simp only [add_zero]
            have hm : ∀ j ≤ t, onesTotal j (extWord L w) = onesTotal j (extWord t u) := fun j hj => by
              induction j with
              | zero => rfl
              | succ r ihr =>
                  rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
                  simp [extWord, u, show r < t by omega, show r < L by omega]
            exact hm t le_rfl
          · simp only [add_zero, pow_zero, one_mul, mul_zero]
            have hc : ∀ j ≤ t, wordC j (extWord L w) = wordC j (extWord t u) := fun j hj => by
              induction j with
              | zero => rfl
              | succ r ihr =>
                  rw [wordC_succ, wordC_succ, ihr (by omega)]
                  simp [extWord, u, show r < t by omega, show r < L by omega]
            exact hc t le_rfl
      | succ k ih =>
          obtain ⟨mv, cv, hmv, hcv⟩ := ih (by omega)
          cases hb : extWord L w (t + k)
          · refine ⟨mv, cv, ?_, ?_⟩
            · rw [show t + (k + 1) = (t + k) + 1 by omega, onesTotal_succ, hb, hmv]; simp
            · rw [show t + (k + 1) = (t + k) + 1 by omega, wordC_succ, hb, hcv]; simp
          · refine ⟨mv + 1, 3 * cv + 2 ^ k, ?_, ?_⟩
            · rw [show t + (k + 1) = (t + k) + 1 by omega, onesTotal_succ, hb, hmv]; simp; omega
            · rw [show t + (k + 1) = (t + k) + 1 by omega, wordC_succ, hb, hcv]
              simp only [↓reduceIte, pow_succ, pow_add]; ring
    obtain ⟨mv, cv, hm, hc⟩ := hstep (L - t) le_rfl
    rw [Nat.add_sub_of_le htL] at hm hc
    exact ⟨finOnes t u, mv, finWordC t u, cv, hm, rfl, hc, rfl⟩
  obtain ⟨mu, mv, cu, cv, hm_eq, hmu, hc_eq, hcu⟩ := hsplit
  have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
  have h2t : 2 ^ t ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
    (pow_dvd_pow 2 htL).trans ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  rw [hm_eq, hc_eq] at h2t
  have h3v : 2 ^ t ∣ 3 ^ mv * (3 ^ mu * (zPreimage L w).val + cu) := by
    have heq : 3 ^ mv * (3 ^ mu * (zPreimage L w).val + cu) + 2 ^ t * cv =
        3 ^ (mu + mv) * (zPreimage L w).val + (3 ^ mv * cu + 2 ^ t * cv) := by rw [pow_add]; ring
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp (by rwa [heq])
  have hbin : 2 ^ t ∣ (3 ^ mu * (zPreimage L w).val + cu) :=
    (Nat.Coprime.pow t mv (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3v
  have hz_eq : (3 : ZMod (2 ^ t)) ^ finOnes t u * ((zPreimage L w).val : ZMod (2 ^ t)) +
      (finWordC t u : ZMod (2 ^ t)) = 0 := by
    rw [← hmu, ← hcu]; have := (ZMod.natCast_eq_zero_iff _ _).mpr hbin; push_cast at this; exact this
  have hdiff : (3 : ZMod (2 ^ t)) ^ finOnes t u *
      (((zPreimage L w).val : ZMod (2 ^ t)) - zPreimage t u) = 0 := by
    linear_combination hz_eq - three_pow_mul_zPreimage t u
  have h3i : (3 : ZMod (2 ^ t))⁻¹ * (3 : ZMod (2 ^ t)) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod t
  have hmul := congrArg ((3 : ZMod (2 ^ t))⁻¹ ^ finOnes t u * ·) hdiff
  simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
  have hv := congrArg ZMod.val (sub_eq_zero.mp hmul)
  rwa [ZMod.val_natCast] at hv

private lemma fiber_card_eq_ballotCount {L t : ℕ} (htL : t ≤ L) {u : Fin t → Bool}
    (hu : u ∈ ballotFinset 0 0 t) :
    ((ballotFinset 0 0 L).filter (fun w => (fun i : Fin t => w ⟨i.val, by omega⟩) = u)).card =
      ballotCount t (finOnes t u) (L - t) := by
  let extU : (Fin (L - t) → Bool) → (Fin L → Bool) := fun v i =>
    if h : i.val < t then u ⟨i.val, h⟩ else v ⟨i.val - t, by omega⟩
  have heq : (ballotFinset 0 0 L).filter (fun w => (fun i : Fin t => w ⟨i.val, by omega⟩) = u) =
      (ballotFinset t (finOnes t u) (L - t)).image extU := by
    ext w; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hwL, hpref⟩
      let v : Fin (L - t) → Bool := fun i => w ⟨t + i.val, by omega⟩
      have hw_eq : extU v = w := by
        funext i; dsimp only [extU, v]; split_ifs with hi
        · exact (congrFun hpref ⟨i.val, hi⟩).symm
        · congr 1; exact Fin.ext (by dsimp; omega)
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩, hw_eq⟩
      have hms : ∀ k ≤ L - t,
          onesTotal (t + k) (extWord L w) = finOnes t u + onesTotal k (extWord (L - t) v) := by
        intro k hk; induction k with
        | zero =>
            have h0_eq : onesTotal 0 (extWord (L - t) v) = 0 := rfl
            rw [add_zero, h0_eq, add_zero]
            have : ∀ j ≤ t, onesTotal j (extWord L w) = onesTotal j (extWord t u) := fun j hj => by
              induction j with
              | zero => rfl
              | succ r ihr =>
                  rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
                  have := congrFun hpref ⟨r, by omega⟩
                  simp [extWord, show r < t by omega, show r < L by omega, this]
            exact this t le_rfl
        | succ k ih =>
            rw [show t + (k + 1) = (t + k) + 1 by omega, onesTotal_succ, onesTotal_succ, ih (by omega)]
            have he1 : extWord L w (t + k) = v ⟨k, by omega⟩ := by
              dsimp only [extWord, v]; rw [dite_eq_left (by omega : t + k < L)]
            have he2 : extWord (L - t) v k = v ⟨k, by omega⟩ := by
              dsimp only [extWord]; rw [dite_eq_left (by omega : k < L - t)]
            rw [he1, he2]; omega
      have hmem := (Finset.mem_filter.mp hwL).2 ⟨t + s.val, by omega⟩
      simp only [zero_add] at hmem
      have hidx : t + s.val + 1 = t + (s.val + 1) := by omega
      rw [hidx, hms (s.val + 1) (by omega)] at hmem
      exact hmem
    · rintro ⟨v, hv, rfl⟩
      have hpref : (fun i : Fin t => extU v ⟨i.val, by omega⟩) = u := by
        funext i; dsimp only [extU]; simp [i.isLt]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩, hpref⟩
      by_cases hst : s.val + 1 ≤ t
      · have : ∀ j ≤ t, onesTotal j (extWord L (extU v)) = onesTotal j (extWord t u) := fun j hj => by
          induction j with
          | zero => rfl
          | succ r ihr =>
              rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
              simp [extWord, extU, show r < t by omega, show r < L by omega]
        rw [this (s.val + 1) hst]
        exact (Finset.mem_filter.mp hu).2 ⟨s.val, by omega⟩
      · set k := s.val + 1 - t
        have hms : ∀ r ≤ L - t,
            onesTotal (t + r) (extWord L (extU v)) = finOnes t u + onesTotal r (extWord (L - t) v) := by
          intro r hr; induction r with
          | zero =>
              have h0_eq : onesTotal 0 (extWord (L - t) v) = 0 := rfl
              rw [add_zero, h0_eq, add_zero]
              have : ∀ j ≤ t, onesTotal j (extWord L (extU v)) = onesTotal j (extWord t u) := fun j hj => by
                induction j with
                | zero => rfl
                | succ a iha =>
                    rw [onesTotal_succ, onesTotal_succ, iha (by omega)]
                    simp [extWord, extU, show a < t by omega, show a < L by omega]
              exact this t le_rfl
          | succ r ihr =>
            rw [show t + (r + 1) = (t + r) + 1 by omega, onesTotal_succ, onesTotal_succ, ihr (by omega)]
            have he1 : extWord L (extU v) (t + r) = v ⟨r, by omega⟩ := by
              dsimp only [extWord, extU]
              rw [dite_eq_left (by omega : t + r < L), dite_eq_right (by omega : ¬ (t + r < t))]
              congr 1; exact Fin.ext (by dsimp; omega)
            have he2 : extWord (L - t) v r = v ⟨r, by omega⟩ := by
              dsimp only [extWord]; rw [dite_eq_left (by omega : r < L - t)]
            rw [he1, he2]; omega
        have hs_eq : s.val + 1 = t + k := by omega
        rw [hs_eq, zero_add, zero_add, hms k (by omega)]
        have hv_k := (Finset.mem_filter.mp hv).2 ⟨k - 1, by omega⟩
        dsimp only at hv_k
        rwa [show k - 1 + 1 = k by omega] at hv_k
  rw [heq, Finset.card_image_of_injective]
  · rfl
  · intro v₁ v₂ h
    funext i
    have hi := congrFun h ⟨t + i.val, by omega⟩
    dsimp only [extU] at hi
    rw [dite_eq_right (by omega : ¬ (t + i.val < t)), dite_eq_right (by omega : ¬ (t + i.val < t))] at hi
    have hidx : (⟨t + i.val - t, by omega⟩ : Fin (L - t)) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hi; exact hi

private lemma addCharB_half_odd {t : ℕ} (ht : 1 ≤ t) {s : ZMod (2 ^ t)} (hs : Odd s.val) :
    addCharB t (s * ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t))) = -1 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [show s * ((2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) = ((s.val * 2 ^ (t - 1) : ℕ) : ZMod (2 ^ t)) by
      push_cast; rw [ZMod.natCast_zmod_val],
    addCharB_natCast]
  unfold e2Pow
  have h2t : ((2 ^ t : ℕ) : ℂ) = 2 * ((2 ^ (t - 1) : ℕ) : ℂ) := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      exact pow_succ' 2 (t - 1)
    exact_mod_cast this
  have hne : ((2 ^ (t - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ (t - 1) ≠ 0)
  rw [h2t, show 2 * ↑Real.pi * Complex.I *
      (((s.val * 2 ^ (t - 1) : ℕ) : ℂ) / (2 * ((2 ^ (t - 1) : ℕ) : ℂ))) =
      (s.val : ℂ) * (↑Real.pi * Complex.I) by push_cast; field_simp [hne],
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact hs.neg_one_pow

private lemma all_shell_malliavin_parity_wave_identity_succ
    {L v n : ℕ} (hn1 : 1 ≤ n) (htv : (n + 1) + v = L) {s : ZMod (2 ^ (n + 1))} (hs_odd : Odd s.val) :
    ballotFourierSum 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))) =
      ∑ p ∈ ballotFinset 0 0 n,
        ((ballotCompletion L (n + 1) (finOnes n p + 1) -
          ballotCompletion L (n + 1) (finOnes n p) : ℕ) : ℂ) *
          (if Odd (z3Output n p) then (1 : ℂ) else -1) *
          addCharB (n + 1) (s * ((zPreimage n p).val : ZMod (2 ^ (n + 1)))) := by
  have htL : n + 1 ≤ L := by omega
  have hstep1 : ballotFourierSum 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))) =
      ∑ u ∈ ballotFinset 0 0 (n + 1),
        (ballotCount (n + 1) (finOnes (n + 1) u) (L - (n + 1)) : ℂ) * addCharB (n + 1) (s * zPreimage (n + 1) u) := by
    unfold ballotFourierSum
    let proj : (Fin L → Bool) → (Fin (n + 1) → Bool) := fun w i => w ⟨i.val, by omega⟩
    have hmap : ∀ w ∈ ballotFinset 0 0 L, proj w ∈ ballotFinset 0 0 (n + 1) := by
      intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx => ?_⟩
      have hm : ∀ k ≤ n + 1, onesTotal k (extWord (n + 1) (proj w)) = onesTotal k (extWord L w) := fun k hk => by
        induction k with
        | zero => rfl
        | succ r ihr =>
            rw [onesTotal_succ, onesTotal_succ, ihr (by omega)]
            simp [extWord, proj, show r < n + 1 by omega, show r < L by omega]
      rw [hm (idx.val + 1) (by omega)]
      exact (Finset.mem_filter.mp hw).2 ⟨idx.val, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hconst : ∀ w ∈ (ballotFinset 0 0 L).filter (fun w => proj w = u),
        addCharB L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)) * zPreimage L w) =
          addCharB (n + 1) (s * zPreimage (n + 1) u) := fun w hw => by
      have hp := (Finset.mem_filter.mp hw).2
      rw [addCharB_lift_scale htv s (zPreimage L w)]
      have hmod := zPreimage_prefix_mod htL w
      have hpu : (fun i : Fin (n + 1) => w ⟨i.val, by omega⟩) = u := hp
      have hzm : (((zPreimage L w).val : ℕ) : ZMod (2 ^ (n + 1))) = zPreimage (n + 1) u := by
        have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
        rw [← ZMod.natCast_mod, hmod, hpu, ZMod.natCast_zmod_val]
      rw [hzm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, fiber_card_eq_ballotCount htL hu]
  rw [hstep1, ballotSum_extB n]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h0_eq : ∀ b : Bool,
      addCharB (n + 1) (s * zPreimage (n + 1) (extB n p b)) =
        (if (b = true) = Odd (z3Output n p) then (1 : ℂ) else -1) *
          addCharB (n + 1) (s * ((zPreimage n p).val : ZMod (2 ^ (n + 1)))) := fun b => by
    have hv := zPreimage_extB_val hn1 hp b
    have hzm : zPreimage (n + 1) (extB n p b) =
        ((zPreimage n p).val : ZMod (2 ^ (n + 1))) +
          ((if (b = true) = Odd (z3Output n p) then 0 else 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
      have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
      rw [← ZMod.natCast_zmod_val (zPreimage (n + 1) (extB n p b)), hv]; push_cast; rfl
    rw [hzm, mul_add, addCharB_add, mul_comm]
    congr 1
    by_cases hcond : (b = true) = Odd (z3Output n p)
    · simp [hcond, addCharB_zero]
    · simp only [hcond, ↓reduceIte]
      have := addCharB_half_odd (t := n + 1) (by omega) hs_odd
      simpa using this
  have hD_eq_of_lt : ∀ m : ℕ, 2 ^ (n + 1) < 3 ^ m →
      ballotCount (n + 1) m (L - (n + 1)) = ballotCompletion L (n + 1) m := fun m hlt => by
    unfold ballotCompletion; rw [ite_eq_left (ballotMinM_le_of_lt hlt)]
  have hD_zero : ∀ m : ℕ, ¬ (2 ^ (n + 1) < 3 ^ m) → ballotCompletion L (n + 1) m = 0 := fun m hnot => by
    unfold ballotCompletion; rw [ite_eq_right]
    intro hle; exact hnot (lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM (n + 1)) (Nat.pow_le_pow_right (by decide) hle))
  have hmono := ballotCompletion_mono_succ L (n + 1) (finOnes n p)
  rw [Nat.cast_sub hmono]
  have hm0 : finOnes (n + 1) (extB n p false) = finOnes n p := by rw [finOnes_extB]; simp
  have hm1 : finOnes (n + 1) (extB n p true) = finOnes n p + 1 := by rw [finOnes_extB]; simp
  have hf_term : (if 2 ^ (n + 1) < 3 ^ finOnes n p then
        (ballotCount (n + 1) (finOnes (n + 1) (extB n p false)) (L - (n + 1)) : ℂ) *
          addCharB (n + 1) (s * zPreimage (n + 1) (extB n p false))
      else 0) =
      (ballotCompletion L (n + 1) (finOnes n p) : ℂ) *
        (if Odd (z3Output n p) then (-1 : ℂ) else 1) *
        addCharB (n + 1) (s * ((zPreimage n p).val : ZMod (2 ^ (n + 1)))) := by
    by_cases h0 : 2 ^ (n + 1) < 3 ^ finOnes n p
    · rw [ite_eq_left h0, hm0, hD_eq_of_lt _ h0, h0_eq false]
      by_cases ho : Odd (z3Output n p) <;> simp [ho]
    · rw [ite_eq_right h0, hD_zero _ h0]; simp
  have ht_term : (if 2 ^ (n + 1) < 3 ^ (finOnes n p + 1) then
        (ballotCount (n + 1) (finOnes (n + 1) (extB n p true)) (L - (n + 1)) : ℂ) *
          addCharB (n + 1) (s * zPreimage (n + 1) (extB n p true))
      else 0) =
      (ballotCompletion L (n + 1) (finOnes n p + 1) : ℂ) *
        (if Odd (z3Output n p) then (1 : ℂ) else -1) *
        addCharB (n + 1) (s * ((zPreimage n p).val : ZMod (2 ^ (n + 1)))) := by
    by_cases h1 : 2 ^ (n + 1) < 3 ^ (finOnes n p + 1)
    · rw [ite_eq_left h1, hm1, hD_eq_of_lt _ h1, h0_eq true]
      by_cases ho : Odd (z3Output n p) <;> simp [ho]
    · rw [ite_eq_right h1, hD_zero _ h1]; simp
  rw [hf_term, ht_term]
  by_cases ho : Odd (z3Output n p) <;> simp [ho] <;> ring

/-- **Theorem 3A (`0` Axioms, `Side A`):** Exact all-shell Malliavin completion-derivative
parity-wave identity generalising `#614` from `v = 0` to every dyadic shell `v ≤ L - 2`. -/
theorem all_shell_malliavin_parity_wave_identity
    {L v : ℕ} (hL : 2 ≤ L) (hv : v ≤ L - 2) {s : ZMod (2 ^ (L - v))} (hs_odd : Odd s.val) :
    let t := L - v
    ballotFourierSum 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))) =
      ∑ p ∈ ballotFinset 0 0 (t - 1),
        ((ballotCompletion L t (finOnes (t - 1) p + 1) -
          ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℂ) *
          (if Odd (z3Output (t - 1) p) then (1 : ℂ) else -1) *
          addCharB t (s * ((zPreimage (t - 1) p).val : ZMod (2 ^ t))) := by
  intro t
  have htn : t = (t - 1) + 1 := by omega
  have htv : ((t - 1) + 1) + v = L := by omega
  have hn1 : 1 ≤ t - 1 := by omega
  have hcast : ∀ (m : ℕ) (hm : m = t - 1 + 1) (s' : ZMod (2 ^ m)), Odd s'.val →
      ballotFourierSum 0 0 L (((s'.val * 2 ^ v : ℕ) : ZMod (2 ^ L))) =
        ∑ p ∈ ballotFinset 0 0 (t - 1),
          ((ballotCompletion L m (finOnes (t - 1) p + 1) -
            ballotCompletion L m (finOnes (t - 1) p) : ℕ) : ℂ) *
            (if Odd (z3Output (t - 1) p) then (1 : ℂ) else -1) *
            addCharB m (s' * ((zPreimage (t - 1) p).val : ZMod (2 ^ m))) := by
    intro m hm s' hs'; subst hm; exact all_shell_malliavin_parity_wave_identity_succ hn1 htv hs'
  exact hcast t htn s hs_odd

/-! ## 3. Exact Closed-Form Dyadic-Shell Parseval & Complete Partition -/

private lemma odd_shell_orthogonality {t : ℕ} (ht : 2 ≤ t) {a b : ℕ}
    (ha : a < 2 ^ (t - 1)) (hb : b < 2 ^ (t - 1)) :
    ∑ s ∈ (Finset.univ : Finset (ZMod (2 ^ t))).filter (fun s => Odd s.val),
      addCharB t (s * ((a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t)))) =
    if a = b then ((2 ^ (t - 1) : ℕ) : ℂ) else 0 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have : NeZero (2 ^ (t - 1)) := ⟨by positivity⟩
  have h2t_nat : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    exact pow_succ' 2 (t - 1)
  set f := fun s : ZMod (2 ^ t) => addCharB t (s * ((a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t))))
  have hall : ∑ s : ZMod (2 ^ t), f s = if a = b then ((2 ^ t : ℕ) : ℂ) else 0 := by
    rw [sum_addCharB_zmod_eq t]
    by_cases h : a = b
    · subst h; simp
    · have hne : (a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t)) ≠ 0 := by
        intro h0
        have heq := sub_eq_zero.mp h0
        have hv := congrArg ZMod.val heq
        have hlt_a : a < 2 ^ t := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt_b : b < 2 ^ t := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
        rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hv
        exact h hv
      simp [hne, h]
  have heven : ∑ s ∈ (Finset.univ : Finset (ZMod (2 ^ t))).filter (fun s => ¬ Odd s.val), f s =
      ∑ k : ZMod (2 ^ (t - 1)), addCharB (t - 1) (k * ((a : ZMod (2 ^ (t - 1))) - (b : ZMod (2 ^ (t - 1))))) := by
    refine Finset.sum_bij (fun s _ => ((s.val / 2 : ℕ) : ZMod (2 ^ (t - 1))))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ h₁ s₂ h₂ heq
      have hn1 : ¬ Odd s₁.val := (Finset.mem_filter.mp h₁).2
      have hn2 : ¬ Odd s₂.val := (Finset.mem_filter.mp h₂).2
      have hl1 : s₁.val / 2 < 2 ^ (t - 1) :=
        Nat.div_lt_of_lt_mul (by rw [← h2t_nat]; exact ZMod.val_lt s₁)
      have hl2 : s₂.val / 2 < 2 ^ (t - 1) :=
        Nat.div_lt_of_lt_mul (by rw [← h2t_nat]; exact ZMod.val_lt s₂)
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hl1, ZMod.val_natCast_of_lt hl2] at hv
      rw [Nat.not_odd_iff_even] at hn1 hn2
      exact ZMod.val_injective _ (by rcases hn1 with ⟨q₁, hq₁⟩; rcases hn2 with ⟨q₂, hq₂⟩; omega)
    · intro k _
      have hk_lt : k.val < 2 ^ (t - 1) := ZMod.val_lt k
      have h2k_lt : 2 * k.val < 2 ^ t := by rw [h2t_nat]; omega
      refine ⟨((2 * k.val : ℕ) : ZMod (2 ^ t)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast_of_lt h2k_lt]; intro ⟨q, hq⟩; omega
      · rw [ZMod.val_natCast_of_lt h2k_lt, show 2 * k.val / 2 = k.val by omega, ZMod.natCast_zmod_val]
    · intro s hs
      have hne : Even s.val := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hs).2
      have hseq : s.val = 2 * (s.val / 2) := by rcases hne with ⟨q, hq⟩; omega
      dsimp only [f]
      have h1 : s * ((a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t))) =
          ((2 * (s.val / 2) : ℕ) : ZMod (2 ^ t)) * ((a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t))) := by
        rw [← hseq, ZMod.natCast_zmod_val]
      rw [h1, show ((2 * (s.val / 2) : ℕ) : ZMod (2 ^ t)) = ((s.val / 2 : ℕ) : ZMod (2 ^ t)) * 2 by
        push_cast; ring]
      set q : ℕ := s.val / 2
      set d : ℤ := (q : ℤ) * ((a : ℤ) - (b : ℤ))
      have hL_eq : (q : ZMod (2 ^ t)) * 2 * ((a : ZMod (2 ^ t)) - (b : ZMod (2 ^ t))) =
          ((d * 2 : ℤ) : ZMod (2 ^ t)) := by dsimp only [d]; push_cast; ring
      have hR_eq : (q : ZMod (2 ^ (t - 1))) * ((a : ZMod (2 ^ (t - 1))) - (b : ZMod (2 ^ (t - 1)))) =
          (d : ZMod (2 ^ (t - 1))) := by dsimp only [d]; push_cast; ring
      have hchr : ∀ (m : ℕ) (x : ℤ), addCharB m (x : ZMod (2 ^ m)) = eReal ((x : ℝ) / (2 : ℝ) ^ m) := fun m x => by
        have : NeZero (2 ^ m) := ⟨by positivity⟩
        rw [addCharB_eq_eReal]
        have hmod : (((x : ZMod (2 ^ m)).val : ℕ) : ℤ) = x % ((2 ^ m : ℕ) : ℤ) := by
          exact_mod_cast ZMod.val_intCast x
        have hdiv : x = (2 ^ m : ℕ) * (x / ((2 ^ m : ℕ) : ℤ)) + (((x : ZMod (2 ^ m)).val : ℕ) : ℤ) := by
          rw [hmod]; exact (Int.mul_ediv_add_emod x ((2 ^ m : ℕ) : ℤ)).symm
        have hr : (x : ℝ) / (2 : ℝ) ^ m =
            (((x : ZMod (2 ^ m)).val : ℕ) : ℝ) / (2 : ℝ) ^ m + ((x / ((2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hd' : (x : ℝ) = (2 : ℝ) ^ m * ((x / ((2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) +
              (((x : ZMod (2 ^ m)).val : ℕ) : ℝ) := by exact_mod_cast hdiv
          rw [hd']; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
        rw [hr, eReal_add_int]
      rw [hL_eq, hR_eq, hchr t (d * 2), hchr (t - 1) d]
      congr 1
      have h2t : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by exact_mod_cast h2t_nat
      rw [h2t]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ (t - 1) ≠ 0)]
  have hev_eval : ∑ k : ZMod (2 ^ (t - 1)),
      addCharB (t - 1) (k * ((a : ZMod (2 ^ (t - 1))) - (b : ZMod (2 ^ (t - 1))))) =
      if a = b then ((2 ^ (t - 1) : ℕ) : ℂ) else 0 := by
    rw [sum_addCharB_zmod_eq (t - 1)]
    by_cases h : a = b
    · subst h; simp
    · have hne : (a : ZMod (2 ^ (t - 1))) - (b : ZMod (2 ^ (t - 1))) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val (sub_eq_zero.mp h0)
        rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
        exact h hv
      simp [hne, h]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod (2 ^ t))))
    (p := fun s => Odd s.val) f
  rw [hall, heven, hev_eval] at hsplit
  by_cases h : a = b
  · simp only [h, ↓reduceIte] at hsplit ⊢
    have h2t : ((2 ^ t : ℕ) : ℂ) = 2 * ((2 ^ (t - 1) : ℕ) : ℂ) := by exact_mod_cast h2t_nat
    rw [h2t] at hsplit; linear_combination hsplit
  · simp only [h, ↓reduceIte, add_zero] at hsplit ⊢
    exact hsplit

/-- **Theorem 3B (`0` Axioms, `Side A`):** Exact closed-form dyadic-shell `L²` energy for
every `v < L` and complete Parseval partition `∑_{v < L} E_v(L) = 2^L / |C_L| - 1`. -/
theorem exact_dyadic_shell_parseval_and_partition {L : ℕ} (hL : 2 ≤ L) :
    (∀ v : ℕ, v ≤ L - 2 →
      let t := L - v
      dyadicShellL2 L v =
        ((2 : ℝ) ^ (t - 1) / (ballotCount 0 0 L : ℝ) ^ 2) *
          ∑ p ∈ ballotFinset 0 0 (t - 1),
            ((ballotCompletion L t (finOnes (t - 1) p + 1) -
              ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℝ) ^ 2) ∧
    (dyadicShellL2 L (L - 1) = 1) ∧
    (∑ v ∈ Finset.range L, dyadicShellL2 L v = (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) - 1) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hC_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  have hC_ne : ((ballotCount 0 0 L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · intro t
    have ht2 : 2 ≤ t := by omega
    have htv : t + v = L := by omega
    let oddT := (Finset.univ : Finset (ZMod (2 ^ t))).filter (fun s => Odd s.val)
    have hshell_eq : dyadicShellL2 L v =
        ∑ s ∈ oddT, ‖ballotNu 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)))‖ ^ 2 := by
      unfold dyadicShellL2
      refine Finset.sum_bij (fun r _ => ((r.val / 2 ^ v : ℕ) : ZMod (2 ^ t))) ?_ ?_ ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hr0, hval⟩
        have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr0 (ZMod.val_injective _ (by simpa using h0)))
        have hdvd : 2 ^ v ∣ r.val := by rw [← hval]; exact pow_multiplicity_dvd 2 r.val
        have hlt_t : r.val / 2 ^ v < 2 ^ t := by
          have := ZMod.val_lt r
          have h2L : 2 ^ L = 2 ^ t * 2 ^ v := by rw [← htv, pow_add]
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← h2L])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt_t]
        by_contra hnot
        have h2d : 2 ∣ r.val / 2 ^ v := by
          rw [Nat.not_odd_iff_even] at hnot; rcases hnot with ⟨q, hq⟩; exact ⟨q, by omega⟩
        have hdv1 : 2 ^ (v + 1) ∣ r.val := by
          rcases hdvd with ⟨q, hq⟩; rw [hq, Nat.mul_div_right _ (by positivity)] at h2d
          rcases h2d with ⟨q', hq'⟩; exact ⟨q', by rw [hq, hq', pow_succ]; ring⟩
        have hfin : FiniteMultiplicity 2 r.val :=
          Nat.finiteMultiplicity_iff.mpr ⟨by decide, hr_pos⟩
        have hle : v + 1 ≤ multiplicity 2 r.val := hfin.le_multiplicity_of_pow_dvd hdv1
        omega
      · intro r₁ h1 r₂ h2 heq
        have hd1 : 2 ^ v ∣ r₁.val := by
          rw [← (Finset.mem_filter.mp h1).2.2]; exact pow_multiplicity_dvd 2 r₁.val
        have hd2 : 2 ^ v ∣ r₂.val := by
          rw [← (Finset.mem_filter.mp h2).2.2]; exact pow_multiplicity_dvd 2 r₂.val
        have hlt1 : r₁.val / 2 ^ v < 2 ^ t := by
          have := ZMod.val_lt r₁
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_add, htv])
        have hlt2 : r₂.val / 2 ^ v < 2 ^ t := by
          have := ZMod.val_lt r₂
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_add, htv])
        have hqv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hqv
        exact ZMod.val_injective _ (by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hqv])
      · intro s hs
        have hso : Odd s.val := (Finset.mem_filter.mp hs).2
        have hs_pos : 0 < s.val := by rcases hso with ⟨q, hq⟩; omega
        have hslt : s.val * 2 ^ v < 2 ^ L := by
          have := ZMod.val_lt s; have h2L : 2 ^ L = 2 ^ t * 2 ^ v := by rw [← htv, pow_add]
          rw [h2L]; exact Nat.mul_lt_mul_of_pos_right this (by positivity)
        let r : ZMod (2 ^ L) := ((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L))
        have hr_val : r.val = s.val * 2 ^ v := ZMod.val_natCast_of_lt hslt
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro h0
          have hv0 : r.val = 0 := by rw [h0, ZMod.val_zero]
          rw [hr_val] at hv0
          exact (Nat.mul_ne_zero hs_pos.ne' (by positivity)) hv0
        · rw [hr_val]
          exact multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_left _ _) fun ⟨q, hq⟩ => by
            rw [pow_succ'] at hq
            have hs2 : s.val = 2 * q :=
              Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ v) (by linarith)
            rcases hso with ⟨k, hk⟩; omega
        · rw [hr_val, Nat.mul_div_cancel _ (by positivity), ZMod.natCast_zmod_val]
      · intro r hr
        have hdvd : 2 ^ v ∣ r.val := by
          rw [← (Finset.mem_filter.mp hr).2.2]; exact pow_multiplicity_dvd 2 r.val
        have hlt_t : r.val / 2 ^ v < 2 ^ t := by
          have := ZMod.val_lt r
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_add, htv])
        have heq_r : ((((r.val / 2 ^ v : ℕ) : ZMod (2 ^ t)).val * 2 ^ v : ℕ) : ZMod (2 ^ L)) = r := by
          rw [ZMod.val_natCast_of_lt hlt_t, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
        rw [heq_r]
    rw [hshell_eq]
    have hsum_c : ((∑ s ∈ oddT, ‖ballotNu 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)))‖ ^ 2 : ℝ) : ℂ) =
        ((((2 : ℝ) ^ (t - 1) / (ballotCount 0 0 L : ℝ) ^ 2) *
          ∑ p ∈ ballotFinset 0 0 (t - 1),
            ((ballotCompletion L t (finOnes (t - 1) p + 1) -
              ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      let coeff : (Fin (t - 1) → Bool) → ℂ := fun p =>
        ((ballotCompletion L t (finOnes (t - 1) p + 1) -
          ballotCompletion L t (finOnes (t - 1) p) : ℕ) : ℂ) *
          (if Odd (z3Output (t - 1) p) then (1 : ℂ) else -1)
      have hterm : ∀ s ∈ oddT,
          ((‖ballotNu 0 0 L (((s.val * 2 ^ v : ℕ) : ZMod (2 ^ L)))‖ ^ 2 : ℝ) : ℂ) =
          (∑ p₁ ∈ ballotFinset 0 0 (t - 1), ∑ p₂ ∈ ballotFinset 0 0 (t - 1),
            coeff p₁ * starRingEnd ℂ (coeff p₂) *
              addCharB t (s * (((zPreimage (t - 1) p₁).val : ZMod (2 ^ t)) -
                ((zPreimage (t - 1) p₂).val : ZMod (2 ^ t))))) /
            ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2 := fun s hs => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold ballotNu
        rw [all_shell_malliavin_parity_wave_identity hL hv (Finset.mem_filter.mp hs).2,
          map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, map_sum, Finset.sum_mul]
        refine congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2) (Finset.sum_congr rfl fun p₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [map_mul, ← addCharB_neg_eq_conj]
        dsimp only [coeff]
        calc ((ballotCompletion L t (finOnes (t - 1) p₁ + 1) -
                ballotCompletion L t (finOnes (t - 1) p₁) : ℕ) : ℂ) *
              (if Odd (z3Output (t - 1) p₁) then 1 else -1) *
              addCharB t (s * ((zPreimage (t - 1) p₁).val : ZMod (2 ^ t))) *
              (starRingEnd ℂ (((ballotCompletion L t (finOnes (t - 1) p₂ + 1) -
                  ballotCompletion L t (finOnes (t - 1) p₂) : ℕ) : ℂ) *
                (if Odd (z3Output (t - 1) p₂) then 1 else -1)) *
                addCharB t (-(s * ((zPreimage (t - 1) p₂).val : ZMod (2 ^ t)))))
            = (((ballotCompletion L t (finOnes (t - 1) p₁ + 1) -
                  ballotCompletion L t (finOnes (t - 1) p₁) : ℕ) : ℂ) *
                (if Odd (z3Output (t - 1) p₁) then 1 else -1)) *
              starRingEnd ℂ (((ballotCompletion L t (finOnes (t - 1) p₂ + 1) -
                  ballotCompletion L t (finOnes (t - 1) p₂) : ℕ) : ℂ) *
                (if Odd (z3Output (t - 1) p₂) then 1 else -1)) *
              (addCharB t (s * ((zPreimage (t - 1) p₁).val : ZMod (2 ^ t))) *
                addCharB t (-(s * ((zPreimage (t - 1) p₂).val : ZMod (2 ^ t))))) := by ring
          _ = _ := by rw [← addCharB_add]; congr 2; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
      have hswap : ∀ p₁ ∈ ballotFinset 0 0 (t - 1),
          ∑ s ∈ oddT, ∑ p₂ ∈ ballotFinset 0 0 (t - 1),
            coeff p₁ * starRingEnd ℂ (coeff p₂) *
              addCharB t (s * (((zPreimage (t - 1) p₁).val : ZMod (2 ^ t)) -
                ((zPreimage (t - 1) p₂).val : ZMod (2 ^ t)))) =
          ((2 ^ (t - 1) : ℕ) : ℂ) *
            ((ballotCompletion L t (finOnes (t - 1) p₁ + 1) -
              ballotCompletion L t (finOnes (t - 1) p₁) : ℕ) : ℂ) ^ 2 := fun p₁ hp₁ => by
        rw [Finset.sum_comm]
        have hin : ∀ p₂ ∈ ballotFinset 0 0 (t - 1),
            ∑ s ∈ oddT, coeff p₁ * starRingEnd ℂ (coeff p₂) *
              addCharB t (s * (((zPreimage (t - 1) p₁).val : ZMod (2 ^ t)) -
                ((zPreimage (t - 1) p₂).val : ZMod (2 ^ t)))) =
            if p₂ = p₁ then
              ((2 ^ (t - 1) : ℕ) : ℂ) *
                ((ballotCompletion L t (finOnes (t - 1) p₁ + 1) -
                  ballotCompletion L t (finOnes (t - 1) p₁) : ℕ) : ℂ) ^ 2
            else 0 := fun p₂ _ => by
          rw [← Finset.mul_sum, odd_shell_orthogonality ht2 (ZMod.val_lt _) (ZMod.val_lt _)]
          by_cases he : p₂ = p₁
          · subst he; simp only [↓reduceIte]; dsimp only [coeff]
            by_cases ho : Odd (z3Output (t - 1) p₂) <;> simp [ho, sq] <;> ring
          · have hne : (zPreimage (t - 1) p₁).val ≠ (zPreimage (t - 1) p₂).val := fun hval =>
              he (zPreimage_injective (t - 1) (ZMod.val_injective _ hval)).symm
            simp [hne, he]
        rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (ballotFinset 0 0 (t - 1)) p₁]; simp [hp₁]
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]; push_cast; ring
    exact_mod_cast hsum_c
  · -- Top shell `v = L - 1`: unique frequency `r = 2^(L-1)`, and `zPreimage` is always odd so `nu = -1`.
    unfold dyadicShellL2
    have hfilt : (Finset.univ : Finset (ZMod (2 ^ L))).filter
        (fun r => r ≠ 0 ∧ multiplicity 2 r.val = L - 1) = {((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hlt_h : 2 ^ (L - 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
      constructor
      · rintro ⟨hr0, hval⟩
        have hd : 2 ^ (L - 1) ∣ r.val := by rw [← hval]; exact pow_multiplicity_dvd 2 r.val
        rcases hd with ⟨q, hq⟩
        have hr_lt := ZMod.val_lt r
        have h2L : 2 ^ L = 2 ^ (L - 1) * 2 := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega]
          exact pow_succ 2 (L - 1)
        have hq_lt : q < 2 := by nlinarith
        have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hq; simp at hq; exact hr0 (ZMod.val_injective _ (by simpa using hq))
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        exact ZMod.val_injective _ (by rw [hq, ZMod.val_natCast_of_lt hlt_h])
      · rintro rfl
        refine ⟨?_, ?_⟩
        · intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hlt_h, ZMod.val_zero] at hv
          have := (by positivity : 0 < 2 ^ (L - 1)); omega
        · rw [ZMod.val_natCast_of_lt hlt_h, multiplicity_eq_of_dvd_of_not_dvd (dvd_refl _)]
          intro hnot
          have := Nat.le_of_dvd (by positivity) hnot
          have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : L - 1 < L - 1 + 1)
          omega
    rw [hfilt, Finset.sum_singleton]
    have hnu : ballotNu 0 0 L ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) = -1 := by
      unfold ballotNu ballotFourierSum
      have hall : ∀ w ∈ ballotFinset 0 0 L,
          addCharB L (((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) * zPreimage L w) = -1 := fun w hw => by
        have hz_odd : Odd (zPreimage L w).val := by
          have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
            push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr (three_pow_mul_zPreimage L w)
          have h2 : 2 ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
            (pow_dvd_pow 2 (by omega : 1 ≤ L)).trans ((ZMod.natCast_eq_zero_iff _ _).mp h0)
          have hw0 : extWord L w 0 = true := by
            have h1 := (Finset.mem_filter.mp hw).2 ⟨0, by omega⟩
            simp only [zero_add, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl] at h1
            cases hb : extWord L w 0 <;> simp [hb] at h1 ⊢
          have hc_odd : finWordC L w % 2 = 1 := by
            have : ∀ k, 1 ≤ k → wordC k (extWord L w) % 2 = 1 := fun k hk => by
              induction k with
              | zero => omega
              | succ j ih =>
                  by_cases hj0 : j = 0
                  · subst hj0; rw [wordC_succ, show wordC 0 (extWord L w) = 0 from rfl, hw0]; simp
                  · rw [wordC_succ]; cases extWord L w j
                    · simp [ih (by omega)]
                    · simp only [↓reduceIte]
                      have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 hj0
                      have := ih (by omega); omega
            exact this L (by omega)
          have h3_odd : 3 ^ finOnes L w % 2 = 1 := by
            have : Odd (3 ^ finOnes L w) := Odd.pow (by decide)
            rcases this with ⟨q, hq⟩; omega
          by_contra hnot; rw [Nat.not_odd_iff_even] at hnot; rcases hnot with ⟨q, hq⟩
          have : (3 ^ finOnes L w * (zPreimage L w).val) % 2 = 0 := by
            rw [hq, show q + q = 2 * q by omega, Nat.mul_mod]; norm_num
          omega
        rw [mul_comm, ← ZMod.natCast_zmod_val (zPreimage L w)]
        exact addCharB_half_odd (by omega) (by rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]; exact hz_odd)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hcard : (ballotFinset 0 0 L).card = ballotCount 0 0 L := rfl
      rw [hcard, show ((ballotCount 0 0 L : ℕ) : ℂ) = ((ballotCount 0 0 L : ℝ) : ℂ) by push_cast; rfl]
      field_simp [hC_ne]
    rw [hnu]; norm_num
  · -- Complete partition: ∑_{v < L} E_v(L) = ∑_{r ≠ 0} ‖nu r‖² = 2^L / |C_L| - 1.
    have hpar : ∑ r : ZMod (2 ^ L), ‖ballotNu 0 0 L r‖ ^ 2 =
        (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) := by
      have hc : ((∑ r : ZMod (2 ^ L), ‖ballotNu 0 0 L r‖ ^ 2 : ℝ) : ℂ) =
          (((2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ r : ZMod (2 ^ L),
            ((‖ballotNu 0 0 L r‖ ^ 2 : ℝ) : ℂ) =
            (∑ w₁ ∈ ballotFinset 0 0 L, ∑ w₂ ∈ ballotFinset 0 0 L,
              addCharB L (r * (zPreimage L w₁ - zPreimage L w₂))) / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2 := fun r => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; unfold ballotNu ballotFourierSum
          rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, map_sum, Finset.sum_mul]
          refine congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2) (Finset.sum_congr rfl fun w₁ _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [← addCharB_neg_eq_conj, ← addCharB_add]; congr 1; ring
        rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_div, Finset.sum_comm]
        have hsw : ∀ w₁ ∈ ballotFinset 0 0 L,
            ∑ r : ZMod (2 ^ L), ∑ w₂ ∈ ballotFinset 0 0 L,
              addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) = ((2 ^ L : ℕ) : ℂ) := fun w₁ hw₁ => by
          rw [Finset.sum_comm]
          have hin : ∀ w₂ ∈ ballotFinset 0 0 L,
              ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) =
              if w₂ = w₁ then ((2 ^ L : ℕ) : ℂ) else 0 := fun w₂ _ => by
            rw [sum_addCharB_zmod_eq L]
            by_cases he : w₂ = w₁
            · subst he; simp
            · have hne : zPreimage L w₁ - zPreimage L w₂ ≠ 0 := fun h0 =>
                he (zPreimage_injective L (sub_eq_zero.mp h0).symm)
              simp [hne, he]
          rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (ballotFinset 0 0 L) w₁]; simp [hw₁]
        rw [Finset.sum_congr rfl hsw, Finset.sum_const, nsmul_eq_mul]
        have hcard : (ballotFinset 0 0 L).card = ballotCount 0 0 L := rfl
        rw [hcard]; push_cast; field_simp [hC_ne]
      exact_mod_cast hc
    have h0 : ‖ballotNu 0 0 L 0‖ ^ 2 = 1 := by
      unfold ballotNu ballotFourierSum
      simp only [zero_mul, addCharB_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (ballotFinset 0 0 L).card = ballotCount 0 0 L := rfl
      rw [hcard, show ((ballotCount 0 0 L : ℕ) : ℂ) = ((ballotCount 0 0 L : ℝ) : ℂ) by push_cast; rfl,
        div_self hC_ne]; norm_num
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod (2 ^ L))).erase 0) (t := Finset.range L)
      (g := fun r : ZMod (2 ^ L) => multiplicity 2 r.val)
      (fun r hr => by
        rw [Finset.mem_range]
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        have hrp : r.val ≠ 0 := fun h => hr0 (ZMod.val_injective _ (by simpa using h))
        have hle : 2 ^ multiplicity 2 r.val ≤ r.val :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hrp) (pow_multiplicity_dvd 2 r.val)
        have hlt : 2 ^ multiplicity 2 r.val < 2 ^ L := lt_of_le_of_lt hle (ZMod.val_lt r)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
      (fun r => ‖ballotNu 0 0 L r‖ ^ 2)
    have heq_s : ∑ v ∈ Finset.range L, dyadicShellL2 L v =
        ∑ r ∈ (Finset.univ : Finset (ZMod (2 ^ L))).erase 0, ‖ballotNu 0 0 L r‖ ^ 2 := by
      rw [← hfib]; refine Finset.sum_congr rfl fun v _ => ?_
      unfold dyadicShellL2; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp [Finset.mem_erase, Finset.mem_filter]
    rw [heq_s]
    have herase := Finset.add_sum_erase (Finset.univ : Finset (ZMod (2 ^ L)))
      (fun r => ‖ballotNu 0 0 L r‖ ^ 2) (Finset.mem_univ 0)
    linarith

end

end CollatzAnalytic.AllShellMalliavinCompletionDerivativeBase

/- APAF Bioinformatics | AllShellMalliavinCompletionDerivativeBase.lean | Approved | 2026-12-20 -/
