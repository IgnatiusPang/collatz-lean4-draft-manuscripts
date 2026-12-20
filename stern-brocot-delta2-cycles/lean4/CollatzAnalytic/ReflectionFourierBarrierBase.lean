/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.ActualBallotShortIntervalVarianceBase
import CollatzAnalytic.PrunedBoundaryRigidityBase

/-!
# Reflection Fourier Barrier (`Side B`) & Pruned-Boundary Parity Wave (`#614` Base 5)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`ballotZSet_disjoint_neg_and_parseval_equipartition` (`Side B`):**
   For every `L ≥ 2`, `Z_L^{(+1)} ∩ Z_L^{(-1)} = ∅` (`z % 4 = 3` vs `(-z) % 4 = 1`) and
   exact `50/50` real/imaginary Parseval equipartition
   `∑ r, (Re ballotNu r)^2 = ∑ r, (Im ballotNu r)^2 = 2^L / (2 * |C_L|)`.
2. **`origin_anchored_real_imag_fourier_reflection_barrier` (`Side B` Universal Barrier):**
   For every `L ≥ 1`, `2 ≤ W ≤ 2^L`, and every strictly positive probability weight `μ` on `C_L`,
   the real-part pairing satisfies
   `(W - 1)/2^L + ∑_{r ≠ 0} Re(W_hat r) Re(mu_hat r) = (muPos + muNeg)/2 ≥ μ(1^L)/2 > 0`,
   forcing extinction `muPos = 0` to rely on imaginary-part cancellation
   `-∑_{r ≠ 0} Im(W_hat r) Im(mu_hat r) ≥ μ(1^L)/2 > 0`.
3. **`pruned_boundary_parity_wave_odd_freq_identity` (`Side A`):**
   For every pruned depth `L ≥ 2` (`isFreeDepth (L - 1) = false`) and every odd frequency `r`,
   `ballotFourierSum 0 0 L r` collapses identically onto the parity wave over `P_{L-1}`:
   `∑ w ∈ P_{L-1}, (if Odd (z3Output (L - 1) w) then 1 else -1) * addCharB L (r * (z_{L-1} w).val)`.

Honest scope: sharpens the structural obstruction on Wall II (`DE-0219`) without crossing
`#595`'s `96.693%` unsigned `L^2` ceiling or closing `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`.
-/

namespace CollatzAnalytic.ReflectionFourierBarrierBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.PrunedBoundaryRigidityBase

/-! ## 1. Weighted Window & Fourier Definitions -/

/-- Weighted mass of `μ` inside `[1, W)` on `Z_L^{(+1)}`. -/
def muWindowPos (L W : ℕ) (μ : (Fin L → Bool) → ℝ) : ℝ :=
  ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 1 ≤ (zPreimage L w).val ∧ (zPreimage L w).val < W), μ w

/-- Weighted mass of `μ` inside `[1, W)` on the reflected set `Z_L^{(-1)}`. -/
def muWindowNeg (L W : ℕ) (μ : (Fin L → Bool) → ℝ) : ℝ :=
  ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 1 ≤ (-zPreimage L w).val ∧ (-zPreimage L w).val < W), μ w

/-- Normalised Fourier transform `∑_{1 ≤ j < W} addCharB L (-(r * j)) / 2^L`. -/
def winPosHat (L W : ℕ) (r : ZMod (2 ^ L)) : ℂ :=
  (∑ j ∈ Finset.Ico 1 W, addCharB L (-(r * (j : ZMod (2 ^ L))))) / ((2 ^ L : ℕ) : ℂ)

/-- Fourier transform `∑_{w ∈ C_L} μ w * addCharB L (r * zPreimage L w)`. -/
def muHat (L : ℕ) (μ : (Fin L → Bool) → ℝ) (r : ZMod (2 ^ L)) : ℂ :=
  ∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) * addCharB L (r * zPreimage L w)

/-! ## 2. Exact `mod 4` Disjointness & `50/50` Re/Im Parseval Equipartition -/

private lemma zPreimage_mod_four_eq_three {L : ℕ} (hL : 2 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    (zPreimage L w).val % 4 = 3 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hmem := (Finset.mem_filter.mp hw).2
  have h1 : 1 ≤ onesTotal 1 (extWord L w) := by
    have hlt := hmem ⟨0, by omega⟩
    have hlt' : 2 ^ 1 < 3 ^ onesTotal 1 (extWord L w) := by simpa using hlt
    by_contra hle; push Not at hle
    have : onesTotal 1 (extWord L w) = 0 := by omega
    rw [this] at hlt'; omega
  have h2 : 2 ≤ onesTotal 2 (extWord L w) := by
    have hlt := hmem ⟨1, by omega⟩
    have hlt' : 2 ^ 2 < 3 ^ onesTotal 2 (extWord L w) := by simpa using hlt
    by_contra hle; push Not at hle
    have hle1 : onesTotal 2 (extWord L w) ≤ 1 := by omega
    interval_cases onesTotal 2 (extWord L w) <;> norm_num at hlt'
  have hw0 : extWord L w 0 = true := by
    rw [onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl, zero_add] at h1
    cases hb : extWord L w 0 <;> simp [hb] at h1 ⊢
  have hw1 : extWord L w 1 = true := by
    rw [onesTotal_succ, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl,
      zero_add, hw0] at h2
    cases hb : extWord L w 1 <;> simp [hb] at h2 ⊢
  have hz := three_pow_mul_zPreimage L w
  have hdvd : (4 : ℕ) ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) := by
    have h0 : ((3 ^ finOnes L w * (zPreimage L w).val + finWordC L w : ℕ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact add_eq_zero_iff_eq_neg.mpr hz
    have h2L : 2 ^ L ∣ (3 ^ finOnes L w * (zPreimage L w).val + finWordC L w) :=
      (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact (show 4 ∣ 2 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL).trans h2L
  have hc_exact : ∀ k : ℕ, 2 ≤ k →
      wordC k (extWord L w) % 4 = if Even (onesTotal k (extWord L w)) then 1 else 3 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk1 : k = 1
        · subst hk1
          have hc1 : wordC 1 (extWord L w) = 1 := by
            rw [wordC_succ, show wordC 0 (extWord L w) = 0 from rfl, hw0]; simp
          have hm1 : onesTotal 1 (extWord L w) = 1 := by
            rw [onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl, hw0]; simp
          rw [wordC_succ, onesTotal_succ, hc1, hm1, hw1]; norm_num
        · have hih := ih (by omega)
          have h2k : 4 ∣ 2 ^ k := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
          rw [wordC_succ, onesTotal_succ]
          cases hb : extWord L w k
          · simp [hih]
          · simp only [↓reduceIte]
            by_cases he : Even (onesTotal k (extWord L w))
            · have hne : ¬ Even (onesTotal k (extWord L w) + 1) := by
                rcases he with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
              simp only [he, ↓reduceIte] at hih
              simp only [hne, ↓reduceIte]; omega
            · have he' : Even (onesTotal k (extWord L w) + 1) := by
                rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
              simp only [he, ↓reduceIte] at hih
              simp only [he', ↓reduceIte]; omega
  have hce : finWordC L w % 4 = if Even (finOnes L w) then 1 else 3 := hc_exact L hL
  have h3e : ∀ m : ℕ, 3 ^ m % 4 = if Even m then 1 else 3 := by
    intro m; induction m with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ]
        by_cases he : Even k
        · have hne : ¬ Even (k + 1) := by rcases he with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
          simp only [he, ↓reduceIte] at ih; simp only [hne, ↓reduceIte]; omega
        · have he' : Even (k + 1) := by
            rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          simp only [he, ↓reduceIte] at ih; simp only [he', ↓reduceIte]; omega
  have h3m := h3e (finOnes L w)
  have hmod4 : (3 ^ finOnes L w % 4) * ((zPreimage L w).val % 4) % 4 + finWordC L w % 4 ≡ 0 [MOD 4] := by
    rw [Nat.ModEq, Nat.zero_mod]
    have h1 := Nat.mul_mod (3 ^ finOnes L w) (zPreimage L w).val 4
    have h2 := Nat.add_mod (3 ^ finOnes L w * (zPreimage L w).val) (finWordC L w) 4
    omega
  change ((3 ^ finOnes L w % 4) * ((zPreimage L w).val % 4) % 4 + finWordC L w % 4) % 4 = 0 at hmod4
  by_cases he : Even (finOnes L w)
  · simp only [he, ↓reduceIte] at hce h3m; rw [hce, h3m] at hmod4; omega
  · simp only [he, ↓reduceIte] at hce h3m; rw [hce, h3m] at hmod4; omega

/-- **Theorem 3A (`0` Axioms, `Side B`):** Exact `Z_L^{(+1)} ∩ Z_L^{(-1)} = ∅` disjointness
and exact `50/50` real/imaginary Parseval equipartition for all `L ≥ 2`. -/
theorem ballotZSet_disjoint_neg_and_parseval_equipartition {L : ℕ} (hL : 2 ≤ L) :
    (∀ w₁ ∈ ballotFinset 0 0 L, ∀ w₂ ∈ ballotFinset 0 0 L,
      zPreimage L w₁ ≠ -zPreimage L w₂) ∧
    (∑ r : ZMod (2 ^ L), (ballotNu 0 0 L r).re ^ 2 =
      (2 : ℝ) ^ L / (2 * (ballotCount 0 0 L : ℝ))) ∧
    (∑ r : ZMod (2 ^ L), (ballotNu 0 0 L r).im ^ 2 =
      (2 : ℝ) ^ L / (2 * (ballotCount 0 0 L : ℝ))) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hdisj : ∀ w₁ ∈ ballotFinset 0 0 L, ∀ w₂ ∈ ballotFinset 0 0 L,
      zPreimage L w₁ ≠ -zPreimage L w₂ := by
    intro w₁ h1 w₂ h2 heq
    have hm1 := zPreimage_mod_four_eq_three hL h1
    have hm2 := zPreimage_mod_four_eq_three hL h2
    have hz_pos : 0 < (zPreimage L w₂).val := by omega
    have hz_lt : (zPreimage L w₂).val < 2 ^ L := ZMod.val_lt _
    have hneg : (-zPreimage L w₂).val = 2 ^ L - (zPreimage L w₂).val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega : 2 ^ L - (zPreimage L w₂).val < 2 ^ L)]
    have h4L : 4 ∣ 2 ^ L := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL
    have hv := congrArg ZMod.val heq
    rw [hneg] at hv; omega
  have hC_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  have hC_ne : ((ballotCount 0 0 L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  -- Total Parseval: ∑ ‖nu r‖^2 = 2^L / |C_L| (by injectivity of zPreimage on C_L).
  have hpar_tot : ∑ r : ZMod (2 ^ L), ‖ballotNu 0 0 L r‖ ^ 2 =
      (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) := by
    have hsum_c : ((∑ r : ZMod (2 ^ L), ‖ballotNu 0 0 L r‖ ^ 2 : ℝ) : ℂ) =
        ((2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ r : ZMod (2 ^ L),
          ((‖ballotNu 0 0 L r‖ ^ 2 : ℝ) : ℂ) =
          (∑ w₁ ∈ ballotFinset 0 0 L, ∑ w₂ ∈ ballotFinset 0 0 L,
            addCharB L (r * (zPreimage L w₁ - zPreimage L w₂))) / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2 := fun r => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold ballotNu ballotFourierSum
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, map_sum, Finset.sum_mul]
        refine congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2) (Finset.sum_congr rfl fun w₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← addCharB_neg_eq_conj, ← addCharB_add]; congr 1; ring
      rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_div, Finset.sum_comm]
      have hswap : ∀ w₁ ∈ ballotFinset 0 0 L,
          ∑ r : ZMod (2 ^ L), ∑ w₂ ∈ ballotFinset 0 0 L,
            addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) = ((2 ^ L : ℕ) : ℂ) := fun w₁ hw₁ => by
        rw [Finset.sum_comm]
        have hin : ∀ w₂ ∈ ballotFinset 0 0 L,
            ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w₁ - zPreimage L w₂)) =
            if w₂ = w₁ then ((2 ^ L : ℕ) : ℂ) else 0 := fun w₂ _ => by
          rw [sum_addCharB_zmod_eq L]
          by_cases he : w₂ = w₁
          · subst he; simp
          · have hne : zPreimage L w₁ - zPreimage L w₂ ≠ 0 := by
              intro h0; exact he (zPreimage_injective L (sub_eq_zero.mp h0).symm)
            simp [hne, he]
        rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (ballotFinset 0 0 L) w₁]
        simp [hw₁]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
      have hcard : (ballotFinset 0 0 L).card = ballotCount 0 0 L := rfl
      rw [hcard]; push_cast; field_simp [hC_ne]
    exact_mod_cast hsum_c
  -- Difference Parseval: ∑ (nu r)^2 = 0 by Z_L ∩ (-Z_L) = ∅.
  have hpar_sq : ∑ r : ZMod (2 ^ L), (ballotNu 0 0 L r) ^ 2 = 0 := by
    have hterm : ∀ r : ZMod (2 ^ L),
        (ballotNu 0 0 L r) ^ 2 =
        (∑ w₁ ∈ ballotFinset 0 0 L, ∑ w₂ ∈ ballotFinset 0 0 L,
          addCharB L (r * (zPreimage L w₁ + zPreimage L w₂))) / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2 := fun r => by
      unfold ballotNu ballotFourierSum
      rw [div_pow, sq, Finset.sum_mul]
      refine congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ) ^ 2) (Finset.sum_congr rfl fun w₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [← addCharB_add]; congr 1; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_div, Finset.sum_comm]
    have hzero : ∀ w₁ ∈ ballotFinset 0 0 L,
        ∑ r : ZMod (2 ^ L), ∑ w₂ ∈ ballotFinset 0 0 L,
          addCharB L (r * (zPreimage L w₁ + zPreimage L w₂)) = 0 := fun w₁ hw₁ => by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
      rw [sum_addCharB_zmod_eq L]
      have hne : zPreimage L w₁ + zPreimage L w₂ ≠ 0 := by
        intro h0; exact hdisj w₁ hw₁ w₂ hw₂ (eq_neg_of_add_eq_zero_left h0)
      simp [hne]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_div]
  have hre_sq : ∑ r : ZMod (2 ^ L), ((ballotNu 0 0 L r).re ^ 2 - (ballotNu 0 0 L r).im ^ 2) = 0 := by
    have h := congrArg Complex.re hpar_sq
    simp only [Complex.zero_re, Complex.re_sum] at h
    have heq : ∑ r : ZMod (2 ^ L), ((ballotNu 0 0 L r).re ^ 2 - (ballotNu 0 0 L r).im ^ 2) =
        ∑ r : ZMod (2 ^ L), ((ballotNu 0 0 L r) ^ 2).re :=
      Finset.sum_congr rfl fun r _ => by rw [sq, sq, sq, Complex.mul_re]
    rw [heq, h]
  have hsum_norm : ∑ r : ZMod (2 ^ L), ((ballotNu 0 0 L r).re ^ 2 + (ballotNu 0 0 L r).im ^ 2) =
      (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) := by
    have heq : ∑ r : ZMod (2 ^ L), ((ballotNu 0 0 L r).re ^ 2 + (ballotNu 0 0 L r).im ^ 2) =
        ∑ r : ZMod (2 ^ L), ‖ballotNu 0 0 L r‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq, hpar_tot]
  rw [Finset.sum_sub_distrib] at hre_sq
  rw [Finset.sum_add_distrib] at hsum_norm
  have hdiv2 : (2 : ℝ) ^ L / (ballotCount 0 0 L : ℝ) / 2 =
      (2 : ℝ) ^ L / (2 * (ballotCount 0 0 L : ℝ)) := by ring
  refine ⟨hdisj, by linarith, by linarith⟩

/-! ## 3. Universal Origin-Anchored Re/Im Fourier Reflection Barrier (`Side B`) -/

private lemma all_ones_mem_ballotFinset (L : ℕ) : (fun _ : Fin L => true) ∈ ballotFinset 0 0 L := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
  have hones : ∀ k : ℕ, k ≤ L → onesTotal k (extWord L (fun _ => true)) = k := fun k hk => by
    induction k with
    | zero => rfl
    | succ j ih =>
        rw [onesTotal_succ, ih (by omega), show extWord L (fun _ => true) j = true by
          simp [extWord, show j < L by omega]]; simp
  rw [zero_add, zero_add, hones (s.val + 1) (by omega)]
  exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)

private lemma finWordC_all_ones_eq (L : ℕ) :
    finWordC L (fun _ : Fin L => true) + 2 ^ L = 3 ^ L := by
  unfold finWordC
  have h : ∀ k : ℕ, k ≤ L → wordC k (extWord L (fun _ => true)) + 2 ^ k = 3 ^ k := fun k hk => by
    induction k with
    | zero => norm_num [wordC]
    | succ j ih =>
        rw [wordC_succ, show extWord L (fun _ => true) j = true by
          simp [extWord, show j < L by omega]]
        simp only [↓reduceIte, pow_succ]
        have := ih (by omega); omega
  exact h L le_rfl

private lemma zPreimage_all_ones_eq_neg_one' (L : ℕ) :
    zPreimage L (fun _ : Fin L => true) = -1 := by
  have hones : finOnes L (fun _ : Fin L => true) = L := by
    unfold finOnes
    have h : ∀ k : ℕ, k ≤ L → onesTotal k (extWord L (fun _ => true)) = k := fun k hk => by
      induction k with
      | zero => rfl
      | succ j ih =>
          rw [onesTotal_succ, ih (by omega), show extWord L (fun _ => true) j = true by
            simp [extWord, show j < L by omega]]; simp
    exact h L le_rfl
  have hc := finWordC_all_ones_eq L
  have hzero : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ : Fin L => true) * (-1 : ZMod (2 ^ L)) +
      (finWordC L (fun _ : Fin L => true) : ZMod (2 ^ L)) = 0 := by
    rw [hones]
    have hcast : ((finWordC L (fun _ : Fin L => true) + 2 ^ L : ℕ) : ZMod (2 ^ L)) =
        ((3 ^ L : ℕ) : ZMod (2 ^ L)) := congrArg _ hc
    push_cast at hcast
    rw [show (2 : ZMod (2 ^ L)) ^ L = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl,
        ZMod.natCast_self, add_zero] at hcast
    linear_combination hcast
  have hz := three_pow_mul_zPreimage L (fun _ : Fin L => true)
  have hdiff : (3 : ZMod (2 ^ L)) ^ finOnes L (fun _ : Fin L => true) *
      (zPreimage L (fun _ : Fin L => true) - (-1)) = 0 := by linear_combination hz - hzero
  have h3i : (3 : ZMod (2 ^ L))⁻¹ * (3 : ZMod (2 ^ L)) = 1 := by
    rw [mul_comm]; exact three_mul_inv_zmod L
  have hmul := congrArg ((3 : ZMod (2 ^ L))⁻¹ ^ finOnes L (fun _ : Fin L => true) * ·) hdiff
  simp only [mul_zero, ← mul_assoc, ← mul_pow, h3i, one_pow, one_mul] at hmul
  exact sub_eq_zero.mp hmul

/-- **Theorem 3B (`0` Axioms, `Side B` Universal Barrier):** For every `L ≥ 1`, `2 ≤ W ≤ 2^L`,
and every strictly positive probability weight `μ` on `C_L`, the real-part Fourier pairing
has an unconditional floor `≥ μ(1^L) / 2 > 0`, so extinction `muWindowPos = 0` requires
imaginary-part cancellation `-∑_{r ≠ 0} Im(W_hat r) Im(mu_hat r) ≥ μ(1^L) / 2 > 0`. -/
theorem origin_anchored_real_imag_fourier_reflection_barrier
    {L W : ℕ} (hL : 1 ≤ L) (hW2 : 2 ≤ W) (hWL : W ≤ 2 ^ L)
    (μ : (Fin L → Bool) → ℝ)
    (hμ_pos : ∀ w ∈ ballotFinset 0 0 L, 0 < μ w)
    (hμ_sum : ∑ w ∈ ballotFinset 0 0 L, μ w = 1) :
    ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re =
      (muWindowPos L W μ + muWindowNeg L W μ) / 2 ∧
    muWindowPos L W μ =
      ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re -
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im ∧
    μ (fun _ => true) / 2 ≤ (muWindowPos L W μ + muWindowNeg L W μ) / 2 ∧
    0 < μ (fun _ => true) / 2 ∧
    (muWindowPos L W μ = 0 →
      μ (fun _ => true) / 2 ≤
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hexp_pos : (muWindowPos L W μ : ℂ) =
      ∑ r : ZMod (2 ^ L), winPosHat L W r * muHat L μ r := by
    unfold winPosHat muHat
    have hsw : ∑ r : ZMod (2 ^ L),
        ((∑ j ∈ Finset.Ico 1 W, addCharB L (-(r * (j : ZMod (2 ^ L))))) / ((2 ^ L : ℕ) : ℂ)) *
        (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) * addCharB L (r * zPreimage L w)) =
        (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) *
          (∑ j ∈ Finset.Ico 1 W,
            ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w - (j : ZMod (2 ^ L)))))) /
          ((2 ^ L : ℕ) : ℂ) := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      refine congrArg (· / ((2 ^ L : ℕ) : ℂ)) ?_
      have hr : ∀ r : ZMod (2 ^ L),
          (∑ j ∈ Finset.Ico 1 W, addCharB L (-(r * (j : ZMod (2 ^ L))))) *
          (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) * addCharB L (r * zPreimage L w)) =
          ∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) *
            ∑ j ∈ Finset.Ico 1 W, addCharB L (r * (zPreimage L w - (j : ZMod (2 ^ L)))) := fun r => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_left_comm, ← addCharB_add]; congr 2; ring
      rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hsw]
    have hin : ∀ w ∈ ballotFinset 0 0 L,
        ∑ j ∈ Finset.Ico 1 W,
          ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w - (j : ZMod (2 ^ L)))) =
        if 1 ≤ (zPreimage L w).val ∧ (zPreimage L w).val < W then ((2 ^ L : ℕ) : ℂ) else 0 := fun w _ => by
      have hj_eq : ∀ j ∈ Finset.Ico 1 W,
          ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w - (j : ZMod (2 ^ L)))) =
          if j = (zPreimage L w).val then ((2 ^ L : ℕ) : ℂ) else 0 := fun j hj => by
        rw [sum_addCharB_zmod_eq L]
        by_cases he : j = (zPreimage L w).val
        · subst he; simp [ZMod.natCast_zmod_val]
        · have hne : zPreimage L w - (j : ZMod (2 ^ L)) ≠ 0 := by
            intro h0; have hv := congrArg ZMod.val (sub_eq_zero.mp h0)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hWL)] at hv
            exact he hv.symm
          simp [hne, he]
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_ite_eq' (Finset.Ico 1 W) (zPreimage L w).val]
      simp [Finset.mem_Ico]
    rw [Finset.sum_congr rfl fun w hw => by rw [hin w hw]]
    rw [Finset.sum_div]; unfold muWindowPos
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · have : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [mul_div_cancel_right₀ _ this]
    · simp
  have hexp_neg : (muWindowNeg L W μ : ℂ) =
      ∑ r : ZMod (2 ^ L), starRingEnd ℂ (winPosHat L W r) * muHat L μ r := by
    have hconj_w : ∀ r : ZMod (2 ^ L),
        starRingEnd ℂ (winPosHat L W r) =
        (∑ j ∈ Finset.Ico 1 W, addCharB L (r * (j : ZMod (2 ^ L)))) / ((2 ^ L : ℕ) : ℂ) := fun r => by
      unfold winPosHat
      rw [map_div₀, map_natCast, map_sum]
      exact congrArg (· / ((2 ^ L : ℕ) : ℂ)) (Finset.sum_congr rfl fun j _ => by
        rw [← addCharB_neg_eq_conj, neg_neg])
    simp_rw [hconj_w]
    unfold muHat
    have hsw : ∑ r : ZMod (2 ^ L),
        ((∑ j ∈ Finset.Ico 1 W, addCharB L (r * (j : ZMod (2 ^ L)))) / ((2 ^ L : ℕ) : ℂ)) *
        (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) * addCharB L (r * zPreimage L w)) =
        (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) *
          (∑ j ∈ Finset.Ico 1 W,
            ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w + (j : ZMod (2 ^ L)))))) /
          ((2 ^ L : ℕ) : ℂ) := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      refine congrArg (· / ((2 ^ L : ℕ) : ℂ)) ?_
      have hr : ∀ r : ZMod (2 ^ L),
          (∑ j ∈ Finset.Ico 1 W, addCharB L (r * (j : ZMod (2 ^ L)))) *
          (∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) * addCharB L (r * zPreimage L w)) =
          ∑ w ∈ ballotFinset 0 0 L, (μ w : ℂ) *
            ∑ j ∈ Finset.Ico 1 W, addCharB L (r * (zPreimage L w + (j : ZMod (2 ^ L)))) := fun r => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_left_comm, ← addCharB_add]; congr 2; ring
      rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hsw]
    have hin : ∀ w ∈ ballotFinset 0 0 L,
        ∑ j ∈ Finset.Ico 1 W,
          ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w + (j : ZMod (2 ^ L)))) =
        if 1 ≤ (-zPreimage L w).val ∧ (-zPreimage L w).val < W then ((2 ^ L : ℕ) : ℂ) else 0 := fun w _ => by
      have hj_eq : ∀ j ∈ Finset.Ico 1 W,
          ∑ r : ZMod (2 ^ L), addCharB L (r * (zPreimage L w + (j : ZMod (2 ^ L)))) =
          if j = (-zPreimage L w).val then ((2 ^ L : ℕ) : ℂ) else 0 := fun j hj => by
        rw [sum_addCharB_zmod_eq L]
        by_cases he : j = (-zPreimage L w).val
        · subst he; simp [ZMod.natCast_zmod_val]
        · have hne : zPreimage L w + (j : ZMod (2 ^ L)) ≠ 0 := by
            intro h0
            have : (j : ZMod (2 ^ L)) = -zPreimage L w := eq_neg_of_add_eq_zero_right h0
            have hv := congrArg ZMod.val this
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hWL)] at hv
            exact he hv
          simp [hne, he]
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_ite_eq' (Finset.Ico 1 W) (-zPreimage L w).val]
      simp [Finset.mem_Ico]
    rw [Finset.sum_congr rfl fun w hw => by rw [hin w hw]]
    rw [Finset.sum_div]; unfold muWindowNeg
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · have : ((2 ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [mul_div_cancel_right₀ _ this]
    · simp
  have h0_term : (winPosHat L W 0 * muHat L μ 0).re = ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
    have hw0 : winPosHat L W 0 = (((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L : ℂ) := by
      unfold winPosHat; simp [Nat.card_Ico, addCharB_zero]
    have hm0 : muHat L μ 0 = 1 := by
      unfold muHat; simp only [zero_mul, addCharB_zero, mul_one, ← Complex.ofReal_sum, hμ_sum, Complex.ofReal_one]
    rw [hw0, hm0, mul_one]; norm_cast
  have hre_pos : muWindowPos L W μ =
      ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re -
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im := by
    have hsp := Finset.add_sum_erase Finset.univ (fun r => winPosHat L W r * muHat L μ r) (Finset.mem_univ (0 : ZMod (2 ^ L)))
    have h := congrArg Complex.re hexp_pos
    rw [Complex.ofReal_re, ← hsp, Complex.add_re, h0_term, Complex.re_sum] at h
    have hmul : ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r * muHat L μ r).re =
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re -
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => Complex.mul_re _ _
    linarith
  have hre_neg : muWindowNeg L W μ =
      ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im := by
    have h0' : (starRingEnd ℂ (winPosHat L W 0) * muHat L μ 0).re = ((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
      have hw0 : winPosHat L W 0 = (((W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L : ℂ) := by
        unfold winPosHat; simp [Nat.card_Ico, addCharB_zero]
      have hm0 : muHat L μ 0 = 1 := by
        unfold muHat; simp only [zero_mul, addCharB_zero, mul_one, ← Complex.ofReal_sum, hμ_sum, Complex.ofReal_one]
      rw [hw0, hm0, mul_one]; norm_cast
    have hsp := Finset.add_sum_erase Finset.univ (fun r => starRingEnd ℂ (winPosHat L W r) * muHat L μ r) (Finset.mem_univ (0 : ZMod (2 ^ L)))
    have h := congrArg Complex.re hexp_neg
    rw [Complex.ofReal_re, ← hsp, Complex.add_re, h0', Complex.re_sum] at h
    have hmul : ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (starRingEnd ℂ (winPosHat L W r) * muHat L μ r).re =
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).re * (muHat L μ r).re +
        ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (winPosHat L W r).im * (muHat L μ r).im := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have h1_mem_neg : (fun _ : Fin L => true) ∈
      (ballotFinset 0 0 L).filter (fun w => 1 ≤ (-zPreimage L w).val ∧ (-zPreimage L w).val < W) := by
    refine Finset.mem_filter.mpr ⟨all_ones_mem_ballotFinset L, ?_⟩
    rw [zPreimage_all_ones_eq_neg_one', neg_neg]
    have h2L : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    have h1val : (1 : ZMod (2 ^ L)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (a := 1) (n := 2 ^ L) (by omega)
    rw [h1val]; omega
  have hneg_ge : μ (fun _ => true) ≤ muWindowNeg L W μ := by
    unfold muWindowNeg
    exact Finset.single_le_sum (fun w hw => (hμ_pos w (Finset.mem_filter.mp hw).1).le) h1_mem_neg
  have hpos_nn : 0 ≤ muWindowPos L W μ :=
    Finset.sum_nonneg fun w hw => (hμ_pos w (Finset.mem_filter.mp hw).1).le
  have hmu1_pos : 0 < μ (fun _ => true) / 2 := by linarith [hμ_pos _ (all_ones_mem_ballotFinset L)]
  refine ⟨by linarith, hre_pos, by linarith, hmu1_pos, fun hz0 => by linarith⟩

end

end CollatzAnalytic.ReflectionFourierBarrierBase

/- APAF Bioinformatics | ReflectionFourierBarrierBase.lean | Approved | 2026-12-20 -/
