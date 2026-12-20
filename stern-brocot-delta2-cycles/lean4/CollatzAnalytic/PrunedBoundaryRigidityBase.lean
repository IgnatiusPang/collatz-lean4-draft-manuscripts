/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase

/-!
# Pruned Boundary-Slice `mod 3`/`mod 9` Rigidity & Exact Spike Identity (`#610` Base 4B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the actual
unweighted Collatz strict-ballot tree `C_L`:
At every pruned depth `L ≥ 2` (`isFreeDepth (L - 1) = false`), the boundary slice
`prunedBoundaryFinset L` is non-empty, every member satisfies `z3 ≡ 2 (mod 3)` and
`z3 mod 9 ∈ {2, 8}`, the `mod 9` phase sum satisfies the half-plane lower bound `1 / 2 ≤ ‖S_2‖`,
and every boundary spike `3^{m_0 - d}` equals the exact boundary-slice phase average.

Honest scope: does **not** clear permanent boundary spikes `3^{m_0 - O(1)}` on pruned depths,
cross `#595`'s linear `δ = 0.06` `L^2` ceiling (`96.693%`), or close `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`
on `C_L^{aper}`.
-/

namespace CollatzAnalytic.PrunedBoundaryRigidityBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 3. Theorem 4B: Pruned Boundary-Slice Rigidity & Exact Boundary-Spike Identity -/

/-- The pruned boundary slice: strict-ballot words with minimal `m = ballotMinM L` and final bit `true`. -/
def prunedBoundaryFinset (L : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => finOnes L w = ballotMinM L ∧ extWord L w (L - 1) = true)

lemma not_three_dvd_wordC_of_onesTotal_pos :
    ∀ k : ℕ, ∀ f : ℕ → Bool, 1 ≤ onesTotal k f → ¬ (3 ∣ wordC k f) := by
  intro k f
  induction k with
  | zero => intro h; simp [onesTotal] at h
  | succ k ih =>
      intro h
      rw [onesTotal_succ] at h
      rw [wordC_succ]
      cases hfk : f k with
      | false =>
          rw [hfk, ite_eq_right (by decide : ¬ (false = true)), add_zero] at h
          rw [ite_eq_right (by decide : ¬ (false = true))]
          exact ih h
      | true =>
          simp only [↓reduceIte]
          intro hdvd
          have h2 : 3 ∣ 2 ^ k := (Nat.dvd_add_right (dvd_mul_right 3 _)).mp hdvd
          exact (by norm_num : ¬ (3 ∣ 2)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2)

lemma prunedBoundaryFinset_nonempty {L : ℕ} (hL : 2 ≤ L) (hpruned : isFreeDepth (L - 1) = false) :
    (prunedBoundaryFinset L).Nonempty := by
  let w : Fin L → Bool := fun i =>
    if i.val = 0 then true else decide (ballotMinM i.val < ballotMinM (i.val + 1))
  have hones : ∀ k : ℕ, 1 ≤ k → k ≤ L → onesTotal k (extWord L w) = ballotMinM k := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          rw [onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl, zero_add]
          have hbit : extWord L w 0 = true := by
            simp only [extWord, show 0 < L by omega, ↓reduceDIte]; dsimp only [w]; simp
          rw [hbit]; simp only [↓reduceIte]
          have h1 : ballotMinM 1 = 1 := by
            have := ballotMinM_succ_eq 0
            rw [ballotMinM_zero, isFreeDepth_zero] at this
            simpa using this
          exact h1.symm
        · rw [onesTotal_succ, ih (by omega) (by omega)]
          have hbit : extWord L w k = decide (ballotMinM k < ballotMinM (k + 1)) := by
            simp only [extWord, show k < L by omega, ↓reduceDIte]; dsimp only [w]; simp [hk0]
          rw [hbit]
          have hstep := ballotMinM_succ_eq k
          have hle := ballotMinM_succ_le k
          have hmono := ballotMinM_mono (Nat.le_succ k)
          by_cases hlt : ballotMinM k < ballotMinM (k + 1)
          · simp [hlt]; omega
          · simp [hlt]; omega
  refine ⟨w, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add]
    intro s
    rw [hones (s.val + 1) (by omega) (by omega)]
    exact two_pow_lt_three_pow_ballotMinM (s.val + 1)
  · exact hones L (by omega) le_rfl
  · have hstep := ballotMinM_succ_eq (L - 1)
    have hfree_iff := isFreeDepth_iff (L - 1)
    have hnot_lt : ¬ (2 ^ L < 3 ^ ballotMinM (L - 1)) := by
      rw [show L = (L - 1) + 1 by omega]
      intro hlt; have := hfree_iff.mpr hlt; rw [hpruned] at this; cases this
    have hlt_m : ballotMinM (L - 1) < ballotMinM ((L - 1) + 1) := by
      have hf : ¬ (isFreeDepth (L - 1) = true) := by rw [hpruned]; decide
      rw [hstep, ite_eq_right hf]; omega
    simp only [extWord, show L - 1 < L by omega, ↓reduceDIte]
    dsimp only [w]
    rw [ite_eq_right (show L - 1 ≠ 0 by omega)]
    exact decide_eq_true hlt_m

lemma pruned_boundary_spike_identity {n d : ℕ} (hd : d ≤ ballotMinM (n + 1)) :
    ballotNu 0 0 (n + 1) ((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) =
      (∑ w ∈ prunedBoundaryFinset (n + 1),
        eReal ((z3Output (n + 1) w : ℝ) / (3 : ℝ) ^ d -
          (finWordC (n + 1) w : ℝ) / ((3 : ℝ) ^ d * (2 : ℝ) ^ (n + 1)))) /
        ((ballotCount 0 0 (n + 1) : ℝ) : ℂ) := by
  set comp := (ballotFinset 0 0 (n + 1)) \ prunedBoundaryFinset (n + 1)
  have hcomp_zero : ∑ w ∈ comp,
      addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
        zPreimage (n + 1) w) = 0 := by
    have hclosed : ∀ w ∈ comp, flipLastBit w ∈ comp := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwNot⟩
      have hprev_ge : ballotMinM (n + 1) ≤ onesTotal n (extWord (n + 1) w) := by
        have hfin := (Finset.mem_filter.mp hwB).2 ⟨n, by omega⟩
        have hge : ballotMinM (n + 1) ≤ finOnes (n + 1) w :=
          ballotMinM_le_of_lt (by simpa [finOnes, zero_add] using hfin)
        have hsucc : finOnes (n + 1) w =
            onesTotal n (extWord (n + 1) w) + if extWord (n + 1) w n then 1 else 0 := by
          unfold finOnes; rw [onesTotal_succ]
        by_cases hlast : extWord (n + 1) w n = true
        · by_contra hlt; push Not at hlt
          have heq : finOnes (n + 1) w = ballotMinM (n + 1) := by
            have h1 : finOnes (n + 1) w = onesTotal n (extWord (n + 1) w) + 1 := by
              rw [hsucc, hlast, ite_eq_left rfl]
            omega
          exact hwNot (Finset.mem_filter.mpr ⟨hwB, heq, hlast⟩)
        · have hfalse : extWord (n + 1) w n = false := by
            cases hb : extWord (n + 1) w n <;> simp_all
          rw [hsucc, hfalse] at hge; simp at hge; exact hge
      have ⟨ho_p, _⟩ := flipLastBit_eq_prefix w n le_rfl
      have hfB : flipLastBit w ∈ ballotFinset 0 0 (n + 1) := by
        simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          IsShiftedStrictBallot, zero_add] at hwB ⊢
        intro s
        by_cases hs : s.val < n
        · have ⟨ho_s, _⟩ := flipLastBit_eq_prefix w (s.val + 1) (by omega)
          rw [ho_s]; exact hwB s
        · have hsn : s.val = n := by omega
          rw [hsn, onesTotal_succ, ho_p]
          exact lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM (n + 1))
            (Nat.pow_le_pow_right (by decide) (by omega))
      refine Finset.mem_sdiff.mpr ⟨hfB, fun hmem => ?_⟩
      rcases Finset.mem_filter.mp hmem with ⟨_, hfm, hfbit⟩
      have : finOnes (n + 1) (flipLastBit w) = onesTotal n (extWord (n + 1) w) + 1 := by
        have hfbit' : extWord (n + 1) (flipLastBit w) n = true := by simpa using hfbit
        unfold finOnes; rw [onesTotal_succ, ho_p, hfbit']; simp
      omega
    have hunit : IsUnit ((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) := by
      rw [Nat.cast_pow]
      have h3u : IsUnit ((3 : ZMod (2 ^ (n + 1)))) :=
        ⟨⟨3, (3 : ZMod (2 ^ (n + 1)))⁻¹,
          by simpa using three_pow_mul_inv_zmod (n + 1) 1,
          by rw [mul_comm]; simpa using three_pow_mul_inv_zmod (n + 1) 1⟩, rfl⟩
      exact h3u.pow _
    have hneg : ∑ w ∈ comp,
        addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
          zPreimage (n + 1) w) =
        -∑ w ∈ comp,
          addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
            zPreimage (n + 1) w) := by
      have hbij : ∑ w ∈ comp,
          addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
            zPreimage (n + 1) w) =
          ∑ w ∈ comp,
            addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
              zPreimage (n + 1) (flipLastBit w)) :=
        (Finset.sum_bij (fun w _ => flipLastBit w) hclosed
          (fun w₁ _ w₂ _ h => by
            have := congrArg flipLastBit h
            rwa [flipLastBit_invol, flipLastBit_invol] at this)
          (fun w hw => ⟨flipLastBit w, hclosed w hw, flipLastBit_invol w⟩)
          (fun _ _ => rfl)).symm
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [zPreimage_flipLastBit_sub, mul_add,
        mul_comm _ ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))),
        odd_mul_half_zmod n _ hunit, addCharB_add_half]
    have h2z : (2 : ℂ) * ∑ w ∈ comp,
        addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
          zPreimage (n + 1) w) = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  have hsplit := Finset.sum_sdiff
    (s₁ := prunedBoundaryFinset (n + 1))
    (s₂ := ballotFinset 0 0 (n + 1))
    (f := fun w => addCharB (n + 1)
      (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) * zPreimage (n + 1) w))
    (Finset.filter_subset _ _)
  have hsum_eq : ∑ w ∈ ballotFinset 0 0 (n + 1),
        addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
          zPreimage (n + 1) w) =
      ∑ w ∈ prunedBoundaryFinset (n + 1),
        addCharB (n + 1) (((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) *
          zPreimage (n + 1) w) := by
    rw [← hsplit]
    change ∑ w ∈ comp, _ + _ = _
    rw [hcomp_zero, zero_add]
  unfold ballotNu ballotFourierSum
  rw [hsum_eq]
  refine congrArg (fun x : ℂ => x / ((ballotCount 0 0 (n + 1) : ℝ) : ℂ)) ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  rcases Finset.mem_filter.mp hw with ⟨hwB, hwm, _⟩
  have ⟨hex, _, _, _, _⟩ := z3Output_exact_and_no_wrap (by omega : 1 ≤ n + 1) hwB
  rw [hwm] at hex
  have hch := addCharB_int_mul_zPreimage_eq_eReal (n + 1) (3 ^ (ballotMinM (n + 1) - d) : ℤ) w
  have hcast_eq : ((3 ^ (ballotMinM (n + 1) - d) : ℕ) : ZMod (2 ^ (n + 1))) =
      ((3 ^ (ballotMinM (n + 1) - d) : ℤ) : ZMod (2 ^ (n + 1))) := by push_cast; rfl
  rw [hcast_eq, hch]
  refine congrArg eReal ?_
  have hex_r : (2 : ℝ) ^ (n + 1) * (z3Output (n + 1) w : ℝ) =
      (3 : ℝ) ^ ballotMinM (n + 1) * ((zPreimage (n + 1) w).val : ℝ) + (finWordC (n + 1) w : ℝ) := by
    exact_mod_cast hex
  have h3split : (3 : ℝ) ^ ballotMinM (n + 1) = (3 : ℝ) ^ d * (3 : ℝ) ^ (ballotMinM (n + 1) - d) := by
    rw [← pow_add, show d + (ballotMinM (n + 1) - d) = ballotMinM (n + 1) by omega]
  rw [h3split] at hex_r
  have h3z : (((3 ^ (ballotMinM (n + 1) - d) : ℤ) : ℝ)) = (3 : ℝ) ^ (ballotMinM (n + 1) - d) := by
    push_cast; rfl
  rw [h3z]
  field_simp [show (3 : ℝ) ^ d ≠ 0 by positivity, show (2 : ℝ) ^ (n + 1) ≠ 0 by positivity]
  linarith

/-- **Theorem 4B (`0` Axioms, Pruned Boundary-Slice `mod 3`/`mod 9` Rigidity & Spike Identity):** -/
theorem pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity {L : ℕ}
    (hL : 2 ≤ L) (hpruned : isFreeDepth (L - 1) = false) :
    0 < (prunedBoundaryFinset L).card ∧
    (∀ w ∈ prunedBoundaryFinset L,
      z3Output L w % 3 = 2 ∧ (L ≥ 3 → z3Output L w % 9 = 2 ∨ z3Output L w % 9 = 8)) ∧
    (L ≥ 3 → (1 : ℝ) / 2 ≤
      ‖(∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)) /
        ((prunedBoundaryFinset L).card : ℂ)‖) ∧
    (∀ d : ℕ, d ≤ ballotMinM L →
      ballotNu 0 0 L ((3 ^ (ballotMinM L - d) : ℕ) : ZMod (2 ^ L)) =
        (∑ w ∈ prunedBoundaryFinset L,
          eReal ((z3Output L w : ℝ) / (3 : ℝ) ^ d -
            (finWordC L w : ℝ) / ((3 : ℝ) ^ d * (2 : ℝ) ^ L))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)) := by
  have hne : (prunedBoundaryFinset L).Nonempty := prunedBoundaryFinset_nonempty hL hpruned
  have hcard_pos : 0 < (prunedBoundaryFinset L).card := Finset.card_pos.mpr hne
  have hm0_ge2 : 2 ≤ ballotMinM L := by
    have hgt : 2 ^ L < 3 ^ ballotMinM L := two_pow_lt_three_pow_ballotMinM L
    have h4 : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    by_contra hlt; push Not at hlt
    have : 3 ^ ballotMinM L ≤ 3 := by
      calc 3 ^ ballotMinM L ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 3 := by norm_num
    omega
  have hmod : ∀ w ∈ prunedBoundaryFinset L,
      z3Output L w % 3 = 2 ∧ (L ≥ 3 → z3Output L w % 9 = 2 ∨ z3Output L w % 9 = 8) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwB, hwm, hbit⟩
    have ⟨hex, _, _, _, _⟩ := z3Output_exact_and_no_wrap (by omega : 1 ≤ L) hwB
    rw [hwm] at hex
    have hCeq : finWordC L w = 3 * wordC (L - 1) (extWord L w) + 2 ^ (L - 1) := by
      unfold finWordC
      have hsucc := wordC_succ (L - 1) (extWord L w)
      rw [show (L - 1) + 1 = L by omega, hbit, if_pos rfl] at hsucc
      exact hsucc
    have hones_prev : onesTotal (L - 1) (extWord L w) = ballotMinM L - 1 := by
      have h1 : finOnes L w = onesTotal (L - 1) (extWord L w) + 1 := by
        unfold finOnes
        have hsucc := onesTotal_succ (L - 1) (extWord L w)
        rw [show (L - 1) + 1 = L by omega, hbit] at hsucc
        simpa using hsucc
      omega
    have hndvd3 : ¬ (3 ∣ wordC (L - 1) (extWord L w)) :=
      not_three_dvd_wordC_of_onesTotal_pos (L - 1) (extWord L w) (by omega)
    have hpow_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : 2 ^ ((L - 1) + 1) = 2 * 2 ^ (L - 1) := pow_succ' 2 (L - 1)
      rwa [show (L - 1) + 1 = L by omega] at this
    have hrel : 2 ^ (L - 1) * (2 * z3Output L w) =
        3 ^ ballotMinM L * (zPreimage L w).val + 3 * wordC (L - 1) (extWord L w) + 2 ^ (L - 1) := by
      have h1 : 2 ^ (L - 1) * (2 * z3Output L w) = 2 ^ L * z3Output L w := by
        rw [hpow_eq]; ring
      rw [h1, hex, hCeq]; ring
    have h2_cop_3 : Nat.Coprime (2 ^ (L - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hmod3 : z3Output L w % 3 = 2 := by
      have h3_dvd : 3 ∣ 2 ^ (L - 1) * (2 * z3Output L w - 1) := by
        have hpos_z : 1 ≤ 2 * z3Output L w := by
          have : 0 < z3Output L w := (z3Output_exact_and_no_wrap (by omega : 1 ≤ L) hwB).2.1
          omega
        refine ⟨3 ^ (ballotMinM L - 1) * (zPreimage L w).val + wordC (L - 1) (extWord L w), ?_⟩
        have h3p : 3 ^ ballotMinM L = 3 * 3 ^ (ballotMinM L - 1) := by
          have : 3 ^ ((ballotMinM L - 1) + 1) = 3 * 3 ^ (ballotMinM L - 1) := pow_succ' 3 (ballotMinM L - 1)
          rwa [show (ballotMinM L - 1) + 1 = ballotMinM L by omega] at this
        have hsub_eq : 2 ^ (L - 1) * (2 * z3Output L w - 1) + 2 ^ (L - 1) =
            2 ^ (L - 1) * (2 * z3Output L w) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have : 2 ^ (L - 1) ≤ 2 ^ (L - 1) * (2 * z3Output L w) :=
            Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.sub_add_cancel this
        rw [h3p] at hrel
        linarith
      have h3_lin : 3 ∣ 2 * z3Output L w - 1 := h2_cop_3.symm.dvd_of_dvd_mul_left h3_dvd
      omega
    refine ⟨hmod3, fun _ => ?_⟩
    by_contra hbad
    have hmod9_5 : z3Output L w % 9 = 5 := by omega
    have h9_lin : 9 ∣ 2 * z3Output L w - 1 := by omega
    have h9_lhs : 9 ∣ 2 ^ (L - 1) * (2 * z3Output L w - 1) := dvd_mul_of_dvd_right h9_lin _
    have h9_3m : 9 ∣ 3 ^ ballotMinM L := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ∣ 3 ^ ballotMinM L := Nat.pow_dvd_pow 3 hm0_ge2
    have h9_eq : 2 ^ (L - 1) * (2 * z3Output L w - 1) =
        3 ^ ballotMinM L * (zPreimage L w).val + 3 * wordC (L - 1) (extWord L w) := by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    rw [h9_eq] at h9_lhs
    have h9_3C : 9 ∣ 3 * wordC (L - 1) (extWord L w) :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left h9_3m _)).mp h9_lhs
    rcases h9_3C with ⟨q, hq⟩
    exact hndvd3 ⟨q, by omega⟩
  have hhalf : L ≥ 3 → (1 : ℝ) / 2 ≤
      ‖(∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)) /
        ((prunedBoundaryFinset L).card : ℂ)‖ := fun hL3 => by
    have hrot : ∀ w ∈ prunedBoundaryFinset L,
        (1 : ℝ) / 2 ≤ (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re := by
      intro w hw
      have h9 := (hmod w hw).2 hL3
      rw [← eReal_add]
      have hcos_eq : ∀ x : ℝ, (eReal x).re = Real.cos (2 * Real.pi * x) := fun x => by
        unfold eReal
        rw [show (2 * Real.pi * Complex.I * (x : ℂ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rcases h9 with h2 | h8
      · set q := z3Output L w / 9
        have hz_eq : z3Output L w = 9 * q + 2 := by omega
        have harg : (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = (1 : ℝ) / 6 + ((q : ℤ) : ℝ) := by
          rw [hz_eq]; push_cast; ring
        rw [harg, eReal_add_int, hcos_eq,
          show 2 * Real.pi * (1 / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
      · set q := z3Output L w / 9
        have hz_eq : z3Output L w = 9 * q + 8 := by omega
        have harg : (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = (5 : ℝ) / 6 + ((q : ℤ) : ℝ) := by
          rw [hz_eq]; push_cast; ring
        rw [harg, eReal_add_int, hcos_eq,
          show 2 * Real.pi * (5 / 6) = 2 * Real.pi - Real.pi / 3 by ring,
          Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hcard_r : (0 : ℝ) < ((prunedBoundaryFinset L).card : ℝ) := by exact_mod_cast hcard_pos
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hcard_r]
    calc (1 : ℝ) / 2 * ((prunedBoundaryFinset L).card : ℝ)
        = ∑ _w ∈ prunedBoundaryFinset L, ((1 : ℝ) / 2) := by simp [mul_comm]
      _ ≤ ∑ w ∈ prunedBoundaryFinset L, (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re :=
          Finset.sum_le_sum hrot
      _ = (eReal (-1 / 18) * ∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)).re := by
          rw [Finset.mul_sum, Complex.re_sum]
      _ ≤ ‖eReal (-1 / 18) * ∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)‖ :=
          Complex.re_le_norm _
      _ = ‖∑ w ∈ prunedBoundaryFinset L, eReal ((z3Output L w : ℝ) / 9)‖ := by
          rw [norm_mul, norm_eReal, one_mul]
  have hspike : ∀ d : ℕ, d ≤ ballotMinM L →
      ballotNu 0 0 L ((3 ^ (ballotMinM L - d) : ℕ) : ZMod (2 ^ L)) =
        (∑ w ∈ prunedBoundaryFinset L,
          eReal ((z3Output L w : ℝ) / (3 : ℝ) ^ d -
            (finWordC L w : ℝ) / ((3 : ℝ) ^ d * (2 : ℝ) ^ L))) /
          ((ballotCount 0 0 L : ℝ) : ℂ) := by
    cases L with
    | zero => omega
    | succ n => intro d hd; exact pruned_boundary_spike_identity hd
  exact ⟨hcard_pos, hmod, hhalf, hspike⟩


end

end CollatzAnalytic.PrunedBoundaryRigidityBase

/- APAF Bioinformatics | PrunedBoundaryRigidityBase.lean | Approved | 2026-12-20 -/
