/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TentCutoffAndFourierInversionBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
import CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
import CollatzAnalytic.LiftedTailSupermartingaleBase
import CollatzAnalytic.LiftedTailVanishingBase

/-!
# Unconditional Post-Horizon Future-Parity Equidistribution on Actual `C_L` (`#613` Base 3B-ii)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`unconditional_lifted_zPreimage_lt_density`:** For every fixed `k ≥ 1` and `u : Fin k → Bool`,
   the density of `w ∈ C_L` with `(zPreimage (L + k) (appendBits L k w u)).val < 2^L` converges
   to `2^{-k}` as `L → ∞`.
2. **`unconditional_z3Output_two_adic_future_parity_equidist`:** For every fixed `k ≥ 1` and
   `c < 2^k`, the density of `w ∈ C_L` with `z3Output L w % 2^k = c` converges to `2^{-k}`.
-/

namespace CollatzAnalytic.FutureParityEquidistBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
open CollatzAnalytic.LiftedTailSupermartingaleBase
open CollatzAnalytic.LiftedTailVanishingBase

/-! ## 1. Interval Tent Cutoff (Reusing `norm_sum_tentCutoff_mul_pow_le`) -/

/-- Interval tent cutoff supported on `[0, W]`: equals `tentCutoff W m z` for `z ≤ W`, else `0`. -/
def intervalTent (W m z : ℕ) : ℝ :=
  if z ≤ W then tentCutoff W m z else 0

private lemma intervalTent_nonneg (W m z : ℕ) : 0 ≤ intervalTent W m z := by
  unfold intervalTent; split_ifs
  · exact tentCutoff_nonneg W m z
  · exact le_rfl

private lemma intervalTent_le_one {W m z : ℕ} (hm : 1 ≤ m) : intervalTent W m z ≤ 1 := by
  unfold intervalTent; split_ifs
  · exact tentCutoff_le_one W m z hm
  · norm_num

private lemma intervalTent_sum_eq {W m N : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ W) (hWN : W ≤ N) :
    ∑ z ∈ Finset.range N, intervalTent W m z = (W : ℝ) - (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub : ∑ z ∈ Finset.range N, intervalTent W m z =
      ∑ z ∈ Finset.range W, tentCutoff W m z := by
    have hsp : ∑ z ∈ Finset.range N, intervalTent W m z =
        ∑ z ∈ Finset.range W, intervalTent W m z := by
      symm
      exact Finset.sum_subset (Finset.range_mono hWN) fun z hz hnz => by
        have hzW : W ≤ z := not_lt.mp (by simpa [Finset.mem_range] using hnz)
        unfold intervalTent
        by_cases heq : z = W
        · subst heq; simp [tentCutoff_self]
        · simp [show ¬ (z ≤ W) by omega]
    rw [hsp]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [intervalTent, (Finset.mem_range.mp hz).le]
  rw [hsub]
  have hsplit : ∑ z ∈ Finset.range W, tentCutoff W m z =
      (∑ z ∈ Finset.range m, tentCutoff W m z) +
      (∑ z ∈ Finset.Ico m (W - m), tentCutoff W m z) +
      (∑ z ∈ Finset.Ico (W - m) W, tentCutoff W m z) := by
    have h1 := Finset.sum_range_add_sum_Ico (fun z => tentCutoff W m z) (by omega : m ≤ W - m)
    have h2 := Finset.sum_Ico_consecutive (fun z => tentCutoff W m z) (by omega : m ≤ W - m) (by omega : W - m ≤ W)
    have h3 := Finset.sum_range_add_sum_Ico (fun z => tentCutoff W m z) (by omega : m ≤ W)
    linarith
  have hleft : ∑ z ∈ Finset.range m, tentCutoff W m z = ((m : ℝ) - 1) / 2 := by
    have : ∀ z ∈ Finset.range m, tentCutoff W m z = (z : ℝ) / (m : ℝ) := fun z hz => by
      have hzm : z < m := Finset.mem_range.mp hz
      unfold tentCutoff; rw [min_eq_left hzm.le, min_eq_left (by omega)]
    rw [Finset.sum_congr rfl this, ← Finset.sum_div]
    have hs : 2 * ∑ z ∈ Finset.range m, (z : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hn : 2 * ∑ z ∈ Finset.range m, z = m * (m - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two m
      have hr : ((2 * ∑ z ∈ Finset.range m, z : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm] at hr; push_cast at hr; exact hr
    field_simp [hm_pos.ne']; linarith
  have hmid : ∑ z ∈ Finset.Ico m (W - m), tentCutoff W m z = (W : ℝ) - 2 * (m : ℝ) := by
    have : ∀ z ∈ Finset.Ico m (W - m), tentCutoff W m z = 1 := fun z hz =>
      tentCutoff_eq_one hm (Finset.mem_Ico.mp hz).1 (by have := (Finset.mem_Ico.mp hz).2; omega)
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    rw [Nat.cast_sub (by omega : m ≤ W - m), Nat.cast_sub (by omega : m ≤ W)]; ring
  have hright : ∑ z ∈ Finset.Ico (W - m) W, tentCutoff W m z = ((m : ℝ) + 1) / 2 := by
    have hbij : ∑ z ∈ Finset.Ico (W - m) W, tentCutoff W m z =
        ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by
      refine Finset.sum_bij (fun z _ => W - z - 1)
        (fun z hz => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hz; omega))
        (fun z1 h1 z2 h2 heq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
        (fun j hj => ⟨W - j - 1, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩) ?_
      intro z hz
      have hlo := (Finset.mem_Ico.mp hz).1
      have hhi := (Finset.mem_Ico.mp hz).2
      unfold tentCutoff
      rw [min_eq_right (by omega : m ≤ z), min_eq_right (by omega : W - z ≤ m)]
      congr 1; exact_mod_cast (by omega : W - z = (W - z - 1) + 1)
    rw [hbij, ← Finset.sum_div]
    have hs : 2 * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      have : ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (∑ j ∈ Finset.range m, (j : ℝ)) + (m : ℝ) := by
        simp [Finset.sum_add_distrib]
      have hn : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two m
      have hr : ((2 * ∑ j ∈ Finset.range m, j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm] at hr; push_cast at hr; linarith
    field_simp [hm_pos.ne']; linarith
  rw [hsplit, hleft, hmid, hright]; ring

private lemma norm_sum_intervalTent_mul_pow_le {W m N : ℕ} {ζ : ℂ}
    (hm : 1 ≤ m) (h2m : 2 * m ≤ W) (hWN : W ≤ N) (hζ_norm : ‖ζ‖ = 1) (hζ_ne : ζ ≠ 1) :
    ‖∑ z ∈ Finset.range N, (intervalTent W m z : ℂ) * ζ ^ z‖ ≤ 4 / ((m : ℝ) * ‖ζ - 1‖ ^ 2) := by
  have heq : ∑ z ∈ Finset.range N, (intervalTent W m z : ℂ) * ζ ^ z =
      ∑ z ∈ Finset.range W, (tentCutoff W m z : ℂ) * ζ ^ z := by
    rw [← Finset.sum_subset (Finset.range_mono hWN) (fun z _ hnz => by
      have hzW : W ≤ z := not_lt.mp (by simpa [Finset.mem_range] using hnz)
      unfold intervalTent
      by_cases hzw : z = W
      · subst hzw; simp [tentCutoff_self]
      · simp [show ¬ (z ≤ W) by omega])]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [intervalTent, (Finset.mem_range.mp hz).le]
  rw [heq]
  exact norm_sum_tentCutoff_mul_pow_le hm h2m hζ_norm hζ_ne

private def signedMod (N : ℕ) (r : ZMod N) : ℤ :=
  let num : ℤ := (r.val : ℤ)
  num - (N : ℤ) * ((num + (N : ℤ) / 2) / (N : ℤ))

private lemma signedMod_props {N : ℕ} (hN : 1 ≤ N) (r : ZMod N) :
    (signedMod N r : ZMod N) = r ∧
    |signedMod N r| ≤ (N : ℤ) / 2 ∧
    (signedMod N r = 0 ↔ r = 0) ∧
    (r ≠ 0 → 4 * ((signedMod N r).natAbs : ℝ) / (N : ℝ) ≤ ‖eReal (-((r.val : ℝ) / (N : ℝ))) - 1‖) := by
  have : NeZero N := ⟨by omega⟩
  have ⟨hchord, hdvd, habs⟩ := norm_eReal_sub_one_ge_signed (q := 1) (N := N) (num := (r.val : ℤ))
    (by decide) hN
  simp only [one_mul] at hchord hdvd habs
  change 4 * (|signedMod N r| : ℝ) / (N : ℝ) ≤ ‖eReal ((r.val : ℝ) / (N : ℝ)) - 1‖ at hchord
  change (N : ℤ) ∣ ((r.val : ℤ) - signedMod N r) at hdvd
  change |signedMod N r| ≤ (N : ℤ) / 2 at habs
  have hcast : (signedMod N r : ZMod N) = r := by
    have h0 : (((r.val : ℤ) - signedMod N r : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact (sub_eq_zero.mp h0).symm
  have hzero : signedMod N r = 0 ↔ r = 0 := by
    constructor
    · intro h0; rw [← hcast, h0, Int.cast_zero]
    · intro hr; subst hr
      have hr0 : (0 : ZMod N).val = 0 := ZMod.val_zero
      have h1 : (signedMod N (0 : ZMod N)).natAbs < N := by
        have hle_N : ((signedMod N (0 : ZMod N)).natAbs : ℤ) ≤ (N : ℤ) / 2 := by
          rw [Int.natCast_natAbs]; exact habs
        omega
      have hdvd0 : (N : ℤ) ∣ signedMod N 0 := by
        have h : (N : ℤ) ∣ -signedMod N 0 := by
          have := hdvd; rw [hr0, Nat.cast_zero, zero_sub] at this; exact this
        exact dvd_neg.mp h
      by_contra hne
      rcases hdvd0 with ⟨t, ht⟩
      have hta : 1 ≤ t.natAbs := Int.natAbs_pos.mpr (fun ht0 => hne (by rw [ht, ht0, mul_zero]))
      have hge : N ≤ (signedMod N 0).natAbs := by
        rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right N hta
      omega
  have hch_neg : r ≠ 0 →
      4 * ((signedMod N r).natAbs : ℝ) / (N : ℝ) ≤ ‖eReal (-((r.val : ℝ) / (N : ℝ))) - 1‖ := by
    intro _
    have hconj : ‖eReal (-((r.val : ℝ) / (N : ℝ))) - 1‖ = ‖eReal ((r.val : ℝ) / (N : ℝ)) - 1‖ := by
      have : eReal (-((r.val : ℝ) / (N : ℝ))) - 1 = starRingEnd ℂ (eReal ((r.val : ℝ) / (N : ℝ)) - 1) := by
        rw [map_sub, map_one]; congr 1; unfold eReal; rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [this, Complex.norm_conj]
    rw [hconj]
    have hda : ((signedMod N r).natAbs : ℝ) = (|signedMod N r| : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hda]; simpa [signedMod] using hchord
  exact ⟨hcast, habs, hzero, hch_neg⟩

private lemma signedMod_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (signedMod N) := fun r1 r2 heq => by
  have h1 := (signedMod_props hN r1).1
  have h2 := (signedMod_props hN r2).1
  rw [← h1, ← h2, heq]

private lemma intervalTent_avg_close {L k W m : ℕ} {ε η : ℝ}
    (_hk : 1 ≤ k) (hε_pos : 0 < ε) (hm_ge1 : 1 ≤ m) (h2m_le : 2 * m ≤ W) (hWN : W ≤ 2 ^ (L + k))
    (hm_ge_half : ε * (2 : ℝ) ^ (L + k) / 2 ≤ (m : ℝ))
    (u : Fin k → Bool) (shift : ZMod (2 ^ (L + k)))
    (M : ℕ) (hM_pos : 1 ≤ M)
    (hpeak : ∀ r : ZMod (2 ^ (L + k)), r ≠ 0 → (signedMod (2 ^ (L + k)) r).natAbs ≤ M →
      ‖liftedTailNu L k u r‖ < η / (6 * (1 / (2 * ε)) * ((2 * M + 1 : ℕ) : ℝ)))
    (htail_lt : 2 * (1 / (2 * ε)) / (M : ℝ) < η / 3) :
    |((∑ w ∈ ballotFinset 0 0 L, intervalTent W m (zPreimage (L + k) (appendBits L k w u) + shift).val) /
        (ballotCount 0 0 L : ℝ)) - ((W : ℝ) - (m : ℝ)) / (2 : ℝ) ^ (L + k)| < η / 2 := by
  have : NeZero (2 ^ (L + k)) := ⟨by positivity⟩
  set C_f : ℝ := 1 / (2 * ε)
  have hCf_pos : 0 < C_f := by positivity
  let f : ZMod (2 ^ (L + k)) → ℂ := fun z => (intervalTent W m (z + shift).val : ℂ)
  let cHat : ZMod (2 ^ (L + k)) → ℂ := fun r =>
    (∑ z : ZMod (2 ^ (L + k)), f z * addCharB (L + k) (-(r * z))) / ((2 ^ (L + k) : ℕ) : ℂ)
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  have hcHat0 : cHat 0 = (((W : ℝ) - (m : ℝ)) / (2 : ℝ) ^ (L + k) : ℝ) := by
    dsimp only [cHat, f]
    simp only [zero_mul, neg_zero, addCharB_zero, mul_one]
    have hbij : ∑ z : ZMod (2 ^ (L + k)), (intervalTent W m (z + shift).val : ℂ) =
        ∑ j ∈ Finset.range (2 ^ (L + k)), (intervalTent W m j : ℂ) := by
      refine Finset.sum_bij (fun z _ => (z + shift).val)
        (fun z _ => Finset.mem_range.mpr (ZMod.val_lt _))
        (fun z1 _ z2 _ h => add_right_cancel (ZMod.val_injective _ h))
        (fun j hj => ⟨(j : ZMod (2 ^ (L + k))) - shift, Finset.mem_univ _, by
          rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Complex.ofReal_sum, intervalTent_sum_eq hm_ge1 h2m_le hWN]
    push_cast; rfl
  have hcHat_bd : ∀ r : ZMod (2 ^ (L + k)), r ≠ 0 →
      ‖cHat r‖ ≤ C_f / (((signedMod (2 ^ (L + k)) r).natAbs : ℝ) ^ 2) := fun r hr => by
    have ⟨_, _, hrz, hch⟩ := signedMod_props (Nat.one_le_pow (L + k) 2 (by decide)) r
    have hch_r := hch hr
    have hdnz : (signedMod (2 ^ (L + k)) r).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (fun h0 => hr (hrz.mp h0))
    set ζ : ℂ := eReal (-((r.val : ℝ) / ((2 ^ (L + k) : ℕ) : ℝ)))
    have hsum_eq : ∑ z : ZMod (2 ^ (L + k)), f z * addCharB (L + k) (-(r * z)) =
        addCharB (L + k) (r * shift) * ∑ j ∈ Finset.range (2 ^ (L + k)), (intervalTent W m j : ℂ) * ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun z _ => (z + shift).val)
        (fun z _ => Finset.mem_range.mpr (ZMod.val_lt _))
        (fun z1 _ z2 _ h => add_right_cancel (ZMod.val_injective _ h))
        (fun j hj => ⟨(j : ZMod (2 ^ (L + k))) - shift, Finset.mem_univ _, by
          rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩) ?_
      intro z _
      dsimp only [f]
      have harg : -(r * z) = r * shift + (-(r * (z + shift))) := by ring
      rw [harg, addCharB_add, show (intervalTent W m (z + shift).val : ℂ) *
          (addCharB (L + k) (r * shift) * addCharB (L + k) (-(r * (z + shift)))) =
          addCharB (L + k) (r * shift) * ((intervalTent W m (z + shift).val : ℂ) *
            addCharB (L + k) (-(r * (z + shift)))) by ring]
      congr 2
      rw [addCharB_neg_mul_eq_eReal]; dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hpos : 0 < 4 * ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) / ((2 ^ (L + k) : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdnz
        positivity
      rw [h1, sub_self, norm_zero] at hch_r; linarith
    have htent := norm_sum_intervalTent_mul_pow_le hm_ge1 h2m_le hWN (norm_eReal _) hζ_ne
    dsimp only [cHat]
    rw [hsum_eq, norm_div, norm_mul, norm_addCharB, one_mul, Complex.norm_natCast]
    have hch_sq : (4 * ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) / ((2 ^ (L + k) : ℕ) : ℝ)) ^ 2 ≤ ‖ζ - 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hch_r 2
    have hNR_pos : (0 : ℝ) < ((2 ^ (L + k) : ℕ) : ℝ) := by positivity
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdR_pos : (0 : ℝ) < ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hdnz
    have hch_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
    have hm_ge' : ε * ((2 ^ (L + k) : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by push_cast; exact hm_ge_half
    generalize ((2 ^ (L + k) : ℕ) : ℝ) = NR at hch_sq hNR_pos hm_ge' ⊢
    generalize (m : ℝ) = mR at htent hmR_pos hm_ge' ⊢
    generalize ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) = dR at hch_sq hdR_pos ⊢
    generalize ‖ζ - 1‖ = ch at htent hch_sq hch_pos ⊢
    generalize ‖∑ j ∈ Finset.range (2 ^ (L + k)), (intervalTent W m j : ℂ) * ζ ^ j‖ = Sn at htent ⊢
    have h1 : Sn / NR ≤ 4 / (NR * mR * ch ^ 2) := by
      refine (div_le_div_of_nonneg_right htent hNR_pos.le).trans_eq ?_
      field_simp [hNR_pos.ne', hmR_pos.ne', hch_pos.ne']
    have h2 : 4 / (NR * mR * ch ^ 2) ≤ NR / (4 * mR * dR ^ 2) := by
      have hden : NR * mR * (4 * dR / NR) ^ 2 ≤ NR * mR * ch ^ 2 :=
        mul_le_mul_of_nonneg_left hch_sq (by positivity)
      refine (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hden).trans_eq ?_
      field_simp [hNR_pos.ne', hmR_pos.ne', hdR_pos.ne']
    have h3 : NR / (4 * mR * dR ^ 2) ≤ C_f / dR ^ 2 := by
      dsimp only [C_f]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4m : 2 * ε * NR ≤ 4 * mR := by linarith
      nlinarith [sq_nonneg dR]
    exact (h1.trans h2).trans h3
  have hf_eq :
      (∑ w ∈ ballotFinset 0 0 L, f (zPreimage (L + k) (appendBits L k w u))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) - cHat 0 =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ (L + k))), cHat r * liftedTailNu L k u r := by
    have hinv : ∀ w, f (zPreimage (L + k) (appendBits L k w u)) =
        ∑ r : ZMod (2 ^ (L + k)), cHat r * addCharB (L + k) (r * zPreimage (L + k) (appendBits L k w u)) :=
      fun w => zmod_fourier_inversion (L + k) f _
    simp_rw [hinv]
    rw [Finset.sum_comm, Finset.sum_div]
    have hnu : ∀ r, (∑ w ∈ ballotFinset 0 0 L,
        cHat r * addCharB (L + k) (r * zPreimage (L + k) (appendBits L k w u))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) = cHat r * liftedTailNu L k u r := fun r => by
      unfold liftedTailNu; rw [← Finset.mul_sum, mul_div_assoc]
    simp_rw [hnu]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2 ^ (L + k))))]
    have hnu0 : liftedTailNu L k u 0 = 1 := by
      unfold liftedTailNu ballotCount
      simp [zero_mul, addCharB_zero, div_self (by exact_mod_cast hcnt_pos.ne' : ((ballotFinset 0 0 L).card : ℂ) ≠ 0)]
    rw [hnu0, mul_one]; ring
  set S_nz := Finset.univ.erase (0 : ZMod (2 ^ (L + k)))
  have hpk : ‖∑ r ∈ S_nz.filter (fun r => (signedMod (2 ^ (L + k)) r).natAbs ≤ M),
      cHat r * liftedTailNu L k u r‖ ≤ η / 6 := by
    set δ_pk : ℝ := η / (6 * C_f * ((2 * M + 1 : ℕ) : ℝ))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ S_nz.filter (fun r => (signedMod (2 ^ (L + k)) r).natAbs ≤ M), ‖cHat r * liftedTailNu L k u r‖
        ≤ ∑ r ∈ S_nz.filter (fun r => (signedMod (2 ^ (L + k)) r).natAbs ≤ M), C_f * δ_pk := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_ne : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
          have hcb := hcHat_bd r hr_ne
          have hdnz : 1 ≤ ((signedMod (2 ^ (L + k)) r).natAbs : ℝ) := by
            exact_mod_cast Int.natAbs_pos.mpr
              (fun h0 => hr_ne ((signedMod_props (Nat.one_le_pow (L + k) 2 (by decide)) r).2.2.1.mp h0))
          have hcb' : ‖cHat r‖ ≤ C_f := hcb.trans (div_le_self hCf_pos.le (by nlinarith))
          have hnu := hpeak r hr_ne (Finset.mem_filter.mp hr).2
          rw [norm_mul]; exact mul_le_mul hcb' hnu.le (norm_nonneg _) hCf_pos.le
      _ ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) * (C_f * δ_pk) := by
          have hη_pos : 0 < η := by
            have h1 : 0 < 2 * C_f / (M : ℝ) :=
              div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
            linarith
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg hCf_pos.le (by dsimp only [δ_pk]; positivity))
          exact_mod_cast Finset.card_le_card_of_injOn (signedMod (2 ^ (L + k)))
            (fun r hr => Finset.mem_Icc.mpr (abs_le.mp (by
              rw [← Int.natCast_natAbs]; exact_mod_cast (Finset.mem_filter.mp hr).2)))
            (fun _ _ _ _ h => signedMod_injective (Nat.one_le_pow (L + k) 2 (by decide)) h)
      _ = η / 6 := by
          rw [Int.card_Icc, show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega]
          dsimp only [δ_pk]
          have h2M1 : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hCf_pos.ne', h2M1]
  have htl : ‖∑ r ∈ S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs),
      cHat r * liftedTailNu L k u r‖ ≤ 2 * C_f / (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs), ‖cHat r * liftedTailNu L k u r‖
        ≤ ∑ r ∈ S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs),
            C_f / (((signedMod (2 ^ (L + k)) r).natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_ne : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
          rw [norm_mul]
          have hnu1 : ‖liftedTailNu L k u r‖ ≤ 1 := by
            rw [liftedTailNu_eq_liftedBallotNu]
            unfold liftedBallotNu liftedBallotSum
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le, div_le_one hcnt_pos]
            exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => (norm_addCharB _ _).le).trans_eq (by simp [ballotCount]))
          exact (mul_le_of_le_one_right (norm_nonneg _) hnu1).trans (hcHat_bd r hr_ne)
      _ ≤ 2 * C_f * ∑ j ∈ Finset.Ioc M (1 * 2 ^ (L + k)), (1 : ℝ) / ((j : ℝ) ^ 2) := by
          have hd_le_all : ∀ r : ZMod (2 ^ (L + k)), (signedMod (2 ^ (L + k)) r).natAbs ≤ 1 * 2 ^ (L + k) := fun r => by
            have habs := (signedMod_props (Nat.one_le_pow (L + k) 2 (by decide)) r).2.1
            have hle_N : ((signedMod (2 ^ (L + k)) r).natAbs : ℤ) ≤ ((2 ^ (L + k) : ℕ) : ℤ) / 2 := by
              rw [Int.natCast_natAbs]; exact habs
            omega
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs))
            (fun r => 0 ≤ signedMod (2 ^ (L + k)) r)
            (fun r => C_f / (((signedMod (2 ^ (L + k)) r).natAbs : ℝ) ^ 2))).symm
          rw [hsp]
          have hp := sum_tail_half_le (q := 1) (N := 2 ^ (L + k)) hCf_pos.le (signedMod (2 ^ (L + k))) hd_le_all
            (S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs ∧ 0 ≤ signedMod (2 ^ (L + k)) r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r1 h1 r2 h2 heq => signedMod_injective (Nat.one_le_pow (L + k) 2 (by decide)) (by
              have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega))
          have hn := sum_tail_half_le (q := 1) (N := 2 ^ (L + k)) hCf_pos.le (signedMod (2 ^ (L + k))) hd_le_all
            (S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs ∧ ¬ 0 ≤ signedMod (2 ^ (L + k)) r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r1 h1 r2 h2 heq => signedMod_injective (Nat.one_le_pow (L + k) 2 (by decide)) (by
              have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega))
          have heq1 : (S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs)).filter
              (fun r => 0 ≤ signedMod (2 ^ (L + k)) r) =
              S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs ∧ 0 ≤ signedMod (2 ^ (L + k)) r) := by
            ext r; simp [Finset.mem_filter, and_assoc]
          have heq2 : (S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs)).filter
              (fun r => ¬ 0 ≤ signedMod (2 ^ (L + k)) r) =
              S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs ∧ ¬ 0 ≤ signedMod (2 ^ (L + k)) r) := by
            ext r; simp [Finset.mem_filter, and_assoc]
          rw [heq1, heq2]; linarith
      _ ≤ 2 * C_f * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (1 * 2 ^ (L + k)) hM_pos) (by positivity)
      _ = 2 * C_f / (M : ℝ) := by ring
  have hreal_eq :
      ‖(∑ w ∈ ballotFinset 0 0 L, f (zPreimage (L + k) (appendBits L k w u))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) - cHat 0‖ =
      |((∑ w ∈ ballotFinset 0 0 L, intervalTent W m (zPreimage (L + k) (appendBits L k w u) + shift).val) /
        (ballotCount 0 0 L : ℝ)) - ((W : ℝ) - (m : ℝ)) / (2 : ℝ) ^ (L + k)| := by
    rw [hcHat0]; dsimp only [f]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← hreal_eq, hf_eq]
  have hsp := (Finset.sum_filter_add_sum_filter_not S_nz
    (fun r => (signedMod (2 ^ (L + k)) r).natAbs ≤ M)
    (fun r => cHat r * liftedTailNu L k u r)).symm
  rw [show S_nz.filter (fun r => ¬ (signedMod (2 ^ (L + k)) r).natAbs ≤ M) =
      S_nz.filter (fun r => M < (signedMod (2 ^ (L + k)) r).natAbs) by ext r; simp [not_le]] at hsp
  rw [hsp]
  have htri := (norm_add_le _ _).trans (add_le_add hpk htl)
  linarith

/-! ## 2. Unconditional `2^{-k}` Lifted-Seed & Future-Parity Equidistribution -/

/-- **Theorem 3C (`0` Axioms):** Unconditional `2^{-k}` density of lifted canonical seeds
`z_{L+k}(w ++ u) < 2^L` directly on actual unweighted `C_L`. -/
theorem unconditional_lifted_zPreimage_lt_density
    {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter
          (fun w => (zPreimage (L + k) (appendBits L k w u)).val < 2 ^ L)).card : ℝ) /
        (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((2 : ℝ) ^ (-(k : ℤ)))) := by
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := min (1 / (8 * (2 : ℝ) ^ k)) (η / 8)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_k : 4 * ε * (2 : ℝ) ^ k ≤ 1 / 2 := by
    have := min_le_left (1 / (8 * (2 : ℝ) ^ k)) (η / 8)
    have hmul := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ k)
    have heq : 1 / (8 * (2 : ℝ) ^ k) * (4 * (2 : ℝ) ^ k) = 1 / 2 := by field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
    linarith
  have hε_η : 3 * ε ≤ η / 2 := by linarith [min_le_right (1 / (8 * (2 : ℝ) ^ k)) (η / 8)]
  set C_f : ℝ := 1 / (2 * ε)
  have hCf_pos : 0 < C_f := by positivity
  set M : ℕ := max 1 (Nat.ceil (6 * C_f / η) + 1)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have htail_lt : 2 * C_f / (M : ℝ) < η / 3 := by
    have hM_gt : 6 * C_f / η < (M : ℝ) := by
      have hc := Nat.le_ceil (6 * C_f / η)
      have hr : (Nat.ceil (6 * C_f / η) : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (6 * C_f / η) + 1)
      linarith
    rw [div_lt_div_iff₀ (by exact_mod_cast hM_pos) (by norm_num : (0 : ℝ) < 3)]
    nlinarith [(div_lt_iff₀ hη).mp hM_gt]
  set δ_pk : ℝ := η / (6 * C_f * ((2 * M + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ_pk := by positivity
  let B_set : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hpeak_ev : ∀ᶠ L : ℕ in Filter.atTop,
      ∀ d ∈ B_set, ‖liftedTailNu L k u (d : ZMod (2 ^ (L + k)))‖ < δ_pk :=
    (Filter.eventually_all_finset B_set).mpr fun d hd =>
      (liftedTailNu_tendsto_zero hk u (Finset.mem_erase.mp hd).1).eventually (gt_mem_nhds hδ_pos)
  have h2top : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ (L + k)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (Filter.tendsto_add_atTop_nat k)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    ((h2top.eventually_ge_atTop (16 / ε)).and hpeak_ev)
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hε2L, hpeak_L⟩ := hL₀ L hL
  have : NeZero (2 ^ (L + k)) := ⟨by positivity⟩
  have hε2L' : (16 : ℝ) ≤ ε * (2 : ℝ) ^ (L + k) := by
    have := (div_le_iff₀ hε_pos).mp hε2L; linarith
  set m : ℕ := Nat.floor (ε * (2 : ℝ) ^ (L + k))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm_le : (m : ℝ) ≤ ε * (2 : ℝ) ^ (L + k) := Nat.floor_le (by positivity)
  have hm_ge_half : ε * (2 : ℝ) ^ (L + k) / 2 ≤ (m : ℝ) := by
    linarith [Nat.sub_one_lt_floor (ε * (2 : ℝ) ^ (L + k))]
  have h2m_le_L : 2 * m ≤ 2 ^ L := by
    have h1 : (2 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ L := by
      have hp : (2 : ℝ) ^ (L + k) = (2 : ℝ) ^ L * (2 : ℝ) ^ k := pow_add 2 L k
      have h2m : (2 : ℝ) * (m : ℝ) ≤ 2 * ε * ((2 : ℝ) ^ L * (2 : ℝ) ^ k) := by
        rw [← hp]; linarith [hm_le]
      have hfac : 2 * ε * (2 : ℝ) ^ k ≤ 1 / 4 := by linarith [hε_k]
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      calc (2 : ℝ) * (m : ℝ) ≤ (2 * ε * (2 : ℝ) ^ k) * (2 : ℝ) ^ L := by linarith
        _ ≤ (1 / 4) * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_right hfac h2L_pos.le
        _ ≤ (2 : ℝ) ^ L := by linarith
    exact_mod_cast h1
  have hW_hi_le : 2 ^ L + 2 * m ≤ 2 ^ (L + k) := by
    have h2k : 2 * 2 ^ L ≤ 2 ^ (L + k) := by
      rw [pow_add]
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      nlinarith only [this, Nat.one_le_pow L 2 (by decide)]
    omega
  have hpeak_r : ∀ r : ZMod (2 ^ (L + k)), r ≠ 0 → (signedMod (2 ^ (L + k)) r).natAbs ≤ M →
      ‖liftedTailNu L k u r‖ < δ_pk := fun r hr hle => by
    have ⟨hcast, _, hrz, _⟩ := signedMod_props (Nat.one_le_pow (L + k) 2 (by decide)) r
    have hnz : signedMod (2 ^ (L + k)) r ≠ 0 := fun h0 => hr (hrz.mp h0)
    have hmem : signedMod (2 ^ (L + k)) r ∈ B_set :=
      Finset.mem_erase.mpr ⟨hnz, Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hle))⟩
    rw [← hcast]; exact hpeak_L _ hmem
  have hlo_avg := intervalTent_avg_close hk hε_pos hm_ge1 h2m_le_L
    (Nat.pow_le_pow_right (by decide) (by omega)) hm_ge_half u 0 M hM_pos hpeak_r htail_lt
  have hhi_avg := intervalTent_avg_close hk hε_pos hm_ge1 (by omega : 2 * m ≤ 2 ^ L + 2 * m)
    hW_hi_le hm_ge_half u (m : ZMod (2 ^ (L + k))) M hM_pos hpeak_r htail_lt
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  set P : ℝ := (((ballotFinset 0 0 L).filter
      (fun w => (zPreimage (L + k) (appendBits L k w u)).val < 2 ^ L)).card : ℝ) /
    (ballotCount 0 0 L : ℝ)
  have hP_ge : (∑ w ∈ ballotFinset 0 0 L,
      intervalTent (2 ^ L) m (zPreimage (L + k) (appendBits L k w u) + 0).val) /
      (ballotCount 0 0 L : ℝ) ≤ P := by
    dsimp only [P]; refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [add_zero]
    split_ifs with hlt
    · exact intervalTent_le_one hm_ge1
    · unfold intervalTent
      by_cases hzw : (zPreimage (L + k) (appendBits L k w u)).val = 2 ^ L
      · simp [hzw, tentCutoff_self]
      · simp [show ¬ ((zPreimage (L + k) (appendBits L k w u)).val ≤ 2 ^ L) by omega]
  have hP_le : P ≤ (∑ w ∈ ballotFinset 0 0 L,
      intervalTent (2 ^ L + 2 * m) m (zPreimage (L + k) (appendBits L k w u) + (m : ZMod (2 ^ (L + k)))).val) /
      (ballotCount 0 0 L : ℝ) := by
    dsimp only [P]; refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hlt
    · have hadd_v : (zPreimage (L + k) (appendBits L k w u) + (m : ZMod (2 ^ (L + k)))).val =
          (zPreimage (L + k) (appendBits L k w u)).val + m := by
        conv_lhs => arg 1; arg 1; rw [← ZMod.natCast_zmod_val (zPreimage (L + k) (appendBits L k w u))]
        rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hadd_v]; unfold intervalTent
      rw [ite_eq_left (by omega : (zPreimage (L + k) (appendBits L k w u)).val + m ≤ 2 ^ L + 2 * m),
        tentCutoff_eq_one hm_ge1 (by omega) (by omega)]
    · exact intervalTent_nonneg _ _ _
  have h2k_eq : (2 : ℝ) ^ L / (2 : ℝ) ^ (L + k) = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [pow_add, zpow_neg, zpow_natCast]
    field_simp [(by positivity : (2 : ℝ) ^ L ≠ 0), (by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hm_div : (m : ℝ) / (2 : ℝ) ^ (L + k) ≤ ε :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L + k))).mpr hm_le
  have hlo_m : ((2 ^ L : ℕ) : ℝ) - (m : ℝ) = (2 : ℝ) ^ L - (m : ℝ) := by push_cast; rfl
  have hhi_m : ((2 ^ L + 2 * m : ℕ) : ℝ) - (m : ℝ) = (2 : ℝ) ^ L + (m : ℝ) := by push_cast; ring
  rw [hlo_m, sub_div, h2k_eq] at hlo_avg
  rw [hhi_m, add_div, h2k_eq] at hhi_avg
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hlo_avg).1]
  · linarith [(abs_lt.mp hhi_avg).2]

/-- **Theorem 3D (`0` Axioms):** Unconditional `2^{-k}` post-horizon future-parity
equidistribution of `z3Output L w % 2^k` directly on actual unweighted `C_L`. -/
theorem unconditional_z3Output_two_adic_future_parity_equidist
    {k c : ℕ} (hk : 1 ≤ k) (hc : c < 2 ^ k) :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => z3Output L w % 2 ^ k = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((2 : ℝ) ^ (-(k : ℤ)))) := by
  let u : Fin k → Bool := parityWordOfNat k c
  have hvan := unconditional_lifted_zPreimage_lt_density hk u
  refine hvan.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  refine congrArg (fun n : ℕ => (n : ℝ) / (ballotCount 0 0 L : ℝ)) (congrArg Finset.card ?_)
  ext w
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hw
  rw [← z3Output_next_bits_iff_lifted_zPreimage_lt hL hk hw u]
  have := parityWordOfNat_eq_iff_mod_eq (k := k) (x := z3Output L w) (y := c) hk
  dsimp only [u]; rwa [Nat.mod_eq_of_lt hc] at this

end

end CollatzAnalytic.FutureParityEquidistBase

/- APAF Bioinformatics | FutureParityEquidistBase.lean | Approved | 2026-12-20 -/
