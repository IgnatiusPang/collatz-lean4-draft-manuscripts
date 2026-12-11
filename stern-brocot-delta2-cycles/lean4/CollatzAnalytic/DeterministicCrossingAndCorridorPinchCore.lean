/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeterministicCrossingCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Dual `{2, 3}`-Cofactor Corridor Pinch, Ridout 1957 Hypothesis, & Unconditional `κ = 9` Cap (`Step 4B`)

Formalises Section 4 of Step 4 on top of `CollatzAnalytic.DeterministicCrossingCore`:

1. Re-exports the deterministic crossing barriers, `IsStubbornState`, `corridorQ`, and
   `classC_three_step_cramer_contraction` / `classS_potential_shrink_eight`.
2. **`dual_two_three_cofactor_pinch_inequality` & `ridout_caps_single_stubborn_run_sublinear`:**
   Dual `{2, 3}`-cofactor pinch connecting `corridorQ` to Ridout's 1957 theorem.
3. **`kappa9_unconditional_pure_power_corridor_cap`:** Unconditional `κ = 9` pure-power cap.
-/

namespace CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.TwoLogWuPadeKappa9

export CollatzAnalytic.DeterministicCrossingCore (
  proj3Residue_cast_mul_three_pow
  small_srem_distinct_qline_gap_ge_three
  same_slice_bad27_interblock_gap_ge_six
  tiltedThreeStepMat
  tiltedThreeStepMat_nonneg
  tiltedDPBlock_add_three
  tiltedThreeStepMat_row_sum_le_one
  proj3Residue_step_congruence
  small_srem_no_qjump_of_le_two
  b3_qjump_forces_annulus_and_next_step_exit
  IsStubbornState
  corridorQ
  classC_three_step_cramer_contraction
  classS_potential_shrink_eight
)

/-! ## 4. Dual `{2, 3}`-Cofactor Pinch, Ridout 1957 Hypothesis, & Unconditional `κ = 9` Cap -/

lemma dual_two_three_cofactor_pinch_inequality {L r a ξ_nat : ℕ} (_hrL : 3 * r ≤ L)
    (hξ_pos : 1 ≤ ξ_nat) {q : ℤ} (hq_ne : q ≠ 0)
    (hs_ne : srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) ≠ 0)
    (hcong : (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a) -
      (2 : ℤ) ^ (L - 3 * r) * q = (ξ_nat : ℤ)) :
    let M := L - 3 * r
    let s := srem M (proj3Residue L (ξ_nat : ZMod (2 ^ L)) r a)
    let v := padicValNat 3 s.natAbs
    let w := padicValNat 2 q.natAbs
    let m_s := s / (3 : ℤ) ^ v
    let m_q := q / (2 : ℤ) ^ w
    m_s ≠ 0 ∧ m_q ≠ 0 ∧
      |(3 : ℤ) ^ (a + 1 + v) * m_s - (2 : ℤ) ^ (M + w) * m_q| = (ξ_nat : ℤ) ∧
      corridorQ L r s = (2 : ℝ) ^ M * (3 : ℝ) ^ v / (m_s.natAbs : ℝ) ∧
      (3 : ℝ) ^ v * (m_s.natAbs : ℝ) = (s.natAbs : ℝ) ∧
      (2 : ℝ) ^ M * (m_q.natAbs : ℝ) ≤ (3 : ℝ) ^ (a + 1) * (s.natAbs : ℝ) + (ξ_nat : ℝ) := by
  intro M s v w m_s m_q
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hs_nat_ne : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs_ne
  have hq_nat_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq_ne
  have h3_dvd : (3 : ℤ) ^ v ∣ s := Int.natCast_dvd.mpr (by
    change 3 ^ padicValNat 3 s.natAbs ∣ s.natAbs
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hs_nat_ne).mpr le_rfl)
  have h2_dvd : (2 : ℤ) ^ w ∣ q := Int.natCast_dvd.mpr (by
    change 2 ^ padicValNat 2 q.natAbs ∣ q.natAbs
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hq_nat_ne).mpr le_rfl)
  have hms_eq : (3 : ℤ) ^ v * m_s = s := Int.mul_ediv_cancel' h3_dvd
  have hmq_eq : (2 : ℤ) ^ w * m_q = q := Int.mul_ediv_cancel' h2_dvd
  have hms_ne : m_s ≠ 0 := fun h => by apply hs_ne; change s = 0; rw [← hms_eq, h, mul_zero]
  have hmq_ne : m_q ≠ 0 := fun h => hq_ne (by rw [← hmq_eq, h, mul_zero])
  have hlin : (3 : ℤ) ^ (a + 1 + v) * m_s - (2 : ℤ) ^ (M + w) * m_q = (ξ_nat : ℤ) := by
    calc (3 : ℤ) ^ (a + 1 + v) * m_s - (2 : ℤ) ^ (M + w) * m_q
        = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ v * m_s) - (2 : ℤ) ^ M * ((2 : ℤ) ^ w * m_q) := by
            rw [pow_add, pow_add]; ring
      _ = (3 : ℤ) ^ (a + 1) * s - (2 : ℤ) ^ M * q := by rw [hms_eq, hmq_eq]
      _ = (ξ_nat : ℤ) := hcong
  have habs_lin : |(3 : ℤ) ^ (a + 1 + v) * m_s - (2 : ℤ) ^ (M + w) * m_q| = (ξ_nat : ℤ) := by
    rw [hlin, abs_of_nonneg (by positivity)]
  have hsnat_eq : s.natAbs = 3 ^ v * m_s.natAbs := by
    have h := congrArg Int.natAbs hms_eq; rw [Int.natAbs_mul, show ((3 : ℤ) ^ v).natAbs = 3 ^ v by simp] at h; exact h.symm
  have hsnatR : (s.natAbs : ℝ) = (3 : ℝ) ^ v * (m_s.natAbs : ℝ) := by exact_mod_cast hsnat_eq
  have hQ_eq : corridorQ L r s = (2 : ℝ) ^ M * (3 : ℝ) ^ v / (m_s.natAbs : ℝ) := by
    unfold corridorQ
    have hm_neR : (m_s.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hms_ne
    have h3R : (3 : ℝ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    change (2 : ℝ) ^ M * (9 : ℝ) ^ v / (s.natAbs : ℝ) = _
    rw [hsnatR, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, pow_right_comm, sq]
    field_simp [hm_neR, h3R]
  have hqnat_le : m_q.natAbs ≤ q.natAbs := by
    have hqeq : q.natAbs = 2 ^ w * m_q.natAbs := by
      have h := congrArg Int.natAbs hmq_eq; rw [Int.natAbs_mul, show ((2 : ℤ) ^ w).natAbs = 2 ^ w by simp] at h; exact h.symm
    calc m_q.natAbs = 1 * m_q.natAbs := (one_mul _).symm
      _ ≤ 2 ^ w * m_q.natAbs := Nat.mul_le_mul_right _ (Nat.one_le_pow w 2 (by decide))
      _ = q.natAbs := hqeq.symm
  have h2Mq_le : (2 : ℝ) ^ M * (q.natAbs : ℝ) ≤ (3 : ℝ) ^ (a + 1) * (s.natAbs : ℝ) + (ξ_nat : ℝ) := by
    have hq_int : (2 : ℤ) ^ M * q = (3 : ℤ) ^ (a + 1) * s - (ξ_nat : ℤ) := by linarith
    have htri : |(2 : ℤ) ^ M * q| ≤ |(3 : ℤ) ^ (a + 1) * s| + |(ξ_nat : ℤ)| := by rw [hq_int]; exact abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ M),
      abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1)),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (ξ_nat : ℤ)), ← Int.natCast_natAbs q, ← Int.natCast_natAbs s] at htri
    exact_mod_cast htri
  exact ⟨hms_ne, hmq_ne, habs_lin, hQ_eq, hsnatR.symm,
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hqnat_le) (by positivity)) h2Mq_le⟩

/-- **Verbatim Classical Hypothesis (`Ridout 1957`, Theorem 1 at `α = 1, P = {3}, Q = {2}`):** -/
def RidoutTwoThreePinchHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
    ∀ (m_s m_q : ℤ), m_s ≠ 0 → m_q ≠ 0 → ∀ (A B : ℕ),
      (3 : ℤ) ^ A * m_s ≠ (2 : ℤ) ^ B * m_q →
      (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) * (|m_s| * |m_q| : ℝ)) ≥
        C_ε * (max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|)) ^ (1 - ε)

private lemma pow_eight_le_corridorQ_drop {L r₀ k : ℕ} (ξ : ZMod (2 ^ L)) (hrk : 3 * (r₀ + k) ≤ L)
    (a_fn : ℕ → ℕ) (hstep : ∀ i < k, a_fn (i + 1) - a_fn i ≤ 3 ∧ a_fn i ≤ a_fn (i + 1))
    (hstub : ∀ i < k, IsStubbornState L ξ (r₀ + i) (a_fn i))
    (hne : ∀ i ≤ k, srem (L - 3 * (r₀ + i)) (proj3Residue L ξ (r₀ + i) (a_fn i)) ≠ 0)
    (halign : ∀ i < k,
      srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L ξ (r₀ + (i + 1)) (a_fn (i + 1))) =
        srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L ξ (r₀ + (i + 1)) (a_fn i + (a_fn (i + 1) - a_fn i)))) :
    (8 : ℝ) ^ k * corridorQ L (r₀ + k) (srem (L - 3 * (r₀ + k)) (proj3Residue L ξ (r₀ + k) (a_fn k))) ≤
      corridorQ L r₀ (srem (L - 3 * r₀) (proj3Residue L ξ r₀ (a_fn 0))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_step := classS_potential_shrink_eight ξ (L := L) (r := r₀ + k) (a := a_fn k)
      (b := a_fn (k + 1) - a_fn k) (by omega) (hstep k (Nat.lt_succ_self k)).1
      (hstub k (Nat.lt_succ_self k)) (hne k (Nat.le_succ k))
    have h_shrink : 8 * corridorQ L (r₀ + (k + 1))
        (srem (L - 3 * (r₀ + (k + 1))) (proj3Residue L ξ (r₀ + (k + 1)) (a_fn (k + 1)))) ≤
        corridorQ L (r₀ + k) (srem (L - 3 * (r₀ + k)) (proj3Residue L ξ (r₀ + k) (a_fn k))) := by
      rw [halign k (Nat.lt_succ_self k), show r₀ + (k + 1) = (r₀ + k) + 1 by omega]; exact h_step.2.2.2
    have ih_k := ih (by omega) (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstub i (Nat.lt_succ_of_lt hi)) (fun i hi => hne i (Nat.le_succ_of_le hi))
      (fun i hi => halign i (Nat.lt_succ_of_lt hi))
    calc (8 : ℝ) ^ (k + 1) * corridorQ L (r₀ + (k + 1)) _
        = (8 : ℝ) ^ k * (8 * corridorQ L (r₀ + (k + 1)) _) := by rw [pow_succ]; ring
      _ ≤ (8 : ℝ) ^ k * corridorQ L (r₀ + k) _ := mul_le_mul_of_nonneg_left h_shrink (by positivity)
      _ ≤ corridorQ L r₀ _ := ih_k

private lemma ridout_corridor_arith_helper {C_ε ξ M2 P_val P_eps ms mq : ℝ}
    (hCpos : 0 < C_ε) (_hξ1 : 1 ≤ ξ) (hP_pos : 0 < P_val) (hPeps_pos : 0 < P_eps)
    (hms_pos : 0 < ms) (hM2_nn : 0 ≤ M2)
    (hrid : C_ε * (P_val / P_eps) ≤ ξ * ms * mq)
    (hmq_le : mq * M2 ≤ (ξ + 1) * P_val) :
    M2 / ms ≤ (2 * ξ ^ 2 + 2 * ξ) / C_ε * P_eps := by
  have hPeps_rid : C_ε * P_val ≤ ξ * ms * mq * P_eps :=
    (div_le_iff₀ hPeps_pos).mp (by linarith [mul_div_assoc C_ε P_val P_eps])
  have h1 : C_ε * P_val * M2 ≤ P_eps * (ξ * ms * (mq * M2)) :=
    le_trans (mul_le_mul_of_nonneg_right hPeps_rid hM2_nn) (by ring_nf; rfl)
  have h2 : C_ε * P_val * M2 ≤ P_eps * (ξ * ms * ((ξ + 1) * P_val)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmq_le (by positivity)) hPeps_pos.le)
  have h4 : C_ε * M2 ≤ P_eps * (ξ * (ξ + 1) * ms) := by nlinarith
  have h5 : ξ * (ξ + 1) ≤ 2 * ξ ^ 2 + 2 * ξ := by nlinarith
  rw [div_le_iff₀ hms_pos]
  calc M2 = (C_ε * M2) / C_ε := by field_simp [hCpos.ne']
    _ ≤ (P_eps * ((2 * ξ ^ 2 + 2 * ξ) * ms)) / C_ε :=
        div_le_div_of_nonneg_right (le_trans h4
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hms_pos.le) hPeps_pos.le)) hCpos.le
    _ = (2 * ξ ^ 2 + 2 * ξ) / C_ε * P_eps * ms := by ring

/-- Under `RidoutTwoThreePinchHypothesis`, any contiguous `IsStubbornState` run of length `k`
is capped sublinearly by `8^k * 160 ≤ ((2*ξ^2 + 2*ξ) / C_ε)^2 * 6^(2*ε*(L+1))`. -/
theorem ridout_caps_single_stubborn_run_sublinear (hrid : RidoutTwoThreePinchHypothesis)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {L ξ r₀ k : ℕ} (a_fn : ℕ → ℕ) {q₀ : ℤ},
        3 * (r₀ + k) ≤ L → 1 ≤ ξ → a_fn 0 ≤ 3 * r₀ →
        (∀ i < k, a_fn (i + 1) - a_fn i ≤ 3 ∧ a_fn i ≤ a_fn (i + 1)) →
        (∀ i < k, IsStubbornState L (ξ : ZMod (2 ^ L)) (r₀ + i) (a_fn i)) →
        (∀ i ≤ k, srem (L - 3 * (r₀ + i)) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + i) (a_fn i)) ≠ 0) →
        (∀ i < k, srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + (i + 1)) (a_fn (i + 1))) =
          srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + (i + 1))
            (a_fn i + (a_fn (i + 1) - a_fn i)))) →
        q₀ ≠ 0 →
        (3 : ℤ) ^ (a_fn 0 + 1) * srem (L - 3 * r₀) (proj3Residue L (ξ : ZMod (2 ^ L)) r₀ (a_fn 0)) -
          (2 : ℤ) ^ (L - 3 * r₀) * q₀ = (ξ : ℤ) →
        160 * |srem (L - 3 * (r₀ + k)) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + k) (a_fn k))| ≤
          (2 : ℤ) ^ (L - 3 * (r₀ + k)) →
        (8 : ℝ) ^ k * 160 ≤
          ((2 * (ξ : ℝ) ^ 2 + 2 * (ξ : ℝ)) / C_ε) ^ 2 * (6 : ℝ) ^ (2 * ε * ((L + 1 : ℕ) : ℝ)) := by
  obtain ⟨C_ε, hCpos, hR⟩ := hrid ε hε
  refine ⟨C_ε, hCpos, fun {L ξ r₀ k} a_fn {q₀} hrk hξ1 ha0 hstep hstub hne halign hq0 hcong h160_end => ?_⟩
  let s₀ := srem (L - 3 * r₀) (proj3Residue L (ξ : ZMod (2 ^ L)) r₀ (a_fn 0))
  let s_k := srem (L - 3 * (r₀ + k)) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + k) (a_fn k))
  have hdrop := pow_eight_le_corridorQ_drop (ξ : ZMod (2 ^ L)) hrk a_fn hstep hstub hne halign
  have hQ_end : (160 : ℝ) ≤ corridorQ L (r₀ + k) s_k := by
    unfold corridorQ
    have hsn_pos : (0 : ℝ) < (s_k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (hne k le_rfl)
    have h9ge : (1 : ℝ) ≤ (9 : ℝ) ^ padicValNat 3 s_k.natAbs := one_le_pow₀ (by norm_num)
    have h160Z : 160 * (s_k.natAbs : ℤ) ≤ (2 : ℤ) ^ (L - 3 * (r₀ + k)) := by rw [Int.natCast_natAbs s_k]; exact h160_end
    have h160R : 160 * (s_k.natAbs : ℝ) ≤ (2 : ℝ) ^ (L - 3 * (r₀ + k)) := by exact_mod_cast h160Z
    rw [le_div_iff₀ hsn_pos]; nlinarith
  have hdual := dual_two_three_cofactor_pinch_inequality (L := L) (r := r₀) (a := a_fn 0) (ξ_nat := ξ)
    (by omega) hξ1 hq0 (hne 0 (Nat.zero_le k)) hcong
  rcases hdual with ⟨hms_ne, hmq_ne, habs_lin, hQ0_eq, hs0_nat, hmq_bound⟩
  let M₀ := L - 3 * r₀; let v := padicValNat 3 s₀.natAbs; let w := padicValNat 2 q₀.natAbs
  let m_s := s₀ / (3 : ℤ) ^ v; let m_q := q₀ / (2 : ℤ) ^ w
  change (3 : ℝ) ^ v * (m_s.natAbs : ℝ) = (s₀.natAbs : ℝ) at hs0_nat
  have hP_pos : (0 : ℝ) < (3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)| := by positivity
  have hrid_app := hR m_s m_q hms_ne hmq_ne (a_fn 0 + 1 + v) (M₀ + w) (fun heq => by
    have : (|(3 : ℤ) ^ (a_fn 0 + 1 + v) * m_s - (2 : ℤ) ^ (M₀ + w) * m_q| : ℤ) = 0 := by rw [heq, sub_self, abs_zero]
    rw [habs_lin] at this; omega)
  have hms_absR : |(m_s : ℝ)| = (m_s.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmq_absR : |(m_q : ℝ)| = (m_q.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hrid_real : C_ε * (max ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|)
      ((2 : ℝ) ^ (M₀ + w) * |(m_q : ℝ)|)) ^ (1 - ε) ≤ (ξ : ℝ) * (|(m_s : ℝ)| * |(m_q : ℝ)|) := by
    have hr := hrid_app
    rw [show ((|(3 : ℤ) ^ (a_fn 0 + 1 + v) * m_s - (2 : ℤ) ^ (M₀ + w) * m_q| : ℤ) : ℝ) = (ξ : ℝ) from by exact_mod_cast habs_lin,
      show ((|m_s| : ℤ) : ℝ) * ((|m_q| : ℤ) : ℝ) = |(m_s : ℝ)| * |(m_q : ℝ)| from by rw [Int.cast_abs, Int.cast_abs]] at hr
    exact hr
  have hP_eq : (3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)| = (3 : ℝ) ^ (a_fn 0 + 1) * (s₀.natAbs : ℝ) := by
    rw [pow_add, hms_absR, mul_assoc, hs0_nat]
  have hs_half : 2 * (s₀.natAbs : ℝ) ≤ (2 : ℝ) ^ M₀ := by
    have : 2 * |s₀| ≤ (2 : ℤ) ^ M₀ := abs_two_mul_srem_le _ _
    rw [← Int.natCast_natAbs s₀] at this; exact_mod_cast this
  have hP_le : (3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)| ≤ (6 : ℝ) ^ (L + 1) := by
    rw [hP_eq]
    have hpow3L := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show a_fn 0 + 1 ≤ L + 1 by omega)
    have hpow2L : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (3 : ℝ) ^ (a_fn 0 + 1) * (s₀.natAbs : ℝ) ≤ (3 : ℝ) ^ (L + 1) * (2 : ℝ) ^ (L + 1) :=
          mul_le_mul hpow3L (by linarith) (by positivity) (by positivity)
      _ = (6 : ℝ) ^ (L + 1) := by rw [← mul_pow]; norm_num
  have hrhs_ge : C_ε * (((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) /
      ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ ε) ≤ (ξ : ℝ) * (m_s.natAbs : ℝ) * (m_q.natAbs : ℝ) := by
    have hpow_ge : ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ (1 - ε) ≤
        (max ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ((2 : ℝ) ^ (M₀ + w) * |(m_q : ℝ)|)) ^ (1 - ε) :=
      Real.rpow_le_rpow hP_pos.le (le_max_left _ _) (by linarith)
    have hrpow : ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ (1 - ε) =
        ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) / ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ ε := by
      rw [show (1 : ℝ) - ε = 1 + (-ε) by ring, Real.rpow_add hP_pos, Real.rpow_one, Real.rpow_neg hP_pos.le, div_eq_mul_inv]
    rw [← hrpow, ← hms_absR, ← hmq_absR, mul_assoc (ξ : ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_left hpow_ge hCpos.le) hrid_real
  have hP_eps_le : ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ ε ≤ (6 : ℝ) ^ (ε * ((L + 1 : ℕ) : ℝ)) := by
    calc ((3 : ℝ) ^ (a_fn 0 + 1 + v) * |(m_s : ℝ)|) ^ ε ≤ ((6 : ℝ) ^ (L + 1)) ^ ε := Real.rpow_le_rpow hP_pos.le hP_le hε.le
      _ = ((6 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast]
      _ = (6 : ℝ) ^ (ε * ((L + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
  have hP_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (a_fn 0 + 1) * (s₀.natAbs : ℝ) := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (a_fn 0 + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (s₀.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (hne 0 (Nat.zero_le k))
    nlinarith
  have hmq_le : (m_q.natAbs : ℝ) * (2 : ℝ) ^ M₀ ≤ ((ξ : ℝ) + 1) * ((3 : ℝ) ^ (a_fn 0 + 1) * (s₀.natAbs : ℝ)) := by
    rw [mul_comm]
    have : (ξ : ℝ) ≤ (ξ : ℝ) * ((3 : ℝ) ^ (a_fn 0 + 1) * (s₀.natAbs : ℝ)) := le_mul_of_one_le_right (by positivity) hP_ge1
    linarith [hmq_bound]
  have hms_pos : (0 : ℝ) < (m_s.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hms_ne
  have h2M_div := ridout_corridor_arith_helper hCpos (by exact_mod_cast hξ1)
    (by rw [← hP_eq]; exact hP_pos) (Real.rpow_pos_of_pos hP_pos ε) hms_pos (by positivity)
    (by rw [← hP_eq]; exact hrhs_ge) hmq_le
  have h2M_div_6 : (2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ) ≤
      (2 * (ξ : ℝ) ^ 2 + 2 * (ξ : ℝ)) / C_ε * (6 : ℝ) ^ (ε * ((L + 1 : ℕ) : ℝ)) :=
    le_trans h2M_div (mul_le_mul_of_nonneg_left hP_eps_le (by positivity))
  have hQ0_le_sq : corridorQ L r₀ s₀ ≤ ((2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ)) ^ 2 := by
    rw [hQ0_eq]
    have h3v_le : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ) := by rw [le_div_iff₀ hms_pos, hs0_nat]; linarith
    calc (2 : ℝ) ^ M₀ * (3 : ℝ) ^ v / (m_s.natAbs : ℝ) = (2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ) * (3 : ℝ) ^ v := by ring
      _ ≤ (2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ) * ((2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ)) :=
          mul_le_mul_of_nonneg_left h3v_le (by positivity)
      _ = ((2 : ℝ) ^ M₀ / (m_s.natAbs : ℝ)) ^ 2 := (sq _).symm
  have hsq_le := pow_le_pow_left₀ (by positivity) h2M_div_6 2
  have hrhs_eq : ((2 * (ξ : ℝ) ^ 2 + 2 * (ξ : ℝ)) / C_ε * (6 : ℝ) ^ (ε * ((L + 1 : ℕ) : ℝ))) ^ 2 =
      ((2 * (ξ : ℝ) ^ 2 + 2 * (ξ : ℝ)) / C_ε) ^ 2 * (6 : ℝ) ^ (2 * ε * ((L + 1 : ℕ) : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (ε * ((L + 1 : ℕ) : ℝ))) 2, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h8k_le : (8 : ℝ) ^ k * 160 ≤ corridorQ L r₀ s₀ := le_trans (mul_le_mul_of_nonneg_left hQ_end (by positivity)) hdrop
  linarith

lemma abs_pow3_sub_pow2_ge_kappa9 {C₉ : ℝ} (hmeas : HasTwoLogMeasure 9 C₉)
    (hC1 : 1 ≤ C₉) {A B : ℕ} (hAB : 1 ≤ A ∨ 1 ≤ B) :
    (min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B)) / (C₉ * ((max A B : ℕ) : ℝ) ^ 9) ≤
      |((3 : ℝ) ^ A - (2 : ℝ) ^ B)| := by
  let X := (3 : ℝ) ^ A; let Y := (2 : ℝ) ^ B
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hM_pos : 1 ≤ max A B := by omega
  have hCpos : 0 < C₉ := hmeas.2.1
  have hmax_pos : (0 : ℝ) < C₉ * ((max A B : ℕ) : ℝ) ^ 9 := by positivity
  by_cases hle : A ≤ B
  · have hlog := hmeas.2.2 B A (by omega) hle
    have hmax_eq : max A B = B := Nat.max_eq_right hle
    rw [show (B : ℝ) ^ (9 : ℝ) = (B : ℝ) ^ (9 : ℕ) by norm_cast] at hlog
    rw [hmax_eq]
    have hlog_eq : |(B : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| = |Real.log X - Real.log Y| := by
      dsimp [X, Y]; rw [Real.log_pow, Real.log_pow, abs_sub_comm]
    have h_exp_diff : min X Y * |Real.log X - Real.log Y| ≤ |X - Y| := by
      rcases le_or_gt X Y with hXY | hYX
      · rw [min_eq_left hXY, abs_of_nonpos (sub_nonpos.mpr hXY)]
        have h1 : Real.log Y - Real.log X = Real.log (Y / X) := (Real.log_div hYpos.ne' hXpos.ne').symm
        have h3 := Real.log_le_sub_one_of_pos (div_pos hYpos hXpos)
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hXpos hXY))]
        calc X * -(Real.log X - Real.log Y) = X * Real.log (Y / X) := by rw [← h1]; ring
          _ ≤ X * (Y / X - 1) := mul_le_mul_of_nonneg_left h3 hXpos.le
          _ = -(X - Y) := by field_simp [hXpos.ne']; ring
      · rw [min_eq_right hYX.le, abs_of_nonneg (sub_nonneg.mpr hYX.le)]
        have h1 : Real.log X - Real.log Y = Real.log (X / Y) := (Real.log_div hXpos.ne' hYpos.ne').symm
        have h3 := Real.log_le_sub_one_of_pos (div_pos hXpos hYpos)
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hYpos hYX.le))]
        calc Y * (Real.log X - Real.log Y) = Y * Real.log (X / Y) := by rw [← h1]
          _ ≤ Y * (X / Y - 1) := mul_le_mul_of_nonneg_left h3 hYpos.le
          _ = X - Y := by field_simp [hYpos.ne']
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hdenB_pos : (0 : ℝ) < C₉ * (B : ℝ) ^ 9 := mul_pos hCpos (pow_pos hBpos 9)
    rw [div_le_iff₀ hdenB_pos]
    calc min X Y ≤ min X Y * (|Real.log X - Real.log Y| * (C₉ * (B : ℝ) ^ 9)) :=
          le_mul_of_one_le_right (le_min hXpos.le hYpos.le) (by rw [← hlog_eq]; exact hlog)
      _ = (min X Y * |Real.log X - Real.log Y|) * (C₉ * (B : ℝ) ^ 9) := by ring
      _ ≤ |X - Y| * (C₉ * (B : ℝ) ^ 9) := mul_le_mul_of_nonneg_right h_exp_diff hdenB_pos.le
  · have hBA : B + 1 ≤ A := by omega
    have h3X : 3 * Y ≤ X := by
      have h2B : Y ≤ (3 : ℝ) ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
      calc 3 * Y ≤ 3 * (3 : ℝ) ^ B := by linarith
        _ = (3 : ℝ) ^ (B + 1) := by rw [pow_succ]; ring
        _ ≤ X := pow_le_pow_right₀ (by norm_num) hBA
    have hmin_eq : min X Y = Y := min_eq_right (by linarith)
    have hden_ge1 : (1 : ℝ) ≤ C₉ * ((max A B : ℕ) : ℝ) ^ 9 := by
      have : (1 : ℝ) ≤ ((max A B : ℕ) : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hM_pos)
      nlinarith
    rw [hmin_eq, div_le_iff₀ hmax_pos, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hden_ge1)

/-- **Unconditional `κ = 9` Pure-Power Corridor Cap:**
when `s₀ = ± 3^v` and `q₀ = ± 2^w`, `TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional`
caps `2^(L - 3*r + w)` unconditionally by `2 * (ξ + 1) * C₉ * max(a + 1 + v, L - 3*r + w)^9`. -/
theorem kappa9_unconditional_pure_power_corridor_cap :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {L ξ r a v w : ℕ} {εs εq : ℤ},
        3 * r < L → 1 ≤ ξ → (εs = 1 ∨ εs = -1) → (εq = 1 ∨ εq = -1) →
        srem (L - 3 * r) (proj3Residue L (ξ : ZMod (2 ^ L)) r a) = εs * (3 : ℤ) ^ v →
        (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L (ξ : ZMod (2 ^ L)) r a) -
          (2 : ℤ) ^ (L - 3 * r) * (εq * (2 : ℤ) ^ w) = (ξ : ℤ) →
        (2 : ℝ) ^ (L - 3 * r + w) ≤
          2 * ((ξ : ℝ) + 1) * C₉ * ((max (a + 1 + v) (L - 3 * r + w) : ℕ) : ℝ) ^ 9 := by
  obtain ⟨C₉, hmeas⟩ := CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
  have hC9_ge1 : (1 : ℝ) ≤ C₉ := by
    have h1 := hmeas.2.2 1 1 le_rfl le_rfl
    have hlog32 : Real.log 3 - Real.log 2 ≤ 1 / 2 := by
      have : Real.log 3 - Real.log 2 = Real.log (3 / 2) := (Real.log_div (by norm_num) (by norm_num)).symm
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
    have habs1 : |(1 : ℝ) * Real.log 2 - (1 : ℝ) * Real.log 3| ≤ 1 := by
      rw [one_mul, one_mul, abs_of_neg (sub_neg.mpr (Real.log_lt_log (by norm_num) (by norm_num)))]; linarith
    have h1' : (1 : ℝ) ≤ |(1 : ℝ) * Real.log 2 - (1 : ℝ) * Real.log 3| * C₉ := by simpa using h1
    nlinarith [hmeas.2.1]
  refine ⟨C₉, hmeas.2.1, fun {L ξ r a v w εs εq} hrL hξ1 hεs hεq hs_eq hcong => ?_⟩
  let M := L - 3 * r; let A := a + 1 + v; let B := M + w
  have hlin : εs * (3 : ℤ) ^ A - εq * (2 : ℤ) ^ B = (ξ : ℤ) := by
    calc εs * (3 : ℤ) ^ A - εq * (2 : ℤ) ^ B
        = (3 : ℤ) ^ (a + 1) * (εs * (3 : ℤ) ^ v) - (2 : ℤ) ^ M * (εq * (2 : ℤ) ^ w) := by rw [pow_add, pow_add]; ring
      _ = (ξ : ℤ) := by rw [← hs_eq]; exact hcong
  have hdiff_le : |(3 : ℝ) ^ A - (2 : ℝ) ^ B| ≤ (ξ : ℝ) ∨ (3 : ℝ) ^ A + (2 : ℝ) ^ B = (ξ : ℝ) := by
    rcases hεs with rfl | rfl <;> rcases hεq with rfl | rfl
    · left; have hr : (3 : ℝ) ^ A - (2 : ℝ) ^ B = (ξ : ℝ) := by exact_mod_cast (show (3 : ℤ) ^ A - (2 : ℤ) ^ B = (ξ : ℤ) by linarith)
      rw [hr, abs_of_nonneg (by positivity)]
    · right; exact_mod_cast (show (3 : ℤ) ^ A + (2 : ℤ) ^ B = (ξ : ℤ) by linarith)
    · exfalso; have hpos : (0 : ℤ) < (3 : ℤ) ^ A + (2 : ℤ) ^ B := by positivity
      have hξZ : (0 : ℤ) ≤ (ξ : ℤ) := by positivity
      linarith
    · left; have hr : (3 : ℝ) ^ A - (2 : ℝ) ^ B = -(ξ : ℝ) := by exact_mod_cast (show (3 : ℤ) ^ A - (2 : ℤ) ^ B = -(ξ : ℤ) by linarith)
      rw [hr, abs_neg, abs_of_nonneg (by positivity)]
  have hM_ge1 : 1 ≤ max A B := by omega
  have hM_pos : (0 : ℝ) < ((max A B : ℕ) : ℝ) := by exact_mod_cast hM_ge1
  have hmax_pos : (0 : ℝ) < C₉ * ((max A B : ℕ) : ℝ) ^ 9 := mul_pos hmeas.2.1 (pow_pos hM_pos 9)
  have hC1 : (1 : ℝ) ≤ C₉ * ((max A B : ℕ) : ℝ) ^ 9 := by
    have : (1 : ℝ) ≤ ((max A B : ℕ) : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hM_ge1)
    nlinarith
  rcases hdiff_le with hdiff | hsum
  · have hmin_le := abs_pow3_sub_pow2_ge_kappa9 hmeas hC9_ge1 (A := A) (B := B) (Or.inl (by omega : 1 ≤ A))
    have hmin_bound : min ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) ≤ (ξ : ℝ) * (C₉ * ((max A B : ℕ) : ℝ) ^ 9) :=
      (div_le_iff₀ hmax_pos).mp (le_trans hmin_le hdiff)
    rcases le_or_gt ((3 : ℝ) ^ A) ((2 : ℝ) ^ B) with h32 | h23
    · rw [min_eq_left h32] at hmin_bound
      have h2_le_3 : (2 : ℝ) ^ B ≤ (3 : ℝ) ^ A + (ξ : ℝ) := by have := abs_le.mp hdiff; linarith
      have hξ_le : (ξ : ℝ) ≤ (ξ : ℝ) * (C₉ * ((max A B : ℕ) : ℝ) ^ 9) := le_mul_of_one_le_right (by positivity) hC1
      nlinarith
    · rw [min_eq_right h23.le] at hmin_bound
      nlinarith [hmin_bound]
  · have h2B_le : (2 : ℝ) ^ B ≤ (ξ : ℝ) := by linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ A by positivity]
    have hξ_le : (ξ : ℝ) ≤ (ξ : ℝ) * (C₉ * ((max A B : ℕ) : ℝ) ^ 9) := le_mul_of_one_le_right (by positivity) hC1
    nlinarith

end CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore

-- APAF Bioinformatics | DeterministicCrossingAndCorridorPinchCore.lean | Approved | 2026-12-11
