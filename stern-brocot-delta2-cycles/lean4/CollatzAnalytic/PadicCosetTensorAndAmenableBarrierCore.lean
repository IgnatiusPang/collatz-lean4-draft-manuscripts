import CollatzAnalytic.PadicH1CosetTensorEliminationBase
import CollatzAnalytic.PadicCosetExactClosedFormsBase
import CollatzAnalytic.AmenableAffZpTwoStepBarrierBase
import CollatzAnalytic.TwinRootOpNormBarrierCore

/-!
# SB-735 Core: `p`-adic Coset Tensor Elimination, Closed Forms, and Amenable Barrier

Thin packaging core (`<= 300` lines) uniting Modules 1 to 3 (`PadicH1CosetTensorEliminationBase`,
`PadicCosetExactClosedFormsBase`, `AmenableAffZpTwoStepBarrierBase`), bridging
`topDigitEquivariantLift` into `l2PrimH1`, and proving non-vacuity witnesses for `p ∈ {3,5,7,11,13}`.

Honest closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy hubs, zero `sorryAx`, zero `native_decide`.
-/

namespace CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase
open CollatzAnalytic.PadicCosetExactClosedFormsBase
open CollatzAnalytic.AmenableAffZpTwoStepBarrierBase
open CollatzAnalytic.TwinRootOpNormBarrierCore

noncomputable section

/-! ## 1. Bridge from `topDigitEquivariantLift` to `l2PrimH1` -/

/-- Coordinate map `H_1 = 1 + p ℤ/p^M ℤ → ℤ/p^{M-1} ℤ` sending `1 + p z` to `z`. -/
def h1Coord (p M : ℕ) [NeZero (p ^ M)] [NeZero (p ^ (M - 1))]
    (u : h1Subgroup p M) : ZMod (p ^ (M - 1)) :=
  ((((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val / p : ℕ) : ZMod (p ^ (M - 1)))

private lemma h1_val_mod_p {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) [NeZero (p ^ M)]
    (u : h1Subgroup p M) : (((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val) % p = 1 := by
  have hm := (mem_h1Subgroup_iff hM u.1).mp u.2
  have hcast : ((((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val : ℕ) : ZMod p) = (1 : ZMod p) := by
    have h1 : modPCast hM (u.1 : ZMod (p ^ M)) =
        ((((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val : ℕ) : ZMod p) := by
      unfold modPCast; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rwa [← h1]
  have hmod := congrArg ZMod.val hcast
  have hone : (1 : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩; exact ZMod.val_one p
  rw [ZMod.val_natCast, hone] at hmod; exact hmod

private lemma h1Coord_val {p M : ℕ} (hM : 1 ≤ M) [NeZero (p ^ M)] [NeZero (p ^ (M - 1))]
    (u : h1Subgroup p M) : (h1Coord p M u).val = (((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val) / p := by
  have hsp : p ^ M = p * p ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
  unfold h1Coord; rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hsp ▸ ZMod.val_lt _))]

private lemma h1_val_eq {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) [NeZero (p ^ M)] [NeZero (p ^ (M - 1))]
    (u : h1Subgroup p M) : ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val = 1 + p * (h1Coord p M u).val := by
  rw [h1Coord_val hM u]
  have := Nat.div_add_mod ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val p
  rw [h1_val_mod_p hp hM u] at this; omega

/-- Inverse map `ℤ/p^{M-1} ℤ → H_1 = 1 + p ℤ/p^M ℤ` sending `z` to `1 + p z`. -/
def h1FromCoord (p M : ℕ) (hp : p.Prime) (hM : 1 ≤ M) [NeZero (p ^ M)] [NeZero (p ^ (M - 1))]
    (z : ZMod (p ^ (M - 1))) : h1Subgroup p M :=
  have hcop : Nat.Coprime (1 + p * z.val) (p ^ M) :=
    (hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_dvd_of_pos_of_lt one_pos hp.one_lt ((Nat.dvd_add_left (dvd_mul_right p z.val)).mp hd)).symm.pow_right M
  ⟨ZMod.unitOfCoprime (1 + p * z.val) hcop, (mem_h1Subgroup_iff hM _).mpr <| by
    unfold modPCast; rw [ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]⟩

private lemma h1FromCoord_val {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    [NeZero (p ^ M)] [NeZero (p ^ (M - 1))] (z : ZMod (p ^ (M - 1))) :
    ((h1FromCoord p M hp hM z : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val = 1 + p * z.val := by
  have hz : z.val < p ^ (M - 1) := ZMod.val_lt z
  have hsp : p ^ M = p * p ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
  have hlt : 1 + p * z.val < p ^ M := by
    have hp1 : p * (z.val + 1) ≤ p * p ^ (M - 1) := Nat.mul_le_mul_left p (by omega)
    linarith [hsp, hp.one_lt]
  unfold h1FromCoord; simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]

/-- Explicit bijection `H_1 ≃ ℤ/p^{M-1} ℤ`. -/
def h1CoordEquiv (p M : ℕ) (hp : p.Prime) (hM : 1 ≤ M) [NeZero (p ^ M)] [NeZero (p ^ (M - 1))] :
    h1Subgroup p M ≃ ZMod (p ^ (M - 1)) where
  toFun := h1Coord p M
  invFun := h1FromCoord p M hp hM
  left_inv u := by
    apply Subtype.ext; apply Units.ext; apply ZMod.val_injective
    rw [h1FromCoord_val hp hM, h1_val_eq hp hM]
  right_inv z := by
    apply ZMod.val_injective
    rw [h1Coord_val hM, h1FromCoord_val hp hM, add_comm, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt hp.one_lt, add_zero]

private lemma baseCoord_val_eq {p M : ℕ} (_hM : 2 ≤ M)
    [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] (z : ZMod (p ^ (M - 1))) :
    (baseCoord p M z).val = z.val % p ^ (M - 2) := by
  unfold baseCoord; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private lemma sum_base_fibre_eq_top_digit_sum {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))]
    (zb : ZMod (p ^ (M - 2))) (g : ZMod (p ^ (M - 1)) → ℂ) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ (M - 1)) => baseCoord p M z = zb), g z =
      ∑ t : ZMod p, g (combineCoord p M zb t) := by
  refine (Finset.sum_bij (fun (t : ZMod p) _ => combineCoord p M zb t)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, baseCoord_combineCoord hM zb t⟩)
    (fun t₁ _ t₂ _ h => by rw [← topDigit_combineCoord hp hM zb t₁, h, topDigit_combineCoord hp hM zb t₂])
    (fun z hz => ⟨topDigit p M z, Finset.mem_univ _, by
      rw [← (Finset.mem_filter.mp hz).2, combineCoord_base_top hM]⟩)
    (fun _ _ => rfl)).symm

/-- **Bridge theorem:** pulling back Module 3's `topDigitEquivariantLift` along `h1Coord`
lands in Module 1's primitive subspace `l2PrimH1 p M` for every prime `p` and every `M ≥ 2`. -/
theorem topDigitEquivariantLift_mem_l2PrimH1 {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] [NeZero (p ^ M)]
    (fBase : ZMod (p ^ (M - 2)) → ℂ) (phase : ZMod (p ^ (M - 2)) → (ZMod p)ˣ) :
    l2PrimH1 p M (fun u => topDigitEquivariantLift p M fBase phase (h1Coord p M u)) := by
  unfold l2PrimH1
  by_cases hM3 : 3 ≤ M
  · rw [dite_eq_left hM3]; intro h₀
    by_cases h1 : (h₀ : ZMod (p ^ (M - 1))).val % p = 1
    · set zb : ZMod (p ^ (M - 2)) := (((h₀ : ZMod (p ^ (M - 1))).val / p : ℕ) : ZMod (p ^ (M - 2)))
      have hsp1 : p ^ (M - 1) = p * p ^ (M - 2) := by
        conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ, mul_comm]
      have hzb_val : zb.val = (h₀ : ZMod (p ^ (M - 1))).val / p :=
        ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hsp1 ▸ ZMod.val_lt (h₀ : ZMod (p ^ (M - 1)))))
      have hmem_iff : ∀ u : h1Subgroup p M,
          (ZMod.cast ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) : ZMod (p ^ (M - 1))) = (h₀ : ZMod (p ^ (M - 1))) ↔
            baseCoord p M (h1Coord p M u) = zb := fun u => by
        have hcast_val :
            (ZMod.cast ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) : ZMod (p ^ (M - 1))).val =
              ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val % p ^ (M - 1) := by
          rw [ZMod.cast_eq_val, ZMod.val_natCast]
        have hu_mod : ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)).val % p ^ (M - 1) =
            1 + p * ((h1Coord p M u).val % p ^ (M - 2)) := by
          rw [h1_val_eq hp (by omega) u]; set a := (h1Coord p M u).val; set B := p ^ (M - 2)
          have hq := Nat.div_add_mod a B
          have hlt : 1 + p * (a % B) < p * B := by
            have hm : p * (a % B + 1) ≤ p * B := Nat.mul_le_mul_left p (Nat.mod_lt a (pow_pos hp.pos (M - 2)))
            linarith [hp.one_lt]
          have heq : 1 + p * a = (1 + p * (a % B)) + (p * B) * (a / B) := by
            calc 1 + p * a = 1 + p * (B * (a / B) + a % B) := by rw [hq]
              _ = _ := by ring
          rw [hsp1, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hh0_eq : (h₀ : ZMod (p ^ (M - 1))).val = 1 + p * zb.val := by
          rw [hzb_val]; have := Nat.div_add_mod (h₀ : ZMod (p ^ (M - 1))).val p; rw [h1] at this; omega
        constructor
        · intro heq
          have hv := congrArg ZMod.val heq; rw [hcast_val, hu_mod, hh0_eq] at hv
          apply ZMod.val_injective; rw [baseCoord_val_eq hM]
          exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hv)
        · intro hb
          apply ZMod.val_injective; rw [hcast_val, hu_mod, hh0_eq, ← baseCoord_val_eq hM, hb]
      calc ∑ u ∈ Finset.univ.filter (fun u : h1Subgroup p M =>
              (ZMod.cast ((u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) : ZMod (p ^ (M - 1))) = (h₀ : ZMod (p ^ (M - 1)))),
              topDigitEquivariantLift p M fBase phase (h1Coord p M u)
          = ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ (M - 1)) => baseCoord p M z = zb),
              topDigitEquivariantLift p M fBase phase z :=
            Finset.sum_bij (fun u _ => h1Coord p M u)
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff u).mp (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h => (h1CoordEquiv p M hp (by omega)).injective h)
              (fun z hz => ⟨(h1CoordEquiv p M hp (by omega)).symm z,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr <| by
                  change baseCoord p M ((h1CoordEquiv p M hp (by omega)) ((h1CoordEquiv p M hp (by omega)).symm z)) = zb
                  rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩,
                (h1CoordEquiv p M hp (by omega)).apply_symm_apply z⟩)
              (fun _ _ => rfl)
        _ = ∑ t : ZMod p, topDigitEquivariantLift p M fBase phase (combineCoord p M zb t) :=
            sum_base_fibre_eq_top_digit_sum hp hM zb _
        _ = 0 := topDigitPrimSumEqZero hp hM fBase phase zb
    · refine Finset.sum_eq_zero fun u hu => False.elim <| h1 ?_
      have heq := congrArg ZMod.val (Finset.mem_filter.mp hu).2
      rw [ZMod.cast_eq_val, ZMod.val_natCast] at heq
      rw [← heq, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : M - 1 ≠ 0)), h1_val_mod_p hp (by omega) u]
  · rw [dite_eq_right hM3]; have hM2 : M = 2 := by omega
    subst hM2
    calc ∑ u : h1Subgroup p 2, topDigitEquivariantLift p 2 fBase phase (h1Coord p 2 u)
        = ∑ z : ZMod (p ^ 1), topDigitEquivariantLift p 2 fBase phase z :=
          Equiv.sum_comp (h1CoordEquiv p 2 hp (by decide)) _
      _ = ∑ t : ZMod p, topDigitEquivariantLift p 2 fBase phase (combineCoord p 2 0 t) := by
          have hss : ∀ z : ZMod (p ^ 1), baseCoord p 2 z = 0 := fun z => by
            apply ZMod.val_injective; change (baseCoord p 2 z).val = (0 : ZMod 1).val
            have := ZMod.val_lt (baseCoord p 2 z); rw [ZMod.val_zero]
            change (baseCoord p 2 z).val < 1 at this; omega
          rw [← sum_base_fibre_eq_top_digit_sum hp (by decide) 0,
            Finset.filter_true_of_mem fun z _ => hss z]
      _ = 0 := topDigitPrimSumEqZero hp (by decide) fBase phase 0

/-! ## 2. Concrete Non-Vacuity Witnesses (`p = 3, 5, 7, 11, 13`) -/

/-- Witness `p = 3`: closed form `bCoset = w/(1+w²)`, `M = 3` attainment, `μ_am - L_H2^wc = 27/34 < 1`. -/
theorem sb735_nonvacuity_witness_p3 :
    ordTwoModPow 3 1 (by decide) = 2 ∧
    (∀ {r : ℕ}, ¬ 3 ∣ r → ∀ w : ℝ, bCoset 3 r (by decide) w = w / (1 + w ^ 2)) ∧
    (∀ {w : ℝ}, 0 < w → w < 1 → ∃ f : (ZMod (3 ^ 2))ˣ → ℂ, inVM 3 2 f ∧
      0 < haarNormSq (kpOp 3 1 2 (by decide) (by decide) (by decide) w f) ∧
      shiftAutocorrRho 3 1 3 2 (kpOp 3 1 2 (by decide) (by decide) (by decide) w f) = ((w / (1 + w ^ 2) : ℝ) : ℂ)) ∧
    amMuH1 3 (by decide) ((1 : ℝ) / 2) = 9 / 7 ∧
    amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) = 27 / 34 ∧
    amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) < 1 :=
  ⟨ordTwoModPow_three_one, fun hr w => bCoset_three_eq_w_div_one_add_sq hr w,
    fun hw0 hw1 => eta_m_three_attained_at_m3 hw0 hw1,
    mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.1.1,
    mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.1.2.1,
    mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.1.2.2⟩

/-- Witness `p = 5`: `μ_am - L_H2^wc > 1`, twin-root `d₁` lower bound, `u(5) ≥ 6/5`. -/
theorem sb735_nonvacuity_witness_p5 :
    1 < amMuH1 5 (by decide) (twinWeightW 5) - h2ProjLossWC 5 (twinWeightW 5) (amMuH1 5 (by decide) (twinWeightW 5)) ∧
    cothHalfOverTwo < twinBoundD 5 (ordTwoModPow 5 1 (by decide)) ∧ 1 + 1 / (5 : ℝ) ≤ twinU 5 :=
  ⟨mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.2.1, twinBoundD1_gt_coth_half_all_odd_p_ge_five (by decide) (by decide) (by decide), twinRoot_u_lower_ge_one_add_inv_p (by decide)⟩

/-- Witness `p = 7`: exact cubic closed form `bCoset 7 r w` and `C_2 < 1`. -/
theorem sb735_nonvacuity_witness_p7 :
    ordTwoModPow 7 1 (by decide) = 3 ∧
    (∀ w : ℝ, bCoset 7 1 (by decide) w = w ^ 3 / (1 + w ^ 2 + w ^ 4)) ∧
    (∀ w : ℝ, bCoset 7 2 (by decide) w = w / (1 + w ^ 2 + w ^ 4)) ∧
    (∀ w : ℝ, bCoset 7 3 (by decide) w = w ^ 2 / (1 + w ^ 2 + w ^ 4)) ∧
    cTwoConst 7 (twinWeightW 7) < 1 :=
  ⟨ordTwoModPow_seven_one,
    fun w => by simpa using bCoset_seven_exact_by_r (r := 1) (by decide) w,
    fun w => by simpa using bCoset_seven_exact_by_r (r := 2) (by decide) w,
    fun w => by simpa using bCoset_seven_exact_by_r (r := 3) (by decide) w,
    cTwoConst_twin_lt_one_all_p_ge_seven (by decide) (by decide)⟩

/-- Witness `p = 11`: `μ_am - L_H2^wc > 1`, `C_2 < 1`, and `u(11) ≥ 1 + 1/11`. -/
theorem sb735_nonvacuity_witness_p11 :
    1 < amMuH1 11 (by decide) (twinWeightW 11) - h2ProjLossWC 11 (twinWeightW 11) (amMuH1 11 (by decide) (twinWeightW 11)) ∧
    cTwoConst 11 (twinWeightW 11) < 1 ∧ 1 + 1 / (11 : ℝ) ≤ twinU 11 :=
  ⟨mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.2.2.1, cTwoConst_twin_lt_one_all_p_ge_seven (by decide) (by decide), twinRoot_u_lower_ge_one_add_inv_p (by decide)⟩

/-- Witness `p = 13`: `μ_am - L_H2^wc > 1`, `C_2 < 1`, and `u(13) ≥ 1 + 1/13`. -/
theorem sb735_nonvacuity_witness_p13 :
    1 < amMuH1 13 (by decide) (twinWeightW 13) - h2ProjLossWC 13 (twinWeightW 13) (amMuH1 13 (by decide) (twinWeightW 13)) ∧
    cTwoConst 13 (twinWeightW 13) < 1 ∧ 1 + 1 / (13 : ℝ) ≤ twinU 13 :=
  ⟨mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses.2.2.2, cTwoConst_twin_lt_one_all_p_ge_seven (by decide) (by decide), twinRoot_u_lower_ge_one_add_inv_p (by decide)⟩

/-! ## 3. Principal SB-735 Bundled Theorem -/

/-- **SB-735 Principal Theorem:** bundles Modules 1 to 3, the `topDigitEquivariantLift` bridge
into `l2PrimH1`, and the `p = 3` vs `p = 5, 11, 13` threshold separation.
Honest posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem padic_coset_tensor_and_amenable_barrier_core :
    amenableBarrierF 0 = 1 ∧
    (∀ u : ℝ, HasDerivAt amenableBarrierF (1 / 2 * (Real.tanh (u / 2)) ^ 2) u) ∧
    (∀ {u : ℝ}, 0 < u → 1 < amenableBarrierF u) ∧
    (amenableBarrierF 1 = (Real.exp 1 + 5) / (2 * (Real.exp 1 + 1)) ∧ 1 < amenableBarrierF 1) ∧
    (continuumVSeq 1 = 1 ∧ continuumVSeq 2 = amenableBarrierF 1 ∧
      (∀ {k : ℕ}, 1 ≤ k →
        continuumVSeq (k + 1) = 1 + continuumVSeq k / 2 - Real.tanh (1 / 2) ∧
        0 < continuumVSeq k ∧ continuumVSeq k < continuumVInf ∧
        1 < continuumVSeq (k + 1) / continuumVSeq k ∧
        continuumVSeq (k + 1) / continuumVSeq k = 1 / 2 + 2 / ((Real.exp 1 + 1) * continuumVSeq k))) ∧
    (∀ {p M : ℕ} (_hp : p.Prime) (_hM : 2 ≤ M) [NeZero (p ^ (M - 1))] (g₁ g₂ g₃ : AffZMod (p ^ (M - 1))),
      AffZMod.comm (AffZMod.comm g₁ g₂) (AffZMod.comm g₁ g₃) = AffZMod.idMap) ∧
    (∀ {p M : ℕ} (_hp : p.Prime) (_hM : 2 ≤ M)
      [NeZero p] [NeZero (p ^ (M - 1))] [NeZero (p ^ (M - 2))] [NeZero (p ^ M)]
      (fBase : ZMod (p ^ (M - 2)) → ℂ) (phase : ZMod (p ^ (M - 2)) → (ZMod p)ˣ),
      l2PrimH1 p M (fun u => topDigitEquivariantLift p M fBase phase (h1Coord p M u))) ∧
    (∀ {p d₁ : ℕ}, 1 ≤ p → 1 ≤ d₁ → ∀ {w : ℝ}, 0 < w → w < 1 →
      let q := w ^ d₁; let phi : Fin p → ℝ := fun _ => (Real.sqrt (p : ℝ))⁻¹
      let deltaPhi : Fin p → ℝ := fun j => ((1 - q) / (1 - q ^ p)) * (Real.sqrt (p : ℝ))⁻¹ * q ^ (j : ℕ)
      (∑ j : Fin p, (deltaPhi j) ^ 2 = deltaSqTh p d₁ w) ∧
      (∑ j : Fin p, phi j * deltaPhi j = 1 / (p : ℝ)) ∧
      (∑ j : Fin p, (phi j - deltaPhi j) ^ 2 = normTildeSqTh p d₁ w)) ∧
    (∀ {p m : ℕ} [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (hp : p.Prime) (hp_odd : p % 2 = 1) (hc1 : ¬ ((p : ℤ) ∣ 1)) (r : ℕ) {w : ℝ}, 0 < w → ∀ f : (ZMod (p ^ m))ˣ → ℂ, 0 < haarNormSq (kpOp p 1 m hp hp_odd hc1 w f) → ‖shiftAutocorrRho p 1 (m + 1) (r * ordTwoModPow p 1 hp_odd) (kpOp p 1 m hp hp_odd hc1 w f)‖ ≤ bCoset p r hp_odd w) ∧
    (∀ {r : ℕ}, ¬ 3 ∣ r → ∀ w : ℝ, bCoset 3 r (by decide) w = w / (1 + w ^ 2)) ∧
    (∀ {r : ℕ}, ¬ 7 ∣ r → ∀ {w : ℝ}, 0 < w → w ≤ 1 → bCoset 7 r (by decide) w ≤ w / (1 + w ^ 2 + w ^ 4)) ∧
    ((amMuH1 3 (by decide) ((1 : ℝ) / 2) = 9 / 7 ∧
        amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) = 27 / 34 ∧
        amMuH1 3 (by decide) ((1 : ℝ) / 2) - h2ProjLossWC 3 ((1 : ℝ) / 2) (amMuH1 3 (by decide) ((1 : ℝ) / 2)) < 1) ∧
      (1 < amMuH1 5 (by decide) (twinWeightW 5) - h2ProjLossWC 5 (twinWeightW 5) (amMuH1 5 (by decide) (twinWeightW 5))) ∧
      (1 < amMuH1 11 (by decide) (twinWeightW 11) - h2ProjLossWC 11 (twinWeightW 11) (amMuH1 11 (by decide) (twinWeightW 11))) ∧
      (1 < amMuH1 13 (by decide) (twinWeightW 13) - h2ProjLossWC 13 (twinWeightW 13) (amMuH1 13 (by decide) (twinWeightW 13)))) :=
  ⟨amenableBarrierF_zero, hasDerivAt_amenableBarrierF_eq_half_tanh_sq,
   fun hu => amenableBarrierF_gt_one_of_pos hu, amenableBarrierF_one_eq_and_gt_one,
   ⟨continuum_k_step_recurrence_and_v_inf.1, continuum_k_step_recurrence_and_v_inf.2.1, continuum_k_step_recurrence_and_v_inf.2.2.1⟩,
   fun hp hM _ g₁ g₂ g₃ => aff_zmod_prime_pow_metabelian_commutator_eq_id hp hM g₁ g₂ g₃,
   fun hp hM _ _ _ _ fBase phase => topDigitEquivariantLift_mem_l2PrimH1 hp hM fBase phase,
   fun hp hd₁ _ hw0 hw1 => h2_projection_delta_norm_sq_exact hp hd₁ hw0 hw1,
   fun hp hp_odd hc1 r _ hw0 f hg => eta_m_le_bCoset_all_m hp hp_odd hc1 r hw0 f hg,
   fun hr w => bCoset_three_eq_w_div_one_add_sq hr w,
   fun hr _ hw0 hw1 => bCoset_seven_le_w_div_one_add_sq_add_fourth hr hw0 hw1,
   mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses⟩

end
end CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore
/- APAF Bioinformatics | PadicCosetTensorAndAmenableBarrierCore.lean | Approved | 2026-12-29 -/
