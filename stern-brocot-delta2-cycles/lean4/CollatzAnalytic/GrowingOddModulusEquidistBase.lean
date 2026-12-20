/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GrowingCodimensionShortIntervalBase

/-!
# Growing-Odd-Modulus Uniform Equidistribution on Actual `C_L` (`#614` Base 1B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) uniform relative-error equidistribution across all odd
`1 ≤ q ≤ Q(L)` with `Q(L) = ⌊exp(c₂ log L / log log L)⌋₊ → ∞` directly on actual `C_L`.
-/

namespace CollatzAnalytic.GrowingOddModulusEquidistBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.SubexpOddRationalRayVanishingBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
open CollatzAnalytic.GrowingCodimensionShortIntervalBase

/-! ## 1. Opaque Helper Lemmas (Character Orthogonality & Single Reduced Odd Character) -/

private lemma ballot_char_orth_rel_error_le {L q c : ℕ} (hq1 : 1 ≤ q) (hc : c < q) :
    (q : ℝ) *
      |(((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹| ≤
    ∑ a ∈ Finset.Ico 1 q,
      ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
  set cnt : ℕ := ballotCount 0 0 L
  set hit : ℕ := ((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card
  have hcnt_pos : (0 : ℝ) < (cnt : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  have hcnt_c_ne : (cnt : ℂ) ≠ 0 := by exact_mod_cast hcnt_pos.ne'
  have hq_c_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsum_all :
      ∑ a ∈ Finset.range q, eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
        (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
      (q : ℂ) * (hit : ℂ) := by
    have hin : ∀ a ∈ Finset.range q,
        eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
        ∑ w ∈ ballotFinset 0 0 L,
          eReal ((a : ℝ) * (((zPreimage L w).val : ℝ) - (c : ℝ)) / (q : ℝ)) := fun a _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [← eReal_add]; congr 1; ring
    rw [Finset.sum_congr rfl hin, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun w _ => char_orth_nat q c (zPreimage L w).val (by omega) hc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit0 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit0, Finset.sum_insert (by simp)] at hsum_all
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, eReal_zero, one_mul, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hsum_all
  have hcard_eq : (ballotFinset 0 0 L).card = cnt := rfl
  rw [hcard_eq] at hsum_all
  have heq_c : (((q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹)) : ℂ) =
      ∑ a ∈ Finset.Ico 1 q, eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
        ((∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
          (cnt : ℂ)) := by
    have hdiv := congrArg (· / (cnt : ℂ)) hsum_all
    rw [add_div, div_self hcnt_c_ne, Finset.sum_div] at hdiv
    have hmul_div : ∀ a ∈ Finset.Ico 1 q,
        eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            (cnt : ℂ)) =
        eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            (cnt : ℂ) := fun _ _ => (mul_div_assoc _ _ _).symm
    rw [Finset.sum_congr rfl hmul_div]
    have hsub : (∑ a ∈ Finset.Ico 1 q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
              (cnt : ℂ)) = (q : ℂ) * (hit : ℂ) / (cnt : ℂ) - 1 := by
      linear_combination hdiv
    rw [hsub]; push_cast; field_simp [hq_c_ne, hcnt_c_ne]
  have hnorm_lhs : ‖(((q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹)) : ℂ)‖ =
      (q : ℝ) * |(hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹| := by
    have hmul : ‖Complex.ofReal ((q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹))‖ =
        |(q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹)| := Complex.norm_real _
    have hcast : Complex.ofReal ((q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹)) =
        (((q : ℝ) * ((hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹)) : ℂ) := by push_cast; rfl
    rw [← hcast, hmul, abs_mul,
      abs_of_pos (by exact_mod_cast (by omega : 0 < q) : (0 : ℝ) < (q : ℝ))]
  have hle_sum : (q : ℝ) * |(hit : ℝ) / (cnt : ℝ) - (q : ℝ)⁻¹| ≤
      ∑ a ∈ Finset.Ico 1 q,
        ‖eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            (cnt : ℂ))‖ := by
    rw [← hnorm_lhs, heq_c]
    exact norm_sum_le _ _
  refine hle_sum.trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_eReal, one_mul, Complex.ofReal_natCast]

private lemma single_reduced_odd_char_bound
    {L q' a' Q_val : ℕ} {c_eff c_disc : ℝ}
    (hL : 1 ≤ L) (hQ2 : 2 ≤ Q_val)
    (hq'_odd : Odd q') (hq'_le_Q : q' ≤ Q_val) (hnot_dvd : ¬ (q' ∣ a'))
    (hll_pos : 0 < Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
    (hce_disc : c_eff ≤ c_disc)
    (hQpow : (Q_val : ℝ) ^ 16 * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤ 1)
    (hKsq_ok : ((7 * (Q_val + 2) : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ))
    (hε2L_ok : (16 : ℝ) ≤ (1 / (16 * (Q_val : ℝ) ^ 2)) * (2 : ℝ) ^ L)
    (hdisc_pt : ∀ (a0 : ZMod (2 ^ L)) (W : ℕ), W ≤ 2 ^ L →
      |((ballotFinset 0 0 L).filter (fun w => (zPreimage L w - a0).val < W)).card /
          (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
        Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
    (hray_pt : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.sqrt (L : ℝ) →
      ∀ q : ℕ, Odd q → q < 2 ^ K →
      ∀ b : ℤ, b ≠ 0 → b.natAbs < 2 ^ K →
      ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ ≤ Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) :
    ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a' : ℝ) * ((zPreimage L w).val : ℝ) / (q' : ℝ))) /
      ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ 100 / (Q_val : ℝ) ^ 2 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hQpos : (0 : ℝ) < (Q_val : ℝ) := by exact_mod_cast (by omega : 0 < Q_val)
  have hQ1 : (1 : ℝ) ≤ (Q_val : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q_val)
  have hQ_inv2_nn : (0 : ℝ) ≤ 1 / (Q_val : ℝ) ^ 2 := by positivity
  set ε_t : ℝ := 1 / (16 * (Q_val : ℝ) ^ 2)
  have hεt_pos : 0 < ε_t := by positivity
  have hεt_le : ε_t ≤ 1 / 8 := by
    dsimp only [ε_t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2L_r : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
  have hε2L : (16 : ℝ) ≤ ε_t * ((2 ^ L : ℕ) : ℝ) := by rw [h2L_r]; exact hε2L_ok
  set m : ℕ := Nat.floor (ε_t * ((2 ^ L : ℕ) : ℝ))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm_le : (m : ℝ) ≤ ε_t * ((2 ^ L : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hm_half : ε_t * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
    linarith [Nat.sub_one_lt_floor (ε_t * ((2 ^ L : ℕ) : ℝ))]
  have h2m_le : 2 * m ≤ 2 ^ L := by
    have : 2 * (m : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by nlinarith only [hm_le, hεt_le]
    exact_mod_cast this
  let gfn : ZMod (2 ^ L) → ℂ := fun z =>
    eReal ((0 : ℤ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) + (a' : ℝ) * (z.val : ℝ) / (q' : ℝ))
  let ffn : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * gfn z
  let cHat : ZMod (2 ^ L) → ℂ := fun r =>
    (∑ z : ZMod (2 ^ L), ffn z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
  let dOf : ZMod (2 ^ L) → ℤ := signedDistQ L q' a' 0
  set C_f : ℝ := (q' : ℝ) ^ 2 / (2 * ε_t)
  have hCf_le : C_f ≤ 8 * (Q_val : ℝ) ^ 4 := by
    dsimp only [C_f, ε_t]
    have hq'r : (q' : ℝ) ≤ (Q_val : ℝ) := by exact_mod_cast hq'_le_Q
    have hq'2 : (q' : ℝ) ^ 2 ≤ (Q_val : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq'r 2
    have heq : (q' : ℝ) ^ 2 / (2 * (1 / (16 * (Q_val : ℝ) ^ 2))) = 8 * (q' : ℝ) ^ 2 * (Q_val : ℝ) ^ 2 := by
      field_simp [hQpos.ne']; ring
    rw [heq]; nlinarith
  set M : ℕ := Q_val ^ 6
  have hM_pos : 1 ≤ M := Nat.one_le_pow 6 Q_val (by omega)
  have hrew_g :
      (∑ w ∈ ballotFinset 0 0 L, eReal ((a' : ℝ) * ((zPreimage L w).val : ℝ) / (q' : ℝ))) =
      ∑ w ∈ ballotFinset 0 0 L, gfn (zPreimage L w) :=
    Finset.sum_congr rfl fun _ _ => by simp [gfn]
  rw [hrew_g]
  -- Boundary tent error ≤ 2 / Q_val^2.
  have hbd_err : ‖(∑ w ∈ ballotFinset 0 0 L, (gfn (zPreimage L w) - ffn (zPreimage L w))) /
      ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ 2 / (Q_val : ℝ) ^ 2 := by
    have hraw := boundary_tent_error_le hm_ge1 h2m_le gfn (fun _ => norm_eReal _)
    have hd := hdisc_pt (-((m - 1 : ℕ) : ZMod (2 ^ L))) (2 * m) h2m_le
    have h2m_r : ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 2 * ε_t := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L), ← h2L_r, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 : ℝ) * (m : ℝ) ≤ 2 * (ε_t * ((2 ^ L : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hm_le (by norm_num)
        _ = 2 * ε_t * ((2 ^ L : ℕ) : ℝ) := by ring
    have hexp_le : Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
        1 / (Q_val : ℝ) ^ 2 := by
      have h1 : Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
          Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
        Real.exp_le_exp.mpr (by
          rw [show -c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            -c_disc * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) by ring]
          nlinarith [hce_disc, hll_pos])
      have h2 : Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤
          1 / (Q_val : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hQ2_16 : (Q_val : ℝ) ^ 2 ≤ (Q_val : ℝ) ^ 16 := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ Q_val) (by decide : 2 ≤ 16)
        have hpos_e := Real.exp_pos (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
        nlinarith [hQpow, hQ2_16, hpos_e]
      exact h1.trans h2
    have h2ε : 2 * ε_t ≤ 1 / (Q_val : ℝ) ^ 2 := by
      dsimp only [ε_t]
      calc 2 * (1 / (16 * (Q_val : ℝ) ^ 2)) = (1 / 8 : ℝ) * (1 / (Q_val : ℝ) ^ 2) := by ring
        _ ≤ 1 * (1 / (Q_val : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hQ_inv2_nn
        _ = 1 / (Q_val : ℝ) ^ 2 := one_mul _
    calc _ ≤ (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m)).card : ℝ) /
              (ballotCount 0 0 L : ℝ) := hraw
      _ ≤ ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ L +
            Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
            linarith [(abs_le.mp hd).2]
      _ ≤ 2 * ε_t + 1 / (Q_val : ℝ) ^ 2 := add_le_add h2m_r hexp_le
      _ ≤ 1 / (Q_val : ℝ) ^ 2 + 1 / (Q_val : ℝ) ^ 2 := add_le_add_left h2ε _
      _ = 2 / (Q_val : ℝ) ^ 2 := by ring
  -- Fourier expansion of ffn.
  have hf_eq : (∑ w ∈ ballotFinset 0 0 L, ffn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) =
      ∑ r : ZMod (2 ^ L), cHat r * ballotNu 0 0 L r := by
    have hinv : ∀ w : Fin L → Bool,
        ffn (zPreimage L w) = ∑ r : ZMod (2 ^ L), cHat r * addCharB L (r * zPreimage L w) :=
      fun w => zmod_fourier_inversion L ffn (zPreimage L w)
    simp_rw [hinv]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ballotNu ballotFourierSum; rw [← Finset.mul_sum, mul_div_assoc]
  have hcHat_bd : ∀ r : ZMod (2 ^ L), ‖cHat r‖ ≤ C_f / (((dOf r).natAbs : ℝ) ^ 2) := fun r =>
    norm_cHatQ_le_of_signedDist (s := 0) hq'_odd hnot_dvd hm_ge1 h2m_le hεt_pos hm_half r
  -- Peak bound ≤ 24 / Q_val^2.
  have hpk_sum : ‖∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M),
      cHat r * ballotNu 0 0 L r‖ ≤ 24 / (Q_val : ℝ) ^ 2 := by
    set K' : ℕ := 7 * (Q_val + 2)
    have hM_lt_K' : M < 2 ^ K' := by
      have h1 : Q_val < 2 ^ (Q_val + 2) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      calc M = Q_val ^ 6 := rfl
        _ < (2 ^ (Q_val + 2)) ^ 6 := Nat.pow_lt_pow_left h1 (by decide)
        _ = 2 ^ (6 * (Q_val + 2)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ K' := Nat.pow_lt_pow_right (by decide) (by dsimp only [K']; omega)
    have hq'_lt_K' : q' < 2 ^ K' :=
      lt_of_le_of_lt hq'_le_Q
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [K']; omega)))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), ‖cHat r * ballotNu 0 0 L r‖
        ≤ ∑ _r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M),
            C_f * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hnz := (signedDistQ_ne_zero_and_chord (s := 0) hq'_odd hnot_dvd r).1
          have hd1 : (1 : ℝ) ≤ ((dOf r).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hnz
          have hcb : ‖cHat r‖ ≤ C_f := (hcHat_bd r).trans (div_le_self (by positivity) (one_le_pow₀ hd1))
          have hqr := signedDistQ_cong_mod L q' a' 0 r
          simp only [mul_zero, zero_sub] at hqr
          have hd_le := (Finset.mem_filter.mp hr).2
          have hnu := hray_pt K' (by dsimp only [K']; omega) hKsq_ok q' hq'_odd hq'_lt_K'
            (-dOf r) (neg_ne_zero.mpr hnz) (by rw [Int.natAbs_neg]; exact hd_le.trans_lt hM_lt_K') r hqr
          rw [norm_mul]
          exact mul_le_mul hcb hnu (norm_nonneg _) (by positivity)
      _ ≤ ((2 * M + 1 : ℕ) : ℝ) *
            (C_f * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          let B_set : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
          have hcard_le : (Finset.univ.filter (fun r => (dOf r).natAbs ≤ M)).card ≤ B_set.card :=
            Finset.card_le_card_of_injOn dOf
              (fun r hr => by
                have hle : |dOf r| ≤ (M : ℤ) := by
                  rw [← Int.natCast_natAbs]; exact_mod_cast (Finset.mem_filter.mp hr).2
                exact Finset.mem_Icc.mpr (abs_le.mp hle))
              (fun _ _ _ _ h => signedDistQ_injective hq'_odd h)
          have hBcard : B_set.card = 2 * M + 1 := by dsimp only [B_set]; rw [Int.card_Icc]; omega
          exact_mod_cast hBcard ▸ hcard_le
      _ ≤ (3 * (Q_val : ℝ) ^ 6) *
            ((8 * (Q_val : ℝ) ^ 4) * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) := by
          have h2M1 : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * (Q_val : ℝ) ^ 6 := by
            dsimp only [M]; push_cast
            have : (1 : ℝ) ≤ (Q_val : ℝ) ^ 6 := by exact_mod_cast Nat.one_le_pow 6 Q_val (by omega)
            linarith
          exact mul_le_mul h2M1 (mul_le_mul_of_nonneg_right hCf_le (by positivity))
            (by positivity) (by positivity)
      _ ≤ 24 / (Q_val : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hpow12 : (Q_val : ℝ) ^ 12 ≤ (Q_val : ℝ) ^ 16 := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ Q_val) (by decide : 12 ≤ 16)
          have hpe := Real.exp_pos (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
          calc (3 * (Q_val : ℝ) ^ 6) *
                ((8 * (Q_val : ℝ) ^ 4) * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) *
                (Q_val : ℝ) ^ 2
              = 24 * ((Q_val : ℝ) ^ 12 *
                  Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) := by ring
            _ ≤ 24 * ((Q_val : ℝ) ^ 16 *
                  Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow12 hpe.le) (by norm_num)
            _ ≤ 24 * 1 := mul_le_mul_of_nonneg_left hQpow (by norm_num)
            _ = 24 := by ring
  -- Tail bound ≤ 16 / Q_val^2.
  have htl_sum : ‖∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs),
      cHat r * ballotNu 0 0 L r‖ ≤ 16 / (Q_val : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), ‖cHat r * ballotNu 0 0 L r‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), C_f / (((dOf r).natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hcb := norm_cHatQ_le_of_signedDist (s := 0) hq'_odd hnot_dvd hm_ge1 h2m_le hεt_pos hm_half r
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (norm_ballotNu_le_one (t := 0) (m := 0) (n := L) (by decide) r)).trans hcb
      _ ≤ 2 * C_f * ∑ j ∈ Finset.Ioc M (q' * 2 ^ L), (1 : ℝ) / ((j : ℝ) ^ 2) := by
          have hd_le_all : ∀ r : ZMod (2 ^ L), (dOf r).natAbs ≤ q' * 2 ^ L := fun r =>
            (signedDistQ_ne_zero_and_chord (s := 0) hq'_odd hnot_dvd r).2.1
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun r => M < (dOf r).natAbs))
            (fun r => 0 ≤ dOf r) (fun r => C_f / (((dOf r).natAbs : ℝ) ^ 2))).symm
          rw [hsp]
          have hp := sum_tail_half_le (q := q') (N := 2 ^ L) (by positivity : 0 ≤ C_f) dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := a') (s := 0) hq'_odd (by
              have s1 := (Finset.mem_filter.mp h1).2.2
              have s2 := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq; dsimp only [dOf] at s1 s2 heq; omega))
          have hn := sum_tail_half_le (q := q') (N := 2 ^ L) (by positivity : 0 ≤ C_f) dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := a') (s := 0) hq'_odd (by
              have s1 := (Finset.mem_filter.mp h1).2.2
              have s2 := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq; dsimp only [dOf] at s1 s2 heq; omega))
          have heq1 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r) := by ext r; simp
          have heq2 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => ¬ 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r) := by ext r; simp
          rw [heq1, heq2]
          exact (add_le_add hp hn).trans_eq (by ring)
      _ ≤ 2 * C_f * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (q' * 2 ^ L) hM_pos) (by positivity)
      _ ≤ 16 / (Q_val : ℝ) ^ 2 := by
          dsimp only [M]; push_cast
          have hstep : 2 * C_f * (1 / (Q_val : ℝ) ^ 6) ≤
              2 * (8 * (Q_val : ℝ) ^ 4) * (1 / (Q_val : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCf_le (by norm_num)) (by positivity)
          exact hstep.trans_eq (by
            have hqne : (Q_val : ℝ) ≠ 0 := hQpos.ne'
            have : (Q_val : ℝ) ^ 6 = (Q_val : ℝ) ^ 4 * (Q_val : ℝ) ^ 2 := by ring
            rw [this]; field_simp [hqne]; norm_num)
  have hsp_f := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (2 ^ L)))
    (fun r => (dOf r).natAbs ≤ M) (fun r => cHat r * ballotNu 0 0 L r)).symm
  rw [show (Finset.univ.filter (fun r => ¬ (dOf r).natAbs ≤ M)) =
      Finset.univ.filter (fun r => M < (dOf r).natAbs) by ext r; simp [not_le]] at hsp_f
  have htot : (∑ w ∈ ballotFinset 0 0 L, gfn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) =
      (∑ w ∈ ballotFinset 0 0 L, (gfn (zPreimage L w) - ffn (zPreimage L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) +
      (∑ w ∈ ballotFinset 0 0 L, ffn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun _ _ => by ring)
  have hf_bd : ‖(∑ w ∈ ballotFinset 0 0 L, ffn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤
      40 / (Q_val : ℝ) ^ 2 := by
    rw [hf_eq, hsp_f]
    calc _ ≤ ‖∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), cHat r * ballotNu 0 0 L r‖ +
              ‖∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), cHat r * ballotNu 0 0 L r‖ :=
            norm_add_le _ _
      _ ≤ 24 / (Q_val : ℝ) ^ 2 + 16 / (Q_val : ℝ) ^ 2 := add_le_add hpk_sum htl_sum
      _ = 40 / (Q_val : ℝ) ^ 2 := by ring
  calc ‖(∑ w ∈ ballotFinset 0 0 L, gfn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖
      ≤ ‖(∑ w ∈ ballotFinset 0 0 L, (gfn (zPreimage L w) - ffn (zPreimage L w))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖ +
        ‖(∑ w ∈ ballotFinset 0 0 L, ffn (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
          rw [htot]; exact norm_add_le _ _
    _ ≤ 2 / (Q_val : ℝ) ^ 2 + 40 / (Q_val : ℝ) ^ 2 := add_le_add hbd_err hf_bd
    _ ≤ 100 / (Q_val : ℝ) ^ 2 := by
          have : (42 : ℝ) / (Q_val : ℝ) ^ 2 ≤ 100 / (Q_val : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          exact (show 2 / (Q_val : ℝ) ^ 2 + 40 / (Q_val : ℝ) ^ 2 = 42 / (Q_val : ℝ) ^ 2 by ring).trans_le this

/-! ## 2. Theorem 1B: Uniform Growing-Odd-Modulus Equidistribution on `C_L` -/

/-- **Theorem 1B (`0` Axioms):** Explicit `c₂ > 0` with `Q(L) = ⌊exp(c₂ log L / log log L)⌋₊ → ∞`
giving uniform relative-error equidistribution across all odd `1 ≤ q ≤ Q(L)` and `c < q`. -/
theorem unconditional_growing_odd_modulus_uniform_equidist :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      let Q : ℕ → ℕ := fun L => ⌊Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))⌋₊
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        ∀ q : ℕ, 1 ≤ q → q ≤ Q L → Odd q → ∀ c : ℕ, c < q →
          (q : ℝ) *
            |(((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
              (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹| < ε := by
  obtain ⟨c₀, hc₀_pos, hray⟩ := odd_ray_exp_bound_linear_c
  obtain ⟨c_disc, L_d, hc_d_pos, hdisc⟩ := unconditional_actual_ballot_tree_discrepancy (c := 1) (by decide)
  set c_eff : ℝ := min c₀ c_disc
  have hce_pos : 0 < c_eff := lt_min hc₀_pos hc_d_pos
  set c₂ : ℝ := c_eff / 16
  have hc₂_pos : 0 < c₂ := by positivity
  let Q : ℕ → ℕ := fun L => ⌊Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))⌋₊
  have hQ_top : Filter.Tendsto Q Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Real.tendsto_exp_atTop.comp (tendsto_log_div_log_log_atTop.const_mul_atTop hc₂_pos)).eventually_ge_atTop (n : ℝ))
      exact ⟨N, fun L hL => Nat.le_floor (hN L hL)⟩
  refine ⟨c₂, hc₂_pos, hQ_top, fun ε hε => ?_⟩
  have hQ_pow_le : ∀ᶠ L : ℕ in Filter.atTop,
      ((Q L : ℝ) ^ 16) * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 16, tendsto_log_log_atTop.eventually_gt_atTop 0] with L hL hllp
    have hQr : (Q L : ℝ) ≤ Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
      Nat.floor_le (by positivity)
    calc (Q L : ℝ) ^ 16 * Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
        ≤ (Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) ^ 16 *
            Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQr 16) (by positivity)
      _ = Real.exp (16 * (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
            -c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; rfl
      _ = 1 := by
          have : 16 * (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
              -c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) = 0 := by
            dsimp only [c₂]; ring
          rw [this, Real.exp_zero]
  have hQ_small_L : ∀ᶠ L : ℕ in Filter.atTop,
      ((7 * (Q L + 2) : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ) ∧
      (16 : ℝ) ≤ (1 / (16 * ((Q L : ℝ) ^ 2))) * (2 : ℝ) ^ L := by
    have hQ_rpow : ∀ᶠ L : ℕ in Filter.atTop, (Q L : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 64,
        tendsto_log_log_atTop.eventually_ge_atTop (4 * c₂)] with L hL hll
      have hQr : (Q L : ℝ) ≤ Real.exp (c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
        Nat.floor_le (by positivity)
      refine hQr.trans ?_
      rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < L))]
      refine Real.exp_le_exp.mpr ?_
      have hlogp : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
      have : c₂ / Real.log (Real.log (L : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc c₂ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
          = Real.log (L : ℝ) * (c₂ / Real.log (Real.log (L : ℝ))) := by ring
        _ ≤ Real.log (L : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left this hlogp.le
    filter_upwards [hQ_rpow, Filter.eventually_ge_atTop (10 ^ 8),
      tendsto_log_log_atTop.eventually_gt_atTop 0] with L hQr hL hllp
    have hLr : (10 ^ 8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLp : (0 : ℝ) < (L : ℝ) := by linarith
    constructor
    · have h21 : (21 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow : (21 : ℝ) ^ (4 : ℕ) ≤ (L : ℝ) := by norm_num; linarith
        calc (21 : ℝ) = ((21 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hsq : (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (L : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLp]; norm_num
      have hQ1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      calc ((7 * (Q L + 2) : ℕ) : ℝ) = 7 * (Q L : ℝ) + 14 := by push_cast; ring
        _ ≤ 7 * (L : ℝ) ^ (1 / 4 : ℝ) + 14 * (L : ℝ) ^ (1 / 4 : ℝ) := by linarith
        _ = 21 * (L : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h21 (Real.rpow_nonneg hLp.le _)
        _ = Real.sqrt (L : ℝ) := hsq
    · have h2L : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
        have : L ^ 2 ≤ 2 ^ L := by
          have hlog : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := fun n hn => by
            induction n with
            | zero => omega
            | succ k ih =>
                by_cases hk : 4 ≤ k
                · have h1 := ih hk
                  have h2k : 2 * k + 1 ≤ k * k := le_trans (by omega : 2 * k + 1 ≤ 4 * k) (Nat.mul_le_mul_right k hk)
                  have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by rw [sq, sq]; nlinarith only [h2k]
                  rw [pow_succ]
                  calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
                    _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 h1
                    _ = 2 ^ k * 2 := Nat.mul_comm _ _
                · have : k = 3 := by omega
                  subst this; norm_num
          exact hlog L (by omega)
        exact_mod_cast this
      have hQ2 : (Q L : ℝ) ^ 2 ≤ Real.sqrt (L : ℝ) := by
        calc (Q L : ℝ) ^ 2 ≤ ((L : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQr 2
          _ = Real.sqrt (L : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, Real.sqrt_eq_rpow]; norm_num
      have hsq_le_L : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      have hQ_pos : (0 : ℝ) < (Q L : ℝ) := by
        have hlogp : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
        have h1 : 1 ≤ Q L := Nat.le_floor (by push_cast; exact Real.one_le_exp (by positivity))
        exact_mod_cast h1
      have h16Q : 16 * (16 * (Q L : ℝ) ^ 2) ≤ (L : ℝ) ^ 2 := by
        calc 16 * (16 * (Q L : ℝ) ^ 2) = 256 * (Q L : ℝ) ^ 2 := by ring
          _ ≤ 256 * (L : ℝ) := by linarith
          _ ≤ (L : ℝ) ^ 2 := by nlinarith
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h16Q.trans h2L
  filter_upwards [Filter.eventually_ge_atTop (max L_d 200),
    hQ_top.eventually_ge_atTop (max 2 (Nat.ceil (200 / ε) + 2)),
    tendsto_log_log_atTop.eventually_gt_atTop 0,
    hQ_pow_le, hQ_small_L, hray] with L hL hQbig hllp hQpow ⟨hKsq_ok, hε2L_ok⟩ hrayL
  have hQ_ge2 : 2 ≤ Q L := by omega
  have hll_pos : 0 < Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < L))) hllp
  have hQ_inv_lt : (100 : ℝ) / (Q L : ℝ) < ε := by
    have hQr : 200 / ε < (Q L : ℝ) := by
      have : Nat.ceil (200 / ε) + 1 ≤ Q L := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (200 / ε) < Q L))
    have h200 : (200 : ℝ) / (Q L : ℝ) < ε :=
      (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < Q L))).mpr
        (by have := (div_lt_iff₀ hε).mp hQr; linarith)
    have hpos : (0 : ℝ) < 1 / (Q L : ℝ) := by positivity
    have h100_le : (100 : ℝ) / (Q L : ℝ) ≤ 200 / (Q L : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_le_of_lt h100_le h200
  have hdisc_pt : ∀ (a0 : ZMod (2 ^ L)) (W : ℕ), W ≤ 2 ^ L →
      |((ballotFinset 0 0 L).filter (fun w => (zPreimage L w - a0).val < W)).card /
          (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
        Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := fun a0 W hW => by
    have hd := hdisc L (by omega) a0 W hW
    simpa only [Int.cast_one, one_mul] using hd
  have hray_pt : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.sqrt (L : ℝ) →
      ∀ q : ℕ, Odd q → q < 2 ^ K →
      ∀ b : ℤ, b ≠ 0 → b.natAbs < 2 ^ K →
      ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ ≤ Real.exp (-c_eff * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
    fun K hK1 hKsq q hq hqK b hb hbK r hreq =>
      (hrayL K hK1 hKsq q hq hqK b hb hbK r hreq).trans
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₀ c_disc, hll_pos]))
  intro q hq1 hqQ hq_odd c hc
  by_cases hq_one : q = 1
  · subst hq_one; have hc0 : c = 0 := by omega
    subst hc0
    have hpos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
    have hf : (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 1 = 0) = ballotFinset 0 0 L :=
      Finset.filter_true_of_mem fun _ _ => Nat.mod_one _
    rw [hf, show (ballotFinset 0 0 L).card = ballotCount 0 0 L from rfl, div_self hpos.ne']
    simpa using hε
  have hchar_bd : ∀ a ∈ Finset.Ico 1 q,
      ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ 100 / (Q L : ℝ) ^ 2 := by
    intro a ha
    have ha1 := (Finset.mem_Ico.mp ha).1
    have halt := (Finset.mem_Ico.mp ha).2
    set g : ℕ := Nat.gcd q a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (by omega)
    set q' : ℕ := q / g
    set a' : ℕ := a / g
    have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q a)).symm
    have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q a)).symm
    have hq'_odd : Odd q' := by
      rcases hq_odd with ⟨u, hu⟩
      exact Nat.odd_iff.mpr (by
        by_contra he; have h2 : 2 ∣ q' := by omega
        rcases h2 with ⟨v, hv⟩
        have : q = 2 * (g * v) := by rw [hq_eq, hv]; ring
        omega)
    have hnot_dvd : ¬ (q' ∣ a') := fun hd => by
      have hqa : q ∣ a := by
        rcases hd with ⟨t, ht⟩
        exact ⟨t, by rw [ha_eq, ht, hq_eq, mul_assoc]⟩
      have := Nat.le_of_dvd (by omega) hqa; omega
    have hrew : (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
        ∑ w ∈ ballotFinset 0 0 L, eReal ((a' : ℝ) * ((zPreimage L w).val : ℝ) / (q' : ℝ)) :=
      Finset.sum_congr rfl fun w _ => by
        congr 1
        have hqr : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq
        have har : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
        have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hq'_ne : (q' : ℝ) ≠ 0 := by
          exact_mod_cast (by intro h0; rw [h0, mul_zero] at hq_eq; omega : q' ≠ 0)
        rw [hqr, har]; field_simp [hg_ne, hq'_ne]
    rw [hrew]
    exact single_reduced_odd_char_bound (by omega) hQ_ge2 hq'_odd ((Nat.div_le_self q g).trans hqQ)
      hnot_dvd hll_pos (min_le_right _ _) hQpow hKsq_ok hε2L_ok hdisc_pt hray_pt
  calc (q : ℝ) *
        |(((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹|
      ≤ ∑ a ∈ Finset.Ico 1 q,
          ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖ := ballot_char_orth_rel_error_le hq1 hc
    _ ≤ ∑ _a ∈ Finset.Ico 1 q, (100 / (Q L : ℝ) ^ 2) := Finset.sum_le_sum hchar_bd
    _ = ((q - 1 : ℕ) : ℝ) * (100 / (Q L : ℝ) ^ 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (Q L : ℝ) * (100 / (Q L : ℝ) ^ 2) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le q 1).trans hqQ) (by positivity)
    _ = 100 / (Q L : ℝ) := by
        have hQp : (Q L : ℝ) ≠ 0 := by exact_mod_cast (show Q L ≠ 0 by omega)
        field_simp [hQp]
    _ < ε := hQ_inv_lt

end

end CollatzAnalytic.GrowingOddModulusEquidistBase

/- APAF Bioinformatics | GrowingOddModulusEquidistBase.lean | Approved | 2026-12-20 -/
