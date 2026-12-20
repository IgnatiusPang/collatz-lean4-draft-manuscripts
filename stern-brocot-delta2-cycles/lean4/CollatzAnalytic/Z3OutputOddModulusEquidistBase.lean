/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TentCutoffAndFourierInversionBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
import CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.PrunedBoundaryRigidityBase
import CollatzAnalytic.TwistedModQBallotSupermartingaleBase
import CollatzAnalytic.TwistedModQBallotVanishingBase
import CollatzAnalytic.Z3OutputSliceFourierBase

/-!
# Full `z3Output` Coprime-to-`3` Profinite Equidistribution on Actual `C_L` (`#614` Base 2C)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`unconditional_z3Output_joint_real_odd_coprime3_vanishing`:**
   For every odd `q₀ ≥ 3` with `¬ (3 ∣ q₀)`, `¬ (q₀ ∣ a)`, and `s : ℤ`,
   `‖(ballotCount 0 0 L)⁻¹ * ∑ w ∈ C_L, eReal (s * z₂ / 2^L + a * z₃ / q₀)‖ → 0`.
2. **`unconditional_z3Output_odd_coprime3_equidist`:**
   For every odd `q₀ ≥ 1` with `¬ (3 ∣ q₀)` and `c < q₀`, the fraction of `w ∈ C_L` with
   `z3Output L w % q₀ = c` converges to `(q₀ : ℝ)⁻¹`.
3. **`z3Output_not_dvd_three_and_boundary_bounce_mod18`:**
   `∀ L ≥ 1, ∀ w ∈ C_L, ¬ (3 ∣ z3Output L w)` (reusing public `not_three_dvd_wordC_of_onesTotal_pos`
   from `PrunedBoundaryRigidityBase`) and surviving odd pruned-boundary bounces satisfy
   `z3Output L w % 18 ∈ {11, 17}`.
-/

namespace CollatzAnalytic.Z3OutputOddModulusEquidistBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.TwistedModQBallotSupermartingaleBase
open CollatzAnalytic.TwistedModQBallotVanishingBase
open CollatzAnalytic.Z3OutputSliceFourierBase

/-! ## 1. Joint `ℝ/ℤ × ℤ/q₀ℤ` Vanishing & `z3Output mod q₀` Equidistribution -/

/-- **Theorem 2C-i (`0` Axioms):** Unconditional joint `ℝ/ℤ × ℤ/q₀ℤ` exponential-sum vanishing
of `(zPreimage L w / 2^L, z3Output L w mod q₀)` directly on actual unweighted `C_L`. -/
theorem unconditional_z3Output_joint_real_odd_coprime3_vanishing
    {q₀ a : ℕ} (hq_odd : Odd q₀) (hq3 : 3 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (ha : ¬ (q₀ ∣ a)) (s : ℤ) :
    Filter.Tendsto
      (fun L : ℕ =>
        ‖(∑ w ∈ ballotFinset 0 0 L,
            eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                   (a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖)
      Filter.atTop (nhds 0) := by
  have hq_pos : 1 ≤ q₀ := by omega
  set d₀ : ℕ := Nat.totient q₀
  have hd₀_pos : 1 ≤ d₀ := Nat.totient_pos.mpr (by omega)
  have hd₀_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  rw [Metric.tendsto_atTop]; intro η hη
  set η' : ℝ := η / (d₀ : ℝ)
  have hη'_pos : 0 < η' := by positivity
  set ε : ℝ := min (1 / 8) (η' / 8)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_η : 2 * ε ≤ η' / 4 := by linarith [min_le_right (1 / 8 : ℝ) (η' / 8)]
  set C_f : ℝ := (q₀ : ℝ) ^ 2 / (2 * ε)
  have hCf_pos : 0 < C_f := by positivity
  set M : ℕ := max 1 (Nat.ceil (6 * C_f / η') + 1)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have htail_lt : 2 * C_f / (M : ℝ) < η' / 3 := by
    have hM_gt : 6 * C_f / η' < (M : ℝ) := by
      have hc := Nat.le_ceil (6 * C_f / η')
      have hr : (Nat.ceil (6 * C_f / η') : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (6 * C_f / η') + 1)
      linarith
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)) (by norm_num : (0 : ℝ) < 3)]
    nlinarith [(div_lt_iff₀ hη'_pos).mp hM_gt]
  set δ_pk : ℝ := η' / (6 * C_f * ((2 * M + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ_pk := by positivity
  let P_set : Finset (ℕ × ℤ) := Finset.range d₀ ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hpeak_ev : ∀ᶠ L : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range d₀, ∀ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ¬ ((q₀ : ℤ) ∣ ((q₀ : ℤ) * s - d)) →
        ‖twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L
          ((((q₀ : ℤ) * s - d : ℤ) : ZMod (q₀ * 2 ^ L)))‖ ≤ δ_pk := by
    have hall : ∀ p ∈ P_set, ∀ᶠ L : ℕ in Filter.atTop,
        ¬ ((q₀ : ℤ) ∣ ((q₀ : ℤ) * s - p.2)) →
        ‖twistedQNu q₀ (eReal ((p.1 : ℝ) / (d₀ : ℝ))) 0 0 L
          ((((q₀ : ℤ) * s - p.2 : ℤ) : ZMod (q₀ * 2 ^ L)))‖ ≤ δ_pk := fun p _ => by
      by_cases hdv : (q₀ : ℤ) ∣ ((q₀ : ℤ) * s - p.2)
      · exact Filter.Eventually.of_forall fun _ hn => absurd hdv hn
      · have hvan := twistedQNu_int_tendsto_zero (ζ := eReal ((p.1 : ℝ) / (d₀ : ℝ)))
          hq_pos h3 (norm_eReal _) hdv
        exact (hvan.eventually (gt_mem_nhds hδ_pos)).mono fun L hL _ => hL.le
    filter_upwards [(Filter.eventually_all_finset P_set).mpr hall] with L hL h hh d hd hn
    exact hL (h, d) (Finset.mem_product.mpr ⟨hh, hd⟩) hn
  obtain ⟨c_disc, L_d, hc_d_pos, hdisc⟩ := unconditional_actual_ballot_tree_discrepancy (c := 1) (by decide)
  have hdisc_ev : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) < η' / 12 := by
    have hbot : Filter.Tendsto (fun L : ℕ => -c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
        Filter.atTop Filter.atBot :=
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c_disc < 0)
        tendsto_log_div_log_log_atTop).congr fun _ => by ring
    exact (Real.tendsto_exp_atBot.comp hbot).eventually (gt_mem_nhds (by linarith))
  have h2_big : ∀ᶠ L : ℕ in Filter.atTop, (16 : ℝ) ≤ ε * (2 : ℝ) ^ L := by
    have h2t : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ L) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (h2t.eventually_ge_atTop (16 / ε)).mono fun L h => by linarith [(div_le_iff₀ hε_pos).mp h]
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max L_d 1)).and (h2_big.and (hdisc_ev.and hpeak_ev)))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hL_ge, hε2L, hdisc_lt, hpeak_L⟩ := hL₀ L hL
  rw [dist_zero_right, norm_norm]
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : NeZero q₀ := ⟨by omega⟩
  have h2L_r : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
  have hε2L' : (16 : ℝ) ≤ ε * ((2 ^ L : ℕ) : ℝ) := by rw [h2L_r]; exact hε2L
  set m : ℕ := Nat.floor (ε * ((2 ^ L : ℕ) : ℝ))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm_le : (m : ℝ) ≤ ε * ((2 ^ L : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hm_half : ε * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
    linarith [Nat.sub_one_lt_floor (ε * ((2 ^ L : ℕ) : ℝ))]
  have h2m_le : 2 * m ≤ 2 ^ L := by
    have : 2 * (m : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by nlinarith only [hm_le, hε_le]
    exact_mod_cast this
  set u_L : ℕ := ((2 : ZMod q₀)⁻¹ ^ L).val
  have hcop2 : Nat.Coprime 2 q₀ := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases hq_odd with ⟨u, rfl⟩; omega)
  have hu_inv : (u_L * 2 ^ L) % q₀ = 1 % q₀ := by
    have h2u : (2 : ZMod q₀) * (2 : ZMod q₀)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 q₀).mpr hcop2)
    have hz : ((u_L * 2 ^ L : ℕ) : ZMod q₀) = 1 := by
      push_cast; rw [show (u_L : ZMod q₀) = (2 : ZMod q₀)⁻¹ ^ L from ZMod.natCast_zmod_val _,
        ← mul_pow, mul_comm (2 : ZMod q₀)⁻¹ 2, h2u, one_pow]
    have h1 := congrArg ZMod.val hz
    have hq_gt1 : 1 < q₀ := by omega
    rwa [ZMod.val_natCast, show (1 : ZMod q₀).val = 1 % q₀ by
      rw [← Nat.cast_one, ZMod.val_natCast]] at h1
  have hcop_u : Nat.Coprime u_L q₀ :=
    Nat.coprime_of_dvd fun p hp hpu hpq =>
      hp.not_dvd_one (by
        have h1 : u_L * 2 ^ L ≡ 1 [MOD q₀] := hu_inv
        have h2 : u_L * 2 ^ L ≡ 1 [MOD p] := h1.of_dvd hpq
        have h0 : u_L * 2 ^ L ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpu _)
        exact Nat.modEq_zero_iff_dvd.mp (h2.symm.trans h0))
  have hpart :
      ∑ w ∈ ballotFinset 0 0 L,
          eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                 (a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ)) =
      ∑ j ∈ Finset.range d₀,
        ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
          eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
          eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
                 (((a * u_L * 3 ^ j % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => finOnes L w % d₀) (t := Finset.range d₀)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w hw => ?_
    have hwC := (Finset.mem_filter.mp hw).1
    have hmod := (Finset.mem_filter.mp hw).2
    rw [eReal_add, z3Output_char_factorisation (by omega : 1 ≤ L) hq_pos hu_inv hwC]
    have h3pow : 3 ^ finOnes L w ≡ 3 ^ j [MOD q₀] := by
      have htot := Nat.ModEq.pow_totient (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
      rw [show finOnes L w = d₀ * (finOnes L w / d₀) + j by rw [← hmod]; exact (Nat.div_add_mod _ _).symm,
          pow_add, pow_mul]
      simpa [one_pow, one_mul] using (htot.pow (finOnes L w / d₀)).mul_right (3 ^ j)
    have hbeq : a * u_L * 3 ^ finOnes L w % q₀ = a * u_L * 3 ^ j % q₀ :=
      Nat.ModEq.mul_left (a * u_L) h3pow
    rw [hbeq, h2L_r, eReal_add]; ring
  rw [hpart, Finset.sum_div]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  have hslice_lt : ∀ j ∈ Finset.range d₀,
      ‖(∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
          eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
          eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
                 (((a * u_L * 3 ^ j % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ)))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ < η' := fun j hj => by
    set b := a * u_L * 3 ^ j % q₀
    have hb_nd : ¬ (q₀ ∣ b) := fun hd => by
      have hqa : q₀ ∣ a * (u_L * 3 ^ j) := by
        have h1 : q₀ ∣ a * u_L * 3 ^ j := by
          have := Nat.dvd_add (Nat.dvd_mul_right q₀ (a * u_L * 3 ^ j / q₀)) hd
          rwa [Nat.div_add_mod] at this
        rwa [mul_assoc] at h1
      have hcop3 : Nat.Coprime q₀ (3 ^ j) :=
        Nat.Coprime.pow_right j (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
      exact ha ((hcop_u.symm.mul_right hcop3).dvd_of_dvd_mul_right hqa)
    have hb_eq : (b : ℤ) ≡ (a * u_L * 3 ^ j : ℕ) [ZMOD (q₀ : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    let g_b : ZMod (2 ^ L) → ℂ := fun z =>
      eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) + (b : ℝ) * (z.val : ℝ) / (q₀ : ℝ))
    let f_b : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g_b z
    have hbd_raw := boundary_tent_error_le hm_ge1 h2m_le g_b (fun _ => norm_eReal _)
    have hdisc_bd : (∑ w ∈ ballotFinset 0 0 L, ‖g_b (zPreimage L w) - f_b (zPreimage L w)‖) /
        (ballotCount 0 0 L : ℝ) ≤ 2 * ε + η' / 12 := by
      -- Note boundary_tent_error_le bounds ‖∑ (g-f) / C‖; directly bound ∑ ‖g-f‖ using hdisc!
      have hC_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
        exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
      have hd := hdisc L (by omega) (-((m - 1 : ℕ) : ZMod (2 ^ L))) (2 * m) h2m_le
      simp only [Int.cast_one, one_mul] at hd
      have h2m_r : ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 2 * ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L), ← h2L_r, Nat.cast_mul, Nat.cast_ofNat]
        calc (2 : ℝ) * (m : ℝ) ≤ 2 * (ε * ((2 ^ L : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hm_le (by norm_num)
          _ = 2 * ε * ((2 ^ L : ℕ) : ℝ) := by ring
      have hpt : ∀ w ∈ ballotFinset 0 0 L,
          ‖g_b (zPreimage L w) - f_b (zPreimage L w)‖ ≤
            if ((zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m) then (1 : ℝ) else 0 := fun w _ => by
        dsimp only [f_b]
        have hfac : g_b (zPreimage L w) - (tentCutoff (2 ^ L) m (zPreimage L w).val : ℂ) * g_b (zPreimage L w) =
            ((1 - tentCutoff (2 ^ L) m (zPreimage L w).val : ℝ) : ℂ) * g_b (zPreimage L w) := by
          push_cast; ring
        rw [hfac, norm_mul, norm_eReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h0 : 0 ≤ tentCutoff (2 ^ L) m (zPreimage L w).val := tentCutoff_nonneg _ _ _
        have h1 : tentCutoff (2 ^ L) m (zPreimage L w).val ≤ 1 := tentCutoff_le_one _ _ _ hm_ge1
        rw [abs_of_nonneg (by linarith)]
        by_cases hlt : (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m
        · simp only [hlt, ↓reduceIte]; linarith
        · simp only [hlt, ↓reduceIte]
          have hge : m ≤ (zPreimage L w).val ∧ (zPreimage L w).val + m ≤ 2 ^ L := by
            have hv := ZMod.val_lt (zPreimage L w)
            by_contra hn; push Not at hn
            apply hlt
            have hadd : (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))) =
                (((zPreimage L w).val + (m - 1) : ℕ) : ZMod (2 ^ L)) := by
              rw [sub_neg_eq_add, Nat.cast_add, ZMod.natCast_zmod_val]
            rw [hadd, ZMod.val_natCast]
            by_cases hl : (zPreimage L w).val < m
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hr := hn (by omega)
              have hmod : ((zPreimage L w).val + (m - 1)) % 2 ^ L = (zPreimage L w).val + (m - 1) - 2 ^ L := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod]; omega
          have ht1 : tentCutoff (2 ^ L) m (zPreimage L w).val = 1 :=
            tentCutoff_eq_one hm_ge1 hge.1 hge.2
          linarith
      have hsum_le : (∑ w ∈ ballotFinset 0 0 L, ‖g_b (zPreimage L w) - f_b (zPreimage L w)‖) /
          (ballotCount 0 0 L : ℝ) ≤
          (((ballotFinset 0 0 L).filter (fun w =>
            (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) := by
        refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hpt).trans_eq ?_) hC_pos.le
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hd' : (((ballotFinset 0 0 L).filter (fun w =>
            (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) ≤
          ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ L +
            Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
        linarith [(abs_le.mp hd).2]
      linarith [hsum_le, hd', h2m_r, hdisc_lt]
    have hbd := norm_sum_z2_q0_slice_le (L := L) (q₀ := q₀) (a := a) (u_L := u_L) (b := b) (j := j)
      hq_odd h3 hb_nd (Finset.mem_range.mp hj) hm_ge1 h2m_le hε_pos hm_half hM_pos hδ_pos.le hb_eq hpeak_L hdisc_bd
    have hpk_val : ((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk = η' / 6 := by
      dsimp only [δ_pk]
      field_simp [hCf_pos.ne', show ((2 * M + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    linarith [hbd, hpk_val, htail_lt, hε_η]
  have hsum_lt : ∑ j ∈ Finset.range d₀,
      ‖(∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
          eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
          eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
                 (((a * u_L * 3 ^ j % q₀ : ℕ) : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ)))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ < ∑ _j ∈ Finset.range d₀, η' :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hslice_lt
  refine hsum_lt.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [η']; field_simp [hd₀_r.ne']

/-! ## 2. Exact `q₀⁻¹` Equidistribution of `z3Output L w % q₀` -/

/-- **Theorem 2C-ii (`0` Axioms):** Unconditional `ℤ/q₀ℤ` equidistribution of `z3Output L w`
directly on actual unweighted `C_L` for every odd `q₀ ≥ 1` coprime to `3`. -/
theorem unconditional_z3Output_odd_coprime3_equidist
    {q₀ c : ℕ} (hq_odd : Odd q₀) (h3 : ¬ (3 ∣ q₀)) (hc : c < q₀) :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((q₀ : ℝ)⁻¹)) := by
  by_cases hq1 : q₀ = 1
  · subst hq1; have hc0 : c = 0 := by omega
    subst hc0
    have heq : ∀ L : ℕ, (((ballotFinset 0 0 L).filter (fun w => z3Output L w % 1 = 0)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) = 1 := fun L => by
      have hp : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
        exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
      rw [Finset.filter_true_of_mem (fun _ _ => Nat.mod_one _),
          show (ballotFinset 0 0 L).card = ballotCount 0 0 L from rfl, div_self hp.ne']
    simp [heq]
  have hq3 : 3 ≤ q₀ := by rcases hq_odd with ⟨u, rfl⟩; omega
  have hchar : ∀ a ∈ Finset.Ico (1 : ℕ) q₀,
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0) := fun a ha => by
    have ha1 := (Finset.mem_Ico.mp ha).1
    have halt := (Finset.mem_Ico.mp ha).2
    set g := Nat.gcd q₀ a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (by omega)
    set q' := q₀ / g; set a' := a / g
    have hq_eq : q₀ = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₀ a)).symm
    have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₀ a)).symm
    have hq'_odd : Odd q' := by
      rcases hq_odd with ⟨u, hu⟩
      exact Nat.odd_iff.mpr (by
        by_contra he; have h2 : 2 ∣ q' := by omega
        have : 2 ∣ q₀ := by rw [hq_eq]; exact dvd_mul_of_dvd_right h2 g
        omega)
    have h3' : ¬ (3 ∣ q') := fun hd => h3 (by rw [hq_eq]; exact dvd_mul_of_dvd_right hd g)
    have hq'_ge3 : 3 ≤ q' := by
      have hne0 : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_eq; omega
      have hne1 : q' ≠ 1 := by
        intro h1; have : q₀ ∣ a := by
          rw [show g = q₀ by rw [hq_eq, h1, mul_one] |> Eq.symm]; exact Nat.gcd_dvd_right q₀ a
        have := Nat.le_of_dvd ha1 this; omega
      rcases hq'_odd with ⟨u, hu⟩; omega
    have hnd : ¬ (q' ∣ a') := fun hd => by
      have : q₀ ∣ a := by rcases hd with ⟨t, ht⟩; exact ⟨t, by rw [ha_eq, ht, hq_eq, mul_assoc]⟩
      have := Nat.le_of_dvd ha1 this; omega
    refine (unconditional_z3Output_joint_real_odd_coprime3_vanishing hq'_odd hq'_ge3 h3' hnd 0).congr fun L => ?_
    refine congrArg norm (congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun w _ => ?_))
    congr 1; simp only [Int.cast_zero, zero_mul, zero_div, zero_add]
    have hqr : (q₀ : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq
    have har : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
    have hgn : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hqn : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
    rw [hqr, har]; field_simp [hgn, hqn]
  have hsum_zero : Filter.Tendsto
      (fun L : ℕ => (∑ a ∈ Finset.Ico (1 : ℕ) q₀,
        ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖) / (q₀ : ℝ))
      Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun L : ℕ => ∑ a ∈ Finset.Ico (1 : ℕ) q₀,
        ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖) Filter.atTop (nhds 0) := by
      have hind : ∀ s : Finset ℕ, (∀ a ∈ s, a ∈ Finset.Ico (1 : ℕ) q₀) →
          Filter.Tendsto (fun L : ℕ => ∑ a ∈ s,
            ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)‖) Filter.atTop (nhds 0) := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
            have h1 := hchar a (hs a (Finset.mem_insert_self a t))
            have h2 := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
            simpa [Finset.sum_insert hat] using h1.add h2
      exact hind (Finset.Ico (1 : ℕ) q₀) fun _ hx => hx
    simpa using hs.div_const (q₀ : ℝ)
  have hdist_le : ∀ L : ℕ,
      |(((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹| ≤
      (∑ a ∈ Finset.Ico (1 : ℕ) q₀,
        ‖(∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖) / (q₀ : ℝ) := fun L => by
    have hpos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
    have hsum_all :
        ∑ a ∈ Finset.range q₀, eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) =
        (q₀ : ℂ) * (((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℂ) := by
      have : ∀ a ∈ Finset.range q₀,
          eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) =
          ∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * ((z3Output L w : ℝ) - (c : ℝ)) / (q₀ : ℝ)) := fun a _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [← eReal_add]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm,
          Finset.sum_congr rfl fun w _ => char_orth_nat q₀ c (z3Output L w) (by omega) hc,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit : Finset.range q₀ = insert 0 (Finset.Ico (1 : ℕ) q₀) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hsum_all
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, eReal_zero, one_mul, Finset.sum_const,
      nsmul_eq_mul, mul_one, show (ballotFinset 0 0 L).card = ballotCount 0 0 L from rfl] at hsum_all
    have heq_c : ((((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹ : ℂ) =
        (∑ a ∈ Finset.Ico (1 : ℕ) q₀, eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) / (q₀ : ℂ) := by
      have hqne : (q₀ : ℂ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
      have hCne : ((ballotCount 0 0 L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hs : ∑ a ∈ Finset.Ico (1 : ℕ) q₀, eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
            ((∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)) =
          (∑ a ∈ Finset.Ico (1 : ℕ) q₀, eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ)))) /
            ((ballotCount 0 0 L : ℝ) : ℂ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
      rw [hs]
      have hdiff : ∑ a ∈ Finset.Ico (1 : ℕ) q₀, eReal (-((a : ℝ) * (c : ℝ) / (q₀ : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L, eReal ((a : ℝ) * (z3Output L w : ℝ) / (q₀ : ℝ))) =
          (q₀ : ℂ) * (((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℂ) -
            ((ballotCount 0 0 L : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast (ballotCount 0 0 L)] at hsum_all
        linear_combination hsum_all
      rw [hdiff]; push_cast; field_simp [hqne, hCne]
      have hCne' : (ballotCount 0 0 L : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [sub_div, div_self hCne']
    have hn := congrArg norm heq_c
    have hnorm_lhs : ‖((((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹ : ℂ)‖ =
        |(((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹| := by
      have hcast : Complex.ofReal ((((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹) =
          ((((ballotFinset 0 0 L).filter (fun w => z3Output L w % q₀ = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) - (q₀ : ℝ)⁻¹ : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_lhs] at hn
    rw [hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun a _ => by rw [norm_mul, norm_eReal, one_mul])) (by positivity)
  rw [Metric.tendsto_atTop] at hsum_zero ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hsum_zero ε hε
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))] at h1
  exact (hdist_le L).trans_lt h1

/-! ## 3. Exact `¬ (3 ∣ z3Output)` & `mod 18 ∈ {11, 17}` Pruned-Boundary Bounce Lock -/

/-- **Theorem 2C-iii (`0` Axioms):** Reuses public `not_three_dvd_wordC_of_onesTotal_pos`
from `PrunedBoundaryRigidityBase` and `#610`'s `mod 9 ∈ {2, 8}` boundary rigidity. -/
theorem z3Output_not_dvd_three_and_boundary_bounce_mod18
    {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool} (hw : w ∈ ballotFinset 0 0 L) :
    ¬ (3 ∣ z3Output L w) ∧
    (L ≥ 3 → isFreeDepth (L - 1) = false → w ∈ prunedBoundaryFinset L → Odd (z3Output L w) →
      z3Output L w % 18 = 11 ∨ z3Output L w % 18 = 17) := by
  have ⟨hcons, _, _⟩ := z3Output_exact_and_no_wrap hL hw
  have hm_pos : 1 ≤ finOnes L w := by
    have hlt := (Finset.mem_filter.mp hw).2 ⟨0, by omega⟩
    have h1 : 1 ≤ onesTotal 1 (extWord L w) := by
      have : 2 ^ 1 < 3 ^ onesTotal 1 (extWord L w) := by simpa using hlt
      by_contra hn; push Not at hn
      have hz : onesTotal 1 (extWord L w) = 0 := by omega
      rw [hz] at this; omega
    have hmono : ∀ k : ℕ, 1 ≤ k → k ≤ L → onesTotal 1 (extWord L w) ≤ onesTotal k (extWord L w) := by
      intro k hk1 hkL; induction k with
      | zero => omega
      | succ j ih =>
          by_cases hj : j = 0
          · subst hj; rfl
          · rw [onesTotal_succ j]; exact (ih (by omega) (by omega)).trans (Nat.le_add_right _ _)
    exact h1.trans (hmono L hL le_rfl)
  constructor
  · intro h3z
    have h3_dvd_lhs : 3 ∣ 2 ^ L * z3Output L w := dvd_mul_of_dvd_right h3z _
    rw [hcons] at h3_dvd_lhs
    have h3_dvd_3m : 3 ∣ 3 ^ finOnes L w * (zPreimage L w).val :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : finOnes L w ≠ 0)) _
    have h3_dvd_C : 3 ∣ finWordC L w := (Nat.dvd_add_right h3_dvd_3m).mp h3_dvd_lhs
    exact not_three_dvd_wordC_of_onesTotal_pos L (extWord L w) hm_pos h3_dvd_C
  · intro hL3 hpruned hmem hodd
    have h9 := (pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity (by omega : 2 ≤ L) hpruned).2.1 w hmem
    have h9' := h9.2 hL3
    rcases hodd with ⟨k, hk⟩
    omega

end

end CollatzAnalytic.Z3OutputOddModulusEquidistBase

/- APAF Bioinformatics | Z3OutputOddModulusEquidistBase.lean | Approved | 2026-12-20 -/
