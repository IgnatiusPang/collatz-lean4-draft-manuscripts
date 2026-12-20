/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TentCutoffAndFourierInversionBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
import CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
import CollatzAnalytic.TwistedModQBallotSupermartingaleBase

/-!
# Slice Fourier Expansion & `twistedQNu` Domination (`#614` Base 2C-Helper)

Modular helper module split from `Z3OutputOddModulusEquidistBase.lean` providing:
- `twistedQ_char_orth_slice`: character orthogonality over `finOnes L w % d₀ = j`.
- `pow_three_mod_totient_eq` and `zmodQ_delta_eq_sub_signedDist`.
- `slice_term_to_twistedQ` and `slice_fourier_expand_to_twistedQ` with opaque `d₀` and `Δ`
  parameters (preventing `whnf` unfolding of `Nat.totient` / `signedDistQ`, zero `maxHeartbeats`).
- `norm_sum_z2_q0_slice_le`: single-slice bound on actual unweighted `C_L`.
-/

namespace CollatzAnalytic.Z3OutputSliceFourierBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
open CollatzAnalytic.TwistedModQBallotSupermartingaleBase

lemma twistedQ_char_orth_slice
    {L q₀ d₀ j : ℕ} (hd₀_pos : 1 ≤ d₀) (hj_lt : j < d₀) (Δ : ZMod (q₀ * 2 ^ L)) :
    ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
      addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
        ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ) =
    (∑ h ∈ Finset.range d₀,
      eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
      twistedQSum q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L Δ) / (d₀ : ℂ) := by
  have hd₀_ne : (d₀ : ℂ) ≠ 0 := by exact_mod_cast (by omega : d₀ ≠ 0)
  have hterm : ∀ h ∈ Finset.range d₀,
      eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
        twistedQSum q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L Δ =
      ∑ w ∈ ballotFinset 0 0 L,
        eReal ((h : ℝ) * ((finOnes L w : ℝ) - (j : ℝ)) / (d₀ : ℝ)) *
          addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
            ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ) := fun h _ => by
    unfold twistedQSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc]; refine congrArg (· * _) ?_
    unfold eReal; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hin : ∀ w ∈ ballotFinset 0 0 L,
      ∑ h ∈ Finset.range d₀,
        eReal ((h : ℝ) * ((finOnes L w : ℝ) - (j : ℝ)) / (d₀ : ℝ)) *
          addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
            ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ) =
      if finOnes L w % d₀ = j then
        (d₀ : ℂ) * addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
          ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ)
      else 0 := fun w _ => by
    rw [← Finset.sum_mul, char_orth_nat d₀ j (finOnes L w) (by omega) hj_lt]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hin, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum, mul_div_cancel_left₀ _ hd₀_ne]

lemma pow_three_mod_totient_eq {q₀ d₀ j m : ℕ} (h3 : ¬ (3 ∣ q₀))
    (hd₀ : d₀ = Nat.totient q₀) (hmod : m % d₀ = j) :
    (3 : ℤ) ^ m ≡ (3 : ℤ) ^ j [ZMOD (q₀ : ℤ)] := by
  subst hd₀
  have htot : 3 ^ Nat.totient q₀ ≡ 1 [MOD q₀] :=
    Nat.ModEq.pow_totient (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  have hnat : 3 ^ m ≡ 3 ^ j [MOD q₀] := by
    rw [show m = Nat.totient q₀ * (m / Nat.totient q₀) + j by
      rw [← hmod]; exact (Nat.div_add_mod _ _).symm, pow_add, pow_mul]
    simpa [one_pow, one_mul] using (htot.pow (m / Nat.totient q₀)).mul_right (3 ^ j)
  exact_mod_cast hnat

lemma zmodQ_delta_eq_sub_signedDist {L q₀ b : ℕ} {s : ℤ} (r : ZMod (2 ^ L)) :
    (((q₀ : ℤ) * (r.val : ℤ) - (b : ℤ) * ((2 ^ L : ℕ) : ℤ) : ℤ) : ZMod (q₀ * 2 ^ L)) =
    (((q₀ : ℤ) * s - signedDistQ L q₀ b s r : ℤ) : ZMod (q₀ * 2 ^ L)) := by
  have hdvd : ((q₀ * 2 ^ L : ℕ) : ℤ) ∣ (signedNumQ L q₀ b s r - signedDistQ L q₀ b s r) :=
    signedDistQ_dvd_sub L q₀ b s r
  have hdiff : ((q₀ * 2 ^ L : ℕ) : ℤ) ∣
      (((q₀ : ℤ) * (r.val : ℤ) - (b : ℤ) * ((2 ^ L : ℕ) : ℤ)) -
       ((q₀ : ℤ) * s - signedDistQ L q₀ b s r)) := by
    have heq : ((q₀ : ℤ) * (r.val : ℤ) - (b : ℤ) * ((2 ^ L : ℕ) : ℤ)) -
        ((q₀ : ℤ) * s - signedDistQ L q₀ b s r) =
        -(signedNumQ L q₀ b s r - signedDistQ L q₀ b s r) := by unfold signedNumQ; ring
    rw [heq]; exact dvd_neg.mpr hdvd
  have h0 : ((((q₀ : ℤ) * (r.val : ℤ) - (b : ℤ) * ((2 ^ L : ℕ) : ℤ)) -
      ((q₀ : ℤ) * s - signedDistQ L q₀ b s r) : ℤ) : ZMod (q₀ * 2 ^ L)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff
  rw [Int.cast_sub] at h0
  exact sub_eq_zero.mp h0

private lemma slice_term_to_twistedQ
    {L q₀ a u_L b d₀ j : ℕ} (hq_pos : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    (hd₀ : d₀ = Nat.totient q₀) (hd₀_pos : 1 ≤ d₀) (hj_lt : j < d₀)
    (hb_eq : (b : ℤ) ≡ (a * u_L * 3 ^ j : ℕ) [ZMOD (q₀ : ℤ)])
    (r : ZMod (2 ^ L)) (Δ : ZMod (q₀ * 2 ^ L))
    (hΔ : (((q₀ : ℤ) * (r.val : ℤ) - (b : ℤ) * ((2 ^ L : ℕ) : ℤ) : ℤ) : ZMod (q₀ * 2 ^ L)) = Δ) :
    (∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
        eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
          addCharB L (r * zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) =
    (∑ h ∈ Finset.range d₀,
        eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
        twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L Δ) / (d₀ : ℂ) := by
  have huni : ∀ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
      eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * addCharB L (r * zPreimage L w) =
      addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
        ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ) := by
    intro w hw
    have h3pow := pow_three_mod_totient_eq h3 hd₀ (Finset.mem_filter.mp hw).2
    have hb_w : (b : ℤ) ≡ (a * u_L * 3 ^ finOnes L w : ℕ) [ZMOD (q₀ : ℤ)] :=
      hb_eq.trans (by push_cast; exact h3pow.symm.mul_left ((a : ℤ) * (u_L : ℤ)))
    have hu := z3Output_phase_unification_mod_q2 hq_pos h3 r hb_w
    dsimp only at hu; rw [hu, hΔ, zero_add]
  have huni_sum : ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
      eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * addCharB L (r * zPreimage L w) =
      ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
        addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
          ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ) := Finset.sum_congr rfl huni
  rw [huni_sum, twistedQ_char_orth_slice hd₀_pos hj_lt Δ]
  have hdiv_swap : ∀ (x d C : ℂ), x / d / C = x / C / d := fun x d C => by
    rw [div_div, div_div, mul_comm]
  rw [hdiv_swap, Finset.sum_div]
  refine congrArg (· / (d₀ : ℂ)) (Finset.sum_congr rfl fun h _ => ?_)
  rw [twistedQNu, mul_div_assoc]

private lemma slice_fourier_expand_to_twistedQ
    {L q₀ a u_L b d₀ j : ℕ} {s : ℤ} (hq_odd : Odd q₀) (h3 : ¬ (3 ∣ q₀))
    (hd₀ : d₀ = Nat.totient q₀) (hj_lt : j < d₀)
    (hb_eq : (b : ℤ) ≡ (a * u_L * 3 ^ j : ℕ) [ZMOD (q₀ : ℤ)])
    (f : ZMod (2 ^ L) → ℂ) :
    let dOf := signedDistQ L q₀ b s
    let cHat : ZMod (2 ^ L) → ℂ := fun r =>
      (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
    let T_avg : ZMod (2 ^ L) → ℂ := fun r =>
      (∑ h ∈ Finset.range d₀,
        eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
        twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L
          ((((q₀ : ℤ) * s - dOf r : ℤ) : ZMod (q₀ * 2 ^ L)))) / (d₀ : ℂ)
    (∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
        eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w)) /
      ((ballotCount 0 0 L : ℝ) : ℂ) =
    ∑ r : ZMod (2 ^ L), cHat r * T_avg r := by
  intro dOf cHat T_avg
  have hq_pos : 1 ≤ q₀ := by rcases hq_odd with ⟨u, rfl⟩; omega
  have hd₀_pos : 1 ≤ d₀ := hd₀ ▸ Nat.totient_pos.mpr (by omega)
  let S_j : Finset (Fin L → Bool) := (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j)
  have hinv : ∀ w : Fin L → Bool,
      f (zPreimage L w) = ∑ r : ZMod (2 ^ L), cHat r * addCharB L (r * zPreimage L w) :=
    fun w => zmod_fourier_inversion L f (zPreimage L w)
  have h1 : ∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w) =
      ∑ r : ZMod (2 ^ L), cHat r *
        ∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
          addCharB L (r * zPreimage L w) := by
    calc _ = ∑ w ∈ S_j, ∑ r : ZMod (2 ^ L),
            cHat r * (eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
              addCharB L (r * zPreimage L w)) :=
          Finset.sum_congr rfl fun w _ => by
            rw [hinv w, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_div_assoc]
  exact congrArg (cHat r * ·)
    (slice_term_to_twistedQ hq_pos h3 hd₀ hd₀_pos hj_lt hb_eq r
      ((((q₀ : ℤ) * s - dOf r : ℤ) : ZMod (q₀ * 2 ^ L)))
      (zmodQ_delta_eq_sub_signedDist (L := L) (q₀ := q₀) (b := b) (s := s) r))

/-- Single-slice `finOnes L w % φ(q₀) = j` exponential-sum bound on actual unweighted `C_L`. -/
lemma norm_sum_z2_q0_slice_le {L q₀ a u_L b j m M : ℕ} {s : ℤ} {ε δ_pk bd_err : ℝ}
    (hq_odd : Odd q₀) (h3 : ¬ (3 ∣ q₀)) (hb_nd : ¬ (q₀ ∣ b))
    (hj_lt : j < Nat.totient q₀)
    (hm_ge1 : 1 ≤ m) (h2m_le : 2 * m ≤ 2 ^ L)
    (hε_pos : 0 < ε) (hm_half : ε * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ))
    (hM_pos : 1 ≤ M) (hδ_nn : 0 ≤ δ_pk)
    (hb_eq : (b : ℤ) ≡ (a * u_L * 3 ^ j : ℕ) [ZMOD (q₀ : ℤ)])
    (hpeak : ∀ h ∈ Finset.range (Nat.totient q₀),
      ∀ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ¬ ((q₀ : ℤ) ∣ ((q₀ : ℤ) * s - d)) →
        ‖twistedQNu q₀ (eReal ((h : ℝ) / (Nat.totient q₀ : ℝ))) 0 0 L
          ((((q₀ : ℤ) * s - d : ℤ) : ZMod (q₀ * 2 ^ L)))‖ ≤ δ_pk)
    (hdisc_bd :
      (∑ w ∈ ballotFinset 0 0 L,
          ‖eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
                  (b : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ)) -
           (tentCutoff (2 ^ L) m (zPreimage L w).val : ℂ) *
             eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
                    (b : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ))‖) /
        (ballotCount 0 0 L : ℝ) ≤ bd_err) :
    let d₀ := Nat.totient q₀
    let C_f := (q₀ : ℝ) ^ 2 / (2 * ε)
    ‖(∑ w ∈ (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j),
        eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) *
        eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
               (b : ℝ) * ((zPreimage L w).val : ℝ) / (q₀ : ℝ))) /
      ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤
    bd_err + ((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk + 2 * C_f / (M : ℝ) := by
  intro d₀ C_f
  have hq_pos : 1 ≤ q₀ := by rcases hq_odd with ⟨u, rfl⟩; omega
  have hd₀_pos : 1 ≤ d₀ := Nat.totient_pos.mpr (by omega)
  have hCf_pos : 0 < C_f := by positivity
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hC_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  let g : ZMod (2 ^ L) → ℂ := fun z =>
    eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) + (b : ℝ) * (z.val : ℝ) / (q₀ : ℝ))
  let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
  let cHat : ZMod (2 ^ L) → ℂ := fun r =>
    (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
  let dOf : ZMod (2 ^ L) → ℤ := signedDistQ L q₀ b s
  let S_j : Finset (Fin L → Bool) := (ballotFinset 0 0 L).filter (fun w => finOnes L w % d₀ = j)
  have hsplit_gf :
      (∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * g (zPreimage L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ) =
      (∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * (g (zPreimage L w) - f (zPreimage L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) +
      (∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun _ _ => by ring)
  have hbd_norm :
      ‖(∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * (g (zPreimage L w) - f (zPreimage L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ bd_err := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC_pos]
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hC_pos.le).trans hdisc_bd
    calc ∑ w ∈ S_j, ‖eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * (g (zPreimage L w) - f (zPreimage L w))‖
        = ∑ w ∈ S_j, ‖g (zPreimage L w) - f (zPreimage L w)‖ :=
            Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_eReal, one_mul]
      _ ≤ ∑ w ∈ ballotFinset 0 0 L, ‖g (zPreimage L w) - f (zPreimage L w)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  let T_avg : ZMod (2 ^ L) → ℂ := fun r =>
    (∑ h ∈ Finset.range d₀,
        eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
        twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L
          ((((q₀ : ℤ) * s - dOf r : ℤ) : ZMod (q₀ * 2 ^ L)))) / (d₀ : ℂ)
  have hT_le_one : ∀ r : ZMod (2 ^ L), ‖T_avg r‖ ≤ 1 := fun r => by
    dsimp only [T_avg]
    rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast (by omega : 0 < d₀))]
    calc _ ≤ ∑ h ∈ Finset.range d₀,
            ‖eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
              twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L
                ((((q₀ : ℤ) * s - dOf r : ℤ) : ZMod (q₀ * 2 ^ L)))‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Finset.range d₀, (1 : ℝ) := Finset.sum_le_sum fun h _ => by
            rw [norm_mul, norm_eReal, one_mul]
            exact norm_twistedQNu_le_one (norm_eReal _) (by decide) _
      _ = (d₀ : ℝ) := by simp
  have hT_le_δ : ∀ r : ZMod (2 ^ L), (dOf r).natAbs ≤ M → ‖T_avg r‖ ≤ δ_pk := fun r hr => by
    have hnd_Δ : ¬ ((q₀ : ℤ) ∣ ((q₀ : ℤ) * s - dOf r)) := by
      intro hd
      have hqd : (q₀ : ℤ) ∣ dOf r := by
        have := dvd_sub (dvd_mul_right (q₀ : ℤ) s) hd; simpa using this
      have hdvd := signedDistQ_dvd_sub L q₀ b s r
      have hq_sub : (q₀ : ℤ) ∣ (signedNumQ L q₀ b s r - dOf r) :=
        (dvd_mul_right (q₀ : ℤ) ((2 ^ L : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
      have hq_num : (q₀ : ℤ) ∣ signedNumQ L q₀ b s r := by
        have := dvd_add hq_sub hqd; simpa using this
      have hq_bN : (q₀ : ℤ) ∣ (b : ℤ) * ((2 ^ L : ℕ) : ℤ) := by
        have h1 : signedNumQ L q₀ b s r = (b : ℤ) * ((2 ^ L : ℕ) : ℤ) + (q₀ : ℤ) * (s - (r.val : ℤ)) := by
          dsimp only [signedNumQ]; ring
        rw [h1] at hq_num
        exact (dvd_add_left (dvd_mul_right (q₀ : ℤ) _)).mp hq_num
      have hcop : Nat.Coprime q₀ (2 ^ L) :=
        Nat.Coprime.pow_right L ((Nat.prime_two.coprime_iff_not_dvd.mpr
          (by rcases hq_odd with ⟨u, rfl⟩; omega)).symm)
      exact hb_nd (hcop.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_mul])))
    have hd_mem : dOf r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hr))
    dsimp only [T_avg]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast (by omega : 0 < d₀))]
    calc _ ≤ ∑ h ∈ Finset.range d₀,
            ‖eReal (-((h : ℝ) * (j : ℝ) / (d₀ : ℝ))) *
              twistedQNu q₀ (eReal ((h : ℝ) / (d₀ : ℝ))) 0 0 L
                ((((q₀ : ℤ) * s - dOf r : ℤ) : ZMod (q₀ * 2 ^ L)))‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Finset.range d₀, δ_pk := Finset.sum_le_sum fun h hh => by
            rw [norm_mul, norm_eReal, one_mul]; exact hpeak h hh (dOf r) hd_mem hnd_Δ
      _ = δ_pk * (d₀ : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hf_eq :
      (∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ) =
      ∑ r : ZMod (2 ^ L), cHat r * T_avg r :=
    slice_fourier_expand_to_twistedQ hq_odd h3 rfl hj_lt hb_eq f
  have hcHat_bd : ∀ r : ZMod (2 ^ L), ‖cHat r‖ ≤ C_f / (((dOf r).natAbs : ℝ) ^ 2) := fun r =>
    norm_cHatQ_le_of_signedDist (s := s) hq_odd hb_nd hm_ge1 h2m_le hε_pos hm_half r
  have hpk_sum : ‖∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), cHat r * T_avg r‖ ≤
      ((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), ‖cHat r * T_avg r‖
        ≤ ∑ _r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), C_f * δ_pk := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hd_le := (Finset.mem_filter.mp hr).2
          have hnz := (signedDistQ_ne_zero_and_chord (s := s) hq_odd hb_nd r).1
          have hd1 : (1 : ℝ) ≤ ((dOf r).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hnz
          have hcb : ‖cHat r‖ ≤ C_f := (hcHat_bd r).trans (div_le_self hCf_pos.le (one_le_pow₀ hd1))
          rw [norm_mul]
          exact mul_le_mul hcb (hT_le_δ r hd_le) (norm_nonneg _) hCf_pos.le
      _ ≤ ((2 * M + 1 : ℕ) : ℝ) * (C_f * δ_pk) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          by_cases hne : (Finset.univ.filter (fun r => (dOf r).natAbs ≤ M)).Nonempty
          · rcases hne with ⟨r0, hr0⟩
            have hδ_nn' : 0 ≤ δ_pk := (norm_nonneg _).trans (hT_le_δ r0 (Finset.mem_filter.mp hr0).2)
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCf_pos.le hδ_nn')
            let B_set : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
            have hc : (Finset.univ.filter (fun r => (dOf r).natAbs ≤ M)).card ≤ B_set.card :=
              Finset.card_le_card_of_injOn dOf
                (fun r hr => Finset.mem_Icc.mpr (abs_le.mp (by
                  rw [← Int.natCast_natAbs]; exact_mod_cast (Finset.mem_filter.mp hr).2)))
                (fun _ _ _ _ h => signedDistQ_injective hq_odd h)
            have hBc : B_set.card = 2 * M + 1 := by dsimp only [B_set]; rw [Int.card_Icc]; omega
            exact_mod_cast hBc ▸ hc
          · have hempty : Finset.univ.filter (fun r => (dOf r).natAbs ≤ M) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp hne
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCf_pos.le hδ_nn)
      _ = ((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk := by ring
  have htl_sum : ‖∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), cHat r * T_avg r‖ ≤
      2 * C_f / (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), ‖cHat r * T_avg r‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), C_f / (((dOf r).natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hT_le_one r)).trans (hcHat_bd r)
      _ ≤ 2 * C_f * ∑ k ∈ Finset.Ioc M (q₀ * 2 ^ L), (1 : ℝ) / ((k : ℝ) ^ 2) := by
          have hd_le_all : ∀ r : ZMod (2 ^ L), (dOf r).natAbs ≤ q₀ * 2 ^ L := fun r =>
            (signedDistQ_ne_zero_and_chord (s := s) hq_odd hb_nd r).2.1
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun r => M < (dOf r).natAbs))
            (fun r => 0 ≤ dOf r) (fun r => C_f / (((dOf r).natAbs : ℝ) ^ 2))).symm
          rw [hsp]
          have hp := sum_tail_half_le (q := q₀) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := b) (s := s) hq_odd (by
              have s1 := (Finset.mem_filter.mp h1).2.2
              have s2 := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq; dsimp only [dOf] at s1 s2 heq; omega))
          have hn := sum_tail_half_le (q := q₀) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := b) (s := s) hq_odd (by
              have s1 := (Finset.mem_filter.mp h1).2.2
              have s2 := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq; dsimp only [dOf] at s1 s2 heq; omega))
          have heq1 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r) := by ext r; simp
          have heq2 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => ¬ 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r) := by ext r; simp
          rw [heq1, heq2]; linarith
      _ ≤ 2 * C_f * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (q₀ * 2 ^ L) hM_pos) (by positivity)
      _ = 2 * C_f / (M : ℝ) := by ring
  have hsp_f := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (2 ^ L)))
    (fun r => (dOf r).natAbs ≤ M) (fun r => cHat r * T_avg r)).symm
  rw [show (Finset.univ.filter (fun r => ¬ (dOf r).natAbs ≤ M)) =
      Finset.univ.filter (fun r => M < (dOf r).natAbs) by ext r; simp [not_le]] at hsp_f
  have hf_norm : ‖(∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w)) /
      ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ ((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk + 2 * C_f / (M : ℝ) := by
    rw [hf_eq, hsp_f]; exact (norm_add_le _ _).trans (add_le_add hpk_sum htl_sum)
  calc _ ≤ ‖(∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * (g (zPreimage L w) - f (zPreimage L w))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖ +
          ‖(∑ w ∈ S_j, eReal (((a * u_L : ℕ) : ℝ) * (finWordC L w : ℝ) / (q₀ : ℝ)) * f (zPreimage L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by rw [hsplit_gf]; exact norm_add_le _ _
    _ ≤ bd_err + (((2 * M + 1 : ℕ) : ℝ) * C_f * δ_pk + 2 * C_f / (M : ℝ)) := add_le_add hbd_norm hf_norm
    _ = _ := by ring

end

end CollatzAnalytic.Z3OutputSliceFourierBase

/- APAF Bioinformatics | Z3OutputSliceFourierBase.lean | Approved | 2026-12-20 -/
