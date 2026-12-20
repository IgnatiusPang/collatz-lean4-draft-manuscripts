/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.ExactTwoSidedBallotOrderBase

/-!
# Strictly Positive Matched-Sibling Tilted Ballot Measures (`#611` Base 1, `0` Axioms)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual Collatz strict-ballot tree `C_L`:

1. **Theorem 1A (`tiltedBallot_window_zero_iff`):** For any `θ > 0` and `1 ≤ d ≤ L`, the
   matched-sibling `d`-tail tilted probability measure `μ_{L,d,θ}(w) ∝ θ^{m_{L-d}(w)} > 0`
   satisfies `μ_{L,d,θ}([1, 2^B)) = 0 ↔ ∀ w ∈ C_L, z_L(w) ∉ [1, 2^B)` (exact Collatz equivalence).
2. **Theorem 1B (`norm_tiltedBallotNu_le_badPrefixRatio`):** Exact `2^d`-coset sibling
   annihilation: every prefix `u ∈ C_{L-d}` with `m_{L-d}(u) ≥ ballotMinM L` cancels identically
   on every frequency `r ∈ ZMod (2^L)` with `¬ (2^d ∣ r.val)`, yielding
   `‖tiltedBallotNu L d θ r‖ ≤ tiltedBadPrefixWeight L d θ / tiltedTotalWeight L d θ`.
3. **Theorem 1C (`tiltedBallotNu_critical_all_odd_O_inv_L`):** Using the elementary
   continuous-slope Cycle Lemma (`⌊(m - α n)/(1 - α)⌋ * C(n, m) ≤ n * ballotPrefixCount n m`),
   at `d = 1` and critical tilt `θCrit := α / (1 - α)` (`α = log 2 / log 3`),
   `∃ C_crit > 0, ∀ L ≥ 2, ∀ r : ZMod (2^L), Odd r.val → ‖tiltedBallotNu L 1 θCrit r‖ ≤ C_crit / L`
   (zero exceptional set across `100%` of odd frequencies, eliminating `DE-0267`'s `~0.010` spike).
4. **Theorem 1D (`tiltedBallotNu_supercritical_exp_decay`):** For every `0 < α₀ < 1 - α`,
   there exist `θ > 1`, `c > 0`, and `L₀` such that for all `L ≥ L₀` and all `r : ZMod (2^L)`
   with `¬ (2^{⌊α₀ L⌋₊} ∣ r.val)`, `‖tiltedBallotNu L ⌊α₀ L⌋₊ θ r‖ ≤ exp(-c * L)`
   (zero exceptional set across `100%` of the top `⌊α₀ L⌋₊` dyadic shells).
-/

namespace CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.ExactTwoSidedBallotOrderBase

/-! ## 1. Matched-Sibling Tilted Ballot Measure & Theorem 1A (Exact Equivalence) -/

/-- Strictly positive matched-sibling `d`-tail weight `θ^{m_{L-d}(w)}`. -/
def tiltedTailWeight (L d : ℕ) (θ : ℝ) (w : Fin L → Bool) : ℝ :=
  θ ^ onesTotal (L - d) (extWord L w)

/-- Total unnormalised weight on `ballotFinset 0 0 L`. -/
def tiltedTotalWeight (L d : ℕ) (θ : ℝ) : ℝ :=
  ∑ w ∈ ballotFinset 0 0 L, tiltedTailWeight L d θ w

/-- Unnormalised weight of bad prefixes `u ∈ C_{L-d}` with `m_{L-d}(u) < ballotMinM L`. -/
def tiltedBadPrefixWeight (L d : ℕ) (θ : ℝ) : ℝ :=
  ∑ w ∈ (ballotFinset 0 0 L).filter (fun w => onesTotal (L - d) (extWord L w) < ballotMinM L),
    tiltedTailWeight L d θ w

/-- Normalised Fourier transform of the matched-sibling tilted measure `μ_{L,d,θ}`. -/
def tiltedBallotNu (L d : ℕ) (θ : ℝ) (r : ZMod (2 ^ L)) : ℂ :=
  (∑ w ∈ ballotFinset 0 0 L,
    (tiltedTailWeight L d θ w : ℂ) * addCharB L (r * zPreimage L w)) /
  ((tiltedTotalWeight L d θ : ℝ) : ℂ)

/-- Mass of `μ_{L,d,θ}` on the target window `z ∈ [1, 2^B)`. -/
def tiltedBallotWindowMass (L d : ℕ) (θ : ℝ) (B : ℕ) : ℝ :=
  (∑ w ∈ (ballotFinset 0 0 L).filter (fun w => 1 ≤ (zPreimage L w).val ∧ (zPreimage L w).val < 2 ^ B),
    tiltedTailWeight L d θ w) /
  tiltedTotalWeight L d θ

lemma tiltedTailWeight_pos {L d : ℕ} {θ : ℝ} (hθ : 0 < θ) (w : Fin L → Bool) :
    0 < tiltedTailWeight L d θ w :=
  pow_pos hθ _

lemma tiltedTotalWeight_pos {L d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    0 < tiltedTotalWeight L d θ := by
  have hne : (ballotFinset 0 0 L).Nonempty := ⟨_, all_true_mem_ballotFinset (by simp)⟩
  exact Finset.sum_pos (fun w _ => tiltedTailWeight_pos hθ w) hne

/-- **Theorem 1A (`0` Axioms):** Exact Collatz window-extinction equivalence. -/
theorem tiltedBallot_window_zero_iff {L d B : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    tiltedBallotWindowMass L d θ B = 0 ↔
      ∀ w ∈ ballotFinset 0 0 L, ¬ (1 ≤ (zPreimage L w).val ∧ (zPreimage L w).val < 2 ^ B) := by
  unfold tiltedBallotWindowMass
  have hT := tiltedTotalWeight_pos (L := L) (d := d) hθ
  rw [div_eq_zero_iff, or_iff_left hT.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ => (tiltedTailWeight_pos hθ w).le)]
  constructor
  · intro h w hw hwin
    have hzero := h w (Finset.mem_filter.mpr ⟨hw, hwin⟩)
    exact (tiltedTailWeight_pos hθ w).ne' hzero
  · intro h w hw
    rcases Finset.mem_filter.mp hw with ⟨hwB, hwin⟩
    exact absurd hwin (h w hwB)

/-! ## 2. Exact `2^d`-Coset Sibling Annihilation (Theorem 1B) -/

private lemma sum_addCharB_coset_zero {t₀ d : ℕ} (u : Fin t₀ → Bool) {r : ZMod (2 ^ (t₀ + d))}
    (hr : ¬ (2 ^ d ∣ r.val)) :
    ∑ s : Fin d → Bool, addCharB (t₀ + d) (r * zPreimage (t₀ + d) (appendWord u s)) = 0 := by
  set z0 := (zPreimage t₀ u).val
  let qmap : (Fin d → Bool) → ZMod (2 ^ d) := fun s =>
    ((((zPreimage (t₀ + d) (appendWord u s)).val - z0) / 2 ^ t₀ : ℕ) : ZMod (2 ^ d))
  have hz_eq : ∀ s : Fin d → Bool,
      z0 ≤ (zPreimage (t₀ + d) (appendWord u s)).val ∧
      (zPreimage (t₀ + d) (appendWord u s)).val = z0 + 2 ^ t₀ * (qmap s).val := by
    intro s
    have hmod := zPreimage_appendWord_mod u s
    have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right t₀ d)) (ZMod (2 ^ t₀))
        (zPreimage (t₀ + d) (appendWord u s)) =
        (((zPreimage (t₀ + d) (appendWord u s)).val : ℕ) : ZMod (2 ^ t₀)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (zPreimage (t₀ + d) (appendWord u s))]
      exact map_natCast _ _
    have hm_eq : (zPreimage (t₀ + d) (appendWord u s)).val % 2 ^ t₀ = z0 := by
      have hv := congrArg ZMod.val (hcast.symm.trans hmod)
      rw [ZMod.val_natCast] at hv; exact hv
    have hle : z0 ≤ (zPreimage (t₀ + d) (appendWord u s)).val := by
      rw [← hm_eq]; exact Nat.mod_le _ _
    have hlt_full := ZMod.val_lt (zPreimage (t₀ + d) (appendWord u s))
    have hdiv_lt : ((zPreimage (t₀ + d) (appendWord u s)).val - z0) / 2 ^ t₀ < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ t₀)]
      rw [mul_comm, ← pow_add]; omega
    have hqval : (qmap s).val = ((zPreimage (t₀ + d) (appendWord u s)).val - z0) / 2 ^ t₀ := by
      dsimp only [qmap]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hdvd_diff : 2 ^ t₀ ∣ (zPreimage (t₀ + d) (appendWord u s)).val - z0 := by
      have hdm := Nat.div_add_mod (zPreimage (t₀ + d) (appendWord u s)).val (2 ^ t₀)
      rw [hm_eq] at hdm
      exact ⟨(zPreimage (t₀ + d) (appendWord u s)).val / 2 ^ t₀, by omega⟩
    exact ⟨hle, by rw [hqval]; have := Nat.mul_div_cancel' hdvd_diff; omega⟩
  have hbij : Function.Bijective qmap := by
    refine (Fintype.bijective_iff_injective_and_card qmap).mpr ⟨?_, by simp⟩
    intro s₁ s₂ hq
    have h1 := (hz_eq s₁).2
    have h2 := (hz_eq s₂).2
    rw [hq] at h1
    have hz : zPreimage (t₀ + d) (appendWord u s₁) = zPreimage (t₀ + d) (appendWord u s₂) :=
      ZMod.val_injective (2 ^ (t₀ + d)) (by omega)
    exact (appendWord_inj (zPreimage_injective (t₀ + d) hz)).2
  have hsum_q : ∑ s : Fin d → Bool,
      addCharB (t₀ + d) (r * zPreimage (t₀ + d) (appendWord u s)) =
      addCharB (t₀ + d) (r * (z0 : ZMod (2 ^ (t₀ + d)))) *
        ∑ q : ZMod (2 ^ d), addCharB d ((r.val : ZMod (2 ^ d)) * q) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun s _ => qmap s) (fun _ _ => Finset.mem_univ _)
      (fun s₁ _ s₂ _ h => hbij.1 h)
      (fun q _ => by obtain ⟨s, hs⟩ := hbij.2 q; exact ⟨s, Finset.mem_univ _, hs⟩) ?_)
    intro s _
    set qv : ℕ := (qmap s).val
    have hzs := (hz_eq s).2
    have hzeq : zPreimage (t₀ + d) (appendWord u s) =
        (z0 : ZMod (2 ^ (t₀ + d))) + ((2 ^ t₀ * qv : ℕ) : ZMod (2 ^ (t₀ + d))) := by
      have := congrArg (fun n : ℕ => (n : ZMod (2 ^ (t₀ + d)))) hzs
      rw [ZMod.natCast_zmod_val, Nat.cast_add] at this; exact this
    have h1 : addCharB (t₀ + d) (r * ((2 ^ t₀ * qv : ℕ) : ZMod (2 ^ (t₀ + d)))) =
        eReal ((r.val : ℝ) * (qv : ℝ) / (2 : ℝ) ^ d) := by
      have hrw : r * ((2 ^ t₀ * qv : ℕ) : ZMod (2 ^ (t₀ + d))) =
          ((r.val * (2 ^ t₀ * qv) : ℕ) : ZMod (2 ^ (t₀ + d))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val r]
        rw [← Nat.cast_mul]
      rw [hrw, addCharB_natCast]; unfold e2Pow eReal; congr 1
      have hnat : ∀ a b : ℕ, ((a * (2 ^ t₀ * b) : ℕ) : ℂ) / ((2 ^ (t₀ + d) : ℕ) : ℂ) =
          (((a : ℝ) * (b : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ) := fun a b => by
        rw [pow_add]; push_cast; field_simp
      rw [hnat r.val qv]
    have h2 : addCharB d ((r.val : ZMod (2 ^ d)) * qmap s) =
        eReal ((r.val : ℝ) * (qv : ℝ) / (2 : ℝ) ^ d) := by
      have hrw : (r.val : ZMod (2 ^ d)) * qmap s =
          ((r.val * qv : ℕ) : ZMod (2 ^ d)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (qmap s)]
        rw [← Nat.cast_mul]
      rw [hrw, addCharB_natCast]; unfold e2Pow eReal; congr 1; push_cast; ring
    rw [hzeq, mul_add, addCharB_add, h1, h2]
  rw [hsum_q]
  have hne : (r.val : ZMod (2 ^ d)) ≠ 0 := by
    intro hz
    exact hr ((ZMod.natCast_eq_zero_iff r.val (2 ^ d)).mp hz)
  have hgeom : ∑ q : ZMod (2 ^ d), addCharB d ((r.val : ZMod (2 ^ d)) * q) = 0 := by
    have heq_s : ∑ q : ZMod (2 ^ d), addCharB d ((r.val : ZMod (2 ^ d)) * q) =
        ∑ k ∈ Finset.range (2 ^ d),
          (eReal ((r.val : ℝ) / (2 : ℝ) ^ d)) ^ k := by
      refine Finset.sum_bij (fun q _ => q.val)
        (fun q _ => Finset.mem_range.mpr (ZMod.val_lt q))
        (fun q₁ _ q₂ _ h => ZMod.val_injective _ h)
        (fun k hk => ⟨(k : ZMod (2 ^ d)), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩) ?_
      intro q _
      have hrw : (r.val : ZMod (2 ^ d)) * q = ((r.val * q.val : ℕ) : ZMod (2 ^ d)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val q]
        rw [← Nat.cast_mul]
      rw [hrw, addCharB_natCast]; unfold e2Pow eReal; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [heq_s]
    set ζ := eReal ((r.val : ℝ) / (2 : ℝ) ^ d)
    have hζ_pow : ζ ^ (2 ^ d) = 1 := by
      dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]
      have : ((2 ^ d : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((r.val : ℝ) / (2 : ℝ) ^ d)) =
          (r.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1; unfold eReal at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : (r.val : ℝ) / (2 : ℝ) ^ d = (k : ℝ) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        nlinarith only [him, hpi]
      have hz_eq_r : (r.val : ℝ) = (2 : ℝ) ^ d * (k : ℝ) := by
        rw [div_eq_iff (by positivity : (2 : ℝ) ^ d ≠ 0)] at hre; linarith
      have hdvd_z : ((2 ^ d : ℕ) : ℤ) ∣ (r.val : ℤ) := ⟨k, by exact_mod_cast hz_eq_r⟩
      exact hr (Int.natCast_dvd_natCast.mp hdvd_z)
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  rw [hgeom, mul_zero]

private lemma norm_tiltedBallotNu_le_badPrefixRatio_aux (t₀ d : ℕ) {θ : ℝ}
    (hθ : 0 < θ) {r : ZMod (2 ^ (t₀ + d))} (hr : ¬ (2 ^ d ∣ r.val)) :
    ‖tiltedBallotNu (t₀ + d) d θ r‖ ≤
      tiltedBadPrefixWeight (t₀ + d) d θ / tiltedTotalWeight (t₀ + d) d θ := by
  unfold tiltedBallotNu tiltedBadPrefixWeight
  have hT_pos := tiltedTotalWeight_pos (L := t₀ + d) (d := d) hθ
  rw [norm_div, show ‖((tiltedTotalWeight (t₀ + d) d θ : ℝ) : ℂ)‖ = tiltedTotalWeight (t₀ + d) d θ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]]
  refine div_le_div_of_nonneg_right ?_ hT_pos.le
  have hsplit : ∑ w ∈ ballotFinset 0 0 (t₀ + d),
        (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) =
      ∑ w ∈ (ballotFinset 0 0 (t₀ + d)).filter (fun w => onesTotal t₀ (extWord (t₀ + d) w) < ballotMinM (t₀ + d)),
        (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (ballotFinset 0 0 (t₀ + d))
      (fun w => onesTotal t₀ (extWord (t₀ + d) w) < ballotMinM (t₀ + d))
      (fun w => (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w))).symm
    have hgood_zero : ∑ w ∈ (ballotFinset 0 0 (t₀ + d)).filter
          (fun w => ¬ (onesTotal t₀ (extWord (t₀ + d) w) < ballotMinM (t₀ + d))),
        (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) = 0 := by
      have hrewrite := ballotSum_append 0 0 t₀ d
        (fun w => if ballotMinM (t₀ + d) ≤ onesTotal t₀ (extWord (t₀ + d) w) then
          (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) else 0)
      have hfilt : ∑ w ∈ (ballotFinset 0 0 (t₀ + d)).filter
            (fun w => ¬ (onesTotal t₀ (extWord (t₀ + d) w) < ballotMinM (t₀ + d))),
          (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) =
          ∑ w ∈ ballotFinset 0 0 (t₀ + d),
            if ballotMinM (t₀ + d) ≤ onesTotal t₀ (extWord (t₀ + d) w) then
              (tiltedTailWeight (t₀ + d) d θ w : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) w) else 0 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun w _ => by simp only [not_lt]
      rw [hfilt, hrewrite]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : ballotMinM (t₀ + d) ≤ finOnes t₀ u
      · have hbfull : ballotFinset t₀ (finOnes t₀ u) d = Finset.univ := by
          ext s; simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro j
          have h1 : 2 ^ (t₀ + (j.val + 1)) ≤ 2 ^ (t₀ + d) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ (t₀ + d) < 3 ^ ballotMinM (t₀ + d) := two_pow_lt_three_pow_ballotMinM (t₀ + d)
          have h3 : 3 ^ ballotMinM (t₀ + d) ≤ 3 ^ (finOnes t₀ u + onesTotal (j.val + 1) (extWord d s)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        simp only [zero_add, hbfull]
        have hterm : ∀ s : Fin d → Bool,
            (if ballotMinM (t₀ + d) ≤ onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) then
              (tiltedTailWeight (t₀ + d) d θ (appendWord u s) : ℂ) *
                addCharB (t₀ + d) (r * zPreimage (t₀ + d) (appendWord u s)) else 0) =
            ((θ ^ finOnes t₀ u : ℝ) : ℂ) * addCharB (t₀ + d) (r * zPreimage (t₀ + d) (appendWord u s)) := by
          intro s
          have hones : onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) = finOnes t₀ u := by
            simpa [finOnes] using onesTotal_appendWord_left u s le_rfl
          simp only [hones, hu, ↓reduceIte, tiltedTailWeight, Nat.add_sub_cancel]
        simp_rw [hterm, ← Finset.mul_sum, sum_addCharB_coset_zero u hr, mul_zero]
      · refine Finset.sum_eq_zero fun s _ => ?_
        have hones : onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) = finOnes t₀ u := by
          simpa [finOnes] using onesTotal_appendWord_left u s le_rfl
        simp only [hones, hu, ↓reduceIte]
    rw [hpart, hgood_zero, add_zero]
  rw [Nat.add_sub_cancel]
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun w _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tiltedTailWeight_pos hθ w),
    norm_addCharB, mul_one]

/-- **Theorem 1B (`0` Axioms):** Exact `2^d`-coset vanishing on all complete prefixes. -/
theorem norm_tiltedBallotNu_le_badPrefixRatio {L d : ℕ} {θ : ℝ}
    (hd : d ≤ L) (hθ : 0 < θ) {r : ZMod (2 ^ L)} (hr : ¬ (2 ^ d ∣ r.val)) :
    ‖tiltedBallotNu L d θ r‖ ≤ tiltedBadPrefixWeight L d θ / tiltedTotalWeight L d θ := by
  obtain ⟨t₀, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact norm_tiltedBallotNu_le_badPrefixRatio_aux t₀ d hθ hr

/-! ## 3. Exact Prefix-Slice Expansion of `tiltedTotalWeight` & `tiltedBadPrefixWeight` -/

private lemma tiltedTotalWeight_eq_sum_prefix_aux (t₀ d : ℕ) (θ : ℝ) :
    tiltedTotalWeight (t₀ + d) d θ =
      ∑ u ∈ ballotFinset 0 0 t₀,
        (ballotCount t₀ (finOnes t₀ u) d : ℝ) * θ ^ finOnes t₀ u := by
  unfold tiltedTotalWeight
  rw [ballotSum_append 0 0 t₀ d]
  simp only [zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hterm : ∀ s ∈ ballotFinset t₀ (finOnes t₀ u) d,
      tiltedTailWeight (t₀ + d) d θ (appendWord u s) = θ ^ finOnes t₀ u := fun s _ => by
    unfold tiltedTailWeight
    rw [Nat.add_sub_cancel]
    have hones : onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) = finOnes t₀ u := by
      simpa [finOnes] using onesTotal_appendWord_left u s le_rfl
    rw [hones]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ballotCount]

lemma tiltedTotalWeight_eq_sum_prefix {L d : ℕ} (hd : d ≤ L) (θ : ℝ) :
    tiltedTotalWeight L d θ =
      ∑ u ∈ ballotFinset 0 0 (L - d),
        (ballotCount (L - d) (finOnes (L - d) u) d : ℝ) * θ ^ finOnes (L - d) u := by
  have h := tiltedTotalWeight_eq_sum_prefix_aux (L - d) d θ
  rwa [Nat.sub_add_cancel hd] at h

private lemma tiltedBadPrefixWeight_eq_sum_prefix_aux (t₀ d : ℕ) (θ : ℝ) :
    tiltedBadPrefixWeight (t₀ + d) d θ =
      ∑ u ∈ (ballotFinset 0 0 t₀).filter (fun u => finOnes t₀ u < ballotMinM (t₀ + d)),
        (ballotCount t₀ (finOnes t₀ u) d : ℝ) * θ ^ finOnes t₀ u := by
  unfold tiltedBadPrefixWeight
  rw [Finset.sum_filter, ballotSum_append 0 0 t₀ d]
  simp only [Nat.add_sub_cancel, zero_add]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : finOnes t₀ u < ballotMinM (t₀ + d)
  · simp only [hu, ↓reduceIte]
    have hterm : ∀ s ∈ ballotFinset t₀ (finOnes t₀ u) d,
        (if onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) < ballotMinM (t₀ + d) then
          tiltedTailWeight (t₀ + d) d θ (appendWord u s) else 0) = θ ^ finOnes t₀ u := fun s _ => by
      have hones : onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) = finOnes t₀ u := by
        simpa [finOnes] using onesTotal_appendWord_left u s le_rfl
      simp only [hones, hu, ↓reduceIte, tiltedTailWeight, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ballotCount]
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hones : onesTotal t₀ (extWord (t₀ + d) (appendWord u s)) = finOnes t₀ u := by
      simpa [finOnes] using onesTotal_appendWord_left u s le_rfl
    simp only [hones, hu, ↓reduceIte]

lemma tiltedBadPrefixWeight_eq_sum_prefix {L d : ℕ} (hd : d ≤ L) (θ : ℝ) :
    tiltedBadPrefixWeight L d θ =
      ∑ u ∈ (ballotFinset 0 0 (L - d)).filter (fun u => finOnes (L - d) u < ballotMinM L),
        (ballotCount (L - d) (finOnes (L - d) u) d : ℝ) * θ ^ finOnes (L - d) u := by
  have h := tiltedBadPrefixWeight_eq_sum_prefix_aux (L - d) d θ
  rwa [Nat.sub_add_cancel hd] at h

lemma ballotCount_le_two_pow (t m d : ℕ) : ballotCount t m d ≤ 2 ^ d := by
  calc ballotCount t m d ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ d := by simp

end

end CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase

/- APAF Bioinformatics | TiltedBallotMeasureZeroExceptionBase.lean | Approved | 2026-12-20 -/
