/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore
import CollatzAnalytic.OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# OpenAI `DuffinSchaeffer/Reductions` Inhomogeneous Approximation, `{2, 3}` Wu Repulsion, & `IrrationalRotation` Birkhoff Decay (`#462`)

Clean-room formalisation combining three unconditional (`0`-premise) Diophantine tracks:
1. **OpenAI `DuffinSchaeffer/Reductions` Inhomogeneous Approximation Geometry:**
   Defines `oaiInhomApproxSet γ ψ q := {x : ℝ | distNearestInt (q * x - γ) < ψ q}` and totient
   mass `oaiTotientMass ψ q := (Nat.totient q : ℝ) / q * ψ q`, proving `0 ≤ oaiTotientMass ψ q ≤ ψ q`,
   integer-shift invariance `γ ↦ γ + k`, large-window collapse `1 / 2 < ψ q → oaiInhomApproxSet γ ψ q = univ`,
   and convergent Borel-Cantelli tail summability (`Summable (oaiTotientMass ψ)` and vanishing tails).
2. **`0`-Premise Inhomogeneous `{2, 3}` Wu `κ = 9` Rational-Shift Repulsion:**
   For `θ = Real.log 2 / Real.log 3` and any rational shift `a / b` (`1 ≤ b`, including `2 ≤ b`
   and `¬ (b ∣ a)`), clearing denominator `b` reduces `q θ - a / b` modulo `1` to `(b q) θ` modulo
   `ℤ`, yielding `(c₉ / b^10) / q^9 ≤ distNearestInt (q * θ - a / b)` from `#456` (`0` premises).
3. **OpenAI `IrrationalRotation` Quantitative Coboundary & Birkhoff Mode Decay:**
   Proves exact circle-character identity `‖oaiExpChar t - 1‖ = 2 * |Real.sin (π t)|`, finite-sum
   coboundary telescoping, and unconditional `O(|m|^9 / N)` Cesàro decay for `θ = Real.log 2 / Real.log 3`:
   `‖oaiBirkhoffMode θ x m N‖ ≤ 1 / (N * |sin (π m θ)|) ≤ 1 / (2 N distNearestInt (m θ)) ≤ (|m|^9 / (2 c₉)) / N`.
-/

namespace CollatzAnalytic.OpenAIInhomogeneousApproximationAndIrrationalRotationCore

open scoped BigOperators Topology
open Filter Set
open CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore
open CollatzAnalytic.OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore

noncomputable section

/-! ## 1. OpenAI `DuffinSchaeffer/Reductions` Inhomogeneous Approximation & Borel-Cantelli Geometry -/

/-- Nearest-integer distance satisfies `distNearestInt (y + k) = distNearestInt y` for `k : ℤ`. -/
lemma distNearestInt_add_int (y : ℝ) (k : ℤ) :
    distNearestInt (y + (k : ℝ)) = distNearestInt y := by
  refine le_antisymm ?_ ?_
  · calc distNearestInt (y + (k : ℝ))
        ≤ |(y + (k : ℝ)) - ((round y + k : ℤ) : ℝ)| := distNearestInt_le_abs_sub_int _ _
      _ = |y - (round y : ℝ)| := by push_cast; ring_nf
      _ = distNearestInt y := rfl
  · calc distNearestInt y
        ≤ |y - ((round (y + (k : ℝ)) - k : ℤ) : ℝ)| := distNearestInt_le_abs_sub_int _ _
      _ = |(y + (k : ℝ)) - (round (y + (k : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distNearestInt (y + (k : ℝ)) := rfl

/-- Nearest-integer distance is even: `distNearestInt (-y) = distNearestInt y`. -/
lemma distNearestInt_neg (y : ℝ) : distNearestInt (-y) = distNearestInt y := by
  refine le_antisymm ?_ ?_
  · calc distNearestInt (-y)
        ≤ |-y - ((-round y : ℤ) : ℝ)| := distNearestInt_le_abs_sub_int _ _
      _ = |-(y - (round y : ℝ))| := by push_cast; ring_nf
      _ = distNearestInt y := by rw [abs_neg]; rfl
  · calc distNearestInt y
        ≤ |y - ((-round (-y) : ℤ) : ℝ)| := distNearestInt_le_abs_sub_int _ _
      _ = |-(-y - (round (-y) : ℝ))| := by push_cast; ring_nf
      _ = distNearestInt (-y) := by rw [abs_neg]; rfl

/-- Inhomogeneous Diophantine approximation slice `{x : ℝ | distNearestInt (q x - γ) < ψ q}`. -/
def oaiInhomApproxSet (γ : ℝ) (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  {x : ℝ | distNearestInt ((q : ℝ) * x - γ) < ψ q}

/-- Euler totient Borel-Cantelli mass `(φ(q) / q) * ψ(q)`. -/
def oaiTotientMass (ψ : ℕ → ℝ) (q : ℕ) : ℝ :=
  (Nat.totient q : ℝ) / (q : ℝ) * ψ q

lemma oaiTotientMass_nonneg {ψ : ℕ → ℝ} {q : ℕ} (hψ : 0 ≤ ψ q) :
    0 ≤ oaiTotientMass ψ q := by
  unfold oaiTotientMass
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hψ

lemma oaiTotientMass_le {ψ : ℕ → ℝ} {q : ℕ} (hψ : 0 ≤ ψ q) :
    oaiTotientMass ψ q ≤ ψ q := by
  unfold oaiTotientMass
  by_cases hq : q = 0
  · subst hq; simp [hψ]
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hphi : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hdiv : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hphi
    calc (Nat.totient q : ℝ) / (q : ℝ) * ψ q
        ≤ 1 * ψ q := mul_le_mul_of_nonneg_right hdiv hψ
      _ = ψ q := one_mul _

lemma oaiInhomApproxSet_add_int (γ : ℝ) (k : ℤ) (ψ : ℕ → ℝ) (q : ℕ) :
    oaiInhomApproxSet (γ + (k : ℝ)) ψ q = oaiInhomApproxSet γ ψ q := by
  ext x
  simp only [oaiInhomApproxSet, Set.mem_ofPred_eq]
  have hsh : (q : ℝ) * x - (γ + (k : ℝ)) = ((q : ℝ) * x - γ) + ((-k : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsh, distNearestInt_add_int]

lemma oaiInhomApproxSet_eq_univ_of_half_lt (γ : ℝ) {ψ : ℕ → ℝ} {q : ℕ} (hψ : 1 / 2 < ψ q) :
    oaiInhomApproxSet γ ψ q = Set.univ := by
  ext x
  simp only [oaiInhomApproxSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact lt_of_le_of_lt (distNearestInt_le_half _) hψ

/-- Convergent Borel-Cantelli mass and tail decay for nonnegative summable radii `ψ`. -/
theorem oai_inhomApprox_summable_and_tail_decay {ψ : ℕ → ℝ}
    (hψ_nonneg : ∀ q, 0 ≤ ψ q) (hψ_sum : Summable ψ) :
    Summable (oaiTotientMass ψ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
        ∑' q : ℕ, ψ (q + Q) < ε := by
  have htot : Summable (oaiTotientMass ψ) :=
    Summable.of_nonneg_of_le (fun q => oaiTotientMass_nonneg (hψ_nonneg q))
      (fun q => oaiTotientMass_le (hψ_nonneg q)) hψ_sum
  refine ⟨htot, fun ε hε => ?_⟩
  have htend : Tendsto (fun Q : ℕ => ∑ k ∈ Finset.range Q, ψ k) atTop (𝓝 (∑' k : ℕ, ψ k)) :=
    hψ_sum.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun Q : ℕ => (∑' k : ℕ, ψ k) - ∑ k ∈ Finset.range Q, ψ k) atTop (𝓝 0) := by
    rw [← sub_self (∑' k : ℕ, ψ k)]
    exact tendsto_const_nhds.sub htend
  obtain ⟨Q₀, hQ₀⟩ := (hdiff.eventually (Metric.ball_mem_nhds 0 hε)).exists_forall_of_atTop
  refine ⟨Q₀, fun Q hQ => ?_⟩
  have hsplit : (∑ k ∈ Finset.range Q, ψ k) + ∑' q : ℕ, ψ (q + Q) = ∑' k : ℕ, ψ k :=
    Summable.sum_add_tsum_nat_add Q hψ_sum
  have htail_eq : ∑' q : ℕ, ψ (q + Q) = (∑' k : ℕ, ψ k) - ∑ k ∈ Finset.range Q, ψ k := by linarith
  have hball : dist ((∑' k : ℕ, ψ k) - ∑ k ∈ Finset.range Q, ψ k) 0 < ε :=
    Metric.mem_ball.mp (hQ₀ Q hQ)
  rw [Real.dist_eq, sub_zero] at hball
  have hnon : 0 ≤ ∑' q : ℕ, ψ (q + Q) := tsum_nonneg fun q => hψ_nonneg (q + Q)
  rw [← htail_eq, abs_of_nonneg hnon] at hball
  exact hball

/-! ## 2. `0`-Premise Inhomogeneous `{2, 3}` Wu `κ = 9` Rational-Shift Repulsion -/

private lemma oiar_inhom_from_hwu {c₉ : ℝ}
    (hwu : ∀ q : ℕ, 1 ≤ q → c₉ / (q : ℝ) ^ 9 ≤ distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)))
    {b : ℕ} (hb : 1 ≤ b) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (c₉ / (b : ℝ) ^ 10) / (q : ℝ) ^ 9 ≤
      distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3) - (a : ℝ) / (b : ℝ)) := by
  let θ : ℝ := Real.log 2 / Real.log 3
  let p : ℤ := round ((q : ℝ) * θ - (a : ℝ) / (b : ℝ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbq : 1 ≤ b * q := Nat.mul_pos (by omega) (by omega)
  have hwu_bq : c₉ / ((b * q : ℕ) : ℝ) ^ 9 ≤ distNearestInt (((b * q : ℕ) : ℝ) * θ) :=
    hwu (b * q) hbq
  have hdist_le : distNearestInt (((b * q : ℕ) : ℝ) * θ) ≤
      |((b * q : ℕ) : ℝ) * θ - ((b * p + a : ℤ) : ℝ)| :=
    distNearestInt_le_abs_sub_int (((b * q : ℕ) : ℝ) * θ) (b * p + a)
  have hscale : |((b * q : ℕ) : ℝ) * θ - ((b * p + a : ℤ) : ℝ)| =
      (b : ℝ) * distNearestInt ((q : ℝ) * θ - (a : ℝ) / (b : ℝ)) := by
    have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
    have hlin : ((b * q : ℕ) : ℝ) * θ - ((b * p + a : ℤ) : ℝ) =
        (b : ℝ) * (((q : ℝ) * θ - (a : ℝ) / (b : ℝ)) - (p : ℝ)) := by
      push_cast; field_simp [hb_ne]; ring
    rw [hlin, abs_mul, abs_of_pos hb_pos]
    rfl
  have hmul : c₉ / ((b : ℝ) ^ 9 * (q : ℝ) ^ 9) ≤
      (b : ℝ) * distNearestInt ((q : ℝ) * θ - (a : ℝ) / (b : ℝ)) := by
    have h1 := (hwu_bq.trans hdist_le).trans_eq hscale
    have hpow : ((b * q : ℕ) : ℝ) ^ 9 = (b : ℝ) ^ 9 * (q : ℝ) ^ 9 := by push_cast; rw [mul_pow]
    rwa [hpow] at h1
  have hdiv := div_le_div_of_nonneg_right hmul hb_pos.le
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hleft : (c₉ / ((b : ℝ) ^ 9 * (q : ℝ) ^ 9)) / (b : ℝ) =
      (c₉ / (b : ℝ) ^ 10) / (q : ℝ) ^ 9 := by
    field_simp [hb_ne]
  have hright : (b : ℝ) * distNearestInt ((q : ℝ) * θ - (a : ℝ) / (b : ℝ)) / (b : ℝ) =
      distNearestInt ((q : ℝ) * θ - (a : ℝ) / (b : ℝ)) := by
    field_simp [hb_ne]
  rwa [hleft, hright] at hdiv

/-- Unconditional (`0`-premise) inhomogeneous `{2, 3}` Wu `κ = 9` rational-shift repulsion:
for `θ = log 2 / log 3`, `1 ≤ b`, `a : ℤ`, and `1 ≤ q`, clearing denominator `b` forces
`(c₉ / b ^ 10) / q ^ 9 ≤ distNearestInt (q * θ - a / b)`. -/
theorem wu_kappa9_inhomogeneous_rational_shift_lower :
    ∃ c₉ : ℝ, 0 < c₉ ∧
      ∀ (b : ℕ), 1 ≤ b → ∀ (a : ℤ) (q : ℕ), 1 ≤ q →
        (c₉ / (b : ℝ) ^ 10) / (q : ℝ) ^ 9 ≤
          distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3) - (a : ℝ) / (b : ℝ)) := by
  obtain ⟨c₉, hc₉, hwu⟩ := wu_kappa9_distNearestInt_lower
  exact ⟨c₉, hc₉, fun _ hb a _ hq => oiar_inhom_from_hwu hwu hb a hq⟩

/-- Strict rational-shift corollary (`2 ≤ b`, `¬ (b ∣ a)`): non-integer shifts retain full
polynomial repulsion `(c₉ / b^10) / q^9` from all orbits `(q * log_3 2)`. -/
theorem wu_kappa9_noninteger_rational_shift_lower :
    ∃ c₉ : ℝ, 0 < c₉ ∧
      ∀ (b : ℕ), 2 ≤ b → ∀ (a : ℤ), ¬ ((b : ℤ) ∣ a) → ∀ (q : ℕ), 1 ≤ q →
        (c₉ / (b : ℝ) ^ 10) / (q : ℝ) ^ 9 ≤
          distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3) - (a : ℝ) / (b : ℝ)) := by
  obtain ⟨c₉, hc₉, hmain⟩ := wu_kappa9_inhomogeneous_rational_shift_lower
  exact ⟨c₉, hc₉, fun b hb a _ q hq => hmain b (by omega) a q hq⟩

/-! ## 3. OpenAI `IrrationalRotation` Quantitative Coboundary & Birkhoff Mode Decay (`0` Premises) -/

/-- Additive circle character `e^{2 π i t}` on `ℝ`. -/
def oaiExpChar (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- Normalized `N`-step Birkhoff exponential sum `1/N ∑_{n<N} e^{2 π i m (x + n θ)}`. -/
def oaiBirkhoffMode (θ x : ℝ) (m : ℤ) (N : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ))

lemma oaiExpChar_norm (t : ℝ) : ‖oaiExpChar t‖ = 1 := by
  unfold oaiExpChar
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma oaiExpChar_add (s t : ℝ) : oaiExpChar (s + t) = oaiExpChar s * oaiExpChar t := by
  unfold oaiExpChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma oaiExpChar_sub_one_norm (t : ℝ) : ‖oaiExpChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hre : (oaiExpChar t - 1).re = Real.cos (2 * Real.pi * t) - 1 := by
    unfold oaiExpChar
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have him : (oaiExpChar t - 1).im = Real.sin (2 * Real.pi * t) := by
    unfold oaiExpChar
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  have hsq_norm : ‖oaiExpChar t - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    have hnsq : ‖oaiExpChar t - 1‖ ^ 2 = (oaiExpChar t - 1).re ^ 2 + (oaiExpChar t - 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnsq, hre, him]
    have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * t)
    have habs_sq : |Real.sin (Real.pi * t)| ^ 2 = Real.sin (Real.pi * t) ^ 2 := sq_abs _
    nlinarith [habs_sq, htrig]
  have hn0 : 0 ≤ ‖oaiExpChar t - 1‖ := norm_nonneg _
  have hs0 : 0 ≤ 2 * |Real.sin (Real.pi * t)| := by positivity
  exact (sq_eq_sq₀ hn0 hs0).mp hsq_norm

lemma oaiExpChar_telescoping (θ x : ℝ) (m : ℤ) (N : ℕ) :
    (oaiExpChar ((m : ℝ) * θ) - 1) *
        ∑ n ∈ Finset.range N, oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ)) =
      oaiExpChar ((m : ℝ) * x) * (oaiExpChar ((N : ℝ) * ((m : ℝ) * θ)) - 1) := by
  induction N with
  | zero => simp [oaiExpChar]
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have harg : (m : ℝ) * (x + (k : ℝ) * θ) = (m : ℝ) * x + (k : ℝ) * ((m : ℝ) * θ) := by ring
      have harg1 : ((k + 1 : ℕ) : ℝ) * ((m : ℝ) * θ) =
          (k : ℝ) * ((m : ℝ) * θ) + (m : ℝ) * θ := by push_cast; ring
      rw [harg, harg1, oaiExpChar_add, oaiExpChar_add ((k : ℝ) * ((m : ℝ) * θ))]
      ring

private lemma oiar_distNearestInt_pos_of_irrational {θ : ℝ} (hθ : Irrational θ) {m : ℤ}
    (hm : m ≠ 0) : 0 < distNearestInt ((m : ℝ) * θ) := by
  by_contra hle
  rw [not_lt] at hle
  have h0 : distNearestInt ((m : ℝ) * θ) = 0 := le_antisymm hle (distNearestInt_nonneg _)
  have habs0 : |(m : ℝ) * θ - (round ((m : ℝ) * θ) : ℝ)| = 0 := h0
  rw [abs_eq_zero, sub_eq_zero] at habs0
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hrat : θ = ((round ((m : ℝ) * θ) / (m : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact (eq_div_iff hmR).mpr (by simpa [mul_comm] using habs0)
  exact hθ ⟨round ((m : ℝ) * θ) / (m : ℚ), hrat.symm⟩

/-- General OpenAI `IrrationalRotation` quantitative Birkhoff mode decay for any irrational `θ`:
`‖oaiBirkhoffMode θ x m N‖ ≤ 1 / (N * |sin (π m θ)|) ≤ 1 / (2 N distNearestInt (m θ))`. -/
theorem oai_irrationalRotation_birkhoff_mode_bound {θ : ℝ} (hθ : Irrational θ) (x : ℝ)
    {m : ℤ} (hm : m ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ‖oaiBirkhoffMode θ x m N‖ ≤ 1 / ((N : ℝ) * |Real.sin (Real.pi * ((m : ℝ) * θ))|) ∧
      1 / ((N : ℝ) * |Real.sin (Real.pi * ((m : ℝ) * θ))|) ≤
        1 / (2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ)) := by
  have hdist_pos : 0 < distNearestInt ((m : ℝ) * θ) :=
    oiar_distNearestInt_pos_of_irrational hθ hm
  have hjordan : 2 * distNearestInt ((m : ℝ) * θ) ≤ |Real.sin (Real.pi * ((m : ℝ) * θ))| :=
    jordan_two_distNearestInt_le_abs_sin_pi ((m : ℝ) * θ)
  have hsin_pos : 0 < |Real.sin (Real.pi * ((m : ℝ) * θ))| := by linarith
  have htel := oaiExpChar_telescoping θ x m N
  have hnum_norm : ‖oaiExpChar ((m : ℝ) * x) * (oaiExpChar ((N : ℝ) * ((m : ℝ) * θ)) - 1)‖ ≤ 2 := by
    rw [norm_mul, oaiExpChar_norm, one_mul]
    calc ‖oaiExpChar ((N : ℝ) * ((m : ℝ) * θ)) - 1‖
        ≤ ‖oaiExpChar ((N : ℝ) * ((m : ℝ) * θ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [oaiExpChar_norm]; norm_num
  have hsum_norm :
      ‖∑ n ∈ Finset.range N, oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ))‖ ≤
        1 / |Real.sin (Real.pi * ((m : ℝ) * θ))| := by
    have hmul : ‖∑ n ∈ Finset.range N, oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ))‖ *
        (2 * |Real.sin (Real.pi * ((m : ℝ) * θ))|) ≤ 2 := by
      rw [mul_comm, ← oaiExpChar_sub_one_norm, ← norm_mul, htel]
      exact hnum_norm
    have hle := (le_div_iff₀ (by positivity : 0 < 2 * |Real.sin (Real.pi * ((m : ℝ) * θ))|)).mpr hmul
    have heq2 : (2 : ℝ) / (2 * |Real.sin (Real.pi * ((m : ℝ) * θ))|) =
        1 / |Real.sin (Real.pi * ((m : ℝ) * θ))| := by ring
    exact hle.trans_eq heq2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbirk : ‖oaiBirkhoffMode θ x m N‖ ≤ 1 / ((N : ℝ) * |Real.sin (Real.pi * ((m : ℝ) * θ))|) := by
    calc ‖oaiBirkhoffMode θ x m N‖
        = ((N : ℝ))⁻¹ * ‖∑ n ∈ Finset.range N, oaiExpChar ((m : ℝ) * (x + (n : ℝ) * θ))‖ := by
            simp [oaiBirkhoffMode]
      _ ≤ ((N : ℝ))⁻¹ * (1 / |Real.sin (Real.pi * ((m : ℝ) * θ))|) :=
            mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = 1 / ((N : ℝ) * |Real.sin (Real.pi * ((m : ℝ) * θ))|) := by ring
  have hjord_div : 1 / ((N : ℝ) * |Real.sin (Real.pi * ((m : ℝ) * θ))|) ≤
      1 / (2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [hjordan, hN_pos]
  exact ⟨hbirk, hjord_div⟩

private lemma oiar_birkhoff_from_hwu {c₉ : ℝ} (hc₉ : 0 < c₉)
    (hwu : ∀ q : ℕ, 1 ≤ q → c₉ / (q : ℝ) ^ 9 ≤ distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)))
    (x : ℝ) {m : ℤ} (hm : m ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ‖oaiBirkhoffMode (Real.log 2 / Real.log 3) x m N‖ ≤
      (|(m : ℝ)| ^ 9 / (2 * c₉)) / (N : ℝ) := by
  let θ : ℝ := Real.log 2 / Real.log 3
  have hb := oai_irrationalRotation_birkhoff_mode_bound irrational_log_two_div_log_three x hm hN
  have hdist_m : c₉ / |(m : ℝ)| ^ 9 ≤ distNearestInt ((m : ℝ) * θ) := by
    have hnat_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
    have hw := hwu m.natAbs hnat_pos
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm_eq : (m : ℝ) = (m.natAbs : ℝ) := by
        calc (m : ℝ) = ((m.natAbs : ℤ) : ℝ) := by conv_lhs => rw [hpos]
          _ = (m.natAbs : ℝ) := by simp
      have habs_eq : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [hm_eq, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs_eq, hm_eq]
      exact hw
    · have hm_eq : (m : ℝ) = -((m.natAbs : ℝ)) := by
        calc (m : ℝ) = ((- (m.natAbs : ℤ) : ℤ) : ℝ) := by conv_lhs => rw [hneg]
          _ = -((m.natAbs : ℝ)) := by simp
      have habs_eq : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [hm_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs_eq, hm_eq, neg_mul, distNearestInt_neg]
      exact hw
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hrec : 1 / (2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ)) ≤
      (|(m : ℝ)| ^ 9 / (2 * c₉)) / (N : ℝ) := by
    have hden_le : 2 * (N : ℝ) * (c₉ / |(m : ℝ)| ^ 9) ≤
        2 * (N : ℝ) * distNearestInt ((m : ℝ) * θ) :=
      mul_le_mul_of_nonneg_left hdist_m (by positivity)
    have hinv := one_div_le_one_div_of_le (by positivity) hden_le
    have heq : 1 / (2 * (N : ℝ) * (c₉ / |(m : ℝ)| ^ 9)) =
        (|(m : ℝ)| ^ 9 / (2 * c₉)) / (N : ℝ) := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hc_ne : c₉ ≠ 0 := hc₉.ne'
      have hm_ne : |(m : ℝ)| ≠ 0 := hm_pos.ne'
      field_simp [hN_ne, hc_ne, hm_ne]
    rwa [heq] at hinv
  exact le_trans (le_trans hb.1 hb.2) hrec

/-- Unconditional (`0`-premise) `{2, 3}` Birkhoff Weyl mode decay for `θ = Real.log 2 / Real.log 3`:
`‖oaiBirkhoffMode θ x m N‖ ≤ (|m|^9 / (2 c₉)) / N` for all `m ≠ 0`, `x : ℝ`, `1 ≤ N`. -/
theorem wu_kappa9_log2_log3_birkhoff_mode_decay :
    ∃ c₉ : ℝ, 0 < c₉ ∧
      ∀ (x : ℝ) (m : ℤ), m ≠ 0 → ∀ (N : ℕ), 1 ≤ N →
        ‖oaiBirkhoffMode (Real.log 2 / Real.log 3) x m N‖ ≤
          (|(m : ℝ)| ^ 9 / (2 * c₉)) / (N : ℝ) := by
  obtain ⟨c₉, hc₉, hwu⟩ := wu_kappa9_distNearestInt_lower
  exact ⟨c₉, hc₉, fun x _ hm _ hN => oiar_birkhoff_from_hwu hc₉ hwu x hm hN⟩

/-- **Principal Theorem `#462` (`0` Premises):**
Combines OpenAI `DuffinSchaeffer/Reductions` inhomogeneous approximation geometry and convergent
Borel-Cantelli tail decay, `0`-premise `{2, 3}` inhomogeneous Wu `κ = 9` rational-shift repulsion,
and OpenAI `IrrationalRotation` quantitative `O(|m|^9 / N)` uniform Birkhoff Cesàro decay for
`θ = Real.log 2 / Real.log 3`. -/
theorem openai_duffin_schaeffer_inhomogeneous_wu_and_irrational_rotation_birkhoff :
    (∀ (γ : ℝ) (ψ : ℕ → ℝ) (q : ℕ),
      (0 ≤ ψ q → 0 ≤ oaiTotientMass ψ q ∧ oaiTotientMass ψ q ≤ ψ q) ∧
      (∀ k : ℤ, oaiInhomApproxSet (γ + (k : ℝ)) ψ q = oaiInhomApproxSet γ ψ q) ∧
      (1 / 2 < ψ q → oaiInhomApproxSet γ ψ q = Set.univ)) ∧
    (∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) → Summable ψ →
      Summable (oaiTotientMass ψ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∑' q : ℕ, ψ (q + Q) < ε) ∧
    (∃ c₉ : ℝ, 0 < c₉ ∧
      (∀ (b : ℕ), 2 ≤ b → ∀ (a : ℤ), ¬ ((b : ℤ) ∣ a) → ∀ (q : ℕ), 1 ≤ q →
        (c₉ / (b : ℝ) ^ 10) / (q : ℝ) ^ 9 ≤
          distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3) - (a : ℝ) / (b : ℝ))) ∧
      (∀ (x : ℝ) (m : ℤ), m ≠ 0 → ∀ (N : ℕ), 1 ≤ N →
        ‖oaiBirkhoffMode (Real.log 2 / Real.log 3) x m N‖ ≤
          (|(m : ℝ)| ^ 9 / (2 * c₉)) / (N : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ ψ q
    exact ⟨fun hq => ⟨oaiTotientMass_nonneg hq, oaiTotientMass_le hq⟩,
      fun k => oaiInhomApproxSet_add_int γ k ψ q,
      fun hhalf => oaiInhomApproxSet_eq_univ_of_half_lt γ hhalf⟩
  · intro ψ hψ hsum
    exact oai_inhomApprox_summable_and_tail_decay hψ hsum
  · obtain ⟨c₉, hc₉, hwu⟩ := wu_kappa9_distNearestInt_lower
    exact ⟨c₉, hc₉,
      fun b hb a _ q hq => oiar_inhom_from_hwu hwu (by omega : 1 ≤ b) a hq,
      fun x _ hm _ hN => oiar_birkhoff_from_hwu hc₉ hwu x hm hN⟩

end

end CollatzAnalytic.OpenAIInhomogeneousApproximationAndIrrationalRotationCore

-- APAF Bioinformatics | OpenAIInhomogeneousApproximationAndIrrationalRotationCore.lean | Approved | 2026-12-16
