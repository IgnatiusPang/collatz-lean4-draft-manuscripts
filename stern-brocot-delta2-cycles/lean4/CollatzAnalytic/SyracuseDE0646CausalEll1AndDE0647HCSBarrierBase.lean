/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base
import CollatzAnalytic.SyracuseP3AllQBernsteinCertBase

/-!
# Universal `DE-0646(a)` Causal `ℓ_suf = 1` Sign-Flip and `DE-0647(c)` `H_CS` Barriers (`SB-741` Module 2 of 4)

Standalone finite-algebra and discrete-interval module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

1. Universal `DE-0647(c)` `H_CS` closure predicate `hcsClosureProp`, exact algebraic equivalence
   `de0647c_hcs_iff_w_rem_ratio_lt_abs_rho1`, failure criterion, and asymptotic failure theorem
   `de0647c_hcs_asymptotic_failure_of_tendsto_zero`.
2. Exact `k = 2` (`6`-unit) closed form `g12Real3_eval_all_q` directly from `g12Real3` in
   `SyracuseP3AllQBernsteinCertBase`, shift-autocorrelation linkage `p3K2Lag1Prev_eq_shift`,
   exact `H_CS` failure witnesses at `q ∈ {1/2, 2/3, 3/4}`, and `H_REL` non-vacuity pass
   witnesses at `q ∈ {1/4, 1/2}` (`q = 1/2`: `H_CS` fails while `H_REL` passes with
   `0.271602 < ratio < 0.271603 < 1`).
3. Universal `DE-0646(a)` causal `ℓ_suf = 1` sums `causalGPre`, `causalOAvgEll1`, Wave 79 signed
   spike ratio `causalRSpike` (`o_pre(m) / (-(q * g_pre(m - 1)))`), unscaled variant
   `causalRSpikeUnscaled`, exact sign-flip vs. absolute-value theorems, and sound integer-scaled
   interval combiner `intervalDpOAvgEll1_sound`.
4. Compact fast-compile `k = 4, d = 2, s_lo = 10` witnesses at `q = 7/8` (`S = 10^12`) and
   `q = 4/5` (`S = 10^10`) avoiding any 486-unit DP inside the kernel. Enclosure of the true
   486-unit Syracuse `o_pre(4..9)` values in the stated integer intervals is certified externally
   by the dual-interpreter exact interval DP (`sb741_exact_symbolic_checks.json`, SHA-256
   `6c8c298da30fe936d5eeae557d1ff0b7972e3081f22020f334fdf7847fb77a78`).
-/

namespace CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
open CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base

/-! ## 1. Universal `DE-0647(c)` `H_CS` Barrier -/
/-- Naive remainder-dominance (`H_CS`) closure predicate: `W_rem < lam * |rho1|`. -/
def hcsClosureProp (wRem lam absRho1 : ℝ) : Prop := wRem < lam * absRho1
/-- Exact equivalence between `W_rem * normSq < |lam * lagPrev|` and `W_rem / lam < |lagPrev / normSq|`. -/
theorem de0647c_hcs_iff_w_rem_ratio_lt_abs_rho1 {wRem lam normSq lagPrev : ℝ}
    (hnorm : 0 < normSq) (hlam : 0 < lam) :
    (wRem * normSq < |lam * lagPrev|) ↔ (wRem / lam < |lagPrev / normSq|) := by
  rw [abs_mul, abs_of_pos hlam, abs_div, abs_of_pos hnorm]
  exact ⟨fun h => (div_lt_div_iff₀ hlam hnorm).mpr (by linarith),
         fun h => by have := (div_lt_div_iff₀ hlam hnorm).mp h; linarith⟩
/-- Normalised equivalence with `hcsClosureProp`. -/
theorem de0647c_hcs_iff_hcsClosureProp {wRem lam normSq lagPrev : ℝ}
    (hnorm : 0 < normSq) (hlam : 0 < lam) :
    (wRem * normSq < |lam * lagPrev|) ↔ hcsClosureProp wRem lam |lagPrev / normSq| := by
  rw [de0647c_hcs_iff_w_rem_ratio_lt_abs_rho1 hnorm hlam, hcsClosureProp, div_lt_iff₀ hlam, mul_comm]
/-- Pointwise failure of `H_CS` whenever `|lagPrev / normSq| ≤ W_rem / lam`. -/
theorem de0647c_hcs_fails_of_abs_rho1_le_w_rem_ratio {wRem lam normSq lagPrev : ℝ}
    (hnorm : 0 < normSq) (hlam : 0 < lam) (hle : |lagPrev / normSq| ≤ wRem / lam) :
    ¬ hcsClosureProp wRem lam |lagPrev / normSq| ∧ ¬ (wRem * normSq < |lam * lagPrev|) := by
  have hn : ¬ hcsClosureProp wRem lam |lagPrev / normSq| := by
    rw [hcsClosureProp, not_lt]; linarith [(le_div_iff₀ hlam).mp hle]
  exact ⟨hn, fun h => hn ((de0647c_hcs_iff_hcsClosureProp hnorm hlam).mp h)⟩
/-- Asymptotic `DE-0647(c)` failure: if `|rho1 k| → 0` and `wRem k / lam k → L > 0` with
eventually positive `lam k`, then `H_CS` fails for all sufficiently large `k`. -/
theorem de0647c_hcs_asymptotic_failure_of_tendsto_zero {rho1 wRem lam : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hlam : ∀ᶠ k in Filter.atTop, 0 < lam k)
    (hrho : Filter.Tendsto (fun k => |rho1 k|) Filter.atTop (nhds 0))
    (hrat : Filter.Tendsto (fun k => wRem k / lam k) Filter.atTop (nhds L)) :
    ∀ᶠ k in Filter.atTop, ¬ hcsClosureProp (wRem k) (lam k) |rho1 k| := by
  have h1 : ∀ᶠ k in Filter.atTop, |rho1 k| < L / 2 := hrho.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in Filter.atTop, L / 2 < wRem k / lam k := hrat.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hlam, h1, h2] with k hlk h1k h2k
  rw [hcsClosureProp, not_lt]; linarith [(le_div_iff₀ hlk).mp (by linarith : |rho1 k| ≤ wRem k / lam k)]
/-! ## 2. Exact `k = 2` (`6`-Unit) `g12Real3` Formula, `H_CS` Failures, and `H_REL` Passes -/
/-- Exact affine autocorrelation on `(ZMod 9)ˣ` with Haar weight `1/6`. -/
def p3K2CorrAffine (a b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range 9, if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then f r * f ((a * r + b) % 9) else 0) / 6
/-- Exact `k = 2` shifted-lag autocorrelation `y ↦ (1 + 4y) mod 9` on `g12Real3 q`. -/
def p3K2ShiftLag1 (q : ℝ) : ℝ :=
  (∑ r ∈ Finset.range 9, if r % 3 ≠ 0 ∧ (1 + 4 * r) % 3 ≠ 0 then
    g12Real3 q r * g12Real3 q ((1 + 4 * r) % 9) else 0) / 6
/-- Exact `k = 2` prefactor `λ_2(q) = 3 (1 - q)^2 / (1 - q^18)^2`. -/
def p3K2Lambda2 (q : ℝ) : ℝ := 3 * (1 - q) ^ 2 / (1 - q ^ 18) ^ 2
/-- Exact `k = 2` remainder weight `W_rem(2, q) = λ_2(q) q (((1 - q^18) / (1 - q^2))^2 - 1)`. -/
def p3K2WRem (q : ℝ) : ℝ := p3K2Lambda2 q * q * (((1 - q ^ 18) / (1 - q ^ 2)) ^ 2 - 1)
/-- Exact `k = 2` leading lag `q * corrAffine(2, 1; g12Real3 q)`. -/
def p3K2Lag1Prev (q : ℝ) : ℝ := q * p3K2CorrAffine 2 1 (g12Real3 q)
/-- Exact mod-`9` pullback multiplier `a(s1, s2)` for `k = 2`, `s1` odd, `s2` even in `1..18`. -/
def p3K2PullbackA (s1 s2 : ℕ) : ℕ := ((2 ^ s1 % 27) * (2 ^ (20 - s2) % 27)) % 9
/-- Exact mod-`9` pullback offset `b(s1, s2)` for `k = 2`, `s1` odd, `s2` even in `1..18`. -/
def p3K2PullbackB (s1 s2 : ℕ) : ℕ :=
  let a27 := ((2 ^ s1 % 27) * (2 ^ (20 - s2) % 27)) % 27; ((2 ^ s1 % 27) + a27 + 26) % 27 / 3
/-- Exact `k = 2` Wave 80 `H_REL` weighted remainder absolute sum (divided by `λ_2`). -/
def p3K2HRelAbsNorm (q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
    let s1 := 2 * i + 1; let s2 := 2 * j + 2
    if i = 0 ∧ j = 0 then 0
    else q ^ (s1 + s2 - 2) * |p3K2CorrAffine (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2) (g12Real3 q)|
/-- Exact `k = 2` Wave 80 `H_REL` weighted ratio `p3K2HRelAbsNorm q / |p3K2Lag1Prev q|`. -/
def p3K2HRelRatio (q : ℝ) : ℝ := p3K2HRelAbsNorm q / |p3K2Lag1Prev q|

private lemma zmod_inv_eq_of_mul_eq_one {M : ℕ} [NeZero M] {a b : ZMod M}
    (ha : Nat.Coprime a.val M) (h : a * b = 1) : a⁻¹ = b := by
  rcases (ZMod.isUnit_iff_coprime a.val M).2 ha with ⟨u, hu⟩
  have h1 : (u : ZMod M) = a := by simpa [ZMod.natCast_zmod_val] using hu
  have hi : a * a⁻¹ = 1 := by rw [← h1, ZMod.inv_coe_unit u, Units.mul_inv]
  calc a⁻¹ = a⁻¹ * (a * b) := by rw [h, mul_one]
    _ = (a * a⁻¹) * b := by ring
    _ = b := by rw [hi, one_mul]

/-- Closed-form evaluation of `g12Real3 q` on all six units `{1, 2, 4, 5, 7, 8}` for `q ∈ (0, 1)`. -/
theorem g12Real3_eval_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let sc : ℝ := 6 * (1 - q) / (1 - q ^ 6)
    let b1 : ℝ := 2 * q / (1 + q)
    let b2 : ℝ := 2 / (1 + q)
    g12Real3 q 1 = sc * q ^ 5 - b1 ∧ g12Real3 q 2 = sc * q ^ 4 - b2 ∧
    g12Real3 q 4 = sc * q ^ 3 - b1 ∧ g12Real3 q 5 = sc - b2 ∧
    g12Real3 q 7 = sc * q - b1 ∧ g12Real3 q 8 = sc * q ^ 2 - b2 := by
  have h1q : 1 - q ≠ 0 := by linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  have hord3 : orderOf (2 : ZMod 3) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact orderOf_eq_prime (by decide) (by decide)
  have hord9 : orderOf (2 : ZMod 9) = 6 := by
    have := ord_two_mod_prime_pow_eq_of_non_wieferich (p := 3) (by decide) (by decide) (by decide) 1
    simpa [show (3 : ℕ) ^ 2 = 9 by decide, hord3] using this
  have hinv3 : (2 : ZMod 3)⁻¹ = 2 := zmod_inv_eq_of_mul_eq_one (by decide) (by decide)
  have hinv9 : (2 : ZMod 9)⁻¹ = 5 := zmod_inv_eq_of_mul_eq_one (by decide) (by decide)
  have hh1 : ∀ r : ℕ, h1Real3 1 q r =
      2 * (1 - q) / (1 - q ^ 2) * ∑ s ∈ Finset.range 2,
        if (2 : ZMod 3) ^ (s + 1) = (r : ZMod 3) then q ^ s else 0 := fun r => by
    unfold h1Real3; norm_num only; rw [hord3, hinv3]
  have hh2 : ∀ r : ℕ, h1Real3 2 q r =
      6 * (1 - q) / (1 - q ^ 6) * ∑ s ∈ Finset.range 6,
        if (5 : ZMod 9) ^ (s + 1) = (r : ZMod 9) then q ^ s else 0 := fun r => by
    unfold h1Real3; norm_num only; rw [hord9, hinv9]
  have hb1 : h1Real3 1 q 1 = 2 * q / (1 + q) := by
    rw [hh1]; simp [Finset.sum_range_succ, show (2 : ZMod 3) ≠ 1 by decide,
      show (2 : ZMod 3) ^ 2 = 1 by decide]; field_simp [show 1 - q ^ 2 ≠ 0 by nlinarith]; ring
  have hb2 : h1Real3 1 q 2 = 2 / (1 + q) := by
    rw [hh1]; simp [Finset.sum_range_succ, show (2 : ZMod 3) ^ 2 ≠ 2 by decide]
    field_simp [show 1 - q ^ 2 ≠ 0 by nlinarith]; ring
  have hev : ∀ (r k : ℕ), k < 6 →
      (∀ s ∈ Finset.range 6, ((5 : ZMod 9) ^ (s + 1) = (r : ZMod 9)) ↔ s = k) →
      h1Real3 2 q r = 6 * (1 - q) / (1 - q ^ 6) * q ^ k := fun r k hk hu => by
    rw [hh2, Finset.sum_congr rfl fun s hs => if_congr (hu s hs) rfl rfl, Finset.sum_ite_eq']; simp [hk]
  unfold g12Real3; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev 1 5 (by decide) (by decide), show 1 % 3 = 1 by decide, hb1]
  · rw [hev 2 4 (by decide) (by decide), show 2 % 3 = 2 by decide, hb2]
  · rw [hev 4 3 (by decide) (by decide), show 4 % 3 = 1 by decide, hb1]
  · rw [hev 5 0 (by decide) (by decide), show 5 % 3 = 2 by decide, hb2]; simp
  · rw [hev 7 1 (by decide) (by decide), show 7 % 3 = 1 by decide, hb1]; simp
  · rw [hev 8 2 (by decide) (by decide), show 8 % 3 = 2 by decide, hb2]

/-- Exact equality between `p3K2Lag1Prev q` and the `SB-734` shift autocorrelation `y ↦ (1 + 4y) mod 9`. -/
theorem p3K2Lag1Prev_eq_shift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    p3K2Lag1Prev q = p3K2ShiftLag1 q := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12Real3_eval_all_q hq0 hq1
  have h1q6 : 1 - q ^ 6 ≠ 0 := by have : q ^ 6 < 1 := pow_lt_one₀ hq0.le hq1 (by decide); linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  unfold p3K2Lag1Prev p3K2CorrAffine p3K2ShiftLag1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [h1, h2, h4, h5, h7, h8]; field_simp [h1q6, h1pq]; ring

private lemma g12_vals_q_quarter :
    g12Real3 (1 / 4) 1 = -36 / 91 ∧ g12Real3 (1 / 4) 2 = -144 / 91 ∧ g12Real3 (1 / 4) 4 = -30 / 91 ∧
    g12Real3 (1 / 4) 5 = 264 / 91 ∧ g12Real3 (1 / 4) 7 = 66 / 91 ∧ g12Real3 (1 / 4) 8 = -120 / 91 := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12Real3_eval_all_q (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h4], by norm_num [h5], by norm_num [h7], by norm_num [h8]⟩
private lemma g12_vals_q_half :
    g12Real3 (1 / 2) 1 = -4 / 7 ∧ g12Real3 (1 / 2) 2 = -8 / 7 ∧ g12Real3 (1 / 2) 4 = -2 / 7 ∧
    g12Real3 (1 / 2) 5 = 12 / 7 ∧ g12Real3 (1 / 2) 7 = 6 / 7 ∧ g12Real3 (1 / 2) 8 = -4 / 7 := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12Real3_eval_all_q (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h4], by norm_num [h5], by norm_num [h7], by norm_num [h8]⟩
private lemma g12_vals_q_two_thirds :
    g12Real3 (2 / 3) 1 = -68 / 133 ∧ g12Real3 (2 / 3) 2 = -102 / 133 ∧ g12Real3 (2 / 3) 4 = -20 / 133 ∧
    g12Real3 (2 / 3) 5 = 132 / 133 ∧ g12Real3 (2 / 3) 7 = 88 / 133 ∧ g12Real3 (2 / 3) 8 = -30 / 133 := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12Real3_eval_all_q (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
  exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h4], by norm_num [h5], by norm_num [h7], by norm_num [h8]⟩
private lemma g12_vals_q_three_quarters :
    g12Real3 (3 / 4) 1 = -204 / 481 ∧ g12Real3 (3 / 4) 2 = -272 / 481 ∧ g12Real3 (3 / 4) 4 = -42 / 481 ∧
    g12Real3 (3 / 4) 5 = 328 / 481 ∧ g12Real3 (3 / 4) 7 = 246 / 481 ∧ g12Real3 (3 / 4) 8 = -56 / 481 := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12Real3_eval_all_q (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h4], by norm_num [h5], by norm_num [h7], by norm_num [h8]⟩

private lemma p3K2_norm_lag_exact_q {q v1 v2 v4 v5 v7 v8 : ℝ} (n2 l1 : ℝ)
    (hv : g12Real3 q 1 = v1 ∧ g12Real3 q 2 = v2 ∧ g12Real3 q 4 = v4 ∧
          g12Real3 q 5 = v5 ∧ g12Real3 q 7 = v7 ∧ g12Real3 q 8 = v8)
    (hn : (v1 ^ 2 + v2 ^ 2 + v4 ^ 2 + v5 ^ 2 + v7 ^ 2 + v8 ^ 2) / 6 = n2)
    (hl : q * ((v2 * v5 + v5 * v2 + v8 * v8) / 6) = l1) :
    haarNormSq3 2 (g12Real3 q) = n2 ∧ p3K2Lag1Prev q = l1 := by
  obtain ⟨h1, h2, h4, h5, h7, h8⟩ := hv
  refine ⟨?_, ?_⟩
  · unfold haarNormSq3; simp only [show (3 : ℕ) ^ 2 = 9 by decide, show (2 : ℕ) - 1 = 1 by decide,
      pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [h1, h2, h4, h5, h7, h8]; linarith
  · unfold p3K2Lag1Prev p3K2CorrAffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [h2, h5, h8]; linarith

/-- Exact `k = 2` `DE-0647(c)` `H_CS` failure witnesses at `q ∈ {1/2, 2/3, 3/4}`, computed
directly from `g12Real3` in `SyracuseP3AllQBernsteinCertBase`. -/
theorem de0647c_hcs_failure_witnesses_k2_q_half_23_34 :
    (haarNormSq3 2 (g12Real3 (1 / 2)) = 20 / 21 ∧ p3K2Lag1Prev (1 / 2) = -44 / 147 ∧
      |p3K2Lag1Prev (1 / 2) / haarNormSq3 2 (g12Real3 (1 / 2))| < p3K2WRem (1 / 2) / p3K2Lambda2 (1 / 2) ∧
      ¬ hcsClosureProp (p3K2WRem (1 / 2)) (p3K2Lambda2 (1 / 2)) |p3K2Lag1Prev (1 / 2) / haarNormSq3 2 (g12Real3 (1 / 2))|) ∧
    (haarNormSq3 2 (g12Real3 (2 / 3)) = 52 / 133 ∧ p3K2Lag1Prev (2 / 3) = -2892 / 17689 ∧
      |p3K2Lag1Prev (2 / 3) / haarNormSq3 2 (g12Real3 (2 / 3))| < p3K2WRem (2 / 3) / p3K2Lambda2 (2 / 3) ∧
      ¬ hcsClosureProp (p3K2WRem (2 / 3)) (p3K2Lambda2 (2 / 3)) |p3K2Lag1Prev (2 / 3) / haarNormSq3 2 (g12Real3 (2 / 3))|) ∧
    (haarNormSq3 2 (g12Real3 (3 / 4)) = 100 / 481 ∧ p3K2Lag1Prev (3 / 4) = -21912 / 231361 ∧
      |p3K2Lag1Prev (3 / 4) / haarNormSq3 2 (g12Real3 (3 / 4))| < p3K2WRem (3 / 4) / p3K2Lambda2 (3 / 4) ∧
      ¬ hcsClosureProp (p3K2WRem (3 / 4)) (p3K2Lambda2 (3 / 4)) |p3K2Lag1Prev (3 / 4) / haarNormSq3 2 (g12Real3 (3 / 4))|) := by
  have mk : ∀ q n2 l1 : ℝ, 0 < q → q < 1 → 0 < n2 →
      haarNormSq3 2 (g12Real3 q) = n2 → p3K2Lag1Prev q = l1 →
      |l1 / n2| < q * (((1 - q ^ 18) / (1 - q ^ 2)) ^ 2 - 1) →
      haarNormSq3 2 (g12Real3 q) = n2 ∧ p3K2Lag1Prev q = l1 ∧
      |p3K2Lag1Prev q / haarNormSq3 2 (g12Real3 q)| < p3K2WRem q / p3K2Lambda2 q ∧
      ¬ hcsClosureProp (p3K2WRem q) (p3K2Lambda2 q) |p3K2Lag1Prev q / haarNormSq3 2 (g12Real3 q)| := by
    intro q n2 l1 hq0 hq1 hn2 he1 he2 hlt
    have hlam : 0 < p3K2Lambda2 q := by
      unfold p3K2Lambda2; have : q ^ 18 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
      exact div_pos (by nlinarith) (pow_pos (by linarith) 2)
    have hr : p3K2WRem q / p3K2Lambda2 q = q * (((1 - q ^ 18) / (1 - q ^ 2)) ^ 2 - 1) := by
      unfold p3K2WRem; field_simp [hlam.ne']
    refine ⟨he1, he2, by rw [he1, he2, hr]; exact hlt,
      (de0647c_hcs_fails_of_abs_rho1_le_w_rem_ratio (by rw [he1]; exact hn2) hlam
        (by rw [he1, he2, hr]; exact hlt.le)).1⟩
  have h12 := p3K2_norm_lag_exact_q (20 / 21) (-44 / 147) g12_vals_q_half (by norm_num) (by norm_num)
  have h23 := p3K2_norm_lag_exact_q (52 / 133) (-2892 / 17689) g12_vals_q_two_thirds (by norm_num) (by norm_num)
  have h34 := p3K2_norm_lag_exact_q (100 / 481) (-21912 / 231361) g12_vals_q_three_quarters (by norm_num) (by norm_num)
  exact ⟨mk (1 / 2) (20 / 21) (-44 / 147) (by norm_num) (by norm_num) (by norm_num) h12.1 h12.2 (by norm_num),
         mk (2 / 3) (52 / 133) (-2892 / 17689) (by norm_num) (by norm_num) (by norm_num) h23.1 h23.2 (by norm_num),
         mk (3 / 4) (100 / 481) (-21912 / 231361) (by norm_num) (by norm_num) (by norm_num) h34.1 h34.2 (by norm_num)⟩

/-! ### Exact Integer Evaluator for `k = 2` `H_REL` Weighted Remainder Ratio -/

private def p3K2CorrInt (g : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (List.range 9).foldl (fun acc r =>
    if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then acc + g r * g ((a * r + b) % 9) else acc) 0

private def p3K2HRelNumInt (qd : ℕ) (g : ℕ → ℤ) : ℤ :=
  (List.range 9).foldl (fun acc i =>
    (List.range 9).foldl (fun acc2 j =>
      let s1 := 2 * i + 1; let s2 := 2 * j + 2
      if i = 0 ∧ j = 0 then acc2
      else acc2 + (qd : ℤ) ^ (33 - (s1 + s2 - 2)) *
        |p3K2CorrInt g (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2)|) acc) 0

private lemma p3K2CorrInt_eq (g : ℕ → ℤ) (f : ℕ → ℝ) (S : ℝ)
    (hf : ∀ r, r < 9 → r % 3 ≠ 0 → f r = (g r : ℝ) / S) (a b : ℕ) :
    p3K2CorrAffine a b f = (p3K2CorrInt g a b : ℝ) / (6 * S ^ 2) := by
  have hfold : ∀ (ls : List ℕ) (acc : ℤ),
      ((ls.foldl (fun ac r => if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then
        ac + g r * g ((a * r + b) % 9) else ac) acc : ℤ) : ℝ) =
      (acc : ℝ) + (ls.map fun r => if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then
        (g r : ℝ) * (g ((a * r + b) % 9) : ℝ) else (0 : ℝ)).sum := by
    intro ls; induction ls with
    | nil => intro acc; simp
    | cons r rs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> push_cast <;> ring
  have hsum : (∑ r ∈ Finset.range 9, if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then
        f r * f ((a * r + b) % 9) else 0) = (p3K2CorrInt g a b : ℝ) / S ^ 2 := by
    unfold p3K2CorrInt
    rw [hfold (List.range 9) 0, Int.cast_zero, zero_add,
        show ((List.range 9).map fun r => if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then
            (g r : ℝ) * (g ((a * r + b) % 9) : ℝ) else (0 : ℝ)).sum =
          ∑ r ∈ Finset.range 9, if r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0 then
            (g r : ℝ) * (g ((a * r + b) % 9) : ℝ) else (0 : ℝ) by
          rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range],
        Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    split_ifs with h
    · have hm : ((a * r + b) % 9) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd (a * r + b) (by decide)]; exact h.2
      rw [hf r (Finset.mem_range.mp hr) h.1, hf ((a * r + b) % 9) (Nat.mod_lt _ (by decide)) hm]; ring
    · simp
  unfold p3K2CorrAffine; rw [hsum, div_div, mul_comm (S ^ 2) 6]

private lemma p3K2HRelNumInt_eq (qd : ℕ) (hqd : 0 < qd) (g : ℕ → ℤ) (f : ℕ → ℝ) (S : ℝ) (hS : 0 < S)
    (hf : ∀ r, r < 9 → r % 3 ≠ 0 → f r = (g r : ℝ) / S) :
    (∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      let s1 := 2 * i + 1; let s2 := 2 * j + 2
      if i = 0 ∧ j = 0 then (0 : ℝ)
      else ((1 : ℝ) / (qd : ℝ)) ^ (s1 + s2 - 2) *
        |p3K2CorrAffine (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2) f|) =
      (p3K2HRelNumInt qd g : ℝ) / ((qd : ℝ) ^ 33 * (6 * S ^ 2)) := by
  have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
  have hfold_j : ∀ (ls : List ℕ) (i : ℕ) (acc : ℤ),
      ((ls.foldl (fun acc2 j =>
        let s1 := 2 * i + 1; let s2 := 2 * j + 2
        if i = 0 ∧ j = 0 then acc2
        else acc2 + (qd : ℤ) ^ (33 - (s1 + s2 - 2)) *
          |p3K2CorrInt g (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2)|) acc : ℤ) : ℝ) =
      (acc : ℝ) + (ls.map fun j =>
        let s1 := 2 * i + 1; let s2 := 2 * j + 2
        if i = 0 ∧ j = 0 then (0 : ℝ)
        else (qd : ℝ) ^ (33 - (s1 + s2 - 2)) *
          |(p3K2CorrInt g (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2) : ℝ)|).sum := by
    intro ls i; induction ls with
    | nil => intro acc; simp
    | cons j js ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> push_cast <;> ring
  have hfold_i : ∀ (ls : List ℕ) (acc : ℤ),
      ((ls.foldl (fun ac i => (List.range 9).foldl (fun acc2 j =>
        let s1 := 2 * i + 1; let s2 := 2 * j + 2
        if i = 0 ∧ j = 0 then acc2
        else acc2 + (qd : ℤ) ^ (33 - (s1 + s2 - 2)) *
          |p3K2CorrInt g (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2)|) ac) acc : ℤ) : ℝ) =
      (acc : ℝ) + (ls.map fun i => ∑ j ∈ Finset.range 9,
        let s1 := 2 * i + 1; let s2 := 2 * j + 2
        if i = 0 ∧ j = 0 then (0 : ℝ)
        else (qd : ℝ) ^ (33 - (s1 + s2 - 2)) *
          |(p3K2CorrInt g (p3K2PullbackA s1 s2) (p3K2PullbackB s1 s2) : ℝ)|).sum := by
    intro ls; induction ls with
    | nil => intro acc; simp
    | cons i is ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hfold_j,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; ring
  unfold p3K2HRelNumInt
  rw [hfold_i (List.range 9) 0, Int.cast_zero, zero_add, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
  have hi9 := Finset.mem_range.mp hi; have hj9 := Finset.mem_range.mp hj
  dsimp only; split_ifs
  · simp
  · rw [p3K2CorrInt_eq g f S hf, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * S ^ 2)]
    set e := 2 * i + 1 + (2 * j + 2) - 2
    have hpow : (qd : ℝ) ^ (33 - e) * (qd : ℝ) ^ e = (qd : ℝ) ^ 33 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [one_div_pow]; field_simp [hqdR.ne', hS.ne']
    rw [← hpow]; ring

private def g12IntQQuarter : ℕ → ℤ | 1 => -36 | 2 => -144 | 4 => -30 | 5 => 264 | 7 => 66 | 8 => -120 | _ => 0
private def g12IntQHalf : ℕ → ℤ | 1 => -4 | 2 => -8 | 4 => -2 | 5 => 12 | 7 => 6 | 8 => -4 | _ => 0

private lemma hrel_num_q_quarter_bounds :
    15708 * ((4 : ℤ) ^ 32 * |p3K2CorrInt g12IntQQuarter 2 1|) < 1000000 * p3K2HRelNumInt 4 g12IntQQuarter ∧
    1000000 * p3K2HRelNumInt 4 g12IntQQuarter < 15709 * ((4 : ℤ) ^ 32 * |p3K2CorrInt g12IntQQuarter 2 1|) := by decide +kernel
private lemma hrel_num_q_half_bounds :
    271602 * ((2 : ℤ) ^ 32 * |p3K2CorrInt g12IntQHalf 2 1|) < 1000000 * p3K2HRelNumInt 2 g12IntQHalf ∧
    1000000 * p3K2HRelNumInt 2 g12IntQHalf < 271603 * ((2 : ℤ) ^ 32 * |p3K2CorrInt g12IntQHalf 2 1|) := by decide +kernel

/-- Non-vacuity witnesses for `H_REL` vs. `H_CS` at `k = 2`:
at `q = 1/4` both pass (`0.015708 < ratio < 0.015709 < 1`);
at `q = 1/2` `H_CS` fails while `H_REL` passes (`0.271602 < ratio < 0.271603 < 1`). -/
theorem hrel_nonvacuity_pass_witnesses_k2_q_quarter_half :
    (hcsClosureProp (p3K2WRem (1 / 4)) (p3K2Lambda2 (1 / 4)) |p3K2Lag1Prev (1 / 4) / haarNormSq3 2 (g12Real3 (1 / 4))| ∧
      15708 / 1000000 < p3K2HRelRatio (1 / 4) ∧ p3K2HRelRatio (1 / 4) < 15709 / 1000000 ∧ p3K2HRelRatio (1 / 4) < 1) ∧
    (¬ hcsClosureProp (p3K2WRem (1 / 2)) (p3K2Lambda2 (1 / 2)) |p3K2Lag1Prev (1 / 2) / haarNormSq3 2 (g12Real3 (1 / 2))| ∧
      271602 / 1000000 < p3K2HRelRatio (1 / 2) ∧ p3K2HRelRatio (1 / 2) < 271603 / 1000000 ∧ p3K2HRelRatio (1 / 2) < 1) := by
  have hq4 := p3K2_norm_lag_exact_q (204 / 91) (-2568 / 8281) g12_vals_q_quarter (by norm_num) (by norm_num)
  have hcs4 : hcsClosureProp (p3K2WRem (1 / 4)) (p3K2Lambda2 (1 / 4))
      |p3K2Lag1Prev (1 / 4) / haarNormSq3 2 (g12Real3 (1 / 4))| := by
    rw [hq4.1, hq4.2, hcsClosureProp]; unfold p3K2WRem p3K2Lambda2; norm_num
  have hcs2 := (de0647c_hcs_failure_witnesses_k2_q_half_23_34).1.2.2.2
  have hbnd : ∀ (qd : ℕ) (g : ℕ → ℤ) (S : ℝ) (lo hi : ℤ), 0 < qd → 0 < S → p3K2CorrInt g 2 1 ≠ 0 →
      (∀ r, r < 9 → r % 3 ≠ 0 → g12Real3 (1 / (qd : ℝ)) r = (g r : ℝ) / S) →
      lo * ((qd : ℤ) ^ 32 * |p3K2CorrInt g 2 1|) < 1000000 * p3K2HRelNumInt qd g →
      1000000 * p3K2HRelNumInt qd g < hi * ((qd : ℤ) ^ 32 * |p3K2CorrInt g 2 1|) →
      (lo : ℝ) / 1000000 < p3K2HRelRatio (1 / (qd : ℝ)) ∧ p3K2HRelRatio (1 / (qd : ℝ)) < (hi : ℝ) / 1000000 := by
    intro qd g S lo hi hqd hS hnz hgf h1 h2
    have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
    have hpos : (0 : ℝ) < (qd : ℝ) ^ 32 * |(p3K2CorrInt g 2 1 : ℝ)| :=
      mul_pos (pow_pos hqdR 32) (abs_pos.mpr (by exact_mod_cast hnz))
    have hrat : p3K2HRelRatio (1 / (qd : ℝ)) =
        (p3K2HRelNumInt qd g : ℝ) / ((qd : ℝ) ^ 32 * |(p3K2CorrInt g 2 1 : ℝ)|) := by
      unfold p3K2HRelRatio p3K2HRelAbsNorm p3K2Lag1Prev
      rw [p3K2HRelNumInt_eq qd hqd g _ S hS hgf, p3K2CorrInt_eq g _ S hgf 2 1,
          abs_mul, abs_of_pos (div_pos one_pos hqdR), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * S ^ 2)]
      field_simp [hqdR.ne', hS.ne', (abs_ne_zero.mpr (by exact_mod_cast hnz) : |(p3K2CorrInt g 2 1 : ℝ)| ≠ 0)]
    rw [hrat]
    have h1R : (lo : ℝ) * ((qd : ℝ) ^ 32 * |(p3K2CorrInt g 2 1 : ℝ)|) < 1000000 * (p3K2HRelNumInt qd g : ℝ) := by
      have := (Int.cast_lt (R := ℝ)).mpr h1; push_cast at this; exact this
    have h2R : 1000000 * (p3K2HRelNumInt qd g : ℝ) < (hi : ℝ) * ((qd : ℝ) ^ 32 * |(p3K2CorrInt g 2 1 : ℝ)|) := by
      have := (Int.cast_lt (R := ℝ)).mpr h2; push_cast at this; exact this
    exact ⟨(div_lt_div_iff₀ (by norm_num) hpos).mpr (by rw [mul_comm (p3K2HRelNumInt qd g : ℝ)]; exact h1R),
           (div_lt_div_iff₀ hpos (by norm_num)).mpr (by rw [mul_comm (p3K2HRelNumInt qd g : ℝ)]; exact h2R)⟩
  have hgf4 : ∀ r, r < 9 → r % 3 ≠ 0 → g12Real3 (1 / (4 : ℝ)) r = (g12IntQQuarter r : ℝ) / 91 := by
    obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12_vals_q_quarter
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) hr h3 <;>
      first | exact absurd (by decide) h3 | exact absurd hr (by omega)
            | (rw [h1]; norm_num [g12IntQQuarter]) | (rw [h2]; norm_num [g12IntQQuarter])
            | (rw [h4]; norm_num [g12IntQQuarter]) | (rw [h5]; norm_num [g12IntQQuarter])
            | (rw [h7]; norm_num [g12IntQQuarter]) | (rw [h8]; norm_num [g12IntQQuarter])
  have hgf2 : ∀ r, r < 9 → r % 3 ≠ 0 → g12Real3 (1 / (2 : ℝ)) r = (g12IntQHalf r : ℝ) / 7 := by
    obtain ⟨h1, h2, h4, h5, h7, h8⟩ := g12_vals_q_half
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) hr h3 <;>
      first | exact absurd (by decide) h3 | exact absurd hr (by omega)
            | (rw [h1]; norm_num [g12IntQHalf]) | (rw [h2]; norm_num [g12IntQHalf])
            | (rw [h4]; norm_num [g12IntQHalf]) | (rw [h5]; norm_num [g12IntQHalf])
            | (rw [h7]; norm_num [g12IntQHalf]) | (rw [h8]; norm_num [g12IntQHalf])
  have hr4 := hbnd 4 g12IntQQuarter 91 15708 15709 (by decide) (by norm_num) (by decide) hgf4
    hrel_num_q_quarter_bounds.1 hrel_num_q_quarter_bounds.2
  have hr2 := hbnd 2 g12IntQHalf 7 271602 271603 (by decide) (by norm_num) (by decide) hgf2
    hrel_num_q_half_bounds.1 hrel_num_q_half_bounds.2
  exact ⟨⟨hcs4, by linarith [hr4.1], by linarith [hr4.2], by linarith [hr4.2]⟩,
         ⟨hcs2, by linarith [hr2.1], by linarith [hr2.2], by linarith [hr2.2]⟩⟩

/-! ## 3. Universal `DE-0646(a)` Causal `ℓ_suf = 1` Sign-Flip and Interval Soundness -/
/-- Causal geometric cumulative sum `G_pre(m) = ∑_{j=0}^{m-k} q^j o_pre(m - j)`. -/
def causalGPre (q : ℝ) (k m : ℕ) (oPre : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (m - k + 1), q ^ j * oPre (m - j)
/-- Causal `ℓ_suf = 1` average `O_avg(1; s_lo) = ∑_{s=1}^{s_lo-k} (1-q) q^{s-1} o_pre(s_lo-s) + q^{s_lo-k} o_pre(k)`. -/
def causalOAvgEll1 (q : ℝ) (k sLo : ℕ) (oPre : ℕ → ℝ) : ℝ :=
  (∑ s ∈ Finset.range (sLo - k), (1 - q) * q ^ s * oPre (sLo - 1 - s)) + q ^ (sLo - k) * oPre k
/-- Wave 79 exact signed spike ratio `r_spike(m) = o_pre(m) / (-(q * G_pre(m - 1)))`. -/
def causalRSpike (q : ℝ) (k m : ℕ) (oPre : ℕ → ℝ) : ℝ := oPre m / (-(q * causalGPre q k (m - 1) oPre))
/-- Unscaled signed spike ratio `o_pre(m) / (-G_pre(m - 1))`. -/
def causalRSpikeUnscaled (q : ℝ) (k m : ℕ) (oPre : ℕ → ℝ) : ℝ := oPre m / (-causalGPre q k (m - 1) oPre)
/-- One-step causal recurrence `G_pre(m + 1) = o_pre(m + 1) + q G_pre(m)` for `k ≤ m`. -/
theorem causalGPre_succ_eq (q : ℝ) {k m : ℕ} (hkm : k ≤ m) (oPre : ℕ → ℝ) :
    causalGPre q k (m + 1) oPre = oPre (m + 1) + q * causalGPre q k m oPre := by
  unfold causalGPre
  rw [show m + 1 - k + 1 = (m - k + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]; rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [show m + 1 - (j + 1) = m - j by omega, pow_succ']; ring
/-- Exact identity `O_avg(1; s_lo) = (1 - q) G_pre(s_lo - 1) + q^{s_lo - k} o_pre(k)` for `k < s_lo`. -/
theorem causalOAvgEll1_eq_gPre_add_base (q : ℝ) {k sLo : ℕ} (hk : k < sLo) (oPre : ℕ → ℝ) :
    causalOAvgEll1 q k sLo oPre = (1 - q) * causalGPre q k (sLo - 1) oPre + q ^ (sLo - k) * oPre k := by
  unfold causalOAvgEll1 causalGPre
  rw [show sLo - 1 - k + 1 = sLo - k by omega, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Strict positivity of `O_avg(1; s_lo)` whenever `(1 - q) G_pre(s_lo - 1)` dominates `-q^{s_lo-k} o_pre(k)`. -/
theorem causalOAvgEll1_pos_of_gPre_pos {q : ℝ} {k sLo : ℕ} (hk : k < sLo) (oPre : ℕ → ℝ)
    (hdom : -(1 - q) * causalGPre q k (sLo - 1) oPre < q ^ (sLo - k) * oPre k) :
    0 < causalOAvgEll1 q k sLo oPre := by rw [causalOAvgEll1_eq_gPre_add_base q hk oPre]; linarith
/-- Sign-flip barrier for `causalRSpike` (Wave 79 exact convention). -/
theorem de0646a_rSpike_sign_flip_and_abs {q : ℝ} {k m : ℕ} (oPre : ℕ → ℝ)
    (hq0 : 0 < q) (hg : 0 < causalGPre q k (m - 1) oPre) (ho : 0 < oPre m) :
    causalRSpike q k m oPre < 0 ∧ |causalRSpike q k m oPre| = oPre m / (q * causalGPre q k (m - 1) oPre) := by
  unfold causalRSpike; have hden := mul_pos hq0 hg; rw [div_neg]
  exact ⟨neg_lt_zero.mpr (div_pos ho hden), by rw [abs_neg, abs_of_pos (div_pos ho hden)]⟩
/-- Sign-flip barrier for the unscaled ratio `causalRSpikeUnscaled`. -/
theorem de0646a_rSpikeUnscaled_sign_flip_and_abs {q : ℝ} {k m : ℕ} (oPre : ℕ → ℝ)
    (hg : 0 < causalGPre q k (m - 1) oPre) (ho : 0 < oPre m) :
    causalRSpikeUnscaled q k m oPre < 0 ∧ |causalRSpikeUnscaled q k m oPre| = oPre m / causalGPre q k (m - 1) oPre := by
  unfold causalRSpikeUnscaled; rw [div_neg]
  exact ⟨neg_lt_zero.mpr (div_pos ho hg), by rw [abs_neg, abs_of_pos (div_pos ho hg)]⟩
/-- When `G_pre(m - 1) < 0` and `0 < q`, `G_pre(m) > 0 ↔ causalRSpike(m) > 1`. -/
theorem causalGPre_pos_iff_causalRSpike_gt_one {q : ℝ} {k m : ℕ} (oPre : ℕ → ℝ)
    (hm : k + 1 ≤ m) (hq0 : 0 < q) (hg : causalGPre q k (m - 1) oPre < 0) :
    0 < causalGPre q k m oPre ↔ 1 < causalRSpike q k m oPre := by
  have hrec := causalGPre_succ_eq q (show k ≤ m - 1 by omega) oPre
  rw [show m - 1 + 1 = m by omega] at hrec
  have hden : 0 < -(q * causalGPre q k (m - 1) oPre) := by nlinarith
  rw [hrec, causalRSpike, one_lt_div hden]; constructor <;> intro h <;> linarith
/-- Scaled integer interval evaluator for `causalOAvgEll1`. -/
def intervalDpOAvgEll1 (q : ℝ) (k sLo S : ℕ) (lo : ℕ → ℤ) : ℝ :=
  causalOAvgEll1 q k sLo (fun m => (lo m : ℝ) / (S : ℝ))
private lemma causalGPre_mono {q : ℝ} {k m : ℕ} (hkm : k ≤ m) (hq0 : 0 ≤ q) {f g : ℕ → ℝ}
    (hfg : ∀ j, k ≤ j → j ≤ m → f j ≤ g j) : causalGPre q k m f ≤ causalGPre q k m g :=
  Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hfg (m - j) (by have := Finset.mem_range.mp hj; omega) (by omega)) (by positivity)
/-- Lower monotonicity of `intervalDpOAvgEll1`. -/
theorem intervalDpOAvgEll1_le {q : ℝ} {k sLo S : ℕ} (hk : k < sLo) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (lo : ℕ → ℤ) (oPre : ℕ → ℝ) (hle : ∀ m, k ≤ m → m < sLo → (lo m : ℝ) / (S : ℝ) ≤ oPre m) :
    intervalDpOAvgEll1 q k sLo S lo ≤ causalOAvgEll1 q k sLo oPre := by
  unfold intervalDpOAvgEll1 causalOAvgEll1; have h1mq : 0 ≤ 1 - q := by linarith
  exact add_le_add (Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hle _ (by have := Finset.mem_range.mp hs; omega) (by have := Finset.mem_range.mp hs; omega)) (by positivity))
    (mul_le_mul_of_nonneg_left (hle k le_rfl hk) (by positivity))
/-- Upper monotonicity of `intervalDpOAvgEll1`. -/
theorem causalOAvgEll1_le_intervalDp {q : ℝ} {k sLo S : ℕ} (hk : k < sLo) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hi : ℕ → ℤ) (oPre : ℕ → ℝ) (hge : ∀ m, k ≤ m → m < sLo → oPre m ≤ (hi m : ℝ) / (S : ℝ)) :
    causalOAvgEll1 q k sLo oPre ≤ intervalDpOAvgEll1 q k sLo S hi := by
  unfold intervalDpOAvgEll1 causalOAvgEll1; have h1mq : 0 ≤ 1 - q := by linarith
  exact add_le_add (Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hge _ (by have := Finset.mem_range.mp hs; omega) (by have := Finset.mem_range.mp hs; omega)) (by positivity))
    (mul_le_mul_of_nonneg_left (hge k le_rfl hk) (by positivity))
/-- Strict positivity soundness of integer-scaled interval bounds for `causalOAvgEll1`. -/
theorem intervalDpOAvgEll1_sound {q : ℝ} {k sLo S : ℕ} (hk : k < sLo) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (lo : ℕ → ℤ) (oPre : ℕ → ℝ) (hle : ∀ m, k ≤ m → m < sLo → (lo m : ℝ) / (S : ℝ) ≤ oPre m)
    (hpos : 0 < intervalDpOAvgEll1 q k sLo S lo) : 0 < causalOAvgEll1 q k sLo oPre :=
  lt_of_lt_of_le hpos (intervalDpOAvgEll1_le hk hq0 hq1 lo oPre hle)

/-! ## 4. Compact `DE-0646(a)` Witnesses (`k = 4, d = 2, s_lo = 10`, `q ∈ {7/8, 4/5}`) -/

private def lo78 : ℕ → ℤ | 4 => -5914818 | 5 => -17658798 | 6 => 3987818 | 7 => 12045501 | 8 => 5934136 | 9 => 19336820 | _ => 0
private def hi78 : ℕ → ℤ | 4 => -5580795 | 5 => -17380014 | 6 => 4217526 | 7 => 12237422 | 8 => 6098421 | 9 => 19478357 | _ => 0
private def lo78Tight : ℕ → ℤ | 4 => -5751691 | 5 => -17521596 | 6 => 4100562 | 7 => 12140793 | 8 => 6015738 | 9 => 19406780 | _ => 0
private def hi78Tight : ℕ → ℤ | 4 => -5751688 | 5 => -17521593 | 6 => 4100565 | 7 => 12140796 | 8 => 6015741 | 9 => 19406783 | _ => 0
private def lo45 : ℕ → ℤ | 4 => -3127458 | 5 => -4935015 | 6 => 60423 | 7 => 1981304 | 8 => 3164426 | 9 => 5563914 | _ => 0
private def hi45 : ℕ → ℤ | 4 => -2825328 | 5 => -4721264 | 6 => 213576 | 7 => 2096091 | 8 => 3251730 | 9 => 5630574 | _ => 0

/-- Certified `DE-0646(a)` positivity and sign-flip witness at `(k = 4, d = 2, s_lo = 10, q = 7/8)`
for any `oPre` enclosed in the Wave 82 integer interval DP bounds (`S = 10^12`). -/
theorem de0646a_causal_ell1_pos_witness_k4_d2_slo10_q78 (oPre : ℕ → ℝ)
    (hlo : ∀ m, 4 ≤ m → m < 10 → (lo78 m : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤ oPre m)
    (hhi : ∀ m, 4 ≤ m → m < 10 → oPre m ≤ (hi78 m : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) :
    0 < oPre 9 ∧ causalGPre (7 / 8) 4 7 oPre < 0 ∧ 0 < causalGPre (7 / 8) 4 8 oPre ∧
    0 < causalGPre (7 / 8) 4 9 oPre ∧ 225208 / (10 ^ 12 : ℝ) < causalOAvgEll1 (7 / 8) 4 10 oPre ∧
    causalOAvgEll1 (7 / 8) 4 10 oPre < 490229 / (10 ^ 12 : ℝ) ∧ 0 < causalOAvgEll1 (7 / 8) 4 10 oPre ∧
    1 < causalRSpike (7 / 8) 4 8 oPre ∧ causalRSpike (7 / 8) 4 9 oPre < -431 / 100 ∧
    431 / 100 < |causalRSpike (7 / 8) 4 9 oPre| := by
  have hop9 : 0 < oPre 9 := lt_of_lt_of_le (by norm_num [lo78]) (hlo 9 (by decide) (by decide))
  have hg7_hi : causalGPre (7 / 8) 4 7 oPre < 0 :=
    lt_of_le_of_lt (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hhi j h1 (by omega))
      (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [hi78])
  have hg8_lo : 4229949 / (10 ^ 12 : ℝ) < causalGPre (7 / 8) 4 8 oPre :=
    lt_of_lt_of_le (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo78])
      (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hlo j h1 (by omega))
  have hg8_hi : causalGPre (7 / 8) 4 8 oPre < 5120598 / (10 ^ 12 : ℝ) :=
    lt_of_le_of_lt (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hhi j h1 (by omega))
      (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [hi78])
  have hg9_lo : 0 < causalGPre (7 / 8) 4 9 oPre :=
    lt_of_lt_of_le (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo78])
      (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hlo j h1 (by omega))
  have hg8_pos : 0 < causalGPre (7 / 8) 4 8 oPre := by linarith
  have hoavg_lo : 225208 / (10 ^ 12 : ℝ) < causalOAvgEll1 (7 / 8) 4 10 oPre :=
    lt_of_lt_of_le (by unfold intervalDpOAvgEll1 causalOAvgEll1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo78])
      (intervalDpOAvgEll1_le (S := 10 ^ 12) (by decide) (by norm_num) (by norm_num) lo78 oPre hlo)
  have hoavg_hi : causalOAvgEll1 (7 / 8) 4 10 oPre < 490229 / (10 ^ 12 : ℝ) :=
    lt_of_le_of_lt (causalOAvgEll1_le_intervalDp (S := 10 ^ 12) (by decide) (by norm_num) (by norm_num) hi78 oPre hhi)
      (by unfold intervalDpOAvgEll1 causalOAvgEll1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [hi78])
  have hrs8 : 1 < causalRSpike (7 / 8) 4 8 oPre :=
    (causalGPre_pos_iff_causalRSpike_gt_one oPre (by decide) (by norm_num) hg7_hi).mp hg8_pos
  have hrs9 : causalRSpike (7 / 8) 4 9 oPre < -431 / 100 := by
    unfold causalRSpike; simp only [show (9 : ℕ) - 1 = 8 by decide]
    have hden : 0 < (7 / 8 : ℝ) * causalGPre (7 / 8) 4 8 oPre := by linarith
    have hop9_lo : 19336820 / (10 ^ 12 : ℝ) ≤ oPre 9 := by
      have := hlo 9 (by decide) (by decide); norm_num [lo78] at this ⊢; exact this
    rw [div_neg]; have : (431 : ℝ) / 100 < oPre 9 / ((7 / 8 : ℝ) * causalGPre (7 / 8) 4 8 oPre) :=
      (lt_div_iff₀ hden).mpr (by nlinarith)
    linarith
  exact ⟨hop9, hg7_hi, hg8_pos, hg9_lo, hoavg_lo, hoavg_hi, by linarith, hrs8, hrs9,
    by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Tight Wave 79 `10^-12` bracket witness at `(k = 4, d = 2, s_lo = 10, q = 7/8)` certifying
`4.46 < r_spike(8)`, `r_spike(9) < -4.75`, and `4.75 < |r_spike(9)|`. -/
theorem de0646a_w79_rspike_witness_k4_d2_slo10_q78 (oPre : ℕ → ℝ)
    (hlo : ∀ m, 4 ≤ m → m < 10 → (lo78Tight m : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤ oPre m)
    (hhi : ∀ m, 4 ≤ m → m < 10 → oPre m ≤ (hi78Tight m : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) :
    0 < oPre 9 ∧ 0 < causalGPre (7 / 8) 4 8 oPre ∧ 0 < causalGPre (7 / 8) 4 9 oPre ∧
    0 < causalOAvgEll1 (7 / 8) 4 10 oPre ∧ 446 / 100 < causalRSpike (7 / 8) 4 8 oPre ∧
    causalRSpike (7 / 8) 4 9 oPre < -475 / 100 ∧ 475 / 100 < |causalRSpike (7 / 8) 4 9 oPre| := by
  have hbase := de0646a_causal_ell1_pos_witness_k4_d2_slo10_q78 oPre
    (fun m h1 h2 => le_trans (by interval_cases m <;> norm_num [lo78, lo78Tight]) (hlo m h1 h2))
    (fun m h1 h2 => le_trans (hhi m h1 h2) (by interval_cases m <;> norm_num [hi78, hi78Tight]))
  have hg7_lo : -1539371 / (10 ^ 12 : ℝ) < causalGPre (7 / 8) 4 7 oPre :=
    lt_of_lt_of_le (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo78Tight])
      (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hlo j h1 (by omega))
  have hg8_hi : causalGPre (7 / 8) 4 8 oPre < 4668801 / (10 ^ 12 : ℝ) :=
    lt_of_le_of_lt (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hhi j h1 (by omega))
      (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [hi78Tight])
  have hrs8 : 446 / 100 < causalRSpike (7 / 8) 4 8 oPre := by
    unfold causalRSpike; simp only [show (8 : ℕ) - 1 = 7 by decide]
    have hden : 0 < -((7 / 8 : ℝ) * causalGPre (7 / 8) 4 7 oPre) := by nlinarith [hbase.2.1]
    have hop8_lo : 6015738 / (10 ^ 12 : ℝ) ≤ oPre 8 := by
      have := hlo 8 (by decide) (by decide); norm_num [lo78Tight] at this ⊢; exact this
    exact (lt_div_iff₀ hden).mpr (by nlinarith)
  have hrs9 : causalRSpike (7 / 8) 4 9 oPre < -475 / 100 := by
    unfold causalRSpike; simp only [show (9 : ℕ) - 1 = 8 by decide]
    have hden : 0 < (7 / 8 : ℝ) * causalGPre (7 / 8) 4 8 oPre := by nlinarith [hbase.2.2.1]
    have hop9_lo : 19406780 / (10 ^ 12 : ℝ) ≤ oPre 9 := by
      have := hlo 9 (by decide) (by decide); norm_num [lo78Tight] at this ⊢; exact this
    rw [div_neg]; have : (475 : ℝ) / 100 < oPre 9 / ((7 / 8 : ℝ) * causalGPre (7 / 8) 4 8 oPre) :=
      (lt_div_iff₀ hden).mpr (by nlinarith)
    linarith
  exact ⟨hbase.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.2.2.1, hrs8, hrs9,
    by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Certified compact fallback `DE-0646(a)` positivity witness at `(k = 4, d = 2, s_lo = 10, q = 4/5)`
(`S = 10^10`, `lo = +4.49799e-5 > 0`). -/
theorem de0646a_causal_ell1_pos_witness_k4_d2_slo10_q45 (oPre : ℕ → ℝ)
    (hlo : ∀ m, 4 ≤ m → m < 10 → (lo45 m : ℝ) / ((10 ^ 10 : ℕ) : ℝ) ≤ oPre m)
    (hhi : ∀ m, 4 ≤ m → m < 10 → oPre m ≤ (hi45 m : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) :
    0 < oPre 9 ∧ 0 < causalGPre (4 / 5) 4 9 oPre ∧
    449799 / (10 ^ 10 : ℝ) < causalOAvgEll1 (4 / 5) 4 10 oPre ∧
    causalOAvgEll1 (4 / 5) 4 10 oPre < 623996 / (10 ^ 10 : ℝ) ∧ 0 < causalOAvgEll1 (4 / 5) 4 10 oPre := by
  have hop9 : 0 < oPre 9 := lt_of_lt_of_le (by norm_num [lo45]) (hlo 9 (by decide) (by decide))
  have hg9 : 0 < causalGPre (4 / 5) 4 9 oPre :=
    lt_of_lt_of_le (by unfold causalGPre; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo45])
      (causalGPre_mono (by decide) (by norm_num) fun j h1 h2 => hlo j h1 (by omega))
  have hlo_o : 449799 / (10 ^ 10 : ℝ) < causalOAvgEll1 (4 / 5) 4 10 oPre :=
    lt_of_lt_of_le (by unfold intervalDpOAvgEll1 causalOAvgEll1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [lo45])
      (intervalDpOAvgEll1_le (S := 10 ^ 10) (by decide) (by norm_num) (by norm_num) lo45 oPre hlo)
  have hhi_o : causalOAvgEll1 (4 / 5) 4 10 oPre < 623996 / (10 ^ 10 : ℝ) :=
    lt_of_le_of_lt (causalOAvgEll1_le_intervalDp (S := 10 ^ 10) (by decide) (by norm_num) (by norm_num) hi45 oPre hhi)
      (by unfold intervalDpOAvgEll1 causalOAvgEll1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [hi45])
  exact ⟨hop9, hg9, hlo_o, hhi_o, by linarith⟩

/-- Explicit non-vacuity instantiations of the `DE-0646(a)` interval witness theorems. -/
theorem de0646a_witness_nonvacuity_q78_and_q45 :
    (∃ oPre : ℕ → ℝ, 0 < oPre 9 ∧ 0 < causalGPre (7 / 8) 4 8 oPre ∧
      0 < causalGPre (7 / 8) 4 9 oPre ∧ 0 < causalOAvgEll1 (7 / 8) 4 10 oPre ∧
      446 / 100 < causalRSpike (7 / 8) 4 8 oPre ∧ causalRSpike (7 / 8) 4 9 oPre < -475 / 100) ∧
    (∃ oPre : ℕ → ℝ, 0 < oPre 9 ∧ 0 < causalGPre (4 / 5) 4 9 oPre ∧
      449799 / (10 ^ 10 : ℝ) < causalOAvgEll1 (4 / 5) 4 10 oPre) := by
  refine ⟨⟨fun m => (lo78Tight m : ℝ) / ((10 ^ 12 : ℕ) : ℝ), ?_⟩,
          ⟨fun m => (lo45 m : ℝ) / ((10 ^ 10 : ℕ) : ℝ), ?_⟩⟩
  · have h := de0646a_w79_rspike_witness_k4_d2_slo10_q78 (fun m => (lo78Tight m : ℝ) / ((10 ^ 12 : ℕ) : ℝ))
      (fun _ _ _ => le_rfl) (fun m h1 h2 => by interval_cases m <;> norm_num [lo78Tight, hi78Tight])
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · have h := de0646a_causal_ell1_pos_witness_k4_d2_slo10_q45 (fun m => (lo45 m : ℝ) / ((10 ^ 10 : ℕ) : ℝ))
      (fun _ _ _ => le_rfl) (fun m h1 h2 => by interval_cases m <;> norm_num [lo45, hi45])
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end

end CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase

/- APAF Bioinformatics | SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.lean | Approved | 2026-12-29 -/
