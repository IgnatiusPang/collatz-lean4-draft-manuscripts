/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwistedModQBallotSupermartingaleBase
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-!
# Twisted `ZMod (q₀ * 2^L)` Quiet-Streak Decomposition (`#614` Base 2B-i)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

- **`isQuiet7Q` / `signedResQ`:** `1/128` quiet-step detector on `M_k = q₀ * 2^k`. Because
  `3^4 + 2^4 = 97 < 128`, every quiet transition `(t₁, m₁) → (t₂, m₂)` with `t₂ - t₁ ≤ 4` and
  `m₂ - m₁ ≤ 4` satisfies exact integer persistence `3^{m₂ - m₁} * s₂ = s₁`.
- **`twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ`:** Supermartingale bound by `lamBal ^ minLoudQ`.
- **`exists_quietQ_streak_decomp_with_top_bound`:** Maximal disjoint quiet-streak decomposition
  mirroring `MultiStreakIntervalPeelingAndMinLoudBase`.
-/

namespace CollatzAnalytic.TwistedModQStreakBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.TwistedModQBallotSupermartingaleBase

/-! ## 1. `isQuiet7Q`, `signedResQ`, & Exact Integer Streak Persistence -/

/-- Quiet-step indicator at modulus `M = q₀ * 2^n` with threshold `1/128`. -/
def isQuiet7Q (n q₀ j Δ : ℕ) : Bool :=
  decide (128 * min (nodeUQ n q₀ j Δ) (q₀ * 2 ^ n - nodeUQ n q₀ j Δ) < q₀ * 2 ^ n)

/-- Signed centred representative in `(-M/2, M/2]` of `nodeUQ n q₀ j Δ`. -/
def signedResQ (n q₀ j Δ : ℕ) : ℤ :=
  let M := q₀ * 2 ^ n
  let u := nodeUQ n q₀ j Δ
  if u ≤ M - u then (u : ℤ) else (u : ℤ) - (M : ℤ)

lemma signedResQ_props {n q₀ j Δ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (hΔ : ¬ (q₀ ∣ Δ)) :
    signedResQ n q₀ j Δ ≠ 0 ∧
    |signedResQ n q₀ j Δ| = (min (nodeUQ n q₀ j Δ) (q₀ * 2 ^ n - nodeUQ n q₀ j Δ) : ℤ) ∧
    ((q₀ * 2 ^ n : ℕ) : ℤ) ∣ ((3 : ℤ) ^ (j + 1) * signedResQ n q₀ j Δ - (Δ : ℤ)) := by
  have : NeZero (q₀ * 2 ^ n) := ⟨by positivity⟩
  set M := q₀ * 2 ^ n
  set u := nodeUQ n q₀ j Δ
  have hu_lt : u < M := ZMod.val_lt _
  have habs : |signedResQ n q₀ j Δ| = (min u (M - u) : ℤ) := by
    dsimp only [signedResQ]
    change |if u ≤ M - u then (u : ℤ) else (u : ℤ) - (M : ℤ)| = (min u (M - u) : ℤ)
    split_ifs with hle
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have : (u : ℤ) ≤ (M : ℤ) - (u : ℤ) := by omega
      exact (min_eq_left this).symm
    · rw [abs_of_nonpos (by omega)]
      have : (M : ℤ) - (u : ℤ) ≤ (u : ℤ) := by omega
      rw [min_eq_right this]; ring
  have hcast : (signedResQ n q₀ j Δ : ZMod M) = (3 : ZMod M)⁻¹ ^ (j + 1) * (Δ : ZMod M) := by
    have huc : (u : ZMod M) = (3 : ZMod M)⁻¹ ^ (j + 1) * (Δ : ZMod M) := ZMod.natCast_zmod_val _
    dsimp only [signedResQ]; split_ifs
    · simpa using huc
    · push_cast; rw [show (q₀ : ZMod M) * 2 ^ n = (M : ZMod M) by dsimp only [M]; push_cast; rfl,
        ZMod.natCast_self, sub_zero]; exact huc
  have hdvd : (M : ℤ) ∣ ((3 : ℤ) ^ (j + 1) * signedResQ n q₀ j Δ - (Δ : ℤ)) := by
    have h0 : (((3 : ℤ) ^ (j + 1) * signedResQ n q₀ j Δ - (Δ : ℤ) : ℤ) : ZMod M) = 0 := by
      push_cast; rw [hcast, ← mul_assoc, ← mul_pow, three_mul_inv_zmodQ hq h3, one_pow, one_mul, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hnz : signedResQ n q₀ j Δ ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_sub, dvd_neg] at hdvd
    have hq_dvd : (q₀ : ℤ) ∣ (Δ : ℤ) :=
      (dvd_mul_right (q₀ : ℤ) ((2 ^ n : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
    exact hΔ (Int.natCast_dvd_natCast.mp hq_dvd)
  exact ⟨hnz, habs, hdvd⟩

lemma quietQ_step_persistence {n₁ n₂ q₀ j₁ j₂ Δ : ℕ}
    (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (hΔ : ¬ (q₀ ∣ Δ))
    (hn : n₂ ≤ n₁) (hnd : n₁ - n₂ ≤ 4) (hj : j₁ ≤ j₂) (hjd : j₂ - j₁ ≤ 4)
    (hq1 : isQuiet7Q n₁ q₀ j₁ Δ = true) (hq2 : isQuiet7Q n₂ q₀ j₂ Δ = true) :
    (3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ = signedResQ n₁ q₀ j₁ Δ := by
  have ⟨_, habs1, hd1⟩ := signedResQ_props (n := n₁) (j := j₁) hq h3 hΔ
  have ⟨_, habs2, hd2⟩ := signedResQ_props (n := n₂) (j := j₂) hq h3 hΔ
  set M₁ := q₀ * 2 ^ n₁; set M₂ := q₀ * 2 ^ n₂
  have hM_dvd : (M₂ : ℤ) ∣ (M₁ : ℤ) := by exact_mod_cast Nat.mul_dvd_mul_left q₀ (pow_dvd_pow 2 hn)
  have hd1' : (M₂ : ℤ) ∣ ((3 : ℤ) ^ (j₁ + 1) * signedResQ n₁ q₀ j₁ Δ - (Δ : ℤ)) := hM_dvd.trans hd1
  have hdiff : (M₂ : ℤ) ∣
      ((3 : ℤ) ^ (j₁ + 1) * ((3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ)) := by
    have hsub := dvd_sub hd2 hd1'
    have heq : ((3 : ℤ) ^ (j₂ + 1) * signedResQ n₂ q₀ j₂ Δ - (Δ : ℤ)) -
        ((3 : ℤ) ^ (j₁ + 1) * signedResQ n₁ q₀ j₁ Δ - (Δ : ℤ)) =
        (3 : ℤ) ^ (j₁ + 1) * ((3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ) := by
      have : j₂ + 1 = (j₁ + 1) + (j₂ - j₁) := by omega
      rw [this, pow_add]; ring
    rwa [heq] at hsub
  have hcop : Nat.Coprime M₂ (3 ^ (j₁ + 1)) :=
    Nat.Coprime.pow_right (j₁ + 1) ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_right
      (Nat.Coprime.pow_right n₂ (by decide : Nat.Coprime 3 2))).symm
  have hd_eq : (M₂ : ℤ) ∣ ((3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ) := by
    have hnat : M₂ ∣ 3 ^ (j₁ + 1) * ((3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ).natAbs := by
      have h := Int.natCast_dvd.mp hdiff
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hnat)
  have h1_lt : 128 * |signedResQ n₁ q₀ j₁ Δ| < (M₁ : ℤ) := by
    have : NeZero (q₀ * 2 ^ n₁) := ⟨by positivity⟩
    rw [habs1]
    have hn : 128 * min (nodeUQ n₁ q₀ j₁ Δ) (q₀ * 2 ^ n₁ - nodeUQ n₁ q₀ j₁ Δ) < q₀ * 2 ^ n₁ :=
      of_decide_eq_true hq1
    have hZ : ((128 * min (nodeUQ n₁ q₀ j₁ Δ) (q₀ * 2 ^ n₁ - nodeUQ n₁ q₀ j₁ Δ) : ℕ) : ℤ) < (M₁ : ℤ) :=
      Nat.cast_lt.mpr hn
    have h1 : (nodeUQ n₁ q₀ j₁ Δ) ≤ q₀ * 2 ^ n₁ := (ZMod.val_lt _).le
    simpa [Nat.cast_mul, Nat.cast_min, Nat.cast_sub h1] using hZ
  have h2_lt : 128 * |signedResQ n₂ q₀ j₂ Δ| < (M₂ : ℤ) := by
    have : NeZero (q₀ * 2 ^ n₂) := ⟨by positivity⟩
    rw [habs2]
    have hn : 128 * min (nodeUQ n₂ q₀ j₂ Δ) (q₀ * 2 ^ n₂ - nodeUQ n₂ q₀ j₂ Δ) < q₀ * 2 ^ n₂ :=
      of_decide_eq_true hq2
    have hZ : ((128 * min (nodeUQ n₂ q₀ j₂ Δ) (q₀ * 2 ^ n₂ - nodeUQ n₂ q₀ j₂ Δ) : ℕ) : ℤ) < (M₂ : ℤ) :=
      Nat.cast_lt.mpr hn
    have h1 : (nodeUQ n₂ q₀ j₂ Δ) ≤ q₀ * 2 ^ n₂ := (ZMod.val_lt _).le
    simpa [Nat.cast_mul, Nat.cast_min, Nat.cast_sub h1] using hZ
  have hM1_le : (M₁ : ℤ) ≤ 16 * (M₂ : ℤ) := by
    have h2 : 2 ^ n₁ ≤ 16 * 2 ^ n₂ := by
      calc 2 ^ n₁ = 2 ^ (n₁ - n₂) * 2 ^ n₂ := by rw [← pow_add, Nat.sub_add_cancel hn]
        _ ≤ 2 ^ 4 * 2 ^ n₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hnd)
        _ = 16 * 2 ^ n₂ := by norm_num
    exact_mod_cast (by nlinarith : q₀ * 2 ^ n₁ ≤ 16 * (q₀ * 2 ^ n₂))
  have h3_le : (3 : ℤ) ^ (j₂ - j₁) ≤ 81 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide) hjd : 3 ^ (j₂ - j₁) ≤ 3 ^ 4)
  have hlt_M2 : |(3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ| < (M₂ : ℤ) := by
    have htri := abs_sub ((3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ) (signedResQ n₁ q₀ j₁ Δ)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (j₂ - j₁))] at htri
    nlinarith only [htri, h1_lt, h2_lt, hM1_le, h3_le, abs_nonneg (signedResQ n₂ q₀ j₂ Δ)]
  rcases hd_eq with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    have h2 : (M₂ : ℤ) ≤ |(3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (M₂ : ℤ))]
      nlinarith [show (0 : ℤ) ≤ (M₂ : ℤ) by positivity]
    linarith
  have hzero : (3 : ℤ) ^ (j₂ - j₁) * signedResQ n₂ q₀ j₂ Δ - signedResQ n₁ q₀ j₁ Δ = 0 := by
    rw [hk, hk0, mul_zero]
  exact sub_eq_zero.mp hzero

private lemma abs_cos_le_of_not_isQuiet7Q {n q₀ j Δ : ℕ} (hq : 1 ≤ q₀) (hqi : isQuiet7Q n q₀ j Δ = false) :
    |Real.cos (Real.pi * (nodeUQ n q₀ j Δ : ℝ) / ((q₀ * 2 ^ n : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 128) := by
  set M := q₀ * 2 ^ n
  set u := nodeUQ n q₀ j Δ
  have : NeZero M := ⟨by positivity⟩
  have hu_lt : u < M := ZMod.val_lt _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set d := min u (M - u)
  have hd_ge : M ≤ 128 * d := by have := of_decide_eq_false hqi; omega
  have hd_le : 2 * d ≤ M := by dsimp only [d]; omega
  have hθ_lo : Real.pi / 128 ≤ Real.pi * (d : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hM_pos]
    have : (M : ℝ) ≤ 128 * (d : ℝ) := by exact_mod_cast hd_ge
    nlinarith [Real.pi_pos]
  have hθ_hi : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have : 2 * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_le
    nlinarith [Real.pi_pos]
  have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / (M : ℝ))| = Real.cos (Real.pi * (d : ℝ) / (M : ℝ)) := by
    have hnn : 0 ≤ Real.cos (Real.pi * (d : ℝ) / (M : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩
    by_cases hle : u ≤ M - u
    · have hd_eq : d = u := min_eq_left hle
      rw [hd_eq] at hnn ⊢; exact abs_of_nonneg hnn
    · have hd_eq : d = M - u := min_eq_right (by omega)
      rw [hd_eq] at hnn ⊢
      have harg : Real.pi * ((M - u : ℕ) : ℝ) / (M : ℝ) = Real.pi - Real.pi * (u : ℝ) / (M : ℝ) := by
        rw [Nat.cast_sub hu_lt.le]; field_simp [hM_pos.ne']
      rw [harg, Real.cos_pi_sub] at hnn ⊢
      rw [← abs_neg, abs_of_nonneg hnn]
  rw [hcos_eq]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hθ_hi]⟩ hθ_lo

/-! ## 2. `minLoudQ`, Supermartingale Bound, & Maximal Quiet-Streak Decomposition -/

/-- Minimum number of loud nodes along any path from `(t, m)` down to `t_stop` at `M = q₀ * 2^{L - t}`. -/
def minLoudQ (L q₀ t_stop Δ t m : ℕ) : ℕ :=
  if _ : t + 16 ≤ t_stop then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let lq := if isQuiet7Q (L - t₁) q₀ m₁ Δ then 0 else 1
    let c0 := if 2 ^ t₂ < 3 ^ m₁ then minLoudQ L q₀ t_stop Δ t₂ m₁ else minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)
    let c1 := minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)
    let c2 := minLoudQ L q₀ t_stop Δ t₂ (m₁ + 2)
    lq + min c0 (min c1 c2)
  else 0
termination_by t_stop - t
decreasing_by all_goals (have := forcedOnes_le_two t m; omega)

/-- **Theorem 2B-i (`0` Axioms):** Adaptive `U_2` decay bound by `lamBal ^ minLoudQ`. -/
theorem twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ (L q₀ t_stop Δ : ℕ)
    (hq : 1 ≤ q₀) (htstop_L : t_stop ≤ L) (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    twistedQAdaptU2Stop L q₀ t_stop t m Δ ≤ lamBal ^ (minLoudQ L q₀ t_stop Δ t m) := by
  unfold twistedQAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m; set t₁ := t + b; set m₁ := m + b; set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    set best_sub :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoudQ L q₀ t_stop Δ t₂ m₁ else minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1))
        (min (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 2)))
    have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
        (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
        2 * ballotCount t₂ (m₁ + 1) (L - t₂) + ballotCount t₂ (m₁ + 2) (L - t₂) := by
      rw [show L - t₁ = (L - t₂) + 2 by omega]; exact ballotCount_two_step_interior hint
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le).le
    set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    have hsum_one : w0 + 2 * w1 + w2 = 1 := by
      have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
          2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) + (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by
        exact_mod_cast hcnt_eq
      dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
    have h0_bd : w0 * twistedQAdaptU2Stop L q₀ t_stop t₂ m₁ Δ ≤ w0 * lamBal ^ best_sub := by
      dsimp only [w0]; split_ifs with ha
      · exact mul_le_mul_of_nonneg_left
          ((twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ L q₀ t_stop Δ hq htstop_L t₂ m₁ ha.le).trans
            (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
              (by dsimp only [best_sub]; simp only [ha, ↓reduceIte]; exact min_le_left _ _)))
          (by positivity)
      · simp
    have h1_bd : twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ ≤ lamBal ^ best_sub :=
      (twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ L q₀ t_stop Δ hq htstop_L t₂ (m₁ + 1) hle_m1).trans
        (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
          (by dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have h2_bd : twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 2) Δ ≤ lamBal ^ best_sub :=
      (twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ L q₀ t_stop Δ hq htstop_L t₂ (m₁ + 2) hle_m2).trans
        (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
          (by dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_right _ _)))
    have hu1_nn := twistedQAdaptU2Stop_nonneg L q₀ t_stop t₂ (m₁ + 1) Δ
    have hml_eq : minLoudQ L q₀ t_stop Δ t m =
        (if isQuiet7Q (L - t₁) q₀ m₁ Δ then 0 else 1) + best_sub := by
      rw [minLoudQ]; simp only [h.1, ↓reduceDIte]; rfl
    rw [hml_eq]
    cases hqi : isQuiet7Q (L - t₁) q₀ m₁ Δ with
    | true =>
        simp only [↓reduceIte, zero_add]
        have hcos := Real.abs_cos_le_one (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))|) *
            twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ ≤ 2 * w1 * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * 1) * twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * lamBal ^ best_sub := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_bd (by positivity)
        calc _ ≤ w0 * lamBal ^ best_sub + 2 * w1 * lamBal ^ best_sub + w2 * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = lamBal ^ best_sub := by linear_combination lamBal ^ best_sub * hsum_one
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pow_add, pow_one]
        have hcos := abs_cos_le_of_not_isQuiet7Q hq hqi
        have hp01_ge : (1 : ℝ) / 11 ≤ w1 := by
          have h11 : ballotCount t₁ m₁ (L - t₁) ≤ 11 * ballotCount t₂ (m₁ + 1) (L - t₂) := by
            rw [show L - t₁ = (L - t₂) + 2 by omega]; exact ballotCount_le_eleven_mul_mid hint
          dsimp only [w1]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hcnt_pos]
          have : (ballotCount t₁ m₁ (L - t₁) : ℝ) ≤ 11 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) := by exact_mod_cast h11
          linarith
        have hwt_le : w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2 ≤ lamBal := by
          unfold lamBal; nlinarith [sub_pos.mpr cos_pi_div_128_lt_one]
        have hcos_nn : 0 ≤ Real.cos (Real.pi / 128) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))|) *
            twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ ≤
            2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * Real.cos (Real.pi / 128)) * twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub :=
                mul_le_mul_of_nonneg_left h1_bd (by positivity)
        calc _ ≤ w0 * lamBal ^ best_sub + 2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub +
              w2 * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = (w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2) * lamBal ^ best_sub := by ring
          _ ≤ lamBal * lamBal ^ best_sub := mul_le_mul_of_nonneg_right hwt_le (pow_nonneg lamBal_pos.le _)
  · have hml0 : minLoudQ L q₀ t_stop Δ t m = 0 := by rw [minLoudQ]; simp [show ¬ (t + 16 ≤ t_stop) by omega]
    rw [hml0, pow_zero]
termination_by t_stop - t
decreasing_by all_goals (have := forcedOnes_le_two t m; omega)

/-- Valid quiet streak record for `M = q₀ * 2^n`. -/
structure QStreakRec where
  a_bot : ℕ
  b_top : ℕ
  m_bot : ℕ
  s_val : ℤ

def IsValidQStreaks (L q₀ K_eff Δ : ℕ) (l : List QStreakRec) : Prop :=
  (∀ s ∈ l,
    10 ≤ s.a_bot ∧ s.a_bot ≤ s.b_top ∧ s.b_top ≤ L ∧ 14 ≤ s.b_top ∧
    s.m_bot + 1 ≤ L ∧ 2 ^ K_eff < 3 ^ (1 + s.m_bot) ∧
    s.s_val ≠ 0 ∧ 128 * |s.s_val| < ((q₀ * 2 ^ s.a_bot : ℕ) : ℤ) ∧
    (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.s_val - (Δ : ℤ))) ∧
  l.Pairwise (fun s₁ s₂ => s₂.b_top < s₁.a_bot)

def topOfQQ : List QStreakRec → ℕ
  | [] => 0
  | s :: _ => s.b_top

def gapBelowQQ : List QStreakRec → ℕ
  | [] => 0
  | [s] => s.a_bot
  | s :: s₂ :: r => (s.a_bot - s₂.b_top) + gapBelowQQ (s₂ :: r)

def spanSumQ : List QStreakRec → ℕ
  | [] => 0
  | s :: r => (s.b_top - s.a_bot) + spanSumQ r

lemma a_bot_le_gap_add_topQQ {L q₀ K_eff Δ : ℕ} {s : QStreakRec} {rest : List QStreakRec}
    (hval : IsValidQStreaks L q₀ K_eff Δ (s :: rest)) :
    s.a_bot ≤ gapBelowQQ (s :: rest) + topOfQQ rest := by
  cases rest with
  | nil => simp [gapBelowQQ, topOfQQ]
  | cons s₂ r₂ =>
      dsimp only [gapBelowQQ, topOfQQ]; omega

lemma gapBelowQQ_tail_le {L q₀ K_eff Δ : ℕ} {s : QStreakRec} {rest : List QStreakRec}
    (hval : IsValidQStreaks L q₀ K_eff Δ (s :: rest)) :
    gapBelowQQ rest ≤ gapBelowQQ (s :: rest) := by
  cases rest with
  | nil => simp [gapBelowQQ]
  | cons s₂ r₂ => dsimp only [gapBelowQQ]; omega

lemma topOfQQ_eq_gap_add_span {L q₀ K_eff Δ : ℕ} {l : List QStreakRec}
    (hval : IsValidQStreaks L q₀ K_eff Δ l) :
    topOfQQ l = gapBelowQQ l + spanSumQ l := by
  induction l with
  | nil => simp [topOfQQ, gapBelowQQ, spanSumQ]
  | cons s rest ih =>
      have hr : IsValidQStreaks L q₀ K_eff Δ rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hr
      have hsb := (hval.1 s (List.mem_cons_self ..)).2.1
      cases rest with
      | nil => simp [topOfQQ, gapBelowQQ, spanSumQ]; omega
      | cons s₂ r₂ =>
          have hpw := (List.pairwise_cons.mp hval.2).1 s₂ (List.mem_cons_self ..)
          dsimp only [topOfQQ, gapBelowQQ, spanSumQ] at hih ⊢; omega

lemma spanSumQ_le_topOfQQ {L q₀ K_eff Δ : ℕ} {l : List QStreakRec}
    (hval : IsValidQStreaks L q₀ K_eff Δ l) :
    spanSumQ l ≤ topOfQQ l := by
  rw [topOfQQ_eq_gap_add_span hval]; omega

private lemma minLoudQ_pick_child (L q₀ t_stop Δ t m : ℕ)
    (h : t + 16 ≤ t_stop) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    let b := forcedOnes t m; let t₁ := t + b; let m₁ := m + b; let t₂ := t₁ + 2
    ∃ a : ℕ, a ≤ 2 ∧ 2 ^ t₂ ≤ 3 ^ (m₁ + a) ∧
      minLoudQ L q₀ t_stop Δ t m =
        (if isQuiet7Q (L - t₁) q₀ m₁ Δ then 0 else 1) + minLoudQ L q₀ t_stop Δ t₂ (m₁ + a) := by
  dsimp only
  set b := forcedOnes t m; set t₁ := t + b; set m₁ := m + b; set t₂ := t₁ + 2
  have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
  have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
    have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
    exact this.le
  have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hdef : minLoudQ L q₀ t_stop Δ t m =
      (if isQuiet7Q (L - t₁) q₀ m₁ Δ then 0 else 1) +
        min (if 2 ^ t₂ < 3 ^ m₁ then minLoudQ L q₀ t_stop Δ t₂ m₁
             else minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1))
          (min (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 2))) := by
    rw [minLoudQ]; simp only [h, ↓reduceDIte]; rfl
  have hmin3 : ∀ x y z : ℕ, min x (min y z) = x ∨ min x (min y z) = y ∨ min x (min y z) = z := by
    intro x y z; omega
  by_cases ha : 2 ^ t₂ < 3 ^ m₁
  · rw [if_pos ha] at hdef
    rcases hmin3 (minLoudQ L q₀ t_stop Δ t₂ m₁) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 2)) with he | he | he
    · exact ⟨0, by omega, by simpa using ha.le, by rw [hdef, add_zero, he]⟩
    · exact ⟨1, by omega, hle_m1, by rw [hdef, he]⟩
    · exact ⟨2, by omega, hle_m2, by rw [hdef, he]⟩
  · rw [if_neg ha] at hdef
    rcases hmin3 (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 1)) (minLoudQ L q₀ t_stop Δ t₂ (m₁ + 2)) with he | he | he
    · exact ⟨1, by omega, hle_m1, by rw [hdef, he]⟩
    · exact ⟨1, by omega, hle_m1, by rw [hdef, he]⟩
    · exact ⟨2, by omega, hle_m2, by rw [hdef, he]⟩

private lemma three_pow_gt_two_pow_K_Q {K_eff t m b : ℕ} (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) :
    2 ^ K_eff < 3 ^ (1 + (m + b)) := by
  calc 2 ^ K_eff ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hKt
    _ ≤ 3 ^ m := hle
    _ < 3 ^ (1 + (m + b)) := Nat.pow_lt_pow_right (by decide) (by omega)

private theorem exists_quietQ_streak_decomp_aux (L q₀ t_stop K_eff Δ : ℕ)
    (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (hΔ : ¬ (q₀ ∣ Δ)) (hband : t_stop + 14 ≤ L)
    (t m : ℕ) (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    ∃ streaks : List QStreakRec,
      IsValidQStreaks L q₀ K_eff Δ streaks ∧
      (∀ s ∈ streaks, s.b_top ≤ L - tAnchor t_stop t m) ∧
      (if t + 16 ≤ t_stop ∧ isQuiet7Q (L - (t + forcedOnes t m)) q₀ (m + forcedOnes t m) Δ = true then
        ∃ hd tl, streaks = hd :: tl ∧
          hd.b_top = L - (t + forcedOnes t m) ∧
          m + forcedOnes t m ≤ hd.m_bot ∧
          signedResQ (L - (t + forcedOnes t m)) q₀ (m + forcedOnes t m) Δ =
            (3 : ℤ) ^ (hd.m_bot - (m + forcedOnes t m)) * hd.s_val ∧
          streaks.length ≤ minLoudQ L q₀ t_stop Δ t m + 1
      else
        streaks.length ≤ minLoudQ L q₀ t_stop Δ t m) ∧
      t_stop - tAnchor t_stop t m ≤
        8 * minLoudQ L q₀ t_stop Δ t m + 17 + spanSumQ streaks +
          (if t + 16 ≤ t_stop ∧ isQuiet7Q (L - (t + forcedOnes t m)) q₀ (m + forcedOnes t m) Δ = true
           then 4 else 0) := by
  by_cases hrange : t + 16 ≤ t_stop
  · set b := forcedOnes t m; set t₁ := t + b; set m₁ := m + b; set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hta_eq : tAnchor t_stop t m = t₁ := by unfold tAnchor; simp [hrange, t₁, b]
    obtain ⟨a, ha, ha_alive, hml_step⟩ := minLoudQ_pick_child L q₀ t_stop Δ t m hrange hle hmt
    have hsub := exists_quietQ_streak_decomp_aux L q₀ t_stop K_eff Δ hq h3 hΔ hband
      t₂ (m₁ + a) (by omega) ha_alive (by omega)
    obtain ⟨sub, ⟨hsub_mem, hsub_pw⟩, hsub_btop, hsub_case, hsub_cov⟩ := hsub
    set b' := forcedOnes t₂ (m₁ + a)
    have hb' := forcedOnes_le_two t₂ (m₁ + a)
    have hta_ch_lo : t₂ ≤ tAnchor t_stop t₂ (m₁ + a) := by unfold tAnchor; split_ifs <;> omega
    have hta_ch_hi : tAnchor t_stop t₂ (m₁ + a) ≤ t₁ + 4 := by unfold tAnchor; split_ifs <;> omega
    cases hq_cur : isQuiet7Q (L - t₁) q₀ m₁ Δ with
    | false =>
        have hml_eq : minLoudQ L q₀ t_stop Δ t m = 1 + minLoudQ L q₀ t_stop Δ t₂ (m₁ + a) := by
          simpa [hq_cur, t₁, m₁, t₂, b] using hml_step
        refine ⟨sub, ⟨hsub_mem, hsub_pw⟩, ?_, ?_, ?_⟩
        · intro s hs; rw [hta_eq]; exact (hsub_btop s hs).trans (by omega)
        · simp only [hrange, Bool.false_eq_true, and_false, ↓reduceIte]
          split_ifs at hsub_case <;> omega
        · simp only [hrange, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
          rw [hta_eq, hml_eq]; split_ifs at hsub_cov <;> omega
    | true =>
        have hml_eq : minLoudQ L q₀ t_stop Δ t m = minLoudQ L q₀ t_stop Δ t₂ (m₁ + a) := by
          simpa [hq_cur, t₁, m₁, t₂, b] using hml_step
        by_cases hchq : t₂ + 16 ≤ t_stop ∧ isQuiet7Q (L - (t₂ + b')) q₀ (m₁ + a + b') Δ = true
        · simp only [hchq] at hsub_case hsub_cov
          obtain ⟨hd, tl, hsub_eq, _, hhd_m, hhd_sr, hsub_len⟩ := hsub_case
          have hhd_mem : hd ∈ sub := by rw [hsub_eq]; simp
          obtain ⟨ha10, hab, hcb, hbl, hmL, h3K, hbnz, hbabs, _⟩ := hsub_mem hd hhd_mem
          set hd' : QStreakRec := { hd with b_top := L - t₁ }
          have hta_ch_eq : tAnchor t_stop t₂ (m₁ + a) = t₂ + b' := by unfold tAnchor; simp [hchq.1, b']
          have hforc := quietQ_step_persistence (n₁ := L - t₁) (n₂ := L - (t₂ + b'))
            (j₁ := m₁) (j₂ := m₁ + a + b') hq h3 hΔ (by omega) (by omega) (by omega) (by omega) hq_cur hchq.2
          have hsr' : signedResQ (L - t₁) q₀ m₁ Δ = (3 : ℤ) ^ (hd.m_bot - m₁) * hd.s_val := by
            rw [← hforc, hhd_sr, ← mul_assoc, ← pow_add,
              show m₁ + a + b' - m₁ + (hd.m_bot - (m₁ + a + b')) = hd.m_bot - m₁ by omega]
          have hdvd' : (2 : ℤ) ^ (L - t₁) ∣ ((3 : ℤ) ^ (1 + hd.m_bot) * hd.s_val - (Δ : ℤ)) := by
            have htop := (signedResQ_props (n := L - t₁) (j := m₁) hq h3 hΔ).2.2
            have h2d : (2 : ℤ) ^ (L - t₁) ∣ ((q₀ * 2 ^ (L - t₁) : ℕ) : ℤ) := by
              rw [Nat.cast_mul]; exact dvd_mul_left _ _
            have htop2 := h2d.trans htop
            rw [hsr'] at htop2
            have heq : (3 : ℤ) ^ (m₁ + 1) * ((3 : ℤ) ^ (hd.m_bot - m₁) * hd.s_val) - (Δ : ℤ) =
                (3 : ℤ) ^ (1 + hd.m_bot) * hd.s_val - (Δ : ℤ) := by
              rw [← mul_assoc, ← pow_add, show m₁ + 1 + (hd.m_bot - m₁) = 1 + hd.m_bot by omega]
            rwa [heq] at htop2
          have hspan_eq : spanSumQ (hd' :: tl) = spanSumQ sub + (2 + b') := by
            rw [hsub_eq]; simp only [spanSumQ, hd']; omega
          refine ⟨hd' :: tl, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | htl
            · exact ⟨ha10, by dsimp only [hd']; omega, by dsimp only [hd']; omega,
                by dsimp only [hd']; omega, hmL, h3K, hbnz, hbabs, hdvd'⟩
            · exact hsub_mem s (by rw [hsub_eq]; exact List.mem_cons_of_mem _ htl)
          · rw [hsub_eq] at hsub_pw
            exact List.pairwise_cons.mpr ⟨(List.pairwise_cons.mp hsub_pw).1, (List.pairwise_cons.mp hsub_pw).2⟩
          · intro s hs; rw [hta_eq]
            rcases List.mem_cons.mp hs with rfl | htl
            · dsimp only [hd']; exact le_rfl
            · exact (hsub_btop s (by rw [hsub_eq]; exact List.mem_cons_of_mem _ htl)).trans (by omega)
          · simp only [hrange, and_self, ↓reduceIte]
            refine ⟨hd', tl, rfl, rfl, by dsimp only [hd']; omega, hsr', ?_⟩
            rw [hsub_eq] at hsub_len; simp only [List.length_cons] at hsub_len ⊢; omega
          · simp only [hrange, and_self, ↓reduceIte]
            rw [hta_eq, hml_eq, hspan_eq]; rw [hta_ch_eq] at hsub_cov
            simp only [ite_true, and_self] at hsub_cov ⊢; omega
        · simp only [hchq, ↓reduceIte] at hsub_case
          simp only [hchq, ↓reduceIte, add_zero] at hsub_cov
          set s_new : QStreakRec :=
            { a_bot := L - t₁, b_top := L - t₁, m_bot := m₁, s_val := signedResQ (L - t₁) q₀ m₁ Δ }
          have ⟨hs_ne, hs_abs, hs_dvdM⟩ := signedResQ_props (n := L - t₁) (j := m₁) hq h3 hΔ
          have hs_lt : 128 * |s_new.s_val| < ((q₀ * 2 ^ s_new.a_bot : ℕ) : ℤ) := by
            have : NeZero (q₀ * 2 ^ (L - t₁)) := ⟨by positivity⟩
            dsimp only [s_new]; rw [hs_abs]
            have hn : 128 * min (nodeUQ (L - t₁) q₀ m₁ Δ) (q₀ * 2 ^ (L - t₁) - nodeUQ (L - t₁) q₀ m₁ Δ) <
                q₀ * 2 ^ (L - t₁) := of_decide_eq_true hq_cur
            have h1 : nodeUQ (L - t₁) q₀ m₁ Δ ≤ q₀ * 2 ^ (L - t₁) := (ZMod.val_lt _).le
            simpa [Nat.cast_mul, Nat.cast_min, Nat.cast_sub h1] using (Nat.cast_lt (α := ℤ)).mpr hn
          have hs_dvd : (2 : ℤ) ^ s_new.b_top ∣ ((3 : ℤ) ^ (1 + s_new.m_bot) * s_new.s_val - (Δ : ℤ)) := by
            dsimp only [s_new]
            have h2d : (2 : ℤ) ^ (L - t₁) ∣ ((q₀ * 2 ^ (L - t₁) : ℕ) : ℤ) := by
              rw [Nat.cast_mul]; exact dvd_mul_left _ _
            rw [show 1 + m₁ = m₁ + 1 by omega]; exact h2d.trans hs_dvdM
          have hspan_eq : spanSumQ (s_new :: sub) = spanSumQ sub := by
            simp only [spanSumQ, s_new, Nat.sub_self, zero_add]
          refine ⟨s_new :: sub, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · refine ⟨?_, le_rfl, ?_, ?_, ?_, three_pow_gt_two_pow_K_Q hKt hle, hs_ne, hs_lt, hs_dvd⟩ <;>
                (dsimp only [s_new]; omega)
            · exact hsub_mem s hs'
          · exact List.pairwise_cons.mpr ⟨fun s hs =>
              lt_of_le_of_lt (hsub_btop s hs) (by dsimp only [s_new]; omega), hsub_pw⟩
          · intro s hs; rw [hta_eq]
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact le_rfl
            · exact (hsub_btop s hs').trans (by omega)
          · simp only [hrange, and_self, ↓reduceIte]
            refine ⟨s_new, sub, rfl, rfl, le_rfl, by rw [Nat.sub_self, pow_zero, one_mul], ?_⟩
            simp only [List.length_cons]; omega
          · simp only [hrange, and_self, ↓reduceIte]
            rw [hta_eq, hml_eq, hspan_eq]; omega
  · have hta_eq : tAnchor t_stop t m = t := by unfold tAnchor; simp [hrange]
    have hcond : ¬ (t + 16 ≤ t_stop ∧ isQuiet7Q (L - (t + forcedOnes t m)) q₀ (m + forcedOnes t m) Δ = true) := by
      simp [hrange]
    refine ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp, by simp [hcond], ?_⟩
    simp only [hcond, ↓reduceIte, add_zero, hta_eq, spanSumQ]; omega
termination_by t_stop - t
decreasing_by omega

/-- **Maximal Disjoint Quiet-Streak Decomposition with Top Bound (`0` Axioms).** -/
theorem exists_quietQ_streak_decomp_with_top_bound (L q₀ t_stop K_eff Δ : ℕ)
    (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀)) (hΔ : ¬ (q₀ ∣ Δ)) (hband : t_stop + 14 = L)
    (t m : ℕ) (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    ∃ streaks : List QStreakRec,
      IsValidQStreaks L q₀ K_eff Δ streaks ∧
      (∀ s ∈ streaks, s.b_top ≤ L - t) ∧
      streaks.length ≤ minLoudQ L q₀ t_stop Δ t m + 1 ∧
      L - t ≤ spanSumQ streaks + 8 * minLoudQ L q₀ t_stop Δ t m + 37 := by
  obtain ⟨streaks, hval, htop, hcase, hcov⟩ :=
    exists_quietQ_streak_decomp_aux L q₀ t_stop K_eff Δ hq h3 hΔ (by omega) t m hKt hle hmt
  have hta_lo : t ≤ tAnchor t_stop t m := by unfold tAnchor; split_ifs <;> omega
  have hta_hi : tAnchor t_stop t m ≤ t + 2 := by
    unfold tAnchor; have := forcedOnes_le_two t m; split_ifs <;> omega
  refine ⟨streaks, hval, fun s hs => (htop s hs).trans (by omega), ?_, ?_⟩
  · split_ifs at hcase
    · exact hcase.choose_spec.choose_spec.2.2.2.2
    · exact hcase.trans (Nat.le_succ _)
  · by_cases hcond : t + 16 ≤ t_stop ∧ isQuiet7Q (L - (t + forcedOnes t m)) q₀ (m + forcedOnes t m) Δ = true
    · simp only [hcond, and_self, ↓reduceIte] at hcov
      have h1 : tAnchor t_stop t m ≤ t + 2 := hta_hi
      omega
    · simp only [hcond, ↓reduceIte, add_zero] at hcov
      have h1 : tAnchor t_stop t m ≤ t + 2 := hta_hi
      omega

end

end CollatzAnalytic.TwistedModQStreakBase

/- APAF Bioinformatics | TwistedModQStreakBase.lean | Approved | 2026-12-20 -/
