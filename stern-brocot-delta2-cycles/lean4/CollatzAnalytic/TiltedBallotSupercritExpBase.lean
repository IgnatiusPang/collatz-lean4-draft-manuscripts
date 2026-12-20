/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TiltedBallotCriticalOddBase

/-!
# Supercritical Exponential All-Top-`d`-Shell Tilted Ballot Bound (`#611` Base 1C)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual Collatz strict-ballot tree `C_L`:
- **Theorem 1D (`tiltedBallotNu_supercritical_exp_decay`):** For every `0 < α₀ < 1 - α`,
  there exist `θ > 1`, `c > 0`, and `L₀` such that for all `L ≥ L₀` and all `r : ZMod (2^L)`
  with `¬ (2^{⌊α₀ L⌋₊} ∣ r.val)`, `‖tiltedBallotNu L ⌊α₀ L⌋₊ θ r‖ ≤ exp(-c * L)`.
-/

namespace CollatzAnalytic.TiltedBallotSupercritExpBase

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
open CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase
open CollatzAnalytic.TiltedBallotCriticalOddBase

/-! ## 3. Theorem 1D: Supercritical Exponential All-Top-`d`-Shell Vanishing -/

/-- Exact KL-divergence inequality for binomial upper-tail Chernoff bound (`0 < q < p < 1`). -/
private lemma chernoff_kl_neg {q p : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    let u := (q / (1 - q)) / (p / (1 - p))
    let θ := p / (1 - p)
    0 < u ∧ u < 1 ∧
      u ^ (-q) * (1 + θ * u) / (1 + θ) < 1 := by
  dsimp only
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hθ : 0 < p / (1 - p) := div_pos (by linarith) h1p
  set u := (q / (1 - q)) / (p / (1 - p))
  have hu_pos : 0 < u := div_pos (div_pos hq0 h1q) hθ
  have hu_lt1 : u < 1 := by
    rw [div_lt_one hθ, div_lt_div_iff₀ h1q h1p]; nlinarith
  have h1θu : 1 + (p / (1 - p)) * u = 1 / (1 - q) := by
    have hp_ne : p ≠ 0 := by linarith
    dsimp only [u]; field_simp [hp_ne, h1q.ne', h1p.ne']; ring
  have h1θ : 1 + p / (1 - p) = 1 / (1 - p) := by field_simp [h1p.ne']; ring
  have hval_eq : u ^ (-q) * (1 + (p / (1 - p)) * u) / (1 + p / (1 - p)) =
      Real.exp (q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q))) := by
    rw [h1θu, h1θ, Real.exp_add, mul_comm q (Real.log (p / q)),
      mul_comm (1 - q) (Real.log ((1 - p) / (1 - q))), Real.exp_mul, Real.exp_mul,
      Real.exp_log (div_pos (by linarith) hq0), Real.exp_log (div_pos h1p h1q)]
    have hu_eq : u⁻¹ = (p / q) * ((1 - q) / (1 - p)) := by dsimp only [u]; field_simp
    rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le, hu_eq,
      Real.mul_rpow (div_pos (by linarith) hq0).le (div_pos h1q h1p).le]
    have hinv : ((1 - q) / (1 - p)) ^ q * ((1 - p) / (1 - q)) = ((1 - p) / (1 - q)) ^ (1 - q) := by
      have h1 : (1 - q) / (1 - p) = ((1 - p) / (1 - q))⁻¹ := by field_simp
      rw [h1, Real.inv_rpow (div_pos h1p h1q).le,
        Real.rpow_sub (div_pos h1p h1q), Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos (div_pos h1p h1q) q).ne']
    have hdiv : (1 / (1 - q)) / (1 / (1 - p)) = (1 - p) / (1 - q) := by field_simp
    rw [mul_div_assoc, hdiv]
    calc (p / q) ^ q * ((1 - q) / (1 - p)) ^ q * ((1 - p) / (1 - q))
        = (p / q) ^ q * (((1 - q) / (1 - p)) ^ q * ((1 - p) / (1 - q))) := by ring
      _ = (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q) := by rw [hinv]
  refine ⟨hu_pos, hu_lt1, ?_⟩
  rw [hval_eq]
  conv_rhs => rw [← Real.exp_zero]
  refine Real.exp_lt_exp.mpr ?_
  have h1 := Real.log_lt_sub_one_of_pos (div_pos (by linarith : 0 < p) hq0)
    (by intro heq; rw [div_eq_one_iff_eq hq0.ne'] at heq; linarith)
  have h2 := Real.log_le_sub_one_of_pos (div_pos h1p h1q)
  have hsum : q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) = 0 := by
    field_simp [hq0.ne', h1q.ne']; ring
  have h1' : q * Real.log (p / q) < q * (p / q - 1) := mul_lt_mul_of_pos_left h1 hq0
  have h2' : (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ (1 - q) * ((1 - p) / (1 - q) - 1) :=
    mul_le_mul_of_nonneg_left h2 h1q.le
  calc q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q))
      < q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) := add_lt_add_of_lt_of_le h1' h2'
    _ = 0 := hsum

private lemma ballotCount_eq_two_pow_of_ge_ballotMinM {n mm d L : ℕ}
    (hL : n + d = L) (hm : ballotMinM L ≤ mm) : ballotCount n mm d = 2 ^ d := by
  have hbfull : ballotFinset n mm d = Finset.univ := by
    ext s; simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j
    have h1 : 2 ^ (n + (j.val + 1)) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ L < 3 ^ ballotMinM L := two_pow_lt_three_pow_ballotMinM L
    have h3 : 3 ^ ballotMinM L ≤ 3 ^ (mm + onesTotal (j.val + 1) (extWord d s)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  unfold ballotCount; rw [hbfull]; simp

private lemma poly_sq_le_exp_half {s : ℝ} {L : ℕ} (hs : 0 < s)
    (hL16 : 16 ≤ L) (hL_big : 96 / s ^ 3 ≤ (L : ℝ)) :
    ((L : ℝ) + 1) ^ 2 ≤ Real.exp (s / 2 * (L : ℝ)) := by
  set t : ℝ := s / 2 * (L : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hexp3 : t ^ 3 / 6 ≤ Real.exp t := by
    have h1 := Real.sum_le_exp_of_nonneg ht_nn 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h1
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3] at h1; push_cast at h1; linarith [ht_nn, sq_nonneg t]
  have hcb : (96 : ℝ) ≤ s ^ 3 * (L : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hL_big (by positivity : 0 ≤ s ^ 3)
    field_simp [(by positivity : s ^ 3 ≠ 0)] at h; linarith
  have hL1_sq : ((L : ℝ) + 1) ^ 2 ≤ 2 * (L : ℝ) ^ 2 := by
    have h16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
    nlinarith
  have h_bd : 2 * (L : ℝ) ^ 2 ≤ t ^ 3 / 6 := by
    dsimp only [t]
    have hrew : (s / 2 * (L : ℝ)) ^ 3 / 6 = (s ^ 3 * (L : ℝ)) * (L : ℝ) ^ 2 / 48 := by ring
    have hmul : (96 : ℝ) * (L : ℝ) ^ 2 ≤ (s ^ 3 * (L : ℝ)) * (L : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    rw [hrew]; linarith
  linarith

/-- **Theorem 1D (`0` Axioms):** Supercritical exponential decay across `100%` of top `⌊α₀ L⌋₊` dyadic shells. -/
theorem tiltedBallotNu_supercritical_exp_decay {α₀ : ℝ}
    (hα0_pos : 0 < α₀) (hα0_lt : α₀ < 1 - alphaCollatz) :
    ∃ θ : ℝ, 1 < θ ∧ ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 4 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ZMod (2 ^ L), ¬ (2 ^ ⌊α₀ * (L : ℝ)⌋₊ ∣ r.val) →
        ‖tiltedBallotNu L ⌊α₀ * (L : ℝ)⌋₊ θ r‖ ≤ Real.exp (-c * (L : ℝ)) := by
  set α := alphaCollatz
  set β := 1 - α₀
  have hβ_gt : α < β := by dsimp only [β, α]; linarith
  have hβ_pos : 0 < β := lt_trans alphaCollatz_pos hβ_gt
  set q₀ := α / β
  have hq0_pos : 0 < q₀ := div_pos alphaCollatz_pos hβ_pos
  have hq0_lt1 : q₀ < 1 := (div_lt_one hβ_pos).mpr hβ_gt
  -- Pick q_mid slightly above q₀ and p strictly above q_mid so even with rounding m0/n ≤ q_mid.
  set q_mid := q₀ + (1 - q₀) / 3
  set p := q₀ + 2 * (1 - q₀) / 3
  have hq_mid_lt_p : q_mid < p := by dsimp only [q_mid, p]; linarith
  have hp_lt1 : p < 1 := by dsimp only [p]; linarith
  have hq_mid_pos : 0 < q_mid := by dsimp only [q_mid]; linarith
  have hq_mid_gt : q₀ < q_mid := by dsimp only [q_mid]; linarith
  set θ := p / (1 - p)
  have hθ_gt1 : 1 < θ := by
    dsimp only [θ]; rw [one_lt_div (by linarith)]
    have hq0_hi : (3 : ℝ) / 5 < q₀ := by
      calc (3 : ℝ) / 5 < α := three_fifths_lt_alphaCollatz
        _ = α / 1 := (div_one α).symm
        _ < α / β := div_lt_div_of_pos_left alphaCollatz_pos hβ_pos (by dsimp only [β]; linarith)
    dsimp only [p]; linarith
  have ⟨hu_pos, hu_lt1, hbase_lt1⟩ := chernoff_kl_neg hq_mid_pos hq_mid_lt_p hp_lt1
  set u := (q_mid / (1 - q_mid)) / (p / (1 - p))
  set ρ := u ^ (-q_mid) * (1 + θ * u) / (1 + θ)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  set c_kl := -Real.log ρ
  have hc_kl_pos : 0 < c_kl := by dsimp only [c_kl]; linarith [Real.log_neg hρ_pos hbase_lt1]
  set c := c_kl * β / 4
  have hc_pos : 0 < c := by positivity
  -- Choose L₀ large enough that m0L ≤ q_mid * n, α₀ * L ≥ 4, and (n+1)^2 * exp(-c_kl * n) ≤ exp(-c * L).
  set L₁ := Nat.ceil (4 / ((q_mid - q₀) * β)) + 16
  set L₂ := Nat.ceil (96 / (c_kl * β) ^ 3) + 16
  set L₃ := Nat.ceil (4 / α₀) + 16
  set L₀ := max (max L₁ L₂) L₃
  refine ⟨θ, hθ_gt1, c, hc_pos, L₀, by omega, fun L hL r hr => ?_⟩
  set d := ⌊α₀ * (L : ℝ)⌋₊
  have hd_le_L : d ≤ L := by
    have : (d : ℝ) ≤ (L : ℝ) := (Nat.floor_le (by positivity)).trans (by nlinarith [alphaCollatz_pos])
    exact_mod_cast this
  set n := L - d
  have hn_ge_β : β * (L : ℝ) ≤ (n : ℝ) := by
    have hd_r : (d : ℝ) ≤ α₀ * (L : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_sub hd_le_L]; dsimp only [β]; linarith
  have hn_le_L : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L d
  have hn_pos : 1 ≤ n := by
    have : (1 : ℝ) ≤ β * (L : ℝ) := by
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
      have : (1 : ℝ) / 3 < β := by dsimp only [β]; linarith [alphaCollatz_lt_two_thirds, one_sub_alphaCollatz_lt_two_fifths]
      nlinarith
    exact_mod_cast (this.trans hn_ge_β)
  have hm0_le_qmid : (ballotMinM L : ℝ) ≤ q_mid * (n : ℝ) := by
    have hm0_hi : (ballotMinM L : ℝ) ≤ α * (L : ℝ) + 1 := by
      have hp1 := ballotMinM_pos L
      have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt L (ballotMinM L - 1)).not.mp
        (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow L))
      rw [Nat.cast_sub hp1, Nat.cast_one] at hnlt; linarith
    have hL_big : 4 / ((q_mid - q₀) * β) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / ((q_mid - q₀) * β)) ≤ L))
    have h1 : (4 : ℝ) ≤ (q_mid - q₀) * β * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_big (by positivity : 0 ≤ (q_mid - q₀) * β)
      field_simp [(by positivity : (q_mid - q₀) * β ≠ 0)] at this; linarith
    have hq0_eq : q₀ * β = α := div_mul_cancel₀ α hβ_pos.ne'
    have h2 : α * (L : ℝ) + 1 ≤ q_mid * (β * (L : ℝ)) := by nlinarith [hq0_eq]
    exact hm0_hi.trans (h2.trans (mul_le_mul_of_nonneg_left hn_ge_β hq_mid_pos.le))
  refine (norm_tiltedBallotNu_le_badPrefixRatio hd_le_L (by linarith) hr).trans ?_
  -- Numerator ≤ 2^d * (1 + θ)^n * ρ^n via Chernoff tilt u.
  have hnum_bd : tiltedBadPrefixWeight L d θ ≤ (2 : ℝ) ^ d * (1 + θ) ^ n * ρ ^ n := by
    rw [tiltedBadPrefixWeight_eq_sum_prefix hd_le_L θ]
    have hsub : ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w < ballotMinM L),
          (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w ≤
        (2 : ℝ) ^ d * ∑ m ∈ Finset.range (n + 1),
          (if (m : ℝ) ≤ q_mid * (n : ℝ) then (Nat.choose n m : ℝ) * θ ^ m else 0) := by
      rw [Finset.mul_sum]
      calc ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w < ballotMinM L),
              (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w
          ≤ ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w < ballotMinM L),
              (2 : ℝ) ^ d * θ ^ finOnes n u_w :=
            Finset.sum_le_sum fun u_w _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast ballotCount_le_two_pow n (finOnes n u_w) d) (by positivity)
        _ ≤ ∑ u_w ∈ (Finset.univ : Finset (Fin n → Bool)),
              if (finOnes n u_w : ℝ) ≤ q_mid * (n : ℝ) then (2 : ℝ) ^ d * θ ^ finOnes n u_w else 0 := by
            have heq_f : ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w < ballotMinM L),
                  (2 : ℝ) ^ d * θ ^ finOnes n u_w =
                ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w < ballotMinM L),
                  if (finOnes n u_w : ℝ) ≤ q_mid * (n : ℝ) then (2 : ℝ) ^ d * θ ^ finOnes n u_w else 0 :=
              Finset.sum_congr rfl fun u_w hu_w => by
                have hlt : finOnes n u_w < ballotMinM L := (Finset.mem_filter.mp hu_w).2
                have hle : (finOnes n u_w : ℝ) ≤ q_mid * (n : ℝ) :=
                  (Nat.cast_le (α := ℝ).mpr hlt.le).trans hm0_le_qmid
                simp only [hle, ↓reduceIte]
            rw [heq_f]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => by split_ifs <;> positivity)
        _ = ∑ m ∈ Finset.range (n + 1),
              (if (m : ℝ) ≤ q_mid * (n : ℝ) then (2 : ℝ) ^ d * ((Nat.choose n m : ℝ) * θ ^ m) else 0) := by
            -- Group by finOnes n u_w = m.
            have hpart : ∀ (f : ℕ → ℝ),
                ∑ u_w ∈ (Finset.univ : Finset (Fin n → Bool)), f (finOnes n u_w) =
                ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * f m := fun f => by
              have hbi : (Finset.univ : Finset (Fin n → Bool)) = (Finset.range (n + 1)).biUnion
                  (fun m => Finset.univ.filter (fun w => finOnes n w = m)) := by
                ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
                  Finset.mem_filter, true_and, true_iff]
                refine ⟨finOnes n w, ?_, rfl⟩
                exact Nat.lt_succ_of_le (by
                  have hgen : ∀ j : ℕ, onesTotal j (extWord n w) ≤ j := fun j => by
                    induction j with
                    | zero => simp [onesTotal]
                    | succ j ih => rw [onesTotal_succ]; split_ifs <;> omega
                  exact hgen n)
              rw [hbi, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun m _ => ?_
                have hcon : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun w => finOnes n w = m),
                    f (finOnes n w) = f m := fun w hw => by rw [(Finset.mem_filter.mp hw).2]
                rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
                  card_fin_ones_eq_choose n m]
              · intro a _ b _ hne
                exact Finset.disjoint_left.mpr fun w h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hpart (fun m => if (m : ℝ) ≤ q_mid * (n : ℝ) then (2 : ℝ) ^ d * θ ^ m else 0)]
            refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> ring
        _ = ∑ m ∈ Finset.range (n + 1),
              (2 : ℝ) ^ d * (if (m : ℝ) ≤ q_mid * (n : ℝ) then (Nat.choose n m : ℝ) * θ ^ m else 0) :=
            Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have hch : ∑ m ∈ Finset.range (n + 1),
          (if (m : ℝ) ≤ q_mid * (n : ℝ) then (Nat.choose n m : ℝ) * θ ^ m else 0) ≤
        u ^ (-(q_mid * (n : ℝ))) * (1 + θ * u) ^ n := by
      have hterm : ∀ m ∈ Finset.range (n + 1),
          (if (m : ℝ) ≤ q_mid * (n : ℝ) then (Nat.choose n m : ℝ) * θ ^ m else 0) ≤
          u ^ (-(q_mid * (n : ℝ))) * ((θ * u) ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)) := by
        intro m _
        by_cases hm : (m : ℝ) ≤ q_mid * (n : ℝ)
        · simp only [hm, ↓reduceIte, one_pow, mul_one, mul_pow]
          have hpow : 1 ≤ u ^ (-(q_mid * (n : ℝ))) * u ^ m := by
            rw [← Real.rpow_natCast u m, ← Real.rpow_add hu_pos]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_lt1.le (by linarith)
          have hnn : 0 ≤ (Nat.choose n m : ℝ) * θ ^ m := by positivity
          calc (Nat.choose n m : ℝ) * θ ^ m = 1 * ((Nat.choose n m : ℝ) * θ ^ m) := (one_mul _).symm
            _ ≤ (u ^ (-(q_mid * (n : ℝ))) * u ^ m) * ((Nat.choose n m : ℝ) * θ ^ m) :=
                mul_le_mul_of_nonneg_right hpow hnn
            _ = u ^ (-(q_mid * (n : ℝ))) * (θ ^ m * u ^ m * (Nat.choose n m : ℝ)) := by ring
        · simp only [hm, ↓reduceIte]; positivity
      calc _ ≤ ∑ m ∈ Finset.range (n + 1),
                u ^ (-(q_mid * (n : ℝ))) * ((θ * u) ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = u ^ (-(q_mid * (n : ℝ))) * ∑ m ∈ Finset.range (n + 1),
              (θ * u) ^ m * (1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = u ^ (-(q_mid * (n : ℝ))) * (1 + θ * u) ^ n := by
            congr 1; rw [add_comm 1 (θ * u), add_pow]
    have hρ_pow : u ^ (-(q_mid * (n : ℝ))) * (1 + θ * u) ^ n = (1 + θ) ^ n * ρ ^ n := by
      dsimp only [ρ]; rw [div_pow, mul_pow]
      have h1 : (u ^ (-q_mid)) ^ n = u ^ (-(q_mid * (n : ℝ))) := by
        rw [← Real.rpow_natCast (u ^ (-q_mid)) n, ← Real.rpow_mul hu_pos.le]; congr 1; ring
      rw [h1]; field_simp [(by positivity : (1 + θ) ^ n ≠ 0)]
    calc _ ≤ (2 : ℝ) ^ d * (u ^ (-(q_mid * (n : ℝ))) * (1 + θ * u) ^ n) :=
            hsub.trans (mul_le_mul_of_nonneg_left hch (by positivity))
      _ = (2 : ℝ) ^ d * (1 + θ) ^ n * ρ ^ n := by rw [hρ_pow]; ring
  -- Denominator ≥ 2^d * (1 + θ)^n / ((n + 1) * n) via single mode m_mode = binMode p n!
  have hden_bd : (2 : ℝ) ^ d * (1 + θ) ^ n / (((n : ℝ) + 1) * (n : ℝ)) ≤ tiltedTotalWeight L d θ := by
    set mm := binMode p n
    have hmm_ge_m0 : ballotMinM L ≤ mm := by
      have h1 : p * ((n : ℝ) + 1) - 1 < (mm : ℝ) := by
        have := Nat.lt_floor_add_one (p * ((n : ℝ) + 1)); dsimp only [mm, binMode]; linarith
      have h2 : q_mid * (n : ℝ) + 1 ≤ p * ((n : ℝ) + 1) := by
        have hL_big : 4 / ((q_mid - q₀) * β) ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / ((q_mid - q₀) * β)) ≤ L))
        have hgap : (1 : ℝ) / 3 * (1 - q₀) * β * (L : ℝ) ≥ 4 / 3 := by
          have hsub_q : q_mid - q₀ = (1 - q₀) / 3 := by dsimp only [q_mid]; ring
          have hmul := mul_le_mul_of_nonneg_left hL_big (by positivity : 0 ≤ (q_mid - q₀) * β)
          have hpos_qb : (q_mid - q₀) * β ≠ 0 := by positivity
          have h4 : (4 : ℝ) ≤ (q_mid - q₀) * β * (L : ℝ) := by
            have := hmul; field_simp [hpos_qb] at this; linarith
          rw [hsub_q] at h4; linarith
        have hpd : p - q_mid = (1 - q₀) / 3 := by dsimp only [p, q_mid]; ring
        have h1q0 : 0 < 1 - q₀ := by linarith
        have hpm : (p - q_mid) * (n : ℝ) ≥ 1 := by
          nlinarith [hn_ge_β, hgap, hpd, h1q0, hβ_pos]
        nlinarith [show (0 : ℝ) < p by linarith]
      have : (ballotMinM L : ℝ) < (mm : ℝ) := by linarith
      exact_mod_cast this.le
    have hmm_le_n : mm ≤ n := by
      have h1 : (mm : ℝ) ≤ p * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
      have h2 : p * ((n : ℝ) + 1) < (n : ℝ) + 1 := by nlinarith [hp_lt1, (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
      have hlt : mm < n + 1 := by exact_mod_cast lt_of_le_of_lt h1 h2
      omega
    have hbal_mm : 2 ^ n < 3 ^ mm :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le L d))
        (lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM L) (Nat.pow_le_pow_right (by decide) hmm_ge_m0))
    have hpig : 1 / ((n : ℝ) + 1) ≤ pBin p n mm := by
      have hsum1 := sum_pBin_eq_one p n
      have hle : ∑ k ∈ Finset.range (n + 1), pBin p n k ≤ ((n : ℝ) + 1) * pBin p n mm := by
        calc _ ≤ ∑ _k ∈ Finset.range (n + 1), pBin p n mm :=
                Finset.sum_le_sum fun k _ => pBin_le_binMode (by linarith) hp_lt1 n k
          _ = ((n + 1 : ℕ) : ℝ) * pBin p n mm := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          _ = ((n : ℝ) + 1) * pBin p n mm := by push_cast; ring
      rw [div_le_iff₀ (by positivity)]; linarith
    have hran : Nat.choose n mm ≤ n * ballotPrefixCount n mm := by
      simpa using cycle_lemma_ballotPrefixCount_lower (n := n) (m := mm) (J := 1) hn_pos hbal_mm
        (by
          have : (1 - alphaCollatz) ≤ (ballotMinM L : ℝ) - alphaCollatz * (n : ℝ) := by
            have := two_pow_lt_three_pow_iff_alpha_mul_lt L (ballotMinM L) |>.mp (two_pow_lt_three_pow_ballotMinM L)
            have hL_ge_n : (n : ℝ) + (d : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : n + d = L)
            have hsub : (d : ℝ) = (L : ℝ) - (n : ℝ) := by linarith
            -- Since d ≥ 1 (or L large enough that α₀ L ≥ 2), α * d ≥ 2 * α > 1 - α!
            have hd_ge2 : (2 : ℝ) ≤ α * (d : ℝ) := by
              have hL3 : 4 / α₀ ≤ (L : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / α₀) ≤ L))
              have h4 : (4 : ℝ) ≤ α₀ * (L : ℝ) := by
                have := mul_le_mul_of_nonneg_left hL3 hα0_pos.le
                field_simp [hα0_pos.ne'] at this; linarith only [this]
              have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by
                have hfl : α₀ * (L : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one (α₀ * (L : ℝ))
                linarith only [h4, hfl]
              have hα_lb : (3 : ℝ) / 5 < α := three_fifths_lt_alphaCollatz
              have hd_gt : (9 : ℝ) / 5 < α * (d : ℝ) := by nlinarith only [hα_lb, hd_ge3]
              have h4_le : (4 : ℝ) ≤ (d : ℝ) := by
                have : 4 ≤ d := Nat.le_floor h4
                exact_mod_cast this
              nlinarith only [hα_lb, h4_le]
            have hα_pos : 0 < α := alphaCollatz_pos
            have hm_gt : α * (L : ℝ) < (ballotMinM L : ℝ) := this
            nlinarith only [hm_gt, hsub, hd_ge2, hα_pos]
          have hm_le_mm : (ballotMinM L : ℝ) ≤ (mm : ℝ) := by exact_mod_cast hmm_ge_m0
          rw [Nat.cast_one, one_mul]
          linarith only [this, hm_le_mm])
    have hslice_le : ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w = mm),
          (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w ≤
        ∑ u_w ∈ ballotFinset 0 0 n, (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hfull_ext : ∀ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w = mm),
        (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w = (2 : ℝ) ^ d * θ ^ mm := by
      intro u_w hu_w
      have hm_eq := (Finset.mem_filter.mp hu_w).2
      rw [hm_eq, ballotCount_eq_two_pow_of_ge_ballotMinM (by omega : n + d = L) hmm_ge_m0]
      push_cast; rfl
    have hchoose_eq : (Nat.choose n mm : ℝ) * θ ^ mm = (1 + θ) ^ n * pBin p n mm := by
      have h1 := tilted_slice_eq_pBin p (by linarith) hp_lt1 n mm hmm_le_n
      have h2 : (1 + θ) * (1 - p) = 1 := by dsimp only [θ]; field_simp [(by linarith : 1 - p ≠ 0)]; ring
      calc (Nat.choose n mm : ℝ) * θ ^ mm
          = (1 + θ) ^ n * ((Nat.choose n mm : ℝ) * θ ^ mm * (1 - p) ^ n) := by
              rw [show (1 + θ) ^ n * ((Nat.choose n mm : ℝ) * θ ^ mm * (1 - p) ^ n) =
                  ((1 + θ) * (1 - p)) ^ n * ((Nat.choose n mm : ℝ) * θ ^ mm) by rw [mul_pow]; ring, h2, one_pow, one_mul]
        _ = (1 + θ) ^ n * pBin p n mm := by rw [h1]
    calc (2 : ℝ) ^ d * (1 + θ) ^ n / (((n : ℝ) + 1) * (n : ℝ))
        = (2 : ℝ) ^ d * ((1 + θ) ^ n * (1 / ((n : ℝ) + 1))) / (n : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn_ne, hn1_ne]
      _ ≤ (2 : ℝ) ^ d * ((1 + θ) ^ n * pBin p n mm) / (n : ℝ) := by
          have h1θ_nn : 0 ≤ (1 + θ) ^ n := by positivity
          have h2d_nn : 0 ≤ (2 : ℝ) ^ d := by positivity
          have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpig h1θ_nn) h2d_nn) hn_nn
      _ = (2 : ℝ) ^ d * ((Nat.choose n mm : ℝ) / (n : ℝ)) * θ ^ mm := by rw [← hchoose_eq]; ring
      _ ≤ (2 : ℝ) ^ d * (ballotPrefixCount n mm : ℝ) * θ ^ mm := by
          have : (Nat.choose n mm : ℝ) / (n : ℝ) ≤ (ballotPrefixCount n mm : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith [hran])
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
      _ = ∑ u_w ∈ (ballotFinset 0 0 n).filter (fun u_w => finOnes n u_w = mm),
            (ballotCount n (finOnes n u_w) d : ℝ) * θ ^ finOnes n u_w := by
          rw [Finset.sum_congr rfl hfull_ext, Finset.sum_const, nsmul_eq_mul, ballotPrefixCount]; ring
      _ ≤ tiltedTotalWeight L d θ := by
          rw [tiltedTotalWeight_eq_sum_prefix hd_le_L θ]; exact hslice_le
  -- Combine numerator / denominator: 2^d * (1+θ)^n cancels identically!
  have hρ_exp : ρ ^ n = Real.exp (-c_kl * (n : ℝ)) := by
    rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]; congr 1; dsimp only [c_kl]; ring
  calc tiltedBadPrefixWeight L d θ / tiltedTotalWeight L d θ
      ≤ ((2 : ℝ) ^ d * (1 + θ) ^ n * ρ ^ n) / ((2 : ℝ) ^ d * (1 + θ) ^ n / (((n : ℝ) + 1) * (n : ℝ))) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) hden_bd
    _ = ((n : ℝ) + 1) * (n : ℝ) * Real.exp (-c_kl * (n : ℝ)) := by
        rw [hρ_exp]; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0), (by positivity : (1 + θ) ^ n ≠ 0)]
    _ ≤ Real.exp (-c * (L : ℝ)) := by
        have hsq_le : ((n : ℝ) + 1) * (n : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith only [hn_le_L, hnn]
        have hrate : -c_kl * (n : ℝ) ≤ -c_kl * β * (L : ℝ) := by
          nlinarith only [hc_kl_pos, hn_ge_β]
        have hpoly : ((L : ℝ) + 1) ^ 2 ≤ Real.exp (c_kl * β / 2 * (L : ℝ)) := by
          have hL2_le : L₂ ≤ L := (le_max_right L₁ L₂).trans ((le_max_left (max L₁ L₂) L₃).trans hL)
          have hceil_le : Nat.ceil (96 / (c_kl * β) ^ 3) ≤ L :=
            (Nat.le_add_right _ 16).trans hL2_le
          have hL_big : 96 / (c_kl * β) ^ 3 ≤ (L : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hceil_le)
          have hL16 : 16 ≤ L := (Nat.le_add_left 16 _).trans hL2_le
          exact poly_sq_le_exp_half (mul_pos hc_kl_pos hβ_pos) hL16 hL_big
        calc ((n : ℝ) + 1) * (n : ℝ) * Real.exp (-c_kl * (n : ℝ))
            ≤ ((L : ℝ) + 1) ^ 2 * Real.exp (-c_kl * β * (L : ℝ)) :=
              mul_le_mul hsq_le (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le (by positivity)
          _ ≤ Real.exp (c_kl * β / 2 * (L : ℝ)) * Real.exp (-c_kl * β * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
          _ = Real.exp (-(c_kl * β / 2) * (L : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-c * (L : ℝ)) := Real.exp_le_exp.mpr (by
              have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
              have hc_def : c = c_kl * β / 4 := rfl
              have hpos_r : 0 ≤ c_kl * β * (L : ℝ) :=
                mul_nonneg (mul_nonneg hc_kl_pos.le hβ_pos.le) hLnn
              rw [hc_def]; linarith only [hpos_r])

end

end CollatzAnalytic.TiltedBallotSupercritExpBase

/- APAF Bioinformatics | TiltedBallotSupercritExpBase.lean | Approved | 2026-12-20 -/
