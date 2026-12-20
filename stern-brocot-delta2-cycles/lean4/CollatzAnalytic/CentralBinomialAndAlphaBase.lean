/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.BallotShellParsevalBase

/-!
# Collatz Critical Slope & Stirling-Free Central Binomial Bounds (`#610` Base 2A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero Stirling):
1. Rational enclosure of `alphaCollatz := Real.log 2 / Real.log 3 ∈ (3/5, 2/3)` and equivalence
   `2^t < 3^m ↔ alphaCollatz * t < m`.
2. Stirling-free two-sided central binomial bounds on `pBin p n k`:
   - `sum_pBin_eq_one`, `pBin_step_eq`, `pBin_le_binMode`.
   - `pBin_le_const_div_sqrt`: `pBin p n k ≤ 32 / √(n + 1)` (`1/4 ≤ p ≤ 3/4`).
   - `pBin_variance_eq`: `∑_k pBin p n k * (k - p n)^2 = p (1 - p) n`.
   - `pBin_ballotMinM_ge_const_div_sqrt`: `1 / (24 √(L + 1)) ≤ pBin alphaCollatz L (ballotMinM L)` (`L ≥ 2`).
-/

namespace CollatzAnalytic.CentralBinomialAndAlphaBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotShellParsevalBase

/-! ## 1. `alphaCollatz = log 2 / log 3` & Elementary Rational Enclosure -/

/-- Exact Collatz ballot critical slope `α = log 2 / log 3`. -/
def alphaCollatz : ℝ := Real.log 2 / Real.log 3

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma three_fifths_lt_alphaCollatz : (3 : ℝ) / 5 < alphaCollatz := by
  unfold alphaCollatz
  rw [lt_div_iff₀ log_three_pos]
  have h : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

lemma alphaCollatz_lt_two_thirds : alphaCollatz < (2 : ℝ) / 3 := by
  unfold alphaCollatz
  rw [div_lt_iff₀ log_three_pos]
  have h : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

lemma alphaCollatz_pos : 0 < alphaCollatz := by linarith [three_fifths_lt_alphaCollatz]
lemma alphaCollatz_lt_one : alphaCollatz < 1 := by linarith [alphaCollatz_lt_two_thirds]

lemma one_third_lt_one_sub_alphaCollatz : (1 : ℝ) / 3 < 1 - alphaCollatz := by
  linarith [alphaCollatz_lt_two_thirds]

lemma one_sub_alphaCollatz_lt_two_fifths : 1 - alphaCollatz < (2 : ℝ) / 5 := by
  linarith [three_fifths_lt_alphaCollatz]

lemma one_sub_alpha_div_alpha_lt_two_thirds : (1 - alphaCollatz) / alphaCollatz < (2 : ℝ) / 3 := by
  rw [div_lt_iff₀ alphaCollatz_pos]
  linarith [three_fifths_lt_alphaCollatz]

lemma two_pow_lt_three_pow_iff_alpha_mul_lt (t m : ℕ) :
    2 ^ t < 3 ^ m ↔ alphaCollatz * (t : ℝ) < (m : ℝ) := by
  unfold alphaCollatz
  rw [div_mul_eq_mul_div, div_lt_iff₀ log_three_pos]
  have h2 : (t : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ t) := (Real.log_pow 2 t).symm
  have h3 : (m : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ m) := (Real.log_pow 3 m).symm
  rw [mul_comm (Real.log 2) (t : ℝ), h2, h3, Real.log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-! ## 2. Stirling-Free Two-Sided Central Binomial Bounds -/

/-- Binomial probability mass `p^k (1 - p)^(n - k) C(n, k)`. -/
def pBin (p : ℝ) (n k : ℕ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ)

lemma pBin_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) : 0 ≤ pBin p n k := by
  unfold pBin
  exact mul_nonneg (mul_nonneg (pow_nonneg hp0 k) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)

lemma sum_pBin_eq_one (p : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), pBin p n k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ => by unfold pBin; rfl).trans h.symm

lemma pBin_step_eq (p : ℝ) {n k : ℕ} (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) * (1 - p) * pBin p n (k + 1) =
      ((n - k : ℕ) : ℝ) * p * pBin p n k := by
  unfold pBin
  have hch_nat : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
    have h1 := Nat.choose_succ_right_eq n k
    linarith
  have hch : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hch_nat
  have hq : n - k = (n - (k + 1)) + 1 := by omega
  calc ((k + 1 : ℕ) : ℝ) * (1 - p) * (p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℝ))
      = p ^ (k + 1) * (1 - p) ^ ((n - (k + 1)) + 1) * (((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) := by
          rw [pow_succ]; ring
    _ = p ^ (k + 1) * (1 - p) ^ (n - k) * (((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ)) := by
          rw [← hq, hch]
    _ = ((n - k : ℕ) : ℝ) * p * (p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ)) := by
          rw [pow_succ]; ring

/-- Binomial mode index `⌊p (n + 1)⌋₊`. -/
def binMode (p : ℝ) (n : ℕ) : ℕ := ⌊p * ((n : ℝ) + 1)⌋₊

lemma pBin_le_binMode {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    pBin p n k ≤ pBin p n (binMode p n) := by
  set km := binMode p n
  have hkm_le : km ≤ n := by
    have h1 : (km : ℝ) ≤ p * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
    have h2 : p * ((n : ℝ) + 1) < (n : ℝ) + 1 := by
      nlinarith only [hp1, (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
    have hlt : km < n + 1 := by exact_mod_cast lt_of_le_of_lt h1 h2
    omega
  have hinc : ∀ j : ℕ, j < km → pBin p n j ≤ pBin p n (j + 1) := by
    intro j hj
    have hjn : j < n := by omega
    have hstep := pBin_step_eq p hjn
    have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hcmp : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ p * ((n : ℝ) + 1) :=
        (Nat.cast_le (α := ℝ).mpr (show j + 1 ≤ km by omega)).trans (Nat.floor_le (by positivity))
      have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      rw [hsub]; push_cast at hj1_le ⊢; linarith
    have hnn := pBin_nonneg hp0.le hp1.le n j
    nlinarith only [hstep, hcmp, hden_pos, hnn]
  have hdec : ∀ j : ℕ, km ≤ j → j < n → pBin p n (j + 1) ≤ pBin p n j := by
    intro j hlo hhi
    have hstep := pBin_step_eq p hhi
    have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hcmp : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      have hfl : p * ((n : ℝ) + 1) < ((j + 1 : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one (p * ((n : ℝ) + 1))
        have hkj : (km : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
        dsimp only [km, binMode] at hkj; push_cast; linarith
      have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hhi.le
      rw [hsub]; push_cast at hfl ⊢; linarith
    have hnn := pBin_nonneg hp0.le hp1.le n (j + 1)
    have hnn_j := pBin_nonneg hp0.le hp1.le n j
    nlinarith only [hstep, hcmp, hden_pos, hnn, hnn_j]
  by_cases hkn : k ≤ n
  · by_cases hle : k ≤ km
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      have hup : ∀ r : ℕ, k + r ≤ km → pBin p n k ≤ pBin p n (k + r) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
            intro hr
            exact (ih (by omega)).trans (hinc (k + r) (by omega))
      exact hup d (by omega)
    · push Not at hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle.le
      rw [hd]
      have hdn : ∀ r : ℕ, km + r ≤ n → pBin p n (km + r) ≤ pBin p n km := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
            intro hr
            exact (hdec (km + r) (by omega) (by omega)).trans (ih (by omega))
      exact hdn d (by omega)
  · push Not at hkn
    unfold pBin; rw [Nat.choose_eq_zero_of_lt hkn]; simp only [Nat.cast_zero, mul_zero]
    exact pBin_nonneg hp0.le hp1.le n km

/-- **Stirling-Free Binomial Upper Bound (`0` Axioms):**
For `1/4 ≤ p ≤ 3/4` and all `n, k : ℕ`, `pBin p n k ≤ 32 / √(n + 1)`. -/
theorem pBin_le_const_div_sqrt {p : ℝ} (hp0 : (1 : ℝ) / 4 ≤ p) (hp1 : p ≤ (3 : ℝ) / 4)
    (n k : ℕ) : pBin p n k ≤ 32 / Real.sqrt ((n : ℝ) + 1) := by
  have hp_pos : 0 < p := by linarith
  have hp_lt1 : p < 1 := by linarith
  refine (pBin_le_binMode hp_pos hp_lt1 n k).trans ?_
  by_cases hn : n < 256
  · have hle1 : pBin p n (binMode p n) ≤ 1 := by
      have hkm_le : binMode p n ≤ n := by
        have h1 : (binMode p n : ℝ) ≤ p * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
        have h2 : p * ((n : ℝ) + 1) < (n : ℝ) + 1 := by
          nlinarith only [hp_lt1, (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
        have hlt : binMode p n < n + 1 := by exact_mod_cast lt_of_le_of_lt h1 h2
        omega
      calc pBin p n (binMode p n)
          ≤ ∑ j ∈ Finset.range (n + 1), pBin p n j :=
            Finset.single_le_sum (fun j _ => pBin_nonneg hp_pos.le hp_lt1.le n j)
              (Finset.mem_range.mpr (by omega))
        _ = 1 := sum_pBin_eq_one p n
    have hsq : Real.sqrt ((n : ℝ) + 1) ≤ 32 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : (n : ℝ) + 1 ≤ 256 := by exact_mod_cast (by omega : n + 1 ≤ 256)
      linarith
    exact hle1.trans (by rw [le_div_iff₀ (by positivity)]; linarith)
  · push Not at hn
    set km : ℕ := binMode p n
    set s : ℕ := Nat.sqrt n / 16
    have hsn_ge : 16 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hs1 : 1 ≤ s := by dsimp only [s]; omega
    have h16s_le : 16 * s ≤ Nat.sqrt n := Nat.mul_div_le (Nat.sqrt n) 16
    have h16s_gt : Nat.sqrt n < 16 * (s + 1) := by
      have := Nat.div_add_mod (Nat.sqrt n) 16
      have := Nat.mod_lt (Nat.sqrt n) (by decide : 0 < 16); omega
    have h256s2 : 256 * s ^ 2 ≤ n := by
      have h1 : (16 * s) ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h16s_le 2
      have h2 : (Nat.sqrt n) ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
      nlinarith only [h1, h2]
    have hkm_lo : p * ((n : ℝ) + 1) - 1 < (km : ℝ) := by
      have h1 := Nat.lt_floor_add_one (p * ((n : ℝ) + 1))
      dsimp only [km, binMode]; linarith
    have hkm_hi : (km : ℝ) ≤ p * ((n : ℝ) + 1) := Nat.floor_le (by positivity)
    have hks_le : km + s ≤ n := by
      have hnr : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsr : (s : ℝ) ≤ (n : ℝ) / 64 := by
        have : (256 : ℝ) * (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h256s2
        have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        nlinarith only [this, h1]
      have hreal : (km : ℝ) + (s : ℝ) ≤ (n : ℝ) := by nlinarith only [hkm_hi, hp1, hnr, hsr]
      exact_mod_cast hreal
    have hstep_lb : ∀ j : ℕ, j ≤ s →
        (1 - 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ)) * pBin p n km ≤ pBin p n (km + j) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
          have hih := ih (by omega)
          have hjn : km + j < n := by omega
          have hst := pBin_step_eq p hjn
          have hden_pos : (0 : ℝ) < ((km + j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
          have hnr : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnum_ge : ((n - (km + j) : ℕ) : ℝ) * p ≥
              ((km + j + 1 : ℕ) : ℝ) * (1 - p) - ((j + 1 : ℕ) : ℝ) := by
            have hsub : ((n - (km + j) : ℕ) : ℝ) = (n : ℝ) - ((km : ℝ) + (j : ℝ)) := by
              rw [Nat.cast_sub hjn.le, Nat.cast_add]
            rw [hsub]; push_cast
            nlinarith only [hkm_hi, hkm_lo, hp0, hp1]
          have hden_ge : (n : ℝ) / 32 ≤ ((km + j + 1 : ℕ) : ℝ) * (1 - p) := by
            push_cast
            nlinarith only [hkm_lo, hp0, hp1, hnr, (show (0 : ℝ) ≤ (j : ℝ) by positivity)]
          have hfac : 1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤
              ((n - (km + j) : ℕ) : ℝ) * p / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) := by
            have hsub : 1 - ((j + 1 : ℕ) : ℝ) / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) ≤
                ((n - (km + j) : ℕ) : ℝ) * p / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) := by
              rw [sub_le_iff_le_add]
              have hr : ((n - (km + j) : ℕ) : ℝ) * p / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) +
                  ((j + 1 : ℕ) : ℝ) / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) =
                  (((n - (km + j) : ℕ) : ℝ) * p + ((j + 1 : ℕ) : ℝ)) /
                    (((km + j + 1 : ℕ) : ℝ) * (1 - p)) := by ring
              rw [hr, le_div_iff₀ hden_pos]; linarith
            have hdiv_le : ((j + 1 : ℕ) : ℝ) / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) ≤
                32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ hden_pos (by linarith)]
              nlinarith only [hden_ge, (show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity)]
            linarith
          have hratio : (1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) * pBin p n (km + j) ≤
              pBin p n (km + j + 1) := by
            have hnn := pBin_nonneg hp_pos.le hp_lt1.le n (km + j)
            have heq : pBin p n (km + j + 1) =
                ((n - (km + j) : ℕ) : ℝ) * p / (((km + j + 1 : ℕ) : ℝ) * (1 - p)) *
                  pBin p n (km + j) := by
              rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
              linarith [hst]
            rw [heq]; exact mul_le_mul_of_nonneg_right hfac hnn
          have hc_nn : 0 ≤ 1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
            have hsr : (256 : ℝ) * (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h256s2
            have hj1r : ((j + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * s)
            have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            rw [sub_nonneg, div_le_one (by linarith)]
            nlinarith only [hsr, hj1r, hs1r]
          have hmul_id : 1 - 16 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) / (n : ℝ) ≤
              (1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) *
              (1 - 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ)) := by
            have hprod_nn : 0 ≤ (32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) *
                (16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ)) := by positivity
            push_cast at hprod_nn ⊢
            have hrw : 16 * (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) / (n : ℝ) =
                32 * ((j : ℝ) + 1) / (n : ℝ) + 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ) := by ring
            linarith
          have hkm_nn := pBin_nonneg hp_pos.le hp_lt1.le n km
          calc (1 - 16 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) / (n : ℝ)) * pBin p n km
              ≤ ((1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) *
                  (1 - 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ))) * pBin p n km :=
                mul_le_mul_of_nonneg_right hmul_id hkm_nn
            _ = (1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) *
                  ((1 - 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ)) * pBin p n km) := mul_assoc _ _ _
            _ ≤ (1 - 32 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) * pBin p n (km + j) :=
                mul_le_mul_of_nonneg_left hih hc_nn
            _ ≤ pBin p n (km + j + 1) := hratio
    have hhalf : ∀ j ∈ Finset.range (s + 1), pBin p n km / 2 ≤ pBin p n (km + j) := by
      intro j hj
      have hjs : j ≤ s := by have := Finset.mem_range.mp hj; omega
      have h1 := hstep_lb j hjs
      have hnr : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsr : (256 : ℝ) * (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h256s2
      have hjr : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
      have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hcoef : (1 : ℝ) / 2 ≤ 1 - 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ) := by
        have hdiv : 16 * ((j : ℝ) * ((j : ℝ) + 1)) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith only [hsr, hjr, hs1r]
        linarith
      exact (by linarith [mul_le_mul_of_nonneg_right hcoef (pBin_nonneg hp_pos.le hp_lt1.le n km)] :
        pBin p n km / 2 ≤ _).trans h1
    have hsum_le1 : ((s + 1 : ℕ) : ℝ) * (pBin p n km / 2) ≤ 1 := by
      have hsub : (Finset.range (s + 1)).image (fun j => km + j) ⊆ Finset.range (n + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢; omega
      calc ((s + 1 : ℕ) : ℝ) * (pBin p n km / 2)
          = ∑ _ ∈ Finset.range (s + 1), pBin p n km / 2 := by simp
        _ ≤ ∑ j ∈ Finset.range (s + 1), pBin p n (km + j) := Finset.sum_le_sum hhalf
        _ = ∑ x ∈ (Finset.range (s + 1)).image (fun j => km + j), pBin p n x := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
        _ ≤ ∑ x ∈ Finset.range (n + 1), pBin p n x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun x _ _ => pBin_nonneg hp_pos.le hp_lt1.le n x)
        _ = 1 := sum_pBin_eq_one p n
    have hsq_le : Real.sqrt ((n : ℝ) + 1) ≤ 16 * ((s + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt n; simpa only [sq] using Nat.succ_le_of_lt this
      have h2 : (Nat.sqrt n + 1) ^ 2 ≤ (16 * (s + 1)) ^ 2 := Nat.pow_le_pow_left h16s_gt 2
      exact_mod_cast h1.trans h2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1))]
    nlinarith only [hsum_le1, hsq_le, pBin_nonneg hp_pos.le hp_lt1.le n km]

private lemma pBin_succ_succ_eq (p : ℝ) {n k : ℕ} (hk : k < n + 1) :
    pBin p (n + 1) (k + 1) = p * pBin p n k + (1 - p) * pBin p n (k + 1) := by
  unfold pBin
  rw [Nat.choose_succ_succ]
  by_cases hkn : k = n
  · subst hkn
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, mul_zero, add_zero]
    rw [pow_succ]; ring
  · have hsub : n + 1 - (k + 1) = n - k := by omega
    have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, Nat.cast_add, pow_succ p k,
      show (1 - p) ^ (n - k) = (1 - p) * (1 - p) ^ (n - (k + 1)) by rw [hsub1, pow_succ']]
    ring

private lemma pBin_shift_sum (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * f (k + 1) +
      (1 - p) * pBin p n 0 * f 0 =
    (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n k * f k := by
  have htop : pBin p n (n + 1) = 0 := by
    unfold pBin; rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
  have h1 : ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * f (k + 1) + pBin p n 0 * f 0 =
      ∑ k ∈ Finset.range (n + 1), pBin p n k * f k := by
    have hr := Finset.sum_range_succ (fun k => pBin p n k * f k) (n + 1)
    rw [htop, zero_mul, add_zero] at hr
    have hs := Finset.sum_range_succ' (fun k => pBin p n k * f k) (n + 1)
    linarith
  linear_combination (1 - p) * h1

/-- Exact binomial variance `∑_k pBin p n k * (k - p n)^2 = p (1 - p) n`. -/
theorem pBin_variance_eq (p : ℝ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), pBin p n k * ((k : ℝ) - p * (n : ℝ)) ^ 2 = p * (1 - p) * (n : ℝ) := by
  have hmean : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), pBin p n k * ((k : ℝ) - p * (n : ℝ)) = 0 := by
    intro n
    induction n with
    | zero => simp [pBin]
    | succ n ih =>
        rw [Finset.sum_range_succ']
        have h0 : pBin p (n + 1) 0 = (1 - p) * pBin p n 0 := by unfold pBin; simp [pow_succ']
        have hsplit : ∑ k ∈ Finset.range (n + 1),
              pBin p (n + 1) (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
            p * ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) +
            (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [pBin_succ_succ_eq p (Finset.mem_range.mp hk)]; ring
        rw [hsplit, h0]
        have hshift := pBin_shift_sum p n (fun k => (k : ℝ) - p * ((n + 1 : ℕ) : ℝ))
        have h1 : ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
            1 - p := by
          have heq : ∀ k, pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
              pBin p n k * ((k : ℝ) - p * (n : ℝ)) + (1 - p) * pBin p n k := fun k => by
            push_cast; ring
          simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_pBin_eq_one]; ring
        have h2 : ∑ k ∈ Finset.range (n + 1), pBin p n k * ((k : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
            -p := by
          have heq : ∀ k, pBin p n k * ((k : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
              pBin p n k * ((k : ℝ) - p * (n : ℝ)) - p * pBin p n k := fun k => by
            push_cast; ring
          simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ih, sum_pBin_eq_one]; ring
        have hl : p * ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) +
            (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) +
            (1 - p) * pBin p n 0 * ((0 : ℝ) - p * ((n + 1 : ℕ) : ℝ)) =
            p * (1 - p) + (1 - p) * (-p) := by
          have hs := hshift
          simp only [Nat.cast_zero] at hs
          rw [add_assoc, hs, h1, h2]
        push_cast at hl ⊢; linarith
  intro n
  induction n with
  | zero => simp [pBin]
  | succ n ih =>
      rw [Finset.sum_range_succ']
      have h0 : pBin p (n + 1) 0 = (1 - p) * pBin p n 0 := by unfold pBin; simp [pow_succ']
      have hsplit : ∑ k ∈ Finset.range (n + 1),
            pBin p (n + 1) (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
          p * ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [pBin_succ_succ_eq p (Finset.mem_range.mp hk)]; ring
      rw [hsplit, h0]
      have hshift := pBin_shift_sum p n (fun k => ((k : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2)
      have h1 : ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
          p * (1 - p) * (n : ℝ) + (1 - p) ^ 2 := by
        have heq : ∀ k, pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
            pBin p n k * ((k : ℝ) - p * (n : ℝ)) ^ 2 +
            2 * (1 - p) * (pBin p n k * ((k : ℝ) - p * (n : ℝ))) +
            (1 - p) ^ 2 * pBin p n k := fun k => by push_cast; ring
        simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, ih, hmean n, sum_pBin_eq_one]; ring
      have h2 : ∑ k ∈ Finset.range (n + 1), pBin p n k * ((k : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
          p * (1 - p) * (n : ℝ) + p ^ 2 := by
        have heq : ∀ k, pBin p n k * ((k : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
            pBin p n k * ((k : ℝ) - p * (n : ℝ)) ^ 2 -
            2 * p * (pBin p n k * ((k : ℝ) - p * (n : ℝ))) +
            p ^ 2 * pBin p n k := fun k => by push_cast; ring
        simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ih, hmean n,
          sum_pBin_eq_one]; ring
      have hl : p * ∑ k ∈ Finset.range (n + 1), pBin p n k * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (1 - p) * ∑ k ∈ Finset.range (n + 1), pBin p n (k + 1) * (((k + 1 : ℕ) : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (1 - p) * pBin p n 0 * ((0 : ℝ) - p * ((n + 1 : ℕ) : ℝ)) ^ 2 =
          p * (p * (1 - p) * (n : ℝ) + (1 - p) ^ 2) + (1 - p) * (p * (1 - p) * (n : ℝ) + p ^ 2) := by
        have hs := hshift
        simp only [Nat.cast_zero] at hs
        rw [add_assoc, hs, h1, h2]
      push_cast at hl ⊢; linarith

/-- **Stirling-Free Lower Bound at `ballotMinM L` (`0` Axioms):**
For every `L ≥ 2`, `1 / (24 * √(L + 1)) ≤ pBin alphaCollatz L (ballotMinM L)`. -/
theorem pBin_ballotMinM_ge_const_div_sqrt {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) / (24 * Real.sqrt ((L : ℝ) + 1)) ≤ pBin alphaCollatz L (ballotMinM L) := by
  set p := alphaCollatz
  have hp0 : 0 < p := alphaCollatz_pos
  have hp1 : p < 1 := alphaCollatz_lt_one
  have hp_lo : (3 : ℝ) / 5 < p := three_fifths_lt_alphaCollatz
  have hp_hi : p < (2 : ℝ) / 3 := alphaCollatz_lt_two_thirds
  set km := binMode p L
  set win : Finset ℕ := (Finset.range (L + 1)).filter
    (fun k : ℕ => |(k : ℝ) - p * (L : ℝ)| ≤ Real.sqrt (L : ℝ))
  have htail : ∑ k ∈ (Finset.range (L + 1)).filter
      (fun k : ℕ => ¬ (|(k : ℝ) - p * (L : ℝ)| ≤ Real.sqrt (L : ℝ))),
      pBin p L k ≤ (1 : ℝ) / 4 := by
    have hvar := pBin_variance_eq p L
    have hLp : (0 : ℝ) < (L : ℝ) := by positivity
    calc _ ≤ (∑ k ∈ (Finset.range (L + 1)).filter
            (fun k : ℕ => ¬ (|(k : ℝ) - p * (L : ℝ)| ≤ Real.sqrt (L : ℝ))),
            pBin p L k * ((k : ℝ) - p * (L : ℝ)) ^ 2) / (L : ℝ) := by
          rw [le_div_iff₀ hLp, Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          have hgt : Real.sqrt (L : ℝ) < |(k : ℝ) - p * (L : ℝ)| := not_le.mp (Finset.mem_filter.mp hk).2
          have hsq : (L : ℝ) ≤ ((k : ℝ) - p * (L : ℝ)) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
            rwa [Real.sq_sqrt hLp.le, sq_abs] at this
          exact mul_le_mul_of_nonneg_left hsq (pBin_nonneg hp0.le hp1.le L k)
      _ ≤ (∑ k ∈ Finset.range (L + 1), pBin p L k * ((k : ℝ) - p * (L : ℝ)) ^ 2) / (L : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hLp.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg (pBin_nonneg hp0.le hp1.le L k) (sq_nonneg _)
      _ = p * (1 - p) := by rw [hvar]; field_simp [hLp.ne']
      _ ≤ (1 : ℝ) / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  have hwin_mass : (3 : ℝ) / 4 ≤ ∑ k ∈ win, pBin p L k := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1))
      (fun k : ℕ => |(k : ℝ) - p * (L : ℝ)| ≤ Real.sqrt (L : ℝ)) (pBin p L)
    rw [sum_pBin_eq_one p L] at h
    linarith
  have hwin_card : (win.card : ℝ) ≤ 3 * Real.sqrt ((L : ℝ) + 1) := by
    set a : ℕ := Nat.ceil (p * (L : ℝ) - Real.sqrt (L : ℝ))
    set b : ℕ := ⌊p * (L : ℝ) + Real.sqrt (L : ℝ)⌋₊
    have hsub : win ⊆ Finset.Icc a b := by
      intro k hk
      have habs := (Finset.mem_filter.mp hk).2
      rw [abs_le] at habs
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
    have hc : win.card ≤ b + 1 - a := by
      have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
    by_cases hne : a ≤ b + 1
    · have hcr : (win.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
        have h1 : (win.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hc
        rwa [Nat.cast_sub hne, Nat.cast_add, Nat.cast_one] at h1
      have ha_lo : p * (L : ℝ) - Real.sqrt (L : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
      have hb_hi : (b : ℝ) ≤ p * (L : ℝ) + Real.sqrt (L : ℝ) := Nat.floor_le (by positivity)
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ L))
      have hsq_mono : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    · push Not at hne
      have : b + 1 - a = 0 := by omega
      rw [this] at hc
      have hw0 : win.card = 0 := by omega
      rw [hw0, Nat.cast_zero]; positivity
  have hmode_lb : (1 : ℝ) / (4 * Real.sqrt ((L : ℝ) + 1)) ≤ pBin p L km := by
    have h1 : ∑ k ∈ win, pBin p L k ≤ (win.card : ℝ) * pBin p L km := by
      calc _ ≤ ∑ _ ∈ win, pBin p L km := Finset.sum_le_sum fun k _ => pBin_le_binMode hp0 hp1 L k
        _ = _ := by simp
    have h2 : (3 : ℝ) / 4 ≤ 3 * Real.sqrt ((L : ℝ) + 1) * pBin p L km :=
      hwin_mass.trans (h1.trans (mul_le_mul_of_nonneg_right hwin_card (pBin_nonneg hp0.le hp1.le L km)))
    rw [div_le_iff₀ (by positivity)]
    have hden_eq : pBin p L km * (4 * Real.sqrt ((L : ℝ) + 1)) = 4 * Real.sqrt ((L : ℝ) + 1) * pBin p L km := by ring
    linarith
  set m0 := ballotMinM L
  have hm0_lo : p * (L : ℝ) < (m0 : ℝ) :=
    (two_pow_lt_three_pow_iff_alpha_mul_lt L m0).mp (two_pow_lt_three_pow_ballotMinM L)
  have hm0_hi : (m0 : ℝ) ≤ p * (L : ℝ) + 1 := by
    have hm0_pos : 1 ≤ m0 := ballotMinM_pos L
    have hle := three_pow_pred_ballotMinM_le_two_pow L
    have hnlt : ¬ (2 ^ L < 3 ^ (m0 - 1)) := not_lt.mpr hle
    have h := (two_pow_lt_three_pow_iff_alpha_mul_lt L (m0 - 1)).not.mp hnlt
    have hs : ((m0 - 1 : ℕ) : ℝ) = (m0 : ℝ) - 1 := by
      rw [Nat.cast_sub hm0_pos, Nat.cast_one]
    rw [hs] at h; linarith
  have hkm_lo : p * ((L : ℝ) + 1) - 1 < (km : ℝ) := by
    have h1 := Nat.lt_floor_add_one (p * ((L : ℝ) + 1))
    dsimp only [km, binMode]; linarith
  have hkm_hi : (km : ℝ) ≤ p * ((L : ℝ) + 1) := Nat.floor_le (by positivity)
  have hdiff : m0 = km ∨ m0 = km + 1 ∨ km = m0 + 1 := by
    have hi1 : m0 < km + 2 := by exact_mod_cast (by linarith : (m0 : ℝ) < (km : ℝ) + 2)
    have hi2 : km < m0 + 2 := by exact_mod_cast (by linarith : (km : ℝ) < (m0 : ℝ) + 2)
    omega
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hratio6 : pBin p L km / 6 ≤ pBin p L m0 := by
    rcases hdiff with h_eq | hup | hdn
    · rw [h_eq]; linarith [pBin_nonneg hp0.le hp1.le L km]
    · rw [hup]
      have hkL : km < L := by
        have h1 : (km : ℝ) < (L : ℝ) := by
          have : (2 : ℝ) / 3 * ((L : ℝ) + 1) ≤ (L : ℝ) := by linarith
          have h2 : p * ((L : ℝ) + 1) < (2 : ℝ) / 3 * ((L : ℝ) + 1) := by nlinarith only [hp_hi, hL2]
          linarith
        exact_mod_cast h1
      have hst := pBin_step_eq p hkL
      have hsub : ((L - km : ℕ) : ℝ) = (L : ℝ) - (km : ℝ) := Nat.cast_sub hkL.le
      have hcmp : ((km + 1 : ℕ) : ℝ) * (1 - p) ≤ 6 * (((L - km : ℕ) : ℝ) * p) := by
        rw [hsub]; push_cast
        have hlo : (1 : ℝ) / 3 ≤ (L : ℝ) - (km : ℝ) := by
          by_cases hL3 : (L : ℝ) = 2
          · have hkm_le1 : km ≤ 1 := by
              have : (km : ℝ) < 2 := by nlinarith only [hkm_hi, hp_hi, hL3]
              exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this : km < 2)
            have : (km : ℝ) ≤ 1 := by exact_mod_cast hkm_le1
            linarith
          · have hL3_ge : (3 : ℝ) ≤ (L : ℝ) := by
              have hLnat : 3 ≤ L := by
                have : L ≠ 2 := by intro he; apply hL3; exact_mod_cast he
                omega
              exact_mod_cast hLnat
            nlinarith only [hkm_hi, hp_hi, hL3_ge]
        have hhi : (km : ℝ) + 1 ≤ (L : ℝ) + 1 := by nlinarith only [hkm_hi, hp_hi, hL2]
        nlinarith only [hkm_hi, hkm_lo, hp_lo, hp_hi, hL2, hlo, hhi]
      have hden_pos : (0 : ℝ) < ((km + 1 : ℕ) : ℝ) * (1 - p) := by positivity
      nlinarith only [hst, hcmp, hden_pos, pBin_nonneg hp0.le hp1.le L (km + 1)]
    · have hmL : m0 < L := by
        have hm0_lt_r : (m0 : ℝ) < (L : ℝ) := by
          by_cases hL3 : L = 2
          · subst hL3
            have hkm_lt2 : km < 2 := by
              exact_mod_cast (by push_cast at hkm_hi; linarith : (km : ℝ) < 2)
            have hm0_gt1 : 1 < m0 := by
              exact_mod_cast (by push_cast at hm0_lo; linarith : (1 : ℝ) < (m0 : ℝ))
            omega
          · have hL3_ge : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
            nlinarith only [hm0_hi, hp_hi, hL3_ge]
        exact_mod_cast hm0_lt_r
      have hst := pBin_step_eq p hmL
      rw [← hdn] at hst
      have hsub : ((L - m0 : ℕ) : ℝ) = (L : ℝ) - (m0 : ℝ) := Nat.cast_sub hmL.le
      have hcmp : ((L - m0 : ℕ) : ℝ) * p ≤ 6 * (((m0 + 1 : ℕ) : ℝ) * (1 - p)) := by
        rw [hsub]; push_cast
        have h1 : (L : ℝ) - (m0 : ℝ) ≤ (2 : ℝ) / 5 * (L : ℝ) := by nlinarith only [hm0_lo, hp_lo]
        have h2 : (3 : ℝ) / 5 * (L : ℝ) ≤ (m0 : ℝ) + 1 := by nlinarith only [hm0_lo, hp_lo]
        nlinarith only [h1, h2, hp_lo, hp_hi, hL2]
      have hpos : (0 : ℝ) < ((L - m0 : ℕ) : ℝ) * p := by
        have hsub_pos : (0 : ℝ) < (L : ℝ) - (m0 : ℝ) := by
          have : (m0 : ℝ) < (L : ℝ) := by exact_mod_cast hmL
          linarith
        rw [hsub]; exact mul_pos hsub_pos hp0
      have hnn := pBin_nonneg hp0.le hp1.le L m0
      have hnn_km := pBin_nonneg hp0.le hp1.le L km
      have hkm_eq_r : (km : ℝ) = (m0 : ℝ) + 1 := by exact_mod_cast hdn
      have hcmp' : ((L - m0 : ℕ) : ℝ) * p ≤ 6 * ((km : ℝ) * (1 - p)) := by
        rwa [hkm_eq_r, ← Nat.cast_add_one]
      nlinarith only [hst, hcmp', hpos, hnn, hnn_km]
  calc (1 : ℝ) / (24 * Real.sqrt ((L : ℝ) + 1))
      = ((1 : ℝ) / (4 * Real.sqrt ((L : ℝ) + 1))) / 6 := by ring
    _ ≤ pBin p L km / 6 := by linarith
    _ ≤ pBin p L m0 := hratio6

end

end CollatzAnalytic.CentralBinomialAndAlphaBase

/- APAF Bioinformatics | CentralBinomialAndAlphaBase.lean | Approved | 2026-12-20 -/
