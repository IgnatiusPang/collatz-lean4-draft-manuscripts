/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore
import PostTaoBridge.OddCArchimedeanRemainderBase

/-!
# Unconditional Odd-`c` Carry-Product Lock & `3R - c` Remainder Cascade (`#241`)

Discharges Wall 2's real `3R - c` remainder cascade, monotone bracket `B_N ↑ α_c(u)`,
vanishing relative excess, summable weighted peak-drop series, odd-`c` valley-to-valley
climb identity, and divergent reciprocal remainder series **unconditionally (`0` axioms)**
for every odd `c ≥ 1` with `3 ∤ c` on top of `OddCArchimedeanRemainderBase` and `#239`.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
Note: standalone Wall-2 analytic theorem; does **not** close the Collatz conjecture
(`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore
open PostTaoBridge.OddCArchimedeanRemainderBase

/-! ## 3. Exact `3R - c` Remainder Cascade, Monotone Bracket, & Valley Climb -/

private lemma odd_c_no_infinite_ones {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) :
    ∃ j : ℕ, 2 ≤ oddCSyrExp hstep (N + j) := by
  by_contra hall; push Not at hall
  have h1 : ∀ j : ℕ, oddCSyrExp hstep (N + j) = 1 := fun j => by
    have := (oddCSyrExp_spec hstep (N + j)).1; have := hall j; omega
  have h2d : ∀ j : ℕ, 2 ^ (j + 1) ∣ (u N + c) := fun j => by
    induction j with
    | zero =>
        have : (u N + c) % 2 = 0 := by have := (hodd N).2; omega
        exact ⟨(u N + c) / 2, by omega⟩
    | succ j _ =>
        have hchain : ∀ m : ℕ, 2 ^ m * (u (N + m) + c) = 3 ^ m * (u N + c) := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
              have hst := (oddCSyrExp_spec hstep (N + m)).2
              rw [h1 m, pow_one] at hst
              have hlin : 2 * (u (N + (m + 1)) + c) = 3 * (u (N + m) + c) := by
                rw [← Nat.add_assoc]; omega
              calc 2 ^ (m + 1) * (u (N + (m + 1)) + c)
                  = 2 ^ m * (2 * (u (N + (m + 1)) + c)) := by rw [pow_succ]; ring
                _ = 3 * (2 ^ m * (u (N + m) + c)) := by rw [hlin]; ring
                _ = 3 ^ (m + 1) * (u N + c) := by rw [ihm, pow_succ']; ring
        have hch := hchain (j + 1)
        have heven : 2 ∣ (u (N + (j + 1)) + c) := by
          have := (hodd (N + (j + 1))).2; omega
        have hd : 2 ^ (j + 2) ∣ 3 ^ (j + 1) * (u N + c) := by
          rw [← hch]
          rcases heven with ⟨q, hq⟩
          exact ⟨q, by rw [hq, pow_succ]; ring⟩
        have hcop : Nat.Coprime (2 ^ (j + 2)) (3 ^ (j + 1)) :=
          (by decide : Nat.Coprime 2 3).pow (j + 2) (j + 1)
        exact hcop.dvd_of_dvd_mul_left hd
  have hlt := Nat.lt_two_pow_self (n := u N + c)
  have hle := Nat.le_of_dvd (by have := (hodd N).1; omega) (h2d (u N + c))
  have hmono : 2 ^ (u N + c) ≤ 2 ^ (u N + c + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  omega

private lemma odd_c_tail_formula {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    (hsum : Summable (oddCSyrRatioTerm hstep)) (N : ℕ) :
    oddCSyrRem c hstep N =
      ((c : ℝ) / 3) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
        ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by
  have hts := tail_tsum_split_loc hsum N
  have haff := odd_c_affine_sum_identity hstep N
  unfold oddCSyrRem oddCSyrAlpha
  have h2S : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0 := by positivity
  have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
  have hsub : ((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) -
      (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N =
      ((c : ℝ) / 3) * ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by
    rw [haff, ← hts]; ring
  calc ((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) *
        ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) - (u N : ℝ)
      = (((u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t) -
          (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N) *
          ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) := by field_simp [h2S, h3N]
    _ = ((c : ℝ) / 3) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
          ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k) := by rw [hsub]; ring

private lemma odd_c_rem_step {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) :
    (2 : ℝ) ^ oddCSyrExp hstep N * oddCSyrRem c hstep (N + 1) =
      3 * oddCSyrRem c hstep N - (c : ℝ) := by
  have hstR : (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + (c : ℝ) := by
    exact_mod_cast (oddCSyrExp_spec hstep N).2
  unfold oddCSyrRem
  rw [oddCSyrSum, Finset.sum_range_succ, pow_add, pow_add, pow_one]
  change (2 : ℝ) ^ oddCSyrExp hstep N * (oddCSyrAlpha c hstep *
      ((3 : ℝ) ^ N * 3 / ((2 : ℝ) ^ oddCSyrSum hstep N * (2 : ℝ) ^ oddCSyrExp hstep N)) -
      (u (N + 1) : ℝ)) = _
  have h2a : (2 : ℝ) ^ oddCSyrExp hstep N ≠ 0 := by positivity
  have h2S : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0 := by positivity
  calc (2 : ℝ) ^ oddCSyrExp hstep N * (oddCSyrAlpha c hstep *
          ((3 : ℝ) ^ N * 3 / ((2 : ℝ) ^ oddCSyrSum hstep N * (2 : ℝ) ^ oddCSyrExp hstep N)) -
          (u (N + 1) : ℝ))
      = 3 * (oddCSyrAlpha c hstep * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N)) -
          (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) := by field_simp [h2a, h2S]
    _ = 3 * (oddCSyrAlpha c hstep * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) - (u N : ℝ)) -
          (c : ℝ) := by linarith

private lemma odd_c_rem_gt_c {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    (hsum : Summable (oddCSyrRatioTerm hstep)) (N : ℕ) :
    (c : ℝ) < oddCSyrRem c hstep N := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hpos_R : ∀ n : ℕ, 0 < oddCSyrRem c hstep n := fun n => by
    rw [odd_c_tail_formula hstep hsum n]
    have hsn : Summable (fun k => oddCSyrRatioTerm hstep (n + k)) :=
      hsum.comp_injective (fun _ _ h => by omega)
    have ht_pos : 0 < ∑' k : ℕ, oddCSyrRatioTerm hstep (n + k) :=
      lt_of_lt_of_le (by unfold oddCSyrRatioTerm; positivity)
        (hsn.le_tsum 0 fun _ _ => by unfold oddCSyrRatioTerm; positivity)
    positivity
  have hchain : ∀ m : ℕ, (∀ i < m, oddCSyrExp hstep (N + i) = 1) →
      (2 : ℝ) ^ m * (oddCSyrRem c hstep (N + m) - (c : ℝ)) =
        (3 : ℝ) ^ m * (oddCSyrRem c hstep N - (c : ℝ)) := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hstep_m := odd_c_rem_step hstep (N + m)
        rw [hm m (Nat.lt_succ_self m), pow_one] at hstep_m
        have hih := ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))
        calc (2 : ℝ) ^ (m + 1) * (oddCSyrRem c hstep (N + (m + 1)) - (c : ℝ))
            = (2 : ℝ) ^ m * (2 * (oddCSyrRem c hstep (N + m + 1) - (c : ℝ))) := by
              rw [pow_succ, Nat.add_assoc]; ring
          _ = (2 : ℝ) ^ m * (3 * (oddCSyrRem c hstep (N + m) - (c : ℝ))) := by
              congr 1; linarith
          _ = 3 * ((2 : ℝ) ^ m * (oddCSyrRem c hstep (N + m) - (c : ℝ))) := by ring
          _ = (3 : ℝ) ^ (m + 1) * (oddCSyrRem c hstep N - (c : ℝ)) := by rw [hih, pow_succ]; ring
  have hneg_amp : ∀ (k : ℕ), oddCSyrRem c hstep k < (c : ℝ) →
      ∀ m : ℕ, ((3 : ℝ) / 2) ^ m * ((c : ℝ) - oddCSyrRem c hstep k) ≤
        (c : ℝ) - oddCSyrRem c hstep (k + m) := fun k hk m => by
    induction m with
    | zero => simp
    | succ m ih =>
        have hstep_m := odd_c_rem_step hstep (k + m)
        have h2a_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (k + m) := by
          exact_mod_cast (show 2 ≤ 2 ^ oddCSyrExp hstep (k + m) from
            (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide)
              (oddCSyrExp_spec hstep (k + m)).1))
        have hR_pos := hpos_R (k + m + 1)
        have h2R : 2 * oddCSyrRem c hstep (k + m + 1) ≤ 3 * oddCSyrRem c hstep (k + m) - (c : ℝ) := by
          nlinarith
        have hstep_d : (3 / 2 : ℝ) * ((c : ℝ) - oddCSyrRem c hstep (k + m)) ≤
            (c : ℝ) - oddCSyrRem c hstep (k + m + 1) := by linarith
        calc ((3 : ℝ) / 2) ^ (m + 1) * ((c : ℝ) - oddCSyrRem c hstep k)
            = (3 / 2 : ℝ) * (((3 : ℝ) / 2) ^ m * ((c : ℝ) - oddCSyrRem c hstep k)) := by
              rw [pow_succ']; ring
          _ ≤ (3 / 2 : ℝ) * ((c : ℝ) - oddCSyrRem c hstep (k + m)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ (c : ℝ) - oddCSyrRem c hstep (k + (m + 1)) := by
              rw [← Nat.add_assoc]; exact hstep_d
  by_contra hle; push Not at hle
  have hex := odd_c_no_infinite_ones hc_odd hodd hstep N
  let m₀ : ℕ := Nat.find hex
  have hm_ge2 : 2 ≤ oddCSyrExp hstep (N + m₀) := Nat.find_spec hex
  have hm_prev : ∀ i < m₀, oddCSyrExp hstep (N + i) = 1 := fun i hi => by
    have hlt2 : oddCSyrExp hstep (N + i) < 2 := Nat.lt_of_not_ge (Nat.find_min hex hi)
    have hge1 := (oddCSyrExp_spec hstep (N + i)).1; omega
  have h2a_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep (N + m₀) := by
    exact_mod_cast (show 4 ≤ 2 ^ oddCSyrExp hstep (N + m₀) from
      (show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hm_ge2))
  have hch := hchain m₀ hm_prev
  have hRm_le : oddCSyrRem c hstep (N + m₀) ≤ (c : ℝ) := by
    have : (3 : ℝ) ^ m₀ * (oddCSyrRem c hstep N - (c : ℝ)) ≤ 0 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) m₀]
    rw [← hch] at this
    have := nonpos_of_mul_nonpos_right this (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₀)
    linarith
  have hstep_end := odd_c_rem_step hstep (N + m₀)
  have hR_lt : oddCSyrRem c hstep (N + m₀ + 1) < (c : ℝ) := by
    have hpos := hpos_R (N + m₀ + 1)
    nlinarith
  have hdiv : Tendsto (fun t : ℕ => ((3 : ℝ) / 2) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hdiv.eventually_gt_atTop ((c : ℝ) / ((c : ℝ) - oddCSyrRem c hstep (N + m₀ + 1))))
  have hamp := hneg_amp (N + m₀ + 1) hR_lt M
  have hgt_c : (c : ℝ) < ((3 : ℝ) / 2) ^ M * ((c : ℝ) - oddCSyrRem c hstep (N + m₀ + 1)) := by
    have hm := mul_lt_mul_of_pos_right (hM M le_rfl) (by linarith : 0 < (c : ℝ) - oddCSyrRem c hstep (N + m₀ + 1))
    rwa [div_mul_cancel₀ _ (by linarith)] at hm
  linarith [hpos_R (N + m₀ + 1 + M)]

private lemma odd_c_three_pow_odd : ∀ k : ℕ, 3 ^ k % 2 = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, Nat.mul_mod, odd_c_three_pow_odd k]

private lemma odd_c_step_parity_at {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    {t r q : ℕ} (hq_odd : q % 2 = 1) (hval : u t + c = 2 ^ r * q) :
    (r = 1 → 2 ≤ oddCSyrExp hstep t) ∧ (2 ≤ r → oddCSyrExp hstep t = 1) := by
  obtain ⟨ha1, hst⟩ := oddCSyrExp_spec hstep t
  refine ⟨fun hr1 => ?_, fun hr2 => ?_⟩
  · have hm4 : (u t + c) % 4 = 2 := by rw [hval, hr1, pow_one]; omega
    have h3u4 : (3 * u t + c) % 4 = 0 := by omega
    by_contra hlt2
    have h_eq1 : oddCSyrExp hstep t = 1 := by omega
    rw [h_eq1, pow_one] at hst
    have := (hodd (t + 1)).2; omega
  · have h4d : 4 ∣ 2 ^ r := ⟨2 ^ (r - 2), by
      rw [show r = 2 + (r - 2) by omega, pow_add]; norm_num⟩
    rcases h4d with ⟨m4, hm4⟩
    have hm4u : (u t + c) % 4 = 0 := by rw [hval, hm4, mul_assoc]; omega
    have h3u2 : (3 * u t + c) % 4 = 2 := by omega
    by_contra hne1
    have ha2 : 2 ≤ oddCSyrExp hstep t := by omega
    have h4st : 4 ∣ 3 * u t + c :=
      ⟨2 ^ (oddCSyrExp hstep t - 2) * u (t + 1), by
        calc 3 * u t + c = 2 ^ oddCSyrExp hstep t * u (t + 1) := hst.symm
          _ = 2 ^ (2 + (oddCSyrExp hstep t - 2)) * u (t + 1) := by rw [show 2 + (oddCSyrExp hstep t - 2) = oddCSyrExp hstep t by omega]
          _ = 4 * (2 ^ (oddCSyrExp hstep t - 2) * u (t + 1)) := by rw [pow_add]; ring⟩
    omega

private lemma odd_c_add_one_chain {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) :
    ∀ (j h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + c = 2 ^ h * q → j < h →
      u (N + j) + c = 2 ^ (h - j) * (3 ^ j * q) ∧
      (j + 1 < h → oddCSyrExp hstep (N + j) = 1) ∧
      (j + 1 = h → 2 ≤ oddCSyrExp hstep (N + j))
  | 0, h, q, hh1, hq_odd, heq, _ => by
      have hp := odd_c_step_parity_at hc_odd hodd hstep (t := N) hq_odd heq
      exact ⟨by simpa using heq, fun hj1 => hp.2 (by omega), fun hj1 => hp.1 (by omega)⟩
  | j + 1, h, q, hh1, hq_odd, heq, hj_lt => by
      have ih := odd_c_add_one_chain hc_odd hodd hstep N j h q hh1 hq_odd heq (by omega)
      have hexp1 : oddCSyrExp hstep (N + j) = 1 := ih.2.1 (by omega)
      have hst := (oddCSyrExp_spec hstep (N + j)).2
      rw [hexp1, pow_one] at hst
      have hcur : u (N + (j + 1)) + c = 2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q) := by
        have h2pow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
          rw [show h - j = 1 + (h - (j + 1)) by omega, pow_add]; simp
        have hlin : 2 * (u (N + j + 1) + c) = 3 * (u (N + j) + c) := by omega
        rw [ih.1, h2pow] at hlin
        have heq_m : 2 * (u (N + j + 1) + c) = 2 * (2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q)) := by
          rw [hlin, pow_succ']; ring
        have hres : u (N + j + 1) + c = 2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q) := by omega
        rwa [Nat.add_assoc] at hres
      have h3q_odd : (3 ^ (j + 1) * q) % 2 = 1 := by
        rw [Nat.mul_mod, odd_c_three_pow_odd (j + 1), hq_odd]
      have hp := odd_c_step_parity_at hc_odd hodd hstep (t := N + (j + 1)) h3q_odd hcur
      exact ⟨hcur, fun hj2 => hp.2 (by omega), fun hj2 => hp.1 (by omega)⟩

private lemma weierstrass_prod_ge_loc (y : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∀ n : ℕ, 1 - ∑ i ∈ Finset.range n, y i ≤ ∏ i ∈ Finset.range n, (1 - y i)
  | 0 => by simp
  | n + 1 => by
      have ih := weierstrass_prod_ge_loc y hy n
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h1 : 0 ≤ 1 - y n := by linarith [(hy n).2]
      have h2 : (1 - ∑ i ∈ Finset.range n, y i) * (1 - y n) ≤
          (∏ i ∈ Finset.range n, (1 - y i)) * (1 - y n) := mul_le_mul_of_nonneg_right ih h1
      have h3 : 0 ≤ (∑ i ∈ Finset.range n, y i) * y n :=
        mul_nonneg (Finset.sum_nonneg fun i _ => (hy i).1) (hy n).1
      nlinarith

private lemma odd_c_recip_rem_not_summable {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    (hsum : Summable (oddCSyrRatioTerm hstep)) :
    ¬ Summable (fun t : ℕ => (1 : ℝ) / oddCSyrRem c hstep t) := by
  intro hsummR
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hR_gt : ∀ t : ℕ, (c : ℝ) < oddCSyrRem c hstep t := odd_c_rem_gt_c hc_odd hodd hstep hsum
  let T : ℕ → ℝ := fun N => ∑' k : ℕ, oddCSyrRatioTerm hstep (N + k)
  let y : ℕ → ℝ := fun t => (c : ℝ) / (3 * oddCSyrRem c hstep t)
  have ha_pos : ∀ t : ℕ, 0 < oddCSyrRatioTerm hstep t := fun t => by
    unfold oddCSyrRatioTerm
    exact div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have hy_bd : ∀ t : ℕ, 0 ≤ y t ∧ y t ≤ 1 := fun t => by
    have hr := hR_gt t
    exact ⟨by dsimp [y]; exact div_nonneg hc_pos.le (mul_nonneg (by norm_num) (by linarith)),
      by dsimp [y]; rw [div_le_one (by linarith)]; linarith⟩
  have hT_pos : ∀ N : ℕ, 0 < T N := fun N => by
    have hsn : Summable (fun k => oddCSyrRatioTerm hstep (N + k)) :=
      hsum.comp_injective (fun _ _ h => by omega)
    have h0 := hsn.le_tsum 0 fun k _ => (ha_pos (N + k)).le
    have haN : 0 < oddCSyrRatioTerm hstep (N + 0) := ha_pos (N + 0)
    exact lt_of_lt_of_le haN h0
  have hT_step : ∀ N : ℕ, T (N + 1) = (1 - y N) * T N := fun N => by
    have hsn : Summable (fun k => oddCSyrRatioTerm hstep (N + k)) :=
      hsum.comp_injective (fun _ _ h => by omega)
    have hsp : T N = oddCSyrRatioTerm hstep N + T (N + 1) := by
      have h := hsn.tsum_eq_zero_add
      have hcon : (fun k => oddCSyrRatioTerm hstep (N + (k + 1))) =
          fun k => oddCSyrRatioTerm hstep (N + 1 + k) := funext fun k => congrArg _ (by omega)
      rw [hcon] at h; simpa using h
    have hRe := odd_c_tail_formula hstep hsum N
    have h3R : 3 * oddCSyrRem c hstep N =
        (c : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) * T N := by linarith
    have hyT : y N * T N = oddCSyrRatioTerm hstep N := by
      dsimp [y]; rw [h3R]; unfold oddCSyrRatioTerm
      field_simp [hc_pos.ne', (by positivity : (2 : ℝ) ^ oddCSyrSum hstep N ≠ 0),
        (by positivity : (3 : ℝ) ^ N ≠ 0), (hT_pos N).ne']
    linarith
  have hT_prod : ∀ M n : ℕ, T (M + n) = (∏ i ∈ Finset.range n, (1 - y (M + i))) * T M := by
    intro M n; induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, hT_step (M + n), ih, Finset.prod_range_succ]; ring
  have hT_tend0 : Tendsto T atTop (nhds 0) := by
    have ht := (tendsto_const_nhds (x := ∑' t : ℕ, oddCSyrRatioTerm hstep t)).sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at ht
    exact ht.congr fun N => by linarith [tail_tsum_split_loc hsum N]
  have hy_summ : Summable y := by
    simpa [y, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsummR.mul_left ((c : ℝ) / 3)
  have hblock : ∀ M : ℕ, ∃ n : ℕ, 1 / 2 ≤ ∑ i ∈ Finset.range n, y (M + i) := fun M => by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hT_tend0 (T M / 2) (by linarith [hT_pos M])
    have hd := hN₁ (M + N₁) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hT_pos (M + N₁))] at hd
    have hp : ∏ i ∈ Finset.range N₁, (1 - y (M + i)) ≤ 1 / 2 := by
      have hm : (∏ i ∈ Finset.range N₁, (1 - y (M + i))) * T M ≤ (1 / 2) * T M := by
        rw [← hT_prod M N₁]; linarith
      exact le_of_mul_le_mul_right hm (hT_pos M)
    exact ⟨N₁, by linarith [weierstrass_prod_ge_loc (fun i => y (M + i)) (fun i => hy_bd (M + i)) N₁, hp]⟩
  have hstep_k : ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) / 2 ≤ ∑ t ∈ Finset.range N, y t := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        obtain ⟨M, hM⟩ := ih
        obtain ⟨n, hn⟩ := hblock M
        refine ⟨M + n, ?_⟩; rw [Finset.sum_range_add]; push_cast; linarith
  obtain ⟨N, hN⟩ := hstep_k (Nat.ceil (2 * (∑' t : ℕ, y t) + 2))
  have hle_ts := hy_summ.sum_le_tsum (Finset.range N) (fun t _ => (hy_bd t).1)
  have hce := Nat.le_ceil (2 * (∑' t : ℕ, y t) + 2)
  linarith

/-- **Unconditional Odd-`c` `3R - c` Remainder Cascade (`0` Axioms).** -/
theorem odd_c_unconditional_archimedean_3R_minus_c_cascade
    {c : ℕ} {u : ℕ → ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    let S := oddCSyrSum hstep
    let α := oddCSyrAlpha c hstep
    let R := oddCSyrRem c hstep
    let E : ℕ → ℝ := fun N => R N - (c : ℝ)
    let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + (c : ℝ)) / (3 : ℝ) ^ N
    (∀ N : ℕ, (c : ℝ) < R N) ∧
    (∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N * R (N + 1) = 3 * R N - (c : ℝ)) ∧
    (∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N * E (N + 1) =
      3 * E N - (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep N - 2)) ∧
    (∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N < 3 * R N / (c : ℝ) - 1) ∧
    (∀ N : ℕ, B (N + 1) - B N =
      (c : ℝ) * (2 : ℝ) ^ S N * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) / (3 : ℝ) ^ (N + 1)) ∧
    (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
    Tendsto B atTop (nhds α) ∧
    Tendsto (fun N : ℕ => E N / ((u N : ℝ) + (c : ℝ))) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => (2 : ℝ) ^ oddCSyrExp hstep N / (u N : ℝ)) atTop (nhds 0) ∧
    (Summable (fun t : ℕ => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) ∧
      ∑' t : ℕ, ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
        3 * α / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ)))) ∧
    (∀ (N h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + c = 2 ^ h * q →
      let d := oddCSyrExp hstep (N + h - 1)
      2 ≤ d ∧
      (2 : ℝ) ^ (h - 1 + d) * E (N + h) =
        (3 : ℝ) ^ h * E N - (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
      ((2 : ℝ) / 3) ^ h * (c : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) < E N) ∧
    ¬ Summable (fun t : ℕ => (1 : ℝ) / R t) := by
  intro S α R E B
  obtain ⟨_, _, _, _, hsum_raw, _⟩ :=
    odd_c_unconditional_carry_lock_and_log_moment_mahler_series hc_odd hc3 hodd hinj hstep
  have hsum : Summable (oddCSyrRatioTerm hstep) := hsum_raw
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hR_gt : ∀ N : ℕ, (c : ℝ) < R N := odd_c_rem_gt_c hc_odd hodd hstep hsum
  have hR_rec : ∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N * R (N + 1) = 3 * R N - (c : ℝ) :=
    odd_c_rem_step hstep
  have hE_rec : ∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N * E (N + 1) =
      3 * E N - (c : ℝ) * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) := fun N => by
    dsimp only [E]; linarith [hR_rec N]
  have hcap : ∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N < 3 * R N / (c : ℝ) - 1 := fun N => by
    have hm := mul_lt_mul_of_pos_left (hR_gt (N + 1)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ oddCSyrExp hstep N)
    rw [hR_rec N] at hm
    have hd : (2 : ℝ) ^ oddCSyrExp hstep N * (c : ℝ) < 3 * R N - (c : ℝ) := hm
    have := (lt_div_iff₀ hc_pos).mpr (by linarith : (2 : ℝ) ^ oddCSyrExp hstep N * (c : ℝ) < 3 * R N - (c : ℝ))
    linarith [show (3 * R N - (c : ℝ)) / (c : ℝ) = 3 * R N / (c : ℝ) - 1 by field_simp [hc_pos.ne']]
  have hB_diff : ∀ N : ℕ, B (N + 1) - B N =
      (c : ℝ) * (2 : ℝ) ^ S N * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) / (3 : ℝ) ^ (N + 1) := fun N => by
    have hstR : (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + (c : ℝ) := by
      exact_mod_cast (oddCSyrExp_spec hstep N).2
    dsimp only [B, S]; rw [oddCSyrSum, Finset.sum_range_succ, pow_add, pow_succ]
    change (2 : ℝ) ^ oddCSyrSum hstep N * (2 : ℝ) ^ oddCSyrExp hstep N * ((u (N + 1) : ℝ) + (c : ℝ)) /
        ((3 : ℝ) ^ N * 3) - (2 : ℝ) ^ oddCSyrSum hstep N * ((u N : ℝ) + (c : ℝ)) / (3 : ℝ) ^ N = _
    have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [h3N]; linarith [hstR]
  have h2a_ge2 : ∀ N : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ oddCSyrExp hstep N := fun N => by
    exact_mod_cast (show 2 ≤ 2 ^ oddCSyrExp hstep N from
      (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) (oddCSyrExp_spec hstep N).1))
  have hB_mono_lt : ∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α := fun N => by
    have hstep_nn : 0 ≤ B (N + 1) - B N := by rw [hB_diff N]; have := h2a_ge2 N; positivity
    have hdiff_α : α - B N = (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N := by
      dsimp only [B, E, R, oddCSyrRem]
      have h2S : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2S, h3N]; ring
    have hE_pos : 0 < E N := by dsimp only [E]; linarith [hR_gt N]
    exact ⟨by linarith, by rw [← sub_pos, hdiff_α]; positivity⟩
  have hB_tend : Tendsto B atTop (nhds α) := by
    have hA_tend : Tendsto (fun N : ℕ => (2 : ℝ) ^ S N * (u N : ℝ) / (3 : ℝ) ^ N) atTop (nhds α) := by
      have h := (tendsto_const_nhds (x := (u 0 : ℝ))).add
        ((tendsto_const_nhds (x := (c : ℝ) / 3)).mul hsum.hasSum.tendsto_sum_nat)
      exact h.congr fun N => (odd_c_affine_sum_identity hstep N).symm
    have hC_tend : Tendsto (fun N : ℕ => (c : ℝ) * oddCSyrRatioTerm hstep N) atTop (nhds 0) := by
      simpa using hsum.tendsto_atTop_zero.const_mul (c : ℝ)
    have ht := hA_tend.add hC_tend; rw [add_zero] at ht
    exact ht.congr fun N => by dsimp only [B, S, oddCSyrRatioTerm]; ring
  have hrel_tend : Tendsto (fun N : ℕ => E N / ((u N : ℝ) + (c : ℝ))) atTop (nhds 0) := by
    have hB0_pos : 0 < (u 0 : ℝ) + (c : ℝ) := by positivity
    have hB_ge : ∀ N : ℕ, (u 0 : ℝ) + (c : ℝ) ≤ B N := fun N => by
      induction N with
      | zero => simp [B, S, oddCSyrSum]
      | succ N ih => exact ih.trans (hB_mono_lt N).1
    have hdiff_tend : Tendsto (fun N : ℕ => (α - B N) / B N) atTop (nhds 0) := by
      have ht := (tendsto_const_nhds (x := α)).sub hB_tend
      rw [sub_self] at ht
      have hinv : Tendsto (fun N : ℕ => (B N)⁻¹) atTop (nhds α⁻¹) :=
        hB_tend.inv₀ (by
          have := (hB_ge 0).trans (hB_mono_lt 0).2.le; linarith)
      simpa [div_eq_mul_inv] using ht.mul hinv
    exact hdiff_tend.congr fun N => by
      have h2S : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
      have huc : (u N : ℝ) + (c : ℝ) ≠ 0 := by positivity
      have hdiff_α : α - B N = (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N := by
        dsimp only [B, E, R, oddCSyrRem]; field_simp [h2S, h3N]; ring
      rw [hdiff_α]; dsimp only [B]; field_simp [h2S, h3N, huc]
  have hpeak_tend : Tendsto (fun N : ℕ => (2 : ℝ) ^ oddCSyrExp hstep N / (u N : ℝ)) atTop (nhds 0) := by
    have hinv_u : Tendsto (fun N : ℕ => (1 : ℝ) / (u N : ℝ)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := odd_c_injective_tendsto_atTop hinj (Nat.ceil (1 / ε) + 1)
      refine ⟨N₀, fun N hN => ?_⟩
      have hgt : 1 / ε < (u N : ℝ) := by
        have h1 := Nat.le_ceil (1 / ε)
        have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (u N : ℝ) := by exact_mod_cast hN₀ N hN
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos (by exact_mod_cast (hodd N).1 : (0 : ℝ) < (u N : ℝ)))]
      exact (div_lt_iff₀ (by exact_mod_cast (hodd N).1 : (0 : ℝ) < (u N : ℝ))).mpr
        (by have := (div_lt_iff₀ hε).mp hgt; linarith)
    have hub : Tendsto (fun N : ℕ => (6 / (c : ℝ)) * (E N / ((u N : ℝ) + (c : ℝ))) +
        2 * ((1 : ℝ) / (u N : ℝ))) atTop (nhds 0) := by
      simpa using (hrel_tend.const_mul (6 / (c : ℝ))).add (hinv_u.const_mul 2)
    obtain ⟨N_c, hN_c⟩ := odd_c_injective_tendsto_atTop hinj c
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hub
    filter_upwards [eventually_ge_atTop N_c] with N hN
    have hc_le_u : (c : ℝ) ≤ (u N : ℝ) := by exact_mod_cast hN_c N hN
    have hEN_nn : 0 ≤ E N := by dsimp only [E]; linarith [hR_gt N]
    have hcapN : (2 : ℝ) ^ oddCSyrExp hstep N < 3 * E N / (c : ℝ) + 2 := by
      have hcN := hcap N; dsimp only [E]
      have heq : 3 * (R N - (c : ℝ)) / (c : ℝ) + 2 = 3 * R N / (c : ℝ) - 1 := by
        field_simp [hc_pos.ne']; ring
      linarith
    have huN_pos : (0 : ℝ) < (u N : ℝ) := lt_of_lt_of_le hc_pos hc_le_u
    have huc_pos : (0 : ℝ) < (u N : ℝ) + (c : ℝ) := by positivity
    have hrat : (3 * E N / (c : ℝ)) / (u N : ℝ) ≤
        (6 / (c : ℝ)) * (E N / ((u N : ℝ) + (c : ℝ))) := by
      have h1 : (3 * E N / (c : ℝ)) / (u N : ℝ) = (3 * E N) / ((c : ℝ) * (u N : ℝ)) := by ring
      have h2 : (6 / (c : ℝ)) * (E N / ((u N : ℝ) + (c : ℝ))) = (6 * E N) / ((c : ℝ) * ((u N : ℝ) + (c : ℝ))) := by
        field_simp [hc_pos.ne', huc_pos.ne']
      rw [h1, h2, div_le_div_iff₀ (mul_pos hc_pos huN_pos) (mul_pos hc_pos huc_pos)]
      nlinarith [mul_nonneg hc_pos.le hEN_nn]
    have h1 := div_le_div_of_nonneg_right hcapN.le huN_pos.le
    rw [add_div] at h1
    linarith [show 2 / (u N : ℝ) = 2 * ((1 : ℝ) / (u N : ℝ)) by ring]
  have hw_summ : Summable (fun t : ℕ => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) ∧
      ∑' t : ℕ, ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ)) ≤
        3 * α / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) := by
    let w : ℕ → ℝ := fun t => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))
    let f : ℕ → ℝ := fun t => (c : ℝ) * (2 : ℝ) ^ S t * ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / (3 : ℝ) ^ t
    have hw_nn : ∀ t : ℕ, 0 ≤ w t := fun t => div_nonneg (sub_nonneg.mpr (h2a_ge2 t)) (by positivity)
    have hB_ge : ∀ N : ℕ, (u 0 : ℝ) + (c : ℝ) ≤ B N := fun N => by
      induction N with
      | zero => simp [B, S, oddCSyrSum]
      | succ N ih => exact ih.trans (hB_mono_lt N).1
    have hB_tel : ∀ N : ℕ, B N = (u 0 : ℝ) + (c : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, f t := fun N => by
      induction N with
      | zero => simp [B, S, oddCSyrSum]
      | succ N ih =>
          rw [Finset.sum_range_succ]; have hd := hB_diff N
          have hfe : f N / 3 = (c : ℝ) * (2 : ℝ) ^ S N * ((2 : ℝ) ^ oddCSyrExp hstep N - 2) / (3 : ℝ) ^ (N + 1) := by
            dsimp only [f]; rw [pow_succ]; ring
          linarith
    have hw_part : ∀ N : ℕ, ∑ t ∈ Finset.range N, w t ≤ 3 * α / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) := fun N => by
      have hft_le : ∑ t ∈ Finset.range N, f t ≤ 3 * α := by
        linarith [(hB_mono_lt N).2, hB_tel N, show (0 : ℝ) ≤ (u 0 : ℝ) + (c : ℝ) by positivity]
      calc ∑ t ∈ Finset.range N, w t
          ≤ ∑ t ∈ Finset.range N, f t / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) :=
            Finset.sum_le_sum fun t _ => by
              have hfeq : f t = (c : ℝ) * B t * w t := by
                dsimp only [f, B, w]
                field_simp [(by positivity : (u t : ℝ) + (c : ℝ) ≠ 0), (by positivity : (3 : ℝ) ^ t ≠ 0)]
              rw [le_div_iff₀ (by positivity), hfeq, show w t * ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) =
                (c : ℝ) * ((u 0 : ℝ) + (c : ℝ)) * w t by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_ge t) hc_pos.le) (hw_nn t)
        _ = (∑ t ∈ Finset.range N, f t) / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) := (Finset.sum_div _ _ _).symm
        _ ≤ 3 * α / ((c : ℝ) * ((u 0 : ℝ) + (c : ℝ))) := div_le_div_of_nonneg_right hft_le (by positivity)
    have hs := summable_of_sum_range_le hw_nn hw_part
    exact ⟨hs, hs.tsum_le_of_sum_range_le hw_part⟩
  have hvalley : ∀ (N h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + c = 2 ^ h * q →
      let d := oddCSyrExp hstep (N + h - 1)
      2 ≤ d ∧
      (2 : ℝ) ^ (h - 1 + d) * E (N + h) =
        (3 : ℝ) ^ h * E N - (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
      ((2 : ℝ) / 3) ^ h * (c : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) < E N := by
    intro N h q hh1 hq_odd heq d
    have hch := fun j (hj : j < h) => odd_c_add_one_chain hc_odd hodd hstep N j h q hh1 hq_odd heq hj
    have hd2 : 2 ≤ d := by
      have h1 := (hch (h - 1) (by omega)).2.2 (by omega)
      have heq_idx : N + (h - 1) = N + h - 1 := by omega
      rwa [heq_idx] at h1
    have hcl : ∀ j : ℕ, j ≤ h - 1 →
        (2 : ℝ) ^ j * E (N + j) = (3 : ℝ) ^ j * E N := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
          have h1 := (hch j (by omega)).2.1 (by omega)
          have hr := hE_rec (N + j); rw [h1, pow_one] at hr
          calc (2 : ℝ) ^ (j + 1) * E (N + (j + 1))
              = (2 : ℝ) ^ j * (2 * E (N + j + 1)) := by rw [pow_succ, Nat.add_assoc]; ring
            _ = (2 : ℝ) ^ j * (3 * E (N + j)) := by congr 1; linarith
            _ = 3 * ((2 : ℝ) ^ j * E (N + j)) := by ring
            _ = (3 : ℝ) ^ (j + 1) * E N := by rw [ih (by omega), pow_succ]; ring
    have hpeak := hE_rec (N + h - 1)
    have hrew_n : N + h - 1 + 1 = N + h := by omega
    rw [hrew_n] at hpeak
    have hvid : (2 : ℝ) ^ (h - 1 + d) * E (N + h) =
        (3 : ℝ) ^ h * E N - (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by
      rw [pow_add, mul_assoc]
      change (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ oddCSyrExp hstep (N + h - 1) * E (N + h)) = _
      rw [hpeak, mul_sub,
        show (2 : ℝ) ^ (h - 1) * (3 * E (N + h - 1)) = 3 * ((2 : ℝ) ^ (h - 1) * E (N + h - 1)) by ring,
        show N + h - 1 = N + (h - 1) by omega, hcl (h - 1) le_rfl]
      rw [show (3 : ℝ) * ((3 : ℝ) ^ (h - 1) * E N) = (3 : ℝ) ^ h * E N by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hh1]]
      have hd_eq : oddCSyrExp hstep (N + (h - 1)) = d := by
        dsimp only [d]; congr 1; omega
      rw [hd_eq]; ring
    have hE_pos : 0 < E (N + h) := by dsimp only [E]; linarith [hR_gt (N + h)]
    have hlt_E : (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) < (3 : ℝ) ^ h * E N := by
      have : 0 < (2 : ℝ) ^ (h - 1 + d) * E (N + h) := by positivity
      linarith
    have hfac : (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) = (2 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) := by
      have h2h : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) := by
        calc (2 : ℝ) ^ h = (2 : ℝ) ^ ((h - 1) + 1) := by congr 1; omega
          _ = 2 * (2 : ℝ) ^ (h - 1) := by rw [pow_succ']
      have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        calc (2 : ℝ) ^ d = (2 : ℝ) ^ ((d - 1) + 1) := by congr 1; omega
          _ = 2 * (2 : ℝ) ^ (d - 1) := by rw [pow_succ']
      rw [h2h, h2d]; ring
    have hbound : ((2 : ℝ) / 3) ^ h * (c : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) < E N := by
      rw [div_pow, show (2 : ℝ) ^ h / (3 : ℝ) ^ h * (c : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) =
        ((c : ℝ) * ((2 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1))) / (3 : ℝ) ^ h by ring,
        div_lt_iff₀ (by positivity)]
      rw [show (c : ℝ) * ((2 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1)) =
        (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) by rw [← hfac]; ring]
      linarith [hlt_E]
    exact ⟨hd2, hvid, hbound⟩
  exact ⟨hR_gt, hR_rec, hE_rec, hcap, hB_diff, hB_mono_lt, hB_tend, hrel_tend, hpeak_tend,
    hw_summ, hvalley, odd_c_recip_rem_not_summable hc_odd hodd hstep hsum⟩

/-! ## 4. Principal Declaration `#241` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#241` (`0` Axioms, Unconditional Wall-2 Odd-`c` `3R - c` Cascade):**
Removes `TaoAlmostAllArbitrarilySmall` and `β = 1` completely from the carry-product lock,
all-moment Mahler convergence, real `3R - c` remainder cascade, monotone bracket `B_N ↑ α_c`,
vanishing relative excess, summable weighted peak-drop series, odd-`c` valley-to-valley climb
identity, and divergent `∑ 1 / R_t` for every odd `c ≥ 1` with `3 ∤ c`. -/
theorem odd_c_unconditional_archimedean_remainder_core :
    (∀ (c : ℕ) (u : ℕ → ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
      ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
      (∃ C : ℝ, 0 < C ∧
        let K_c : ℝ := Real.exp (((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C))
        (∀ N : ℕ,
          (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) ≤ (u N : ℝ) ∧
          (u N : ℝ) ≤ K_c * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N)) ∧
        (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) ∧
        (∀ p : ℕ, Summable (fun t : ℕ =>
          (Real.log (u t : ℝ)) ^ p * ((2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t)))) ∧
      (let S := oddCSyrSum hstep
       let α := oddCSyrAlpha c hstep
       let R := oddCSyrRem c hstep
       let E : ℕ → ℝ := fun N => R N - (c : ℝ)
       let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + (c : ℝ)) / (3 : ℝ) ^ N
       (∀ N : ℕ, (c : ℝ) < R N) ∧
       (∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N * R (N + 1) = 3 * R N - (c : ℝ)) ∧
       (∀ N : ℕ, (2 : ℝ) ^ oddCSyrExp hstep N < 3 * R N / (c : ℝ) - 1) ∧
       (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
       Tendsto B atTop (nhds α) ∧
       Tendsto (fun N : ℕ => E N / ((u N : ℝ) + (c : ℝ))) atTop (nhds 0) ∧
       Tendsto (fun N : ℕ => (2 : ℝ) ^ oddCSyrExp hstep N / (u N : ℝ)) atTop (nhds 0) ∧
       Summable (fun t : ℕ => ((2 : ℝ) ^ oddCSyrExp hstep t - 2) / ((u t : ℝ) + (c : ℝ))) ∧
       (∀ (N h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + c = 2 ^ h * q →
         let d := oddCSyrExp hstep (N + h - 1)
         2 ≤ d ∧
         (2 : ℝ) ^ (h - 1 + d) * E (N + h) =
           (3 : ℝ) ^ h * E N - (c : ℝ) * (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
         ((2 : ℝ) / 3) ^ h * (c : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) < E N) ∧
       ¬ Summable (fun t : ℕ => (1 : ℝ) / R t))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨fun c u hc hc3 hodd hinj hstep => ?_, ⟨false, rfl⟩⟩
  obtain ⟨C, hC, hsand, hdiv, _, hlog⟩ :=
    odd_c_unconditional_carry_lock_and_log_moment_mahler_series hc hc3 hodd hinj hstep
  obtain ⟨hR, hrec, _, hcap, _, hBm, hBt, hrel, hpk, hws, hval, hns⟩ :=
    odd_c_unconditional_archimedean_3R_minus_c_cascade hc hc3 hodd hinj hstep
  exact ⟨⟨C, hC, hsand, hdiv, hlog⟩, hR, hrec, hcap, hBm, hBt, hrel, hpk, hws.1, hval, hns⟩

end

end PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore

-- APAF Bioinformatics | OddCUnconditionalArchimedeanRemainderCore.lean | Approved | 2026-12-24
