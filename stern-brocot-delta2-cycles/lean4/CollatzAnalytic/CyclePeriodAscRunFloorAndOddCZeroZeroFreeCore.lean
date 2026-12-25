/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CyclePeriodAscRunFloorBase
import CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Universal Cycle Circuit-Count Floor & Odd-`c` All-`d` `00`-Free Finiteness (`#640`)

Bundles Pillar 1 (`CyclePeriodAscRunFloorBase`, `0` axioms) with Pillar 2 (all positive odd `c ≥ 1`,
`d ≥ 1` `00`-free Wu `κ = 9` height bound and conditional `#598` finiteness, plus `3x + 5@23` and
`3x - 1@5` witnesses; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
open CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
open CollatzAnalytic.CyclePeriodAscRunFloorBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.TwoLogWuPadeKappa9

private lemma pairExpN_succ_loc2 (L M : ℕ → ℕ) (j : ℕ) :
    pairExpN L M (j + 1) = pairExpN L M j + L j + M j := by
  unfold pairExpN; rw [Finset.sum_range_succ]; omega

private lemma pairExpS_succ_loc2 (L M : ℕ → ℕ) (j : ℕ) :
    pairExpS L M (j + 1) = pairExpS L M j + L j + 2 * M j := by
  unfold pairExpS; rw [Finset.sum_range_succ]; omega

private lemma pairExpS_ge_L0_loc2 (L M : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    L 0 ≤ pairExpS L M j :=
  (by simp [pairExpS] : L 0 ≤ pairExpS L M 1).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hj))

/-- **Unconditional `0`-Axiom Odd-`c` Wu `κ = 9` Height Bound on Closed `d`-Pair `00`-Free Cycles.** -/
theorem zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c :
    ∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (c : ℤ) (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ c → 1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → 1 ≤ x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((pairExpS L M d + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨2 * max 2 (2 * C₉), by positivity, fun c d L M x hc hd hL hM hcyc hmin hx0 hpair => ?_⟩
  set S := pairExpS L M d
  set N := pairExpN L M d
  have htel_suf : ∀ (k : ℕ), k ≤ d →
      (2 : ℤ) ^ (S - pairExpS L M k) * (x d + c) =
        (3 : ℤ) ^ (N - pairExpN L M k) * (x k + c) +
          ∑ j ∈ Finset.Ico k d,
            2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j - pairExpS L M k + L j) *
                ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
    have hdown : ∀ r : ℕ, r ≤ d →
        (2 : ℤ) ^ (S - pairExpS L M (d - r)) * (x d + c) =
          (3 : ℤ) ^ (N - pairExpN L M (d - r)) * (x (d - r) + c) +
            ∑ j ∈ Finset.Ico (d - r) d,
              2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (d - r) + L j) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := fun r => by
      induction r with
      | zero => intro _; simp [S, N]
      | succ r ih =>
          intro hr
          set k := d - (r + 1)
          have hk1 : k + 1 = d - r := by dsimp [k]; omega
          have hlt : k < d := by dsimp [k]; omega
          have hs1 : pairExpS L M (k + 1) = pairExpS L M k + (L k + 2 * M k) := by
            rw [pairExpS_succ_loc2]; omega
          have hn1 : pairExpN L M (k + 1) = pairExpN L M k + (L k + M k) := by
            rw [pairExpN_succ_loc2]; omega
          have hs2 : pairExpS L M (k + 1) ≤ S :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
          have hn2 : pairExpN L M (k + 1) ≤ N :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
          have hih := ih (by omega); rw [← hk1] at hih
          have hmul := congrArg ((2 : ℤ) ^ (L k + 2 * M k) * ·) hih
          rw [← mul_assoc, ← pow_add, show (L k + 2 * M k) + (S - pairExpS L M (k + 1)) =
            S - pairExpS L M k by omega] at hmul
          rw [show (2 : ℤ) ^ (L k + 2 * M k) *
                ((3 : ℤ) ^ (N - pairExpN L M (k + 1)) * (x (k + 1) + c) +
                  ∑ j ∈ Finset.Ico (k + 1) d,
                    2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                      (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) *
                        ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) =
              (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                ((2 : ℤ) ^ (L k + 2 * M k) * (x (k + 1) + c)) +
              ∑ j ∈ Finset.Ico (k + 1) d,
                (2 : ℤ) ^ (L k + 2 * M k) *
                  (2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                    (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) *
                      ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) by rw [mul_add, Finset.mul_sum]; ring,
            hpair k hlt] at hmul
          rw [show (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                ((3 : ℤ) ^ (L k + M k) * (x k + c) + 2 * c * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) =
              (3 : ℤ) ^ (N - pairExpN L M k) * (x k + c) +
                (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                  (2 * c * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) by
            rw [mul_add, ← mul_assoc, ← pow_add, show (N - pairExpN L M (k + 1)) + (L k + M k) =
              N - pairExpN L M k by omega]] at hmul
          rw [Finset.sum_eq_sum_Ico_succ_bot hlt, Nat.sub_self, zero_add, hmul, add_assoc]
          congr 1
          rw [show (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
              (2 * c * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) =
              2 * c * (3 : ℤ) ^ (N - pairExpN L M (k + 1)) * (2 : ℤ) ^ L k *
                ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k) by ring]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle_j : pairExpS L M (k + 1) ≤ pairExpS L M j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hj).1)
          have hsp_j : (L k + 2 * M k) + (pairExpS L M j - pairExpS L M (k + 1) + L j) =
              pairExpS L M j - pairExpS L M k + L j := by omega
          calc (2 : ℤ) ^ (L k + 2 * M k) * (2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j))
              = 2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                  ((2 : ℤ) ^ (L k + 2 * M k) * (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j)) *
                    ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by ring
            _ = _ := by rw [← pow_add, hsp_j]
    intro k hk; simpa [show d - (d - k) = k by omega] using hdown (d - k) (by omega)
  have h3_le_2 : ∀ k ≤ d, (3 : ℤ) ^ (N - pairExpN L M k) ≤ (2 : ℤ) ^ (S - pairExpS L M k) := by
    intro k hk
    by_cases hkd : k = d
    · subst hkd; simp [S, N]
    · have hk_lt : k < d := by omega
      have htel := htel_suf k hk; rw [hcyc] at htel
      have hpos_s : 0 < ∑ j ∈ Finset.Ico k d,
          2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j - pairExpS L M k + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) :=
        Finset.sum_pos (fun j hj => by
          have h43 : (3 : ℤ) ^ M j < (4 : ℤ) ^ M j :=
            pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM j (Finset.mem_Ico.mp hj).2; omega)
          exact mul_pos (mul_pos (mul_pos (by omega) (by positivity)) (by positivity)) (by linarith))
          ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk_lt⟩⟩
      have hxk : x 0 + c ≤ x k + c := by linarith [hmin k hk_lt]
      exact (lt_of_mul_lt_mul_right
        (by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (N - pairExpN L M k)] :
          (3 : ℤ) ^ (N - pairExpN L M k) * (x 0 + c) < (2 : ℤ) ^ (S - pairExpS L M k) * (x 0 + c))
        (by omega : 0 ≤ x 0 + c)).le
  have hfull := htel_suf 0 (Nat.zero_le d)
  simp only [show pairExpS L M 0 = 0 by simp [pairExpS],
    show pairExpN L M 0 = 0 by simp [pairExpN],
    Nat.sub_zero, show Finset.Ico 0 d = Finset.range d by ext; simp] at hfull
  rw [hcyc] at hfull
  have hsum_le : (∑ j ∈ Finset.range d,
      2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
        ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) ≤ 2 * c * (d : ℤ) * (2 : ℤ) ^ S := by
    calc _ ≤ ∑ _j ∈ Finset.range d, c * (2 : ℤ) ^ (S + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            have h32 := h3_le_2 (j + 1) (by omega)
            have h43 : (4 : ℤ) ^ M j - (3 : ℤ) ^ M j ≤ (4 : ℤ) ^ M j := by
              linarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) (M j)]
            have hSsp : S - pairExpS L M (j + 1) + (pairExpS L M j + L j + 2 * M j) = S := by
              have hs1 := pairExpS_succ_loc2 L M j
              have hs2 : pairExpS L M (j + 1) ≤ S :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
              omega
            calc 2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)
                ≤ 2 * c * (2 : ℤ) ^ (S - pairExpS L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
                    (4 : ℤ) ^ M j :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 (by omega))
                    (by positivity)) h43 (by
                      have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 3) (by norm_num : (3 : ℤ) ≤ 4) (M j)
                      linarith) (by positivity)
              _ = c * (2 * (2 : ℤ) ^ (S - pairExpS L M (j + 1) + (pairExpS L M j + L j + 2 * M j))) := by
                    rw [show (4 : ℤ) ^ M j = (2 : ℤ) ^ (2 * M j) by rw [pow_mul]; norm_num,
                      pow_add, pow_add]; ring
              _ = c * (2 : ℤ) ^ (S + 1) := by rw [hSsp, pow_succ']
      _ = 2 * c * (d : ℤ) * (2 : ℤ) ^ S := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; ring
  have hlt_SN : (3 : ℤ) ^ N < (2 : ℤ) ^ S := by
    have hpos_s : 0 < ∑ j ∈ Finset.range d, 2 * c * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
        (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) :=
      Finset.sum_pos (fun j hj => by
        have h43 : (3 : ℤ) ^ M j < (4 : ℤ) ^ M j :=
          pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM j (Finset.mem_range.mp hj); omega)
        exact mul_pos (mul_pos (mul_pos (by omega) (by positivity)) (by positivity)) (by linarith))
        ⟨0, Finset.mem_range.mpr hd⟩
    exact lt_of_mul_lt_mul_right (by linarith) (by omega : 0 ≤ x 0 + c)
  have hS_ge1 : 1 ≤ S := by have h0 := pairExpS_ge_L0_loc2 L M hd; have := hL 0 hd; omega
  have hN_le_S : N ≤ S := Finset.sum_le_sum fun j _ => by omega
  have hgap := wu_kappa9_two_pow_sub_three_pow_shared hC9_pos hmeas hS_ge1 hN_le_S hlt_SN
  have hub_R : ((2 : ℝ) ^ S - (3 : ℝ) ^ N) * (x 0 + c : ℝ) ≤ 2 * (c : ℝ) * (d : ℝ) * (2 : ℝ) ^ S := by
    exact_mod_cast (by linarith : ((2 : ℤ) ^ S - (3 : ℤ) ^ N) * (x 0 + c) ≤ 2 * c * (d : ℤ) * (2 : ℤ) ^ S)
  have h1 := (mul_le_mul_of_nonneg_right hgap (by exact_mod_cast (by omega : 0 ≤ x 0 + c))).trans hub_R
  have hden_pos : 0 < max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
  rw [show max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) *
      ((2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) * (x 0 + c : ℝ)) =
      (2 : ℝ) ^ S * (x 0 + c : ℝ) by field_simp [hden_pos.ne']] at h2
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hsimp : (x 0 + c : ℝ) ≤ 2 * max 2 (2 * C₉) * (c : ℝ) * (d : ℝ) * (S : ℝ) ^ (9 : ℕ) := by nlinarith
  exact hsimp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast Nat.le_succ S) 9) (by positivity))

private lemma pair_small_step_bound_c {c : ℤ} {Lj Mj : ℕ} {xj xj1 : ℤ} {b : ℕ}
    (hc : 1 ≤ c) (_hb : 1 ≤ b) (_hL : 1 ≤ Lj) (_hM : 1 ≤ Mj) (_hxj_gt : c < xj) (hxj1_gt : c < xj1)
    (hxj_le : xj + c ≤ (b : ℤ)) (hdvd : (2 : ℤ) ^ Lj ∣ (xj + c))
    (hpair : (2 : ℤ) ^ (Lj + 2 * Mj) * (xj1 + c) =
      (3 : ℤ) ^ (Lj + Mj) * (xj + c) + 2 * c * (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj - (3 : ℤ) ^ Mj)) :
    Lj + 2 * Mj ≤ 3 * b ^ 2 ∧ xj1 + c ≤ ((b ^ 2 + 2 * c.toNat : ℕ) : ℤ) := by
  have h2L_le : (2 : ℤ) ^ Lj ≤ xj + c := Int.le_of_dvd (by omega) hdvd
  have hL_le : Lj ≤ b := by
    have hlt : (Lj : ℤ) < (2 : ℤ) ^ Lj := by exact_mod_cast (Nat.lt_two_pow_self (n := Lj))
    exact_mod_cast (by linarith : (Lj : ℤ) ≤ (b : ℤ))
  rcases hdvd with ⟨qj, hqj⟩
  have hqj_pos : 1 ≤ qj := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) Lj]
  have hdiv4 : (4 : ℤ) ^ Mj * (xj1 - c) = (3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2 * c) := by
    have h2m : (2 : ℤ) ^ (Lj + 2 * Mj) = (2 : ℤ) ^ Lj * (4 : ℤ) ^ Mj := by
      rw [pow_add, pow_mul]; norm_num
    have h3m : (3 : ℤ) ^ (Lj + Mj) = (3 : ℤ) ^ Lj * (3 : ℤ) ^ Mj := by rw [pow_add]
    have heq : (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj * (xj1 - c)) =
        (2 : ℤ) ^ Lj * ((3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2 * c)) := by
      rw [hqj, h2m, h3m] at hpair; linarith
    exact mul_left_cancel₀ (pow_pos (by norm_num : (0 : ℤ) < 2) Lj).ne' heq
  have hxp_gt : 2 * c < (3 : ℤ) ^ Lj * qj := by
    have hpos_l : 0 < (4 : ℤ) ^ Mj * (xj1 - c) := mul_pos (by positivity) (by omega)
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) Mj]
  have hxp_le : (3 : ℤ) ^ Lj * qj ≤ (b : ℤ) ^ 2 := by
    have h32 : (3 : ℤ) ^ Lj ≤ (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj := by
      have h : (3 : ℤ) ^ Lj ≤ (4 : ℤ) ^ Lj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rwa [show (4 : ℤ) ^ Lj = (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj by rw [← mul_pow]; norm_num] at h
    have h1 : (3 : ℤ) ^ Lj * qj ≤ (2 : ℤ) ^ Lj * (xj + c) := by nlinarith [hqj]
    nlinarith
  have h3M_le : (3 : ℤ) ^ Mj ≤ (3 : ℤ) ^ Lj * qj - 2 * c := by
    have hcop : IsCoprime ((3 : ℤ) ^ Mj) ((4 : ℤ) ^ Mj) := (by decide : IsCoprime (3 : ℤ) 4).pow
    have h4 : (4 : ℤ) ^ Mj ∣ ((3 : ℤ) ^ Lj * qj - 2 * c) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨xj1 - c, by linarith⟩
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (Int.le_of_dvd (by omega) h4)
  have hM_le : Mj ≤ b ^ 2 := by
    have hlt : (Mj : ℤ) < (3 : ℤ) ^ Mj := by
      have h1 : Mj < 2 ^ Mj := Nat.lt_two_pow_self
      have h2 : 2 ^ Mj ≤ 3 ^ Mj := Nat.pow_le_pow_left (by decide) _
      exact_mod_cast (by omega : Mj < 3 ^ Mj)
    exact_mod_cast (by linarith : (Mj : ℤ) ≤ (b : ℤ) ^ 2)
  have hx1_le : xj1 - c ≤ (3 : ℤ) ^ Lj * qj - 2 * c := by
    have h34 : (3 : ℤ) ^ Mj ≤ (4 : ℤ) ^ Mj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 4) Mj]
  have hc_nat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  refine ⟨by nlinarith, ?_⟩
  push_cast; rw [hc_nat]; linarith

private lemma poly_18_div_two_pow_tendsto_zero_loc (K : ℝ) :
    Tendsto (fun S : ℕ =>
      K * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) / (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)))
      atTop (nhds 0) := by
  set c : ℝ := (3 / 4 : ℝ) * Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (18 : ℕ) * Real.exp (-(c * (n : ℝ)))) atTop (nhds 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 18).comp
      (tendsto_id.const_mul_atTop hc)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (c ^ (18 : ℕ))⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, id_eq]
    rw [mul_pow c (n : ℝ), ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 18 hc.ne'), one_mul]
  have hshift := (hbase.comp (tendsto_add_atTop_nat 1)).const_mul (K * Real.exp c)
  rw [mul_zero] at hshift
  refine hshift.congr fun S => ?_
  simp only [Function.comp_apply]
  have hpw : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) = Real.exp (c * (S : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp [c]; congr 1; ring
  rw [hpw, div_eq_mul_inv, ← Real.exp_neg,
    show -(c * ((S + 1 : ℕ) : ℝ)) = -c + -(c * (S : ℝ)) by push_cast; ring, Real.exp_add]
  rw [show K * Real.exp c * (((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) * (Real.exp (-c) * Real.exp (-(c * (S : ℝ))))) =
    K * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) * Real.exp (-(c * (S : ℝ))) * (Real.exp c * Real.exp (-c)) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **All-`d`, Positive Odd-`c` `00`-Free Cycle Finiteness (Conditional on `#598` Schlickewei).** -/
private lemma gr_rpow_simplify_loc {T : ℕ} {q₀ q_d C_s : ℝ} (hqd : 0 ≤ q_d)
    (hgr : (2 : ℝ) ^ T ≤ C_s * q₀ * ((2 : ℝ) ^ T * q_d) ^ (1 / 4 : ℝ)) :
    (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) ≤ C_s * q₀ * q_d ^ (1 / 4 : ℝ) := by
  have h1 : (2 : ℝ) ^ (T : ℝ) = (2 : ℝ) ^ T := Real.rpow_natCast 2 T
  rw [← h1, Real.mul_rpow (by positivity) hqd] at hgr
  have hsplit : (2 : ℝ) ^ (T : ℝ) = (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hq_pow : ((2 : ℝ) ^ (T : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  rw [hq_pow, hsplit] at hgr
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by positivity
  nlinarith

private lemma s_pow_mul_loc {S T : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h2S_le : (2 : ℝ) ^ S ≤ X * (2 : ℝ) ^ T) :
    (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤ X ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) := by
  have hp := Real.rpow_le_rpow (by positivity) h2S_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rwa [Real.mul_rpow hX (by positivity),
    ← Real.rpow_natCast 2 S, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast 2 T, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (S : ℝ), mul_comm (T : ℝ)] at hp

theorem zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei_odd_c
    (hsch : SchlickeweiSAdicSubspaceProp) (c : ℤ) (hc : 1 ≤ c) (_hc_odd : c % 2 = 1)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (S_star X_star : ℕ),
      ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
        (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) →
        x 0 % 2 = 1 → c < x 0 →
        x 0 + c = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ) := by
  obtain ⟨C_wu, _, hwu⟩ := zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c
  have hcs_ne : altTwoCoeffsC c d ≠ [] := by
    intro h; have := congrArg List.length h
    unfold altTwoCoeffsC at this; rw [List.length_map, altTwoCoeffs_length] at this
    simp at this; omega
  have hcs_nz : ∀ z ∈ altTwoCoeffsC c d, z ≠ 0 := by
    intro z hz; unfold altTwoCoeffsC at hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact mul_ne_zero (by omega) (altTwoCoeffs_ne_zero d a ha)
  have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  obtain ⟨C_s, hCs_pos, hbd⟩ := schlickewei_discharges_ordered_slack_system hsch
    (altTwoCoeffsC c d) 0 (4 * (c : ℝ)) (1 / 4) hcs_ne hcs_nz (by linarith) (by norm_num)
  set K_poly : ℝ := (C_s + 1) * (C_wu * (c : ℝ) * (d : ℝ) + 1) ^ (2 : ℕ)
  have htend := poly_18_div_two_pow_tendsto_zero_loc K_poly
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨S_lim, hS_lim⟩ := htend 1 one_pos
  set B₀ : ℕ := Nat.ceil C_s + 2 * c.toNat + 2
  let stepCap : ℕ → ℕ := fun k => Nat.iterate (fun b => b ^ 2 + 2 * c.toNat) k B₀
  have hstepCap_pos : ∀ k : ℕ, 1 ≤ stepCap k := fun k => by
    induction k with
    | zero => dsimp [stepCap, B₀]; omega
    | succ k _ =>
        change 1 ≤ Nat.iterate (fun b => b ^ 2 + 2 * c.toNat) (k + 1) B₀
        rw [Function.iterate_succ_apply']; change 1 ≤ (stepCap k) ^ 2 + 2 * c.toNat; nlinarith
  set S_small : ℕ := ∑ j ∈ Finset.range d, 3 * (stepCap j) ^ 2
  set S_star : ℕ := max S_lim S_small
  set X_star : ℕ := Nat.ceil (C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ)) + Nat.ceil C_s + 1
  refine ⟨S_star, X_star, fun L M x q₀ hL hM hdvd_L hcyc hmin hx0_odd hx0_gtc hq0_eq hq0_odd hq0_pos hpair => ?_⟩
  set S := pairExpS L M d
  have hx0_pos : 1 ≤ x 0 := by omega
  have hx_wu : (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((S + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hwu c d L M x hc hd hL hM hcyc hmin hx0_pos hpair
  have hS_le : S ≤ S_star := by
    by_contra hgt; push Not at hgt
    have hS_big : S_lim ≤ S := le_trans (le_max_left _ _) hgt.le
    have hS_not_sm : S_small < S := lt_of_le_of_lt (le_max_right _ _) hgt
    obtain ⟨hT_ge1, hqd_abs, hcm, hsl, hE0, hsys⟩ :=
      zeroZeroFree_chain_ordered_unit_system_c hc hd hL hM
        (by have := hcyc; rw [this]; omega) (by rw [hcyc]; omega) hq0_eq hq0_pos hpair
    set T : ℕ := S - L 0 + 1
    set q_d : ℤ := (x d + c) / 2
    set X₀ : ℤ := (3 : ℤ) ^ pairExpN L M d * q₀
    have hX0_odd : X₀ % 2 = 1 := by
      have h3p : ∀ n : ℕ, ((3 : ℤ) ^ n) % 2 = 1 := fun n => by
        induction n with | zero => norm_num | succ n ih => rw [pow_succ']; omega
      dsimp only [X₀]; rw [Int.mul_emod, h3p, hq0_odd]; norm_num
    have hqd_ge1 : 1 ≤ q_d := by dsimp [q_d]; rw [hcyc]; omega
    have hqd_eq : 2 * q_d = x d + c := by dsimp [q_d]; rw [hcyc]; omega
    have hts_bd : ∀ t ∈ zeroZeroFreeTermsC c L M d,
        |(t.eval : ℝ)| ≤ (4 * (c : ℝ)) * (2 : ℝ) ^ T * |(q_d : ℝ)| := by
      intro t ht
      unfold zeroZeroFreeTermsC at ht
      rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
      have htel_j : ∀ k ≤ d,
          (3 : ℤ) ^ (pairExpN L M d - pairExpN L M k) ≤ (2 : ℤ) ^ (S - pairExpS L M k) := by
        intro k hk
        have hsub : ∀ r : ℕ, r ≤ d →
            (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (d - r)) * (x (d - r) + c) ≤
              (2 : ℤ) ^ (S - pairExpS L M (d - r)) * (x d + c) := fun r => by
          induction r with
          | zero => intro _; simp [S]
          | succ r ih =>
              intro hr
              set m := d - (r + 1)
              have hm1 : m + 1 = d - r := by dsimp [m]; omega
              have hmlt : m < d := by dsimp [m]; omega
              have hih := ih (by omega); rw [← hm1] at hih
              have hs1 := pairExpS_succ_loc2 L M m
              have hn1 := pairExpN_succ_loc2 L M m
              have hs2 : pairExpS L M (m + 1) ≤ S := Finset.sum_le_sum_of_subset (Finset.range_mono hmlt)
              have hn2 : pairExpN L M (m + 1) ≤ pairExpN L M d := Finset.sum_le_sum_of_subset (Finset.range_mono hmlt)
              have h43 : (3 : ℤ) ^ M m ≤ (4 : ℤ) ^ M m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
              have hp_le : (3 : ℤ) ^ (L m + M m) * (x m + c) ≤ (2 : ℤ) ^ (L m + 2 * M m) * (x (m + 1) + c) := by
                have := hpair m hmlt
                have hnn : 0 ≤ 2 * c * (2 : ℤ) ^ L m * ((4 : ℤ) ^ M m - (3 : ℤ) ^ M m) :=
                  mul_nonneg (by positivity) (by linarith)
                linarith
              calc (3 : ℤ) ^ (pairExpN L M d - pairExpN L M m) * (x m + c)
                  = (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (m + 1)) * ((3 : ℤ) ^ (L m + M m) * (x m + c)) := by
                    rw [← mul_assoc, ← pow_add, show pairExpN L M d - pairExpN L M (m + 1) + (L m + M m) =
                      pairExpN L M d - pairExpN L M m by omega]
                _ ≤ (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (m + 1)) * ((2 : ℤ) ^ (L m + 2 * M m) * (x (m + 1) + c)) :=
                    mul_le_mul_of_nonneg_left hp_le (by positivity)
                _ = (2 : ℤ) ^ (L m + 2 * M m) * ((3 : ℤ) ^ (pairExpN L M d - pairExpN L M (m + 1)) * (x (m + 1) + c)) := by ring
                _ ≤ (2 : ℤ) ^ (L m + 2 * M m) * ((2 : ℤ) ^ (S - pairExpS L M (m + 1)) * (x d + c)) :=
                    mul_le_mul_of_nonneg_left hih (by positivity)
                _ = (2 : ℤ) ^ (S - pairExpS L M m) * (x d + c) := by
                    rw [← mul_assoc, ← pow_add, show L m + 2 * M m + (S - pairExpS L M (m + 1)) =
                      S - pairExpS L M m by omega]
        have h := hsub (d - k) (by omega); simp only [show d - (d - k) = k by omega] at h
        have hx_ge : x d + c ≤ x k + c := by
          by_cases hkd : k = d
          · rw [hkd]
          · rw [hcyc]; linarith [hmin k (by omega)]
        have hpos_xd : 0 < x d + c := by rw [hcyc]; omega
        have hmul_le : (3 : ℤ) ^ (pairExpN L M d - pairExpN L M k) * (x d + c) ≤
            (2 : ℤ) ^ (S - pairExpS L M k) * (x d + c) :=
          (mul_le_mul_of_nonneg_left hx_ge (by positivity)).trans h
        exact le_of_mul_le_mul_right hmul_le hpos_xd
      have h4_bd : |(t0.eval : ℝ)| ≤ 4 * (2 : ℝ) ^ T * |(q_d : ℝ)| := by
        unfold zeroZeroFreeTerms at ht0
        rcases List.mem_flatMap.mp ht0 with ⟨j, hj, htm⟩
        have hjd : j < d := List.mem_range.mp hj
        have hL0_le : L 0 ≤ S := pairExpS_ge_L0_loc2 L M hd
        have h2T_ge : (2 : ℝ) ^ (S - L 0) ≤ (2 : ℝ) ^ T * |(q_d : ℝ)| := by
          rw [abs_of_pos (by exact_mod_cast (by omega : 0 < q_d))]
          have h1 : (2 : ℝ) ^ (S - L 0) ≤ (2 : ℝ) ^ T :=
            pow_le_pow_right₀ (by norm_num) (by dsimp [T]; omega)
          have h2 : (1 : ℝ) ≤ (q_d : ℝ) := by exact_mod_cast hqd_ge1
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) T]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
        rcases htm with rfl | rfl
        · have hL0j : L 0 ≤ pairExpS L M j + L j := by
            cases j with
            | zero => simp [pairExpS]
            | succ j' => have := pairExpS_ge_L0_loc2 L M (by omega : 1 ≤ j' + 1); omega
          have h32 := htel_j (j + 1) (by omega)
          have hNsp : pairExpN L M d - pairExpN L M j - L j =
              (pairExpN L M d - pairExpN L M (j + 1)) + M j := by
            have := pairExpN_succ_loc2 L M j
            have : pairExpN L M (j + 1) ≤ pairExpN L M d := Finset.sum_le_sum_of_subset (Finset.range_mono hjd); omega
          have hSsp : (S - pairExpS L M (j + 1)) + 2 * M j + (pairExpS L M j + L j - L 0) = S - L 0 := by
            have := pairExpS_succ_loc2 L M j
            have : pairExpS L M (j + 1) ≤ S := Finset.sum_le_sum_of_subset (Finset.range_mono hjd); omega
          have hval : |OrderedUnitTerm.eval (OrderedUnitTerm.mk (-2) (pairExpN L M d - pairExpN L M j - L j)
              (pairExpS L M j + L j - L 0))| ≤ 2 * (2 : ℤ) ^ (S - L 0) := by
            dsimp only [OrderedUnitTerm.eval]
            have hneg : (-2 : ℤ) * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M j - L j) *
                (2 : ℤ) ^ (pairExpS L M j + L j - L 0) ≤ 0 := by
              nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (pairExpN L M d - pairExpN L M j - L j),
                pow_pos (by norm_num : (0 : ℤ) < 2) (pairExpS L M j + L j - L 0)]
            rw [abs_of_nonpos hneg]
            have h3M : (3 : ℤ) ^ M j ≤ (2 : ℤ) ^ (2 * M j) := by
              rw [pow_mul]; norm_num; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have hp : (3 : ℤ) ^ (pairExpN L M d - pairExpN L M j - L j) * (2 : ℤ) ^ (pairExpS L M j + L j - L 0) ≤
                (2 : ℤ) ^ (S - L 0) := by
              rw [hNsp, pow_add, ← hSsp, pow_add, pow_add]
              exact mul_le_mul_of_nonneg_right (mul_le_mul h32 h3M (by positivity) (by positivity)) (by positivity)
            linarith
          have hcast : |(OrderedUnitTerm.eval (OrderedUnitTerm.mk (-2) (pairExpN L M d - pairExpN L M j - L j)
              (pairExpS L M j + L j - L 0)) : ℝ)| ≤ 2 * (2 : ℝ) ^ (S - L 0) := by exact_mod_cast hval
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (S - L 0) := by positivity
          linarith [hcast, h2T_ge, h2nn]
        · have h32 := htel_j (j + 1) (by omega)
          have hL0j1 : L 0 ≤ pairExpS L M (j + 1) := pairExpS_ge_L0_loc2 L M (by omega)
          have hSsp : (S - pairExpS L M (j + 1)) + (pairExpS L M (j + 1) - L 0) = S - L 0 := by
            have : pairExpS L M (j + 1) ≤ S := Finset.sum_le_sum_of_subset (Finset.range_mono hjd); omega
          have hval : |OrderedUnitTerm.eval (OrderedUnitTerm.mk 2 (pairExpN L M d - pairExpN L M (j + 1))
              (pairExpS L M (j + 1) - L 0))| ≤ 2 * (2 : ℤ) ^ (S - L 0) := by
            dsimp only [OrderedUnitTerm.eval]
            rw [abs_of_nonneg (by positivity)]
            have hp : (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M (j + 1) - L 0) ≤
                (2 : ℤ) ^ (S - L 0) := by
              rw [← hSsp, pow_add]; exact mul_le_mul_of_nonneg_right h32 (by positivity)
            linarith
          have hcast : |(OrderedUnitTerm.eval (OrderedUnitTerm.mk 2 (pairExpN L M d - pairExpN L M (j + 1))
              (pairExpS L M (j + 1) - L 0)) : ℝ)| ≤ 2 * (2 : ℝ) ^ (S - L 0) := by exact_mod_cast hval
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (S - L 0) := by positivity
          linarith [hcast, h2T_ge, h2nn]
      have hmul : OrderedUnitTerm.eval (OrderedUnitTerm.mk (c * t0.coeff) t0.e t0.E) = c * t0.eval := by
        dsimp only [OrderedUnitTerm.eval]; ring
      rw [hmul, Int.cast_mul, abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < c))]
      have := mul_le_mul_of_nonneg_left h4_bd (by exact_mod_cast (by omega : 0 ≤ c) : (0 : ℝ) ≤ (c : ℝ))
      linarith
    have hdec := hbd T X₀ q_d q₀ (zeroZeroFreeTermsC c L M d)
      hT_ge1 hX0_odd (by rw [abs_of_nonneg (by omega)]; exact hq0_pos) hqd_abs
      ⟨pairExpN L M d, rfl⟩ hcm hsl hE0 hsys hts_bd
    rcases hdec with ⟨hl, hcol⟩ | hgr
    · exfalso
      have hE_lt : ((zeroZeroFreeTermsC c L M d)[(zeroZeroFreeTermsC c L M d).length - 1]'hl).E < T :=
        isOrderedSlack_E_lt_T hsl _ hl
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (T - ((zeroZeroFreeTermsC c L M d)[(zeroZeroFreeTermsC c L M d).length - 1]'hl).E) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (T - ((zeroZeroFreeTermsC c L M d)[(zeroZeroFreeTermsC c L M d).length - 1]'hl).E) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have hqd_posR : (0 : ℝ) < (q_d : ℝ) := by exact_mod_cast (by omega : 0 < q_d)
      rw [abs_of_pos hqd_posR] at hcol
      have hxd_eqR : (x 0 + c : ℝ) = 2 * (q_d : ℝ) := by rw [← hcyc]; exact_mod_cast hqd_eq.symm
      have hx0_cap : x 0 + c ≤ (stepCap 0 : ℤ) := by
        have hce := Nat.le_ceil C_s
        have hcn : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by dsimp [stepCap, B₀]; push_cast; rw [show ((c.toNat : ℕ) : ℝ) = (c : ℝ) by exact_mod_cast hcn]; nlinarith :
          (x 0 + c : ℝ) ≤ (stepCap 0 : ℝ))
      have hx_cap : ∀ j < d, x j + c ≤ (stepCap j : ℤ) := fun j => by
        induction j with
        | zero => intro _; exact hx0_cap
        | succ j ih =>
            intro hj1
            have hxj_gt : c < x j := by
              by_cases hj0 : j = 0
              · rwa [hj0]
              · exact lt_of_lt_of_le hx0_gtc (hmin j (by omega))
            have hxj1_gt : c < x (j + 1) := by
              by_cases hjd : j + 1 = d
              · rw [hjd, hcyc]; exact hx0_gtc
              · exact lt_of_lt_of_le hx0_gtc (hmin (j + 1) (by omega))
            have hstep := pair_small_step_bound_c hc (hstepCap_pos j) (hL j (by omega)) (hM j (by omega))
              hxj_gt hxj1_gt (ih (by omega)) (hdvd_L j (by omega)) (hpair j (by omega))
            have hsc : stepCap (j + 1) = (stepCap j) ^ 2 + 2 * c.toNat :=
              Function.iterate_succ_apply' (fun b => b ^ 2 + 2 * c.toNat) j B₀
            rw [hsc]; exact hstep.2
      have hS_le_sm : S ≤ S_small := Finset.sum_le_sum fun j hj => by
        have hjd := Finset.mem_range.mp hj
        have hxj_gt : c < x j := by
          by_cases hj0 : j = 0
          · rwa [hj0]
          · exact lt_of_lt_of_le hx0_gtc (hmin j hjd)
        have hxj1_gt : c < x (j + 1) := by
          by_cases hjd1 : j + 1 = d
          · rw [hjd1, hcyc]; exact hx0_gtc
          · exact lt_of_lt_of_le hx0_gtc (hmin (j + 1) (by omega))
        exact (pair_small_step_bound_c hc (hstepCap_pos j) (hL j hjd) (hM j hjd)
          hxj_gt hxj1_gt (hx_cap j hjd) (hdvd_L j hjd) (hpair j hjd)).1
      omega
    · have hL0_le : L 0 ≤ S := pairExpS_ge_L0_loc2 L M hd
      have hx_posR : (0 : ℝ) < (x 0 + c : ℝ) := by exact_mod_cast (by omega : 0 < x 0 + c)
      have hq0_le : (q₀ : ℝ) ≤ (x 0 + c : ℝ) := by
        exact_mod_cast (by nlinarith [hq0_eq, pow_pos (by norm_num : (0 : ℤ) < 2) (L 0)] : q₀ ≤ x 0 + c)
      have hqd_le : (q_d : ℝ) ≤ (x 0 + c : ℝ) := by
        dsimp only [q_d]; rw [hcyc]; exact_mod_cast (by omega : (x 0 + c) / 2 ≤ x 0 + c)
      have h2L0_le : (2 : ℝ) ^ L 0 ≤ (x 0 + c : ℝ) := by
        exact_mod_cast (by nlinarith [hq0_eq] : (2 : ℤ) ^ L 0 ≤ x 0 + c)
      have h2S_le : (2 : ℝ) ^ S ≤ (x 0 + c : ℝ) * (2 : ℝ) ^ T :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [T]; omega : S ≤ L 0 + T)).trans
          (by rw [pow_add]; exact mul_le_mul_of_nonneg_right h2L0_le (by positivity))
      have hqd_nnR : (0 : ℝ) ≤ (q_d : ℝ) := by
        dsimp [q_d]; rw [hcyc]; exact_mod_cast (by omega : 0 ≤ (x 0 + c) / 2)
      have hgr' : (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) ≤
          C_s * (q₀ : ℝ) * (q_d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ q₀)), abs_of_nonneg hqd_nnR] at hgr
        exact gr_rpow_simplify_loc hqd_nnR hgr
      have hS_pow : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤
          (x 0 + c : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) :=
        s_pow_mul_loc hx_posR.le h2S_le
      have hqd14 : (q_d : ℝ) ^ (1 / 4 : ℝ) ≤ (x 0 + c : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by dsimp [q_d]; rw [hcyc]; exact_mod_cast (by omega : 0 ≤ (x 0 + c) / 2)) hqd_le (by norm_num)
      have hcomb : (x 0 + c : ℝ) ^ (3 / 4 : ℝ) * (x 0 + c : ℝ) ^ (1 / 4 : ℝ) = (x 0 + c : ℝ) := by
        rw [← Real.rpow_add hx_posR]; norm_num
      have hpow_tot : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤ C_s * (x 0 + c : ℝ) ^ (2 : ℕ) :=
        calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ))
            ≤ (x 0 + c : ℝ) ^ (3 / 4 : ℝ) * (C_s * (x 0 + c : ℝ) * (x 0 + c : ℝ) ^ (1 / 4 : ℝ)) :=
              (hS_pow.trans (mul_le_mul_of_nonneg_left hgr' (by positivity))).trans
                (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hq0_le hCs_pos.le)
                  hqd14 (by positivity) (by positivity)) (by positivity))
          _ = C_s * (x 0 + c : ℝ) * ((x 0 + c : ℝ) ^ (3 / 4 : ℝ) * (x 0 + c : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = C_s * (x 0 + c : ℝ) ^ (2 : ℕ) := by rw [hcomb]; ring
      have hsq_wu : (x 0 + c : ℝ) ^ (2 : ℕ) ≤
          (C_wu * (c : ℝ) * (d : ℝ)) ^ (2 : ℕ) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) := by
        have := pow_le_pow_left₀ hx_posR.le hx_wu 2; rwa [mul_pow, ← pow_mul] at this
      have hK_ge : C_s * (C_wu * (c : ℝ) * (d : ℝ)) ^ (2 : ℕ) ≤ K_poly := by
        dsimp only [K_poly]
        have hpos_cd : 0 ≤ C_wu * (c : ℝ) * (d : ℝ) := by positivity
        exact mul_le_mul (by linarith only [])
          (pow_le_pow_left₀ hpos_cd (by linarith only []) 2)
          (sq_nonneg _) (by linarith only [hCs_pos])
      have hgrow_S : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤ K_poly * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) :=
        calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ))
            ≤ C_s * ((C_wu * (c : ℝ) * (d : ℝ)) ^ (2 : ℕ) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ)) :=
              hpow_tot.trans (mul_le_mul_of_nonneg_left hsq_wu hCs_pos.le)
          _ = (C_s * (C_wu * (c : ℝ) * (d : ℝ)) ^ (2 : ℕ)) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) := by ring
          _ ≤ K_poly * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) :=
              mul_le_mul_of_nonneg_right hK_ge (by positivity)
      have hlt1 := hS_lim S hS_big
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
      have hlt_mul : K_poly * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) < (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) :=
        (div_lt_one (by positivity)).mp hlt1
      exact not_lt_of_ge hgrow_S hlt_mul
  refine ⟨hS_le, ?_⟩
  have hx_bd : (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hx_wu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : S + 1 ≤ S_star + 1)) 9)
      (by positivity))
  have hc_bd : C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) ≤ (X_star : ℝ) := by
    dsimp [X_star]
    have hce := Nat.le_ceil (C_wu * (c : ℝ) * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ))
    push_cast at hce ⊢; linarith
  exact_mod_cast (by linarith [show (0 : ℝ) < (c : ℝ) by exact_mod_cast (by omega : 0 < c)] : (x 0 : ℝ) ≤ (X_star : ℝ))

/-- **Principal `#640` Bundle (`0`-Axiom Pillar 1 + Conditional `#598` Pillar 2, Honest Scope).** -/
theorem cycle_period_ascRun_floor_and_odd_c_zeroZeroFree_core :
    (∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ W : FrontierCycleWitness, (W.x_min : ℝ) ≤ C_wu * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ)) ∧
    (∃ (c_run : ℝ) (M₁ : ℕ), 0 < c_run ∧ 4 ≤ M₁ ∧
      ∀ W : FrontierCycleWitness, M₁ ≤ W.x_min →
        c_run * Real.log (W.x_min : ℝ) ≤
          (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ)) ∧
    (∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (c : ℤ) (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ c → 1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → 1 ≤ x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((pairExpS L M d + 1 : ℕ) : ℝ) ^ (9 : ℕ)) ∧
    (SchlickeweiSAdicSubspaceProp → ∀ (c : ℤ), 1 ≤ c → c % 2 = 1 → ∀ (d : ℕ), 1 ≤ d →
      ∃ (S_star X_star : ℕ),
        ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
          (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
          (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) →
          x d = x 0 → (∀ j < d, x 0 ≤ x j) →
          x 0 % 2 = 1 → c < x 0 →
          x 0 + c = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
          (∀ j < d,
            (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
              (3 : ℤ) ^ (L j + M j) * (x j + c) +
                2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
          pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ)) ∧
    ((2 : ℤ) ^ (1 + 2 * 2) * (23 + 5) = (3 : ℤ) ^ (1 + 2) * (23 + 5) + 2 * 5 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 2 - (3 : ℤ) ^ 2) ∧
     (2 : ℤ) ^ (1 + 2 * 1) * (5 - 1) = (3 : ℤ) ^ (1 + 1) * (5 - 1) + 2 * (-1) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨frontier_cycle_wu_kappa9_height_bound,
   frontier_cycle_period_ascRun_log_floor,
   zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c,
   fun hsch c hc hco d hd => zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei_odd_c hsch c hc hco d hd,
   by norm_num,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore

/- APAF Bioinformatics | CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore.lean | Approved | 2026-12-24 -/
