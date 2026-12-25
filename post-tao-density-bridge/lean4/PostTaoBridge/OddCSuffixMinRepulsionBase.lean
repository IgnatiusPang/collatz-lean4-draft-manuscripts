/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCArchimedeanRemainderBase

/-!
# Odd-`c` Suffix-Minimum Repulsion & Elementary Ballot-Cone Horizon Base (`#242` Base)

Extends `OddCArchimedeanRemainderBase` unconditionally (`0` axioms; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`) to
every odd `c ≥ 1` with `3 ∤ c`:

1. **`oddCSyrDeltaS_ge_steps`:** `K ≤ oddCSyrDeltaS hstep N K`.
2. **`oddCSyr_slice_log_telescope_le`:** Exact carry-product telescoping at any suffix minimum
   `∀ M, N < M → u N ≤ u M`:
   `ΔS * log 2 - K * log 3 + log (u(N + K) / u(N)) ≤ (c * K) / (3 * u(N))`.
3. **`oddCSyr_strict_suffix_min_deltaS_lt_three_mul`:** For `c ≤ u(N)` and `1 ≤ K`,
   `oddCSyrDeltaS hstep N K < 3 * K`.
4. **`oddCSyr_elementary_full_block_ballot_horizon`:** Zero-Diophantine exponential ballot-cone
   horizon `2 * c * K * 3 ^ K < u(N) → 2 ^ ΔS < 3 ^ K`.
-/

namespace PostTaoBridge.OddCSuffixMinRepulsionBase

noncomputable section

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCArchimedeanRemainderBase

/-! ## 1. Odd-`c` Slice Halving Sum & Exact Finite-Slice Telescoping -/

/-- Cumulative `2`-adic halving count across the slice `[N, N + K)` along an odd-`c` orbit. -/
def oddCSyrDeltaS {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, oddCSyrExp hstep (N + j)

/-- Each Syracuse step divides by at least `2`, so `K ≤ oddCSyrDeltaS hstep N K`. -/
theorem oddCSyrDeltaS_ge_steps {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N K : ℕ) :
    K ≤ oddCSyrDeltaS hstep N K := by
  unfold oddCSyrDeltaS
  calc K = ∑ _j ∈ Finset.range K, 1 := by simp
    _ ≤ ∑ j ∈ Finset.range K, oddCSyrExp hstep (N + j) :=
      Finset.sum_le_sum fun j _ => (oddCSyrExp_spec hstep (N + j)).1

lemma oddCSyr_slice_exact_identity {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N K : ℕ) :
    (u (N + K) : ℝ) =
      (u N : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K) *
        ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
  induction K with
  | zero => simp [oddCSyrDeltaS]
  | succ K ih =>
      have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hodd (N + K)).1
      have hstR : (2 : ℝ) ^ oddCSyrExp hstep (N + K) * (u (N + K + 1) : ℝ) =
          3 * (u (N + K) : ℝ) + (c : ℝ) := by
        exact_mod_cast (oddCSyrExp_spec hstep (N + K)).2
      have h3u : 3 * (u (N + K) : ℝ) + (c : ℝ) =
          (u (N + K) : ℝ) * 3 * (1 + (c : ℝ) / (3 * (u (N + K) : ℝ))) := by
        field_simp [huNK_pos.ne']
      rw [h3u] at hstR
      have hnext : (u (N + K + 1) : ℝ) =
          (u (N + K) : ℝ) * (3 / (2 : ℝ) ^ oddCSyrExp hstep (N + K)) *
            (1 + (c : ℝ) / (3 * (u (N + K) : ℝ))) := by
        have hdiv : (u (N + K + 1) : ℝ) =
            ((u (N + K) : ℝ) * 3 * (1 + (c : ℝ) / (3 * (u (N + K) : ℝ)))) /
              (2 : ℝ) ^ oddCSyrExp hstep (N + K) :=
          (eq_div_iff (by positivity)).mpr (by rw [mul_comm] at hstR; exact hstR)
        rw [hdiv]; ring
      rw [show N + (K + 1) = N + K + 1 by omega, hnext]
      conv_lhs => rw [show (u (N + K) : ℝ) * (3 / (2 : ℝ) ^ oddCSyrExp hstep (N + K)) *
          (1 + (c : ℝ) / (3 * (u (N + K) : ℝ))) =
          (u (N + K) : ℝ) * ((3 / (2 : ℝ) ^ oddCSyrExp hstep (N + K)) *
            (1 + (c : ℝ) / (3 * (u (N + K) : ℝ)))) by ring]
      rw [show (u (N + K) : ℝ) * ((3 / (2 : ℝ) ^ oddCSyrExp hstep (N + K)) *
            (1 + (c : ℝ) / (3 * (u (N + K) : ℝ)))) =
          ((u N : ℝ) * ((3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K) *
            ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ)))) *
          ((3 / (2 : ℝ) ^ oddCSyrExp hstep (N + K)) *
            (1 + (c : ℝ) / (3 * (u (N + K) : ℝ)))) by exact congrArg (· * _) ih]
      simp only [oddCSyrDeltaS, Finset.sum_range_succ, Finset.prod_range_succ, pow_add, pow_succ]
      ring

/-- Exact finite-slice logarithmic telescoping upper bound at every odd-`c` suffix minimum. -/
theorem oddCSyr_slice_log_telescope_le {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    (N K : ℕ) (hmin : ∀ M : ℕ, N < M → u N ≤ u M) :
    (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
        Real.log ((u (N + K) : ℝ) / (u N : ℝ)) ≤
      ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) := by
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hodd (N + K)).1
  have hid := oddCSyr_slice_exact_identity hodd hstep N K
  have hprod_pos : ∀ j ∈ Finset.range K, 0 < 1 + (c : ℝ) / (3 * (u (N + j) : ℝ)) := fun j _ => by
    have : (0 : ℝ) < (u (N + j) : ℝ) := by exact_mod_cast (hodd (N + j)).1
    positivity
  have hrat : (u (N + K) : ℝ) / (u N : ℝ) =
      ((3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K) *
        ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
    rw [hid]; field_simp [huN_pos.ne']
  have hlog_eq : Real.log ((u (N + K) : ℝ) / (u N : ℝ)) =
      (K : ℝ) * Real.log 3 - (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
    rw [hrat, Real.log_mul (by positivity) (Finset.prod_pos hprod_pos).ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod (fun j hj => (hprod_pos j hj).ne')]
  have hsum_le : ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) ≤
      ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) := by
    calc ∑ j ∈ Finset.range K, Real.log (1 + (c : ℝ) / (3 * (u (N + j) : ℝ)))
        ≤ ∑ j ∈ Finset.range K, (c : ℝ) / (3 * (u (N + j) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := Real.log_le_sub_one_of_pos (hprod_pos j (Finset.mem_range.mpr (by
            exact Finset.mem_range.mp ‹_›)))
          linarith
      _ ≤ ∑ _j ∈ Finset.range K, (c : ℝ) / (3 * (u N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hge : (u N : ℝ) ≤ (u (N + j) : ℝ) := by
            by_cases hj0 : j = 0
            · subst hj0; simp
            · exact_mod_cast hmin (N + j) (by omega)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity) (by linarith)
      _ = ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

/-- Exact lower bound `log(u(N+K)/u(N)) ≥ K log 3 - ΔS log 2` (since every carry factor `≥ 1`). -/
theorem oddCSyr_slice_log_lower {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N K : ℕ) :
    (K : ℝ) * Real.log 3 - (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 ≤
      Real.log ((u (N + K) : ℝ) / (u N : ℝ)) := by
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have hid := oddCSyr_slice_exact_identity hodd hstep N K
  have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∏ j ∈ Finset.range n, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.prod_range_succ]
          have h1 : (1 : ℝ) ≤ 1 + (c : ℝ) / (3 * (u (N + n) : ℝ)) := by
            have : (0 : ℝ) < (u (N + n) : ℝ) := by exact_mod_cast (hodd (N + n)).1
            have : 0 ≤ (c : ℝ) / (3 * (u (N + n) : ℝ)) := by positivity
            linarith
          nlinarith
    exact hge K
  have hrat_ge : (3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K ≤ (u (N + K) : ℝ) / (u N : ℝ) := by
    have hr : (u (N + K) : ℝ) / (u N : ℝ) =
        ((3 : ℝ) ^ K / (2 : ℝ) ^ oddCSyrDeltaS hstep N K) *
          ∏ j ∈ Finset.range K, (1 + (c : ℝ) / (3 * (u (N + j) : ℝ))) := by
      rw [hid]; field_simp [huN_pos.ne']
    rw [hr]; exact le_mul_of_one_le_right (by positivity) hprod_ge1
  have hl := Real.log_le_log (by positivity) hrat_ge
  rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl

/-- Strict suffix-minimum slope cap: for `c ≤ u N` and `1 ≤ K`, `oddCSyrDeltaS hstep N K < 3 * K`. -/
theorem oddCSyr_strict_suffix_min_deltaS_lt_three_mul {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    {N K : ℕ} (hK : 1 ≤ K) (huc : c ≤ u N) (hmin : ∀ M : ℕ, N < M → u N ≤ u M) :
    oddCSyrDeltaS hstep N K < 3 * K := by
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have htel := oddCSyr_slice_log_telescope_le hodd hstep N K hmin
  have hlog_nn : 0 ≤ Real.log ((u (N + K) : ℝ) / (u N : ℝ)) :=
    Real.log_nonneg ((one_le_div huN_pos).mpr (by exact_mod_cast hmin (N + K) (by omega)))
  have hdrop : ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) ≤ (K : ℝ) / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hc_le : (c : ℝ) ≤ (u N : ℝ) := by exact_mod_cast huc
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hl3 : Real.log 3 < 2 * Real.log 2 := by
    have h : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    push_cast at h; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlin : (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 < ((3 * K : ℕ) : ℝ) * Real.log 2 := by
    push_cast; nlinarith [htel, hlog_nn, hdrop, hl2, hl3]
  exact_mod_cast lt_of_mul_lt_mul_right hlin (by linarith : 0 ≤ Real.log 2)

/-- **Zero-Diophantine Elementary Odd-`c` Exponential Ballot-Cone Horizon:**
At any suffix minimum `N` with `2 * c * K * 3^K < u N`, `2^(oddCSyrDeltaS hstep N K) < 3^K`. -/
theorem oddCSyr_elementary_full_block_ballot_horizon {c : ℕ} {u : ℕ → ℕ}
    (hc_pos : 1 ≤ c)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)
    {N K : ℕ} (hK : 1 ≤ K) (hmin : ∀ M : ℕ, N < M → u N ≤ u M)
    (hbig : 2 * c * K * 3 ^ K < u N) :
    2 ^ oddCSyrDeltaS hstep N K < 3 ^ K := by
  by_contra hge
  push Not at hge
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have htel := oddCSyr_slice_log_telescope_le hodd hstep N K hmin
  have hlog_nn : 0 ≤ Real.log ((u (N + K) : ℝ) / (u N : ℝ)) :=
    Real.log_nonneg ((one_le_div huN_pos).mpr (by exact_mod_cast hmin (N + K) (by omega)))
  have hgap_log_nn : 0 ≤ (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ K)
      (by exact_mod_cast hge : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ oddCSyrDeltaS hstep N K)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hne : 2 ^ oddCSyrDeltaS hstep N K ≠ 3 ^ K := by
    intro heq
    have h3 : 3 ∣ 2 ^ oddCSyrDeltaS hstep N K := by
      rw [heq]; exact dvd_pow_self 3 (by omega : K ≠ 0)
    have h2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
    omega
  have hstrict : 3 ^ K + 1 ≤ 2 ^ oddCSyrDeltaS hstep N K := by omega
  have hgap_lb : (1 : ℝ) / (2 * (3 : ℝ) ^ K) ≤
      (oddCSyrDeltaS hstep N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hratio : 1 + 1 / (3 : ℝ) ^ K ≤ (2 : ℝ) ^ oddCSyrDeltaS hstep N K / (3 : ℝ) ^ K := by
      rw [show 1 + 1 / (3 : ℝ) ^ K = ((3 : ℝ) ^ K + 1) / (3 : ℝ) ^ K by field_simp]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hstrict) (by positivity)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 1 + 1 / (3 : ℝ) ^ K) hratio
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have h1 : (1 : ℝ) / (2 * (3 : ℝ) ^ K) ≤ Real.log (1 + 1 / (3 : ℝ) ^ K) := by
      have hx_pos : (0 : ℝ) < 1 / (3 : ℝ) ^ K := by positivity
      have hx_le1 : 1 / (3 : ℝ) ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + 1 / (3 : ℝ) ^ K)
      have hrw : 1 - (1 + 1 / (3 : ℝ) ^ K)⁻¹ = (1 / (3 : ℝ) ^ K) / (1 + 1 / (3 : ℝ) ^ K) := by
        field_simp; ring
      rw [hrw] at h
      have h2 : (1 : ℝ) / (2 * (3 : ℝ) ^ K) ≤ (1 / (3 : ℝ) ^ K) / (1 + 1 / (3 : ℝ) ^ K) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3p : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
        have hmul : (1 / (3 : ℝ) ^ K) * (2 * (3 : ℝ) ^ K) = 2 := by field_simp [h3p.ne']
        linarith
      exact h2.trans h
    linarith
  have hup_lt : ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) < 1 / (2 * (3 : ℝ) ^ K) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hbigR : 2 * (c : ℝ) * (K : ℝ) * (3 : ℝ) ^ K < (u N : ℝ) := by exact_mod_cast hbig
    have hcK_pos : 0 < (c : ℝ) * (K : ℝ) := by positivity
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) K]
  linarith

end

end PostTaoBridge.OddCSuffixMinRepulsionBase

/- APAF Bioinformatics | OddCSuffixMinRepulsionBase.lean | Approved | 2026-12-24 -/
