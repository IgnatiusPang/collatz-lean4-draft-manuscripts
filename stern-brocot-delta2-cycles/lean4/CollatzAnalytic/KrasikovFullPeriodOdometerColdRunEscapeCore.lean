/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# `T_d`-Odometer Cold-Run Escape Lower Bounds & Conditional `SB #676` Bridge (`SB #707` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing
`CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase` (`SB #707` Base) and
`CollatzAnalytic.KrasikovSubexpMinToQ1Bridge` (`SB #676`) cleanly without duplicating helpers):

1. **Exact `T_d`-sum recurrence & 1-step cold-run escape lower bound:**
   - `td_odometer_cycle_sum_eq_tsum`: exact equivalence between the finite-period normalized
     `T_d`-cycle sum `(∑ j < P, r^j H̃(T_d^[j](v₀))) / (1 - r^P)` and the infinite geometric
     series `∑' j, r^j H̃(T_d^[j](v₀))` for any `P ≥ 1` and `r ∈ (0, 1)`.
   - `td_odometer_escape_lower_bound` & `td_odometer_escape_lower_bound_all`: exact 1-step
     escape lower bound `p * (2^α - 1) * 2^(-α d) * τ * 2^(-α d J_max) ≤ H_next(u)`.
   - `td_odometer_window_avg_lower_bound` & `td_odometer_window_avg_lower_bound_all`: exact
     finite-window average lower bound `p * (2^α - 1) * 2^(-α d J) * J * W_min(J) ≤ H_next(u)`.
2. **Certified exact rational witnesses matching Wave L27's stdlib `Fraction` oracle:**
   - `certified_p3_td_odometer_witnesses`: `p = 3, d = 2` (`T_2(v) = 4v + 1`, `M = 1, 2, 3`,
     `α = 1, 2`) exact orbits, `T_d` step recurrence at `M = 2`, and exact rational escape bounds.
   - `certified_p5_td_odometer_witnesses`: `p = 5, d = 4` (`T_4(v) = 16v + 3`, `M = 1, 2`,
     `α = 1`) exact orbits, `T_d` step recurrence at `M = 2`, and exact rational escape bounds.
3. **Conditional `SB #676` `Q1` bridge (`collatz_conjecture_closed = false`):**
   - `escape_subexp_min_of_forall_eps`: `τ_M ≥ p^(-ε M)` and `J_max(M) = o(M)` imply
     `EventuallySubexpMin` (`∀ δ > 0, ∀ᶠ M, p^(-δ M) ≤ H_M(r)`).
   - `escape_subexp_implies_fekete_floor_one`: discharges `SB #676`
     (`fekete_floor_one_iff_eventually_subexp_min_stat`) to conclude `feketeKrasikovFloor p α = 1`.
   - `unit_escape_subexp_implies_fekete_floor_one`: unit-only `J_u(M) = o(M)` corollary via
     `SB #707` Base's `(p - 1) * J ≤ p * J_u + (p - 1)`.
   - `p3_one_escape_subexp_implies_fekete_floor_one`: hypothesis-free positivity corollary at
     `p = 3, α = 1` via `SB #676`'s `p3_one_seed_sandwich_and_pos_nonvacuous`.
   - `p7_one_no_escape_subexp_hypothesis`: dead-coset falsifier via `SB #676`.
4. **Principal declaration (`SB #707`):**
   - `krasikov_full_period_odometer_cold_run_escape_core`.
-/

namespace CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore

noncomputable section

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore

/-! ## 1. Exact `T_d`-Sum Recurrence & 1-Step Cold-Run Escape Lower Bounds -/

/-- Exact equivalence between the finite-period normalized `T_d`-cycle sum and the infinite
geometric series for any periodic orbit of period `P ≥ 1` and ratio `0 ≤ r < 1`. -/
theorem td_odometer_cycle_sum_eq_tsum {p M d P : ℕ} (hP : 1 ≤ P)
    (v₀ : ZMod (p ^ M)) (hper : (odometerStep p M d)^[P] v₀ = v₀)
    (Htilde : ZMod (p ^ M) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑ j ∈ Finset.range P, r ^ j * Htilde ((odometerStep p M d)^[j] v₀)) / (1 - r ^ P) =
      ∑' j : ℕ, r ^ j * Htilde ((odometerStep p M d)^[j] v₀) := by
  have hP0 : P ≠ 0 := by omega
  have hrP0 : 0 ≤ r ^ P := pow_nonneg hr0 P
  have hrP1 : r ^ P < 1 := pow_lt_one₀ hr0 hr1 hP0
  have hiter_mul : ∀ q s : ℕ,
      (odometerStep p M d)^[P * q + s] v₀ = (odometerStep p M d)^[s] v₀ := by
    intro q s
    rw [add_comm, Function.iterate_add_apply]
    congr 1
    induction q with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  set S : ℝ := ∑ s ∈ Finset.range P, r ^ s * Htilde ((odometerStep p M d)^[s] v₀)
  have hblock : ∀ q : ℕ,
      ∑ j ∈ Finset.Ico (P * q) (P * (q + 1)), r ^ j * Htilde ((odometerStep p M d)^[j] v₀) =
        (r ^ P) ^ q * S := by
    intro q
    have hbij : ∑ s ∈ Finset.range P,
        r ^ (P * q + s) * Htilde ((odometerStep p M d)^[P * q + s] v₀) =
        ∑ j ∈ Finset.Ico (P * q) (P * (q + 1)),
          r ^ j * Htilde ((odometerStep p M d)^[j] v₀) := by
      refine Finset.sum_bij (fun s _ => P * q + s) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Ico, Nat.mul_succ]; omega
      · intro s₁ _ s₂ _ h; exact Nat.add_left_cancel h
      · intro j hj; rw [Finset.mem_Ico, Nat.mul_succ] at hj
        exact ⟨j - P * q, Finset.mem_range.mpr (by omega), by omega⟩
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hiter_mul q s, pow_add, pow_mul]; ring
  have hsum_range : ∀ Q : ℕ,
      ∑ j ∈ Finset.range (P * Q), r ^ j * Htilde ((odometerStep p M d)^[j] v₀) =
        (∑ q ∈ Finset.range Q, (r ^ P) ^ q) * S := by
    intro Q
    induction Q with
    | zero => simp
    | succ k ih =>
      have hu : Finset.range (P * k) ∪ Finset.Ico (P * k) (P * (k + 1)) =
          Finset.range (P * (k + 1)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Nat.mul_succ]; omega
      have hd : Disjoint (Finset.range (P * k)) (Finset.Ico (P * k) (P * (k + 1))) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [← hu, Finset.sum_union hd, ih, hblock k, Finset.sum_range_succ]; ring
  have hsum_full : Summable (fun j : ℕ => r ^ j * Htilde ((odometerStep p M d)^[j] v₀)) := by
    let B : ℝ := ∑ s ∈ Finset.range P, |Htilde ((odometerStep p M d)^[s] v₀)|
    refine Summable.of_norm_bounded (g := fun j : ℕ => B * r ^ j)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left B) fun j => ?_
    have hdm := Nat.div_add_mod j P
    have hmod_lt : j % P < P := Nat.mod_lt j (by omega)
    have hH_le : |Htilde ((odometerStep p M d)^[j] v₀)| ≤ B := by
      rw [show j = P * (j / P) + j % P by linarith, hiter_mul]
      exact Finset.single_le_sum (f := fun s => |Htilde ((odometerStep p M d)^[s] v₀)|)
        (fun s _ => abs_nonneg _) (Finset.mem_range.mpr hmod_lt)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 j), mul_comm B]
    exact mul_le_mul_of_nonneg_left hH_le (pow_nonneg hr0 j)
  have ht1 : Tendsto (fun Q : ℕ =>
      ∑ j ∈ Finset.range (P * Q), r ^ j * Htilde ((odometerStep p M d)^[j] v₀))
      atTop (nhds (∑' j : ℕ, r ^ j * Htilde ((odometerStep p M d)^[j] v₀))) :=
    hsum_full.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_left P h)
        fun b => ⟨b, Nat.le_mul_of_pos_left b hP⟩)
  have ht2 : Tendsto (fun Q : ℕ => (∑ q ∈ Finset.range Q, (r ^ P) ^ q) * S)
      atTop (nhds (S / (1 - r ^ P))) := by
    have hg := (hasSum_geometric_of_lt_one hrP0 hrP1).tendsto_sum_nat.mul_const S
    simpa [div_eq_inv_mul] using hg
  exact tendsto_nhds_unique ht2 (ht1.congr hsum_range)

/-- **Exact 1-step `T_d`-odometer escape lower bound (pointwise form):**
If `H_next ≥ p * (2^α - 1) * 2^(-α k₀) * ∑_{j < N} 2^(-α d j) H̃(T_d^[j](v₀))` with
`k₀ ≤ d`, `H̃ ≥ 0`, and some step `j < N` with `j ≤ J_max` satisfies `τ ≤ H̃(T_d^[j](v₀))`,
then `p * (2^α - 1) * 2^(-α d) * τ * 2^(-α d J_max) ≤ H_next`. -/
theorem td_odometer_escape_lower_bound {p M d N k₀ J_max : ℕ}
    {α τ H_next : ℝ} {v₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hk₀ : k₀ ≤ d) (hτ : 0 ≤ τ)
    (hH_nn : ∀ v, 0 ≤ Htilde v)
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
        Htilde ((odometerStep p M d)^[j] v₀) ≤ H_next)
    (hhit : ∃ j < N, j ≤ J_max ∧ τ ≤ Htilde ((odometerStep p M d)^[j] v₀)) :
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ *
      (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) ≤ H_next := by
  rcases hhit with ⟨j, hjN, hjJ, hτj⟩
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hpref_nn : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) := mul_nonneg (Nat.cast_nonneg p) h2α
  have hpow_k : (2 : ℝ) ^ (-α * (d : ℝ)) ≤ (2 : ℝ) ^ (-α * (k₀ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by have : (k₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk₀; nlinarith)
  have hpow_j : (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) ≤ (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by have : (j : ℝ) ≤ (J_max : ℝ) := Nat.cast_le.mpr hjJ
          have : 0 ≤ α * (d : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg d)
          nlinarith)
  have hmono_j : (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) * τ ≤
      (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) * Htilde ((odometerStep p M d)^[j] v₀) :=
    mul_le_mul hpow_j hτj hτ (Real.rpow_nonneg (by norm_num) _)
  have hsum_ge : (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) * Htilde ((odometerStep p M d)^[j] v₀) ≤
      ∑ i ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (i : ℝ)) *
        Htilde ((odometerStep p M d)^[i] v₀) :=
    Finset.single_le_sum
      (f := fun i : ℕ => (2 : ℝ) ^ (-α * (d : ℝ) * (i : ℝ)) * Htilde ((odometerStep p M d)^[i] v₀))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hH_nn _))
      (Finset.mem_range.mpr hjN)
  have hsingle : (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) * τ ≤
      ∑ i ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (i : ℝ)) *
        Htilde ((odometerStep p M d)^[i] v₀) :=
    hmono_j.trans hsum_ge
  calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ *
        (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ))
      = (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) *
          ((2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) * τ) := by ring
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
          ∑ i ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (i : ℝ)) *
            Htilde ((odometerStep p M d)^[i] v₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_k hpref_nn) hsingle
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hτ)
          (mul_nonneg hpref_nn (Real.rpow_nonneg (by norm_num) _))
    _ ≤ H_next := hrec

/-- Universal `∀ u : U` 1-step `T_d`-odometer escape lower bound. -/
theorem td_odometer_escape_lower_bound_all {U : Type*} {p M d N J_max : ℕ}
    {α τ : ℝ} {k₀ : U → ℕ} {v₀ : U → ZMod (p ^ M)}
    {Htilde : ZMod (p ^ M) → ℝ} {H_next : U → ℝ}
    (hα : 0 < α) (hJ : J_max < N) (hτ : 0 ≤ τ)
    (hk₀ : ∀ u, k₀ u ≤ d) (hH_nn : ∀ v, 0 ≤ Htilde v)
    (hrec : ∀ u, (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ u : ℝ)) *
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
        Htilde ((odometerStep p M d)^[j] (v₀ u)) ≤ H_next u)
    (hhit : ∀ v : ZMod (p ^ M), ∃ j ≤ J_max, τ ≤ Htilde ((odometerStep p M d)^[j] v))
    (u : U) :
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ *
      (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) ≤ H_next u := by
  rcases hhit (v₀ u) with ⟨j, hjJ, hτj⟩
  exact td_odometer_escape_lower_bound hα (hk₀ u) hτ hH_nn (hrec u)
    ⟨j, lt_of_le_of_lt hjJ hJ, hjJ, hτj⟩

/-- **Exact finite-window average lower bound:**
For any `1 ≤ J ≤ N`, `W_min(J) := J⁻¹ * ∑_{j < J} H̃(T_d^[j](v₀))` satisfies
`p * (2^α - 1) * 2^(-α d J) * J * W_min(J) ≤ H_next`. -/
theorem td_odometer_window_avg_lower_bound {p M d N J k₀ : ℕ}
    {α H_next : ℝ} {v₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hJ1 : 1 ≤ J) (hJN : J ≤ N) (hk₀ : k₀ ≤ d)
    (hH_nn : ∀ v, 0 ≤ Htilde v)
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
        Htilde ((odometerStep p M d)^[j] v₀) ≤ H_next) :
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ) * (J : ℝ)) * (J : ℝ) *
      ((∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀)) / (J : ℝ)) ≤ H_next := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hpref_nn : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) := mul_nonneg (Nat.cast_nonneg p) h2α
  have hpow_k : (2 : ℝ) ^ (-α * (d : ℝ)) ≤ (2 : ℝ) ^ (-α * (k₀ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by have : (k₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk₀; nlinarith)
  have hsum_lb : (2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀) ≤
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
        Htilde ((odometerStep p M d)^[j] v₀) := by
    calc (2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀)
        = ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) *
            Htilde ((odometerStep p M d)^[j] v₀) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
            Htilde ((odometerStep p M d)^[j] v₀) :=
          Finset.sum_le_sum fun j hj => by
            have hj_le : j ≤ J - 1 := by have := Finset.mem_range.mp hj; omega
            have hpow_j : (2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) ≤
                (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (by have : (j : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj_le
                    have : 0 ≤ α * (d : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg d)
                    nlinarith)
            exact mul_le_mul_of_nonneg_right hpow_j (hH_nn _)
      _ ≤ ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
            Htilde ((odometerStep p M d)^[j] v₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJN)
            fun j _ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hH_nn _)
  have hexp_eq : (2 : ℝ) ^ (-α * (d : ℝ) * (J : ℝ)) =
      (2 : ℝ) ^ (-α * (d : ℝ)) * (2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_sub hJ1, Nat.cast_one]
    ring
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀) :=
    Finset.sum_nonneg fun _ _ => hH_nn _
  calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ) * (J : ℝ)) * (J : ℝ) *
        ((∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀)) / (J : ℝ))
      = (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ) * (J : ℝ)) *
          ∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀) := by field_simp [hJ_ne]
    _ = (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) *
          ((2 : ℝ) ^ (-α * (d : ℝ) * ((J - 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range J, Htilde ((odometerStep p M d)^[j] v₀)) := by
        rw [hexp_eq]; ring
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
          ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
            Htilde ((odometerStep p M d)^[j] v₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_k hpref_nn) hsum_lb
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hS_nn)
          (mul_nonneg hpref_nn (Real.rpow_nonneg (by norm_num) _))
    _ ≤ H_next := hrec

/-! ## 2. Certified Exact Rational Witnesses Matching Wave L27's `Fraction` Oracle -/

/-- Exact rational escape witness formula matching `verify_odometer_coldrun_exact.py`. -/
def exactEscapeLB (p α d : ℕ) (τ : ℚ) (J_max : ℕ) : ℚ :=
  (p * (2 ^ α - 1) : ℚ) / (2 : ℚ) ^ (α * d) * τ * ((1 : ℚ) / (2 : ℚ) ^ (α * d)) ^ J_max

/-- Certified `p = 3` (`T_2(v) = 4v + 1`, `M = 1, 2, 3`, `α = 1, 2`) exact orbits,
`T_2`-sum identity at `M_next = 2, u = 7`, and exact rational escape bounds matching
Wave L27's stdlib `Fraction` oracle (`exact_odometer_coldrun_verify.json`). -/
theorem certified_p3_td_odometer_witnesses :
    -- Exact `M = 1` and `M = 2` orbits of `T_2(v) = 4v + 1`
    ((List.range 3).map (fun j => (odometerStepNat 3 2)^[j] 0 % 3) = [0, 1, 2]) ∧
    ((List.range 9).map (fun j => (odometerStepNat 3 2)^[j] 0 % 9) =
      [0, 1, 5, 3, 4, 8, 6, 7, 2]) ∧
    -- Full-period bijectivity at `M = 1, 2, 3`
    (Function.Bijective (fun j : Fin 3 => (odometerStep 3 1 2)^[j.1] 0) ∧
     Function.Bijective (fun j : Fin 9 => (odometerStep 3 2 2)^[j.1] 0) ∧
     Function.Bijective (fun j : Fin 27 => (odometerStep 3 3 2)^[j.1] 0)) ∧
    -- Exact `T_2`-sum evaluation at `p = 3, α = 1, M_next = 2, u = 7` giving `4/21`
    (((3 : ℚ) * (2 - 1) * (1 / 4) *
      (((1 / 4 : ℚ) * (2 / 3) + (1 / 16 : ℚ) * (4 / 3)) / (1 - (1 / 4 : ℚ) ^ 3))) = 4 / 21) ∧
    -- Exact rational escape bounds for `p = 3, α = 1` (`M = 1, 2, 3`) and `α = 2` (`M = 1, 2`)
    (exactEscapeLB 3 1 2 (1 / 2) 1 = 3 / 32 ∧ exactEscapeLB 3 1 2 (1 / 2) 1 ≤ 4 / 21 ∧
     exactEscapeLB 3 1 2 (1 / 4) 1 = 3 / 64 ∧ exactEscapeLB 3 1 2 (1 / 10) 1 = 3 / 160 ∧
     exactEscapeLB 3 1 2 (1 / 2) 2 = 3 / 128 ∧ exactEscapeLB 3 1 2 (1 / 2) 2 ≤ 3196 / 29127 ∧
     exactEscapeLB 3 1 2 (1 / 2) 4 = 3 / 2048 ∧
     exactEscapeLB 3 1 2 (1 / 2) 4 ≤ 64458682283584 / 667199944795629 ∧
     exactEscapeLB 3 2 2 (1 / 2) 2 = 9 / 8192 ∧ exactEscapeLB 3 2 2 (1 / 2) 2 ≤ 8 / 455 ∧
     exactEscapeLB 3 2 2 (1 / 4) 1 = 9 / 1024 ∧ exactEscapeLB 3 2 2 (1 / 4) 1 ≤ 8 / 455 ∧
     exactEscapeLB 3 2 2 (1 / 2) 4 = 9 / 2097152 ∧
     exactEscapeLB 3 2 2 (1 / 2) 4 ≤ 605576 / 195781985) := by
  refine ⟨by decide, by decide, ?_, by norm_num, ?_⟩
  · exact ⟨(certified_p3_d2_full_period (M := 1) (by decide) 0).2.2.1,
           (certified_p3_d2_full_period (M := 2) (by decide) 0).2.2.1,
           (certified_p3_d2_full_period (M := 3) (by decide) 0).2.2.1⟩
  · unfold exactEscapeLB; norm_num

/-- Certified `p = 5` (`T_4(v) = 16v + 3`, `M = 1, 2`, `α = 1`) exact orbits,
`T_4`-sum identity check, and exact rational escape bounds matching Wave L27's stdlib
`Fraction` oracle (`exact_odometer_coldrun_verify.json`). -/
theorem certified_p5_td_odometer_witnesses :
    -- Exact `M = 1` and `M = 2` orbits of `T_4(v) = 16v + 3`
    ((List.range 5).map (fun j => (odometerStepNat 5 4)^[j] 0 % 5) = [0, 3, 1, 4, 2]) ∧
    ((List.range 25).map (fun j => (odometerStepNat 5 4)^[j] 0 % 25) =
      [0, 3, 1, 19, 7, 15, 18, 16, 9, 22, 5, 8, 6, 24, 12, 20, 23, 21, 14, 2, 10, 13, 11, 4, 17]) ∧
    -- Full-period bijectivity at `M = 1, 2`
    (Function.Bijective (fun j : Fin 5 => (odometerStep 5 1 4)^[j.1] 0) ∧
     Function.Bijective (fun j : Fin 25 => (odometerStep 5 2 4)^[j.1] 0)) ∧
    -- Exact `T_4`-sum evaluation at `p = 5, α = 1, M_next = 2, u = 11` giving `8824/209715`
    -- (`k₀ = 4` since `2^4 * 11 = 176 ≡ 1 mod 5`, `v₀ = (176 - 1)/5 % 5 = 35 % 5 = 0`, orbit `(0,3,1,4,2)`)
    (((5 : ℚ) * (2 - 1) * (1 / 16) *
      (((1 / 16 : ℚ) * (32 / 15) + (1 / 16 : ℚ) ^ 2 * (4 / 15) +
        (1 / 16 : ℚ) ^ 3 * (16 / 15) + (1 / 16 : ℚ) ^ 4 * (8 / 15)) /
        (1 - (1 / 16 : ℚ) ^ 5))) = 8824 / 209715) ∧
    -- Exact rational escape bounds for `p = 5, α = 1` (`M = 1, 2`)
    (exactEscapeLB 5 1 4 (1 / 2) 1 = 5 / 512 ∧ exactEscapeLB 5 1 4 (1 / 2) 1 ≤ 8824 / 209715 ∧
     exactEscapeLB 5 1 4 (1 / 10) 1 = 1 / 512 ∧ exactEscapeLB 5 1 4 (1 / 10) 1 ≤ 8824 / 209715 ∧
     exactEscapeLB 5 1 4 (1 / 2) 3 = 5 / 131072 ∧
     exactEscapeLB 5 1 4 (1 / 2) 3 ≤ 346466249868752283930298624 / 50706024009129176059868128215 ∧
     exactEscapeLB 5 1 4 (1 / 10) 2 = 1 / 8192 ∧
     exactEscapeLB 5 1 4 (1 / 10) 2 ≤ 346466249868752283930298624 / 50706024009129176059868128215) := by
  refine ⟨by decide, by decide, ?_, by norm_num, ?_⟩
  · exact ⟨(certified_p5_d4_full_period (M := 1) (by decide) 0).2.2.1,
           (certified_p5_d4_full_period (M := 2) (by decide) 0).2.2.1⟩
  · unfold exactEscapeLB; norm_num

/-! ## 3. Conditional `SB #676` `Q1` Bridge (`collatz_conjecture_closed = false`) -/

/-- **Conditional `EventuallySubexpMin` deduction:**
If for every `ε > 0` there exist `τ_M ≥ p^(-ε M)` and escape runs `J_max(M) = o(M)` yielding
the 1-step `T_d`-escape lower bound on `H M r`, then for every `δ > 0`, eventually
`p^(-δ M) ≤ H M r` for all `r ∈ coprimeModP p (1 + M)`. -/
theorem escape_subexp_min_of_forall_eps {p d : ℕ} {α : ℝ} {H : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α)
    (hesc : ∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
      Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ M *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) ≤ H M r)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-δ * (M : ℝ)) ≤ H M r := by
  intro δ hδ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2α_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  set C : ℝ := (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ))
  have hC_pos : 0 < C := mul_pos (mul_pos hp_pos h2α_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  rcases hesc (δ / 3) (by linarith) with ⟨τ, J, hτ_ev, hJ_lim, hH_ev⟩
  have hconst_lim : Tendsto (fun M : ℕ => Real.log C / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hconst_ev : ∀ᶠ M : ℕ in atTop, -(δ / 3 * Real.log (p : ℝ)) ≤ Real.log C / (M : ℝ) :=
    hconst_lim.eventually (le_mem_nhds (by nlinarith))
  have hJ_scaled : Tendsto (fun M : ℕ => α * (d : ℝ) * Real.log 2 * ((J M : ℝ) / (M : ℝ)))
      atTop (nhds 0) := by
    simpa [mul_zero] using hJ_lim.const_mul (α * (d : ℝ) * Real.log 2)
  have hJ_ev : ∀ᶠ M : ℕ in atTop,
      α * (d : ℝ) * Real.log 2 * ((J M : ℝ) / (M : ℝ)) ≤ δ / 3 * Real.log (p : ℝ) :=
    hJ_scaled.eventually (ge_mem_nhds (by nlinarith))
  filter_upwards [eventually_ge_atTop 1, hτ_ev, hconst_ev, hJ_ev, hH_ev] with M hM1 hτM hCM hJM hHM r hr
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlogC_bound : -(δ / 3 * Real.log (p : ℝ) * (M : ℝ)) ≤ Real.log C := by
    have := mul_le_mul_of_nonneg_right hCM hM_pos.le
    rw [div_mul_cancel₀ _ hM_pos.ne'] at this; linarith
  have hlogJ_bound : α * (d : ℝ) * Real.log 2 * (J M : ℝ) ≤ δ / 3 * Real.log (p : ℝ) * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right hJM hM_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at this; linarith
  have hlb_eq : (p : ℝ) ^ (-δ * (M : ℝ)) ≤
      C * (p : ℝ) ^ (-(δ / 3) * (M : ℝ)) * (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) := by
    refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hp_pos _)
      (mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hp_pos _))
        (Real.rpow_pos_of_pos (by norm_num) _))).mp ?_
    rw [Real.log_rpow hp_pos, Real.log_mul (mul_pos hC_pos (Real.rpow_pos_of_pos hp_pos _)).ne'
          (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_rpow hp_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmono : C * (p : ℝ) ^ (-(δ / 3) * (M : ℝ)) * (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) ≤
      C * τ M * (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτM hC_pos.le)
      (Real.rpow_nonneg (by norm_num) _)
  exact (hlb_eq.trans hmono).trans (hHM r hr)

/-- Helper converting `∀ δ > 0, ∀ᶠ M, p^(-δ M) ≤ H_M` into an explicit subexponential floor
for `statSyracuseDensity p 1 α`. -/
private lemma forall_eps_pow_le_stat_implies_subexp_floor {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hsub : ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-δ * (M : ℝ)) ≤ statSyracuseDensity p 1 α M r) :
    ∃ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) ∧
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        f M ≤ statSyracuseDensity p 1 α M r) := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let f : ℕ → ℝ := fun M =>
    (coprimeModP p (1 + M)).inf' (coprimeModP_nonempty hp (by omega))
      (statSyracuseDensity p 1 α M)
  have hf_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      f M ≤ statSyracuseDensity p 1 α M r :=
    Filter.Eventually.of_forall fun M r hr => Finset.inf'_le _ hr
  have hf_ge_pow : ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-δ * (M : ℝ)) ≤ f M :=
    fun δ hδ => (hsub δ hδ).mono fun M hM => Finset.le_inf' _ _ hM
  have hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M :=
    (hf_ge_pow 1 one_pos).mono fun M hM => lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hM
  have hf_le_one : ∀ M : ℕ, 1 ≤ M → f M ≤ 1 := fun M _ => by
    have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
    have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsum_le : ((coprimeModP p (1 + M)).card : ℝ) * f M ≤
        ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p 1 α M r := by
      calc ((coprimeModP p (1 + M)).card : ℝ) * f M
          = ∑ _r ∈ coprimeModP p (1 + M), f M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p 1 α M r :=
            Finset.sum_le_sum fun r hr => Finset.inf'_le _ hr
    have hsum_eq : ∑ r ∈ coprimeModP p (1 + M), statSyracuseDensity p 1 α M r =
        ((coprimeModP p (1 + M)).card : ℝ) :=
      statSyracuseDensity_avg_eq_one hp hp_odd hc1 hα (M := M)
    rw [hsum_eq] at hsum_le
    nlinarith
  have hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcont : Tendsto (fun δ : ℝ => (p : ℝ) ^ (-δ)) (nhds 0) (nhds 1) := by
      have h := (Real.continuousAt_const_rpow hp_pos.ne').tendsto.comp
        (continuous_neg.continuousAt.tendsto : Tendsto (fun x : ℝ => -x) (nhds 0) (nhds (-0)))
      simpa only [Function.comp_def, neg_zero, Real.rpow_zero] using h
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 - η < (p : ℝ) ^ (-δ) := by
      have hev := hcont.eventually (lt_mem_nhds (by linarith : 1 - η < 1))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨r, hr, hball⟩
      exact ⟨r / 2, by linarith,
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hf_ge_pow δ hδ_pos))
    refine ⟨N, fun M hMN => ?_⟩
    rcases hN M hMN with ⟨hM1, hgeM⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hlow : (p : ℝ) ^ (-δ) ≤ (f M) ^ ((1 : ℝ) / (M : ℝ)) := by
      calc (p : ℝ) ^ (-δ) = ((p : ℝ) ^ (-δ * (M : ℝ))) ^ ((1 : ℝ) / (M : ℝ)) := by
            rw [← Real.rpow_mul hp_pos.le]; congr 1; field_simp [hM_pos.ne']
        _ ≤ (f M) ^ ((1 : ℝ) / (M : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hgeM (div_nonneg zero_le_one hM_pos.le)
    have hhigh : (f M) ^ ((1 : ℝ) / (M : ℝ)) ≤ 1 :=
      Real.rpow_le_one (le_trans (Real.rpow_nonneg hp_pos.le _) hgeM)
        (hf_le_one M hM1) (div_nonneg zero_le_one hM_pos.le)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨f, hf_pos, hf_lim, hf_le⟩

/-- **Conditional `SB #676` `Q1` bridge (`fekete_floor_one_iff_eventually_subexp_min_stat`):**
If for every `ε > 0` there exist `τ_M ≥ p^(-ε M)` and escape runs `J_max(M) = o(M)` satisfying
the 1-step `T_d`-escape lower bound on `statSyracuseDensity p 1 α M`, then
`feketeKrasikovFloor p α = 1`. -/
theorem escape_subexp_implies_fekete_floor_one {p d : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M)
    (hesc : ∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
      Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ M *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) ≤ statSyracuseDensity p 1 α M r)) :
    feketeKrasikovFloor p α = 1 :=
  (fekete_floor_one_iff_eventually_subexp_min_stat hp hp_odd hα hpos).mpr
    (forall_eps_pow_le_stat_implies_subexp_floor hp hp_odd hα
      (escape_subexp_min_of_forall_eps hp hα hesc))

/-- **Unit-only cold-run escape corollary:** via `SB #707` Base's sharp inequality
`(p - 1) * J ≤ p * J_u + (p - 1)`, a sublinear bound `J_u(M) / M → 0` on unit-only cold runs
automatically forces `J(M) / M → 0` on all cold runs and hence `feketeKrasikovFloor p α = 1`. -/
theorem unit_escape_subexp_implies_fekete_floor_one {p d : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M)
    (hesc_u : ∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J J_u : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
      (∀ᶠ M : ℕ in atTop, (p - 1) * J M ≤ p * J_u M + (p - 1)) ∧
      Tendsto (fun M : ℕ => (J_u M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ M *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) ≤ statSyracuseDensity p 1 α M r)) :
    feketeKrasikovFloor p α = 1 := by
  refine escape_subexp_implies_fekete_floor_one (d := d) hp hp_odd hα hpos fun ε hε => ?_
  rcases hesc_u ε hε with ⟨τ, J, J_u, hτ_ev, hlin_ev, hJu_lim, hH_ev⟩
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
  have hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) := by
    have hub : Tendsto (fun M : ℕ =>
        ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((J_u M : ℝ) / (M : ℝ)) + 1 / (M : ℝ))
        atTop (nhds 0) := by
      simpa using (hJu_lim.const_mul ((p : ℝ) / ((p - 1 : ℕ) : ℝ))).add
        tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hub
    filter_upwards [eventually_ge_atTop 1, hlin_ev] with M hM1 hlin
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hcast : ((p - 1 : ℕ) : ℝ) * (J M : ℝ) ≤
        (p : ℝ) * (J_u M : ℝ) + ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hlin
    have hdiv : (J M : ℝ) ≤ ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * (J_u M : ℝ) + 1 := by
      field_simp [hpm1_pos.ne']
      linarith
    have := div_le_div_of_nonneg_right hdiv hM_pos.le
    simpa [add_div, mul_div_assoc] using this
  exact ⟨τ, J, hτ_ev, hJ_lim, hH_ev⟩

/-- **Hypothesis-free positivity corollary at `p = 3, α = 1`** (discharging `hpos` via
`SB #676`'s `p3_one_seed_sandwich_and_pos_nonvacuous.2`). -/
theorem p3_one_escape_subexp_implies_fekete_floor_one
    (hesc : ∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (3 : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
      Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 3 (1 + M),
        (3 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) * (2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ)) * τ M *
          (2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ) * (J M : ℝ)) ≤ statSyracuseDensity 3 1 1 M r)) :
    feketeKrasikovFloor 3 1 = 1 :=
  escape_subexp_implies_fekete_floor_one (p := 3) (d := 2) (α := 1)
    (by decide) (by decide) one_pos p3_one_seed_sandwich_and_pos_nonvacuous.2 hesc

/-- **Dead-coset falsifier (`p = 7`):** the subexponential escape hypothesis is provably false
on `statSyracuseDensity 7 1 α` for every `α > 0` (via `SB #676`'s `p7_no_eventually_subexp_min_stat`). -/
theorem p7_no_escape_subexp_hypothesis {d : ℕ} {α : ℝ} (hα : 0 < α) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (7 : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
      Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 7 (1 + M),
        (7 : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ M *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J M : ℝ)) ≤ statSyracuseDensity 7 1 α M r)) := by
  intro hesc
  rcases forall_eps_pow_le_stat_implies_subexp_floor (p := 7) (by decide) (by decide) hα
      (escape_subexp_min_of_forall_eps (p := 7) (d := d) (by decide) hα hesc) with
    ⟨f, hfp, hfl, hfle⟩
  exact p7_no_eventually_subexp_min_stat hα f hfp hfl hfle

/-! ## 4. Principal Declaration (`SB #707`) -/

/-- **Principal Declaration (`SB #707`: `krasikov_full_period_odometer_cold_run_escape_core`):**
Unconditional, non-closing Side-A theorem bundle (`collatz_conjecture_closed = false`):
Hull-Dobell / LTE full period `p^M` and exact `p^r`-transversal equidistribution of the affine
odometer `T_d(v) = 2^d v + (2^d - 1) / p`, sharp unit-to-all cold-run bound
`(p - 1) * J ≤ p * J_u + (p - 1)`, exact finite-cycle vs. infinite-series `T_d`-sum identity,
1-step cold-run escape and finite-window average lower bounds, certified `p = 3` and `p = 5`
exact rational witnesses, and conditional `SB #676` `Q1` bridge. -/
theorem krasikov_full_period_odometer_cold_run_escape_core :
    -- (1) Full-period bijectivity & exact closure for all non-Wieferich odd primes and M ≥ 1
    (∀ {p M d : ℕ}, p.Prime → p % 2 = 1 → 1 ≤ M → p ∣ 2 ^ d - 1 → ¬ p ^ 2 ∣ 2 ^ d - 1 →
      ∀ v : ZMod (p ^ M),
        Function.Bijective (fun j : Fin (p ^ M) => (odometerStep p M d)^[j.1] v) ∧
        (odometerStep p M d)^[p ^ M] v = v) ∧
    -- (2) Exact p^r-transversal covering for all 1 ≤ r ≤ M
    (∀ {p r M d : ℕ}, p.Prime → p % 2 = 1 → 1 ≤ r → ∀ hrM : r ≤ M,
      p ∣ 2 ^ d - 1 → ¬ p ^ 2 ∣ 2 ^ d - 1 → ∀ v : ZMod (p ^ M),
        Function.Bijective (fun j : Fin (p ^ r) =>
          ZMod.castHom (Nat.pow_dvd_pow p hrM) (ZMod (p ^ r)) ((odometerStep p M d)^[j.1] v))) ∧
    -- (3) Exact unit-to-all cold-run bound
    (∀ {p M d J J_u : ℕ}, p.Prime → p % 2 = 1 → 1 ≤ M →
      p ∣ 2 ^ d - 1 → ¬ p ^ 2 ∣ 2 ^ d - 1 → ∀ v : ZMod (p ^ M),
        odometerUnitCount p M d v J ≤ J_u →
        (p - 1) * J ≤ p * J_u + (p - 1) ∧ J ≤ J_u + (J_u + p - 2) / (p - 1) + 1) ∧
    -- (4) Certified p = 3, d = 2 and p = 5, d = 4 full-period & exact rational witnesses
    ((∀ {M : ℕ}, 1 ≤ M → ∀ v : ZMod (3 ^ M),
        orderOf ((2 : ZMod (3 ^ (M + 1))) ^ 2) = 3 ^ M ∧
        Function.Bijective (fun j : Fin (3 ^ M) => (odometerStep 3 M 2)^[j.1] v)) ∧
     (∀ {M : ℕ}, 1 ≤ M → ∀ v : ZMod (5 ^ M),
        orderOf ((2 : ZMod (5 ^ (M + 1))) ^ 4) = 5 ^ M ∧
        Function.Bijective (fun j : Fin (5 ^ M) => (odometerStep 5 M 4)^[j.1] v)) ∧
     (exactEscapeLB 3 1 2 (1 / 2) 1 = 3 / 32 ∧ exactEscapeLB 3 1 2 (1 / 2) 1 ≤ 4 / 21) ∧
     (exactEscapeLB 5 1 4 (1 / 2) 1 = 5 / 512 ∧ exactEscapeLB 5 1 4 (1 / 2) 1 ≤ 8824 / 209715)) ∧
    -- (5) Exact 1-step escape lower bound
    (∀ {p M d N k₀ J_max : ℕ} {α τ H_next : ℝ} {v₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ},
      0 < α → k₀ ≤ d → 0 ≤ τ → (∀ v, 0 ≤ Htilde v) →
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
        ∑ j ∈ Finset.range N, (2 : ℝ) ^ (-α * (d : ℝ) * (j : ℝ)) *
          Htilde ((odometerStep p M d)^[j] v₀) ≤ H_next →
      (∃ j < N, j ≤ J_max ∧ τ ≤ Htilde ((odometerStep p M d)^[j] v₀)) →
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ *
        (2 : ℝ) ^ (-α * (d : ℝ) * (J_max : ℝ)) ≤ H_next) ∧
    -- (6) Conditional SB #676 Q1 bridge at p = 3, α = 1
    ((∀ ε : ℝ, 0 < ε → ∃ (τ : ℕ → ℝ) (J : ℕ → ℕ),
        (∀ᶠ M : ℕ in atTop, (3 : ℝ) ^ (-ε * (M : ℝ)) ≤ τ M) ∧
        Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 3 (1 + M),
          (3 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) * (2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ)) * τ M *
            (2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ) * (J M : ℝ)) ≤ statSyracuseDensity 3 1 1 M r)) →
      feketeKrasikovFloor 3 1 = 1) :=
  ⟨fun hp ho hM hΔ hnW v => odometerStep_full_period_bijective hp ho hM hΔ hnW v,
   fun hp ho hr hrM hΔ hnW v => odometerStep_pr_transversal_bijective hp ho hr hrM hΔ hnW v,
   fun hp ho hM hΔ hnW v hJu => odometerStep_unit_to_all_cold_run_bound hp ho hM hΔ hnW v hJu,
   ⟨fun hM v => ⟨(certified_p3_d2_full_period hM v).2.1, (certified_p3_d2_full_period hM v).2.2.1⟩,
    fun hM v => ⟨(certified_p5_d4_full_period hM v).2.1, (certified_p5_d4_full_period hM v).2.2.1⟩,
    ⟨certified_p3_td_odometer_witnesses.2.2.2.2.1, certified_p3_td_odometer_witnesses.2.2.2.2.2.1⟩,
    ⟨certified_p5_td_odometer_witnesses.2.2.2.2.1, certified_p5_td_odometer_witnesses.2.2.2.2.2.1⟩⟩,
   fun hα hk₀ hτ hH hrec hhit => td_odometer_escape_lower_bound hα hk₀ hτ hH hrec hhit,
   p3_one_escape_subexp_implies_fekete_floor_one⟩

end

end CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore

-- APAF Bioinformatics | KrasikovFullPeriodOdometerColdRunEscapeCore.lean | Approved | 2026-12-27
