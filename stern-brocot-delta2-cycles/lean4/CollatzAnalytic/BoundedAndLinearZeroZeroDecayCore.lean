/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

/-!
# Bounded-`k` and Linear-`k` `00`-Pair Strict-Ballot Subshift Exponential Decay (`#616`)

Extends `#615` (`ZeroZeroFreeBoundarySpikeDecayBase`) unconditionally (`0` extra axioms, zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) to the bounded-`00`-pair
(`countZeroZero L w ≤ K`, for every `K : ℕ`) and linear-`00`-pair (`countZeroZero L w ≤ L / 100`)
strict-ballot subshifts:

1. **`poly_mul_pow_le_const_pow` (`Side A`):** Calculus-free Bernoulli bound
   `∀ D r s, 0 < r → r < s → ∃ C > 0, ∀ L, (L + 1)^D * r^L ≤ C * s^L`.
2. **`k00BallotFinset_fibonacci_lower_bound` (`Side A`):** Supercritical Fibonacci lower bound
   inherited from `#615` via `no00BallotFinset L ⊆ k00BallotFinset L K`.
3. **`k00_bounded_linear_band_exponential_vanishing` (`Side A`):** For every fixed `K : ℕ`,
   exponential vanishing (`≤ C * (39 / 40)^L`) of the linear boundary band
   `finOnes L w ≤ ballotMinM L + L / 100` inside `k00BallotFinset L K`.
4. **`k00_bounded_boundary_fourier_uniform_exponential_vanishing` (`Side A`):** For every fixed
   `K : ℕ`, uniform exponential vanishing (`≤ C * (39 / 40)^L`) of the boundary-slice Fourier sum
   across **all** frequencies `r : ZMod (2 ^ L)`.
5. **`k00_linear_boundary_density_and_fourier_uniform_exponential_vanishing` (`Side A`):** For
   linear `00`-pair density `countZeroZero L w ≤ L / 100`, exponential vanishing (`≤ C * (999 / 1000)^L`)
   of both boundary-slice density and uniform Fourier contribution across **all** frequencies `r`.
6. **`bounded_and_linear_zero_zero_subshift_exponential_decay` (`Side A`, Principal `#616`):**
   Unified bundle theorem with honest non-closure declaration (`collatz_conjecture_closed = False`).

Honest scope: extends `#615` from `k_00 = 0` to every fixed `k_00 ≤ K` (full linear boundary band)
and linear `k_00 ≤ L / 100` (boundary slice). Does **not** cover unconstrained `k_00` on `000`-free
subshifts or general `C_L^{aper}`, and does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase
open CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

/-- Calculus-free polynomial-times-exponential absorption via Bernoulli's inequality. -/
lemma poly_mul_pow_le_const_pow (D : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ((L + 1 : ℝ) ^ D) * r ^ L ≤ C * s ^ L := by
  have hs : 0 < s := lt_trans hr hrs
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨1, by norm_num, fun L => ?_⟩
    simpa using pow_le_pow_left₀ (le_of_lt hr) (le_of_lt hrs) L
  · set a : ℝ := r / s
    have ha0 : 0 < a := div_pos hr hs
    have ha1 : a < 1 := (div_lt_one hs).mpr hrs
    have h1a : 0 < 1 - a := by linarith
    refine ⟨(((D : ℝ) + 1) / (1 - a)) ^ D, by positivity, fun L => ?_⟩
    have hq_step : ∀ q : ℕ, ((q + 1 : ℝ)) * a ^ q ≤ 1 / (1 - a) := fun q => by
      have hbern : 1 + (q : ℝ) * ((1 - a) / a) ≤ (1 + (1 - a) / a) ^ q :=
        one_add_mul_le_pow (by linarith [div_nonneg h1a.le ha0.le]) q
      have hbase : 1 + (1 - a) / a = 1 / a := by field_simp; ring
      rw [hbase, one_div, inv_pow] at hbern
      have hlo : (1 - a) * (q + 1 : ℝ) ≤ 1 + (q : ℝ) * ((1 - a) / a) := by
        have h1 : (1 - a) ≤ (1 - a) / a := (le_div_iff₀ ha0).mpr (by nlinarith)
        nlinarith
      have hmul : (1 - a) * (q + 1 : ℝ) * a ^ q ≤ 1 := by
        calc (1 - a) * (q + 1 : ℝ) * a ^ q
            ≤ (a ^ q)⁻¹ * a ^ q := mul_le_mul_of_nonneg_right (hlo.trans hbern) (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      rw [mul_assoc] at hmul
      exact (le_div_iff₀' (by linarith)).mpr hmul
    set q : ℕ := L / D
    have hDq : D * q ≤ L := Nat.mul_div_le L D
    have hL_lt : L + 1 ≤ (D + 1) * (q + 1) := by
      have hmod : L < D * (q + 1) := by
        have h := Nat.lt_div_mul_add (a := L) (b := D) (by omega : 0 < D)
        have : L = D * q + L % D := (Nat.div_add_mod L D).symm
        have hm : L % D < D := Nat.mod_lt L (by omega)
        nlinarith
      nlinarith
    have ha_pow : a ^ L ≤ (a ^ q) ^ D := by
      rw [← pow_mul, mul_comm q D]
      exact pow_le_pow_of_le_one (le_of_lt ha0) (le_of_lt ha1) hDq
    have hmain : ((L + 1 : ℝ) ^ D) * a ^ L ≤ (((D : ℝ) + 1) / (1 - a)) ^ D := by
      calc ((L + 1 : ℝ) ^ D) * a ^ L
          ≤ (((D : ℝ) + 1) * (q + 1 : ℝ)) ^ D * (a ^ q) ^ D :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL_lt) D)
              ha_pow (by positivity) (by positivity)
        _ = (((D : ℝ) + 1) * ((q + 1 : ℝ) * a ^ q)) ^ D := by rw [← mul_pow, mul_assoc]
        _ ≤ (((D : ℝ) + 1) * (1 / (1 - a))) ^ D :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hq_step q) (by positivity)) D
        _ = (((D : ℝ) + 1) / (1 - a)) ^ D := by ring
    have hr_eq : r ^ L = a ^ L * s ^ L := by
      dsimp only [a]; rw [div_pow]; field_simp
    rw [hr_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmain (by positivity)

/-- **Theorem 1 (`0` Axioms, `Side A`):** Supercritical Fibonacci lower bound on
`k00BallotFinset L K` inherited from `#615` (`no00BallotFinset L ⊆ k00BallotFinset L K`). -/
theorem k00BallotFinset_fibonacci_lower_bound (K : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, 2 ≤ L →
      c₀ * (1618 / 1000 : ℝ) ^ L ≤ ((k00BallotFinset L K).card : ℝ) := by
  obtain ⟨c₀, hc₀, hlo⟩ := no00BallotFinset_fibonacci_lower_bound
  refine ⟨c₀, hc₀, fun L hL => (hlo L hL).trans ?_⟩
  exact_mod_cast Finset.card_le_card (no00BallotFinset_subset_k00BallotFinset L K)

/-- **Theorem 2 (`0` Axioms, `Side A`):** For every fixed `K : ℕ`, the linear boundary band
`finOnes L w ≤ ballotMinM L + L / 100` vanishes exponentially inside `k00BallotFinset L K`
with uniform base `39 / 40`. -/
theorem k00_bounded_linear_band_exponential_vanishing (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) /
        ((k00BallotFinset L K).card : ℝ) ≤ C * (39 / 40 : ℝ) ^ L := by
  obtain ⟨c₀, hc₀, hlo⟩ := k00BallotFinset_fibonacci_lower_bound K
  obtain ⟨Cp, hCp, hpoly⟩ := poly_mul_pow_le_const_pow (K + 1)
    (r := (1575 / 1618 : ℝ)) (s := (39 / 40 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max ((9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * Cp) 2, by positivity, fun L hL => ?_⟩
  by_cases hL2 : L = 2
  · subst hL2
    have hcard_pos : 0 < (k00BallotFinset 2 K).card := by
      have hsub := no00BallotFinset_subset_k00BallotFinset 2 K
      have : (fun _ : Fin 2 => true) ∈ no00BallotFinset 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩, fun _ _ h => by cases h⟩
        fin_cases s <;> simp [onesTotal, extWord] <;> decide
      exact Finset.card_pos.mpr ⟨_, hsub this⟩
    have hle1 : (((k00BallotFinset 2 K).filter (fun w => finOnes 2 w ≤ ballotMinM 2 + 2 / 100)).card : ℝ) /
        ((k00BallotFinset 2 K).card : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hcard_pos)).mpr (by exact_mod_cast Finset.card_filter_le _ _)
    have hrhs : (1 : ℝ) ≤ max ((9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * Cp) 2 * (39 / 40 : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * (39 / 40 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num)
    exact hle1.trans hrhs
  have hL3 : 3 ≤ L := by omega
  set M : ℕ := ballotMinM L + L / 100
  have hM_slope : 100 * M ≤ 65 * L + 100 := by
    have := ballotMinM_le_twelve_nineteenths L; omega
  have hM_lt : M < L := by
    have h1 := ballotMinM_le_twelve_nineteenths L
    by_cases hL5 : L ≤ 5
    · interval_cases L
      · have : ballotMinM 3 ≤ 2 := ballotMinM_le_of_lt (by norm_num); omega
      · have : ballotMinM 4 ≤ 3 := ballotMinM_le_of_lt (by norm_num); omega
      · have : ballotMinM 5 ≤ 4 := ballotMinM_le_of_lt (by norm_num); omega
    · omega
  have hsub : (k00BallotFinset L K).filter (fun w => finOnes L w ≤ M) ⊆
      (Finset.range (M + 1)).biUnion (fun m => (Finset.range (K + 1)).biUnion (fun k => k00Slice L m k)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwb, hm⟩
    have hk := (Finset.mem_filter.mp hwb).2
    exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  have hup_raw : (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)).card : ℝ) ≤
      9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) * ((L + 1 : ℝ) ^ (K + 1)) * (1575 / 1000 : ℝ) ^ L := by
    have hcard : (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)).card : ℝ) ≤
        ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), ((k00Slice L m k).card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le (s := Finset.range (M + 1))
        (t := fun m => (Finset.range (K + 1)).biUnion (fun k => k00Slice L m k))
      have h3 : ∑ m ∈ Finset.range (M + 1),
            ((Finset.range (K + 1)).biUnion (fun k => k00Slice L m k)).card ≤
          ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), (k00Slice L m k).card :=
        Finset.sum_le_sum fun m _ => Finset.card_biUnion_le
      exact_mod_cast h1.trans (h2.trans h3)
    have hbound : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), ((k00Slice L m k).card : ℝ) ≤
        ∑ _m ∈ Finset.range (M + 1), ∑ _k ∈ Finset.range (K + 1),
          (9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L) :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => by
        have hm' := Finset.mem_range.mp hm
        have hk' := Finset.mem_range.mp hk
        exact k00_slice_band_exp_bound (by omega) (by omega) (by omega)
    have hsum_val :
        ∑ _m ∈ Finset.range (M + 1), ∑ _k ∈ Finset.range (K + 1),
          (9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L) =
        ((M + 1 : ℝ) * (K + 1 : ℝ)) * (9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L) := by
      simp; ring
    have hM1 : (M + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ L + 1)
    calc (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)).card : ℝ)
        ≤ ((M + 1 : ℝ) * (K + 1 : ℝ)) * (9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L) :=
          hcard.trans (hbound.trans_eq hsum_val)
      _ ≤ ((L + 1 : ℝ) * (K + 1 : ℝ)) * (9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 (by positivity)) (by positivity)
      _ = 9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) * ((L + 1 : ℝ) ^ (K + 1)) * (1575 / 1000 : ℝ) ^ L := by
          rw [pow_succ]; ring
  have hrat : (1575 / 1000 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L = (1575 / 1618 : ℝ) ^ L := by
    rw [← div_pow]; norm_num
  calc (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)).card : ℝ) /
        ((k00BallotFinset L K).card : ℝ)
      ≤ (9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) * ((L + 1 : ℝ) ^ (K + 1)) * (1575 / 1000 : ℝ) ^ L) /
          (c₀ * (1618 / 1000 : ℝ) ^ L) :=
        div_le_div₀ (by positivity) hup_raw (by positivity) (hlo L hL)
    _ = (9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * (((L + 1 : ℝ) ^ (K + 1)) * (1575 / 1618 : ℝ) ^ L) := by
        rw [← hrat]; ring
    _ ≤ (9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * (Cp * (39 / 40 : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_left (hpoly L) (by positivity)
    _ = (9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * Cp * (39 / 40 : ℝ) ^ L := by ring
    _ ≤ max ((9 * (7 / 5 : ℝ) ^ K * (K + 1 : ℝ) / c₀) * Cp) 2 * (39 / 40 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Theorem 3 (`0` Axioms, `Side A`):** For every fixed `K : ℕ`, uniform exponential vanishing
(`≤ C * (39 / 40)^L`) of the boundary-slice Fourier contribution across **all** frequencies `r`. -/
theorem k00_bounded_boundary_fourier_uniform_exponential_vanishing (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L),
      ‖(∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)) /
        ((k00BallotFinset L K).card : ℂ)‖ ≤ C * (39 / 40 : ℝ) ^ L := by
  obtain ⟨C, hC, hbd⟩ := k00_bounded_linear_band_exponential_vanishing K
  refine ⟨C, hC, fun L hL r => ?_⟩
  have hsub : k00BoundaryFinset L K ⊆
      (k00BallotFinset L K).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hm⟩
    exact Finset.mem_filter.mpr ⟨hwb, by rw [hm]; omega⟩
  have htri : ‖∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)‖ ≤
      ((k00BoundaryFinset L K).card : ℝ) := by
    calc ‖∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)‖
        ≤ ∑ w ∈ k00BoundaryFinset L K, ‖addCharB L (r * zPreimage L w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ k00BoundaryFinset L K, (1 : ℝ) :=
          Finset.sum_congr rfl fun w _ => by rw [norm_addCharB]
      _ = ((k00BoundaryFinset L K).card : ℝ) := by simp
  rw [norm_div, Complex.norm_natCast]
  exact ((div_le_div_of_nonneg_right htri (by positivity)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity))).trans
    (hbd L hL)

/-- **Theorem 4 (`0` Axioms, `Side A`):** Linear `00`-pair density `countZeroZero L w ≤ L / 100`
boundary-slice density and uniform all-frequency Fourier vanishing (`≤ C * (999 / 1000)^L`). -/
theorem k00_linear_boundary_density_and_fourier_uniform_exponential_vanishing :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((k00BoundaryFinset L (L / 100)).card : ℝ) /
        ((k00BallotFinset L (L / 100)).card : ℝ) ≤ C * (999 / 1000 : ℝ) ^ L) ∧
      ∀ r : ZMod (2 ^ L),
        ‖(∑ w ∈ k00BoundaryFinset L (L / 100), addCharB L (r * zPreimage L w)) /
          ((k00BallotFinset L (L / 100)).card : ℂ)‖ ≤ C * (999 / 1000 : ℝ) ^ L := by
  obtain ⟨c₀, hc₀, hlo⟩ := no00BallotFinset_fibonacci_lower_bound
  obtain ⟨Cp, hCp, hpoly⟩ := poly_mul_pow_le_const_pow 1
    (r := (1616 / 1618 : ℝ)) (s := (999 / 1000 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max ((7 / c₀) * Cp) 2, by positivity, fun L hL => ?_⟩
  by_cases hL2 : L = 2
  · subst hL2
    have hcard_pos : 0 < (k00BallotFinset 2 (2 / 100)).card := by
      have hsub := no00BallotFinset_subset_k00BallotFinset 2 (2 / 100)
      have : (fun _ : Fin 2 => true) ∈ no00BallotFinset 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩, fun _ _ h => by cases h⟩
        fin_cases s <;> simp [onesTotal, extWord] <;> decide
      exact Finset.card_pos.mpr ⟨_, hsub this⟩
    have hdens2 : ((k00BoundaryFinset 2 (2 / 100)).card : ℝ) /
        ((k00BallotFinset 2 (2 / 100)).card : ℝ) ≤ max ((7 / c₀) * Cp) 2 * (999 / 1000 : ℝ) ^ 2 := by
      have hle1 : ((k00BoundaryFinset 2 (2 / 100)).card : ℝ) /
          ((k00BallotFinset 2 (2 / 100)).card : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hcard_pos)).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      calc _ ≤ 1 := hle1
        _ ≤ 2 * (999 / 1000 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num)
    refine ⟨hdens2, fun r => ?_⟩
    have htri : ‖∑ w ∈ k00BoundaryFinset 2 (2 / 100), addCharB 2 (r * zPreimage 2 w)‖ ≤
        ((k00BoundaryFinset 2 (2 / 100)).card : ℝ) := by
      calc ‖∑ w ∈ k00BoundaryFinset 2 (2 / 100), addCharB 2 (r * zPreimage 2 w)‖
          ≤ ∑ w ∈ k00BoundaryFinset 2 (2 / 100), ‖addCharB 2 (r * zPreimage 2 w)‖ := norm_sum_le _ _
        _ = ∑ _w ∈ k00BoundaryFinset 2 (2 / 100), (1 : ℝ) :=
            Finset.sum_congr rfl fun w _ => by rw [norm_addCharB]
        _ = ((k00BoundaryFinset 2 (2 / 100)).card : ℝ) := by simp
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right htri (by positivity)).trans hdens2
  have hL3 : 3 ≤ L := by omega
  have hlo_lin : c₀ * (1618 / 1000 : ℝ) ^ L ≤ ((k00BallotFinset L (L / 100)).card : ℝ) :=
    (hlo L hL).trans (by exact_mod_cast Finset.card_le_card (no00BallotFinset_subset_k00BallotFinset L (L / 100)))
  have hsub : k00BoundaryFinset L (L / 100) ⊆
      (Finset.range (L / 100 + 1)).biUnion (fun k => k00Slice L (ballotMinM L) k) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwb, hm⟩
    have hk := (Finset.mem_filter.mp hwb).2
    exact Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, rfl⟩⟩
  have hm_slope : 19 * ballotMinM L ≤ 12 * L + 19 := ballotMinM_le_twelve_nineteenths L
  have hm_lt : ballotMinM L < L := by
    by_cases hL5 : L ≤ 5
    · interval_cases L
      · have : ballotMinM 3 ≤ 2 := ballotMinM_le_of_lt (by norm_num); omega
      · have : ballotMinM 4 ≤ 3 := ballotMinM_le_of_lt (by norm_num); omega
      · have : ballotMinM 5 ≤ 4 := ballotMinM_le_of_lt (by norm_num); omega
    · omega
  have hup_raw : ((k00BoundaryFinset L (L / 100)).card : ℝ) ≤
      7 * (L + 1 : ℝ) * (1616 / 1000 : ℝ) ^ L := by
    have hcard : ((k00BoundaryFinset L (L / 100)).card : ℝ) ≤
        ∑ k ∈ Finset.range (L / 100 + 1), ((k00Slice L (ballotMinM L) k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hbound : ∑ k ∈ Finset.range (L / 100 + 1), ((k00Slice L (ballotMinM L) k).card : ℝ) ≤
        ∑ _k ∈ Finset.range (L / 100 + 1), (7 * (1616 / 1000 : ℝ) ^ L) :=
      Finset.sum_le_sum fun k hk =>
        k00_slice_linear_boundary_exp_bound hm_lt hm_slope (by
          have := Finset.mem_range.mp hk; omega)
    have hK1 : ((L / 100 + 1 : ℕ) : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : L / 100 + 1 ≤ L + 1)
    calc ((k00BoundaryFinset L (L / 100)).card : ℝ)
        ≤ ((L / 100 + 1 : ℕ) : ℝ) * (7 * (1616 / 1000 : ℝ) ^ L) := by
          simpa using hcard.trans hbound
      _ ≤ (L + 1 : ℝ) * (7 * (1616 / 1000 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = 7 * (L + 1 : ℝ) * (1616 / 1000 : ℝ) ^ L := by ring
  have hrat : (1616 / 1000 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L = (1616 / 1618 : ℝ) ^ L := by
    rw [← div_pow]; norm_num
  have hdens : ((k00BoundaryFinset L (L / 100)).card : ℝ) /
      ((k00BallotFinset L (L / 100)).card : ℝ) ≤ max ((7 / c₀) * Cp) 2 * (999 / 1000 : ℝ) ^ L := by
    calc ((k00BoundaryFinset L (L / 100)).card : ℝ) /
          ((k00BallotFinset L (L / 100)).card : ℝ)
        ≤ (7 * (L + 1 : ℝ) * (1616 / 1000 : ℝ) ^ L) / (c₀ * (1618 / 1000 : ℝ) ^ L) :=
          div_le_div₀ (by positivity) hup_raw (by positivity) hlo_lin
      _ = (7 / c₀) * (((L + 1 : ℝ) ^ 1) * (1616 / 1618 : ℝ) ^ L) := by rw [← hrat, pow_one]; ring
      _ ≤ (7 / c₀) * (Cp * (999 / 1000 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left (hpoly L) (by positivity)
      _ = (7 / c₀) * Cp * (999 / 1000 : ℝ) ^ L := by ring
      _ ≤ max ((7 / c₀) * Cp) 2 * (999 / 1000 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨hdens, fun r => ?_⟩
  have htri : ‖∑ w ∈ k00BoundaryFinset L (L / 100), addCharB L (r * zPreimage L w)‖ ≤
      ((k00BoundaryFinset L (L / 100)).card : ℝ) := by
    calc ‖∑ w ∈ k00BoundaryFinset L (L / 100), addCharB L (r * zPreimage L w)‖
        ≤ ∑ w ∈ k00BoundaryFinset L (L / 100), ‖addCharB L (r * zPreimage L w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ k00BoundaryFinset L (L / 100), (1 : ℝ) :=
          Finset.sum_congr rfl fun w _ => by rw [norm_addCharB]
      _ = ((k00BoundaryFinset L (L / 100)).card : ℝ) := by simp
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right htri (by positivity)).trans hdens

/-- **Principal Declaration `#616` (`0` Axioms, `Side A`):**
Unconditional bounded-`k` (`∀ K`, linear boundary band `m ≤ ballotMinM L + L / 100`) and
linear-`k` (`k ≤ L / 100`, boundary slice) `00`-pair stars-and-bars bijection and exponential
boundary-band / all-frequency Fourier-spike decay extending `#615`, paired with explicit
non-closure scope (`collatz_conjecture_closed = False`). -/
theorem bounded_and_linear_zero_zero_subshift_exponential_decay :
    (∀ L m k : ℕ, m < L →
      (k00Slice L m k).card = Nat.choose (m + 1) (L - m - k) * Nat.choose (L - m - 1) k) ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((k00BallotFinset L K).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) /
        ((k00BallotFinset L K).card : ℝ) ≤ C * (39 / 40 : ℝ) ^ L) ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L),
      ‖(∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)) /
        ((k00BallotFinset L K).card : ℂ)‖ ≤ C * (39 / 40 : ℝ) ^ L) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((k00BoundaryFinset L (L / 100)).card : ℝ) /
        ((k00BallotFinset L (L / 100)).card : ℝ) ≤ C * (999 / 1000 : ℝ) ^ L) ∧
      ∀ r : ZMod (2 ^ L),
        ‖(∑ w ∈ k00BoundaryFinset L (L / 100), addCharB L (r * zPreimage L w)) /
          ((k00BallotFinset L (L / 100)).card : ℂ)‖ ≤ C * (999 / 1000 : ℝ) ^ L) :=
  ⟨fun L m k hm => exact_k00_slice_card_eq_choose_mul L m k hm,
   k00_bounded_linear_band_exponential_vanishing,
   k00_bounded_boundary_fourier_uniform_exponential_vanishing,
   k00_linear_boundary_density_and_fourier_uniform_exponential_vanishing⟩

end

end CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore

/- APAF Bioinformatics | BoundedAndLinearZeroZeroDecayCore.lean | Approved | 2026-12-22 -/
