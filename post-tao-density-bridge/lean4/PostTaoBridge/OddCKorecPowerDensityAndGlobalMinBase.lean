/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import PostTaoBridge.OddCSubUnitEntropyBootstrapBase
import PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
import PostTaoBridge.DyadicShellNaturalDensity

/-!
# Odd-`c` Global Korec Power Excursion Density & `M_α(c)` Summability Base (`W2-B1`, `#249` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) global theorems over **all of `ℕ`** for every
odd `c ≥ 1` (not requiring forward-invariance or `collatzShortcutC c`-injectivity):

1. **Global sets & log-telescope lower bound (`oddCKorecExcursionSet`, `oddCGlobalMinSet`):**
   - `oddCKorecExcursionSet c γ := {n | 1 ≤ n ∧ ∀ t, n^γ ≤ (collatzShortcutC c)^[t] n}`
     for `γ ∈ (log 3 / log 4, 1]`.
   - `oddCGlobalMinSet c α := {n | 1 ≤ n ∧ ∀ t, α * n ≤ (collatzShortcutC c)^[t] n}`
     for `α ∈ (0, 1]`.
   - Direct `parityVecC_eq_imp_modEq` dyadic-shell bound without assuming forward-invariance
     or `collatzShortcutC c`-injectivity (noting `T_5(38) = 19 = T_5(11)` breaks injectivity
     of `oddCGlobalMinSet 5 (1/2)`).
2. **Sharp explicit finite-`N` power-saving natural density (no `2x` exponent loss):**
   - Direct geometric shell sum over `K ∈ [k₀, Nat.log 2 N]` proves
     `natDensity (oddCKorecExcursionSet c γ) N ≤ C * N^(-(1 - β))` for all `N ≥ 1` and every
     `β > binaryEntropyC (γ * log 2 / log 3)`.
3. **Global `M_α(c)` `σ`-summability & counting bound (via direct `c k / (3 α 2^k) → 0`):**
   - For every `α > 0` and `σ > binaryEntropyC (log 2 / log 3)` (explicitly instantiated at
     `σ = 19 / 20`), proves `Summable (fun n => if n ∈ oddCGlobalMinSet c α then n^(-σ) else 0)`
     and `|oddCGlobalMinSet c α ∩ [1, X]| ≤ C * X^σ`.
4. **Witnesses, `OddCMinBound` bridge, & `5x + 1` threshold contrast:**
   - Certifies `1, 19, 23 ∈ oddCGlobalMinSet 5 1`.
   - Bridges `{n | OddCMinBound c (Nat.floor (n^γ)) n} ⊆ oddCKorecExcursionSet c γ`.
   - Proves `log 3 / log 4 < 1 < log 5 / log 4` and `log 2 / log 5 < 1 / 2 < log 2 / log 3`.

Note: standalone unconditional analytic theorem; does **not** close the Collatz conjecture.
-/

namespace PostTaoBridge.OddCKorecPowerDensityAndGlobalMinBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCSubUnitEntropyBootstrapBase
open PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore

/-! ## 1. Global Excursion & `α`-Minimum Sets, Log-Telescope, & Direct Shell Injectivity -/

/-- Global power-excursion exceptional set `E_γ(c)`. -/
def oddCKorecExcursionSet (c : ℕ) (γ : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, (n : ℝ) ^ γ ≤ ((collatzShortcutC c)^[t] n : ℝ)}

/-- Global `α`-minimum set `M_α(c)` (contains all cycle minima and divergent suffix minima at `α = 1`). -/
def oddCGlobalMinSet (c : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, α * (n : ℝ) ≤ ((collatzShortcutC c)^[t] n : ℝ)}

private lemma binaryEntropyC_continuousAt_of_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt binaryEntropyC p := by
  unfold binaryEntropyC
  refine (ContinuousAt.neg (ContinuousAt.add ?_ ?_)).div_const (Real.log 2)
  · exact continuousAt_id.mul (Real.continuousAt_log hp0.ne')
  · exact (continuous_const.sub continuous_id).continuousAt.mul
      ((Real.continuousAt_log (sub_pos.mpr hp1).ne').comp
        (continuous_const.sub continuous_id).continuousAt)

/-- Sharp multiplicative log-telescope upper bound along the first `t` odd-`c` shortcut steps
whenever every intermediate iterate stays at least `B > 0`. -/
lemma iterCollatzShortcutC_two_pow_mul_le_exp {c : ℕ} (hc_odd : c % 2 = 1) {n : ℕ} {B : ℝ}
    (hB : 0 < B) (t : ℕ) (hmin : ∀ j < t, B ≤ ((collatzShortcutC c)^[j] n : ℝ)) :
    (2 : ℝ) ^ t * ((collatzShortcutC c)^[t] n : ℝ) ≤
      (3 : ℝ) ^ onesCountC c t n * (n : ℝ) * Real.exp ((t : ℝ) * (c : ℝ) / (3 * B)) := by
  induction t with
  | zero => simp [onesCountC_zero]
  | succ t ih =>
      have iht := ih (fun j hj => hmin j (Nat.lt_succ_of_lt hj))
      rw [Function.iterate_succ_apply', onesCountC_succ_right]
      set y := (collatzShortcutC c)^[t] n
      set s := onesCountC c t n
      have hy_ge_B : B ≤ (y : ℝ) := hmin t (Nat.lt_succ_self t)
      have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le hB hy_ge_B
      by_cases hev : y % 2 = 0
      · have hne1 : ¬(y % 2 = 1) := by omega
        have hstep : collatzShortcutC c y = y / 2 := by unfold collatzShortcutC; simp [hev]
        have h2d : (2 : ℝ) * ((y / 2 : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast (by omega : 2 * (y / 2) = y)
        simp only [hne1, ↓reduceIte, add_zero]
        rw [hstep, pow_succ, mul_assoc, h2d]
        have hexp_le : Real.exp ((t : ℝ) * (c : ℝ) / (3 * B)) ≤
            Real.exp (((t + 1 : ℕ) : ℝ) * (c : ℝ) / (3 * B)) :=
          Real.exp_le_exp.mpr (by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ t) (Nat.cast_nonneg c))
        exact iht.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      · have hodd : y % 2 = 1 := by omega
        have hstep : collatzShortcutC c y = (3 * y + c) / 2 := by
          unfold collatzShortcutC; simp [hev]
        have h2d : (2 : ℝ) * (((3 * y + c) / 2 : ℕ) : ℝ) = 3 * (y : ℝ) + (c : ℝ) := by
          exact_mod_cast (by omega : 2 * ((3 * y + c) / 2) = 3 * y + c)
        have h1_exp : 3 * (y : ℝ) + (c : ℝ) ≤ 3 * (y : ℝ) * Real.exp ((c : ℝ) / (3 * B)) := by
          have hfrac : (c : ℝ) / (3 * (y : ℝ)) ≤ (c : ℝ) / (3 * B) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity) (by linarith)
          have hlin := (Real.add_one_le_exp ((c : ℝ) / (3 * B)))
          have hmul : 3 * (y : ℝ) * (1 + (c : ℝ) / (3 * (y : ℝ))) = 3 * (y : ℝ) + (c : ℝ) := by
            field_simp [hy_pos.ne']
          calc 3 * (y : ℝ) + (c : ℝ)
              = 3 * (y : ℝ) * (1 + (c : ℝ) / (3 * (y : ℝ))) := hmul.symm
            _ ≤ 3 * (y : ℝ) * (1 + (c : ℝ) / (3 * B)) := by gcongr
            _ ≤ 3 * (y : ℝ) * Real.exp ((c : ℝ) / (3 * B)) := by gcongr; linarith
        simp only [hodd, ↓reduceIte]
        rw [hstep, pow_succ, mul_assoc, h2d, pow_succ']
        have hsplit : Real.exp (((t + 1 : ℕ) : ℝ) * (c : ℝ) / (3 * B)) =
            Real.exp ((t : ℝ) * (c : ℝ) / (3 * B)) * Real.exp ((c : ℝ) / (3 * B)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hsplit]
        calc (2 : ℝ) ^ t * (3 * (y : ℝ) + (c : ℝ))
            ≤ (2 : ℝ) ^ t * (3 * (y : ℝ) * Real.exp ((c : ℝ) / (3 * B))) := by gcongr
          _ = 3 * ((2 : ℝ) ^ t * (y : ℝ)) * Real.exp ((c : ℝ) / (3 * B)) := by ring
          _ ≤ 3 * ((3 : ℝ) ^ s * (n : ℝ) * Real.exp ((t : ℝ) * (c : ℝ) / (3 * B))) *
                Real.exp ((c : ℝ) / (3 * B)) := by gcongr
          _ = 3 * (3 : ℝ) ^ s * (n : ℝ) *
                (Real.exp ((t : ℝ) * (c : ℝ) / (3 * B)) * Real.exp ((c : ℝ) / (3 * B))) := by ring

/-- Ones-count lower bound on dyadic shell `[2^k, 2^(k+1))` under uniform iterate floor `B`. -/
lemma onesCountC_ge_of_shell_floor {c k n : ℕ} (hc_odd : c % 2 = 1) {B : ℝ} (hB : 0 < B)
    (hn_hi : n < 2 ^ (k + 1)) (hmin : ∀ j ≤ k, B ≤ ((collatzShortcutC c)^[j] n : ℝ)) :
    (Real.log B - Real.log 2 - (k : ℝ) * (c : ℝ) / (3 * B)) / Real.log 3 ≤
      (onesCountC c k n : ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htel := iterCollatzShortcutC_two_pow_mul_le_exp hc_odd hB k
    (fun j hj => hmin j (Nat.le_of_lt hj))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_hi
  have hbound : (2 : ℝ) ^ k * B <
      (2 : ℝ) ^ k * (2 * (3 : ℝ) ^ onesCountC c k n * Real.exp ((k : ℝ) * (c : ℝ) / (3 * B))) := by
    calc (2 : ℝ) ^ k * B
        ≤ (2 : ℝ) ^ k * ((collatzShortcutC c)^[k] n : ℝ) := by gcongr; exact hmin k le_rfl
      _ ≤ (3 : ℝ) ^ onesCountC c k n * (n : ℝ) * Real.exp ((k : ℝ) * (c : ℝ) / (3 * B)) := htel
      _ < (3 : ℝ) ^ onesCountC c k n * (2 : ℝ) ^ (k + 1) *
            Real.exp ((k : ℝ) * (c : ℝ) / (3 * B)) := by gcongr
      _ = (2 : ℝ) ^ k * (2 * (3 : ℝ) ^ onesCountC c k n *
            Real.exp ((k : ℝ) * (c : ℝ) / (3 * B))) := by rw [pow_succ]; ring
  have hB_lt : B < 2 * (3 : ℝ) ^ onesCountC c k n * Real.exp ((k : ℝ) * (c : ℝ) / (3 * B)) :=
    lt_of_mul_lt_mul_left hbound h2k_pos.le
  have hl := Real.log_lt_log hB hB_lt
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_exp] at hl
  exact (div_le_iff₀ hlog3).mpr (by linarith)

/-- Direct dyadic-shell high-ones cardinality bound using `parityVecC_eq_imp_modEq` (zero
forward-invariance or `collatzShortcutC c`-injectivity hypothesis required). -/
lemma dyadic_shell_high_ones_card_le_odd_c {c k : ℕ} (hc_odd : c % 2 = 1)
    {p : ℝ} (hp_half : 1 / 2 < p) (hp_lt : p < 1) {E : Set ℕ}
    (hones : ∀ n ∈ dyadicShell E k, p * (k : ℝ) ≤ (onesCountC c k n : ℝ)) :
    ((dyadicShell E k).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropyC p * (k : ℝ)) := by
  let W_hi := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => p * (k : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  have hmaps : Set.MapsTo (parityVecC c k) (dyadicShell E k : Set ℕ) (W_hi : Set (Fin k → Bool)) :=
    fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hones x (Finset.mem_coe.mp hx)⟩)
  have hinj : Set.InjOn (parityVecC c k) (dyadicShell E k : Set ℕ) := fun a ha b hb heq => by
    have ha_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hb_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hmod := parityVecC_eq_imp_modEq hc_odd k a b heq
    have ha_sub : a - 2 ^ k < 2 ^ k := by rw [pow_succ'] at ha_ico; omega
    have hb_sub : b - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hb_ico; omega
    have ha_m : a % 2 ^ k = (a - 2 ^ k) % 2 ^ k := by
      conv_lhs => rw [show a = (a - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
    have hb_m : b % 2 ^ k = (b - 2 ^ k) % 2 ^ k := by
      conv_lhs => rw [show b = (b - 2 ^ k) + 2 ^ k by omega, Nat.add_mod_right]
    have hsub_eq : (a - 2 ^ k) % 2 ^ k = (b - 2 ^ k) % 2 ^ k := by
      have : a % 2 ^ k = b % 2 ^ k := hmod; linarith
    rw [Nat.mod_eq_of_lt ha_sub, Nat.mod_eq_of_lt hb_sub] at hsub_eq; omega
  exact (by exact_mod_cast Finset.card_le_card_of_injOn (parityVecC c k) hmaps hinj :
    ((dyadicShell E k).card : ℝ) ≤ (W_hi.card : ℝ)).trans
      (bool_words_high_ones_card_le_odd_c hp_half hp_lt)

/-! ## 2. Sharp `O(N^{-(1 - β)})` Geometric Shell Sum & `E_γ(c)` Korec Density Theorem -/

/-- Direct geometric shell-to-prefix and finite-`N` natural-density bridge (zero `2x` exponent
loss: preserves the exact `-(1 - β)` power-saving exponent for all `N ≥ 1`). -/
theorem dyadic_shell_rpow_to_sharp_prefix_and_natDensity {E : Set ℕ} {β : ℝ} {k₀ : ℕ}
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hshell : ∀ k : ℕ, k₀ ≤ k → ((dyadicShell E k).card : ℝ) ≤ (2 : ℝ) ^ (β * (k : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, 1 ≤ N → (natCount E N : ℝ) ≤ C * (N : ℝ) ^ β) ∧
      (∀ N : ℕ, 1 ≤ N → natDensity E N ≤ C * (N : ℝ) ^ (-(1 - β))) := by
  let q : ℝ := (2 : ℝ) ^ β
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) hβ_pos
  have hq_pos : 0 < q := by linarith
  let C : ℝ := (2 : ℝ) ^ k₀ + q / (q - 1)
  have hC_pos : 0 < C := add_pos (by positivity) (div_pos hq_pos (sub_pos.mpr hq_gt1))
  have hpref : ∀ N : ℕ, 1 ≤ N → (natCount E N : ℝ) ≤ C * (N : ℝ) ^ β := fun N hN => by
    let L := Nat.log 2 N
    have hcover : (Finset.Ico 1 (N + 1)).filter (· ∈ E) ⊆
        Finset.Ico 1 (2 ^ k₀) ∪ (Finset.Ico k₀ (L + 1)).biUnion (fun k => dyadicShell E k) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn1, hnN⟩, hnE⟩
      by_cases hlt : n < 2 ^ k₀
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hn1, hlt⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        let k := Nat.log 2 n
        have hk_ge : k₀ ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
        have hk_le : k ≤ L := Nat.log_mono_right (by omega)
        exact ⟨k, Finset.mem_Ico.mpr ⟨hk_ge, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩, hnE⟩⟩
    have hcard_nat : natCount E N ≤ 2 ^ k₀ + ∑ k ∈ Finset.Ico k₀ (L + 1), (dyadicShell E k).card := by
      unfold natCount
      calc ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card
          ≤ (Finset.Ico 1 (2 ^ k₀) ∪ (Finset.Ico k₀ (L + 1)).biUnion (fun k => dyadicShell E k)).card :=
            Finset.card_le_card hcover
        _ ≤ (Finset.Ico 1 (2 ^ k₀)).card +
              ((Finset.Ico k₀ (L + 1)).biUnion (fun k => dyadicShell E k)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 ^ k₀ + ∑ k ∈ Finset.Ico k₀ (L + 1), (dyadicShell E k).card := by
            refine Nat.add_le_add ?_ Finset.card_biUnion_le
            rw [Nat.card_Ico]; exact Nat.sub_le _ _
    have hsum_shells : ∑ k ∈ Finset.Ico k₀ (L + 1), ((dyadicShell E k).card : ℝ) ≤
        (q / (q - 1)) * (N : ℝ) ^ β := by
      have h1 : ∑ k ∈ Finset.Ico k₀ (L + 1), ((dyadicShell E k).card : ℝ) ≤
          ∑ k ∈ Finset.range (L + 1), q ^ k := by
        calc ∑ k ∈ Finset.Ico k₀ (L + 1), ((dyadicShell E k).card : ℝ)
            ≤ ∑ k ∈ Finset.Ico k₀ (L + 1), (2 : ℝ) ^ (β * (k : ℝ)) :=
              Finset.sum_le_sum fun k hk => hshell k (Finset.mem_Ico.mp hk).1
          _ = ∑ k ∈ Finset.Ico k₀ (L + 1), q ^ k :=
              Finset.sum_congr rfl fun k _ => by
                dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          _ ≤ ∑ k ∈ Finset.range (L + 1), q ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
                (fun _ _ _ => by positivity)
      have h2 : ∑ k ∈ Finset.range (L + 1), q ^ k ≤ (q / (q - 1)) * q ^ L := by
        rw [geom_sum_eq hq_gt1.ne', pow_succ]
        have hd : 0 < q - 1 := sub_pos.mpr hq_gt1
        rw [show (q / (q - 1)) * q ^ L = (q ^ L * q) / (q - 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hd.le
      have hqL : q ^ L ≤ (N : ℝ) ^ β := by
        have h2L : ((2 : ℝ) ^ L) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        calc q ^ L = ((2 : ℝ) ^ β) ^ (L : ℝ) := by rw [Real.rpow_natCast]
          _ = ((2 : ℝ) ^ L) ^ β := by
              rw [← Real.rpow_mul (by norm_num), mul_comm β (L : ℝ), Real.rpow_mul (by norm_num),
                Real.rpow_natCast]
          _ ≤ (N : ℝ) ^ β := Real.rpow_le_rpow (by positivity) h2L hβ_pos.le
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hqL (div_pos hq_pos (sub_pos.mpr hq_gt1)).le))
    have h1_le_Nr : (1 : ℝ) ≤ (N : ℝ) ^ β :=
      Real.one_le_rpow (by exact_mod_cast hN) hβ_pos.le
    calc (natCount E N : ℝ)
        ≤ (2 : ℝ) ^ k₀ + ∑ k ∈ Finset.Ico k₀ (L + 1), ((dyadicShell E k).card : ℝ) := by
          exact_mod_cast hcard_nat
      _ ≤ (2 : ℝ) ^ k₀ * (N : ℝ) ^ β + (q / (q - 1)) * (N : ℝ) ^ β := by
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k₀]
      _ = C * (N : ℝ) ^ β := by dsimp [C]; ring
  refine ⟨C, hC_pos, hpref, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold natDensity
  calc (natCount E N : ℝ) / (N : ℝ)
      ≤ C * (N : ℝ) ^ β / (N : ℝ) := div_le_div_of_nonneg_right (hpref N hN) hN_pos.le
    _ = C * (N : ℝ) ^ (-(1 - β)) := by
        rw [mul_div_assoc]; congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
        congr 1; ring

private lemma tendsto_const_mul_div_two_pow_atTop (A α : ℝ) (hα : 0 < α) :
    Tendsto (fun k : ℕ => A / (2 : ℝ) ^ (α * (k : ℝ))) atTop (𝓝 0) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 := tendsto_const_nhds (x := A).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt1)
  rw [mul_zero] at h1
  refine h1.congr fun k => ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast r k, ← Real.rpow_mul (by norm_num)]
  congr 2; ring

private lemma tendsto_const_div_nat_atTop (A : ℝ) :
    Tendsto (fun k : ℕ => A / (k : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul A

/-- **Sharp Korec-Chernoff Dyadic-Shell Bound for `E_γ(c)` (`0` Axioms, `γ ∈ (log₃ 2⁻¹, 1]`).** -/
theorem odd_c_korec_excursion_shell_bound {c : ℕ} (hc_odd : c % 2 = 1)
    {γ β : ℝ} (hγ_lo : Real.log 3 / Real.log 4 < γ) (hγ_hi : γ ≤ 1)
    (hβ : binaryEntropyC (γ * (Real.log 2 / Real.log 3)) < β) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ((dyadicShell (oddCKorecExcursionSet c γ) k).card : ℝ) ≤ (2 : ℝ) ^ (β * (k : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  set p₀ : ℝ := γ * (Real.log 2 / Real.log 3)
  have hp0_half : 1 / 2 < p₀ := by
    have h1 : Real.log 3 < 2 * γ * Real.log 2 := by
      have := (div_lt_iff₀ (by linarith [hlog4])).mp hγ_lo; rw [hlog4] at this; linarith
    dsimp [p₀]; rw [mul_div_assoc', lt_div_iff₀ hlog3]; linarith
  have hp0_lt1 : p₀ < 1 := by
    have h23 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    have : p₀ ≤ Real.log 2 / Real.log 3 := by dsimp [p₀]; nlinarith [div_pos hlog2 hlog3]
    linarith
  have hcont := (binaryEntropyC_continuousAt_of_mem (by linarith) hp0_lt1).eventually (eventually_lt_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont
  let ε : ℝ := min (δ / 2) ((p₀ - 1 / 2) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  let p : ℝ := p₀ - ε
  have hp_half : 1 / 2 < p := by dsimp [p, ε]; linarith [min_le_right (δ / 2) ((p₀ - 1 / 2) / 2)]
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hHp_lt : binaryEntropyC p < β := hball (by
    rw [Real.dist_eq, show p - p₀ = -ε by dsimp [p]; ring, abs_neg, abs_of_pos hε_pos]
    linarith [min_le_left (δ / 2) ((p₀ - 1 / 2) / 2)])
  have ht1 := tendsto_const_div_nat_atTop (Real.log 2 / Real.log 3)
  have ht2 := tendsto_const_mul_div_two_pow_atTop ((c : ℝ) / (3 * Real.log 3)) γ (by linarith [div_pos hlog3 (by linarith : 0 < Real.log 4)])
  have ht := ht1.add ht2
  rw [add_zero] at ht
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε_pos))
  refine ⟨max 1 k₁, le_max_left _ _, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hγ_pos : 0 < γ := lt_trans (div_pos hlog3 (by linarith)) hγ_lo
  have hsmall := hk₁ k (le_trans (le_max_right _ _) hk)
  have hones : ∀ n ∈ dyadicShell (oddCKorecExcursionSet c γ) k, p * (k : ℝ) ≤ (onesCountC c k n : ℝ) := by
    intro n hn
    have ⟨hico, _, hfloor⟩ := Finset.mem_filter.mp hn
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hico
    let B : ℝ := (2 : ℝ) ^ (γ * (k : ℝ))
    have hB_pos : 0 < B := by positivity
    have hmin_B : ∀ j ≤ k, B ≤ ((collatzShortcutC c)^[j] n : ℝ) := fun j _ => by
      have h1 : (2 : ℝ) ^ (γ * (k : ℝ)) ≤ (n : ℝ) ^ γ := by
        have h2k : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_lo
        calc (2 : ℝ) ^ (γ * (k : ℝ)) = ((2 : ℝ) ^ (k : ℝ)) ^ γ := by
              rw [← Real.rpow_mul (by norm_num), mul_comm]
          _ = ((2 : ℝ) ^ k) ^ γ := by rw [Real.rpow_natCast]
          _ ≤ (n : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) h2k hγ_pos.le
      exact h1.trans (hfloor j)
    have hlb := onesCountC_ge_of_shell_floor hc_odd hB_pos hn_hi hmin_B
    have hlogB : Real.log B = γ * (k : ℝ) * Real.log 2 := by
      dsimp [B]; rw [Real.log_rpow (by norm_num)]
    have heq : (Real.log B - Real.log 2 - (k : ℝ) * (c : ℝ) / (3 * B)) / Real.log 3 =
        (p₀ - (Real.log 2 / Real.log 3 / (k : ℝ) + (c : ℝ) / (3 * Real.log 3) / B)) * (k : ℝ) := by
      rw [hlogB]; dsimp [p₀, B]
      field_simp [hlog3.ne', hk_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
      ring
    have hpm : p * (k : ℝ) ≤ (Real.log B - Real.log 2 - (k : ℝ) * (c : ℝ) / (3 * B)) / Real.log 3 := by
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ hk_pos.le
      dsimp [p]; linarith
    exact hpm.trans hlb
  exact (dyadic_shell_high_ones_card_le_odd_c hc_odd hp_half hp_lt1 hones).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hHp_lt.le hk_pos.le))

/-- **Explicit Finite-`N` Power-Saving Natural Density for `E_γ(c)` (`0` Axioms, No `2x` Loss).** -/
theorem odd_c_korec_excursion_finite_N_natDensity {c : ℕ} (hc_odd : c % 2 = 1)
    {γ β : ℝ} (hγ_lo : Real.log 3 / Real.log 4 < γ) (hγ_hi : γ ≤ 1)
    (hβ : binaryEntropyC (γ * (Real.log 2 / Real.log 3)) < β) (hβ_lt1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, 1 ≤ N →
        natDensity (oddCKorecExcursionSet c γ) N ≤ C * (N : ℝ) ^ (-(1 - β))) ∧
      HasDyadicShellDecay (oddCKorecExcursionSet c γ) ∧
      HasNaturalDensityZero (oddCKorecExcursionSet c γ) ∧
      (∀ N : ℕ, 1 ≤ N →
        natDensity {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ γ)) n} N ≤
          C * (N : ℝ) ^ (-(1 - β))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hγ_pos : 0 < γ := lt_trans (div_pos hlog3 (by linarith)) hγ_lo
  have hp0_pos : 0 < γ * (Real.log 2 / Real.log 3) := by positivity
  have hp0_lt1 : γ * (Real.log 2 / Real.log 3) < 1 := by
    have h23 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    nlinarith [div_pos hlog2 hlog3]
  have hβ_pos : 0 < β := (binaryEntropyC_pos_of_mem hp0_pos hp0_lt1).trans hβ
  obtain ⟨k₀, _, hsh⟩ := odd_c_korec_excursion_shell_bound hc_odd hγ_lo hγ_hi hβ
  obtain ⟨C, hC_pos, _, hnd⟩ := dyadic_shell_rpow_to_sharp_prefix_and_natDensity hβ_pos hβ_lt1 hsh
  have hdec : HasDyadicShellDecay (oddCKorecExcursionSet c γ) := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]; intro η hη
    have hl : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((β - 1) * (k : ℝ))) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (β - 1))
        (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      exact h.congr fun k => by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hl η hη
    refine ⟨max k₀ k₁, fun k hk => ?_⟩
    have hnn : 0 ≤ dyadicShellDensity (oddCKorecExcursionSet c γ) k := by
      unfold dyadicShellDensity; positivity
    have hbound : dyadicShellDensity (oddCKorecExcursionSet c γ) k ≤ (2 : ℝ) ^ ((β - 1) * (k : ℝ)) := by
      unfold dyadicShellDensity
      calc ((dyadicShell (oddCKorecExcursionSet c γ) k).card : ℝ) / (2 : ℝ) ^ k
          ≤ (2 : ℝ) ^ (β * (k : ℝ)) / (2 : ℝ) ^ (k : ℝ) := by
            rw [Real.rpow_natCast]
            exact div_le_div_of_nonneg_right (hsh k (le_trans (le_max_left _ _) hk)) (by positivity)
        _ = (2 : ℝ) ^ ((β - 1) * (k : ℝ)) := by
            rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
    have h1 := hk₁ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hbound.trans_lt h1
  have hsub_mb : {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ γ)) n} ⊆ oddCKorecExcursionSet c γ :=
    fun n ⟨hn1, hall⟩ => ⟨hn1, fun t =>
      (Nat.lt_floor_add_one ((n : ℝ) ^ γ)).le.trans (by exact_mod_cast hall t)⟩
  have hnd_mb : ∀ N : ℕ, 1 ≤ N →
      natDensity {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ γ)) n} N ≤
        C * (N : ℝ) ^ (-(1 - β)) := fun N hN => by
    refine le_trans ?_ (hnd N hN)
    unfold natDensity
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun n hn => by
      rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hsub_mb hn.2⟩
  exact ⟨C, hC_pos, hnd, hdec, dyadic_shell_decay_implies_natural_density_zero _ hdec, hnd_mb⟩

/-! ## 3. Global `M_α(c)` Sub-Unit `σ`-Summability & Counting (Direct `c k / (3 α 2^k) → 0`) -/

/-- **Direct Dyadic-Shell Bound for `M_α(c)` (`0` Axioms, Every `α > 0`, `β > H₂(log₃ 2)`).**
Uses `c k / (3 α 2^k) → 0` directly (never reducing to `E_γ(c)` for `γ < 1`). -/
theorem odd_c_global_min_shell_bound {c : ℕ} (hc_odd : c % 2 = 1)
    {α β : ℝ} (hα : 0 < α) (hβ : binaryEntropyC (Real.log 2 / Real.log 3) < β) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ((dyadicShell (oddCGlobalMinSet c α) k).card : ℝ) ≤ (2 : ℝ) ^ (β * (k : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p₀ : ℝ := Real.log 2 / Real.log 3
  have hp0_half : 1 / 2 < p₀ := (lt_div_iff₀ hlog3).mpr (by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 1 < (2 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at hl; norm_cast at hl; linarith)
  have hp0_lt1 : p₀ < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hcont := (binaryEntropyC_continuousAt_of_mem (by linarith) hp0_lt1).eventually (eventually_lt_nhds hβ)
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont
  let ε : ℝ := min (δ / 2) ((p₀ - 1 / 2) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  let p : ℝ := p₀ - ε
  have hp_half : 1 / 2 < p := by dsimp [p, ε]; linarith [min_le_right (δ / 2) ((p₀ - 1 / 2) / 2)]
  have hp_lt1 : p < 1 := by dsimp [p]; linarith
  have hHp_lt : binaryEntropyC p < β := hball (by
    rw [Real.dist_eq, show p - p₀ = -ε by dsimp [p]; ring, abs_neg, abs_of_pos hε_pos]
    linarith [min_le_left (δ / 2) ((p₀ - 1 / 2) / 2)])
  have ht := (tendsto_const_div_nat_atTop ((Real.log 2 - Real.log α) / Real.log 3)).add
    (tendsto_const_mul_div_two_pow_atTop ((c : ℝ) / (3 * α * Real.log 3)) 1 one_pos)
  rw [add_zero] at ht
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε_pos))
  refine ⟨max 1 k₁, le_max_left _ _, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hsmall := hk₁ k (le_trans (le_max_right _ _) hk)
  have hones : ∀ n ∈ dyadicShell (oddCGlobalMinSet c α) k, p * (k : ℝ) ≤ (onesCountC c k n : ℝ) := by
    intro n hn
    have ⟨hico, _, hfloor⟩ := Finset.mem_filter.mp hn
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hico
    let B : ℝ := α * (2 : ℝ) ^ k
    have hB_pos : 0 < B := by positivity
    have hmin_B : ∀ j ≤ k, B ≤ ((collatzShortcutC c)^[j] n : ℝ) := fun j _ =>
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_lo : (2 : ℝ) ^ k ≤ (n : ℝ)) hα.le).trans (hfloor j)
    have hlb := onesCountC_ge_of_shell_floor hc_odd hB_pos hn_hi hmin_B
    have hlogB : Real.log B = Real.log α + (k : ℝ) * Real.log 2 := by
      dsimp [B]; rw [Real.log_mul hα.ne' (by positivity), Real.log_pow]
    have h2k_eq : (2 : ℝ) ^ (1 * (k : ℝ)) = (2 : ℝ) ^ k := by rw [one_mul, Real.rpow_natCast]
    have heq : (Real.log B - Real.log 2 - (k : ℝ) * (c : ℝ) / (3 * B)) / Real.log 3 =
        (p₀ - ((Real.log 2 - Real.log α) / Real.log 3 / (k : ℝ) +
          (c : ℝ) / (3 * α * Real.log 3) / (2 : ℝ) ^ (1 * (k : ℝ)))) * (k : ℝ) := by
      rw [hlogB, h2k_eq]; dsimp [p₀, B]
      field_simp [hlog3.ne', hk_pos.ne', hα.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
    have hpm : p * (k : ℝ) ≤ (Real.log B - Real.log 2 - (k : ℝ) * (c : ℝ) / (3 * B)) / Real.log 3 := by
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ hk_pos.le
      dsimp [p]; linarith
    exact hpm.trans hlb
  exact (dyadic_shell_high_ones_card_le_odd_c hc_odd hp_half hp_lt1 hones).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hHp_lt.le hk_pos.le))

/-- **Global `M_α(c)` Sub-Unit `σ`-Summability & Counting Bound (`0` Axioms).** -/
theorem odd_c_global_min_rpow_summable_and_count {c : ℕ} (hc_odd : c % 2 = 1)
    {α σ : ℝ} (hα : 0 < α) (hσ : binaryEntropyC (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      (∀ X : ℕ, 1 ≤ X → (natCount (oddCGlobalMinSet c α) X : ℝ) ≤ C_σ * (X : ℝ) ^ σ) ∧
      (∀ S : Finset ℕ, (∀ n ∈ S, n ∈ oddCGlobalMinSet c α) →
        ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ σ ≤ C_σ) ∧
      Summable (fun n : ℕ => if n ∈ oddCGlobalMinSet c α then (1 : ℝ) / (n : ℝ) ^ σ else 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hH_pos : 0 < binaryEntropyC (Real.log 2 / Real.log 3) :=
    binaryEntropyC_pos_of_mem (div_pos hlog2 hlog3)
      ((div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  have hH_lt1 : binaryEntropyC (Real.log 2 / Real.log 3) < 1 :=
    lt_trans binaryEntropyC_log3_two_lt_nineteen_twentieths (by norm_num)
  let β : ℝ := (binaryEntropyC (Real.log 2 / Real.log 3) + min σ 1) / 2
  have hH_lt_β : binaryEntropyC (Real.log 2 / Real.log 3) < β := by
    dsimp [β]; linarith [lt_min hσ hH_lt1]
  have hβ_lt_σ : β < σ := by dsimp [β]; linarith [min_le_left σ 1, lt_min hσ hH_lt1]
  have hβ_lt1 : β < 1 := by dsimp [β]; linarith [min_le_right σ 1, lt_min hσ hH_lt1]
  have hβ_pos : 0 < β := hH_pos.trans hH_lt_β
  have hσ_pos : 0 < σ := hβ_pos.trans hβ_lt_σ
  obtain ⟨k₀, _, hsh⟩ := odd_c_global_min_shell_bound hc_odd hα hH_lt_β
  obtain ⟨C_cnt, hCcnt_pos, hpref, _⟩ := dyadic_shell_rpow_to_sharp_prefix_and_natDensity hβ_pos hβ_lt1 hsh
  let q : ℝ := (2 : ℝ) ^ (β - σ)
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_sum : ℝ := (2 : ℝ) ^ k₀ + 1 / (1 - q)
  let C_σ : ℝ := max C_cnt C_sum
  have hC_σ_pos : 0 < C_σ := lt_of_lt_of_le hCcnt_pos (le_max_left _ _)
  have hfin : ∀ S : Finset ℕ, (∀ n ∈ S, n ∈ oddCGlobalMinSet c α) →
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ σ ≤ C_sum := fun S hSM => by
    let Kmax := max k₀ (Nat.log 2 (S.sup id) + 1)
    let S_low := S.filter (fun n => n < 2 ^ k₀)
    let S_sh : ℕ → Finset ℕ := fun k => S.filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1))
    have hsub : S ⊆ S_low ∪ (Finset.Ico k₀ Kmax).biUnion S_sh := fun n hn => by
      by_cases hlt : n < 2 ^ k₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        have hn1 : 1 ≤ n := (hSM n hn).1
        have hk_ge : k₀ ≤ Nat.log 2 n :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
        have hk_lt : Nat.log 2 n < Kmax :=
          lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.le_sup (f := id) hn)))
            (le_max_right _ _)
        exact ⟨Nat.log 2 n, Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩,
          Finset.mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega),
            Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩⟩
    have hlow : ∑ n ∈ S_low, (1 : ℝ) / (n : ℝ) ^ σ ≤ (2 : ℝ) ^ k₀ := by
      have hterm : ∑ n ∈ S_low, (1 : ℝ) / (n : ℝ) ^ σ ≤ (S_low.card : ℝ) := by
        calc ∑ n ∈ S_low, (1 : ℝ) / (n : ℝ) ^ σ
            ≤ ∑ _n ∈ S_low, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hSM n (Finset.mem_filter.mp hn).1).1
              exact (div_le_one (Real.rpow_pos_of_pos (by linarith) σ)).mpr
                (Real.one_le_rpow hn1 hσ_pos.le)
          _ = (S_low.card : ℝ) := by simp
      have hcard : S_low.card ≤ 2 ^ k₀ := by
        calc S_low.card ≤ (Finset.range (2 ^ k₀)).card :=
              Finset.card_le_card fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          _ = 2 ^ k₀ := Finset.card_range _
      exact hterm.trans (by exact_mod_cast hcard)
    have hsh_sum : ∀ k ∈ Finset.Ico k₀ Kmax, ∑ n ∈ S_sh k, (1 : ℝ) / (n : ℝ) ^ σ ≤ q ^ k :=
      fun k hk => by
        have hsub_k : S_sh k ⊆ dyadicShell (oddCGlobalMinSet c α) k := fun n hn =>
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2,
            hSM n (Finset.mem_filter.mp hn).1⟩
        have hcard_R : ((S_sh k).card : ℝ) ≤ (2 : ℝ) ^ (β * (k : ℝ)) :=
          (by exact_mod_cast Finset.card_le_card hsub_k : ((S_sh k).card : ℝ) ≤ _).trans
            (hsh k (Finset.mem_Ico.mp hk).1)
        calc ∑ n ∈ S_sh k, (1 : ℝ) / (n : ℝ) ^ σ
            ≤ ∑ _n ∈ S_sh k, (1 : ℝ) / ((2 : ℝ) ^ k) ^ σ := Finset.sum_le_sum fun n hn =>
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hn).2.1) hσ_pos.le)
          _ = ((S_sh k).card : ℝ) / ((2 : ℝ) ^ k) ^ σ := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 : ℝ) ^ (β * (k : ℝ)) / ((2 : ℝ) ^ k) ^ σ :=
              div_le_div_of_nonneg_right hcard_R (by positivity)
          _ = q ^ k := by
              dsimp [q]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_sub (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (β - σ)) k,
                ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hhi : ∑ k ∈ Finset.Ico k₀ Kmax, ∑ n ∈ S_sh k, (1 : ℝ) / (n : ℝ) ^ σ ≤ 1 / (1 - q) := by
      have h1 : ∑ k ∈ Finset.Ico k₀ Kmax, ∑ n ∈ S_sh k, (1 : ℝ) / (n : ℝ) ^ σ ≤
          ∑ k ∈ Finset.range Kmax, q ^ k :=
        (Finset.sum_le_sum hsh_sum).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            (fun _ _ _ => by positivity))
      have h2 : ∑ k ∈ Finset.range Kmax, q ^ k ≤ 1 / (1 - q) := by
        rw [geom_sum_eq hq_lt1.ne, show (q ^ Kmax - 1) / (q - 1) = (1 - q ^ Kmax) / (1 - q) by
          field_simp [sub_ne_zero.mpr hq_lt1.ne]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ q) Kmax])
          (by linarith)
      exact h1.trans h2
    have hdisj_low : Disjoint S_low ((Finset.Ico k₀ Kmax).biUnion S_sh) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      have hlt : n < 2 ^ k₀ := (Finset.mem_filter.mp hn1).2
      rcases Finset.mem_biUnion.mp hn2 with ⟨k, hk, hnk⟩
      have hge : 2 ^ k ≤ n := (Finset.mem_filter.mp hnk).2.1
      have hpow : 2 ^ k₀ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Finset.mem_Ico.mp hk).1
      omega
    have hdisj_sh : Set.PairwiseDisjoint (Finset.Ico k₀ Kmax : Set ℕ) S_sh := by
      intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2; have h2 := (Finset.mem_filter.mp hn2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k₁ + 1 ≤ k₂); omega
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k₂ + 1 ≤ k₁); omega
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ σ
        ≤ ∑ n ∈ S_low ∪ (Finset.Ico k₀ Kmax).biUnion S_sh, (1 : ℝ) / (n : ℝ) ^ σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ n ∈ S_low, (1 : ℝ) / (n : ℝ) ^ σ +
            ∑ n ∈ (Finset.Ico k₀ Kmax).biUnion S_sh, (1 : ℝ) / (n : ℝ) ^ σ :=
          Finset.sum_union hdisj_low
      _ = ∑ n ∈ S_low, (1 : ℝ) / (n : ℝ) ^ σ +
            ∑ k ∈ Finset.Ico k₀ Kmax, ∑ n ∈ S_sh k, (1 : ℝ) / (n : ℝ) ^ σ := by
          rw [Finset.sum_biUnion hdisj_sh]
      _ ≤ (2 : ℝ) ^ k₀ + 1 / (1 - q) := add_le_add hlow hhi
  have hsum_all : Summable (fun n : ℕ => if n ∈ oddCGlobalMinSet c α then (1 : ℝ) / (n : ℝ) ^ σ else 0) :=
    summable_of_sum_range_le (c := C_sum)
      (fun n => by split_ifs <;> positivity)
      fun N => by
        rw [← Finset.sum_filter]
        exact hfin _ fun n hn => (Finset.mem_filter.mp hn).2
  refine ⟨C_σ, hC_σ_pos, ?_, ?_, hsum_all⟩
  · intro X hX
    calc (natCount (oddCGlobalMinSet c α) X : ℝ)
        ≤ C_cnt * (X : ℝ) ^ β := hpref X hX
      _ ≤ C_cnt * (X : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hβ_lt_σ.le)
            hCcnt_pos.le
      _ ≤ C_σ * (X : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro S hSM; exact (hfin S hSM).trans (le_max_right _ _)

/-- Explicit `σ = 19 / 20` instantiation of global `M_α(c)` power summability & counting. -/
theorem odd_c_global_min_nineteen_twentieths_summable {c : ℕ} (hc_odd : c % 2 = 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ X : ℕ, 1 ≤ X →
        (natCount (oddCGlobalMinSet c α) X : ℝ) ≤ C * (X : ℝ) ^ (19 / 20 : ℝ)) ∧
      Summable (fun n : ℕ =>
        if n ∈ oddCGlobalMinSet c α then (1 : ℝ) / (n : ℝ) ^ (19 / 20 : ℝ) else 0) := by
  obtain ⟨C, hC, hcnt, _, hsum⟩ := odd_c_global_min_rpow_summable_and_count hc_odd hα
    binaryEntropyC_log3_two_lt_nineteen_twentieths
  exact ⟨C, hC, hcnt, hsum⟩

/-! ## 4. Explicit `3x + 5` Cycle-Minimum Witnesses & `5x + 1` Threshold Contrast -/

private lemma mem_oddCGlobalMinSet_one_of_period {c p x : ℕ} (hx : 1 ≤ x) (hp : 0 < p)
    (hper : (collatzShortcutC c)^[p] x = x)
    (hmin : ∀ j < p, x ≤ (collatzShortcutC c)^[j] x) :
    x ∈ oddCGlobalMinSet c 1 := by
  refine ⟨hx, fun t => ?_⟩
  rw [one_mul]
  have hmod : (collatzShortcutC c)^[t] x = (collatzShortcutC c)^[t % p] x := by
    conv_lhs => rw [← Nat.div_add_mod t p, add_comm, Function.iterate_add_apply]
    have hdiv : ∀ q : ℕ, (collatzShortcutC c)^[p * q] x = x := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    rw [hdiv (t / p)]
  rw [hmod]
  exact_mod_cast hmin (t % p) (Nat.mod_lt t hp)

/-- Explicit `3x + 5` positive cycle minima `1, 19, 23` all belong to `M_1(5)`. -/
theorem cycle3x5_minima_mem_global_min :
    1 ∈ oddCGlobalMinSet 5 1 ∧ 19 ∈ oddCGlobalMinSet 5 1 ∧ 23 ∈ oddCGlobalMinSet 5 1 :=
  ⟨mem_oddCGlobalMinSet_one_of_period (p := 3) (by decide) (by decide) (by decide)
      (by intro j hj; interval_cases j <;> decide),
   mem_oddCGlobalMinSet_one_of_period (p := 5) (by decide) (by decide) (by decide)
      (by intro j hj; interval_cases j <;> decide),
   mem_oddCGlobalMinSet_one_of_period (p := 5) (by decide) (by decide) (by decide)
      (by intro j hj; interval_cases j <;> decide)⟩

/-- Exact `3x + c` versus `5x + 1` Korec-Chernoff threshold separation (`log₄ 3 < 1 < log₄ 5`
and `log₅ 2 < 1 / 2 < log₃ 2`). -/
theorem three_x_plus_c_vs_five_x_plus_one_threshold_contrast :
    Real.log 3 / Real.log 4 < 1 ∧ 1 < Real.log 5 / Real.log 4 ∧
    Real.log 2 / Real.log 5 < 1 / 2 ∧ 1 / 2 < Real.log 2 / Real.log 3 := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨(div_lt_one hl4).mpr (Real.log_lt_log (by norm_num) (by norm_num)),
          (one_lt_div hl4).mpr (Real.log_lt_log (by norm_num) (by norm_num)),
          (div_lt_iff₀ hl5).mpr ?_,
          (lt_div_iff₀ hl3).mpr ?_⟩
  · have hl := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 2 < (5 : ℝ))
    rw [Real.log_pow] at hl; norm_cast at hl; linarith
  · have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ 2)
    rw [Real.log_pow] at hl; norm_cast at hl; linarith

end

end PostTaoBridge.OddCKorecPowerDensityAndGlobalMinBase

/- APAF Bioinformatics | OddCKorecPowerDensityAndGlobalMinBase.lean | Approved | 2026-12-26 -/
