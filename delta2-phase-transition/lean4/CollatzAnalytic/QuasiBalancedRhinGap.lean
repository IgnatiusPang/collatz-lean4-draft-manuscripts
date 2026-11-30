import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import CollatzAnalytic.NoTwoSwapCycles
import CollatzAnalytic.CircularKSwapPigeonhole
import CollatzAnalytic.TwoLogMeasureSharp

/-!
# Zero-Calculus Block-Exponent Discharge of `h_rhin_gap` for Arbitrary `(k, D₀)`

Provides explicit polynomial thresholds above which `2 ^ (S - W)` (`W := (k - 1) * S / k`)
strictly dominates the `k`-swap `{2, 3}`-cofactor prefactor `k * 3 ^ (D₀ + 1)` times Rhin's
or Phase 40's polynomial linear-form denominator, without taking logarithms or derivatives:

1. **`rhinKSwapCutoff k D₀ := 20 * k * (k + D₀ + 10)` & `k_swap_exp_dominance_nat`:**
   Uses a 20-block exponent split (`14` blocks to swallow `S ^ 14` and `6` blocks to swallow
   `4 * 10 ^ 15 * k * 3 ^ (D₀ + 1)`), proving `k_swap_rhin_gap` against any bound
   `C * S ^ (-mu) ≤ S * Real.log 2 - A * Real.log 3` with `1 / 10^15 ≤ C` and `mu ≤ 14`.
2. **`no_quasi_balanced_k_swap_cycle_rhin_cutoff` & `no_periodic_circular_k_swap_cycle_rhin_cutoff`:**
   End-to-end exclusions plugging `k_swap_rhin_gap` directly into `QuasiBalancedKSwap` and
   `CircularKSwapPigeonhole`.
3. **`unconditionalKSwapCutoff k D₀ := max 23603 (100 * k * (k + D₀ + 27))` &
   `no_periodic_circular_k_swap_cycle_poly_cutoff_unconditional`:**
   100-block companion (`85` blocks for `S ^ 85`, `15` blocks for `(11801 ^ 28 + 1) * k * 3 ^ (D₀ + 1)`)
   discharged 100% unconditionally against `CollatzAnalytic.scaledRhinForm23_main` (zero Rhin
   hypothesis, zero `bitLen S` formula, zero `2 ^ 27` sieve).
-/

namespace CollatzAnalytic.QuasiBalancedRhinGap

open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.NoTwoSwapCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.QuasiBalancedKSwap
open CollatzAnalytic.CircularKSwapPigeonhole

/-!
## 1. Explicit Threshold `rhinKSwapCutoff k D₀ = 20 * k * (k + D₀ + 10)` & Pure `ℕ` Dominance
-/

/-- Explicit closed-form threshold above which `2 ^ (S - W)` strictly dominates the `k`-swap cofactor
times Rhin's `S ^ 14` polynomial denominator.
(E.g. for `k = 2, D₀ = 1`: `S₀ = 520`; for `k = 3, D₀ = 2`: `S₀ = 900`.) -/
def rhinKSwapCutoff (k D₀ : ℕ) : ℕ :=
  20 * k * (k + D₀ + 10)

/-- Concrete benchmark values (`k = 2, D₀ = 1 ↦ 520`, `k = 3, D₀ = 2 ↦ 900`). -/
theorem rhinKSwapCutoff_examples :
    rhinKSwapCutoff 2 1 = 520 ∧ rhinKSwapCutoff 3 2 = 900 := by
  decide

/-- Elementary bound `n < 2 ^ n` for all `n : ℕ`. -/
lemma lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega

/-- Base-case inequality at `q₀ = k + 10`: `20 * k * (k + 11) ≤ 2 ^ (k + 10)` for all `k ≥ 1`. -/
lemma base_linear_le_two_pow : ∀ k : ℕ, 1 ≤ k → 20 * k * (k + 11) ≤ 2 ^ (k + 10) := by
  intro k hk
  induction hk with
  | refl => norm_num
  | @step m hm ih =>
    have hm' : 1 ≤ m := hm
    rcases eq_or_lt_of_le hm' with rfl | hm_ge2
    · norm_num
    · have h_quad : (m + 1) * (m + 12) ≤ 2 * (m * (m + 11)) := by nlinarith
      calc 20 * (m + 1) * (m + 12)
          = 20 * ((m + 1) * (m + 12)) := by ring
        _ ≤ 20 * (2 * (m * (m + 11))) := Nat.mul_le_mul_left 20 h_quad
        _ = 2 * (20 * m * (m + 11)) := by ring
        _ ≤ 2 * 2 ^ (m + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 10) := by rw [pow_succ]; ring

/-- Step induction in `q`: for ALL `q ≥ k + 10` (`1 ≤ k`), `20 * k * (q + 1) ≤ 2 ^ q`. -/
lemma mul20k_succ_le_two_pow {k q : ℕ} (hk : 1 ≤ k) (hq : k + 10 ≤ q) :
    20 * k * (q + 1) ≤ 2 ^ q := by
  induction hq with
  | refl => exact base_linear_le_two_pow k hk
  | @step j hj ih =>
    have hk_pow : k < 2 ^ k := lt_two_pow_self k
    have h20k : 20 * k ≤ 2 ^ j := by
      have h_k10 : 2 ^ (k + 10) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have h_split : 2 ^ (k + 10) = 1024 * 2 ^ k := by rw [pow_add]; norm_num; ring
      omega
    calc 20 * k * (j + 1 + 1)
        = 20 * k * (j + 1) + 20 * k := by ring
      _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add ih h20k
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- Gap exponent lower bound: for `W = (k - 1) * S / k` and `1 ≤ k`, `S / k ≤ S - W`. -/
lemma div_le_sub_pred_mul_div {S k : ℕ} (hk : 1 ≤ k) :
    S / k ≤ S - (k - 1) * S / k := by
  have h_sup : (k - 1) * S / k + S / k ≤ ((k - 1) * S + S) / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have h1 : ((k - 1) * S / k) * k ≤ (k - 1) * S := Nat.div_mul_le_self _ _
    have h2 : (S / k) * k ≤ S := Nat.div_mul_le_self _ _
    linarith
  have h_id : ((k - 1) * S + S) / k = S := by
    have : (k - 1) * S + S = k * S := by
      calc (k - 1) * S + S = (k - 1) * S + 1 * S := by ring
        _ = (k - 1 + 1) * S := (Nat.add_mul (k - 1) 1 S).symm
        _ = k * S := by rw [Nat.sub_add_cancel hk]
    rw [this, Nat.mul_div_right S hk]
  rw [h_id] at h_sup
  omega

/-- **Core Zero-Calculus `ℕ` Exponential Inequality (`S ≥ rhinKSwapCutoff k D₀`):**
For ANY `k ≥ 1`, `D₀ : ℕ`, and `S ≥ 20 * k * (k + D₀ + 10)`:
`4 * 10^15 * S^14 * (k * 3^(D₀ + 1) * 2^((k - 1) * S / k)) < 2^S`. -/
theorem k_swap_exp_dominance_nat {k D₀ S : ℕ}
    (hk : 1 ≤ k) (hS : rhinKSwapCutoff k D₀ ≤ S) :
    4 * 10 ^ 15 * S ^ 14 * (k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k)) < 2 ^ S := by
  unfold rhinKSwapCutoff at hS
  set W := (k - 1) * S / k
  set m := S / k
  set q := m / 20
  have hm_ge : 20 * (k + D₀ + 10) ≤ m := by
    dsimp [m]
    apply (Nat.le_div_iff_mul_le hk).mpr
    linarith
  have hq_ge : k + D₀ + 10 ≤ q := by omega
  have hS_le_20k : S ≤ 20 * k * (q + 1) := by
    have h1 : S < k * (m + 1) := by
      dsimp [m]
      have := Nat.lt_div_mul_add (a := S) (b := k) hk
      linarith
    have h2 : m < 20 * (q + 1) := by omega
    nlinarith
  have hS_le_pow : S ≤ 2 ^ q :=
    le_trans hS_le_20k (mul20k_succ_le_two_pow hk (by omega : k + 10 ≤ q))
  have hS14 : S ^ 14 ≤ 2 ^ (14 * q) := by
    calc S ^ 14 ≤ (2 ^ q) ^ 14 := Nat.pow_le_pow_left hS_le_pow 14
      _ = 2 ^ (14 * q) := by rw [← pow_mul, mul_comm]
  have h_c1 : 4 * 10 ^ 15 < 2 ^ 52 := by norm_num
  have h_c2 : k < 2 ^ k := lt_two_pow_self k
  have h_c3 : 3 ^ (D₀ + 1) ≤ 2 ^ (2 * D₀ + 2) := by
    calc 3 ^ (D₀ + 1)
        ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_left (by norm_num) (D₀ + 1)
      _ = (2 ^ 2) ^ (D₀ + 1) := by norm_num
      _ = 2 ^ (2 * D₀ + 2) := by rw [← pow_mul]; ring_nf
  have h_pref : 4 * 10 ^ 15 * k * 3 ^ (D₀ + 1) < 2 ^ (54 + k + 2 * D₀) := by
    have hp1 : 4 * 10 ^ 15 * k < 2 ^ 52 * 2 ^ k :=
      Nat.mul_lt_mul_of_lt_of_le' h_c1 (le_of_lt h_c2) (by positivity)
    calc 4 * 10 ^ 15 * k * 3 ^ (D₀ + 1)
        < (2 ^ 52 * 2 ^ k) * 2 ^ (2 * D₀ + 2) :=
          Nat.mul_lt_mul_of_lt_of_le' hp1 h_c3 (by positivity)
      _ = 2 ^ (54 + k + 2 * D₀) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h_exp_le_m : (54 + k + 2 * D₀) + 14 * q ≤ m := by omega
  have hm_le_sub : m ≤ S - W := div_le_sub_pred_mul_div hk
  have hW_le_S : W ≤ S := by
    dsimp [W]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right S (Nat.sub_le k 1)
  have hS14_pos : 0 < S ^ 14 := by
    have : 1 ≤ S := by nlinarith
    positivity
  calc 4 * 10 ^ 15 * S ^ 14 * (k * 3 ^ (D₀ + 1) * 2 ^ W)
      = ((4 * 10 ^ 15 * k * 3 ^ (D₀ + 1)) * S ^ 14) * 2 ^ W := by ring
    _ < (2 ^ (54 + k + 2 * D₀) * 2 ^ (14 * q)) * 2 ^ W := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        exact Nat.mul_lt_mul_of_lt_of_le' h_pref hS14 (by positivity)
    _ = 2 ^ (((54 + k + 2 * D₀) + 14 * q) + W) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ S := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega

/-!
## 2. Main Real-Linear-Form Bridge Discharging `h_rhin_gap`
-/

/-- **Zero-Calculus `h_rhin_gap` Theorem (`k_swap_rhin_gap`):**
For ANY `k ≥ 1`, `D₀ : ℕ`, and `S ≥ rhinKSwapCutoff k D₀ = 20 * k * (k + D₀ + 10)` with `3 ^ A < 2 ^ S`,
Rhin's effective bound `C * S^(-mu) ≤ S * log 2 - A * log 3` (`C ≥ 10^-15`, `mu ≤ 14`) immediately
implies `k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A`. -/
theorem k_swap_rhin_gap {k D₀ S A : ℕ}
    (hk : 1 ≤ k)
    (hS : rhinKSwapCutoff k D₀ ≤ S)
    (h_lt : 3 ^ A < 2 ^ S)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : C * (S : ℝ) ^ (-mu) ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  have hS_pos : 1 ≤ S := by
    unfold rhinKSwapCutoff at hS; nlinarith
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
  have h_rpow : (1 : ℝ) / (S : ℝ) ^ 14 ≤ (S : ℝ) ^ (-mu) := by
    rw [one_div, ← Real.rpow_natCast (S : ℝ) 14, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hS_ge1 (by push_cast; linarith)
  set δ := ((1 : ℝ) / (2 * 10 ^ 15)) / (S : ℝ) ^ 14
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one (by positivity)]
    linarith [one_le_pow₀ (n := 14) hS_ge1]
  have hδ_lt_Λ : δ < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have h1 : δ < ((1 : ℝ) / 10 ^ 15) * ((1 : ℝ) / (S : ℝ) ^ 14) := by
      dsimp [δ]
      rw [div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    have h2 : ((1 : ℝ) / 10 ^ 15) * ((1 : ℝ) / (S : ℝ) ^ 14) ≤ C * (S : ℝ) ^ (-mu) :=
      mul_le_mul hC h_rpow (by positivity) (le_trans (by positivity) hC)
    exact lt_of_lt_of_le h1 (le_trans h2 h_rhin)
  have h_gap := pow_diff_gt_of_linear_form_gt hδ_pos hδ_lt_Λ
  have h_half : δ / 2 < δ / (1 + δ) :=
    div_lt_div_of_pos_left hδ_pos (by linarith) (by linarith)
  set Target : ℕ := k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k)
  have h_nat := k_swap_exp_dominance_nat hk hS
  have h_cast : (4 : ℝ) * 10 ^ 15 * (S : ℝ) ^ 14 * (Target : ℝ) < (2 : ℝ) ^ S := by
    exact_mod_cast h_nat
  have h_dom : (Target : ℝ) < (δ / 2) * (2 : ℝ) ^ S := by
    dsimp [δ]
    rw [show (1 : ℝ) / (2 * 10 ^ 15) / (S : ℝ) ^ 14 / 2 * (2 : ℝ) ^ S =
        (2 : ℝ) ^ S / (4 * 10 ^ 15 * (S : ℝ) ^ 14) by ring]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h_final_r : (Target : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt h_lt)]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right h_half h_pos2]
  exact_mod_cast h_final_r

/-!
## 3. End-to-End Cutoff Exclusions (`no_quasi_balanced_k_swap_cycle_rhin_cutoff` & Periodic)
-/

/-- **End-to-End Quasi-Balanced `k`-Swap Exclusion Above `rhinKSwapCutoff k D₀`:**
Eliminates any cycle with `k ≥ 1` non-wrapping swaps inside window `W ≤ (k - 1) * S / k`
under upper discrepancy `D₀` whenever `rhinKSwapCutoff k D₀ ≤ S` and Rhin's bound holds at `(S, A)`. -/
theorem no_quasi_balanced_k_swap_cycle_rhin_cutoff
    {S A D₀ k W : ℕ} (hk : 1 ≤ k) (hW_lt : W + 1 < S) (hW_le : W ≤ (k - 1) * S / k)
    (hS : rhinKSwapCutoff k D₀ ≤ S)
    (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (p : ℕ → ℕ) (f : ℕ → (ℕ → Bool))
    (hA_def : A = onesTotal S (f 0))
    (h_disc : HasUpperDiscrepancy S A D₀ (f 0))
    (hp0 : p 0 = 0)
    (hp_sep : ∀ i, i + 1 < k → p i + 1 < p (i + 1))
    (hp_top : p (k - 1) ≤ W)
    (h_swaps : ∀ i < k, IsSingleAdjSwapOn S (p i) (f i) (f (i + 1)))
    (xu xv : ℕ)
    (h_eq_u : (2 ^ S - 3 ^ A) * xu = wordC S (f 0))
    (h_eq_v : (2 ^ S - 3 ^ A) * xv = wordC S (f k))
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : C * (S : ℝ) ^ (-mu) ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) :
    False := by
  have h_gap_cut := k_swap_rhin_gap hk hS h_lt hC hmu h_rhin
  have h_pow_mono : k * 3 ^ (D₀ + 1) * 2 ^ W ≤ k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hW_le)
  exact no_quasi_balanced_k_swap_cycle hk hW_lt hA h_lt p f hA_def h_disc hp0 hp_sep hp_top
    h_swaps xu xv h_eq_u h_eq_v (lt_of_le_of_lt h_pow_mono h_gap_cut)

private lemma periodic_csw_pow_lt {S k : ℕ} {q : ℕ → ℕ} {w w' : ℕ → Bool}
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n) (h_per : ∀ n, x (n + S) = x n)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w w') :
    3 ^ (onesTotal S w) < 2 ^ S := by
  have hS1 : 1 ≤ S := by have := hcsw.hsw.hk; have := hcsw.hsw.hq_lt_S 0 (by omega); omega
  have h_eq := collatz_block_eq_wordC S w x (fun n _ => h_step n)
  rw [show x S = x 0 by simpa using h_per 0] at h_eq
  have hC_pos : 1 ≤ wordC S w := by
    have hq0 := hcsw.hsw.hq_lt_S 0 hcsw.hsw.hk
    have hsw0 := hcsw.h_swap 0 hcsw.hsw.hk
    unfold wordC
    rcases hsw0 with ⟨ht, _, _, _⟩ | ⟨_, ht, _, _⟩
    · refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hq0))
      simp only [ht, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    · have hw_mod : w ((q 0 + 1) % S) = true := by
        rcases lt_or_ge (q 0 + 1) S with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; exact ht
        · have heq : q 0 + 1 = 0 + S := by omega
          rw [heq, Nat.add_mod_right, Nat.zero_mod]
          rw [← hcsw.h_per_w 0, ← heq]
          exact ht
      refine le_trans ?_
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.mod_lt (q 0 + 1) hS1)))
      simp only [hw_mod, ↓reduceIte]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
  have hx0_pos : 0 < x 0 := hx_pos 0
  have h_mul : 3 ^ (onesTotal S w) * x 0 < 2 ^ S * x 0 := by
    calc 3 ^ (onesTotal S w) * x 0
        < 3 ^ (onesTotal S w) * x 0 + wordC S w := Nat.lt_add_of_pos_right hC_pos
      _ = 2 ^ S * x 0 := h_eq.symm
  exact (Nat.mul_lt_mul_right hx0_pos).mp h_mul

/-- **End-to-End Periodic Circular `k`-Swap Exclusion Above `rhinKSwapCutoff k (2 * D₀ + 1)`:**
Automatically converts circular discrepancy `D₀` on `w` into upper discrepancy `2 * D₀ + 1` on
the cut rotation and closes `no_periodic_circular_k_swap_cycle` from `rhinKSwapCutoff k (2 * D₀ + 1) ≤ S`
and Rhin's bound at `(S, onesTotal S w)`. -/
theorem no_periodic_circular_k_swap_cycle_rhin_cutoff
    (S k r D₀ : ℕ) (q : ℕ → ℕ)
    (hS : rhinKSwapCutoff k (2 * D₀ + 1) ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w)
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (hmu : mu ≤ 14)
    (h_rhin : C * (S : ℝ) ^ (-mu) ≤ (S : ℝ) * Real.log 2 - (onesTotal S w : ℝ) * Real.log 3) :
    False := by
  have h_lt := periodic_csw_pow_lt x hx_pos h_per h_step hcsw
  have h_gap := k_swap_rhin_gap hcsw.hsw.hk hS h_lt hC hmu h_rhin
  rw [show (2 * D₀ + 1) + 1 = 2 * D₀ + 2 by omega] at h_gap
  exact no_periodic_circular_k_swap_cycle S k r D₀ q x hx_pos h_per w h_step hcsw h_disc h_gap

/-!
## 4. 100% Unconditional Closed-Form Polynomial Cutoff via `scaledRhinForm23_main`
-/

/-- Explicit closed-form polynomial threshold (`100` blocks) above which
`CollatzAnalytic.scaledRhinForm23_main` (`11801 ^ 28 * S ^ 85`) unconditionally dominates
the `k`-swap cofactor `k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k)` with zero Rhin assumption,
zero `bitLen S` formula, and zero `2 ^ 27` sieve! -/
def unconditionalKSwapCutoff (k D₀ : ℕ) : ℕ :=
  max 23603 (100 * k * (k + D₀ + 27))

/-- Base-case inequality at `q₀ = k + 14`: `100 * k * (k + 15) ≤ 2 ^ (k + 14)` for all `k ≥ 1`. -/
lemma base_mul100k_le_two_pow : ∀ k : ℕ, 1 ≤ k → 100 * k * (k + 15) ≤ 2 ^ (k + 14) := by
  intro k hk
  induction hk with
  | refl => norm_num
  | @step m hm ih =>
    have hm' : 1 ≤ m := hm
    rcases eq_or_lt_of_le hm' with rfl | hm_ge2
    · norm_num
    · have h_quad : (m + 1) * (m + 16) ≤ 2 * (m * (m + 15)) := by nlinarith
      calc 100 * (m + 1) * (m + 16)
          = 100 * ((m + 1) * (m + 16)) := by ring
        _ ≤ 100 * (2 * (m * (m + 15))) := Nat.mul_le_mul_left 100 h_quad
        _ = 2 * (100 * m * (m + 15)) := by ring
        _ ≤ 2 * 2 ^ (m + 14) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 14) := by rw [pow_succ]; ring

/-- Step induction in `q`: for ALL `q ≥ k + 14` (`1 ≤ k`), `100 * k * (q + 1) ≤ 2 ^ q`. -/
lemma mul100k_succ_le_two_pow {k q : ℕ} (hk : 1 ≤ k) (hq : k + 14 ≤ q) :
    100 * k * (q + 1) ≤ 2 ^ q := by
  induction hq with
  | refl => exact base_mul100k_le_two_pow k hk
  | @step j hj ih =>
    have hk_pow : k < 2 ^ k := lt_two_pow_self k
    have h100k : 100 * k ≤ 2 ^ j := by
      have h_k14 : 2 ^ (k + 14) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have h_split : 2 ^ (k + 14) = 16384 * 2 ^ k := by rw [pow_add]; norm_num; ring
      omega
    calc 100 * k * (j + 1 + 1)
        = 100 * k * (j + 1) + 100 * k := by ring
      _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add ih h100k
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- **Unconditional Zero-Calculus Exponential Gap (`k_swap_unconditional_gap`):**
For ANY `k ≥ 1`, `D₀ : ℕ`, `S ≥ unconditionalKSwapCutoff k D₀`, and `3 ^ A < 2 ^ S`,
`CollatzAnalytic.scaledRhinForm23_main` unconditionally gives
`k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A`. -/
theorem k_swap_unconditional_gap {k D₀ S A : ℕ}
    (hk : 1 ≤ k) (hS : unconditionalKSwapCutoff k D₀ ≤ S) (h_lt : 3 ^ A < 2 ^ S) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  unfold unconditionalKSwapCutoff at hS
  have hS_23603 : 23603 ≤ S := le_trans (le_max_left _ _) hS
  have hS_poly : 100 * k * (k + D₀ + 27) ≤ S := le_trans (le_max_right _ _) hS
  set W := (k - 1) * S / k
  set m := S / k
  set q := m / 100
  have hm_ge : 100 * (k + D₀ + 27) ≤ m := by
    dsimp [m]
    apply (Nat.le_div_iff_mul_le hk).mpr
    linarith
  have hq_ge : k + D₀ + 27 ≤ q := by omega
  have hm_le_sub : m ≤ S - W := div_le_sub_pred_mul_div hk
  have hW_le_S : W ≤ S := by
    dsimp [W]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right S (Nat.sub_le k 1)
  have hS_le_100k : S ≤ 100 * k * (q + 1) := by
    have h1 : S < k * (m + 1) := by
      dsimp [m]
      have := Nat.lt_div_mul_add (a := S) (b := k) hk
      linarith
    have h2 : m < 100 * (q + 1) := by omega
    nlinarith
  have hS_le_pow : S ≤ 2 ^ q :=
    le_trans hS_le_100k (mul100k_succ_le_two_pow hk (by omega : k + 14 ≤ q))
  have hS85 : S ^ 85 ≤ 2 ^ (85 * q) := by
    calc S ^ 85 ≤ (2 ^ q) ^ 85 := Nat.pow_le_pow_left hS_le_pow 85
      _ = 2 ^ (85 * q) := by rw [← pow_mul, mul_comm]
  have hk_lt : k < 2 ^ k := lt_two_pow_self k
  have h3_D0 : 3 ^ (D₀ + 1) ≤ 2 ^ (2 * D₀ + 2) := by
    calc 3 ^ (D₀ + 1) ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_left (by norm_num) (D₀ + 1)
      _ = (2 ^ 2) ^ (D₀ + 1) := by norm_num
      _ = 2 ^ (2 * D₀ + 2) := by rw [← pow_mul]; ring_nf
  have h_pref_lt : k * 3 ^ (D₀ + 1) < 2 ^ (k + 2 * D₀ + 2) := by
    calc k * 3 ^ (D₀ + 1)
        ≤ k * 2 ^ (2 * D₀ + 2) := Nat.mul_le_mul_left k h3_D0
      _ < 2 ^ k * 2 ^ (2 * D₀ + 2) := Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ = 2 ^ (k + 2 * D₀ + 2) := by rw [← pow_add, ← add_assoc]
  rcases lt_or_ge A 11801 with hA_sm | hA_big
  · have h_exp1 : (k + 2 * D₀ + 2) + W ≤ S - 1 := by omega
    have h_target_lt : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ (S - 1) := by
      calc k * 3 ^ (D₀ + 1) * 2 ^ W
          < 2 ^ (k + 2 * D₀ + 2) * 2 ^ W := Nat.mul_lt_mul_of_pos_right h_pref_lt (by positivity)
        _ = 2 ^ ((k + 2 * D₀ + 2) + W) := by rw [← pow_add]
        _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by norm_num) h_exp1
    have h3A_lt : 3 ^ A < 2 ^ (S - 1) := by
      calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
        _ = (2 ^ 2) ^ A := by norm_num
        _ = 2 ^ (2 * A) := (pow_mul 2 2 A).symm
        _ < 2 ^ (S - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2S_eq : 2 ^ S = 2 * 2 ^ (S - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  · have h_rhin := CollatzAnalytic.scaledRhinForm23_main A S hA_big h_lt
    have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := by
      have h_split : 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := by omega
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hK_le : (11801 : ℕ) ^ 28 ≤ 2 ^ 196 * 2 ^ 196 := by
      have h14 : (11801 : ℕ) ^ 14 ≤ 2 ^ 196 := by
        calc (11801 : ℕ) ^ 14 ≤ (2 ^ 14) ^ 14 := Nat.pow_le_pow_left (by decide) 14
          _ = 2 ^ (14 * 14) := (pow_mul 2 14 14).symm
          _ = 2 ^ 196 := by norm_num
      calc (11801 : ℕ) ^ 28 = 11801 ^ 14 * 11801 ^ 14 := by rw [← pow_add]
        _ ≤ 2 ^ 196 * 2 ^ 196 := Nat.mul_le_mul h14 h14
    have hKS1 : 11801 ^ 28 * S ^ 85 + 1 ≤ 2 ^ (85 * q + 393) := by
      have hKS : 11801 ^ 28 * S ^ 85 ≤ 2 ^ (85 * q + 392) := by
        calc 11801 ^ 28 * S ^ 85
            ≤ (2 ^ 196 * 2 ^ 196) * 2 ^ (85 * q) := Nat.mul_le_mul hK_le hS85
          _ = 2 ^ (196 + 196 + 85 * q) := by rw [← pow_add, ← pow_add, add_assoc]
          _ = 2 ^ (85 * q + 392) := congrArg (2 ^ ·) (by ring)
      have h1 : 1 ≤ 2 ^ (85 * q + 392) := Nat.one_le_pow _ _ (by norm_num)
      calc 11801 ^ 28 * S ^ 85 + 1
          ≤ 2 ^ (85 * q + 392) + 2 ^ (85 * q + 392) := Nat.add_le_add hKS h1
        _ = 2 ^ (85 * q + 392) * 2 := (Nat.mul_two _).symm
        _ = 2 ^ (85 * q + 393) := (pow_succ 2 _).symm
    have h_exp_le : (k + 2 * D₀ + 2) + W + (85 * q + 393) ≤ S := by
      have h_q_mul : 100 * q ≤ m := by omega
      have h_15q : k + 2 * D₀ + 395 ≤ 15 * q := by nlinarith [hk, hq_ge]
      calc (k + 2 * D₀ + 2) + W + (85 * q + 393)
          = (k + 2 * D₀ + 395) + 85 * q + W := by ring
        _ ≤ 15 * q + 85 * q + W := by omega
        _ = 100 * q + W := by ring
        _ ≤ m + W := Nat.add_le_add_right h_q_mul W
        _ ≤ (S - W) + W := Nat.add_le_add_right hm_le_sub W
        _ = S := Nat.sub_add_cancel hW_le_S
    have h_mul_lt : k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 28 * S ^ 85 + 1) <
        (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := by
      calc k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 28 * S ^ 85 + 1)
          ≤ k * 3 ^ (D₀ + 1) * 2 ^ W * 2 ^ (85 * q + 393) := Nat.mul_le_mul_left _ hKS1
        _ < (2 ^ (k + 2 * D₀ + 2) * 2 ^ W) * 2 ^ (85 * q + 393) := by
            apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
            exact Nat.mul_lt_mul_of_pos_right h_pref_lt (by positivity)
        _ = 2 ^ ((k + 2 * D₀ + 2) + W + (85 * q + 393)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) h_exp_le
        _ ≤ (2 ^ S - 3 ^ A) * (11801 ^ 28 * S ^ 85 + 1) := h_pow2_ub
    exact Nat.lt_of_mul_lt_mul_right h_mul_lt

/-- **100% Unconditional Polynomial-Cutoff Circular `k`-Swap Exclusion:**
Eliminates any `S`-periodic positive integer Collatz trajectory with `k ≥ 1` circular swaps and
discrepancy `D₀` whenever `unconditionalKSwapCutoff k (2 * D₀ + 1) ≤ S`, with zero Rhin
hypothesis, zero `bitLen S` assumption, and zero `2 ^ 27` sieve! -/
theorem no_periodic_circular_k_swap_cycle_poly_cutoff_unconditional
    (S k r D₀ : ℕ) (q : ℕ → ℕ)
    (hS : unconditionalKSwapCutoff k (2 * D₀ + 1) ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    False := by
  have h_lt := periodic_csw_pow_lt x hx_pos h_per h_step hcsw
  have h_gap := k_swap_unconditional_gap hcsw.hsw.hk hS h_lt
  rw [show (2 * D₀ + 1) + 1 = 2 * D₀ + 2 by omega] at h_gap
  exact no_periodic_circular_k_swap_cycle S k r D₀ q x hx_pos h_per w h_step hcsw h_disc h_gap

/-! ## 5. Phase 52 Sharpened `κ = 14` Unconditional `20k` Cutoff (`unconditionalKSwapCutoff20`) -/

/-- Closed-form polynomial cutoff upgraded via Phase 52 (`κ = 14`):
`max 23603 (20 * k * (k + D₀ + 53412))`, cutting the leading quadratic coefficient `5×` from
`100 * k ^ 2` down to `20 * k ^ 2` (matching Rhin's `κ = 14` exponent `100%` unconditionally). -/
def unconditionalKSwapCutoff20 (k D₀ : ℕ) : ℕ :=
  max 23603 (20 * k * (k + D₀ + 53412))

/-- **Sharpened Unconditional Zero-Calculus Exponential Gap (`k_swap_unconditional_gap_20k`):**
For ANY `k ≥ 1`, `D₀ : ℕ`, `S ≥ unconditionalKSwapCutoff20 k D₀`, and `3 ^ A < 2 ^ S`,
`CollatzAnalytic.scaledRhinForm23_kappa14` (`κ = 14`) unconditionally gives
`k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A`. -/
theorem k_swap_unconditional_gap_20k {k D₀ S A : ℕ}
    (hk : 1 ≤ k) (hS : unconditionalKSwapCutoff20 k D₀ ≤ S) (h_lt : 3 ^ A < 2 ^ S) :
    k * 3 ^ (D₀ + 1) * 2 ^ ((k - 1) * S / k) < 2 ^ S - 3 ^ A := by
  unfold unconditionalKSwapCutoff20 at hS
  have hS_23603 : 23603 ≤ S := le_trans (le_max_left _ _) hS
  have hS_poly : 20 * k * (k + D₀ + 53412) ≤ S := le_trans (le_max_right _ _) hS
  set W := (k - 1) * S / k
  set m := S / k
  set q := m / 20
  have hm_ge : 20 * (k + D₀ + 53412) ≤ m := by
    dsimp [m]
    apply (Nat.le_div_iff_mul_le hk).mpr
    linarith
  have hq_ge : k + D₀ + 53412 ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr (by linarith [hm_ge])
  have hm_le_sub : m ≤ S - W := div_le_sub_pred_mul_div hk
  have hW_le_S : W ≤ S := by
    dsimp [W]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right S (Nat.sub_le k 1)
  have hS_le_20k : S ≤ 20 * k * (q + 1) := by
    have h1 : S < k * (m + 1) := by
      dsimp [m]
      have := Nat.lt_div_mul_add (a := S) (b := k) hk
      linarith
    have h2 : m < 20 * (q + 1) := by omega
    nlinarith
  have hS_le_pow : S ≤ 2 ^ q :=
    le_trans hS_le_20k (mul20k_succ_le_two_pow hk (by omega : k + 10 ≤ q))
  have hS14 : S ^ 14 ≤ 2 ^ (14 * q) := by
    calc S ^ 14 ≤ (2 ^ q) ^ 14 := Nat.pow_le_pow_left hS_le_pow 14
      _ = 2 ^ (14 * q) := by rw [← pow_mul, mul_comm]
  have hk_lt : k < 2 ^ k := lt_two_pow_self k
  have h3_D0 : 3 ^ (D₀ + 1) ≤ 2 ^ (2 * D₀ + 2) := by
    calc 3 ^ (D₀ + 1) ≤ 4 ^ (D₀ + 1) := Nat.pow_le_pow_left (by norm_num) (D₀ + 1)
      _ = (2 ^ 2) ^ (D₀ + 1) := by norm_num
      _ = 2 ^ (2 * D₀ + 2) := by rw [← pow_mul]; ring_nf
  have h_pref_lt : k * 3 ^ (D₀ + 1) < 2 ^ (k + 2 * D₀ + 2) := by
    calc k * 3 ^ (D₀ + 1)
        ≤ k * 2 ^ (2 * D₀ + 2) := Nat.mul_le_mul_left k h3_D0
      _ < 2 ^ k * 2 ^ (2 * D₀ + 2) := Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
      _ = 2 ^ (k + 2 * D₀ + 2) := by rw [← pow_add, ← add_assoc]
  rcases lt_or_ge A 11801 with hA_sm | hA_big
  · have h_exp1 : (k + 2 * D₀ + 2) + W ≤ S - 1 := by omega
    have h_target_lt : k * 3 ^ (D₀ + 1) * 2 ^ W < 2 ^ (S - 1) := by
      calc k * 3 ^ (D₀ + 1) * 2 ^ W
          < 2 ^ (k + 2 * D₀ + 2) * 2 ^ W := Nat.mul_lt_mul_of_pos_right h_pref_lt (by positivity)
        _ = 2 ^ ((k + 2 * D₀ + 2) + W) := by rw [← pow_add]
        _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by norm_num) h_exp1
    have h3A_lt : 3 ^ A < 2 ^ (S - 1) := by
      calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
        _ = (2 ^ 2) ^ A := by norm_num
        _ = 2 ^ (2 * A) := (pow_mul 2 2 A).symm
        _ < 2 ^ (S - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2S_eq : 2 ^ S = 2 * 2 ^ (S - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  · have h_rhin := CollatzAnalytic.scaledRhinForm23_kappa14 A S hA_big h_lt
    have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14 + 1) := by
      calc 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := (Nat.sub_add_cancel (le_of_lt h_lt)).symm
        _ ≤ (2 ^ S - 3 ^ A) + (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14) :=
            Nat.add_le_add_left h_rhin _
        _ = (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14) + (2 ^ S - 3 ^ A) * 1 := by
            rw [Nat.add_comm, Nat.mul_one]
        _ = (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14 + 1) := (Nat.mul_add _ _ _).symm
    have hK_le : (11801 : ℕ) ^ 22890 ≤ 2 ^ 320460 := by
      have h14 : (11801 : ℕ) ≤ 2 ^ 14 := by decide
      have hp : (11801 : ℕ) ^ 22890 ≤ (2 ^ 14) ^ 22890 := Nat.pow_le_pow_left h14 22890
      rw [← Nat.pow_mul, show 14 * 22890 = 320460 by decide] at hp
      exact hp
    have hKS1 : 11801 ^ 22890 * S ^ 14 + 1 ≤ 2 ^ (14 * q + 320461) := by
      have hKS : 11801 ^ 22890 * S ^ 14 ≤ 2 ^ (14 * q + 320460) := by
        calc 11801 ^ 22890 * S ^ 14
            ≤ 2 ^ 320460 * 2 ^ (14 * q) := Nat.mul_le_mul hK_le hS14
          _ = 2 ^ (320460 + 14 * q) := (pow_add 2 320460 (14 * q)).symm
          _ = 2 ^ (14 * q + 320460) := congrArg (2 ^ ·) (Nat.add_comm _ _)
      have h1 : 1 ≤ 2 ^ (14 * q + 320460) := Nat.one_le_pow _ _ (by decide)
      calc 11801 ^ 22890 * S ^ 14 + 1
          ≤ 2 ^ (14 * q + 320460) + 2 ^ (14 * q + 320460) := Nat.add_le_add hKS h1
        _ = 2 ^ (14 * q + 320460) * 2 := (Nat.mul_two _).symm
        _ = 2 ^ (14 * q + 320461) := (pow_succ 2 _).symm
    have h_exp_le : (k + 2 * D₀ + 2) + W + (14 * q + 320461) ≤ S := by
      have h_q_mul : 20 * q ≤ m := by omega
      have h_6q : k + 2 * D₀ + 320463 ≤ 6 * q := by nlinarith [hk, hq_ge]
      calc (k + 2 * D₀ + 2) + W + (14 * q + 320461)
          = (k + 2 * D₀ + 320463) + 14 * q + W := by ring
        _ ≤ 6 * q + 14 * q + W := by omega
        _ = 20 * q + W := by ring
        _ ≤ m + W := Nat.add_le_add_right h_q_mul W
        _ ≤ (S - W) + W := Nat.add_le_add_right hm_le_sub W
        _ = S := Nat.sub_add_cancel hW_le_S
    have h_mul_lt : k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 22890 * S ^ 14 + 1) <
        (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14 + 1) := by
      calc k * 3 ^ (D₀ + 1) * 2 ^ W * (11801 ^ 22890 * S ^ 14 + 1)
          ≤ k * 3 ^ (D₀ + 1) * 2 ^ W * 2 ^ (14 * q + 320461) := Nat.mul_le_mul_left _ hKS1
        _ < (2 ^ (k + 2 * D₀ + 2) * 2 ^ W) * 2 ^ (14 * q + 320461) := by
            apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
            exact Nat.mul_lt_mul_of_pos_right h_pref_lt (Nat.pow_pos (by decide : 0 < 2))
        _ = 2 ^ ((k + 2 * D₀ + 2) + W + (14 * q + 320461)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h_exp_le
        _ ≤ (2 ^ S - 3 ^ A) * (11801 ^ 22890 * S ^ 14 + 1) := h_pow2_ub
    exact Nat.lt_of_mul_lt_mul_right h_mul_lt

/-- **Phase 52 Unconditional `20k`-Cutoff Circular `k`-Swap Exclusion:**
Eliminates any `S`-periodic positive integer Collatz trajectory with `k ≥ 1` circular swaps and
discrepancy `D₀` whenever `unconditionalKSwapCutoff20 k (2 * D₀ + 1) ≤ S`, cutting the quadratic
cutoff coefficient by `5×` (`20 * k^2` vs `100 * k^2`) with zero Rhin hypothesis. -/
theorem no_periodic_circular_k_swap_cycle_20k_cutoff_unconditional
    (S k r D₀ : ℕ) (q : ℕ → ℕ)
    (hS : unconditionalKSwapCutoff20 k (2 * D₀ + 1) ≤ S)
    (x : ℕ → ℕ) (hx_pos : ∀ n, 1 ≤ x n)
    (h_per : ∀ n, x (n + S) = x n)
    (w : ℕ → Bool)
    (h_step : ∀ n, IsCollatzStep (w n) (x n) (x (n + 1)))
    (hcsw : IsCircularKSwap S k q w (fun n => w (n + r)))
    (h_disc : HasUpperDiscrepancy S (onesTotal S w) D₀ w) :
    False := by
  have h_lt := periodic_csw_pow_lt x hx_pos h_per h_step hcsw
  have h_gap := k_swap_unconditional_gap_20k hcsw.hsw.hk hS h_lt
  rw [show (2 * D₀ + 1) + 1 = 2 * D₀ + 2 by omega] at h_gap
  exact no_periodic_circular_k_swap_cycle S k r D₀ q x hx_pos h_per w h_step hcsw h_disc h_gap

end CollatzAnalytic.QuasiBalancedRhinGap
