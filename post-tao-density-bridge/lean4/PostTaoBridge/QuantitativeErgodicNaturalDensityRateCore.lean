/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.LinearStoppingTimeQuasiPolylog
import PostTaoBridge.ExactErgodicStoppingTimeLaw

/-!
# Quantitative Explicit Finite-`N` Ergodic Stopping-Time Natural-Density Rates (`S2`)

Extracts explicit, non-asymptotic finite-`N` natural-density upper bounds
`|E ∩ [1, N]| / N ≤ Φ(N)` directly from the `0`-axiom dyadic-shell decay bounds proved in
`LinearStoppingTimeQuasiPolylog` and `ExactErgodicStoppingTimeLaw` (completely bypassing the
qualitative compactness of `TaoTheorem13Harmonic`):

1. **`quantitative_dyadic_shell_to_finite_natDensity_bound`:**
   Reusable bridge turning any antitone dyadic-shell upper bound `g : ℕ → ℝ` (`K ≥ K₀`) into an
   explicit finite-`N` natural-density upper bound
   `natDensity E N ≤ 2 * g (L / 2) + (1 / 2) ^ (L - L / 2)` for all `N ≥ 2 ^ (2 * K₀)`
   (`L = Nat.log 2 N`).
2. **`unconditional_linear_stopping_time_explicit_finite_N_rate`:**
   Explicit finite-`N` rate for `t ≤ 10 * Nat.log 2 n + 10` below
   `exp (2 ^ 30 * (log (log n)) ^ 2)`:
   `natDensity E_stop N ≤ 3 * 2 ^ (-((Nat.log 2 (Nat.log 2 N)) ^ 2))` for all `N ≥ 2 ^ 128`.
3. **`unconditional_exact_ergodic_stopping_explicit_finite_N_rate`:**
   Explicit finite-`N` rate for the sharp ergodic stopping time
   `t ≤ ⌊(2 / (2 - log₂ 3) + ε) * Nat.log 2 n⌋₊` below `exp (C_ε * (log (log n)) ^ 2)`:
   `natDensity E_ε N ≤ 3 * 2 ^ (-((Nat.log 2 (Nat.log 2 N)) ^ 2))` for all `N ≥ 2 ^ 128`.
4. **`unconditional_ergodic_stopping_explicit_finite_N_natural_density_rates_core`:**
   Principal Side-A bundle with explicit `collatz_conjecture_closed = false`.
   (Note: standalone quantitative stopping-time theorem; does **not** close Collatz.)
-/

namespace PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.LinearStoppingTimeQuasiPolylog
open PostTaoBridge.ExactErgodicStoppingTimeLaw

/-! ## 1. Reusable Dyadic-Shell-to-Finite-`N` Natural-Density Bridge -/

private lemma sum_two_pow_range_le (L : ℕ) :
    ∑ K ∈ Finset.range (L + 1), 2 ^ K ≤ 2 * 2 ^ L := by
  induction L with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ' 2 k]
    omega

private lemma geom_two_pow_Ico_le (M L : ℕ) :
    ∑ K ∈ Finset.Ico M (L + 1), (2 : ℝ) ^ K ≤ 2 * (2 : ℝ) ^ L := by
  have hsub : Finset.Ico M (L + 1) ⊆ Finset.range (L + 1) := by
    intro K hK
    rw [Finset.mem_Ico] at hK
    exact Finset.mem_range.mpr hK.2
  have h1 : ∑ K ∈ Finset.Ico M (L + 1), (2 : ℝ) ^ K ≤ ∑ K ∈ Finset.range (L + 1), (2 : ℝ) ^ K :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact h1.trans (by exact_mod_cast sum_two_pow_range_le L)

/-- **Reusable Finite-`N` Bridge (`quantitative_dyadic_shell_to_finite_natDensity_bound`):**
Converts any antitone dyadic-shell density upper bound `dyadicShellDensity E K ≤ g K` (`K ≥ K₀`)
into an explicit finite-`N` natural-density bound for every `N ≥ 2 ^ (2 * K₀)`. -/
theorem quantitative_dyadic_shell_to_finite_natDensity_bound
    (E : Set ℕ) (K₀ : ℕ) (g : ℕ → ℝ)
    (hg_nn : ∀ K : ℕ, 0 ≤ g K)
    (hg_anti : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ ≤ K₂ → g K₂ ≤ g K₁)
    (hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ g K)
    (N : ℕ) (hN : 2 ^ (2 * K₀) ≤ N) :
    let L := Nat.log 2 N
    natDensity E N ≤ 2 * g (L / 2) + (1 / 2 : ℝ) ^ (L - L / 2) := by
  intro L
  have hN_pos : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by decide)) hN
  have hL_ge : 2 * K₀ ≤ L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN
  set M : ℕ := L / 2
  have hM_ge : K₀ ≤ M := by omega
  have hM_le_L : M ≤ L := Nat.div_le_self L 2
  have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hcover : (Finset.Ico 1 (N + 1)).filter (· ∈ E) ⊆
      Finset.Ico 1 (2 ^ M) ∪ (Finset.Ico M (L + 1)).biUnion (fun K => dyadicShell E K) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnE⟩
    by_cases hlt : n < 2 ^ M
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hn1, hlt⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      let K := Nat.log 2 n
      have hK_ge : M ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
      have hK_le : K ≤ L := Nat.log_mono_right (by omega)
      refine ⟨K, Finset.mem_Ico.mpr ⟨hK_ge, by omega⟩, ?_⟩
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩, hnE⟩
  have hcard_nat : natCount E N ≤ 2 ^ M + ∑ K ∈ Finset.Ico M (L + 1), (dyadicShell E K).card := by
    unfold natCount
    calc ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card
        ≤ (Finset.Ico 1 (2 ^ M) ∪ (Finset.Ico M (L + 1)).biUnion (fun K => dyadicShell E K)).card :=
          Finset.card_le_card hcover
      _ ≤ (Finset.Ico 1 (2 ^ M)).card +
            ((Finset.Ico M (L + 1)).biUnion (fun K => dyadicShell E K)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 ^ M + ∑ K ∈ Finset.Ico M (L + 1), (dyadicShell E K).card := by
          refine Nat.add_le_add ?_ Finset.card_biUnion_le
          rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have hcard_R : (natCount E N : ℝ) ≤
      (2 : ℝ) ^ M + ∑ K ∈ Finset.Ico M (L + 1), ((dyadicShell E K).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hshell_sum : ∑ K ∈ Finset.Ico M (L + 1), ((dyadicShell E K).card : ℝ) ≤
      2 * g M * (2 : ℝ) ^ L := by
    have hpt : ∀ K ∈ Finset.Ico M (L + 1), ((dyadicShell E K).card : ℝ) ≤ g M * (2 : ℝ) ^ K := by
      intro K hK
      rw [Finset.mem_Ico] at hK
      have hK_ge : K₀ ≤ K := le_trans hM_ge hK.1
      have hd := hshell K hK_ge
      unfold dyadicShellDensity at hd
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hle1 : ((dyadicShell E K).card : ℝ) ≤ g K * (2 : ℝ) ^ K := (div_le_iff₀ h2K_pos).mp hd
      exact hle1.trans (mul_le_mul_of_nonneg_right (hg_anti M K hM_ge hK.1) h2K_pos.le)
    calc ∑ K ∈ Finset.Ico M (L + 1), ((dyadicShell E K).card : ℝ)
        ≤ ∑ K ∈ Finset.Ico M (L + 1), g M * (2 : ℝ) ^ K := Finset.sum_le_sum hpt
      _ = g M * ∑ K ∈ Finset.Ico M (L + 1), (2 : ℝ) ^ K := (Finset.mul_sum _ _ _).symm
      _ ≤ g M * (2 * (2 : ℝ) ^ L) := mul_le_mul_of_nonneg_left (geom_two_pow_Ico_le M L) (hg_nn M)
      _ = 2 * g M * (2 : ℝ) ^ L := by ring
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hN_ge_R : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast h2L_le
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le h2L_pos hN_ge_R
  have hratio_pow : (2 : ℝ) ^ M / (2 : ℝ) ^ L = (1 / 2 : ℝ) ^ (L - M) := by
    have hsplit : (2 : ℝ) ^ L = (2 : ℝ) ^ M * (2 : ℝ) ^ (L - M) := by
      rw [← pow_add, Nat.add_sub_cancel' hM_le_L]
    rw [hsplit, one_div, inv_pow, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ M ≠ 0),
      one_div]
  unfold natDensity
  calc (natCount E N : ℝ) / (N : ℝ)
      ≤ ((2 : ℝ) ^ M + 2 * g M * (2 : ℝ) ^ L) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hcard_R, hshell_sum]) hN_pos_R.le
    _ ≤ ((2 : ℝ) ^ M + 2 * g M * (2 : ℝ) ^ L) / (2 : ℝ) ^ L :=
        div_le_div_of_nonneg_left (by have := hg_nn M; positivity) h2L_pos hN_ge_R
    _ = 2 * g M + (2 : ℝ) ^ M / (2 : ℝ) ^ L := by field_simp [h2L_pos.ne']; ring
    _ = 2 * g M + (1 / 2 : ℝ) ^ (L - M) := by rw [hratio_pow]

/-! ## 2. Quasi-Polylog Rate Arithmetic Helpers -/

private lemma nat_log2_div2_add_one {L : ℕ} (hL : 2 ≤ L) :
    Nat.log 2 (L / 2) + 1 = Nat.log 2 L := by
  have hL_ne : L ≠ 0 := by omega
  have hL2_ne : L / 2 ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 hL_ne
  have h2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have hlog_pos : 1 ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hL_ne).mpr (by omega)
  have hpow_lo : 2 ^ (Nat.log 2 L - 1) ≤ L / 2 := by
    have : 2 * 2 ^ (Nat.log 2 L - 1) = 2 ^ Nat.log 2 L := by
      conv_rhs => rw [show Nat.log 2 L = (Nat.log 2 L - 1) + 1 by omega, pow_succ']
    omega
  have hpow_hi : L / 2 < 2 ^ Nat.log 2 L := by
    have : 2 ^ (Nat.log 2 L + 1) = 2 * 2 ^ Nat.log 2 L := by rw [pow_succ']
    omega
  have heq : Nat.log 2 (L / 2) = Nat.log 2 L - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hpow_lo (by rwa [Nat.sub_add_cancel hlog_pos])
  omega

private lemma sq_le_two_pow_pred_of_ge_seven (v : ℕ) (hv : 7 ≤ v) :
    v ^ 2 ≤ 2 ^ (v - 1) := by
  induction v with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 7
    · have hk6 : k = 6 := by omega
      subst hk6; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
        _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1 - 1) := by simpa only [Nat.add_sub_cancel] using hpow.symm

private lemma sq_log2_le_half_ceil {L : ℕ} (hL : 128 ≤ L) :
    (Nat.log 2 L) ^ 2 ≤ L - L / 2 := by
  set v : ℕ := Nat.log 2 L
  have hv7 : 7 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  have h1 : v ^ 2 ≤ 2 ^ (v - 1) := sq_le_two_pow_pred_of_ge_seven v hv7
  have h2 : 2 ^ v ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 * 2 ^ (v - 1) = 2 ^ v := by
    conv_rhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
  omega

private lemma quasi_polylog_shell_bound_to_finite_N (E : Set ℕ)
    (hshell : ∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) :
    (∀ N : ℕ, 2 ^ 8 ≤ N →
      let L := Nat.log 2 N
      natDensity E N ≤
        2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2)) ∧
    (∀ N : ℕ, 2 ^ 128 ≤ N →
      natDensity E N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  let g : ℕ → ℝ := fun K => (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))
  have hg_nn : ∀ K, 0 ≤ g K := fun _ => by dsimp [g]; positivity
  have hg_anti : ∀ K₁ K₂, 4 ≤ K₁ → K₁ ≤ K₂ → g K₂ ≤ g K₁ := by
    intro K₁ K₂ _ hle
    dsimp [g]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hlog : Nat.log 2 K₁ ≤ Nat.log 2 K₂ := Nat.log_mono_right hle
    have hsq : (Nat.log 2 K₁ + 1) ^ 2 ≤ (Nat.log 2 K₂ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact_mod_cast (show -(((Nat.log 2 K₂ + 1) ^ 2 : ℕ) : ℤ) ≤ -(((Nat.log 2 K₁ + 1) ^ 2 : ℕ) : ℤ) by omega)
  have h8 : ∀ N : ℕ, 2 ^ 8 ≤ N →
      let L := Nat.log 2 N
      natDensity E N ≤
        2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2) := by
    intro N hN L
    have hL8 : 8 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN
    have hbd := quantitative_dyadic_shell_to_finite_natDensity_bound E 4 g hg_nn hg_anti hshell N hN
    dsimp only [g] at hbd
    rw [nat_log2_div2_add_one (by omega : 2 ≤ L)] at hbd
    exact hbd
  refine ⟨h8, fun N hN => ?_⟩
  have hL128 : 128 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN
  have hN8 : 2 ^ 8 ≤ N := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 128)) hN
  have hbd := h8 N hN8
  dsimp only at hbd
  set L : ℕ := Nat.log 2 N
  have hsq_le : (Nat.log 2 L) ^ 2 ≤ L - L / 2 := sq_log2_le_half_ceil hL128
  have htail_le : (1 / 2 : ℝ) ^ (L - L / 2) ≤ (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) := by
    have hrew : (1 / 2 : ℝ) ^ (L - L / 2) = (2 : ℝ) ^ (-((L - L / 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact_mod_cast (show -((L - L / 2 : ℕ) : ℤ) ≤ -(((Nat.log 2 L) ^ 2 : ℕ) : ℤ) by omega)
  linarith

/-! ## 3. Explicit Finite-`N` Rates for Linear & Sharp Ergodic Stopping Times -/

/-- **Theorem 3 (`unconditional_linear_stopping_time_explicit_finite_N_rate`):**
Explicit finite-`N` natural-density upper bound for `t ≤ 10 * Nat.log 2 n + 10` below
`exp (2 ^ 30 * (log (log n)) ^ 2)`. -/
theorem unconditional_linear_stopping_time_explicit_finite_N_rate :
    let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
    (∀ N : ℕ, 2 ^ 8 ≤ N →
      let L := Nat.log 2 N
      natDensity E_stop N ≤
        2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2)) ∧
    (∀ N : ℕ, 2 ^ 128 ≤ N →
      natDensity E_stop N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) :=
  quasi_polylog_shell_bound_to_finite_N _
    unconditional_collatz_linear_stopping_time_quasi_polylog_density_one.1

/-- **Theorem 4 (`unconditional_exact_ergodic_stopping_explicit_finite_N_rate`):**
Explicit finite-`N` natural-density upper bound for the sharp ergodic stopping time
`τ_ε(n) = ⌊(2 / (2 - log₂ 3) + ε) * Nat.log 2 n⌋₊` below `exp (C_ε * (log (log n)) ^ 2)`. -/
theorem unconditional_exact_ergodic_stopping_explicit_finite_N_rate (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
      (∀ N : ℕ, 2 ^ 8 ≤ N →
        let L := Nat.log 2 N
        natDensity E_ε N ≤
          2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2)) ∧
      (∀ N : ℕ, 2 ^ 128 ≤ N →
        natDensity E_ε N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  obtain ⟨C_ε, hC_ε, hshell, _, _, _⟩ := unconditional_collatz_exact_ergodic_stopping_upper_bound ε hε
  exact ⟨C_ε, hC_ε, quasi_polylog_shell_bound_to_finite_N _ hshell⟩

/-- **Principal `S2` Bundle (`0` Axioms, Standalone `Side A`):**
Combines the explicit finite-`N` natural-density upper bounds for both linear and sharp ergodic
stopping times, with explicit non-closure declaration (`collatz_conjecture_closed = false`). -/
theorem unconditional_ergodic_stopping_explicit_finite_N_natural_density_rates_core :
    (let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
     let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
       ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
     (∀ N : ℕ, 2 ^ 8 ≤ N →
       let L := Nat.log 2 N
       natDensity E_stop N ≤
         2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2)) ∧
     (∀ N : ℕ, 2 ^ 128 ≤ N →
       natDensity E_stop N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
      (∀ N : ℕ, 2 ^ 8 ≤ N →
        let L := Nat.log 2 N
        natDensity E_ε N ≤
          2 * (2 : ℝ) ^ (-(((Nat.log 2 L) ^ 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2)) ∧
      (∀ N : ℕ, 2 ^ 128 ≤ N →
        natDensity E_ε N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨unconditional_linear_stopping_time_explicit_finite_N_rate,
   unconditional_exact_ergodic_stopping_explicit_finite_N_rate,
   ⟨false, rfl⟩⟩

end PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore

-- APAF Bioinformatics | QuantitativeErgodicNaturalDensityRateCore.lean | Approved | 2026-12-23
