/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseBase
import Mathlib.Tactic

/-!
# Sub-Budget Shrinking-`τ` Converse, `q → 1⁺` Trade-Off & `SB #721` Synthesis (`SB #721` Core)

Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Pillar 3: Exact sub-budget shrinking-`τ` positive-margin exponential decay converse &
   `q → 1⁺` prefactor trade-off to `SB #720`:**
   - Explicit threshold `subBudgetHolderThreshold p q σ γ CB η`.
   - Exact converse theorem `unsigned_holder_shrinking_converse_threshold` (and `η = 1 / 2`
     specialisation `unsigned_holder_shrinking_converse_half`).
   - Strict antitonicity `subBudgetHolderThreshold_antitone_in_q` at `C_B = 1`, `0 < η < 1`,
     quantifying the `q → 1⁺` depth penalty (with exact `q = 21/20` vs. `q = 3/2` factor `7`
     corollary).
   - Exact finite-`d` unit-ring exponent offset `σ_abs - σ_unit = log(p / (p - 1)) / (d log p) > 0`.
2. **Explicit non-vacuity witnesses** for all three pillars.
3. **Principal theorem**
   `krasikov_deflection_termination_valuation_cancellation_and_subbudget_converse_core`.
-/

namespace CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase
open CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseBase

/-! ## 1. Pillar 3: Sub-Budget Shrinking-`τ` Converse & Finite-`d` Unit-Ring Offset -/

/-- Explicit depth threshold beyond which the shrinking-set unsigned Hölder bound falls
strictly below `η` whenever `γ < σ`. -/
noncomputable def subBudgetHolderThreshold (p : ℕ) (q σ γ CB η : ℝ) : ℝ :=
  (Real.log CB + (q / (q - 1)) * Real.log (1 / η)) / ((σ - γ) * Real.log (p : ℝ))

/-- **Sub-budget shrinking-`τ` positive-margin exponential decay converse:**
whenever `p ≥ 2`, `q > 1`, `C_B > 0`, `0 < γ < σ < 1`, `0 < η ≤ 1`,
`∑ g, κ(g)^q ≤ p^(-(q - 1) * (1 - γ) * d)`, `|B| ≤ C_B * p^((1 - σ) * d)`, and
`d > subBudgetHolderThreshold p q σ γ CB η`, the unsigned Hölder bound is strictly `< η`. -/
theorem unsigned_holder_shrinking_converse_threshold {G : Type*} [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {q CB σ γ η d : ℝ}
    (hq : 1 < q) (hCB : 0 < CB) (_hγ0 : 0 < γ) (hγσ : γ < σ) (hσ1 : σ < 1)
    (hη0 : 0 < η) (_hη1 : η ≤ 1) (hd : 0 < d)
    {κ : G → ℝ} (hκ_nn : ∀ g : G, 0 ≤ κ g) (B : Finset G)
    (hκ : ∑ g : G, (κ g) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hB : (B.card : ℝ) ≤ CB * (p : ℝ) ^ ((1 - σ) * d))
    (hd_gt : subBudgetHolderThreshold p q σ γ CB η < d) :
    (∑ g : G, (κ g) ^ q) ^ (1 / q) * (B.card : ℝ) ^ ((q - 1) / q) < η := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hfac_pos : 0 < (q - 1) / q := div_pos hq1_pos hq_pos
  have hsum_nn : 0 ≤ ∑ g : G, (κ g) ^ q :=
    Finset.sum_nonneg fun g _ => Real.rpow_nonneg (hκ_nn g) q
  have h1 := Real.rpow_le_rpow hsum_nn hκ (div_nonneg zero_le_one hq_pos.le)
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg B.card) hB (div_nonneg hq1_pos.le hq_pos.le)
  have hmul : (∑ g : G, (κ g) ^ q) ^ (1 / q) * (B.card : ℝ) ^ ((q - 1) / q) ≤
      ((p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) ^ (1 / q) *
        (CB * (p : ℝ) ^ ((1 - σ) * d)) ^ ((q - 1) / q) :=
    mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg hp_pos.le _) _)
  have heq := (unsigned_holder_shrinking_feasibility hp hq hCB hσ1 one_pos hd (γ := γ) (sq := 1)).1
  have hrhs_lt : CB ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * (γ - σ) * d) < η := by
    have hden_pos : 0 < (σ - γ) * Real.log (p : ℝ) := mul_pos (sub_pos.mpr hγσ) hlogp_pos
    have hlin : Real.log CB + (q / (q - 1)) * Real.log (1 / η) <
        d * ((σ - γ) * Real.log (p : ℝ)) := by
      unfold subBudgetHolderThreshold at hd_gt
      exact (div_lt_iff₀ hden_pos).mp hd_gt
    have hlog_inv : Real.log (1 / η) = -Real.log η := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv] at hlin
    have hscaled := mul_lt_mul_of_pos_left hlin hfac_pos
    have hcancel : ((q - 1) / q) * (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', hq1_pos.ne']
    have hlog_ineq :
        ((q - 1) / q) * Real.log CB + ((q - 1) / q) * (γ - σ) * d * Real.log (p : ℝ) <
          Real.log η := by
      have h1' : ((q - 1) / q) * (Real.log CB + (q / (q - 1)) * -Real.log η) =
          ((q - 1) / q) * Real.log CB - Real.log η := by
        rw [mul_add, ← mul_assoc, hcancel, one_mul]; ring
      linarith
    have hpos_lhs : 0 < CB ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * (γ - σ) * d) :=
      mul_pos (Real.rpow_pos_of_pos hCB _) (Real.rpow_pos_of_pos hp_pos _)
    have hlog_lhs :
        Real.log (CB ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * (γ - σ) * d)) =
          ((q - 1) / q) * Real.log CB + ((q - 1) / q) * (γ - σ) * d * Real.log (p : ℝ) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hCB _).ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_rpow hCB, Real.log_rpow hp_pos]
    exact (Real.log_lt_log_iff hpos_lhs hη0).mp (by rwa [hlog_lhs])
  exact lt_of_le_of_lt (hmul.trans_eq heq) hrhs_lt

/-- Specialisation of `unsigned_holder_shrinking_converse_threshold` at `η = 1 / 2`. -/
theorem unsigned_holder_shrinking_converse_half {G : Type*} [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {q CB σ γ d : ℝ}
    (hq : 1 < q) (hCB : 0 < CB) (hγ0 : 0 < γ) (hγσ : γ < σ) (hσ1 : σ < 1) (hd : 0 < d)
    {κ : G → ℝ} (hκ_nn : ∀ g : G, 0 ≤ κ g) (B : Finset G)
    (hκ : ∑ g : G, (κ g) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hB : (B.card : ℝ) ≤ CB * (p : ℝ) ^ ((1 - σ) * d))
    (hd_gt : subBudgetHolderThreshold p q σ γ CB (1 / 2) < d) :
    (∑ g : G, (κ g) ^ q) ^ (1 / q) * (B.card : ℝ) ^ ((q - 1) / q) < 1 / 2 :=
  unsigned_holder_shrinking_converse_threshold hp hq hCB hγ0 hγσ hσ1
    (by norm_num) (by norm_num) hd hκ_nn B hκ hB hd_gt

/-- **Strict antitonicity of `subBudgetHolderThreshold` in `q > 1` (at `C_B = 1`, `0 < η < 1`):**
smaller `q → 1⁺` requires strictly larger depth `d` at the same margin `σ - γ > 0`. -/
theorem subBudgetHolderThreshold_antitone_in_q {p : ℕ} (hp : 2 ≤ p)
    {q₁ q₂ σ γ η : ℝ} (hq₁ : 1 < q₁) (hq12 : q₁ < q₂)
    (hγσ : γ < σ) (hη0 : 0 < η) (hη1 : η < 1) :
    subBudgetHolderThreshold p q₂ σ γ 1 η < subBudgetHolderThreshold p q₁ σ γ 1 η := by
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hden_pos : 0 < (σ - γ) * Real.log (p : ℝ) := mul_pos (sub_pos.mpr hγσ) hlogp_pos
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hfrac : q₂ / (q₂ - 1) < q₁ / (q₁ - 1) := by
    have hq₁1 : 0 < q₁ - 1 := by linarith
    have hq₂1 : 0 < q₂ - 1 := by linarith
    rw [div_lt_div_iff₀ hq₂1 hq₁1]
    nlinarith
  unfold subBudgetHolderThreshold
  simp only [Real.log_one, zero_add]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hfrac hlog_pos) hden_pos

/-- Exact finite-`q` ratio corollary at `q₁ = 21/20 = 1.05` vs. `q₂ = 3/2 = 1.50` (`C_B = 1`):
`subBudgetHolderThreshold p (21/20) σ γ 1 η = 7 * subBudgetHolderThreshold p (3/2) σ γ 1 η`. -/
theorem subBudgetHolderThreshold_q105_eq_seven_mul_q150 (p : ℕ) (σ γ η : ℝ) :
    subBudgetHolderThreshold p (21 / 20) σ γ 1 η =
      7 * subBudgetHolderThreshold p (3 / 2) σ γ 1 η := by
  unfold subBudgetHolderThreshold
  simp only [Real.log_one, zero_add]
  norm_num
  ring

/-- **Exact finite-`d` unit-ring exponent offset:**
for all `p ≥ 2`, `d ≥ 1`, and `B_card > 0`, the absolute exponent
`σ_abs = 1 - log B_card / (d log p)` and the unit-ring exponent
`σ_unit = log ((p - 1) * p^(d - 1) / B_card) / (d log p)` satisfy
`σ_abs - σ_unit = log (p / (p - 1)) / (d log p) > 0`. -/
theorem unit_ring_sigma_offset_exact {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    {B_card : ℝ} (hB : 0 < B_card) :
    let σ_abs : ℝ := 1 - Real.log B_card / ((d : ℝ) * Real.log (p : ℝ))
    let σ_unit : ℝ := Real.log (((p - 1 : ℕ) * p ^ (d - 1) : ℝ) / B_card) /
      ((d : ℝ) * Real.log (p : ℝ))
    σ_abs - σ_unit = Real.log ((p : ℝ) / ((p : ℝ) - 1)) / ((d : ℝ) * Real.log (p : ℝ)) ∧
    0 < σ_abs - σ_unit := by
  intro σ_abs σ_unit
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hden_pos : 0 < (d : ℝ) * Real.log (p : ℝ) := mul_pos hd_pos hlogp_pos
  have hunit_cast : (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (d - 1)) = ((p : ℝ) - 1) * (p : ℝ) ^ (d - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hunit_pos : 0 < ((p : ℝ) - 1) * (p : ℝ) ^ (d - 1) := mul_pos hp1_pos (pow_pos hp_pos _)
  have hpd_eq : (p : ℝ) ^ d = (p : ℝ) * (p : ℝ) ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hdiff : σ_abs - σ_unit =
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / ((d : ℝ) * Real.log (p : ℝ)) := by
    dsimp only [σ_abs, σ_unit]
    rw [hunit_cast, Real.log_div hunit_pos.ne' hB.ne']
    have h1 : (1 : ℝ) = Real.log ((p : ℝ) ^ d) / ((d : ℝ) * Real.log (p : ℝ)) := by
      rw [Real.log_pow, div_self hden_pos.ne']
    nth_rw 1 [h1]
    rw [← sub_div, ← sub_div]
    congr 1
    rw [hpd_eq]
    have hnum : Real.log ((p : ℝ) * (p : ℝ) ^ (d - 1)) - Real.log B_card -
          (Real.log (((p : ℝ) - 1) * (p : ℝ) ^ (d - 1)) - Real.log B_card) =
        Real.log ((p : ℝ) * (p : ℝ) ^ (d - 1)) - Real.log (((p : ℝ) - 1) * (p : ℝ) ^ (d - 1)) := by
      ring
    rw [hnum, ← Real.log_div (mul_pos hp_pos (pow_pos hp_pos _)).ne' hunit_pos.ne',
      mul_div_mul_right _ _ (pow_pos hp_pos (d - 1)).ne']
  have hpos : 0 < σ_abs - σ_unit := by
    rw [hdiff]
    have hgt1 : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div hp1_pos).mpr (by linarith)
    exact div_pos (Real.log_pos hgt1) hden_pos
  exact ⟨hdiff, hpos⟩

/-! ## 2. Explicit Non-Vacuity Witnesses (All Three Pillars) -/

/-- Witness 1 (Pillar 1): `syrH` `4 mod 9` active `k = 2` escape at `l = 0, q = 1/2, y = 4 mod 9`,
plus concrete `y = 79 mod 81` 2-step `f_4^{-1}` termination (`x₁ = 421, x₂ = 2245`). -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u2 := twoUnit 3 2 (by decide)
    let y : (ZMod (3 ^ 2))ˣ := ((ZMod.isUnit_iff_coprime 4 (3 ^ 2)).mpr (by decide)).unit
    (∃ v₂ : (ZMod (3 ^ 1))ˣ, u2 ^ 2 * y = syrNextLift 3 0 v₂ ∧ v₂.val.val % 3 = 2 ∧
      (3 / 4 : ℝ) * syrH 3 (by decide) (1 / 2) 0 v₂ ≤ syrH 3 (by decide) (1 / 2) 1 y) ∧
    ((421 : ℤ) % 27 = 16 ∧ (2245 : ℤ) % 9 = 4 ∧ (9 : ℤ) ∣ 16 * 2245 - 1 ∧
      (4 * (2245 : ℤ)) % 9 = 7) ∧
    (3 * (-11 / 5 : ℚ) + 1 = 4 * (-7 / 5) ∧ (119 : ℤ) * 7 ≡ 5 [ZMOD 9]) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let y : (ZMod (3 ^ 2))ˣ := ((ZMod.isUnit_iff_coprime 4 (3 ^ 2)).mpr (by decide)).unit
  have hy : y.val.val % 9 = 4 := by
    have hv : y.val = ((4 : ℕ) : ZMod (3 ^ 2)) := rfl
    rw [hv, ZMod.val_natCast_of_lt (by norm_num)]
  have h1 := syrH_four_mod_nine_active_k2_escape_half 0 y hy
  have h2 := seventy_nine_mod_81_two_step_f4inv_termination 1 (by norm_num)
    (y := 79) (x₁ := 421) (x₂ := 2245) (by norm_num) (by decide) (by decide)
  exact ⟨h1, ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩,
    ⟨one_fortieth_and_five_over_119_rational_identities.1.2.2.2.2,
     one_fortieth_and_five_over_119_rational_identities.2.2.2.1⟩⟩

/-- Witness 2 (Pillar 2): Concrete `p = 3, b = 5, k = 5` top-digit annihilation triggered by
`6 ∣ |A_3 - B_3|` (`u = ![1, 1, 1, 7, 1]`, `v = ![1, 1, 7, 1, 1]`, `suffixSum` at index `3`
is `1` vs `1`, diff `0`, plus non-trivial diff `6`: `![1, 1, 1, 7, 1]` vs `![1, 1, 1, 1, 7]`). -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u : Fin 5 → ℕ := ![1, 1, 1, 7, 1]
    let v : Fin 5 → ℕ := ![1, 1, 1, 1, 7]
    (3 : ℤ) ^ 2 ∣ ((2 : ℤ) ^ 7 - (2 : ℤ) ^ 1) ∧
    (orderOf (2 : ZMod (3 ^ 2)) = 6 ∧ orderOf (2 : ZMod (5 ^ 2)) = 20 ∧
      orderOf (2 : ZMod (7 ^ 2)) = 21) ∧
    (syrPrefixRes 3 (by decide) 5 5 u = syrPrefixRes 3 (by decide) 5 5 v ↔
      (3 : ℤ) ^ 5 ∣ ∑ t : Fin 3, (3 : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum u ⟨5 - 5 + t.val, by have := t.isLt; omega⟩ -
         (2 : ℤ) ^ suffixSum v ⟨5 - 5 + t.val, by have := t.isLt; omega⟩)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro _ u v
  have hsum : ∑ j : Fin 5, u j = ∑ j : Fin 5, v j := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]; decide
  have hpre : ∀ i : Fin 5, i.val < 5 - 5 → u i = v i := fun _ hi => by omega
  have h6 : 6 ∣ ((suffixSum u ⟨5 - 2, by norm_num⟩ : ℤ) -
      (suffixSum v ⟨5 - 2, by norm_num⟩ : ℤ)).natAbs := by
    have hu3 : suffixSum u ⟨3, by norm_num⟩ = 1 := by
      unfold suffixSum; decide
    have hv3 : suffixSum v ⟨3, by norm_num⟩ = 7 := by
      unfold suffixSum; decide
    change 6 ∣ ((suffixSum u ⟨3, by norm_num⟩ : ℤ) - (suffixSum v ⟨3, by norm_num⟩ : ℤ)).natAbs
    rw [hu3, hv3]; norm_num
  have hdvd : (3 : ℤ) ^ 2 ∣ ((2 : ℤ) ^ 7 - (2 : ℤ) ^ 1) :=
    (pow_two_sub_dvd_prime_sq_iff_orderOf (p := 3) (by decide) (by norm_num : 1 ≤ 7)).mpr
      (by rw [orderOf_two_zmod_sq_p3_p5_p7.1])
  exact ⟨hdvd, orderOf_two_zmod_sq_p3_p5_p7,
    syrPrefixRes_k5_p3_top_term_annihilation (b := 5) le_rfl hsum hpre h6⟩

/-- Witness 3 (Pillar 3): Concrete sub-budget Hölder converse at `p = 3, q = 2, C_B = 1,
σ = 1/2, γ = 1/4, η = 1/2`, antitonicity `q = 3/2 < q = 2`, exact `21/20` vs `3/2` ratio `7`,
and positive unit-ring offset at `p = 3, d = 2, B_card = 2`. -/
example :
    ((∑ _g : Fin 1, ((3 : ℝ) ^ (-(3 / 4 : ℝ) * 10)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
      ((Finset.univ : Finset (Fin 1)).card : ℝ) ^ (((2 : ℝ) - 1) / 2) < 1 / 2) ∧
    (subBudgetHolderThreshold 3 2 (1 / 2) (1 / 4) 1 (1 / 2) <
      subBudgetHolderThreshold 3 (3 / 2) (1 / 2) (1 / 4) 1 (1 / 2)) ∧
    (subBudgetHolderThreshold 3 (21 / 20) (1 / 2) (1 / 4) 1 (1 / 2) =
      7 * subBudgetHolderThreshold 3 (3 / 2) (1 / 2) (1 / 4) 1 (1 / 2)) ∧
    0 < (1 - Real.log (2 : ℝ) / ((2 : ℝ) * Real.log (3 : ℝ))) -
      Real.log (((3 - 1 : ℕ) * 3 ^ (2 - 1) : ℝ) / 2) / ((2 : ℝ) * Real.log (3 : ℝ)) := by
  refine ⟨?_,
    subBudgetHolderThreshold_antitone_in_q (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    subBudgetHolderThreshold_q105_eq_seven_mul_q150 3 (1 / 2) (1 / 4) (1 / 2),
    (unit_ring_sigma_offset_exact (p := 3) (d := 2) (by norm_num) (by norm_num)
      (B_card := 2) (by norm_num)).2⟩
  have hlog2_lt_log3 : Real.log (2 : ℝ) < Real.log (3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hd_gt : subBudgetHolderThreshold 3 2 (1 / 2) (1 / 4) 1 (1 / 2) < 10 := by
    unfold subBudgetHolderThreshold
    simp only [Real.log_one, zero_add, one_div, inv_inv, Nat.cast_ofNat]
    rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹ - 4⁻¹) hlog3_pos)]
    linarith
  exact unsigned_holder_shrinking_converse_half (G := Fin 1) (p := 3) (by norm_num)
    (q := 2) (CB := 1) (σ := 1 / 2) (γ := 1 / 4) (d := 10)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (κ := fun _ => (3 : ℝ) ^ (-(3 / 4 : ℝ) * 10))
    (fun _ => Real.rpow_nonneg (by norm_num) _) Finset.univ
    (by simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_ofNat]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
    (by simp only [Finset.card_fin, Nat.cast_one, one_mul]
        exact Real.one_le_rpow (by norm_num) (by norm_num))
    hd_gt

/-! ## 3. Principal Theorem (`SB #721`) -/

/-- **Principal Theorem (`SB #721`, `KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`) bundling:
1. Exact `4 mod 9` active `k = 2` hot-lift escape on `SB #712` `syrH`, `mod 27` `f_4^{-1}`
   classification, 2-step `79 mod 81` / `1/40` termination (`∀ M ≥ 1`), and exact `5/119`
   shielded fixed-point identity.
2. Prime-general `p^2 ∣ (2^A - 2^B) ↔ orderOf (2 : ZMod (p^2)) ∣ |A - B|` characterisation
   (periods `6, 20, 21` at `p = 3, 5, 7`) and top-digit annihilation collapsing `SB #719`'s
   `(k - 1)`-term collision sum to `(k - 2)` terms (`3 ≤ k ≤ b`, specialising at `k = 5, p = 3`).
3. Sub-budget shrinking-`τ` positive-margin exponential decay converse threshold, strict
   antitonicity in `q > 1`, and exact finite-`d` unit-ring exponent offset
   `log (p / (p - 1)) / (d log p) > 0`. -/
theorem krasikov_deflection_termination_valuation_cancellation_and_subbudget_converse_core :
    (∀ (l : ℕ) {q : ℝ}, 0 < q → q < 1 →
      ∀ (y : (ZMod (3 ^ (l + 2)))ˣ), y.val.val % 9 = 4 →
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let u2 := twoUnit 3 (l + 2) (by decide)
      (∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 * y ≠ syrNextLift 3 l v) ∧
      (∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 4 * y ≠ syrNextLift 3 l v) ∧
      (∃ v₂ : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 2 * y = syrNextLift 3 l v₂ ∧ v₂.val.val % 3 = 2 ∧
        syrH 3 (by decide) q (l + 1) y =
          q ^ 2 * syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) +
            3 * q * (1 - q) * syrH 3 (by decide) q l v₂ ∧
        3 * q * (1 - q) * syrH 3 (by decide) q l v₂ ≤ syrH 3 (by decide) q (l + 1) y)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ {y x₁ x₂ : ℤ}, y % 81 = 79 →
      3 * x₁ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 3)] →
      3 * x₂ + 1 ≡ 16 * x₁ [ZMOD (3 : ℤ) ^ (M + 2)] →
      x₁ % 27 = 16 ∧ x₂ % 9 = 4 ∧ (9 : ℤ) ∣ 16 * x₂ - 1 ∧ (4 * x₂) % 9 = 7) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ {y x₁ x₂ x₂₂ : ℤ},
      40 * y ≡ 1 [ZMOD (3 : ℤ) ^ (M + 3)] →
      3 * x₁ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 3)] →
      3 * x₂ + 1 ≡ 16 * x₁ [ZMOD (3 : ℤ) ^ (M + 2)] →
      3 * x₂₂ + 1 ≡ 4 * x₂ [ZMOD (3 : ℤ) ^ (M + 1)] →
      5 * x₁ ≡ -1 [ZMOD (3 : ℤ) ^ (M + 2)] ∧
      5 * x₂ ≡ -7 [ZMOD (3 : ℤ) ^ (M + 1)] ∧
      x₂ % 9 = 4 ∧ (9 : ℤ) ∣ 16 * x₂ - 1 ∧
      5 * x₂₂ ≡ -11 [ZMOD (3 : ℤ) ^ M]) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (A B : ℕ),
      (p : ℤ) ^ 2 ∣ ((2 : ℤ) ^ A - (2 : ℤ) ^ B) ↔
        orderOf (2 : ZMod (p ^ 2)) ∣ ((A : ℤ) - (B : ℤ)).natAbs) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b k : ℕ} (hk3 : 3 ≤ k) (hkb : k ≤ b),
      ∀ {u v : Fin b → ℕ}, (∑ j : Fin b, u j = ∑ j : Fin b, v j) →
      (∀ i : Fin b, i.val < b - k → u i = v i) →
      ((p : ℤ) ^ 2 ∣
        ((2 : ℤ) ^ suffixSum u ⟨b - 2, by omega⟩ - (2 : ℤ) ^ suffixSum v ⟨b - 2, by omega⟩)) →
      (syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ↔
        (p : ℤ) ^ k ∣ ∑ t : Fin (k - 2), (p : ℤ) ^ t.val *
          ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by have := t.isLt; omega⟩ -
           (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by have := t.isLt; omega⟩))) ∧
    (∀ {G : Type*} [Fintype G] {p : ℕ}, 2 ≤ p → ∀ {q CB σ γ η d : ℝ},
      1 < q → 0 < CB → 0 < γ → γ < σ → σ < 1 → 0 < η → η ≤ 1 → 0 < d →
      ∀ {κ : G → ℝ}, (∀ g, 0 ≤ κ g) → ∀ (B : Finset G),
      ∑ g : G, (κ g) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) →
      (B.card : ℝ) ≤ CB * (p : ℝ) ^ ((1 - σ) * d) →
      subBudgetHolderThreshold p q σ γ CB η < d →
      (∑ g : G, (κ g) ^ q) ^ (1 / q) * (B.card : ℝ) ^ ((q - 1) / q) < η) ∧
    (∀ {p d : ℕ}, 2 ≤ p → 1 ≤ d → ∀ {B_card : ℝ}, 0 < B_card →
      (1 - Real.log B_card / ((d : ℝ) * Real.log (p : ℝ))) -
        Real.log (((p - 1 : ℕ) * p ^ (d - 1) : ℝ) / B_card) / ((d : ℝ) * Real.log (p : ℝ)) =
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / ((d : ℝ) * Real.log (p : ℝ))) :=
  ⟨fun l {_} hq0 hq1 y hy =>
      let h := syrH_four_mod_nine_active_k2_escape l hq0 hq1 y hy
      ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun M hM {_ _ _} hy hx₁ hx₂ =>
      let h := seventy_nine_mod_81_two_step_f4inv_termination M hM hy hx₁ hx₂
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun M hM {_ _ _ _} hy hx₁ hx₂ hx₂₂ =>
      one_fortieth_two_step_deflection_termination_all_M M hM hy hx₁ hx₂ hx₂₂,
    fun {_} _ hp2 A B =>
      pow_two_sub_dvd_prime_sq_iff_orderOf_natAbs hp2 A B,
    by
      intro p _ hp2 b k hk3 hkb u v hsum hpre htop
      exact (syrPrefixRes_valuation_top_term_annihilation hp2 hk3 hkb hsum hpre htop).2,
    fun {_ _ _} hp {_ _ _ _ _ _} hq hCB hγ0 hγσ hσ1 hη0 hη1 hd {_} hκ_nn B hκ hB hd_gt =>
      unsigned_holder_shrinking_converse_threshold hp hq hCB hγ0 hγσ hσ1 hη0 hη1 hd hκ_nn B hκ hB hd_gt,
    fun {_ _} hp hd {_} hB =>
      (unit_ring_sigma_offset_exact hp hd hB).1⟩

end CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore

/- APAF Bioinformatics | KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore.lean | Approved | 2026-12-28 -/
