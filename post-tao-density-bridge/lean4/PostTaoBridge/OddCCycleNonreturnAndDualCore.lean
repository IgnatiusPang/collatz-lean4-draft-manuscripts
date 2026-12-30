/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCTwoSidedTubeEnvelope

/-!
# Finite-Shell Cycle-Return Exclusion Fraction, Dual Foils, & Bundled Core (`PT #322` Part 4)

Principal module for `PT-NEXT-DRAWUP-OCCUPATION-LAST-VISIT-AND-CYCLE-NONRETURN-DICHOTOMY` (`PT #322`):

1. **Unique cycle valuation-sum pinning** `p3_cycle_period_pins_unique_valsum`:
   under `2 * c * (3 / 2)^L ≤ 2^M`, `T_{3,c}^L(x) = x` pins `S_L(x) = Nat.log 2 (3^L) + 1`.
2. **Valuation-word injectivity** `p3_cycle_card_le_choose`:
   `|{x ∈ dyadicOddShell M : T_{3,c}^L(x) = x}| ≤ Nat.choose (Nat.log 2 (3^L)) (L - 1)`.
3. **Binomial entropy certificate** `binom_cyc_word_entropy_bound`:
   `choose (Nat.log 2 (3^L)) (L - 1) / 2^(Nat.log 2 (3^L) + 1) ≤ (5 / 6) * (24 / 25)^L`
   using `65536 / 84375 < (24 / 25)^5` and `3^5 = 243 < 256 = 2^8`.
4. **Two complementary finite-shell cycle-return exclusion bounds**:
   - `oddShell_p3_cycle_return_exclusion_fraction` (Bound A: `≤ (3 / 2) * (18 / 19)^L0` across
     all `L ∈ [L0, K]`; Bound B: `≤ (5 / 3) * (72 / 25)^L / 2^(M - 1)` at fixed period `L`);
   - `oddShell_p_ge5_cycle_return_exclusion_fraction` (`≤ rhoStarDown p ^ L0`).
5. **Dual foil separation** (`3x - 1@5`, `5x + 1@13, 17`), **explicit non-vacuity shell
   witnesses**, and principal bundled theorem
   `odd_c_drawup_occupation_last_visit_and_cycle_nonreturn_dichotomy_core`.

**Scope limit:** Governs finite-shell fractions on `dyadicOddShell M`. Does not exclude
zero-density nontrivial cycles or zero-density divergent orbits, and does not close the Collatz
conjecture or Wall 3 Q1 (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCCycleNonreturnAndDualCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfRecordRenewalCore
open PostTaoBridge.OddCDrawupChernoffBase
open PostTaoBridge.OddCMartingaleTruncBase
open PostTaoBridge.OddCDrawupDichotomy
open PostTaoBridge.OddCOccupationLastVisitMoments
open PostTaoBridge.OddCTwoSidedTubeEnvelope

/-! ## 1. Unique Cycle Valuation-Sum Pinning & Word Injectivity -/

/-- Strict positivity of the affine carry `syrTupleCP 3 c x L` for `c ≥ 1`, `L ≥ 1`. -/
lemma p3_syrTupleCP_pos {c x L : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (hL : 1 ≤ L) :
    0 < syrTupleCP 3 c x L := by
  have hc_pos : 0 < c := by omega
  induction L generalizing x with
  | zero => omega
  | succ L ih =>
      have hsp := syrOddStepP_spec (p := 3) (by decide) hc hx
      have haff1 := hsp.2.1
      have haff_all := syr_affine_identity_general_p 3 c (L + 1) x (by decide) hc hx
      have haff_t := syr_affine_identity_general_p 3 c L (syrOddStepP 3 c x) (by decide) hc hsp.2.2
      rw [Function.iterate_succ_apply] at haff_all
      have hS : syrValSumP 3 c x (L + 1) =
          padicValNat 2 (3 * x + c) + syrValSumP 3 c (syrOddStepP 3 c x) L := by
        simp [syrValSumP]
      rw [hS, pow_add, pow_succ'] at haff_all
      have hmul := congrArg (fun z => 2 ^ padicValNat 2 (3 * x + c) * z) haff_t
      have h1 : 2 ^ padicValNat 2 (3 * x + c) * (3 ^ L * syrOddStepP 3 c x) =
          3 ^ L * (3 * x + c) := by rw [← mul_assoc, mul_comm (2 ^ _), mul_assoc, haff1]
      have hc_eq : syrTupleCP 3 c x (L + 1) =
          3 ^ L * c + 2 ^ padicValNat 2 (3 * x + c) * syrTupleCP 3 c (syrOddStepP 3 c x) L := by
        nlinarith
      rw [hc_eq]
      exact Nat.add_pos_left (Nat.mul_pos (pow_pos (by decide) L) hc_pos) _

/-- Unique valuation-sum pinning for `p = 3` periodic points on `dyadicOddShell M`. -/
theorem p3_cycle_period_pins_unique_valsum {c M L x : ℕ}
    (hc : c % 2 = 1) (hL : 1 ≤ L) (hx : x ∈ dyadicOddShell M)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ L ≤ (2 : ℝ) ^ M)
    (hcyc : (syrOddStepP 3 c)^[L] x = x) :
    syrValSumP 3 c x L = Nat.log 2 (3 ^ L) + 1 := by
  have hmem := Finset.mem_filter.mp hx
  have hx_lo : (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hmem.1).1
  have hx_pos : 0 < x := by
    have : 2 ^ M ≤ x := (Finset.mem_Ico.mp hmem.1).1
    exact lt_of_lt_of_le (by positivity) this
  have haff := syr_affine_identity_general_p 3 c L x (by decide) hc hmem.2
  rw [hcyc] at haff
  have hC_pos : 0 < syrTupleCP 3 c x L := p3_syrTupleCP_pos hc hmem.2 hL
  have hlo : 3 ^ L < 2 ^ syrValSumP 3 c x L := by
    by_contra hle; push Not at hle
    have : 2 ^ syrValSumP 3 c x L * x ≤ 3 ^ L * x := Nat.mul_le_mul_right x hle
    omega
  have haff_r : (2 : ℝ) ^ syrValSumP 3 c x L * (x : ℝ) =
      (3 : ℝ) ^ L * (x : ℝ) + (syrTupleCP 3 c x L : ℝ) := by exact_mod_cast haff
  have hcb := p3_syr_carry_ratio_le hc hmem.2 L
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hC_half : (syrTupleCP 3 c x L : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x L ≤ (x : ℝ) / 2 := by
    have h1 : (c : ℝ) * (((3 : ℝ) / 2) ^ L - 1) ≤ (c : ℝ) * ((3 : ℝ) / 2) ^ L := by nlinarith
    linarith
  have hdiv : (x : ℝ) = (3 : ℝ) ^ L * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x L +
      (syrTupleCP 3 c x L : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x L := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x L ≠ 0)]; linarith
  have hratio : (x : ℝ) / 2 ≤ (3 : ℝ) ^ L * (x : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x L := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x L)] at hratio
  have hhi_r : (2 : ℝ) ^ syrValSumP 3 c x L ≤ 2 * (3 : ℝ) ^ L := by
    have hx_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    nlinarith
  have hhi : 2 ^ syrValSumP 3 c x L ≤ 2 * 3 ^ L := by exact_mod_cast hhi_r
  have hS_pos : 1 ≤ syrValSumP 3 c x L := le_trans hL (valsum_ge_step_count (by decide) hc hmem.2 L)
  have h2pred : 2 ^ (syrValSumP 3 c x L - 1) ≤ 3 ^ L := by
    have : 2 * 2 ^ (syrValSumP 3 c x L - 1) = 2 ^ syrValSumP 3 c x L := by
      conv_rhs => rw [show syrValSumP 3 c x L = (syrValSumP 3 c x L - 1) + 1 by omega, pow_succ']
    omega
  have h2succ : 3 ^ L < 2 ^ ((syrValSumP 3 c x L - 1) + 1) := by
    rwa [Nat.sub_add_cancel hS_pos]
  have hlog : Nat.log 2 (3 ^ L) = syrValSumP 3 c x L - 1 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, (pow_pos (by decide) L).ne'⟩)).mpr ⟨h2pred, h2succ⟩
  omega

/-- Strict monotonicity of `syrValSumP 3 c x` for odd `c, x`. -/
lemma p3_valsum_strictMono {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) {j k : ℕ} (hjk : j < k) :
    syrValSumP 3 c x j < syrValSumP 3 c x k := by
  have hadd := syrValSumP_add_steps (p := 3) (c := c) (x := x) j (k - j)
  rw [show j + (k - j) = k by omega] at hadd
  have hiter_odd : ((syrOddStepP 3 c)^[j] x) % 2 = 1 := by
    clear hjk hadd
    induction j generalizing x with
    | zero => simpa
    | succ j ih =>
        rw [Function.iterate_succ_apply]
        exact ih (syrOddStepP_spec (p := 3) (by decide) hc hx).2.2
  have hge := valsum_ge_step_count (p := 3) (c := c) (by decide) hc hiter_odd (k - j)
  omega

/-- Equal partial valuation sums up to `L` imply equal affine carry `syrTupleCP 3 c x L`. -/
lemma p3_valsum_eq_imp_carry_eq {c L x y : ℕ} (hc : c % 2 = 1)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hS : ∀ k ≤ L, syrValSumP 3 c x k = syrValSumP 3 c y k) :
    syrTupleCP 3 c x L = syrTupleCP 3 c y L := by
  induction L generalizing x y with
  | zero => simp [syrTupleCP]
  | succ L ih =>
      have hv1 : padicValNat 2 (3 * x + c) = padicValNat 2 (3 * y + c) := by
        simpa [syrValSumP] using hS 1 (by omega)
      have hspx := syrOddStepP_spec (p := 3) (by decide) hc hx
      have hspy := syrOddStepP_spec (p := 3) (by decide) hc hy
      have hS' : ∀ k ≤ L, syrValSumP 3 c (syrOddStepP 3 c x) k =
          syrValSumP 3 c (syrOddStepP 3 c y) k := fun k hk => by
        have := hS (k + 1) (by omega)
        simp only [syrValSumP, hv1] at this; omega
      have hih := ih hspx.2.2 hspy.2.2 hS'
      have hc_eq : ∀ z : ℕ, z % 2 = 1 →
          syrTupleCP 3 c z (L + 1) =
            3 ^ L * c + 2 ^ padicValNat 2 (3 * z + c) * syrTupleCP 3 c (syrOddStepP 3 c z) L :=
        fun z hz => by
          have hsp := syrOddStepP_spec (p := 3) (by decide) hc hz
          have h1 := syr_affine_identity_general_p 3 c (L + 1) z (by decide) hc hz
          have h2 := syr_affine_identity_general_p 3 c L (syrOddStepP 3 c z) (by decide) hc hsp.2.2
          rw [Function.iterate_succ_apply] at h1
          have hSz : syrValSumP 3 c z (L + 1) =
              padicValNat 2 (3 * z + c) + syrValSumP 3 c (syrOddStepP 3 c z) L := by
            simp [syrValSumP]
          rw [hSz, pow_add, pow_succ'] at h1
          have hm := congrArg (fun w => 2 ^ padicValNat 2 (3 * z + c) * w) h2
          have h3 : 2 ^ padicValNat 2 (3 * z + c) * (3 ^ L * syrOddStepP 3 c z) =
              3 ^ L * (3 * z + c) := by rw [← mul_assoc, mul_comm (2 ^ _), mul_assoc, hsp.2.1]
          nlinarith
      rw [hc_eq x hx, hc_eq y hy, hv1, hih]

/-- Valuation-word injectivity upper bound on `p = 3` period-`L` points in `dyadicOddShell M`. -/
theorem p3_cycle_card_le_choose {c M L : ℕ}
    (hc : c % 2 = 1) (hL : 1 ≤ L)
    (hcarry : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ L ≤ (2 : ℝ) ^ M) :
    ((dyadicOddShell M).filter (fun x => (syrOddStepP 3 c)^[L] x = x)).card ≤
      Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) := by
  set S := Nat.log 2 (3 ^ L) + 1
  set C := (dyadicOddShell M).filter (fun x => (syrOddStepP 3 c)^[L] x = x)
  let enc : ℕ → Finset ℕ := fun x =>
    (Finset.Icc 1 (L - 1)).image (fun k => syrValSumP 3 c x k - 1)
  have hmap : Set.MapsTo enc (C : Set ℕ) ((Finset.range (S - 1)).powersetCard (L - 1) : Set (Finset ℕ)) := by
    intro x hx
    obtain ⟨hxS, hcyc⟩ := Finset.mem_filter.mp hx
    have hx_odd := (Finset.mem_filter.mp hxS).2
    have hpin := p3_cycle_period_pins_unique_valsum hc hL hxS hcarry hcyc
    refine Finset.mem_powersetCard.mpr ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hk1, hkhi⟩ := Finset.mem_Icc.mp hk
      have hlt : syrValSumP 3 c x k < S := by
        dsimp only [S]; rw [← hpin]; exact p3_valsum_strictMono hc hx_odd (by omega)
      have hge1 : 1 ≤ syrValSumP 3 c x k := le_trans hk1 (valsum_ge_step_count (by decide) hc hx_odd k)
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_image_of_injOn (fun j hj k hk heq => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hgj : 1 ≤ syrValSumP 3 c x j := le_trans hj1 (valsum_ge_step_count (by decide) hc hx_odd j)
        have hgk : 1 ≤ syrValSumP 3 c x k := le_trans hk1 (valsum_ge_step_count (by decide) hc hx_odd k)
        have hseq : syrValSumP 3 c x j = syrValSumP 3 c x k := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (p3_valsum_strictMono hc hx_odd h).ne hseq
        · exact (p3_valsum_strictMono hc hx_odd h).ne' hseq)]
      rw [Nat.card_Icc]; omega
  have hinj : Set.InjOn enc (C : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hxS, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hcy⟩ := Finset.mem_filter.mp hy
    have hox := (Finset.mem_filter.mp hxS).2
    have hoy := (Finset.mem_filter.mp hyS).2
    have hpx := p3_cycle_period_pins_unique_valsum hc hL hxS hcarry hcx
    have hpy := p3_cycle_period_pins_unique_valsum hc hL hyS hcarry hcy
    have hS_eq : ∀ k ≤ L, syrValSumP 3 c x k = syrValSumP 3 c y k := by
      have hle_both : ∀ k ≤ L, syrValSumP 3 c x k = syrValSumP 3 c y k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
            intro hkL
            cases k with
            | zero => simp [syrValSumP]
            | succ k' =>
                by_cases hlast : k' + 1 = L
                · rw [hlast, hpx, hpy]
                · have hk_mem : syrValSumP 3 c x (k' + 1) - 1 ∈ enc y := by
                    rw [← heq]; exact Finset.mem_image.mpr
                      ⟨k' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
                  obtain ⟨my, hmy, hemy⟩ := Finset.mem_image.mp hk_mem
                  have hge_x := le_trans (by omega : 1 ≤ k' + 1) (valsum_ge_step_count (p := 3) (by decide) hc hox (k' + 1))
                  have hge_y := le_trans (Finset.mem_Icc.mp hmy).1 (valsum_ge_step_count (p := 3) (by decide) hc hoy my)
                  have hemy' : syrValSumP 3 c y my = syrValSumP 3 c x (k' + 1) := by omega
                  have hle1 : syrValSumP 3 c y (k' + 1) ≤ syrValSumP 3 c x (k' + 1) := by
                    by_cases hcm : k' + 1 ≤ my
                    · rcases eq_or_lt_of_le hcm with rfl | hlt
                      · omega
                      · rw [← hemy']; exact (p3_valsum_strictMono hc hoy hlt).le
                    · exfalso
                      have hprev := ih k' (by omega) (by omega)
                      have hlt1 := p3_valsum_strictMono hc hox (by omega : k' < k' + 1)
                      have hle_my : syrValSumP 3 c y my ≤ syrValSumP 3 c y k' := by
                        rcases eq_or_lt_of_le (by omega : my ≤ k') with h_eq | hlt
                        · rw [h_eq]
                        · exact (p3_valsum_strictMono hc hoy hlt).le
                      omega
                  have hk_mem2 : syrValSumP 3 c y (k' + 1) - 1 ∈ enc x := by
                    rw [heq]; exact Finset.mem_image.mpr
                      ⟨k' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
                  obtain ⟨mx, hmx, hemx⟩ := Finset.mem_image.mp hk_mem2
                  have hge_x2 := le_trans (Finset.mem_Icc.mp hmx).1 (valsum_ge_step_count (p := 3) (by decide) hc hox mx)
                  have hge_y2 := le_trans (by omega : 1 ≤ k' + 1) (valsum_ge_step_count (p := 3) (by decide) hc hoy (k' + 1))
                  have hemx' : syrValSumP 3 c x mx = syrValSumP 3 c y (k' + 1) := by omega
                  have hle2 : syrValSumP 3 c x (k' + 1) ≤ syrValSumP 3 c y (k' + 1) := by
                    by_cases hcm : k' + 1 ≤ mx
                    · rcases eq_or_lt_of_le hcm with rfl | hlt
                      · omega
                      · rw [← hemx']; exact (p3_valsum_strictMono hc hox hlt).le
                    · exfalso
                      have hprev := ih k' (by omega) (by omega)
                      have hlt1 := p3_valsum_strictMono hc hoy (by omega : k' < k' + 1)
                      have hle_mx : syrValSumP 3 c x mx ≤ syrValSumP 3 c x k' := by
                        rcases eq_or_lt_of_le (by omega : mx ≤ k') with h_eq | hlt
                        · rw [h_eq]
                        · exact (p3_valsum_strictMono hc hox hlt).le
                      omega
                  omega
      exact hle_both
    have hCeq := p3_valsum_eq_imp_carry_eq hc hox hoy hS_eq
    have hax := syr_affine_identity_general_p 3 c L x (by decide) hc hox
    have hay := syr_affine_identity_general_p 3 c L y (by decide) hc hoy
    rw [hcx] at hax; rw [hcy, hpy, ← hCeq] at hay
    have hgt : 3 ^ L < 2 ^ S := by
      rw [show S = Nat.log 2 (3 ^ L) + 1 by rfl]
      exact Nat.lt_pow_succ_log_self (by decide) (3 ^ L)
    rw [hpx] at hax
    have hax' : 2 ^ S * x = 3 ^ L * x + syrTupleCP 3 c x L := hax
    have hay' : 2 ^ S * y = 3 ^ L * y + syrTupleCP 3 c x L := hay
    have hsub_eq : (2 ^ S - 3 ^ L) * x = (2 ^ S - 3 ^ L) * y := by
      rw [Nat.sub_mul, Nat.sub_mul]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hsub_eq
  calc C.card ≤ ((Finset.range (S - 1)).powersetCard (L - 1)).card :=
        Finset.card_le_card_of_injOn enc hmap hinj
    _ = Nat.choose (S - 1) (L - 1) := by rw [Finset.card_powersetCard, Finset.card_range]
    _ = Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) := rfl

/-! ## 2. Binomial Entropy Certificate & Cycle-Return Exclusion Fractions -/

/-- Unconditional binomial entropy certificate for `p = 3` cycle valuation words (`L ≥ 1`):
`choose (Nat.log 2 (3^L)) (L - 1) / 2^(Nat.log 2 (3^L) + 1) ≤ (5 / 6) * (24 / 25)^L`
via `65536 / 84375 < (24 / 25)^5` and `3^5 = 243 < 256 = 2^8`. -/
theorem binom_cyc_word_entropy_bound {L : ℕ} (hL : 1 ≤ L) :
    (Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) : ℝ) / (2 : ℝ) ^ (Nat.log 2 (3 ^ L) + 1) ≤
      (5 / 6 : ℝ) * (24 / 25 : ℝ) ^ L := by
  set n := Nat.log 2 (3 ^ L)
  have h2n_le : 2 ^ n ≤ 3 ^ L := Nat.pow_log_le_self 2 (pow_pos (by decide) L).ne'
  have hL_le_n : L - 1 ≤ n := by
    have h2 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
    have : L ≤ n := Nat.le_log_of_pow_le (by decide) h2
    omega
  have h5n_le_8L : 5 * n ≤ 8 * L := by
    have h1 : 2 ^ (5 * n) ≤ 3 ^ (5 * L) := by
      rw [mul_comm 5 n, mul_comm 5 L, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left h2n_le 5
    have h2 : 3 ^ (5 * L) < 2 ^ (8 * L) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3 ^ 5 < 2 ^ 8) (by omega)
    have h3 : 2 ^ (5 * n) < 2 ^ (8 * L) := lt_of_le_of_lt h1 h2
    by_contra hgt; push Not at hgt
    exact not_lt.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt.le) h3
  have hbin : (Nat.choose n (L - 1) : ℝ) * ((5 : ℝ) / 8) ^ (L - 1) *
      ((3 : ℝ) / 8) ^ (n - (L - 1)) ≤ 1 := by
    have hadd := add_pow ((5 : ℝ) / 8) ((3 : ℝ) / 8) n
    rw [show (5 : ℝ) / 8 + 3 / 8 = 1 by norm_num, one_pow] at hadd
    have hmem : L - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun m => ((5 : ℝ) / 8) ^ m * ((3 : ℝ) / 8) ^ (n - m) *
      (Nat.choose n m : ℝ)) (fun _ _ => by positivity) hmem
    linarith
  have hstep1 : (Nat.choose n (L - 1) : ℝ) / (2 : ℝ) ^ (n + 1) ≤
      (5 / 6 : ℝ) * ((3 : ℝ) / 5) ^ L * ((4 : ℝ) / 3) ^ n := by
    have hmul := mul_le_mul_of_nonneg_right hbin
      (by positivity : (0 : ℝ) ≤ ((8 : ℝ) / 5) ^ (L - 1) * ((8 : ℝ) / 3) ^ (n - (L - 1)) /
        (2 : ℝ) ^ (n + 1))
    have hc1 : ((5 : ℝ) / 8) ^ (L - 1) * ((8 : ℝ) / 5) ^ (L - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hc2 : ((3 : ℝ) / 8) ^ (n - (L - 1)) * ((8 : ℝ) / 3) ^ (n - (L - 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hl : (Nat.choose n (L - 1) : ℝ) * ((5 : ℝ) / 8) ^ (L - 1) *
          ((3 : ℝ) / 8) ^ (n - (L - 1)) *
          (((8 : ℝ) / 5) ^ (L - 1) * ((8 : ℝ) / 3) ^ (n - (L - 1)) / (2 : ℝ) ^ (n + 1)) =
        (Nat.choose n (L - 1) : ℝ) / (2 : ℝ) ^ (n + 1) := by
      calc _ = (Nat.choose n (L - 1) : ℝ) *
            ((((5 : ℝ) / 8) ^ (L - 1) * ((8 : ℝ) / 5) ^ (L - 1)) *
              (((3 : ℝ) / 8) ^ (n - (L - 1)) * ((8 : ℝ) / 3) ^ (n - (L - 1)))) / (2 : ℝ) ^ (n + 1) := by
                ring
        _ = _ := by rw [hc1, hc2]; ring
    have hr : ((8 : ℝ) / 5) ^ (L - 1) * ((8 : ℝ) / 3) ^ (n - (L - 1)) / (2 : ℝ) ^ (n + 1) =
        (5 / 6 : ℝ) * ((3 : ℝ) / 5) ^ L * ((4 : ℝ) / 3) ^ n := by
      have h85 : ((8 : ℝ) / 5) ^ (L - 1) = (5 / 8 : ℝ) * ((8 : ℝ) / 5) ^ L := by
        conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ']; ring
      have h83 : ((8 : ℝ) / 3) ^ (n - (L - 1)) = (8 / 3 : ℝ) * ((8 : ℝ) / 3) ^ n * ((3 : ℝ) / 8) ^ L := by
        have hs : ((8 : ℝ) / 3) ^ (n - (L - 1)) * ((8 : ℝ) / 3) ^ (L - 1) = ((8 : ℝ) / 3) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hL_le_n]
        have hinv : ((8 : ℝ) / 3) ^ (L - 1) * ((3 : ℝ) / 8) ^ (L - 1) = 1 := by
          rw [← mul_pow]; norm_num
        have h38 : ((3 : ℝ) / 8) ^ (L - 1) = (8 / 3 : ℝ) * ((3 : ℝ) / 8) ^ L := by
          conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ']; ring
        calc ((8 : ℝ) / 3) ^ (n - (L - 1))
            = ((8 : ℝ) / 3) ^ (n - (L - 1)) * (((8 : ℝ) / 3) ^ (L - 1) * ((3 : ℝ) / 8) ^ (L - 1)) := by
                rw [hinv, mul_one]
          _ = (((8 : ℝ) / 3) ^ (n - (L - 1)) * ((8 : ℝ) / 3) ^ (L - 1)) * ((3 : ℝ) / 8) ^ (L - 1) := by ring
          _ = _ := by rw [hs, h38]; ring
      rw [h85, h83, pow_succ (2 : ℝ) n]
      have h43 : ((8 : ℝ) / 3) ^ n / (2 : ℝ) ^ n = ((4 : ℝ) / 3) ^ n := by
        rw [← div_pow]; norm_num
      have h35 : ((8 : ℝ) / 5) ^ L * ((3 : ℝ) / 8) ^ L = ((3 : ℝ) / 5) ^ L := by
        rw [← mul_pow]; norm_num
      calc (5 / 8 : ℝ) * ((8 : ℝ) / 5) ^ L * ((8 / 3 : ℝ) * ((8 : ℝ) / 3) ^ n * ((3 : ℝ) / 8) ^ L) /
            ((2 : ℝ) ^ n * 2)
          = (5 / 8 * (8 / 3) / 2) * (((8 : ℝ) / 5) ^ L * ((3 : ℝ) / 8) ^ L) *
              (((8 : ℝ) / 3) ^ n / (2 : ℝ) ^ n) := by ring
        _ = (5 / 6 : ℝ) * ((3 : ℝ) / 5) ^ L * ((4 : ℝ) / 3) ^ n := by rw [h35, h43]; norm_num
    rw [hl, one_mul, hr] at hmul; exact hmul
  have hpow5 : (((3 : ℝ) / 5) ^ L * ((4 : ℝ) / 3) ^ n) ^ 5 ≤ ((24 / 25 : ℝ) ^ L) ^ 5 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h43_le : ((4 : ℝ) / 3) ^ (n * 5) ≤ ((4 : ℝ) / 3) ^ (8 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcomb : ((3 : ℝ) / 5) ^ (L * 5) * ((4 : ℝ) / 3) ^ (8 * L) =
        ((65536 : ℝ) / 84375) ^ L := by
      rw [show ((3 : ℝ) / 5) ^ (L * 5) = (((3 : ℝ) / 5) ^ 5) ^ L by rw [← pow_mul, mul_comm],
        show ((4 : ℝ) / 3) ^ (8 * L) = (((4 : ℝ) / 3) ^ 8) ^ L by rw [← pow_mul],
        ← mul_pow]
      norm_num
    have hrhs : ((24 / 25 : ℝ) ^ L) ^ 5 = ((24 / 25 : ℝ) ^ 5) ^ L := by
      rw [← pow_mul, mul_comm, pow_mul]
    have hcert : ((65536 : ℝ) / 84375) ≤ (24 / 25 : ℝ) ^ 5 := by norm_num
    calc ((3 : ℝ) / 5) ^ (L * 5) * ((4 : ℝ) / 3) ^ (n * 5)
        ≤ ((3 : ℝ) / 5) ^ (L * 5) * ((4 : ℝ) / 3) ^ (8 * L) :=
          mul_le_mul_of_nonneg_left h43_le (by positivity)
      _ = ((65536 : ℝ) / 84375) ^ L := hcomb
      _ ≤ ((24 / 25 : ℝ) ^ 5) ^ L := pow_le_pow_left₀ (by norm_num) hcert L
      _ = ((24 / 25 : ℝ) ^ L) ^ 5 := hrhs.symm
  have hroot : ((3 : ℝ) / 5) ^ L * ((4 : ℝ) / 3) ^ n ≤ (24 / 25 : ℝ) ^ L := by
    by_contra hgt; push Not at hgt
    exact not_lt.mpr hpow5 (pow_lt_pow_left₀ hgt (by positivity) (by decide : 5 ≠ 0))
  nlinarith

/-- Unconditional `p = 3` finite-shell cycle-return exclusion fractions (Bound A across all
periods `L ∈ [L0, K]` via last-visit, Bound B at fixed period `L` via valuation-word injectivity
and binomial entropy certificate). -/
theorem oddShell_p3_cycle_return_exclusion_fraction {c M K L0 L : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) (hL01 : 1 ≤ L0) (hL0K : L0 ≤ K) (hL1 : 1 ≤ L) :
    ((3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 2) → 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M →
      (((dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
        (syrOddStepP 3 c)^[ℓ] x = x)).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
        (3 / 2 : ℝ) * (18 / 19 : ℝ) ^ L0) ∧
    (2 * (c : ℝ) * ((3 : ℝ) / 2) ^ L ≤ (2 : ℝ) ^ M →
      (((dyadicOddShell M).filter (fun x => (syrOddStepP 3 c)^[L] x = x)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (5 / 3 : ℝ) * (72 / 25 : ℝ) ^ L / (2 : ℝ) ^ (M - 1)) := by
  have _ := hK
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  refine ⟨fun hcond hcarry => ?_, fun hcarry => ?_⟩
  · have hsub : (dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
          (syrOddStepP 3 c)^[ℓ] x = x) ⊆
        (dyadicOddShell M).filter (fun x => L0 - 1 < orbitAboveStartLastVisit 3 c x K) := by
      intro x hx
      obtain ⟨hxS, ℓ, hlo, hhi, hcyc⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
      have hmem : ℓ ∈ (Finset.Icc 1 K).filter (fun t => (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, by rw [hcyc]⟩
      have hle := Finset.le_sup (f := id) hmem
      change ℓ ≤ orbitAboveStartLastVisit 3 c x K at hle; omega
    have hlv := (oddShell_p3_actual_orbit_last_visit_and_occ_moments (ℓ := L0 - 1) (k := 1)
      hc hM (by omega) le_rfl hcond hcarry).1
    rw [Nat.sub_add_cancel hL01] at hlv
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hcard_s : (((dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
          (syrOddStepP 3 c)^[ℓ] x = x)).card : ℝ) ≤
        (((dyadicOddShell M).filter (fun x => L0 - 1 < orbitAboveStartLastVisit 3 c x K)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h1 := le_trans (div_le_div_of_nonneg_right hcard_s hS_pos.le) hlv
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 18 / 19) L0]
  · set S := Nat.log 2 (3 ^ L) + 1
    have hch : (((dyadicOddShell M).filter (fun x => (syrOddStepP 3 c)^[L] x = x)).card : ℝ) ≤
        (Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) : ℝ) := by
      exact_mod_cast p3_cycle_card_le_choose hc hL1 hcarry
    have hbin := binom_cyc_word_entropy_bound hL1
    have h2S_le : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ L := by
      exact_mod_cast (by
        have h1 : 2 ^ Nat.log 2 (3 ^ L) ≤ 3 ^ L :=
          Nat.pow_log_le_self 2 (pow_pos (by decide) L).ne'
        rw [show S = Nat.log 2 (3 ^ L) + 1 by rfl, pow_succ']; omega : 2 ^ S ≤ 2 * 3 ^ L)
    rw [dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hbd : (Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) : ℝ) ≤
        (5 / 6 : ℝ) * (24 / 25 : ℝ) ^ L * (2 : ℝ) ^ S :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)).mp hbin
    have hnum : (Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) : ℝ) ≤ (5 / 3 : ℝ) * (72 / 25 : ℝ) ^ L := by
      calc _ ≤ (5 / 6 : ℝ) * (24 / 25 : ℝ) ^ L * (2 : ℝ) ^ S := hbd
        _ ≤ (5 / 6 : ℝ) * (24 / 25 : ℝ) ^ L * (2 * (3 : ℝ) ^ L) :=
              mul_le_mul_of_nonneg_left h2S_le (by positivity)
        _ = (5 / 3 : ℝ) * (((24 : ℝ) / 25) ^ L * (3 : ℝ) ^ L) := by ring
        _ = (5 / 3 : ℝ) * (72 / 25 : ℝ) ^ L := by rw [← mul_pow]; norm_num
    exact div_le_div_of_nonneg_right (le_trans hch hnum) (by positivity)

/-- Unconditional all-odd `p ≥ 5` finite-shell cycle-return exclusion fraction (Bound A). -/
theorem oddShell_p_ge5_cycle_return_exclusion_fraction {p c M K L0 : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M)
    (hL01 : 1 ≤ L0) (hL0K : L0 ≤ K) (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
      (syrOddStepP p c)^[ℓ] x = x)).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
      rhoStarDown p ^ L0 := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hsub : (dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
        (syrOddStepP p c)^[ℓ] x = x) ⊆
      (dyadicOddShell M).filter (fun x => L0 - 1 < orbitBelowStartLastVisit p c x K) := by
    intro x hx
    obtain ⟨hxS, ℓ, hlo, hhi, hcyc⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    have hmem : ℓ ∈ (Finset.Icc 1 K).filter (fun t => ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, by rw [hcyc]⟩
    have hle := Finset.le_sup (f := id) hmem
    change ℓ ≤ orbitBelowStartLastVisit p c x K at hle; omega
  have hlv := (oddShell_p_ge5_last_visit_below_exp_tail_and_moments (ℓ := L0 - 1) (k := 1)
    hp hp5 hc hM (by omega) le_rfl hcond).1
  rw [Nat.sub_add_cancel hL01] at hlv
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) hlv

/-! ## 3. Dual Foil Separation & Principal `PT #322` Bundled Theorem -/

/-- Dual foil separation for `PT #322`: `3x - 1@5` (period `2`), `5x + 1@13` (period `3`),
and `5x + 1@17` (period `3`) all achieve maximal occupation `O_{K,orb}^+ = K`, maximal
last-visit `L_{K,orb}^+ = K`, and periodic return for all `K ≥ 1`. -/
theorem pt322_dual_foil_occupation_and_cycle_separation :
    (∀ K : ℕ, 1 ≤ K →
      ((Finset.Icc 1 K).filter (fun t => (5 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ))).card = K ∧
      ((Finset.Icc 1 K).filter (fun t => (5 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ))).sup id = K ∧
      syrNegStep31^[2 * K] 5 = 5) ∧
    (∀ K : ℕ, 1 ≤ K →
      orbitAboveStartOcc 5 1 13 K = K ∧ orbitAboveStartLastVisit 5 1 13 K = K ∧
      (syrOddStepP 5 1)^[3 * K] 13 = 13) ∧
    (∀ K : ℕ, 1 ≤ K →
      orbitAboveStartOcc 5 1 17 K = K ∧ orbitAboveStartLastVisit 5 1 17 K = K ∧
      (syrOddStepP 5 1)^[3 * K] 17 = 17) := by
  have hf := dual_foil_neg31_and_pos51_separation
  have h13_per : ∀ m : ℕ, (syrOddStepP 5 1)^[3 * m] 13 = 13 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show 3 * (m + 1) = 3 + 3 * m by omega, Function.iterate_add_apply, ih]
        exact hf.2.2.2.1.1.2.2
  have h17_per : ∀ m : ℕ, (syrOddStepP 5 1)^[3 * m] 17 = 17 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show 3 * (m + 1) = 3 + 3 * m by omega, Function.iterate_add_apply, ih]
        exact hf.2.2.2.2.1.1.2.2
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun K hK => ?_⟩
  · have hfilt : (Finset.Icc 1 K).filter (fun t => (5 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ)) =
        Finset.Icc 1 K := Finset.filter_eq_self.mpr fun t _ => by
      rw [hf.1 t]; split_ifs <;> norm_num
    refine ⟨by rw [hfilt, Nat.card_Icc]; omega,
      le_antisymm (Finset.sup_le fun t ht => (Finset.mem_Icc.mp (by rwa [hfilt] at ht)).2)
        (Finset.le_sup (f := id) (by rw [hfilt]; exact Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)),
      by rw [hf.1 (2 * K)]; simp⟩
  · have hfilt : (Finset.Icc 1 K).filter (fun t => ((13 : ℕ) : ℝ) ≤ ((syrOddStepP 5 1)^[t] 13 : ℝ)) =
        Finset.Icc 1 K := Finset.filter_eq_self.mpr fun t _ => by exact_mod_cast hf.2.2.2.1.2.1 t
    refine ⟨by unfold orbitAboveStartOcc; rw [hfilt, Nat.card_Icc]; omega,
      by unfold orbitAboveStartLastVisit; rw [hfilt]
         exact le_antisymm (Finset.sup_le fun _ ht => (Finset.mem_Icc.mp ht).2)
           (Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)),
      h13_per K⟩
  · have hfilt : (Finset.Icc 1 K).filter (fun t => ((17 : ℕ) : ℝ) ≤ ((syrOddStepP 5 1)^[t] 17 : ℝ)) =
        Finset.Icc 1 K := Finset.filter_eq_self.mpr fun t _ => by exact_mod_cast hf.2.2.2.2.1.2.1 t
    refine ⟨by unfold orbitAboveStartOcc; rw [hfilt, Nat.card_Icc]; omega,
      by unfold orbitAboveStartLastVisit; rw [hfilt]
         exact le_antisymm (Finset.sup_le fun _ ht => (Finset.mem_Icc.mp ht).2)
           (Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)),
      h17_per K⟩

/-- Principal `PT #322` bundled theorem: unified two-sided `2`-adic Chernoff bounds, Markov shift
lemma, zero-overflow truncated Cramér-Lundberg martingale bounds, running-maximum drawup/drawdown
dichotomy (`p = 3` vs all odd `p ≥ 5`), exponential tails and uniform-in-`K` all-order moments for
occupation and last-visit (symbolic and actual-orbit threshold `x`), simultaneous 5-event
two-sided record-ladder tube and all-time envelope, finite-shell cycle-return exclusion fractions
(Bound A via last-visit, Bound B via unique pinning + word-injectivity + binomial entropy
certificate), dual foil separation (`3x - 1@5`, `5x + 1@13, 17`), and explicit non-vacuity shell
witnesses. Explicitly maintains `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. -/
theorem odd_c_drawup_occupation_last_visit_and_cycle_nonreturn_dichotomy_core :
    (∀ p c K R R0 x0 a : ℕ, ∀ b : ℝ, p % 2 = 1 → 3 ≤ p → c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      R0 ≤ R → 1 ≤ b → b < 2 →
      (((Finset.range (2 ^ R)).filter
        (fun j => R0 < syrValSumP p c (x0 + 2 * a * j) K)).card : ℝ) / (2 : ℝ) ^ R ≤
        (b / (2 - b)) ^ K * b ^ (-(R0 : ℤ))) ∧
    (∀ p c K R R0 x0 a : ℕ, ∀ α : ℝ, p % 2 = 1 → 3 ≤ p → c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      R0 ≤ R → 0 < α → α ≤ 1 →
      (((Finset.range (2 ^ R)).filter
        (fun j => syrValSumP p c (x0 + 2 * a * j) K ≤ R0)).card : ℝ) / (2 : ℝ) ^ R ≤
        (α / (2 - α)) ^ K * α ^ (-(R0 : ℤ))) ∧
    (∀ c H R x0 a : ℕ, ∀ β α : ℝ, c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      0 < β → 0 < α → α ≤ 1 →
      (((Finset.range (2 ^ R)).filter
        (fun j => (∃ h ≤ H, β * (2 : ℝ) ^ syrValSumP 3 c (x0 + 2 * a * j) h ≤ (3 : ℝ) ^ h) ∧
          syrValSumP 3 c (x0 + 2 * a * j) H ≤ R)).card : ℝ) / (2 : ℝ) ^ R ≤ β ^ (-α)) ∧
    (∀ p c H R x0 a : ℕ, ∀ α : ℝ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → x0 % 2 = 1 → a % 2 = 1 →
      0 < α → α ≤ 1 →
      (((Finset.range (2 ^ R)).filter
        (fun j => (∃ h ≤ H, (p : ℝ) ^ h ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) h) ∧
          syrValSumP p c (x0 + 2 * a * j) H ≤ R)).card : ℝ) / (2 : ℝ) ^ R ≤
        α ^ (thetaMinusP p)) ∧
    ((∀ c M K u : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ K → 3 * K ≤ M - 1 →
        (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ u ≤ maxDrawupRatio 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ ((K : ℝ) + 1) * (27 / 32 : ℝ) ^ u ∧
        (∑ x ∈ dyadicOddShell M, Real.logb 2 (maxDrawupRatio 3 c x K)) /
          ((dyadicOddShell M).card : ℝ) ≤ Real.logb 2 (K : ℝ) + 5) ∧
      (∀ p c M K : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ K →
        (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x : ℕ => ∀ t ≤ K,
          ((syrOddStepP p c)^[t] x : ℝ) <
            (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ))).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ 2 * (gStarP p) ^ K)) ∧
    ((∀ c M K ℓ k : ℕ, c % 2 = 1 → 1 ≤ M → ℓ < K → 1 ≤ k →
        (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 2) → 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M →
        (((dyadicOddShell M).filter (fun x => ℓ < orbitAboveStartLastVisit 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (18 / 19 : ℝ) ^ (ℓ + 1) ∧
        (∑ x ∈ dyadicOddShell M, (orbitAboveStartOcc 3 c x K : ℝ) ^ k) /
          ((dyadicOddShell M).card : ℝ) ≤ Real.sqrt 2 * (k.factorial : ℝ) * (19 : ℝ) ^ k) ∧
      (∀ p c M K ℓ k : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → ℓ < K → 1 ≤ k →
        (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x => ℓ < orbitBelowStartLastVisit p c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ rhoStarDown p ^ (ℓ + 1) ∧
        (∑ x ∈ dyadicOddShell M, (orbitBelowStartOcc p c x K : ℝ) ^ k) /
          ((dyadicOddShell M).card : ℝ) ≤ (k.factorial : ℝ) / (1 - rhoStarDown p) ^ k)) ∧
    (∀ c M K u v ℓ : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ K → 1 ≤ u → 1 ≤ v → 1 ≤ ℓ → ℓ ≤ K →
      3 * K + v ≤ M - 1 →
      2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K * (2 : ℝ) ^ ((K : ℝ) / 32) ≤ (2 : ℝ) ^ M →
      (((dyadicOddShell M).filter (fun x => ¬ (maxDrawupRatio 3 c x K < (2 : ℝ) ^ u ∧
        (∀ t ≤ K, ((syrOddStepP 3 c)^[t] x : ℝ) < (2 : ℝ) ^ u * (x : ℝ)) ∧
        (∀ t ≤ K, ((3 : ℝ) / 8) ^ t * (2 : ℝ) ^ (-(v : ℤ)) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ∧
        orbitAboveStartLastVisit 3 c x K < ℓ ∧
        (∃ t, 1 ≤ t ∧ t ≤ K ∧
          ((syrOddStepP 3 c)^[t] x : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 32) * (x : ℝ))))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        (K : ℝ) * (2 : ℝ) ^ (-(u : ℤ)) + (27 / 32 : ℝ) ^ K + (2 : ℝ) ^ (1 - (u : ℤ)) +
          (27 / 5 : ℝ) * (3 / 4 : ℝ) ^ v + Real.sqrt 2 * (18 / 19 : ℝ) ^ ℓ +
          (49 / 50 : ℝ) ^ K + 3 * ((8 : ℝ) / 9) ^ ((K : ℝ) / 32)) ∧
    ((∀ L : ℕ, 1 ≤ L →
        (Nat.choose (Nat.log 2 (3 ^ L)) (L - 1) : ℝ) / (2 : ℝ) ^ (Nat.log 2 (3 ^ L) + 1) ≤
          (5 / 6 : ℝ) * (24 / 25 : ℝ) ^ L) ∧
      (∀ c M K L0 L : ℕ, c % 2 = 1 → 1 ≤ M → 1 ≤ K → 1 ≤ L0 → L0 ≤ K → 1 ≤ L →
        ((3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 2) → 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ K ≤ (2 : ℝ) ^ M →
          (((dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
            (syrOddStepP 3 c)^[ℓ] x = x)).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
            (3 / 2 : ℝ) * (18 / 19 : ℝ) ^ L0) ∧
        (2 * (c : ℝ) * ((3 : ℝ) / 2) ^ L ≤ (2 : ℝ) ^ M →
          (((dyadicOddShell M).filter (fun x => (syrOddStepP 3 c)^[L] x = x)).card : ℝ) /
            ((dyadicOddShell M).card : ℝ) ≤ (5 / 3 : ℝ) * (72 / 25 : ℝ) ^ L / (2 : ℝ) ^ (M - 1))) ∧
      (∀ p c M K L0 : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M → 1 ≤ L0 → L0 ≤ K →
        (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter (fun x => ∃ ℓ, L0 ≤ ℓ ∧ ℓ ≤ K ∧
          (syrOddStepP p c)^[ℓ] x = x)).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
          rhoStarDown p ^ L0)) ∧
    (((66706983 : ℝ) / 71663616 < (99 / 100 : ℝ) ^ 4) ∧
      ((65536 : ℝ) / 84375 < (24 / 25 : ℝ) ^ 5) ∧
      (∀ K : ℕ, 1 ≤ K →
        ((Finset.Icc 1 K).filter (fun t => (5 : ℝ) ≤ ((syrNegStep31^[t] 5 : ℕ) : ℝ))).card = K ∧
        syrNegStep31^[2 * K] 5 = 5) ∧
      (∀ K : ℕ, 1 ≤ K → orbitAboveStartOcc 5 1 13 K = K ∧ (syrOddStepP 5 1)^[3 * K] 13 = 13) ∧
      (∀ K : ℕ, 1 ≤ K → orbitAboveStartOcc 5 1 17 K = K ∧ (syrOddStepP 5 1)^[3 * K] 17 = 17) ∧
      (3 * 4 + 1 ≤ 13 ∧ 3 * 5 + 1 ≤ 16 ∧ 5 ^ 4 ≤ 2 ^ 10 ∧ 7 ^ 3 ≤ 2 ^ 9)) := by
  have hfl := pt322_dual_foil_occupation_and_cycle_separation
  exact ⟨fun _ _ _ _ _ _ _ _ hp hp3 hc hx0 ha hR0 hb1 hb2 =>
      cyl_valsum_gt_R0_chernoff hp hp3 hc hx0 ha hR0 hb1 hb2,
    fun _ _ _ _ _ _ _ _ hp hp3 hc hx0 ha hR0 hα0 hα1 =>
      cyl_valsum_le_R0_chernoff hp hp3 hc hx0 ha hR0 hα0 hα1,
    fun _ _ _ _ _ _ _ hc hx0 ha hβ hα0 hα1 =>
      p3_upward_martingale_trunc_bound hc hx0 ha hβ hα0 hα1,
    fun _ _ _ _ _ _ _ hp hp5 hc hx0 ha hα0 hα1 =>
      p_ge5_downward_martingale_trunc_bound hp hp5 hc hx0 ha hα0 hα1,
    ⟨fun _ _ _ _ hc hM hK h3K => (oddShell_p3_drawup_exp_tail_and_log_mean (u := _) hc hM hK).2.1 h3K,
      fun _ _ _ _ hp hp5 hc hM hK hcond =>
        (oddShell_p_ge5_drawup_linear_and_drawdown_exp_tail (u := 0) hp hp5 hc hM hK).2 hcond⟩,
    ⟨fun _ _ _ _ _ hc hM hℓ hk hcond hcarry =>
        let h := oddShell_p3_actual_orbit_last_visit_and_occ_moments hc hM hℓ hk hcond hcarry
        ⟨h.1, h.2.1⟩,
      fun _ _ _ _ _ _ hp hp5 hc hM hℓ hk hcond =>
        let h := oddShell_p_ge5_last_visit_below_exp_tail_and_moments hp hp5 hc hM hℓ hk hcond
        ⟨h.1, h.2.1⟩⟩,
    fun _ _ _ _ _ _ hc hM hK hu hv hℓ1 hℓK h3Kv hcarry =>
      oddShell_p3_simultaneous_two_sided_tube_and_envelope hc hM hK hu hv hℓ1 hℓK h3Kv hcarry,
    ⟨fun _ hL => binom_cyc_word_entropy_bound hL,
      fun _ _ _ _ _ hc hM hK hL01 hL0K hL1 =>
        oddShell_p3_cycle_return_exclusion_fraction hc hM hK hL01 hL0K hL1,
      fun _ _ _ _ _ hp hp5 hc hM hL01 hL0K hcond =>
        oddShell_p_ge5_cycle_return_exclusion_fraction hp hp5 hc hM hL01 hL0K hcond⟩,
    ⟨drawup_drawdown_rational_certificates.1, by norm_num,
      fun K hK => ⟨(hfl.1 K hK).1, (hfl.1 K hK).2.2⟩,
      fun K hK => ⟨(hfl.2.1 K hK).1, (hfl.2.1 K hK).2.2⟩,
      fun K hK => ⟨(hfl.2.2 K hK).1, (hfl.2.2 K hK).2.2⟩,
      by decide, by decide, by decide, by decide⟩⟩

end PostTaoBridge.OddCCycleNonreturnAndDualCore

/- APAF Bioinformatics | OddCCycleNonreturnAndDualCore.lean | Approved | 2026-12-28 -/
