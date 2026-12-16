/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ShellBohrWaveletPlancherelDualityBase
import CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore

/-!
# `DE-0151` Hybrid / Cauchy-Schwarz Shell Bounds & Bijective Disjoint AP Fibre Core (`#454`)

Completes `#454` atop `CollatzAnalytic.ShellBohrWaveletPlancherelDualityBase`:
1. **`DE-0151` Shell-Stratified Triple-Minimum Hybrid, Cauchy-Schwarz `L^4`, & Bottom-Shell
   Inflation (`0` Premises):**
   Proves shell-wise Cauchy-Schwarz `L^4` (`sqrt (shellFourierL4 f v) * sqrt (shellFourierL4 g v)`)
   and triple-minimum hybrid Plancherel bounds on `addGroupConv f (unitTwistPush γ g)`, plus exact
   equality at `v = M - 1` vs `2^{M-1}` naive `ℓ^1 × ℓ^1` bottom-shell inflation on `diracZero`.
2. **Disjoint Sub-Half `M = (58 * K) / 100` `apShortWindow` Carry-Fibre Decomposition (`0` Premises):**
   Decomposes every mod-`2^M` residue fibre `F_mod(x)` bijectively across disjoint
   `apShortWindow` carries `r ≤ R_max` (`24 ≤ K`), bounding `|F_mod(x)| ≤ (27 K + 1) * N_act(x)`.
-/

namespace CollatzAnalytic.ShellBohrWaveletPlancherelDualityAndBijectiveAPCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
open CollatzAnalytic.OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore
open CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ShellBohrWaveletPlancherelDualityBase

private lemma finset_sum_mul_le_sum_mul_sum {α : Type*} (s : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x) :
    ∑ x ∈ s, a x * b x ≤ (∑ x ∈ s, a x) * (∑ x ∈ s, b x) := by
  calc ∑ x ∈ s, a x * b x
      ≤ ∑ x ∈ s, a x * (∑ y ∈ s, b y) := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (ha x hx)
        exact Finset.single_le_sum (fun y hy => hb y hy) hx
    _ = (∑ x ∈ s, a x) * (∑ y ∈ s, b y) := by rw [← Finset.sum_mul]

private lemma finset_sum_mul_le_sum_mul_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a b : α → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) :
    ∑ x ∈ s, a x * b x ≤ (∑ x ∈ s, a x) * s.sup' hs b := by
  calc ∑ x ∈ s, a x * b x
      ≤ ∑ x ∈ s, a x * s.sup' hs b := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (ha x hx)
        exact Finset.le_sup' b hx
    _ = (∑ x ∈ s, a x) * s.sup' hs b := by rw [← Finset.sum_mul]

private lemma finset_sum_mul_le_sup'_mul_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a b : α → ℝ) (hb : ∀ x ∈ s, 0 ≤ b x) :
    ∑ x ∈ s, a x * b x ≤ s.sup' hs a * (∑ x ∈ s, b x) := by
  calc ∑ x ∈ s, a x * b x
      ≤ ∑ x ∈ s, s.sup' hs a * b x := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hb x hx)
        exact Finset.le_sup' a hx
    _ = s.sup' hs a * (∑ x ∈ s, b x) := by rw [← Finset.mul_sum]

/-- **`DE-0151` Shell-Stratified Hybrid / Cauchy-Schwarz `L^4` Bounds & Bottom-Shell Inflation (`0` Premises):**
1. The AC energy of `addGroupConv f (unitTwistPush γ g)` satisfies BOTH shell-by-shell
   Cauchy-Schwarz `∑_v √(L4 f v) √(L4 g v)` AND shell-by-shell triple-minimum hybrid bounds;
2. On the bottom shell `v = 0` (`|S_0| = 2^{M-1}`), naive `ℓ^1 × ℓ^1` product inflates by `2^{M-1}`
   on `diracZero`. -/
theorem de0151_shell_hybrid_cauchy_schwarz_and_bottom_shell_inflation :
    (∀ (M : ℕ) (hM : 1 ≤ M) (γ : (ZMod (2 ^ M))ˣ) (f g : ZMod (2 ^ M) → ℝ),
      let acEnergy := ∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 -
        (1 / (2 : ℝ) ^ M) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2
      acEnergy ≤ (1 / (2 : ℝ) ^ M) * ∑ v ∈ Finset.range M,
          Real.sqrt (shellFourierL4 M f v) * Real.sqrt (shellFourierL4 M g v) ∧
      acEnergy ≤ (1 / (2 : ℝ) ^ M) * ∑ v ∈ Finset.range M,
          min (shellPlancherelEnergy M f v * shellPlancherelEnergy M g v)
            (if hS : (twoAdicFreqShell M v).Nonempty then
              min (shellPlancherelEnergy M f v *
                    ((twoAdicFreqShell M v).sup' hS (fun η => ‖zmodFT (2 ^ M) g η‖ ^ 2)))
                  (shellPlancherelEnergy M g v *
                    ((twoAdicFreqShell M v).sup' hS (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2)))
            else 0)) ∧
    (∀ (M : ℕ), 1 ≤ M →
      let diracZero : ZMod (2 ^ M) → ℝ := fun x => if x = 0 then 1 else 0
      shellPlancherelEnergy M diracZero 0 * shellPlancherelEnergy M diracZero 0 =
        (2 : ℝ) ^ (M - 1) * ∑ ξ ∈ twoAdicFreqShell M 0,
          ‖zmodFT (2 ^ M) diracZero ξ‖ ^ 2 * ‖zmodFT (2 ^ M) diracZero ξ‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro M hM γ f g
    have : NeZero (2 ^ M) := ⟨by positivity⟩
    have hN1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
    have hpl := zmod_addGroupConv_plancherel_dc_ac_identity hN1 f (unitTwistPush γ g)
    have hmass : ∑ x : ZMod (2 ^ M), unitTwistPush γ g x = ∑ x : ZMod (2 ^ M), g x :=
      (zmodFT_unitTwistPush γ g 0).1
    have hpart := (zmod_two_pow_nonzero_freq_shell_partition M hM
      (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2 *
        ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2)).2.2
    have hsub :
        ∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 -
            (1 / (2 : ℝ) ^ M) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2 =
          (1 / (2 : ℝ) ^ M) * ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
            ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2 := by
      have hcast : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
      rw [hpl, hmass, hcast, hpart]
      ring
    rw [hsub]
    have hinv := (shell_plancherel_eq_bohrWaveletImbalance_and_unit_bijection.2 M hM γ)
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity)⟩
    · have hvM : v < M := Finset.mem_range.mp hv
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (twoAdicFreqShell M v)
        (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2)
        (fun ξ => ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2)
      have hsq1 : ∑ ξ ∈ twoAdicFreqShell M v, (‖zmodFT (2 ^ M) f ξ‖ ^ 2) ^ 2 =
          shellFourierL4 M f v := by
        refine Finset.sum_congr rfl fun ξ _ => by ring
      have hsq2 : ∑ ξ ∈ twoAdicFreqShell M v,
            (‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2) ^ 2 = shellFourierL4 M g v := by
        rw [← (hinv v hvM).2 g |>.2]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      rwa [hsq1, hsq2] at hcs
    · have hvM : v < M := Finset.mem_range.mp hv
      have hmap := (hinv v hvM).1
      have h_l1 : ∑ ξ ∈ twoAdicFreqShell M v,
            ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2 ≤
          shellPlancherelEnergy M f v * shellPlancherelEnergy M g v := by
        rw [← (hinv v hvM).2 g |>.1]
        exact finset_sum_mul_le_sum_mul_sum (twoAdicFreqShell M v)
          (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2)
          (fun ξ => ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      refine le_min h_l1 ?_
      by_cases hS : (twoAdicFreqShell M v).Nonempty
      · simp only [hS, ↓reduceDIte]
        refine le_min ?_ ?_
        · have hstep := finset_sum_mul_le_sum_mul_sup' (twoAdicFreqShell M v) hS
            (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2)
            (fun ξ => ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2)
            (fun _ _ => sq_nonneg _)
          have hsup_le : (twoAdicFreqShell M v).sup' hS
                (fun ξ => ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2) ≤
              (twoAdicFreqShell M v).sup' hS (fun η => ‖zmodFT (2 ^ M) g η‖ ^ 2) := by
            refine Finset.sup'_le hS _ fun ξ hξ => ?_
            rw [(zmodFT_unitTwistPush γ g ξ).2]
            exact Finset.le_sup' (fun η => ‖zmodFT (2 ^ M) g η‖ ^ 2) (hmap ξ hξ)
          exact hstep.trans (mul_le_mul_of_nonneg_left hsup_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        · have hstep := finset_sum_mul_le_sup'_mul_sum (twoAdicFreqShell M v) hS
            (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2)
            (fun ξ => ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2)
            (fun _ _ => sq_nonneg _)
          have hE_eq : ∑ ξ ∈ twoAdicFreqShell M v,
                ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2 = shellPlancherelEnergy M g v :=
            (hinv v hvM).2 g |>.1
          rw [hE_eq] at hstep
          calc ∑ ξ ∈ twoAdicFreqShell M v,
                ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2
              ≤ ((twoAdicFreqShell M v).sup' hS (fun ξ' => ‖zmodFT (2 ^ M) f ξ'‖ ^ 2)) *
                  shellPlancherelEnergy M g v := hstep
            _ = shellPlancherelEnergy M g v *
                  ((twoAdicFreqShell M v).sup' hS (fun ξ' => ‖zmodFT (2 ^ M) f ξ'‖ ^ 2)) :=
                mul_comm _ _
      · simp only [hS, ↓reduceDIte]
        have hmt : twoAdicFreqShell M v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        rw [hmt, Finset.sum_empty]
  · intro M hM diracZero
    have : NeZero (2 ^ M) := ⟨by positivity⟩
    have hft1 : ∀ ξ : ZMod (2 ^ M), ‖zmodFT (2 ^ M) diracZero ξ‖ ^ 2 = 1 := fun ξ => by
      unfold zmodFT
      have hz : ∑ x : ZMod (2 ^ M), (diracZero x : ℂ) * stdChar (2 ^ M) (ξ * x) = 1 := by
        rw [Finset.sum_eq_single (0 : ZMod (2 ^ M))]
        · simp [diracZero, stdChar_zero]
        · intro b _ hb0; simp [diracZero, hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hz, norm_one, one_pow]
    have hcard0 : ((twoAdicFreqShell M 0).card : ℝ) = (2 : ℝ) ^ (M - 1) := by
      exact_mod_cast (twoAdicFreqShell_top_and_bottom_card M hM).2
    have hE : shellPlancherelEnergy M diracZero 0 = ((twoAdicFreqShell M 0).card : ℝ) := by
      unfold shellPlancherelEnergy
      simp_rw [hft1]
      simp
    have hS : ∑ ξ ∈ twoAdicFreqShell M 0,
          ‖zmodFT (2 ^ M) diracZero ξ‖ ^ 2 * ‖zmodFT (2 ^ M) diracZero ξ‖ ^ 2 =
        ((twoAdicFreqShell M 0).card : ℝ) := by
      simp_rw [hft1]
      simp
    rw [hE, hS, hcard0]

/-- **Bijective Disjoint `apShortWindow` Carry-Fibre Decomposition (`0` Premises, `K ≥ 24`):**
On `#431`'s admissible strip at `M = (58 * K) / 100`:
1. Every mod-`2^M` residue fibre `F_mod(x)` decomposes disjointly across quotient carries
   `r ≤ R_max := (3^A + 9 K + 1) / 2^M`;
2. `F_mod(x).card = ∑_{r ≤ R_max} |(wordLift '' F_mod(x)) ∩ apShortWindow r x|`;
3. `|F_mod(x)| ≤ (27 K + 1) * |{r ≤ R_max : F_r(x).Nonempty}|`. -/
theorem subhalf_minimax_disjoint_apShortWindow_carry_fibre_decomposition
    (a_base W_strip : ℝ) (ha_lo : -1 ≤ a_base) (ha_hi : a_base ≤ 0) (hW_nn : 0 ≤ W_strip)
    (hfit : (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114)
    (K A : ℕ) (hK24 : 24 ≤ K) :
    let M : ℕ := (58 * K) / 100
    let R_max : ℕ := (3 ^ A + 9 * K + 1) / 2 ^ M
    let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
      onesTotal K (extendWord K u) = A}
    ∀ x : ZMod (2 ^ M),
      let F_mod := {u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}
      let liftF := F_mod.image (fun u => (wordLift K (extendWord K u)).val)
      F_mod.card = ∑ r ∈ Finset.range (R_max + 1),
        ({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card ∧
      (U.Nonempty → F_mod.card = ∑ r ∈ Finset.range (R_max + 1),
        (liftF ∩ apShortWindow a_base W_strip K M A r x.val).card) ∧
      (F_mod.card : ℝ) ≤ (27 * (K : ℝ) + 1) *
        (((Finset.range (R_max + 1)).filter (fun r =>
          ({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).Nonempty)).card : ℝ) := by
  intro M R_max U x F_mod liftF
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have hsub_props := subhalf_minimax_ap_short_windows_automatically_disjoint a_base W_strip
    ha_lo ha_hi hW_nn hfit K A hK24
  have hcap_props := exact_wordShortcutOut_tube_fibre_linear_cap a_base W_strip hW_nn K A
  have hW_lt2 : W_strip < 2 := by
    have habs : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
    linarith
  have h3W_le9 : (3 : ℝ) ^ W_strip ≤ 9 := by
    calc (3 : ℝ) ^ W_strip ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hW_lt2.le
      _ = 9 := by norm_num
  have h3diff_le27 : (3 : ℝ) ^ (W_strip - a_base) ≤ 27 := by
    calc (3 : ℝ) ^ (W_strip - a_base) ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 27 := by norm_num
  have hr_le : ∀ u ∈ F_mod, wordShortcutOut K (extendWord K u) / 2 ^ M ≤ R_max := by
    intro u hu
    have huU := (Finset.mem_filter.mp hu).1
    have hwo_lt : (wordShortcutOut K (extendWord K u) : ℝ) < (3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1 :=
      (hcap_props.1 u huU).2
    have hwo_lt2 : (wordShortcutOut K (extendWord K u) : ℝ) < ((3 ^ A + 9 * K + 1 : ℕ) : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hm : (3 : ℝ) ^ W_strip * (K : ℝ) ≤ 9 * (K : ℝ) := mul_le_mul_of_nonneg_right h3W_le9 hK_nn
      push_cast
      linarith
    have hwo_nat : wordShortcutOut K (extendWord K u) ≤ 3 ^ A + 9 * K + 1 := by
      have : wordShortcutOut K (extendWord K u) < 3 ^ A + 9 * K + 1 := by exact_mod_cast hwo_lt2
      omega
    exact Nat.div_le_div_right hwo_nat
  have hmap_fib : ∀ r : ℕ,
      {u ∈ F_mod | wordShortcutOut K (extendWord K u) / 2 ^ M = r} =
        {u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val} := fun r => by
    ext u
    simp only [F_mod, Finset.mem_filter]
    constructor
    · rintro ⟨⟨huU, hmod⟩, hdiv⟩
      have hmod_val : wordShortcutOut K (extendWord K u) % 2 ^ M = x.val := by
        have hv := congr_arg ZMod.val hmod
        rwa [ZMod.val_natCast] at hv
      have hdm := Nat.div_add_mod (wordShortcutOut K (extendWord K u)) (2 ^ M)
      rw [hdiv, hmod_val, mul_comm] at hdm
      exact ⟨huU, by omega⟩
    · rintro ⟨huU, heq⟩
      have hxlt : x.val < 2 ^ M := ZMod.val_lt x
      have hmod_val : wordShortcutOut K (extendWord K u) % 2 ^ M = x.val := by
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxlt]
      have hdiv_val : wordShortcutOut K (extendWord K u) / 2 ^ M = r := by
        rw [heq, mul_comm, Nat.mul_add_div (by positivity : 0 < 2 ^ M), Nat.div_eq_of_lt hxlt, add_zero]
      have hmod : (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x := by
        apply ZMod.val_injective; rw [ZMod.val_natCast, hmod_val]
      exact ⟨⟨huU, hmod⟩, hdiv_val⟩
  have hpart_card : F_mod.card = ∑ r ∈ Finset.range (R_max + 1),
      ({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun u => wordShortcutOut K (extendWord K u) / 2 ^ M)
      (s := F_mod) (t := Finset.range (R_max + 1)) (fun u hu =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le u hu)))
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hmap_fib r]
  refine ⟨hpart_card, fun hUne => ?_, ?_⟩
  · rw [hpart_card]
    refine Finset.sum_congr rfl fun r _ => ?_
    have himg : ({u ∈ F_mod | wordShortcutOut K (extendWord K u) / 2 ^ M = r}).image
          (fun u => (wordLift K (extendWord K u)).val) =
        liftF ∩ apShortWindow a_base W_strip K M A r x.val := by
      ext z
      simp only [Finset.mem_image, Finset.mem_inter, liftF]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huF : u ∈ F_mod := (Finset.mem_filter.mp hu).1
        have huU := (Finset.mem_filter.mp huF).1
        have hmod := (Finset.mem_filter.mp huF).2
        have hdiv : wordShortcutOut K (extendWord K u) / 2 ^ M = r := (Finset.mem_filter.mp hu).2
        refine ⟨⟨u, huF, rfl⟩, ?_⟩
        rw [← hdiv]
        exact hsub_props.1 u huU x hmod
      · rintro ⟨⟨u, huF, rfl⟩, hwin⟩
        have huU := (Finset.mem_filter.mp huF).1
        have hmod := (Finset.mem_filter.mp huF).2
        let r_u := wordShortcutOut K (extendWord K u) / 2 ^ M
        have hwin_u := hsub_props.1 u huU x hmod
        have hr_eq : r_u = r := by
          by_contra hne
          have hdisj := hsub_props.2 hUne x r_u r hne
          exact (Finset.disjoint_left.mp hdisj hwin_u) hwin
        exact ⟨u, Finset.mem_filter.mpr ⟨huF, hr_eq⟩, rfl⟩
    rw [← hmap_fib r, ← himg, Finset.card_image_of_injOn]
    intro u₁ _ u₂ _ heq
    exact wordLift_inj K (ZMod.val_injective (2 ^ K) heq)
  · have hfib_bd : ∀ r : ℕ,
        (({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card : ℝ) ≤
          27 * (K : ℝ) + 1 := fun r => by
      have h1 := hcap_props.2.1 (r * 2 ^ M + x.val)
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have hm : (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) ≤ 27 * (K : ℝ) :=
        mul_le_mul_of_nonneg_right h3diff_le27 hK_nn
      exact h1.trans (by linarith)
    rw [hpart_card]
    let act := (Finset.range (R_max + 1)).filter (fun r =>
      ({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).Nonempty)
    have hsplit_act :
        ∑ r ∈ Finset.range (R_max + 1),
            (({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card : ℝ) =
          ∑ r ∈ act, (({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hne
      · rfl
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    push_cast
    rw [hsplit_act]
    calc ∑ r ∈ act, (({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).card : ℝ)
        ≤ ∑ _r ∈ act, (27 * (K : ℝ) + 1) := Finset.sum_le_sum (fun r _ => hfib_bd r)
      _ = (act.card : ℝ) * (27 * (K : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (27 * (K : ℝ) + 1) * (act.card : ℝ) := mul_comm _ _

/-- **Principal Declaration `#454`:**
Exact `2`-adic `twoAdicFreqShell` Plancherel ↔ `bohrWaveletImbalance` identity (`0` premises),
odd-unit shell invariance, `DE-0151` shell-wise Cauchy-Schwarz `L^4` & triple-minimum hybrid
bounds vs bottom-shell `2^{M-1}` inflation, and bijective disjoint `apShortWindow` carry-fibre
decomposition at `M = (58 * K) / 100` (`K ≥ 24`). -/
theorem shell_bohr_wavelet_plancherel_duality_de0151_hybrid_and_bijective_ap_fibres :
    (∀ (M m K : ℕ) (U : Finset (Fin K → Bool)), 1 ≤ M → m < M →
      (1 / (2 : ℝ) ^ M) *
          shellPlancherelEnergy M (fun x : ZMod (2 ^ M) => bohrCellCount K U M x.val) (M - 1 - m) =
        bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m)) ∧
    (∀ (M : ℕ) (hM : 1 ≤ M) (γ : (ZMod (2 ^ M))ˣ) (v : ℕ), v < M →
      (∀ ξ ∈ twoAdicFreqShell M v, (γ : ZMod (2 ^ M)) * ξ ∈ twoAdicFreqShell M v) ∧
      (∀ g : ZMod (2 ^ M) → ℝ,
        shellPlancherelEnergy M (unitTwistPush γ g) v = shellPlancherelEnergy M g v ∧
        shellFourierL4 M (unitTwistPush γ g) v = shellFourierL4 M g v)) ∧
    (∀ (M : ℕ) (hM : 1 ≤ M) (γ : (ZMod (2 ^ M))ˣ) (f g : ZMod (2 ^ M) → ℝ),
      let acEnergy := ∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 -
        (1 / (2 : ℝ) ^ M) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2
      acEnergy ≤ (1 / (2 : ℝ) ^ M) * ∑ v ∈ Finset.range M,
          Real.sqrt (shellFourierL4 M f v) * Real.sqrt (shellFourierL4 M g v)) ∧
    (∀ (a_base W_strip : ℝ), -1 ≤ a_base → a_base ≤ 0 → 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∀ (K A : ℕ), 24 ≤ K →
      let M : ℕ := (58 * K) / 100
      let R_max : ℕ := (3 ^ A + 9 * K + 1) / 2 ^ M
      let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
        onesTotal K (extendWord K u) = A}
      ∀ x : ZMod (2 ^ M),
        let F_mod := {u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}
        let liftF := F_mod.image (fun u => (wordLift K (extendWord K u)).val)
        (U.Nonempty → F_mod.card = ∑ r ∈ Finset.range (R_max + 1),
          (liftF ∩ apShortWindow a_base W_strip K M A r x.val).card) ∧
        (F_mod.card : ℝ) ≤ (27 * (K : ℝ) + 1) *
          (((Finset.range (R_max + 1)).filter (fun r =>
            ({u ∈ U | wordShortcutOut K (extendWord K u) = r * 2 ^ M + x.val}).Nonempty)).card : ℝ)) :=
  ⟨shell_plancherel_eq_bohrWaveletImbalance_and_unit_bijection.1,
   shell_plancherel_eq_bohrWaveletImbalance_and_unit_bijection.2,
   fun M hM γ f g => (de0151_shell_hybrid_cauchy_schwarz_and_bottom_shell_inflation.1 M hM γ f g).1,
   fun a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24 x =>
     let h := subhalf_minimax_disjoint_apShortWindow_carry_fibre_decomposition
       a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24 x
     ⟨h.2.1, h.2.2⟩⟩

end CollatzAnalytic.ShellBohrWaveletPlancherelDualityAndBijectiveAPCore

-- APAF Bioinformatics | ShellBohrWaveletPlancherelDualityAndBijectiveAPCore.lean | Approved | 2026-12-16
