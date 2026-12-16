/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore
import CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore

/-!
# OpenAI Family 148 Dyadic Cell Equivalence, Rényi-`2` Identity, & Short-Window AP Reduction (`Track 61C`, `#437`)

Connects `#436`'s unconditional tube drift linearity and `wordShortcutOut` integer-fibre cap to
OpenAI Family 148 (`SelfSimilar`, Lemmas 2.1 & 3.2) dyadic grid-cell collision entropy:

1. **`zeroPadLiftVal` & Low-`K`-Bit Agreement (`0` premises):**
   Defines the `(K + M)`-bit zero-padded lift `zeroPadLiftVal K M A w` and proves
   `zeroPadLiftVal K M A w % 2^K = (wordLift K w).val` when `onesTotal K w = A`, giving
   injectivity across all words `Fin K → Bool`.
2. **`dyadic_cell_iff_wordShortcutOut_mod` (`0` premises, `0` mismatches):**
   Proves for all `w₁, w₂` sharing `onesTotal K w_i = A` that
   `(wordShortcutOut K w₁ : ZMod (2^M)) = (wordShortcutOut K w₂ : ZMod (2^M)) ↔ zeroPadLiftVal K M A w₁ / 2^K = zeroPadLiftVal K M A w₂ / 2^K`.
3. **`renyi2_wordShortcutOut_eq_dyadic_cell_sum` & `dyadic_grid_box_counting_renyi2_floor` (`0` premises):**
   Equates `ZMod (2^M)` shortcut-output collision energy `E^+(U)` to the scale-`2^(-M)` dyadic
   cell collision sum (`OpenAI 148`) and proves `(U.card)^2 / activeCells.card ≤ E^+(U)` and
   `(U.card)^2 / 2^M ≤ E^+(U)`.
4. **`general_mod_two_pow_tube_fibre_ap_cap` (`#437`, `0` premises):**
   Partitions arbitrary `mod 2^M` fibres on any fixed-`A` tube strip into `O(K)`-width short
   intervals (`#436`), reducing `TubeOutputModTwoPowL2Bound` to short-window AP dispersion.
-/

namespace CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore

private instance instNeZeroTwoPowSDCA (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Zero-Padded `(K + M)`-Bit Lift & Exact `2^(-M)` Dyadic Cell Equivalence -/

/-- `(K + M)`-bit `3`-adic carry lift element in `ZMod (2^(K + M))` for a truncated `K`-bit word. -/
noncomputable def zeroPadLiftZMod (K M A : ℕ) (w : ℕ → Bool) : ZMod (2 ^ (K + M)) :=
  -((inv3ZMod (K + M)) ^ A * (wordC K w : ZMod (2 ^ (K + M))))

/-- Natural-number value in `[0, 2^(K + M))` of `zeroPadLiftZMod K M A w`. -/
noncomputable def zeroPadLiftVal (K M A : ℕ) (w : ℕ → Bool) : ℕ :=
  (zeroPadLiftZMod K M A w).val

/-- Low-`K`-bit agreement: `zeroPadLiftVal K M A w % 2^K = (wordLift K w).val` when `onesTotal K w = A`. -/
theorem zeroPadLiftVal_mod_eq_wordLift_val (K M A : ℕ) (w : ℕ → Bool)
    (hA : onesTotal K w = A) :
    zeroPadLiftVal K M A w % 2 ^ K = (wordLift K w).val := by
  let hKL : K ≤ K + M := Nat.le_add_right K M
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 hKL) (ZMod (2 ^ K))
  have hcast : proj (zeroPadLiftZMod K M A w) = wordLift K w := by
    unfold zeroPadLiftZMod wordLift
    rw [hA]
    simp only [proj, map_neg, map_mul, map_pow, map_natCast, inv3_castHom_eq hKL]
  have hval := congrArg ZMod.val hcast
  rwa [zmod_castHom_val_eq] at hval

/-- Global injectivity of `u ↦ zeroPadLiftVal K M (onesTotal K (extendWord K u)) (extendWord K u)`. -/
theorem zeroPadLiftVal_inj_on_words (K M : ℕ) :
    Function.Injective (fun u : Fin K → Bool =>
      zeroPadLiftVal K M (onesTotal K (extendWord K u)) (extendWord K u)) := by
  intro u₁ u₂ heq
  dsimp only at heq
  have hm := congrArg (· % 2 ^ K) heq
  rw [zeroPadLiftVal_mod_eq_wordLift_val K M _ _ rfl,
    zeroPadLiftVal_mod_eq_wordLift_val K M _ _ rfl] at hm
  exact wordLift_inj K (ZMod.val_injective _ hm)

/-- Exact high-`M`-bit cell formula:
`zeroPadLiftVal K M A w / 2^K = (-((inv3ZMod M)^A * (wordShortcutOut K w : ZMod (2^M)))).val`. -/
theorem zeroPadLiftVal_div_eq_neg_inv3_wordShortcutOut (K M A : ℕ) (w : ℕ → Bool)
    (hA : onesTotal K w = A) :
    zeroPadLiftVal K M A w / 2 ^ K =
      (-((inv3ZMod M) ^ A * (wordShortcutOut K w : ZMod (2 ^ M)))).val := by
  let L := zeroPadLiftVal K M A w
  let q := L / 2 ^ K
  let x := (wordLift K w).val
  let y := wordShortcutOut K w
  have hmod : L % 2 ^ K = x := zeroPadLiftVal_mod_eq_wordLift_val K M A w hA
  have hL_eq : L = 2 ^ K * q + x := by
    rw [← hmod]; exact (Nat.div_add_mod L (2 ^ K)).symm
  have hzKM : ((3 ^ A * L + wordC K w : ℕ) : ZMod (2 ^ (K + M))) = 0 := by
    dsimp [L]
    unfold zeroPadLiftVal
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold zeroPadLiftZMod
    calc (3 : ZMod (2 ^ (K + M))) ^ A * (-((inv3ZMod (K + M)) ^ A * (wordC K w : ZMod (2 ^ (K + M))))) +
          (wordC K w : ZMod (2 ^ (K + M)))
        = -((3 : ZMod (2 ^ (K + M))) ^ A * (inv3ZMod (K + M)) ^ A) *
            (wordC K w : ZMod (2 ^ (K + M))) + (wordC K w : ZMod (2 ^ (K + M))) := by ring
      _ = -1 * (wordC K w : ZMod (2 ^ (K + M))) + (wordC K w : ZMod (2 ^ (K + M))) := by
            rw [inv3_pow_cancel]
      _ = 0 := by ring
  have hdvdKM : 2 ^ (K + M) ∣ 3 ^ A * L + wordC K w :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzKM
  have hm_wo : 3 ^ A * x + wordC K w = 2 ^ K * y := by
    have hm := wordShortcutOut_mul_two_pow K w
    rw [hA] at hm
    exact hm.symm
  have heq_mul : 3 ^ A * L + wordC K w = 2 ^ K * (3 ^ A * q + y) := calc
    3 ^ A * L + wordC K w = 3 ^ A * (2 ^ K * q + x) + wordC K w := by rw [hL_eq]
    _ = 2 ^ K * (3 ^ A * q) + (3 ^ A * x + wordC K w) := by ring
    _ = 2 ^ K * (3 ^ A * q) + 2 ^ K * y := by rw [hm_wo]
    _ = 2 ^ K * (3 ^ A * q + y) := by ring
  rw [pow_add, heq_mul] at hdvdKM
  have hdvdM : 2 ^ M ∣ 3 ^ A * q + y :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) K) hdvdKM
  have hzM : (3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M)) + (y : ZMod (2 ^ M)) = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (3 ^ A * q + y) (2 ^ M)).mpr hdvdM
    push_cast at h0
    exact h0
  have hqZ : (q : ZMod (2 ^ M)) = -((inv3ZMod M) ^ A * (y : ZMod (2 ^ M))) := by
    have hmul := congrArg (fun z => (inv3ZMod M) ^ A * z) hzM
    rw [mul_zero, mul_add, ← mul_assoc, mul_comm ((inv3ZMod M) ^ A), inv3_pow_cancel, one_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hL_lt : L < 2 ^ K * 2 ^ M := by
    rw [← pow_add]
    exact ZMod.val_lt _
  have hq_lt : q < 2 ^ M := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hL_lt)
  have hqv := congrArg ZMod.val hqZ
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt] at hqv

/-- **OpenAI Family 148 Exact Dyadic Cell Equivalence (`0` Premises, `0` Mismatches, `#437`):**
For any words `w₁, w₂` with equal `onesTotal K w_i = A`, `wordShortcutOut K w₁ ≡ wordShortcutOut K w₂ (mod 2^M)`
if and only if their zero-padded `(K + M)`-bit lifts share the same scale-`2^(-M)` dyadic cell
`zeroPadLiftVal K M A w_i / 2^K`. -/
theorem dyadic_cell_iff_wordShortcutOut_mod (K M A : ℕ) (w₁ w₂ : ℕ → Bool)
    (h1 : onesTotal K w₁ = A) (h2 : onesTotal K w₂ = A) :
    ((wordShortcutOut K w₁ : ZMod (2 ^ M)) = (wordShortcutOut K w₂ : ZMod (2 ^ M))) ↔
      (zeroPadLiftVal K M A w₁ / 2 ^ K = zeroPadLiftVal K M A w₂ / 2 ^ K) := by
  rw [zeroPadLiftVal_div_eq_neg_inv3_wordShortcutOut K M A w₁ h1,
    zeroPadLiftVal_div_eq_neg_inv3_wordShortcutOut K M A w₂ h2]
  constructor
  · intro h; rw [h]
  · intro hv
    have hz : -((inv3ZMod M) ^ A * (wordShortcutOut K w₁ : ZMod (2 ^ M))) =
        -((inv3ZMod M) ^ A * (wordShortcutOut K w₂ : ZMod (2 ^ M))) :=
      ZMod.val_injective _ hv
    have hmul := congrArg (fun z => -((3 : ZMod (2 ^ M)) ^ A * z)) hz
    simp only [mul_neg, neg_neg, ← mul_assoc, inv3_pow_cancel, one_mul] at hmul
    exact hmul

/-! ## 2. Scale-`2^(-M)` Rényi-`2` Collision Identity & Box-Counting Grid Floor -/

/-- **OpenAI Family 148 (`SelfSimilar`, Lemma 2.1/3.2) Rényi-`2` Collision Identity (`0` Premises):**
On any fixed-`A` subset `U : Finset (Fin K → Bool)`, the `ZMod (2^M)` additive collision energy of
`wordShortcutOut K` equals the scale-`2^(-M)` dyadic cell collision energy of `zeroPadLiftVal K M A`. -/
theorem renyi2_wordShortcutOut_eq_dyadic_cell_sum (K M A : ℕ)
    (U : Finset (Fin K → Bool))
    (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 =
      ∑ q ∈ Finset.range (2 ^ M),
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 := by
  let phi : ZMod (2 ^ M) → ℕ := fun x => (-((inv3ZMod M) ^ A * x)).val
  refine Finset.sum_bij (fun x _ => phi x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro x₁ _ x₂ _ hpx
    have hz := ZMod.val_injective _ hpx
    have hmul := congrArg (fun z => -((3 : ZMod (2 ^ M)) ^ A * z)) hz
    simp only [mul_neg, neg_neg, ← mul_assoc, inv3_pow_cancel, one_mul] at hmul
    exact hmul
  · intro q hq
    have hq_lt : q < 2 ^ M := Finset.mem_range.mp hq
    refine ⟨-((3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M))), Finset.mem_univ _, ?_⟩
    dsimp [phi]
    have heq : -((inv3ZMod M) ^ A * -((3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M)))) =
        (q : ZMod (2 ^ M)) := by
      calc -((inv3ZMod M) ^ A * -((3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M))))
          = ((3 : ZMod (2 ^ M)) ^ A * (inv3ZMod M) ^ A) * (q : ZMod (2 ^ M)) := by ring
        _ = 1 * (q : ZMod (2 ^ M)) := by rw [inv3_pow_cancel]
        _ = (q : ZMod (2 ^ M)) := one_mul _
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
  · intro x _
    congr 3
    ext u
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hu
    have hcell := zeroPadLiftVal_div_eq_neg_inv3_wordShortcutOut K M A (extendWord K u) (hU u hu)
    rw [hcell]
    dsimp [phi]
    constructor
    · intro hx; rw [hx]
    · intro hv
      have hz := ZMod.val_injective _ hv
      have hmul := congrArg (fun z => -((3 : ZMod (2 ^ M)) ^ A * z)) hz
      simp only [mul_neg, neg_neg, ← mul_assoc, inv3_pow_cancel, one_mul] at hmul
      exact hmul

/-- **OpenAI Family 148 Active-Cell Box-Counting vs Rényi-`2` Inequality (`0` Premises):**
`(|U|)^2 ≤ |activeCells| * E^+(U)` and `(|U|)^2 / 2^M ≤ E^+(U)` for every fixed-`A` ensemble `U`. -/
theorem dyadic_grid_box_counting_renyi2_floor (K M A : ℕ)
    (U : Finset (Fin K → Bool))
    (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    let activeCells := U.image (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K)
    ((U.card : ℝ) ^ 2 ≤ (activeCells.card : ℝ) *
      ∑ q ∈ Finset.range (2 ^ M),
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2) ∧
    ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤
      ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2) := by
  intro activeCells
  have hsub : activeCells ⊆ Finset.range (2 ^ M) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
    have hlt : zeroPadLiftVal K M A (extendWord K u) < 2 ^ K * 2 ^ M := by
      rw [← pow_add]; exact ZMod.val_lt _
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt))
  have hsum_act : ∑ q ∈ activeCells,
        ((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ) =
      (U.card : ℝ) := by
    have hc := Finset.card_eq_sum_card_fiberwise
      (f := fun u : Fin K → Bool => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K)
      (s := U) (t := activeCells) (fun u hu => Finset.mem_image_of_mem _ hu)
    exact_mod_cast hc.symm
  have hcs_act := finset_sq_sum_le_card_mul_sum_sq activeCells
    (fun q => ((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ))
  rw [hsum_act] at hcs_act
  have hmono : ∑ q ∈ activeCells,
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 ≤
      ∑ q ∈ Finset.range (2 ^ M),
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hbox_le : (U.card : ℝ) ^ 2 ≤ (activeCells.card : ℝ) *
      ∑ q ∈ Finset.range (2 ^ M),
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 :=
    hcs_act.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _))
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hact_le_M : (activeCells.card : ℝ) ≤ (2 : ℝ) ^ M := by
    have hc : activeCells.card ≤ (Finset.range (2 ^ M)).card := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact_mod_cast hc
  have hfull : (U.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ M *
      ∑ q ∈ Finset.range (2 ^ M),
        (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 :=
    hbox_le.trans (mul_le_mul_of_nonneg_right hact_le_M (Finset.sum_nonneg fun _ _ => by positivity))
  rw [← renyi2_wordShortcutOut_eq_dyadic_cell_sum K M A U hU] at hfull
  exact ⟨hbox_le, (div_le_iff₀' h2M_pos).mpr hfull⟩

/-! ## 3. General `mod 2^M` Tube Fibre AP Reduction (`#437`, `0` Premises) -/

/-- **General `mod 2^M` Tube Fibre Short-Window AP Cap (`0` Premises, `Track 61C`, `#437`):**
For every tube strip `U` of width `W_strip ≥ 0` and fixed `1`-count `A`, every residue fibre
`{u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2^M)) = x}` decomposes into at most
`((3^A + 3^W_strip * K + 1) / 2^M + 1)` exact integer fibres, each bounded by `#436`'s
`3^(W_strip - a_base) * K + 1` short-window AP cap. -/
theorem general_mod_two_pow_tube_fibre_ap_cap (a_base W_strip : ℝ) (hW_nn : 0 ≤ W_strip)
    (K M A : ℕ) (x : ZMod (2 ^ M)) :
    let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
      (fun u => onesTotal K (extendWord K u) = A)
    ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ≤
      (((3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1) / (2 : ℝ) ^ M + 1) *
        ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) := by
  intro U
  have hcap := exact_wordShortcutOut_tube_fibre_linear_cap a_base W_strip hW_nn K A
  dsimp only at hcap
  let B_top : ℝ := ((3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1) / (2 : ℝ) ^ M
  let R_top : ℕ := Nat.floor B_top
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hB_nn : 0 ≤ B_top := by positivity
  have hsub : U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x) ⊆
      (Finset.range (R_top + 1)).biUnion (fun r =>
        U.filter (fun u => wordShortcutOut K (extendWord K u) = 2 ^ M * r + x.val)) := by
    intro u hu
    have hm := Finset.mem_filter.mp hu
    have huU := hm.1
    have hmod_eq : (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x := hm.2
    let r := wordShortcutOut K (extendWord K u) / 2 ^ M
    have hrem : wordShortcutOut K (extendWord K u) % 2 ^ M = x.val := by
      have hv := congrArg ZMod.val hmod_eq
      rwa [ZMod.val_natCast] at hv
    have heq_y : wordShortcutOut K (extendWord K u) = 2 ^ M * r + x.val := by
      rw [← hrem]; exact (Nat.div_add_mod _ (2 ^ M)).symm
    have hlt_top := (hcap.1 u huU).2
    have hr_le : (r : ℝ) < B_top := by
      have hdiv_le : (r : ℝ) * (2 : ℝ) ^ M ≤ (wordShortcutOut K (extendWord K u) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (wordShortcutOut K (extendWord K u)) (2 ^ M)
      rw [lt_div_iff₀ h2M_pos]
      linarith only [hdiv_le, hlt_top]
    have hr_lt_fl : r < R_top + 1 := by
      have hlt_R : (r : ℝ) < (R_top : ℝ) + 1 := hr_le.trans (Nat.lt_floor_add_one B_top)
      exact_mod_cast hlt_R
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt_fl,
      Finset.mem_filter.mpr ⟨huU, heq_y⟩⟩
  have hcard_le : (U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card ≤
      ∑ r ∈ Finset.range (R_top + 1),
        (U.filter (fun u => wordShortcutOut K (extendWord K u) = 2 ^ M * r + x.val)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_R :
      ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ≤
        ∑ r ∈ Finset.range (R_top + 1),
          ((U.filter (fun u => wordShortcutOut K (extendWord K u) = 2 ^ M * r + x.val)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hterm_bd : ∀ r ∈ Finset.range (R_top + 1),
      ((U.filter (fun u => wordShortcutOut K (extendWord K u) = 2 ^ M * r + x.val)).card : ℝ) ≤
        (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1 := fun r _ => hcap.2.1 (2 ^ M * r + x.val)
  have hR_le : (R_top : ℝ) + 1 ≤ B_top + 1 := by
    have := Nat.floor_le hB_nn
    linarith
  have hK_fac_nn : 0 ≤ (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1 := by positivity
  calc ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)
      ≤ ∑ _r ∈ Finset.range (R_top + 1), ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) :=
          hsum_R.trans (Finset.sum_le_sum hterm_bd)
    _ = ((R_top : ℝ) + 1) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (B_top + 1) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hR_le hK_fac_nn

/-- **Principal Declaration `#437` (`Track 61C`: OpenAI Family 148 Dyadic Cell Equivalence,
Rényi-`2` Grid-Cell Collision Identity, & Short-Window AP Reduction):** -/
theorem openai_family148_dyadic_cell_renyi2_and_short_window_ap_reduction :
    (∀ K M : ℕ, Function.Injective (fun u : Fin K → Bool =>
      zeroPadLiftVal K M (onesTotal K (extendWord K u)) (extendWord K u))) ∧
    (∀ K M A : ℕ, ∀ w₁ w₂ : ℕ → Bool,
      onesTotal K w₁ = A → onesTotal K w₂ = A →
      (((wordShortcutOut K w₁ : ZMod (2 ^ M)) = (wordShortcutOut K w₂ : ZMod (2 ^ M))) ↔
        (zeroPadLiftVal K M A w₁ / 2 ^ K = zeroPadLiftVal K M A w₂ / 2 ^ K))) ∧
    (∀ K M A : ℕ, ∀ U : Finset (Fin K → Bool),
      (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      (∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 =
        ∑ q ∈ Finset.range (2 ^ M),
          (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2) ∧
      ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤
        ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2)) ∧
    (∀ (a_base W_strip : ℝ), 0 ≤ W_strip → ∀ (K M A : ℕ) (x : ZMod (2 ^ M)),
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
        (fun u => onesTotal K (extendWord K u) = A)
      ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ≤
        (((3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1) / (2 : ℝ) ^ M + 1) *
          ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1)) :=
  ⟨zeroPadLiftVal_inj_on_words,
   dyadic_cell_iff_wordShortcutOut_mod,
   fun K M A U hU =>
     ⟨renyi2_wordShortcutOut_eq_dyadic_cell_sum K M A U hU,
      (dyadic_grid_box_counting_renyi2_floor K M A U hU).2⟩,
   general_mod_two_pow_tube_fibre_ap_cap⟩

end CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

-- APAF Bioinformatics | OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore.lean | Approved | 2026-12-16
