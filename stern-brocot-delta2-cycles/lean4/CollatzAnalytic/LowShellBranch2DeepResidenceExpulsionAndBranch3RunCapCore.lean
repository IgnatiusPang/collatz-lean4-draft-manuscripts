/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore

/-!
# Low-Shell Branch-2 Cyclic Deep-Run Bridge & Branch-3 Iterated Run Cap (`Track 76D`, `#516`)

Bridges `#512`'s Branch-2 two-way closure directly to contiguous `[X₀, 35 * X₀]` cyclic band
runs and upgrades Branch 3's monochromatic homothety into iterated double-exponential run and
`max(2^{L_*}, 3^{K_*})` lattice fibre caps:

1. **Cyclic-Cut Deep-Band Run Extraction (`0` Premises):**
   `cyclic_cut_deep_band_run_extraction`: on any cyclic partition `S_band ⊔ S_esc = Fin E` with
   `m ≥ 1`, at least `|S_band| - (m - 1) * |S_esc|` positions start an `m`-step contiguous cyclic
   `S_band`-run, forcing a non-empty `m`-step run whenever `|S_esc| ≥ 1` and
   `|S_esc| * (m - 1) < |S_band|`.
2. **Branch-2 Deep-Run Extraction & Sub-Linear Contradiction (`0` Premises):**
   `low_shell_branch2_deep_run_or_pinsker_dichotomy`: inside `#512`'s dense flat low-shell
   branch, extracts linear `Ω(P)` Pinsker KL collapse, OR `S_esc = ∅`, OR `Ω(P)` contiguous
   `(k₀ + 128)`-step `S_band`-run starts plus a contiguous cyclic band run of length at least
   `2 * (k₀ + 128)`.
3. **Branch-3 Iterated Monochromatic Run Cap (`0` Premises):**
   `monochromatic_iterated_run_double_exponential_cap`: for any `r`-step monochromatic chain in
   `[X₀, 2 * X₀)` with `x₀ ≠ x₁`, proves `2^{(r - 1) L_*} * (x_r - x_{r-1}) = 3^{(r - 1) K_*} * (x₁ - x₀)`
   and deduces `2^{(r - 1) L_*} < X₀` and `3^{(r - 1) K_*} < X₀` via coprimality.
4. **Branch-3 Sharpened `max(2^{L_*}, 3^{K_*})` Lattice Fibre Cap (`0` Premises):**
   `monochromatic_large_valley_max_lattice_fibre_cap`: proves
   `(|S| - 1) * max (2^{L_*}) (3^{K_*}) < X₀` on every monochromatic return fibre `S ⊆ [X₀, 2 * X₀)`.
-/

namespace CollatzAnalytic.LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore
open CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore
open CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore
open CollatzAnalytic.LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore

/-! ## 1. Cyclic-Cut Deep-Band Run Extraction & Branch-2 Closure (`0` Premises) -/

/-- Cyclic right shift by `j` modulo `E` on `Fin E`. -/
def cyclicShiftRight (E : ℕ) (hE : 1 ≤ E) (j : ℕ) (e : Fin E) : Fin E :=
  ⟨(e.1 + j) % E, Nat.mod_lt _ hE⟩

private lemma cyclicShiftRight_one_inj (E : ℕ) (hE : 1 ≤ E) :
    Function.Injective (cyclicShiftRight E hE 1) := by
  intro a b heq
  have hv := congrArg Fin.val heq
  dsimp only [cyclicShiftRight] at hv
  apply Fin.ext
  by_cases ha : a.1 + 1 < E <;> by_cases hb : b.1 + 1 < E
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    omega
  · have hbE : b.1 + 1 = E := by omega
    rw [Nat.mod_eq_of_lt ha, hbE, Nat.mod_self] at hv
    omega
  · have haE : a.1 + 1 = E := by omega
    rw [haE, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv
    omega
  · have haE : a.1 + 1 = E := by omega
    have hbE : b.1 + 1 = E := by omega
    omega

private lemma cyclicShiftRight_succ (E : ℕ) (hE : 1 ≤ E) (j : ℕ) (e : Fin E) :
    cyclicShiftRight E hE (j + 1) e = cyclicShiftRight E hE 1 (cyclicShiftRight E hE j e) := by
  apply Fin.ext
  dsimp only [cyclicShiftRight]
  rw [Nat.add_mod ((e.1 + j) % E) 1 E, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma cyclicShiftRight_inj (E : ℕ) (hE : 1 ≤ E) :
    ∀ j : ℕ, Function.Injective (cyclicShiftRight E hE j)
  | 0 => by
      intro a b heq
      apply Fin.ext
      have hv := congrArg Fin.val heq
      dsimp only [cyclicShiftRight] at hv
      rwa [add_zero, Nat.mod_eq_of_lt a.isLt, add_zero, Nat.mod_eq_of_lt b.isLt] at hv
  | j + 1 => by
      have hcomp : cyclicShiftRight E hE (j + 1) =
          fun e => cyclicShiftRight E hE 1 (cyclicShiftRight E hE j e) :=
        funext (cyclicShiftRight_succ E hE j)
      rw [hcomp]
      exact (cyclicShiftRight_one_inj E hE).comp (cyclicShiftRight_inj E hE j)

/-- **Cyclic-Cut Deep-Band Run Extraction (`0` Premises, `#516`):**
On `Fin E` (`1 ≤ E`) with `S_esc := Finset.univ \ S_band` and `m ≥ 1`, at least
`|S_band| - (m - 1) * |S_esc|` elements of `S_band` start an `m`-step contiguous cyclic
`S_band`-run, guaranteeing a non-empty `m`-step run whenever `|S_esc| * (m - 1) < |S_band|`. -/
theorem cyclic_cut_deep_band_run_extraction {E m : ℕ} (hE : 1 ≤ E) (_hm : 1 ≤ m)
    (S_band : Finset (Fin E)) :
    let S_esc := Finset.univ \ S_band
    let I_deep := S_band.filter (fun e => ∀ j < m, cyclicShiftRight E hE j e ∈ S_band)
    S_band.card ≤ I_deep.card + (m - 1) * S_esc.card ∧
      (S_esc.card * (m - 1) < S_band.card → I_deep.Nonempty) := by
  intro S_esc I_deep
  have hI_sub : I_deep ⊆ S_band := Finset.filter_subset _ _
  have hsplit : S_band.card = (S_band \ I_deep).card + I_deep.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hI_sub]
  have hcov : S_band \ I_deep ⊆
      (Finset.Ico 1 m).biUnion (fun j =>
        Finset.univ.filter (fun e : Fin E => cyclicShiftRight E hE j e ∈ S_esc)) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have heB : e ∈ S_band := he.1
    have heNot : ¬ (∀ j < m, cyclicShiftRight E hE j e ∈ S_band) := fun hall =>
      he.2 (Finset.mem_filter.mpr ⟨heB, hall⟩)
    push Not at heNot
    rcases heNot with ⟨j, hjm, hj_not⟩
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      have he0 : cyclicShiftRight E hE 0 e = e := by
        apply Fin.ext
        dsimp only [cyclicShiftRight]
        rw [add_zero, Nat.mod_eq_of_lt e.isLt]
      rw [he0] at hj_not
      exact hj_not heB
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_pos, hjm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩⟩⟩
  have hbad_le : (S_band \ I_deep).card ≤ (m - 1) * S_esc.card := calc
    (S_band \ I_deep).card
        ≤ ((Finset.Ico 1 m).biUnion (fun j =>
            Finset.univ.filter (fun e : Fin E => cyclicShiftRight E hE j e ∈ S_esc))).card :=
          Finset.card_le_card hcov
    _ ≤ ∑ j ∈ Finset.Ico 1 m,
          (Finset.univ.filter (fun e : Fin E => cyclicShiftRight E hE j e ∈ S_esc)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Ico 1 m, S_esc.card := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.card_le_card_of_injOn (cyclicShiftRight E hE j)
            (fun e he => (Finset.mem_filter.mp he).2)
            fun a _ b _ heq => cyclicShiftRight_inj E hE j heq
    _ = (m - 1) * S_esc.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico 1 m]
  have hcard_bd : S_band.card ≤ I_deep.card + (m - 1) * S_esc.card := by omega
  refine ⟨hcard_bd, fun hlt => ?_⟩
  rw [← Finset.card_pos]
  nlinarith

/-- **Branch-2 Deep-Run Extraction & Contradiction Dichotomy (`0` Premises, `#516`):**
Inside `#512`'s dense flat low-shell branch, either linear `Ω(P)` Pinsker KL collapse fires, OR
`S_esc = ∅` (all `E` excursions stay in the band), OR `1 ≤ S_esc.card` AND at least
`(c_h / (2 * log₂(35 / 2))) * P` positions start contiguous `(k₀ + 128)`-step cyclic
`S_band`-runs AND there exists a contiguous cyclic `S_band`-run of length `2 * (k₀ + 128)`.
Moreover, any sub-linear deep-run cap `|(I_deep (k₀ + 128))| ≤ C_res * P ^ θ` (`θ < 1`)
forces an explicit period cap `P < P₀`. -/
theorem low_shell_branch2_deep_run_or_pinsker_dichotomy
    {E P k₀ : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P) (hk₀ : 1 ≤ k₀)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    (hh_ret : ∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2)
    {c_h : ℝ} (hch : 0 < c_h)
    (hE_dense : (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (P : ℝ) ≤ (E : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
    let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
    let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
    let I_deep := S_band.filter (fun e => ∀ j < k₀ + 128, cyclicShiftRight E hE j e ∈ S_band)
    let I_long := S_band.filter (fun e => ∀ j < 2 * (k₀ + 128), cyclicShiftRight E hE j e ∈ S_band)
    (((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
    S_esc = ∅ ∨
    (1 ≤ S_esc.card ∧
      (c_h / (2 * log35_2)) * (P : ℝ) ≤ (I_deep.card : ℝ) ∧
      I_long.Nonempty ∧
      (∀ {C_res θ : ℝ}, 0 < C_res → θ < 1 →
        (I_deep.card : ℝ) ≤ C_res * (P : ℝ) ^ θ →
        (P : ℝ) ≤ (C_res / (c_h / (2 * log35_2))) ^ (1 / (1 - θ)))) := by
  intro p₀ log35_2 S_esc S_band I_deep I_long
  rcases low_shell_branch2_complete_two_way_closure hE hP hk₀ L K hL hL_sum hK h hh_nn hh_skew hh_ret hch hE_dense with
    hkl | ⟨hsparse, hdeep_lb⟩
  · exact Or.inl hkl
  · by_cases hS_empty : S_esc = ∅
    · exact Or.inr (Or.inl hS_empty)
    · right; right
      have hS_ne : S_esc.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hS1 : 1 ≤ S_esc.card := hS_ne.card_pos
      have hsdiff_eq : Finset.univ \ S_band = S_esc := by
        ext e
        simp only [S_esc, S_band, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_le]
      have hcyc1 := cyclic_cut_deep_band_run_extraction hE (by omega : 1 ≤ k₀ + 128) S_band
      dsimp only at hcyc1
      rw [hsdiff_eq] at hcyc1
      have hI_card : (S_band.card : ℝ) - (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤
          (I_deep.card : ℝ) := by
        have hnat : (S_band.card : ℝ) ≤ (I_deep.card : ℝ) + ((k₀ + 128 - 1 : ℕ) : ℝ) * (S_esc.card : ℝ) := by
          exact_mod_cast hcyc1.1
        have hm1 : ((k₀ + 128 - 1 : ℕ) : ℝ) ≤ ((k₀ + 128 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le (k₀ + 128) 1)
        have hm_mul : ((k₀ + 128 - 1 : ℕ) : ℝ) * (S_esc.card : ℝ) ≤
            (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _)
        linarith
      have hI_lb : (c_h / (2 * log35_2)) * (P : ℝ) ≤ (I_deep.card : ℝ) := hdeep_lb.trans hI_card
      have hcyc2 := cyclic_cut_deep_band_run_extraction hE (by omega : 1 ≤ 2 * (k₀ + 128)) S_band
      dsimp only at hcyc2
      rw [hsdiff_eq] at hcyc2
      have hlt_long : S_esc.card * (2 * (k₀ + 128) - 1) < S_band.card := by
        have hsp_nat : 2 * S_esc.card * (k₀ + 128) ≤ S_band.card := by exact_mod_cast hsparse
        have hpos_mul : S_esc.card * (2 * (k₀ + 128) - 1) < 2 * S_esc.card * (k₀ + 128) := by
          have h1 : S_esc.card * (2 * (k₀ + 128) - 1) + S_esc.card = 2 * S_esc.card * (k₀ + 128) := by
            have hge1 : 1 ≤ 2 * (k₀ + 128) := by omega
            calc S_esc.card * (2 * (k₀ + 128) - 1) + S_esc.card
                = S_esc.card * ((2 * (k₀ + 128) - 1) + 1) := by ring
              _ = S_esc.card * (2 * (k₀ + 128)) := by rw [Nat.sub_add_cancel hge1]
              _ = 2 * S_esc.card * (k₀ + 128) := by ring
          omega
        exact lt_of_lt_of_le hpos_mul hsp_nat
      have hlong_ne : I_long.Nonempty := hcyc2.2 hlt_long
      refine ⟨hS1, hI_lb, hlong_ne, ?_⟩
      intro C_res θ hCres hθ hcap
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog35_pos : 0 < log35_2 := div_pos (Real.log_pos (by norm_num)) hl2_pos
      have hc_pos : 0 < c_h / (2 * log35_2) := by positivity
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
      have hcomb : (c_h / (2 * log35_2)) * (P : ℝ) ≤ C_res * (P : ℝ) ^ θ := hI_lb.trans hcap
      have hpow_le : (P : ℝ) ^ (1 - θ) ≤ C_res / (c_h / (2 * log35_2)) := by
        rw [Real.rpow_sub hP_pos, Real.rpow_one]
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hP_pos θ) hc_pos]
        linarith
      have h1t_pos : 0 < 1 - θ := sub_pos.mpr hθ
      calc (P : ℝ) = ((P : ℝ) ^ (1 - θ)) ^ (1 / (1 - θ)) := by
            rw [← Real.rpow_mul hP_pos.le, mul_one_div_cancel h1t_pos.ne', Real.rpow_one]
        _ ≤ (C_res / (c_h / (2 * log35_2))) ^ (1 / (1 - θ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hP_pos.le _) hpow_le (by positivity)

/-! ## 2. Branch-3 Iterated Monochromatic Run Cap & `max(2^{L_*}, 3^{K_*})` Fibre Cap (`0` Premises) -/

lemma monochromatic_iterated_homothety_step
    {L_star K_star C : ℕ} (x : ℕ → ℕ)
    (hstep : ∀ j, 2 ^ L_star * x (j + 1) = 3 ^ K_star * x j + C) :
    ∀ j : ℕ, (2 : ℤ) ^ (j * L_star) * ((x (j + 1) : ℤ) - (x j : ℤ)) =
      (3 : ℤ) ^ (j * K_star) * ((x 1 : ℤ) - (x 0 : ℤ))
  | 0 => by simp
  | j + 1 => by
      have ih := monochromatic_iterated_homothety_step x hstep j
      have hs1 : (2 : ℤ) ^ L_star * (x (j + 2) : ℤ) = (3 : ℤ) ^ K_star * (x (j + 1) : ℤ) + (C : ℤ) := by
        exact_mod_cast hstep (j + 1)
      have hs0 : (2 : ℤ) ^ L_star * (x (j + 1) : ℤ) = (3 : ℤ) ^ K_star * (x j : ℤ) + (C : ℤ) := by
        exact_mod_cast hstep j
      have hone : (2 : ℤ) ^ L_star * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ)) =
          (3 : ℤ) ^ K_star * ((x (j + 1) : ℤ) - (x j : ℤ)) := by
        linarith
      calc (2 : ℤ) ^ ((j + 1) * L_star) * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ))
          = (2 : ℤ) ^ (j * L_star) * ((2 : ℤ) ^ L_star * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ))) := by
              rw [add_mul, one_mul, pow_add]; ring
        _ = (2 : ℤ) ^ (j * L_star) * ((3 : ℤ) ^ K_star * ((x (j + 1) : ℤ) - (x j : ℤ))) := by
              rw [hone]
        _ = (3 : ℤ) ^ K_star * ((2 : ℤ) ^ (j * L_star) * ((x (j + 1) : ℤ) - (x j : ℤ))) := by ring
        _ = (3 : ℤ) ^ K_star * ((3 : ℤ) ^ (j * K_star) * ((x 1 : ℤ) - (x 0 : ℤ))) := by rw [ih]
        _ = (3 : ℤ) ^ ((j + 1) * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
              rw [add_mul, one_mul, pow_add]; ring

/-- **Branch-3 Iterated Monochromatic Run Double-Exponential Cap (`0` Premises, `#516`):**
Any `r`-step monochromatic chain (`r ≥ 1`, `x₀ ≠ x₁`) staying inside `[X₀, 2 * X₀)` obeys
`2^{(r - 1) * L_*} * (x_r - x_{r-1}) = 3^{(r - 1) * K_*} * (x₁ - x₀)`, forcing
`2^{(r - 1) * L_*} < X₀ ∧ 3^{(r - 1) * K_*} < X₀`. -/
theorem monochromatic_iterated_run_double_exponential_cap
    {X₀ L_star K_star C r : ℕ} (_hX₀ : 1 ≤ X₀) (hr : 1 ≤ r) (x : ℕ → ℕ)
    (hx_band : ∀ j ≤ r, X₀ ≤ x j ∧ x j < 2 * X₀)
    (hstep : ∀ j < r, 2 ^ L_star * x (j + 1) = 3 ^ K_star * x j + C)
    (hne : x 0 ≠ x 1) :
    (2 : ℤ) ^ ((r - 1) * L_star) * ((x r : ℤ) - (x (r - 1) : ℤ)) =
      (3 : ℤ) ^ ((r - 1) * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) ∧
    2 ^ ((r - 1) * L_star) < X₀ ∧
    3 ^ ((r - 1) * K_star) < X₀ := by
  let y : ℕ → ℕ := fun j => if j ≤ r then x j else 0
  have hrec : ∀ j : ℕ, j ≤ r - 1 →
      (2 : ℤ) ^ (j * L_star) * ((x (j + 1) : ℤ) - (x j : ℤ)) =
        (3 : ℤ) ^ (j * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have ih' := ih (by omega)
        have hs1 : (2 : ℤ) ^ L_star * (x (j + 2) : ℤ) = (3 : ℤ) ^ K_star * (x (j + 1) : ℤ) + (C : ℤ) := by
          exact_mod_cast hstep (j + 1) (by omega)
        have hs0 : (2 : ℤ) ^ L_star * (x (j + 1) : ℤ) = (3 : ℤ) ^ K_star * (x j : ℤ) + (C : ℤ) := by
          exact_mod_cast hstep j (by omega)
        have hone : (2 : ℤ) ^ L_star * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ)) =
            (3 : ℤ) ^ K_star * ((x (j + 1) : ℤ) - (x j : ℤ)) := by linarith
        calc (2 : ℤ) ^ ((j + 1) * L_star) * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ))
            = (2 : ℤ) ^ (j * L_star) * ((2 : ℤ) ^ L_star * ((x (j + 2) : ℤ) - (x (j + 1) : ℤ))) := by
                rw [add_mul, one_mul, pow_add]; ring
          _ = (2 : ℤ) ^ (j * L_star) * ((3 : ℤ) ^ K_star * ((x (j + 1) : ℤ) - (x j : ℤ))) := by rw [hone]
          _ = (3 : ℤ) ^ K_star * ((2 : ℤ) ^ (j * L_star) * ((x (j + 1) : ℤ) - (x j : ℤ))) := by ring
          _ = (3 : ℤ) ^ K_star * ((3 : ℤ) ^ (j * K_star) * ((x 1 : ℤ) - (x 0 : ℤ))) := by rw [ih']
          _ = (3 : ℤ) ^ ((j + 1) * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
                rw [add_mul, one_mul, pow_add]; ring
  have hid := hrec (r - 1) (le_refl _)
  rw [Nat.sub_add_cancel hr] at hid
  have hcop : Nat.Coprime (2 ^ ((r - 1) * L_star)) (3 ^ ((r - 1) * K_star)) :=
    Nat.Coprime.pow ((r - 1) * L_star) ((r - 1) * K_star) (by decide : Nat.Coprime 2 3)
  have hcopZ : IsCoprime ((2 : ℤ) ^ ((r - 1) * L_star)) ((3 : ℤ) ^ ((r - 1) * K_star)) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hd2_prod : (2 : ℤ) ^ ((r - 1) * L_star) ∣
      (3 : ℤ) ^ ((r - 1) * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) := ⟨(x r : ℤ) - (x (r - 1) : ℤ), hid.symm⟩
  have hd2 : (2 : ℤ) ^ ((r - 1) * L_star) ∣ ((x 1 : ℤ) - (x 0 : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_left hd2_prod
  have hd3_prod : (3 : ℤ) ^ ((r - 1) * K_star) ∣
      (2 : ℤ) ^ ((r - 1) * L_star) * ((x r : ℤ) - (x (r - 1) : ℤ)) := ⟨(x 1 : ℤ) - (x 0 : ℤ), hid⟩
  have hd3 : (3 : ℤ) ^ ((r - 1) * K_star) ∣ ((x r : ℤ) - (x (r - 1) : ℤ)) :=
    hcopZ.symm.dvd_of_dvd_mul_left hd3_prod
  have hd0_ne : ((x 1 : ℤ) - (x 0 : ℤ)) ≠ 0 := by omega
  have hdr_ne : ((x r : ℤ) - (x (r - 1) : ℤ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    have h3ne : (3 : ℤ) ^ ((r - 1) * K_star) ≠ 0 := pow_ne_zero _ (by decide)
    exact hd0_ne ((mul_eq_zero.mp hid.symm).resolve_left h3ne)
  have hd2_nat : 2 ^ ((r - 1) * L_star) ∣ ((x 1 : ℤ) - (x 0 : ℤ)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd2
    simpa [Int.natAbs_pow] using this
  have hd3_nat : 3 ^ ((r - 1) * K_star) ∣ ((x r : ℤ) - (x (r - 1) : ℤ)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd3
    simpa [Int.natAbs_pow] using this
  have hx0 := hx_band 0 (by omega)
  have hx1 := hx_band 1 hr
  have hxr := hx_band r (le_refl r)
  have hxr1 := hx_band (r - 1) (by omega)
  have hna1_pos : 0 < ((x 1 : ℤ) - (x 0 : ℤ)).natAbs := Int.natAbs_pos.mpr hd0_ne
  have hna1_lt : ((x 1 : ℤ) - (x 0 : ℤ)).natAbs < X₀ := by omega
  have hnar_pos : 0 < ((x r : ℤ) - (x (r - 1) : ℤ)).natAbs := Int.natAbs_pos.mpr hdr_ne
  have hnar_lt : ((x r : ℤ) - (x (r - 1) : ℤ)).natAbs < X₀ := by omega
  have h2lt : 2 ^ ((r - 1) * L_star) < X₀ := (Nat.le_of_dvd hna1_pos hd2_nat).trans_lt hna1_lt
  have h3lt : 3 ^ ((r - 1) * K_star) < X₀ := (Nat.le_of_dvd hnar_pos hd3_nat).trans_lt hnar_lt
  exact ⟨hid, h2lt, h3lt⟩

private lemma interval_lattice_card_cap {X₀ d : ℕ} (hX₀ : 1 ≤ X₀) (hd : 1 ≤ d)
    (T : Finset ℕ) (hT_band : ∀ z ∈ T, X₀ ≤ z ∧ z < 2 * X₀)
    (hdvd : ∀ z ∈ T, ∀ w ∈ T, (d : ℤ) ∣ ((z : ℤ) - (w : ℤ))) :
    (T.card - 1) * d < X₀ := by
  by_cases hT1 : T.card ≤ 1
  · have : T.card - 1 = 0 := by omega
    rw [this, zero_mul]
    omega
  · have hmaps : Set.MapsTo (fun z => (z - X₀) / d) (T : Set ℕ)
        ((Finset.range ((X₀ - 1) / d + 1) : Finset ℕ) : Set ℕ) := fun z hz => by
      have hz_b := hT_band z hz
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      have hdiv_le : (z - X₀) / d ≤ (X₀ - 1) / d := Nat.div_le_div_right (by omega)
      omega
    have hinj : Set.InjOn (fun z => (z - X₀) / d) (T : Set ℕ) := fun z hz w hw heq => by
      have hzb := hT_band z hz
      have hwb := hT_band w hw
      have hzq : (z - X₀) / d * d + (z - X₀) % d = z - X₀ := Nat.div_add_mod' (z - X₀) d
      have hwq : (w - X₀) / d * d + (w - X₀) % d = w - X₀ := Nat.div_add_mod' (w - X₀) d
      have hz_r : (z - X₀) % d < d := Nat.mod_lt _ hd
      have hw_r : (w - X₀) % d < d := Nat.mod_lt _ hd
      have hd_abs : (d : ℤ) ∣ ((z : ℤ) - (w : ℤ)) := hdvd z hz w hw
      have hna : d ∣ ((z : ℤ) - (w : ℤ)).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hd_abs
        simpa using this
      have hlt_d : ((z : ℤ) - (w : ℤ)).natAbs < d := by
        have heq' : (z - X₀) / d = (w - X₀) / d := heq
        have hmul_eq : (z - X₀) / d * d = (w - X₀) / d * d := congrArg (· * d) heq'
        omega
      have hna0 : ((z : ℤ) - (w : ℤ)).natAbs = 0 := by
        by_contra hnz
        have hpos : 0 < ((z : ℤ) - (w : ℤ)).natAbs := Nat.pos_of_ne_zero hnz
        have hle := Nat.le_of_dvd hpos hna
        omega
      omega
    have hcard_le : T.card ≤ (X₀ - 1) / d + 1 :=
      (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range _)
    have hmul_le : (T.card - 1) * d ≤ (X₀ - 1) / d * d :=
      Nat.mul_le_mul_right d (by omega)
    have hdm : (X₀ - 1) / d * d ≤ X₀ - 1 := Nat.div_mul_le_self (X₀ - 1) d
    omega

/-- **Branch-3 Sharpened `max(2^{L_*}, 3^{K_*})` Lattice Fibre Cap (`0` Premises, `#516`):**
Every monochromatic return fibre `S ⊆ [X₀, 2 * X₀)` satisfies `(S.card - 1) * max(2^{L_*}, 3^{K_*}) < X₀`. -/
theorem monochromatic_large_valley_max_lattice_fibre_cap
    {X₀ L_star K_star C : ℕ} (hX₀ : 1 ≤ X₀) (S : Finset ℕ)
    (hS_band : ∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀)
    (f : ℕ → ℕ) (hf_band : ∀ x ∈ S, X₀ ≤ f x ∧ f x < 2 * X₀)
    (hstep : ∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) :
    (S.card - 1) * max (2 ^ L_star) (3 ^ K_star) < X₀ := by
  have hcop : Nat.Coprime (2 ^ L_star) (3 ^ K_star) :=
    Nat.Coprime.pow L_star K_star (by decide : Nat.Coprime 2 3)
  have hcopZ : IsCoprime ((2 : ℤ) ^ L_star) ((3 : ℤ) ^ K_star) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd_diff : ∀ x ∈ S, ∀ y ∈ S,
      (2 : ℤ) ^ L_star * ((f x : ℤ) - (f y : ℤ)) =
        (3 : ℤ) ^ K_star * ((x : ℤ) - (y : ℤ)) := fun x hx y hy => by
    have hsx : (2 : ℤ) ^ L_star * (f x : ℤ) = (3 : ℤ) ^ K_star * (x : ℤ) + (C : ℤ) := by
      exact_mod_cast hstep x hx
    have hsy : (2 : ℤ) ^ L_star * (f y : ℤ) = (3 : ℤ) ^ K_star * (y : ℤ) + (C : ℤ) := by
      exact_mod_cast hstep y hy
    linarith
  have hd2_cap : (S.card - 1) * 2 ^ L_star < X₀ :=
    interval_lattice_card_cap hX₀ (Nat.one_le_pow L_star 2 (by decide)) S hS_band fun x hx y hy => by
      have hid := hdvd_diff x hx y hy
      have hd_prod : (2 : ℤ) ^ L_star ∣ (3 : ℤ) ^ K_star * ((x : ℤ) - (y : ℤ)) :=
        ⟨(f x : ℤ) - (f y : ℤ), hid.symm⟩
      exact_mod_cast hcopZ.dvd_of_dvd_mul_left hd_prod
  have hfinj : Set.InjOn f (S : Set ℕ) := fun x hx y hy hfeq => by
    have hsx := hstep x hx
    have hsy := hstep y hy
    rw [hfeq] at hsx
    have h3pos : 0 < 3 ^ K_star := pow_pos (by decide) K_star
    have h3eq : 3 ^ K_star * x = 3 ^ K_star * y := by omega
    exact Nat.mul_left_cancel h3pos h3eq
  have hd3_cap : (S.card - 1) * 3 ^ K_star < X₀ := by
    have hcard_img : (S.image f).card = S.card := Finset.card_image_of_injOn hfinj
    have himg := interval_lattice_card_cap hX₀ (Nat.one_le_pow K_star 3 (by decide)) (S.image f)
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hf_band x hx)
      fun z hz w hw => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        have hid := hdvd_diff x hx y hy
        have hd_prod : (3 : ℤ) ^ K_star ∣ (2 : ℤ) ^ L_star * ((f x : ℤ) - (f y : ℤ)) :=
          ⟨(x : ℤ) - (y : ℤ), hid⟩
        exact_mod_cast hcopZ.symm.dvd_of_dvd_mul_left hd_prod
    rwa [hcard_img] at himg
  rcases le_total (2 ^ L_star) (3 ^ K_star) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-! ## 3. Principal Declaration `#516` (`Track 76D`) -/

/-- **Principal Declaration `#516` (`Track 76D`: Branch-2 Deep-Run Bridge & Branch-3 Iterated Run Cap):**
1. Extracts `Ω(P)` contiguous cyclic `(k₀ + 128)`-step `S_band`-run starts plus a contiguous
   cyclic run of length `≥ 2 * (k₀ + 128)` inside `#512`'s Branch 2 (or `S_esc = ∅` or Pinsker KL).
2. Upgrades `#512`'s Branch-3 homothety to `2^{(r-1) L_*} < X₀ ∧ 3^{(r-1) K_*} < X₀` for any `r`-step
   monochromatic chain and `(|S| - 1) * max(2^{L_*}, 3^{K_*}) < X₀` for monochromatic return fibres. -/
theorem low_shell_branch2_deep_residence_expulsion_and_branch3_run_cap :
    (∀ {E P k₀ : ℕ} (hE : 1 ≤ E), 1 ≤ P → 1 ≤ k₀ →
      ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E, h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      (∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) →
      ∀ {c_h : ℝ}, 0 < c_h →
      (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (P : ℝ) ≤ (E : ℝ) →
      let p₀ := Real.log 2 / Real.log 3
      let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
      let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
      let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
      let I_deep := S_band.filter (fun e => ∀ j < k₀ + 128, cyclicShiftRight E hE j e ∈ S_band)
      let I_long := S_band.filter (fun e => ∀ j < 2 * (k₀ + 128), cyclicShiftRight E hE j e ∈ S_band)
      (((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      S_esc = ∅ ∨
      (1 ≤ S_esc.card ∧
        (c_h / (2 * log35_2)) * (P : ℝ) ≤ (I_deep.card : ℝ) ∧
        I_long.Nonempty ∧
        (∀ {C_res θ : ℝ}, 0 < C_res → θ < 1 →
          (I_deep.card : ℝ) ≤ C_res * (P : ℝ) ^ θ →
          (P : ℝ) ≤ (C_res / (c_h / (2 * log35_2))) ^ (1 / (1 - θ))))) ∧
    (∀ {X₀ L_star K_star C r : ℕ}, 1 ≤ X₀ → 1 ≤ r → ∀ (x : ℕ → ℕ),
      (∀ j ≤ r, X₀ ≤ x j ∧ x j < 2 * X₀) →
      (∀ j < r, 2 ^ L_star * x (j + 1) = 3 ^ K_star * x j + C) →
      x 0 ≠ x 1 →
      (2 : ℤ) ^ ((r - 1) * L_star) * ((x r : ℤ) - (x (r - 1) : ℤ)) =
        (3 : ℤ) ^ ((r - 1) * K_star) * ((x 1 : ℤ) - (x 0 : ℤ)) ∧
      2 ^ ((r - 1) * L_star) < X₀ ∧ 3 ^ ((r - 1) * K_star) < X₀) ∧
    (∀ {X₀ L_star K_star C : ℕ}, 1 ≤ X₀ → ∀ (S : Finset ℕ),
      (∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀) →
      ∀ (f : ℕ → ℕ), (∀ x ∈ S, X₀ ≤ f x ∧ f x < 2 * X₀) →
      (∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) →
      (S.card - 1) * max (2 ^ L_star) (3 ^ K_star) < X₀) :=
  ⟨fun hE hP hk₀ L K hL hLs hK h hh_nn hh_sk hh_ret _ hch hEd =>
      low_shell_branch2_deep_run_or_pinsker_dichotomy hE hP hk₀ L K hL hLs hK h hh_nn hh_sk hh_ret hch hEd,
   fun hX₀ hr x hxb hst hne =>
      monochromatic_iterated_run_double_exponential_cap hX₀ hr x hxb hst hne,
   fun hX₀ S hSb f hfb hst =>
      monochromatic_large_valley_max_lattice_fibre_cap hX₀ S hSb f hfb hst⟩

end CollatzAnalytic.LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore

-- APAF Bioinformatics | LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore.lean | Approved | 2026-12-17
