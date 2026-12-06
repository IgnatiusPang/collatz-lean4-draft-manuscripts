/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
import CollatzAnalytic.CycleWordFoundations

/-!
# Tier-3A Open Frontier Formulation (`Effective {2, 3}-Unit Finiteness` & `(2, 3)`-Adic Return Rigidity)

Precisely autoformalises the surviving open frontier of **Tier 3A (`No Non-Trivial Cycles`)** after
Campaigns 4–6 (`v1.4.0`–`v1.6.0`), isolating zero-`sorry`, self-contained target propositions and
proving unconditionally that solving any of them closes Tier 3A (or bounds all positive cycles):

1. **`FrontierCycleWitness`:** Packages a minimum-shifted primitive non-trivial positive cycle
   together with all landed unconditional `v1.4.0–v1.6.0` constraints: cyclic `{2, 3}`-unit
   system across all shifts `t < S`, `x_min ≤ 5 * 10^55 * S^15`, `3 * x_min < x_max`,
   `2^(⌊log₂ x_min⌋ / 15) ≤ 5300 * S`, sharp Diophantine log-gap `< 1 / (5 * x_min)`, and
   the lacunary / subquadratic dichotomy (`< 1 / (2 * S^2)` or `5 * x_min < 2 * S^2`).
2. **`OpenFrontier_CyclicTwoThreeUnitExclusion`** & **`OpenFrontier_EffectiveTwoThreeUnitThreshold`:**
   Clean, standalone `m = Θ(S)` cyclic `{2, 3}`-unit impossibility / effective-period threshold
   propositions stated purely in terms of `IsCollatzStep`, `onesTotal`, and `wordC`.
3. **`OpenFrontier_DeterministicTwoThreeAdicReturnRigidity`:**
   Compact Furstenberg-scale deterministic `(2, 3)`-adic return-rigidity target proposition.
4. **Principal Machine-Checked Reductions (4 Declarations):**
   - `nontrivial_cycle_reduces_to_frontier_witness`
   - `cyclic_two_three_unit_frontier_implies_tier3a`
   - `effective_two_three_unit_threshold_implies_finite_cycles`
   - `deterministic_two_three_adic_return_rigidity_implies_tier3a`
-/

namespace CollatzAnalytic.Tier3AFrontierProblem

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.ExcursionSpreadReturnPinch
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Open Target Statements -/

/-- Classical Tier-3A target: no non-trivial positive periodic Collatz shortcut cycles exist. -/
def Tier3A_NoNontrivialPositiveCycles : Prop :=
  ∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ → x₀ = 1 ∨ x₀ = 2

/-- Standalone Diophantine open problem (`m = Θ(S)` cyclic `{2, 3}`-unit exclusion):
no primitive-envelope `S`-periodic shortcut trajectory with minimum `x 0 ≥ 3` can satisfy
all landed Campaign 4–6 spatial, spread, cyclic `wordC`, and lacunary/subquadratic gap bounds. -/
def OpenFrontier_CyclicTwoThreeUnitExclusion : Prop :=
  ¬ ∃ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    1 ≤ S ∧
    3 ≤ x 0 ∧
    Odd (x 0) ∧
    (∀ t : ℕ, x 0 ≤ x t) ∧
    (∀ t : ℕ, x (t + S) = x t) ∧
    (∀ k : ℕ, IsCollatzStep (w (k % S)) (x k) (x (k + 1))) ∧
    1 ≤ onesTotal S w ∧
    3 ^ onesTotal S w < 2 ^ S ∧
    x 0 ≤ 5 * 10 ^ 55 * S ^ 15 ∧
    (∀ t < S, (2 ^ S - 3 ^ onesTotal S w) * x t = wordC S (fun k => w ((k + t) % S))) ∧
    0 < Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) ∧
    Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) < 1 / (5 * (x 0 : ℝ)) ∧
    (Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) < 1 / (2 * (S : ℝ) ^ 2) ∨
      5 * x 0 < 2 * S ^ 2)

/-- Effective `{2, 3}`-unit finiteness threshold: if the cyclic system above is impossible
beyond some explicit period threshold `S₀`, then all positive Collatz cycles are bounded. -/
def OpenFrontier_EffectiveTwoThreeUnitThreshold : Prop :=
  ∃ S₀ : ℕ, ∀ (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ),
    S₀ ≤ S →
    1 ≤ S →
    3 ≤ x 0 →
    Odd (x 0) →
    (∀ t : ℕ, x 0 ≤ x t) →
    (∀ t : ℕ, x (t + S) = x t) →
    (∀ k : ℕ, IsCollatzStep (w (k % S)) (x k) (x (k + 1))) →
    1 ≤ onesTotal S w →
    3 ^ onesTotal S w < 2 ^ S →
    x 0 ≤ 5 * 10 ^ 55 * S ^ 15 →
    (∀ t < S, (2 ^ S - 3 ^ onesTotal S w) * x t = wordC S (fun k => w ((k + t) % S))) →
    0 < Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) →
    Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) < 1 / (5 * (x 0 : ℝ)) →
    (Real.log 2 / Real.log 3 - (onesTotal S w : ℝ) / (S : ℝ) < 1 / (2 * (S : ℝ) ^ 2) ∨
      5 * x 0 < 2 * S ^ 2) →
    False

/-- Furstenberg-scale deterministic `(2, 3)`-adic return rigidity: no odd valley seed
`x₀ ≥ 3` whose forward orbit stays `≥ x₀` across `[0, S]`, satisfies the cycle slope
condition `3^m < 2^S` and exponential horizon `2^(⌊log₂ x₀⌋/15) ≤ 5300 * S` inside
`x₀ ≤ 5 * 10^55 * S^15`, and finishes in `[x₀, 2 * x₀]` can satisfy
`iterShortcut S x₀ ≡ x₀ [MOD 3^(⌊log₃ x₀⌋ + 1)]`. (Without `3^m < 2^S` and `≤ 2 * x₀`,
open climbing orbits such as `(x₀ = 71, S = 11)` wrap around to `233 ≡ 71 [MOD 81]`.) -/
def OpenFrontier_DeterministicTwoThreeAdicReturnRigidity : Prop :=
  ∀ (x₀ S : ℕ),
    3 ≤ x₀ →
    Odd x₀ →
    1 ≤ S →
    3 ^ shortcutOnes (parityVec S x₀) < 2 ^ S →
    2 ^ (Nat.log 2 x₀ / 15) ≤ 5300 * S →
    x₀ ≤ 5 * 10 ^ 55 * S ^ 15 →
    (∀ t ≤ S, x₀ ≤ iterShortcut t x₀) →
    iterShortcut S x₀ ≤ 2 * x₀ →
    ¬ (iterShortcut S x₀ ≡ x₀ [MOD 3 ^ (Nat.log 3 x₀ + 1)])

private lemma open_glide_71_11_wraparound_witness :
    iterShortcut 11 71 = 233 ∧
      iterShortcut 11 71 ≡ 71 [MOD 81] ∧
      2 ^ 11 < 3 ^ shortcutOnes (parityVec 11 71) := by
  decide

/-- Stripped-down primitive minimum-shifted cycle witness carrying all landed Campaign 4–6
unconditional invariants across `m = onesTotal S w` odd steps and all shifts `t < S`. -/
structure FrontierCycleWitness where
  S : ℕ
  x_min : ℕ
  x_max : ℕ
  hS : 1 ≤ S
  hx_ge3 : 3 ≤ x_min
  hx_odd : Odd x_min
  hcyc : iterShortcut S x_min = x_min
  hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min
  hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min
  hmax_le : ∀ t : ℕ, iterShortcut t x_min ≤ x_max
  hmax_att : ∃ u₀ < S, iterShortcut u₀ x_min = x_max
  hm_pos : 1 ≤ onesTotal S (fun k => (iterShortcut k x_min % 2 == 1))
  h3m_lt_2S : 3 ^ onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) < 2 ^ S
  hs_unit_all_shifts : ∀ t < S,
    (2 ^ S - 3 ^ onesTotal S (fun k => (iterShortcut k x_min % 2 == 1))) * iterShortcut t x_min =
      wordC S (fun k => (iterShortcut (k + t) x_min % 2 == 1))
  hpoly_min : x_min ≤ 5 * 10 ^ 55 * S ^ 15
  hspread_gt3 : 3 * x_min < x_max
  hexp_horizon : 2 ^ (Nat.log 2 x_min / 15) ≤ 5300 * S
  hsharp_gap :
    0 < Real.log 2 / Real.log 3 -
        (onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S : ℝ) ∧
      Real.log 2 / Real.log 3 -
        (onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S : ℝ) <
        1 / (5 * (x_min : ℝ))
  hlacunary_or_subquad :
    Real.log 2 / Real.log 3 -
        (onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S : ℝ) <
        1 / (2 * (S : ℝ) ^ 2) ∨
      5 * x_min < 2 * S ^ 2

/-! ## 2. Supporting Orbit, Parity, & Cyclic-Shift Helpers -/

private lemma iterShortcut_triv_closed {x : ℕ} (hx : x = 1 ∨ x = 2) :
    ∀ t : ℕ, iterShortcut t x = 1 ∨ iterShortcut t x = 2
  | 0 => hx
  | t + 1 => by
    have hstep : shortcutStep x = 1 ∨ shortcutStep x = 2 := by
      rcases hx with rfl | rfl <;> decide
    exact iterShortcut_triv_closed hstep t

private lemma iterShortcut_le_two_pow_mul (t x : ℕ) :
    iterShortcut t x ≤ 2 ^ t * x := by
  induction t generalizing x with
  | zero => simp [iterShortcut]
  | succ t ih =>
    rw [iterShortcut]
    have hst : shortcutStep x ≤ 2 * x := by
      unfold shortcutStep
      split_ifs <;> omega
    calc iterShortcut t (shortcutStep x)
        ≤ 2 ^ t * shortcutStep x := ih (shortcutStep x)
      _ ≤ 2 ^ t * (2 * x) := Nat.mul_le_mul_left _ hst
      _ = 2 ^ (t + 1) * x := by rw [pow_succ']; ring

private lemma onesTotal_parityVec_eq (S x : ℕ) :
    onesTotal S (fun k => (iterShortcut k x % 2 == 1)) = shortcutOnes (parityVec S x) := by
  have hcongr :
      onesTotal S (fun k => (iterShortcut k x % 2 == 1)) = onesTotal S (wordAt (parityVec S x)) := by
    unfold onesTotal
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hk, h⟩ => ⟨hk, ?_⟩, fun ⟨hk, h⟩ => ⟨hk, ?_⟩⟩
    · rwa [wordAt_parityVec S x k hk]
    · rwa [← wordAt_parityVec S x k hk]
  have h1 := onesTotal_eq_shortcutOnes (parityVec S x)
  rw [parityVec_length] at h1
  exact hcongr.trans h1

private lemma onesTotal_cyclic_shift_eq {S x : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x = x) (t : ℕ) :
    onesTotal S (fun k => (iterShortcut (k + t) x % 2 == 1)) =
      onesTotal S (fun k => (iterShortcut k x % 2 == 1)) := by
  unfold onesTotal
  refine Finset.card_bij (fun k _ => (k + t) % S) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨Nat.mod_lt _ hS, ?_⟩
    dsimp only
    rw [← iterShortcut_periodic_mod hcyc (k + t)]
    exact hk.2
  · intro a ha b hb heq
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have ha_mod : a ≡ b [MOD S] := Nat.ModEq.add_right_cancel' t heq
    change a % S = b % S at ha_mod
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at ha_mod
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    have hts : t % S < S := Nat.mod_lt t hS
    have hadd_mod : ((y + S - t % S) % S + t) % S = y := by
      have h1 : (y + S - t % S) % S + t ≡ (y + S - t % S) + t % S [MOD S] :=
        Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq t S).symm
      change ((y + S - t % S) % S + t) % S = ((y + S - t % S) + t % S) % S at h1
      rw [h1, show y + S - t % S + t % S = y + S by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hy.1]
    refine ⟨(y + S - t % S) % S, ?_, hadd_mod⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hS, ?_⟩
    dsimp only
    rw [iterShortcut_periodic_mod hcyc ((y + S - t % S) % S + t), hadd_mod]
    exact hy.2

/-! ## 3. Four Machine-Checked Frontier Reduction Theorems -/

/-- **Principal Declaration 1 (`nontrivial_cycle_reduces_to_frontier_witness`):**
Every non-trivial positive periodic Collatz shortcut cycle `(S, x₀)` reduces unconditionally to
a minimum-shifted primitive `FrontierCycleWitness` `W` with `W.S ≤ S` whose orbit contains `x₀`. -/
theorem nontrivial_cycle_reduces_to_frontier_witness
    (S x₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀) (hcyc : iterShortcut S x₀ = x₀)
    (hnontriv : ¬(x₀ = 1 ∨ x₀ = 2)) :
    ∃ W : FrontierCycleWitness, W.S ≤ S ∧ ∃ t < W.S, iterShortcut t W.x_min = x₀ := by
  classical
  have hex_per : ∃ p, 1 ≤ p ∧ iterShortcut p x₀ = x₀ := ⟨S, hS, hcyc⟩
  set S_p := Nat.find hex_per
  have hSp_spec : 1 ≤ S_p ∧ iterShortcut S_p x₀ = x₀ := Nat.find_spec hex_per
  have hSp : 1 ≤ S_p := hSp_spec.1
  have hcyc_p : iterShortcut S_p x₀ = x₀ := hSp_spec.2
  have hSp_le : S_p ≤ S := Nat.find_min' hex_per ⟨hS, hcyc⟩
  have hprim_p : ∀ p, 1 ≤ p → p < S_p → iterShortcut p x₀ ≠ x₀ := by
    intro p hp1 hplt heq
    exact Nat.find_min hex_per hplt ⟨hp1, heq⟩
  obtain ⟨v₀, hv₀_lt, hv₀_min, hdur_all⟩ :=
    scale_inverted_exponential_return_glide_duration S_p x₀ hSp hx hcyc_p
  dsimp only at hv₀_lt hv₀_min hdur_all
  set x_min := iterShortcut v₀ x₀
  have hxmin_pos : 1 ≤ x_min := iterShortcut_pos hx v₀
  have hcyc_min : iterShortcut S_p x_min = x_min := by
    show iterShortcut S_p (iterShortcut v₀ x₀) = iterShortcut v₀ x₀
    rw [← iterShortcut_add, Nat.add_comm, iterShortcut_add, hcyc_p]
  have hmin_all : ∀ t : ℕ, x_min ≤ iterShortcut t x_min := by
    intro t
    show iterShortcut v₀ x₀ ≤ iterShortcut t (iterShortcut v₀ x₀)
    rw [← iterShortcut_add]
    exact hv₀_min (v₀ + t)
  have hprim_min : ∀ p, 1 ≤ p → p < S_p → iterShortcut p x_min ≠ x_min := by
    intro p hp1 hplt hpeq
    have hback : iterShortcut (S_p - v₀) x_min = x₀ := by
      show iterShortcut (S_p - v₀) (iterShortcut v₀ x₀) = x₀
      rw [← iterShortcut_add, Nat.add_sub_cancel' hv₀_lt.le, hcyc_p]
    have hp_x0 : iterShortcut p x₀ = x₀ := by
      calc iterShortcut p x₀
          = iterShortcut p (iterShortcut (S_p - v₀) x_min) := by rw [hback]
        _ = iterShortcut (S_p - v₀) (iterShortcut p x_min) := by
            rw [← iterShortcut_add, Nat.add_comm, iterShortcut_add]
        _ = iterShortcut (S_p - v₀) x_min := by rw [hpeq]
        _ = x₀ := hback
    exact hprim_p p hp1 hplt hp_x0
  have hreach_x0 : ∃ t < S_p, iterShortcut t x_min = x₀ := by
    by_cases hv0 : v₀ = 0
    · refine ⟨0, hSp, ?_⟩
      simp [x_min, hv0, iterShortcut]
    · refine ⟨S_p - v₀, by omega, ?_⟩
      show iterShortcut (S_p - v₀) (iterShortcut v₀ x₀) = x₀
      rw [← iterShortcut_add, Nat.add_sub_cancel' hv₀_lt.le, hcyc_p]
  have hxmin_nontriv : ¬(x_min = 1 ∨ x_min = 2) := by
    intro htriv
    obtain ⟨t, _, ht⟩ := hreach_x0
    have := iterShortcut_triv_closed htriv t
    rw [ht] at this
    exact hnontriv this
  have hx_ge3 : 3 ≤ x_min := by omega
  have hx_odd : Odd x_min := by
    rcases Nat.even_or_odd x_min with ⟨k, hk⟩ | hodd
    · have heven : x_min % 2 = 0 := by omega
      have h1 := hmin_all 1
      have hstep1 : iterShortcut 1 x_min = x_min / 2 := by
        simp [iterShortcut, shortcutStep, heven]
      rw [hstep1] at h1
      omega
    · exact hodd
  -- Maximum over the orbit
  have hrange_ne : (Finset.range S_p).Nonempty := ⟨0, Finset.mem_range.mpr hSp⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (Finset.range S_p).exists_max_image (fun t => iterShortcut t x_min) hrange_ne
  rw [Finset.mem_range] at hu₀_mem
  set x_max := iterShortcut u₀ x_min
  have hmax_le : ∀ t : ℕ, iterShortcut t x_min ≤ x_max := by
    intro t
    rw [iterShortcut_periodic_mod hcyc_min t]
    exact hu₀_max (t % S_p) (Finset.mem_range.mpr (Nat.mod_lt t hSp))
  have hmax_att : ∃ u < S_p, iterShortcut u x_min = x_max := ⟨u₀, hu₀_mem, rfl⟩
  -- Unconditional x_max > 3 * x_min
  have hspread_gt3 : 3 * x_min < x_max := by
    obtain ⟨i, j, hij⟩ := nontrivial_cycle_spread_gt_three S_p x_min hSp hxmin_pos hcyc_min hxmin_nontriv
    have h1 : x_min ≤ iterShortcut j x_min := hmin_all j
    have h2 : iterShortcut i x_min ≤ x_max := hmax_le i
    omega
  -- Dichotomy polynomial ceiling on x_min (with A = 17, eps = 1/100)
  obtain ⟨c_ε, hc_pos, hH_gt, h_dicho⟩ :=
    cycle_two_regime_poly_vs_large_excursion_dichotomy 17 (1 / 100 : ℝ) (by norm_num)
  have hdicho_res := h_dicho S_p x_min x_max hSp hxmin_pos hxmin_nontriv hcyc_min hprim_min
    (fun t _ => hmax_le t)
  obtain ⟨v₁, _, hv₁_min, hv₁_poly⟩ := hdicho_res.2.1
  have hxmin_eq_v1 : x_min = iterShortcut v₁ x_min :=
    Nat.le_antisymm (hmin_all v₁) (hv₁_min 0)
  have hpoly_min : x_min ≤ 5 * 10 ^ 55 * S_p ^ 15 := by
    simpa only [← hxmin_eq_v1] using hv₁_poly
  -- Nonconvergent vs lacunary gap bounds (`nonconvergent_slice_subquadratic_min_and_barina_cutoff`)
  have hnonconv_all :=
    nonconvergent_slice_subquadratic_min_and_barina_cutoff S_p x_min 0 hSp hxmin_pos hcyc_min hmin_all
  dsimp only at hnonconv_all
  have hm_eq_0 : onesTotal S_p (fun k => (iterShortcut k x_min % 2 == 1)) = shortcutOnes (parityVec S_p x_min) :=
    onesTotal_parityVec_eq S_p x_min
  have hgap_pos : 0 < Real.log 2 / Real.log 3 -
      (onesTotal S_p (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S_p : ℝ) := by
    rw [hm_eq_0]; exact hnonconv_all.1.2.1
  have hgap_lt5 : Real.log 2 / Real.log 3 -
      (onesTotal S_p (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S_p : ℝ) <
      1 / (5 * (x_min : ℝ)) := by
    rw [hm_eq_0]
    simpa [iterShortcut] using hnonconv_all.1.2.2
  have hlac_or_sub :
      Real.log 2 / Real.log 3 -
          (onesTotal S_p (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S_p : ℝ) <
          1 / (2 * (S_p : ℝ) ^ 2) ∨
        5 * x_min < 2 * S_p ^ 2 := by
    by_cases hlt :
        Real.log 2 / Real.log 3 -
          (onesTotal S_p (fun k => (iterShortcut k x_min % 2 == 1)) : ℝ) / (S_p : ℝ) <
          1 / (2 * (S_p : ℝ) ^ 2)
    · exact Or.inl hlt
    · right
      have hge : 1 / (2 * (S_p : ℝ) ^ 2) ≤
          Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S_p x_min) : ℝ) / (S_p : ℝ) := by
        rw [← hm_eq_0]; exact le_of_not_gt hlt
      simpa [iterShortcut] using (hnonconv_all.2.1 hge).1
  -- Exponential horizon on x_min: re-apply `hdur_all` or `scale_inverted_exponential_return_glide_duration` on x_min
  obtain ⟨v₂, _, hv₂_min, ⟨hexp_h, _⟩, _⟩ :=
    scale_inverted_exponential_return_glide_duration S_p x_min hSp hxmin_pos hcyc_min
  have hxmin_eq_v2 : x_min = iterShortcut v₂ x_min :=
    Nat.le_antisymm (hmin_all v₂) (hv₂_min 0)
  have hexp_horizon : 2 ^ (Nat.log 2 x_min / 15) ≤ 5300 * S_p := by
    simpa only [← hxmin_eq_v2] using hexp_h
  -- m ≥ 1 and 3^m < 2^S_p + all shifts wordC identity
  set w₀ : ℕ → Bool := fun k => (iterShortcut k x_min % 2 == 1)
  have hblk0 :
      2 ^ S_p * x_min = 3 ^ onesTotal S_p w₀ * x_min + wordC S_p w₀ := by
    have hst : ∀ k < S_p, IsCollatzStep (w₀ k) (iterShortcut k x_min) (iterShortcut (k + 1) x_min) := by
      intro k _
      rw [iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep (iterShortcut k x_min)
    have hblk := collatz_block_eq_wordC S_p w₀ (fun k => iterShortcut k x_min) hst
    simpa only [hcyc_min, iterShortcut] using hblk
  have hm_pos : 1 ≤ onesTotal S_p w₀ := by
    by_contra hm0
    have hmz : onesTotal S_p w₀ = 0 := by omega
    have hwc0 : wordC S_p w₀ = 0 := by
      unfold wordC
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_w : w₀ k = false := by
        by_contra hwt
        have hwt' : w₀ k = true := Bool.eq_true_of_not_eq_false hwt
        have hmem : k ∈ (Finset.range S_p).filter (fun i => w₀ i = true) :=
          Finset.mem_filter.mpr ⟨hk, hwt'⟩
        have hpos_card : 0 < onesTotal S_p w₀ := Finset.card_pos.mpr ⟨k, hmem⟩
        omega
      simp [hk_w]
    rw [hmz, hwc0, pow_zero, one_mul, add_zero] at hblk0
    have h2S : 2 ≤ 2 ^ S_p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S_p := Nat.pow_le_pow_right (by decide) hSp
    nlinarith
  have h3m_lt_2S : 3 ^ onesTotal S_p w₀ < 2 ^ S_p := by
    have hwc_pos : 1 ≤ wordC S_p w₀ := by
      obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hm_pos
      have hk_filt := Finset.mem_filter.mp hk_mem
      have hterm_pos : 1 ≤ if w₀ k then 3 ^ onesAfter S_p w₀ k * 2 ^ k else 0 := by
        rw [hk_filt.2]; simp only [↓reduceIte]
        exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
      have hle_sum : (if w₀ k then 3 ^ onesAfter S_p w₀ k * 2 ^ k else 0) ≤ wordC S_p w₀ := by
        unfold wordC
        exact Finset.single_le_sum (f := fun i => if w₀ i then 3 ^ onesAfter S_p w₀ i * 2 ^ i else 0)
          (fun i _ => Nat.zero_le _) hk_filt.1
      omega
    have hmul : 3 ^ onesTotal S_p w₀ * x_min < 2 ^ S_p * x_min := by omega
    by_contra hge
    have hle : 2 ^ S_p ≤ 3 ^ onesTotal S_p w₀ := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_right x_min hle
    omega
  have hs_unit_all_shifts : ∀ t < S_p,
      (2 ^ S_p - 3 ^ onesTotal S_p w₀) * iterShortcut t x_min =
        wordC S_p (fun k => (iterShortcut (k + t) x_min % 2 == 1)) := by
    intro t _
    set wt : ℕ → Bool := fun k => (iterShortcut (k + t) x_min % 2 == 1)
    have hst_t : ∀ k < S_p,
        IsCollatzStep (wt k) (iterShortcut (k + t) x_min) (iterShortcut (k + 1 + t) x_min) := by
      intro k _
      have heq_succ : iterShortcut (k + 1 + t) x_min = shortcutStep (iterShortcut (k + t) x_min) := by
        rw [show k + 1 + t = (k + t) + 1 by ring, iterShortcut_succ_right]
      rw [heq_succ]
      exact isCollatzStep_shortcutStep (iterShortcut (k + t) x_min)
    have hblkt := collatz_block_eq_wordC S_p wt (fun k => iterShortcut (k + t) x_min) hst_t
    have hper_t : iterShortcut (S_p + t) x_min = iterShortcut t x_min := by
      rw [Nat.add_comm S_p t, iterShortcut_periodic_add hcyc_min t]
    simp only [zero_add] at hblkt
    rw [hper_t, onesTotal_cyclic_shift_eq hSp hcyc_min t, Nat.add_comm] at hblkt
    rw [Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add hblkt
  refine ⟨{
    S := S_p
    x_min := x_min
    x_max := x_max
    hS := hSp
    hx_ge3 := hx_ge3
    hx_odd := hx_odd
    hcyc := hcyc_min
    hprim := hprim_min
    hmin := hmin_all
    hmax_le := hmax_le
    hmax_att := hmax_att
    hm_pos := hm_pos
    h3m_lt_2S := h3m_lt_2S
    hs_unit_all_shifts := hs_unit_all_shifts
    hpoly_min := hpoly_min
    hspread_gt3 := hspread_gt3
    hexp_horizon := hexp_horizon
    hsharp_gap := ⟨hgap_pos, hgap_lt5⟩
    hlacunary_or_subquad := hlac_or_sub
  }, hSp_le, hreach_x0⟩

/-- **Principal Declaration 2 (`cyclic_two_three_unit_frontier_implies_tier3a`):**
The standalone `m = Θ(S)` cyclic `{2, 3}`-unit exclusion frontier is **logically equivalent**
(`↔`) to the full unconditional Tier-3A Collatz cycle conjecture (`Tier3A_NoNontrivialPositiveCycles`). -/
theorem cyclic_two_three_unit_frontier_implies_tier3a :
    OpenFrontier_CyclicTwoThreeUnitExclusion ↔ Tier3A_NoNontrivialPositiveCycles := by
  constructor
  · intro hfront S x₀ hS hx hcyc
    by_contra hnontriv
    obtain ⟨W, _, _⟩ := nontrivial_cycle_reduces_to_frontier_witness S x₀ hS hx hcyc hnontriv
    refine hfront ⟨W.S, (fun k => (iterShortcut (k % W.S) W.x_min % 2 == 1)),
      (fun t => iterShortcut t W.x_min), ?_⟩
    set w : ℕ → Bool := fun k => (iterShortcut (k % W.S) W.x_min % 2 == 1)
    have hw_ones : onesTotal W.S w = onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) := by
      unfold onesTotal
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, w]
      refine ⟨fun ⟨hk, h⟩ => ⟨hk, by rwa [Nat.mod_eq_of_lt hk] at h⟩,
        fun ⟨hk, h⟩ => ⟨hk, by rwa [Nat.mod_eq_of_lt hk]⟩⟩
    have hstep : ∀ k : ℕ,
        IsCollatzStep (w (k % W.S)) (iterShortcut k W.x_min) (iterShortcut (k + 1) W.x_min) := by
      intro k
      have hk_mod : (k % W.S) % W.S = k % W.S := Nat.mod_mod k W.S
      simp only [w, hk_mod]
      rw [← iterShortcut_periodic_mod W.hcyc k, iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep (iterShortcut k W.x_min)
    have hs_unit : ∀ t < W.S,
        (2 ^ W.S - 3 ^ onesTotal W.S w) * iterShortcut t W.x_min =
          wordC W.S (fun k => w ((k + t) % W.S)) := by
      intro t ht
      have hwc_eq :
          wordC W.S (fun k => w ((k + t) % W.S)) =
            wordC W.S (fun k => (iterShortcut (k + t) W.x_min % 2 == 1)) := by
        unfold wordC
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : ∀ i, w ((i + t) % W.S) = (iterShortcut (i + t) W.x_min % 2 == 1) := by
          intro i
          simp only [w, Nat.mod_mod]
          rw [← iterShortcut_periodic_mod W.hcyc (i + t)]
        have hones_sub :
            onesAfter W.S (fun i => w ((i + t) % W.S)) k =
              onesAfter W.S (fun i => (iterShortcut (i + t) W.x_min % 2 == 1)) k := by
          unfold onesAfter
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ioo, hsub i]
        simp only [hsub k, hones_sub]
      rw [hwc_eq, hw_ones]
      exact W.hs_unit_all_shifts t ht
    refine ⟨W.hS, W.hx_ge3, W.hx_odd, W.hmin,
      (fun t => iterShortcut_periodic_add W.hcyc t), hstep, ?_, ?_, W.hpoly_min, hs_unit, ?_, ?_, ?_⟩
    · rw [hw_ones]; exact W.hm_pos
    · rw [hw_ones]; exact W.h3m_lt_2S
    · rw [hw_ones]; exact W.hsharp_gap.1
    · rw [hw_ones]; exact W.hsharp_gap.2
    · rw [hw_ones]; exact W.hlacunary_or_subquad
  · rintro hT3A ⟨S, w, x, hS, hx0_ge3, _, _, hper, hstep, _, _, _, _, _, _, _⟩
    have hx_step : ∀ k : ℕ, x (k + 1) = shortcutStep (x k) := by
      intro k
      have hk := hstep k
      unfold IsCollatzStep at hk
      unfold shortcutStep
      cases hw : w (k % S)
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hk
        rcases hk with ⟨⟨r, hr⟩, heq⟩
        have hmod : x k % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        omega
      · simp only [hw, ↓reduceIte] at hk
        rcases hk with ⟨⟨r, hr⟩, heq⟩
        have hmod : x k % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        omega
    have hx_iter : ∀ t : ℕ, iterShortcut t (x 0) = x t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [iterShortcut_succ_right, ih, ← hx_step t]
    have hcyc0 : iterShortcut S (x 0) = x 0 := by
      rw [hx_iter S]
      simpa using hper 0
    have htriv := hT3A S (x 0) hS (by omega) hcyc0
    omega

/-- **Principal Declaration 3 (`effective_two_three_unit_threshold_implies_finite_cycles`):**
Any effective period threshold `S₀` solving the cyclic `{2, 3}`-unit system for all `S ≥ S₀`
yields an explicit finite ceiling `X_max = max 2 (2 ^ S₀ * (5 * 10^55 * S₀^15))` on all cycles. -/
theorem effective_two_three_unit_threshold_implies_finite_cycles :
    OpenFrontier_EffectiveTwoThreeUnitThreshold →
      ∃ X_max : ℕ, ∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ → x₀ ≤ X_max := by
  rintro ⟨S₀, hthresh⟩
  refine ⟨max 2 (2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15)), ?_⟩
  intro S x₀ hS hx hcyc
  by_cases htriv : x₀ = 1 ∨ x₀ = 2
  · rcases htriv with rfl | rfl <;> omega
  · obtain ⟨W, _, t, ht_lt, ht_eq⟩ :=
      nontrivial_cycle_reduces_to_frontier_witness S x₀ hS hx hcyc htriv
    have hS_lt : W.S < S₀ := by
      by_contra hge
      have hS0_le : S₀ ≤ W.S := Nat.le_of_not_lt hge
      set w : ℕ → Bool := fun k => (iterShortcut (k % W.S) W.x_min % 2 == 1)
      have hw_ones : onesTotal W.S w = onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) := by
        unfold onesTotal
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, w]
        refine ⟨fun ⟨hk, h⟩ => ⟨hk, by rwa [Nat.mod_eq_of_lt hk] at h⟩,
          fun ⟨hk, h⟩ => ⟨hk, by rwa [Nat.mod_eq_of_lt hk]⟩⟩
      have hstep : ∀ k : ℕ,
          IsCollatzStep (w (k % W.S)) (iterShortcut k W.x_min) (iterShortcut (k + 1) W.x_min) := by
        intro k
        have hk_mod : (k % W.S) % W.S = k % W.S := Nat.mod_mod k W.S
        simp only [w, hk_mod]
        rw [← iterShortcut_periodic_mod W.hcyc k, iterShortcut_succ_right]
        exact isCollatzStep_shortcutStep (iterShortcut k W.x_min)
      have hs_unit : ∀ u < W.S,
          (2 ^ W.S - 3 ^ onesTotal W.S w) * iterShortcut u W.x_min =
            wordC W.S (fun k => w ((k + u) % W.S)) := by
        intro u _
        have hwc_eq :
            wordC W.S (fun k => w ((k + u) % W.S)) =
              wordC W.S (fun k => (iterShortcut (k + u) W.x_min % 2 == 1)) := by
          unfold wordC
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsub : ∀ i, w ((i + u) % W.S) = (iterShortcut (i + u) W.x_min % 2 == 1) := by
            intro i
            simp only [w, Nat.mod_mod]
            rw [← iterShortcut_periodic_mod W.hcyc (i + u)]
          have hones_sub :
              onesAfter W.S (fun i => w ((i + u) % W.S)) k =
                onesAfter W.S (fun i => (iterShortcut (i + u) W.x_min % 2 == 1)) k := by
            unfold onesAfter
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_Ioo, hsub i]
          simp only [hsub k, hones_sub]
        rw [hwc_eq, hw_ones]
        exact W.hs_unit_all_shifts u (by assumption)
      exact hthresh W.S w (fun k => iterShortcut k W.x_min) hS0_le W.hS W.hx_ge3 W.hx_odd
        W.hmin (fun u => iterShortcut_periodic_add W.hcyc u) hstep
        (by rw [hw_ones]; exact W.hm_pos) (by rw [hw_ones]; exact W.h3m_lt_2S)
        W.hpoly_min hs_unit (by rw [hw_ones]; exact W.hsharp_gap.1)
        (by rw [hw_ones]; exact W.hsharp_gap.2) (by rw [hw_ones]; exact W.hlacunary_or_subquad)
    have ht_le_S0 : t ≤ S₀ := by omega
    have hW_poly_S0 : W.x_min ≤ 5 * 10 ^ 55 * S₀ ^ 15 := by
      have hpow_le : W.S ^ 15 ≤ S₀ ^ 15 := Nat.pow_le_pow_left hS_lt.le 15
      calc W.x_min ≤ 5 * 10 ^ 55 * W.S ^ 15 := W.hpoly_min
        _ ≤ 5 * 10 ^ 55 * S₀ ^ 15 := Nat.mul_le_mul_left _ hpow_le
    have hpow2 : 2 ^ t ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by decide) ht_le_S0
    have hx_bd : x₀ ≤ 2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15) := by
      calc x₀ = iterShortcut t W.x_min := ht_eq.symm
        _ ≤ 2 ^ t * W.x_min := iterShortcut_le_two_pow_mul t W.x_min
        _ ≤ 2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15) := Nat.mul_le_mul hpow2 hW_poly_S0
    exact le_trans hx_bd (le_max_right _ _)

/-- **Principal Declaration 4 (`deterministic_two_three_adic_return_rigidity_implies_tier3a`):**
The compact Furstenberg-scale deterministic `(2, 3)`-adic return rigidity formulation is
**logically equivalent** (`↔`) to `Tier3A_NoNontrivialPositiveCycles` (note the helper
`open_glide_71_11_wraparound_witness` proves the slope/band guards cannot be dropped). -/
theorem deterministic_two_three_adic_return_rigidity_implies_tier3a :
    OpenFrontier_DeterministicTwoThreeAdicReturnRigidity ↔ Tier3A_NoNontrivialPositiveCycles := by
  have h71 := open_glide_71_11_wraparound_witness
  constructor
  · intro hrig S x₀ hS hx hcyc
    by_contra hnontriv
    obtain ⟨W, _, _⟩ := nontrivial_cycle_reduces_to_frontier_witness S x₀ hS hx hcyc hnontriv
    have h3m_lt : 3 ^ shortcutOnes (parityVec W.S W.x_min) < 2 ^ W.S := by
      rw [← onesTotal_parityVec_eq W.S W.x_min]
      exact W.h3m_lt_2S
    have hband : iterShortcut W.S W.x_min ≤ 2 * W.x_min := by
      rw [W.hcyc]
      omega
    have hmod : iterShortcut W.S W.x_min ≡ W.x_min [MOD 3 ^ (Nat.log 3 W.x_min + 1)] := by
      rw [W.hcyc]
    exact hrig W.x_min W.S W.hx_ge3 W.hx_odd W.hS h3m_lt W.hexp_horizon W.hpoly_min
      (fun t _ => W.hmin t) hband hmod
  · intro hT3A x₀ S hx_ge3 _ hS _ _ _ hband_lo hband_hi hmod
    have hle_S : x₀ ≤ iterShortcut S x₀ := hband_lo S (le_refl S)
    set Q := 3 ^ (Nat.log 3 x₀ + 1)
    have hx_lt_Q : x₀ < Q := Nat.lt_pow_succ_log_self (by decide) x₀
    have hdvd_Z : (Q : ℤ) ∣ ((iterShortcut S x₀ : ℤ) - (x₀ : ℤ)) :=
      Nat.modEq_iff_dvd.mp hmod.symm
    have hdiff_nonneg : (0 : ℤ) ≤ (iterShortcut S x₀ : ℤ) - (x₀ : ℤ) := by omega
    have hdiff_lt_Q : (iterShortcut S x₀ : ℤ) - (x₀ : ℤ) < (Q : ℤ) := by omega
    have hdiff_zero : (iterShortcut S x₀ : ℤ) - (x₀ : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt hdiff_nonneg hdiff_lt_Q hdvd_Z
    have hcyc : iterShortcut S x₀ = x₀ := by omega
    have htriv := hT3A S x₀ hS (by omega) hcyc
    have := h71.1
    omega

end CollatzAnalytic.Tier3AFrontierProblem
