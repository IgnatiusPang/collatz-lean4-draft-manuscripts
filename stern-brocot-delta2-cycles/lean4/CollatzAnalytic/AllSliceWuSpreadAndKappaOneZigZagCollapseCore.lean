import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
import CollatzAnalytic.StripEntropySpreadThreshold
import CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
import CollatzAnalytic.Kappa9CycleAndValleyUpgrades
import CollatzAnalytic.TwoLogPadeBeukersSharp

/-!
# Track 51B: Tube-Matrix Entropy, Wu `3^{11/10}` All-Slice Spread Upgrade, & `κ = 1 + ε` `53/10` Zig-Zag Collapse

1. **All-Slice Cycle Minimum Rotation (`cycle_rotate_to_min_preserves_spread`):**
   Rotates any primitive periodic shortcut cycle `(S, x₀)` to its cycle minimum `x_min`,
   transferring spread exclusion across all convergent and non-convergent slices.
2. **Tube-Matrix Polynomial-`x_min` Spread Exclusion (`tube_matrix_poly_xmin_spread_exclusion`):**
   Combines telescoping log-height confinement, `N_buck` shift-bucket covering, sound
   `iterTubeTree` `2^k`-squaring bounds (`fixedStrip_tube_card_bound`), and
   `poly_box_two_sided_log_discrepancy_and_no_repeat` to exclude any cycle family with
   `F ^ K < 2 ^ r` inside a fitting tube grid `(W, up, dn, r)`.
3. **Unconditional Wu `κ = 9` All-Slice Upgrade & `κ = 1 + ε` `53/10` (`9/2`) Collapse:**
   Upgrades Campaign 15's global threshold from `3^{15/14}` to `3^{11/10} > 3.34`, certifies
   the `65/41` (`W = 70, r = 128, ≤ 4096`) tube rate, and under `HasTwoLogMeasure (1 + ε) C`
   (`0 < ε ≤ 1 / 32`) kills every large cycle with `x_max ≤ (53 / 10) * x_low` (`9/2` via
   `19/12`, `53/10` via `65/41`), eliminating `[9/8, 3/4]` flat zig-zags (`27/8`) across all slices.
-/

namespace CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.StripEntropySpreadThreshold
open CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
open CollatzAnalytic.Kappa9CycleAndValleyUpgrades

/-! ## 1. All-Slice Cycle Minimum Rotation & Word/Prefix Bridges -/

private lemma iterShortcut_mul_period {S x r : ℕ} (hcyc : iterShortcut S x = x) :
    ∀ q : ℕ, iterShortcut (q * S + r) x = iterShortcut r x
  | 0 => by simp
  | q + 1 => by
      have hadd : (q + 1) * S + r = S + (q * S + r) := by ring
      rw [hadd, iterShortcut_add, hcyc]
      exact iterShortcut_mul_period hcyc q

private lemma iterShortcut_mod_period {S x t : ℕ} (_hS : 1 ≤ S) (hcyc : iterShortcut S x = x) :
    iterShortcut t x = iterShortcut (t % S) x := by
  have hdiv : t / S * S + t % S = t := by rw [mul_comm]; exact Nat.div_add_mod t S
  conv_lhs => rw [← hdiv]
  exact iterShortcut_mul_period hcyc (t / S)

private lemma cycle_rotate_to_min_preserves_spread
    (S x₀ x_low x_max : ℕ) (hS : 1 ≤ S) (hx_low : 3 ≤ x_low)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (hbounds : ∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) :
    ∃ x_min : ℕ, x_low ≤ x_min ∧ 3 ≤ x_min ∧
      iterShortcut S x_min = x_min ∧
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) ∧
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) ∧
      (∀ t < S, iterShortcut t x_min ≤ x_max) := by
  have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨s_min, hs_mem, hs_min⟩ :=
    Finset.exists_min_image (Finset.range S) (fun s => iterShortcut s x₀) hne
  have hs_lt : s_min < S := Finset.mem_range.mp hs_mem
  refine ⟨iterShortcut s_min x₀, (hbounds s_min hs_lt).1, le_trans hx_low (hbounds s_min hs_lt).1,
    ?_, ?_, ?_, ?_⟩
  · rw [← iterShortcut_add, Nat.add_comm s_min S, iterShortcut_add, hcyc]
  · intro p hp1 hpS heq
    have h1 : iterShortcut ((S - s_min) + p) (iterShortcut s_min x₀) =
        iterShortcut (S - s_min) (iterShortcut s_min x₀) := by rw [Nat.add_comm, iterShortcut_add, heq]
    have hleft : iterShortcut ((S - s_min) + p) (iterShortcut s_min x₀) = iterShortcut p x₀ := by
      rw [← iterShortcut_add, show s_min + (S - s_min + p) = S + p by omega, iterShortcut_add, hcyc]
    have hright : iterShortcut (S - s_min) (iterShortcut s_min x₀) = x₀ := by
      rw [← iterShortcut_add, show s_min + (S - s_min) = S by omega, hcyc]
    rw [hleft, hright] at h1; exact hprim p hp1 hpS h1
  · intro t
    conv_rhs => rw [← iterShortcut_add, iterShortcut_mod_period hS hcyc]
    exact hs_min ((s_min + t) % S) (Finset.mem_range.mpr (Nat.mod_lt _ hS))
  · intro t _
    rw [← iterShortcut_add, iterShortcut_mod_period hS hcyc]
    exact (hbounds ((s_min + t) % S) (Nat.mod_lt _ hS)).2

private lemma list_getD_eq_getElem_bool : ∀ (l : List Bool) {i : ℕ} (hi : i < l.length), l.getD i false = l[i]
  | [], _, hi => by simp at hi
  | a :: t, 0, _ => by simp
  | a :: t, i + 1, hi => by simp only [List.length_cons] at hi; simpa using list_getD_eq_getElem_bool t (by omega)

private lemma parityVec_getElem : ∀ (k y j : ℕ) (hj : j < (parityVec k y).length),
    (parityVec k y)[j] = (iterShortcut j y % 2 == 1)
  | 0, _, _, hj => by simp [parityVec] at hj
  | k + 1, y, 0, _ => by simp [parityVec, iterShortcut]
  | k + 1, y, j + 1, hj => by
      simp only [parityVec, List.getElem_cons_succ]
      rw [parityVec_getElem k (shortcutStep y) j (by simpa [parityVec_length] using hj),
        Nat.add_comm j 1, iterShortcut_add]; rfl

private lemma cyclicSubword_parityVec_eq {S x_min s k : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x_min = x_min) :
    cyclicSubword (parityVec S x_min) s k = parityVec k (iterShortcut s x_min) := by
  refine List.ext_getElem (by rw [cyclicSubword_length, parityVec_length]) fun j hj1 hj2 => ?_
  have hL : cyclicSubword (parityVec S x_min) s k =
      (List.range k).map fun i => wordAt (parityVec S x_min) ((s + i) % S) := by
    simp [cyclicSubword, parityVec_length]
  simp only [hL, List.getElem_map, List.getElem_range]
  rw [wordAt_parityVec S x_min ((s + j) % S) (Nat.mod_lt _ hS),
    parityVec_getElem k (iterShortcut s x_min) j hj2,
    ← iterShortcut_mod_period hS hcyc, ← iterShortcut_add]

private lemma finOnesPrefix_parityVec_eq :
    ∀ {k t : ℕ}, t ≤ k → ∀ y : ℕ,
      finOnesPrefix t (fun i : Fin k => (parityVec k y).getD i.1 false) =
        shortcutOnes (parityVec t y)
  | 0, t, ht, y => by
      have ht0 : t = 0 := by omega
      subst ht0; simp [finOnesPrefix, parityVec, shortcutOnes]
  | k + 1, 0, _, y => by simp [finOnesPrefix, parityVec, shortcutOnes]
  | k + 1, t + 1, _, y => by
      let u : Fin (k + 1) → Bool := fun i => (parityVec (k + 1) y).getD i.1 false
      have hsucc := finOnesPrefix_succ_tail u t
      have htail : (fun i : Fin k => u i.succ) =
          (fun i : Fin k => (parityVec k (shortcutStep y)).getD i.1 false) := by
        funext i; dsimp [u, parityVec]; simp
      have hu0 : u 0 = (y % 2 == 1) := by dsimp [u, parityVec]; simp
      change finOnesPrefix (t + 1) u = shortcutOnes (parityVec (t + 1) y)
      rw [hsucc, htail, hu0, finOnesPrefix_parityVec_eq (by omega) (shortcutStep y)]
      simp [parityVec, shortcutOnes]

private lemma sum_range_shortcutOnes (t y : ℕ) :
    (∑ j ∈ Finset.range t, if iterShortcut j y % 2 == 1 then (1 : ℝ) else 0) =
      (shortcutOnes (parityVec t y) : ℝ) := by
  induction t generalizing y with
  | zero => simp [parityVec, shortcutOnes]
  | succ t ih =>
      rw [Finset.sum_range_succ']
      have h0 : iterShortcut 0 y = y := rfl
      have hs : ∀ j : ℕ, iterShortcut (j + 1) y = iterShortcut j (shortcutStep y) := fun j => by
        rw [Nat.add_comm j 1, iterShortcut_add]; rfl
      simp_rw [h0, hs, ih (shortcutStep y), parityVec, shortcutOnes]
      (cases (y % 2 == 1) <;> simp); ring

/-! ## 2. Telescoping Subword Strip Confinement & Tube-Matrix Exclusion -/

private lemma log_three_gt_1093 : (1093 / 1000 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3))
  rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at hlog; linarith

private lemma parityVec_telescoping_inFixedStrip {x_min y₀ k : ℕ} {ρ η : ℝ}
    (hx3 : 3 ≤ x_min) (_hρ : 1 ≤ ρ) (hη : 0 < η)
    (hy_lo : x_min ≤ y₀) (hy_hi : (y₀ : ℝ) ≤ ρ * (x_min : ℝ))
    (horb : ∀ j : ℕ, x_min ≤ iterShortcut j y₀ ∧ (iterShortcut j y₀ : ℝ) ≤ ρ * (x_min : ℝ))
    (hk_gap : (k : ℝ) / (3 * (x_min : ℝ)) < η) :
    let a_y := -Real.log ((y₀ : ℝ) / (x_min : ℝ)) / Real.log 3;
    -Real.log ρ / Real.log 3 ≤ a_y ∧ a_y ≤ 0 ∧
    inFixedStrip (Real.log 2 / Real.log 3) (a_y - η) (Real.log ρ / Real.log 3 + 2 * η) k
      (fun i : Fin k => (parityVec k y₀).getD i.1 false) := by
  intro a_y
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hy0_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hratio_ge1 : (1 : ℝ) ≤ (y₀ : ℝ) / (x_min : ℝ) := (one_le_div hx_pos).mpr (by exact_mod_cast hy_lo)
  have hratio_leρ : (y₀ : ℝ) / (x_min : ℝ) ≤ ρ := (div_le_iff₀ hx_pos).mpr hy_hi
  have ha_lo : -Real.log ρ / Real.log 3 ≤ a_y :=
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) hratio_leρ)) hlog3_pos.le
  have ha_hi : a_y ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hratio_ge1)) hlog3_pos.le
  refine ⟨ha_lo, ha_hi, fun t ht => ?_⟩
  rw [finOnesPrefix_parityVec_eq ht y₀]
  let f : ℕ → ℝ := fun j =>
    Real.log (iterShortcut (j + 1) y₀ : ℝ) - Real.log (iterShortcut j y₀ : ℝ) + Real.log 2 -
      (if iterShortcut j y₀ % 2 == 1 then Real.log 3 else 0)
  have hstep_bd : ∀ j : ℕ, 0 ≤ f j ∧ f j ≤ 1 / (3 * (x_min : ℝ)) := fun j => by
    let y := iterShortcut j y₀
    have hy_ge : x_min ≤ y := (horb j).1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    dsimp [f]; rw [iterShortcut_succ_right j y₀]
    change 0 ≤ Real.log (shortcutStep y : ℝ) - Real.log (y : ℝ) + Real.log 2 - (if y % 2 == 1 then Real.log 3 else 0) ∧
      Real.log (shortcutStep y : ℝ) - Real.log (y : ℝ) + Real.log 2 - (if y % 2 == 1 then Real.log 3 else 0) ≤ 1 / (3 * (x_min : ℝ))
    by_cases hodd : y % 2 = 1
    · have hbeq : (y % 2 == 1) = true := by simp [hodd]
      simp only [hbeq, ↓reduceIte]
      have hsc_pos : (0 : ℝ) < (shortcutStep y : ℝ) := by
        exact_mod_cast (show 1 ≤ shortcutStep y by unfold shortcutStep; simp [hodd]; omega)
      have hsc2 : (2 : ℝ) * (shortcutStep y : ℝ) = 3 * (y : ℝ) + 1 := by
        unfold shortcutStep; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]
        exact_mod_cast (show 2 * ((3 * y + 1) / 2) = 3 * y + 1 by omega)
      have harg : (2 : ℝ) * (shortcutStep y : ℝ) / (3 * (y : ℝ)) = 1 + 1 / (3 * (y : ℝ)) := by
        rw [hsc2]; field_simp [hy_pos.ne']
      have hlog_eq : Real.log (shortcutStep y : ℝ) - Real.log (y : ℝ) + Real.log 2 - Real.log 3 =
          Real.log (1 + 1 / (3 * (y : ℝ))) := by
        rw [← harg, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) hsc_pos.ne', Real.log_mul (by norm_num) hy_pos.ne']; ring
      rw [hlog_eq]
      exact ⟨Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (3 * (y : ℝ)) by positivity]),
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (y : ℝ)))] :
          Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ))).trans
          (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hy_ge) (by norm_num)))⟩
    · have hbeq : (y % 2 == 1) = false := by cases hm : y % 2 <;> [rfl; exact absurd (show y % 2 = 1 by omega) hodd]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hsc_pos : (0 : ℝ) < (shortcutStep y : ℝ) := by
        exact_mod_cast (show 1 ≤ shortcutStep y by unfold shortcutStep; simp [show y % 2 = 0 by omega]; omega)
      have hsc2 : (2 : ℝ) * (shortcutStep y : ℝ) = (y : ℝ) := by
        unfold shortcutStep; simp only [show y % 2 = 0 by omega, ↓reduceIte]
        exact_mod_cast (show 2 * (y / 2) = y by omega)
      have hlog_eq : Real.log (shortcutStep y : ℝ) - Real.log (y : ℝ) + Real.log 2 = 0 := by
        have hmul := congrArg Real.log hsc2
        rw [Real.log_mul (by norm_num) hsc_pos.ne'] at hmul; linarith
      rw [hlog_eq]; exact ⟨le_rfl, by positivity⟩
  have hsum_lo : 0 ≤ ∑ j ∈ Finset.range t, f j := Finset.sum_nonneg fun j _ => (hstep_bd j).1
  have hsum_hi : ∑ j ∈ Finset.range t, f j ≤ (t : ℝ) / (3 * (x_min : ℝ)) := by
    calc ∑ j ∈ Finset.range t, f j
        ≤ ∑ _j ∈ Finset.range t, (1 / (3 * (x_min : ℝ))) :=
          Finset.sum_le_sum fun j _ => (hstep_bd j).2
      _ = (t : ℝ) / (3 * (x_min : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_eval : ∑ j ∈ Finset.range t, f j =
      Real.log (iterShortcut t y₀ : ℝ) - Real.log (y₀ : ℝ) + (t : ℝ) * Real.log 2 -
        (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 := by
    have htel : ∑ j ∈ Finset.range t,
        (Real.log (iterShortcut (j + 1) y₀ : ℝ) - Real.log (iterShortcut j y₀ : ℝ)) =
        Real.log (iterShortcut t y₀ : ℝ) - Real.log (y₀ : ℝ) :=
      Finset.sum_range_sub (fun j => Real.log (iterShortcut j y₀ : ℝ)) t
    have hones : ∑ j ∈ Finset.range t, (if iterShortcut j y₀ % 2 == 1 then Real.log 3 else 0) =
        (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 := by
      calc ∑ j ∈ Finset.range t, (if iterShortcut j y₀ % 2 == 1 then Real.log 3 else 0)
          = ∑ j ∈ Finset.range t, ((if iterShortcut j y₀ % 2 == 1 then (1 : ℝ) else 0) * Real.log 3) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases (iterShortcut j y₀ % 2 == 1) <;> simp
        _ = (∑ j ∈ Finset.range t, if iterShortcut j y₀ % 2 == 1 then (1 : ℝ) else 0) * Real.log 3 := by
            rw [← Finset.sum_mul]
        _ = (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 := by rw [sum_range_shortcutOnes]
    have hsplit : ∑ j ∈ Finset.range t, f j =
        (∑ j ∈ Finset.range t, (Real.log (iterShortcut (j + 1) y₀ : ℝ) - Real.log (iterShortcut j y₀ : ℝ))) +
        (∑ _j ∈ Finset.range t, Real.log 2) -
        (∑ j ∈ Finset.range t, if iterShortcut j y₀ % 2 == 1 then Real.log 3 else 0) := by
      dsimp [f]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, htel, hones, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hyt_pos : (0 : ℝ) < (iterShortcut t y₀ : ℝ) := by
    have : 1 ≤ iterShortcut t y₀ := le_trans (by omega) (horb t).1; exact_mod_cast this
  have hlog_diff : Real.log (iterShortcut t y₀ : ℝ) - Real.log (y₀ : ℝ) =
      Real.log ((iterShortcut t y₀ : ℝ) / (x_min : ℝ)) - Real.log ((y₀ : ℝ) / (x_min : ℝ)) := by
    rw [Real.log_div hyt_pos.ne' hx_pos.ne', Real.log_div hy0_pos.ne' hx_pos.ne']; ring
  have hyt_lo : 0 ≤ Real.log ((iterShortcut t y₀ : ℝ) / (x_min : ℝ)) :=
    Real.log_nonneg ((one_le_div hx_pos).mpr (by exact_mod_cast (horb t).1))
  have hyt_hi : Real.log ((iterShortcut t y₀ : ℝ) / (x_min : ℝ)) ≤ Real.log ρ :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hx_pos).mpr (horb t).2)
  have ht_gap : (t : ℝ) / (3 * (x_min : ℝ)) ≤ η * Real.log 3 := by
    have := div_le_div_of_nonneg_right (by exact_mod_cast ht : (t : ℝ) ≤ k) (by positivity : 0 ≤ 3 * (x_min : ℝ))
    linarith [mul_lt_mul_of_pos_left (lt_trans (by norm_num : (1 : ℝ) < 1093 / 1000) log_three_gt_1093) hη]
  have hmul_lo : (a_y - η + (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 ≤
      (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 := by
    have hlt1 : (a_y + (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 =
        -Real.log ((y₀ : ℝ) / (x_min : ℝ)) + (t : ℝ) * Real.log 2 := by dsimp [a_y]; field_simp [hlog3_pos.ne']
    linarith [hsum_eval, hsum_hi, hlog_diff]
  have hmul_hi : (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 ≤
      ((a_y - η) + (Real.log ρ / Real.log 3 + 2 * η) + (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 := by
    have heq : ((a_y - η) + (Real.log ρ / Real.log 3 + 2 * η) + (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 =
        -Real.log ((y₀ : ℝ) / (x_min : ℝ)) + Real.log ρ + η * Real.log 3 + (t : ℝ) * Real.log 2 := by
      dsimp [a_y]; field_simp [hlog3_pos.ne']; ring
    rw [heq]; linarith [hsum_eval, hsum_lo, hlog_diff, mul_nonneg hη.le hlog3_pos.le]
  exact ⟨le_of_mul_le_mul_right (by linarith) hlog3_pos, le_of_mul_le_mul_right (by linarith) hlog3_pos⟩

/-- **General Tube-Matrix Polynomial-`x_min` All-Slice Spread Exclusion (`Track 51B`):**
For any rational tube grid `(W, up, dn, r)` (`W < 128`, `1 ≤ up + dn`, `1 ≤ r`) whose
sound `r`-step row maximum `F = (iterTubeTree W up dn r (initTubeTree W)).foldMax` satisfies
`(F : ℝ) ^ K < (2 : ℝ) ^ r` (`1 ≤ K`, `0 < C_poly`) and whose tube width accommodates spread
`ρ ≥ 1`, every sufficiently large primitive shortcut cycle (`S ≥ S₀`) violates spread
`x_max ≤ ρ * x_low` across **every** slice. -/
theorem tube_matrix_poly_xmin_spread_exclusion
    (W up dn r F : ℕ) (hW : W < 128) (hupdn : 1 ≤ up + dn) (hr : 1 ≤ r)
    (hF_bd : (iterTubeTree W up dn r (initTubeTree W)).foldMax ≤ F)
    (K C_poly ρ : ℝ) (hK : 1 ≤ K) (hC : 0 < C_poly) (hρ : 1 ≤ ρ)
    (hfit : ((up + dn : ℕ) : ℝ) * (Real.log ρ / Real.log 3) +
      (r : ℝ) * |((up + dn : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (dn : ℝ)| < (W + 1 : ℝ))
    (hpow_lt : (F : ℝ) ^ K < (2 : ℝ) ^ (r : ℝ)) :
    ∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
      S₀ ≤ S → 1 ≤ S → 3 ≤ x_low →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_low : ℝ) ≤ C_poly * (S : ℝ) ^ K →
      (x_max : ℝ) ≤ ρ * (x_low : ℝ) → False := by
  let qR : ℝ := ((up + dn : ℕ) : ℝ)
  have hq_pos : 0 < qR := by dsimp [qR]; exact_mod_cast hupdn
  let err_r : ℝ := (r : ℝ) * |qR * (Real.log 2 / Real.log 3) - (dn : ℝ)|
  let gap_W : ℝ := (W + 1 : ℝ) - (qR * (Real.log ρ / Real.log 3) + err_r)
  have hgap_pos : 0 < gap_W := by dsimp [gap_W, qR, err_r]; linarith
  let ε_s : ℝ := gap_W / (4 * qR)
  let η : ℝ := gap_W / (4 * qR)
  have hε_pos : 0 < ε_s := by positivity
  have hη_pos : 0 < η := by positivity
  let W_0 : ℝ := Real.log ρ / Real.log 3
  let W_strip : ℝ := W_0 + 2 * η + ε_s
  have hW0_nn : 0 ≤ W_0 := div_nonneg (Real.log_nonneg hρ) (Real.log_pos (by norm_num)).le
  have hW_strip_nn : 0 ≤ W_strip := by dsimp [W_strip]; linarith
  have hfit_strip : qR * W_strip + err_r < (W + 1 : ℝ) := by
    have hmul : qR * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by
      dsimp [η, ε_s]; field_simp [hq_pos.ne']; ring
    dsimp [W_strip, W_0]
    nlinarith [mul_add qR W_0 (2 * η + ε_s)]
  let N_buck : ℕ := Nat.floor ((W_0 + η) / ε_s) + 1
  obtain ⟨S_gap, hS_gap⟩ :=
    beatty_strip_branching_and_superlinear_gap_bootstrap.2.2 ρ (η / 2) hρ (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let B_lead : ℝ := 4 * ρ * C_poly + 4
  have hB_pos : 1 ≤ B_lead := by dsimp [B_lead]; nlinarith [mul_pos (by linarith : 0 < ρ) hC]
  have hF_asymp : ∃ S_bound : ℕ, 2 ≤ S_bound ∧ ∀ S : ℕ, S_bound ≤ S →
      (K * Real.log (S : ℝ) + Real.log B_lead) / Real.log 2 + 1 ≤ (S : ℝ) ∧
      (N_buck : ℝ) * (2 : ℝ) ^ r < (S : ℝ) ∧
      ((N_buck : ℝ) * (2 : ℝ) ^ r * ((max F 1 : ℝ) *
        (F : ℝ) ^ ((K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2)))) < (S : ℝ) := by
    have hK_pos : 0 < K := by linarith
    have hlogB_nn : 0 ≤ Real.log B_lead := Real.log_nonneg hB_pos
    let L₀ : ℝ := Real.log B_lead / Real.log 2 + 1
    let C₁ : ℝ := 2 * K / Real.log 2
    have hL0_nn : 0 ≤ L₀ := by dsimp [L₀]; positivity
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    obtain ⟨S₁, hS1⟩ := exists_nat_ge ((2 * C₁ + 1) ^ 2 + 2 * L₀ + 4)
    have hk_le_S : ∀ S : ℕ, max (S₁ + 1) 2 ≤ S →
        (K * Real.log (S : ℝ) + Real.log B_lead) / Real.log 2 + 1 ≤ (S : ℝ) := by
      intro S hS_ge
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      have hSR_ge : (2 * C₁ + 1) ^ 2 + 2 * L₀ + 4 ≤ (S : ℝ) :=
        le_trans hS1 (by exact_mod_cast (by omega : S₁ ≤ S))
      have hsqrt_le : C₁ * Real.sqrt (S : ℝ) ≤ (S : ℝ) / 2 := by
        have hsqrt_ge : 2 * C₁ + 1 ≤ Real.sqrt (S : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₁ + 1)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) := Real.mul_self_sqrt hS_pos.le
        nlinarith [Real.sqrt_nonneg (S : ℝ), hC1_nn]
      have hlog_half : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
        have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hS_pos)
        have h2 : Real.log (S : ℝ) = 2 * Real.log (Real.sqrt (S : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hS_pos]; ring
        linarith
      have h1 : (K * Real.log (S : ℝ) + Real.log B_lead) / Real.log 2 + 1 =
          (K / Real.log 2) * Real.log (S : ℝ) + L₀ := by dsimp [L₀]; ring
      rw [h1]
      have h2 : (K / Real.log 2) * Real.log (S : ℝ) ≤ C₁ * Real.sqrt (S : ℝ) := by
        calc (K / Real.log 2) * Real.log (S : ℝ)
            ≤ (K / Real.log 2) * (2 * Real.sqrt (S : ℝ)) := mul_le_mul_of_nonneg_left hlog_half (by positivity)
          _ = C₁ * Real.sqrt (S : ℝ) := by dsimp [C₁]; ring
      have hL0_le : L₀ ≤ (S : ℝ) / 2 := by have := sq_nonneg (2 * C₁ + 1); linarith
      linarith
    rcases eq_or_lt_of_le (Nat.zero_le F) with hF0 | hF_pos
    · refine ⟨max (S₁ + 1) (N_buck * 2 ^ r + 2), by omega, fun S hS_ge =>
        ⟨hk_le_S S (max_le (le_trans (le_max_left _ _) hS_ge)
          (by have := le_trans (le_max_right _ _) hS_ge; omega)), ?_, ?_⟩⟩
      · have hS_big : N_buck * 2 ^ r + 2 ≤ S := le_trans (le_max_right _ _) hS_ge
        exact_mod_cast (by omega : N_buck * 2 ^ r < S)
      · have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
        have hS2 : 2 ≤ S := by have := le_trans (le_max_right _ _) hS_ge; omega
        have heq0 : (F : ℝ) = 0 := by exact_mod_cast hF0.symm
        have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast hS2)
        have hpow_ne : (K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2) ≠ 0 :=
          (div_pos (by positivity) (by positivity)).ne'
        rw [heq0, Real.zero_rpow hpow_ne, mul_zero, mul_zero]; exact hS_pos
    · have hFR_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
      have hF_ge1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF_pos
      let θ : ℝ := K * Real.log (F : ℝ) / ((r : ℝ) * Real.log 2)
      have hθ_lt1 : θ < 1 := by
        have hlog_pow : Real.log ((F : ℝ) ^ K) < Real.log ((2 : ℝ) ^ (r : ℝ)) :=
          Real.log_lt_log (Real.rpow_pos_of_pos hFR_pos K) hpow_lt
        rw [Real.log_rpow hFR_pos, Real.log_rpow (by norm_num)] at hlog_pow
        exact (div_lt_one (by positivity)).mpr (by linarith)
      let C_F : ℝ := Real.exp (Real.log (F : ℝ) * Real.log B_lead / ((r : ℝ) * Real.log 2))
      let M_all : ℝ := (N_buck : ℝ) * (2 : ℝ) ^ r * ((max F 1 : ℝ) * C_F) + 1
      have hM_nn : 0 ≤ (N_buck : ℝ) * (2 : ℝ) ^ r * ((max F 1 : ℝ) * C_F) := by positivity
      have hM_ge1 : 1 ≤ M_all := by dsimp [M_all]; linarith
      let d_exp : ℕ := Nat.ceil (1 / (1 - θ)) + 1
      have hd_pos : 0 < (d_exp : ℝ) := by dsimp [d_exp]; positivity
      have hd_inv : (1 : ℝ) / (d_exp : ℝ) ≤ 1 - θ := by
        have h1mt : 0 < 1 - θ := by linarith
        have hceil : 1 / (1 - θ) ≤ (d_exp : ℝ) := by
          have hnc : 1 / (1 - θ) ≤ (Nat.ceil (1 / (1 - θ)) : ℝ) := Nat.le_ceil _
          dsimp [d_exp]; push_cast; linarith
        exact (div_le_iff₀ hd_pos).mpr (by
          have hm := mul_le_mul_of_nonneg_left hceil h1mt.le
          rw [mul_div_cancel₀ _ h1mt.ne'] at hm; linarith)
      obtain ⟨S₂, hS2⟩ := exists_nat_ge (M_all ^ d_exp + (N_buck : ℝ) * (2 : ℝ) ^ r + 2)
      refine ⟨max (max (S₁ + 1) 2) S₂, le_trans (le_max_right _ _) (le_max_left _ _), fun S hS_ge => ?_⟩
      have hS2_le : S₂ ≤ S := le_trans (le_max_right _ _) hS_ge
      have hNb_lt : (N_buck : ℝ) * (2 : ℝ) ^ r < (S : ℝ) := by
        have hMnn : 0 ≤ M_all ^ d_exp := by positivity
        linarith [le_trans hS2 (show (S₂ : ℝ) ≤ (S : ℝ) from by exact_mod_cast hS2_le)]
      refine ⟨hk_le_S S (le_trans (le_max_left _ _) hS_ge), hNb_lt, ?_⟩
      have hSR_ge2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 2 ≤ S)
      have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
      have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by linarith
      have hF_split : (F : ℝ) ^ ((K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2)) =
          C_F * (S : ℝ) ^ θ := by
        rw [Real.rpow_def_of_pos hFR_pos, Real.rpow_def_of_pos hS_pos]
        have harg : Real.log (F : ℝ) * ((K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2)) =
            Real.log (F : ℝ) * Real.log B_lead / ((r : ℝ) * Real.log 2) + θ * Real.log (S : ℝ) := by
          dsimp [θ]; field_simp [hr_posR.ne', hlog2_pos.ne']; ring
        rw [harg, Real.exp_add, mul_comm (θ) (Real.log (S : ℝ))]
      rw [hF_split]
      have hM_le_pow : M_all ≤ (S : ℝ) ^ (1 - θ) := by
        have hM_pow : M_all ≤ (S : ℝ) ^ ((1 : ℝ) / (d_exp : ℝ)) := by
          have hSd : M_all ^ d_exp ≤ (S : ℝ) := by
            have hnn : 0 ≤ (N_buck : ℝ) * (2 : ℝ) ^ r := by positivity
            have := le_trans hS2 (show (S₂ : ℝ) ≤ (S : ℝ) from by exact_mod_cast hS2_le); linarith
          have hrp := Real.rpow_le_rpow (by positivity) hSd (by positivity : (0 : ℝ) ≤ 1 / (d_exp : ℝ))
          rw [← Real.rpow_natCast M_all d_exp, ← Real.rpow_mul (by positivity)] at hrp
          have hdne : (d_exp : ℝ) ≠ 0 := hd_pos.ne'
          simpa [hdne] using hrp
        exact hM_pow.trans (Real.rpow_le_rpow_of_exponent_le hS_ge1 hd_inv)
      have hmul_S : M_all * (S : ℝ) ^ θ ≤ (S : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hM_le_pow (Real.rpow_pos_of_pos hS_pos θ).le
        have h2 : (S : ℝ) ^ (1 - θ) * (S : ℝ) ^ θ = (S : ℝ) := by
          rw [← Real.rpow_add hS_pos]; norm_num
        linarith
      have hSθ_pos : 0 < (S : ℝ) ^ θ := Real.rpow_pos_of_pos hS_pos θ
      have hstep : (N_buck : ℝ) * (2 : ℝ) ^ r * ((max F 1 : ℝ) * (C_F * (S : ℝ) ^ θ)) =
          (M_all - 1) * (S : ℝ) ^ θ := by dsimp [M_all]; ring
      rw [hstep]
      linarith
  obtain ⟨S_bound, hSb2, hS_asymp⟩ := hF_asymp
  refine ⟨max S_gap S_bound, fun S x₀ x_low x_max hS_ge hS hx_low hcyc0 hprim0 hbounds hx_lo hx_sp => ?_⟩
  obtain ⟨x_min, hxlow_min, hx_min3, hcyc_min, hprim_min, hmin_all, hmax_all⟩ :=
    cycle_rotate_to_min_preserves_spread S x₀ x_low x_max hS hx_low hcyc0 hprim0 hbounds
  have hspread_min : (x_max : ℝ) ≤ ρ * (x_min : ℝ) :=
    hx_sp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxlow_min) (by linarith))
  have hS_gap_bd := (hS_gap S x_min x_max (le_trans (le_max_left _ _) hS_ge) hS hx_min3
    hcyc_min hprim_min hmin_all hmax_all hspread_min).1
  have hS_ge_Sb : S_bound ≤ S := le_trans (le_max_right _ _) hS_ge
  have hx_box : ∀ s < S, iterShortcut s x_min < 2 * (x_max + 1) := fun s hs => by
    have := hmax_all s hs; omega
  have hx_max_ge : 3 ≤ x_max := le_trans hx_min3 (hmax_all 0 hS)
  have hpoly_box := (poly_box_two_sided_log_discrepancy_and_no_repeat S x_min (x_max + 1)
    hS hx_min3 hcyc_min hprim_min hx_box).2
  set k := Nat.log 2 (2 * (x_max + 1)) + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have h2k : (2 : ℝ) ^ (k - 1) ≤ B_lead * (S : ℝ) ^ K := by
    have hnat : 2 ^ Nat.log 2 (2 * (x_max + 1)) ≤ 2 * (x_max + 1) :=
      Nat.pow_log_le_self 2 (by omega)
    have hnatR : (2 : ℝ) ^ (k - 1) ≤ 2 * ((x_max : ℝ) + 1) := by
      have : (2 ^ (k - 1) : ℕ) ≤ 2 * (x_max + 1) := by simpa [k] using hnat
      exact_mod_cast this
    have hxK : (x_max : ℝ) ≤ ρ * C_poly * (S : ℝ) ^ K :=
      (hx_sp.trans (mul_le_mul_of_nonneg_left hx_lo (by linarith))).trans_eq (mul_assoc _ _ _).symm
    have hSK1 : (1 : ℝ) ≤ (S : ℝ) ^ K := Real.one_le_rpow (by exact_mod_cast hS) (by linarith)
    dsimp [B_lead]; nlinarith
  have hk_log : (k : ℝ) ≤ (K * Real.log (S : ℝ) + Real.log B_lead) / Real.log 2 + 1 := by
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hl := Real.log_le_log (by positivity) h2k
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS_pos K).ne',
      Real.log_rpow hS_pos, show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk1]; norm_num] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog2_pos.le
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_comm (Real.log B_lead)] at hdiv; linarith
  have hk_le_S : k ≤ S := by exact_mod_cast hk_log.trans (hS_asymp S hS_ge_Sb).1
  have hk_gap : (k : ℝ) / (3 * (x_min : ℝ)) < η := by
    have h1 : (k : ℝ) / (3 * (x_min : ℝ)) ≤ (S : ℝ) / (3 * (x_min : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk_le_S) (by positivity)
    have h2 : (S : ℝ) / (3 * (x_min : ℝ)) < η := by rw [mul_div_assoc] at hS_gap_bd; linarith
    linarith
  let w := parityVec S x_min
  let toFun : List Bool → Fin k → Bool := fun l i => l.getD i.1 false
  let Img := (Finset.range S).image (fun s => cyclicSubword w s k)
  let U : Finset (Fin k → Bool) :=
    (Finset.range N_buck).biUnion fun j =>
      Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k)
  have hImg_card : Img.card = S := by
    simpa [Img, w, cyclicFactorComplexity, parityVec_length] using hpoly_box
  have hinj : Set.InjOn toFun (Img : Set (List Bool)) := by
    intro l₁ hl1 l₂ hl2 heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl1) with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl2) with ⟨s₂, _, rfl⟩
    refine List.ext_getElem (by rw [cyclicSubword_length, cyclicSubword_length]) fun i hi1 hi2 => ?_
    have hi : i < k := by simpa [cyclicSubword_length] using hi1
    have hpt := congrFun heq ⟨i, hi⟩
    dsimp [toFun] at hpt
    rwa [list_getD_eq_getElem_bool _ hi1, list_getD_eq_getElem_bool _ hi2] at hpt
  have hmaps : Set.MapsTo toFun (Img : Set (List Bool)) (U : Set (Fin k → Bool)) := by
    intro l hl
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨s, hs, rfl⟩
    let y₀ := iterShortcut s x_min
    have horb : ∀ j : ℕ, x_min ≤ iterShortcut j y₀ ∧ (iterShortcut j y₀ : ℝ) ≤ ρ * (x_min : ℝ) :=
      fun j => by
        dsimp [y₀]; rw [← iterShortcut_add]; refine ⟨hmin_all _, ?_⟩
        rw [iterShortcut_mod_period hS hcyc_min]
        exact (by exact_mod_cast hmax_all _ (Nat.mod_lt _ hS) : (iterShortcut _ x_min : ℝ) ≤ x_max).trans hspread_min
    have hstrip := parityVec_telescoping_inFixedStrip (y₀ := y₀) hx_min3 hρ hη_pos
      ((horb 0).1 : x_min ≤ y₀) ((horb 0).2 : (y₀ : ℝ) ≤ ρ * (x_min : ℝ)) horb hk_gap
    have heq_sub : toFun (cyclicSubword w s k) = fun i : Fin k => (parityVec k y₀).getD i.1 false := by
      ext i; dsimp [toFun, w, y₀]; rw [cyclicSubword_parityVec_eq hS hcyc_min]
    rw [Finset.mem_coe, heq_sub, Finset.mem_biUnion]; set a_y := -Real.log ((y₀ : ℝ) / (x_min : ℝ)) / Real.log 3
    have ha_y_range : -W_0 ≤ a_y ∧ a_y ≤ 0 := by dsimp [W_0]; rw [← neg_div]; exact ⟨hstrip.1, hstrip.2.1⟩
    set j := Nat.floor (-(a_y - η) / ε_s); have hneg_nn : 0 ≤ -(a_y - η) := by linarith
    have hj_lt : j < N_buck := by
      dsimp [j, N_buck]
      have := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : -(a_y - η) ≤ W_0 + η) hε_pos.le); omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩⟩
    have hj_lo : (j : ℝ) * ε_s ≤ -(a_y - η) := (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg hneg_nn hε_pos.le))
    have hj_hi : -(a_y - η) < ((j : ℝ) + 1) * ε_s := (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one _)
    have hsub := hstrip.2.2 t ht
    have hj_hi' : -(↑j + 1) * ε_s < a_y - η := by rw [neg_mul]; linarith
    have hj_lo' : a_y - η ≤ -(↑j + 1) * ε_s + ε_s := by rw [show -(↑j + 1 : ℝ) * ε_s + ε_s = -(↑j * ε_s) by ring]; linarith
    refine ⟨by linarith [hsub.1, hj_hi'], ?_⟩
    dsimp [W_strip, W_0]; linarith [hsub.2, hj_lo']
  have hcard_le : S ≤ U.card := by rw [← hImg_card]; exact Finset.card_le_card_of_injOn toFun hmaps hinj
  have hU_card : (U.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ r * (F : ℝ) ^ (k / r) := by
    have hrow : ∀ j ∈ Finset.range N_buck,
        (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k)).card ≤
          2 ^ r * F ^ (k / r) := fun j _ =>
      (fixedStrip_tube_card_bound hW hr _ W_strip hW_strip_nn hfit_strip).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_bd _))
    have hnat : U.card ≤ N_buck * (2 ^ r * F ^ (k / r)) :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum hrow).trans (by simp))
    linarith [(by exact_mod_cast hnat : (U.card : ℝ) ≤ (N_buck : ℝ) * ((2 : ℝ) ^ r * (F : ℝ) ^ (k / r)))]
  have hFk_le : (N_buck : ℝ) * (2 : ℝ) ^ r * (F : ℝ) ^ (k / r) < (S : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le F) with hF0 | hF_pos
    · rw [(by exact_mod_cast hF0.symm : (F : ℝ) = 0)]
      by_cases hkr0 : k / r = 0
      · rw [hkr0, pow_zero, mul_one]; exact (hS_asymp S hS_ge_Sb).2.1
      · rw [zero_pow hkr0, mul_zero]; exact_mod_cast hS
    · have hFR_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
      have hF_ge1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF_pos
      have hkr_le : ((k / r : ℕ) : ℝ) ≤ (K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2) + 1 := by
        have hnat : ((k / r : ℕ) : ℝ) ≤ (k : ℝ) / (r : ℝ) := (le_div_iff₀ hr_posR).mpr (by exact_mod_cast Nat.div_mul_le_self k r)
        have hdiv : ((k : ℝ) - 1) / (r : ℝ) ≤ (K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2) := by
          have h2 := div_le_div_of_nonneg_right (by linarith : (k : ℝ) - 1 ≤ (K * Real.log (S : ℝ) + Real.log B_lead) / Real.log 2) hr_posR.le
          rwa [div_div, mul_comm (Real.log 2) (r : ℝ)] at h2
        have h1r : (1 : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_posR).mpr (by exact_mod_cast hr)
        linarith [show (k : ℝ) / (r : ℝ) = ((k : ℝ) - 1) / (r : ℝ) + 1 / (r : ℝ) by ring]
      have hFk_r : (F : ℝ) ^ (k / r) ≤ (max F 1 : ℝ) * (F : ℝ) ^ ((K * Real.log (S : ℝ) + Real.log B_lead) / ((r : ℝ) * Real.log 2)) := by
        rw [← Real.rpow_natCast (F : ℝ) (k / r)]
        exact (Real.rpow_le_rpow_of_exponent_le hF_ge1 hkr_le).trans (by
          rw [Real.rpow_add hFR_pos, Real.rpow_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left F 1) (Real.rpow_nonneg hFR_pos.le _))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hFk_r (by positivity)) (hS_asymp S hS_ge_Sb).2.2
  have hS_R : (S : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard_le
  linarith

/-! ## 3. Unconditional Wu `κ = 9` All-Slice Upgrade & `κ = 1 + ε` `53/10` Zig-Zag Collapse -/

private lemma err_65_41_bound :
    |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 1056 / 100000 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2_65_split : (65 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have h3_41_eq : (41 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 41) := by rw [Real.log_pow]; push_cast; ring
  have h65_pos : 0 < (65 : ℝ) * (Real.log 2 / Real.log 3) - 41 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33)
    have hdiv := (lt_div_iff₀ hlog3_pos).mpr (by linarith : (41 : ℝ) * Real.log 3 < 65 * Real.log 2)
    rw [mul_div_assoc] at hdiv; linarith
  have hmul : 65 * Real.log 2 - 41 * Real.log 3 < 1153 / 100000 := by
    have hr : ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) / (3 : ℝ) ^ 41 - 1 < 1153 / 100000 := by norm_num
    have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) (by positivity : (0 : ℝ) < (3 : ℝ) ^ 41))
    rw [Real.log_div (by positivity) (by positivity), ← h2_65_split, ← h3_41_eq] at hl; linarith
  have hdiv : 65 * (Real.log 2 / Real.log 3) - 41 < 1056 / 100000 := by
    have hmul1 : (65 * (Real.log 2 / Real.log 3) - 41) * Real.log 3 = 65 * Real.log 2 - 41 * Real.log 3 := by
      field_simp [hlog3_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left log_three_gt_1093 h65_pos]
  rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, abs_of_pos h65_pos]; exact hdiv

private lemma log_div_log3_lt_of_pow_lt {ρ : ℝ} {p q : ℕ} (hρ : 0 < ρ) (hq : 1 ≤ q)
    (hpow : ρ ^ q < (3 : ℝ) ^ p) : Real.log ρ / Real.log 3 < (p : ℝ) / (q : ℝ) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hl := Real.log_lt_log (pow_pos hρ q) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  exact (div_lt_div_iff₀ hlog3_pos hq_pos).mpr (by linarith)

private lemma all_slice_lift_to_min {K C_poly ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hmin_cap : ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min → iterShortcut S x_min = x_min →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → (x_min : ℝ) ≤ C_poly * (S : ℝ) ^ K)
    (hexcl : ∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ), S₀ ≤ S → 1 ≤ S → 3 ≤ x_low →
      iterShortcut S x₀ = x₀ → (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_low : ℝ) ≤ C_poly * (S : ℝ) ^ K → (x_max : ℝ) ≤ ρ * (x_low : ℝ) → False) :
    ∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ), S₀ ≤ S → 1 ≤ S → 3 ≤ x_low →
      iterShortcut S x₀ = x₀ → (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_max : ℝ) ≤ ρ * (x_low : ℝ) → False := by
  obtain ⟨S₀, hS0⟩ := hexcl
  refine ⟨S₀, fun S x₀ x_low x_max hge hS hxlow hcyc0 hprim0 hbounds hsp => ?_⟩
  obtain ⟨x_min, hxlow_min, hx_min3, hcyc_min, hprim_min, hmin_all, hmax_all⟩ :=
    cycle_rotate_to_min_preserves_spread S x₀ x_low x_max hS hxlow hcyc0 hprim0 hbounds
  exact hS0 S x_min x_min x_max hge hS hx_min3 hcyc_min hprim_min
    (fun t ht => ⟨hmin_all t, hmax_all t ht⟩) (hmin_cap S x_min hS (by omega) hcyc_min hmin_all)
    (hsp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxlow_min) hρ0))

/-- **Unconditional Wu `κ = 9` All-Slice Spread Upgrade (`Track 51B`):**
1. Lifts Campaign 15's global all-slice spread floor from `3^{15/14}` to **`3^{11/10} > 334/100`**
   across every convergent and non-convergent slice `(S, x₀, x_low, x_max)`.
2. Certifies via `tube_65_41_w70_r64_and_r128_cert` (`W = 70, up = 24, dn = 41, r = 128,
   foldMax ≤ 4096`) that the `65/41` integer tube matrix directly excludes `ρ = 3^{15/14}`
   at finite-horizon rate `12/128` (`10 * (12/128) = 15/16 < 1`). -/
theorem unconditional_wu_kappa9_all_slice_spread_upgrade :
    ((3 : ℝ) ^ (15 / 14 : ℝ) < (334 / 100 : ℝ) ∧ (334 / 100 : ℝ) < (3 : ℝ) ^ (11 / 10 : ℝ)) ∧
    (∀ ρ : ℝ, ρ < (3 : ℝ) ^ (11 / 10 : ℝ) →
      ∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_low →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
        (x_max : ℝ) ≤ ρ * (x_low : ℝ) → False) ∧
    (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
      S₀ ≤ S → 1 ≤ S → 3 ≤ x_low →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_max : ℝ) ≤ (3 : ℝ) ^ (15 / 14 : ℝ) * (x_low : ℝ) → False) := by
  have h1514_lt : (3 : ℝ) ^ (15 / 14 : ℝ) < (334 / 100 : ℝ) := by
    have hlt := Real.rpow_lt_rpow (pow_pos (by norm_num) 15).le (by norm_num : (3 : ℝ) ^ 15 < (334 / 100 : ℝ) ^ 14) (by norm_num : (0 : ℝ) < 1 / 14)
    rw [← Real.rpow_natCast (3 : ℝ) 15, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (334 / 100 : ℝ) 14, ← Real.rpow_mul (by norm_num)] at hlt
    norm_num at hlt ⊢; exact hlt
  have h334_lt : (334 / 100 : ℝ) < (3 : ℝ) ^ (11 / 10 : ℝ) := by
    have hlt := Real.rpow_lt_rpow (pow_pos (by norm_num) 10).le (by norm_num : (334 / 100 : ℝ) ^ 10 < (3 : ℝ) ^ 11) (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_natCast (334 / 100 : ℝ) 10, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 : ℝ) 11, ← Real.rpow_mul (by norm_num)] at hlt
    norm_num at hlt ⊢; exact hlt
  refine ⟨⟨h1514_lt, h334_lt⟩, ?_, ?_⟩
  · intro ρ hρ_lt
    rcases shortcut_cycle_kappa9_unconditional_min_cap.1 with ⟨C₉, _, hk9⟩
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hcase : ρ ≤ 3 ∨ (3 ≤ ρ ∧ Real.log ρ / Real.log 3 < 1 + 1 / (10 : ℝ)) := by
      rcases le_or_gt ρ 3 with hle | hgt
      · exact Or.inl hle
      · right; refine ⟨hgt.le, ?_⟩
        have hl := Real.log_lt_log (by linarith) hρ_lt; rw [Real.log_rpow (by norm_num)] at hl
        linarith [(div_lt_iff₀ hlog3_pos).mpr (by linarith : Real.log ρ < (11 / 10 : ℝ) * Real.log 3)]
    obtain ⟨S₀, hS0⟩ := global_spread_beyond_three_effective_threshold.1 10 (C₉ / 3) ρ
      (by norm_num) (by positivity) hcase
    refine ⟨S₀, fun S x₀ x_low x_max hge hS hxlow hcyc0 hprim0 hbounds hsp => ?_⟩
    obtain ⟨x_min, hxlow_min, hx_min3, hcyc_min, hprim_min, hmin_all, hmax_all⟩ :=
      cycle_rotate_to_min_preserves_spread S x₀ x_low x_max hS hxlow hcyc0 hprim0 hbounds
    by_cases hρ0 : 0 ≤ ρ
    · exact hS0 S x_min x_max hge hS hx_min3 hcyc_min hprim_min hmin_all hmax_all
        (hk9 S x_min hS (by omega) hcyc_min hmin_all)
        (hsp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxlow_min) hρ0))
    · have hxlow_pos : (0 : ℝ) < (x_low : ℝ) := by exact_mod_cast (by omega : 0 < x_low)
      have hxmax_pos : (0 : ℝ) < (x_max : ℝ) := by
        have h0 : x_min ≤ x_max := hmax_all 0 hS; exact_mod_cast (by omega : 0 < x_max)
      nlinarith
  · rcases shortcut_cycle_kappa9_unconditional_min_cap.1 with ⟨C₉, _, hk9⟩
    have hfit70 : ((24 + 41 : ℕ) : ℝ) * (Real.log ((3 : ℝ) ^ (15 / 14 : ℝ)) / Real.log 3) +
        (128 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (70 + 1 : ℝ) := by
      have hlog_rho : Real.log ((3 : ℝ) ^ (15 / 14 : ℝ)) / Real.log 3 = 15 / 14 := by
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3)]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
      have h65_err := err_65_41_bound
      rw [show (24 + 41 : ℕ) = 65 by decide] at h65_err ⊢; rw [hlog_rho]; linarith
    have hF128 : (4096 : ℝ) ^ (10 : ℝ) < (2 : ℝ) ^ (128 : ℝ) := by
      have h1 : (4096 : ℝ) ^ (10 : ℝ) = (2 : ℝ) ^ (120 : ℝ) := by
        rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact all_slice_lift_to_min (by positivity) hk9
      (tube_matrix_poly_xmin_spread_exclusion 70 24 41 128 4096 (by decide) (by decide) (by decide)
        tube_65_41_w70_r64_and_r128_cert.2 10 (C₉ / 3) ((3 : ℝ) ^ (15 / 14 : ℝ)) (by norm_num) (by positivity)
        (Real.one_le_rpow (by norm_num) (by norm_num)) hfit70 hF128)

private lemma tube_r64_pow_lt_of_bd {F : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 32)
    (hF_pos : 0 < F) (hF_bd : (F : ℝ) ≤ 17 * (2 : ℝ) ^ (27 : ℝ)) :
    (F : ℝ) ^ (2 + ε) < (2 : ℝ) ^ (64 : ℝ) := by
  have hFR_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
  have hF_sqR : (F : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ (63 : ℝ) := by
    have hsq := Real.rpow_le_rpow hFR_pos.le hF_bd (by norm_num : (0 : ℝ) ≤ 2)
    have hrhs : (17 * (2 : ℝ) ^ (27 : ℝ)) ^ (2 : ℝ) = 289 * (2 : ℝ) ^ (54 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]; norm_num
    have hlt : (289 : ℝ) * (2 : ℝ) ^ (54 : ℝ) < (2 : ℝ) ^ (9 : ℝ) * (2 : ℝ) ^ (54 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    rw [← Real.rpow_add (by norm_num)] at hlt; norm_num at hlt; linarith
  have hF_lt32 : (F : ℝ) < (2 : ℝ) ^ (32 : ℝ) := by
    have hlt := mul_lt_mul_of_pos_right (by norm_num : (17 : ℝ) < (2 : ℝ) ^ (5 : ℝ)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (27 : ℝ))
    rw [← Real.rpow_add (by norm_num)] at hlt; norm_num at hlt; linarith
  have hFeps : (F : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := by
    have h3 : ((2 : ℝ) ^ (32 : ℝ)) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact (Real.rpow_lt_rpow hFR_pos.le hF_lt32 hε0).le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_hi).trans_eq h3)
  rw [Real.rpow_add hFR_pos]
  exact (mul_lt_mul hF_sqR hFeps (Real.rpow_pos_of_pos hFR_pos ε) (by positivity)).trans_eq (by rw [← Real.rpow_add (by norm_num)]; norm_num)

/-- **`κ = 1 + ε` (`Find 1`) All-Slice `53/10` (`9/2`) Flat Zig-Zag Collapse (`Track 51B`):**
Under `HasTwoLogMeasure (1 + ε) C` (`0 < ε ≤ 1 / 32`):
1. The `19/12` grid (`W = 28, r = 64`) excludes every large cycle with `x_max ≤ (9 / 2) * x_low`.
2. The `65/41` grid (`W = 100, r = 64`) excludes every large cycle with `x_max ≤ (53 / 10) * x_low`,
   completely eliminating Track A7 `#219`'s `[9/8, 3/4]` flat zig-zags (`spread = 27/8 < 53/10`)
   across all slices. -/
theorem kappa_one_plus_eps_all_slice_53_10_zigzag_collapse
    (ε C : ℝ) (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 32) (hmeas : HasTwoLogMeasure (1 + ε) C) :
    (27 / 8 : ℝ) < (53 / 10 : ℝ) ∧
    (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
      S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_max : ℝ) ≤ (9 / 2 : ℝ) * (x_low : ℝ) → False) ∧
    (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
      S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_max : ℝ) ≤ (53 / 10 : ℝ) * (x_low : ℝ) → False) := by
  have hC_pos : 0 < C := hmeas.2.1
  have hcap := shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + ε) C hmeas
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h27 : (2 : ℝ) ^ (27 : ℝ) = ((2 ^ 27 : ℕ) : ℝ) := by rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_cast
  refine ⟨by norm_num, ?_, ?_⟩
  · have hlog_9_2 := log_div_log3_lt_of_pow_lt (ρ := 9 / 2) (p := 11) (q := 8) (by norm_num) (by decide) (by norm_num)
    have h19_err : |((7 + 12 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (12 : ℝ)| < 14 / 1000 := by
      have h2_19 : (0 : ℝ) < (2 : ℝ) ^ 19 := by positivity
      have h3_12 : (0 : ℝ) < (3 : ℝ) ^ 12 := by positivity
      have hneg : 19 * (Real.log 2 / Real.log 3) - 12 < 0 := by
        have hl := Real.log_lt_log h2_19 (by norm_num : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12)
        rw [Real.log_pow, Real.log_pow] at hl; norm_cast at hl
        have hdiv := (div_lt_iff₀ hlog3_pos).mpr (by linarith : 19 * Real.log 2 < 12 * Real.log 3)
        rw [mul_div_assoc] at hdiv; linarith
      have hdiff : 12 * Real.log 3 - 19 * Real.log 2 < 14 / 1000 := by
        have hl := Real.log_le_sub_one_of_pos (div_pos h3_12 h2_19)
        rw [Real.log_div h3_12.ne' h2_19.ne', Real.log_pow, Real.log_pow] at hl; norm_cast at hl
        linarith [(by norm_num : (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 - 1 < 14 / 1000)]
      have hmul : (12 - 19 * (Real.log 2 / Real.log 3)) * Real.log 3 = 12 * Real.log 3 - 19 * Real.log 2 := by
        field_simp [hlog3_pos.ne']
      rw [show (7 + 12 : ℕ) = 19 by decide, Nat.cast_ofNat, abs_of_neg hneg]
      nlinarith [mul_lt_mul_of_pos_left (lt_trans (by norm_num : (1 : ℝ) < 1093 / 1000) log_three_gt_1093)
        (by linarith : 0 < 12 - 19 * (Real.log 2 / Real.log 3))]
    have hfit28 : ((7 + 12 : ℕ) : ℝ) * (Real.log (9 / 2 : ℝ) / Real.log 3) +
        (64 : ℝ) * |((7 + 12 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (12 : ℝ)| < (28 + 1 : ℝ) := by
      rw [show (7 + 12 : ℕ) = 19 by decide]; norm_num at hlog_9_2 h19_err ⊢; linarith
    have hF28 : (1451188224 : ℝ) ^ (1 + ε + 1) < (2 : ℝ) ^ (64 : ℝ) := by
      rw [show 1 + ε + 1 = 2 + ε by ring]
      exact tube_r64_pow_lt_of_bd hε0 hε_hi (by decide) (by rw [h27]; norm_num)
    exact all_slice_lift_to_min (by norm_num) hcap
      (tube_matrix_poly_xmin_spread_exclusion 28 7 12 64 1451188224 (by decide) (by decide) (by decide)
        (le_of_eq tube_19_12_w28_r64_cert.1) (1 + ε + 1) (C / 3) (9 / 2) (by linarith) (by positivity) (by norm_num) hfit28 hF28)
  · have hlog_53_10 := log_div_log3_lt_of_pow_lt (ρ := 53 / 10) (p := 76) (q := 50) (by norm_num) (by decide) (by norm_num)
    have hfit100 : ((24 + 41 : ℕ) : ℝ) * (Real.log (53 / 10 : ℝ) / Real.log 3) +
        (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (100 + 1 : ℝ) := by
      have h65_err := err_65_41_bound
      rw [show (24 + 41 : ℕ) = 65 by decide] at h65_err ⊢; norm_num at hlog_53_10 h65_err ⊢; linarith
    have hF100 : (2176782336 : ℝ) ^ (1 + ε + 1) < (2 : ℝ) ^ (64 : ℝ) := by
      rw [show 1 + ε + 1 = 2 + ε by ring]
      exact tube_r64_pow_lt_of_bd hε0 hε_hi (by decide) (by rw [h27]; norm_num)
    exact all_slice_lift_to_min (by norm_num) hcap
      (tube_matrix_poly_xmin_spread_exclusion 100 24 41 64 2176782336 (by decide) (by decide) (by decide)
        (le_of_eq tube_65_41_w100_r64_cert.1) (1 + ε + 1) (C / 3) (53 / 10) (by linarith) (by positivity) (by norm_num) hfit100 hF100)

end CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore

-- APAF Bioinformatics | AllSliceWuSpreadAndKappaOneZigZagCollapseCore.lean | Approved | 2026-12-13
