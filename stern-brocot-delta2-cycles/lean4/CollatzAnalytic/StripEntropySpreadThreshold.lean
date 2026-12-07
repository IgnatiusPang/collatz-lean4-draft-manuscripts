/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BeattyStripCounting
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.BidirectionalSubwordCollisionVise
import CollatzAnalytic.DiophantineCycleCore
import CollatzAnalytic.Tier3AFrontierProblem

/-!
# Campaign 15 Track 16A-1: 1D Beatty Strip-Entropy Thresholds (`> 3^{15/14}` Globally & `≥ 3√3` Off-Convergent)

Combines 1D Beatty strip word counting (`BeattyStripCounting`), `B`-bin shift-offset quantisation,
the unconditional superlinear `S / x_min → 0` height bootstrap (`BidirectionalSubwordCollisionVise`),
and `κ = 13` Beukers-Rhin (`TwoLogPadeBeukersSharp`) to break the subshift-free Spread-`3` barrier
globally and eliminate all non-convergent Spread-`4` and Spread-`5` cycles (`< 3√3 ≈ 5.196`):

1. **`beatty_strip_branching_and_superlinear_gap_bootstrap`:**
   Packages the 1D Beatty strip word-counting bound, coprime Dirichlet grid approximations, and
   the unconditional superlinear bootstrap proving `2 * S / (3 * x_min) < η` and
   `0 < S * (log 2 / log 3) - m < η` beyond `S_gap(ρ, η)` under `x_max ≤ ρ * x_min`.
2. **`global_spread_beyond_three_effective_threshold`:**
   1. *Parametric `(K, C_poly)` strip-entropy threshold:* Under `x_min ≤ C_poly * S ^ K` (`2 ≤ K`),
      excludes every spread `ρ` with `ρ ≤ 3` or `log ρ / log 3 < 1 + 1 / K` beyond an explicit `S₀`.
   2. *Global subshift-free spread floor (`ρ < 3^{15/14} ≈ 3.2449`):* Excludes all cycles (including
      convergents) with `(x_max : ℝ) ≤ ρ * (x_min : ℝ)` beyond `S₀(ρ)`.
   3. *Non-convergent subquadratic spread floor (`ρ < 3√3 ≈ 5.196` when `5 * x_min < 2 * S^2`):*
      Excludes all non-convergent Spread-`4` and Spread-`5` cycles with zero subshift assumptions.
-/

namespace CollatzAnalytic.StripEntropySpreadThreshold

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.Tier3AFrontierProblem

/-! ## 1. Superlinear `S / x_min → 0` Bootstrap & Prefix Strip Confinement -/

private lemma stripEnt_log3_gt_one : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hl := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hl

private lemma stripEnt_superlinear_xmin_bootstrap (ρ η : ℝ) (hρ : 1 ≤ ρ) (hη : 0 < η) :
    ∃ S_gap : ℕ, ∀ (S x_min x_max : ℕ),
      S_gap ≤ S → 1 ≤ S → 3 ≤ x_min →
      iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
      (∀ t < S, iterShortcut t x_min ≤ x_max) →
      (x_max : ℝ) ≤ ρ * (x_min : ℝ) →
      2 * (S : ℝ) / (3 * (x_min : ℝ)) < η ∧
        0 < (S : ℝ) * (Real.log 2 / Real.log 3) - (shortcutOnes (parityVec S x_min) : ℝ) ∧
        (S : ℝ) * (Real.log 2 / Real.log 3) - (shortcutOnes (parityVec S x_min) : ℝ) < η := by
  have hH_gt : (10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3) :=
    unconditional_superlinear_cycle_max_height_bound.1
  obtain ⟨c_0, hc0_pos, hc0_bd⟩ :=
    unconditional_superlinear_cycle_max_height_bound.2.2 (1 / 40 : ℝ) (by norm_num)
  obtain ⟨S_0, hS0_ge⟩ := exists_nat_ge (((2 * ρ / (3 * c_0 * η) + 1)) ^ (40 : ℕ))
  refine ⟨max S_0 1, ?_⟩
  intro S x_min x_max hS_ge hS hx3 hcyc hprim hmin hmax_le hspread
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hx_posR : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hmax_lb := hc0_bd S x_min x_max hS (by omega) (by omega) hcyc hprim hmax_le
  have hexp_ge : (41 / 40 : ℝ) ≤ 1 / binEntropy (Real.log 2 / Real.log 3) - 1 / 40 := by linarith
  have hrpow_le : (S : ℝ) * (S : ℝ) ^ (1 / 40 : ℝ) ≤
      (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - 1 / 40) := by
    have h1 : (S : ℝ) * (S : ℝ) ^ (1 / 40 : ℝ) = (S : ℝ) ^ (41 / 40 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one (S : ℝ)]
      rw [← Real.rpow_add hS_posR]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_ge
  have hxmin_lb : c_0 * ((S : ℝ) * (S : ℝ) ^ (1 / 40 : ℝ)) ≤ ρ * (x_min : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hrpow_le hc0_pos.le) (le_trans hmax_lb hspread)
  have hu40_gt : 2 * ρ / (3 * c_0 * η) < (S : ℝ) ^ (1 / 40 : ℝ) := by
    have hSR : (2 * ρ / (3 * c_0 * η) + 1) ^ (40 : ℕ) ≤ (S : ℝ) :=
      le_trans hS0_ge (by exact_mod_cast le_trans (le_max_left _ _) hS_ge)
    have hrp := Real.rpow_le_rpow (by positivity) hSR (by norm_num : (0 : ℝ) ≤ 1 / 40)
    rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity)] at hrp
    norm_num at hrp; linarith
  have hratio_lt : 2 * (S : ℝ) / (3 * (x_min : ℝ)) < η := by
    rw [div_lt_iff₀ (by positivity)]
    have hm1 : (2 * ρ / (3 * c_0 * η)) * (3 * c_0 * η) < (S : ℝ) ^ (1 / 40 : ℝ) * (3 * c_0 * η) :=
      mul_lt_mul_of_pos_right hu40_gt (by positivity)
    have hcanc : (2 * ρ / (3 * c_0 * η)) * (3 * c_0 * η) = 2 * ρ := by
      field_simp [hc0_pos.ne', hη.ne']
    rw [hcanc] at hm1
    have hm2 := mul_lt_mul_of_pos_right hm1 hS_posR
    have hm3 := mul_le_mul_of_nonneg_left hxmin_lb (by positivity : (0 : ℝ) ≤ 3 * η)
    have hρ_pos : 0 < ρ := by linarith
    have hlhs : (S : ℝ) ^ (1 / 40 : ℝ) * (3 * c_0 * η) * (S : ℝ) =
        3 * η * (c_0 * ((S : ℝ) * (S : ℝ) ^ (1 / 40 : ℝ))) := by ring
    have hlt_S : ρ * (2 * (S : ℝ)) < ρ * (η * (3 * (x_min : ℝ))) := by linarith
    exact lt_of_mul_lt_mul_left hlt_S hρ_pos.le
  obtain ⟨W, hWS_le, t_hit, _, ht_hit⟩ :=
    nontrivial_cycle_reduces_to_frontier_witness S x_min hS (by omega) hcyc (by omega)
  have hWS_eq : W.S = S := by
    by_contra hne_S
    have hcyc_WS : iterShortcut W.S x_min = x_min := by
      rw [← ht_hit, ← iterShortcut_add, add_comm, iterShortcut_add, W.hcyc]
    exact hprim W.S W.hS (lt_of_le_of_ne hWS_le hne_S) hcyc_WS
  have hWmin_eq : W.x_min = x_min := by
    have h1 : W.x_min ≤ x_min := by rw [← ht_hit]; exact W.hmin t_hit
    have hlt_m : t_hit % W.S < W.S := Nat.mod_lt _ W.hS
    have hback : iterShortcut (W.S - t_hit % W.S) x_min = W.x_min := by
      rw [← ht_hit, iterShortcut_periodic_mod W.hcyc t_hit, ← iterShortcut_add,
        Nat.add_sub_cancel' hlt_m.le, W.hcyc]
    have h2 : x_min ≤ W.x_min := by rw [← hback]; exact hmin _
    omega
  have hones_eq : onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) =
      shortcutOnes (parityVec S x_min) := by
    rw [hWS_eq, hWmin_eq]
    have hc : onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) =
        onesTotal (parityVec S x_min).length (wordAt (parityVec S x_min)) := by
      rw [parityVec_length]
      exact onesTotal_congr fun k hk => (wordAt_parityVec S x_min k hk).symm
    rw [hc, onesTotal_eq_shortcutOnes]
  have hgap1 := W.hsharp_gap.1
  have hgap2 := W.hsharp_gap.2
  rw [hones_eq, hWS_eq] at hgap1
  rw [hones_eq, hWS_eq, hWmin_eq] at hgap2
  have hm1 := mul_pos hS_posR hgap1
  have hm2 := mul_lt_mul_of_pos_left hgap2 hS_posR
  have hrew : (S : ℝ) * (Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S x_min) : ℝ) / (S : ℝ)) =
      (S : ℝ) * (Real.log 2 / Real.log 3) - (shortcutOnes (parityVec S x_min) : ℝ) := by
    field_simp [hS_posR.ne']
  rw [hrew] at hm1 hm2
  have h5_le : (S : ℝ) * (1 / (5 * (x_min : ℝ))) ≤ 2 * (S : ℝ) / (3 * (x_min : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hratio_lt, hm1, lt_of_lt_of_le hm2 (le_trans h5_le hratio_lt.le)⟩

private lemma stripEnt_cycle_subword_in_strip
    (S x_min x_max t n : ℕ) (ρ : ℝ)
    (hS : 1 ≤ S) (hx1 : 1 ≤ x_min) (_hρ1 : 1 ≤ ρ)
    (hcyc : iterShortcut S x_min = x_min)
    (hmin : ∀ k : ℕ, x_min ≤ iterShortcut k x_min)
    (hmax_le : ∀ k < S, iterShortcut k x_min ≤ x_max)
    (hspread : (x_max : ℝ) ≤ ρ * (x_min : ℝ))
    (ht : t < S) (hn_le : n ≤ S) :
    let α := Real.log 2 / Real.log 3
    let η_cyc := 2 * (S : ℝ) / (3 * (x_min : ℝ))
    let W₀ := Real.log ρ / Real.log 3
    ∃ a_t : ℝ, -(W₀ + η_cyc) ≤ a_t ∧ a_t ≤ 0 ∧
      inBeattyStrip α a_t ((W₀ - 1) + η_cyc) (cyclicSubword (parityVec S x_min) t n) := by
  intro α η_cyc W₀
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := stripEnt_log3_gt_one
  have hx_posR : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx1
  have hρ_pos : 0 < ρ := by linarith
  have hmax_all : ∀ k : ℕ, iterShortcut k x_min ≤ x_max := fun k => by
    rw [iterShortcut_periodic_mod hcyc k]; exact hmax_le (k % S) (Nat.mod_lt k hS)
  have hprefix_bd : ∀ r ≤ 2 * S,
      -η_cyc ≤ (shortcutOnes (parityVec r x_min) : ℝ) - (r : ℝ) * α ∧
        (shortcutOnes (parityVec r x_min) : ℝ) - (r : ℝ) * α ≤ W₀ := by
    intro r hr2S
    set m_r := shortcutOnes (parityVec r x_min)
    have hstep_r : ∀ k < (parityVec r x_min).length,
        IsCollatzStep (wordAt (parityVec r x_min) k) (iterShortcut k x_min) (iterShortcut (k + 1) x_min) := by
      intro k hk
      rw [parityVec_length] at hk
      rw [wordAt_parityVec r x_min k hk, iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep _
    have hseg := seg_pow_min_le_max hstep_r
    rw [parityVec_length] at hseg
    simp only [iterShortcut] at hseg
    have hseg_max : 3 ^ m_r * x_min ≤ 2 ^ r * x_max :=
      le_trans hseg (Nat.mul_le_mul_left (2 ^ r) (hmax_all r))
    have hsegR : (3 : ℝ) ^ m_r * (x_min : ℝ) ≤ ((2 : ℝ) ^ r * ρ) * (x_min : ℝ) := by
      have h1 : (3 : ℝ) ^ m_r * (x_min : ℝ) ≤ (2 : ℝ) ^ r * (x_max : ℝ) := by exact_mod_cast hseg_max
      have h2 : (2 : ℝ) ^ r * (x_max : ℝ) ≤ (2 : ℝ) ^ r * (ρ * (x_min : ℝ)) :=
        mul_le_mul_of_nonneg_left hspread (by positivity)
      linarith
    have h3mr_le : (3 : ℝ) ^ m_r ≤ (2 : ℝ) ^ r * ρ :=
      le_of_mul_le_mul_right hsegR hx_posR
    have hlog_ub := Real.log_le_log (by positivity) h3mr_le
    rw [Real.log_pow, Real.log_mul (by positivity) hρ_pos.ne', Real.log_pow] at hlog_ub
    have hub_W0 : (m_r : ℝ) - (r : ℝ) * α ≤ W₀ := by
      dsimp [α, W₀]
      have hsub : (m_r : ℝ) * Real.log 3 - (r : ℝ) * Real.log 2 ≤ Real.log ρ := by linarith
      have hdiv := div_le_div_of_nonneg_right hsub hlog3_pos.le
      have heq1 : ((m_r : ℝ) * Real.log 3 - (r : ℝ) * Real.log 2) / Real.log 3 =
          (m_r : ℝ) - (r : ℝ) * (Real.log 2 / Real.log 3) := by field_simp [hlog3_pos.ne']
      rwa [heq1] at hdiv
    have hprod := collatz_list_pow_le_succ_mul (parityVec r x_min) x_min
      (fun k => iterShortcut k x_min) (fun k _ => hmin k) hstep_r
    rw [parityVec_length] at hprod
    have hprod_min : (2 ^ r * x_min ^ m_r) * x_min ≤ (3 * x_min + 1) ^ m_r * x_min := by
      calc (2 ^ r * x_min ^ m_r) * x_min
          ≤ 2 ^ r * x_min ^ m_r * iterShortcut r x_min := Nat.mul_le_mul_left _ (hmin r)
        _ ≤ (3 * x_min + 1) ^ m_r * x_min := by simpa [iterShortcut] using hprod
    have hprod_cancel : 2 ^ r * x_min ^ m_r ≤ (3 * x_min + 1) ^ m_r :=
      Nat.le_of_mul_le_mul_right hprod_min hx1
    have h2r_R : (2 : ℝ) ^ r ≤ (3 : ℝ) ^ m_r * Real.exp ((m_r : ℝ) / (3 * (x_min : ℝ))) := by
      have hR1 : (2 : ℝ) ^ r * (x_min : ℝ) ^ m_r ≤ (3 * (x_min : ℝ) + 1) ^ m_r := by
        exact_mod_cast hprod_cancel
      have hrew : (3 * (x_min : ℝ) + 1) ^ m_r =
          (3 : ℝ) ^ m_r * (1 + 1 / (3 * (x_min : ℝ))) ^ m_r * (x_min : ℝ) ^ m_r := by
        rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hx_posR.ne']
      rw [hrew] at hR1
      have hR2 : (2 : ℝ) ^ r ≤ (3 : ℝ) ^ m_r * (1 + 1 / (3 * (x_min : ℝ))) ^ m_r :=
        le_of_mul_le_mul_right hR1 (by positivity)
      have hexp1 : (1 + 1 / (3 * (x_min : ℝ))) ^ m_r ≤ Real.exp ((m_r : ℝ) / (3 * (x_min : ℝ))) := by
        calc (1 + 1 / (3 * (x_min : ℝ))) ^ m_r
            ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ m_r :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]) m_r
          _ = Real.exp ((m_r : ℝ) / (3 * (x_min : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      exact le_trans hR2 (mul_le_mul_of_nonneg_left hexp1 (by positivity))
    have hlog_lb := Real.log_le_log (by positivity) h2r_R
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog_lb
    have hmr_le_2S : (m_r : ℝ) ≤ 2 * (S : ℝ) := by
      have hmr_r : m_r ≤ r := by
        simpa [parityVec_length] using shortcutOnes_le_length (parityVec r x_min)
      exact_mod_cast le_trans hmr_r hr2S
    have hlb_η : -η_cyc ≤ (m_r : ℝ) - (r : ℝ) * α := by
      have hdiv := div_le_div_of_nonneg_right hlog_lb hlog3_pos.le
      have heq_r : ((m_r : ℝ) * Real.log 3 + (m_r : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 =
          (m_r : ℝ) + ((m_r : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 := by field_simp [hlog3_pos.ne']
      rw [heq_r] at hdiv
      have hrem_le : ((m_r : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 ≤ η_cyc := by
        have h1 : ((m_r : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 ≤ (m_r : ℝ) / (3 * (x_min : ℝ)) :=
          div_le_self (by positivity) hlog3_gt1.le
        have h2 : (m_r : ℝ) / (3 * (x_min : ℝ)) ≤ 2 * (S : ℝ) / (3 * (x_min : ℝ)) :=
          div_le_div_of_nonneg_right hmr_le_2S (by positivity)
        exact le_trans h1 h2
      rw [mul_div_assoc] at hdiv
      dsimp [α]; linarith
    exact ⟨hlb_η, hub_W0⟩
  have hsub_eq_pv : cyclicSubword (parityVec S x_min) t n = parityVec n (iterShortcut t x_min) := by
    have hgen : ∀ (k : ℕ) (y : ℕ),
        (List.range k).map (fun j => (iterShortcut j y % 2 == 1)) = parityVec k y := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro y
        rw [List.range_succ, List.map_append, List.map_singleton, ih y, parityVec_add_one]
    unfold cyclicSubword
    rw [parityVec_length]
    refine (List.map_congr_left fun j _ => ?_).trans (hgen n (iterShortcut t x_min))
    rw [wordAt_parityVec S x_min ((t + j) % S) (Nat.mod_lt _ hS),
      ← iterShortcut_periodic_mod hcyc (t + j), iterShortcut_add]
  set d_t := (shortcutOnes (parityVec t x_min) : ℝ) - (t : ℝ) * α
  obtain ⟨hdt_lo, hdt_hi⟩ := hprefix_bd t (by omega)
  refine ⟨-η_cyc - d_t, by linarith, by linarith, ?_⟩
  intro j hj
  rw [cyclicSubword_length] at hj
  have htake_pv : ∀ (k m : ℕ) (y : ℕ), k ≤ m → (parityVec m y).take k = parityVec k y := by
    intro k
    induction k with
    | zero => intro _ _ _; simp [parityVec]
    | succ k ih =>
      intro m y hkm
      cases m with
      | zero => omega
      | succ m => simp [parityVec, ih m (shortcutStep y) (by omega)]
  have hones_j : shortcutOnes ((cyclicSubword (parityVec S x_min) t n).take j) +
      shortcutOnes (parityVec t x_min) = shortcutOnes (parityVec (t + j) x_min) := by
    rw [hsub_eq_pv, htake_pv j n _ hj, parityVec_add t j x_min, shortcutOnes_append, add_comm]
  have hones_sub : (shortcutOnes ((cyclicSubword (parityVec S x_min) t n).take j) : ℝ) - (j : ℝ) * α =
      ((shortcutOnes (parityVec (t + j) x_min) : ℝ) - ((t + j : ℕ) : ℝ) * α) - d_t := by
    have hR : (shortcutOnes (parityVec (t + j) x_min) : ℝ) =
        (shortcutOnes ((cyclicSubword (parityVec S x_min) t n).take j) : ℝ) +
          (shortcutOnes (parityVec t x_min) : ℝ) := by exact_mod_cast hones_j.symm
    dsimp [d_t]; rw [hR]; push_cast; ring
  obtain ⟨hd_tj_lo, hd_tj_hi⟩ := hprefix_bd (t + j) (by omega)
  rw [hones_sub]
  constructor <;> linarith

/-- **Principal Declaration 1 (`beatty_strip_branching_and_superlinear_gap_bootstrap`):**
1. **Coprime Dirichlet Grid & 1D Beatty Strip Word Bound:** Re-exports arbitrarily fine coprime
   approximations to `Real.log 2 / Real.log 3` and the `2 ^ ((n / q + 1) * (⌊q * δ'⌋₊ + 3))` bound
   on length-`n` binary words in any strip `[a, a + 1 + δ']` (`0 ≤ δ' < 1`).
2. **Superlinear `S / x_min → 0` Cycle Bootstrap:** For every `ρ ≥ 1` and `η > 0`, beyond `S_gap`,
   every minimum-shifted primitive non-trivial positive cycle with `(x_max : ℝ) ≤ ρ * (x_min : ℝ)`
   satisfies `2 * S / (3 * x_min) < η` and `0 < S * (log 2 / log 3) - m < η`. -/
theorem beatty_strip_branching_and_superlinear_gap_bootstrap :
    (∀ Q_min : ℕ, ∃ p q : ℕ, Q_min < q ∧ Nat.Coprime p q ∧
      |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ)) ∧
    (∀ (a δ' : ℝ) (p q n : ℕ), 0 ≤ δ' → δ' < 1 → 1 ≤ q → Nat.Coprime p q →
      |(q : ℝ) * (Real.log 2 / Real.log 3) - (p : ℝ)| ≤ 1 / (q : ℝ) →
      ∃ F_strip : Finset (List Bool),
        (∀ u : List Bool, u.length = n →
          inBeattyStrip (Real.log 2 / Real.log 3) a δ' u → u ∈ F_strip) ∧
        F_strip.card ≤ 2 ^ ((n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3))) ∧
    (∀ ρ η : ℝ, 1 ≤ ρ → 0 < η →
      ∃ S_gap : ℕ, ∀ (S x_min x_max : ℕ),
        S_gap ≤ S → 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (∀ t < S, iterShortcut t x_min ≤ x_max) →
        (x_max : ℝ) ≤ ρ * (x_min : ℝ) →
        2 * (S : ℝ) / (3 * (x_min : ℝ)) < η ∧
          0 < (S : ℝ) * (Real.log 2 / Real.log 3) - (shortcutOnes (parityVec S x_min) : ℝ) ∧
          (S : ℝ) * (Real.log 2 / Real.log 3) - (shortcutOnes (parityVec S x_min) : ℝ) < η) :=
  ⟨dirichlet_coprime_approx_log2_div_log3, beatty_strip_word_finset_card_bound,
    stripEnt_superlinear_xmin_bootstrap⟩

/-! ## 2. Parametric `(K, C_poly)` Strip-Entropy Exclusion & Global / Non-Convergent Thresholds -/

private lemma stripEnt_parametric_poly_spread_exclusion
    (K C_poly ρ : ℝ) (hK2 : 2 ≤ K) (hC_pos : 0 < C_poly)
    (hρ_lt : ρ ≤ 3 ∨ (3 ≤ ρ ∧ Real.log ρ / Real.log 3 < 1 + 1 / K)) :
    ∃ S₀ : ℕ, ∀ (S x_min x_max : ℕ),
      S₀ ≤ S → 1 ≤ S → 3 ≤ x_min →
      iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
      (∀ t < S, iterShortcut t x_min ≤ x_max) →
      (x_min : ℝ) ≤ C_poly * (S : ℝ) ^ K →
      (x_max : ℝ) ≤ ρ * (x_min : ℝ) →
      False := by
  rcases hρ_lt with hρ_le3 | ⟨hρ3, hlog_lt⟩
  · refine ⟨1, fun S x_min x_max _ hS hx3 hcyc hprim hmin hmax_le _ hspread => ?_⟩
    obtain ⟨W, hWS_le, t_hit, _, ht_hit⟩ :=
      nontrivial_cycle_reduces_to_frontier_witness S x_min hS (by omega) hcyc (by omega)
    have hWS_eq : W.S = S := by
      by_contra hne_S
      have hcyc_WS : iterShortcut W.S x_min = x_min := by
        rw [← ht_hit, ← iterShortcut_add, add_comm, iterShortcut_add, W.hcyc]
      exact hprim W.S W.hS (lt_of_le_of_ne hWS_le hne_S) hcyc_WS
    have hWmin_eq : W.x_min = x_min := by
      have h1 : W.x_min ≤ x_min := by rw [← ht_hit]; exact W.hmin t_hit
      have hlt_m : t_hit % W.S < W.S := Nat.mod_lt _ W.hS
      have hback : iterShortcut (W.S - t_hit % W.S) x_min = W.x_min := by
        rw [← ht_hit, iterShortcut_periodic_mod W.hcyc t_hit, ← iterShortcut_add,
          Nat.add_sub_cancel' hlt_m.le, W.hcyc]
      have h2 : x_min ≤ W.x_min := by rw [← hback]; exact hmin _
      omega
    obtain ⟨u₀, hu0_lt, hu0_eq⟩ := W.hmax_att
    rw [hWS_eq] at hu0_lt
    rw [hWmin_eq] at hu0_eq
    have hgt3 : 3 * x_min < x_max := by
      have h1 := W.hspread_gt3; rw [hWmin_eq, ← hu0_eq] at h1
      exact lt_of_lt_of_le h1 (hmax_le u₀ hu0_lt)
    have hgt3R : 3 * (x_min : ℝ) < (x_max : ℝ) := by exact_mod_cast hgt3
    have hx_nn : (0 : ℝ) ≤ (x_min : ℝ) := Nat.cast_nonneg _
    nlinarith
  · classical
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hK_pos : 0 < K := by linarith
    set δ₀ : ℝ := Real.log ρ / Real.log 3 - 1
    have hδ0_nn : 0 ≤ δ₀ := by
      have hl : Real.log 3 ≤ Real.log ρ := Real.log_le_log (by norm_num) hρ3
      have h1 : 1 ≤ Real.log ρ / Real.log 3 := (one_le_div hlog3_pos).mpr hl
      dsimp [δ₀]; linarith
    have hδ0_lt : δ₀ < 1 / K := by dsimp [δ₀]; linarith
    have h1K_le_half : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    set ε : ℝ := (1 / K - δ₀) / 4
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    set δ' : ℝ := δ₀ + 2 * ε
    have hδ'_nn : 0 ≤ δ' := by positivity
    have hδ'_lt1 : δ' < 1 := by dsimp [δ', ε]; linarith
    set r_rate : ℝ := δ₀ + 3 * ε
    have hr_pos : 0 < r_rate := by positivity
    have hr_lt_1K : r_rate < 1 / K := by dsimp [r_rate, ε]; linarith
    set γ : ℝ := 1 - r_rate * K
    have hγ_pos : 0 < γ := by
      have hm := mul_lt_mul_of_pos_right hr_lt_1K hK_pos
      rw [one_div_mul_cancel hK_pos.ne'] at hm
      dsimp [γ]; linarith
    obtain ⟨p, q, hq_gt, hcop, happrox⟩ :=
      dirichlet_coprime_approx_log2_div_log3 (⌈3 / ε⌉₊ + 1)
    have hq1 : 1 ≤ q := by omega
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h3q_le_ε : 3 / (q : ℝ) ≤ ε := by
      have hceil : 3 / ε < (q : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈3 / ε⌉₊ < q))
      exact (div_le_iff₀ hqR_pos).mpr ((div_lt_iff₀ hε_pos).mp hceil |>.le.trans_eq (mul_comm _ _))
    set B : ℕ := ⌈4 / ε⌉₊ + 1
    obtain ⟨S_gap, hS_gap⟩ := stripEnt_superlinear_xmin_bootstrap ρ (min (ε / 2) 1)
      (by linarith) (lt_min (by linarith) zero_lt_one)
    set C_n0 : ℝ := (Real.log (9 * ρ * C_poly + 1)) / Real.log 2 + 2
    have h9ρC_pos : 0 < 9 * ρ * C_poly := by positivity
    have hCn0_pos : 0 < C_n0 := by
      have hl : 0 ≤ Real.log (9 * ρ * C_poly + 1) := Real.log_nonneg (by linarith)
      dsimp [C_n0]; linarith [div_nonneg hl hlog2_pos.le]
    set C_exp : ℝ := (r_rate * C_n0 + (q : ℝ) * r_rate) * Real.log 2
    set M_big : ℝ := ((B : ℝ) * Real.exp C_exp + 2) + (2 / γ) * (K / Real.log 2) + C_n0 + 4
    have hM_pos : 1 < M_big := by
      have : 0 < (B : ℝ) * Real.exp C_exp := by positivity
      have : 0 < (2 / γ) * (K / Real.log 2) := by positivity
      dsimp [M_big]; linarith
    set N_pow : ℕ := ⌈2 / γ⌉₊ + 1
    obtain ⟨S_asymp, hS_asymp⟩ := exists_nat_ge (M_big ^ N_pow)
    refine ⟨max (max S_gap S_asymp) 4, ?_⟩
    intro S x_min x_max hS0 hS hx3 hcyc hprim hmin hmax_le hxmin_poly hspread
    have hS_ge_gap : S_gap ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS0
    have hS_ge_as : S_asymp ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS0
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hu_ge_M : M_big ≤ (S : ℝ) ^ (γ / 2) := by
      have hSR : M_big ^ N_pow ≤ (S : ℝ) := le_trans hS_asymp (by exact_mod_cast hS_ge_as)
      have hN_pos : (0 : ℝ) < (N_pow : ℝ) := by dsimp [N_pow]; positivity
      have hrp := Real.rpow_le_rpow (by positivity) hSR (one_div_nonneg.mpr hN_pos.le)
      rw [← Real.rpow_natCast M_big N_pow, ← Real.rpow_mul (by linarith : 0 ≤ M_big),
        mul_one_div_cancel hN_pos.ne', Real.rpow_one] at hrp
      have hexp_le : 1 / (N_pow : ℝ) ≤ γ / 2 := by
        have h1 : 2 / γ ≤ (N_pow : ℝ) := le_trans (Nat.le_ceil _) (by dsimp [N_pow]; push_cast; linarith)
        rw [div_le_iff₀ hN_pos]
        have hm := (div_le_iff₀ hγ_pos).mp h1
        linarith
      exact le_trans hrp (Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_le)
    clear hS_asymp
    generalize hu_def : (S : ℝ) ^ (γ / 2) = u_g at hu_ge_M
    have hug_pos : 0 < u_g := by linarith
    have hug1 : 1 ≤ u_g := by linarith
    have hug_sq : u_g * u_g = (S : ℝ) ^ γ := by
      rw [← hu_def, ← Real.rpow_add hS_posR]; congr 1; ring
    have hlogS_le_ug : Real.log (S : ℝ) ≤ (2 / γ) * u_g := by
      have h := Real.log_le_sub_one_of_pos hug_pos
      rw [← hu_def, Real.log_rpow hS_posR, hu_def] at h
      have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < γ / 2)).mpr
        (show Real.log (S : ℝ) * (γ / 2) ≤ u_g - 1 by linarith)
      have heq : (u_g - 1) / (γ / 2) = (2 / γ) * (u_g - 1) := by field_simp [hγ_pos.ne']
      rw [heq] at hm
      exact le_trans hm (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    obtain ⟨hη_lt, _, _⟩ := hS_gap S x_min x_max hS_ge_gap hS hx3 hcyc hprim hmin hmax_le hspread
    have hη_eps : 2 * (S : ℝ) / (3 * (x_min : ℝ)) ≤ ε / 2 := le_trans hη_lt.le (min_le_left _ _)
    set n : ℕ := ⌈(K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2⌉₊ + 1
    have hn_lb : K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1) < (n : ℝ) * Real.log 2 := by
      have h1 : (K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2 < (n : ℝ) := by
        dsimp [n]; push_cast
        linarith [Nat.le_ceil ((K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2)]
      exact (div_lt_iff₀ hlog2_pos).mp h1
    have hn_ub : (n : ℝ) ≤ (K / Real.log 2) * Real.log (S : ℝ) + C_n0 := by
      have hnn_num : 0 ≤ (K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2 := by
        refine div_nonneg (add_nonneg ?_ ?_) hlog2_pos.le
        · exact mul_nonneg hK_pos.le (Real.log_nonneg hS_ge1)
        · exact Real.log_nonneg (by linarith)
      have hlt_c := Nat.ceil_lt_add_one hnn_num
      have hn_cast : (n : ℝ) =
          (⌈(K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2⌉₊ : ℝ) + 1 := by
        dsimp [n]; push_cast; ring
      have hsplit : (K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) / Real.log 2 =
          (K / Real.log 2) * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1) / Real.log 2 := by ring
      dsimp [C_n0]; linarith
    have hn_le_S : n ≤ S := by
      have h1 : (n : ℝ) ≤ ((2 / γ) * (K / Real.log 2) + C_n0) * u_g := by
        calc (n : ℝ) ≤ (K / Real.log 2) * Real.log (S : ℝ) + C_n0 * 1 := by linarith [hn_ub]
          _ ≤ (K / Real.log 2) * ((2 / γ) * u_g) + C_n0 * u_g :=
              add_le_add (mul_le_mul_of_nonneg_left hlogS_le_ug (by positivity))
                (mul_le_mul_of_nonneg_left hug1 hCn0_pos.le)
          _ = ((2 / γ) * (K / Real.log 2) + C_n0) * u_g := by ring
      have hcoef : (2 / γ) * (K / Real.log 2) + C_n0 < u_g := by
        have : 0 < (B : ℝ) * Real.exp C_exp := by positivity
        dsimp [M_big] at hu_ge_M; linarith
      have h2 : ((2 / γ) * (K / Real.log 2) + C_n0) * u_g < u_g * u_g :=
        mul_lt_mul_of_pos_right hcoef hug_pos
      have h3 : u_g * u_g ≤ (S : ℝ) := by
        rw [hug_sq]; conv_rhs => rw [← Real.rpow_one (S : ℝ)]
        have hγ_le1 : γ ≤ 1 := by
          have hrK_pos : 0 < r_rate * K := mul_pos hr_pos hK_pos
          dsimp [γ]; linarith
        exact Real.rpow_le_rpow_of_exponent_le hS_ge1 hγ_le1
      have hn_lt_SR : (n : ℝ) < (S : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      exact le_of_lt (by exact_mod_cast hn_lt_SR)
    have hW0_η_le2 : Real.log ρ / Real.log 3 + 2 * (S : ℝ) / (3 * (x_min : ℝ)) ≤ 2 := by
      have : Real.log ρ / Real.log 3 = 1 + δ₀ := by dsimp [δ₀]; ring
      dsimp [ε] at hη_eps; linarith
    let bGrid : ℕ → ℝ := fun i => -2 + (i : ℝ) * (ε / 2)
    choose F_bin hF_mem hF_card using fun i : ℕ =>
      beatty_strip_word_finset_card_bound (bGrid i) δ' p q n hδ'_nn hδ'_lt1 hq1 hcop happrox
    set F_all := (Finset.range B).biUnion F_bin
    set w := parityVec S x_min
    have hw_in_Fall : ∀ t ∈ Finset.range S, cyclicSubword w t n ∈ F_all := by
      intro t ht
      obtain ⟨a_t, hat_lo, hat_hi, hstrip_t⟩ :=
        stripEnt_cycle_subword_in_strip S x_min x_max t n ρ hS (by omega) (by linarith)
          hcyc hmin hmax_le hspread (Finset.mem_range.mp ht) hn_le_S
      have hat_ge_neg2 : -2 ≤ a_t := by linarith
      set idx := ⌊(a_t + 2) / (ε / 2)⌋₊
      have hidx_lt : idx < B := by
        dsimp [idx, B]
        rw [Nat.floor_lt (div_nonneg (by linarith) (by positivity))]
        rw [div_lt_iff₀ (by positivity)]
        have hceil_B : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hm := (div_le_iff₀ hε_pos).mp hceil_B
        push_cast; linarith
      have hb_lo : bGrid idx ≤ a_t := by
        have hfl := Nat.floor_le (div_nonneg (by linarith : 0 ≤ a_t + 2) (by positivity : (0 : ℝ) ≤ ε / 2))
        have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hfl
        dsimp [bGrid, idx]; linarith
      have hb_hi : a_t < bGrid idx + ε / 2 := by
        have hfl : (a_t + 2) / (ε / 2) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hfl
        dsimp [bGrid]; linarith
      refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx_lt, ?_⟩
      refine hF_mem idx (cyclicSubword w t n) (cyclicSubword_length w t n) fun j hj => ?_
      obtain ⟨hj_lo, hj_hi⟩ := hstrip_t j hj
      refine ⟨by linarith, ?_⟩
      have hW0_eq : Real.log ρ / Real.log 3 - 1 = δ₀ := rfl
      rw [hW0_eq] at hj_hi
      dsimp [δ']; linarith
    have hFall_lt_S : F_all.card < S := by
      set E_exp := (n / q + 1) * (⌊(q : ℝ) * δ'⌋₊ + 3)
      have hcard_le : F_all.card ≤ B * 2 ^ E_exp := by
        calc F_all.card ≤ ∑ i ∈ Finset.range B, (F_bin i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.range B, 2 ^ E_exp := Finset.sum_le_sum fun i _ => hF_card i
          _ = B * 2 ^ E_exp := by simp
      have hE_le : (E_exp : ℝ) * Real.log 2 ≤ (r_rate * K) * Real.log (S : ℝ) + C_exp := by
        have hfl_le : ((⌊(q : ℝ) * δ'⌋₊ + 3 : ℕ) : ℝ) ≤ (q : ℝ) * r_rate := by
          have h1 : (⌊(q : ℝ) * δ'⌋₊ : ℝ) ≤ (q : ℝ) * δ' := Nat.floor_le (by positivity)
          have h3 : (3 : ℝ) ≤ (q : ℝ) * ε :=
            ((div_le_iff₀ hqR_pos).mp h3q_le_ε).trans_eq (mul_comm _ _)
          push_cast; dsimp [r_rate]; linarith
        have hdiv_le : ((n / q + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) + 1 := by
          have hnq : ((n / q : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n q
          have hd := (le_div_iff₀ hqR_pos).mpr hnq
          push_cast; linarith
        have hprod_E : (E_exp : ℝ) ≤ r_rate * (n : ℝ) + (q : ℝ) * r_rate := by
          have heq_E : (E_exp : ℝ) = ((n / q + 1 : ℕ) : ℝ) * ((⌊(q : ℝ) * δ'⌋₊ + 3 : ℕ) : ℝ) := by
            dsimp [E_exp]; push_cast; rfl
          rw [heq_E]
          calc ((n / q + 1 : ℕ) : ℝ) * ((⌊(q : ℝ) * δ'⌋₊ + 3 : ℕ) : ℝ)
              ≤ ((n : ℝ) / (q : ℝ) + 1) * ((q : ℝ) * r_rate) :=
                mul_le_mul hdiv_le hfl_le (by positivity) (by positivity)
            _ = r_rate * (n : ℝ) + (q : ℝ) * r_rate := by field_simp [hqR_pos.ne']
        have hm1 := mul_le_mul_of_nonneg_right hprod_E hlog2_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hn_ub hr_pos.le
        have hm3 := mul_le_mul_of_nonneg_right hm2 hlog2_pos.le
        have hKR : r_rate * ((K / Real.log 2) * Real.log (S : ℝ) + C_n0) * Real.log 2 =
            (r_rate * K) * Real.log (S : ℝ) + r_rate * C_n0 * Real.log 2 := by
          field_simp [hlog2_pos.ne']
        dsimp [C_exp]; linarith
      have h2E_le : (B : ℝ) * (2 : ℝ) ^ E_exp ≤ (B : ℝ) * Real.exp C_exp * (S : ℝ) ^ (1 - γ) := by
        have hexp_E : (2 : ℝ) ^ E_exp = Real.exp ((E_exp : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast 2 E_exp, Real.rpow_def_of_pos (by norm_num), mul_comm]
        rw [hexp_E]
        have hexp_mono := Real.exp_le_exp.mpr hE_le
        have hexp_rhs : Real.exp ((r_rate * K) * Real.log (S : ℝ) + C_exp) =
            Real.exp C_exp * (S : ℝ) ^ (1 - γ) := by
          rw [Real.exp_add, mul_comm _ (Real.exp C_exp), Real.rpow_def_of_pos hS_posR]
          congr 2; dsimp [γ]; ring
        rw [hexp_rhs] at hexp_mono
        calc (B : ℝ) * Real.exp ((E_exp : ℝ) * Real.log 2)
            ≤ (B : ℝ) * (Real.exp C_exp * (S : ℝ) ^ (1 - γ)) :=
              mul_le_mul_of_nonneg_left hexp_mono (Nat.cast_nonneg _)
          _ = (B : ℝ) * Real.exp C_exp * (S : ℝ) ^ (1 - γ) := by ring
      have hstrict_S : (B : ℝ) * Real.exp C_exp * (S : ℝ) ^ (1 - γ) < (S : ℝ) := by
        have hBC_lt : (B : ℝ) * Real.exp C_exp < (S : ℝ) ^ γ := by
          have h1 : (B : ℝ) * Real.exp C_exp < u_g := by
            have : 0 < (2 / γ) * (K / Real.log 2) + C_n0 := by positivity
            dsimp [M_big] at hu_ge_M; linarith
          rw [← hug_sq]
          calc (B : ℝ) * Real.exp C_exp < u_g * 1 := by linarith
            _ ≤ u_g * u_g := mul_le_mul_of_nonneg_left hug1 hug_pos.le
        have hpow_pos : 0 < (S : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hS_posR _
        calc (B : ℝ) * Real.exp C_exp * (S : ℝ) ^ (1 - γ)
            < (S : ℝ) ^ γ * (S : ℝ) ^ (1 - γ) := mul_lt_mul_of_pos_right hBC_lt hpow_pos
          _ = (S : ℝ) := by rw [← Real.rpow_add hS_posR]; norm_num
      have hcard_R : (F_all.card : ℝ) < (S : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast hcard_le) (lt_of_le_of_lt h2E_le hstrict_S)
      exact_mod_cast hcard_R
    have hcard_lt_range : F_all.card < (Finset.range S).card := by simpa using hFall_lt_S
    obtain ⟨s₁, hs1_mem, s₂, hs2_mem, hne_s, hrep⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt_range hw_in_Fall
    have hs1 : s₁ < S := Finset.mem_range.mp hs1_mem
    have hs2 : s₂ < S := Finset.mem_range.mp hs2_mem
    set t₁ := (s₁ + n) % S
    set t₂ := (s₂ + n) % S
    have hsub_mod : ∀ (u : List Bool) (t L : ℕ), cyclicSubword u (t % u.length) L = cyclicSubword u t L := by
      intro u t L; unfold cyclicSubword; congr 1; funext j; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hpast1 : cyclicSubword w (t₁ + n * S - n) n = cyclicSubword w s₁ n := by
      rw [← hsub_mod w (t₁ + n * S - n) n, parityVec_length]
      have hm := mod_sub_add_cancel_left s₁ n S hS
      dsimp only [t₁]; rw [hm, Nat.mod_eq_of_lt hs1]
    have hpast2 : cyclicSubword w (t₂ + n * S - n) n = cyclicSubword w s₁ n := by
      rw [← hsub_mod w (t₂ + n * S - n) n, parityVec_length]
      have hm := mod_sub_add_cancel_left s₂ n S hS
      dsimp only [t₂]; rw [hm, Nat.mod_eq_of_lt hs2, hrep]
    have hcoll := distinct_cycle_states_bidirectional_collision_floor S x_min n 0 t₁ t₂ x_max
      hS (by omega) hcyc hprim (Nat.mod_lt _ hS) (Nat.mod_lt _ hS)
      (add_mod_ne_add_mod s₁ s₂ n S hs1 hs2 hne_s) hmax_le
      (cyclicSubword w s₁ n) [] (cyclicSubword_length w s₁ n) rfl hpast1 hpast2
      (by simp [cyclicSubword]) (by simp [cyclicSubword])
    set M := shortcutOnes (cyclicSubword w s₁ n)
    have h3M_lt_xmax : (3 : ℝ) ^ M < (x_max : ℝ) := by
      have hnat : 3 ^ M < x_max := by simpa using lt_of_lt_of_le hcoll.1 hcoll.2
      exact_mod_cast hnat
    obtain ⟨a_s1, ha_s1_lo, _, hstrip_s1⟩ :=
      stripEnt_cycle_subword_in_strip S x_min x_max s₁ n ρ hS (by omega) (by linarith)
        hcyc hmin hmax_le hspread hs1 hn_le_S
    have hstrip_end := (hstrip_s1 n (by rw [cyclicSubword_length])).1
    rw [List.take_of_length_le (by rw [cyclicSubword_length])] at hstrip_end
    have hM_ge : -2 ≤ (M : ℝ) - (n : ℝ) * (Real.log 2 / Real.log 3) := by linarith
    have hn_log2_le : (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 2) * Real.log 3 := by
      have hm := mul_le_mul_of_nonneg_right
        (show (n : ℝ) * (Real.log 2 / Real.log 3) ≤ (M : ℝ) + 2 by linarith) hlog3_pos.le
      have heq : (n : ℝ) * (Real.log 2 / Real.log 3) * Real.log 3 = (n : ℝ) * Real.log 2 := by
        field_simp [hlog3_pos.ne']
      linarith
    have h2n_le_9_3M : (2 : ℝ) ^ n ≤ 9 * (3 : ℝ) ^ M := by
      have hexp := Real.exp_le_exp.mpr hn_log2_le
      have hl : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hr : Real.exp (((M : ℝ) + 2) * Real.log 3) = 9 * (3 : ℝ) ^ M := by
        have hadd : ((M : ℝ) + 2) * Real.log 3 = ((2 : ℕ) : ℝ) * Real.log 3 + (M : ℝ) * Real.log 3 := by
          push_cast; ring
        rw [hadd, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
      rwa [hl, hr] at hexp
    have h9xmax_lt_2n : 9 * (x_max : ℝ) < (2 : ℝ) ^ n := by
      have hexp := Real.exp_lt_exp.mpr hn_lb
      have hr : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hl : Real.exp (K * Real.log (S : ℝ) + Real.log (9 * ρ * C_poly + 1)) =
          (9 * ρ * C_poly + 1) * (S : ℝ) ^ K := by
        rw [Real.exp_add, mul_comm _ (Real.exp (Real.log _)),
          Real.exp_log (by positivity), mul_comm K _, ← Real.rpow_def_of_pos hS_posR]
      rw [hl, hr] at hexp
      have hxmax_ub : (x_max : ℝ) ≤ ρ * C_poly * (S : ℝ) ^ K := by
        calc (x_max : ℝ) ≤ ρ * (x_min : ℝ) := hspread
          _ ≤ ρ * (C_poly * (S : ℝ) ^ K) := mul_le_mul_of_nonneg_left hxmin_poly (by linarith)
          _ = ρ * C_poly * (S : ℝ) ^ K := by ring
      have hSK_pos : 0 < (S : ℝ) ^ K := Real.rpow_pos_of_pos hS_posR _
      linarith
    linarith

/-- **Principal Declaration 2 (`global_spread_beyond_three_effective_threshold`):**
1. **Parametric `(K, C_poly)` Strip-Entropy Threshold:** Excludes any polynomial-minimum cycle
   family `(x_min : ℝ) ≤ C_poly * (S : ℝ) ^ K` (`2 ≤ K`) with `log ρ / log 3 < 1 + 1 / K`.
2. **Global Subshift-Free Spread Floor (`ρ < 3 ^ (15 / 14)`):** For every `ρ < 3 ^ (15 / 14 : ℝ)`
   (`≈ 3.2449`), there exists `S₀` beyond which no primitive non-trivial positive cycle (convergent
   or non-convergent) satisfies `(x_max : ℝ) ≤ ρ * (x_min : ℝ)`.
3. **Subshift-Free Non-Convergent `3√3` Exclusion (`5 * x_min < 2 * S^2`):** For every
   `ρ < 3 * Real.sqrt 3` (`≈ 5.196`), there exists `S₀` beyond which no non-convergent primitive
   non-trivial positive cycle (`5 * x_min < 2 * S^2`) satisfies `(x_max : ℝ) ≤ ρ * (x_min : ℝ)`. -/
theorem global_spread_beyond_three_effective_threshold :
    (∀ (K C_poly ρ : ℝ), 2 ≤ K → 0 < C_poly →
      (ρ ≤ 3 ∨ (3 ≤ ρ ∧ Real.log ρ / Real.log 3 < 1 + 1 / K)) →
      ∃ S₀ : ℕ, ∀ (S x_min x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (∀ t < S, iterShortcut t x_min ≤ x_max) →
        (x_min : ℝ) ≤ C_poly * (S : ℝ) ^ K →
        (x_max : ℝ) ≤ ρ * (x_min : ℝ) → False) ∧
    (∀ ρ : ℝ, ρ < (3 : ℝ) ^ (15 / 14 : ℝ) →
      ∃ S₀ : ℕ, ∀ (S x_min x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (∀ t < S, iterShortcut t x_min ≤ x_max) →
        (x_max : ℝ) ≤ ρ * (x_min : ℝ) → False) ∧
    (∀ ρ : ℝ, ρ < 3 * Real.sqrt 3 →
      ∃ S₀ : ℕ, ∀ (S x_min x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (∀ t < S, iterShortcut t x_min ≤ x_max) →
        5 * x_min < 2 * S ^ 2 →
        (x_max : ℝ) ≤ ρ * (x_min : ℝ) → False) := by
  refine ⟨stripEnt_parametric_poly_spread_exclusion, ?_, ?_⟩
  · intro ρ hρ_lt
    rcases CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.2 with ⟨C₁₃, hC13_pos, hk13⟩
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hcase : ρ ≤ 3 ∨ (3 ≤ ρ ∧ Real.log ρ / Real.log 3 < 1 + 1 / (14 : ℝ)) := by
      rcases le_or_gt ρ 3 with hle | hgt
      · exact Or.inl hle
      · right
        refine ⟨hgt.le, ?_⟩
        have hl := Real.log_lt_log (by linarith) hρ_lt
        rw [Real.log_rpow (by norm_num)] at hl
        have hd := (div_lt_iff₀ hlog3_pos).mpr (by linarith : Real.log ρ < (15 / 14 : ℝ) * Real.log 3)
        linarith
    obtain ⟨S₀, hS0⟩ := stripEnt_parametric_poly_spread_exclusion 14 (C₁₃ / 3) ρ
      (by norm_num) (by positivity) hcase
    exact ⟨S₀, fun S x_min x_max hge hS hx3 hcyc hprim hmin hmax_le hspread =>
      hS0 S x_min x_max hge hS hx3 hcyc hprim hmin hmax_le
        (hk13 S x_min hS (by omega) hcyc hmin) hspread⟩
  · intro ρ hρ_lt
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hcase : ρ ≤ 3 ∨ (3 ≤ ρ ∧ Real.log ρ / Real.log 3 < 1 + 1 / (2 : ℝ)) := by
      rcases le_or_gt ρ 3 with hle | hgt
      · exact Or.inl hle
      · right
        refine ⟨hgt.le, ?_⟩
        have hsq : ρ ^ (2 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by
          have hp := pow_lt_pow_left₀ hρ_lt (by linarith) (by decide : 2 ≠ 0)
          have hrhs : (3 * Real.sqrt 3) ^ (2 : ℕ) = (3 : ℝ) ^ (3 : ℕ) := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rwa [hrhs] at hp
        have hl := Real.log_lt_log (by positivity) hsq
        rw [Real.log_pow, Real.log_pow] at hl
        norm_num at hl
        have hd := (div_lt_iff₀ hlog3_pos).mpr (by linarith : Real.log ρ < (3 / 2 : ℝ) * Real.log 3)
        linarith
    obtain ⟨S₀, hS0⟩ := stripEnt_parametric_poly_spread_exclusion 2 (2 / 5) ρ
      (by norm_num) (by norm_num) hcase
    refine ⟨S₀, fun S x_min x_max hge hS hx3 hcyc hprim hmin hmax_le hsubq hspread => ?_⟩
    have hxmin_2 : (x_min : ℝ) ≤ (2 / 5 : ℝ) * (S : ℝ) ^ (2 : ℝ) := by
      have hR : 5 * (x_min : ℝ) < 2 * (S : ℝ) ^ (2 : ℕ) := by exact_mod_cast hsubq
      rw [show (S : ℝ) ^ (2 : ℝ) = (S : ℝ) ^ (2 : ℕ) by norm_cast]
      linarith
    exact hS0 S x_min x_max hge hS hx3 hcyc hprim hmin hmax_le hxmin_2 hspread

end CollatzAnalytic.StripEntropySpreadThreshold

/- APAF Bioinformatics | StripEntropySpreadThreshold.lean | Approved | 2026-12-07 -/
