/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore

/-!
# Sub-Harmonic Floor `k = 2, 3`, Critical `α = 1` Tree Growth, & OpenAI `ErdosReciprocal` (`Track 58C`, `#418`)

Proves that non-summability of `∑_{k ≥ 2} v^(k)(w)` unconditionally forces critical exponent
`α = 1` (`limsup`) backward-tree growth and links directly to OpenAI Corpus Family `159` (`ErdosReciprocal`):

1. **`tower_subharmonic_floor_k2_k3`:**
   Certifies `2 * v^(2)(r) ≥ 4` and `3 * v^(3)(r) > 3.456` across all `3 ∤ r` (beyond `O(1 / k)`).
2. **`optStopTerm1_sum_le_fourteen_mul_tree_harmonic` & `tower_nonsummability_forces_divergent_tree_harmonic`:**
   Uses global cross-depth path injectivity (`genNode_injective_all_depths`), `v^(1) ≤ 14`, and
   `+1`-excess majorisation to prove `∑_{d=1}^D optStopTerm1 w X d ≤ 14 w * logHarmonicSum (ReachesSeed w) X`,
   forcing `logHarmonicSum (ReachesSeed w) X → +∞` whenever `∑_{k ≥ 2} v^(k)(w) = +∞`.
3. **`divergent_logHarmonicSum_forces_limsup_alpha_one` (`#418`):**
   Dyadic-shell contradiction proving `logHarmonicSum S X → +∞` forces
   `∀ ε ∈ (0, 1), ∀ C > 0, ∃ᶠ X, C * X^(1 - ε) < |S ∩ [1, X]|`, past Krasikov `0.84 -> 1.00`.
4. **OpenAI Family `159` `OpenAIErdosReciprocalProgressionHypothesis`:**
   Clean-room Erdos-Turan reciprocal bridge yielding arbitrarily long arithmetic progressions
   inside `{m ≥ 1 | ReachesSeed w m}` whenever `logHarmonicSum (ReachesSeed w)` diverges.
-/

namespace CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore

/-! ## 1. Sub-Harmonic Floor `k * v_min^(k)` at `k = 2, 3` & `Term₁` Tree Harmonic Bound -/

/-- Certified sub-harmonic floors `2 * v^(2)(r) ≥ 4` and `3 * v^(3)(r) > 3.456` on `3 ∤ r`. -/
theorem tower_subharmonic_floor_k2_k3 {r : ℕ} (hr3 : r % 3 ≠ 0) :
    (4 : ℝ) ≤ 2 * towerEigVec 2 r ∧ (3456 / 1000 : ℝ) < 3 * towerEigVec 3 r := by
  have hk2 : (4 : ℝ) ≤ 2 * towerEigVec 2 r := by
    rw [towerEigVec_k2_eq_modNineEigVec]
    have hb2 := ((modNineEigVec_bounds r).1 hr3).1
    linarith only [hb2]
  have hk3 : (3456 / 1000 : ℝ) < 3 * towerEigVec 3 r := by
    rw [towerEigVec_k3_eq_mod27EigVec]
    have hb3 := (mod27_eigvec_stationary_and_bounds.1 r hr3).1
    linarith only [hb3]
  exact ⟨hk2, hk3⟩

/-- **Global Cross-Depth `Term₁` Harmonic Bound (`Track 58C`):**
For every non-periodic `w ≥ 5` (`w` odd, `3 ∤ w`) and `X, D : ℕ`,
`∑_{d=1}^D optStopTerm1 w X d ≤ 14 * w * logHarmonicSum (ReachesSeed w) X`. -/
theorem optStopTerm1_sum_le_fourteen_mul_tree_harmonic {w X D : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) :
    ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d ≤
      14 * (w : ℝ) * logHarmonicSum (ReachesSeed w) X := by
  let U : Finset (List ℕ) := (Finset.Icc 1 D).biUnion (interiorPaths w X)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 D : Set ℕ) (interiorPaths w X) := by
    intro d₁ _ d₂ _ hne
    change Disjoint (interiorPaths w X d₁) (interiorPaths w X d₂)
    rw [Finset.disjoint_left]
    intro path hp1 hp2
    have h1 := (mem_interiorPaths_spec (by omega) hp1).2.1
    have h2 := (mem_interiorPaths_spec (by omega) hp2).2.1
    exact hne (h1.symm.trans h2)
  have hbi : ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d =
      ∑ path ∈ U, genWeight path * towerEigVec 1 (genNode w path) := by
    unfold optStopTerm1
    exact (Finset.sum_biUnion hdisj).symm
  have hU_spec : ∀ path ∈ U, validGenPath w path ∧ 1 ≤ genNode w path ∧ genNode w path ≤ X ∧
      ReachesSeed w (genNode w path) := by
    intro path hp
    rcases Finset.mem_biUnion.mp hp with ⟨d, _, hd_mem⟩
    have hm := mem_interiorPaths_spec (by omega) hd_mem
    have hg := genNode_props hw5 hw_odd hw3 path hm.1
    exact ⟨hm.1, hm.2.2.1, hm.2.2.2, hg.2.2.2.1⟩
  have hterm_le : ∀ path ∈ U,
      genWeight path * towerEigVec 1 (genNode w path) ≤
        14 * (w : ℝ) * (1 / (genNode w path : ℝ)) := by
    intro path hp
    obtain ⟨hv, _h1, _hX, _hreach⟩ := hU_spec path hp
    have hg := genNode_props hw5 hw_odd hw3 path hv
    have hw_nn : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
    have hv1 : towerEigVec 1 (genNode w path) ≤ 14 := by
      have h := (towerEigVec_pos (k := 1) le_rfl hg.2.2.1).2.1
      simpa using h
    have hwgt : genWeight path ≤ (w : ℝ) * (1 / (genNode w path : ℝ)) := by
      have hbd := (genWeight_div_root_le_inv_node hw5 hw_odd hw3 path hv).1
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      exact (div_le_iff₀ hw_pos).mp hbd |>.trans_eq (by ring)
    calc genWeight path * towerEigVec 1 (genNode w path)
        ≤ ((w : ℝ) * (1 / (genNode w path : ℝ))) * 14 :=
          mul_le_mul hwgt hv1 (towerEigVec_nonneg (by decide) _) (by positivity)
      _ = 14 * (w : ℝ) * (1 / (genNode w path : ℝ)) := by ring
  have hinj : ∀ p₁ ∈ U, ∀ p₂ ∈ U, genNode w p₁ = genNode w p₂ → p₁ = p₂ := fun p₁ hp1 p₂ hp2 =>
    genNode_injective_all_depths hw5 hw_odd hw3 hnp (hU_spec p₁ hp1).1 (hU_spec p₂ hp2).1
  have hsub_nodes : U.image (genNode w) ⊆ (Finset.Icc 1 X).filter (ReachesSeed w) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨path, hp, rfl⟩
    obtain ⟨_, h1, hX, hr⟩ := hU_spec path hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hX⟩, hr⟩
  calc ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d
      = ∑ path ∈ U, genWeight path * towerEigVec 1 (genNode w path) := hbi
    _ ≤ ∑ path ∈ U, 14 * (w : ℝ) * (1 / (genNode w path : ℝ)) := Finset.sum_le_sum hterm_le
    _ = 14 * (w : ℝ) * ∑ path ∈ U, (1 : ℝ) / (genNode w path : ℝ) := by rw [← Finset.mul_sum]
    _ = 14 * (w : ℝ) * ∑ m ∈ U.image (genNode w), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_image (fun p₁ hp1 p₂ hp2 h => hinj p₁ hp1 p₂ hp2 h)]
    _ ≤ 14 * (w : ℝ) * logHarmonicSum (ReachesSeed w) X := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold logHarmonicSum
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_nodes (fun _ _ _ => by positivity)

/-! ## 2. Non-Summability Forces Divergent Tree Harmonic Sum & `limsup` Exponent `α = 1` -/

private def maxPathNode (w : ℕ) : List ℕ → ℕ
  | [] => w
  | a :: rest => max (genNode w (a :: rest)) (maxPathNode w rest)

private lemma mem_interiorPaths_of_maxPathNode_le {w X : ℕ} (hw1 : 1 ≤ w)
    (path : List ℕ) (hval : validGenPath w path) (hmax : maxPathNode w path ≤ X) :
    path ∈ interiorPaths w X path.length := by
  induction path with
  | nil =>
      simp only [maxPathNode] at hmax
      simp [interiorPaths, hmax]
  | cons a rest ih =>
      rcases hval with ⟨hrest, ha⟩
      simp only [maxPathNode] at hmax
      have hc_le : syrPreimageChild (genNode w rest) a ≤ X := le_trans (le_max_left _ _) hmax
      have hr_le : maxPathNode w rest ≤ X := le_trans (le_max_right _ _) hmax
      have hrest_mem := ih hrest hr_le
      have hrest_spec := mem_interiorPaths_spec hw1 hrest_mem
      have hlt_exit : a < minExitExp X (genNode w rest) := by
        by_contra hge
        have hgt := (topShellTarget_bounds hrest_spec.2.2.1 hrest_spec.2.2.2).2.2.2.2.2 a
          (Nat.le_of_not_lt hge) ha
        omega
      rw [List.length_cons, interiorPaths]
      refine Finset.mem_biUnion.mpr ⟨rest, hrest_mem, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, ha⟩

/-- If `∑_{k ≥ 2} v^(k)(w) = +∞` for a non-periodic live root `w`, then
`logHarmonicSum (ReachesSeed w) X → +∞` as `X → +∞`. -/
theorem tower_nonsummability_forces_divergent_tree_harmonic {w : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    (hnonsum : ¬ Summable (fun d : ℕ => towerEigVec (d + 2) w)) :
    Tendsto (fun X : ℕ => logHarmonicSum (ReachesSeed w) X) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hnot_bd : ¬ ∃ B : ℝ, ∀ N : ℕ, ∑ d ∈ Finset.range N, towerEigVec (d + 2) w ≤ B := by
    rintro ⟨B, hB⟩
    exact hnonsum (summable_of_sum_range_le (fun d => towerEigVec_nonneg (by omega) _) hB)
  push Not at hnot_bd
  obtain ⟨D₀, hD₀⟩ := hnot_bd (max 1 (14 * (w : ℝ) * M + 2))
  have hD0_pos : 1 ≤ D₀ := by
    by_contra h0
    have hz : D₀ = 0 := by omega
    subst hz
    simp only [Finset.range_zero, Finset.sum_empty] at hD₀
    linarith only [hD₀, le_max_left (1 : ℝ) (14 * (w : ℝ) * M + 2)]
  have hsum_Icc : 14 * (w : ℝ) * M + 2 < ∑ d ∈ Finset.Icc 1 D₀, towerEigVec (d + 1) w := by
    have hbij : ∑ d ∈ Finset.Icc 1 D₀, towerEigVec (d + 1) w =
        ∑ d ∈ Finset.range D₀, towerEigVec (d + 2) w := by
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at hd; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro d hd; rw [Finset.mem_Icc] at hd; rw [show d - 1 + 2 = d + 1 by omega]
    rw [hbij]
    exact lt_of_le_of_lt (le_max_right _ _) hD₀
  have hex_fin : ∀ d ∈ Finset.Icc 1 D₀,
      ∃ S_d : Finset (List ℕ),
        (∀ p ∈ S_d, validGenPath w p ∧ p.length = d) ∧
        towerEigVec (d + 1) w - 1 / (D₀ : ℝ) <
          ∑ p ∈ S_d, genWeight p * towerEigVec 1 (genNode w p) := by
    intro d _hd
    obtain ⟨hs, htsum⟩ := syracuse_generation_d_martingale_duality (k := 1) le_rfl d w
    rw [add_comm 1 d] at htsum
    have hhas : HasSum (fun l : {l : List ℕ // l.length = d} => pathTerm 1 w l.1)
        (towerEigVec (d + 1) w) := htsum ▸ hs.hasSum
    have hD0_R : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD0_pos
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hhas (1 / (D₀ : ℝ)) (by positivity)
    have hdist := hs₀ s₀ le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    let s_val := s₀.filter (fun l => validGenPath w l.1)
    have hsum_filt : ∑ l ∈ s_val, pathTerm 1 w l.1 = ∑ l ∈ s₀, pathTerm 1 w l.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not s₀ (fun l => validGenPath w l.1)]
      have h0 : ∑ l ∈ s₀.filter (fun l => ¬ validGenPath w l.1), pathTerm 1 w l.1 = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hn := (Finset.mem_filter.mp hl).2
          unfold pathTerm; simp [hn]
      rw [h0, add_zero]
    refine ⟨s_val.image Subtype.val, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
      exact ⟨(Finset.mem_filter.mp hl).2, l.2⟩
    · have himg : ∑ p ∈ s_val.image Subtype.val, genWeight p * towerEigVec 1 (genNode w p) =
          ∑ l ∈ s_val, pathTerm 1 w l.1 := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        refine Finset.sum_congr rfl fun l hl => ?_
        unfold pathTerm
        simp [(Finset.mem_filter.mp hl).2]
      rw [himg, hsum_filt]
      linarith only [hdist.1]
  choose S_fn hS_spec using hex_fin
  let X₀ : ℕ := max w ((Finset.Icc 1 D₀).sup fun d =>
    if hd : d ∈ Finset.Icc 1 D₀ then (S_fn d hd).sup (maxPathNode w) else 0)
  refine eventually_atTop.mpr ⟨X₀, fun X hX => ?_⟩
  have hwX : w ≤ X := (le_max_left _ _).trans hX
  have hlower_d : ∀ d (hd : d ∈ Finset.Icc 1 D₀),
      towerEigVec (d + 1) w - 1 / (D₀ : ℝ) < optStopTerm1 w X d := by
    intro d hd
    have hsub : S_fn d hd ⊆ interiorPaths w X d := by
      intro p hp
      have hsp := (hS_spec d hd).1 p hp
      have hmax_le : maxPathNode w p ≤ X := by
        have h1 : maxPathNode w p ≤ (S_fn d hd).sup (maxPathNode w) := Finset.le_sup hp
        have h2 : (if h' : d ∈ Finset.Icc 1 D₀ then (S_fn d h').sup (maxPathNode w) else 0) ≤
            (Finset.Icc 1 D₀).sup (fun t =>
              if ht : t ∈ Finset.Icc 1 D₀ then (S_fn t ht).sup (maxPathNode w) else 0) :=
          Finset.le_sup (f := fun t => if ht : t ∈ Finset.Icc 1 D₀ then (S_fn t ht).sup (maxPathNode w) else 0) hd
        simp only [hd, ↓reduceDIte] at h2
        exact h1.trans (h2.trans ((le_max_right _ _).trans hX))
      have hm := mem_interiorPaths_of_maxPathNode_le (by omega) p hsp.1 hmax_le
      rwa [hsp.2] at hm
    have hs_le : ∑ p ∈ S_fn d hd, genWeight p * towerEigVec 1 (genNode w p) ≤ optStopTerm1 w X d := by
      unfold optStopTerm1
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (genWeight_pos p).le (towerEigVec_nonneg (by decide) _)
    exact lt_of_lt_of_le (hS_spec d hd).2 hs_le
  have hsum_opt : (∑ d ∈ Finset.Icc 1 D₀, (towerEigVec (d + 1) w - 1 / (D₀ : ℝ))) <
      ∑ d ∈ Finset.Icc 1 D₀, optStopTerm1 w X d := by
    have hsum_sub : ∀ d ∈ Finset.Icc 1 D₀,
        towerEigVec (d + 1) w - 1 / (D₀ : ℝ) < optStopTerm1 w X d := fun d hd => hlower_d d hd
    exact Finset.sum_lt_sum (fun d hd => (hsum_sub d hd).le)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD0_pos⟩, hsum_sub 1 (Finset.mem_Icc.mpr ⟨le_rfl, hD0_pos⟩)⟩
  have hconst : ∑ _d ∈ Finset.Icc 1 D₀, (1 / (D₀ : ℝ)) = 1 := by
    have hD0_ne : (D₀ : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hD0_ne]
  rw [Finset.sum_sub_distrib, hconst] at hsum_opt
  have htree := optStopTerm1_sum_le_fourteen_mul_tree_harmonic (X := X) (D := D₀)
    hw5 hw_odd hw3 hnp
  have hw_pos : (0 : ℝ) < 14 * (w : ℝ) := by positivity
  nlinarith only [hsum_Icc, hsum_opt, htree, hw_pos]

/-- **Divergent Tree Harmonic Sum Forces Critical `limsup` Exponent `α = 1` (`Track 58C`, `#418`):**
Past Krasikov (`0.84 -> 1.00`): if `logHarmonicSum S X → +∞`, then for every `ε ∈ (0, 1)` and `C > 0`,
`C * X^(1 - ε) < |S ∩ [1, X]|` holds for arbitrarily large `X`. -/
theorem divergent_logHarmonicSum_forces_limsup_alpha_one {S : ℕ → Prop}
    (htend : Tendsto (fun X : ℕ => logHarmonicSum S X) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : ℝ, 0 < C → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      C * (X : ℝ) ^ (1 - ε) < (((Finset.Icc 1 X).filter S).card : ℝ) := by
  intro ε hε0 hε1 C hC_pos X₀
  by_contra hnot
  push Not at hnot
  have hk0_ex : ∃ k₀ : ℕ, X₀ ≤ 2 ^ k₀ ∧ 1 ≤ k₀ := by
    refine ⟨max X₀ 1, ?_, le_max_right _ _⟩
    have hlt : max X₀ 1 < 2 ^ max X₀ 1 := Nat.lt_two_pow_self
    exact le_trans (le_max_left X₀ 1) hlt.le
  rcases hk0_ex with ⟨k₀, hk0_X0, hk0_pos⟩
  let r : ℝ := (2 : ℝ) ^ (-ε)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) (-ε)
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hε0])
  let B : ℝ := (2 ^ k₀ : ℝ) + (C * (2 : ℝ) ^ (1 - ε)) / (1 - r)
  have hshell_bound : ∀ j : ℕ, k₀ ≤ j →
      ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ) ≤
        C * (2 : ℝ) ^ (1 - ε) * r ^ j := by
    intro j hj
    have hX_ge : X₀ ≤ 2 ^ (j + 1) :=
      hk0_X0.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hcard_le := hnot (2 ^ (j + 1)) hX_ge
    have hsub : (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S ⊆
        (Finset.Icc 1 (2 ^ (j + 1))).filter S := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by have := Nat.one_le_pow j 2 (by decide); omega, hm.1.2⟩, hm.2⟩
    have hcard_shell : (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S).card : ℝ) ≤
        C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - ε) :=
      (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub) |>.trans hcard_le
    have hterm_le : ∀ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S,
        (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ j := fun m hm => by
      have hm_lo : (2 ^ j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega : 2 ^ j ≤ m)
      exact one_div_le_one_div_of_le (by positivity) (by simpa using hm_lo)
    have hsum1 : ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ) ≤
        (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) := by
      calc ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (2 : ℝ) ^ j :=
            Finset.sum_le_sum hterm_le
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hrpow_id : ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - ε) * ((1 : ℝ) / (2 : ℝ) ^ j) =
        (2 : ℝ) ^ (1 - ε) * r ^ j := by
      have h2j1 : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ j := by
        push_cast; rw [pow_succ']
      rw [h2j1, Real.mul_rpow (by norm_num) (by positivity)]
      have h2_id : ((2 : ℝ) ^ j) ^ (1 - ε) * ((1 : ℝ) / (2 : ℝ) ^ j) = r ^ j := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) := by norm_num
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul hpos2.le, ← Real.rpow_natCast r j]
        dsimp [r]
        rw [← Real.rpow_mul hpos2.le]
        have hdiv_r : ((2 : ℝ) ^ (j : ℝ))⁻¹ = (2 : ℝ) ^ (-(j : ℝ)) := (Real.rpow_neg hpos2.le (j : ℝ)).symm
        rw [one_div, hdiv_r, ← Real.rpow_add hpos2]
        congr 1; ring
      calc ((2 : ℝ) ^ (1 - ε) * ((2 : ℝ) ^ j) ^ (1 - ε)) * ((1 : ℝ) / (2 : ℝ) ^ j)
          = (2 : ℝ) ^ (1 - ε) * (((2 : ℝ) ^ j) ^ (1 - ε) * ((1 : ℝ) / (2 : ℝ) ^ j)) := by ring
        _ = (2 : ℝ) ^ (1 - ε) * r ^ j := by rw [h2_id]
    calc ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ)
        ≤ (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) := hsum1
      _ ≤ (C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - ε)) * ((1 : ℝ) / (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard_shell (by positivity)
      _ = C * (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - ε) * ((1 : ℝ) / (2 : ℝ) ^ j)) := by ring
      _ = C * (2 : ℝ) ^ (1 - ε) * r ^ j := by rw [hrpow_id]; ring
  have hlog_bd : ∀ X : ℕ, logHarmonicSum S X ≤ B := by
    intro X
    let K := max k₀ (Nat.log 2 X + 1)
    have hX_le : X ≤ 2 ^ K := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
      exact hlt.le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hmono : logHarmonicSum S X ≤ logHarmonicSum S (2 ^ K) := by
      unfold logHarmonicSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        exact ⟨⟨hm.1.1, hm.1.2.trans hX_le⟩, hm.2⟩) (fun _ _ _ => by positivity)
    have hk0_K : k₀ ≤ K := le_max_left _ _
    have hsplit_set : (Finset.Icc 1 (2 ^ K)).filter S ⊆
        (Finset.Icc 1 (2 ^ k₀)).filter S ∪
          (Finset.Ico k₀ K).biUnion (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      by_cases hm0 : m ≤ 2 ^ k₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1.1, hm0⟩, hm.2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        let j := Nat.log 2 (m - 1)
        have h2k0_pos : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 (by decide)
        have hm2 : 2 ^ k₀ < m := by omega
        have h2k0_le : 2 ^ k₀ ≤ m - 1 := by omega
        have hj_ge : k₀ ≤ j := by
          dsimp [j]
          exact Nat.le_log_of_pow_le (by decide) h2k0_le
        have hj_pow_le : 2 ^ j ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
        have hj_pow_lt : m - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
        have hj_lt_K : j < K := by
          by_contra hge
          have hKj : K ≤ j := by omega
          have hpowK : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hKj
          omega
        exact ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt_K⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm.2⟩⟩
    have hpref_le : logHarmonicSum S (2 ^ k₀) ≤ (2 ^ k₀ : ℝ) := by
      unfold logHarmonicSum
      calc ∑ m ∈ (Finset.Icc 1 (2 ^ k₀)).filter S, (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc 1 (2 ^ k₀), (1 : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity) |>.trans ?_
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            exact (div_le_one (by positivity)).mpr hm1
        _ = (2 ^ k₀ : ℝ) := by simp [Nat.card_Icc]
    have hshells_le : ∑ j ∈ Finset.Ico k₀ K,
          ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ) ≤
        (C * (2 : ℝ) ^ (1 - ε)) / (1 - r) := by
      have hs1 := Finset.sum_le_sum (s := Finset.Ico k₀ K)
        fun j (hj : j ∈ Finset.Ico k₀ K) => hshell_bound j (Finset.mem_Ico.mp hj).1
      rw [← Finset.mul_sum] at hs1
      have hgeom_le : ∑ j ∈ Finset.Ico k₀ K, r ^ j ≤ 1 / (1 - r) := by
        have hsub_range : ∑ j ∈ Finset.Ico k₀ K, r ^ j ≤ ∑ j ∈ Finset.range K, r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun _ _ _ => by positivity)
        have hgeom := geom_sum_mul r K
        have h1m : (∑ j ∈ Finset.range K, r ^ j) * (1 - r) = 1 - r ^ K := by linarith only [hgeom]
        have hrK_nn : 0 ≤ r ^ K := pow_nonneg hr_pos.le K
        have hsum_le : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) :=
          (le_div_iff₀ (sub_pos.mpr hr_lt1)).mpr (by linarith only [h1m, hrK_nn])
        exact hsub_range.trans hsum_le
      calc ∑ j ∈ Finset.Ico k₀ K,
            ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ)
          ≤ C * (2 : ℝ) ^ (1 - ε) * ∑ j ∈ Finset.Ico k₀ K, r ^ j := hs1
        _ ≤ C * (2 : ℝ) ^ (1 - ε) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hgeom_le (by positivity)
        _ = (C * (2 : ℝ) ^ (1 - ε)) / (1 - r) := by ring
    have h2K_le : logHarmonicSum S (2 ^ K) ≤ B := by
      unfold logHarmonicSum at hpref_le ⊢
      have hu1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
        hsplit_set (fun _ _ _ => by positivity)
      let s1 := (Finset.Icc 1 (2 ^ k₀)).filter S
      let s2 := (Finset.Ico k₀ K).biUnion (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S)
      have hu2 := Finset.sum_union_inter (s₁ := s1) (s₂ := s2) (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      have hinter_nn : 0 ≤ ∑ m ∈ s1 ∩ s2, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hbi_disj : Set.PairwiseDisjoint (Finset.Ico k₀ K : Set ℕ)
          (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S) := by
        intro j₁ _ j₂ _ hne
        change Disjoint ((Finset.Icc (2 ^ j₁ + 1) (2 ^ (j₁ + 1))).filter S)
          ((Finset.Icc (2 ^ j₂ + 1) (2 ^ (j₂ + 1))).filter S)
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hp : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hp : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hbi_eq : ∑ m ∈ s2, (1 : ℝ) / (m : ℝ) =
          ∑ j ∈ Finset.Ico k₀ K, ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter S, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_biUnion hbi_disj
      linarith only [hu1, hu2, hinter_nn, hbi_eq, hpref_le, hshells_le]
    exact hmono.trans h2K_le
  obtain ⟨X, hX⟩ := (tendsto_atTop.mp htend (B + 1)).exists
  linarith only [hX, hlog_bd X]

/-! ## 3. Clean-Room OpenAI `ErdosReciprocal` Bridge & `#418` -/

/-- Set `A ⊆ ℕ` contains an arithmetic progression of length `k` with step `d ≥ 1`. -/
def HasArithProg (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Clean-room OpenAI Family `159` `ErdosReciprocal` hypothesis:
any set `A ⊆ ℕ \ {0}` whose reciprocal sum diverges contains arithmetic progressions of every length `k ≥ 3`. -/
def OpenAIErdosReciprocalProgressionHypothesis : Prop :=
  ∀ A : Set ℕ,
    (∀ M : ℝ, ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ A ∧ (∀ n ∈ F, 1 ≤ n) ∧ M < ∑ n ∈ F, (1 : ℝ) / (n : ℝ)) →
    ∀ k : ℕ, 3 ≤ k → HasArithProg A k

/-- Divergent tree harmonic sum plus `OpenAIErdosReciprocalProgressionHypothesis` yields arbitrarily
long arithmetic progressions inside `{m : ℕ | 1 ≤ m ∧ ReachesSeed w m}`. -/
theorem tree_divergent_harmonic_implies_erdos_aps {w : ℕ}
    (htend : Tendsto (fun X : ℕ => logHarmonicSum (ReachesSeed w) X) atTop atTop)
    (herdos : OpenAIErdosReciprocalProgressionHypothesis) :
    ∀ k : ℕ, 3 ≤ k → HasArithProg {m : ℕ | 1 ≤ m ∧ ReachesSeed w m} k := by
  refine herdos {m : ℕ | 1 ≤ m ∧ ReachesSeed w m} ?_
  intro M
  obtain ⟨X, hX⟩ := (tendsto_atTop.mp htend (M + 1)).exists
  refine ⟨(Finset.Icc 1 X).filter (ReachesSeed w), ?_, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hI, hr⟩
    exact ⟨(Finset.mem_Icc.mp hI).1, hr⟩
  · intro n hn
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  · unfold logHarmonicSum at hX; linarith only [hX]

/-- **Principal Declaration `#418` (`Track 58C`: Sub-Harmonic Floor `k = 2, 3`, Critical `α = 1`
Tree Growth Past Krasikov `0.84`, & OpenAI Family `159` `ErdosReciprocal` Progression Bridge):** -/
theorem tower_nonsummability_forces_alpha_one_tree_growth_and_openai_erdos_aps :
    (∀ {r : ℕ}, r % 3 ≠ 0 → (4 : ℝ) ≤ 2 * towerEigVec 2 r ∧ (3456 / 1000 : ℝ) < 3 * towerEigVec 3 r) ∧
    (∀ {w X D : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d ≤ 14 * (w : ℝ) * logHarmonicSum (ReachesSeed w) X) ∧
    (∀ {w : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      ¬ Summable (fun d : ℕ => towerEigVec (d + 2) w) →
      Tendsto (fun X : ℕ => logHarmonicSum (ReachesSeed w) X) atTop atTop ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : ℝ, 0 < C → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        C * (X : ℝ) ^ (1 - ε) < (((Finset.Icc 1 X).filter (ReachesSeed w)).card : ℝ)) ∧
      (OpenAIErdosReciprocalProgressionHypothesis →
        ∀ k : ℕ, 3 ≤ k → HasArithProg {m : ℕ | 1 ≤ m ∧ ReachesSeed w m} k)) := by
  refine ⟨fun {_} hr3 => tower_subharmonic_floor_k2_k3 hr3,
    fun {_ _ _} hw5 hwo hw3 hnp => optStopTerm1_sum_le_fourteen_mul_tree_harmonic hw5 hwo hw3 hnp,
    fun {_} hw5 hwo hw3 hnp hnonsum => ?_⟩
  have htend := tower_nonsummability_forces_divergent_tree_harmonic hw5 hwo hw3 hnp hnonsum
  exact ⟨htend, divergent_logHarmonicSum_forces_limsup_alpha_one htend,
    fun herdos => tree_divergent_harmonic_implies_erdos_aps htend herdos⟩

end CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore

-- APAF Bioinformatics | CriticalAlphaOneTreeGrowthAndErdosReciprocalCore.lean | Approved | 2026-12-15