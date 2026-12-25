/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-!
# Ultrametric Convex Domination & Coifman-Fefferman Base (`#669` Base 2)

Pure-`Finset` unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats`; zero `MeasureTheory`; `collatz_conjecture_closed = false`) base module for `#669`:
re-exports Theorems 1--2 (`K-R1`, `K-R2`) from
`KrasikovUltrametricTreeDoublingAndConvexDominationBase` and proves **Theorem 3 (`K-R3`)**:
pure-`Finset` Ultrametric Coifman-Fefferman on `p = 3, α = 1` yielding (3a) polynomial small-ball
decay, (3b) uniform `A_{1+1/q₀}` & unconditional `hbase`, (3c) power-law Laplace decay, and
(3d) uniform Log-BMO.
-/

namespace CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

export CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase (
  mod_pow_mem_coprimeModP
  statSyracuseDensity_step_ratio_upper_one_step
  statSyracuseDensity_three_one_seed_bounds
  statSyracuseDensity_three_one_tree_doubling_sandwich
  padicBallModP
  ballMeanModP
  mem_padicBallModP_iff
  padicBallModP_self_singleton
  padicBallModP_card_eq
  padicBallModP_nonempty
  padicBallModP_split_children
  statSyracuseDensity_ballMean_eq
  statSyracuseDensity_ultrametric_convex_domination
  statSyracuseDensity_convex_domination_family
  p3_uniform_reverse_holder_three_halves
)

/-! ## 3. Theorem 3 (`K-R3`): Pure-`Finset` Ultrametric Coifman-Fefferman (`p = 3, α = 1`) -/

/-- Stopping set `E(j, v, t) = {r ∈ B_j(v) | ∃ m ∈ [j, M], h_m(r % 3^{1+m}) ≤ t}`. -/
def stopSetThree (c : ℤ) (M j v : ℕ) (t : ℝ) : Finset ℕ :=
  (padicBallModP 3 M j v).filter
    (fun r => ∃ m : ℕ, j ≤ m ∧ m ≤ M ∧ statSyracuseDensity 3 c 1 m (r % 3 ^ (1 + m)) ≤ t)

private lemma stopSetThree_biUnion_eq {c : ℤ} {M j v : ℕ} {T s : ℝ}
    (hp : Nat.Prime 3) (hjM : j < M) (hv : v ∈ coprimeModP 3 (1 + M))
    (hs : s ≤ T) (hgt : T < statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j))) :
    let kids := (Finset.range 3).image (fun i => v % 3 ^ (1 + j) + i * 3 ^ (1 + j))
    stopSetThree c M j v s = kids.biUnion (fun w => stopSetThree c M (j + 1) w s) := by
  intro kids
  obtain ⟨hkids, _, hunion⟩ := padicBallModP_split_children hp hjM hv
  ext r; simp only [stopSetThree, Finset.mem_filter, Finset.mem_biUnion, mem_padicBallModP_iff]
  constructor
  · rintro ⟨hrb, m, hjm, hmM, hsm⟩
    have hne : m ≠ j := by rintro rfl; rw [hrb.2] at hsm; linarith
    rcases Finset.mem_biUnion.mp (hunion ▸ mem_padicBallModP_iff.mpr hrb) with ⟨w, hw, hrw⟩
    exact ⟨w, hw, mem_padicBallModP_iff.mp hrw, m, by omega, hmM, hsm⟩
  · rintro ⟨w, hw, hrw, m, hjm, hmM, hsm⟩
    exact ⟨⟨hrw.1, by rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 (by omega : 1 + j ≤ 1 + (j + 1))), hrw.2,
      Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 3 (by omega : 1 + j ≤ 1 + (j + 1))), (hkids w hw).2]⟩,
      m, by omega, hmM, hsm⟩

private lemma martingale_stopSet_sum_le {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {M : ℕ} (t : ℝ) :
    ∀ d j v : ℕ, j + d = M → v ∈ coprimeModP 3 (1 + M) →
      ∑ r ∈ padicBallModP 3 M j v, statSyracuseDensity 3 c 1 M r ≤
        t * ((stopSetThree c M j v t).card : ℝ) +
          ∑ r ∈ padicBallModP 3 M j v \ stopSetThree c M j v t, statSyracuseDensity 3 c 1 M r := by
  have hp : Nat.Prime 3 := by decide
  intro d; induction d with
  | zero =>
      intro j v hj hv; have hjM : j = M := by omega
      subst hjM
      have hsing := padicBallModP_self_singleton hv; rw [hsing, Finset.sum_singleton]
      by_cases hle : statSyracuseDensity 3 c 1 j v ≤ t
      · rw [show stopSetThree c j j v t = {v} by
          unfold stopSetThree; rw [hsing]; ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨(·.1), fun h => by
            subst h; exact ⟨rfl, j, le_rfl, le_rfl, by rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hv).1]⟩⟩,
          Finset.card_singleton, Nat.cast_one, mul_one, Finset.sdiff_self, Finset.sum_empty, add_zero]; exact hle
      · rw [show stopSetThree c j j v t = ∅ by
          unfold stopSetThree; rw [hsing]; ext r; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, m, h1, h2, hm⟩; have hmj : m = j := by omega
          subst hmj; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hv).1] at hm; exact hle hm,
          Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, Finset.sdiff_empty, Finset.sum_singleton]
  | succ d ih =>
      intro j v hj hv; by_cases hle : statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j)) ≤ t
      · rw [show stopSetThree c M j v t = padicBallModP 3 M j v by
          ext r; simp only [stopSetThree, Finset.mem_filter, and_iff_left_iff_imp]
          intro hr; refine ⟨j, le_rfl, by omega, ?_⟩
          rw [(mem_padicBallModP_iff.mp hr).2]
          exact hle,
          Finset.sdiff_self, Finset.sum_empty, add_zero]
        have hcp : (0 : ℝ) < ((padicBallModP 3 M j v).card : ℝ) := by
          exact_mod_cast (padicBallModP_nonempty hp (by omega) hv).card_pos
        rw [(div_eq_iff hcp.ne').mp (statSyracuseDensity_ballMean_eq hp (by decide) hc one_pos M j v (by omega) hv)]; nlinarith
      · obtain ⟨hkids, hdisj, hunion⟩ := padicBallModP_split_children hp (by omega : j < M) hv
        set kids := (Finset.range 3).image (fun i => v % 3 ^ (1 + j) + i * 3 ^ (1 + j))
        have hsu : stopSetThree c M j v t = kids.biUnion (fun w => stopSetThree c M (j + 1) w t) :=
          stopSetThree_biUnion_eq hp (by omega) hv le_rfl (lt_of_not_ge hle)
        have hdisj_st : Set.PairwiseDisjoint (kids : Set ℕ) (fun w => stopSetThree c M (j + 1) w t) :=
          fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsdu : padicBallModP 3 M j v \ stopSetThree c M j v t =
            kids.biUnion (fun w => padicBallModP 3 M (j + 1) w \ stopSetThree c M (j + 1) w t) := by
          rw [hunion, hsu]; ext r; simp only [Finset.mem_sdiff, Finset.mem_biUnion]; constructor
          · rintro ⟨⟨w, hw, hrw⟩, hn⟩; exact ⟨w, hw, hrw, fun hs => hn ⟨w, hw, hs⟩⟩
          · rintro ⟨w, hw, hrw, hn⟩; exact ⟨⟨w, hw, hrw⟩, fun ⟨w', hw', hs'⟩ => by
              by_cases heq : w = w'
              · subst heq; exact hn hs'
              · exact Finset.disjoint_left.mp (hdisj hw hw' heq) hrw (Finset.filter_subset _ _ hs')⟩
        rw [hunion, hsu, Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj_st, Nat.cast_sum, Finset.mul_sum,
            show kids.biUnion (fun w => padicBallModP 3 M (j + 1) w) \ kids.biUnion (fun w => stopSetThree c M (j + 1) w t) =
              kids.biUnion (fun w => padicBallModP 3 M (j + 1) w \ stopSetThree c M (j + 1) w t) by
              rw [← hunion, ← hsu]; exact hsdu,
            Finset.sum_biUnion (fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset),
            ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w hw => ih (j + 1) w (by omega) (hkids w hw).1

private lemma one_step_cf_decay {c : ℤ} {C_RH : ℝ} (hc : ¬ ((3 : ℤ) ∣ c)) (hCRH1 : 1 ≤ C_RH)
    (hRH : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) ≤
        C_RH * (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ))
    {M j v : ℕ} {t : ℝ} (hjM : j ≤ M) (hv : v ∈ coprimeModP 3 (1 + M))
    (ht_pos : 0 < t) (hgt : 2 * t < statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j))) :
    ((stopSetThree c M j v t).card : ℝ) ≤ (1 - (2 * C_RH) ^ (-(3 : ℝ))) * ((padicBallModP 3 M j v).card : ℝ) := by
  set B := padicBallModP 3 M j v; set E := stopSetThree c M j v t; set G := B \ E
  set lam := statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j)); have hlam_pos : 0 < lam := by linarith
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (padicBallModP_nonempty (by decide) hjM hv).card_pos
  have hms := martingale_stopSet_sum_le hc t (M - j) j v (by omega) hv
  rw [(div_eq_iff hB_pos.ne').mp (statSyracuseDensity_ballMean_eq (by decide) (by decide) hc one_pos M j v hjM hv)] at hms
  have hE_le : (E.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hG_sum : (lam / 2) * (B.card : ℝ) ≤ ∑ r ∈ G, statSyracuseDensity 3 c 1 M r := by nlinarith
  have hhol := Real.inner_le_Lp_mul_Lq B (statSyracuseDensity 3 c 1 M) (fun r => if r ∈ G then (1 : ℝ) else 0)
    (by constructor <;> norm_num : Real.HolderConjugate (3 / 2 : ℝ) 3)
  have hsG : ∑ r ∈ B, statSyracuseDensity 3 c 1 M r * (if r ∈ G then (1 : ℝ) else 0) = ∑ r ∈ G, statSyracuseDensity 3 c 1 M r := by
    trans (∑ r ∈ B, if r ∈ G then statSyracuseDensity 3 c 1 M r else 0)
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
  have hsG3 : ∑ r ∈ B, |(if r ∈ G then (1 : ℝ) else 0)| ^ (3 : ℝ) = (G.card : ℝ) := by
    trans (∑ r ∈ B, if r ∈ G then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsG, hsG3] at hhol
  have hsumH : ∑ r ∈ B, |statSyracuseDensity 3 c 1 M r| ^ (3 / 2 : ℝ) ≤ C_RH * lam ^ (3 / 2 : ℝ) * (B.card : ℝ) := by
    rw [Finset.sum_congr rfl fun r hr => by rw [abs_of_nonneg (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le]]
    exact (div_le_iff₀ hB_pos).mp (hRH hjM hv)
  have h1_nn : 0 ≤ ∑ r ∈ B, |statSyracuseDensity 3 c 1 M r| ^ (3 / 2 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h3 := pow_le_pow_left₀ (by positivity) (hG_sum.trans hhol) 3
  have hA : ((∑ r ∈ B, |statSyracuseDensity 3 c 1 M r| ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ))) ^ 3 =
      (∑ r ∈ B, |statSyracuseDensity 3 c 1 M r| ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h1_nn, show (1 / (3 / 2 : ℝ)) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hB3 : ((G.card : ℝ) ^ (1 / (3 : ℝ))) ^ 3 = (G.card : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / (3 : ℝ)) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, mul_pow] at h3
  rw [hA, hB3] at h3
  have hsq : (∑ r ∈ B, |statSyracuseDensity 3 c 1 M r| ^ (3 / 2 : ℝ)) ^ 2 ≤ C_RH ^ 2 * lam ^ 3 * (B.card : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ h1_nn hsumH 2
    rwa [mul_pow, mul_pow, ← Real.rpow_natCast (lam ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hlam_pos.le,
         show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hG_lb : (1 / (8 * C_RH ^ 2)) * (B.card : ℝ) ≤ (G.card : ℝ) := by
    have hcomb := h3.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
    have hc' := le_of_mul_le_mul_left (show (lam ^ 3 * (B.card : ℝ) ^ 2) * ((1 / 8 : ℝ) * (B.card : ℝ)) ≤
        (lam ^ 3 * (B.card : ℝ) ^ 2) * (C_RH ^ 2 * (G.card : ℝ)) by linarith) (by positivity : 0 < lam ^ 3 * (B.card : ℝ) ^ 2)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * C_RH ^ 2)]; linarith
  have hα0_le : (2 * C_RH) ^ (-(3 : ℝ)) ≤ 1 / (8 * C_RH ^ 2) := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hsplit : (G.card : ℝ) + (E.card : ℝ) = (B.card : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B)
  nlinarith

private lemma stopSet_decay_step {c : ℤ} {C_RH : ℝ} (hc : ¬ ((3 : ℤ) ∣ c)) (hCRH1 : 1 ≤ C_RH)
    (hRH : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) ≤
        C_RH * (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ))
    {M : ℕ} {T : ℝ} (hT : 0 < T) :
    ∀ d j v : ℕ, j + d = M → v ∈ coprimeModP 3 (1 + M) →
      (2 / 7 : ℝ) * T < statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j)) →
      ((stopSetThree c M j v (T / 7)).card : ℝ) ≤ (1 - (2 * C_RH) ^ (-(3 : ℝ))) * ((stopSetThree c M j v T).card : ℝ) := by
  have hp : Nat.Prime 3 := by decide
  intro d; induction d with
  | zero =>
      intro j v hj hv hgt; have hjM : j = M := by omega
      subst hjM
      have hst : stopSetThree c j j v (T / 7) = ∅ := by
        ext r; simp only [stopSetThree, Finset.mem_filter, mem_padicBallModP_iff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, heq⟩, m, h1, h2, hsm⟩; have hmj : m = j := by omega
        subst hmj; rw [heq] at hsm; linarith
      rw [hst, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < 2 * C_RH) (by norm_num : -(3 : ℝ) < 0)]) (Nat.cast_nonneg _)
  | succ d ih =>
      intro j v hj hv hgt; by_cases hle : statSyracuseDensity 3 c 1 j (v % 3 ^ (1 + j)) ≤ T
      · rw [show stopSetThree c M j v T = padicBallModP 3 M j v by
          ext r; simp only [stopSetThree, Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hr => ⟨j, le_rfl, by omega, by rwa [(mem_padicBallModP_iff.mp hr).2]⟩]
        exact one_step_cf_decay hc hCRH1 hRH (by omega) hv (by positivity) (by linarith)
      · obtain ⟨hkids, hdisj, _⟩ := padicBallModP_split_children hp (by omega : j < M) hv
        set kids := (Finset.range 3).image (fun i => v % 3 ^ (1 + j) + i * 3 ^ (1 + j))
        have hd_s : ∀ s : ℝ, Set.PairwiseDisjoint (kids : Set ℕ) (fun w => stopSetThree c M (j + 1) w s) :=
          fun _ _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [stopSetThree_biUnion_eq hp (by omega) hv (by linarith) (lt_of_not_ge hle),
            stopSetThree_biUnion_eq hp (by omega) hv le_rfl (lt_of_not_ge hle),
            Finset.card_biUnion (hd_s _), Finset.card_biUnion (hd_s _), Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ih (j + 1) w (by omega) (hkids w hw).1 ?_
        have htd := (statSyracuseDensity_three_one_tree_doubling_sandwich hc j (w % 3 ^ (1 + (j + 1)))
          (mod_pow_mem_coprimeModP hp (by omega) (hkids w hw).1)).1
        rw [Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 3 (by omega : 1 + j ≤ 1 + (j + 1))), (hkids w hw).2] at htd
        linarith

private lemma cf_layer_cake_neg_moment {c : ℤ} {M k r₀ : ℕ} {α₀ q₀ : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hkM : k ≤ M) (hr₀ : r₀ ∈ coprimeModP 3 (1 + M))
    (hα₀_lt1 : α₀ < 1) (hq₀_pos : 0 < q₀) (hρ_lt1 : (7 : ℝ) ^ q₀ * (1 - α₀) < 1)
    (hstop : ∀ n : ℕ, ((stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))).card : ℝ) ≤
      (1 - α₀) ^ n * ((padicBallModP 3 M k r₀).card : ℝ)) :
    ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r /
      statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (-q₀)) ≤ 1 + (7 : ℝ) ^ q₀ / (1 - (7 : ℝ) ^ q₀ * (1 - α₀)) := by
  set B := padicBallModP 3 M k r₀; set lam := statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))
  set ρ : ℝ := (7 : ℝ) ^ q₀ * (1 - α₀); have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hlam_pos := statSyracuseDensity_three_one_pos hc (mod_pow_mem_coprimeModP (by decide) (by omega : 1 ≤ 1 + k) hr₀)
  have hB_ne := padicBallModP_nonempty (by decide : Nat.Prime 3) hkM hr₀
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  let xmin := B.inf' hB_ne (fun r => statSyracuseDensity 3 c 1 M r / lam)
  have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff hB_ne).mpr fun r hr =>
    div_pos (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1) hlam_pos
  set N := Nat.ceil (max 0 (-Real.log xmin / Real.log 7)) + 1
  have hxmin_gt : (1 / 7 : ℝ) ^ N < xmin := (Real.log_lt_log_iff (pow_pos (by norm_num) N) hxmin_pos).mp (by
    rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    have h1 : Nat.ceil (max 0 (-Real.log xmin / Real.log 7)) < N := Nat.lt_succ_self _
    have h2 : -Real.log xmin / Real.log 7 < (N : ℝ) :=
      (le_max_right 0 _).trans_lt ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h1))
    linarith [(div_lt_iff₀ hlog7).mp h2])
  have hpt : ∀ r ∈ B, (statSyracuseDensity 3 c 1 M r / lam) ^ (-q₀) ≤ 1 + ∑ n ∈ Finset.range N,
      if r ∈ stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam) then (7 : ℝ) ^ ((n + 1 : ℕ) * q₀) else 0 := fun r hr => by
    set x := statSyracuseDensity 3 c 1 M r / lam
    have hx_pos : 0 < x := div_pos (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1) hlam_pos
    have hsnn : 0 ≤ ∑ n ∈ Finset.range N, if r ∈ stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam)
        then (7 : ℝ) ^ ((n + 1 : ℕ) * q₀) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    by_cases hx1 : 1 ≤ x
    · linarith [show x ^ (-q₀) ≤ 1 by rw [Real.rpow_neg hx_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx1 hq₀_pos.le)]
    · push Not at hx1; set n := Nat.floor (-Real.log x / Real.log 7)
      have hfl_nn : 0 ≤ -Real.log x / Real.log 7 := div_nonneg (neg_nonneg.mpr (Real.log_neg hx_pos hx1).le) hlog7.le
      have hn_lt : n < N := by
        have h := Real.log_lt_log (pow_pos (by norm_num) N) (hxmin_gt.trans_le (Finset.inf'_le _ hr))
        rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
        have hN : (n : ℝ) < (N : ℝ) := (Nat.floor_le hfl_nn).trans_lt ((div_lt_iff₀ hlog7).mpr (by linarith))
        exact Nat.cast_lt.mp hN
      have hx_le : x ≤ (1 / 7 : ℝ) ^ n := (Real.log_le_log_iff hx_pos (pow_pos (by norm_num) n)).mp (by
        rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        linarith [(le_div_iff₀ hlog7).mp (Nat.floor_le hfl_nn)])
      have hx_ge : (1 / 7 : ℝ) ^ (n + 1) < x := (Real.log_lt_log_iff (pow_pos (by norm_num) (n + 1)) hx_pos).mp (by
        rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        push_cast; linarith [(div_lt_iff₀ hlog7).mp (Nat.lt_floor_add_one (-Real.log x / Real.log 7))])
      have hmem : r ∈ stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam) := Finset.mem_filter.mpr ⟨hr, M, hkM, le_rfl, by
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (mem_padicBallModP_iff.mp hr).1).1]
        exact (div_le_iff₀ hlam_pos).mp hx_le⟩
      have hsg := Finset.single_le_sum (s := Finset.range N) (f := fun m =>
        if r ∈ stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ m * lam) then (7 : ℝ) ^ ((m + 1 : ℕ) * q₀) else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hn_lt)
      rw [ite_eq_left hmem] at hsg
      have htm : x ^ (-q₀) ≤ (7 : ℝ) ^ ((n + 1 : ℕ) * q₀) :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) (n + 1)) hx_ge.le (by linarith)).trans_eq (by
          rw [← Real.rpow_natCast (1 / 7 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num), one_div,
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring)
      linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at hsum_le
  have htc : ∀ n ∈ Finset.range N, (∑ r ∈ B, if r ∈ stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam)
      then (7 : ℝ) ^ ((n + 1 : ℕ) * q₀) else 0) ≤ (7 : ℝ) ^ q₀ * ρ ^ n * (B.card : ℝ) := fun n _ => by
    have hsub : stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam) ⊆ B := Finset.filter_subset _ _
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hstop n) (by positivity)).trans_eq ?_
    dsimp [ρ]; rw [mul_pow, show ((n + 1 : ℕ) : ℝ) * q₀ = q₀ + (n : ℝ) * q₀ by push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 7), show (n : ℝ) * q₀ = q₀ * (n : ℕ) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7), Real.rpow_natCast]; ring
  have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
  have hgs : ∑ n ∈ Finset.range N, ρ ^ n ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ_lt1.ne, show ρ ^ N - 1 = -(1 - ρ ^ N) by ring, show ρ - 1 = -(1 - ρ) by ring, neg_div_neg_eq, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn N]) (by linarith)
  unfold ballMeanModP; rw [div_le_iff₀ hB_pos]
  calc _ ≤ (B.card : ℝ) + (7 : ℝ) ^ q₀ * (∑ n ∈ Finset.range N, ρ ^ n) * (B.card : ℝ) :=
          hsum_le.trans (add_le_add le_rfl ((Finset.sum_le_sum htc).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])))
    _ ≤ (B.card : ℝ) + (7 : ℝ) ^ q₀ * (1 - ρ)⁻¹ * (B.card : ℝ) := by gcongr
    _ = (1 + (7 : ℝ) ^ q₀ / (1 - ρ)) * (B.card : ℝ) := by ring

private lemma cf_global_neg_of_ball {q₀ M_neg : ℝ} (hq₀ : 0 < q₀)
    (hnb : ∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r /
        statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (-q₀)) ≤ M_neg) :
    ∀ M : ℕ, 1 ≤ M → negMomentSyracuse 3 1 1 M q₀ ≤ (2 : ℝ) ^ q₀ * M_neg := by
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have h12 : ∀ u : ℕ, (u = 1 ∨ u = 2) → u ∈ coprimeModP 3 1 := fun u hu => by
    rcases hu with rfl | rfl <;> exact coprimeModP_mem_iff.mpr ⟨by norm_num, by norm_num⟩
  have hhalf_rpow : (1 / 2 : ℝ) ^ (-q₀) = (2 : ℝ) ^ q₀ := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  intro M _
  have h1m : 1 ∈ coprimeModP 3 (1 + M) := coprimeModP_mem_iff.mpr ⟨Nat.one_lt_pow (by omega) (by decide), by norm_num⟩
  have h2m : 2 ∈ coprimeModP 3 (1 + M) := coprimeModP_mem_iff.mpr ⟨by
    have h3 : 3 ≤ 3 ^ (1 + M) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 1 + M)
    omega, by norm_num⟩
  have hun : coprimeModP 3 (1 + M) = padicBallModP 3 M 0 1 ∪ padicBallModP 3 M 0 2 := by
    ext r; simp only [Finset.mem_union, mem_padicBallModP_iff]
    exact ⟨fun hr => by have h3 := (coprimeModP_mem_iff.mp hr).2; by_cases h1 : r % 3 = 1; exact Or.inl ⟨hr, h1⟩; exact Or.inr ⟨hr, by omega⟩,
      fun h => h.elim (·.1) (·.1)⟩
  have hdj : Disjoint (padicBallModP 3 M 0 1) (padicBallModP 3 M 0 2) := Finset.disjoint_left.mpr fun _ h1 h2 => by
    have hm := (mem_padicBallModP_iff.mp h1).2.symm.trans (mem_padicBallModP_iff.mp h2).2; norm_num at hm
  have hbd : ∀ u : ℕ, (u = 1 ∨ u = 2) → u ∈ coprimeModP 3 (1 + M) →
      ∑ r ∈ padicBallModP 3 M 0 u, (normalizedSyracuseDensity 3 1 1 M r) ^ (-q₀) ≤
        (2 : ℝ) ^ q₀ * M_neg * ((padicBallModP 3 M 0 u).card : ℝ) := by
    intro u hu hum
    have hlo : (2 / 3 : ℝ) ≤ statSyracuseDensity 3 1 1 0 (u % 3 ^ 1) := by
      have hu_eq : u % 3 ^ 1 = u := by rcases hu with rfl | rfl <;> norm_num
      rw [hu_eq]; exact (statSyracuseDensity_three_one_seed_bounds hc1 (h12 u hu)).1
    have hcp : (0 : ℝ) < ((padicBallModP 3 M 0 u).card : ℝ) :=
      Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) hum).card_pos
    have hpos0 : 0 < statSyracuseDensity 3 1 1 0 (u % 3 ^ 1) := lt_of_lt_of_le (by norm_num) hlo
    have hpt : ∀ r ∈ padicBallModP 3 M 0 u, (normalizedSyracuseDensity 3 1 1 M r) ^ (-q₀) ≤
        (2 : ℝ) ^ q₀ * (statSyracuseDensity 3 1 1 M r / statSyracuseDensity 3 1 1 0 (u % 3 ^ 1)) ^ (-q₀) := by
      intro r hr
      have hrm := (mem_padicBallModP_iff.mp hr).1
      have hsd := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc1 M r hrm).1
      rw [← statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hrm] at hsd
      have hst_pos := statSyracuseDensity_three_one_pos hc1 hrm
      have hr_pos := div_pos hst_pos hpos0
      have hhalf : (1 / 2 : ℝ) * (statSyracuseDensity 3 1 1 M r / statSyracuseDensity 3 1 1 0 (u % 3 ^ 1)) ≤
          normalizedSyracuseDensity 3 1 1 M r := by
        have h1 : statSyracuseDensity 3 1 1 M r / statSyracuseDensity 3 1 1 0 (u % 3 ^ 1) ≤
            (3 / 2 : ℝ) * statSyracuseDensity 3 1 1 M r := (div_le_iff₀ hpos0).mpr (by nlinarith)
        nlinarith
      have h := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hr_pos) hhalf (neg_nonpos.mpr hq₀.le)
      rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr_pos.le, hhalf_rpow] at h
    have hs1 : ∑ r ∈ padicBallModP 3 M 0 u, (normalizedSyracuseDensity 3 1 1 M r) ^ (-q₀) ≤
        (2 : ℝ) ^ q₀ * ∑ r ∈ padicBallModP 3 M 0 u,
          (statSyracuseDensity 3 1 1 M r / statSyracuseDensity 3 1 1 0 (u % 3 ^ 1)) ^ (-q₀) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hs2 : ∑ r ∈ padicBallModP 3 M 0 u,
        (statSyracuseDensity 3 1 1 M r / statSyracuseDensity 3 1 1 0 (u % 3 ^ 1)) ^ (-q₀) ≤
        M_neg * ((padicBallModP 3 M 0 u).card : ℝ) :=
      (div_le_iff₀ hcp).mp (hnb hc1 (Nat.zero_le M) hum)
    exact hs1.trans ((mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg (by norm_num) _)).trans_eq (by ring))
  have hc1_pos : (0 : ℝ) < ((padicBallModP 3 M 0 1).card : ℝ) :=
    Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) h1m).card_pos
  have hc2_pos : (0 : ℝ) < ((padicBallModP 3 M 0 2).card : ℝ) :=
    Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) h2m).card_pos
  unfold negMomentSyracuse
  rw [hun, Finset.sum_union hdj, Finset.card_union_of_disjoint hdj, Nat.cast_add,
    one_div, inv_mul_le_iff₀ (add_pos hc1_pos hc2_pos)]
  have hb1 := hbd 1 (Or.inl rfl) h1m
  have hb2 := hbd 2 (Or.inr rfl) h2m
  calc _ ≤ (2 : ℝ) ^ q₀ * M_neg * ((padicBallModP 3 M 0 1).card : ℝ) +
          (2 : ℝ) ^ q₀ * M_neg * ((padicBallModP 3 M 0 2).card : ℝ) := add_le_add hb1 hb2
    _ = (((padicBallModP 3 M 0 1).card : ℝ) +
          ((padicBallModP 3 M 0 2).card : ℝ)) * ((2 : ℝ) ^ q₀ * M_neg) := by ring

private lemma cf_corollaries_of_neg_ball {α₀ qStar q₀ M_neg : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt1 : α₀ < 1) (hqS : 0 < qStar) (hq₀ : 0 < q₀)
    (hqS_eq : qStar * Real.log 7 = -Real.log (1 - α₀))
    (hstop : ∀ {c : ℤ} {M k r₀ : ℕ} (n : ℕ), ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ((stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))).card : ℝ) ≤
        (1 - α₀) ^ n * ((padicBallModP 3 M k r₀).card : ℝ))
    (hnb : ∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r /
        statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (-q₀)) ≤ M_neg) :
    (∀ {c : ℤ} {M k r₀ : ℕ} {δ : ℝ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) → 0 < δ →
      (((padicBallModP 3 M k r₀).filter (fun r => statSyracuseDensity 3 c 1 M r ≤
        δ * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))).card : ℝ) ≤
        (1 - α₀)⁻¹ * δ ^ qStar * ((padicBallModP 3 M k r₀).card : ℝ)) ∧
    (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (statSyracuseDensity 3 c 1 M) *
        (ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤ M_neg ^ (1 / q₀)) ∧
    (∀ M : ℕ, 1 ≤ M → negMomentSyracuse 3 1 1 M q₀ ≤ (2 : ℝ) ^ q₀ * M_neg) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t → laplaceSyracuse 3 1 1 M t ≤ q₀ ^ q₀ * ((2 : ℝ) ^ q₀ * M_neg) * t ^ (-q₀)) ∧
    (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => |Real.log (statSyracuseDensity 3 c 1 M r) -
        Real.log (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))|) ≤ 1 + q₀⁻¹ * M_neg) := by
  have h1α : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt1
  have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hneg := cf_global_neg_of_ball hq₀ hnb
  refine ⟨?_, ?_, hneg, ?_, ?_⟩
  · intro c M k r₀ δ hc hkM hr₀ hδ; set lam := statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))
    have hlam := statSyracuseDensity_three_one_pos (M := k) (r := r₀ % 3 ^ (1 + k)) hc
      (mod_pow_mem_coprimeModP (by decide) (by omega) hr₀)
    by_cases hδ1 : 1 ≤ δ
    · have h1 : (1 : ℝ) ≤ (1 - α₀)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith)
      have h2 : (1 : ℝ) ≤ δ ^ qStar := Real.one_le_rpow hδ1 hqS.le
      have hc' : (((padicBallModP 3 M k r₀).filter (fun r => statSyracuseDensity 3 c 1 M r ≤
            δ * lam)).card : ℝ) ≤ ((padicBallModP 3 M k r₀).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      exact hc'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le h1 h2))
    · push Not at hδ1; set n := Nat.floor (-Real.log δ / Real.log 7)
      have hδn : δ ≤ (1 / 7 : ℝ) ^ n := (Real.log_le_log_iff hδ (pow_pos (by norm_num) n)).mp (by
        rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        linarith [(le_div_iff₀ hlog7).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr (Real.log_neg hδ hδ1).le) hlog7.le))])
      have hsub : (padicBallModP 3 M k r₀).filter (fun r => statSyracuseDensity 3 c 1 M r ≤ δ * lam) ⊆
          stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam) := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrb, hle⟩
        exact Finset.mem_filter.mpr ⟨hrb, M, hkM, le_rfl, by
          rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (mem_padicBallModP_iff.mp hrb).1).1]
          exact hle.trans (mul_le_mul_of_nonneg_right hδn hlam.le)⟩
      have hpow : (1 - α₀) ^ n ≤ (1 - α₀)⁻¹ * δ ^ qStar := by
        have h1 : (1 - α₀) ^ (n + 1) ≤ δ ^ qStar := (Real.log_le_log_iff (pow_pos h1α _) (Real.rpow_pos_of_pos hδ _)).mp (by
          rw [Real.log_pow, Real.log_rpow hδ, Nat.cast_add, Nat.cast_one]
          have hq_eq : qStar * Real.log δ = (-Real.log δ / Real.log 7) * Real.log (1 - α₀) := by
            have := congrArg (· * Real.log δ) hqS_eq; field_simp [hlog7.ne'] at this ⊢; linarith
          rw [hq_eq]
          nlinarith [(div_lt_iff₀ hlog7).mp (Nat.lt_floor_add_one (-Real.log δ / Real.log 7)), Real.log_neg h1α (by linarith)])
        rw [show (1 - α₀) ^ n = (1 - α₀)⁻¹ * (1 - α₀) ^ (n + 1) by rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul]]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1α.le)
      have hcard_le : (((padicBallModP 3 M k r₀).filter (fun r => statSyracuseDensity 3 c 1 M r ≤
            δ * lam)).card : ℝ) ≤ ((stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * lam)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact (hcard_le.trans (hstop n hc hkM hr₀)).trans
        (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  · intro c M k r₀ hc hkM hr₀; set lam := statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))
    have hlam := statSyracuseDensity_three_one_pos (M := k) (r := r₀ % 3 ^ (1 + k)) hc
      (mod_pow_mem_coprimeModP (by decide) (by omega) hr₀)
    rw [statSyracuseDensity_ballMean_eq (by decide) (by decide) hc one_pos M k r₀ hkM hr₀]
    have hnb' := hnb hc hkM hr₀
    rw [show ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r / lam) ^ (-q₀)) =
        lam ^ q₀ * ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)) by
        unfold ballMeanModP; rw [mul_div_assoc', Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun r hr => by
          dsimp only
          rw [Real.div_rpow (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le hlam.le,
              div_eq_mul_inv, ← Real.rpow_neg hlam.le, neg_neg, mul_comm]] at hnb'
    have hnn_b : 0 ≤ ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)) :=
      div_nonneg (Finset.sum_nonneg fun r hr => Real.rpow_nonneg
        (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le _) (Nat.cast_nonneg _)
    have hr := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hlam.le _) hnn_b) hnb' (by positivity : (0 : ℝ) ≤ 1 / q₀)
    rwa [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hnn_b, ← Real.rpow_mul hlam.le,
         mul_one_div_cancel hq₀.ne', Real.rpow_one] at hr
  · intro M hM t ht
    have hpt : ∀ r ∈ coprimeModP 3 (1 + M), Real.exp (-t * normalizedSyracuseDensity 3 1 1 M r) ≤
        q₀ ^ q₀ * t ^ (-q₀) * (normalizedSyracuseDensity 3 1 1 M r) ^ (-q₀) := fun r hr => by
      set x := normalizedSyracuseDensity 3 1 1 M r
      have hx_pos : 0 < x := by
        have hsd := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc1 M r hr).1
        rw [← statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 hr] at hsd; linarith [statSyracuseDensity_three_one_pos hc1 hr]
      have h2 := Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (t * x / q₀)] : t * x / q₀ ≤ Real.exp (t * x / q₀)) hq₀.le
      rw [← Real.exp_mul, div_mul_cancel₀ _ hq₀.ne'] at h2
      exact (show Real.exp (-t * x) ≤ (t * x / q₀) ^ (-q₀) by
        rw [show -t * x = -(t * x) by ring, Real.exp_neg, Real.rpow_neg (by positivity)]; exact inv_anti₀ (by positivity) h2).trans_eq (by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ht.le hx_pos.le,
            Real.inv_rpow hq₀.le, ← Real.rpow_neg hq₀.le, neg_neg]; ring)
    unfold laplaceSyracuse
    calc _ ≤ (1 / ((coprimeModP 3 (1 + M)).card : ℝ)) * ∑ r ∈ coprimeModP 3 (1 + M),
            q₀ ^ q₀ * t ^ (-q₀) * (normalizedSyracuseDensity 3 1 1 M r) ^ (-q₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = q₀ ^ q₀ * t ^ (-q₀) * negMomentSyracuse 3 1 1 M q₀ := by rw [← Finset.mul_sum]; unfold negMomentSyracuse; ring
      _ ≤ q₀ ^ q₀ * ((2 : ℝ) ^ q₀ * M_neg) * t ^ (-q₀) := by
          rw [show q₀ ^ q₀ * ((2 : ℝ) ^ q₀ * M_neg) * t ^ (-q₀) = q₀ ^ q₀ * t ^ (-q₀) * ((2 : ℝ) ^ q₀ * M_neg) by ring]
          exact mul_le_mul_of_nonneg_left (hneg M hM) (by positivity)
  · intro c M k r₀ hc hkM hr₀; set lam := statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))
    have hlam := statSyracuseDensity_three_one_pos (M := k) (r := r₀ % 3 ^ (1 + k)) hc
      (mod_pow_mem_coprimeModP (by decide) (by omega) hr₀)
    have hpt : ∀ r ∈ padicBallModP 3 M k r₀, |Real.log (statSyracuseDensity 3 c 1 M r) - Real.log lam| ≤
        statSyracuseDensity 3 c 1 M r / lam + q₀⁻¹ * (statSyracuseDensity 3 c 1 M r / lam) ^ (-q₀) := fun r hr => by
      have hp_r := statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1
      set x := statSyracuseDensity 3 c 1 M r / lam; have hx : 0 < x := div_pos hp_r hlam
      rw [← Real.log_div hp_r.ne' hlam.ne']
      refine abs_le.mpr ⟨?_, by linarith [Real.log_le_sub_one_of_pos hx, show 0 ≤ q₀⁻¹ * x ^ (-q₀) by positivity]⟩
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-q₀)); rw [Real.log_rpow hx] at h1
      linarith [show -Real.log x ≤ q₀⁻¹ * x ^ (-q₀) from
        (by field_simp [hq₀.ne'] : -Real.log x = q₀⁻¹ * (q₀ * (-Real.log x))).le.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))]
    have hmean1 : ballMeanModP 3 M k r₀ (fun r => statSyracuseDensity 3 c 1 M r / lam) = 1 := by
      unfold ballMeanModP; rw [← Finset.sum_div, div_right_comm]
      have hm := statSyracuseDensity_ballMean_eq (by decide) (by decide) hc one_pos M k r₀ hkM hr₀
      unfold ballMeanModP at hm; rw [hm, div_self hlam.ne']
    have hsum_le' : ballMeanModP 3 M k r₀ (fun r => |Real.log (statSyracuseDensity 3 c 1 M r) - Real.log lam|) ≤
        ballMeanModP 3 M k r₀ (fun r => statSyracuseDensity 3 c 1 M r / lam) +
          q₀⁻¹ * ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r / lam) ^ (-q₀)) := by
      unfold ballMeanModP
      dsimp only
      rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    exact hsum_le'.trans (by rw [hmean1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnb hc hkM hr₀) (by positivity)))

/-- **Theorem 3 & Corollaries 3a--3d (`K-R3`):** Pure-`Finset` Ultrametric Coifman-Fefferman
on `p = 3, α = 1`: small-ball decay, uniform `A_{1+1/q₀}`, unconditional `hbase`, power-law
Laplace decay, and uniform Log-BMO. -/
theorem p3_ultrametric_coifman_fefferman_suite :
    ∃ α₀ qStar q₀ C_A C₀ C_Lap C_BMO : ℝ,
      0 < α₀ ∧ α₀ < 1 ∧ 0 < qStar ∧ 0 < q₀ ∧ q₀ < qStar ∧
      0 < C_A ∧ 0 < C₀ ∧ 0 < C_Lap ∧ 0 < C_BMO ∧
      (∀ {c : ℤ} {M k r₀ : ℕ} {δ : ℝ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) → 0 < δ →
        (((padicBallModP 3 M k r₀).filter (fun r => statSyracuseDensity 3 c 1 M r ≤
          δ * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))).card : ℝ) ≤
          (1 - α₀)⁻¹ * δ ^ qStar * ((padicBallModP 3 M k r₀).card : ℝ)) ∧
      (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
        ballMeanModP 3 M k r₀ (statSyracuseDensity 3 c 1 M) *
          (ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤ C_A) ∧
      (∀ M : ℕ, 1 ≤ M → negMomentSyracuse 3 1 1 M q₀ ≤ C₀) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 0 < t → laplaceSyracuse 3 1 1 M t ≤ C_Lap * t ^ (-q₀)) ∧
      (∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
        ballMeanModP 3 M k r₀ (fun r => |Real.log (statSyracuseDensity 3 c 1 M r) -
          Real.log (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))|) ≤ C_BMO) := by
  obtain ⟨C_RH, hCRH1, hRH⟩ := p3_uniform_reverse_holder_three_halves
  set α₀ : ℝ := (2 * C_RH) ^ (-(3 : ℝ))
  have hα₀_pos : 0 < α₀ := Real.rpow_pos_of_pos (by linarith) _
  have hα₀_lt1 : α₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have h1α : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt1
  have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  set qStar : ℝ := -Real.log (1 - α₀) / Real.log 7
  have hqS : 0 < qStar := div_pos (neg_pos.mpr (Real.log_neg h1α (sub_lt_self 1 hα₀_pos))) hlog7
  have hqS_eq : qStar * Real.log 7 = -Real.log (1 - α₀) := div_mul_cancel₀ _ hlog7.ne'
  set q₀ : ℝ := qStar / 2; have hq₀ : 0 < q₀ := div_pos hqS (by norm_num)
  have h7qS : (7 : ℝ) ^ qStar * (1 - α₀) = 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7), mul_comm (Real.log 7) qStar, hqS_eq, Real.exp_neg,
        Real.exp_log h1α, inv_mul_cancel₀ h1α.ne']
  have hρ_lt1 : (7 : ℝ) ^ q₀ * (1 - α₀) < 1 := by
    have hlt : (7 : ℝ) ^ q₀ < (7 : ℝ) ^ qStar :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by show qStar / 2 < qStar; linarith [hqS])
    calc (7 : ℝ) ^ q₀ * (1 - α₀) < (7 : ℝ) ^ qStar * (1 - α₀) := mul_lt_mul_of_pos_right hlt h1α
      _ = 1 := h7qS
  set M_neg : ℝ := 1 + (7 : ℝ) ^ q₀ / (1 - (7 : ℝ) ^ q₀ * (1 - α₀))
  have hMn : 0 < M_neg := by positivity
  have hstop : ∀ {c : ℤ} {M k r₀ : ℕ} (n : ℕ), ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ((stopSetThree c M k r₀ ((1 / 7 : ℝ) ^ n * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)))).card : ℝ) ≤
        (1 - α₀) ^ n * ((padicBallModP 3 M k r₀).card : ℝ) := by
    intro c M k r₀ n hc hkM hr₀
    have hlam := statSyracuseDensity_three_one_pos (M := k) (r := r₀ % 3 ^ (1 + k)) hc
      (mod_pow_mem_coprimeModP (by decide) (by omega) hr₀)
    induction n with
    | zero => simp only [pow_zero, one_mul]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    | succ n ih =>
        set T := (1 / 7 : ℝ) ^ n * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))
        have hT_le : T ≤ statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)) :=
          mul_le_of_le_one_left hlam.le (pow_le_one₀ (by norm_num) (by norm_num))
        have hst := stopSet_decay_step hc hCRH1 (fun hk hr => hRH hc hk hr) (by positivity : 0 < T) (M - k) k r₀ (by omega) hr₀ (by linarith)
        rw [show (1 / 7 : ℝ) ^ (n + 1) * statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k)) = T / 7 by dsimp [T]; rw [pow_succ]; ring]
        exact hst.trans ((mul_le_mul_of_nonneg_left ih h1α.le).trans_eq (by rw [pow_succ']; ring))
  have hnb : ∀ {c : ℤ} {M k r₀ : ℕ}, ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r /
        statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (-q₀)) ≤ M_neg :=
    fun hc hkM hr₀ => cf_layer_cake_neg_moment hc hkM hr₀ hα₀_lt1 hq₀ hρ_lt1 (fun n => hstop n hc hkM hr₀)
  obtain ⟨h3a, h3bi, h3bii, h3c, h3d⟩ := cf_corollaries_of_neg_ball hα₀_pos hα₀_lt1 hqS hq₀ hqS_eq hstop hnb
  exact ⟨α₀, qStar, q₀, M_neg ^ (1 / q₀), (2 : ℝ) ^ q₀ * M_neg, q₀ ^ q₀ * ((2 : ℝ) ^ q₀ * M_neg), 1 + q₀⁻¹ * M_neg,
    hα₀_pos, hα₀_lt1, hqS, hq₀, (by show qStar / 2 < qStar; linarith [hqS]), by positivity, by positivity, by positivity, by positivity,
    h3a, h3bi, h3bii, h3c, h3d⟩

end

end CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase

-- APAF Bioinformatics | KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase.lean | Approved | 2026-12-25
