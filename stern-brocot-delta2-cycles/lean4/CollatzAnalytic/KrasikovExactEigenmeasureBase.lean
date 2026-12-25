/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import CollatzAnalytic.KrasikovHenselAndPositivityBase

/-!
# Exact Zero-Slack Profinite Two-Map Eigenmeasure Existence (`#649` Base 3)

Upgrades `#645`/`#647`/`#648` from inequality (`≤`) to exact equality (`=`) with zero
cyclic log-product slack and saturated level-2 cylinder mass whenever
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)` (`0` axioms; `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovExactEigenmeasureBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovProfiniteContinuityBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase

private lemma tendsto_finset_sum_e {ι : Type*} (s : Finset ι) (fn : ι → ℕ → ℝ) (lim : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (fn i) atTop (nhds (lim i))) :
    Tendsto (fun n => ∑ i ∈ s, fn i n) atTop (nhds (∑ i ∈ s, lim i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_one_div_succ_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (nhds (0 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (h1.comp hφ.tendsto_atTop).congr fun m => by simp [Nat.cast_add, Nat.cast_one]

private lemma exists_pos_bellman_maximizer {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hB : 1 ≤ B)
    (hord_all : ∀ k : ℕ, 1 ≤ k → orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)) :
    ∃ vB : ℕ → ℝ,
      (∀ u ∈ coprimeModP p B, 0 < vB u) ∧
      (∑ u ∈ coprimeModP p B, vB u = 1) ∧
      (∀ r ∈ coprimeModP p (B + 1),
        klBellmanRadius p c B α * vB (r % p ^ B) ≤ klCycleSum p c (B + 1) α vB r) := by
  set μB : ℝ := klBellmanRadius p c B α
  have hB1 : 2 ≤ B + 1 := Nat.succ_le_succ hB
  have hB1' : B + 1 - 1 = B := Nat.add_sub_cancel B 1
  have hneB := coprimeModP_nonempty hp hB
  have hneB1 := coprimeModP_nonempty hp (Nat.le_add_left 1 B)
  have hKpos : ∀ r ∈ coprimeModP p (B + 1), ∀ u ∈ coprimeModP p B,
      0 < klMatrixCoeff p c (B + 1) α r u := fun r hr u hu =>
    klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc hB1 hα (hord_all (B + 1) (by omega)) hr
      (by rw [hB1']; exact hu)
  have hμB_pos : 0 < μB := by
    have hmin_pos : 0 < klBellmanRatio p c B α (fun _ => 1) := by
      unfold klBellmanRatio; rw [dite_eq_left hneB1, Finset.lt_inf'_iff hneB1]
      intro r hr; dsimp only; rw [div_one, klCycleSum_eq_sum_klMatrixCoeff, hB1']
      exact Finset.sum_pos (fun u hu => by simpa using hKpos r hr u hu) hneB
    exact hmin_pos.trans_le (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα)
      (klBellmanRatio_mem_admissible hp hB (fun _ _ => one_pos)))
  let S_box : Set (ℕ → ℝ) := Set.univ.pi (fun _ : ℕ => Set.Icc (0 : ℝ) 1)
  have hv_seq : ∀ m : ℕ, ∃ v : ℕ → ℝ, (∀ u ∈ coprimeModP p B, 0 < v u) ∧
      (∑ u ∈ coprimeModP p B, v u = 1) ∧
      ∀ r ∈ coprimeModP p (B + 1),
        (μB - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α v r := fun m => by
    have hlt : μB - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < sSup (klBellmanAdmissible p c B α) := by
      dsimp [μB, klBellmanRadius]; linarith [show (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity]
    obtain ⟨ρ, hρ_mem, hρ_gt⟩ := exists_lt_of_lt_csSup ⟨0, klBellmanAdmissible_zero_mem hp hα⟩ hlt
    rcases hρ_mem with ⟨v₀, hv₀_pos, hv₀_sub⟩
    set s0 := ∑ u ∈ coprimeModP p B, v₀ u
    have hs0_pos : 0 < s0 := Finset.sum_pos hv₀_pos hneB
    refine ⟨fun u => v₀ u / s0, fun u hu => div_pos (hv₀_pos u hu) hs0_pos,
      by rw [← Finset.sum_div, div_self hs0_pos.ne'], fun r hr => ?_⟩
    have hmod : r % p ^ B ∈ coprimeModP p B := by
      simpa using mod_pred_mem_coprimeModP hp hB1 hr
    have h1 : (μB - (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * v₀ (r % p ^ B) ≤ klCycleSum p c (B + 1) α v₀ r :=
      (mul_le_mul_of_nonneg_right hρ_gt.le (hv₀_pos _ hmod).le).trans (hv₀_sub r hr)
    have hsc : klCycleSum p c (B + 1) α (fun u => v₀ u / s0) r =
        (s0)⁻¹ * klCycleSum p c (B + 1) α v₀ r := by
      simpa [div_eq_inv_mul] using klCycleSum_const_mul (p := p) (c := c) (k := B + 1) (α := α) (s0)⁻¹ v₀ r
    rw [hsc, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs0_pos.le)).trans_eq' (by ring)
  choose vn hvn_pos hvn_sum hvn_sub using hv_seq
  let vn_box : ℕ → (ℕ → ℝ) := fun m u => if u ∈ coprimeModP p B then vn m u else 0
  have hvn_mem : ∀ m, vn_box m ∈ S_box := fun m u _ => by
    dsimp [vn_box]; split_ifs with hu
    · exact ⟨(hvn_pos m u hu).le,
        (Finset.single_le_sum (fun x hx => (hvn_pos m x hx).le) hu).trans_eq (hvn_sum m)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨vB, hvB_mem, ψ, hψ_mono, hψ_tend⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hvn_mem
  have hvB_pt : ∀ u ∈ coprimeModP p B, Tendsto (fun m => vn (ψ m) u) atTop (nhds (vB u)) :=
    fun u hu => ((continuous_apply u).continuousAt.tendsto.comp hψ_tend).congr fun m => by simp [vn_box, hu]
  have hvB_nn : ∀ u ∈ coprimeModP p B, 0 ≤ vB u := fun u _ => (hvB_mem u (Set.mem_univ _)).1
  have hvB_sum : ∑ u ∈ coprimeModP p B, vB u = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum_e _ (fun u m => vn (ψ m) u) vB hvB_pt)
      (tendsto_const_nhds.congr fun m => (hvn_sum (ψ m)).symm)
  have hvB_ineq : ∀ r ∈ coprimeModP p (B + 1), μB * vB (r % p ^ B) ≤ klCycleSum p c (B + 1) α vB r :=
    fun r hr => by
      have hmod : r % p ^ B ∈ coprimeModP p B := by
        simpa using mod_pred_mem_coprimeModP hp hB1 hr
      have hμ_t : Tendsto (fun m => μB - (1 : ℝ) / ((ψ m + 1 : ℕ) : ℝ)) atTop (nhds μB) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := μB)).sub (tendsto_one_div_succ_comp hψ_mono)
      have hkl_t : Tendsto (fun m => klCycleSum p c (B + 1) α (vn (ψ m)) r) atTop
          (nhds (klCycleSum p c (B + 1) α vB r)) := by
        simp_rw [klCycleSum_eq_sum_klMatrixCoeff, hB1']
        exact tendsto_finset_sum_e _ (fun u m => klMatrixCoeff p c (B + 1) α r u * vn (ψ m) u)
          (fun u => klMatrixCoeff p c (B + 1) α r u * vB u) fun u hu => tendsto_const_nhds.mul (hvB_pt u hu)
      exact le_of_tendsto_of_tendsto (hμ_t.mul (hvB_pt _ hmod)) hkl_t
        (Filter.Eventually.of_forall fun m => hvn_sub (ψ m) r hr)
  have hvB_pos : ∀ u ∈ coprimeModP p B, 0 < vB u := fun u_bad hu_bad => by
    by_contra hnp
    have hv_bad0 : vB u_bad = 0 := le_antisymm (not_lt.mp hnp) (hvB_nn u_bad hu_bad)
    have hex_pos : ∃ u₀ ∈ coprimeModP p B, 0 < vB u₀ := by
      by_contra hno; push Not at hno
      have hz : ∑ w ∈ coprimeModP p B, vB w = 0 :=
        Finset.sum_eq_zero fun w hw => le_antisymm (hno w hw) (hvB_nn w hw)
      linarith [hvB_sum]
    rcases hex_pos with ⟨u₀, hu₀, hu0_pos⟩
    have hpos_all : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α vB r := fun r hr => by
      rw [klCycleSum_eq_sum_klMatrixCoeff, hB1']
      have hterm_le := Finset.single_le_sum (f := fun w => klMatrixCoeff p c (B + 1) α r w * vB w)
        (fun w hw => mul_nonneg (klMatrixCoeff_nonneg hp hα r w) (hvB_nn w hw)) hu₀
      exact lt_of_lt_of_le (mul_pos (hKpos r hr u₀ hu₀) hu0_pos) hterm_le
    set mK : ℝ := (coprimeModP p (B + 1)).inf' hneB1 (fun r => klCycleSum p c (B + 1) α vB r)
    have hmK_pos : 0 < mK := by
      obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hneB1 (fun r => klCycleSum p c (B + 1) α vB r)
      dsimp [mK]; rw [hreq]; exact hpos_all r hr
    set δ : ℝ := mK / (2 * μB)
    have hδ_pos : 0 < δ := by positivity
    let w : ℕ → ℝ := fun x => if vB x = 0 then δ else vB x
    have hw_pos : ∀ x ∈ coprimeModP p B, 0 < w x := fun x hx => by
      dsimp [w]; split_ifs with h0
      · exact hδ_pos
      · exact lt_of_le_of_ne (hvB_nn x hx) (Ne.symm h0)
    have hw_ge_v : ∀ x ∈ coprimeModP p B, vB x ≤ w x := fun x _ => by
      dsimp [w]; split_ifs with h0
      · rw [h0]; exact hδ_pos.le
      · exact le_rfl
    have hratio_gt : μB < klBellmanRatio p c B α w := by
      unfold klBellmanRatio; rw [dite_eq_left hneB1, Finset.lt_inf'_iff hneB1]
      intro r hr
      have hmod : r % p ^ B ∈ coprimeModP p B := by
        simpa using mod_pred_mem_coprimeModP hp hB1 hr
      rw [lt_div_iff₀ (hw_pos _ hmod)]
      have hK_ge : klCycleSum p c (B + 1) α vB r + δ * klMatrixCoeff p c (B + 1) α r u_bad ≤
          klCycleSum p c (B + 1) α w r := by
        simp_rw [klCycleSum_eq_sum_klMatrixCoeff, hB1']
        have h1 : ∀ x ∈ coprimeModP p B,
            klMatrixCoeff p c (B + 1) α r x * vB x +
              (if x = u_bad then δ * klMatrixCoeff p c (B + 1) α r u_bad else 0) ≤
            klMatrixCoeff p c (B + 1) α r x * w x := fun x hx => by
          by_cases hx_eq : x = u_bad
          · subst hx_eq; simp only [↓reduceIte, w, hv_bad0, mul_zero, zero_add]; linarith
          · simp only [hx_eq, ↓reduceIte, add_zero]
            exact mul_le_mul_of_nonneg_left (hw_ge_v x hx) (klMatrixCoeff_nonneg hp hα r x)
        have hsum := Finset.sum_le_sum h1
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ u_bad] at hsum
        simp only [hu_bad, ↓reduceIte] at hsum
        exact hsum
      have hKbad_pos := hKpos r hr u_bad hu_bad
      by_cases h0 : vB (r % p ^ B) = 0
      · dsimp [w]; simp only [h0, ↓reduceIte]
        have hμδ : μB * δ = mK / 2 := by dsimp [δ]; field_simp [hμB_pos.ne']
        have hmK_le : mK ≤ klCycleSum p c (B + 1) α vB r := Finset.inf'_le _ hr
        nlinarith
      · dsimp [w]; simp only [h0, ↓reduceIte]
        nlinarith [hvB_ineq r hr, mul_pos hδ_pos hKbad_pos]
    have hle_sup : klBellmanRatio p c B α w ≤ μB :=
      le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα)
        (klBellmanRatio_mem_admissible hp hB hw_pos)
    linarith
  exact ⟨vB, hvB_pos, hvB_sum, hvB_ineq⟩

private lemma exists_finite_level_exact_eigenmeasure {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hB : 1 ≤ B)
    (hord_all : ∀ k : ℕ, 1 ≤ k → orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)) :
    ∃ ν : ℕ → ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∑ r ∈ coprimeModP p k, ν k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u =
          klBellmanRadius p c B α * ν k u) := by
  set μB : ℝ := klBellmanRadius p c B α
  have hB1 : 2 ≤ B + 1 := Nat.succ_le_succ hB
  have hB1' : B + 1 - 1 = B := Nat.add_sub_cancel B 1
  obtain ⟨vB, hvB_pos, _, hvB_ineq⟩ :=
    exists_pos_bellman_maximizer hp hp_odd hc hα hB hord_all
  have hseq : ∀ n : ℕ, ∃ ν : ℕ → ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∀ r ∈ coprimeModP p k, 0 ≤ ν k r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B + 1 → ∑ r ∈ coprimeModP p k, ν k r = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), ν (k + 1) r = ν k u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
        ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤
          (μB + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ν k u) := fun n =>
    finite_bellman_primal_subeigen_measure hp hp_odd hc hB hα
      (by linarith [show (0 : ℝ) < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity])
  choose νn hνnn hνsum hνproj hνsub using hseq
  let fn : ℕ → (ℕ × ℕ → ℝ) := fun n idx =>
    if 1 ≤ idx.1 ∧ idx.1 ≤ B + 1 ∧ idx.2 ∈ coprimeModP p idx.1 then νn n idx.1 idx.2 else 0
  have hfn_mem : ∀ n : ℕ, fn n ∈ Set.univ.pi (fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1) := fun n idx _ => by
    dsimp [fn]; split_ifs with h
    · exact ⟨hνnn n idx.1 h.1 h.2.1 idx.2 h.2.2,
        (Finset.single_le_sum (fun s hs => hνnn n idx.1 h.1 h.2.1 s hs) h.2.2).trans_eq
          (hνsum n idx.1 h.1 h.2.1)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hfn_mem
  let νB : ℕ → ℕ → ℝ := fun k r => g (k, r)
  have hpt : ∀ k r, 1 ≤ k → k ≤ B + 1 → r ∈ coprimeModP p k →
      Tendsto (fun m => νn (φ m) k r) atTop (nhds (νB k r)) := fun k r hk hkb hr =>
    ((continuous_apply (k, r)).continuousAt.tendsto.comp hφ_tend).congr fun m => by
      simp [fn, hk, hkb, hr]
  have hB_nn : ∀ k, 1 ≤ k → k ≤ B + 1 → ∀ r ∈ coprimeModP p k, 0 ≤ νB k r := fun k _ _ r _ =>
    (hg_mem (k, r) (Set.mem_univ _)).1
  have hB_sum : ∀ k, 1 ≤ k → k ≤ B + 1 → ∑ r ∈ coprimeModP p k, νB k r = 1 := fun k hk hkb =>
    tendsto_nhds_unique (tendsto_finset_sum_e _ (fun r m => νn (φ m) k r) (νB k) fun r hr => hpt k r hk hkb hr)
      (tendsto_const_nhds.congr fun m => (hνsum (φ m) k hk hkb).symm)
  have hB_proj : ∀ k, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), νB (k + 1) r = νB k u :=
    fun k hk hkb u hu =>
      tendsto_nhds_unique
        (tendsto_finset_sum_e _ (fun r m => νn (φ m) (k + 1) r) (νB (k + 1)) fun r hr =>
          hpt (k + 1) r (by omega) (by omega) (Finset.mem_filter.mp hr).1)
        ((hpt k u hk (by omega) hu).congr fun m => (hνproj (φ m) k hk hkb u hu).symm)
  have hB_sub : ∀ k, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ coprimeModP p (k + 1), νB (k + 1) r * klMatrixCoeff p c (k + 1) α r u ≤ μB * νB k u :=
    fun k hk hkb u hu => by
      have hμ_t : Tendsto (fun m => μB + (1 : ℝ) / ((φ m + 1 : ℕ) : ℝ)) atTop (nhds μB) := by
        simpa [add_zero] using (tendsto_const_nhds (x := μB)).add (tendsto_one_div_succ_comp hφ_mono)
      exact le_of_tendsto_of_tendsto
        (tendsto_finset_sum_e _ (fun r m => νn (φ m) (k + 1) r * klMatrixCoeff p c (k + 1) α r u)
          (fun r => νB (k + 1) r * klMatrixCoeff p c (k + 1) α r u) fun r hr =>
            (hpt (k + 1) r (by omega) (by omega) hr).mul tendsto_const_nhds)
        (hμ_t.mul (hpt k u hk (by omega) hu))
        (Filter.Eventually.of_forall fun m => hνsub (φ m) k hk hkb u hu)
  have hsum_top : ∑ u ∈ coprimeModP p B,
      vB u * (μB * νB B u - ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * klMatrixCoeff p c (B + 1) α r u) ≤ 0 := by
    have hrew : ∑ u ∈ coprimeModP p B,
        vB u * (μB * νB B u - ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * klMatrixCoeff p c (B + 1) α r u) =
        ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * (μB * vB (r % p ^ B) - klCycleSum p c (B + 1) α vB r) := by
      have h1 : ∑ u ∈ coprimeModP p B, vB u * (μB * νB B u) =
          ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * (μB * vB (r % p ^ B)) := by
        calc _ = ∑ u ∈ coprimeModP p B,
                (∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), νB (B + 1) r) * (μB * vB u) :=
              Finset.sum_congr rfl fun u hu => by rw [hB_proj B hB le_rfl u hu]; ring
          _ = ∑ u ∈ coprimeModP p B,
                ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u),
                  νB (B + 1) r * (μB * vB (r % p ^ B)) :=
              Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
          _ = _ := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun ⟨_, _, hr, _⟩ => hr, fun hr =>
                  ⟨r % p ^ B, by simpa using mod_pred_mem_coprimeModP hp hB1 hr, hr, rfl⟩⟩
              · intro u₁ _ u₂ _ hne s hs₁ hs₂ r hr
                exact absurd ((Finset.mem_filter.mp (hs₁ hr)).2.symm.trans (Finset.mem_filter.mp (hs₂ hr)).2) hne
      have h2 : ∑ u ∈ coprimeModP p B,
          vB u * ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * klMatrixCoeff p c (B + 1) α r u =
          ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * klCycleSum p c (B + 1) α vB r := by
        simp_rw [Finset.mul_sum, klCycleSum_eq_sum_klMatrixCoeff, hB1', Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    rw [hrew]
    exact Finset.sum_nonpos fun r hr =>
      mul_nonpos_of_nonneg_of_nonpos (hB_nn (B + 1) (by omega) le_rfl r hr) (sub_nonpos.mpr (hvB_ineq r hr))
  have hB_eq_top : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ coprimeModP p (B + 1), νB (B + 1) r * klMatrixCoeff p c (B + 1) α r u = μB * νB B u := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (hvB_pos u hu).le (sub_nonneg.mpr (hB_sub B hB le_rfl u hu))).mp
      (le_antisymm hsum_top (Finset.sum_nonneg fun u hu =>
        mul_nonneg (hvB_pos u hu).le (sub_nonneg.mpr (hB_sub B hB le_rfl u hu))))
    intro u hu
    rcases mul_eq_zero.mp (hz u hu) with hv0 | hsub0
    · exact absurd hv0 (hvB_pos u hu).ne'
    · linarith
  have hB_eq_all : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ coprimeModP p (k + 1), νB (k + 1) r * klMatrixCoeff p c (k + 1) α r u = μB * νB k u := by
    intro k hk hkb
    obtain ⟨d, hd⟩ : ∃ d : ℕ, B = k + d := ⟨B - k, by omega⟩
    induction d generalizing k with
    | zero => rw [show k = B by omega]; exact hB_eq_top
    | succ d ih =>
        intro u hu
        have hsum_v : ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
              ∑ r ∈ coprimeModP p (k + 2), νB (k + 2) r * klMatrixCoeff p c (k + 2) α r v =
            ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u), μB * νB (k + 1) v :=
          Finset.sum_congr rfl fun v hv =>
            ih (k + 1) (by omega) (by omega) (by omega) v (Finset.mem_filter.mp hv).1
        rw [← Finset.mul_sum, hB_proj k hk hkb u hu] at hsum_v
        rw [Finset.sum_comm] at hsum_v
        have hlhs_eq : ∑ r ∈ coprimeModP p (k + 2),
              ∑ v ∈ (coprimeModP p (k + 1)).filter (fun v => v % p ^ k = u),
                νB (k + 2) r * klMatrixCoeff p c (k + 2) α r v =
            ∑ s ∈ coprimeModP p (k + 1), νB (k + 1) s * klMatrixCoeff p c (k + 1) α s u := by
          calc _ = ∑ r ∈ coprimeModP p (k + 2),
                    νB (k + 2) r * klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1)) u :=
                  Finset.sum_congr rfl fun r hr => by
                    rw [← Finset.mul_sum, klMatrixCoeff_fiber_sum hp hp_odd hc hk hα hr hu]
            _ = ∑ s ∈ coprimeModP p (k + 1),
                  ∑ r ∈ (coprimeModP p (k + 2)).filter (fun r => r % p ^ (k + 1) = s),
                    νB (k + 2) r * klMatrixCoeff p c (k + 1) α (r % p ^ (k + 1)) u := by
                rw [← Finset.sum_biUnion]
                · refine Finset.sum_congr (Finset.ext fun r => ?_).symm fun _ _ => rfl
                  simp only [Finset.mem_biUnion, Finset.mem_filter]
                  exact ⟨fun ⟨_, _, hr, _⟩ => hr, fun hr =>
                    ⟨r % p ^ (k + 1), by simpa using mod_pred_mem_coprimeModP hp (by omega : 2 ≤ k + 2) hr, hr, rfl⟩⟩
                · intro s₁ _ s₂ _ hne s hs₁ hs₂ r hr
                  exact absurd ((Finset.mem_filter.mp (hs₁ hr)).2.symm.trans (Finset.mem_filter.mp (hs₂ hr)).2) hne
            _ = ∑ s ∈ coprimeModP p (k + 1),
                  (∑ r ∈ (coprimeModP p (k + 2)).filter (fun r => r % p ^ (k + 1) = s), νB (k + 2) r) *
                    klMatrixCoeff p c (k + 1) α s u :=
                Finset.sum_congr rfl fun s _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
            _ = _ := Finset.sum_congr rfl fun s hs => by rw [hB_proj (k + 1) (by omega) (by omega) s hs]
        linarith
  exact ⟨νB, hB_nn, hB_sum, hB_proj, hB_eq_all⟩

/-- **Exact Profinite Two-Map Eigenmeasure Existence (`=`, `0` Axioms):**
Whenever `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, there exists a projective probability
system `σ_*` satisfying **exact equality** in `#647`'s two-map transfer equation at every
level `k ≥ 1`, exact level-2 cylinder saturation, and exact zero cyclic log-product. -/
theorem exists_exact_optimal_two_map_eigenmeasure {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∃ (σ : ℕ → ℕ → ℝ) (μ : ℝ),
      μ = feketeKrasikovFloor p α * kirchhoffLamP p α ∧
      0 < μ ∧
      IsProjectiveProbSystem p σ ∧
      (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) ∧
      (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∑ u ∈ sigmaSupport p k σ,
          Real.log ((2 : ℝ) ^ (-α) +
            ((p : ℝ) / 2) ^ α / μ *
              (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) = 0) := by
  have hord_all := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2
  set μ : ℝ := feketeKrasikovFloor p α * kirchhoffLamP p α
  have hμ_pos : 0 < μ := by
    have hne1 := coprimeModP_nonempty hp le_rfl
    have hne2 := coprimeModP_nonempty hp (by decide : 1 ≤ 2)
    have hmin_pos : 0 < klBellmanRatio p c 1 α (fun _ => 1) := by
      unfold klBellmanRatio; rw [dite_eq_left hne2, Finset.lt_inf'_iff hne2]
      intro r hr; dsimp only; rw [div_one, klCycleSum_eq_sum_klMatrixCoeff]
      exact Finset.sum_pos (fun u hu => by
        simpa using klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc le_rfl hα
          (hord_all 2 (by decide)) hr (by simpa using hu)) hne1
    exact (hmin_pos.trans_le (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc le_rfl hα)
      (klBellmanRatio_mem_admissible hp le_rfl (fun _ _ => one_pos)))).trans_le
      (klBellmanRadius_le_fekete_mul_lam hp hp_odd hc le_rfl hα)
  choose νseq hνnn hνsum hνproj hνeq using fun n : ℕ =>
    exists_finite_level_exact_eigenmeasure hp hp_odd hc hα (Nat.succ_pos n) hord_all
  let fseq : ℕ → (ℕ × ℕ → ℝ) := fun n idx =>
    if 1 ≤ idx.1 ∧ idx.1 ≤ n + 2 ∧ idx.2 ∈ coprimeModP p idx.1 then νseq n idx.1 idx.2 else 0
  have hf_mem : ∀ n : ℕ, fseq n ∈ Set.univ.pi (fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1) := fun n idx _ => by
    dsimp [fseq]; split_ifs with h
    · exact ⟨hνnn n idx.1 h.1 h.2.1 idx.2 h.2.2,
        (Finset.single_le_sum (fun s hs => hνnn n idx.1 h.1 h.2.1 s hs) h.2.2).trans_eq
          (hνsum n idx.1 h.1 h.2.1)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨g, hg_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hf_mem
  let νstar : ℕ → ℕ → ℝ := fun k r => g (k, r)
  have hfev : ∀ k r, 1 ≤ k → r ∈ coprimeModP p k → Tendsto (fun m => νseq (φ m) k r) atTop (nhds (νstar k r)) :=
    fun k r hk hr => ((continuous_apply (k, r)).continuousAt.tendsto.comp hφ_tend).congr'
      (Filter.eventually_atTop.mpr ⟨k, fun m hm => by
        have hφge : k ≤ φ m := hm.trans (hφ_mono.id_le m)
        simp [fseq, hk, show k ≤ φ m + 2 by omega, hr]⟩)
  have hμ_tend : Tendsto (fun m => klBellmanRadius p c (φ m + 1) α) atTop (nhds μ) :=
    ((klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα).2).comp
      ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  have hproj_ν : IsProjectiveProbSystem p νstar :=
    ⟨fun k _ r _ => (hg_mem (k, r) (Set.mem_univ _)).1,
     fun k hk => tendsto_nhds_unique
       (tendsto_finset_sum_e _ (fun r m => νseq (φ m) k r) (νstar k) fun r hr => hfev k r hk hr)
       (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k, fun m hm =>
         (hνsum (φ m) k hk (by have := hm.trans (hφ_mono.id_le m); omega)).symm⟩)),
     fun k hk u hu => tendsto_nhds_unique
       (tendsto_finset_sum_e _ (fun r m => νseq (φ m) (k + 1) r) (νstar (k + 1)) fun r hr =>
         hfev (k + 1) r (by omega) (Finset.mem_filter.mp hr).1)
       ((hfev k u hk hu).congr' (Filter.eventually_atTop.mpr ⟨k, fun m hm =>
         (hνproj (φ m) k hk (by have := hm.trans (hφ_mono.id_le m); omega) u hu).symm⟩))⟩
  have heq_ν : ∀ k, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ∑ r ∈ coprimeModP p (k + 1), νstar (k + 1) r * klMatrixCoeff p c (k + 1) α r u = μ * νstar k u :=
    fun k hk u hu => tendsto_nhds_unique
      (tendsto_finset_sum_e _ (fun r m => νseq (φ m) (k + 1) r * klMatrixCoeff p c (k + 1) α r u)
        (fun r => νstar (k + 1) r * klMatrixCoeff p c (k + 1) α r u) fun r hr =>
          (hfev (k + 1) r (by omega) hr).mul tendsto_const_nhds)
      ((hμ_tend.mul (hfev k u hk hu)).congr' (Filter.eventually_atTop.mpr ⟨k, fun m hm =>
        (hνeq (φ m) k hk (by have := hm.trans (hφ_mono.id_le m); omega) u hu).symm⟩))
  let σ := profiniteNuToSigma p α νstar
  have heq_σ : ∀ k, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u := fun k hk u hu => by
    have hdiff := profiniteNuToSigma_sub_div2 (ν := νstar) hp hp_odd hα hk hu
    have hodd := profiniteNuToSigma_oddChild_eq (c := c) (α := α) (ν := νstar) hp hp_odd hc hk hu
    rw [heq_ν k hk u hu] at hodd
    have hterm : ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) =
        (1 - (2 : ℝ) ^ (-α)) * νstar k u := by
      dsimp only [σ]
      rw [div_mul_eq_mul_div, hodd]; field_simp [hμ_pos.ne']
    dsimp only [σ]; linarith [hdiff, hterm]
  have hproj_σ : IsProjectiveProbSystem p σ := by
    refine ⟨fun k hk u hu => ?_, fun k hk => ?_, fun k hk u hu =>
      profiniteNuToSigma_proj hp hp_odd hα hproj_ν hk hu⟩
    · unfold σ profiniteNuToSigma; dsimp only
      have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
        have hneg : -((Nat.totient (p ^ k) : ℕ) : ℝ) * α < 0 := by nlinarith
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg]
      have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
      exact mul_nonneg (mul_nonneg h1q_pos.le (inv_nonneg.mpr hden_pos.le))
        (Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (hproj_ν.nonneg k hk _ (div2PowP_mem hp hp_odd hk hu)))
    · unfold σ profiniteNuToSigma; dsimp only
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum_j : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
          ∑ u ∈ coprimeModP p k, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * νstar k (div2PowP p k j u) =
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := fun j _ => by
        rw [← Finset.mul_sum, sum_div2PowP_eq hp hp_odd hk, hproj_ν.sum_one k hk, mul_one]
      rw [Finset.sum_congr rfl hsum_j]
      have hq_lt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hgeom : ∑ j ∈ Finset.range (Nat.totient (p ^ k)), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) =
          (1 - (2 : ℝ) ^ (-(α * ((Nat.totient (p ^ k) : ℕ) : ℝ)))) / (1 - (2 : ℝ) ^ (-α)) := by
        have hrew : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := fun j => by
          rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        simp_rw [hrew]
        rw [geom_range_sum_inv hq_lt1.ne (Nat.totient (p ^ k)),
            ← Real.rpow_natCast _ (Nat.totient (p ^ k)), ← Real.rpow_mul (by norm_num)]
        ring_nf
      have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
      have hden_ne : 1 - (2 : ℝ) ^ (-(α * ((Nat.totient (p ^ k) : ℕ) : ℝ))) ≠ 0 := by
        have hneg : -(α * ((Nat.totient (p ^ k) : ℕ) : ℝ)) < 0 := by nlinarith
        exact sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg).ne'
      rw [hgeom, show -((Nat.totient (p ^ k) : ℕ) : ℝ) * α = -(α * ((Nat.totient (p ^ k) : ℕ) : ℝ)) by ring]
      field_simp [hden_ne, (sub_pos.mpr hq_lt1).ne']
  have hsub_σ : IsTwoMapCollatzSubMeasure p c α μ σ := fun k hk u hu => (heq_σ k hk u hu).le
  have hsat := (twoMapCollatzSubMeasure_eq_iff_level2_cap_eq hp hp_odd hc hα hμ_pos hproj_σ hsub_σ le_rfl).mpr
    (heq_σ 1 le_rfl)
  have hcyc0 : ∀ k, 1 ≤ k →
      ∑ u ∈ sigmaSupport p k σ,
        Real.log ((2 : ℝ) ^ (-α) +
          ((p : ℝ) / 2) ^ α / μ *
            (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) = 0 := fun k hk => by
    have hcon : ∑ u ∈ sigmaSupport p k σ,
        Real.log ((2 : ℝ) ^ (-α) +
          ((p : ℝ) / 2) ^ α / μ *
            (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) =
        ∑ u ∈ sigmaSupport p k σ, (Real.log (σ k u) - Real.log (σ k (div2ModP p k u))) :=
      Finset.sum_congr rfl fun u hu => by
        have hu_mem := (Finset.mem_filter.mp hu).1
        have hpos_u := (Finset.mem_filter.mp hu).2
        have hpos_d := (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ_pos hproj_σ hsub_σ hk hu_mem).mp hpos_u
        have harg : (2 : ℝ) ^ (-α) + ((p : ℝ) / 2) ^ α / μ *
            (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u)) =
            σ k u / σ k (div2ModP p k u) := by
          have he := heq_σ k hk u hu_mem
          field_simp [hpos_d.ne', hμ_pos.ne'] at he ⊢; linarith [he]
        rw [harg, Real.log_div hpos_u.ne' hpos_d.ne']
    rw [hcon, Finset.sum_sub_distrib]
    have hbij : ∑ u ∈ sigmaSupport p k σ, Real.log (σ k (div2ModP p k u)) =
        ∑ v ∈ sigmaSupport p k σ, Real.log (σ k v) :=
      Finset.sum_nbij (div2ModP p k)
        (fun u hu => by
          rw [sigmaSupport, Finset.mem_filter] at hu ⊢
          exact ⟨by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu.1,
            (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ_pos hproj_σ hsub_σ hk hu.1).mp hu.2⟩)
        (fun u₁ hu₁ u₂ hu₂ he => by
          have := congrArg (mul2PowP p k 1) he
          simpa [← div2PowP_one, mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hu₁).1,
            mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hu₂).1] using this)
        (fun v hv => by
          have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
          have hm := mul2PowP_mem (j := 1) hp hp_odd hk hv'.1
          have hd_eq : div2ModP p k (mul2PowP p k 1 v) = v := by
            rw [← div2PowP_one]; exact div2PowP_mul2PowP hp hp_odd hv'.1
          exact ⟨mul2PowP p k 1 v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm,
            (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ_pos hproj_σ hsub_σ hk hm).mpr
              (by rw [hd_eq]; exact hv'.2)⟩), hd_eq⟩)
        (fun _ _ => rfl)
    linarith
  exact ⟨σ, μ, rfl, hμ_pos, hproj_σ, heq_σ, hsat, hcyc0⟩

end

end CollatzAnalytic.KrasikovExactEigenmeasureBase

/- APAF Bioinformatics | KrasikovExactEigenmeasureBase.lean | Approved | 2026-12-24 -/
