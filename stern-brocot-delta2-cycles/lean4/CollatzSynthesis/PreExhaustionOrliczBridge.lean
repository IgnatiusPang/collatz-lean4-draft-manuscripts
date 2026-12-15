/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzSynthesis.DensityAndOrbitMin
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedMultiscaleL1Core
import CollatzSynthesis.TwistedMultiscaleDFT
import CollatzSynthesis.ModularSliceEntropyCore
import CollatzSynthesis.ModularSliceOrliczBound
import CollatzSynthesis.PreExhaustionNegBinCore
import CollatzSynthesis.PreExhaustionDriftWeight

/-!
# `CollatzSynthesis.PreExhaustionOrliczBridge`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

/-- Finite Green pushforward visitation count `∑ s ∈ W, #{x ∈ A : iterSyracuse s x = y}`. -/
def syrGreenCount (A W : Finset ℕ) (y : ℕ) : ℕ :=
  ∑ s ∈ W, (A.filter (fun x => iterSyracuse s x = y)).card

/-- Harmonic-Radon-Nikodym density `g_{K,N}(y) = H_N * y * G(y) / (|W| * 2^K)`. -/
def syrGreenRN (K N : ℕ) (A W : Finset ℕ) (y : ℕ) : ℝ :=
  if y = 0 ∨ W.card = 0 then 0
  else ((harmonic N : ℝ) * (y : ℝ) * (syrGreenCount A W y : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K)

/-- Weighted `L log L` Orlicz Green moment `∑_{1 ≤ y ≤ N} Ψ(g(y)) / (y * H_N)`. -/
def syrGreenOrliczMoment (K N : ℕ) (A W : Finset ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ))

/-- Uniform-integrability tail `∑_{1 ≤ y ≤ N, g(y) > M} g(y) / (y * H_N)`. -/
def syrGreenUITail (K N : ℕ) (A W : Finset ℕ) (M : ℝ) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
    syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ))

theorem syrGreenRN_nonneg (K N : ℕ) (A W : Finset ℕ) (y : ℕ) :
    0 ≤ syrGreenRN K N A W y := by
  unfold syrGreenRN
  split_ifs
  · exact le_rfl
  · have hH : (0 : ℝ) ≤ (harmonic N : ℝ) := by
      rw [← logWeight_true N]; exact_mod_cast logWeight_nonneg (fun _ => True) N
    positivity

private lemma t22OrlBr_psi_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    orliczPsi u ≤ orliczPsi v := by
  unfold orliczPsi
  have hlog_u : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + u) ≤ Real.log (1 + v) := Real.log_le_log (by linarith) (by linarith)
  exact mul_le_mul huv hlog_le hlog_u (le_trans hu huv)

private lemma t22OrlBr_psi_tangent_lower {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    orliczPsi w + (Real.log (1 + w) + w / (1 + w)) * (x - w) ≤ orliczPsi x := by
  unfold orliczPsi
  have hw1 : 0 < 1 + w := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hlog_div : Real.log ((1 + w) / (1 + x)) ≤ (1 + w) / (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hw1 hx1)
  rw [Real.log_div hw1.ne' hx1.ne'] at hlog_div
  have hlog_ge : Real.log (1 + w) - ((1 + w) / (1 + x) - 1) ≤ Real.log (1 + x) := by linarith
  have hmul_x : x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) ≤ x * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hlog_ge hx
  have hdiff_nn : 0 ≤ x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) -
      (w * Real.log (1 + w) + (Real.log (1 + w) + w / (1 + w)) * (x - w)) := by
    have heq : x * (Real.log (1 + w) - ((1 + w) / (1 + x) - 1)) -
        (w * Real.log (1 + w) + (Real.log (1 + w) + w / (1 + w)) * (x - w)) =
        (x - w) ^ 2 / ((1 + x) * (1 + w)) := by
      field_simp [hw1.ne', hx1.ne']; ring
    rw [heq]; positivity
  linarith

theorem orliczPsi_subconvex_weighted_sum_le {ι : Type*} (I : Finset ι)
    (ω f : ι → ℝ) (Ω : ℝ) (hΩ : 1 ≤ Ω)
    (hω_nn : ∀ i ∈ I, 0 ≤ ω i) (hω_sum : ∑ i ∈ I, ω i ≤ Ω)
    (hf_nn : ∀ i ∈ I, 0 ≤ f i) :
    orliczPsi (∑ i ∈ I, ω i * f i) ≤
      ∑ i ∈ I, ω i * (Real.log Ω * f i + orliczPsi (f i)) := by
  have hΩ_pos : 0 < Ω := by linarith
  set w : ℝ := ∑ i ∈ I, ω i * f i
  have hw_nn : 0 ≤ w := Finset.sum_nonneg fun i hi => mul_nonneg (hω_nn i hi) (hf_nn i hi)
  set α : ι → ℝ := fun i => ω i / Ω
  set α₀ : ℝ := (Ω - ∑ i ∈ I, ω i) / Ω
  have hα_nn : ∀ i ∈ I, 0 ≤ α i := fun i hi => div_nonneg (hω_nn i hi) hΩ_pos.le
  have hα₀_nn : 0 ≤ α₀ := div_nonneg (by linarith) hΩ_pos.le
  have hα_sum : (∑ i ∈ I, α i) + α₀ = 1 := by
    dsimp [α, α₀]; rw [← Finset.sum_div]; field_simp [hΩ_pos.ne']; ring
  have hw_eq : (∑ i ∈ I, α i * (Ω * f i)) = w := by
    dsimp [α, w]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp [hΩ_pos.ne']
  set m_slope : ℝ := Real.log (1 + w) + w / (1 + w)
  have hpt_i : ∀ i ∈ I,
      α i * (orliczPsi w + m_slope * (Ω * f i - w)) ≤ α i * orliczPsi (Ω * f i) := fun i hi =>
    mul_le_mul_of_nonneg_left
      (t22OrlBr_psi_tangent_lower hw_nn (mul_nonneg hΩ_pos.le (hf_nn i hi))) (hα_nn i hi)
  have hpt_0 : α₀ * (orliczPsi w + m_slope * (0 - w)) ≤ 0 := by
    have ht0 := t22OrlBr_psi_tangent_lower hw_nn le_rfl
    have hpsi0 : orliczPsi 0 = 0 := by simp [orliczPsi]
    rw [hpsi0] at ht0
    exact (mul_le_mul_of_nonneg_left ht0 hα₀_nn).trans_eq (mul_zero _)
  have hlhs_id : (∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w))) +
      α₀ * (orliczPsi w + m_slope * (0 - w)) = orliczPsi w := by
    have hlin : ∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w)) =
        (∑ i ∈ I, α i) * orliczPsi w + m_slope * ((∑ i ∈ I, α i * (Ω * f i)) - (∑ i ∈ I, α i) * w) := by
      trans ∑ i ∈ I, (α i * orliczPsi w + m_slope * (α i * (Ω * f i) - α i * w))
      · refine Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hlin, hw_eq]
    calc (∑ i ∈ I, α i) * orliczPsi w + m_slope * (w - (∑ i ∈ I, α i) * w) +
          α₀ * (orliczPsi w + m_slope * (0 - w))
        = ((∑ i ∈ I, α i) + α₀) * orliczPsi w +
            m_slope * (w - ((∑ i ∈ I, α i) + α₀) * w) := by ring
      _ = orliczPsi w := by rw [hα_sum]; ring
  have hjensen : orliczPsi w ≤ ∑ i ∈ I, α i * orliczPsi (Ω * f i) := by
    calc orliczPsi w = (∑ i ∈ I, α i * (orliczPsi w + m_slope * (Ω * f i - w))) +
          α₀ * (orliczPsi w + m_slope * (0 - w)) := hlhs_id.symm
      _ ≤ (∑ i ∈ I, α i * orliczPsi (Ω * f i)) + 0 := add_le_add (Finset.sum_le_sum hpt_i) hpt_0
      _ = ∑ i ∈ I, α i * orliczPsi (Ω * f i) := add_zero _
  refine hjensen.trans (Finset.sum_le_sum fun i hi => ?_)
  dsimp [α]; unfold orliczPsi
  rw [show ω i / Ω * (Ω * f i * Real.log (1 + Ω * f i)) = ω i * f i * Real.log (1 + Ω * f i) by
    field_simp [hΩ_pos.ne']]
  have hlog_bd : Real.log (1 + Ω * f i) ≤ Real.log Ω + Real.log (1 + f i) := by
    rw [← Real.log_mul hΩ_pos.ne' (by linarith [hf_nn i hi])]
    exact Real.log_le_log (by nlinarith [hf_nn i hi]) (by nlinarith [hf_nn i hi, hΩ])
  calc ω i * f i * Real.log (1 + Ω * f i)
      ≤ ω i * f i * (Real.log Ω + Real.log (1 + f i)) :=
        mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg (hω_nn i hi) (hf_nn i hi))
    _ = ω i * (Real.log Ω * f i + f i * Real.log (1 + f i)) := by ring

lemma t22OrlBr_mod_three_pow_harmonic_le (K s a N : ℕ) (w : ZMod (3 ^ s)) :
    (∑ y ∈ (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
      (1 / (y : ℝ))) ≤ 3 / (3 : ℝ) ^ s := by
  let Y_set := (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w)
  let Q_set := Finset.Ico (2 ^ (K - a)) (4 * 2 ^ (K - a))
  have h3_pos : 0 < 3 ^ s := by positivity
  have hmaps : Set.MapsTo (fun y => y / 3 ^ s) (Y_set : Set ℕ) (Q_set : Set ℕ) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2.1 with ⟨hlo, hhi⟩
    refine Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le h3_pos).mpr (by linarith),
      (Nat.div_lt_iff_lt_mul h3_pos).mpr (by linarith)⟩
  have hinj : Set.InjOn (fun y => y / 3 ^ s) (Y_set : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hdiv
    have hw₁ := (Finset.mem_filter.mp hy₁).2.2
    have hw₂ := (Finset.mem_filter.mp hy₂).2.2
    have hmod : y₁ % 3 ^ s = y₂ % 3 ^ s :=
      (ZMod.natCast_eq_natCast_iff' y₁ y₂ (3 ^ s)).mp (hw₁.trans hw₂.symm)
    have hd₁ := Nat.div_add_mod y₁ (3 ^ s)
    have hd₂ := Nat.div_add_mod y₂ (3 ^ s)
    dsimp at hdiv; rw [hdiv, hmod] at hd₁
    exact hd₁.symm.trans hd₂
  have hcard : (Y_set.card : ℝ) ≤ 3 * (2 : ℝ) ^ (K - a) := by
    have hc1 : Y_set.card ≤ Q_set.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hc2 : Q_set.card = 3 * 2 ^ (K - a) := by dsimp [Q_set]; rw [Nat.card_Ico]; omega
    exact_mod_cast (hc1.trans_eq hc2)
  have hpt : ∀ y ∈ Y_set, (1 / (y : ℝ)) ≤ 1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) := by
    intro y hy
    have hlo : ((3 ^ s * 2 ^ (K - a) : ℕ) : ℝ) ≤ (y : ℝ) :=
      by exact_mod_cast (Finset.mem_filter.mp hy).2.1.1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlo
    exact one_div_le_one_div_of_le (by positivity) hlo
  calc ∑ y ∈ Y_set, (1 / (y : ℝ))
      ≤ ∑ _y ∈ Y_set, (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) := Finset.sum_le_sum hpt
    _ = (Y_set.card : ℝ) * (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (2 : ℝ) ^ (K - a)) * (1 / ((3 : ℝ) ^ s * (2 : ℝ) ^ (K - a))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 / (3 : ℝ) ^ s := by
        field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity, show (2 : ℝ) ^ (K - a) ≠ 0 by positivity]

lemma t22OrlBr_syrGreenRN_le_drift_sum {K y : ℕ} (hK : 2000 ≤ K) (hy1 : 1 ≤ y) :
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeeds K
    let W := preExhaustionWindow K
    syrGreenRN K N A W y ≤
      ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
  intro N A W
  obtain ⟨hW_ne, _, _⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_card_ne : W.card ≠ 0 := Finset.card_ne_zero.mpr hW_ne
  have hy_ne : y ≠ 0 := by omega
  have hnot : ¬ (y = 0 ∨ W.card = 0) := by push Not; exact ⟨hy_ne, hW_card_ne⟩
  unfold syrGreenRN
  simp only [hnot, ↓reduceIte]
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp [N]; omega
  have hLN_nn : 0 ≤ (harmonic N : ℝ) := (by exact_mod_cast harmonic_pos_of_pos hN1 : (0 : ℝ) < _).le
  have hK_not : ¬ K < 2000 := by omega
  have hmem_good : ∀ {x : ℕ}, x ∈ A → ∀ s ∈ W,
      x ∈ oddDyadicShell (K + 1) ∧ sumSyracuseVal s x ∈ canonicalDriftSlice s := by
    intro x hx s hs
    simp only [A, preExhaustionGoodSeeds, hK_not, ↓reduceIte, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2 s hs⟩
  have hrow : ∀ s ∈ W,
      ((harmonic N : ℝ) * (y : ℝ) * ((A.filter (fun x => iterSyracuse s x = y)).card : ℝ)) /
        ((W.card : ℝ) * (2 : ℝ) ^ K) ≤
      ∑ a ∈ canonicalDriftSlice s,
        driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    let F := canonicalDriftSlice s
    let p := boundedJointLaw s (3 * s + 1)
    have hsub_bi : A.filter (fun x => iterSyracuse s x = y) ⊆
        F.biUnion (fun a => A.filter (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hy_eq⟩
      exact Finset.mem_biUnion.mpr ⟨_, (hmem_good hxA s hs).2, Finset.mem_filter.mpr ⟨hxA, rfl, hy_eq⟩⟩
    have hcard_split : ((A.filter (fun x => iterSyracuse s x = y)).card : ℝ) ≤
        ∑ a ∈ F, ((A.filter (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    calc ((harmonic N : ℝ) * (y : ℝ) * ((A.filter (fun x => iterSyracuse s x = y)).card : ℝ)) /
          ((W.card : ℝ) * (2 : ℝ) ^ K)
        ≤ ((harmonic N : ℝ) * (y : ℝ) * ∑ a ∈ F, ((A.filter (fun x =>
            sumSyracuseVal s x = a ∧ iterSyracuse s x = y)).card : ℝ)) /
            ((W.card : ℝ) * (2 : ℝ) ^ K) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_split (by positivity)) (by positivity)
      _ = ∑ a ∈ F, ((harmonic N : ℝ) * (y : ℝ) * ((A.filter (fun x =>
            sumSyracuseVal s x = a ∧ iterSyracuse s x = y)).card : ℝ)) /
            ((W.card : ℝ) * (2 : ℝ) ^ K) := by
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ a ∈ F, driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
          refine Finset.sum_le_sum fun a haF => ?_
          by_cases hbin : inHarmonicBin K s a y
          · have ha_flt := Finset.mem_filter.mp haF
            have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
            have haK : a ≤ K := by omega
            have hsub_sh : A.filter (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y) ⊆
                (oddDyadicShell (K + 1)).filter
                  (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y) := fun x hx => by
              rcases Finset.mem_filter.mp hx with ⟨hxA, hrest⟩
              exact Finset.mem_filter.mpr ⟨(hmem_good hxA s hs).1, hrest⟩
            have hpre : ((A.filter (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y)).card : ℝ) ≤
                (2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)) :=
              le_trans (by exact_mod_cast Finset.card_le_card hsub_sh)
                (shell_preimage_card_le_boundedJointLaw K s (3 * s + 1) a y haM)
            have hp_id : p a (y : ZMod (3 ^ s)) =
                (syrSliceQ s F p a / (3 : ℝ) ^ s) * modularSliceDensity s a (y : ZMod (3 ^ s)) := by
              unfold modularSliceDensity
              change p a (y : ZMod (3 ^ s)) =
                (syrSliceQ s F p a / (3 : ℝ) ^ s) *
                  (if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a (y : ZMod (3 ^ s)) / syrSliceQ s F p a)
              by_cases hq0 : syrSliceQ s F p a = 0
              · simp only [hq0, ↓reduceIte, mul_zero]
                have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
                have hsum0 : ∑ w : ZMod (3 ^ s), p a w = 0 := hq0
                exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
                  boundedJointLaw_nonneg s (3 * s + 1) a u).mp hsum0 _ (Finset.mem_univ _)
              · simp only [hq0, ↓reduceIte]
                field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
            have hy_lt : (y : ℝ) ≤ 4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a) := by
              exact_mod_cast hbin.2.le
            have h2K : (2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ K := by
              rw [← pow_add, Nat.sub_add_cancel haK]
            unfold driftWeight
            simp only [hbin, ↓reduceIte]
            rw [show 2 ^ (K + 1) - 1 = N from rfl, show preExhaustionWindow K = W from rfl]
            calc ((harmonic N : ℝ) * (y : ℝ) * ((A.filter (fun x =>
                    sumSyracuseVal s x = a ∧ iterSyracuse s x = y)).card : ℝ)) /
                    ((W.card : ℝ) * (2 : ℝ) ^ K)
                ≤ ((harmonic N : ℝ) * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
                    ((2 : ℝ) ^ a * p a (y : ZMod (3 ^ s)))) /
                    ((W.card : ℝ) * (2 : ℝ) ^ K) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hy_lt hLN_nn) hpre
                    (by positivity) (by positivity)
              _ = ((4 * (harmonic N : ℝ) / (W.card : ℝ)) * syrSliceQ s F p a) *
                    modularSliceDensity s a (y : ZMod (3 ^ s)) := by
                  rw [hp_id]
                  have h3ne : (3 : ℝ) ^ s ≠ 0 := by positivity
                  have h2ne : (2 : ℝ) ^ K ≠ 0 := by positivity
                  calc ((harmonic N : ℝ) * (4 * (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a)) *
                        ((2 : ℝ) ^ a * ((syrSliceQ s F p a / (3 : ℝ) ^ s) *
                          modularSliceDensity s a (y : ZMod (3 ^ s))))) /
                        ((W.card : ℝ) * (2 : ℝ) ^ K)
                      = (4 * (harmonic N : ℝ) * syrSliceQ s F p a *
                          modularSliceDensity s a (y : ZMod (3 ^ s)) *
                          ((3 : ℝ) ^ s / (3 : ℝ) ^ s) *
                          (((2 : ℝ) ^ (K - a) * (2 : ℝ) ^ a) / (2 : ℝ) ^ K)) / (W.card : ℝ) := by ring
                    _ = ((4 * (harmonic N : ℝ) / (W.card : ℝ)) * syrSliceQ s F p a) *
                          modularSliceDensity s a (y : ZMod (3 ^ s)) := by
                        rw [div_self h3ne, h2K, div_self h2ne]; ring
          · have hempty : A.filter (fun x => sumSyracuseVal s x = a ∧ iterSyracuse s x = y) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxA, hsum, hy_eq⟩
              obtain ⟨hx_sh, ha_can⟩ := hmem_good hxA s hs
              have hhit := (preExhaustion_hit_bin_and_contraction hK hx_sh hs ha_can).2.2.2
              rw [hsum, hy_eq] at hhit
              exact hbin hhit
            rw [hempty, Finset.card_empty]
            unfold driftWeight; simp [hbin]
  unfold syrGreenCount
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum hrow

/-- **Unconditional Pre-Exhaustion Green `L log L` Orlicz Shell Bound (`unconditional_green_orlicz_shell_bound`).** -/
theorem unconditional_green_orlicz_shell_bound :
    ∃ C_Green : ℝ, 0 ≤ C_Green ∧ ∀ K : ℕ, 2000 ≤ K →
      syrGreenOrliczMoment K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) ≤
        C_Green := by
  obtain ⟨C_Orlicz, hC_pos, hC_orl⟩ := unconditional_modular_slice_orlicz_bound
  let C_Green : ℝ := 12 * (Real.log 30000 + C_Orlicz)
  have hlog30k_nn : 0 ≤ Real.log 30000 := Real.log_nonneg (by norm_num)
  refine ⟨C_Green, by positivity, fun K hK => ?_⟩
  set N := 2 ^ (K + 1) - 1
  set A := preExhaustionGoodSeeds K
  set W := preExhaustionWindow K
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp [N]; omega
  have hLN_pos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN1
  obtain ⟨hW_ne, _, _⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW_ne)
  have hpt_y : ∀ y ∈ Finset.Icc 1 N,
      orliczPsi (syrGreenRN K N A W y) ≤
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s)))) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hg_nn : 0 ≤ syrGreenRN K N A W y := syrGreenRN_nonneg K N A W y
    have hg_le := t22OrlBr_syrGreenRN_le_drift_sum hK hy1
    let idxSet := W.sigma canonicalDriftSlice
    have hω_nn : ∀ p_sa ∈ idxSet, 0 ≤ driftWeight K p_sa.1 p_sa.2 y := by
      intro p_sa _; unfold driftWeight
      split_ifs
      · exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun w _ => boundedJointLaw_nonneg p_sa.1 (3 * p_sa.1 + 1) p_sa.2 w)
      · exact le_rfl
    have hω_sum : ∑ p_sa ∈ idxSet, driftWeight K p_sa.1 p_sa.2 y ≤ 30000 := by
      rw [Finset.sum_sigma]; exact drift_weight_sum_uniform_bound K y hK
    have hf_nn : ∀ p_sa ∈ idxSet, 0 ≤ modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)) := by
      intro p_sa _; unfold modularSliceDensity; dsimp
      split_ifs
      · exact le_rfl
      · exact div_nonneg
          (mul_nonneg (by positivity) (boundedJointLaw_nonneg p_sa.1 (3 * p_sa.1 + 1) p_sa.2 _))
          (Finset.sum_nonneg fun w _ => boundedJointLaw_nonneg p_sa.1 (3 * p_sa.1 + 1) p_sa.2 w)
    have hpsi1 : orliczPsi (syrGreenRN K N A W y) ≤
        orliczPsi (∑ p_sa ∈ idxSet,
          driftWeight K p_sa.1 p_sa.2 y * modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1))) := by
      rw [Finset.sum_sigma]; exact t22OrlBr_psi_mono hg_nn hg_le
    exact hpsi1.trans ((orliczPsi_subconvex_weighted_sum_le idxSet
      (fun p_sa => driftWeight K p_sa.1 p_sa.2 y)
      (fun p_sa => modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)))
      30000 (by norm_num) hω_nn hω_sum hf_nn).trans_eq (Finset.sum_sigma _ _ _))
  unfold syrGreenOrliczMoment
  have hswap1 :
      ∑ y ∈ Finset.Icc 1 N, orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ)) ≤
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * (harmonic N : ℝ)) := by
    calc ∑ y ∈ Finset.Icc 1 N, orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ))
        ≤ ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y *
                (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                  orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * (harmonic N : ℝ)) :=
          Finset.sum_le_sum fun y hy =>
            div_le_div_of_nonneg_right (hpt_y y hy)
              (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos).le
      _ = ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y *
                (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                  orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
                ((y : ℝ) * (harmonic N : ℝ)) := by
          simp_rw [Finset.sum_div]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine hswap1.trans ?_
  have hK_not : ¬ K < 2000 := by omega
  have hs_bound : ∀ s ∈ W,
      (∑ a ∈ canonicalDriftSlice s,
        ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
            ((y : ℝ) * (harmonic N : ℝ))) ≤
      (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) := by
    intro s hs
    have hs_mem := hs
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    have hs1 : 1 ≤ s := by omega
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    let F := canonicalDriftSlice s
    let p := boundedJointLaw s (3 * s + 1)
    have hFM1 : F ⊆ Finset.range (3 * s + 1 + 1) :=
      (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ _))
    have ha_bound : ∀ a ∈ F,
        (∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y *
            (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
            ((y : ℝ) * (harmonic N : ℝ))) ≤
        (12 / (W.card : ℝ)) * syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            (Real.log 30000 * modularSliceDensity s a w +
              orliczPsi (modularSliceDensity s a w))) := by
      intro a _
      let g_val : ZMod (3 ^ s) → ℝ := fun w =>
        Real.log 30000 * modularSliceDensity s a w + orliczPsi (modularSliceDensity s a w)
      have hg_val_nn : ∀ w : ZMod (3 ^ s), 0 ≤ g_val w := by
        intro w; dsimp [g_val]
        have hf_w : 0 ≤ modularSliceDensity s a w := by
          unfold modularSliceDensity; dsimp
          split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (by positivity) (boundedJointLaw_nonneg s (3 * s + 1) a w))
              (Finset.sum_nonneg fun u _ => boundedJointLaw_nonneg s (3 * s + 1) a u)
        have hpsi_w : 0 ≤ orliczPsi (modularSliceDensity s a w) := by
          simpa [orliczPsi] using t22OrlBr_psi_mono le_rfl hf_w
        exact add_nonneg (mul_nonneg hlog30k_nn hf_w) hpsi_w
      have hfilt_eq :
          ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * (harmonic N : ℝ)) =
            (4 / (W.card : ℝ)) * syrSliceQ s F p a *
              ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
                g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) := by
        have hterm : ∀ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * g_val (y : ZMod (3 ^ s))) / ((y : ℝ) * (harmonic N : ℝ)) =
              if inHarmonicBin K s a y then
                (4 / (W.card : ℝ)) * syrSliceQ s F p a * (g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)))
              else 0 := by
          intro y _; unfold driftWeight
          split_ifs with hbin
          · rw [show 2 ^ (K + 1) - 1 = N from rfl, show preExhaustionWindow K = W from rfl]
            dsimp only [F, p]; field_simp [hLN_pos.ne', hW_pos.ne']
          · simp
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [hfilt_eq]
      have hpart_w : (Finset.Icc 1 N).filter (inHarmonicBin K s a) =
          Finset.univ.biUnion fun w : ZMod (3 ^ s) =>
            (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
      have hdisj_w : ((Finset.univ : Finset (ZMod (3 ^ s))) : Set (ZMod (3 ^ s))).PairwiseDisjoint
          (fun w => (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w)) := by
        intro u _ v _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro y hu hv; exact hne ((Finset.mem_filter.mp hu).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
      have hw_sum : ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
            g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) ≤
          (3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w := by
        rw [hpart_w, Finset.sum_biUnion hdisj_w, Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have hconst : ∑ y ∈ (Finset.Icc 1 N).filter
              (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
              g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) =
            g_val w * ∑ y ∈ (Finset.Icc 1 N).filter
              (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w), (1 / (y : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2.2]
        rw [hconst, mul_comm (3 / (3 : ℝ) ^ s) (g_val w)]
        exact mul_le_mul_of_nonneg_left (t22OrlBr_mod_three_pow_harmonic_le K s a N w) (hg_val_nn w)
      have hq_nn : 0 ≤ syrSliceQ s F p a :=
        Finset.sum_nonneg fun u _ => boundedJointLaw_nonneg s (3 * s + 1) a u
      calc (4 / (W.card : ℝ)) * syrSliceQ s F p a *
            ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a),
              g_val (y : ZMod (3 ^ s)) * (1 / (y : ℝ))
          ≤ (4 / (W.card : ℝ)) * syrSliceQ s F p a *
              ((3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) :=
            mul_le_mul_of_nonneg_left hw_sum (by positivity)
        _ = (12 / (W.card : ℝ)) * syrSliceQ s F p a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_val w) := by ring
    calc ∑ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * (harmonic N : ℝ))
        ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F p a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
              (Real.log 30000 * modularSliceDensity s a w +
                orliczPsi (modularSliceDensity s a w))) := Finset.sum_le_sum ha_bound
      _ = (12 / (W.card : ℝ)) *
            (Real.log 30000 * (∑ a ∈ F, syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w)) +
              (∑ a ∈ F, syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), orliczPsi (modularSliceDensity s a w)))) := by
          trans (12 / (W.card : ℝ)) * ∑ a ∈ F,
            (Real.log 30000 * (syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w)) +
              syrSliceQ s F p a *
                ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), orliczPsi (modularSliceDensity s a w)))
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (12 / (W.card : ℝ)) * (Real.log 30000 * 1 + C_Orlicz) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ hlog30k_nn
            have hmass_term : ∀ a ∈ F,
                syrSliceQ s F p a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w) ≤
                  syrSliceQ s F p a := by
              intro a _
              by_cases hq0 : syrSliceQ s F p a = 0
              · simp [hq0]
              · have h1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w = 1 := by
                  have hw_eq : ∀ w : ZMod (3 ^ s), modularSliceDensity s a w =
                      (3 : ℝ) ^ s * p a w / syrSliceQ s F p a := by
                    intro w; unfold modularSliceDensity
                    change (if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a) = _
                    simp only [hq0, ↓reduceIte]
                  rw [Finset.sum_congr rfl fun w _ => hw_eq w, ← Finset.sum_div, ← Finset.mul_sum]
                  change (1 / (3 : ℝ) ^ s) * ((3 : ℝ) ^ s * syrSliceQ s F p a / syrSliceQ s F p a) = 1
                  field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
                rw [h1, mul_one]
            exact (Finset.sum_le_sum hmass_term).trans
              (syrSliceQ_boundedJointLaw_mass_le_one hFM1)
          · exact hC_orl s hs1
      _ = (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) := by ring
  calc ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y *
              (Real.log 30000 * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                orliczPsi (modularSliceDensity s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * (harmonic N : ℝ))
      ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz) :=
        Finset.sum_le_sum hs_bound
    _ = (W.card : ℝ) * ((12 / (W.card : ℝ)) * (Real.log 30000 + C_Orlicz)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_Green := by dsimp [C_Green]; field_simp [hW_pos.ne']

theorem syrGreenUITail_le_orlicz_div_log (K N : ℕ) (A W : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    syrGreenUITail K N A W M ≤ syrGreenOrliczMoment K N A W / Real.log (1 + M) := by
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  by_cases hN : 1 ≤ N
  · have hLN_pos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
        Real.log (1 + M) * (syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ))) ≤
          orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ)) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      have hg_pos : 0 < syrGreenRN K N A W y := lt_trans hM hy.2
      have hlog_le : Real.log (1 + M) ≤ Real.log (1 + syrGreenRN K N A W y) :=
        Real.log_le_log (by linarith) (by linarith [hy.2])
      unfold orliczPsi
      calc Real.log (1 + M) * (syrGreenRN K N A W y / ((y : ℝ) * (harmonic N : ℝ)))
          = (syrGreenRN K N A W y * Real.log (1 + M)) / ((y : ℝ) * (harmonic N : ℝ)) := by ring
        _ ≤ (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) /
              ((y : ℝ) * (harmonic N : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hg_pos.le)
              (mul_pos hy_pos hLN_pos).le
    have hsum_filt :
        Real.log (1 + M) * syrGreenUITail K N A W M ≤
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
            orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ)) := by
      unfold syrGreenUITail; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hsub :
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
          orliczPsi (syrGreenRN K N A W y) / ((y : ℝ) * (harmonic N : ℝ)) ≤
          syrGreenOrliczMoment K N A W := by
      unfold syrGreenOrliczMoment
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
      have hg_nn := syrGreenRN_nonneg K N A W y
      have hpsi_nn : 0 ≤ orliczPsi (syrGreenRN K N A W y) := by
        unfold orliczPsi; exact mul_nonneg hg_nn (Real.log_nonneg (by linarith))
      exact div_nonneg hpsi_nn (by positivity)
    exact (le_div_iff₀ hlogM_pos).mpr (by rw [mul_comm]; exact hsum_filt.trans hsub)
  · have hN0 : N = 0 := by omega
    subst hN0; unfold syrGreenUITail syrGreenOrliczMoment; simp

/-- **Unconditional Uniform Integrability of Pre-Exhaustion Green Densities.** -/
theorem unconditional_green_uniform_integrability :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ K₁ : ℕ, ∀ K ≥ K₁,
      syrGreenUITail K (2 ^ (K + 1) - 1) (preExhaustionGoodSeeds K) (preExhaustionWindow K) M ≤ ε := by
  obtain ⟨C, hC, hOrl⟩ := unconditional_green_orlicz_shell_bound
  intro ε hε
  set M := Real.exp ((C + 1) / ε)
  have hM_pos : 0 < M := Real.exp_pos _
  refine ⟨M, hM_pos, 2000, fun K hK => ?_⟩
  have hlog_ge : (C + 1) / ε ≤ Real.log (1 + M) := by
    have hle := Real.log_le_log hM_pos (by linarith : M ≤ 1 + M)
    rwa [Real.log_exp] at hle
  have hlog_pos : 0 < Real.log (1 + M) := lt_of_lt_of_le (by positivity) hlog_ge
  have htail := syrGreenUITail_le_orlicz_div_log K (2 ^ (K + 1) - 1)
    (preExhaustionGoodSeeds K) (preExhaustionWindow K) hM_pos
  have horl_K := hOrl K hK
  have hdiv_le : C / Real.log (1 + M) ≤ ε := by
    rw [div_le_iff₀ hlog_pos]
    have hmul : C + 1 ≤ Real.log (1 + M) * ε := (div_le_iff₀ hε).mp hlog_ge
    linarith
  exact htail.trans ((div_le_div_of_nonneg_right horl_K hlog_pos.le).trans hdiv_le)

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | PreExhaustionOrliczBridge.lean | Approved | 2026-12-07 -/
