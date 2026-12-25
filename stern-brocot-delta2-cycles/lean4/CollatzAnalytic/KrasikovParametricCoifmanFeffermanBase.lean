/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core

/-!
# Parametric Pure-`Finset` Ultrametric Coifman-Fefferman Base (`#671` Base 2, Sub-Track `S1-B2`)

Pure-`Finset` unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats`; zero `#613`/`#614`/`#689` legacy hubs; zero `MeasureTheory`;
`collatz_conjecture_closed = false`) base module for `#671` Sub-Track `S1-B2`:

Parametric all-odd-prime `p ≥ 3`, all-`α > 0`, all-`q > 1` (conjugate `q' = q / (q - 1)`)
pure-`Finset` ultrametric Coifman-Fefferman engine under Tree-Doubling `[c_lo, c_hi]`
(`0 < c_lo < 1`) and uniform `RH_q`, with **sharp** Hölder decay
`cfAlphaSharp q C_RH = 2^(-q') * C_RH^(-1/(q-1))` and exact layer-cake exponent
`q₀ < -log(1 - α₀) / log(2 / c_lo)`.
-/

namespace CollatzAnalytic.KrasikovParametricCoifmanFeffermanBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-! ## 2. Sub-Track `S1-B2`: Parametric Pure-`Finset` Ultrametric Coifman-Fefferman -/

/-- Exact sharp Hölder decay constant `α₀^sharp(q, C_RH) = 2^(-q/(q-1)) * C_RH^(-1/(q-1))`. -/
def cfAlphaSharp (q C_RH : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(q / (q - 1))) * C_RH ^ (-(1 / (q - 1)))

lemma cfAlphaSharp_specialisations (C_RH : ℝ) (hC : 0 < C_RH) :
    cfAlphaSharp (3 / 2) C_RH = 1 / (8 * C_RH ^ 2) ∧
    cfAlphaSharp 2 C_RH = 1 / (4 * C_RH) ∧
    cfAlphaSharp (3 / 2) C_RH = C_RH * (2 * C_RH) ^ (-(3 : ℝ)) := by
  have h1 : cfAlphaSharp (3 / 2) C_RH = 1 / (8 * C_RH ^ 2) := by
    unfold cfAlphaSharp
    rw [show (3 / 2 : ℝ) / (3 / 2 - 1) = (3 : ℕ) by norm_num,
        show (1 : ℝ) / (3 / 2 - 1) = (2 : ℕ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_neg hC.le, Real.rpow_natCast, Real.rpow_natCast]
    field_simp [hC.ne']; norm_num
  have h2 : cfAlphaSharp 2 C_RH = 1 / (4 * C_RH) := by
    unfold cfAlphaSharp
    rw [show (2 : ℝ) / (2 - 1) = (2 : ℕ) by norm_num,
        show (1 : ℝ) / (2 - 1) = 1 by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_neg hC.le, Real.rpow_natCast, Real.rpow_one]
    field_simp [hC.ne']; norm_num
  exact ⟨h1, h2, by rw [h1, Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]; field_simp [hC.ne']; ring⟩

lemma cfAlphaSharp_bounds {q C_RH : ℝ} (hq : 1 < q) (hC : 1 ≤ C_RH) :
    0 < cfAlphaSharp q C_RH ∧ cfAlphaSharp q C_RH < 1 := by
  have hqm : 0 < q - 1 := sub_pos.mpr hq
  have h1_pos : 0 < (2 : ℝ) ^ (-(q / (q - 1))) := Real.rpow_pos_of_pos (by norm_num) _
  have h2_pos : 0 < C_RH ^ (-(1 / (q - 1))) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : (2 : ℝ) ^ (-(q / (q - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (div_pos (by linarith) hqm))
  have h2 : C_RH ^ (-(1 / (q - 1))) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hC (div_pos one_pos hqm).le)
  exact ⟨mul_pos h1_pos h2_pos, by unfold cfAlphaSharp; nlinarith⟩

/-- Parametric stopping set `E(j, v, t) = {r ∈ B_j(v) | ∃ m ∈ [j, M], h_m(r % p^{1+m}) ≤ t}`. -/
def stopSetModP (p : ℕ) (c : ℤ) (α : ℝ) (M j v : ℕ) (t : ℝ) : Finset ℕ :=
  (padicBallModP p M j v).filter
    (fun r => ∃ m : ℕ, j ≤ m ∧ m ≤ M ∧ statSyracuseDensity p c α m (r % p ^ (1 + m)) ≤ t)

private lemma stopSetModP_biUnion_eq {p M j v : ℕ} {c : ℤ} {α T s : ℝ}
    (hp : p.Prime) (hjM : j < M) (hv : v ∈ coprimeModP p (1 + M))
    (hs : s ≤ T) (hgt : T < statSyracuseDensity p c α j (v % p ^ (1 + j))) :
    let kids := (Finset.range p).image (fun i => v % p ^ (1 + j) + i * p ^ (1 + j))
    stopSetModP p c α M j v s = kids.biUnion (fun w => stopSetModP p c α M (j + 1) w s) := by
  intro kids; obtain ⟨hkids, _, hunion⟩ := padicBallModP_split_children hp hjM hv
  ext r; simp only [stopSetModP, Finset.mem_filter, Finset.mem_biUnion, mem_padicBallModP_iff]
  constructor
  · rintro ⟨hrb, m, hjm, hmM, hsm⟩
    have hne : m ≠ j := by rintro rfl; rw [hrb.2] at hsm; linarith
    rcases Finset.mem_biUnion.mp (hunion ▸ mem_padicBallModP_iff.mpr hrb) with ⟨w, hw, hrw⟩
    exact ⟨w, hw, mem_padicBallModP_iff.mp hrw, m, by omega, hmM, hsm⟩
  · rintro ⟨w, hw, hrw, m, hjm, hmM, hsm⟩
    exact ⟨⟨hrw.1, by rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + j ≤ 1 + (j + 1))), hrw.2,
      Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow p (by omega : 1 + j ≤ 1 + (j + 1))), (hkids w hw).2]⟩,
      m, by omega, hmM, hsm⟩

private lemma martingale_stopSetModP_sum_le {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) {M : ℕ} (t : ℝ) :
    ∀ d j v : ℕ, j + d = M → v ∈ coprimeModP p (1 + M) →
      ∑ r ∈ padicBallModP p M j v, statSyracuseDensity p c α M r ≤
        t * ((stopSetModP p c α M j v t).card : ℝ) +
          ∑ r ∈ padicBallModP p M j v \ stopSetModP p c α M j v t, statSyracuseDensity p c α M r := by
  intro d; induction d with
  | zero =>
      intro j v hj hv
      have hjM : j = M := by omega
      rw [hjM]
      have hsing := padicBallModP_self_singleton hv; rw [hsing, Finset.sum_singleton]
      by_cases hle : statSyracuseDensity p c α M v ≤ t
      · rw [show stopSetModP p c α M M v t = {v} by
          unfold stopSetModP; rw [hsing]; ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨(·.1), fun h => by
            subst h; exact ⟨rfl, M, le_rfl, le_rfl, by rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hv).1]⟩⟩,
          Finset.card_singleton, Nat.cast_one, mul_one, Finset.sdiff_self, Finset.sum_empty, add_zero]; exact hle
      · rw [show stopSetModP p c α M M v t = ∅ by
          unfold stopSetModP; rw [hsing]; ext r; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, m, h1, h2, hm⟩; have hmM : m = M := by omega
          rw [hmM, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hv).1] at hm; exact hle hm,
          Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, Finset.sdiff_empty, Finset.sum_singleton]
  | succ d ih =>
      intro j v hj hv; by_cases hle : statSyracuseDensity p c α j (v % p ^ (1 + j)) ≤ t
      · rw [show stopSetModP p c α M j v t = padicBallModP p M j v by
          ext r; simp only [stopSetModP, Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hr => ⟨j, le_rfl, by omega, by rwa [(mem_padicBallModP_iff.mp hr).2]⟩,
          Finset.sdiff_self, Finset.sum_empty, add_zero]
        have hcp : (0 : ℝ) < ((padicBallModP p M j v).card : ℝ) := by
          exact_mod_cast (padicBallModP_nonempty hp (by omega) hv).card_pos
        rw [(div_eq_iff hcp.ne').mp (statSyracuseDensity_ballMean_eq hp hp_odd hc hα M j v (by omega) hv)]; nlinarith
      · obtain ⟨hkids, hdisj, hunion⟩ := padicBallModP_split_children hp (by omega : j < M) hv
        set kids := (Finset.range p).image (fun i => v % p ^ (1 + j) + i * p ^ (1 + j))
        have hsu := stopSetModP_biUnion_eq hp (by omega : j < M) hv le_rfl (lt_of_not_ge hle)
        have hdisj_st : Set.PairwiseDisjoint (kids : Set ℕ) (fun w => stopSetModP p c α M (j + 1) w t) :=
          fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsdu : padicBallModP p M j v \ stopSetModP p c α M j v t =
            kids.biUnion (fun w => padicBallModP p M (j + 1) w \ stopSetModP p c α M (j + 1) w t) := by
          rw [hunion, hsu]; ext r; simp only [Finset.mem_sdiff, Finset.mem_biUnion]; constructor
          · rintro ⟨⟨w, hw, hrw⟩, hn⟩; exact ⟨w, hw, hrw, fun hs => hn ⟨w, hw, hs⟩⟩
          · rintro ⟨w, hw, hrw, hn⟩; exact ⟨⟨w, hw, hrw⟩, fun ⟨w', hw', hs'⟩ => by
              by_cases heq : w = w'
              · subst heq; exact hn hs'
              · exact Finset.disjoint_left.mp (hdisj hw hw' heq) hrw (Finset.filter_subset _ _ hs')⟩
        rw [hunion, hsu, Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj_st, Nat.cast_sum, Finset.mul_sum,
            show kids.biUnion (fun w => padicBallModP p M (j + 1) w) \
                kids.biUnion (fun w => stopSetModP p c α M (j + 1) w t) =
              kids.biUnion (fun w => padicBallModP p M (j + 1) w \ stopSetModP p c α M (j + 1) w t) by
              rw [← hunion, ← hsu]; exact hsdu,
            Finset.sum_biUnion (fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset),
            ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w hw => ih (j + 1) w (by omega) (hkids w hw).1

private lemma one_step_cf_decay_param {p : ℕ} {c : ℤ} {α q C_RH : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hq : 1 < q) (hCRH1 : 1 ≤ C_RH)
    (hpos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hRH : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ q) ≤
        C_RH * (statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ q)
    {M j v : ℕ} {t : ℝ} (hjM : j ≤ M) (hv : v ∈ coprimeModP p (1 + M))
    (hgt : 2 * t < statSyracuseDensity p c α j (v % p ^ (1 + j))) :
    ((stopSetModP p c α M j v t).card : ℝ) ≤ (1 - cfAlphaSharp q C_RH) * ((padicBallModP p M j v).card : ℝ) := by
  set B := padicBallModP p M j v; set E := stopSetModP p c α M j v t; set G := B \ E
  set lam := statSyracuseDensity p c α j (v % p ^ (1 + j))
  have hlam_pos : 0 < lam := hpos j _ (mod_pow_mem_coprimeModP hp (by omega) hv)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (padicBallModP_nonempty hp hjM hv).card_pos
  have hms := martingale_stopSetModP_sum_le hp hp_odd hc hα t (M - j) j v (by omega) hv
  rw [(div_eq_iff hB_pos.ne').mp (statSyracuseDensity_ballMean_eq hp hp_odd hc hα M j v hjM hv)] at hms
  have hE_le : (E.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hG_sum : (lam / 2) * (B.card : ℝ) ≤ ∑ r ∈ G, statSyracuseDensity p c α M r := by nlinarith
  set q' : ℝ := q / (q - 1)
  have hconj : Real.HolderConjugate q q' :=
    Real.holderConjugate_iff.mpr ⟨hq, by dsimp [q']; field_simp [(sub_pos.mpr hq).ne']; ring⟩
  have hhol := Real.inner_le_Lp_mul_Lq B (statSyracuseDensity p c α M)
    (fun r => if r ∈ G then (1 : ℝ) else 0) hconj
  have hsG : ∑ r ∈ B, statSyracuseDensity p c α M r * (if r ∈ G then (1 : ℝ) else 0) =
      ∑ r ∈ G, statSyracuseDensity p c α M r := by
    rw [show (∑ r ∈ B, statSyracuseDensity p c α M r * (if r ∈ G then (1 : ℝ) else 0)) =
        ∑ r ∈ B, if r ∈ G then statSyracuseDensity p c α M r else 0 from
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
  have hsGq' : ∑ r ∈ B, |(if r ∈ G then (1 : ℝ) else 0)| ^ q' = (G.card : ℝ) := by
    rw [show (∑ r ∈ B, |(if r ∈ G then (1 : ℝ) else 0)| ^ q') =
        ∑ r ∈ B, if r ∈ G then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [Real.zero_rpow hconj.symm.pos.ne'],
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsG, hsGq'] at hhol
  have hsumH : ∑ r ∈ B, |statSyracuseDensity p c α M r| ^ q ≤ C_RH * lam ^ q * (B.card : ℝ) := by
    rw [Finset.sum_congr rfl fun r hr => by rw [abs_of_nonneg (hpos M r (mem_padicBallModP_iff.mp hr).1).le]]
    exact (div_le_iff₀ hB_pos).mp (hRH hjM hv)
  have h1_nn : 0 ≤ ∑ r ∈ B, |statSyracuseDensity p c α M r| ^ q := Finset.sum_nonneg fun _ _ => by positivity
  have hq'_pos : 0 < q' := hconj.symm.pos
  have hpow := Real.rpow_le_rpow (by positivity) (hG_sum.trans hhol) hq'_pos.le
  rw [Real.mul_rpow (by positivity) hB_pos.le,
      Real.mul_rpow (Real.rpow_nonneg h1_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul h1_nn, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hq'_pos.ne', Real.rpow_one,
      show 1 / q * q' = 1 / (q - 1) by dsimp [q']; field_simp [(by linarith : q ≠ 0), (sub_pos.mpr hq).ne']] at hpow
  have hbound : (∑ r ∈ B, |statSyracuseDensity p c α M r| ^ q) ^ (1 / (q - 1)) ≤
      C_RH ^ (1 / (q - 1)) * lam ^ q' * (B.card : ℝ) ^ (1 / (q - 1)) := by
    have h := Real.rpow_le_rpow h1_nn hsumH (by positivity : 0 ≤ 1 / (q - 1))
    rwa [Real.mul_rpow (by positivity) hB_pos.le,
         Real.mul_rpow (by linarith) (Real.rpow_nonneg hlam_pos.le _),
         ← Real.rpow_mul hlam_pos.le, show q * (1 / (q - 1)) = q' by dsimp [q']; ring] at h
  have hcomb := hpow.trans (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))
  have hsplit_B : (B.card : ℝ) ^ q' = (B.card : ℝ) ^ (1 / (q - 1)) * (B.card : ℝ) := by
    have h := (Real.rpow_add hB_pos (1 / (q - 1)) 1).symm
    rw [Real.rpow_one, show 1 / (q - 1) + 1 = q' by dsimp [q']; field_simp [(sub_pos.mpr hq).ne']; ring] at h
    exact h.symm
  have hdiv_lam : (lam / 2) ^ q' = lam ^ q' * (2 : ℝ) ^ (-q') := by
    rw [Real.div_rpow hlam_pos.le (by norm_num), div_eq_mul_inv, Real.rpow_neg (by norm_num)]
  rw [hsplit_B, hdiv_lam] at hcomb
  have hG_cancel : (2 : ℝ) ^ (-q') * (B.card : ℝ) ≤ C_RH ^ (1 / (q - 1)) * (G.card : ℝ) :=
    le_of_mul_le_mul_left (by linarith [hcomb]) (by positivity : 0 < lam ^ q' * (B.card : ℝ) ^ (1 / (q - 1)))
  have hG_lb : cfAlphaSharp q C_RH * (B.card : ℝ) ≤ (G.card : ℝ) := by
    have hCr_pos : 0 < C_RH ^ (1 / (q - 1)) := Real.rpow_pos_of_pos (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left hG_cancel (inv_nonneg.mpr hCr_pos.le)
    rw [show (C_RH ^ (1 / (q - 1)))⁻¹ * (C_RH ^ (1 / (q - 1)) * (G.card : ℝ)) = (G.card : ℝ) by
        rw [← mul_assoc, inv_mul_cancel₀ hCr_pos.ne', one_mul]] at hmul
    exact (by
      unfold cfAlphaSharp
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by linarith : 0 ≤ C_RH)]
      ring :
      cfAlphaSharp q C_RH * (B.card : ℝ) = (C_RH ^ (1 / (q - 1)))⁻¹ * ((2 : ℝ) ^ (-q') * (B.card : ℝ))).le.trans hmul
  have hsplit : (G.card : ℝ) + (E.card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B)
  linarith

private lemma stopSetModP_decay_step_param {p : ℕ} {c : ℤ} {α q c_lo C_RH : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hq : 1 < q) (hc_lo : 0 < c_lo) (hc_lo_lt1 : c_lo < 1) (hCRH1 : 1 ≤ C_RH)
    (hpos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hTD : ∀ m : ℕ, ∀ r ∈ coprimeModP p (1 + m + 1),
      c_lo * statSyracuseDensity p c α m (r % p ^ (1 + m)) ≤ statSyracuseDensity p c α (m + 1) r)
    (hRH : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ q) ≤
        C_RH * (statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ q)
    {M : ℕ} {T : ℝ} (hT : 0 < T) :
    ∀ d j v : ℕ, j + d = M → v ∈ coprimeModP p (1 + M) →
      c_lo * T < statSyracuseDensity p c α j (v % p ^ (1 + j)) →
      ((stopSetModP p c α M j v (c_lo / 2 * T)).card : ℝ) ≤
        (1 - cfAlphaSharp q C_RH) * ((stopSetModP p c α M j v T).card : ℝ) := by
  have hα_bd := cfAlphaSharp_bounds hq hCRH1
  intro d; induction d with
  | zero =>
      intro j v hj hv hgt
      have hjM : j = M := by omega
      rw [hjM] at hgt ⊢
      have hst : stopSetModP p c α M M v (c_lo / 2 * T) = ∅ := by
        ext r; simp only [stopSetModP, Finset.mem_filter, mem_padicBallModP_iff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, heq⟩, m, h1, h2, hsm⟩
        have hmM : m = M := by omega
        rw [hmM, heq] at hsm; nlinarith [hc_lo, hT]
      rw [hst, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith [hα_bd.2]) (Nat.cast_nonneg _)
  | succ d ih =>
      intro j v hj hv hgt; by_cases hle : statSyracuseDensity p c α j (v % p ^ (1 + j)) ≤ T
      · rw [show stopSetModP p c α M j v T = padicBallModP p M j v by
          ext r; simp only [stopSetModP, Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hr => ⟨j, le_rfl, by omega, by rwa [(mem_padicBallModP_iff.mp hr).2]⟩]
        exact one_step_cf_decay_param hp hp_odd hc hα hq hCRH1 hpos hRH (by omega) hv (by nlinarith)
      · obtain ⟨hkids, hdisj, _⟩ := padicBallModP_split_children hp (by omega : j < M) hv
        set kids := (Finset.range p).image (fun i => v % p ^ (1 + j) + i * p ^ (1 + j))
        have hd_s : ∀ s : ℝ, Set.PairwiseDisjoint (kids : Set ℕ) (fun w => stopSetModP p c α M (j + 1) w s) :=
          fun _ _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [stopSetModP_biUnion_eq hp (by omega) hv (by nlinarith [hc_lo_lt1, hT]) (lt_of_not_ge hle),
            stopSetModP_biUnion_eq hp (by omega) hv le_rfl (lt_of_not_ge hle),
            Finset.card_biUnion (hd_s _), Finset.card_biUnion (hd_s _),
            Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ih (j + 1) w (by omega) (hkids w hw).1 ?_
        have htd := hTD j (w % p ^ (1 + (j + 1))) (mod_pow_mem_coprimeModP hp (by omega) (hkids w hw).1)
        rw [Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow p (by omega : 1 + j ≤ 1 + (j + 1))), (hkids w hw).2] at htd
        have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hle) hc_lo
        linarith

private lemma cf_layer_cake_neg_moment_param {p : ℕ} {c : ℤ} {α c_lo α₀ q₀ : ℝ}
    {M k r₀ : ℕ} (hp : p.Prime) (hc_lo : 0 < c_lo) (hc_lo_lt1 : c_lo < 1)
    (hpos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hkM : k ≤ M) (hr₀ : r₀ ∈ coprimeModP p (1 + M))
    (hα₀_lt1 : α₀ < 1) (hq₀_pos : 0 < q₀) (hρ_lt1 : (2 / c_lo) ^ q₀ * (1 - α₀) < 1)
    (hstop : ∀ n : ℕ, ((stopSetModP p c α M k r₀ ((c_lo / 2) ^ n *
        statSyracuseDensity p c α k (r₀ % p ^ (1 + k)))).card : ℝ) ≤
      (1 - α₀) ^ n * ((padicBallModP p M k r₀).card : ℝ)) :
    ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r /
      statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ (-q₀)) ≤
      1 + (2 / c_lo) ^ q₀ / (1 - (2 / c_lo) ^ q₀ * (1 - α₀)) := by
  set B := padicBallModP p M k r₀; set lam := statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
  set step : ℝ := c_lo / 2; set invS : ℝ := 2 / c_lo; set ρ : ℝ := invS ^ q₀ * (1 - α₀)
  have hstep_pos : 0 < step := by positivity
  have hinvS_gt1 : 1 < invS := by dsimp [invS]; rw [one_lt_div hc_lo]; linarith
  have hlogS : 0 < Real.log invS := Real.log_pos hinvS_gt1
  have hlog_step : Real.log step = -Real.log invS := by
    rw [show step = invS⁻¹ by dsimp [step, invS]; field_simp [hc_lo.ne'], Real.log_inv]
  have hlam_pos : 0 < lam := hpos k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
  have hB_ne := padicBallModP_nonempty hp hkM hr₀
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  let xmin := B.inf' hB_ne (fun r => statSyracuseDensity p c α M r / lam)
  have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff hB_ne).mpr fun r hr =>
    div_pos (hpos M r (mem_padicBallModP_iff.mp hr).1) hlam_pos
  set N := Nat.ceil (max 0 (-Real.log xmin / Real.log invS)) + 1
  have hxmin_gt : step ^ N < xmin := (Real.log_lt_log_iff (pow_pos hstep_pos N) hxmin_pos).mp (by
    rw [Real.log_pow, hlog_step]
    have h2 : -Real.log xmin / Real.log invS < (N : ℝ) :=
      (le_max_right 0 _).trans_lt ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
    nlinarith [(div_lt_iff₀ hlogS).mp h2])
  have hpt : ∀ r ∈ B, (statSyracuseDensity p c α M r / lam) ^ (-q₀) ≤ 1 + ∑ n ∈ Finset.range N,
      if r ∈ stopSetModP p c α M k r₀ (step ^ n * lam) then invS ^ ((n + 1 : ℕ) * q₀) else 0 := fun r hr => by
    set x := statSyracuseDensity p c α M r / lam
    have hx_pos : 0 < x := div_pos (hpos M r (mem_padicBallModP_iff.mp hr).1) hlam_pos
    have hsnn : 0 ≤ ∑ n ∈ Finset.range N,
        if r ∈ stopSetModP p c α M k r₀ (step ^ n * lam) then invS ^ ((n + 1 : ℕ) * q₀) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    by_cases hx1 : 1 ≤ x
    · linarith [show x ^ (-q₀) ≤ 1 by rw [Real.rpow_neg hx_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx1 hq₀_pos.le)]
    · push Not at hx1; set n := Nat.floor (-Real.log x / Real.log invS)
      have hfl_nn : 0 ≤ -Real.log x / Real.log invS := div_nonneg (neg_nonneg.mpr (Real.log_neg hx_pos hx1).le) hlogS.le
      have hn_lt : n < N := by
        have h := Real.log_lt_log (pow_pos hstep_pos N) (hxmin_gt.trans_le (Finset.inf'_le _ hr))
        rw [Real.log_pow, hlog_step] at h
        exact Nat.cast_lt.mp ((Nat.floor_le hfl_nn).trans_lt ((div_lt_iff₀ hlogS).mpr (by nlinarith)))
      have hx_le : x ≤ step ^ n := (Real.log_le_log_iff hx_pos (pow_pos hstep_pos n)).mp (by
        rw [Real.log_pow, hlog_step]; nlinarith [(le_div_iff₀ hlogS).mp (Nat.floor_le hfl_nn)])
      have hx_ge : step ^ (n + 1) < x := (Real.log_lt_log_iff (pow_pos hstep_pos (n + 1)) hx_pos).mp (by
        rw [Real.log_pow, hlog_step]; push_cast
        nlinarith [(div_lt_iff₀ hlogS).mp (Nat.lt_floor_add_one (-Real.log x / Real.log invS))])
      have hmem : r ∈ stopSetModP p c α M k r₀ (step ^ n * lam) := Finset.mem_filter.mpr ⟨hr, M, hkM, le_rfl, by
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (mem_padicBallModP_iff.mp hr).1).1]
        exact (div_le_iff₀ hlam_pos).mp hx_le⟩
      have hsg := Finset.single_le_sum (s := Finset.range N) (f := fun m =>
        if r ∈ stopSetModP p c α M k r₀ (step ^ m * lam) then invS ^ ((m + 1 : ℕ) * q₀) else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hn_lt)
      rw [ite_eq_left hmem] at hsg
      have htm : x ^ (-q₀) ≤ invS ^ ((n + 1 : ℕ) * q₀) :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos hstep_pos (n + 1)) hx_ge.le (by linarith)).trans_eq (by
          rw [← Real.rpow_natCast step (n + 1), ← Real.rpow_mul hstep_pos.le,
              show step = invS⁻¹ by dsimp [step, invS]; field_simp [hc_lo.ne'],
              Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]; congr 1; ring)
      linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm] at hsum_le
  have htc : ∀ n ∈ Finset.range N, (∑ r ∈ B, if r ∈ stopSetModP p c α M k r₀ (step ^ n * lam)
      then invS ^ ((n + 1 : ℕ) * q₀) else 0) ≤ invS ^ q₀ * ρ ^ n * (B.card : ℝ) := fun n _ => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (show stopSetModP p c α M k r₀ (step ^ n * lam) ⊆ B from
      Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hstop n) (by positivity)).trans_eq ?_
    dsimp [ρ]; rw [mul_pow, show ((n + 1 : ℕ) : ℝ) * q₀ = q₀ + (n : ℝ) * q₀ by push_cast; ring,
      Real.rpow_add (by linarith : 0 < invS), show (n : ℝ) * q₀ = q₀ * (n : ℕ) by ring,
      Real.rpow_mul (by linarith : 0 ≤ invS), Real.rpow_natCast]; ring
  have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hgs : ∑ n ∈ Finset.range N, ρ ^ n ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ_lt1.ne, show ρ ^ N - 1 = -(1 - ρ ^ N) by ring, show ρ - 1 = -(1 - ρ) by ring,
        neg_div_neg_eq, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn N]) (by linarith)
  unfold ballMeanModP; rw [div_le_iff₀ hB_pos]
  calc _ ≤ (B.card : ℝ) + invS ^ q₀ * (∑ n ∈ Finset.range N, ρ ^ n) * (B.card : ℝ) :=
          hsum_le.trans (add_le_add le_rfl ((Finset.sum_le_sum htc).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])))
    _ ≤ (B.card : ℝ) + invS ^ q₀ * (1 - ρ)⁻¹ * (B.card : ℝ) := by gcongr
    _ = (1 + invS ^ q₀ / (1 - ρ)) * (B.card : ℝ) := by ring

private lemma cf_global_neg_of_ball_param {p : ℕ} {c : ℤ} {α c_seed q₀ M_neg : ℝ}
    (hp : p.Prime) (hc_seed : 0 < c_seed) (hq₀ : 0 < q₀) (_hMn : 0 < M_neg)
    (hpos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hseed : ∀ u ∈ coprimeModP p 1, c_seed ≤ statSyracuseDensity p c α 0 u)
    (hnb : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r /
        statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ (-q₀)) ≤ M_neg)
    (M : ℕ) :
    ((coprimeModP p (1 + M)).card : ℝ)⁻¹ *
      ∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ (-q₀) ≤
        c_seed ^ (-q₀) * M_neg := by
  have hpart : coprimeModP p (1 + M) = (coprimeModP p 1).biUnion (fun u => padicBallModP p M 0 u) := by
    ext r; simp only [Finset.mem_biUnion, mem_padicBallModP_iff]
    exact ⟨fun hr => ⟨r % p, by simpa using mod_pow_mem_coprimeModP hp le_rfl hr, hr,
      by simp [pow_one]⟩, fun ⟨_, _, hr, _⟩ => hr⟩
  have hdisj : Set.PairwiseDisjoint (coprimeModP p 1 : Set ℕ) (fun u => padicBallModP p M 0 u) :=
    fun u₁ hu₁ u₂ hu₂ hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
      have hm := (mem_padicBallModP_iff.mp h1).2.symm.trans (mem_padicBallModP_iff.mp h2).2
      rw [pow_one, Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hu₁).1),
          Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hu₂).1)] at hm; exact hne hm
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
  have hsum_le : ∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ (-q₀) ≤
      c_seed ^ (-q₀) * M_neg * ((coprimeModP p (1 + M)).card : ℝ) := by
    rw [hpart, Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hum : u ∈ coprimeModP p (1 + M) := coprimeModP_mem_iff.mpr
      ⟨(coprimeModP_mem_iff.mp hu).1.trans_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 1 + M)),
       (coprimeModP_mem_iff.mp hu).2⟩
    have hu_eq : u % p ^ 1 = u := by rw [pow_one, Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hu).1)]
    have hupos : 0 < statSyracuseDensity p c α 0 (u % p ^ 1) := by rw [hu_eq]; exact hpos 0 u hu
    have hulo : c_seed ≤ statSyracuseDensity p c α 0 (u % p ^ 1) := by rw [hu_eq]; exact hseed u hu
    have hpt : ∀ r ∈ padicBallModP p M 0 u, (statSyracuseDensity p c α M r) ^ (-q₀) ≤
        c_seed ^ (-q₀) * (statSyracuseDensity p c α M r / statSyracuseDensity p c α 0 (u % p ^ 1)) ^ (-q₀) := fun r hr => by
      have hrp := hpos M r (mem_padicBallModP_iff.mp hr).1
      rw [Real.div_rpow hrp.le hupos.le, div_eq_mul_inv, ← Real.rpow_neg hupos.le, neg_neg]
      have hfac : 1 ≤ c_seed ^ (-q₀) * (statSyracuseDensity p c α 0 (u % p ^ 1)) ^ q₀ := by
        rw [Real.rpow_neg hc_seed.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hc_seed _), mul_one]
        exact Real.rpow_le_rpow hc_seed.le hulo hq₀.le
      calc (statSyracuseDensity p c α M r) ^ (-q₀)
          ≤ (c_seed ^ (-q₀) * (statSyracuseDensity p c α 0 (u % p ^ 1)) ^ q₀) *
              (statSyracuseDensity p c α M r) ^ (-q₀) := le_mul_of_one_le_left (Real.rpow_nonneg hrp.le _) hfac
        _ = c_seed ^ (-q₀) * ((statSyracuseDensity p c α M r) ^ (-q₀) *
              (statSyracuseDensity p c α 0 (u % p ^ 1)) ^ q₀) := by ring
    have hcp : (0 : ℝ) < ((padicBallModP p M 0 u).card : ℝ) := by
      exact_mod_cast (padicBallModP_nonempty hp (Nat.zero_le M) hum).card_pos
    have hstep1 : ∑ r ∈ padicBallModP p M 0 u, (statSyracuseDensity p c α M r) ^ (-q₀) ≤
        c_seed ^ (-q₀) * ∑ r ∈ padicBallModP p M 0 u,
          (statSyracuseDensity p c α M r / statSyracuseDensity p c α 0 (u % p ^ 1)) ^ (-q₀) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hstep2 : ∑ r ∈ padicBallModP p M 0 u,
        (statSyracuseDensity p c α M r / statSyracuseDensity p c α 0 (u % p ^ 1)) ^ (-q₀) ≤
        M_neg * ((padicBallModP p M 0 u).card : ℝ) :=
      (div_le_iff₀ hcp).mp (hnb (Nat.zero_le M) hum)
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans_eq (by ring))
  exact (inv_mul_le_iff₀ hcard_pos).mpr (by linarith)

/-- **S1-B2 (`parametric_ultrametric_coifman_fefferman_suite`):**
Pure-`Finset` parametric Ultrametric Coifman-Fefferman for any odd prime `p`, `p ∤ c`, `α > 0`,
`q > 1`, Tree-Doubling lower constant `c_lo ∈ (0, 1)`, and uniform `RH_q` constant `C_RH ≥ 1`,
with sharp Hölder decay `α₀ = cfAlphaSharp q C_RH` and exact layer-cake exponent
`q₀ < -log(1 - α₀) / log(2 / c_lo)`. -/
theorem parametric_ultrametric_coifman_fefferman_suite
    {p : ℕ} {c : ℤ} {α q c_lo C_RH c_seed : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hq : 1 < q) (hc_lo : 0 < c_lo) (hc_lo_lt1 : c_lo < 1)
    (hCRH1 : 1 ≤ C_RH) (hc_seed : 0 < c_seed)
    (hpos : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hseed : ∀ u ∈ coprimeModP p 1, c_seed ≤ statSyracuseDensity p c α 0 u)
    (hTD : ∀ m : ℕ, ∀ r ∈ coprimeModP p (1 + m + 1),
      c_lo * statSyracuseDensity p c α m (r % p ^ (1 + m)) ≤ statSyracuseDensity p c α (m + 1) r)
    (hRH : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ q) ≤
        C_RH * (statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ q) :
    let α₀ := cfAlphaSharp q C_RH
    let qStar := -Real.log (1 - α₀) / Real.log (2 / c_lo)
    0 < α₀ ∧ α₀ < 1 ∧ 0 < qStar ∧
    (∀ {M k r₀ : ℕ} {δ : ℝ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) → 0 < δ →
      (((padicBallModP p M k r₀).filter (fun r => statSyracuseDensity p c α M r ≤
        δ * statSyracuseDensity p c α k (r₀ % p ^ (1 + k)))).card : ℝ) ≤
        (1 - α₀)⁻¹ * δ ^ qStar * ((padicBallModP p M k r₀).card : ℝ)) ∧
    (∀ {q₀ : ℝ}, 0 < q₀ → q₀ < qStar →
      let M_neg := 1 + (2 / c_lo) ^ q₀ / (1 - (2 / c_lo) ^ q₀ * (1 - α₀))
      0 < M_neg ∧
      (∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
        ballMeanModP p M k r₀ (statSyracuseDensity p c α M) *
          (ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ (-q₀))) ^ (1 / q₀) ≤
          M_neg ^ (1 / q₀)) ∧
      (∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
        ballMeanModP p M k r₀ (fun r => |Real.log (statSyracuseDensity p c α M r) -
          Real.log (statSyracuseDensity p c α k (r₀ % p ^ (1 + k)))|) ≤ 1 + q₀⁻¹ * M_neg) ∧
      (∀ M : ℕ, ((coprimeModP p (1 + M)).card : ℝ)⁻¹ *
        ∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ (-q₀) ≤
          c_seed ^ (-q₀) * M_neg)) := by
  intro α₀ qStar; obtain ⟨hα₀_pos, hα₀_lt1⟩ := cfAlphaSharp_bounds hq hCRH1
  have h1α : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt1
  have hinvS_gt1 : 1 < 2 / c_lo := by rw [one_lt_div hc_lo]; linarith
  have hlogS : 0 < Real.log (2 / c_lo) := Real.log_pos hinvS_gt1
  have hqS : 0 < qStar := div_pos (neg_pos.mpr (Real.log_neg h1α (sub_lt_self 1 hα₀_pos))) hlogS
  have hqS_eq : qStar * Real.log (2 / c_lo) = -Real.log (1 - α₀) := div_mul_cancel₀ _ hlogS.ne'
  have hstop : ∀ {M k r₀ : ℕ} (n : ℕ), k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ((stopSetModP p c α M k r₀ ((c_lo / 2) ^ n *
        statSyracuseDensity p c α k (r₀ % p ^ (1 + k)))).card : ℝ) ≤
        (1 - α₀) ^ n * ((padicBallModP p M k r₀).card : ℝ) := by
    intro M k r₀ n hkM hr₀
    have hlam : 0 < statSyracuseDensity p c α k (r₀ % p ^ (1 + k)) :=
      hpos k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
    induction n with
    | zero => simp only [pow_zero, one_mul]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    | succ n ih =>
        set T := (c_lo / 2) ^ n * statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
        have hT_le : T ≤ statSyracuseDensity p c α k (r₀ % p ^ (1 + k)) :=
          mul_le_of_le_one_left hlam.le (pow_le_one₀ (by positivity) (by linarith : c_lo / 2 ≤ 1))
        have hst := stopSetModP_decay_step_param hp hp_odd hc hα hq hc_lo hc_lo_lt1 hCRH1 hpos hTD hRH
          (by positivity : 0 < T) (M - k) k r₀ (by omega) hr₀ (by nlinarith)
        rw [show (c_lo / 2) ^ (n + 1) * statSyracuseDensity p c α k (r₀ % p ^ (1 + k)) =
            c_lo / 2 * T by dsimp [T]; rw [pow_succ]; ring]
        exact hst.trans ((mul_le_mul_of_nonneg_left ih h1α.le).trans_eq (by rw [pow_succ']; ring))
  refine ⟨hα₀_pos, hα₀_lt1, hqS, ?_, ?_⟩
  · intro M k r₀ δ hkM hr₀ hδ; set lam := statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
    have hlam : 0 < lam := hpos k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
    have hlog_step : Real.log (c_lo / 2) = -Real.log (2 / c_lo) := by
      rw [show c_lo / 2 = (2 / c_lo)⁻¹ by field_simp [hc_lo.ne'], Real.log_inv]
    by_cases hδ1 : 1 ≤ δ
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _)
          (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ h1α).mpr (by linarith)) (Real.one_le_rpow hδ1 hqS.le)))
    · push Not at hδ1; set n := Nat.floor (-Real.log δ / Real.log (2 / c_lo))
      have hδn : δ ≤ (c_lo / 2) ^ n := (Real.log_le_log_iff hδ (pow_pos (by positivity) n)).mp (by
        rw [Real.log_pow, hlog_step]
        nlinarith [(le_div_iff₀ hlogS).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr (Real.log_neg hδ hδ1).le) hlogS.le))])
      have hsub : (padicBallModP p M k r₀).filter (fun r => statSyracuseDensity p c α M r ≤ δ * lam) ⊆
          stopSetModP p c α M k r₀ ((c_lo / 2) ^ n * lam) := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrb, hle⟩
        exact Finset.mem_filter.mpr ⟨hrb, M, hkM, le_rfl, by
          rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (mem_padicBallModP_iff.mp hrb).1).1]
          exact hle.trans (mul_le_mul_of_nonneg_right hδn hlam.le)⟩
      have hpow : (1 - α₀) ^ n ≤ (1 - α₀)⁻¹ * δ ^ qStar := by
        have h1 : (1 - α₀) ^ (n + 1) ≤ δ ^ qStar := (Real.log_le_log_iff (pow_pos h1α _) (Real.rpow_pos_of_pos hδ _)).mp (by
          rw [Real.log_pow, Real.log_rpow hδ, Nat.cast_add, Nat.cast_one,
              show qStar * Real.log δ = (-Real.log δ / Real.log (2 / c_lo)) * Real.log (1 - α₀) by
                have := congrArg (· * Real.log δ) hqS_eq; field_simp [hlogS.ne'] at this ⊢; linarith]
          have hln : Real.log (1 - α₀) < 0 := Real.log_neg h1α (by linarith)
          exact mul_le_mul_of_nonpos_right (Nat.lt_floor_add_one (-Real.log δ / Real.log (2 / c_lo))).le hln.le)
        rw [show (1 - α₀) ^ n = (1 - α₀)⁻¹ * (1 - α₀) ^ (n + 1) by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul]]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1α.le)
      exact ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hstop n hkM hr₀)).trans
        (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  · intro q₀ hq₀ hq₀_lt
    have hρ_lt1 : (2 / c_lo) ^ q₀ * (1 - α₀) < 1 := by
      have heq : (2 / c_lo) ^ qStar * (1 - α₀) = 1 := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < 2 / c_lo), mul_comm _ qStar, hqS_eq,
            Real.exp_neg, Real.exp_log h1α, inv_mul_cancel₀ h1α.ne']
      linarith [mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hinvS_gt1 hq₀_lt) h1α]
    set M_neg := 1 + (2 / c_lo) ^ q₀ / (1 - (2 / c_lo) ^ q₀ * (1 - α₀))
    have hMn : 0 < M_neg := by positivity
    have hnb : ∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
        ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r /
          statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ (-q₀)) ≤ M_neg :=
      fun hkM hr₀ => cf_layer_cake_neg_moment_param hp hc_lo hc_lo_lt1 hpos hkM hr₀ hα₀_lt1 hq₀ hρ_lt1
        (fun n => hstop n hkM hr₀)
    refine ⟨hMn, ?_, ?_, cf_global_neg_of_ball_param hp hc_seed hq₀ hMn hpos hseed hnb⟩
    · intro M k r₀ hkM hr₀; set lam := statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
      have hlam : 0 < lam := hpos k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
      rw [statSyracuseDensity_ballMean_eq hp hp_odd hc hα M k r₀ hkM hr₀]
      have hnb' := hnb hkM hr₀
      rw [show ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r / lam) ^ (-q₀)) =
          lam ^ q₀ * ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ (-q₀)) by
          unfold ballMeanModP; rw [mul_div_assoc', Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun r hr => by
            dsimp only; rw [Real.div_rpow (hpos M r (mem_padicBallModP_iff.mp hr).1).le hlam.le,
              div_eq_mul_inv, ← Real.rpow_neg hlam.le, neg_neg, mul_comm]] at hnb'
      have hnn_b : 0 ≤ ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ (-q₀)) :=
        div_nonneg (Finset.sum_nonneg fun r hr => Real.rpow_nonneg (hpos M r (mem_padicBallModP_iff.mp hr).1).le _) (Nat.cast_nonneg _)
      have hr := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hlam.le _) hnn_b) hnb' (by positivity : (0 : ℝ) ≤ 1 / q₀)
      rwa [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hnn_b, ← Real.rpow_mul hlam.le,
           mul_one_div_cancel hq₀.ne', Real.rpow_one] at hr
    · intro M k r₀ hkM hr₀; set lam := statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
      have hlam : 0 < lam := hpos k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
      have hpt : ∀ r ∈ padicBallModP p M k r₀, |Real.log (statSyracuseDensity p c α M r) - Real.log lam| ≤
          statSyracuseDensity p c α M r / lam + q₀⁻¹ * (statSyracuseDensity p c α M r / lam) ^ (-q₀) := fun r hr => by
        have hp_r := hpos M r (mem_padicBallModP_iff.mp hr).1
        set x := statSyracuseDensity p c α M r / lam; have hx : 0 < x := div_pos hp_r hlam
        rw [← Real.log_div hp_r.ne' hlam.ne']
        refine abs_le.mpr ⟨?_, by linarith [Real.log_le_sub_one_of_pos hx, show 0 ≤ q₀⁻¹ * x ^ (-q₀) by positivity]⟩
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-q₀)); rw [Real.log_rpow hx] at h1
        linarith [show -Real.log x ≤ q₀⁻¹ * x ^ (-q₀) from
          (by field_simp [hq₀.ne'] : -Real.log x = q₀⁻¹ * (q₀ * (-Real.log x))).le.trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))]
      have hmean1 : ballMeanModP p M k r₀ (fun r => statSyracuseDensity p c α M r / lam) = 1 := by
        unfold ballMeanModP; rw [← Finset.sum_div, div_right_comm]
        have hm := statSyracuseDensity_ballMean_eq hp hp_odd hc hα M k r₀ hkM hr₀
        unfold ballMeanModP at hm; rw [hm, div_self hlam.ne']
      have hsum_le' : ballMeanModP p M k r₀ (fun r => |Real.log (statSyracuseDensity p c α M r) - Real.log lam|) ≤
          ballMeanModP p M k r₀ (fun r => statSyracuseDensity p c α M r / lam) +
            q₀⁻¹ * ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r / lam) ^ (-q₀)) := by
        unfold ballMeanModP; dsimp only; rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
      exact hsum_le'.trans (by rw [hmean1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnb hkM hr₀) (by positivity)))

end

end CollatzAnalytic.KrasikovParametricCoifmanFeffermanBase

-- APAF Bioinformatics | KrasikovParametricCoifmanFeffermanBase.lean | Approved | 2026-12-26
