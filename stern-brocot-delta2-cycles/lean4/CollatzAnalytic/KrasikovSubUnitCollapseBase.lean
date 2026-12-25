/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore

/-!
# Sub-Unit `L^q` Collapse & Unconditional `p = 3` vs. `p ≥ 5` Dichotomy (`#649` Base 1)

Proves unconditionally (`0` axioms; `collatz_conjecture_closed = false`):
`feketeKrasikovFloor p α ≤ (kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α`,
yielding `feketeKrasikovFloor p 1 < 39 / 40 < 1`, `≤ 6 / p`, and exponential Haar tail decay
for all odd primes `p ≥ 5`, versus `1 < (kirchhoffLamP 3 q) ^ (1 / q)` for all `q ∈ (0, 1)`.
-/

namespace CollatzAnalytic.KrasikovSubUnitCollapseBase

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

/-! ## 1. Sub-Unit `L^q` Collapse & Unconditional `p = 3` vs. `p ≥ 5` Dichotomy -/

private lemma add_rpow_le_rpow_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst_vars; simp [Real.zero_rpow hq0.ne']
  · have h1 : (a / (a + b)) ^ q ≥ a / (a + b) := by
      rcases eq_or_lt_of_le (div_nonneg ha hpos.le) with hz | hp
      · rw [← hz, Real.zero_rpow hq0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp
          ((div_le_one hpos).mpr (by linarith)) hq1
    have h2 : (b / (a + b)) ^ q ≥ b / (a + b) := by
      rcases eq_or_lt_of_le (div_nonneg hb hpos.le) with hz | hp
      · rw [← hz, Real.zero_rpow hq0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp
          ((div_le_one hpos).mpr (by linarith)) hq1
    have hsum : 1 ≤ (a / (a + b)) ^ q + (b / (a + b)) ^ q := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le q)
    rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha hpos.le) hpos.le,
        ← Real.mul_rpow (div_nonneg hb hpos.le) hpos.le,
        div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul
    exact hmul

lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, (f i) ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := add_rpow_le_rpow_add (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hq0 hq1
      exact h1.trans (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma dualCP_rpow_eq {p k : ℕ} {c : ℤ} {q : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hq0 : 0 < q)
    (hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (s : ℕ) :
    (dualCP p c k f s) ^ q = dualCP p c k (fun u => (f u) ^ q) s := by
  unfold dualCP
  by_cases hex : ∃ u ∈ coprimeModP p (k - 1), oddChildModP p c k u = s
  · rcases hex with ⟨u₀, hu₀, rfl⟩
    rw [Finset.sum_eq_single u₀ (fun u hu hne => by
          split_ifs with h
          · exact absurd (oddChildModP_injOn_coprime hp hp_odd hk hu hu₀ h) hne
          · rfl) (fun h => absurd hu₀ h),
        Finset.sum_eq_single u₀ (fun u hu hne => by
          split_ifs with h
          · exact absurd (oddChildModP_injOn_coprime hp hp_odd hk hu hu₀ h) hne
          · rfl) (fun h => absurd hu₀ h)]
    simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun u hu => by simp [hex u hu],
        Finset.sum_eq_zero fun u hu => by simp [hex u hu],
        Real.zero_rpow hq0.ne']

lemma klCycleSum_rpow_le_of_le_one {p k : ℕ} {c : ℤ} {α q : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (r : ℕ) :
    (klCycleSum p c k α f r) ^ q ≤
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α))⁻¹ *
        klCycleSum p c k (α * q) (fun u => (f u) ^ q) r := by
  set D := Nat.totient (p ^ k)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  have hden_lt1 : 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≤ 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((D : ℕ) : ℝ) * α)]
  have hdenq_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * (α * q)) := by
    have hneg : -((D : ℕ) : ℝ) * (α * q) < 0 := by nlinarith [mul_pos hα hq0]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg]
  have hdenq_le1 : 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * (α * q)) ≤ 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((D : ℕ) : ℝ) * (α * q))]
  have hinv_le : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ ^ q ≤
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ := by
    have hge1 : 1 ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ := by
      rw [one_le_inv₀ hden_pos]; exact hden_lt1
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hq1
  have hsum_rpow :
      (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k f (mul2PowP p k j r)) ^ q ≤
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (α * q)) * ((p : ℝ) / 2) ^ (α * q) *
          dualCP p c k (fun u => (f u) ^ q) (mul2PowP p k j r) := by
    refine (rpow_sum_le_sum_rpow_of_le_one _ _ (fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg hf _)) hq0 hq1).trans ?_
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
          (dualCP_nonneg hf _),
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2),
        dualCP_rpow_eq hp hp_odd hk hq0 hf]
    congr 2 <;> ring
  unfold klCycleSum
  rw [Real.mul_rpow (inv_nonneg.mpr hden_pos.le) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      (dualCP_nonneg hf _))]
  have h1 : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ ^ q *
        (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k f (mul2PowP p k j r)) ^ q ≤
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (α * q)) * ((p : ℝ) / 2) ^ (α * q) *
          dualCP p c k (fun u => (f u) ^ q) (mul2PowP p k j r) :=
    mul_le_mul hinv_le hsum_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg hf _)) _) (inv_nonneg.mpr hden_pos.le)
  have hfac_ge1 : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * (α * q)))⁻¹ := by
    rw [one_le_inv₀ hdenq_pos]; exact hdenq_le1
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (α * q)) * ((p : ℝ) / 2) ^ (α * q) *
        dualCP p c k (fun u => (f u) ^ q) (mul2PowP p k j r) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg (fun u hu => Real.rpow_nonneg (hf u hu) _) _)
  have hmul_fac : ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (α * q)) * ((p : ℝ) / 2) ^ (α * q) *
        dualCP p c k (fun u => (f u) ^ q) (mul2PowP p k j r) ≤
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * (α * q)))⁻¹ *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (α * q)) * ((p : ℝ) / 2) ^ (α * q) *
          dualCP p c k (fun u => (f u) ^ q) (mul2PowP p k j r) :=
    le_mul_of_one_le_left hsum_nn hfac_ge1
  exact h1.trans (mul_le_mul_of_nonneg_left hmul_fac (inv_nonneg.mpr hden_pos.le))

lemma normalizedSyracuseDensity_rpow_mean_le {p : ℕ} {c : ℤ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∀ M : ℕ,
      (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M r) ^ q) /
          ((coprimeModP p (1 + M)).card : ℝ) ≤
        (∏ j ∈ Finset.range M, (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹) *
          (kirchhoffLamP p (α * q) / (kirchhoffLamP p α) ^ q) ^ M := by
  intro M
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hlamq_pos := kirchhoffLamP_pos hp (mul_pos hα hq0)
  have hnn_iter : ∀ m : ℕ, ∀ u ∈ coprimeModP p (1 + m), 0 ≤ klLiftIter p c α 1 (fun _ => 1) m u := by
    intro m; induction m with
    | zero => intro _ _; norm_num [klLiftIter]
    | succ m ih =>
        intro u _
        exact klCycleSum_nonneg hp hα (fun v hv => ih v (by simpa [show 1 + m + 1 - 1 = 1 + m by omega] using hv)) u
  have hsum_le : ∀ m : ℕ,
      (∑ r ∈ coprimeModP p (1 + m), (klLiftIter p c α 1 (fun _ => 1) m r) ^ q) /
          ((coprimeModP p (1 + m)).card : ℝ) ≤
        (∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹) *
          (kirchhoffLamP p (α * q)) ^ m := by
    intro m; induction m with
    | zero =>
        have hpos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by
          exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
        simp [klLiftIter, hpos.ne']
    | succ m ih =>
        have hpt : ∀ r ∈ coprimeModP p (1 + (m + 1)),
            (klLiftIter p c α 1 (fun _ => 1) (m + 1) r) ^ q ≤
              (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ *
                klCycleSum p c (m + 2) (α * q) (fun u => (klLiftIter p c α 1 (fun _ => 1) m u) ^ q) r :=
          fun r _ => by
            simpa [klLiftIter, show 1 + m + 1 = m + 2 by omega] using
              klCycleSum_rpow_le_of_le_one (c := c) (k := m + 2) hp hp_odd (by omega) hα hq0 hq1
                (fun u hu => hnn_iter m u (by simpa [show m + 2 - 1 = 1 + m by omega] using hu)) r
        have havg := klCycleSum_avg_eq_kirchhoff_lam (p := p) (c := c) (k := m + 2) (α := α * q)
          hp hp_odd hc (by omega) (mul_pos hα hq0) (fun u => (klLiftIter p c α 1 (fun _ => 1) m u) ^ q)
        have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + (m + 1))).card : ℝ) := by
          exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
        have h1 : (∑ r ∈ coprimeModP p (1 + (m + 1)), (klLiftIter p c α 1 (fun _ => 1) (m + 1) r) ^ q) /
              ((coprimeModP p (1 + (m + 1))).card : ℝ) ≤
            (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ *
              ((∑ r ∈ coprimeModP p (m + 2),
                klCycleSum p c (m + 2) (α * q) (fun u => (klLiftIter p c α 1 (fun _ => 1) m u) ^ q) r) /
                ((coprimeModP p (m + 2)).card : ℝ)) := by
          simp only [show 1 + (m + 1) = m + 2 by omega] at hcard_pos ⊢
          rw [mul_div_assoc', Finset.mul_sum]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr =>
            by simpa [show 1 + (m + 1) = m + 2 by omega] using hpt r (by simpa [show 1 + (m + 1) = m + 2 by omega] using hr)) hcard_pos.le
        rw [havg, show m + 2 - 1 = 1 + m by omega] at h1
        have hcard_ratio : ((coprimeModP p (m + 2)).card : ℝ) =
            (p : ℝ) * ((coprimeModP p (1 + m)).card : ℝ) := by
          have hc1 := card_coprimeModP_eq_totient hp (show 1 ≤ m + 2 by omega)
          have hc2 := card_coprimeModP_eq_totient hp (show 1 ≤ 1 + m by omega)
          rw [hc1, hc2, Nat.totient_prime_pow hp (by omega : 0 < m + 2),
              Nat.totient_prime_pow hp (by omega : 0 < 1 + m),
              show m + 2 - 1 = (1 + m - 1) + 1 by omega, pow_succ']
          push_cast; ring
        have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have h1' : (∑ r ∈ coprimeModP p (1 + (m + 1)), (klLiftIter p c α 1 (fun _ => 1) (m + 1) r) ^ q) /
              ((coprimeModP p (1 + (m + 1))).card : ℝ) ≤
            (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ *
              (kirchhoffLamP p (α * q) *
                ((∑ u ∈ coprimeModP p (1 + m), (klLiftIter p c α 1 (fun _ => 1) m u) ^ q) /
                  ((coprimeModP p (1 + m)).card : ℝ))) := by
          refine h1.trans_eq ?_
          rw [hcard_ratio]
          field_simp [hp_posR.ne']
        have hD_pos : (0 : ℝ) < (Nat.totient (p ^ (m + 2)) : ℝ) :=
          by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
        have hneg : -((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α < 0 := by nlinarith
        have hfac_nn : 0 ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ :=
          inv_nonneg.mpr (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg])
        calc _ ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ *
                (kirchhoffLamP p (α * q) *
                  ((∑ r ∈ coprimeModP p (1 + m), (klLiftIter p c α 1 (fun _ => 1) m r) ^ q) /
                    ((coprimeModP p (1 + m)).card : ℝ))) := h1'
          _ ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (m + 2)) : ℕ) : ℝ) * α))⁻¹ *
                (kirchhoffLamP p (α * q) *
                  ((∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹) *
                    (kirchhoffLamP p (α * q)) ^ m)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hlamq_pos.le) hfac_nn
          _ = (∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹) *
                (kirchhoffLamP p (α * q)) ^ (m + 1) := by
                rw [Finset.prod_range_succ, pow_succ]; ring
  have hnorm := hsum_le M
  have hrew : (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M r) ^ q) /
        ((coprimeModP p (1 + M)).card : ℝ) =
      ((∑ r ∈ coprimeModP p (1 + M), (klLiftIter p c α 1 (fun _ => 1) M r) ^ q) /
        ((coprimeModP p (1 + M)).card : ℝ)) / ((kirchhoffLamP p α) ^ q) ^ M := by
    have hs : ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c α M r) ^ q =
        (∑ r ∈ coprimeModP p (1 + M), (klLiftIter p c α 1 (fun _ => 1) M r) ^ q) /
          ((kirchhoffLamP p α) ^ q) ^ M := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r hr => ?_
      unfold normalizedSyracuseDensity
      rw [Real.div_rpow (hnn_iter M r hr) (pow_nonneg hlam_pos.le M)]
      congr 1
      rw [← Real.rpow_natCast (kirchhoffLamP p α) M, ← Real.rpow_mul hlam_pos.le,
          mul_comm (M : ℝ) q, Real.rpow_mul hlam_pos.le, Real.rpow_natCast]
    rw [hs, div_right_comm]
  rw [hrew]
  exact (div_le_div_of_nonneg_right hnorm (pow_nonneg (Real.rpow_nonneg hlam_pos.le q) M)).trans_eq
    (by rw [mul_div_assoc, ← div_pow])

private lemma prod_inv_one_sub_two_neg_bounded {p : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hα : 0 < α) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ M : ℕ,
      ∏ j ∈ Finset.range M, (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹ ≤ C_p := by
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hbound : ∀ j : ℕ,
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹ ≤
        Real.exp ((r / (1 - r)) * r ^ j) := fun j => by
    have hD_ge : j + 1 ≤ Nat.totient (p ^ (j + 2)) := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < j + 2), show j + 2 - 1 = j + 1 by omega]
      have hp2 : 2 ≤ p - 1 := by have := hp.two_le; omega
      have hpow : j + 1 ≤ p ^ (j + 1) := by
        induction j with
        | zero => have := hp.two_le; simp; omega
        | succ k ih =>
            rw [pow_succ]; have := hp.two_le; nlinarith
      nlinarith
    have hx_le : (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) ≤ r ^ (j + 1) := by
      have : r ^ (j + 1) = (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * α) := by
        dsimp [r]; rw [← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hDR : ((j + 1 : ℕ) : ℝ) ≤ (Nat.totient (p ^ (j + 2)) : ℝ) := by exact_mod_cast hD_ge
        nlinarith)
    have hxj_pos : 0 < (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hden_ge : 1 - r ≤ 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) := by
      have hrj : r ^ (j + 1) ≤ r := by
        calc r ^ (j + 1) = r * r ^ j := by rw [pow_succ']
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_lt1.le) hr_pos.le
          _ = r := mul_one r
      linarith
    have h1 : (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹ ≤
        1 + (r / (1 - r)) * r ^ j := by
      have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) :=
        h1mr.trans_le hden_ge
      have h1 : (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹ =
          1 + (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) /
            (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α)) := by
        rw [one_add_div hden_pos.ne', sub_add_cancel, one_div]
      rw [h1]
      gcongr
      calc (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α) /
              (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))
          ≤ r ^ (j + 1) / (1 - r) :=
              div_le_div₀ (by positivity) hx_le h1mr hden_ge
        _ = (r / (1 - r)) * r ^ j := by rw [pow_succ']; ring
    exact h1.trans (by linarith [Real.add_one_le_exp ((r / (1 - r)) * r ^ j)])
  refine ⟨Real.exp (r / (1 - r) ^ 2), Real.one_le_exp (by positivity), fun M => ?_⟩
  have hprod : ∏ j ∈ Finset.range M, (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (j + 2)) : ℕ) : ℝ) * α))⁻¹ ≤
      Real.exp (∑ j ∈ Finset.range M, (r / (1 - r)) * r ^ j) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        exact mul_le_mul ih (hbound M) (by
          have : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (M + 2)) : ℕ) : ℝ) * α) := by
            have hD : (0 : ℝ) < (Nat.totient (p ^ (M + 2)) : ℝ) :=
              by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
            linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
              (by nlinarith : -((Nat.totient (p ^ (M + 2)) : ℕ) : ℝ) * α < 0)]
          exact inv_nonneg.mpr this.le) (Real.exp_pos _).le
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum, geom_range_sum_eq r hr_lt1.ne M]
  have hle : (1 - r ^ M) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le M]) h1mr.le
  calc (r / (1 - r)) * ((1 - r ^ M) / (1 - r))
      ≤ (r / (1 - r)) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = r / (1 - r) ^ 2 := by field_simp [h1mr.ne']

/-- **Universal Sub-Unit `L^q` Collapse Ceiling (`0` Axioms):**
For every odd prime `p ≥ 3`, `α > 0`, and `q ∈ (0, 1]`,
`feketeKrasikovFloor p α ≤ (kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α`. -/
theorem feketeKrasikovFloor_le_subunit_rpow_lam_of_pos {p : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hpos_all : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) :
    feketeKrasikovFloor p α ≤ (kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α := by
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd =>
    absurd (Int.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hlamq_pos := kirchhoffLamP_pos hp (mul_pos hα hq0)
  obtain ⟨C_p, hCp1, hCp_bd⟩ := prod_inv_one_sub_two_neg_bounded hp hp_odd hα
  have hbound : ∀ M : ℕ, 1 ≤ M →
      (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) ≤
        C_p ^ ((1 : ℝ) / (q * (M : ℝ))) *
          ((kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α) := fun M hM => by
    have hne : (coprimeModP p (1 + M)).Nonempty := coprimeModP_nonempty hp (by omega)
    have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by exact_mod_cast hne.card_pos
    have hmin_nn : 0 ≤ minSyracuseDensity p 1 α M := by
      unfold minSyracuseDensity; rw [dite_eq_left hne]
      obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_inf' hne (normalizedSyracuseDensity p 1 α M)
      rw [hr_eq]; unfold normalizedSyracuseDensity
      have hnn_iter : ∀ m s : ℕ, 0 ≤ klLiftIter p 1 α 1 (fun _ => 1) m s := by
        intro m; induction m with
        | zero => intro _; norm_num [klLiftIter]
        | succ m ih => intro s; exact klCycleSum_nonneg hp hα (fun _ _ => ih _) s
      exact div_nonneg (hnn_iter M r) (pow_nonneg hlam_pos.le M)
    have hmin_q_le : (minSyracuseDensity p 1 α M) ^ q ≤
        (∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p 1 α M r) ^ q) /
          ((coprimeModP p (1 + M)).card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      calc (minSyracuseDensity p 1 α M) ^ q * ((coprimeModP p (1 + M)).card : ℝ)
          = ∑ _r ∈ coprimeModP p (1 + M), (minSyracuseDensity p 1 α M) ^ q := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p 1 α M r) ^ q :=
              Finset.sum_le_sum fun r hr => Real.rpow_le_rpow hmin_nn
                (by unfold minSyracuseDensity; rw [dite_eq_left hne]; exact Finset.inf'_le _ hr) hq0.le
    have hmean := normalizedSyracuseDensity_rpow_mean_le hp hp_odd hc1 hα hq0 hq1 M
    have hcomb : (minSyracuseDensity p 1 α M) ^ q ≤
        C_p * (kirchhoffLamP p (α * q) / (kirchhoffLamP p α) ^ q) ^ M :=
      hmin_q_le.trans (hmean.trans (mul_le_mul_of_nonneg_right (hCp_bd M) (by positivity)))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmin_nn q) hcomb
      (by positivity : (0 : ℝ) ≤ 1 / (q * (M : ℝ)))
    have hlhs : ((minSyracuseDensity p 1 α M) ^ q) ^ (1 / (q * (M : ℝ))) =
        (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) := by
      rw [← Real.rpow_mul hmin_nn]; congr 1; field_simp [hq0.ne']
    have hrhs : (C_p * (kirchhoffLamP p (α * q) / (kirchhoffLamP p α) ^ q) ^ M) ^
          (1 / (q * (M : ℝ))) =
        C_p ^ ((1 : ℝ) / (q * (M : ℝ))) *
          ((kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α) := by
      rw [Real.mul_rpow (by linarith) (by positivity),
          ← Real.rpow_natCast (kirchhoffLamP p (α * q) / (kirchhoffLamP p α) ^ q) M,
          ← Real.rpow_mul (by positivity)]
      congr 1
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      rw [show (M : ℝ) * (1 / (q * (M : ℝ))) = 1 / q by field_simp [hq0.ne', hM_ne],
          Real.div_rpow hlamq_pos.le (Real.rpow_nonneg hlam_pos.le q),
          ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    rwa [hlhs, hrhs] at hpow
  have htend_lhs := (KrasikovFeketeSupermultBase.fekete_supermult_tendsto_iSup hp hp_odd hα hpos_all).2.2
  have htend_c : Tendsto (fun M : ℕ => C_p ^ ((1 : ℝ) / (q * (M : ℝ)))) atTop (nhds 1) := by
    have h0 : Tendsto (fun M : ℕ => Real.log C_p / (q * (M : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop hq0 tendsto_natCast_atTop_atTop)
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp h0
    rw [Real.exp_zero] at hexp
    refine hexp.congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ => ?_⟩)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos (by linarith : 0 < C_p)]; congr 1; ring
  have htend_rhs := htend_c.mul_const ((kirchhoffLamP p (α * q)) ^ (1 / q) / kirchhoffLamP p α)
  rw [one_mul] at htend_rhs
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.eventually_atTop.mpr ⟨1, fun M hM => hbound M hM⟩)

private lemma kirchhoffLamP_at_one_eq_one {p : ℕ} (_hp : p.Prime) : kirchhoffLamP p 1 = 1 := by
  unfold kirchhoffLamP; norm_num

/-- Pure numeric upper bounds on `kirchhoffLamP p` for every prime `p ≥ 5`. -/
theorem kirchhoffLamP_one_bounds_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (kirchhoffLamP p (3 / 4)) ^ (4 / 3 : ℝ) < 39 / 40 ∧
    (kirchhoffLamP p (1 / 2)) ^ (2 : ℝ) ≤ 6 / (p : ℝ) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlt39 : (kirchhoffLamP p (3 / 4)) ^ (4 / 3 : ℝ) < 39 / 40 := by
    have ht_lo : (16817 / 10000 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have h4 : ((16817 / 10000 : ℝ)) ^ (4 : ℕ) < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hle; push Not at hle
      exact h4.not_ge (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 4)
    have hden_pos : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
    have hlam_eq : ((kirchhoffLamP p (3 / 4)) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) =
        1 / ((p : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) ^ (4 : ℕ)) := by
      rw [← Real.rpow_natCast ((kirchhoffLamP p (3 / 4)) ^ (4 / 3 : ℝ)) 3,
          ← Real.rpow_mul (kirchhoffLamP_pos hp (by norm_num)).le,
          show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      unfold kirchhoffLamP
      rw [div_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((3 / 4 : ℝ) - 1)) 4,
          ← Real.rpow_mul hp_pos.le,
          show ((3 / 4 : ℝ) - 1) * ((4 : ℕ) : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      field_simp [hp_pos.ne', hden_pos.ne']
    have hcub : ((kirchhoffLamP p (3 / 4)) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) < (39 / 40 : ℝ) ^ (3 : ℕ) := by
      rw [hlam_eq, div_lt_iff₀ (by positivity)]
      have h4_lb : (6817 / 10000 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      nlinarith
    by_contra hge; push Not at hge
    exact hcub.not_ge (pow_le_pow_left₀ (by norm_num) hge 3)
  have hle6p : (kirchhoffLamP p (1 / 2)) ^ (2 : ℝ) ≤ 6 / (p : ℝ) := by
    rw [Real.rpow_two]
    unfold kirchhoffLamP
    have h12 : (1 / 2 : ℝ) = (1 / (2 : ℝ)) := rfl
    rw [div_pow, show ((p : ℝ) ^ ((1 / 2 : ℝ) - 1)) ^ (2 : ℕ) = (p : ℝ)⁻¹ by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 / 2 : ℝ) - 1)) 2, ← Real.rpow_mul hp_pos.le]
          norm_num; exact Real.rpow_neg_one (p : ℝ)]
    have hsq2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]
    rw [hsq2]
    have hsq_pos : 0 < Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hgt : (1 / 6 : ℝ) ≤ (Real.sqrt 2 - 1) ^ 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs : Real.sqrt 2 < 17 / 12 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    have h1 : (p : ℝ)⁻¹ / (Real.sqrt 2 - 1) ^ 2 = 1 / ((p : ℝ) * (Real.sqrt 2 - 1) ^ 2) := by
      field_simp [hp_pos.ne', hsq_pos.ne']
    rw [h1, div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
  exact ⟨hlt39, hle6p⟩

/-- **Strict `p = 3` Separation:** For every `q ∈ (0, 1)`, `1 < (kirchhoffLamP 3 q) ^ (1 / q)`. -/
theorem kirchhoffLamP_three_subunit_rpow_gt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < (kirchhoffLamP 3 q) ^ (1 / q) := by
  have hlam_gt1 : 1 < kirchhoffLamP 3 q := by
    unfold kirchhoffLamP; push_cast
    rw [one_lt_div (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hq0])]
    set t : ℝ := q - 1
    have ht_neg : t < 0 := by linarith
    have h3 : (3 : ℝ) ^ t = (3 : ℝ) ^ (q - 1) := rfl
    have h2 : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ t := by
      rw [show q = 1 + t by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (3 / 2 : ℝ) ^ t ≥ 1 + t * Real.log (3 / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith [Real.add_one_le_exp (Real.log (3 / 2) * t)]
    have h2b : (1 / 2 : ℝ) ^ t ≥ 1 + t * Real.log (1 / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.add_one_le_exp (Real.log (1 / 2) * t)]
    have hlog_neg : Real.log (3 / 2) + Real.log (1 / 2) < 0 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_neg (by norm_num) (by norm_num)
    have hcomb : 1 < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
      nlinarith
    have hmul := mul_lt_mul_of_pos_right hcomb (mul_pos (by norm_num : (0 : ℝ) < 2) hdiv_pos)
    have hrew1 : ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) * (2 * (2 : ℝ) ^ t) =
        (3 : ℝ) ^ t + 1 := by
      have ha : (3 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = (3 : ℝ) ^ t := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hb : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      linarith [ha, hb]
    linarith [hrew1, h2]
  exact Real.one_lt_rpow hlam_gt1 (by positivity)

/-- **Exponential Haar Tail Collapse for All Odd Primes `p ≥ 5` (`α = 1`).** -/
theorem haar_mass_ge_eps_exp_decay_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ (M : ℕ) {ε : ℝ}, 0 < ε →
      (((coprimeModP p (1 + M)).filter
          (fun r => ε ≤ normalizedSyracuseDensity p c 1 M r)).card : ℝ) /
        ((coprimeModP p (1 + M)).card : ℝ) ≤
        C_p * ε ^ (-(3 / 4 : ℝ)) * (kirchhoffLamP p (3 / 4)) ^ M := by
  have hp_odd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he.two_dvd; omega
    · exact Nat.odd_iff.mp ho
  obtain ⟨C_p, hCp1, hCp_bd⟩ := prod_inv_one_sub_two_neg_bounded hp hp_odd one_pos
  refine ⟨C_p, hCp1, fun M {ε} hε => ?_⟩
  have hne : (coprimeModP p (1 + M)).Nonempty := coprimeModP_nonempty hp (by omega)
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by exact_mod_cast hne.card_pos
  have hnn : ∀ r ∈ coprimeModP p (1 + M), 0 ≤ normalizedSyracuseDensity p c 1 M r := fun r _ => by
    unfold normalizedSyracuseDensity
    have hlam := kirchhoffLamP_pos hp one_pos
    have hiter : ∀ m s, 0 ≤ klLiftIter p c 1 1 (fun _ => 1) m s := by
      intro m; induction m with
      | zero => intro _; norm_num [klLiftIter]
      | succ m ih => intro s; exact klCycleSum_nonneg hp one_pos (fun _ _ => ih _) s
    exact div_nonneg (hiter M r) (pow_nonneg hlam.le M)
  set E := (coprimeModP p (1 + M)).filter (fun r => ε ≤ normalizedSyracuseDensity p c 1 M r)
  have hmark : (E.card : ℝ) * ε ^ (3 / 4 : ℝ) ≤
      ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p c 1 M r) ^ (3 / 4 : ℝ) :=
    calc (E.card : ℝ) * ε ^ (3 / 4 : ℝ)
        = ∑ _r ∈ E, ε ^ (3 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ E, (normalizedSyracuseDensity p c 1 M r) ^ (3 / 4 : ℝ) :=
            Finset.sum_le_sum fun r hr =>
              Real.rpow_le_rpow hε.le (Finset.mem_filter.mp hr).2 (by norm_num)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
            Real.rpow_nonneg (hnn r hr) _
  have hmean := normalizedSyracuseDensity_rpow_mean_le hp hp_odd hc one_pos
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) M
  rw [one_mul, kirchhoffLamP_at_one_eq_one hp, Real.one_rpow, div_one] at hmean
  have hdiv : (E.card : ℝ) / ((coprimeModP p (1 + M)).card : ℝ) * ε ^ (3 / 4 : ℝ) ≤
      C_p * (kirchhoffLamP p (3 / 4)) ^ M := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hmark hcard_pos.le).trans
      (hmean.trans (mul_le_mul_of_nonneg_right (hCp_bd M) (pow_nonneg (kirchhoffLamP_pos hp (by norm_num)).le M)))
  have hpos_ep := Real.rpow_pos_of_pos hε (3 / 4 : ℝ)
  calc (E.card : ℝ) / ((coprimeModP p (1 + M)).card : ℝ)
      = ((E.card : ℝ) / ((coprimeModP p (1 + M)).card : ℝ) * ε ^ (3 / 4 : ℝ)) * ε ^ (-(3 / 4 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hε]; norm_num
    _ ≤ (C_p * (kirchhoffLamP p (3 / 4)) ^ M) * ε ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hε.le _)
    _ = C_p * ε ^ (-(3 / 4 : ℝ)) * (kirchhoffLamP p (3 / 4)) ^ M := by ring

end

end CollatzAnalytic.KrasikovSubUnitCollapseBase

/- APAF Bioinformatics | KrasikovSubUnitCollapseBase.lean | Approved | 2026-12-24 -/
