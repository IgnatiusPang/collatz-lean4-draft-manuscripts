/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core

/-!
# All-`α` Tree-Doubling Base (`#671` Base 1, Sub-Track `S1-A`)

Pure-`Finset` unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats`; zero `#613`/`#614`/`#689` legacy hubs; zero `MeasureTheory`;
`collatz_conjecture_closed = false`) base module for `#671` Sub-Track `S1-A`:

Exact polynomial factorisations of `rLo3`, `rMid3`, `rHi3` against
`denomD3 t = (t^2 - t + 1) * (t^2 + t + 1)`, exact all-`α ∈ (0, 1]` uniform `[2/7, 11/7]`
Tree-Doubling sandwich for `p = 3` and all `3 ∤ c`, and sharper `α`-dependent all-`α > 0`
sandwich `[rLo3 (2^α), max (rMid3 (2^α)) (rHi3 (2^α))]`.
-/

namespace CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase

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


/-! ## 1. Sub-Track `S1-A`: All-`α` Tree-Doubling (`p = 3`, all `3 ∤ c`) -/

/-- Exact level-`0 → 1` denominator `D(t) = t^4 + t^2 + 1`. -/
def denomD3 (t : ℝ) : ℝ := t ^ 4 + t ^ 2 + 1

/-- Lower level-`0 → 1` ratio `r_lo(t) = 3 t / D(t)`. -/
def rLo3 (t : ℝ) : ℝ := 3 * t / denomD3 t

/-- Middle level-`0 → 1` ratio `r_mid(t) = 3 t^3 / D(t)`. -/
def rMid3 (t : ℝ) : ℝ := 3 * t ^ 3 / denomD3 t

/-- Upper level-`0 → 1` ratio `r_hi(t) = 3 (t^4 - t^3 + t^2 - t + 1) / D(t)`. -/
def rHi3 (t : ℝ) : ℝ := 3 * (t ^ 4 - t ^ 3 + t ^ 2 - t + 1) / denomD3 t

lemma denomD3_factor (t : ℝ) : denomD3 t = (t ^ 2 - t + 1) * (t ^ 2 + t + 1) := by
  unfold denomD3; ring

lemma denomD3_pos {t : ℝ} : 0 < denomD3 t := by unfold denomD3; positivity

lemma rLo3_pos {t : ℝ} (ht : 0 < t) : 0 < rLo3 t := div_pos (by linarith) denomD3_pos

lemma rLo3_lt_one {t : ℝ} (ht1 : 1 < t) : rLo3 t < 1 := by
  unfold rLo3 denomD3; rw [div_lt_one (by positivity : 0 < t ^ 4 + t ^ 2 + 1)]
  nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1)]

lemma rLo3_ge_two_sevenths {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) : (2 / 7 : ℝ) ≤ rLo3 t := by
  have hd : 0 < denomD3 t := denomD3_pos
  have hfac : rLo3 t - 2 / 7 =
      (2 - t) * (2 * t ^ 3 + 4 * t ^ 2 + 10 * t - 1) / (7 * denomD3 t) := by
    unfold rLo3 denomD3; field_simp [hd.ne']; ring
  have hnn : 0 ≤ (2 - t) * (2 * t ^ 3 + 4 * t ^ 2 + 10 * t - 1) / (7 * denomD3 t) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg (t - 1)])) (by positivity)
  linarith

lemma rHi3_le_eleven_sevenths {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) : rHi3 t ≤ (11 / 7 : ℝ) := by
  have hd : 0 < denomD3 t := denomD3_pos
  have hfac : 11 / 7 - rHi3 t =
      (2 - t) * (2 * t - 1) * (5 * t ^ 2 + 2 * t + 5) / (7 * denomD3 t) := by
    unfold rHi3 denomD3; field_simp [hd.ne']; ring
  have hnn : 0 ≤ (2 - t) * (2 * t - 1) * (5 * t ^ 2 + 2 * t + 5) / (7 * denomD3 t) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) (by positivity)
  linarith

lemma rMid3_le_eleven_sevenths {t : ℝ} : rMid3 t ≤ (11 / 7 : ℝ) := by
  have hd : 0 < denomD3 t := denomD3_pos
  have hfac : 11 / 7 - rMid3 t =
      (11 * t ^ 2 * (t - 21 / 22) ^ 2 + (43 / 44 : ℝ) * t ^ 2 + 11) / (7 * denomD3 t) := by
    unfold rMid3 denomD3; field_simp [hd.ne']; ring
  have hpos : 0 ≤ (11 * t ^ 2 * (t - 21 / 22) ^ 2 + (43 / 44 : ℝ) * t ^ 2 + 11) / (7 * denomD3 t) :=
    div_nonneg (by positivity) (by positivity)
  linarith

lemma rLo3_le_rMid3_and_rHi3 {t : ℝ} (ht1 : 1 < t) : rLo3 t ≤ rMid3 t ∧ rLo3 t ≤ rHi3 t := by
  have hd : 0 < denomD3 t := denomD3_pos
  have h1 : rMid3 t - rLo3 t = 3 * t * (t ^ 2 - 1) / denomD3 t := by
    unfold rMid3 rLo3; field_simp [hd.ne']
  have h2 : rHi3 t - rLo3 t = 3 * (t - 1) * (t ^ 3 + t - 1) / denomD3 t := by
    unfold rHi3 rLo3; field_simp [hd.ne']; ring
  have hn1 : 0 ≤ 3 * t * (t ^ 2 - 1) / denomD3 t :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hd.le
  have hn2 : 0 ≤ 3 * (t - 1) * (t ^ 3 + t - 1) / denomD3 t :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg (t - 1)])) hd.le
  exact ⟨by linarith, by linarith⟩

/-- Exact level-`0` seed bounds for `p = 3`, all `3 ∤ c`, and all `α > 0`. -/
theorem statSyracuseDensity_three_alpha_seed_bounds {c : ℤ} {α : ℝ} {u : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) (hu : u ∈ coprimeModP 3 1) :
    2 / (1 + (2 : ℝ) ^ α) ≤ statSyracuseDensity 3 c α 0 u ∧
    statSyracuseDensity 3 c α 0 u ≤ 2 * (2 : ℝ) ^ α / (1 + (2 : ℝ) ^ α) := by
  rw [statSyracuseDensity_zero, statSeedModP_three_eq_p3StatSeed hc hα hu]
  have ht1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  unfold p3StatSeed; split_ifs
  · exact ⟨by rw [add_comm], by rw [add_comm]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)⟩
  · exact ⟨by rw [add_comm]; exact div_le_div_of_nonneg_right (by linarith) (by linarith), by rw [add_comm]⟩

/-- Uniform `[2/3, 4/3]` level-`0` seed bounds for `p = 3`, all `3 ∤ c`, and all `α ∈ (0, 1]`. -/
theorem statSyracuseDensity_three_unit_alpha_seed_bounds {c : ℤ} {α : ℝ} {u : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : u ∈ coprimeModP 3 1) :
    (2 / 3 : ℝ) ≤ statSyracuseDensity 3 c α 0 u ∧
    statSyracuseDensity 3 c α 0 u ≤ (4 / 3 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := statSyracuseDensity_three_alpha_seed_bounds hc hα0 hu
  have ht1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
  have ht2 : (2 : ℝ) ^ α ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have h1 : (2 / 3 : ℝ) ≤ 2 / (1 + (2 : ℝ) ^ α) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h2 : 2 * (2 : ℝ) ^ α / (1 + (2 : ℝ) ^ α) ≤ (4 / 3 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨h1.trans hlo, hhi.trans h2⟩

private lemma p3_level2_step_eq_sum6 {c : ℤ} {α : ℝ} {r : ℕ}
    (hα : 0 < α) :
    let t := (2 : ℝ) ^ α
    let h0 := statSyracuseDensity 3 c α 0
    statSyracuseDensity 3 c α 1 r =
      3 / (denomD3 t * (t + 1)) *
        ∑ j ∈ Finset.range 6, t ^ (5 - j) * dualCP 3 c 2 h0 (mul2PowP 3 2 j r) := by
  intro t h0
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) α
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
  have h3c : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  have hD : Nat.totient (3 ^ 2) = 6 := by decide
  have hfac : ∀ j ∈ Finset.range 6,
      (kirchhoffLamP 3 α)⁻¹ * (1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * α))⁻¹ *
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α) =
      3 / (denomD3 t * (t + 1)) * t ^ (5 - j) := fun j hj => by
    have hj5 : j ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht_pow : ∀ m : ℕ, (2 : ℝ) ^ (-((m : ℕ) : ℝ) * α) = (t ^ m)⁻¹ := fun m => by
      rw [show -((m : ℕ) : ℝ) * α = -(α * (m : ℝ)) by ring, Real.rpow_neg (by norm_num),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have h32 : ((3 : ℝ) / 2) ^ α = (3 : ℝ) ^ α / t := Real.div_rpow (by norm_num) (by norm_num) α
    have hlam : kirchhoffLamP 3 α = (3 : ℝ) ^ α / (3 * (t - 1)) := by
      unfold kirchhoffLamP; rw [h3c, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      change (3 : ℝ) ^ α / 3 / (t - 1) = (3 : ℝ) ^ α / (3 * (t - 1))
      field_simp [(by linarith : t - 1 ≠ 0)]
    have hD6 : t ^ 6 - 1 = (t - 1) * (t + 1) * denomD3 t := by unfold denomD3; ring
    have htj : t ^ j * t ^ (5 - j) = t ^ 5 := by rw [← pow_add, show j + (5 - j) = 5 by omega]
    have hsub6_ne : 1 - (t ^ 6)⁻¹ ≠ 0 := by
      have : (t ^ 6)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht1 (by decide : 6 ≠ 0)); linarith
    have h3a_ne : (3 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
    have hden_ne : denomD3 t ≠ 0 := denomD3_pos.ne'
    have htm1_ne : t - 1 ≠ 0 := by linarith
    have htp1_ne : t + 1 ≠ 0 := by linarith
    rw [ht_pow 6, ht_pow j, h32, hlam]
    have hLHS : ((3 : ℝ) ^ α / (3 * (t - 1)))⁻¹ * (1 - (t ^ 6)⁻¹)⁻¹ * ((t ^ j)⁻¹ * ((3 : ℝ) ^ α / t)) =
        3 * (t - 1) * t ^ 5 / ((t ^ 6 - 1) * t ^ j) := by
      field_simp [h3a_ne, htm1_ne, ht_pos.ne', (pow_pos ht_pos j).ne', (pow_pos ht_pos 6).ne',
        hsub6_ne, (by linarith [one_lt_pow₀ ht1 (by decide : 6 ≠ 0)] : t ^ 6 - 1 ≠ 0)]
    rw [hLHS, hD6]
    field_simp [hden_ne, htm1_ne, htp1_ne, (pow_pos ht_pos j).ne']
    rw [← htj]
  rw [statSyracuseDensity_succ (p := 3) (c := c) (α := α) (M := 0) (r := r)]
  unfold klCycleSum
  have hcast : (1 : ℕ) + 0 + 1 = 2 := rfl
  rw [hcast, hD, h3c, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hf := hfac j hj
  rw [show (kirchhoffLamP 3 α)⁻¹ * ((1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * α))⁻¹ *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
        dualCP 3 c 2 h0 (mul2PowP 3 2 j r))) =
    ((kirchhoffLamP 3 α)⁻¹ * (1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * α))⁻¹ *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α)) *
      dualCP 3 c 2 h0 (mul2PowP 3 2 j r) by ring, hf]
  ring

private lemma p3_sum6_ratio_mem {t s₀ : ℝ} (ht_pos : 0 < t) (ht1 : 1 < t)
    {a₁ a₂ r : ℕ} (ha₁ : a₁ ∈ coprimeModP 3 2) (ha₂ : a₂ = (4 * a₁) % 9)
    (hr : r ∈ coprimeModP 3 2)
    (hmatch : (a₁ % 3 = 2 ∧ r % 3 = 1) ∨ (a₁ % 3 = 1 ∧ r % 3 = 2) → s₀ = 2 / (t + 1))
    (hmiss : ¬((a₁ % 3 = 2 ∧ r % 3 = 1) ∨ (a₁ % 3 = 1 ∧ r % 3 = 2)) → s₀ = 2 * t / (t + 1)) :
    let q := (3 / (denomD3 t * (t + 1)) *
      ∑ j ∈ Finset.range 6, t ^ (5 - j) *
        ((if a₁ = (2 ^ j * r) % 9 then 2 / (t + 1) else 0) +
         (if a₂ = (2 ^ j * r) % 9 then 2 * t / (t + 1) else 0))) / s₀
    q = rLo3 t ∨ q = rMid3 t ∨ q = rHi3 t := by
  intro q
  have hden_ne : denomD3 t ≠ 0 := denomD3_pos.ne'
  have htp1_ne : t + 1 ≠ 0 := by linarith
  have hcop2 : coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} := by decide
  have hhit : ∃ k : ℕ, k < 6 ∧ (2 ^ k * r) % 9 = a₁ ∧ (2 ^ ((k + 2) % 6) * r) % 9 = a₂ ∧
      ((∀ j < 6, (2 ^ j * r) % 9 = a₁ ↔ j = k) ∧
       (∀ j < 6, (2 ^ j * r) % 9 = a₂ ↔ j = (k + 2) % 6)) ∧
      ((k % 2 = 1 → (a₁ % 3 = 2 ∧ r % 3 = 1) ∨ (a₁ % 3 = 1 ∧ r % 3 = 2)) ∧
       (k % 2 = 0 → ¬((a₁ % 3 = 2 ∧ r % 3 = 1) ∨ (a₁ % 3 = 1 ∧ r % 3 = 2)))) := by
    subst ha₂
    have ha : a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 4 ∨ a₁ = 5 ∨ a₁ = 7 ∨ a₁ = 8 := by simpa [hcop2] using ha₁
    have hrv : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 := by simpa [hcop2] using hr
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hrv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨k, hk6, _, _, ⟨hif1, hif2⟩, hpar1, hpar0⟩ := hhit
  have hsum_eq : ∑ j ∈ Finset.range 6, t ^ (5 - j) *
      ((if a₁ = (2 ^ j * r) % 9 then 2 / (t + 1) else 0) +
       (if a₂ = (2 ^ j * r) % 9 then 2 * t / (t + 1) else 0)) =
      t ^ (5 - k) * (2 / (t + 1)) + t ^ (5 - (k + 2) % 6) * (2 * t / (t + 1)) := by
    have hs1 : ∑ j ∈ Finset.range 6,
        (if a₁ = (2 ^ j * r) % 9 then t ^ (5 - j) * (2 / (t + 1)) else 0) =
        t ^ (5 - k) * (2 / (t + 1)) := by
      rw [Finset.sum_eq_single k]
      · simp [(hif1 k hk6).mpr rfl]
      · intro j hj hne; simp [show a₁ ≠ (2 ^ j * r) % 9 from fun he => hne ((hif1 j (Finset.mem_range.mp hj)).mp he.symm)]
      · intro hn; exact absurd (Finset.mem_range.mpr hk6) hn
    have hs2 : ∑ j ∈ Finset.range 6,
        (if a₂ = (2 ^ j * r) % 9 then t ^ (5 - j) * (2 * t / (t + 1)) else 0) =
        t ^ (5 - (k + 2) % 6) * (2 * t / (t + 1)) := by
      have hk2 : (k + 2) % 6 < 6 := Nat.mod_lt _ (by decide)
      rw [Finset.sum_eq_single ((k + 2) % 6)]
      · simp [(hif2 _ hk2).mpr rfl]
      · intro j hj hne; simp [show a₂ ≠ (2 ^ j * r) % 9 from fun he => hne ((hif2 j (Finset.mem_range.mp hj)).mp he.symm)]
      · intro hn; exact absurd (Finset.mem_range.mpr hk2) hn
    rw [show (∑ j ∈ Finset.range 6, t ^ (5 - j) *
          ((if a₁ = (2 ^ j * r) % 9 then 2 / (t + 1) else 0) +
           (if a₂ = (2 ^ j * r) % 9 then 2 * t / (t + 1) else 0))) =
        (∑ j ∈ Finset.range 6, if a₁ = (2 ^ j * r) % 9 then t ^ (5 - j) * (2 / (t + 1)) else 0) +
        (∑ j ∈ Finset.range 6, if a₂ = (2 ^ j * r) % 9 then t ^ (5 - j) * (2 * t / (t + 1)) else 0) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring,
      hs1, hs2]
  dsimp only [q]; rw [hsum_eq]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hmiss (hpar0 rfl)]; right; left; unfold rMid3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring
  · rw [hmatch (hpar1 rfl)]; right; left; unfold rMid3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring
  · rw [hmiss (hpar0 rfl)]; left; unfold rLo3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring
  · rw [hmatch (hpar1 rfl)]; left; unfold rLo3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring
  · rw [hmiss (hpar0 rfl)]; right; right; unfold rHi3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring
  · rw [hmatch (hpar1 rfl)]; right; right; unfold rHi3; field_simp [hden_ne, htp1_ne, ht_pos.ne']; ring

/-- Exact level-`0 → 1` ratio membership for `p = 3`, all `3 ∤ c`, all `α > 0`. -/
theorem statSyracuseDensity_three_alpha_level1_ratio_mem {c : ℤ} {α : ℝ} {r : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) (hr : r ∈ coprimeModP 3 2) :
    let t := (2 : ℝ) ^ α
    let q := statSyracuseDensity 3 c α 1 r / statSyracuseDensity 3 c α 0 (r % 3)
    q = rLo3 t ∨ q = rMid3 t ∨ q = rHi3 t := by
  intro t q
  have hp : Nat.Prime 3 := by decide
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) α
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
  have hrm : r % 3 ∈ coprimeModP 3 1 := by simpa using mod_pow_mem_coprimeModP hp le_rfl hr
  have hh0_val : ∀ u ∈ coprimeModP 3 1, statSyracuseDensity 3 c α 0 u = p3StatSeed c α u :=
    fun u hu => by rw [statSyracuseDensity_zero, statSeedModP_three_eq_p3StatSeed hc hα hu]
  have hdual : ∀ x : ℕ, dualCP 3 c 2 (statSyracuseDensity 3 c α 0) x =
      (if oddChildModP 3 c 2 1 = x then p3StatSeed c α 1 else 0) +
      (if oddChildModP 3 c 2 2 = x then p3StatSeed c α 2 else 0) := fun x => by
    unfold dualCP; rw [show 2 - 1 = 1 by rfl, show coprimeModP 3 1 = {1, 2} by decide,
      Finset.sum_pair (by decide), hh0_val 1 (by decide), hh0_val 2 (by decide)]
  have hm9 : ∀ u : ℕ, oddChildModP 3 c 2 u = ((3 * u + (c % 9).toNat) * 5) % 9 := fun u => by
    unfold oddChildModP
    have h1 : ((((3 : ℕ) : ℤ) * (u : ℤ) + c) * (((3 ^ 2 + 1) / 2 : ℕ) : ℤ)) % ((3 ^ 2 : ℕ) : ℤ) =
        (((3 : ℤ) * (u : ℤ) + c % 9) * 5) % 9 := by
      have hc9 : ((3 : ℕ) : ℤ) = (3 : ℤ) := by norm_num
      have h9 : ((3 ^ 2 : ℕ) : ℤ) = (9 : ℤ) := by norm_num
      have h5 : (((3 ^ 2 + 1) / 2 : ℕ) : ℤ) = (5 : ℤ) := by norm_num
      rw [hc9, h9, h5]
      simp [Int.mul_emod, Int.add_emod]
    rw [h1]
    have hcast : (((3 : ℤ) * (u : ℤ) + c % 9) * 5) % 9 =
        ((((3 * u + (c % 9).toNat) * 5) % 9 : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (Int.emod_nonneg c (by norm_num))]
    rw [hcast, Int.toNat_natCast]
  have hrel : ∀ u : ℕ, oddChildModP 3 c 2 u ∈ coprimeModP 3 2 := fun u =>
    oddChildModP_mem (p := 3) (c := c) (k := 2) hp (by decide) hc (by decide)
  have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
  dsimp only [q]; rw [p3_level2_step_eq_sum6 hα, hh0_val (r % 3) hrm]
  simp_rw [hdual, show ∀ j, mul2PowP 3 2 j r = (2 ^ j * r) % 9 from fun _ => rfl]
  rcases hc_mod with hc1 | hc2
  · have h4 : oddChildModP 3 c 2 2 = (4 * oddChildModP 3 c 2 1) % 9 := by
      rw [hm9 1, hm9 2]; omega
    have h1m : oddChildModP 3 c 2 1 % 3 = 2 := by rw [hm9 1]; omega
    have hs1 : p3StatSeed c α 1 = 2 / (t + 1) := by unfold p3StatSeed; simp [hc1, t]
    have hs2 : p3StatSeed c α 2 = 2 * t / (t + 1) := by unfold p3StatSeed; simp [hc1, t]
    simp_rw [hs1, hs2]
    exact p3_sum6_ratio_mem ht_pos ht1 (hrel 1) h4 hr
      (fun h => by unfold p3StatSeed; rcases h with ⟨_, hr1⟩ | ⟨hbad, _⟩ <;> [simp [hc1, hr1, t]; omega])
      (fun h => by unfold p3StatSeed; simp [hc1, show r % 3 ≠ 1 from fun hr1 => h (Or.inl ⟨h1m, hr1⟩), t])
  · have h4 : oddChildModP 3 c 2 1 = (4 * oddChildModP 3 c 2 2) % 9 := by
      rw [hm9 1, hm9 2]; omega
    have h2m : oddChildModP 3 c 2 2 % 3 = 1 := by rw [hm9 2]; omega
    have hs1 : p3StatSeed c α 1 = 2 * t / (t + 1) := by unfold p3StatSeed; simp [hc2, t]
    have hs2 : p3StatSeed c α 2 = 2 / (t + 1) := by unfold p3StatSeed; simp [hc2, t]
    simp_rw [hs1, hs2, add_comm (if oddChildModP 3 c 2 1 = _ then _ else _)]
    exact p3_sum6_ratio_mem ht_pos ht1 (hrel 2) h4 hr
      (fun h => by unfold p3StatSeed; rcases h with ⟨hbad, _⟩ | ⟨_, hr2⟩ <;> [omega; simp [hc2, hr2, t]])
      (fun h => by unfold p3StatSeed; simp [hc2, show r % 3 ≠ 2 from fun hr2 => h (Or.inr ⟨h2m, hr2⟩), t])

/-- **S1-A (`p = 3`, all `3 ∤ c`, all `α > 0`):** Sharper `α`-dependent Tree-Doubling sandwich. -/
theorem statSyracuseDensity_three_alpha_tree_doubling_sandwich {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα : 0 < α) :
    let t := (2 : ℝ) ^ α
    ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
      rLo3 t * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) ≤
        statSyracuseDensity 3 c α (M + 1) r ∧
      statSyracuseDensity 3 c α (M + 1) r ≤
        max (rMid3 t) (rHi3 t) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) := by
  intro t M; have hp : Nat.Prime 3 := by decide
  induction M with
  | zero =>
      intro r hr; have hrm : r % 3 ∈ coprimeModP 3 1 := by simpa using mod_pow_mem_coprimeModP hp le_rfl hr
      have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
      have hh0_pos : 0 < statSyracuseDensity 3 c α 0 (r % 3) :=
        lt_of_lt_of_le (div_pos (by norm_num) (by linarith))
          (statSyracuseDensity_three_alpha_seed_bounds hc hα hrm).1
      obtain ⟨hlo_m, hlo_h⟩ := rLo3_le_rMid3_and_rHi3 ht1
      simp only [add_zero, pow_one]
      have hbd : rLo3 t ≤ statSyracuseDensity 3 c α 1 r / statSyracuseDensity 3 c α 0 (r % 3) ∧
          statSyracuseDensity 3 c α 1 r / statSyracuseDensity 3 c α 0 (r % 3) ≤ max (rMid3 t) (rHi3 t) := by
        rcases statSyracuseDensity_three_alpha_level1_ratio_mem hc hα hr with h | h | h <;> rw [h]
        · exact ⟨le_rfl, hlo_m.trans (le_max_left _ _)⟩
        · exact ⟨hlo_m, le_max_left _ _⟩
        · exact ⟨hlo_h, le_max_right _ _⟩
      exact ⟨(le_div_iff₀ hh0_pos).mp hbd.1, (div_le_iff₀ hh0_pos).mp hbd.2⟩
  | succ M ih =>
      intro r hr
      have hlo := statSyracuseDensity_step_ratio_lower_one_step (p := 3) (B := 1 + M) (k := 1)
        (c := c) (α := α) (c_lo := rLo3 t) hp (by decide) hc (by omega) le_rfl hα
        (fun w hw => by simpa [show 1 + M + 1 - 1 = M + 1 by omega, show 1 + M - 1 = M by omega] using (ih w hw).1)
        r (by simpa [show 1 + M + 1 + 1 = 1 + (M + 1) + 1 by omega] using hr)
      have hhi := statSyracuseDensity_step_ratio_upper_one_step (p := 3) (B := 1 + M) (k := 1)
        (c := c) (α := α) (c_hi := max (rMid3 t) (rHi3 t)) hp (by decide) hc (by omega) le_rfl hα
        (fun w hw => by simpa [show 1 + M + 1 - 1 = M + 1 by omega, show 1 + M - 1 = M by omega] using (ih w hw).2)
        r (by simpa [show 1 + M + 1 + 1 = 1 + (M + 1) + 1 by omega] using hr)
      simp only [show 1 + M = M + 1 by omega] at hlo hhi
      rw [show r % 3 ^ (M + 1 + 1) = r % 3 ^ (1 + (M + 1)) by rw [show M + 1 + 1 = 1 + (M + 1) by omega]] at hlo hhi
      exact ⟨hlo, hhi⟩

/-- **S1-A (`p = 3`, all `3 ∤ c`, all `α ∈ (0, 1]`):** Uniform `[2/7, 11/7]` Tree-Doubling sandwich. -/
theorem statSyracuseDensity_three_unit_alpha_tree_doubling_sandwich {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
      (2 / 7 : ℝ) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) ≤
        statSyracuseDensity 3 c α (M + 1) r ∧
      statSyracuseDensity 3 c α (M + 1) r ≤
        (11 / 7 : ℝ) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) := by
  intro M r hr
  have ht1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
  have ht2 : (2 : ℝ) ^ α ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have hnn : 0 ≤ statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) :=
    statSyracuseDensity_nonneg_on (by decide) hα0 (mod_pow_mem_coprimeModP (by decide) (by omega : 1 ≤ 1 + M) hr)
  obtain ⟨hs_lo, hs_hi⟩ := statSyracuseDensity_three_alpha_tree_doubling_sandwich hc hα0 M r hr
  exact ⟨(mul_le_mul_of_nonneg_right (rLo3_ge_two_sevenths ht1 ht2) hnn).trans hs_lo,
    hs_hi.trans (mul_le_mul_of_nonneg_right (max_le rMid3_le_eleven_sevenths (rHi3_le_eleven_sevenths ht1 ht2)) hnn)⟩

end

end CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase

-- APAF Bioinformatics | KrasikovAllAlphaTreeDoublingBase.lean | Approved | 2026-12-26
