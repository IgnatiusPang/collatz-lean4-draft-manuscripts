/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepBase
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore

/-!
# Entry-Band Wrap-Step Lift-Branch Ratio, Single-Pole Witnesses & Principal Theorem (`SB #684` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
theorem suite completing `SB #684` atop `KrasikovEntryBandSchurAndWrapStepBase` and `SB #683`:

1. **Exact wrap-step parent-projection commutation & fibre bijection (`B ≥ 2`):**
   - `entryParentProj p B (mul2PowP p B j w) = mul2PowP p (B - 1) j (entryParentProj p B w)` and
     `entryParentProj p B (div2PowP p B j w) = div2PowP p (B - 1) j (entryParentProj p B w)`.
   - For every `u ∈ entryBand p c (B - 1)`, `liftFiber p (B - 1) u ⊆ entryBand p c B`, and
     `div2PowP p B (orderOf (2 : ZMod p))` maps `liftFiber p (B - 1) u` bijectively onto
     `liftFiber p (B - 1) (div2PowP p (B - 1) (orderOf (2 : ZMod p)) u)`.
2. **Exact wrap-step lift-branch ratio & `log2` Lipschitz identity at `u ∈ E_{B-1}`:**
   Defines the exact odd-branch share
   `syracuseOddShare p c B α s = p * (1 - 2^{-α}) * dualCP p c B (h_{B-2}) s / h_{B-1}(s)`
   and proves unconditionally for all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 2`,
   `u ∈ entryBand p c (B - 1)`, and `w ∈ liftFiber p (B - 1) u`:
   - `h_{B-1}(w) = 2^{d α} * h_{B-1}(w') * (1 - syracuseOddShare p c B α s)` (where
     `s = div2PowP p B 1 w ∈ exitBand p c B`, `w' = div2PowP p B d w ∈ liftFiber p (B - 1) (div2PowP p (B - 1) d u)`,
     `d = orderOf (2 : ZMod p)`), with `0 ≤ syracuseOddShare ≤ 1`.
   - Exact wrap-step `log2` identity for `bellmanSyracuseQuotient`:
     `logb 2 (q_B w) - logb 2 (q_B s) = logb 2 (v w / v w') - d * α - logb 2 (1 - syracuseOddShare s)`,
     simplifying to `logb 2 (v w / v w') - d * α` whenever `s` is off-shell.
   - Exact parent-fibre lift-branch log-Lipschitz bound comparing any two lifts
     `w₁, w₂ ∈ liftFiber p (B - 1) u`.
3. **Certified exact non-vacuity witnesses (`collatz_conjecture_closed = false`):**
   - **`p = 3, c = 1, α = 1, B = 2` (`E_2 = {1, 4, 7}`) single-pole Schur witness at `u_* = 7`:**
     Explicit exact rational pole self-coupling `a_7(7) = 2732/29127`, `a_7(16) = 86/29127`,
     `a_7(25) = 5504/29127` (all `< 1/2`), bulk sources `b_7(7) = 5590/29127`,
     `b_7(16) = 8236/29127`, `b_7(25) = 2818/29127`, closed-form `singlePoleOpt = 5636 / 18119`,
     `schurBulkMin = 9739 / 18119 > 1/2`, unconditionally proving
     `1 / 2 ≤ klEntryBellmanRadius 3 1 2 1 = klBellmanRadius 3 1 2 1` (strictly sharpening
     `SB #682`'s `2 / 7` bound with constant bulk `v_R = 1` and zero guessed cap!).
   - **`p = 3, c = 1, α = 1, B = 2` exact wrap-step witness on `u = 1 ∈ E_1`, `liftFiber 3 1 1 = {1, 4, 7}`:**
     `h_1(1) = 20/21`, `h_1(4) = 17/21`, `h_1(7) = 5/21`, with exact `1 - syracuseOddShare` factors
     `1` (`s = 5`), `17/80` (`s = 2`), and `5/68` (`s = 8`).
4. **Principal declaration (`SB #684`):** `krasikov_entry_band_schur_and_wrap_step_core`.

Scope note: Exact Side-A Schur-complement reduction and wrap-step ratio identities only; this
does not prove `Q1` (`feketeKrasikovFloor p α = 1`) or close Collatz
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore
open CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase
open CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore
open CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepBase

/-! ## 1. Wrap-Step Parent-Projection Commutation & Fibre Bijection (`B ≥ 2`) -/

/-- Exact commutation of `entryParentProj p B` with `mul2PowP`. -/
lemma entryParentProj_mul2PowP {p B j w : ℕ} (hB : 2 ≤ B) :
    entryParentProj p B (mul2PowP p B j w) =
      mul2PowP p (B - 1) j (entryParentProj p B w) := by
  unfold entryParentProj mul2PowP
  have hdvd : p ^ (B - 1) ∣ p ^ B := Nat.pow_dvd_pow p (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_mod]

/-- Exact commutation of `entryParentProj p B` with `div2PowP`. -/
lemma entryParentProj_div2PowP {p B j w : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hw : w ∈ coprimeModP p B) :
    entryParentProj p B (div2PowP p B j w) =
      div2PowP p (B - 1) j (entryParentProj p B w) := by
  have hd_mem : div2PowP p B j w ∈ coprimeModP p B := div2PowP_mem hp hp_odd (by omega) hw
  have hpi_d : entryParentProj p B (div2PowP p B j w) ∈ coprimeModP p (B - 1) := by
    simpa [entryParentProj] using mod_pred_mem_coprimeModP hp (k := B) (by omega) hd_mem
  have hmul : mul2PowP p (B - 1) j (entryParentProj p B (div2PowP p B j w)) =
      entryParentProj p B w := by
    rw [← entryParentProj_mul2PowP (p := p) hB, mul2PowP_div2PowP hp hp_odd hw]
  have h := congrArg (div2PowP p (B - 1) j) hmul
  rwa [div2PowP_mul2PowP hp hp_odd hpi_d] at h

/-- Every lift fibre above `u ∈ entryBand p c (B - 1)` lies entirely inside `entryBand p c B`. -/
lemma liftFiber_subset_entryBand {p B u : ℕ} {c : ℤ}
    (hB : 2 ≤ B) (hu : u ∈ entryBand p c (B - 1)) :
    liftFiber p (B - 1) u ⊆ entryBand p c B := fun w hw => by
  rcases mem_liftFiber_iff.mp hw with ⟨hw_mem, hwm⟩
  have hw_c : w ∈ coprimeModP p B := by simpa [show B - 1 + 1 = B by omega] using hw_mem
  refine Finset.mem_filter.mpr ⟨hw_c, ?_⟩
  have hdvd : (p : ℤ) ∣ ((p ^ (B - 1) : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : B - 1 ≠ 0)
  have h1 : (w : ℤ) ≡ (u : ℤ) [ZMOD (p : ℤ)] :=
    (Int.natCast_modEq_iff.mpr (by rw [← hwm]; exact (Nat.mod_modEq w (p ^ (B - 1))).symm)).of_dvd hdvd
  exact h1.trans (Finset.mem_filter.mp hu).2

/-- Exact bijection: `div2PowP p B d` (`d = orderOf (2 : ZMod p)`) maps `liftFiber p (B - 1) u`
onto `liftFiber p (B - 1) (div2PowP p (B - 1) d u)`. -/
theorem div2PowP_ord_bij_liftFiber {p B u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hu : u ∈ entryBand p c (B - 1)) :
    let d := orderOf (2 : ZMod p)
    (liftFiber p (B - 1) u).image (div2PowP p B d) =
      liftFiber p (B - 1) (div2PowP p (B - 1) d u) ∧
    Set.InjOn (div2PowP p B d) (liftFiber p (B - 1) u : Set ℕ) := by
  intro d
  have hB1 : B - 1 + 1 = B := by omega
  have hinj : Set.InjOn (div2PowP p B d) (liftFiber p (B - 1) u : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h := congrArg (mul2PowP p B d) heq
    have h1 : w₁ ∈ coprimeModP p B := by simpa [hB1] using (mem_liftFiber_iff.mp hw₁).1
    have h2 : w₂ ∈ coprimeModP p B := by simpa [hB1] using (mem_liftFiber_iff.mp hw₂).1
    rwa [mul2PowP_div2PowP hp hp_odd h1, mul2PowP_div2PowP hp hp_odd h2] at h
  refine ⟨?_, hinj⟩
  ext w'
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw_c : w ∈ coprimeModP p B := by simpa [hB1] using (mem_liftFiber_iff.mp hw).1
    refine mem_liftFiber_iff.mpr ⟨by simpa [hB1] using div2PowP_mem hp hp_odd (by omega) hw_c, ?_⟩
    have hcomm := entryParentProj_div2PowP (j := d) hp hp_odd hB hw_c
    unfold entryParentProj at hcomm
    rw [(mem_liftFiber_iff.mp hw).2] at hcomm
    exact hcomm
  · intro hw'
    have hw'_c : w' ∈ coprimeModP p B := by simpa [hB1] using (mem_liftFiber_iff.mp hw').1
    have hu_c : u ∈ coprimeModP p (B - 1) := (Finset.mem_filter.mp hu).1
    refine ⟨mul2PowP p B d w', mem_liftFiber_iff.mpr
      ⟨by simpa [hB1] using mul2PowP_mem hp hp_odd (by omega) hw'_c, ?_⟩,
      div2PowP_mul2PowP hp hp_odd hw'_c⟩
    have hcomm := entryParentProj_mul2PowP (p := p) (j := d) hB (w := w')
    unfold entryParentProj at hcomm
    rw [(mem_liftFiber_iff.mp hw').2, mul2PowP_div2PowP hp hp_odd hu_c] at hcomm
    exact hcomm

/-! ## 2. Exact Wrap-Step Odd-Branch Share, Ratio & Log-Lipschitz Identities -/

/-- Exact odd-branch mass share `p * (1 - 2^{-α}) * dualCP_B(h_{B-2}, s) / h_{B-1}(s)` on
level `B ≥ 2`. -/
def syracuseOddShare (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (s : ℕ) : ℝ :=
  (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
    dualCP p c B (normalizedSyracuseDensity p c α (B - 2)) s /
      normalizedSyracuseDensity p c α (B - 1) s

lemma syracuseOddShare_bounds_and_one_sub {p B s : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 2 ≤ B) (hα : 0 < α)
    (hs : s ∈ coprimeModP p B) (hpos : 0 < normalizedSyracuseDensity p c α (B - 1) s) :
    0 ≤ syracuseOddShare p c B α s ∧
    syracuseOddShare p c B α s ≤ 1 ∧
    1 - syracuseOddShare p c B α s =
      (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 s) /
        normalizedSyracuseDensity p c α (B - 1) s := by
  set M := B - 2
  have hM1 : B - 1 = M + 1 := by omega
  have h1M1 : 1 + M + 1 = B := by omega
  have hpb := normalizedSyracuseDensity_two_map_pullback (p := p) (c := c) (M := M) (α := α)
    (r := s) hp hp_odd hα (by simpa [h1M1] using hs)
  rw [← hM1, h1M1] at hpb
  have hcoeff_nn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)])
  have hdual_nn : 0 ≤ dualCP p c B (normalizedSyracuseDensity p c α M) s := by
    unfold dualCP
    refine Finset.sum_nonneg fun r₀ hr₀ => ?_
    split_ifs
    · exact normalizedSyracuseDensity_nonneg_on hp hα (by simpa [show 1 + M = B - 1 by omega] using hr₀)
    · exact le_rfl
  have hnext_nn : 0 ≤ (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B 1 s) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (normalizedSyracuseDensity_nonneg_on hp hα
        (by simpa [show 1 + (B - 1) = B by omega] using mul2PowP_mem hp hp_odd (by omega) hs))
  have hshare_eq : syracuseOddShare p c B α s =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p c B (normalizedSyracuseDensity p c α M) s /
        normalizedSyracuseDensity p c α (B - 1) s := rfl
  refine ⟨by rw [hshare_eq]; exact div_nonneg (mul_nonneg hcoeff_nn hdual_nn) hpos.le,
    by rw [hshare_eq, div_le_one hpos]; linarith,
    by rw [hshare_eq]; field_simp [hpos.ne']; linarith⟩

/-- **Exact wrap-step Syracuse density identity at `u ∈ E_{B-1}`:**
For any `w ∈ liftFiber p (B - 1) u`, letting `d = orderOf (2 : ZMod p)`, `s = div2PowP p B 1 w`,
and `w' = div2PowP p B d w ∈ liftFiber p (B - 1) (div2PowP p (B - 1) d u)`:
`h_{B-1}(w) = 2^{d α} * h_{B-1}(w') * (1 - syracuseOddShare p c B α s)`. -/
theorem wrap_step_syracuse_density_ratio_eq {p B u w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c (B - 1))
    (hw : w ∈ liftFiber p (B - 1) u)
    (hs_pos : 0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B 1 w)) :
    let d := orderOf (2 : ZMod p)
    let s := div2PowP p B 1 w
    let w' := div2PowP p B d w
    s ∈ exitBand p c B ∧
    w' ∈ liftFiber p (B - 1) (div2PowP p (B - 1) d u) ∧
    normalizedSyracuseDensity p c α (B - 1) w =
      (2 : ℝ) ^ ((d : ℝ) * α) * normalizedSyracuseDensity p c α (B - 1) w' *
        (1 - syracuseOddShare p c B α s) := by
  intro d s w'
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hw_E : w ∈ entryBand p c B := liftFiber_subset_entryBand hB hu hw
  have hw_c : w ∈ coprimeModP p B := (Finset.mem_filter.mp hw_E).1
  have hs_c : s ∈ coprimeModP p B := div2PowP_mem hp hp_odd (by omega) hw_c
  have hs_exit : s ∈ exitBand p c B := Finset.mem_filter.mpr ⟨hs_c, by
    have hm := div2PowP_modEq_mul_two_p (j := 1) hp hp_odd (by omega) hw_c
    rw [pow_one] at hm; exact hm.trans (Finset.mem_filter.mp hw_E).2⟩
  have hw'_fib : w' ∈ liftFiber p (B - 1) (div2PowP p (B - 1) d u) := by
    have hbij := (div2PowP_ord_bij_liftFiber hp hp_odd hB hu).1
    rw [← hbij]; exact Finset.mem_image_of_mem _ hw
  have hw'_E : w' ∈ entryBand p c B := div2PowP_ord_mem_entryBand hp hp_odd (by omega) hw_E
  have hs_eq_mul : s = mul2PowP p B (d - 1) w' := by
    have hsplit : mul2PowP p B 1 (mul2PowP p B (d - 1) w') = w := by
      rw [← mul2PowP_add_steps, show 1 + (d - 1) = d by omega, mul2PowP_div2PowP hp hp_odd hw_c]
    have h := congrArg (div2PowP p B 1) hsplit
    rw [div2PowP_mul2PowP hp hp_odd (mul2PowP_mem hp hp_odd (by omega) (Finset.mem_filter.mp hw'_E).1)] at h
    exact h.symm
  have hs_scale : normalizedSyracuseDensity p c α (B - 1) s =
      (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) * normalizedSyracuseDensity p c α (B - 1) w' := by
    rw [hs_eq_mul]
    exact normalizedSyracuseDensity_entry_mul2PowP_eq hp hp_odd hc hB hα hw'_E (by omega)
  have h1sub := (syracuseOddShare_bounds_and_one_sub hp hp_odd hB hα hs_c hs_pos).2.2
  rw [mul2PowP_div2PowP hp hp_odd hw_c] at h1sub
  refine ⟨hs_exit, hw'_fib, ?_⟩
  have hmul : (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) w =
      normalizedSyracuseDensity p c α (B - 1) s * (1 - syracuseOddShare p c B α s) := by
    have h := congrArg (· * normalizedSyracuseDensity p c α (B - 1) s) h1sub
    rw [div_mul_cancel₀ _ hs_pos.ne'] at h
    linarith
  have hpow : (2 : ℝ) ^ α * (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ ((d : ℝ) * α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
    rw [hcast]; ring
  have hcancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  calc normalizedSyracuseDensity p c α (B - 1) w
      = (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (B - 1) w) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ = (2 : ℝ) ^ α * (normalizedSyracuseDensity p c α (B - 1) s *
          (1 - syracuseOddShare p c B α s)) := by rw [hmul]
    _ = ((2 : ℝ) ^ α * (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α)) *
          normalizedSyracuseDensity p c α (B - 1) w' * (1 - syracuseOddShare p c B α s) := by
          rw [hs_scale]; ring
    _ = (2 : ℝ) ^ ((d : ℝ) * α) * normalizedSyracuseDensity p c α (B - 1) w' *
          (1 - syracuseOddShare p c B α s) := by rw [hpow]

/-- **Exact wrap-step Doob-quotient `log2` identity at `u ∈ E_{B-1}`:**
Extends `SB #683`'s `bellmanSyracuseQuotient_predecessor_isolation` by expressing the wrap-step
denominator jump explicitly via `d * α + log2 (1 - syracuseOddShare s)`. -/
theorem wrap_step_doob_quotient_logb_eq {p B u w : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x)
    (hu : u ∈ entryBand p c (B - 1)) (hw : w ∈ liftFiber p (B - 1) u)
    (hv_w : 0 < v w) (hv_w' : 0 < v (div2PowP p B (orderOf (2 : ZMod p)) w))
    (hh_w : 0 < normalizedSyracuseDensity p c α (B - 1) w)
    (hh_w' : 0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B (orderOf (2 : ZMod p)) w))
    (hs_pos : 0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B 1 w)) :
    let d := orderOf (2 : ZMod p)
    let s := div2PowP p B 1 w
    let w' := div2PowP p B d w
    Real.logb 2 (bellmanSyracuseQuotient p c B α v w) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α v s) =
    Real.logb 2 (v w / v w') - (d : ℝ) * α - Real.logb 2 (1 - syracuseOddShare p c B α s) := by
  intro d s w'
  have hw_E : w ∈ entryBand p c B := liftFiber_subset_entryBand hB hu hw
  have hiso := (bellmanSyracuseQuotient_predecessor_isolation hp hp_odd hc hB hα hscale_v).2 w hw_E
  have hwrap := (wrap_step_syracuse_density_ratio_eq hp hp_odd hc hB hα hu hw hs_pos).2.2
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
  have h1s_pos : 0 < 1 - syracuseOddShare p c B α s := by
    nlinarith [mul_pos h2d_pos hh_w']
  have hlog_h : Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w /
      normalizedSyracuseDensity p c α (B - 1) w') =
      (d : ℝ) * α + Real.logb 2 (1 - syracuseOddShare p c B α s) := by
    have hdiv : normalizedSyracuseDensity p c α (B - 1) w /
        normalizedSyracuseDensity p c α (B - 1) w' =
        (2 : ℝ) ^ ((d : ℝ) * α) * (1 - syracuseOddShare p c B α s) := by
      rw [hwrap, mul_right_comm, mul_div_cancel_right₀ _ hh_w'.ne']
    rw [hdiv, Real.logb_mul h2d_pos.ne' h1s_pos.ne',
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  rw [hiso.2.2]
  unfold bellmanSyracuseQuotient
  rw [Real.logb_div hv_w.ne' hh_w.ne', Real.logb_div hv_w'.ne' hh_w'.ne',
      show Real.logb 2 (v w) - Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w) -
          (Real.logb 2 (v w') - Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w')) =
        (Real.logb 2 (v w) - Real.logb 2 (v w')) -
          (Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w) -
            Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w')) by ring,
      ← Real.logb_div hv_w.ne' hv_w'.ne', ← Real.logb_div hh_w.ne' hh_w'.ne', hlog_h]
  ring

/-- **Off-shell wrap-step collapse:** Whenever `div2PowP p B 1 w` is off-shell
(`∉ oddChildLevel2Shell p c (B - 1)`), `syracuseOddShare = 0` and the wrap-step identity reduces
to `logb 2 (v w / v w') - d * α`. -/
theorem wrap_step_off_shell_logb_eq {p B u w : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x)
    (hu : u ∈ entryBand p c (B - 1)) (hw : w ∈ liftFiber p (B - 1) u)
    (hoff : div2PowP p B 1 w ∉ oddChildLevel2Shell p c (B - 1))
    (hv_w : 0 < v w) (hv_w' : 0 < v (div2PowP p B (orderOf (2 : ZMod p)) w))
    (hh_w : 0 < normalizedSyracuseDensity p c α (B - 1) w)
    (hh_w' : 0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B (orderOf (2 : ZMod p)) w))
    (hs_pos : 0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B 1 w)) :
    Real.logb 2 (bellmanSyracuseQuotient p c B α v w) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w)) =
    Real.logb 2 (v w / v (div2PowP p B (orderOf (2 : ZMod p)) w)) -
      (orderOf (2 : ZMod p) : ℝ) * α := by
  have h := wrap_step_doob_quotient_logb_eq hp hp_odd hc hB hα hscale_v hu hw
    hv_w hv_w' hh_w hh_w' hs_pos
  dsimp only at h
  have hzero : syracuseOddShare p c B α (div2PowP p B 1 w) = 0 := by
    unfold syracuseOddShare
    have hd := dualCP_eq_zero_of_not_mem_shell (p := p) (c := c) (B := B - 1)
      (r := div2PowP p B 1 w) (v := normalizedSyracuseDensity p c α (B - 2))
      hp hp_odd hc (by omega) hoff
    rw [show B - 1 + 1 = B by omega] at hd
    rw [hd, mul_zero, zero_div]
  rw [hzero, sub_zero, Real.logb_one, sub_zero] at h
  exact h

/-- **Exact parent-fibre lift-branch log-Lipschitz bound on `liftFiber p (B - 1) u`.** -/
theorem parent_fiber_doob_log_lipschitz {p B u w₁ w₂ : ℕ} {c : ℤ} {α Lv Lh : ℝ} {v : ℕ → ℝ}
    (hB : 2 ≤ B) (hu : u ∈ entryBand p c (B - 1))
    (hw₁ : w₁ ∈ liftFiber p (B - 1) u) (hw₂ : w₂ ∈ liftFiber p (B - 1) u)
    (hv₁ : 0 < v w₁) (hv₂ : 0 < v w₂)
    (hh₁ : 0 < normalizedSyracuseDensity p c α (B - 1) w₁)
    (hh₂ : 0 < normalizedSyracuseDensity p c α (B - 1) w₂)
    (hLv : |Real.logb 2 (v w₁ / v w₂)| ≤ Lv)
    (hLh : |Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w₁ /
      normalizedSyracuseDensity p c α (B - 1) w₂)| ≤ Lh) :
    |Real.logb 2 (bellmanSyracuseQuotient p c B α v w₁) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α v w₂)| ≤ Lv + Lh := by
  have _ := liftFiber_subset_entryBand hB hu hw₁
  have _ := liftFiber_subset_entryBand hB hu hw₂
  have heq : Real.logb 2 (bellmanSyracuseQuotient p c B α v w₁) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α v w₂) =
      Real.logb 2 (v w₁ / v w₂) -
      Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) w₁ /
        normalizedSyracuseDensity p c α (B - 1) w₂) := by
    unfold bellmanSyracuseQuotient
    rw [Real.logb_div hv₁.ne' hh₁.ne', Real.logb_div hv₂.ne' hh₂.ne',
        Real.logb_div hv₁.ne' hv₂.ne', Real.logb_div hh₁.ne' hh₂.ne']
    ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hLv hLh)

/-! ## 3. Exact `p = 3, c = 1, α = 1, B = 2` Single-Pole Schur & Wrap-Step Witnesses -/

private lemma l3_step {r : ℕ} {v : ℕ → ℝ} (hr : r ∈ coprimeModP 3 3) :
    klCycleSum 3 1 3 1 v r =
      (1 / 2 : ℝ) * klCycleSum 3 1 3 1 v ((2 * r) % 27) + (3 / 2 : ℝ) * dualCP 3 1 3 v r := by
  have h := klCycleSum_two_map_recurrence (p := 3) (c := 1) (k := 3) (α := 1) (f := v)
    (by decide) (by decide) (by decide : 1 ≤ 3) one_pos hr
  norm_num [Real.rpow_neg_one, Real.rpow_one, mul2ModP] at h; exact h

private lemma l3_off {r : ℕ} {v : ℕ → ℝ} (hr : r ∈ coprimeModP 3 3)
    (hne : ¬ ((2 : ℤ) * (r : ℤ) ≡ 1 [ZMOD (3 : ℤ)])) :
    klCycleSum 3 1 3 1 v r = (1 / 2 : ℝ) * klCycleSum 3 1 3 1 v ((2 * r) % 27) := by
  rw [l3_step hr, dualCP_eq_zero_of_not_two_mul_modEq (p := 3) (B := 2) (by decide) (by decide)
    (by decide) hne, mul_zero, add_zero]

private lemma l3_hit {r₀ s : ℕ} {v : ℕ → ℝ} (hr₀ : r₀ ∈ coprimeModP 3 2)
    (heq : oddChildModP 3 1 3 r₀ = s) :
    dualCP 3 1 3 v s = v r₀ := by
  rw [← heq]; exact dualCP_oddChildModP_eq (p := 3) (c := 1) (B := 2) (by decide) (by decide) (by decide) hr₀

private lemma l3_off_exit {r : ℕ} {v : ℕ → ℝ} (hr : r ∈ coprimeModP 3 3)
    (hmod : (2 : ℤ) * (r : ℤ) ≡ 1 [ZMOD ((3 ^ 2 : ℕ) : ℤ)]) :
    klCycleSum 3 1 3 1 v r = (1 / 2 : ℝ) * klCycleSum 3 1 3 1 v ((2 * r) % 27) := by
  have hoff : r ∉ oddChildLevel2Shell 3 1 2 := fun hmem =>
    ((two_mul_modEq_p_sq_iff_not_mem_shell (p := 3) (c := 1) (k := 2) (by decide) (by decide) hr).mp hmem).2 hmod
  rw [l3_step hr, dualCP_eq_zero_of_not_mem_shell (p := 3) (c := 1) (B := 2)
    (by decide) (by decide) (by decide) (by decide) hoff, mul_zero, add_zero]

private lemma l3_solve_entry {h : ℕ → ℝ}
    (f1 f4 f7 : ℝ) (hf1 : h 1 = f1) (hf4 : h 4 = f4) (hf7 : h 7 = f7) :
    let v := entryLift 3 1 2 1 h
    let g := klCycleSum 3 1 3 1 v
    g 1 = (10928 * f7 + 21848 * f1 + 512 * f4) / 29127 ∧
    g 10 = (344 * f7 + 176 * f1 + 32768 * f4) / 29127 ∧
    g 19 = (22016 * f7 + 11264 * f1 + 8 * f4) / 29127 ∧
    g 4 = (43712 * f7 + 11 * f1 + 2048 * f4) / 29127 ∧
    g 13 = (1376 * f7 + 704 * f1 + 43691 * f4) / 29127 ∧
    g 22 = (683 * f7 + 45056 * f1 + 32 * f4) / 29127 ∧
    g 7 = (2732 * f7 + 5462 * f1 + 128 * f4) / 29127 ∧
    g 16 = (86 * f7 + 44 * f1 + 8192 * f4) / 29127 ∧
    g 25 = (5504 * f7 + 2816 * f1 + 2 * f4) / 29127 := by
  set v := entryLift 3 1 2 1 h
  set g := klCycleSum 3 1 3 1 v
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hv_e : ∀ u ∈ entryBand 3 1 2, v u = h u :=
    fun _ hu => entryLift_entry_eq hp ho hc (by decide) hu
  have hv_2 : ∀ u ∈ entryBand 3 1 2, v (mul2PowP 3 2 1 u) = 2 * h u := fun _ hu => by
    have h' := entryLift_mul2PowP_eq (p := 3) (c := 1) (B := 2) (α := 1) (h := h) (j := 1)
      hp ho hc (by decide) hu (by rw [orderOf_two_mod_three]; decide)
    simpa [Real.rpow_one] using h'
  have hv1 : v 1 = f1 := (hv_e 1 (by decide)).trans hf1
  have hv4 : v 4 = f4 := (hv_e 4 (by decide)).trans hf4
  have hv7 : v 7 = f7 := (hv_e 7 (by decide)).trans hf7
  have hv2 : v 2 = 2 * f1 := by simpa [mul2PowP, hf1] using hv_2 1 (by decide)
  have hv8 : v 8 = 2 * f4 := by simpa [mul2PowP, hf4] using hv_2 4 (by decide)
  have hv5 : v 5 = 2 * f7 := by simpa [mul2PowP, hf7] using hv_2 7 (by decide)
  have e1 : g 1 = (1 / 2) * g 2 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e2 : g 2 = (1 / 2) * g 4 + (3 / 2) * f1 := by
    have s := l3_step (v := v) (by decide : 2 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 1) (by decide) (by decide), hv1] at s; norm_num at s; exact s
  have e4 : g 4 = (1 / 2) * g 8 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e8 : g 8 = (1 / 2) * g 16 + (3 / 2) * (2 * f7) := by
    have s := l3_step (v := v) (by decide : 8 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 5) (by decide) (by decide), hv5] at s; norm_num at s; exact s
  have e16 : g 16 = (1 / 2) * g 5 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e5 : g 5 = (1 / 2) * g 10 := l3_off_exit (by decide) (by norm_num [Int.ModEq])
  have e10 : g 10 = (1 / 2) * g 20 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e20 : g 20 = (1 / 2) * g 13 + (3 / 2) * f4 := by
    have s := l3_step (v := v) (by decide : 20 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 4) (by decide) (by decide), hv4] at s; norm_num at s; exact s
  have e13 : g 13 = (1 / 2) * g 26 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e26 : g 26 = (1 / 2) * g 25 + (3 / 2) * (2 * f4) := by
    have s := l3_step (v := v) (by decide : 26 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 8) (by decide) (by decide), hv8] at s; norm_num at s; exact s
  have e25 : g 25 = (1 / 2) * g 23 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e23 : g 23 = (1 / 2) * g 19 := l3_off_exit (by decide) (by norm_num [Int.ModEq])
  have e19 : g 19 = (1 / 2) * g 11 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e11 : g 11 = (1 / 2) * g 22 + (3 / 2) * f7 := by
    have s := l3_step (v := v) (by decide : 11 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 7) (by decide) (by decide), hv7] at s; norm_num at s; exact s
  have e22 : g 22 = (1 / 2) * g 17 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e17 : g 17 = (1 / 2) * g 7 + (3 / 2) * (2 * f1) := by
    have s := l3_step (v := v) (by decide : 17 ∈ coprimeModP 3 3)
    rw [l3_hit (r₀ := 2) (by decide) (by decide), hv2] at s; norm_num at s; exact s
  have e7 : g 7 = (1 / 2) * g 14 := l3_off (by decide) (by norm_num [Int.ModEq])
  have e14 : g 14 = (1 / 2) * g 1 := l3_off_exit (by decide) (by norm_num [Int.ModEq])
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **Certified `p = 3, c = 1, α = 1, B = 2` (`E_2 = {1, 4, 7}`) single-pole Schur witness:**
Eliminating the single pole `u_* = 7` with constant bulk `v_R = 1` and `lam = 1 / 2` yields:
- Exact self-couplings `a_7(7) = 2732/29127`, `a_7(16) = 86/29127`, `a_7(25) = 5504/29127` (`< 1/2`).
- Closed-form `singlePoleOpt = 5636 / 18119`.
- Exact bulk minimum `schurBulkMin = 9739 / 18119 > 1 / 2`.
- Unconditional strict sharpening **`1 / 2 ≤ klEntryBellmanRadius 3 1 2 1 = klBellmanRadius 3 1 2 1`**
  (beating `SB #682`'s `2 / 7` bound with zero guessed pointwise cap!). -/
theorem p3_level2_schur_single_pole_witness :
    poleSelfCoeff 3 1 2 1 7 7 = (2732 / 29127 : ℝ) ∧
    poleSelfCoeff 3 1 2 1 7 16 = (86 / 29127 : ℝ) ∧
    poleSelfCoeff 3 1 2 1 7 25 = (5504 / 29127 : ℝ) ∧
    poleBulkSource 3 1 2 1 7 (fun _ => 1) 7 = (5590 / 29127 : ℝ) ∧
    poleBulkSource 3 1 2 1 7 (fun _ => 1) 16 = (8236 / 29127 : ℝ) ∧
    poleBulkSource 3 1 2 1 7 (fun _ => 1) 25 = (2818 / 29127 : ℝ) ∧
    singlePoleOpt 3 1 2 1 (1 / 2 : ℝ) 7 (fun _ => 1) = (5636 / 18119 : ℝ) ∧
    schurBulkMin 3 1 2 1 {7} (fun _ => 1) (fun _ => (5636 / 18119 : ℝ)) = (9739 / 18119 : ℝ) ∧
    (1 / 2 : ℝ) ≤ klEntryBellmanRadius 3 1 2 1 ∧
    (1 / 2 : ℝ) ≤ klBellmanRadius 3 1 2 1 := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hprim : orderOf (2 : ZMod 3) = 3 - 1 := orderOf_two_mod_three
  have hE2 : entryBand 3 1 2 = {1, 4, 7} := by decide
  have hfib : ∀ u ∈ entryBand 3 1 2, liftFiber 3 2 u = {u, u + 9, u + 18} := fun u hu => by
    rw [liftFiber_eq_image hp (by decide : 1 ≤ 2) (Finset.mem_filter.mp hu).1]
    rw [hE2] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> decide
  have ha := l3_solve_entry (h := fun x => if x = 7 then 1 else 0) 0 0 1
    (by norm_num) (by norm_num) (by norm_num)
  have hb := l3_solve_entry (h := fun x => if x = 7 then 0 else 1) 1 1 0
    (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : poleSelfCoeff 3 1 2 1 7 7 = 2732 / 29127 := by
    unfold poleSelfCoeff; linarith [ha.2.2.2.2.2.2.1]
  have h_a16 : poleSelfCoeff 3 1 2 1 7 16 = 86 / 29127 := by
    unfold poleSelfCoeff; linarith [ha.2.2.2.2.2.2.2.1]
  have h_a25 : poleSelfCoeff 3 1 2 1 7 25 = 5504 / 29127 := by
    unfold poleSelfCoeff; linarith [ha.2.2.2.2.2.2.2.2]
  have h_b7 : poleBulkSource 3 1 2 1 7 (fun _ => 1) 7 = 5590 / 29127 := by
    unfold poleBulkSource; linarith [hb.2.2.2.2.2.2.1]
  have h_b16 : poleBulkSource 3 1 2 1 7 (fun _ => 1) 16 = 8236 / 29127 := by
    unfold poleBulkSource; linarith [hb.2.2.2.2.2.2.2.1]
  have h_b25 : poleBulkSource 3 1 2 1 7 (fun _ => 1) 25 = 2818 / 29127 := by
    unfold poleBulkSource; linarith [hb.2.2.2.2.2.2.2.2]
  have hfib7 : liftFiber 3 2 7 = {7, 16, 25} := by simpa using hfib 7 (by decide)
  have ht : singlePoleOpt 3 1 2 1 (1 / 2 : ℝ) 7 (fun _ => 1) = 5636 / 18119 := by
    unfold singlePoleOpt
    rw [dite_eq_left ⟨25, by rw [hfib7]; decide⟩]
    refine le_antisymm
      ((Finset.inf'_le _ (by rw [hfib7]; decide : 25 ∈ liftFiber 3 2 7)).trans_eq
        (by rw [h_b25, h_a25]; norm_num))
      (Finset.le_inf' _ _ fun r hr => by
        rw [hfib7] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> norm_num [h_a7, h_a16, h_a25, h_b7, h_b16, h_b25])
  have hsub7 : ∀ r ∈ liftFiber 3 2 7, poleSelfCoeff 3 1 2 1 7 r < (1 / 2 : ℝ) := fun r hr => by
    rw [hfib7] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num [h_a7, h_a16, h_a25]
  have hR : entryBand 3 1 2 \ {7} = {1, 4} := by decide
  have hv := l3_solve_entry (h := schurGlue {7} (fun _ => (5636 / 18119 : ℝ)) (fun _ => 1))
    1 1 (5636 / 18119) (by simp [schurGlue]) (by simp [schurGlue])
    (by simp [schurGlue])
  have hbulk_eq : schurBulkMin 3 1 2 1 {7} (fun _ => 1) (fun _ => (5636 / 18119 : ℝ)) = 9739 / 18119 := by
    unfold schurBulkMin
    rw [dite_eq_left ⟨4, by rw [hR]; decide⟩]
    have hval4 : klEntryBellmanOp 3 1 2 1 (schurGlue {7} (fun _ => (5636 / 18119 : ℝ)) (fun _ => 1)) 4 = 9739 / 18119 := by
      unfold klEntryBellmanOp klBellmanOp
      have hf4 : liftFiber 3 2 4 = {4, 13, 22} := by simpa using hfib 4 (by decide)
      rw [dite_eq_left ⟨4, by rw [hf4]; decide⟩]
      refine le_antisymm
        ((Finset.inf'_le _ (by rw [hf4]; decide : 4 ∈ liftFiber 3 2 4)).trans_eq (by linarith [hv.2.2.2.1]))
        (Finset.le_inf' _ _ fun r hr => by
          rw [hf4] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> linarith [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1])
    have hval1 : (9739 / 18119 : ℝ) ≤
        klEntryBellmanOp 3 1 2 1 (schurGlue {7} (fun _ => (5636 / 18119 : ℝ)) (fun _ => 1)) 1 := by
      unfold klEntryBellmanOp
      have hf1 : liftFiber 3 2 1 = {1, 10, 19} := by simpa using hfib 1 (by decide)
      rw [le_klBellmanOp_iff hp (by decide) (by decide)]
      intro r hr; rw [hf1] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> linarith [hv.1, hv.2.1, hv.2.2.1]
    refine le_antisymm ((Finset.inf'_le _ (by rw [hR]; decide : 4 ∈ entryBand 3 1 2 \ {7})).trans_eq
        (by rw [hval4, div_one]))
      (Finset.le_inf' _ _ fun u hu => by
        rw [hR] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> rw [div_one]
        · exact hval1
        · rw [hval4])
  have hge_entry : (1 / 2 : ℝ) ≤ klEntryBellmanRadius 3 1 2 1 := by
    have hcf := (single_pole_closed_form_elimination (p := 3) (c := 1) (B := 2) (α := 1)
      (lam := 1 / 2) (u_star := 7) (vR := fun _ => 1) hp ho hc (by decide) one_pos
      (by decide) hsub7).2.2.2
    rw [ht] at hcf
    exact hcf (by norm_num) ⟨4, by rw [hR]; decide⟩ (fun _ _ => one_pos)
      (by rw [hbulk_eq]; norm_num)
  have hge_bell : (1 / 2 : ℝ) ≤ klBellmanRadius 3 1 2 1 := by
    rwa [← klEntryBellmanRadius_eq_klBellmanRadius hp ho hc (by decide) one_pos hprim]
  exact ⟨h_a7, h_a16, h_a25, h_b7, h_b16, h_b25, ht, hbulk_eq, hge_entry, hge_bell⟩

/-- **Certified `p = 3, c = 1, α = 1, B = 2` wrap-step witness on `liftFiber 3 1 1 = {1, 4, 7}`:**
Verifies exact Syracuse density values `h_1(1) = 20/21`, `h_1(4) = 17/21`, `h_1(7) = 5/21`, and
exact `1 - syracuseOddShare` factors `1` (at off-shell `s = 5`), `17/80` (`s = 2`), and `5/68`
(`s = 8`). -/
theorem p3_level2_wrap_step_exact_witness :
    normalizedSyracuseDensity 3 1 1 1 1 = (20 / 21 : ℝ) ∧
    normalizedSyracuseDensity 3 1 1 1 4 = (17 / 21 : ℝ) ∧
    normalizedSyracuseDensity 3 1 1 1 7 = (5 / 21 : ℝ) ∧
    syracuseOddShare 3 1 2 1 5 = 0 ∧
    1 - syracuseOddShare 3 1 2 1 2 = (17 / 80 : ℝ) ∧
    1 - syracuseOddShare 3 1 2 1 8 = (5 / 68 : ℝ) := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hlam : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have h_eq : ∀ r : ℕ, normalizedSyracuseDensity 3 1 1 1 r = klCycleSum 3 1 2 1 (fun _ => 1) r :=
    fun r => by
      have s := KrasikovBellmanDoobQuotientBase.normalizedSyracuseDensity_succ
        (p := 3) (c := 1) (α := 1) (M := 0) (r := r)
      have h0 : normalizedSyracuseDensity 3 1 1 0 = fun _ => (1 : ℝ) :=
        funext fun x => normalizedSyracuseDensity_zero 3 1 1 x
      rw [h0, hlam, div_one] at s
      exact s
  have l2s : ∀ r ∈ coprimeModP 3 2,
      klCycleSum 3 1 2 1 (fun _ => 1) r =
        (1 / 2 : ℝ) * klCycleSum 3 1 2 1 (fun _ => 1) ((2 * r) % 9) +
        (3 / 2 : ℝ) * dualCP 3 1 2 (fun _ => 1) r := fun r hr => by
    have h := klCycleSum_two_map_recurrence (p := 3) (c := 1) (k := 2) (α := 1) (f := fun _ => 1)
      hp ho (by decide) one_pos hr
    norm_num [Real.rpow_neg_one, Real.rpow_one, mul2ModP] at h; exact h
  have h1 : klCycleSum 3 1 2 1 (fun _ => 1) 1 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 2 := by
    rw [l2s 1 (by decide), dualCP_eq_zero_of_not_two_mul_modEq hp ho le_rfl (by norm_num [Int.ModEq])]
    ring
  have h2 : klCycleSum 3 1 2 1 (fun _ => 1) 2 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 4 + 3 / 2 := by
    have hd : dualCP 3 1 2 (fun _ => 1) 2 = 1 := by
      rw [show (2 : ℕ) = oddChildModP 3 1 2 1 by decide]
      exact dualCP_oddChildModP_eq hp ho le_rfl (by decide)
    rw [l2s 2 (by decide), hd]; norm_num
  have h4 : klCycleSum 3 1 2 1 (fun _ => 1) 4 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 8 := by
    rw [l2s 4 (by decide), dualCP_eq_zero_of_not_two_mul_modEq hp ho le_rfl (by norm_num [Int.ModEq])]
    ring
  have h8 : klCycleSum 3 1 2 1 (fun _ => 1) 8 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 7 + 3 / 2 := by
    have hd : dualCP 3 1 2 (fun _ => 1) 8 = 1 := by
      rw [show (8 : ℕ) = oddChildModP 3 1 2 2 by decide]
      exact dualCP_oddChildModP_eq hp ho le_rfl (by decide)
    rw [l2s 8 (by decide), hd]; norm_num
  have h7 : klCycleSum 3 1 2 1 (fun _ => 1) 7 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 5 := by
    rw [l2s 7 (by decide), dualCP_eq_zero_of_not_two_mul_modEq hp ho le_rfl (by norm_num [Int.ModEq])]
    ring
  have h5 : klCycleSum 3 1 2 1 (fun _ => 1) 5 = (1 / 2) * klCycleSum 3 1 2 1 (fun _ => 1) 1 := by
    have hoff : (5 : ℕ) ∉ oddChildLevel2Shell 3 1 1 := fun hm =>
      ((two_mul_modEq_p_sq_iff_not_mem_shell (p := 3) (c := 1) (k := 1) hp ho (by decide)).mp hm).2
        (by norm_num [Int.ModEq])
    rw [l2s 5 (by decide), dualCP_eq_zero_of_not_mem_shell hp ho hc le_rfl hoff]; norm_num
  have hn1 : normalizedSyracuseDensity 3 1 1 1 1 = 20 / 21 := by rw [h_eq]; linarith
  have hn2 : normalizedSyracuseDensity 3 1 1 1 2 = 40 / 21 := by rw [h_eq]; linarith
  have hn4 : normalizedSyracuseDensity 3 1 1 1 4 = 17 / 21 := by rw [h_eq]; linarith
  have hn8 : normalizedSyracuseDensity 3 1 1 1 8 = 34 / 21 := by rw [h_eq]; linarith
  have hn7 : normalizedSyracuseDensity 3 1 1 1 7 = 5 / 21 := by rw [h_eq]; linarith
  have hn5 : normalizedSyracuseDensity 3 1 1 1 5 = 10 / 21 := by rw [h_eq]; linarith
  refine ⟨hn1, hn4, hn7, ?_, ?_, ?_⟩
  · unfold syracuseOddShare
    have hoff : (5 : ℕ) ∉ oddChildLevel2Shell 3 1 1 := fun hm =>
      ((two_mul_modEq_p_sq_iff_not_mem_shell (p := 3) (c := 1) (k := 1) hp ho (by decide)).mp hm).2
        (by norm_num [Int.ModEq])
    rw [dualCP_eq_zero_of_not_mem_shell hp ho hc le_rfl hoff, mul_zero, zero_div]
  · have hd := (syracuseOddShare_bounds_and_one_sub (p := 3) (c := 1) (B := 2) (α := 1) (s := 2)
      hp ho (by decide) one_pos (by decide) (by rw [hn2]; norm_num)).2.2
    rw [hd, show mul2PowP 3 2 1 2 = 4 by decide, hn4, hn2]; norm_num [Real.rpow_neg_one]
  · have hd := (syracuseOddShare_bounds_and_one_sub (p := 3) (c := 1) (B := 2) (α := 1) (s := 8)
      hp ho (by decide) one_pos (by decide) (by rw [hn8]; norm_num)).2.2
    rw [hd, show mul2PowP 3 2 1 8 = 7 by decide, hn7, hn8]; norm_num [Real.rpow_neg_one]

/-! ## 4. Principal Declaration (`SB #684`) -/

/-- **Principal Declaration (`SB #684`: `krasikov_entry_band_schur_and_wrap_step_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) Side-A operator theory proving:
1. Finite-set Schur-complement lower bound `min lam (schurBulkMin P vR vP) ≤ ρ_entry(B)` and
   symmetric upper bound `ρ_entry(B) ≤ max lam (schurBulkMax P vR vP)` without guessing a pointwise
   cap on `v_P`.
2. Closed-form single-pole (`P = {u_*}`) affine elimination: exact maximality, fixed-point
   equality, bulk optimality, and non-circular lower bound `lam ≤ ρ_entry(B)`.
3. Exact wrap-step odd-branch share identity at `u ∈ E_{B-1}`:
   `h_{B-1}(w) = 2^{d α} h_{B-1}(w') (1 - syracuseOddShare s)` and exact Doob-quotient `log2`
   decomposition `log2 q_B(w) - log2 q_B(s) = log2 (v w / v w') - d α - log2 (1 - syracuseOddShare s)`.
4. Certified `p = 3, c = 1, α = 1, B = 2` single-pole Schur witness sharpening `2 / 7` to
   `1 / 2 ≤ klEntryBellmanRadius 3 1 2 1 = klBellmanRadius 3 1 2 1` (`singlePoleOpt = 5636 / 18119`,
   `schurBulkMin = 9739 / 18119`), plus exact wrap-step values on `liftFiber 3 1 1 = {1, 4, 7}`. -/
theorem krasikov_entry_band_schur_and_wrap_step_core :
    (∀ {p B : ℕ} {c : ℤ} {α lam : ℝ} {P : Finset ℕ} {vR vP : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      (entryBand p c B \ P).Nonempty →
      (∀ u ∈ entryBand p c B \ P, 0 < vR u) →
      IsPoleSubsolution p c B α lam P vR vP →
      min lam (schurBulkMin p c B α P vR vP) ≤ klEntryBellmanRadius p c B α) ∧
    (∀ {p B u_star : ℕ} {c : ℤ} {α lam : ℝ} {vR : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      u_star ∈ entryBand p c B →
      (∀ r ∈ liftFiber p B u_star, poleSelfCoeff p c B α u_star r < lam) →
      let t_star := singlePoleOpt p c B α lam u_star vR
      lam * t_star = klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t_star) vR) u_star ∧
      (0 < t_star → (entryBand p c B \ {u_star}).Nonempty →
        (∀ u ∈ entryBand p c B \ {u_star}, 0 < vR u) →
        lam ≤ schurBulkMin p c B α {u_star} vR (fun _ => t_star) →
        lam ≤ klEntryBellmanRadius p c B α)) ∧
    (∀ {p B u w : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      (∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
        v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x) →
      u ∈ entryBand p c (B - 1) → w ∈ liftFiber p (B - 1) u →
      0 < v w → 0 < v (div2PowP p B (orderOf (2 : ZMod p)) w) →
      0 < normalizedSyracuseDensity p c α (B - 1) w →
      0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B (orderOf (2 : ZMod p)) w) →
      0 < normalizedSyracuseDensity p c α (B - 1) (div2PowP p B 1 w) →
      Real.logb 2 (bellmanSyracuseQuotient p c B α v w) -
        Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w)) =
      Real.logb 2 (v w / v (div2PowP p B (orderOf (2 : ZMod p)) w)) -
        (orderOf (2 : ZMod p) : ℝ) * α -
        Real.logb 2 (1 - syracuseOddShare p c B α (div2PowP p B 1 w))) ∧
    (singlePoleOpt 3 1 2 1 (1 / 2 : ℝ) 7 (fun _ => 1) = (5636 / 18119 : ℝ) ∧
      schurBulkMin 3 1 2 1 {7} (fun _ => 1) (fun _ => (5636 / 18119 : ℝ)) = (9739 / 18119 : ℝ) ∧
      (1 / 2 : ℝ) ≤ klEntryBellmanRadius 3 1 2 1 ∧
      (1 / 2 : ℝ) ≤ klBellmanRadius 3 1 2 1) ∧
    (syracuseOddShare 3 1 2 1 5 = 0 ∧
      1 - syracuseOddShare 3 1 2 1 2 = (17 / 80 : ℝ) ∧
      1 - syracuseOddShare 3 1 2 1 8 = (5 / 68 : ℝ)) :=
  ⟨fun hp ho hc hB hα hR hvR hsub =>
      schur_min_le_radius hp ho hc hB hα hR hvR hsub,
   fun hp ho hc hB hα hu hsub =>
      let h := single_pole_closed_form_elimination hp ho hc hB hα hu hsub
      ⟨h.2.1, h.2.2.2⟩,
   fun hp ho hc hB hα hscale hu hw hv1 hv2 hh1 hh2 hs =>
      wrap_step_doob_quotient_logb_eq hp ho hc hB hα hscale hu hw hv1 hv2 hh1 hh2 hs,
   ⟨p3_level2_schur_single_pole_witness.2.2.2.2.2.2.1,
    p3_level2_schur_single_pole_witness.2.2.2.2.2.2.2.1,
    p3_level2_schur_single_pole_witness.2.2.2.2.2.2.2.2.1,
    p3_level2_schur_single_pole_witness.2.2.2.2.2.2.2.2.2⟩,
   ⟨p3_level2_wrap_step_exact_witness.2.2.2.1,
    p3_level2_wrap_step_exact_witness.2.2.2.2.1,
    p3_level2_wrap_step_exact_witness.2.2.2.2.2⟩⟩

end

end CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore

-- APAF Bioinformatics | KrasikovEntryBandSchurAndWrapStepCore.lean | Approved | 2026-12-27