/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase

/-!
# Entry-Band Bellman Spectral Compression & Exact Witnesses (`SB #682` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
theorem suite completing `SB #682` atop `KrasikovEntryBandBellmanConeInvarianceBase`:

1. **Exact lossless `(p - 1)×` spectral compression (`ρ_entry(B) = ρ_B`):**
   - For all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`:
     `klEntryBellmanAdmissible p c B α = klActiveBellmanAdmissible p c B α`,
     `klEntryBellmanRadius p c B α = klActiveBellmanRadius p c B α`, and
     `klEntryBellmanAdmissible` is bounded above by `kirchhoffLamP p α`.
   - For primitive-root odd primes (`orderOf (2 : ZMod p) = p - 1`, instantiated at `p = 3, 5`):
     `klEntryBellmanAdmissible p c B α = klBellmanAdmissible p c B α`,
     `klEntryBellmanRadius p c B α = klBellmanRadius p c B α`,
     `(coprimeModP p B).card = (p - 1) * (entryBand p c B).card`,
     exact eigenpair correspondence via `entryLift`, level monotonicity, and Fekete limit transfer.
2. **Closed-form level-`1` (`w17b`/`w18c` `B = 2`) eigenvalue formula:**
   Because `entryBand p c 1 = {(c % p).toNat}` is a singleton,
   `klActiveBellmanRadius p c 1 α = klEntryBellmanRadius p c 1 α = klEntryBellmanOp p c 1 α (fun _ => 1) u₀`,
   matching `klBellmanRadius p c 1 α` with exact eigenpair for primitive-root primes.
3. **Certified witnesses & `p = 7` dead-coset sharpness (`collatz_conjecture_closed = false`):**
   - `p = 3, c = 1, α = 1`: exact `2 / 7` at `B = 1` (`w17b` `B = 2`), `2 / 7 ≤ ρ_entry(2) = ρ_2 ≤ 1`.
   - `p = 5, c = 1, α = 1`: exact `2206 / 13981` at `B = 1` (`w17b` `B = 2`), `2206 / 13981 ≤ ρ_entry(2) = ρ_2 ≤ 1`.
   - `p = 7, c = 1`: `orderOf (2 : ZMod 7) = 3 < 6`, `klBellmanRadius 7 1 B α = 0`, whereas
     `klEntryBellmanRadius 7 1 1 1 = 92 / 42799 > 0` and `0 < klEntryBellmanRadius 7 1 B 1` for all `B ≥ 1`.

Scope note: Exact Side-A operator conjugacy and `(p - 1)×` state-space compression only; this does
not prove `Q1` (`feketeKrasikovFloor p α = 1`) or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase

/-! ## 1. Admissible Sets, Spectral Radii & Exact Lossless `(p - 1)×` Compression -/

/-- Admissible Collatz-Wielandt lower bounds for `L_{entry, B}` on `entryBand p c B`. -/
def klEntryBellmanAdmissible (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : Set ℝ :=
  {ρ : ℝ | ∃ h : ℕ → ℝ,
    (∀ u ∈ entryBand p c B, 0 < h u) ∧
    ∀ u ∈ entryBand p c B, ρ * h u ≤ klEntryBellmanOp p c B α h u}

/-- Compressed entry-band Bellman spectral radius `ρ_entry(p, c, B, α)`. -/
def klEntryBellmanRadius (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : ℝ :=
  sSup (klEntryBellmanAdmissible p c B α)

/-- Admissible Collatz-Wielandt lower bounds restricted to `activeTwoCoset p c B`. -/
def klActiveBellmanAdmissible (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : Set ℝ :=
  {ρ : ℝ | ∃ v : ℕ → ℝ,
    (∀ w ∈ activeTwoCoset p c B, 0 < v w) ∧
    (∀ w ∈ coprimeModP p B, w ∉ activeTwoCoset p c B → v w = 0) ∧
    ∀ w ∈ activeTwoCoset p c B, ρ * v w ≤ klBellmanOp p c B α v w}

/-- Active-coset Bellman spectral radius `ρ_active(p, c, B, α)`. -/
def klActiveBellmanRadius (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : ℝ :=
  sSup (klActiveBellmanAdmissible p c B α)

/-- Exact positive level-`B` eigenpair for `L_{entry, B}`. -/
def IsExactEntryBellmanEigenpair (p : ℕ) (c : ℤ) (B : ℕ) (α μ : ℝ) (h : ℕ → ℝ) : Prop :=
  0 < μ ∧
  (∀ u ∈ entryBand p c B, 0 < h u) ∧
  (∀ u ∈ entryBand p c B, klEntryBellmanOp p c B α h u = μ * h u)

private lemma act_sub_cop {p B : ℕ} {c : ℤ} :
    activeTwoCoset p c B ⊆ coprimeModP p B := fun _ hw => (Finset.mem_filter.mp hw).1

lemma klEntryBellmanAdmissible_zero_mem {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α) :
    (0 : ℝ) ∈ klEntryBellmanAdmissible p c B α :=
  ⟨fun _ => 1, fun _ _ => one_pos, fun u hu => by
    rw [zero_mul]
    exact klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu fun _ _ => zero_le_one⟩

/-- **Exact active-coset compression (all odd primes `p ≥ 3`, including dead-coset `p = 7`):**
`klEntryBellmanAdmissible p c B α = klActiveBellmanAdmissible p c B α`. -/
theorem klEntryBellmanAdmissible_eq_klActiveBellmanAdmissible {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α) :
    klEntryBellmanAdmissible p c B α = klActiveBellmanAdmissible p c B α := by
  ext ρ
  constructor
  · rintro ⟨h, hh_pos, hsub⟩
    refine ⟨entryLift p c B α h,
      fun _ hw => entryLift_pos_on_active hp hp_odd hc hB hh_pos hw,
      fun _ hw hnot => entryLift_eq_zero_of_not_mem_activeTwoCoset hw hnot,
      fun w hw => ?_⟩
    obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB hw
    rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB hu hj,
        klBellmanOp_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj]
    have hstep := hsub _ hu; unfold klEntryBellmanOp at hstep
    calc ρ * ((2 : ℝ) ^ ((j : ℝ) * α) * h (div2PowP p B j w))
        = (2 : ℝ) ^ ((j : ℝ) * α) * (ρ * h (div2PowP p B j w)) := by ring
      _ ≤ (2 : ℝ) ^ ((j : ℝ) * α) * klBellmanOp p c B α (entryLift p c B α h) (div2PowP p B j w) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by norm_num) _)
  · rintro ⟨v, hv_pos, hv_zero, hsub⟩
    by_cases hρ_pos : 0 < ρ
    · let g : ℕ → ℝ := klBellmanOp p c B α v
      have hvw_le : ∀ w ∈ coprimeModP p B, ρ * v w ≤ g w := fun w hw => by
        by_cases ha : w ∈ activeTwoCoset p c B
        · exact hsub w ha
        · rw [hv_zero w hw ha, mul_zero]
          exact klBellmanOp_nonneg hp hB hα hw fun x hx =>
            if hxa : x ∈ activeTwoCoset p c B then (hv_pos x hxa).le else by rw [hv_zero x hx hxa]
      have hg_lift : ∀ w ∈ coprimeModP p B, entryLift p c B α g w =
          if w ∈ activeTwoCoset p c B then g w else 0 := fun w hw => by
        by_cases ha : w ∈ activeTwoCoset p c B
        · rw [ite_eq_left ha]
          exact entryLift_eq_self_of_cone hp hp_odd hc hB
            (fun _ hu _ hj => klBellmanOp_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj) ha
        · rw [ite_eq_right ha]; exact entryLift_eq_zero_of_not_mem_activeTwoCoset hw ha
      refine ⟨g, fun _ hu => lt_of_lt_of_le (mul_pos hρ_pos
        (hv_pos _ (entryBand_subset_activeTwoCoset hp hp_odd hu)))
        (hsub _ (entryBand_subset_activeTwoCoset hp hp_odd hu)), fun u hu => ?_⟩
      have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
      have h1 : ρ * g u = klBellmanOp p c B α (fun x => ρ * v x) u :=
        (klBellmanOp_const_mul hp hB hρ_pos.le hu_mem).symm
      have h2 : klBellmanOp p c B α (fun x => ρ * v x) u ≤ klEntryBellmanOp p c B α g u := by
        unfold klEntryBellmanOp
        refine klBellmanOp_mono hp hB hα hu_mem fun x hx => ?_
        rw [hg_lift x hx]
        by_cases hxa : x ∈ activeTwoCoset p c B
        · rw [ite_eq_left hxa]; exact hvw_le x hx
        · rw [ite_eq_right hxa, hv_zero x hx hxa, mul_zero]
      exact h1.trans_le h2
    · refine ⟨fun _ => 1, fun _ _ => one_pos, fun u hu => ?_⟩
      have hnn := klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu (h := fun _ => 1) fun _ _ => zero_le_one
      linarith

/-- Universal Kirchhoff upper bound on `klEntryBellmanAdmissible` (all odd primes `p ≥ 3`). -/
theorem klEntryBellmanAdmissible_le_kirchhoff {p B : ℕ} {c : ℤ} {α ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hρ : ρ ∈ klEntryBellmanAdmissible p c B α) :
    ρ ≤ kirchhoffLamP p α := by
  rw [klEntryBellmanAdmissible_eq_klActiveBellmanAdmissible hp hp_odd hc hB hα] at hρ
  rcases hρ with ⟨v, hv_pos, hv_zero, hsub⟩
  have hv_nn : ∀ x ∈ coprimeModP p B, 0 ≤ v x := fun x hx =>
    if ha : x ∈ activeTwoCoset p c B then (hv_pos x ha).le else by rw [hv_zero x hx ha]
  obtain ⟨u₀, hu₀⟩ := activeTwoCoset_nonempty hp hp_odd hc hB
  have hsum_pos : 0 < ∑ u ∈ coprimeModP p B, v u :=
    lt_of_lt_of_le (hv_pos u₀ hu₀)
      (Finset.single_le_sum (fun u hu => hv_nn u hu) (act_sub_cop hu₀))
  have hsum_le : ∑ r ∈ coprimeModP p (B + 1), ρ * v (r % p ^ B) ≤
      ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r :=
    Finset.sum_le_sum fun r hr => by
      have hm : r % p ^ B ∈ coprimeModP p B := by
        simpa [show B + 1 - 1 = B by omega] using mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr
      by_cases ha : r % p ^ B ∈ activeTwoCoset p c B
      · exact (hsub _ ha).trans (klBellmanOp_le_klCycleSum (mem_liftFiber_iff.mpr ⟨hr, rfl⟩))
      · rw [hv_zero _ hm ha, mul_zero]
        exact klCycleSum_nonneg (k := B + 1) hp hα
          (by simpa [show B + 1 - 1 = B by omega] using hv_nn) r
  have hlhs : ∑ r ∈ coprimeModP p (B + 1), ρ * v (r % p ^ B) =
      ρ * (p : ℝ) * ∑ u ∈ coprimeModP p B, v u := by
    rw [← Finset.mul_sum, liftFiber_sum_eq hp hB (fun r => v (r % p ^ B))]
    have hc' : ∑ u ∈ coprimeModP p B, ∑ r ∈ liftFiber p B u, v (r % p ^ B) =
        (p : ℝ) * ∑ u ∈ coprimeModP p B, v u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_congr rfl (fun r hr => by rw [(mem_liftFiber_iff.mp hr).2]),
          Finset.sum_const, liftFiber_card_eq hp hB hu, nsmul_eq_mul]
    rw [hc']; ring
  have hrhs : ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r =
      (p : ℝ) * kirchhoffLamP p α * ∑ u ∈ coprimeModP p B, v u := by
    simpa only [show B + 1 - 1 = B by omega] using
      klCycleSum_avg_eq_kirchhoff_lam hp hp_odd hc (by omega : 2 ≤ B + 1) hα v
  rw [hlhs, hrhs] at hsum_le
  nlinarith [mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hsum_pos]

/-- **Exact active-coset radius equality (all odd primes `p ≥ 3`, zero `orderOf` hypothesis).** -/
theorem klEntryBellmanRadius_eq_klActiveBellmanRadius {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α) :
    klEntryBellmanRadius p c B α = klActiveBellmanRadius p c B α := by
  unfold klEntryBellmanRadius klActiveBellmanRadius
  rw [klEntryBellmanAdmissible_eq_klActiveBellmanAdmissible hp hp_odd hc hB hα]

/-- **Exact lossless `(p - 1)×` admissible-set equality for primitive-root odd primes (`p = 3, 5`).** -/
theorem klEntryBellmanAdmissible_eq_klBellmanAdmissible {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    klEntryBellmanAdmissible p c B α = klBellmanAdmissible p c B α := by
  have hact_eq := activeTwoCoset_eq_coprimeModP_of_primRoot hp hp_odd hc hB hprim
  rw [klEntryBellmanAdmissible_eq_klActiveBellmanAdmissible hp hp_odd hc hB hα]
  ext ρ; rw [klBellmanAdmissible_iff_klBellmanOp hp hB]
  constructor
  · rintro ⟨v, hv_pos, _, hsub⟩; rw [hact_eq] at hv_pos hsub; exact ⟨v, hv_pos, hsub⟩
  · rintro ⟨v, hv_pos, hsub⟩
    exact ⟨v, by rwa [hact_eq], fun _ hw hnot => (hnot (hact_eq.symm ▸ hw)).elim, by rwa [hact_eq]⟩

/-- **Exact lossless `(p - 1)×` spectral compression (`ρ_entry(B) = ρ_B`):**
For every odd prime `p ≥ 3` with `orderOf (2 : ZMod p) = p - 1`, `p ∤ c`, `α > 0`, and `B ≥ 1`. -/
theorem klEntryBellmanRadius_eq_klBellmanRadius {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    klEntryBellmanRadius p c B α = klBellmanRadius p c B α := by
  unfold klEntryBellmanRadius klBellmanRadius
  rw [klEntryBellmanAdmissible_eq_klBellmanAdmissible hp hp_odd hc hB hα hprim]

/-- Exact eigenpair correspondence between `L_{entry, B}` and `L_B` via `entryLift`. -/
theorem entryBellmanEigenpair_iff_bellmanEigenpair {p B : ℕ} {c : ℤ} {α μ : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    IsExactEntryBellmanEigenpair p c B α μ h ↔
      IsExactBellmanEigenpair p c B α μ (entryLift p c B α h) := by
  have hact_eq := activeTwoCoset_eq_coprimeModP_of_primRoot hp hp_odd hc hB hprim
  constructor
  · rintro ⟨hμ, hh_pos, heq⟩
    have hv_pos : ∀ w ∈ coprimeModP p B, 0 < entryLift p c B α h w := fun w hw =>
      entryLift_pos_on_active hp hp_odd hc hB hh_pos (hact_eq.symm ▸ hw)
    have hL_eq : ∀ w ∈ coprimeModP p B,
        klBellmanOp p c B α (entryLift p c B α h) w = μ * entryLift p c B α h w := fun w hw => by
      obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB (hact_eq.symm ▸ hw)
      rw [← hrew, klBellmanOp_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj,
          entryLift_mul2PowP_eq hp hp_odd hc hB hu hj]
      have hu_eq : klBellmanOp p c B α (entryLift p c B α h) (div2PowP p B j w) =
          μ * h (div2PowP p B j w) := heq _ hu
      rw [hu_eq]; ring
    exact ⟨hμ, hv_pos, fun u hu _ hr => (hL_eq u hu) ▸ klBellmanOp_le_klCycleSum hr,
      fun u hu => by
        rcases exists_eq_klBellmanOp hp hB hu (c := c) (α := α)
          (v := entryLift p c B α h) with ⟨r, hr, hreq⟩
        exact ⟨r, hr, hreq.trans (hL_eq u hu)⟩⟩
  · rintro ⟨hμ, hv_pos, hle, hmin⟩
    refine ⟨hμ, fun u hu => by
      simpa [entryLift_entry_eq hp hp_odd hc hB hu] using hv_pos u (Finset.mem_filter.mp hu).1,
      fun u hu => ?_⟩
    have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
    have hL_eq : klBellmanOp p c B α (entryLift p c B α h) u = μ * entryLift p c B α h u :=
      le_antisymm (let ⟨r, hr, hreq⟩ := hmin u hu_mem; (klBellmanOp_le_klCycleSum hr).trans_eq hreq)
        ((le_klBellmanOp_iff hp hB hu_mem).mpr fun r hr => hle u hu_mem r hr)
    unfold klEntryBellmanOp; rwa [entryLift_entry_eq hp hp_odd hc hB hu] at hL_eq

/-- Level monotonicity, Kirchhoff bound, and Fekete limit transfer for `klEntryBellmanRadius`. -/
theorem klEntryBellmanRadius_mono_bound_and_limit {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    (∀ B : ℕ, 1 ≤ B →
      klEntryBellmanRadius p c B α ≤ klEntryBellmanRadius p c (B + 1) α ∧
      klEntryBellmanRadius p c B α ≤ kirchhoffLamP p α) ∧
    (⨆ B : {B : ℕ // 1 ≤ B}, klEntryBellmanRadius p c B.1 α) =
      feketeKrasikovFloor p α * kirchhoffLamP p α ∧
    Tendsto (fun B : ℕ => klEntryBellmanRadius p c B α) atTop
      (nhds (feketeKrasikovFloor p α * kirchhoffLamP p α)) := by
  have heq : ∀ B : ℕ, 1 ≤ B → klEntryBellmanRadius p c B α = klBellmanRadius p c B α :=
    fun _ hB => klEntryBellmanRadius_eq_klBellmanRadius hp hp_odd hc hB hα hprim
  refine ⟨fun B hB => by
    rw [heq B hB, heq (B + 1) (by omega)]
    exact ⟨klBellmanRadius_mono_level hp hp_odd hc hB hα,
           klBellmanRadius_le_kirchhoff hp hp_odd hc hB hα⟩, ?_, ?_⟩
  · rw [show (fun B : {B : ℕ // 1 ≤ B} => klEntryBellmanRadius p c B.1 α) =
        fun B => klBellmanRadius p c B.1 α from funext fun B => heq B.1 B.2]
    exact (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα).1
  · exact (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα).2.congr'
      (by filter_upwards [eventually_ge_atTop 1] with B hB; exact (heq B hB).symm)

/-! ## 2. Closed-Form Level-`1` (`w17b`/`w18c` `B = 2`) Eigenvalue Theorem -/

/-- Exact closed-form level-`1` spectral radius for all odd primes `p ≥ 3`. -/
theorem klActiveBellmanRadius_level1_eq {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    let u₀ := (c % (p : ℤ)).toNat
    klActiveBellmanRadius p c 1 α = klEntryBellmanOp p c 1 α (fun _ => 1) u₀ ∧
    klEntryBellmanRadius p c 1 α = klEntryBellmanOp p c 1 α (fun _ => 1) u₀ := by
  intro u₀
  set ρ₁ : ℝ := klEntryBellmanOp p c 1 α (fun _ => 1) u₀
  have hsing : entryBand p c 1 = {u₀} := entryBand_one_eq_singleton hp hc
  have hu₀_mem : u₀ ∈ entryBand p c 1 := by rw [hsing]; exact Finset.mem_singleton_self u₀
  have hmem_ρ₁ : ρ₁ ∈ klEntryBellmanAdmissible p c 1 α :=
    ⟨fun _ => 1, fun _ _ => one_pos, fun u hu => by
      rw [hsing, Finset.mem_singleton] at hu; subst hu; simp [ρ₁]⟩
  have hup : ∀ ρ ∈ klEntryBellmanAdmissible p c 1 α, ρ ≤ ρ₁ := fun ρ ⟨h, hh_pos, hsub⟩ => by
    have hh₀ : 0 < h u₀ := hh_pos u₀ hu₀_mem
    have hcongr : klEntryBellmanOp p c 1 α h u₀ =
        klEntryBellmanOp p c 1 α (fun _ => h u₀) u₀ :=
      klBellmanOp_congr_on hp le_rfl (Finset.mem_filter.mp hu₀_mem).1 fun x hx => by
        by_cases ha : x ∈ activeTwoCoset p c 1
        · obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd le_rfl ha
          rw [hsing, Finset.mem_singleton] at hu
          rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc le_rfl (hu ▸ hu₀_mem) hj,
              entryLift_mul2PowP_eq hp hp_odd hc le_rfl (hu ▸ hu₀_mem) hj, hu]
        · rw [entryLift_eq_zero_of_not_mem_activeTwoCoset hx ha,
              entryLift_eq_zero_of_not_mem_activeTwoCoset hx ha]
    have hmul : klEntryBellmanOp p c 1 α (fun _ => h u₀) u₀ = h u₀ * ρ₁ := by
      simpa [ρ₁] using klEntryBellmanOp_const_mul (p := p) (c := c) (B := 1) (α := α)
        (t := h u₀) (h := fun _ => 1) hp le_rfl hh₀.le hu₀_mem
    have hle := hsub u₀ hu₀_mem
    rw [hcongr, hmul] at hle
    exact le_of_mul_le_mul_right (by linarith) hh₀
  have hentry_eq : klEntryBellmanRadius p c 1 α = ρ₁ :=
    le_antisymm (csSup_le ⟨0, klEntryBellmanAdmissible_zero_mem hp hp_odd hc le_rfl hα⟩ hup)
      (le_csSup ⟨ρ₁, hup⟩ hmem_ρ₁)
  exact ⟨(klEntryBellmanRadius_eq_klActiveBellmanRadius hp hp_odd hc le_rfl hα).symm.trans hentry_eq,
    hentry_eq⟩

/-- Closed-form level-`1` (`w17b`/`w18c` `B = 2`) theorem for primitive-root odd primes (`p = 3, 5`). -/
theorem primRoot_level1_radius_and_eigenpair {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1) :
    let u₀ := (c % (p : ℤ)).toNat
    let ρ₁ := klEntryBellmanOp p c 1 α (fun _ => 1) u₀
    klEntryBellmanRadius p c 1 α = ρ₁ ∧
    klBellmanRadius p c 1 α = ρ₁ ∧
    (0 < ρ₁ → IsExactBellmanEigenpair p c 1 α ρ₁ (entryLift p c 1 α (fun _ => 1))) := by
  intro u₀ ρ₁
  have h1 := (klActiveBellmanRadius_level1_eq hp hp_odd hc hα).2
  have h2 := klEntryBellmanRadius_eq_klBellmanRadius hp hp_odd hc le_rfl hα hprim
  refine ⟨h1, h2.symm.trans h1, fun hpos =>
    (entryBellmanEigenpair_iff_bellmanEigenpair hp hp_odd hc le_rfl hα hprim).mp ?_⟩
  have hsing : entryBand p c 1 = {u₀} := entryBand_one_eq_singleton hp hc
  exact ⟨hpos, fun _ _ => one_pos, fun u hu => by
    rw [hsing, Finset.mem_singleton] at hu; subst hu; simp [ρ₁]⟩

/-! ## 3. Exact Non-Vacuity Witnesses (`p = 3`, `p = 5`) & `p = 7` Dead-Coset Sharpness -/

private lemma l2_step {p r : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (ho : p % 2 = 1)
    (hr : r ∈ coprimeModP p 2) :
    klCycleSum p 1 2 1 v r =
      (1 / 2 : ℝ) * klCycleSum p 1 2 1 v ((2 * r) % p ^ 2) +
      ((p : ℝ) / 2) * dualCP p 1 2 v r := by
  have h := klCycleSum_two_map_recurrence (c := 1) (f := v) hp ho (by decide : 1 ≤ 2) one_pos hr
  norm_num [Real.rpow_neg_one, Real.rpow_one, mul2ModP] at h; exact h

private lemma l2_off {p r : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (ho : p % 2 = 1)
    (hr : r ∈ coprimeModP p 2) (hne : ¬ ((2 : ℤ) * (r : ℤ) ≡ 1 [ZMOD (p : ℤ)])) :
    klCycleSum p 1 2 1 v r = (1 / 2 : ℝ) * klCycleSum p 1 2 1 v ((2 * r) % p ^ 2) := by
  rw [l2_step hp ho hr, dualCP_eq_zero_of_not_two_mul_modEq hp ho le_rfl hne, mul_zero, add_zero]

private lemma l2_hit {p r₀ s : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (ho : p % 2 = 1)
    (hr₀ : r₀ ∈ coprimeModP p 1) (heq : oddChildModP p 1 2 r₀ = s) :
    dualCP p 1 2 v s = v r₀ := by
  rw [← heq]; exact dualCP_oddChildModP_eq hp ho le_rfl hr₀

private lemma lift1_val {p j : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hj : j < orderOf (2 : ZMod p)) :
    entryLift p 1 1 1 (fun _ => 1) ((2 ^ j) % p) = (2 : ℝ) ^ j := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have h1_in : 1 ∈ entryBand p 1 1 := Finset.mem_filter.mpr
    ⟨coprimeModP_mem_iff.mpr ⟨by rw [pow_one]; exact hp.one_lt,
      by rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩, Int.ModEq.refl 1⟩
  have heq := entryLift_mul2PowP_eq (p := p) (c := 1) (B := 1) (α := 1) (h := fun _ => 1)
    hp ho hc1 le_rfl h1_in hj
  unfold mul2PowP at heq
  simpa [pow_one, mul_one, Real.rpow_natCast] using heq

private lemma l2_off_exit {p r : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (ho : p % 2 = 1)
    (hr : r ∈ coprimeModP p 2) (hmod : (2 : ℤ) * (r : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    klCycleSum p 1 2 1 v r = (1 / 2 : ℝ) * klCycleSum p 1 2 1 v ((2 * r) % p ^ 2) := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have hoff : r ∉ oddChildLevel2Shell p 1 1 := fun hmem =>
    ((two_mul_modEq_p_sq_iff_not_mem_shell (k := 1) hp ho hr).mp hmem).2 hmod
  rw [l2_step hp ho hr, dualCP_eq_zero_of_not_mem_shell hp ho hc1 le_rfl hoff, mul_zero, add_zero]

private lemma l2_off2 {p r : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (ho : p % 2 = 1)
    (hr : r ∈ coprimeModP p 2) (h1 : ¬ ((2 : ℤ) * (r : ℤ) ≡ 1 [ZMOD (p : ℤ)]))
    (hr2 : (2 * r) % p ^ 2 ∈ coprimeModP p 2)
    (h2 : ¬ ((2 : ℤ) * (((2 * r) % p ^ 2 : ℕ) : ℤ) ≡ 1 [ZMOD (p : ℤ)])) :
    klCycleSum p 1 2 1 v r = (1 / 4 : ℝ) * klCycleSum p 1 2 1 v ((2 * ((2 * r) % p ^ 2)) % p ^ 2) := by
  rw [l2_off hp ho hr h1, l2_off hp ho hr2 h2]; ring

/-- **Certified `p = 3, c = 1, α = 1` witness (`2 / 7` at `B = 1` / `w17b` `B = 2`).** -/
theorem p3_bellman_cone_and_exact_two_sevenths_witness :
    klEntryBellmanRadius 3 1 1 1 = (2 / 7 : ℝ) ∧
    klBellmanRadius 3 1 1 1 = (2 / 7 : ℝ) ∧
    IsExactBellmanEigenpair 3 1 1 1 (2 / 7 : ℝ) (entryLift 3 1 1 1 (fun _ => 1)) ∧
    ((coprimeModP 3 1).card = 2 * (entryBand 3 1 1).card) ∧
    (klEntryBellmanRadius 3 1 2 1 = klBellmanRadius 3 1 2 1 ∧
      (2 / 7 : ℝ) ≤ klEntryBellmanRadius 3 1 2 1 ∧
      klEntryBellmanRadius 3 1 2 1 ≤ 1 ∧
      (coprimeModP 3 2).card = 2 * (entryBand 3 1 2).card) := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hprim : orderOf (2 : ZMod 3) = 3 - 1 := orderOf_two_mod_three
  set v : ℕ → ℝ := entryLift 3 1 1 1 (fun _ => 1)
  have hv1 : v 1 = 1 := by simpa using lift1_val (p := 3) (j := 0) hp ho (by rw [orderOf_two_mod_three]; decide)
  have hv2 : v 2 = 2 := by simpa using lift1_val (p := 3) (j := 1) hp ho (by rw [orderOf_two_mod_three]; decide)
  set f : ℕ → ℝ := klCycleSum 3 1 2 1 v
  have hf1 : f 1 = (1 / 2) * f 2 := l2_off hp ho (by decide) (by norm_num [Int.ModEq])
  have hf2 : f 2 = (1 / 2) * f 4 + 3 / 2 := by
    have h := l2_step hp ho (v := v) (by decide : 2 ∈ coprimeModP 3 2)
    rw [l2_hit hp ho (r₀ := 1) (by decide) (by decide : oddChildModP 3 1 2 1 = 2), hv1] at h
    norm_num at h; exact h
  have hf4 : f 4 = (1 / 2) * f 8 := l2_off hp ho (by decide) (by norm_num [Int.ModEq])
  have hf8 : f 8 = (1 / 2) * f 7 + 3 := by
    have h := l2_step hp ho (v := v) (by decide : 8 ∈ coprimeModP 3 2)
    rw [l2_hit hp ho (r₀ := 2) (by decide) (by decide : oddChildModP 3 1 2 2 = 8), hv2] at h
    norm_num at h; exact h
  have hf7 : f 7 = (1 / 4) * f 1 := by
    have a := l2_off hp ho (v := v) (by decide : 7 ∈ coprimeModP 3 2) (by norm_num [Int.ModEq])
    have b := l2_off_exit hp ho (v := v) (by decide : 5 ∈ coprimeModP 3 2) (by norm_num [Int.ModEq])
    norm_num at a b; linarith
  have hfib : liftFiber 3 1 1 = {1, 4, 7} := by
    rw [liftFiber_eq_image hp le_rfl (by decide : 1 ∈ coprimeModP 3 1)]; decide
  have hop1 : klEntryBellmanOp 3 1 1 1 (fun _ => 1) 1 = 2 / 7 := by
    unfold klEntryBellmanOp klBellmanOp
    rw [dite_eq_left ⟨7, by rw [hfib]; decide⟩]
    refine le_antisymm ((Finset.inf'_le f (by rw [hfib]; decide : 7 ∈ liftFiber 3 1 1)).trans_eq
      (by linarith)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [hfib] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> linarith
  have hl1 := primRoot_level1_radius_and_eigenpair hp ho hc one_pos hprim
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hmono := (klEntryBellmanRadius_mono_bound_and_limit hp ho hc one_pos hprim).1 1 le_rfl
  have hbd2 := (klEntryBellmanRadius_mono_bound_and_limit hp ho hc one_pos hprim).1 2 (by decide)
  have heig1 : IsExactBellmanEigenpair 3 1 1 1 (2 / 7 : ℝ) v := by
    have h := hl1.2.2 (by dsimp; rw [hop1]; norm_num)
    dsimp at h; rwa [hop1] at h
  exact ⟨by simpa [hop1] using hl1.1, by simpa [hop1] using hl1.2.1, heig1,
    coprimeModP_card_eq_mul_entryBand hp ho hc le_rfl hprim,
    klEntryBellmanRadius_eq_klBellmanRadius (B := 2) hp ho hc (by decide) one_pos hprim,
    (by simpa [hop1] using hl1.1 : klEntryBellmanRadius 3 1 1 1 = 2 / 7) ▸ hmono.1,
    by simpa [hlam1] using hbd2.2,
    coprimeModP_card_eq_mul_entryBand hp ho hc (by decide) hprim⟩

/-- **Certified `p = 5, c = 1, α = 1` witness (`2206 / 13981` at `B = 1` / `w17b` `B = 2`).** -/
theorem p5_bellman_cone_and_exact_witness :
    klEntryBellmanRadius 5 1 1 1 = (2206 / 13981 : ℝ) ∧
    klBellmanRadius 5 1 1 1 = (2206 / 13981 : ℝ) ∧
    IsExactBellmanEigenpair 5 1 1 1 (2206 / 13981 : ℝ) (entryLift 5 1 1 1 (fun _ => 1)) ∧
    ((coprimeModP 5 1).card = 4 * (entryBand 5 1 1).card) ∧
    (klEntryBellmanRadius 5 1 2 1 = klBellmanRadius 5 1 2 1 ∧
      (2206 / 13981 : ℝ) ≤ klEntryBellmanRadius 5 1 2 1 ∧
      klEntryBellmanRadius 5 1 2 1 ≤ 1 ∧
      (coprimeModP 5 2).card = 4 * (entryBand 5 1 2).card) := by
  have hp : Nat.Prime 5 := by decide
  have ho : 5 % 2 = 1 := by decide
  have hc : ¬ ((5 : ℤ) ∣ (1 : ℤ)) := by decide
  have hprim : orderOf (2 : ZMod 5) = 5 - 1 := orderOf_two_mod_five
  set v : ℕ → ℝ := entryLift 5 1 1 1 (fun _ => 1)
  have hv1 : v 1 = 1 := by simpa using lift1_val (p := 5) (j := 0) hp ho (by rw [orderOf_two_mod_five]; decide)
  have hv2 : v 2 = 2 := by simpa using lift1_val (p := 5) (j := 1) hp ho (by rw [orderOf_two_mod_five]; decide)
  have hv4 : v 4 = 4 := by
    have h := lift1_val (p := 5) (j := 2) hp ho (by rw [orderOf_two_mod_five]; decide)
    norm_num at h; exact h
  have hv3 : v 3 = 8 := by
    have h := lift1_val (p := 5) (j := 3) hp ho (by rw [orderOf_two_mod_five]; decide)
    norm_num at h; exact h
  set f : ℕ → ℝ := klCycleSum 5 1 2 1 v
  have h_1_8 : f 1 = (1 / 8) * f 8 := by
    have a := l2_off2 hp ho (v := v) (by decide : 1 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off hp ho (v := v) (by decide : 4 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]); norm_num at a b; linarith
  have h_8_16 : f 8 = (1 / 2) * f 16 + 20 := by
    have h := l2_step hp ho (v := v) (by decide : 8 ∈ coprimeModP 5 2)
    rw [l2_hit hp ho (r₀ := 3) (by decide) (by decide : oddChildModP 5 1 2 3 = 8), hv3] at h; norm_num at h; exact h
  have h_16_3 : f 16 = (1 / 8) * f 3 := by
    have a := l2_off2 hp ho (v := v) (by decide : 16 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off hp ho (v := v) (by decide : 14 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]); norm_num at a b; linarith
  have h_3_6 : f 3 = (1 / 2) * f 6 + 5 / 2 := by
    have h := l2_step hp ho (v := v) (by decide : 3 ∈ coprimeModP 5 2)
    rw [l2_hit hp ho (r₀ := 1) (by decide) (by decide : oddChildModP 5 1 2 1 = 3), hv1] at h; norm_num at h; exact h
  have h_6_23 : f 6 = (1 / 8) * f 23 := by
    have a := l2_off2 hp ho (v := v) (by decide : 6 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off hp ho (v := v) (by decide : 24 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]); norm_num at a b; linarith
  have h_23_21 : f 23 = (1 / 2) * f 21 + 10 := by
    have h := l2_step hp ho (v := v) (by decide : 23 ∈ coprimeModP 5 2)
    rw [l2_hit hp ho (r₀ := 4) (by decide) (by decide : oddChildModP 5 1 2 4 = 23), hv4] at h; norm_num at h; exact h
  have h_21_18 : f 21 = (1 / 8) * f 18 := by
    have a := l2_off2 hp ho (v := v) (by decide : 21 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off hp ho (v := v) (by decide : 9 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]); norm_num at a b; linarith
  have h_18_11 : f 18 = (1 / 2) * f 11 + 5 := by
    have h := l2_step hp ho (v := v) (by decide : 18 ∈ coprimeModP 5 2)
    rw [l2_hit hp ho (r₀ := 2) (by decide) (by decide : oddChildModP 5 1 2 2 = 18), hv2] at h; norm_num at h; exact h
  have h_11_1 : f 11 = (1 / 16) * f 1 := by
    have a := l2_off2 hp ho (v := v) (by decide : 11 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off hp ho (v := v) (by decide : 19 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq])
    have c' := l2_off_exit hp ho (v := v) (by decide : 13 ∈ coprimeModP 5 2) (by norm_num [Int.ModEq])
    rw [show (2 * ((2 * 11) % 5 ^ 2)) % 5 ^ 2 = 19 by decide] at a
    rw [show (2 * 19) % 5 ^ 2 = 13 by decide] at b; rw [show (2 * 13) % 5 ^ 2 = 1 by decide] at c'; linarith
  have hfib : liftFiber 5 1 1 = {1, 6, 11, 16, 21} := by
    rw [liftFiber_eq_image hp le_rfl (by decide : 1 ∈ coprimeModP 5 1)]; decide
  have hop1 : klEntryBellmanOp 5 1 1 1 (fun _ => 1) 1 = 2206 / 13981 := by
    unfold klEntryBellmanOp klBellmanOp
    rw [dite_eq_left ⟨11, by rw [hfib]; decide⟩]
    refine le_antisymm ((Finset.inf'_le f (by rw [hfib]; decide : 11 ∈ liftFiber 5 1 1)).trans_eq
      (by linarith)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [hfib] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hl1 := primRoot_level1_radius_and_eigenpair hp ho hc one_pos hprim
  have hlam1 : kirchhoffLamP 5 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hmono := (klEntryBellmanRadius_mono_bound_and_limit hp ho hc one_pos hprim).1 1 le_rfl
  have hbd2 := (klEntryBellmanRadius_mono_bound_and_limit hp ho hc one_pos hprim).1 2 (by decide)
  have heig1 : IsExactBellmanEigenpair 5 1 1 1 (2206 / 13981 : ℝ) v := by
    have h := hl1.2.2 (by dsimp; rw [hop1]; norm_num)
    dsimp at h; rwa [hop1] at h
  exact ⟨by simpa [hop1] using hl1.1, by simpa [hop1] using hl1.2.1, heig1,
    coprimeModP_card_eq_mul_entryBand hp ho hc le_rfl hprim,
    klEntryBellmanRadius_eq_klBellmanRadius (B := 2) hp ho hc (by decide) one_pos hprim,
    (by simpa [hop1] using hl1.1 : klEntryBellmanRadius 5 1 1 1 = 2206 / 13981) ▸ hmono.1,
    by simpa [hlam1] using hbd2.2,
    coprimeModP_card_eq_mul_entryBand hp ho hc (by decide) hprim⟩

/-- **Sharp `p = 7` dead-coset theorem (`orderOf (2 : ZMod 7) = 3 < 6`):**
`klBellmanRadius 7 1 B α = 0` for all `B ≥ 1, α > 0`, whereas
`klEntryBellmanRadius 7 1 1 1 = 92 / 42799 > 0` and
`klBellmanRadius 7 1 B 1 = 0 < klEntryBellmanRadius 7 1 B 1` for all `B ≥ 1`. -/
theorem p7_dead_coset_bellman_radius_sharpness :
    orderOf (2 : ZMod 7) = 3 ∧
    (∀ B : ℕ, 1 ≤ B → ∀ α : ℝ, 0 < α → klBellmanRadius 7 1 B α = 0) ∧
    klEntryBellmanRadius 7 1 1 1 = (92 / 42799 : ℝ) ∧
    (∀ B : ℕ, 1 ≤ B → klBellmanRadius 7 1 B 1 < klEntryBellmanRadius 7 1 B 1) := by
  have hp : Nat.Prime 7 := by decide
  have ho : 7 % 2 = 1 := by decide
  have hc : ¬ ((7 : ℤ) ∣ (1 : ℤ)) := by decide
  have h3_zero : ∀ B : ℕ, 1 ≤ B → ∀ α : ℝ, 0 < α → klBellmanRadius 7 1 B α = 0 := by
    intro B hB α hα
    have h3_mem : 3 ∈ coprimeModP 7 B := coprimeModP_mem_iff.mpr ⟨by
      have := Nat.pow_le_pow_right (by decide : 0 < 7) hB; rw [pow_one] at this; omega, by decide⟩
    refine le_antisymm (csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα⟩ fun ρ hρ => ?_)
      (klBellmanRadius_nonneg hp ho hc hB hα)
    rcases (klBellmanAdmissible_iff_klBellmanOp hp hB).mp hρ with ⟨v, hv_pos, hsub⟩
    have hmem3 : 3 ∈ liftFiber 7 B 3 := mem_liftFiber_iff.mpr ⟨coprimeModP_mem_iff.mpr ⟨by
      have := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 1 ≤ B + 1)
      rw [pow_one] at this; omega, by decide⟩, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp h3_mem).1⟩
    have h3_op : klBellmanOp 7 1 B α v 3 = 0 :=
      le_antisymm ((klBellmanOp_le_klCycleSum hmem3).trans_eq (by
        unfold klCycleSum
        have hsum0 : ∑ j ∈ Finset.range (Nat.totient (7 ^ (B + 1))),
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((7 : ℝ) / 2) ^ α *
              dualCP 7 1 (B + 1) v (mul2PowP 7 (B + 1) j 3) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hne : ¬ ((2 : ℤ) * (mul2PowP 7 (B + 1) j 3 : ℤ) ≡ 1 [ZMOD (7 : ℤ)]) := by
              intro h2
              have hm := (mul2PowP_modEq_p (p := 7) (k := B + 1) (j := j) (r := 3) (by omega)).mul_left 2
              have hchain : (2 : ℤ) ^ (j + 1) * 3 ≡ 1 [ZMOD (7 : ℤ)] := by
                have hpow : (2 : ℤ) * ((2 : ℤ) ^ j * (3 : ℕ)) = (2 : ℤ) ^ (j + 1) * 3 := by
                  push_cast; rw [pow_succ']; ring
                rw [hpow] at hm
                exact hm.symm.trans h2
              have hmod3 : (2 : ℤ) ^ ((j + 1) % 3) ≡ (2 : ℤ) ^ (j + 1) [ZMOD (7 : ℤ)] := by
                conv_rhs => rw [← Nat.div_add_mod (j + 1) 3, pow_add, pow_mul]
                have h23 : (2 : ℤ) ^ 3 ≡ 1 [ZMOD (7 : ℤ)] := by norm_num [Int.ModEq]
                simpa [mul_comm] using (h23.pow ((j + 1) / 3)).symm.mul_right ((2 : ℤ) ^ ((j + 1) % 3))
              have hbad := (hmod3.mul_right 3).trans hchain
              have hc3 : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
              rcases hc3 with h | h | h <;> rw [h] at hbad <;>
                norm_num [Int.ModEq] at hbad
            rw [dualCP_eq_zero_of_not_two_mul_modEq hp ho hB hne, mul_zero]
        dsimp only; simp only [Nat.cast_ofNat] at hsum0 ⊢; rw [hsum0, mul_zero]))
        (klBellmanOp_nonneg hp hB hα h3_mem fun u hu => (hv_pos u hu).le)
    have hle := hsub 3 h3_mem; rw [h3_op] at hle
    exact nonpos_of_mul_nonpos_left hle (hv_pos 3 h3_mem)
  set v7 : ℕ → ℝ := entryLift 7 1 1 1 (fun _ => 1)
  have hv7_1 : v7 1 = 1 := by simpa using lift1_val (p := 7) (j := 0) hp ho (by rw [orderOf_two_mod_seven]; decide)
  have hv7_2 : v7 2 = 2 := by simpa using lift1_val (p := 7) (j := 1) hp ho (by rw [orderOf_two_mod_seven]; decide)
  have hv7_4 : v7 4 = 4 := by
    have h := lift1_val (p := 7) (j := 2) hp ho (by rw [orderOf_two_mod_seven]; decide)
    norm_num at h; exact h
  have hv7_dead : ∀ u : ℕ, u ∈ ({3, 5, 6} : Finset ℕ) → v7 u = 0 := fun u hu =>
    entryLift_eq_zero_of_not_mem_activeTwoCoset
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> decide)
      (fun hmem => by
        rcases Finset.mem_filter.mp hmem with ⟨_, j, hj, hjm⟩
        rw [orderOf_two_mod_seven] at hj
        have hcj : j = 0 ∨ j = 1 ∨ j = 2 := by have := Finset.mem_range.mp hj; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> rcases hcj with rfl | rfl | rfl <;>
          norm_num [Int.ModEq] at hjm)
  set f7 : ℕ → ℝ := klCycleSum 7 1 2 1 v7
  have h1_4 : f7 1 = (1 / 4) * f7 4 := by
    simpa using l2_off2 hp ho (v := v7) (by decide : 1 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
  have h4_8 : f7 4 = (1 / 2) * f7 8 + 7 / 2 := by
    have h := l2_step hp ho (v := v7) (by decide : 4 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 1) (by decide) (by decide : oddChildModP 7 1 2 1 = 4), hv7_1] at h
    norm_num at h; exact h
  have h8_32 : f7 8 = (1 / 4) * f7 32 := by
    simpa using l2_off2 hp ho (v := v7) (by decide : 8 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
  have h32_15 : f7 32 = (1 / 2) * f7 15 + 7 := by
    have h := l2_step hp ho (v := v7) (by decide : 32 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 2) (by decide) (by decide : oddChildModP 7 1 2 2 = 32), hv7_2] at h
    norm_num at h; exact h
  have h15_22 : f7 15 = (1 / 8) * f7 22 := by
    have a := l2_off2 hp ho (v := v7) (by decide : 15 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have c' := l2_step hp ho (v := v7) (by decide : 11 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 3) (by decide) (by decide : oddChildModP 7 1 2 3 = 11),
        hv7_dead 3 (by decide)] at c'
    norm_num at a c'; linarith
  have h22_39 : f7 22 = (1 / 4) * f7 39 := by
    simpa using l2_off2 hp ho (v := v7) (by decide : 22 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
  have h39_29 : f7 39 = (1 / 2) * f7 29 + 14 := by
    have h := l2_step hp ho (v := v7) (by decide : 39 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 4) (by decide) (by decide : oddChildModP 7 1 2 4 = 39), hv7_4] at h
    norm_num at h; exact h
  have h29_36 : f7 29 = (1 / 8) * f7 36 := by
    have a := l2_off2 hp ho (v := v7) (by decide : 29 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have c' := l2_step hp ho (v := v7) (by decide : 18 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 5) (by decide) (by decide : oddChildModP 7 1 2 5 = 18),
        hv7_dead 5 (by decide)] at c'
    norm_num at a c'; linarith
  have h36_43 : f7 36 = (1 / 8) * f7 43 := by
    have a := l2_off2 hp ho (v := v7) (by decide : 36 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have c' := l2_step hp ho (v := v7) (by decide : 46 ∈ coprimeModP 7 2)
    rw [l2_hit hp ho (r₀ := 6) (by decide) (by decide : oddChildModP 7 1 2 6 = 46),
        hv7_dead 6 (by decide)] at c'
    norm_num at a c'; linarith
  have h43_1 : f7 43 = (1 / 8) * f7 1 := by
    have a := l2_off2 hp ho (v := v7) (by decide : 43 ∈ coprimeModP 7 2)
      (by norm_num [Int.ModEq]) (by decide) (by norm_num [Int.ModEq])
    have b := l2_off_exit hp ho (v := v7) (by decide : 25 ∈ coprimeModP 7 2) (by norm_num [Int.ModEq])
    have h25 : (2 * ((2 * 43) % 7 ^ 2)) % 7 ^ 2 = 25 := by decide
    have h1 : (2 * 25) % 7 ^ 2 = 1 := by decide
    rw [h25] at a; rw [h1] at b; linarith
  have hfib7 : liftFiber 7 1 1 = {1, 8, 15, 22, 29, 36, 43} := by
    rw [liftFiber_eq_image hp le_rfl (by decide : 1 ∈ coprimeModP 7 1)]; decide
  have hop7 : klEntryBellmanOp 7 1 1 1 (fun _ => 1) 1 = 92 / 42799 := by
    unfold klEntryBellmanOp klBellmanOp
    rw [dite_eq_left ⟨29, by rw [hfib7]; decide⟩]
    refine le_antisymm ((Finset.inf'_le f7 (by rw [hfib7]; decide : 29 ∈ liftFiber 7 1 1)).trans_eq
      (by linarith)) (Finset.le_inf' _ _ fun r hr => ?_)
    rw [hfib7] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hentry7_1 : klEntryBellmanRadius 7 1 1 1 = 92 / 42799 := by
    simpa [hop7] using (klActiveBellmanRadius_level1_eq hp ho hc one_pos).2
  have hlb_all : ∀ B : ℕ, 1 ≤ B → (92 / 42799 : ℝ) ≤ klEntryBellmanRadius 7 1 B 1 := by
    intro B hB
    refine le_csSup ⟨kirchhoffLamP 7 1, fun _ hρ =>
      klEntryBellmanAdmissible_le_kirchhoff hp ho hc hB one_pos hρ⟩
      ⟨fun _ => 1, fun _ _ => one_pos, fun u hu => ?_⟩
    have hu_mem : u ∈ coprimeModP 7 B := (Finset.mem_filter.mp hu).1
    rw [mul_one]
    refine (le_klBellmanOp_iff hp hB hu_mem).mpr fun r hr => ?_
    have hr_mem : r ∈ coprimeModP 7 (B + 1) := (mem_liftFiber_iff.mp hr).1
    have hlift_eq : ∀ x ∈ coprimeModP 7 B, entryLift 7 1 B 1 (fun _ => 1) x = v7 (x % 7) := by
      intro x hx
      by_cases ha : x ∈ activeTwoCoset 7 1 B
      · obtain ⟨j, hj, hu1, hrew⟩ := mem_activeTwoCoset_decomp hp ho hB ha
        have hxr : x % 7 = (2 ^ j) % 7 := by
          have hm := (mul2PowP_modEq_p (p := 7) (k := B) (j := j) (r := div2PowP 7 B j x) hB).trans
            ((Finset.mem_filter.mp hu1).2.mul_left ((2 : ℤ) ^ j))
          rw [hrew, mul_one] at hm
          exact_mod_cast (show (x : ℤ) % 7 = ((2 ^ j : ℕ) : ℤ) % 7 from hm)
        rw [hxr, show v7 ((2 ^ j) % 7) = (2 : ℝ) ^ j from lift1_val hp ho hj, ← hrew,
            entryLift_mul2PowP_eq hp ho hc hB hu1 hj, mul_one, mul_one, Real.rpow_natCast]
      · have hx_dead : x % 7 ∉ activeTwoCoset 7 1 1 := fun hm1 => by
          rcases Finset.mem_filter.mp hm1 with ⟨_, j, hj, hjm⟩
          refine ha (Finset.mem_filter.mpr ⟨hx, j, hj,
            (Int.natCast_modEq_iff.mpr (Nat.mod_modEq x 7).symm).trans hjm⟩)
        have hx1 : x % 7 ∈ coprimeModP 7 1 := coprimeModP_mem_iff.mpr
          ⟨by rw [pow_one]; exact Nat.mod_lt x (by decide), by
            rw [Nat.mod_mod]; exact (coprimeModP_mem_iff.mp hx).2⟩
        dsimp only [v7]
        rw [entryLift_eq_zero_of_not_mem_activeTwoCoset hx ha,
            entryLift_eq_zero_of_not_mem_activeTwoCoset hx1 hx_dead]
    have h_eq : klCycleSum 7 1 (B + 1) 1 (entryLift 7 1 B 1 (fun _ => 1)) r = f7 (r % 7 ^ 2) := by
      rw [klCycleSum_congr_on (fun x hx => hlift_eq x (by simpa [show B + 1 - 1 = B by omega] using hx)) r]
      by_cases hB1 : B = 1
      · subst hB1; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr_mem).1]
        exact klCycleSum_congr_on (fun x hx => by
          rw [Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hx).1)]) r
      · exact klCycleSum_lift_compat hp ho hc le_rfl (by omega : 2 < B + 1) one_pos v7 hr_mem
    have hr_mod1 : r % 7 = 1 := by
      have hm_nat : r % 7 ^ B = u % 7 ^ B := by
        rw [(mem_liftFiber_iff.mp hr).2, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu_mem).1]
      have hm := ((Int.natCast_modEq_iff.mpr hm_nat).of_dvd
        (by exact_mod_cast dvd_pow_self 7 (by omega : B ≠ 0))).trans (Finset.mem_filter.mp hu).2
      exact_mod_cast (show (r : ℤ) % 7 = 1 % 7 from hm)
    have hr2_in : r % 7 ^ 2 ∈ liftFiber 7 1 1 := mem_liftFiber_iff.mpr
      ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by decide), by
        rw [Nat.mod_mod_of_dvd r (dvd_pow_self 7 (by decide : 2 ≠ 0))]; exact (coprimeModP_mem_iff.mp hr_mem).2⟩,
       by rw [pow_one, Nat.mod_mod_of_dvd r (dvd_pow_self 7 (by decide))]; exact hr_mod1⟩
    rw [h_eq]; exact (by rw [← hop7]; exact klBellmanOp_le_klCycleSum hr2_in)
  exact ⟨orderOf_two_mod_seven, h3_zero, hentry7_1, fun B hB => by
    rw [h3_zero B hB 1 one_pos]; exact lt_of_lt_of_le (by norm_num) (hlb_all B hB)⟩

/-! ## 4. Principal Declaration (`SB #682`) -/

/-- **Principal Declaration (`SB #682`: `krasikov_entry_band_bellman_cone_invariance_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) Side-A structural reduction
establishing `2^{+j α}` halving-chain cone invariance of `klBellmanOp`, exact intertwining
`L_B(E(h)) = E(L_{entry, B}(h))` on `activeTwoCoset p c B`, exact `(p - 1)×` cardinality and
spectral compression `klEntryBellmanRadius p c B α = klBellmanRadius p c B α` for primitive-root
odd primes (`p = 3, 5`), exact level-`1` witnesses (`2 / 7` at `p = 3`, `2206 / 13981` at `p = 5`),
and `p = 7` dead-coset sharpness. -/
theorem krasikov_entry_band_bellman_cone_invariance_core :
    (∀ {p B j u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      u ∈ entryBand p c B → j < orderOf (2 : ZMod p) →
      klBellmanOp p c B α v (mul2PowP p B j u) =
        (2 : ℝ) ^ ((j : ℝ) * α) * klBellmanOp p c B α v u) ∧
    (∀ {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      w ∈ activeTwoCoset p c B →
      klBellmanOp p c B α (entryLift p c B α h) w =
        entryLift p c B α (klEntryBellmanOp p c B α h) w) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      orderOf (2 : ZMod p) = p - 1 →
      (coprimeModP p B).card = (p - 1) * (entryBand p c B).card ∧
      klEntryBellmanRadius p c B α = klBellmanRadius p c B α) ∧
    (klEntryBellmanRadius 3 1 1 1 = (2 / 7 : ℝ) ∧
      klBellmanRadius 3 1 1 1 = (2 / 7 : ℝ) ∧
      klEntryBellmanRadius 5 1 1 1 = (2206 / 13981 : ℝ) ∧
      klBellmanRadius 5 1 1 1 = (2206 / 13981 : ℝ)) ∧
    (orderOf (2 : ZMod 7) = 3 ∧
      (∀ B : ℕ, 1 ≤ B → ∀ α : ℝ, 0 < α → klBellmanRadius 7 1 B α = 0) ∧
      klEntryBellmanRadius 7 1 1 1 = (92 / 42799 : ℝ) ∧
      (∀ B : ℕ, 1 ≤ B → klBellmanRadius 7 1 B 1 < klEntryBellmanRadius 7 1 B 1)) :=
  ⟨fun hp ho hc hB hα hu hj => klBellmanOp_entry_mul2PowP_eq hp ho hc hB hα hu hj,
   fun hp ho hc hB hα hw => klBellmanOp_entryLift_intertwining hp ho hc hB hα hw,
   fun hp ho hc hB hα hprim =>
     ⟨coprimeModP_card_eq_mul_entryBand hp ho hc hB hprim,
      klEntryBellmanRadius_eq_klBellmanRadius hp ho hc hB hα hprim⟩,
   ⟨p3_bellman_cone_and_exact_two_sevenths_witness.1,
    p3_bellman_cone_and_exact_two_sevenths_witness.2.1,
    p5_bellman_cone_and_exact_witness.1,
    p5_bellman_cone_and_exact_witness.2.1⟩,
   p7_dead_coset_bellman_radius_sharpness⟩

end

end CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore

-- APAF Bioinformatics | KrasikovEntryBandBellmanConeInvarianceCore.lean | Approved | 2026-12-26
