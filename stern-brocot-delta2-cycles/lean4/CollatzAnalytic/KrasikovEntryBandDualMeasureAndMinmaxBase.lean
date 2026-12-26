/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore

/-!
# Entry-Band Collatz-Wielandt Duality, Dual Measures & Iterated Cone Bounds (`SB #683` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
operator theory atop `SB #682` (`KrasikovEntryBandBellmanConeInvarianceCore`) across all odd
primes `p ≥ 3`, `p ∤ c`, `α > 0`, and levels `B ≥ 1`:

1. **Super-additivity of `klBellmanOp` / `klEntryBellmanOp`:**
   Exact additivity of `klCycleSum` and `entryLift` over finite sums, yielding super-additivity
   `∑ i ∈ s, (L_entry f_i)(u) ≤ (L_entry (∑ i ∈ s, f_i))(u)` for the concave min-operator.
2. **Entry-band Collatz-Wielandt weak duality & dual-measure bounds:**
   - Same-level sandwich for every `v > 0` on `entryBand p c B`:
     `entryCWMin v ≤ klEntryBellmanRadius p c B α ≤ entryCWMax v`.
   - Exact dual-measure extremal identities over all probability measures `ν` on `entryBand p c B`:
     `entryCWMin v ≤ E_ν[entryCWRatio v] ≤ entryCWMax v` with Dirac attainment at both endpoints,
     `ρ ≤ E_ν[entryCWRatio h]` for every `ρ`-sub-eigenvector `h > 0`, Dirac dual-measure upper
     bound `∃ ν, ρ ≤ E_ν[entryCWRatio v]` for any test function `v > 0`, and the general
     policy-dual upper bound `klEntryBellmanRadius p c B α ≤ μ`.
   - Parent-projection (`π u = u % p ^ (B - 1)`) weak duality and dual-measure upper bound for
     `2 ≤ B` and positive `v` on `entryBand p c (B - 1)`.
3. **Multi-step iterated entry-band cone submultiplicativity (`klEntryBellmanOp^[m]`):**
   - Exact `m`-step intertwining `L_B^[m] (E h) = E (L_entry^[m] h)` on `activeTwoCoset p c B`.
   - Supermultiplicativity of `entryCWMinIter` and submultiplicativity of `entryCWMaxIter`.
   - Non-circular `m`-step Collatz-Wielandt lower and upper bounds
     `entryCWMin v ≤ (entryCWMinIter m v)^{1/m} ≤ ρ_entry(B) ≤ (entryCWMaxIter m v)^{1/m} ≤ entryCWMax v`
     (proved via the super-additive geometric-series sum `g = ∑_{k<m} c^{-k} L_entry^[k] v`).

Scope note: Exact Side-A operator duality and iterated cone inequalities; this does not prove
`Q1` (`feketeKrasikovFloor p α = 1`) or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore

/-! ## 1. Additivity, Finite-Sum Super-Additivity & Entry-Band Nonemptiness -/

lemma entryBand_nonempty {p B : ℕ} {c : ℤ}
    (hp : p.Prime) (_hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    (entryBand p c B).Nonempty :=
  KrasikovHalvingChainEntryBandBase.entryBand_nonempty hp hc hB

lemma klCycleSum_finset_sum {p k : ℕ} {c : ℤ} {α : ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => ∑ i ∈ s, f i u) r =
      ∑ i ∈ s, klCycleSum p c k α (f i) r := by
  unfold klCycleSum dualCP
  have hinner : ∀ s' : ℕ,
      (∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
      ∑ i ∈ s, ∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun s' => by
    have hrw : ∀ r₀ : ℕ,
        (if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
        ∑ i ∈ s, if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun r₀ => by
      split_ifs <;> simp
    simp_rw [hrw]; exact Finset.sum_comm
  simp_rw [hinner, Finset.mul_sum]; exact Finset.sum_comm

lemma klCycleSum_add {p k : ℕ} {c : ℤ} {α : ℝ} (f g : ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => f u + g u) r =
      klCycleSum p c k α f r + klCycleSum p c k α g r := by
  have h := klCycleSum_finset_sum (p := p) (c := c) (k := k) (α := α)
    (Finset.univ : Finset Bool) (fun b u => if b then f u else g u) r
  simpa [add_comm] using h

lemma entryLift_finset_sum {p B w : ℕ} {c : ℤ} {α : ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → ℝ) :
    entryLift p c B α (fun u => ∑ i ∈ s, f i u) w =
      ∑ i ∈ s, entryLift p c B α (f i) w := by
  unfold entryLift
  split_ifs with hex
  · rw [Finset.mul_sum]
  · simp

lemma entryLift_add {p B w : ℕ} {c : ℤ} {α : ℝ} (f g : ℕ → ℝ) :
    entryLift p c B α (fun u => f u + g u) w =
      entryLift p c B α f w + entryLift p c B α g w := by
  unfold entryLift
  split_ifs <;> ring

lemma klBellmanOp_finset_sum_ge {p B u : ℕ} {c : ℤ} {α : ℝ} {ι : Type*}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B)
    (s : Finset ι) (f : ι → ℕ → ℝ) :
    ∑ i ∈ s, klBellmanOp p c B α (f i) u ≤
      klBellmanOp p c B α (fun x => ∑ i ∈ s, f i x) u := by
  refine (le_klBellmanOp_iff hp hB hu).mpr fun r hr => ?_
  rw [klCycleSum_finset_sum]
  exact Finset.sum_le_sum fun i _ => klBellmanOp_le_klCycleSum hr

lemma klEntryBellmanOp_finset_sum_ge {p B u : ℕ} {c : ℤ} {α : ℝ} {ι : Type*}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ entryBand p c B)
    (s : Finset ι) (f : ι → ℕ → ℝ) :
    ∑ i ∈ s, klEntryBellmanOp p c B α (f i) u ≤
      klEntryBellmanOp p c B α (fun x => ∑ i ∈ s, f i x) u := by
  unfold klEntryBellmanOp
  have hfun : entryLift p c B α (fun x => ∑ i ∈ s, f i x) =
      fun w => ∑ i ∈ s, entryLift p c B α (f i) w :=
    funext fun w => entryLift_finset_sum s f
  rw [hfun]
  exact klBellmanOp_finset_sum_ge hp hB (Finset.mem_filter.mp hu).1 s
    (fun i => entryLift p c B α (f i))

lemma klEntryBellmanOp_add_ge {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u ∈ entryBand p c B) (f g : ℕ → ℝ) :
    klEntryBellmanOp p c B α f u + klEntryBellmanOp p c B α g u ≤
      klEntryBellmanOp p c B α (fun x => f x + g x) u := by
  have h := klEntryBellmanOp_finset_sum_ge (p := p) (c := c) (B := B) (α := α) hp hB hu
    (Finset.univ : Finset Bool) (fun b x => if b then f x else g x)
  simpa [add_comm] using h

lemma klEntryBellmanOp_congr_on {p B u : ℕ} {c : ℤ} {α : ℝ} {h₁ h₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hu : u ∈ entryBand p c B) (heq : ∀ x ∈ entryBand p c B, h₁ x = h₂ x) :
    klEntryBellmanOp p c B α h₁ u = klEntryBellmanOp p c B α h₂ u := by
  unfold klEntryBellmanOp
  refine klBellmanOp_congr_on hp hB (Finset.mem_filter.mp hu).1 fun w hw => ?_
  by_cases ha : w ∈ activeTwoCoset p c B
  · obtain ⟨j, hj, huw, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd hB ha
    rw [← hrew, entryLift_mul2PowP_eq hp hp_odd hc hB huw hj,
        entryLift_mul2PowP_eq hp hp_odd hc hB huw hj, heq _ huw]
  · rw [entryLift_eq_zero_of_not_mem_activeTwoCoset hw ha,
        entryLift_eq_zero_of_not_mem_activeTwoCoset hw ha]

/-! ## 2. Entry-Band Probability Measures & Collatz-Wielandt Weak Duality -/

/-- Probability measure supported on `entryBand p c B`. -/
def IsEntryProbMeasure (p : ℕ) (c : ℤ) (B : ℕ) (ν : ℕ → ℝ) : Prop :=
  (∀ u ∈ entryBand p c B, 0 ≤ ν u) ∧
  ∑ u ∈ entryBand p c B, ν u = 1

/-- Expectation `E_ν[g] = ∑_{u ∈ E_B} ν(u) g(u)` on `entryBand p c B`. -/
def entryBandExpect (p : ℕ) (c : ℤ) (B : ℕ) (ν g : ℕ → ℝ) : ℝ :=
  ∑ u ∈ entryBand p c B, ν u * g u

/-- Pointwise single-level Collatz-Wielandt ratio `(L_entry v)(u) / v(u)`. -/
def entryCWRatio (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  klEntryBellmanOp p c B α v u / v u

/-- Minimum Collatz-Wielandt ratio `min_{u ∈ E_B} (L_entry v)(u) / v(u)`. -/
def entryCWMin (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B).Nonempty then
    (entryBand p c B).inf' h (entryCWRatio p c B α v)
  else 0

/-- Maximum Collatz-Wielandt ratio `max_{u ∈ E_B} (L_entry v)(u) / v(u)`. -/
def entryCWMax (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B).Nonempty then
    (entryBand p c B).sup' h (entryCWRatio p c B α v)
  else 0

/-- Parent projection `π(u) = u % p ^ (B - 1)` from `E_B` to `E_{B - 1}`. -/
def entryParentProj (p B u : ℕ) : ℕ := u % p ^ (B - 1)

/-- Pointwise parent-projected Collatz-Wielandt ratio `(L_entry (v ∘ π))(u) / v(π u)`. -/
def entryCWParentRatio (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  klEntryBellmanOp p c B α (fun x => v (entryParentProj p B x)) u / v (entryParentProj p B u)

/-- Minimum parent-projected Collatz-Wielandt ratio on `E_B`. -/
def entryCWParentMin (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : ℝ :=
  entryCWMin p c B α (fun x => v (entryParentProj p B x))

/-- Maximum parent-projected Collatz-Wielandt ratio on `E_B`. -/
def entryCWParentMax (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : ℝ :=
  entryCWMax p c B α (fun x => v (entryParentProj p B x))

lemma entryParentProj_mem_entryBand {p B u : ℕ} {c : ℤ}
    (hp : p.Prime) (hB : 2 ≤ B) (hu : u ∈ entryBand p c B) :
    entryParentProj p B u ∈ entryBand p c (B - 1) := by
  unfold entryParentProj
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · simpa [show B - 1 = B - 1 from rfl] using mod_pred_mem_coprimeModP hp (k := B) (by omega) hu_mem
  · have hdvd : (p : ℤ) ∣ ((p ^ (B - 1) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : B - 1 ≠ 0)
    exact ((Int.natCast_modEq_iff.mpr (Nat.mod_mod u (p ^ (B - 1)))).of_dvd hdvd).trans hu_mod

lemma entryDirac_isProbMeasure {p B u₀ : ℕ} {c : ℤ} (hu₀ : u₀ ∈ entryBand p c B) :
    IsEntryProbMeasure p c B (fun u => if u = u₀ then 1 else 0) :=
  ⟨fun u _ => by dsimp only; split_ifs <;> norm_num, by simp [hu₀]⟩

lemma entryBandExpect_dirac {p B u₀ : ℕ} {c : ℤ} (g : ℕ → ℝ) (hu₀ : u₀ ∈ entryBand p c B) :
    entryBandExpect p c B (fun u => if u = u₀ then 1 else 0) g = g u₀ := by
  unfold entryBandExpect
  simp [hu₀]

lemma entryBandExpect_const {p B : ℕ} {c : ℤ} {ν : ℕ → ℝ} (a : ℝ)
    (hν : IsEntryProbMeasure p c B ν) :
    entryBandExpect p c B ν (fun _ => a) = a := by
  unfold entryBandExpect
  rw [← Finset.sum_mul, hν.2, one_mul]

lemma entryBandExpect_between_inf_sup {p B : ℕ} {c : ℤ} {ν g : ℕ → ℝ}
    (hne : (entryBand p c B).Nonempty) (hν : IsEntryProbMeasure p c B ν) :
    (entryBand p c B).inf' hne g ≤ entryBandExpect p c B ν g ∧
    entryBandExpect p c B ν g ≤ (entryBand p c B).sup' hne g := by
  constructor
  · calc (entryBand p c B).inf' hne g
        = ∑ u ∈ entryBand p c B, ν u * (entryBand p c B).inf' hne g := by
            rw [← Finset.sum_mul, hν.2, one_mul]
      _ ≤ ∑ u ∈ entryBand p c B, ν u * g u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (Finset.inf'_le g hu) (hν.1 u hu)
  · calc ∑ u ∈ entryBand p c B, ν u * g u
        ≤ ∑ u ∈ entryBand p c B, ν u * (entryBand p c B).sup' hne g :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (Finset.le_sup' g hu) (hν.1 u hu)
      _ = (entryBand p c B).sup' hne g := by
            rw [← Finset.sum_mul, hν.2, one_mul]

lemma entryCWMin_eq_inf' {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    entryCWMin p c B α v =
      (entryBand p c B).inf' (entryBand_nonempty hp hp_odd hc hB) (entryCWRatio p c B α v) :=
  dite_eq_left (entryBand_nonempty hp hp_odd hc hB)

lemma entryCWMax_eq_sup' {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    entryCWMax p c B α v =
      (entryBand p c B).sup' (entryBand_nonempty hp hp_odd hc hB) (entryCWRatio p c B α v) :=
  dite_eq_left (entryBand_nonempty hp hp_odd hc hB)

lemma entryCWMin_nonneg {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    0 ≤ entryCWMin p c B α v := by
  rw [entryCWMin_eq_inf' hp hp_odd hc hB, Finset.le_inf'_iff]
  intro u hu
  exact div_nonneg (klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu fun x hx => (hv x hx).le)
    (hv u hu).le

lemma entryCWMin_mem_admissible {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMin p c B α v ∈ klEntryBellmanAdmissible p c B α := by
  refine ⟨v, hv, fun u hu => ?_⟩
  have hle : entryCWMin p c B α v ≤ klEntryBellmanOp p c B α v u / v u := by
    rw [entryCWMin_eq_inf' hp hp_odd hc hB]
    exact Finset.inf'_le (entryCWRatio p c B α v) hu
  exact (le_div_iff₀ (hv u hu)).mp hle

lemma klEntryBellmanAdmissible_bddAbove {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α) :
    BddAbove (klEntryBellmanAdmissible p c B α) :=
  ⟨kirchhoffLamP p α, fun _ hρ => klEntryBellmanAdmissible_le_kirchhoff hp hp_odd hc hB hα hρ⟩

/-- **Collatz-Wielandt lower bound on `entryBand p c B`:**
`min_{u ∈ E_B} (L_entry v)(u) / v(u) ≤ klEntryBellmanRadius p c B α`. -/
theorem entryCWMin_le_radius {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMin p c B α v ≤ klEntryBellmanRadius p c B α :=
  le_csSup (klEntryBellmanAdmissible_bddAbove hp hp_odd hc hB hα)
    (entryCWMin_mem_admissible hp hp_odd hc hB hv)

/-- **Pointwise dual-measure / argmax upper bound for any admissible `ρ` and test function `v`:**
For any `ρ ∈ klEntryBellmanAdmissible p c B α` and positive `v` on `E_B`, there exists a
Dirac dual probability measure `ν` on `E_B` such that `ρ ≤ E_ν[(L_entry v) / v]`. -/
theorem exists_dual_measure_upper_of_admissible {p B : ℕ} {c : ℤ} {α ρ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hρ : ρ ∈ klEntryBellmanAdmissible p c B α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    ∃ ν : ℕ → ℝ, IsEntryProbMeasure p c B ν ∧
      ρ ≤ entryBandExpect p c B ν (entryCWRatio p c B α v) := by
  rcases hρ with ⟨h, hh_pos, hsub⟩
  have hne := entryBand_nonempty hp hp_odd hc hB
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun u => h u / v u)
  set t : ℝ := h u₀ / v u₀
  have ht_pos : 0 < t := div_pos (hh_pos u₀ hu₀) (hv u₀ hu₀)
  have hle_tv : ∀ u ∈ entryBand p c B, h u ≤ t * v u := fun u hu => by
    have hq : h u / v u ≤ t := by
      have := Finset.le_sup' (fun x => h x / v x) hu
      simpa [t, hmax] using this
    exact (div_le_iff₀ (hv u hu)).mp hq
  have heq_u₀ : h u₀ = t * v u₀ := by
    have hv₀ : v u₀ ≠ 0 := (hv u₀ hu₀).ne'
    dsimp [t]; field_simp [hv₀]
  have hstep : ρ * (t * v u₀) ≤ t * klEntryBellmanOp p c B α v u₀ := by
    calc ρ * (t * v u₀)
        = ρ * h u₀ := by rw [heq_u₀]
      _ ≤ klEntryBellmanOp p c B α h u₀ := hsub u₀ hu₀
      _ ≤ klEntryBellmanOp p c B α (fun x => t * v x) u₀ :=
            klEntryBellmanOp_mono hp hp_odd hc hB hα hu₀ hle_tv
      _ = t * klEntryBellmanOp p c B α v u₀ :=
            klEntryBellmanOp_const_mul hp hB ht_pos.le hu₀
  have hρ_le : ρ ≤ entryCWRatio p c B α v u₀ := by
    unfold entryCWRatio
    rw [le_div_iff₀ (hv u₀ hu₀)]
    nlinarith [ht_pos]
  exact ⟨fun u => if u = u₀ then 1 else 0, entryDirac_isProbMeasure hu₀, by
    rw [entryBandExpect_dirac _ hu₀]; exact hρ_le⟩

/-- **Collatz-Wielandt upper bound on `entryBand p c B`:**
`klEntryBellmanRadius p c B α ≤ max_{u ∈ E_B} (L_entry v)(u) / v(u)`. -/
theorem radius_le_entryCWMax {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    klEntryBellmanRadius p c B α ≤ entryCWMax p c B α v := by
  have hne := entryBand_nonempty hp hp_odd hc hB
  refine csSup_le ⟨0, klEntryBellmanAdmissible_zero_mem hp hp_odd hc hB hα⟩ fun ρ hρ => ?_
  obtain ⟨ν, hν, hle⟩ := exists_dual_measure_upper_of_admissible hp hp_odd hc hB hα hρ hv
  rw [entryCWMax_eq_sup' hp hp_odd hc hB]
  exact hle.trans (entryBandExpect_between_inf_sup hne hν).2

/-- **Universal dual-measure upper bound for every `ρ`-sub-eigenvector `h > 0`:**
For every probability measure `ν` on `E_B`, `ρ ≤ E_ν[(L_entry h) / h]`. -/
theorem entry_dual_measure_upper_of_subeigen {p B : ℕ} {c : ℤ} {α ρ : ℝ} {ν h : ℕ → ℝ}
    (hν : IsEntryProbMeasure p c B ν) (hh : ∀ u ∈ entryBand p c B, 0 < h u)
    (hsub : ∀ u ∈ entryBand p c B, ρ * h u ≤ klEntryBellmanOp p c B α h u) :
    ρ ≤ entryBandExpect p c B ν (entryCWRatio p c B α h) := by
  calc ρ = entryBandExpect p c B ν (fun _ => ρ) := (entryBandExpect_const ρ hν).symm
    _ ≤ entryBandExpect p c B ν (entryCWRatio p c B α h) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            ((le_div_iff₀ (hh u hu)).mpr (hsub u hu)) (hν.1 u hu)

/-- **General policy-dual measure upper bound:**
If `σ` selects a lift `σ u ∈ liftFiber p B u` on `E_B` and `ν` is a non-negative non-trivial
dual weight satisfying `∑_{u ∈ E_B} ν u * klCycleSum (B+1) (E h) (σ u) ≤ μ * ∑_{u ∈ E_B} ν u * h u`
for all positive `h`, then `klEntryBellmanRadius p c B α ≤ μ`. -/
theorem entry_dual_measure_policy_upper {p B : ℕ} {c : ℤ} {α μ : ℝ} {ν : ℕ → ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hν : IsEntryProbMeasure p c B ν)
    (hσ : ∀ u ∈ entryBand p c B, σ u ∈ liftFiber p B u)
    (hdual : ∀ h : ℕ → ℝ, (∀ u ∈ entryBand p c B, 0 < h u) →
      ∑ u ∈ entryBand p c B, ν u * klCycleSum p c (B + 1) α (entryLift p c B α h) (σ u) ≤
        μ * ∑ u ∈ entryBand p c B, ν u * h u) :
    klEntryBellmanRadius p c B α ≤ μ := by
  refine csSup_le ⟨0, klEntryBellmanAdmissible_zero_mem hp hp_odd hc hB hα⟩ fun ρ ⟨h, hh, hsub⟩ => ?_
  have hsum_pos : 0 < ∑ u ∈ entryBand p c B, ν u * h u := by
    have hne : ∃ u₀ ∈ entryBand p c B, 0 < ν u₀ := by
      by_contra hall
      push Not at hall
      have hz : ∑ u ∈ entryBand p c B, ν u = 0 :=
        Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hν.1 u hu)
      linarith [hν.2]
    rcases hne with ⟨u₀, hu₀, hν₀⟩
    exact lt_of_lt_of_le (mul_pos hν₀ (hh u₀ hu₀))
      (Finset.single_le_sum (fun u hu => mul_nonneg (hν.1 u hu) (hh u hu).le) hu₀)
  have hchain : ρ * ∑ u ∈ entryBand p c B, ν u * h u ≤
      μ * ∑ u ∈ entryBand p c B, ν u * h u :=
    calc ρ * ∑ u ∈ entryBand p c B, ν u * h u
        = ∑ u ∈ entryBand p c B, ν u * (ρ * h u) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ entryBand p c B, ν u * klEntryBellmanOp p c B α h u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hsub u hu) (hν.1 u hu)
      _ ≤ ∑ u ∈ entryBand p c B, ν u * klCycleSum p c (B + 1) α (entryLift p c B α h) (σ u) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
              (klBellmanOp_le_klCycleSum (hσ u hu)) (hν.1 u hu)
      _ ≤ μ * ∑ u ∈ entryBand p c B, ν u * h u := hdual h hh
  exact le_of_mul_le_mul_right hchain hsum_pos

/-- **Combined same-level Collatz-Wielandt weak duality & dual-measure minmax sandwich.** -/
theorem entry_cw_weak_duality_and_minmax {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMin p c B α v ≤ klEntryBellmanRadius p c B α ∧
    klEntryBellmanRadius p c B α ≤ entryCWMax p c B α v ∧
    (∀ ν : ℕ → ℝ, IsEntryProbMeasure p c B ν →
      entryCWMin p c B α v ≤ entryBandExpect p c B ν (entryCWRatio p c B α v) ∧
      entryBandExpect p c B ν (entryCWRatio p c B α v) ≤ entryCWMax p c B α v) ∧
    (∃ ν₁ ν₂ : ℕ → ℝ, IsEntryProbMeasure p c B ν₁ ∧ IsEntryProbMeasure p c B ν₂ ∧
      entryBandExpect p c B ν₁ (entryCWRatio p c B α v) = entryCWMin p c B α v ∧
      entryBandExpect p c B ν₂ (entryCWRatio p c B α v) = entryCWMax p c B α v) := by
  have hne := entryBand_nonempty hp hp_odd hc hB
  obtain ⟨u₁, hu₁, heq₁⟩ := Finset.exists_mem_eq_inf' hne (entryCWRatio p c B α v)
  obtain ⟨u₂, hu₂, heq₂⟩ := Finset.exists_mem_eq_sup' hne (entryCWRatio p c B α v)
  refine ⟨entryCWMin_le_radius hp hp_odd hc hB hα hv,
    radius_le_entryCWMax hp hp_odd hc hB hα hv,
    fun ν hν => by
      rw [entryCWMin_eq_inf' hp hp_odd hc hB, entryCWMax_eq_sup' hp hp_odd hc hB]
      exact entryBandExpect_between_inf_sup hne hν,
    ⟨fun u => if u = u₁ then 1 else 0, fun u => if u = u₂ then 1 else 0,
      entryDirac_isProbMeasure hu₁, entryDirac_isProbMeasure hu₂,
      by rw [entryBandExpect_dirac _ hu₁, entryCWMin_eq_inf' hp hp_odd hc hB, heq₁],
      by rw [entryBandExpect_dirac _ hu₂, entryCWMax_eq_sup' hp hp_odd hc hB, heq₂]⟩⟩

/-- **Exact parent-projection (`π u = u % p ^ (B - 1)`) Collatz-Wielandt sandwich:**
For `2 ≤ B` and positive `v` on `entryBand p c (B - 1)`. -/
theorem entry_cw_parent_proj_sandwich {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 2 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c (B - 1), 0 < v u) :
    entryCWParentMin p c B α v ≤ klEntryBellmanRadius p c B α ∧
    klEntryBellmanRadius p c B α ≤ entryCWParentMax p c B α v := by
  have hvπ : ∀ u ∈ entryBand p c B, 0 < v (entryParentProj p B u) :=
    fun _ hu => hv _ (entryParentProj_mem_entryBand hp hB hu)
  exact ⟨entryCWMin_le_radius hp hp_odd hc (by omega) hα hvπ,
    radius_le_entryCWMax hp hp_odd hc (by omega) hα hvπ⟩

/-! ## 3. Multi-Step Iterated Entry-Band Cone Submultiplicativity -/

/-- On every dead coset `w ∈ coprimeModP p B \ activeTwoCoset p c B`, `klBellmanOp` vanishes
identically for every function `f : ℕ → ℝ` (including `p = 7` dead cosets `{3, 5, 6} mod 7`). -/
lemma klBellmanOp_eq_zero_of_not_mem_activeTwoCoset {p B w : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B)
    (hw : w ∈ coprimeModP p B) (hdead : w ∉ activeTwoCoset p c B) :
    klBellmanOp p c B α f w = 0 := by
  obtain ⟨r, hr⟩ := liftFiber_nonempty hp hB hw
  have hcycle_zero : ∀ s ∈ liftFiber p B w, klCycleSum p c (B + 1) α f s = 0 := by
    intro s hs
    unfold klCycleSum
    have hsum0 : ∑ i ∈ Finset.range (Nat.totient (p ^ (B + 1))),
        (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (B + 1) f (mul2PowP p (B + 1) i s) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hnot : ¬ ((2 : ℤ) * (mul2PowP p (B + 1) i s : ℤ) ≡ c [ZMOD (p : ℤ)]) := by
          intro h2
          have hs_mod : (s : ℤ) ≡ (w : ℤ) [ZMOD (p : ℤ)] := by
            have hnat : s % p ^ B = w % p ^ B := by
              rw [(mem_liftFiber_iff.mp hs).2, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hw).1]
            exact (Int.natCast_modEq_iff.mpr hnat).of_dvd
              (by exact_mod_cast dvd_pow_self p (by omega : B ≠ 0))
          have hpow : (2 : ℤ) ^ (i + 1) * (w : ℤ) ≡ c [ZMOD (p : ℤ)] := by
            have hm := (mul2PowP_modEq_p (p := p) (k := B + 1) (j := i) (r := s) (by omega)).mul_left 2
            have heq : (2 : ℤ) * ((2 : ℤ) ^ i * (s : ℤ)) = (2 : ℤ) ^ (i + 1) * (s : ℤ) := by
              rw [pow_succ']; ring
            rw [heq] at hm
            exact ((hs_mod.symm.mul_left ((2 : ℤ) ^ (i + 1))).trans hm.symm).trans h2
          set d := orderOf (2 : ZMod p)
          have hd_pos : 0 < d := orderOf_two_mod_p_pos hp hp_odd
          set q := (i + 1) % d
          set j := (d - q) % d
          have hj_lt : j < d := Nat.mod_lt _ hd_pos
          have hsum_dvd : d ∣ (j + (i + 1)) := by
            refine Nat.dvd_of_mod_eq_zero ?_
            have hq_lt : q < d := Nat.mod_lt _ hd_pos
            rw [Nat.add_mod, Nat.mod_mod]
            change ((d - q) % d + q) % d = 0
            by_cases hq0 : q = 0
            · rw [hq0]; simp
            · rw [Nat.mod_eq_of_lt (by omega : d - q < d), Nat.sub_add_cancel hq_lt.le, Nat.mod_self]
          rcases hsum_dvd with ⟨t, ht⟩
          have h2ji : (2 : ℤ) ^ (j + (i + 1)) ≡ 1 [ZMOD (p : ℤ)] := by
            rw [ht, pow_mul]; simpa using (KrasikovHalvingChainEntryBandBase.two_pow_orderOf_modEq_one (p := p)).pow t
          have hw_act : (w : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)] := by
            have hm := hpow.mul_left ((2 : ℤ) ^ j)
            rw [← mul_assoc, ← pow_add] at hm
            have h1w : (w : ℤ) ≡ (2 : ℤ) ^ (j + (i + 1)) * (w : ℤ) [ZMOD (p : ℤ)] := by
              simpa using h2ji.symm.mul_right (w : ℤ)
            exact h1w.trans hm
          exact hdead (Finset.mem_filter.mpr ⟨hw, j, Finset.mem_range.mpr hj_lt, hw_act⟩)
        rw [dualCP_eq_zero_of_not_two_mul_modEq hp hp_odd hB hnot, mul_zero]
    dsimp only; rw [hsum0, mul_zero]
  unfold klBellmanOp
  rw [dite_eq_left ⟨r, hr⟩]
  exact le_antisymm ((Finset.inf'_le _ hr).trans_eq (hcycle_zero r hr))
    (Finset.le_inf' _ _ fun s hs => (hcycle_zero s hs).ge)

/-- Exact intertwining `L_B(E(h))(w) = E(L_{entry, B}(h))(w)` on ALL of `coprimeModP p B`. -/
theorem klBellmanOp_entryLift_intertwining_all {p B w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ coprimeModP p B) :
    klBellmanOp p c B α (entryLift p c B α h) w =
      entryLift p c B α (klEntryBellmanOp p c B α h) w := by
  by_cases ha : w ∈ activeTwoCoset p c B
  · exact klBellmanOp_entryLift_intertwining hp hp_odd hc hB hα ha
  · rw [klBellmanOp_eq_zero_of_not_mem_activeTwoCoset hp hp_odd hB hw ha,
        entryLift_eq_zero_of_not_mem_activeTwoCoset hw ha]

lemma klBellmanOp_iter_congr_on {p B m w : ℕ} {c : ℤ} {α : ℝ} {f g : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hw : w ∈ coprimeModP p B)
    (heq : ∀ x ∈ coprimeModP p B, f x = g x) :
    (klBellmanOp p c B α)^[m] f w = (klBellmanOp p c B α)^[m] g w := by
  induction m generalizing w with
  | zero => exact heq w hw
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact klBellmanOp_congr_on hp hB hw fun x hx => ih hx

/-- Exact `m`-step intertwining of `klBellmanOp^[m]` and `klEntryBellmanOp^[m]` via `entryLift`
on ALL of `coprimeModP p B`. -/
theorem klBellmanOp_iter_entryLift_intertwining {p B m w : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ coprimeModP p B) :
    (klBellmanOp p c B α)^[m] (entryLift p c B α h) w =
      entryLift p c B α ((klEntryBellmanOp p c B α)^[m] h) w := by
  induction m generalizing h w with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [klBellmanOp_iter_congr_on hp hB hw fun x hx =>
        klBellmanOp_entryLift_intertwining_all hp hp_odd hc hB hα hx]
      exact ih hw

lemma klEntryBellmanOp_iter_nonneg {p B m u : ℕ} {c : ℤ} {α : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hh : ∀ x ∈ entryBand p c B, 0 ≤ h x) :
    0 ≤ (klEntryBellmanOp p c B α)^[m] h u := by
  induction m generalizing u with
  | zero => exact hh u hu
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu fun x hx => ih hx

lemma klEntryBellmanOp_iter_mono {p B m u : ℕ} {c : ℤ} {α : ℝ} {h₁ h₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hle : ∀ x ∈ entryBand p c B, h₁ x ≤ h₂ x) :
    (klEntryBellmanOp p c B α)^[m] h₁ u ≤ (klEntryBellmanOp p c B α)^[m] h₂ u := by
  induction m generalizing u with
  | zero => exact hle u hu
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact klEntryBellmanOp_mono hp hp_odd hc hB hα hu fun x hx => ih hx

lemma klEntryBellmanOp_iter_const_mul {p B m u : ℕ} {c : ℤ} {α t : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : u ∈ entryBand p c B) :
    (klEntryBellmanOp p c B α)^[m] (fun x => t * h x) u =
      t * (klEntryBellmanOp p c B α)^[m] h u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc klEntryBellmanOp p c B α ((klEntryBellmanOp p c B α)^[m] (fun x => t * h x)) u
          = klEntryBellmanOp p c B α (fun x => t * (klEntryBellmanOp p c B α)^[m] h x) u :=
              klEntryBellmanOp_congr_on hp hp_odd hc hB hu fun x hx => ih hx
        _ = t * klEntryBellmanOp p c B α ((klEntryBellmanOp p c B α)^[m] h) u :=
              klEntryBellmanOp_const_mul hp hB ht hu

/-- Minimum `m`-step Collatz-Wielandt ratio `min_{u ∈ E_B} (L_entry^[m] v)(u) / v(u)`. -/
def entryCWMinIter (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B).Nonempty then
    (entryBand p c B).inf' h (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u)
  else 0

/-- Maximum `m`-step Collatz-Wielandt ratio `max_{u ∈ E_B} (L_entry^[m] v)(u) / v(u)`. -/
def entryCWMaxIter (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B).Nonempty then
    (entryBand p c B).sup' h (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u)
  else 0

lemma entryCWMinIter_eq_inf' {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    entryCWMinIter p c B α m v =
      (entryBand p c B).inf' (entryBand_nonempty hp hp_odd hc hB)
        (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u) :=
  dite_eq_left (entryBand_nonempty hp hp_odd hc hB)

lemma entryCWMaxIter_eq_sup' {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    entryCWMaxIter p c B α m v =
      (entryBand p c B).sup' (entryBand_nonempty hp hp_odd hc hB)
        (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u) :=
  dite_eq_left (entryBand_nonempty hp hp_odd hc hB)

lemma entryCWMinIter_one_eq {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ} :
    entryCWMinIter p c B α 1 v = entryCWMin p c B α v := rfl

lemma entryCWMaxIter_one_eq {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ} :
    entryCWMaxIter p c B α 1 v = entryCWMax p c B α v := rfl

lemma entryCWMinIter_nonneg {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    0 ≤ entryCWMinIter p c B α m v := by
  rw [entryCWMinIter_eq_inf' hp hp_odd hc hB, Finset.le_inf'_iff]
  intro u hu
  exact div_nonneg (klEntryBellmanOp_iter_nonneg hp hp_odd hc hB hα hu fun x hx => (hv x hx).le)
    (hv u hu).le

/-- **Supermultiplicativity of the iterated entry-band cone lower ratio:**
`entryCWMinIter m₁ v * entryCWMinIter m₂ v ≤ entryCWMinIter (m₁ + m₂) v`. -/
theorem entryCWMinIter_supermult {p B m₁ m₂ : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMinIter p c B α m₁ v * entryCWMinIter p c B α m₂ v ≤
      entryCWMinIter p c B α (m₁ + m₂) v := by
  set c₁ := entryCWMinIter p c B α m₁ v
  set c₂ := entryCWMinIter p c B α m₂ v
  have hc₁_nn : 0 ≤ c₁ := entryCWMinIter_nonneg hp hp_odd hc hB hα hv
  have h1 : ∀ u ∈ entryBand p c B, c₁ * v u ≤ (klEntryBellmanOp p c B α)^[m₁] v u := fun u hu => by
    refine (le_div_iff₀ (hv u hu)).mp ?_
    change entryCWMinIter p c B α m₁ v ≤ _
    rw [entryCWMinIter_eq_inf' hp hp_odd hc hB]; exact Finset.inf'_le _ hu
  have h2 : ∀ u ∈ entryBand p c B, c₂ * v u ≤ (klEntryBellmanOp p c B α)^[m₂] v u := fun u hu => by
    refine (le_div_iff₀ (hv u hu)).mp ?_
    change entryCWMinIter p c B α m₂ v ≤ _
    rw [entryCWMinIter_eq_inf' hp hp_odd hc hB]; exact Finset.inf'_le _ hu
  rw [entryCWMinIter_eq_inf' hp hp_odd hc hB, Finset.le_inf'_iff]
  intro u hu
  rw [le_div_iff₀ (hv u hu), Nat.add_comm m₁ m₂, Function.iterate_add_apply]
  calc c₁ * c₂ * v u
      = c₁ * (c₂ * v u) := by ring
    _ ≤ c₁ * (klEntryBellmanOp p c B α)^[m₂] v u := mul_le_mul_of_nonneg_left (h2 u hu) hc₁_nn
    _ = (klEntryBellmanOp p c B α)^[m₂] (fun x => c₁ * v x) u :=
          (klEntryBellmanOp_iter_const_mul hp hp_odd hc hB hc₁_nn hu).symm
    _ ≤ (klEntryBellmanOp p c B α)^[m₂] ((klEntryBellmanOp p c B α)^[m₁] v) u :=
          klEntryBellmanOp_iter_mono hp hp_odd hc hB hα hu h1

lemma entryCWMaxIter_nonneg {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    0 ≤ entryCWMaxIter p c B α m v := by
  obtain ⟨u₀, hu₀⟩ := entryBand_nonempty hp hp_odd hc hB
  have hnn : 0 ≤ (klEntryBellmanOp p c B α)^[m] v u₀ / v u₀ :=
    div_nonneg (klEntryBellmanOp_iter_nonneg hp hp_odd hc hB hα hu₀ fun x hx => (hv x hx).le)
      (hv u₀ hu₀).le
  rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB]
  exact hnn.trans (Finset.le_sup' (fun x => (klEntryBellmanOp p c B α)^[m] v x / v x) hu₀)

/-- **Non-circular `m`-step cone lower bound (via super-additive geometric-series witness):**
`(entryCWMinIter p c B α m v) ^ (1 / m) ≤ klEntryBellmanRadius p c B α`. -/
theorem entryCWMinIter_rpow_le_radius {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ≤ klEntryBellmanRadius p c B α := by
  set r_m := entryCWMinIter p c B α m v
  have hr_nn : 0 ≤ r_m := entryCWMinIter_nonneg hp hp_odd hc hB hα hv
  set μ : ℝ := r_m ^ (1 / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases hμ_pos : 0 < μ
  · have hμ_pow : μ ^ m = r_m := by
      dsimp only [μ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_nn]
      simp [hm_pos.ne']
    let f : ℕ → ℕ → ℝ := fun k x => (μ ^ k)⁻¹ * (klEntryBellmanOp p c B α)^[k] v x
    let g : ℕ → ℝ := fun x => ∑ k ∈ Finset.range m, f k x
    have hg_pos : ∀ u ∈ entryBand p c B, 0 < g u := fun u hu => by
      have h0 : f 0 u = v u := by simp [f]
      have hnn : ∀ k ∈ Finset.range m, 0 ≤ f k u := fun k _ =>
        mul_nonneg (inv_nonneg.mpr (pow_nonneg hμ_pos.le k))
          (klEntryBellmanOp_iter_nonneg hp hp_odd hc hB hα hu fun x hx => (hv x hx).le)
      exact lt_of_lt_of_le (h0.symm ▸ hv u hu)
        (Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : 0 < m)))
    have hg_sub : ∀ u ∈ entryBand p c B, μ * g u ≤ klEntryBellmanOp p c B α g u := fun u hu => by
      have htail : f 0 u ≤ f m u := by
        have hle : r_m * v u ≤ (klEntryBellmanOp p c B α)^[m] v u := by
          refine (le_div_iff₀ (hv u hu)).mp ?_
          change entryCWMinIter p c B α m v ≤ _
          rw [entryCWMinIter_eq_inf' hp hp_odd hc hB]; exact Finset.inf'_le _ hu
        dsimp only [f]; rw [pow_zero, inv_one, one_mul, Function.iterate_zero_apply,
          le_inv_mul_iff₀ (pow_pos hμ_pos m), hμ_pow]
        exact hle
      have hshift : μ * g u ≤ ∑ k ∈ Finset.range m, μ * f (k + 1) u := by
        dsimp only [g]; rw [Finset.mul_sum]
        cases m with
        | zero => omega
        | succ n =>
            have h1 := Finset.sum_range_succ (fun k => μ * f k u) (n + 1)
            have h2 := Finset.sum_range_succ' (fun k => μ * f k u) (n + 1)
            linarith [mul_le_mul_of_nonneg_left htail hμ_pos.le]
      have hterm : ∀ k ∈ Finset.range m, μ * f (k + 1) u = klEntryBellmanOp p c B α (f k) u :=
        fun k _ => by
          dsimp only [f]
          rw [klEntryBellmanOp_const_mul hp hB (inv_nonneg.mpr (pow_nonneg hμ_pos.le k)) hu,
              Function.iterate_succ_apply', pow_succ]
          field_simp [hμ_pos.ne']
      calc μ * g u
          ≤ ∑ k ∈ Finset.range m, μ * f (k + 1) u := hshift
        _ = ∑ k ∈ Finset.range m, klEntryBellmanOp p c B α (f k) u :=
              Finset.sum_congr rfl hterm
        _ ≤ klEntryBellmanOp p c B α g u :=
              klEntryBellmanOp_finset_sum_ge hp hB hu (Finset.range m) f
    exact le_csSup (klEntryBellmanAdmissible_bddAbove hp hp_odd hc hB hα) ⟨g, hg_pos, hg_sub⟩
  · have hμ_zero : μ = 0 := le_antisymm (not_lt.mp hμ_pos) (Real.rpow_nonneg hr_nn _)
    rw [hμ_zero]
    exact le_csSup (klEntryBellmanAdmissible_bddAbove hp hp_odd hc hB hα)
      (klEntryBellmanAdmissible_zero_mem hp hp_odd hc hB hα)

/-- **Non-circular `m`-step cone upper bound:**
`klEntryBellmanRadius p c B α ≤ (entryCWMaxIter p c B α m v) ^ (1 / m)`. -/
theorem radius_le_entryCWMaxIter_rpow {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    klEntryBellmanRadius p c B α ≤ (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) := by
  have hne := entryBand_nonempty hp hp_odd hc hB
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine csSup_le ⟨0, klEntryBellmanAdmissible_zero_mem hp hp_odd hc hB hα⟩ fun ρ ⟨h, hh, hsub⟩ => ?_
  by_cases hρ_pos : 0 < ρ
  · have hiter : ∀ k : ℕ, ∀ u ∈ entryBand p c B,
        ρ ^ k * h u ≤ (klEntryBellmanOp p c B α)^[k] h u := fun k => by
      induction k with
      | zero => intro u _; simp
      | succ k ih =>
          intro u hu
          rw [Function.iterate_succ_apply, pow_succ]
          calc ρ ^ k * ρ * h u
              = ρ * (ρ ^ k * h u) := by ring
            _ ≤ ρ * (klEntryBellmanOp p c B α)^[k] h u :=
                  mul_le_mul_of_nonneg_left (ih u hu) hρ_pos.le
            _ = (klEntryBellmanOp p c B α)^[k] (fun x => ρ * h x) u :=
                  (klEntryBellmanOp_iter_const_mul hp hp_odd hc hB hρ_pos.le hu).symm
            _ ≤ (klEntryBellmanOp p c B α)^[k] (klEntryBellmanOp p c B α h) u :=
                  klEntryBellmanOp_iter_mono hp hp_odd hc hB hα hu hsub
    obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun u => h u / v u)
    set t : ℝ := h u₀ / v u₀
    have ht_pos : 0 < t := div_pos (hh u₀ hu₀) (hv u₀ hu₀)
    have hle_tv : ∀ u ∈ entryBand p c B, h u ≤ t * v u := fun u hu =>
      (div_le_iff₀ (hv u hu)).mp (by simpa [t, hmax] using Finset.le_sup' (fun x => h x / v x) hu)
    have heq_u₀ : h u₀ = t * v u₀ := by dsimp [t]; field_simp [(hv u₀ hu₀).ne']
    have hstep : ρ ^ m * (t * v u₀) ≤ t * (klEntryBellmanOp p c B α)^[m] v u₀ :=
      calc ρ ^ m * (t * v u₀)
          = ρ ^ m * h u₀ := by rw [heq_u₀]
        _ ≤ (klEntryBellmanOp p c B α)^[m] h u₀ := hiter m u₀ hu₀
        _ ≤ (klEntryBellmanOp p c B α)^[m] (fun x => t * v x) u₀ :=
              klEntryBellmanOp_iter_mono hp hp_odd hc hB hα hu₀ hle_tv
        _ = t * (klEntryBellmanOp p c B α)^[m] v u₀ :=
              klEntryBellmanOp_iter_const_mul hp hp_odd hc hB ht_pos.le hu₀
    have hpow_le : ρ ^ m ≤ entryCWMaxIter p c B α m v := by
      have h1 : ρ ^ m ≤ (klEntryBellmanOp p c B α)^[m] v u₀ / v u₀ := by
        rw [le_div_iff₀ (hv u₀ hu₀)]; nlinarith [ht_pos]
      exact h1.trans (by
        rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB]
        exact Finset.le_sup' (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u) hu₀)
    calc ρ = (ρ ^ m) ^ (1 / (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; simp [hm_pos.ne']
      _ ≤ (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (pow_nonneg hρ_pos.le m) hpow_le (by positivity)
  · exact (not_lt.mp hρ_pos).trans (Real.rpow_nonneg (by
      obtain ⟨u₀, hu₀⟩ := hne
      have hnn : 0 ≤ (klEntryBellmanOp p c B α)^[m] v u₀ / v u₀ :=
        div_nonneg (klEntryBellmanOp_iter_nonneg hp hp_odd hc hB hα hu₀ fun x hx => (hv x hx).le)
          (hv u₀ hu₀).le
      refine hnn.trans ?_
      rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB]
      exact Finset.le_sup' (fun u => (klEntryBellmanOp p c B α)^[m] v u / v u) hu₀) _)

end

end CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase

-- APAF Bioinformatics | KrasikovEntryBandDualMeasureAndMinmaxBase.lean | Approved | 2026-12-27
