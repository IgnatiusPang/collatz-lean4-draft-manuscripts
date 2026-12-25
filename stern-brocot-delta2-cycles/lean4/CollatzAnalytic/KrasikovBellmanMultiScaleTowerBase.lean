/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-!
# Multi-Scale Bellman Cylinder Tower & Green's Function Sandwich (`#659` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) exact multi-scale structural laws for every
exact positive level-`B` (`B ≥ 2`) Bellman eigenpair `(μ, v)` across **all** odd primes
`p ≥ 3`, `p ∤ c`, and `α > 0` (zero `orderOf` hypothesis):

1. `cylMin`, `cylMax`, and `cylSpan` basic API (`cylMin_pos`, `cylMax_pos`, `cylMin_le_cylMax`,
   `cylSpan_nonneg`, `global_min_le_cylMin`, `cylMax_le_global_max`).
2. `cylMin_cylMax_two_map_hierarchy`: exact off-shell `×2`-invariance and on-shell two-map
   min/max sandwich at every depth `k + 2 ≤ B`, plus `cylSpan_off_shell_mul2_eq`.
3. `klCycleSum_le_of_two_map_ge` and `le_klCycleSum_of_two_map_le`: exact Euler-cycle unrolling
   lemmas for arbitrary level `m ≥ 1`.
4. `cylMin_cylMax_greens_function_sandwich`: exact pointwise Green's function sandwich at every
   depth `k + 2 ≤ B`.
5. `cylMin_super_eigenvector_and_cylMax_sub_eigenvector`: exact nonlinear super/sub-eigenvector
   descent across all scales.
-/

namespace CollatzAnalytic.KrasikovBellmanMultiScaleTowerBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-! ## 1. Multi-Scale Cylinder Extrema Definitions & Basic Bounds -/

/-- Recursive `k`-digit cylinder minimum of `v` at level `B - k`. -/
def cylMin (p B : ℕ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | k + 1 => fun w =>
      if h : (liftFiber p (B - (k + 1)) w).Nonempty then
        (liftFiber p (B - (k + 1)) w).inf' h (cylMin p B v k)
      else 0

/-- Recursive `k`-digit cylinder maximum of `v` at level `B - k`. -/
def cylMax (p B : ℕ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | k + 1 => fun w =>
      if h : (liftFiber p (B - (k + 1)) w).Nonempty then
        (liftFiber p (B - (k + 1)) w).sup' h (cylMax p B v k)
      else 0

/-- Recursive `k`-digit cylinder oscillation span `cylMax - cylMin`. -/
def cylSpan (p B : ℕ) (v : ℕ → ℝ) (k z : ℕ) : ℝ :=
  cylMax p B v k z - cylMin p B v k z

lemma cylMin_succ_eq {p B k w : ℕ} {v : ℕ → ℝ}
    (hp : p.Prime) (hk : k + 1 ≤ B - 1) (hw : w ∈ coprimeModP p (B - (k + 1))) :
    cylMin p B v (k + 1) w =
      (liftFiber p (B - (k + 1)) w).inf' (liftFiber_nonempty hp (by omega) hw) (cylMin p B v k) := by
  simp only [cylMin]
  exact dite_eq_left (liftFiber_nonempty hp (by omega) hw)

lemma cylMax_succ_eq {p B k w : ℕ} {v : ℕ → ℝ}
    (hp : p.Prime) (hk : k + 1 ≤ B - 1) (hw : w ∈ coprimeModP p (B - (k + 1))) :
    cylMax p B v (k + 1) w =
      (liftFiber p (B - (k + 1)) w).sup' (liftFiber_nonempty hp (by omega) hw) (cylMax p B v k) := by
  simp only [cylMax]
  exact dite_eq_left (liftFiber_nonempty hp (by omega) hw)

lemma cylMin_pos {p B : ℕ} {v : ℕ → ℝ} (hp : p.Prime)
    (hv : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ∀ k, k ≤ B - 1 → ∀ z ∈ coprimeModP p (B - k), 0 < cylMin p B v k z
  | 0, _, z, hz => by simpa [cylMin] using hv z (by simpa using hz)
  | k + 1, hk, w, hw => by
      rw [cylMin_succ_eq hp hk hw, Finset.lt_inf'_iff]
      intro r hr
      have hr_mem : r ∈ coprimeModP p (B - k) := by
        simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hr).1
      exact cylMin_pos hp hv k (by omega) r hr_mem

lemma cylMax_pos {p B : ℕ} {v : ℕ → ℝ} (hp : p.Prime)
    (hv : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ∀ k, k ≤ B - 1 → ∀ z ∈ coprimeModP p (B - k), 0 < cylMax p B v k z
  | 0, _, z, hz => by simpa [cylMax] using hv z (by simpa using hz)
  | k + 1, hk, w, hw => by
      rw [cylMax_succ_eq hp hk hw]
      have hne := liftFiber_nonempty hp (by omega : 1 ≤ B - (k + 1)) hw
      rcases hne with ⟨r, hr⟩
      have hr_mem : r ∈ coprimeModP p (B - k) := by
        simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hr).1
      exact (cylMax_pos hp hv k (by omega) r hr_mem).trans_le (Finset.le_sup' _ hr)

lemma cylMin_le_cylMax {p B : ℕ} {v : ℕ → ℝ} (hp : p.Prime) :
    ∀ k, k ≤ B - 1 → ∀ z ∈ coprimeModP p (B - k), cylMin p B v k z ≤ cylMax p B v k z
  | 0, _, _, _ => le_rfl
  | k + 1, hk, w, hw => by
      rw [cylMin_succ_eq hp hk hw, cylMax_succ_eq hp hk hw]
      have hne := liftFiber_nonempty hp (by omega : 1 ≤ B - (k + 1)) hw
      rcases hne with ⟨r, hr⟩
      have hr_mem : r ∈ coprimeModP p (B - k) := by
        simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hr).1
      exact (Finset.inf'_le _ hr).trans
        ((cylMin_le_cylMax hp k (by omega) r hr_mem).trans (Finset.le_sup' _ hr))

lemma cylSpan_nonneg {p B k z : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (hk : k ≤ B - 1)
    (hz : z ∈ coprimeModP p (B - k)) : 0 ≤ cylSpan p B v k z :=
  sub_nonneg.mpr (cylMin_le_cylMax hp k hk z hz)

lemma global_min_le_cylMin {p B : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (hB : 1 ≤ B) :
    ∀ k, k ≤ B - 1 → ∀ z ∈ coprimeModP p (B - k),
      (coprimeModP p B).inf' (coprimeModP_nonempty hp hB) v ≤ cylMin p B v k z
  | 0, _, z, hz => Finset.inf'_le v (by simpa using hz)
  | k + 1, hk, w, hw => by
      rw [cylMin_succ_eq hp hk hw, Finset.le_inf'_iff]
      intro r hr
      have hr_mem : r ∈ coprimeModP p (B - k) := by
        simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hr).1
      exact global_min_le_cylMin hp hB k (by omega) r hr_mem

lemma cylMax_le_global_max {p B : ℕ} {v : ℕ → ℝ} (hp : p.Prime) (hB : 1 ≤ B) :
    ∀ k, k ≤ B - 1 → ∀ z ∈ coprimeModP p (B - k),
      cylMax p B v k z ≤ (coprimeModP p B).sup' (coprimeModP_nonempty hp hB) v
  | 0, _, z, hz => Finset.le_sup' v (by simpa using hz)
  | k + 1, hk, w, hw => by
      rw [cylMax_succ_eq hp hk hw, Finset.sup'_le_iff]
      intro r hr
      have hr_mem : r ∈ coprimeModP p (B - k) := by
        simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hr).1
      exact cylMax_le_global_max hp hB k (by omega) r hr_mem

/-! ## 2. Theorem 1: Multi-Scale Cylinder Two-Map Hierarchy -/

/-- **Theorem 1 (`cylMin_cylMax_two_map_hierarchy`):**
At every depth `k` with `k + 2 ≤ B`, `cylMin` and `cylMax` satisfy the exact off-shell
`×2`-law and the exact on-shell two-map min/max sandwich. -/
theorem cylMin_cylMax_two_map_hierarchy {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    ∀ k, k + 2 ≤ B →
      (∀ z ∈ coprimeModP p (B - k), z ∉ oddChildLevel2Shell p c (B - k - 1) →
        cylMin p B v k z = (2 : ℝ) ^ (-α) * cylMin p B v k (mul2PowP p (B - k) 1 z) ∧
        cylMax p B v k z = (2 : ℝ) ^ (-α) * cylMax p B v k (mul2PowP p (B - k) 1 z)) ∧
      (∀ y ∈ coprimeModP p (B - k - 1),
        let z := oddChildModP p c (B - k) y
        (2 : ℝ) ^ (-α) * μ * cylMin p B v k (mul2PowP p (B - k) 1 z) +
          ((p : ℝ) / 2) ^ α * cylMin p B v (k + 1) y ≤ μ * cylMin p B v k z ∧
        μ * cylMax p B v k z ≤
          (2 : ℝ) ^ (-α) * μ * cylMax p B v k (mul2PowP p (B - k) 1 z) +
            ((p : ℝ) / 2) ^ α * cylMax p B v (k + 1) y)
  | 0, _ => by
      constructor
      · intro z hz hoff
        have h := bellman_eigenvector_off_shell_mul2_eq hp hp_odd hc hB hα heig
          (by simpa using hz) (by simpa using hoff)
        exact ⟨by simpa [cylMin] using h, by simpa [cylMax] using h⟩
      · intro y hy
        dsimp only
        have hs := bellman_eigenvector_shell_two_map_sandwich hp hp_odd hc hB hα heig
          (by simpa using hy)
        have hne := liftFiber_nonempty hp (by omega : 1 ≤ B - 1) (by simpa using hy)
        have hm_eq : cylMin p B v 1 y = (liftFiber p (B - 1) y).inf' hne v :=
          cylMin_succ_eq hp (by omega) (by simpa using hy)
        have hM_eq : cylMax p B v 1 y = (liftFiber p (B - 1) y).sup' hne v :=
          cylMax_succ_eq hp (by omega) (by simpa using hy)
        exact ⟨by show (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 (oddChildModP p c B y)) +
                  ((p : ℝ) / 2) ^ α * cylMin p B v 1 y ≤ μ * v (oddChildModP p c B y)
                  rw [hm_eq]; exact hs.1,
               by show μ * v (oddChildModP p c B y) ≤
                  (2 : ℝ) ^ (-α) * μ * v (mul2PowP p B 1 (oddChildModP p c B y)) +
                  ((p : ℝ) / 2) ^ α * cylMax p B v 1 y
                  rw [hM_eq]; exact hs.2⟩
  | k + 1, hk => by
      rcases cylMin_cylMax_two_map_hierarchy hp hp_odd hc hB hα heig k (by omega) with
        ⟨ih_off, ih_on⟩
      set m : ℕ := B - (k + 1)
      have hm_ge2 : 2 ≤ m := by omega
      have hBk_eq : B - k = m + 1 := by omega
      have hq_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
      have hwo_pos : 0 < ((p : ℝ) / 2) ^ α :=
        Real.rpow_pos_of_pos (by have := hp.pos; positivity) _
      have hμ_pos : 0 < μ := heig.1
      have hlift_off : ∀ z ∈ coprimeModP p m, z ∉ oddChildLevel2Shell p c (m - 1) →
          ∀ r ∈ liftFiber p m z,
            cylMin p B v k r = (2 : ℝ) ^ (-α) * cylMin p B v k (mul2PowP p (m + 1) 1 r) ∧
            cylMax p B v k r = (2 : ℝ) ^ (-α) * cylMax p B v k (mul2PowP p (m + 1) 1 r) := by
        intro z _ hz_off r hr
        rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
        have hr_off : r ∉ oddChildLevel2Shell p c m := fun hsh =>
          hz_off (hrm ▸ (oddChildLevel2Shell_lift_iff hp hm_ge2 hr_mem).mp hsh)
        have h := ih_off r (by simpa [hBk_eq] using hr_mem) (by simpa [hBk_eq] using hr_off)
        simpa [hBk_eq] using h
      have hshell_lift : ∀ y ∈ coprimeModP p (m - 1),
          ∀ r ∈ liftFiber p m (oddChildModP p c m y),
            ∃ y' ∈ liftFiber p (m - 1) y, r = oddChildModP p c (m + 1) y' := by
        intro y hy r hr
        rcases mem_liftFiber_iff.mp hr with ⟨hr_mem, hrm⟩
        have hz_sh : oddChildModP p c m y ∈ oddChildLevel2Shell p c (m - 1) := by
          have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := m - 1) (c := c)
            hp hp_odd hc (by omega)).1
          rw [← himg]
          refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
          rw [show m - 1 + 1 = m by omega]
        have hr_sh : r ∈ oddChildLevel2Shell p c m :=
          (oddChildLevel2Shell_lift_iff hp hm_ge2 hr_mem).mpr (by rwa [hrm])
        have himgm := (oddChildModP_image_eq_level2_shell (p := p) (k := m) (c := c)
          hp hp_odd hc (by omega)).1
        rw [← himgm] at hr_sh
        rcases Finset.mem_image.mp hr_sh with ⟨y', hy', rfl⟩
        exact ⟨y', (oddChildModP_liftFiber_iff hp hp_odd hc hm_ge2 hy hy').mp hr, rfl⟩
      constructor
      · intro z hz hz_off
        have h2z : mul2PowP p m 1 z ∈ coprimeModP p m := mul2PowP_mem (j := 1) hp hp_odd (by omega) hz
        have hne_z := liftFiber_nonempty hp (by omega : 1 ≤ m) hz
        have hne_2z := liftFiber_nonempty hp (by omega : 1 ≤ m) h2z
        have hbij := mul2PowP_bij_liftFiber hp hp_odd (by omega : 1 ≤ m) hz
        constructor
        · rw [cylMin_succ_eq hp (by omega) hz, cylMin_succ_eq hp (by omega) h2z]
          change (liftFiber p m z).inf' hne_z (cylMin p B v k) =
            (2 : ℝ) ^ (-α) * (liftFiber p m (mul2PowP p m 1 z)).inf' hne_2z (cylMin p B v k)
          refine le_antisymm ?_ ?_
          · rcases Finset.exists_mem_eq_inf' hne_2z (cylMin p B v k) with ⟨s, hs, hseq⟩
            rw [← hbij] at hs
            rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
            calc (liftFiber p m z).inf' hne_z (cylMin p B v k)
                ≤ cylMin p B v k r := Finset.inf'_le _ hr
              _ = (2 : ℝ) ^ (-α) * cylMin p B v k (mul2PowP p (m + 1) 1 r) :=
                  (hlift_off z hz hz_off r hr).1
              _ = (2 : ℝ) ^ (-α) * (liftFiber p m (mul2PowP p m 1 z)).inf' hne_2z (cylMin p B v k) := by
                  rw [hseq]
          · rcases Finset.exists_mem_eq_inf' hne_z (cylMin p B v k) with ⟨r, hr, hreq⟩
            rw [hreq, (hlift_off z hz hz_off r hr).1]
            exact mul_le_mul_of_nonneg_left
              (Finset.inf'_le _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)) hq_pos.le
        · rw [cylMax_succ_eq hp (by omega) hz, cylMax_succ_eq hp (by omega) h2z]
          change (liftFiber p m z).sup' hne_z (cylMax p B v k) =
            (2 : ℝ) ^ (-α) * (liftFiber p m (mul2PowP p m 1 z)).sup' hne_2z (cylMax p B v k)
          refine le_antisymm ?_ ?_
          · rcases Finset.exists_mem_eq_sup' hne_z (cylMax p B v k) with ⟨r, hr, hreq⟩
            rw [hreq, (hlift_off z hz hz_off r hr).2]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)) hq_pos.le
          · rcases Finset.exists_mem_eq_sup' hne_2z (cylMax p B v k) with ⟨s, hs, hseq⟩
            rw [← hbij] at hs
            rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
            calc (2 : ℝ) ^ (-α) * (liftFiber p m (mul2PowP p m 1 z)).sup' hne_2z (cylMax p B v k)
                = (2 : ℝ) ^ (-α) * cylMax p B v k (mul2PowP p (m + 1) 1 r) := by rw [hseq]
              _ = cylMax p B v k r := ((hlift_off z hz hz_off r hr).2).symm
              _ ≤ (liftFiber p m z).sup' hne_z (cylMax p B v k) := Finset.le_sup' _ hr
      · intro y hy
        dsimp only
        set z := oddChildModP p c m y
        have hz : z ∈ coprimeModP p m := oddChildModP_mem hp hp_odd hc (by omega)
        have h2z : mul2PowP p m 1 z ∈ coprimeModP p m := mul2PowP_mem (j := 1) hp hp_odd (by omega) hz
        have hne_z := liftFiber_nonempty hp (by omega : 1 ≤ m) hz
        have hne_2z := liftFiber_nonempty hp (by omega : 1 ≤ m) h2z
        have hne_y := liftFiber_nonempty hp (by omega : 1 ≤ m - 1) hy
        have hbij := mul2PowP_bij_liftFiber hp hp_odd (by omega : 1 ≤ m) hz
        change (2 : ℝ) ^ (-α) * μ * cylMin p B v (k + 1) (mul2PowP p m 1 z) +
              ((p : ℝ) / 2) ^ α * cylMin p B v (k + 2) y ≤ μ * cylMin p B v (k + 1) z ∧
            μ * cylMax p B v (k + 1) z ≤
              (2 : ℝ) ^ (-α) * μ * cylMax p B v (k + 1) (mul2PowP p m 1 z) +
                ((p : ℝ) / 2) ^ α * cylMax p B v (k + 2) y
        have hlo_y : cylMin p B v (k + 2) y =
            (liftFiber p (m - 1) y).inf' hne_y (cylMin p B v (k + 1)) := by
          have := cylMin_succ_eq (p := p) (B := B) (k := k + 1) (w := y) (v := v) hp (by omega)
            (by simpa [show B - (k + 2) = m - 1 by omega] using hy)
          simpa [show B - (k + 2) = m - 1 by omega] using this
        have hhi_y : cylMax p B v (k + 2) y =
            (liftFiber p (m - 1) y).sup' hne_y (cylMax p B v (k + 1)) := by
          have := cylMax_succ_eq (p := p) (B := B) (k := k + 1) (w := y) (v := v) hp (by omega)
            (by simpa [show B - (k + 2) = m - 1 by omega] using hy)
          simpa [show B - (k + 2) = m - 1 by omega] using this
        rw [cylMin_succ_eq hp (by omega) hz, cylMin_succ_eq hp (by omega) h2z, hlo_y,
            cylMax_succ_eq hp (by omega) hz, cylMax_succ_eq hp (by omega) h2z, hhi_y]
        change (2 : ℝ) ^ (-α) * μ * (liftFiber p m (mul2PowP p m 1 z)).inf' hne_2z (cylMin p B v k) +
              ((p : ℝ) / 2) ^ α * (liftFiber p (m - 1) y).inf' hne_y (cylMin p B v (k + 1)) ≤
              μ * (liftFiber p m z).inf' hne_z (cylMin p B v k) ∧
            μ * (liftFiber p m z).sup' hne_z (cylMax p B v k) ≤
              (2 : ℝ) ^ (-α) * μ * (liftFiber p m (mul2PowP p m 1 z)).sup' hne_2z (cylMax p B v k) +
                ((p : ℝ) / 2) ^ α * (liftFiber p (m - 1) y).sup' hne_y (cylMax p B v (k + 1))
        constructor
        · rcases Finset.exists_mem_eq_inf' hne_z (cylMin p B v k) with ⟨r, hr, hreq⟩
          rcases hshell_lift y hy r hr with ⟨y', hy', rfl⟩
          have hy'_mem : y' ∈ coprimeModP p (B - k - 1) := by
            have := (mem_liftFiber_iff.mp hy').1
            simpa [show B - k - 1 = m by omega, show m - 1 + 1 = m by omega] using this
          have hon := (ih_on y' hy'_mem).1
          rw [show B - k = m + 1 by omega] at hon
          rw [hreq]
          have h1 : (liftFiber p m (mul2PowP p m 1 z)).inf' hne_2z (cylMin p B v k) ≤
              cylMin p B v k (mul2PowP p (m + 1) 1 (oddChildModP p c (m + 1) y')) :=
            Finset.inf'_le _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)
          have h2 : (liftFiber p (m - 1) y).inf' hne_y (cylMin p B v (k + 1)) ≤
              cylMin p B v (k + 1) y' := Finset.inf'_le _ hy'
          have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq_pos.le hμ_pos.le)
          have hm2 := mul_le_mul_of_nonneg_left h2 hwo_pos.le
          linarith
        · rcases Finset.exists_mem_eq_sup' hne_z (cylMax p B v k) with ⟨r, hr, hreq⟩
          rcases hshell_lift y hy r hr with ⟨y', hy', rfl⟩
          have hy'_mem : y' ∈ coprimeModP p (B - k - 1) := by
            have := (mem_liftFiber_iff.mp hy').1
            simpa [show B - k - 1 = m by omega, show m - 1 + 1 = m by omega] using this
          have hon := (ih_on y' hy'_mem).2
          rw [show B - k = m + 1 by omega] at hon
          rw [hreq]
          have h1 : cylMax p B v k (mul2PowP p (m + 1) 1 (oddChildModP p c (m + 1) y')) ≤
              (liftFiber p m (mul2PowP p m 1 z)).sup' hne_2z (cylMax p B v k) :=
            Finset.le_sup' _ (mul2PowP_liftFiber_mem hp hp_odd (by omega) hr)
          have h2 : cylMax p B v (k + 1) y' ≤
              (liftFiber p (m - 1) y).sup' hne_y (cylMax p B v (k + 1)) := Finset.le_sup' _ hy'
          have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq_pos.le hμ_pos.le)
          have hm2 := mul_le_mul_of_nonneg_left h2 hwo_pos.le
          linarith

lemma cylSpan_off_shell_mul2_eq {p B k z : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hk : k + 2 ≤ B) (hz : z ∈ coprimeModP p (B - k))
    (hz_off : z ∉ oddChildLevel2Shell p c (B - k - 1)) :
    cylSpan p B v k z = (2 : ℝ) ^ (-α) * cylSpan p B v k (mul2PowP p (B - k) 1 z) := by
  rcases (cylMin_cylMax_two_map_hierarchy hp hp_odd hc hB hα heig k hk).1 z hz hz_off with ⟨hm, hM⟩
  unfold cylSpan; rw [hm, hM]; ring

/-! ## 3. General Euler-Cycle Unrolling Lemmas & Theorems 2–3 -/

private lemma mul2PowP_step_ms {p m j s : ℕ} :
    mul2PowP p m 1 (mul2PowP p m j s) = mul2PowP p m (j + 1) s := by
  unfold mul2PowP
  rw [pow_one, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ']

private lemma euler_cycle_telescope {p m : ℕ} {α : ℝ} {f : ℕ → ℝ} {s : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hα : 0 < α) (hs : s ∈ coprimeModP p m) :
    ∑ j ∈ Finset.range (Nat.totient (p ^ m)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
          (f (mul2PowP p m j s) - (2 : ℝ) ^ (-α) * f (mul2PowP p m (j + 1) s)) =
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ m) : ℕ) : ℝ) * α)) * f s := by
  set D : ℕ := Nat.totient (p ^ m)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos m)
  let t : ℕ → ℝ := fun j => (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * f (mul2PowP p m j s)
  have hterm : ∀ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
        (f (mul2PowP p m j s) - (2 : ℝ) ^ (-α) * f (mul2PowP p m (j + 1) s)) =
      t j - t (j + 1) := by
    intro j _
    dsimp [t]
    have hpow : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α) =
        (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) * α) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    calc _ = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * f (mul2PowP p m j s) -
              ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α)) * f (mul2PowP p m (j + 1) s) := by
            ring
      _ = _ := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs0 : ∑ j ∈ Finset.range D, t j = t 0 + ∑ j ∈ Finset.range (D - 1), t (j + 1) := by
    have := Finset.sum_range_succ' t (D - 1)
    rwa [show D - 1 + 1 = D by omega, add_comm] at this
  have hs1 : ∑ j ∈ Finset.range D, t (j + 1) = (∑ j ∈ Finset.range (D - 1), t (j + 1)) + t D := by
    have := Finset.sum_range_succ (fun j => t (j + 1)) (D - 1)
    rwa [show D - 1 + 1 = D by omega] at this
  have ht0 : t 0 = f s := by
    dsimp [t]; rw [mul2PowP_zero (coprimeModP_mem_iff.mp hs).1]; simp
  have htD : t D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * f s := by
    dsimp [t]; rw [mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hs).1]
  linarith [hs0, hs1, ht0, htD]

/-- Exact Euler-cycle unrolling upper bound on `klCycleSum`. -/
lemma klCycleSum_le_of_two_map_ge {p m : ℕ} {c : ℤ} {α μ : ℝ} {f g : ℕ → ℝ} {s : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hm : 1 ≤ m)
    (hs : s ∈ coprimeModP p m)
    (hstep : ∀ r ∈ coprimeModP p m,
      (2 : ℝ) ^ (-α) * μ * f (mul2PowP p m 1 r) + ((p : ℝ) / 2) ^ α * dualCP p c m g r ≤ μ * f r) :
    klCycleSum p c m α g s ≤ μ * f s := by
  set D : ℕ := Nat.totient (p ^ m)
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos m)
  have hden : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  have hsum_le :
      ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c m g (mul2PowP p m j s) ≤
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (μ * f s) := by
    rw [← euler_cycle_telescope (f := fun r => μ * f r) hp hp_odd hα hs]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_mem := mul2PowP_mem (j := j) hp hp_odd hm hs
    have hst := hstep (mul2PowP p m j s) hj_mem
    rw [mul2PowP_step_ms] at hst
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := Real.rpow_nonneg (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hst hq_nn
    linarith
  unfold klCycleSum
  calc (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c m g (mul2PowP p m j s)
      ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (μ * f s)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden.le)
    _ = μ * f s := by rw [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul]

/-- Exact Euler-cycle unrolling lower bound on `klCycleSum`. -/
lemma le_klCycleSum_of_two_map_le {p m : ℕ} {c : ℤ} {α μ : ℝ} {f g : ℕ → ℝ} {s : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hm : 1 ≤ m)
    (hs : s ∈ coprimeModP p m)
    (hstep : ∀ r ∈ coprimeModP p m,
      μ * f r ≤ (2 : ℝ) ^ (-α) * μ * f (mul2PowP p m 1 r) + ((p : ℝ) / 2) ^ α * dualCP p c m g r) :
    μ * f s ≤ klCycleSum p c m α g s := by
  set D : ℕ := Nat.totient (p ^ m)
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos m)
  have hden : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  have hsum_ge :
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (μ * f s) ≤
      ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c m g (mul2PowP p m j s) := by
    rw [← euler_cycle_telescope (f := fun r => μ * f r) hp hp_odd hα hs]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_mem := mul2PowP_mem (j := j) hp hp_odd hm hs
    have hst := hstep (mul2PowP p m j s) hj_mem
    rw [mul2PowP_step_ms] at hst
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := Real.rpow_nonneg (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hst hq_nn
    linarith
  unfold klCycleSum
  calc μ * f s
      = (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (μ * f s)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul]
    _ ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
          ∑ j ∈ Finset.range D,
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c m g (mul2PowP p m j s) :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hden.le)

/-- **Theorem 2 (`cylMin_cylMax_greens_function_sandwich`):**
Exact pointwise Green's function sandwich across all multi-scale depths `k + 2 ≤ B`. -/
theorem cylMin_cylMax_greens_function_sandwich
    {p B k z : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hk : k + 2 ≤ B) (hz : z ∈ coprimeModP p (B - k)) :
    klCycleSum p c (B - k) α (cylMin p B v (k + 1)) z ≤ μ * cylMin p B v k z ∧
    μ * cylMax p B v k z ≤ klCycleSum p c (B - k) α (cylMax p B v (k + 1)) z := by
  rcases cylMin_cylMax_two_map_hierarchy hp hp_odd hc hB hα heig k hk with ⟨hoff, hon⟩
  set m : ℕ := B - k
  have hm_ge2 : 2 ≤ m := by omega
  have hdual_eq : ∀ y ∈ coprimeModP p (m - 1), ∀ (g : ℕ → ℝ),
      dualCP p c m g (oddChildModP p c m y) = g y := by
    intro y hy g
    have h := dualCP_oddChildModP_eq (p := p) (B := m - 1) (w' := y) (c := c) (v := g)
      hp hp_odd (by omega) hy
    simpa [show m - 1 + 1 = m by omega] using h
  have hdual_zero : ∀ r, r ∉ oddChildLevel2Shell p c (m - 1) → ∀ (g : ℕ → ℝ),
      dualCP p c m g r = 0 := by
    intro r hr_off g
    have h := dualCP_eq_zero_of_not_mem_shell (p := p) (B := m - 1) (r := r) (c := c) (v := g)
      hp hp_odd hc (by omega) hr_off
    simpa [show m - 1 + 1 = m by omega] using h
  have hstep_min : ∀ r ∈ coprimeModP p m,
      (2 : ℝ) ^ (-α) * μ * cylMin p B v k (mul2PowP p m 1 r) +
        ((p : ℝ) / 2) ^ α * dualCP p c m (cylMin p B v (k + 1)) r ≤ μ * cylMin p B v k r := by
    intro r hr
    by_cases hr_sh : r ∈ oddChildLevel2Shell p c (m - 1)
    · have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := m - 1) (c := c)
        hp hp_odd hc (by omega)).1
      rw [← himg] at hr_sh
      rcases Finset.mem_image.mp hr_sh with ⟨y, hy, rfl⟩
      have heq_r : oddChildModP p c (m - 1 + 1) y = oddChildModP p c m y := by
        rw [show m - 1 + 1 = m by omega]
      rw [heq_r, hdual_eq y hy]
      exact (hon y hy).1
    · rw [hdual_zero r hr_sh, mul_zero, add_zero, (hoff r hr hr_sh).1]; ring_nf; exact le_rfl
  have hstep_max : ∀ r ∈ coprimeModP p m,
      μ * cylMax p B v k r ≤
        (2 : ℝ) ^ (-α) * μ * cylMax p B v k (mul2PowP p m 1 r) +
          ((p : ℝ) / 2) ^ α * dualCP p c m (cylMax p B v (k + 1)) r := by
    intro r hr
    by_cases hr_sh : r ∈ oddChildLevel2Shell p c (m - 1)
    · have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := m - 1) (c := c)
        hp hp_odd hc (by omega)).1
      rw [← himg] at hr_sh
      rcases Finset.mem_image.mp hr_sh with ⟨y, hy, rfl⟩
      have heq_r : oddChildModP p c (m - 1 + 1) y = oddChildModP p c m y := by
        rw [show m - 1 + 1 = m by omega]
      rw [heq_r, hdual_eq y hy]
      exact (hon y hy).2
    · rw [hdual_zero r hr_sh, mul_zero, add_zero, (hoff r hr hr_sh).2]; ring_nf; exact le_rfl
  exact ⟨klCycleSum_le_of_two_map_ge hp hp_odd hα (by omega) hz hstep_min,
         le_klCycleSum_of_two_map_le hp hp_odd hα (by omega) hz hstep_max⟩

/-- **Theorem 3 (`cylMin_super_eigenvector_and_cylMax_sub_eigenvector`):**
At every scale `k + 2 ≤ B`, `cylMin (k+1)` is a nonlinear super-eigenvector and
`cylMax (k+1)` is a nonlinear sub-eigenvector for `μ`. -/
theorem cylMin_super_eigenvector_and_cylMax_sub_eigenvector
    {p B k y : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hk : k + 2 ≤ B) (hy : y ∈ coprimeModP p (B - k - 1)) :
    (∃ z ∈ liftFiber p (B - k - 1) y,
      klCycleSum p c (B - k) α (cylMin p B v (k + 1)) z ≤ μ * cylMin p B v (k + 1) y) ∧
    (∃ z ∈ liftFiber p (B - k - 1) y,
      μ * cylMax p B v (k + 1) y ≤ klCycleSum p c (B - k) α (cylMax p B v (k + 1)) z) := by
  have hy' : y ∈ coprimeModP p (B - (k + 1)) := by
    simpa [show B - (k + 1) = B - k - 1 by omega] using hy
  have hne := liftFiber_nonempty hp (by omega : 1 ≤ B - (k + 1)) hy'
  constructor
  · rcases Finset.exists_mem_eq_inf' hne (cylMin p B v k) with ⟨z, hz, hzeq⟩
    have hz_mem : z ∈ coprimeModP p (B - k) := by
      simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hz).1
    refine ⟨z, by simpa [show B - (k + 1) = B - k - 1 by omega] using hz, ?_⟩
    rw [cylMin_succ_eq hp (by omega) hy', hzeq]
    exact (cylMin_cylMax_greens_function_sandwich hp hp_odd hc hB hα heig hk hz_mem).1
  · rcases Finset.exists_mem_eq_sup' hne (cylMax p B v k) with ⟨z, hz, hzeq⟩
    have hz_mem : z ∈ coprimeModP p (B - k) := by
      simpa [show B - (k + 1) + 1 = B - k by omega] using (mem_liftFiber_iff.mp hz).1
    refine ⟨z, by simpa [show B - (k + 1) = B - k - 1 by omega] using hz, ?_⟩
    rw [cylMax_succ_eq hp (by omega) hy', hzeq]
    exact (cylMin_cylMax_greens_function_sandwich hp hp_odd hc hB hα heig hk hz_mem).2

end

end CollatzAnalytic.KrasikovBellmanMultiScaleTowerBase

-- APAF Bioinformatics | KrasikovBellmanMultiScaleTowerBase.lean | Approved | 2026-12-25
