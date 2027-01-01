/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellBilinearSelectedBlockBase
import CollatzAnalytic.FixedTotalShellCoarseFibreTelescopingCore
import Mathlib.Tactic

/-!
# Fixed-Total Shell Bilinear Selected-Block Atom Floor Core (`SB #766`, File 2)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) establishing Theorem R2.4 and Corollary R2.4(3):

1. **Capped punctured-fibre density (`headCappedFibreDensity`)** and exact odd-`c` twist invariance
   (`headCappedFibreDensity_c_twist_conjugacy`).
2. **Bilinear selected-block `L¹ → L^∞` and `L²`-Parseval atom floors
   (`shell_bilinear_selected_block_atom_floor`, `shell_bilinear_selected_block_l2_floor`):**
   unconditional for every odd prime `p`, every `p ∤ c`, every `1 ≤ k < m ≤ n ≤ s`, every head-sum
   window `IA ⊆ Finset.Icc k (s - (n - k))`, and every cap profile `Mcap ≥ 1`.
3. **Universal Artin-primitive `k = 2` off-central closed-form floor
   (`shell_bilinear_k2_universal_offcentral_floor`):** for all `3 ≤ m ≤ n` and
   `s ≥ phiPPow p m + n - 1`.
4. **Tilted-mixture coupling (`shell_bilinear_selected_block_implies_mixture_floor`)** into
   `tiltedProjectedSyracuseLawP`.
5. **Fast closed-form `m = 1` shell count (`shellModProjCountP_m1_eq_sum`) and pure-kernel
   strictly positive atom-floor witnesses (`sb766_nonvacuity_witnesses_p3_and_p5`)** on both
   `p = 3` (`m = 3, n = 18, s = 36`, central `s = 2n`) and `p = 5` `p5_twin`
   (`m = 3, n = 58, s = 160`, breaking `SB #765`'s `0/30` on `p5_twin`).
6. **Principal bundle theorem (`sb766_fixed_total_shell_bilinear_selected_block_core`).**

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Capped Punctured-Fibre Density and Odd-`c` Twist Conjugacy -/

/-- Capped punctured-fibre density `ρ_cap(p, c, k, m, sA, Mcap, r) ∈ [0, 1]`. -/
noncomputable def headCappedFibreDensity (p : ℕ) (c : ℤ) (k m sA Mcap r : ℕ) : ℝ :=
  (1 / ((phiPPow p (m - k) : ℝ) * (Mcap : ℝ))) *
    ∑ z ∈ puncturedCoarseFibreUnits p k m r,
      (min (headSliceMultiplicity p c k m sA z) Mcap : ℝ)

lemma headCappedFibreDensity_nonneg (p : ℕ) (c : ℤ) (k m sA Mcap r : ℕ) :
    0 ≤ headCappedFibreDensity p c k m sA Mcap r := by
  unfold headCappedFibreDensity; positivity

lemma headCappedFibreDensity_le_one {p k m sA Mcap r : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkm : k < m) (hM : 1 ≤ Mcap) (hr : r ∈ unitModPPow p m) :
    headCappedFibreDensity p c k m sA Mcap r ≤ 1 := by
  unfold headCappedFibreDensity
  have hphi_pos : (0 : ℝ) < (phiPPow p (m - k) : ℝ) := by
    unfold phiPPow
    exact_mod_cast Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hM_pos : (0 : ℝ) < (Mcap : ℝ) := by exact_mod_cast hM
  have hsum_le : ∑ z ∈ puncturedCoarseFibreUnits p k m r,
      (min (headSliceMultiplicity p c k m sA z) Mcap : ℝ) ≤
      (phiPPow p (m - k) : ℝ) * (Mcap : ℝ) := by
    calc ∑ z ∈ puncturedCoarseFibreUnits p k m r,
            (min (headSliceMultiplicity p c k m sA z) Mcap : ℝ)
        ≤ ∑ _z ∈ puncturedCoarseFibreUnits p k m r, (Mcap : ℝ) :=
          Finset.sum_le_sum fun z _ => by exact_mod_cast Nat.min_le_right _ _
      _ = ((puncturedCoarseFibreUnits p k m r).card : ℝ) * (Mcap : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (phiPPow p (m - k) : ℝ) * (Mcap : ℝ) := by
          rw [card_puncturedCoarseFibreUnits hp hk hkm hr]
  rw [one_div_mul_eq_div, div_le_one (mul_pos hphi_pos hM_pos)]
  exact hsum_le

private lemma puncturedCoarseFibre_mul_c_bij {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c))
    {k m r : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hr : r ∈ unitModPPow p m) :
    Set.BijOn (fun z : ℕ => ((c * (z : ℤ)).emod (p ^ m : ℤ)).toNat)
      (puncturedCoarseFibreUnits p k m r : Set ℕ)
      (puncturedCoarseFibreUnits p k m ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat : Set ℕ) := by
  set f : ℕ → ℕ := fun z => ((c * (z : ℤ)).emod (p ^ m : ℤ)).toNat
  have hbij := mul_c_mod_bijection hp hc (n := m) (by omega)
  have hcop_d : ∀ d, d ≤ m → IsCoprime c ((p : ℤ) ^ d) := fun _ _ =>
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
      (by simpa using hc)).symm.pow_right
  have hmod_iff : ∀ (d : ℕ) (hd : d ≤ m) (z : ℕ),
      f z % p ^ d = f r % p ^ d ↔ z % p ^ d = r % p ^ d := fun d hd z => by
    change f z ≡ f r [MOD p ^ d] ↔ z ≡ r [MOD p ^ d]
    rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
    have hz := (univP_emod_toNat_modEq hp m (c * (z : ℤ))).of_dvd (univP_int_pow_dvd hd)
    have hrr := (univP_emod_toNat_modEq hp m (c * (r : ℤ))).of_dvd (univP_int_pow_dvd hd)
    exact ⟨fun h => int_modEq_cancel_left_of_coprime (hcop_d d hd) ((hz.symm.trans h).trans hrr),
           fun h => (hz.trans (h.mul_left c)).trans hrr.symm⟩
  have hmaps : Set.MapsTo f (puncturedCoarseFibreUnits p k m r : Set ℕ)
      (puncturedCoarseFibreUnits p k m (f r) : Set ℕ) := fun z hz => by
    simp only [Finset.mem_coe, puncturedCoarseFibreUnits, coarseFibreUnits, Finset.mem_filter] at hz ⊢
    refine ⟨⟨Finset.mem_coe.mp (hbij.mapsTo hz.1.1), ?_⟩, ?_⟩
    · have := (hmod_iff k (by omega) z).mpr (by
        have hr_lt : r % p ^ k < p ^ k := Nat.mod_lt _ (pow_pos hp.pos _)
        simpa [Nat.mod_eq_of_lt hr_lt] using hz.1.2)
      exact this
    · exact fun heq => hz.2 ((hmod_iff (k + 1) (by omega) z).mp heq)
  have hinj : Set.InjOn f (puncturedCoarseFibreUnits p k m r : Set ℕ) := fun z₁ hz₁ z₂ hz₂ h =>
    hbij.injOn (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).1).1 h
  have hfr_u : f r ∈ unitModPPow p m := Finset.mem_coe.mp (hbij.mapsTo hr)
  have hcard : (puncturedCoarseFibreUnits p k m (f r)).card ≤
      (puncturedCoarseFibreUnits p k m r).card := by
    rw [card_puncturedCoarseFibreUnits hp hk hkm hfr_u, card_puncturedCoarseFibreUnits hp hk hkm hr]
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard⟩

/-- Exact odd-`c` twist conjugacy of `headCappedFibreDensity`. -/
theorem headCappedFibreDensity_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {k m sA Mcap r : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hr : r ∈ unitModPPow p m) :
    headCappedFibreDensity p c k m sA Mcap ((c * (r : ℤ)).emod (p ^ m : ℤ)).toNat =
      headCappedFibreDensity p 1 k m sA Mcap r := by
  have hbij := puncturedCoarseFibre_mul_c_bij hp hc hk hkm hr
  unfold headCappedFibreDensity
  congr 1; symm
  refine Finset.sum_nbij (fun z : ℕ => ((c * (z : ℤ)).emod (p ^ m : ℤ)).toNat)
    (fun z hz => Finset.mem_coe.mp (hbij.mapsTo hz)) hbij.injOn hbij.surjOn fun z hz => ?_
  have hz_u : z ∈ unitModPPow p m := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
  rw [headSliceMultiplicity_c_twist_conjugacy hp hp_odd hc hk hz_u]

/-! ## Section 2: Bilinear Selected-Block `L¹ → L^∞` Atom Floor (Theorem R2.4) -/

private lemma bilinear_slice_lower_bound {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s k sA Mcap r : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) (hns : n ≤ s)
    (hsA : sA ∈ Finset.Icc k (s - (n - k))) (hM : 1 ≤ Mcap) (hr : r ∈ unitModPPow p m) :
    (Mcap : ℝ) *
      max 0 (headCappedFibreDensity p c k m sA Mcap r -
        (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA)) ≤
    ∑ y ∈ unitModPPow p (m - k),
      (headSliceMultiplicity p c k m sA
        ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
          (p ^ m : ℤ)).toNat) : ℝ) *
        shellModProjProbP p c (n - k) (m - k) (s - sA) y := by
  simp only [Finset.mem_Icc] at hsA
  set β : ℕ → ℕ := fun y =>
    (((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod (p ^ m : ℤ)).toNat
  set P : ℕ → ℝ := fun y => shellModProjProbP p c (n - k) (m - k) (s - sA) y
  set w : ℕ → ℝ := fun y => (min (headSliceMultiplicity p c k m sA (β y)) Mcap : ℝ)
  set φ₀ : ℝ := (phiPPow p (m - k) : ℝ)
  have hφ₀_pos : 0 < φ₀ := by
    dsimp only [φ₀]; unfold phiPPow
    exact_mod_cast Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hM_pos : (0 : ℝ) < (Mcap : ℝ) := by exact_mod_cast hM
  have hrhs_nn : 0 ≤ ∑ y ∈ unitModPPow p (m - k),
      (headSliceMultiplicity p c k m sA (β y) : ℝ) * P y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (shellModProjProbP_nonneg ..)
  by_cases hpos : 0 ≤ headCappedFibreDensity p c k m sA Mcap r -
      (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA)
  · rw [max_eq_right hpos]
    have hsumP1 : ∑ y ∈ unitModPPow p (m - k), P y = 1 :=
      sum_shellModProjProbP_eq_one hp hp_odd hc (by omega) (by omega) (by omega)
    have hsum_zero : ∑ y ∈ unitModPPow p (m - k), (P y - 1 / φ₀) = 0 := by
      have hcard : ((unitModPPow p (m - k)).card : ℝ) = φ₀ := by
        dsimp only [φ₀]; exact_mod_cast card_unitModPPow p (m - k) hp (by omega)
      rw [Finset.sum_sub_distrib, hsumP1, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hφ₀_pos.ne']; ring
    have hsum_w : (1 / φ₀) * ∑ y ∈ unitModPPow p (m - k), w y =
        (Mcap : ℝ) * headCappedFibreDensity p c k m sA Mcap r := by
      have hbij := puncturedCoarseFibre_shift_bij (p := p) (k := k) (m := m) (r := r) (sA := sA)
        hp hp_odd hk hkm hr
      have hw_eq : ∑ y ∈ unitModPPow p (m - k), w y =
          ∑ z ∈ puncturedCoarseFibreUnits p k m r,
            (min (headSliceMultiplicity p c k m sA z) Mcap : ℝ) :=
        Finset.sum_nbij β (fun y hy => Finset.mem_coe.mp (hbij.mapsTo hy))
          hbij.injOn hbij.surjOn fun _ _ => rfl
      rw [hw_eq]; unfold headCappedFibreDensity; dsimp only [φ₀]
      field_simp [hφ₀_pos.ne', hM_pos.ne']
    have hdecomp : ∑ y ∈ unitModPPow p (m - k), w y * P y =
        (1 / φ₀) * ∑ y ∈ unitModPPow p (m - k), w y +
          ∑ y ∈ unitModPPow p (m - k), (w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀) := by
      have h1 : ∀ y ∈ unitModPPow p (m - k), w y * P y =
          (1 / φ₀) * w y + (w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀) +
            ((Mcap : ℝ) / 2) * (P y - 1 / φ₀) := fun y _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero]
    have herr : -((Mcap : ℝ) / 2 * shellProjL1Dist p c (n - k) (m - k) (s - sA)) ≤
        ∑ y ∈ unitModPPow p (m - k), (w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀) := by
      have hbd : ∑ y ∈ unitModPPow p (m - k), |(w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀)| ≤
          ((Mcap : ℝ) / 2) * shellProjL1Dist p c (n - k) (m - k) (s - sA) := by
        unfold shellProjL1Dist; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        have hw0 : 0 ≤ w y := by dsimp only [w]; positivity
        have hwM : w y ≤ (Mcap : ℝ) := by dsimp only [w]; exact_mod_cast Nat.min_le_right _ _
        have habs : |w y - (Mcap : ℝ) / 2| ≤ (Mcap : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      have htri : |∑ y ∈ unitModPPow p (m - k), (w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀)| ≤
          ∑ y ∈ unitModPPow p (m - k), |(w y - (Mcap : ℝ) / 2) * (P y - 1 / φ₀)| :=
        Finset.abs_sum_le_sum_abs _ _
      linarith [(abs_le.mp (htri.trans hbd)).1]
    have hcap_le : ∑ y ∈ unitModPPow p (m - k), w y * P y ≤
        ∑ y ∈ unitModPPow p (m - k), (headSliceMultiplicity p c k m sA (β y) : ℝ) * P y :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (by dsimp only [w]; exact_mod_cast Nat.min_le_left _ _)
          (shellModProjProbP_nonneg ..)
    linarith
  · rw [max_eq_left (by linarith), mul_zero]
    exact hrhs_nn

/-- **Theorem R2.4(1) (Unconditional Capped-Multiplicity Bilinear `L¹ → L^∞` Atom Floor):**
for every odd prime `p`, every `p ∤ c`, every `1 ≤ k < m ≤ n ≤ s`, every head-sum window
`IA ⊆ Finset.Icc k (s - (n - k))`, every cap profile `Mcap ≥ 1`, and every `r ∈ unitModPPow p m`. -/
theorem shell_bilinear_selected_block_atom_floor {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s k : ℕ} (IA : Finset ℕ) (Mcap : ℕ → ℕ) {r : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) (hns : n ≤ s)
    (hIA : IA ⊆ Finset.Icc k (s - (n - k))) (hMcap : ∀ sA ∈ IA, 1 ≤ Mcap sA)
    (hr : r ∈ unitModPPow p m) :
    ∑ sA ∈ IA,
      hypergeomShellWeight n s k sA *
        ((Mcap sA : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
        max 0 (headCappedFibreDensity p c k m sA (Mcap sA) r -
          (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA)) ≤
    (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  rw [shellModProjProbP_eq_head_tail_bilinear hp hp_odd hc hk hkm hmn hns hr, Finset.mul_sum]
  have hsub_le : ∑ sA ∈ IA,
      (phiPPow p m : ℝ) * (hypergeomShellWeight n s k sA *
        ∑ y ∈ unitModPPow p (m - k),
          (headSliceMultiplicity p c k m sA
            ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
              (p ^ m : ℤ)).toNat) : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ) *
          shellModProjProbP p c (n - k) (m - k) (s - sA) y) ≤
      ∑ sA ∈ Finset.Icc k (s - (n - k)),
      (phiPPow p m : ℝ) * (hypergeomShellWeight n s k sA *
        ∑ y ∈ unitModPPow p (m - k),
          (headSliceMultiplicity p c k m sA
            ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
              (p ^ m : ℤ)).toNat) : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ) *
          shellModProjProbP p c (n - k) (m - k) (s - sA) y) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIA fun _ _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by unfold hypergeomShellWeight; positivity)
        (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (shellModProjProbP_nonneg ..)))
  refine (Finset.sum_le_sum fun sA hsA => ?_).trans hsub_le
  have hslice := bilinear_slice_lower_bound hp hp_odd hc hk hkm hmn hns (hIA hsA)
    (hMcap sA hsA) hr
  have hfac_nn : 0 ≤ hypergeomShellWeight n s k sA *
      ((phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) := by
    unfold hypergeomShellWeight; positivity
  have hlhs_eq : hypergeomShellWeight n s k sA *
      ((Mcap sA : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
      max 0 (headCappedFibreDensity p c k m sA (Mcap sA) r -
        (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA)) =
      (hypergeomShellWeight n s k sA * ((phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ))) *
      ((Mcap sA : ℝ) * max 0 (headCappedFibreDensity p c k m sA (Mcap sA) r -
        (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA))) := by ring
  have hrhs_eq : (phiPPow p m : ℝ) * (hypergeomShellWeight n s k sA *
      ∑ y ∈ unitModPPow p (m - k),
        (headSliceMultiplicity p c k m sA
          ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
            (p ^ m : ℤ)).toNat) : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ) *
        shellModProjProbP p c (n - k) (m - k) (s - sA) y) =
      (hypergeomShellWeight n s k sA * ((phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ))) *
      ∑ y ∈ unitModPPow p (m - k),
        (headSliceMultiplicity p c k m sA
          ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
            (p ^ m : ℤ)).toNat) : ℝ) *
          shellModProjProbP p c (n - k) (m - k) (s - sA) y := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left hslice hfac_nn

/-- **Theorem R2.4(2) (Coarse `L²` Parseval Corollary):** replaces `shellProjL1Dist` by
`Real.sqrt (shellProjFullL2ExcessSq ...)` unconditionally via `SB #764`. -/
theorem shell_bilinear_selected_block_l2_floor {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s k : ℕ} (IA : Finset ℕ) (Mcap : ℕ → ℕ) {r : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) (hns : n ≤ s)
    (hIA : IA ⊆ Finset.Icc k (s - (n - k))) (hMcap : ∀ sA ∈ IA, 1 ≤ Mcap sA)
    (hr : r ∈ unitModPPow p m) :
    ∑ sA ∈ IA,
      hypergeomShellWeight n s k sA *
        ((Mcap sA : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
        max 0 (headCappedFibreDensity p c k m sA (Mcap sA) r -
          (1 / 2 : ℝ) * Real.sqrt (shellProjFullL2ExcessSq p c (n - k) (m - k) (s - sA))) ≤
    (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  refine (Finset.sum_le_sum fun sA hsA => ?_).trans
    (shell_bilinear_selected_block_atom_floor hp hp_odd hc IA Mcap hk hkm hmn hns hIA hMcap hr)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold hypergeomShellWeight; positivity)
  refine max_le_max_left 0 ?_
  have hl := shellProjL1Dist_le_sqrt_excess hp c (n := n - k) (m := m - k) (s := s - sA) (by omega)
  linarith

/-- **Corollary R2.4(3) (Universal Artin-Primitive `k = 2` Off-Central Closed-Form Floor):**
for every Artin-primitive odd prime `p`, every `p ∤ c`, every `3 ≤ m ≤ n`, and every
`s ≥ phiPPow p m + n - 1`, every unit `r ∈ unitModPPow p m` satisfies the closed-form bound
with `ρ_cap ≡ 1`. -/
theorem shell_bilinear_k2_universal_offcentral_floor {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s r : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n) (hs : phiPPow p m + n - 1 ≤ s) (hr : r ∈ unitModPPow p m) :
    hypergeomShellWeight n s 2 (phiPPow p m + 1) *
      max 0 (1 - (1 / 2 : ℝ) * shellProjL1Dist p c (n - 2) (m - 2) (s - phiPPow p m - 1)) ≤
    (phiPPow p m : ℝ) * shellModProjProbP p c n m s r := by
  have hphi_pos : 1 ≤ phiPPow p m := by
    unfold phiPPow; exact Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hIA : ({phiPPow p m + 1} : Finset ℕ) ⊆ Finset.Icc 2 (s - (n - 2)) := by
    rw [Finset.singleton_subset_iff, Finset.mem_Icc]; omega
  have hbase := shell_bilinear_selected_block_atom_floor hp hp_odd hc
    {phiPPow p m + 1} (fun _ => 1) (k := 2) (by decide) (by omega) hmn (by omega)
    hIA (fun _ _ => le_rfl) hr
  rw [Finset.sum_singleton] at hbase
  have hrho : headCappedFibreDensity p c 2 m (phiPPow p m + 1) 1 r = 1 := by
    unfold headCappedFibreDensity
    have hsum : ∑ z ∈ puncturedCoarseFibreUnits p 2 m r,
        min (headSliceMultiplicity p c 2 m (phiPPow p m + 1) z : ℝ) (1 : ℝ) =
        (phiPPow p (m - 2) : ℝ) := by
      have h1 : ∀ z ∈ puncturedCoarseFibreUnits p 2 m r,
          min (headSliceMultiplicity p c 2 m (phiPPow p m + 1) z : ℝ) (1 : ℝ) = 1 := fun z hz => by
        have hz_u : z ∈ unitModPPow p m := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        rw [headSliceMultiplicity_k2_eq_one hp hp_odd hord hc (by omega) hz_u]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_puncturedCoarseFibreUnits hp (by decide) (by omega) hr]
    rw [Nat.cast_one, mul_one, hsum]
    have hφ_pos : (0 : ℝ) < (phiPPow p (m - 2) : ℝ) := by
      unfold phiPPow; exact_mod_cast Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    field_simp [hφ_pos.ne']
  have hch : ((1 : ℕ) : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (phiPPow p m + 1 - 1) (2 - 1) : ℝ) = 1 := by
    have hφ_pos : (0 : ℝ) < (phiPPow p m : ℝ) := by exact_mod_cast hphi_pos
    simp only [Nat.add_sub_cancel, show 2 - 1 = 1 by decide, Nat.choose_one_right, Nat.cast_one, one_mul]
    exact div_self hφ_pos.ne'
  have hsub : s - (phiPPow p m + 1) = s - phiPPow p m - 1 := by omega
  rw [hrho, hch, mul_one, hsub] at hbase
  exact hbase

/-- **Theorem R2.4(4) (Tilted-Mixture Coupling):** couples the bilinear selected-block atom
floor directly to `tiltedProjectedSyracuseLawP` via `SB #764`. -/
theorem shell_bilinear_selected_block_implies_mixture_floor {p : ℕ} (hp : p.Prime)
    (hp_odd : p % 2 = 1) {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c))
    {α η ℓ₀ : ℝ} {n m k : ℕ} (W : Finset ℕ) (IA : ℕ → Finset ℕ) (Mcap : ℕ → ℕ → ℕ)
    (hα : 0 < α) (hℓ₀ : 0 ≤ ℓ₀) (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (hW_mass : η ≤ ∑ j ∈ W, negBinomShellWeight α n (n + j))
    (hW_IA : ∀ j ∈ W, IA j ⊆ Finset.Icc k (n + j - (n - k)))
    (hW_Mcap : ∀ j ∈ W, ∀ sA ∈ IA j, 1 ≤ Mcap j sA)
    (hW_lb : ∀ j ∈ W, ∀ r ∈ unitModPPow p m,
      ℓ₀ ≤ ∑ sA ∈ IA j,
        hypergeomShellWeight n (n + j) k sA *
          ((Mcap j sA : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
          max 0 (headCappedFibreDensity p c k m sA (Mcap j sA) r -
            (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (n + j - sA))) :
    ∀ r ∈ unitModPPow p m,
      η * ℓ₀ ≤ (phiPPow p m : ℝ) * tiltedProjectedSyracuseLawP p c α n m r := fun r hr =>
  shell_proj_window_floor_implies_mixture_floor hα hℓ₀ (by omega) r W hW_mass fun j hj =>
    (hW_lb j hj r hr).trans (shell_bilinear_selected_block_atom_floor hp hp_odd hc
      (IA j) (Mcap j) hk hkm hmn (by omega) (hW_IA j hj) (hW_Mcap j hj) hr)

/-! ## Section 3: Fast Closed-Form `m = 1` Formula and Pure-Kernel `p = 3` / `p = 5` Witnesses -/

/-- Exact closed-form `m = 1` projected shell count for all `2 ≤ n ≤ s` and `v ∈ unitModPPow p 1`:
depends solely on the first part `a ∈ Finset.Icc 1 (s - n + 1)`. -/
theorem shellModProjCountP_m1_eq_sum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s v : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    shellModProjCountP p c n 1 s v =
      ∑ a ∈ Finset.Icc 1 (s - n + 1),
        if ((c * (inv2ModPPow p 1 : ℤ) ^ a).emod (p : ℤ)).toNat = v
        then Nat.choose (s - a - 1) (n - 2) else 0 := by
  rw [shellModProjCountP_eq_filter_posComps hp hp_odd hc le_rfl (by omega), pow_one]
  have hstep1 : ∀ (a : ℕ) (tail : List ℕ), n - 1 = tail.length →
      shellWordResNat p c (a :: tail) % p =
        ((c * (inv2ModPPow p 1 : ℤ) ^ a).emod (p : ℤ)).toNat := fun a tail _ => by
    have hgen := shellWordResNat_append_mod_eq hp hp_odd c (k := 1) (m := 1) (sA := a)
      (u := [a]) (w' := tail) le_rfl (by simp) rfl (by simp)
    simp only [List.singleton_append, Nat.sub_self, pow_zero, Nat.mod_one, pow_one,
      Nat.cast_zero, mul_zero, add_zero] at hgen
    rw [hgen]
    have hhd : (headTruncWordResNat p c 1 [a] : ℤ) ≡
        c * (inv2ModPPow p 1 : ℤ) ^ a [ZMOD (p : ℤ)] := by
      simpa [headTruncWordResNat, pow_one] using
        shellAffineStepNat_modEq_of_le hp hp_odd c (m := 1) (n := 1) le_rfl a 0
    have hcomb : (headTruncWordResNat p c 1 [a] : ℤ).emod (p : ℤ) =
        (c * (inv2ModPPow p 1 : ℤ) ^ a).emod (p : ℤ) := hhd
    simpa [pow_one] using congrArg Int.toNat hcomb
  have hbiU : (posComps n s).filter (fun w => shellWordResNat p c w % p = v) =
      (Finset.Icc 1 (s - n + 1)).biUnion fun a =>
        if ((c * (inv2ModPPow p 1 : ℤ) ^ a).emod (p : ℤ)).toNat = v then
          (posComps (n - 1) (s - a)).map ⟨List.cons a, List.cons_injective⟩
        else ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hw, hres⟩
      obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff n s w).mp hw
      cases w with
      | nil => simp at hlen; omega
      | cons a tail =>
        have ha1 : 1 ≤ a := hpos a (List.mem_cons_self ..)
        have htl : tail.length = n - 1 := by simp at hlen; omega
        have hts : tail.sum = s - a := by simp only [List.sum_cons] at hsum; omega
        have htail_mem : tail ∈ posComps (n - 1) (s - a) :=
          (mem_posComps_iff (n - 1) (s - a) tail).mpr
            ⟨htl, fun x hx => hpos x (List.mem_cons_of_mem a hx), hts⟩
        have hge : n - 1 ≤ s - a := by
          by_contra hlt
          rw [posComps_eq_empty_of_lt (by omega)] at htail_mem
          exact Finset.notMem_empty _ htail_mem
        have hcond : ((c * (inv2ModPPow p 1 : ℤ) ^ a).emod (p : ℤ)).toNat = v := by
          rw [← hstep1 a tail htl.symm, hres]
        refine ⟨a, ⟨ha1, by omega⟩, ?_⟩
        simp only [hcond, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨tail, htail_mem, rfl⟩
    · rintro ⟨a, ⟨ha1, hau⟩, hw⟩
      split_ifs at hw with hcond
      · rcases Finset.mem_map.mp hw with ⟨tail, htail, rfl⟩
        obtain ⟨htl, htpos, hts⟩ := (mem_posComps_iff (n - 1) (s - a) tail).mp htail
        refine ⟨(mem_posComps_iff n s (a :: tail)).mpr ⟨by simp [htl]; omega, ?_, ?_⟩, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha1
          · exact htpos x hx'
        · simp [hts]; omega
        · dsimp only [Function.Embedding.coeFn_mk]; rw [hstep1 a tail htl.symm, hcond]
      · exact absurd hw (Finset.notMem_empty _)
  rw [hbiU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Icc] at ha
    split_ifs
    · rw [Finset.card_map, card_posComps_eq_choose (n - 1) (s - a) (by omega) (by omega)]
      rfl
    · simp
  · intro a _ b _ hab
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w h1 h2
    split_ifs at h1 h2
    · rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, hc⟩
      exact hab (List.cons.inj hc).1.symm
    · exact absurd h2 (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)

/-- **Pure-Kernel Non-Vacuity Witnesses (`p = 3` central `s = 2n` and `p = 5` `p5_twin`):**
zero `native_decide`, zero `posComps` enumeration.
- `p = 3, c = 1, n = 18, m = 3, s = 36`: `TV = 7/16`, `1 - TV = 9/16`, uniform atom floor
  `27 / 756261275 > 0` on every `r ∈ unitModPPow 3 3`.
- `p = 5, c = 1, n = 58, m = 3, s = 160` (`p5_twin` slope `160/58 ≈ 2.7586`): `TV = 81/116`,
  `1 - TV = 35/116`, strictly positive uniform atom floor
  `hypergeomShellWeight 58 160 2 101 * (35 / 116) > 0` on every `r ∈ unitModPPow 5 3`. -/
theorem sb766_nonvacuity_witnesses_p3_and_p5 :
    shellProjL1Dist 3 1 16 1 17 = (7 / 8 : ℝ) ∧
    (∀ r ∈ unitModPPow 3 3,
      (27 / 756261275 : ℝ) ≤ (phiPPow 3 3 : ℝ) * shellModProjProbP 3 1 18 3 36 r) ∧
    shellProjL1Dist 5 1 56 1 59 = (81 / 58 : ℝ) ∧
    0 < hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) ∧
    (∀ r ∈ unitModPPow 5 3,
      hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) ≤
        (phiPPow 5 3 : ℝ) * shellModProjProbP 5 1 58 3 160 r) := by
  have hL1_3 : shellProjL1Dist 3 1 16 1 17 = (7 / 8 : ℝ) := by
    have hc := fun v =>
      shellModProjCountP_m1_eq_sum (by decide) (by decide) (by decide : ¬ ((3 : ℤ) ∣ 1))
        (by decide : 2 ≤ 16) (by decide : 16 ≤ 17) (v := v)
    have hc1 : shellModProjCountP 3 1 16 1 17 1 = 1 := by
      rw [hc 1]; decide
    have hc2 : shellModProjCountP 3 1 16 1 17 2 = 15 := by
      rw [hc 2]; decide
    unfold shellProjL1Dist shellModProjProbP
    rw [show unitModPPow 3 1 = {1, 2} by decide,
      card_posComps_eq_choose 16 17 (by decide) (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hc1, hc2,
      show phiPPow 3 1 = 2 by decide, show Nat.choose 16 15 = 16 by decide]
    norm_num
  have h3_floor : ∀ r ∈ unitModPPow 3 3,
      (27 / 756261275 : ℝ) ≤ (phiPPow 3 3 : ℝ) * shellModProjProbP 3 1 18 3 36 r := fun r hr => by
    have h := shell_bilinear_k2_universal_offcentral_floor (by decide) (by decide)
      orderOf_two_zmod_nine (by decide : ¬ ((3 : ℤ) ∣ 1))
      (n := 18) (m := 3) (s := 36) le_rfl (by decide) (by decide) hr
    rw [show phiPPow 3 3 = 18 by decide, show 36 - 18 - 1 = 17 by decide, hL1_3] at h
    have heq : hypergeomShellWeight 18 36 2 19 * max 0 (1 - (1 / 2 : ℝ) * (7 / 8 : ℝ)) =
        (27 / 756261275 : ℝ) := by
      unfold hypergeomShellWeight
      have hch18 : Nat.choose 18 1 = 18 := by decide
      have hch16 : Nat.choose 16 15 = 16 := by decide
      have hch35 : Nat.choose 35 17 = 4537567650 := by decide
      simp only [show 19 - 1 = 18 by decide, show 2 - 1 = 1 by decide,
        show 36 - 19 - 1 = 16 by decide, show 18 - 2 - 1 = 15 by decide,
        show 36 - 1 = 35 by decide, show 18 - 1 = 17 by decide, hch18, hch16, hch35]
      norm_num
    rwa [heq] at h
  have hL1_5 : shellProjL1Dist 5 1 56 1 59 = (81 / 58 : ℝ) := by
    have hc := fun v =>
      shellModProjCountP_m1_eq_sum (by decide) (by decide) (by decide : ¬ ((5 : ℤ) ∣ 1))
        (by decide : 2 ≤ 56) (by decide : 56 ≤ 59) (v := v)
    have hIcc : Finset.Icc 1 (59 - 56 + 1) = ({1, 2, 3, 4} : Finset ℕ) := by decide
    have hsum4 : ∀ v, (∑ a ∈ Finset.Icc 1 (59 - 56 + 1),
        if ((1 * ((inv2ModPPow 5 1 : ℕ) : ℤ) ^ a).emod ((5 : ℕ) : ℤ)).toNat = v
        then Nat.choose (59 - a - 1) (56 - 2) else 0) =
        (if 3 = v then Nat.choose 57 54 else 0) +
        (if 4 = v then Nat.choose 56 54 else 0) +
        (if 2 = v then Nat.choose 55 54 else 0) +
        (if 1 = v then Nat.choose 54 54 else 0) := fun v => by
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [show inv2ModPPow 5 1 = 3 by decide, one_mul]
      norm_num; ring
    have hc57 : Nat.choose 57 54 = 29260 := by
      have : Nat.choose 57 54 = Nat.choose 57 3 := (Nat.choose_symm (by decide : 54 ≤ 57)).symm
      rw [this]; decide
    have hc56 : Nat.choose 56 54 = 1540 := by
      have : Nat.choose 56 54 = Nat.choose 56 2 := (Nat.choose_symm (by decide : 54 ≤ 56)).symm
      rw [this]; decide
    have hc1 : shellModProjCountP 5 1 56 1 59 1 = 1 := by rw [hc 1, hsum4 1]; simp
    have hc2 : shellModProjCountP 5 1 56 1 59 2 = 55 := by rw [hc 2, hsum4 2]; simp
    have hc3 : shellModProjCountP 5 1 56 1 59 3 = 29260 := by rw [hc 3, hsum4 3]; simp [hc57]
    have hc4 : shellModProjCountP 5 1 56 1 59 4 = 1540 := by rw [hc 4, hsum4 4]; simp [hc56]
    have hch58 : Nat.choose 58 55 = 30856 := by
      have : Nat.choose 58 55 = Nat.choose 58 3 := (Nat.choose_symm (by decide : 55 ≤ 58)).symm
      rw [this]; decide
    unfold shellProjL1Dist shellModProjProbP
    rw [show unitModPPow 5 1 = {1, 2, 3, 4} by decide,
      card_posComps_eq_choose 56 59 (by decide) (by decide), hch58,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hc1, hc2, hc3, hc4,
      show phiPPow 5 1 = 4 by decide]
    norm_num
  have hW5_pos : 0 < hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) := by
    unfold hypergeomShellWeight
    have h1 : 0 < Nat.choose 100 1 := Nat.choose_pos (by decide)
    have h2 : 0 < Nat.choose 58 55 := Nat.choose_pos (by decide)
    have h3 : 0 < Nat.choose 159 57 := Nat.choose_pos (by decide)
    positivity
  have h5_floor : ∀ r ∈ unitModPPow 5 3,
      hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) ≤
        (phiPPow 5 3 : ℝ) * shellModProjProbP 5 1 58 3 160 r := fun r hr => by
    have h := shell_bilinear_k2_universal_offcentral_floor (by decide) (by decide)
      orderOf_two_zmod_twentyfive (by decide : ¬ ((5 : ℤ) ∣ 1))
      (n := 58) (m := 3) (s := 160) le_rfl (by decide) (by decide) hr
    rw [show phiPPow 5 3 = 100 by decide, show 160 - 100 - 1 = 59 by decide, hL1_5] at h
    have heq : max (0 : ℝ) (1 - (1 / 2 : ℝ) * (81 / 58 : ℝ)) = (35 / 116 : ℝ) := by norm_num
    rwa [heq] at h
  exact ⟨hL1_3, h3_floor, hL1_5, hW5_pos, h5_floor⟩

/-! ## Section 4: Principal `SB #766` Exported Bundle -/

/-- **Principal `SB #766` Core Theorem (Bilinear Selected-Block `L¹ → L^∞` Atom Floor &
Universal Artin-Primitive `k = 2` Bijection):** unconditionally packages the exact head-tail
Vandermonde bilinear convolution, punctured coarse-fibre shift bijection, capped-multiplicity
`L¹ → L^∞` and `L²`-Parseval atom floors, universal Artin-primitive `k = 2` bijection and
off-central closed-form floor, tilted-mixture coupling, and pure-kernel `p = 3` and `p = 5`
(`p5_twin`) strictly positive witnesses.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb766_fixed_total_shell_bilinear_selected_block_core :
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n m s k : ℕ) (IA : Finset ℕ) (Mcap : ℕ → ℕ) (r : ℕ)
        (_hk : 1 ≤ k) (_hkm : k < m) (_hmn : m ≤ n) (_hns : n ≤ s)
        (_hIA : IA ⊆ Finset.Icc k (s - (n - k))) (_hMcap : ∀ sA ∈ IA, 1 ≤ Mcap sA)
        (_hr : r ∈ unitModPPow p m),
      ∑ sA ∈ IA,
        hypergeomShellWeight n s k sA *
          ((Mcap sA : ℝ) * (phiPPow p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
          max 0 (headCappedFibreDensity p c k m sA (Mcap sA) r -
            (1 / 2 : ℝ) * shellProjL1Dist p c (n - k) (m - k) (s - sA)) ≤
      (phiPPow p m : ℝ) * shellModProjProbP p c n m s r) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (m : ℕ) (_hm : 2 ≤ m),
      Set.BijOn (headTruncWordResNat p c m)
        (posComps 2 (phiPPow p m + 1) : Set (List ℕ)) (unitModPPow p m : Set ℕ)) ∧
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (n m s r : ℕ)
        (_hm : 3 ≤ m) (_hmn : m ≤ n) (_hs : phiPPow p m + n - 1 ≤ s) (_hr : r ∈ unitModPPow p m),
      hypergeomShellWeight n s 2 (phiPPow p m + 1) *
        max 0 (1 - (1 / 2 : ℝ) * shellProjL1Dist p c (n - 2) (m - 2) (s - phiPPow p m - 1)) ≤
      (phiPPow p m : ℝ) * shellModProjProbP p c n m s r) ∧
    ((∀ r ∈ unitModPPow 3 3,
        (27 / 756261275 : ℝ) ≤ (phiPPow 3 3 : ℝ) * shellModProjProbP 3 1 18 3 36 r) ∧
     0 < hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) ∧
     (∀ r ∈ unitModPPow 5 3,
        hypergeomShellWeight 58 160 2 101 * (35 / 116 : ℝ) ≤
          (phiPPow 5 3 : ℝ) * shellModProjProbP 5 1 58 3 160 r)) :=
  ⟨fun _ hp hp_odd _ hc _ _ _ _ IA Mcap _ hk hkm hmn hns hIA hMcap hr =>
      shell_bilinear_selected_block_atom_floor hp hp_odd hc IA Mcap hk hkm hmn hns hIA hMcap hr,
   fun _ hp hp_odd hord _ hc _ hm =>
      headTruncWordResNat_k2_universal_bijection hp hp_odd hord hc hm,
   fun _ hp hp_odd hord _ hc _ _ _ _ hm hmn hs hr =>
      shell_bilinear_k2_universal_offcentral_floor hp hp_odd hord hc hm hmn hs hr,
   ⟨sb766_nonvacuity_witnesses_p3_and_p5.2.1,
    sb766_nonvacuity_witnesses_p3_and_p5.2.2.2.1,
    sb766_nonvacuity_witnesses_p3_and_p5.2.2.2.2⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellBilinearSelectedBlockCore.lean | Approved | 2027-01-01 -/
