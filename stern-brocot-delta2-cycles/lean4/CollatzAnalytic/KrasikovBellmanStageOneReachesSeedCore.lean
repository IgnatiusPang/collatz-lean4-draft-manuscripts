/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore

/-!
# Krasikov-Bellman Scaling, Log-Convexity, Policy Upper Bound, & Stage-1 Bridge (`#643`)

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovBellmanSpectralEquivBase` and `KrasikovFeketeSpectralCollapseCore`:

1. **Exponent upper scaling law (`0 < s₁ ≤ s₂`):**
   `klLiftIter p c s₂ 1 1 M r ≤ (p / 2)^(M * (s₂ - s₁)) * klLiftIter p c s₁ 1 1 M r`, yielding
   `feketeKrasikovFloor p s₂ * kirchhoffLamP p s₂ ≤ (p / 2)^(s₂ - s₁) * (feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁)`.
2. **Midpoint Cauchy-Schwarz log-convexity in `s > 0`:**
   `klLiftIter p c ((s₁ + s₂) / 2) 1 1 M r ^ 2 ≤ klLiftIter p c s₁ 1 1 M r * klLiftIter p c s₂ 1 1 M r`.
3. **Collatz-Wielandt adversary policy upper-bound certificate:**
   Any deterministic lift policy `π : ℕ → ℕ` (`π u < p`) and positive witness `w > 0` on
   `coprimeModP p B` satisfying `klCycleSum w (u + π u * p^B) ≤ μ * w u` forces
   `klBellmanRadius p c B α ≤ μ`.
4. **Direct Stage-1 `ReachesSeed` equivalence (`p = 3, c = 1`):**
   `1 < ρ_*(3, α) * λ_3(α) ↔ ∃ B ≥ 1, 1 < ρ_NL(3, 1, B, α)`, forcing
   `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) * X^α` for every live odd seed `w` (`3 ∤ w`).
-/

namespace CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-! ## 1. Exponent Upper Scaling Law (`0 < s₁ ≤ s₂`) -/

lemma geom_inv_le_of_le {D : ℕ} {s₁ s₂ : ℝ} (hD : 1 ≤ D) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₂))⁻¹ ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁))⁻¹ := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₂) ≤ (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hlt1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  exact inv_anti₀ (by linarith) (by linarith)

lemma klCycleSum_upper_scaling {p : ℕ} {c : ℤ} {k : ℕ} {s₁ s₂ : ℝ}
    (hp : p.Prime) (_hk : 1 ≤ k) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    {f₁ f₂ : ℕ → ℝ} (hf₁_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₁ u)
    (hf_le : ∀ u ∈ coprimeModP p (k - 1), f₂ u ≤ f₁ u) (r : ℕ) :
    klCycleSum p c k s₂ f₂ r ≤ ((p : ℝ) / 2) ^ (s₂ - s₁) * klCycleSum p c k s₁ f₁ r := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_div_ge1 : (1 : ℝ) ≤ (p : ℝ) / 2 := by linarith
  have hD : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hinv_le := geom_inv_le_of_le hD hs₁ h12
  have hinv1_nn : 0 ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₁))⁻¹ := by
    have hDp : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by exact_mod_cast hD
    have hlt1 : (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₁) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith)
    exact inv_nonneg.mpr (by linarith)
  have hinv2_nn : 0 ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₂))⁻¹ := by
    have hDp : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by exact_mod_cast hD
    have hlt2 : (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₂) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith [lt_of_lt_of_le hs₁ h12])
    exact inv_nonneg.mpr (by linarith)
  have hterm : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
        dualCP p c k f₂ (mul2PowP p k j r) ≤
      ((p : ℝ) / 2) ^ (s₂ - s₁) *
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r)) := fun j _ => by
    have hj_le : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hp_split : ((p : ℝ) / 2) ^ s₂ = ((p : ℝ) / 2) ^ (s₂ - s₁) * ((p : ℝ) / 2) ^ s₁ := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    have hdual_le : dualCP p c k f₂ (mul2PowP p k j r) ≤ dualCP p c k f₁ (mul2PowP p k j r) := by
      unfold dualCP; refine Finset.sum_le_sum fun u hu => ?_; split_ifs <;> [exact hf_le u hu; exact le_rfl]
    have hdual1_nn : 0 ≤ dualCP p c k f₁ (mul2PowP p k j r) := dualCP_nonneg hf₁_nn _
    have hdual2_le_nn : dualCP p c k f₂ (mul2PowP p k j r) ≤ dualCP p c k f₁ (mul2PowP p k j r) := hdual_le
    calc (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
            dualCP p c k f₂ (mul2PowP p k j r)
        ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
            dualCP p c k f₁ (mul2PowP p k j r) :=
          mul_le_mul_of_nonneg_left hdual2_le_nn
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
      _ ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₂ *
            dualCP p c k f₁ (mul2PowP p k j r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj_le (Real.rpow_nonneg (by linarith) _)) hdual1_nn
      _ = ((p : ℝ) / 2) ^ (s₂ - s₁) *
            ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
              dualCP p c k f₁ (mul2PowP p k j r)) := by rw [hp_split]; ring
  unfold klCycleSum
  have hsum_le : ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
          dualCP p c k f₂ (mul2PowP p k j r) ≤
      ((p : ℝ) / 2) ^ (s₂ - s₁) * ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hsum1_nn : 0 ≤ ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
        dualCP p c k f₁ (mul2PowP p k j r) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
        (dualCP_nonneg hf₁_nn _)
  calc (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₂))⁻¹ * _
      ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₂))⁻¹ *
          (((p : ℝ) / 2) ^ (s₂ - s₁) * ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
              dualCP p c k f₁ (mul2PowP p k j r)) :=
        mul_le_mul_of_nonneg_left hsum_le hinv2_nn
    _ ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₁))⁻¹ *
          (((p : ℝ) / 2) ^ (s₂ - s₁) * ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
            (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
              dualCP p c k f₁ (mul2PowP p k j r)) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (Real.rpow_nonneg (by linarith) _) hsum1_nn)
    _ = ((p : ℝ) / 2) ^ (s₂ - s₁) * _ := by ring

theorem klLiftIter_upper_scaling {p : ℕ} {c : ℤ} {s₁ s₂ : ℝ}
    (hp : p.Prime) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    ∀ (M r : ℕ), r ∈ coprimeModP p (1 + M) →
      klLiftIter p c s₂ 1 (fun _ => 1) M r ≤
        (((p : ℝ) / 2) ^ (s₂ - s₁)) ^ M * klLiftIter p c s₁ 1 (fun _ => 1) M r
  | 0, _, _ => by simp [klLiftIter]
  | M + 1, r, _ => by
      have ih := klLiftIter_upper_scaling (c := c) hp hs₁ h12 M
      have hsc := klCycleSum_upper_scaling (c := c) (k := 1 + M + 1) hp (by omega) hs₁ h12
        (f₁ := fun u => (((p : ℝ) / 2) ^ (s₂ - s₁)) ^ M * klLiftIter p c s₁ 1 (fun _ => 1) M u)
        (f₂ := klLiftIter p c s₂ 1 (fun _ => 1) M)
        (fun u hu => mul_nonneg (pow_nonneg (Real.rpow_nonneg (by positivity) _) M)
          (klLiftIter_nonneg_on hp hs₁ (fun _ _ => by norm_num) M u
            (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)))
        (fun u hu => ih u (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) r
      rw [klCycleSum_const_mul] at hsc
      rw [pow_succ']
      exact hsc.trans_eq (by
        rw [show 1 + M + 1 = 1 + (M + 1) by omega]
        change ((p : ℝ) / 2) ^ (s₂ - s₁) * ((((p : ℝ) / 2) ^ (s₂ - s₁)) ^ M *
            klLiftIter p c s₁ 1 (fun _ => 1) (M + 1) r) = _
        ring)

theorem fekete_mul_lam_upper_scaling {p : ℕ} {s₁ s₂ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    feketeKrasikovFloor p s₂ * kirchhoffLamP p s₂ ≤
      ((p : ℝ) / 2) ^ (s₂ - s₁) * (feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  have hlam1_pos := kirchhoffLamP_pos hp hs₁
  have hlam2_pos := kirchhoffLamP_pos hp hs₂
  have hhc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
  have hbdd1 : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 s₁ M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hs₁)
      (minSyracuseDensity_le_one hp hp_odd hhc1 hs₁) (by positivity)
  have hf_le : feketeKrasikovFloor p s₂ ≤
      (((p : ℝ) / 2) ^ (s₂ - s₁) * (feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁)) /
        kirchhoffLamP p s₂ := ciSup_le fun M => (le_div_iff₀ hlam2_pos).mpr ?_
  · exact (le_div_iff₀ hlam2_pos).mp hf_le
  have hmin_le : minSyracuseDensity p 1 s₂ M.1 * (kirchhoffLamP p s₂) ^ M.1 ≤
      (((p : ℝ) / 2) ^ (s₂ - s₁)) ^ M.1 * (minSyracuseDensity p 1 s₁ M.1 * (kirchhoffLamP p s₁) ^ M.1) := by
    obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M.1))
      (normalizedSyracuseDensity p 1 s₁ M.1)
    have h1 := minSyracuseDensity_le hp hr (c := 1) (α := s₂) (M := M.1)
    unfold normalizedSyracuseDensity at h1
    have h1' := (le_div_iff₀ (pow_pos hlam2_pos M.1)).mp h1
    have hsc := klLiftIter_upper_scaling (c := 1) hp hs₁ h12 M.1 r hr
    have h2 : klLiftIter p 1 s₁ 1 (fun _ => 1) M.1 r =
        minSyracuseDensity p 1 s₁ M.1 * (kirchhoffLamP p s₁) ^ M.1 := by
      rw [minSyracuseDensity_eq_inf' hp, hreq]
      unfold normalizedSyracuseDensity
      exact (div_mul_cancel₀ _ (pow_pos hlam1_pos M.1).ne').symm
    exact h1'.trans (hsc.trans_eq (by rw [h2]))
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M.1))
    hmin_le (by positivity : (0 : ℝ) ≤ 1 / (M.1 : ℝ))
  have hMne : (M.1 : ℝ) ≠ 0 := by exact_mod_cast (by have := M.2; omega : M.1 ≠ 0)
  have hrew_l : (minSyracuseDensity p 1 s₂ M.1 * (kirchhoffLamP p s₂) ^ M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) =
      (minSyracuseDensity p 1 s₂ M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) * kirchhoffLamP p s₂ := by
    rw [Real.mul_rpow (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M.1),
      ← Real.rpow_natCast _ M.1, ← Real.rpow_mul hlam2_pos.le, mul_one_div_cancel hMne, Real.rpow_one]
  have hrew_r : ((((p : ℝ) / 2) ^ (s₂ - s₁)) ^ M.1 *
        (minSyracuseDensity p 1 s₁ M.1 * (kirchhoffLamP p s₁) ^ M.1)) ^ ((1 : ℝ) / (M.1 : ℝ)) =
      ((p : ℝ) / 2) ^ (s₂ - s₁) *
        ((minSyracuseDensity p 1 s₁ M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) * kirchhoffLamP p s₁) := by
    rw [Real.mul_rpow (pow_nonneg (Real.rpow_nonneg (by positivity) _) M.1)
        (mul_nonneg (minSyracuseDensity_nonneg hp hs₁) (pow_nonneg hlam1_pos.le M.1)),
      ← Real.rpow_natCast _ M.1, ← Real.rpow_mul (Real.rpow_nonneg (by positivity) _),
      mul_one_div_cancel hMne, Real.rpow_one,
      Real.mul_rpow (minSyracuseDensity_nonneg hp hs₁) (pow_nonneg hlam1_pos.le M.1),
      ← Real.rpow_natCast _ M.1, ← Real.rpow_mul hlam1_pos.le, mul_one_div_cancel hMne, Real.rpow_one]
  have hrw_l : (minSyracuseDensity p 1 s₂ M.1 * (kirchhoffLamP p s₂) ^ M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) =
      (minSyracuseDensity p 1 s₂ M.1) ^ ((1 : ℝ) / (M.1 : ℝ)) * kirchhoffLamP p s₂ := hrew_l
  rw [hrw_l, hrew_r] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_ciSup hbdd1 M) hlam1_pos.le)
    (Real.rpow_nonneg (by positivity) _))

/-! ## 2. Midpoint Cauchy-Schwarz Log-Convexity in `s > 0` -/

private lemma geom_inv_midpoint_cs {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ((1 - Real.sqrt (a * b))⁻¹) ^ 2 ≤ (1 - a)⁻¹ * (1 - b)⁻¹ := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hsq_lt : Real.sqrt (a * b) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have h1ab : 0 < 1 - Real.sqrt (a * b) := by linarith
  have ham_gm : 2 * Real.sqrt (a * b) ≤ a + b := by
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul ha0]
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hden : (1 - a) * (1 - b) ≤ (1 - Real.sqrt (a * b)) ^ 2 := by
    have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha0 hb0)
    nlinarith [ham_gm, hsq]
  rw [inv_pow, ← mul_inv]
  exact inv_anti₀ (mul_pos h1a h1b) hden

lemma klCycleSum_midpoint_cs {p : ℕ} {c : ℤ} {k : ℕ} {s₁ s₂ : ℝ}
    (hp : p.Prime) (_hk : 1 ≤ k) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {fm f₁ f₂ : ℕ → ℝ}
    (hfm_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ fm u)
    (hf₁_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₁ u)
    (hf₂_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₂ u)
    (hcs_f : ∀ u ∈ coprimeModP p (k - 1), fm u ^ 2 ≤ f₁ u * f₂ u) (r : ℕ) :
    klCycleSum p c k ((s₁ + s₂) / 2) fm r ^ 2 ≤
      klCycleSum p c k s₁ f₁ r * klCycleSum p c k s₂ f₂ r := by
  have hD : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hDp : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by exact_mod_cast hD
  set a : ℝ := (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₁)
  set b : ℝ := (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * s₂)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hsqrt_ab : (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * ((s₁ + s₂) / 2)) = Real.sqrt (a * b) := by
    dsimp only [a, b]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hinv_cs : ((1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * ((s₁ + s₂) / 2)))⁻¹) ^ 2 ≤
      (1 - a)⁻¹ * (1 - b)⁻¹ := by
    rw [hsqrt_ab]; exact geom_inv_midpoint_cs ha0 ha1 hb0 hb1
  have hdual_cs : ∀ s : ℕ, dualCP p c k fm s ^ 2 ≤ dualCP p c k f₁ s * dualCP p c k f₂ s := fun s => by
    unfold dualCP
    have hpt : ∀ u ∈ coprimeModP p (k - 1),
        (if oddChildModP p c k u = s then fm u else 0) ≤
          Real.sqrt (if oddChildModP p c k u = s then f₁ u else 0) *
          Real.sqrt (if oddChildModP p c k u = s then f₂ u else 0) := fun u hu => by
      split_ifs
      · rw [← Real.sqrt_mul (hf₁_nn u hu)]
        exact Real.le_sqrt_of_sq_le (hcs_f u hu)
      · simp
    have hs1 : ∑ u ∈ coprimeModP p (k - 1), (if oddChildModP p c k u = s then fm u else 0) ≤
        ∑ u ∈ coprimeModP p (k - 1),
          Real.sqrt (if oddChildModP p c k u = s then f₁ u else 0) *
          Real.sqrt (if oddChildModP p c k u = s then f₂ u else 0) := Finset.sum_le_sum hpt
    have hsq1 := pow_le_pow_left₀ (dualCP_nonneg hfm_nn s) hs1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p (k - 1))
      (fun u => Real.sqrt (if oddChildModP p c k u = s then f₁ u else 0))
      (fun u => Real.sqrt (if oddChildModP p c k u = s then f₂ u else 0))
    have heq1 : ∀ u ∈ coprimeModP p (k - 1),
        Real.sqrt (if oddChildModP p c k u = s then f₁ u else 0) ^ 2 =
          if oddChildModP p c k u = s then f₁ u else 0 := fun u hu => by
      split_ifs <;> [exact Real.sq_sqrt (hf₁_nn u hu); simp]
    have heq2 : ∀ u ∈ coprimeModP p (k - 1),
        Real.sqrt (if oddChildModP p c k u = s then f₂ u else 0) ^ 2 =
          if oddChildModP p c k u = s then f₂ u else 0 := fun u hu => by
      split_ifs <;> [exact Real.sq_sqrt (hf₂_nn u hu); simp]
    exact hsq1.trans (hcs.trans_eq (by
      rw [Finset.sum_congr rfl heq1, Finset.sum_congr rfl heq2]))
  have hwt_sq : ∀ j : ℕ,
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * ((s₁ + s₂) / 2)) * ((p : ℝ) / 2) ^ ((s₁ + s₂) / 2)) ^ 2 =
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁) *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂) := fun j => by
    have h2 : ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * ((s₁ + s₂) / 2))) ^ 2 =
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hp_div_pos : (0 : ℝ) < (p : ℝ) / 2 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      linarith
    have hp_eq : (((p : ℝ) / 2) ^ ((s₁ + s₂) / 2)) ^ 2 =
        ((p : ℝ) / 2) ^ s₁ * ((p : ℝ) / 2) ^ s₂ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_div_pos.le, ← Real.rpow_add hp_div_pos]
      congr 1; push_cast; ring
    rw [mul_pow, h2, hp_eq]; ring
  set S_m := ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * ((s₁ + s₂) / 2)) * ((p : ℝ) / 2) ^ ((s₁ + s₂) / 2) *
      dualCP p c k fm (mul2PowP p k j r)
  set S_1 := ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
      dualCP p c k f₁ (mul2PowP p k j r)
  set S_2 := ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
      dualCP p c k f₂ (mul2PowP p k j r)
  have hS_cs : S_m ^ 2 ≤ S_1 * S_2 := by
    have hpt : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * ((s₁ + s₂) / 2)) * ((p : ℝ) / 2) ^ ((s₁ + s₂) / 2) *
          dualCP p c k fm (mul2PowP p k j r) ≤
        Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
            dualCP p c k f₁ (mul2PowP p k j r)) *
        Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
            dualCP p c k f₂ (mul2PowP p k j r)) := fun j _ => by
      have hn1 : 0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
          (dualCP_nonneg hf₁_nn _)
      rw [← Real.sqrt_mul hn1]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, hwt_sq j]
      have hd := hdual_cs (mul2PowP p k j r)
      calc _ ≤ ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
                ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂)) *
                (dualCP p c k f₁ (mul2PowP p k j r) * dualCP p c k f₂ (mul2PowP p k j r)) :=
              mul_le_mul_of_nonneg_left hd (mul_nonneg
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)))
        _ = _ := by ring
    have hSm_nn : 0 ≤ S_m := Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg hfm_nn _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (Nat.totient (p ^ k)))
      (fun j => Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
        dualCP p c k f₁ (mul2PowP p k j r)))
      (fun j => Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
        dualCP p c k f₂ (mul2PowP p k j r)))
    have hq1 : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
        Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r)) ^ 2 =
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r) := fun j _ =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg hf₁_nn _))
    have hq2 : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
        Real.sqrt ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
          dualCP p c k f₂ (mul2PowP p k j r)) ^ 2 =
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ *
          dualCP p c k f₂ (mul2PowP p k j r) := fun j _ =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg hf₂_nn _))
    exact (pow_le_pow_left₀ hSm_nn (Finset.sum_le_sum hpt) 2).trans
      (hcs.trans_eq (by rw [Finset.sum_congr rfl hq1, Finset.sum_congr rfl hq2]))
  unfold klCycleSum
  have hS_nn : 0 ≤ S_m ^ 2 := sq_nonneg _
  have hinv_nn : 0 ≤ (1 - a)⁻¹ * (1 - b)⁻¹ := mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
  calc ((1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * ((s₁ + s₂) / 2)))⁻¹ * S_m) ^ 2
      = ((1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * ((s₁ + s₂) / 2)))⁻¹) ^ 2 * S_m ^ 2 :=
        mul_pow _ _ 2
    _ ≤ ((1 - a)⁻¹ * (1 - b)⁻¹) * (S_1 * S_2) := mul_le_mul hinv_cs hS_cs hS_nn hinv_nn
    _ = ((1 - a)⁻¹ * S_1) * ((1 - b)⁻¹ * S_2) := by ring

/-- **Pointwise Midpoint Log-Convexity** of `s ↦ klLiftIter p c s 1 1 M r` on `(0, ∞)`. -/
theorem klLiftIter_midpoint_log_convex {p : ℕ} {c : ℤ} {s₁ s₂ : ℝ}
    (hp : p.Prime) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ∀ (M r : ℕ), r ∈ coprimeModP p (1 + M) →
      klLiftIter p c ((s₁ + s₂) / 2) 1 (fun _ => 1) M r ^ 2 ≤
        klLiftIter p c s₁ 1 (fun _ => 1) M r * klLiftIter p c s₂ 1 (fun _ => 1) M r
  | 0, _, _ => by simp [klLiftIter]
  | M + 1, r, _ => by
      have ih := klLiftIter_midpoint_log_convex (c := c) hp hs₁ hs₂ M
      exact klCycleSum_midpoint_cs (c := c) (k := 1 + M + 1) hp (by omega) hs₁ hs₂
        (fun u hu => klLiftIter_nonneg_on hp (by linarith) (fun _ _ => by norm_num) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => klLiftIter_nonneg_on hp hs₁ (fun _ _ => by norm_num) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => klLiftIter_nonneg_on hp hs₂ (fun _ _ => by norm_num) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => ih u (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) r

/-! ## 3. Collatz-Wielandt Adversary Policy Upper-Bound Certificate -/

/-- **Adversary Policy Upper-Bound Certificate (`0` Axioms):**
Any deterministic lift policy `π : ℕ → ℕ` (`π u < p`) and positive witness `w > 0` on
`coprimeModP p B` satisfying `klCycleSum w (u + π u * p^B) ≤ μ * w u` forces
`klBellmanRadius p c B α ≤ μ`. -/
theorem klBellmanRadius_le_of_adversary_policy {p : ℕ} {c : ℤ} {B : ℕ} {α μ : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α)
    (pol : ℕ → ℕ) (hpol_lt : ∀ u ∈ coprimeModP p B, pol u < p)
    (w : ℕ → ℝ) (hw_pos : ∀ u ∈ coprimeModP p B, 0 < w u)
    (hpol : ∀ u ∈ coprimeModP p B,
      klCycleSum p c (B + 1) α w (u + pol u * p ^ B) ≤ μ * w u) :
    klBellmanRadius p c B α ≤ μ := by
  refine csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα⟩ fun ρ ⟨v, hv_pos, hsub⟩ => ?_
  have hneB : (coprimeModP p B).Nonempty := coprimeModP_nonempty hp hB
  obtain ⟨u₁, hu₁, hmax⟩ := Finset.exists_mem_eq_sup' hneB (fun u => v u / w u)
  set T : ℝ := v u₁ / w u₁
  have hT_pos : 0 < T := div_pos (hv_pos u₁ hu₁) (hw_pos u₁ hu₁)
  have hv_le_Tw : ∀ u ∈ coprimeModP p B, v u ≤ T * w u := fun u hu => by
    have hle : v u / w u ≤ T := (Finset.le_sup' (fun x => v x / w x) hu).trans_eq hmax
    exact (div_le_iff₀ (hw_pos u hu)).mp hle
  set r₁ : ℕ := u₁ + pol u₁ * p ^ B
  have hr₁_mem : r₁ ∈ coprimeModP p (B + 1) := by
    have hu₁' := coprimeModP_mem_iff.mp hu₁
    have hpow : p ^ (B + 1) = p * p ^ B := by rw [pow_succ']
    have hj := hpol_lt u₁ hu₁
    refine coprimeModP_mem_iff.mpr ⟨by dsimp [r₁]; nlinarith, ?_⟩
    have hd : p ∣ p ^ B := dvd_pow_self p (by omega : B ≠ 0)
    dsimp [r₁]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
    exact hu₁'.2
  have hr₁_mod : r₁ % p ^ B = u₁ := by
    dsimp [r₁]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu₁).1]
  have h1 := hsub r₁ hr₁_mem
  rw [hr₁_mod] at h1
  have h2 := klCycleSum_mono (c := c) (k := B + 1) hp hα
    (fun u hu => hv_le_Tw u (by simpa [show B + 1 - 1 = B by omega] using hu)) r₁
  rw [klCycleSum_const_mul] at h2
  have h3 := hpol u₁ hu₁
  have hchain : ρ * (T * w u₁) ≤ μ * (T * w u₁) := by
    have hv1 : v u₁ = T * w u₁ := (div_mul_cancel₀ _ (hw_pos u₁ hu₁).ne').symm
    rw [← hv1]
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 hT_pos.le).trans_eq (by rw [hv1]; ring)))
  have hTw_pos : 0 < T * w u₁ := mul_pos hT_pos (hw_pos u₁ hu₁)
  nlinarith

/-! ## 4. Direct Stage-1 `ReachesSeed` Equivalence (`p = 3, c = 1`) & Principal `#643` Bundle -/

/-- **Stage-1 Bellman-Fekete-`ReachesSeed` Equivalence (`p = 3, c = 1`, `0` Axioms).** -/
theorem fekete_gt_one_iff_exists_bellman_gt_one {α : ℝ} (hα : 0 < α) :
    1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α ↔
      ∃ B : ℕ, 1 ≤ B ∧ 1 < klBellmanRadius 3 1 B α := by
  have hp : Nat.Prime 3 := by decide
  have hpo : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  constructor
  · intro hgt
    obtain ⟨_, htend⟩ := klBellmanRadius_iSup_and_tendsto_fekete hp hpo hc hα
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (htend.eventually (lt_mem_nhds hgt))
    exact ⟨max 1 B₀, le_max_left _ _, hB₀ _ (le_max_right _ _)⟩
  · rintro ⟨B, hB, hgt⟩
    exact hgt.trans_le (klBellmanRadius_le_fekete_mul_lam hp hpo hc hB hα)

theorem bellman_gt_one_implies_reachesSeed {α : ℝ} {B : ℕ}
    (hα : 0 < α) (hB : 1 ≤ B) (hgt : 1 < klBellmanRadius 3 1 B α) :
    ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ) := by
  have h1_lt : 1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α :=
    (fekete_gt_one_iff_exists_bellman_gt_one hα).mpr ⟨B, hB, hgt⟩
  have heq := krasikov_exists_level_iff_zero_lp_and_fekete
    (by decide : Nat.Prime 3) (by decide) (c := 1) (by decide) hα
  obtain ⟨k, hk, htmin⟩ := heq.2.1.mpr (heq.2.2.mpr h1_lt)
  obtain ⟨c_k, hc_k, hbd, _⟩ := tmin_subinvariant_implies_reachesSeed_pow_bound hk hα htmin
  exact ⟨k, c_k, hk, hc_k, hbd⟩

/-- **Principal `#643` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_bellman_spectral_equiv_and_stage_one_bridge_core :
    (∀ (p : ℕ) (c : ℤ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      (∀ B : ℕ, 1 ≤ B →
        klBellmanRadius p c B α = klBellmanRadius p 1 B α ∧
        klBellmanRadius p c B α ≤ klBellmanRadius p c (B + 1) α ∧
        (minSyracuseDensity p 1 α B) ^ ((1 : ℝ) / (B : ℝ)) * kirchhoffLamP p α ≤
          klBellmanRadius p c B α ∧
        klBellmanRadius p c B α ≤ feketeKrasikovFloor p α * kirchhoffLamP p α) ∧
      (⨆ B : {B : ℕ // 1 ≤ B}, klBellmanRadius p c B.1 α) =
        feketeKrasikovFloor p α * kirchhoffLamP p α ∧
      Tendsto (fun B : ℕ => klBellmanRadius p c B α) atTop
        (nhds (feketeKrasikovFloor p α * kirchhoffLamP p α))) ∧
    (∀ (p : ℕ) (s₁ s₂ : ℝ), p.Prime → p % 2 = 1 → 0 < s₁ → s₁ ≤ s₂ →
      feketeKrasikovFloor p s₂ * kirchhoffLamP p s₂ ≤
        ((p : ℝ) / 2) ^ (s₂ - s₁) * (feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁)) ∧
    (∀ (p : ℕ) (c : ℤ) (s₁ s₂ : ℝ) (M r : ℕ), p.Prime → 0 < s₁ → 0 < s₂ →
      r ∈ coprimeModP p (1 + M) →
      klLiftIter p c ((s₁ + s₂) / 2) 1 (fun _ => 1) M r ^ 2 ≤
        klLiftIter p c s₁ 1 (fun _ => 1) M r * klLiftIter p c s₂ 1 (fun _ => 1) M r) ∧
    (∀ (α : ℝ), 0 < α →
      (1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α ↔
        ∃ B : ℕ, 1 ≤ B ∧ 1 < klBellmanRadius 3 1 B α)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hp hpo hc hα =>
    ⟨fun _ hB =>
      ⟨klBellmanRadius_odd_c_eq_one hp hpo hc hB,
       klBellmanRadius_mono_level hp hpo hc hB hα,
       telescoping_lower_bound_le_klBellmanRadius hp hpo hc hB hα,
       klBellmanRadius_le_fekete_mul_lam hp hpo hc hB hα⟩,
     klBellmanRadius_iSup_and_tendsto_fekete hp hpo hc hα⟩,
   fun _ _ _ hp hpo hs₁ h12 => fekete_mul_lam_upper_scaling hp hpo hs₁ h12,
   fun _ _ _ _ _ _ hp hs₁ hs₂ hr => klLiftIter_midpoint_log_convex hp hs₁ hs₂ _ _ hr,
   fun _ hα => fekete_gt_one_iff_exists_bellman_gt_one hα,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore

/- APAF Bioinformatics | KrasikovBellmanStageOneReachesSeedCore.lean | Approved | 2026-12-24 -/
