/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
import CollatzAnalytic.KrasikovParametricCoifmanFeffermanBase
import CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore
import CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore

/-!
# All-`α` 2-Branch Cover, Sharp Jensen Defect Floor, Shell Conservation & Principal `#671`

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; zero `#613`/`#614`/`#689` legacy hubs; zero `MeasureTheory`; pure `Finset`;
`collatz_conjecture_closed = false`) principal module for `#671`:

1. **`S1-A` (`p3_all_alpha_concrete_two_branch_cover`):** Exact all-`α > 0` concrete `2`-branch
   cover with `c_min(3, α) = 3 * (2^α - 1) * 2^(-6 * α)` (`3/64` at `α = 1`).
2. **`S2-A`:** Strict convexity `g_t''(z) > 0` of `g_t(z) = rpowDefectPhi t ((Real.exp z - 1)⁻¹)`
   for all `t ∈ (0, 1)` and `z > 0` (elementary proof via `u^t < t u + 1 - t` multiplied by
   `u + t > 0`), upgrading `#656`'s Haar defect floor and `#657`'s eigenmeasure defect floor to
   exact `θ = 1`.
3. **`S2-B`:** Exact zero-constant `#657 + #658` telescoping shell conservation law cancelling
   `p * λ_p(α₁) * α₂ * log 2` identically (no `orderOf` hypothesis required when `h > 0`), plus
   exact shell mass normalisation `p * λ_p(α₁) * ∑_{S_{B-1}} σ_B = ∑_{C_B} (ν_{B+1} K_{α₁})`.
4. **Principal Declaration `#671`:**
   `krasikov_all_alpha_cf_shell_conservation_and_sharp_jensen_defect` bundling `S1-A`, `S1-B2`,
   `S2-A`, and `S2-B` (excluding all killed closure routes `S1-B1`, `S2-B` cap, `S2-C1`,
   `S2-C2`; `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovFiniteLevelStrictGapBase
open CollatzAnalytic.KrasikovHaarLogRatioConservationBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovParametricCoifmanFeffermanBase

/-! ## 1. Sub-Track `S1-A` Addendum: Exact All-`α > 0` Concrete `2`-Branch Cover -/

/-- **S1-A (`p = 3`, `c = 1`, all `α > 0`):** Exact concrete `2`-branch cover with
`c_min(3, α) = 3 * (2^α - 1) * 2^(-6 * α)` (equals `3/64` at `α = 1`). -/
theorem p3_all_alpha_concrete_two_branch_cover {α : ℝ} (hα : 0 < α) {M r : ℕ}
    (hr : r ∈ coprimeModP 3 (2 + M)) :
    ∃ w₁ w₂ : ℕ,
      w₁ ∈ coprimeModP 3 (1 + M) ∧ w₂ ∈ coprimeModP 3 (1 + M) ∧
      w₁ % 3 = 1 ∧ w₂ % 3 = 2 ∧
      (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) *
          (normalizedSyracuseDensity 3 1 α M w₁ +
            normalizedSyracuseDensity 3 1 α M w₂) ≤
        normalizedSyracuseDensity 3 1 α (M + 1) r := by
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hlam_pos : 0 < kirchhoffLamP 3 α := kirchhoffLamP_pos hp hα
  have ht1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  set D := Nat.totient (3 ^ (2 + M))
  have hD_ge6 : 6 ≤ D := by
    dsimp [D]; rw [Nat.totient_prime_pow hp (by omega : 0 < 2 + M)]
    have h1 : 3 ^ 1 ≤ 3 ^ (2 + M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmod9_mem : r % 9 ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
    have h3 : r % 3 ≠ 0 := (coprimeModP_mem_iff.mp hr).2
    have hlt : r % 9 < 9 := Nat.mod_lt r (by decide)
    have h3' : (r % 9) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd r (by decide : 3 ∣ 9)]; exact h3
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hj_ex : ∃ j₁ j₂ : ℕ, j₁ < 6 ∧ j₂ < 6 ∧ j₁ ≠ j₂ ∧
      (2 ^ j₁ * r) % 9 = 2 ∧ (2 ^ j₂ * r) % 9 = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod9_mem
    rcases hmod9_mem with h | h | h | h | h | h
    · exact ⟨1, 3, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨5, 1, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨2, 4, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨3, 5, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
    · exact ⟨4, 0, by decide, by decide, by decide, by rw [Nat.mul_mod, h]; norm_num, by rw [Nat.mul_mod, h]; norm_num⟩
  obtain ⟨j₁, j₂, hj₁, hj₂, hjne, hhit₁, hhit₂⟩ := hj_ex
  have hpre : ∀ j, j < 6 → ((2 ^ j * r) % 9 = 2 ∨ (2 ^ j * r) % 9 = 8) →
      ∃ w ∈ coprimeModP 3 (1 + M),
        oddChildModP 3 1 (2 + M) w = mul2PowP 3 (2 + M) j r ∧
        w % 3 = (if (2 ^ j * r) % 9 = 2 then 1 else 2) := by
    intro j _ h9
    have hs_mem : mul2PowP 3 (2 + M) j r ∈ coprimeModP 3 (2 + M) := mul2PowP_mem hp hp_odd (by omega) hr
    have hs_mod9 : mul2PowP 3 (2 + M) j r % 9 = (2 ^ j * r) % 9 :=
      Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ 2 + M))
    have hs_shell : mul2PowP 3 (2 + M) j r ∈ oddChildLevel2Shell 3 1 (1 + M) := by
      refine Finset.mem_filter.mpr ⟨by simpa [show 1 + M + 1 = 2 + M by omega] using hs_mem, ?_, ?_⟩
      · rw [(by decide : halfCMod 3 1 1 = 2), ← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hs_mod9]
        rcases h9 with h2 | h8 <;> omega
      · rw [show (3 : ℕ) ^ 2 = 9 by norm_num, hs_mod9, (by decide : halfCMod 3 1 2 = 5)]
        rcases h9 with h2 | h8 <;> omega
    have himg := (oddChildModP_image_eq_level2_shell (p := 3) (k := 1 + M) (c := 1) hp hp_odd hc1 (by omega)).1
    rw [show 1 + M + 1 = 2 + M by omega] at himg
    rcases Finset.mem_image.mp (himg ▸ hs_shell) with ⟨w, hw, hcw⟩
    have h2w := (two_mul_oddChildModP_modEq_bm (p := 3) (k := 2 + M) (u := w) (c := 1) hp hp_odd).of_dvd
      (Int.natCast_dvd_natCast.mpr (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ 2 + M) : (9 : ℕ) ∣ 3 ^ (2 + M)))
    rw [hcw] at h2w
    have hm9n : (2 * (mul2PowP 3 (2 + M) j r % 9)) % 9 = (3 * (w % 3) + 1) % 9 := by
      have hm9 : ((2 * mul2PowP 3 (2 + M) j r : ℕ) : ℤ) % 9 = (3 * (w : ℤ) + 1) % 9 := by
        simpa [Int.ModEq] using h2w
      have hL : (2 * mul2PowP 3 (2 + M) j r) % 9 = (2 * (mul2PowP 3 (2 + M) j r % 9)) % 9 := by
        rw [Nat.mul_mod 2 _ 9, Nat.mul_mod 2 (_ % 9) 9, Nat.mod_mod]
      have hR : (3 * w + 1) % 9 = (3 * (w % 3) + 1) % 9 := by have := Nat.mod_add_div w 3; omega
      rw [← hL, ← hR]; exact_mod_cast hm9
    rw [hs_mod9] at hm9n
    have hw3 : w % 3 = if (2 ^ j * r) % 9 = 2 then 1 else 2 := by
      rcases h9 with h2 | h8
      · simp [h2] at hm9n ⊢; omega
      · simp [h8] at hm9n ⊢; omega
    exact ⟨w, hw, hcw, hw3⟩
  obtain ⟨w₁, hw₁, hcw₁, hw₁3⟩ := hpre j₁ hj₁ (Or.inl hhit₁)
  obtain ⟨w₂, hw₂, hcw₂, hw₂3⟩ := hpre j₂ hj₂ (Or.inr hhit₂)
  simp only [hhit₁, ↓reduceIte] at hw₁3
  simp only [hhit₂, (by decide : (8 : ℕ) ≠ 2), ↓reduceIte] at hw₂3
  refine ⟨w₁, w₂, hw₁, hw₂, hw₁3, hw₂3, ?_⟩
  set hM := normalizedSyracuseDensity 3 1 α M
  have hnorm_succ : normalizedSyracuseDensity 3 1 α (M + 1) r =
      klCycleSum 3 1 (2 + M) α hM r / kirchhoffLamP 3 α := by
    have hpow_ne : (kirchhoffLamP 3 α) ^ M ≠ 0 := (pow_pos hlam_pos M).ne'
    have hfun : hM = fun u => ((kirchhoffLamP 3 α) ^ M)⁻¹ * klLiftIter 3 1 α 1 (fun _ => 1) M u := by
      funext u; unfold hM normalizedSyracuseDensity; ring
    have hcast : klCycleSum 3 1 (1 + M + 1) α (klLiftIter 3 1 α 1 (fun _ => 1) M) r =
        klCycleSum 3 1 (2 + M) α (klLiftIter 3 1 α 1 (fun _ => 1) M) r := by
      rw [show 1 + M + 1 = 2 + M by omega]
    unfold normalizedSyracuseDensity
    rw [hfun, klCycleSum_const_mul]
    change klCycleSum 3 1 (1 + M + 1) α (klLiftIter 3 1 α 1 (fun _ => 1) M) r /
        (kirchhoffLamP 3 α) ^ (M + 1) = _
    rw [hcast, pow_succ]
    field_simp [hpow_ne, hlam_pos.ne']
  rw [hnorm_succ]; unfold klCycleSum
  have hfac_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlt1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    have hp1 : 0 < (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hterm_nn : ∀ j, 0 ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
      dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r) := fun j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => by
      split_ifs
      · exact normalizedSyracuseDensity_nonneg_on hp hα (by simpa [show 2 + M - 1 = 1 + M by omega] using hu)
      · rfl)
  have hpair_sub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range D := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun j _ _ => hterm_nn j)
  rw [Finset.sum_pair hjne] at hsum_ge
  have hw_ge : ∀ j, j < 6 →
      3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α)) ≤
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α / kirchhoffLamP 3 α := fun j hj => by
    have hlam : ((3 : ℝ) / 2) ^ α / kirchhoffLamP 3 α = 3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α) := by
      unfold kirchhoffLamP
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2),
          show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.rpow_neg (by norm_num)]
      have h3a : (3 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
      have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
      field_simp [h3a, h2a, (by linarith : (2 : ℝ) ^ α - 1 ≠ 0)]
    rw [mul_div_assoc, hlam, show (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α)) =
        3 * ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-α)) by ring,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by linarith)
    have hle5 : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    nlinarith
  have hd1 : dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j₁ r) = hM w₁ := by
    rw [show 2 + M = (1 + M) + 1 by omega] at hcw₁ ⊢; rw [← hcw₁]; exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw₁
  have hd2 : dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j₂ r) = hM w₂ := by
    rw [show 2 + M = (1 + M) + 1 by omega] at hcw₂ ⊢; rw [← hcw₂]; exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw₂
  rw [hd1, hd2] at hsum_ge
  have hnn1 : 0 ≤ hM w₁ := normalizedSyracuseDensity_nonneg_on hp hα hw₁
  have hnn2 : 0 ≤ hM w₂ := normalizedSyracuseDensity_nonneg_on hp hα hw₂
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
      dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r) := Finset.sum_nonneg fun j _ => hterm_nn j
  have hstep1 : (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) * (hM w₁ + hM w₂) ≤
      (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
        dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r)) / kirchhoffLamP 3 α := by
    have h1 := mul_le_mul_of_nonneg_right (hw_ge j₁ hj₁) hnn1
    have h2 := mul_le_mul_of_nonneg_right (hw_ge j₂ hj₂) hnn2
    have h3 := div_le_div_of_nonneg_right hsum_ge hlam_pos.le
    rw [div_mul_eq_mul_div] at h1 h2
    rw [add_div] at h3
    calc (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) * (hM w₁ + hM w₂)
        = (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) * hM w₁ +
          (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) * hM w₂ := by ring
      _ ≤ (2 : ℝ) ^ (-((j₁ : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α * hM w₁ / kirchhoffLamP 3 α +
          (2 : ℝ) ^ (-((j₂ : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α * hM w₂ / kirchhoffLamP 3 α :=
            add_le_add h1 h2
      _ ≤ _ := h3
  have hmul_fac := mul_le_mul_of_nonneg_right hfac_ge1 (div_nonneg hsum_nn hlam_pos.le)
  rw [one_mul] at hmul_fac
  have hgoal_eq : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      ((∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
        dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r)) / kirchhoffLamP 3 α) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
        (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (((3 : ℕ) : ℝ) / 2) ^ α *
          dualCP 3 1 (2 + M) hM (mul2PowP 3 (2 + M) j r)) / kirchhoffLamP 3 α := by
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, mul_div_assoc]
  exact (hstep1.trans hmul_fac).trans_eq (by simpa [D] using hgoal_eq)

/-! ## 2. Sub-Track `S2-A`: Strict Convexity & Sharp `θ = 1` Jensen Defect Floors -/

/-- Reparametrised subadditivity defect `g_t(z) = ψ_t((e^z - 1)⁻¹)` for `z > 0`. -/
def rpowDefectLogMap (t z : ℝ) : ℝ :=
  rpowDefectPhi t ((Real.exp z - 1)⁻¹)

lemma rpowDefectLogMap_eq {t z : ℝ} (hz : 0 < z) :
    rpowDefectLogMap t z =
      1 + (Real.exp z - 1) ^ (-t) - Real.exp (t * z) * (Real.exp z - 1) ^ (-t) := by
  have hw : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
  have h1 : 1 + (Real.exp z - 1)⁻¹ = Real.exp z / (Real.exp z - 1) := by field_simp [hw.ne']; ring
  unfold rpowDefectLogMap rpowDefectPhi
  rw [h1, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le,
      Real.div_rpow (Real.exp_pos z).le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
      ← Real.exp_mul, mul_comm z t]

private lemma rpow_lt_linear_of_gt_one {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu : 1 < u) :
    u ^ t < t * u + (1 - t) := by
  let f : ℝ → ℝ := fun x => t * x + (1 - t) - x ^ t
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t * (1 - x ^ (t - 1))) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => t * y + (1 - t)) t x := by
      simpa using ((hasDerivAt_id x).const_mul t).add_const (1 - t)
    have h2 : HasDerivAt (fun y : ℝ => y ^ t) (t * x ^ (t - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : StrictMonoOn f (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x hx => (hd x (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos (Set.mem_Ici.mp hx)))).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx1 : 1 < x := by simpa [interior_Ici] using hx
        rw [(hd x (one_pos.trans hx1)).deriv]
        have hlt1 : x ^ (t - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx1 (by linarith)
        exact mul_pos ht0 (sub_pos.mpr hlt1))
  have hgt : f 1 < f u := hmono (Set.mem_Ici.mpr le_rfl) hu.le hu
  have hf1 : f 1 = 0 := by simp [f]
  linarith

/-- Exact first derivative `g_t'(z) = t (e^z - 1)^{-t - 1} (e^{tz} - e^z)` on `z > 0`. -/
lemma hasDerivAt_rpowDefectLogMap {t z : ℝ} (hz : 0 < z) :
    HasDerivAt (rpowDefectLogMap t)
      (t * (Real.exp z - 1) ^ (-t - 1) * (Real.exp (t * z) - Real.exp z)) z := by
  have hw : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
  have hd_w : HasDerivAt (fun x => Real.exp x - 1) (Real.exp z) z := (Real.hasDerivAt_exp z).sub_const 1
  have hd_wn : HasDerivAt (fun x => (Real.exp x - 1) ^ (-t))
      ((-t) * (Real.exp z - 1) ^ (-t - 1) * Real.exp z) z :=
    (hd_w.rpow_const (p := -t) (Or.inl hw.ne')).congr_deriv (by ring)
  have hd_et : HasDerivAt (fun x => Real.exp (t * x)) (t * Real.exp (t * z)) z := by
    have hlin : HasDerivAt (fun x => t * x) t z := by simpa using (hasDerivAt_id z).const_mul t
    exact ((Real.hasDerivAt_exp (t * z)).comp z hlin).congr_deriv (by ring)
  have hcongr : rpowDefectLogMap t =ᶠ[nhds z]
      fun x => 1 + (Real.exp x - 1) ^ (-t) - Real.exp (t * x) * (Real.exp x - 1) ^ (-t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hz) fun x hx => rpowDefectLogMap_eq hx
  refine (((hd_wn.const_add 1).sub (hd_et.mul hd_wn)).congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hw_split : (Real.exp z - 1) ^ (-t) = (Real.exp z - 1) * (Real.exp z - 1) ^ (-t - 1) := by
    have h := (Real.rpow_add hw 1 (-t - 1)).symm
    rw [Real.rpow_one, show 1 + (-t - 1) = -t by ring] at h; exact h.symm
  rw [hw_split]; ring

/-- Exact second derivative `g_t''(z) = t (e^z - 1)^{-t - 2} (t e^{2z} + e^z - e^{(t+1)z} - t e^{tz})`. -/
lemma hasDerivAt_deriv_rpowDefectLogMap {t z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => t * (Real.exp x - 1) ^ (-t - 1) * (Real.exp (t * x) - Real.exp x))
      (t * (Real.exp z - 1) ^ (-t - 2) *
        (t * Real.exp (2 * z) + Real.exp z - Real.exp ((t + 1) * z) - t * Real.exp (t * z))) z := by
  have hw : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
  have hd_w : HasDerivAt (fun x => Real.exp x - 1) (Real.exp z) z := (Real.hasDerivAt_exp z).sub_const 1
  have hd_wn : HasDerivAt (fun x => (Real.exp x - 1) ^ (-t - 1))
      ((-t - 1) * (Real.exp z - 1) ^ (-t - 2) * Real.exp z) z :=
    (hd_w.rpow_const (p := -t - 1) (Or.inl hw.ne')).congr_deriv (by rw [show -t - 1 - 1 = -t - 2 by ring]; ring)
  have hd_et : HasDerivAt (fun x => Real.exp (t * x) - Real.exp x)
      (t * Real.exp (t * z) - Real.exp z) z := by
    have hlin : HasDerivAt (fun x => t * x) t z := by simpa using (hasDerivAt_id z).const_mul t
    exact (((Real.hasDerivAt_exp (t * z)).comp z hlin).congr_deriv (by ring)).sub (Real.hasDerivAt_exp z)
  refine ((hd_wn.const_mul t).mul hd_et).congr_deriv ?_
  have hw_split : (Real.exp z - 1) ^ (-t - 1) = (Real.exp z - 1) * (Real.exp z - 1) ^ (-t - 2) := by
    have h := (Real.rpow_add hw 1 (-t - 2)).symm
    rw [Real.rpow_one, show 1 + (-t - 2) = -t - 1 by ring] at h; exact h.symm
  have he2 : Real.exp z * Real.exp z = Real.exp (2 * z) := by rw [← Real.exp_add]; congr 1; ring
  have het1 : Real.exp z * Real.exp (t * z) = Real.exp ((t + 1) * z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hw_split]; linear_combination t * (Real.exp z - 1) ^ (-t - 2) * (t * he2 - het1)

/-- **S2-A (`rpowDefectLogMap_deriv2_pos`):** Exact strict positivity `g_t''(z) > 0` for all
`t ∈ (0, 1)` and `z > 0`, via `u^t < t u + 1 - t` (`u = e^z > 1`) multiplied by `u + t > 0`. -/
theorem rpowDefectLogMap_deriv2_pos {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hz : 0 < z) :
    0 < t * (Real.exp z - 1) ^ (-t - 2) *
      (t * Real.exp (2 * z) + Real.exp z - Real.exp ((t + 1) * z) - t * Real.exp (t * z)) := by
  have hw : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
  set u := Real.exp z; have hu : 1 < u := Real.one_lt_exp_iff.mpr hz
  have hconc : u ^ t < t * u + (1 - t) := rpow_lt_linear_of_gt_one ht0 ht1 hu
  have hut : Real.exp (t * z) = u ^ t := by dsimp [u]; rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, mul_comm]
  have he2 : Real.exp (2 * z) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; norm_num
  have het1 : Real.exp ((t + 1) * z) = u * u ^ t := by
    rw [← hut]; dsimp [u]; rw [← Real.exp_add]; congr 1; ring
  have hnum : t * Real.exp (2 * z) + Real.exp z - Real.exp ((t + 1) * z) - t * Real.exp (t * z) =
      (u + t) * (t * u + (1 - t) - u ^ t) + t * (1 - t) * (u - 1) := by
    rw [he2, het1, hut]; ring
  have hnum_pos : 0 < t * Real.exp (2 * z) + Real.exp z - Real.exp ((t + 1) * z) - t * Real.exp (t * z) := by
    rw [hnum]
    exact add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (by linarith))
  exact mul_pos (mul_pos ht0 (Real.rpow_pos_of_pos hw _)) hnum_pos

/-- **S2-A (`strictConvexOn_rpowDefectLogMap`):** `g_t` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_rpowDefectLogMap {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (rpowDefectLogMap t) := by
  let g' : ℝ → ℝ := fun x => t * (Real.exp x - 1) ^ (-t - 1) * (Real.exp (t * x) - Real.exp x)
  have hdg : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (rpowDefectLogMap t) (g' x) x :=
    fun _ hx => hasDerivAt_rpowDefectLogMap hx
  have hdg' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g'
      (t * (Real.exp x - 1) ^ (-t - 2) *
        (t * Real.exp (2 * x) + Real.exp x - Real.exp ((t + 1) * x) - t * Real.exp (t * x))) x :=
    fun _ hx => hasDerivAt_deriv_rpowDefectLogMap hx
  have hg'_mono : StrictMonoOn g' (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hdg' x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hx
        rw [(hdg' x hx').deriv]; exact rpowDefectLogMap_deriv2_pos ht0 ht1 hx')
  have hsm : StrictMonoOn (deriv (rpowDefectLogMap t)) (Set.Ioi 0) :=
    fun x hx y hy hxy => by rw [(hdg x hx).deriv, (hdg y hy).deriv]; exact hg'_mono hx hy hxy
  exact (hsm.mono interior_subset).strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)

/-- `g_t(z)` is antitone on `(0, ∞)` since `g_t'(z) = t (e^z - 1)^{-t-1} (e^{tz} - e^z) < 0`. -/
lemma rpowDefectLogMap_antitoneOn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    AntitoneOn (rpowDefectLogMap t) (Set.Ioi (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hasDerivAt_rpowDefectLogMap hx).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_rpowDefectLogMap (by simpa [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      rw [(hasDerivAt_rpowDefectLogMap hx').deriv]
      have hw : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx')
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht0.le (Real.rpow_pos_of_pos hw _).le)
        (by linarith [Real.exp_lt_exp.mpr (by nlinarith : t * x < x)]))

/-- **S2-A (`sharp_jensen_rpowDefectPhi_floor_of_log_cap`):** Sharp `θ = 1` Jensen defect floor
for ANY probability measure `σ` on a finite set `s` and `R > 0`. -/
theorem sharp_jensen_rpowDefectPhi_floor_of_log_cap
    {s : Finset ℕ} {σ R : ℕ → ℝ} {t C : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hC : 0 < C)
    (hσ_nn : ∀ u ∈ s, 0 ≤ σ u) (hσ_sum : ∑ u ∈ s, σ u = 1)
    (hR_pos : ∀ u ∈ s, 0 < R u)
    (hcap : ∑ u ∈ s, σ u * Real.log (1 + (R u)⁻¹) ≤ C) :
    rpowDefectPhi t ((Real.exp C - 1)⁻¹) ≤ ∑ u ∈ s, σ u * rpowDefectPhi t (R u) := by
  set z : ℕ → ℝ := fun u => Real.log (1 + (R u)⁻¹)
  have hz_pos : ∀ u ∈ s, 0 < z u := fun u hu => Real.log_pos (by linarith [inv_pos.mpr (hR_pos u hu)])
  have hz_eq : ∀ u ∈ s, rpowDefectLogMap t (z u) = rpowDefectPhi t (R u) := fun u hu => by
    unfold rpowDefectLogMap; dsimp [z]
    rw [Real.exp_log (by linarith [inv_pos.mpr (hR_pos u hu)]), add_sub_cancel_left, inv_inv]
  have hj := (strictConvexOn_rpowDefectLogMap ht0 ht1).convexOn.map_sum_le hσ_nn hσ_sum (fun u hu => hz_pos u hu)
  simp only [smul_eq_mul] at hj
  have hz_bar_pos : 0 < ∑ u ∈ s, σ u * z u := by
    have hne : s.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hσ_sum; norm_num at hσ_sum
    obtain ⟨u₀, hu₀, hmin_u⟩ := s.exists_min_image z hne
    calc 0 < z u₀ := hz_pos u₀ hu₀
      _ = ∑ u ∈ s, σ u * z u₀ := by rw [← Finset.sum_mul, hσ_sum, one_mul]
      _ ≤ ∑ u ∈ s, σ u * z u := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hmin_u u hu) (hσ_nn u hu)
  calc rpowDefectPhi t ((Real.exp C - 1)⁻¹)
      = rpowDefectLogMap t C := rfl
    _ ≤ rpowDefectLogMap t (∑ u ∈ s, σ u * z u) := rpowDefectLogMap_antitoneOn ht0 ht1 hz_bar_pos hC hcap
    _ ≤ ∑ u ∈ s, σ u * rpowDefectLogMap t (z u) := hj
    _ = ∑ u ∈ s, σ u * rpowDefectPhi t (R u) := Finset.sum_congr rfl fun u hu => by rw [hz_eq u hu]

/-- **S2-A (`klCycleSum_haar_rpowDefectPhi_sharp_floor`):** Sharp `θ = 1` upgrade of `#656`'s
Haar defect floor: `ψ_t((2^{p α} - 1)⁻¹) ≤ mean_{u ∈ C_B} ψ_t(R(u))`. -/
theorem klCycleSum_haar_rpowDefectPhi_sharp_floor {p B : ℕ} {c : ℤ} {α t : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα : 0 < α) (ht0 : 0 < t) (ht1 : t < 1)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    rpowDefectPhi t (((2 : ℝ) ^ ((p : ℝ) * α) - 1)⁻¹) ≤
      ((coprimeModP p B).card : ℝ)⁻¹ *
        ∑ u ∈ coprimeModP p B, rpowDefectPhi t (klChildRatio p c B α v u) := by
  set S := coprimeModP p B
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α v r := fun r hr =>
    klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα hv_pos hr
  have hR_pos : ∀ u ∈ S, 0 < klChildRatio p c B α v u := fun u hu =>
    div_pos (hh_pos _ (mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem_loc hp hp_odd hc (by omega))))
      (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) α) (hv_pos u hu))
  have hC_pos : 0 < (p : ℝ) * α * Real.log 2 :=
    mul_pos (mul_pos (by exact_mod_cast hp.pos) hα) (Real.log_pos (by norm_num))
  have hres := sharp_jensen_rpowDefectPhi_floor_of_log_cap (s := S) (σ := fun _ => (S.card : ℝ)⁻¹)
    (R := klChildRatio p c B α v) (t := t) (C := (p : ℝ) * α * Real.log 2) ht0 ht1 hC_pos
    (fun _ _ => inv_nonneg.mpr hS_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne']) hR_pos
    (by rw [← Finset.mul_sum]; exact (klCycleSum_haar_log_one_add_inv_ratio_eq (c := c) (v := v)
      hp hp_odd hc hord2 hB hα hv_pos).le)
  rw [← Finset.mul_sum] at hres
  have hexp_eq : Real.exp ((p : ℝ) * α * Real.log 2) = (2 : ℝ) ^ ((p : ℝ) * α) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rwa [hexp_eq] at hres

/-- **S2-A (`eigenmeasure_log_shift_cap_implies_sharp_nu_defect_floor`):**
Sharp `θ = 1` upgrade of `#657`'s eigenmeasure defect floor, removing `(1 - θ⁻¹)`. -/
theorem eigenmeasure_log_shift_cap_implies_sharp_nu_defect_floor
    {p B : ℕ} {c : ℤ} {α₁ α₂ t μ₁ M : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ht0 : 0 < t) (ht1 : t < 1) (hμ₁ : 0 < μ₁)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hν_nn : ∀ u ∈ coprimeModP p B, 0 ≤ ν B u)
    (hν_sum : ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r = 1)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u)
    (hsup : ∀ u ∈ coprimeModP p B,
      μ₁ * ν B u ≤ ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u)
    (hcap : nuLogShiftDefect p B c α₁ α₂ ν v ≤ M)
    (hC_pos : 0 < ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁) :
    let C := ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁
    rpowDefectPhi t ((Real.exp C - 1)⁻¹) ≤
      ∑ u ∈ coprimeModP p B, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u) := by
  intro C
  have hlog_cap := (eigenmeasure_log_shift_cap_implies_nu_defect_floor
    hp hp_odd hc hord2 hB hα₁ hα₂ ht0 ht1 hμ₁ hv_pos hν_nn hν_sum hproj hsup hcap hC_pos).1
  have hνB_sum : ∑ u ∈ coprimeModP p B, ν B u = 1 := by
    have hmaps : ∀ r ∈ coprimeModP p (B + 1), r % p ^ B ∈ coprimeModP p B := fun r hr => by
      refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))]; exact (coprimeModP_mem_iff.mp hr).2
    rw [← Finset.sum_congr rfl hproj, Finset.sum_fiberwise_of_maps_to hmaps, hν_sum]
  have hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r := fun r hr =>
    klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα₂ hv_pos hr
  have hR_pos : ∀ u ∈ coprimeModP p B, 0 < klChildRatio p c B α₂ v u := fun u hu =>
    div_pos (hh_pos _ (mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem_loc hp hp_odd hc (by omega))))
      (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) α₂) (hv_pos u hu))
  exact sharp_jensen_rpowDefectPhi_floor_of_log_cap ht0 ht1 hC_pos hν_nn hνB_sum hR_pos hlog_cap

/-! ## 3. Sub-Track `S2-B`: Exact Zero-Constant `#657 + #658` Shell Conservation Law -/

/-- Shell-projected profinite weight `σ_B(u) = ∑_{r ∈ liftFiber p B u} profiniteNuToSigma p α₁ ν (B+1) r`. -/
def shellWeightSum (p B : ℕ) (α₁ : ℝ) (ν : ℕ → ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ r ∈ liftFiber p B u, profiniteNuToSigma p α₁ ν (B + 1) r

/-- **S2-B (`shell_mass_normalisation_eq`):** Exact universal shell mass normalisation
`p * λ_p(α₁) * ∑_{u ∈ S_{B-1}} σ_B(u) = ∑_{u ∈ C_B} (ν_{B+1} K_{α₁})(u)`. -/
theorem shell_mass_normalisation_eq {p B : ℕ} {c : ℤ} {α₁ : ℝ} {ν : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα₁ : 0 < α₁) :
    (p : ℝ) * kirchhoffLamP p α₁ *
        ∑ u ∈ oddChildLevel2Shell p c (B - 1), shellWeightSum p B α₁ ν u =
      ∑ u ∈ coprimeModP p B,
        ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u := by
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α₁) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α₁ < 0)]
  set σ := profiniteNuToSigma p α₁ ν (B + 1)
  have hshell_eq : ∑ u ∈ oddChildLevel2Shell p c (B - 1), shellWeightSum p B α₁ ν u =
      ∑ r ∈ oddChildLevel2Shell p c B, σ r := by
    have hbi : oddChildLevel2Shell p c B =
        (oddChildLevel2Shell p c (B - 1)).biUnion (fun u => liftFiber p B u) := by
      ext r; simp only [Finset.mem_biUnion, mem_liftFiber_iff, oddChildLevel2Shell, Finset.mem_filter,
        show B - 1 + 1 = B by omega]
      constructor
      · rintro ⟨hr, h1, h2⟩
        exact ⟨r % p ^ B, ⟨mod_pow_mem_coprimeModP hp (by omega) hr,
          by rwa [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))],
          by rwa [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 2 ≤ B))]⟩, hr, rfl⟩
      · rintro ⟨u, ⟨_, h1, h2⟩, hr, hru⟩
        refine ⟨hr, ?_, ?_⟩
        · rw [← Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0)), hru]; exact h1
        · rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 2 ≤ B)), hru]; exact h2
    have hdisj : Set.PairwiseDisjoint (oddChildLevel2Shell p c (B - 1) : Set ℕ) (fun u => liftFiber p B u) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((mem_liftFiber_iff.mp h1).2.symm.trans (mem_liftFiber_iff.mp h2).2)
    rw [hbi, Finset.sum_biUnion hdisj]; rfl
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := B) (c := c) hp hp_odd hc (by omega)).1
  have hinj := oddChildModP_injOn (p := p) (k := B) (c := c) hp hp_odd (by omega)
  rw [hshell_eq, ← himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← half_p_rpow_div_one_sub hp hα₁, div_mul_eq_mul_div,
      profiniteNuToSigma_oddChild_eq hp hp_odd hc (by omega) hu,
      mul_div_cancel_left₀ _ h1q_pos.ne']

/-- **S2-B (`zero_constant_shell_log_ratio_conservation`):** Exact zero-constant `#657 + #658`
telescoping shell conservation law cancelling `p * λ_p(α₁) * α₂ * log 2` identically (no `orderOf`
hypothesis required when `h > 0`). -/
theorem zero_constant_shell_log_ratio_conservation
    {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hμ₂ : 0 < μ₂)
    (heig : IsExactBellmanEigenpair p c B α₂ μ₂ v)
    (hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) :
    ∑ u ∈ coprimeModP p B,
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
        Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
      (p : ℝ) * kirchhoffLamP p α₁ *
        (∑ u ∈ oddChildLevel2Shell p c (B - 1),
          shellWeightSum p B α₁ ν u *
            Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u))) +
      ((p : ℝ) / 2) ^ α₁ *
        (bellmanNuSlack p B c α₂ μ₂ ν v - bellmanSigSlack p B c α₁ α₂ μ₂ ν v) := by
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α₁) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α₁ < 0)]
  have h657 := klCycleSum_nu_log_one_add_inv_ratio_master_identity (ν := ν) (v := v)
    hp hp_odd hc (by omega : 1 ≤ B) hα₁ hα₂ heig.2.1 hh_pos
  have hslack := nuLogShiftDefect_bellman_slack_decomp (ν := ν) (v := v) (μ₂ := μ₂)
    hp hp_odd (by omega : 1 ≤ B) hα₁ hμ₂ heig.2.1 hh_pos
  have h658 := bellmanPotentialLogShift_eq_shell_reduction (ν := ν) (v := v) (μ₂ := μ₂)
    hp hp_odd hc hB hα₁ hα₂ heig
  have hpot : ((p : ℝ) / 2) ^ α₁ * bellmanPotentialLogShift p B α₁ ν v =
      (p : ℝ) * kirchhoffLamP p α₁ *
        (∑ u ∈ oddChildLevel2Shell p c (B - 1),
          shellWeightSum p B α₁ ν u *
            Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u))) -
      (p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) *
        (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) := by
    rw [show ((p : ℝ) / 2) ^ α₁ * bellmanPotentialLogShift p B α₁ ν v =
        (((p : ℝ) / 2) ^ α₁ / (1 - (2 : ℝ) ^ (-α₁))) *
          ((1 - (2 : ℝ) ^ (-α₁)) * bellmanPotentialLogShift p B α₁ ν v) by
        field_simp [h1q_pos.ne'], half_p_rpow_div_one_sub hp hα₁, h658]
    unfold shellWeightSum; ring
  rw [h657, hslack]; linarith [hpot]

/-! ## 4. Principal Declaration `#671` -/

/-- **Principal Declaration `#671`
(`krasikov_all_alpha_cf_shell_conservation_and_sharp_jensen_defect`):**
Unconditional universal structural bundle (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides; zero `#613`/`#614`/`#689` legacy hubs; zero `MeasureTheory`;
pure `Finset`; `collatz_conjecture_closed = false`). Excludes all killed closure routes. -/
theorem krasikov_all_alpha_cf_shell_conservation_and_sharp_jensen_defect :
    -- (S1-A) All-α ∈ (0, 1] [2/7, 11/7], all-α > 0 Tree-Doubling & 2-branch cover
    (∀ {c : ℤ} {α : ℝ}, ¬ ((3 : ℤ) ∣ c) → 0 < α → α ≤ 1 →
      ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
        (2 / 7 : ℝ) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) ≤
          statSyracuseDensity 3 c α (M + 1) r ∧
        statSyracuseDensity 3 c α (M + 1) r ≤
          (11 / 7 : ℝ) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M))) ∧
    (∀ {c : ℤ} {α : ℝ}, ¬ ((3 : ℤ) ∣ c) → 0 < α →
      ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
        rLo3 ((2 : ℝ) ^ α) * statSyracuseDensity 3 c α M (r % 3 ^ (1 + M)) ≤
          statSyracuseDensity 3 c α (M + 1) r ∧
        statSyracuseDensity 3 c α (M + 1) r ≤
          max (rMid3 ((2 : ℝ) ^ α)) (rHi3 ((2 : ℝ) ^ α)) *
            statSyracuseDensity 3 c α M (r % 3 ^ (1 + M))) ∧
    (∀ {α : ℝ}, 0 < α → ∀ {M r : ℕ}, r ∈ coprimeModP 3 (2 + M) →
      ∃ w₁ w₂ : ℕ, w₁ ∈ coprimeModP 3 (1 + M) ∧ w₂ ∈ coprimeModP 3 (1 + M) ∧
        w₁ % 3 = 1 ∧ w₂ % 3 = 2 ∧
        (3 * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(6 * α))) *
            (normalizedSyracuseDensity 3 1 α M w₁ + normalizedSyracuseDensity 3 1 α M w₂) ≤
          normalizedSyracuseDensity 3 1 α (M + 1) r) ∧
    -- (S1-B2) Sharp Hölder specialisations & parametric pure-Finset CF suite
    (∀ {C_RH : ℝ}, 0 < C_RH →
      cfAlphaSharp (3 / 2) C_RH = 1 / (8 * C_RH ^ 2) ∧
      cfAlphaSharp 2 C_RH = 1 / (4 * C_RH) ∧
      cfAlphaSharp (3 / 2) C_RH = C_RH * (2 * C_RH) ^ (-(3 : ℝ))) ∧
    (∀ {p : ℕ} {c : ℤ} {α q c_lo C_RH c_seed : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      0 < α → 1 < q → 0 < c_lo → c_lo < 1 → 1 ≤ C_RH → 0 < c_seed →
      (∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r) →
      (∀ u ∈ coprimeModP p 1, c_seed ≤ statSyracuseDensity p c α 0 u) →
      (∀ m : ℕ, ∀ r ∈ coprimeModP p (1 + m + 1),
        c_lo * statSyracuseDensity p c α m (r % p ^ (1 + m)) ≤ statSyracuseDensity p c α (m + 1) r) →
      (∀ {M k r₀ : ℕ}, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
        ballMeanModP p M k r₀ (fun r => (statSyracuseDensity p c α M r) ^ q) ≤
          C_RH * (statSyracuseDensity p c α k (r₀ % p ^ (1 + k))) ^ q) →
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
            c_seed ^ (-q₀) * M_neg))) ∧
    -- (S2-A) Strict convexity of g_t + sharp θ = 1 Haar & eigenmeasure defect floors
    (∀ {t : ℝ}, 0 < t → t < 1 → StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (rpowDefectLogMap t)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α t : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      1 ≤ B → 0 < α → 0 < t → t < 1 →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      rpowDefectPhi t (((2 : ℝ) ^ ((p : ℝ) * α) - 1)⁻¹) ≤
        ((coprimeModP p B).card : ℝ)⁻¹ *
          ∑ u ∈ coprimeModP p B, rpowDefectPhi t (klChildRatio p c B α v u)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ t μ₁ M : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      1 ≤ B → 0 < α₁ → 0 < α₂ → 0 < t → t < 1 → 0 < μ₁ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ u ∈ coprimeModP p B, 0 ≤ ν B u) →
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r = 1 →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) →
      (∀ u ∈ coprimeModP p B,
        μ₁ * ν B u ≤ ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) →
      nuLogShiftDefect p B c α₁ α₂ ν v ≤ M →
      0 < ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁ →
      let C := ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁
      rpowDefectPhi t ((Real.exp C - 1)⁻¹) ≤
        ∑ u ∈ coprimeModP p B, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u)) ∧
    -- (S2-B) Zero-constant shell conservation law + shell mass normalisation
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      2 ≤ B → 0 < α₁ → 0 < α₂ → 0 < μ₂ →
      IsExactBellmanEigenpair p c B α₂ μ₂ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) →
      ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
        (p : ℝ) * kirchhoffLamP p α₁ *
          (∑ u ∈ oddChildLevel2Shell p c (B - 1),
            shellWeightSum p B α₁ ν u *
              Real.log ((2 : ℝ) ^ α₂ * v u / v (mul2PowP p B 1 u))) +
        ((p : ℝ) / 2) ^ α₁ *
          (bellmanNuSlack p B c α₂ μ₂ ν v - bellmanSigSlack p B c α₁ α₂ μ₂ ν v)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ : ℝ} {ν : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α₁ →
      (p : ℝ) * kirchhoffLamP p α₁ *
          ∑ u ∈ oddChildLevel2Shell p c (B - 1), shellWeightSum p B α₁ ν u =
        ∑ u ∈ coprimeModP p B,
          ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) :=
  ⟨fun hc hα0 hα1 => statSyracuseDensity_three_unit_alpha_tree_doubling_sandwich hc hα0 hα1,
   fun hc hα => statSyracuseDensity_three_alpha_tree_doubling_sandwich hc hα,
   fun hα => p3_all_alpha_concrete_two_branch_cover hα,
   fun hC => cfAlphaSharp_specialisations _ hC,
   fun hp ho hc hα hq hcl hcl1 hCRH hcs hpos hseed hTD hRH =>
     parametric_ultrametric_coifman_fefferman_suite hp ho hc hα hq hcl hcl1 hCRH hcs hpos hseed hTD hRH,
   fun ht0 ht1 => strictConvexOn_rpowDefectLogMap ht0 ht1,
   fun hp ho hc hord hB hα ht0 ht1 hv =>
     klCycleSum_haar_rpowDefectPhi_sharp_floor hp ho hc hord hB hα ht0 ht1 hv,
   fun hp ho hc hord hB hα₁ hα₂ ht0 ht1 hμ₁ hv hν hsum hpr hsup hcap hC =>
     eigenmeasure_log_shift_cap_implies_sharp_nu_defect_floor
       hp ho hc hord hB hα₁ hα₂ ht0 ht1 hμ₁ hv hν hsum hpr hsup hcap hC,
   fun hp ho hc hB hα₁ hα₂ hμ₂ heig hh =>
     zero_constant_shell_log_ratio_conservation hp ho hc hB hα₁ hα₂ hμ₂ heig hh,
   fun hp ho hc hB hα₁ => shell_mass_normalisation_eq hp ho hc hB hα₁⟩

end

end CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore

-- APAF Bioinformatics | KrasikovSharpJensenDefectAndShellConservationCore.lean | Approved | 2026-12-26