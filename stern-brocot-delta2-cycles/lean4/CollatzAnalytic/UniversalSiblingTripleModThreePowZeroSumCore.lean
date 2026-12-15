/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AllLevelZeroDriftKirchhoffFluxBase
import CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

/-!
# Universal Sibling-Triple `mod 3^k` Zero-Sum & Infinite-Ray Renormalisation (`Track 57B` Part 2, `#390`)

Closes Track 57B on top of `AllLevelZeroDriftKirchhoffFluxBase` and
`SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore`:

1. **`universal_syracuse_sibling_triple_mod3pow_zero_sum`:**
   For **every** `k ≥ 2`, odd coprime-to-`3` parent `p`, and `a ≥ 1` with `2^a * p ≡ 1 (mod 3)`,
   setting `s_k = 2 * 3^(k - 1)`, the triple `n_j = (2^(a + j * s_k) * p - 1) / 3` (`j = 0, 1, 2`)
   either lies wholly in `3 ℤ` or spans a full top-trit coset mod `3^k` with exact cancellation
   `Δv^(k)(n₀) + Δv^(k)(n₁) + Δv^(k)(n₂) = 0`.
2. **`towerSiblingRayG_eq_fluc` & `single_generation_ray_renormalisation_step`:**
   Proves the infinite sibling-ray series `G^(k)(p) = ∑'_{a ≥ 1} (3 * Δv^(k)((2^a p - 1)/3) / 2^a)`
   converges to `Δv^(k+1)(p)` everywhere on `3 ∤ p` and separates level-`k` Kirchhoff trees into
   level-`(k + 1)` plus `(curv_k - tail_k)`.
3. **`multi_generation_ray_renormalisation_telescoping` & `de0137_untruncated_telescoping_cancellation_guard`:**
   Formalises `DE-0137` (`S_2 = S_K + ∑_{k=2}^{K-1} (curv_k - tail_k)` and `(2/3)^(K-2)` Route-I
   dilution) and exports principal declaration `#390`.
-/

namespace CollatzAnalytic.UniversalSiblingTripleModThreePowZeroSumCore

open scoped BigOperators Classical
open Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.AllLevelZeroDriftKirchhoffFluxBase
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

/-! ## 1. Universal All-`k` Syracuse Sibling-Triple Zero-Sum Law -/

private lemma towerTopTritFluc_mod_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    towerTopTritFluc k (n % 3 ^ k) = towerTopTritFluc k n := by
  unfold towerTopTritFluc
  rw [towerEigVec_mod_eq (by omega : 1 ≤ k)]
  have h3_dvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by rw [← pow_succ]; congr 1; omega⟩
  have hmod_sub : (n % 3 ^ k) % 3 ^ (k - 1) = n % 3 ^ (k - 1) := Nat.mod_mod_of_dvd n h3_dvd
  rw [← towerEigVec_mod_eq (by omega : 1 ≤ k - 1) (n % 3 ^ k), hmod_sub,
    towerEigVec_mod_eq (by omega : 1 ≤ k - 1)]

/-- **Universal All-`k` Syracuse Sibling-Triple Zero-Sum Law (`Track 57B`):**
For every `k ≥ 2`, `3 ∤ p`, and `a ≥ 1` with `2^a * p ≡ 1 (mod 3)`, letting `s = 2 * 3^(k - 1)`
and `n_j = (2^(a + j * s) * p - 1) / 3` (`j = 0, 1, 2`), either all three vanish mod `3` or
`Δv^(k)(n₀) + Δv^(k)(n₁) + Δv^(k)(n₂) = 0`. -/
theorem universal_syracuse_sibling_triple_mod3pow_zero_sum {k p a : ℕ} (hk : 2 ≤ k)
    (_hp3 : p % 3 ≠ 0) (_ha : 1 ≤ a) (hmod : (2 ^ a * p) % 3 = 1) :
    let s := 2 * 3 ^ (k - 1)
    let n₀ := (2 ^ a * p - 1) / 3
    let n₁ := (2 ^ (a + s) * p - 1) / 3
    let n₂ := (2 ^ (a + 2 * s) * p - 1) / 3
    (2 ^ (a + s) * p) % 3 = 1 ∧ (2 ^ (a + 2 * s) * p) % 3 = 1 ∧
    (n₀ % 3 = 0 → n₁ % 3 = 0 ∧ n₂ % 3 = 0) ∧
    (n₀ % 3 ≠ 0 → towerTopTritFluc k n₀ + towerTopTritFluc k n₁ + towerTopTritFluc k n₂ = 0) := by
  intro s n₀ n₁ n₂
  have hperm := syracuse_sibling_triple_topTrit_perm hk hmod
  dsimp only at hperm
  have hs1 : 2 ^ (a + s) * p = 2 ^ s * (2 ^ a * p) := by rw [pow_add]; ring
  have hs2 : 2 ^ (a + 2 * s) * p = (2 ^ s) ^ 2 * (2 ^ a * p) := by
    rw [pow_add, mul_comm 2 s, pow_mul]; ring
  have hn1_eq : n₁ = (2 ^ s * (2 ^ a * p) - 1) / 3 := by rw [← hs1]
  have hn2_eq : n₂ = ((2 ^ s) ^ 2 * (2 ^ a * p) - 1) / 3 := by rw [← hs2]
  refine ⟨by rw [hs1]; exact hperm.1, by rw [hs2]; exact hperm.2.1,
    fun h0 => by have h := hperm.2.2.2.2.1 h0; exact ⟨hn1_eq ▸ h.1, hn2_eq ▸ h.2⟩,
    fun hnz => ?_⟩
  have hsum := hperm.2.2.2.2.2 hnz (towerTopTritFluc k) (towerTopTritFluc_mod_eq hk)
  rw [← hn1_eq, ← hn2_eq] at hsum
  have hr0_3 : ((2 ^ a * p - 1) / 3) % 3 ≠ 0 := hnz
  have hm3 : (((2 ^ a * p - 1) / 3) % 3 ^ (k - 1)) % 3 ≠ 0 := by
    rwa [mod_three_of_mod_three_pow _ (k - 1) (by omega)]
  have hzero := towerTopTritFluc_sum_zero hk hm3
  linarith only [hsum, hzero]

/-! ## 2. Infinite All-Level Sibling-Ray Series `G^(k) = Δv^(k + 1)` & Truncated Renormalisation -/

/-- Level-`k` sibling-ray summand `3 * Δv^(k)((2^a * p - 1) / 3) / (2^a * p)` when valid (`a ≥ 1`). -/
noncomputable def towerSiblingRayTerm (k p a : ℕ) : ℝ :=
  if 1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
    3 * towerTopTritFluc k ((2 ^ a * p - 1) / 3) / ((2 : ℝ) ^ a * (p : ℝ))
  else 0

/-- Deterministic envelope bound `towerFlucBound k := v_max^(k) + v_max^(k - 1)` on `|Δv^(k)|`. -/
noncomputable def towerFlucBound (k : ℕ) : ℝ :=
  towerSupMax k + towerSupMax (k - 1)

lemma towerFlucBound_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ towerFlucBound k := by
  unfold towerFlucBound
  linarith only [(towerSupMax_pos (by omega : 1 ≤ k)).le, (towerSupMax_pos (by omega : 1 ≤ k - 1)).le]

lemma towerTopTritFluc_abs_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    |towerTopTritFluc k n| ≤ towerFlucBound k := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have ha_nn : 0 ≤ towerEigVec k n := by
    by_cases hn3 : n % 3 = 0
    · rw [towerEigVec_zero_of_dvd_three hk1 hn3]
    · exact (towerEigVec_pos hk1 hn3).2.2.le
  have hb_nn : 0 ≤ towerEigVec (k - 1) n := by
    by_cases hn3 : n % 3 = 0
    · rw [towerEigVec_zero_of_dvd_three hkm1 hn3]
    · exact (towerEigVec_pos hkm1 hn3).2.2.le
  have ha_ub : towerEigVec k n ≤ towerSupMax k := towerEigVec_le_supMax hk1
  have hb_ub : towerEigVec (k - 1) n ≤ towerSupMax (k - 1) := towerEigVec_le_supMax hkm1
  unfold towerTopTritFluc towerFlucBound
  rw [abs_le]
  constructor <;> linarith only [ha_nn, hb_nn, ha_ub, hb_ub]

/-- Doubling covariance across levels: `2 * Δv^(k+1)(r) = Δv^(k+1)(2r) + 3 * Δv^(k)((2r-1)/3)`. -/
theorem towerTopTritFluc_doubling {k r : ℕ} (hk : 2 ≤ k) (_hr3 : r % 3 ≠ 0) :
    2 * towerTopTritFluc (k + 1) r = towerTopTritFluc (k + 1) (2 * r) +
      (if (2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 then
        3 * towerTopTritFluc k ((2 * r - 1) / 3) else 0) := by
  have hd_hi := towerEigVec_doubling_eq (by omega : 1 ≤ k) r
  have hd_lo := towerEigVec_doubling_eq (by omega : 1 ≤ k - 1) r
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hd_lo
  rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k) (towerEigVec_mod_eq (by omega : 1 ≤ k))] at hd_hi
  rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k - 1) (towerEigVec_mod_eq (by omega : 1 ≤ k - 1))] at hd_lo
  have hiff : (r % 9 = 2 ∨ r % 9 = 8) ↔ ((2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0) := by omega
  unfold towerTopTritFluc
  rw [show k + 1 - 1 = k by omega]
  by_cases h28 : r % 9 = 2 ∨ r % 9 = 8
  · have hcond : (2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 := hiff.mp h28
    simp only [h28, ↓reduceIte] at hd_hi hd_lo
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    linarith only [hd_hi, hd_lo]
  · have hncond : ¬ ((2 * r) % 3 = 1 ∧ ((2 * r - 1) / 3) % 3 ≠ 0) := fun hc => h28 (hiff.mpr hc)
    simp only [h28, ↓reduceIte] at hd_hi hd_lo
    rw [ite_eq_right_iff.mpr fun h => absurd h hncond]
    linarith only [hd_hi, hd_lo]

lemma tower_ray_prefix_diff {k p : ℕ} (hk : 2 ≤ k) (hp3 : p % 3 ≠ 0) (hp1 : 1 ≤ p) :
    ∀ A : ℕ,
      towerTopTritFluc (k + 1) p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, towerSiblingRayTerm k p a =
        towerTopTritFluc (k + 1) (2 ^ A * p) / ((2 : ℝ) ^ A * (p : ℝ))
  | 0 => by simp
  | A + 1 => by
      have ih := tower_ray_prefix_diff hk hp3 hp1 A
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ A + 1)]
      have hc : Nat.Coprime (2 ^ A) 3 := (by decide : Nat.Coprime 2 3).pow_left A
      have hnd : ¬ (3 ∣ 2 ^ A) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc.symm
      rw [Nat.dvd_iff_mod_eq_zero] at hnd
      have hr3 : (2 ^ A * p) % 3 ≠ 0 := by
        have h2a : (2 ^ A) % 3 = 1 ∨ (2 ^ A) % 3 = 2 := by have := Nat.mod_lt (2 ^ A) (by decide : 0 < 3); omega
        rw [Nat.mul_mod]; rcases h2a with h | h <;> simp [h] <;> omega
      have hd := towerTopTritFluc_doubling hk hr3
      have h2_eq : 2 * (2 ^ A * p) = 2 ^ (A + 1) * p := by rw [pow_succ']; ring
      have ht_eq : towerSiblingRayTerm k p (A + 1) =
          (if (2 * (2 ^ A * p)) % 3 = 1 ∧ ((2 * (2 ^ A * p) - 1) / 3) % 3 ≠ 0 then
            3 * towerTopTritFluc k ((2 * (2 ^ A * p) - 1) / 3) else 0) / ((2 : ℝ) ^ (A + 1) * (p : ℝ)) := by
        unfold towerSiblingRayTerm; rw [h2_eq]; simp only [show 1 ≤ A + 1 by omega, true_and]
        split_ifs <;> simp [div_eq_mul_inv]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hden_ne : (2 : ℝ) ^ A * (p : ℝ) ≠ 0 := by positivity
      rw [h2_eq] at hd ht_eq
      calc towerTopTritFluc (k + 1) p / (p : ℝ) -
            (∑ a ∈ Finset.Icc 1 A, towerSiblingRayTerm k p a + towerSiblingRayTerm k p (A + 1))
          = (towerTopTritFluc (k + 1) p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, towerSiblingRayTerm k p a) -
              towerSiblingRayTerm k p (A + 1) := by ring
        _ = towerTopTritFluc (k + 1) (2 ^ A * p) / ((2 : ℝ) ^ A * (p : ℝ)) - towerSiblingRayTerm k p (A + 1) := by rw [ih]
        _ = towerTopTritFluc (k + 1) (2 ^ (A + 1) * p) / ((2 : ℝ) ^ (A + 1) * (p : ℝ)) := by
            rw [ht_eq]
            have hR : 2 * towerTopTritFluc (k + 1) (2 ^ A * p) -
                (if (2 ^ (A + 1) * p) % 3 = 1 ∧ ((2 ^ (A + 1) * p - 1) / 3) % 3 ≠ 0 then
                  3 * towerTopTritFluc k ((2 ^ (A + 1) * p - 1) / 3) else 0) =
                towerTopTritFluc (k + 1) (2 ^ (A + 1) * p) := by linarith only [hd]
            rw [← hR, show (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A from pow_succ' 2 A]
            field_simp [hden_ne]

/-- **All-Level Infinite Sibling-Ray Series `G^(k)(p) = Δv^(k+1)(p)` (`Track 57B`):**
For every `k ≥ 2` and every `p ≥ 1` (`3 ∤ p`), the geometric sibling-ray series converges
absolutely with `∑' a, (p : ℝ) * towerSiblingRayTerm k p a = towerTopTritFluc (k + 1) p`. -/
theorem towerSiblingRayG_eq_fluc {k p : ℕ} (hk : 2 ≤ k) (hp3 : p % 3 ≠ 0) (hp1 : 1 ≤ p) :
    HasSum (fun a : ℕ => towerSiblingRayTerm k p a) (towerTopTritFluc (k + 1) p / (p : ℝ)) ∧
    HasSum (fun a : ℕ => (p : ℝ) * towerSiblingRayTerm k p a) (towerTopTritFluc (k + 1) p) ∧
    ∑' a : ℕ, (p : ℝ) * towerSiblingRayTerm k p a = towerTopTritFluc (k + 1) p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hnorm_le : ∀ a : ℕ, ‖towerSiblingRayTerm k p a‖ ≤ (3 * towerFlucBound k / (p : ℝ)) * (1 / 2 : ℝ) ^ a := by
    intro a
    unfold towerSiblingRayTerm
    split_ifs with h
    · have hfl := towerTopTritFluc_abs_le hk ((2 ^ a * p - 1) / 3)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a * (p : ℝ)),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), one_div_pow]
      calc 3 * |towerTopTritFluc k ((2 ^ a * p - 1) / 3)| / ((2 : ℝ) ^ a * (p : ℝ))
          ≤ 3 * towerFlucBound k / ((2 : ℝ) ^ a * (p : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfl (by norm_num)) (by positivity)
        _ = (3 * towerFlucBound k / (p : ℝ)) * (1 / (2 : ℝ) ^ a) := by ring
    · rw [norm_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (towerFlucBound_nonneg hk)) hp_pos.le) (by positivity)
  have hgeom_sum : Summable (fun a : ℕ => (3 * towerFlucBound k / (p : ℝ)) * (1 / 2 : ℝ) ^ a) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_norm : Summable (fun a : ℕ => ‖towerSiblingRayTerm k p a‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hgeom_sum
  have hterm0 : towerSiblingRayTerm k p 0 = 0 := by unfold towerSiblingRayTerm; simp
  have hpartial : ∀ N : ℕ, 1 ≤ N →
      ∑ a ∈ Finset.range N, towerSiblingRayTerm k p a =
        towerTopTritFluc (k + 1) p / (p : ℝ) -
          towerTopTritFluc (k + 1) (2 ^ (N - 1) * p) / ((2 : ℝ) ^ (N - 1) * (p : ℝ)) := by
    intro N hN
    have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hterm0, zero_add]
    have hpref := tower_ray_prefix_diff hk hp3 hp1 (N - 1)
    linarith only [hpref]
  have htail_tend : Tendsto (fun N : ℕ =>
      towerTopTritFluc (k + 1) (2 ^ (N - 1) * p) / ((2 : ℝ) ^ (N - 1) * (p : ℝ))) atTop (nhds 0) := by
    have hpow_inv : Tendsto (fun N : ℕ => (towerFlucBound (k + 1) / (p : ℝ)) * (1 / 2 : ℝ) ^ (N - 1)) atTop (nhds 0) := by
      have hg : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hg_shift : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - 1)) atTop (nhds 0) :=
        hg.comp (tendsto_sub_atTop_nat 1)
      simpa using hg_shift.const_mul (towerFlucBound (k + 1) / (p : ℝ))
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hpow_inv
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N - 1) * (p : ℝ)), one_div_pow]
    calc |towerTopTritFluc (k + 1) (2 ^ (N - 1) * p)| / ((2 : ℝ) ^ (N - 1) * (p : ℝ))
        ≤ towerFlucBound (k + 1) / ((2 : ℝ) ^ (N - 1) * (p : ℝ)) :=
          div_le_div_of_nonneg_right (towerTopTritFluc_abs_le (by omega : 2 ≤ k + 1) _) (by positivity)
      _ = (towerFlucBound (k + 1) / (p : ℝ)) * (1 / (2 : ℝ) ^ (N - 1)) := by ring
  have htend_part : Tendsto (fun N : ℕ => ∑ a ∈ Finset.range N, towerSiblingRayTerm k p a) atTop
      (nhds (towerTopTritFluc (k + 1) p / (p : ℝ))) := by
    have hlim : Tendsto (fun N : ℕ => towerTopTritFluc (k + 1) p / (p : ℝ) -
        towerTopTritFluc (k + 1) (2 ^ (N - 1) * p) / ((2 : ℝ) ^ (N - 1) * (p : ℝ)))
        atTop (nhds (towerTopTritFluc (k + 1) p / (p : ℝ))) := by
      simpa using tendsto_const_nhds.sub htail_tend
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN => (hpartial N hN).symm⟩)
  have hhas : HasSum (fun a : ℕ => towerSiblingRayTerm k p a) (towerTopTritFluc (k + 1) p / (p : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hs_norm).mpr htend_part
  have hhas_mul : HasSum (fun a : ℕ => (p : ℝ) * towerSiblingRayTerm k p a) (towerTopTritFluc (k + 1) p) := by
    have hm := hhas.mul_left (p : ℝ)
    rwa [mul_div_cancel₀ _ hp_pos.ne'] at hm
  exact ⟨hhas, hhas_mul, hhas_mul.tsum_eq⟩

/-! ## 3. Multi-Generation Ray Renormalisation & `DE-0137` Guard -/

/-- Truncated level `k → k + 1` sibling-ray curvature at `p` inside `[1, X]`. -/
noncomputable def towerRayCurv (k X p : ℕ) : ℝ :=
  let A_fun := Nat.log 2 (X / p) + 1
  ∑ a ∈ Finset.Icc 1 A_fun,
    if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
      (3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3) /
        ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))
    else 0

/-- Finite-horizon truncation defect `Δv^(k+1)(p) / p - ∑_{a=1}^{A(p)} rayTerm(k, p, a)`. -/
noncomputable def towerRayTail (k X p : ℕ) : ℝ :=
  let A_fun := Nat.log 2 (X / p) + 1
  towerTopTritFluc (k + 1) p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A_fun, towerSiblingRayTerm k p a

private lemma tower_parent_curv_bound {k p K : ℕ} (hk : 2 ≤ k) (hp5 : 5 ≤ p) :
    ∑ a ∈ Finset.Icc 1 K,
      (if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
        |(3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3) /
          ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))|
      else 0) ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hB_nn : 0 ≤ towerFlucBound k := towerFlucBound_nonneg hk
  let f : ℕ → ℝ := fun a =>
    if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
      |(3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3) /
        ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))|
    else 0
  change ∑ a ∈ Finset.Icc 1 K, f a ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2
  have hterm_ge1 : ∀ a : ℕ, 1 ≤ a → f a ≤ (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) := by
    intro a ha1
    dsimp [f]; split_ifs
    · have hfl := towerTopTritFluc_abs_le hk ((2 ^ a * p - 1) / 3)
      have h2a_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ a := by
        exact_mod_cast (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) ha1))
      have h2p : (10 : ℝ) ≤ (2 : ℝ) ^ a * (p : ℝ) := by nlinarith only [h2a_ge2, hp5R]
      have hden_ge : (9 / 10 : ℝ) * ((2 : ℝ) ^ a) ^ 2 * (p : ℝ) ^ 2 ≤
          (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) := by
        have hsub : (9 / 10 : ℝ) * (2 : ℝ) ^ a * (p : ℝ) ≤ (2 : ℝ) ^ a * (p : ℝ) - 1 := by linarith only [h2p]
        have hm := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (2 : ℝ) ^ a * (p : ℝ))
        linarith only [hm, show (2 : ℝ) ^ a * (p : ℝ) * ((9 / 10 : ℝ) * (2 : ℝ) ^ a * (p : ℝ)) =
          (9 / 10 : ℝ) * ((2 : ℝ) ^ a) ^ 2 * (p : ℝ) ^ 2 by ring]
      have h4a_eq : ((2 : ℝ) ^ a) ^ 2 = (4 : ℝ) ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) := by nlinarith only [h2p]
      have hnum_le : |(3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3)| ≤ 3 * towerFlucBound k := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hfl]
      rw [abs_div, abs_of_pos hden_pos]
      calc |(3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3)| / ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))
          ≤ (3 * towerFlucBound k) / ((9 / 10 : ℝ) * (4 : ℝ) ^ a * (p : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (h4a_eq ▸ hden_ge)
        _ = (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) := by rw [one_div_pow]; ring
    · positivity
  have hgeom_1 : ∑ a ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ a ≤ (1 / 3 : ℝ) := by
    by_cases hK : 1 ≤ K
    · have hsum_rng : ∑ a ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ a =
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a - 1)
          (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
          (fun a₁ ha₁ a₂ ha₂ h => by have := Finset.mem_Icc.mp ha₁; have := Finset.mem_Icc.mp ha₂; omega)
          (fun j hj => ⟨1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun a ha => by
            conv_lhs => rw [show a = (a - 1) + 1 by have := (Finset.mem_Icc.mp ha).1; omega, pow_succ'])
      have hg := geom_sum_mul (1 / 4 : ℝ) K
      have h14_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
      have hs : ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j ≤ (4 / 3 : ℝ) := by linarith only [hg, h14_nn]
      rw [hsum_rng]; linarith only [hs]
    · have hK0 : K = 0 := by omega
      subst hK0; simp
  calc ∑ a ∈ Finset.Icc 1 K, f a
      ≤ ∑ a ∈ Finset.Icc 1 K, (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) :=
        Finset.sum_le_sum fun a ha => hterm_ge1 a (Finset.mem_Icc.mp ha).1
    _ = (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ a :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hgeom_1 (by positivity)
    _ ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2 := by
        have h109 : (10 / 9 : ℝ) * (towerFlucBound k / (p : ℝ) ^ 2) ≤ 2 * (towerFlucBound k / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h109, show (10 / 3 : ℝ) * towerFlucBound k / (p : ℝ) ^ 2 * (1 / 3 : ℝ) =
          (10 / 9 : ℝ) * (towerFlucBound k / (p : ℝ) ^ 2) by ring,
          show 2 * towerFlucBound k / (p : ℝ) ^ 2 = 2 * (towerFlucBound k / (p : ℝ) ^ 2) by ring]

private lemma tower_ray_tail_bound {k p A X : ℕ} (hk : 2 ≤ k) (hp3 : p % 3 ≠ 0) (hp1 : 1 ≤ p)
    (hX : 1 ≤ X) (hcov : X ≤ 2 ^ A * p) :
    |towerTopTritFluc (k + 1) p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 A, towerSiblingRayTerm k p a| ≤
      towerFlucBound (k + 1) / (X : ℝ) := by
  rw [tower_ray_prefix_diff hk hp3 hp1 A]
  have hc : Nat.Coprime (2 ^ A) 3 := (by decide : Nat.Coprime 2 3).pow_left A
  have hnd : ¬ (3 ∣ 2 ^ A) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc.symm
  rw [Nat.dvd_iff_mod_eq_zero] at hnd
  have hcop : (2 ^ A * p) % 3 ≠ 0 := by
    have h2a : (2 ^ A) % 3 = 1 ∨ (2 ^ A) % 3 = 2 := by have := Nat.mod_lt (2 ^ A) (by decide : 0 < 3); omega
    rw [Nat.mul_mod]; rcases h2a with h | h <;> simp [h] <;> omega
  have hg := towerTopTritFluc_abs_le (by omega : 2 ≤ k + 1) (2 ^ A * p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ A * (p : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  rw [abs_div, abs_of_pos hden_pos]
  calc |towerTopTritFluc (k + 1) (2 ^ A * p)| / ((2 : ℝ) ^ A * (p : ℝ))
      ≤ towerFlucBound (k + 1) / ((2 : ℝ) ^ A * (p : ℝ)) := div_le_div_of_nonneg_right hg hden_pos.le
    _ ≤ towerFlucBound (k + 1) / (X : ℝ) :=
        div_le_div_of_nonneg_left (towerFlucBound_nonneg (by omega)) hX_pos (by exact_mod_cast hcov)

/-- **Single-Generation Exact Sibling-Ray Renormalisation (`S_k = S_{k+1} + ∑ (curv_k - tail_k)`, `∀ k ≥ 2`):** -/
theorem single_generation_ray_renormalisation_step {k w X : ℕ} (hk : 2 ≤ k)
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw_cop3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) (hX : w ≤ X) :
    towerKirchhoffScore k w X = towerKirchhoffScore (k + 1) w X +
      ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p) ∧
    (∀ p ∈ oddAllSet w X, 5 ≤ p ∧
      |towerRayCurv k X p| ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2 ∧
      |towerRayTail k X p| ≤ towerFlucBound (k + 1) / (X : ℝ)) := by
  let A_fun : ℕ → ℕ := fun p => Nat.log 2 (X / p) + 1
  let child : ℕ → ℕ → ℕ := fun p a => (2 ^ a * p - 1) / 3
  let P_ok : ℕ → ℕ → Prop := fun p a => (2 ^ a * p) % 3 = 1 ∧ (child p a) % 3 ≠ 0
  have hp_prop : ∀ p ∈ oddAllSet w X, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≤ X ∧ ReachesSeed w p := fun p hp => by
    have hf := Finset.mem_filter.mp hp; have hr := Finset.mem_filter.mp hf.1; have hI := Finset.mem_Icc.mp hr.1
    have hne1 : p ≠ 1 := fun h1 => by subst h1; rcases hr.2.2 with ⟨t, ht⟩; rcases iterShortcut_one_mem t with h | h <;> omega
    exact ⟨by omega, hf.2, hr.2.1, hI.2, hr.2.2⟩
  have hno_w : ∀ p ∈ oddAllSet w X, ∀ a : ℕ, 1 ≤ a → (2 ^ a * p) % 3 = 1 → child p a ≠ w := fun p hp a ha hmod heqw => by
    obtain ⟨hp5, hp_odd, _, _, hreach⟩ := hp_prop p hp
    have hmul : 3 * w + 1 = 2 ^ a * p := by dsimp [child] at heqw; rw [← heqw]; omega
    obtain ⟨hst, _⟩ := ssr_preimage_eq (by omega : 1 ≤ w) (by omega : 1 ≤ p) hp_odd hmul
    have hshort : shortcutStep w = 2 ^ (a - 1) * p := by
      unfold shortcutStep; have hne0 : w % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have h2eq : 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hreach_sh : ReachesSeed w (shortcutStep w) := by
      rw [hshort]; exact (odd_target_reachesSeed_two_pow_iff.1 hw_odd (a - 1) p).mpr hreach
    rcases hreach_sh with ⟨t, ht⟩
    exact hnp (t + 1) (by omega) (by simpa [iterShortcut] using ht)
  have hcov_a : ∀ p ∈ oddAllSet w X, ∀ a ∈ Finset.Icc 1 (A_fun p), 2 ^ (a - 1) * p ≤ X := fun p hp a ha => by
    obtain ⟨_, _, _, hpX, _⟩ := hp_prop p hp
    have ha_le : a - 1 ≤ Nat.log 2 (X / p) := by have := (Finset.mem_Icc.mp ha).2; dsimp [A_fun] at this; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ha_le
    have hlog := Nat.pow_log_le_self 2 (Nat.div_pos hpX (by omega : 0 < p)).ne'
    calc 2 ^ (a - 1) * p ≤ (X / p) * p := Nat.mul_le_mul_right p (hpow.trans hlog)
      _ ≤ X := Nat.div_mul_le_self X p
  let S_pair := (oddAllSet w X).sigma fun p => (Finset.Icc 1 (A_fun p)).filter (P_ok p)
  have hsum_odd : ∑ m ∈ oddInSet w X, towerOddTopTritFluc k m =
      ∑ p ∈ oddAllSet w X, ∑ a ∈ Finset.Icc 1 (A_fun p),
        (if P_ok p a then towerOddTopTritFluc k (child p a) else 0) := by
    have hbij : ∑ pa ∈ S_pair, towerOddTopTritFluc k (child pa.1 pa.2) =
        ∑ m ∈ oddInSet w X, towerOddTopTritFluc k m := by
      refine Finset.sum_bij (fun pa _ => child pa.1 pa.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨p, a⟩ hpa
        rcases Finset.mem_sigma.mp hpa with ⟨hp, haf⟩
        have hmem_Icc := (Finset.mem_filter.mp haf).1
        have hok := (Finset.mem_filter.mp haf).2
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp hmem_Icc).1
        obtain ⟨hp5, hp_odd, _, _, hreach⟩ := hp_prop p hp
        have h2a := hcov_a p hp a hmem_Icc
        have hm_m3 : (2 ^ a * p) % 3 = 1 := hok.1
        have hm_nz : child p a % 3 ≠ 0 := hok.2
        have hm_eq : 3 * child p a + 1 = 2 ^ a * p := by dsimp [child]; omega
        have hm_pos : 1 ≤ child p a := by have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5; omega
        have hm_odd : child p a % 2 = 1 := by
          have : 2 ∣ 2 ^ a * p := ⟨2 ^ (a - 1) * p, by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]⟩
          omega
        have hhalf : (3 * child p a + 1) / 2 ≤ X := by
          have h2eq : 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
          omega
        have hm_le_X : child p a ≤ X := by omega
        have hne_w : child p a ≠ w := hno_w p hp a ha1 hm_m3
        obtain ⟨hst, _⟩ := ssr_preimage_eq hm_pos (by omega : 1 ≤ p) hp_odd hm_eq
        simp only [oddInSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm_pos, hm_le_X⟩, hm_odd, hm_nz, hne_w,
          (ssr_odd_reaches_step_iff hw_odd hm_pos hm_odd hne_w).mpr (by rwa [hst]), hhalf⟩
      · rintro ⟨p₁, a₁⟩ hpa₁ ⟨p₂, a₂⟩ hpa₂ heq
        rcases Finset.mem_sigma.mp hpa₁ with ⟨hp₁, haf₁⟩; rcases Finset.mem_sigma.mp hpa₂ with ⟨hp₂, haf₂⟩
        have ha1 : 1 ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp haf₁).1).1
        have ha2 : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp haf₂).1).1
        have hok1 : (2 ^ a₁ * p₁) % 3 = 1 := (Finset.mem_filter.mp haf₁).2.1
        have hok2 : (2 ^ a₂ * p₂) % 3 = 1 := (Finset.mem_filter.mp haf₂).2.1
        obtain ⟨hp5_1, hp_odd1, _, _, _⟩ := hp_prop p₁ hp₁; obtain ⟨hp5_2, hp_odd2, _, _, _⟩ := hp_prop p₂ hp₂
        have hc1_ge : 1 ≤ child p₁ a₁ := by
          have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5_1; dsimp [child]; omega
        have heq1 : 3 * child p₁ a₁ + 1 = 2 ^ a₁ * p₁ := by dsimp [child]; omega
        have heq2 : 3 * child p₁ a₁ + 1 = 2 ^ a₂ * p₂ := by rw [heq]; dsimp [child]; omega
        obtain ⟨hsp1, hsa1⟩ := ssr_preimage_eq hc1_ge (by omega) hp_odd1 heq1
        obtain ⟨hsp2, hsa2⟩ := ssr_preimage_eq hc1_ge (by omega) hp_odd2 heq2
        exact Sigma.ext (hsp1.symm.trans hsp2) (heq_of_eq (hsa1.symm.trans hsa2))
      · intro m hm
        simp only [oddInSet, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, _⟩, hm_odd, hm3, hne_w, hm_reach, hhalf⟩ := hm
        obtain ⟨h2a, hp1, hp_odd⟩ := fiba_syrStepNat_spec hm1
        set p := syrStepNat m; set a := padicValNat 2 (3 * m + 1)
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by
          have : p = 3 * m + 1 := by simpa [ha0] using h2a
          omega
        have h2a_half : 2 ^ (a - 1) * p = (3 * m + 1) / 2 := by
          have : 2 * (2 ^ (a - 1) * p) = 3 * m + 1 := by
            calc 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
              _ = 3 * m + 1 := h2a
          omega
        have hp_le_X : p ≤ X := calc p = 2 ^ 0 * p := by simp
          _ ≤ 2 ^ (a - 1) * p := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) (by omega))
          _ ≤ X := by omega
        have hp3 : p % 3 ≠ 0 := fun h => by
          have : 3 ∣ 2 ^ a * p := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
          omega
        have hp_mem : p ∈ oddAllSet w X := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hp_le_X⟩, hp3,
            (ssr_odd_reaches_step_iff hw_odd hm1 hm_odd hne_w).mp hm_reach⟩, hp_odd⟩
        have ha_mem : a ∈ Finset.Icc 1 (A_fun p) := by
          refine Finset.mem_Icc.mpr ⟨ha1, ?_⟩
          have h2a_div : 2 ^ (a - 1) ≤ X / p :=
            (Nat.le_div_iff_mul_le hp1).mpr (by rw [h2a_half]; exact hhalf)
          have hlog_le := Nat.le_log_of_pow_le (by decide : 1 < 2) h2a_div
          dsimp [A_fun]; omega
        have hok_pa : P_ok p a := ⟨by omega, by rw [show child p a = m by dsimp [child]; omega]; exact hm3⟩
        exact ⟨⟨p, a⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_filter.mpr ⟨ha_mem, hok_pa⟩⟩, by dsimp [child]; omega⟩
    rw [← hbij]; dsimp only [S_pair]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  have hterm_split : ∀ p ∈ oddAllSet w X,
      (∑ a ∈ Finset.Icc 1 (A_fun p), (if P_ok p a then towerOddTopTritFluc k (child p a) else 0)) =
        towerTopTritFluc (k + 1) p / (p : ℝ) + (towerRayCurv k X p - towerRayTail k X p) := fun p hp => by
    obtain ⟨hp5, _, _, _, _⟩ := hp_prop p hp
    have hid : ∑ a ∈ Finset.Icc 1 (A_fun p), (if P_ok p a then towerOddTopTritFluc k (child p a) else 0) =
        ∑ a ∈ Finset.Icc 1 (A_fun p), towerSiblingRayTerm k p a + towerRayCurv k X p := by
      unfold towerRayCurv; dsimp only [A_fun]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      unfold towerSiblingRayTerm
      by_cases hok : P_ok p a
      · rw [ite_eq_left_iff.mpr fun h => absurd hok h,
          ite_eq_left_iff.mpr fun h => absurd (⟨ha1, hok.1, hok.2⟩ :
            1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0) h,
          ite_eq_left_iff.mpr fun h => absurd (⟨hok.1, hok.2⟩ :
            (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0) h]
        have hm_eq_nat : 3 * child p a + 1 = 2 ^ a * p := by have := hok.1; dsimp [child]; omega
        have hm_eq : 3 * (child p a : ℝ) = (2 : ℝ) ^ a * (p : ℝ) - 1 := by
          have hc : ((3 * child p a + 1 : ℕ) : ℝ) = ((2 ^ a * p : ℕ) : ℝ) := congrArg Nat.cast hm_eq_nat
          push_cast at hc; linarith only [hc]
        have h2a_gt : (1 : ℝ) < (2 : ℝ) ^ a * (p : ℝ) := by
          have : 2 * 5 ≤ 2 ^ a * p := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5
          exact_mod_cast (by omega : 1 < 2 ^ a * p)
        have hm_pos : (child p a : ℝ) ≠ 0 := by linarith only [hm_eq, h2a_gt]
        have hden_ne : (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) ≠ 0 := by nlinarith only [h2a_gt]
        unfold towerOddTopTritFluc
        have hmul_3 : towerTopTritFluc k (child p a) / (child p a : ℝ) =
            3 * towerTopTritFluc k (child p a) / ((2 : ℝ) ^ a * (p : ℝ) - 1) := by
          field_simp [hm_pos]; rw [← hm_eq]; ring
        rw [hmul_3]; dsimp only [child]; field_simp [hden_ne]; ring
      · have hnot1 : ¬ (1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0) :=
          fun h => hok ⟨h.2.1, h.2.2⟩
        have hnot2 : ¬ ((2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0) :=
          fun h => hok ⟨h.1, h.2⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h hok,
          ite_eq_right_iff.mpr fun h => absurd h hnot1,
          ite_eq_right_iff.mpr fun h => absurd h hnot2, add_zero]
    rw [hid]; unfold towerRayTail; ring
  have hsum_all : ∑ m ∈ oddInSet w X, towerOddTopTritFluc k m =
      ∑ p ∈ oddAllSet w X, towerTopTritFluc (k + 1) p / (p : ℝ) +
        ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p) := by
    rw [hsum_odd, Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
  have hoddAll_split : oddAllSet w X = insert w (oddExitSet w X ∪ oddInSet w X) := by
    ext p
    simp only [oddAllSet, reachCop3Set, oddExitSet, oddInSet, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpI, hp3, hpr⟩, hp_odd⟩
      by_cases hpw : p = w
      · exact Or.inl hpw
      · by_cases hlt : X < (3 * p + 1) / 2
        · exact Or.inr (Or.inl ⟨hpI, hp_odd, hp3, hpw, hpr, hlt⟩)
        · exact Or.inr (Or.inr ⟨hpI, hp_odd, hp3, hpw, hpr, by omega⟩)
    · rintro (rfl | ⟨hpI, hp_odd, hp3, _, hpr, _⟩ | ⟨hpI, hp_odd, hp3, _, hpr, _⟩)
      · exact ⟨⟨⟨by omega, hX⟩, hw_cop3, reachesSeed_self p⟩, hw_odd⟩
      · exact ⟨⟨hpI, hp3, hpr⟩, hp_odd⟩
      · exact ⟨⟨hpI, hp3, hpr⟩, hp_odd⟩
  have hw_not_mem : w ∉ oddExitSet w X ∪ oddInSet w X := by
    simp only [Finset.mem_union, oddExitSet, oddInSet, Finset.mem_filter]
    rintro (h | h) <;> exact h.2.2.2.1 rfl
  have hdisj_ei : Disjoint (oddExitSet w X) (oddInSet w X) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.2.2.2.2
    have h2 := (Finset.mem_filter.mp hp2).2.2.2.2.2
    omega
  have hsum_oddAll_fluc : ∑ p ∈ oddAllSet w X, towerTopTritFluc (k + 1) p / (p : ℝ) =
      towerTopTritFluc (k + 1) w / (w : ℝ) +
        ∑ p ∈ oddExitSet w X, towerTopTritFluc (k + 1) p / (p : ℝ) +
        ∑ p ∈ oddInSet w X, towerOddTopTritFluc (k + 1) p := by
    rw [hoddAll_split, Finset.sum_insert hw_not_mem, Finset.sum_union hdisj_ei]
    change _ = _ + _ + ∑ p ∈ oddInSet w X, towerTopTritFluc (k + 1) p / (p : ℝ)
    ring
  have hfluc_v : ∀ n : ℕ, towerEigVec (k + 1) n = towerEigVec k n + towerTopTritFluc (k + 1) n := fun n => by
    simp [towerTopTritFluc]
  have hscore_eq : towerKirchhoffScore k w X = towerKirchhoffScore (k + 1) w X +
      ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p) := by
    unfold towerKirchhoffScore
    rw [hsum_all, hsum_oddAll_fluc]
    have hroot : towerEigVec (k + 1) w / (w : ℝ) =
        towerEigVec k w / (w : ℝ) + towerTopTritFluc (k + 1) w / (w : ℝ) := by
      rw [hfluc_v w]; ring
    have hexit : ∑ n ∈ oddExitSet w X, towerEigVec (k + 1) n / (n : ℝ) =
        ∑ n ∈ oddExitSet w X, towerEigVec k n / (n : ℝ) +
          ∑ n ∈ oddExitSet w X, towerTopTritFluc (k + 1) n / (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hfluc_v n]; ring
    linarith only [hroot, hexit]
  refine ⟨hscore_eq, fun p hp => ?_⟩
  obtain ⟨hp5, _, hp3, hpX, _⟩ := hp_prop p hp
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / p)
  have hcov_X : X ≤ 2 ^ A_fun p * p := by
    have hp_pos : 0 < p := by omega
    have : X / p + 1 ≤ 2 ^ A_fun p := hlt
    calc X = (X / p) * p + X % p := by rw [mul_comm]; exact (Nat.div_add_mod X p).symm
      _ ≤ (X / p + 1) * p := by have := Nat.mod_lt X hp_pos; nlinarith only [this]
      _ ≤ 2 ^ A_fun p * p := Nat.mul_le_mul_right p this
  have hcurv_bd : |towerRayCurv k X p| ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2 := by
    unfold towerRayCurv
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have habs : ∀ a, |if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
        (3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3) /
          ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1)) else 0| =
        if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
          |(3 : ℝ) * towerTopTritFluc k ((2 ^ a * p - 1) / 3) /
            ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))| else 0 := fun a => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => habs a]
    exact tower_parent_curv_bound hk hp5
  exact ⟨hp5, hcurv_bd, tower_ray_tail_bound hk hp3 (by omega) (by omega) hcov_X⟩

/-- **Multi-Generation Sibling-Ray Telescoping & `DE-0137` Cancellation/Dilution Guard (`Track 57B`):**
For every `K ≥ 2`, untruncated exact telescoping over `k ∈ [2, K - 1]` satisfies
`S_2 = S_K + ∑_{k=2}^{K-1} ∑_{p ∈ oddAllSet w X} (curv_k - tail_k)` (cancelling back to `S_2`),
while Route I level-`K` outer density constants dilute as `((1 / 2) * towerSupMax K)⁻¹ ≤ (1 / 11) * (2 / 3)^(K - 2)`. -/
theorem de0137_untruncated_telescoping_cancellation_guard :
    (∀ {w X : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      w ≤ X → ∀ K : ℕ, 2 ≤ K →
      towerKirchhoffScore 2 w X = towerKirchhoffScore K w X +
        ∑ k ∈ Finset.Ico 2 K, ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p)) ∧
    (∀ K : ℕ, 2 ≤ K →
      (1 : ℝ) / ((1 / 2 : ℝ) * towerSupMax K) ≤ (1 / 11 : ℝ) * (2 / 3 : ℝ) ^ (K - 2)) := by
  constructor
  · intro w X hw5 hw_odd hw_cop3 hnp hX K hK
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    clear hK
    induction m with
    | zero => simp
    | succ n ih =>
        have hstep := (single_generation_ray_renormalisation_step (by omega : 2 ≤ n + 2)
          hw5 hw_odd hw_cop3 hnp hX).1
        rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
        linarith only [ih, hstep]
  · intro K hK
    have hlow := towerSupMax_geom_lower hK
    have hhalf_lo : 11 * (3 / 2 : ℝ) ^ (K - 2) ≤ (1 / 2 : ℝ) * towerSupMax K := by linarith only [hlow]
    have hpow_pos : (0 : ℝ) < 11 * (3 / 2 : ℝ) ^ (K - 2) := by positivity
    calc (1 : ℝ) / ((1 / 2 : ℝ) * towerSupMax K)
        ≤ 1 / (11 * (3 / 2 : ℝ) ^ (K - 2)) := div_le_div_of_nonneg_left zero_le_one hpow_pos hhalf_lo
      _ = (1 / 11 : ℝ) * (2 / 3 : ℝ) ^ (K - 2) := by rw [div_pow, div_pow]; field_simp

/-! ## 4. Principal Declaration (`#390`) -/

/-- **Principal Declaration `#390` (`Track 57B`: All-Level Zero-Drift Kirchhoff Flux, Universal
`(a, a + 2 * 3^(k-1), a + 4 * 3^(k-1))` Sibling-Triple Zero-Sum, Infinite-Ray Series `G^(k) = Δv^(k+1)`,
Multi-Generation Telescoping, & `DE-0137` Guard):** -/
theorem universal_syracuse_sibling_triple_mod3pow_zero_sum_and_ray_renormalisation :
    (∀ {k x₀ X : ℕ}, 2 ≤ k → 3 ≤ x₀ → x₀ % 2 = 1 → x₀ % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j x₀ ≠ x₀) → x₀ ≤ X →
      (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ X, towerEigVec k (2 * m) / (m : ℝ) =
        towerEigVec k x₀ / (x₀ : ℝ) + ∑ n ∈ oddExitSet x₀ X, towerEigVec k n / (n : ℝ) +
          ∑ n ∈ oddInSet x₀ X, (towerOddJacSlack k n + towerOddTopTritFluc k n)) ∧
    (∀ {k p a : ℕ}, 2 ≤ k → p % 3 ≠ 0 → 1 ≤ a → (2 ^ a * p) % 3 = 1 →
      let s := 2 * 3 ^ (k - 1)
      let n₀ := (2 ^ a * p - 1) / 3
      let n₁ := (2 ^ (a + s) * p - 1) / 3
      let n₂ := (2 ^ (a + 2 * s) * p - 1) / 3
      (n₀ % 3 = 0 → n₁ % 3 = 0 ∧ n₂ % 3 = 0) ∧
      (n₀ % 3 ≠ 0 → towerTopTritFluc k n₀ + towerTopTritFluc k n₁ + towerTopTritFluc k n₂ = 0)) ∧
    (∀ {k p : ℕ}, 2 ≤ k → p % 3 ≠ 0 → 1 ≤ p →
      ∑' a : ℕ, (p : ℝ) * towerSiblingRayTerm k p a = towerTopTritFluc (k + 1) p) ∧
    (∀ {k w X : ℕ}, 2 ≤ k → 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → w ≤ X →
      towerKirchhoffScore k w X = towerKirchhoffScore (k + 1) w X +
        ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p) ∧
      (∀ p ∈ oddAllSet w X, 5 ≤ p ∧
        |towerRayCurv k X p| ≤ 2 * towerFlucBound k / (p : ℝ) ^ 2 ∧
        |towerRayTail k X p| ≤ towerFlucBound (k + 1) / (X : ℝ))) ∧
    ((∀ {w X : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
        w ≤ X → ∀ K : ℕ, 2 ≤ K →
        towerKirchhoffScore 2 w X = towerKirchhoffScore K w X +
          ∑ k ∈ Finset.Ico 2 K, ∑ p ∈ oddAllSet w X, (towerRayCurv k X p - towerRayTail k X p)) ∧
      (∀ K : ℕ, 2 ≤ K →
        (1 : ℝ) / ((1 / 2 : ℝ) * towerSupMax K) ≤ (1 / 11 : ℝ) * (2 / 3 : ℝ) ^ (K - 2))) :=
  ⟨fun hk hx0 hodd hcop hnp hX => zero_drift_eigvec_mod3pow_kirchhoff_harmonic_flux_identity hk hx0 hodd hcop hnp hX,
   fun hk hp3 ha hmod => (universal_syracuse_sibling_triple_mod3pow_zero_sum hk hp3 ha hmod).2.2,
   fun hk hp3 hp1 => (towerSiblingRayG_eq_fluc hk hp3 hp1).2.2,
   fun hk hw5 hodd hcop hnp hX => single_generation_ray_renormalisation_step hk hw5 hodd hcop hnp hX,
   de0137_untruncated_telescoping_cancellation_guard⟩

end CollatzAnalytic.UniversalSiblingTripleModThreePowZeroSumCore

-- APAF Bioinformatics | UniversalSiblingTripleModThreePowZeroSumCore.lean | Approved | 2026-12-15

