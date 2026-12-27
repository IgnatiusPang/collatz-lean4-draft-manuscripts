/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase
import CollatzAnalytic.KrasikovHalvingChainEntryBandCore
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Odometer-Shell Exclusion, `S_min` Lipschitz & Upper Local Dimension (`SB #685` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
core module completing `SB #685` with all `5` pre-flight audit fixes enforced:

1. **Exact odometer-predecessor density decomposition at level `M + 1` (Fixes 1 & 2):**
   On `coprimeModP p (1 + M + 1)` for both `statSyracuseDensity p c α (M + 1)` and
   `normalizedSyracuseDensity p c α (M + 1)`. The `⇐` direction holds unconditionally for all
   odd primes `p ≥ 3, p ∤ c`; the full `iff` holds under explicit parent positivity
   `hpos_parent : ∀ u ∈ coprimeModP p (1 + M), 0 < f u`.
2. **Non-Wieferich anti-adjacency & `c + p^2 Z` global-minimiser exclusion (Fix 3):**
   With explicit `entryBand \ deadP2Shell` non-emptiness, positivity `0 < H_{M+1}(y)`, and
   certified `p = 3` (`α = 1`: `1/4`, `α = 2`: `1/16`) and `p = 5` (`α = 1`: `1/16`) witnesses
   written via `2^d * argmin mod p^{M+2}`.
3. **Exact `S_min_X` odometer-step Lipschitz bound (`2 ≤ M`, `c = 1`, Fix 4):**
   Universal `≤`, exact equality on `deadP2Shell`, exclusion of `1 + p^2 Z` from global
   maximisers, and `entryBand` maximum bound under `orderOf (2 : ZMod p) = p - 1`.
4. **Discrete `p`-adic upper local dimension formula (Fix 5):**
   Under `orderOf (2 : ZMod (p^2)) = p * (p - 1)` (avoiding `Real.log 0 = 0`), proves
   `dMaxDensity p hp α = 1 - Real.log (feketeKrasikovFloor p α) / Real.log p` and
   `dMaxDensity p hp α = 1 ↔ feketeKrasikovFloor p α = 1`.
-/

namespace CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore
open CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

/-! ## 1. Exact Odometer-Predecessor Density Decomposition (Fixes 1 & 2) -/

/-- Generic odometer defect term `B_{M+1}(r)` associated to a parent density `f` at level `1 + M`. -/
def odometerDefectGen (p M : ℕ) (c : ℤ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
    ∑ j ∈ Finset.range (orderOf (2 : ZMod p)),
      (2 : ℝ) ^ (-(j : ℝ) * α) * dualCP p c (1 + M + 1) f (mul2PowP p (1 + M + 1) j r)

/-- Odometer defect `B_{M+1}(r)` for `statSyracuseDensity p c α (M + 1)`. -/
def odometerDefectStat (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  odometerDefectGen p M c α (statSyracuseDensity p c α M) r

/-- Odometer defect `B_{M+1}(r)` for `normalizedSyracuseDensity p c α (M + 1)`. -/
def odometerDefectNorm (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  odometerDefectGen p M c α (normalizedSyracuseDensity p c α M) r

private lemma dualCP_nonneg_loc {p B r : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hf : ∀ u ∈ coprimeModP p B, 0 ≤ f u) : 0 ≤ dualCP p c (B + 1) f r := by
  unfold dualCP; rw [show B + 1 - 1 = B by omega]
  exact Finset.sum_nonneg fun u hu => by split_ifs; exact hf u hu; exact le_rfl

private lemma dualCP_pos_of_mem_shell_loc {p M r : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hr_sh : r ∈ oddChildLevel2Shell p c (1 + M))
    (hpos : ∀ u ∈ coprimeModP p (1 + M), 0 < f u) :
    0 < dualCP p c (1 + M + 1) f r := by
  rw [← (oddChildModP_image_eq_level2_shell (p := p) (k := 1 + M) (c := c) hp hp_odd hc (by omega)).1] at hr_sh
  rcases Finset.mem_image.mp hr_sh with ⟨u₀, hu₀, heq⟩
  unfold dualCP; rw [show 1 + M + 1 - 1 = 1 + M by omega]
  exact Finset.sum_pos' (fun u hu => by split_ifs; exact (hpos u hu).le; exact le_rfl)
    ⟨u₀, hu₀, by rw [ite_eq_left heq]; exact hpos u₀ hu₀⟩

private lemma odometer_unroll_gen {p M r : ℕ} {c : ℤ} {α : ℝ} {f g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hstep : ∀ s ∈ coprimeModP p (1 + M + 1),
      g s = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p c (1 + M + 1) f s +
        (2 : ℝ) ^ (-α) * g (mul2PowP p (1 + M + 1) 1 s))
    (hr : r ∈ coprimeModP p (1 + M + 1)) (k : ℕ) :
    g r = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
        (∑ j ∈ Finset.range k, (2 : ℝ) ^ (-(j : ℝ) * α) *
          dualCP p c (1 + M + 1) f (mul2PowP p (1 + M + 1) j r)) +
      (2 : ℝ) ^ (-(k : ℝ) * α) * g (mul2PowP p (1 + M + 1) k r) := by
  induction k with
  | zero => rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]; simp
  | succ k ih =>
      have hs := hstep _ (mul2PowP_mem (j := k) hp hp_odd (by omega) hr)
      rw [← mul2PowP_succ_step] at hs
      have h2m : (2 : ℝ) ^ (-(k : ℝ) * α) * (2 : ℝ) ^ (-α) =
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [ih, hs, Finset.sum_range_succ]
      linear_combination (g (mul2PowP p (1 + M + 1) (k + 1) r)) * h2m

private lemma odometerDefectGen_nonneg {p M r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hα : 0 < α) (hf : ∀ u ∈ coprimeModP p (1 + M), 0 ≤ f u) :
    0 ≤ odometerDefectGen p M c α f r := by
  unfold odometerDefectGen
  have h1q : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := mul_nonneg (Nat.cast_nonneg _)
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)])
  exact mul_nonneg h1q (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (dualCP_nonneg_loc hf))

/-- **Exact odometer-predecessor decomposition for `statSyracuseDensity p c α (M + 1)`** (Fix 1). -/
theorem statSyracuseDensity_odometer_decomp {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hr : r ∈ coprimeModP p (1 + M + 1)) :
    statSyracuseDensity p c α (M + 1) r =
      odometerDefectStat p c α M r +
        (2 : ℝ) ^ (-((orderOf (2 : ZMod p) : ℕ) : ℝ) * α) *
          statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) r) ∧
    0 ≤ odometerDefectStat p c α M r :=
  ⟨odometer_unroll_gen hp hp_odd (fun _ hs => statSyracuseDensity_two_map_pullback hp hp_odd hα hs) hr _,
   odometerDefectGen_nonneg hα fun _ hu => statSyracuseDensity_nonneg_on hp hα hu⟩

/-- **Exact odometer-predecessor decomposition for `normalizedSyracuseDensity p c α (M + 1)`** (Fix 1). -/
theorem normalizedSyracuseDensity_odometer_decomp {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hr : r ∈ coprimeModP p (1 + M + 1)) :
    normalizedSyracuseDensity p c α (M + 1) r =
      odometerDefectNorm p c α M r +
        (2 : ℝ) ^ (-((orderOf (2 : ZMod p) : ℕ) : ℝ) * α) *
          normalizedSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) r) ∧
    0 ≤ odometerDefectNorm p c α M r :=
  ⟨odometer_unroll_gen hp hp_odd (fun _ hs => normalizedSyracuseDensity_two_map_pullback hp hp_odd hα hs) hr _,
   odometerDefectGen_nonneg hα fun _ hu => normalizedSyracuseDensity_nonneg_on hp hα hu⟩

private lemma unique_exit_step_in_range {p M r j₀ j : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hj₀ : j₀ < orderOf (2 : ZMod p)) (hj₀_mod : (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)])
    (hj : j < orderOf (2 : ZMod p))
    (hj_mod : (2 : ℤ) * (mul2PowP p (1 + M + 1) j r : ℤ) ≡ c [ZMOD (p : ℤ)]) : j = j₀ := by
  have h2j : (2 : ℤ) ^ (j + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    have hm := (mul2PowP_modEq_p (p := p) (k := 1 + M + 1) (j := j) (r := r) (by omega)).mul_left 2
    rw [show (2 : ℤ) * ((2 : ℤ) ^ j * (r : ℤ)) = (2 : ℤ) ^ (j + 1) * (r : ℤ) by rw [pow_succ']; ring] at hm
    exact hm.symm.trans hj_mod
  have hcop_c : IsCoprime (p : ℤ) c :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hc
  have hle_eq : ∀ a b, a ≤ b → b < orderOf (2 : ZMod p) →
      (2 : ℤ) ^ (a + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] →
      (2 : ℤ) ^ (b + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] → a = b := fun a b hab hb ha_m hb_m => by
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    have hmul : (2 : ℤ) ^ (b - a) * ((2 : ℤ) ^ (a + 1) * (r : ℤ)) ≡ c [ZMOD (p : ℤ)] := by
      rwa [← mul_assoc, ← pow_add, show b - a + (a + 1) = b + 1 by omega]
    rcases Int.modEq_iff_dvd.mp ((ha_m.symm.mul_left ((2 : ℤ) ^ (b - a))).trans hmul).symm with ⟨q, hq⟩
    have hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ (b - a) - 1) :=
      hcop_c.dvd_of_dvd_mul_left ⟨q, by linarith⟩
    rcases hdvd with ⟨t, ht⟩
    have := orderOf_le_of_two_pow_modEq_one (by omega : 0 < b - a) (Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩)
    omega
  rcases le_total j j₀ with h | h
  · exact hle_eq j j₀ h hj₀ h2j hj₀_mod
  · exact (hle_eq j₀ j h hj hj₀_mod h2j).symm

/-- Generic `odometerDefectGen` reduction to the unique exit step `j₀ < orderOf (2 : ZMod p)`. -/
lemma odometerDefectGen_eq_single_step {p M r j₀ : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hj₀ : j₀ < orderOf (2 : ZMod p))
    (hj₀_mod : (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)]) :
    odometerDefectGen p M c α f r =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(j₀ : ℝ) * α) *
        dualCP p c (1 + M + 1) f (mul2PowP p (1 + M + 1) j₀ r) := by
  unfold odometerDefectGen
  rw [Finset.sum_eq_single j₀]
  · ring
  · intro j hj hne
    have hoff := not_mem_shell_of_not_two_mul_modEq (k := 1 + M) (r := mul2PowP p (1 + M + 1) j r)
      hp hp_odd hc (by omega) fun hm =>
      hne (unique_exit_step_in_range (M := M) hp hc hj₀ hj₀_mod (Finset.mem_range.mp hj) hm)
    rw [dualCP_eq_zero_of_not_mem_shell hp hp_odd hc (B := 1 + M) (by omega) hoff, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr hj₀)).elim

private lemma two_mul_j0_modEq_p_sq {p M r j₀ : ℕ} :
    (2 : ℤ) * (mul2PowP p (1 + M + 1) j₀ r : ℤ) ≡ (2 : ℤ) ^ (j₀ + 1) * (r : ℤ)
      [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  have h1 := (mul2PowP_modEq_p_sq (p := p) (k := 1 + M + 1) (j := j₀) (r := r) (by omega)).mul_left 2
  rwa [show (2 : ℤ) * ((2 : ℤ) ^ j₀ * (r : ℤ)) = (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) by
    rw [pow_succ']; ring] at h1

/-- **Unconditional `⇐` direction (Fix 2):** holds for ALL odd primes `p ≥ 3, p ∤ c`. -/
theorem odometerDefectGen_eq_zero_of_modEq_p_sq {p M r j₀ : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hr : r ∈ coprimeModP p (1 + M + 1)) (hj₀ : j₀ < orderOf (2 : ZMod p))
    (hj₀_sq : (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    odometerDefectGen p M c α f r = 0 := by
  rw [odometerDefectGen_eq_single_step hp hp_odd hc hj₀
    (hj₀_sq.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)))]
  have hoff : mul2PowP p (1 + M + 1) j₀ r ∉ oddChildLevel2Shell p c (1 + M) := fun hmem =>
    ((two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd (mul2PowP_mem hp hp_odd (by omega) hr)).mp hmem).2
      (two_mul_j0_modEq_p_sq.trans hj₀_sq)
  rw [dualCP_eq_zero_of_not_mem_shell hp hp_odd hc (B := 1 + M) (by omega) hoff, mul_zero]

/-- **Sharp `iff` characterisation of vanishing odometer defect (Fix 2):** requires parent positivity. -/
theorem odometerDefectGen_eq_zero_iff_modEq_p_sq {p M r j₀ : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) (hj₀ : j₀ < orderOf (2 : ZMod p))
    (hj₀_p : (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)])
    (hpos_parent : ∀ u ∈ coprimeModP p (1 + M), 0 < f u) :
    odometerDefectGen p M c α f r = 0 ↔
      (2 : ℤ) ^ (j₀ + 1) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  refine ⟨fun hz => ?_, odometerDefectGen_eq_zero_of_modEq_p_sq hp hp_odd hc hr hj₀⟩
  rw [odometerDefectGen_eq_single_step hp hp_odd hc hj₀ hj₀_p] at hz
  have hc_pos : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-(j₀ : ℝ) * α) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hp.pos)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hd0 := (mul_eq_zero.mp hz).resolve_left hc_pos.ne'
  by_contra hnot2
  have h2m := two_mul_j0_modEq_p_sq (p := p) (M := M) (r := r) (j₀ := j₀)
  have hsh : mul2PowP p (1 + M + 1) j₀ r ∈ oddChildLevel2Shell p c (1 + M) :=
    (two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd (mul2PowP_mem hp hp_odd (by omega) hr)).mpr
      ⟨(h2m.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))).trans hj₀_p,
       fun h => hnot2 (h2m.symm.trans h)⟩
  linarith [dualCP_pos_of_mem_shell_loc hp hp_odd hc hsh hpos_parent]

/-- On `entryBand`, `H_{M+1}(r) ≥ 2^{-d α} H_{M+1}(mul2PowP d r)` universally, with exact equality
on `deadP2Shell` (and `iff` under `hpos_parent`). -/
theorem entryBand_odometer_ge_and_eq_iff {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ entryBand p c (1 + M + 1)) :
    let d := orderOf (2 : ZMod p)
    (2 : ℝ) ^ (-(d : ℝ) * α) *
        statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) d r) ≤
      statSyracuseDensity p c α (M + 1) r ∧
    (r ∈ deadP2Shell p c (1 + M + 1) →
      statSyracuseDensity p c α (M + 1) r =
        (2 : ℝ) ^ (-(d : ℝ) * α) *
          statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) d r)) ∧
    ((∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M u) →
      (statSyracuseDensity p c α (M + 1) r =
        (2 : ℝ) ^ (-(d : ℝ) * α) *
          statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) d r) ↔
        r ∈ deadP2Shell p c (1 + M + 1))) := by
  intro d
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hr_mem : r ∈ coprimeModP p (1 + M + 1) := (Finset.mem_filter.mp hr).1
  obtain ⟨hdecomp, hnn⟩ := statSyracuseDensity_odometer_decomp hp hp_odd hα hr_mem
  have hj₀_p : (2 : ℤ) ^ ((d - 1) + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    rw [show d - 1 + 1 = d by omega]
    have h1 : (2 : ℤ) ^ d * (r : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
      simpa using (two_pow_orderOf_modEq_one (p := p)).mul_right (r : ℤ)
    exact h1.trans (Finset.mem_filter.mp hr).2
  have heq_def : statSyracuseDensity p c α (M + 1) r =
      (2 : ℝ) ^ (-(d : ℝ) * α) * statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) d r) ↔
      odometerDefectStat p c α M r = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨by linarith, ?_, ?_⟩
  · intro hdead
    rw [heq_def]
    have hsq : (2 : ℤ) ^ ((d - 1) + 1) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      rw [show d - 1 + 1 = d by omega]; exact (mem_deadP2Shell_iff.mp hdead).2
    exact odometerDefectGen_eq_zero_of_modEq_p_sq hp hp_odd hc hr_mem (by omega) hsq
  · intro hpos
    rw [heq_def, mem_deadP2Shell_iff, and_iff_right hr]
    have hiff := odometerDefectGen_eq_zero_iff_modEq_p_sq (f := statSyracuseDensity p c α M)
      hp hp_odd hc hα hr_mem (by omega : d - 1 < orderOf (2 : ZMod p)) hj₀_p hpos
    rwa [show d - 1 + 1 = orderOf (2 : ZMod p) by omega] at hiff

/-! ## 2. Non-Wieferich `c + p^2 Z` Minimiser Exclusion & Certified Witnesses (Fix 3) -/

private lemma div2PowP_d_mem_deadP2Shell {p M y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hy : y ∈ coprimeModP p M) (hy_sq : (y : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    div2PowP p M (orderOf (2 : ZMod p)) y ∈ deadP2Shell p c M := by
  set d := orderOf (2 : ZMod p)
  set x := div2PowP p M d y
  have hmx : mul2PowP p M d x = y := mul2PowP_div2PowP hp hp_odd hy
  have h2dx_sq : (2 : ℤ) ^ d * (x : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    have hm := mul2PowP_modEq_p_sq (p := p) (k := M) (j := d) (r := x) hM
    rw [hmx] at hm; exact hm.symm.trans hy_sq
  have hx_p : (x : ℤ) ≡ c [ZMOD (p : ℤ)] :=
    (by simpa using (two_pow_orderOf_modEq_one (p := p)).mul_right (x : ℤ) :
      (2 : ℤ) ^ d * (x : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)]).symm.trans
      (h2dx_sq.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)))
  exact mem_deadP2Shell_iff.mpr ⟨Finset.mem_filter.mpr ⟨div2PowP_mem hp hp_odd (by omega) hy, hx_p⟩, h2dx_sq⟩

/-- **Global-minimiser exclusion of `c + p^2 Z` (Fix 3):** requires `0 < H_{M+1}(y)`. -/
theorem modEq_p_sq_not_global_min_stat {p M y : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hy : y ∈ coprimeModP p (1 + M + 1)) (hy_sq : (y : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)])
    (hpos_y : 0 < statSyracuseDensity p c α (M + 1) y) :
    let d := orderOf (2 : ZMod p)
    let x := div2PowP p (1 + M + 1) d y
    x ∈ deadP2Shell p c (1 + M + 1) ∧
    statSyracuseDensity p c α (M + 1) x =
      (2 : ℝ) ^ (-(d : ℝ) * α) * statSyracuseDensity p c α (M + 1) y ∧
    statSyracuseDensity p c α (M + 1) x < statSyracuseDensity p c α (M + 1) y := by
  intro d x
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hx_dead := div2PowP_d_mem_deadP2Shell hp hp_odd (by omega) hy hy_sq
  have heq := (entryBand_odometer_ge_and_eq_iff hp hp_odd hc hα
    (deadP2Shell_subset_entryBand _ _ _ hx_dead)).2.1 hx_dead
  rw [mul2PowP_div2PowP hp hp_odd hy] at heq
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hlt1 : (2 : ℝ) ^ (-(d : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  exact ⟨hx_dead, heq, by rw [heq]; nlinarith⟩

/-- **Lower-bound transfer onto `entryBand \ deadP2Shell` (Fix 3).** -/
theorem entryBand_inf'_ge_rpow_sdiff_deadP2Shell {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)])) :
    let d := orderOf (2 : ZMod p)
    let f := statSyracuseDensity p c α (M + 1)
    (2 : ℝ) ^ (-(d : ℝ) * α) *
        (entryBand p c (1 + M + 1) \ deadP2Shell p c (1 + M + 1)).inf'
          (entryBand_sdiff_deadP2Shell_nonempty hp hp_odd hc) f ≤
      (entryBand p c (1 + M + 1)).inf' (entryBand_nonempty hp hc (by omega)) f := by
  intro d f
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hne_sd := entryBand_sdiff_deadP2Shell_nonempty (M := M) hp hp_odd hc
  refine Finset.le_inf' _ _ fun r hr => ?_
  by_cases hdead : r ∈ deadP2Shell p c (1 + M + 1)
  · have heq := (entryBand_odometer_ge_and_eq_iff hp hp_odd hc hα hr).2.1 hdead
    change f r = (2 : ℝ) ^ (-(d : ℝ) * α) * f (mul2PowP p (1 + M + 1) d r) at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le f (deadP2Shell_anti_adjacent hp hp_odd hc hnw hdead))
      (Real.rpow_nonneg (by norm_num) _)
  · have hle1 : (2 : ℝ) ^ (-(d : ℝ) * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    have hinf_nn : 0 ≤ (entryBand p c (1 + M + 1) \ deadP2Shell p c (1 + M + 1)).inf' hne_sd f :=
      (Finset.le_inf'_iff _ _).mpr fun _ hs =>
        statSyracuseDensity_nonneg_on hp hα (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1
    exact (mul_le_of_le_one_left hinf_nn hle1).trans (Finset.inf'_le f (Finset.mem_sdiff.mpr ⟨hr, hdead⟩))

/-- **Certified `p = 3` (`α = 1`: `1/4`, `α = 2`: `1/16`) and `p = 5` (`α = 1`: `1/16`) witnesses**
written via `2^d * argmin mod p^{M+2}` (Fix 3). -/
theorem p3_p5_deadP2Shell_exact_ratio_witnesses (M : ℕ) :
    (7 ∈ deadP2Shell 3 1 (1 + M + 1) ∧
      statSyracuseDensity 3 1 1 (M + 1) 7 =
        (1 / 4 : ℝ) * statSyracuseDensity 3 1 1 (M + 1) (mul2PowP 3 (1 + M + 1) 2 7)) ∧
    (statSyracuseDensity 3 1 2 (M + 1) 7 =
        (1 / 16 : ℝ) * statSyracuseDensity 3 1 2 (M + 1) (mul2PowP 3 (1 + M + 1) 2 7)) ∧
    (11 ∈ deadP2Shell 5 1 (1 + M + 1) ∧
      statSyracuseDensity 5 1 1 (M + 1) 11 =
        (1 / 16 : ℝ) * statSyracuseDensity 5 1 1 (M + 1) (mul2PowP 5 (1 + M + 1) 4 11)) ∧
    (statSyracuseDensity 3 1 1 1 7 / statSyracuseDensity 3 1 1 1 (mul2PowP 3 2 2 7) = (1 / 4 : ℝ) ∧
      (coprimeModP 3 2).inf' (coprimeModP_nonempty (by decide) (by decide))
        (statSyracuseDensity 3 1 1 1) = statSyracuseDensity 3 1 1 1 7) := by
  have h7_dead : 7 ∈ deadP2Shell 3 1 (1 + M + 1) := mem_deadP2Shell_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ 1 + M + 1); norm_num at this; omega, by decide⟩,
      by norm_num [Int.ModEq]⟩, by rw [orderOf_two_mod_three]; norm_num [Int.ModEq]⟩
  have h11_dead : 11 ∈ deadP2Shell 5 1 (1 + M + 1) := mem_deadP2Shell_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨by
      have := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ 1 + M + 1); norm_num at this; omega, by decide⟩,
      by norm_num [Int.ModEq]⟩, by rw [orderOf_two_mod_five]; norm_num [Int.ModEq]⟩
  have h3_a1 := (entryBand_odometer_ge_and_eq_iff (M := M) (c := 1) (α := 1)
    (by decide) (by decide) (by decide) one_pos (deadP2Shell_subset_entryBand _ _ _ h7_dead)).2.1 h7_dead
  have h3_a2 := (entryBand_odometer_ge_and_eq_iff (M := M) (c := 1) (α := 2)
    (by decide) (by decide) (by decide) (by norm_num) (deadP2Shell_subset_entryBand _ _ _ h7_dead)).2.1 h7_dead
  have h5_a1 := (entryBand_odometer_ge_and_eq_iff (M := M) (c := 1) (α := 1)
    (by decide) (by decide) (by decide) one_pos (deadP2Shell_subset_entryBand _ _ _ h11_dead)).2.1 h11_dead
  rw [orderOf_two_mod_three, show (2 : ℝ) ^ (-((2 : ℕ) : ℝ) * (1 : ℝ)) = 1 / 4 by norm_num] at h3_a1
  rw [orderOf_two_mod_three, show (2 : ℝ) ^ (-((2 : ℕ) : ℝ) * (2 : ℝ)) = 1 / 16 by norm_num] at h3_a2
  rw [orderOf_two_mod_five, show (2 : ℝ) ^ (-((4 : ℕ) : ℝ) * (1 : ℝ)) = 1 / 16 by norm_num] at h5_a1
  have hw := p3_alpha1_m0_entryBand_exact_witness
  have hm0_val : statSyracuseDensity 3 1 1 1 7 = 4 / 21 := hw.2.2.2.2.2
  have h7_m0 : 7 ∈ deadP2Shell 3 1 2 :=
    mem_deadP2Shell_iff.mpr ⟨hw.2.2.2.2.1, by rw [orderOf_two_mod_three]; norm_num [Int.ModEq]⟩
  have h1_eq := (entryBand_odometer_ge_and_eq_iff (M := 0) (c := 1) (α := 1)
    (by decide) (by decide) (by decide) one_pos hw.2.2.2.2.1).2.1 h7_m0
  rw [orderOf_two_mod_three, show (2 : ℝ) ^ (-((2 : ℕ) : ℝ) * (1 : ℝ)) = 1 / 4 by norm_num, hm0_val] at h1_eq
  exact ⟨⟨h7_dead, h3_a1⟩, h3_a2, ⟨h11_dead, h5_a1⟩,
    by rw [hm0_val, show statSyracuseDensity 3 1 1 1 (mul2PowP 3 2 2 7) = 16 / 21 by linarith]; norm_num,
    by rw [hw.1, hm0_val]⟩

/-! ## 3. Exact `S_min_X` Odometer-Step Lipschitz Bound (Fix 4) -/

private lemma xSlice_step_div2PowP {p M k S x : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hx : x ∈ xSlice p M S) :
    div2PowP p M k x ∈ xSlice p M (S + k) := by
  induction k with
  | zero => rwa [div2PowP_zero hp (xSlice_subset_coprimeModP hp hp_odd hM hx), add_zero]
  | succ k ih =>
      rw [div2PowP_succ_step, show S + (k + 1) = (S + k) + 1 by omega]
      exact xSlice_step_div2 hM ih

/-- Universal `S_min_X` odometer-step Lipschitz upper inequality (`1 ≤ M`). -/
theorem sMinX_odometer_lipschitz_le {p M r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hr : r ∈ coprimeModP p M)
    (hreach_r : ∃ S, r ∈ xSlice p M S)
    (hreach_d : ∃ S, mul2PowP p M (orderOf (2 : ZMod p)) r ∈ xSlice p M S) :
    sMinX p M r hreach_r ≤
      sMinX p M (mul2PowP p M (orderOf (2 : ZMod p)) r) hreach_d + orderOf (2 : ZMod p) := by
  refine sMinX_min hreach_r ?_
  have hmem := xSlice_step_div2PowP (k := orderOf (2 : ZMod p)) hp hp_odd hM (sMinX_spec hreach_d)
  rwa [div2PowP_mul2PowP hp hp_odd hr] at hmem

private lemma entryBand_prefix_off_shell {p M r k : ℕ}
    (hM : 1 ≤ M)
    (hr_entry : r ∈ entryBand p 1 M) (hk : k < orderOf (2 : ZMod p) - 1) :
    ¬ ((2 : ℤ) * (mul2PowP p M k r : ℤ) ≡ 1 [ZMOD (p : ℤ)]) := fun h2 => by
  have hm := (mul2PowP_modEq_p (p := p) (k := M) (j := k) (r := r) hM).mul_left 2
  rw [show (2 : ℤ) * ((2 : ℤ) ^ k * (r : ℤ)) = (2 : ℤ) ^ (k + 1) * (r : ℤ) by rw [pow_succ']; ring] at hm
  have hc1 : (2 : ℤ) ^ (k + 1) ≡ 1 [ZMOD (p : ℤ)] := by
    simpa using (((Finset.mem_filter.mp hr_entry).2).symm.mul_left ((2 : ℤ) ^ (k + 1))).trans (hm.symm.trans h2)
  have := orderOf_le_of_two_pow_modEq_one (by omega : 0 < k + 1) hc1; omega

/-- **Exact `S_min_X` equality on `deadP2Shell p 1 M` for `2 ≤ M` (Fix 4).** -/
theorem sMinX_odometer_eq_of_mem_deadP2Shell {p M r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hr_dead : r ∈ deadP2Shell p 1 M)
    (hreach_r : ∃ S, r ∈ xSlice p M S)
    (hreach_d : ∃ S, mul2PowP p M (orderOf (2 : ZMod p)) r ∈ xSlice p M S) :
    sMinX p M r hreach_r =
      sMinX p M (mul2PowP p M (orderOf (2 : ZMod p)) r) hreach_d + orderOf (2 : ZMod p) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  rcases mem_deadP2Shell_iff.mp hr_dead with ⟨hr_entry, hr_sq⟩
  have hr_mem : r ∈ coprimeModP p M := (Finset.mem_filter.mp hr_entry).1
  have hle := sMinX_odometer_lipschitz_le hp hp_odd (by omega) hr_mem hreach_r hreach_d
  have hwalk : ∀ T, d ≤ T → r ∈ xSlice p M T →
      mul2PowP p M (d - 1) r ∈ xSlice p M (T - (d - 1)) := fun T hTd hT => by
    have hstep : ∀ k : ℕ, k ≤ d - 1 → mul2PowP p M k r ∈ xSlice p M (T - k) := fun k hk => by
      induction k with
      | zero => rwa [mul2PowP_zero (coprimeModP_mem_iff.mp hr_mem).1, Nat.sub_zero]
      | succ k ih =>
          have ih_k := ih (by omega)
          rw [show T - k = (T - (k + 1)) + 1 by omega] at ih_k
          have hnext := (mem_xSlice_succ_iff_mul2 hp hp_odd (by omega)
            (mul2PowP_mem hp hp_odd (by omega) hr_mem)
            (entryBand_prefix_off_shell (by omega) hr_entry (by omega))).mp ih_k
          rwa [← mul2PowP_succ_step] at hnext
    exact hstep (d - 1) le_rfl
  have hge_d : d ≤ sMinX p M r hreach_r := by
    by_contra hlt
    have hstep : ∀ k : ℕ, k ≤ sMinX p M r hreach_r →
        mul2PowP p M k r ∈ xSlice p M (sMinX p M r hreach_r - k) := fun k hk => by
      induction k with
      | zero =>
          rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr_mem).1, Nat.sub_zero]
          exact sMinX_spec hreach_r
      | succ k ih =>
          have ih_k := ih (by omega)
          rw [show sMinX p M r hreach_r - k = (sMinX p M r hreach_r - (k + 1)) + 1 by omega] at ih_k
          have hnext := (mem_xSlice_succ_iff_mul2 hp hp_odd (by omega)
            (mul2PowP_mem hp hp_odd (by omega) hr_mem)
            (entryBand_prefix_off_shell (by omega) hr_entry (by omega))).mp ih_k
          rwa [← mul2PowP_succ_step] at hnext
    have hz := hstep (sMinX p M r hreach_r) le_rfl
    rw [Nat.sub_self] at hz; exact not_mem_xSlice_zero (by omega) hz
  set y := mul2PowP p M (d - 1) r
  have hy_in := hwalk (sMinX p M r hreach_r) hge_d (sMinX_spec hreach_r)
  rw [show sMinX p M r hreach_r - (d - 1) = (sMinX p M r hreach_r - d) + 1 by omega] at hy_in
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rcases Finset.mem_image.mp hy_in with ⟨v, hv, hvy⟩
  rcases mem_posComp_iff.mp hv with ⟨hv1, hvs⟩
  have hne1 : v (Fin.last m) ≠ 1 := fun hlast1 => by
    have hrew : v = Fin.snoc (Fin.init v) 1 := by simpa [hlast1] using (Fin.snoc_init_self v).symm
    have harg := one_add_mul_compToX_mem hp hp_odd (Fin.init v)
    have h2y_p2 : (2 : ℤ) * (y : ℤ) ≡ 1 + (p : ℤ) * (compToX p m (Fin.init v) : ℤ)
        [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      have hm := (div2PowP_modEq_mul_two_pow hp hp_odd (j := 1) harg).of_dvd
        (by exact_mod_cast Nat.pow_dvd_pow p hM : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ))
      rw [pow_one] at hm; rw [← hvy, hrew]; simpa [compToX] using hm
    have hy_sq : (2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      have h1 := (mul2PowP_modEq_p_sq (p := p) (k := m + 1) (j := d - 1) (r := r) hM).mul_left 2
      rw [show (2 : ℤ) * ((2 : ℤ) ^ (d - 1) * (r : ℤ)) = (2 : ℤ) ^ d * (r : ℤ) by
        rw [← mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]] at h1
      exact h1.trans hr_sq
    rcases Int.modEq_iff_dvd.mp (h2y_p2.symm.trans hy_sq) with ⟨q, hq⟩
    have hd_p : (p : ℤ) ∣ (compToX p m (Fin.init v) : ℤ) :=
      ⟨-q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    exact (coprimeModP_mem_iff.mp (compToX_mem_coprimeModP hp hp_odd (by omega : 1 ≤ m) (Fin.init v))).2
      (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd_p))
  have hv_ge2 : 2 ≤ v (Fin.last m) := by have := hv1 (Fin.last m); omega
  let v' : Fin (m + 1) → ℕ := Fin.snoc (Fin.init v) (v (Fin.last m) - 1)
  have hdrop : mul2PowP p (m + 1) d r ∈ xSlice p (m + 1) (sMinX p (m + 1) r hreach_r - d) := by
    refine Finset.mem_image.mpr ⟨v', mem_posComp_iff.mpr ⟨fun i => by
      cases i using Fin.lastCases with
      | last => simp [v']; omega
      | cast j => simpa [v', Fin.init] using hv1 j.castSucc, by
        rw [Fin.sum_univ_castSucc] at hvs ⊢
        simp only [v', Fin.snoc_last, Fin.snoc_castSucc, Fin.init]
        have hs' : (∑ i : Fin m, v i.castSucc) + v (Fin.last m) =
            sMinX p (m + 1) r hreach_r - d + 1 := hvs
        omega⟩, ?_⟩
    have hadd := compToX_snoc_add_one (p := p) (Fin.init v) (v (Fin.last m) - 1)
    rw [show v (Fin.last m) - 1 + 1 = v (Fin.last m) by omega, Fin.snoc_init_self, hvy] at hadd
    have hmul := congrArg (mul2PowP p (m + 1) 1) hadd
    rw [mul2PowP_div2PowP hp hp_odd (compToX_mem_coprimeModP hp hp_odd (by omega) v')] at hmul
    rw [← hmul]; unfold y; rw [← mul2PowP_succ_step, show d - 1 + 1 = d by omega]
  have hge_smin : sMinX p (m + 1) (mul2PowP p (m + 1) d r) hreach_d ≤
      sMinX p (m + 1) r hreach_r - d := sMinX_min hreach_d hdrop
  have hge_d' : d ≤ sMinX p (m + 1) r hreach_r := hge_d
  change sMinX p (m + 1) r hreach_r = sMinX p (m + 1) (mul2PowP p (m + 1) d r) hreach_d + d
  change sMinX p (m + 1) r hreach_r ≤ sMinX p (m + 1) (mul2PowP p (m + 1) d r) hreach_d + d at hle
  omega

/-- **Exclusion of `1 + p^2 Z` from global maximisers of `S_min_X` (`2 ≤ M`, Fix 4).** -/
theorem sMinX_max_not_mem_one_mod_p_sq {p M y : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hy : y ∈ coprimeModP p M) (hy_sq : (y : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) :
    ∃ (x : ℕ) (hx : x ∈ deadP2Shell p 1 M),
      sMinX p M y (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) y hy) <
      sMinX p M x (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) x
        (Finset.mem_filter.mp (deadP2Shell_subset_entryBand _ _ _ hx)).1) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hx_dead := div2PowP_d_mem_deadP2Shell hp hp_odd hM hy hy_sq
  refine ⟨div2PowP p M d y, hx_dead, ?_⟩
  have hmx : mul2PowP p M d (div2PowP p M d y) = y := mul2PowP_div2PowP hp hp_odd hy
  have hreach_d : ∃ S, mul2PowP p M d (div2PowP p M d y) ∈ xSlice p M S := by
    rw [hmx]; exact exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) y hy
  have heq := sMinX_odometer_eq_of_mem_deadP2Shell hp hp_odd hM hx_dead
    (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) _
      (Finset.mem_filter.mp (deadP2Shell_subset_entryBand _ _ _ hx_dead)).1) hreach_d
  have hrew : sMinX p M (mul2PowP p M d (div2PowP p M d y)) hreach_d =
      sMinX p M y (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) y hy) := by
    have : ∀ (a b : ℕ) (ha : ∃ S, a ∈ xSlice p M S) (hb : ∃ S, b ∈ xSlice p M S),
        a = b → sMinX p M a ha = sMinX p M b hb := fun _ _ _ _ hab => by subst hab; rfl
    exact this _ _ _ _ hmx
  rw [hrew] at heq
  rw [heq]; omega

/-- **`entryBand` `S_min_X` maximum bound (`2 ≤ M`, Fix 4).** -/
theorem sMinX_entryBand_max_le_sdiff_deadP2Shell_add_d {p M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)])) :
    let f : ℕ → ℕ := fun x =>
      if hx : x ∈ coprimeModP p M then
        sMinX p M x (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) x hx)
      else 0
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
    have hne_e : (entryBand p 1 M).Nonempty := entryBand_nonempty hp hc1 (by omega)
    have hne_sd : (entryBand p 1 M \ deadP2Shell p 1 M).Nonempty := by
      obtain ⟨m, rfl⟩ : ∃ m, M = 1 + m + 1 := ⟨M - 2, by omega⟩
      exact entryBand_sdiff_deadP2Shell_nonempty hp hp_odd hc1
    (entryBand p 1 M).sup' hne_e f ≤
      (entryBand p 1 M \ deadP2Shell p 1 M).sup' hne_sd f + orderOf (2 : ZMod p) := by
  intro f hc1 hne_e hne_sd
  refine Finset.sup'_le hne_e f fun r hr => ?_
  have hr_mem : r ∈ coprimeModP p M := (Finset.mem_filter.mp hr).1
  by_cases hdead : r ∈ deadP2Shell p 1 M
  · obtain ⟨m, rfl⟩ : ∃ m, M = 1 + m + 1 := ⟨M - 2, by omega⟩
    have hadj := deadP2Shell_anti_adjacent hp hp_odd hc1 hnw hdead
    have hadj_mem : mul2PowP p (1 + m + 1) (orderOf (2 : ZMod p)) r ∈ coprimeModP p (1 + m + 1) :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hadj).1).1
    have hlip := sMinX_odometer_lipschitz_le hp hp_odd (by omega) hr_mem
      (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) r hr_mem)
      (exists_xSlice_of_nonWieferich_primRoot hp hp_odd hprim hnw (by omega) _ hadj_mem)
    have hsup := Finset.le_sup' f hadj
    change f r ≤ _ + _
    simp only [f, dite_eq_left hr_mem, dite_eq_left hadj_mem] at hsup ⊢; omega
  · exact (Finset.le_sup' f (Finset.mem_sdiff.mpr ⟨hr, hdead⟩)).trans (Nat.le_add_right _ _)

/-! ## 4. Discrete `p`-Adic Upper Local Dimension Formula (Fix 5) -/

/-- Level-`M` discrete `p`-adic local dimension `max_r (1 - log h_M(r) / ((M + 1) log p))`. -/
def localDimLevel (p : ℕ) (hp : p.Prime) (α : ℝ) (M : ℕ) : ℝ :=
  (coprimeModP p (1 + M)).sup' (coprimeModP_nonempty hp (by omega))
    (fun r => 1 - Real.log (normalizedSyracuseDensity p 1 α M r) /
      (((M + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))

/-- Discrete `p`-adic upper local dimension `d_max(p, α) := limsup_{M → ∞} localDimLevel p hp α M`. -/
def dMaxDensity (p : ℕ) (hp : p.Prime) (α : ℝ) : ℝ :=
  Filter.limsup (localDimLevel p hp α) atTop

private lemma norm_pos_of_orderOf_eq {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hlam : 0 < kirchhoffLamP p α :=
    div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα))
  intro M; induction M with
  | zero => intro _ _; unfold normalizedSyracuseDensity; simp [klLiftIter]
  | succ M ih =>
      intro r hr
      have hord_k := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord (2 + M) (by omega)
      have hrec : normalizedSyracuseDensity p 1 α (M + 1) r =
          ∑ v ∈ coprimeModP p (1 + M),
            (klMatrixCoeff p 1 (2 + M) α r v / kirchhoffLamP p α) *
              normalizedSyracuseDensity p 1 α M v := by
        unfold normalizedSyracuseDensity
        have heq : klLiftIter p 1 α 1 (fun _ => 1) (M + 1) r =
            ∑ v ∈ coprimeModP p (1 + M),
              klMatrixCoeff p 1 (2 + M) α r v * klLiftIter p 1 α 1 (fun _ => 1) M v := by
          change klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r = _
          rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 = 2 + M by omega,
              show 2 + M - 1 = 1 + M by omega]
        rw [heq, Finset.sum_div, pow_succ]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrec]
      exact Finset.sum_pos (fun v hv => mul_pos
        (div_pos (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1 (by omega) hα hord_k
          (by rwa [show 2 + M = 1 + (M + 1) by omega]) (by rwa [show 2 + M - 1 = 1 + M by omega])) hlam)
        (ih v hv)) (coprimeModP_nonempty hp (by omega))

/-- **Exact `p`-adic upper local dimension limit & `limsup` formula (Fix 5):**
Requires `orderOf (2 : ZMod (p^2)) = p * (p - 1)` (preventing `Real.log 0 = 0`). -/
theorem dMaxDensity_eq_and_one_iff {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    Tendsto (localDimLevel p hp α) atTop
      (nhds (1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ))) ∧
    dMaxDensity p hp α = 1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ) ∧
    (dMaxDensity p hp α = 1 ↔ feketeKrasikovFloor p α = 1) := by
  have hρ_pos : 0 < feketeKrasikovFloor p α :=
    (feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hp_odd hα).mpr hord
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmin_pos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M := fun M _ => by
    rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff]
    exact norm_pos_of_orderOf_eq hp hp_odd hα hord M
  have hrat : Tendsto (fun M : ℕ => (M : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun M : ℕ => (1 : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h1
    exact h1.congr fun M => by
      have hne : ((M : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]; ring
  have hlog_t := (Real.continuousAt_log hρ_pos.ne').tendsto.comp
    (fekete_supermult_tendsto_iSup hp hp_odd hα hmin_pos).2.2
  have htend_rhs : Tendsto (fun M : ℕ =>
      1 - ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) *
        (Real.log ((minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ))) / Real.log (p : ℝ)))
      atTop (nhds (1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ))) := by
    simpa only [Function.comp_def, one_mul] using
      tendsto_const_nhds.sub (hrat.mul (hlog_t.div_const (Real.log (p : ℝ))))
  have htend : Tendsto (localDimLevel p hp α) atTop
      (nhds (1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ))) := by
    refine htend_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hden_pos : 0 < ((M + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := mul_pos (by positivity) hlogp_pos
    have hsup_eq : localDimLevel p hp α M =
        1 - Real.log (minSyracuseDensity p 1 α M) / (((M + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      unfold localDimLevel; apply le_antisymm
      · refine Finset.sup'_le _ _ fun r hr => ?_
        linarith [div_le_div_of_nonneg_right (Real.log_le_log (hmin_pos M hM) (minSyracuseDensity_le hp hr)) hden_pos.le]
      · obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_inf'
          (coprimeModP_nonempty hp (show 1 ≤ 1 + M by omega))
          (normalizedSyracuseDensity p 1 α M)
        rw [minSyracuseDensity_eq_inf' hp, hr₀_eq]
        exact Finset.le_sup' (f := fun r => 1 - Real.log (normalizedSyracuseDensity p 1 α M r) /
          (((M + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) hr₀
    rw [hsup_eq, Real.log_rpow (hmin_pos M hM)]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hM_ne, hlogp_pos.ne']
  have hlim_eq : dMaxDensity p hp α = 1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ) :=
    htend.limsup_eq
  refine ⟨htend, hlim_eq, ?_⟩
  rw [hlim_eq]
  refine ⟨fun h => ?_, fun h1 => by rw [h1, Real.log_one, zero_div, sub_zero]⟩
  have h0 : Real.log (feketeKrasikovFloor p α) = 0 :=
    (div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right hlogp_pos.ne'
  simpa [Real.exp_log hρ_pos, Real.exp_zero] using congrArg Real.exp h0

/-! ## 5. Principal Declaration (`SB #685`) -/

/-- **Principal Declaration (`SB #685`: `krasikov_odometer_shell_and_hensel_overlap_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating all 5 pre-flight-audited components of `SB #685`. -/
theorem krasikov_odometer_shell_and_hensel_overlap_core :
    (∀ {p M : ℕ}, p.Prime → p % 2 = 1 → ∀ (v : Fin M → ℕ),
      (2 : ℤ) ^ (∑ i : Fin M, v i) * (compToX p M v : ℤ) ≡
        (henselSliceSum p M (compToA M v) : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)]) ∧
    (∀ {p M : ℕ} (a : Fin M → ℕ) (j : Fin M),
      henselSliceSum p M (shiftCoord a j (orderOf (2 : ZMod p))) =
        henselSliceSum p M a + henselGamma1 p * 2 ^ (a j) * p ^ (j.val + 1)) ∧
    (∀ {p M : ℕ} (hp : p.Prime), p % 2 = 1 → ∀ (hM : 2 ≤ M),
      ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) →
      ∀ (a a' : Fin M → ℕ),
        (∀ j : Fin M, j.val + 2 < M → a j = a' j) →
        a ⟨M - 1, by omega⟩ = a' ⟨M - 1, by omega⟩ →
        0 < Int.natAbs ((a ⟨M - 2, by omega⟩ : ℤ) - (a' ⟨M - 2, by omega⟩ : ℤ)) →
        Int.natAbs ((a ⟨M - 2, by omega⟩ : ℤ) - (a' ⟨M - 2, by omega⟩ : ℤ)) <
          p * orderOf (2 : ZMod p) →
        ¬ ((henselSliceSum p M a : ℤ) ≡ (henselSliceSum p M a' : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)])) ∧
    (∀ {p M r : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → 0 < α →
      r ∈ coprimeModP p (1 + M + 1) →
      statSyracuseDensity p c α (M + 1) r =
        odometerDefectStat p c α M r +
          (2 : ℝ) ^ (-((orderOf (2 : ZMod p) : ℕ) : ℝ) * α) *
            statSyracuseDensity p c α (M + 1)
              (mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) r) ∧
      0 ≤ odometerDefectStat p c α M r) ∧
    (∀ {p M r : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      r ∈ entryBand p c (1 + M + 1) →
      (∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M u) →
      (statSyracuseDensity p c α (M + 1) r =
        (2 : ℝ) ^ (-((orderOf (2 : ZMod p) : ℕ) : ℝ) * α) *
          statSyracuseDensity p c α (M + 1)
            (mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) r) ↔
        r ∈ deadP2Shell p c (1 + M + 1))) ∧
    (∀ {p M y : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      y ∈ coprimeModP p (1 + M + 1) → (y : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] →
      0 < statSyracuseDensity p c α (M + 1) y →
      div2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) y ∈ deadP2Shell p c (1 + M + 1) ∧
      statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) y) <
        statSyracuseDensity p c α (M + 1) y) ∧
    (∀ {p M : ℕ}, p.Prime → p % 2 = 1 → 2 ≤ M →
      ∀ {r : ℕ}, r ∈ deadP2Shell p 1 M → ∀ hrr hr_d,
        sMinX p M r hrr =
          sMinX p M (mul2PowP p M (orderOf (2 : ZMod p)) r) hr_d + orderOf (2 : ZMod p)) ∧
    (∀ {p : ℕ} {α : ℝ} (hp : p.Prime), p % 2 = 1 → 0 < α →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      dMaxDensity p hp α = 1 - Real.log (feketeKrasikovFloor p α) / Real.log (p : ℝ) ∧
      (dMaxDensity p hp α = 1 ↔ feketeKrasikovFloor p α = 1)) :=
  ⟨fun hp ho v => two_pow_sum_mul_compToX_modEq_henselSliceSum hp ho _ v,
   fun a j => henselSliceSum_shiftCoord_eq a j,
   fun hp ho hM hnw a a' hi hl hp_pos hp_lt =>
     henselSliceSum_last_digit_anti_collision hp ho hM hnw a a' hi hl hp_pos hp_lt,
   fun hp ho hα hr => statSyracuseDensity_odometer_decomp hp ho hα hr,
   fun hp ho hc hα hr hpos => (entryBand_odometer_ge_and_eq_iff hp ho hc hα hr).2.2 hpos,
   fun hp ho hc hα hy hy2 hpy =>
     let h := modEq_p_sq_not_global_min_stat hp ho hc hα hy hy2 hpy; ⟨h.1, h.2.2⟩,
   by intro _ _ hp ho hM _ hr hrr hrd; exact sMinX_odometer_eq_of_mem_deadP2Shell hp ho hM hr hrr hrd,
   fun hp ho hα hord => let h := dMaxDensity_eq_and_one_iff hp ho hα hord; ⟨h.2.1, h.2.2⟩⟩

end

end CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore

-- APAF Bioinformatics | KrasikovOdometerShellAndHenselOverlapCore.lean | Approved | 2026-12-27
