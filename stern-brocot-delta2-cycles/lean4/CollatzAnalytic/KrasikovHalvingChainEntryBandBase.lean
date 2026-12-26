/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase

/-!
# Halving-Chain `2`-Power Scaling, Entry/Exit Bands & Off-Shell Invariance (`SB #680` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
foundations across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and levels `M : ℕ` (parent level
`1 + M`, child level `1 + M + 1 ≥ 2`, avoiding `Nat` subtraction pitfalls):

1. **Multi-step `2`-power scaling & halving-step inequalities:**
   Exact multi-step off-shell `2`-power scaling along `k` off-shell steps for both
   `statSyracuseDensity` and `normalizedSyracuseDensity`, plus universal one-step and `k`-step
   halving inequalities `2^{-k α} H(r) ≤ H(div2PowP ... k r)` with exact equality when off-shell.
2. **Universal off-shell conditional branching invariance:**
   For every off-shell parent `u ∉ oddChildLevel2Shell p c M` (`1 ≤ M`) with positive density,
   `condChildProb` and `missingDigitEntropy` are invariant under `mul2PowP 1` (and under `k`
   off-shell steps), generalising `SB #679`'s `poleHalfModP` special case directly.
3. **Residue-class entry/exit bands & active `<2> · c` coset decomposition:**
   Defines `entryBand p c k` (`{u ≡ c mod p}`), `exitBand p c k` (`{s | 2s ≡ c mod p}`), and
   `activeTwoCoset p c k` (`{r | ∃ j < ord_p(2), r ≡ 2^j c mod p}`), establishes the exact
   `mul2PowP (ord_p(2) - 1)` bijection from `entryBand` onto `exitBand`, proves dead-coset
   vanishing for `statSyracuseDensity`, and establishes the exact non-Wieferich one-cycle jump
   from `exitBand \ oddChildLevel2Shell` into `oddChildLevel2Shell`.
-/

namespace CollatzAnalytic.KrasikovHalvingChainEntryBandBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase

/-! ## 1. Elementary `mul2PowP` / `div2PowP` Algebra & Level-2 Shell Congruence -/

lemma mul2PowP_add_steps (p k i j r : ℕ) :
    mul2PowP p k (i + j) r = mul2PowP p k i (mul2PowP p k j r) := by
  unfold mul2PowP
  rw [pow_add, mul_assoc, Nat.mul_mod_mod]

lemma mul2PowP_succ_step (p k j r : ℕ) :
    mul2PowP p k (j + 1) r = mul2PowP p k 1 (mul2PowP p k j r) := by
  rw [Nat.add_comm j 1, mul2PowP_add_steps]

lemma div2PowP_succ_step (p k j r : ℕ) :
    div2PowP p k (j + 1) r = div2PowP p k 1 (div2PowP p k j r) := by
  rw [add_comm, div2PowP_add]

lemma mul2PowP_modEq_p {p k j r : ℕ} (hk : 1 ≤ k) :
    (mul2PowP p k j r : ℤ) ≡ (2 : ℤ) ^ j * (r : ℤ) [ZMOD (p : ℤ)] := by
  have hdvd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hm : (mul2PowP p k j r : ℤ) ≡ ((2 ^ j * r : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    unfold mul2PowP
    exact Int.mod_modEq ((2 ^ j * r : ℕ) : ℤ) ((p ^ k : ℕ) : ℤ)
  simpa using hm.of_dvd hdvd

lemma div2PowP_modEq_mul_two_p {p k j r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hr : r ∈ coprimeModP p k) :
    (2 : ℤ) ^ j * (div2PowP p k j r : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  have hm := mul2PowP_modEq_p (p := p) (k := k) (j := j) (r := div2PowP p k j r) hk
  rw [mul2PowP_div2PowP hp hp_odd hr] at hm
  exact hm.symm

lemma two_mul_modEq_of_mem_shell {p k r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hr : r ∈ oddChildLevel2Shell p c k) :
    (2 : ℤ) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] := by
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := k) (c := c) hp hp_odd hc hk).1
  rw [← himg] at hr
  rcases Finset.mem_image.mp hr with ⟨w, _, rfl⟩
  have h1 := (two_mul_oddChildModP_modEq_bm (p := p) (k := k + 1) (u := w) (c := c) hp hp_odd).of_dvd
    (show (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0))
  exact h1.trans (Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by ring⟩)

lemma not_mem_shell_of_not_two_mul_modEq {p k r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hne : ¬ ((2 : ℤ) * (r : ℤ) ≡ c [ZMOD (p : ℤ)])) :
    r ∉ oddChildLevel2Shell p c k :=
  fun hmem => hne (two_mul_modEq_of_mem_shell hp hp_odd hc hk hmem)

lemma two_mul_modEq_p_sq_iff_not_mem_shell {p k r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hr : r ∈ coprimeModP p (k + 1)) :
    r ∈ oddChildLevel2Shell p c k ↔
      (2 : ℤ) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] ∧
      ¬ ((2 : ℤ) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)]) := by
  have h2_half : ∀ m : ℕ, (2 : ℤ) * (halfCMod p c m : ℤ) ≡ c [ZMOD ((p ^ m : ℕ) : ℤ)] := fun m => by
    have h2m : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m)
    have hcast : (halfCMod p c m : ℤ) = (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) % ((p ^ m : ℕ) : ℤ) := by
      unfold halfCMod
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos m).ne'))
    have h1 : (halfCMod p c m : ℤ) ≡ c * (((p ^ m + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      rw [hcast]; exact Int.mod_modEq _ _
    have h2 := h1.mul_left 2
    rw [show (2 : ℤ) * (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) =
        c * ((p ^ m : ℕ) : ℤ) + c by linear_combination c * h2m] at h2
    exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)
  have hmod_iff : ∀ m : ℕ, 1 ≤ m →
      (r % p ^ m = halfCMod p c m ↔ (2 : ℤ) * (r : ℤ) ≡ c [ZMOD ((p ^ m : ℕ) : ℤ)]) := by
    intro m _
    have hlt_h : halfCMod p c m < p ^ m := by
      have hcast : (halfCMod p c m : ℤ) = (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) % ((p ^ m : ℕ) : ℤ) := by
        unfold halfCMod
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos m).ne'))
      have hltZ := Int.emod_lt_of_pos (c * (((p ^ m + 1) / 2 : ℕ) : ℤ))
        (show (0 : ℤ) < ((p ^ m : ℕ) : ℤ) by exact_mod_cast pow_pos hp.pos m)
      exact_mod_cast (hcast ▸ hltZ : (halfCMod p c m : ℤ) < ((p ^ m : ℕ) : ℤ))
    have hcop : IsCoprime ((p ^ m : ℕ) : ℤ) (2 : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (coprime_two_pow_p hp_odd).symm
    constructor
    · intro heq
      have hrm : (r : ℤ) ≡ (halfCMod p c m : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr (by rw [← heq]; exact (Nat.mod_modEq r (p ^ m)).symm)
      exact (hrm.mul_left 2).trans (h2_half m)
    · intro h2r
      rcases Int.modEq_iff_dvd.mp (h2r.trans (h2_half m).symm) with ⟨q, hq⟩
      have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((halfCMod p c m : ℤ) - (r : ℤ)) :=
        hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩
      have hnat : r % p ^ m = halfCMod p c m % p ^ m :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
      rwa [Nat.mod_eq_of_lt hlt_h] at hnat
  simp only [oddChildLevel2Shell, Finset.mem_filter, hr, true_and]
  have h1 := hmod_iff 1 le_rfl
  rw [pow_one] at h1
  rw [h1, ne_eq, hmod_iff 2 (by decide)]

/-! ## 2. Multi-Step Off-Shell `2`-Power Scaling & Halving-Step Inequalities -/

/-- Exact off-shell `×2`-scaling for `normalizedSyracuseDensity`. -/
theorem normalizedSyracuseDensity_off_shell_mul2_eq {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : r ∉ oddChildLevel2Shell p c (1 + M)) :
    normalizedSyracuseDensity p c α (M + 1) r =
      (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) 1 r) := by
  rw [normalizedSyracuseDensity_two_map_pullback hp hp_odd hα hr,
      dualCP_eq_zero_of_not_mem_shell hp hp_odd hc (B := 1 + M) (by omega) hoff,
      mul_zero, zero_add]

/-- Multi-step off-shell `2`-power scaling for `statSyracuseDensity` along `k` off-shell steps. -/
theorem statSyracuseDensity_off_shell_mul2PowP_eq {p M k r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : ∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)) :
    statSyracuseDensity p c α (M + 1) r =
      (2 : ℝ) ^ (-(k : ℝ) * α) *
        statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) k r) := by
  induction k with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
      simp
  | succ k ih =>
      have ih_k := ih fun j hj => hoff j (Nat.lt_succ_of_lt hj)
      have hmem_k := mul2PowP_mem (j := k) hp hp_odd (by omega) hr
      have hstep := statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα hmem_k
        (hoff k (Nat.lt_succ_self k))
      rw [← mul2PowP_succ_step] at hstep
      rw [ih_k, hstep, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; push_cast; ring

/-- Multi-step off-shell `2`-power scaling for `normalizedSyracuseDensity` along `k` steps. -/
theorem normalizedSyracuseDensity_off_shell_mul2PowP_eq {p M k r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : ∀ j : ℕ, j < k → mul2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)) :
    normalizedSyracuseDensity p c α (M + 1) r =
      (2 : ℝ) ^ (-(k : ℝ) * α) *
        normalizedSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) k r) := by
  induction k with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
      simp
  | succ k ih =>
      have ih_k := ih fun j hj => hoff j (Nat.lt_succ_of_lt hj)
      have hmem_k := mul2PowP_mem (j := k) hp hp_odd (by omega) hr
      have hstep := normalizedSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα hmem_k
        (hoff k (Nat.lt_succ_self k))
      rw [← mul2PowP_succ_step] at hstep
      rw [ih_k, hstep, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; push_cast; ring

private lemma dualCP_nonneg_of_nonneg {p B r : ℕ} {c : ℤ} {f : ℕ → ℝ}
    (hf : ∀ u ∈ coprimeModP p B, 0 ≤ f u) :
    0 ≤ dualCP p c (B + 1) f r := by
  unfold dualCP
  rw [show B + 1 - 1 = B by omega]
  refine Finset.sum_nonneg fun u hu => ?_
  split_ifs
  · exact hf u hu
  · exact le_rfl

/-- Universal one-step halving lower inequality for `statSyracuseDensity`. -/
theorem statSyracuseDensity_div2_ge {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    (2 : ℝ) ^ (-α) * statSyracuseDensity p c α (M + 1) r ≤
      statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) 1 r) := by
  have hd_mem := div2PowP_mem (j := 1) hp hp_odd (by omega) hr
  have hpb := statSyracuseDensity_two_map_pullback (c := c) hp hp_odd hα hd_mem
  rw [mul2PowP_div2PowP hp hp_odd hr] at hpb
  have h1q : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := mul_nonneg (Nat.cast_nonneg _)
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)])
  have hdual : 0 ≤ dualCP p c (1 + M + 1) (statSyracuseDensity p c α M)
      (div2PowP p (1 + M + 1) 1 r) :=
    dualCP_nonneg_of_nonneg fun _ hu => statSyracuseDensity_nonneg_on hp hα hu
  linarith [mul_nonneg h1q hdual]

/-- Universal `k`-step halving lower inequality for `statSyracuseDensity`. -/
theorem statSyracuseDensity_div2PowP_ge {p M k r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    (2 : ℝ) ^ (-(k : ℝ) * α) * statSyracuseDensity p c α (M + 1) r ≤
      statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) k r) := by
  induction k with
  | zero =>
      rw [div2PowP_zero hp hr]
      simp
  | succ k ih =>
      have hd_k := div2PowP_mem (j := k) hp hp_odd (by omega) hr
      have hstep := statSyracuseDensity_div2_ge (c := c) hp hp_odd hα hd_k
      rw [← div2PowP_succ_step] at hstep
      have h2_nn : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
      calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * α) * statSyracuseDensity p c α (M + 1) r
          = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-(k : ℝ) * α) * statSyracuseDensity p c α (M + 1) r) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-α) * statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) k r) :=
            mul_le_mul_of_nonneg_left ih h2_nn
        _ ≤ statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) (k + 1) r) := hstep

/-- Exact `k`-step halving equality for `statSyracuseDensity` along off-shell halvings. -/
theorem statSyracuseDensity_off_shell_div2PowP_eq {p M k r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      div2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)) :
    statSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) k r) =
      (2 : ℝ) ^ (-(k : ℝ) * α) * statSyracuseDensity p c α (M + 1) r := by
  have hmul_off : ∀ i : ℕ, i < k →
      mul2PowP p (1 + M + 1) i (div2PowP p (1 + M + 1) k r) ∉ oddChildLevel2Shell p c (1 + M) := by
    intro i hi
    have hsplit : k = i + (k - i) := by omega
    have hrew : mul2PowP p (1 + M + 1) i (div2PowP p (1 + M + 1) k r) =
        div2PowP p (1 + M + 1) (k - i) r := by
      conv_lhs => rw [hsplit, ← div2PowP_add]
      exact mul2PowP_div2PowP hp hp_odd (div2PowP_mem hp hp_odd (by omega) hr)
    rw [hrew]
    exact hoff (k - i) (by omega) (by omega)
  have heq := statSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα
    (div2PowP_mem hp hp_odd (by omega) hr) hmul_off
  rwa [mul2PowP_div2PowP hp hp_odd hr] at heq

/-- Universal one-step halving lower inequality for `normalizedSyracuseDensity`. -/
theorem normalizedSyracuseDensity_div2_ge {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α (M + 1) r ≤
      normalizedSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) 1 r) := by
  have hd_mem := div2PowP_mem (j := 1) hp hp_odd (by omega) hr
  have hpb := normalizedSyracuseDensity_two_map_pullback (c := c) hp hp_odd hα hd_mem
  rw [mul2PowP_div2PowP hp hp_odd hr] at hpb
  have h1q : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := mul_nonneg (Nat.cast_nonneg _)
    (by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)])
  have hdual : 0 ≤ dualCP p c (1 + M + 1) (normalizedSyracuseDensity p c α M)
      (div2PowP p (1 + M + 1) 1 r) :=
    dualCP_nonneg_of_nonneg fun _ hu => normalizedSyracuseDensity_nonneg_on hp hα hu
  linarith [mul_nonneg h1q hdual]

/-- Exact `k`-step halving equality for `normalizedSyracuseDensity` along off-shell halvings. -/
theorem normalizedSyracuseDensity_off_shell_div2PowP_eq {p M k r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      div2PowP p (1 + M + 1) j r ∉ oddChildLevel2Shell p c (1 + M)) :
    normalizedSyracuseDensity p c α (M + 1) (div2PowP p (1 + M + 1) k r) =
      (2 : ℝ) ^ (-(k : ℝ) * α) * normalizedSyracuseDensity p c α (M + 1) r := by
  have hmul_off : ∀ i : ℕ, i < k →
      mul2PowP p (1 + M + 1) i (div2PowP p (1 + M + 1) k r) ∉ oddChildLevel2Shell p c (1 + M) := by
    intro i hi
    have hsplit : k = i + (k - i) := by omega
    have hrew : mul2PowP p (1 + M + 1) i (div2PowP p (1 + M + 1) k r) =
        div2PowP p (1 + M + 1) (k - i) r := by
      conv_lhs => rw [hsplit, ← div2PowP_add]
      exact mul2PowP_div2PowP hp hp_odd (div2PowP_mem hp hp_odd (by omega) hr)
    rw [hrew]
    exact hoff (k - i) (by omega) (by omega)
  have heq := normalizedSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα
    (div2PowP_mem hp hp_odd (by omega) hr) hmul_off
  rwa [mul2PowP_div2PowP hp hp_odd hr] at heq

/-! ## 3. Universal Off-Shell Conditional Branching & Entropy Invariance -/

/-- Exact positive-density preservation under `mul2PowP 1` on any off-shell residue (`1 ≤ M`). -/
lemma statSyracuseDensity_pos_mul2_of_off_shell {p M u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M)
    (hu : u ∈ coprimeModP p (1 + M)) (hu_off : u ∉ oddChildLevel2Shell p c M)
    (hpos : 0 < statSyracuseDensity p c α M u) :
    0 < statSyracuseDensity p c α M (mul2PowP p (1 + M) 1 u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hu_off' : u ∉ oddChildLevel2Shell p c (1 + m) := by simpa [add_comm] using hu_off
  have heq := statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα
    (by simpa [add_comm] using hu) hu_off'
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  change 0 < statSyracuseDensity p c α (m + 1) u at hpos
  change 0 < statSyracuseDensity p c α (m + 1) (mul2PowP p (1 + m + 1) 1 u)
  rw [heq] at hpos
  exact pos_of_mul_pos_right hpos h2a_pos.le

private lemma mul2PowP_liftFiber_mem_steps {p B m u r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hB : 1 ≤ B) (hu : u ∈ coprimeModP p B) (hr : r ∈ liftFiber p B u) :
    mul2PowP p (B + 1) m r ∈ liftFiber p B (mul2PowP p B m u) := by
  induction m with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1,
          mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hr).1).1]
      exact hr
  | succ m ih =>
      rw [mul2PowP_succ_step p (B + 1) m r, mul2PowP_succ_step p B m u]
      exact mul2PowP_liftFiber_mem hp hp_odd hB ih

/-- Multi-step off-shell `×2`-invariance of `condChildProb` (generalises `SB #679`'s
`condChildProb_poleHalf_eq_kakutaniCorner` to every off-shell halving chain). -/
theorem condChildProb_off_shell_mul2PowP_eq {p M k u r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M)
    (hu : u ∈ coprimeModP p (1 + M)) (hr : r ∈ liftFiber p (1 + M) u)
    (hoff : ∀ j : ℕ, j < k → mul2PowP p (1 + M) j u ∉ oddChildLevel2Shell p c M) :
    condChildProb p c α M u r =
      condChildProb p c α M (mul2PowP p (1 + M) k u) (mul2PowP p (1 + M + 1) k r) := by
  induction k with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1,
          mul2PowP_zero (coprimeModP_mem_iff.mp (mem_liftFiber_iff.mp hr).1).1]
  | succ k ih =>
      have ih_k := ih fun j hj => hoff j (Nat.lt_succ_of_lt hj)
      have hu_k : mul2PowP p (1 + M) k u ∈ coprimeModP p (1 + M) :=
        mul2PowP_mem hp hp_odd (by omega) hu
      have hr_k : mul2PowP p (1 + M + 1) k r ∈ liftFiber p (1 + M) (mul2PowP p (1 + M) k u) :=
        mul2PowP_liftFiber_mem_steps hp hp_odd (by omega) hu hr
      have hstep := condChildProb_off_shell_mul2_eq hp hp_odd hc hα hM hu_k
        (hoff k (Nat.lt_succ_self k)) hr_k
      rw [← mul2PowP_succ_step, ← mul2PowP_succ_step] at hstep
      exact ih_k.trans hstep

private lemma statSyracuseDensity_pos_mul2PowP_of_off_shell {p M m u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M)
    (hu : u ∈ coprimeModP p (1 + M))
    (hoff : ∀ j : ℕ, j < m → mul2PowP p (1 + M) j u ∉ oddChildLevel2Shell p c M)
    (hpos : 0 < statSyracuseDensity p c α M u) :
    0 < statSyracuseDensity p c α M (mul2PowP p (1 + M) m u) := by
  induction m with
  | zero => rwa [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1]
  | succ m ih =>
      rw [mul2PowP_succ_step]
      exact statSyracuseDensity_pos_mul2_of_off_shell hp hp_odd hc hα hM
        (mul2PowP_mem hp hp_odd (by omega) hu) (hoff m (Nat.lt_succ_self m))
        (ih fun j hj => hoff j (Nat.lt_succ_of_lt hj))

/-- Multi-step off-shell `×2`-invariance of `missingDigitEntropy` (generalises `SB #679`'s
`missingDigitEntropy_poleHalf_eq_kakutaniCorner` to every off-shell halving chain). -/
theorem missingDigitEntropy_off_shell_mul2PowP_eq {p M k u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M)
    (hu : u ∈ coprimeModP p (1 + M))
    (hoff : ∀ j : ℕ, j < k → mul2PowP p (1 + M) j u ∉ oddChildLevel2Shell p c M)
    (hpos : 0 < statSyracuseDensity p c α M u) :
    missingDigitEntropy p c α M u =
      missingDigitEntropy p c α M (mul2PowP p (1 + M) k u) := by
  induction k with
  | zero =>
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1]
  | succ k ih =>
      have ih_k := ih (fun j hj => hoff j (Nat.lt_succ_of_lt hj))
      have hpos_k : 0 < statSyracuseDensity p c α M (mul2PowP p (1 + M) k u) :=
        statSyracuseDensity_pos_mul2PowP_of_off_shell hp hp_odd hc hα hM hu
          (fun j hj => hoff j (Nat.lt_succ_of_lt hj)) hpos
      have hstep := missingDigitEntropy_off_shell_mul2_eq hp hp_odd hc hα hM
        (mul2PowP_mem hp hp_odd (by omega) hu) (hoff k (Nat.lt_succ_self k)) hpos_k
      rw [← mul2PowP_succ_step] at hstep
      exact ih_k.trans hstep

/-! ## 4. Entry/Exit Bands, Active `<2> · c` Coset & Exact `mul2PowP` Bijection -/

/-- Entry band modulo `p^k`: `{u ∈ coprimeModP p k | u ≡ c (mod p)}` (`1 mod p` for `c = 1`). -/
def entryBand (p : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  (coprimeModP p k).filter (fun u => (u : ℤ) ≡ c [ZMOD (p : ℤ)])

/-- Exit band modulo `p^k`: `{s ∈ coprimeModP p k | 2 s ≡ c (mod p)}` (`2^{-1} c mod p`). -/
def exitBand (p : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  (coprimeModP p k).filter (fun s => (2 : ℤ) * (s : ℤ) ≡ c [ZMOD (p : ℤ)])

/-- Active `<2> · c` coset modulo `p^k`: `{r ∈ coprimeModP p k | ∃ j < ord_p(2), r ≡ 2^j c mod p}`. -/
def activeTwoCoset (p : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  (coprimeModP p k).filter (fun r =>
    ∃ j ∈ Finset.range (orderOf (2 : ZMod p)), (r : ℤ) ≡ (2 : ℤ) ^ j * c [ZMOD (p : ℤ)])

lemma orderOf_two_mod_p_pos {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    1 ≤ orderOf (2 : ZMod p) := by
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega
  have h1 : (2 : ZMod p) ^ Nat.totient p = 1 := by
    have hm := Nat.ModEq.pow_totient hcop
    rw [show (2 : ZMod p) ^ Nat.totient p = ((2 ^ Nat.totient p : ℕ) : ZMod p) by push_cast; rfl]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have hpos : 0 < orderOf (2 : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.totient_pos.mpr hp.pos, h1⟩)
  omega

lemma two_pow_orderOf_modEq_one {p : ℕ} :
    (2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD (p : ℤ)] := by
  have hz : ((2 ^ orderOf (2 : ZMod p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; exact pow_orderOf_eq_one (2 : ZMod p)
  exact_mod_cast Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz)

lemma entryBand_nonempty {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (entryBand p c k).Nonempty := by
  set u : ℕ := (c % (p : ℤ)).toNat
  have hu_eq : (u : ℤ) = c % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg c (by exact_mod_cast hp.ne_zero))
  have hu_lt_p : u < p := by
    exact_mod_cast (hu_eq ▸ Int.emod_lt_of_pos c (by exact_mod_cast hp.pos) : (u : ℤ) < (p : ℤ))
  have hu_lt : u < p ^ k := lt_of_lt_of_le hu_lt_p (by
    simpa [pow_one] using Nat.pow_le_pow_right hp.pos hk)
  have hu_mod : (u : ℤ) ≡ c [ZMOD (p : ℤ)] := by rw [hu_eq]; exact Int.mod_modEq c (p : ℤ)
  have hu_nz : u % p ≠ 0 := by
    intro hz
    have hd_u : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
    rcases Int.modEq_iff_dvd.mp hu_mod with ⟨q, hq⟩
    rcases hd_u with ⟨t, ht⟩
    exact hc ⟨t + q, by linarith⟩
  exact ⟨u, Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hu_lt, hu_nz⟩, hu_mod⟩⟩

lemma exitBand_nonempty {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (exitBand p c k).Nonempty := by
  obtain ⟨u, hu⟩ := entryBand_nonempty hp hc hk
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  refine ⟨div2PowP p k 1 u, Finset.mem_filter.mpr ⟨div2PowP_mem hp hp_odd hk hu_mem, ?_⟩⟩
  have h1 := div2PowP_modEq_mul_two_p (j := 1) hp hp_odd hk hu_mem
  rw [pow_one] at h1
  exact h1.trans hu_mod

lemma activeTwoCoset_nonempty {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (activeTwoCoset p c k).Nonempty := by
  obtain ⟨u, hu⟩ := entryBand_nonempty hp hc hk
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  exact ⟨u, Finset.mem_filter.mpr ⟨hu_mem, 0,
    Finset.mem_range.mpr (orderOf_two_mod_p_pos hp hp_odd), by simpa using hu_mod⟩⟩

lemma entryBand_subset_activeTwoCoset {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    entryBand p c k ⊆ activeTwoCoset p c k := fun u hu => by
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  exact Finset.mem_filter.mpr ⟨hu_mem, 0,
    Finset.mem_range.mpr (orderOf_two_mod_p_pos hp hp_odd), by simpa using hu_mod⟩

lemma exitBand_subset_activeTwoCoset {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    exitBand p c k ⊆ activeTwoCoset p c k := fun s hs => by
  rcases Finset.mem_filter.mp hs with ⟨hs_mem, hs_mod⟩
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  refine Finset.mem_filter.mpr ⟨hs_mem, d - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have hpow : (2 : ℤ) ^ d ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
  have hmul := hs_mod.mul_left ((2 : ℤ) ^ (d - 1))
  have h2d : (2 : ℤ) ^ (d - 1) * (2 : ℤ) = (2 : ℤ) ^ d := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  rw [← mul_assoc, h2d] at hmul
  have h1 : (s : ℤ) ≡ (2 : ℤ) ^ d * (s : ℤ) [ZMOD (p : ℤ)] := by
    simpa using (hpow.symm.mul_right (s : ℤ))
  exact h1.trans hmul

lemma shell_subset_exitBand {p M : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) :
    oddChildLevel2Shell p c (1 + M) ⊆ exitBand p c (1 + M + 1) := fun r hr =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
    two_mul_modEq_of_mem_shell hp hp_odd hc (by omega) hr⟩

/-- Along `0 ≤ j < ord_p(2) - 1`, every `2^j u` starting from `u ∈ entryBand` stays off-shell. -/
lemma entryBand_mul2PowP_not_mem_shell {p M j u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hu : u ∈ entryBand p c (1 + M + 1)) (hj : j < orderOf (2 : ZMod p) - 1) :
    mul2PowP p (1 + M + 1) j u ∉ oddChildLevel2Shell p c (1 + M) := by
  refine not_mem_shell_of_not_two_mul_modEq hp hp_odd hc (by omega) fun h2 => ?_
  have hu_mod := (Finset.mem_filter.mp hu).2
  have hm := (mul2PowP_modEq_p (p := p) (k := 1 + M + 1) (j := j) (r := u) (by omega)).mul_left 2
  have hchain : (2 : ℤ) ^ (j + 1) * c ≡ c [ZMOD (p : ℤ)] := by
    have hpow : (2 : ℤ) * ((2 : ℤ) ^ j * (u : ℤ)) = (2 : ℤ) ^ (j + 1) * (u : ℤ) := by
      rw [pow_succ']; ring
    rw [hpow] at hm
    exact (hu_mod.symm.mul_left ((2 : ℤ) ^ (j + 1))).trans (hm.symm.trans h2)
  have hcop_c : IsCoprime (p : ℤ) c := by
    have : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact this.coprime_iff_not_dvd.mpr hc
  have hdvd : (p : ℤ) ∣ ((2 : ℤ) ^ (j + 1) - 1) :=
    hcop_c.dvd_of_dvd_mul_left (by
      rcases Int.modEq_iff_dvd.mp hchain.symm with ⟨q, hq⟩
      exact ⟨q, by linarith⟩)
  have hz : (2 : ZMod p) ^ (j + 1) = 1 := by
    have h0 : (((2 : ℤ) ^ (j + 1) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hdvd_ord : orderOf (2 : ZMod p) ∣ (j + 1) := orderOf_dvd_of_pow_eq_one hz
  have hle := Nat.le_of_dvd (by omega : 0 < j + 1) hdvd_ord
  omega

/-- Exact `mul2PowP (ord_p(2) - 1)` bijection from `entryBand` onto `exitBand`. -/
theorem entryBand_image_mul2PowP_eq_exitBand {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    (entryBand p c k).image (mul2PowP p k (orderOf (2 : ZMod p) - 1)) = exitBand p c k ∧
    Set.InjOn (mul2PowP p k (orderOf (2 : ZMod p) - 1)) (entryBand p c k : Set ℕ) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have h2d : (2 : ℤ) ^ d ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
  have hinj : Set.InjOn (mul2PowP p k (d - 1)) (entryBand p c k : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h := congrArg (div2PowP p k (d - 1)) heq
    rwa [div2PowP_mul2PowP hp hp_odd (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1,
         div2PowP_mul2PowP hp hp_odd (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).1] at h
  refine ⟨?_, hinj⟩
  ext s
  simp only [Finset.mem_image, entryBand, exitBand, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu_mem, hu_mod⟩, rfl⟩
    refine ⟨mul2PowP_mem hp hp_odd hk hu_mem, ?_⟩
    have hm := (mul2PowP_modEq_p (p := p) (k := k) (j := d - 1) (r := u) hk).mul_left 2
    rw [show (2 : ℤ) * ((2 : ℤ) ^ (d - 1) * (u : ℤ)) = (2 : ℤ) ^ d * (u : ℤ) by
      rw [← mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]] at hm
    exact hm.trans ((h2d.mul_right (u : ℤ)).trans (by simpa using hu_mod))
  · rintro ⟨hs_mem, hs_mod⟩
    refine ⟨div2PowP p k (d - 1) s, ⟨div2PowP_mem hp hp_odd hk hs_mem, ?_⟩,
      mul2PowP_div2PowP hp hp_odd hs_mem⟩
    have h1 := div2PowP_modEq_mul_two_p (j := d - 1) hp hp_odd hk hs_mem
    have hm := hs_mod.mul_left ((2 : ℤ) ^ (d - 1))
    have hrew : (2 : ℤ) ^ (d - 1) * ((2 : ℤ) * (s : ℤ)) = (2 : ℤ) ^ d * (s : ℤ) := by
      rw [← mul_assoc, ← pow_succ, show d - 1 + 1 = d by omega]
    rw [hrew] at hm
    have htmp : (s : ℤ) ≡ (2 : ℤ) ^ d * (s : ℤ) [ZMOD (p : ℤ)] := by
      simpa using h2d.symm.mul_right (s : ℤ)
    have hmul1 : (2 : ℤ) ^ (d - 1) * (div2PowP p k (d - 1) s : ℤ) ≡ (2 : ℤ) ^ (d - 1) * c
        [ZMOD (p : ℤ)] := h1.trans (htmp.trans hm)
    have hcop2 : IsCoprime (p : ℤ) ((2 : ℤ) ^ (d - 1)) := by
      have hp_odd_cop : Nat.Coprime p 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).symm
      exact Int.isCoprime_iff_nat_coprime.mpr (hp_odd_cop.pow_right (d - 1))
    rcases Int.modEq_iff_dvd.mp hmul1 with ⟨q, hq⟩
    have hdvd : (p : ℤ) ∣ (c - (div2PowP p k (d - 1) s : ℤ)) :=
      hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩
    exact Int.modEq_iff_dvd.mpr hdvd

/-- **Exact `entryBand ↔ exitBand` scaling law:** for every `u ∈ entryBand p c (1 + M + 1)`,
`H_{M+1}(u) = 2^{-(ord_p(2) - 1) α} * H_{M+1}(mul2PowP (ord_p(2) - 1) u)`. -/
theorem statSyracuseDensity_entry_eq_exit {p M u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ entryBand p c (1 + M + 1)) :
    statSyracuseDensity p c α (M + 1) u =
      (2 : ℝ) ^ (-((orderOf (2 : ZMod p) - 1 : ℕ) : ℝ) * α) *
        statSyracuseDensity p c α (M + 1)
          (mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p) - 1) u) :=
  statSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα (Finset.mem_filter.mp hu).1
    fun _ hj => entryBand_mul2PowP_not_mem_shell hp hp_odd hc hu hj

/-- **Universal dead-coset vanishing:** any residue outside `activeTwoCoset p c (1 + M + 1)` has
strictly zero `statSyracuseDensity` (for every odd prime `p`, `p ∤ c`, `α > 0`, and `M : ℕ`). -/
theorem statSyracuseDensity_eq_zero_of_not_mem_activeTwoCoset {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hdead : r ∉ activeTwoCoset p c (1 + M + 1)) :
    statSyracuseDensity p c α (M + 1) r = 0 := by
  set K := 1 + M + 1
  set L := orderOf (2 : ZMod (p ^ K))
  have hL_pos : 1 ≤ L := by
    have hcop : Nat.Coprime 2 (p ^ K) := coprime_two_pow_p hp_odd
    have h1 : (2 : ZMod (p ^ K)) ^ Nat.totient (p ^ K) = 1 := by
      have hm := Nat.ModEq.pow_totient hcop
      rw [show (2 : ZMod (p ^ K)) ^ Nat.totient (p ^ K) =
        ((2 ^ Nat.totient (p ^ K) : ℕ) : ZMod (p ^ K)) by push_cast; rfl]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    have hpos : 0 < orderOf (2 : ZMod (p ^ K)) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨_, Nat.totient_pos.mpr (pow_pos hp.pos K), h1⟩)
    omega
  have hoff : ∀ j : ℕ, j < L → mul2PowP p K j r ∉ oddChildLevel2Shell p c (1 + M) := by
    intro j _ hmem
    have h2r := two_mul_modEq_of_mem_shell hp hp_odd hc (by omega) hmem
    have hm := (mul2PowP_modEq_p (p := p) (k := K) (j := j) (r := r) (by omega)).mul_left 2
    rw [show (2 : ℤ) * ((2 : ℤ) ^ j * (r : ℤ)) = (2 : ℤ) ^ (j + 1) * (r : ℤ) by
      rw [pow_succ']; ring] at hm
    have h2j1 : (2 : ℤ) ^ (j + 1) * (r : ℤ) ≡ c [ZMOD (p : ℤ)] := hm.symm.trans h2r
    set d := orderOf (2 : ZMod p)
    have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
    set e : ℕ := (d - (j + 1) % d) % d
    have he_lt : e < d := Nat.mod_lt _ hd_pos
    have hsum_dvd : d ∣ (j + 1 + e) := by
      by_cases hz : (j + 1) % d = 0
      · simp [e, hz]; exact Nat.dvd_of_mod_eq_zero hz
      · have hlt : (j + 1) % d < d := Nat.mod_lt _ hd_pos
        have he_eq : e = d - (j + 1) % d := Nat.mod_eq_of_lt (by omega)
        refine Nat.dvd_of_mod_eq_zero ?_
        rw [he_eq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d - (j + 1) % d < d),
            Nat.add_sub_of_le (by omega : (j + 1) % d ≤ d), Nat.mod_self]
    rcases hsum_dvd with ⟨t, ht⟩
    have h2sum : (2 : ℤ) ^ (j + 1 + e) ≡ 1 [ZMOD (p : ℤ)] := by
      rw [ht, pow_mul]
      simpa using (two_pow_orderOf_modEq_one (p := p)).pow t
    have hrmod : (r : ℤ) ≡ (2 : ℤ) ^ e * c [ZMOD (p : ℤ)] := by
      have h1 := h2j1.mul_left ((2 : ℤ) ^ e)
      rw [← mul_assoc, show (2 : ℤ) ^ e * (2 : ℤ) ^ (j + 1) = (2 : ℤ) ^ (j + 1 + e) by
        rw [← pow_add]; congr 1; omega] at h1
      have htmp : (r : ℤ) ≡ (2 : ℤ) ^ (j + 1 + e) * (r : ℤ) [ZMOD (p : ℤ)] := by
        simpa using h2sum.symm.mul_right (r : ℤ)
      exact htmp.trans h1
    exact hdead (Finset.mem_filter.mpr ⟨hr, e, Finset.mem_range.mpr he_lt, hrmod⟩)
  have hcyc := statSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα hr hoff
  have hself : mul2PowP p K L r = r := by
    have hpow : (2 : ZMod (p ^ K)) ^ L = 1 := pow_orderOf_eq_one (2 : ZMod (p ^ K))
    have hz : ((2 ^ L * r : ℕ) : ZMod (p ^ K)) = ((r : ℕ) : ZMod (p ^ K)) := by
      push_cast; rw [hpow, one_mul]
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    unfold mul2PowP
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1] using hm
  rw [hself] at hcyc
  have hlt1 : (2 : ℝ) ^ (-(L : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hL_pos)) hα)
  have hnn : 0 ≤ statSyracuseDensity p c α (M + 1) r :=
    statSyracuseDensity_nonneg_on hp hα hr
  nlinarith

/-- **One-cycle non-Wieferich jump:** if `2^{ord_p(2)} ≢ 1 (mod p^2)` (e.g. `p = 3` or `p = 5`),
then every residue `s ∈ exitBand p c (1 + M + 1) \ oddChildLevel2Shell p c (1 + M)` lands
strictly inside `oddChildLevel2Shell p c (1 + M)` after exactly `ord_p(2)` off-shell steps. -/
theorem exitBand_nonWieferich_jump_to_shell {p M s : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hs : s ∈ exitBand p c (1 + M + 1)) (hs_off : s ∉ oddChildLevel2Shell p c (1 + M)) :
    let d := orderOf (2 : ZMod p)
    mul2PowP p (1 + M + 1) d s ∈ oddChildLevel2Shell p c (1 + M) ∧
    statSyracuseDensity p c α (M + 1) s =
      (2 : ℝ) ^ (-(d : ℝ) * α) *
        statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) d s) := by
  intro d
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  rcases Finset.mem_filter.mp hs with ⟨hs_mem, hs_mod⟩
  have h2s_mod2 : (2 : ℤ) * (s : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    by_contra hnot
    exact hs_off ((two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd hs_mem).mpr
      ⟨hs_mod, hnot⟩)
  have h1_mem : mul2PowP p (1 + M + 1) 1 s ∈ entryBand p c (1 + M + 1) := by
    refine Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd (by omega) hs_mem, ?_⟩
    have hm := mul2PowP_modEq_p (p := p) (k := 1 + M + 1) (j := 1) (r := s) (by omega)
    rw [pow_one] at hm
    exact hm.trans hs_mod
  have hoff : ∀ j : ℕ, j < d → mul2PowP p (1 + M + 1) j s ∉ oddChildLevel2Shell p c (1 + M) := by
    intro j hj
    cases j with
    | zero =>
        simpa [mul2PowP_zero (coprimeModP_mem_iff.mp hs_mem).1] using hs_off
    | succ j' =>
        rw [show j' + 1 = j' + 1 from rfl, mul2PowP_add_steps]
        exact entryBand_mul2PowP_not_mem_shell hp hp_odd hc h1_mem (by omega)
  have hin_shell : mul2PowP p (1 + M + 1) d s ∈ oddChildLevel2Shell p c (1 + M) := by
    refine (two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd
      (mul2PowP_mem hp hp_odd (by omega) hs_mem)).mpr ⟨?_, ?_⟩
    · have hm := (mul2PowP_modEq_p (p := p) (k := 1 + M + 1) (j := d) (r := s) (by omega)).mul_left 2
      have h2d : (2 : ℤ) ^ d ≡ 1 [ZMOD (p : ℤ)] := two_pow_orderOf_modEq_one
      have hcomm : (2 : ℤ) * ((2 : ℤ) ^ d * (s : ℤ)) = (2 : ℤ) ^ d * (2 * (s : ℤ)) := by ring
      rw [hcomm] at hm
      exact hm.trans ((by simpa using h2d.mul_right (2 * (s : ℤ)) :
        (2 : ℤ) ^ d * (2 * (s : ℤ)) ≡ 2 * (s : ℤ) [ZMOD (p : ℤ)]).trans hs_mod)
    · intro hmod2
      have hdvd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (1 + M + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ 1 + M + 1)
      have hm : (mul2PowP p (1 + M + 1) d s : ℤ) ≡ (2 : ℤ) ^ d * (s : ℤ)
          [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        unfold mul2PowP
        exact_mod_cast (Int.mod_modEq ((2 ^ d * s : ℕ) : ℤ) ((p ^ (1 + M + 1) : ℕ) : ℤ)).of_dvd hdvd_p2
      have h2dc : (2 : ℤ) ^ d * c ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        have h1 := hm.mul_left 2
        have h2 := h2s_mod2.mul_left ((2 : ℤ) ^ d)
        have hrew : (2 : ℤ) * ((2 : ℤ) ^ d * (s : ℤ)) = (2 : ℤ) ^ d * ((2 : ℤ) * (s : ℤ)) := by ring
        rw [hrew] at h1
        exact h2.symm.trans (h1.symm.trans hmod2)
      have hcop_c : IsCoprime ((p ^ 2 : ℕ) : ℤ) c := by
        have hcp : IsCoprime (p : ℤ) c := by
          have : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          exact this.coprime_iff_not_dvd.mpr hc
        exact hcp.pow_left
      rcases Int.modEq_iff_dvd.mp h2dc.symm with ⟨q, hq⟩
      have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ d - 1) :=
        hcop_c.dvd_of_dvd_mul_left ⟨q, by linarith⟩
      exact hnw (Int.modEq_iff_dvd.mpr (by rcases hdvd with ⟨t, ht⟩; exact ⟨-t, by linarith⟩))
  exact ⟨hin_shell, statSyracuseDensity_off_shell_mul2PowP_eq hp hp_odd hc hα hs_mem hoff⟩

end

end CollatzAnalytic.KrasikovHalvingChainEntryBandBase

-- APAF Bioinformatics | KrasikovHalvingChainEntryBandBase.lean | Approved | 2026-12-26
