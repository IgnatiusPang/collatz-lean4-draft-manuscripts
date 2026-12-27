/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdBase
import CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
import Mathlib.Tactic

/-!
# Reverse-Depth Cancellation, Positive-Entry Bounds & Subexp Threshold (`SB #719` Core)

Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Universal `k`-term integer cancellation law** for all `2 ≤ k ≤ b`, `lcp ≥ b - k`,
   `Delta_S = 0`, bridged via `SB #717` `syrPrefixRes_sameSum_eq_iff_dvd` to `p ^ (k + e)`
   divisibility, plus **sharpened `lcp = b - 3` positive-entry diagonal non-Wieferich bounds**
   (`T ≤ r * p ^ 3 + 1` under `1 ≤ a ≤ A < T`; `T ≤ r * p ^ 3 + 2` under `1 ≤ a < A < T`,
   giving `55/56` at `p = 3` and `501/502` at `p = 5`, with collision sharpness at `T = 57`).
2. **Sub-exponential deeply-cold threshold transfer & fixed-`η₀` floor calibration** bridging
   `SB #718` into `SB #676` (`eventually_subexp_min_norm_implies_fekete_floor_one`): vanishing
   `η b → 0` (and explicit `c / Real.log b`) yields `feketeKrasikovFloor p α = 1`, whereas
   fixed `η₀` yields only `p ^ (-η₀) ≤ feketeKrasikovFloor p α`.
3. **Six explicit non-vacuity witnesses** (including `T = 57` collision sharpness) and principal
   theorem `krasikov_reverse_depth_partition_and_subexp_threshold_core`.
-/

namespace CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore
open CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase
open CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore
open CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-! ## 1. Universal `k`-Term Same-Sum Cancellation & Sharpened `lcp = b - 3` Bounds -/

/-- **Universal `k`-term integer cancellation law (`2 ≤ k ≤ b`, `lcp ≥ b - k`, `ΔS = 0`):**
if two same-sum length-`b` words agree on all indices `< b - k`, then
`M(u) - M(v) = p^(b - k) * ∑ t : Fin (k - 1), p^t * (2^(suf u (b - k + t)) - 2^(suf v (b - k + t)))`. -/
theorem syrWordInt_sameSum_lcp_sub_eq (p : ℕ) {b k : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hpre : ∀ i : Fin b, i.val < b - k → u i = v i) :
    (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ) =
      (p : ℤ) ^ (b - k) * ∑ t : Fin (k - 1),
        (p : ℤ) ^ t.val *
          ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
           (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) := by
  have hsuf_pre : ∀ j : Fin b, j.val < b - k → suffixSum u j = suffixSum v j := fun j hj => by
    have hpu := prefixPartialSum_add_suffixSum u j
    have hpv := prefixPartialSum_add_suffixSum v j
    have hpeq : prefixPartialSum u j = prefixPartialSum v j :=
      Finset.sum_congr rfl fun i hi => by
        have hile : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
        exact hpre i (by omega)
    rw [hpeq] at hpu; omega
  have hsuf_last : ∀ w : Fin b → ℕ, suffixSum w ⟨b - 1, by omega⟩ = 0 := fun w => by
    unfold suffixSum
    have hf : Finset.univ.filter (fun i : Fin b => (⟨b - 1, by omega⟩ : Fin b) < i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, Fin.le_def]; omega
    simp [hf]
  let S_mid : Finset (Fin b) := Finset.univ.filter fun j : Fin b => b - k ≤ j.val ∧ j.val < b - 1
  unfold syrWordInt
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hrestrict :
      ∑ j : Fin b, (((p ^ j.val * 2 ^ suffixSum u j : ℕ) : ℤ) -
          ((p ^ j.val * 2 ^ suffixSum v j : ℕ) : ℤ)) =
      ∑ j ∈ S_mid, (((p ^ j.val * 2 ^ suffixSum u j : ℕ) : ℤ) -
          ((p ^ j.val * 2 ^ suffixSum v j : ℕ) : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S_mid) fun j _ hj => ?_
    simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hj
    by_cases hlt : j.val < b - k
    · rw [hsuf_pre j hlt, sub_self]
    · have hge : b - 1 ≤ j.val := hj (by omega)
      have hjlt : j.val < b := j.isLt
      have hjeq : j = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq, hsuf_last u, hsuf_last v, sub_self]
  rw [hrestrict, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun t : Fin (k - 1) => (⟨b - k + t.val, by omega⟩ : Fin b))
    ?_ ?_ ?_ ?_
  · intro t _; have htlt : t.val < k - 1 := t.isLt
    simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro t₁ _ t₂ _ heq
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjlt : j.val < b := j.isLt
    refine ⟨⟨j.val - (b - k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro t _
    push_cast
    rw [pow_add]
    ring

/-- **Exact `SB #717` modular bridge for universal `k`-term cancellation (`2 ≤ k ≤ b`):**
for any odd prime `p` (`hp2 : p ≠ 2`) and `e : ℕ`, fine equality mod `p ^ (b + e)` is equivalent
to `(p : ℤ) ^ (k + e)` dividing the `k - 1`-term suffix difference sum. -/
theorem syrPrefixRes_sameSum_lcp_eq_iff_dvd {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {b k e : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hpre : ∀ i : Fin b, i.val < b - k → u i = v i) :
    syrPrefixRes p hp2 b (b + e) u = syrPrefixRes p hp2 b (b + e) v ↔
      (p : ℤ) ^ (k + e) ∣ ∑ t : Fin (k - 1),
        (p : ℤ) ^ t.val *
          ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
           (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) := by
  rw [syrPrefixRes_sameSum_eq_iff_dvd hp2 b (b + e) hsum,
    syrWordInt_sameSum_lcp_sub_eq p hk2 hkb hsum hpre]
  have hM : (p ^ (b + e) : ℤ) = (p : ℤ) ^ (b - k) * (p : ℤ) ^ (k + e) := by
    rw [← pow_add]; congr 1; omega
  rw [hM, mul_dvd_mul_iff_left (pow_ne_zero (b - k) (by exact_mod_cast hp_fact.out.ne_zero))]

/-- Exact `wordLcp`-form corollary of `syrPrefixRes_sameSum_lcp_eq_iff_dvd`. -/
theorem syrPrefixRes_sameSum_wordLcp_eq_iff_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k e : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b)
    {u v : Fin b → ℕ} (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j)
    (hlcp : b - k ≤ wordLcp u v) :
    syrPrefixRes p hp2 b (b + e) u = syrPrefixRes p hp2 b (b + e) v ↔
      (p : ℤ) ^ (k + e) ∣ ∑ t : Fin (k - 1),
        (p : ℤ) ^ t.val *
          ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by omega⟩ -
           (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by omega⟩) :=
  syrPrefixRes_sameSum_lcp_eq_iff_dvd hp2 hk2 hkb hsum fun i hi =>
    eq_of_lt_wordLcp (lt_of_lt_of_le hi hlcp)

/-- **Sharpened `lcp = b - 3` diagonal zero-collision bound (`1 ≤ a ≤ A₁, A₂ < T`):**
zero fine carry collisions for all `T ≤ r * p ^ 3 + 1`. -/
theorem sameSumLast3_diag_zero_collision_of_le_rp3_add_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (hr : 1 ≤ r) (he : 1 ≤ e)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hT : T ≤ r * p ^ 3 + 1)
    (u₀ : Fin b → ℕ) (ha : 1 ≤ a) (h1 : a ≤ A₁) (h1T : A₁ < T) (h2 : a ≤ A₂) (h2T : A₂ < T)
    (hne : A₁ ≠ A₂) :
    syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  intro heq
  have hdvd := (syrPrefixRes_sameSumLast3_diag_eq_iff hp2 (e := e) hb hr hord hnd2 u₀
    h1 h1T.le h2 h2T.le).mp heq
  have hpos : 0 < ((A₂ : ℤ) - (A₁ : ℤ)).natAbs := by omega
  have hle : r * p ^ 3 ≤ r * p ^ (2 + e) :=
    Nat.mul_le_mul_left r (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- **Sharpened `lcp = b - 3` strict positive-digit diagonal zero-collision bound
(`1 ≤ a < A₁, A₂ < T`):** zero fine carry collisions for all `T ≤ r * p ^ 3 + 2`. -/
theorem sameSumLast3_diag_strict_pos_zero_collision_of_le_rp3_add_two
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (hr : 1 ≤ r) (he : 1 ≤ e)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hT : T ≤ r * p ^ 3 + 2)
    (u₀ : Fin b → ℕ) (ha : 1 ≤ a) (h1 : a < A₁) (h1T : A₁ < T) (h2 : a < A₂) (h2T : A₂ < T)
    (hne : A₁ ≠ A₂) :
    syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes p hp2 b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  intro heq
  have hdvd := (syrPrefixRes_sameSumLast3_diag_eq_iff hp2 (e := e) hb hr hord hnd2 u₀
    h1.le h1T.le h2.le h2T.le).mp heq
  have hpos : 0 < ((A₂ : ℤ) - (A₁ : ℤ)).natAbs := by omega
  have hle : r * p ^ 3 ≤ r * p ^ (2 + e) :=
    Nat.mul_le_mul_left r (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- Unconditional `p = 3, r = 2` instantiation (`T ≤ 55` for `1 ≤ a ≤ A < T`). -/
theorem sameSumLast3_diag_zero_collision_p3_55 {b e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hT : T ≤ 55) (u₀ : Fin b → ℕ) (ha : 1 ≤ a) (h1 : a ≤ A₁) (h1T : A₁ < T)
    (h2 : a ≤ A₂) (h2T : A₂ < T) (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m; decide⟩
  exact sameSumLast3_diag_zero_collision_of_le_rp3_add_one (by norm_num) hb (by norm_num) he hord
    (by norm_num) (by omega) u₀ ha h1 h1T h2 h2T hne

/-- Unconditional `p = 3, r = 2` strict positive-digit instantiation (`T ≤ 56` for `1 ≤ a < A < T`). -/
theorem sameSumLast3_diag_strict_pos_zero_collision_p3_56 {b e T A₁ A₂ a : ℕ}
    (hb : 3 ≤ b) (he : 1 ≤ e) (hT : T ≤ 56) (u₀ : Fin b → ℕ)
    (ha : 1 ≤ a) (h1 : a < A₁) (h1T : A₁ < T) (h2 : a < A₂) (h2T : A₂ < T) (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m; decide⟩
  exact sameSumLast3_diag_strict_pos_zero_collision_of_le_rp3_add_two (by norm_num) hb
    (by norm_num) he hord (by norm_num) (by omega) u₀ ha h1 h1T h2 h2T hne

/-- Unconditional `p = 5, r = 4` instantiation (`T ≤ 501` for `1 ≤ a ≤ A < T`). -/
theorem sameSumLast3_diag_zero_collision_p5_501 {b e T A₁ A₂ a : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e)
    (hT : T ≤ 501) (u₀ : Fin b → ℕ) (ha : 1 ≤ a) (h1 : a ≤ A₁) (h1T : A₁ < T)
    (h2 : a ≤ A₂) (h2T : A₂ < T) (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩
  exact sameSumLast3_diag_zero_collision_of_le_rp3_add_one (by norm_num) hb (by norm_num) he hord
    (by norm_num) (by omega) u₀ ha h1 h1T h2 h2T hne

/-- Unconditional `p = 5, r = 4` strict positive-digit instantiation (`T ≤ 502` for `1 ≤ a < A < T`). -/
theorem sameSumLast3_diag_strict_pos_zero_collision_p5_502 {b e T A₁ A₂ a : ℕ}
    (hb : 3 ≤ b) (he : 1 ≤ e) (hT : T ≤ 502) (u₀ : Fin b → ℕ)
    (ha : 1 ≤ a) (h1 : a < A₁) (h1T : A₁ < T) (h2 : a < A₂) (h2T : A₂ < T) (hne : A₁ ≠ A₂) :
    let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
      syrPrefixRes 5 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩
  exact sameSumLast3_diag_strict_pos_zero_collision_of_le_rp3_add_two (by norm_num) hb
    (by norm_num) he hord (by norm_num) (by omega) u₀ ha h1 h1T h2 h2T hne

/-- **Sharpness collision witness at `T = 57` (`p = 3, r = 2, e = 1, a = 1, A₁ = 2, A₂ = 56`):**
all three updated digits are strictly positive (`(55, 1, 1)` and `(1, 55, 1)`) and collide
modulo `3 ^ (b + 1)` for every `b ≥ 3`. -/
theorem sameSumLast3_diag_collision_sharp_p3_57 {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    syrPrefixRes 3 (by norm_num) b (b + 1) (sameSumLast3Word hb u₀ 57 2 1) =
      syrPrefixRes 3 (by norm_num) b (b + 1) (sameSumLast3Word hb u₀ 57 56 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m; decide⟩
  exact (syrPrefixRes_sameSumLast3_diag_eq_iff (p := 3) (by norm_num) (e := 1) hb (by norm_num)
    hord (by norm_num) u₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ## 2. Sub-Exponential Deeply-Cold Threshold Transfer & Fixed-`η₀` Floor Calibration -/

/-- Whenever `η b → 0` and `p ≥ 1`, `(p ^ (-η b * b)) ^ (1 / b) → 1`. -/
theorem rpow_neg_mul_one_div_tendsto_one {p : ℕ} (hp : 1 ≤ p) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (nhds 0)) :
    Tendsto (fun b : ℕ => ((p : ℝ) ^ (-η b * (b : ℝ))) ^ ((1 : ℝ) / (b : ℝ))) atTop (nhds 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : Tendsto (fun b : ℕ => (p : ℝ) ^ (-η b)) atTop (nhds 1) := by
    have h := (Real.continuousAt_const_rpow hp_pos.ne').tendsto.comp hη.neg
    simpa only [Function.comp_def, neg_zero, Real.rpow_zero] using h
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul hp_pos.le]
  congr 1; field_simp [hb_ne]

/-- Explicit logarithmic schedule `η b = c / Real.log b` vanishes as `b → ∞`. -/
lemma log_schedule_tendsto_zero (c : ℝ) :
    Tendsto (fun b : ℕ => c / Real.log (b : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Explicit sub-exponential limit for `p ^ (-c * b / log b)`. -/
theorem rpow_neg_log_schedule_one_div_tendsto_one {p : ℕ} (hp : 1 ≤ p) (c : ℝ) :
    Tendsto (fun b : ℕ => ((p : ℝ) ^ (-(c * (b : ℝ) / Real.log (b : ℝ)))) ^ ((1 : ℝ) / (b : ℝ)))
      atTop (nhds 1) := by
  have h := rpow_neg_mul_one_div_tendsto_one hp (log_schedule_tendsto_zero c)
  refine h.congr fun b => ?_
  congr 2; ring

/-- **Fixed-`η₀` floor calibration:** if `p ^ (-η₀ * M) ≤ normalizedSyracuseDensity p 1 α M r`
eventually on `coprimeModP p (1 + M)` (odd prime `p`, `α > 0`), then
`p ^ (-η₀) ≤ feketeKrasikovFloor p α`. -/
theorem fixed_eta0_le_feketeKrasikovFloor {p : ℕ} {α η0 : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hle : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-η0 * (M : ℝ)) ≤ normalizedSyracuseDensity p 1 α M r) :
    (p : ℝ) ^ (-η0) ≤ feketeKrasikovFloor p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  obtain ⟨M, hM1, hleM⟩ := ((eventually_ge_atTop 1).and hle).exists
  have hmin_ge : (p : ℝ) ^ (-η0 * (M : ℝ)) ≤ minSyracuseDensity p 1 α M := by
    rw [minSyracuseDensity_eq_inf' hp]
    exact Finset.le_inf' _ _ hleM
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hmin_ge
    (div_nonneg zero_le_one (Nat.cast_nonneg M))
  rw [← Real.rpow_mul hp_pos.le,
    show -η0 * (M : ℝ) * (1 / (M : ℝ)) = -η0 by
      field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]] at hroot
  exact hroot.trans (le_ciSup hbdd ⟨M, hM1⟩)

/-- **Wave 8 `η₀ = 0.20` calibration corollary:** a fixed cutoff `η₀ = 1/5` certifies only
`p ^ (-1/5) ≤ feketeKrasikovFloor p α` (strictly below `1` for every `p ≥ 2`). -/
theorem fixed_eta0_point_two_calibration {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hle : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-(1 / 5 : ℝ) * (M : ℝ)) ≤ normalizedSyracuseDensity p 1 α M r) :
    (p : ℝ) ^ (-(1 / 5 : ℝ)) ≤ feketeKrasikovFloor p α ∧ (p : ℝ) ^ (-(1 / 5 : ℝ)) < 1 :=
  ⟨fixed_eta0_le_feketeKrasikovFloor hp hp_odd hα hle,
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)⟩

/-- **Vanishing-schedule transfer to `SB #676` (`Q1`):** if `η M → 0` and
`p ^ (-η M * M) ≤ normalizedSyracuseDensity p 1 α M r` eventually, then
`feketeKrasikovFloor p α = 1`. -/
theorem vanishing_eta_implies_fekete_floor_one {p : ℕ} {α : ℝ} {η : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hη : Tendsto η atTop (nhds 0))
    (hle : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-η M * (M : ℝ)) ≤ normalizedSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 :=
  eventually_subexp_min_norm_implies_fekete_floor_one hp hp_odd hα
    (Filter.Eventually.of_forall fun _ => Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (rpow_neg_mul_one_div_tendsto_one hp.one_le hη) hle

/-- **Logarithmic-schedule transfer to `SB #676` (`Q1`):** if
`p ^ (-(c * b / log b)) ≤ normalizedSyracuseDensity p 1 α b r` eventually, then
`feketeKrasikovFloor p α = 1`. -/
theorem log_schedule_implies_fekete_floor_one {p : ℕ} {α c : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hle : ∀ᶠ b : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + b),
      (p : ℝ) ^ (-(c * (b : ℝ) / Real.log (b : ℝ))) ≤ normalizedSyracuseDensity p 1 α b r) :
    feketeKrasikovFloor p α = 1 :=
  eventually_subexp_min_norm_implies_fekete_floor_one hp hp_odd hα
    (Filter.Eventually.of_forall fun _ => Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (rpow_neg_log_schedule_one_div_tendsto_one hp.one_le c) hle

/-- **Unified two-branch minimum bound combining `SB #718` `deeply_cold_vs_mild_parent_exp_tradeoff`.** -/
theorem deeply_cold_vs_mild_parent_min_bound
    {p b d : ℕ} (hp : 1 ≤ p) {ε_td η0 cBulk ε hb hchild : ℝ}
    (hmild : (p : ℝ) ^ (-η0 * (b : ℝ)) ≤ hb →
      ((p : ℝ) ^ (-ε_td)) ^ d * hb ≤ hchild)
    (hcold : hb < (p : ℝ) ^ (-η0 * (b : ℝ)) →
      (cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb ≤ hchild) :
    min ((p : ℝ) ^ (-(ε_td * (d : ℝ) + η0 * (b : ℝ))))
      ((cBulk / 2) * (p : ℝ) ^ (-(ε * (d : ℝ))) * hb) ≤ hchild := by
  rcases deeply_cold_vs_mild_parent_exp_tradeoff hp hmild hcold with h1 | h2
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans h2

/-! ## 3. Six Explicit Non-Vacuity Witnesses (Including `T = 57` Sharpness) -/

/-- Witness 1: Exact reverse-depth partition & `k = 1` vanishing on a constant-sum slice `W_S`. -/
example :
    let W_S : Finset (Fin 3 → ℕ) := {![1, 2, 1], ![2, 1, 1], ![1, 1, 2]}
    let τ : (Fin 3 → ℕ) → ZMod (3 ^ (1 + 1)) := fun w => ((w 0 : ℕ) : ZMod 9)
    revDepthCarryCov 3 1 W_S (fun _ => (1 : ℝ)) τ (addProj 3 1 1) 1 = 0 ∧
    offDiagCarryCov 3 1 W_S (fun _ => (1 : ℝ)) τ (addProj 3 1 1) =
      ∑ k ∈ Finset.Icc 2 3, revDepthCarryCov 3 1 W_S (fun _ => (1 : ℝ)) τ (addProj 3 1 1) k := by
  intro W_S τ
  have hsum : ∀ u ∈ W_S, ∑ j : Fin 3, u j = 4 := fun u hu => by
    simp only [W_S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;> decide
  exact ⟨revDepthCarryCov_one_eq_zero_of_sameSum 3 1 W_S hsum _ τ _,
    offDiagCarryCov_sameSum_eq_sum_revDepth_Icc_two 3 1 W_S hsum _ τ _⟩

/-- Witness 2: Exact `p = 3` (`3/4, 1/4`) and `p = 5` (`5/6, 1/6`) nested-projection convex
combinations with strictly positive weights summing to `1`. -/
example :
    nestedWeightInner 3 1 1 = 3 / 4 ∧ nestedWeightOuter 3 1 1 = 1 / 4 ∧
    nestedWeightInner 5 1 1 = 5 / 6 ∧ nestedWeightOuter 5 1 1 = 1 / 6 ∧
    (0 < nestedWeightInner 3 1 1 ∧ 0 < nestedWeightOuter 3 1 1 ∧
      nestedWeightInner 3 1 1 + nestedWeightOuter 3 1 1 = 1) :=
  ⟨by unfold nestedWeightInner; norm_num, by unfold nestedWeightOuter; norm_num,
   by unfold nestedWeightInner; norm_num, by unfold nestedWeightOuter; norm_num,
   nestedWeights_pos_and_sum_one (p := 3) (d₁ := 1) (d₂ := 1) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Witness 3: Universal `k = 4` same-sum integer cancellation instantiation (`b = 4`). -/
example :
    let u : Fin 4 → ℕ := ![1, 2, 1, 1]
    let v : Fin 4 → ℕ := ![2, 1, 1, 1]
    (syrWordInt 3 u : ℤ) - (syrWordInt 3 v : ℤ) =
      (3 : ℤ) ^ 0 * ∑ t : Fin 3,
        (3 : ℤ) ^ t.val * ((2 : ℤ) ^ suffixSum u ⟨t.val, by omega⟩ -
          (2 : ℤ) ^ suffixSum v ⟨t.val, by omega⟩) := by
  intro u v
  have hsum : ∑ j : Fin 4, u j = ∑ j : Fin 4, v j := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; decide
  have h := syrWordInt_sameSum_lcp_sub_eq 3 (b := 4) (k := 4) (by norm_num) (by norm_num) hsum
    (fun _ hi => by omega)
  exact h.trans (by congr 1)

/-- Witness 4: Sharpened `p = 3` (`T = 55`, `T = 56`) and `p = 5` (`T = 501`, `T = 502`)
positive-entry diagonal zero-collision witnesses. -/
example :
    (let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 55 1 1) ≠
       syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 55 54 1)) ∧
    (let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 56 2 1) ≠
       syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 56 55 1)) ∧
    (let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
     syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 501 1 1) ≠
       syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 501 500 1)) ∧
    (let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
     syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 502 2 1) ≠
       syrPrefixRes 5 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 502 501 1)) :=
  ⟨sameSumLast3_diag_zero_collision_p3_55 (b := 3) (e := 1) (T := 55) (A₁ := 1) (A₂ := 54) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
   sameSumLast3_diag_strict_pos_zero_collision_p3_56 (b := 3) (e := 1) (T := 56) (A₁ := 2) (A₂ := 55) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
   sameSumLast3_diag_zero_collision_p5_501 (b := 3) (e := 1) (T := 501) (A₁ := 1) (A₂ := 500) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
   sameSumLast3_diag_strict_pos_zero_collision_p5_502 (b := 3) (e := 1) (T := 502) (A₁ := 2) (A₂ := 501) (a := 1)
      (by norm_num) (by norm_num) (by norm_num) ![1, 1, 1] (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Witness 5: Sharpness collision at `T = 57` (`a = 1, A₁ = 2, A₂ = 56`, digits `(55, 1, 1)`
and `(1, 55, 1)` all strictly positive). -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∀ j : Fin 3, 1 ≤ sameSumLast3Word (by norm_num) ![1, 1, 1] 57 2 1 j) ∧
    (∀ j : Fin 3, 1 ≤ sameSumLast3Word (by norm_num) ![1, 1, 1] 57 56 1 j) ∧
    syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 57 2 1) =
      syrPrefixRes 3 (by norm_num) 3 4 (sameSumLast3Word (by norm_num) ![1, 1, 1] 57 56 1) :=
  ⟨fun j => by fin_cases j <;> simp [sameSumLast3Word],
   fun j => by fin_cases j <;> simp [sameSumLast3Word],
   sameSumLast3_diag_collision_sharp_p3_57 (by norm_num) ![1, 1, 1]⟩

/-- Witness 6: Concrete sub-exponential log-schedule limit at `p = 3, c = 1` and unified
two-branch minimum bound. -/
example :
    Tendsto (fun b : ℕ => ((3 : ℝ) ^ (-(1 * (b : ℝ) / Real.log (b : ℝ)))) ^ ((1 : ℝ) / (b : ℝ)))
      atTop (nhds 1) ∧
    (3 : ℝ) ^ (-(1 / 5 : ℝ)) < 1 :=
  ⟨rpow_neg_log_schedule_one_div_tendsto_one (p := 3) (by norm_num) 1,
   Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

/-! ## 4. Principal Theorem (`SB #719`) -/

/-- **Principal Theorem (`SB #719`, `KrasikovReverseDepthPartitionAndSubexpThresholdCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`). -/
theorem krasikov_reverse_depth_partition_and_subexp_threshold_core :
    (∀ {b : ℕ} {G H : Type*} (p d : ℕ) (W_I : Finset (Fin b → ℕ)) (w : (Fin b → ℕ) → ℝ)
      (τ : (Fin b → ℕ) → G) (π : G → H),
      offDiagCarryCov p d W_I w τ π = ∑ k ∈ Finset.Icc 1 b, revDepthCarryCov p d W_I w τ π k ∧
      carryCovRatio p d W_I w τ π = ∑ k ∈ Finset.Icc 1 b, revDepthCarryCovRatio p d W_I w τ π k) ∧
    (∀ {b S : ℕ} {G H : Type*} (p d : ℕ) (W_S : Finset (Fin b → ℕ)),
      (∀ u ∈ W_S, ∑ j : Fin b, u j = S) →
      ∀ (w : (Fin b → ℕ) → ℝ) (τ : (Fin b → ℕ) → G) (π : G → H),
      revDepthCarryCov p d W_S w τ π 1 = 0 ∧
      offDiagCarryCov p d W_S w τ π = ∑ k ∈ Finset.Icc 2 b, revDepthCarryCov p d W_S w τ π k ∧
      carryCovRatio p d W_S w τ π = ∑ k ∈ Finset.Icc 2 b, revDepthCarryCovRatio p d W_S w τ π k) ∧
    (∀ {W G₁ G₂ H : Type*} {p d₁ d₂ : ℕ}, 2 ≤ p → 1 ≤ d₁ → 1 ≤ d₂ →
      ∀ (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H),
      (0 < nestedWeightInner p d₁ d₂ ∧ 0 < nestedWeightOuter p d₁ d₂ ∧
        nestedWeightInner p d₁ d₂ + nestedWeightOuter p d₁ d₂ = 1) ∧
      carryCovRatio p (d₁ + d₂) W_I w τ (π₀ ∘ π₁) =
        nestedWeightInner p d₁ d₂ * carryCovRatio p d₂ W_I w τ π₁ +
          nestedWeightOuter p d₁ d₂ * carryCovRatio p d₁ W_I w (π₁ ∘ τ) π₀) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b k e : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b),
      ∀ {u v : Fin b → ℕ}, (∑ j : Fin b, u j = ∑ j : Fin b, v j) →
      (∀ i : Fin b, i.val < b - k → u i = v i) →
      (syrPrefixRes p hp2 b (b + e) u = syrPrefixRes p hp2 b (b + e) v ↔
        (p : ℤ) ^ (k + e) ∣ ∑ t : Fin (k - 1),
          (p : ℤ) ^ t.val *
            ((2 : ℤ) ^ suffixSum u ⟨b - k + t.val, by have := t.isLt; omega⟩ -
             (2 : ℤ) ^ suffixSum v ⟨b - k + t.val, by have := t.isLt; omega⟩))) ∧
    ((∀ {b e T A₁ A₂ a : ℕ} (hb : 3 ≤ b), 1 ≤ e → T ≤ 56 → ∀ (u₀ : Fin b → ℕ),
        1 ≤ a → a < A₁ → A₁ < T → a < A₂ → A₂ < T → A₁ ≠ A₂ →
        let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₁ a) ≠
          syrPrefixRes 3 (by norm_num) b (b + e) (sameSumLast3Word hb u₀ T A₂ a)) ∧
      (∀ {b : ℕ} (hb : 3 ≤ b) (u₀ : Fin b → ℕ),
        let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        syrPrefixRes 3 (by norm_num) b (b + 1) (sameSumLast3Word hb u₀ 57 2 1) =
          syrPrefixRes 3 (by norm_num) b (b + 1) (sameSumLast3Word hb u₀ 57 56 1))) ∧
    ((∀ {p : ℕ} {α η0 : ℝ}, p.Prime → p % 2 = 1 → 0 < α →
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
          (p : ℝ) ^ (-η0 * (M : ℝ)) ≤ normalizedSyracuseDensity p 1 α M r) →
        (p : ℝ) ^ (-η0) ≤ feketeKrasikovFloor p α) ∧
      (∀ {p : ℕ} {α : ℝ} {η : ℕ → ℝ}, p.Prime → p % 2 = 1 → 0 < α →
        Tendsto η atTop (nhds 0) →
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
          (p : ℝ) ^ (-η M * (M : ℝ)) ≤ normalizedSyracuseDensity p 1 α M r) →
        feketeKrasikovFloor p α = 1)) :=
  ⟨fun p d W_I w τ π =>
      ⟨offDiagCarryCov_eq_sum_revDepth p d W_I w τ π,
       carryCovRatio_eq_sum_revDepth p d W_I w τ π⟩,
    fun p d W_S hsum w τ π =>
      ⟨revDepthCarryCov_one_eq_zero_of_sameSum p d W_S hsum w τ π,
       offDiagCarryCov_sameSum_eq_sum_revDepth_Icc_two p d W_S hsum w τ π,
       carryCovRatio_sameSum_eq_sum_revDepth_Icc_two p d W_S hsum w τ π⟩,
    fun hp hd₁ hd₂ W_I w τ π₁ π₀ =>
      ⟨nestedWeights_pos_and_sum_one hp hd₁ hd₂,
       carryCovRatio_nested_convex_comb hp hd₁ hd₂ W_I w τ π₁ π₀⟩,
    fun {_} _ hp2 {_ _ _} hk2 hkb {_ _} hsum hpre =>
      syrPrefixRes_sameSum_lcp_eq_iff_dvd hp2 hk2 hkb hsum hpre,
    ⟨fun hb he hT u₀ ha h1 h1T h2 h2T hne =>
        sameSumLast3_diag_strict_pos_zero_collision_p3_56 hb he hT u₀ ha h1 h1T h2 h2T hne,
     fun hb u₀ => sameSumLast3_diag_collision_sharp_p3_57 hb u₀⟩,
    ⟨fun hp hodd hα hle => fixed_eta0_le_feketeKrasikovFloor hp hodd hα hle,
     fun hp hodd hα hη hle => vanishing_eta_implies_fekete_floor_one hp hodd hα hη hle⟩⟩

end CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore

/- APAF Bioinformatics | KrasikovReverseDepthPartitionAndSubexpThresholdCore.lean | Approved | 2026-12-28 -/
