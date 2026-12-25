/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore
import CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/-!
# Truncated-Geometric Kernel Laws & Closed-Form Row Entropy (`#667` Base 1)

Theorems 1a--1d for Wall 3 Milestone `#667`
(`KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore`), proving unconditionally across
all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1` (including dead cosets and Wieferich primes;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 1a:** Exact truncated-geometric kernel formula `Q_B(w, r) = geomKernelP p (B+1) α i`
   on the `div2PowP`-orbit of `oddChildModP p c (B+1) w` and `0` outside.
2. **Theorem 1b:** Exact truncated-geometric kernel formula `M_B^{rev}(w, u) = geomKernelP p B α j`
   on the `div2PowP`-orbit of `oddChildModP p c (B+1) w % p^B` and `0` outside.
3. **Theorem 1c:** Exact fibre-share formula `θ_σ(w, u)` in terms of `i / d_B`, and wrapped-lift
   lower bound `d_B * α * log 2 ≤ log(1 / θ_σ(w, u))` whenever `d_B ≤ i`.
4. **Theorem 1d:** Exact closed-form entropy of `geomKernelP`, strict ceiling
   `geomKernelEntropy p k α < geomInfEntropy α`, and row-entropy constancy
   `doobRevProjRowEntropy p c α B w = geomKernelEntropy p B α`.
-/

namespace CollatzAnalytic.KrasikovDoobGeometricKernelBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobAdjointRevProjBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-! ## 1. Definitions: `doobStepIndex`, `geomKernelEntropy`, `geomInfEntropy`, `doobRevProjRowEntropy` -/

/-- Constructive unique step index `i ∈ [0, twoOrderP p k)` with `div2PowP p k i (oddChildModP p c k w) = r`. -/
def doobStepIndex (p : ℕ) (c : ℤ) (k w r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (twoOrderP p k),
    if div2PowP p k i (oddChildModP p c k w) = r then i else 0

/-- Shannon entropy of the truncated geometric kernel `geomKernelP p k α`. -/
def geomKernelEntropy (p k : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (twoOrderP p k), Real.negMulLog (geomKernelP p k α j)

/-- Infinite-order geometric kernel entropy `H_∞(α) = (2^{-α} α log 2)/(1 - 2^{-α}) - log(1 - 2^{-α})`. -/
def geomInfEntropy (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-α) * (α * Real.log 2)) / (1 - (2 : ℝ) ^ (-α)) - Real.log (1 - (2 : ℝ) ^ (-α))

/-- Shannon entropy of row `w` of the reverse-projection kernel `M_B^{rev}`. -/
def doobRevProjRowEntropy (p : ℕ) (c : ℤ) (α : ℝ) (B w : ℕ) : ℝ :=
  ∑ u ∈ coprimeModP p B, Real.negMulLog (doobRevProjKernel p c α B w u)

/-! ## 2. Order, Orbit, & `div2PowP` Periodicity Helpers -/

lemma rpow_neg_nat_mul_eq_pow (α : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

lemma oddChildModP_mem_coprimeModP {p k w : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) :
    oddChildModP p c k w ∈ coprimeModP p k := by
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hck := oddChildModP_cast_eq c hp w (k := k)
  have hlt : oddChildModP p c k w < p ^ k := by
    have : (oddChildModP p c k w : ℤ) < ((p ^ k : ℕ) : ℤ) := by
      rw [hck]; exact Int.emod_lt_of_pos _ hpos
    exact_mod_cast this
  refine coprimeModP_mem_iff.mpr ⟨hlt, ?_⟩
  intro hmod
  have hdv : (p : ℤ) ∣ (oddChildModP p c k w : ℤ) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  have hdv_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hcong : (2 : ℤ) * (oddChildModP p c k w : ℤ) ≡ (p : ℤ) * (w : ℤ) + c [ZMOD (p : ℤ)] := by
    have h1 : (oddChildModP p c k w : ℤ) ≡
        ((p : ℤ) * (w : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [hck]; exact Int.mod_modEq _ _
    have hm := (h1.mul_left 2).of_dvd hdv_pk
    have hr : (2 : ℤ) * (((p : ℤ) * (w : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) ≡
        (p : ℤ) * (w : ℤ) + c [ZMOD (p : ℤ)] := by
      rw [show (2 : ℤ) * (((p : ℤ) * (w : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
          ((p : ℤ) * (w : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (w : ℤ) + c) by
        rw [mul_left_comm, h2k]; ring]
      rcases hdv_pk with ⟨t, ht⟩
      exact Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (w : ℤ) + c) * t, by rw [ht]; ring⟩
    exact hm.trans hr
  rcases Int.modEq_iff_dvd.mp hcong with ⟨q, hq⟩
  exact hc ⟨2 * (oddChildModP p c k w : ℤ) / (p : ℤ) - (w : ℤ) + q, by
    rcases hdv with ⟨s, hs⟩
    rw [hs, mul_left_comm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
    linarith⟩

lemma twoOrderP_dvd_succ {p B : ℕ} (_hp : p.Prime) :
    twoOrderP p B ∣ twoOrderP p (B + 1) := by
  unfold twoOrderP
  refine orderOf_dvd_of_pow_eq_one ?_
  have hc := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ B)) (ZMod (p ^ B)))
    (pow_orderOf_eq_one (2 : ZMod (p ^ (B + 1))))
  rw [map_pow, map_one,
      show (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ B)) (ZMod (p ^ B)))
        (2 : ZMod (p ^ (B + 1))) = (2 : ZMod (p ^ B)) from map_ofNat _ 2] at hc
  exact hc

lemma mul2PowP_add_mul_twoOrderP {p k t i r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hr : r ∈ coprimeModP p k) :
    mul2PowP p k (t * twoOrderP p k + i) r = mul2PowP p k i r := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep : mul2PowP p k (twoOrderP p k + (t * twoOrderP p k + i)) r =
          mul2PowP p k (t * twoOrderP p k + i) r := by
        have h1 : mul2PowP p k (twoOrderP p k + (t * twoOrderP p k + i)) r =
            mul2PowP p k (twoOrderP p k) (mul2PowP p k (t * twoOrderP p k + i) r) := by
          unfold mul2PowP; rw [pow_add, mul_assoc, Nat.mul_mod_mod]
        rw [h1]
        exact mul2PowP_eq_self_of_pow_one hp (mul2PowP_mem hp hp_odd hk hr)
          (pow_orderOf_eq_one (2 : ZMod (p ^ k)))
      rw [show (t + 1) * twoOrderP p k + i = twoOrderP p k + (t * twoOrderP p k + i) by ring, hstep, ih]

lemma div2PowP_add_mul_twoOrderP {p k t i s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hs : s ∈ coprimeModP p k) :
    div2PowP p k (t * twoOrderP p k + i) s = div2PowP p k i s := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [show (t + 1) * twoOrderP p k + i = (t * twoOrderP p k + i) + twoOrderP p k by ring,
          ← div2PowP_add, div2PowP_twoOrderP hp hp_odd hk hs, ih]

lemma div2PowP_injOn_range_twoOrderP {p k s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hs : s ∈ coprimeModP p k) :
    Set.InjOn (fun j => div2PowP p k j s) (Finset.range (twoOrderP p k)) := by
  intro i hi j hj hij
  have hstep := congrArg (mul2PowP p k (i + j)) hij
  have hmul : ∀ a b : ℕ, mul2PowP p k (a + b) (div2PowP p k a s) = mul2PowP p k b s := fun a b => by
    unfold mul2PowP
    calc (2 ^ (a + b) * div2PowP p k a s) % p ^ k
        = (2 ^ b * (2 ^ a * div2PowP p k a s)) % p ^ k := by rw [pow_add]; ring_nf
      _ = (2 ^ b * ((2 ^ a * div2PowP p k a s) % p ^ k)) % p ^ k := by rw [Nat.mul_mod_mod]
      _ = (2 ^ b * s) % p ^ k := by
            rw [show (2 ^ a * div2PowP p k a s) % p ^ k = mul2PowP p k a (div2PowP p k a s) from rfl,
                mul2PowP_div2PowP hp hp_odd hs]
  have h1 := hmul i j
  have h2 : mul2PowP p k (i + j) (div2PowP p k j s) = mul2PowP p k i s := by
    rw [add_comm]; exact hmul j i
  rw [h1, h2] at hstep
  exact mul2PowP_injOn_range_twoOrderP hp hp_odd hk hs hi hj hstep.symm

lemma doobStepIndex_div2PowP_eq {p k w i : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    (hi : i < twoOrderP p k) :
    doobStepIndex p c k w (div2PowP p k i (oddChildModP p c k w)) = i := by
  have hs := oddChildModP_mem_coprimeModP (w := w) hp hp_odd hc hk
  unfold doobStepIndex
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    have he : div2PowP p k j (oddChildModP p c k w) ≠ div2PowP p k i (oddChildModP p c k w) :=
      fun h => hne (div2PowP_injOn_range_twoOrderP hp hp_odd (by omega) hs hj
        (Finset.mem_range.mpr hi) h)
    exact ite_eq_right he
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma doobStepIndex_lt_twoOrderP {p k w r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    (hr : ∃ i < twoOrderP p k, div2PowP p k i (oddChildModP p c k w) = r) :
    doobStepIndex p c k w r < twoOrderP p k ∧
    div2PowP p k (doobStepIndex p c k w r) (oddChildModP p c k w) = r := by
  rcases hr with ⟨i, hi, rfl⟩
  rw [doobStepIndex_div2PowP_eq hp hp_odd hc hk hi]
  exact ⟨hi, rfl⟩

private lemma oddChild_eq_mul2PowP_iff_eq_div2PowP {p k i s r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hs : s ∈ coprimeModP p k) (hr : r ∈ coprimeModP p k) :
    s = mul2PowP p k i r ↔ div2PowP p k i s = r :=
  ⟨fun h => by rw [h]; exact div2PowP_mul2PowP hp hp_odd hr,
   fun h => by have := congrArg (mul2PowP p k i) h; rwa [mul2PowP_div2PowP hp hp_odd hs] at this⟩

private lemma sum_range_mul_split {α : Type*} [AddCommMonoid α] (m d : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (m * d), f k =
      ∑ i ∈ Finset.range d, ∑ t ∈ Finset.range m, f (t * d + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]

/-! ## 3. Theorems 1a--1b: Exact Truncated-Geometric Formulas for `Q_B` and `M_B^{rev}` -/

/-- **Theorem 1a (`doobTimeReversedKernel_eq_geomKernelP`):**
Exact truncated-geometric formula for `Q_B(w, r)` across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`. -/
theorem doobTimeReversedKernel_eq_geomKernelP {p B w r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hr : r ∈ coprimeModP p (B + 1)) :
    doobTimeReversedKernel p c α B w r =
      if ∃ i < twoOrderP p (B + 1), div2PowP p (B + 1) i (oddChildModP p c (B + 1) w) = r
      then geomKernelP p (B + 1) α (doobStepIndex p c (B + 1) w r)
      else 0 := by
  set d := twoOrderP p (B + 1)
  set D := Nat.totient (p ^ (B + 1))
  set q : ℝ := (2 : ℝ) ^ (-α)
  set s := oddChildModP p c (B + 1) w
  have hs : s ∈ coprimeModP p (B + 1) := oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)
  have hd_pos : 1 ≤ d := twoOrderP_pos hp hp_odd (by omega)
  have hdvd : d ∣ D := twoOrderP_dvd_totient hp_odd
  set m := D / d
  have hDm : D = m * d := (Nat.div_mul_cancel hdvd).symm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqd_lt1 : q ^ d < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hqD_lt1 : q ^ D < 1 := by
    have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos (B + 1))
    exact pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hpref : ((p : ℝ) / 2) ^ α / ((p : ℝ) * kirchhoffLamP p α) = 1 - q := by
    unfold kirchhoffLamP
    have hpow_mul : (p : ℝ) * (p : ℝ) ^ (α - 1) = (p : ℝ) ^ α := by
      have h1 : (p : ℝ) * (p : ℝ) ^ (α - 1) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (α - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hp_pos, show (1 : ℝ) + (α - 1) = α by ring]
    rw [Real.div_rpow hp_pos.le (by norm_num), show q = 1 / (2 : ℝ) ^ α by
      dsimp [q]; rw [Real.rpow_neg (by norm_num), one_div]]
    have hden_eq : (p : ℝ) * ((p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) =
        (p : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by rw [← mul_div_assoc, hpow_mul]
    rw [hden_eq]
    field_simp [h2a_pos.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']
  have hrew : doobTimeReversedKernel p c α B w r =
      ((1 - q) / (1 - q ^ D)) *
        ∑ i ∈ Finset.range d,
          (if div2PowP p (B + 1) i s = r then q ^ i else 0) *
            ∑ t ∈ Finset.range m, (q ^ d) ^ t := by
    unfold doobTimeReversedKernel klMatrixCoeff
    change (1 - (2 : ℝ) ^ (-(D : ℝ) * α))⁻¹ *
        (∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-(j : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            (if s = mul2PowP p (B + 1) j r then 1 else 0)) /
        ((p : ℝ) * kirchhoffLamP p α) = _
    simp_rw [rpow_neg_nat_mul_eq_pow]
    rw [hDm, sum_range_mul_split m d]
    have hinner : ∀ i ∈ Finset.range d,
        ∑ t ∈ Finset.range m,
            q ^ (t * d + i) * ((p : ℝ) / 2) ^ α *
              (if s = mul2PowP p (B + 1) (t * d + i) r then 1 else 0) =
          ((p : ℝ) / 2) ^ α *
            ((if div2PowP p (B + 1) i s = r then q ^ i else 0) *
              ∑ t ∈ Finset.range m, (q ^ d) ^ t) := fun i _ => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul2PowP_add_mul_twoOrderP hp hp_odd (by omega) hr, pow_add, pow_mul]
      have hiff := oddChild_eq_mul2PowP_iff_eq_div2PowP (i := i) hp hp_odd hs hr
      by_cases h1 : s = mul2PowP p (B + 1) i r
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]; ring
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    set Ssum := ∑ i ∈ Finset.range d,
        (if div2PowP p (B + 1) i s = r then q ^ i else 0) * ∑ t ∈ Finset.range m, (q ^ d) ^ t
    rw [← hDm]
    calc (1 - q ^ D)⁻¹ * (((p : ℝ) / 2) ^ α * Ssum) / ((p : ℝ) * kirchhoffLamP p α)
        = (((p : ℝ) / 2) ^ α / ((p : ℝ) * kirchhoffLamP p α)) / (1 - q ^ D) * Ssum := by ring
      _ = ((1 - q) / (1 - q ^ D)) * Ssum := by rw [hpref]
  have hgeom : ∑ t ∈ Finset.range m, (q ^ d) ^ t = (1 - q ^ D) / (1 - q ^ d) := by
    rw [geom_sum_eq hqd_lt1.ne, show (q ^ d) ^ m = q ^ D by rw [hDm, ← pow_mul, mul_comm]]
    field_simp [(sub_pos.mpr hqd_lt1).ne', (show q ^ d - 1 ≠ 0 by linarith)]; ring
  rw [hrew, hgeom]
  have hcancel : (1 - q) / (1 - q ^ D) *
      ∑ i ∈ Finset.range d,
        (if div2PowP p (B + 1) i s = r then q ^ i else 0) * ((1 - q ^ D) / (1 - q ^ d)) =
      ∑ i ∈ Finset.range d,
        if div2PowP p (B + 1) i s = r then geomKernelP p (B + 1) α i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold geomKernelP
    rw [rpow_neg_nat_mul_eq_pow, rpow_neg_nat_mul_eq_pow]
    change (1 - q) / (1 - q ^ D) *
        ((if div2PowP p (B + 1) i s = r then q ^ i else 0) * ((1 - q ^ D) / (1 - q ^ d))) =
      if div2PowP p (B + 1) i s = r then (1 - q) / (1 - q ^ d) * q ^ i else 0
    split_ifs
    · field_simp [(sub_pos.mpr hqD_lt1).ne', (sub_pos.mpr hqd_lt1).ne']
    · ring
  rw [hcancel]
  split_ifs with hex
  · obtain ⟨i₀, hi₀, hr_eq⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left hr_eq, ← hr_eq, doobStepIndex_div2PowP_eq hp hp_odd hc (by omega) hi₀]
    · intro j hj hne
      refine ite_eq_right fun hje => hne ?_
      exact div2PowP_injOn_range_twoOrderP hp hp_odd (by omega) hs hj
        (Finset.mem_range.mpr hi₀) (hje.trans hr_eq.symm)
    · intro h; exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (hex i (Finset.mem_range.mp hi))

lemma doobTimeReversedKernel_pos_imp_geomKernelP {p B w r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hr : r ∈ coprimeModP p (B + 1))
    (hpos : 0 < doobTimeReversedKernel p c α B w r) :
    doobStepIndex p c (B + 1) w r < twoOrderP p (B + 1) ∧
    div2PowP p (B + 1) (doobStepIndex p c (B + 1) w r) (oddChildModP p c (B + 1) w) = r ∧
    doobTimeReversedKernel p c α B w r =
      geomKernelP p (B + 1) α (doobStepIndex p c (B + 1) w r) := by
  have heq := doobTimeReversedKernel_eq_geomKernelP (w := w) hp hp_odd hc hB hα hr
  by_cases hex : ∃ i < twoOrderP p (B + 1), div2PowP p (B + 1) i (oddChildModP p c (B + 1) w) = r
  · rw [ite_eq_left hex] at heq
    obtain ⟨hlt, hdiv⟩ := doobStepIndex_lt_twoOrderP hp hp_odd hc (by omega) hex
    exact ⟨hlt, hdiv, heq⟩
  · rw [ite_eq_right hex] at heq; linarith

/-- **Theorem 1b (`doobRevProjKernel_eq_geomKernelP`):**
Exact truncated-geometric formula for `M_B^{rev}(w, u)` across all odd primes (including dead
cosets and Wieferich primes). -/
theorem doobRevProjKernel_eq_geomKernelP {p B w u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (_hu : u ∈ coprimeModP p B) :
    let sB := oddChildModP p c (B + 1) w % p ^ B
    doobRevProjKernel p c α B w u =
      ∑ j ∈ Finset.range (twoOrderP p B),
        if div2PowP p B j sB = u then geomKernelP p B α j else 0 := by
  intro sB
  set dB := twoOrderP p B
  set dB1 := twoOrderP p (B + 1)
  set s := oddChildModP p c (B + 1) w
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hs : s ∈ coprimeModP p (B + 1) := oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)
  have hsB : sB ∈ coprimeModP p B := by
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos B), ?_⟩
    have hm := (coprimeModP_mem_iff.mp hs).2
    rwa [← Nat.mod_mod_of_dvd s (dvd_pow_self p (by omega : B ≠ 0))] at hm
  have hdB_pos : 1 ≤ dB := twoOrderP_pos hp hp_odd hB
  have hdvd : dB ∣ dB1 := twoOrderP_dvd_succ hp
  set qo := dB1 / dB
  have hd_mul : dB1 = qo * dB := (Nat.div_mul_cancel hdvd).symm
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqdB_lt1 : q ^ dB < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hqdB1_lt1 : q ^ dB1 < 1 :=
    pow_lt_one₀ hq_pos.le hq_lt1 (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega)
  have hsum_fib : doobRevProjKernel p c α B w u =
      ∑ i ∈ Finset.range dB1,
        if div2PowP p B i sB = u then geomKernelP p (B + 1) α i else 0 := by
    unfold doobRevProjKernel
    have hrew : ∑ r ∈ liftFiber p B u, doobTimeReversedKernel p c α B w r =
        ∑ r ∈ liftFiber p B u, ∑ i ∈ Finset.range dB1,
          if div2PowP p (B + 1) i s = r then geomKernelP p (B + 1) α i else 0 :=
      Finset.sum_congr rfl fun r hr => by
        rw [doobTimeReversedKernel_eq_geomKernelP hp hp_odd hc hB hα (mem_liftFiber_iff.mp hr).1]
        split_ifs with hex
        · obtain ⟨i₀, hi₀, hr_eq⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · rw [ite_eq_left hr_eq, ← hr_eq, doobStepIndex_div2PowP_eq hp hp_odd hc (by omega) hi₀]
          · intro j hj hne
            exact ite_eq_right fun hje => hne
              (div2PowP_injOn_range_twoOrderP hp hp_odd (by omega) hs hj
                (Finset.mem_range.mpr hi₀) (hje.trans hr_eq.symm))
          · intro h; exact absurd (Finset.mem_range.mpr hi₀) h
        · push Not at hex
          exact (Finset.sum_eq_zero fun i hi => ite_eq_right (hex i (Finset.mem_range.mp hi))).symm
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    set r_i := div2PowP p (B + 1) i s
    have hri_mem : r_i ∈ coprimeModP p (B + 1) := div2PowP_mem hp hp_odd (by omega) hs
    have hri_mod : r_i % p ^ B = div2PowP p B i sB :=
      div2PowP_mod_pow hp hp_odd (Nat.le_succ B)
    by_cases hhit : div2PowP p B i sB = u
    · rw [ite_eq_left hhit, Finset.sum_eq_single r_i]
      · exact ite_eq_left rfl
      · intro r _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot
        exact absurd (mem_liftFiber_iff.mpr ⟨hri_mem, hri_mod.trans hhit⟩) hnot
    · rw [ite_eq_right hhit]
      exact Finset.sum_eq_zero fun r hr => ite_eq_right fun he => hhit (by
        rw [← hri_mod, he, (mem_liftFiber_iff.mp hr).2])
  rw [hsum_fib, hd_mul, sum_range_mul_split qo dB]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ t ∈ Finset.range qo,
      (if div2PowP p B (t * dB + j) sB = u then geomKernelP p (B + 1) α (t * dB + j) else 0) =
      if div2PowP p B j sB = u
      then ((1 - q) / (1 - q ^ dB1)) * q ^ j * (q ^ dB) ^ t
      else 0 := fun t _ => by
    rw [div2PowP_add_mul_twoOrderP hp hp_odd hB hsB]
    unfold geomKernelP
    rw [rpow_neg_nat_mul_eq_pow, rpow_neg_nat_mul_eq_pow, pow_add, pow_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  split_ifs
  · rw [← Finset.mul_sum, geom_sum_eq hqdB_lt1.ne,
        show (q ^ dB) ^ qo = q ^ dB1 by rw [hd_mul, ← pow_mul, mul_comm]]
    unfold geomKernelP; rw [rpow_neg_nat_mul_eq_pow, rpow_neg_nat_mul_eq_pow]
    change (1 - q) / (1 - q ^ dB1) * q ^ j * ((q ^ dB1 - 1) / (q ^ dB - 1)) =
      (1 - q) / (1 - q ^ dB) * q ^ j
    field_simp [(sub_pos.mpr hqdB_lt1).ne', (sub_pos.mpr hqdB1_lt1).ne',
                (show q ^ dB - 1 ≠ 0 by linarith)]
    ring
  · exact Finset.sum_const_zero

lemma doobRevProjKernel_at_orbit_eq_geomKernelP {p B w j : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hj : j < twoOrderP p B) :
    let sB := oddChildModP p c (B + 1) w % p ^ B
    doobRevProjKernel p c α B w (div2PowP p B j sB) = geomKernelP p B α j := by
  intro sB
  have hs : oddChildModP p c (B + 1) w ∈ coprimeModP p (B + 1) :=
    oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)
  have hsB : sB ∈ coprimeModP p B := by
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos B), ?_⟩
    have hm := (coprimeModP_mem_iff.mp hs).2
    rwa [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : B ≠ 0))] at hm
  rw [doobRevProjKernel_eq_geomKernelP hp hp_odd hc hB hα (div2PowP_mem hp hp_odd hB hsB)]
  rw [Finset.sum_eq_single j]
  · simp [sB]
  · intro i hi hne
    exact ite_eq_right fun he => hne (div2PowP_injOn_range_twoOrderP hp hp_odd hB hsB hi
      (Finset.mem_range.mpr hj) he)
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-! ## 4. Theorem 1c: Exact Fibre-Share Formula & Wrapped-Lift Lower Bound -/

/-- **Theorem 1c (`policyFiberShare_eq_wrapped_geom` & `wrapped_lift_neg_log_fiberShare_ge`):**
Exact wrapped-lift geometric formula for `θ_σ(w, u)` and its `d_B * α * log 2` penalty floor. -/
theorem policyFiberShare_eq_wrapped_geom {p B w u : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hu : u ∈ coprimeModP p B)
    (hpos : 0 < doobTimeReversedKernel p c α B w (σ u)) :
    let dB := twoOrderP p B
    let dB1 := twoOrderP p (B + 1)
    let i := doobStepIndex p c (B + 1) w (σ u)
    policyFiberShare p c α B σ w u =
      ((1 - (2 : ℝ) ^ (-(dB : ℝ) * α)) / (1 - (2 : ℝ) ^ (-(dB1 : ℝ) * α))) *
        (2 : ℝ) ^ (-(((i / dB : ℕ) : ℝ) * (dB : ℝ) * α)) := by
  intro dB dB1 i
  have hσ_mem := mem_liftFiber_iff.mp (hpol u hu)
  obtain ⟨_, hdiv, hQ_eq⟩ := doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα hσ_mem.1 hpos
  have hs : oddChildModP p c (B + 1) w ∈ coprimeModP p (B + 1) :=
    oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)
  have hsB : oddChildModP p c (B + 1) w % p ^ B ∈ coprimeModP p B := by
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos B), ?_⟩
    have hm := (coprimeModP_mem_iff.mp hs).2
    rwa [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : B ≠ 0))] at hm
  set j := i % dB
  have hj_lt : j < dB := Nat.mod_lt i (twoOrderP_pos hp hp_odd hB)
  have hu_eq : u = div2PowP p B j (oddChildModP p c (B + 1) w % p ^ B) := by
    rw [← hσ_mem.2, ← hdiv, div2PowP_mod_pow hp hp_odd (Nat.le_succ B)]
    have hsplit : i = (i / dB) * dB + j := by
      have := Nat.div_add_mod i dB; dsimp only [j]; linarith
    change div2PowP p B i (oddChildModP p c (B + 1) w % p ^ B) = _
    rw [hsplit]
    exact div2PowP_add_mul_twoOrderP hp hp_odd hB hsB
  have hM_eq : doobRevProjKernel p c α B w u = geomKernelP p B α j := by
    rw [hu_eq]; exact doobRevProjKernel_at_orbit_eq_geomKernelP hp hp_odd hc hB hα hj_lt
  have hM_pos : 0 < doobRevProjKernel p c α B w u := by
    rw [hM_eq]; exact geomKernelP_pos hp hp_odd hB hα j
  unfold policyFiberShare
  rw [ite_eq_right hM_pos.ne', hQ_eq, hM_eq]
  unfold geomKernelP
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq_lt1).ne'
  have h1qdB : 1 - q ^ dB ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by have := twoOrderP_pos hp hp_odd hB; omega))).ne'
  have h1qdB1 : 1 - q ^ dB1 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))).ne'
  have hsplit_i : i = (i / dB) * dB + j := by
    have := Nat.div_add_mod i dB; dsimp only [j]; linarith
  have hpow_i : (2 : ℝ) ^ (-(i : ℝ) * α) = q ^ ((i / dB) * dB) * q ^ j := by
    rw [rpow_neg_nat_mul_eq_pow]
    change q ^ i = q ^ ((i / dB) * dB) * q ^ j
    conv_lhs => rw [hsplit_i]
    rw [pow_add]
  have hpow_wrap : (2 : ℝ) ^ (-(((i / dB : ℕ) : ℝ) * (dB : ℝ) * α)) = q ^ ((i / dB) * dB) := by
    rw [show q ^ ((i / dB) * dB) = (2 : ℝ) ^ (-(((i / dB) * dB : ℕ) : ℝ) * α) from
      (rpow_neg_nat_mul_eq_pow α ((i / dB) * dB)).symm]
    congr 1; push_cast; ring
  rw [rpow_neg_nat_mul_eq_pow (j := dB1), rpow_neg_nat_mul_eq_pow (j := dB),
      hpow_i, rpow_neg_nat_mul_eq_pow (j := j), hpow_wrap]
  change (1 - q) / (1 - q ^ dB1) * (q ^ ((i / dB) * dB) * q ^ j) / ((1 - q) / (1 - q ^ dB) * q ^ j) =
    (1 - q ^ dB) / (1 - q ^ dB1) * q ^ ((i / dB) * dB)
  field_simp [h1q, h1qdB, h1qdB1, (pow_pos hq_pos j).ne']

lemma wrapped_lift_neg_log_fiberShare_ge {p B w u : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hu : u ∈ coprimeModP p B)
    (hpos : 0 < doobTimeReversedKernel p c α B w (σ u))
    (hwrap : twoOrderP p B ≤ doobStepIndex p c (B + 1) w (σ u)) :
    (twoOrderP p B : ℝ) * α * Real.log 2 ≤
      Real.log (1 / policyFiberShare p c α B σ w u) := by
  have hf := policyFiberShare_eq_wrapped_geom hp hp_odd hc hB hα hpol hu hpos
  set dB := twoOrderP p B
  set dB1 := twoOrderP p (B + 1)
  set i := doobStepIndex p c (B + 1) w (σ u)
  have hdB_le_dB1 : dB ≤ dB1 := Nat.le_of_dvd (twoOrderP_pos hp hp_odd (by omega)) (twoOrderP_dvd_succ hp)
  have h1_le_div : 1 ≤ i / dB := Nat.div_pos hwrap (twoOrderP_pos hp hp_odd hB)
  have hratio_le : (1 - (2 : ℝ) ^ (-(dB : ℝ) * α)) / (1 - (2 : ℝ) ^ (-(dB1 : ℝ) * α)) ≤ 1 := by
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(dB1 : ℝ) * α) := by
      rw [rpow_neg_nat_mul_eq_pow]
      exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
        (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))
    refine (div_le_one hden_pos).mpr ?_
    have hpow : (2 : ℝ) ^ (-(dB1 : ℝ) * α) ≤ (2 : ℝ) ^ (-(dB : ℝ) * α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (dB : ℝ) ≤ (dB1 : ℝ) := by exact_mod_cast hdB_le_dB1
        nlinarith)
    linarith
  have hpow_le : (2 : ℝ) ^ (-(((i / dB : ℕ) : ℝ) * (dB : ℝ) * α)) ≤ (2 : ℝ) ^ (-(dB : ℝ) * α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h1 : (1 : ℝ) ≤ ((i / dB : ℕ) : ℝ) := by exact_mod_cast h1_le_div
      have hmul : (dB : ℝ) ≤ ((i / dB : ℕ) : ℝ) * (dB : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
      nlinarith)
  have hθ_le : policyFiberShare p c α B σ w u ≤ (2 : ℝ) ^ (-(dB : ℝ) * α) := by
    rw [hf]
    exact (mul_le_mul hratio_le hpow_le (Real.rpow_pos_of_pos (by norm_num) _).le zero_le_one).trans_eq
      (one_mul _)
  have hθ_pos : 0 < policyFiberShare p c α B σ w u := by
    rw [hf]
    have hnum_pos : 0 < 1 - (2 : ℝ) ^ (-(dB : ℝ) * α) := by
      rw [rpow_neg_nat_mul_eq_pow]
      exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
        (by have := twoOrderP_pos hp hp_odd hB; omega))
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(dB1 : ℝ) * α) := by
      rw [rpow_neg_nat_mul_eq_pow]
      exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
        (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))
    exact mul_pos (div_pos hnum_pos hden_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  have hinv_le : (2 : ℝ) ^ ((dB : ℝ) * α) ≤ 1 / policyFiberShare p c α B σ w u := by
    have heq : (2 : ℝ) ^ ((dB : ℝ) * α) = 1 / (2 : ℝ) ^ (-(dB : ℝ) * α) := by
      rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [heq]
    exact one_div_le_one_div_of_le hθ_pos hθ_le
  calc (dB : ℝ) * α * Real.log 2
      = Real.log ((2 : ℝ) ^ ((dB : ℝ) * α)) := (Real.log_rpow (by norm_num) _).symm
    _ ≤ Real.log (1 / policyFiberShare p c α B σ w u) :=
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hinv_le

/-! ## 5. Theorem 1d: Exact Closed-Form Row Entropy & `geomInfEntropy` Ceiling -/

lemma arith_geom_sum_eq (q : ℝ) (hq : q ≠ 1) :
    ∀ d : ℕ,
      (1 - q) * ∑ j ∈ Finset.range d, (j : ℝ) * q ^ j =
        q * (1 - q ^ d) / (1 - q) - (d : ℝ) * q ^ d
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, mul_add, arith_geom_sum_eq q hq d]
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      rw [pow_succ]; push_cast; field_simp [h1q]; ring

/-- **Theorem 1d (`geomKernelEntropy_closed_form`):**
Exact closed-form entropy of `geomKernelP p k α` for all odd primes `p`, `k ≥ 1`, `α > 0`. -/
theorem geomKernelEntropy_closed_form {p k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) :
    geomKernelEntropy p k α =
      geomInfEntropy α +
        Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α)) -
        ((twoOrderP p k : ℝ) * (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α) /
          (1 - (2 : ℝ) ^ (-(twoOrderP p k : ℝ) * α))) * (α * Real.log 2) := by
  set d := twoOrderP p k
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hd : 1 ≤ d := twoOrderP_pos hp hp_odd hk
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have h1qd_pos : 0 < 1 - q ^ d := sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by omega))
  have hC_pos : 0 < (1 - q) / (1 - q ^ d) := div_pos h1q_pos h1qd_pos
  have hmean_j : ∑ j ∈ Finset.range d, geomKernelP p k α j * (j : ℝ) =
      q / (1 - q) - (d : ℝ) * q ^ d / (1 - q ^ d) := by
    have h1 : ∑ j ∈ Finset.range d, geomKernelP p k α j * (j : ℝ) =
        ((1 - q) / (1 - q ^ d)) * ∑ j ∈ Finset.range d, (j : ℝ) * q ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      unfold geomKernelP; rw [rpow_neg_nat_mul_eq_pow, rpow_neg_nat_mul_eq_pow]; ring
    have hag := arith_geom_sum_eq q hq_lt1.ne d
    rw [h1, div_mul_eq_mul_div, hag]
    field_simp [h1q_pos.ne', h1qd_pos.ne']
  have hsum1 : ∑ j ∈ Finset.range d, geomKernelP p k α j = 1 := geomKernelP_sum_one hp hp_odd hk hα
  unfold geomKernelEntropy
  have hterm : ∀ j ∈ Finset.range d,
      Real.negMulLog (geomKernelP p k α j) =
        geomKernelP p k α j * (-(Real.log ((1 - q) / (1 - q ^ d)))) +
          (geomKernelP p k α j * (j : ℝ)) * (α * Real.log 2) := fun j _ => by
    have hgp := geomKernelP_pos hp hp_odd hk hα j
    unfold Real.negMulLog
    have hlog : Real.log (geomKernelP p k α j) =
        Real.log ((1 - q) / (1 - q ^ d)) - (j : ℝ) * (α * Real.log 2) := by
      unfold geomKernelP
      rw [rpow_neg_nat_mul_eq_pow (j := d), Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_rpow (by norm_num)]
      ring
    rw [hlog]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hsum1, one_mul, hmean_j, Real.log_div h1q_pos.ne' h1qd_pos.ne']
  unfold geomInfEntropy
  change -(Real.log (1 - q) - Real.log (1 - q ^ d)) +
      (q / (1 - q) - (d : ℝ) * q ^ d / (1 - q ^ d)) * (α * Real.log 2) =
    (q * (α * Real.log 2)) / (1 - q) - Real.log (1 - q) +
      Real.log (1 - (2 : ℝ) ^ (-(d : ℝ) * α)) -
      ((d : ℝ) * (2 : ℝ) ^ (-(d : ℝ) * α) / (1 - (2 : ℝ) ^ (-(d : ℝ) * α))) * (α * Real.log 2)
  rw [show (2 : ℝ) ^ (-(d : ℝ) * α) = q ^ d from rpow_neg_nat_mul_eq_pow α d]
  field_simp [h1q_pos.ne', h1qd_pos.ne']; ring

theorem geomKernelEntropy_lt_geomInfEntropy {p k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) :
    geomKernelEntropy p k α < geomInfEntropy α := by
  rw [geomKernelEntropy_closed_form hp hp_odd hk hα]
  set d := twoOrderP p k
  set x : ℝ := (2 : ℝ) ^ (-(d : ℝ) * α)
  have hd : 1 ≤ d := twoOrderP_pos hp hp_odd hk
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx_lt1 : x < 1 := by
    rw [show x = ((2 : ℝ) ^ (-α)) ^ d from rpow_neg_nat_mul_eq_pow α d]
    exact pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) (by omega)
  have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx_lt1) (by linarith)
  have htail_pos : 0 < ((d : ℝ) * x / (1 - x)) * (α * Real.log 2) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

theorem doobRevProjRowEntropy_eq_geomKernelEntropy {p B w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    doobRevProjRowEntropy p c α B w = geomKernelEntropy p B α := by
  set sB := oddChildModP p c (B + 1) w % p ^ B
  have hs : oddChildModP p c (B + 1) w ∈ coprimeModP p (B + 1) :=
    oddChildModP_mem_coprimeModP hp hp_odd hc (by omega)
  have hsB : sB ∈ coprimeModP p B := by
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos B), ?_⟩
    have hm := (coprimeModP_mem_iff.mp hs).2
    rwa [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : B ≠ 0))] at hm
  set orb := (Finset.range (twoOrderP p B)).image (fun j => div2PowP p B j sB)
  have hsub : orb ⊆ coprimeModP p B := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    exact div2PowP_mem hp hp_odd hB hsB
  have hzero : ∀ u ∈ coprimeModP p B \ orb,
      Real.negMulLog (doobRevProjKernel p c α B w u) = 0 := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hum, hnot⟩
    have hM0 : doobRevProjKernel p c α B w u = 0 := by
      rw [doobRevProjKernel_eq_geomKernelP hp hp_odd hc hB hα hum]
      refine Finset.sum_eq_zero fun j hj => ite_eq_right fun he => hnot ?_
      exact Finset.mem_image.mpr ⟨j, hj, he⟩
    rw [hM0, Real.negMulLog_zero]
  unfold doobRevProjRowEntropy geomKernelEntropy
  have hsplit := Finset.sum_sdiff hsub (f := fun u => Real.negMulLog (doobRevProjKernel p c α B w u))
  rw [Finset.sum_eq_zero hzero, zero_add] at hsplit
  rw [← hsplit, Finset.sum_image (div2PowP_injOn_range_twoOrderP hp hp_odd hB hsB)]
  exact Finset.sum_congr rfl fun j hj =>
    congrArg Real.negMulLog (doobRevProjKernel_at_orbit_eq_geomKernelP hp hp_odd hc hB hα
      (Finset.mem_range.mp hj))

end

end CollatzAnalytic.KrasikovDoobGeometricKernelBase

-- APAF Bioinformatics | KrasikovDoobGeometricKernelBase.lean | Approved | 2026-12-25
