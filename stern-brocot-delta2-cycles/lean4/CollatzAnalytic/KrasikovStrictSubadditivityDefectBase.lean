/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CollatzAnalytic.KrasikovBellmanPowerScalingCore
import CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
import CollatzAnalytic.KrasikovKahanePeyriereFreezingBase

/-!
# Exact Two-Map Subadditivity Defect & Two-Root Phase Bracketing (`#654` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) structural identities bypassing `DE-0380`:

1. `klCycleSum_two_map_recurrence`: Euler's theorem cancels `(1 - 2^{-D α})⁻¹` identically,
   yielding the exact two-map recurrence for `klCycleSum` across all odd primes `p ≥ 3`.
2. `rpowDefect` and `rpowDefectPhi`: exact non-negative subadditivity defect for `0 < t ≤ 1`
   and strict positivity for `0 < t < 1, x > 0`.
3. `twoMapEigenmeasure_rpow_defect_identity` and `twoMapEigenmeasure_rpow_defect_telescope`:
   exact zero-loss conservation law pairing `klCycleSum` at `α₂` with ANY exact projective
   two-map eigenmeasure `(σ, μ₁)` at `α₁ < α₂` (`t = α₁ / α₂`).
4. `kirchhoffLamP_two_root_kp_bracketing`: every odd prime `p ≥ 3` has two roots of
   `kirchhoffLamP p s = 1` strictly bracketing `α_KP(p)` (`(1, 2)` for `p = 3`; `(s_*(p), 1)`
   for `p ≥ 5`).
-/

namespace CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanPowerScalingBase
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase

/-! ## 1. Exact Euler-Theorem Two-Map Recurrence for `klCycleSum` -/

private lemma mul2PowP_zero_loc {p k r : ℕ} (_hp : p.Prime) (hr : r ∈ coprimeModP p k) :
    mul2PowP p k 0 r = r := by
  unfold mul2PowP
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]

lemma mul2PowP_step_loc {p k j r : ℕ} :
    mul2PowP p k j (mul2PowP p k 1 r) = mul2PowP p k (j + 1) r := by
  unfold mul2PowP
  rw [Nat.mul_mod (2 ^ j), Nat.mod_mod, ← Nat.mul_mod, pow_one, ← mul_assoc, ← pow_succ]

lemma mul2PowP_one_step_loc {p k j r : ℕ} :
    mul2PowP p k 1 (mul2PowP p k j r) = mul2PowP p k (j + 1) r := by
  unfold mul2PowP
  rw [pow_one, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ']

lemma mul2PowP_totient_loc {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : mul2PowP p k (Nat.totient (p ^ k)) r = r := by
  have h := congrArg (mul2PowP p k (Nat.totient (p ^ k))) (div2PowP_totient hp hp_odd hr)
  rw [mul2PowP_div2PowP hp hp_odd hr] at h
  exact h.symm

lemma sum_mul2_reindex_on {p k : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k)
    (hS_sub : S ⊆ coprimeModP p k)
    (hS_mul : ∀ r ∈ S, mul2PowP p k 1 r ∈ S)
    (hS_div : ∀ r ∈ S, div2PowP p k 1 r ∈ S) :
    ∑ r ∈ S, F (mul2PowP p k 1 r) = ∑ r ∈ S, F r := by
  refine Finset.sum_bij (fun r _ => mul2PowP p k 1 r) hS_mul ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h := congrArg (div2PowP p k 1) heq
    rwa [div2PowP_mul2PowP hp hp_odd (hS_sub hr₁), div2PowP_mul2PowP hp hp_odd (hS_sub hr₂)] at h
  · intro r hr
    exact ⟨div2PowP p k 1 r, hS_div r hr, mul2PowP_div2PowP hp hp_odd (hS_sub hr)⟩

lemma sum_mul2_reindex {p k : ℕ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP p k, F (mul2PowP p k 1 r) = ∑ r ∈ coprimeModP p k, F r :=
  sum_mul2_reindex_on hp hp_odd hk (Finset.Subset.refl _)
    (fun _ hr => mul2PowP_mem hp hp_odd hk hr)
    (fun _ hr => div2PowP_mem hp hp_odd hk hr)

/-- **Exact Euler-Theorem Two-Map Recurrence (`∀ p ≥ 3, ∀ k ≥ 1, ∀ α > 0`).** -/
theorem klCycleSum_two_map_recurrence {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ} {r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k) (hα : 0 < α)
    (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k α f r =
      (2 : ℝ) ^ (-α) * klCycleSum p c k α f (mul2PowP p k 1 r) +
        ((p : ℝ) / 2) ^ α * dualCP p c k f r := by
  set D : ℕ := Nat.totient (p ^ k)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    have hlt1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith)
    linarith
  let term : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k j r)
  have ht0 : term 0 = ((p : ℝ) / 2) ^ α * dualCP p c k f r := by
    dsimp [term]; rw [mul2PowP_zero_loc hp hr]; simp
  have htD : term D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * (((p : ℝ) / 2) ^ α * dualCP p c k f r) := by
    dsimp [term]; rw [mul2PowP_totient_loc hp hp_odd hr]; ring
  have hsplit_l : ∑ j ∈ Finset.range D, term j = term 0 + ∑ j ∈ Finset.range (D - 1), term (j + 1) := by
    have := Finset.sum_range_succ' term (D - 1)
    rwa [show D - 1 + 1 = D by omega, add_comm] at this
  have hsplit_r : ∑ j ∈ Finset.range D, term (j + 1) =
      (∑ j ∈ Finset.range (D - 1), term (j + 1)) + term D := by
    have := Finset.sum_range_succ (fun j => term (j + 1)) (D - 1)
    rwa [show D - 1 + 1 = D by omega] at this
  have hshift_eq : (2 : ℝ) ^ (-α) * ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k f (mul2PowP p k j (mul2PowP p k 1 r)) =
      ∑ j ∈ Finset.range D, term (j + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    rw [mul2PowP_step_loc]
    have hpow : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) =
        (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) * α) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    calc _ = ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α)) *
              (((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k (j + 1) r)) := by ring
      _ = _ := by rw [hpow]; ring
  have hdiff : ∑ j ∈ Finset.range D, term j - ∑ j ∈ Finset.range D, term (j + 1) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * (((p : ℝ) / 2) ^ α * dualCP p c k f r) := by
    linarith [hsplit_l, hsplit_r, ht0, htD]
  have hinv_cancel : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) = 1 := inv_mul_cancel₀ hden_pos.ne'
  set S_shift : ℝ := ∑ j ∈ Finset.range D,
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
      dualCP p c k f (mul2PowP p k j (mul2PowP p k 1 r))
  change (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ∑ j ∈ Finset.range D, term j =
    (2 : ℝ) ^ (-α) * ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * S_shift) +
      ((p : ℝ) / 2) ^ α * dualCP p c k f r
  rw [show (2 : ℝ) ^ (-α) * ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * S_shift) =
        (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ((2 : ℝ) ^ (-α) * S_shift) by ring,
      show (2 : ℝ) ^ (-α) * S_shift = ∑ j ∈ Finset.range D, term (j + 1) from hshift_eq]
  linear_combination (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * hdiff +
    (((p : ℝ) / 2) ^ α * dualCP p c k f r) * hinv_cancel

/-! ## 2. Subadditivity Defect Functions `rpowDefect` & `rpowDefectPhi` -/

/-- Exact subadditivity defect `a^t + b^t - (a + b)^t` for `0 < t ≤ 1`. -/
def rpowDefect (t a b : ℝ) : ℝ := a ^ t + b ^ t - (a + b) ^ t

/-- Normalised single-variable defect `1 + x^t - (1 + x)^t`. -/
def rpowDefectPhi (t x : ℝ) : ℝ := 1 + x ^ t - (1 + x) ^ t

lemma rpowDefect_nonneg {t a b : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ rpowDefect t a b := by
  unfold rpowDefect
  linarith [Real.rpow_add_le_add_rpow ha hb ht0.le ht1]

lemma rpowDefect_zero_right {t a : ℝ} (ht0 : 0 < t) : rpowDefect t a 0 = 0 := by
  unfold rpowDefect; rw [Real.zero_rpow ht0.ne', add_zero, add_zero, sub_self]

lemma rpowDefect_eq_mul_phi {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    rpowDefect t a b = b ^ t * rpowDefectPhi t (a / b) := by
  unfold rpowDefect rpowDefectPhi
  have h1 : b ^ t * (a / b) ^ t = a ^ t := by
    rw [← Real.mul_rpow hb.le (div_nonneg ha hb.le), mul_div_cancel₀ _ hb.ne']
  have h2 : b ^ t * (1 + a / b) ^ t = (a + b) ^ t := by
    rw [← Real.mul_rpow hb.le (by positivity : 0 ≤ 1 + a / b), mul_add, mul_one,
        mul_div_cancel₀ _ hb.ne', add_comm]
  linarith

lemma rpowDefectPhi_pos {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 < x) :
    0 < rpowDefectPhi t x := by
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (rpowDefectPhi t) (t * (y ^ (t - 1) - (1 + y) ^ (t - 1))) y :=
    fun y hy => by
      have h1 := (Real.hasDerivAt_rpow_const (p := t) (Or.inl hy.ne')).const_add 1
      have h2 := ((hasDerivAt_id y).const_add 1).rpow_const (p := t) (Or.inl (by change 1 + y ≠ 0; linarith))
      exact (h1.sub h2).congr_deriv (by change t * y ^ (t - 1) - 1 * t * (1 + y) ^ (t - 1) = _; ring)
  have hmono : StrictMonoOn (rpowDefectPhi t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun y hy => by
        unfold rpowDefectPhi
        have hc1 : ContinuousAt (fun z : ℝ => z ^ t) y := Real.continuousAt_rpow_const y t (Or.inr ht0.le)
        have hc2 : ContinuousAt (fun z : ℝ => (1 + z) ^ t) y :=
          (continuous_const.add continuous_id).continuousAt.rpow_const
            (Or.inl (by change 1 + y ≠ 0; linarith [Set.mem_Ici.mp hy]))
        exact ((continuousAt_const.add hc1).sub hc2).continuousWithinAt
    · intro y hy
      have hy0 : 0 < y := by rwa [interior_Ici] at hy
      rw [(hd y hy0).deriv]
      have hlt_pow : (1 + y) ^ (t - 1) < y ^ (t - 1) := by
        rw [show t - 1 = -(1 - t) by ring, Real.rpow_neg (by linarith), Real.rpow_neg hy0.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hy0 _)
          (Real.rpow_lt_rpow hy0.le (by linarith) (by linarith))
      exact mul_pos ht0 (sub_pos.mpr hlt_pow)
  have h0 : rpowDefectPhi t 0 = 0 := by
    unfold rpowDefectPhi; rw [Real.zero_rpow ht0.ne', add_zero, Real.one_rpow, sub_self]
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-! ## 3. Exact Zero-Loss Defect Conservation Law & Telescoping Product -/

/-- Weighted `t`-moment of `g` pulled back through `oddChildModP` under `σ`. -/
def oddChildLiftMoment (p : ℕ) (c : ℤ) (σ : ℕ → ℕ → ℝ) (t : ℝ) (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ coprimeModP p (1 + m), σ (2 + m) (oddChildModP p c (2 + m) v) * (g v) ^ t

/-- Weighted subadditivity defect sum on `oddChildModP` lifts for `g_next = klCycleSum ... g`. -/
def oddChildDefectSum (p : ℕ) (c : ℤ) (α₂ t : ℝ) (σ : ℕ → ℕ → ℝ) (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ u ∈ coprimeModP p (1 + m),
    σ (2 + m) (oddChildModP p c (2 + m) u) *
      rpowDefect t
        ((2 : ℝ) ^ (-α₂) * klCycleSum p c (2 + m) α₂ g (mul2PowP p (2 + m) 1 (oddChildModP p c (2 + m) u)))
        (((p : ℝ) / 2) ^ α₂ * g u)

/-- Normalised fractional defect ratio `φ̄_t^{(σ)}(m) ∈ [0, 1)`. -/
def oddChildDefectRatio (p : ℕ) (c : ℤ) (α₁ α₂ : ℝ) (σ : ℕ → ℕ → ℝ) (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1 / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ (α₁ / α₂) σ m g /
    oddChildLiftMoment p c σ (α₁ / α₂) m g

private lemma sum_oddChild_eq_sum_coprime {p k : ℕ} {c : ℤ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    ∑ u ∈ coprimeModP p k, F (oddChildModP p c (k + 1) u) =
      ∑ r ∈ oddChildLevel2Shell p c k, F r := by
  rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
      Finset.sum_image (oddChildModP_injOn hp hp_odd hk)]

lemma dualCP_eq_of_mem_oddChild {p k u : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k) :
    dualCP p c (k + 1) g (oddChildModP p c (k + 1) u) = g u := by
  unfold dualCP
  rw [show k + 1 - 1 = k by omega, Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne
    have hnc : oddChildModP p c (k + 1) u' ≠ oddChildModP p c (k + 1) u :=
      fun heq => hne (oddChildModP_injOn hp hp_odd hk hu' hu heq)
    simp [hnc]
  · intro hn; exact absurd hu hn

lemma dualCP_eq_zero_of_not_shell {p k r : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hr : r ∉ oddChildLevel2Shell p c k) :
    dualCP p c (k + 1) g r = 0 := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hnc : oddChildModP p c (k + 1) u ≠ r := fun heq => by
    apply hr; rw [← heq, ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1]
    exact Finset.mem_image_of_mem _ hu
  simp [hnc]

/-- **Exact 1-Step Subadditivity Defect Conservation Law (`0` Axioms, All Odd Primes `p ≥ 3`).** -/
theorem twoMapEigenmeasure_rpow_defect_identity {p m : ℕ} {c : ℤ} {α₁ α₂ μ₁ : ℝ}
    {σ : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hμ₁ : 0 < μ₁)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k u) = σ k u)
    (hg_nn : ∀ u ∈ coprimeModP p (1 + m), 0 ≤ g u) :
    let g_next : ℕ → ℝ := klCycleSum p c (2 + m) α₂ g
    oddChildLiftMoment p c σ (α₁ / α₂) (m + 1) g_next +
      (μ₁ / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ (α₁ / α₂) σ m g =
      μ₁ * oddChildLiftMoment p c σ (α₁ / α₂) m g := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have hp_div_pos : (0 : ℝ) < (p : ℝ) / 2 := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    linarith
  have hwo1_pos : 0 < ((p : ℝ) / 2) ^ α₁ := Real.rpow_pos_of_pos hp_div_pos α₁
  set k : ℕ := 2 + m
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let g_next : ℕ → ℝ := klCycleSum p c k α₂ g
  -- Pointwise identity on `r ∈ coprimeModP p k`.
  have hpt : ∀ r ∈ coprimeModP p k,
      (g_next r) ^ t +
        rpowDefect t ((2 : ℝ) ^ (-α₂) * g_next (mul2PowP p k 1 r))
          (((p : ℝ) / 2) ^ α₂ * dualCP p c k g r) =
      (2 : ℝ) ^ (-α₁) * (g_next (mul2PowP p k 1 r)) ^ t +
        ((p : ℝ) / 2) ^ α₁ * dualCP p c k (fun u => (g u) ^ t) r := fun r hr => by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := g) hp hp_odd hk1 hα₂ hr
    unfold rpowDefect
    have hmul_a : ((2 : ℝ) ^ (-α₂) * g_next (mul2PowP p k 1 r)) ^ t =
        (2 : ℝ) ^ (-α₁) * (g_next (mul2PowP p k 1 r)) ^ t := by
      have hg_nn' : 0 ≤ g_next (mul2PowP p k 1 r) :=
        klCycleSum_nonneg hp hα₂ (by simpa [k, show 2 + m - 1 = 1 + m by omega] using hg_nn) _
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hg_nn',
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; dsimp [t]; field_simp [hα₂.ne']
    have hmul_b : (((p : ℝ) / 2) ^ α₂ * dualCP p c k g r) ^ t =
        ((p : ℝ) / 2) ^ α₁ * dualCP p c k (fun u => (g u) ^ t) r := by
      have hd_nn : 0 ≤ dualCP p c k g r :=
        dualCP_nonneg (by simpa [k, show 2 + m - 1 = 1 + m by omega] using hg_nn) _
      rw [Real.mul_rpow (Real.rpow_nonneg hp_div_pos.le _) hd_nn,
          ← Real.rpow_mul hp_div_pos.le,
          ← dualCP_rpow hp hp_odd hk2 ht0 (by simpa [k, show 2 + m - 1 = 1 + m by omega] using hg_nn)]
      congr 2; dsimp [t]; field_simp [hα₂.ne']
    change (klCycleSum p c k α₂ g r) ^ t + _ = _
    rw [hrec, hmul_a, hmul_b]; ring
  have hsum := Finset.sum_congr rfl fun r hr => congrArg (fun x => σ k r * x) (hpt r hr)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  -- Reindex `mul2PowP` term via `div2ModP`.
  have hmul2_sum : ∑ r ∈ coprimeModP p k, σ k r * ((2 : ℝ) ^ (-α₁) * (g_next (mul2PowP p k 1 r)) ^ t) =
      ∑ s ∈ coprimeModP p k, (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k s) * (g_next s) ^ t :=
    Finset.sum_nbij (mul2PowP p k 1)
      (fun r hr => mul2PowP_mem hp hp_odd hk1 hr)
      (fun r₁ hr₁ r₂ hr₂ heq' => by
        have := congrArg (div2PowP p k 1) heq'
        rwa [div2PowP_mul2PowP hp hp_odd hr₁, div2PowP_mul2PowP hp hp_odd hr₂] at this)
      (fun s hs => ⟨div2PowP p k 1 s, Finset.mem_coe.mpr (div2PowP_mem hp hp_odd hk1 hs),
        mul2PowP_div2PowP hp hp_odd hs⟩)
      (fun r hr => by
        rw [← div2PowP_one, div2PowP_mul2PowP hp hp_odd hr]; ring)
  -- Collapse `dualCP` sum onto `coprimeModP p (1 + m)`.
  have hsub_s : oddChildLevel2Shell p c (1 + m) ⊆ coprimeModP p k := by
    have h1 : oddChildLevel2Shell p c (1 + m) ⊆ coprimeModP p (1 + m + 1) := Finset.filter_subset _ _
    rwa [show 1 + m + 1 = k by omega] at h1
  have hdual_sum : ∑ r ∈ coprimeModP p k,
        σ k r * (((p : ℝ) / 2) ^ α₁ * dualCP p c k (fun u => (g u) ^ t) r) =
      ((p : ℝ) / 2) ^ α₁ * oddChildLiftMoment p c σ t m g := by
    rw [← Finset.sum_subset hsub_s (fun r _ hn => by
      have hz := dualCP_eq_zero_of_not_shell (c := c) (g := fun u => (g u) ^ t)
        hp hp_odd hc (by omega : 1 ≤ 1 + m) hn
      have hz' : dualCP p c k (fun u => (g u) ^ t) r = 0 := by
        simpa [k, show 1 + m + 1 = 2 + m by omega] using hz
      simp [hz'])]
    rw [← sum_oddChild_eq_sum_coprime hp hp_odd hc (by omega : 1 ≤ 1 + m)]
    unfold oddChildLiftMoment; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hd := dualCP_eq_of_mem_oddChild (c := c) (g := fun u => (g u) ^ t) hp hp_odd (by omega : 1 ≤ 1 + m) hu
    have hd' : dualCP p c k (fun u => (g u) ^ t) (oddChildModP p c k u) = (g u) ^ t := by
      simpa [k, show 1 + m + 1 = 2 + m by omega] using hd
    rw [show 1 + m + 1 = k by omega, hd']; ring
  -- Collapse defect sum onto `coprimeModP p (1 + m)`.
  have hdef_sum : ∑ r ∈ coprimeModP p k,
        σ k r * rpowDefect t ((2 : ℝ) ^ (-α₂) * g_next (mul2PowP p k 1 r))
          (((p : ℝ) / 2) ^ α₂ * dualCP p c k g r) =
      oddChildDefectSum p c α₂ t σ m g := by
    rw [← Finset.sum_subset hsub_s (fun r _ hn => by
      have hz := dualCP_eq_zero_of_not_shell (c := c) (g := g) hp hp_odd hc (by omega : 1 ≤ 1 + m) hn
      have hz' : dualCP p c k g r = 0 := by simpa [k, show 1 + m + 1 = 2 + m by omega] using hz
      simp [hz', rpowDefect_zero_right ht0])]
    rw [← sum_oddChild_eq_sum_coprime hp hp_odd hc (by omega : 1 ≤ 1 + m)]
    unfold oddChildDefectSum; refine Finset.sum_congr rfl fun u hu => ?_
    have hd := dualCP_eq_of_mem_oddChild (c := c) (g := g) hp hp_odd (by omega : 1 ≤ 1 + m) hu
    have hd' : dualCP p c k g (oddChildModP p c k u) = g u := by
      simpa [k, show 1 + m + 1 = 2 + m by omega] using hd
    rw [show 1 + m + 1 = k by omega, hd']
  -- Subtract `mul2` term using the two-map eigen-equation.
  have hsub_eq : ∑ r ∈ coprimeModP p k, σ k r * (g_next r) ^ t -
        ∑ r ∈ coprimeModP p k, (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k r) * (g_next r) ^ t =
      (((p : ℝ) / 2) ^ α₁ / μ₁) * oddChildLiftMoment p c σ t (m + 1) g_next := by
    rw [← Finset.sum_sub_distrib]
    unfold oddChildLiftMoment; rw [Finset.mul_sum]
    rw [show 1 + (m + 1) = k by omega, show 2 + (m + 1) = k + 1 by omega]
    refine Finset.sum_congr rfl fun r hr => ?_
    have he := heq k hk1 r hr
    calc σ k r * (g_next r) ^ t - (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k r) * (g_next r) ^ t
        = (σ k r - (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k r)) * (g_next r) ^ t := by ring
      _ = (((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) r)) * (g_next r) ^ t := by
            rw [show σ k r - (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k r) =
              ((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) r) by linarith [he]]
      _ = _ := by ring
  have hcomb : (((p : ℝ) / 2) ^ α₁ / μ₁) * oddChildLiftMoment p c σ t (m + 1) g_next +
      oddChildDefectSum p c α₂ t σ m g =
      ((p : ℝ) / 2) ^ α₁ * oddChildLiftMoment p c σ t m g := by
    linarith [hsum, hmul2_sum, hdual_sum, hdef_sum, hsub_eq]
  have hm := congrArg (fun x => (μ₁ / ((p : ℝ) / 2) ^ α₁) * x) hcomb
  dsimp only
  have hl1 : (μ₁ / ((p : ℝ) / 2) ^ α₁) * (((p : ℝ) / 2) ^ α₁ / μ₁) = 1 := by
    field_simp [hwo1_pos.ne', hμ₁.ne']
  have hr1 : (μ₁ / ((p : ℝ) / 2) ^ α₁) * ((p : ℝ) / 2) ^ α₁ = μ₁ := by
    field_simp [hwo1_pos.ne']
  calc oddChildLiftMoment p c σ t (m + 1) g_next +
        (μ₁ / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ t σ m g
      = (μ₁ / ((p : ℝ) / 2) ^ α₁) * ((((p : ℝ) / 2) ^ α₁ / μ₁) *
          oddChildLiftMoment p c σ t (m + 1) g_next + oddChildDefectSum p c α₂ t σ m g) := by
            rw [mul_add, ← mul_assoc, hl1, one_mul]
    _ = (μ₁ / ((p : ℝ) / 2) ^ α₁) * (((p : ℝ) / 2) ^ α₁ * oddChildLiftMoment p c σ t m g) := hm
    _ = μ₁ * oddChildLiftMoment p c σ t m g := by rw [← mul_assoc, hr1]

/-- **Exact Telescoping Defect Product (`M` steps, `0` Axioms).** -/
theorem twoMapEigenmeasure_rpow_defect_telescope {p : ℕ} {c : ℤ} {α₁ α₂ μ₁ : ℝ}
    {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hμ₁ : 0 < μ₁)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α₁ / μ₁ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k u) = σ k u)
    (hJpos : ∀ m : ℕ, 0 < oddChildLiftMoment p c σ (α₁ / α₂) m (klLiftIter p c α₂ 1 (fun _ => 1) m)) :
    ∀ M : ℕ,
      oddChildLiftMoment p c σ (α₁ / α₂) M (klLiftIter p c α₂ 1 (fun _ => 1) M) =
        μ₁ ^ M * oddChildLiftMoment p c σ (α₁ / α₂) 0 (fun _ => 1) *
          ∏ m ∈ Finset.range M,
            (1 - oddChildDefectRatio p c α₁ α₂ σ m (klLiftIter p c α₂ 1 (fun _ => 1) m)) := by
  intro M; induction M with
  | zero => simp [klLiftIter]
  | succ M ih =>
      set gM := klLiftIter p c α₂ 1 (fun _ => 1) M
      have hgM_nn : ∀ u ∈ coprimeModP p (1 + M), 0 ≤ gM u :=
        fun u hu => klLiftIter_nonneg_on hp (hα₁.trans h12) (fun _ _ => by norm_num) M u hu
      have hid := twoMapEigenmeasure_rpow_defect_identity hp hp_odd hc hα₁ h12 hμ₁ heq hgM_nn
      dsimp only at hid
      have hkl_eq : klLiftIter p c α₂ 1 (fun _ => 1) (M + 1) = klCycleSum p c (2 + M) α₂ gM := by
        funext s; simp only [klLiftIter, gM, show 1 + M + 1 = 2 + M by omega]
      have hstep_eq : oddChildLiftMoment p c σ (α₁ / α₂) (M + 1)
            (klLiftIter p c α₂ 1 (fun _ => 1) (M + 1)) =
          μ₁ * oddChildLiftMoment p c σ (α₁ / α₂) M gM *
            (1 - oddChildDefectRatio p c α₁ α₂ σ M gM) := by
        rw [hkl_eq]
        have hJm_ne : oddChildLiftMoment p c σ (α₁ / α₂) M gM ≠ 0 := (hJpos M).ne'
        unfold oddChildDefectRatio
        have hrew : μ₁ * oddChildLiftMoment p c σ (α₁ / α₂) M gM *
              (1 - (1 / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ (α₁ / α₂) σ M gM /
                oddChildLiftMoment p c σ (α₁ / α₂) M gM) =
            μ₁ * oddChildLiftMoment p c σ (α₁ / α₂) M gM -
              (μ₁ / ((p : ℝ) / 2) ^ α₁) * oddChildDefectSum p c α₂ (α₁ / α₂) σ M gM := by
          field_simp [hJm_ne]
        rw [hrew]; linarith [hid]
      rw [hstep_eq, ih, Finset.prod_range_succ, pow_succ]; ring

/-! ## 4. Two-Root `kirchhoffLamP p s = 1` / `α_KP(p)` Phase Bracketing -/

private lemma kpDerivP_three_two_pos : 0 < kpDerivP 3 2 := by
  unfold kpDerivP
  push_cast
  rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num]
  have h1 : Real.log 3 + Real.log 3 = 2 * Real.log 3 := by ring
  rw [h1]
  have hpos : 0 < 3 * (2 * Real.log 3 - (2 * 4 * Real.log 2) / 3) := by
    have : 3 * (2 * Real.log 3 - (2 * 4 * Real.log 2) / 3) =
        Real.log ((3 : ℝ) ^ (6 : ℕ)) - Real.log ((2 : ℝ) ^ (8 : ℕ)) := by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring
    rw [this]; exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  linarith

/-- **Two-Root Kahane-Peyriere Bracketing (`∀ p ≥ 3`):**
For `p = 3`, `1 < α_KP(3) < 2`; for every prime `p ≥ 5`, `s_*(p) < α_KP(p) < 1`. -/
theorem kirchhoffLamP_two_root_kp_bracketing :
    (∃ α_kp : ℝ, 1 < α_kp ∧ α_kp < 2 ∧ kpDerivP 3 α_kp = 0 ∧
      kirchhoffLamP 3 1 = 1 ∧ kirchhoffLamP 3 2 = 1 ∧
      ∀ s : ℝ, 1 < s → s < 2 → kirchhoffLamP 3 s < 1) ∧
    (∀ {p : ℕ} {s_star : ℝ}, p.Prime → 5 ≤ p → 0 < s_star → s_star < 1 →
      kirchhoffLamP p s_star = 1 →
      ∃ α_kp : ℝ, s_star < α_kp ∧ α_kp < 1 ∧ kpDerivP p α_kp = 0 ∧
        kirchhoffLamP p 1 = 1 ∧
        ∀ s : ℝ, s_star < s → s < 1 → kirchhoffLamP p s < 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α_kp, hα0, hroot, _, hpos, hp3, _⟩ :=
      exists_unique_alphaKP (p := 3) (by decide) (by decide)
    have hgt1 : 1 < α_kp := hp3 rfl
    have hlt2 : α_kp < 2 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith [kpDerivP_three_two_pos]
      · linarith [kpDerivP_three_two_pos,
          kpDerivP_strictMonoOn 3 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (Set.mem_Ioi.mpr hα0) hlt]
    have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hlam2 : kirchhoffLamP 3 2 = 1 := kirchhoffLamP_three_at_two
    exact ⟨α_kp, hgt1, hlt2, hroot, hlam1, hlam2,
      fun s hs1 hs2 => kirchhoffLamP_lt_one_between (by decide) one_pos hs1 hs2 hlam1.le hlam2.le⟩
  · intro p s_star hp hp5 hs0 hs1 hroot_s
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨α_kp, hα0, hroot, _, _, _, hp5_lt⟩ := exists_unique_alphaKP hp hp_odd
    have hlt1 : α_kp < 1 := hp5_lt hp5
    have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hmid_lt : ∀ s : ℝ, s_star < s → s < 1 → kirchhoffLamP p s < 1 :=
      fun s hs1' hs2' => kirchhoffLamP_lt_one_between hp hs0 hs1' hs2' hroot_s.le hlam1.le
    -- Apply MVT to `t ↦ log (kirchhoffLamP p t) / t` on `[s_star, (s_star + 1) / 2]`
    set m : ℝ := (s_star + 1) / 2
    have hsm : s_star < m := by dsimp [m]; linarith
    have hm1 : m < 1 := by dsimp [m]; linarith
    have hfm_lt : Real.log (kirchhoffLamP p m) / m < 0 :=
      div_neg_of_neg_of_pos (Real.log_neg (kirchhoffLamP_pos hp (hs0.trans hsm)) (hmid_lt m hsm hm1)) (hs0.trans hsm)
    have hfs_eq : Real.log (kirchhoffLamP p s_star) / s_star = 0 := by rw [hroot_s, Real.log_one, zero_div]
    let G : ℝ → ℝ := fun t => Real.log (kirchhoffLamP p t) / t
    have hGd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (kpDerivP p t / t ^ 2) t := fun t ht => by
      have ht0 : (0 : ℝ) < t := ht
      have h1 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ x - 1))
          (Real.log (p : ℝ) - (2 : ℝ) ^ t * Real.log 2 / ((2 : ℝ) ^ t - 1)) t := by
        have hden : (2 : ℝ) ^ t - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht0))
        have ha : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (p : ℝ)) (Real.log (p : ℝ)) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).mul_const (Real.log (p : ℝ))
        have hb : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ t * Real.log 2) t := by
          simpa [mul_comm, mul_one] using ((hasDerivAt_id t).const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
        exact ha.sub (hb.log hden)
      have hq := h1.div (hasDerivAt_id t) ht0.ne'
      have hce : (fun x : ℝ => ((x - 1) * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ x - 1)) / x) =ᶠ[𝓝 t] G :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx => by
          dsimp [G]; rw [log_kirchhoffLamP_eq hp hx]
      refine (hq.congr_of_eventuallyEq hce.symm).congr_deriv ?_
      unfold kpDerivP
      have hden : (2 : ℝ) ^ t - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht0))
      dsimp only [id]
      field_simp [ht0.ne', hden]; ring
    have hcontG : ContinuousOn G (Icc s_star m) := fun t ht =>
      (hGd t (hs0.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiffG : DifferentiableOn ℝ G (Ioo s_star m) := fun t ht =>
      (hGd t (hs0.trans ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope G hsm hcontG hdiffG
    have hξ_pos : 0 < ξ := hs0.trans hξ_mem.1
    rw [(hGd ξ hξ_pos).deriv] at hξ_eq
    have hkp_neg : kpDerivP p ξ < 0 := by
      have hslope_neg : (G m - G s_star) / (m - s_star) < 0 :=
        div_neg_of_neg_of_pos (by linarith [hfm_lt, hfs_eq]) (sub_pos.mpr hsm)
      have : kpDerivP p ξ / ξ ^ 2 < 0 := hξ_eq ▸ hslope_neg
      by_contra hnn; push Not at hnn
      linarith [div_nonneg hnn (sq_nonneg ξ)]
    have hgt_s : s_star < α_kp := by
      have hξ_lt : ξ < α_kp := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith
        · linarith [kpDerivP_strictMonoOn p (Set.mem_Ioi.mpr hα0) (Set.mem_Ioi.mpr hξ_pos) hlt]
      exact hξ_mem.1.trans hξ_lt
    exact ⟨α_kp, hgt_s, hlt1, hroot, hlam1, hmid_lt⟩

end

end CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

/- APAF Bioinformatics | KrasikovStrictSubadditivityDefectBase.lean | Approved | 2026-12-25 -/