/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
import CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore

/-!
# Universal All-Prime Reverse-Minkowski Operator Base (`SB #727` Base 1)

Unconditional, non-closing Category `L-B` module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

1. Defines `rmLiftOp` (reusing `klCycleSum / kirchhoffLamP`), `rmLiftIter`, `negPowerMean`,
   `rmOp` (finite `β > 0`), and `rmOpInf` (`β = ∞`).
2. Proves exact global mean conservation, multi-scale lift compatibility (reusing
   `klCycleSum_lift_compat`), stationarity on `statSyracuseDensity`, and odd-`c` conjugacy.
3. Proves Reverse-Minkowski superadditivity purely from `ConvexOn.map_sum_le` on `z ↦ z^{-β}`
   and establishes operator commutation `rmLiftOp (T w) ≤ T (rmLiftOp w)` for `β ∈ (0, ∞]`.
-/

namespace CollatzAnalytic.ReverseMinkowskiOperatorBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase

/-! ## 1. Operator Definitions & Basic Structural Laws -/

/-- Exact cyclic resolvent lift operator `R_{k+1} w = klCycleSum / kirchhoffLamP`. -/
def rmLiftOp (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  klCycleSum p c (k + 1) α w s / kirchhoffLamP p α

/-- Iterated Reverse-Minkowski lift `W_0 = w`, `W_{n+1} = rmLiftOp (k + n) W_n`. -/
def rmLiftIter (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => w
  | n + 1 => rmLiftOp p c (k + n) α (rmLiftIter p c k α w n)

/-- Finite-`β` negative-power mean on `Finset.range p`. -/
def negPowerMean (p : ℕ) (β : ℝ) (f : ℕ → ℝ) : ℝ :=
  ((1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (f t) ^ (-β)) ^ (-1 / β)

/-- Finite-`β` Reverse-Minkowski operator `(T_{k,β} w)(r)`. -/
def rmOp (p : ℕ) (c : ℤ) (k : ℕ) (α β : ℝ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  negPowerMean p β (fun t => rmLiftOp p c k α w (r + t * p ^ k))

/-- `β = ∞` Reverse-Minkowski operator `(T_{k,∞} w)(r) = min_{0 ≤ t < p} (R_{k+1} w)(r + t p^k)`. -/
def rmOpInf (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  if hp : 0 < p then
    (Finset.range p).inf' (Finset.nonempty_range_iff.mpr hp.ne')
      (fun t => rmLiftOp p c k α w (r + t * p ^ k))
  else 0

lemma rmOpInf_eq_inf' {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ} {w : ℕ → ℝ} {r : ℕ} (hp : 0 < p) :
    rmOpInf p c k α w r =
      (Finset.range p).inf' (Finset.nonempty_range_iff.mpr hp.ne')
        (fun t => rmLiftOp p c k α w (r + t * p ^ k)) :=
  dite_eq_left hp

lemma rmLiftOp_nonneg {p k : ℕ} {c : ℤ} {α : ℝ} {w : ℕ → ℝ} (hp : p.Prime) (hα : 0 < α)
    (hw : ∀ r ∈ coprimeModP p k, 0 ≤ w r) (s : ℕ) : 0 ≤ rmLiftOp p c k α w s :=
  div_nonneg (klCycleSum_nonneg hp hα (by simpa [show k + 1 - 1 = k by omega] using hw) s) (kirchhoffLamP_pos hp hα).le
lemma rmLiftOp_mono {p k : ℕ} {c : ℤ} {α : ℝ} {w₁ w₂ : ℕ → ℝ} (hp : p.Prime) (hα : 0 < α)
    (hle : ∀ r ∈ coprimeModP p k, w₁ r ≤ w₂ r) (s : ℕ) : rmLiftOp p c k α w₁ s ≤ rmLiftOp p c k α w₂ s :=
  div_le_div_of_nonneg_right (klCycleSum_mono hp hα (by simpa [show k + 1 - 1 = k by omega] using hle) s) (kirchhoffLamP_pos hp hα).le
lemma rmLiftOp_const_mul {p k : ℕ} {c : ℤ} {α : ℝ} (t : ℝ) (w : ℕ → ℝ) (s : ℕ) :
    rmLiftOp p c k α (fun r => t * w r) s = t * rmLiftOp p c k α w s := by unfold rmLiftOp; rw [klCycleSum_const_mul]; ring
lemma rmLiftOp_stationary {p M : ℕ} {c : ℤ} {α : ℝ} (r : ℕ) :
    rmLiftOp p c (1 + M) α (statSyracuseDensity p c α M) r = statSyracuseDensity p c α (M + 1) r :=
  (statSyracuseDensity_succ (p := p) (M := M) (r := r) (c := c) (α := α)).symm

/-- Shared fibre membership helper promoted for reuse across `SB #727`. -/
lemma mem_fib_coprimeModP {p m r t : ℕ} (_hp : p.Prime) (hm : 1 ≤ m)
    (hr : r ∈ coprimeModP p m) (ht : t ∈ Finset.range p) :
    r + t * p ^ m ∈ coprimeModP p (m + 1) := by
  refine coprimeModP_mem_iff.mpr ⟨?_, ?_⟩
  · have := (coprimeModP_mem_iff.mp hr).1; have := Finset.mem_range.mp ht
    rw [pow_succ' p m]; nlinarith
  · rcases dvd_pow_self p (by omega : m ≠ 0) with ⟨q, hq⟩
    rw [show r + t * p ^ m = r + p * (t * q) by rw [hq]; ring, Nat.add_mul_mod_self_left]
    exact (coprimeModP_mem_iff.mp hr).2

/-- Shared fibre decomposition sum identity over `coprimeModP p (m + 1)`. -/
lemma sum_coprimeModP_lift {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    ∑ s ∈ coprimeModP p (m + 1), f s =
      ∑ r ∈ coprimeModP p m, ∑ t ∈ Finset.range p, f (r + t * p ^ m) := by
  have hpart : coprimeModP p (m + 1) =
      (coprimeModP p m).biUnion (fun r => (Finset.range p).image (fun t => r + t * p ^ m)) := by
    ext s; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hs
      exact ⟨s % p ^ m, mod_pow_mem_coprimeModP hp hm hs, s / p ^ m,
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
          (by rw [← pow_succ' p m]; exact (coprimeModP_mem_iff.mp hs).1),
        by rw [mul_comm, Nat.mod_add_div]⟩
    · rintro ⟨r, hr, t, ht, rfl⟩; exact mem_fib_coprimeModP hp hm hr (Finset.mem_range.mpr ht)
  have hdisj : Set.PairwiseDisjoint (coprimeModP p m : Set ℕ)
      (fun r => (Finset.range p).image (fun t => r + t * p ^ m)) := fun r₁ hr₁ r₂ hr₂ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    have := congrArg (· % p ^ m) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₁).1,
        Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₂).1] at this
    exact hne this.symm
  rw [hpart, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ heq =>
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq)

/-- Exact ratio identity `(p/2)^α / λ_p(α) = p (1 - 2^{-α})`. -/
lemma half_p_rpow_div_kirchhoffLamP {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  unfold kirchhoffLamP
  rw [Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub hp_pos, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hp_pos.ne', (by linarith : (2 : ℝ) ^ α ≠ 0), (by linarith : (2 : ℝ) ^ α - 1 ≠ 0)]

/-- Exact explicit cycle formula for `rmLiftOp`. -/
lemma rmLiftOp_eq_cycle_sum {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (w : ℕ → ℝ) (s : ℕ) :
    let D := Nat.totient (p ^ (k + 1))
    let q := (2 : ℝ) ^ (-α)
    rmLiftOp p c k α w s =
      (1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D,
        (q ^ j * ((p : ℝ) * (1 - q))) * dualCP p c (k + 1) w (mul2PowP p (k + 1) j s) := by
  intro D q; unfold rmLiftOp klCycleSum; dsimp only
  rw [div_eq_mul_inv, mul_comm _ (kirchhoffLamP p α)⁻¹, ← mul_assoc,
      mul_comm (kirchhoffLamP p α)⁻¹, mul_assoc, Finset.mul_sum]
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ (-((m : ℕ) : ℝ) * α) = q ^ m := fun m => by
    dsimp only [q]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hpow D]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpow j, ← half_p_rpow_div_kirchhoffLamP hp hα]; ring

/-- Exact cyclic resolvent fixed-point equation for `rmLiftOp`. -/
theorem rmLiftOp_exact_recurrence {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (w : ℕ → ℝ)
    {s : ℕ} (hs : s ∈ coprimeModP p (k + 1)) :
    rmLiftOp p c k α w s =
      (2 : ℝ) ^ (-α) * rmLiftOp p c k α w (mul2ModP p (k + 1) s) +
        (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p c (k + 1) w s := by
  unfold rmLiftOp
  rw [klCycleSum_exact_recurrence hp hp_odd hα w hs, add_div, mul_div_assoc, mul_div_right_comm,
      half_p_rpow_div_kirchhoffLamP hp hα]

/-- **Exact Global Mean Conservation** for all odd primes `p`, `p ∤ c`, `k ≥ 1`, `α > 0`,
and arbitrary (non-stationary) `w : ℕ → ℝ`. -/
theorem rmLiftOp_global_mean_conservation {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (w : ℕ → ℝ) :
    ∑ s ∈ coprimeModP p (k + 1), rmLiftOp p c k α w s =
      (p : ℝ) * ∑ r ∈ coprimeModP p k, w r := by
  unfold rmLiftOp; rw [← Finset.sum_div, klCycleSum_sum_eq_mul_lam hp hp_odd hc hk hα]
  field_simp [(kirchhoffLamP_pos hp hα).ne']

/-- Exact multi-scale lift compatibility reusing `klCycleSum_lift_compat`. -/
theorem rmLiftOp_lift_compat {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (w : ℕ → ℝ) {s : ℕ} (hs : s ∈ coprimeModP p (k + 2)) :
    rmLiftOp p c (k + 1) α (fun u => w (u % p ^ k)) s = rmLiftOp p c k α w (s % p ^ (k + 1)) := by
  unfold rmLiftOp
  exact congrArg (· / kirchhoffLamP p α)
    (klCycleSum_lift_compat hp hp_odd hc hk (Nat.lt_succ_self (k + 1)) hα w hs)

lemma oddChildModP_injective_on {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < p ^ k) (hu₂ : u₂ < p ^ k)
    (heq : oddChildModP p c (k + 1) u₁ = oddChildModP p c (k + 1) u₂) : u₁ = u₂ := by
  have h1 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 1) (u := u₁) hp hp_odd
  have h2 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 1) (u := u₂) hp hp_odd
  rw [heq] at h1; rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
  have hpowZ : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_succ' p k
  have hdiff : (u₂ : ℤ) - (u₁ : ℤ) = ((p ^ k : ℕ) : ℤ) * q :=
    mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by rw [hpowZ] at hq; linarith)
  have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hq0 : q = 0 := by
    have hdiff_lt : -((p ^ k : ℕ) : ℤ) < (u₂ : ℤ) - (u₁ : ℤ) ∧ (u₂ : ℤ) - (u₁ : ℤ) < ((p ^ k : ℕ) : ℤ) := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [show ((p ^ k : ℕ) : ℤ) * q ≤ -((p ^ k : ℕ) : ℤ) by nlinarith]
    · linarith [show ((p ^ k : ℕ) : ℤ) ≤ ((p ^ k : ℕ) : ℤ) * q by nlinarith]
  have _hk := hk; rw [hq0, mul_zero] at hdiff; omega

lemma oddChildModP_mod_step {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (u' : ℕ) :
    oddChildModP p c (k + 2) u' % p ^ (k + 1) = oddChildModP p c (k + 1) (u' % p ^ k) := by
  have h1 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 2) (u := u') hp hp_odd
  have h2 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 1) (u := u' % p ^ k) hp hp_odd
  have hd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ (k + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ _)
  have h2inv : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
  have hpr : (p : ℤ) * (u' : ℤ) + c ≡
      (p : ℤ) * ((u' % p ^ k : ℕ) : ℤ) + c [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-((u' / p ^ k : ℕ) : ℤ), by
      have huZ : (u' : ℤ) = ((u' % p ^ k : ℕ) : ℤ) + ((p ^ k : ℕ) : ℤ) * ((u' / p ^ k : ℕ) : ℤ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod u' (p ^ k)] : u' = u' % p ^ k + p ^ k * (u' / p ^ k))
      have hpkZ : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_succ' p k
      rw [huZ, hpkZ]; ring⟩
  have hm := ((h1.of_dvd hd).trans (hpr.trans h2.symm)).mul_left (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
  have hc2 : ∀ x : ℤ, (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] :=
    fun x => Int.modEq_iff_dvd.mpr ⟨-x, by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2inv]; ring⟩
  have hfin := (hc2 _).symm.trans (hm.trans (hc2 _))
  have hpk1_pos : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k + 1)
  have hlt : oddChildModP p c (k + 1) (u' % p ^ k) < p ^ (k + 1) := by
    unfold oddChildModP
    have hpos : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := hpk1_pos
    have hltZ := Int.emod_lt_of_pos (((p : ℤ) * ((u' % p ^ k : ℕ) : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) hpos
    have hnnZ := Int.emod_nonneg (((p : ℤ) * ((u' % p ^ k : ℕ) : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) hpos.ne'
    have hcast : ((oddChildModP p c (k + 1) (u' % p ^ k) : ℕ) : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := by
      unfold oddChildModP; rwa [Int.toNat_of_nonneg hnnZ]
    exact_mod_cast hcast
  have hfinZ : ((oddChildModP p c (k + 2) u' : ℕ) : ℤ) % ((p ^ (k + 1) : ℕ) : ℤ) =
      ((oddChildModP p c (k + 1) (u' % p ^ k) : ℕ) : ℤ) := by
    change ((oddChildModP p c (k + 2) u' : ℕ) : ℤ) % ((p ^ (k + 1) : ℕ) : ℤ) =
      ((oddChildModP p c (k + 1) (u' % p ^ k) : ℕ) : ℤ) % ((p ^ (k + 1) : ℕ) : ℤ) at hfin
    exact hfin.trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt))
  exact_mod_cast hfinZ

lemma dualCP_oddChildModP_eq {p k : ℕ} {c : ℤ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    dualCP p c (k + 1) w (oddChildModP p c (k + 1) u) = w u := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega, Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne; split_ifs with heq
    · exact absurd (oddChildModP_injective_on hp hp_odd hk
        (coprimeModP_mem_iff.mp hu').1 (coprimeModP_mem_iff.mp hu).1 heq) hne
    · rfl
  · intro hnot; exact absurd hu hnot

private lemma rm_mulModP_comm_oddChild {p k u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    mulModP p c (k + 1) (oddChildModP p 1 (k + 1) u) =
      oddChildModP p c (k + 1) (mulModP p c k u) := by
  have hposk : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k + 1)
  have hposm : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hpk : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_succ' p k
  have h2m : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
  have hinv2 : (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) * 2 ≡ 1 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
  have hL : (2 : ℤ) * (mulModP p c (k + 1) (oddChildModP p 1 (k + 1) u) : ℤ) ≡
      c * ((p : ℤ) * (u : ℤ) + 1) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
    unfold mulModP; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')]
    have h1 : (2 : ℤ) * ((c * (oddChildModP p 1 (k + 1) u : ℤ)) % ((p ^ (k + 1) : ℕ) : ℤ)) ≡
        c * ((2 : ℤ) * (oddChildModP p 1 (k + 1) u : ℤ)) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      simpa [mul_left_comm, mul_assoc] using (Int.mod_modEq (c * (oddChildModP p 1 (k + 1) u : ℤ)) _).mul_left 2
    exact h1.trans ((two_mul_oddChildModP_modEq_bm (p := p) (c := 1) (k := k + 1) hp hp_odd).mul_left c)
  have hR : (2 : ℤ) * (oddChildModP p c (k + 1) (mulModP p c k u) : ℤ) ≡
      c * ((p : ℤ) * (u : ℤ) + 1) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
    have h1 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 1) (u := mulModP p c k u) hp hp_odd
    have hcu : (mulModP p c k u : ℤ) ≡ c * (u : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      unfold mulModP; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposm.ne')]; exact Int.mod_modEq _ _
    rcases Int.modEq_iff_dvd.mp hcu with ⟨t, ht⟩
    exact h1.trans (Int.modEq_iff_dvd.mpr ⟨t, by rw [hpk]; linear_combination (p : ℤ) * ht⟩)
  have hm := (hL.trans hR.symm).mul_left (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
  have hc2 : ∀ x : ℤ, (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] :=
    fun x => Int.modEq_iff_dvd.mpr ⟨-x, by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2m]; ring⟩
  have hfin := (hc2 _).symm.trans (hm.trans (hc2 _))
  have hl1 : mulModP p c (k + 1) (oddChildModP p 1 (k + 1) u) < p ^ (k + 1) := by
    unfold mulModP; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')).symm ▸ Int.emod_lt_of_pos _ hposk
  have hr1 : oddChildModP p c (k + 1) (mulModP p c k u) < p ^ (k + 1) := by
    unfold oddChildModP; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')).symm ▸ Int.emod_lt_of_pos _ hposk
  change (mulModP p c (k + 1) (oddChildModP p 1 (k + 1) u) : ℤ) % _ =
    (oddChildModP p c (k + 1) (mulModP p c k u) : ℤ) % _ at hfin
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hl1),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr1)] at hfin
  exact_mod_cast hfin

/-- Exact `c`-conjugacy of `rmLiftOp` across all `p ∤ c`. -/
theorem rmLiftOp_mulModP_eq {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    {f g : ℕ → ℝ} (hfg : ∀ u ∈ coprimeModP p k, f (mulModP p c k u) = g u)
    {y : ℕ} (hy : y ∈ coprimeModP p (k + 1)) :
    rmLiftOp p c k α f (mulModP p c (k + 1) y) = rmLiftOp p 1 k α g y := by
  have ⟨hmem, hinj, hsurj⟩ := mulModP_mem_and_bij hp hc hk
  have himg : (coprimeModP p k).image (mulModP p c k) = coprimeModP p k :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hmem u hu)
      (Finset.card_le_card fun r hr => by obtain ⟨u, hu, hmu⟩ := hsurj r hr; exact Finset.mem_image.mpr ⟨u, hu, hmu⟩)
  have hposk : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k + 1)
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.not_dvd_one (by exact_mod_cast hd)
  unfold rmLiftOp; congr 1; unfold klCycleSum; dsimp only; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; congr 1
  have hcomm2 : mul2PowP p (k + 1) j (mulModP p c (k + 1) y) =
      mulModP p c (k + 1) (mul2PowP p (k + 1) j y) := by
    have heq : (mul2PowP p (k + 1) j (mulModP p c (k + 1) y) : ℤ) =
        (mulModP p c (k + 1) (mul2PowP p (k + 1) j y) : ℤ) := by
      unfold mulModP mul2PowP
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'),
          Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'), Int.natCast_emod, Int.natCast_mul]
      change ((2 ^ j : ℕ) : ℤ) * ((c * (y : ℤ)) % ((p ^ (k + 1) : ℕ) : ℤ)) ≡
        c * ((((2 ^ j : ℕ) : ℤ) * (y : ℤ)) % ((p ^ (k + 1) : ℕ) : ℤ)) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)]
      exact ((Int.mod_modEq (c * (y : ℤ)) _).mul_left _).trans
        (by rw [show ((2 ^ j : ℕ) : ℤ) * (c * (y : ℤ)) = c * (((2 ^ j : ℕ) : ℤ) * (y : ℤ)) by ring]; exact ((Int.mod_modEq (((2 ^ j : ℕ) : ℤ) * (y : ℤ)) _).mul_left c).symm)
    exact_mod_cast heq
  rw [hcomm2]
  have hsm : mul2PowP p (k + 1) j y ∈ coprimeModP p (k + 1) := mul2PowP_mem hp hp_odd hy
  unfold dualCP; rw [show k + 1 - 1 = k by omega]; conv_lhs => rw [← himg]
  rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun u hu => ?_
  rw [← rm_mulModP_comm_oddChild hp hp_odd, hfg u hu]
  by_cases hcs : oddChildModP p 1 (k + 1) u = mul2PowP p (k + 1) j y
  · simp [hcs]
  · have hne' : mulModP p c (k + 1) (oddChildModP p 1 (k + 1) u) ≠
        mulModP p c (k + 1) (mul2PowP p (k + 1) j y) := fun heq =>
      hcs ((mulModP_mem_and_bij hp hc (by omega : 1 ≤ k + 1)).2.1
        (oddChildModP_mem (r₀ := u) hp hp_odd hc1 (by omega)) hsm heq)
    simp only [hne', hcs, ↓reduceIte]

/-! ## 2. Pure-`ConvexOn` Reverse-Minkowski Superadditivity -/

lemma negPowerMean_pos {p : ℕ} {β : ℝ} {f : ℕ → ℝ}
    (hp : 0 < p) (hf : ∀ t ∈ Finset.range p, 0 < f t) : 0 < negPowerMean p β f :=
  Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr (by exact_mod_cast hp))
    (Finset.sum_pos (fun t ht => Real.rpow_pos_of_pos (hf t ht) _)
      (Finset.nonempty_range_iff.mpr hp.ne'))) _

lemma negPowerMean_comp_perm {p : ℕ} {β : ℝ} {f : ℕ → ℝ} {perm : ℕ → ℕ}
    (hbij : Set.BijOn perm (Finset.range p : Set ℕ) (Finset.range p : Set ℕ)) :
    negPowerMean p β (fun t => f (perm t)) = negPowerMean p β f := by
  unfold negPowerMean; congr 2
  exact Finset.sum_bij (fun t _ => perm t) (fun t ht => hbij.mapsTo ht)
    (fun _ h1 _ h2 heq => hbij.injOn h1 h2 heq)
    (fun u hu => by rcases hbij.surjOn hu with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
    (fun _ _ => rfl)

lemma negPowerMean_le_avg {p : ℕ} {β : ℝ} {f : ℕ → ℝ}
    (hp : 0 < p) (hβ : 0 < β) (hf : ∀ t ∈ Finset.range p, 0 < f t) :
    negPowerMean p β f ≤ (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, f t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hj := (statSyracuseDensity_convex_domination_family.2.1 β hβ).map_sum_le
    (t := Finset.range p) (w := fun _ => 1 / (p : ℝ)) (p := f) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hp_pos.ne']) hf
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have havg_pos : 0 < (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, f t :=
    mul_pos (one_div_pos.mpr hp_pos) (Finset.sum_pos hf (Finset.nonempty_range_iff.mpr hp.ne'))
  have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos havg_pos (-β)) hj
    (show -1 / β ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  rwa [← Real.rpow_mul havg_pos.le, show -β * (-1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at hr

/-- **Reverse-Minkowski Superadditivity** proved purely from `ConvexOn.map_sum_le` on
`z ↦ z^{-β}` (zero `MeasureTheory`, zero `HolderConjugate`). -/
theorem negPowerMean_weighted_sum_ge {ι : Type*} {p : ℕ} {β : ℝ}
    (J : Finset ι) (γ : ι → ℝ) (f : ι → ℕ → ℝ)
    (hp : 0 < p) (hβ : 0 < β) (_hJ : J.Nonempty)
    (hγ : ∀ j ∈ J, 0 ≤ γ j) (hf : ∀ j ∈ J, ∀ t ∈ Finset.range p, 0 < f j t) :
    ∑ j ∈ J, γ j * negPowerMean p β (f j) ≤
      negPowerMean p β (fun t => ∑ j ∈ J, γ j * f j t) := by
  by_cases hsum0 : ∑ j ∈ J, γ j = 0
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hγ).mp hsum0
    have hl : ∑ j ∈ J, γ j * negPowerMean p β (f j) = 0 := Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_mul]
    have h0 : ∀ t, ∑ j ∈ J, γ j * f j t = 0 := fun t => Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_mul]
    rw [hl]; simp_rw [h0]; dsimp only [negPowerMean]
    rw [Real.zero_rpow (by linarith : -β ≠ 0), Finset.sum_const_zero, mul_zero,
        Real.zero_rpow (by rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hβ.ne'))]
  · rcases Finset.exists_ne_zero_of_sum_ne_zero hsum0 with ⟨j₀, hj₀, hne⟩
    have hγ₀_pos : 0 < γ j₀ := lt_of_le_of_ne (hγ j₀ hj₀) (Ne.symm hne)
    set A : ℝ := ∑ j ∈ J, γ j * negPowerMean p β (f j)
    have hA_pos : 0 < A := Finset.sum_pos' (fun j hj => mul_nonneg (hγ j hj) (negPowerMean_pos hp (hf j hj)).le)
      ⟨j₀, hj₀, mul_pos hγ₀_pos (negPowerMean_pos hp (hf j₀ hj₀))⟩
    let θ : ι → ℝ := fun j => γ j * negPowerMean p β (f j) / A
    have hθ_nn : ∀ j ∈ J, 0 ≤ θ j := fun j hj =>
      div_nonneg (mul_nonneg (hγ j hj) (negPowerMean_pos hp (hf j hj)).le) hA_pos.le
    have hθ_sum : ∑ j ∈ J, θ j = 1 := by dsimp only [θ]; rw [← Finset.sum_div, div_self hA_pos.ne']
    have hpt : ∀ t ∈ Finset.range p,
        ((∑ j ∈ J, γ j * f j t) / A) ^ (-β) ≤ ∑ j ∈ J, θ j * (f j t / negPowerMean p β (f j)) ^ (-β) := fun t ht => by
      have hrepr : (∑ j ∈ J, γ j * f j t) / A = ∑ j ∈ J, θ j * (f j t / negPowerMean p β (f j)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [θ]; field_simp [(negPowerMean_pos hp (hf j hj)).ne', hA_pos.ne']
      rw [hrepr]
      exact (statSyracuseDensity_convex_domination_family.2.1 β hβ).map_sum_le hθ_nn hθ_sum
        (fun j hj => div_pos (hf j hj t ht) (negPowerMean_pos hp (hf j hj)))
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hsum_t := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (one_div_pos.mpr hp_pos).le
    have hRHS : (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, ∑ j ∈ J, θ j * (f j t / negPowerMean p β (f j)) ^ (-β) = 1 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun j hj => ?_).trans hθ_sum
      rw [← Finset.mul_sum]
      have hm_pos : 0 < negPowerMean p β (f j) := negPowerMean_pos hp (hf j hj)
      have hpow : ∑ t ∈ Finset.range p, (f j t / negPowerMean p β (f j)) ^ (-β) =
          (negPowerMean p β (f j)) ^ β * ∑ t ∈ Finset.range p, (f j t) ^ (-β) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [Real.div_rpow (hf j hj t ht).le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, neg_neg, mul_comm]
      have hm_pow : (negPowerMean p β (f j)) ^ (-β) = (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (f j t) ^ (-β) := by
        unfold negPowerMean; rw [← Real.rpow_mul (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun t ht => Real.rpow_nonneg (hf j hj t ht).le _)),
          show (-1 / β) * (-β) = 1 by field_simp [hβ.ne'], Real.rpow_one]
      rw [hpow, show (1 / (p : ℝ)) * (θ j * ((negPowerMean p β (f j)) ^ β * ∑ t ∈ Finset.range p, (f j t) ^ (-β))) =
        θ j * ((negPowerMean p β (f j)) ^ β * ((1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (f j t) ^ (-β))) by ring,
        ← hm_pow, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hLHS : (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, ((∑ j ∈ J, γ j * f j t) / A) ^ (-β) =
        A ^ β * ((1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (∑ j ∈ J, γ j * f j t) ^ (-β)) := by
      have hrew : ∑ t ∈ Finset.range p, ((∑ j ∈ J, γ j * f j t) / A) ^ (-β) =
          A ^ β * ∑ t ∈ Finset.range p, (∑ j ∈ J, γ j * f j t) ^ (-β) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [Real.div_rpow (Finset.sum_nonneg fun j hj => mul_nonneg (hγ j hj) (hf j hj t ht).le) hA_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hA_pos.le, neg_neg, mul_comm]
      rw [hrew]; ring
    rw [hRHS, hLHS] at hsum_t
    have hmean_le : (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (∑ j ∈ J, γ j * f j t) ^ (-β) ≤ A ^ (-β) := by
      have hm := mul_le_mul_of_nonneg_left hsum_t (Real.rpow_pos_of_pos hA_pos (-β)).le
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hm
    have hl_pos : 0 < (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, (∑ j ∈ J, γ j * f j t) ^ (-β) :=
      mul_pos (one_div_pos.mpr hp_pos) (Finset.sum_pos (fun t ht => Real.rpow_pos_of_pos
        (Finset.sum_pos' (fun j hj => mul_nonneg (hγ j hj) (hf j hj t ht).le)
          ⟨j₀, hj₀, mul_pos hγ₀_pos (hf j₀ hj₀ t ht)⟩) _) (Finset.nonempty_range_iff.mpr hp.ne'))
    have hr := Real.rpow_le_rpow_of_nonpos hl_pos hmean_le
      (show -1 / β ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    rwa [← Real.rpow_mul hA_pos.le, show -β * (-1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at hr

/-! ## 3. Fibre Bijection & Operator Commutation (`rmLiftOp ∘ T ≤ T ∘ rmLiftOp`) -/

private lemma rm_affine_mul2_bijOn_range {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (a b : ℕ) :
    Set.BijOn (fun t => (a + 2 ^ b * t) % p) (Finset.range p : Set ℕ) (Finset.range p : Set ℕ) := by
  have hmaps : Set.MapsTo (fun t => (a + 2 ^ b * t) % p) (Finset.range p : Set ℕ) (Finset.range p : Set ℕ) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hcop : Nat.Coprime (2 ^ b) p :=
    (show Nat.Coprime 2 p by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hd
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).pow_left b
  have hinj : Set.InjOn (fun t => (a + 2 ^ b * t) % p) (Finset.range p : Set ℕ) := fun t₁ ht₁ t₂ ht₂ heq => by
    have hm : (a : ℤ) + ((2 ^ b : ℕ) : ℤ) * (t₁ : ℤ) ≡ (a : ℤ) + ((2 ^ b : ℕ) : ℤ) * (t₂ : ℤ) [ZMOD (p : ℤ)] :=
      by exact_mod_cast heq
    rcases Int.modEq_iff_dvd.mp hm with ⟨q, hq⟩
    have hcopZ : IsCoprime (p : ℤ) ((2 ^ b : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
    rcases hcopZ.dvd_of_dvd_mul_left (⟨q, by linarith⟩ : (p : ℤ) ∣ ((2 ^ b : ℕ) : ℤ) * ((t₂ : ℤ) - (t₁ : ℤ))) with ⟨r, hr⟩
    have ht1_lt : t₁ < p := Finset.mem_range.mp ht₁
    have ht2_lt : t₂ < p := Finset.mem_range.mp ht₂
    have hr0 : r = 0 := by
      have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [show (p : ℤ) * r ≤ -(p : ℤ) by nlinarith]
      · linarith [show (p : ℤ) ≤ (p : ℤ) * r by nlinarith]
    rw [hr0, mul_zero] at hr; omega
  have himg : (Finset.range p).image (fun t => (a + 2 ^ b * t) % p) = Finset.range p :=
    Finset.eq_of_subset_of_card_le (fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩; exact hmaps ht) (Finset.card_image_of_injOn hinj).ge
  exact ⟨hmaps, hinj, fun y hy => by rcases Finset.mem_image.mp (himg ▸ hy) with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩⟩

private lemma rm_fibre_dualCP_struct {p k : ℕ} {c : ℤ} (W : ℕ → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    {s : ℕ} (_hs : s ∈ coprimeModP p (k + 1)) (j : ℕ) :
    let v := mul2PowP p (k + 1) j s
    (∀ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = v →
      ∃ q₀ : ℕ, ∀ t ∈ Finset.range p,
        dualCP p c (k + 2) W (mul2PowP p (k + 2) j (s + t * p ^ (k + 1))) =
          W (u + ((q₀ + 2 ^ (j + 1) * t) % p) * p ^ k)) ∧
    ((∀ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u ≠ v) →
      ∀ t ∈ Finset.range p,
        dualCP p c (k + 2) W (mul2PowP p (k + 2) j (s + t * p ^ (k + 1))) = 0) := by
  intro v
  have hpow1 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
  have hpow2 : p ^ (k + 2) = p * p ^ (k + 1) := pow_succ' p (k + 1)
  have hpk2_pos : (0 : ℤ) < ((p ^ (k + 2) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k + 2)
  have hvt_mod : ∀ t : ℕ, mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) % p ^ (k + 1) = v := fun t => by
    dsimp only [v]; unfold mul2PowP
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ _)), mul_add,
        show 2 ^ j * (t * p ^ (k + 1)) = (2 ^ j * t) * p ^ (k + 1) by ring, Nat.add_mul_mod_self_right]
  constructor
  · intro u hu hchild
    set v₀ := mul2PowP p (k + 2) j s
    have h2v0 : (2 : ℤ) * (v₀ : ℤ) ≡ (p : ℤ) * (u : ℤ) + c [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      have hm : (v₀ : ℤ) ≡ (v : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
        change (v₀ : ℤ) % _ = (v : ℤ) % _
        rw [← Int.natCast_emod, show v₀ % p ^ (k + 1) = v by simpa using hvt_mod 0,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.mod_lt _ (pow_pos hp.pos (k + 1)))]
      exact (hm.mul_left 2).trans (hchild ▸ two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 1) hp hp_odd)
    rcases Int.modEq_iff_dvd.mp h2v0.symm with ⟨q, hq⟩
    set q₀ : ℕ := (q % (p : ℤ)).toNat
    have hq0_eq : (q₀ : ℤ) = q % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
    refine ⟨q₀, fun t _ => ?_⟩
    set d_t : ℕ := (q₀ + 2 ^ (j + 1) * t) % p
    set u_t : ℕ := u + d_t * p ^ k
    have hut_mem : u_t ∈ coprimeModP p (k + 1) :=
      mem_fib_coprimeModP hp hk hu (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
    have hcong : (2 : ℤ) * (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) : ℤ) ≡
        (p : ℤ) * (u_t : ℤ) + c [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] := by
      have hvt_c : (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) : ℤ) ≡
          (v₀ : ℤ) + ((2 ^ j * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] := by
        dsimp only [v₀]; unfold mul2PowP
        have h1 : (((2 ^ j * (s + t * p ^ (k + 1)) : ℕ) : ℤ) % ((p ^ (k + 2) : ℕ) : ℤ)) ≡
            ((2 ^ j * (s + t * p ^ (k + 1)) : ℕ) : ℤ) [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] := Int.mod_modEq _ _
        have h2 : (((2 ^ j * s : ℕ) : ℤ) % ((p ^ (k + 2) : ℕ) : ℤ)) ≡
            ((2 ^ j * s : ℕ) : ℤ) [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] := Int.mod_modEq _ _
        have h3 : ((2 ^ j * (s + t * p ^ (k + 1)) : ℕ) : ℤ) =
            ((2 ^ j * s : ℕ) : ℤ) + ((2 ^ j * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
        have h4 : ((2 ^ j * s : ℕ) : ℤ) + ((2 ^ j * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) ≡
            (((2 ^ j * s : ℕ) : ℤ) % ((p ^ (k + 2) : ℕ) : ℤ)) +
              ((2 ^ j * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] :=
          h2.symm.add_right _
        exact_mod_cast (h1.trans (h3 ▸ h4))
      have hdt_c : (d_t : ℤ) ≡ q + ((2 ^ (j + 1) * t : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        dsimp only [d_t]
        rw [Int.natCast_emod, Int.natCast_add, hq0_eq]
        exact (Int.mod_modEq _ _).trans ((Int.mod_modEq q (p : ℤ)).add_right _)
      rcases Int.modEq_iff_dvd.mp hdt_c.symm with ⟨m, hm⟩
      have hmid : (2 : ℤ) * ((v₀ : ℤ) + ((2 ^ j * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ)) ≡
          (p : ℤ) * (u_t : ℤ) + c [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨m, ?_⟩
        have hpk1Z : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hpow1
        have hpk2Z : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hpow2
        have h2j : (2 : ℤ) * ((2 ^ j * t : ℕ) : ℤ) = ((2 ^ (j + 1) * t : ℕ) : ℤ) := by push_cast [pow_succ']; ring
        have hutZ : (u_t : ℤ) = (u : ℤ) + (d_t : ℤ) * ((p ^ k : ℕ) : ℤ) := by dsimp only [u_t]; push_cast; rfl
        rw [hutZ, hpk2Z, mul_add, show (p : ℤ) * ((d_t : ℤ) * ((p ^ k : ℕ) : ℤ)) = (d_t : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) by rw [hpk1Z]; ring]
        linear_combination -hq + ((p ^ (k + 1) : ℕ) : ℤ) * hm - h2j * ((p ^ (k + 1) : ℕ) : ℤ)
      exact (hvt_c.mul_left 2).trans hmid
    have h2inv : (2 : ℤ) * (((p ^ (k + 2) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 2) : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 2)
    have hchild_t : oddChildModP p c (k + 2) u_t = mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) := by
      have hm := (hcong.trans (two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k + 2) (u := u_t) hp hp_odd).symm).mul_left
        (((p ^ (k + 2) + 1) / 2 : ℕ) : ℤ)
      have hc2 : ∀ x : ℤ, (((p ^ (k + 2) + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((p ^ (k + 2) : ℕ) : ℤ)] :=
        fun x => Int.modEq_iff_dvd.mpr ⟨-x, by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2inv]; ring⟩
      have hfin := ((hc2 _).symm.trans (hm.trans (hc2 _))).symm
      have hl1 : oddChildModP p c (k + 2) u_t < p ^ (k + 2) := by
        have hnnZ := Int.emod_nonneg (((p : ℤ) * (u_t : ℤ) + c) * (((p ^ (k + 2) + 1) / 2 : ℕ) : ℤ)) hpk2_pos.ne'
        have hltZ := Int.emod_lt_of_pos (((p : ℤ) * (u_t : ℤ) + c) * (((p ^ (k + 2) + 1) / 2 : ℕ) : ℤ)) hpk2_pos
        exact_mod_cast (show ((oddChildModP p c (k + 2) u_t : ℕ) : ℤ) < ((p ^ (k + 2) : ℕ) : ℤ) by
          unfold oddChildModP; rwa [Int.toNat_of_nonneg hnnZ])
      have hfinZ : ((oddChildModP p c (k + 2) u_t : ℕ) : ℤ) =
          ((mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) : ℕ) : ℤ) := by
        change ((oddChildModP p c (k + 2) u_t : ℕ) : ℤ) % ((p ^ (k + 2) : ℕ) : ℤ) =
          ((mul2PowP p (k + 2) j (s + t * p ^ (k + 1)) : ℕ) : ℤ) % ((p ^ (k + 2) : ℕ) : ℤ) at hfin
        rwa [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hl1),
             Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.mod_lt _ (pow_pos hp.pos _))] at hfin
      exact_mod_cast hfinZ
    rw [← hchild_t]; exact dualCP_oddChildModP_eq hp hp_odd (by omega : 1 ≤ k + 1) hut_mem
  · intro hnone t _; unfold dualCP; rw [show k + 2 - 1 = k + 1 by omega]
    refine Finset.sum_eq_zero fun u' hu' => ?_
    split_ifs with heq
    · exfalso; have hm := oddChildModP_mod_step (c := c) (k := k) hp hp_odd u'
      rw [heq, hvt_mod t] at hm; exact hnone (u' % p ^ k) (mod_pow_mem_coprimeModP hp hk hu') hm.symm
    · rfl

private lemma rm_cycle_collapse {p k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) {g : ℕ → ℝ}
    {s : ℕ} (hs : s ∈ coprimeModP p (k + 1)) :
    let D1 := Nat.totient (p ^ (k + 1))
    let D2 := Nat.totient (p ^ (k + 2))
    let q := (2 : ℝ) ^ (-α)
    (1 - q ^ D2)⁻¹ * ∑ j ∈ Finset.range D2, (q ^ j * ((p : ℝ) * (1 - q))) * g (mul2PowP p (k + 1) j s) =
      (1 - q ^ D1)⁻¹ * ∑ i ∈ Finset.range D1, (q ^ i * ((p : ℝ) * (1 - q))) * g (mul2PowP p (k + 1) i s) := by
  intro D1 D2 q
  have hD2_eq : D2 = p * D1 := by
    dsimp only [D1, D2]
    rw [totient_prime_pow_mul hp (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ k + 2),
        show k + 2 - (k + 1) = 1 by omega, pow_one]
  have hs_lt : s < p ^ (k + 1) := (coprimeModP_mem_iff.mp hs).1
  have hper : ∀ a i : ℕ, mul2PowP p (k + 1) (a * D1 + i) s = mul2PowP p (k + 1) i s := fun a i => by
    have h1 : ∀ a : ℕ, mul2PowP p (k + 1) (a * D1) s = s := by
      intro a; induction a with
      | zero => simp [mul2PowP_zero hs_lt]
      | succ a ih =>
          rw [show (a + 1) * D1 = D1 + a * D1 by ring]; unfold mul2PowP at ih ⊢
          rw [pow_add, mul_assoc, ← Nat.mul_mod_mod (2 ^ D1), ih]; exact mul2PowP_totient hp hp_odd hs_lt
    unfold mul2PowP at h1 ⊢
    rw [pow_add, mul_comm (2 ^ (a * D1)), mul_assoc, ← Nat.mul_mod_mod (2 ^ i), h1 a]
  set x : ℝ := q ^ D1
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx_lt1 : x < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  have hxp : x ^ p = q ^ D2 := by dsimp only [x]; rw [← pow_mul, hD2_eq, mul_comm]
  have h1xp_pos : 0 < 1 - x ^ p := by
    rw [hxp]; linarith [pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos (k + 2))).ne']
  set S1 : ℝ := ∑ i ∈ Finset.range D1, (q ^ i * ((p : ℝ) * (1 - q))) * g (mul2PowP p (k + 1) i s)
  have hblk : ∀ n : ℕ, ∑ j ∈ Finset.range (n * D1), (q ^ j * ((p : ℝ) * (1 - q))) * g (mul2PowP p (k + 1) j s) =
      (∑ a ∈ Finset.range n, x ^ a) * S1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [show (n + 1) * D1 = n * D1 + D1 by ring, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
        congr 1; dsimp only [S1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hper n i, show q ^ (n * D1 + i) = x ^ n * q ^ i by dsimp only [x]; rw [pow_add, ← pow_mul, mul_comm D1 n]]; ring
  rw [hD2_eq, hblk p, geom_sum_eq hx_lt1.ne p,
      show (x ^ p - 1) / (x - 1) = (1 - x ^ p) / (1 - x) by
        field_simp [sub_ne_zero.mpr hx_lt1.ne, sub_ne_zero.mpr hx_lt1.ne.symm]; ring,
      show q ^ (p * D1) = x ^ p by rw [← hD2_eq, ← hxp]]
  field_simp [h1xp_pos.ne', (show 1 - x ≠ 0 by linarith)]

/-- Commutation inequality `rmLiftOp (rmOp w) ≤ rmOp (rmLiftOp w)` (finite `β > 0`). -/
theorem rmLiftOp_rmOp_le_rmOp_rmLiftOp {p k : ℕ} {c : ℤ} {α β : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α) (hβ : 0 < β)
    (hw1_pos : ∀ r ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w r)
    {s : ℕ} (hs : s ∈ coprimeModP p (k + 1)) :
    rmLiftOp p c k α (rmOp p c k α β w) s ≤
      rmOp p c (k + 1) α β (rmLiftOp p c k α w) s := by
  set D2 := Nat.totient (p ^ (k + 2)); set q := (2 : ℝ) ^ (-α); set W1 := rmLiftOp p c k α w
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden2_pos : 0 < 1 - q ^ D2 := by
    linarith [pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos (k + 2))).ne']
  let γ : ℕ → ℝ := fun j => (1 - q ^ D2)⁻¹ * (q ^ j * ((p : ℝ) * (1 - q)))
  have hγ_pos : ∀ j : ℕ, 0 < γ j := fun j =>
    mul_pos (inv_pos.mpr hden2_pos) (mul_pos (pow_pos hq_pos j) (mul_pos (by exact_mod_cast hp.pos) (by linarith)))
  let isSrc : ℕ → Prop := fun j => ∃ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j s
  let J : Finset ℕ := (Finset.range D2).filter isSrc
  have hlift_eq : ∀ t ∈ Finset.range p, rmLiftOp p c (k + 1) α W1 (s + t * p ^ (k + 1)) =
      ∑ j ∈ J, γ j * dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1))) := fun t ht => by
    rw [rmLiftOp_eq_cycle_sum hp hα W1, Finset.mul_sum]
    have hrew : ∀ j ∈ Finset.range D2,
        (1 - q ^ D2)⁻¹ * ((q ^ j * ((p : ℝ) * (1 - q))) * dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) =
        γ j * dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1))) := fun _ _ => by dsimp [γ]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter_add_sum_filter_not (Finset.range D2) isSrc,
        Finset.sum_eq_zero (s := (Finset.range D2).filter (fun j => ¬ isSrc j)) fun j hj => by
          rw [(rm_fibre_dualCP_struct W1 hp hp_odd hk hs j).2
            (fun u hu heq => (Finset.mem_filter.mp hj).2 ⟨u, hu, heq⟩) t ht, mul_zero], add_zero]
  have hsrc_eval : ∀ j ∈ J,
      (∀ t ∈ Finset.range p, 0 < dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) ∧
      negPowerMean p β (fun t => dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) =
        dualCP p c (k + 1) (rmOp p c k α β w) (mul2PowP p (k + 1) j s) := fun j hj => by
    rcases (Finset.mem_filter.mp hj).2 with ⟨u, hu, hchild⟩
    obtain ⟨q₀, hq₀⟩ := (rm_fibre_dualCP_struct W1 hp hp_odd hk hs j).1 u hu hchild
    refine ⟨fun t ht => by
      rw [hq₀ t ht]; exact hw1_pos _ (mem_fib_coprimeModP hp hk hu (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))), ?_⟩
    have heq_fn : negPowerMean p β (fun t => dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) =
        negPowerMean p β (fun t => W1 (u + ((q₀ + 2 ^ (j + 1) * t) % p) * p ^ k)) := by
      unfold negPowerMean; congr 2; exact Finset.sum_congr rfl fun t ht => by dsimp only; rw [hq₀ t ht]
    rw [heq_fn, negPowerMean_comp_perm (f := fun d => W1 (u + d * p ^ k))
          (rm_affine_mul2_bijOn_range hp hp_odd q₀ (j + 1)),
        ← hchild, dualCP_oddChildModP_eq hp hp_odd hk hu]; rfl
  have hlhs_eq : rmLiftOp p c k α (rmOp p c k α β w) s =
      ∑ j ∈ J, γ j * dualCP p c (k + 1) (rmOp p c k α β w) (mul2PowP p (k + 1) j s) := by
    rw [rmLiftOp_eq_cycle_sum hp hα (rmOp p c k α β w) s, ← rm_cycle_collapse hp hp_odd hα hs, Finset.mul_sum]
    have hrew : ∀ j ∈ Finset.range D2,
        (1 - q ^ D2)⁻¹ * ((q ^ j * ((p : ℝ) * (1 - q))) * dualCP p c (k + 1) (rmOp p c k α β w) (mul2PowP p (k + 1) j s)) =
        γ j * dualCP p c (k + 1) (rmOp p c k α β w) (mul2PowP p (k + 1) j s) := fun _ _ => by dsimp [γ]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter_add_sum_filter_not (Finset.range D2) isSrc,
        Finset.sum_eq_zero (s := (Finset.range D2).filter (fun j => ¬ isSrc j)) fun j hj => by
          unfold dualCP; rw [show k + 1 - 1 = k by omega, Finset.sum_eq_zero fun u hu => by
            split_ifs with heq; exact absurd ⟨u, hu, heq⟩ (Finset.mem_filter.mp hj).2; rfl, mul_zero], add_zero]
  rw [hlhs_eq]
  by_cases hJ : J.Nonempty
  · have hrm_eq : rmOp p c (k + 1) α β W1 s =
        negPowerMean p β (fun t => ∑ j ∈ J, γ j * dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) := by
      unfold rmOp negPowerMean; congr 2; exact Finset.sum_congr rfl fun t ht => by dsimp only; rw [hlift_eq t ht]
    rw [hrm_eq]
    calc ∑ j ∈ J, γ j * dualCP p c (k + 1) (rmOp p c k α β w) (mul2PowP p (k + 1) j s)
        = ∑ j ∈ J, γ j * negPowerMean p β (fun t => dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j (s + t * p ^ (k + 1)))) :=
            Finset.sum_congr rfl fun j hj => by rw [(hsrc_eval j hj).2]
      _ ≤ _ := negPowerMean_weighted_sum_ge J γ _ hp.pos hβ hJ (fun j _ => (hγ_pos j).le) (fun j hj => (hsrc_eval j hj).1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty]; unfold rmOp negPowerMean
    have hsum0 : ∑ t ∈ Finset.range p, (rmLiftOp p c (k + 1) α W1 (s + t * p ^ (k + 1))) ^ (-β) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [hlift_eq t ht, Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty,
            Real.zero_rpow (by linarith : -β ≠ 0)]
    rw [hsum0, mul_zero, Real.zero_rpow (by rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hβ.ne'))]

/-- Commutation inequality `rmLiftOp (rmOpInf w) ≤ rmOpInf (rmLiftOp w)` (`β = ∞`). -/
theorem rmLiftOp_rmOpInf_le_rmOpInf_rmLiftOp {p k : ℕ} {c : ℤ} {α : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α)
    {s : ℕ} (hs : s ∈ coprimeModP p (k + 1)) :
    rmLiftOp p c k α (rmOpInf p c k α w) s ≤
      rmOpInf p c (k + 1) α (rmLiftOp p c k α w) s := by
  rw [rmOpInf_eq_inf' hp.pos]; refine Finset.le_inf' _ _ fun t ht => ?_
  set D2 := Nat.totient (p ^ (k + 2)); set q := (2 : ℝ) ^ (-α); set W1 := rmLiftOp p c k α w
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden2_pos : 0 < 1 - q ^ D2 := by
    linarith [pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos (k + 2))).ne']
  rw [rmLiftOp_eq_cycle_sum hp hα (rmOpInf p c k α w) s, ← rm_cycle_collapse hp hp_odd hα hs,
      rmLiftOp_eq_cycle_sum hp hα W1 (s + t * p ^ (k + 1))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hq_pos.le j) (mul_nonneg (Nat.cast_nonneg _) (by linarith))))
    (inv_pos.mpr hden2_pos).le
  by_cases hsrc : ∃ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j s
  · rcases hsrc with ⟨u, hu, hchild⟩
    obtain ⟨q₀, hq₀⟩ := (rm_fibre_dualCP_struct W1 hp hp_odd hk hs j).1 u hu hchild
    rw [hq₀ t ht, ← hchild, dualCP_oddChildModP_eq hp hp_odd hk hu, rmOpInf_eq_inf' hp.pos]
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
  · push Not at hsrc; rw [(rm_fibre_dualCP_struct W1 hp hp_odd hk hs j).2 hsrc t ht]
    unfold dualCP; rw [show k + 1 - 1 = k by omega, Finset.sum_eq_zero fun u hu => by
      split_ifs with heq; exact absurd heq (hsrc u hu); rfl]

/-- Strict positivity propagation `0 < rmLiftOp w → 0 < rmLiftOp (rmLiftOp w)`. -/
lemma rmLiftOp_pos_of_lower_pos {p k : ℕ} {c : ℤ} {α : ℝ} {w : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α)
    (hw1_pos : ∀ r ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w r)
    {s : ℕ} (hs : s ∈ coprimeModP p (k + 2)) :
    0 < rmLiftOp p c (k + 1) α (rmLiftOp p c k α w) s := by
  set D2 := Nat.totient (p ^ (k + 2)); set q := (2 : ℝ) ^ (-α); set W1 := rmLiftOp p c k α w
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden2_pos : 0 < 1 - q ^ D2 := by
    linarith [pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos (k + 2))).ne']
  have hsm_mod := mod_pow_mem_coprimeModP hp (by omega : 1 ≤ k + 1) hs
  have hpos_mod : 0 < rmLiftOp p c k α w (s % p ^ (k + 1)) := hw1_pos (s % p ^ (k + 1)) hsm_mod
  rw [rmLiftOp_eq_cycle_sum hp hα w (s % p ^ (k + 1))] at hpos_mod
  have hsum_pos : 0 < ∑ j ∈ Finset.range (Nat.totient (p ^ (k + 1))),
      (q ^ j * ((p : ℝ) * (1 - q))) * dualCP p c (k + 1) w (mul2PowP p (k + 1) j (s % p ^ (k + 1))) := by
    have hd1 : 0 < 1 - q ^ Nat.totient (p ^ (k + 1)) := by
      linarith [pow_lt_one₀ hq_pos.le hq_lt1 (Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))).ne']
    nlinarith [inv_pos.mpr hd1]
  have hne0 : ∃ j ∈ Finset.range (Nat.totient (p ^ (k + 1))),
      dualCP p c (k + 1) w (mul2PowP p (k + 1) j (s % p ^ (k + 1))) ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∑ j ∈ Finset.range (Nat.totient (p ^ (k + 1))),
        (q ^ j * ((p : ℝ) * (1 - q))) * dualCP p c (k + 1) w (mul2PowP p (k + 1) j (s % p ^ (k + 1))) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hall j hj, mul_zero]
    linarith
  rcases hne0 with ⟨j, hj, hjne⟩
  have hsrc : ∃ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j (s % p ^ (k + 1)) := by
    by_contra hno; push Not at hno; apply hjne; unfold dualCP; rw [show k + 1 - 1 = k by omega]
    exact Finset.sum_eq_zero fun u hu => by split_ifs with heq; exact absurd heq (hno u hu); rfl
  rcases hsrc with ⟨u, hu, hchild⟩
  have hs_decomp : s = s % p ^ (k + 1) + (s / p ^ (k + 1)) * p ^ (k + 1) := by
    rw [mul_comm]; exact (Nat.mod_add_div s (p ^ (k + 1))).symm
  have ht_lt : s / p ^ (k + 1) < p :=
    (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← pow_succ' p (k + 1)]; exact (coprimeModP_mem_iff.mp hs).1)
  obtain ⟨q₀, hq₀⟩ := (rm_fibre_dualCP_struct W1 hp hp_odd hk hsm_mod j).1 u hu hchild
  have hj_lt : j < D2 := (Finset.mem_range.mp hj).trans_le (by
    dsimp only [D2]; rw [totient_prime_pow_mul hp (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ k + 2)]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have hd_pos : 0 < dualCP p c (k + 2) W1 (mul2PowP p (k + 2) j s) := by
    rw [hs_decomp, hq₀ (s / p ^ (k + 1)) (Finset.mem_range.mpr ht_lt)]
    exact hw1_pos _ (mem_fib_coprimeModP hp hk hu (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)))
  rw [rmLiftOp_eq_cycle_sum hp hα W1 s]
  refine mul_pos (inv_pos.mpr hden2_pos) (Finset.sum_pos' (fun i _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hq_pos.le i) (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      (Finset.sum_nonneg fun r hr => by
        split_ifs; exact (hw1_pos r (by simpa [show k + 2 - 1 = k + 1 by omega] using hr)).le; exact le_rfl))
    ⟨j, Finset.mem_range.mpr hj_lt,
      mul_pos (mul_pos (pow_pos hq_pos j) (mul_pos (by exact_mod_cast hp.pos) (by linarith))) hd_pos⟩)

end

end CollatzAnalytic.ReverseMinkowskiOperatorBase

/- APAF Bioinformatics | ReverseMinkowskiOperatorBase.lean | Approved | 2026-12-28 -/
