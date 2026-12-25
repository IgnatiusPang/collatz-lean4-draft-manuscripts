/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovWordConservationBase

/-!
# `p`-Adic Periodic-Orbit Cylinder Decay & Kakutani-Corner Exponential Suppression (`#652` Base 2)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems for every odd prime `p ≥ 3`,
every `c : ℤ` with `¬ (p ∣ c)`, every `α > 0`, every `μ > 0`, and every exact projective
two-map eigenmeasure `σ`:

1. `periodicWordPoint` and `wordLiftState_periodicWordPoint`: for any parity word `w` with
   `1 ≤ |w|₁`, the unique `p`-adic periodic orbit `x_w(r) = C_p^{(c)}(w) / (2^|w| - p^|w|₁) mod p^r`
   forms a projective sequence in `coprimeModP p r` fixed by `wordLiftState` modulo `p^{k + |w|₁}`.
2. `sigma_periodicWordPoint_iter_le` and `sigma_periodicWordPoint_tendsto_zero`: sub-critical
   periodic-orbit cylinders decay exponentially to `0`.
3. `periodicWordPoint_pos_atom_mu_floor`: converse eigenvalue lower bound from any positive atom.
4. `kakutaniCornerP`, `kakutaniCorner_oddChild_fixed`, `kakutaniCornerP_three_one`, and
   `sigma_kakutaniCorner_exp_decay` / `sigma_p3_alpha1_kakutaniCorner_le`: exponential suppression
   at the Kakutani corner (bounded by `(2 / 3)^{n + 1}` at `p = 3, α = 1`, inverting `DE-0136`).
-/

namespace CollatzAnalytic.KrasikovCycleDecayAndKakutaniBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapWordExpansionBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovWordConservationBase

/-! ## 1. Exact `p`-Adic Periodic Word Orbits -/

/-- Unique `p`-adic periodic point `x_w(r) = C_p^{(c)}(w) * (2^|w| - p^|w|₁)^{-1} mod p^r`. -/
def periodicWordPoint (p : ℕ) (c : ℤ) (w : List Bool) (r : ℕ) : ℕ :=
  ((wordAffineC p c w : ZMod (p ^ r)) *
    ((((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))⁻¹)).val

/-- Kakutani corner `y_*(p, c, r) = c / (2 - p) mod p^r` (specialisation `w = [true]`). -/
def kakutaniCornerP (p : ℕ) (c : ℤ) (r : ℕ) : ℕ :=
  periodicWordPoint p c [true] r

lemma wordDenom_isUnit_zmod {p r : ℕ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ wordOnes w) :
    IsUnit ((((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ) : ℤ) : ZMod (p ^ r))) := by
  haveI : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have hndvd_p : ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ))) := by
    intro hd
    have hpm : (p : ℤ) ∣ ((p ^ wordOnes w : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega)
    have h2pow : (p : ℤ) ∣ (2 : ℤ) ^ w.length := by
      have := dvd_add hd hpm; simpa using this
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hle : (p : ℤ) ≤ 2 :=
      Int.le_of_dvd (by decide : (0 : ℤ) < 2) (hpZ.dvd_of_dvd_pow h2pow)
    have := hp.two_le; omega
  have hcop_nat : Nat.Coprime (((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)).natAbs) (p ^ r) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right r
    intro hd; apply hndvd_p
    exact Int.natCast_dvd.mpr hd
  set dZ : ℤ := (2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)
  have hpos_d : 0 < dZ.natAbs := Int.natAbs_pos.mpr fun h0 => hndvd_p (by rw [h0]; exact dvd_zero _)
  have hisu_abs : IsUnit ((dZ.natAbs : ℕ) : ZMod (p ^ r)) :=
    (ZMod.isUnit_iff_coprime dZ.natAbs (p ^ r)).mpr hcop_nat
  rcases Int.natAbs_eq dZ with h | h
  · rw [show (dZ : ZMod (p ^ r)) = (dZ.natAbs : ZMod (p ^ r)) by
      conv_lhs => rw [h]
      exact Int.cast_natCast dZ.natAbs]
    exact hisu_abs
  · rw [show (dZ : ZMod (p ^ r)) = -(dZ.natAbs : ZMod (p ^ r)) by
      conv_lhs => rw [h]
      simp [Int.cast_neg, Int.cast_natCast]]
    exact hisu_abs.neg

lemma periodicWordPoint_modEq {p r : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ wordOnes w) :
    ((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)) * (periodicWordPoint p c w r : ℤ) ≡
      wordAffineC p c w [ZMOD ((p ^ r : ℕ) : ℤ)] := by
  haveI : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  set dZ : ℤ := (2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)
  have hu : IsUnit (dZ : ZMod (p ^ r)) := wordDenom_isUnit_zmod hp hp_odd hm
  have hinv_mul : (dZ : ZMod (p ^ r)) * (dZ : ZMod (p ^ r))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu
  have hz : ((dZ * (periodicWordPoint p c w r : ℤ) : ℤ) : ZMod (p ^ r)) =
      (wordAffineC p c w : ZMod (p ^ r)) := by
    push_cast
    unfold periodicWordPoint
    rw [ZMod.natCast_zmod_val]
    calc (dZ : ZMod (p ^ r)) * ((wordAffineC p c w : ZMod (p ^ r)) * (dZ : ZMod (p ^ r))⁻¹)
        = (wordAffineC p c w : ZMod (p ^ r)) * ((dZ : ZMod (p ^ r)) * (dZ : ZMod (p ^ r))⁻¹) := by ring
      _ = (wordAffineC p c w : ZMod (p ^ r)) := by rw [hinv_mul, mul_one]
  exact (ZMod.intCast_eq_intCast_iff _ _ (p ^ r)).mp hz

lemma periodicWordPoint_mem {p r : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ wordOnes w) (hr : 1 ≤ r) :
    periodicWordPoint p c w r ∈ coprimeModP p r := by
  haveI : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  refine coprimeModP_mem_iff.mpr ⟨ZMod.val_lt _, ?_⟩
  intro hz
  have hpx : (p : ℤ) ∣ (periodicWordPoint p c w r : ℤ) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hz
  have hmod := (periodicWordPoint_modEq (c := c) (r := r) hp hp_odd hm).of_dvd
    (show ((p : ℤ) ∣ ((p ^ r : ℕ) : ℤ)) by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0))
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  have hd_cw : (p : ℤ) ∣ wordAffineC p c w := by
    rcases hpx with ⟨q, hq⟩
    refine ⟨((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)) * q + t, ?_⟩
    rw [hq] at ht; linarith
  exact wordAffineC_not_dvd hp hp_odd hc hm hd_cw

lemma periodicWordPoint_unique {p r x : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ wordOnes w) (hx : x < p ^ r)
    (hmod : ((2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)) * (x : ℤ) ≡
      wordAffineC p c w [ZMOD ((p ^ r : ℕ) : ℤ)]) :
    x = periodicWordPoint p c w r := by
  haveI : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  set dZ : ℤ := (2 : ℤ) ^ w.length - ((p ^ wordOnes w : ℕ) : ℤ)
  have hu : IsUnit (dZ : ZMod (p ^ r)) := wordDenom_isUnit_zmod hp hp_odd hm
  have heq := (periodicWordPoint_modEq (c := c) (r := r) hp hp_odd hm).trans hmod.symm
  have hz : (dZ : ZMod (p ^ r)) * (periodicWordPoint p c w r : ZMod (p ^ r)) =
      (dZ : ZMod (p ^ r)) * (x : ZMod (p ^ r)) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ (p ^ r)).mpr heq
    dsimp only [dZ] at this ⊢
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using this
  have hxeq : (periodicWordPoint p c w r : ZMod (p ^ r)) = (x : ZMod (p ^ r)) :=
    hu.mul_left_cancel hz
  have hnm : periodicWordPoint p c w r % p ^ r = x % p ^ r :=
    (ZMod.natCast_eq_natCast_iff _ _ (p ^ r)).mp hxeq
  have hpw_lt : periodicWordPoint p c w r < p ^ r := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt hpw_lt, Nat.mod_eq_of_lt hx] at hnm
  exact hnm.symm

lemma periodicWordPoint_mod_pow {p r₁ r₂ : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ wordOnes w) (hle : r₁ ≤ r₂) :
    periodicWordPoint p c w r₂ % p ^ r₁ = periodicWordPoint p c w r₁ := by
  refine periodicWordPoint_unique hp hp_odd hm (Nat.mod_lt _ (pow_pos hp.pos r₁)) ?_
  have h1 := (periodicWordPoint_modEq (c := c) (r := r₂) hp hp_odd hm).of_dvd
    (show ((p ^ r₁ : ℕ) : ℤ) ∣ ((p ^ r₂ : ℕ) : ℤ) by exact_mod_cast Nat.pow_dvd_pow p hle)
  have hm_x : ((periodicWordPoint p c w r₂ % p ^ r₁ : ℕ) : ℤ) ≡
      (periodicWordPoint p c w r₂ : ℤ) [ZMOD ((p ^ r₁ : ℕ) : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (periodicWordPoint p c w r₂) (p ^ r₁)
  exact (hm_x.mul_left _).trans h1

/-- **Periodic-Orbit Fixed-Point Law (`0` Axioms):**
`wordLiftState p c k (periodicWordPoint p c w k) w = periodicWordPoint p c w (k + |w|₁)`. -/
theorem wordLiftState_periodicWordPoint {p k : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ wordOnes w) (hk : 1 ≤ k) :
    wordLiftState p c k (periodicWordPoint p c w k) w =
      periodicWordPoint p c w (k + wordOnes w) := by
  set m := wordOnes w
  set xk := periodicWordPoint p c w k
  set xkm := periodicWordPoint p c w (k + m)
  have hxk_mem := periodicWordPoint_mem (c := c) hp hp_odd hc hm hk
  have hxkm_mem := periodicWordPoint_mem (c := c) hp hp_odd hc hm (by omega : 1 ≤ k + m)
  have haff := wordLiftState_affine_modEq (c := c) (k₀ := k) (u := xk) hp hp_odd w
  have hmod_xk : ((p ^ m : ℕ) : ℤ) * (xk : ℤ) ≡ ((p ^ m : ℕ) : ℤ) * (xkm : ℤ)
      [ZMOD ((p ^ (k + m) : ℕ) : ℤ)] := by
    have hrel : xkm % p ^ k = xk := periodicWordPoint_mod_pow hp hp_odd hm (by omega : k ≤ k + m)
    have h1 : (xkm : ℤ) ≡ (xk : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [← hrel]; exact_mod_cast (Nat.mod_modEq xkm (p ^ k)).symm
    rcases Int.modEq_iff_dvd.mp h1.symm with ⟨s, hs⟩
    refine Int.modEq_iff_dvd.mpr ⟨s, ?_⟩
    rw [show ((p ^ (k + m) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) by
      rw [Nat.add_comm, pow_add]; push_cast; ring]
    linear_combination ((p ^ m : ℕ) : ℤ) * hs
  have hper := periodicWordPoint_modEq (c := c) (r := k + m) hp hp_odd hm
  have hrhs : ((p ^ m : ℕ) : ℤ) * (xkm : ℤ) + wordAffineC p c w ≡
      (2 : ℤ) ^ w.length * (xkm : ℤ) [ZMOD ((p ^ (k + m) : ℕ) : ℤ)] := by
    rcases Int.modEq_iff_dvd.mp hper with ⟨t, ht⟩
    exact Int.modEq_iff_dvd.mpr ⟨-t, by change _ - _ = ((p ^ (k + m) : ℕ) : ℤ) * (-t); linarith⟩
  have h2eq : (2 : ℤ) ^ w.length * (wordLiftState p c k xk w : ℤ) ≡
      (2 : ℤ) ^ w.length * (xkm : ℤ) [ZMOD ((p ^ (k + m) : ℕ) : ℤ)] :=
    haff.trans ((hmod_xk.add_right (wordAffineC p c w)).trans hrhs)
  have hcop2 : IsCoprime ((2 : ℤ) ^ w.length) ((p ^ (k + m) : ℕ) : ℤ) :=
    ((Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := ((p ^ (k + m) : ℕ) : ℤ))).mpr
      (by simpa using coprime_two_p_pow hp hp_odd (k + m))).pow_left
  have hdvd := hcop2.symm.dvd_of_dvd_mul_left (by
    have h := Int.modEq_iff_dvd.mp h2eq
    rw [show (2 : ℤ) ^ w.length * (xkm : ℤ) - (2 : ℤ) ^ w.length * (wordLiftState p c k xk w : ℤ) =
        (2 : ℤ) ^ w.length * ((xkm : ℤ) - (wordLiftState p c k xk w : ℤ)) by ring] at h
    exact h)
  have hnat : wordLiftState p c k xk w % p ^ (k + m) = xkm % p ^ (k + m) :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (wordLiftState_mem hp hp_odd hc hk hxk_mem w)).1,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hxkm_mem).1] at hnat
  exact hnat

/-! ## 2. Exponential Periodic-Orbit Cylinder Decay & Converse `μ` Floor -/

lemma sigma_periodicWordPoint_antitone {p : ℕ} {c : ℤ} {σ : ℕ → ℕ → ℝ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ wordOnes w) (hproj : IsProjectiveProbSystem p σ)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    σ r₂ (periodicWordPoint p c w r₂) ≤ σ r₁ (periodicWordPoint p c w r₁) := by
  obtain ⟨d, rfl⟩ : ∃ d, r₂ = r₁ + d := ⟨r₂ - r₁, by omega⟩
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      have hstep : σ (r₁ + d + 1) (periodicWordPoint p c w (r₁ + d + 1)) ≤
          σ (r₁ + d) (periodicWordPoint p c w (r₁ + d)) := by
        rw [← hproj.proj (r₁ + d) (by omega) _
          (periodicWordPoint_mem (c := c) hp hp_odd hc hm (by omega : 1 ≤ r₁ + d))]
        refine Finset.single_le_sum
          (fun r hr => hproj.nonneg (r₁ + d + 1) (by omega) r (Finset.mem_filter.mp hr).1)
          (Finset.mem_filter.mpr ⟨periodicWordPoint_mem hp hp_odd hc hm (by omega),
            periodicWordPoint_mod_pow hp hp_odd hm (by omega : r₁ + d ≤ r₁ + d + 1)⟩)
      exact (show σ (r₁ + (d + 1)) (periodicWordPoint p c w (r₁ + (d + 1))) ≤
          σ (r₁ + d) (periodicWordPoint p c w (r₁ + d)) by simpa [add_assoc] using hstep).trans ih

/-- **Iterated Periodic-Orbit Cylinder Decay (`0` Axioms).** -/
theorem sigma_periodicWordPoint_iter_le {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hm : 1 ≤ wordOnes w) (hk : 1 ≤ k)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP p j,
      ((p : ℝ) / 2) ^ α / μ * σ (j + 1) (oddChildModP p c (j + 1) u) +
        (2 : ℝ) ^ (-α) * σ j (div2ModP p j u) = σ j u) :
    ∀ q : ℕ,
      σ (k + q * wordOnes w) (periodicWordPoint p c w (k + q * wordOnes w)) ≤
        ((2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w / (p : ℝ) ^ ((wordOnes w : ℝ) * α)) ^ q *
          σ k (periodicWordPoint p c w k)
  | 0 => by simp
  | q + 1 => by
      have ih := sigma_periodicWordPoint_iter_le hp hp_odd hc hα hμ hm hk hproj heq q
      set ρ : ℝ := (2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w / (p : ℝ) ^ ((wordOnes w : ℝ) * α)
      have hρ_nn : 0 ≤ ρ := by positivity
      have hstep := sigma_wordLift_le (α := α) (μ := μ) hp hp_odd hc hα hμ hproj heq
        (k₀ := k + q * wordOnes w) (u := periodicWordPoint p c w (k + q * wordOnes w))
        (by omega) (periodicWordPoint_mem hp hp_odd hc hm (by omega)) w
      rw [wordLiftState_periodicWordPoint hp hp_odd hc hm (by omega)] at hstep
      have hidx : k + (q + 1) * wordOnes w = k + q * wordOnes w + wordOnes w := by ring
      rw [hidx]
      calc σ (k + q * wordOnes w + wordOnes w) (periodicWordPoint p c w (k + q * wordOnes w + wordOnes w))
          ≤ ρ * σ (k + q * wordOnes w) (periodicWordPoint p c w (k + q * wordOnes w)) := hstep
        _ ≤ ρ * (ρ ^ q * σ k (periodicWordPoint p c w k)) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (q + 1) * σ k (periodicWordPoint p c w k) := by rw [pow_succ']; ring

/-- **Sub-Critical Periodic-Orbit Vanishing (`0` Axioms).** -/
theorem sigma_periodicWordPoint_tendsto_zero {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hm : 1 ≤ wordOnes w)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP p j,
      ((p : ℝ) / 2) ^ α / μ * σ (j + 1) (oddChildModP p c (j + 1) u) +
        (2 : ℝ) ^ (-α) * σ j (div2ModP p j u) = σ j u)
    (hsub : (2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w < (p : ℝ) ^ ((wordOnes w : ℝ) * α)) :
    Tendsto (fun r : ℕ => σ (1 + r) (periodicWordPoint p c w (1 + r))) atTop (𝓝 0) := by
  set m := wordOnes w
  set ρ : ℝ := (2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ m / (p : ℝ) ^ ((m : ℝ) * α)
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ ((m : ℝ) * α) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := (div_lt_one hden_pos).mpr hsub
  have hq_top : Tendsto (fun r : ℕ => r / m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K => ⟨K * m, fun r hr => by
      exact (Nat.le_div_iff_mul_le hm).mpr hr⟩
  have hmaj : Tendsto (fun r : ℕ => ρ ^ (r / m) * σ 1 (periodicWordPoint p c w 1)) atTop (𝓝 0) := by
    simpa [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).comp hq_top).mul_const _
  refine squeeze_zero (fun r => hproj.nonneg (1 + r) (by omega) _
    (periodicWordPoint_mem hp hp_odd hc hm (by omega))) (fun r => ?_) hmaj
  have hle : 1 + (r / m) * m ≤ 1 + r := by have := Nat.div_mul_le_self r m; omega
  exact (sigma_periodicWordPoint_antitone hp hp_odd hc hm hproj (by omega) hle).trans
    (sigma_periodicWordPoint_iter_le hp hp_odd hc hα hμ hm le_rfl hproj heq (r / m))

/-- **Converse `μ` Floor from Any Positive Periodic-Orbit Atom (`0` Axioms).** -/
theorem periodicWordPoint_pos_atom_mu_floor {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hm : 1 ≤ wordOnes w)
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP p j,
      ((p : ℝ) / 2) ^ α / μ * σ (j + 1) (oddChildModP p c (j + 1) u) +
        (2 : ℝ) ^ (-α) * σ j (div2ModP p j u) = σ j u)
    (hatom : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 1 ≤ r → δ ≤ σ r (periodicWordPoint p c w r)) :
    (p : ℝ) ^ ((wordOnes w : ℝ) * α) ≤ (2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w := by
  by_contra hlt; push Not at hlt
  rcases hatom with ⟨δ, hδ, hge⟩
  have ht := sigma_periodicWordPoint_tendsto_zero hp hp_odd hc hα hμ hm hproj heq hlt
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  linarith [hr r le_rfl, hge (1 + r) (by omega)]

/-! ## 3. Kakutani-Corner Exponential Suppression (Inverting `DE-0136`) -/

/-- Exact Kakutani fixed-point law `oddChild(y_*(k)) = y_*(k + 1)`. -/
theorem kakutaniCorner_oddChild_fixed {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    oddChildModP p c (k + 1) (kakutaniCornerP p c k) = kakutaniCornerP p c (k + 1) := by
  simpa [kakutaniCornerP, wordLiftState, wordOnes] using
    wordLiftState_periodicWordPoint (p := p) (c := c) (w := [true]) hp hp_odd hc (by simp [wordOnes]) hk

/-- Exact formula `kakutaniCornerP 3 1 r = 3^r - 1` for all `r ≥ 1`. -/
theorem kakutaniCornerP_three_one {r : ℕ} (hr : 1 ≤ r) :
    kakutaniCornerP 3 1 r = 3 ^ r - 1 := by
  have h1le : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  have hlt : 3 ^ r - 1 < 3 ^ r := by omega
  symm
  refine periodicWordPoint_unique (p := 3) (c := 1) (w := [true]) (r := r)
    (by decide) (by decide) (by simp [wordOnes]) hlt ?_
  have hcast : ((3 ^ r - 1 : ℕ) : ℤ) = ((3 ^ r : ℕ) : ℤ) - 1 := by omega
  simp only [List.length_singleton, List.length_nil, pow_one, pow_zero, wordOnes,
    List.count_singleton', ↓reduceIte, wordAffineC, mul_zero, zero_add, hcast]
  exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

/-- **General Odd-Prime Kakutani-Corner Exponential Suppression (`0` Axioms).** -/
theorem sigma_kakutaniCorner_exp_decay {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP p j,
      ((p : ℝ) / 2) ^ α / μ * σ (j + 1) (oddChildModP p c (j + 1) u) +
        (2 : ℝ) ^ (-α) * σ j (div2ModP p j u) = σ j u) (n : ℕ) :
    σ (n + 1) (kakutaniCornerP p c (n + 1)) ≤
      (μ * (2 / (p : ℝ)) ^ α) ^ n * σ 1 (kakutaniCornerP p c 1) := by
  have hiter := sigma_periodicWordPoint_iter_le (w := [true]) hp hp_odd hc hα hμ
    (by simp [wordOnes]) le_rfl hproj heq n
  have hfac : (2 : ℝ) ^ ((([true] : List Bool).length : ℝ) * α) * μ ^ wordOnes [true] /
      (p : ℝ) ^ ((wordOnes [true] : ℝ) * α) = μ * (2 / (p : ℝ)) ^ α := by
    simp only [List.length_singleton, Nat.cast_one, one_mul, wordOnes, List.count_singleton', ↓reduceIte, pow_one]
    rw [Real.div_rpow (by norm_num) (by exact_mod_cast hp.pos.le)]; ring
  rw [hfac, show 1 + n * wordOnes [true] = n + 1 by simp [wordOnes]; omega] at hiter
  exact hiter

/-- **Inversion of `DE-0136` at `p = 3, α = 1`:**
Whereas linear Kirchhoff `h_r` explodes exponentially at `y_* = 3^r - 1`, every exact
two-map eigenmeasure with `0 < μ ≤ 1` satisfies `σ_{n+1}(y_*) ≤ μ^n (2/3)^{n+1} ≤ (2/3)^{n+1}`. -/
theorem sigma_p3_alpha1_kakutaniCorner_le {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ : 0 < μ) (hμ_le : μ ≤ 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (heq : ∀ j : ℕ, 1 ≤ j → ∀ u ∈ coprimeModP 3 j,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ (j + 1) (oddChildModP 3 c (j + 1) u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ j (div2ModP 3 j u) = σ j u) (n : ℕ) :
    σ (n + 1) (kakutaniCornerP 3 c (n + 1)) ≤ μ ^ n * (2 / 3 : ℝ) ^ (n + 1) ∧
    σ (n + 1) (kakutaniCornerP 3 c (n + 1)) ≤ (2 / 3 : ℝ) ^ (n + 1) := by
  have hdec := sigma_kakutaniCorner_exp_decay (p := 3) (c := c) (α := 1) (μ := μ)
    (by decide) (by decide) hc one_pos hμ hproj heq n
  have hsand := (p3_alpha1_level1_sandwich hc hμ hproj (heq 1 le_rfl)
    (kakutaniCornerP 3 c 1) (periodicWordPoint_mem (by decide) (by decide) hc (by simp [wordOnes]) le_rfl)).2
  have hb1 : σ (n + 1) (kakutaniCornerP 3 c (n + 1)) ≤ μ ^ n * (2 / 3 : ℝ) ^ (n + 1) := by
    calc σ (n + 1) (kakutaniCornerP 3 c (n + 1))
        ≤ (μ * (2 / (3 : ℝ)) ^ (1 : ℝ)) ^ n * σ 1 (kakutaniCornerP 3 c 1) := hdec
      _ ≤ (μ * (2 / 3 : ℝ)) ^ n * (2 / 3 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hsand (by positivity)
      _ = μ ^ n * (2 / 3 : ℝ) ^ (n + 1) := by rw [mul_pow, pow_succ]; ring
  have hμn : μ ^ n ≤ 1 := pow_le_one₀ hμ.le hμ_le
  exact ⟨hb1, hb1.trans (mul_le_of_le_one_left (by positivity) hμn)⟩

end

end CollatzAnalytic.KrasikovCycleDecayAndKakutaniBase

/- APAF Bioinformatics | KrasikovCycleDecayAndKakutaniBase.lean | Approved | 2026-12-24 -/
