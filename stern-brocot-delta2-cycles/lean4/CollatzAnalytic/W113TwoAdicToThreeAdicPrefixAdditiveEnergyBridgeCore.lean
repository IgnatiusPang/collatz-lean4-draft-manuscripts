/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore

/-!
# Exact `2`-Adic-to-`3`-Adic Prefix Additive-Energy Bridge (`Track 73B`, `#502`)

Eliminates `2`-adic carry wrap-around from the asymmetric prefix measure `cutPrefixMeasure`:

1. **Bounded Wrap Congruence Modulo `3^{A₁}` (`0` Premises):**
   Any `q₁`-collision `q₁(u) + q₁(v) = q₁(w) + q₁(z)` in `ZMod (2^M)` lifts via `#497` to
   `3^{A₁} Δ_r + Δ_wordC = t * 2^{K₁ + K₂ + M}` with `|t| ≤ T := (2 * 3^{A₁} * (2^{K₁ + K₂} + 2^{K₁})) / 2^{K₁ + K₂ + M}`.
   Reducing modulo `3^{A₁}` annihilates `3^{A₁} Δ_r`, forcing
   `((Δ_wordC : ℤ) : ZMod (3^{A₁})) = ((t * 2^{K₁ + K₂ + M} : ℤ) : ZMod (3^{A₁}))`.
2. **General Shifted Additive-Energy & Pushforward Lemma (`0` Premises):**
   Proves `∑ x : ZMod N, g x * g (x - c) ≤ ∑ x : ZMod N, g x ^ 2` and identifies the shifted
   collision count of any pushforward measure `f : α → ZMod N` with `|U|⁴ * ∑ g x * g (x - c)`.
3. **Exact `2`-Adic-to-`3`-Adic Energy Bridge (`0` Premises):**
   Proves `E_+^{(2^M)}(μ₁) ≤ (2 * T + 1) * E_+^{(3^{A₁})}(ν₁)` and deduces
   `E_+^{(2^M)}(μ₁) ≤ 18 * C₃ / 2^M` whenever `2^M ≤ 3^{A₁} ≤ |U₁|^2` and
   `E_+^{(3^{A₁})}(ν₁) ≤ C₃ * (1 / |U₁|^2 + 1 / 3^{A₁})`.
-/

namespace CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

private instance instNeZeroTwoPow23B (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

private instance instNeZeroThreePow23B (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-- General additive energy `E_+^{(N)}(ν) = ∑_x (ν * ν)(x)^2` on `ZMod N`. -/
def zmodAdditiveEnergyMod (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) : ℝ :=
  ∑ x : ZMod N, addGroupConv ν ν x ^ 2

/-- Empirical `3`-adic `wordC` measure on `ZMod (3^{A₁})` supported on a finite word slice `U₁`. -/
noncomputable def wordCThreeAdicMeasure (K₁ A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool))
    (r : ZMod (3 ^ A₁)) : ℝ :=
  if U₁.Nonempty then
    ((U₁.filter (fun u => (wordC K₁ (extendWord K₁ u) : ZMod (3 ^ A₁)) = r)).card : ℝ) /
      (U₁.card : ℝ)
  else 0

/-- Exact shifted self-convolution Cauchy-Schwarz / AM-GM bound on any `ZMod N` (`0` premises). -/
lemma zmod_shifted_additive_energy_le_self (N : ℕ) [NeZero N] (g : ZMod N → ℝ) (c : ZMod N) :
    ∑ x : ZMod N, g x * g (x - c) ≤ ∑ x : ZMod N, g x ^ 2 := by
  have hpt : ∀ x : ZMod N, g x * g (x - c) ≤ (g x ^ 2 + g (x - c) ^ 2) / 2 := fun x => by
    nlinarith [sq_nonneg (g x - g (x - c))]
  have hsum : ∑ x : ZMod N, g x * g (x - c) ≤ ∑ x : ZMod N, (g x ^ 2 + g (x - c) ^ 2) / 2 :=
    Finset.sum_le_sum fun x _ => hpt x
  have hshift : ∑ x : ZMod N, g (x - c) ^ 2 = ∑ x : ZMod N, g x ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)
  calc ∑ x : ZMod N, g x * g (x - c)
      ≤ ∑ x : ZMod N, (g x ^ 2 + g (x - c) ^ 2) / 2 := hsum
    _ = (∑ x : ZMod N, g x ^ 2 + ∑ x : ZMod N, g (x - c) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ x : ZMod N, g x ^ 2 := by rw [hshift]; ring

/-- General pushforward shifted-collision identity for empirical measures on `ZMod N` (`0` premises). -/
lemma pushforward_shift_additive_energy_eq {α : Type*} {N : ℕ} [NeZero N]
    (U : Finset α) (hU : U.Nonempty) (f : α → ZMod N) (c : ZMod N) :
    let ν : ZMod N → ℝ := fun r => ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ)
    let Q := (U ×ˢ U) ×ˢ (U ×ˢ U)
    ((Q.filter (fun q => f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2 = c)).card : ℝ) /
        (U.card : ℝ) ^ 4 =
      ∑ x : ZMod N, addGroupConv ν ν x * addGroupConv ν ν (x - c) := by
  intro ν Q
  let g := addGroupConv ν ν
  have hbucket : ∀ s : ZMod N,
      g s * (U.card : ℝ) ^ 2 =
        (((U ×ˢ U).filter (fun p => f p.1 + f p.2 = s)).card : ℝ) := fun s => by
    have hpart : (U ×ˢ U).filter (fun p => f p.1 + f p.2 = s) =
        (Finset.univ : Finset (ZMod N)).biUnion (fun y =>
          U.filter (fun u => f u = y) ×ˢ U.filter (fun v => f v = s - y)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hp; exact ⟨f p.1, ⟨hp.1.1, rfl⟩, ⟨hp.1.2, by rw [← hp.2]; ring⟩⟩
      · rintro ⟨y, ⟨hp1, hy1⟩, ⟨hp2, hy2⟩⟩; exact ⟨⟨hp1, hp2⟩, by rw [hy1, hy2]; ring⟩
    have hdisj : ((Finset.univ : Finset (ZMod N)) : Set (ZMod N)).PairwiseDisjoint
        (fun y => U.filter (fun u => f u = y) ×ˢ U.filter (fun v => f v = s - y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.1.2.symm.trans hp2.1.2)
    have hcntNat : ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = s)).card =
        ∑ y : ZMod N, (U.filter (fun u => f u = y)).card * (U.filter (fun v => f v = s - y)).card := by
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun y _ => Finset.card_product _ _
    have hcntR : (((U ×ˢ U).filter (fun p => f p.1 + f p.2 = s)).card : ℝ) =
        ∑ y : ZMod N, ((U.filter (fun u => f u = y)).card : ℝ) *
          ((U.filter (fun v => f v = s - y)).card : ℝ) := by exact_mod_cast hcntNat
    rw [hcntR]
    dsimp [g, ν, addGroupConv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU.card_pos).ne'
    field_simp [hU_ne]
  have hQ_part : Q.filter (fun q => f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2 = c) =
      (Finset.univ : Finset (ZMod N)).biUnion (fun x =>
        ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x)) ×ˢ
        ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x - c))) := by
    ext q
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hq
      refine ⟨f q.1.1 + f q.1.2, ⟨hq.1.1, rfl⟩, ⟨hq.1.2, ?_⟩⟩
      rw [← hq.2]; ring
    · rintro ⟨x, ⟨hp1, hx1⟩, ⟨hp2, hx2⟩⟩
      refine ⟨⟨hp1, hp2⟩, ?_⟩
      calc f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2
          = (f q.1.1 + f q.1.2) - (f q.2.1 + f q.2.2) := by ring
        _ = x - (x - c) := by rw [hx1, hx2]
        _ = c := by ring
  have hdisjQ : ((Finset.univ : Finset (ZMod N)) : Set (ZMod N)).PairwiseDisjoint (fun x =>
      ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x)) ×ˢ
      ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x - c))) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_product, Finset.mem_filter] at hq1 hq2
    exact hne (hq1.1.2.symm.trans hq2.1.2)
  have hQ_card : ((Q.filter (fun q => f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2 = c)).card : ℝ) =
      ∑ x : ZMod N,
        (((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x)).card : ℝ) *
        (((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x - c)).card : ℝ) := by
    have hNat : (Q.filter (fun q => f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2 = c)).card =
        ∑ x : ZMod N,
          ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x)).card *
          ((U ×ˢ U).filter (fun p => f p.1 + f p.2 = x - c)).card := by
      rw [hQ_part, Finset.card_biUnion hdisjQ]
      refine Finset.sum_congr rfl fun x _ => Finset.card_product _ _
    exact_mod_cast hNat
  have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU.card_pos).ne'
  rw [hQ_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hbucket x, ← hbucket (x - c)]
  field_simp [hU_ne]
  ring

/-! ## 1. Bounded Wrap Congruence Modulo `3^{A₁}` (`0` Premises) -/

/-- **Bounded Wrap Congruence Modulo `3^{A₁}` (`0` Premises, `#502`):**
Every `q₁`-collision `q₁(u) + q₁(v) = q₁(w) + q₁(z)` in `ZMod (2^M)` with `onesTotal = A₁` obeys
`((Δ_wordC : ℤ) : ZMod (3^{A₁})) = ((t * 2^{K₁ + K₂ + M} : ℤ) : ZMod (3^{A₁}))` for some
`|t| ≤ (2 * 3^{A₁} * (2^{K₁ + K₂} + 2^{K₁})) / 2^{K₁ + K₂ + M}`. -/
theorem cutPrefixCell_additive_collision_bounded_wrap_mod_three_pow (K₁ K₂ M A₁ : ℕ)
    (u v w z : Fin K₁ → Bool)
    (hu : onesTotal K₁ (extendWord K₁ u) = A₁) (hv : onesTotal K₁ (extendWord K₁ v) = A₁)
    (hw : onesTotal K₁ (extendWord K₁ w) = A₁) (hz : onesTotal K₁ (extendWord K₁ z) = A₁)
    (hcoll : cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v =
      cutPrefixCell K₁ K₂ M A₁ w + cutPrefixCell K₁ K₂ M A₁ z) :
    let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
      wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
    let T_bound : ℕ := (2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁)) / 2 ^ (K₁ + K₂ + M)
    ∃ t : ℤ, |t| ≤ (T_bound : ℤ) ∧
      ((Δ_wc : ℤ) : ZMod (3 ^ A₁)) = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁)) := by
  intro Δ_wc T_bound
  set L := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x)
  set q := fun x : Fin K₁ → Bool => L x / 2 ^ (K₁ + K₂)
  set r := fun x : Fin K₁ → Bool => L x % 2 ^ (K₁ + K₂)
  let Δ_q : ℤ := (q u : ℤ) + q v - q w - q z
  let Δ_r : ℤ := (r u : ℤ) + r v - r w - r z
  have hcast_eq : ((Δ_q : ℤ) : ZMod (2 ^ M)) = 0 := by
    have hq_cast : ∀ x : Fin K₁ → Bool, ((q x : ℕ) : ZMod (2 ^ M)) = cutPrefixCell K₁ K₂ M A₁ x :=
      fun _ => rfl
    dsimp [Δ_q]; push_cast; rw [hq_cast u, hq_cast v, hq_cast w, hq_cast z, hcoll]; ring
  have hdvd_q : ((2 : ℤ) ^ M) ∣ Δ_q := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd Δ_q (2 ^ M)).mp hcast_eq
  rcases hdvd_q with ⟨k_q, hk_q⟩
  have hcomb_dvd := quad_lift_mod_eq K₁ K₂ M A₁ u v w z
  change ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) at hcomb_dvd
  have hmul_div : ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * (((2 : ℤ) ^ M) * k_q))) := by
    refine ⟨(3 : ℤ) ^ A₁ * k_q, ?_⟩
    rw [show K₁ + K₂ + M = (K₁ + K₂) + M by rfl, pow_add]; ring
  have hdvd_lin : ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣ ((3 : ℤ) ^ A₁ * Δ_r + Δ_wc) := by
    have hrew : (3 : ℤ) ^ A₁ * Δ_r + Δ_wc =
        ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) -
        ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * (((2 : ℤ) ^ M) * k_q))) := by
      rw [← hk_q]; ring
    rw [hrew]; exact Int.dvd_sub hcomb_dvd hmul_div
  rcases hdvd_lin with ⟨t, ht⟩
  have hr_lt : ∀ x : Fin K₁ → Bool, (r x : ℤ) < (2 : ℤ) ^ (K₁ + K₂) := fun x => by
    exact_mod_cast Nat.mod_lt (L x) (pow_pos (by decide) (K₁ + K₂))
  have hr_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ r x := fun _ => Int.natCast_nonneg _
  have hdr_abs : |Δ_r| < 2 * (2 : ℤ) ^ (K₁ + K₂) := by
    dsimp [Δ_r]; rw [abs_lt]
    constructor <;> linarith [hr_lt u, hr_lt v, hr_lt w, hr_lt z, hr_nn u, hr_nn v, hr_nn w, hr_nn z]
  have hwc_lt : ∀ x : Fin K₁ → Bool, onesTotal K₁ (extendWord K₁ x) = A₁ →
      (wordC K₁ (extendWord K₁ x) : ℤ) < (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := fun x hx => by
    have h0 := wordC_lt_three_pow_mul_two_pow K₁ (extendWord K₁ x)
    rw [hx] at h0; exact_mod_cast h0
  have hwc_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ wordC K₁ (extendWord K₁ x) :=
    fun _ => Int.natCast_nonneg _
  have hdwc_abs : |Δ_wc| < 2 * (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := by
    dsimp [Δ_wc]; rw [abs_lt]
    constructor <;> linarith [hwc_lt u hu, hwc_lt v hv, hwc_lt w hw, hwc_lt z hz,
      hwc_nn u, hwc_nn v, hwc_nn w, hwc_nn z]
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ A₁ := by positivity
  have htot_lt : |(3 : ℤ) ^ A₁ * Δ_r + Δ_wc| < 2 * (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) + (2 : ℤ) ^ K₁) := by
    have h1 : |(3 : ℤ) ^ A₁ * Δ_r + Δ_wc| ≤ (3 : ℤ) ^ A₁ * |Δ_r| + |Δ_wc| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos h3_pos])
    have h2 : (3 : ℤ) ^ A₁ * |Δ_r| < (3 : ℤ) ^ A₁ * (2 * (2 : ℤ) ^ (K₁ + K₂)) :=
      Int.mul_lt_mul_of_pos_left hdr_abs h3_pos
    linarith
  have ht_mul_lt : (2 : ℤ) ^ (K₁ + K₂ + M) * |t| <
      2 * (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) + (2 : ℤ) ^ K₁) := by
    have h2_pos : (0 : ℤ) < (2 : ℤ) ^ (K₁ + K₂ + M) := by positivity
    rw [ht, abs_mul, abs_of_pos h2_pos] at htot_lt
    exact htot_lt
  have ht_le_bound : |t| ≤ (T_bound : ℤ) := by
    have h2_eq : ((2 ^ (K₁ + K₂ + M) * t.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ (K₁ + K₂ + M) * |t| := by
      push_cast; rfl
    have hnat_lt : 2 ^ (K₁ + K₂ + M) * t.natAbs < 2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) := by
      exact_mod_cast (h2_eq.symm ▸ ht_mul_lt)
    have hnat_le : t.natAbs ≤ T_bound := by
      rw [Nat.le_div_iff_mul_le (pow_pos (by decide) (K₁ + K₂ + M)), mul_comm]
      omega
    calc |t| = (t.natAbs : ℤ) := (Int.natCast_natAbs t).symm
      _ ≤ (T_bound : ℤ) := by exact_mod_cast hnat_le
  have hmod3 : ((Δ_wc : ℤ) : ZMod (3 ^ A₁)) = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁)) := by
    have h3zero : ((3 ^ A₁ : ℕ) : ZMod (3 ^ A₁)) = 0 := ZMod.natCast_self (3 ^ A₁)
    have ht' : (Δ_wc : ℤ) = (2 : ℤ) ^ (K₁ + K₂ + M) * t - (3 : ℤ) ^ A₁ * Δ_r := by linarith [ht]
    calc ((Δ_wc : ℤ) : ZMod (3 ^ A₁))
        = (((2 : ℤ) ^ (K₁ + K₂ + M) * t - (3 : ℤ) ^ A₁ * Δ_r : ℤ) : ZMod (3 ^ A₁)) := by rw [ht']
      _ = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁)) -
            (((3 ^ A₁ : ℕ) : ZMod (3 ^ A₁)) * (Δ_r : ZMod (3 ^ A₁))) := by push_cast; ring
      _ = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁)) := by rw [h3zero, zero_mul, sub_zero]
  exact ⟨t, ht_le_bound, hmod3⟩

/-! ## 2. Exact `2`-Adic-to-`3`-Adic Energy Bridge (`0` Premises) -/

/-- **Exact `2`-Adic-to-`3`-Adic Prefix Energy Bridge (`0` Premises, `#502`):**
For every slice `U₁` (`onesTotal = A₁`), `E_+^{(2^M)}(μ₁) ≤ (2 * T + 1) * E_+^{(3^{A₁})}(ν₁)` with
`T = (2 * 3^{A₁} * (2^{K₁ + K₂} + 2^{K₁})) / 2^{K₁ + K₂ + M}`. -/
theorem cutPrefixMeasure_additive_energy_le_three_adic_wordC_energy
    (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool))
    (hU1_ones : ∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁) :
    let T_bound : ℕ := (2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁)) / 2 ^ (K₁ + K₂ + M)
    zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) ≤
      (2 * (T_bound : ℝ) + 1) *
        zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) := by
  intro T_bound
  by_cases hU1 : U₁.Nonempty
  · let Q := (U₁ ×ˢ U₁) ×ˢ (U₁ ×ˢ U₁)
    let f2 := fun x : Fin K₁ → Bool => cutPrefixCell K₁ K₂ M A₁ x
    let f3 := fun x : Fin K₁ → Bool => (wordC K₁ (extendWord K₁ x) : ZMod (3 ^ A₁))
    let q2 : Finset (((Fin K₁ → Bool) × (Fin K₁ → Bool)) × ((Fin K₁ → Bool) × (Fin K₁ → Bool))) :=
      Q.filter (fun q => f2 q.1.1 + f2 q.1.2 - f2 q.2.1 - f2 q.2.2 = 0)
    let shifts : Finset ℤ := Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ)
    let q3 : ℤ → Finset (((Fin K₁ → Bool) × (Fin K₁ → Bool)) × ((Fin K₁ → Bool) × (Fin K₁ → Bool))) :=
      fun t => Q.filter (fun q =>
        f3 q.1.1 + f3 q.1.2 - f3 q.2.1 - f3 q.2.2 = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁)))
    have hcov : q2 ⊆ shifts.biUnion q3 := fun q hq => by
      have hqm := Finset.mem_filter.mp hq
      have hqs := Finset.mem_product.mp hqm.1
      have hq1 := Finset.mem_product.mp hqs.1
      have hq2 := Finset.mem_product.mp hqs.2
      have hcoll : cutPrefixCell K₁ K₂ M A₁ q.1.1 + cutPrefixCell K₁ K₂ M A₁ q.1.2 =
          cutPrefixCell K₁ K₂ M A₁ q.2.1 + cutPrefixCell K₁ K₂ M A₁ q.2.2 := by
        dsimp [f2] at hqm; linear_combination hqm.2
      obtain ⟨t, ht_abs, hmod3⟩ := cutPrefixCell_additive_collision_bounded_wrap_mod_three_pow K₁ K₂ M A₁
        q.1.1 q.1.2 q.2.1 q.2.2 (hU1_ones _ hq1.1) (hU1_ones _ hq1.2)
        (hU1_ones _ hq2.1) (hU1_ones _ hq2.2) hcoll
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr (abs_le.mp ht_abs),
        Finset.mem_filter.mpr ⟨hqm.1, ?_⟩⟩
      dsimp [f3]; push_cast at hmod3 ⊢; exact hmod3
    have hcard_le : (q2.card : ℝ) ≤ ∑ t ∈ shifts, (q3 t).card := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hU4_pos : (0 : ℝ) < (U₁.card : ℝ) ^ 4 := by
      have : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU1.card_pos
      positivity
    have h2_eq : zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) =
        (q2.card : ℝ) / (U₁.card : ℝ) ^ 4 := by
      have hps := pushforward_shift_additive_energy_eq U₁ hU1 f2 0
      have hμ_eq : (fun r => ((U₁.filter (fun u => f2 u = r)).card : ℝ) / (U₁.card : ℝ)) =
          cutPrefixMeasure K₁ K₂ M A₁ U₁ := by
        ext r; simp [cutPrefixMeasure, hU1, f2]
      rw [hμ_eq] at hps
      simp only [sub_zero] at hps
      unfold zmodAdditiveEnergy; simpa only [sq] using hps.symm
    have h3_le : ∀ t ∈ shifts, ((q3 t).card : ℝ) / (U₁.card : ℝ) ^ 4 ≤
        zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) := fun t _ => by
      have hps := pushforward_shift_additive_energy_eq U₁ hU1 f3
        ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁))
      have hν_eq : (fun r => ((U₁.filter (fun u => f3 u = r)).card : ℝ) / (U₁.card : ℝ)) =
          wordCThreeAdicMeasure K₁ A₁ U₁ := by
        ext r; simp [wordCThreeAdicMeasure, hU1, f3]
      rw [hν_eq] at hps
      have hsh := zmod_shifted_additive_energy_le_self (3 ^ A₁)
        (addGroupConv (wordCThreeAdicMeasure K₁ A₁ U₁) (wordCThreeAdicMeasure K₁ A₁ U₁))
        ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁))
      exact hps.trans_le hsh
    have hcard_sh : (shifts.card : ℝ) = 2 * (T_bound : ℝ) + 1 := by
      have hnat : shifts.card = 2 * T_bound + 1 := by
        dsimp [shifts]; rw [Int.card_Icc]; omega
      exact_mod_cast hnat
    calc zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁)
        = (q2.card : ℝ) / (U₁.card : ℝ) ^ 4 := h2_eq
      _ ≤ (∑ t ∈ shifts, ((q3 t).card : ℝ)) / (U₁.card : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hU4_pos.le
      _ = ∑ t ∈ shifts, ((q3 t).card : ℝ) / (U₁.card : ℝ) ^ 4 := Finset.sum_div _ _ _
      _ ≤ ∑ _t ∈ shifts, zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) :=
            Finset.sum_le_sum h3_le
      _ = (2 * (T_bound : ℝ) + 1) *
            zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sh]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU1
    have hμ0 : cutPrefixMeasure K₁ K₂ M A₁ ∅ = 0 := by ext y; simp [cutPrefixMeasure]
    have hν0 : wordCThreeAdicMeasure K₁ A₁ ∅ = 0 := by ext r; simp [wordCThreeAdicMeasure]
    simp [hU1, hμ0, hν0, zmodAdditiveEnergy, zmodAdditiveEnergyMod, addGroupConv]

/-- **Asymmetric Prefix `O(2^{-M})` Discharge from Pure `3`-Adic `wordC` Energy (`0` Premises, `#502`):**
Whenever `2^M ≤ 3^{A₁} ≤ |U₁|^2`, pure `3`-adic quasi-uniformity `E_+^{(3^{A₁})}(ν₁) ≤ C₃ * (1/|U₁|^2 + 1/3^{A₁})`
unconditionally forces `zmodAdditiveEnergy μ₁ ≤ 18 * C₃ / 2^M`. -/
theorem three_adic_wordC_energy_discharges_prefix_asymmetric_bound
    (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool))
    (hU1_ones : ∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁)
    (h_big3 : 2 ^ M ≤ 3 ^ A₁) (h_small3 : 3 ^ A₁ ≤ U₁.card ^ 2) {C₃ : ℝ} (hC3 : 0 ≤ C₃)
    (he3 : zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) ≤
      C₃ * (1 / (U₁.card : ℝ) ^ 2 + 1 / (3 : ℝ) ^ A₁)) :
    zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) ≤ 18 * C₃ / (2 : ℝ) ^ M := by
  let T_bound : ℕ := (2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁)) / 2 ^ (K₁ + K₂ + M)
  have hbridge := cutPrefixMeasure_additive_energy_le_three_adic_wordC_energy K₁ K₂ M A₁ U₁ hU1_ones
  dsimp only at hbridge
  have hT_le : (T_bound : ℝ) ≤ 4 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M := by
    have hnat : T_bound * 2 ^ (K₁ + K₂ + M) ≤ 2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) :=
      Nat.div_mul_le_self _ _
    have h2_le : 2 ^ K₁ ≤ 2 ^ (K₁ + K₂) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have hnat2 : T_bound * 2 ^ (K₁ + K₂ + M) ≤ 4 * 3 ^ A₁ * 2 ^ (K₁ + K₂) := by
      have h2_sum : 2 ^ (K₁ + K₂) + 2 ^ K₁ ≤ 2 * 2 ^ (K₁ + K₂) := by omega
      have h1 : 2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 * 3 ^ A₁ * (2 * 2 ^ (K₁ + K₂)) :=
        Nat.mul_le_mul_left _ h2_sum
      exact (hnat.trans h1).trans_eq (by ring)
    have hR : (T_bound : ℝ) * ((2 : ℝ) ^ (K₁ + K₂) * (2 : ℝ) ^ M) ≤
        4 * (3 : ℝ) ^ A₁ * (2 : ℝ) ^ (K₁ + K₂) := by
      exact_mod_cast (by simpa only [pow_add] using hnat2)
    have h2KK : (0 : ℝ) < (2 : ℝ) ^ (K₁ + K₂) := by positivity
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    rw [le_div_iff₀ h2M]
    refine le_of_mul_le_mul_right ?_ h2KK
    calc (T_bound : ℝ) * (2 : ℝ) ^ M * (2 : ℝ) ^ (K₁ + K₂)
        = (T_bound : ℝ) * ((2 : ℝ) ^ (K₁ + K₂) * (2 : ℝ) ^ M) := by ring
      _ ≤ 4 * (3 : ℝ) ^ A₁ * (2 : ℝ) ^ (K₁ + K₂) := hR
  have h2M_le_3A : (2 : ℝ) ^ M ≤ (3 : ℝ) ^ A₁ := by exact_mod_cast h_big3
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A₁ := by positivity
  have hfactor : 2 * (T_bound : ℝ) + 1 ≤ 9 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M := (one_le_div₀ h2M_pos).mpr h2M_le_3A
    linarith [hT_le, show 2 * (4 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M) + (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M =
      9 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M by ring]
  have h3A_le_U2 : (3 : ℝ) ^ A₁ ≤ (U₁.card : ℝ) ^ 2 := by exact_mod_cast h_small3
  have he3_bd : zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) ≤
      2 * C₃ / (3 : ℝ) ^ A₁ := by
    have hinv : 1 / (U₁.card : ℝ) ^ 2 ≤ 1 / (3 : ℝ) ^ A₁ :=
      one_div_le_one_div_of_le h3A_pos h3A_le_U2
    calc zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
        ≤ C₃ * (1 / (U₁.card : ℝ) ^ 2 + 1 / (3 : ℝ) ^ A₁) := he3
      _ ≤ C₃ * (1 / (3 : ℝ) ^ A₁ + 1 / (3 : ℝ) ^ A₁) :=
            mul_le_mul_of_nonneg_left (add_le_add hinv le_rfl) hC3
      _ = 2 * C₃ / (3 : ℝ) ^ A₁ := by ring
  have he3_nn : 0 ≤ zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul hfactor he3_bd he3_nn (by positivity)
  have hcancel : (9 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M) * (2 * C₃ / (3 : ℝ) ^ A₁) = 18 * C₃ / (2 : ℝ) ^ M := by
    field_simp [h3A_pos.ne', h2M_pos.ne']
    ring
  exact hbridge.trans (hmul.trans_eq hcancel)

/-- **Principal Declaration `#502` (`Track 73B`: Exact `2`-Adic-to-`3`-Adic Prefix Energy Bridge):** -/
theorem w113_two_adic_to_three_adic_prefix_additive_energy_bridge :
    (∀ (K₁ K₂ M A₁ : ℕ) (u v w z : Fin K₁ → Bool),
      onesTotal K₁ (extendWord K₁ u) = A₁ → onesTotal K₁ (extendWord K₁ v) = A₁ →
      onesTotal K₁ (extendWord K₁ w) = A₁ → onesTotal K₁ (extendWord K₁ z) = A₁ →
      cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v =
        cutPrefixCell K₁ K₂ M A₁ w + cutPrefixCell K₁ K₂ M A₁ z →
      let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
        wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
      let T_bound : ℕ := (2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁)) / 2 ^ (K₁ + K₂ + M)
      ∃ t : ℤ, |t| ≤ (T_bound : ℤ) ∧
        ((Δ_wc : ℤ) : ZMod (3 ^ A₁)) = ((t * (2 : ℤ) ^ (K₁ + K₂ + M) : ℤ) : ZMod (3 ^ A₁))) ∧
    (∀ (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool)),
      (∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁) →
      let T_bound : ℕ := (2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁)) / 2 ^ (K₁ + K₂ + M)
      zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) ≤
        (2 * (T_bound : ℝ) + 1) *
          zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)) ∧
    (∀ (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool)),
      (∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁) →
      2 ^ M ≤ 3 ^ A₁ → 3 ^ A₁ ≤ U₁.card ^ 2 → ∀ {C₃ : ℝ}, 0 ≤ C₃ →
      zmodAdditiveEnergyMod (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) ≤
        C₃ * (1 / (U₁.card : ℝ) ^ 2 + 1 / (3 : ℝ) ^ A₁) →
      zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) ≤ 18 * C₃ / (2 : ℝ) ^ M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K₁ K₂ M A₁ u v w z hu hv hw hz hcoll
    exact cutPrefixCell_additive_collision_bounded_wrap_mod_three_pow K₁ K₂ M A₁ u v w z hu hv hw hz hcoll
  · intro K₁ K₂ M A₁ U₁ hU1
    exact cutPrefixMeasure_additive_energy_le_three_adic_wordC_energy K₁ K₂ M A₁ U₁ hU1
  · intro K₁ K₂ M A₁ U₁ hU1 hb hs C₃ hC3 he3
    exact three_adic_wordC_energy_discharges_prefix_asymmetric_bound K₁ K₂ M A₁ U₁ hU1 hb hs hC3 he3

end CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore

-- APAF Bioinformatics | W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore.lean | Approved | 2026-12-17
