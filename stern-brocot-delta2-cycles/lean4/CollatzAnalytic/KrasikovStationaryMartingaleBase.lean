/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovFeketeSupermultBase

/-!
# Exact Stationary `p`-Adic Martingale Cylinder-Average Conservation (`#638` Base)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) the exact cylinder-average transfer law `klCycleSum_cylinder_avg`
and inductive stationary `p`-adic martingale conservation `hStatIter_cylinder_avg_of_base`
for every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, and `M ≥ 0`.
-/

namespace CollatzAnalytic.KrasikovStationaryMartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

private lemma sum_dualCP_lifts {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    (f : ℕ → ℝ) {s : ℕ} (hs : s ∈ coprimeModP p k) :
    (∑ j ∈ Finset.range p, dualCP p c (k + 1) f (s + j * p ^ k)) =
      dualCP p c k (fun v => ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) s := by
  unfold dualCP
  rw [Finset.sum_comm]
  have hbi : (coprimeModP p (k - 1)).biUnion
      (fun v => (Finset.range p).image (fun t => v + t * p ^ (k - 1))) = coprimeModP p k := by
    ext r; rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, hr⟩; rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      exact lift_mem_coprimeModP hp hk hv (Finset.mem_range.mp ht)
    · intro hr
      obtain ⟨hd, ht⟩ := lift_decomp_eq hp hk (coprimeModP_mem_iff.mp hr).1
      exact ⟨r % p ^ (k - 1), mod_pred_mem_coprimeModP hp hk hr,
        Finset.mem_image.mpr ⟨r / p ^ (k - 1), Finset.mem_range.mpr ht, hd⟩⟩
  have hdisj : (coprimeModP p (k - 1) : Set ℕ).PairwiseDisjoint
      (fun v => (Finset.range p).image (fun t => v + t * p ^ (k - 1))) := by
    intro v₁ hv₁ v₂ hv₂ hne; refine Finset.disjoint_left.mpr ?_
    intro r h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
    have hm := congrArg (· % p ^ (k - 1)) heq
    rw [lift_mod_pred (coprimeModP_mem_iff.mp hv₁).1,
      lift_mod_pred (coprimeModP_mem_iff.mp hv₂).1] at hm
    exact hne hm.symm
  rw [show coprimeModP p (k + 1 - 1) = coprimeModP p k by simp]
  rw [← hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hinj : Set.InjOn (fun t => v + t * p ^ (k - 1)) (Finset.range p) := fun t₁ _ t₂ _ h => by
    have : 0 < p ^ (k - 1) := pow_pos hp.pos _; nlinarith
  rw [Finset.sum_image hinj]
  have hmod_child : ∀ t : ℕ, oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) % p ^ k =
      oddChildModP p c k v := fun t => by
    have hc1 := oddChildModP_cast_eq c hp (v + t * p ^ (k - 1)) (k := k + 1)
    have hc2 := oddChildModP_cast_eq c hp v (k := k)
    have hd : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ k)
    have h2k1 : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
    have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
    have hmul : (2 : ℤ) * (oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) : ℤ) ≡
        (2 : ℤ) * (oddChildModP p c k v : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      have h1 : (oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) : ℤ) ≡
          ((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) *
            (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] :=
        (hc1 ▸ Int.mod_modEq _ _).of_dvd hd
      have h2 : (oddChildModP p c k v : ℤ) ≡
          ((p : ℤ) * (v : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] :=
        hc2 ▸ Int.mod_modEq _ _
      have hr1 : (2 : ℤ) * (((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) *
            (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) ≡
          (p : ℤ) * (v : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [show (2 : ℤ) * (((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) *
              (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) * ((p ^ (k + 1) : ℕ) : ℤ) +
              ((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) by
          rw [mul_left_comm, h2k1]; ring]
        rw [Int.modEq_iff_dvd]; rcases hd with ⟨q, hq⟩
        have hpk_eq : (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] :
            p * p ^ (k - 1) = p ^ k)
        refine ⟨-((p : ℤ) * ((v + t * p ^ (k - 1) : ℕ) : ℤ) + c) * q - (t : ℤ), ?_⟩
        rw [hq]; push_cast
        have htp : (p : ℤ) * ((t : ℤ) * ((p : ℤ) ^ (k - 1))) = (t : ℤ) * ((p : ℤ) ^ k) := by
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        linarith [htp]
      have hr2 : (2 : ℤ) * (((p : ℤ) * (v : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) ≡
          (p : ℤ) * (v : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [show (2 : ℤ) * (((p : ℤ) * (v : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) * (v : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (v : ℤ) + c) by
          rw [mul_left_comm, h2k]; ring]
        rw [Int.modEq_iff_dvd]; exact ⟨-((p : ℤ) * (v : ℤ) + c), by ring⟩
      exact (h1.mul_left 2 |>.trans hr1).trans (h2.mul_left 2 |>.trans hr2).symm
    have hinv := hmul.mul_left (((p ^ k + 1) / 2 : ℕ) : ℤ)
    have hrew : ∀ x : ℤ, (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((p ^ k : ℕ) : ℤ)] :=
      fun x => by
        rw [show (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * x) = x * ((p ^ k : ℕ) : ℤ) + x by
          rw [← mul_assoc, mul_comm _ 2, h2k]; ring]
        rw [Int.modEq_iff_dvd]; exact ⟨-x, by ring⟩
    have hres := (hrew _).symm.trans (hinv.trans (hrew _))
    have hlt_c : oddChildModP p c k v < p ^ k :=
      (coprimeModP_mem_iff.mp (oddChildModP_mem hp hp_odd hc hk (r₀ := v))).1
    have hres' : (oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) : ℤ) % ((p ^ k : ℕ) : ℤ) =
        (oddChildModP p c k v : ℤ) := by
      rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt_c)] at hres
      exact hres
    exact_mod_cast hres'
  have hsum_t : (∑ t ∈ Finset.range p, ∑ j ∈ Finset.range p,
      if oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) = s + j * p ^ k then
        f (v + t * p ^ (k - 1)) else 0) =
      if oddChildModP p c k v = s then ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1)) else 0 := by
    by_cases hcs : oddChildModP p c k v = s
    · rw [ite_eq_left hcs]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmem_c := oddChildModP_mem hp hp_odd hc (by omega : 2 ≤ k + 1) (r₀ := v + t * p ^ (k - 1))
      obtain ⟨hdec, hj_lt⟩ := lift_decomp_eq hp (by omega : 2 ≤ k + 1) (coprimeModP_mem_iff.mp hmem_c).1
      rw [show k + 1 - 1 = k by omega] at hdec hj_lt
      rw [hmod_child t, hcs] at hdec
      rw [Finset.sum_eq_single (oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) / p ^ k)]
      · rw [ite_eq_left hdec.symm]
      · intro j _ hne; split_ifs with heq
        · exfalso
          have h1 : s + oddChildModP p c (k + 1) (v + t * p ^ (k - 1)) / p ^ k * p ^ k = s + j * p ^ k :=
            hdec.trans heq
          have hpk : 0 < p ^ k := pow_pos hp.pos k
          exact hne (Nat.eq_of_mul_eq_mul_right hpk (Nat.add_left_cancel h1).symm)
        · rfl
      · intro hn; exact absurd (Finset.mem_range.mpr hj_lt) hn
    · rw [ite_eq_right hcs]
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · exfalso; have hm := congrArg (· % p ^ k) heq
        rw [hmod_child t, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs).1] at hm
        exact hcs hm
      · rfl
  exact hsum_t

/-- **Exact Cylinder-Average Transfer Law** for `klCycleSum` at every `k ≥ 2`. -/
theorem klCycleSum_cylinder_avg {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, klCycleSum p c (k + 1) α f (u + j * p ^ k) =
      klCycleSum p c k α (fun v => (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) u := by
  set d := Nat.totient (p ^ k)
  set D := Nat.totient (p ^ (k + 1))
  have hD_eq : D = p * d := by
    have := totient_prime_pow_mul hp (by omega : 1 ≤ k) (Nat.le_succ k)
    simpa [show k + 1 - k = 1 by omega] using this
  have h2_lift : ∀ (i : ℕ), (Finset.range p).image (fun j => mul2PowP p (k + 1) i (u + j * p ^ k)) =
      (Finset.range p).image (fun j => mul2PowP p k i u + j * p ^ k) := fun i => by
    have hmod_i : ∀ j : ℕ, mul2PowP p (k + 1) i (u + j * p ^ k) % p ^ k = mul2PowP p k i u :=
      fun j => by
        unfold mul2PowP
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ k)),
          Nat.mul_mod, Nat.add_mul_mod_self_right, ← Nat.mul_mod]
    have hinj_i : Set.InjOn (fun j => mul2PowP p (k + 1) i (u + j * p ^ k)) (Finset.range p) :=
      fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 : (2 ^ i * (u + j₁ * p ^ k)) ≡ (2 ^ i * (u + j₂ * p ^ k)) [MOD p ^ (k + 1)] := heq
        have h2 : 2 ^ i * (j₁ * p ^ k) ≡ 2 ^ i * (j₂ * p ^ k) [MOD p ^ (k + 1)] := by
          rw [mul_add, mul_add] at h1; exact Nat.ModEq.add_left_cancel' _ h1
        have hcop : Nat.Coprime (2 ^ i) (p ^ (k + 1)) :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow i (k + 1)
        have h3 : j₁ * p ^ k ≡ j₂ * p ^ k [MOD p ^ (k + 1)] := h2.cancel_left_of_coprime hcop.symm
        have h4 : j₁ ≡ j₂ [MOD p] := by
          rw [pow_succ'] at h3
          exact Nat.ModEq.mul_right_cancel' (pow_pos hp.pos k).ne' h3
        exact h4.eq_of_lt_of_lt (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
    have hinj_rhs : Set.InjOn (fun j => mul2PowP p k i u + j * p ^ k) (Finset.range p) :=
      fun a _ b _ h => by
        have hpk : 0 < p ^ k := pow_pos hp.pos k
        exact Nat.eq_of_mul_eq_mul_right hpk (Nat.add_left_cancel h)
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      have hmem := mul2PowP_mem (j := i) hp hp_odd
        (lift_mem_coprimeModP hp (by omega : 2 ≤ k + 1) hu (Finset.mem_range.mp hj))
      obtain ⟨hdec, hlt⟩ := lift_decomp_eq hp (by omega : 2 ≤ k + 1) (coprimeModP_mem_iff.mp hmem).1
      rw [show k + 1 - 1 = k by omega] at hdec hlt
      rw [hmod_i j] at hdec
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hlt, hdec⟩
    · rw [Finset.card_image_of_injOn hinj_i, Finset.card_image_of_injOn hinj_rhs]
  have hsum_j_i : ∀ i : ℕ,
      (∑ j ∈ Finset.range p, dualCP p c (k + 1) f (mul2PowP p (k + 1) i (u + j * p ^ k))) =
      dualCP p c k (fun v => ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) (mul2PowP p k i u) :=
    fun i => by
      have hinj_L : Set.InjOn (fun j => mul2PowP p (k + 1) i (u + j * p ^ k)) (Finset.range p) :=
        fun j₁ hj₁ j₂ hj₂ heq => by
          have h1 : 2 ^ i * (u + j₁ * p ^ k) ≡ 2 ^ i * (u + j₂ * p ^ k) [MOD p ^ (k + 1)] := heq
          have h2 : 2 ^ i * (j₁ * p ^ k) ≡ 2 ^ i * (j₂ * p ^ k) [MOD p ^ (k + 1)] := by
            rw [mul_add, mul_add] at h1; exact Nat.ModEq.add_left_cancel' _ h1
          have hcop : Nat.Coprime (2 ^ i) (p ^ (k + 1)) :=
            (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow i (k + 1)
          have h3 : j₁ * p ^ k ≡ j₂ * p ^ k [MOD p ^ (k + 1)] := h2.cancel_left_of_coprime hcop.symm
          have h4 : j₁ ≡ j₂ [MOD p] := by
            rw [pow_succ'] at h3; exact Nat.ModEq.mul_right_cancel' (pow_pos hp.pos k).ne' h3
          exact h4.eq_of_lt_of_lt (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
      have hinj_R : Set.InjOn (fun j => mul2PowP p k i u + j * p ^ k) (Finset.range p) :=
        fun a _ b _ h => by have : 0 < p ^ k := pow_pos hp.pos k; nlinarith
      rw [← Finset.sum_image hinj_L, h2_lift i, Finset.sum_image hinj_R]
      exact sum_dualCP_lifts hp hp_odd hc hk f (mul2PowP_mem hp hp_odd hu)
  have hper : ∀ (t i : ℕ),
      mul2PowP p k (t * d + i) u = mul2PowP p k i u := fun t i => by
    have h1 : ∀ t : ℕ, mul2PowP p k (t * d) u = u := fun t => by
      induction t with
      | zero => simp [mul2PowP_zero (coprimeModP_mem_iff.mp hu).1]
      | succ t ih =>
          rw [show (t + 1) * d = d + t * d by ring]
          unfold mul2PowP at ih ⊢
          rw [pow_add, mul_assoc, ← Nat.mul_mod_mod (2 ^ d) (2 ^ (t * d) * u) (p ^ k), ih]
          exact mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hu).1
    unfold mul2PowP at h1 ⊢
    rw [pow_add, mul_comm (2 ^ (t * d)), mul_assoc,
      ← Nat.mul_mod_mod (2 ^ i) (2 ^ (t * d) * u) (p ^ k), h1 t]
  set x : ℝ := (2 : ℝ) ^ (-((d : ℕ) : ℝ) * α)
  have hd_pos : 0 < d := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hx_lt : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith)
  have hxp : x ^ p = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    dsimp only [x]
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [hD_eq]; push_cast; ring
  have h1xp_pos : 0 < 1 - x ^ p := by
    rw [hxp]; have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  set S_d : ℝ := ∑ i ∈ Finset.range d,
    (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
      dualCP p c k (fun v => ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) (mul2PowP p k i u)
  have hblock : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n * d),
        (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k (fun v => ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) (mul2PowP p k i u)) =
      (∑ t ∈ Finset.range n, x ^ t) * S_d := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, Finset.sum_range_succ,
          add_mul, ih]
        congr 1; dsimp only [S_d]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hper n i]
        have hpw : x ^ n * (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-(((n * d + i : ℕ) : ℝ) * α)) := by
          dsimp only [x]
          rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have heq_neg : -(((n * d + i : ℕ) : ℝ) * α) = -((n * d + i : ℕ) : ℝ) * α := by ring
        rw [heq_neg] at hpw; rw [← hpw]; ring
  have hgeom : (∑ t ∈ Finset.range p, x ^ t) = (1 - x ^ p) / (1 - x) := by
    rw [geom_sum_eq hx_lt.ne p]; field_simp [sub_ne_zero.mpr hx_lt.ne, sub_ne_zero.mpr hx_lt.ne.symm]; ring
  have hL : (∑ j ∈ Finset.range p, klCycleSum p c (k + 1) α f (u + j * p ^ k)) =
      (1 - x)⁻¹ * S_d := by
    unfold klCycleSum; rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ i ∈ Finset.range D, ∑ j ∈ Finset.range p,
        (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (k + 1) f (mul2PowP p (k + 1) i (u + j * p ^ k)) =
        ∑ i ∈ Finset.range D, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c k (fun v => ∑ t ∈ Finset.range p, f (v + t * p ^ (k - 1))) (mul2PowP p k i u) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hsum_j_i i]
    rw [h1, hD_eq, hblock p, hgeom, ← hxp]
    field_simp [h1xp_pos.ne', (show 1 - x ≠ 0 by linarith)]
  rw [hL, klCycleSum_const_mul]
  change (1 / (p : ℝ)) * ((1 - x)⁻¹ * S_d) = (1 / (p : ℝ)) * ((1 - x)⁻¹ * S_d)
  rfl

/-- **Exact Stationary `p`-Adic Martingale Conservation** across all `M ≥ 0` from any
level-`1` stationary seed `g₀` satisfying `(1/p) * ∑_{j<p} klCycleSum p c 2 α g₀ (u + j*p) = λ * g₀ u`. -/
theorem hStatIter_cylinder_avg_of_base {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (g₀ : ℕ → ℝ)
    (hbase : ∀ u ∈ coprimeModP p 1,
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, klCycleSum p c 2 α g₀ (u + j * p) =
        kirchhoffLamP p α * g₀ u) :
    ∀ (M : ℕ), ∀ u ∈ coprimeModP p (1 + M),
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
        (klLiftIter p c α 1 g₀ (M + 1) (u + j * p ^ (1 + M)) / (kirchhoffLamP p α) ^ (M + 1)) =
      klLiftIter p c α 1 g₀ M u / (kirchhoffLamP p α) ^ M := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  intro M; induction M with
  | zero =>
      intro u hu
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl,
        pow_one, pow_zero, div_one, klLiftIter]
      rw [← Finset.sum_div, show (1 / (p : ℝ)) * ((∑ j ∈ Finset.range p,
          klCycleSum p c 2 α g₀ (u + j * p)) / kirchhoffLamP p α) =
        ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p, klCycleSum p c 2 α g₀ (u + j * p)) /
          kirchhoffLamP p α by ring, hbase u hu, mul_div_cancel_left₀ _ hlam_pos.ne']
  | succ M ih =>
      intro u hu
      have hcyl := klCycleSum_cylinder_avg hp hp_odd hc (by omega : 2 ≤ 1 + (M + 1)) hα
        (klLiftIter p c α 1 g₀ (M + 1)) hu
      have havg_eq : ∀ v ∈ coprimeModP p (1 + M),
          (1 / (p : ℝ)) * ∑ t ∈ Finset.range p, klLiftIter p c α 1 g₀ (M + 1) (v + t * p ^ (1 + M)) =
          kirchhoffLamP p α * klLiftIter p c α 1 g₀ M v := fun v hv => by
        have h := ih v hv
        rw [← Finset.sum_div] at h
        have hm := congrArg (· * (kirchhoffLamP p α) ^ (M + 1)) h
        have heq1 : (1 / (p : ℝ)) * ((∑ t ∈ Finset.range p,
            klLiftIter p c α 1 g₀ (M + 1) (v + t * p ^ (1 + M))) / (kirchhoffLamP p α) ^ (M + 1)) *
            (kirchhoffLamP p α) ^ (M + 1) =
            (1 / (p : ℝ)) * ∑ t ∈ Finset.range p,
              klLiftIter p c α 1 g₀ (M + 1) (v + t * p ^ (1 + M)) := by
          field_simp [(pow_pos hlam_pos (M + 1)).ne']
        have heq2 : klLiftIter p c α 1 g₀ M v / (kirchhoffLamP p α) ^ M * (kirchhoffLamP p α) ^ (M + 1) =
            kirchhoffLamP p α * klLiftIter p c α 1 g₀ M v := by
          rw [pow_succ]; field_simp [(pow_pos hlam_pos M).ne']
        rw [heq1, heq2] at hm; exact hm
      have hstep : (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          klLiftIter p c α 1 g₀ (M + 2) (u + j * p ^ (1 + (M + 1))) =
          kirchhoffLamP p α * klLiftIter p c α 1 g₀ (M + 1) u := by
        change (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
            klCycleSum p c (1 + (M + 1) + 1) α (klLiftIter p c α 1 g₀ (M + 1))
              (u + j * p ^ (1 + (M + 1))) =
          kirchhoffLamP p α * klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 g₀ M) u
        rw [hcyl, show 1 + (M + 1) - 1 = 1 + M by omega,
          klCycleSum_congr_on havg_eq, klCycleSum_const_mul,
          show 1 + (M + 1) = 1 + M + 1 by omega]
      rw [← Finset.sum_div,
        show (1 / (p : ℝ)) * ((∑ j ∈ Finset.range p,
            klLiftIter p c α 1 g₀ (M + 2) (u + j * p ^ (1 + (M + 1)))) /
            (kirchhoffLamP p α) ^ (M + 2)) =
          ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
            klLiftIter p c α 1 g₀ (M + 2) (u + j * p ^ (1 + (M + 1)))) /
            (kirchhoffLamP p α) ^ (M + 2) by ring,
        hstep, show M + 2 = (M + 1) + 1 by omega, pow_succ]
      field_simp [(pow_pos hlam_pos (M + 1)).ne', hlam_pos.ne']

end

end CollatzAnalytic.KrasikovStationaryMartingaleBase

/- APAF Bioinformatics | KrasikovStationaryMartingaleBase.lean | Approved | 2026-12-24 -/
