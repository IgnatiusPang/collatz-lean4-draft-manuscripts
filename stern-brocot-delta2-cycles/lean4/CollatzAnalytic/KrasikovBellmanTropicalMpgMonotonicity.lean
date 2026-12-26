/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Krasikov-Lagarias Tropical Max-Min MPG Monotonicity (`SB #673`, Side-A)

Honest closure status: `collatz_conjecture_closed = false`. Formalises active
doubling subgroup `V_B` restriction, integer-scaled tropical Max-Min MPG
certificate exactness, unconditional monotonicity `k_trop(p, B+1) ≤ k_trop(p, B)`,
existence of `lim_{B → ∞} k_trop(p, B) = ⨅ B, k_trop(p, B) ≥ 0`, and an explicit
`p = 3, B = 2` non-vacuity witness (`k_trop(3, 2) = 2`). Pure Mathlib, zero
`#613`/`#614`/`#689`, zero `sorryAx`, kernel-checked (`decide` only), zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity

open scoped BigOperators
open Filter Topology

/-! ## 1. Active Doubling Subgroup `V_B` and Surjective Projection -/

/-- Active doubling subgroup `⟨2⟩_p ⊆ (ZMod p)ˣ` as a computable finite set. -/
def activeSubgroupModP (p : ℕ) : Finset (ZMod p) := (Finset.range p).image fun k => (2 : ZMod p) ^ k
/-- Active subgroup `V_B = {u ∈ ZMod (p^B) | u mod p ∈ ⟨2⟩_p}`. -/
def activeSubgroup (p B : ℕ) [NeZero p] : Finset (ZMod (p ^ B)) :=
  Finset.univ.filter fun u : ZMod (p ^ B) => ((u.val : ℕ) : ZMod p) ∈ activeSubgroupModP p
/-- Lift residue `r = u + j · p^B ∈ ZMod (p^(B+1))`. -/
def liftResidue (p B : ℕ) (u : ZMod (p ^ B)) (j : Fin p) : ZMod (p ^ (B + 1)) :=
  ((u.val + j.val * p ^ B : ℕ) : ZMod (p ^ (B + 1)))
/-- Projection `v ↦ v mod p^B` from `ZMod (p^(B+1))` to `ZMod (p^B)`. -/
def projPredMod (p B : ℕ) (v : ZMod (p ^ (B + 1))) : ZMod (p ^ B) := (v.val : ZMod (p ^ B))
lemma natCast_mod_pow_zmod_p {p B : ℕ} (hB : 1 ≤ B) (n : ℕ) : ((n % p ^ B : ℕ) : ZMod p) = (n : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((Nat.mod_modEq n (p ^ B)).of_dvd (dvd_pow_self p (by omega)))
/-- Restriction of `projPredMod` to `V_{B+1} → V_B`. -/
def projPred (p B : ℕ) [NeZero p] (hB : 1 ≤ B) (v : {x // x ∈ activeSubgroup p (B + 1)}) :
    {x // x ∈ activeSubgroup p B} :=
  ⟨projPredMod p B v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change (((v.1.val : ZMod (p ^ B)).val : ℕ) : ZMod p) ∈ activeSubgroupModP p
    rw [ZMod.val_natCast (p ^ B) v.1.val, natCast_mod_pow_zmod_p hB v.1.val]
    exact (Finset.mem_filter.mp v.2).2⟩⟩
lemma coprime_two_pow_odd (p n : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) : Nat.Coprime 2 (p ^ n) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have := (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd 2 h; omega).pow_right n
lemma isUnit_two_pow_mod (p n : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) : IsUnit (2 : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime 2 (p ^ n)).mpr (coprime_two_pow_odd p n hp2)
lemma orderOf_two_mod_pow_spec (p n : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    0 < orderOf (2 : ZMod (p ^ n)) ∧ orderOf (2 : ZMod (p ^ n)) ≤ Nat.totient (p ^ n) ∧
      Nat.totient (p ^ n) < p ^ n := by
  let u2 : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime 2 (coprime_two_pow_odd p n hp2)
  have hord : orderOf (2 : ZMod (p ^ n)) = orderOf u2 := by
    rw [← show ((u2 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 2 by simp [u2], orderOf_units]
  have hcard : Fintype.card (ZMod (p ^ n))ˣ = Nat.totient (p ^ n) := ZMod.card_units_eq_totient _
  have hgt : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : Nat.Prime p).one_lt
  rw [hord]; refine ⟨orderOf_pos_iff.mpr (isOfFinOrder_of_finite u2), ?_, Nat.totient_lt (p ^ n) hgt⟩
  rw [← hcard]; exact Nat.le_of_dvd (by rw [hcard]; exact Nat.totient_pos.mpr (by omega)) orderOf_dvd_card
lemma orderOf_two_mod_pow_pos (p n : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    0 < orderOf (2 : ZMod (p ^ n)) := (orderOf_two_mod_pow_spec p n hp2 hn).1
lemma orderOf_two_mod_p_spec (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) < p := by
  have hs := orderOf_two_mod_pow_spec p 1 hp2 le_rfl; rw [pow_one] at hs
  exact ⟨hs.1, lt_of_le_of_lt hs.2.1 hs.2.2⟩
lemma mem_activeSubgroupModP_iff (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (x : ZMod p) :
    x ∈ activeSubgroupModP p ↔ ∃ k : ℕ, (2 : ZMod p) ^ k = x := by
  simp only [activeSubgroupModP, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨hpos, hlt⟩ := orderOf_two_mod_p_spec p hp2
  exact ⟨k % orderOf (2 : ZMod p), lt_trans (Nat.mod_lt k hpos) hlt, by rw [pow_mod_orderOf, hk]⟩
lemma zero_not_mem_activeSubgroupModP (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (0 : ZMod p) ∉ activeSubgroupModP p := fun h => by
  obtain ⟨k, hk⟩ := (mem_activeSubgroupModP_iff p hp2 0).mp h
  have h2u : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (by simpa [pow_one] using coprime_two_pow_odd p 1 hp2)
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by have := (Fact.out : Nat.Prime p).two_le; omega)
  exact (h2u.pow k).ne_zero hk
lemma one_mem_activeSubgroup (p B : ℕ) [Fact (Nat.Prime p)] (hB : 1 ≤ B) :
    (1 : ZMod (p ^ B)) ∈ activeSubgroup p B := by
  have : Fact (1 < p ^ B) := ⟨Nat.one_lt_pow (by omega) (Fact.out : Nat.Prime p).one_lt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [ZMod.val_one (p ^ B), Nat.cast_one]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (NeZero.pos p), pow_zero _⟩
lemma isUnit_of_mem_activeSubgroup (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {u : ZMod (p ^ B)} (hu : u ∈ activeSubgroup p B) : IsUnit u := by
  have hndvd : ¬ p ∣ u.val := fun hd => zero_not_mem_activeSubgroupModP p hp2
    (by have := (Finset.mem_filter.mp hu).2; rwa [(ZMod.natCast_eq_zero_iff u.val p).mpr hd] at this)
  rw [← ZMod.natCast_zmod_val u]
  exact (ZMod.isUnit_iff_coprime u.val (p ^ B)).mpr
    (((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hndvd).symm.pow_right B)
lemma liftResidue_val {p B : ℕ} [NeZero p] (u : ZMod (p ^ B)) (j : Fin p) :
    (liftResidue p B u j).val = u.val + j.val * p ^ B := by
  have hlt : u.val + j.val * p ^ B < p ^ (B + 1) := by
    calc u.val + j.val * p ^ B < p ^ B + j.val * p ^ B := Nat.add_lt_add_right u.val_lt _
      _ = (j.val + 1) * p ^ B := by ring
      _ ≤ p * p ^ B := Nat.mul_le_mul_right _ j.isLt
      _ = p ^ (B + 1) := by rw [pow_succ']
  rw [liftResidue, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
lemma projPredMod_liftResidue {p B : ℕ} [NeZero p] (u : ZMod (p ^ B)) (j : Fin p) :
    projPredMod p B (liftResidue p B u j) = u := by
  rw [projPredMod, liftResidue_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
lemma exists_lift_of_eq_projPred {p B : ℕ} [NeZero p] (v : ZMod (p ^ (B + 1))) :
    ∃ j : Fin p, liftResidue p B (projPredMod p B v) j = v :=
  ⟨⟨v.val / p ^ B, Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact v.val_lt)⟩, by
    rw [liftResidue, projPredMod, ZMod.val_natCast,
      show v.val % p ^ B + v.val / p ^ B * p ^ B = v.val by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _,
      ZMod.natCast_zmod_val]⟩
lemma liftResidue_mem_activeSubgroup {p B : ℕ} [NeZero p] (hB : 1 ≤ B)
    {u : ZMod (p ^ B)} (hu : u ∈ activeSubgroup p B) (j : Fin p) :
    liftResidue p B u j ∈ activeSubgroup p (B + 1) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [liftResidue_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by omega), mul_zero, add_zero]; exact (Finset.mem_filter.mp hu).2⟩
theorem projPred_surjective (p B : ℕ) [NeZero p] (hB : 1 ≤ B) : Function.Surjective (projPred p B hB) :=
  fun ⟨u, hu⟩ => ⟨⟨liftResidue p B u ⟨0, NeZero.pos p⟩, liftResidue_mem_activeSubgroup hB hu ⟨0, NeZero.pos p⟩⟩,
    Subtype.ext (projPredMod_liftResidue u ⟨0, NeZero.pos p⟩)⟩

/-! ## 2. Admissible Transitions and Exact Restriction to `V_B` -/

/-- Destination residue `((p · u' + 1) · 2⁻¹) mod p^(B+1)`. -/
def destResidue (p B : ℕ) (u' : ZMod (p ^ B)) : ZMod (p ^ (B + 1)) :=
  ((p * u'.val + 1 : ℕ) : ZMod (p ^ (B + 1))) * (2 : ZMod (p ^ (B + 1)))⁻¹
/-- Target residue `((2^(k+1) · r - 1) / p) mod p^B`. -/
def targetResidue (p B : ℕ) (r : ZMod (p ^ (B + 1))) (k : ℕ) : ZMod (p ^ B) :=
  (((2 ^ (k + 1) * r.val - 1) / p : ℕ) : ZMod (p ^ B))
/-- Admissible transition `(r, k) ↦ u'` at level `B`. -/
def validStep (p B : ℕ) [NeZero p] (r : ZMod (p ^ (B + 1))) (k : ℕ) (u' : ZMod (p ^ B)) : Prop :=
  u' ∈ activeSubgroup p B ∧ (2 : ZMod (p ^ (B + 1))) ^ k * r = destResidue p B u'
/-- Existence of an admissible target in `V_B` for `(r, k)`. -/
def validK (p B : ℕ) [NeZero p] (r : ZMod (p ^ (B + 1))) (k : ℕ) : Prop :=
  ∃ u' ∈ activeSubgroup p B, validStep p B r k u'
/-- Computable finite admissible step set `K_B(r) ∩ [0, p^(B+1))` via `ℕ` congruence. -/
def validKSet (p B : ℕ) [NeZero p] (r : ZMod (p ^ (B + 1))) : Finset ℕ :=
  (Finset.range (p ^ (B + 1))).filter fun k => let u' := targetResidue p B r k
    u' ∈ activeSubgroup p B ∧ (2 ^ (k + 1) * r.val) % p ^ (B + 1) = (p * u'.val + 1) % p ^ (B + 1)

lemma validStep_iff_nat (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (r : ZMod (p ^ (B + 1))) (k : ℕ) (u' : ZMod (p ^ B)) : validStep p B r k u' ↔
      u' ∈ activeSubgroup p B ∧ (2 ^ (k + 1) * r.val) % p ^ (B + 1) = (p * u'.val + 1) % p ^ (B + 1) := by
  have hmul : (2 : ZMod (p ^ (B + 1))) * (2 : ZMod (p ^ (B + 1)))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_two_pow_mod p (B + 1) hp2)
  refine and_congr_right fun _ => ?_
  have heq : ((2 : ZMod (p ^ (B + 1))) ^ k * r = destResidue p B u') ↔
      ((2 : ZMod (p ^ (B + 1))) ^ (k + 1) * r = ((p * u'.val + 1 : ℕ) : ZMod (p ^ (B + 1)))) :=
    ⟨fun h => by
        calc _ = (2 : ZMod (p ^ (B + 1))) * ((2 : ZMod (p ^ (B + 1))) ^ k * r) := by ring
          _ = ((p * u'.val + 1 : ℕ) : ZMod (p ^ (B + 1))) * ((2 : ZMod (p ^ (B + 1))) * (2 : ZMod (p ^ (B + 1)))⁻¹) := by
                rw [h, destResidue]; ring
          _ = _ := by rw [hmul, mul_one],
      fun h => by
        calc _ = (2 : ZMod (p ^ (B + 1))) ^ k * r * ((2 : ZMod (p ^ (B + 1))) * (2 : ZMod (p ^ (B + 1)))⁻¹) := by
                rw [hmul, mul_one]
          _ = (2 : ZMod (p ^ (B + 1))) ^ (k + 1) * r * (2 : ZMod (p ^ (B + 1)))⁻¹ := by ring
          _ = destResidue p B u' := by rw [h, destResidue]⟩
  rw [heq, show (2 : ZMod (p ^ (B + 1))) ^ (k + 1) * r = ((2 ^ (k + 1) * r.val : ℕ) : ZMod (p ^ (B + 1))) by simp,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq]

private lemma modEq_div_p {p B a u : ℕ} (hp : Nat.Prime p) (hm : a ≡ p * u + 1 [MOD p ^ (B + 1)]) :
    1 ≤ a ∧ p ∣ a - 1 ∧ (a - 1) / p ≡ u [MOD p ^ B] := by
  have hpos : 1 ≤ a := by
    by_contra h0; rw [show a = 0 by omega] at hm
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p u)).mp
      (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero B)) (Nat.modEq_zero_iff_dvd.mp hm.symm)))
  have hsub : a - 1 ≡ p * u [MOD p ^ (B + 1)] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.sub_add_cancel hpos] using hm)
  have hdvd : p ∣ a - 1 := Nat.dvd_of_mod_eq_zero (by
    simpa [Nat.ModEq, Nat.mul_mod_right] using hsub.of_dvd (dvd_pow_self p (Nat.succ_ne_zero B)))
  exact ⟨hpos, hdvd, Nat.ModEq.mul_left_cancel' (ne_of_gt hp.pos)
    (by rw [Nat.mul_div_cancel' hdvd, ← pow_succ']; exact hsub)⟩
lemma targetResidue_eq_of_validStep (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {r : ZMod (p ^ (B + 1))} {k : ℕ} {u' : ZMod (p ^ B)} (hs : validStep p B r k u') :
    targetResidue p B r k = u' := by
  rw [targetResidue, ← ZMod.natCast_zmod_val u', ZMod.natCast_eq_natCast_iff]
  exact (modEq_div_p Fact.out ((validStep_iff_nat p B hp2 r k u').mp hs).2).2.2
lemma validK_to_validKSet (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) {r : ZMod (p ^ (B + 1))} {k : ℕ}
    (hk : validK p B r k) : let k' := k % orderOf (2 : ZMod (p ^ (B + 1)))
    k' ∈ validKSet p B r ∧ k' ≤ k ∧ targetResidue p B r k' = targetResidue p B r k := by
  rcases hk with ⟨u', _, hs⟩
  have hs' : validStep p B r (k % orderOf (2 : ZMod (p ^ (B + 1)))) u' := ⟨hs.1, by rw [pow_mod_orderOf]; exact hs.2⟩
  have ht := targetResidue_eq_of_validStep p B hp2 hs; have ht' := targetResidue_eq_of_validStep p B hp2 hs'
  have hsp := orderOf_two_mod_pow_spec p (B + 1) hp2 (Nat.succ_pos B)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Nat.mod_lt k hsp.1)
    (lt_of_le_of_lt hsp.2.1 hsp.2.2)), by rw [ht']; exact (validStep_iff_nat p B hp2 r _ u').mp hs'⟩,
    Nat.mod_le k _, ht'.trans ht.symm⟩
theorem not_validStep_of_not_mem_active (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    {u : ZMod (p ^ B)} (hu : u ∉ activeSubgroup p B) (j : Fin p) (k : ℕ) (u' : ZMod (p ^ B)) :
    ¬ validStep p B (liftResidue p B u j) k u' := fun hs => by
  have hm : 2 ^ (k + 1) * (u.val + j.val * p ^ B) ≡ p * u'.val + 1 [MOD p] := by
    rw [← liftResidue_val u j]
    exact Nat.ModEq.of_dvd (dvd_pow_self p (Nat.succ_ne_zero B)) ((validStep_iff_nat p B hp2 _ k u').mp hs).2
  have hmod_p : (2 : ZMod p) ^ (k + 1) * (u.val : ZMod p) = 1 := by
    have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm; push_cast at hz
    simpa [ZMod.natCast_self, zero_pow (by omega : B ≠ 0)] using hz
  let d := orderOf (2 : ZMod p); have hpos := (orderOf_two_mod_p_spec p hp2).1
  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_activeSubgroupModP_iff p hp2 _).mpr
    ⟨d * (k + 1) - (k + 1), by calc
      _ = (2 : ZMod p) ^ (d * (k + 1) - (k + 1)) * ((2 : ZMod p) ^ (k + 1) * (u.val : ZMod p)) := by rw [hmod_p, mul_one]
      _ = (2 : ZMod p) ^ (d * (k + 1)) * (u.val : ZMod p) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (k + 1) hpos)]
      _ = (u.val : ZMod p) := by rw [pow_mul, pow_orderOf_eq_one, one_pow, one_mul]⟩⟩)
/-- Finite-`α` Krasikov-Lagarias Bellman sum at `(u, j)`. -/
noncomputable def klBellmanSum (p B : ℕ) [NeZero p] (α : ℝ) (v : ZMod (p ^ B) → ℝ) (u : ZMod (p ^ B)) (j : Fin p) : ℝ :=
  ∑ k ∈ validKSet p B (liftResidue p B u j),
    (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) * v (targetResidue p B (liftResidue p B u j) k)
/-- Exact restriction: outside `V_B`, `K_B(u + j·p^B) = ∅` and `klBellmanSum` vanishes. -/
theorem bellman_vanishes_outside_active (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    (α : ℝ) (v : ZMod (p ^ B) → ℝ) {u : ZMod (p ^ B)} (hu : u ∉ activeSubgroup p B) (j : Fin p) :
    validKSet p B (liftResidue p B u j) = ∅ ∧ klBellmanSum p B α v u j = 0 := by
  have hemp : validKSet p B (liftResidue p B u j) = ∅ := Finset.eq_empty_of_forall_notMem fun k hk =>
    not_validStep_of_not_mem_active p B hp2 hB hu j k _
      ((validStep_iff_nat p B hp2 _ k _).mpr (Finset.mem_filter.mp hk).2)
  exact ⟨hemp, by simp [klBellmanSum, hemp]⟩

/-! ## 3. Tropical Max-Min MPG Sub-Solutions, Certificates, and Exactness -/

/-- Directed cycle in the policy graph `G_σ` on `V_B`. -/
structure PolicyCycle (p B : ℕ) [NeZero p] (σ : ZMod (p ^ B) → Fin p) where
  verts : List (ZMod (p ^ B))
  ks : List ℕ
  len_pos : 0 < verts.length
  len_eq : ks.length = verts.length
  mem_active : ∀ i (hi : i < verts.length), verts[i] ∈ activeSubgroup p B
  step_valid : ∀ i (hi : i < verts.length), validStep p B (liftResidue p B verts[i] (σ verts[i]))
    (ks[i]'(by omega)) (verts[(i + 1) % verts.length]'(Nat.mod_lt _ len_pos))

/-- Rational mean weight `(∑ k_i) / L` of a directed policy cycle. -/
def PolicyCycle.meanWeight {p B : ℕ} [NeZero p] {σ : ZMod (p ^ B) → Fin p} (c : PolicyCycle p B σ) : ℚ :=
  (c.ks.sum : ℚ) / (c.verts.length : ℚ)

/-- Integer-scaled tropical sub-solution witnessing `max_j min_k [k + ΔE] ≤ num / den`. -/
structure TropicalSubSol (p B : ℕ) [NeZero p] (num : ℕ) (den : ℕ+) where
  E : ZMod (p ^ B) → ℤ
  sub_ineq : ∀ u ∈ activeSubgroup p B, ∀ j : Fin p, ∃ k : ℕ, validK p B (liftResidue p B u j) k ∧
    (den : ℤ) * (k : ℤ) + E (targetResidue p B (liftResidue p B u j) k) - E u ≤ (num : ℤ)

/-- Full integer-scaled tropical Max-Min MPG certificate at level `B`. -/
structure TropicalCert (p B : ℕ) [NeZero p] where
  num : ℕ
  den : ℕ+
  coprime : Nat.Coprime num den
  E : ZMod (p ^ B) → ℤ
  σ : ZMod (p ^ B) → Fin p
  sub_ineq : ∀ u ∈ activeSubgroup p B, ∀ j : Fin p, ∃ k : ℕ, validK p B (liftResidue p B u j) k ∧
    (den : ℤ) * (k : ℤ) + E (targetResidue p B (liftResidue p B u j) k) - E u ≤ (num : ℤ)
  pol_eq : ∀ u ∈ activeSubgroup p B, ∀ k : ℕ, validK p B (liftResidue p B u (σ u)) k →
    (num : ℤ) ≤ (den : ℤ) * (k : ℤ) + E (targetResidue p B (liftResidue p B u (σ u)) k) - E u
  winCycle : PolicyCycle p B σ
  winCycle_mean : winCycle.meanWeight = (num : ℚ) / (den : ℚ)

def TropicalCert.val {p B : ℕ} [NeZero p] (cert : TropicalCert p B) : ℚ := (cert.num : ℚ) / (cert.den : ℚ)
def TropicalCert.toSubSol {p B : ℕ} [NeZero p] (cert : TropicalCert p B) :
    TropicalSubSol p B cert.num cert.den := ⟨cert.E, cert.sub_ineq⟩

private lemma list_sum_eq_finset_sum_getElem {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 := by
  induction l with | nil => simp | cons a t ih => rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [add_comm]

private lemma sum_cyc_diff_eq_zero {L : ℕ} (hL : 0 < L) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range L, (f ((i + 1) % L) - f i) = 0 := by
  have hc : ∑ i ∈ Finset.range L, (f ((i + 1) % L) - f i) =
      ∑ i ∈ Finset.range L, ((if i + 1 = L then f 0 else f (i + 1)) - (if i = L then f 0 else f i)) :=
    Finset.sum_congr rfl fun i hi => by
      have hiL := Finset.mem_range.mp hi
      by_cases h : i + 1 = L
      · simp [h, show i ≠ L by omega]
      · simp [h, show i ≠ L by omega, Nat.mod_eq_of_lt (show i + 1 < L by omega)]
  rw [hc, Finset.sum_range_sub (fun i => if i = L then f 0 else f i) L]; simp [show (0 : ℕ) ≠ L by omega]

lemma tropicalCert_le_cycleMean (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (cert : TropicalCert p B) (c : PolicyCycle p B cert.σ) : cert.val ≤ c.meanWeight := by
  let L := c.verts.length; have hL : 0 < L := c.len_pos
  have hsum : ∑ _i ∈ Finset.range L, (cert.num : ℤ) ≤ ∑ i ∈ Finset.range L,
      ((cert.den : ℤ) * ((c.ks[i]?.getD 0 : ℕ) : ℤ) +
        (cert.E (c.verts[(i + 1) % L]?.getD 0) - cert.E (c.verts[i]?.getD 0))) :=
    Finset.sum_le_sum fun i hi => by
      have hi' : i < c.verts.length := Finset.mem_range.mp hi
      have hki : i < c.ks.length := by rw [c.len_eq]; exact hi'
      have hni : (i + 1) % L < c.verts.length := Nat.mod_lt _ hL
      have hs := c.step_valid i hi'
      have hpol := cert.pol_eq c.verts[i] (c.mem_active i hi') (c.ks[i]'hki) ⟨_, hs.1, hs⟩
      rw [targetResidue_eq_of_validStep p B hp2 hs] at hpol
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hni]
      dsimp only [Option.getD_some]; linarith
  have htele := sum_cyc_diff_eq_zero hL fun i => cert.E (c.verts[i]?.getD 0)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hks : ∑ i ∈ Finset.range L, ((c.ks[i]?.getD 0 : ℕ) : ℤ) = (c.ks.sum : ℤ) := by
    have h := list_sum_eq_finset_sum_getElem c.ks; rw [c.len_eq] at h; exact_mod_cast h.symm
  rw [hks, htele, add_zero] at hsum
  have hq : (L : ℚ) * (cert.num : ℚ) ≤ (cert.den : ℚ) * (c.ks.sum : ℚ) := by exact_mod_cast hsum
  unfold TropicalCert.val PolicyCycle.meanWeight
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr cert.den.pos) (Nat.cast_pos.mpr hL)]; linarith

/-- Finite pigeonhole telescoping: every sub-solution upper-bounds some cycle mean in `G_σ`. -/
theorem exists_cycle_mean_le_of_subSol (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    {num : ℕ} {den : ℕ+} (sub : TropicalSubSol p B num den) (σ : ZMod (p ^ B) → Fin p) :
    ∃ c : PolicyCycle p B σ, c.meanWeight ≤ (num : ℚ) / (den : ℚ) := by
  let τ : ZMod (p ^ B) → ℕ := fun u =>
    if hu : u ∈ activeSubgroup p B then Classical.choose (sub.sub_ineq u hu (σ u)) else 0
  let step : ZMod (p ^ B) → ZMod (p ^ B) := fun u => targetResidue p B (liftResidue p B u (σ u)) (τ u)
  have hok : ∀ u ∈ activeSubgroup p B, validStep p B (liftResidue p B u (σ u)) (τ u) (step u) ∧
      (den : ℤ) * (τ u : ℤ) + (sub.E (step u) - sub.E u) ≤ (num : ℤ) := fun u hu => by
    have hτ : τ u = Classical.choose (sub.sub_ineq u hu (σ u)) := by simp [τ, hu]
    obtain ⟨⟨u', _, hs⟩, hineq⟩ := Classical.choose_spec (sub.sub_ineq u hu (σ u))
    exact ⟨by dsimp [step]; rw [hτ, targetResidue_eq_of_validStep p B hp2 hs]; exact hs,
      by dsimp [step]; rw [hτ]; linarith⟩
  have hmem : ∀ n : ℕ, step^[n] (1 : ZMod (p ^ B)) ∈ activeSubgroup p B := fun n => by
    induction n with
    | zero => exact one_mem_activeSubgroup p B hB
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hok _ ih).1.1
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card {x // x ∈ activeSubgroup p B} + 1) =>
      (⟨step^[i.val] 1, hmem i.val⟩ : {x // x ∈ activeSubgroup p B})) (by simp)
  obtain ⟨a, b, hab, horb⟩ : ∃ a b : ℕ, a < b ∧ step^[a] 1 = step^[b] 1 := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨i₁.val, i₂.val, hlt, congrArg Subtype.val heq⟩
    · exact ⟨i₂.val, i₁.val, hgt, congrArg Subtype.val heq.symm⟩
  let L := b - a; have hL : 0 < L := Nat.sub_pos_of_lt hab
  let c : PolicyCycle p B σ := {
    verts := (List.range L).map fun i => step^[a + i] 1, ks := (List.range L).map fun i => τ (step^[a + i] 1)
    len_pos := by simp [hL], len_eq := by simp
    mem_active := fun _ _ => by simp only [List.getElem_map, List.getElem_range]; exact hmem _
    step_valid := fun i hi => by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have hs := (hok _ (hmem (a + i))).1
      have hnext : step^[a + (i + 1) % L] 1 = step (step^[a + i] 1) := by
        rw [← Function.iterate_succ_apply' step (a + i) 1]
        by_cases hlast : i + 1 = L
        · rw [hlast, Nat.mod_self, add_zero, horb]; congr 1; omega
        · rw [Nat.mod_eq_of_lt (by omega : i + 1 < L)]; congr 1
      rwa [hnext] }
  refine ⟨c, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.range L) fun i _ => by
    have hineq := (hok _ (hmem (a + i))).2
    rwa [show step (step^[a + i] 1) = step^[a + (i + 1)] 1 by
      rw [← Function.iterate_succ_apply' step (a + i) 1]; congr 1] at hineq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_range_sub (fun i => sub.E (step^[a + i] 1)) L,
    show a + L = b by omega, add_zero, horb, sub_self] at hsum
  have hks : ∑ i ∈ Finset.range L, (τ (step^[a + i] 1) : ℤ) = (c.ks.sum : ℤ) := by
    have : c.ks.sum = ∑ i ∈ Finset.range L, τ (step^[a + i] 1) := by
      rw [list_sum_eq_finset_sum_getElem, show c.ks.length = L by simp [c]]
      exact Finset.sum_congr rfl fun i hi => by simp [c, List.getElem?_range (Finset.mem_range.mp hi)]
    exact_mod_cast this.symm
  have hq : (den : ℚ) * (c.ks.sum : ℚ) ≤ (L : ℚ) * (num : ℚ) := by rw [hks] at hsum; exact_mod_cast hsum
  unfold PolicyCycle.meanWeight
  rw [show c.verts.length = L by simp [c], div_le_div_iff₀ (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr den.pos)]; linarith

/-- Exactness of `TropicalCert`: Karp `max_σ min_C` cycle-mean value and Bellman `max_j min_k`. -/
theorem tropicalCert_eq_maxMin_cycleMean (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    (cert : TropicalCert p B) :
    IsGreatest {q : ℚ | ∃ σ' : ZMod (p ^ B) → Fin p, ∀ c : PolicyCycle p B σ', q ≤ c.meanWeight}
        cert.val ∧ cert.winCycle.meanWeight = cert.val ∧
      (∀ u ∈ activeSubgroup p B, IsGreatest {q : ℚ | ∃ j : Fin p, ∀ k : ℕ, validK p B (liftResidue p B u j) k →
        q ≤ (k : ℚ) + (cert.E (targetResidue p B (liftResidue p B u j) k) : ℚ) / (cert.den : ℚ)
          - (cert.E u : ℚ) / (cert.den : ℚ)} cert.val) := by
  have hd : (0 : ℚ) < (cert.den : ℚ) := Nat.cast_pos.mpr cert.den.pos
  refine ⟨⟨⟨cert.σ, fun c => tropicalCert_le_cycleMean p B hp2 cert c⟩,
    fun q ⟨σ', hσ'⟩ => let ⟨c, hc⟩ := exists_cycle_mean_le_of_subSol p B hp2 hB cert.toSubSol σ'
      le_trans (hσ' c) hc⟩, cert.winCycle_mean, fun u hu => ⟨⟨cert.σ u, fun k hk => ?_⟩, ?_⟩⟩
  · have hq : (cert.num : ℚ) ≤ (cert.den : ℚ) * (k : ℚ) +
        (cert.E (targetResidue p B (liftResidue p B u (cert.σ u)) k) : ℚ) - (cert.E u : ℚ) := by
      exact_mod_cast cert.pol_eq u hu k hk
    unfold TropicalCert.val
    calc _ ≤ _ / (cert.den : ℚ) := div_le_div_of_nonneg_right hq hd.le
      _ = _ := by field_simp [ne_of_gt hd]
  · rintro q ⟨j, hj⟩; obtain ⟨k, hk, hsub⟩ := cert.sub_ineq u hu j
    have hq : (cert.den : ℚ) * (k : ℚ) +
        (cert.E (targetResidue p B (liftResidue p B u j) k) : ℚ) - (cert.E u : ℚ) ≤ (cert.num : ℚ) := by
      exact_mod_cast hsub
    refine le_trans (hj k hk) ?_; unfold TropicalCert.val
    calc _ = _ / (cert.den : ℚ) := by field_simp [ne_of_gt hd]
      _ ≤ _ := div_le_div_of_nonneg_right hq hd.le

/-! ## 4. Digit Erasure, Trivial Lift, and Unconditional Monotonicity -/

lemma validK_lift_iff (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    (v : ZMod (p ^ (B + 1))) (j' : Fin p) (k : ℕ) : let r' := liftResidue p (B + 1) v j'
    (validK p (B + 1) r' k ↔ validK p B v k) ∧
      (validK p B v k → projPredMod p B (targetResidue p (B + 1) r' k) = targetResidue p B v k) := by
  intro r'
  have hmod_r : r'.val ≡ v.val [MOD p ^ (B + 1)] := by
    rw [liftResidue_val v j', Nat.ModEq, Nat.add_mul_mod_self_right]
  have hf : ∀ w' : ZMod (p ^ (B + 1)), validStep p (B + 1) r' k w' →
      validStep p B v k (projPredMod p B w') := fun w' hs => by
    have hmw : w'.val ≡ (projPredMod p B w').val [MOD p ^ B] := by
      change w'.val ≡ (w'.val : ZMod (p ^ B)).val [MOD p ^ B]
      rw [ZMod.val_natCast (p ^ B) w'.val]; exact (Nat.mod_modEq _ _).symm
    have hpmw : p * w'.val + 1 ≡ p * (projPredMod p B w').val + 1 [MOD p ^ (B + 1)] := by
      have := hmw.mul_left' p; rw [← pow_succ'] at this; exact this.add_right 1
    exact (validStep_iff_nat p B hp2 v k _).mpr ⟨(projPred p B hB ⟨w', hs.1⟩).2,
      ((hmod_r.mul_left _).symm.trans (Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (by omega))
        ((validStep_iff_nat p (B + 1) hp2 r' k w').mp hs).2)).trans hpmw⟩
  have hb : ∀ u' : ZMod (p ^ B), validStep p B v k u' →
      ∃ w' : ZMod (p ^ (B + 1)), validStep p (B + 1) r' k w' ∧ projPredMod p B w' = u' := fun u' hs => by
    obtain ⟨hpos, hdvd, hm_u'⟩ := modEq_div_p Fact.out
      ((hmod_r.mul_left _).trans ((validStep_iff_nat p B hp2 v k u').mp hs).2)
    let m := (2 ^ (k + 1) * r'.val - 1) / p; let w' : ZMod (p ^ (B + 1)) := (m : ZMod (p ^ (B + 1)))
    have hproj : projPredMod p B w' = u' := by
      change ((w'.val : ℕ) : ZMod (p ^ B)) = u'
      rw [ZMod.val_natCast (p ^ (B + 1)) m, ← ZMod.natCast_zmod_val u', ZMod.natCast_eq_natCast_iff]
      exact ((Nat.mod_modEq m _).of_dvd (Nat.pow_dvd_pow p (by omega))).trans hm_u'
    have hact : w' ∈ activeSubgroup p (B + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hmw : w'.val ≡ u'.val [MOD p] := by
        rw [ZMod.val_natCast (p ^ (B + 1)) m]
        exact ((Nat.mod_modEq m _).of_dvd (dvd_pow_self p (Nat.succ_ne_zero B))).trans
          (hm_u'.of_dvd (dvd_pow_self p (by omega)))
      rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr hmw]; exact (Finset.mem_filter.mp hs.1).2⟩
    have hstep_r' : 2 ^ (k + 1) * r'.val ≡ p * w'.val + 1 [MOD p ^ (B + 2)] := by
      have hmw_p1 : m ≡ w'.val [MOD p ^ (B + 1)] := by
        rw [ZMod.val_natCast (p ^ (B + 1)) m]; exact (Nat.mod_modEq m _).symm
      rw [show 2 ^ (k + 1) * r'.val = p * m + 1 by
        have hqm : p * m = 2 ^ (k + 1) * r'.val - 1 := Nat.mul_div_cancel' hdvd; omega]
      have := hmw_p1.mul_left' p; rw [← pow_succ'] at this; exact this.add_right 1
    exact ⟨w', (validStep_iff_nat p (B + 1) hp2 r' k w').mpr ⟨hact, hstep_r'⟩, hproj⟩
  exact ⟨⟨fun ⟨w', _, hs⟩ => ⟨_, (hf w' hs).1, hf w' hs⟩,
    fun ⟨u', _, hs⟩ => let ⟨w', hs', _⟩ := hb u' hs; ⟨w', hs'.1, hs'⟩⟩,
    fun ⟨u', _, hs⟩ => let ⟨w', hs', hproj⟩ := hb u' hs
      by rw [targetResidue_eq_of_validStep p (B + 1) hp2 hs', targetResidue_eq_of_validStep p B hp2 hs, hproj]⟩

/-- Trivial lift of a level-`B` sub-solution to level `B + 1` via digit erasure mod `p^(B+1)`. -/
def trivialLift_is_subSol (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    {num : ℕ} {den : ℕ+} (sub : TropicalSubSol p B num den) : TropicalSubSol p (B + 1) num den where
  E := fun v => sub.E (projPredMod p B v)
  sub_ineq := fun v hv j' => by
    obtain ⟨d, hd⟩ := exists_lift_of_eq_projPred v
    obtain ⟨k, hk, hineq⟩ := sub.sub_ineq (projPredMod p B v) (projPred p B hB ⟨v, hv⟩).2 d
    rw [hd] at hk hineq; have hlift := validK_lift_iff p B hp2 hB v j' k
    exact ⟨k, hlift.1.mpr hk, by rw [hlift.2 hk]; exact hineq⟩
/-- Unconditional monotonicity: `k_trop(p, B + 1) ≤ k_trop(p, B)`. -/
theorem klTropicalMonotonicity (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 1 ≤ B)
    (cB : TropicalCert p B) (cSucc : TropicalCert p (B + 1)) : cSucc.val ≤ cB.val :=
  let ⟨c, hc⟩ := exists_cycle_mean_le_of_subSol p (B + 1) hp2 (by omega)
    (trivialLift_is_subSol p B hp2 hB cB.toSubSol) cSucc.σ
  le_trans (tropicalCert_le_cycleMean p (B + 1) hp2 cSucc c) hc
/-- Non-negativity of certified tropical cycle means. -/
theorem klTropical_nonneg (p B : ℕ) [NeZero p] (cert : TropicalCert p B) : 0 ≤ (cert.val : ℝ) := by
  have hq : 0 ≤ cert.val := by
    rw [TropicalCert.val, ← cert.winCycle_mean]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast hq
/-- Unconditional existence of `lim_{B → ∞} k_trop(p, B) = ⨅ n, k_trop(p, n + 1) ≥ 0`. -/
theorem klTropical_tendsto_ciInf (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (certs : ∀ n : ℕ, TropicalCert p (n + 1)) :
    Antitone (fun n => ((certs n).val : ℝ)) ∧ BddBelow (Set.range (fun n => ((certs n).val : ℝ))) ∧
      Tendsto (fun n => ((certs n).val : ℝ)) atTop (𝓝 (⨅ n, ((certs n).val : ℝ))) ∧
      0 ≤ ⨅ n, ((certs n).val : ℝ) := by
  have hanti : Antitone (fun n => ((certs n).val : ℝ)) := antitone_nat_of_succ_le fun n => by
    exact_mod_cast klTropicalMonotonicity p (n + 1) hp2 (Nat.succ_pos n) (certs n) (certs (n + 1))
  have hbdd : BddBelow (Set.range (fun n => ((certs n).val : ℝ))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact klTropical_nonneg p (n + 1) (certs n)⟩
  exact ⟨hanti, hbdd, tendsto_atTop_ciInf hanti hbdd, le_ciInf fun n => klTropical_nonneg p (n + 1) (certs n)⟩

/-! ## 5. Non-Vacuity Witness (`p = 3, B = 2`, `k_trop(3, 2) = 2`) -/

private def e32Nat (u : ℕ) : ℤ := match u % 9 with | 1 => 1 | 2 => 0 | 4 => 1 | 5 => 2 | 7 => 3 | _ => 0
private def σ32Nat (u : ℕ) : Fin 3 := match u % 9 with | 1 => 2 | 2 => 1 | 4 => 0 | 5 => 2 | 7 => 2 | _ => 0
private def step32Ok (r k : ℕ) : Bool :=
  let t := (2 ^ (k + 1) * r - 1) / 3 % 9; (t % 3 != 0) && ((2 ^ (k + 1) * r) % 27 == (3 * t + 1) % 27)
private lemma sub32_nat : ∀ u ∈ ([1, 2, 4, 5, 7, 8] : List ℕ), ∀ j : Fin 3,
    ∃ k ∈ List.range 27, step32Ok (u + j.val * 9) k = true ∧
      (k : ℤ) + e32Nat ((2 ^ (k + 1) * (u + j.val * 9) - 1) / 3 % 9) - e32Nat u ≤ 2 := by decide
private lemma pol32_nat : ∀ u ∈ ([1, 2, 4, 5, 7, 8] : List ℕ), ∀ k ∈ List.range 27,
    step32Ok (u + (σ32Nat u).val * 9) k = true →
      2 ≤ (k : ℤ) + e32Nat ((2 ^ (k + 1) * (u + (σ32Nat u).val * 9) - 1) / 3 % 9) - e32Nat u := by decide
private lemma mem_act32 (u : ZMod 9) : u ∈ activeSubgroup 3 2 ↔ u.val ∈ ([1, 2, 4, 5, 7, 8] : List ℕ) := by
  have hv : ∀ a : ℕ, a < 9 → ((∃ k : ℕ, k < 3 ∧ (2 : ZMod 3) ^ k = (a : ZMod 3)) ↔
      a ∈ ([1, 2, 4, 5, 7, 8] : List ℕ)) := by decide
  simp only [activeSubgroup, Finset.mem_filter, Finset.mem_univ, true_and, activeSubgroupModP,
    Finset.mem_image, Finset.mem_range]; exact hv u.val u.val_lt
private lemma step32_eq (r : ZMod 27) (k : ℕ) : (targetResidue 3 2 r k ∈ activeSubgroup 3 2 ∧
    (2 ^ (k + 1) * r.val) % 27 = (3 * (targetResidue 3 2 r k).val + 1) % 27) ↔ step32Ok r.val k = true := by
  have ht : (targetResidue 3 2 r k).val = (2 ^ (k + 1) * r.val - 1) / 3 % 9 := ZMod.val_natCast 9 _
  have hlist : ∀ t : ℕ, t < 9 → (t ∈ ([1, 2, 4, 5, 7, 8] : List ℕ) ↔ t % 3 ≠ 0) := by decide
  have hm : targetResidue 3 2 r k ∈ activeSubgroup 3 2 ↔ (2 ^ (k + 1) * r.val - 1) / 3 % 9 % 3 ≠ 0 := by
    rw [mem_act32, ht, hlist _ (Nat.mod_lt _ (by omega))]
  simp only [step32Ok, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, hm, ht]

/-- Concrete kernel-checked certificate witnessing `k_trop(3, 2) = 2`. -/
def certP3B2 : TropicalCert 3 2 where
  num := 2
  den := 1
  coprime := by decide
  E := fun u => e32Nat u.val
  σ := fun u => σ32Nat u.val
  sub_ineq := fun u hu j => by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; obtain ⟨k, _, hok, hineq⟩ := sub32_nat u.val ((mem_act32 u).mp hu) j
    have hr : (liftResidue 3 2 u j).val = u.val + j.val * 9 := by simpa using liftResidue_val (p := 3) (B := 2) u j
    have hst := (step32_eq (liftResidue 3 2 u j) k).mpr (by rwa [hr])
    have ht : (targetResidue 3 2 (liftResidue 3 2 u j) k).val = (2 ^ (k + 1) * (u.val + j.val * 9) - 1) / 3 % 9 := by
      rw [targetResidue, ZMod.val_natCast 9 _, hr]
    exact ⟨k, ⟨_, hst.1, (validStep_iff_nat 3 2 (by decide) _ k _).mpr hst⟩, by rw [ht]; simpa using hineq⟩
  pol_eq := fun u hu k hk => by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; obtain ⟨hmem, hle, hteq⟩ := validK_to_validKSet 3 2 (by decide) hk
    let k' := k % orderOf (2 : ZMod (3 ^ (2 + 1)))
    have hr : (liftResidue 3 2 u (σ32Nat u.val)).val = u.val + (σ32Nat u.val).val * 9 := by
      simpa using liftResidue_val (p := 3) (B := 2) u (σ32Nat u.val)
    have hok : step32Ok (u.val + (σ32Nat u.val).val * 9) k' = true := by
      rw [← hr]; exact (step32_eq _ k').mp (Finset.mem_filter.mp hmem).2
    have hpol := pol32_nat u.val ((mem_act32 u).mp hu) k'
      (List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)) hok
    have ht : (targetResidue 3 2 (liftResidue 3 2 u (σ32Nat u.val)) k).val =
        (2 ^ (k' + 1) * (u.val + (σ32Nat u.val).val * 9) - 1) / 3 % 9 := by
      rw [← hteq, targetResidue, ZMod.val_natCast 9 _, hr]
    rw [ht]; push_cast; have hkle : (k' : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
    linarith
  winCycle := {
    verts := [(2 : ZMod 9)]
    ks := [2]
    len_pos := by decide
    len_eq := by decide
    mem_active := fun i hi => by cases Nat.lt_one_iff.mp (by simpa using hi); exact (mem_act32 2).mpr (by decide)
    step_valid := fun i hi => by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩; cases Nat.lt_one_iff.mp (by simpa using hi)
      refine (validStep_iff_nat 3 2 (by decide) _ 2 2).mpr ⟨(mem_act32 2).mpr (by decide), ?_⟩
      change (2 ^ 3 * (liftResidue 3 2 (2 : ZMod 9) (σ32Nat (2 : ZMod 9).val)).val) % 27 =
        (3 * (2 : ZMod 9).val + 1) % 27; rw [liftResidue_val]; decide }
  winCycle_mean := by norm_num [PolicyCycle.meanWeight]

/-! ## 6. Bundled Flagship Theorem (`SB #673`) -/

/-- Bundled `SB #673` theorem combining active restriction, certificate exactness,
    unconditional monotonicity, real limit existence, and `k_trop(3, 2) = 2` non-vacuity. -/
theorem krasikov_bellman_tropical_mpg_monotonicity_core
    (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (certs : ∀ n : ℕ, TropicalCert p (n + 1)) :
    (∀ B : ℕ, (hB : 1 ≤ B) → Function.Surjective (projPred p B hB)) ∧
      (∀ B : ℕ, 1 ≤ B → ∀ (α : ℝ) (v : ZMod (p ^ B) → ℝ) {u : ZMod (p ^ B)},
        u ∉ activeSubgroup p B → ∀ j : Fin p,
          validKSet p B (liftResidue p B u j) = ∅ ∧ klBellmanSum p B α v u j = 0) ∧
      (∀ n : ℕ, IsGreatest {q : ℚ | ∃ σ' : ZMod (p ^ (n + 1)) → Fin p,
          ∀ c : PolicyCycle p (n + 1) σ', q ≤ c.meanWeight} (certs n).val) ∧
      (∀ n : ℕ, (certs (n + 1)).val ≤ (certs n).val) ∧
      (Tendsto (fun n => ((certs n).val : ℝ)) atTop (𝓝 (⨅ n, ((certs n).val : ℝ))) ∧
        0 ≤ ⨅ n, ((certs n).val : ℝ)) ∧ (certP3B2.val = 2) := by
  have hlim := klTropical_tendsto_ciInf p hp2 certs
  exact ⟨fun B hB => projPred_surjective p B hB,
    fun B hB α v _ hu j => bellman_vanishes_outside_active p B hp2 hB α v hu j,
    fun n => (tropicalCert_eq_maxMin_cycleMean p (n + 1) hp2 (Nat.succ_pos n) (certs n)).1,
    fun n => klTropicalMonotonicity p (n + 1) hp2 (Nat.succ_pos n) (certs n) (certs (n + 1)),
    ⟨hlim.2.2.1, hlim.2.2.2⟩, by norm_num [TropicalCert.val, certP3B2]⟩
end CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity
/- APAF Bioinformatics | KrasikovBellmanTropicalMpgMonotonicity.lean | Approved | 2026-12-26 -/
