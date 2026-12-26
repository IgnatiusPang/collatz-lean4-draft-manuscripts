/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Krasikov-Lagarias Finite-`α` Double-Shift Reduction (`SB #673` Addendum, Side-A)

Honest closure status: `collatz_conjecture_closed = false`. Formalises the mod-`p`
lift-digit bijection, resolvent shift identity, exact `T_{p,α}^{(B)} v(u) = 2^{-α} T_{p,α}^{(B)} v(2u)`
reduction on `(ZMod (p^B))ˣ` and `V_B`, exact `1/p` core cardinality ratios for
`S_0` and `S_0^{act}`, and eigenfunction / tropical-limit lifting (`v(u) = 2^{-α} v(2u)`
for any `R > 0`, as `R` cancels). Reuses `KrasikovBellmanTropicalMpgMonotonicity`
with zero duplicated helpers, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction
open scoped BigOperators
open Filter Topology
open CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity
/-! ## 1. Mod-`p` Lift-Digit Bijection and Doubling Action -/
/-- Mod-`p` lift-digit bijection `j ↦ (q_u + 2j) mod p` for odd prime `p`. -/
noncomputable def liftDigitBijection (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (q_u : ℕ) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (fun j : Fin p => ⟨(q_u + 2 * j.val) % p, Nat.mod_lt _ (Fact.out : Nat.Prime p).pos⟩)
    (Finite.injective_iff_bijective.mp fun a b hab => Fin.ext (by
      have hcop : Nat.Coprime 2 p := by simpa [pow_one] using coprime_two_pow_odd p 1 hp2
      have ha := Nat.ModEq.cancel_left_of_coprime hcop.symm
        (Nat.ModEq.add_left_cancel' q_u (congrArg Fin.val hab : q_u + 2 * a.val ≡ q_u + 2 * b.val [MOD p]))
      simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using ha))
/-- Exact doubling action on lifted residues: `2(u + j·p^B) ≡ (2u mod p^B) + π_{p, q_u}(j)·p^B`. -/
theorem liftDigitBijection_mul2_lift (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (u : ZMod (p ^ B)) (j : Fin p) : (2 : ZMod (p ^ (B + 1))) * liftResidue p B u j =
      liftResidue p B ((2 : ZMod (p ^ B)) * u) (liftDigitBijection p hp2 ((2 * u.val) / p ^ B) j) := by
  have h2u : ((2 : ZMod (p ^ B)) * u).val = (2 * u.val) % p ^ B := by
    rw [show (2 : ZMod (p ^ B)) * u = ((2 * u.val : ℕ) : ZMod (p ^ B)) by simp, ZMod.val_natCast]
  rw [liftResidue, liftResidue, h2u]; dsimp only [liftDigitBijection, Equiv.ofBijective_apply]
  have hsplit : 2 * u.val = (2 * u.val) % p ^ B + (2 * u.val) / p ^ B * p ^ B := by
    rw [Nat.mul_comm ((2 * u.val) / p ^ B)]; exact (Nat.mod_add_div _ _).symm
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
    show 2 * (u.val + j.val * p ^ B) = (2 * u.val) % p ^ B + ((2 * u.val) / p ^ B + 2 * j.val) * p ^ B by
      linarith [hsplit], ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.add_left _ (by rw [pow_succ']; exact (Nat.mod_modEq _ p).symm.mul_right' (p ^ B))
/-- Resolvent shift identity on a vanishing fibre. -/
theorem klResolvent_mul2_shift_eq (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (q : ℝ)
    (c f : ZMod (p ^ (B + 1)) → ℝ) (hres : ∀ r : ZMod (p ^ (B + 1)), f r = c r + q * f (2 * r))
    (u : ZMod (p ^ B)) (hzero : ∀ j : Fin p, c (liftResidue p B u j) = 0) (j : Fin p) :
    f (liftResidue p B u j) = q * f (liftResidue p B ((2 : ZMod (p ^ B)) * u)
      (liftDigitBijection p hp2 ((2 * u.val) / p ^ B) j)) := by
  rw [hres, hzero j, zero_add, liftDigitBijection_mul2_lift p B hp2 u j]
/-! ## 2. Exact Shifting Sets, `S_0` Core, and Finite-`α` Operator -/

/-- Exact shifting condition on `(ZMod (p^B))ˣ` (unrestricted). -/
def isDoubleShiftUnit (p _B u : ℕ) : Prop := (2 * u) % p ≠ 1 ∨ (2 * u) % (p ^ 2) = 1
/-- Exact shifting condition on `V_active`. -/
def isDoubleShiftActive (p B u : ℕ) : Prop :=
  isDoubleShiftUnit p B u ∨ (((2 * u - 1) / p : ℕ) : ZMod p) ∉ activeSubgroupModP p
/-- Source-active `1/p`-core `S_0` (unrestricted) and `S_0^{act}` (active-domain). -/
noncomputable def s0CoreFinset (p B : ℕ) [NeZero p] (activeOnly : Bool) : Finset (ZMod (p ^ B)) := by
  classical exact Finset.univ.filter fun u : ZMod (p ^ B) =>
    if activeOnly then u ∈ activeSubgroup p B ∧ ¬ isDoubleShiftActive p B u.val
    else IsUnit u ∧ ¬ isDoubleShiftUnit p B u.val
/-- Immediate Syracuse step cost `c(r)` at lifted residue `r ∈ ZMod (p^(B+1))`. -/
def klStepCost (p B : ℕ) (v : ZMod (p ^ B) → ℝ) (r : ZMod (p ^ (B + 1))) : ℝ :=
  if (2 * r.val) % p = 1 ∧ (2 * r.val) % (p ^ 2) ≠ 1 then v (((2 * r.val - 1) / p : ℕ) : ZMod (p ^ B)) else 0
/-- Canonical finite-order doubling resolvent solving `f(r) = klStepCost(r) + q · f(2r)`. -/
noncomputable def klResolvent (p B : ℕ) [Fact (Nat.Prime p)] (q : ℝ)
    (v : ZMod (p ^ B) → ℝ) (r : ZMod (p ^ (B + 1))) : ℝ :=
  let d := orderOf (2 : ZMod (p ^ (B + 1)))
  (∑ t ∈ Finset.range d, q ^ t * klStepCost p B v ((2 : ZMod (p ^ (B + 1))) ^ t * r)) / (1 - q ^ d)

lemma klResolvent_eq_stepCost_add (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : ZMod (p ^ B) → ℝ) (r : ZMod (p ^ (B + 1))) :
    klResolvent p B q v r = klStepCost p B v r + q * klResolvent p B q v (2 * r) := by
  let d := orderOf (2 : ZMod (p ^ (B + 1)))
  let g : ℕ → ℝ := fun t => q ^ t * klStepCost p B v ((2 : ZMod (p ^ (B + 1))) ^ t * r)
  have hden : 1 - q ^ d ≠ 0 := by
    linarith [pow_lt_one₀ hq0.le hq1 (ne_of_gt (orderOf_two_mod_pow_pos p (B + 1) hp2 (Nat.succ_pos B)))]
  have hshift : q * ∑ t ∈ Finset.range d, q ^ t * klStepCost p B v ((2 : ZMod (p ^ (B + 1))) ^ t * (2 * r)) =
      ∑ t ∈ Finset.range d, g (t + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by
      dsimp only [g]; rw [show (2 : ZMod (p ^ (B + 1))) ^ t * (2 * r) = (2 : ZMod (p ^ (B + 1))) ^ (t + 1) * r by ring,
        ← mul_assoc, ← pow_succ']
  have hlast : g d = q ^ d * klStepCost p B v r := by
    dsimp only [g]; rw [show (2 : ZMod (p ^ (B + 1))) ^ d = 1 from pow_orderOf_eq_one _, one_mul]
  have hsum : ∑ t ∈ Finset.range d, g t = (1 - q ^ d) * klStepCost p B v r + ∑ t ∈ Finset.range d, g (t + 1) := by
    linarith [Finset.sum_range_succ g d, Finset.sum_range_succ' g d, hlast, show g 0 = klStepCost p B v r by simp [g]]
  show (∑ t ∈ Finset.range d, g t) / (1 - q ^ d) = klStepCost p B v r +
    q * ((∑ t ∈ Finset.range d, q ^ t * klStepCost p B v ((2 : ZMod (p ^ (B + 1))) ^ t * (2 * r))) / (1 - q ^ d))
  rw [mul_div_assoc', hshift, hsum]; field_simp [hden]

/-- Finite-`α` Krasikov-Lagarias Bellman operator `(T_{p,α}^{(B)} v)(u) = min_j f_v(u + j·p^B)`. -/
noncomputable def klFiniteAlphaOperator (p B : ℕ) [Fact (Nat.Prime p)] (α : ℝ)
    (v : ZMod (p ^ B) → ℝ) (u : ZMod (p ^ B)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, (Fact.out : Nat.Prime p).pos⟩⟩)
    fun j : Fin p => klResolvent p B ((2 : ℝ) ^ (-α)) v (liftResidue p B u j)

private lemma add_mul_mod_of_dvd {a b c d : ℕ} (hd : d ∣ c) : (a + b * c) % d = a % d := by
  obtain ⟨m, rfl⟩ := hd; rw [show b * (d * m) = (b * m) * d by ring, Nat.add_mul_mod_self_right]

private lemma stepCost_zero_of_shift (p B : ℕ) [Fact (Nat.Prime p)] (hB : 2 ≤ B)
    (v : ZMod (p ^ B) → ℝ) (u : ZMod (p ^ B)) (j : Fin p)
    (hcase : isDoubleShiftUnit p B u.val ∨
      (isDoubleShiftActive p B u.val ∧ ∀ u' : ZMod (p ^ B), u' ∉ activeSubgroup p B → v u' = 0)) :
    klStepCost p B v (liftResidue p B u j) = 0 := by
  have h2r : 2 * (liftResidue p B u j).val = 2 * u.val + 2 * j.val * p ^ B := by rw [liftResidue_val]; ring
  unfold klStepCost; rw [h2r, add_mul_mod_of_dvd (dvd_pow_self p (by omega)), add_mul_mod_of_dvd (Nat.pow_dvd_pow p hB)]
  split_ifs with hc
  · rcases hcase with (hne | heq) | ⟨(hne | heq) | hnot, hvan⟩
    · exact absurd hc.1 hne
    · exact absurd heq hc.2
    · exact absurd hc.1 hne
    · exact absurd heq hc.2
    · have hu_pos : 1 ≤ 2 * u.val := by by_contra h0; rw [show 2 * u.val = 0 by omega, Nat.zero_mod] at hc; omega
      have hdiv : (2 * u.val + 2 * j.val * p ^ B - 1) / p = (2 * u.val - 1) / p + 2 * j.val * p ^ (B - 1) := by
        have hpb : p ^ B = p ^ (B - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ]
        rw [show 2 * u.val + 2 * j.val * p ^ B - 1 = (2 * u.val - 1) + (2 * j.val * p ^ (B - 1)) * p by
          rw [Nat.add_comm (2 * u.val), Nat.add_sub_assoc hu_pos, Nat.add_comm,
            show 2 * j.val * p ^ B = (2 * j.val * p ^ (B - 1)) * p by
              calc _ = 2 * j.val * (p ^ (B - 1) * p) := congrArg (2 * j.val * ·) hpb
                _ = _ := by ring], Nat.add_mul_div_right _ _ (Fact.out : Nat.Prime p).pos]
      exact hvan _ fun hm => by
        have h := (Finset.mem_filter.mp hm).2
        rw [ZMod.val_natCast, natCast_mod_pow_zmod_p (by omega : 1 ≤ B), hdiv, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega : B - 1 ≠ 0), mul_zero, add_zero] at h
        exact hnot h
  · rfl

/-- Exact finite-`α` double-shift reduction (both unrestricted and active-domain). -/
theorem klFiniteAlphaDoubleShiftReduction (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (hB : 2 ≤ B) {α : ℝ} (hα : 0 < α) (v : ZMod (p ^ B) → ℝ) (u : ZMod (p ^ B)) :
    (isDoubleShiftUnit p B u.val → klFiniteAlphaOperator p B α v u =
      (2 : ℝ) ^ (-α) * klFiniteAlphaOperator p B α v ((2 : ZMod (p ^ B)) * u)) ∧
    ((∀ u' : ZMod (p ^ B), u' ∉ activeSubgroup p B → v u' = 0) → isDoubleShiftActive p B u.val →
      klFiniteAlphaOperator p B α v u =
        (2 : ℝ) ^ (-α) * klFiniteAlphaOperator p B α v ((2 : ZMod (p ^ B)) * u)) := by
  have hq0 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hred : (∀ j : Fin p, klStepCost p B v (liftResidue p B u j) = 0) → klFiniteAlphaOperator p B α v u =
      (2 : ℝ) ^ (-α) * klFiniteAlphaOperator p B α v ((2 : ZMod (p ^ B)) * u) := fun hzero => by
    let π := liftDigitBijection p hp2 ((2 * u.val) / p ^ B)
    have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, (Fact.out : Nat.Prime p).pos⟩⟩
    unfold klFiniteAlphaOperator
    rw [Finset.inf'_congr hne rfl fun j _ => klResolvent_mul2_shift_eq p B hp2 ((2 : ℝ) ^ (-α))
      (klStepCost p B v) (klResolvent p B ((2 : ℝ) ^ (-α)) v) (klResolvent_eq_stepCost_add p B hp2 hq0 hq1 v) u hzero j]
    have hmul : (2 : ℝ) ^ (-α) * Finset.univ.inf' hne
        (fun j : Fin p => klResolvent p B ((2 : ℝ) ^ (-α)) v (liftResidue p B ((2 : ZMod (p ^ B)) * u) (π j))) =
        Finset.univ.inf' hne (fun j : Fin p => (2 : ℝ) ^ (-α) *
          klResolvent p B ((2 : ℝ) ^ (-α)) v (liftResidue p B ((2 : ZMod (p ^ B)) * u) (π j))) :=
      le_antisymm (Finset.le_inf' hne _ fun j hj => mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hq0.le)
        (let ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hne
          (fun j : Fin p => klResolvent p B ((2 : ℝ) ^ (-α)) v (liftResidue p B ((2 : ZMod (p ^ B)) * u) (π j)))
          by rw [hmin]; exact Finset.inf'_le _ hj₀)
    rw [← hmul]; congr 1
    exact le_antisymm
      (Finset.le_inf' hne _ fun j _ => (Finset.inf'_le (f := fun i => klResolvent p B ((2 : ℝ) ^ (-α)) v
        (liftResidue p B ((2 : ZMod (p ^ B)) * u) (π i))) (Finset.mem_univ (π.symm j))).trans_eq (by simp))
      (Finset.le_inf' hne _ fun j _ => Finset.inf'_le _ (Finset.mem_univ (π j)))
  exact ⟨fun hu => hred fun j => stepCost_zero_of_shift p B hB v u j (Or.inl hu),
    fun hvan hu => hred fun j => stepCost_zero_of_shift p B hB v u j (Or.inr ⟨hu, hvan⟩)⟩

/-! ## 3. Exact `1/p` Core Cardinality Ratios -/

private lemma card_filter_modP_eq (p B : ℕ) [NeZero p] (hB : 1 ≤ B) (S : Finset (ZMod p)) :
    (Finset.univ.filter fun u : ZMod (p ^ B) => ((u.val : ℕ) : ZMod p) ∈ S).card = S.card * p ^ (B - 1) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hpb : p * p ^ (B - 1) = p ^ B := by conv_rhs => rw [← Nat.sub_add_cancel hB, pow_succ']
  rw [← show (S ×ˢ (Finset.univ : Finset (Fin (p ^ (B - 1))))).card = S.card * p ^ (B - 1) by simp]
  refine Finset.card_bij (fun u _ => (((u.val : ℕ) : ZMod p),
    ⟨u.val / p, Nat.div_lt_of_lt_mul (by rw [hpb]; exact u.val_lt)⟩))
    (fun u hu => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ heq => ZMod.val_injective (p ^ B) (by
      have hm : u₁.val % p = u₂.val % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp (congrArg Prod.fst heq)
      have hd : u₁.val / p = u₂.val / p := congrArg (fun x => x.2.val) heq
      rw [← Nat.mod_add_div u₁.val p, ← Nat.mod_add_div u₂.val p, hm, hd]))
    (fun ⟨a, q⟩ hmem => by
      have hlt : a.val + p * q.val < p ^ B := calc
        a.val + p * q.val < p + p * q.val := Nat.add_lt_add_right a.val_lt _
        _ = p * (q.val + 1) := by ring
        _ ≤ p * p ^ (B - 1) := Nat.mul_le_mul_left p q.isLt
        _ = p ^ B := hpb
      have hval : ((a.val + p * q.val : ℕ) : ZMod (p ^ B)).val = a.val + p * q.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨((a.val + p * q.val : ℕ) : ZMod (p ^ B)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
        exact (Finset.mem_product.mp hmem).1⟩, Prod.ext ?_ (Fin.ext ?_)⟩
      · dsimp only; rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · dsimp only; rw [hval, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt a.val_lt, zero_add])

private lemma s0_lift_lt {p B : ℕ} (hp : Nat.Prime p) (hB : 2 ≤ B) (m : ZMod (p ^ (B - 1))) :
    (p + 1) / 2 + m.val * p < p ^ B := by
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpb1 : p ^ (B - 1) * p = p ^ B := by conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ]
  calc (p + 1) / 2 + m.val * p < p + m.val * p := Nat.add_lt_add_right (by have := hp.two_le; omega) _
    _ = (m.val + 1) * p := by ring
    _ ≤ p ^ (B - 1) * p := Nat.mul_le_mul_right p m.val_lt
    _ = p ^ B := hpb1

private lemma card_s0CoreFinset_eq (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 2 ≤ B) (activeOnly : Bool) :
    (s0CoreFinset p B activeOnly).card =
      (if activeOnly then activeSubgroupModP p else Finset.univ.erase (0 : ZMod p)).card * p ^ (B - 2) := by
  have hp : Nat.Prime p := Fact.out; have hp_pos : 0 < p := hp.pos
  have hp_odd : 2 * ((p + 1) / 2) = p + 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hu0_lt : (p + 1) / 2 < p := by have := hp.two_le; omega
  have hpb1 : p * p ^ (B - 1) = p ^ B := by conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ']
  let inv2 : ZMod p := ((p + 1) / 2 : ℕ)
  have h2inv : (2 : ZMod p) * inv2 = 1 := by
    simpa [inv2] using (show ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = 1 by
      rw [hp_odd, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add])
  let S : Finset (ZMod p) := if activeOnly then activeSubgroupModP p else Finset.univ.erase 0
  have hcard_S : (Finset.univ.filter fun m : ZMod (p ^ (B - 1)) => ((1 + 2 * m.val : ℕ) : ZMod p) ∈ S).card =
      S.card * p ^ (B - 2) := by
    rw [show Finset.univ.filter (fun m : ZMod (p ^ (B - 1)) => ((1 + 2 * m.val : ℕ) : ZMod p) ∈ S) =
      Finset.univ.filter (fun m : ZMod (p ^ (B - 1)) => ((m.val : ℕ) : ZMod p) ∈ S.image fun x => (x - 1) * inv2) by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hm => ⟨_, hm, by push_cast; linear_combination (m.val : ZMod p) * h2inv⟩,
          fun ⟨x, hx, heq⟩ => by rwa [show x = ((1 + 2 * m.val : ℕ) : ZMod p) by
            push_cast; linear_combination 2 * heq - (x - 1) * h2inv] at hx⟩,
      card_filter_modP_eq p (B - 1) (by omega), show B - 1 - 1 = B - 2 by omega,
      Finset.card_image_of_injective S fun x₁ x₂ h => by linear_combination 2 * h - (x₁ - x₂) * h2inv]
  have hmem : ∀ m : ZMod (p ^ (B - 1)), ((((p + 1) / 2 + m.val * p : ℕ) : ZMod (p ^ B)) ∈ s0CoreFinset p B activeOnly ↔
      ((1 + 2 * m.val : ℕ) : ZMod p) ∈ S) := fun m => by
    let uval := (p + 1) / 2 + m.val * p
    have hu_val : ((uval : ZMod (p ^ B))).val = uval := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (s0_lift_lt hp hB m)]
    have h2u_eq : 2 * uval = p * (1 + 2 * m.val) + 1 := by dsimp [uval]; nlinarith [hp_odd]
    have h1p : (2 * uval) % p = 1 := by
      rw [h2u_eq, show p * (1 + 2 * m.val) + 1 = 1 + (1 + 2 * m.val) * p by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.one_lt]
    have hdiv : (2 * uval - 1) / p = 1 + 2 * m.val := by
      rw [show 2 * uval - 1 = p * (1 + 2 * m.val) by omega, Nat.mul_div_cancel_left _ hp_pos]
    have h2p_iff : (2 * uval) % (p ^ 2) ≠ 1 ↔ ((1 + 2 * m.val : ℕ) : ZMod p) ≠ 0 := by
      have hp2_gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
      rw [ne_eq, ne_eq, not_iff_not, ZMod.natCast_eq_zero_iff]
      exact ⟨fun heq => (Nat.mul_dvd_mul_iff_left hp_pos).mp (by
          rw [← pow_two, show p * (1 + 2 * m.val) = 2 * uval - 1 by omega]
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 (by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * uval), Nat.ModEq, Nat.mod_eq_of_lt hp2_gt] using heq))),
        fun ⟨c, hc⟩ => by rw [h2u_eq, hc, show p * (p * c) + 1 = 1 + c * p ^ 2 by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2_gt]⟩
    have hunit : IsUnit ((uval : ZMod (p ^ B))) := (ZMod.isUnit_iff_coprime uval (p ^ B)).mpr
      ((hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd 2); omega).symm.pow_right B)
    have hact : ((uval : ZMod (p ^ B))) ∈ activeSubgroup p B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hu_val]
      have h2m : (2 : ZMod p) * (uval : ZMod p) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff (2 * uval) 1 p).mpr
          (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h1p)
      exact (mem_activeSubgroupModP_iff p hp2 _).mpr ⟨orderOf (2 : ZMod p) - 1, by
        calc _ = (2 : ZMod p) ^ (orderOf (2 : ZMod p) - 1) * ((2 : ZMod p) * (uval : ZMod p)) := by rw [h2m, mul_one]
          _ = (2 : ZMod p) ^ (orderOf (2 : ZMod p) - 1 + 1) * (uval : ZMod p) := by rw [← mul_assoc, ← pow_succ]
          _ = (uval : ZMod p) := by rw [Nat.sub_add_cancel (orderOf_two_mod_p_spec p hp2).1, pow_orderOf_eq_one, one_mul]⟩⟩
    change ((uval : ZMod (p ^ B))) ∈ s0CoreFinset p B activeOnly ↔ ((1 + 2 * m.val : ℕ) : ZMod p) ∈ S
    classical unfold s0CoreFinset; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hu_val]
    cases activeOnly
    · simp only [Bool.false_eq_true, ↓reduceIte, isDoubleShiftUnit, not_or, not_not, h1p, true_and,
        hunit, h2p_iff, S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    · simp only [↓reduceIte, isDoubleShiftActive, isDoubleShiftUnit, not_or, not_not, h1p, true_and, hact, hdiv, S]
      exact ⟨fun h => h.2, fun h => ⟨h2p_iff.mpr fun h0 => zero_not_mem_activeSubgroupModP p hp2 (by rwa [h0] at h), h⟩⟩
  rw [← hcard_S]
  refine (Finset.card_bij (fun m _ => (((p + 1) / 2 + m.val * p : ℕ) : ZMod (p ^ B)))
    (fun m hm => (hmem m).mpr (Finset.mem_filter.mp hm).2)
    (fun m₁ _ m₂ _ heq => ZMod.val_injective (p ^ (B - 1)) (by
      have hv := congrArg ZMod.val heq
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (s0_lift_lt hp hB m₁), Nat.mod_eq_of_lt (s0_lift_lt hp hB m₂)] at hv
      exact Nat.eq_of_mul_eq_mul_right hp_pos (Nat.add_left_cancel hv)))
    (fun u hu => by
      have h1p : (2 * u.val) % p = 1 := by
        classical unfold s0CoreFinset at hu; rw [Finset.mem_filter] at hu
        cases activeOnly <;>
          simp only [Bool.false_eq_true, ↓reduceIte, isDoubleShiftActive, isDoubleShiftUnit, not_or, not_not] at hu
        · exact hu.2.2.1
        · exact hu.2.2.1.1
      have hmod_u : u.val % p = (p + 1) / 2 := by
        have hcop : Nat.Coprime 2 p := by simpa [pow_one] using coprime_two_pow_odd p 1 hp2
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hu0_lt] using Nat.ModEq.cancel_left_of_coprime hcop.symm
          (show 2 * (u.val % p) ≡ 2 * ((p + 1) / 2) [MOD p] by
            rw [hp_odd, Nat.ModEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h1p,
              show p + 1 = 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp.one_lt])
      let m : ZMod (p ^ (B - 1)) := ((u.val / p : ℕ) : ZMod (p ^ (B - 1)))
      have hu_eq : (((p + 1) / 2 + m.val * p : ℕ) : ZMod (p ^ B)) = u := by
        rw [show m.val = u.val / p by rw [ZMod.val_natCast, Nat.mod_eq_of_lt
          (Nat.div_lt_of_lt_mul (by rw [hpb1]; exact u.val_lt))],
          ← hmod_u, Nat.mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem m).mp (by rwa [hu_eq])⟩, hu_eq⟩)).symm

/-- Exact `1/p` core cardinality ratios: `p · |S_0| = φ(p^B)` and `p · |S_0^{act}| = |V_active|`. -/
theorem klDoubleShift_card_ratio (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 2 ≤ B) :
    p * (s0CoreFinset p B false).card = Nat.totient (p ^ B) ∧
      p * (s0CoreFinset p B true).card = (activeSubgroup p B).card := by
  have hpow : p * p ^ (B - 2) = p ^ (B - 1) := by rw [← pow_succ', show B - 2 + 1 = B - 1 by omega]
  constructor
  · rw [card_s0CoreFinset_eq p B hp2 hB false]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, Nat.totient_prime_pow Fact.out (by omega : 0 < B)]; rw [← hpow]; ring
  · rw [card_s0CoreFinset_eq p B hp2 hB true, ite_eq_left rfl,
      show (activeSubgroup p B).card = (activeSubgroupModP p).card * p ^ (B - 1) from
        card_filter_modP_eq p B (by omega) (activeSubgroupModP p), ← hpow]; ring

/-! ## 4. Eigenfunction, Fixed-Point, and Tropical-Limit Lifting -/

/-- Eigenvalue recursion (`T v = R • v`, `R > 0` cancels), `t`-step lift, and `-α⁻¹ log₂` limit. -/
theorem klDoubleShift_eigen_lift (p B : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hB : 2 ≤ B)
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (v : ZMod (p ^ B) → ℝ)
    (hvan : ∀ u' : ZMod (p ^ B), u' ∉ activeSubgroup p B → v u' = 0)
    (heig : ∀ u : ZMod (p ^ B), klFiniteAlphaOperator p B α v u = R * v u) :
    (∀ u : ZMod (p ^ B), isDoubleShiftActive p B u.val → v u = (2 : ℝ) ^ (-α) * v ((2 : ZMod (p ^ B)) * u)) ∧
    (∀ (u : ZMod (p ^ B)) (t : ℕ), (∀ i < t, isDoubleShiftActive p B (((2 : ZMod (p ^ B)) ^ i * u).val)) →
      v u = (2 : ℝ) ^ (-α * (t : ℝ)) * v ((2 : ZMod (p ^ B)) ^ t * u)) ∧
    (∀ u : ZMod (p ^ B), isDoubleShiftActive p B u.val → 0 < v ((2 : ZMod (p ^ B)) * u) →
      -α⁻¹ * Real.logb 2 (v u) = 1 + (-α⁻¹ * Real.logb 2 (v ((2 : ZMod (p ^ B)) * u)))) := by
  have h1 : ∀ u : ZMod (p ^ B), isDoubleShiftActive p B u.val →
      v u = (2 : ℝ) ^ (-α) * v ((2 : ZMod (p ^ B)) * u) := fun u hu => by
    have hred := (klFiniteAlphaDoubleShiftReduction p B hp2 hB hα v u).2 hvan hu
    rw [heig u, heig ((2 : ZMod (p ^ B)) * u)] at hred; exact mul_left_cancel₀ (ne_of_gt hR) (by linarith)
  have hiter : ∀ (u : ZMod (p ^ B)) (t : ℕ), (∀ i < t, isDoubleShiftActive p B (((2 : ZMod (p ^ B)) ^ i * u).val)) →
      v u = (2 : ℝ) ^ (-α * (t : ℝ)) * v ((2 : ZMod (p ^ B)) ^ t * u) := fun u t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hs; rw [ih fun i hi => hs i (Nat.lt_succ_of_lt hi), h1 _ (hs t (Nat.lt_succ_self t)),
        show (2 : ZMod (p ^ B)) * ((2 : ZMod (p ^ B)) ^ t * u) = (2 : ZMod (p ^ B)) ^ (t + 1) * u by ring,
        ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; push_cast; ring
  exact ⟨h1, hiter, fun u hu hv2 => by
    rw [h1 u hu, Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)) (ne_of_gt hv2),
      Real.logb_rpow (by norm_num) (by norm_num)]; field_simp [ne_of_gt hα]; ring⟩

/-! ## 5. Combined `SB #673` Flagship Bundle -/

/-- Combined `SB #673` theorem pairing tropical MPG monotonicity, limit existence, finite-`α`
    double-shift reduction, and `1/p` core cardinality ratios. -/
theorem krasikov_tropical_mpg_monotonicity_and_double_shift_core
    (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (certs : ∀ n : ℕ, TropicalCert p (n + 1)) :
    (∀ n : ℕ, (certs (n + 1)).val ≤ (certs n).val) ∧
      (Tendsto (fun n => ((certs n).val : ℝ)) atTop (𝓝 (⨅ n, ((certs n).val : ℝ))) ∧
        0 ≤ ⨅ n, ((certs n).val : ℝ)) ∧ (certP3B2.val = 2) ∧
      (∀ B : ℕ, 2 ≤ B → ∀ {α : ℝ}, 0 < α → ∀ (v : ZMod (p ^ B) → ℝ) (u : ZMod (p ^ B)),
        isDoubleShiftUnit p B u.val → klFiniteAlphaOperator p B α v u =
          (2 : ℝ) ^ (-α) * klFiniteAlphaOperator p B α v ((2 : ZMod (p ^ B)) * u)) ∧
      (∀ B : ℕ, 2 ≤ B → p * (s0CoreFinset p B false).card = Nat.totient (p ^ B) ∧
        p * (s0CoreFinset p B true).card = (activeSubgroup p B).card) := by
  have hbase := krasikov_bellman_tropical_mpg_monotonicity_core p hp2 certs
  exact ⟨hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2,
    fun B hB _ hα v u hu => (klFiniteAlphaDoubleShiftReduction p B hp2 hB hα v u).1 hu,
    fun B hB => klDoubleShift_card_ratio p B hp2 hB⟩
end CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction
/- APAF Bioinformatics | KrasikovFiniteAlphaDoubleShiftReduction.lean | Approved | 2026-12-26 -/
