/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingBase

/-!
# Carry-Split Convolution & Fermat-Prime Kakutani Carry Atom (`SB #703` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; zero private helper clones):

1. **Exact Syracuse carry-split convolution** on `ZMod (p ^ (L₁ + L₂))`
   (`syrCarryJointProb_marginal_eq`, `syrZModProb_carry_split_conv`,
   `syrZModDensity_carry_split_conv`, `syracuseNu_carry_split_conv`, `syrZModDensity_mean_eq_one`).
2. **Universal Fermat-prime (`p = 2 ^ m + 1`, `m ≥ 1`) Kakutani fixed-point carry-atom theorem**
   (`fermat_kakutani_carry_atom_eq`, `fermat_carry_atom_mass_floor`,
   `fermat_carry_atom_unit_and_e2_nogo`), proving that along the constant word `m^{L₁}` the
   low residue is `-1 (mod p^{L₁})`, the exact carry is `c_* = 2^{-m L₁} - 1 (mod p^{L₂})`,
   and pure carry-support cardinality is not immune to the Kakutani `-1` pole.
3. **Certified carry-atom witnesses** (`fermat_carry_atom_certified_witnesses`):
   `c_* = 10` at `(3, 5, 3)`, `c_* = 18` at `(3, 6, 3)`, `c_* = 37` at `(3, 5, 4)`,
   and `c_* = 83` at `(5, 3, 3)`.
4. **Principal declaration:** `krasikov_carry_split_convolution_and_pigeonhole_ceiling_core`.
-/

namespace CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

/-! ## 1. Exact Syracuse Carry-Split Convolution Identity -/

/-- Exact marginal recovery: `∑_{c, r} P(u₀ + p^{L₁} c, S_{L₁} = r) = P(X_{L₁} = u₀)`. -/
theorem syrCarryJointProb_marginal_eq {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (u₀ : ZMod (p ^ L₁)) :
    ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        syrCarryJointProb p hp hp_odd q L₁ L₂ u₀ c r =
      syrZModProb p hp hp_odd q L₁ u₀ := by
  have : NeZero (Nat.totient (p ^ L₂)) := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos L₂)).ne'⟩
  have hsum_r : ∀ c : ZMod (p ^ L₂),
      ∑ r : ZMod (Nat.totient (p ^ L₂)), syrCarryJointProb p hp hp_odd q L₁ L₂ u₀ c r =
      ∑' v : Fin L₁ → ℕ,
        if syrZModVal p (L₁ + L₂) L₁ hp hp_odd v = packSplit p L₁ L₂ u₀ c
        then stepWordProb q v else 0 := fun c => by
    unfold syrCarryJointProb
    rw [← Summable.tsum_finsetSum fun r _ => summable_stepWordProb_ite hq0 hq1 _]
    refine tsum_congr fun v => ?_
    rw [Finset.sum_eq_single (stepWordSum v : ZMod (Nat.totient (p ^ L₂)))]
    · by_cases hv : syrZModVal p (L₁ + L₂) L₁ hp hp_odd v = packSplit p L₁ L₂ u₀ c <;> simp [hv]
    · intro r _ hr; exact ite_eq_right fun h => hr h.2.symm
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hsum_r]; unfold syrZModProb
  rw [← Summable.tsum_finsetSum fun c _ => summable_stepWordProb_ite hq0 hq1 _]
  refine tsum_congr fun v => ?_
  have hlow := modProj_syrZModVal hp hp_odd (Nat.le_add_right L₁ L₂) v
  rw [Finset.sum_eq_single (highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v))]
  · have hiff := packSplit_eq_iff hp.pos (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v) u₀
      (highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v))
    have hu_iff : (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v =
        packSplit p L₁ L₂ u₀ (highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v))) ↔
        syrZModVal p L₁ L₁ hp hp_odd v = u₀ := by
      rw [hiff]
      exact ⟨fun h => by rw [← hlow]; exact h.1,
             fun h => ⟨by change modProj _ _ _ _ _ = _; rw [hlow, h], rfl⟩⟩
    by_cases h1 : syrZModVal p L₁ L₁ hp hp_odd v = u₀
    · rw [ite_eq_left (hu_iff.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (mt hu_iff.mp h1), ite_eq_right h1]
  · intro c _ hc
    exact ite_eq_right fun heq => hc ((packSplit_eq_iff hp.pos _ u₀ c).mp heq).2.symm
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Exact carry-split probability convolution identity on `ZMod (p ^ (L₁ + L₂))`. -/
theorem syrZModProb_carry_split_conv {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hL₂ : 1 ≤ L₂) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u₀ : ZMod (p ^ L₁)) (t : ZMod (p ^ L₂)) :
    syrZModProb p hp hp_odd q (L₁ + L₂) (packSplit p L₁ L₂ u₀ t) =
      ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        syrCarryJointProb p hp hp_odd q L₁ L₂ u₀ c r *
          if IsUnit (t - c)
          then syrZModProb p hp hp_odd q L₂ ((twoUnit hp hp_odd L₂) ^ r.val * (t - c))
          else 0 := by
  have : NeZero (Nat.totient (p ^ L₂)) := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos L₂)).ne'⟩
  let cOf : (Fin L₁ → ℕ) → ZMod (p ^ L₂) := fun v₁ =>
    highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁)
  let rOf : (Fin L₁ → ℕ) → ZMod (Nat.totient (p ^ L₂)) := fun v₁ => stepWordSum v₁
  let zOf : (Fin L₁ → ℕ) → ZMod (p ^ L₂) := fun v₁ =>
    (twoUnit hp hp_odd L₂) ^ (rOf v₁).val * (t - cOf v₁)
  unfold syrZModProb; rw [← (finWordSplit L₁ L₂).symm.tsum_eq]
  have hrew : (fun pr : (Fin L₁ → ℕ) × (Fin L₂ → ℕ) =>
      if syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd ((finWordSplit L₁ L₂).symm pr) =
          packSplit p L₁ L₂ u₀ t
      then stepWordProb q ((finWordSplit L₁ L₂).symm pr) else 0) =
      fun pr => (if syrZModVal p L₁ L₁ hp hp_odd pr.1 = u₀ then stepWordProb q pr.1 else 0) *
        (if IsUnit (t - cOf pr.1)
         then if syrZModVal p L₂ L₂ hp hp_odd pr.2 = zOf pr.1 then stepWordProb q pr.2 else 0
         else 0) := funext fun ⟨v₁, v₂⟩ => by
    have hiff := syrZModVal_append_eq_iff hp hp_odd hL₂ u₀ t v₁ v₂
    change (if syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd (Fin.append v₁ v₂) =
        packSplit p L₁ L₂ u₀ t then stepWordProb q (Fin.append v₁ v₂) else 0) = _
    by_cases hA : syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd (Fin.append v₁ v₂) =
        packSplit p L₁ L₂ u₀ t
    · rcases hiff.mp hA with ⟨h1, h2, h3⟩
      rw [ite_eq_left hA, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, stepWordProb_append]
    · rw [ite_eq_right hA]
      by_cases h1 : syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀
      · rw [ite_eq_left h1]; by_cases h2 : IsUnit (t - cOf v₁)
        · rw [ite_eq_left h2, ite_eq_right fun h3 => hA (hiff.mpr ⟨h1, h2, h3⟩), mul_zero]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hrew]
  have hs_prod : Summable (fun pr : (Fin L₁ → ℕ) × (Fin L₂ → ℕ) =>
      (if syrZModVal p L₁ L₁ hp hp_odd pr.1 = u₀ then stepWordProb q pr.1 else 0) *
      (if IsUnit (t - cOf pr.1)
       then if syrZModVal p L₂ L₂ hp hp_odd pr.2 = zOf pr.1 then stepWordProb q pr.2 else 0
       else 0)) :=
    Summable.of_nonneg_of_le
      (fun pr => mul_nonneg (by split_ifs; exact stepWordProb_nonneg hq0 hq1.le pr.1; exact le_rfl)
        (by split_ifs; exact stepWordProb_nonneg hq0 hq1.le pr.2; exact le_rfl; exact le_rfl))
      (fun pr => mul_le_mul (by split_ifs; exact le_rfl; exact stepWordProb_nonneg hq0 hq1.le pr.1)
        (by split_ifs; exact le_rfl; exact stepWordProb_nonneg hq0 hq1.le pr.2
            exact stepWordProb_nonneg hq0 hq1.le pr.2)
        (by split_ifs; exact stepWordProb_nonneg hq0 hq1.le pr.2; exact le_rfl; exact le_rfl)
        (stepWordProb_nonneg hq0 hq1.le pr.1))
      (Summable.mul_of_nonneg (hasSum_stepWordProb hq0 hq1 L₁).summable
        (hasSum_stepWordProb hq0 hq1 L₂).summable
        (stepWordProb_nonneg hq0 hq1.le) (stepWordProb_nonneg hq0 hq1.le))
  rw [hs_prod.tsum_prod' fun v₁ => by
    by_cases h2 : IsUnit (t - cOf v₁)
    · simpa only [ite_eq_left h2] using (summable_stepWordProb_ite hq0 hq1 _).mul_left _
    · simp only [ite_eq_right h2, mul_zero]; exact summable_zero]
  have hinner : ∀ v₁ : Fin L₁ → ℕ,
      (∑' v₂ : Fin L₂ → ℕ,
        (if syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀ then stepWordProb q v₁ else 0) *
        (if IsUnit (t - cOf v₁)
         then if syrZModVal p L₂ L₂ hp hp_odd v₂ = zOf v₁ then stepWordProb q v₂ else 0
         else 0)) =
      ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        (if syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ = packSplit p L₁ L₂ u₀ c ∧ rOf v₁ = r
         then stepWordProb q v₁ else 0) *
        (if IsUnit (t - c)
         then ∑' v₂ : Fin L₂ → ℕ,
           if syrZModVal p L₂ L₂ hp hp_odd v₂ = (twoUnit hp hp_odd L₂) ^ r.val * (t - c)
           then stepWordProb q v₂ else 0
         else 0) := fun v₁ => by
    rw [tsum_mul_left, Finset.sum_eq_single (cOf v₁)]
    · rw [Finset.sum_eq_single (rOf v₁)]
      · have hlow := modProj_syrZModVal hp hp_odd (Nat.le_add_right L₁ L₂) v₁
        have hu_iff : (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ = packSplit p L₁ L₂ u₀ (cOf v₁)) ↔
            syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀ := by
          rw [packSplit_eq_iff hp.pos]
          exact ⟨fun h => by rw [← hlow]; exact h.1,
            fun h => ⟨by change modProj _ _ _ _ _ = _; rw [hlow, h], rfl⟩⟩
        have hc_iff : (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ = packSplit p L₁ L₂ u₀ (cOf v₁) ∧
            rOf v₁ = rOf v₁) ↔ syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀ := by simp [hu_iff]
        congr 1
        · by_cases h1 : syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀
          · rw [ite_eq_left h1, ite_eq_left (hc_iff.mpr h1)]
          · rw [ite_eq_right h1, ite_eq_right (mt hc_iff.mp h1)]
        · split_ifs <;> simp [zOf]
      · intro r _ hr; rw [ite_eq_right fun h => hr h.2.symm, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by
        rw [ite_eq_right fun h => hc ((packSplit_eq_iff hp.pos _ u₀ c).mp h.1).2.symm, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hinner]
  have hs_cr : ∀ (c : ZMod (p ^ L₂)) (r : ZMod (Nat.totient (p ^ L₂))),
      Summable (fun v₁ : Fin L₁ → ℕ =>
        (if syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ = packSplit p L₁ L₂ u₀ c ∧ rOf v₁ = r
         then stepWordProb q v₁ else 0) *
        (if IsUnit (t - c)
         then ∑' v₂ : Fin L₂ → ℕ,
           if syrZModVal p L₂ L₂ hp hp_odd v₂ = (twoUnit hp hp_odd L₂) ^ r.val * (t - c)
           then stepWordProb q v₂ else 0
         else 0)) := fun _ _ => (summable_stepWordProb_ite hq0 hq1 _).mul_right _
  rw [Summable.tsum_finsetSum fun c _ => summable_sum fun r _ => hs_cr c r]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Summable.tsum_finsetSum fun r _ => hs_cr c r]
  exact Finset.sum_congr rfl fun _ _ => by rw [tsum_mul_right]; rfl

private lemma totient_pow_add_real {p L₁ L₂ : ℕ} (hp : p.Prime) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) :
    (Nat.totient (p ^ (L₁ + L₂)) : ℝ) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (Nat.totient (p ^ L₁) : ℝ) * (Nat.totient (p ^ L₂) : ℝ) := by
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).ne'
  rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega),
      Nat.totient_prime_pow hp (by omega),
      show L₁ + L₂ - 1 = (L₁ - 1) + (L₂ - 1) + 1 by omega]
  push_cast [hp.one_le]
  rw [pow_succ, pow_add]; field_simp [hp1_ne]

/-- Exact Syracuse Haar-normalised carry-split convolution identity:
`H_{L₁+L₂}(u₀ + p^{L₁} t) = (p / (p - 1)) H_{L₁}(u₀) ∑_{c, r} P(c, r | u₀) H_{L₂}(2^r (t - c))`. -/
theorem syrZModDensity_carry_split_conv {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u₀ : ZMod (p ^ L₁)) (t : ZMod (p ^ L₂)) (hpos : 0 < syrZModProb p hp hp_odd q L₁ u₀) :
    syrZModDensity p hp hp_odd q (L₁ + L₂) (packSplit p L₁ L₂ u₀ t) =
      ((p : ℝ) / ((p : ℝ) - 1)) * syrZModDensity p hp hp_odd q L₁ u₀ *
        ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
          (syrCarryJointProb p hp hp_odd q L₁ L₂ u₀ c r / syrZModProb p hp hp_odd q L₁ u₀) *
            if IsUnit (t - c)
            then syrZModDensity p hp hp_odd q L₂ ((twoUnit hp hp_odd L₂) ^ r.val * (t - c))
            else 0 := by
  unfold syrZModDensity
  rw [syrZModProb_carry_split_conv hp hp_odd hL₂ hq0 hq1 u₀ t,
      totient_pow_add_real hp hL₁ hL₂, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hu : IsUnit (t - c)
  · rw [ite_eq_left hu, ite_eq_left hu]; field_simp [hpos.ne']
  · rw [ite_eq_right hu, ite_eq_right hu]; ring

private lemma syrZModProb_cast_dim {p k₁ k₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (q : ℝ) (h : k₁ = k₂) (x : ZMod (p ^ k₁)) :
    syrZModProb p hp hp_odd q k₂ (h ▸ x) = syrZModProb p hp hp_odd q k₁ x := by
  subst h; rfl

/-- Direct carry-split convolution bridge for `SB #702`'s `syracuseNu`. -/
theorem syracuseNu_carry_split_conv {p M₁ M₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u₀ : ZMod (p ^ (M₁ + 1))) (t : ZMod (p ^ (M₂ + 1))) :
    let hEq : M₁ + 1 + (M₂ + 1) = M₁ + M₂ + 1 + 1 := by omega
    syracuseNu hp hp_odd (M₁ + M₂ + 1) q (hEq ▸ packSplit p (M₁ + 1) (M₂ + 1) u₀ t) =
      ∑ c : ZMod (p ^ (M₂ + 1)), ∑ r : ZMod (Nat.totient (p ^ (M₂ + 1))),
        syrCarryJointProb p hp hp_odd q (M₁ + 1) (M₂ + 1) u₀ c r *
          if IsUnit (t - c)
          then syracuseNu hp hp_odd M₂ q ((twoUnit hp hp_odd (M₂ + 1)) ^ r.val * (t - c))
          else 0 := by
  intro hEq
  rw [← syrZModProb_eq_syracuseNu hp hp_odd hq0 hq1 (M₁ + M₂ + 1),
      syrZModProb_cast_dim hp hp_odd q hEq,
      syrZModProb_carry_split_conv hp hp_odd (by omega) hq0 hq1 u₀ t]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hu : IsUnit (t - c)
  · rw [ite_eq_left hu, ite_eq_left hu, syrZModProb_eq_syracuseNu hp hp_odd hq0 hq1 M₂]
  · rw [ite_eq_right hu, ite_eq_right hu]

/-- Unit-mean sanity check: `∑_{u ∈ U_k} H_k(u) / φ(p^k) = 1`. -/
theorem syrZModDensity_mean_eq_one {p k : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ u ∈ unitGroupFinset p k, syrZModDensity p hp hp_odd q k u) /
      (unitGroupFinset p k).card = 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsum : ∑ u ∈ unitGroupFinset p (M + 1), syrZModProb p hp hp_odd q (M + 1) u = 1 := by
    simp_rw [syrZModProb_eq_syracuseNu hp hp_odd hq0 hq1 M]
    rw [← syracuseNu_sum_eq_one hp hp_odd hq0 hq1 M]
    exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz =>
      syracuseNu_eq_zero_of_not_isUnit hp hp_odd hq0 hq1 M (mt (mem_unitGroupFinset z).mpr hz)
  have hcard : (unitGroupFinset p (M + 1)).card = Nat.totient (p ^ (M + 1)) := by
    rw [card_unitGroupFinset hp (by omega), Nat.totient_prime_pow hp (by omega)]
  unfold syrZModDensity; rw [← Finset.mul_sum, hsum, mul_one, hcard]
  exact div_self (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos (M + 1))).ne')

/-! ## 2. Universal Fermat-Prime Kakutani Fixed-Point Carry-Atom Theorem -/

/-- Constant step word of length `L₁` with every entry equal to `m - 1` (step size `m`). -/
def fermatConstWord (L₁ m : ℕ) : Fin L₁ → ℕ := fun _ => m - 1

/-- Exact Fermat-prime Kakutani carry digit `c_* = 2^{-m L₁} - 1` in `ZMod (p ^ L₂)`. -/
def fermatCarryAtom {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (m L₁ L₂ : ℕ) : ZMod (p ^ L₂) :=
  (((twoUnit hp hp_odd L₂)⁻¹ ^ (m * L₁) : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) - 1

lemma stepPrefSum_fermatConstWord {L₁ m : ℕ} (hm : 1 ≤ m) (j : Fin L₁) :
    stepPrefSum (fermatConstWord L₁ m) j = (j.val + 1) * m := by
  unfold stepPrefSum fermatConstWord
  have hm1 : m - 1 + 1 = m := by omega
  simp_rw [hm1]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  congr 1
  have hset : (Finset.univ.filter fun i : Fin L₁ => i ≤ j) = Finset.Iic j := by
    ext i; simp
  rw [hset, Fin.card_Iic]

lemma stepWordSum_fermatConstWord {L₁ m : ℕ} (hm : 1 ≤ m) :
    stepWordSum (fermatConstWord L₁ m) = m * L₁ := by
  unfold stepWordSum fermatConstWord
  have hm1 : m - 1 + 1 = m := by omega
  simp_rw [hm1]; simp [mul_comm]

/-- Closed-form evaluation of `fermatConstWord L₁ m` for any Fermat prime `p = 2 ^ m + 1`:
`syrZModVal (L₁ + L₂) L₁ (fermatConstWord L₁ m) = (p * 2^{-m})^{L₁} - 1`. -/
theorem syrZModVal_fermatConstWord_eq {p m L₁ L₂ : ℕ} [NeZero p]
    (hp : p.Prime) (hm : 1 ≤ m) (hF : p = 2 ^ m + 1) :
    let hp_odd : p ≠ 2 := by
      have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
    let inv2m : ZMod (p ^ (L₁ + L₂)) :=
      (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ m : (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂)))
    syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m) =
      ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) ^ L₁ - 1 := by
  intro hp_odd inv2m
  have h2m_mul : (2 : ZMod (p ^ (L₁ + L₂))) ^ m * inv2m = 1 := by
    change (((twoUnit hp hp_odd (L₁ + L₂)) ^ m : (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) *
      (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ m : (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) = 1
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have hp_sub : (p : ZMod (p ^ (L₁ + L₂))) * inv2m - 1 = inv2m := by
    have hpeq : (p : ZMod (p ^ (L₁ + L₂))) = (2 : ZMod (p ^ (L₁ + L₂))) ^ m + 1 := by
      rw [hF]; push_cast; rfl
    rw [hpeq, add_mul, one_mul, h2m_mul]; ring
  have hsum_eq : syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m) =
      inv2m * ∑ j ∈ Finset.range L₁, ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) ^ j := by
    unfold syrZModVal
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [stepPrefSum_fermatConstWord hm j, mul_comm (j.val + 1) m, pow_mul, mul_pow]
    have hpow : (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ (m * (j.val + 1)) :
          (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) = inv2m ^ (j.val + 1) := by
      rw [pow_mul, Units.val_pow_eq_pow_val]
    rw [pow_mul] at hpow
    rw [hpow, pow_succ']; ring
  calc syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m)
      = (∑ j ∈ Finset.range L₁, ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) ^ j) *
          ((p : ZMod (p ^ (L₁ + L₂))) * inv2m - 1) := by rw [hsum_eq, hp_sub, mul_comm]
    _ = ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) ^ L₁ - 1 :=
        geom_sum_mul ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) L₁

/-- **Universal Fermat-Prime Kakutani Carry-Atom Theorem:**
For every Fermat prime `p = 2 ^ m + 1` (`m ≥ 1`) and all `L₁, L₂ ≥ 1`:
1. `lowSplit (syrZModVal (fermatConstWord L₁ m)) = -1` (i.e. `p^{L₁} - 1`),
2. `highSplit (syrZModVal (fermatConstWord L₁ m)) = fermatCarryAtom hp hp_odd m L₁ L₂`,
3. `2^{m L₁} * (c_* + 1) = 1` in `ZMod (p ^ L₂)` (and `c_*` is uniquely determined by this). -/
theorem fermat_kakutani_carry_atom_eq {p m L₁ L₂ : ℕ} [NeZero p]
    (hp : p.Prime) (hm : 1 ≤ m) (hF : p = 2 ^ m + 1) :
    let hp_odd : p ≠ 2 := by
      have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
    let x := syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m)
    let cStar := fermatCarryAtom hp hp_odd m L₁ L₂
    lowSplit p L₁ L₂ x = -1 ∧
    (lowSplit p L₁ L₂ x).val = p ^ L₁ - 1 ∧
    highSplit p L₁ L₂ x = cStar ∧
    (2 : ZMod (p ^ L₂)) ^ (m * L₁) * (cStar + 1) = 1 ∧
    (∀ c : ZMod (p ^ L₂), (2 : ZMod (p ^ L₂)) ^ (m * L₁) * (c + 1) = 1 → c = cStar) := by
  intro hp_odd x cStar
  let inv2m : ZMod (p ^ (L₁ + L₂)) :=
    (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ m : (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂)))
  have hx : x = (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * inv2m ^ L₁ - 1 := by
    have h := syrZModVal_fermatConstWord_eq (L₁ := L₁) (L₂ := L₂) hp hm hF
    change x = ((p : ZMod (p ^ (L₁ + L₂))) * inv2m) ^ L₁ - 1 at h
    rw [h, mul_pow]
  have hproj_inv : modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁) (inv2m ^ L₁) = cStar + 1 := by
    dsimp only [cStar, fermatCarryAtom, inv2m]
    rw [sub_add_cancel, map_pow]
    have h1 : modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁)
        (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ m : (ZMod (p ^ (L₁ + L₂)))ˣ) :
          ZMod (p ^ (L₁ + L₂))) =
        (((twoUnit hp hp_odd L₂)⁻¹ ^ m : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) :=
      congrArg Units.val (show unitModProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁)
          ((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ m) = (twoUnit hp hp_odd L₂)⁻¹ ^ m by
        rw [map_pow, map_inv, unitModProj_twoUnit hp hp_odd (Nat.le_add_left L₂ L₁)])
    rw [h1, ← Units.val_pow_eq_pow_val, ← pow_mul]
  have hneg1_val : ((-1 : ZMod (p ^ L₁)).val) = p ^ L₁ - 1 := by
    have h1 : 1 ≤ p ^ L₁ := Nat.one_le_pow L₁ p hp.pos
    have hcast : ((p ^ L₁ - 1 : ℕ) : ZMod (p ^ L₁)) = -1 := by
      rw [Nat.cast_sub h1, ZMod.natCast_self]; simp
    have := congrArg (fun z : ZMod (p ^ L₁) => z.val) hcast
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : p ^ L₁ - 1 < p ^ L₁)] at this
    exact this.symm
  have hpack : x = packSplit p L₁ L₂ (-1) cStar := by
    rw [hx, syrZModVal_mul_pow_eq_val (a := inv2m ^ L₁), hproj_inv]
    unfold packSplit
    rw [hneg1_val]
    have h1 : 1 ≤ p ^ L₁ := Nat.one_le_pow L₁ p hp.pos
    have hc_eq : ((cStar + 1).val : ZMod (p ^ (L₁ + L₂))) * (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ =
        ((cStar.val : ZMod (p ^ (L₁ + L₂))) + 1) * (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ := by
      have hmod : (cStar + 1).val = (cStar.val + 1) % p ^ L₂ := by
        rw [← ZMod.val_natCast (n := p ^ L₂) (cStar.val + 1), Nat.cast_add,
            ZMod.natCast_zmod_val, Nat.cast_one]
      have hz : (p : ZMod (p ^ (L₁ + L₂))) ^ L₂ * (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ = 0 := by
        rw [← pow_add, Nat.add_comm L₂ L₁, ← Nat.cast_pow, ZMod.natCast_self]
      have hcast : ((cStar.val + 1 : ℕ) : ZMod (p ^ (L₁ + L₂))) =
          ((cStar + 1).val : ZMod (p ^ (L₁ + L₂))) +
          (p : ZMod (p ^ (L₁ + L₂))) ^ L₂ *
            (((cStar.val + 1) / p ^ L₂ : ℕ) : ZMod (p ^ (L₁ + L₂))) := by
        rw [hmod]; conv_lhs => rw [(Nat.mod_add_div (cStar.val + 1) (p ^ L₂)).symm]
        push_cast; rfl
      have := congrArg (· * (p : ZMod (p ^ (L₁ + L₂))) ^ L₁) hcast
      rw [add_mul, mul_right_comm _ _ ((p : ZMod (p ^ (L₁ + L₂))) ^ L₁), hz, zero_mul, add_zero] at this
      rw [← this]; push_cast; ring
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    linear_combination hc_eq
  have hmul : (2 : ZMod (p ^ L₂)) ^ (m * L₁) * (cStar + 1) = 1 := by
    dsimp only [cStar, fermatCarryAtom]; rw [sub_add_cancel]
    change (((twoUnit hp hp_odd L₂) ^ (m * L₁) : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) *
      (((twoUnit hp hp_odd L₂)⁻¹ ^ (m * L₁) : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) = 1
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have huniq : ∀ c : ZMod (p ^ L₂), (2 : ZMod (p ^ L₂)) ^ (m * L₁) * (c + 1) = 1 → c = cStar :=
    fun c hc => by
      have hu : IsUnit ((2 : ZMod (p ^ L₂)) ^ (m * L₁)) := ((twoUnit hp hp_odd L₂) ^ (m * L₁)).isUnit
      exact add_right_cancel (hu.mul_left_cancel (hc.trans hmul.symm))
  have hlow_eq : lowSplit p L₁ L₂ x = -1 := by rw [hpack]; exact lowSplit_packSplit _ _
  have hhigh_eq : highSplit p L₁ L₂ x = cStar := by rw [hpack]; exact highSplit_packSplit hp.pos _ _
  exact ⟨hlow_eq, by rw [hlow_eq, hneg1_val], hhigh_eq, hmul, huniq⟩

private lemma double_sum_ge_atom {α β : Type*} [Fintype α] [Fintype β]
    {μ : α → β → ℝ} {P : α → β → Prop} [∀ a b, Decidable (P a b)]
    (hnn : ∀ a b, 0 ≤ μ a b) {a₀ : α} {b₀ : β} (hP : P a₀ b₀) :
    μ a₀ b₀ ≤ ∑ a : α, ∑ b : β, if P a b then μ a b else 0 := by
  have h1 : (if P a₀ b₀ then μ a₀ b₀ else 0) ≤ ∑ b : β, if P a₀ b then μ a₀ b else 0 :=
    Finset.single_le_sum (f := fun b => if P a₀ b then μ a₀ b else 0)
      (fun b _ => by split_ifs <;> [exact hnn a₀ b; exact le_rfl]) (Finset.mem_univ b₀)
  have h2 : (∑ b : β, if P a₀ b then μ a₀ b else 0) ≤
      ∑ a : α, ∑ b : β, if P a b then μ a b else 0 :=
    Finset.single_le_sum (f := fun a => ∑ b : β, if P a b then μ a b else 0)
      (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hnn a b; exact le_rfl])
      (Finset.mem_univ a₀)
  rw [ite_eq_left hP] at h1; exact le_trans h1 h2

/-- Unconditional single-atom mass lower bound at the Fermat-prime Kakutani carry atom `c_*`,
plus unit-survival drop and `E_2(Z | unit)` explosion at `u₀ = -1`. -/
theorem fermat_carry_atom_mass_floor {p m L₁ L₂ : ℕ} [NeZero p]
    (hp : p.Prime) (hm : 1 ≤ m) (hF : p = 2 ^ m + 1) (hL₂ : 1 ≤ L₂)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let hp_odd : p ≠ 2 := by have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
    let cStar := fermatCarryAtom hp hp_odd m L₁ L₂
    let rStar : ZMod (Nat.totient (p ^ L₂)) := (m * L₁ : ℕ)
    let mass : ℝ := (1 - q) ^ L₁ * q ^ (L₁ * (m - 1))
    let w : ℝ := mass / syrZModProb p hp hp_odd q L₁ (-1)
    mass ≤ syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) cStar rStar ∧
    mass ≤ syrZModProb p hp hp_odd q L₁ (-1) ∧
    (0 < q → 0 < w ∧ w ≤ 1 ∧
      w ≤ syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) cStar rStar /
          syrZModProb p hp hp_odd q L₁ (-1)) ∧
    (0 < q →
      (∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        if IsUnit (cStar - c)
        then syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) c r / syrZModProb p hp hp_odd q L₁ (-1)
        else 0) ≤ 1 - w) ∧
    (0 < q → ∀ t : ZMod (p ^ L₂), IsUnit (t - cStar) →
      let μ := fun c r =>
        syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) c r / syrZModProb p hp hp_odd q L₁ (-1)
      let pUnit := ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        if IsUnit (t - c) then μ c r else 0
      let zStar := (twoUnit hp hp_odd L₂) ^ rStar.val * (t - cStar)
      let zMass := ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
        if IsUnit (t - c) ∧ (twoUnit hp hp_odd L₂) ^ r.val * (t - c) = zStar
        then μ c r else 0
      w ≤ zMass / pUnit ∧
      w ^ 2 * (Nat.totient (p ^ L₂) : ℝ) ≤ (Nat.totient (p ^ L₂) : ℝ) * (zMass / pUnit) ^ 2) := by
  intro hp_odd cStar rStar mass w
  have : NeZero (Nat.totient (p ^ L₂)) := ⟨(Nat.totient_pos.mpr (pow_pos hp.pos L₂)).ne'⟩
  let μ : ZMod (p ^ L₂) → ZMod (Nat.totient (p ^ L₂)) → ℝ := fun c r =>
    syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) c r / syrZModProb p hp hp_odd q L₁ (-1)
  have hword_prob : stepWordProb q (fermatConstWord L₁ m) = mass := by
    simp [stepWordProb, fermatConstWord, mul_pow, ← pow_mul, mul_comm, mass]
  have hfk := fermat_kakutani_carry_atom_eq (L₁ := L₁) (L₂ := L₂) hp hm hF
  have hpack_eq := (packSplit_eq_iff hp.pos _ (-1) cStar).mpr ⟨hfk.1, hfk.2.2.1⟩
  have hlow_eq : syrZModVal p L₁ L₁ hp hp_odd (fermatConstWord L₁ m) = -1 := by
    rw [← modProj_syrZModVal hp hp_odd (Nat.le_add_right L₁ L₂)]; exact hfk.1
  have hjoint_ge : mass ≤ syrCarryJointProb p hp hp_odd q L₁ L₂ (-1) cStar rStar := by
    unfold syrCarryJointProb
    have hle := Summable.le_tsum (summable_stepWordProb_ite hq0 hq1 (fun v =>
      syrZModVal p (L₁ + L₂) L₁ hp hp_odd v = packSplit p L₁ L₂ (-1) cStar ∧
        (stepWordSum v : ZMod (Nat.totient (p ^ L₂))) = rStar)) (fermatConstWord L₁ m)
      fun v _ => by split_ifs; exact stepWordProb_nonneg hq0 hq1.le v; exact le_rfl
    rwa [ite_eq_left ⟨hpack_eq, by rw [stepWordSum_fermatConstWord hm]⟩, hword_prob] at hle
  have hprob_ge : mass ≤ syrZModProb p hp hp_odd q L₁ (-1) := by
    unfold syrZModProb
    have hle := Summable.le_tsum (summable_stepWordProb_ite hq0 hq1 (fun v =>
      syrZModVal p L₁ L₁ hp hp_odd v = -1)) (fermatConstWord L₁ m)
      fun v _ => by split_ifs; exact stepWordProb_nonneg hq0 hq1.le v; exact le_rfl
    rwa [ite_eq_left hlow_eq, hword_prob] at hle
  have hprob_pos : 0 < q → 0 < syrZModProb p hp hp_odd q L₁ (-1) := fun hqp =>
    lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr hq1) L₁) (pow_pos hqp _)) hprob_ge
  have hw_b : 0 < q → 0 < w ∧ w ≤ 1 ∧ w ≤ μ cStar rStar := fun hqp =>
    ⟨div_pos (mul_pos (pow_pos (sub_pos.mpr hq1) L₁) (pow_pos hqp _)) (hprob_pos hqp),
     (div_le_one (hprob_pos hqp)).mpr hprob_ge,
     div_le_div_of_nonneg_right hjoint_ge (hprob_pos hqp).le⟩
  have hμ_nn : ∀ c r, 0 ≤ μ c r := fun _ _ =>
    div_nonneg (tsum_nonneg fun v => by split_ifs <;> [exact stepWordProb_nonneg hq0 hq1.le v; exact le_rfl])
      (tsum_nonneg fun v => by split_ifs <;> [exact stepWordProb_nonneg hq0 hq1.le v; exact le_rfl])
  have hμ_sum : 0 < q → ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)), μ c r = 1 :=
    fun hqp => by
      simp_rw [μ, ← Finset.sum_div]
      rw [syrCarryJointProb_marginal_eq hp hp_odd hq0 hq1 (-1), div_self (hprob_pos hqp).ne']
  refine ⟨hjoint_ge, hprob_ge, hw_b, fun hqp => ?_, fun hqp t ht => ?_⟩
  · have hsplit : (∑ c, ∑ r, if IsUnit (cStar - c) then μ c r else 0) +
        (∑ c, ∑ r, if ¬ IsUnit (cStar - c) then μ c r else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hμ_sum hqp]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by by_cases h : IsUnit (cStar - c) <;> simp [h]
    have hnot_u : ¬ IsUnit (cStar - cStar) := by
      have hgt : 1 < p ^ L₂ := Nat.one_lt_pow (by omega : L₂ ≠ 0) hp.one_lt
      have : Nontrivial (ZMod (p ^ L₂)) := ZMod.nontrivial_iff.mpr (by omega)
      rw [sub_self]; exact not_isUnit_zero
    have hge : μ cStar rStar ≤ ∑ c, ∑ r, if ¬ IsUnit (cStar - c) then μ c r else 0 :=
      double_sum_ge_atom (μ := μ) (P := fun c _ => ¬ IsUnit (cStar - c)) hμ_nn hnot_u
    linarith [(hw_b hqp).2.2, hge]
  · intro _ pUnit zStar zMass
    have hw0 := (hw_b hqp).1
    have hz_ge : w ≤ zMass := by
      have hge : μ cStar rStar ≤ zMass :=
        double_sum_ge_atom (μ := μ)
          (P := fun c r => IsUnit (t - c) ∧ (twoUnit hp hp_odd L₂) ^ r.val * (t - c) = zStar)
          hμ_nn ⟨ht, rfl⟩
      exact le_trans (hw_b hqp).2.2 hge
    have hz_le_pu : zMass ≤ pUnit := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun r _ => by
      by_cases h1 : IsUnit (t - c)
      · rw [ite_eq_left h1]; split_ifs <;> [exact le_rfl; exact hμ_nn c r]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]
    have hpu_le1 : pUnit ≤ 1 := by
      rw [← hμ_sum hqp]; exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun r _ => by
        split_ifs <;> [exact le_rfl; exact hμ_nn c r]
    have hrat : w ≤ zMass / pUnit := (le_div_iff₀ (lt_of_lt_of_le hw0 (le_trans hz_ge hz_le_pu))).mpr
      (le_trans (mul_le_of_le_one_right hw0.le hpu_le1) hz_ge)
    have hsq : w ^ 2 ≤ (zMass / pUnit) ^ 2 := by nlinarith
    exact ⟨hrat, by nlinarith [show (0 : ℝ) ≤ (Nat.totient (p ^ L₂) : ℝ) from Nat.cast_nonneg _]⟩

/-! ## 3. Certified Fermat-Prime Carry-Atom Witnesses -/

/-- Exact certified Kakutani carry-atom witnesses from Wave L21:
- `(p = 3, m = 1, L₁ = 5, L₂ = 3)`: `u₀ = 242`, `c_* = 10`,
- `(p = 3, m = 1, L₁ = 6, L₂ = 3)`: `u₀ = 728`, `c_* = 18`,
- `(p = 3, m = 1, L₁ = 5, L₂ = 4)`: `u₀ = 242`, `c_* = 37`,
- `(p = 5, m = 2, L₁ = 3, L₂ = 3)`: `u₀ = 124`, `c_* = 83`. -/
theorem fermat_carry_atom_certified_witnesses :
    (fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 3 = (10 : ZMod (3 ^ 3)) ∧
     (fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 3).val = 10 ∧
     (lowSplit 3 5 3 (syrZModVal 3 (5 + 3) 5 (by decide) (by decide) (fermatConstWord 5 1))).val = 242) ∧
    (fermatCarryAtom (p := 3) (by decide) (by decide) 1 6 3 = (18 : ZMod (3 ^ 3)) ∧
     (fermatCarryAtom (p := 3) (by decide) (by decide) 1 6 3).val = 18 ∧
     (lowSplit 3 6 3 (syrZModVal 3 (6 + 3) 6 (by decide) (by decide) (fermatConstWord 6 1))).val = 728) ∧
    (fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 4 = (37 : ZMod (3 ^ 4)) ∧
     (fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 4).val = 37 ∧
     (lowSplit 3 5 4 (syrZModVal 3 (5 + 4) 5 (by decide) (by decide) (fermatConstWord 5 1))).val = 242) ∧
    (fermatCarryAtom (p := 5) (by decide) (by decide) 2 3 3 = (83 : ZMod (5 ^ 3)) ∧
     (fermatCarryAtom (p := 5) (by decide) (by decide) 2 3 3).val = 83 ∧
     (lowSplit 5 3 3 (syrZModVal 5 (3 + 3) 3 (by decide) (by decide) (fermatConstWord 3 2))).val = 124) := by
  have h1 := fermat_kakutani_carry_atom_eq (p := 3) (m := 1) (L₁ := 5) (L₂ := 3) (by decide) (by decide) (by norm_num)
  have h2 := fermat_kakutani_carry_atom_eq (p := 3) (m := 1) (L₁ := 6) (L₂ := 3) (by decide) (by decide) (by norm_num)
  have h3 := fermat_kakutani_carry_atom_eq (p := 3) (m := 1) (L₁ := 5) (L₂ := 4) (by decide) (by decide) (by norm_num)
  have h4 := fermat_kakutani_carry_atom_eq (p := 5) (m := 2) (L₁ := 3) (L₂ := 3) (by decide) (by decide) (by norm_num)
  have c1 : fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 3 = (10 : ZMod (3 ^ 3)) := (h1.2.2.2.2 10 (by decide)).symm
  have c2 : fermatCarryAtom (p := 3) (by decide) (by decide) 1 6 3 = (18 : ZMod (3 ^ 3)) := (h2.2.2.2.2 18 (by decide)).symm
  have c3 : fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 4 = (37 : ZMod (3 ^ 4)) := (h3.2.2.2.2 37 (by decide)).symm
  have c4 : fermatCarryAtom (p := 5) (by decide) (by decide) 2 3 3 = (83 : ZMod (5 ^ 3)) := (h4.2.2.2.2 83 (by decide)).symm
  exact ⟨⟨c1, by rw [c1]; decide, by rw [h1.2.1]; norm_num⟩, ⟨c2, by rw [c2]; decide, by rw [h2.2.1]; norm_num⟩,
         ⟨c3, by rw [c3]; decide, by rw [h3.2.1]; norm_num⟩, ⟨c4, by rw [c4]; decide, by rw [h4.2.1]; norm_num⟩⟩

/-! ## 4. Principal Declaration (`SB #703`) -/

/-- **Principal Declaration (`SB #703`: `krasikov_carry_split_convolution_and_pigeonhole_ceiling_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating pure-pigeonhole overlap multiplicity, the exact
unit-complement ceiling on `ZMod (p ^ L₂)`, the `SB #677` non-unit contrast, the exact
Syracuse carry-split convolution identity on `ZMod (p ^ (L₁ + L₂))` (and `syracuseNu`),
the universal Fermat-prime Kakutani carry-atom theorem with mass floor, and certified
`(3, 5, 3) → 10`, `(3, 6, 3) → 18`, `(3, 5, 4) → 37`, `(5, 3, 3) → 83` witnesses. -/
theorem krasikov_carry_split_convolution_and_pigeonhole_ceiling_core :
    (∀ {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] (A B : Finset G) (t : G),
      A.card + B.card ≤ overlapCount A B t + Fintype.card G) ∧
    (∀ {p L₂ : ℕ} [NeZero (p ^ L₂)], p.Prime → 1 ≤ L₂ →
      ∀ (C G : Finset (ZMod (p ^ L₂))), G ⊆ unitGroupFinset p L₂ → p ^ L₂ < C.card + G.card →
        p ^ (L₂ - 1) < C.card ∧ (1 : ℚ) / (p : ℚ) < (C.card : ℚ) / (p : ℚ) ^ L₂) ∧
    (∀ {p L₂ : ℕ} [NeZero (p ^ L₂)], p.Prime → ∀ c₀ : ZMod (p ^ L₂),
      p ^ L₂ < ({c₀} : Finset (ZMod (p ^ L₂))).card + (Finset.univ : Finset (ZMod (p ^ L₂))).card ∧
      (1 : ℚ) < (({c₀} : Finset (ZMod (p ^ L₂))).card + (Finset.univ : Finset (ZMod (p ^ L₂))).card) /
        (p : ℚ) ^ L₂) ∧
    (∀ {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2), 1 ≤ L₁ → 1 ≤ L₂ →
      ∀ {q : ℝ}, 0 ≤ q → q < 1 → ∀ (u₀ : ZMod (p ^ L₁)) (t : ZMod (p ^ L₂)),
        0 < syrZModProb p hp hp_odd q L₁ u₀ →
        syrZModDensity p hp hp_odd q (L₁ + L₂) (packSplit p L₁ L₂ u₀ t) =
          ((p : ℝ) / ((p : ℝ) - 1)) * syrZModDensity p hp hp_odd q L₁ u₀ *
            ∑ c : ZMod (p ^ L₂), ∑ r : ZMod (Nat.totient (p ^ L₂)),
              (syrCarryJointProb p hp hp_odd q L₁ L₂ u₀ c r / syrZModProb p hp hp_odd q L₁ u₀) *
                if IsUnit (t - c)
                then syrZModDensity p hp hp_odd q L₂ ((twoUnit hp hp_odd L₂) ^ r.val * (t - c))
                else 0) ∧
    (∀ {p m L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hm : 1 ≤ m) (hF : p = 2 ^ m + 1),
      let hp_odd : p ≠ 2 := by
        have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
      let cStar := fermatCarryAtom hp hp_odd m L₁ L₂
      lowSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m)) = -1 ∧
      highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd (fermatConstWord L₁ m)) = cStar ∧
      (2 : ZMod (p ^ L₂)) ^ (m * L₁) * (cStar + 1) = 1) ∧
    ((fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 3).val = 10 ∧
     (fermatCarryAtom (p := 3) (by decide) (by decide) 1 6 3).val = 18 ∧
     (fermatCarryAtom (p := 3) (by decide) (by decide) 1 5 4).val = 37 ∧
     (fermatCarryAtom (p := 5) (by decide) (by decide) 2 3 3).val = 83) :=
  ⟨fun A B t => pigeonhole_overlap_add_le A B t,
   fun hp hL₂ _ _ hG hcov =>
     ⟨unit_complement_pigeonhole_forces_gt hp hL₂ hG hcov,
      unit_complement_pigeonhole_density_gt hp hL₂ hG hcov⟩,
   fun hp c₀ => let h := sb677_univ_singleton_pigeonhole hp c₀; ⟨h.2.2.1, h.2.2.2.2.2⟩,
   fun {_ _ _} _ hp ho hL₁ hL₂ {_} hq0 hq1 u₀ t hpos =>
     syrZModDensity_carry_split_conv hp ho hL₁ hL₂ hq0 hq1 u₀ t hpos,
   fun hp hm hF => let h := fermat_kakutani_carry_atom_eq hp hm hF; ⟨h.1, h.2.2.1, h.2.2.2.1⟩,
   let h := fermat_carry_atom_certified_witnesses; ⟨h.1.2.1, h.2.1.2.1, h.2.2.1.2.1, h.2.2.2.2.1⟩⟩

end

end CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore

-- APAF Bioinformatics | KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore.lean | Approved | 2026-12-27
