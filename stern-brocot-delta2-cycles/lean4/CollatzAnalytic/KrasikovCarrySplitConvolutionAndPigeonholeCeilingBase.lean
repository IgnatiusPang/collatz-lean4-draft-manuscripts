/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceBase
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

/-!
# Carry-Split Convolution & Pure-Pigeonhole Ceiling (`SB #703` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib plus
`SB #694` Base and `SB #702` Base/Measure, giving a tiny transitive cone with zero legacy
`#613`/`#614`/`#689` hub imports and zero private helper clones):

1. **Part A (Pure-pigeonhole overlap multiplicity & unit-complement ceiling):**
   - Exact overlap lower bound `#(A.filter (fun a => t - a ∈ B)) ≥ #A + #B - |G|` on any
     finite abelian group `G`, excess corollary, and `|A| + |B| > |G| → A + B = univ`.
   - Unit-complement ceiling on `ZMod (p ^ L₂)` (reusing `SB #694` `unitGroupFinset` and
     `card_unitGroupFinset`), forcing `|C| > p ^ (L₂ - 1)` (density `> 1 / p`).
   - Exact `SB #677` contrast (`G = univ`, `|C| = 1`, density `1 + 1 / p ^ L₂ > 1`).
2. **Part B definitions (Syracuse `ZMod (p ^ M)` word evaluation, canonical digit split,
   and exact bridge to `SB #702` `syracuseNu`).**
-/

namespace CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

/-! ## 1. Part A: Pure-Pigeonhole Overlap Multiplicity & Unit-Complement Ceiling -/

/-- Exact additive overlap count `|{a ∈ A : t - a ∈ B}|` in a finite abelian group `G`. -/
def overlapCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (t : G) : ℕ :=
  (A.filter fun a => t - a ∈ B).card

/-- Bijection between `overlapCount A B t` and `|{(a, b) ∈ A × B : a + b = t}|`. -/
lemma overlapCount_eq_pair_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (t : G) :
    overlapCount A B t = ((A ×ˢ B).filter fun ab => ab.1 + ab.2 = t).card := by
  unfold overlapCount
  exact Finset.card_bij (fun a _ => (a, t - a))
    (fun a ha => by
      simp only [Finset.mem_filter] at ha
      simp only [Finset.mem_filter, Finset.mem_product, ha.1, ha.2, add_sub_cancel, and_self])
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun ⟨a, b⟩ hab => by
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      exact ⟨a, Finset.mem_filter.mpr ⟨hab.1.1, by rw [← eq_sub_of_add_eq' hab.2]; exact hab.1.2⟩,
        Prod.ext rfl (eq_sub_of_add_eq' hab.2).symm⟩)

/-- Subtraction-free pigeonhole overlap bound on any finite abelian group `G`. -/
theorem pigeonhole_overlap_add_le {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (t : G) :
    A.card + B.card ≤ overlapCount A B t + Fintype.card G := by
  let B' : Finset G := B.image fun b => t - b
  have hB'_card : B'.card = B.card :=
    Finset.card_image_of_injective B fun _ _ h => by simpa using congrArg (t - ·) h
  have hinter : A ∩ B' = A.filter fun a => t - a ∈ B := by
    ext a; simp only [B', Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨ha, b, hb, hba⟩ => ⟨ha, by rw [← hba, sub_sub_cancel]; exact hb⟩,
      fun ⟨ha, hta⟩ => ⟨ha, t - a, hta, sub_sub_cancel t a⟩⟩
  have hcard_iu := Finset.card_union_add_card_inter A B'
  have hunion_le : (A ∪ B').card ≤ Fintype.card G := Finset.card_le_univ _
  rw [hB'_card, hinter] at hcard_iu; unfold overlapCount; omega

/-- Signed-integer pigeonhole overlap bound: `#A + #B - |G| ≤ overlapCount A B t`. -/
theorem pigeonhole_overlap_int_ge {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (t : G) :
    (A.card : ℤ) + (B.card : ℤ) - (Fintype.card G : ℤ) ≤ (overlapCount A B t : ℤ) := by
  have h := pigeonhole_overlap_add_le A B t; omega

/-- Full-covering corollary: `|G| < |A| + |B|` implies `A + B = univ` with positive overlap. -/
theorem pigeonhole_sumset_eq_univ {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (h : Fintype.card G < A.card + B.card) :
    (∀ t : G, 1 ≤ overlapCount A B t) ∧ (A ×ˢ B).image (fun ab => ab.1 + ab.2) = Finset.univ := by
  have hpos : ∀ t : G, 1 ≤ overlapCount A B t := fun t => by
    have := pigeonhole_overlap_add_le A B t; omega
  refine ⟨hpos, ?_⟩; ext t
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hpos t))
  simp only [Finset.mem_filter] at ha
  exact ⟨(a, t - a), ⟨ha.1, ha.2⟩, add_sub_cancel a t⟩

/-- Strict-excess overlap bound: `(1 + δ) |G| ≤ |A| + |B|` implies `δ |G| ≤ overlapCount A B t`. -/
theorem pigeonhole_overlap_excess_real {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) {δ : ℝ} (h : (1 + δ) * (Fintype.card G : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ))
    (t : G) : δ * (Fintype.card G : ℝ) ≤ (overlapCount A B t : ℝ) := by
  have hp : (A.card : ℝ) + (B.card : ℝ) ≤ (overlapCount A B t : ℝ) + (Fintype.card G : ℝ) := by
    exact_mod_cast pigeonhole_overlap_add_le A B t
  linarith

/-- Exact unit-complement ceiling on `ZMod (p ^ L₂)` (reusing `SB #694` `unitGroupFinset`). -/
theorem unit_complement_card_le {p L₂ : ℕ} [NeZero (p ^ L₂)] (hp : p.Prime) (hL₂ : 1 ≤ L₂)
    {G : Finset (ZMod (p ^ L₂))} (hG : G ⊆ unitGroupFinset p L₂) :
    G.card ≤ (p - 1) * p ^ (L₂ - 1) := by
  calc G.card ≤ (unitGroupFinset p L₂).card := Finset.card_le_card hG
    _ = p ^ (L₂ - 1) * (p - 1) := card_unitGroupFinset hp hL₂
    _ = (p - 1) * p ^ (L₂ - 1) := mul_comm _ _

/-- Pure-pigeonhole full covering with `G ⊆ U_{L₂}` strictly forces `p ^ (L₂ - 1) < |C|`. -/
theorem unit_complement_pigeonhole_forces_gt {p L₂ : ℕ} [NeZero (p ^ L₂)]
    (hp : p.Prime) (hL₂ : 1 ≤ L₂) {C G : Finset (ZMod (p ^ L₂))}
    (hG : G ⊆ unitGroupFinset p L₂) (hcov : p ^ L₂ < C.card + G.card) :
    p ^ (L₂ - 1) < C.card := by
  have hGc := unit_complement_card_le hp hL₂ hG
  have hsplit : p ^ L₂ = p ^ (L₂ - 1) + (p - 1) * p ^ (L₂ - 1) := by
    conv_lhs => rw [show L₂ = (L₂ - 1) + 1 by omega, pow_succ]
    zify [hp.one_le]; ring
  omega

/-- Density form of the unit-complement ceiling: `1 / p < |C| / p ^ L₂`. -/
theorem unit_complement_pigeonhole_density_gt {p L₂ : ℕ} [NeZero (p ^ L₂)]
    (hp : p.Prime) (hL₂ : 1 ≤ L₂) {C G : Finset (ZMod (p ^ L₂))}
    (hG : G ⊆ unitGroupFinset p L₂) (hcov : p ^ L₂ < C.card + G.card) :
    (1 : ℚ) / (p : ℚ) < (C.card : ℚ) / (p : ℚ) ^ L₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hgtq : (p : ℚ) ^ (L₂ - 1) < (C.card : ℚ) := by
    exact_mod_cast unit_complement_pigeonhole_forces_gt hp hL₂ hG hcov
  rw [pow_split_pred_rat hL₂, div_lt_div_iff₀ hp_pos (mul_pos (pow_pos hp_pos _) hp_pos)]
  nlinarith

/-- Scaled `O(1)` cancellation bound under strict excess `(1 + δ) p^{L₂} ≤ |C| + |G|`. -/
theorem pigeonhole_density_factor_bound {p L₂ : ℕ} [NeZero (p ^ L₂)] (hp : p.Prime)
    {C G : Finset (ZMod (p ^ L₂))} {δ c₀ τ : ℝ} (hc₀ : 0 ≤ c₀) (hτ : 0 ≤ τ)
    (hexcess : (1 + δ) * (p ^ L₂ : ℝ) ≤ (C.card : ℝ) + (G.card : ℝ)) (t : ZMod (p ^ L₂)) :
    ((p : ℝ) / ((p : ℝ) - 1)) * δ * τ * c₀ ≤
      ((p : ℝ) / ((p : ℝ) - 1)) *
        ∑ c ∈ C, if t - c ∈ G then (c₀ / (p ^ L₂ : ℝ)) * τ else 0 := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hfac_nn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) hp1.le
  have hpd_pos : (0 : ℝ) < (p ^ L₂ : ℝ) := by exact_mod_cast pow_pos hp.pos L₂
  have hov : δ * (p ^ L₂ : ℝ) ≤ (overlapCount C G t : ℝ) := by
    have hcard : (Fintype.card (ZMod (p ^ L₂)) : ℝ) = (p ^ L₂ : ℝ) := by rw [ZMod.card]; push_cast; rfl
    have h := pigeonhole_overlap_excess_real C G (δ := δ) (by rw [hcard]; exact hexcess) t
    rwa [hcard] at h
  have hsum : ∑ c ∈ C, (if t - c ∈ G then (c₀ / (p ^ L₂ : ℝ)) * τ else 0) =
      (overlapCount C G t : ℝ) * ((c₀ / (p ^ L₂ : ℝ)) * τ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]; rfl
  rw [hsum]
  have hstep : δ * τ * c₀ ≤ (overlapCount C G t : ℝ) * ((c₀ / (p ^ L₂ : ℝ)) * τ) := by
    calc δ * τ * c₀ = (δ * (p ^ L₂ : ℝ)) * ((c₀ / (p ^ L₂ : ℝ)) * τ) := by field_simp [hpd_pos.ne']
      _ ≤ (overlapCount C G t : ℝ) * ((c₀ / (p ^ L₂ : ℝ)) * τ) :=
          mul_le_mul_of_nonneg_right hov (mul_nonneg (div_nonneg hc₀ hpd_pos.le) hτ)
  calc ((p : ℝ) / ((p : ℝ) - 1)) * δ * τ * c₀
      = ((p : ℝ) / ((p : ℝ) - 1)) * (δ * τ * c₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep hfac_nn

/-- Exact `SB #677` contrast: with `G = univ`, a singleton `C = {c₀}` gives ratio `1 + 1 / p^L₂ > 1`. -/
theorem sb677_univ_singleton_pigeonhole {p L₂ : ℕ} [NeZero (p ^ L₂)] (hp : p.Prime)
    (c₀ : ZMod (p ^ L₂)) :
    let C : Finset (ZMod (p ^ L₂)) := {c₀}; let G : Finset (ZMod (p ^ L₂)) := Finset.univ
    C.card = 1 ∧ G.card = p ^ L₂ ∧ p ^ L₂ < C.card + G.card ∧
    (∀ t : ZMod (p ^ L₂), overlapCount C G t = 1) ∧
    ((C.card : ℚ) + (G.card : ℚ)) / (p : ℚ) ^ L₂ = 1 + 1 / (p : ℚ) ^ L₂ ∧
    (1 : ℚ) < ((C.card : ℚ) + (G.card : ℚ)) / (p : ℚ) ^ L₂ := by
  intro C G
  have hCc : C.card = 1 := Finset.card_singleton c₀
  have hGc : G.card = p ^ L₂ := by simp [G, ZMod.card]
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ L₂ := by exact_mod_cast pow_pos hp.pos L₂
  have hrat : ((C.card : ℚ) + (G.card : ℚ)) / (p : ℚ) ^ L₂ = 1 + 1 / (p : ℚ) ^ L₂ := by
    rw [hCc, hGc]; push_cast; field_simp [hp_pos.ne']; ring
  exact ⟨hCc, hGc, by omega, fun t => by simp [overlapCount, C, G], hrat,
    by rw [hrat]; linarith [div_pos one_pos hp_pos]⟩

/-- Certified `SB #677` ratios and `L₂ = 2` unit-complement ceilings. -/
theorem unit_complement_and_sb677_witnesses :
    (haveI : NeZero (3 ^ 2) := ⟨by decide⟩; haveI : NeZero (5 ^ 2) := ⟨by decide⟩
     (unitGroupFinset 3 2).card = 6 ∧
     (∀ C G : Finset (ZMod (3 ^ 2)), G ⊆ unitGroupFinset 3 2 → 9 < C.card + G.card → 4 ≤ C.card) ∧
     (unitGroupFinset 5 2).card = 20 ∧
     (∀ C G : Finset (ZMod (5 ^ 2)), G ⊆ unitGroupFinset 5 2 → 25 < C.card + G.card → 6 ≤ C.card)) ∧
    ((1 + (1 : ℚ) / 3 ^ 1 = 4 / 3) ∧ (1 + (1 : ℚ) / 3 ^ 2 = 10 / 9) ∧
     (1 + (1 : ℚ) / 3 ^ 3 = 28 / 27) ∧ (1 + (1 : ℚ) / 5 ^ 1 = 6 / 5) ∧
     (1 + (1 : ℚ) / 5 ^ 2 = 26 / 25)) := by
  have : NeZero (3 ^ 2) := ⟨by decide⟩; have : NeZero (5 ^ 2) := ⟨by decide⟩
  refine ⟨⟨by rw [card_unitGroupFinset (by decide) (by decide)]; norm_num,
    fun C G hG hc => by
      have h := unit_complement_pigeonhole_forces_gt (p := 3) (L₂ := 2) (by decide) (by decide) hG hc
      norm_num at h; omega,
    by rw [card_unitGroupFinset (by decide) (by decide)]; norm_num,
    fun C G hG hc => by
      have h := unit_complement_pigeonhole_forces_gt (p := 5) (L₂ := 2) (by decide) (by decide) hG hc
      norm_num at h; omega⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 2. Part B Definitions: Syracuse `ZMod (p ^ M)` Word Map & Canonical Digit Split -/

/-- Total halving-step count `S(v) = ∑_j (v_j + 1)` of a step word `v : Fin k → ℕ`. -/
def stepWordSum {k : ℕ} (v : Fin k → ℕ) : ℕ := ∑ j : Fin k, (v j + 1)

/-- Cumulative halving-step prefix sum `∑_{i ≤ j} (v_i + 1)`. -/
def stepPrefSum {k : ℕ} (v : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i : Fin k, if i ≤ j then v i + 1 else 0

/-- Geometric i.i.d. probability weight `∏_j (1 - q) q^{v_j}` of a step word `v : Fin k → ℕ`. -/
def stepWordProb (q : ℝ) {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  ∏ j : Fin k, (1 - q) * q ^ (v j)

/-- Equivalence splitting `Fin (L₁ + L₂) → ℕ` into prefix and suffix step words. -/
def finWordSplit (L₁ L₂ : ℕ) : (Fin (L₁ + L₂) → ℕ) ≃ (Fin L₁ → ℕ) × (Fin L₂ → ℕ) where
  toFun v := (fun i => v (Fin.castAdd L₂ i), fun j => v (Fin.natAdd L₁ j))
  invFun pr := Fin.append pr.1 pr.2
  left_inv v := funext fun k => Fin.addCases
    (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) k
  right_inv _ := Prod.ext (funext fun _ => by simp [Fin.append_left])
    (funext fun _ => by simp [Fin.append_right])

lemma stepWordProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ} (v : Fin k → ℕ) :
    0 ≤ stepWordProb q v :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr hq1) (pow_nonneg hq0 _)

lemma stepWordProb_append (q : ℝ) {L₁ L₂ : ℕ} (v₁ : Fin L₁ → ℕ) (v₂ : Fin L₂ → ℕ) :
    stepWordProb q (Fin.append v₁ v₂) = stepWordProb q v₁ * stepWordProb q v₂ := by
  unfold stepWordProb; rw [Fin.prod_univ_add]; congr 1
  · exact Finset.prod_congr rfl fun _ _ => by simp [Fin.append_left]
  · exact Finset.prod_congr rfl fun _ _ => by simp [Fin.append_right]

lemma stepWordProb_cons (q : ℝ) {k : ℕ} (a : ℕ) (v : Fin k → ℕ) :
    stepWordProb q (Fin.cons a v) = ((1 - q) * q ^ a) * stepWordProb q v := by
  unfold stepWordProb; rw [Fin.prod_univ_succ]; simp

lemma hasSum_stepWordProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ k : ℕ, HasSum (stepWordProb q (k := k)) 1
  | 0 => by
      have hfn : stepWordProb q (k := 0) = fun v => if v = Fin.elim0 then (1 : ℝ) else 0 :=
        funext fun v => by simp [stepWordProb, Subsingleton.elim v Fin.elim0]
      rw [hfn]; exact hasSum_ite_eq Fin.elim0 1
  | k + 1 => by
      have ih := hasSum_stepWordProb hq0 hq1 k
      have hg : HasSum (fun a : ℕ => (1 - q) * q ^ a) 1 := by
        have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
        rwa [mul_inv_cancel₀ (sub_pos.mpr hq1).ne'] at h
      have hsn := Summable.mul_of_nonneg hg.summable ih.summable
        (fun a => mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 a))
        (stepWordProb_nonneg hq0 hq1.le)
      have hmul : HasSum (fun pr : ℕ × (Fin k → ℕ) =>
          ((1 - q) * q ^ pr.1) * stepWordProb q pr.2) 1 := by
        have ht : (∑' pr : ℕ × (Fin k → ℕ), ((1 - q) * q ^ pr.1) * stepWordProb q pr.2) = 1 := by
          rw [← Summable.tsum_mul_tsum hg.summable ih.summable hsn, hg.tsum_eq, ih.tsum_eq, mul_one]
        have h := hsn.hasSum
        rwa [ht] at h
      have hcomp := (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).symm.hasSum_iff.mpr hmul
      rwa [show ((fun pr : ℕ × (Fin k → ℕ) => ((1 - q) * q ^ pr.1) * stepWordProb q pr.2) ∘
          (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).symm) = stepWordProb q from
        funext fun v => by
          have := stepWordProb_cons q (v 0) (Fin.tail v)
          simpa [Fin.consEquiv, Fin.cons_self_tail] using this.symm] at hcomp

lemma summable_stepWordProb_ite {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ}
    (P : (Fin k → ℕ) → Prop) [DecidablePred P] :
    Summable (fun v : Fin k → ℕ => if P v then stepWordProb q v else 0) :=
  Summable.of_nonneg_of_le
    (fun v => by split_ifs <;> [exact stepWordProb_nonneg hq0 hq1.le v; exact le_rfl])
    (fun v => by split_ifs <;> [exact le_rfl; exact stepWordProb_nonneg hq0 hq1.le v])
    (hasSum_stepWordProb hq0 hq1 k).summable

/-- Exact Syracuse word evaluation in `ZMod (p ^ M)`:
`∑_{j < k} p^j * 2^{-∑_{i ≤ j} (v_i + 1)} (mod p^M)`. -/
def syrZModVal (p M k : ℕ) [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (v : Fin k → ℕ) : ZMod (p ^ M) :=
  ∑ j : Fin k, (p : ZMod (p ^ M)) ^ j.val *
    (((twoUnit hp hp_odd M)⁻¹ ^ (stepPrefSum v j) : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))

/-- Low `L₁` digits `x mod p^{L₁}` in `ZMod (p ^ L₁)` (via `SB #694` `modProj`). -/
def lowSplit (p L₁ L₂ : ℕ) (x : ZMod (p ^ (L₁ + L₂))) : ZMod (p ^ L₁) :=
  modProj p (L₁ + L₂) L₁ (Nat.le_add_right L₁ L₂) x

/-- High `L₂` carry digits `⌊x.val / p^{L₁}⌋` in `ZMod (p ^ L₂)`. -/
def highSplit (p L₁ L₂ : ℕ) [NeZero (p ^ (L₁ + L₂))] (x : ZMod (p ^ (L₁ + L₂))) : ZMod (p ^ L₂) :=
  ((x.val / p ^ L₁ : ℕ) : ZMod (p ^ L₂))

/-- Canonical digit packing `u₀.val + p^{L₁} * c.val` in `ZMod (p ^ (L₁ + L₂))`. -/
def packSplit (p L₁ L₂ : ℕ) [NeZero (p ^ L₁)] [NeZero (p ^ L₂)]
    (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂)) : ZMod (p ^ (L₁ + L₂)) :=
  (u₀.val : ZMod (p ^ (L₁ + L₂))) +
    (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (c.val : ZMod (p ^ (L₁ + L₂)))

/-- Exact Syracuse probability mass `P(X_k = x)` in `ZMod (p ^ k)`. -/
def syrZModProb (p : ℕ) [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (q : ℝ) (k : ℕ) (x : ZMod (p ^ k)) : ℝ :=
  ∑' v : Fin k → ℕ, if syrZModVal p k k hp hp_odd v = x then stepWordProb q v else 0

/-- Exact Syracuse Haar-normalised density `H_k(x) = φ(p^k) P(X_k = x)`. -/
def syrZModDensity (p : ℕ) [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (q : ℝ) (k : ℕ) (x : ZMod (p ^ k)) : ℝ :=
  (Nat.totient (p ^ k) : ℝ) * syrZModProb p hp hp_odd q k x

/-- Exact joint residue-carry-rotation probability
`P(X_{L₁}^{(L₁+L₂)} = u₀ + p^{L₁} c, S_{L₁} ≡ r mod φ(p^{L₂}))`. -/
def syrCarryJointProb (p : ℕ) [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (q : ℝ) (L₁ L₂ : ℕ) (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂))
    (r : ZMod (Nat.totient (p ^ L₂))) : ℝ :=
  ∑' v : Fin L₁ → ℕ,
    if syrZModVal p (L₁ + L₂) L₁ hp hp_odd v = packSplit p L₁ L₂ u₀ c ∧
        (stepWordSum v : ZMod (Nat.totient (p ^ L₂))) = r
    then stepWordProb q v else 0

lemma packSplit_val_eq {p L₁ L₂ : ℕ} [NeZero (p ^ L₁)] [NeZero (p ^ L₂)] [NeZero (p ^ (L₁ + L₂))]
    (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂)) :
    (packSplit p L₁ L₂ u₀ c).val = u₀.val + p ^ L₁ * c.val := by
  have hlt : u₀.val + p ^ L₁ * c.val < p ^ (L₁ + L₂) := by
    calc u₀.val + p ^ L₁ * c.val < p ^ L₁ * (c.val + 1) := by linarith [u₀.val_lt]
      _ ≤ p ^ L₁ * p ^ L₂ := Nat.mul_le_mul_left _ c.val_lt
      _ = p ^ (L₁ + L₂) := (pow_add p L₁ L₂).symm
  unfold packSplit
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma lowSplit_packSplit {p L₁ L₂ : ℕ} [NeZero (p ^ L₁)] [NeZero (p ^ L₂)] [NeZero (p ^ (L₁ + L₂))]
    (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂)) : lowSplit p L₁ L₂ (packSplit p L₁ L₂ u₀ c) = u₀ := by
  unfold lowSplit packSplit
  rw [map_add, map_natCast, map_mul, map_pow, map_natCast, map_natCast,
      show (p : ZMod (p ^ L₁)) ^ L₁ = 0 by rw [← Nat.cast_pow, ZMod.natCast_self],
      zero_mul, add_zero, ZMod.natCast_zmod_val]

lemma highSplit_packSplit {p L₁ L₂ : ℕ} [NeZero (p ^ L₁)] [NeZero (p ^ L₂)] [NeZero (p ^ (L₁ + L₂))]
    (hp : 0 < p) (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂)) :
    highSplit p L₁ L₂ (packSplit p L₁ L₂ u₀ c) = c := by
  unfold highSplit
  rw [packSplit_val_eq u₀ c, Nat.add_mul_div_left _ _ (pow_pos hp L₁),
      Nat.div_eq_of_lt u₀.val_lt, zero_add, ZMod.natCast_zmod_val]

lemma packSplit_lowSplit_highSplit {p L₁ L₂ : ℕ} [NeZero (p ^ L₁)] [NeZero (p ^ L₂)]
    [NeZero (p ^ (L₁ + L₂))] (x : ZMod (p ^ (L₁ + L₂))) :
    packSplit p L₁ L₂ (lowSplit p L₁ L₂ x) (highSplit p L₁ L₂ x) = x := by
  apply ZMod.val_injective
  have hlow : (lowSplit p L₁ L₂ x).val = x.val % p ^ L₁ := by
    change (ZMod.cast x : ZMod (p ^ L₁)).val = _; rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have hhigh : (highSplit p L₁ L₂ x).val = x.val / p ^ L₁ := by
    unfold highSplit; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact (Nat.div_lt_iff_lt_mul (NeZero.pos (p ^ L₁))).mpr
      (by rw [← pow_add, Nat.add_comm L₂ L₁]; exact x.val_lt)
  rw [packSplit_val_eq, hlow, hhigh, Nat.mod_add_div]

lemma packSplit_eq_iff {p L₁ L₂ : ℕ} [NeZero (p ^ L₁)] [NeZero (p ^ L₂)] [NeZero (p ^ (L₁ + L₂))]
    (hp : 0 < p) (x : ZMod (p ^ (L₁ + L₂))) (u₀ : ZMod (p ^ L₁)) (c : ZMod (p ^ L₂)) :
    x = packSplit p L₁ L₂ u₀ c ↔ lowSplit p L₁ L₂ x = u₀ ∧ highSplit p L₁ L₂ x = c :=
  ⟨fun h => by rw [h]; exact ⟨lowSplit_packSplit u₀ c, highSplit_packSplit hp u₀ c⟩,
   fun ⟨h1, h2⟩ => by rw [← packSplit_lowSplit_highSplit x, h1, h2]⟩

lemma syrZModVal_mul_pow_eq_val {p L₁ L₂ : ℕ} [NeZero p] (a : ZMod (p ^ (L₁ + L₂))) :
    (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * a =
      (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ *
        ((modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁) a).val : ZMod (p ^ (L₁ + L₂))) := by
  have hval : (modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁) a).val = a.val % p ^ L₂ := by
    change (ZMod.cast a : ZMod (p ^ L₂)).val = _; rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have hz : (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (p : ZMod (p ^ (L₁ + L₂))) ^ L₂ = 0 := by
    rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
  conv_lhs => rw [← ZMod.natCast_zmod_val a, (Nat.mod_add_div a.val (p ^ L₂)).symm]
  rw [hval]; push_cast; rw [mul_add, ← mul_assoc, hz, zero_mul, add_zero]

lemma modProj_syrZModVal {p M N k : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hMN : M ≤ N) (v : Fin k → ℕ) :
    modProj p N M hMN (syrZModVal p N k hp hp_odd v) = syrZModVal p M k hp hp_odd v := by
  unfold syrZModVal; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_natCast]; congr 1
  exact congrArg Units.val (show unitModProj p N M hMN
      ((twoUnit hp hp_odd N)⁻¹ ^ stepPrefSum v j) = (twoUnit hp hp_odd M)⁻¹ ^ stepPrefSum v j by
    rw [map_pow, map_inv, unitModProj_twoUnit hp hp_odd hMN])

lemma syrZModVal_isUnit {p M k : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (v : Fin k → ℕ) :
    IsUnit (syrZModVal p M k hp hp_odd v) := by
  refine (isUnit_zmod_pow_iff_modProj hp le_rfl hM _).mpr ?_
  rw [modProj_syrZModVal hp hp_odd hM v]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold syrZModVal; rw [Fin.sum_univ_succ]
  have htail : ∑ j : Fin k', (p : ZMod (p ^ 1)) ^ j.succ.val *
      (((twoUnit hp hp_odd 1)⁻¹ ^ stepPrefSum v j.succ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp [pow_succ, show (p : ZMod (p ^ 1)) = 0 by rw [pow_one, ZMod.natCast_self]]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul]; exact Units.isUnit _

private lemma stepPrefSum_append_left {L₁ L₂ : ℕ} (v₁ : Fin L₁ → ℕ) (v₂ : Fin L₂ → ℕ) (i : Fin L₁) :
    stepPrefSum (Fin.append v₁ v₂) (Fin.castAdd L₂ i) = stepPrefSum v₁ i := by
  unfold stepPrefSum; rw [Fin.sum_univ_add]
  have h2 : ∑ j : Fin L₂, (if Fin.natAdd L₁ j ≤ Fin.castAdd L₂ i
      then Fin.append v₁ v₂ (Fin.natAdd L₁ j) + 1 else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (by
      simp only [Fin.le_iff_val_le_val, Fin.val_natAdd, Fin.val_castAdd]; omega)
  rw [h2, add_zero]; exact Finset.sum_congr rfl fun k _ => by
    simp only [Fin.append_left, Fin.le_iff_val_le_val, Fin.val_castAdd]

private lemma stepPrefSum_append_right {L₁ L₂ : ℕ} (v₁ : Fin L₁ → ℕ) (v₂ : Fin L₂ → ℕ) (j : Fin L₂) :
    stepPrefSum (Fin.append v₁ v₂) (Fin.natAdd L₁ j) = stepWordSum v₁ + stepPrefSum v₂ j := by
  unfold stepPrefSum stepWordSum; rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun k _ => by
      have hk : (Fin.castAdd L₂ k).val ≤ (Fin.natAdd L₁ j).val := by
        simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
      simp only [Fin.le_iff_val_le_val, hk, ↓reduceIte, Fin.append_left]
  · exact Finset.sum_congr rfl fun k _ => by
      simp only [Fin.append_right, Fin.le_iff_val_le_val, Fin.val_natAdd, add_le_add_iff_left]

lemma twoUnit_pow_mod_totient {p L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (s : ℕ) :
    (twoUnit hp hp_odd L₂) ^ s = (twoUnit hp hp_odd L₂) ^ (s % Nat.totient (p ^ L₂)) := by
  have hord : (twoUnit hp hp_odd L₂) ^ Nat.totient (p ^ L₂) = 1 := by
    rw [← ZMod.card_units_eq_totient]; exact pow_card_eq_one
  conv_lhs => rw [← Nat.div_add_mod s (Nat.totient (p ^ L₂))]
  rw [pow_add, pow_mul, hord, one_pow, one_mul]

/-- Exact carry-split algebraic identity in `ZMod (p ^ (L₁ + L₂))`:
`X_{L₁+L₂}(v₁ ++ v₂) = X_{L₁}(v₁) + p^{L₁} * (2^{-S(v₁)} * X_{L₂}(v₂) mod p^{L₂})`. -/
theorem syrZModVal_append_eq {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (v₁ : Fin L₁ → ℕ) (v₂ : Fin L₂ → ℕ) :
    let u₁ := lowSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁)
    let c₁ := highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁)
    let r := (stepWordSum v₁ : ZMod (Nat.totient (p ^ L₂)))
    let shifted := ((twoUnit hp hp_odd L₂)⁻¹ ^ r.val * syrZModVal p L₂ L₂ hp hp_odd v₂)
    syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd (Fin.append v₁ v₂) =
      packSplit p L₁ L₂ u₁ (c₁ + shifted) := by
  intro u₁ c₁ r shifted
  let S₁ := stepWordSum v₁
  have hshift_eq : shifted = (twoUnit hp hp_odd L₂)⁻¹ ^ S₁ * syrZModVal p L₂ L₂ hp hp_odd v₂ := by
    dsimp only [shifted, r]
    rw [ZMod.val_natCast, ← Units.val_pow_eq_pow_val, inv_pow,
        ← twoUnit_pow_mod_totient hp hp_odd S₁, ← inv_pow, Units.val_pow_eq_pow_val]
  have htail_proj :
      modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁)
        (∑ j : Fin L₂, (p : ZMod (p ^ (L₁ + L₂))) ^ j.val *
          (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ (S₁ + stepPrefSum v₂ j) :
            (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂)))) = shifted := by
    rw [hshift_eq, map_sum, show syrZModVal p L₂ L₂ hp hp_odd v₂ =
        ∑ j : Fin L₂, (p : ZMod (p ^ L₂)) ^ j.val *
          (((twoUnit hp hp_odd L₂)⁻¹ ^ stepPrefSum v₂ j : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) from rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_natCast]
    have hu : modProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁)
        (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ (S₁ + stepPrefSum v₂ j) :
          (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) =
        (((twoUnit hp hp_odd L₂)⁻¹ ^ (S₁ + stepPrefSum v₂ j) : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) :=
      congrArg Units.val (show unitModProj p (L₁ + L₂) L₂ (Nat.le_add_left L₂ L₁)
          ((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ (S₁ + stepPrefSum v₂ j)) =
          (twoUnit hp hp_odd L₂)⁻¹ ^ (S₁ + stepPrefSum v₂ j) by
        rw [map_pow, map_inv, unitModProj_twoUnit hp hp_odd (Nat.le_add_left L₂ L₁)])
    rw [hu, pow_add, Units.val_mul, Units.val_pow_eq_pow_val]; ring
  have hval_split : syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd (Fin.append v₁ v₂) =
      syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ +
      (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (shifted.val : ZMod (p ^ (L₁ + L₂))) := by
    unfold syrZModVal; rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [stepPrefSum_append_left]
    · have hfac : ∑ j : Fin L₂, (p : ZMod (p ^ (L₁ + L₂))) ^ (Fin.natAdd L₁ j).val *
          (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ stepPrefSum (Fin.append v₁ v₂) (Fin.natAdd L₁ j) :
            (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) =
          (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ *
          ∑ j : Fin L₂, (p : ZMod (p ^ (L₁ + L₂))) ^ j.val *
            (((twoUnit hp hp_odd (L₁ + L₂))⁻¹ ^ (S₁ + stepPrefSum v₂ j) :
              (ZMod (p ^ (L₁ + L₂)))ˣ) : ZMod (p ^ (L₁ + L₂))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_natAdd, pow_add, stepPrefSum_append_right, S₁]; ring
      rw [hfac, syrZModVal_mul_pow_eq_val, htail_proj]
  rw [hval_split, show syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁ = packSplit p L₁ L₂ u₁ c₁ from
    (packSplit_lowSplit_highSplit _).symm]
  unfold packSplit
  have hz : (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (p : ZMod (p ^ (L₁ + L₂))) ^ L₂ = 0 := by
    rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
  have hc_add : (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * ((c₁ + shifted).val : ZMod (p ^ (L₁ + L₂))) =
      (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (c₁.val : ZMod (p ^ (L₁ + L₂))) +
      (p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * (shifted.val : ZMod (p ^ (L₁ + L₂))) := by
    have hmod : (c₁ + shifted).val = (c₁.val + shifted.val) % p ^ L₂ := by
      rw [← ZMod.val_natCast (n := p ^ L₂) (c₁.val + shifted.val), Nat.cast_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hdiv := (Nat.mod_add_div (c₁.val + shifted.val) (p ^ L₂)).symm
    have hcast : ((c₁.val + shifted.val : ℕ) : ZMod (p ^ (L₁ + L₂))) =
        ((c₁ + shifted).val : ZMod (p ^ (L₁ + L₂))) +
        (p : ZMod (p ^ (L₁ + L₂))) ^ L₂ *
          (((c₁.val + shifted.val) / p ^ L₂ : ℕ) : ZMod (p ^ (L₁ + L₂))) := by
      rw [hmod]; conv_lhs => rw [hdiv]
      push_cast; rfl
    have := congrArg ((p : ZMod (p ^ (L₁ + L₂))) ^ L₁ * ·) hcast
    rw [mul_add, ← mul_assoc, hz, zero_mul, add_zero] at this
    rw [← this]; push_cast; ring
  rw [hc_add]; ring

/-- Exact fibre equivalence for `packSplit p L₁ L₂ u₀ t`. -/
theorem syrZModVal_append_eq_iff {p L₁ L₂ : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (hL₂ : 1 ≤ L₂) (u₀ : ZMod (p ^ L₁)) (t : ZMod (p ^ L₂))
    (v₁ : Fin L₁ → ℕ) (v₂ : Fin L₂ → ℕ) :
    let c := highSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁)
    let r := (stepWordSum v₁ : ZMod (Nat.totient (p ^ L₂)))
    syrZModVal p (L₁ + L₂) (L₁ + L₂) hp hp_odd (Fin.append v₁ v₂) = packSplit p L₁ L₂ u₀ t ↔
      syrZModVal p L₁ L₁ hp hp_odd v₁ = u₀ ∧
      IsUnit (t - c) ∧
      syrZModVal p L₂ L₂ hp hp_odd v₂ = (twoUnit hp hp_odd L₂) ^ r.val * (t - c) := by
  intro c r
  rw [syrZModVal_append_eq hp hp_odd v₁ v₂, packSplit_eq_iff hp.pos,
      lowSplit_packSplit, highSplit_packSplit hp.pos]
  have hlow_eq : lowSplit p L₁ L₂ (syrZModVal p (L₁ + L₂) L₁ hp hp_odd v₁) =
      syrZModVal p L₁ L₁ hp hp_odd v₁ := modProj_syrZModVal hp hp_odd (Nat.le_add_right L₁ L₂) v₁
  rw [hlow_eq]
  have hxd_unit := syrZModVal_isUnit hp hp_odd hL₂ hL₂ v₂
  let u2r : (ZMod (p ^ L₂))ˣ := (twoUnit hp hp_odd L₂) ^ r.val
  have hu2r_inv : ((u2r⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) =
      (((twoUnit hp hp_odd L₂)⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) ^ r.val := by
    dsimp only [u2r]; rw [← inv_pow, Units.val_pow_eq_pow_val]
  constructor
  · rintro ⟨hu, ht⟩
    change c + (((twoUnit hp hp_odd L₂)⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) ^ r.val *
      syrZModVal p L₂ L₂ hp hp_odd v₂ = t at ht
    have hdiff : ((u2r⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) *
        syrZModVal p L₂ L₂ hp hp_odd v₂ = t - c := by
      rw [hu2r_inv]; exact eq_sub_of_add_eq' ht
    have htc_unit : IsUnit (t - c) := hdiff ▸ u2r⁻¹.isUnit.mul hxd_unit
    have hxd_eq : syrZModVal p L₂ L₂ hp hp_odd v₂ = u2r * (t - c) := by
      rw [← hdiff, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact ⟨hu, htc_unit, hxd_eq⟩
  · rintro ⟨hu, _, hxd⟩
    refine ⟨hu, ?_⟩
    change c + (((twoUnit hp hp_odd L₂)⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) ^ r.val *
      syrZModVal p L₂ L₂ hp hp_odd v₂ = t
    rw [← hu2r_inv, hxd]
    change c + ((u2r⁻¹ : (ZMod (p ^ L₂))ˣ) : ZMod (p ^ L₂)) * (u2r * (t - c)) = t
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; ring

private lemma syrZModVal_cons {p k : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    (a : ℕ) (v : Fin (k + 1) → ℕ) :
    syrZModVal p (k + 2) (k + 2) hp hp_odd (Fin.cons a v) =
      ((twoUnit hp hp_odd (k + 2))⁻¹ ^ (a + 1) *
        oneAddPMulUnit hp k (syrZModVal p (k + 1) (k + 1) hp hp_odd v) : (ZMod (p ^ (k + 2)))ˣ).val := by
  have h1 : ∀ j : Fin (k + 1), stepPrefSum (Fin.cons a v) j.succ = (a + 1) + stepPrefSum v j := by
    intro j; unfold stepPrefSum; rw [Fin.sum_univ_succ]; simp
  have h0 : stepPrefSum (Fin.cons a v) 0 = a + 1 := by
    unfold stepPrefSum; rw [Fin.sum_univ_succ]; simp
  unfold syrZModVal; rw [Fin.sum_univ_succ, h0, Fin.val_zero, pow_zero, one_mul]
  rw [Units.val_mul, oneAddPMulUnit_coe, mul_add, mul_one]; congr 1
  have hlow := syrZModVal_mul_pow_eq_val (p := p) (L₁ := 1) (L₂ := k + 1)
    (syrZModVal p (1 + (k + 1)) (k + 1) hp hp_odd v)
  have hcast := congrArg (ZMod.castHom (show p ^ (k + 2) ∣ p ^ (1 + (k + 1)) by
      rw [show 1 + (k + 1) = k + 2 by omega]) (ZMod (p ^ (k + 2)))) hlow.symm
  have hproj : modProj p (1 + (k + 1)) (k + 1) (Nat.le_add_left (k + 1) 1)
      (syrZModVal p (1 + (k + 1)) (k + 1) hp hp_odd v) =
      syrZModVal p (k + 1) (k + 1) hp hp_odd v :=
    modProj_syrZModVal hp hp_odd (Nat.le_add_left (k + 1) 1) v
  rw [hproj, map_mul, map_mul, map_pow, map_natCast, map_natCast, pow_one,
      show ZMod.castHom (show p ^ (k + 2) ∣ p ^ (1 + (k + 1)) by
        rw [show 1 + (k + 1) = k + 2 by omega]) (ZMod (p ^ (k + 2)))
        (syrZModVal p (1 + (k + 1)) (k + 1) hp hp_odd v) =
        syrZModVal p (k + 2) (k + 1) hp hp_odd v from
      modProj_syrZModVal hp hp_odd (by omega) v] at hcast
  have hgoal_rhs :
      (((twoUnit hp hp_odd (k + 2))⁻¹ ^ (a + 1) : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) *
        ((p : ZMod (p ^ (k + 2))) *
          ((∑ j : Fin (k + 1), (p : ZMod (p ^ (k + 1))) ^ j.val *
            (((twoUnit hp hp_odd (k + 1))⁻¹ ^ stepPrefSum v j : (ZMod (p ^ (k + 1)))ˣ) :
              ZMod (p ^ (k + 1)))).val : ZMod (p ^ (k + 2)))) =
      (((twoUnit hp hp_odd (k + 2))⁻¹ ^ (a + 1) : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) *
        ((p : ZMod (p ^ (k + 2))) * syrZModVal p (k + 2) (k + 1) hp hp_odd v) :=
    congrArg ((((twoUnit hp hp_odd (k + 2))⁻¹ ^ (a + 1) : (ZMod (p ^ (k + 2)))ˣ) :
      ZMod (p ^ (k + 2))) * ·) hcast
  rw [hgoal_rhs]
  unfold syrZModVal
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_succ, h1 j, pow_add (twoUnit hp hp_odd (k + 2))⁻¹ (a + 1),
      pow_succ' (p : ZMod (p ^ (k + 2))), Units.val_mul]; ring

/-- Exact identity connecting `syrZModProb` to `SB #702`'s `syracuseNu`. -/
theorem syrZModProb_eq_syracuseNu {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ (M : ℕ) (x : ZMod (p ^ (M + 1))),
      syrZModProb p hp hp_odd q (M + 1) x = syracuseNu hp hp_odd M q x := by
  intro M
  induction M with
  | zero =>
    intro x
    unfold syrZModProb syracuseNu syracuseNuBase
    let e : (Fin 1 → ℕ) ≃ ℕ :=
      { toFun := fun v => v 0, invFun := fun a _ => a,
        left_inv := fun v => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun a => ?_
    have hv : syrZModVal p 1 1 hp hp_odd (e.symm a) =
        ((twoUnit hp hp_odd 1)⁻¹ ^ (a + 1) : (ZMod (p ^ 1))ˣ).val := by
      unfold syrZModVal stepPrefSum; simp [e]
    rw [hv, show stepWordProb q (e.symm a) = (1 - q) * q ^ a by simp [stepWordProb, e]]
  | succ M ih =>
    intro x
    let f : (Fin (M + 2) → ℕ) → ℝ :=
      fun w => if syrZModVal p (M + 2) (M + 2) hp hp_odd w = x then stepWordProb q w else 0
    have hsf : Summable f :=
      summable_stepWordProb_ite hq0 hq1 (fun w => syrZModVal p (M + 2) (M + 2) hp hp_odd w = x)
    let ec : ℕ × (Fin (M + 1) → ℕ) ≃ (Fin (M + 2) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (M + 2) => ℕ)
    have hs_prod : Summable (fun pr : ℕ × (Fin (M + 1) → ℕ) => f (ec pr)) :=
      ec.summable_iff.mpr hsf
    let g : ℕ → ZMod (p ^ (M + 1)) → ZMod (p ^ (M + 2)) := fun a u =>
      ((twoUnit hp hp_odd (M + 2))⁻¹ ^ (a + 1) * oneAddPMulUnit hp M u :
        (ZMod (p ^ (M + 2)))ˣ).val
    have hcons : ∀ (a : ℕ) (v : Fin (M + 1) → ℕ),
        f (ec (a, v)) = ((1 - q) * q ^ a) *
          (if g a (syrZModVal p (M + 1) (M + 1) hp hp_odd v) = x
           then stepWordProb q v else 0) := fun a v => by
      change (if syrZModVal p (M + 2) (M + 2) hp hp_odd (Fin.cons a v) = x
          then stepWordProb q (Fin.cons a v) else 0) = _
      rw [syrZModVal_cons hp hp_odd a v, stepWordProb_cons]; split_ifs <;> ring
    have hs_slice : ∀ a : ℕ, Summable (fun v : Fin (M + 1) → ℕ => f (ec (a, v))) := fun a =>
      hs_prod.comp_injective fun _ _ h => by simpa using h
    have hstep1 : syrZModProb p hp hp_odd q (M + 2) x = ∑' a : ℕ, ∑' v : Fin (M + 1) → ℕ, f (ec (a, v)) := by
      change ∑' w : Fin (M + 2) → ℕ, f w = _
      rw [← ec.tsum_eq f]
      exact hs_prod.tsum_prod' hs_slice
    rw [hstep1]
    change _ = syracuseNuStep hp hp_odd M q (syracuseNu hp hp_odd M q) x
    unfold syracuseNuStep
    refine tsum_congr fun a => ?_
    simp_rw [hcons a]
    rw [tsum_mul_left]; congr 1
    have hsum_u : ∑ u : ZMod (p ^ (M + 1)),
        (if g a u = x then syracuseNu hp hp_odd M q u else 0) =
        ∑' v : Fin (M + 1) → ℕ, ∑ u : ZMod (p ^ (M + 1)),
          (if g a u = x ∧ syrZModVal p (M + 1) (M + 1) hp hp_odd v = u
           then stepWordProb q v else 0) := by
      simp_rw [← ih, syrZModProb]
      have h1 : ∑ u : ZMod (p ^ (M + 1)), (if g a u = x
            then ∑' v : Fin (M + 1) → ℕ,
              if syrZModVal p (M + 1) (M + 1) hp hp_odd v = u then stepWordProb q v else 0
            else 0) =
          ∑ u : ZMod (p ^ (M + 1)), ∑' v : Fin (M + 1) → ℕ,
            if g a u = x ∧ syrZModVal p (M + 1) (M + 1) hp hp_odd v = u
            then stepWordProb q v else 0 :=
        Finset.sum_congr rfl fun u _ => by by_cases hgu : g a u = x <;> simp [hgu]
      rw [h1]
      exact (Summable.tsum_finsetSum fun u _ => summable_stepWordProb_ite hq0 hq1 _).symm
    rw [hsum_u]
    refine tsum_congr fun v => ?_
    rw [Finset.sum_eq_single (syrZModVal p (M + 1) (M + 1) hp hp_odd v)]
    · simp
    · intro u _ hne; exact ite_eq_right fun h => hne h.2.symm
    · intro habs; exact absurd (Finset.mem_univ _) habs

end

end CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore

-- APAF Bioinformatics | KrasikovCarrySplitConvolutionAndPigeonholeCeilingBase.lean | Approved | 2026-12-27
