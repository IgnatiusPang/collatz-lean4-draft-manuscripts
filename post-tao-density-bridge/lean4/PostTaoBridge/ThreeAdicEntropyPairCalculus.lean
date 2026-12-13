/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ThreeAdicEntropyCalculusBase
import PostTaoBridge.ThreeAdicSimplexPinskerCore
import PostTaoBridge.FiniteCondEntropyCore
import PostTaoBridge.ThreeAdicIndepStepCore

/-!
# Track A6 (Module 1B): Discrete Lemma 3.2 (`three_adic_finite_law_pair_bound`)

Establishes:
1. `kFoldSumset`: `k`-fold sumset `S + ... + S` in `ZMod M`.
2. **Principal Declaration #214 (`three_adic_finite_law_pair_bound`):**
   Discrete ultrametric Paper 148 Lemma 3.2 on `ZMod (3^s)` without random cuts:
   `k * H(ν_s | ν_{ℓ₀}) ≤ log |kS| + (4/3) k (1 + k log 3) ∑_{ℓ=ℓ₀}^{s-1} pairCap3 s ℓ ν`.
-/

namespace PostTaoBridge.ThreeAdicEntropyPairCalculus

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ThreeAdicIndepStepCore

noncomputable section

private lemma pair2_neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-- `k`-fold sumset `S + ... + S` in `ZMod M`. -/
def kFoldSumset {M : ℕ} (k : ℕ) (S : Finset (ZMod M)) : Finset (ZMod M) :=
  (Fintype.piFinset fun _ : Fin k => S).image fun f => ∑ i : Fin k, f i

/-- **Principal Declaration #214 (`three_adic_finite_law_pair_bound`):**
Discrete ultrametric Paper 148 Lemma 3.2 on `ZMod (3^s)` without random cuts. -/
theorem three_adic_finite_law_pair_bound (s ℓ₀ k : ℕ) (hℓ₀ : ℓ₀ ≤ s) (_hk : 1 ≤ k)
    (ν : ZMod (3 ^ s) → ℝ) (hnn : ∀ x, 0 ≤ ν x) (hsum : ∑ x, ν x = 1)
    (S : Finset (ZMod (3 ^ s))) (hsupp : ∀ x, ν x ≠ 0 → x ∈ S) :
    (k : ℝ) * condEntropy3 s ℓ₀ hℓ₀ ν ≤
      Real.log ((kFoldSumset k S).card : ℝ) +
        (4 / 3 : ℝ) * (k : ℝ) * (1 + (k : ℝ) * Real.log 3) *
          ∑ ℓ ∈ Finset.Ico ℓ₀ s, if h : ℓ + 1 ≤ s then pairCap3 s ℓ h ν else 0 := by
  let Ω := Fin k → ZMod (3 ^ s)
  let μ : Ω → ℝ := fun x => ∏ i : Fin k, ν (x i)
  have hμ_nn : ∀ x, 0 ≤ μ x := fun x => Finset.prod_nonneg fun i _ => hnn (x i)
  have hμ_sum : ∑ x : Ω, μ x = 1 := by
    dsimp [μ]; rw [← Fintype.prod_sum (fun _ a => ν a)]; simp [hsum]
  let projPi : ∀ ℓ : ℕ, ℓ ≤ s → Ω → (Fin k → ZMod (3 ^ ℓ)) :=
    fun ℓ hℓ x i => projMod3Pow s ℓ hℓ (x i)
  let Y : Ω → ZMod (3 ^ s) := fun x => ∑ i : Fin k, x i
  have h_push_pi : ∀ ℓ hℓ, pushLaw μ (projPi ℓ hℓ) = fun u => ∏ i : Fin k, marginal3 s ℓ hℓ ν (u i) := by
    intro ℓ hℓ; ext u; unfold pushLaw marginal3
    trans ∑ x : Ω, ∏ i : Fin k, (if projMod3Pow s ℓ hℓ (x i) = u i then ν (x i) else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : projPi ℓ hℓ x = u
      · rw [if_pos hx]; dsimp [μ]
        refine Finset.prod_congr rfl fun i _ => ?_; rw [if_pos (congrFun hx i)]
      · rw [if_neg hx]
        have hex : ∃ i, projMod3Pow s ℓ hℓ (x i) ≠ u i := by
          by_contra hall; apply hx; funext i; exact Classical.not_not.mp fun h => hall ⟨i, h⟩
        obtain ⟨i₀, hi₀⟩ := hex
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀])
    · rw [← Fintype.prod_sum (fun i a => if projMod3Pow s ℓ hℓ a = u i then ν a else 0)]
      rfl
  have h_lhs : condEnt μ id (projPi ℓ₀ hℓ₀) = (k : ℝ) * condEntropy3 s ℓ₀ hℓ₀ ν := by
    unfold condEnt condEntropy3
    have hinj : Function.Injective (fun x : Ω => (x, projPi ℓ₀ hℓ₀ x)) := fun a b h => congrArg Prod.fst h
    have hid_eq : (fun a : Ω => (id a, projPi ℓ₀ hℓ₀ a)) = fun x => (x, projPi ℓ₀ hℓ₀ x) := rfl
    rw [hid_eq, finEntropy_pushLaw_inj μ _ hinj, h_push_pi ℓ₀ hℓ₀]
    have hm := marginal3_prob s ℓ₀ hℓ₀ ν hnn hsum
    rw [finEntropy_prod_const_pi ν hnn hsum k, finEntropy_prod_const_pi _ hm.1 hm.2 k]
    ring
  have h_split := condEnt_le_add_condEnt_pair μ hμ_nn hμ_sum id Y (projPi ℓ₀ hℓ₀)
  have hY_ne : (kFoldSumset k S).Nonempty := by
    have hnex : ∃ x₀ : ZMod (3 ^ s), ν x₀ ≠ 0 := by
      by_contra hall
      have hz : ∑ x : ZMod (3 ^ s), ν x = 0 := Finset.sum_eq_zero fun x _ => Classical.not_not.mp fun h => hall ⟨x, h⟩
      linarith
    obtain ⟨x₀, hx₀⟩ := hnex
    exact ⟨∑ _ : Fin k, x₀, Finset.mem_image.mpr ⟨fun _ => x₀, Fintype.mem_piFinset.mpr fun _ => hsupp x₀ hx₀, rfl⟩⟩
  have hY_le : finEntropy (pushLaw μ Y) ≤ Real.log ((kFoldSumset k S).card : ℝ) := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    have hnonempty : Nonempty {z // z ∈ kFoldSumset k S} := ⟨⟨y₀, hy₀⟩⟩
    have hlog_card := @finEntropy_le_log_card {z // z ∈ kFoldSumset k S} _ hnonempty
      (fun y => pushLaw μ Y y.1)
      (fun y => pushLaw_nonneg μ hμ_nn Y y.1) ?_
    · have heq : finEntropy (pushLaw μ Y) = finEntropy (fun y : {z // z ∈ kFoldSumset k S} => pushLaw μ Y y.1) := by
        unfold finEntropy; congr 1
        have h0 : ∀ z : ZMod (3 ^ s), z ∉ kFoldSumset k S → pushLaw μ Y z = 0 := fun z hz => by
          unfold pushLaw; refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hYx : Y x = z
          · by_cases hμ0 : μ x = 0
            · simp [hYx, hμ0]
            · exfalso; apply hz; rw [← hYx]
              refine Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr fun i => hsupp (x i) ?_, rfl⟩
              intro hi0; apply hμ0; dsimp [μ]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
          · simp [hYx]
        have hs_coe : (∑ y : {z // z ∈ kFoldSumset k S},
            if pushLaw μ Y y.1 = 0 then (0 : ℝ) else pushLaw μ Y y.1 * Real.log (pushLaw μ Y y.1)) =
            ∑ z ∈ kFoldSumset k S,
              if pushLaw μ Y z = 0 then (0 : ℝ) else pushLaw μ Y z * Real.log (pushLaw μ Y z) :=
          Finset.sum_coe_sort (kFoldSumset k S)
            (fun z => if pushLaw μ Y z = 0 then (0 : ℝ) else pushLaw μ Y z * Real.log (pushLaw μ Y z))
        rw [hs_coe]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        rw [h0 z hz]; simp
      rw [Fintype.card_coe] at hlog_card
      linarith [heq, hlog_card]
    · have hs_coe2 : (∑ y : {z // z ∈ kFoldSumset k S}, pushLaw μ Y y.1) =
          ∑ z ∈ kFoldSumset k S, pushLaw μ Y z := Finset.sum_coe_sort (kFoldSumset k S) (pushLaw μ Y)
      rw [hs_coe2, ← hμ_sum]
      unfold pushLaw; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hμ0 : μ x = 0
        · simp [hμ0]
        · have hmem : Y x ∈ kFoldSumset k S :=
            Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr fun i => hsupp (x i) (fun hi =>
              hμ0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)), rfl⟩
          exact (Finset.sum_eq_single (Y x) (fun z _ hzx => if_neg hzx.symm)
            (fun hm => absurd hmem hm)).trans (if_pos rfl)
  have hteles : ∀ n : ℕ, ∀ hn : ℓ₀ + n ≤ s,
      condEnt μ (projPi (ℓ₀ + n) hn) (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) ≤
        ∑ ℓ ∈ Finset.Ico ℓ₀ (ℓ₀ + n),
          if h : ℓ + 1 ≤ s then
            condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ (Nat.le_of_succ_le h) x, Y x)) else 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : condEnt μ (projPi (ℓ₀ + 0) hn) (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) = 0 := by
        unfold condEnt
        have hcomp : pushLaw μ (fun a => (projPi (ℓ₀ + 0) hn a, (projPi ℓ₀ hℓ₀ a, Y a))) =
            pushLaw (pushLaw μ (fun a => (projPi ℓ₀ hℓ₀ a, Y a))) (fun p => (p.1, p)) := by
          rw [pushLaw_comp]; rfl
        rw [hcomp, finEntropy_pushLaw_inj _ _ (fun a b h => congrArg Prod.snd h), sub_self]
      simpa only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty] using h0.le
    | succ n ih =>
      intro hn
      have hn' : ℓ₀ + n ≤ s := by omega
      have hcomp_pi : ∀ a : Ω, projPi (ℓ₀ + n) hn' a =
          fun i => projMod3Pow (ℓ₀ + n + 1) (ℓ₀ + n) (Nat.le_succ _) (projPi (ℓ₀ + n + 1) hn a i) := by
        intro a; ext i; exact (projMod3Pow_comp (Nat.le_succ _) hn (a i)).symm
      have hpair : condEnt μ (projPi (ℓ₀ + n + 1) hn) (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) =
          condEnt μ (fun x => (projPi (ℓ₀ + n) hn' x, projPi (ℓ₀ + n + 1) hn x)) (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) := by
        unfold condEnt
        let lift : (Fin k → ZMod (3 ^ (ℓ₀ + n + 1))) × ((Fin k → ZMod (3 ^ ℓ₀)) × ZMod (3 ^ s)) →
            ((Fin k → ZMod (3 ^ (ℓ₀ + n))) × (Fin k → ZMod (3 ^ (ℓ₀ + n + 1)))) ×
              ((Fin k → ZMod (3 ^ ℓ₀)) × ZMod (3 ^ s)) :=
          fun q => ((fun i => projMod3Pow (ℓ₀ + n + 1) (ℓ₀ + n) (Nat.le_succ _) (q.1 i), q.1), q.2)
        have h_inj : Function.Injective lift := fun a b h =>
          Prod.ext (congrArg (fun r => r.1.2) h) (congrArg (fun r => r.2) h)
        have h_comp : pushLaw μ (fun x => ((projPi (ℓ₀ + n) hn' x, projPi (ℓ₀ + n + 1) hn x), (projPi ℓ₀ hℓ₀ x, Y x))) =
            pushLaw (pushLaw μ (fun x => (projPi (ℓ₀ + n + 1) hn x, (projPi ℓ₀ hℓ₀ x, Y x)))) lift := by
          rw [pushLaw_comp]; congr 1; funext x; exact Prod.ext (Prod.ext (hcomp_pi x) rfl) rfl
        rw [h_comp, finEntropy_pushLaw_inj _ _ h_inj]
      have hch := condEnt_chain_rule μ (projPi (ℓ₀ + n) hn') (projPi (ℓ₀ + n + 1) hn) (fun x => (projPi ℓ₀ hℓ₀ x, Y x))
      have hdrop : condEnt μ (projPi (ℓ₀ + n + 1) hn) (fun x => (projPi (ℓ₀ + n) hn' x, (projPi ℓ₀ hℓ₀ x, Y x))) ≤
          condEnt μ (projPi (ℓ₀ + n + 1) hn) (fun x => (projPi (ℓ₀ + n) hn' x, Y x)) := by
        simpa using condEnt_data_processing_cond μ hμ_nn (projPi (ℓ₀ + n + 1) hn)
          (fun x => (projPi (ℓ₀ + n) hn' x, (projPi ℓ₀ hℓ₀ x, Y x))) (fun q => (q.1, q.2.2))
      have ih_step := ih hn'
      have hico_eq : ℓ₀ + (n + 1) = (ℓ₀ + n) + 1 := by omega
      rw [show Finset.Ico ℓ₀ (ℓ₀ + (n + 1)) = Finset.Ico ℓ₀ ((ℓ₀ + n) + 1) from by rw [hico_eq],
        Finset.sum_Ico_succ_top (by omega : ℓ₀ ≤ ℓ₀ + n)]
      have hlast : (if h : ℓ₀ + n + 1 ≤ s then
          condEnt μ (projPi (ℓ₀ + n + 1) h) (fun x => (projPi (ℓ₀ + n) (Nat.le_of_succ_le h) x, Y x)) else 0) =
          condEnt μ (projPi (ℓ₀ + n + 1) hn) (fun x => (projPi (ℓ₀ + n) hn' x, Y x)) :=
        dif_pos (by omega : ℓ₀ + n + 1 ≤ s)
      have hdrop' : (condEnt μ (projPi (ℓ₀ + (n + 1)) hn) fun x => (projPi ℓ₀ hℓ₀ x, Y x)) =
          condEnt μ (projPi (ℓ₀ + n + 1) hn) fun x => (projPi ℓ₀ hℓ₀ x, Y x) := rfl
      linarith [hdrop', hpair, hch, hdrop, ih_step, hlast]
  have hpi_s : projPi s (le_refl s) = id := by
    ext x i
    dsimp [projPi, projMod3Pow]
    conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
    simp
  have hstep_bd : ∀ ℓ : ℕ, ∀ h : ℓ + 1 ≤ s,
      condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ (Nat.le_of_succ_le h) x, Y x)) ≤
        (4 / 3 : ℝ) * (k : ℝ) * (1 + (k : ℝ) * Real.log 3) * pairCap3 s ℓ h ν := by
    intro ℓ h
    have hℓ : ℓ ≤ s := Nat.le_of_succ_le h
    let Ω' := Fin k → ZMod (3 ^ (ℓ + 1))
    let ν' := marginal3 s (ℓ + 1) h ν
    let ν_base := marginal3 s ℓ hℓ ν
    have hν'_prob := marginal3_prob s (ℓ + 1) h ν hnn hsum
    have hνb_prob := marginal3_prob s ℓ hℓ ν hnn hsum
    have hsucc_sum : ∀ x : ZMod (3 ^ ℓ),
        ν_base x = ν' (tritLift3 ℓ x 0) + ν' (tritLift3 ℓ x 1) + ν' (tritLift3 ℓ x 2) := fun x => by
      dsimp [ν_base, ν']
      rw [← marginal3_trans (Nat.le_succ ℓ) h ν, marginal3_succ_tritLift3]
    let μ' : Ω' → ℝ := fun z => ∏ i : Fin k, ν' (z i)
    let U : Ω' → (Fin k → ZMod (3 ^ ℓ)) := fun z i => projMod3Pow (ℓ + 1) ℓ (Nat.le_succ ℓ) (z i)
    let S' : Ω' → ZMod (3 ^ (ℓ + 1)) := fun z => ∑ i : Fin k, z i
    have hproj_Y : condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ hℓ x, Y x)) ≤
        condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ hℓ x, projMod3Pow s (ℓ + 1) h (Y x))) :=
      condEnt_data_processing_cond μ hμ_nn (projPi (ℓ + 1) h) (fun x => (projPi ℓ hℓ x, Y x))
        (fun q => (q.1, projMod3Pow s (ℓ + 1) h q.2))
    have hpush_cond : condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ hℓ x, projMod3Pow s (ℓ + 1) h (Y x))) =
        condEnt μ' id (fun z => (U z, S' z)) := by
      have hU_eq : ∀ x : Ω, U (projPi (ℓ + 1) h x) = projPi ℓ hℓ x := fun x => by
        ext i; exact projMod3Pow_comp (Nat.le_succ ℓ) h (x i)
      have hS_eq : ∀ x : Ω, S' (projPi (ℓ + 1) h x) = projMod3Pow s (ℓ + 1) h (Y x) := fun x =>
        (map_sum (projMod3Pow s (ℓ + 1) h) x Finset.univ).symm
      unfold condEnt
      have hc1 : pushLaw μ (fun x => (projPi (ℓ + 1) h x, (projPi ℓ hℓ x, projMod3Pow s (ℓ + 1) h (Y x)))) =
          pushLaw μ' (fun z => (z, (U z, S' z))) := by
        have hmu : μ' = pushLaw μ (projPi (ℓ + 1) h) := (h_push_pi (ℓ + 1) h).symm
        rw [hmu, pushLaw_comp]
        congr 1; funext x; exact Prod.ext rfl (Prod.ext (hU_eq x).symm (hS_eq x).symm)
      have hc2 : pushLaw μ (fun x => (projPi ℓ hℓ x, projMod3Pow s (ℓ + 1) h (Y x))) =
          pushLaw μ' (fun z => (U z, S' z)) := by
        have hmu : μ' = pushLaw μ (projPi (ℓ + 1) h) := (h_push_pi (ℓ + 1) h).symm
        rw [hmu, pushLaw_comp]
        congr 1; funext x; exact Prod.ext (hU_eq x).symm (hS_eq x).symm
      rw [show (fun a : Ω' => (id a, (fun z => (U z, S' z)) a)) = fun z => (z, (U z, S' z)) from rfl,
        hc1, hc2]
    let P := Fin k → ZMod (3 ^ ℓ)
    let Q := Fin k → Fin 3
    let ePQ : P × Q ≃ Ω' :=
      { toFun := fun ut i => tritLift3 ℓ (ut.1 i) (ut.2 i)
        invFun := fun z => (fun i => ((zmod3PowSuccEquiv ℓ).symm (z i)).1,
          fun i => ((zmod3PowSuccEquiv ℓ).symm (z i)).2)
        left_inv := fun ⟨u, t⟩ => Prod.ext
          (funext fun i => congrArg Prod.fst ((zmod3PowSuccEquiv ℓ).left_inv (u i, t i)))
          (funext fun i => congrArg Prod.snd ((zmod3PowSuccEquiv ℓ).left_inv (u i, t i)))
        right_inv := fun z => by
          ext i; exact (zmod3PowSuccEquiv ℓ).right_inv (z i) }
    let μPQ : P × Q → ℝ := fun ut => μ' (ePQ ut)
    have hPQ_nn : ∀ ut, 0 ≤ μPQ ut := fun ut => Finset.prod_nonneg fun i _ => hν'_prob.1 _
    have hpush_ePQ : ∀ {γ : Type} [Fintype γ] (f : Ω' → γ),
        pushLaw μ' f = pushLaw μPQ (fun ut => f (ePQ ut)) := by
      intro γ _ f; ext c; unfold pushLaw
      exact Fintype.sum_equiv ePQ.symm _ _ fun z => by
        simp [Equiv.apply_symm_apply, μPQ]
    let S_trit : Q → ZMod 3 := fun t => ∑ i : Fin k, ((t i).val : ZMod 3)
    have hPQ_cond : condEnt μ' id (fun z => (U z, S' z)) =
        condEnt μPQ id (fun ut => (ut.1, S' (ePQ ut))) := by
      have hU_trit : ∀ ut : P × Q, U (ePQ ut) = ut.1 := fun ut => by
        ext i; exact projMod3Pow_tritLift3 ℓ (ut.1 i) (ut.2 i)
      unfold condEnt
      rw [show (fun a : Ω' => (id a, (fun z => (U z, S' z)) a)) = fun z => (z, (U z, S' z)) from rfl,
        show (fun a : P × Q => (id a, (fun ut => (ut.1, S' (ePQ ut))) a)) =
          fun ut => (ut, (ut.1, S' (ePQ ut))) from rfl]
      have hpush1 := hpush_ePQ (fun z : Ω' => (z, (U z, S' z)))
      have hpush2 := hpush_ePQ (fun z : Ω' => (U z, S' z))
      rw [hpush1, hpush2]
      have h1 : (fun ut : P × Q => (ePQ ut, (U (ePQ ut), S' (ePQ ut)))) =
          fun ut => (Equiv.prodCongr ePQ (Equiv.refl (P × ZMod (3 ^ (ℓ + 1))))) (ut, (ut.1, S' (ePQ ut))) := by
        funext ut; exact Prod.ext rfl (Prod.ext (hU_trit ut) rfl)
      have h2 : (fun ut : P × Q => (U (ePQ ut), S' (ePQ ut))) = fun ut => (ut.1, S' (ePQ ut)) := by
        funext ut; exact Prod.ext (hU_trit ut) rfl
      rw [h1, h2, pushLaw_equiv]
    let g_trit : P × ZMod (3 ^ (ℓ + 1)) → P × ZMod 3 := fun q =>
      (q.1, (((q.2 - ∑ i : Fin k, ((q.1 i).val : ZMod (3 ^ (ℓ + 1)))).val / 3 ^ ℓ : ℕ) : ZMod 3))
    have hg_trit_eq : ∀ ut : P × Q, g_trit (ut.1, S' (ePQ ut)) = (ut.1, S_trit ut.2) := by
      intro ⟨u, t⟩; ext
      · rfl
      · dsimp [g_trit, S', S_trit, ePQ]
        have := pair2_neZero_three_pow (ℓ + 1)
        have hsum_eq : (∑ i : Fin k, tritLift3 ℓ (u i) (t i)) -
            ∑ i : Fin k, ((u i).val : ZMod (3 ^ (ℓ + 1))) =
            (((3 ^ ℓ * ∑ i : Fin k, (t i).val : ℕ)) : ZMod (3 ^ (ℓ + 1))) := by
          have hlift : ∀ i : Fin k, tritLift3 ℓ (u i) (t i) =
              ((u i).val : ZMod (3 ^ (ℓ + 1))) + (3 ^ ℓ : ZMod (3 ^ (ℓ + 1))) * ((t i).val : ZMod (3 ^ (ℓ + 1))) :=
            fun i => by unfold tritLift3; push_cast; ring
          simp_rw [hlift, Finset.sum_add_distrib, ← Finset.mul_sum]
          push_cast; ring
        rw [hsum_eq, ZMod.val_natCast, pow_succ 3 ℓ,
          Nat.mul_mod_mul_left, Nat.mul_div_right _ (Nat.pow_pos (by decide)), ZMod.natCast_mod]
        push_cast; rfl
    have htrit_dp : condEnt μPQ id (fun ut => (ut.1, S' (ePQ ut))) ≤
        condEnt μPQ Prod.snd (fun ut => (S_trit ut.2, ut.1)) := by
      have hdp := condEnt_data_processing_cond μPQ hPQ_nn id (fun ut => (ut.1, S' (ePQ ut))) g_trit
      simp_rw [hg_trit_eq] at hdp
      have hswap : condEnt μPQ id (fun ut => (ut.1, S_trit ut.2)) =
          condEnt μPQ Prod.snd (fun ut => (S_trit ut.2, ut.1)) := by
        unfold condEnt
        have htop1 : finEntropy (pushLaw μPQ (fun a => (id a, (a.1, S_trit a.2)))) = finEntropy μPQ :=
          finEntropy_pushLaw_inj μPQ _ fun a b hab => congrArg Prod.fst hab
        have htop2 : finEntropy (pushLaw μPQ (fun a => (a.2, (S_trit a.2, a.1)))) = finEntropy μPQ :=
          finEntropy_pushLaw_inj μPQ _ fun a b hab =>
            Prod.ext (congrArg (fun r => r.2.2) hab) (congrArg Prod.fst hab)
        have hbot : finEntropy (pushLaw μPQ (fun ut => (ut.1, S_trit ut.2))) =
            finEntropy (pushLaw μPQ (fun ut => (S_trit ut.2, ut.1))) :=
          (pushLaw_equiv μPQ (fun ut => (ut.1, S_trit ut.2)) (Equiv.prodComm P (ZMod 3))).symm
        exact congrArg₂ (· - ·) (htop1.trans htop2.symm) hbot
      exact hdp.trans_eq hswap
    have hfib := condEnt_fiber_pair μPQ hPQ_nn Prod.snd (fun ut => S_trit ut.2) Prod.fst
    let pU : P → ℝ := fun u => ∏ i : Fin k, ν_base (u i)
    have hpU_eq : pushLaw μPQ Prod.fst = pU := by
      ext u; unfold pushLaw; rw [Fintype.sum_prod_type]; dsimp only
      refine (Finset.sum_eq_single u (fun u' _ hu' => Finset.sum_eq_zero fun t _ => ?_)
        (fun hm => absurd (Finset.mem_univ u) hm)).trans ?_
      · split_ifs with h
        · exact absurd h hu'
        · rfl
      · simp only [↓reduceIte]
        dsimp [μPQ, μ', pU, ePQ, Q]
        rw [← Fintype.prod_sum (fun i ti => ν' (tritLift3 ℓ (u i) ti))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_three]
        exact (hsucc_sum (u i)).symm
    have hfib_sum : ∀ u : P, pU u ≠ 0 →
        let q_u : Q × ZMod 3 → ℝ := fun ts => pushLaw μPQ (fun ut => ((ut.2, S_trit ut.2), ut.1)) (ts, u) / pU u
        pU u * condEnt q_u Prod.fst Prod.snd ≤
          2 * (1 + (k : ℝ) * Real.log 3) *
            ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
              ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
                (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) := by
      intro u hu0 q_u
      have hu_pos : 0 < pU u := lt_of_le_of_ne (Finset.prod_nonneg fun i _ => hνb_prob.1 (u i)) (Ne.symm hu0)
      have hνb_ne : ∀ i : Fin k, ν_base (u i) ≠ 0 := fun i hi =>
        hu0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      let r_u : Fin k → Fin 3 → ℝ := fun i t => ν' (tritLift3 ℓ (u i) t) / ν_base (u i)
      have hr_nn : ∀ i t, 0 ≤ r_u i t := fun i t => div_nonneg (hν'_prob.1 _) (hνb_prob.1 _)
      have hr_sum : ∀ i, ∑ t : Fin 3, r_u i t = 1 := fun i => by
        dsimp [r_u]; rw [← Finset.sum_div, Fin.sum_univ_three, ← hsucc_sum (u i), div_self (hνb_ne i)]
      let R_u : Q → ℝ := fun t => ∏ i : Fin k, r_u i (t i)
      have hR_eq : ∀ t : Q, μPQ (u, t) / pU u = R_u t := fun t => by
        dsimp [μPQ, μ', ePQ, pU, R_u, r_u]
        rw [Finset.prod_div_distrib]
      have hcond_u : condEnt q_u Prod.fst Prod.snd = condEnt R_u id S_trit := by
        have hq_eq : q_u = pushLaw R_u (fun t => (t, S_trit t)) := by
          ext ⟨t, s⟩; dsimp [q_u]; unfold pushLaw; rw [Fintype.sum_prod_type]; dsimp only
          by_cases hst : S_trit t = s
          · refine Eq.trans (congrArg (· / pU u) ?_) (Eq.trans (hR_eq t) (Eq.symm ?_))
            · refine (Finset.sum_eq_single u (fun u' _ hu' => Finset.sum_eq_zero fun y _ => by
                split_ifs with h
                · exact absurd (Prod.ext_iff.mp h).2 hu'
                · rfl) (fun hm => absurd (Finset.mem_univ u) hm)).trans ?_
              exact (Finset.sum_eq_single t (fun t' _ ht' => by
                split_ifs with h
                · exact absurd (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1 ht'
                · rfl) (fun hm => absurd (Finset.mem_univ t) hm)).trans (by simp [hst])
            · exact (Finset.sum_eq_single t (fun t' _ ht' => by
                split_ifs with h
                · exact absurd (Prod.ext_iff.mp h).1 ht'
                · rfl) (fun hm => absurd (Finset.mem_univ t) hm)).trans (by simp [hst])
          · refine Eq.trans (congrArg (· / pU u) ?_) (Eq.trans (zero_div _) (Eq.symm ?_))
            · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
                split_ifs with h
                · have hy := (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
                  have hs := (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2
                  exact absurd (Eq.trans (congrArg S_trit hy.symm) hs) hst
                · rfl
            · exact Finset.sum_eq_zero fun a _ => by
                split_ifs with h
                · exact absurd (Eq.trans (congrArg S_trit (Prod.ext_iff.mp h).1.symm)
                    (Prod.ext_iff.mp h).2) hst
                · rfl
        rw [hq_eq]
        unfold condEnt
        rw [pushLaw_comp, pushLaw_comp]
        rfl
      let m_u : Q := fun i => argmaxFin3 (ν' (tritLift3 ℓ (u i) 0))
        (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))
      have h_indep := fin_k_three_indep_condEnt_le k r_u hr_nn hr_sum m_u
      dsimp only at h_indep
      have hR_cond_eq : condEnt q_u Prod.fst Prod.snd ≤
          2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k, (1 - r_u i (m_u i)) := by
        rw [hcond_u]
        exact h_indep
      have hmul := mul_le_mul_of_nonneg_left hR_cond_eq hu_pos.le
      have hterm_ui : ∀ i : Fin k, pU u * (1 - r_u i (m_u i)) ≤
          (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
            ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
              (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) := by
        intro i
        have hpU_split : pU u = (∏ j ∈ Finset.univ.erase i, ν_base (u j)) * ν_base (u i) := by
          dsimp [pU]; rw [← Finset.mul_prod_erase Finset.univ (fun j => ν_base (u j)) (Finset.mem_univ i), mul_comm]
        have hdiff_i : ν_base (u i) * (1 - r_u i (m_u i)) =
            ν_base (u i) - ν' (tritLift3 ℓ (u i) (m_u i)) := by
          dsimp [r_u]; field_simp [hνb_ne i]
        have hmax_i : ν' (tritLift3 ℓ (u i) (m_u i)) =
            max (ν' (tritLift3 ℓ (u i) 0)) (max (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) := by
          have hmatch : ∀ t : Fin 3, (match t with
              | 0 => ν' (tritLift3 ℓ (u i) 0)
              | 1 => ν' (tritLift3 ℓ (u i) 1)
              | 2 => ν' (tritLift3 ℓ (u i) 2)) = ν' (tritLift3 ℓ (u i) t) := fun t => by
            fin_cases t <;> rfl
          rw [← hmatch (m_u i)]
          exact apply_argmaxFin3 _ _ _
        have hcap_i := sub_max_le_two_thirds_pairCap3Coset
          (hν'_prob.1 (tritLift3 ℓ (u i) 0)) (hν'_prob.1 (tritLift3 ℓ (u i) 1))
          (hν'_prob.1 (tritLift3 ℓ (u i) 2))
        have htot_i : ν_base (u i) =
            ν' (tritLift3 ℓ (u i) 0) + ν' (tritLift3 ℓ (u i) 1) + ν' (tritLift3 ℓ (u i) 2) :=
          hsucc_sum (u i)
        have hsub_i : ν_base (u i) * (1 - r_u i (m_u i)) ≤
            (2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
              (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2)) := by
          linarith [hdiff_i, hmax_i, htot_i, hcap_i]
        rw [hpU_split, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsub_i
          (Finset.prod_nonneg fun j _ => hνb_prob.1 (u j))
      calc pU u * condEnt q_u Prod.fst Prod.snd
          ≤ pU u * (2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k, (1 - r_u i (m_u i))) := hmul
        _ = 2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k, (pU u * (1 - r_u i (m_u i))) := by
            rw [← mul_assoc, mul_comm (pU u), mul_assoc, Finset.mul_sum]
        _ ≤ 2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k,
              (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
                ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
                  (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_ui i)
              (by have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); positivity)
    have hsum_P : (∑ u : P, if pU u = 0 then (0 : ℝ) else
          pU u * condEnt (fun ts => pushLaw μPQ (fun ut => ((ut.2, S_trit ut.2), ut.1)) (ts, u) / pU u)
            Prod.fst Prod.snd) ≤
        (4 / 3 : ℝ) * (k : ℝ) * (1 + (k : ℝ) * Real.log 3) * pairCap3 s ℓ h ν := by
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hpt : ∀ u : P, (if pU u = 0 then (0 : ℝ) else
            pU u * condEnt (fun ts => pushLaw μPQ (fun ut => ((ut.2, S_trit ut.2), ut.1)) (ts, u) / pU u)
              Prod.fst Prod.snd) ≤
          2 * (1 + (k : ℝ) * Real.log 3) *
            ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
              ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
                (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) := fun u => by
        by_cases hu : pU u = 0
        · simp only [hu, ↓reduceIte]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (Finset.prod_nonneg fun j _ => hνb_prob.1 _)
              (mul_nonneg (by norm_num) (pairCap3Coset_nonneg (hν'_prob.1 _) (hν'_prob.1 _) (hν'_prob.1 _))))
        · simp only [hu, ↓reduceIte]; exact hfib_sum u hu
      calc (∑ u : P, if pU u = 0 then (0 : ℝ) else
              pU u * condEnt (fun ts => pushLaw μPQ (fun ut => ((ut.2, S_trit ut.2), ut.1)) (ts, u) / pU u)
                Prod.fst Prod.snd)
          ≤ ∑ u : P, 2 * (1 + (k : ℝ) * Real.log 3) *
              ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
                ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
                  (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) :=
            Finset.sum_le_sum fun u _ => hpt u
        _ = 2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k, ∑ u : P,
              (∏ j ∈ Finset.univ.erase i, ν_base (u j)) *
                ((2 / 3 : ℝ) * pairCap3Coset (ν' (tritLift3 ℓ (u i) 0))
                  (ν' (tritLift3 ℓ (u i) 1)) (ν' (tritLift3 ℓ (u i) 2))) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = 2 * (1 + (k : ℝ) * Real.log 3) * ∑ _i : Fin k, ((2 / 3 : ℝ) * pairCap3 s ℓ h ν) := by
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_pi_erase_prod k i ν_base (fun a => (2 / 3 : ℝ) *
              pairCap3Coset (ν' (tritLift3 ℓ a 0)) (ν' (tritLift3 ℓ a 1)) (ν' (tritLift3 ℓ a 2))) hνb_prob.2,
              ← Finset.mul_sum]
            rfl
        _ = (4 / 3 : ℝ) * (k : ℝ) * (1 + (k : ℝ) * Real.log 3) * pairCap3 s ℓ h ν := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hfib' : condEnt μPQ Prod.snd (fun ut => (S_trit ut.2, ut.1)) =
        ∑ u : P, if pU u = 0 then (0 : ℝ) else
          pU u * condEnt (fun ts => pushLaw μPQ (fun ut => ((ut.2, S_trit ut.2), ut.1)) (ts, u) / pU u)
            Prod.fst Prod.snd := by
      simpa only [hpU_eq] using hfib
    linarith [hproj_Y, hpush_cond, hPQ_cond, htrit_dp, hfib', hsum_P]
  have hsn : ℓ₀ + (s - ℓ₀) = s := Nat.add_sub_of_le hℓ₀
  have h_subst : ∀ m : ℕ, ∀ hm : m ≤ s, m = s →
      condEnt μ (projPi m hm) (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) = condEnt μ id (fun x => (projPi ℓ₀ hℓ₀ x, Y x)) := by
    intro m hm hms; subst hms; rw [hpi_s]
  have hteles_top := hteles (s - ℓ₀) hsn.le
  rw [h_subst (ℓ₀ + (s - ℓ₀)) hsn.le hsn, hsn] at hteles_top
  have hsum_steps : (∑ ℓ ∈ Finset.Ico ℓ₀ s,
        if h : ℓ + 1 ≤ s then condEnt μ (projPi (ℓ + 1) h) (fun x => (projPi ℓ (Nat.le_of_succ_le h) x, Y x)) else 0) ≤
      (4 / 3 : ℝ) * (k : ℝ) * (1 + (k : ℝ) * Real.log 3) *
        ∑ ℓ ∈ Finset.Ico ℓ₀ s, if h : ℓ + 1 ≤ s then pairCap3 s ℓ h ν else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ => ?_
    by_cases h : ℓ + 1 ≤ s
    · simp only [h, ↓reduceDIte]; exact hstep_bd ℓ h
    · simp only [h, ↓reduceDIte, mul_zero, le_rfl]
  linarith [h_lhs, h_split, hY_le, hteles_top, hsum_steps]

end
end PostTaoBridge.ThreeAdicEntropyPairCalculus

/- APAF Bioinformatics | ThreeAdicEntropyPairCalculus.lean | Approved | 2026-12-13 -/
