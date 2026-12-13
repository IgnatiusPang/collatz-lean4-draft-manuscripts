/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ThreeAdicEntropyCalculusBase
import PostTaoBridge.ThreeAdicSimplexPinskerCore
import PostTaoBridge.FiniteCondEntropyCore

/-!
# Track A6 (Module 1B-i): Independent `3`-Adic Step Conditional Entropy Bound

Extracts Paper 148 Eq. (3.5) and the independent `Fin k → Fin 3` coordinate helpers:
1. `sum_pi_erase_prod`: marginalising product measures on `Fin k → α` away from coordinate `i`.
2. `argmaxFin3`, `apply_argmaxFin3`: explicit 3-simplex maximiser.
3. `fin_k_three_indep_condEnt_le`: `H(T | ∑ T_i) ≤ 2 (1 + k log 3) ∑ (1 - r_i(m_i))`.
-/

namespace PostTaoBridge.ThreeAdicIndepStepCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ThreeAdicSimplexPinskerCore
open PostTaoBridge.FiniteCondEntropyCore

noncomputable section

theorem sum_pi_erase_prod {α : Type*} [Fintype α] (k : ℕ) (i : Fin k)
    (w f : α → ℝ) (hw : ∑ a : α, w a = 1) :
    ∑ u : Fin k → α, (∏ j ∈ Finset.univ.erase i, w (u j)) * f (u i) = ∑ a : α, f a := by
  have hterm : ∀ u : Fin k → α, (∏ j ∈ Finset.univ.erase i, w (u j)) * f (u i) =
      ∏ j : Fin k, (if j = i then f (u j) else w (u j)) := fun u => by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then f (u j) else w (u j))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    split_ifs with hji
    · exact absurd hji hne
    · rfl
  refine (Finset.sum_congr rfl fun u _ => hterm u).trans ?_
  rw [← Fintype.prod_sum (fun j a => if j = i then f a else w a)]
  have hfac : ∀ j : Fin k, (∑ a : α, if j = i then f a else w a) =
      if j = i then ∑ a : α, f a else 1 := fun j => by
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]
    · rw [ite_cond_eq_false _ _ (eq_false hj)]
      exact (Finset.sum_congr rfl fun a _ => if_neg hj).trans hw
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]

def argmaxFin3 (a₀ a₁ a₂ : ℝ) : Fin 3 :=
  if a₁ ≤ a₀ ∧ a₂ ≤ a₀ then 0 else if a₂ ≤ a₁ then 1 else 2

theorem apply_argmaxFin3 (a₀ a₁ a₂ : ℝ) :
    (fun t : Fin 3 => match t with | 0 => a₀ | 1 => a₁ | 2 => a₂) (argmaxFin3 a₀ a₁ a₂) =
      max a₀ (max a₁ a₂) := by
  unfold argmaxFin3
  split_ifs with h0 h1
  · dsimp only
    rw [max_eq_left (max_le h0.1 h0.2)]
  · dsimp only
    have hlt : a₀ < max a₁ a₂ := by
      by_contra hle; push Not at hle
      exact h0 ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
    rw [max_eq_right hlt.le, max_eq_left h1]
  · dsimp only
    have h12 : a₁ < a₂ := not_le.mp h1
    have h02 : a₀ < a₂ := by
      by_contra hle; push Not at hle
      exact h0 ⟨h12.le.trans hle, hle⟩
    rw [max_eq_right h12.le, max_eq_right h02.le]

theorem fin_k_three_indep_condEnt_le (k : ℕ) (r : Fin k → Fin 3 → ℝ)
    (hr_nn : ∀ i t, 0 ≤ r i t) (hr_sum : ∀ i, ∑ t : Fin 3, r i t = 1)
    (m : Fin k → Fin 3) :
    let R : (Fin k → Fin 3) → ℝ := fun T => ∏ i : Fin k, r i (T i)
    let S : (Fin k → Fin 3) → ZMod 3 := fun T => ∑ i : Fin k, ((T i).val : ZMod 3)
    let p : Fin k → ℝ := fun i => 1 - r i (m i)
    condEnt R id S ≤ 2 * (1 + (k : ℝ) * Real.log 3) * ∑ i : Fin k, p i := by
  intro R S p
  have hR_nn : ∀ T, 0 ≤ R T := fun T => Finset.prod_nonneg fun i _ => hr_nn i (T i)
  have hR_sum : ∑ T : Fin k → Fin 3, R T = 1 := by
    dsimp [R]; rw [← Fintype.prod_sum (fun i t => r i t)]; simp [hr_sum]
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by
    dsimp [p]; linarith [Finset.single_le_sum (fun t _ => hr_nn i t) (Finset.mem_univ (m i)), hr_sum i]
  let E_ind : (Fin k → Fin 3) → Bool := fun T =>
    decide (2 ≤ (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card)
  have hE_eq : condEnt R id S =
      condEnt R E_ind S + condEnt R id (fun T => (E_ind T, S T)) := by
    have hinj : finEntropy (pushLaw R (fun T => ((T, E_ind T), S T))) =
        finEntropy (pushLaw R (fun T => (T, S T))) := by
      let e_map : (Fin k → Fin 3) × ZMod 3 → ((Fin k → Fin 3) × Bool) × ZMod 3 :=
        fun q => ((q.1, E_ind q.1), q.2)
      have he_inj : Function.Injective e_map := fun a b h =>
        Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1 (Prod.ext_iff.mp h).2
      have hcomp : pushLaw R (fun T => ((T, E_ind T), S T)) =
          pushLaw (pushLaw R (fun T => (T, S T))) e_map := by rw [pushLaw_comp]
      rw [hcomp]; exact finEntropy_pushLaw_inj _ _ he_inj
    have hflip : condEnt R (fun T => (T, E_ind T)) S = condEnt R (fun T => (E_ind T, T)) S := by
      unfold condEnt
      let es : ((Fin k → Fin 3) × Bool) × ZMod 3 ≃ (Bool × (Fin k → Fin 3)) × ZMod 3 :=
        { toFun := fun q => ((q.1.2, q.1.1), q.2)
          invFun := fun q => ((q.1.2, q.1.1), q.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have htop : finEntropy (pushLaw R (fun T => ((T, E_ind T), S T))) =
          finEntropy (pushLaw R (fun T => ((E_ind T, T), S T))) :=
        (pushLaw_equiv R (fun T => ((T, E_ind T), S T)) es).symm
      exact congrArg (· - finEntropy (pushLaw R S)) htop
    have hc1 := condEnt_chain_rule R E_ind id S
    have hcid : condEnt R id S = condEnt R (fun T => (T, E_ind T)) S := by
      unfold condEnt
      rw [show (fun a : Fin k → Fin 3 => (id a, S a)) = fun T => (T, S T) from rfl, ← hinj]
    have hc_eq : condEnt R (fun T => (E_ind T, T)) S =
        condEnt R E_ind S + condEnt R id (fun T => (E_ind T, S T)) := by
      simpa using hc1
    linarith [hcid, hflip, hc_eq]
  set q : ℝ := pushLaw R E_ind true
  have hq_nn : 0 ≤ q := pushLaw_nonneg R hR_nn E_ind true
  have hq_le1 : q ≤ 1 := by
    have hs := pushLaw_sum R hR_sum E_ind
    rw [Fintype.sum_bool] at hs
    linarith [pushLaw_nonneg R hR_nn E_ind false]
  have hE_le_bin : condEnt R E_ind S ≤ 2 * Real.sqrt q := by
    have hs := pushLaw_sum R hR_sum E_ind
    have h1q : pushLaw R E_ind false = 1 - q := by
      rw [Fintype.sum_bool] at hs; linarith
    have hcomp : condEnt R E_ind S ≤ finEntropy (pushLaw R E_ind) := by
      unfold condEnt
      have hf := finEntropy_pushLaw_pair_le_add R hR_nn hR_sum E_ind S
      linarith
    refine hcomp.trans ?_
    unfold finEntropy
    rw [Fintype.sum_bool, h1q]
    have hq_def : pushLaw R E_ind true = q := rfl
    rw [hq_def]
    linarith [binEntropy_le_two_sqrt hq_nn hq_le1]
  have hsum_single : ∀ i : Fin k, ∑ T : Fin k → Fin 3, (if T i ≠ m i then R T else 0) = p i := by
    intro i
    have hrew : ∀ T : Fin k → Fin 3, (if T i ≠ m i then R T else 0) =
        ∏ j : Fin k, (if j = i then (if T j ≠ m i then r j (T j) else 0) else r j (T j)) := by
      intro T
      by_cases hTi : T i ≠ m i
      · rw [if_pos hTi]; dsimp [R]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj; split_ifs <;> simp_all
        · simp only [hj, ↓reduceIte]
      · rw [if_neg hTi]
        symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [hTi, ↓reduceIte]
    rw [Finset.sum_congr rfl fun T _ => hrew T,
      ← Fintype.prod_sum (fun j t => if j = i then (if t ≠ m i then r j t else 0) else r j t)]
    have hf : ∀ j : Fin k, (∑ t : Fin 3, if j = i then (if t ≠ m i then r j t else 0) else r j t) =
        if j = i then p i else 1 := fun j => by
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte]
        have hadd : (∑ t : Fin 3, ((if t ≠ m j then r j t else 0) + (if t = m j then r j t else 0))) =
            ∑ t : Fin 3, r j t := Finset.sum_congr rfl fun t _ => by
          by_cases ht : t = m j <;> simp [ht]
        rw [Finset.sum_add_distrib] at hadd
        have hsing : (∑ t : Fin 3, if t = m j then r j t else 0) = r j (m j) :=
          (Finset.sum_eq_single (m j) (fun t _ htm => by rw [if_neg htm])
            (fun h => absurd (Finset.mem_univ (m j)) h)).trans (by rw [if_pos rfl])
        rw [hsing] at hadd
        dsimp [p]; linarith [hr_sum j]
      · rw [if_neg hj]
        exact (Finset.sum_congr rfl fun t _ => if_neg hj).trans (hr_sum j)
    rw [Finset.prod_congr rfl fun j _ => hf j, Finset.prod_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hsum_pair : ∀ i j : Fin k, i ≠ j →
      ∑ T : Fin k → Fin 3, (if T i ≠ m i ∧ T j ≠ m j then R T else 0) = p i * p j := by
    intro i j hij
    have hrew : ∀ T : Fin k → Fin 3, (if T i ≠ m i ∧ T j ≠ m j then R T else 0) =
        ∏ l : Fin k,
          (if l = i then (if T l ≠ m i then r l (T l) else 0)
           else if l = j then (if T l ≠ m j then r l (T l) else 0)
           else r l (T l)) := by
      intro T
      by_cases hT : T i ≠ m i ∧ T j ≠ m j
      · rw [if_pos hT]; dsimp [R]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hli : l = i
        · subst hli; split_ifs <;> simp_all
        · by_cases hlj : l = j
          · subst hlj; split_ifs <;> simp_all
          · simp only [hli, hlj, ↓reduceIte]
      · rw [if_neg hT]
        by_cases hTi : T i ≠ m i
        · have hTj : ¬ T j ≠ m j := fun h => hT ⟨hTi, h⟩
          symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          split_ifs <;> simp_all
        · symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun T _ => hrew T,
      ← Fintype.prod_sum (fun l t =>
        if l = i then (if t ≠ m i then r l t else 0)
        else if l = j then (if t ≠ m j then r l t else 0)
        else r l t)]
    have hf : ∀ l : Fin k, (∑ t : Fin 3, if l = i then (if t ≠ m i then r l t else 0)
        else if l = j then (if t ≠ m j then r l t else 0) else r l t) =
        if l = i then p i else if l = j then p j else 1 := fun l => by
      by_cases hli : l = i
      · subst hli; simp only [↓reduceIte]
        have hadd : (∑ t : Fin 3, ((if t ≠ m l then r l t else 0) + (if t = m l then r l t else 0))) =
            ∑ t : Fin 3, r l t := Finset.sum_congr rfl fun t _ => by
          by_cases ht : t = m l <;> simp [ht]
        rw [Finset.sum_add_distrib] at hadd
        have hsing : (∑ t : Fin 3, if t = m l then r l t else 0) = r l (m l) :=
          (Finset.sum_eq_single (m l) (fun t _ htm => by rw [if_neg htm])
            (fun h => absurd (Finset.mem_univ (m l)) h)).trans (by rw [if_pos rfl])
        rw [hsing] at hadd
        dsimp [p]; linarith [hr_sum l]
      · by_cases hlj : l = j
        · subst hlj; simp only [hli, ↓reduceIte]
          have hadd : (∑ t : Fin 3, ((if t ≠ m l then r l t else 0) + (if t = m l then r l t else 0))) =
              ∑ t : Fin 3, r l t := Finset.sum_congr rfl fun t _ => by
            by_cases ht : t = m l <;> simp [ht]
          rw [Finset.sum_add_distrib] at hadd
          have hsing : (∑ t : Fin 3, if t = m l then r l t else 0) = r l (m l) :=
            (Finset.sum_eq_single (m l) (fun t _ htm => by rw [if_neg htm])
              (fun h => absurd (Finset.mem_univ (m l)) h)).trans (by rw [if_pos rfl])
          rw [hsing] at hadd
          dsimp [p]; linarith [hr_sum l]
        · rw [if_neg hli, if_neg hlj]
          exact (Finset.sum_congr rfl fun t _ => by simp only [hli, hlj, ↓reduceIte]).trans (hr_sum l)
    rw [Finset.prod_congr rfl fun l _ => hf l]
    have hpr : ∏ l : Fin k, (if l = i then p i else if l = j then p j else 1) =
        p i * (∏ l ∈ Finset.univ.erase i, if l = j then p j else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]; congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne : l ≠ i := (Finset.mem_erase.mp hl).1
      simp only [hne, ↓reduceIte]
    rw [hpr, Finset.prod_ite_eq' (Finset.univ.erase i) j]
    simp [hij.symm]
  have hq_def : q = ∑ T : Fin k → Fin 3, if E_ind T = true then R T else 0 := by
    dsimp [q]; unfold pushLaw; exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp_all
  have hq_le_sum : q ≤ ∑ i : Fin k, p i := by
    have hpt : ∀ T : Fin k → Fin 3, (if E_ind T = true then R T else 0) ≤
        ∑ i : Fin k, if T i ≠ m i then R T else 0 := fun T => by
      by_cases hE : E_ind T = true
      · have hE' : 2 ≤ (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card := by
          dsimp [E_ind] at hE; rwa [decide_eq_true_eq] at hE
        have hpos : 0 < (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card :=
          Nat.lt_of_lt_of_le (by decide) hE'
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hi₀
        calc (if E_ind T = true then R T else 0)
            = if T i₀ ≠ m i₀ then R T else 0 := by split_ifs <;> simp_all
          _ ≤ ∑ i : Fin k, if T i ≠ m i then R T else 0 :=
              Finset.single_le_sum (f := fun i => if T i ≠ m i then R T else 0)
                (fun i _ => by split_ifs <;> [exact hR_nn T; exact le_rfl]) (Finset.mem_univ i₀)
      · simp only [Bool.not_eq_true] at hE
        simp only [hE, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hR_nn T; exact le_rfl]
    calc q = ∑ T, if E_ind T = true then R T else 0 := hq_def
      _ ≤ ∑ T, ∑ i : Fin k, if T i ≠ m i then R T else 0 := Finset.sum_le_sum fun T _ => hpt T
      _ = ∑ i : Fin k, ∑ T, if T i ≠ m i then R T else 0 := Finset.sum_comm
      _ = ∑ i : Fin k, p i := Finset.sum_congr rfl fun i _ => hsum_single i
  have hq_le_sq : q ≤ (∑ i : Fin k, p i) ^ 2 := by
    have hpt : ∀ T : Fin k → Fin 3, (if E_ind T = true then R T else 0) ≤
        ∑ i : Fin k, ∑ j : Fin k, if i ≠ j ∧ T i ≠ m i ∧ T j ≠ m j then R T else 0 := fun T => by
      by_cases hE : E_ind T = true
      · have hE' : 2 ≤ (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card := by
          dsimp [E_ind] at hE; rwa [decide_eq_true_eq] at hE
        have hlt1 : 1 < (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card :=
          Nat.lt_of_lt_of_le (by decide) hE'
        obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.mp hlt1
        rw [Finset.mem_filter] at hi₀ hj₀
        have h_in : (if E_ind T = true then R T else 0) ≤
            ∑ j : Fin k, if i₀ ≠ j ∧ T i₀ ≠ m i₀ ∧ T j ≠ m j then R T else 0 := by
          calc (if E_ind T = true then R T else 0)
              = if i₀ ≠ j₀ ∧ T i₀ ≠ m i₀ ∧ T j₀ ≠ m j₀ then R T else 0 := by split_ifs <;> simp_all
            _ ≤ ∑ j : Fin k, if i₀ ≠ j ∧ T i₀ ≠ m i₀ ∧ T j ≠ m j then R T else 0 :=
                Finset.single_le_sum (f := fun j => if i₀ ≠ j ∧ T i₀ ≠ m i₀ ∧ T j ≠ m j then R T else 0)
                  (fun j _ => by split_ifs <;> [exact hR_nn T; exact le_rfl]) (Finset.mem_univ j₀)
        exact h_in.trans (Finset.single_le_sum
          (f := fun i => ∑ j : Fin k, if i ≠ j ∧ T i ≠ m i ∧ T j ≠ m j then R T else 0)
          (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hR_nn T; exact le_rfl])
          (Finset.mem_univ i₀))
      · simp only [Bool.not_eq_true] at hE; simp only [hE, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs <;> [exact hR_nn T; exact le_rfl]
    calc q = ∑ T, if E_ind T = true then R T else 0 := hq_def
      _ ≤ ∑ T, ∑ i : Fin k, ∑ j : Fin k, if i ≠ j ∧ T i ≠ m i ∧ T j ≠ m j then R T else 0 :=
          Finset.sum_le_sum fun T _ => hpt T
      _ = ∑ i : Fin k, ∑ j : Fin k, ∑ T, if i ≠ j ∧ T i ≠ m i ∧ T j ≠ m j then R T else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, p i * p j := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp only [ne_self_iff_false, false_and, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (hp_nn i) (hp_nn i)
          · have hrew_ij : ∀ T : Fin k → Fin 3,
                (if i ≠ j ∧ T i ≠ m i ∧ T j ≠ m j then R T else 0) =
                  if T i ≠ m i ∧ T j ≠ m j then R T else 0 := fun T => by simp [hij]
            rw [Finset.sum_congr rfl fun T _ => hrew_ij T, hsum_pair i j hij]
      _ = (∑ i : Fin k, p i) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hsqrt_le : Real.sqrt q ≤ ∑ i : Fin k, p i :=
    Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => hp_nn i, hq_le_sq⟩
  have hcond_bd : condEnt R id (fun T => (E_ind T, S T)) ≤
      (2 * ∑ i : Fin k, p i) * ((k : ℝ) * Real.log 3) := by
    let pES := pushLaw R (fun T => (E_ind T, S T))
    have hfib : condEnt R id (fun T => (E_ind T, S T)) =
        ∑ es : Bool × ZMod 3, if pES es = 0 then (0 : ℝ) else
          pES es * finEntropy (fun T => pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es) := by
      rw [condEnt_eq_neg_div_sum R hR_nn id (fun T => (E_ind T, S T))]
      have h1 : ∀ es : Bool × ZMod 3,
          (if pES es = 0 then (0 : ℝ) else
            pES es * finEntropy (fun T => pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es)) =
          -∑ T : Fin k → Fin 3,
            if pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = 0 then (0 : ℝ) else
              pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) *
                Real.log (pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es) := by
        intro es
        by_cases hes0 : pES es = 0
        · simp only [hes0, ↓reduceIte]
          symm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun T _ => ?_
          have hp0 : pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = 0 := by
            have hle : pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) ≤ pES es := by
              dsimp [pES]; unfold pushLaw
              exact Finset.sum_le_sum fun T' _ => by
                by_cases h1 : (T', (E_ind T', S T')) = (T, es)
                · have h2 : (E_ind T', S T') = es := congrArg Prod.snd h1
                  rw [if_pos h1, if_pos h2]
                · rw [if_neg h1]
                  split_ifs <;> [exact hR_nn T'; exact le_rfl]
            linarith [pushLaw_nonneg R hR_nn (fun T' => (T', (E_ind T', S T'))) (T, es)]
          simp [hp0]
        · simp only [hes0, ↓reduceIte]
          unfold finEntropy; rw [mul_neg, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hT0 : pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = 0
          · simp [hT0]
          · have hnd : pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es ≠ 0 :=
              div_ne_zero hT0 hes0
            simp only [hT0, hnd, ↓reduceIte]; field_simp [hes0]
      calc -∑ x : (Fin k → Fin 3) × (Bool × ZMod 3),
              (if pushLaw R (fun a => (id a, (E_ind a, S a))) x = 0 then (0 : ℝ) else
                pushLaw R (fun a => (id a, (E_ind a, S a))) x *
                  Real.log (pushLaw R (fun a => (id a, (E_ind a, S a))) x / pES x.2))
          = -∑ es : Bool × ZMod 3, ∑ T : Fin k → Fin 3,
              (if pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = 0 then (0 : ℝ) else
                pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) *
                  Real.log (pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es)) := by
            congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
        _ = ∑ es : Bool × ZMod 3,
              -∑ T : Fin k → Fin 3,
                (if pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = 0 then (0 : ℝ) else
                  pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) *
                    Real.log (pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es)) := by
            rw [Finset.sum_neg_distrib]
        _ = ∑ es : Bool × ZMod 3, if pES es = 0 then (0 : ℝ) else
              pES es * finEntropy (fun T => pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es) :=
            Finset.sum_congr rfl fun es _ => (h1 es).symm
    rw [hfib]
    have hlog_card : Real.log (Fintype.card (Fin k → Fin 3) : ℝ) = (k : ℝ) * Real.log 3 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hterm_le : ∀ es : Bool × ZMod 3,
        (if pES es = 0 then (0 : ℝ) else
          pES es * finEntropy (fun T => pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es)) ≤
        if es = (false, S m) then 0 else pES es * ((k : ℝ) * Real.log 3) := by
      intro es
      by_cases hes0 : pES es = 0
      · simp [hes0]
      · have hes_pos : 0 < pES es := lt_of_le_of_ne (pushLaw_nonneg R hR_nn _ es) (Ne.symm hes0)
        simp only [hes0, ↓reduceIte]
        let f_es : (Fin k → Fin 3) → ℝ := fun T =>
          pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) / pES es
        have hf_nn : ∀ T, 0 ≤ f_es T := fun T => div_nonneg (pushLaw_nonneg R hR_nn _ _) hes_pos.le
        have hf_sum : ∑ T, f_es T = 1 := by
          dsimp [f_es]; rw [← Finset.sum_div]
          have hnum : ∑ T : Fin k → Fin 3, pushLaw R (fun T' => (T', (E_ind T', S T'))) (T, es) = pES es := by
            dsimp [pES]; unfold pushLaw; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T' _ => ?_
            by_cases he : (E_ind T', S T') = es
            · refine (Finset.sum_eq_single T' (fun T _ hTT => ?_)
                (fun hm => absurd (Finset.mem_univ T') hm)).trans (by simp [he])
              split_ifs with h
              · exact absurd (Prod.ext_iff.mp h).1.symm hTT
              · rfl
            · refine (Finset.sum_eq_zero fun T _ => ?_).trans (by simp [he])
              split_ifs with h
              · exact absurd (Prod.ext_iff.mp h).2 he
              · rfl
          rw [hnum, div_self hes0]
        by_cases hgood : es = (false, S m)
        · subst hgood; simp only [↓reduceIte]
          have hsupp_m : ∀ T : Fin k → Fin 3, T ≠ m → f_es T = 0 := by
            intro T hTm
            have hE_or : ¬ (E_ind T = false ∧ S T = S m) := by
              rintro ⟨hEf, hSm⟩
              have hcard_lt : (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card < 2 := by
                have hd : decide (2 ≤ (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card) = false := hEf
                rw [decide_eq_false_iff_not] at hd; omega
              have hne_i : ∃ i₀ : Fin k, T i₀ ≠ m i₀ := by
                by_contra hall; apply hTm; funext i; exact Classical.not_not.mp fun h => hall ⟨i, h⟩
              obtain ⟨i₀, hi₀⟩ := hne_i
              have huniq : ∀ j : Fin k, j ≠ i₀ → T j = m j := fun j hji => by
                by_contra hjm
                have h2 : 2 ≤ (Finset.univ.filter (fun i : Fin k => T i ≠ m i)).card :=
                  Finset.one_lt_card.mpr ⟨i₀, by simp [hi₀], j, by simp [hjm], hji.symm⟩
                omega
              have hdiff : ((T i₀).val : ZMod 3) = ((m i₀).val : ZMod 3) := by
                have hs1 : S T = ((T i₀).val : ZMod 3) + ∑ j ∈ Finset.univ.erase i₀, ((T j).val : ZMod 3) := by
                  dsimp [S]
                  exact (Finset.add_sum_erase Finset.univ (fun j => ((T j).val : ZMod 3))
                    (Finset.mem_univ i₀)).symm
                have hs2 : S m = ((m i₀).val : ZMod 3) + ∑ j ∈ Finset.univ.erase i₀, ((m j).val : ZMod 3) := by
                  dsimp [S]
                  exact (Finset.add_sum_erase Finset.univ (fun j => ((m j).val : ZMod 3))
                    (Finset.mem_univ i₀)).symm
                have htail : ∑ j ∈ Finset.univ.erase i₀, ((T j).val : ZMod 3) =
                    ∑ j ∈ Finset.univ.erase i₀, ((m j).val : ZMod 3) :=
                  Finset.sum_congr rfl fun j hj => by rw [huniq j (Finset.mem_erase.mp hj).1]
                rw [hs1, hs2, htail] at hSm
                exact add_right_cancel hSm
              have hval : (T i₀).val = (m i₀).val := by
                have := congrArg ZMod.val hdiff
                rwa [ZMod.val_natCast_of_lt (T i₀).isLt, ZMod.val_natCast_of_lt (m i₀).isLt] at this
              exact hi₀ (Fin.ext hval)
            dsimp [f_es]; unfold pushLaw
            rw [Finset.sum_eq_zero fun T' _ => by
              by_cases hTT : T' = T
              · subst hTT; simp [hE_or]
              · simp [hTT]]
            exact zero_div _
          have hm1 : f_es m = 1 := by
            rw [← hf_sum]; symm
            exact Finset.sum_eq_single m (fun T _ hTm => hsupp_m T hTm) (fun h => absurd (Finset.mem_univ m) h)
          have hfz : finEntropy f_es = 0 := by
            unfold finEntropy; rw [neg_eq_zero]
            exact Finset.sum_eq_zero fun T _ => by
              by_cases hTm : T = m
              · subst hTm; simp [hm1]
              · simp [hsupp_m T hTm]
          rw [hfz, mul_zero]
        · simp only [hgood, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left ((finEntropy_le_log_card f_es hf_nn hf_sum).trans_eq hlog_card) hes_pos.le
    have hsum_es := Finset.sum_le_sum (s := (Finset.univ : Finset (Bool × ZMod 3))) fun es _ => hterm_le es
    have hrhs_p : ∑ es : Bool × ZMod 3, (if es = (false, S m) then (0 : ℝ) else pES es * ((k : ℝ) * Real.log 3)) ≤
        (2 * ∑ i : Fin k, p i) * ((k : ℝ) * Real.log 3) := by
      have hsub : ∑ es : Bool × ZMod 3, (if es = (false, S m) then (0 : ℝ) else pES es) ≤
          2 * ∑ i : Fin k, p i := by
        have hid : ∑ es : Bool × ZMod 3, (if es = (false, S m) then (0 : ℝ) else pES es) =
            q + ∑ s : ZMod 3, (if s = S m then 0 else pES (false, s)) := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          have htrue : ∑ s : ZMod 3, (if (true, s) = (false, S m) then (0 : ℝ) else pES (true, s)) = q := by
            simp only [Prod.ext_iff, Bool.true_eq_false, false_and, ↓reduceIte]
            dsimp [pES]; unfold pushLaw; rw [hq_def, Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hEt : E_ind T = true
            · simp [hEt]
            · simp [hEt]
          have hfalse : ∑ s : ZMod 3, (if (false, s) = (false, S m) then (0 : ℝ) else pES (false, s)) =
              ∑ s : ZMod 3, if s = S m then 0 else pES (false, s) :=
            Finset.sum_congr rfl fun s _ => by by_cases hs : s = S m <;> simp [hs]
          rw [htrue, hfalse]
        have hfalse_bd : ∑ s : ZMod 3, (if s = S m then (0 : ℝ) else pES (false, s)) ≤ ∑ i : Fin k, p i := by
          have hs1 : ∑ s : ZMod 3, (if s = S m then (0 : ℝ) else pES (false, s)) =
              ∑ T : Fin k → Fin 3, if E_ind T = false ∧ S T ≠ S m then R T else 0 := by
            trans ∑ s : ZMod 3, ∑ T : Fin k → Fin 3,
                if s = S m then 0 else if (E_ind T, S T) = (false, s) then R T else 0
            · refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hs : s = S m
              · simp only [hs, ↓reduceIte, Finset.sum_const_zero]
              · simp only [hs, ↓reduceIte]; dsimp [pES]; unfold pushLaw
                exact Finset.sum_congr rfl fun T _ => by split_ifs <;> simp_all
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => ?_
              by_cases hE : E_ind T = false
              · by_cases hs : S T = S m
                · rw [if_neg (fun h => h.2 hs)]
                  exact Finset.sum_eq_zero fun s _ => by split_ifs <;> simp_all
                · rw [if_pos ⟨hE, hs⟩]
                  refine (Finset.sum_eq_single (S T) (fun s _ hne => ?_)
                    (fun h => absurd (Finset.mem_univ (S T)) h)).trans (by split_ifs <;> simp_all)
                  split_ifs <;> simp_all
              · rw [if_neg (fun h => hE h.1)]
                exact Finset.sum_eq_zero fun s _ => by split_ifs <;> simp_all
          rw [hs1]
          calc ∑ T, (if E_ind T = false ∧ S T ≠ S m then R T else 0)
              ≤ ∑ T, ∑ i : Fin k, if T i ≠ m i then R T else 0 := Finset.sum_le_sum fun T _ => by
                by_cases hT : E_ind T = false ∧ S T ≠ S m
                · have hne : ∃ i₀, T i₀ ≠ m i₀ := by
                    by_contra hall; apply hT.2; congr 1; funext i; exact Classical.not_not.mp fun h => hall ⟨i, h⟩
                  obtain ⟨i₀, hi₀⟩ := hne
                  calc (if E_ind T = false ∧ S T ≠ S m then R T else 0)
                      = if T i₀ ≠ m i₀ then R T else 0 := by split_ifs <;> simp_all
                    _ ≤ ∑ i : Fin k, if T i ≠ m i then R T else 0 :=
                        Finset.single_le_sum (f := fun i => if T i ≠ m i then R T else 0)
                          (fun i _ => by split_ifs <;> [exact hR_nn T; exact le_rfl]) (Finset.mem_univ i₀)
                · rw [if_neg hT]
                  exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hR_nn T; exact le_rfl]
            _ = ∑ i : Fin k, p i := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => hsum_single i
        linarith [hq_le_sum, hfalse_bd]
      have hfac : ∑ es : Bool × ZMod 3, (if es = (false, S m) then (0 : ℝ) else pES es * ((k : ℝ) * Real.log 3)) =
          (∑ es : Bool × ZMod 3, (if es = (false, S m) then (0 : ℝ) else pES es)) * ((k : ℝ) * Real.log 3) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun es _ => by split_ifs <;> ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hsub (by positivity)
    exact hsum_es.trans hrhs_p
  linarith [hE_eq, hE_le_bin, hsqrt_le, hcond_bd]

end
end PostTaoBridge.ThreeAdicIndepStepCore

/- APAF Bioinformatics | ThreeAdicIndepStepCore.lean | Approved | 2026-12-13 -/
