/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.SpitzerBallotCore

/-!
# Integer Tube Transfer-Matrix Subword Entropy Base (`Track 51B` Part 1)

Formalises sound integer transfer-matrix subword counting via depth-`7` binary trees
(`VecTree ℕ 7`, `128` states) and kernel `by decide` certificates (zero `maxHeartbeats`,
zero `native_decide`):

1. `VecTree α d`, `initTubeTree`, `stepTubeTree`, `iterTubeTree`, `validFrom`, and the
   exact state-DP count bijection `(Finset.univ.filter (validFrom W up dn z₀ k)).card`.
2. `iterTubeTree_foldMax_submult`: exact submultiplicativity across block concatenation.
3. Kernel `by decide` certificates:
   - `tube_19_12_w28_r64_cert`: `W = 28, up = 7, dn = 12, r = 64 ↦ foldMax = 1451188224` (`^2 < 2^61`).
   - `tube_65_41_w100_r64_cert`: `W = 100, up = 24, dn = 41, r = 64 ↦ foldMax = 2176782336` (`^81 < 2^2560`).
   - `tube_65_41_w70_r64_and_r128_cert`: `W = 70, up = 24, dn = 41, r = 64 ↦ 64`, `r = 128 ↦ ≤ 4096`.
4. `inFixedStrip` & `fixedStrip_tube_card_bound`: sound multi-block chaining bounding every
   length-`k` word in any fixed strip `[a_base, a_base + W_strip]` by `2^r * (foldMax r) ^ (k / r)`.
-/

namespace CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

open scoped BigOperators Classical
open Real CollatzAnalytic.SpitzerBallotCore

/-! ## 1. Depth-`7` Binary Tree Transfer DP & Exact Word Count -/

/-- Complete binary tree of depth `d` storing `2^d` entries. -/
inductive VecTree (α : Type*) : ℕ → Type _
  | leaf : α → VecTree α 0
  | node : ∀ {d : ℕ}, VecTree α d → VecTree α d → VecTree α (d + 1)

/-- `0`-indexed lookup inside `VecTree α d`. -/
def VecTree.get {α : Type*} : ∀ {d : ℕ}, VecTree α d → ℕ → α
  | 0, .leaf a, _ => a
  | d + 1, .node l r, i => if i < 2 ^ d then l.get i else r.get (i - 2 ^ d)

/-- Builds a `VecTree α d` from `f : ℕ → α` offset by `off`. -/
def VecTree.tabulateAux {α : Type*} : ∀ (d : ℕ), ℕ → (ℕ → α) → VecTree α d
  | 0, off, f => .leaf (f off)
  | d + 1, off, f => .node (VecTree.tabulateAux d off f) (VecTree.tabulateAux d (off + 2 ^ d) f)

def VecTree.tabulate {α : Type*} (d : ℕ) (f : ℕ → α) : VecTree α d :=
  VecTree.tabulateAux d 0 f

/-- Maximum over all leaves of `VecTree ℕ d`. -/
def VecTree.foldMax : ∀ {d : ℕ}, VecTree ℕ d → ℕ
  | 0, .leaf a => a
  | _ + 1, .node l r => max l.foldMax r.foldMax

private lemma vecTree_get_tabulateAux {α : Type*} (d : ℕ) :
    ∀ (off i : ℕ) (f : ℕ → α), i < 2 ^ d → (VecTree.tabulateAux d off f).get i = f (off + i) := by
  induction d with
  | zero =>
    intro off i f hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0; rfl
  | succ d ih =>
    intro off i f hi
    change (if i < 2 ^ d then (VecTree.tabulateAux d off f).get i
      else (VecTree.tabulateAux d (off + 2 ^ d) f).get (i - 2 ^ d)) = f (off + i)
    by_cases hlt : i < 2 ^ d
    · simp only [hlt, ↓reduceIte]; exact ih off i f hlt
    · simp only [hlt, ↓reduceIte]
      have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
      have hadd : off + 2 ^ d + (i - 2 ^ d) = off + i := by omega
      rw [ih (off + 2 ^ d) (i - 2 ^ d) f hsub, hadd]

lemma vecTree_get_tabulate {α : Type*} (d i : ℕ) (f : ℕ → α) (hi : i < 2 ^ d) :
    (VecTree.tabulate d f).get i = f i := by
  unfold VecTree.tabulate
  simpa using vecTree_get_tabulateAux d 0 i f hi

lemma vecTree_get_le_foldMax {d : ℕ} (t : VecTree ℕ d) :
    ∀ i : ℕ, i < 2 ^ d → t.get i ≤ t.foldMax := by
  induction d with
  | zero =>
    intro i _
    cases t with | leaf a => exact le_rfl
  | succ d ih =>
    intro i hi
    cases t with
    | node l r =>
      change (if i < 2 ^ d then l.get i else r.get (i - 2 ^ d)) ≤ max l.foldMax r.foldMax
      by_cases hlt : i < 2 ^ d
      · simp only [hlt, ↓reduceIte]; exact le_trans (ih l i hlt) (le_max_left _ _)
      · simp only [hlt, ↓reduceIte]
        have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        exact le_trans (ih r (i - 2 ^ d) hsub) (le_max_right _ _)

lemma vecTree_foldMax_le {d : ℕ} (t : VecTree ℕ d) (M : ℕ)
    (h : ∀ i : ℕ, i < 2 ^ d → t.get i ≤ M) : t.foldMax ≤ M := by
  induction d with
  | zero =>
    cases t with | leaf a => exact h 0 (by decide)
  | succ d ih =>
    cases t with
    | node l r =>
      change max l.foldMax r.foldMax ≤ M
      refine max_le (ih l fun i hi => ?_) (ih r fun i hi => ?_)
      · have := h i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
        change (if i < 2 ^ d then l.get i else r.get (i - 2 ^ d)) ≤ M at this
        simpa [hi] using this
      · have hi2 : i + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ, mul_two]; omega
        have := h (i + 2 ^ d) hi2
        change (if i + 2 ^ d < 2 ^ d then l.get (i + 2 ^ d) else r.get (i + 2 ^ d - 2 ^ d)) ≤ M at this
        have hnot : ¬(i + 2 ^ d < 2 ^ d) := by omega
        simpa [hnot, show i + 2 ^ d - 2 ^ d = i by omega] using this

/-- Sound integer tube trajectory validity from initial state `z₀ ∈ [0, W]`. -/
def validFrom (W up dn z₀ k : ℕ) (u : Fin k → Bool) : Prop :=
  z₀ ≤ W ∧ ∀ t : ℕ, t ≤ k →
    dn * t ≤ z₀ + (up + dn) * finOnesPrefix t u ∧
    z₀ + (up + dn) * finOnesPrefix t u ≤ W + dn * t

instance instDecidableValidFrom (W up dn z₀ k : ℕ) (u : Fin k → Bool) :
    Decidable (validFrom W up dn z₀ k u) := by
  unfold validFrom; infer_instance

/-- Initial depth-`7` tree (`1` at every valid state `z ≤ W`, `0` elsewhere). -/
def initTubeTree (W : ℕ) : VecTree ℕ 7 :=
  VecTree.tabulate 7 (fun z => if z ≤ W then 1 else 0)

/-- One transfer step on `VecTree ℕ 7` (`true ↦ z + up ≤ W`, `false ↦ dn ≤ z`). -/
def stepTubeTree (W up dn : ℕ) (v : VecTree ℕ 7) : VecTree ℕ 7 :=
  VecTree.tabulate 7 (fun z =>
    if z ≤ W then
      (if z + up ≤ W then v.get (z + up) else 0) +
      (if dn ≤ z then v.get (z - dn) else 0)
    else 0)

def iterTubeTree (W up dn : ℕ) : ℕ → VecTree ℕ 7 → VecTree ℕ 7
  | 0, t => t
  | r + 1, t =>
      let t' := stepTubeTree W up dn t
      if t'.foldMax == 0 then t' else iterTubeTree W up dn r t'

private lemma stepTubeTree_foldMax_zero {W up dn : ℕ} (hW : W < 128) {t : VecTree ℕ 7}
    (ht : t.foldMax = 0) : (stepTubeTree W up dn t).foldMax = 0 := by
  refine Nat.eq_zero_of_le_zero (vecTree_foldMax_le _ 0 fun j hj => ?_)
  unfold stepTubeTree
  rw [vecTree_get_tabulate 7 j _ (by simpa using hj)]
  by_cases hzw : j ≤ W
  · simp only [hzw, ↓reduceIte]
    have h1 : (if j + up ≤ W then t.get (j + up) else 0) = 0 := by
      by_cases hup : j + up ≤ W
      · simp only [hup, ↓reduceIte]; have := vecTree_get_le_foldMax t (j + up) (by omega); omega
      · simp only [hup, ↓reduceIte]
    have h2 : (if dn ≤ j then t.get (j - dn) else 0) = 0 := by
      by_cases hdn : dn ≤ j
      · simp only [hdn, ↓reduceIte]; have := vecTree_get_le_foldMax t (j - dn) (by omega); omega
      · simp only [hdn, ↓reduceIte]
    omega
  · simp only [hzw, ↓reduceIte]; exact le_rfl

private lemma iterate_stepTubeTree_foldMax_zero {W up dn : ℕ} (hW : W < 128) :
    ∀ (k : ℕ) {t : VecTree ℕ 7}, t.foldMax = 0 → ((stepTubeTree W up dn)^[k] t).foldMax = 0
  | 0, t, ht => by simpa using ht
  | k + 1, t, ht => by
    rw [Function.iterate_succ_apply]
    exact iterate_stepTubeTree_foldMax_zero hW k (stepTubeTree_foldMax_zero hW ht)

private lemma iterTubeTree_get_eq_iterate {W up dn : ℕ} (hW : W < 128) :
    ∀ (k : ℕ) (t : VecTree ℕ 7) (z₀ : ℕ), z₀ < 128 →
      (iterTubeTree W up dn k t).get z₀ = ((stepTubeTree W up dn)^[k] t).get z₀
  | 0, _, _, _ => rfl
  | k + 1, t, z₀, hz => by
    dsimp [iterTubeTree]
    by_cases h0 : (stepTubeTree W up dn t).foldMax == 0
    · simp only [h0, ite_true]
      have hfz : (stepTubeTree W up dn t).foldMax = 0 := beq_iff_eq.mp h0
      have hz1 : (stepTubeTree W up dn t).get z₀ = 0 := by
        have := vecTree_get_le_foldMax (stepTubeTree W up dn t) z₀ (by simpa using hz); omega
      have hz2 : ((stepTubeTree W up dn)^[k] (stepTubeTree W up dn t)).get z₀ = 0 := by
        have := vecTree_get_le_foldMax ((stepTubeTree W up dn)^[k] (stepTubeTree W up dn t)) z₀ (by simpa using hz)
        have hfk := iterate_stepTubeTree_foldMax_zero (W := W) (up := up) (dn := dn) hW k hfz
        omega
      rw [hz1, hz2]
    · simp only [h0]
      exact iterTubeTree_get_eq_iterate hW k (stepTubeTree W up dn t) z₀ hz

private lemma finOnesPrefix_zero_fun {k : ℕ} (u : Fin k → Bool) :
    finOnesPrefix 0 u = 0 := by
  unfold finOnesPrefix; simp

lemma finOnesPrefix_succ_tail {k : ℕ} (u : Fin (k + 1) → Bool) (t : ℕ) :
    finOnesPrefix (t + 1) u =
      (if u 0 then 1 else 0) + finOnesPrefix t (fun i : Fin k => u i.succ) := by
  unfold finOnesPrefix
  have hdisj : Disjoint
      (({0} : Finset (Fin (k + 1))).filter (fun i => i.val < t + 1 ∧ u i = true))
      ((((Finset.univ : Finset (Fin k)).image Fin.succ)).filter (fun i => i.val < t + 1 ∧ u i = true)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    have hx0 : x = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨i, _, hi⟩
    subst hx0; exact Fin.succ_ne_zero i hi
  have hunion : Finset.univ.filter (fun i : Fin (k + 1) => i.val < t + 1 ∧ u i = true) =
      (({0} : Finset (Fin (k + 1))).filter (fun i => i.val < t + 1 ∧ u i = true)) ∪
      ((((Finset.univ : Finset (Fin k)).image Fin.succ)).filter (fun i => i.val < t + 1 ∧ u i = true)) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp [Fin.succ_ne_zero]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hhead : (({0} : Finset (Fin (k + 1))).filter (fun i => i.val < t + 1 ∧ u i = true)).card =
      if u 0 then 1 else 0 := by
    cases hb : u 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; simp only [Finset.mem_singleton.mp hx]; exact fun ⟨_, h⟩ => Bool.false_ne_true (hb ▸ h)
    · simp only [↓reduceIte]
      refine Finset.card_eq_one.mpr ⟨0, ?_⟩
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, Nat.zero_lt_succ t, hb⟩
  have htail : ((((Finset.univ : Finset (Fin k)).image Fin.succ)).filter (fun i => i.val < t + 1 ∧ u i = true)).card =
      (Finset.univ.filter (fun i : Fin k => i.val < t ∧ u i.succ = true)).card := by
    refine Finset.card_bij (fun x hx => x.pred (by
      have := (Finset.mem_filter.mp hx).1
      rcases Finset.mem_image.mp this with ⟨j, _, hj⟩
      intro hz; rw [hz] at hj; exact Fin.succ_ne_zero j hj)) ?_ ?_ ?_
    · intro x hx; have hxf := Finset.mem_filter.mp hx
      rcases Finset.mem_image.mp hxf.1 with ⟨j, _, rfl⟩
      simp only [Fin.pred_succ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa [Fin.val_succ] using hxf.2.1, hxf.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1 with ⟨j₂, _, rfl⟩
      simp only [Fin.pred_succ] at heq; subst heq; rfl
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hjt, hju⟩
      refine ⟨j.succ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
        by simpa [Fin.val_succ] using hjt, hju⟩), by simp⟩
  rw [hhead, htail]

private lemma validFrom_succ_iff {W up dn z₀ k : ℕ} (u : Fin (k + 1) → Bool) :
    validFrom W up dn z₀ (k + 1) u ↔
      z₀ ≤ W ∧
      if u 0 then (z₀ + up ≤ W ∧ validFrom W up dn (z₀ + up) k (fun i => u i.succ))
      else (dn ≤ z₀ ∧ validFrom W up dn (z₀ - dn) k (fun i => u i.succ)) := by
  constructor
  · intro ⟨hzW, hstep⟩
    refine ⟨hzW, ?_⟩
    cases hb : u 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hstep 1 (by omega)
      have hones1 : finOnesPrefix 1 u = 0 := by
        simpa [hb, finOnesPrefix_zero_fun] using finOnesPrefix_succ_tail u 0
      rw [hones1, mul_zero, add_zero, mul_one] at h1
      refine ⟨h1.1, by omega, fun t ht => ?_⟩
      have ht1 := hstep (t + 1) (by omega)
      have hot : finOnesPrefix (t + 1) u = finOnesPrefix t (fun i : Fin k => u i.succ) := by
        rw [finOnesPrefix_succ_tail, hb]; simp
      rw [hot, Nat.mul_add dn t 1, mul_one] at ht1
      constructor <;> omega
    · simp only [↓reduceIte]
      have h1 := hstep 1 (by omega)
      have hones1 : finOnesPrefix 1 u = 1 := by
        simpa [hb, finOnesPrefix_zero_fun] using finOnesPrefix_succ_tail u 0
      rw [hones1, mul_one, mul_one] at h1
      refine ⟨by omega, by omega, fun t ht => ?_⟩
      have ht1 := hstep (t + 1) (by omega)
      have hot : finOnesPrefix (t + 1) u = 1 + finOnesPrefix t (fun i : Fin k => u i.succ) := by
        rw [finOnesPrefix_succ_tail, hb]; simp
      rw [hot, Nat.mul_add (up + dn) 1 _, mul_one, Nat.mul_add dn t 1, mul_one] at ht1
      constructor <;> omega
  · rintro ⟨hzW, hcond⟩
    refine ⟨hzW, fun t ht => ?_⟩
    cases t with
    | zero => rw [finOnesPrefix_zero_fun]; simp [hzW]
    | succ t =>
      cases hb : u 0
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcond
        rcases hcond with ⟨hdn, _, htail⟩
        have ht' := htail t (by omega)
        have hot : finOnesPrefix (t + 1) u = finOnesPrefix t (fun i : Fin k => u i.succ) := by
          rw [finOnesPrefix_succ_tail, hb]; simp
        rw [hot, Nat.mul_add dn t 1, mul_one]; constructor <;> omega
      · simp only [hb, ↓reduceIte] at hcond
        rcases hcond with ⟨hup, _, htail⟩
        have ht' := htail t (by omega)
        have hot : finOnesPrefix (t + 1) u = 1 + finOnesPrefix t (fun i : Fin k => u i.succ) := by
          rw [finOnesPrefix_succ_tail, hb]; simp
        rw [hot, Nat.mul_add (up + dn) 1 _, mul_one, Nat.mul_add dn t 1, mul_one]; constructor <;> omega

private lemma iterate_stepTubeTree_get_eq_card {W up dn : ℕ} (hW : W < 128) :
    ∀ (k z₀ : ℕ), z₀ < 128 →
      ((stepTubeTree W up dn)^[k] (initTubeTree W)).get z₀ =
        if z₀ ≤ W then (Finset.univ.filter (validFrom W up dn z₀ k)).card else 0 := by
  intro k
  induction k with
  | zero =>
    intro z₀ hz
    dsimp [Function.iterate_zero, initTubeTree]
    rw [vecTree_get_tabulate 7 z₀ _ (by simpa using hz)]
    by_cases hzw : z₀ ≤ W
    · simp only [hzw, ↓reduceIte]
      have hall : Finset.univ.filter (validFrom W up dn z₀ 0) = Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨hzw, fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0; rw [finOnesPrefix_zero_fun]; simp [hzw]⟩
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero]
    · simp [hzw]
  | succ k ih =>
    intro z₀ hz
    unfold stepTubeTree at ih
    rw [Function.iterate_succ_apply']
    change (VecTree.tabulate 7 fun z => if z ≤ W then
      (if z + up ≤ W then ((fun v : VecTree ℕ 7 => VecTree.tabulate 7 fun z => if z ≤ W then (if z + up ≤ W then v.get (z + up) else 0) + (if dn ≤ z then v.get (z - dn) else 0) else 0)^[k] (initTubeTree W)).get (z + up) else 0) +
      (if dn ≤ z then ((fun v : VecTree ℕ 7 => VecTree.tabulate 7 fun z => if z ≤ W then (if z + up ≤ W then v.get (z + up) else 0) + (if dn ≤ z then v.get (z - dn) else 0) else 0)^[k] (initTubeTree W)).get (z - dn) else 0)
      else 0).get z₀ = _
    rw [vecTree_get_tabulate 7 z₀ _ (by simpa using hz)]
    by_cases hzw : z₀ ≤ W
    · simp only [hzw, ↓reduceIte]
      have hcard_eq : (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).card =
          (if z₀ + up ≤ W then (Finset.univ.filter (validFrom W up dn (z₀ + up) k)).card else 0) +
          (if dn ≤ z₀ then (Finset.univ.filter (validFrom W up dn (z₀ - dn) k)).card else 0) := by
        have hdisj : Disjoint
            ((Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = true))
            ((Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = false)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          simp_all
        have hsplit : Finset.univ.filter (validFrom W up dn z₀ (k + 1)) =
            (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = true) ∪
            (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = false) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hu; cases hb : u 0 <;> [exact Or.inr ⟨hu, rfl⟩; exact Or.inl ⟨hu, rfl⟩]
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
        congr 1
        · by_cases hup : z₀ + up ≤ W
          · simp only [hup, ↓reduceIte]
            refine Finset.card_bij (fun u _ => fun i => u i.succ) ?_ ?_ ?_
            · intro u hu; have huf := Finset.mem_filter.mp hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp huf.1).2
              simp only [huf.2, ↓reduceIte] at hv; exact hv.2.2
            · intro u₁ hu1 u₂ hu2 heq
              ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i
              exact ((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hu2).2).symm
            · intro v hv
              refine ⟨Fin.cases true v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (validFrom_succ_iff _).mpr ⟨hzw, by simpa using ⟨hup, (Finset.mem_filter.mp hv).2⟩⟩⟩,
                by simp⟩), by ext j; simp⟩
          · simp only [hup, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hu0
            have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp hu).2
            simp only [hu0, ↓reduceIte] at hv
            exact hup hv.2.1
        · by_cases hdn : dn ≤ z₀
          · simp only [hdn, ↓reduceIte]
            refine Finset.card_bij (fun u _ => fun i => u i.succ) ?_ ?_ ?_
            · intro u hu; have huf := Finset.mem_filter.mp hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp huf.1).2
              simp only [huf.2] at hv; exact hv.2.2
            · intro u₁ hu1 u₂ hu2 heq
              ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i
              exact ((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hu2).2).symm
            · intro v hv
              refine ⟨Fin.cases false v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (validFrom_succ_iff _).mpr ⟨hzw, by simpa using ⟨hdn, (Finset.mem_filter.mp hv).2⟩⟩⟩,
                by simp⟩), by ext j; simp⟩
          · simp only [hdn, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hu0
            have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp hu).2
            simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hv
            exact hdn hv.2.1
      rw [hcard_eq]; congr 1
      · by_cases hup : z₀ + up ≤ W
        · simp only [hup, ↓reduceIte]; rw [ih (z₀ + up) (by omega)]; simp [hup]
        · simp only [hup, ↓reduceIte]
      · by_cases hdn : dn ≤ z₀
        · simp only [hdn, ↓reduceIte]; rw [ih (z₀ - dn) (by omega)]; simp [show z₀ - dn ≤ W by omega]
        · simp only [hdn, ↓reduceIte]
    · simp [hzw]

lemma iterTubeTree_get_eq_card {W up dn : ℕ} (hW : W < 128)
    (k z₀ : ℕ) (hz : z₀ < 128) :
    (iterTubeTree W up dn k (initTubeTree W)).get z₀ =
      if z₀ ≤ W then (Finset.univ.filter (validFrom W up dn z₀ k)).card else 0 :=
  (iterTubeTree_get_eq_iterate hW k (initTubeTree W) z₀ hz).trans
    (iterate_stepTubeTree_get_eq_card hW k z₀ hz)

/-! ## 2. Concatenation Submultiplicativity & Kernel `decide` Certificates -/

private lemma finOnesPrefix_prefix {r₁ r₂ t : ℕ} (u : Fin (r₁ + r₂) → Bool) (ht : t ≤ r₁) :
    finOnesPrefix t (fun i : Fin r₁ => u ⟨i.1, by omega⟩) = finOnesPrefix t u := by
  unfold finOnesPrefix
  refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj; have hjf := Finset.mem_filter.mp hj; have hjlt := j.2
    exact ⟨⟨j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf.2⟩), rfl⟩

private lemma finOnesPrefix_split {r₁ r₂ t : ℕ} (u : Fin (r₁ + r₂) → Bool) (ht : t ≤ r₂) :
    finOnesPrefix (r₁ + t) u =
      finOnesPrefix r₁ (fun i : Fin r₁ => u ⟨i.1, by omega⟩) +
      finOnesPrefix t (fun i : Fin r₂ => u ⟨r₁ + i.1, by omega⟩) := by
  let u₂ : Fin r₂ → Bool := fun i => u ⟨r₁ + i.1, by omega⟩
  unfold finOnesPrefix
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (r₁ + r₂) => i.val < r₁ ∧ u i = true))
      (Finset.univ.filter (fun i : Fin (r₁ + r₂) => r₁ ≤ i.val ∧ i.val < r₁ + t ∧ u i = true)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2.1
    have h2 := (Finset.mem_filter.mp hy).2.1
    omega
  have hunion : Finset.univ.filter (fun i : Fin (r₁ + r₂) => i.val < r₁ + t ∧ u i = true) =
      Finset.univ.filter (fun i : Fin (r₁ + r₂) => i.val < r₁ ∧ u i = true) ∪
      Finset.univ.filter (fun i : Fin (r₁ + r₂) => r₁ ≤ i.val ∧ i.val < r₁ + t ∧ u i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hlt : i.val < r₁ <;> by_cases hu : u i = true <;> simp [hlt, hu] <;> omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]; congr 1
  · refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; have hjlt := j.2
      exact ⟨⟨j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, (Finset.mem_filter.mp hj).2.2⟩), rfl⟩
  · refine Finset.card_bij (fun i hi => ⟨i.1 - r₁, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi_lo, hi_hi, hu_eq⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩)
      simpa [u₂, show r₁ + (i.1 - r₁) = i.1 by omega] using hu_eq
    · intro i₁ hi1 i₂ hi2 h
      have h1 := (Finset.mem_filter.mp hi1).2.1
      have h2 := (Finset.mem_filter.mp hi2).2.1
      have hv : i₁.1 - r₁ = i₂.1 - r₁ := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      have hjf := Finset.mem_filter.mp hj
      have hjlt : j.1 < r₂ := j.2
      have hjlt2 : j.1 < t := hjf.2.1
      refine ⟨⟨r₁ + j.1, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hjf.2.2⟩),
        Fin.ext (by dsimp; omega)⟩

lemma iterTubeTree_foldMax_submult {W up dn : ℕ} (hW : W < 128) (r₁ r₂ : ℕ) :
    (iterTubeTree W up dn (r₁ + r₂) (initTubeTree W)).foldMax ≤
      (iterTubeTree W up dn r₁ (initTubeTree W)).foldMax *
        (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := by
  refine vecTree_foldMax_le _ _ fun z₀ hz0 => ?_
  rw [iterTubeTree_get_eq_card hW (r₁ + r₂) z₀ hz0]
  by_cases hzw : z₀ ≤ W
  · simp only [hzw, ↓reduceIte]
    let split : (Fin (r₁ + r₂) → Bool) → (Fin r₁ → Bool) × (Fin r₂ → Bool) :=
      fun u => (fun i => u ⟨i.1, by omega⟩, fun i => u ⟨r₁ + i.1, by omega⟩)
    let endZ : (Fin r₁ → Bool) → ℕ := fun u₁ => z₀ + (up + dn) * finOnesPrefix r₁ u₁ - dn * r₁
    let S₁ := Finset.univ.filter (validFrom W up dn z₀ r₁)
    let T_all : Finset (Σ _u₁ : Fin r₁ → Bool, Fin r₂ → Bool) :=
      S₁.sigma (fun u₁ => Finset.univ.filter (validFrom W up dn (endZ u₁) r₂))
    have hinj : Set.InjOn (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin r₁ → Bool, Fin r₂ → Bool))
        (Finset.univ.filter (validFrom W up dn z₀ (r₁ + r₂)) : Set _) := by
      intro u _ v _ heq
      have h1 : (split u).1 = (split v).1 := congrArg Sigma.fst heq
      have h2 : (split u).2 = (split v).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      ext i
      by_cases hi : i.1 < r₁
      · exact congrFun h1 ⟨i.1, hi⟩
      · simpa [split, show r₁ + (i.1 - r₁) = i.1 by omega] using congrFun h2 ⟨i.1 - r₁, by omega⟩
    have hmaps : Set.MapsTo (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin r₁ → Bool, Fin r₂ → Bool))
        (Finset.univ.filter (validFrom W up dn z₀ (r₁ + r₂)) : Set _) (T_all : Set _) := by
      intro u hu
      have huf := (Finset.mem_filter.mp hu).2
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf.1, fun t ht => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      · rw [finOnesPrefix_prefix u ht]; exact huf.2 t (by omega)
      · have hr1 := huf.2 r₁ (by omega)
        rw [← finOnesPrefix_prefix u le_rfl] at hr1
        change dn * r₁ ≤ z₀ + (up + dn) * finOnesPrefix r₁ (split u).1 ∧
          z₀ + (up + dn) * finOnesPrefix r₁ (split u).1 ≤ W + dn * r₁ at hr1
        refine ⟨by dsimp [endZ]; omega, fun t ht => ?_⟩
        have hrt := huf.2 (r₁ + t) (by omega)
        rw [finOnesPrefix_split u ht] at hrt
        change dn * (r₁ + t) ≤ z₀ + (up + dn) * (finOnesPrefix r₁ (split u).1 + finOnesPrefix t (split u).2) ∧
          z₀ + (up + dn) * (finOnesPrefix r₁ (split u).1 + finOnesPrefix t (split u).2) ≤ W + dn * (r₁ + t) at hrt
        rw [Nat.mul_add dn r₁ t, Nat.mul_add (up + dn)] at hrt
        dsimp [endZ]; constructor <;> omega
    have hcard_le : (Finset.univ.filter (validFrom W up dn z₀ (r₁ + r₂))).card ≤ T_all.card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    have hT_le : T_all.card ≤
        (iterTubeTree W up dn r₁ (initTubeTree W)).foldMax *
        (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := by
      rw [Finset.card_sigma]
      have hrow : ∀ u₁ ∈ S₁, (Finset.univ.filter (validFrom W up dn (endZ u₁) r₂)).card ≤
          (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := fun u₁ hu1 => by
        have h1 := (Finset.mem_filter.mp hu1).2.2 r₁ le_rfl
        have hze : endZ u₁ ≤ W := by dsimp [endZ]; omega
        have hze128 : endZ u₁ < 128 := lt_of_le_of_lt hze hW
        have hget := iterTubeTree_get_eq_card (up := up) (dn := dn) hW r₂ (endZ u₁) hze128
        simp only [hze, ↓reduceIte] at hget
        rw [← hget]
        exact vecTree_get_le_foldMax _ _ (by omega)
      have hS1 : S₁.card ≤ (iterTubeTree W up dn r₁ (initTubeTree W)).foldMax := by
        have hget := iterTubeTree_get_eq_card (up := up) (dn := dn) hW r₁ z₀ hz0
        simp only [hzw, ↓reduceIte] at hget
        rw [← hget]
        exact vecTree_get_le_foldMax _ _ (by omega)
      calc ∑ u₁ ∈ S₁, (Finset.univ.filter (validFrom W up dn (endZ u₁) r₂)).card
          ≤ ∑ _u₁ ∈ S₁, (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := Finset.sum_le_sum hrow
        _ = S₁.card * (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := by simp
        _ ≤ (iterTubeTree W up dn r₁ (initTubeTree W)).foldMax *
            (iterTubeTree W up dn r₂ (initTubeTree W)).foldMax := Nat.mul_le_mul_right _ hS1
    exact le_trans hcard_le hT_le
  · simp [hzw]

theorem tube_19_12_w28_r64_cert :
    (iterTubeTree 28 7 12 64 (initTubeTree 28)).foldMax = 1451188224 ∧
    (1451188224 : ℕ) ^ 2 < 2 ^ 61 :=
  ⟨by decide, by decide⟩

theorem tube_65_41_w100_r64_cert :
    (iterTubeTree 100 24 41 64 (initTubeTree 100)).foldMax = 2176782336 ∧
    (2176782336 : ℕ) ^ 81 < 2 ^ 2560 := by
  refine ⟨by decide, ?_⟩
  have h1 : (2176782336 : ℕ) ^ 2 < 2 ^ 63 := by decide
  have h2 : (2176782336 : ℕ) ≤ 2 ^ 40 := by decide
  calc (2176782336 : ℕ) ^ 81
      = ((2176782336 : ℕ) ^ 2) ^ 40 * 2176782336 := by ring
    _ < (2 ^ 63) ^ 40 * 2 ^ 40 :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h1 (by decide : 40 ≠ 0)) h2 (by positivity)
    _ = 2 ^ 2560 := by rw [← pow_mul, ← pow_add]

theorem tube_65_41_w70_r64_and_r128_cert :
    (iterTubeTree 70 24 41 64 (initTubeTree 70)).foldMax = 64 ∧
    (iterTubeTree 70 24 41 128 (initTubeTree 70)).foldMax ≤ 4096 := by
  have h64 : (iterTubeTree 70 24 41 64 (initTubeTree 70)).foldMax = 64 := by decide
  refine ⟨h64, ?_⟩
  have hsub := iterTubeTree_foldMax_submult (W := 70) (up := 24) (dn := 41) (by decide) 64 64
  rw [h64] at hsub
  simpa using hsub

/-! ## 3. Sound Multi-Block Strip-Bucket Chaining -/

/-- Fixed strip predicate for finite length-`k` `Fin k → Bool` words. -/
def inFixedStrip (α a_base W_strip : ℝ) (k : ℕ) (u : Fin k → Bool) : Prop :=
  ∀ t : ℕ, t ≤ k →
    a_base ≤ (finOnesPrefix t u : ℝ) - (t : ℝ) * α ∧
    (finOnesPrefix t u : ℝ) - (t : ℝ) * α ≤ a_base + W_strip

lemma fixedStrip_block_card_bound {W up dn r : ℕ} (hW : W < 128) (hr : 1 ≤ r)
    (a_base W_strip : ℝ) (_hW_nn : 0 ≤ W_strip)
    (hfit : ((up + dn : ℕ) : ℝ) * W_strip +
      (r : ℝ) * |((up + dn : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (dn : ℝ)| < (W + 1 : ℝ)) :
    ∀ n_blk : ℕ,
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip (n_blk * r))).card ≤
        ((iterTubeTree W up dn r (initTubeTree W)).foldMax) ^ n_blk := by
  let α : ℝ := Real.log 2 / Real.log 3
  let q : ℕ := up + dn
  let p : ℕ := dn
  let δ : ℝ := (q : ℝ) * α - (p : ℝ)
  let F : ℕ := (iterTubeTree W up dn r (initTubeTree W)).foldMax
  intro n_blk
  induction n_blk with
  | zero =>
    rw [zero_mul, pow_zero]
    have hle1 : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
    exact (Finset.card_filter_le _ _).trans_eq hle1
  | succ n_blk ih =>
    let m := n_blk * r
    have hmr_eq : (n_blk + 1) * r = m + r := by ring
    rw [hmr_eq]
    let split : (Fin (m + r) → Bool) → (Fin m → Bool) × (Fin r → Bool) :=
      fun u => (fun i => u ⟨i.1, by omega⟩, fun i => u ⟨m + i.1, by omega⟩)
    let zStart : (Fin m → Bool) → ℕ := fun u₁ =>
      (-⌈(q : ℝ) * (a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ)) + min 0 ((r : ℝ) * δ)⌉).toNat
    let S_m := Finset.univ.filter (inFixedStrip α a_base W_strip m)
    let T_all : Finset (Σ _u₁ : Fin m → Bool, Fin r → Bool) :=
      S_m.sigma (fun u₁ => Finset.univ.filter (validFrom W up dn (zStart u₁) r))
    have hinj : Set.InjOn (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin m → Bool, Fin r → Bool))
        (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r)) : Set _) := by
      intro u _ v _ heq
      have h1 : (split u).1 = (split v).1 := congrArg Sigma.fst heq
      have h2 : (split u).2 = (split v).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      ext i
      by_cases hi : i.1 < m
      · exact congrFun h1 ⟨i.1, hi⟩
      · simpa [split, show m + (i.1 - m) = i.1 by omega] using congrFun h2 ⟨i.1 - m, by omega⟩
    have hmaps : Set.MapsTo (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin m → Bool, Fin r → Bool))
        (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r)) : Set _) (T_all : Set _) := by
      intro u hu
      have huf := (Finset.mem_filter.mp hu).2
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      · rw [finOnesPrefix_prefix u ht]; exact huf t (by omega)
      · let u₁ := (split u).1
        let v := (split u).2
        let A₀ := finOnesPrefix m u₁
        let L_b : ℝ := (q : ℝ) * (a_base + (m : ℝ) * α - (A₀ : ℝ)) + min 0 ((r : ℝ) * δ)
        let m₀ : ℤ := ⌈L_b⌉
        have hLb_le_0 : L_b ≤ 0 := by
          have hm_bd := huf m (by omega)
          rw [← finOnesPrefix_prefix u le_rfl] at hm_bd
          have h1 : a_base + (m : ℝ) * α - (A₀ : ℝ) ≤ 0 := by linarith [hm_bd.1]
          have h2 : min 0 ((r : ℝ) * δ) ≤ 0 := min_le_left _ _
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
        have hm0_le0 : m₀ ≤ 0 := Int.ceil_le.mpr (by simpa using hLb_le_0)
        have hz_eq : (zStart u₁ : ℤ) = -m₀ := by
          have hzero : 0 ≤ -⌈(q : ℝ) * (a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ)) + min 0 ((r : ℝ) * δ)⌉ := by
            change 0 ≤ -m₀; omega
          exact Int.toNat_of_nonneg hzero
        have hm0_lt_Lb1 : (m₀ : ℝ) < L_b + 1 := Int.ceil_lt_add_one L_b
        have hstep_all : ∀ t ≤ r,
            L_b ≤ (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) ∧
            (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) < L_b + (W + 1 : ℝ) := by
          intro t ht
          have hmt := huf (m + t) (by omega)
          rw [finOnesPrefix_split u ht] at hmt
          have ht_le_r : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have htd_lo : min 0 ((r : ℝ) * δ) ≤ (t : ℝ) * δ := by
            by_cases hδ : 0 ≤ δ
            · exact (min_le_left _ _).trans (mul_nonneg ht_nn hδ)
            · exact (min_le_right _ _).trans (by nlinarith)
          have htd_hi : (t : ℝ) * δ ≤ min 0 ((r : ℝ) * δ) + (r : ℝ) * |δ| := by
            have hmax : min 0 ((r : ℝ) * δ) + (r : ℝ) * |δ| = max 0 ((r : ℝ) * δ) := by
              by_cases hδ : 0 ≤ δ
              · have : 0 ≤ (r : ℝ) * δ := mul_nonneg hr_nn hδ
                rw [min_eq_left this, max_eq_right this, abs_of_nonneg hδ]; ring
              · have hneg : (r : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_nn (le_of_not_ge hδ)
                rw [min_eq_right hneg, max_eq_left hneg, abs_of_neg (lt_of_not_ge hδ)]; ring
            rw [hmax]
            by_cases hδ : 0 ≤ δ
            · exact (mul_le_mul_of_nonneg_right ht_le_r hδ).trans (le_max_right _ _)
            · exact (mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_not_ge hδ)).trans (le_max_left _ _)
          have hδ_eq : (q : ℝ) * ((m : ℝ) + (t : ℝ)) * α = (q : ℝ) * (m : ℝ) * α + (t : ℝ) * δ + (p : ℝ) * (t : ℝ) := by
            dsimp [δ]; ring
          have hq_pos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          constructor
          · have hmul := mul_le_mul_of_nonneg_left hmt.1 hq_pos
            push_cast at hmul
            change (q : ℝ) * a_base ≤ (q : ℝ) * ((A₀ : ℝ) + (finOnesPrefix t v : ℝ) - ((m : ℝ) + (t : ℝ)) * α) at hmul
            dsimp [L_b]; linarith
          · have hmul := mul_le_mul_of_nonneg_left hmt.2 hq_pos
            push_cast at hmul
            change (q : ℝ) * ((A₀ : ℝ) + (finOnesPrefix t v : ℝ) - ((m : ℝ) + (t : ℝ)) * α) ≤ (q : ℝ) * (a_base + W_strip) at hmul
            dsimp [L_b]; linarith [hfit]
        have hzW : zStart u₁ ≤ W := by
          have h0 := (hstep_all 0 (by omega)).2
          rw [finOnesPrefix_zero_fun] at h0; simp only [Nat.cast_zero, mul_zero, sub_zero] at h0
          have hm0_ge : L_b ≤ (m₀ : ℝ) := Int.le_ceil L_b
          have hZ : ((m₀ + (W : ℤ) + 1 : ℤ) : ℝ) > 0 := by push_cast; linarith
          have hZ_lt : 0 < m₀ + (W : ℤ) + 1 := by exact_mod_cast hZ
          omega
        refine ⟨hzW, fun t ht => ?_⟩
        obtain ⟨hlo_r, hhi_r⟩ := hstep_all t ht
        let X_t : ℤ := (q : ℤ) * (finOnesPrefix t v : ℤ) - (p : ℤ) * (t : ℤ)
        have hXt_eq : (X_t : ℝ) = (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) := by
          dsimp [X_t]; push_cast; ring
        have hm0_le_X : m₀ ≤ X_t := Int.ceil_le.mpr (by rw [hXt_eq]; exact hlo_r)
        have hX_lt_m0W : (X_t : ℝ) < ((m₀ + (W : ℤ) + 1 : ℤ) : ℝ) := by
          have hm0_ge : L_b ≤ (m₀ : ℝ) := Int.le_ceil L_b
          rw [hXt_eq]; push_cast; linarith
        have hX_le_m0W : X_t ≤ m₀ + (W : ℤ) := by
          have : X_t < m₀ + (W : ℤ) + 1 := by exact_mod_cast hX_lt_m0W
          omega
        change dn * t ≤ zStart u₁ + q * finOnesPrefix t v ∧ zStart u₁ + q * finOnesPrefix t v ≤ W + dn * t
        have hloZ : (dn : ℤ) * (t : ℤ) ≤ (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) := by
          dsimp [X_t, p] at hm0_le_X; omega
        have hhiZ : (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) ≤ (W : ℤ) + (dn : ℤ) * (t : ℤ) := by
          dsimp [X_t, p] at hX_le_m0W; omega
        exact ⟨by exact_mod_cast hloZ, by exact_mod_cast hhiZ⟩
    have hcard_le : (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r))).card ≤ T_all.card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    have hT_le : T_all.card ≤ S_m.card * F := by
      rw [Finset.card_sigma]
      have hrow : ∀ u₁ ∈ S_m, (Finset.univ.filter (validFrom W up dn (zStart u₁) r)).card ≤ F := fun u₁ _ => by
        by_cases hz : zStart u₁ ≤ W
        · have hz128 : zStart u₁ < 128 := lt_of_le_of_lt hz hW
          have hget := iterTubeTree_get_eq_card (up := up) (dn := dn) hW r (zStart u₁) hz128
          simp only [hz, ↓reduceIte] at hget; rw [← hget]
          exact vecTree_get_le_foldMax _ _ (by omega)
        · have hemp : Finset.univ.filter (validFrom W up dn (zStart u₁) r) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ _ h => hz h.1
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      calc ∑ u₁ ∈ S_m, (Finset.univ.filter (validFrom W up dn (zStart u₁) r)).card
          ≤ ∑ _u₁ ∈ S_m, F := Finset.sum_le_sum hrow
        _ = S_m.card * F := by simp
    rw [pow_succ]
    exact hcard_le.trans (hT_le.trans (Nat.mul_le_mul_right F ih))

lemma fixedStrip_tube_card_bound {W up dn r k : ℕ} (hW : W < 128) (hr : 1 ≤ r)
    (a_base W_strip : ℝ) (hW_nn : 0 ≤ W_strip)
    (hfit : ((up + dn : ℕ) : ℝ) * W_strip +
      (r : ℝ) * |((up + dn : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (dn : ℝ)| < (W + 1 : ℝ)) :
    (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k)).card ≤
      2 ^ r * ((iterTubeTree W up dn r (initTubeTree W)).foldMax) ^ (k / r) := by
  let qk := k / r
  let rem := k % r
  have hdiv : qk * r + rem = k := by rw [mul_comm]; exact Nat.div_add_mod k r
  have hrem_lt : rem < r := Nat.mod_lt k hr
  let split : (Fin k → Bool) → (Fin (qk * r) → Bool) × (Fin rem → Bool) :=
    fun u => (fun i => u ⟨i.1, by omega⟩, fun i => u ⟨qk * r + i.1, by omega⟩)
  let S_pref := Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip (qk * r))
  have hinj : Set.InjOn split (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k) : Set _) := by
    intro u _ v _ heq
    ext i
    by_cases hi : i.1 < qk * r
    · exact congrFun (congrArg Prod.fst heq) ⟨i.1, hi⟩
    · simpa [split, show qk * r + (i.1 - qk * r) = i.1 by omega] using
        congrFun (congrArg Prod.snd heq) ⟨i.1 - qk * r, by omega⟩
  have hmaps : Set.MapsTo split (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k) : Set _)
      ((S_pref ×ˢ (Finset.univ : Finset (Fin rem → Bool)) : Finset _) : Set _) := by
    intro u hu
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, Finset.mem_univ _⟩)
    have hu_eq : finOnesPrefix t (split u).1 = finOnesPrefix t u := by
      unfold finOnesPrefix split
      refine Finset.card_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj; have hjf := Finset.mem_filter.mp hj; have hj_lt := j.2
        exact ⟨⟨j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf.2⟩), rfl⟩
    rw [hu_eq]
    exact (Finset.mem_filter.mp hu).2 t (by omega)
  have hle_prod := Finset.card_le_card_of_injOn split hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hle_prod
  have hblk := fixedStrip_block_card_bound hW hr a_base W_strip hW_nn hfit qk
  have h2rem : 2 ^ rem ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hrem_lt.le
  calc (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k)).card
      ≤ S_pref.card * 2 ^ rem := hle_prod
    _ ≤ ((iterTubeTree W up dn r (initTubeTree W)).foldMax) ^ qk * 2 ^ r := Nat.mul_le_mul hblk h2rem
    _ = 2 ^ r * ((iterTubeTree W up dn r (initTubeTree W)).foldMax) ^ (k / r) := by ring

end CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

-- APAF Bioinformatics | TubeTransferMatrixSubwordEntropyBase.lean | Approved | 2026-12-13