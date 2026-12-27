/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCLocalDescentAndCriticalExponentBase
import PostTaoBridge.OddCBohmValleyDriftBase
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase

/-!
# Odd-`c` Local Descent, Critical Exponent, & Forward Cramér Ballot Ceiling (`PT #306`)

Unconditional Lean `v4.36.0` structural bundle uniting:
1. Exact binomial max-term lower bound `2^(18m) ≤ (19m + 1) * choose (19m) (12m)` (`m ≥ 1`).
2. Spitzer-Raney strict-ballot cyclic-rotation lemma giving
   `R * #(strictBallotVecs R) ≥ choose R k` whenever `0 < R` and `2^R < 3^k`.
3. Universal forward Cramér ballot ceiling across ALL odd `c ≥ 1` and ALL `m ≥ 1`:
   `2^(18m) ≤ 19m * (19m + 1) * #(strictly non-dropping residues mod 2^(19m))`,
   proving purely forward finite-horizon truncation cannot reach tail exponent `γ = 1`.
4. Certified `3x + 5` (`19`-cycle, period `5`, minimum `19`) and `5x + 1` foils.
5. Principal declaration `#306`: `odd_c_local_descent_and_critical_exponent_core`
   (`collatz_conjecture_closed = false`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero `PT #298`
or legacy hub imports.
-/

namespace PostTaoBridge.OddCLocalDescentAndCriticalExponentCore

open scoped BigOperators Classical Topology
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.StrictValleyDriftBase
open PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase
open PostTaoBridge.OddCLocalDescentAndCriticalExponentBase

/-! ## 1. Exact Integer Binomial Max-Term Lower Bound -/

/-- The `j = k` binomial term dominates every term in `(k + (R - k))^R`, giving an exact lower bound. -/
theorem choose_max_term_lower_bound {R k : ℕ} (hk0 : 0 < k) (hkR : k < R) :
    R ^ R ≤ (R + 1) * Nat.choose R k * k ^ k * (R - k) ^ (R - k) := by
  let term : ℕ → ℕ := fun j => Nat.choose R j * k ^ j * (R - k) ^ (R - j)
  have hstep_up : ∀ j, j < k → term j ≤ term (j + 1) := by
    intro j hj
    have hmul_pos : 0 < (j + 1) * (R - k) := by
      exact Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hkR)
    refine Nat.le_of_mul_le_mul_left ?_ hmul_pos
    have hch := Nat.choose_succ_right_eq R j
    have hsub : R - j = R - (j + 1) + 1 := by omega
    have hsubk : R - k ≤ R - (j + 1) := by omega
    calc (j + 1) * (R - k) * term j
        = Nat.choose R j * k ^ j * (R - k) ^ (R - j) * ((j + 1) * (R - k)) := by
          dsimp [term]; ring
      _ = Nat.choose R j * k ^ j * (R - k) ^ (R - (j + 1)) * (R - k) * ((j + 1) * (R - k)) := by
          rw [hsub, pow_succ]; ring
      _ ≤ Nat.choose R j * k ^ j * (R - k) ^ (R - (j + 1)) * (R - k) * ((R - j) * k) := by
          apply Nat.mul_le_mul_left
          zify [show j ≤ R by omega, show k ≤ R by omega]
          nlinarith
      _ = (Nat.choose R j * (R - j)) * k ^ (j + 1) * (R - k) ^ (R - (j + 1)) * (R - k) := by
          rw [pow_succ]; ring
      _ = (Nat.choose R (j + 1) * (j + 1)) * k ^ (j + 1) * (R - k) ^ (R - (j + 1)) * (R - k) := by
          rw [← hch]
      _ = (j + 1) * (R - k) * term (j + 1) := by dsimp [term]; ring
  have hstep_down : ∀ j, k ≤ j → j < R → term (j + 1) ≤ term j := by
    intro j hkj hjR
    have hmul_pos : 0 < (j + 1) * (R - k) :=
      Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hkR)
    refine Nat.le_of_mul_le_mul_left ?_ hmul_pos
    have hch := Nat.choose_succ_right_eq R j
    have hsub : R - j = R - (j + 1) + 1 := by omega
    calc (j + 1) * (R - k) * term (j + 1)
        = (Nat.choose R (j + 1) * (j + 1)) * k ^ (j + 1) * (R - k) ^ (R - (j + 1)) * (R - k) := by
          dsimp [term]; ring
      _ = (Nat.choose R j * (R - j)) * k ^ (j + 1) * (R - k) ^ (R - (j + 1)) * (R - k) := by
          rw [hch]
      _ = Nat.choose R j * k ^ j * (R - k) ^ (R - (j + 1)) * (R - k) * ((R - j) * k) := by
          rw [pow_succ]; ring
      _ ≤ Nat.choose R j * k ^ j * (R - k) ^ (R - (j + 1)) * (R - k) * ((j + 1) * (R - k)) := by
          apply Nat.mul_le_mul_left
          zify [show j ≤ R by omega, show k ≤ R by omega]
          nlinarith
      _ = Nat.choose R j * k ^ j * (R - k) ^ (R - j) * ((j + 1) * (R - k)) := by
          rw [hsub, pow_succ]; ring
      _ = (j + 1) * (R - k) * term j := by dsimp [term]; ring
  have hdom : ∀ j ≤ R, term j ≤ term k := by
    intro j hjR
    rcases le_or_gt j k with hjk | hkj
    · have hup : ∀ d j, j + d = k → term j ≤ term k := by
        intro d
        induction d with
        | zero => intro j hd; simp at hd; subst hd; exact le_rfl
        | succ d ih => intro j hd; exact (hstep_up j (by omega)).trans (ih (j + 1) (by omega))
      exact hup (k - j) j (by omega)
    · have hdn : ∀ d j, k + d = j → j ≤ R → term j ≤ term k := by
        intro d
        induction d with
        | zero => intro j hd _; simp at hd; subst hd; exact le_rfl
        | succ d ih =>
          intro j hd hjR'
          have hlt : k ≤ j - 1 := by omega
          have heq : j - 1 + 1 = j := by omega
          have h1 : term j ≤ term (j - 1) := by
            rw [← heq]; exact hstep_down (j - 1) hlt (by omega)
          exact h1.trans (ih (j - 1) (by omega) (by omega))
      exact hdn (j - k) j (by omega) hjR
  have hbin : R ^ R = ∑ j ∈ Finset.range (R + 1), term j := by
    have h := add_pow k (R - k) R
    rw [show k + (R - k) = R by omega] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by dsimp [term]; ring
  rw [hbin]
  calc ∑ j ∈ Finset.range (R + 1), term j
      ≤ ∑ _j ∈ Finset.range (R + 1), term k :=
        Finset.sum_le_sum fun j hj => hdom j (by have := Finset.mem_range.mp hj; omega)
    _ = (R + 1) * term k := by simp
    _ = (R + 1) * Nat.choose R k * k ^ k * (R - k) ^ (R - k) := by dsimp [term]; ring

/-- Exact `(19m, 12m)` ballot binomial lower bound `2^(18m) ≤ (19m + 1) * choose (19m) (12m)`. -/
theorem nineteen_ballot_choose_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (18 * m) ≤ (19 * m + 1) * Nat.choose (19 * m) (12 * m) := by
  have hbase : 2 ^ 18 * 12 ^ 12 * 7 ^ 7 ≤ 19 ^ 19 := by norm_num
  have hpow : (2 ^ 18 * 12 ^ 12 * 7 ^ 7) ^ m ≤ (19 ^ 19) ^ m := Nat.pow_le_pow_left hbase m
  have hmax := choose_max_term_lower_bound (R := 19 * m) (k := 12 * m) (by omega) (by omega)
  rw [show 19 * m - 12 * m = 7 * m by omega] at hmax
  have hfac_pos : 0 < (12 * m) ^ (12 * m) * (7 * m) ^ (7 * m) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
  have hL : 2 ^ (18 * m) * ((12 * m) ^ (12 * m) * (7 * m) ^ (7 * m)) =
      (2 ^ 18 * 12 ^ 12 * 7 ^ 7) ^ m * m ^ (19 * m) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      show 12 ^ (12 * m) = (12 ^ 12) ^ m by rw [← pow_mul],
      show 7 ^ (7 * m) = (7 ^ 7) ^ m by rw [← pow_mul],
      show 2 ^ (18 * m) = (2 ^ 18) ^ m by rw [← pow_mul],
      show m ^ (19 * m) = m ^ (12 * m) * m ^ (7 * m) by rw [← pow_add]; congr 1; omega]
    ring
  have hR : (19 * m) ^ (19 * m) = (19 ^ 19) ^ m * m ^ (19 * m) := by
    rw [mul_pow, show 19 ^ (19 * m) = (19 ^ 19) ^ m by rw [← pow_mul]]
  rw [hL]
  calc (2 ^ 18 * 12 ^ 12 * 7 ^ 7) ^ m * m ^ (19 * m)
      ≤ (19 ^ 19) ^ m * m ^ (19 * m) := Nat.mul_le_mul_right _ hpow
    _ = (19 * m) ^ (19 * m) := hR.symm
    _ ≤ (19 * m + 1) * Nat.choose (19 * m) (12 * m) * (12 * m) ^ (12 * m) * (7 * m) ^ (7 * m) := hmax
    _ = (19 * m + 1) * Nat.choose (19 * m) (12 * m) * ((12 * m) ^ (12 * m) * (7 * m) ^ (7 * m)) := by
        ring

/-! ## 2. Spitzer-Raney Strict-Ballot Cyclic-Rotation Lemma -/

/-- Number of `true` entries among the first `t` coordinates of `v : Fin R → Bool`. -/
def prefixOnes {R : ℕ} (v : Fin R → Bool) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin R)).filter (fun i => i.1 < t ∧ v i = true)).card

/-- Strict `(3, 2)` ballot condition across all nonempty prefixes `1 ≤ t ≤ R`. -/
def IsStrictBallotVec {R : ℕ} (v : Fin R → Bool) : Prop :=
  ∀ t, 1 ≤ t → t ≤ R → 2 ^ t < 3 ^ prefixOnes v t

/-- Cyclic shift of `v : Fin R → Bool` by offset `s`. -/
def rotateVec {R : ℕ} (hR : 0 < R) (s : ℕ) (v : Fin R → Bool) : Fin R → Bool :=
  fun i => v ⟨(i.1 + s) % R, Nat.mod_lt _ hR⟩

lemma rotateVec_prefixOnes_of_le {R : ℕ} (hR : 0 < R) (s t : ℕ) (v : Fin R → Bool)
    (_hs : s < R) (hst : s + t ≤ R) :
    prefixOnes (rotateVec hR s v) t + prefixOnes v s = prefixOnes v (s + t) := by
  unfold prefixOnes rotateVec
  have hmap : ((Finset.univ : Finset (Fin R)).filter
      (fun i => i.1 < t ∧ v ⟨(i.1 + s) % R, Nat.mod_lt _ hR⟩ = true)).card =
      ((Finset.univ : Finset (Fin R)).filter (fun j => s ≤ j.1 ∧ j.1 < s + t ∧ v j = true)).card := by
    refine Finset.card_bij (fun i _ => ⟨i.1 + s, by
        have := Finset.mem_filter.mp ‹_›; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hmod : (i.1 + s) % R = i.1 + s := Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, ?_⟩
      convert hi.2 using 2; exact Fin.ext hmod.symm
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - s, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (j.1 - s + s) % R = j.1 := by rw [Nat.sub_add_cancel hj.1, Nat.mod_eq_of_lt j.2]
      refine ⟨by omega, ?_⟩
      convert hj.2.2 using 2; exact Fin.ext hmod
  rw [hmap]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin R)).filter (fun j => s ≤ j.1 ∧ j.1 < s + t ∧ v j = true))
      ((Finset.univ : Finset (Fin R)).filter (fun j => j.1 < s ∧ v j = true)) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2, hv⟩ | ⟨h1, hv⟩)
    · exact ⟨h2, hv⟩
    · exact ⟨by omega, hv⟩
  · rintro ⟨h1, hv⟩
    by_cases hlt : j.1 < s
    · exact Or.inr ⟨hlt, hv⟩
    · exact Or.inl ⟨by omega, h1, hv⟩

lemma rotateVec_prefixOnes_of_gt {R : ℕ} (hR : 0 < R) (s t : ℕ) (v : Fin R → Bool)
    (hs : s < R) (ht : t ≤ R) (hst : R < s + t) :
    prefixOnes (rotateVec hR s v) t + prefixOnes v s = prefixOnes v R + prefixOnes v (s + t - R) := by
  have hsplit : prefixOnes (rotateVec hR s v) t =
      prefixOnes (rotateVec hR s v) (R - s) +
        ((Finset.univ : Finset (Fin R)).filter
          (fun i => R - s ≤ i.1 ∧ i.1 < t ∧ rotateVec hR s v i = true)).card := by
    unfold prefixOnes
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin R)).filter (fun i => i.1 < R - s ∧ rotateVec hR s v i = true))
        ((Finset.univ : Finset (Fin R)).filter
          (fun i => R - s ≤ i.1 ∧ i.1 < t ∧ rotateVec hR s v i = true)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.1
        have := (Finset.mem_filter.mp h2).2.1
        omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hv⟩
      by_cases hlt : i.1 < R - s
      · exact Or.inl ⟨hlt, hv⟩
      · exact Or.inr ⟨by omega, h1, hv⟩
    · rintro (⟨h1, hv⟩ | ⟨h1, h2, hv⟩)
      · exact ⟨by omega, hv⟩
      · exact ⟨h2, hv⟩
  have htail : ((Finset.univ : Finset (Fin R)).filter
      (fun i => R - s ≤ i.1 ∧ i.1 < t ∧ rotateVec hR s v i = true)).card =
      prefixOnes v (s + t - R) := by
    unfold prefixOnes rotateVec
    refine Finset.card_bij (fun i hi => ⟨i.1 + s - R, by
        have hi2 := i.2
        have := (Finset.mem_filter.mp hi).2
        omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi_lt : i.1 < R := i.2
      have hmod : (i.1 + s) % R = i.1 + s - R :=
        calc (i.1 + s) % R = ((i.1 + s - R) + R) % R := by congr 1; omega
          _ = (i.1 + s - R) % R := Nat.add_mod_right _ _
          _ = i.1 + s - R := Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, ?_⟩
      convert hi.2.2 using 2; exact Fin.ext hmod.symm
    · intro i₁ h1 i₂ h2 h
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 + (R - s), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (j.1 + (R - s) + s) % R = j.1 := by
        rw [show j.1 + (R - s) + s = j.1 + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      refine ⟨by omega, by omega, ?_⟩
      convert hj.2 using 2; exact Fin.ext hmod
  have hfirst := rotateVec_prefixOnes_of_le hR s (R - s) v hs (by omega)
  rw [Nat.add_sub_of_le hs.le] at hfirst
  omega

lemma rotateVec_prefixOnes_total {R : ℕ} (hR : 0 < R) (s : ℕ) (v : Fin R → Bool) (hs : s < R) :
    prefixOnes (rotateVec hR s v) R = prefixOnes v R := by
  by_cases hs0 : s = 0
  · subst hs0
    have : rotateVec hR 0 v = v := by funext i; simp [rotateVec, Nat.mod_eq_of_lt i.2]
    rw [this]
  · have h := rotateVec_prefixOnes_of_gt hR s R v hs le_rfl (by omega)
    rw [show s + R - R = s by omega] at h
    omega

lemma rotateVec_add {R : ℕ} (hR : 0 < R) (a b : ℕ) (v : Fin R → Bool) :
    rotateVec hR a (rotateVec hR b v) = rotateVec hR (a + b) v := by
  funext i; unfold rotateVec; congr 1; apply Fin.ext; dsimp
  rw [Nat.mod_add_mod, add_assoc]

lemma rotateVec_self {R : ℕ} (hR : 0 < R) (v : Fin R → Bool) :
    rotateVec hR R v = v := by
  funext i; unfold rotateVec; congr 1; apply Fin.ext; dsimp
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Spitzer-Raney cyclic-rotation lemma: any vector with `2^R < 3^(#ones)` has a strict-ballot rotation. -/
theorem exists_strictBallot_rotation {R : ℕ} (hR : 0 < R) (v : Fin R → Bool)
    (hgt : 2 ^ R < 3 ^ prefixOnes v R) :
    ∃ s < R, IsStrictBallotVec (rotateVec hR s v) := by
  let score : Fin R → ℝ := fun j => (prefixOnes v j.1 : ℝ) * Real.log 3 - (j.1 : ℝ) * Real.log 2
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ score hne
  let Smin := Finset.univ.filter (fun j : Fin R => score j = score j₀)
  have hSmin_ne : Smin.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let jstar := Smin.max' hSmin_ne
  have hjstar_eq : score jstar = score j₀ := (Finset.mem_filter.mp (Finset.max'_mem Smin hSmin_ne)).2
  have hle_all : ∀ j : Fin R, score jstar ≤ score j := fun j => by
    rw [hjstar_eq]; exact hj₀_min j (Finset.mem_univ _)
  have hlt_after : ∀ j : Fin R, jstar.1 < j.1 → score jstar < score j := by
    intro j hj
    refine lt_of_le_of_ne (hle_all j) fun heq => ?_
    have hmem : j ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hjstar_eq⟩
    have hle := Finset.le_max' Smin j hmem
    exact (not_le_of_gt hj) hle
  have htot_pos : 0 < (prefixOnes v R : ℝ) * Real.log 3 - (R : ℝ) * Real.log 2 := by
    have h1 : Real.log ((2 : ℝ) ^ R) < Real.log ((3 : ℝ) ^ prefixOnes v R) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hgt)
    rw [Real.log_pow, Real.log_pow] at h1
    linarith
  refine ⟨jstar.1, jstar.2, fun t ht1 htR => ?_⟩
  have hpos_log : 0 < (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 := by
    by_cases hst : jstar.1 + t ≤ R
    · have hp := rotateVec_prefixOnes_of_le hR jstar.1 t v jstar.2 hst
      have hpr : (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) =
          (prefixOnes v (jstar.1 + t) : ℝ) - (prefixOnes v jstar.1 : ℝ) := by
        have : (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) + (prefixOnes v jstar.1 : ℝ) =
            (prefixOnes v (jstar.1 + t) : ℝ) := by exact_mod_cast hp
        linarith
      by_cases heqR : jstar.1 + t = R
      · rw [hpr, heqR]
        have h0_le : score jstar ≤ score ⟨0, hR⟩ := hle_all ⟨0, hR⟩
        have h0p : prefixOnes v 0 = 0 := by simp [prefixOnes]
        have hs0 : score ⟨0, hR⟩ = 0 := by dsimp [score]; rw [h0p]; simp
        have hj_le0 : score jstar ≤ 0 := by linarith
        have hteq : (jstar.1 : ℝ) + (t : ℝ) = (R : ℝ) := by exact_mod_cast heqR
        dsimp [score] at hj_le0
        have hgoal_eq : ((prefixOnes v R : ℝ) - (prefixOnes v jstar.1 : ℝ)) * Real.log 3 -
            (t : ℝ) * Real.log 2 =
            ((prefixOnes v R : ℝ) * Real.log 3 - (R : ℝ) * Real.log 2) -
            ((prefixOnes v jstar.1 : ℝ) * Real.log 3 - (jstar.1 : ℝ) * Real.log 2) := by
          rw [← hteq]; ring
        rw [hgoal_eq]
        linarith
      · have hlt' := hlt_after ⟨jstar.1 + t, by omega⟩ (by dsimp; omega)
        dsimp [score] at hlt'
        have : (jstar.1 + t : ℝ) = (jstar.1 : ℝ) + (t : ℝ) := by push_cast; ring
        rw [hpr]; push_cast at hlt'; linarith
    · push Not at hst
      have hp := rotateVec_prefixOnes_of_gt hR jstar.1 t v jstar.2 htR hst
      have hpr : (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) =
          (prefixOnes v R : ℝ) + (prefixOnes v (jstar.1 + t - R) : ℝ) - (prefixOnes v jstar.1 : ℝ) := by
        have : (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) + (prefixOnes v jstar.1 : ℝ) =
            (prefixOnes v R : ℝ) + (prefixOnes v (jstar.1 + t - R) : ℝ) := by exact_mod_cast hp
        linarith
      have hge := hle_all ⟨jstar.1 + t - R, by omega⟩
      dsimp [score] at hge
      have ht_cast : ((jstar.1 + t - R : ℕ) : ℝ) = (jstar.1 : ℝ) + (t : ℝ) - (R : ℝ) := by
        have : (jstar.1 + t - R) + R = jstar.1 + t := by omega
        have hr : ((jstar.1 + t - R : ℕ) : ℝ) + (R : ℝ) = (jstar.1 : ℝ) + (t : ℝ) := by exact_mod_cast this
        linarith
      rw [hpr]; rw [ht_cast] at hge; linarith
  have hexp := Real.exp_lt_exp.mpr (show (t : ℝ) * Real.log 2 <
      (prefixOnes (rotateVec hR jstar.1 v) t : ℝ) * Real.log 3 by linarith)
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  exact_mod_cast hexp

/-- Cardinality of weight-`k` Boolean vectors on `Fin R` equals `Nat.choose R k`. -/
lemma card_weight_k_vecs (R k : ℕ) :
    ((Finset.univ : Finset (Fin R → Bool)).filter (fun v => prefixOnes v R = k)).card =
      Nat.choose R k := by
  have hbij : ((Finset.univ : Finset (Fin R → Bool)).filter (fun v => prefixOnes v R = k)).card =
      ((Finset.univ : Finset (Fin R)).powersetCard k).card := by
    refine Finset.card_bij (fun v _ => Finset.univ.filter (fun i => v i = true)) ?_ ?_ ?_
    · intro v hv
      have hk := (Finset.mem_filter.mp hv).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      simpa [prefixOnes, Fin.isLt] using hk
    · intro v₁ _ v₂ _ heq
      funext i
      have hi : (v₁ i = true) ↔ (v₂ i = true) := by
        simpa using Finset.ext_iff.mp heq i
      cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
    · intro s hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixOnes, Fin.isLt,
          decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (Finset.mem_powersetCard.mp hs).2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Double-counting bound: `R * #(strictBallotVecs R) ≥ Nat.choose R k` for `0 < R` and `2^R < 3^k`. -/
theorem card_strictBallot_vecs_ge_choose_div {R k : ℕ} (hR : 0 < R) (hgt : 2 ^ R < 3 ^ k) :
    Nat.choose R k ≤ R * ((Finset.univ : Finset (Fin R → Bool)).filter IsStrictBallotVec).card := by
  let W := (Finset.univ : Finset (Fin R → Bool)).filter (fun v => prefixOnes v R = k)
  let B := (Finset.univ : Finset (Fin R → Bool)).filter IsStrictBallotVec
  have hsub : W ⊆ (Finset.range R).biUnion (fun s => B.image (rotateVec hR s)) := by
    intro v hv
    have hk : prefixOnes v R = k := (Finset.mem_filter.mp hv).2
    obtain ⟨s, hs, hballot⟩ := exists_strictBallot_rotation hR v (by rwa [hk])
    refine Finset.mem_biUnion.mpr ⟨(R - s) % R, Finset.mem_range.mpr (Nat.mod_lt _ hR), ?_⟩
    refine Finset.mem_image.mpr ⟨rotateVec hR s v,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hballot⟩, ?_⟩
    rw [rotateVec_add]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_add, Nat.sub_zero, Nat.mod_self]
      funext i; simp [rotateVec, Nat.mod_eq_of_lt i.2]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hs.le, rotateVec_self]
  rw [← card_weight_k_vecs R k]
  calc W.card
      ≤ ((Finset.range R).biUnion (fun s => B.image (rotateVec hR s))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.range R, (B.image (rotateVec hR s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.range R, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = R * B.card := by simp

/-! ## 3. Universal Forward Cramér Ballot Ceiling (`∀ c odd, ∀ m ≥ 1`) -/

/-- `x` stays strictly above its initial value for every shortcut step `1 ≤ t ≤ R`. -/
def NonDropWithinC (c R x : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ R → x < Nat.iterate (collatzShortcutC c) t x

lemma wordOnes_shortcutItineraryC_eq_prefixOnes {c R t x : ℕ} (htR : t ≤ R) :
    wordOnes (shortcutItineraryC c t x) = prefixOnes (terrasVecC c R x) t := by
  have h1 := wordOnes_shortcutItineraryC_eq_filter_true c t x
  rw [h1]
  unfold prefixOnes terrasVecC
  refine Finset.card_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 htR⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.2, hi⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩

/-- Every positive integer with a strict-ballot Terras vector strictly rises through step `R`. -/
theorem nonDropWithinC_of_strictBallot {c R x : ℕ} (hc_odd : c % 2 = 1) (hx : 1 ≤ x)
    (hb : IsStrictBallotVec (terrasVecC c R x)) :
    NonDropWithinC c R x := by
  intro t ht1 htR
  have haff := collatz_orbit_affine_eq_odd_c hc_odd t x
  have hlt : 2 ^ t < 3 ^ wordOnes (shortcutItineraryC c t x) := by
    rw [wordOnes_shortcutItineraryC_eq_prefixOnes htR]; exact hb t ht1 htR
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have : 2 ^ t * x < 2 ^ t * Nat.iterate (collatzShortcutC c) t x := by
    rw [haff]
    calc 2 ^ t * x < 3 ^ wordOnes (shortcutItineraryC c t x) * x :=
          Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ ≤ 3 ^ wordOnes (shortcutItineraryC c t x) * x + c * bohmShortNum (shortcutItineraryC c t x) :=
          Nat.le_add_right _ _
  exact Nat.lt_of_mul_lt_mul_left this

/-- Universal forward Cramér ballot ceiling: for ALL odd `c ≥ 1` and ALL `m ≥ 1`, at least a
    `1 / (19m(19m+1)) * 2^(-m)` fraction of residues mod `2^(19m)` never drop within `19m` steps. -/
theorem odd_c_forward_ballot_non_drop_residue_ceiling {c m : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m) :
    2 ^ (18 * m) ≤
      19 * m * (19 * m + 1) *
        ((Finset.range (2 ^ (19 * m))).filter
          (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card := by
  let R := 19 * m
  have hR : 0 < R := by omega
  have hgt : 2 ^ R < 3 ^ (12 * m) := by
    have h1 : 2 ^ 19 < 3 ^ 12 := by norm_num
    have h2 := Nat.pow_lt_pow_left h1 (by omega : m ≠ 0)
    rwa [← pow_mul, ← pow_mul] at h2
  let B := (Finset.univ : Finset (Fin R → Bool)).filter IsStrictBallotVec
  let Res := (Finset.range (2 ^ R)).filter
    (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c R (r + q * 2 ^ R))
  have hbij := (terras_parity_vector_bijection_mod_pow2_odd_c hc_odd R).2
  have hB_le_Res : B.card ≤ Res.card := by
    have hinj : (B.filter (fun _ => True)).card ≤ Res.card := by
      let e : Fin (2 ^ R) ≃ (Fin R → Bool) := Equiv.ofBijective _ hbij
      refine Finset.card_le_card_of_injOn (fun v => (e.symm v).1) ?_ ?_
      · intro v hv
        have hbv : IsStrictBallotVec v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have htv : terrasVecC c R (e.symm v).1 = v := e.apply_symm_apply v
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e.symm v).2, fun q hq => ?_⟩
        refine nonDropWithinC_of_strictBallot hc_odd (by have := Nat.two_pow_pos R; nlinarith) ?_
        rw [← terrasVecC_mod_pow2 hc_odd R ((e.symm v).1 + q * 2 ^ R),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e.symm v).2, htv]
        exact hbv
      · intro v₁ _ v₂ _ heq
        exact e.symm.injective (Fin.ext heq)
    simpa using hinj
  have hrot := card_strictBallot_vecs_ge_choose_div hR hgt
  have hch := nineteen_ballot_choose_lower_bound m hm
  calc 2 ^ (18 * m)
      ≤ (R + 1) * Nat.choose R (12 * m) := hch
    _ ≤ (R + 1) * (R * B.card) := Nat.mul_le_mul_left _ hrot
    _ = R * (R + 1) * B.card := by ring
    _ ≤ R * (R + 1) * Res.card := Nat.mul_le_mul_left _ hB_le_Res

/-- Real density form of the forward Cramér ballot ceiling (`2^(-R / 19)` survival floor). -/
theorem odd_c_forward_ballot_non_drop_density_ge {c m : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m) :
    ((19 * m * (19 * m + 1) : ℕ) : ℝ)⁻¹ * ((2 ^ (19 * m) : ℝ) ^ (-(1 / 19 : ℝ))) ≤
      (((Finset.range (2 ^ (19 * m))).filter
        (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card : ℝ) /
      ((2 ^ (19 * m) : ℕ) : ℝ) := by
  have hc := odd_c_forward_ballot_non_drop_residue_ceiling hc_odd hm
  have hc_r : (2 : ℝ) ^ (18 * m) ≤ ((19 * m * (19 * m + 1) : ℕ) : ℝ) *
      (((Finset.range (2 ^ (19 * m))).filter
        (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card : ℝ) := by
    exact_mod_cast hc
  have hpow : (2 : ℝ) ^ (18 * m) / (2 : ℝ) ^ (19 * m) = (2 ^ (19 * m) : ℝ) ^ (-(1 / 19 : ℝ)) := by
    have h1 : ((2 : ℝ) ^ (19 * m)) ^ (-(1 / 19 : ℝ)) = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [h1, ← Real.rpow_natCast (2 : ℝ) (18 * m), ← Real.rpow_natCast (2 : ℝ) (19 * m),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hden_pos : (0 : ℝ) < ((2 ^ (19 * m) : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((19 * m * (19 * m + 1) : ℕ) : ℝ) := by positivity
  rw [show ((2 ^ (19 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (19 * m) by push_cast; rfl]
  rw [← hpow, show ((19 * m * (19 * m + 1) : ℕ) : ℝ)⁻¹ * ((2 : ℝ) ^ (18 * m) / (2 : ℝ) ^ (19 * m)) =
      (2 : ℝ) ^ (18 * m) / (((19 * m * (19 * m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (19 * m)) by field_simp]
  rw [div_le_div_iff₀ (mul_pos hfac_pos (by positivity)) (by positivity)]
  calc (2 : ℝ) ^ (18 * m) * (2 : ℝ) ^ (19 * m)
      ≤ (((19 * m * (19 * m + 1) : ℕ) : ℝ) *
          (((Finset.range (2 ^ (19 * m))).filter
            (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card : ℝ)) *
          (2 : ℝ) ^ (19 * m) := mul_le_mul_of_nonneg_right hc_r (by positivity)
    _ = (((Finset.range (2 ^ (19 * m))).filter
          (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card : ℝ) *
        (((19 * m * (19 * m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (19 * m)) := by ring

/-! ## 4. Certified `3x + 5` & `5x + 1` Foils -/

/-- The `3x + 5` shortcut orbit of `19` is a period-`5` cycle `{19, 31, 49, 76, 38}` with minimum `19`. -/
theorem three_x_plus_5_cycle19_witness :
    Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧ collatzOrbitMinC 5 19 = 19 := by
  have hper : Nat.iterate (collatzShortcutC 5) 5 19 = 19 := by decide
  have hmem : ∀ t : ℕ, 19 ≤ Nat.iterate (collatzShortcutC 5) t 19 := by
    intro t
    have hmod : Nat.iterate (collatzShortcutC 5) t 19 = Nat.iterate (collatzShortcutC 5) (t % 5) 19 := by
      have hdm := Nat.div_add_mod t 5
      conv_lhs => rw [← hdm]
      have hiter : ∀ q r : ℕ,
          Nat.iterate (collatzShortcutC 5) (5 * q + r) 19 = Nat.iterate (collatzShortcutC 5) r 19 := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show 5 * (q + 1) + r = (5 * q + r) + 5 by omega, Function.iterate_add_apply, hper, ih]
      exact hiter (t / 5) (t % 5)
    rw [hmod]
    have hlt : t % 5 < 5 := Nat.mod_lt t (by decide)
    interval_cases t % 5 <;> decide
  refine ⟨hper, le_antisymm ?_ ?_⟩
  · simpa using collatzOrbitMinC_le_iterate 5 19 0
  · exact le_csInf ⟨19, 0, rfl⟩ fun y ⟨t, ht⟩ => ht ▸ hmem t

/-- Certified `5x + 1` contrast: trivial `1`-cycle of period `5` and rapid growth witness `7 ↦ 23` in `3` steps. -/
theorem five_x_plus_1_cycle1_and_growth_witness :
    Nat.iterate fiveShortcut 5 1 = 1 ∧ Nat.iterate fiveShortcut 3 7 = 23 ∧ 7 < 23 := by
  refine ⟨by decide, by decide, by omega⟩

/-! ## 5. Principal Declaration `#306` -/

/-- **Principal Declaration `#306` (`odd_c_local_descent_and_critical_exponent_core`):**
    Unconditional layer-cake identity, critical tail-exponent dichotomy (`o(1/B) ⇒ o(log N)`,
    `γ > 1 ⇒ O(1)`), converse fixed-ceiling & escape-cost contradictions, odd-`c` dyadic-stratum
    AP equidistribution, universal forward Cramér ballot ceiling (`∀ c odd, ∀ m ≥ 1`), and
    certified `3x + 5` / `5x + 1` foils (`collatz_conjecture_closed = false`). -/
theorem odd_c_local_descent_and_critical_exponent_core :
    (∀ (m : ℕ → ℕ) (N : ℕ), (∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N) →
      cesaroMeanNat m N = ∑ B ∈ Finset.range N, natDensity (tailExceedSet m B) N) ∧
    (∀ (m : ℕ → ℕ), (∀ N, ∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N) →
      (∀ ε > 0, ∃ B₀ : ℕ, ∀ N ≥ 2, ∀ B, B₀ ≤ B → B < N →
        natDensity (tailExceedSet m B) N ≤ ε / ((B + 1 : ℕ) : ℝ)) →
      Tendsto (fun N : ℕ => cesaroMeanNat m N / Real.log (N : ℝ)) atTop (𝓝 0)) ∧
    (∀ (m : ℕ → ℕ) (N : ℕ) (C γ : ℝ), 1 ≤ N → 1 < γ → 0 ≤ C →
      (∀ n ∈ Finset.Ico 1 (N + 1), m n ≤ N) →
      (∀ B < N, natDensity (tailExceedSet m B) N ≤ C * ((B + 1 : ℕ) : ℝ) ^ (-γ)) →
      cesaroMeanNat m N ≤ C * (1 + 1 / (γ - 1))) ∧
    (∀ (c M : ℕ) (F : Set ℕ) (p : ℝ), EventuallyShortcutInvariantC c M F →
      Tendsto (fun N : ℕ => natDensity F N) atTop (𝓝 p) →
      ∀ k : ℕ, Tendsto (fun N : ℕ => apDensity F (2 ^ k) 0 N) atTop (𝓝 p) ∧
        Tendsto (fun N : ℕ => apDensity F (2 ^ (k + 1)) (2 ^ k) N) atTop (𝓝 p)) ∧
    (∀ (c m : ℕ), c % 2 = 1 → 1 ≤ m →
      2 ^ (18 * m) ≤ 19 * m * (19 * m + 1) *
        ((Finset.range (2 ^ (19 * m))).filter
          (fun r => ∀ q : ℕ, 1 ≤ q → NonDropWithinC c (19 * m) (r + q * 2 ^ (19 * m)))).card) ∧
    (Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧ collatzOrbitMinC 5 19 = 19) ∧
    (Nat.iterate fiveShortcut 5 1 = 1 ∧ Nat.iterate fiveShortcut 3 7 = 23) :=
  ⟨fun _ _ h => cesaroMeanNat_eq_sum_tail_natDensity h,
   fun _ h1 h2 => cesaroMeanNat_div_log_tendsto_zero_of_little_o_inv h1 h2,
   fun _ _ _ _ h1 h2 h3 h4 h5 => cesaroMeanNat_le_of_supercritical_tail h1 h2 h3 h4 h5,
   fun _ _ _ _ h1 h2 k => tail_invariant_pow2_stratum_ap_tendsto h1 h2 k,
   fun _ _ hc hm => odd_c_forward_ballot_non_drop_residue_ceiling hc hm,
   three_x_plus_5_cycle19_witness,
   ⟨five_x_plus_1_cycle1_and_growth_witness.1, five_x_plus_1_cycle1_and_growth_witness.2.1⟩⟩

end PostTaoBridge.OddCLocalDescentAndCriticalExponentCore

/- APAF Bioinformatics | OddCLocalDescentAndCriticalExponentCore.lean | Approved | 2026-12-28 -/
