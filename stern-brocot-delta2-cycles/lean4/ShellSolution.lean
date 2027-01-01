/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import CollatzAnalytic.FixedTotalShellFourRegimePhaseCore
import CollatzAnalytic.FixedTotalShellCrossTermAndProjectedMixingCore
import CollatzAnalytic.FixedTotalShellCoarseFibreTelescopingCore
import CollatzAnalytic.FixedTotalShellBilinearSelectedBlockCore

/-!
# Zero-`sorry` Solution Bridge for Fixed-Total Syracuse Shells (`ShellSolution`)

Proves every statement in the Mathlib-only contract `ShellChallenge.lean` by thin definitional
bridges to our kernel-verified `SB #763` to `SB #766` modules (`FixedTotalShell*`), with zero
`sorry`, zero `native_decide`, zero `maxHeartbeats` overrides, zero top-level `open Classical`,
and permitted axioms `[propext, Quot.sound, Classical.choice]`.

Note: `#print axioms` is intentionally omitted here; axiom auditing is run transiently via
`lake env lean --stdin` and by `lake comparator --config comparator_shell.json --paranoid`.
-/

namespace ShellChallenge

open scoped BigOperators

/-! ## Private Definitional Bridge Helpers -/

private lemma posComps_natRec_eq (n s : ℕ) :
    Nat.rec (motive := fun _ => ℕ → Finset (List ℕ))
      (fun s => if s = 0 then {[]} else ∅)
      (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
        (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩) n s =
      CollatzAnalytic.posComps n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold CollatzAnalytic.posComps
    refine Finset.biUnion_congr rfl fun a _ => ?_
    exact congrArg (Finset.map _) (ih (s - a))

private lemma shellWordRes_listRec_eq (p : ℕ) (c : ℤ) (w : List ℕ) :
    List.rec (motive := fun _ => ℕ) 0
      (fun a as acc =>
        ((((p : ℤ) * (acc : ℤ) + c) * (((p ^ (as.length + 1) + 1) / 2 : ℕ) : ℤ) ^ a).emod
          (p ^ (as.length + 1) : ℤ)).toNat) w =
      CollatzAnalytic.shellWordResNat p c w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change ((((p : ℤ) * _ + c) * _).emod _).toNat = _
    rw [ih]; rfl

private lemma headRes_listRec_eq (p : ℕ) (c : ℤ) (m : ℕ) (w : List ℕ) :
    List.rec (motive := fun _ => ℕ) 0
      (fun a _ acc =>
        ((((p : ℤ) * (acc : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod
          (p ^ m : ℤ)).toNat) w =
      CollatzAnalytic.headTruncWordResNat p c m w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change ((((p : ℤ) * _ + c) * _).emod _).toNat = _
    rw [ih]; rfl

private lemma shellCount_eq (p : ℕ) (c : ℤ) (n s r : ℕ) :
    ((Nat.rec (motive := fun _ => ℕ → Finset (List ℕ))
        (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩) n s).filter
      (fun w => List.rec (motive := fun _ => ℕ) 0
        (fun a as acc =>
          ((((p : ℤ) * (acc : ℤ) + c) * (((p ^ (as.length + 1) + 1) / 2 : ℕ) : ℤ) ^ a).emod
            (p ^ (as.length + 1) : ℤ)).toNat) w = r)).card =
      CollatzAnalytic.shellCountP p c n s r := by
  unfold CollatzAnalytic.shellCountP
  rw [posComps_natRec_eq]
  congr 1; ext w
  simp only [Finset.mem_filter, shellWordRes_listRec_eq]

private lemma shellProb_eq (p : ℕ) (c : ℤ) (n s r : ℕ) :
    (((Nat.rec (motive := fun _ => ℕ → Finset (List ℕ))
        (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩) n s).filter
      (fun w => List.rec (motive := fun _ => ℕ) 0
        (fun a as acc =>
          ((((p : ℤ) * (acc : ℤ) + c) * (((p ^ (as.length + 1) + 1) / 2 : ℕ) : ℤ) ^ a).emod
            (p ^ (as.length + 1) : ℤ)).toNat) w = r)).card : ℝ) /
      ((Nat.rec (motive := fun _ => ℕ → Finset (List ℕ))
        (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩) n s).card : ℝ) =
      CollatzAnalytic.shellProbP p c n s r := by
  unfold CollatzAnalytic.shellProbP
  rw [shellCount_eq, posComps_natRec_eq]

private lemma tiltedWord_eq (α : ℝ) (w : List ℕ) :
    (w.map (fun a : ℕ => ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(α * (a : ℝ))))).prod =
      CollatzAnalytic.tiltedWordWeight α w := rfl

private lemma mem_twoCoset_iff {p : ℕ} (hp : p.Prime) (c : ℤ) (r : ℕ) :
    r % p ∈ (Finset.range (orderOf (2 : ZMod p))).image
      (fun j => ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat) ↔
    (r : ZMod p) ∈ CollatzAnalytic.twoCosetModP p c := by
  unfold CollatzAnalytic.twoCosetModP
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, heq⟩
    refine ⟨j, hj, ?_⟩
    have hm1 : (((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat : ℤ) ≡ c * (2 : ℤ) ^ j [ZMOD (p : ℤ)] := by
      simpa [pow_one] using CollatzAnalytic.univP_emod_toNat_modEq hp 1 (c * (2 : ℤ) ^ j)
    rw [heq] at hm1
    have hrm : (r : ℤ) ≡ (r % p : ℕ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq r p).symm
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hrm.trans hm1)
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using hz.symm
  · rintro ⟨j, hj, heq⟩
    refine ⟨j, hj, ?_⟩
    have hcongr : c * (2 : ℤ) ^ j ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
      refine (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_
      simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using heq
    have hm1 : (((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat : ℤ) ≡ (r % p : ℕ) [ZMOD (p : ℤ)] := by
      have h0 : (((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat : ℤ) ≡ c * (2 : ℤ) ^ j [ZMOD (p : ℤ)] := by
        simpa [pow_one] using CollatzAnalytic.univP_emod_toNat_modEq hp 1 (c * (2 : ℤ) ^ j)
      exact h0.trans
        (hcongr.trans (Int.natCast_modEq_iff.mpr (Nat.mod_modEq r p).symm))
    have hlt1 : ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat < p := by
      simpa [pow_one] using CollatzAnalytic.emod_toNat_lt_pow hp 1 (c * (2 : ℤ) ^ j)
    have hlt2 : r % p < p := Nat.mod_lt r hp.pos
    have hnat : ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat ≡ r % p [MOD p] :=
      Int.natCast_modEq_iff.mp hm1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hnat

private lemma deadUnits_eq {p : ℕ} (hp : p.Prime) (c : ℤ) (n : ℕ) :
    (CollatzAnalytic.unitModPPow p n).filter
      (fun r => r % p ∉ (Finset.range (orderOf (2 : ZMod p))).image
        (fun j => ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat)) =
      CollatzAnalytic.deadCosetUnitsP p c n := by
  ext r
  simp only [CollatzAnalytic.deadCosetUnitsP, Finset.mem_filter, mem_twoCoset_iff hp c r]

private lemma chiGen_eq_chiPPow {p M m w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M)
    (hw : w ∈ CollatzAnalytic.unitModPPow p M) :
    (∑ j ∈ Finset.range ((p - 1) * p ^ (M - 1)),
      if (2 ^ j) % p ^ M = w then
        Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
          (((p - 1) * p ^ (M - 1) : ℕ) : ℂ))
      else 0) = CollatzAnalytic.chiPPow p M m w := by
  obtain ⟨hw_lt, hw_nd⟩ := (CollatzAnalytic.univP_mem_unitModPPow_iff hp).mp hw
  set j₀ := CollatzAnalytic.dlogPPow p M w
  have hj₀_lt : j₀ < (p - 1) * p ^ (M - 1) :=
    CollatzAnalytic.univP_dlogPPow_lt hp hp_odd hord hM hw_nd
  have hj₀_mod : (2 ^ j₀) % p ^ M = w := by
    have hc := CollatzAnalytic.univP_two_pow_dlogPPow hp hp_odd hord hM hw_nd
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hw_lt] using hc
  rw [Finset.sum_eq_single j₀]
  · simp only [hj₀_mod, ↓reduceIte]
    unfold CollatzAnalytic.chiPPow CollatzAnalytic.eZ
    push_cast; rfl
  · intro j hj hne
    have hif : ¬ ((2 ^ j) % p ^ M = w) := fun heq => by
      have hj_lt : j < (p - 1) * p ^ (M - 1) := Finset.mem_range.mp hj
      have hc : 2 ^ j ≡ w [MOD p ^ M] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hw_lt] using heq
      have hdm := CollatzAnalytic.univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord hM hw_nd hc
      have heq' : j₀ = j := by
        simpa [j₀, Nat.ModEq, Nat.mod_eq_of_lt hj₀_lt, Nat.mod_eq_of_lt hj_lt] using hdm
      exact hne heq'.symm
    simp [hif]
  · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot

private lemma two_mem_unitModPPow {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) :
    2 ∈ CollatzAnalytic.unitModPPow p M := by
  refine (CollatzAnalytic.univP_mem_unitModPPow_iff hp).mpr ⟨?_, CollatzAnalytic.univP_ndvd_two hp hp_odd⟩
  calc 2 < 3 := by decide
    _ ≤ p := by have := hp.two_le; omega
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ M := Nat.pow_le_pow_right hp.pos hM

private lemma p_mul_add_one_mod_mem_unitModPPow {p M z : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (p * z + 1) % p ^ (M + 1) ∈ CollatzAnalytic.unitModPPow p (M + 1) := by
  refine (CollatzAnalytic.univP_mem_unitModPPow_iff hp).mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos _), CollatzAnalytic.univP_ndvd_mod (by omega) fun hd =>
      hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p z)).mp hd)⟩

private lemma shellFour_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n)
    (c : ℤ) (s m : ℕ) :
    (∑ r ∈ CollatzAnalytic.unitModPPow p n,
      (CollatzAnalytic.shellProbP p c n s r : ℂ) *
        ∑ j ∈ Finset.range ((p - 1) * p ^ (n - 1)),
          if (2 ^ j) % p ^ n = r then
            Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
              (((p - 1) * p ^ (n - 1) : ℕ) : ℂ))
          else 0) = CollatzAnalytic.shellFourierP p c n s m := by
  unfold CollatzAnalytic.shellFourierP
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [chiGen_eq_chiPPow hp hp_odd hord hn hr]

private lemma liftFour_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n)
    (s_prev m : ℕ) :
    (∑ z ∈ CollatzAnalytic.unitModPPow p n,
      (CollatzAnalytic.shellProbP p 1 n s_prev z : ℂ) *
        ∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
          if (2 ^ j) % p ^ (n + 1) = (p * z + 1) % p ^ (n + 1) then
            Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
              (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ))
          else 0) = CollatzAnalytic.shellLiftFourierP p n s_prev m := by
  unfold CollatzAnalytic.shellLiftFourierP
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [chiGen_eq_chiPPow hp hp_odd hord (by omega : 1 ≤ n + 1)
    (p_mul_add_one_mod_mem_unitModPPow hp hn)]

private lemma projFour_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {m : ℕ} (hm : 1 ≤ m)
    (c : ℤ) (n s k : ℕ) :
    (∑ v ∈ CollatzAnalytic.unitModPPow p m,
      (CollatzAnalytic.shellModProjProbP p c n m s v : ℂ) *
        ∑ j ∈ Finset.range ((p - 1) * p ^ (m - 1)),
          if (2 ^ j) % p ^ m = v then
            Complex.exp (2 * Real.pi * Complex.I * ((k * j : ℕ) : ℂ) /
              (((p - 1) * p ^ (m - 1) : ℕ) : ℂ))
          else 0) = CollatzAnalytic.shellProjFourierP p c n m s k := by
  unfold CollatzAnalytic.shellProjFourierP
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [chiGen_eq_chiPPow hp hp_odd hord hm hv]

private lemma shellPrimL2_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (s : ℕ) :
    (∑ m ∈ CollatzAnalytic.primModesPPow p n,
      ‖∑ r ∈ CollatzAnalytic.unitModPPow p n,
        (CollatzAnalytic.shellProbP p c n s r : ℂ) *
          ∑ j ∈ Finset.range ((p - 1) * p ^ (n - 1)),
            if (2 ^ j) % p ^ n = r then
              Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                (((p - 1) * p ^ (n - 1) : ℕ) : ℂ))
            else 0‖ ^ 2) = CollatzAnalytic.shellPrimL2Sq p c n s :=
  Finset.sum_congr rfl fun m _ => by rw [shellFour_chiGen_eq hp hp_odd hord hn c s m]

private lemma shellDiagL2_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (∑ a ∈ Finset.Icc 1 (s - n),
      (CollatzAnalytic.shellStepWeight n s a) ^ 2 *
        ∑ m ∈ CollatzAnalytic.primModesPPow p (n + 1),
          ‖∑ z ∈ CollatzAnalytic.unitModPPow p n,
            (CollatzAnalytic.shellProbP p 1 n (s - a) z : ℂ) *
              ∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
                if (2 ^ j) % p ^ (n + 1) = (p * z + 1) % p ^ (n + 1) then
                  Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                    (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ))
                else 0‖ ^ 2) = CollatzAnalytic.shellDiagPrimL2Sq p n s :=
  Finset.sum_congr rfl fun a _ =>
    congrArg _ (Finset.sum_congr rfl fun m _ => by
      rw [liftFour_chiGen_eq hp hp_odd hord hn (s - a) m])

private lemma sameCosetCross_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (∑ ab ∈ CollatzAnalytic.sameCosetCrossPairs p n s,
      CollatzAnalytic.shellStepWeight n s ab.1 * CollatzAnalytic.shellStepWeight n s ab.2 *
        (∑ m ∈ CollatzAnalytic.primModesPPow p (n + 1),
          (starRingEnd ℂ (∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
            if (2 ^ j) % p ^ (n + 1) = 2 then
              Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ)) else 0)) ^ ab.1 *
          (∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
            if (2 ^ j) % p ^ (n + 1) = 2 then
              Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ)) else 0) ^ ab.2 *
          ((∑ z ∈ CollatzAnalytic.unitModPPow p n,
              (CollatzAnalytic.shellProbP p 1 n (s - ab.1) z : ℂ) *
                ∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
                  if (2 ^ j) % p ^ (n + 1) = (p * z + 1) % p ^ (n + 1) then
                    Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                      (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ)) else 0) *
            starRingEnd ℂ (∑ z ∈ CollatzAnalytic.unitModPPow p n,
              (CollatzAnalytic.shellProbP p 1 n (s - ab.2) z : ℂ) *
                ∑ j ∈ Finset.range ((p - 1) * p ^ (n + 1 - 1)),
                  if (2 ^ j) % p ^ (n + 1) = (p * z + 1) % p ^ (n + 1) then
                    Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) /
                      (((p - 1) * p ^ (n + 1 - 1) : ℕ) : ℂ)) else 0))).re) =
      CollatzAnalytic.shellPrimL2SqSameCosetCross p 1 n s :=
  Finset.sum_congr rfl fun ab _ =>
    congrArg (CollatzAnalytic.shellStepWeight n s ab.1 *
        CollatzAnalytic.shellStepWeight n s ab.2 * ·)
      (congrArg Complex.re
        (Finset.sum_congr rfl fun m _ => by
          rw [chiGen_eq_chiPPow hp hp_odd hord (by omega : 1 ≤ n + 1)
                (two_mem_unitModPPow hp hp_odd (by omega : 1 ≤ n + 1)),
              liftFour_chiGen_eq hp hp_odd hord hn (s - ab.1) m,
              liftFour_chiGen_eq hp hp_odd hord hn (s - ab.2) m]))

private lemma projLevelL2_chiGen_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) {j : ℕ} (hj : 1 ≤ j) (c : ℤ) (n s : ℕ) :
    (∑ k ∈ CollatzAnalytic.primModesPPow p j,
      ‖∑ v ∈ CollatzAnalytic.unitModPPow p j,
        (CollatzAnalytic.shellModProjProbP p c n j s v : ℂ) *
          ∑ j' ∈ Finset.range ((p - 1) * p ^ (j - 1)),
            if (2 ^ j') % p ^ j = v then
              Complex.exp (2 * Real.pi * Complex.I * ((k * j' : ℕ) : ℂ) /
                (((p - 1) * p ^ (j - 1) : ℕ) : ℂ))
            else 0‖ ^ 2) = CollatzAnalytic.shellProjPrimL2SqAtLevel p c n j s :=
  Finset.sum_congr rfl fun k _ => by rw [projFour_chiGen_eq hp hp_odd hord hj c n s k]

private lemma leg7_eq_legendreChar7 {r : ℕ} (hr : ¬ (7 ∣ r)) :
    (if r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4 then (1 : ℂ) else -1) =
      CollatzAnalytic.legendreChar7 (CollatzAnalytic.toUnitZModP (by decide) r hr) := by
  change _ = if (CollatzAnalytic.toUnitZModP (by decide) r hr) ^ 3 = 1 then (1 : ℂ) else -1
  have hlt : r % 7 < 7 := Nat.mod_lt r (by decide)
  have hnz : r % 7 ≠ 0 := fun h0 => hr (Nat.dvd_of_mod_eq_zero h0)
  have hpow : (CollatzAnalytic.toUnitZModP (by decide) r hr) ^ 3 = 1 ↔
      ((r % 7) ^ 3) % 7 = 1 := by
    constructor
    · intro h
      have hv : ((r : ZMod 7) ^ 3) = 1 := by
        simpa [CollatzAnalytic.toUnitZModP] using congrArg Units.val h
      have hcast : ((r ^ 3 : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) := by simpa using hv
      have hmod : r ^ 3 ≡ 1 [MOD 7] := (ZMod.natCast_eq_natCast_iff _ _ 7).mp hcast
      simpa [Nat.ModEq, Nat.pow_mod] using hmod
    · intro h
      apply Units.ext
      have hmod : r ^ 3 ≡ 1 [MOD 7] := by simpa [Nat.ModEq, Nat.pow_mod] using h
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ 7).mpr hmod
      simpa [CollatzAnalytic.toUnitZModP] using hcast
  have hcond : (r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) ↔ ((r % 7) ^ 3) % 7 = 1 := by
    interval_cases h : r % 7 <;> decide
  simp only [hpow, hcond]

private lemma zmodChar_to_unitHom {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (χ : ZMod p → ℂ) (hχ2 : χ 2 = 1) (hmul : ∀ x y : ZMod p, χ (x * y) = χ x * χ y)
    (hnorm : ∀ x : ZMod p, x ≠ 0 → ‖χ x‖ = 1) :
    ∃ χu : (ZMod p)ˣ →* ℂ,
      χu (CollatzAnalytic.twoUnitModP hp hp_odd) = 1 ∧
      (∀ u : (ZMod p)ˣ, ‖χu u‖ = 1) ∧
      (∀ (r : ℕ) (hr : ¬ (p ∣ r)), χu (CollatzAnalytic.toUnitZModP hp r hr) = χ (r : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : χ 1 = 1 := by
    have hmul1 : χ 1 = χ 1 * χ 1 := by simpa using hmul 1 1
    have hne : χ 1 ≠ 0 := fun h0 => by
      have hn := hnorm 1 one_ne_zero
      rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_left_cancel₀ hne (by simpa using hmul1.symm)
  let χu : (ZMod p)ˣ →* ℂ := {
    toFun := fun u => χ (u : ZMod p)
    map_one' := h1
    map_mul' := fun a b => hmul a b
  }
  refine ⟨χu, hχ2, fun u => hnorm u (Units.ne_zero u), fun r hr => rfl⟩

/-! ## Headline Theorem Bridges (Verbatim Headers Matching `ShellChallenge.lean`) -/

/-- **Theorem 1 (`SB #763`, Zero-Jacobian Fixed-Total Shell Disintegration & Floor Transfer):** -/
theorem fixed_total_shell_zero_jacobian_disintegration_and_floor_transfer :
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let tiltedLetter : ℝ → ℕ → ℝ := fun α a =>
      ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-(α * (a : ℝ)))
    let tiltedWord : ℝ → List ℕ → ℝ := fun α w => (w.map (tiltedLetter α)).prod
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ := fun p c α n r =>
      ∑' k : ℕ, negBinom α n (n + k) * shellProb p c n (n + k) r
    (∀ (α : ℝ) (n s : ℕ) (w : List ℕ), w ∈ posComps n s →
      tiltedWord α w = ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (n S : ℕ) (_hn : 1 ≤ n) (r : ℕ),
      ∑ s ∈ Finset.Icc n S,
        ∑ w ∈ @Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
            (fun _ => Nat.decEq _ _) (posComps n s), tiltedWord α w =
      ∑ s ∈ Finset.Icc n S, negBinom α n s * shellProb p c n s r) ∧
    (∀ (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : 1 ≤ n),
      HasSum (fun k : ℕ => negBinom α n (n + k)) 1) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : 1 ≤ n) (r : ℕ),
      HasSum (fun k : ℕ => negBinom α n (n + k) * shellProb p c n (n + k) r)
        (tiltedLaw p c α n r) ∧
      (∀ (δ ℓ : ℝ) (W : Finset ℕ), 0 ≤ ℓ →
        δ ≤ ∑ k ∈ W, negBinom α n (n + k) →
        (∀ k ∈ W, ℓ ≤ (p : ℝ) ^ n * shellProb p c n (n + k) r) →
        δ * ℓ ≤ (p : ℝ) ^ n * tiltedLaw p c α n r)) := by
  dsimp only
  simp_rw [posComps_natRec_eq, shellWordRes_listRec_eq]
  have hprob : ∀ p c n s r,
      (((CollatzAnalytic.posComps n s).filter
        (fun w => CollatzAnalytic.shellWordResNat p c w = r)).card : ℝ) /
        ((CollatzAnalytic.posComps n s).card : ℝ) =
      CollatzAnalytic.shellProbP p c n s r := fun _ _ _ _ _ => rfl
  simp_rw [hprob]
  refine ⟨fun α n s w hw => CollatzAnalytic.tiltedWordWeight_const_on_shell hw,
    fun p c α n S hn r => CollatzAnalytic.fixed_total_shell_finite_mixture_decomp hn r,
    fun α hα n hn => CollatzAnalytic.hasSum_negBinomShellWeight hα n hn,
    fun p c α hα n hn r =>
      CollatzAnalytic.sb763_fixed_total_shell_dead_coset_and_anticluster_core.1 p c α hα n hn r⟩

/-- **Theorem 2 (`SB #763`, Universal Non-Primitive-Root Dead-Coset Vanishing & Locking):** -/
theorem non_primitive_root_dead_coset_vanishing_and_char_locking :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℝ := fun p c α n r =>
      ∑' k : ℕ, negBinom α n (n + k) * shellProb p c n (n + k) r
    let twoCoset : ℕ → ℤ → Finset ℕ := fun p c =>
      (Finset.range (orderOf (2 : ZMod p))).image
        (fun j => ((c * (2 : ℤ) ^ j).emod (p : ℤ)).toNat)
    let deadUnits : ℕ → ℤ → ℕ → Finset ℕ := fun p c n =>
      (unitMod p n).filter (fun r => r % p ∉ twoCoset p c)
    let leg7 : ℕ → ℂ := fun r =>
      if r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4 then 1 else -1
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod p) < p - 1 →
      ∀ (c : ℤ) (n s : ℕ), 1 ≤ n →
        phiP p n ≤ 2 * (deadUnits p c n).card ∧
        ∃ r ∈ unitMod p n,
          shellCount p c n s r = 0 ∧ shellProb p c n s r = 0 ∧
          (p : ℝ) ^ n * shellProb p c n s r = 0 ∧
          ∀ α : ℝ, tiltedLaw p c α n r = 0) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (χ : ZMod p → ℂ), χ 2 = 1 → (∀ x y : ZMod p, χ (x * y) = χ x * χ y) →
        (∀ x : ZMod p, x ≠ 0 → ‖χ x‖ = 1) →
        ∀ (n s : ℕ), 1 ≤ n → n ≤ s →
          ‖∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * χ (r : ZMod p)‖ = 1) ∧
    ((∀ (c : ℤ) (n s : ℕ), 1 ≤ n → n ≤ s → ¬ ((7 : ℤ) ∣ c) →
        phiP 7 n ≤ 2 * (deadUnits 7 c n).card ∧
        ‖∑ r ∈ unitMod 7 n, (shellProb 7 c n s r : ℂ) * leg7 r‖ = 1) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiP 17 n ≤ 2 * (deadUnits 17 c n).card ∧
        ∃ r ∈ unitMod 17 n, shellCount 17 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiP 23 n ≤ 2 * (deadUnits 23 c n).card ∧
        ∃ r ∈ unitMod 23 n, shellCount 23 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → 25 * 31 ^ (n - 1) ≤ (deadUnits 31 c n).card ∧
        ∃ r ∈ unitMod 31 n, shellCount 31 c n s r = 0)) := by
  dsimp only
  simp_rw [shellProb_eq, shellCount_eq]
  have h2 := CollatzAnalytic.sb763_fixed_total_shell_dead_coset_and_anticluster_core.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp_odd hnot c n s hn
    rw [show (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p) =
        CollatzAnalytic.unitModPPow p n from rfl, deadUnits_eq hp c n]
    exact h2.1 p hp hp_odd hnot c n s hn
  · intro p hp hp_odd c hc χ hχ2 hmul hnorm n s hn hns
    obtain ⟨χu, hχu2, hχun, hχueq⟩ := zmodChar_to_unitHom hp hp_odd χ hχ2 hmul hnorm
    have hsum : (∑ r ∈ CollatzAnalytic.unitModPPow p n,
        (CollatzAnalytic.shellProbP p c n s r : ℂ) * χ (r : ZMod p)) =
      ∑ r ∈ CollatzAnalytic.unitModPPow p n,
        if hr : ¬ (p ∣ r) then (CollatzAnalytic.shellProbP p c n s r : ℂ) *
          χu (CollatzAnalytic.toUnitZModP hp r hr) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_nd : ¬ (p ∣ r) := ((CollatzAnalytic.univP_mem_unitModPPow_iff hp).mp hr).2
      rw [dite_eq_left hr_nd, hχueq r hr_nd]
    rw [show (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p) =
        CollatzAnalytic.unitModPPow p n from rfl, hsum]
    exact CollatzAnalytic.non_primitive_root_shell_char_norm_eq_one hp hp_odd hc χu hχu2 hχun hn hns
  · intro c n s hn hns hc
    rw [show (Finset.range (7 ^ n)).filter (fun r => Nat.Coprime r 7) =
        CollatzAnalytic.unitModPPow 7 n from rfl, deadUnits_eq (by decide) c n]
    have hw := h2.2.1 c n s hn hns hc
    refine ⟨hw.1, ?_⟩
    have hsum : (∑ r ∈ CollatzAnalytic.unitModPPow 7 n,
        (CollatzAnalytic.shellProbP 7 c n s r : ℂ) *
          (if r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4 then 1 else -1)) =
      ∑ r ∈ CollatzAnalytic.unitModPPow 7 n,
        if hr : ¬ (7 ∣ r) then (CollatzAnalytic.shellProbP 7 c n s r : ℂ) *
          CollatzAnalytic.legendreChar7 (CollatzAnalytic.toUnitZModP (by decide) r hr) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_nd : ¬ (7 ∣ r) := ((CollatzAnalytic.univP_mem_unitModPPow_iff (by decide)).mp hr).2
      rw [dite_eq_left hr_nd, leg7_eq_legendreChar7 hr_nd]
    rw [hsum]; exact hw.2
  · intro c n s hn
    rw [show (Finset.range (17 ^ n)).filter (fun r => Nat.Coprime r 17) =
        CollatzAnalytic.unitModPPow 17 n from rfl, deadUnits_eq (by decide) c n]
    exact h2.2.2.1 c n s hn
  · intro c n s hn
    rw [show (Finset.range (23 ^ n)).filter (fun r => Nat.Coprime r 23) =
        CollatzAnalytic.unitModPPow 23 n from rfl, deadUnits_eq (by decide) c n]
    exact h2.2.2.2.1 c n s hn
  · intro c n s hn
    rw [show (Finset.range (31 ^ n)).filter (fun r => Nat.Coprime r 31) =
        CollatzAnalytic.unitModPPow 31 n from rfl, deadUnits_eq (by decide) c n]
    exact h2.2.2.2.2 c n s hn

/-- **Theorem 3 (`SB #763`, `n = 2` Sub-Poissonian Anti-Clustering, Short-Excess Identity,
& Four-Regime Exponential Discrimination):** -/
theorem shell_n2_anticlustering_short_excess_and_four_regime_discrimination :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let shellFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℂ := fun p c n s m =>
      ∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * chiGen p n m r
    let shellPrimL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      ∑ m ∈ primModes p n, ‖shellFour p c n s m‖ ^ 2
    let shellFullL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      (phiP p n : ℝ) * ∑ r ∈ unitMod p n, (shellProb p c n s r) ^ 2
    let shellRandL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ((p - 1 : ℝ) ^ 2 * (p : ℝ) ^ (n - 2)) / (Nat.choose (s - 1) (n - 1) : ℝ)
    let stepWt : ℕ → ℕ → ℕ → ℝ := fun n s a =>
      (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ)
    let liftFour : ℕ → ℕ → ℕ → ℕ → ℂ := fun p n s_prev m =>
      ∑ z ∈ unitMod p n,
        (shellProb p 1 n s_prev z : ℂ) * chiGen p (n + 1) m ((p * z + 1) % p ^ (n + 1))
    let shellDiagL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ a ∈ Finset.Icc 1 (s - n),
        (stepWt n s a) ^ 2 * ∑ m ∈ primModes p (n + 1), ‖liftFour p n (s - a) m‖ ^ 2
    ((∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
        ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (s : ℕ), 2 ≤ s →
          shellPrimL2 p c 2 s ≤ shellRandL2 p 2 s ∧
          (shellPrimL2 p c 2 s < shellRandL2 p 2 s ↔ p + 1 ≤ s) ∧
          (∀ m ≥ 1, shellPrimL2 p c 2 (m * p * (p - 1) + 1) = 0) ∧
          shellPrimL2 p c 2 s ≤ ((p : ℝ) * (p - 1 : ℝ)) ^ 2 / (4 * ((s - 1 : ℝ) ^ 2))) ∧
      (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
       orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1))) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
        (∀ n ≥ 2, ∀ s ≥ n + 1,
          shellDiagL2 p n s / shellRandL2 p (n + 1) s =
            ∑ a ∈ Finset.Icc 1 (s - n),
              stepWt n s a * (shellPrimL2 p c n (s - a) / shellRandL2 p n (s - a))) ∧
        (∀ n ≥ 2, ∀ s, n ≤ s → s - n < p - 1 → shellPrimL2 p c n s = shellRandL2 p n s)) ∧
    ((Filter.Tendsto (fun n : ℕ => shellRandL2 3 n (2 * n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => shellRandL2 3 n (3 * n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ => shellRandL2 5 (4 * k) (11 * k)) Filter.atTop (nhds 0)) ∧
     ((∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) →
        Filter.Tendsto (fun n : ℕ => shellFullL2 5 c n (2 * n)) Filter.atTop Filter.atTop ∧
        ∀ n ≥ 1, ∃ r ∈ unitMod 5 n, shellCount 5 c n (2 * n) r = 0) ∧
      (∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
        Filter.Tendsto (fun k : ℕ => shellFullL2 3 c (3 * k) (4 * k)) Filter.atTop Filter.atTop ∧
        ∀ k ≥ 1, ∃ r ∈ unitMod 3 (3 * k), shellCount 3 c (3 * k) (4 * k) r = 0))) := by
  intro phiP unitMod primModes _ _ _ shellCount shellProb chiGen shellFour shellPrimL2
    shellFullL2 shellRandL2 stepWt liftFour shellDiagL2
  have hprob : ∀ p c n s r, shellProb p c n s r = CollatzAnalytic.shellProbP p c n s r :=
    shellProb_eq
  have hcnt : ∀ p c n s r, shellCount p c n s r = CollatzAnalytic.shellCountP p c n s r :=
    shellCount_eq
  dsimp only [shellPrimL2, shellFour, shellFullL2, shellDiagL2, liftFour,
    phiP, unitMod, primModes, chiGen, shellRandL2, stepWt]
  simp_rw [hprob, hcnt]
  have hum : ∀ p n, (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p) =
      CollatzAnalytic.unitModPPow p n := fun _ _ => rfl
  have hpm : ∀ p n, (Finset.range ((p - 1) * p ^ (n - 1))).filter (fun m => ¬ (p ∣ m)) =
      CollatzAnalytic.primModesPPow p n := fun _ _ => rfl
  have hsw : ∀ n s a, (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ) =
      CollatzAnalytic.shellStepWeight n s a := fun _ _ _ => rfl
  simp_rw [hum, hpm, hsw]
  have h := CollatzAnalytic.sb763_fixed_total_shell_dead_coset_and_anticluster_core
  refine ⟨⟨fun p hp hp_odd hord c hc s hs => ?_, h.2.2.1.2⟩,
    fun p hp hp_odd hord c hc => ⟨fun n hn s hns => ?_, fun n hn s hns hex => ?_⟩, h.2.2.2.2⟩
  · simp_rw [shellPrimL2_chiGen_eq hp hp_odd hord (by decide : 1 ≤ 2) c]
    exact h.2.2.1.1 p hp hp_odd hord c hc s hs
  · rw [shellDiagL2_chiGen_eq hp hp_odd hord (by omega : 1 ≤ n) s]
    simp_rw [shellPrimL2_chiGen_eq hp hp_odd hord (by omega : 1 ≤ n) c]
    exact (h.2.2.2.1 p hp hp_odd hord c hc).1 n hn s hns
  · rw [shellPrimL2_chiGen_eq hp hp_odd hord (by omega : 1 ≤ n) c s]
    exact (h.2.2.2.1 p hp hp_odd hord c hc).2 n hn s hns hex

/-- **Theorem 4 (`SB #764`--`#765`, All-`n` Same-Coset Cross-Term Decomposition, `n = 3`
Ramanujan Lift-Hit Sign Dichotomy, & Projected `m ≤ n` Parseval Mixing):** -/
theorem shell_same_coset_cross_ramanujan_sign_and_projected_mixing :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let shellProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n s r =>
      (shellCount p c n s r : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let shellFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℂ := fun p c n s m =>
      ∑ r ∈ unitMod p n, (shellProb p c n s r : ℂ) * chiGen p n m r
    let shellPrimL2 : ℕ → ℤ → ℕ → ℕ → ℝ := fun p c n s =>
      ∑ m ∈ primModes p n, ‖shellFour p c n s m‖ ^ 2
    let stepWt : ℕ → ℕ → ℕ → ℝ := fun n s a =>
      (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ)
    let liftFour : ℕ → ℕ → ℕ → ℕ → ℂ := fun p n s_prev m =>
      ∑ z ∈ unitMod p n,
        (shellProb p 1 n s_prev z : ℂ) * chiGen p (n + 1) m ((p * z + 1) % p ^ (n + 1))
    let shellDiagL2 : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ a ∈ Finset.Icc 1 (s - n),
        (stepWt n s a) ^ 2 * ∑ m ∈ primModes p (n + 1), ‖liftFour p n (s - a) m‖ ^ 2
    let crossPairs : ℕ → ℕ → ℕ → Finset (ℕ × ℕ) := fun p n s =>
      ((Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n))).filter
        (fun ab => ab.1 ≠ ab.2 ∧ (p - 1 : ℤ) ∣ (ab.2 : ℤ) - ab.1)
    let sameCosetCross : ℕ → ℕ → ℕ → ℝ := fun p n s =>
      ∑ ab ∈ crossPairs p n s,
        stepWt n s ab.1 * stepWt n s ab.2 *
          (∑ m ∈ primModes p (n + 1),
            (starRingEnd ℂ (chiGen p (n + 1) m 2)) ^ ab.1 *
              (chiGen p (n + 1) m 2) ^ ab.2 *
              (liftFour p n (s - ab.1) m * starRingEnd ℂ (liftFour p n (s - ab.2) m))).re
    let n2Lift : ℕ → ℕ → ℕ → ℕ := fun p s_prev j =>
      let inv2 := (p ^ 2 + 1) / 2
      p * ((p * inv2 ^ s_prev + inv2 ^ j) % p ^ 2) + 1
    let posHits : ℕ → ℕ → ℕ := fun p s =>
      ∑ ab ∈ crossPairs p 2 s, ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
        ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
          if 2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
             2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 3] then 1 else 0
    let negHits : ℕ → ℕ → ℕ := fun p s =>
      ∑ ab ∈ crossPairs p 2 s, ∑ j₁ ∈ Finset.Icc 1 (s - ab.1 - 1),
        ∑ j₂ ∈ Finset.Icc 1 (s - ab.2 - 1),
          if ¬ (2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
                2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 3]) ∧
             (2 ^ ab.2 * n2Lift p (s - ab.1) j₁ ≡
              2 ^ ab.1 * n2Lift p (s - ab.2) j₂ [MOD p ^ 2]) then 1 else 0
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let projFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p c n m s k =>
      ∑ v ∈ unitMod p m, (projProb p c n m s v : ℂ) * chiGen p m k v
    let projExcess : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      (phiP p m : ℝ) * ∑ v ∈ unitMod p m, (projProb p c n m s v - 1 / (phiP p m : ℝ)) ^ 2
    let projLevelL2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n j s =>
      ∑ k ∈ primModes p j, ‖projFour p c n j s k‖ ^ 2
    let projL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      ∑ v ∈ unitMod p m, |projProb p c n m s v - 1 / (phiP p m : ℝ)|
    let negBinom : ℝ → ℕ → ℕ → ℝ := fun α n s =>
      (Nat.choose (s - 1) (n - 1) : ℝ) * ((2 : ℝ) ^ α - 1) ^ n * (2 : ℝ) ^ (-(α * (s : ℝ)))
    let tiltedProjLaw : ℕ → ℤ → ℝ → ℕ → ℕ → ℕ → ℝ := fun p c α n m v =>
      ∑' k : ℕ, negBinom α n (n + k) * projProb p c n m (n + k) v
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n s : ℕ), 1 ≤ n → n + 1 ≤ s →
        shellPrimL2 p c (n + 1) s = shellDiagL2 p n s + sameCosetCross p n s ∧
        (s - (n + 1) < p - 1 → sameCosetCross p n s = 0)) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (s : ℕ), 3 ≤ s →
        sameCosetCross p 2 s =
          ((p * (p - 1) : ℕ) : ℝ) / ((Nat.choose (s - 1) 2 : ℝ) ^ 2) *
            (((p - 1 : ℕ) : ℝ) * (posHits p s : ℝ) - (negHits p s : ℝ)) ∧
        (0 < sameCosetCross p 2 s ↔ negHits p s < (p - 1) * posHits p s)) ∧
    (sameCosetCross 3 2 5 = -(1 / 3 : ℝ) ∧
      sameCosetCross 3 2 7 = -(16 / 75 : ℝ) ∧
      sameCosetCross 5 2 7 = 0 ∧
      sameCosetCross 5 2 8 = -(40 / 441 : ℝ) ∧
      0 < sameCosetCross 5 2 9) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m s : ℕ), 1 ≤ m → m ≤ n → n ≤ s →
        projExcess p c n m s = ∑ j ∈ Finset.Icc 1 m, projLevelL2 p c n j s ∧
        projL1 p c n m s ≤ Real.sqrt (projExcess p c n m s) ∧
        (∀ v ∈ unitMod p m,
          1 - Real.sqrt (phiP p m : ℝ) * Real.sqrt (projExcess p c n m s) ≤
            (phiP p m : ℝ) * projProb p c n m s v)) ∧
    ((∀ (p : ℕ) (c : ℤ) (α δ ℓ : ℝ), 0 < α → 0 ≤ ℓ →
        ∀ (n m : ℕ), 1 ≤ n → ∀ (v : ℕ) (W : Finset ℕ),
          δ ≤ ∑ k ∈ W, negBinom α n (n + k) →
          (∀ k ∈ W, ℓ ≤ (phiP p m : ℝ) * projProb p c n m (n + k) v) →
          δ * ℓ ≤ (phiP p m : ℝ) * tiltedProjLaw p c α n m v) ∧
      (1 / 4 : ℝ) ≤ (phiP 3 1 : ℝ) * tiltedProjLaw 3 1 1 2 1 1) := by
  intro phiP unitMod primModes posComps _ _ shellCount shellProb chiGen shellFour shellPrimL2
    stepWt liftFour shellDiagL2 crossPairs sameCosetCross n2Lift posHits negHits projProb projFour
    projExcess projLevelL2 projL1 negBinom tiltedProjLaw
  have hprob : ∀ p c n s r, shellProb p c n s r = CollatzAnalytic.shellProbP p c n s r :=
    shellProb_eq
  have hcnt : ∀ p c n s r, shellCount p c n s r = CollatzAnalytic.shellCountP p c n s r :=
    shellCount_eq
  have hpc : ∀ n s, posComps n s = CollatzAnalytic.posComps n s := posComps_natRec_eq
  dsimp only [shellPrimL2, shellFour, shellDiagL2, sameCosetCross, liftFour,
    projExcess, projLevelL2, projFour, projL1, tiltedProjLaw, projProb,
    phiP, unitMod, primModes, chiGen, stepWt, crossPairs, n2Lift, posHits, negHits, negBinom]
  simp_rw [hprob, hcnt, hpc]
  have hum : ∀ p n, (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p) =
      CollatzAnalytic.unitModPPow p n := fun _ _ => rfl
  have hpm : ∀ p n, (Finset.range ((p - 1) * p ^ (n - 1))).filter (fun m => ¬ (p ∣ m)) =
      CollatzAnalytic.primModesPPow p n := fun _ _ => rfl
  have hsw : ∀ n s a, (Nat.choose (s - a - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) n : ℝ) =
      CollatzAnalytic.shellStepWeight n s a := fun _ _ _ => rfl
  have hcp : ∀ (p n s : ℕ),
      ((Finset.Icc 1 (s - n)) ×ˢ (Finset.Icc 1 (s - n))).filter
        (fun ab => ab.1 ≠ ab.2 ∧ (p - 1 : ℤ) ∣ (ab.2 : ℤ) - ab.1) =
      CollatzAnalytic.sameCosetCrossPairs p n s := fun _ _ _ => rfl
  have hproj : ∀ p c n m s v,
      ((∑ r ∈ (CollatzAnalytic.unitModPPow p n).filter (fun r => r % p ^ m = v),
          CollatzAnalytic.shellCountP p c n s r : ℕ) : ℝ) /
        ((CollatzAnalytic.posComps n s).card : ℝ) =
      CollatzAnalytic.shellModProjProbP p c n m s v := fun _ _ _ _ _ _ => rfl
  simp_rw [hum, hpm, hsw, hcp, hproj]
  have h64 := CollatzAnalytic.sb764_fixed_total_shell_cross_term_and_projected_mixing_core
  have h65 := CollatzAnalytic.sb765_fixed_total_shell_coarse_fibre_telescoping_core
  have hord3 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := CollatzAnalytic.orderOf_two_zmod_nine
  have hord5 : orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) :=
    CollatzAnalytic.orderOf_two_zmod_twentyfive
  have ⟨_, _, h5_8, _, _, h5_9, _⟩ := CollatzAnalytic.shellPrimL2SqSameCosetCross_p5_n2_s8_s9 1
  refine ⟨?_, ?_, ?_, ?_, ⟨h64.2.2.2.2.1, h64.2.2.2.2.2.2.2⟩⟩
  · intro p hp hp_odd hord c hc n s hn hns
    have hh := h64.1 p hp hp_odd hord c hc n s hn hns
    rw [shellPrimL2_chiGen_eq hp hp_odd hord (by omega : 1 ≤ n + 1) c s,
      shellDiagL2_chiGen_eq hp hp_odd hord hn s,
      sameCosetCross_chiGen_eq hp hp_odd hord hn s]
    exact ⟨hh.1, fun hex => by simpa [hh.2.1] using hh.2.2 hex⟩
  · intro p hp hp_odd hord s hs
    rw [sameCosetCross_chiGen_eq hp hp_odd hord (by decide : 1 ≤ 2) s]
    exact h65.2.2.1 p hp hp_odd hord 1 s hs
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sameCosetCross_chiGen_eq (p := 3) (n := 2) (by decide) (by decide) hord3 (by decide) 5]
      exact CollatzAnalytic.shellPrimL2SqSameCosetCross_p3_n2_s5 1
    · rw [sameCosetCross_chiGen_eq (p := 3) (n := 2) (by decide) (by decide) hord3 (by decide) 7]
      exact (CollatzAnalytic.shellPrimL2SqSameCosetCross_p3_n2_s7 1).2.2
    · rw [sameCosetCross_chiGen_eq (p := 5) (n := 2) (by decide) (by decide) hord5 (by decide) 7]
      exact CollatzAnalytic.shellPrimL2SqSameCosetCross_p5_n2_s7 1
    · rw [sameCosetCross_chiGen_eq (p := 5) (n := 2) (by decide) (by decide) hord5 (by decide) 8]
      exact h5_8
    · rw [sameCosetCross_chiGen_eq (p := 5) (n := 2) (by decide) (by decide) hord5 (by decide) 9, h5_9]
      norm_num
  · intro p hp hp_odd hord c hc n m s hm hmn hns
    have hh := h64.2.2.2.1 p hp hp_odd hord c hc n m s hm hmn hns
    have hsum := Finset.sum_congr (s₁ := Finset.Icc 1 m) rfl fun j hj =>
      projLevelL2_chiGen_eq (j := j) hp hp_odd hord (Finset.mem_Icc.mp hj).1 c n s
    rw [hsum]
    exact ⟨hh.1, hh.2.1, fun v hv => (hh.2.2 v hv).1⟩

/-- **Theorem 5 (`SB #765`, Coarse-Fibre Weighted High-Conductor Parseval, Telescoping Product
Floor, & Pure-Kernel Positive `p = 3` Witness):** -/
theorem coarse_fibre_weighted_parseval_telescoping_and_p3_witness :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let primModes : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (phiP p n)).filter (fun m => ¬ (p ∣ m))
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let chiGen : ℕ → ℕ → ℕ → ℕ → ℂ := fun p M m w =>
      ∑ j ∈ Finset.range (phiP p M),
        if (2 ^ j) % p ^ M = w then
          Complex.exp (2 * Real.pi * Complex.I * ((m * j : ℕ) : ℂ) / (phiP p M : ℂ))
        else 0
    let projFour : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p c n m s k =>
      ∑ v ∈ unitMod p m, (projProb p c n m s v : ℂ) * chiGen p m k v
    let projLevelL2 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n j s =>
      ∑ k ∈ primModes p j, ‖projFour p c n j s k‖ ^ 2
    let fibreUnits : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun p m0 m v =>
      (unitMod p m).filter (fun r => r % p ^ m0 = v)
    let fibreCond : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v r =>
      projProb p c n m s r / projProb p c n m0 s v
    let fibreExcess : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v =>
      (p ^ (m - m0) : ℝ) *
        ∑ r ∈ fibreUnits p m0 m v,
          (fibreCond p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)) ^ 2
    let fibreL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m0 m s v =>
      ∑ r ∈ fibreUnits p m0 m v,
        |fibreCond p c n m0 m s v r - 1 / (p ^ (m - m0) : ℝ)|
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m0 m s : ℕ),
        1 ≤ m0 → m0 ≤ m → m ≤ n → n ≤ s →
        ∑ v ∈ unitMod p m0,
            (phiP p m0 : ℝ) * (projProb p c n m0 s v) ^ 2 * fibreExcess p c n m0 m s v =
          ∑ j ∈ Finset.Ioc m0 m, projLevelL2 p c n j s ∧
        ∀ v ∈ unitMod p m0,
          fibreL1 p c n m0 m s v ≤ Real.sqrt (fibreExcess p c n m0 m s v)) ∧
    (∀ (p : ℕ), p.Prime → ∀ (c : ℤ) (n m0 m s : ℕ) (c0 : ℝ) (δ : ℕ → ℝ),
      1 ≤ m0 → m0 ≤ m → 0 ≤ c0 →
      (∀ v ∈ unitMod p m0, c0 ≤ (phiP p m0 : ℝ) * projProb p c n m0 s v) →
      (∀ k ∈ Finset.Ico m0 m, 0 ≤ δ k ∧ δ k ≤ 1) →
      (∀ k ∈ Finset.Ico m0 m, ∀ v ∈ unitMod p k, 0 < projProb p c n k s v →
        Real.sqrt ((p : ℝ) * fibreExcess p c n k (k + 1) s v) ≤ δ k) →
      ∀ r ∈ unitMod p m,
        c0 * (∏ k ∈ Finset.Ico m0 m, (1 - δ k)) ≤ (phiP p m : ℝ) * projProb p c n m s r) ∧
    (fibreExcess 3 1 3 1 2 7 1 = (1 / 6 : ℝ) ∧
      fibreExcess 3 1 3 1 2 7 2 = (2 / 27 : ℝ) ∧
      (∀ v ∈ unitMod 3 1, 0 < 1 - Real.sqrt (3 * fibreExcess 3 1 3 1 2 7 v)) ∧
      (∀ r ∈ unitMod 3 2,
        (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)) ≤ (phiP 3 2 : ℝ) * projProb 3 1 3 2 7 r ∧
        0 < (4 / 5 : ℝ) * (1 - Real.sqrt (1 / 2)))) := by
  intro phiP unitMod primModes posComps _ _ shellCount projProb chiGen projFour projLevelL2
    fibreUnits fibreCond fibreExcess fibreL1
  have hcnt : ∀ p c n s r, shellCount p c n s r = CollatzAnalytic.shellCountP p c n s r :=
    shellCount_eq
  have hpc : ∀ n s, posComps n s = CollatzAnalytic.posComps n s := posComps_natRec_eq
  dsimp only [projLevelL2, projFour, fibreExcess, fibreL1, fibreCond, projProb,
    phiP, unitMod, primModes, chiGen, fibreUnits]
  simp_rw [hcnt, hpc]
  have hum : ∀ p n, (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p) =
      CollatzAnalytic.unitModPPow p n := fun _ _ => rfl
  have hpm : ∀ p n, (Finset.range ((p - 1) * p ^ (n - 1))).filter (fun m => ¬ (p ∣ m)) =
      CollatzAnalytic.primModesPPow p n := fun _ _ => rfl
  have hproj : ∀ p c n m s v,
      ((∑ r ∈ (CollatzAnalytic.unitModPPow p n).filter (fun r => r % p ^ m = v),
          CollatzAnalytic.shellCountP p c n s r : ℕ) : ℝ) /
        ((CollatzAnalytic.posComps n s).card : ℝ) =
      CollatzAnalytic.shellModProjProbP p c n m s v := fun _ _ _ _ _ _ => rfl
  simp_rw [hum, hpm, hproj]
  have h65 := CollatzAnalytic.sb765_fixed_total_shell_coarse_fibre_telescoping_core
  refine ⟨fun p hp hp_odd hord c hc n m0 m s hm0 hm0m hmn hns => ?_,
    h65.2.1, CollatzAnalytic.sb765_witness_p3_positive_coarse_fibre_floor⟩
  have hsum := Finset.sum_congr (s₁ := Finset.Ioc m0 m) rfl fun j hj =>
    projLevelL2_chiGen_eq (j := j) hp hp_odd hord (by have := (Finset.mem_Ioc.mp hj).1; omega) c n s
  rw [hsum]
  exact h65.1 p hp hp_odd hord c hc n m0 m s hm0 hm0m hmn hns

/-- **Theorem 6 (`SB #766`, Bilinear Selected-Block `L^1 → L^∞` Atom Floor, Universal
Artin-Primitive `k = 2` Bijection, & Pure-Kernel `p = 3` / `p = 5` `m = 3` Witnesses):** -/
theorem bilinear_selected_block_k2_bijection_and_p3_p5_witnesses :
    let phiP : ℕ → ℕ → ℕ := fun p n => (p - 1) * p ^ (n - 1)
    let unitMod : ℕ → ℕ → Finset ℕ := fun p n =>
      (Finset.range (p ^ n)).filter (fun r => Nat.Coprime r p)
    let posComps : ℕ → ℕ → Finset (List ℕ) :=
      Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun s => if s = 0 then {[]} else ∅)
        (fun _ prev s => (Finset.Icc 1 s).biUnion fun a =>
          (prev (s - a)).map ⟨List.cons a, List.cons_injective⟩)
    let shellStep : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c m a z =>
      ((((p : ℤ) * (z : ℤ) + c) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ^ a).emod (p ^ m : ℤ)).toNat
    let shellWordRes : ℕ → ℤ → List ℕ → ℕ := fun p c =>
      List.rec (motive := fun _ => ℕ) 0 (fun a as acc => shellStep p c (as.length + 1) a acc)
    let shellCount : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ := fun p c n s r =>
      (@Finset.filter (List ℕ) (fun w => shellWordRes p c w = r)
        (fun _ => Nat.decEq _ _) (posComps n s)).card
    let projProb : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c n m s v =>
      ((∑ r ∈ (unitMod p n).filter (fun r => r % p ^ m = v),
          shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ)
    let projL1 : ℕ → ℤ → ℕ → ℕ → ℕ → ℝ := fun p c n m s =>
      ∑ v ∈ unitMod p m, |projProb p c n m s v - 1 / (phiP p m : ℝ)|
    let headRes : ℕ → ℤ → ℕ → List ℕ → ℕ := fun p c m =>
      List.rec (motive := fun _ => ℕ) 0 (fun a _ acc => shellStep p c m a acc)
    let headMult : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ := fun p c k m sA z =>
      (@Finset.filter (List ℕ) (fun u => headRes p c m u = z)
        (fun _ => Nat.decEq _ _) (posComps k sA)).card
    let punctFibre : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun p k m r =>
      ((unitMod p m).filter (fun z => z % p ^ k = r % p ^ k)).filter
        (fun z => z % p ^ (k + 1) ≠ r % p ^ (k + 1))
    let hyperW : ℕ → ℕ → ℕ → ℕ → ℝ := fun n s k sA =>
      ((Nat.choose (sA - 1) (k - 1) * Nat.choose (s - sA - 1) (n - k - 1) : ℕ) : ℝ) /
        (Nat.choose (s - 1) (n - 1) : ℝ)
    let headCapDens : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun p c k m sA Mcap r =>
      (1 / ((phiP p (m - k) : ℝ) * (Mcap : ℝ))) *
        ∑ z ∈ punctFibre p k m r, (min (headMult p c k m sA z) Mcap : ℝ)
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) →
      ∀ (n m s k : ℕ) (IA : Finset ℕ) (Mcap : ℕ → ℕ) (r : ℕ),
        1 ≤ k → k < m → m ≤ n → n ≤ s →
        IA ⊆ Finset.Icc k (s - (n - k)) → (∀ sA ∈ IA, 1 ≤ Mcap sA) →
        r ∈ unitMod p m →
        ∑ sA ∈ IA,
          hyperW n s k sA *
            ((Mcap sA : ℝ) * (phiP p m : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ)) *
            max 0 (headCapDens p c k m sA (Mcap sA) r -
              (1 / 2 : ℝ) * projL1 p c (n - k) (m - k) (s - sA)) ≤
        (phiP p m : ℝ) * projProb p c n m s r) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (m : ℕ), 2 ≤ m →
        Set.BijOn (headRes p c m)
          (↑(posComps 2 (phiP p m + 1)) : Set (List ℕ)) (↑(unitMod p m) : Set ℕ)) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      ∀ (c : ℤ), ¬ ((p : ℤ) ∣ c) → ∀ (n m s r : ℕ),
        3 ≤ m → m ≤ n → phiP p m + n - 1 ≤ s → r ∈ unitMod p m →
        hyperW n s 2 (phiP p m + 1) *
          max 0 (1 - (1 / 2 : ℝ) * projL1 p c (n - 2) (m - 2) (s - phiP p m - 1)) ≤
        (phiP p m : ℝ) * projProb p c n m s r) ∧
    ((∀ r ∈ unitMod 3 3,
        (27 / 756261275 : ℝ) ≤ (phiP 3 3 : ℝ) * projProb 3 1 18 3 36 r) ∧
      0 < hyperW 58 160 2 101 * (35 / 116 : ℝ) ∧
      (∀ r ∈ unitMod 5 3,
        hyperW 58 160 2 101 * (35 / 116 : ℝ) ≤ (phiP 5 3 : ℝ) * projProb 5 1 58 3 160 r)) := by
  intro phiP unitMod posComps shellStep shellWordRes shellCount projProb projL1
    headRes headMult punctFibre hyperW headCapDens
  have hcnt : ∀ p c n s r, shellCount p c n s r = CollatzAnalytic.shellCountP p c n s r :=
    shellCount_eq
  have hpc : ∀ n s, posComps n s = CollatzAnalytic.posComps n s := posComps_natRec_eq
  have hhead : ∀ p c m, headRes p c m = CollatzAnalytic.headTruncWordResNat p c m :=
    fun p c m => funext (headRes_listRec_eq p c m)
  have hhm : ∀ p c k m sA z,
      headMult p c k m sA z = CollatzAnalytic.headSliceMultiplicity p c k m sA z :=
    fun p c k m sA z => by
      change (@Finset.filter (List ℕ) (fun u => headRes p c m u = z)
        (fun _ => Nat.decEq _ _) (posComps k sA)).card = _
      rw [hpc, hhead]
      rfl
  have hproj : ∀ p c n m s v,
      projProb p c n m s v = CollatzAnalytic.shellModProjProbP p c n m s v := fun p c n m s v => by
    change ((∑ r ∈ (CollatzAnalytic.unitModPPow p n).filter (fun r => r % p ^ m = v),
      shellCount p c n s r : ℕ) : ℝ) / ((posComps n s).card : ℝ) = _
    simp_rw [hcnt, hpc]; rfl
  have hpl1 : ∀ p c n m s,
      projL1 p c n m s = CollatzAnalytic.shellProjL1Dist p c n m s := fun p c n m s => by
    change (∑ v ∈ CollatzAnalytic.unitModPPow p m,
      |projProb p c n m s v - 1 / (CollatzAnalytic.phiPPow p m : ℝ)|) = _
    simp_rw [hproj]; rfl
  have hcap : ∀ p c k m sA Mcap r,
      headCapDens p c k m sA Mcap r = CollatzAnalytic.headCappedFibreDensity p c k m sA Mcap r :=
    fun p c k m sA Mcap r => by
      change (1 / ((CollatzAnalytic.phiPPow p (m - k) : ℝ) * (Mcap : ℝ))) *
        ∑ z ∈ CollatzAnalytic.puncturedCoarseFibreUnits p k m r,
          (min (headMult p c k m sA z) Mcap : ℝ) = _
      simp_rw [hhm]; rfl
  have h66 := CollatzAnalytic.sb766_fixed_total_shell_bilinear_selected_block_core
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp_odd c hc n m s k IA Mcap r hk hkm hmn hns hIA hMcap hr
    simp_rw [hcap, hpl1, hproj]
    exact h66.1 p hp hp_odd c hc n m s k IA Mcap r hk hkm hmn hns hIA hMcap hr
  · intro p hp hp_odd hord c hc m hm
    rw [hhead, hpc]
    exact h66.2.1 p hp hp_odd hord c hc m hm
  · intro p hp hp_odd hord c hc n m s r hm hmn hs hr
    simp_rw [hpl1, hproj]
    exact h66.2.2.1 p hp hp_odd hord c hc n m s r hm hmn hs hr
  · simp_rw [hproj]
    exact h66.2.2.2

end ShellChallenge

/- APAF Bioinformatics | ShellSolution.lean | Approved | 2027-01-01 -/
