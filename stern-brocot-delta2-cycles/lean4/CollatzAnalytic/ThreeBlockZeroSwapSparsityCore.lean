/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeBlockSwapHypercubeCore

/-!
# Zero-Swap `3`-Block Ballot Sparsity via `6`-Band Integer Lyapunov Potential (`Track 29A`)

Proves the strictly sub-`2^(L/2)` sparsity bound for zero-active-triple `3`-block strict-ballot
words at length `L = 3 * R`:
`2 * 2 ^ R * (zeroSwapBallotWords3 (3 * R)).card ≤ 3 * 5 ^ R` (exponent `log₂(5/2) / 3 < 0.4406`,
improving `2`-block `2^(L/2)`), using an opaque `6`-band integer Lyapunov weight `[6, 8, 4, 9, 4, 6]`.
-/

namespace CollatzAnalytic.ThreeBlockZeroSwapSparsityCore

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore

/-- Zero-active-triple strict-ballot words of length `L`. -/
def zeroSwapBallotWords3 (L : ℕ) : Finset (Fin L → Bool) :=
  (ballotWords L).filter (fun w => activeTripleSet L w = ∅)

/-- `6`-band integer Lyapunov weight `[6, 8, 4, 9, 4, 6]` on `(p2, p3) = (2^(3r), 3^a)`. -/
def lyapW (p2 p3 : ℕ) : ℕ :=
  if 3 * p3 ≤ 4 * p2 then 6
  else if p3 ≤ 2 * p2 then 8
  else if 3 * p3 ≤ 8 * p2 then 4
  else if p3 ≤ 4 * p2 then 9
  else if p3 ≤ 8 * p2 then 4
  else 6

private lemma lyapW_ge_four (p2 p3 : ℕ) : 4 ≤ lyapW p2 p3 := by unfold lyapW; split_ifs <;> omega
private lemma lyapW_le_nine (p2 p3 : ℕ) : lyapW p2 p3 ≤ 9 := by unfold lyapW; split_ifs <;> omega

private def validExtB (p2 p3 : ℕ) (b0 b1 b2 : Bool) : Bool :=
  let v0 := if b0 then 1 else 0
  let v1 := if b1 then 1 else 0
  let v2 := if b2 then 1 else 0
  let s := v0 + v1 + v2
  decide (2 * p2 < 3 ^ v0 * p3) &&
  decide (4 * p2 < 3 ^ (v0 + v1) * p3) &&
  decide (8 * p2 < 3 ^ s * p3) &&
  !(decide (s = 1) && decide (4 * p2 < p3)) &&
  !(decide (s = 2) && decide (2 * p2 < p3))

private def stepSumW (p2 p3 : ℕ) : ℕ :=
  (if validExtB p2 p3 false false false then lyapW (8 * p2) p3 else 0) +
  (if validExtB p2 p3 false false true then lyapW (8 * p2) (3 * p3) else 0) +
  (if validExtB p2 p3 false true false then lyapW (8 * p2) (3 * p3) else 0) +
  (if validExtB p2 p3 true false false then lyapW (8 * p2) (3 * p3) else 0) +
  (if validExtB p2 p3 false true true then lyapW (8 * p2) (9 * p3) else 0) +
  (if validExtB p2 p3 true false true then lyapW (8 * p2) (9 * p3) else 0) +
  (if validExtB p2 p3 true true false then lyapW (8 * p2) (9 * p3) else 0) +
  (if validExtB p2 p3 true true true then lyapW (8 * p2) (27 * p3) else 0)

private lemma lyapW_step_opaque (p2 p3 : ℕ) (hp2 : 1 ≤ p2) (hba : p2 ≤ p3) :
    2 * stepSumW p2 p3 ≤ 5 * lyapW p2 p3 := by
  have _ := hp2; have _ := hba
  simp [stepSumW, validExtB]
  by_cases c1 : 3 * p3 ≤ 4 * p2
  · have hp : lyapW p2 p3 = 6 := by simp [lyapW, c1]
    simp [hp, show ¬(2 * p2 < p3) by omega, show p3 ≤ 2 * p2 by omega,
      show ¬(4 * p2 < p3) by omega, show p3 ≤ 4 * p2 by omega,
      show ¬(8 * p2 < p3) by omega, show ¬(8 * p2 < 3 * p3) by omega,
      show ¬(4 * p2 < 3 * p3) by omega, show 2 * p2 < 3 * p3 by omega,
      show 4 * p2 < 9 * p3 by omega, show 8 * p2 < 9 * p3 by omega,
      show 8 * p2 < 27 * p3 by omega]
    by_cases h1a : 27 * p3 ≤ 32 * p2
    · have hw9 : lyapW (8 * p2) (9 * p3) = 6 := by unfold lyapW; split_ifs <;> omega
      have hw27 : lyapW (8 * p2) (27 * p3) = 9 := by unfold lyapW; split_ifs <;> omega
      omega
    · have hw9 : lyapW (8 * p2) (9 * p3) = 8 := by unfold lyapW; split_ifs <;> omega
      have hw27 : lyapW (8 * p2) (27 * p3) = 4 := by unfold lyapW; split_ifs <;> omega
      omega
  · by_cases c2 : p3 ≤ 2 * p2
    · have hp : lyapW p2 p3 = 8 := by simp [lyapW, c1, c2]
      simp [hp, show ¬(2 * p2 < p3) by omega, show p3 ≤ 2 * p2 by omega,
        show ¬(4 * p2 < p3) by omega, show p3 ≤ 4 * p2 by omega,
        show ¬(8 * p2 < p3) by omega, show ¬(8 * p2 < 3 * p3) by omega,
        show 2 * p2 < 3 * p3 by omega, show 4 * p2 < 3 * p3 by omega,
        show 4 * p2 < 9 * p3 by omega, show 8 * p2 < 9 * p3 by omega,
        show 8 * p2 < 27 * p3 by omega]
      by_cases h2a : 9 * p3 ≤ 16 * p2
      · have hw9 : lyapW (8 * p2) (9 * p3) = 8 := by unfold lyapW; split_ifs <;> omega
        have hw27 : lyapW (8 * p2) (27 * p3) = 4 := by unfold lyapW; split_ifs <;> omega
        omega
      · have hw9 : lyapW (8 * p2) (9 * p3) ≤ 4 := by unfold lyapW; split_ifs <;> omega
        have hw27 : lyapW (8 * p2) (27 * p3) ≤ 6 := by unfold lyapW; split_ifs <;> omega
        omega
    · by_cases c3 : 3 * p3 ≤ 8 * p2
      · have hp : lyapW p2 p3 = 4 := by simp [lyapW, c1, c2, c3]
        have hw27 : lyapW (8 * p2) (27 * p3) ≤ 9 := lyapW_le_nine _ _
        simp [hp, show 2 * p2 < p3 by omega, show ¬(p3 ≤ 2 * p2) by omega,
          show ¬(4 * p2 < p3) by omega, show p3 ≤ 4 * p2 by omega,
          show ¬(8 * p2 < p3) by omega, show ¬(8 * p2 < 3 * p3) by omega,
          show 4 * p2 < 3 * p3 by omega, show 4 * p2 < 9 * p3 by omega,
          show 8 * p2 < 9 * p3 by omega, show 2 * p2 < 3 * p3 by omega,
          show 8 * p2 < 27 * p3 by omega]
        omega
      · by_cases c4 : p3 ≤ 4 * p2
        · have hp : lyapW p2 p3 = 9 := by simp [lyapW, c1, c2, c3, c4]
          have hw3 : lyapW (8 * p2) (3 * p3) ≤ 8 := by unfold lyapW; split_ifs <;> omega
          have hw27 : lyapW (8 * p2) (27 * p3) = 6 := by unfold lyapW; split_ifs <;> omega
          simp [hp, hw27, show 2 * p2 < p3 by omega, show ¬(p3 ≤ 2 * p2) by omega,
            show ¬(4 * p2 < p3) by omega, show p3 ≤ 4 * p2 by omega,
            show ¬(8 * p2 < p3) by omega, show 8 * p2 < 3 * p3 by omega,
            show 4 * p2 < 3 * p3 by omega, show 2 * p2 < 3 * p3 by omega,
            show 4 * p2 < 9 * p3 by omega, show 8 * p2 < 9 * p3 by omega,
            show 8 * p2 < 27 * p3 by omega]
          omega
        · by_cases c5 : p3 ≤ 8 * p2
          · have hp : lyapW p2 p3 = 4 := by simp [lyapW, c1, c2, c3, c4, c5]
            have hw27 : lyapW (8 * p2) (27 * p3) ≤ 9 := lyapW_le_nine _ _
            simp [hp, show 2 * p2 < p3 by omega, show ¬(p3 ≤ 2 * p2) by omega,
              show 4 * p2 < p3 by omega, show ¬(p3 ≤ 4 * p2) by omega,
              show ¬(8 * p2 < p3) by omega, show 8 * p2 < 3 * p3 by omega,
              show 4 * p2 < 3 * p3 by omega, show 2 * p2 < 3 * p3 by omega,
              show 4 * p2 < 9 * p3 by omega, show 8 * p2 < 9 * p3 by omega,
              show 8 * p2 < 27 * p3 by omega]
            omega
          · have hp : lyapW p2 p3 = 6 := by simp [lyapW, c1, c2, c3, c4, c5]
            have hw0 : lyapW (8 * p2) p3 ≤ 9 := lyapW_le_nine _ _
            have hw27 : lyapW (8 * p2) (27 * p3) = 6 := by unfold lyapW; split_ifs <;> omega
            simp [hp, hw27, show 2 * p2 < p3 by omega, show ¬(p3 ≤ 2 * p2) by omega,
              show 4 * p2 < p3 by omega, show ¬(p3 ≤ 4 * p2) by omega,
              show 8 * p2 < p3 by omega, show 8 * p2 < 3 * p3 by omega,
              show 4 * p2 < 3 * p3 by omega, show 2 * p2 < 3 * p3 by omega,
              show 4 * p2 < 9 * p3 by omega, show 8 * p2 < 9 * p3 by omega,
              show 8 * p2 < 27 * p3 by omega]
            omega

private lemma sum_lyapW_eq_stepSumW (r a : ℕ) :
    ∑ t : Bool × Bool × Bool,
      (if validExtB (2 ^ (3 * r)) (3 ^ a) t.1 t.2.1 t.2.2 = true then
        lyapW (2 ^ (3 * (r + 1))) (3 ^ (a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)))
       else 0) =
    stepSumW (2 ^ (3 * r)) (3 ^ a) := by
  have hrw : ∀ s : ℕ, lyapW (2 ^ (3 * (r + 1))) (3 ^ (a + s)) = lyapW (8 * 2 ^ (3 * r)) (3 ^ s * 3 ^ a) := by
    intro s; rw [show 3 * (r + 1) = 3 * r + 3 by omega, pow_add, pow_add, show 2 ^ 3 = 8 by decide, mul_comm (2 ^ (3 * r)) 8, mul_comm (3 ^ a) (3 ^ s)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte]
  simp only [show (1 : ℕ) + 1 + 1 = 3 by decide, show (1 : ℕ) + 1 = 2 by decide, Nat.add_assoc, hrw]
  norm_num [stepSumW]; ring

theorem card_zeroSwapBallotWords3_lyapunov_bound (R : ℕ) :
    2 * 2 ^ R * (zeroSwapBallotWords3 (3 * R)).card ≤ 3 * 5 ^ R := by
  let validPrefix : (k : ℕ) → (Fin (3 * k) → Bool) → Prop :=
    fun k w => ballotValidH 1 1 (3 * k) w ∧ ∀ r : Fin k, isActiveTripleB (3 * k) w r.1 = false
  let Phi : ℕ → ℕ := fun k => ∑ w ∈ Finset.univ.filter (validPrefix k),
    lyapW (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) w))
  have hPhi_step : ∀ k : ℕ, 2 * Phi (k + 1) ≤ 5 * Phi k := by
    intro k
    let splitMap : (Fin (3 * (k + 1)) → Bool) → (Fin (3 * k) → Bool) × (Bool × Bool × Bool) :=
      fun w => (fun i => w ⟨i.1, by omega⟩, (w ⟨3 * k, by omega⟩, w ⟨3 * k + 1, by omega⟩, w ⟨3 * k + 2, by omega⟩))
    let joinMap : (Fin (3 * k) → Bool) × (Bool × Bool × Bool) → (Fin (3 * (k + 1)) → Bool) :=
      fun ⟨p, b0, b1, b2⟩ i =>
        if hi : i.1 < 3 * k then p ⟨i.1, hi⟩
        else if i.1 = 3 * k then b0 else if i.1 = 3 * k + 1 then b1 else b2
    have hpre_join : ∀ p b0 b1 b2,
        onesTotal (3 * k) (extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2)))) =
          onesTotal (3 * k) (extendWord (3 * k) p) := fun p b0 b1 b2 =>
      onesTotal_extendWord_congr _ _ (by omega) (by omega) (fun j hj => by simp [joinMap, hj])
    have hbij : Finset.univ.filter (validPrefix (k + 1)) =
        ((Finset.univ.filter (validPrefix k)).biUnion (fun p =>
          (Finset.univ.filter (fun t : Bool × Bool × Bool =>
            validExtB (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) p)) t.1 t.2.1 t.2.2 = true)).image
              (fun t => joinMap (p, t)))) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hbv, hnoact⟩
        have hpre : onesTotal (3 * k) (extendWord (3 * k) (splitMap w).1) =
            onesTotal (3 * k) (extendWord (3 * (k + 1)) w) :=
          onesTotal_extendWord_congr (splitMap w).1 w (by omega) (by omega) (fun j _ => by simp [splitMap])
        refine ⟨(splitMap w).1, ⟨fun t => ?_, fun r => ?_⟩, (splitMap w).2, ?_, ?_⟩
        · have ho_t : onesTotal (t.1 + 1) (extendWord (3 * k) (splitMap w).1) =
              onesTotal (t.1 + 1) (extendWord (3 * (k + 1)) w) :=
            onesTotal_extendWord_congr (splitMap w).1 w (by omega) (by omega) (fun j _ => by simp [splitMap])
          rw [ho_t]
          exact hbv ⟨t.1, by omega⟩
        · have ho : onesTotal (3 * r.1) (extendWord (3 * k) (splitMap w).1) =
              onesTotal (3 * r.1) (extendWord (3 * (k + 1)) w) :=
            onesTotal_extendWord_congr (splitMap w).1 w (by omega) (by omega) (fun j _ => by simp [splitMap])
          have hna_eq : isActiveTripleB (3 * k) (splitMap w).1 r.1 = isActiveTripleB (3 * (k + 1)) w r.1 := by
            unfold isActiveTripleB tripleOnesBefore
            simp [show 3 * r.1 + 2 < 3 * k by omega, show 3 * r.1 + 2 < 3 * (k + 1) by omega, ho, splitMap]
          exact hna_eq.trans (hnoact ⟨r.1, by omega⟩)
        · have hb0 := hbv ⟨3 * k, by omega⟩
          have hb1 := hbv ⟨3 * k + 1, by omega⟩
          have hb2 := hbv ⟨3 * k + 2, by omega⟩
          have hna := hnoact ⟨k, by omega⟩; unfold isActiveTripleB tripleOnesBefore at hna
          simp only [show 3 * k + 2 < 3 * (k + 1) by omega, ↓reduceDIte] at hna
          have ho1 : onesTotal (3 * k + 1) (extendWord (3 * (k + 1)) w) =
              onesTotal (3 * k) (extendWord (3 * (k + 1)) w) + (if w ⟨3 * k, by omega⟩ then 1 else 0) := by
            rw [onesTotal_succ]; simp [extendWord, show 3 * k < 3 * (k + 1) by omega]
          have ho2 : onesTotal (3 * k + 2) (extendWord (3 * (k + 1)) w) =
              onesTotal (3 * k) (extendWord (3 * (k + 1)) w) +
                (if w ⟨3 * k, by omega⟩ then 1 else 0) + (if w ⟨3 * k + 1, by omega⟩ then 1 else 0) := by
            rw [onesTotal_succ, ho1]; simp [extendWord, show 3 * k + 1 < 3 * (k + 1) by omega, Nat.add_assoc]
          have ho3 : onesTotal (3 * k + 3) (extendWord (3 * (k + 1)) w) =
              onesTotal (3 * k) (extendWord (3 * (k + 1)) w) +
                ((if w ⟨3 * k, by omega⟩ then 1 else 0) + (if w ⟨3 * k + 1, by omega⟩ then 1 else 0) +
                (if w ⟨3 * k + 2, by omega⟩ then 1 else 0)) := by
            rw [onesTotal_succ, ho2]; simp [extendWord, show 3 * k + 2 < 3 * (k + 1) by omega, Nat.add_assoc]
          rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega] at hb1
          rw [show 3 * k + 2 + 1 = 3 * k + 3 by omega] at hb2
          rw [ho1, add_comm (onesTotal (3 * k) (extendWord (3 * (k + 1)) w)), pow_add 3] at hb0
          rw [ho2, show onesTotal (3 * k) (extendWord (3 * (k + 1)) w) +
            (if w ⟨3 * k, by omega⟩ = true then 1 else 0) +
            (if w ⟨3 * k + 1, by omega⟩ = true then 1 else 0) =
            ((if w ⟨3 * k, by omega⟩ = true then 1 else 0) +
            (if w ⟨3 * k + 1, by omega⟩ = true then 1 else 0)) +
            onesTotal (3 * k) (extendWord (3 * (k + 1)) w) by ring, pow_add 3] at hb1
          rw [ho3, add_comm (onesTotal (3 * k) (extendWord (3 * (k + 1)) w)), pow_add 3] at hb2
          unfold validExtB
          simp only [splitMap, Nat.mul_one, hpre,
            show 2 ^ (3 * k + 1) = 2 * 2 ^ (3 * k) by rw [pow_succ]; ring,
            show 2 ^ (3 * k + 2) = 4 * 2 ^ (3 * k) by rw [pow_add]; norm_num; ring,
            show 2 ^ (3 * k + 3) = 8 * 2 ^ (3 * k) by rw [pow_add]; norm_num; ring] at hb0 hb1 hb2 hna ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            beq_eq_false_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq] at hna ⊢
          exact ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, by rcases hna.1 with h | h <;> [left; right] <;> exact h⟩,
            by rcases hna.2 with h | h <;> [left; right] <;> exact h⟩
        · ext i; have hi_lt : i.1 < 3 * (k + 1) := i.2
          dsimp [joinMap, splitMap]
          split_ifs with h0 h1 h2
          · rfl
          · exact congrArg w (Fin.ext (by dsimp only; omega))
          · exact congrArg w (Fin.ext (by dsimp only; omega))
          · exact congrArg w (Fin.ext (by dsimp only; omega))
      · rintro ⟨p, ⟨hbv_p, hnoact_p⟩, ⟨b0, b1, b2⟩, ht, rfl⟩
        have h0 : extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2))) (3 * k) = b0 := by
          simp [extendWord, show 3 * k < 3 * (k + 1) by omega, joinMap]
        have h1 : extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2))) (3 * k + 1) = b1 := by
          simp [extendWord, show 3 * k + 1 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 1 < 3 * k) by omega]
        have h2 : extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2))) (3 * k + 2) = b2 := by
          simp [extendWord, show 3 * k + 2 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 2 < 3 * k) by omega]
        unfold validExtB at ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
          decide_eq_false_iff_not, ← pow_add,
          show 2 * 2 ^ (3 * k) = 2 ^ (3 * k + 1) by rw [pow_succ]; ring,
          show 4 * 2 ^ (3 * k) = 2 ^ (3 * k + 2) by rw [pow_add]; norm_num; ring,
          show 8 * 2 ^ (3 * k) = 2 ^ (3 * k + 3) by rw [pow_add]; norm_num; ring] at ht
        rcases ht with ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hna1⟩, hna2⟩
        refine ⟨fun idx => ?_, fun r => ?_⟩
        · by_cases hidx : idx.1 < 3 * k
          · have ho_idx : onesTotal (idx.1 + 1) (extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2)))) =
                onesTotal (idx.1 + 1) (extendWord (3 * k) p) :=
              onesTotal_extendWord_congr (joinMap (p, (b0, b1, b2))) p (by omega) (by omega)
                (fun j _ => by simp [joinMap, show j < 3 * k by omega])
            rw [ho_idx]
            exact hbv_p ⟨idx.1, hidx⟩
          · simp only [Nat.mul_one]
            rcases (by omega : idx.1 = 3 * k ∨ idx.1 = 3 * k + 1 ∨ idx.1 = 3 * k + 2) with h | h | h
            · rw [h, onesTotal_succ, hpre_join, h0, add_comm (onesTotal _ _)]; exact hb0
            · rw [h, show 3 * k + 1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, hpre_join, h0, h1]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb1
            · rw [h, show 3 * k + 2 + 1 = 3 * k + 3 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ,
                hpre_join, h0, h1, h2]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb2
        · by_cases hrk : r.1 < k
          · have hna : isActiveTripleB (3 * (k + 1)) (joinMap (p, (b0, b1, b2))) r.1 =
                isActiveTripleB (3 * k) p r.1 := by
              unfold isActiveTripleB tripleOnesBefore
              have ho : onesTotal (3 * r.1) (extendWord (3 * (k + 1)) (joinMap (p, (b0, b1, b2)))) =
                  onesTotal (3 * r.1) (extendWord (3 * k) p) :=
                onesTotal_extendWord_congr (joinMap (p, (b0, b1, b2))) p (by omega) (by omega)
                  (fun j hj => by simp [joinMap, show j < 3 * k by omega])
              simp [show 3 * r.1 + 2 < 3 * (k + 1) by omega, show 3 * r.1 + 2 < 3 * k by omega, ho,
                joinMap, show 3 * r.1 < 3 * k by omega, show 3 * r.1 + 1 < 3 * k by omega]
            exact hna.trans (hnoact_p ⟨r.1, hrk⟩)
          · rw [show r.1 = k by omega]; unfold isActiveTripleB tripleOnesBefore
            simp only [show 3 * k + 2 < 3 * (k + 1) by omega, ↓reduceDIte, hpre_join, joinMap,
              show ¬(3 * k < 3 * k) by omega, show ¬(3 * k + 1 < 3 * k) by omega, show ¬(3 * k + 2 < 3 * k) by omega,
              show ¬(3 * k + 1 = 3 * k) by omega, show ¬(3 * k + 2 = 3 * k) by omega, show ¬(3 * k + 2 = 3 * k + 1) by omega,
              ↓reduceIte, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not]
            exact ⟨by rcases hna1 with h | h <;> [left; right] <;> exact h, by rcases hna2 with h | h <;> [left; right] <;> exact h⟩
    dsimp [Phi]; rw [hbij, Finset.sum_biUnion]
    · have hper_p : ∀ p ∈ Finset.univ.filter (validPrefix k),
          2 * ∑ w ∈ (Finset.univ.filter (fun t : Bool × Bool × Bool =>
              validExtB (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) p)) t.1 t.2.1 t.2.2 = true)).image (fun t => joinMap (p, t)),
              lyapW (2 ^ (3 * (k + 1))) (3 ^ onesTotal (3 * (k + 1)) (extendWord (3 * (k + 1)) w)) ≤
          5 * lyapW (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) p)) := by
        intro p hp
        have hba : 2 ^ (3 * k) ≤ 3 ^ onesTotal (3 * k) (extendWord (3 * k) p) := by
          have hk := (Finset.mem_filter.mp hp).2.1
          by_cases hk0 : k = 0
          · subst hk0; exact Nat.one_le_pow _ 3 (by decide)
          · have hb := hk ⟨3 * (k - 1) + 2, by omega⟩
            rw [show 3 * (k - 1) + 2 + 1 = 3 * k by omega] at hb
            simp only [mul_one] at hb
            exact hb.le
        rw [Finset.sum_image]
        · have hterm_t : ∀ t : Bool × Bool × Bool,
              onesTotal (3 * (k + 1)) (extendWord (3 * (k + 1)) (joinMap (p, t))) =
                onesTotal (3 * k) (extendWord (3 * k) p) + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) := by
            intro ⟨b0, b1, b2⟩
            conv_lhs => arg 1; rw [show 3 * (k + 1) = 3 * k + 3 by omega]
            rw [onesTotal_succ, onesTotal_succ, onesTotal_succ, hpre_join]
            simp [extendWord, show 3 * k < 3 * (k + 1) by omega, show 3 * k + 1 < 3 * (k + 1) by omega,
              show 3 * k + 2 < 3 * (k + 1) by omega, joinMap, show ¬(3 * k + 1 < 3 * k) by omega,
              show ¬(3 * k + 2 < 3 * k) by omega, Nat.add_assoc]
          rw [show ∑ t ∈ Finset.univ.filter _, lyapW (2 ^ (3 * (k + 1))) _ =
              ∑ t : Bool × Bool × Bool, if validExtB (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) p)) t.1 t.2.1 t.2.2 = true
                then lyapW (2 ^ (3 * (k + 1))) (3 ^ (onesTotal (3 * k) (extendWord (3 * k) p) + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)))
                else 0 from by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by simp_rw [hterm_t],
            sum_lyapW_eq_stepSumW]
          exact lyapW_step_opaque (2 ^ (3 * k)) (3 ^ onesTotal (3 * k) (extendWord (3 * k) p))
            (Nat.one_le_pow _ 2 (by decide)) hba
        · intro t₁ _ t₂ _ heq
          have hb0 := congrFun heq ⟨3 * k, by omega⟩; have hb1 := congrFun heq ⟨3 * k + 1, by omega⟩; have hb2 := congrFun heq ⟨3 * k + 2, by omega⟩
          simp [joinMap, show ¬(3 * k + 1 < 3 * k) by omega, show ¬(3 * k + 2 < 3 * k) by omega] at hb0 hb1 hb2
          ext <;> simp [hb0, hb1, hb2]
      rw [Finset.mul_sum]; calc _ ≤ ∑ p ∈ Finset.univ.filter (validPrefix k), 5 * lyapW (2 ^ (3 * k)) _ := Finset.sum_le_sum hper_p
        _ = 5 * ∑ p ∈ Finset.univ.filter (validPrefix k), _ := (Finset.mul_sum _ _ _).symm
    · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨t₁, _, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨t₂, _, heq⟩
      apply hne; ext i; have hi := congrFun heq ⟨i.1, by omega⟩; simpa [joinMap, i.2] using hi.symm
  have hPhi_pow : ∀ k : ℕ, 2 ^ k * Phi k ≤ 6 * 5 ^ k := by
    intro k; induction k with
    | zero =>
      have h0 : Phi 0 = 6 := by
        have hun : Finset.univ.filter (validPrefix 0) = Finset.univ := by
          ext w; simp only [validPrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun t => Fin.elim0 t, fun r => Fin.elim0 r⟩
        have hcard1 : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
        dsimp [Phi]
        rw [hun]
        calc ∑ w ∈ (Finset.univ : Finset (Fin 0 → Bool)), lyapW 1 (3 ^ onesTotal 0 (extendWord 0 w))
            = ∑ _w ∈ (Finset.univ : Finset (Fin 0 → Bool)), 6 :=
              Finset.sum_congr rfl (fun w _ => by simp [onesTotal, lyapW])
          _ = 6 := by rw [Finset.sum_const, hcard1, one_smul]
      rw [h0]; decide
    | succ m ih =>
      calc 2 ^ (m + 1) * Phi (m + 1) = 2 ^ m * (2 * Phi (m + 1)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ m * (5 * Phi m) := Nat.mul_le_mul_left _ (hPhi_step m)
        _ = 5 * (2 ^ m * Phi m) := by ring
        _ ≤ 5 * (6 * 5 ^ m) := Nat.mul_le_mul_left 5 ih
        _ = 6 * 5 ^ (m + 1) := by rw [pow_succ]; ring
  have hset_eq : zeroSwapBallotWords3 (3 * R) = Finset.univ.filter (validPrefix R) := by
    ext w; simp only [zeroSwapBallotWords3, ballotWords, activeTripleSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.eq_empty_iff_forall_notMem, Bool.not_eq_true]
    exact ⟨fun ⟨hbv, hno⟩ => ⟨hbv, fun r => hno ⟨r.1, by simp⟩⟩,
      fun ⟨hbv, hno⟩ => ⟨hbv, fun r => hno ⟨r.1, by have := r.2; simp at this; exact this⟩⟩⟩
  have hcard_le : 4 * (zeroSwapBallotWords3 (3 * R)).card ≤ Phi R := by
    rw [hset_eq]
    calc 4 * (Finset.univ.filter (validPrefix R)).card
        = ∑ _w ∈ Finset.univ.filter (validPrefix R), 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ Phi R := Finset.sum_le_sum fun w _ => lyapW_ge_four _ _
  have hmul4 : 2 * (2 * 2 ^ R * (zeroSwapBallotWords3 (3 * R)).card) ≤ 2 * (3 * 5 ^ R) :=
    calc _ = 2 ^ R * (4 * (zeroSwapBallotWords3 (3 * R)).card) := by ring
      _ ≤ 2 ^ R * Phi R := Nat.mul_le_mul_left _ hcard_le
      _ ≤ 6 * 5 ^ R := hPhi_pow R
      _ = 2 * (3 * 5 ^ R) := by ring
  omega

theorem five_sq_lt_two_pow_five : 5 ^ 2 < 2 ^ 5 := by decide

end CollatzAnalytic.ThreeBlockZeroSwapSparsityCore

-- APAF Bioinformatics | ThreeBlockZeroSwapSparsityCore.lean | Approved | 2026-12-10