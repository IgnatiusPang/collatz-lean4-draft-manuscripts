/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LcmBoundChebyshev

/-!
# Gear-3 `L = 27720, M₁ = 220` Chebyshev Certificate (`lcmUpTo_27720_mul_le`)

Isolates the finite Chebyshev step-function certificate and `5`-prime (`2, 3, 5, 7, 11`)
self-power factorisation tables for `L = 27720, M₁ = 220` from the symbolic proofs in
`CollatzAnalytic.TwoLogPadeBeukersSharp`, maintaining strict `< 750`-line data/proof separation.
-/

namespace CollatzAnalytic.LcmBase2848Cert

open CollatzAnalytic

def pos27720 : List ℕ :=
  [1, 6, 10, 15, 21, 22, 28, 35, 36, 55, 60, 88, 90, 90, 99, 99, 120, 126, 126, 126,
   154, 168, 210, 210, 210, 220, 220, 220, 264, 280, 315, 330, 330, 330, 420, 462,
   462, 504, 504, 693, 770, 770, 770, 924, 1155, 1155, 1155, 1260, 1260, 1848, 1980,
   2772, 2772, 2772, 6930]

def neg27720 : List ℕ :=
  [2, 3, 5, 7, 11, 18, 20, 24, 30, 30, 42, 44, 63, 70, 84, 105, 105, 105, 110, 110,
   110, 132, 165, 180, 180, 180, 198, 231, 231, 252, 252, 252, 308, 308, 308, 360,
   385, 385, 385, 440, 630, 630, 630, 792, 840, 840, 840, 990, 990, 990, 1320, 1386,
   1386, 1386, 1540, 2310, 2310, 2310, 2520, 5544, 5544, 5544, 9240, 13860, 13860,
   13860, 27720, 27720, 27720]

private def f30 (u : ℕ) : ℕ :=
  u + u / 6 + u / 10 + u / 15 - (u / 2 + u / 3 + u / 5 + u / 30)

private def f30Fast (u : ℕ) : ℕ :=
  8 * (u / 30) + f30 (u % 30)

private lemma div_30_mul_add {u d k : ℕ} (hd : 0 < d) (h30 : d * k = 30) :
    u / d = k * (u / 30) + (u % 30) / d := by
  have hu : u = d * (k * (u / 30)) + u % 30 := by
    calc u = 30 * (u / 30) + u % 30 := (Nat.div_add_mod u 30).symm
      _ = (d * k) * (u / 30) + u % 30 := by rw [h30]
      _ = d * (k * (u / 30)) + u % 30 := by ring
  conv_lhs => rw [hu]
  rw [Nat.mul_add_div hd]

private lemma f30_linear_helper (q r r2 r3 r5 r6 r10 r15 : ℕ)
    (hsub : r2 + r3 + r5 + 0 ≤ r + r6 + r10 + r15) :
    (15 * q + r2) + (10 * q + r3) + (6 * q + r5) + q ≤
      (30 * q + r) + (5 * q + r6) + (3 * q + r10) + (2 * q + r15) ∧
    (30 * q + r) + (5 * q + r6) + (3 * q + r10) + (2 * q + r15) -
      ((15 * q + r2) + (10 * q + r3) + (6 * q + r5) + q) =
      8 * q + (r + r6 + r10 + r15 - (r2 + r3 + r5 + 0)) := by
  omega

private lemma f30_decomp (u : ℕ) :
    u / 2 + u / 3 + u / 5 + u / 30 ≤ u + u / 6 + u / 10 + u / 15 ∧
    f30 u = 8 * (u / 30) + f30 (u % 30) := by
  have h2 := div_30_mul_add (u := u) (d := 2) (k := 15) (by omega) (by omega)
  have h3 := div_30_mul_add (u := u) (d := 3) (k := 10) (by omega) (by omega)
  have h5 := div_30_mul_add (u := u) (d := 5) (k := 6) (by omega) (by omega)
  have h6 := div_30_mul_add (u := u) (d := 6) (k := 5) (by omega) (by omega)
  have h10 := div_30_mul_add (u := u) (d := 10) (k := 3) (by omega) (by omega)
  have h15 := div_30_mul_add (u := u) (d := 15) (k := 2) (by omega) (by omega)
  have h1 : u = 30 * (u / 30) + u % 30 := (Nat.div_add_mod u 30).symm
  have hr30 : (u % 30) / 30 = 0 := Nat.div_eq_of_lt (Nat.mod_lt u (by omega))
  have hr_ok : ∀ r ∈ List.range 30,
      r / 2 + r / 3 + r / 5 + r / 30 ≤ r + r / 6 + r / 10 + r / 15 := by decide
  have hsub := hr_ok (u % 30) (List.mem_range.mpr (Nat.mod_lt u (by omega)))
  rw [hr30] at hsub
  have ⟨hA, hB⟩ := f30_linear_helper (u / 30) (u % 30) ((u % 30) / 2) ((u % 30) / 3)
    ((u % 30) / 5) ((u % 30) / 6) ((u % 30) / 10) ((u % 30) / 15) hsub
  refine ⟨?_, ?_⟩
  · rw [h2, h3, h5, h6, h10, h15]
    conv_rhs => lhs; lhs; lhs; rw [h1]
    exact hA
  · unfold f30
    rw [hr30, h2, h3, h5, h6, h10, h15]
    conv_lhs => lhs; lhs; lhs; lhs; rw [h1]
    exact hB

private lemma f30Fast_eq (u : ℕ) : f30Fast u = f30 u :=
  (f30_decomp u).2.symm

private lemma f30_mono {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) : f30 u₁ ≤ f30 u₂ := by
  have ⟨_, d1⟩ := f30_decomp u₁
  have ⟨_, d2⟩ := f30_decomp u₂
  have hq : u₁ / 30 ≤ u₂ / 30 := Nat.div_le_div_right h
  rw [d1, d2]
  rcases eq_or_lt_of_le hq with hq_eq | hq_lt
  · have hrm : u₁ % 30 ≤ u₂ % 30 := by
      have e1 := Nat.div_add_mod u₁ 30
      have e2 := Nat.div_add_mod u₂ 30
      rw [hq_eq] at e1
      omega
    have hm30 : ∀ a ∈ List.range 30, ∀ b ∈ List.range 30, a ≤ b → f30 a ≤ f30 b := by decide
    have hfm := hm30 (u₁ % 30) (List.mem_range.mpr (Nat.mod_lt u₁ (by omega)))
      (u₂ % 30) (List.mem_range.mpr (Nat.mod_lt u₂ (by omega))) hrm
    exact Nat.add_le_add (by rw [hq_eq]) hfm
  · have hmax : ∀ a ∈ List.range 30, f30 a ≤ 8 := by decide
    have hfm := hmax (u₁ % 30) (List.mem_range.mpr (Nat.mod_lt u₁ (by omega)))
    have hq1 : 8 * (u₁ / 30) + 8 ≤ 8 * (u₂ / 30) := by
      have : u₁ / 30 + 1 ≤ u₂ / 30 := hq_lt
      nlinarith
    exact le_trans (Nat.add_le_add_left hfm _) (le_trans hq1 (Nat.le_add_right _ _))

private def wSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (d, w) :: rest, u => w * (u / d) + wSum rest u

private def expandW : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (d, w) :: rest => List.replicate w d ++ expandW rest

private lemma wSum_mono (ws : List (ℕ × ℕ)) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    wSum ws u₁ ≤ wSum ws u₂ := by
  induction ws with
  | nil => simp [wSum]
  | cons p rest ih =>
    rcases p with ⟨d, w⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left w (Nat.div_le_div_right h)) ih

private lemma wSum_append (ws₁ ws₂ : List (ℕ × ℕ)) (u : ℕ) :
    wSum (ws₁ ++ ws₂) u = wSum ws₁ u + wSum ws₂ u := by
  induction ws₁ with
  | nil => simp [wSum]
  | cons p rest ih =>
    rcases p with ⟨d, w⟩
    simp only [List.cons_append, wSum, ih, Nat.add_assoc]

private lemma divFloorSum_append (ds₁ ds₂ : List ℕ) (u : ℕ) :
    divFloorSum (ds₁ ++ ds₂) u = divFloorSum ds₁ u + divFloorSum ds₂ u := by
  simp [divFloorSum, List.map_append, List.sum_append]

private lemma divFloorSum_replicate (w d u : ℕ) :
    divFloorSum (List.replicate w d) u = w * (u / d) := by
  induction w with
  | zero => simp [divFloorSum]
  | succ w ih =>
    simp only [List.replicate_succ, divFloorSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

private lemma divFloorSum_expandW (ws : List (ℕ × ℕ)) (u : ℕ) :
    divFloorSum (expandW ws) u = wSum ws u := by
  induction ws with
  | nil => simp [expandW, divFloorSum, wSum]
  | cons p rest ih =>
    rcases p with ⟨d, w⟩
    simp only [expandW, wSum, divFloorSum_append, divFloorSum_replicate, ih]

private def splitConst (lo hi : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], acc => ([], acc)
  | (d, w) :: rest, acc =>
    let r := splitConst lo hi rest acc
    let qLo := lo / d
    if qLo == hi / d then (r.1, r.2 + w * qLo)
    else ((d, w) :: r.1, r.2)

private lemma splitConst_inv (lo hi u : ℕ) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    ∀ act acc,
      (splitConst lo hi act acc).2 + wSum (splitConst lo hi act acc).1 u = acc + wSum act u
  | [], acc => by simp [splitConst, wSum]
  | (d, w) :: rest, acc => by
    have ih := splitConst_inv lo hi u hlo hhi rest acc
    dsimp only [splitConst]
    by_cases hq : (lo / d == hi / d) = true
    · simp only [hq, ↓reduceIte, wSum]
      have hqd : lo / d = hi / d := beq_iff_eq.mp hq
      have hq1 : lo / d ≤ u / d := Nat.div_le_div_right hlo
      have hq2 : u / d ≤ hi / d := Nat.div_le_div_right hhi
      have hqu : u / d = lo / d := by omega
      rw [hqu]
      omega
    · have hqf : (lo / d == hi / d) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, ↓reduceIte, Bool.false_eq_true, wSum]
      omega

private def checkTree30 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, 0 => true
  | 0, _, _, _, _, _, _ + 1 => false
  | _ + 1, _, _, _, _, _, 0 => true
  | _ + 1, pAct, nAct, cPos, cNeg, lo, 1 =>
    let m := if Nat.ble 1 lo && Nat.ble (lo + 1) 220 then 1 else 0
    Nat.ble (cNeg + wSum nAct lo + m) (f30Fast lo + cPos + wSum pAct lo)
  | fuel + 1, pAct, nAct, cPos, cNeg, lo, n + 2 =>
    let hi := lo + n + 1
    let m := if Nat.ble lo 219 && Nat.ble 1 hi then 1 else 0
    let pS := splitConst lo hi pAct cPos
    let nS := splitConst lo hi nAct cNeg
    let half := (n + 2) / 2
    Nat.ble (nS.2 + wSum nS.1 hi + m) (f30Fast lo + pS.2 + wSum pS.1 lo) ||
      (checkTree30 fuel pS.1 nS.1 pS.2 nS.2 lo half &&
        checkTree30 fuel pS.1 nS.1 pS.2 nS.2 (lo + half) (n + 2 - half))

private lemma margin_pt_eq (u : ℕ) :
    (if Nat.ble 1 u && Nat.ble (u + 1) 220 then 1 else 0) =
      (if 1 ≤ u ∧ u < 220 then 1 else 0) := by
  by_cases h1 : 1 ≤ u <;> by_cases h2 : u < 220
  · simp [h1, h2, Nat.ble_eq, show u + 1 ≤ 220 by omega]
  · have hb : (Nat.ble 1 u && Nat.ble (u + 1) 220) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        omega
    simp [h1, h2, hb]
  · have hb : (Nat.ble 1 u && Nat.ble (u + 1) 220) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        omega
    simp [h1, h2, hb]
  · have hb : (Nat.ble 1 u && Nat.ble (u + 1) 220) = false :=
      Bool.eq_false_iff.mpr fun hc => by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        omega
    simp [h1, h2, hb]

private lemma margin_interval_le (lo hi u : ℕ) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤
      (if Nat.ble lo 219 && Nat.ble 1 hi then 1 else 0) := by
  by_cases hu : 1 ≤ u ∧ u < 220
  · have h1 : Nat.ble lo 219 = true := Nat.ble_eq.mpr (by omega)
    have h2 : Nat.ble 1 hi = true := Nat.ble_eq.mpr (by omega)
    simp [hu, h1, h2]
  · simp [hu]

private theorem checkTree30_sound :
    ∀ fuel pAct nAct cPos cNeg lo len,
      checkTree30 fuel pAct nAct cPos cNeg lo len = true →
      ∀ u, lo ≤ u → u < lo + len →
        cNeg + wSum nAct u + (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤
          f30 u + cPos + wSum pAct u
  | 0, _, _, _, _, _, 0, _, u, hlo, hu => by omega
  | 0, _, _, _, _, _, _ + 1, hck, _, _, _ => by simp [checkTree30] at hck
  | _ + 1, _, _, _, _, _, 0, _, u, hlo, hu => by omega
  | _ + 1, pAct, nAct, cPos, cNeg, lo, 1, hck, u, hlo, hu => by
    have hu_eq : u = lo := by omega
    subst hu_eq
    dsimp only [checkTree30] at hck
    rw [Nat.ble_eq, f30Fast_eq, margin_pt_eq] at hck
    exact hck
  | fuel + 1, pAct, nAct, cPos, cNeg, lo, n + 2, hck, u, hlo, hu => by
    dsimp only [checkTree30] at hck
    have h_u_hi : u ≤ lo + n + 1 := by omega
    have h_inv_p :
        (splitConst lo (lo + n + 1) pAct cPos).2 +
          wSum (splitConst lo (lo + n + 1) pAct cPos).1 u = cPos + wSum pAct u :=
      splitConst_inv lo (lo + n + 1) u hlo h_u_hi pAct cPos
    have h_inv_n :
        (splitConst lo (lo + n + 1) nAct cNeg).2 +
          wSum (splitConst lo (lo + n + 1) nAct cNeg).1 u = cNeg + wSum nAct u :=
      splitConst_inv lo (lo + n + 1) u hlo h_u_hi nAct cNeg
    rcases (Bool.or_eq_true _ _).mp hck with hfast | hrec
    · rw [Nat.ble_eq, f30Fast_eq] at hfast
      have hf30 := f30_mono hlo
      have hwn := wSum_mono (splitConst lo (lo + n + 1) nAct cNeg).1 h_u_hi
      have hwp := wSum_mono (splitConst lo (lo + n + 1) pAct cPos).1 hlo
      have hm := margin_interval_le lo (lo + n + 1) u hlo h_u_hi
      omega
    · rcases (Bool.and_eq_true _ _).mp hrec with ⟨hL, hR⟩
      have hsub :
          (splitConst lo (lo + n + 1) nAct cNeg).2 +
            wSum (splitConst lo (lo + n + 1) nAct cNeg).1 u +
            (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤
            f30 u + (splitConst lo (lo + n + 1) pAct cPos).2 +
              wSum (splitConst lo (lo + n + 1) pAct cPos).1 u := by
        rcases lt_or_ge u (lo + (n + 2) / 2) with hleft | hright
        · exact checkTree30_sound fuel _ _ _ _ lo ((n + 2) / 2) hL u hlo hleft
        · exact checkTree30_sound fuel _ _ _ _ (lo + (n + 2) / 2)
            (n + 2 - (n + 2) / 2) hR u hright (by omega)
      omega

private def posRemW : List (ℕ × ℕ) :=
  [(21, 1), (22, 1), (28, 1), (35, 1), (36, 1), (55, 1), (60, 1), (88, 1),
   (90, 2), (99, 2), (120, 1), (126, 3), (154, 1), (168, 1), (210, 3), (220, 3),
   (264, 1), (280, 1), (315, 1), (330, 3), (420, 1), (462, 2), (504, 2), (693, 1),
   (770, 3), (924, 1), (1155, 3), (1260, 2), (1848, 1), (1980, 1), (2772, 3), (6930, 1)]

private def negRemPreW : List (ℕ × ℕ) :=
  [(7, 1), (11, 1), (18, 1), (20, 1), (24, 1)]

private def negRemPostW : List (ℕ × ℕ) :=
  [(30, 1), (42, 1), (44, 1), (63, 1), (70, 1), (84, 1), (105, 3), (110, 3), (132, 1),
   (165, 1), (180, 3), (198, 1), (231, 2), (252, 3), (308, 3), (360, 1), (385, 3), (440, 1),
   (630, 3), (792, 1), (840, 3), (990, 3), (1320, 1), (1386, 3), (1540, 1), (2310, 3),
   (2520, 1), (5544, 3), (9240, 1), (13860, 3), (27720, 3)]

private def negRemW : List (ℕ × ℕ) := negRemPreW ++ negRemPostW

private theorem pos27720_decomp :
    pos27720 = [1, 6, 10, 15] ++ expandW posRemW := by decide

private theorem neg27720_decomp :
    neg27720 = [2, 3, 5] ++ expandW negRemPreW ++ [30] ++ expandW negRemPostW := by decide

private lemma divFloorSum_pos27720_eq (u : ℕ) :
    divFloorSum pos27720 u = (u + u / 6 + u / 10 + u / 15) + wSum posRemW u := by
  rw [pos27720_decomp, divFloorSum_append, divFloorSum_expandW]
  simp [divFloorSum, Nat.add_assoc]

private lemma divFloorSum_neg27720_eq (u : ℕ) :
    divFloorSum neg27720 u = (u / 2 + u / 3 + u / 5 + u / 30) + wSum negRemW u := by
  rw [neg27720_decomp, divFloorSum_append, divFloorSum_append, divFloorSum_append,
    divFloorSum_expandW, divFloorSum_expandW, negRemW, wSum_append]
  simp only [divFloorSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private theorem cheb_t0 : checkTree30 14 posRemW negRemW 0 0 0 4620 = true := by decide
private theorem cheb_t1 : checkTree30 14 posRemW negRemW 0 0 4620 4620 = true := by decide
private theorem cheb_t2 : checkTree30 14 posRemW negRemW 0 0 9240 4620 = true := by decide
private theorem cheb_t3 : checkTree30 14 posRemW negRemW 0 0 13860 4620 = true := by decide
private theorem cheb_t4 : checkTree30 14 posRemW negRemW 0 0 18480 4620 = true := by decide
private theorem cheb_t5 : checkTree30 14 posRemW negRemW 0 0 23100 4620 = true := by decide

private lemma range_ok_arith_helper (pCore nCore pRem nRem m : ℕ)
    (hsub : nCore ≤ pCore) (htree : nRem + m ≤ (pCore - nCore) + pRem) :
    nCore + nRem + m ≤ pCore + pRem := by
  omega

private theorem cheb27720_range_ok (u : ℕ) (hu : u < 27720) :
    chebyshevRangeOk 220 pos27720 neg27720 u = true := by
  have htree : wSum negRemW u + (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤ f30 u + wSum posRemW u := by
    have h0 :
        0 + wSum negRemW u + (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤
          f30 u + 0 + wSum posRemW u := by
      rcases lt_or_ge u 9240 with h9 | h9
      · rcases lt_or_ge u 4620 with h4 | h4
        · exact checkTree30_sound 14 posRemW negRemW 0 0 0 4620 cheb_t0 u (by omega) h4
        · exact checkTree30_sound 14 posRemW negRemW 0 0 4620 4620 cheb_t1 u h4 (by omega)
      · rcases lt_or_ge u 18480 with h18 | h18
        · rcases lt_or_ge u 13860 with h13 | h13
          · exact checkTree30_sound 14 posRemW negRemW 0 0 9240 4620 cheb_t2 u h9 h13
          · exact checkTree30_sound 14 posRemW negRemW 0 0 13860 4620 cheb_t3 u h13 (by omega)
        · rcases lt_or_ge u 23100 with h23 | h23
          · exact checkTree30_sound 14 posRemW negRemW 0 0 18480 4620 cheb_t4 u h18 h23
          · exact checkTree30_sound 14 posRemW negRemW 0 0 23100 4620 cheb_t5 u h23 (by omega)
    simpa only [zero_add, add_zero] using h0
  have hcomb :
      divFloorSum neg27720 u + (if 1 ≤ u ∧ u < 220 then 1 else 0) ≤ divFloorSum pos27720 u := by
    rw [divFloorSum_neg27720_eq, divFloorSum_pos27720_eq]
    exact range_ok_arith_helper
      (u + u / 6 + u / 10 + u / 15) (u / 2 + u / 3 + u / 5 + u / 30)
      (wSum posRemW u) (wSum negRemW u) (if 1 ≤ u ∧ u < 220 then 1 else 0)
      (f30_decomp u).1 htree
  unfold chebyshevRangeOk
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨le_trans (Nat.le_add_right _ _) hcomb, ?_⟩
  by_cases hm : 1 ≤ u ∧ u < 220
  · simp only [if_pos hm] at hcomb
    simp only [if_pos hm, decide_eq_true_eq]
    exact hcomb
  · simp [hm]

private theorem cheb27720_header :
    (decide (0 < 27720) && decide (0 < 220) && decide (220 ≤ 27720) &&
      pos27720.all (fun d => decide (0 < d) && (27720 % d == 0)) &&
      neg27720.all (fun d => decide (0 < d) && (27720 % d == 0)) &&
      (divFloorSum pos27720 27720 == divFloorSum neg27720 27720)) = true := by
  decide

theorem cheb27720_valid : chebyshevValidB 27720 220 pos27720 neg27720 = true := by
  unfold chebyshevValidB
  rw [cheb27720_header, Bool.true_and, List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  exact cheb27720_range_ok u hu

def evalFivePrime (e : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2.1 * 11 ^ e.2.2.2.2

def ratio27720 : ℕ := evalFivePrime (11566, 5898, 3375, 2688, 1507)

lemma factor_fivePrime_selfPow (a b c d f k : ℕ)
    (hk : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ f) :
    k ^ k = evalFivePrime (a * k, b * k, c * k, d * k, f * k) := by
  conv_lhs => lhs; rw [hk]
  simp only [evalFivePrime, mul_pow, ← pow_mul]

lemma fivePrime_mul_raw (a1 b1 c1 d1 f1 a2 b2 c2 d2 f2 : ℕ) :
    (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
      (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2) =
      2 ^ (a1 + a2) * 3 ^ (b1 + b2) * 5 ^ (c1 + c2) * 7 ^ (d1 + d2) * 11 ^ (f1 + f2) := by
  calc (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ f1) *
          (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ f2)
      = (2 ^ a1 * 2 ^ a2) * (3 ^ b1 * 3 ^ b2) * (5 ^ c1 * 5 ^ c2) *
          (7 ^ d1 * 7 ^ d2) * (11 ^ f1 * 11 ^ f2) := by ac_rfl
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

lemma evalFivePrime_mul (e1 e2 : ℕ × ℕ × ℕ × ℕ × ℕ) :
    evalFivePrime e1 * evalFivePrime e2 =
      evalFivePrime (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2.1 + e2.2.2.1,
        e1.2.2.2.1 + e2.2.2.2.1, e1.2.2.2.2 + e2.2.2.2.2) :=
  fivePrime_mul_raw _ _ _ _ _ _ _ _ _ _

lemma evalFivePrime_pow (e : ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ) :
    (evalFivePrime e) ^ m =
      evalFivePrime (e.1 * m, e.2.1 * m, e.2.2.1 * m, e.2.2.2.1 * m, e.2.2.2.2 * m) := by
  dsimp [evalFivePrime]
  simp only [mul_pow, ← pow_mul]

def foldFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e acc => evalFivePrime e * acc) 1

def sumFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  es.foldr (fun e acc =>
    (e.1 + acc.1, e.2.1 + acc.2.1, e.2.2.1 + acc.2.2.1,
     e.2.2.2.1 + acc.2.2.2.1, e.2.2.2.2 + acc.2.2.2.2)) (0, 0, 0, 0, 0)

theorem foldFivePrime_eq_evalFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    foldFivePrime es = evalFivePrime (sumFivePrime es) := by
  induction es with
  | nil => simp [foldFivePrime, sumFivePrime, evalFivePrime]
  | cons e rest ih =>
    change evalFivePrime e * foldFivePrime rest = evalFivePrime (e.1 + (sumFivePrime rest).1,
      e.2.1 + (sumFivePrime rest).2.1, e.2.2.1 + (sumFivePrime rest).2.2.1,
      e.2.2.2.1 + (sumFivePrime rest).2.2.2.1, e.2.2.2.2 + (sumFivePrime rest).2.2.2.2)
    rw [ih]
    exact evalFivePrime_mul e (sumFivePrime rest)

def checkSelfPowFivePrime (es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  es.all (fun t => t.1 == 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2.1 * 7 ^ t.2.2.2.2.1 * 11 ^ t.2.2.2.2.2)

lemma listSelfPow_eq_foldFivePrime :
    ∀ es : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), checkSelfPowFivePrime es = true →
      listSelfPow (es.map Prod.fst) =
        foldFivePrime (es.map fun t =>
          (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1))
  | [], _ => rfl
  | t :: rest, h => by
    simp only [checkSelfPowFivePrime, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := listSelfPow_eq_foldFivePrime rest h.2
    change t.1 ^ t.1 * listSelfPow (rest.map Prod.fst) =
      evalFivePrime (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1) *
        foldFivePrime (rest.map _)
    rw [factor_fivePrime_selfPow _ _ _ _ _ t.1 h.1, ih]

private def pos27720Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(27720, 3, 2, 1, 1, 1), (4620, 2, 1, 1, 1, 1), (2772, 2, 2, 0, 1, 1), (1848, 3, 1, 0, 1, 1),
   (1320, 3, 1, 1, 0, 1), (1260, 2, 2, 1, 1, 0), (990, 1, 2, 1, 0, 1), (792, 3, 2, 0, 0, 1),
   (770, 1, 0, 1, 1, 1), (504, 3, 2, 0, 1, 0), (462, 1, 1, 0, 1, 1), (315, 0, 2, 1, 1, 0),
   (308, 2, 0, 0, 1, 1), (308, 2, 0, 0, 1, 1), (280, 3, 0, 1, 1, 0), (280, 3, 0, 1, 1, 0),
   (231, 0, 1, 0, 1, 1), (220, 2, 0, 1, 0, 1), (220, 2, 0, 1, 0, 1), (220, 2, 0, 1, 0, 1),
   (180, 2, 2, 1, 0, 0), (165, 0, 1, 1, 0, 1), (132, 2, 1, 0, 0, 1), (132, 2, 1, 0, 0, 1),
   (132, 2, 1, 0, 0, 1), (126, 1, 2, 0, 1, 0), (126, 1, 2, 0, 1, 0), (126, 1, 2, 0, 1, 0),
   (105, 0, 1, 1, 1, 0), (99, 0, 2, 0, 0, 1), (88, 3, 0, 0, 0, 1), (84, 2, 1, 0, 1, 0),
   (84, 2, 1, 0, 1, 0), (84, 2, 1, 0, 1, 0), (66, 1, 1, 0, 0, 1), (60, 2, 1, 1, 0, 0),
   (60, 2, 1, 1, 0, 0), (55, 0, 0, 1, 0, 1), (55, 0, 0, 1, 0, 1), (40, 3, 0, 1, 0, 0),
   (36, 2, 2, 0, 0, 0), (36, 2, 2, 0, 0, 0), (36, 2, 2, 0, 0, 0), (30, 1, 1, 1, 0, 0),
   (24, 3, 1, 0, 0, 0), (24, 3, 1, 0, 0, 0), (24, 3, 1, 0, 0, 0), (22, 1, 0, 0, 0, 1),
   (22, 1, 0, 0, 0, 1), (15, 0, 1, 1, 0, 0), (14, 1, 0, 0, 1, 0), (10, 1, 0, 1, 0, 0),
   (10, 1, 0, 1, 0, 0), (10, 1, 0, 1, 0, 0), (4, 2, 0, 0, 0, 0)]

private def neg27720Factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(13860, 2, 2, 1, 1, 1), (9240, 3, 1, 1, 1, 1), (5544, 3, 2, 0, 1, 1), (3960, 3, 2, 1, 0, 1),
   (2520, 3, 2, 1, 1, 0), (1540, 2, 0, 1, 1, 1), (1386, 1, 2, 0, 1, 1), (1155, 0, 1, 1, 1, 1),
   (924, 2, 1, 0, 1, 1), (924, 2, 1, 0, 1, 1), (660, 2, 1, 1, 0, 1), (630, 1, 2, 1, 1, 0),
   (440, 3, 0, 1, 0, 1), (396, 2, 2, 0, 0, 1), (330, 1, 1, 1, 0, 1), (264, 3, 1, 0, 0, 1),
   (264, 3, 1, 0, 0, 1), (264, 3, 1, 0, 0, 1), (252, 2, 2, 0, 1, 0), (252, 2, 2, 0, 1, 0),
   (252, 2, 2, 0, 1, 0), (210, 1, 1, 1, 1, 0), (168, 3, 1, 0, 1, 0), (154, 1, 0, 0, 1, 1),
   (154, 1, 0, 0, 1, 1), (154, 1, 0, 0, 1, 1), (140, 2, 0, 1, 1, 0), (120, 3, 1, 1, 0, 0),
   (120, 3, 1, 1, 0, 0), (110, 1, 0, 1, 0, 1), (110, 1, 0, 1, 0, 1), (110, 1, 0, 1, 0, 1),
   (90, 1, 2, 1, 0, 0), (90, 1, 2, 1, 0, 0), (90, 1, 2, 1, 0, 0), (77, 0, 0, 0, 1, 1),
   (72, 3, 2, 0, 0, 0), (72, 3, 2, 0, 0, 0), (72, 3, 2, 0, 0, 0), (63, 0, 2, 0, 1, 0),
   (44, 2, 0, 0, 0, 1), (44, 2, 0, 0, 0, 1), (44, 2, 0, 0, 0, 1), (35, 0, 0, 1, 1, 0),
   (33, 0, 1, 0, 0, 1), (33, 0, 1, 0, 0, 1), (33, 0, 1, 0, 0, 1), (28, 2, 0, 0, 1, 0),
   (28, 2, 0, 0, 1, 0), (28, 2, 0, 0, 1, 0), (21, 0, 1, 0, 1, 0), (20, 2, 0, 1, 0, 0),
   (20, 2, 0, 1, 0, 0), (20, 2, 0, 1, 0, 0), (18, 1, 2, 0, 0, 0), (12, 2, 1, 0, 0, 0),
   (12, 2, 1, 0, 0, 0), (12, 2, 1, 0, 0, 0), (11, 0, 0, 0, 0, 1), (5, 0, 0, 1, 0, 0),
   (5, 0, 0, 1, 0, 0), (5, 0, 0, 1, 0, 0), (3, 0, 1, 0, 0, 0), (2, 1, 0, 0, 0, 0),
   (2, 1, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0),
   (1, 0, 0, 0, 0, 0)]

private theorem selfPow_pos27720_cert :
    listSelfPow (pos27720.map (27720 / ·)) = evalFivePrime (123592, 79938, 39010, 42427, 43769) := by
  have hmap : pos27720.map (27720 / ·) = pos27720Factors.map Prod.fst := by decide
  have hfac : checkSelfPowFivePrime pos27720Factors = true := by decide
  have hsum : sumFivePrime (pos27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (123592, 79938, 39010, 42427, 43769) := by decide
  rw [hmap, listSelfPow_eq_foldFivePrime _ hfac, foldFivePrime_eq_evalFivePrime, hsum]

private theorem selfPow_neg27720_cert :
    listSelfPow (neg27720.map (27720 / ·)) = evalFivePrime (112026, 74040, 35635, 39739, 42262) := by
  have hmap : neg27720.map (27720 / ·) = neg27720Factors.map Prod.fst := by decide
  have hfac : checkSelfPowFivePrime neg27720Factors = true := by decide
  have hsum : sumFivePrime (neg27720Factors.map fun t =>
      (t.2.1 * t.1, t.2.2.1 * t.1, t.2.2.2.1 * t.1, t.2.2.2.2.1 * t.1, t.2.2.2.2.2 * t.1)) =
      (112026, 74040, 35635, 39739, 42262) := by decide
  rw [hmap, listSelfPow_eq_foldFivePrime _ hfac, foldFivePrime_eq_evalFivePrime, hsum]

theorem selfPow_ratio27720_cert :
    listSelfPow (pos27720.map (27720 / ·)) = ratio27720 * listSelfPow (neg27720.map (27720 / ·)) := by
  rw [selfPow_pos27720_cert, selfPow_neg27720_cert, ratio27720, evalFivePrime_mul]
  congr 1

/-- Gear-3 Chebyshev step inequality at `L = 27720, M₁ = 220`:
`lcmUpTo (27720 * T) ≤ lcmUpTo (126 * T) * ((47756 * T + 1)^54 * ratio27720^T)`. -/
theorem lcmUpTo_27720_mul_le (T : ℕ) :
    lcmUpTo (27720 * T) ≤ lcmUpTo (126 * T) * ((47756 * T + 1) ^ 54 * ratio27720 ^ T) := by
  have h := chebyshev_mul_lcm_le cheb27720_valid (by decide : pos27720 ≠ []) selfPow_ratio27720_cert T
  have hdiv : 27720 * T / 220 = 126 * T := by omega
  have hsum : (pos27720.map (27720 / ·)).sum = 47756 := by decide
  have hlen : pos27720.length - 1 = 54 := by decide
  rwa [hdiv, hsum, hlen] at h

end CollatzAnalytic.LcmBase2848Cert

/- APAF Bioinformatics | LcmBase2848Cert.lean | Approved | 2026-12-07 -/
