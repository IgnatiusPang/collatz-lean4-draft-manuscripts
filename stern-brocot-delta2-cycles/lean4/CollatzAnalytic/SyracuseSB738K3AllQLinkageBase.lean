/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-!
# Signed Kronecker Base-`B` Bridge and Exact All-`q` `(3, 3, 1)` `K_3` Linkage (`SB-740` Module 1b)

Companion module factored out of `SyracuseSB738AllQBridgeAndToeplitzEll1Base` (`≤ 450` L,
zero `maxHeartbeats`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `MeasureTheory`, zero `Padic`,
zero legacy hub imports). Proves exact all-`q ∈ (0, 1)` identity and strict negativity for
`SB-739` `k3P3D1FoldedOReal q` via a single kernel-checked signed Kronecker evaluation at `B = 2^48`.
-/

namespace CollatzAnalytic.SyracuseSB738K3AllQLinkageBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase

/-! ## 1. Signed Kronecker Base-`B` Polynomial Uniqueness Bridge -/

/-- Exact `ℓ¹` coefficient norm of an integer polynomial list. -/
def polyL1 : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + polyL1 cs

lemma polyCoeff_abs_le_l1 {xs : List ℤ} {c : ℤ} (hc : c ∈ xs) : c.natAbs ≤ polyL1 xs := by
  induction xs with
  | nil => simp at hc
  | cons a xs ih =>
      simp only [List.mem_cons] at hc; simp only [polyL1]
      exact hc.elim (fun h => h ▸ Nat.le_add_right ..) (fun h => (ih h).trans (Nat.le_add_left ..))

lemma polyL1_neg (xs : List ℤ) : polyL1 (polyNegZ xs) = polyL1 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change (-a).natAbs + polyL1 (polyNegZ xs) = a.natAbs + polyL1 xs; rw [Int.natAbs_neg, ih]

lemma polyL1_add_le : ∀ (xs ys : List ℤ), polyL1 (polyAddZ xs ys) ≤ polyL1 xs + polyL1 ys
  | [], ys => by simp [polyAddZ, polyL1]
  | _ :: _, [] => by simp [polyAddZ, polyL1]
  | a :: xs, b :: ys => by
      have ih := polyL1_add_le xs ys; have hab := Int.natAbs_add_le a b; simp only [polyAddZ, polyL1]; omega

lemma polyL1_sub_le (xs ys : List ℤ) : polyL1 (polySubZ xs ys) ≤ polyL1 xs + polyL1 ys :=
  (polyL1_add_le xs (polyNegZ ys)).trans (by rw [polyL1_neg])

lemma polyL1_scale (c : ℤ) (xs : List ℤ) : polyL1 (polyScaleZ c xs) = c.natAbs * polyL1 xs := by
  induction xs with
  | nil => simp [polyScaleZ, polyL1]
  | cons a xs ih => change (c * a).natAbs + polyL1 (polyScaleZ c xs) = c.natAbs * (a.natAbs + polyL1 xs); rw [Int.natAbs_mul, ih, mul_add]

lemma polyL1_shift (k : ℕ) (xs : List ℤ) : polyL1 (polyShiftZ k xs) = polyL1 xs := by
  induction k with | zero => rfl | succ k ih => simp [polyShiftZ, polyL1, ih]

lemma polyL1_mul_le : ∀ (xs ys : List ℤ), polyL1 (polyMulZ xs ys) ≤ polyL1 xs * polyL1 ys
  | [], _ => by simp [polyMulZ, polyL1]
  | a :: xs, ys => by
      have h1 := polyL1_add_le (polyScaleZ a ys) (0 :: polyMulZ xs ys)
      have h2 := polyL1_mul_le xs ys; rw [polyL1_scale] at h1
      simp only [polyMulZ, polyL1, Int.natAbs_zero, zero_add] at h1 ⊢; nlinarith

lemma polyL1_listSum_le {α : Type*} (ls : List α) (f : α → List ℤ) (M : ℕ) (hf : ∀ a ∈ ls, polyL1 (f a) ≤ M) :
    polyL1 (ls.foldr (fun a acc => polyAddZ (f a) acc) []) ≤ ls.length * M := by
  induction ls with
  | nil => simp [polyL1]
  | cons a ls ih =>
      have h1 := polyL1_add_le (f a) (ls.foldr (fun b acc => polyAddZ (f b) acc) [])
      have h2 := hf a (by simp); have h3 := ih (fun b hb => hf b (by simp [hb]))
      simp only [List.foldr_cons, List.length_cons, Nat.succ_mul]; omega

/-- Signed uniqueness: if `|c| < B` for all `c ∈ xs` and `evalPolyList xs B = 0`, then `xs` vanishes identically. -/
theorem evalPolyList_zero_of_abs_lt_base {B : ℤ} (hB : 0 < B) (xs : List ℤ)
    (habs : ∀ c ∈ xs, c.natAbs < B.toNat) (heval : evalPolyList xs B = 0)
    {R : Type*} [CommRing R] (x : R) : evalPolyList xs x = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalPolyList_cons, Int.cast_id] at heval ⊢
      have hdvd : B.toNat ∣ c.natAbs := by
        have h1 : B ∣ c := ⟨-evalPolyList cs B, by linarith⟩
        have h2 : (B.toNat : ℤ) ∣ c := by rwa [Int.toNat_of_nonneg hB.le]
        exact Int.natCast_dvd_natCast.mp (by rwa [← Int.dvd_natAbs] at h2)
      have hc0 : c = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd (habs c (by simp)))
      have hcs0 : evalPolyList cs B = 0 := by rw [hc0, zero_add] at heval; exact (mul_eq_zero.mp heval).resolve_left hB.ne'
      simp [hc0, ih (fun d hd => habs d (by simp [hd])) hcs0]

/-- Signed Kronecker identity test: `polyL1 xs + polyL1 ys < B` and `xs(B) = ys(B)` imply `xs(x) = ys(x)` everywhere. -/
theorem evalPolyList_eq_of_abs_lt_eval_base_eq {B : ℤ} (hB : 0 < B) (xs ys : List ℤ)
    (hl1 : polyL1 xs + polyL1 ys < B.toNat) (heval : evalPolyList xs B = evalPolyList ys B)
    {R : Type*} [CommRing R] (x : R) : evalPolyList xs x = evalPolyList ys x :=
  sub_eq_zero.mp <| by
    rw [← evalPolyList_polySubZ]
    exact evalPolyList_zero_of_abs_lt_base hB (polySubZ xs ys)
      (fun _ hc => ((polyCoeff_abs_le_l1 hc).trans (polyL1_sub_le xs ys)).trans_lt hl1)
      (by rw [evalPolyList_polySubZ, heval, sub_self]) x

/-! ## 2. Exact Polynomial Builders for `g12Real3`, `g23Real3`, `g34Real3` -/

/-- Modular exponentiation `b ^ e % m` suitable for fast kernel reduction. -/
def powModNat (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | k + 1, m => (b * powModNat b k m) % m

private lemma powModNat_eq (b e m : ℕ) : powModNat b e m = (b ^ e) % m := by
  induction e with | zero => simp [powModNat] | succ k ih => rw [powModNat, ih, Nat.mul_mod_mod, ← pow_succ']

/-- Polynomial `∑_{s < om} [((iv^(s+1)) % M) = r % M] * q^s`. -/
def h1SumPoly3 (M iv om r : ℕ) : List ℤ :=
  (List.range om).foldr (fun s acc =>
    polyAddZ (if powModNat iv (s + 1) M == r % M then polyShiftZ s [1] else []) acc) []

/-- Exact polynomial numerator of `g12Real3 q r` over `g_6(q)`. -/
def g12Poly3 (r : ℕ) : List ℤ :=
  polySubZ (polyScaleZ 6 (h1SumPoly3 9 5 6 r)) (polyScaleZ 2 (polyMulZ [1, 0, 1, 0, 1] (h1SumPoly3 3 2 2 r)))

/-- Exact single-step `K_3` polynomial transition from mod `3^m` to mod `3^(m+1)`. -/
def kpRawPoly3 (M om : ℕ) (f : ℕ → List ℤ) (r : ℕ) : List ℤ :=
  (List.range om).foldr (fun s acc =>
    let z := (powModNat 2 (s + 1) M * r) % M
    polyAddZ (if z % 3 == 1 && (z / 3) % 3 != 0 then polyShiftZ s (f (z / 3)) else []) acc) []

def g23Poly3 (r : ℕ) : List ℤ := kpRawPoly3 27 18 g12Poly3 r
def g34Poly3 (r : ℕ) : List ℤ := kpRawPoly3 81 54 g23Poly3 r

/-- Exact sum-of-squares polynomial `∑_{r < M, r % 3 ≠ 0} (f r)^2`. -/
def normSqPoly3 (M : ℕ) (f : ℕ → List ℤ) : List ℤ :=
  (List.range M).foldr (fun r acc => polyAddZ (if r % 3 == 0 then [] else polyMulZ (f r) (f r)) acc) []

private lemma foldr_add_eval {R : Type*} [CommRing R] {α : Type*} (ls : List α) (f : α → List ℤ) (x : R) :
    evalPolyList (ls.foldr (fun a acc => polyAddZ (f a) acc) []) x = (ls.map fun a => evalPolyList (f a) x).sum := by
  induction ls with | nil => simp | cons a ls ih => simp [evalPolyList_polyAddZ, ih]

private lemma foldr_map_eq {α : Type*} (ls : List α) (f : α → List ℤ) (g : α → ℤ) (B : ℤ)
    (h : ∀ a ∈ ls, evalPolyList (f a) B = g a) :
    evalPolyList (ls.foldr (fun a acc => polyAddZ (f a) acc) []) B = ls.foldr (fun a acc => g a + acc) 0 := by
  rw [foldr_add_eval]
  induction ls with
  | nil => simp
  | cons a ls ih => simp only [List.map_cons, List.sum_cons, List.foldr_cons]; rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private lemma ord2_3 : orderOf (2 : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact orderOf_eq_prime (by decide) (by decide)

private lemma ord2_3pow (d : ℕ) : orderOf (2 : ZMod (3 ^ (d + 1))) = 3 ^ d * 2 := by
  rw [ord_two_mod_prime_pow_eq_of_non_wieferich (by decide) (by decide) (by decide) d, ord2_3]

private lemma inv2_3pow_eq (M iv : ℕ) [NeZero M] (hodd : Nat.Coprime 2 M) (h : (2 * iv) % M = 1 % M) :
    (iv : ZMod M) = (2 : ZMod M)⁻¹ := by
  rcases (ZMod.isUnit_iff_coprime 2 M).2 hodd with ⟨u, hu⟩
  have h2i : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
    rw [show (2 : ZMod M) = (u : ZMod M) from hu.symm, ZMod.inv_coe_unit u, Units.mul_inv]
  have h1 : (2 : ZMod M) * (iv : ZMod M) = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 * iv) 1 M).2 h
  calc (iv : ZMod M) = (2 : ZMod M)⁻¹ * ((2 : ZMod M) * (iv : ZMod M)) := by rw [← mul_assoc, mul_comm (2 : ZMod M)⁻¹, h2i, one_mul]
    _ = (2 : ZMod M)⁻¹ := by rw [h1, mul_one]

private lemma eval_h1SumPoly3 (M iv om r : ℕ) [NeZero M] (hodd : Nat.Coprime 2 M) (hinv : (2 * iv) % M = 1 % M) (q : ℝ) :
    evalPolyList (h1SumPoly3 M iv om r) q =
      ∑ s ∈ Finset.range om, if ((2 : ZMod M)⁻¹) ^ (s + 1) = (r : ZMod M) then q ^ s else 0 := by
  have hi : (iv : ZMod M) = (2 : ZMod M)⁻¹ := inv2_3pow_eq M iv hodd hinv
  unfold h1SumPoly3; rw [foldr_add_eval, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hiff : (powModNat iv (s + 1) M == r % M) = true ↔ ((2 : ZMod M)⁻¹) ^ (s + 1) = (r : ZMod M) := by
    rw [beq_iff_eq, powModNat_eq, ← hi, ← Nat.cast_pow]; exact (ZMod.natCast_eq_natCast_iff (iv ^ (s + 1)) r M).symm
  by_cases h : (powModNat iv (s + 1) M == r % M) = true
  · simp [h, hiff.mp h, evalPolyList_polyShiftZ]
  · simp [h, show ((2 : ZMod M)⁻¹) ^ (s + 1) ≠ (r : ZMod M) from fun he => h (hiff.mpr he)]

private lemma eval_kpRawPoly3 (M om : ℕ) (f : ℕ → List ℤ) (r : ℕ) (q : ℝ) :
    evalPolyList (kpRawPoly3 M om f r) q =
      ∑ s ∈ Finset.range om, let z := (2 ^ (s + 1) * r) % M
        if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then q ^ s * evalPolyList (f (z / 3)) q else 0 := by
  unfold kpRawPoly3; rw [foldr_add_eval, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hz : (powModNat 2 (s + 1) M * r) % M = (2 ^ (s + 1) * r) % M := by rw [powModNat_eq, Nat.mod_mul_mod]
  dsimp only; rw [hz]
  by_cases h : ((2 ^ (s + 1) * r) % M) % 3 = 1 ∧ (((2 ^ (s + 1) * r) % M) / 3) % 3 ≠ 0
  · simp [h, evalPolyList_polyShiftZ]
  · have hb : ((((2 ^ (s + 1) * r) % M) % 3 == 1) && ((((2 ^ (s + 1) * r) % M) / 3) % 3 != 0)) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h1 : ((2 ^ (s + 1) * r) % M) % 3 = 1
      · right; simp [show (((2 ^ (s + 1) * r) % M) / 3) % 3 = 0 by tauto]
      · left; simp [h1]
    simp [h, hb]

private lemma eval_normSqPoly3 (M : ℕ) (f : ℕ → List ℤ) (q : ℝ) :
    evalPolyList (normSqPoly3 M f) q = ∑ r ∈ Finset.range M, if r % 3 ≠ 0 then (evalPolyList (f r) q) ^ 2 else 0 := by
  unfold normSqPoly3; rw [foldr_add_eval, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact Finset.sum_congr rfl fun r _ => by by_cases h : r % 3 = 0 <;> simp [h, evalPolyList_polyMulZ, sq]

/-! ## 3. `ℓ¹` Norm Bounds and Single Kernel Check at `B = 2 ^ 48` -/

private def cyc2L : List ℤ := [1, 0, 1, 0, 1]
private def cyc6L : List ℤ := polyAddZ [1] (polyAddZ (polyShiftZ 6 [1]) (polyShiftZ 12 [1]))
private def cyc18L : List ℤ := polyAddZ [1] (polyAddZ (polyShiftZ 18 [1]) (polyShiftZ 36 [1]))

private lemma polyL1_h1Sum_le (M iv om r : ℕ) : polyL1 (h1SumPoly3 M iv om r) ≤ om := by
  simpa [h1SumPoly3] using polyL1_listSum_le (List.range om)
    (fun s => if powModNat iv (s + 1) M == r % M then polyShiftZ s [1] else []) 1
    (fun _ _ => by split_ifs <;> simp [polyL1_shift, polyL1])

private lemma polyL1_g12_le (r : ℕ) : polyL1 (g12Poly3 r) ≤ 48 := by
  unfold g12Poly3
  have h1 := polyL1_sub_le (polyScaleZ 6 (h1SumPoly3 9 5 6 r)) (polyScaleZ 2 (polyMulZ cyc2L (h1SumPoly3 3 2 2 r)))
  rw [polyL1_scale, polyL1_scale] at h1
  have h2 := polyL1_mul_le cyc2L (h1SumPoly3 3 2 2 r)
  have h3 := polyL1_h1Sum_le 9 5 6 r; have h4 := polyL1_h1Sum_le 3 2 2 r
  rw [show polyL1 cyc2L = 3 by decide] at h2
  rw [show (6 : ℤ).natAbs = 6 by decide, show (2 : ℤ).natAbs = 2 by decide] at h1
  change polyL1 (polySubZ (polyScaleZ 6 (h1SumPoly3 9 5 6 r)) (polyScaleZ 2 (polyMulZ cyc2L (h1SumPoly3 3 2 2 r)))) ≤ 48; omega

private lemma polyL1_kpRaw_le (M om : ℕ) (f : ℕ → List ℤ) (B : ℕ) (hf : ∀ r, polyL1 (f r) ≤ B) (r : ℕ) :
    polyL1 (kpRawPoly3 M om f r) ≤ om * B := by
  simpa [kpRawPoly3] using polyL1_listSum_le (List.range om)
    (fun s => let z := (powModNat 2 (s + 1) M * r) % M
      if z % 3 == 1 && (z / 3) % 3 != 0 then polyShiftZ s (f (z / 3)) else []) B
    (fun _ _ => by dsimp only; split_ifs <;> simp [polyL1_shift, hf, polyL1])

private lemma polyL1_normSq_le (M : ℕ) (f : ℕ → List ℤ) (B : ℕ) (hf : ∀ r, polyL1 (f r) ≤ B) :
    polyL1 (normSqPoly3 M f) ≤ M * (B * B) := by
  simpa [normSqPoly3] using polyL1_listSum_le (List.range M)
    (fun r => if r % 3 == 0 then [] else polyMulZ (f r) (f r)) (B * B)
    (fun r _ => by split_ifs; simp [polyL1]; exact (polyL1_mul_le (f r) (f r)).trans (Nat.mul_le_mul (hf r) (hf r)))

private def g54L : List ℤ := polyMulZ (polyMulZ (polyMulZ [1, 1] cyc2L) cyc6L) cyc18L
private def qdenL : List ℤ :=
  let p1p2 := polyMulZ [1, 1] [1, 1]
  polyMulZ (polyMulZ (polyMulZ (polyMulZ p1p2 p1p2) p1p2) (polyMulZ (polyMulZ cyc2L cyc2L) (polyMulZ cyc2L cyc2L)))
    (polyMulZ (polyMulZ cyc6L cyc6L) cyc18L)
private def p1m5L : List ℤ := let p1m2 := polyMulZ [1, -1] [1, -1]; polyMulZ (polyMulZ p1m2 p1m2) [1, -1]
private def lhs331Poly : List ℤ :=
  polyScaleZ 3 (polySubZ (polyMulZ [1, 1] (normSqPoly3 81 g34Poly3))
    (polyMulZ (polyMulZ [1, -1] (polyMulZ g54L g54L)) (normSqPoly3 27 g23Poly3)))
private def rhs331Poly : List ℤ := polyScaleZ 2 (polyMulZ qdenL (polyShiftZ 3 (polyMulZ p1m5L core331)))

private lemma polyL1_lhs_rhs_lt_2_48 : polyL1 lhs331Poly + polyL1 rhs331Poly < (2 ^ 48 : ℕ) := by
  have hg23 : ∀ r, polyL1 (g23Poly3 r) ≤ 864 := polyL1_kpRaw_le 27 18 g12Poly3 48 polyL1_g12_le
  have hg34 : ∀ r, polyL1 (g34Poly3 r) ≤ 46656 := polyL1_kpRaw_le 81 54 g23Poly3 864 hg23
  have hn23 := polyL1_normSq_le 27 g23Poly3 864 hg23
  have hn34 := polyL1_normSq_le 81 g34Poly3 46656 hg34
  have hg54 : polyL1 g54L ≤ 54 := by decide
  have hqden : polyL1 qdenL ≤ 139968 := by decide +kernel
  have hpm : polyL1 p1m5L ≤ 32 := by decide
  have hcore : polyL1 core331 ≤ 30000 := by decide +kernel
  have hp1p : polyL1 [1, 1] = 2 := by decide
  have hp1m : polyL1 [1, -1] = 2 := by decide
  have hL : polyL1 lhs331Poly ≤ 3 * (2 * (81 * (46656 * 46656)) + 2 * (54 * 54) * (27 * (864 * 864))) := by
    unfold lhs331Poly; rw [polyL1_scale]
    have h1 := polyL1_sub_le (polyMulZ [1, 1] (normSqPoly3 81 g34Poly3)) (polyMulZ (polyMulZ [1, -1] (polyMulZ g54L g54L)) (normSqPoly3 27 g23Poly3))
    have h2 := polyL1_mul_le [1, 1] (normSqPoly3 81 g34Poly3)
    have h3 := polyL1_mul_le (polyMulZ [1, -1] (polyMulZ g54L g54L)) (normSqPoly3 27 g23Poly3)
    have h4 := polyL1_mul_le [1, -1] (polyMulZ g54L g54L); have h5 := polyL1_mul_le g54L g54L
    rw [hp1p] at h2; rw [hp1m] at h4; rw [show (3 : ℤ).natAbs = 3 by decide]; nlinarith
  have hR : polyL1 rhs331Poly ≤ 2 * (139968 * (32 * 30000)) := by
    unfold rhs331Poly; rw [polyL1_scale]
    have h1 := polyL1_mul_le qdenL (polyShiftZ 3 (polyMulZ p1m5L core331)); rw [polyL1_shift] at h1
    have h2 := polyL1_mul_le p1m5L core331; rw [show (2 : ℤ).natAbs = 2 by decide]; nlinarith
  omega

private def evG12 (B : ℤ) (r : ℕ) : ℤ :=
  (6 : ℤ) * ((List.range 6).foldr (fun s acc => (if powModNat 5 (s + 1) 9 == r % 9 then B ^ s else 0) + acc) 0) -
  (2 : ℤ) * (1 + B ^ 2 + B ^ 4) * ((List.range 2).foldr (fun s acc => (if powModNat 2 (s + 1) 3 == r % 3 then B ^ s else 0) + acc) 0)

private def evKp (M om : ℕ) (B : ℤ) (fv : List ℤ) (r : ℕ) : ℤ :=
  (List.range om).foldr (fun s acc =>
    let z := (powModNat 2 (s + 1) M * r) % M
    (if z % 3 == 1 && (z / 3) % 3 != 0 then B ^ s * fv.getD (z / 3) 0 else 0) + acc) 0

private def evLhs331 (B : ℤ) : ℤ :=
  let g12v := (List.range 9).map (fun x => if x % 3 == 0 then 0 else evG12 B x)
  let g23v := (List.range 27).map (fun x => if x % 3 == 0 then 0 else evKp 27 18 B g12v x)
  let n23 := (List.range 27).foldr (fun r acc => (if r % 3 == 0 then 0 else g23v.getD r 0 * g23v.getD r 0) + acc) 0
  let n34 := (List.range 81).foldr (fun r acc => (if r % 3 == 0 then 0 else let v := evKp 81 54 B g23v r; v * v) + acc) 0
  let g54 := (1 + B) * (1 + B ^ 2 + B ^ 4) * (1 + B ^ 6 + B ^ 12) * (1 + B ^ 18 + B ^ 36)
  (3 : ℤ) * ((1 + B) * n34 - (1 - B) * g54 * g54 * n23)

private def evRhs331 (B : ℤ) : ℤ :=
  let c2 := 1 + B ^ 2 + B ^ 4; let c6 := 1 + B ^ 6 + B ^ 12; let c18 := 1 + B ^ 18 + B ^ 36
  (2 : ℤ) * ((1 + B) ^ 6 * c2 ^ 4 * c6 ^ 2 * c18) * B ^ 3 * (1 - B) ^ 5 * evalPolyList core331 B

private lemma k3_kron_check : evLhs331 (2 ^ 48) = evRhs331 (2 ^ 48) := by decide +kernel

private lemma eval_lhs331_eq_evLhs331 (B : ℤ) : evalPolyList lhs331Poly B = evLhs331 B := by
  have hg12 : ∀ r, evalPolyList (g12Poly3 r) B = evG12 B r := fun r => by
    unfold g12Poly3 evG12 h1SumPoly3
    simp only [evalPolyList_polySubZ, evalPolyList_polyScaleZ, evalPolyList_polyMulZ, evalPolyList_cons,
      evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    rw [foldr_map_eq (List.range 6) _ (fun s => if powModNat 5 (s + 1) 9 == r % 9 then B ^ s else 0) B (fun _ _ => by split_ifs <;> simp [evalPolyList_polyShiftZ]),
        foldr_map_eq (List.range 2) _ (fun s => if powModNat 2 (s + 1) 3 == r % 3 then B ^ s else 0) B (fun _ _ => by split_ifs <;> simp [evalPolyList_polyShiftZ])]; ring
  have hkp : ∀ (M om K : ℕ) (f : ℕ → List ℤ) (fv : List ℤ), M = 3 * K → 0 < K →
      (∀ x < K, x % 3 ≠ 0 → evalPolyList (f x) B = fv.getD x 0) →
      ∀ r, evalPolyList (kpRawPoly3 M om f r) B = evKp M om B fv r := fun M om K f fv hMK hK hfv r => by
    unfold kpRawPoly3 evKp; refine foldr_map_eq _ _ _ B fun s _ => ?_
    set z := (powModNat 2 (s + 1) M * r) % M
    by_cases h : (z % 3 == 1 && (z / 3) % 3 != 0) = true
    · simp only [h, ↓reduceIte, evalPolyList_polyShiftZ]
      have hnz : (z / 3) % 3 ≠ 0 := by simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.2
      rw [hfv (z / 3) (Nat.div_lt_of_lt_mul (hMK ▸ Nat.mod_lt _ (by omega))) hnz]
    · simp [h]
  have hg23 := hkp 27 18 9 g12Poly3 ((List.range 9).map (fun y => if y % 3 == 0 then 0 else evG12 B y))
    (by decide) (by decide) (fun x hx hnz => by simp [List.getD_eq_getElem?_getD, hx, hnz, hg12])
  have hg23v : ∀ x < 27, x % 3 ≠ 0 → evalPolyList (g23Poly3 x) B =
      ((List.range 27).map (fun y => if y % 3 == 0 then 0 else evKp 27 18 B
        ((List.range 9).map (fun z => if z % 3 == 0 then 0 else evG12 B z)) y)).getD x 0 :=
    fun x hx hnz => by simp [List.getD_eq_getElem?_getD, hx, hnz, g23Poly3, hg23]
  have hg34 := hkp 81 54 27 g23Poly3 _ (by decide) (by decide) (fun x hx hnz => hg23v x hx hnz)
  unfold lhs331Poly evLhs331 normSqPoly3 g54L cyc2L cyc6L cyc18L; dsimp only
  simp only [evalPolyList_polyScaleZ, evalPolyList_polySubZ, evalPolyList_polyMulZ, evalPolyList_polyAddZ,
    evalPolyList_polyShiftZ, evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one,
    Int.cast_neg, Int.cast_zero, Int.cast_ofNat]
  rw [foldr_map_eq (List.range 81) _ (fun r => if r % 3 == 0 then 0 else
        let v := evKp 81 54 B ((List.range 27).map (fun x => if x % 3 == 0 then 0 else evKp 27 18 B
          ((List.range 9).map (fun y => if y % 3 == 0 then 0 else evG12 B y)) x)) r; v * v) B
        (fun r _ => by by_cases hz : r % 3 = 0 <;> simp [hz, evalPolyList_polyMulZ, g34Poly3, hg34]),
      foldr_map_eq (List.range 27) _ (fun r => if r % 3 == 0 then 0 else
        ((List.range 27).map (fun x => if x % 3 == 0 then 0 else evKp 27 18 B
          ((List.range 9).map (fun y => if y % 3 == 0 then 0 else evG12 B y)) x)).getD r 0 *
        ((List.range 27).map (fun x => if x % 3 == 0 then 0 else evKp 27 18 B
          ((List.range 9).map (fun y => if y % 3 == 0 then 0 else evG12 B y)) x)).getD r 0) B
        (fun r hr => by by_cases hz : r % 3 = 0 <;> simp [hz, evalPolyList_polyMulZ, hg23v r (List.mem_range.mp hr)])]; ring

private lemma eval_rhs331_eq_evRhs331 (B : ℤ) : evalPolyList rhs331Poly B = evRhs331 B := by
  unfold rhs331Poly evRhs331 qdenL p1m5L cyc2L cyc6L cyc18L; dsimp only
  simp only [evalPolyList_polyScaleZ, evalPolyList_polyMulZ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ,
    evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_ofNat]; ring

private lemma k3_poly_id_real (q : ℝ) : evalPolyList lhs331Poly q = evalPolyList rhs331Poly q :=
  evalPolyList_eq_of_abs_lt_eval_base_eq (by norm_num : (0 : ℤ) < 2 ^ 48) lhs331Poly rhs331Poly
    polyL1_lhs_rhs_lt_2_48 (by rw [eval_lhs331_eq_evLhs331, eval_rhs331_eq_evRhs331, k3_kron_check]) q

/-! ## 4. Exact All-`q ∈ (0, 1)` `(3, 3, 1)` Linkage and Negativity -/

/-- Exact all-`q ∈ (0, 1)` rational linkage between `SB-739` `k3P3D1FoldedOReal q` and `core331 / d54Poly q`. -/
theorem k3P3D1FoldedOReal_eq_core331_div_d54_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    k3P3D1FoldedOReal q = q ^ 3 * (1 - q) ^ 5 * evalPolyList core331 q / d54Poly q := by
  have ho3 := ord2_3; have ho9 : orderOf (2 : ZMod 9) = 6 := ord2_3pow 1
  have ho27 : orderOf (2 : ZMod 27) = 18 := ord2_3pow 2; have ho81 : orderOf (2 : ZMod 81) = 54 := ord2_3pow 3
  set c2 := 1 + q ^ 2 + q ^ 4; set c6 := 1 + q ^ 6 + q ^ 12; set c18 := 1 + q ^ 18 + q ^ 36
  have hq2 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
  have hq6 : 1 - q ^ 6 = (1 - q) * ((1 + q) * c2) := by dsimp only [c2]; ring
  have hq18 : 1 - q ^ 18 = (1 - q) * ((1 + q) * c2 * c6) := by dsimp only [c2, c6]; ring
  have hq54 : 1 - q ^ 54 = (1 - q) * ((1 + q) * c2 * c6 * c18) := by dsimp only [c2, c6, c18]; ring
  have h1mq_ne : 1 - q ≠ 0 := by linarith
  have h1pq_ne : 1 + q ≠ 0 := by linarith
  have hc2_ne : c2 ≠ 0 := by dsimp only [c2]; positivity
  have hc6_ne : c6 ≠ 0 := by dsimp only [c6]; positivity
  have hc18_ne : c18 ≠ 0 := by dsimp only [c18]; positivity
  have hg12_r : ∀ r : ℕ, g12Real3 q r = evalPolyList (g12Poly3 r) q / ((1 + q) * c2) := fun r => by
    unfold g12Real3 h1Real3 g12Poly3
    simp only [ho9, ho3, evalPolyList_polySubZ, evalPolyList_polyScaleZ, evalPolyList_polyMulZ,
      evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    rw [← eval_h1SumPoly3 9 5 6 r (by decide) (by decide) q, ← eval_h1SumPoly3 3 2 2 (r % 3) (by decide) (by decide) q,
        show h1SumPoly3 3 2 2 (r % 3) = h1SumPoly3 3 2 2 r by unfold h1SumPoly3; simp, hq6, hq2]
    norm_num [c2]; field_simp [h1mq_ne, h1pq_ne, show 1 + q ^ 2 + q ^ 4 ≠ 0 by positivity]; ring
  have hg23_r : ∀ r : ℕ, g23Real3 q r = 3 * evalPolyList (g23Poly3 r) q / ((1 + q) ^ 2 * c2 ^ 2 * c6) := fun r => by
    unfold g23Real3 kpReal3 g23Poly3; simp only [show 3 ^ (2 + 1) = 27 by decide, ho27, eval_kpRawPoly3]
    rw [hq18, show (∑ s ∈ Finset.range 18, if ((2 ^ (s + 1) * r) % 27) % 3 = 1 ∧ (((2 ^ (s + 1) * r) % 27) / 3) % 3 ≠ 0
          then q ^ s * g12Real3 q (((2 ^ (s + 1) * r) % 27) / 3) else 0) =
        (∑ s ∈ Finset.range 18, if ((2 ^ (s + 1) * r) % 27) % 3 = 1 ∧ (((2 ^ (s + 1) * r) % 27) / 3) % 3 ≠ 0
          then q ^ s * evalPolyList (g12Poly3 (((2 ^ (s + 1) * r) % 27) / 3)) q else 0) / ((1 + q) * c2) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [hg12_r, mul_div_assoc]]
    field_simp [h1mq_ne, h1pq_ne, hc2_ne, hc6_ne]
  have hg34_r : ∀ r : ℕ, g34Real3 q r = 9 * evalPolyList (g34Poly3 r) q / ((1 + q) ^ 3 * c2 ^ 3 * c6 ^ 2 * c18) := fun r => by
    unfold g34Real3 kpReal3 g34Poly3; simp only [show 3 ^ (3 + 1) = 81 by decide, ho81, eval_kpRawPoly3]
    rw [hq54, show (∑ s ∈ Finset.range 54, if ((2 ^ (s + 1) * r) % 81) % 3 = 1 ∧ (((2 ^ (s + 1) * r) % 81) / 3) % 3 ≠ 0
          then q ^ s * g23Real3 q (((2 ^ (s + 1) * r) % 81) / 3) else 0) =
        3 * (∑ s ∈ Finset.range 54, if ((2 ^ (s + 1) * r) % 81) % 3 = 1 ∧ (((2 ^ (s + 1) * r) % 81) / 3) % 3 ≠ 0
          then q ^ s * evalPolyList (g23Poly3 (((2 ^ (s + 1) * r) % 81) / 3)) q else 0) / ((1 + q) ^ 2 * c2 ^ 2 * c6) by
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [hg23_r]; ring]
    field_simp [h1mq_ne, h1pq_ne, hc2_ne, hc6_ne, hc18_ne]; ring
  have hc2_e : evalPolyList cyc2L q = c2 := by simp [cyc2L, c2, evalPolyList_cons]; ring
  have hc6_e : evalPolyList cyc6L q = c6 := by simp [cyc6L, c6, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]; ring
  have hc18_e : evalPolyList cyc18L q = c18 := by simp [cyc18L, c18, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]; ring
  have hg54_e : evalPolyList g54L q = (1 + q) * c2 * c6 * c18 := by
    simp only [g54L, evalPolyList_polyMulZ, evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, mul_one, hc2_e, hc6_e, hc18_e]
  have hqden_e : evalPolyList qdenL q = (1 + q) ^ 6 * c2 ^ 4 * c6 ^ 2 * c18 := by
    simp only [qdenL, evalPolyList_polyMulZ, evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, mul_one, hc2_e, hc6_e, hc18_e]; ring
  have hp1m5_e : evalPolyList p1m5L q = (1 - q) ^ 5 := by
    simp only [p1m5L, evalPolyList_polyMulZ, evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_neg]; ring
  have hpid := k3_poly_id_real q; unfold lhs331Poly rhs331Poly at hpid
  simp only [evalPolyList_polyScaleZ, evalPolyList_polySubZ, evalPolyList_polyMulZ, evalPolyList_polyShiftZ,
    evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, mul_one,
    hg54_e, hqden_e, hp1m5_e] at hpid
  set n34 := evalPolyList (normSqPoly3 81 g34Poly3) q; set n23 := evalPolyList (normSqPoly3 27 g23Poly3) q
  set d3 := (1 + q) ^ 3 * c2 ^ 3 * c6 ^ 2 * c18; set d2 := (1 + q) ^ 2 * c2 ^ 2 * c6
  have hpid' : 3 * ((1 + q) * n34 - (1 - q) * ((1 + q) * c2 * c6 * c18) ^ 2 * n23) =
      2 * ((1 + q) ^ 6 * c2 ^ 4 * c6 ^ 2 * c18) * (q ^ 3 * ((1 - q) ^ 5 * evalPolyList core331 q)) := by linear_combination hpid
  have hSq : ∀ (M : ℕ) (f : ℕ → List ℤ) (g : ℕ → ℝ) (k : ℕ) (d : ℝ),
      (∀ r : ℕ, g r = (k : ℝ) * evalPolyList (f r) q / d) →
      (∑ r ∈ Finset.range M, if r % 3 ≠ 0 then (g r) ^ 2 else 0) = (k : ℝ) ^ 2 * evalPolyList (normSqPoly3 M f) q / d ^ 2 :=
    fun M f g k d hfg => by
      rw [eval_normSqPoly3, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : r % 3 ≠ 0; · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, hfg]; ring
      · simp only [h, ↓reduceIte, mul_zero, zero_div]
  have hhaar4 : haarNormSq3 4 (g34Real3 q) = (81 * n34 / d3 ^ 2) / 54 := by
    unfold haarNormSq3; rw [show 3 ^ 4 = 81 by decide, hSq 81 g34Poly3 (g34Real3 q) 9 d3 hg34_r]; norm_num; rfl
  have hhaar3 : haarNormSq3 3 (g23Real3 q) = (9 * n23 / d2 ^ 2) / 18 := by
    unfold haarNormSq3; rw [show 3 ^ 3 = 27 by decide, hSq 27 g23Poly3 (g23Real3 q) 3 d2 hg23_r]; norm_num; rfl
  unfold k3P3D1FoldedOReal d54Poly; rw [hhaar4, hhaar3]
  have hd3 : d3 ≠ 0 := by dsimp only [d3]; positivity
  have hd2 : d2 ≠ 0 := by dsimp only [d2]; positivity
  have hd54 : (1 + q) * c2 ^ 2 * c6 ^ 2 * c18 ≠ 0 := by positivity
  rw [show (81 * n34 / d3 ^ 2) / 54 - 3 * (1 - q) / (1 + q) * ((9 * n23 / d2 ^ 2) / 18) =
      3 * ((1 + q) * n34 - (1 - q) * ((1 + q) * c2 * c6 * c18) ^ 2 * n23) / (2 * (1 + q) * d3 ^ 2) by
      dsimp only [d3, d2]; field_simp [h1pq_ne, hc2_ne, hc6_ne, hc18_ne]; ring,
      div_eq_div_iff (by positivity) hd54]
  dsimp only [d3]; linear_combination ((1 + q) * c2 ^ 2 * c6 ^ 2 * c18) * hpid'

/-- Exact all-`q ∈ (0, 1)` strict negativity of `SB-739` `k3P3D1FoldedOReal q`. -/
theorem k3P3D1FoldedOReal_neg_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : k3P3D1FoldedOReal q < 0 := by
  rw [k3P3D1FoldedOReal_eq_core331_div_d54_all_q hq0 hq1]; exact p3_k3_d1_all_q_neg hq0 hq1

end

end CollatzAnalytic.SyracuseSB738K3AllQLinkageBase

/- APAF Bioinformatics | SyracuseSB738K3AllQLinkageBase.lean | Approved | 2026-12-29 -/
