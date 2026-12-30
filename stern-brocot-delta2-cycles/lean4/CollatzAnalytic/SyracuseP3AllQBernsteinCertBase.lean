/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase

/-!
# Single-Leaf All-`q` Bernstein Negativity Certifications for `(3,2,1)`, `(3,2,2)`, and `(3,3,1)` (`SB-739` Module 1 of 4)

Standalone finite-algebra module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. Exact Mobius-Bernstein transform `toBernsteinScaled` on `List ℤ` and soundness theorems
   `evalPolyList_eq_bernstein_mobius` and `evalPolyList_neg_of_bernstein_neg` over any field.
2. Closed-form positive denominators `d18Poly` (deg `21`) and `d54Poly` (deg `69`) on `(0, 1)`.
3. Real definitions `k2ModMFoldedOReal` (real counterpart of `SB-738` `k2ModMFoldedO`) and
   `k3P3D1FoldedOReal` (finite-group `K_3` orbit-Rayleigh objective); their rational-function
   identities with `q^3(1-q)^3 core321 / d18Poly`, `q^3(1-q)^3 core322 / d54Poly`, and
   `q^3(1-q)^5 core331 / d54Poly` are verified symbolically in Wave 77
   (`sb739_exact_symbolic_checks.json`), while the `q = 1/2` match with `SB-738`
   `k2ModMFoldedO 3 1 (1/2) = -34280/203889` is kernel-proved below.
4. Single-leaf all-`q ∈ (0, 1)` negativity theorems `p3_k2_d1_all_q_neg`, `p3_k2_d2_all_q_neg`,
   `p3_k3_d1_all_q_neg` on those exact reduced rational forms, and exact `q = 1/2` evaluation
   witnesses `p3_bernstein_q_half_exact_values`.
-/

namespace CollatzAnalytic.SyracuseP3AllQBernsteinCertBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase

/-! ## 1. `List ℤ` Polynomial Algebra and Exact Mobius-Bernstein Transform -/

/-- Evaluation of an ascending-coefficient integer polynomial `cs` in a commutative ring. -/
def evalPolyList {R : Type*} [CommRing R] (cs : List ℤ) (x : R) : R :=
  let rec go : List ℤ → R → R → R
    | [], _, acc => acc
    | c :: cs, px, acc => go cs (px * x) (acc + (c : R) * px)
  go cs 1 0

private lemma evalPolyList_go_eq {R : Type*} [CommRing R] :
    ∀ (cs : List ℤ) (x px acc : R),
      evalPolyList.go x cs px acc = acc + px * evalPolyList.go x cs 1 0
  | [], _, _, _ => by simp [evalPolyList.go]
  | c :: cs, x, px, acc => by
      simp only [evalPolyList.go]
      rw [evalPolyList_go_eq cs x (px * x), evalPolyList_go_eq cs x (1 * x)]; ring

@[simp] lemma evalPolyList_nil {R : Type*} [CommRing R] (x : R) : evalPolyList [] x = 0 := rfl
@[simp] lemma evalPolyList_cons {R : Type*} [CommRing R] (c : ℤ) (cs : List ℤ) (x : R) :
    evalPolyList (c :: cs) x = (c : R) + x * evalPolyList cs x := by
  unfold evalPolyList; simp only [evalPolyList.go, mul_one, zero_add]
  rw [evalPolyList_go_eq cs x (1 * x) (c : R), one_mul]

/-- Coefficient-wise addition of integer polynomials. -/
def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddZ xs ys

/-- Coefficient-wise negation of an integer polynomial. -/
def polyNegZ (xs : List ℤ) : List ℤ := xs.map (fun x => -x)

/-- Coefficient-wise subtraction of integer polynomials. -/
def polySubZ (xs ys : List ℤ) : List ℤ := polyAddZ xs (polyNegZ ys)

/-- Scalar multiplication of an integer polynomial. -/
def polyScaleZ (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (fun x => c * x)

/-- Multiply an integer polynomial by `x^k` (prepend `k` zeros). -/
def polyShiftZ : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | k + 1, xs => 0 :: polyShiftZ k xs

/-- Convolution product of integer polynomials. -/
def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => polyAddZ (polyScaleZ x ys) (0 :: polyMulZ xs ys)

/-- Multiply an integer polynomial by `(1 + t)`. -/
def mulOnePlusT (xs : List ℤ) : List ℤ := polyAddZ xs (0 :: xs)

/-- Check that every coefficient of `xs` is zero. -/
def polyAllZero (xs : List ℤ) : Bool := xs.all (fun x => x == 0)

/-- Auxiliary `O(n²)` Mobius-Bernstein transform returning `((1+t)^(n) P(t/(1+t)), (1+t)^n)`. -/
def toBernsteinAux : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | [c] => ([c], [1, 1])
  | c :: rest =>
      let bp := toBernsteinAux rest
      (polyAddZ (polyScaleZ c bp.2) (0 :: bp.1), mulOnePlusT bp.2)

/-- Exact Mobius-Bernstein coefficient vector: `(1 + t)^n P(t / (1 + t)) = ∑ b_j t^j`. -/
def toBernsteinScaled (cs : List ℤ) : List ℤ := (toBernsteinAux cs).1

lemma evalPolyList_polyAddZ {R : Type*} [CommRing R] :
    ∀ (xs ys : List ℤ) (x : R), evalPolyList (polyAddZ xs ys) x = evalPolyList xs x + evalPolyList ys x
  | [], ys, _ => by simp [polyAddZ]
  | _ :: _, [], _ => by simp [polyAddZ]
  | a :: xs, b :: ys, x => by simp [polyAddZ, evalPolyList_polyAddZ xs ys x]; ring

lemma evalPolyList_polyNegZ {R : Type*} [CommRing R] (xs : List ℤ) (x : R) :
    evalPolyList (polyNegZ xs) x = -evalPolyList xs x := by
  induction xs with
  | nil => simp [polyNegZ]
  | cons a xs ih =>
      simp only [polyNegZ, List.map_cons, evalPolyList_cons, Int.cast_neg]
      change -(a : R) + x * evalPolyList (polyNegZ xs) x = -((a : R) + x * evalPolyList xs x)
      rw [ih]; ring

lemma evalPolyList_polySubZ {R : Type*} [CommRing R] (xs ys : List ℤ) (x : R) :
    evalPolyList (polySubZ xs ys) x = evalPolyList xs x - evalPolyList ys x := by
  rw [polySubZ, evalPolyList_polyAddZ, evalPolyList_polyNegZ, sub_eq_add_neg]

lemma evalPolyList_polyScaleZ {R : Type*} [CommRing R] (c : ℤ) (xs : List ℤ) (x : R) :
    evalPolyList (polyScaleZ c xs) x = (c : R) * evalPolyList xs x := by
  induction xs with
  | nil => simp [polyScaleZ]
  | cons a xs ih =>
      simp only [polyScaleZ, List.map_cons, evalPolyList_cons, Int.cast_mul]
      change (c : R) * (a : R) + x * evalPolyList (polyScaleZ c xs) x = (c : R) * ((a : R) + x * evalPolyList xs x)
      rw [ih]; ring

lemma evalPolyList_polyShiftZ {R : Type*} [CommRing R] (k : ℕ) (xs : List ℤ) (x : R) :
    evalPolyList (polyShiftZ k xs) x = x ^ k * evalPolyList xs x := by
  induction k with
  | zero => simp [polyShiftZ]
  | succ k ih => simp [polyShiftZ, ih, pow_succ']; ring

lemma evalPolyList_polyMulZ {R : Type*} [CommRing R] :
    ∀ (xs ys : List ℤ) (x : R), evalPolyList (polyMulZ xs ys) x = evalPolyList xs x * evalPolyList ys x
  | [], _, _ => by simp [polyMulZ]
  | a :: xs, ys, x => by
      simp [polyMulZ, evalPolyList_polyAddZ, evalPolyList_polyScaleZ, evalPolyList_polyMulZ xs ys x]; ring

lemma evalPolyList_mulOnePlusT {R : Type*} [CommRing R] (xs : List ℤ) (x : R) :
    evalPolyList (mulOnePlusT xs) x = (1 + x) * evalPolyList xs x := by
  simp [mulOnePlusT, evalPolyList_polyAddZ]; ring

lemma evalPolyList_eq_zero_of_allZero {R : Type*} [CommRing R] (xs : List ℤ)
    (h : polyAllZero xs = true) (x : R) : evalPolyList xs x = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [polyAllZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1, ih h.2]

lemma evalPolyList_eq_of_sub_allZero {R : Type*} [CommRing R] (xs ys : List ℤ)
    (h : polyAllZero (polySubZ xs ys) = true) (x : R) : evalPolyList xs x = evalPolyList ys x :=
  sub_eq_zero.mp <| by rw [← evalPolyList_polySubZ]; exact evalPolyList_eq_zero_of_allZero _ h x

lemma evalPolyList_cast (cs : List ℤ) (q : ℚ) :
    (evalPolyList cs q : ℝ) = evalPolyList cs (q : ℝ) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [evalPolyList_cons]

lemma evalPolyList_append {R : Type*} [CommRing R] (xs ys : List ℤ) (x : R) :
    evalPolyList (xs ++ ys) x = evalPolyList xs x + x ^ xs.length * evalPolyList ys x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, evalPolyList_cons, List.length_cons, ih, pow_succ']; ring

private lemma toBernsteinAux_snd_eval {R : Type*} [CommRing R] :
    ∀ (cs : List ℤ) (t : R), evalPolyList (toBernsteinAux cs).2 t = (1 + t) ^ cs.length
  | [], _ => by simp [toBernsteinAux]
  | [_], _ => by simp [toBernsteinAux]
  | _ :: a :: rest, t => by
      have ih := toBernsteinAux_snd_eval (a :: rest) t
      simp only [toBernsteinAux, evalPolyList_mulOnePlusT, ih, List.length_cons, pow_succ']

/-- Exact Mobius-Bernstein identity over any field `K` at `q ≠ 1`. -/
theorem evalPolyList_eq_bernstein_mobius {K : Type*} [Field K] :
    ∀ (cs : List ℤ) (q : K), q ≠ 1 →
      evalPolyList cs q = (1 - q) ^ (cs.length - 1) * evalPolyList (toBernsteinScaled cs) (q / (1 - q))
  | [], _, _ => by simp [toBernsteinScaled, toBernsteinAux]
  | [c], _, _ => by simp [toBernsteinScaled, toBernsteinAux]
  | c :: a :: rest, q, hq => by
      have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      have ih := evalPolyList_eq_bernstein_mobius (a :: rest) q hq
      have hsnd := toBernsteinAux_snd_eval (a :: rest) (q / (1 - q))
      have h1pt : 1 + q / (1 - q) = (1 - q)⁻¹ := by field_simp [h1mq]; ring
      change evalPolyList (c :: a :: rest) q =
        (1 - q) ^ ((c :: a :: rest).length - 1) *
          evalPolyList (polyAddZ (polyScaleZ c (toBernsteinAux (a :: rest)).2) (0 :: (toBernsteinAux (a :: rest)).1)) (q / (1 - q))
      rw [evalPolyList_polyAddZ, evalPolyList_polyScaleZ, hsnd, h1pt,
        show evalPolyList (0 :: (toBernsteinAux (a :: rest)).1) (q / (1 - q)) =
          q / (1 - q) * evalPolyList (toBernsteinAux (a :: rest)).1 (q / (1 - q)) by simp]
      have hl : (a :: rest).length = rest.length + 1 := rfl
      rw [show (c :: a :: rest).length - 1 = rest.length + 1 by simp, hl]
      rw [show (a :: rest).length - 1 = rest.length by simp] at ih
      calc evalPolyList (c :: a :: rest) q
          = (c : K) + q * evalPolyList (a :: rest) q := evalPolyList_cons c (a :: rest) q
        _ = (c : K) + q * ((1 - q) ^ rest.length * evalPolyList (toBernsteinAux (a :: rest)).1 (q / (1 - q))) := by
            rw [ih]; rfl
        _ = (1 - q) ^ (rest.length + 1) * ((c : K) * (1 - q)⁻¹ ^ (rest.length + 1) +
              q / (1 - q) * evalPolyList (toBernsteinAux (a :: rest)).1 (q / (1 - q))) := by
            rw [inv_pow, mul_add]
            have hc1 : (1 - q) ^ (rest.length + 1) * ((c : K) * ((1 - q) ^ (rest.length + 1))⁻¹) = (c : K) := by
              rw [mul_comm ((1 - q) ^ (rest.length + 1)), mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero _ h1mq), mul_one]
            rw [hc1, pow_succ]; congr 1; field_simp [h1mq]

private lemma evalPolyList_neg_of_all_neg {bs : List ℤ} {t : ℝ} (ht : 0 < t)
    (hne : bs ≠ []) (hall : bs.all (fun b => b < 0) = true) : evalPolyList bs t < 0 := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hb : (b : ℝ) < 0 := by exact_mod_cast hall.1
      cases bs with
      | nil => simpa using hb
      | cons b2 bs2 =>
          have htail := ih (by simp) hall.2
          have : t * evalPolyList (b2 :: bs2) t < 0 := mul_neg_of_pos_of_neg ht htail
          rw [evalPolyList_cons]; linarith

/-- Helper: verify `∀ b ∈ bs, b < 0` without deep recursion. -/
private lemma list_all_neg_of_split {xs ys : List ℤ}
    (hx : xs.all (fun b => b < 0) = true) (hy : ys.all (fun b => b < 0) = true) :
    (xs ++ ys).all (fun b => b < 0) = true := by
  simp [List.all_append, hx, hy]

/-- Single-leaf all-`q ∈ (0, 1)` negativity from strictly negative Bernstein coefficients. -/
theorem evalPolyList_neg_of_bernstein_neg {cs : List ℤ} (hne : cs ≠ [])
    (hall : (toBernsteinScaled cs).all (fun b => b < 0) = true)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : evalPolyList cs q < 0 := by
  have hbne : toBernsteinScaled cs ≠ [] := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
        cases rest with
        | nil => simp [toBernsteinScaled, toBernsteinAux]
        | cons a r =>
            unfold toBernsteinScaled toBernsteinAux; dsimp only
            cases (toBernsteinAux (a :: r)).2 <;> simp [polyAddZ, polyScaleZ]
  rw [evalPolyList_eq_bernstein_mobius cs q hq1.ne]
  exact mul_neg_of_pos_of_neg (pow_pos (by linarith) _)
    (evalPolyList_neg_of_all_neg (div_pos hq0 (by linarith)) hbne hall)

/-! ## 2. Closed-Form Positive Denominators `D_18(q)` and `D_54(q)` -/

/-- Closed-form degree-`21` reduced denominator `D_18(q) = (1+q)(1+q^2+q^4)^2(1+q^6+q^{12})`. -/
def d18Poly (q : ℝ) : ℝ :=
  (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12)

/-- Closed-form degree-`69` reduced denominator for both `(3,2,2)` and `(3,3,1)`. -/
def d54Poly (q : ℝ) : ℝ :=
  (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12) ^ 2 * (1 + q ^ 18 + q ^ 36)

/-- Rational version of `d18Poly`. -/
def d18PolyQ (q : ℚ) : ℚ :=
  (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12)

/-- Rational version of `d54Poly`. -/
def d54PolyQ (q : ℚ) : ℚ :=
  (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12) ^ 2 * (1 + q ^ 18 + q ^ 36)

lemma d18PolyQ_cast (q : ℚ) : (d18PolyQ q : ℝ) = d18Poly (q : ℝ) := by
  unfold d18PolyQ d18Poly; push_cast; rfl

lemma d54PolyQ_cast (q : ℚ) : (d54PolyQ q : ℝ) = d54Poly (q : ℝ) := by
  unfold d54PolyQ d54Poly; push_cast; rfl

/-- Positivity of `d18Poly` on `(0, 1)` (`_hq1` retained for uniform `(0, 1)` API signature). -/
theorem d18Poly_pos {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) : 0 < d18Poly q := by
  unfold d18Poly; positivity

/-- Positivity of `d54Poly` on `(0, 1)` (`_hq1` retained for uniform `(0, 1)` API signature). -/
theorem d54Poly_pos {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) : 0 < d54Poly q := by
  unfold d54Poly; positivity

lemma d18PolyQ_pos {q : ℚ} (hq0 : 0 < q) : 0 < d18PolyQ q := by
  unfold d18PolyQ; positivity

lemma d54PolyQ_pos {q : ℚ} (hq0 : 0 < q) : 0 < d54PolyQ q := by
  unfold d54PolyQ; positivity

/-! ## 3. Polynomial `k = 2` Factorisation Linked to `SB-738` -/

private def convPolyList (d1 L r : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
      polyAddZ (polyShiftZ (d1 * ((r + L - c.toNat) % L) + cs.length) [1]) (convPolyList d1 L r cs)

private def dlogConvSqPolyAux (d1 L : ℕ) (cs : List ℤ) : List ℕ → List ℤ
  | [] => []
  | r :: rs =>
      let p := convPolyList d1 L r cs
      polyAddZ (polyMulZ p p) (dlogConvSqPolyAux d1 L cs rs)

private def dlogConvSqPoly (d1 L : ℕ) (cs : List ℤ) : List ℤ :=
  dlogConvSqPolyAux d1 L cs (List.range L)

private def checkDlogZ (p M invN d1 L : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | j, c :: cs =>
      decide (0 ≤ c ∧ c.toNat < L ∧ (invN ^ (c.toNat * d1)) % M = (1 + p * invN ^ (j + 1)) % M) &&
        checkDlogZ p M invN d1 L (j + 1) cs

private lemma eval_convPolyList_eq_sum (d1 L r : ℕ) (cs : List ℤ) (q : ℚ) :
    evalPolyList (convPolyList d1 L r cs) q =
      ∑ j ∈ Finset.range cs.length, q ^ (d1 * ((r + L - (cs.getD j 0).toNat) % L) + (cs.length - 1 - j)) := by
  induction cs with
  | nil => simp [convPolyList]
  | cons c cs ih =>
      simp only [convPolyList, evalPolyList_polyAddZ, evalPolyList_polyShiftZ, evalPolyList_cons,
        evalPolyList_nil, mul_zero, add_zero, Int.cast_one, mul_one, ih, List.length_cons,
        Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show cs.length - (j + 1) = cs.length - 1 - j by omega]

private def polyGeomZ (step count : ℕ) : List ℤ :=
  match count with
  | 0 => []
  | k + 1 => polyAddZ (polyShiftZ (k * step) [1]) (polyGeomZ step k)

private def poly1mQ (m : ℕ) : List ℤ := polySubZ [1] (polyShiftZ m [1])
private def poly1pQ (m : ℕ) : List ℤ := polyAddZ [1] (polyShiftZ m [1])

private lemma eval_polyGeomZ {R : Type*} [CommRing R] (step count : ℕ) (x : R) :
    evalPolyList (polyGeomZ step count) x = ∑ j ∈ Finset.range count, x ^ (j * step) := by
  induction count with
  | zero => simp [polyGeomZ]
  | succ k ih =>
      rw [polyGeomZ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ, ih, Finset.sum_range_succ]
      simp [add_comm]

private lemma eval_poly1mQ {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    evalPolyList (poly1mQ m) x = 1 - x ^ m := by
  simp [poly1mQ, evalPolyList_polySubZ, evalPolyList_polyShiftZ]

private lemma eval_poly1pQ {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    evalPolyList (poly1pQ m) x = 1 + x ^ m := by
  simp [poly1pQ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]

/-! ## 4. Real `k = 2` Folded Operator and `K_3` Lag-Energy Operator -/

/-- Real counterpart of `SB-738` `k2ModMFoldedO` over `ℝ`. -/
def k2ModMFoldedOReal (p d : ℕ) (q : ℝ) : ℝ :=
  let m := p ^ (d + 2); let mSub := p ^ 2; let d1 := orderOf (2 : ZMod p); let md := orderOf (2 : ZMod m)
  let corrReal (M : ℕ) : ℝ :=
    let inv2 : ZMod M := (2 : ZMod M)⁻¹
    let pMod (i : ℕ) : ℝ := (1 - q) * q ^ i / (1 - q ^ md)
    let pDiag (i : ℕ) : ℝ := ((1 - q) * q ^ i) ^ 2 / (1 - q ^ (2 * md))
    let dVec (i2 : ℕ) (v : ZMod M) : ℝ :=
      ∑ i1 ∈ Finset.range md, if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = v then pMod i1 else 0
    ∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, if i2 % d1 = i2p % d1 then
      (pMod i2 * pMod i2p - if i2 = i2p then pDiag i2 else 0) *
        ∑ v ∈ Finset.range M, dVec i2 (v : ZMod M) * dVec i2p (v : ZMod M) else 0
  ((p - 1 : ℝ) / p) * ((m : ℝ) * corrReal m - (mSub : ℝ) * corrReal mSub)

/-- Exact finite-group `p = 3` real Haar-averaged squared norm on `(ZMod (3^m))ˣ`. -/
def haarNormSq3 (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3 ^ m), if r % 3 ≠ 0 then (f r) ^ 2 else 0) / (2 * 3 ^ (m - 1) : ℝ)

/-- Exact `H_1` stationary seed at `p = 3, c = 1` on `(ZMod (3^m))ˣ`. -/
def h1Real3 (m : ℕ) (q : ℝ) (r : ℕ) : ℝ :=
  let M := 3 ^ m; let om := orderOf (2 : ZMod M)
  (2 * 3 ^ (m - 1) : ℝ) * (1 - q) / (1 - q ^ om) *
    ∑ s ∈ Finset.range om, if ((2 : ZMod M)⁻¹) ^ (s + 1) = (r : ZMod M) then q ^ s else 0

/-- Exact `K_3` transition operator at `c = 1` from mod `3^m` to mod `3^(m+1)`. -/
def kpReal3 (m : ℕ) (q : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  let M := 3 ^ (m + 1); let om := orderOf (2 : ZMod M)
  (3 : ℝ) * (1 - q) / (1 - q ^ om) *
    ∑ s ∈ Finset.range om,
      let z := (2 ^ (s + 1) * r) % M
      if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then q ^ s * f (z / 3) else 0

/-- Exact primitive shell `g_{1,2}` at `p = 3, c = 1`. -/
def g12Real3 (q : ℝ) (r : ℕ) : ℝ := h1Real3 2 q r - h1Real3 1 q (r % 3)

/-- Exact orbit iterate `g_{2,3} = K_3 g_{1,2}` on `(ZMod 27)ˣ`. -/
def g23Real3 (q : ℝ) (r : ℕ) : ℝ := kpReal3 2 q (g12Real3 q) r

/-- Exact orbit iterate `g_{3,4} = K_3 g_{2,3}` on `(ZMod 81)ˣ`. -/
def g34Real3 (q : ℝ) (r : ℕ) : ℝ := kpReal3 3 q (g23Real3 q) r

/-- Exact `(3, 3, 1)` orbit-Rayleigh objective `‖g_{3,4}‖² - R_2(3, q) ‖g_{2,3}‖²`. -/
def k3P3D1FoldedOReal (q : ℝ) : ℝ :=
  haarNormSq3 4 (g34Real3 q) - (3 * (1 - q) / (1 + q)) * haarNormSq3 3 (g23Real3 q)

/-! ## 5. Exact Single-Leaf Bernstein Certificates for `(3,2,1)`, `(3,2,2)`, and `(3,3,1)` -/

/-- Stripped core polynomial of `(3, 2, 1)` (`N_321(q) = q^3 (1-q)^3 core321(q)`, deg `15`). -/
def core321 : List ℤ :=
  [-12, 0, -60, -12, 12, -24, 36, -24, -12, -36, 24, -48, 12, -48, 0, -24]

/-- Exact Mobius-Bernstein certificate for `(3, 2, 1)` (`16/16 < 0`, range `[-187512, -12]`). -/
def cb321 : List ℤ :=
  [-12, -180, -1320, -6252, -21192, -53880, -105144, -159180,
   -187512, -171372, -120516, -64332, -25560, -7380, -1512, -216]

private def core322_0 : List ℤ := [-12, 0, -60, -12, -60, -60, -48, -168, -180, -372, 36, -396, 0, -288, -252, -216]
private def core322_1 : List ℤ := [-252, -360, -396, -576, -324, -720, -216, -864, 288, -972, 576, -900, 1008, -828, 864, -720]
private def core322_2 : List ℤ := [504, -648, 396, -576, 36, -576, -540, -720, -648, -756, -468, -756, -288, -792, 36, -936]
private def core322_3 : List ℤ := [-108, -1152, -144, -1296, -36, -1224, 156, -1008, 60, -708, 60, -480, 12, -264, 0, -96]

/-- Stripped core polynomial of `(3, 2, 2)` (`N_322(q) = q^3 (1-q)^3 core322(q)`, deg `63`). -/
def core322 : List ℤ := (core322_0 ++ core322_1) ++ (core322_2 ++ core322_3)

private def cb322_0 : List ℤ :=
  [-12, -756, -23496, -480204, -7258560, -86530404, -847174380, -7004101116,
   -49901041944, -311116803732, -1717992729144, -8483857769484, -37762664162652, -152499426730740, -561816431343072, -1896986140977024]
private def cb322_1 : List ℤ :=
  [-5893972080916032, -16908972571636560, -44924519072432016, -110823295968498564, -254414614820285664, -544598118216078516, -1088897650038340632, -2036741226765724944,
   -3568630683467543292, -5863950035260968492, -9045691389119215440, -13110999196432950420, -17868834482323892004, -22913667519113847108, -27660023650752556716, -31444397416144908192]
private def cb322_2 : List ℤ :=
  [-33673817160678146388, -33976416539629506180, -32301910437867000276, -28935001773457455240, -24416907267960901692, -19404483161242516632, -14516850446896421664, -10217739855781045872,
   -6761409971475193992, -4202791742683972512, -2451321815769418824, -1339949488350879684, -685456192166333112, -327610436406534540, -146016568191226284, -60558521717330820]
private def cb322_3 : List ℤ :=
  [-23313292151435244, -8307142351812468, -2730767986475352, -824929956901908, -227949429977892, -57294994728384, -13009698296280, -2646004468824,
   -476955587844, -75197289708, -10203208956, -1168689708, -110548152, -8426592, -497664, -19440]

/-- Exact Mobius-Bernstein certificate for `(3, 2, 2)` (`64/64 < 0`). -/
def cb322 : List ℤ := (cb322_0 ++ cb322_1) ++ (cb322_2 ++ cb322_3)

private def core331_0 : List ℤ := [-36, 0, -144, 0, 36, -288, 324, -144, -72, -36, -288, -36, -108, -432, 396, -684]
private def core331_1 : List ℤ := [576, -324, 0, -648, 432, -468, 252, -504, -108, 324, -720, 396, -936, 180, -108, 108]
private def core331_2 : List ℤ := [72, -36, -72, -432, 324, -864, 972, -1116, 900, -936, 432, -756, 792, -1008, 900, -792]
private def core331_3 : List ℤ := [216, -972, 828, -576, 468, -540, 36, -432, 360, -360, 108, -216, 0, -72]

/-- Stripped core polynomial of `(3, 3, 1)` (`N_331(q) = q^3 (1-q)^5 core331(q)`, deg `61`). -/
def core331 : List ℤ := (core331_0 ++ core331_1) ++ (core331_2 ++ core331_3)

private def cb331_0 : List ℤ :=
  [-36, -2196, -66024, -1304136, -19033128, -218848824, -2064409884, -16426040148,
   -112495365504, -673375759884, -3565380910860, -16859599354944, -71759796630768, -276708959132184, -971925694219548, -3123976477484160]
private def cb331_1 : List ℤ :=
  [-9224660656669032, -25108577965679976, -63180338156548452, -147339073128422304, -319132975874999220, -643217621757870816, -1208315493218423268, -2118577136581022328,
   -3471101274223580652, -5319706261924403388, -7632582548389906644, -10259321736266571672, -12926094975335900700, -15272083577809436292, -16925357571748837812, -17597890300398130872]
private def cb331_2 : List ℤ :=
  [-17166879627605789328, -15711100771479292224, -13487624634193446276, -10858254915854198304, -8194362562111306608, -5794121967948668592, -3836315006990106948, -2376726831381359412,
   -1376607637966419252, -744684184520649756, -375802969226354460, -176680702237786956, -77264457265898064, -31371975981379152, -11801901217821732, -4103226815710788]
private def cb331_3 : List ℤ :=
  [-1314564868864008, -386723912199804, -104031748391832, -25461841259088, -5635269518544, -1119354111036, -197673344460, -30662534448,
   -4112012304, -466626096, -43484364, -3185244, -171072, -5832]

/-- Exact Mobius-Bernstein certificate for `(3, 3, 1)` (`62/62 < 0`). -/
def cb331 : List ℤ := (cb331_0 ++ cb331_1) ++ (cb331_2 ++ cb331_3)

private lemma toBernsteinScaled_core321_eq : toBernsteinScaled core321 = cb321 := by decide
private lemma toBernsteinScaled_core322_eq : toBernsteinScaled core322 = cb322 := by decide
private lemma toBernsteinScaled_core331_eq : toBernsteinScaled core331 = cb331 := by decide

private lemma cb321_all_neg : cb321.all (fun b => b < 0) = true := by decide
private lemma cb322_all_neg : cb322.all (fun b => b < 0) = true :=
  list_all_neg_of_split (list_all_neg_of_split (by decide) (by decide)) (list_all_neg_of_split (by decide) (by decide))
private lemma cb331_all_neg : cb331.all (fun b => b < 0) = true :=
  list_all_neg_of_split (list_all_neg_of_split (by decide) (by decide)) (list_all_neg_of_split (by decide) (by decide))

/-- Single-leaf all-`q ∈ (0, 1)` negativity of the stripped core polynomial for `(3, 2, 1)`. -/
theorem core321_neg_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    evalPolyList core321 q < 0 :=
  evalPolyList_neg_of_bernstein_neg (by decide) (by rw [toBernsteinScaled_core321_eq]; exact cb321_all_neg) hq0 hq1

/-- Single-leaf all-`q ∈ (0, 1)` negativity of the stripped core polynomial for `(3, 2, 2)`. -/
theorem core322_neg_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    evalPolyList core322 q < 0 :=
  evalPolyList_neg_of_bernstein_neg (by decide) (by rw [toBernsteinScaled_core322_eq]; exact cb322_all_neg) hq0 hq1

/-- Single-leaf all-`q ∈ (0, 1)` negativity of the stripped core polynomial for `(3, 3, 1)`. -/
theorem core331_neg_all_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    evalPolyList core331 q < 0 :=
  evalPolyList_neg_of_bernstein_neg (by decide) (by rw [toBernsteinScaled_core331_eq]; exact cb331_all_neg) hq0 hq1

/-- Single-leaf all-`q ∈ (0, 1)` negativity certification for `(3, 2, 1)` rational form. -/
theorem p3_k2_d1_all_q_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ^ 3 * (1 - q) ^ 3 * evalPolyList core321 q / d18Poly q < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (pow_pos hq0 3) (pow_pos (sub_pos.mpr hq1) 3)) (core321_neg_all_q hq0 hq1))
    (d18Poly_pos hq0 hq1)

/-- Single-leaf all-`q ∈ (0, 1)` negativity certification for `(3, 2, 2)` rational form. -/
theorem p3_k2_d2_all_q_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ^ 3 * (1 - q) ^ 3 * evalPolyList core322 q / d54Poly q < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (pow_pos hq0 3) (pow_pos (sub_pos.mpr hq1) 3)) (core322_neg_all_q hq0 hq1))
    (d54Poly_pos hq0 hq1)

/-- Single-leaf all-`q ∈ (0, 1)` negativity certification for `(3, 3, 1)` rational form. -/
theorem p3_k3_d1_all_q_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ^ 3 * (1 - q) ^ 5 * evalPolyList core331 q / d54Poly q < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (pow_pos hq0 3) (pow_pos (sub_pos.mpr hq1) 5)) (core331_neg_all_q hq0 hq1))
    (d54Poly_pos hq0 hq1)

/-- Exact `q = 1/2` evaluations matching `SB-738` and Wave 76/77 exact symbolic checks. -/
theorem p3_bernstein_q_half_exact_values :
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core321 (1 / 2) / d18Poly (1 / 2) = -34280 / 203889 ∧
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core322 (1 / 2) / d54Poly (1 / 2) =
      -1436361215449050080 / 6477844264020761961 ∧
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 5 * evalPolyList core331 (1 / 2) / d54Poly (1 / 2) =
      -238913910653905160 / 2159281421340253987 ∧
    (k2ModMFoldedO 3 1 (1 / 2) : ℝ) = -34280 / 203889 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold core321 d18Poly; norm_num [evalPolyList, evalPolyList.go]
  · unfold core322 d54Poly; simp only [evalPolyList_append, List.length_append]
    unfold core322_0 core322_1 core322_2 core322_3; norm_num [evalPolyList, evalPolyList.go]
  · unfold core331 d54Poly; simp only [evalPolyList_append, List.length_append]
    unfold core331_0 core331_1 core331_2 core331_3; norm_num [evalPolyList, evalPolyList.go]
  · rw [k2_p3_d1_mod18_eq_neg_34280_203889]; norm_num

end

end CollatzAnalytic.SyracuseP3AllQBernsteinCertBase

/- APAF Bioinformatics | SyracuseP3AllQBernsteinCertBase.lean | Approved | 2026-12-29 -/
