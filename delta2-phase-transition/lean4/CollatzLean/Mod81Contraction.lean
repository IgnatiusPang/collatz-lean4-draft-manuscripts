import CollatzLean.Mod27Contraction

namespace CollatzLean

/-!
# Phase 14D: General Dobrushin Exponential Total-Variation Decay & `(ℤ/81ℤ)ˣ` Contraction

Extends `ModThreeMarkov.lean` (`(ℤ/9ℤ)ˣ`, `5/7`) and `Mod27Contraction.lean` (`(ℤ/27ℤ)ˣ`, `28985/29127`):

1. **General Algebraic Dobrushin `ℓ¹` Contraction Theorem (`dobrushin_exponential_decay`):**
   For any unnormalized finite transition matrix `W : List (List Nat)` with constant row sum `R`
   and pairwise row `ℓ¹` distance bounded by `C`, every zero-sum signed difference vector `d`
   (`sumInt d = 0`) contracts by `2 * l1NormInt (matVecMul m W d) ≤ C * l1NormInt d`, iterating to
   **`2 ^ t * l1NormInt (iterMatVecMul m t W d) ≤ C ^ t * l1NormInt d`** (i.e., geometric
   `(C / (2 * R)) ^ t` total-variation decay after normalizing by `R ^ t`).
2. **`(ℤ/81ℤ)ˣ` Order-54 Syracuse Kernel (`dobrushin_contraction_mod_81`):**
   Verifies `two_primitive_root_mod_81`, constant row sum `18,014,398,509,481,983 = 2^54 - 1`,
   and strict `ℓ¹` Dobrushin contraction `36,028,796,347,875,330 < 36,028,797,018,963,966`
   (exact ratio `2,001,599,797,104,185 / 2,001,599,834,386,887 < 1`), instantiating
   **`mod81_exponential_tv_decay`**.
-/

/-- Sum of an integer vector. -/
def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

/-- Sum of a natural-number vector. -/
def sumNatVec : List Nat → Nat
  | [] => 0
  | a :: as => a + sumNatVec as

/-- `ℓ¹` norm of a signed integer vector. -/
def l1NormInt : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + l1NormInt as

/-- Pointwise `ℓ¹` distance between two natural-number row vectors. -/
def l1DistVec81 : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a ≥ b then a - b else b - a) + l1DistVec81 as bs

/-- Positive part of an integer as `Nat`. -/
def posPart (z : Int) : Nat :=
  if 0 ≤ z then z.toNat else 0

/-- Negative part of an integer as `Nat`. -/
def negPart (z : Int) : Nat :=
  if 0 ≤ z then 0 else (-z).toNat

/-- Scale a `Nat` row vector by a signed integer `c`. -/
def scaleRowInt (c : Int) : List Nat → List Int
  | [] => []
  | w :: ws => c * (w : Int) :: scaleRowInt c ws

/-- Scale an `Int` vector by a `Nat` scalar `k`. -/
def scaleVecNat (k : Nat) : List Int → List Int
  | [] => []
  | x :: xs => (k : Int) * x :: scaleVecNat k xs

/-- Pointwise addition of `Int` vectors. -/
def addVecInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addVecInt xs ys

/-- Pointwise difference of two `Nat` row vectors as `Int` vector. -/
def diffRowInt : List Nat → List Nat → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((a : Int) - (b : Int)) :: diffRowInt as bs

/-- Pushforward of a signed distribution `d` along row-stochastic matrix `W` (row width `m`). -/
def matVecMul (m : Nat) : List (List Nat) → List Int → List Int
  | [], _ => List.replicate m 0
  | _, [] => List.replicate m 0
  | r :: rs, c :: cs => addVecInt (scaleRowInt c r) (matVecMul m rs cs)

/-- `t`-step iterated pushforward along matrix `W`. -/
def iterMatVecMul (m : Nat) : Nat → List (List Nat) → List Int → List Int
  | 0, _, d => d
  | t + 1, W, d => iterMatVecMul m t W (matVecMul m W d)

private theorem pos_sub_neg_eq (z : Int) : ((posPart z : Int) - (negPart z : Int)) = z := by
  unfold posPart negPart
  split <;> omega

private theorem pos_add_neg_eq_natAbs (z : Int) : posPart z + negPart z = z.natAbs := by
  unfold posPart negPart
  split <;> omega

private theorem sumInt_pos_neg (d : List Int) :
    ((sumNatVec (d.map posPart) : Int) - (sumNatVec (d.map negPart) : Int)) = sumInt d := by
  induction d with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, sumNatVec, sumInt]
    have hz := pos_sub_neg_eq z
    omega

private theorem l1NormInt_pos_neg (d : List Int) :
    sumNatVec (d.map posPart) + sumNatVec (d.map negPart) = l1NormInt d := by
  induction d with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, sumNatVec, l1NormInt]
    have hz := pos_add_neg_eq_natAbs z
    omega

private theorem addVecInt_length (xs ys : List Int) (h : xs.length = ys.length) :
    (addVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [addVecInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem scaleRowInt_length (c : Int) (r : List Nat) :
    (scaleRowInt c r).length = r.length := by
  induction r with
  | nil => rfl
  | cons _ rs ih => simp [scaleRowInt, ih]

private theorem matVecMul_length (m : Nat) (W : List (List Nat)) (d : List Int)
    (hW : ∀ r ∈ W, r.length = m) :
    (matVecMul m W d).length = m := by
  induction W generalizing d with
  | nil => simp [matVecMul]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul]
    | cons c cs =>
      simp only [matVecMul]
      have hr : r.length = m := hW r (by simp)
      have hrs : ∀ r' ∈ rs, r'.length = m := fun r' hr' => hW r' (by simp [hr'])
      have hlen1 : (scaleRowInt c r).length = m := by rw [scaleRowInt_length, hr]
      have hlen2 : (matVecMul m rs cs).length = m := ih cs hrs
      rw [addVecInt_length _ _ (by omega), hlen1]

private theorem sumInt_addVecInt (xs ys : List Int) :
    sumInt (addVecInt xs ys) = sumInt xs + sumInt ys := by
  induction xs generalizing ys with
  | nil => simp [addVecInt, sumInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt, sumInt]
    | cons y ys =>
      simp only [addVecInt, sumInt, ih]
      omega

private theorem sumInt_scaleRowInt (c : Int) (r : List Nat) :
    sumInt (scaleRowInt c r) = c * (sumNatVec r : Int) := by
  induction r with
  | nil => simp [scaleRowInt, sumInt, sumNatVec]
  | cons w ws ih =>
    simp only [scaleRowInt, sumInt, sumNatVec, ih]
    have hcast : ((w + sumNatVec ws : Nat) : Int) = (w : Int) + (sumNatVec ws : Int) :=
      Int.natCast_add w (sumNatVec ws)
    rw [hcast, Int.mul_add]

private theorem sumInt_replicate_zero (m : Nat) : sumInt (List.replicate m (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, sumInt, ih]

private theorem sumInt_matVecMul (m R : Nat) (W : List (List Nat)) (d : List Int)
    (hlen : W.length = d.length) (hsum : ∀ r ∈ W, sumNatVec r = R) :
    sumInt (matVecMul m W d) = (R : Int) * sumInt d := by
  induction W generalizing d with
  | nil =>
    cases d with
    | nil => simp [matVecMul, sumInt, sumInt_replicate_zero]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases d with
    | nil => simp at hlen
    | cons c cs =>
      simp only [matVecMul, sumInt_addVecInt, sumInt_scaleRowInt, sumInt]
      have hr : sumNatVec r = R := hsum r (by simp)
      have hrs : ∀ r' ∈ rs, sumNatVec r' = R := fun r' hr' => hsum r' (by simp [hr'])
      have hlen' : rs.length = cs.length := by simp at hlen; omega
      rw [hr, ih cs hlen' hrs, Int.mul_comm c (R : Int), Int.mul_add]

private theorem l1NormInt_addVecInt_le (xs ys : List Int) :
    l1NormInt (addVecInt xs ys) ≤ l1NormInt xs + l1NormInt ys := by
  induction xs generalizing ys with
  | nil => simp [addVecInt, l1NormInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt, l1NormInt]
    | cons y ys =>
      simp only [addVecInt, l1NormInt]
      have htri : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
      have ih' := ih ys
      omega

private theorem l1NormInt_scaleVecNat (k : Nat) (xs : List Int) :
    l1NormInt (scaleVecNat k xs) = k * l1NormInt xs := by
  induction xs with
  | nil => simp [scaleVecNat, l1NormInt]
  | cons x xs ih =>
    simp only [scaleVecNat, l1NormInt, ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]

private theorem l1NormInt_diffRowInt (r1 r2 : List Nat) :
    l1NormInt (diffRowInt r1 r2) = l1DistVec81 r1 r2 := by
  induction r1 generalizing r2 with
  | nil => simp [diffRowInt, l1NormInt, l1DistVec81]
  | cons a as ih =>
    cases r2 with
    | nil => simp [diffRowInt, l1NormInt, l1DistVec81]
    | cons b bs =>
      simp only [diffRowInt, l1NormInt, l1DistVec81, ih]
      have hab : ((a : Int) - (b : Int)).natAbs = if a ≥ b then a - b else b - a := by
        split <;> omega
      rw [hab]

private theorem scaleVecNat_addVecInt (k : Nat) (xs ys : List Int) :
    scaleVecNat k (addVecInt xs ys) = addVecInt (scaleVecNat k xs) (scaleVecNat k ys) := by
  induction xs generalizing ys with
  | nil => simp [addVecInt, scaleVecNat]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt, scaleVecNat]
    | cons y ys =>
      simp only [addVecInt, scaleVecNat, ih, Int.mul_add]

private theorem addVecInt_assoc (xs ys zs : List Int) :
    addVecInt (addVecInt xs ys) zs = addVecInt xs (addVecInt ys zs) := by
  induction xs generalizing ys zs with
  | nil => simp [addVecInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt]
    | cons y ys =>
      cases zs with
      | nil => simp [addVecInt]
      | cons z zs =>
        simp only [addVecInt, ih, Int.add_assoc]

private theorem addVecInt_comm (xs ys : List Int) :
    addVecInt xs ys = addVecInt ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addVecInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt]
    | cons y ys =>
      simp only [addVecInt, ih, Int.add_comm]

private theorem addVecInt_replicate_zero_right (m : Nat) (xs : List Int) (h : xs.length = m) :
    addVecInt xs (List.replicate m 0) = xs := by
  induction xs generalizing m with
  | nil =>
    cases m with
    | zero => rfl
    | succ _ => simp at h
  | cons x xs ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      simp only [List.replicate_succ, addVecInt, Int.add_zero]
      rw [ih m (by omega)]

private theorem scaleVecNat_replicate_zero (k m : Nat) :
    scaleVecNat k (List.replicate m 0) = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, scaleVecNat, ih]

private theorem scaleRowInt_add (a b : Int) (r : List Nat) :
    scaleRowInt (a + b) r = addVecInt (scaleRowInt a r) (scaleRowInt b r) := by
  induction r with
  | nil => rfl
  | cons w ws ih => simp [scaleRowInt, addVecInt, Int.add_mul, ih]

private theorem scaleVecNat_scaleRowInt (k : Nat) (c : Int) (r : List Nat) :
    scaleVecNat k (scaleRowInt c r) = scaleRowInt ((k : Int) * c) r := by
  induction r with
  | nil => rfl
  | cons w ws ih => simp [scaleVecNat, scaleRowInt, Int.mul_assoc, ih]

private theorem scaleRowInt_sub_eq_diff (r1 r2 : List Nat) (h : r1.length = r2.length) :
    addVecInt (scaleRowInt 1 r1) (scaleRowInt (-1) r2) = diffRowInt r1 r2 := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases r2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      simp only [scaleRowInt, addVecInt, diffRowInt, ih bs (by omega)]
      congr 1
      omega

private def matVecNat (m : Nat) : List (List Nat) → List Nat → List Int
  | [], _ => List.replicate m 0
  | _, [] => List.replicate m 0
  | r :: rs, w :: ws => addVecInt (scaleRowInt (w : Int) r) (matVecNat m rs ws)

private def matVecNeg (m : Nat) : List (List Nat) → List Nat → List Int
  | [], _ => List.replicate m 0
  | _, [] => List.replicate m 0
  | r :: rs, w :: ws => addVecInt (scaleRowInt (-(w : Int)) r) (matVecNeg m rs ws)

private theorem matVecMul_split_pos_neg (m : Nat) (W : List (List Nat)) (d : List Int)
    (hW : ∀ r ∈ W, r.length = m) :
    matVecMul m W d = addVecInt (matVecNat m W (d.map posPart)) (matVecNeg m W (d.map negPart)) := by
  induction W generalizing d with
  | nil =>
    simp only [matVecMul, matVecNat, matVecNeg]
    exact (addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)).symm
  | cons r rs ih =>
    cases d with
    | nil =>
      simp only [matVecMul, List.map_nil, matVecNat, matVecNeg]
      exact (addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)).symm
    | cons c cs =>
      have hrs : ∀ r' ∈ rs, r'.length = m := fun r' hr' => hW r' (by simp [hr'])
      simp only [matVecMul, List.map_cons, matVecNat, matVecNeg]
      rw [ih cs hrs]
      have hc : c = (posPart c : Int) + (-(negPart c : Int)) := by
        have h := pos_sub_neg_eq c
        omega
      conv => lhs; lhs; rw [hc]
      rw [scaleRowInt_add]
      calc
        addVecInt (addVecInt (scaleRowInt (posPart c : Int) r) (scaleRowInt (-(negPart c : Int)) r))
            (addVecInt (matVecNat m rs (cs.map posPart)) (matVecNeg m rs (cs.map negPart)))
            = addVecInt (scaleRowInt (posPart c : Int) r)
                (addVecInt (scaleRowInt (-(negPart c : Int)) r)
                  (addVecInt (matVecNat m rs (cs.map posPart)) (matVecNeg m rs (cs.map negPart)))) :=
                addVecInt_assoc _ _ _
        _ = addVecInt (scaleRowInt (posPart c : Int) r)
                (addVecInt (matVecNat m rs (cs.map posPart))
                  (addVecInt (scaleRowInt (-(negPart c : Int)) r) (matVecNeg m rs (cs.map negPart)))) := by
              rw [← addVecInt_assoc (scaleRowInt (-(negPart c : Int)) r),
                  addVecInt_comm (scaleRowInt (-(negPart c : Int)) r) (matVecNat m rs (cs.map posPart)),
                  addVecInt_assoc]
        _ = addVecInt (addVecInt (scaleRowInt (posPart c : Int) r) (matVecNat m rs (cs.map posPart)))
                (addVecInt (scaleRowInt (-(negPart c : Int)) r) (matVecNeg m rs (cs.map negPart))) :=
              (addVecInt_assoc _ _ _).symm

private def pairDiffOne (m : Nat) (r : List Nat) (p : Nat) : List (List Nat) → List Nat → List Int
  | [], _ => List.replicate m 0
  | _, [] => List.replicate m 0
  | r' :: rs', q :: qs =>
    addVecInt (scaleVecNat (p * q) (diffRowInt r r')) (pairDiffOne m r p rs' qs)

private def pairDiffAll (m : Nat) (W' : List (List Nat)) (qs : List Nat) :
    List (List Nat) → List Nat → List Int
  | [], _ => List.replicate m 0
  | _, [] => List.replicate m 0
  | r :: rs, p :: ps => addVecInt (pairDiffOne m r p W' qs) (pairDiffAll m W' qs rs ps)

private theorem pairDiffOne_eq (m : Nat) (r : List Nat) (hr : r.length = m) (p : Nat)
    (W' : List (List Nat)) (qs : List Nat) (hW' : ∀ r' ∈ W', r'.length = m) :
    pairDiffOne m r p W' qs =
      addVecInt (scaleRowInt ((p * sumNatVec (qs.take W'.length) : Nat) : Int) r)
        (scaleVecNat p (matVecNeg m W' qs)) := by
  induction W' generalizing qs with
  | nil =>
    simp only [pairDiffOne, List.length_nil, List.take_zero, sumNatVec, Nat.mul_zero, matVecNeg,
      scaleVecNat_replicate_zero]
    have h0 : ∀ l : List Nat, scaleRowInt 0 l = List.replicate l.length 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ ls ih => simp [scaleRowInt, List.replicate_succ, ih]
    rw [Int.natCast_zero, h0 r, hr]
    exact (addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)).symm
  | cons r' rs' ih =>
    cases qs with
    | nil =>
      simp only [pairDiffOne, List.take_nil, sumNatVec, Nat.mul_zero, matVecNeg,
        scaleVecNat_replicate_zero]
      have h0 : ∀ l : List Nat, scaleRowInt 0 l = List.replicate l.length 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ ls ih => simp [scaleRowInt, List.replicate_succ, ih]
      rw [Int.natCast_zero, h0 r, hr]
      exact (addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)).symm
    | cons q qs =>
      have hr' : r'.length = m := hW' r' (by simp)
      have hrs' : ∀ u ∈ rs', u.length = m := fun u hu => hW' u (by simp [hu])
      simp only [pairDiffOne, List.length_cons, List.take_succ_cons, sumNatVec, matVecNeg,
        scaleVecNat_addVecInt, ih qs hrs']
      have hterm :
          scaleVecNat (p * q) (diffRowInt r r') =
            addVecInt (scaleRowInt ((p * q : Nat) : Int) r)
              (scaleVecNat p (scaleRowInt (-(q : Int)) r')) := by
        rw [← scaleRowInt_sub_eq_diff r r' (by omega), scaleVecNat_addVecInt,
            scaleVecNat_scaleRowInt, scaleVecNat_scaleRowInt, scaleVecNat_scaleRowInt]
        have h1 : (((p * q : Nat) : Int) * 1) = ((p * q : Nat) : Int) := Int.mul_one _
        have h2 : (((p * q : Nat) : Int) * -1) = (p : Int) * -(q : Int) := by
          calc
            (((p * q : Nat) : Int) * -1) = -((p : Int) * (q : Int)) := by
              rw [Int.natCast_mul, Int.mul_neg, Int.mul_one]
            _ = (p : Int) * -(q : Int) := (Int.mul_neg _ _).symm
        rw [h1, h2]
      rw [hterm]
      have hsum_cast :
          ((p * (q + sumNatVec (qs.take rs'.length)) : Nat) : Int) =
            ((p * q : Nat) : Int) + ((p * sumNatVec (qs.take rs'.length) : Nat) : Int) := by
        rw [Nat.mul_add, Int.natCast_add]
      rw [hsum_cast, scaleRowInt_add]
      calc
        addVecInt (addVecInt (scaleRowInt ((p * q : Nat) : Int) r)
            (scaleVecNat p (scaleRowInt (-(q : Int)) r')))
            (addVecInt (scaleRowInt ((p * sumNatVec (qs.take rs'.length) : Nat) : Int) r)
              (scaleVecNat p (matVecNeg m rs' qs)))
            = addVecInt (scaleRowInt ((p * q : Nat) : Int) r)
                (addVecInt (scaleVecNat p (scaleRowInt (-(q : Int)) r'))
                  (addVecInt (scaleRowInt ((p * sumNatVec (qs.take rs'.length) : Nat) : Int) r)
                    (scaleVecNat p (matVecNeg m rs' qs)))) := addVecInt_assoc _ _ _
        _ = addVecInt (scaleRowInt ((p * q : Nat) : Int) r)
                (addVecInt (scaleRowInt ((p * sumNatVec (qs.take rs'.length) : Nat) : Int) r)
                  (addVecInt (scaleVecNat p (scaleRowInt (-(q : Int)) r'))
                    (scaleVecNat p (matVecNeg m rs' qs)))) := by
              rw [← addVecInt_assoc (scaleVecNat p (scaleRowInt (-(q : Int)) r')),
                  addVecInt_comm (scaleVecNat p (scaleRowInt (-(q : Int)) r')) _,
                  addVecInt_assoc]
        _ = addVecInt (addVecInt (scaleRowInt ((p * q : Nat) : Int) r)
              (scaleRowInt ((p * sumNatVec (qs.take rs'.length) : Nat) : Int) r))
              (addVecInt (scaleVecNat p (scaleRowInt (-(q : Int)) r'))
                (scaleVecNat p (matVecNeg m rs' qs))) := (addVecInt_assoc _ _ _).symm

private theorem scaleVecNat_add_left (a b : Nat) (xs : List Int) :
    scaleVecNat (a + b) xs = addVecInt (scaleVecNat a xs) (scaleVecNat b xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaleVecNat, addVecInt, ih, Int.natCast_add, Int.add_mul]

private theorem pairDiffAll_eq (m : Nat) (W' : List (List Nat)) (qs : List Nat)
    (hW' : ∀ r' ∈ W', r'.length = m) (hq_len : qs.length = W'.length)
    (W : List (List Nat)) (ps : List Nat) (hW : ∀ r ∈ W, r.length = m)
    (hp_len : ps.length = W.length) :
    pairDiffAll m W' qs W ps =
      addVecInt (scaleVecNat (sumNatVec qs) (matVecNat m W ps))
        (scaleVecNat (sumNatVec ps) (matVecNeg m W' qs)) := by
  have htake : qs.take W'.length = qs := by
    rw [← hq_len, List.take_length]
  induction W generalizing ps with
  | nil =>
    cases ps with
    | nil =>
      simp only [pairDiffAll, matVecNat, sumNatVec, scaleVecNat_replicate_zero]
      have h0 : ∀ l : List Int, scaleVecNat 0 l = List.replicate l.length 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ ls ih => simp [scaleVecNat, List.replicate_succ, ih]
      have hlen_neg : (matVecNeg m W' qs).length = m := by
        clear h0 htake
        induction W' generalizing qs with
        | nil => simp [matVecNeg]
        | cons r' rs' ih' =>
          cases qs with
          | nil => simp [matVecNeg]
          | cons q qs =>
            simp only [matVecNeg]
            have hr' : r'.length = m := hW' r' (by simp)
            have hrs' : ∀ u ∈ rs', u.length = m := fun u hu => hW' u (by simp [hu])
            have hq' : qs.length = rs'.length := by simp at hq_len; omega
            rw [addVecInt_length _ _ (by rw [scaleRowInt_length, hr', ih' qs hrs' hq']),
                scaleRowInt_length, hr']
      rw [h0, hlen_neg]
      exact (addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)).symm
    | cons _ _ => simp at hp_len
  | cons r rs ih =>
    cases ps with
    | nil => simp at hp_len
    | cons p ps =>
      have hr : r.length = m := hW r (by simp)
      have hrs : ∀ u ∈ rs, u.length = m := fun u hu => hW u (by simp [hu])
      have hp' : ps.length = rs.length := by simp at hp_len; omega
      simp only [pairDiffAll, matVecNat, sumNatVec, scaleVecNat_addVecInt,
        scaleVecNat_add_left, pairDiffOne_eq m r hr p W' qs hW', htake, ih ps hrs hp']
      have hsc :
          scaleRowInt ((p * sumNatVec qs : Nat) : Int) r =
            scaleVecNat (sumNatVec qs) (scaleRowInt (p : Int) r) := by
        rw [scaleVecNat_scaleRowInt, Int.natCast_mul, Int.mul_comm]
      rw [hsc]
      calc
        addVecInt (addVecInt (scaleVecNat (sumNatVec qs) (scaleRowInt (p : Int) r))
            (scaleVecNat p (matVecNeg m W' qs)))
            (addVecInt (scaleVecNat (sumNatVec qs) (matVecNat m rs ps))
              (scaleVecNat (sumNatVec ps) (matVecNeg m W' qs)))
            = addVecInt (scaleVecNat (sumNatVec qs) (scaleRowInt (p : Int) r))
                (addVecInt (scaleVecNat p (matVecNeg m W' qs))
                  (addVecInt (scaleVecNat (sumNatVec qs) (matVecNat m rs ps))
                    (scaleVecNat (sumNatVec ps) (matVecNeg m W' qs)))) := addVecInt_assoc _ _ _
        _ = addVecInt (scaleVecNat (sumNatVec qs) (scaleRowInt (p : Int) r))
                (addVecInt (scaleVecNat (sumNatVec qs) (matVecNat m rs ps))
                  (addVecInt (scaleVecNat p (matVecNeg m W' qs))
                    (scaleVecNat (sumNatVec ps) (matVecNeg m W' qs)))) := by
              rw [← addVecInt_assoc (scaleVecNat p (matVecNeg m W' qs)),
                  addVecInt_comm (scaleVecNat p (matVecNeg m W' qs)) _,
                  addVecInt_assoc]
        _ = addVecInt (addVecInt (scaleVecNat (sumNatVec qs) (scaleRowInt (p : Int) r))
              (scaleVecNat (sumNatVec qs) (matVecNat m rs ps)))
              (addVecInt (scaleVecNat p (matVecNeg m W' qs))
                (scaleVecNat (sumNatVec ps) (matVecNeg m W' qs))) := (addVecInt_assoc _ _ _).symm

private theorem l1NormInt_replicate_zero (m : Nat) :
    l1NormInt (List.replicate m (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, l1NormInt, ih]

private theorem l1NormInt_pairDiffOne_le (m C : Nat) (r : List Nat) (p : Nat)
    (W' : List (List Nat)) (qs : List Nat) (hC : ∀ r' ∈ W', l1DistVec81 r r' ≤ C) :
    l1NormInt (pairDiffOne m r p W' qs) ≤ p * sumNatVec qs * C := by
  induction W' generalizing qs with
  | nil => simp [pairDiffOne, l1NormInt_replicate_zero]
  | cons r' rs' ih =>
    cases qs with
    | nil => simp [pairDiffOne, l1NormInt_replicate_zero]
    | cons q qs =>
      simp only [pairDiffOne, sumNatVec]
      have htri := l1NormInt_addVecInt_le (scaleVecNat (p * q) (diffRowInt r r'))
        (pairDiffOne m r p rs' qs)
      have hcur : l1NormInt (scaleVecNat (p * q) (diffRowInt r r')) ≤ p * q * C := by
        rw [l1NormInt_scaleVecNat, l1NormInt_diffRowInt]
        exact Nat.mul_le_mul_left (p * q) (hC r' (by simp))
      have hrest := ih qs (fun u hu => hC u (by simp [hu]))
      have hdist : p * (q + sumNatVec qs) * C = p * q * C + p * sumNatVec qs * C := by
        rw [Nat.mul_add, Nat.add_mul]
      omega

private theorem l1NormInt_pairDiffAll_le (m C : Nat) (W' : List (List Nat)) (qs : List Nat)
    (W : List (List Nat)) (ps : List Nat) (hC : ∀ r ∈ W, ∀ r' ∈ W', l1DistVec81 r r' ≤ C) :
    l1NormInt (pairDiffAll m W' qs W ps) ≤ sumNatVec ps * sumNatVec qs * C := by
  induction W generalizing ps with
  | nil => simp [pairDiffAll, l1NormInt_replicate_zero]
  | cons r rs ih =>
    cases ps with
    | nil => simp [pairDiffAll, l1NormInt_replicate_zero]
    | cons p ps =>
      simp only [pairDiffAll, sumNatVec]
      have htri := l1NormInt_addVecInt_le (pairDiffOne m r p W' qs) (pairDiffAll m W' qs rs ps)
      have hcur := l1NormInt_pairDiffOne_le m C r p W' qs (fun r' hr' => hC r (by simp) r' hr')
      have hrest := ih ps (fun u hu r' hr' => hC u (by simp [hu]) r' hr')
      have hdist : (p + sumNatVec ps) * sumNatVec qs * C =
          p * sumNatVec qs * C + sumNatVec ps * sumNatVec qs * C := by
        rw [Nat.add_mul, Nat.add_mul]
      omega

/-- Single-Step Dobrushin `ℓ¹` Total-Variation Contraction Theorem:
    if every row of `W` has length `m` and pairwise row `ℓ¹` distance `≤ C`, then for every
    zero-sum signed measure `d` (`W.length = d.length`, `sumInt d = 0`),
    `2 * l1NormInt (matVecMul m W d) ≤ C * l1NormInt d`. -/
theorem dobrushin_step_contraction (m C : Nat) (W : List (List Nat)) (d : List Int)
    (hlen : W.length = d.length) (hW_len : ∀ r ∈ W, r.length = m)
    (hC : ∀ r ∈ W, ∀ r' ∈ W, l1DistVec81 r r' ≤ C) (hzero : sumInt d = 0) :
    2 * l1NormInt (matVecMul m W d) ≤ C * l1NormInt d := by
  let ps := d.map posPart
  let qs := d.map negPart
  have hsum_eq : sumNatVec ps = sumNatVec qs := by
    have h := sumInt_pos_neg d
    rw [hzero] at h
    dsimp only [ps, qs]
    omega
  have hl1 : l1NormInt d = 2 * sumNatVec ps := by
    have h := l1NormInt_pos_neg d
    dsimp only [ps, qs] at hsum_eq ⊢
    omega
  let H := sumNatVec ps
  rcases Nat.eq_zero_or_pos H with hH0 | hHpos
  · have hps0 : sumNatVec ps = 0 := hH0
    have hqs0 : sumNatVec qs = 0 := by omega
    have hall0 : ∀ z ∈ d, z = 0 := by
      have aux : ∀ l : List Int, sumNatVec (l.map posPart) = 0 →
          sumNatVec (l.map negPart) = 0 → ∀ z ∈ l, z = 0 := by
        intro l hp hq z hz
        induction l with
        | nil => cases hz
        | cons a as ihl =>
          simp only [List.map_cons, sumNatVec] at hp hq
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hmem
          · have hsub := pos_sub_neg_eq z
            omega
          · exact ihl (by omega) (by omega) hmem
      exact aux d hps0 hqs0
    have hmat0 : ∀ W0 d0, (∀ r ∈ W0, r.length = m) → (∀ z ∈ d0, z = 0) →
        matVecMul m W0 d0 = List.replicate m 0 := by
      intro W0
      induction W0 with
      | nil => intro d0 _ _; rfl
      | cons r rs ih0 =>
        intro d0 hW0 hd0
        cases d0 with
        | nil => rfl
        | cons c cs =>
          have hc0 : c = 0 := hd0 c (by simp)
          have hcs0 : ∀ z ∈ cs, z = 0 := fun z hz => hd0 z (by simp [hz])
          have hrs : ∀ u ∈ rs, u.length = m := fun u hu => hW0 u (by simp [hu])
          simp only [matVecMul, hc0, ih0 cs hrs hcs0]
          have hsc0 : ∀ l : List Nat, scaleRowInt 0 l = List.replicate l.length 0 := by
            intro l; induction l with | nil => rfl | cons _ ls ihl => simp [scaleRowInt, List.replicate_succ, ihl]
          rw [hsc0 r, hW0 r (by simp)]
          exact addVecInt_replicate_zero_right m (List.replicate m 0) (by simp)
    rw [hmat0 W d hW_len hall0, l1NormInt_replicate_zero]
    omega
  · have hpair := pairDiffAll_eq m W qs hW_len (by simp [qs, hlen]) W ps hW_len (by simp [ps, hlen])
    rw [← hsum_eq, ← scaleVecNat_addVecInt, ← matVecMul_split_pos_neg m W d hW_len] at hpair
    have hle := l1NormInt_pairDiffAll_le m C W qs W ps hC
    rw [hpair, l1NormInt_scaleVecNat, ← hsum_eq] at hle
    have hstep : H * l1NormInt (matVecMul m W d) ≤ H * (H * C) := by
      rw [Nat.mul_assoc] at hle
      exact hle
    have hcancel : l1NormInt (matVecMul m W d) ≤ H * C :=
      Nat.le_of_mul_le_mul_left hstep hHpos
    rw [hl1, Nat.mul_left_comm C 2 H, Nat.mul_comm C H]
    exact Nat.mul_le_mul_left 2 hcancel

/-- General Dobrushin Exponential Total-Variation Decay Theorem:
    iterating `t` steps along a square transition matrix `W` (`W.length = m`, row length `m`,
    row sum `R`, pairwise row `ℓ¹` distance `≤ C`) contracts every zero-sum signed difference `d`
    geometrically: `2^t * l1NormInt (iterMatVecMul m t W d) ≤ C^t * l1NormInt d`. -/
theorem dobrushin_exponential_decay (m R C t : Nat) (W : List (List Nat)) (d : List Int)
    (hsq : W.length = m) (hd_len : d.length = m)
    (hW_len : ∀ r ∈ W, r.length = m) (hW_sum : ∀ r ∈ W, sumNatVec r = R)
    (hC : ∀ r ∈ W, ∀ r' ∈ W, l1DistVec81 r r' ≤ C) (hzero : sumInt d = 0) :
    2 ^ t * l1NormInt (iterMatVecMul m t W d) ≤ C ^ t * l1NormInt d := by
  induction t generalizing d with
  | zero =>
    simp [iterMatVecMul]
  | succ t ih =>
    simp only [iterMatVecMul]
    have hd'_len : (matVecMul m W d).length = m := matVecMul_length m W d hW_len
    have hd'_zero : sumInt (matVecMul m W d) = 0 := by
      rw [sumInt_matVecMul m R W d (by omega) hW_sum, hzero, Int.mul_zero]
    have ih' := ih (matVecMul m W d) hd'_len hd'_zero
    have hstep := dobrushin_step_contraction m C W d (by omega) hW_len hC hzero
    have hm1 := Nat.mul_le_mul_left 2 ih'
    have hm2 := Nat.mul_le_mul_left (C ^ t) hstep
    calc
      2 ^ (t + 1) * l1NormInt (iterMatVecMul m t W (matVecMul m W d))
          = 2 * (2 ^ t * l1NormInt (iterMatVecMul m t W (matVecMul m W d))) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
      _ ≤ 2 * (C ^ t * l1NormInt (matVecMul m W d)) := hm1
      _ = C ^ t * (2 * l1NormInt (matVecMul m W d)) := Nat.mul_left_comm 2 (C ^ t) _
      _ ≤ C ^ t * (C * l1NormInt d) := hm2
      _ = C ^ (t + 1) * l1NormInt d := by rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-- The multiplicative group `(ℤ/81ℤ)ˣ` of order `54`. -/
def unitsMod81 : List Nat :=
  [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26,
   28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53,
   55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80]

/-- Exponent indices `[1 .. 54]` matching `φ(81) = 54`. -/
def exps54 : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
   19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54]

/-- Unnormalized `54`-valuation geometric Syracuse transition weight on `(ℤ/81ℤ)ˣ`
    (row sum `2^54 - 1 = 18,014,398,509,481,983`). -/
def syracWeightMod81 (x y : Nat) : Nat :=
  exps54.foldl
    (fun acc a => acc + if ((3 * x + 1) * 2 ^ (54 - a)) % 81 = y then 2 ^ (54 - a) else 0) 0

def rowSumMod81 (x : Nat) : Nat :=
  unitsMod81.foldl (fun acc y => acc + syracWeightMod81 x y) 0

def l1DistMod81 (u v : Nat) : Nat :=
  unitsMod81.foldl
    (fun acc y =>
      let wu := syracWeightMod81 u y
      let wv := syracWeightMod81 v y
      acc + (if wu ≥ wv then wu - wv else wv - wu)) 0

private def syracPairs81 (u : Nat) : List (Nat × Nat) :=
  exps54.map (fun a => (((3 * u + 1) * 2 ^ (54 - a)) % 81, 2 ^ (54 - a)))

/-- Single-pass row vector builder on `(ℤ/81ℤ)ˣ` (computes modular powers once per row). -/
def rowVecMod81 (u : Nat) : List Nat :=
  let ps := syracPairs81 u
  unitsMod81.map (fun y => ps.foldl (fun acc p => if p.1 = y then acc + p.2 else acc) 0)

/-- Full `54 × 54` unnormalized Syracuse transition matrix on `(ℤ/81ℤ)ˣ`. -/
def syracMatrixMod81 : List (List Nat) :=
  unitsMod81.map rowVecMod81

private theorem foldl_pairs_eq (u y : Nat) (as : List Nat) :
    ∀ acc,
      (as.map (fun a => (((3 * u + 1) * 2 ^ (54 - a)) % 81, 2 ^ (54 - a)))).foldl
        (fun a p => if p.1 = y then a + p.2 else a) acc =
      as.foldl
        (fun a b => a + if ((3 * u + 1) * 2 ^ (54 - b)) % 81 = y then 2 ^ (54 - b) else 0) acc := by
  induction as with
  | nil => intro acc; rfl
  | cons a as ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    by_cases h : ((3 * u + 1) * 2 ^ (54 - a)) % 81 = y
    · simp only [h, ↓reduceIte]
      exact ih (acc + 2 ^ (54 - a))
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih acc

private theorem rowVecMod81_eq_map (u : Nat) :
    rowVecMod81 u = unitsMod81.map (fun y => syracWeightMod81 u y) := by
  dsimp only [rowVecMod81, syracPairs81, syracWeightMod81]
  congr 1
  funext y
  exact foldl_pairs_eq u y exps54 0

private theorem foldl_sum81_eq (ys : List Nat) (f : Nat → Nat) :
    ∀ acc, ys.foldl (fun a y => a + f y) acc = acc + sumNatVec (ys.map f) := by
  induction ys with
  | nil => intro acc; simp [sumNatVec]
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, sumNatVec, ih]
    omega

private theorem foldl_l181_eq (ys : List Nat) (f g : Nat → Nat) :
    ∀ acc, ys.foldl (fun a y => a + (if f y ≥ g y then f y - g y else g y - f y)) acc =
      acc + l1DistVec81 (ys.map f) (ys.map g) := by
  induction ys with
  | nil => intro acc; simp [l1DistVec81]
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, l1DistVec81, ih]
    omega

private theorem rowSumMod81_eq_sumVec (x : Nat) : rowSumMod81 x = sumNatVec (rowVecMod81 x) := by
  rw [rowVecMod81_eq_map]
  unfold rowSumMod81
  rw [foldl_sum81_eq]
  exact Nat.zero_add _

private theorem l1DistMod81_eq_l1DistVec (u v : Nat) :
    l1DistMod81 u v = l1DistVec81 (rowVecMod81 u) (rowVecMod81 v) := by
  rw [rowVecMod81_eq_map, rowVecMod81_eq_map]
  unfold l1DistMod81
  rw [foldl_l181_eq]
  exact Nat.zero_add _

private theorem list_all_map_81 {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, ih]

private theorem pow2_orbit_mod_81 :
    let pows := exps54.map (fun a => (2 ^ a) % 81)
    unitsMod81.all (fun u => pows.contains u) = true := by
  decide

/-- `2` is a primitive root modulo `81` (every element of `(ℤ/81ℤ)ˣ` is a power of `2 mod 81`). -/
theorem two_primitive_root_mod_81 :
    unitsMod81.all (fun u => exps54.any (fun a => (2 ^ a) % 81 == u)) = true := by
  have h := pow2_orbit_mod_81
  rw [List.all_eq_true] at h ⊢
  intro u hu
  have hmem := h u hu
  have aux : ∀ (l : List Nat), (l.map (fun a => (2 ^ a) % 81)).contains u = true →
      l.any (fun a => (2 ^ a) % 81 == u) = true := by
    intro l hl
    induction l with
    | nil => simp [List.contains, List.elem] at hl
    | cons a as ih =>
      simp only [List.map_cons, List.contains, List.elem, List.any_cons] at hl ⊢
      cases hEq : (u == (2 ^ a) % 81)
      · rw [hEq] at hl
        have hEq' : ((2 ^ a) % 81 == u) = false := by
          cases h2 : ((2 ^ a) % 81 == u)
          · rfl
          · have : (2 ^ a) % 81 = u := beq_iff_eq.mp h2
            rw [this] at hEq
            simp at hEq
        rw [hEq']
        exact ih hl
      · have heq : u = (2 ^ a) % 81 := beq_iff_eq.mp hEq
        rw [heq]
        simp
  exact aux exps54 hmem

set_option maxRecDepth 40000 in
private theorem mod81_rowsums_check :
    syracMatrixMod81.all (fun r => sumNatVec r == 18014398509481983) = true := by
  decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_0 :
    let rows := syracMatrixMod81
    ((rows.drop 0).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_1 :
    let rows := syracMatrixMod81
    ((rows.drop 6).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_2 :
    let rows := syracMatrixMod81
    ((rows.drop 12).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_3 :
    let rows := syracMatrixMod81
    ((rows.drop 18).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_4 :
    let rows := syracMatrixMod81
    ((rows.drop 24).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_5 :
    let rows := syracMatrixMod81
    ((rows.drop 30).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_6 :
    let rows := syracMatrixMod81
    ((rows.drop 36).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_7 :
    let rows := syracMatrixMod81
    ((rows.drop 42).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

set_option maxRecDepth 40000 in
private theorem mod81_slice_8 :
    let rows := syracMatrixMod81
    ((rows.drop 48).take 6).all (fun ru => rows.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by decide

private theorem list_all_take_drop {α : Type} (xs : List α) (n : Nat) (p : α → Bool)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]
  rfl

private theorem list_drop_drop {α : Type} (xs : List α) (a b : Nat) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  induction a generalizing xs with
  | zero => simp
  | succ a ih =>
    cases xs with
    | nil => simp
    | cons _ xs =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      simp only [List.drop_succ_cons]
      exact ih xs

private theorem mod81_all_pairs_check :
    syracMatrixMod81.all
      (fun ru => syracMatrixMod81.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))) = true := by
  let P := fun ru => syracMatrixMod81.all (fun rv => decide (l1DistVec81 ru rv ≤ 36028796347875330))
  have h54 : syracMatrixMod81.length = 54 := by decide
  have h8 : (syracMatrixMod81.drop 48).all P = true := by
    have htake : (syracMatrixMod81.drop 48).take 6 = syracMatrixMod81.drop 48 := by
      have hlen : (syracMatrixMod81.drop 48).length ≤ 6 := by simp [h54]
      exact List.take_of_length_le hlen
    rw [← htake]
    exact mod81_slice_8
  have h7 : (syracMatrixMod81.drop 42).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_7 (by rw [list_drop_drop]; exact h8)
  have h6 : (syracMatrixMod81.drop 36).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_6 (by rw [list_drop_drop]; exact h7)
  have h5 : (syracMatrixMod81.drop 30).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_5 (by rw [list_drop_drop]; exact h6)
  have h4 : (syracMatrixMod81.drop 24).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_4 (by rw [list_drop_drop]; exact h5)
  have h3 : (syracMatrixMod81.drop 18).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_3 (by rw [list_drop_drop]; exact h4)
  have h2 : (syracMatrixMod81.drop 12).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_2 (by rw [list_drop_drop]; exact h3)
  have h1 : (syracMatrixMod81.drop 6).all P = true :=
    list_all_take_drop _ 6 P mod81_slice_1 (by rw [list_drop_drop]; exact h2)
  exact list_all_take_drop syracMatrixMod81 6 P mod81_slice_0 h1

/-- Dobrushin Contraction Theorem on `(ℤ/81ℤ)ˣ`:
    Every row of the `54`-valuation Syracuse transition matrix sums to `18,014,398,509,481,983`
    (`= 2^54 - 1`), and for every pair `u, v ∈ (ℤ/81ℤ)ˣ`,
    `l1DistMod81 u v ≤ 36,028,796,347,875,330 < 36,028,797,018,963,966 = 2 * (2^54 - 1)`
    (exact Dobrushin contraction ratio `2,001,599,797,104,185 / 2,001,599,834,386,887 < 1`). -/
theorem dobrushin_contraction_mod_81 :
    unitsMod81.all (fun x => rowSumMod81 x == 18014398509481983) = true ∧
    unitsMod81.all (fun u =>
      unitsMod81.all (fun v => decide (l1DistMod81 u v ≤ 36028796347875330))) = true := by
  have hsum := mod81_rowsums_check
  have hdist := mod81_all_pairs_check
  unfold syracMatrixMod81 at hsum hdist
  refine ⟨?_, ?_⟩
  · simp only [list_all_map_81] at hsum
    rw [List.all_eq_true] at hsum ⊢
    intro x hx
    rw [rowSumMod81_eq_sumVec]
    exact hsum x hx
  · simp only [list_all_map_81] at hdist
    rw [List.all_eq_true] at hdist ⊢
    intro u hu
    have hdu := hdist u hu
    rw [List.all_eq_true] at hdu ⊢
    intro v hv
    rw [l1DistMod81_eq_l1DistVec]
    exact hdu v hv

/-- Concrete Exponential Total-Variation Decay on `(ℤ/81ℤ)ˣ`:
    iterating `t` steps of the `54`-valuation Syracuse kernel on any zero-sum signed measure `d`
    contracts `ℓ¹` norm geometrically with factor `(36,028,796,347,875,330 / (2 * (2^54 - 1)))^t < 1`. -/
theorem mod81_exponential_tv_decay (t : Nat) (d : List Int)
    (hd_len : d.length = 54) (hzero : sumInt d = 0) :
    2 ^ t * l1NormInt (iterMatVecMul 54 t syracMatrixMod81 d) ≤
      36028796347875330 ^ t * l1NormInt d := by
  have hsq : syracMatrixMod81.length = 54 := by decide
  have hW_len : ∀ r ∈ syracMatrixMod81, r.length = 54 := by
    intro r hr
    unfold syracMatrixMod81 at hr
    rw [List.mem_map] at hr
    obtain ⟨u, _, rfl⟩ := hr
    unfold rowVecMod81
    rw [List.length_map]
    decide
  have hW_sum : ∀ r ∈ syracMatrixMod81, sumNatVec r = 18014398509481983 := by
    intro r hr
    have h := mod81_rowsums_check
    rw [List.all_eq_true] at h
    exact beq_iff_eq.mp (h r hr)
  have hC : ∀ r ∈ syracMatrixMod81, ∀ r' ∈ syracMatrixMod81,
      l1DistVec81 r r' ≤ 36028796347875330 := by
    intro r hr r' hr'
    have h := mod81_all_pairs_check
    rw [List.all_eq_true] at h
    have hr_all := h r hr
    rw [List.all_eq_true] at hr_all
    exact of_decide_eq_true (hr_all r' hr')
  exact dobrushin_exponential_decay 54 18014398509481983 36028796347875330 t
    syracMatrixMod81 d hsq hd_len hW_len hW_sum hC hzero

end CollatzLean
