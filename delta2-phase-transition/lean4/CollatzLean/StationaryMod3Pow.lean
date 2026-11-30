import CollatzLean.Mod81Contraction

namespace CollatzLean

/-!
# Phase 15D: Skewed `3`-Adic Stationary Eigenvectors & Exponential Ergodic Convergence

Extends `ModThreeMarkov.lean` (`(ℤ/9ℤ)ˣ`, `5/7`), `Mod27Contraction.lean` (`(ℤ/27ℤ)ˣ`, `28985/29127`),
and `Mod81Contraction.lean` (`dobrushin_exponential_decay`):

1. **`uniform_not_stationary_mod_9`:**
   Proves uniform Haar measure on `(ℤ/9ℤ)ˣ` is NOT stationary (`W_9^T · 1 = [60, 120, 51, 30, 15, 102] ≠ 63 · 1`).
2. **`stationary_eigenvector_mod_9` & `stationary_eigenvector_mod_27`:**
   Certifies the exact primitive positive integer left-eigenvectors:
   * `π_9  = [8, 16, 11, 4, 2, 22]` (mass `63 = 2^6 - 1`) on `(ℤ/9ℤ)ˣ`,
   * `π_27` (mass `262,143 = 2^18 - 1`) on `(ℤ/27ℤ)ˣ`,
   together with exact projective fiber compatibility **`stationary_projective_compat_27_to_9`**
   (`∑_{y ≡ r (mod 9)} π_27(y) = 4,161 * π_9(r)`).
3. **`stationary_exponential_convergence`:**
   General theorem proving `2^t * ‖W^t p - R^t π‖₁ ≤ C^t * ‖p - π‖₁` for every distribution `p`
   of equal total mass (`sumInt p = sumInt pi`), instantiated concretely for `(ℤ/9ℤ)ˣ` and `(ℤ/27ℤ)ˣ`.
-/

/-- Explicit `6 × 6` unnormalized geometric Syracuse matrix on `(ℤ/9ℤ)ˣ`. -/
def syracMatrixMod9 : List (List Nat) :=
  unitsMod9.map (fun x => unitsMod9.map (fun y => syracWeightMod9 x y))

/-- Explicit `18 × 18` unnormalized geometric Syracuse matrix on `(ℤ/27ℤ)ˣ`. -/
def syracMatrixMod27 : List (List Nat) :=
  unitsMod27.map (fun x => unitsMod27.map (fun y => syracWeightMod27 x y))

/-- Exact primitive stationary eigenvector on `(ℤ/9ℤ)ˣ` (mass `63 = 2^6 - 1`). -/
def stationaryMod9 : List Int :=
  [8, 16, 11, 4, 2, 22]

/-- Exact stationary eigenvector on `(ℤ/27ℤ)ˣ` (mass `262,143 = 2^18 - 1`). -/
def stationaryMod27 : List Int :=
  [9632, 19264, 5240, 8632, 2408, 10480, 17264, 12784, 23285,
   4816, 4316, 34492, 6392, 34528, 17246, 3196, 1598, 46570]

/-- Componentwise subtraction of integer vectors. -/
def subVecInt : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: subVecInt xs ys

/-- Non-uniformity of Syracuse stationary measure modulo `9`:
    uniform mass `[1, 1, 1, 1, 1, 1]` maps to `[60, 120, 51, 30, 15, 102] ≠ [63, 63, 63, 63, 63, 63]`. -/
theorem uniform_not_stationary_mod_9 :
    matVecMul 6 syracMatrixMod9 [1, 1, 1, 1, 1, 1] = [60, 120, 51, 30, 15, 102] ∧
    matVecMul 6 syracMatrixMod9 [1, 1, 1, 1, 1, 1] ≠ scaleVecNat 63 [1, 1, 1, 1, 1, 1] := by
  decide

/-- Exact Stationary Eigenvector on `(ℤ/9ℤ)ˣ`:
    `sumInt stationaryMod9 = 63` and `π_9 * W_9 = 63 * π_9`. -/
theorem stationary_eigenvector_mod_9 :
    sumInt stationaryMod9 = 63 ∧
    matVecMul 6 syracMatrixMod9 stationaryMod9 = scaleVecNat 63 stationaryMod9 := by
  decide

private theorem stat27_sum_check : sumInt stationaryMod27 = 262143 := by
  decide

private theorem stat27_eigen_check :
    matVecMul 18 syracMatrixMod27 stationaryMod27 = scaleVecNat 262143 stationaryMod27 := by
  decide

/-- Exact Stationary Eigenvector on `(ℤ/27ℤ)ˣ`:
    `sumInt stationaryMod27 = 262,143` (`= 2^18 - 1`) and `π_27 * W_27 = 262,143 * π_27`. -/
theorem stationary_eigenvector_mod_27 :
    sumInt stationaryMod27 = 262143 ∧
    matVecMul 18 syracMatrixMod27 stationaryMod27 = scaleVecNat 262143 stationaryMod27 :=
  ⟨stat27_sum_check, stat27_eigen_check⟩

private def project27To9 (v : List Int) : List Int :=
  unitsMod9.map (fun r =>
    ((List.range 18).foldl (fun acc i =>
      if unitsMod27.getD i 0 % 9 == r then acc + v.getD i 0 else acc) 0))

/-- Projective Coherence (`(ℤ/27ℤ)ˣ ↠ (ℤ/9ℤ)ˣ`):
    summing `stationaryMod27` over each residue fiber `{y ∈ (ℤ/27ℤ)ˣ : y ≡ r (mod 9)}`
    recovers exactly `4,161 * stationaryMod9` (`4,161 = 262,143 / 63`). -/
theorem stationary_projective_compat_27_to_9 :
    project27To9 stationaryMod27 = scaleVecNat 4161 stationaryMod9 := by
  decide

private theorem subVecInt_length (xs ys : List Int) (h : xs.length = ys.length) :
    (subVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [subVecInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem sumInt_subVecInt (xs ys : List Int) (h : xs.length = ys.length) :
    sumInt (subVecInt xs ys) = sumInt xs - sumInt ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [subVecInt, sumInt]
      have hsub := ih ys (by simp at h; omega)
      rw [hsub]
      omega

private theorem subVecInt_add_self_right (xs ys zs : List Int)
    (h1 : xs.length = ys.length) (h2 : ys.length = zs.length) :
    subVecInt (addVecInt xs zs) (addVecInt ys zs) = subVecInt xs ys := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil =>
      cases zs with
      | nil => rfl
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases ys with
    | nil => simp at h1
    | cons y ys =>
      cases zs with
      | nil => simp at h2
      | cons z zs =>
        simp only [List.length_cons] at h1 h2
        simp only [addVecInt, subVecInt, List.cons.injEq]
        refine ⟨?_, ih ys zs (by omega) (by omega)⟩
        omega

private theorem addVecInt_subVecInt_pair (a b c d : List Int)
    (h1 : a.length = c.length) (h2 : b.length = d.length) (h3 : a.length = b.length) :
    addVecInt (subVecInt a c) (subVecInt b d) = subVecInt (addVecInt a b) (addVecInt c d) := by
  induction a generalizing b c d with
  | nil =>
    cases b with
    | nil =>
      cases c with
      | nil =>
        cases d with
        | nil => rfl
        | cons _ _ => simp at h2
      | cons _ _ => simp at h1
    | cons _ _ => simp at h3
  | cons x xs ih =>
    cases b with
    | nil => simp at h3
    | cons y ys =>
      cases c with
      | nil => simp at h1
      | cons u us =>
        cases d with
        | nil => simp at h2
        | cons v vs =>
          simp only [List.length_cons] at h1 h2 h3
          simp only [subVecInt, addVecInt, List.cons.injEq]
          refine ⟨?_, ih ys us vs (by omega) (by omega) (by omega)⟩
          omega

private theorem scaleRowInt_sub (c1 c2 : Int) (r : List Nat) :
    subVecInt (scaleRowInt c1 r) (scaleRowInt c2 r) = scaleRowInt (c1 - c2) r := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [scaleRowInt, subVecInt, List.cons.injEq, ih, and_true]
    rw [Int.sub_mul]

private theorem addVecInt_len_15d (xs ys : List Int) (h : xs.length = ys.length) :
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

private theorem scaleRowInt_len_15d (c : Int) (r : List Nat) :
    (scaleRowInt c r).length = r.length := by
  induction r with
  | nil => rfl
  | cons _ ws ih => simp [scaleRowInt, ih]

private theorem matVecMul_len_15d (m : Nat) (W : List (List Nat)) (d : List Int)
    (hW : ∀ r ∈ W, r.length = m) : (matVecMul m W d).length = m := by
  induction W generalizing d with
  | nil => simp [matVecMul]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul]
    | cons c cs =>
      simp only [matVecMul]
      have hr : r.length = m := hW r (by simp)
      have hrs : ∀ u ∈ rs, u.length = m := fun u hu => hW u (by simp [hu])
      have hsc : (scaleRowInt c r).length = m := by rw [scaleRowInt_len_15d, hr]
      have hih : (matVecMul m rs cs).length = m := ih cs hrs
      rw [addVecInt_len_15d _ _ (by omega), hsc]

private theorem matVecMul_subVecInt (m : Nat) (W : List (List Nat)) (p q : List Int)
    (hp : W.length = p.length) (hq : W.length = q.length) (hW : ∀ r ∈ W, r.length = m) :
    matVecMul m W (subVecInt p q) = subVecInt (matVecMul m W p) (matVecMul m W q) := by
  induction W generalizing p q with
  | nil =>
    simp [matVecMul]
    have hrep : ∀ k, subVecInt (List.replicate k 0) (List.replicate k 0) = List.replicate k 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, subVecInt, ihk]
    exact (hrep m).symm
  | cons r rs ih =>
    cases p with
    | nil => simp at hp
    | cons a as =>
      cases q with
      | nil => simp at hq
      | cons b bs =>
        have hr : r.length = m := hW r (by simp)
        have hrs : ∀ u ∈ rs, u.length = m := fun u hu => hW u (by simp [hu])
        have hpa : rs.length = as.length := by simp at hp; omega
        have hqb : rs.length = bs.length := by simp at hq; omega
        simp only [subVecInt, matVecMul]
        rw [ih as bs hpa hqb hrs, ← scaleRowInt_sub]
        have h1 : (scaleRowInt a r).length = (scaleRowInt b r).length := by
          rw [scaleRowInt_len_15d, scaleRowInt_len_15d]
        have h2 : (matVecMul m rs as).length = (matVecMul m rs bs).length := by
          rw [matVecMul_len_15d m rs as hrs, matVecMul_len_15d m rs bs hrs]
        have h3 : (scaleRowInt a r).length = (matVecMul m rs as).length := by
          rw [scaleRowInt_len_15d, hr, matVecMul_len_15d m rs as hrs]
        exact addVecInt_subVecInt_pair _ _ _ _ h1 h2 h3

private theorem scaleRowInt_scaleNat (k : Nat) (c : Int) (r : List Nat) :
    scaleRowInt ((k : Int) * c) r = scaleVecNat k (scaleRowInt c r) := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [scaleRowInt, scaleVecNat, ih, Int.mul_assoc]

private theorem addVecInt_scaleVecNat (k : Nat) (xs ys : List Int) :
    scaleVecNat k (addVecInt xs ys) = addVecInt (scaleVecNat k xs) (scaleVecNat k ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [addVecInt, scaleVecNat, ih, Int.mul_add]

private theorem scaleVecNat_replicate_zero_15d (k m : Nat) :
    scaleVecNat k (List.replicate m 0) = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, scaleVecNat, ih]

private theorem matVecMul_scaleVecNat (m k : Nat) (W : List (List Nat)) (d : List Int) :
    matVecMul m W (scaleVecNat k d) = scaleVecNat k (matVecMul m W d) := by
  induction W generalizing d with
  | nil =>
    simp [matVecMul, scaleVecNat_replicate_zero_15d]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul, scaleVecNat, scaleVecNat_replicate_zero_15d]
    | cons c cs =>
      simp only [scaleVecNat, matVecMul]
      rw [ih cs, scaleRowInt_scaleNat, addVecInt_scaleVecNat]

private theorem scaleVecNat_mul (a b : Nat) (xs : List Int) :
    scaleVecNat a (scaleVecNat b xs) = scaleVecNat (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaleVecNat, ih, Int.natCast_mul, Int.mul_assoc]

private theorem scaleVecNat_len_15d (k : Nat) (xs : List Int) :
    (scaleVecNat k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [scaleVecNat, ih]

private theorem iterMatVecMul_subVecInt_stationary (m R t : Nat) (W : List (List Nat))
    (p pi : List Int) (hsq : W.length = m) (hp : p.length = m) (hpi : pi.length = m)
    (hW : ∀ r ∈ W, r.length = m) (hstat : matVecMul m W pi = scaleVecNat R pi) :
    iterMatVecMul m t W (subVecInt p pi) = subVecInt (iterMatVecMul m t W p) (scaleVecNat (R ^ t) pi) := by
  induction t generalizing p pi with
  | zero =>
    simp only [iterMatVecMul, Nat.pow_zero]
    have hs1 : scaleVecNat 1 pi = pi := by
      clear hstat hpi hsq hp hW
      induction pi with
      | nil => rfl
      | cons x xs ih => simp [scaleVecNat, ih]
    rw [hs1]
  | succ t ih =>
    simp only [iterMatVecMul]
    have hm_sub : matVecMul m W (subVecInt p pi) = subVecInt (matVecMul m W p) (matVecMul m W pi) :=
      matVecMul_subVecInt m W p pi (by omega) (by omega) hW
    have hp'_len : (matVecMul m W p).length = m := matVecMul_len_15d m W p hW
    have hstep_sub :
        iterMatVecMul m t W (matVecMul m W (subVecInt p pi)) =
          iterMatVecMul m t W (subVecInt (matVecMul m W p) (scaleVecNat R pi)) := by
      rw [hm_sub, hstat]
    have hstat_R : matVecMul m W (scaleVecNat R pi) = scaleVecNat R (scaleVecNat R pi) := by
      rw [matVecMul_scaleVecNat, hstat]
    have hlen_R : (scaleVecNat R pi).length = m := by
      rw [scaleVecNat_len_15d, hpi]
    have ih' := ih (matVecMul m W p) (scaleVecNat R pi) hp'_len hlen_R hstat_R
    rw [hstep_sub, ih', scaleVecNat_mul, ← Nat.pow_succ]

/-- General Dobrushin Stationary Convergence Theorem:
    for any Markov kernel `W` with row sum `R`, pairwise row `ℓ¹` bound `C`, and stationary
    eigenvector `π` (`matVecMul m W π = R • π`), every equal-mass initial distribution `p`
    converges exponentially to `π` at rate `(C / (2R))^t`:
    `2^t * ‖W^t p - R^t π‖₁ ≤ C^t * ‖p - π‖₁`. -/
theorem stationary_exponential_convergence (m R C t : Nat) (W : List (List Nat)) (p pi : List Int)
    (hsq : W.length = m) (hp_len : p.length = m) (hpi_len : pi.length = m)
    (hW_len : ∀ r ∈ W, r.length = m) (hW_sum : ∀ r ∈ W, sumNatVec r = R)
    (hC : ∀ r ∈ W, ∀ r' ∈ W, l1DistVec81 r r' ≤ C)
    (hstat : matVecMul m W pi = scaleVecNat R pi) (hmass : sumInt p = sumInt pi) :
    2 ^ t * l1NormInt (subVecInt (iterMatVecMul m t W p) (scaleVecNat (R ^ t) pi)) ≤
      C ^ t * l1NormInt (subVecInt p pi) := by
  have hzero : sumInt (subVecInt p pi) = 0 := by
    rw [sumInt_subVecInt p pi (by omega), hmass]
    omega
  have hd_len : (subVecInt p pi).length = m := by
    rw [subVecInt_length p pi (by omega), hp_len]
  have hdob := dobrushin_exponential_decay m R C t W (subVecInt p pi) hsq hd_len hW_len hW_sum hC hzero
  rw [iterMatVecMul_subVecInt_stationary m R t W p pi hsq hp_len hpi_len hW_len hstat] at hdob
  exact hdob

private theorem mod9_rows_check :
    syracMatrixMod9.length = 6 ∧
    syracMatrixMod9.all (fun r => r.length == 6 && (sumNatVec r == 63)) = true ∧
    syracMatrixMod9.all (fun ru => syracMatrixMod9.all (fun rv => decide (l1DistVec81 ru rv ≤ 90))) = true := by
  decide

/-- Concrete Exponential Stationary Convergence on `(ℤ/9ℤ)ˣ` (rate `90 / 126 = 5 / 7 < 1`). -/
theorem mod9_converges_to_stationary (t : Nat) (p : List Int)
    (hp_len : p.length = 6) (hmass : sumInt p = 63) :
    2 ^ t * l1NormInt (subVecInt (iterMatVecMul 6 t syracMatrixMod9 p) (scaleVecNat (63 ^ t) stationaryMod9)) ≤
      90 ^ t * l1NormInt (subVecInt p stationaryMod9) := by
  obtain ⟨hsq, hrow, hC⟩ := mod9_rows_check
  have hW_len : ∀ r ∈ syracMatrixMod9, r.length = 6 := by
    intro r hr
    rw [List.all_eq_true] at hrow
    have h := hrow r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hW_sum : ∀ r ∈ syracMatrixMod9, sumNatVec r = 63 := by
    intro r hr
    rw [List.all_eq_true] at hrow
    have h := hrow r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  have hC_all : ∀ r ∈ syracMatrixMod9, ∀ r' ∈ syracMatrixMod9, l1DistVec81 r r' ≤ 90 := by
    intro r hr r' hr'
    rw [List.all_eq_true] at hC
    have hr_all := hC r hr
    rw [List.all_eq_true] at hr_all
    exact of_decide_eq_true (hr_all r' hr')
  exact stationary_exponential_convergence 6 63 90 t syracMatrixMod9 p stationaryMod9
    hsq hp_len (by decide) hW_len hW_sum hC_all stationary_eigenvector_mod_9.2 (by rw [hmass]; exact stationary_eigenvector_mod_9.1.symm)

private theorem mod27_rows_check :
    syracMatrixMod27.length = 18 ∧
    syracMatrixMod27.all (fun r => r.length == 18 && (sumNatVec r == 262143)) = true := by
  decide

set_option maxRecDepth 40000 in
private theorem mod27_pairs_check :
    syracMatrixMod27.all
      (fun ru => syracMatrixMod27.all (fun rv => decide (l1DistVec81 ru rv ≤ 521730))) = true := by
  decide

/-- Concrete Exponential Stationary Convergence on `(ℤ/27ℤ)ˣ` (rate `28,985 / 29,127 < 1`). -/
theorem mod27_converges_to_stationary (t : Nat) (p : List Int)
    (hp_len : p.length = 18) (hmass : sumInt p = 262143) :
    2 ^ t * l1NormInt (subVecInt (iterMatVecMul 18 t syracMatrixMod27 p) (scaleVecNat (262143 ^ t) stationaryMod27)) ≤
      521730 ^ t * l1NormInt (subVecInt p stationaryMod27) := by
  obtain ⟨hsq, hrow⟩ := mod27_rows_check
  have hW_len : ∀ r ∈ syracMatrixMod27, r.length = 18 := by
    intro r hr
    rw [List.all_eq_true] at hrow
    have h := hrow r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hW_sum : ∀ r ∈ syracMatrixMod27, sumNatVec r = 262143 := by
    intro r hr
    rw [List.all_eq_true] at hrow
    have h := hrow r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  have hC_all : ∀ r ∈ syracMatrixMod27, ∀ r' ∈ syracMatrixMod27, l1DistVec81 r r' ≤ 521730 := by
    intro r hr r' hr'
    have h := mod27_pairs_check
    rw [List.all_eq_true] at h
    have hr_all := h r hr
    rw [List.all_eq_true] at hr_all
    exact of_decide_eq_true (hr_all r' hr')
  exact stationary_exponential_convergence 18 262143 521730 t syracMatrixMod27 p stationaryMod27
    hsq hp_len (by decide) hW_len hW_sum hC_all stationary_eigenvector_mod_27.2
    (by rw [hmass]; exact stationary_eigenvector_mod_27.1.symm)

end CollatzLean
