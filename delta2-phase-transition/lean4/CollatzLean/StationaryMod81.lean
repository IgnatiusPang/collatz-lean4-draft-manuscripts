import CollatzLean.Mod81Contraction
import CollatzLean.StationaryMod3Pow

namespace CollatzLean

/-!
# Phase 16C: Exact `(ℤ/81ℤ)ˣ` Stationary Eigenvector & 3-Adic Projective Limit Tower

Completes the 4th level (`3^4 = 81`, `φ(81) = 54`) of the `3`-adic Syracuse stationary measure
tower `(ℤ/81ℤ)ˣ ↠ (ℤ/27ℤ)ˣ ↠ (ℤ/9ℤ)ˣ`:

1. **`uniform_not_stationary_mod_27` & `uniform_not_stationary_mod_81`:**
   Proves uniform Haar measure fails stationarity modulo `27` and `81`.
2. **`stationary_eigenvector_mod_81`:**
   Certifies the exact primitive positive `54`-entry integer left-eigenvector `π_81` of
   `syracMatrixMod81` with eigenvalue / row sum **`2^54 - 1 = 18,014,398,509,481,983`**.
3. **`stationary_projective_compat_81_to_27` & `stationary_projective_compat_81_to_9`:**
   Proves exact projective coherence across three consecutive `3`-adic levels:
   * `∑_{y ≡ r (mod 27)} π_81(y) = 68,719,738,881 * π_27(r)` (`(2^54 - 1) / (2^18 - 1)`),
   * `∑_{y ≡ r (mod 9)} π_81(y) = 285,942,833,483,841 * π_9(r)` (`(2^54 - 1) / (2^6 - 1)`).
4. **`mod81_converges_to_stationary`:**
   Geometric `ℓ¹` convergence of every equal-mass distribution modulo `81` to `π_81` at exact
   Dobrushin contraction rate `36,028,796,347,875,330 / (2 * (2^54 - 1)) < 1`.
-/

/-- Exact `54`-entry stationary left-eigenvector on `(ℤ/81ℤ)ˣ` (total mass `2^54 - 1`). -/
def stationaryMod81 : List Int :=
  [206304311253152, 412608622506304, 163308720110816, 301050069372640, 81671712270368, 326617440221632,
   602100138745280, 258424660871968, 600646079023112, 163343424540736, 60046094422472, 455371241498248,
   178974237051488, 1204200277490560, 351372190518488, 64606165217992, 44743559262872, 1201292158046224,
   326686849081472, 257834729134336, 120369824284304, 120092188844944, 32229341141792, 152825774682640,
   344093055606416, 357948474102976, 808261435137035, 103152155626576, 150525034686320, 702744381036976,
   129212330435984, 480368755379776, 227685620749124, 89487118525744, 32303082608996, 382463211367876,
   128917364567168, 653373698162944, 76412887341320, 172046527803208, 51576077813288, 240739648568608,
   240184377689888, 262140006879760, 191231605683938, 64458682283584, 86023263901604, 1212165610948228,
   131070003439880, 688186111212832, 606082805474114, 65535001719940, 32767500859970, 1616522870274070]

/-- Non-uniformity of Syracuse stationary measure modulo `27`:
    uniform mass `[1, ..., 1]` fails stationarity on `(ℤ/27ℤ)ˣ`. -/
theorem uniform_not_stationary_mod_27 :
    matVecMul 18 syracMatrixMod27 (List.replicate 18 1) ≠
      scaleVecNat 262143 (List.replicate 18 1) := by
  decide

/-- Non-uniformity of Syracuse stationary measure modulo `81`:
    uniform mass `[1, ..., 1]` fails stationarity on `(ℤ/81ℤ)ˣ`. -/
theorem uniform_not_stationary_mod_81 :
    matVecMul 54 syracMatrixMod81 (List.replicate 54 1) ≠
      scaleVecNat 18014398509481983 (List.replicate 54 1) := by
  decide

private theorem stat81_sum_check : sumInt stationaryMod81 = 18014398509481983 := by
  decide

private theorem stat81_eigen_check :
    matVecMul 54 syracMatrixMod81 stationaryMod81 =
      scaleVecNat 18014398509481983 stationaryMod81 := by
  decide

/-- Exact Stationary Eigenvector on `(ℤ/81ℤ)ˣ`:
    `sumInt stationaryMod81 = 18,014,398,509,481,983` (`= 2^54 - 1`) and
    `π_81 * W_81 = (2^54 - 1) * π_81`. -/
theorem stationary_eigenvector_mod_81 :
    sumInt stationaryMod81 = 18014398509481983 ∧
    matVecMul 54 syracMatrixMod81 stationaryMod81 =
      scaleVecNat 18014398509481983 stationaryMod81 :=
  ⟨stat81_sum_check, stat81_eigen_check⟩

/-- Pushforward projection `(ℤ/81ℤ)ˣ ↠ (ℤ/27ℤ)ˣ` summing `v` over `u ≡ r (mod 27)` fibers. -/
def project81To27 (v : List Int) : List Int :=
  unitsMod27.map (fun r =>
    ((List.range 54).foldl (fun acc i =>
      if unitsMod81.getD i 0 % 27 == r then acc + v.getD i 0 else acc) 0))

/-- Pushforward projection `(ℤ/81ℤ)ˣ ↠ (ℤ/9ℤ)ˣ` summing `v` over `u ≡ r (mod 9)` fibers. -/
def project81To9 (v : List Int) : List Int :=
  unitsMod9.map (fun r =>
    ((List.range 54).foldl (fun acc i =>
      if unitsMod81.getD i 0 % 9 == r then acc + v.getD i 0 else acc) 0))

/-- Projective Coherence (`(ℤ/81ℤ)ˣ ↠ (ℤ/27ℤ)ˣ`):
    summing `stationaryMod81` over each `{y ∈ (ℤ/81ℤ)ˣ : y ≡ r (mod 27)}` fiber
    recovers `68,719,738,881 * stationaryMod27` (`= ((2^54 - 1) / (2^18 - 1)) * π_27`). -/
theorem stationary_projective_compat_81_to_27 :
    project81To27 stationaryMod81 = scaleVecNat 68719738881 stationaryMod27 := by
  decide

/-- Projective Coherence (`(ℤ/81ℤ)ˣ ↠ (ℤ/9ℤ)ˣ`):
    summing `stationaryMod81` over each `{y ∈ (ℤ/81ℤ)ˣ : y ≡ r (mod 9)}` fiber
    recovers `285,942,833,483,841 * stationaryMod9` (`= ((2^54 - 1) / (2^6 - 1)) * π_9`). -/
theorem stationary_projective_compat_81_to_9 :
    project81To9 stationaryMod81 = scaleVecNat 285942833483841 stationaryMod9 := by
  decide

private theorem subVecInt_len_16c (xs ys : List Int) (h : xs.length = ys.length) :
    (subVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih =>
    cases ys with
    | nil => simp at h
    | cons _ ys =>
      simp only [subVecInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem sumInt_subVecInt_16c (xs ys : List Int) (h : xs.length = ys.length) :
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
      simp only [subVecInt, sumInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]
      omega

private theorem addVecInt_subVecInt_pair_16c (a b c d : List Int)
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
  | cons _ _ ih =>
    cases b with
    | nil => simp at h3
    | cons _ _ =>
      cases c with
      | nil => simp at h1
      | cons _ _ =>
        cases d with
        | nil => simp at h2
        | cons _ _ =>
          simp only [List.length_cons] at h1 h2 h3
          simp only [subVecInt, addVecInt, List.cons.injEq]
          refine ⟨?_, ih _ _ _ (by omega) (by omega) (by omega)⟩
          omega

private theorem scaleRowInt_sub_16c (c1 c2 : Int) (r : List Nat) :
    subVecInt (scaleRowInt c1 r) (scaleRowInt c2 r) = scaleRowInt (c1 - c2) r := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [scaleRowInt, subVecInt, List.cons.injEq, ih, and_true]
    rw [Int.sub_mul]

private theorem addVecInt_len_16c (xs ys : List Int) (h : xs.length = ys.length) :
    (addVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ _ ih =>
    cases ys with
    | nil => simp at h
    | cons _ _ =>
      simp only [addVecInt, List.length_cons] at h ⊢
      rw [ih _ (by omega)]

private theorem scaleRowInt_len_16c (c : Int) (r : List Nat) :
    (scaleRowInt c r).length = r.length := by
  induction r with
  | nil => rfl
  | cons _ ws ih => simp [scaleRowInt, ih]

private theorem matVecMul_len_16c (m : Nat) (W : List (List Nat)) (d : List Int)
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
      have hsc : (scaleRowInt c r).length = m := by rw [scaleRowInt_len_16c, hr]
      have hih : (matVecMul m rs cs).length = m := ih cs hrs
      rw [addVecInt_len_16c _ _ (by omega), hsc]

private theorem matVecMul_subVecInt_16c (m : Nat) (W : List (List Nat)) (p q : List Int)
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
        rw [ih as bs hpa hqb hrs, ← scaleRowInt_sub_16c]
        have h1 : (scaleRowInt a r).length = (scaleRowInt b r).length := by
          rw [scaleRowInt_len_16c, scaleRowInt_len_16c]
        have h2 : (matVecMul m rs as).length = (matVecMul m rs bs).length := by
          rw [matVecMul_len_16c m rs as hrs, matVecMul_len_16c m rs bs hrs]
        have h3 : (scaleRowInt a r).length = (matVecMul m rs as).length := by
          rw [scaleRowInt_len_16c, hr, matVecMul_len_16c m rs as hrs]
        exact addVecInt_subVecInt_pair_16c _ _ _ _ h1 h2 h3

private theorem scaleRowInt_scaleNat_16c (k : Nat) (c : Int) (r : List Nat) :
    scaleRowInt ((k : Int) * c) r = scaleVecNat k (scaleRowInt c r) := by
  induction r with
  | nil => rfl
  | cons w ws ih => simp only [scaleRowInt, scaleVecNat, ih, Int.mul_assoc]

private theorem addVecInt_scaleVecNat_16c (k : Nat) (xs ys : List Int) :
    scaleVecNat k (addVecInt xs ys) = addVecInt (scaleVecNat k xs) (scaleVecNat k ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [addVecInt, scaleVecNat, ih, Int.mul_add]

private theorem scaleVecNat_replicate_zero_16c (k m : Nat) :
    scaleVecNat k (List.replicate m 0) = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, scaleVecNat, ih]

private theorem matVecMul_scaleVecNat_16c (m k : Nat) (W : List (List Nat)) (d : List Int) :
    matVecMul m W (scaleVecNat k d) = scaleVecNat k (matVecMul m W d) := by
  induction W generalizing d with
  | nil => simp [matVecMul, scaleVecNat_replicate_zero_16c]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul, scaleVecNat, scaleVecNat_replicate_zero_16c]
    | cons c cs =>
      simp only [scaleVecNat, matVecMul]
      rw [ih cs, scaleRowInt_scaleNat_16c, addVecInt_scaleVecNat_16c]

private theorem scaleVecNat_mul_16c (a b : Nat) (xs : List Int) :
    scaleVecNat a (scaleVecNat b xs) = scaleVecNat (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [scaleVecNat, ih, Int.natCast_mul, Int.mul_assoc]

private theorem scaleVecNat_len_16c (k : Nat) (xs : List Int) :
    (scaleVecNat k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [scaleVecNat, ih]

private theorem iterMatVecMul_subVecInt_stationary_16c (m R t : Nat) (W : List (List Nat))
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
      | cons _ _ ih => simp [scaleVecNat, ih]
    rw [hs1]
  | succ t ih =>
    simp only [iterMatVecMul]
    have hm_sub : matVecMul m W (subVecInt p pi) = subVecInt (matVecMul m W p) (matVecMul m W pi) :=
      matVecMul_subVecInt_16c m W p pi (by omega) (by omega) hW
    have hp'_len : (matVecMul m W p).length = m := matVecMul_len_16c m W p hW
    have hstep_sub :
        iterMatVecMul m t W (matVecMul m W (subVecInt p pi)) =
          iterMatVecMul m t W (subVecInt (matVecMul m W p) (scaleVecNat R pi)) := by
      rw [hm_sub, hstat]
    have hstat_R : matVecMul m W (scaleVecNat R pi) = scaleVecNat R (scaleVecNat R pi) := by
      rw [matVecMul_scaleVecNat_16c, hstat]
    have hlen_R : (scaleVecNat R pi).length = m := by rw [scaleVecNat_len_16c, hpi]
    have ih' := ih (matVecMul m W p) (scaleVecNat R pi) hp'_len hlen_R hstat_R
    rw [hstep_sub, ih', scaleVecNat_mul_16c, ← Nat.pow_succ]

/-- Concrete Exponential Stationary Convergence on `(ℤ/81ℤ)ˣ`:
    every equal-mass distribution `p` converges geometrically in `ℓ¹` toward `stationaryMod81`
    at Dobrushin factor `36,028,796,347,875,330 / (2 * (2^54 - 1)) < 1`. -/
theorem mod81_converges_to_stationary (t : Nat) (p : List Int)
    (hp_len : p.length = 54) (hmass : sumInt p = 18014398509481983) :
    2 ^ t * l1NormInt (subVecInt (iterMatVecMul 54 t syracMatrixMod81 p)
        (scaleVecNat (18014398509481983 ^ t) stationaryMod81)) ≤
      36028796347875330 ^ t * l1NormInt (subVecInt p stationaryMod81) := by
  have hpi_len : stationaryMod81.length = 54 := by decide
  have hsq : syracMatrixMod81.length = 54 := by decide
  have hW_len : ∀ r ∈ syracMatrixMod81, r.length = 54 := by
    intro r hr
    unfold syracMatrixMod81 at hr
    rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    unfold rowVecMod81
    rw [List.length_map]
    decide
  have hzero : sumInt (subVecInt p stationaryMod81) = 0 := by
    rw [sumInt_subVecInt_16c p stationaryMod81 (by omega), hmass, stat81_sum_check]
    omega
  have hd_len : (subVecInt p stationaryMod81).length = 54 := by
    rw [subVecInt_len_16c p stationaryMod81 (by omega), hp_len]
  have hdecay := mod81_exponential_tv_decay t (subVecInt p stationaryMod81) hd_len hzero
  rw [iterMatVecMul_subVecInt_stationary_16c 54 18014398509481983 t syracMatrixMod81 p
      stationaryMod81 hsq hp_len hpi_len hW_len stat81_eigen_check] at hdecay
  exact hdecay

end CollatzLean
