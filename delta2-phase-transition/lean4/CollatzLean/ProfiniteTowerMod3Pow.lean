import CollatzLean.UniversalMod3PowMixing

namespace CollatzLean

/-!
# Phase 21D: Universal Profinite `(ℤ/3^kℤ)ˣ` Fiber-Projection Tower & Stationary Uniqueness (`∀ k ≥ 1`)

Completes the global `p = 3` adelic projective tower across **every** level `k ≥ 1` simultaneously:

1. **`projectMod3Pow` & `mod3PowScaleFactor`:**
   Constructs the universal pushforward projection `(ℤ/3^{k+1}ℤ)ˣ ↠ (ℤ/3^kℤ)ˣ` for arbitrary `k`,
   recovering `project81To27` cleanly at `k = 3` (`projectMod3Pow_agrees_81_to_27`), preserving
   dimensions (`projectMod3Pow_length`) and total mass (`projectMod3Pow_sumInt`).
2. **`syracForwardWeight_fiber_sum_all_mod_three_pow`:**
   Proves for EVERY `k ≥ 1` and every `x, r` (`r < 3^k`, `3 ∤ r`) that summing the level-`k+1`
   Syracuse transition weights over the three lifts `{r, r + 3^k, r + 2 * 3^k}` yields the exact
   level-`k` weight scaled by `1 + 2^φ(3^k) + 2^(2 φ(3^k))`.
3. **`projectMod3Pow_intertwines_syracMatrix` & `stationary_eigenvector_projects_down_all_mod_three_pow`:**
   Proves naturality `π_k(W_{k+1} v) = scaleFactor_k * W_k(π_k v)` for every vector `v`, and proves
   that EVERY level-`k+1` stationary left-eigenvector projects coherently to a level-`k` eigenvector.
4. **`universal_stationary_uniqueness_all_mod_three_pow`:**
   Using Phase 20D's uniform Dobrushin spectral gap `universal_mod3pow_exponential_tv_decay`, proves
   that at EVERY `3`-adic level `k ≥ 2`, two equal-mass stationary eigenvectors of `syracMatrixMod3Pow k`
   must be strictly equal (`u = v`).
-/

/-- Projective scaling factor `(2^(3 φ) - 1) / (2^φ - 1) = 1 + 2^φ + 2^(2φ)` at level `k` (`φ = 2 * 3^(k-1)`). -/
def mod3PowScaleFactor (k : Nat) : Nat :=
  let phi := 2 * 3 ^ (k - 1)
  1 + 2 ^ phi + 2 ^ (2 * phi)

/-- Universal fiber projection `(ℤ/3^{k+1}ℤ)ˣ ↠ (ℤ/3^kℤ)ˣ` summing `v` over `u ≡ r (mod 3^k)`. -/
def projectMod3Pow (k : Nat) (v : List Int) : List Int :=
  let uNext := unitsMod3Pow (k + 1)
  (unitsMod3Pow k).map (fun r =>
    (List.range uNext.length).foldl (fun acc i =>
      if uNext.getD i 0 % (3 ^ k) == r then acc + v.getD i 0 else acc) 0)

private def sumRange21d (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange21d k f + f k

private theorem sumRange21d_add (n : Nat) (f g : Nat → Nat) :
    sumRange21d n (fun i => f i + g i) = sumRange21d n f + sumRange21d n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange21d, ih]
    omega

private theorem sumRange21d_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange21d n (fun i => c * f i) = c * sumRange21d n f := by
  induction n with
  | zero => simp [sumRange21d]
  | succ n ih => simp only [sumRange21d, ih, Nat.mul_add]

private theorem sumRange21d_comm (n m : Nat) (g : Nat → Nat → Nat) :
    sumRange21d n (fun i => sumRange21d m (fun j => g i j)) =
      sumRange21d m (fun j => sumRange21d n (fun i => g i j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ihm => simp only [sumRange21d, Nat.add_zero]; exact ihm
  | succ n ihn =>
    simp only [sumRange21d, ihn]
    exact (sumRange21d_add m _ _).symm

private theorem sumRange21d_split (a b : Nat) (f : Nat → Nat) :
    sumRange21d (a + b) f = sumRange21d a f + sumRange21d b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange21d]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRange21d, sumRange21d, ih, Nat.add_assoc]

private theorem foldl_range21d (n : Nat) (f : Nat → Nat) (init : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + sumRange21d n f := by
  induction n generalizing init with
  | zero => simp [sumRange21d]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, sumRange21d]
    omega

private theorem foldl_filter_range21d (n : Nat) (p : Nat → Bool) (f : Nat → Nat) (init : Nat) :
    ((List.range n).filter p).foldl (fun acc i => acc + f i) init =
      init + sumRange21d n (fun i => if p i then f i else 0) := by
  induction n generalizing init with
  | zero => simp [sumRange21d]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.foldl_append, ih]
    simp only [List.filter_cons, List.filter_nil, sumRange21d]
    cases hp : p n
    · simp [Nat.add_zero]
    · simp [Nat.add_assoc]

private theorem sumRange21d_unique (N target : Nat) (P : Nat → Prop) [DecidablePred P] :
    sumRange21d N (fun r => if P r ∧ r = target then 1 else 0) =
      if target < N ∧ P target then 1 else 0 := by
  induction N with
  | zero => simp [sumRange21d]
  | succ N ih =>
    simp only [sumRange21d, ih]
    by_cases hlt : target < N
    · have hne : N ≠ target := by omega
      have hlt' : target < N + 1 := by omega
      simp only [hlt, hlt', hne, and_false, ↓reduceIte, Nat.add_zero]
    · by_cases heq : target = N
      · subst heq
        have hnot : ¬ target < target := by omega
        have hlt' : target < target + 1 := by omega
        by_cases hP : P target <;> simp [hnot, hlt', hP]
      · have hgt : ¬ target < N + 1 := by omega
        have hne : N ≠ target := by omega
        simp [hlt, hgt, hne]

private theorem unitsMod3Pow_length_21d (k : Nat) (hk : 1 ≤ k) :
    (unitsMod3Pow k).length = 2 * 3 ^ (k - 1) := by
  have hlen : ∀ l : List Nat, ∀ p : Nat → Bool,
      (l.filter p).length = l.foldl (fun acc x => acc + if p x then 1 else 0) 0 := by
    intro l p
    have aux2 : ∀ l : List Nat, ∀ init : Nat,
        init + (l.filter p).length = l.foldl (fun acc x => acc + if p x then 1 else 0) init := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.filter_cons, List.foldl_cons]
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih init
        · simp only [↓reduceIte, List.length_cons]
          rw [← ih (init + 1)]
          omega
    have h := aux2 l 0
    omega
  have hsum_u : ∀ q, sumRange21d (3 * q) (fun i => if decide (i % 3 ≠ 0) = true then 1 else 0) = 2 * q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have h1 : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
      have h2 : 3 * q + 2 = (3 * q + 1) + 1 := by omega
      rw [h1, sumRange21d, h2, sumRange21d, sumRange21d, ih]
      have hm0 : (3 * q) % 3 = 0 := by omega
      have hm1 : (3 * q + 1) % 3 = 1 := by omega
      have hm2 : (3 * q + 2) % 3 = 2 := by omega
      simp [hm0, hm1, hm2]
      omega
  unfold unitsMod3Pow
  rw [hlen, foldl_range21d, Nat.zero_add]
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      3 ^ k = 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := Nat.mul_comm _ 3
  rw [h3k, hsum_u]

private theorem two_pow_mod_three_ne_zero_21d : ∀ (e : Nat), 2 ^ e % 3 ≠ 0 := by
  intro e
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

private theorem two_pow_phi_mod_three_pow_21d (k : Nat) (hk : 1 ≤ k) :
    2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1 := by
  obtain ⟨u, _, hu_eq⟩ := two_order_three_pow_lift k hk
  have hmod1 : (1 + 3 ^ k * u) % 3 ^ k = 1 % 3 ^ k := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [hu_eq, hmod1]
  have hlt : 1 < 3 ^ k := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk1, Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (k - 1) := one_le_pow_pos 3 _ (by omega)
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem three_dvd_three_pow_21d (e : Nat) (he : 1 ≤ e) : 3 ∣ 3 ^ e := by
  have hsp : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  rw [hsp, Nat.pow_succ]
  exact ⟨3 ^ (e - 1), Nat.mul_comm _ 3⟩

theorem mod3PowScaleFactor_mul_rowSum (k : Nat) (hk : 1 ≤ k) :
    mod3PowScaleFactor k * (2 ^ (2 * 3 ^ (k - 1)) - 1) = 2 ^ (2 * 3 ^ k) - 1 := by
  let phi := 2 * 3 ^ (k - 1)
  have h3phi : 2 * 3 ^ k = 3 * phi := by
    have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      2 * 3 ^ k = 2 * 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 2 * (3 ^ (k - 1) * 3) := by rw [Nat.pow_succ]
      _ = 3 * (2 * 3 ^ (k - 1)) := by rw [Nat.mul_comm (3 ^ (k - 1)) 3, Nat.mul_left_comm]
  let X := 2 ^ phi
  have hX_pos : 1 ≤ X := one_le_pow_pos 2 phi (by decide)
  have hX2 : 2 ^ (2 * phi) = X * X := by
    rw [Nat.mul_comm 2 phi, Nat.pow_mul, Nat.pow_two]
  have hX3 : 2 ^ (2 * 3 ^ k) = X * (X * X) := by
    rw [h3phi, Nat.mul_comm 3 phi, Nat.pow_mul, Nat.pow_succ, Nat.pow_two, Nat.mul_comm (X * X) X]
  have hsub : (1 + X + X * X) * (X - 1) = X * (X * X) - 1 := by
    have hm1 : 1 * X + X * X + X * (X * X) = (1 + X + X * X) * X := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc X X X]
    have hm2 : 1 + X + X * X = (1 + X + X * X) * 1 := (Nat.mul_one _).symm
    rw [Nat.mul_sub, ← hm1, ← hm2]
    omega
  unfold mod3PowScaleFactor
  change (1 + X + 2 ^ (2 * phi)) * (X - 1) = 2 ^ (2 * 3 ^ k) - 1
  rw [hX2, hX3, hsub]

theorem mod3PowScaleFactor_pos (k : Nat) : 1 ≤ mod3PowScaleFactor k := by
  unfold mod3PowScaleFactor
  dsimp only
  simp only [Nat.add_assoc]
  exact Nat.le_add_right 1 _

theorem projectMod3Pow_length (k : Nat) (hk : 1 ≤ k) (v : List Int) :
    (projectMod3Pow k v).length = 2 * 3 ^ (k - 1) := by
  unfold projectMod3Pow
  rw [List.length_map, unitsMod3Pow_length_21d k hk]

private theorem unitsMod3Pow_3_eq_unitsMod27 : unitsMod3Pow 3 = unitsMod27 := by decide
private theorem unitsMod3Pow_4_eq_unitsMod81 : unitsMod3Pow 4 = unitsMod81 := by decide
private theorem unitsMod81_length_54 : unitsMod81.length = 54 := by decide

/-- Coherence with Phase 16C's `project81To27`: `projectMod3Pow 3 v = project81To27 v` on all `v`. -/
theorem projectMod3Pow_agrees_81_to_27 (v : List Int) :
    projectMod3Pow 3 v = project81To27 v := by
  dsimp only [projectMod3Pow, project81To27]
  rw [unitsMod3Pow_3_eq_unitsMod27, unitsMod3Pow_4_eq_unitsMod81, unitsMod81_length_54]

private theorem range_succ_eq_zero_map_21d (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    rw [@List.range_succ (n + 1)]
    calc
      List.range (n + 1) ++ [n + 1]
          = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ihn]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by simp
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by rw [List.map_append]; simp
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← @List.range_succ n]

private def fiberSumList : List Nat → List Int → Nat → Nat → Int
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | x :: xs, c :: cs, m, r =>
    (if x % m == r then c else 0) + fiberSumList xs cs m r

private theorem foldl_range_getD_eq_fiberSumList (u : List Nat) (v : List Int)
    (hlen : u.length = v.length) (m r : Nat) (init : Int) :
    (List.range u.length).foldl (fun acc i =>
      if u.getD i 0 % m == r then acc + v.getD i 0 else acc) init =
      init + fiberSumList u v m r := by
  induction u generalizing v init with
  | nil =>
    cases v with
    | nil => simp [fiberSumList]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons] at hlen
      have hsucc : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (· + 1) :=
        range_succ_eq_zero_map_21d xs.length
      rw [List.length_cons, hsucc, List.foldl_cons, List.getD_cons_zero, List.getD_cons_zero,
          List.foldl_map]
      simp only [List.getD_cons_succ, fiberSumList]
      have hsub := fun init' => ih cs (by omega) init'
      cases hcond : (x % m == r)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        exact hsub init
      · simp only [↓reduceIte]
        rw [hsub (init + c), Int.add_assoc]

private theorem scaleRowInt_length_21d (c : Int) (w : List Nat) :
    (scaleRowInt c w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [scaleRowInt, ih]

private theorem addVecInt_length_21d (l1 l2 : List Int) (m : Nat)
    (h1 : l1.length = m) (h2 : l2.length = m) :
    (addVecInt l1 l2).length = m := by
  induction l1 generalizing l2 m with
  | nil =>
    cases l2 with
    | nil => simp [addVecInt] at *; omega
    | cons _ _ => simp at h1 h2; omega
  | cons _ as ih =>
    cases l2 with
    | nil => simp at h1 h2; omega
    | cons _ bs =>
      cases m with
      | zero => simp at h1
      | succ m' =>
        simp only [List.length_cons] at h1 h2
        simp only [addVecInt, List.length_cons]
        rw [ih bs m' (by omega) (by omega)]

private theorem matVecMul_length_21d (m : Nat) (W : List (List Nat)) (d : List Int)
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
      exact addVecInt_length_21d _ _ m (by rw [scaleRowInt_length_21d, hr]) (ih cs hrs)

private theorem fiberSumList_addVecInt (u : List Nat) (v1 v2 : List Int)
    (h1 : u.length = v1.length) (h2 : u.length = v2.length) (m r : Nat) :
    fiberSumList u (addVecInt v1 v2) m r = fiberSumList u v1 m r + fiberSumList u v2 m r := by
  induction u generalizing v1 v2 with
  | nil =>
    cases v1 with
    | nil => cases v2 <;> simp_all [fiberSumList]
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases v1 with
    | nil => simp at h1
    | cons c1 cs1 =>
      cases v2 with
      | nil => simp at h2
      | cons c2 cs2 =>
        simp only [List.length_cons] at h1 h2
        simp only [addVecInt, fiberSumList]
        rw [ih cs1 cs2 (by omega) (by omega)]
        by_cases hc : (x % m == r) <;> simp [hc] <;> omega

private def fiberNat : List Nat → List Nat → Nat → Nat → Nat
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | y :: ys, w :: ws, m, r =>
    (if y % m == r then w else 0) + fiberNat ys ws m r

private theorem fiberSumList_scaleRowInt (u : List Nat) (c : Int) (w : List Nat) (m r : Nat) :
    fiberSumList u (scaleRowInt c w) m r = c * (fiberNat u w m r : Int) := by
  induction u generalizing w with
  | nil => simp [fiberSumList, fiberNat]
  | cons y ys ih =>
    cases w with
    | nil => simp [scaleRowInt, fiberSumList, fiberNat]
    | cons a ws =>
      simp only [scaleRowInt, fiberSumList, fiberNat, ih]
      by_cases hy : (y % m == r)
      · simp only [hy, ↓reduceIte, Int.natCast_add, Int.mul_add]
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.zero_add]

private theorem fiberNat_map (u : List Nat) (f : Nat → Nat) (m r : Nat) :
    fiberNat u (u.map f) m r = u.foldl (fun acc y => acc + if y % m == r then f y else 0) 0 := by
  have aux : ∀ (l : List Nat) (init : Nat),
      init + fiberNat l (l.map f) m r = l.foldl (fun acc y => acc + if y % m == r then f y else 0) init := by
    intro l
    induction l with
    | nil => intro init; simp [fiberNat]
    | cons y ys ih =>
      intro init
      simp only [List.map_cons, fiberNat, List.foldl_cons]
      rw [← ih (init + if y % m == r then f y else 0)]
      omega
  have h := aux u 0
  omega

/-- Exact Fiber-Sum Factorization Across All `(ℤ/3^kℤ)ˣ` (`∀ k ≥ 1`):
    summing `syracForwardWeightMod3Pow (k + 1) x y` over the three lifts of `r` in `(ℤ/3^{k+1}ℤ)ˣ`
    yields `mod3PowScaleFactor k * syracForwardWeightMod3Pow k x r`. -/
theorem syracForwardWeight_fiber_sum_all_mod_three_pow
    (k x r : Nat) (hk : 1 ≤ k) (hr_lt : r < 3 ^ k) (_hr3 : r % 3 ≠ 0) :
    (unitsMod3Pow (k + 1)).foldl
      (fun acc y => acc + if y % (3 ^ k) == r then syracForwardWeightMod3Pow (k + 1) x y else 0) 0 =
      mod3PowScaleFactor k * syracForwardWeightMod3Pow k x r := by
  let m := 3 ^ k
  let phi := 2 * 3 ^ (k - 1)
  have hm_pos : 0 < m := one_le_pow_pos 3 k (by omega)
  have hphi_pos : 0 < phi := Nat.mul_pos (by decide) (one_le_pow_pos 3 (k - 1) (by omega))
  have hm_next : 3 ^ (k + 1) = 3 * m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hphi_next : 2 * 3 ^ k = 3 * phi := by
    have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      2 * 3 ^ k = 2 * 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 2 * (3 ^ (k - 1) * 3) := by rw [Nat.pow_succ]
      _ = 3 * (2 * 3 ^ (k - 1)) := by rw [Nat.mul_comm (3 ^ (k - 1)) 3, Nat.mul_left_comm]
  have hm_ge3 : 3 ≤ m := by
    calc
      3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2phi_m : 2 ^ phi % m = 1 := two_pow_phi_mod_three_pow_21d k hk
  have h2phi3_m : 2 ^ (3 * phi) % m = 1 := by
    calc
      2 ^ (3 * phi) % m = (2 ^ phi) ^ 3 % m := by rw [Nat.mul_comm 3 phi, Nat.pow_mul]
      _ = (2 ^ phi * (2 ^ phi * 2 ^ phi)) % m := by
            rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (2 ^ phi * 2 ^ phi)]
      _ = ((2 ^ phi % m) * (((2 ^ phi % m) * (2 ^ phi % m)) % m)) % m := by
            rw [Nat.mul_mod, Nat.mul_mod (2 ^ phi) (2 ^ phi)]
      _ = (1 * ((1 * 1) % m)) % m := by rw [h2phi_m]
      _ = 1 := by simp [h1m]
  have h2phi3_3m : 2 ^ (3 * phi) % (3 * m) = 1 := by
    have h := two_pow_phi_mod_three_pow_21d (k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hm_next, hphi_next] at h
    exact h
  have hdvd_3m : 3 ∣ 3 * m := ⟨m, rfl⟩
  have hdvd_m_3m : m ∣ 3 * m := ⟨3, Nat.mul_comm 3 m⟩
  unfold unitsMod3Pow
  rw [foldl_filter_range21d, Nat.zero_add, hm_next]
  have hinner_y : ∀ y,
      (if decide (y % 3 ≠ 0) = true then
        if y % m == r then syracForwardWeightMod3Pow (k + 1) x y else 0
       else 0) =
      sumRange21d (3 * phi) (fun idx =>
        2 ^ (3 * phi - (idx + 1)) *
          if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0) := by
    intro y
    by_cases hy3 : y % 3 ≠ 0
    · by_cases hym : y % m = r
      · simp only [decide_eq_true hy3, beq_iff_eq.mpr hym, ↓reduceIte]
        unfold syracForwardWeightMod3Pow
        have hsubk : k + 1 - 1 = k := by omega
        rw [hsubk, hphi_next, hm_next, foldl_range21d, Nat.zero_add]
        have aux : ∀ M,
            sumRange21d M (fun idx =>
              if ((3 * x + 1) % (3 * m) == (y * 2 ^ (idx + 1)) % (3 * m)) = true then
                2 ^ (3 * phi - (idx + 1))
              else 0) =
            sumRange21d M (fun idx =>
              2 ^ (3 * phi - (idx + 1)) *
                if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0) := by
          intro M
          induction M with
          | zero => rfl
          | succ M ih =>
            simp only [sumRange21d, ih]
            by_cases hc : (3 * x + 1) % (3 * m) = (y * 2 ^ (M + 1)) % (3 * m)
            · simp [hc, hy3, hym]
            · simp [hc]
        exact aux (3 * phi)
      · simp only [decide_eq_true hy3, beq_false_of_ne hym, Bool.false_eq_true, ↓reduceIte]
        have aux : ∀ M,
            0 = sumRange21d M (fun idx =>
              2 ^ (3 * phi - (idx + 1)) *
                if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0) := by
          intro M
          induction M with
          | zero => rfl
          | succ M ih =>
            rw [sumRange21d, ← ih, Nat.zero_add]
            simp [hym]
        exact aux (3 * phi)
    · simp only [decide_eq_false hy3, Bool.false_eq_true, ↓reduceIte]
      have aux : ∀ M,
          0 = sumRange21d M (fun idx =>
            2 ^ (3 * phi - (idx + 1)) *
              if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0) := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          rw [sumRange21d, ← ih, Nat.zero_add]
          simp [hy3]
      exact aux (3 * phi)
  have hsum_y_rw :
      sumRange21d (3 * m) (fun y =>
        if decide (y % 3 ≠ 0) = true then
          if y % m == r then syracForwardWeightMod3Pow (k + 1) x y else 0
        else 0) =
      sumRange21d (3 * m) (fun y =>
        sumRange21d (3 * phi) (fun idx =>
          2 ^ (3 * phi - (idx + 1)) *
            if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0)) := by
    have aux : ∀ N,
        sumRange21d N (fun y =>
          if decide (y % 3 ≠ 0) = true then
            if y % m == r then syracForwardWeightMod3Pow (k + 1) x y else 0
          else 0) =
        sumRange21d N (fun y =>
          sumRange21d (3 * phi) (fun idx =>
            2 ^ (3 * phi - (idx + 1)) *
              if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0)) := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih]
        exact congrArg (_ + ·) (hinner_y N)
    exact aux (3 * m)
  rw [hsum_y_rw, sumRange21d_comm]
  have hper_idx : ∀ idx, idx < 3 * phi →
      sumRange21d (3 * m) (fun y =>
        2 ^ (3 * phi - (idx + 1)) *
          if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0) =
      2 ^ (3 * phi - (idx + 1)) *
        (if (3 * x + 1) % m = (r * 2 ^ (idx + 1)) % m then 1 else 0) := by
    intro idx hidx
    rw [sumRange21d_mul_left]
    let a := idx + 1
    let b := 3 * phi - a
    have hab : a + b = 3 * phi := by dsimp [a, b]; omega
    let y0 := ((3 * x + 1) * 2 ^ b) % (3 * m)
    have hy0_lt : y0 < 3 * m := Nat.mod_lt _ (by omega)
    have hy0_3 : y0 % 3 ≠ 0 := by
      dsimp [y0]
      rw [Nat.mod_mod_of_dvd _ hdvd_3m, Nat.mul_mod]
      have hx3 : (3 * x + 1) % 3 = 1 := by omega
      rw [hx3, Nat.one_mul, Nat.mod_mod]
      exact two_pow_mod_three_ne_zero_21d b
    have hy0_eq : (3 * x + 1) % (3 * m) = (y0 * 2 ^ a) % (3 * m) := by
      dsimp [y0]
      calc
        (3 * x + 1) % (3 * m) = ((3 * x + 1) * 1) % (3 * m) := by rw [Nat.mul_one]
        _ = ((3 * x + 1) * (2 ^ (3 * phi) % (3 * m))) % (3 * m) := by rw [h2phi3_3m]
        _ = (((3 * x + 1) % (3 * m)) * (2 ^ (3 * phi) % (3 * m))) % (3 * m) := by
              rw [Nat.mul_mod, Nat.mod_mod]
        _ = ((3 * x + 1) * 2 ^ (3 * phi)) % (3 * m) := (Nat.mul_mod _ _ _).symm
        _ = ((3 * x + 1) * (2 ^ b * 2 ^ a)) % (3 * m) := by rw [← Nat.pow_add, Nat.add_comm b a, hab]
        _ = (((3 * x + 1) * 2 ^ b) * 2 ^ a) % (3 * m) := by rw [Nat.mul_assoc]
        _ = ((((3 * x + 1) * 2 ^ b) % (3 * m)) * (2 ^ a % (3 * m))) % (3 * m) := Nat.mul_mod _ _ _
        _ = (y0 * (2 ^ a % (3 * m))) % (3 * m) := rfl
        _ = (y0 * 2 ^ a) % (3 * m) := by
              rw [show (y0 * (2 ^ a % (3 * m))) % (3 * m) = ((y0 % (3 * m)) * (2 ^ a % (3 * m))) % (3 * m) by
                    dsimp [y0]; rw [Nat.mod_mod]]
              exact (Nat.mul_mod y0 (2 ^ a) (3 * m)).symm
    have hy0_uniq : ∀ y, y < 3 * m →
        (((y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ a) % (3 * m)) ↔
          (y % m = r ∧ y = y0)) := by
      intro y hy
      constructor
      · intro ⟨⟨_, hym⟩, heq⟩
        refine ⟨hym, ?_⟩
        calc
          y = y % (3 * m) := (Nat.mod_eq_of_lt hy).symm
          _ = (y * 1) % (3 * m) := by rw [Nat.mul_one]
          _ = (y * (2 ^ (3 * phi) % (3 * m))) % (3 * m) := by rw [h2phi3_3m]
          _ = ((y % (3 * m)) * (2 ^ (3 * phi) % (3 * m))) % (3 * m) := by rw [Nat.mul_mod, Nat.mod_mod]
          _ = (y * 2 ^ (3 * phi)) % (3 * m) := (Nat.mul_mod _ _ _).symm
          _ = ((y * 2 ^ a) * 2 ^ b) % (3 * m) := by rw [← hab, Nat.pow_add, Nat.mul_assoc]
          _ = (((y * 2 ^ a) % (3 * m)) * (2 ^ b % (3 * m))) % (3 * m) := Nat.mul_mod _ _ _
          _ = (((3 * x + 1) % (3 * m)) * (2 ^ b % (3 * m))) % (3 * m) := by rw [← heq]
          _ = y0 := (Nat.mul_mod _ _ _).symm
      · intro ⟨hym, heq⟩
        subst heq
        exact ⟨⟨hy0_3, hym⟩, hy0_eq⟩
    have hcongr :
        sumRange21d (3 * m) (fun y =>
          if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ a) % (3 * m) then 1 else 0) =
        sumRange21d (3 * m) (fun y => if y % m = r ∧ y = y0 then 1 else 0) := by
      have aux : ∀ N, N ≤ 3 * m →
          sumRange21d N (fun y =>
            if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ a) % (3 * m) then 1 else 0) =
          sumRange21d N (fun y => if y % m = r ∧ y = y0 then 1 else 0) := by
        intro N hN
        induction N with
        | zero => rfl
        | succ N ih =>
          simp only [sumRange21d, ih (by omega)]
          congr 1
          have hiff := hy0_uniq N (by omega)
          by_cases hL : (N % 3 ≠ 0 ∧ N % m = r) ∧ (3 * x + 1) % (3 * m) = (N * 2 ^ a) % (3 * m)
          · have hR := hiff.mp hL
            have h1 : (if (N % 3 ≠ 0 ∧ N % m = r) ∧ (3 * x + 1) % (3 * m) = (N * 2 ^ a) % (3 * m) then 1 else 0) = 1 := by
              simp only [eq_true hL, ↓reduceIte]
            have h2 : (if N % m = r ∧ N = y0 then 1 else 0) = 1 := by
              simp only [eq_true hR, ↓reduceIte]
            rw [h1, h2]
          · have hR : ¬ (N % m = r ∧ N = y0) := fun hr => hL (hiff.mpr hr)
            have h1 : (if (N % 3 ≠ 0 ∧ N % m = r) ∧ (3 * x + 1) % (3 * m) = (N * 2 ^ a) % (3 * m) then 1 else 0) = 0 := by
              simp only [eq_false hL, ↓reduceIte]
            have h2 : (if N % m = r ∧ N = y0 then 1 else 0) = 0 := by
              simp only [eq_false hR, ↓reduceIte]
            rw [h1, h2]
      exact aux (3 * m) (Nat.le_refl _)
    rw [hcongr, sumRange21d_unique (3 * m) y0 (fun y => y % m = r)]
    have hy0_r_iff : (y0 % m = r) ↔ ((3 * x + 1) % m = (r * 2 ^ a) % m) := by
      have hy0_m : y0 % m = ((3 * x + 1) * 2 ^ b) % m := by
        dsimp [y0]
        exact Nat.mod_mod_of_dvd _ hdvd_m_3m
      constructor
      · intro hr_eq
        calc
          (3 * x + 1) % m = ((3 * x + 1) * 1) % m := by rw [Nat.mul_one]
          _ = ((3 * x + 1) * (2 ^ (3 * phi) % m)) % m := by rw [h2phi3_m]
          _ = (((3 * x + 1) % m) * (2 ^ (3 * phi) % m)) % m := by rw [Nat.mul_mod, Nat.mod_mod]
          _ = ((3 * x + 1) * 2 ^ (3 * phi)) % m := (Nat.mul_mod _ _ _).symm
          _ = (((3 * x + 1) * 2 ^ b) * 2 ^ a) % m := by rw [← hab, Nat.add_comm a b, Nat.pow_add, Nat.mul_assoc]
          _ = ((((3 * x + 1) * 2 ^ b) % m) * (2 ^ a % m)) % m := Nat.mul_mod _ _ _
          _ = ((y0 % m) * (2 ^ a % m)) % m := by rw [hy0_m]
          _ = ((r % m) * (2 ^ a % m)) % m := by rw [hr_eq, Nat.mod_eq_of_lt hr_lt]
          _ = (r * 2 ^ a) % m := (Nat.mul_mod r (2 ^ a) m).symm
      · intro hxm
        calc
          y0 % m = ((3 * x + 1) * 2 ^ b) % m := hy0_m
          _ = (((3 * x + 1) % m) * (2 ^ b % m)) % m := Nat.mul_mod _ _ _
          _ = (((r * 2 ^ a) % m) * (2 ^ b % m)) % m := by rw [hxm]
          _ = ((r * 2 ^ a) * 2 ^ b) % m := (Nat.mul_mod _ _ _).symm
          _ = (r * (2 ^ a * 2 ^ b)) % m := by rw [Nat.mul_assoc]
          _ = (r * 2 ^ (3 * phi)) % m := by rw [← Nat.pow_add, hab]
          _ = ((r % m) * (2 ^ (3 * phi) % m)) % m := Nat.mul_mod _ _ _
          _ = (r * 1) % m := by rw [Nat.mod_eq_of_lt hr_lt, h2phi3_m]
          _ = r := by rw [Nat.mul_one, Nat.mod_eq_of_lt hr_lt]
    by_cases hxr : (3 * x + 1) % m = (r * 2 ^ a) % m
    · have hy0r := hy0_r_iff.mpr hxr
      dsimp only [a] at hxr ⊢
      simp only [hy0_lt, hy0r, hxr, and_self, ↓reduceIte, Nat.mul_one]
    · have hy0nr : ¬ y0 % m = r := fun h => hxr (hy0_r_iff.mp h)
      dsimp only [a] at hxr ⊢
      simp only [hy0nr, hxr, and_false, ↓reduceIte, Nat.mul_zero]
  have hsum_idx_rw :
      sumRange21d (3 * phi) (fun idx =>
        sumRange21d (3 * m) (fun y =>
          2 ^ (3 * phi - (idx + 1)) *
            if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0)) =
      sumRange21d (3 * phi) (fun idx =>
        2 ^ (3 * phi - (idx + 1)) *
          (if (3 * x + 1) % m = (r * 2 ^ (idx + 1)) % m then 1 else 0)) := by
    have aux : ∀ N, N ≤ 3 * phi →
        sumRange21d N (fun idx =>
          sumRange21d (3 * m) (fun y =>
            2 ^ (3 * phi - (idx + 1)) *
              if (y % 3 ≠ 0 ∧ y % m = r) ∧ (3 * x + 1) % (3 * m) = (y * 2 ^ (idx + 1)) % (3 * m) then 1 else 0)) =
        sumRange21d N (fun idx =>
          2 ^ (3 * phi - (idx + 1)) *
            (if (3 * x + 1) % m = (r * 2 ^ (idx + 1)) % m then 1 else 0)) := by
      intro N hN
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih (by omega), hper_idx N (by omega)]
    exact aux (3 * phi) (Nat.le_refl _)
  rw [hsum_idx_rw]
  have h3phi_split : 3 * phi = (phi + phi) + phi := by omega
  rw [h3phi_split, sumRange21d_split (phi + phi) phi, sumRange21d_split phi phi]
  have hblk1 :
      sumRange21d phi (fun j =>
        2 ^ (phi + phi + phi - (phi + j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (phi + j + 1)) % m then 1 else 0) =
      sumRange21d phi (fun j =>
        2 ^ phi * (2 ^ (phi - (j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0)) := by
    have aux : ∀ N, N ≤ phi →
        sumRange21d N (fun j =>
          2 ^ (phi + phi + phi - (phi + j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (phi + j + 1)) % m then 1 else 0) =
        sumRange21d N (fun j =>
          2 ^ phi * (2 ^ (phi - (j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0)) := by
      intro N hN
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih (by omega)]
        congr 1
        have hexp : phi + phi + phi - (phi + N + 1) = phi + (phi - (N + 1)) := by omega
        have hpow_m : (r * 2 ^ (phi + N + 1)) % m = (r * 2 ^ (N + 1)) % m := by
          calc
            (r * 2 ^ (phi + N + 1)) % m
                = (r * (2 ^ phi * 2 ^ (N + 1))) % m := by
                    rw [Nat.add_assoc phi N 1, Nat.pow_add]
            _ = (2 ^ phi * (r * 2 ^ (N + 1))) % m := by rw [Nat.mul_left_comm]
            _ = ((2 ^ phi % m) * ((r * 2 ^ (N + 1)) % m)) % m := Nat.mul_mod _ _ _
            _ = (r * 2 ^ (N + 1)) % m := by rw [h2phi_m, Nat.one_mul, Nat.mod_mod]
        rw [hexp, Nat.pow_add, hpow_m, Nat.mul_assoc]
    exact aux phi (Nat.le_refl _)
  have hblk2 :
      sumRange21d phi (fun j =>
        2 ^ (phi + phi + phi - (phi + phi + j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (phi + phi + j + 1)) % m then 1 else 0) =
      sumRange21d phi (fun j =>
        2 ^ (phi - (j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) := by
    have aux : ∀ N, N ≤ phi →
        sumRange21d N (fun j =>
          2 ^ (phi + phi + phi - (phi + phi + j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (phi + phi + j + 1)) % m then 1 else 0) =
        sumRange21d N (fun j =>
          2 ^ (phi - (j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) := by
      intro N hN
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih (by omega)]
        congr 1
        have hexp : phi + phi + phi - (phi + phi + N + 1) = phi - (N + 1) := by omega
        have hpow_m : (r * 2 ^ (phi + phi + N + 1)) % m = (r * 2 ^ (N + 1)) % m := by
          calc
            (r * 2 ^ (phi + phi + N + 1)) % m
                = (r * (2 ^ phi * (2 ^ phi * 2 ^ (N + 1)))) % m := by
                    rw [Nat.add_assoc (phi + phi) N 1, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
            _ = (2 ^ phi * (2 ^ phi * (r * 2 ^ (N + 1)))) % m := by
                    rw [Nat.mul_left_comm r (2 ^ phi), Nat.mul_left_comm r (2 ^ phi)]
            _ = ((2 ^ phi % m) * (((2 ^ phi % m) * ((r * 2 ^ (N + 1)) % m)) % m)) % m := by
                    rw [Nat.mul_mod (2 ^ phi) (2 ^ phi * (r * 2 ^ (N + 1))), Nat.mul_mod (2 ^ phi)]
            _ = (r * 2 ^ (N + 1)) % m := by rw [h2phi_m, Nat.one_mul, Nat.mod_mod, Nat.one_mul, Nat.mod_mod]
        rw [hexp, hpow_m]
    exact aux phi (Nat.le_refl _)
  have hblk0 :
      sumRange21d phi (fun j =>
        2 ^ (phi + phi + phi - (j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) =
      sumRange21d phi (fun j =>
        2 ^ (2 * phi) * (2 ^ (phi - (j + 1)) *
          if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0)) := by
    have aux : ∀ N, N ≤ phi →
        sumRange21d N (fun j =>
          2 ^ (phi + phi + phi - (j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) =
        sumRange21d N (fun j =>
          2 ^ (2 * phi) * (2 ^ (phi - (j + 1)) *
            if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0)) := by
      intro N hN
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih (by omega)]
        congr 1
        have hexp : phi + phi + phi - (N + 1) = 2 * phi + (phi - (N + 1)) := by omega
        rw [hexp, Nat.pow_add, Nat.mul_assoc]
    exact aux phi (Nat.le_refl _)
  rw [hblk0, hblk1, hblk2, sumRange21d_mul_left, sumRange21d_mul_left]
  have hsyr :
      sumRange21d phi (fun j =>
        2 ^ (phi - (j + 1)) * if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) =
      syracForwardWeightMod3Pow k x r := by
    unfold syracForwardWeightMod3Pow
    rw [foldl_range21d, Nat.zero_add]
    have aux : ∀ N,
        sumRange21d N (fun j =>
          2 ^ (phi - (j + 1)) * if (3 * x + 1) % m = (r * 2 ^ (j + 1)) % m then 1 else 0) =
        sumRange21d N (fun idx =>
          if ((3 * x + 1) % m == (r * 2 ^ (idx + 1)) % m) = true then 2 ^ (phi - (idx + 1)) else 0) := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [sumRange21d, ih]
        by_cases hc : (3 * x + 1) % m = (r * 2 ^ (N + 1)) % m <;> simp [hc]
    exact aux phi
  rw [hsyr]
  unfold mod3PowScaleFactor
  change (2 ^ (2 * phi) * syracForwardWeightMod3Pow k x r +
      2 ^ phi * syracForwardWeightMod3Pow k x r) +
      syracForwardWeightMod3Pow k x r =
    (1 + 2 ^ phi + 2 ^ (2 * phi)) * syracForwardWeightMod3Pow k x r
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

private theorem syracForwardWeight_mod_periodic_21d (k x r : Nat) :
    syracForwardWeightMod3Pow k x r = syracForwardWeightMod3Pow k (x % 3 ^ k) r := by
  unfold syracForwardWeightMod3Pow
  dsimp only
  have hmod : (3 * x + 1) % 3 ^ k = (3 * (x % 3 ^ k) + 1) % 3 ^ k := by
    calc
      (3 * x + 1) % 3 ^ k = ((3 * x) % 3 ^ k + 1 % 3 ^ k) % 3 ^ k := Nat.add_mod _ _ _
      _ = (((3 % 3 ^ k) * (x % 3 ^ k) % 3 ^ k) + 1 % 3 ^ k) % 3 ^ k := by rw [Nat.mul_mod]
      _ = (((3 % 3 ^ k) * ((x % 3 ^ k) % 3 ^ k) % 3 ^ k) + 1 % 3 ^ k) % 3 ^ k := by rw [Nat.mod_mod]
      _ = ((3 * (x % 3 ^ k)) % 3 ^ k + 1 % 3 ^ k) % 3 ^ k := by rw [← Nat.mul_mod]
      _ = (3 * (x % 3 ^ k) + 1) % 3 ^ k := (Nat.add_mod _ _ _).symm
  simp only [hmod]

private def zipDotInt (xs : List Nat) (vs : List Int) (F : Nat → Int) : Int :=
  match xs, vs with
  | [], _ => 0
  | _, [] => 0
  | x :: xs', v :: vs' => v * F x + zipDotInt xs' vs' F

private theorem zipDotInt_addVecInt (ys : List Nat) (v1 v2 : List Int) (F : Nat → Int)
    (h1 : v1.length = ys.length) (h2 : v2.length = ys.length) :
    zipDotInt ys (addVecInt v1 v2) F = zipDotInt ys v1 F + zipDotInt ys v2 F := by
  induction ys generalizing v1 v2 with
  | nil =>
    cases v1 with
    | nil => cases v2 <;> simp_all [zipDotInt]
    | cons _ _ => simp at h1
  | cons y ys ih =>
    cases v1 with
    | nil => simp at h1
    | cons c1 cs1 =>
      cases v2 with
      | nil => simp at h2
      | cons c2 cs2 =>
        simp only [List.length_cons] at h1 h2
        simp only [addVecInt, zipDotInt, Int.add_mul]
        rw [ih cs1 cs2 (by omega) (by omega)]
        omega

private theorem zipDotInt_indicator_zero (ys : List Nat) (F : Nat → Int) (t : Nat) (v : Int)
    (hnot : t ∉ ys) :
    zipDotInt ys (ys.map (fun z => if t == z then v else 0)) F = 0 := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    have hne : t ≠ z := fun heq => hnot (by simp [heq])
    have hnot_zs : t ∉ zs := fun hz => hnot (by simp [hz])
    simp only [List.map_cons, zipDotInt, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        Int.zero_mul, Int.zero_add]
    exact ih hnot_zs

private theorem zipDotInt_indicator (ys : List Nat) (F : Nat → Int) (t : Nat) (v : Int)
    (ht : t ∈ ys) (hnodup : ys.Nodup) :
    zipDotInt ys (ys.map (fun y => if t == y then v else 0)) F = v * F t := by
  induction ys with
  | nil => cases ht
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨hy_not, hys_nd⟩ := hnodup
    simp only [List.map_cons, zipDotInt]
    rcases List.mem_cons.mp ht with rfl | ht'
    · simp only [beq_self_eq_true, ↓reduceIte, zipDotInt_indicator_zero ys F t v hy_not, Int.add_zero]
    · have hne : t ≠ y := fun heq => hy_not (by simp [← heq, ht'])
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
      exact ih ht' hys_nd

private theorem zipDotInt_partition (xs ys : List Nat) (vs : List Int) (m : Nat) (F : Nat → Int)
    (hlen : vs.length = xs.length)
    (hmem : ∀ x ∈ xs, (x % m) ∈ ys)
    (hnodup : ys.Nodup) :
    zipDotInt xs vs (fun x => F (x % m)) =
      zipDotInt ys (ys.map (fiberSumList xs vs m)) F := by
  induction xs generalizing vs with
  | nil =>
    cases vs with
    | nil =>
      clear hlen hmem hnodup
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, fiberSumList, zipDotInt, Int.zero_mul, Int.zero_add]
        exact ihy
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons] at hlen
      have hx_mem : (x % m) ∈ ys := hmem x (by simp)
      have hxs_mem : ∀ z ∈ xs, (z % m) ∈ ys := fun z hz => hmem z (by simp [hz])
      have hmap_eq :
          ys.map (fiberSumList (x :: xs) (v :: vs') m) =
            addVecInt (ys.map (fun y => if x % m == y then v else 0))
                      (ys.map (fiberSumList xs vs' m)) := by
        clear hlen hmem hx_mem hxs_mem ih hnodup
        induction ys with
        | nil => rfl
        | cons y ys' ihy =>
          rw [List.map_cons, List.map_cons, List.map_cons, addVecInt, ihy]
          rfl
      rw [hmap_eq, zipDotInt_addVecInt ys _ _ F (List.length_map _) (List.length_map _),
          zipDotInt_indicator ys F (x % m) v hx_mem hnodup,
          ← ih vs' (by omega) hxs_mem]
      rfl

private theorem unitsMod3Pow_mem_iff (k y : Nat) :
    y ∈ unitsMod3Pow k ↔ y < 3 ^ k ∧ y % 3 ≠ 0 := by
  unfold unitsMod3Pow
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]

private theorem unitsMod3Pow_nodup (k : Nat) : (unitsMod3Pow k).Nodup := by
  unfold unitsMod3Pow
  exact (@List.nodup_range (3 ^ k)).sublist List.filter_sublist

private theorem list_eq_of_getD (a b : List Int) (hlen : a.length = b.length)
    (hget : ∀ j, j < a.length → a.getD j 0 = b.getD j 0) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have h0 : x = y := hget 0 (by simp)
      have hrest := ih ys (by omega) (fun j hj => hget (j + 1) (by simp; omega))
      rw [h0, hrest]

private theorem fiberSumList_matVecMul (k r : Nat) (hk : 1 ≤ k) (hr_lt : r < 3 ^ k) (hr3 : r % 3 ≠ 0) :
    ∀ (xs : List Nat) (vs : List Int),
      xs.length = vs.length →
      fiberSumList (unitsMod3Pow (k + 1))
        (matVecMul (unitsMod3Pow (k + 1)).length (xs.map (rowMod3Pow (k + 1))) vs) (3 ^ k) r =
      zipDotInt xs vs (fun x =>
        ((mod3PowScaleFactor k * syracForwardWeightMod3Pow k x r : Nat) : Int)) := by
  intro xs
  induction xs with
  | nil =>
    intro vs _
    simp only [List.map_nil, matVecMul, zipDotInt]
    have hrep : ∀ (u : List Nat) (n : Nat),
        u.length = n → fiberSumList u (List.replicate n (0 : Int)) (3 ^ k) r = 0 := by
      intro u
      induction u with
      | nil => intro n _; cases n <;> simp [fiberSumList]
      | cons y ys ihy =>
        intro n hn
        cases n with
        | zero => simp at hn
        | succ n' =>
          simp only [List.length_cons] at hn
          simp only [List.replicate_succ, fiberSumList, ihy n' (by omega), Int.add_zero]
          split <;> rfl
    exact hrep (unitsMod3Pow (k + 1)) (unitsMod3Pow (k + 1)).length rfl
  | cons x xs ih =>
    intro vs hlen
    cases vs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, matVecMul, zipDotInt]
      have hlen_row : (rowMod3Pow (k + 1) x).length = (unitsMod3Pow (k + 1)).length := by
        unfold rowMod3Pow
        exact List.length_map _
      have hlen_sc : (scaleRowInt c (rowMod3Pow (k + 1) x)).length = (unitsMod3Pow (k + 1)).length := by
        rw [scaleRowInt_length_21d, hlen_row]
      have hmat_len : (matVecMul (unitsMod3Pow (k + 1)).length (xs.map (rowMod3Pow (k + 1))) cs).length =
          (unitsMod3Pow (k + 1)).length :=
        matVecMul_length_21d (unitsMod3Pow (k + 1)).length _ cs (fun r hr => by
          rw [List.mem_map] at hr; obtain ⟨y, _, rfl⟩ := hr; unfold rowMod3Pow; exact List.length_map _)
      rw [fiberSumList_addVecInt _ _ _ hlen_sc.symm hmat_len.symm,
          fiberSumList_scaleRowInt, ih cs (by omega)]
      unfold rowMod3Pow
      rw [fiberNat_map]
      have hfib := syracForwardWeight_fiber_sum_all_mod_three_pow k x r hk hr_lt hr3
      rw [hfib]

private theorem zipDotInt_scale_right (xs : List Nat) (vs : List Int) (s : Nat) (F : Nat → Nat) :
    zipDotInt xs vs (fun x => ((s * F x : Nat) : Int)) =
      (s : Int) * zipDotInt xs vs (fun x => (F x : Int)) := by
  induction xs generalizing vs with
  | nil => simp [zipDotInt]
  | cons x xs ih =>
    cases vs with
    | nil => simp [zipDotInt]
    | cons v vs =>
      unfold zipDotInt
      rw [ih vs, Int.mul_add, Int.natCast_mul, Int.mul_left_comm v (s : Int) (F x : Int)]

private theorem getD_scaleVecNat (k : Nat) (xs : List Int) (j : Nat) (hj : j < xs.length) :
    (scaleVecNat k xs).getD j 0 = (k : Int) * xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [scaleVecNat]
    | succ j =>
      simp only [scaleVecNat, List.getD_cons_succ]
      exact ih j (by simp at hj; omega)

private theorem getD_matVecMul_row (m : Nat) (xs : List Nat) (vs : List Int)
    (hlen : xs.length = vs.length) (f : Nat → List Nat) (hf : ∀ x, (f x).length = m)
    (j : Nat) (hj : j < m) :
    (matVecMul m (xs.map f) vs).getD j 0 =
      zipDotInt xs vs (fun x => ((f x).getD j 0 : Int)) := by
  induction xs generalizing vs with
  | nil =>
    simp only [List.map_nil, matVecMul, zipDotInt]
    have hrep : ∀ n i, i < n → (List.replicate n (0 : Int)).getD i 0 = 0 := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ihn =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i => simp only [List.replicate_succ, List.getD_cons_succ]; exact ihn i (by omega)
    exact hrep m j hj
  | cons x xs ih =>
    cases vs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, matVecMul, zipDotInt]
      have hsc_len : (scaleRowInt c (f x)).length = m := by
        rw [scaleRowInt_length_21d, hf x]
      have hmat_len : (matVecMul m (xs.map f) cs).length = m :=
        matVecMul_length_21d m _ cs (fun r hr => by
          rw [List.mem_map] at hr; obtain ⟨z, _, rfl⟩ := hr; exact hf z)
      have hget_add : ∀ (l1 l2 : List Int) (i : Nat),
          i < l1.length → i < l2.length →
          (addVecInt l1 l2).getD i 0 = l1.getD i 0 + l2.getD i 0 := by
        intro l1
        induction l1 with
        | nil => intro l2 i hi _; simp at hi
        | cons a as iha =>
          intro l2 i hi1 hi2
          cases l2 with
          | nil => simp at hi2
          | cons b bs =>
            cases i with
            | zero => rfl
            | succ i =>
              simp only [addVecInt, List.getD_cons_succ]
              exact iha bs i (by simp at hi1; omega) (by simp at hi2; omega)
      have hget_sc : ∀ (c0 : Int) (l : List Nat) (i : Nat),
          i < l.length → (scaleRowInt c0 l).getD i 0 = c0 * (l.getD i 0 : Int) := by
        intro c0 l
        induction l with
        | nil => intro i hi; simp at hi
        | cons w ws ihw =>
          intro i hi
          cases i with
          | zero => rfl
          | succ i =>
            simp only [scaleRowInt, List.getD_cons_succ]
            exact ihw i (by simp at hi; omega)
      rw [hget_add _ _ j (by omega) (by omega), hget_sc c (f x) j (by rw [hf x]; exact hj),
          ih cs (by omega)]

private theorem getD_rowMod3Pow (k x j : Nat) (hj : j < (unitsMod3Pow k).length) :
    (rowMod3Pow k x).getD j 0 =
      syracForwardWeightMod3Pow k x ((unitsMod3Pow k).getD j 0) := by
  unfold rowMod3Pow
  have aux : ∀ (l : List Nat) (i : Nat) (f : Nat → Nat),
      i < l.length → (l.map f).getD i 0 = f (l.getD i 0) := by
    intro l
    induction l with
    | nil => intro i _ hi; simp at hi
    | cons a as ih =>
      intro i f hi
      cases i with
      | zero => rfl
      | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i f (by simp at hi; omega)
  exact aux (unitsMod3Pow k) j _ hj

private theorem foldl_range_sumInt_proj (uNext u : List Nat) (v : List Int)
    (hlen : uNext.length = v.length) (m : Nat) (hmem : ∀ x ∈ uNext, x % m ∈ u) (hnd : u.Nodup) :
    sumInt (u.map (fun r =>
      (List.range uNext.length).foldl (fun acc i =>
        if uNext.getD i 0 % m == r then acc + v.getD i 0 else acc) 0)) = sumInt v := by
  have h1 :
      u.map (fun r =>
        (List.range uNext.length).foldl (fun acc i =>
          if uNext.getD i 0 % m == r then acc + v.getD i 0 else acc) 0) =
      u.map (fiberSumList uNext v m) := by
    congr 1
    funext r
    rw [foldl_range_getD_eq_fiberSumList uNext v hlen m r 0, Int.zero_add]
  rw [h1]
  have hdot1 :
      sumInt (u.map (fiberSumList uNext v m)) =
        zipDotInt u (u.map (fiberSumList uNext v m)) (fun _ => (1 : Int)) := by
    clear hlen hmem hnd h1
    induction u with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, sumInt, zipDotInt, Int.mul_one, ih]
  have hdot2 : zipDotInt uNext v (fun _ => (1 : Int)) = sumInt v := by
    clear hmem hnd h1 hdot1
    induction uNext generalizing v with
    | nil => cases v <;> simp_all [zipDotInt, sumInt]
    | cons x xs ih =>
      cases v with
      | nil => simp at hlen
      | cons c cs =>
        simp only [List.length_cons] at hlen
        simp only [zipDotInt, sumInt, Int.mul_one]
        rw [ih cs (by omega)]
  rw [hdot1, ← zipDotInt_partition uNext u v m (fun _ => (1 : Int)) hlen.symm hmem hnd, hdot2]

/-- Mass Preservation Under `projectMod3Pow` (`∀ k ≥ 1`):
    projecting any level-`k+1` vector `v` of length `2 * 3^k` preserves total signed mass
    `sumInt (projectMod3Pow k v) = sumInt v`. -/
theorem projectMod3Pow_sumInt (k : Nat) (hk : 1 ≤ k) (v : List Int) (hv : v.length = 2 * 3 ^ k) :
    sumInt (projectMod3Pow k v) = sumInt v := by
  have hlen_next : (unitsMod3Pow (k + 1)).length = 2 * 3 ^ k := by
    have h := unitsMod3Pow_length_21d (k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h
    exact h
  have hmem : ∀ x ∈ unitsMod3Pow (k + 1), (x % 3 ^ k) ∈ unitsMod3Pow k := by
    intro x hx
    rw [unitsMod3Pow_mem_iff] at hx ⊢
    have hm_pos : 0 < 3 ^ k := one_le_pow_pos 3 k (by omega)
    refine ⟨Nat.mod_lt x hm_pos, ?_⟩
    have hdvd : 3 ∣ 3 ^ k := three_dvd_three_pow_21d k hk
    rw [Nat.mod_mod_of_dvd x hdvd]
    exact hx.2
  exact foldl_range_sumInt_proj (unitsMod3Pow (k + 1)) (unitsMod3Pow k) v (by omega) (3 ^ k)
    hmem (unitsMod3Pow_nodup k)

/-- Universal Tower Intertwining Theorem (`∀ k ≥ 1`):
    for EVERY `3`-adic level `k ≥ 1` and EVERY distribution `v` on `(ℤ/3^{k+1}ℤ)ˣ`,
    `projectMod3Pow k (matVecMul (2 * 3^k) (syracMatrixMod3Pow (k+1)) v) =`
    `scaleVecNat (mod3PowScaleFactor k) (matVecMul (2 * 3^(k-1)) (syracMatrixMod3Pow k) (projectMod3Pow k v))`. -/
theorem projectMod3Pow_intertwines_syracMatrix (k : Nat) (hk : 1 ≤ k) (v : List Int)
    (hv : v.length = 2 * 3 ^ k) :
    projectMod3Pow k (matVecMul (2 * 3 ^ k) (syracMatrixMod3Pow (k + 1)) v) =
      scaleVecNat (mod3PowScaleFactor k)
        (matVecMul (2 * 3 ^ (k - 1)) (syracMatrixMod3Pow k) (projectMod3Pow k v)) := by
  let m_k := 2 * 3 ^ (k - 1)
  let m_next := 2 * 3 ^ k
  have hlen_uNext : (unitsMod3Pow (k + 1)).length = m_next := by
    have h := unitsMod3Pow_length_21d (k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h
    exact h
  have hlen_uk : (unitsMod3Pow k).length = m_k := unitsMod3Pow_length_21d k hk
  have hW_len : ∀ L row, row ∈ syracMatrixMod3Pow L → 1 ≤ L → row.length = 2 * 3 ^ (L - 1) := by
    intro L row hrow hL
    unfold syracMatrixMod3Pow at hrow
    rw [List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    unfold rowMod3Pow
    rw [List.length_map, unitsMod3Pow_length_21d L hL]
  have hmat_len : ∀ L n d, 1 ≤ L → n = 2 * 3 ^ (L - 1) →
      (matVecMul n (syracMatrixMod3Pow L) d).length = n := by
    intro L n d hL hn
    exact matVecMul_length_21d n (syracMatrixMod3Pow L) d (fun r hr => by
      rw [hn]; exact hW_len L r hr hL)
  have hlen_lhs : (projectMod3Pow k (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v)).length = m_k :=
    projectMod3Pow_length k hk _
  have hlen_rhs_mat : (matVecMul m_k (syracMatrixMod3Pow k) (projectMod3Pow k v)).length = m_k :=
    hmat_len k m_k (projectMod3Pow k v) hk rfl
  have hlen_rhs :
      (scaleVecNat (mod3PowScaleFactor k) (matVecMul m_k (syracMatrixMod3Pow k) (projectMod3Pow k v))).length = m_k := by
    have aux : ∀ s (l : List Int), (scaleVecNat s l).length = l.length := by
      intro s l; induction l with | nil => rfl | cons _ _ ih => simp [scaleVecNat, ih]
    rw [aux, hlen_rhs_mat]
  apply list_eq_of_getD _ _ (by rw [hlen_lhs, hlen_rhs])
  intro j hj
  rw [hlen_lhs] at hj
  let r := (unitsMod3Pow k).getD j 0
  have hr_mem : r ∈ unitsMod3Pow k := by
    have aux : ∀ (l : List Nat) (i : Nat), i < l.length → l.getD i 0 ∈ l := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons a as iha =>
        intro i hi
        cases i with
        | zero => simp
        | succ i => exact List.mem_cons_of_mem _ (iha i (by simp at hi; omega))
    exact aux (unitsMod3Pow k) j (by omega)
  obtain ⟨hr_lt, hr3⟩ := (unitsMod3Pow_mem_iff k r).mp hr_mem
  have hget_map : ∀ (l : List Nat) (f : Nat → Int) (i : Nat),
      i < l.length → (l.map f).getD i 0 = f (l.getD i 0) := by
    intro l f
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as iha =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact iha i (by simp at hi; omega)
  have hLHS_1 :
      (projectMod3Pow k (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v)).getD j 0 =
        fiberSumList (unitsMod3Pow (k + 1)) (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v) (3 ^ k) r := by
    unfold projectMod3Pow
    rw [hget_map (unitsMod3Pow k) _ j (by omega)]
    have hm_lhs : (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v).length = m_next :=
      hmat_len (k + 1) m_next v (by omega) (by simp [m_next])
    rw [foldl_range_getD_eq_fiberSumList (unitsMod3Pow (k + 1)) _ (by rw [hlen_uNext, hm_lhs]) (3 ^ k) r 0,
        Int.zero_add]
  have hLHS_2 :
      fiberSumList (unitsMod3Pow (k + 1)) (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v) (3 ^ k) r =
        (mod3PowScaleFactor k : Int) *
          zipDotInt (unitsMod3Pow (k + 1)) v (fun x => (syracForwardWeightMod3Pow k x r : Int)) := by
    have hfb := fiberSumList_matVecMul k r hk hr_lt hr3 (unitsMod3Pow (k + 1)) v (by rw [hlen_uNext, hv])
    change fiberSumList (unitsMod3Pow (k + 1))
        (matVecMul m_next (syracMatrixMod3Pow (k + 1)) v) (3 ^ k) r =
      (mod3PowScaleFactor k : Int) *
        zipDotInt (unitsMod3Pow (k + 1)) v (fun x => (syracForwardWeightMod3Pow k x r : Int))
    rw [show m_next = (unitsMod3Pow (k + 1)).length from hlen_uNext.symm]
    unfold syracMatrixMod3Pow
    rw [hfb, zipDotInt_scale_right]
  have hmem_u : ∀ x ∈ unitsMod3Pow (k + 1), (x % 3 ^ k) ∈ unitsMod3Pow k := by
    intro x hx
    rw [unitsMod3Pow_mem_iff] at hx ⊢
    have hm_pos : 0 < 3 ^ k := one_le_pow_pos 3 k (by omega)
    refine ⟨Nat.mod_lt x hm_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd x (three_dvd_three_pow_21d k hk)]
    exact hx.2
  have hLHS_3 :
      zipDotInt (unitsMod3Pow (k + 1)) v (fun x => (syracForwardWeightMod3Pow k x r : Int)) =
        zipDotInt (unitsMod3Pow k) ((unitsMod3Pow k).map (fiberSumList (unitsMod3Pow (k + 1)) v (3 ^ k)))
          (fun x0 => (syracForwardWeightMod3Pow k x0 r : Int)) := by
    have hcongr_F :
        zipDotInt (unitsMod3Pow (k + 1)) v (fun x => (syracForwardWeightMod3Pow k x r : Int)) =
          zipDotInt (unitsMod3Pow (k + 1)) v (fun x => (syracForwardWeightMod3Pow k (x % 3 ^ k) r : Int)) := by
      clear hlen_lhs hlen_rhs hlen_rhs_mat hLHS_1 hLHS_2 hmem_u
      have aux : ∀ xs vs,
          zipDotInt xs vs (fun x => (syracForwardWeightMod3Pow k x r : Int)) =
            zipDotInt xs vs (fun x => (syracForwardWeightMod3Pow k (x % 3 ^ k) r : Int)) := by
        intro xs
        induction xs with
        | nil => intro vs; simp [zipDotInt]
        | cons a as iha =>
          intro vs
          cases vs with
          | nil => simp [zipDotInt]
          | cons b bs =>
            simp only [zipDotInt, iha bs]
            rw [← syracForwardWeight_mod_periodic_21d k a r]
      exact aux (unitsMod3Pow (k + 1)) v
    rw [hcongr_F]
    exact zipDotInt_partition (unitsMod3Pow (k + 1)) (unitsMod3Pow k) v (3 ^ k)
      (fun x0 => (syracForwardWeightMod3Pow k x0 r : Int)) (by rw [hv, hlen_uNext]) hmem_u
      (unitsMod3Pow_nodup k)
  have hproj_eq :
      (unitsMod3Pow k).map (fiberSumList (unitsMod3Pow (k + 1)) v (3 ^ k)) = projectMod3Pow k v := by
    unfold projectMod3Pow
    congr 1
    funext x0
    rw [foldl_range_getD_eq_fiberSumList (unitsMod3Pow (k + 1)) v (by rw [hlen_uNext, hv]) (3 ^ k) x0 0,
        Int.zero_add]
  have hRHS_1 :
      (scaleVecNat (mod3PowScaleFactor k) (matVecMul m_k (syracMatrixMod3Pow k) (projectMod3Pow k v))).getD j 0 =
        (mod3PowScaleFactor k : Int) *
          zipDotInt (unitsMod3Pow k) (projectMod3Pow k v) (fun x0 => ((rowMod3Pow k x0).getD j 0 : Int)) := by
    rw [getD_scaleVecNat _ _ j (by rw [hlen_rhs_mat]; exact hj)]
    congr 1
    unfold syracMatrixMod3Pow
    exact getD_matVecMul_row m_k (unitsMod3Pow k) (projectMod3Pow k v)
      (by rw [hlen_uk, projectMod3Pow_length k hk]) (rowMod3Pow k)
      (fun x0 => by unfold rowMod3Pow; rw [List.length_map, hlen_uk]) j hj
  have hRHS_2 :
      zipDotInt (unitsMod3Pow k) (projectMod3Pow k v) (fun x0 => ((rowMod3Pow k x0).getD j 0 : Int)) =
        zipDotInt (unitsMod3Pow k) (projectMod3Pow k v) (fun x0 => (syracForwardWeightMod3Pow k x0 r : Int)) := by
    clear hLHS_1 hLHS_2 hLHS_3 hRHS_1 hproj_eq
    have aux : ∀ xs ds,
        zipDotInt xs ds (fun x0 => ((rowMod3Pow k x0).getD j 0 : Int)) =
          zipDotInt xs ds (fun x0 => (syracForwardWeightMod3Pow k x0 r : Int)) := by
      intro xs
      induction xs with
      | nil => intro ds; simp [zipDotInt]
      | cons x0 xs' ihx =>
        intro ds
        cases ds with
        | nil => simp [zipDotInt]
        | cons d ds' =>
          simp only [zipDotInt, ihx ds']
          rw [getD_rowMod3Pow k x0 j (by rw [hlen_uk]; exact hj)]
    exact aux (unitsMod3Pow k) (projectMod3Pow k v)
  rw [hLHS_1, hLHS_2, hLHS_3, hproj_eq, hRHS_1, hRHS_2]

private theorem scaleVecNat_mul_21d (a b : Nat) (xs : List Int) :
    scaleVecNat a (scaleVecNat b xs) = scaleVecNat (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [scaleVecNat, ih, Int.natCast_mul, Int.mul_assoc]

private theorem scaleVecNat_inj_21d (c : Nat) (hc : 1 ≤ c) :
    ∀ (a b : List Int), scaleVecNat c a = scaleVecNat c b → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [scaleVecNat]
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [scaleVecNat] at h
    | cons y ys =>
      simp only [scaleVecNat, List.cons.injEq] at h
      have hc0 : (c : Int) ≠ 0 := by omega
      have hxy : x = y := Int.eq_of_mul_eq_mul_left hc0 h.1
      have hxys := ih ys h.2
      rw [hxy, hxys]

/-- Universal Projective Stationary Coherence (`∀ k ≥ 1`):
    every stationary left-eigenvector `v` at level `k + 1` projects under `projectMod3Pow k` to an
    exact stationary left-eigenvector of `syracMatrixMod3Pow k`. -/
theorem stationary_eigenvector_projects_down_all_mod_three_pow
    (k : Nat) (hk : 1 ≤ k) (v : List Int)
    (hv_len : v.length = 2 * 3 ^ k)
    (hstat : matVecMul (2 * 3 ^ k) (syracMatrixMod3Pow (k + 1)) v =
      scaleVecNat (2 ^ (2 * 3 ^ k) - 1) v) :
    matVecMul (2 * 3 ^ (k - 1)) (syracMatrixMod3Pow k) (projectMod3Pow k v) =
      scaleVecNat (2 ^ (2 * 3 ^ (k - 1)) - 1) (projectMod3Pow k v) := by
  have hinter := projectMod3Pow_intertwines_syracMatrix k hk v hv_len
  have hproj_sc : ∀ s (l : List Int),
      projectMod3Pow k (scaleVecNat s l) = scaleVecNat s (projectMod3Pow k l) := by
    intro s l
    dsimp only [projectMod3Pow]
    have haux : ∀ (uNext : List Nat) (i r : Nat),
        (List.range i).foldl (fun acc j =>
          if uNext.getD j 0 % 3 ^ k == r then acc + (scaleVecNat s l).getD j 0 else acc) 0 =
        (s : Int) * (List.range i).foldl (fun acc j =>
          if uNext.getD j 0 % 3 ^ k == r then acc + l.getD j 0 else acc) 0 := by
      intro uNext i r
      induction i with
      | zero => simp
      | succ i' ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
        simp only [List.foldl_cons, List.foldl_nil]
        split
        · have hget_s : (scaleVecNat s l).getD i' 0 = (s : Int) * l.getD i' 0 := by
            have aux_g : ∀ (xs : List Int) (j : Nat),
                (scaleVecNat s xs).getD j 0 = (s : Int) * xs.getD j 0 := by
              intro xs
              induction xs with
              | nil => intro j; simp [scaleVecNat]
              | cons a as iha =>
                intro j
                cases j with
                | zero => simp [scaleVecNat]
                | succ j' => simp only [scaleVecNat, List.getD_cons_succ]; exact iha j'
            exact aux_g l i'
          rw [hget_s, Int.mul_add]
        · rfl
    have h1 : ∀ (u : List Nat) (g : Nat → Int),
        u.map (fun r => (s : Int) * g r) = scaleVecNat s (u.map g) := by
      intro u g
      induction u with
      | nil => rfl
      | cons r rs ihu => simp only [List.map_cons, scaleVecNat, ihu]
    have hfun :
        (fun r => (List.range (unitsMod3Pow (k + 1)).length).foldl (fun acc i =>
          if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + (scaleVecNat s l).getD i 0 else acc) 0) =
        (fun r => (s : Int) * (List.range (unitsMod3Pow (k + 1)).length).foldl (fun acc i =>
          if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + l.getD i 0 else acc) 0) := by
      funext r
      exact haux (unitsMod3Pow (k + 1)) (unitsMod3Pow (k + 1)).length r
    rw [hfun, h1]
  rw [hstat, hproj_sc, ← mod3PowScaleFactor_mul_rowSum k hk, ← scaleVecNat_mul_21d] at hinter
  exact (scaleVecNat_inj_21d (mod3PowScaleFactor k) (mod3PowScaleFactor_pos k) _ _ hinter).symm

private def subVecInt21d : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: subVecInt21d xs ys

private theorem subVecInt21d_len (xs ys : List Int) (h : xs.length = ys.length) :
    (subVecInt21d xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih =>
    cases ys with
    | nil => simp at h
    | cons _ ys =>
      simp only [subVecInt21d, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem sumInt_subVecInt21d (xs ys : List Int) (h : xs.length = ys.length) :
    sumInt (subVecInt21d xs ys) = sumInt xs - sumInt ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [subVecInt21d, sumInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]
      omega

private theorem addVecInt_subVecInt21d_pair (a b c d : List Int)
    (h1 : a.length = c.length) (h2 : b.length = d.length) (h3 : a.length = b.length) :
    addVecInt (subVecInt21d a c) (subVecInt21d b d) = subVecInt21d (addVecInt a b) (addVecInt c d) := by
  induction a generalizing b c d with
  | nil =>
    cases b with
    | nil => cases c <;> cases d <;> simp_all [subVecInt21d, addVecInt]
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
          simp only [subVecInt21d, addVecInt, List.cons.injEq]
          exact ⟨by omega, ih _ _ _ (by omega) (by omega) (by omega)⟩

private theorem matVecMul_subVecInt21d (m : Nat) (W : List (List Nat)) (p q : List Int)
    (hp : W.length = p.length) (hq : W.length = q.length) (hW : ∀ r ∈ W, r.length = m) :
    matVecMul m W (subVecInt21d p q) = subVecInt21d (matVecMul m W p) (matVecMul m W q) := by
  induction W generalizing p q with
  | nil =>
    simp [matVecMul]
    have hrep : ∀ k, subVecInt21d (List.replicate k 0) (List.replicate k 0) = List.replicate k 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, subVecInt21d, ihk]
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
        simp only [subVecInt21d, matVecMul]
        have hsc_sub : subVecInt21d (scaleRowInt a r) (scaleRowInt b r) = scaleRowInt (a - b) r := by
          clear ih hr hrs hW hpa hqb hp hq
          induction r with
          | nil => rfl
          | cons w ws ihw =>
            simp only [scaleRowInt, subVecInt21d, List.cons.injEq, ihw, and_true]
            rw [Int.sub_mul]
        rw [ih as bs hpa hqb hrs, ← hsc_sub]
        have hm_len : ∀ (d0 : List Int), (matVecMul m rs d0).length = m :=
          fun d0 => matVecMul_length_21d m rs d0 hrs
        exact addVecInt_subVecInt21d_pair _ _ _ _
          (by rw [scaleRowInt_length_21d, scaleRowInt_length_21d]) (by rw [hm_len as, hm_len bs])
          (by rw [scaleRowInt_length_21d, hr, hm_len as])

private theorem subVecInt21d_scaleVecNat (R : Nat) (u v : List Int) :
    subVecInt21d (scaleVecNat R u) (scaleVecNat R v) = scaleVecNat R (subVecInt21d u v) := by
  induction u generalizing v with
  | nil => simp [scaleVecNat, subVecInt21d]
  | cons a as ih =>
    cases v with
    | nil => simp [scaleVecNat, subVecInt21d]
    | cons b bs =>
      simp only [scaleVecNat, subVecInt21d, List.cons.injEq, ih, and_true]
      rw [← Int.mul_sub]

private theorem l1NormInt_scaleVecNat (R : Nat) (d : List Int) :
    l1NormInt (scaleVecNat R d) = R * l1NormInt d := by
  induction d with
  | nil => simp [scaleVecNat, l1NormInt]
  | cons x xs ih =>
    simp only [scaleVecNat, l1NormInt, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]
    rw [ih]

private theorem eq_of_l1Norm_sub_zero (u v : List Int) (hlen : u.length = v.length)
    (h0 : l1NormInt (subVecInt21d u v) = 0) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      simp only [subVecInt21d, l1NormInt] at h0
      have hxy0 : (x - y).natAbs = 0 := by omega
      have hxy : x = y := by omega
      have hxs : l1NormInt (subVecInt21d xs ys) = 0 := by omega
      rw [hxy, ih ys (by omega) hxs]

/-- Universal Stationary Measure Uniqueness Theorem (`∀ k ≥ 2`):
    for EVERY `3`-adic level `k ≥ 2`, any two equal-mass stationary left-eigenvectors
    `u, v` of `syracMatrixMod3Pow k` (`u * W_k = R_k * u`, `v * W_k = R_k * v`)
    must coincide (`u = v`), established from Phase 20D's uniform Dobrushin spectral gap. -/
theorem universal_stationary_uniqueness_all_mod_three_pow
    (k : Nat) (hk : 2 ≤ k) (u v : List Int)
    (hu_len : u.length = 2 * 3 ^ (k - 1))
    (hv_len : v.length = 2 * 3 ^ (k - 1))
    (hmass : sumInt u = sumInt v)
    (hu_stat : matVecMul (2 * 3 ^ (k - 1)) (syracMatrixMod3Pow k) u =
      scaleVecNat (2 ^ (2 * 3 ^ (k - 1)) - 1) u)
    (hv_stat : matVecMul (2 * 3 ^ (k - 1)) (syracMatrixMod3Pow k) v =
      scaleVecNat (2 ^ (2 * 3 ^ (k - 1)) - 1) v) :
    u = v := by
  let m := 2 * 3 ^ (k - 1)
  let R := 2 ^ m - 1
  let d := subVecInt21d u v
  have hk1 : 1 ≤ k := by omega
  have hd_len : d.length = m := by
    dsimp [d]
    rw [subVecInt21d_len u v (by omega), hu_len]
  have hzero : sumInt d = 0 := by
    dsimp [d]
    rw [sumInt_subVecInt21d u v (by omega), hmass]
    omega
  have hdecay := universal_mod3pow_exponential_tv_decay k 1 hk d hd_len hzero
  obtain ⟨hC_lt, hcontr⟩ := hdecay
  have hW_len : ∀ r ∈ syracMatrixMod3Pow k, r.length = m := by
    intro r hr
    unfold syracMatrixMod3Pow at hr
    rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    unfold rowMod3Pow
    rw [List.length_map, unitsMod3Pow_length_21d k hk1]
  have hW_sq : (syracMatrixMod3Pow k).length = m := by
    unfold syracMatrixMod3Pow
    rw [List.length_map, unitsMod3Pow_length_21d k hk1]
  have hiter_eq : iterMatVecMul m 1 (syracMatrixMod3Pow k) d = scaleVecNat R d := by
    simp only [iterMatVecMul]
    dsimp [d]
    rw [matVecMul_subVecInt21d m (syracMatrixMod3Pow k) u v (by omega) (by omega) hW_len,
        hu_stat, hv_stat, subVecInt21d_scaleVecNat]
  rw [hiter_eq, Nat.pow_one, Nat.pow_one, l1NormInt_scaleVecNat] at hcontr
  have hl1_0 : l1NormInt d = 0 := by
    rcases Nat.eq_zero_or_pos (l1NormInt d) with h0 | hpos
    · exact h0
    · exfalso
      have hlt : (2 * R - 4 * 3 ^ (k - 1)) * l1NormInt d < (2 * R) * l1NormInt d :=
        Nat.mul_lt_mul_of_pos_right hC_lt hpos
      change 2 * (R * l1NormInt d) ≤ (2 * R - 4 * 3 ^ (k - 1)) * l1NormInt d at hcontr
      rw [← Nat.mul_assoc 2 R (l1NormInt d)] at hcontr
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hcontr hlt)
  exact eq_of_l1Norm_sub_zero u v (by omega) hl1_0

end CollatzLean
