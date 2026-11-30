import CollatzLean.StationaryMod81

namespace CollatzLean

/-!
# Phase 17D: Universal `(ℤ/3^kℤ)ˣ` Haar Non-Stationarity & Exact `8 : 1` Skew Law (`∀ k ≥ 2`)

Generalizes the finite computational counterexamples `uniform_not_stationary_mod_9`,
`uniform_not_stationary_mod_27`, and `uniform_not_stationary_mod_81` into a single parametric
theorem valid across **all `3`-adic levels `k ≥ 2` simultaneously**:

1. **`syracUniformPush_agrees_mod9_mod27`:**
   Certifies exact equality between `syracUniformPushMod3Pow` at `k = 2, 3` and the explicit matrix
   pushforwards `matVecMul 6 syracMatrixMod9 1` and `matVecMul 18 syracMatrixMod27 1`.
2. **`universal_mod3pow_colsum_formula`:**
   For every `k ≥ 2` and `y ∈ ℕ`:
   `63 * syracUniformPushMod3Pow k y = (2 ^ (2 * 3 ^ (k - 1)) - 1) * syracUniformPushMod3Pow 2 (y % 9)`.
3. **`universal_mod3pow_eight_to_one_skew`:**
   Across **every** `3`-adic level `k ≥ 2`, uniform Haar pushforward allocates **exactly `8×` as much
   probability mass** to `y ≡ 2 (mod 9)` as to `y ≡ 7 (mod 9)`:
   `syracUniformPushMod3Pow k 2 = 8 * syracUniformPushMod3Pow k 7`.
4. **`uniform_not_stationary_all_mod_three_pow`:**
   Uniform Haar measure is NEVER stationary for Syracuse transfer on `(ℤ/3^kℤ)ˣ` at any level `k ≥ 2`.
-/

/-- Multiplicative unit group `(ℤ/3^kℤ)ˣ` represented in `[0, 3^k)`. -/
def unitsMod3Pow (k : Nat) : List Nat :=
  (List.range (3 ^ k)).filter (fun x => decide (x % 3 ≠ 0))

/-- Forward geometric Syracuse transfer weight on `(ℤ/3^kℤ)ˣ` (`φ(3^k) = 2 * 3^(k-1)`). -/
def syracForwardWeightMod3Pow (k x y : Nat) : Nat :=
  let phi := 2 * 3 ^ (k - 1)
  let m := 3 ^ k
  (List.range phi).foldl
    (fun acc idx =>
      let a := idx + 1
      acc + if (3 * x + 1) % m == (y * 2 ^ a) % m then 2 ^ (phi - a) else 0) 0

/-- Pushforward mass at residue `y` of uniform measure `1` on `(ℤ/3^kℤ)ˣ`. -/
def syracUniformPushMod3Pow (k y : Nat) : Nat :=
  (unitsMod3Pow k).foldl (fun acc x => acc + syracForwardWeightMod3Pow k x y) 0

private def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

private theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_comm (n m : Nat) (g : Nat → Nat → Nat) :
    sumRange n (fun i => sumRange m (fun j => g i j)) =
      sumRange m (fun j => sumRange n (fun i => g i j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [sumRange, Nat.add_zero]
      exact ihm
  | succ n ihn =>
    simp only [sumRange, ihn]
    exact (sumRange_add m _ _).symm

private theorem sumRange_mul_blocks (b len : Nat) (f : Nat → Nat) :
    sumRange (b * len) f = sumRange b (fun q => sumRange len (fun r => f (q * len + r))) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have hmul : (b + 1) * len = b * len + len := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hsplit : ∀ k, sumRange (b * len + k) f =
        sumRange (b * len) f + sumRange k (fun r => f (b * len + r)) := by
      intro k
      induction k with
      | zero => simp [sumRange]
      | succ k ihk =>
        have ha : b * len + (k + 1) = (b * len + k) + 1 := by omega
        rw [ha]
        simp only [sumRange, ihk]
        omega
    rw [hsplit len, ih]
    rfl

private theorem foldl_range_add (n : Nat) (f : Nat → Nat) (init : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + sumRange n f := by
  induction n generalizing init with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, sumRange]
    omega

private theorem foldl_filter_range_add (n : Nat) (p : Nat → Bool) (f : Nat → Nat) (init : Nat) :
    ((List.range n).filter p).foldl (fun acc i => acc + f i) init =
      init + sumRange n (fun i => if p i then f i else 0) := by
  induction n generalizing init with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.foldl_append, ih]
    simp only [List.filter_cons, List.filter_nil, sumRange]
    cases hp : p n
    · simp [Nat.add_zero]
    · simp [Nat.add_assoc]

/-- Concrete Agreement modulo `9` (`k = 2`) and modulo `27` (`k = 3`):
    `syracUniformPushMod3Pow` agrees pointwise with `syracMatrixMod9` and `syracMatrixMod27`. -/
theorem syracUniformPush_agrees_mod9_mod27 :
    unitsMod9.map (fun y => (syracUniformPushMod3Pow 2 y : Int)) =
      matVecMul 6 syracMatrixMod9 (List.replicate 6 1) ∧
    unitsMod27.map (fun y => (syracUniformPushMod3Pow 3 y : Int)) =
      matVecMul 18 syracMatrixMod27 (List.replicate 18 1) := by
  decide

private theorem three_dvd_three_pow (e : Nat) (he : 1 ≤ e) : 3 ∣ 3 ^ e := by
  have hsp : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  rw [hsp, Nat.pow_succ]
  exact ⟨3 ^ (e - 1), Nat.mul_comm _ 3⟩

private theorem nine_dvd_three_pow (k : Nat) (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  have hsp : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
  rw [hsp, Nat.pow_add]
  have h9 : (3 : Nat) ^ 2 = 9 := rfl
  rw [h9]
  exact ⟨3 ^ (k - 2), Nat.mul_comm _ 9⟩

private theorem sumRange_unique_eq (N target : Nat) (P : Nat → Prop) [DecidablePred P] :
    sumRange N (fun r => if P r ∧ r = target then 1 else 0) =
      if target < N ∧ P target then 1 else 0 := by
  induction N with
  | zero =>
    simp [sumRange]
  | succ N ih =>
    simp only [sumRange, ih]
    by_cases hlt : target < N
    · have hne : N ≠ target := by omega
      have hlt' : target < N + 1 := by omega
      simp only [hlt, hlt', hne, and_false, ↓reduceIte, Nat.add_zero]
    · by_cases heq : target = N
      · subst heq
        have hnot : ¬ target < target := by omega
        have hlt' : target < target + 1 := by omega
        by_cases hP : P target
        · simp [hnot, hlt', hP]
        · simp [hnot, hlt', hP]
      · have hgt : ¬ target < N + 1 := by omega
        have hne : N ≠ target := by omega
        simp [hlt, hgt, hne]

private theorem unit_preimage_sum_mod3pow (k z : Nat) (hk : 2 ≤ k) (hz : z < 3 ^ k) :
    sumRange (3 ^ k) (fun x => if x % 3 ≠ 0 ∧ (3 * x + 1) % 3 ^ k = z then 1 else 0) =
      if z % 9 = 4 ∨ z % 9 = 7 then 3 else 0 := by
  have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc
      3 ^ k = 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := Nat.mul_comm _ 3
  have hdvd3 : 3 ∣ 3 ^ (k - 1) := three_dvd_three_pow (k - 1) (by omega)
  rw [h3k, sumRange_mul_blocks 3 (3 ^ (k - 1))]
  have hinner : ∀ q,
      sumRange (3 ^ (k - 1)) (fun r =>
        if (q * 3 ^ (k - 1) + r) % 3 ≠ 0 ∧ (3 * (q * 3 ^ (k - 1) + r) + 1) % 3 ^ k = z
        then 1 else 0) =
      sumRange (3 ^ (k - 1)) (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) := by
    intro q
    have aux : ∀ M, M ≤ 3 ^ (k - 1) →
        sumRange M (fun r =>
          if (q * 3 ^ (k - 1) + r) % 3 ≠ 0 ∧ (3 * (q * 3 ^ (k - 1) + r) + 1) % 3 ^ k = z
          then 1 else 0) =
        sumRange M (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) := by
      intro M hM
      induction M with
      | zero => rfl
      | succ M ih =>
        simp only [sumRange, ih (by omega)]
        obtain ⟨t, ht⟩ := hdvd3
        have hr : M < 3 ^ (k - 1) := by omega
        have hmod3 : (q * 3 ^ (k - 1) + M) % 3 = M % 3 := by
          rw [ht, Nat.mul_comm 3 t, ← Nat.mul_assoc q t 3, Nat.add_comm, Nat.add_mul_mod_self_right]
        have hstep3 : (3 * (q * 3 ^ (k - 1) + M) + 1) % 3 ^ k = 3 * M + 1 := by
          have hmul : 3 * (q * 3 ^ (k - 1) + M) + 1 = q * 3 ^ k + (3 * M + 1) := by
            rw [Nat.mul_add, Nat.mul_left_comm 3 q (3 ^ (k - 1)), ← h3k, Nat.add_assoc]
          have hlt : 3 * M + 1 < 3 ^ k := by rw [h3k]; omega
          rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        rw [hmod3, hstep3]
    exact aux (3 ^ (k - 1)) (Nat.le_refl _)
  simp only [sumRange, Nat.zero_add]
  rw [← h3k, hinner 0, hinner 1, hinner 2]
  by_cases hz47 : z % 9 = 4 ∨ z % 9 = 7
  · simp only [hz47, ↓reduceIte]
    let r0 := (z - 1) / 3
    have hr0_eq : 3 * r0 + 1 = z := by
      dsimp [r0]
      omega
    have hr0_lt : r0 < 3 ^ (k - 1) := by
      rw [h3k] at hz
      omega
    have hr0_mod : r0 % 3 ≠ 0 := by
      dsimp [r0]
      omega
    have huniq :
        sumRange (3 ^ (k - 1)) (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) =
        sumRange (3 ^ (k - 1)) (fun r => if r % 3 ≠ 0 ∧ r = r0 then 1 else 0) := by
      have aux : ∀ M,
          sumRange M (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) =
          sumRange M (fun r => if r % 3 ≠ 0 ∧ r = r0 then 1 else 0) := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          simp only [sumRange, ih]
          have heqv : (3 * M + 1 = z) ↔ (M = r0) := by omega
          simp only [heqv]
      exact aux (3 ^ (k - 1))
    rw [huniq, sumRange_unique_eq (3 ^ (k - 1)) r0 (fun r => r % 3 ≠ 0)]
    simp only [eq_true hr0_lt, eq_true hr0_mod, and_self, ↓reduceIte]
  · simp only [hz47, ↓reduceIte]
    have hzero :
        sumRange (3 ^ (k - 1)) (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) = 0 := by
      have aux : ∀ M,
          sumRange M (fun r => if r % 3 ≠ 0 ∧ 3 * r + 1 = z then 1 else 0) = 0 := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          simp only [sumRange, ih, Nat.zero_add]
          have hbad : ¬ (M % 3 ≠ 0 ∧ 3 * M + 1 = z) := by omega
          simp [hbad]
      exact aux (3 ^ (k - 1))
    rw [hzero]

private theorem two_pow_six_mod_nine (m : Nat) : (m * 2 ^ 6) % 9 = m % 9 := by
  have h26 : (2 : Nat) ^ 6 = 64 := rfl
  rw [h26, Nat.mul_mod]
  have h64 : (64 : Nat) % 9 = 1 := rfl
  rw [h64, Nat.mul_one, Nat.mod_mod]

private theorem two_pow_mod_nine_add_six (y idx : Nat) :
    (y * 2 ^ (idx + 6 + 1)) % 9 = (y * 2 ^ (idx + 1)) % 9 := by
  have hexp : idx + 6 + 1 = (idx + 1) + 6 := by omega
  rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
  exact two_pow_six_mod_nine (y * 2 ^ (idx + 1))

private theorem two_pow_mod_nine_mul_six (y q r : Nat) :
    (y * 2 ^ (q * 6 + r + 1)) % 9 = (y * 2 ^ (r + 1)) % 9 := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    have hexp : (q + 1) * 6 + r + 1 = (q * 6 + r) + 6 + 1 := by omega
    rw [hexp, two_pow_mod_nine_add_six, ih r]

private theorem mod_pow_three_mod_nine (z k : Nat) (hk : 2 ≤ k) :
    (z % 3 ^ k) % 9 = z % 9 :=
  Nat.mod_mod_of_dvd z (nine_dvd_three_pow k hk)

private theorem syracUniformPush_rewrite (k y : Nat) (hk : 2 ≤ k) :
    syracUniformPushMod3Pow k y =
      3 * sumRange (2 * 3 ^ (k - 1)) (fun idx =>
        2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
          if ((y % 9) * 2 ^ (idx + 1)) % 9 = 4 ∨ ((y % 9) * 2 ^ (idx + 1)) % 9 = 7
          then 1 else 0) := by
  unfold syracUniformPushMod3Pow unitsMod3Pow
  rw [foldl_filter_range_add]
  simp only [Nat.zero_add, syracForwardWeightMod3Pow]
  have hinner : ∀ x,
      (if decide (x % 3 ≠ 0) = true then
        (List.range (2 * 3 ^ (k - 1))).foldl (fun acc idx =>
          acc + if (3 * x + 1) % 3 ^ k == (y * 2 ^ (idx + 1)) % 3 ^ k then
            2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) else 0) 0
      else 0) =
      sumRange (2 * 3 ^ (k - 1)) (fun idx =>
        2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
          if x % 3 ≠ 0 ∧ (3 * x + 1) % 3 ^ k = (y * 2 ^ (idx + 1)) % 3 ^ k then 1 else 0) := by
    intro x
    rw [foldl_range_add, Nat.zero_add]
    by_cases hx : x % 3 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hx))]
      simp only [eq_true hx, true_and]
      have aux : ∀ m,
          sumRange m (fun idx =>
            if ((3 * x + 1) % 3 ^ k == (y * 2 ^ (idx + 1)) % 3 ^ k) = true then
              2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) else 0) =
          sumRange m (fun idx =>
            2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
              if (3 * x + 1) % 3 ^ k = (y * 2 ^ (idx + 1)) % 3 ^ k then 1 else 0) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm]
          by_cases hcmp : (3 * x + 1) % 3 ^ k = (y * 2 ^ (m + 1)) % 3 ^ k
          · simp [hcmp]
          · simp [hcmp]
      exact aux (2 * 3 ^ (k - 1))
    · simp [hx]
      have aux : ∀ m, 0 = sumRange m (fun _ => 0) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp only [sumRange, ← ihm, Nat.zero_add]
      exact aux (2 * 3 ^ (k - 1))
  have hsum_eq :
      sumRange (3 ^ k) (fun x =>
        if decide (x % 3 ≠ 0) = true then
          (List.range (2 * 3 ^ (k - 1))).foldl (fun acc idx =>
            acc + if (3 * x + 1) % 3 ^ k == (y * 2 ^ (idx + 1)) % 3 ^ k then
              2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) else 0) 0
        else 0) =
      sumRange (3 ^ k) (fun x =>
        sumRange (2 * 3 ^ (k - 1)) (fun idx =>
          2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
            if x % 3 ≠ 0 ∧ (3 * x + 1) % 3 ^ k = (y * 2 ^ (idx + 1)) % 3 ^ k then 1 else 0)) := by
    have aux : ∀ M,
        sumRange M (fun x =>
          if decide (x % 3 ≠ 0) = true then
            (List.range (2 * 3 ^ (k - 1))).foldl (fun acc idx =>
              acc + if (3 * x + 1) % 3 ^ k == (y * 2 ^ (idx + 1)) % 3 ^ k then
                2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) else 0) 0
          else 0) =
        sumRange M (fun x =>
          sumRange (2 * 3 ^ (k - 1)) (fun idx =>
            2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
              if x % 3 ≠ 0 ∧ (3 * x + 1) % 3 ^ k = (y * 2 ^ (idx + 1)) % 3 ^ k then 1 else 0)) := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih => simp only [sumRange, hinner]
    exact aux (3 ^ k)
  rw [hsum_eq, sumRange_comm]
  rw [← sumRange_mul_left (2 * 3 ^ (k - 1)) 3]
  have hfin : ∀ N,
      sumRange N (fun idx =>
        sumRange (3 ^ k) (fun x =>
          2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
            if x % 3 ≠ 0 ∧ (3 * x + 1) % 3 ^ k = (y * 2 ^ (idx + 1)) % 3 ^ k then 1 else 0)) =
      sumRange N (fun idx =>
        3 * (2 ^ (2 * 3 ^ (k - 1) - (idx + 1)) *
          if ((y % 9) * 2 ^ (idx + 1)) % 9 = 4 ∨ ((y % 9) * 2 ^ (idx + 1)) % 9 = 7
          then 1 else 0)) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [sumRange, ih]
      congr 1
      rw [sumRange_mul_left]
      have hz_lt : (y * 2 ^ (N + 1)) % 3 ^ k < 3 ^ k :=
        Nat.mod_lt _ (one_le_pow_pos 3 k (by omega))
      have hpre := unit_preimage_sum_mod3pow k ((y * 2 ^ (N + 1)) % 3 ^ k) hk hz_lt
      have hmod9 : ((y * 2 ^ (N + 1)) % 3 ^ k) % 9 = ((y % 9) * 2 ^ (N + 1)) % 9 := by
        rw [mod_pow_three_mod_nine (y * 2 ^ (N + 1)) k hk]
        calc
          (y * 2 ^ (N + 1)) % 9
              = ((y % 9) * (2 ^ (N + 1) % 9)) % 9 := Nat.mul_mod y (2 ^ (N + 1)) 9
          _ = (((y % 9) % 9) * (2 ^ (N + 1) % 9)) % 9 := by rw [Nat.mod_mod]
          _ = ((y % 9) * 2 ^ (N + 1)) % 9 := (Nat.mul_mod (y % 9) (2 ^ (N + 1)) 9).symm
      rw [hpre, hmod9]
      by_cases h47 : ((y % 9) * 2 ^ (N + 1)) % 9 = 4 ∨ ((y % 9) * 2 ^ (N + 1)) % 9 = 7
      · simp only [eq_true h47, ↓reduceIte, Nat.mul_one]
        rw [Nat.mul_comm _ 3]
      · simp only [eq_false h47, ↓reduceIte, Nat.mul_zero]
  exact hfin (2 * 3 ^ (k - 1))

private theorem sumRange_succ_shift (n : Nat) (g : Nat → Nat) :
    sumRange (n + 1) g = g 0 + sumRange n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have h1 : sumRange (n + 2) g = sumRange (n + 1) g + g (n + 1) := rfl
    have h2 : sumRange (n + 1) (fun i => g (i + 1)) =
        sumRange n (fun i => g (i + 1)) + g (n + 1) := rfl
    rw [h1, ih, h2, Nat.add_assoc]

private theorem geom_64_sum (M : Nat) :
    63 * sumRange M (fun q => 64 ^ (M - 1 - q)) = 64 ^ M - 1 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have hsplit : sumRange (M + 1) (fun q => 64 ^ ((M + 1) - 1 - q)) =
        64 ^ M + sumRange M (fun q => 64 ^ (M - 1 - q)) := by
      rw [sumRange_succ_shift]
      have h0 : M + 1 - 1 - 0 = M := by omega
      have hfn : (fun i => 64 ^ ((M + 1) - 1 - (i + 1))) = (fun q => 64 ^ (M - 1 - q)) := by
        funext q
        have hq : M + 1 - 1 - (q + 1) = M - 1 - q := by omega
        rw [hq]
      rw [h0, hfn]
    rw [hsplit, Nat.mul_add, ih]
    have h64p : 64 ^ (M + 1) = 64 * 64 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 64 ^ M := one_le_pow_pos 64 M (by omega)
    omega

private theorem mod_three_pow_k2_two_phi (k : Nat) (hk : 2 ≤ k) :
    2 * 3 ^ (k - 1) = 3 ^ (k - 2) * 6 := by
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  rw [hk1, Nat.pow_succ, Nat.mul_left_comm 2 (3 ^ (k - 2)) 3]

/-- Universal `(ℤ/3^kℤ)ˣ` Syracuse Column-Sum Factorization Theorem (`∀ k ≥ 2`):
    for every `k ≥ 2` and every residue `y ∈ ℕ`:
    `63 * syracUniformPushMod3Pow k y = (2^(2 * 3^(k-1)) - 1) * syracUniformPushMod3Pow 2 (y % 9)`. -/
theorem universal_mod3pow_colsum_formula (k y : Nat) (hk : 2 ≤ k) :
    63 * syracUniformPushMod3Pow k y =
      (2 ^ (2 * 3 ^ (k - 1)) - 1) * syracUniformPushMod3Pow 2 (y % 9) := by
  let M := 3 ^ (k - 2)
  let h : Nat → Nat := fun r =>
    if ((y % 9) * 2 ^ (r + 1)) % 9 = 4 ∨ ((y % 9) * 2 ^ (r + 1)) % 9 = 7 then 1 else 0
  have hpush_k := syracUniformPush_rewrite k y hk
  have hpush_2 := syracUniformPush_rewrite 2 (y % 9) (by decide)
  have hmod_idem : (y % 9) % 9 = y % 9 := Nat.mod_mod y 9
  have h2phi2 : 2 * 3 ^ (2 - 1) = 6 := rfl
  rw [hmod_idem, h2phi2] at hpush_2
  have hphi_k : 2 * 3 ^ (k - 1) = M * 6 := mod_three_pow_k2_two_phi k hk
  rw [hphi_k, sumRange_mul_blocks M 6] at hpush_k
  have hblock : ∀ q, q < M →
      sumRange 6 (fun r =>
        2 ^ (M * 6 - (q * 6 + r + 1)) *
          if ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 4 ∨
             ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 7
          then 1 else 0) =
      64 ^ (M - 1 - q) * sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r) := by
    intro q hq
    rw [← sumRange_mul_left 6 (64 ^ (M - 1 - q))]
    have aux : ∀ R, R ≤ 6 →
        sumRange R (fun r =>
          2 ^ (M * 6 - (q * 6 + r + 1)) *
            if ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 4 ∨
               ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 7
            then 1 else 0) =
        sumRange R (fun r => 64 ^ (M - 1 - q) * (2 ^ (6 - (r + 1)) * h r)) := by
      intro R hR
      induction R with
      | zero => rfl
      | succ R ih =>
        simp only [sumRange, ih (by omega)]
        congr 1
        have hr6 : R < 6 := by omega
        have hexp : M * 6 - (q * 6 + R + 1) = 6 * (M - 1 - q) + (6 - (R + 1)) := by omega
        have h64 : (2 : Nat) ^ (6 * (M - 1 - q)) = 64 ^ (M - 1 - q) := by
          have h26 : (2 : Nat) ^ 6 = 64 := rfl
          rw [Nat.pow_mul, h26]
        have hpow : 2 ^ (M * 6 - (q * 6 + R + 1)) = 64 ^ (M - 1 - q) * 2 ^ (6 - (R + 1)) := by
          rw [hexp, Nat.pow_add, h64]
        have hmod : ((y % 9) * 2 ^ (q * 6 + R + 1)) % 9 = ((y % 9) * 2 ^ (R + 1)) % 9 :=
          two_pow_mod_nine_mul_six (y % 9) q R
        rw [hpow, hmod, Nat.mul_assoc]
    exact aux 6 (Nat.le_refl 6)
  have houter :
      sumRange M (fun q =>
        sumRange 6 (fun r =>
          2 ^ (M * 6 - (q * 6 + r + 1)) *
            if ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 4 ∨
               ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 7
            then 1 else 0)) =
      sumRange M (fun q => 64 ^ (M - 1 - q)) *
        sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r) := by
    have aux : ∀ Q, Q ≤ M →
        sumRange Q (fun q =>
          sumRange 6 (fun r =>
            2 ^ (M * 6 - (q * 6 + r + 1)) *
              if ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 4 ∨
                 ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 7
              then 1 else 0)) =
        sumRange Q (fun q => 64 ^ (M - 1 - q)) *
          sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r) := by
      intro Q hQ
      induction Q with
      | zero => simp [sumRange]
      | succ Q ih =>
        change
          sumRange Q (fun q => sumRange 6 (fun r =>
            2 ^ (M * 6 - (q * 6 + r + 1)) *
              if ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 4 ∨
                 ((y % 9) * 2 ^ (q * 6 + r + 1)) % 9 = 7
              then 1 else 0)) +
          sumRange 6 (fun r =>
            2 ^ (M * 6 - (Q * 6 + r + 1)) *
              if ((y % 9) * 2 ^ (Q * 6 + r + 1)) % 9 = 4 ∨
                 ((y % 9) * 2 ^ (Q * 6 + r + 1)) % 9 = 7
              then 1 else 0) =
          (sumRange Q (fun q => 64 ^ (M - 1 - q)) + 64 ^ (M - 1 - Q)) *
            sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r)
        rw [ih (by omega), hblock Q hQ, ← Nat.add_mul]
    exact aux M (Nat.le_refl M)
  rw [houter] at hpush_k
  have h64_pow : 64 ^ M = 2 ^ (2 * 3 ^ (k - 1)) := by
    have h26 : (2 : Nat) ^ 6 = 64 := rfl
    rw [hphi_k, Nat.mul_comm M 6, Nat.pow_mul, h26]
  calc
    63 * syracUniformPushMod3Pow k y
        = 63 * (3 * (sumRange M (fun q => 64 ^ (M - 1 - q)) *
            sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r))) := by rw [hpush_k]
    _ = 3 * (63 * (sumRange M (fun q => 64 ^ (M - 1 - q)) *
            sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r))) := Nat.mul_left_comm 63 3 _
    _ = 3 * ((63 * sumRange M (fun q => 64 ^ (M - 1 - q))) *
            sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r)) := by rw [Nat.mul_assoc 63]
    _ = (63 * sumRange M (fun q => 64 ^ (M - 1 - q))) *
          (3 * sumRange 6 (fun r => 2 ^ (6 - (r + 1)) * h r)) :=
          Nat.mul_left_comm 3 (63 * sumRange M _) _
    _ = (64 ^ M - 1) * syracUniformPushMod3Pow 2 (y % 9) := by
          rw [geom_64_sum M, ← hpush_2]
    _ = (2 ^ (2 * 3 ^ (k - 1)) - 1) * syracUniformPushMod3Pow 2 (y % 9) := by rw [h64_pow]

/-- Universal `8 : 1` Haar Skew Across `(ℤ/3^kℤ)ˣ` (`∀ k ≥ 2`):
    uniform Haar pushforward gives **exactly 8×** the mass at `y = 2` compared to `y = 7`
    for every `k ≥ 2`: `syracUniformPushMod3Pow k 2 = 8 * syracUniformPushMod3Pow k 7`. -/
theorem universal_mod3pow_eight_to_one_skew (k : Nat) (hk : 2 ≤ k) :
    syracUniformPushMod3Pow k 2 = 8 * syracUniformPushMod3Pow k 7 := by
  have h2 := universal_mod3pow_colsum_formula k 2 hk
  have h7 := universal_mod3pow_colsum_formula k 7 hk
  have hv2 : syracUniformPushMod3Pow 2 (2 % 9) = 120 := by decide
  have hv7 : syracUniformPushMod3Pow 2 (7 % 9) = 15 := by decide
  rw [hv2] at h2
  rw [hv7] at h7
  have h63 : 63 * syracUniformPushMod3Pow k 2 = 63 * (8 * syracUniformPushMod3Pow k 7) := by
    calc
      63 * syracUniformPushMod3Pow k 2
          = (2 ^ (2 * 3 ^ (k - 1)) - 1) * 120 := h2
      _ = 8 * ((2 ^ (2 * 3 ^ (k - 1)) - 1) * 15) := by
            have h120 : 120 = 15 * 8 := rfl
            rw [h120, ← Nat.mul_assoc, Nat.mul_comm _ 8]
      _ = 8 * (63 * syracUniformPushMod3Pow k 7) := by rw [← h7]
      _ = 63 * (8 * syracUniformPushMod3Pow k 7) := Nat.mul_left_comm 8 63 _
  exact Nat.mul_left_cancel (by decide : 0 < 63) h63

/-- Universal Non-Stationarity of Uniform Haar Measure on `(ℤ/3^kℤ)ˣ` (`∀ k ≥ 2`):
    for EVERY `k ≥ 2`, `y = 7` is strictly under-weighted (`< 2^(φ(3^k)) - 1`), while `y = 2` is
    strictly over-weighted (`> 2^(φ(3^k)) - 1`), proving uniform Haar measure is NEVER
    stationary at any `3`-adic level `k ≥ 2`. -/
theorem uniform_not_stationary_all_mod_three_pow (k : Nat) (hk : 2 ≤ k) :
    syracUniformPushMod3Pow k 7 < 2 ^ (2 * 3 ^ (k - 1)) - 1 ∧
    2 ^ (2 * 3 ^ (k - 1)) - 1 < syracUniformPushMod3Pow k 2 ∧
    syracUniformPushMod3Pow k 2 ≠ 2 ^ (2 * 3 ^ (k - 1)) - 1 := by
  have h2 := universal_mod3pow_colsum_formula k 2 hk
  have h7 := universal_mod3pow_colsum_formula k 7 hk
  have hv2 : syracUniformPushMod3Pow 2 (2 % 9) = 120 := by decide
  have hv7 : syracUniformPushMod3Pow 2 (7 % 9) = 15 := by decide
  rw [hv2] at h2
  rw [hv7] at h7
  have hphi_ge : 6 ≤ 2 * 3 ^ (k - 1) := by
    have h3 : 3 ≤ 3 ^ (k - 1) := by
      have h1 : 1 ≤ k - 1 := by omega
      calc
        3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) h1
    omega
  have hpow_ge : 64 ≤ 2 ^ (2 * 3 ^ (k - 1)) := by
    have h64 : (2 : Nat) ^ 6 = 64 := rfl
    rw [← h64]
    exact Nat.pow_le_pow_right (by decide) hphi_ge
  have hM_pos : 1 ≤ 2 ^ (2 * 3 ^ (k - 1)) - 1 := by omega
  have hlt7 : syracUniformPushMod3Pow k 7 < 2 ^ (2 * 3 ^ (k - 1)) - 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 63)
    rw [h7]
    omega
  have hgt2 : 2 ^ (2 * 3 ^ (k - 1)) - 1 < syracUniformPushMod3Pow k 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 63)
    rw [h2]
    omega
  exact ⟨hlt7, hgt2, by omega⟩

end CollatzLean
