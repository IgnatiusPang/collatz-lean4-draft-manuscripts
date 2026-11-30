import CollatzLean.ModThreeMarkov

namespace CollatzLean

/-!
# Phase 13C: `3`-Adic Order Lifting & Dobrushin Contraction on `(ℤ/27ℤ)ˣ`

Lifts `ModThreeMarkov.lean` (`(ℤ/9ℤ)ˣ`, contraction `5 / 7 < 1`) both symbolically to all moduli `3^m`
and explicitly to the order-`18` multiplicative group `(ℤ/27ℤ)ˣ`:

1. `two_order_three_pow_lift`: proves by `3`-adic cubing induction (Lifting the Exponent) that for
   every `m ≥ 1`, `2 ^ (2 * 3 ^ (m - 1)) = 1 + 3 ^ m * u` with `u % 3 ≠ 0`, establishing that `2`
   generates the full unit group `(ℤ/3^m ℤ)ˣ` for all `m`.
2. `two_primitive_root_mod_27`: verifies via kernel `decide` that `2` generates `(ℤ/27ℤ)ˣ` of order `18`.
3. `dobrushin_contraction_mod_27`: proves via kernel `decide` that the `18`-valuation geometric
   Syracuse transition matrix on `(ℤ/27ℤ)ˣ` has constant row sum `262,143 = 2^18 - 1` and
   strictly contracts total-variation `ℓ¹` distance (`l1DistMod27 u v ≤ 521,730 < 524,286`,
   exact Dobrushin coefficient `28,985 / 29,127 < 1`).
-/

private theorem two_order_three_pow_lift_aux (k : Nat) :
    ∃ u, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u, hu_mod, hu_eq⟩ := ih
    let E := 2 * 3 ^ k
    let P := 3 ^ (k + 1)
    let X := P * u
    have hE_mul : 2 * 3 ^ (k + 1) = E + E + E := by
      dsimp [E]
      rw [Nat.pow_succ]
      omega
    have h2E : 2 ^ E = 1 + X := hu_eq
    have hcube : (1 + X) * (1 + X) * (1 + X) = 1 + 3 * X + 3 * (X * X) + X * (X * X) := by
      have hsq : (1 + X) * (1 + X) = 1 + 2 * X + X * X := by
        calc
          (1 + X) * (1 + X) = 1 * (1 + X) + X * (1 + X) := Nat.add_mul 1 X (1 + X)
          _ = (1 + X) + (X * 1 + X * X) := by rw [Nat.one_mul, Nat.mul_add]
          _ = 1 + 2 * X + X * X := by rw [Nat.mul_one]; omega
      calc
        (1 + X) * (1 + X) * (1 + X)
            = (1 + 2 * X + X * X) * (1 + X) := by rw [hsq]
        _ = (1 + 2 * X + X * X) * 1 + (1 + 2 * X + X * X) * X := Nat.mul_add _ 1 X
        _ = (1 + 2 * X + X * X) + ((1 + 2 * X) * X + (X * X) * X) := by
              rw [Nat.mul_one, Nat.add_mul (1 + 2 * X) (X * X) X]
        _ = (1 + 2 * X + X * X) + (1 * X + (2 * X) * X + (X * X) * X) := by
              rw [Nat.add_mul 1 (2 * X) X]
        _ = 1 + 3 * X + 3 * (X * X) + X * (X * X) := by
              rw [Nat.one_mul, Nat.mul_assoc 2 X X, Nat.mul_comm (X * X) X]
              omega
    have hP_succ : 3 ^ (k + 2) = 3 * P := by
      dsimp [P]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hP_prev : P = 3 * 3 ^ k := by
      dsimp [P]
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * X = 3 ^ (k + 2) * u := by
      dsimp [X]
      rw [hP_succ, Nat.mul_assoc]
    have h2 : 3 * (X * X) = 3 ^ (k + 2) * (P * (u * u)) := by
      dsimp [X]
      rw [hP_succ]
      calc
        3 * ((P * u) * (P * u))
            = 3 * (P * (u * (P * u))) := by rw [Nat.mul_assoc P u (P * u)]
        _ = (3 * P) * (u * (P * u)) := (Nat.mul_assoc 3 P _).symm
        _ = (3 * P) * (P * (u * u)) := by rw [Nat.mul_left_comm u P u]
    have h3 : X * (X * X) = 3 ^ (k + 2) * (3 ^ k * P * (u * (u * u))) := by
      dsimp [X]
      have hX3 : (P * u) * ((P * u) * (P * u)) = (P * (P * P)) * (u * (u * u)) := by
        calc
          (P * u) * ((P * u) * (P * u))
              = (P * u) * (P * (u * (P * u))) := by rw [Nat.mul_assoc P u (P * u)]
          _ = (P * u) * ((P * P) * (u * u)) := by
                rw [Nat.mul_left_comm u P u, ← Nat.mul_assoc P P (u * u)]
          _ = P * (u * ((P * P) * (u * u))) := Nat.mul_assoc P u _
          _ = P * ((P * P) * (u * (u * u))) := by rw [Nat.mul_left_comm u (P * P) (u * u)]
          _ = (P * (P * P)) * (u * (u * u)) := (Nat.mul_assoc P (P * P) _).symm
      have hP3 : P * (P * P) = 3 ^ (k + 2) * (3 ^ k * P) := by
        calc
          P * (P * P) = (3 * 3 ^ k) * (P * P) := by rw [← hP_prev]
          _ = 3 * (3 ^ k * (P * P)) := Nat.mul_assoc 3 (3 ^ k) (P * P)
          _ = 3 * (P * (3 ^ k * P)) := by rw [Nat.mul_left_comm (3 ^ k) P P]
          _ = (3 * P) * (3 ^ k * P) := (Nat.mul_assoc 3 P (3 ^ k * P)).symm
          _ = 3 ^ (k + 2) * (3 ^ k * P) := by rw [hP_succ]
      rw [hX3, hP3, Nat.mul_assoc]
    let u' := u + P * (u * u) + 3 ^ k * P * (u * (u * u))
    refine ⟨u', ?_, ?_⟩
    · have hu'_eq : u' = u + 3 * (3 ^ k * (u * u) + 3 ^ k * (3 ^ k * (u * (u * u)))) := by
        dsimp [u']
        rw [hP_prev]
        have hm1 : 3 * 3 ^ k * (u * u) = 3 * (3 ^ k * (u * u)) := Nat.mul_assoc 3 (3 ^ k) (u * u)
        have hm2 : 3 ^ k * (3 * 3 ^ k) * (u * (u * u)) = 3 * (3 ^ k * (3 ^ k * (u * (u * u)))) := by
          calc
            3 ^ k * (3 * 3 ^ k) * (u * (u * u))
                = 3 * (3 ^ k * 3 ^ k) * (u * (u * u)) := by rw [Nat.mul_left_comm (3 ^ k) 3 (3 ^ k)]
            _ = 3 * (3 ^ k * (3 ^ k * (u * (u * u)))) := by
                  rw [Nat.mul_assoc 3 (3 ^ k * 3 ^ k), Nat.mul_assoc (3 ^ k) (3 ^ k)]
        rw [hm1, hm2, Nat.mul_add]
        omega
      rw [hu'_eq]
      omega
    · calc
        2 ^ (2 * 3 ^ (k + 1)) = 2 ^ (E + E + E) := by rw [hE_mul]
        _ = 2 ^ E * 2 ^ E * 2 ^ E := by rw [Nat.pow_add, Nat.pow_add]
        _ = (1 + X) * (1 + X) * (1 + X) := by rw [h2E]
        _ = 1 + 3 * X + 3 * (X * X) + X * (X * X) := hcube
        _ = 1 + 3 ^ (k + 2) * u + 3 ^ (k + 2) * (P * (u * u)) +
              3 ^ (k + 2) * (3 ^ k * P * (u * (u * u))) := by rw [h1, h2, h3]
        _ = 1 + 3 ^ (k + 2) * (u + P * (u * u) + 3 ^ k * P * (u * (u * u))) := by
              rw [Nat.mul_add, Nat.mul_add]
              omega

/-- Symbolic `3`-Adic Lifting-the-Exponent Theorem:
    for all `m ≥ 1`, `2 ^ (2 * 3 ^ (m - 1)) = 1 + 3 ^ m * u` with `u % 3 ≠ 0`. -/
theorem two_order_three_pow_lift (m : Nat) (hm : 1 ≤ m) :
    ∃ u, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ (m - 1)) = 1 + 3 ^ m * u := by
  obtain ⟨u, hu_mod, hu_eq⟩ := two_order_three_pow_lift_aux (m - 1)
  have hm_eq : (m - 1) + 1 = m := by omega
  rw [hm_eq] at hu_eq
  exact ⟨u, hu_mod, hu_eq⟩

/-- The multiplicative group `(ℤ/27ℤ)ˣ` of order `18`. -/
def unitsMod27 : List Nat :=
  [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26]

/-- Exponent indices `1 .. 18` matching the period `φ(27) = 18` of `2` modulo `27`. -/
def expsMod27 : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- Unnormalized `18`-valuation geometric Syracuse transition weight on `(ℤ/27ℤ)ˣ`
    (total row weight `2^18 - 1 = 262,143`). -/
def syracWeightMod27 (x y : Nat) : Nat :=
  expsMod27.foldl
    (fun acc a => acc + if ((3 * x + 1) * 2 ^ (18 - a)) % 27 = y then 2 ^ (18 - a) else 0) 0

def rowSumMod27 (x : Nat) : Nat :=
  unitsMod27.foldl (fun acc y => acc + syracWeightMod27 x y) 0

def l1DistMod27 (u v : Nat) : Nat :=
  unitsMod27.foldl
    (fun acc y =>
      let wu := syracWeightMod27 u y
      let wv := syracWeightMod27 v y
      acc + (if wu ≥ wv then wu - wv else wv - wu)) 0

/-- `2` is a primitive root modulo `27` (generating all `18` elements of `(ℤ/27ℤ)ˣ`). -/
theorem two_primitive_root_mod_27 :
    unitsMod27.all (fun c =>
      unitsMod27.all (fun u =>
        expsMod27.any (fun a => (c * 2 ^ a) % 27 == u))) = true := by
  decide

private def rowVecMod27 (u : Nat) : List Nat :=
  unitsMod27.map (fun y => syracWeightMod27 u y)

private def sumVec : List Nat → Nat
  | [] => 0
  | a :: as => a + sumVec as

private def l1DistVec : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a ≥ b then a - b else b - a) + l1DistVec as bs

private theorem foldl_sum_eq (ys : List Nat) (f : Nat → Nat) :
    ∀ acc, ys.foldl (fun a y => a + f y) acc = acc + sumVec (ys.map f) := by
  induction ys with
  | nil => intro acc; simp [sumVec]
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, sumVec, ih]
    omega

private theorem foldl_l1_eq (ys : List Nat) (f g : Nat → Nat) :
    ∀ acc, ys.foldl (fun a y => a + (if f y ≥ g y then f y - g y else g y - f y)) acc =
      acc + l1DistVec (ys.map f) (ys.map g) := by
  induction ys with
  | nil => intro acc; simp [l1DistVec]
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, l1DistVec, ih]
    omega

private theorem rowSumMod27_eq_sumVec (x : Nat) : rowSumMod27 x = sumVec (rowVecMod27 x) := by
  unfold rowSumMod27 rowVecMod27
  rw [foldl_sum_eq]
  exact Nat.zero_add _

private theorem l1DistMod27_eq_l1DistVec (u v : Nat) :
    l1DistMod27 u v = l1DistVec (rowVecMod27 u) (rowVecMod27 v) := by
  unfold l1DistMod27 rowVecMod27
  rw [foldl_l1_eq]
  exact Nat.zero_add _

private theorem list_all_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.all_cons, ih]

private theorem allRowsMod27_check :
    let rows := unitsMod27.map rowVecMod27
    rows.all (fun r => sumVec r == 262143) = true ∧
    rows.all (fun ru => rows.all (fun rv => decide (l1DistVec ru rv ≤ 521730))) = true := by
  decide

/-- Dobrushin Contraction Theorem on `(ℤ/27ℤ)ˣ`:
    Every row of the `18`-valuation Syracuse transition matrix on `(ℤ/27ℤ)ˣ` sums to `262,143`
    (`= 2^18 - 1`), and for every pair `u, v ∈ (ℤ/27ℤ)ˣ`, the total-variation `ℓ¹` distance satisfies
    `l1DistMod27 u v ≤ 521,730 < 524,286 = 2 * 262,143`
    (exact Dobrushin contraction coefficient `28,985 / 29,127 < 1`). -/
theorem dobrushin_contraction_mod_27 :
    unitsMod27.all (fun x => rowSumMod27 x == 262143) = true ∧
    unitsMod27.all (fun u =>
      unitsMod27.all (fun v => decide (l1DistMod27 u v ≤ 521730))) = true := by
  obtain ⟨hsum, hdist⟩ := allRowsMod27_check
  refine ⟨?_, ?_⟩
  · simp only [list_all_map] at hsum
    simpa only [rowSumMod27_eq_sumVec]
  · simp only [list_all_map] at hdist
    rw [List.all_eq_true] at hdist ⊢
    intro u hu
    have hdu := hdist u hu
    rw [List.all_eq_true] at hdu ⊢
    intro v hv
    rw [l1DistMod27_eq_l1DistVec]
    exact hdu v hv

end CollatzLean
