import CollatzLean.StationaryMod243
import CollatzLean.ProfiniteStationarySynthesis
import CollatzLean.AdelicCocycleHeight

namespace CollatzLean

/-!
# Phase 24D: Continuous `ℤ₃ˣ` Profinite Units Space & Kolmogorov Cylinder Compatibility

Lifts the finite-level `(ℤ/3^kℤ)ˣ` stationary measure tower (`StationaryMod243.lean`,
`ProfiniteStationarySynthesis.lean`) to the projective limit `ℤ₃ˣ = lim← (ℤ/3^(k+1)ℤ)ˣ`:

1. **`ThreeAdicUnit` (`ℤ₃ˣ`), `ofCoprime3_injective`, & `nontrivial_cycle_embeds_threeAdicUnit`:**
   Constructs the `3`-adic unit inverse limit modulo `3^(k + 1)`, proves canonical injective
   embedding of every integer `n` coprime to `3`, and embeds every nontrivial Collatz cycle
   orbit point into `ThreeAdicUnit` via `cycle_never_visits_multiple_of_three`.
2. **Commutative Monoid & `2`-Power Subgroup on `ThreeAdicUnit`:**
   Proves associativity, commutativity, identity, homomorphism `ofCoprime3_mul`, and the `2`-adic
   scaling action `twoPow_add : twoPow (a + b) = twoPow a * twoPow b`.
3. **`profinite_kolmogorov_cylinder_eq` & `kolmogorov_tower_243_to_81` / `_to_27` / `_to_9`:**
   Establishes division-free integral **Kolmogorov cylinder consistency** across arbitrary
   `projectTowerMod3Pow steps k` projections (`vecEntry (proj v) i * sum u = vecEntry u i * sum v`)
   and certifies exact Kolmogorov compatibility along `243 → 81 → 27 → 9`.
-/

/-- Projective `3`-adic units `ℤ₃ˣ = lim← (ℤ/3^(k+1)ℤ)ˣ` represented as a coherent
    sequence of unit residues modulo `3^(k + 1)`. -/
structure ThreeAdicUnit where
  approx : Nat → Nat
  bounded : ∀ k, approx k < 3 ^ (k + 1)
  unit : ∀ k, approx k % 3 ≠ 0
  coherent : ∀ k, (approx (k + 1)) % 3 ^ (k + 1) = approx k

theorem ThreeAdicUnit.ext {x y : ThreeAdicUnit} (h : ∀ k, x.approx k = y.approx k) : x = y := by
  cases x
  cases y
  simp only [ThreeAdicUnit.mk.injEq]
  exact funext h

private theorem pow_le_pow_exp_24d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem self_lt_three_pow_succ_24d (n : Nat) : n < 3 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (n + 1) := one_le_pow_pos 3 (n + 1) (by decide)
    omega

/-- Canonical embedding of every integer coprime to `3` into `ThreeAdicUnit`. -/
def ThreeAdicUnit.ofCoprime3 (n : Nat) (hn : n % 3 ≠ 0) : ThreeAdicUnit where
  approx k := n % 3 ^ (k + 1)
  bounded k := Nat.mod_lt n (Nat.pow_pos (by decide))
  unit k := by
    have hdvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd n hdvd]
    exact hn
  coherent k := by
    have hdvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, Nat.pow_succ 3 (k + 1)⟩
    exact Nat.mod_mod_of_dvd n hdvd

/-- Global Injectivity of `ThreeAdicUnit.ofCoprime3`:
    `ℕ ∩ (ℤ \ 3ℤ) ↪ ℤ₃ˣ` has trivial kernel. -/
theorem ofCoprime3_injective (m n : Nat) (hm : m % 3 ≠ 0) (hn : n % 3 ≠ 0)
    (h : ThreeAdicUnit.ofCoprime3 m hm = ThreeAdicUnit.ofCoprime3 n hn) : m = n := by
  let k := Nat.max m n
  have hk : (ThreeAdicUnit.ofCoprime3 m hm).approx k =
      (ThreeAdicUnit.ofCoprime3 n hn).approx k := by
    rw [h]
  simp only [ThreeAdicUnit.ofCoprime3] at hk
  have hm_lt : m < 3 ^ (k + 1) :=
    Nat.lt_of_lt_of_le (self_lt_three_pow_succ_24d m)
      (pow_le_pow_exp_24d (by decide) (Nat.add_le_add_right (Nat.le_max_left m n) 1))
  have hn_lt : n < 3 ^ (k + 1) :=
    Nat.lt_of_lt_of_le (self_lt_three_pow_succ_24d n)
      (pow_le_pow_exp_24d (by decide) (Nat.add_le_add_right (Nat.le_max_right m n) 1))
  rw [Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hn_lt] at hk
  exact hk

/-- Nontrivial Cycle `ℤ₃ˣ` Embedding Theorem:
    every iterate `T^j(n)` along a nontrivial Collatz cycle avoids `3ℤ` and therefore embeds
    canonically and injectively into the `3`-adic profinite unit group `ThreeAdicUnit`. -/
theorem nontrivial_cycle_embeds_threeAdicUnit (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, ∃ u : ThreeAdicUnit,
      ∀ k, u.approx k = (iterCollatz j n) % 3 ^ (k + 1) := by
  intro j
  have hnot3 := ((master_phase22_cycle_obstructions n p hn hp hcyc hnontriv).1 j).2.1
  exact ⟨ThreeAdicUnit.ofCoprime3 (iterCollatz j n) hnot3, fun k => rfl⟩

/-- Multiplicative identity `1 ∈ ℤ₃ˣ`. -/
def ThreeAdicUnit.one : ThreeAdicUnit :=
  ThreeAdicUnit.ofCoprime3 1 (by decide)

/-- Coherent group multiplication on `ThreeAdicUnit` (`ℤ₃ˣ`). -/
def ThreeAdicUnit.mul (x y : ThreeAdicUnit) : ThreeAdicUnit where
  approx k := (x.approx k * y.approx k) % 3 ^ (k + 1)
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unit k := by
    have hdvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
    have hx := x.unit k
    have hy := y.unit k
    have hxm : x.approx k % 3 = 1 ∨ x.approx k % 3 = 2 := by omega
    have hym : y.approx k % 3 = 1 ∨ y.approx k % 3 = 2 := by omega
    rcases hxm with h1 | h2 <;> rcases hym with h3 | h4 <;> simp [*]
  coherent k := by
    have hdvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, Nat.pow_succ 3 (k + 1)⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 3 ^ (k + 1)
          = (x.approx (k + 1) % 3 ^ (k + 1) * (y.approx (k + 1) % 3 ^ (k + 1))) % 3 ^ (k + 1) :=
              Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 3 ^ (k + 1) := by rw [x.coherent k, y.coherent k]

theorem ThreeAdicUnit.mul_assoc (x y z : ThreeAdicUnit) :
    ThreeAdicUnit.mul (ThreeAdicUnit.mul x y) z =
      ThreeAdicUnit.mul x (ThreeAdicUnit.mul y z) := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.mul]
  calc
    ((x.approx k * y.approx k) % 3 ^ (k + 1) * z.approx k) % 3 ^ (k + 1)
        = (((x.approx k * y.approx k) % 3 ^ (k + 1) % 3 ^ (k + 1)) * (z.approx k % 3 ^ (k + 1))) %
            3 ^ (k + 1) := Nat.mul_mod _ _ _
    _ = ((x.approx k * y.approx k) % 3 ^ (k + 1) * (z.approx k % 3 ^ (k + 1))) % 3 ^ (k + 1) := by
          rw [Nat.mod_mod]
    _ = ((x.approx k * y.approx k) * z.approx k) % 3 ^ (k + 1) := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * (y.approx k * z.approx k)) % 3 ^ (k + 1) := by rw [Nat.mul_assoc]
    _ = (x.approx k % 3 ^ (k + 1) * ((y.approx k * z.approx k) % 3 ^ (k + 1) % 3 ^ (k + 1))) %
          3 ^ (k + 1) := by
          rw [Nat.mod_mod]
          exact Nat.mul_mod _ _ _
    _ = (x.approx k * ((y.approx k * z.approx k) % 3 ^ (k + 1))) % 3 ^ (k + 1) :=
          (Nat.mul_mod _ _ _).symm

theorem ThreeAdicUnit.mul_comm (x y : ThreeAdicUnit) :
    ThreeAdicUnit.mul x y = ThreeAdicUnit.mul y x := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.mul, Nat.mul_comm]

theorem ThreeAdicUnit.one_mul (x : ThreeAdicUnit) :
    ThreeAdicUnit.mul ThreeAdicUnit.one x = x := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.mul, ThreeAdicUnit.one, ThreeAdicUnit.ofCoprime3]
  have h1 : (1 : Nat) < 3 ^ (k + 1) := by
    have hle := pow_le_pow_exp_24d (b := 3) (by decide) (by omega : 1 ≤ k + 1)
    omega
  rw [Nat.mod_eq_of_lt h1, Nat.one_mul, Nat.mod_eq_of_lt (x.bounded k)]

theorem ThreeAdicUnit.mul_one (x : ThreeAdicUnit) :
    ThreeAdicUnit.mul x ThreeAdicUnit.one = x := by
  rw [ThreeAdicUnit.mul_comm]
  exact ThreeAdicUnit.one_mul x

theorem ofCoprime3_mul (m n : Nat) (hm : m % 3 ≠ 0) (hn : n % 3 ≠ 0) :
    ThreeAdicUnit.ofCoprime3 (m * n) (by
      rw [Nat.mul_mod]
      have hxm : m % 3 = 1 ∨ m % 3 = 2 := by omega
      have hym : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hxm with h1 | h2 <;> rcases hym with h3 | h4 <;> simp [*]) =
      ThreeAdicUnit.mul (ThreeAdicUnit.ofCoprime3 m hm) (ThreeAdicUnit.ofCoprime3 n hn) := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.ofCoprime3, ThreeAdicUnit.mul]
  exact Nat.mul_mod m n (3 ^ (k + 1))

private theorem two_pow_mod_three_ne_zero_24d (e : Nat) : 2 ^ e % 3 ≠ 0 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h12 : 2 ^ e % 3 = 1 ∨ 2 ^ e % 3 = 2 := by omega
    rcases h12 with h1 | h2 <;> simp [*]

/-- Canonical element `2^e ∈ ℤ₃ˣ`. -/
def ThreeAdicUnit.twoPow (e : Nat) : ThreeAdicUnit :=
  ThreeAdicUnit.ofCoprime3 (2 ^ e) (two_pow_mod_three_ne_zero_24d e)

theorem twoPow_add (a b : Nat) :
    ThreeAdicUnit.twoPow (a + b) =
      ThreeAdicUnit.mul (ThreeAdicUnit.twoPow a) (ThreeAdicUnit.twoPow b) := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.twoPow, ThreeAdicUnit.ofCoprime3, ThreeAdicUnit.mul, Nat.pow_add]
  exact Nat.mul_mod (2 ^ a) (2 ^ b) (3 ^ (k + 1))

/-- Coordinate lookup on signed integer distribution vectors over `(ℤ/3^kℤ)ˣ`. -/
def vecEntry : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => vecEntry xs i

theorem vecEntry_scaleVecNat (S : Nat) (u : List Int) (i : Nat) :
    vecEntry (scaleVecNat S u) i = (S : Int) * vecEntry u i := by
  induction u generalizing i with
  | nil =>
    simp [scaleVecNat, vecEntry]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [scaleVecNat, vecEntry]
      exact ih i

theorem sumInt_scaleVecNat (S : Nat) (u : List Int) :
    sumInt (scaleVecNat S u) = (S : Int) * sumInt u := by
  induction u with
  | nil => simp [scaleVecNat, sumInt]
  | cons x xs ih =>
    simp only [scaleVecNat, sumInt, ih, Int.mul_add]

/-- Universal Kolmogorov Cylinder Consistency Theorem:
    whenever a level-`(k + steps)` distribution vector `v` projects onto a rescaled copy
    `S • u` at level `k`, every cylinder probability ratio `(project v)_i / ∑ v` agrees
    identically with `u_i / ∑ u` in exact division-free cross-multiplied arithmetic. -/
theorem profinite_kolmogorov_cylinder_eq (steps k S : Nat) (hk : 1 ≤ k)
    (v u : List Int) (hv : v.length = 2 * 3 ^ (k + steps - 1))
    (hproj : projectTowerMod3Pow steps k v = scaleVecNat S u) :
    ∀ i, vecEntry (projectTowerMod3Pow steps k v) i * sumInt u = vecEntry u i * sumInt v := by
  intro i
  have hsum := projectTowerMod3Pow_sumInt steps k v hk hv
  rw [hproj] at hsum ⊢
  rw [vecEntry_scaleVecNat, ← hsum, sumInt_scaleVecNat]
  calc
    ((S : Int) * vecEntry u i) * sumInt u = (S : Int) * (vecEntry u i * sumInt u) :=
      Int.mul_assoc _ _ _
    _ = vecEntry u i * ((S : Int) * sumInt u) := Int.mul_left_comm _ _ _

private theorem projectTowerMod3Pow_one_eq_24d (k : Nat) (v : List Int) :
    projectTowerMod3Pow 1 k v = projectMod3Pow k v := rfl

private theorem projectTowerMod3Pow_two_eq_24d (k : Nat) (v : List Int) :
    projectTowerMod3Pow 2 k v = projectMod3Pow k (projectMod3Pow (k + 1) v) := rfl

private theorem projectTowerMod3Pow_three_eq_24d (k : Nat) (v : List Int) :
    projectTowerMod3Pow 3 k v =
      projectMod3Pow k (projectMod3Pow (k + 1) (projectMod3Pow (k + 2) v)) := rfl

private theorem stationaryMod243_len_24d : stationaryMod243.length = 162 := by
  rfl

/-- Explicit Kolmogorov Cylinder Consistency along `243 → 81`. -/
theorem kolmogorov_tower_243_to_81 (i : Nat) :
    vecEntry (projectTowerMod3Pow 1 4 stationaryMod243) i * sumInt stationaryMod81 =
      vecEntry stationaryMod81 i * sumInt stationaryMod243 := by
  have hcomp :
      projectTowerMod3Pow 1 4 stationaryMod243 =
        scaleVecNat 324518553658426744797554530058241 stationaryMod81 :=
    stationary_projective_compat_243_to_81
  exact profinite_kolmogorov_cylinder_eq 1 4 324518553658426744797554530058241
    (by decide) stationaryMod243 stationaryMod81 stationaryMod243_len_24d hcomp i

/-- Explicit Kolmogorov Cylinder Consistency along `243 → 27`. -/
theorem kolmogorov_tower_243_to_27 (i : Nat) :
    vecEntry (projectTowerMod3Pow 2 3 stationaryMod243) i * sumInt stationaryMod27 =
      vecEntry stationaryMod27 i * sumInt stationaryMod243 := by
  have hcomp :
      projectTowerMod3Pow 2 3 stationaryMod243 =
        scaleVecNat 22300830269446873167754772512960987242168321 stationaryMod27 :=
    stationary_projective_compat_243_to_27
  exact profinite_kolmogorov_cylinder_eq 2 3 22300830269446873167754772512960987242168321
    (by decide) stationaryMod243 stationaryMod27 stationaryMod243_len_24d hcomp i

/-- Explicit Kolmogorov Cylinder Consistency along `243 → 9`. -/
theorem kolmogorov_tower_243_to_9 (i : Nat) :
    vecEntry (projectTowerMod3Pow 3 2 stationaryMod243) i * sumInt stationaryMod9 =
      vecEntry stationaryMod9 i * sumInt stationaryMod243 := by
  have hcomp :
      projectTowerMod3Pow 3 2 stationaryMod243 =
        scaleVecNat 92793754751168439251027608426430667914662383681 stationaryMod9 :=
    stationary_projective_compat_243_to_9
  exact profinite_kolmogorov_cylinder_eq 3 2 92793754751168439251027608426430667914662383681
    (by decide) stationaryMod243 stationaryMod9 stationaryMod243_len_24d hcomp i

end CollatzLean
