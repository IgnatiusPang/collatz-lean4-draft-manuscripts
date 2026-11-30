import CollatzLean.LorenzCycle
import CollatzLean.ModThreeMarkov

namespace CollatzLean

/-- Upper-triangular `2 × 2` Borel matrix in `M₂(ℕ) ∩ B(ℚ)`:
    `[[diag3, cocycle], [0, diag2]]`. -/
structure BorelMat where
  diag3 : Nat
  cocycle : Nat
  diag2 : Nat
deriving DecidableEq, Repr

def BorelMat.id : BorelMat :=
  ⟨1, 0, 1⟩

def BorelMat.mul (A B : BorelMat) : BorelMat :=
  ⟨A.diag3 * B.diag3, A.diag3 * B.cocycle + A.cocycle * B.diag2, A.diag2 * B.diag2⟩

def BorelMat.actVec (M : BorelMat) (v : Nat × Nat) : Nat × Nat :=
  (M.diag3 * v.1 + M.cocycle * v.2, M.diag2 * v.2)

theorem BorelMat.mul_id (A : BorelMat) : BorelMat.mul A BorelMat.id = A := by
  rcases A with ⟨a3, ac, a2⟩
  simp [BorelMat.mul, BorelMat.id]

theorem BorelMat.id_mul (A : BorelMat) : BorelMat.mul BorelMat.id A = A := by
  rcases A with ⟨a3, ac, a2⟩
  simp [BorelMat.mul, BorelMat.id]

/-- Non-abelian 1-cocycle law satisfied by the upper-right Collatz drift entry. -/
theorem BorelMat.cocycle_law (A B : BorelMat) :
    (BorelMat.mul A B).cocycle = A.diag3 * B.cocycle + A.cocycle * B.diag2 :=
  rfl

theorem BorelMat.mul_assoc (A B C : BorelMat) :
    BorelMat.mul (BorelMat.mul A B) C = BorelMat.mul A (BorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [BorelMat.mul]
  congr 1
  · exact Nat.mul_assoc a3 b3 c3
  · calc
      (a3 * b3) * cc + (a3 * bc + ac * b2) * c2
          = a3 * (b3 * cc) + (a3 * (bc * c2) + ac * (b2 * c2)) := by
              rw [Nat.mul_assoc a3 b3 cc, Nat.add_mul, Nat.mul_assoc a3 bc c2,
                  Nat.mul_assoc ac b2 c2]
      _ = a3 * (b3 * cc + bc * c2) + ac * (b2 * c2) := by
              rw [Nat.mul_add a3 (b3 * cc) (bc * c2), Nat.add_assoc]
  · exact Nat.mul_assoc a2 b2 c2

theorem BorelMat.actVec_mul (A B : BorelMat) (v : Nat × Nat) :
    BorelMat.actVec (BorelMat.mul A B) v = BorelMat.actVec A (BorelMat.actVec B v) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases v with ⟨x, y⟩
  simp only [BorelMat.mul, BorelMat.actVec]
  congr 1
  · calc
      (a3 * b3) * x + (a3 * bc + ac * b2) * y
          = a3 * (b3 * x) + (a3 * (bc * y) + ac * (b2 * y)) := by
              rw [Nat.mul_assoc a3 b3 x, Nat.add_mul, Nat.mul_assoc a3 bc y,
                  Nat.mul_assoc ac b2 y]
      _ = a3 * (b3 * x + bc * y) + ac * (b2 * y) := by
              rw [Nat.mul_add a3 (b3 * x) (bc * y), Nat.add_assoc]
  · exact Nat.mul_assoc a2 b2 y

/-- Generator matrices in `B(ℚ) ∩ M₂(ℕ)`: odd (`3x+1`) vs even (`x/2` cleared of denominators). -/
def branchBorel (b : Bool) : BorelMat :=
  if b then ⟨3, 1, 1⟩ else ⟨1, 0, 2⟩

def wordToBorel : List Bool → BorelMat
  | [] => BorelMat.id
  | b :: bs => BorelMat.mul (branchBorel b) (wordToBorel bs)

/-- Functorial homomorphism from symbolic parity words to the Borel matrix monoid. -/
theorem wordToBorel_append (w1 w2 : List Bool) :
    wordToBorel (w1 ++ w2) = BorelMat.mul (wordToBorel w1) (wordToBorel w2) := by
  induction w1 with
  | nil =>
    simp [wordToBorel, BorelMat.id_mul]
  | cons b bs ih =>
    simp only [List.cons_append, wordToBorel, ih, BorelMat.mul_assoc]

/-- Symbolic ↔ Cohomological Bridge: `wordToBorel w` packs `(3^{o(w)}, C(w), 2^{e(w)})`. -/
theorem wordToBorel_eq_invariants (w : List Bool) :
    wordToBorel w = ⟨3 ^ wordOddCount w, wordDrift w, 2 ^ wordEvenCount w⟩ := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [wordToBorel, branchBorel, Bool.false_eq_true, ↓reduceIte,
          wordOddCount, wordDrift, wordEvenCount, ih, BorelMat.mul]
      simp [Nat.pow_succ, Nat.mul_comm 2 (2 ^ wordEvenCount bs)]
    · simp only [wordToBorel, branchBorel, ↓reduceIte,
          wordOddCount, wordDrift, wordEvenCount, ih, BorelMat.mul]
      simp only [Nat.one_mul]
      congr 1
      rw [Nat.pow_succ, Nat.mul_comm 3]

/-- Matrix Representation ↔ Rational Branch Dynamics Bridge. -/
theorem wordToBorel_actVec_eq_applyWord (w : List Bool) (v : Nat × Nat) :
    BorelMat.actVec (wordToBorel w) v = applyWord w v := by
  rw [wordToBorel_eq_invariants, applyWord_formula]
  rfl

/-- Automorphic/Borel ↔ Integer Collatz Bridge:
    acting on `(n, 1)` computes `(2^{e_k} T^k(n), 2^{e_k})`. -/
theorem borel_projective_collatz_orbit (k n : Nat) :
    BorelMat.actVec (wordToBorel (orbitWord k n)) (n, 1) =
      (2 ^ evenSteps k n * iterCollatz k n, 2 ^ evenSteps k n) := by
  obtain ⟨he, ho, hc⟩ := orbitWord_counts k n
  rw [wordToBorel_eq_invariants, he, ho, hc]
  simp only [BorelMat.actVec, Nat.mul_one]
  rw [bohm_sontacchi_identity k n]

/-- Topological Lorenz Knot ↔ Borel Eigenvector Bridge:
    every shrinking parity word's rational Lorenz knot is an exact `2^{e(w)}`-eigenvector of `wordToBorel w`. -/
theorem lorenz_knot_is_borel_eigenvector (w : List Bool)
    (hratio : 3 ^ wordOddCount w < 2 ^ wordEvenCount w) :
    BorelMat.actVec (wordToBorel w) (lorenzPoint w) =
      (2 ^ wordEvenCount w * (lorenzPoint w).1,
       2 ^ wordEvenCount w * (lorenzPoint w).2) := by
  rw [wordToBorel_eq_invariants]
  simp only [BorelMat.actVec, lorenzPoint]
  let C := wordDrift w
  let E := 2 ^ wordEvenCount w
  let O := 3 ^ wordOddCount w
  let D := E - O
  have hsplit : O + D = E := by omega
  congr 1
  calc
    O * C + C * D = C * O + C * D := by rw [Nat.mul_comm O C]
    _ = C * (O + D) := by rw [← Nat.mul_add]
    _ = C * E := by rw [hsplit]
    _ = E * C := by rw [Nat.mul_comm C E]

/-- Diophantine Cycle ↔ Integral Lattice Eigenvector Bridge:
    `n` belongs to a positive Collatz `p`-cycle iff `(n, 1)` is a `2^{e_p}`-eigenvector of `wordToBorel (orbitWord p n)`. -/
theorem integer_cycle_iff_borel_lattice_eigenvector (n p : Nat) :
    iterCollatz p n = n ↔
      BorelMat.actVec (wordToBorel (orbitWord p n)) (n, 1) =
        (2 ^ evenSteps p n * n, 2 ^ evenSteps p n) := by
  rw [borel_projective_collatz_orbit p n]
  have hpos : 0 < 2 ^ evenSteps p n := Nat.pow_pos (by omega)
  constructor
  · intro hcyc
    rw [hcyc]
  · intro hvec
    have h1 : 2 ^ evenSteps p n * iterCollatz p n = 2 ^ evenSteps p n * n :=
      congrArg Prod.fst hvec
    exact Nat.eq_of_mul_eq_mul_left hpos h1

/-- Borel Representation ↔ Tao 3-Adic Memory-Loss Bridge:
    once `m ≤ o_k(n)`, the upper coordinate of `wordToBorel (orbitWord k n) · (n, 1)` modulo `3^m`
    collapses onto the 1-cocycle entry `cocycle mod 3^m`. -/
theorem borel_mod_three_eigenvalue_annihilation (m k n : Nat) (hm : m ≤ oddSteps k n) :
    ((BorelMat.actVec (wordToBorel (orbitWord k n)) (n, 1)).1) % 3 ^ m =
      (wordToBorel (orbitWord k n)).cocycle % 3 ^ m := by
  obtain ⟨_, _, hc⟩ := orbitWord_counts k n
  rw [borel_projective_collatz_orbit k n, wordToBorel_eq_invariants]
  dsimp only
  rw [hc]
  exact tao_memory_loss_mod_three_pow m k n hm

end CollatzLean
