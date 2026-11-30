import CollatzLean.LorenzBorelEigenvalueRigidity
import CollatzLean.AdelicProductCarrySynthesis

namespace CollatzLean

/-!
# Phase 25C: Signed Borel Adjugate Diagonalization & Closed-Form Generalized Lucas Cocycle Laws

Extends Phase 23D (`BorelCohomologyDeterminant.lean`) and Phase 24C (`LorenzBorelEigenvalueRigidity.lean`):

1. **`IntBorelMat` & `IntBorelMat.adj`:**
   Constructs signed `2 × 2` upper-triangular Borel matrices over `ℤ` with explicit adjugate
   `M.adj = ⟨M.diag2, -M.cocycle, M.diag3⟩`, proving `mul_adj`, `adj_mul`, `adj_antihom`, and
   exact division-free eigenbasis conjugation:
   `adj(P(M)) * M * P(M) = det(P(M)) · D(M)` (`IntBorelMat.adj_eigenbasis_conjugates_to_diag`).
2. **`borelLucasU` & `BorelMat.pow_eq_lucas`:**
   Establishes the closed-form generalized Lucas sequence `U_r(d3, d2)` satisfying
   **`M.pow r = ⟨d3^r, M.cocycle * U_r(d3, d2), d2^r⟩`** unconditionally for **every** `M : BorelMat`
   and every exponent `r : ℕ`, along with the second-order characteristic recurrence
   `U_{r+2} + (d3 * d2) * U_r = (d3 + d2) * U_{r+1}` (`borelLucasU_recurrence`).
3. **`borelLucasU_coprime_six` & `repeatWord_cocycle_preserves_val2_val3`:**
   Proves `gcd(U_r(3^o, 2^e), 6) = 1` whenever `o ≥ 1, e ≥ 1, r ≥ 1`, forcing `r`-fold repetition
   `repeatWord r w` to **preserve exact `2`-adic and `3`-adic cocycle valuations**
   (`val2 C(w^r) = val2 C(w)`, `val3 C(w^r) = val3 C(w)`) while isolating the entire growth factor
   `U_r(3^o, 2^e)` cleanly in `coprime6Part C(w^r)`.
-/

/-- Signed `2 × 2` upper-triangular Borel matrix `[[diag3, cocycle], [0, diag2]]` over `ℤ`. -/
structure IntBorelMat where
  diag3 : Int
  cocycle : Int
  diag2 : Int
  deriving DecidableEq, Repr

/-- Canonical embedding `BorelMat ↪ IntBorelMat`. -/
def IntBorelMat.ofBorel (M : BorelMat) : IntBorelMat :=
  ⟨M.diag3, M.cocycle, M.diag2⟩

def IntBorelMat.id : IntBorelMat :=
  ⟨1, 0, 1⟩

def IntBorelMat.mul (A B : IntBorelMat) : IntBorelMat :=
  ⟨A.diag3 * B.diag3, A.diag3 * B.cocycle + A.cocycle * B.diag2, A.diag2 * B.diag2⟩

def IntBorelMat.scale (s : Int) (M : IntBorelMat) : IntBorelMat :=
  ⟨s * M.diag3, s * M.cocycle, s * M.diag2⟩

def IntBorelMat.det (M : IntBorelMat) : Int :=
  M.diag3 * M.diag2

def IntBorelMat.trace (M : IntBorelMat) : Int :=
  M.diag3 + M.diag2

/-- Classical `2 × 2` adjugate matrix `[[diag2, -cocycle], [0, diag3]]`. -/
def IntBorelMat.adj (M : IntBorelMat) : IntBorelMat :=
  ⟨M.diag2, -M.cocycle, M.diag3⟩

theorem IntBorelMat.ofBorel_mul (A B : BorelMat) :
    IntBorelMat.ofBorel (BorelMat.mul A B) =
      IntBorelMat.mul (IntBorelMat.ofBorel A) (IntBorelMat.ofBorel B) := by
  simp [IntBorelMat.ofBorel, BorelMat.mul, IntBorelMat.mul]

theorem IntBorelMat.mul_assoc (A B C : IntBorelMat) :
    IntBorelMat.mul (IntBorelMat.mul A B) C =
      IntBorelMat.mul A (IntBorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [IntBorelMat.mul]
  congr 1
  · exact Int.mul_assoc a3 b3 c3
  · calc
      a3 * b3 * cc + (a3 * bc + ac * b2) * c2
          = a3 * (b3 * cc) + (a3 * (bc * c2) + ac * (b2 * c2)) := by
              rw [Int.mul_assoc a3 b3 cc, Int.add_mul, Int.mul_assoc a3 bc c2, Int.mul_assoc ac b2 c2]
      _ = a3 * (b3 * cc + bc * c2) + ac * (b2 * c2) := by
            rw [Int.mul_add a3, Int.add_assoc]
  · exact Int.mul_assoc a2 b2 c2

theorem IntBorelMat.mul_adj (M : IntBorelMat) :
    IntBorelMat.mul M M.adj = IntBorelMat.scale M.det IntBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.mul, IntBorelMat.adj, IntBorelMat.scale, IntBorelMat.det, IntBorelMat.id,
    Int.mul_one, Int.mul_zero]
  congr 1
  · have hzero : d3 * -c + c * d3 = 0 := by
      rw [Int.mul_neg, Int.mul_comm c d3, Int.add_comm, Int.add_right_neg]
    exact hzero
  · exact Int.mul_comm d2 d3

theorem IntBorelMat.adj_mul (M : IntBorelMat) :
    IntBorelMat.mul M.adj M = IntBorelMat.scale M.det IntBorelMat.id := by
  rcases M with ⟨d3, c, d2⟩
  simp only [IntBorelMat.mul, IntBorelMat.adj, IntBorelMat.scale, IntBorelMat.det, IntBorelMat.id,
    Int.mul_one, Int.mul_zero]
  congr 1
  · exact Int.mul_comm d2 d3
  · rw [Int.neg_mul, Int.mul_comm c d2, Int.add_right_neg]

theorem IntBorelMat.adj_antihom (A B : IntBorelMat) :
    (IntBorelMat.mul A B).adj = IntBorelMat.mul B.adj A.adj := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [IntBorelMat.mul, IntBorelMat.adj]
  congr 1
  · exact Int.mul_comm a2 b2
  · have h : -(a3 * bc + ac * b2) = b2 * -ac + -bc * a3 := by
      rw [Int.neg_add, Int.mul_neg, Int.neg_mul, Int.mul_comm b2 ac, Int.mul_comm bc a3, Int.add_comm]
    exact h
  · exact Int.mul_comm a3 b3

private theorem intBorelMat_scale_id_mul_25c (s : Int) (X : IntBorelMat) :
    IntBorelMat.mul (IntBorelMat.scale s IntBorelMat.id) X = IntBorelMat.scale s X := by
  rcases X with ⟨x3, xc, x2⟩
  simp only [IntBorelMat.mul, IntBorelMat.scale, IntBorelMat.id, Int.mul_one, Int.mul_zero,
    Int.zero_mul, Int.add_zero]

/-- Exact Adjugate Eigenbasis Diagonalization in `M₂(ℤ)`:
    for every `M : BorelMat` with `M.diag3 ≤ M.diag2`,
    `adj(P(M)) * M * P(M) = det(P(M)) · D(M)` inside `IntBorelMat`. -/
theorem IntBorelMat.adj_eigenbasis_conjugates_to_diag (M : BorelMat) (hle : M.diag3 ≤ M.diag2) :
    IntBorelMat.mul (IntBorelMat.ofBorel M.eigenbasis).adj
        (IntBorelMat.mul (IntBorelMat.ofBorel M) (IntBorelMat.ofBorel M.eigenbasis)) =
      IntBorelMat.scale (IntBorelMat.ofBorel M.eigenbasis).det
        (IntBorelMat.ofBorel M.diagPart) := by
  have hint := congrArg IntBorelMat.ofBorel (M.intertwine_diag hle)
  rw [IntBorelMat.ofBorel_mul, IntBorelMat.ofBorel_mul] at hint
  rw [hint, ← IntBorelMat.mul_assoc, IntBorelMat.adj_mul, intBorelMat_scale_id_mul_25c]

/-- Generalized Lucas sequence `U_r(d3, d2) = ∑_{i=0}^{r-1} d3^{r-1-i} * d2^i` (`U_0 = 0`, `U_1 = 1`). -/
def borelLucasU (d3 d2 : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => d3 * borelLucasU d3 d2 r + d2 ^ r

/-- Closed-Form Borel Matrix Power Formula via `borelLucasU`:
    holds unconditionally for EVERY `M : BorelMat` and EVERY exponent `r : ℕ`. -/
theorem BorelMat.pow_eq_lucas (M : BorelMat) (r : Nat) :
    M.pow r = ⟨M.diag3 ^ r, M.cocycle * borelLucasU M.diag3 M.diag2 r, M.diag2 ^ r⟩ := by
  induction r with
  | zero =>
    simp [BorelMat.pow, BorelMat.id, borelLucasU]
  | succ r ih =>
    simp only [BorelMat.pow, ih, BorelMat.mul, borelLucasU]
    congr 1
    · rw [Nat.pow_succ, Nat.mul_comm]
    · calc
        M.diag3 * (M.cocycle * borelLucasU M.diag3 M.diag2 r) + M.cocycle * M.diag2 ^ r
            = M.cocycle * (M.diag3 * borelLucasU M.diag3 M.diag2 r) + M.cocycle * M.diag2 ^ r := by
                rw [Nat.mul_left_comm]
        _ = M.cocycle * (M.diag3 * borelLucasU M.diag3 M.diag2 r + M.diag2 ^ r) :=
              (Nat.mul_add _ _ _).symm
    · rw [Nat.pow_succ, Nat.mul_comm]

/-- Second-Order Characteristic Recurrence for `borelLucasU`:
    `U_{r + 2} + (d3 * d2) * U_r = (d3 + d2) * U_{r + 1}`. -/
theorem borelLucasU_recurrence (d3 d2 r : Nat) :
    borelLucasU d3 d2 (r + 2) + (d3 * d2) * borelLucasU d3 d2 r =
      (d3 + d2) * borelLucasU d3 d2 (r + 1) := by
  simp only [borelLucasU]
  have hmul : (d3 + d2) * (d3 * borelLucasU d3 d2 r + d2 ^ r) =
      d3 * (d3 * borelLucasU d3 d2 r + d2 ^ r) + d2 * (d3 * borelLucasU d3 d2 r + d2 ^ r) :=
    Nat.add_mul d3 d2 _
  have h1 : d2 * (d3 * borelLucasU d3 d2 r + d2 ^ r) =
      (d3 * d2) * borelLucasU d3 d2 r + d2 ^ (r + 1) := by
    rw [Nat.mul_add, ← Nat.mul_assoc d2 d3, Nat.mul_comm d2 d3,
        Nat.pow_succ, Nat.mul_comm (d2 ^ r) d2]
  rw [hmul, h1]
  omega

private theorem three_pow_mod_two_25c (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_two_of_pos_25c (k : Nat) (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  have hsp : k = (k - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem two_pow_mod_three_ne_zero_25c (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h12 : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by omega
    rcases h12 with h1 | h2 <;> simp [*]

private theorem three_pow_mod_three_of_pos_25c (k : Nat) (hk : 1 ≤ k) : 3 ^ k % 3 = 0 := by
  have hsp : k = (k - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem borelLucasU_mod_two_25c (o e m : Nat) (he : 1 ≤ e) (hm : 1 ≤ m) :
    borelLucasU (3 ^ o) (2 ^ e) m % 2 = 1 := by
  induction m with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero => simp [borelLucasU]
    | succ m' =>
      have ih_m := ihm (by omega)
      have h2ev : (2 ^ e) ^ (m' + 1) % 2 = 0 := by
        rw [← Nat.pow_mul]
        exact two_pow_mod_two_of_pos_25c (e * (m' + 1)) (Nat.mul_pos he (by omega))
      have h31 : (3 ^ o * borelLucasU (3 ^ o) (2 ^ e) (m' + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, three_pow_mod_two_25c o, ih_m]
      change (3 ^ o * borelLucasU (3 ^ o) (2 ^ e) (m' + 1) + (2 ^ e) ^ (m' + 1)) % 2 = 1
      rw [Nat.add_mod, h31, h2ev]

/-- Coprime-`6` Rigidity of `borelLucasU (3^o) (2^e) r`:
    for all `o ≥ 1, e ≥ 1, r ≥ 1`, `U_r(3^o, 2^e)` is positive, odd, and never divisible by `3`. -/
theorem borelLucasU_coprime_six (o e r : Nat) (ho : 1 ≤ o) (he : 1 ≤ e) (hr : 1 ≤ r) :
    1 ≤ borelLucasU (3 ^ o) (2 ^ e) r ∧
    borelLucasU (3 ^ o) (2 ^ e) r % 2 = 1 ∧
    borelLucasU (3 ^ o) (2 ^ e) r % 3 ≠ 0 := by
  have hmod2 := borelLucasU_mod_two_25c o e r he hr
  cases r with
  | zero => omega
  | succ r =>
    have hpow2 : (2 ^ e) ^ r % 3 ≠ 0 := by
      rw [← Nat.pow_mul]
      exact two_pow_mod_three_ne_zero_25c (e * r)
    have h3m := three_pow_mod_three_of_pos_25c o ho
    have h2pos : 1 ≤ (2 ^ e) ^ r := one_le_pow_pos (2 ^ e) r (one_le_pow_pos 2 e (by decide))
    have hmod3 : (3 ^ o * borelLucasU (3 ^ o) (2 ^ e) r + (2 ^ e) ^ r) % 3 ≠ 0 := by
      have h1 : (3 ^ o * borelLucasU (3 ^ o) (2 ^ e) r) % 3 = 0 := by
        rw [Nat.mul_mod, h3m, Nat.zero_mul, Nat.zero_mod]
      omega
    have hpos : 1 ≤ borelLucasU (3 ^ o) (2 ^ e) (r + 1) := by
      simp only [borelLucasU]
      omega
    exact ⟨hpos, hmod2, hmod3⟩

private theorem val2_mul_coprime6_25c (U m : Nat) (hU_odd : U % 2 = 1) (hm : 1 ≤ m) :
    val2 (m * U) = val2 m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → val2 (z * U) = val2 z) m ?_ hm
  intro z ih hz
  have hv1 : val2 (z * U) = if h : 0 < z * U ∧ (z * U) % 2 = 0 then val2 ((z * U) / 2) + 1 else 0 := by
    rw [val2]
  have hv2 : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
  rw [hv1, hv2]
  split
  · rename_i hzu
    have hz_ev : z % 2 = 0 := by
      have hm2 := Nat.mul_mod z U 2
      rw [hU_odd] at hm2
      omega
    have hcond : 0 < z ∧ z % 2 = 0 := ⟨hz, hz_ev⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hdiv : (z * U) / 2 = (z / 2) * U := by
      have hz_eq : z = 2 * (z / 2) := by omega
      calc
        (z * U) / 2 = (2 * (z / 2) * U) / 2 := congrArg (· / 2) (congrArg (· * U) hz_eq)
        _ = (2 * ((z / 2) * U)) / 2 := by rw [Nat.mul_assoc]
        _ = (z / 2) * U := Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv, ih (z / 2) (by omega) (by omega)]
  · rename_i hzu
    have hz_not : ¬ (0 < z ∧ z % 2 = 0) := by
      intro hc
      apply hzu
      refine ⟨Nat.mul_pos hc.1 (by omega), ?_⟩
      rw [Nat.mul_mod, hc.2, Nat.zero_mul, Nat.zero_mod]
    simp only [hz_not, ↓reduceDIte]

private theorem val3_mul_coprime3_25c (U m : Nat) (hU_pos : 1 ≤ U) (hU3 : U % 3 ≠ 0) (hm : 1 ≤ m) :
    val3 (m * U) = val3 m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → val3 (z * U) = val3 z) m ?_ hm
  intro z ih hz
  have hv1 : val3 (z * U) = if h : 0 < z * U ∧ (z * U) % 3 = 0 then val3 ((z * U) / 3) + 1 else 0 := by
    rw [val3]
  have hv2 : val3 z = if h : 0 < z ∧ z % 3 = 0 then val3 (z / 3) + 1 else 0 := by rw [val3]
  rw [hv1, hv2]
  split
  · rename_i hzu
    have hz3 : z % 3 = 0 := by
      have hm3 := Nat.mul_mod z U 3
      have h12 : U % 3 = 1 ∨ U % 3 = 2 := by omega
      rcases h12 with hU1 | hU2
      · rw [hU1] at hm3; omega
      · rw [hU2] at hm3; omega
    have hcond : 0 < z ∧ z % 3 = 0 := ⟨hz, hz3⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hdiv : (z * U) / 3 = (z / 3) * U := by
      have hz_eq : z = 3 * (z / 3) := by omega
      calc
        (z * U) / 3 = (3 * (z / 3) * U) / 3 := congrArg (· / 3) (congrArg (· * U) hz_eq)
        _ = (3 * ((z / 3) * U)) / 3 := by rw [Nat.mul_assoc]
        _ = (z / 3) * U := Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv, ih (z / 3) (by omega) (by omega)]
  · rename_i hzu
    have hz_not : ¬ (0 < z ∧ z % 3 = 0) := by
      intro hc
      apply hzu
      refine ⟨Nat.mul_pos hc.1 hU_pos, ?_⟩
      rw [Nat.mul_mod, hc.2, Nat.zero_mul, Nat.zero_mod]
    simp only [hz_not, ↓reduceDIte]

/-- Borel `{2, 3, 6^⊥}` Valuation Invariance Under `repeatWord`:
    for any word `w` with `o(w) ≥ 1`, `e(w) ≥ 1`, `C(w) ≥ 1` and any repetition `r ≥ 1`,
    repeating `w` keeps exact `2`-adic and `3`-adic cocycle valuations **identical** while
    multiplying `coprime6Part` by `borelLucasU (3 ^ o(w)) (2 ^ e(w)) r`. -/
theorem repeatWord_cocycle_preserves_val2_val3 (w : List Bool) (r : Nat)
    (ho : 1 ≤ wordOddCount w) (he : 1 ≤ wordEvenCount w) (hr : 1 ≤ r)
    (hc : 1 ≤ (wordToBorel w).cocycle) :
    val2 (wordToBorel (repeatWord r w)).cocycle = val2 (wordToBorel w).cocycle ∧
    val3 (wordToBorel (repeatWord r w)).cocycle = val3 (wordToBorel w).cocycle ∧
    coprime6Part (wordToBorel (repeatWord r w)).cocycle =
      coprime6Part (wordToBorel w).cocycle * borelLucasU (3 ^ wordOddCount w) (2 ^ wordEvenCount w) r := by
  let M := wordToBorel w
  let U := borelLucasU (3 ^ wordOddCount w) (2 ^ wordEvenCount w) r
  have hinv : M.diag3 = 3 ^ wordOddCount w ∧ M.diag2 = 2 ^ wordEvenCount w := by
    dsimp [M]
    rw [wordToBorel_eq_invariants]
    exact ⟨rfl, rfl⟩
  have hrep : (wordToBorel (repeatWord r w)).cocycle = M.cocycle * U := by
    rw [wordToBorel_repeatWord, BorelMat.pow_eq_lucas]
    dsimp [U]
    rw [hinv.1, hinv.2]
  obtain ⟨hU_pos, hU_odd, hU3⟩ := borelLucasU_coprime_six (wordOddCount w) (wordEvenCount w) r ho he hr
  have hv2 := val2_mul_coprime6_25c U M.cocycle hU_odd hc
  have hv3 := val3_mul_coprime3_25c U M.cocycle hU_pos hU3 hc
  have hprod_pos : 1 ≤ M.cocycle * U := Nat.mul_pos hc hU_pos
  have hfac1 := (adelic_two_three_factorization (M.cocycle * U) hprod_pos).1
  have hfac0 := (adelic_two_three_factorization M.cocycle hc).1
  rw [hv2, hv3] at hfac1
  have heq :
      2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle * coprime6Part (M.cocycle * U) =
        2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle * (coprime6Part M.cocycle * U) := by
    calc
      2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle * coprime6Part (M.cocycle * U)
          = M.cocycle * U := hfac1
      _ = (2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle * coprime6Part M.cocycle) * U := by rw [hfac0]
      _ = 2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle * (coprime6Part M.cocycle * U) :=
            Nat.mul_assoc _ _ _
  have hpos_mul : 0 < 2 ^ val2 M.cocycle * 3 ^ val3 M.cocycle :=
    Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) (one_le_pow_pos 3 _ (by decide))
  have hcop := Nat.eq_of_mul_eq_mul_left hpos_mul heq
  rw [hrep]
  exact ⟨hv2, hv3, hcop⟩

end CollatzLean
