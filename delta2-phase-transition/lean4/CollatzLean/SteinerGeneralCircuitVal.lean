import CollatzLean.SteinerTwoCircuitObstruction
import CollatzLean.CentillionCarrySynthesis

namespace CollatzLean

/-!
# Phase 25A: General `m`-Circuit Shift Equation, Universal Trough `v_2` Locking, & Period-Repetition Collapse

Extends Phase 24B (`SteinerTwoCircuitObstruction.lean`) from `2`-circuits to arbitrary `m`-circuit
chains `cs : List (Nat × Nat)` in `ValidCircuits cs x`:

1. **`one_circuit_trough_exact_val2` & `one_circuit_reduced_oddPart_eq`:**
   Proves for ANY valid single circuit `(a, b, x)` (even non-periodic!) that the entry trough
   dyadic valuation and carry avalanche size are locked identically:
   **`val2 (x + 1) = a`** and **`addCarries x 1 = a`**, yielding the reduced circuit equation
   **`2 ^ b * iterShortcut (a + b) x + 1 = 3 ^ a * oddPart (x + 1)`** and fall valuation
   **`val2 (3 ^ a * oddPart (x + 1) - 1) = b`** (`one_circuit_fall_exact_val2`).
2. **`circuitShiftDrift` & `m_circuit_affine_shift_eq`:**
   Constructs the exact shifted affine drift `circuitShiftDrift cs` for any `m`-circuit chain
   (`2 ^ S * (x' + 1) = 3 ^ A * (x + 1) + circuitShiftDrift cs`) and proves its exact `2`-adic
   valuation `val2 (circuitShiftDrift ((a, b) :: rest)) = a` (`circuitShiftDrift_exact_val2`).
3. **`steiner_m_circuit_exact_eq` & `m_circuit_all_troughs_exact_val2`:**
   Derives the exact `m`-circuit Diophantine equation `(2^S - 3^A) * (x + 1) = circuitShiftDrift`
   and proves **`AllTroughsExactVal2 cs x`**: **every** trough `x_i` along any valid `m`-circuit
   chain satisfies `val2 (x_i + 1) = a_i ∧ addCarries x_i 1 = a_i`.
4. **`repeatCircuits_collapses`:**
   Proves by strict monotonicity along the shifted affine recurrence that any periodic `r`-fold
   repetition `repeatCircuits r cs` collapses back to a single `cs` cycle (`iterShortcut S x = x`).
-/

private theorem pow_le_pow_exp_25a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem three_pow_mod_two_25a (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_two_of_pos_25a (k : Nat) (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  have hsp : k = (k - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem val2_mul_two_pow_odd_25a (u e : Nat) (hu : u % 2 = 1) :
    val2 (2 ^ e * u) = e := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    split <;> omega
  | succ e ih =>
    have h2pos : 0 < 2 ^ (e + 1) * u :=
      Nat.mul_pos (one_le_pow_pos 2 (e + 1) (by decide)) (by omega)
    have hev : (2 ^ (e + 1) * u) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ e) 2 u]
      omega
    have hdiv : (2 ^ (e + 1) * u) / 2 = 2 ^ e * u := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ e) 2 u]
      exact Nat.mul_div_cancel (2 ^ e * u) (by decide)
    have hv : val2 (2 ^ (e + 1) * u) = val2 ((2 ^ (e + 1) * u) / 2) + 1 := by
      rw [val2]
      split
      · rfl
      · omega
    rw [hdiv, ih] at hv
    exact hv

private theorem val2_ge_of_mul_two_pow_25a (e m : Nat) (hm : 1 ≤ m) :
    e ≤ val2 (2 ^ e * m) := by
  have hfac := two_pow_val2_mul_oddPart m hm
  have hodd : oddPart m % 2 = 1 := oddPart_odd m hm
  have heq : 2 ^ e * m = 2 ^ (e + val2 m) * oddPart m := by
    calc
      2 ^ e * m = 2 ^ e * (2 ^ val2 m * oddPart m) := by rw [hfac]
      _ = (2 ^ e * 2 ^ val2 m) * oddPart m := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (e + val2 m) * oddPart m := by rw [← Nat.pow_add]
  rw [heq, val2_mul_two_pow_odd_25a (oddPart m) (e + val2 m) hodd]
  omega

/-- Exact Local Trough Valuation & `+1`-Carry Avalanche Law:
    for ANY valid single circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`), the entry trough satisfies
    **`val2 (x + 1) = a`** and **`addCarries x 1 = a`**. -/
theorem one_circuit_trough_exact_val2 (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    val2 (x + 1) = a ∧ addCarries x 1 = a := by
  have heq := one_circuit_affine_shift_eq a b x ha hb hodd heven
  let v := val2 (x + 1)
  let u := oddPart (x + 1)
  have hfac : 2 ^ v * u = x + 1 := two_pow_val2_mul_oddPart (x + 1) (by omega)
  have hu_odd : u % 2 = 1 := oddPart_odd (x + 1) (by omega)
  have h2b_ge : 2 ≤ 2 ^ b := by
    have h1 := pow_le_pow_exp_25a (b := 2) (by decide) hb
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have h2b_sub_odd : (2 ^ b - 1) % 2 = 1 := by
    have h2b_ev := two_pow_mod_two_of_pos_25a b hb
    omega
  have hvL : a + b ≤ val2 (2 ^ (a + b) * (iterShortcut (a + b) x + 1)) :=
    val2_ge_of_mul_two_pow_25a (a + b) (iterShortcut (a + b) x + 1) (by omega)
  have hv_eq : v = a := by
    rcases Nat.lt_or_ge v a with hlt | hge
    · exfalso
      have ha_sp : a = v + (a - v) := by omega
      have hR : 3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1) =
          2 ^ v * (3 ^ a * u + 2 ^ (a - v) * (2 ^ b - 1)) := by
        calc
          3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1)
              = 3 ^ a * (2 ^ v * u) + 2 ^ (v + (a - v)) * (2 ^ b - 1) := by rw [hfac, ← ha_sp]
          _ = 2 ^ v * (3 ^ a * u) + 2 ^ v * (2 ^ (a - v) * (2 ^ b - 1)) := by
                rw [Nat.mul_left_comm (3 ^ a) (2 ^ v) u, Nat.pow_add 2 v (a - v), Nat.mul_assoc (2 ^ v)]
          _ = 2 ^ v * (3 ^ a * u + 2 ^ (a - v) * (2 ^ b - 1)) := (Nat.mul_add _ _ _).symm
      have hcof_odd : (3 ^ a * u + 2 ^ (a - v) * (2 ^ b - 1)) % 2 = 1 := by
        have h1 : (3 ^ a * u) % 2 = 1 := by rw [Nat.mul_mod, three_pow_mod_two_25a a, hu_odd]
        have h2 : (2 ^ (a - v) * (2 ^ b - 1)) % 2 = 0 := by
          rw [Nat.mul_mod, two_pow_mod_two_of_pos_25a (a - v) (by omega), Nat.zero_mul, Nat.zero_mod]
        omega
      have hvR : val2 (2 ^ (a + b) * (iterShortcut (a + b) x + 1)) = v := by
        rw [heq, hR]
        exact val2_mul_two_pow_odd_25a _ v hcof_odd
      omega
    · rcases Nat.eq_or_lt_of_le hge with h_eq | hgt
      · exact h_eq.symm
      · exfalso
        have hv_sp : v = a + (v - a) := by omega
        have hR : 3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1) =
            2 ^ a * (3 ^ a * 2 ^ (v - a) * u + (2 ^ b - 1)) := by
          calc
            3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1)
                = 3 ^ a * (2 ^ (a + (v - a)) * u) + 2 ^ a * (2 ^ b - 1) := by rw [← hfac, ← hv_sp]
            _ = 2 ^ a * (3 ^ a * 2 ^ (v - a) * u) + 2 ^ a * (2 ^ b - 1) := by
                  rw [Nat.pow_add 2 a (v - a), Nat.mul_assoc (2 ^ a),
                      Nat.mul_left_comm (3 ^ a) (2 ^ a), ← Nat.mul_assoc (3 ^ a) (2 ^ (v - a)) u]
            _ = 2 ^ a * (3 ^ a * 2 ^ (v - a) * u + (2 ^ b - 1)) := (Nat.mul_add _ _ _).symm
        have hcof_odd : (3 ^ a * 2 ^ (v - a) * u + (2 ^ b - 1)) % 2 = 1 := by
          have h1 : (3 ^ a * 2 ^ (v - a) * u) % 2 = 0 := by
            rw [Nat.mul_mod, Nat.mul_mod (3 ^ a), two_pow_mod_two_of_pos_25a (v - a) (by omega),
                Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]
          omega
        have hvR : val2 (2 ^ (a + b) * (iterShortcut (a + b) x + 1)) = a := by
          rw [heq, hR]
          exact val2_mul_two_pow_odd_25a _ a hcof_odd
        omega
  exact ⟨hv_eq, (addCarries_plus_one_eq_val2 x).trans hv_eq⟩

/-- Reduced Odd-Part Single-Circuit Identity:
    cancelling `2 ^ a` across `2 ^ a * (2 ^ b * x' + 1) = 3 ^ a * (x + 1)` yields
    **`2 ^ b * iterShortcut (a + b) x + 1 = 3 ^ a * oddPart (x + 1)`**. -/
theorem one_circuit_reduced_oddPart_eq (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ b * iterShortcut (a + b) x + 1 = 3 ^ a * oddPart (x + 1) := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add a b x] at hfall
  rw [← hfall] at hrise
  have hval := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [hval] at hfac
  have hmul : 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) =
      2 ^ a * (3 ^ a * oddPart (x + 1)) := by
    calc
      2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) = 3 ^ a * (x + 1) := hrise
      _ = 3 ^ a * (2 ^ a * oddPart (x + 1)) := congrArg (3 ^ a * ·) hfac.symm
      _ = 2 ^ a * (3 ^ a * oddPart (x + 1)) := Nat.mul_left_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_left (one_le_pow_pos 2 a (by decide)) hmul

/-- Exact Falling-Chain `v_2` Valuation Identity:
    whenever a circuit `(a, b, x)` lands on an odd exit vertex `x' = iterShortcut (a + b) x`,
    the `3`-power odd-part lift satisfies **`val2 (3 ^ a * oddPart (x + 1) - 1) = b`**. -/
theorem one_circuit_fall_exact_val2 (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext_odd : (iterShortcut (a + b) x) % 2 = 1) :
    val2 (3 ^ a * oddPart (x + 1) - 1) = b := by
  have hred := one_circuit_reduced_oddPart_eq a b x ha hb hodd heven
  have heq : 3 ^ a * oddPart (x + 1) - 1 = 2 ^ b * iterShortcut (a + b) x := by omega
  rw [heq]
  exact val2_mul_two_pow_odd_25a (iterShortcut (a + b) x) b hnext_odd

/-- Shifted `(x + 1)` cumulative drift along a circuit sequence `cs`. -/
def circuitShiftDrift : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest =>
      3 ^ totalOddCircuits rest * (2 ^ a * (2 ^ b - 1)) + 2 ^ (a + b) * circuitShiftDrift rest

/-- Exact `m`-Circuit Shifted Affine Identity:
    for ANY valid circuit chain `(cs, x)`,
    `2 ^ totalStepsCircuits cs * (iterShortcut (totalStepsCircuits cs) x + 1) =`
    `3 ^ totalOddCircuits cs * (x + 1) + circuitShiftDrift cs`. -/
theorem m_circuit_affine_shift_eq (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    2 ^ totalStepsCircuits cs * (iterShortcut (totalStepsCircuits cs) x + 1) =
      3 ^ totalOddCircuits cs * (x + 1) + circuitShiftDrift cs := by
  induction cs generalizing x with
  | nil =>
    simp [totalStepsCircuits, totalOddCircuits, circuitShiftDrift, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have ih' := ih (iterShortcut (a + b) x) hrest
    have h1 := one_circuit_affine_shift_eq a b x ha hb hodd heven
    simp only [totalStepsCircuits, totalOddCircuits, circuitShiftDrift]
    have hsplit_it :
        iterShortcut ((a + b) + totalStepsCircuits rest) x =
          iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) :=
      iterShortcut_add (a + b) (totalStepsCircuits rest) x
    rw [hsplit_it]
    calc
      2 ^ ((a + b) + totalStepsCircuits rest) *
          (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) + 1)
          = (2 ^ (a + b) * 2 ^ totalStepsCircuits rest) *
              (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) + 1) := by
              rw [Nat.pow_add]
      _ = 2 ^ (a + b) * (2 ^ totalStepsCircuits rest *
              (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) + 1)) :=
            Nat.mul_assoc _ _ _
      _ = 2 ^ (a + b) * (3 ^ totalOddCircuits rest * (iterShortcut (a + b) x + 1) +
              circuitShiftDrift rest) := by rw [ih']
      _ = 3 ^ totalOddCircuits rest * (2 ^ (a + b) * (iterShortcut (a + b) x + 1)) +
              2 ^ (a + b) * circuitShiftDrift rest := by
            rw [Nat.mul_add, Nat.mul_left_comm (2 ^ (a + b)) (3 ^ totalOddCircuits rest)]
      _ = 3 ^ totalOddCircuits rest * (3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1)) +
              2 ^ (a + b) * circuitShiftDrift rest := by rw [h1]
      _ = 3 ^ (a + totalOddCircuits rest) * (x + 1) +
              (3 ^ totalOddCircuits rest * (2 ^ a * (2 ^ b - 1)) +
                2 ^ (a + b) * circuitShiftDrift rest) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add 3 (totalOddCircuits rest) a,
                Nat.add_comm (totalOddCircuits rest) a, Nat.add_assoc]

/-- Exact `2`-Adic Valuation of `circuitShiftDrift`:
    for any nonempty chain `(a, b) :: rest` with `1 ≤ b`,
    **`val2 (circuitShiftDrift ((a, b) :: rest)) = a`**. -/
theorem circuitShiftDrift_exact_val2 (a b : Nat) (rest : List (Nat × Nat))
    (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ circuitShiftDrift ((a, b) :: rest) ∧
    val2 (circuitShiftDrift ((a, b) :: rest)) = a := by
  let u := 3 ^ totalOddCircuits rest * (2 ^ b - 1) + 2 ^ b * circuitShiftDrift rest
  have hfac : circuitShiftDrift ((a, b) :: rest) = 2 ^ a * u := by
    simp only [circuitShiftDrift, u]
    calc
      3 ^ totalOddCircuits rest * (2 ^ a * (2 ^ b - 1)) + 2 ^ (a + b) * circuitShiftDrift rest
          = 2 ^ a * (3 ^ totalOddCircuits rest * (2 ^ b - 1)) +
              (2 ^ a * 2 ^ b) * circuitShiftDrift rest := by
              rw [Nat.mul_left_comm (3 ^ totalOddCircuits rest) (2 ^ a), Nat.pow_add 2 a b]
      _ = 2 ^ a * (3 ^ totalOddCircuits rest * (2 ^ b - 1)) +
            2 ^ a * (2 ^ b * circuitShiftDrift rest) := by rw [Nat.mul_assoc]
      _ = 2 ^ a * (3 ^ totalOddCircuits rest * (2 ^ b - 1) + 2 ^ b * circuitShiftDrift rest) :=
            (Nat.mul_add _ _ _).symm
  have h2b_ev := two_pow_mod_two_of_pos_25a b hb
  have h2b_ge : 2 ≤ 2 ^ b := by
    have h1 := pow_le_pow_exp_25a (b := 2) (by decide) hb
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hu_odd : u % 2 = 1 := by
    dsimp [u]
    have h1 : (3 ^ totalOddCircuits rest * (2 ^ b - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, three_pow_mod_two_25a]
      omega
    have h2 : (2 ^ b * circuitShiftDrift rest) % 2 = 0 := by
      rw [Nat.mul_mod, h2b_ev, Nat.zero_mul, Nat.zero_mod]
    omega
  have hpos : 1 ≤ circuitShiftDrift ((a, b) :: rest) := by
    rw [hfac]
    exact Nat.mul_pos (one_le_pow_pos 2 a (by decide)) (by omega)
  refine ⟨hpos, ?_⟩
  rw [hfac]
  exact val2_mul_two_pow_odd_25a u a hu_odd

private theorem val2_mul_odd_eq_25a (K z : Nat) (hK : K % 2 = 1) (hz : 1 ≤ z) :
    val2 (K * z) = val2 z := by
  have hfac := two_pow_val2_mul_oddPart z hz
  have hodd : oddPart z % 2 = 1 := oddPart_odd z hz
  have hprod_odd : (K * oddPart z) % 2 = 1 := by
    rw [Nat.mul_mod, hK, hodd]
  have heq : K * z = 2 ^ val2 z * (K * oddPart z) := by
    calc
      K * z = K * (2 ^ val2 z * oddPart z) := by rw [hfac]
      _ = 2 ^ val2 z * (K * oddPart z) := Nat.mul_left_comm _ _ _
  rw [heq]
  exact val2_mul_two_pow_odd_25a (K * oddPart z) (val2 z) hprod_odd

/-- Steiner General `m`-Circuit Exact Diophantine Equation & Starting Trough `v_2` Lock:
    every closed cycle `(a, b) :: rest` at `x` satisfies `3^A < 2^S`,
    `(2^S - 3^A) * (x + 1) = circuitShiftDrift ((a, b) :: rest)`, and **`val2 (x + 1) = a`**. -/
theorem steiner_m_circuit_exact_eq (a b : Nat) (rest : List (Nat × Nat)) (x : Nat)
    (hx : 1 ≤ x) (hv : ValidCircuits ((a, b) :: rest) x)
    (hcyc : iterShortcut (totalStepsCircuits ((a, b) :: rest)) x = x) :
    3 ^ totalOddCircuits ((a, b) :: rest) < 2 ^ totalStepsCircuits ((a, b) :: rest) ∧
    (2 ^ totalStepsCircuits ((a, b) :: rest) - 3 ^ totalOddCircuits ((a, b) :: rest)) * (x + 1) =
      circuitShiftDrift ((a, b) :: rest) ∧
    val2 (x + 1) = a := by
  have haff := m_circuit_affine_shift_eq ((a, b) :: rest) x hv
  rw [hcyc] at haff
  obtain ⟨ha, hb, _⟩ := hv
  obtain ⟨hdrift_pos, hdrift_v2⟩ := circuitShiftDrift_exact_val2 a b rest ha hb
  have hlt_mul :
      3 ^ totalOddCircuits ((a, b) :: rest) * (x + 1) <
        2 ^ totalStepsCircuits ((a, b) :: rest) * (x + 1) := by
    omega
  have hratio := Nat.lt_of_mul_lt_mul_right hlt_mul
  have heq :
      (2 ^ totalStepsCircuits ((a, b) :: rest) - 3 ^ totalOddCircuits ((a, b) :: rest)) * (x + 1) =
        circuitShiftDrift ((a, b) :: rest) := by
    rw [Nat.sub_mul]
    omega
  have hS_pos : 1 ≤ totalStepsCircuits ((a, b) :: rest) := by
    simp only [totalStepsCircuits]
    omega
  have hK_odd :
      (2 ^ totalStepsCircuits ((a, b) :: rest) - 3 ^ totalOddCircuits ((a, b) :: rest)) % 2 = 1 := by
    have h2ev := two_pow_mod_two_of_pos_25a (totalStepsCircuits ((a, b) :: rest)) hS_pos
    have h3od := three_pow_mod_two_25a (totalOddCircuits ((a, b) :: rest))
    omega
  have hvL := val2_mul_odd_eq_25a _ (x + 1) hK_odd (by omega)
  rw [heq, hdrift_v2] at hvL
  exact ⟨hratio, heq, hvL.symm⟩

/-- Universal property asserting every trough vertex `x_i` along circuit chain `cs`
    satisfies exact dyadic valuation and `+1`-carry locking `val2 (x_i + 1) = a_i ∧ addCarries x_i 1 = a_i`. -/
def AllTroughsExactVal2 : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (a, b) :: rest, x =>
      (val2 (x + 1) = a ∧ addCarries x 1 = a) ∧
      AllTroughsExactVal2 rest (iterShortcut (a + b) x)

/-- Universal `m`-Circuit Trough Valuation Locking Theorem:
    EVERY trough vertex along ANY valid circuit chain `(cs, x)` has exact `2`-adic valuation
    and `+1`-carry avalanche size equal to its rising-step exponent `a_i`. -/
theorem m_circuit_all_troughs_exact_val2 (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) :
    AllTroughsExactVal2 cs x := by
  induction cs generalizing x with
  | nil => trivial
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    exact ⟨one_circuit_trough_exact_val2 a b x ha hb hodd heven, ih (iterShortcut (a + b) x) hrest⟩

/-- `r`-fold repetition of a circuit chain `cs`. -/
def repeatCircuits : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | r + 1, cs => cs ++ repeatCircuits r cs

private theorem totalStepsCircuits_append_25a (cs1 cs2 : List (Nat × Nat)) :
    totalStepsCircuits (cs1 ++ cs2) = totalStepsCircuits cs1 + totalStepsCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalStepsCircuits, ih, Nat.add_assoc]

private theorem validCircuits_append_25a (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs1 ++ cs2) x ↔
      ValidCircuits cs1 x ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil => simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits, iterShortcut_add]
    have hih := ih (iterShortcut b (iterShortcut a x))
    constructor
    · intro ⟨ha, hb, hodd, heven, hrest⟩
      obtain ⟨hv1, hv2⟩ := hih.mp hrest
      exact ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩
    · intro ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩
      exact ⟨ha, hb, hodd, heven, hih.mpr ⟨hv1, hv2⟩⟩

private theorem totalStepsCircuits_repeat_25a (r : Nat) (cs : List (Nat × Nat)) :
    totalStepsCircuits (repeatCircuits r cs) = r * totalStepsCircuits cs := by
  induction r with
  | zero => simp [repeatCircuits, totalStepsCircuits]
  | succ r ih =>
    simp only [repeatCircuits, totalStepsCircuits_append_25a, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem valid_at_repeat_stage_25a :
    ∀ (r j : Nat) (cs : List (Nat × Nat)) (x : Nat),
      j < r → ValidCircuits (repeatCircuits r cs) x →
      ValidCircuits cs (iterShortcut (j * totalStepsCircuits cs) x) := by
  intro r
  induction r with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro j cs x hj hv
    simp only [repeatCircuits, validCircuits_append_25a] at hv
    cases j with
    | zero =>
      simp only [Nat.zero_mul, iterShortcut]
      exact hv.1
    | succ j =>
      have hsp : (j + 1) * totalStepsCircuits cs =
          totalStepsCircuits cs + j * totalStepsCircuits cs := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hsp, iterShortcut_add]
      exact ih j cs (iterShortcut (totalStepsCircuits cs) x) (by omega) hv.2

/-- Periodic Circuit-Repetition Collapse Theorem:
    if an `r`-fold repeated circuit chain `repeatCircuits r cs` (`1 ≤ r`, `cs ≠ []`) forms
    a closed cycle at `x ≥ 1`, then the orbit already closes after a **single** period `cs`:
    **`ValidCircuits cs x ∧ iterShortcut (totalStepsCircuits cs) x = x`**. -/
theorem repeatCircuits_collapses (r : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hr : 1 ≤ r) (_hne : cs ≠ []) (_hx : 1 ≤ x)
    (hv : ValidCircuits (repeatCircuits r cs) x)
    (hcyc : iterShortcut (totalStepsCircuits (repeatCircuits r cs)) x = x) :
    ValidCircuits cs x ∧ iterShortcut (totalStepsCircuits cs) x = x := by
  have hv0 : ValidCircuits cs x := by
    have h := valid_at_repeat_stage_25a r 0 cs x hr hv
    simpa [iterShortcut] using h
  let S := totalStepsCircuits cs
  let A := totalOddCircuits cs
  let R := circuitShiftDrift cs
  let z : Nat → Nat := fun j => iterShortcut (j * S) x
  have hstep : ∀ j, j < r → 2 ^ S * (z (j + 1) + 1) = 3 ^ A * (z j + 1) + R := by
    intro j hj
    have hvj := valid_at_repeat_stage_25a r j cs x hj hv
    have haff := m_circuit_affine_shift_eq cs (z j) hvj
    have hzj1 : iterShortcut S (z j) = z (j + 1) := by
      dsimp [z]
      rw [← iterShortcut_add]
      congr 1
      rw [Nat.add_mul, Nat.one_mul]
    rw [hzj1] at haff
    exact haff
  have hz0 : z 0 = x := by simp [z, iterShortcut]
  have hzr : z r = x := by
    dsimp [z, S]
    rw [← totalStepsCircuits_repeat_25a r cs]
    exact hcyc
  have h2S_pos : 0 < 2 ^ S := one_le_pow_pos 2 S (by decide)
  have h3A_pos : 0 < 3 ^ A := one_le_pow_pos 3 A (by decide)
  have hmono_inc :
      z 0 < z 1 → ∀ j, j < r → z j < z (j + 1) := by
    intro h01 j hj
    induction j with
    | zero => exact h01
    | succ j ih =>
      have h_prev := ih (by omega)
      have he1 := hstep j (by omega)
      have he2 := hstep (j + 1) hj
      have hltQ : 3 ^ A * (z j + 1) < 3 ^ A * (z (j + 1) + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) h3A_pos
      have hltP : 2 ^ S * (z (j + 1) + 1) < 2 ^ S * (z (j + 1 + 1) + 1) := by
        rw [he1, he2]
        omega
      have hsucc := Nat.lt_of_mul_lt_mul_left hltP
      have h12 : j + 1 + 1 = j + 2 := by omega
      rw [← h12]
      omega
  have hmono_dec :
      z 1 < z 0 → ∀ j, j < r → z (j + 1) < z j := by
    intro h10 j hj
    induction j with
    | zero => exact h10
    | succ j ih =>
      have h_prev := ih (by omega)
      have he1 := hstep j (by omega)
      have he2 := hstep (j + 1) hj
      have hltQ : 3 ^ A * (z (j + 1) + 1) < 3 ^ A * (z j + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) h3A_pos
      have hltP : 2 ^ S * (z (j + 1 + 1) + 1) < 2 ^ S * (z (j + 1) + 1) := by
        rw [he1, he2]
        omega
      have hsucc := Nat.lt_of_mul_lt_mul_left hltP
      have h12 : j + 1 + 1 = j + 2 := by omega
      rw [← h12]
      omega
  have hz1_eq : z 1 = z 0 := by
    rcases Nat.lt_or_ge (z 0) (z 1) with hlt | hge
    · exfalso
      have hchain : ∀ m, m ≤ r → 1 ≤ m → z 0 < z m := by
        intro m hm hm1
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => exact hlt
          | succ m' =>
            have h1 := ihm (by omega) (by omega)
            have h2 := hmono_inc hlt (m' + 1) (by omega)
            omega
      have hbad := hchain r (Nat.le_refl r) hr
      rw [hz0, hzr] at hbad
      exact Nat.lt_irrefl x hbad
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · exact heq
      · exfalso
        have hchain : ∀ m, m ≤ r → 1 ≤ m → z m < z 0 := by
          intro m hm hm1
          induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => exact hgt
            | succ m' =>
              have h1 := ihm (by omega) (by omega)
              have h2 := hmono_dec hgt (m' + 1) (by omega)
              omega
        have hbad := hchain r (Nat.le_refl r) hr
        rw [hz0, hzr] at hbad
        exact Nat.lt_irrefl x hbad
  have hz1_val : z 1 = iterShortcut (totalStepsCircuits cs) x := by
    dsimp [z, S]
    rw [Nat.one_mul]
  rw [hz0, hz1_val] at hz1_eq
  exact ⟨hv0, hz1_eq⟩

end CollatzLean
