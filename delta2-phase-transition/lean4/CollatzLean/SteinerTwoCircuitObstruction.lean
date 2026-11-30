import CollatzLean.SuperConvergentCentillion
import CollatzLean.CycleCarryLaw

namespace CollatzLean

/-!
# Phase 24B: Exact `2`-Circuit Diophantine Law, Exact `v_2(x₁ + 1) = a₁`, Symmetry Collapse, & Centillion Bounds

Establishes exact structural rigidity for any closed `2`-circuit Collatz cycle `[(a₁, b₁), (a₂, b₂)]`
starting at `x₁`:

1. **`one_circuit_affine_shift_eq`:**
   Translates Steiner's `1`-circuit relation into shifted `(x + 1)` form:
   `2 ^ (a + b) * (x' + 1) = 3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1)`.
2. **`steiner_two_circuit_exact_eq` & `two_circuit_rhs_odd_factor`:**
   Eliminates `x₂` to derive the exact Diophantine equation:
   `(2 ^ (a₁ + b₁ + a₂ + b₂) - 3 ^ (a₁ + a₂)) * (x₁ + 1) = 2 ^ a₁ * (3 ^ a₂ * (2 ^ b₁ - 1) + 2 ^ (b₁ + a₂) * (2 ^ b₂ - 1))`
   where the parenthesized cofactor is provably odd.
3. **`two_circuit_exact_val2`:**
   Proves unconditionally via `2`-adic valuation locking:
   **`val2 (x₁ + 1) = a₁`** and **`val2 (x₂ + 1) = a₂`**.
4. **`two_circuit_symmetric_collapses`:**
   Proves that any symmetric `2`-circuit cycle `(a, b), (a, b)` collapses immediately to a `1`-circuit
   cycle `iterShortcut (a + b) x₁ = x₁` (hence impossible nontrivially!).
5. **`two_circuit_centillion_bound`:**
   Upgrades `BakerSteiner`'s `2`-circuit bound from `33,605` to the Phase 23 Centillion scale
   (`a₁ + a₂ ≥ 1.912e303`, `2 * (a₁ + a₂) + b₁ + b₂ ≥ 4.942e303`).
-/

private theorem pow_le_pow_exp_24b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

/-- Shifted `(x + 1)` single-circuit identity:
    `2 ^ (a + b) * (iterShortcut (a + b) x + 1) = 3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1)`. -/
theorem one_circuit_affine_shift_eq (a b x : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * (iterShortcut (a + b) x + 1) =
      3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1) := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add a b x] at hfall
  rw [← hfall] at hrise
  have h1c : 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a
          = (2 ^ a * 2 ^ b) * iterShortcut (a + b) x + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have h2b_pos : 1 ≤ 2 ^ b := one_le_pow_pos 2 b (by decide)
  have hsplit_2 : 2 ^ (a + b) = 2 ^ a + 2 ^ a * (2 ^ b - 1) := by
    calc
      2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
      _ = 2 ^ a * (1 + (2 ^ b - 1)) := by rw [Nat.add_sub_cancel' h2b_pos]
      _ = 2 ^ a + 2 ^ a * (2 ^ b - 1) := by rw [Nat.mul_add, Nat.mul_one]
  calc
    2 ^ (a + b) * (iterShortcut (a + b) x + 1)
        = 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ (a + b) := by rw [Nat.mul_add, Nat.mul_one]
    _ = 2 ^ (a + b) * iterShortcut (a + b) x + (2 ^ a + 2 ^ a * (2 ^ b - 1)) := by rw [hsplit_2]
    _ = (2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a) + 2 ^ a * (2 ^ b - 1) := by
          rw [Nat.add_assoc]
    _ = 3 ^ a * (x + 1) + 2 ^ a * (2 ^ b - 1) := by rw [h1c]

private theorem two_circuit_mul_eq_24b (a1 b1 a2 b2 x1 : Nat)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) x1 = x1) :
    2 ^ (a1 + b1 + a2 + b2) * (x1 + 1) =
      3 ^ (a1 + a2) * (x1 + 1) +
        2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by
  simp only [ValidCircuits] at hv
  obtain ⟨ha1, hb1, hodd1, heven1, ha2, hb2, hodd2, heven2, _⟩ := hv
  let x2 := iterShortcut (a1 + b1) x1
  have hx1_ret : iterShortcut (a2 + b2) x2 = x1 := by
    have ht : totalStepsCircuits [(a1, b1), (a2, b2)] = (a1 + b1) + (a2 + b2) := by
      simp [totalStepsCircuits]
    rw [ht, iterShortcut_add] at hcyc
    exact hcyc
  have heq1 := one_circuit_affine_shift_eq a1 b1 x1 ha1 hb1 hodd1 heven1
  have heq2 := one_circuit_affine_shift_eq a2 b2 x2 ha2 hb2 hodd2 heven2
  rw [hx1_ret] at heq2
  have hterm :
      3 ^ a2 * (2 ^ a1 * (2 ^ b1 - 1)) + 2 ^ (a1 + b1) * (2 ^ a2 * (2 ^ b2 - 1)) =
        2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by
    calc
      3 ^ a2 * (2 ^ a1 * (2 ^ b1 - 1)) + 2 ^ (a1 + b1) * (2 ^ a2 * (2 ^ b2 - 1))
          = 2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1)) +
              (2 ^ a1 * 2 ^ b1) * (2 ^ a2 * (2 ^ b2 - 1)) := by
              rw [Nat.mul_left_comm (3 ^ a2) (2 ^ a1), Nat.pow_add 2 a1 b1]
      _ = 2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1)) + 2 ^ a1 * (2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by
            rw [Nat.mul_assoc (2 ^ a1) (2 ^ b1), ← Nat.mul_assoc (2 ^ b1) (2 ^ a2),
                ← Nat.pow_add 2 b1 a2]
      _ = 2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) :=
            (Nat.mul_add _ _ _).symm
  calc
    2 ^ (a1 + b1 + a2 + b2) * (x1 + 1)
        = (2 ^ (a1 + b1) * 2 ^ (a2 + b2)) * (x1 + 1) := by
            have hexp : a1 + b1 + a2 + b2 = (a1 + b1) + (a2 + b2) := by omega
            rw [hexp, Nat.pow_add]
    _ = 2 ^ (a1 + b1) * (2 ^ (a2 + b2) * (x1 + 1)) := Nat.mul_assoc _ _ _
    _ = 2 ^ (a1 + b1) * (3 ^ a2 * (x2 + 1) + 2 ^ a2 * (2 ^ b2 - 1)) := by rw [heq2]
    _ = 3 ^ a2 * (2 ^ (a1 + b1) * (x2 + 1)) + 2 ^ (a1 + b1) * (2 ^ a2 * (2 ^ b2 - 1)) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
    _ = 3 ^ a2 * (3 ^ a1 * (x1 + 1) + 2 ^ a1 * (2 ^ b1 - 1)) +
          2 ^ (a1 + b1) * (2 ^ a2 * (2 ^ b2 - 1)) := by rw [heq1]
    _ = 3 ^ (a1 + a2) * (x1 + 1) +
          (3 ^ a2 * (2 ^ a1 * (2 ^ b1 - 1)) + 2 ^ (a1 + b1) * (2 ^ a2 * (2 ^ b2 - 1))) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add 3 a2 a1, Nat.add_comm a2 a1, Nat.add_assoc]
    _ = 3 ^ (a1 + a2) * (x1 + 1) +
          2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by rw [hterm]

/-- Steiner Two-Circuit Exact Diophantine Equation:
    eliminating the intermediate minimum/maximum vertex `x₂` from `ValidCircuits [(a₁, b₁), (a₂, b₂)] x₁`
    gives `3 ^ (a₁ + a₂) < 2 ^ (a₁ + b₁ + a₂ + b₂)` and the exact odd-cofactor identity
    `(2 ^ (a₁ + b₁ + a₂ + b₂) - 3 ^ (a₁ + a₂)) * (x₁ + 1) = 2 ^ a₁ * (3 ^ a₂ * (2 ^ b₁ - 1) + 2 ^ (b₁ + a₂) * (2 ^ b₂ - 1))`. -/
theorem steiner_two_circuit_exact_eq (a1 b1 a2 b2 x1 : Nat)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x1)
    (_hx1 : 1 ≤ x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) x1 = x1) :
    3 ^ (a1 + a2) < 2 ^ (a1 + b1 + a2 + b2) ∧
    (2 ^ (a1 + b1 + a2 + b2) - 3 ^ (a1 + a2)) * (x1 + 1) =
      2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by
  have heq := two_circuit_mul_eq_24b a1 b1 a2 b2 x1 hv hcyc
  simp only [ValidCircuits] at hv
  obtain ⟨ha1, hb1, _, _, ha2, hb2, _, _, _⟩ := hv
  have h2b1 : 2 ≤ 2 ^ b1 := by
    have hb := pow_le_pow_exp_24b (b := 2) (by decide) hb1
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hrhs_pos : 0 < 2 ^ a1 * (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) := by
    have h1 : 1 ≤ 2 ^ a1 := one_le_pow_pos 2 a1 (by decide)
    have h2 : 1 ≤ 3 ^ a2 := one_le_pow_pos 3 a2 (by decide)
    have h3 : 1 ≤ 2 ^ b1 - 1 := by omega
    have h32 : 1 ≤ 3 ^ a2 * (2 ^ b1 - 1) := Nat.mul_pos h2 h3
    exact Nat.mul_pos h1 (by omega)
  have hlt_mul : 3 ^ (a1 + a2) * (x1 + 1) < 2 ^ (a1 + b1 + a2 + b2) * (x1 + 1) := by
    omega
  have hratio : 3 ^ (a1 + a2) < 2 ^ (a1 + b1 + a2 + b2) :=
    Nat.lt_of_mul_lt_mul_right hlt_mul
  refine ⟨hratio, ?_⟩
  rw [Nat.sub_mul]
  omega

/-- The right-hand cofactor of `steiner_two_circuit_exact_eq` is universally odd. -/
theorem two_circuit_rhs_odd_factor (b1 a2 b2 : Nat) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (_hb2 : 1 ≤ b2) :
    (3 ^ a2 * (2 ^ b1 - 1) + 2 ^ (b1 + a2) * (2 ^ b2 - 1)) % 2 = 1 := by
  have h3_odd : ∀ k, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2b1_ev : 2 ^ b1 % 2 = 0 := by
    have hsp : b1 = (b1 - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]; omega
  have h2b1_ge : 2 ≤ 2 ^ b1 := by
    have h1 := pow_le_pow_exp_24b (b := 2) (by decide) hb1
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have h2b1_odd : (2 ^ b1 - 1) % 2 = 1 := by omega
  have h2ba_ev : 2 ^ (b1 + a2) % 2 = 0 := by
    have hsp : b1 + a2 = (b1 + a2 - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]; omega
  have hp1 : (3 ^ a2 * (2 ^ b1 - 1)) % 2 = 1 := by
    rw [Nat.mul_mod, h3_odd a2, h2b1_odd]
  have hp2 : (2 ^ (b1 + a2) * (2 ^ b2 - 1)) % 2 = 0 := by
    rw [Nat.mul_mod, h2ba_ev, Nat.zero_mul, Nat.zero_mod]
  omega

private theorem val2_mul_two_pow_odd_24b (u e : Nat) (hu : u % 2 = 1) :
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

private theorem val2_mul_odd_eq_24b (K z : Nat) (hK : K % 2 = 1) (hz : 1 ≤ z) :
    val2 (K * z) = val2 z := by
  have hfac := two_pow_val2_mul_oddPart z hz
  have hodd : (oddPart z) % 2 = 1 := oddPart_odd z hz
  have hprod_odd : (K * oddPart z) % 2 = 1 := by
    rw [Nat.mul_mod, hK, hodd]
  have heq : K * z = 2 ^ val2 z * (K * oddPart z) := by
    calc
      K * z = K * (2 ^ val2 z * oddPart z) := by rw [hfac]
      _ = 2 ^ val2 z * (K * oddPart z) := Nat.mul_left_comm _ _ _
  rw [heq]
  exact val2_mul_two_pow_odd_24b (K * oddPart z) (val2 z) hprod_odd

private theorem valid_two_circuit_rotate_24b (a1 b1 a2 b2 x1 : Nat)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) x1 = x1) :
    ValidCircuits [(a2, b2), (a1, b1)] (iterShortcut (a1 + b1) x1) ∧
    iterShortcut (totalStepsCircuits [(a2, b2), (a1, b1)]) (iterShortcut (a1 + b1) x1) =
      iterShortcut (a1 + b1) x1 := by
  simp only [ValidCircuits] at hv ⊢
  obtain ⟨ha1, hb1, hodd1, heven1, ha2, hb2, hodd2, heven2, _⟩ := hv
  have ht : totalStepsCircuits [(a1, b1), (a2, b2)] = (a1 + b1) + (a2 + b2) := by
    simp [totalStepsCircuits]
  have hx1_ret : iterShortcut (a2 + b2) (iterShortcut (a1 + b1) x1) = x1 := by
    rw [ht, iterShortcut_add] at hcyc
    exact hcyc
  refine ⟨⟨ha2, hb2, hodd2, heven2, ha1, hb1, by rw [hx1_ret]; exact hodd1,
      by rw [hx1_ret]; exact heven1, trivial⟩, ?_⟩
  have ht2 : totalStepsCircuits [(a2, b2), (a1, b1)] = (a2 + b2) + (a1 + b1) := by
    simp [totalStepsCircuits]
  rw [ht2, iterShortcut_add, hx1_ret]

/-- `2`-Circuit Exact `v_2` Valuation Locking Theorem:
    around every closed `2`-circuit cycle `(a₁, b₁), (a₂, b₂)` with vertices `(x₁, x₂)`,
    the dyadic valuations are locked identically:
    **`val2 (x₁ + 1) = a₁`** and **`val2 (x₂ + 1) = a₂`**. -/
theorem two_circuit_exact_val2 (a1 b1 a2 b2 x1 : Nat)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x1) (hx1 : 1 ≤ x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) x1 = x1) :
    val2 (x1 + 1) = a1 ∧ val2 (iterShortcut (a1 + b1) x1 + 1) = a2 := by
  have single_val2 : ∀ (u1 v1 u2 v2 y1 : Nat),
      ValidCircuits [(u1, v1), (u2, v2)] y1 → 1 ≤ y1 →
      iterShortcut (totalStepsCircuits [(u1, v1), (u2, v2)]) y1 = y1 →
      val2 (y1 + 1) = u1 := by
    intro u1 v1 u2 v2 y1 hvy hy1 hcycy
    obtain ⟨hratio, heq⟩ := steiner_two_circuit_exact_eq u1 v1 u2 v2 y1 hvy hy1 hcycy
    simp only [ValidCircuits] at hvy
    obtain ⟨hu1, hv1, _, _, hu2, hv2, _, _, _⟩ := hvy
    have hK_odd : (2 ^ (u1 + v1 + u2 + v2) - 3 ^ (u1 + u2)) % 2 = 1 := by
      have h2_ev : 2 ^ (u1 + v1 + u2 + v2) % 2 = 0 := by
        have hsp : u1 + v1 + u2 + v2 = (u1 + v1 + u2 + v2 - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]; omega
      have h3_odd : ∀ k, 3 ^ k % 2 = 1 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      have h3k := h3_odd (u1 + u2)
      omega
    have hvL := val2_mul_odd_eq_24b (2 ^ (u1 + v1 + u2 + v2) - 3 ^ (u1 + u2)) (y1 + 1) hK_odd (by omega)
    have hrhs_odd := two_circuit_rhs_odd_factor v1 u2 v2 hv1 hu2 hv2
    have hvR := val2_mul_two_pow_odd_24b (3 ^ u2 * (2 ^ v1 - 1) + 2 ^ (v1 + u2) * (2 ^ v2 - 1)) u1 hrhs_odd
    rw [heq] at hvL
    exact hvL.symm.trans hvR
  obtain ⟨hv_rot, hcyc_rot⟩ := valid_two_circuit_rotate_24b a1 b1 a2 b2 x1 hv hcyc
  have hx2_pos : 1 ≤ iterShortcut (a1 + b1) x1 := by
    have aux : ∀ k x, 1 ≤ x → 1 ≤ iterShortcut k x := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        simp only [iterShortcut]
        apply ih
        unfold shortcutStep
        split <;> omega
    exact aux (a1 + b1) x1 hx1
  exact ⟨single_val2 a1 b1 a2 b2 x1 hv hx1 hcyc,
    single_val2 a2 b2 a1 b1 (iterShortcut (a1 + b1) x1) hv_rot hx2_pos hcyc_rot⟩

/-- Symmetric `2`-Circuit Collapse Theorem:
    any closed `2`-circuit cycle with identical exponents `[(a, b), (a, b)]` collapses
    immediately to a `1`-circuit cycle `iterShortcut (a + b) x₁ = x₁` (hence trivial). -/
theorem two_circuit_symmetric_collapses (a b x1 : Nat)
    (hv : ValidCircuits [(a, b), (a, b)] x1) (hx1 : 1 ≤ x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a, b), (a, b)]) x1 = x1) :
    iterShortcut (a + b) x1 = x1 := by
  obtain ⟨hratio2, heq2⟩ := steiner_two_circuit_exact_eq a b a b x1 hv hx1 hcyc
  simp only [ValidCircuits] at hv
  obtain ⟨ha, hb, hodd, heven, _⟩ := hv
  have heq1 := one_circuit_affine_shift_eq a b x1 ha hb hodd heven
  let P := 2 ^ (a + b)
  let Q := 3 ^ a
  let R := 2 ^ a * (2 ^ b - 1)
  have hP_pos : 0 < P := one_le_pow_pos 2 (a + b) (by decide)
  have hQ_pos : 0 < Q := one_le_pow_pos 3 a (by decide)
  have hP2 : 2 ^ (a + b + a + b) = P * P := by
    have hex : a + b + a + b = (a + b) + (a + b) := by omega
    rw [hex, Nat.pow_add]
  have hQ2 : 3 ^ (a + a) = Q * Q := Nat.pow_add 3 a a
  have hlt_sq : Q * Q < P * P := by rw [← hQ2, ← hP2]; exact hratio2
  have hQ_lt_P : Q < P := by
    rcases Nat.lt_or_ge Q P with hlt | hge
    · exact hlt
    · have := Nat.mul_le_mul hge hge
      omega
  have hdiff_fac : 2 ^ (a + b + a + b) - 3 ^ (a + a) = (P + Q) * (P - Q) := by
    rw [hP2, hQ2]
    have h1 : (P + Q) * (P - Q) = P * (P - Q) + Q * (P - Q) := Nat.add_mul P Q (P - Q)
    have h2 : P * (P - Q) = P * P - P * Q := Nat.mul_sub P P Q
    have h3 : Q * (P - Q) = Q * P - Q * Q := Nat.mul_sub Q P Q
    have hPQ : Q * Q ≤ Q * P := Nat.mul_le_mul_left Q (Nat.le_of_lt hQ_lt_P)
    have hQP : Q * P ≤ P * P := Nat.mul_le_mul_right P (Nat.le_of_lt hQ_lt_P)
    rw [Nat.mul_comm P Q] at h2
    omega
  have hrhs_fac :
      2 ^ a * (3 ^ a * (2 ^ b - 1) + 2 ^ (b + a) * (2 ^ b - 1)) = (P + Q) * R := by
    dsimp only [P, Q, R]
    calc
      2 ^ a * (3 ^ a * (2 ^ b - 1) + 2 ^ (b + a) * (2 ^ b - 1))
          = 3 ^ a * (2 ^ a * (2 ^ b - 1)) + (2 ^ a * 2 ^ (b + a)) * (2 ^ b - 1) := by
              rw [Nat.mul_add, Nat.mul_left_comm (2 ^ a) (3 ^ a), Nat.mul_assoc (2 ^ a) (2 ^ (b + a))]
      _ = Q * R + 2 ^ (a + b) * (2 ^ a * (2 ^ b - 1)) := by
            have hex1 : a + (b + a) = (a + b) + a := by omega
            rw [← Nat.pow_add 2 a (b + a), hex1, Nat.pow_add 2 (a + b) a, Nat.mul_assoc]
      _ = (P + Q) * R := by rw [Nat.add_mul, Nat.add_comm]
  rw [hdiff_fac, hrhs_fac, Nat.mul_assoc] at heq2
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < P + Q) heq2
  dsimp only [P, Q, R] at hcancel
  have heq1' : P * (iterShortcut (a + b) x1 + 1) = Q * (x1 + 1) + R := heq1
  have hL : P * (x1 + 1) = Q * (x1 + 1) + R := by
    have hsub := Nat.sub_mul P Q (x1 + 1)
    rw [hcancel] at hsub
    have hQx_le : Q * (x1 + 1) ≤ P * (x1 + 1) :=
      Nat.mul_le_mul_right (x1 + 1) (Nat.le_of_lt hQ_lt_P)
    omega
  have hPx : P * (iterShortcut (a + b) x1 + 1) = P * (x1 + 1) := heq1'.trans hL.symm
  have hsucc := Nat.eq_of_mul_eq_mul_left hP_pos hPx
  omega

/-- Phase 24 Centillion-Scale `2`-Circuit Lower Bound:
    upgrades `baker_steiner_two_circuit_33k_bound` (`33,605`) to the Centillion scale:
    every nontrivial `2`-circuit cycle obeys
    **`a₁ + a₂ ≥ 1.912e303`** and **`2 * (a₁ + a₂) + b₁ + b₂ ≥ 4.942e303`**. -/
theorem two_circuit_centillion_bound (a1 b1 a2 b2 x1 : Nat) (hx1 : 1 ≤ x1)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x1)
    (hcyc : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) x1 = x1)
    (hnontriv : ¬ (x1 = 1 ∨ x1 = 2 ∨ x1 = 4)) :
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 ≤
      a1 + a2 ∧
    4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
      2 * (a1 + a2) + b1 + b2 := by
  have hb :=
    simons_de_weger_18_circuits_centillion_bound [(a1, b1), (a2, b2)] x1
      (by simp) (by simp) hx1 hv hcyc hnontriv
  have hA_eq : totalOddCircuits [(a1, b1), (a2, b2)] = a1 + a2 := by
    simp [totalOddCircuits]
  have hP_eq : totalCollatzPeriodCircuits [(a1, b1), (a2, b2)] = 2 * (a1 + a2) + b1 + b2 := by
    simp only [totalCollatzPeriodCircuits]
    omega
  refine ⟨?_, ?_⟩
  · rw [← hA_eq]; exact hb.1
  · rw [← hP_eq]; exact hb.2.2

end CollatzLean
