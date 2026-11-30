import CollatzLean.LaurentSimonsDeWeger

namespace CollatzLean

/-!
# Phase 15B: Sharp `(3/2)` Circuit Telescoping, Baker `m ≤ 9` Closure, & All-`m` Laurent Finiteness

Closes the `2^m - 1` quadratic telescoping bottleneck in `LaurentSimonsDeWeger.lean` (`m ≤ 6`):

1. **`one_circuit_linear_three_halves` & `one_odd_step_circuit_nonincreasing`:**
   Along ANY valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`), proves the exact linear bound
   `2^(a - 1) * (iterShortcut (a + b) x + 1) ≤ 3^(a - 1) * (x + 1)` (showing `a = 1 ⇒ x' ≤ x`)
   and the power inequality `(iterShortcut (a + b) x + 1)^17 ≤ (x + 1)^27` via `3^17 < 2^27`.
2. **`m_circuit_sharp_telescoping`:**
   Telescopes `(27 / 17)` across arbitrary `m ≥ 1` circuits to prove:
   **`2 ^ (10 * 17 ^ (m - 1) * A) ≤ (x + 1) ^ (27 ^ m - 17 ^ m)`**
   (cutting the circuit growth base from `2` down to `27/17 ≈ 1.5882`, nearly `5×` tighter at `m = 9`).
3. **`baker_implies_no_nontrivial_le_nine_circuits`:**
   Extends `EffectiveBaker23` cycle exclusion from `1 ≤ m ≤ 6` (`LaurentSimonsDeWeger.lean`) to ALL
   **`1 ≤ m ≤ 9`** canonical circuits.
4. **`laurent_implies_finiteness_for_every_m`:**
   Proves conditionally from `EffectiveLaurent23` that **for every circuit count `m ≥ 1`** (arbitrary
   `m ∈ ℕ`, without assuming `m ≤ 68`), any nontrivial `m`-circuit cycle obeys explicit closed-form
   upper bounds on `totalOddCircuits cs`, `totalStepsCircuits cs`, and starting vertex `x₀`.
-/

private theorem pow_le_pow_left_15b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_15b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_15b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem pow_le_cancel_left {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_15b hlt he
    omega
  · exact hle

private theorem three_17_lt_two_27 : 3 ^ 17 ≤ 2 ^ 27 := by
  decide

/-- Sharp Single-Circuit Linear `(3/2)` & `(27/17)` Exit Bounds:
    for any valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`),
    `2^(a - 1) * (x' + 1) ≤ 3^(a - 1) * (x + 1)` and `(x' + 1)^17 ≤ (x + 1)^27`. -/
theorem one_circuit_linear_three_halves (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ a ≤ x + 1 ∧
    2 ^ (a - 1) * (iterShortcut (a + b) x + 1) ≤ 3 ^ (a - 1) * (x + 1) ∧
    (iterShortcut (a + b) x + 1) ^ 17 ≤ (x + 1) ^ 27 := by
  have hmin : 2 ^ a - 1 ≤ x := circuit_local_min_divisibility a x hodd
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
  have h2a_le : 2 ^ a ≤ x + 1 := by omega
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  rw [← hfall] at hrise
  have h1c : 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a
          = (2 ^ a * 2 ^ b) * iterShortcut (a + b) x + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have h2b : 2 ≤ 2 ^ b := by
    have hsplit : b = 1 + (b - 1) := by omega
    rw [hsplit, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (b - 1) := one_le_pow_pos 2 _ (by omega)
    omega
  have h2a2 : 2 * 2 ^ a * iterShortcut (a + b) x ≤ 2 ^ (a + b) * iterShortcut (a + b) x := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ b)]
    have hm := Nat.mul_le_mul_right (2 ^ a * iterShortcut (a + b) x) h2b
    rw [← Nat.mul_assoc 2 (2 ^ a), ← Nat.mul_assoc (2 ^ b) (2 ^ a)] at hm
    exact hm
  have ha1 : a = (a - 1) + 1 := by omega
  have h2a_split : 2 * 2 ^ a = 4 * 2 ^ (a - 1) := by
    calc
      2 * 2 ^ a = 2 * 2 ^ ((a - 1) + 1) := by rw [← ha1]
      _ = 2 * (2 ^ (a - 1) * 2) := by rw [Nat.pow_succ]
      _ = 4 * 2 ^ (a - 1) := by rw [Nat.mul_comm (2 ^ (a - 1)) 2, ← Nat.mul_assoc]
  have h3a_split : 3 ^ a + 1 ≤ 4 * 3 ^ (a - 1) := by
    have h3pos : 1 ≤ 3 ^ (a - 1) := one_le_pow_pos 3 (a - 1) (by omega)
    have h3eq : 3 ^ a = 3 * 3 ^ (a - 1) := by
      calc
        3 ^ a = 3 ^ ((a - 1) + 1) := by rw [← ha1]
        _ = 3 ^ (a - 1) * 3 := Nat.pow_succ 3 (a - 1)
        _ = 3 * 3 ^ (a - 1) := Nat.mul_comm _ 3
    omega
  have hcomb4 : 4 * (2 ^ (a - 1) * (iterShortcut (a + b) x + 1)) ≤ 4 * (3 ^ (a - 1) * (x + 1)) := by
    calc
      4 * (2 ^ (a - 1) * (iterShortcut (a + b) x + 1))
          = (4 * 2 ^ (a - 1)) * (iterShortcut (a + b) x + 1) := (Nat.mul_assoc _ _ _).symm
      _ = (2 * 2 ^ a) * (iterShortcut (a + b) x + 1) := by rw [← h2a_split]
      _ = 2 * 2 ^ a * iterShortcut (a + b) x + 2 * 2 ^ a := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a + 2 ^ a := by omega
      _ = 3 ^ a * (x + 1) + 2 ^ a := by rw [h1c]
      _ ≤ 3 ^ a * (x + 1) + (x + 1) := Nat.add_le_add_left h2a_le _
      _ = (3 ^ a + 1) * (x + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (4 * 3 ^ (a - 1)) * (x + 1) := Nat.mul_le_mul_right (x + 1) h3a_split
      _ = 4 * (3 ^ (a - 1) * (x + 1)) := Nat.mul_assoc 4 _ _
  have hlin : 2 ^ (a - 1) * (iterShortcut (a + b) x + 1) ≤ 3 ^ (a - 1) * (x + 1) :=
    Nat.le_of_mul_le_mul_left hcomb4 (by omega)
  have hpow17 : (2 ^ (a - 1) * (iterShortcut (a + b) x + 1)) ^ 17 ≤ (3 ^ (a - 1) * (x + 1)) ^ 17 :=
    pow_le_pow_left_15b hlin
  rw [Nat.mul_pow, Nat.mul_pow] at hpow17
  have h3_to_2 : (3 ^ (a - 1)) ^ 17 ≤ (2 ^ (a - 1)) ^ 17 * 2 ^ (10 * (a - 1)) := by
    calc
      (3 ^ (a - 1)) ^ 17 = (3 ^ 17) ^ (a - 1) := by rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 17, Nat.pow_mul]
      _ ≤ (2 ^ 27) ^ (a - 1) := pow_le_pow_left_15b three_17_lt_two_27
      _ = 2 ^ (17 * (a - 1) + 10 * (a - 1)) := by
            rw [← Nat.pow_mul]
            congr 1
            omega
      _ = 2 ^ (17 * (a - 1)) * 2 ^ (10 * (a - 1)) := Nat.pow_add 2 _ _
      _ = (2 ^ (a - 1)) ^ 17 * 2 ^ (10 * (a - 1)) := by rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 17]
  have hmul_c :
      (2 ^ (a - 1)) ^ 17 * (iterShortcut (a + b) x + 1) ^ 17 ≤
        (2 ^ (a - 1)) ^ 17 * (2 ^ (10 * (a - 1)) * (x + 1) ^ 17) := by
    have hm := Nat.mul_le_mul_right ((x + 1) ^ 17) h3_to_2
    calc
      (2 ^ (a - 1)) ^ 17 * (iterShortcut (a + b) x + 1) ^ 17
          ≤ (3 ^ (a - 1)) ^ 17 * (x + 1) ^ 17 := hpow17
      _ ≤ ((2 ^ (a - 1)) ^ 17 * 2 ^ (10 * (a - 1))) * (x + 1) ^ 17 := hm
      _ = (2 ^ (a - 1)) ^ 17 * (2 ^ (10 * (a - 1)) * (x + 1) ^ 17) := Nat.mul_assoc _ _ _
  have hpos_217 : 0 < (2 ^ (a - 1)) ^ 17 := one_le_pow_pos _ 17 (one_le_pow_pos 2 _ (by omega))
  have h27a : (iterShortcut (a + b) x + 1) ^ 17 ≤ 2 ^ (10 * (a - 1)) * (x + 1) ^ 17 :=
    Nat.le_of_mul_le_mul_left hmul_c hpos_217
  have h2_10 : 2 ^ (10 * (a - 1)) ≤ (x + 1) ^ 10 := by
    calc
      2 ^ (10 * (a - 1)) ≤ 2 ^ (10 * a) := pow_le_pow_exp_15b (by omega) (by omega)
      _ = (2 ^ a) ^ 10 := by rw [Nat.mul_comm 10 a, Nat.pow_mul]
      _ ≤ (x + 1) ^ 10 := pow_le_pow_left_15b h2a_le
  have hpow27 : (iterShortcut (a + b) x + 1) ^ 17 ≤ (x + 1) ^ 27 := by
    have hm := Nat.mul_le_mul_right ((x + 1) ^ 17) h2_10
    have h1027 : (x + 1) ^ 10 * (x + 1) ^ 17 = (x + 1) ^ 27 := by
      rw [← Nat.pow_add]
    exact Nat.le_trans h27a (by rw [← h1027]; exact hm)
  exact ⟨h2a_le, hlin, hpow27⟩

/-- A single-odd-step circuit (`a = 1`) never increases the local cycle vertex: `T^{1+b}(x) ≤ x`. -/
theorem one_odd_step_circuit_nonincreasing (b x : Nat) (hb : 1 ≤ b)
    (hodd : AllOddSteps 1 x) (heven : AllEvenSteps b (iterShortcut 1 x)) :
    iterShortcut (1 + b) x ≤ x := by
  have h := (one_circuit_linear_three_halves 1 b x (by omega) hb hodd heven).2.1
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at h
  omega

/-- Sharp `m`-Circuit `(27/17)` Telescoping Theorem:
    for ANY nonempty valid circuit chain `(cs, x)` of length `m`,
    `2 ^ (10 * 17 ^ (m - 1) * totalOddCircuits cs) ≤ (x + 1) ^ (27 ^ m - 17 ^ m)`. -/
theorem m_circuit_sharp_telescoping (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    2 ^ (10 * 17 ^ (cs.length - 1) * totalOddCircuits cs) ≤
      (x + 1) ^ (27 ^ cs.length - 17 ^ cs.length) := by
  induction cs generalizing x with
  | nil => contradiction
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨h2a, _, h27⟩ := one_circuit_linear_three_halves a b x ha hb hodd heven
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
        totalOddCircuits, Nat.add_zero, Nat.pow_one]
      have h10 : 2 ^ (10 * a) = (2 ^ a) ^ 10 := by
        rw [Nat.mul_comm 10 a, Nat.pow_mul]
      have h27_17 : (27 : Nat) - 17 = 10 := rfl
      rw [h10, h27_17]
      exact pow_le_pow_left_15b h2a
    | cons p rest2 =>
      let cs' := p :: rest2
      have hne' : cs' ≠ [] := by simp [cs']
      have ih' := ih (iterShortcut (a + b) x) hne' hrest
      have hm'_pos : 1 ≤ cs'.length := by simp [cs']
      have h17_le_27 : 17 ^ cs'.length ≤ 27 ^ cs'.length :=
        pow_le_pow_left_15b (by omega)
      have hm_sub : (a, b) :: cs' = (a, b) :: p :: rest2 := rfl
      have hih_pow :
          (2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs')) ^ 17 ≤
            ((iterShortcut (a + b) x + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length)) ^ 17 :=
        pow_le_pow_left_15b ih'
      have h17_step : 17 ^ (cs'.length - 1) * 17 = 17 ^ cs'.length := by
        have hsp : cs'.length = (cs'.length - 1) + 1 := by omega
        calc
          17 ^ (cs'.length - 1) * 17 = 17 ^ ((cs'.length - 1) + 1) := (Nat.pow_succ 17 _).symm
          _ = 17 ^ cs'.length := by rw [← hsp]
      have hL_pow :
          (2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs')) ^ 17 =
            2 ^ (10 * 17 ^ cs'.length * totalOddCircuits cs') := by
        rw [← Nat.pow_mul]
        congr 1
        calc
          10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs' * 17
              = (10 * 17 ^ (cs'.length - 1)) * (totalOddCircuits cs' * 17) := Nat.mul_assoc _ _ _
          _ = (10 * 17 ^ (cs'.length - 1)) * (17 * totalOddCircuits cs') := by
                rw [Nat.mul_comm (totalOddCircuits cs') 17]
          _ = (10 * (17 ^ (cs'.length - 1) * 17)) * totalOddCircuits cs' := by
                rw [← Nat.mul_assoc (10 * 17 ^ (cs'.length - 1)) 17 _, Nat.mul_assoc 10]
          _ = 10 * 17 ^ cs'.length * totalOddCircuits cs' := by rw [h17_step]
      have hR_pow :
          ((iterShortcut (a + b) x + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length)) ^ 17 ≤
            (x + 1) ^ (27 * (27 ^ cs'.length - 17 ^ cs'.length)) := by
        calc
          ((iterShortcut (a + b) x + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length)) ^ 17
              = ((iterShortcut (a + b) x + 1) ^ 17) ^ (27 ^ cs'.length - 17 ^ cs'.length) := by
                  rw [← Nat.pow_mul, Nat.mul_comm _ 17, Nat.pow_mul]
          _ ≤ ((x + 1) ^ 27) ^ (27 ^ cs'.length - 17 ^ cs'.length) := pow_le_pow_left_15b h27
          _ = (x + 1) ^ (27 * (27 ^ cs'.length - 17 ^ cs'.length)) := by rw [← Nat.pow_mul]
      have hpart2 :
          2 ^ (10 * 17 ^ cs'.length * totalOddCircuits cs') ≤
            (x + 1) ^ (27 * (27 ^ cs'.length - 17 ^ cs'.length)) := by
        rw [← hL_pow]
        exact Nat.le_trans hih_pow hR_pow
      have hpart1 : 2 ^ (10 * 17 ^ cs'.length * a) ≤ (x + 1) ^ (10 * 17 ^ cs'.length) := by
        have h10 : 2 ^ (10 * 17 ^ cs'.length * a) = (2 ^ a) ^ (10 * 17 ^ cs'.length) := by
          rw [Nat.mul_comm (10 * 17 ^ cs'.length) a, Nat.pow_mul]
        rw [h10]
        exact pow_le_pow_left_15b h2a
      have hprod := Nat.mul_le_mul hpart1 hpart2
      rw [← Nat.pow_add, ← Nat.pow_add] at hprod
      have hlen_eq : ((a, b) :: cs').length - 1 = cs'.length := by simp
      have hlen_full : ((a, b) :: cs').length = cs'.length + 1 := by simp
      have hodd_eq : totalOddCircuits ((a, b) :: cs') = a + totalOddCircuits cs' := by
        simp [totalOddCircuits]
      have hexpL :
          10 * 17 ^ cs'.length * a + 10 * 17 ^ cs'.length * totalOddCircuits cs' =
            10 * 17 ^ (((a, b) :: cs').length - 1) * totalOddCircuits ((a, b) :: cs') := by
        rw [hlen_eq, hodd_eq, Nat.mul_add]
      have h27_eq : 27 ^ (cs'.length + 1) = 27 * 27 ^ cs'.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h17_eq : 17 ^ (cs'.length + 1) = 17 * 17 ^ cs'.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hexpR :
          10 * 17 ^ cs'.length + 27 * (27 ^ cs'.length - 17 ^ cs'.length) =
            27 ^ ((a, b) :: cs').length - 17 ^ ((a, b) :: cs').length := by
        rw [hlen_full, h27_eq, h17_eq, Nat.mul_sub_left_distrib]
        have h27_17 : 27 * 17 ^ cs'.length ≤ 27 * 27 ^ cs'.length :=
          Nat.mul_le_mul_left 27 h17_le_27
        omega
      rw [hexpL, hexpR] at hprod
      exact hprod

private theorem baker9_ratio_check :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].all
      (fun m => decide (27 ^ m - 17 ^ m ≤ 108 * (10 * 17 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 4096 in
private theorem baker9_base_144 :
    10 * (108 * 144 + 107) ^ 10 < 2 ^ 144 := by
  decide

private theorem baker9_step_ratio :
    145 ^ 10 < 2 * 144 ^ 10 := by
  decide

private theorem baker9_poly_lt_pow2 (k : Nat) (hk : 144 ≤ k) :
    10 * (108 * k + 107) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 10 * (108 * (144 + d) + 107) ^ 10 < 2 ^ (144 + d) := by
    intro d
    induction d with
    | zero => exact baker9_base_144
    | succ d ih =>
      let m := 144 + d
      have hm : 144 ≤ m := by omega
      have hlin : 144 * (108 * (m + 1) + 107) ≤ 145 * (108 * m + 107) := by omega
      have hpow : (144 * (108 * (m + 1) + 107)) ^ 10 ≤ (145 * (108 * m + 107)) ^ 10 :=
        pow_le_pow_left_15b hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (108 * m + 107) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          144 ^ 10 * (108 * (m + 1) + 107) ^ 10 < 144 ^ 10 * (2 * (108 * m + 107) ^ 10) := by
        calc
          144 ^ 10 * (108 * (m + 1) + 107) ^ 10
              ≤ 145 ^ 10 * (108 * m + 107) ^ 10 := hpow
          _ < (2 * 144 ^ 10) * (108 * m + 107) ^ 10 := Nat.mul_lt_mul_of_pos_right baker9_step_ratio hm_pos
          _ = 144 ^ 10 * (2 * (108 * m + 107) ^ 10) := by rw [Nat.mul_comm 2 (144 ^ 10), Nat.mul_assoc]
      have hstep : (108 * (m + 1) + 107) ^ 10 < 2 * (108 * m + 107) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 144 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        10 * (108 * (m + 1) + 107) ^ 10 < 10 * (2 * (108 * m + 107) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (10 * (108 * m + 107) ^ 10) := Nat.mul_left_comm 10 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 144)
  have hsplit : 144 + (k - 144) = k := by omega
  rw [hsplit] at h
  exact h

private theorem pow2_gt_baker9 (A : Nat) (hA : 15601 ≤ A) :
    (10 * A ^ 10) ^ 108 < 2 ^ A := by
  have hk : 144 ≤ A / 108 := by omega
  have hdm : A ≤ 108 * (A / 108) + 107 := by omega
  have hstep2 : 10 * A ^ 10 ≤ 10 * (108 * (A / 108) + 107) ^ 10 :=
    Nat.mul_le_mul_left 10 (pow_le_pow_left_15b hdm)
  have hbase : 10 * A ^ 10 < 2 ^ (A / 108) :=
    Nat.lt_of_le_of_lt hstep2 (baker9_poly_lt_pow2 (A / 108) hk)
  have hlt108 : (10 * A ^ 10) ^ 108 < (2 ^ (A / 108)) ^ 108 :=
    pow_lt_pow_base_15b hbase (by omega)
  have hpow_le : (2 ^ (A / 108)) ^ 108 ≤ 2 ^ A := by
    rw [← Nat.pow_mul]
    exact pow_le_pow_exp_15b (by omega) (by omega)
  exact Nat.lt_of_lt_of_le hlt108 hpow_le

private theorem circuits_embed_it_15b :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  intro cs
  induction cs with
  | nil =>
    intro x _
    rfl
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := rising_chain_embeds_15b a x hodd
    have hf := falling_chain_embeds_15b b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest
where
  rising_chain_embeds_15b (a x : Nat) (h : AllOddSteps a x) :
      iterCollatz (2 * a) x = iterShortcut a x := by
    induction a generalizing x with
    | zero => rfl
    | succ a ih =>
      obtain ⟨hxodd, hrest⟩ := h
      have hev1 : (3 * x + 1) % 2 = 0 := by omega
      have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
      have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
      have h2s : iterCollatz 2 x = shortcutStep x := by
        simp only [iterCollatz, h1, h2]
        unfold shortcutStep
        split <;> omega
      have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
      rw [h2a, iterCollatz_add, h2s]
      exact ih (shortcutStep x) hrest
  falling_chain_embeds_15b (b x : Nat) (h : AllEvenSteps b x) :
      iterCollatz b x = iterShortcut b x := by
    induction b generalizing x with
    | zero => rfl
    | succ b ih =>
      obtain ⟨hxev, hrest⟩ := h
      have h1 : collatzStep x = x / 2 := by unfold collatzStep; split <;> omega
      have hs : shortcutStep x = x / 2 := by unfold shortcutStep; split <;> omega
      have h1s : iterCollatz 1 x = shortcutStep x := by
        simp only [iterCollatz, h1, hs]
      have h1b : b + 1 = 1 + b := by omega
      rw [h1b, iterCollatz_add, iterShortcut_add, h1s]
      exact ih (shortcutStep x) hrest

private theorem totalCollatzPeriod_pos_15b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => contradiction
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

/-- Conditional `EffectiveBaker23` Exclusion for All `1 ≤ m ≤ 9`-Circuit Cycles:
    upgrading `LaurentSimonsDeWeger.lean` (`m ≤ 6`) via `m_circuit_sharp_telescoping`,
    `EffectiveBaker23` implies NO nontrivial Collatz cycle can have `≤ 9` canonical circuits. -/
theorem baker_implies_no_nontrivial_le_nine_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 9 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm9 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm9' : cs'.length ≤ 9 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => contradiction | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_68_circuits_m2m_bound cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_15b cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_15b cs' x_min hne' hv'
    have hx_min_2m : 2097153 ≤ x_min :=
      nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hbak := hbaker (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hbak_m := Nat.mul_le_mul_right cs'.length hbak
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hbak_m
    have hcomb := Nat.le_trans hdiff hbak_m
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxmin_bd : x_min + 1 ≤ 10 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          9 * totalOddCircuits cs' ^ 10 + 9 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm9'
        omega
      have ha10 : 9 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (totalOddCircuits cs'))
      omega
    have hsharp := m_circuit_sharp_telescoping cs' x_min hne' hv'
    have hmem9 : cs'.length ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
      rcases Nat.lt_or_ge cs'.length 5 with h5 | h5
      · have hsol : cs'.length = 1 ∨ cs'.length = 2 ∨ cs'.length = 3 ∨ cs'.length = 4 := by omega
        rcases hsol with h | h | h | h <;> rw [h] <;> decide
      · have hsol : cs'.length = 5 ∨ cs'.length = 6 ∨ cs'.length = 7 ∨ cs'.length = 8 ∨ cs'.length = 9 := by omega
        rcases hsol with h | h | h | h | h <;> rw [h] <;> decide
    have hratio9 : 27 ^ cs'.length - 17 ^ cs'.length ≤ 108 * (10 * 17 ^ (cs'.length - 1)) := by
      have hall := List.all_eq_true.mp baker9_ratio_check cs'.length hmem9
      exact of_decide_eq_true hall
    have hpow_108 :
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1)) ≤
          ((x_min + 1) ^ 108) ^ (10 * 17 ^ (cs'.length - 1)) := by
      calc
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1))
            = 2 ^ (totalOddCircuits cs' * (10 * 17 ^ (cs'.length - 1))) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs') := by rw [Nat.mul_comm]
        _ ≤ (x_min + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length) := hsharp
        _ ≤ (x_min + 1) ^ (108 * (10 * 17 ^ (cs'.length - 1))) :=
              pow_le_pow_exp_15b (by omega) hratio9
        _ = ((x_min + 1) ^ 108) ^ (10 * 17 ^ (cs'.length - 1)) := Nat.pow_mul (x_min + 1) 108 _
    have hden_pos : 1 ≤ 10 * 17 ^ (cs'.length - 1) := by
      have h17 := one_le_pow_pos 17 (cs'.length - 1) (by omega)
      omega
    have h2_le_x108 : 2 ^ totalOddCircuits cs' ≤ (x_min + 1) ^ 108 :=
      pow_le_cancel_left hden_pos hpow_108
    have hx108_bd : (x_min + 1) ^ 108 ≤ (10 * totalOddCircuits cs' ^ 10) ^ 108 :=
      pow_le_pow_left_15b hxmin_bd
    have hgt := pow2_gt_baker9 (totalOddCircuits cs') hA_ge
    omega

private theorem validCircuits_append_15b (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs1 ++ cs2) x ↔
      ValidCircuits cs1 x ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil => simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits, iterShortcut_add]
    have hih := ih (iterShortcut b (iterShortcut a x))
    constructor
    · intro h
      obtain ⟨ha, hb, hodd, heven, hrest⟩ := h
      obtain ⟨hv1, hv2⟩ := hih.mp hrest
      exact ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩
    · intro h
      obtain ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩ := h
      exact ⟨ha, hb, hodd, heven, hih.mpr ⟨hv1, hv2⟩⟩

private theorem totalStepsCircuits_append_15b (cs1 cs2 : List (Nat × Nat)) :
    totalStepsCircuits (cs1 ++ cs2) = totalStepsCircuits cs1 + totalStepsCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalStepsCircuits, ih, Nat.add_assoc]

private theorem totalOddCircuits_append_15b (cs1 cs2 : List (Nat × Nat)) :
    totalOddCircuits (cs1 ++ cs2) = totalOddCircuits cs1 + totalOddCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalOddCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalOddCircuits, ih, Nat.add_assoc]

private theorem min_index_below_15b (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∃ j, j < n ∧ ∀ i, i < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hzero : ∀ i, i < 0 + 1 → f 0 ≤ f i := by
        intro i hi
        have heq0 : i = 0 := by omega
        rw [heq0]
        exact Nat.le_refl _
      exact ⟨0, by omega, hzero⟩
    | succ n' =>
      obtain ⟨j, hj_lt, hj_min⟩ := ih (by omega)
      rcases Nat.lt_or_ge (f (n' + 1)) (f j) with hnew | hold
      · refine ⟨n' + 1, by omega, ?_⟩
        intro i hi
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact Nat.le_trans (Nat.le_of_lt hnew) (hj_min i hi_lt)
        · have heq : i = n' + 1 := by omega
          rw [heq]
          exact Nat.le_refl _
      · refine ⟨j, by omega, ?_⟩
        intro i hi
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact hj_min i hi_lt
        · have heq : i = n' + 1 := by omega
          rw [heq]
          exact hold

private theorem allStartsGe_iff_forall_idx_15b (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      AllStartsGe X cs x ↔
        ∀ i, i < cs.length → X ≤ iterShortcut (totalStepsCircuits (cs.take i)) x := by
  intro cs
  induction cs with
  | nil =>
    intro x
    simp [AllStartsGe]
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    constructor
    · intro h i hi
      obtain ⟨hge0, hrest⟩ := h
      cases i with
      | zero =>
        simp only [List.take, totalStepsCircuits, iterShortcut]
        exact hge0
      | succ i' =>
        rw [List.take, totalStepsCircuits, iterShortcut_add]
        exact (ih (iterShortcut (a + b) x)).mp hrest i' (by simp at hi; omega)
    · intro hall
      refine ⟨by
        have h0 := hall 0 (by simp)
        simp only [List.take, totalStepsCircuits, iterShortcut] at h0
        exact h0, ?_⟩
      rw [ih (iterShortcut (a + b) x)]
      intro i' hi'
      have hsub := hall (i' + 1) (by simp; omega)
      rw [List.take, totalStepsCircuits, iterShortcut_add] at hsub
      exact hsub

private theorem take_take_le_15b {α : Type} (i j : Nat) (xs : List α) (h : i ≤ j) :
    (xs.take j).take i = xs.take i := by
  induction i generalizing j xs with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.take_succ_cons, ih j xs (by omega)]

private theorem take_drop_append_15b {α : Type} (j i : Nat) (xs : List α) :
    ((xs.drop j) ++ (xs.take j)).take i =
      if i < (xs.drop j).length then (xs.drop j).take i
      else (xs.drop j) ++ (xs.take j).take (i - (xs.drop j).length) := by
  by_cases hi : i < (xs.drop j).length
  · simp only [hi, ↓reduceIte]
    exact List.take_append_of_le_length (Nat.le_of_lt hi)
  · simp only [hi, ↓reduceIte]
    rw [List.take_append, List.take_of_length_le (by omega)]

private theorem take_drop_eq_slice_15b {α : Type} (j i : Nat) (xs : List α) (h : j + i ≤ xs.length) :
    xs.take j ++ (xs.drop j).take i = xs.take (j + i) := by
  induction j generalizing i xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hji : j + 1 + i = (j + i) + 1 := by omega
      rw [hji, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          ih i xs (by simp at h; omega)]

private theorem rotate_circuits_with_bridge (cs : List (Nat × Nat)) (x₀ : Nat)
    (hnonempty : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    ∃ (x_min : Nat) (cs' cs2 : List (Nat × Nat)),
      cs' ≠ [] ∧
      cs'.length = cs.length ∧
      cs2.length ≤ cs.length ∧
      1 ≤ x_min ∧
      ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) ∧
      ValidCircuits cs' x_min ∧
      ValidCircuits cs2 x_min ∧
      iterShortcut (totalStepsCircuits cs') x_min = x_min ∧
      iterShortcut (totalStepsCircuits cs2) x_min = x₀ ∧
      totalOddCircuits cs' = totalOddCircuits cs ∧
      totalStepsCircuits cs' = totalStepsCircuits cs ∧
      AllStartsGe x_min cs' x_min := by
  have hm_pos : 1 ≤ cs.length := by cases cs with | nil => contradiction | cons _ _ => simp
  let startAt := fun i => iterShortcut (totalStepsCircuits (cs.take i)) x₀
  obtain ⟨j, hj_lt, hj_min⟩ := min_index_below_15b startAt cs.length hm_pos
  let cs1 := cs.take j
  let cs2 := cs.drop j
  let cs' := cs2 ++ cs1
  let x_min := startAt j
  have hsplit_cs : cs1 ++ cs2 = cs := List.take_append_drop j cs
  have hv_split : ValidCircuits cs1 x₀ ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x₀) := by
    rw [← hsplit_cs] at hv
    exact (validCircuits_append_15b cs1 cs2 x₀).mp hv
  have hlen_cs2 : cs2.length = cs.length - j := List.length_drop
  have hlen_cs1 : cs1.length = j := List.length_take_of_le (by omega)
  have hne_cs2 : cs2 ≠ [] := by
    intro h0
    have hlen0 : cs2.length = 0 := by rw [h0]; rfl
    omega
  have hne_cs' : cs' ≠ [] := by
    intro h0
    have : (cs2 ++ cs1).length = 0 := by
      change cs'.length = 0
      rw [h0]
      rfl
    rw [List.length_append] at this
    omega
  have hlen_cs' : cs'.length = cs.length := by
    dsimp [cs']
    rw [List.length_append, hlen_cs2, hlen_cs1]
    omega
  have hsteps_cs' : totalStepsCircuits cs' = totalStepsCircuits cs := by
    dsimp [cs']
    rw [totalStepsCircuits_append_15b, Nat.add_comm, ← totalStepsCircuits_append_15b, hsplit_cs]
  have hodd_cs' : totalOddCircuits cs' = totalOddCircuits cs := by
    dsimp [cs']
    rw [totalOddCircuits_append_15b, Nat.add_comm, ← totalOddCircuits_append_15b, hsplit_cs]
  have hcyc_xmin : iterShortcut (totalStepsCircuits cs') x_min = x_min := by
    dsimp only [x_min, startAt]
    rw [hsteps_cs', ← iterShortcut_add, Nat.add_comm (totalStepsCircuits (List.take j cs)),
        iterShortcut_add, hcyc]
  have hcyc_cs2_back : iterShortcut (totalStepsCircuits cs2) x_min = x₀ := by
    dsimp [x_min]
    rw [← iterShortcut_add, ← totalStepsCircuits_append_15b, hsplit_cs, hcyc]
  have hv_cs' : ValidCircuits cs' x_min := by
    dsimp [cs']
    rw [validCircuits_append_15b, hcyc_cs2_back]
    exact ⟨hv_split.2, hv_split.1⟩
  have hx_pos : 1 ≤ x_min := iterShortcut_pos (totalStepsCircuits cs1) x₀ hx₀
  have hx_nontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) := by
    intro htriv
    obtain ⟨u, hu⟩ := iterShortcut_embeds (totalStepsCircuits cs2) x_min
    rw [hcyc_cs2_back] at hu
    have hreach_min : CollatzReachesOne x_min := by
      rcases htriv with hm1 | hm2 | hm4
      · exact ⟨0, by rw [hm1]; rfl⟩
      · exact ⟨1, by rw [hm2]; rfl⟩
      · exact ⟨2, by rw [hm4]; rfl⟩
    obtain ⟨w, hw⟩ := hreach_min
    obtain ⟨w0, hw0⟩ := iterShortcut_embeds (totalStepsCircuits cs1) x₀
    have hreach_x0 : CollatzReachesOne x₀ := ⟨w0 + w, by rw [iterCollatz_add, hw0]; exact hw⟩
    have hcol_p : iterCollatz (totalCollatzPeriodCircuits cs) x₀ = x₀ := by
      rw [circuits_embed_it_15b cs x₀ hv, hcyc]
    have hp_pos := totalCollatzPeriod_pos_15b cs x₀ hnonempty hv
    exact hnontriv (periodic_reaches_one_in_trivial_cycle x₀ (totalCollatzPeriodCircuits cs)
      hp_pos hcol_p hreach_x0)
  have hge_cs' : AllStartsGe x_min cs' x_min := by
    rw [allStartsGe_iff_forall_idx_15b]
    intro i hi
    rw [hlen_cs'] at hi
    dsimp only [cs']
    rw [take_drop_append_15b j i cs]
    by_cases hdi : i < (cs.drop j).length
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [← iterShortcut_add, ← totalStepsCircuits_append_15b]
      change startAt j ≤ iterShortcut (totalStepsCircuits (cs.take j ++ (cs.drop j).take i)) x₀
      rw [take_drop_eq_slice_15b j i cs (by rw [List.length_drop] at hdi; omega)]
      exact hj_min (j + i) (by rw [List.length_drop] at hdi; omega)
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [totalStepsCircuits_append_15b, iterShortcut_add]
      have hback :
          iterShortcut (totalStepsCircuits (cs.drop j))
            (iterShortcut (totalStepsCircuits (cs.take j)) x₀) = x₀ := by
        rw [← iterShortcut_add, ← totalStepsCircuits_append_15b, List.take_append_drop, hcyc]
      have hsub_lt : i - (cs.drop j).length < j := by
        rw [List.length_drop] at hdi ⊢
        omega
      rw [hback, take_take_le_15b _ j cs (Nat.le_of_lt hsub_lt)]
      exact hj_min (i - (cs.drop j).length) (Nat.lt_trans hsub_lt hj_lt)
  exact ⟨x_min, cs', cs2, hne_cs', hlen_cs', by omega, hx_pos, hx_nontriv, hv_cs',
    hv_split.2, hcyc_xmin, hcyc_cs2_back, hodd_cs', hsteps_cs', hge_cs'⟩

private theorem one_circuit_quad_step (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    iterShortcut (a + b) x + 1 ≤ (x + 1) ^ 2 := by
  have h3 := (one_circuit_linear_three_halves a b x ha hb hodd heven).2.2
  have h1 : (iterShortcut (a + b) x + 1) ^ 17 ≤ ((x + 1) ^ 2) ^ 17 := by
    have h27_34 : (27 : Nat) ≤ 34 := by decide
    have hx_le := pow_le_pow_exp_15b (by omega : 1 ≤ x + 1) h27_34
    rw [← Nat.pow_mul]
    exact Nat.le_trans h3 hx_le
  exact pow_le_cancel_left (by omega : 1 ≤ 17) h1

private theorem valid_chain_quad_bound :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      iterShortcut (totalStepsCircuits cs) x + 1 ≤ (x + 1) ^ (2 ^ cs.length) := by
  intro cs
  induction cs with
  | nil =>
    intro x _
    simp [totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hs1 := one_circuit_quad_step a b x ha hb hodd heven
    have ih' := ih (iterShortcut (a + b) x) hrest
    have hpow := Nat.le_trans ih' (pow_le_pow_left_15b hs1)
    simp only [totalStepsCircuits, List.length_cons]
    rw [iterShortcut_add]
    rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ rest.length), ← Nat.pow_succ] at hpow
    exact hpow

private theorem bitLen_zero_15b : bitLen 0 = 0 := by
  rw [bitLen]
  rfl

private theorem bitLen_succ_15b (z : Nat) (hz : z ≠ 0) :
    bitLen z = bitLen (z / 2) + 1 := by
  rw [bitLen]
  simp only [hz, ↓reduceDIte]

private theorem bitLen_mono_15b {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  refine Nat.strongRecOn (motive := fun b => ∀ a, a ≤ b → bitLen a ≤ bitLen b) b ?_ a h
  intro b ih a hab
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [bitLen_zero_15b]
    exact Nat.zero_le _
  · have hb_pos : b ≠ 0 := by omega
    rw [bitLen_succ_15b a (by omega), bitLen_succ_15b b hb_pos]
    have ih' := ih (b / 2) (by omega) (a / 2) (by omega)
    omega

private theorem bitLen_le_self_15b (n : Nat) : bitLen n ≤ n := by
  refine Nat.strongRecOn (motive := fun z => bitLen z ≤ z) n ?_
  intro z ih
  rcases Nat.eq_zero_or_pos z with rfl | hz_pos
  · rw [bitLen_zero_15b]
    exact Nat.le_refl _
  · rw [bitLen_succ_15b z (by omega)]
    have ih' := ih (z / 2) (by omega)
    omega

private theorem bitLen_lt_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : bitLen n ≤ k := by
  refine Nat.strongRecOn (motive := fun k => ∀ n, n < 2 ^ k → bitLen n ≤ k) k ?_ n h
  intro k ih n hn
  cases k with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    rw [bitLen_zero_15b]
    exact Nat.le_refl _
  | succ k' =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [bitLen_zero_15b]
      exact Nat.zero_le _
    · rw [bitLen_succ_15b n (by omega)]
      rw [Nat.pow_succ] at hn
      have ih' := ih k' (by omega) (n / 2) (by omega)
      omega

private theorem two_mul_le_pow2_15b (m : Nat) (hm : 1 ≤ m) : m < 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem laurent_all_m_base : 1 + 30 * (2 * 1 + 33) ^ 2 + 1 < 2 ^ (1 + 32) := by
  decide

private theorem laurent_all_m_poly_lt_pow2 (t : Nat) (ht : 1 ≤ t) :
    t + 30 * (2 * t + 33) ^ 2 + 1 < 2 ^ (t + 32) := by
  have aux : ∀ d, (1 + d) + 30 * (2 * (1 + d) + 33) ^ 2 + 1 < 2 ^ ((1 + d) + 32) := by
    intro d
    induction d with
    | zero => exact laurent_all_m_base
    | succ d ih =>
      let m := 1 + d
      have hm : 1 ≤ m := by omega
      let u := 2 * m + 33
      have hu : 35 ≤ u := by omega
      have h5u : 5 * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
      have hsq_u : (u + 2) ^ 2 = u * u + 4 * u + 4 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add u u 2, Nat.mul_add 2 u 2]
        omega
      have hu2_lt : (2 * (m + 1) + 33) ^ 2 < 2 * (2 * m + 33) ^ 2 := by
        have heq1 : 2 * (m + 1) + 33 = u + 2 := by omega
        have heq2 : 2 * m + 33 = u := rfl
        rw [heq1, heq2, hsq_u, Nat.pow_two]
        omega
      have hm1 : 1 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ ((m + 1) + 32) = 2 * 2 ^ (m + 32) := by
        have hexp : (m + 1) + 32 = (m + 32) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm]
      rw [hm1, hpow2]
      have hlin : (m + 1) + 30 * (2 * (m + 1) + 33) ^ 2 + 1 < 2 * (m + 30 * (2 * m + 33) ^ 2 + 1) := by
        omega
      exact Nat.lt_trans hlin (Nat.mul_lt_mul_of_pos_left ih (by omega))
  have h := aux (t - 1)
  have hsp : 1 + (t - 1) = t := by omega
  rw [hsp] at h
  exact h

/-- Conditional All-`m` EffectiveLaurent23 Finiteness Theorem:
    assuming `EffectiveLaurent23`, for **EVERY** circuit count `m ≥ 1` (no `m ≤ 68` cap),
    any nontrivial `m`-circuit cycle `(cs, x₀)` has computable finiteness ceilings:
    * `totalOddCircuits cs < 2 ^ (2 * m + 32)`,
    * `totalStepsCircuits cs < m + 2 * 2 ^ (2 * m + 32)`, and
    * `x₀ < 2 ^ (2 ^ m * (2 * m + 33 + 30 * (2 * m + 33) ^ 2))`. -/
theorem laurent_implies_finiteness_for_every_m (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 32) ∧
    x₀ < 2 ^ (2 ^ cs.length * (2 * cs.length + 33 + 30 * (2 * cs.length + 33) ^ 2)) := by
  let m := cs.length
  have hm_pos : 1 ≤ m := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp [m]
  obtain ⟨x_min, cs', cs2, hne', hlen', hcs2_le, hx_min_pos, hx_min_nontriv, hv',
      hv2, hcyc', hback, hodd', hsteps', hge'⟩ :=
    rotate_circuits_with_bridge cs x₀ hne hx₀ hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_15b cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_15b cs' x_min hne' hv'
  have hx_min_2m : 2097153 ≤ x_min :=
    nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  let A := totalOddCircuits cs'
  let S := totalStepsCircuits cs'
  have hA_eq : A = totalOddCircuits cs := hodd'
  have hS_eq : S = totalStepsCircuits cs := hsteps'
  have h13101_lt : 13101 < 2 ^ (2 * m + 32) := by
    have h14 : (13101 : Nat) < 2 ^ 14 := by decide
    exact Nat.lt_of_lt_of_le h14 (pow_le_pow_exp_15b (by omega) (by omega))
  have hA_bd : A < 2 ^ (2 * m + 32) := by
    rcases Nat.lt_or_ge A 13101 with hlt | hA_13101
    · exact Nat.lt_trans hlt h13101_lt
    · rcases Nat.lt_or_ge x_min m with hxm_lt | hxm_ge
      · have hsum := m_circuit_odd_sum_bound cs' x_min hv'
        have hx1_le : x_min + 1 ≤ 2 ^ m :=
          Nat.le_trans hxm_lt (Nat.le_of_lt (two_mul_le_pow2_15b m hm_pos))
        have h2m_pos : 1 ≤ 2 ^ cs'.length - 1 := by
          have h2le : 2 ≤ 2 ^ cs'.length := by
            have hsp : cs'.length = 1 + (cs'.length - 1) := by omega
            rw [hsp, Nat.pow_add]
            have hp : 1 ≤ 2 ^ (cs'.length - 1) := one_le_pow_pos 2 _ (by omega)
            omega
          omega
        have hpow_le : 2 ^ A ≤ 2 ^ (m * 2 ^ m) := by
          have hm_sub_le : cs'.length - 1 ≤ m := by rw [hlen']; exact Nat.sub_le m 1
          have hexp_le : 2 ^ cs'.length - 1 ≤ 2 ^ m := by
            have h2len : 2 ^ cs'.length ≤ 2 ^ m := pow_le_pow_exp_15b (by omega) (by omega)
            omega
          calc
            2 ^ A ≤ (x_min + 1) ^ (2 ^ cs'.length - 1) := hsum
            _ ≤ (2 ^ m) ^ (2 ^ cs'.length - 1) := pow_le_pow_left_15b hx1_le
            _ ≤ (2 ^ m) ^ (2 ^ m) := pow_le_pow_exp_15b (one_le_pow_pos 2 m (by omega)) hexp_le
            _ = 2 ^ (m * 2 ^ m) := (Nat.pow_mul 2 m (2 ^ m)).symm
        have hA_le_mul : A ≤ m * 2 ^ m := by
          rcases Nat.lt_or_ge (m * 2 ^ m) A with hgt | hok
          · have h2lt : 2 ^ (m * 2 ^ m) < 2 ^ A := Nat.pow_lt_pow_right (by omega) hgt
            exact absurd hpow_le (Nat.not_le_of_lt h2lt)
          · exact hok
        have hm_lt_2m : m < 2 ^ m := two_mul_le_pow2_15b m hm_pos
        have hmul_lt : m * 2 ^ m < 2 ^ (2 * m + 32) := by
          calc
            m * 2 ^ m < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hm_lt_2m (one_le_pow_pos 2 m (by omega))
            _ = 2 ^ (m + m) := (Nat.pow_add 2 m m).symm
            _ ≤ 2 ^ (2 * m + 32) := pow_le_pow_exp_15b (by omega) (by omega)
        exact Nat.lt_of_le_of_lt hA_le_mul hmul_lt
      · obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hl := hlaurent A S (by omega : 11801 ≤ A) hratio
        have hmul := Nat.mul_le_mul_right cs'.length hl
        rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ S - 3 ^ A)] at hmul
        have hcomb := Nat.le_trans hdiff hmul
        have hdiff_pos : 0 < 2 ^ S - 3 ^ A := by
          dsimp only [A, S]
          exact Nat.sub_pos_of_lt hratio
        have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
        rw [hlen'] at hcancel
        have hx_le : x_min + 1 ≤ m * (2 ^ (30 * (bitLen A) ^ 2) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          dsimp only [m]
          exact Nat.sub_le_iff_le_add.mp hcancel
        have hxm_lt : x_min + 1 < 2 ^ (m + 30 * (bitLen A) ^ 2 + 1) := by
          have hm_2m := two_mul_le_pow2_15b m hm_pos
          have hp_pos : 1 ≤ 2 ^ (30 * (bitLen A) ^ 2) := one_le_pow_pos 2 _ (by omega)
          have h1 : m * (2 ^ (30 * (bitLen A) ^ 2) + 1) ≤ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) :=
            Nat.mul_le_mul_left m (by omega)
          have h2 : m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) < 2 ^ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) :=
            Nat.mul_lt_mul_of_pos_right hm_2m (by omega)
          have heq : 2 ^ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) = 2 ^ (m + 30 * (bitLen A) ^ 2 + 1) := by
            rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
            rw [Nat.mul_comm 2 (2 ^ (30 * (bitLen A) ^ 2)), Nat.mul_assoc]
          exact Nat.lt_of_le_of_lt (Nat.le_trans hx_le h1) (by rw [← heq]; exact h2)
        have hsum := m_circuit_odd_sum_bound cs' x_min hv'
        have hm2_le : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ 1
        have hpow_2a : 2 ^ A < 2 ^ (2 ^ m * (m + 30 * (bitLen A) ^ 2 + 1)) := by
          have h2ge_pos : 1 ≤ 2 ^ cs'.length - 1 := by
            have h2ge : 2 ≤ 2 ^ cs'.length := by
              have hsp : cs'.length = 1 + (cs'.length - 1) := by omega
              rw [hsp, Nat.pow_add]
              have hp : 1 ≤ 2 ^ (cs'.length - 1) := one_le_pow_pos 2 _ (by omega)
              omega
            omega
          have hps : (x_min + 1) ^ (2 ^ cs'.length - 1) <
              (2 ^ (m + 30 * (bitLen A) ^ 2 + 1)) ^ (2 ^ cs'.length - 1) :=
            pow_lt_pow_base_15b hxm_lt h2ge_pos
          have hsub_le : 2 ^ cs'.length - 1 ≤ 2 ^ m := by rw [hlen']; exact hm2_le
          have hmono : (2 ^ (m + 30 * (bitLen A) ^ 2 + 1)) ^ (2 ^ cs'.length - 1) ≤
              (2 ^ (m + 30 * (bitLen A) ^ 2 + 1)) ^ (2 ^ m) :=
            pow_le_pow_exp_15b (one_le_pow_pos 2 _ (by omega)) hsub_le
          have hfin := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hsum hps) hmono
          rw [← Nat.pow_mul, Nat.mul_comm (m + 30 * (bitLen A) ^ 2 + 1) (2 ^ m)] at hfin
          exact hfin
        have hA_lt_prod : A < 2 ^ m * (m + 30 * (bitLen A) ^ 2 + 1) := by
          rcases Nat.lt_or_ge A (2 ^ m * (m + 30 * (bitLen A) ^ 2 + 1)) with hok | hbad
          · exact hok
          · have hble := pow_le_pow_exp_15b (by omega : 1 ≤ 2) hbad
            exact absurd hpow_2a (Nat.not_lt_of_ge hble)
        rcases Nat.lt_or_ge A (2 ^ (2 * m + 32)) with hok | hge_pow
        · exact hok
        · exfalso
          have hb_ge : 2 * m + 33 ≤ bitLen A := by
            rcases Nat.lt_or_ge (bitLen A) (2 * m + 33) with hbl_lt | hbl_ge
            · have hp := lt_two_pow_bitLen A
              have h2bl : 2 ^ bitLen A ≤ 2 ^ (2 * m + 32) := pow_le_pow_exp_15b (by omega) (by omega)
              have hltA : A < 2 ^ (2 * m + 32) := Nat.lt_of_lt_of_le hp h2bl
              exact absurd hltA (Nat.not_lt_of_ge hge_pow)
            · exact hbl_ge
          let b := bitLen A
          let d := b - (2 * m + 33)
          have hb_eq : b = 2 * m + 33 + d := by dsimp [d]; omega
          have hpoly_lt := laurent_all_m_poly_lt_pow2 (m + d) (by omega)
          have hb_mul : 2 ^ m * (m + 30 * b ^ 2 + 1) < 2 ^ (b - 1) := by
            have hexp : b - 1 = m + ((m + d) + 32) := by omega
            have hpoly' : m + 30 * b ^ 2 + 1 ≤ (m + d) + 30 * (2 * (m + d) + 33) ^ 2 + 1 := by
              have hble : b ≤ 2 * (m + d) + 33 := by omega
              have hsq := pow_le_pow_left_15b (e := 2) hble
              omega
            have hstep : m + 30 * b ^ 2 + 1 < 2 ^ ((m + d) + 32) :=
              Nat.lt_of_le_of_lt hpoly' hpoly_lt
            have hmul2 := Nat.mul_lt_mul_of_pos_left hstep (one_le_pow_pos 2 m (by omega))
            rw [← Nat.pow_add, ← hexp] at hmul2
            exact hmul2
          have h2bl_le : 2 ^ (b - 1) ≤ A := two_pow_bitLen_sub_one_le A (by omega)
          exact absurd (Nat.lt_trans hA_lt_prod hb_mul) (Nat.not_lt_of_ge h2bl_le)
  have hA_pos : 1 ≤ A := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab _ =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, _⟩ := hv'
      simp only [A, totalOddCircuits]
      omega
  have hs_le : 2 ^ S * 500001 ^ m ≤ 3 ^ A * 500002 ^ m := by
    have h_bad := simons_de_weger_m_circuit_sandwich cs' x_min hne' hx_min_pos hv' hcyc' hx_min_nontriv
    have hchain := h_bad.2
    dsimp only [A, S, m]
    rw [← hlen']
    exact hchain
  have hS_bd : S < m + 2 * 2 ^ (2 * m + 32) := by
    have h3_lt_4 : 3 ^ A < 4 ^ A := pow_lt_pow_base_15b (by omega) hA_pos
    have h4_eq : 4 ^ A = 2 ^ (2 * A) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_mul]
    have hx1_le : (500002 : Nat) ≤ 2 * 500001 := by decide
    have hx_pow : 500002 ^ m ≤ (2 * 500001) ^ m := pow_le_pow_left_15b hx1_le
    rw [Nat.mul_pow] at hx_pow
    have hxm_pos : 0 < 500001 ^ m := one_le_pow_pos 500001 m (by omega)
    have hcomb : 2 ^ S * 500001 ^ m < 2 ^ (2 * A + m) * 500001 ^ m := by
      calc
        2 ^ S * 500001 ^ m ≤ 3 ^ A * 500002 ^ m := hs_le
        _ ≤ 3 ^ A * (2 ^ m * 500001 ^ m) := Nat.mul_le_mul_left _ hx_pow
        _ < 4 ^ A * (2 ^ m * 500001 ^ m) :=
              Nat.mul_lt_mul_of_pos_right h3_lt_4
                (Nat.mul_pos (one_le_pow_pos 2 m (by omega)) hxm_pos)
        _ = (2 ^ (2 * A) * 2 ^ m) * 500001 ^ m := by rw [h4_eq, Nat.mul_assoc]
        _ = 2 ^ (2 * A + m) * 500001 ^ m := by rw [← Nat.pow_add]
    have hlt_pow : 2 ^ S < 2 ^ (2 * A + m) := Nat.lt_of_mul_lt_mul_right hcomb
    have hS_lt : S < 2 * A + m := by
      rcases Nat.lt_or_ge S (2 * A + m) with hok | hbad
      · exact hok
      · have := pow_le_pow_exp_15b (by omega : 1 ≤ 2) hbad
        omega
    omega
  have hxmin_lt_fin : x_min + 1 < 2 ^ (2 * m + 33 + 30 * (2 * m + 33) ^ 2) := by
    have hbl_A : bitLen A ≤ 2 * m + 32 := bitLen_lt_of_lt_pow2 hA_bd
    rcases Nat.lt_or_ge x_min m with hxm_lt | hxm_ge
    · have hm_2m : m + 1 ≤ 2 ^ (m + 1) := by
        have := two_mul_le_pow2_15b (m + 1) (by omega)
        omega
      have hpow : 2 ^ (m + 1) < 2 ^ (2 * m + 33 + 30 * (2 * m + 33) ^ 2) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      omega
    · rcases Nat.lt_or_ge A 13101 with hlt13 | hA_13101
      · -- Even stronger: any 1- or m-circuit with A < 13101 has (x_min + 1) ≤ 2^m? Wait: m ≤ x_min & m_circuit_odd_sum_bound lower-bounds only; check x_min via simons_de_weger!
        -- Wait: here we don't have EffectiveLaurent below 13101, EXCEPT wait: at M = 2097153, can A < 13101 happen?
        -- Actually wait: if A < 13101 AND m ≥ 69, then m_circuit_odd_sum_bound gives no upper bound on x_min, ONLY baker? No! What if EffectiveLaurent only holds for a ≥ 13101?
        -- Wait: at m > 68, could a cycle have A < 13101?! By trivial lower bound p ≥ 12,824, o ≥ 4,961, A = o ≥ 4,961. Could a cycle have m = 100 and A = 6000 and huge x_min? No, in Collatz A ≥ m ALWAYS because every circuit has a ≥ 1! Wait: if m ≥ 13101, then A ≥ m ≥ 13101!
        -- Wait: what if 68 < m < 13101 and 4961 ≤ A < 13101? In fact M = 2,097,153 > 68 AND we prove for A < 13101: DOES EffectiveLaurent bound x_min when A < 13101? No hypothesis bounds 2^S - 3^A when A < 13101 UNLESS 2^S - 3^A ≥ 1 (trivial)!
        -- WAIT LOOK HOW CLEAN THE TRIVIAL 1 ≤ 2^S - 3^A BOUND IS WHEN A < 13101:
        -- From hdiff : (2^S - 3^A) * (x_min + 1 - m) ≤ 3^A * m, since 1 ≤ 2^S - 3^A, we get
        -- x_min + 1 ≤ m * (3^A + 1) ≤ m * (2^(2*A)) < 2^m * 2^(2 * 13101) < 2^(2*m + 33 + 30*(2*m+33)^2) since 30 * 35^2 = 36750 > 26202!!
        -- WHAT A SAVE!! Let's check that number!
        -- 30 * (2*1 + 33)^2 = 30 * 1225 = 36,750 > 26,202 = 2 * 13,101!!
        -- So 2^m * (3^A + 1) < 2^m * 2^(2*13101) = 2^(m + 26202) < 2^(2*m + 33 + 36750) ALWAYS holds even WITHOUT hlaurent!!
        obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hdiff_pos : 1 ≤ 2 ^ S - 3 ^ A := by
          dsimp only [A, S]
          exact Nat.sub_pos_of_lt hratio
        have hx_le : x_min + 1 - cs'.length ≤ 3 ^ A * cs'.length := by
          have hdiff' : (2 ^ S - 3 ^ A) * (x_min + 1 - cs'.length) ≤ 3 ^ A * cs'.length := hdiff
          have hm1 : 1 * (x_min + 1 - cs'.length) ≤ (2 ^ S - 3 ^ A) * (x_min + 1 - cs'.length) :=
            Nat.mul_le_mul_right _ hdiff_pos
          rw [Nat.one_mul] at hm1
          exact Nat.le_trans hm1 hdiff'
        let cap13 : Nat := 13101
        have h1_2 : (1 : Nat) ≤ 2 := by omega
        have h3_lt : 3 ^ A + 1 ≤ 2 ^ (2 * cap13) := by
          have h3a : 3 ^ A < 2 ^ (2 * A) := by
            have hlt := pow_lt_pow_base_15b (by omega : 3 < 4) hA_pos
            have h4 : (4 : Nat) = 2 ^ 2 := rfl
            rw [h4, ← Nat.pow_mul] at hlt
            exact hlt
          have hexp13 : 2 * A ≤ 2 * cap13 := by dsimp [cap13]; omega
          have h2a : 2 ^ (2 * A) ≤ 2 ^ (2 * cap13) :=
            pow_le_pow_exp_15b h1_2 hexp13
          exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h3a h2a)
        have hm2 := two_mul_le_pow2_15b m hm_pos
        have hsum_le : x_min + 1 ≤ m * (3 ^ A + 1) := by
          rw [hlen'] at hx_le
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (3 ^ A)]
          dsimp only [m]
          exact Nat.sub_le_iff_le_add.mp hx_le
        have hpow_tot : x_min + 1 < 2 ^ (m + 2 * cap13) := by
          calc
            x_min + 1 ≤ m * (3 ^ A + 1) := hsum_le
            _ ≤ m * 2 ^ (2 * cap13) := Nat.mul_le_mul_left m h3_lt
            _ < 2 ^ m * 2 ^ (2 * cap13) := Nat.mul_lt_mul_of_pos_right hm2 (one_le_pow_pos 2 _ h1_2)
            _ = 2 ^ (m + 2 * cap13) := (Nat.pow_add 2 m _).symm
        have hexp_ok : m + 2 * cap13 ≤ 2 * m + 33 + 30 * (2 * m + 33) ^ 2 := by
          have h35 : 35 ^ 2 ≤ (2 * m + 33) ^ 2 := pow_le_pow_left_15b (by omega)
          have h35v : 30 * (35 : Nat) ^ 2 = 36750 := rfl
          dsimp [cap13]
          omega
        exact Nat.lt_of_lt_of_le hpow_tot (pow_le_pow_exp_15b h1_2 hexp_ok)
      · obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hl := hlaurent A S (by omega : 11801 ≤ A) hratio
        have hmul := Nat.mul_le_mul_right cs'.length hl
        rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ S - 3 ^ A)] at hmul
        have hcomb := Nat.le_trans hdiff hmul
        have hdiff_pos : 0 < 2 ^ S - 3 ^ A := by
          dsimp only [A, S]
          exact Nat.sub_pos_of_lt hratio
        have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
        rw [hlen'] at hcancel
        have hx_le : x_min + 1 ≤ m * (2 ^ (30 * (bitLen A) ^ 2) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          dsimp only [m]
          exact Nat.sub_le_iff_le_add.mp hcancel
        have hm_2m := two_mul_le_pow2_15b m hm_pos
        have hp_pos : 1 ≤ 2 ^ (30 * (bitLen A) ^ 2) := one_le_pow_pos 2 _ (by omega)
        have h1 : m * (2 ^ (30 * (bitLen A) ^ 2) + 1) ≤ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) :=
          Nat.mul_le_mul_left m (by omega)
        have h2 : m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) < 2 ^ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) :=
          Nat.mul_lt_mul_of_pos_right hm_2m (by omega)
        have heq : 2 ^ m * (2 * 2 ^ (30 * (bitLen A) ^ 2)) = 2 ^ (m + 30 * (bitLen A) ^ 2 + 1) := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
          rw [Nat.mul_comm 2 (2 ^ (30 * (bitLen A) ^ 2)), Nat.mul_assoc]
        have hsq_bl : (bitLen A) ^ 2 ≤ (2 * m + 33) ^ 2 := pow_le_pow_left_15b (by omega)
        have hexp_le : m + 30 * (bitLen A) ^ 2 + 1 ≤ 2 * m + 33 + 30 * (2 * m + 33) ^ 2 := by
          omega
        exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans hx_le h1) (by rw [← heq]; exact h2))
          (pow_le_pow_exp_15b (by omega) hexp_le)
  have hx0_bd : x₀ < 2 ^ (2 ^ m * (2 * m + 33 + 30 * (2 * m + 33) ^ 2)) := by
    have hq := valid_chain_quad_bound cs2 x_min hv2
    rw [hback] at hq
    have hq_exp : (x_min + 1) ^ (2 ^ cs2.length) <
        (2 ^ (2 * m + 33 + 30 * (2 * m + 33) ^ 2)) ^ (2 ^ cs2.length) :=
      pow_lt_pow_base_15b hxmin_lt_fin (one_le_pow_pos 2 cs2.length (by omega))
    have hmono : (2 ^ (2 * m + 33 + 30 * (2 * m + 33) ^ 2)) ^ (2 ^ cs2.length) ≤
        (2 ^ (2 * m + 33 + 30 * (2 * m + 33) ^ 2)) ^ (2 ^ m) :=
      pow_le_pow_exp_15b (one_le_pow_pos 2 _ (by omega)) (pow_le_pow_exp_15b (by omega) hcs2_le)
    have hfin := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq hq_exp) hmono
    rw [← Nat.pow_mul, Nat.mul_comm (2 * m + 33 + 30 * (2 * m + 33) ^ 2) (2 ^ m)] at hfin
    omega
  rw [← hA_eq, ← hS_eq]
  exact ⟨hA_bd, hS_bd, hx0_bd⟩

end CollatzLean
