import CollatzLean.CircuitTelescoping

namespace CollatzLean

/-!
# Phase 16B: Higher Convergents (`205k` Period Bound, `91` Circuits, & Baker `m ≤ 12` Closure)

Pushes the Diophantine rational-approximation engine of `LaurentSimonsDeWeger.lean` and
`CircuitTelescoping.lean` beyond `(665, 1054)` to the higher continued-fraction convergents of
`log₂(3)`: `(15601, 24727)`, `(31867, 50508)`, `(47468, 75235)`, `(79335, 125743)`, and
`(111202, 176251)`:

1. **`simons_de_weger_91_circuits_bound`:**
   Extends the `m ≤ 68` ceiling (`p ≥ 40,328`) all the way to **`m ≤ 91`** circuits modulo `M = 2^21`.
2. **`simons_de_weger_low_circuits_high_period`:**
   For any nontrivial cycle with **`cs.length ≤ 22`**, forces:
   **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and Collatz period
   **`205,078 ≤ totalCollatzPeriodCircuits cs`** (`5×` above `40,328`).
3. **`steiner_one_circuit_high_bound`:**
   Upgrades the unconditional Steiner `1`-circuit bound to **`111,203 ≤ a`**, **`176,252 ≤ a + b`**,
   Collatz period **`287,455 ≤ 2a + b`**, and starting vertex **`2^111203 - 1 ≤ n`**.
4. **`baker_implies_no_nontrivial_le_twelve_circuits`:**
   Extends `EffectiveBaker23` cycle exclusion from `1 ≤ m ≤ 9` to all **`1 ≤ m ≤ 12`** circuits.
-/

private theorem pow_le_pow_left_16b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_16b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_16b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_16b {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_16b hlt he
    omega
  · exact hle

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054 : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_ub : 3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

set_option exponentiation.threshold 32768 in
private theorem conv_15601_24727 : 3 ^ 15601 < 2 ^ 24727 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508 : 2 ^ 50508 < 3 ^ 31867 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_ub : 3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

set_option exponentiation.threshold 131072 in
private theorem conv_47468_75235 : 3 ^ 47468 < 2 ^ 75235 := by decide

set_option exponentiation.threshold 131072 in
private theorem conv_79335_125743 : 3 ^ 79335 < 2 ^ 125743 := by decide

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251 : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 32768 in
private theorem conv_15601_2m : 3 ^ 15601 * 2097154 < 2 ^ 24727 * 2097132 := by decide

set_option exponentiation.threshold 131072 in
private theorem conv_47468_2m : 3 ^ 47468 * 2097154 < 2 ^ 75235 * 2097132 := by decide

set_option exponentiation.threshold 131072 in
private theorem conv_79335_2m : 3 ^ 79335 * 2097154 < 2 ^ 125743 * 2097153 := by decide

set_option exponentiation.threshold 32768 in
private theorem sdw91_d1_all_check :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 2097154 < 2 ^ (485 + 1054 * k) * 2097063))) = true := by
  decide

private theorem sdw91_d2_contra :
    2097154 * 22907 ^ 2 < 4 * 2036639 * 15107 ^ 2 := by
  decide

private theorem sdw22_d2_contra :
    2097154 * 137648 ^ 2 < 4 * 1396080 * 97981 ^ 2 := by
  decide

private theorem steiner1_d2_contra :
    2097154 * 137648 ^ 2 < 4 * 2065287 * 82047 ^ 2 := by
  decide

private theorem stern_brocot_pos_gap_16b (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_16b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_16b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_16b hratio hp
    omega

private theorem mul_sub_ge_base_16b (M a b : Nat) (hab : a + b ≤ M) :
    M * (M - (a + b)) ≤ (M - a) * (M - b) := by
  let r := M - (a + b)
  have hM : M = r + a + b := by dsimp [r]; omega
  have hMa : M - a = r + b := by omega
  have hMb : M - b = r + a := by omega
  have hMr : M - (a + b) = r := rfl
  rw [hMa, hMb, hMr]
  calc
    M * r = (r + a + b) * r := by rw [hM]
    _ = r * r + a * r + b * r := by rw [Nat.add_mul, Nat.add_mul]
    _ ≤ r * r + a * r + b * r + a * b := Nat.le_add_right _ _
    _ = (r + b) * (r + a) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r a, Nat.mul_comm b a, ← Nat.add_assoc]

private theorem gen_bernoulli_sub_16b (M m E : Nat) (hMm : E * m ≤ M) :
    M ^ E * (M - E * m) ≤ M * (M - m) ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    have hadd : (E + 1) * m = E * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have hEm : E * m ≤ M := by omega
    have ih' := ih hEm
    have hmul := Nat.mul_le_mul_right (M - m) ih'
    have hR : M * (M - m) ^ E * (M - m) = M * (M - m) ^ (E + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hbase := mul_sub_ge_base_16b M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem bernoulli_sq_16b (Q A : Nat) (_hQ : 1 ≤ Q) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have h1 := gen_bernoulli_sub_16b Q 1 (A / 2) (by omega)
  have h2 := gen_bernoulli_sub_16b Q 1 (A - A / 2) (by omega)
  rw [Nat.mul_one] at h1 h2
  have hprod := Nat.mul_le_mul h1 h2
  have hA : A / 2 + (A - A / 2) = A := by omega
  have hQ2 : Q * Q = Q ^ 2 := by rw [Nat.pow_two]
  have hL :
      (Q ^ (A / 2) * (Q - A / 2)) * (Q ^ (A - A / 2) * (Q - (A - A / 2))) =
        Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) := by
    calc
      (Q ^ (A / 2) * (Q - A / 2)) * (Q ^ (A - A / 2) * (Q - (A - A / 2)))
          = (Q ^ (A / 2) * Q ^ (A - A / 2)) * ((Q - A / 2) * (Q - (A - A / 2))) := by
              rw [Nat.mul_assoc (Q ^ (A / 2)), Nat.mul_left_comm (Q - A / 2), ← Nat.mul_assoc]
      _ = Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) := by rw [← Nat.pow_add, hA]
      _ = Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) := (Nat.mul_assoc _ _ _).symm
  have hR :
      (Q * (Q - 1) ^ (A / 2)) * (Q * (Q - 1) ^ (A - A / 2)) =
        Q ^ 2 * (Q - 1) ^ A := by
    calc
      (Q * (Q - 1) ^ (A / 2)) * (Q * (Q - 1) ^ (A - A / 2))
          = (Q * Q) * ((Q - 1) ^ (A / 2) * (Q - 1) ^ (A - A / 2)) := by
              rw [Nat.mul_assoc Q, Nat.mul_left_comm ((Q - 1) ^ (A / 2)), ← Nat.mul_assoc]
      _ = Q ^ 2 * (Q - 1) ^ A := by rw [hQ2, ← Nat.pow_add, hA]
  rw [hL, hR] at hprod
  exact hprod

private theorem sb_two_sided_d2_contra
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_16b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_16b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_16b (e := p) hlin
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S p,
      ← Nat.pow_mul, Nat.mul_comm A p] at hpowM
  have hprod_4 := Nat.mul_le_mul h4Q hpowM
  have hL_c :
      4 * (3 ^ (p * A) * (Q - 1) ^ A) * (2 ^ (p * S) * (M - m_step) ^ p) =
        (2 ^ (p * S) * 3 ^ (p * A)) * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
    calc
      4 * (3 ^ (p * A) * (Q - 1) ^ A) * (2 ^ (p * S) * (M - m_step) ^ p)
          = (3 ^ (p * A) * (4 * (Q - 1) ^ A)) * (2 ^ (p * S) * (M - m_step) ^ p) := by
              rw [Nat.mul_left_comm 4 (3 ^ (p * A))]
      _ = 3 ^ (p * A) * ((4 * (Q - 1) ^ A) * (2 ^ (p * S) * (M - m_step) ^ p)) :=
            Nat.mul_assoc _ _ _
      _ = 3 ^ (p * A) * (2 ^ (p * S) * ((4 * (Q - 1) ^ A) * (M - m_step) ^ p)) := by
            rw [Nat.mul_left_comm (4 * (Q - 1) ^ A)]
      _ = (3 ^ (p * A) * 2 ^ (p * S)) * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
            rw [← Nat.mul_assoc, Nat.mul_assoc 4]
      _ = (2 ^ (p * S) * 3 ^ (p * A)) * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
            rw [Nat.mul_comm (3 ^ (p * A))]
  have hR_c :
      (2 ^ (p * S) * Q ^ A) * (3 ^ (p * A) * M ^ p) =
        (2 ^ (p * S) * 3 ^ (p * A)) * (Q ^ A * M ^ p) := by
    calc
      (2 ^ (p * S) * Q ^ A) * (3 ^ (p * A) * M ^ p)
          = 2 ^ (p * S) * (Q ^ A * (3 ^ (p * A) * M ^ p)) := Nat.mul_assoc _ _ _
      _ = 2 ^ (p * S) * (3 ^ (p * A) * (Q ^ A * M ^ p)) := by rw [Nat.mul_left_comm (Q ^ A)]
      _ = (2 ^ (p * S) * 3 ^ (p * A)) * (Q ^ A * M ^ p) := (Nat.mul_assoc _ _ _).symm
  rw [hL_c, hR_c] at hprod_4
  have hpos_p : 0 < 2 ^ (p * S) * 3 ^ (p * A) :=
    Nat.mul_pos (one_le_pow_pos 2 _ (by omega)) (one_le_pow_pos 3 _ (by omega))
  have hmain := Nat.le_of_mul_le_mul_left hprod_4 hpos_p
  have hbernM := gen_bernoulli_sub_16b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_16b Q A hQ hAQ
  have hC_sq : C_lo ^ 2 ≤ (Q - A / 2) * (Q - (A - A / 2)) := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hC1 hC2
  have hbernQ' : Q ^ A * C_lo ^ 2 ≤ Q ^ 2 * (Q - 1) ^ A := by
    have hl := Nat.mul_le_mul_left (Q ^ A) hC_sq
    rw [← Nat.mul_assoc] at hl
    exact Nat.le_trans hl hbernQ
  have hLHS :
      (4 * D_lo * C_lo ^ 2) * (M ^ p * Q ^ A) ≤
        M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
    have hp2 := Nat.mul_le_mul hbernM' hbernQ'
    have hm4 := Nat.mul_le_mul_left 4 hp2
    have hL_eq :
        4 * ((M ^ p * D_lo) * (Q ^ A * C_lo ^ 2)) =
          (4 * D_lo * C_lo ^ 2) * (M ^ p * Q ^ A) := by
      calc
        4 * ((M ^ p * D_lo) * (Q ^ A * C_lo ^ 2))
            = 4 * (D_lo * (M ^ p * (Q ^ A * C_lo ^ 2))) := by
                rw [Nat.mul_comm (M ^ p) D_lo, Nat.mul_assoc D_lo]
        _ = 4 * (D_lo * (C_lo ^ 2 * (M ^ p * Q ^ A))) := by
              rw [Nat.mul_comm (Q ^ A) (C_lo ^ 2), Nat.mul_left_comm (M ^ p)]
        _ = (4 * D_lo * C_lo ^ 2) * (M ^ p * Q ^ A) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hR_eq :
        4 * ((M * (M - m_step) ^ p) * (Q ^ 2 * (Q - 1) ^ A)) =
          M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
      calc
        4 * ((M * (M - m_step) ^ p) * (Q ^ 2 * (Q - 1) ^ A))
            = 4 * (M * ((M - m_step) ^ p * (Q ^ 2 * (Q - 1) ^ A))) := by
                rw [Nat.mul_assoc M]
        _ = 4 * (M * (Q ^ 2 * ((M - m_step) ^ p * (Q - 1) ^ A))) := by
              rw [Nat.mul_left_comm ((M - m_step) ^ p)]
        _ = 4 * ((M * Q ^ 2) * ((M - m_step) ^ p * (Q - 1) ^ A)) := by
              rw [Nat.mul_assoc M (Q ^ 2)]
        _ = (M * Q ^ 2) * (4 * ((M - m_step) ^ p * (Q - 1) ^ A)) :=
              Nat.mul_left_comm 4 (M * Q ^ 2) _
        _ = M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
              rw [Nat.mul_comm ((M - m_step) ^ p), Nat.mul_assoc 4]
    rw [hL_eq, hR_eq] at hm4
    exact hm4
  have hRHS :
      M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) ≤
        M * Q ^ 2 * (M ^ p * Q ^ A) := by
    rw [Nat.mul_comm (Q ^ A) (M ^ p)] at hmain
    exact Nat.mul_le_mul_left (M * Q ^ 2) hmain
  have htot := Nat.le_trans hLHS hRHS
  have hpos_MQ : 0 < M ^ p * Q ^ A :=
    Nat.mul_pos (one_le_pow_pos M p (by omega)) (one_le_pow_pos Q A hQ)
  have hfinal := Nat.le_of_mul_le_mul_right htot hpos_MQ
  omega

private theorem allOddSteps_collatz_eq (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨hxodd, hr'⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have h2s : iterCollatz 2 x = shortcutStep x := by
      simp only [iterCollatz, h1, h2]
      unfold shortcutStep
      split <;> omega
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2s]
    exact iha (shortcutStep x) hr'

private theorem allEvenSteps_collatz_eq (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => rfl
  | succ b ihb =>
    obtain ⟨hyev, hf'⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hs : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have h1s : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hs]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, iterShortcut_add, h1s]
    exact ihb (shortcutStep y) hf'

private theorem totalCollatzPeriod_eq_odd_add_steps_16b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_16b :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  intro cs
  induction cs with
  | nil => intro x _; rfl
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := allOddSteps_collatz_eq a x hodd
    have hf := allEvenSteps_collatz_eq b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_16b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem allStartsGe_mono_16b (M1 M2 : Nat) (hM : M1 ≤ M2) :
    ∀ cs x, AllStartsGe M2 cs x → AllStartsGe M1 cs x := by
  intro cs
  induction cs with
  | nil => intro x h; exact h
  | cons ab rest ih =>
    intro x h
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := h
    exact ⟨Nat.le_trans hM hx, ih (iterShortcut (a + b) x) hrest⟩

private theorem valid_sandwich_at_2m (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm_le : cs.length ≤ 2097153) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2097154 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2097154 := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_16b cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_16b cs' x_min hne' hv'
  have hx_min_2m : 2097153 ≤ x_min :=
    nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  have hge2m : AllStartsGe 2097153 cs' x_min :=
    allStartsGe_mono_16b 2097153 x_min hx_min_2m cs' x_min hge'
  obtain ⟨hratio, _, _, hdiff⟩ :=
    m_circuit_vertex_squeeze 2097153 cs' x_min hne' (by decide) (by omega) hx_min_pos
      hge2m hv' hcyc' hx_min_nontriv
  have hA_pos : 1 ≤ totalOddCircuits cs' := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab _ =>
      obtain ⟨ha, _⟩ := hv'
      simp only [totalOddCircuits]
      omega
  have hlin :
      2 ^ totalStepsCircuits cs' * (2097154 - cs'.length) ≤ 3 ^ totalOddCircuits cs' * 2097154 := by
    have hsplit : 2097154 = cs'.length + (2097154 - cs'.length) := by omega
    have h3_le : 3 ^ totalOddCircuits cs' ≤ 2 ^ totalStepsCircuits cs' := Nat.le_of_lt hratio
    have hsub_add :
        2 ^ totalStepsCircuits cs' * (2097154 - cs'.length) =
          (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs') * (2097154 - cs'.length) +
            3 ^ totalOddCircuits cs' * (2097154 - cs'.length) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h3_le]
    have hR :
        3 ^ totalOddCircuits cs' * cs'.length + 3 ^ totalOddCircuits cs' * (2097154 - cs'.length) =
          3 ^ totalOddCircuits cs' * 2097154 := by
      rw [← Nat.mul_add, ← hsplit]
    rw [hsub_add, ← hR]
    exact Nat.add_le_add_right hdiff _
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hlen', hodd', hsteps'] at hlin
  exact ⟨hA_pos, hratio, hlin⟩

private theorem dioph_665_1054_d1 (A S : Nat) (hA : A < 15601)
    (heq_d1 : 665 * S = 1054 * A + 1) :
    ∃ k, k < 23 ∧ A = 306 + 665 * k ∧ S = 485 + 1054 * k := by
  have hmod : 665 * (359 * S) = 665 * (569 * A) + (A + 359) := by
    have h359 : 359 * 1054 = 665 * 569 + 1 := by decide
    calc
      665 * (359 * S) = 359 * (665 * S) := by rw [Nat.mul_left_comm]
      _ = 359 * (1054 * A + 1) := by rw [heq_d1]
      _ = (359 * 1054) * A + 359 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (665 * 569 + 1) * A + 359 := by rw [h359]
      _ = 665 * (569 * A) + (A + 359) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  let q := 359 * S - 569 * A
  have hq_pos : 1 ≤ q := by
    have hgt : 665 * (569 * A) < 665 * (359 * S) := by omega
    have hlt' := Nat.lt_of_mul_lt_mul_left hgt
    omega
  have hA359 : A + 359 = 665 * q := by
    have hsub : 665 * q = 665 * (359 * S) - 665 * (569 * A) := Nat.mul_sub 665 (359 * S) (569 * A)
    omega
  have hS485 : S = 485 + 1054 * (q - 1) := by omega
  refine ⟨q - 1, by omega, by omega, hS485⟩

private theorem dioph_31867_50508_d1 (A S : Nat) (hA : A < 79335)
    (heq_d1 : 31867 * S = 50508 * A + 1) :
    (A = 15601 ∧ S = 24727) ∨ (A = 47468 ∧ S = 75235) := by
  have hc : 50508 * 16266 = 31867 * 25781 + 1 := by decide
  have hmul : 31867 * (16266 * S + 25781 * 16266) =
      31867 * (25781 * A + 25781 * 16266) + (A + 16266) := by
    calc
      31867 * (16266 * S + 25781 * 16266)
          = 16266 * (31867 * S) + 31867 * (25781 * 16266) := by
              rw [Nat.mul_add, Nat.mul_left_comm 31867 16266 S]
      _ = 16266 * (50508 * A + 1) + 31867 * (25781 * 16266) := by rw [heq_d1]
      _ = (50508 * 16266) * A + 16266 + 31867 * (25781 * 16266) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 16266 50508]
      _ = (31867 * 25781 + 1) * A + 16266 + 31867 * (25781 * 16266) := by rw [hc]
      _ = 31867 * (25781 * A + 25781 * 16266) + (A + 16266) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 31867 25781 A, Nat.add_assoc,
                Nat.add_assoc (31867 * (25781 * A)) A, Nat.add_comm 16266 _,
                ← Nat.add_assoc A (31867 * (25781 * 16266)) 16266,
                Nat.add_comm A (31867 * (25781 * 16266)),
                Nat.add_assoc (31867 * (25781 * 16266)) A 16266,
                ← Nat.add_assoc (31867 * (25781 * A)), ← Nat.mul_add 31867]
  let L := 16266 * S + 25781 * 16266
  let R := 25781 * A + 25781 * 16266
  have hLR : R < L := by
    apply Nat.lt_of_mul_lt_mul_left (a := 31867)
    change 31867 * R < 31867 * L
    rw [hmul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos (A + 16265))
  let q := L - R
  have hq_pos : 1 ≤ q := Nat.sub_pos_of_lt hLR
  have hAq : A + 16266 = 31867 * q := by
    have hsub : 31867 * q = 31867 * L - 31867 * R := Nat.mul_sub 31867 L R
    have hL_lt : 31867 * R ≤ 31867 * L := Nat.mul_le_mul_left 31867 (Nat.le_of_lt hLR)
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact hsub.symm
  have ⟨q', hAq'⟩ : ∃ q' : Nat, A + 16266 = 31867 * q' := ⟨q, hAq⟩
  clear hAq hq_pos q hLR hmul hc L R
  have hq_lt3 : q' < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 31867)
    calc
      31867 * q' = A + 16266 := hAq'.symm
      _ < 79335 + 16266 := Nat.add_lt_add_right hA 16266
      _ = 31867 * 3 := by decide
  have hq_pos' : 1 ≤ q' := by
    have : 0 < 31867 * q' := by rw [← hAq']; omega
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at this; omega)
  have hq_12 : q' = 1 ∨ q' = 2 := by
    clear heq_d1 hAq' hA
    omega
  rcases hq_12 with rfl | rfl
  · have hA1 : A = 15601 := by
      clear heq_d1 hA hq_pos' hq_lt3
      omega
    have hS1 : S = 24727 := by
      have h1 : 31867 * S = 31867 * 24727 := by rw [heq_d1, hA1]
      exact Nat.mul_left_cancel (by decide : 0 < 31867) h1
    exact Or.inl ⟨hA1, hS1⟩
  · have hA2 : A = 47468 := by
      clear heq_d1 hA hq_pos' hq_lt3
      omega
    have hS2 : S = 75235 := by
      have h2 : 31867 * S = 31867 * 75235 := by rw [heq_d1, hA2]
      exact Nat.mul_left_cancel (by decide : 0 < 31867) h2
    exact Or.inr ⟨hA2, hS2⟩

private theorem dioph_31867_50508_d1_111203 (a s : Nat) (ha_lo : 79335 ≤ a) (ha_hi : a < 111203)
    (heq_d1 : 31867 * s = 50508 * a + 1) :
    (a = 79335 ∧ s = 125743) ∨ (a = 111202 ∧ s = 176251) := by
  have hc : 50508 * 16266 = 31867 * 25781 + 1 := by decide
  have hmul : 31867 * (16266 * s + 25781 * 16266) =
      31867 * (25781 * a + 25781 * 16266) + (a + 16266) := by
    calc
      31867 * (16266 * s + 25781 * 16266)
          = 16266 * (31867 * s) + 31867 * (25781 * 16266) := by
              rw [Nat.mul_add, Nat.mul_left_comm 31867 16266 s]
      _ = 16266 * (50508 * a + 1) + 31867 * (25781 * 16266) := by rw [heq_d1]
      _ = (50508 * 16266) * a + 16266 + 31867 * (25781 * 16266) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 16266 50508]
      _ = (31867 * 25781 + 1) * a + 16266 + 31867 * (25781 * 16266) := by rw [hc]
      _ = 31867 * (25781 * a + 25781 * 16266) + (a + 16266) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 31867 25781 a, Nat.add_assoc,
                Nat.add_assoc (31867 * (25781 * a)) a, Nat.add_comm 16266 _,
                ← Nat.add_assoc a (31867 * (25781 * 16266)) 16266,
                Nat.add_comm a (31867 * (25781 * 16266)),
                Nat.add_assoc (31867 * (25781 * 16266)) a 16266,
                ← Nat.add_assoc (31867 * (25781 * a)), ← Nat.mul_add 31867]
  let L := 16266 * s + 25781 * 16266
  let R := 25781 * a + 25781 * 16266
  have hLR : R < L := by
    apply Nat.lt_of_mul_lt_mul_left (a := 31867)
    change 31867 * R < 31867 * L
    rw [hmul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos (a + 16265))
  let q := L - R
  have haq : a + 16266 = 31867 * q := by
    have hsub : 31867 * q = 31867 * L - 31867 * R := Nat.mul_sub 31867 L R
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact hsub.symm
  have ⟨q', haq'⟩ : ∃ q' : Nat, a + 16266 = 31867 * q' := ⟨q, haq⟩
  clear haq q hLR hmul hc L R
  have hq_ge3 : 3 ≤ q' := by
    have hmul3 : 31867 * 3 ≤ 31867 * q' := by
      calc
        31867 * 3 = 79335 + 16266 := by decide
        _ ≤ a + 16266 := Nat.add_le_add_right ha_lo 16266
        _ = 31867 * q' := haq'
    exact Nat.le_of_mul_le_mul_left hmul3 (by decide : 0 < 31867)
  have hq_lt5 : q' < 5 := by
    have hmul5 : 31867 * q' < 31867 * 5 := by
      calc
        31867 * q' = a + 16266 := haq'.symm
        _ < 111203 + 16266 := Nat.add_lt_add_right ha_hi 16266
        _ < 31867 * 5 := by decide
    exact Nat.lt_of_mul_lt_mul_left hmul5
  have hq_34 : q' = 3 ∨ q' = 4 := by
    clear heq_d1 haq' ha_lo ha_hi
    omega
  rcases hq_34 with rfl | rfl
  · have ha1 : a = 79335 := by
      clear heq_d1 ha_lo ha_hi hq_ge3 hq_lt5
      omega
    have hs1 : s = 125743 := by
      have h1 : 31867 * s = 31867 * 125743 := by rw [heq_d1, ha1]
      exact Nat.mul_left_cancel (by decide : 0 < 31867) h1
    exact Or.inl ⟨ha1, hs1⟩
  · have ha2 : a = 111202 := by
      clear heq_d1 ha_lo ha_hi hq_ge3 hq_lt5
      omega
    have hs2 : s = 176251 := by
      have h2 : 31867 * s = 31867 * 176251 := by rw [heq_d1, ha2]
      exact Nat.mul_left_cancel (by decide : 0 < 31867) h2
    exact Or.inr ⟨ha2, hs2⟩

private theorem sub_ge2_to_add_le_16b (x y : Nat) (h : y - x ≥ 2) : x + 2 ≤ y := by omega

/-- Upgraded Simons–de Weger `m ≤ 91` Convergent Ceiling at `M = 2^21`:
    extending `simons_de_weger_68_circuits_m2m_bound`, every nontrivial Collatz cycle
    decomposing into `m ≤ 91` canonical circuits satisfies **`15,601 ≤ A`**, **`24,727 ≤ S`**,
    and Collatz period **`40,328 ≤ A + S`**. -/
theorem simons_de_weger_91_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm91 : cs.length ≤ 91) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_2m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap : 1054 * A + 1 ≤ 665 * S :=
    stern_brocot_pos_gap_16b 665 1054 A S hA_pos conv_665_1054 hratio
  have hlin91 : 2 ^ S * 2097063 ≤ 3 ^ A * 2097154 := by
    have hm : 2097063 ≤ 2097154 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hA15601 : 15601 ≤ A := by
    rcases Nat.lt_or_ge A 15601 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (665 * S - 1054 * A) 2 with hD1 | hD2
      · obtain ⟨k, hk23, hA_eq, hS_eq⟩ := dioph_665_1054_d1 A S hlt (by omega)
        have hchk := List.all_eq_true.mp sdw91_d1_all_check k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin91 hstrict))
      · exact sb_two_sided_d2_contra 665 1054 A S 2097154 91 22907 2036639 15107
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_665_1054_ub (by omega) hlin91 sdw91_d2_contra
    · exact hge
  have hS24727 : 24727 ≤ S := by omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_16b cs
  omega

/-- High-Period `205,078` Convergent Theorem (`m ≤ 22` Canonical Circuits):
    using the 10th & 11th continued-fraction convergents `(31867, 50508)`, `(47468, 75235)`,
    and `(79335, 125743)` modulo `M = 2^21`, every nontrivial cycle with `m ≤ 22` satisfies
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    Collatz period **`205,078 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_low_circuits_high_period (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm22 : cs.length ≤ 22) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_2m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap : 50508 * A + 1 ≤ 31867 * S :=
    stern_brocot_pos_gap_16b 31867 50508 A S hA_pos conv_31867_50508 hratio
  have hlin22 : 2 ^ S * 2097132 ≤ 3 ^ A * 2097154 := by
    have hm : 2097132 ≤ 2097154 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hA79335 : 79335 ≤ A := by
    rcases Nat.lt_or_ge A 79335 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (31867 * S - 50508 * A) 2 with hD1 | hD2
      · rcases dioph_31867_50508_d1 A S hlt (by omega) with ⟨hA1, hS1⟩ | ⟨hA2, hS2⟩
        · rw [hA1, hS1] at hlin22
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin22 conv_15601_2m))
        · rw [hA2, hS2] at hlin22
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin22 conv_47468_2m))
      · exact sb_two_sided_d2_contra 31867 50508 A S 2097154 22 137648 1396080 97981
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_31867_50508_ub (by omega) hlin22 sdw22_d2_contra
    · exact hge
  have hS125743 : 125743 ≤ S := by omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_16b cs
  omega

/-- Upgraded Unconditional Steiner 1-Circuit Astronomical Bound:
    for ANY valid nontrivial `1`-circuit cycle `(a, b, n)`,
    `111,203 ≤ a`, `65,049 ≤ b`, `176,252 ≤ a + b`, `287,455 ≤ 2*a + b`, and
    starting integer `2^111203 - 1 ≤ n`. -/
theorem steiner_one_circuit_high_bound (a b n : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    111203 ≤ a ∧ 65049 ≤ b ∧ 176252 ≤ a + b ∧ 287455 ≤ 2 * a + b ∧ 2 ^ 111203 - 1 ≤ n := by
  have hv : ValidCircuits [(a, b)] n := ⟨ha, hb, hodd, heven, trivial⟩
  have hne : ([(a, b)] : List (Nat × Nat)) ≠ [] := by intro h; cases h
  have hcyc' : iterShortcut (totalStepsCircuits [(a, b)]) n = n := by
    change iterShortcut (a + b + 0) n = n
    rw [Nat.add_zero]
    exact hcyc
  have hlen_simp : ([(a, b)] : List (Nat × Nat)).length = 1 := rfl
  have h22 := simons_de_weger_low_circuits_high_period [(a, b)] n hne (by rw [hlen_simp]; decide) hn hv hcyc' hnontriv
  obtain ⟨_, hratio, hlin⟩ := valid_sandwich_at_2m [(a, b)] n hne (by rw [hlen_simp]; decide) hn hv hcyc' hnontriv
  have ha_ge0 : 79335 ≤ a := by
    have h22_1 := h22.1
    simp only [totalOddCircuits, Nat.add_zero] at h22_1
    exact h22_1
  have hab_simp : totalStepsCircuits [(a, b)] = a + b := by simp only [totalStepsCircuits, Nat.add_zero]
  have ha_simp : totalOddCircuits [(a, b)] = a := by simp only [totalOddCircuits, Nat.add_zero]
  rw [hab_simp, ha_simp] at hratio hlin
  rw [hlen_simp] at hlin
  have hlin1 : 2 ^ (a + b) * 2097153 ≤ 3 ^ a * 2097154 := hlin
  have hgap : 50508 * a + 1 ≤ 31867 * (a + b) :=
    stern_brocot_pos_gap_16b 31867 50508 a (a + b) ha conv_31867_50508 hratio
  have ha111203 : 111203 ≤ a := by
    rcases Nat.lt_or_ge a 111203 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (31867 * (a + b) - 50508 * a) 2 with hD1 | hD2
      · rcases dioph_31867_50508_d1_111203 a (a + b) ha_ge0 hlt (by omega) with
            ⟨ha_eq, hab_eq⟩ | ⟨ha_eq, hab_eq⟩
        · rw [hab_eq, ha_eq] at hlin1
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin1 conv_79335_2m))
        · rw [hab_eq, ha_eq] at hratio
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hratio conv_111202_176251))
      · exact sb_two_sided_d2_contra 31867 50508 a (a + b) 2097154 1 137648 2065287 82047
          (by decide) (by decide) (by decide) (by decide) (by clear hlin1 hratio hlin h22 hgap hD2; omega)
          (by decide) (by clear hlin1 hratio hlin h22 hgap hD2; omega)
          (by clear hlin1 hratio hlin h22 hgap hD2; omega)
          conv_31867_50508_ub (sub_ge2_to_add_le_16b (50508 * a) (31867 * (a + b)) hD2) hlin1
          steiner1_d2_contra
    · exact hge
  have hab_176252 : 176252 ≤ a + b := by omega
  have hb_65049 : 65049 ≤ b := by omega
  have h2ab : 287455 ≤ 2 * a + b := by omega
  have hdiv := circuit_local_min_divisibility a n hodd
  have hpow_ge : 2 ^ 111203 ≤ 2 ^ a := @pow_le_pow_exp_16b 2 111203 a (by decide) ha111203
  have hn_bd : 2 ^ 111203 - 1 ≤ n := Nat.le_trans (Nat.sub_le_sub_right hpow_ge 1) hdiv
  exact ⟨ha111203, hb_65049, hab_176252, h2ab, hn_bd⟩

private theorem baker12_ratio_check :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].all
      (fun m => decide (27 ^ m - 17 ^ m ≤ 437 * (10 * 17 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 4096 in
private theorem baker12_base_181 :
    13 * (437 * 181 + 436) ^ 10 < 2 ^ 181 := by
  decide

private theorem baker12_step_ratio :
    182 ^ 10 < 2 * 181 ^ 10 := by
  decide

private theorem baker12_poly_lt_pow2 (k : Nat) (hk : 181 ≤ k) :
    13 * (437 * k + 436) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 13 * (437 * (181 + d) + 436) ^ 10 < 2 ^ (181 + d) := by
    intro d
    induction d with
    | zero => exact baker12_base_181
    | succ d ih =>
      let m := 181 + d
      have hm : 181 ≤ m := by omega
      have hlin : 181 * (437 * (m + 1) + 436) ≤ 182 * (437 * m + 436) := by omega
      have hpow : (181 * (437 * (m + 1) + 436)) ^ 10 ≤ (182 * (437 * m + 436)) ^ 10 :=
        pow_le_pow_left_16b hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (437 * m + 436) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          181 ^ 10 * (437 * (m + 1) + 436) ^ 10 < 181 ^ 10 * (2 * (437 * m + 436) ^ 10) := by
        calc
          181 ^ 10 * (437 * (m + 1) + 436) ^ 10
              ≤ 182 ^ 10 * (437 * m + 436) ^ 10 := hpow
          _ < (2 * 181 ^ 10) * (437 * m + 436) ^ 10 := Nat.mul_lt_mul_of_pos_right baker12_step_ratio hm_pos
          _ = 181 ^ 10 * (2 * (437 * m + 436) ^ 10) := by rw [Nat.mul_comm 2 (181 ^ 10), Nat.mul_assoc]
      have hstep : (437 * (m + 1) + 436) ^ 10 < 2 * (437 * m + 436) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 181 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        13 * (437 * (m + 1) + 436) ^ 10 < 13 * (2 * (437 * m + 436) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (13 * (437 * m + 436) ^ 10) := Nat.mul_left_comm 13 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 181)
  have hsplit : 181 + (k - 181) = k := by omega
  rw [hsplit] at h
  exact h

private theorem div437_ge_181 (A : Nat) (hA : 79335 ≤ A) : 181 ≤ A / 437 := by omega

private theorem div437_rem_le (A : Nat) : A ≤ 437 * (A / 437) + 436 := by omega

set_option exponentiation.threshold 2048 in
private theorem pow2_gt_baker12 (A : Nat) (hA : 79335 ≤ A) :
    (13 * A ^ 10) ^ 437 < 2 ^ A := by
  have hk := div437_ge_181 A hA
  have hdm := div437_rem_le A
  have hstep2 : 13 * A ^ 10 ≤ 13 * (437 * (A / 437) + 436) ^ 10 :=
    Nat.mul_le_mul_left 13 (pow_le_pow_left_16b hdm)
  have hbase : 13 * A ^ 10 < 2 ^ (A / 437) :=
    Nat.lt_of_le_of_lt hstep2 (baker12_poly_lt_pow2 (A / 437) hk)
  have hlt437 : (13 * A ^ 10) ^ 437 < (2 ^ (A / 437)) ^ 437 :=
    pow_lt_pow_base_16b hbase (by decide)
  have hpow_le : (2 ^ (A / 437)) ^ 437 ≤ 2 ^ A := by
    rw [← Nat.pow_mul, Nat.mul_comm (A / 437) 437]
    exact pow_le_pow_exp_16b (by decide) (Nat.mul_div_le A 437)
  exact Nat.lt_of_lt_of_le hlt437 hpow_le

set_option exponentiation.threshold 2048 in
/-- Conditional `EffectiveBaker23` Exclusion for All `1 ≤ m ≤ 12`-Circuit Cycles:
    combining `m_circuit_sharp_telescoping` (`(27/17)^m`) with the `79,335 ≤ A` higher-convergent
    floor (`simons_de_weger_low_circuits_high_period`), `EffectiveBaker23` eliminates all
    nontrivial Collatz cycles having **`1 ≤ m ≤ 12`** canonical circuits (`+3` beyond Phase 15B). -/
theorem baker_implies_no_nontrivial_le_twelve_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 12 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm12 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm12' : cs'.length ≤ 12 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_low_circuits_high_period cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_16b cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_16b cs' x_min hne' hv'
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
    have hxmin_bd : x_min + 1 ≤ 13 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          12 * totalOddCircuits cs' ^ 10 + 12 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm12'
        omega
      have ha10 : 12 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (totalOddCircuits cs'))
      omega
    have hsharp := m_circuit_sharp_telescoping cs' x_min hne' hv'
    have hmem12 : cs'.length ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat) := by
      rcases Nat.lt_or_ge cs'.length 7 with h7 | h7
      · have hsol : cs'.length = 1 ∨ cs'.length = 2 ∨ cs'.length = 3 ∨
            cs'.length = 4 ∨ cs'.length = 5 ∨ cs'.length = 6 := by omega
        rcases hsol with h | h | h | h | h | h <;> rw [h] <;> decide
      · have hsol : cs'.length = 7 ∨ cs'.length = 8 ∨ cs'.length = 9 ∨
            cs'.length = 10 ∨ cs'.length = 11 ∨ cs'.length = 12 := by omega
        rcases hsol with h | h | h | h | h | h <;> rw [h] <;> decide
    have hratio12 : 27 ^ cs'.length - 17 ^ cs'.length ≤ 437 * (10 * 17 ^ (cs'.length - 1)) := by
      have hall := List.all_eq_true.mp baker12_ratio_check cs'.length hmem12
      exact of_decide_eq_true hall
    have hpow_437 :
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1)) ≤
          ((x_min + 1) ^ 437) ^ (10 * 17 ^ (cs'.length - 1)) := by
      calc
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1))
            = 2 ^ (totalOddCircuits cs' * (10 * 17 ^ (cs'.length - 1))) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs') := by rw [Nat.mul_comm]
        _ ≤ (x_min + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length) := hsharp
        _ ≤ (x_min + 1) ^ (437 * (10 * 17 ^ (cs'.length - 1))) :=
              pow_le_pow_exp_16b (Nat.succ_pos x_min) hratio12
        _ = ((x_min + 1) ^ 437) ^ (10 * 17 ^ (cs'.length - 1)) := Nat.pow_mul (x_min + 1) 437 _
    have hden_pos : 1 ≤ 10 * 17 ^ (cs'.length - 1) :=
      Nat.mul_pos (by decide) (one_le_pow_pos 17 (cs'.length - 1) (by decide))
    have h2_le_x437 : 2 ^ totalOddCircuits cs' ≤ (x_min + 1) ^ 437 :=
      pow_le_cancel_left_16b hden_pos hpow_437
    have hx437_bd : (x_min + 1) ^ 437 ≤ (13 * totalOddCircuits cs' ^ 10) ^ 437 :=
      pow_le_pow_left_16b hxmin_bd
    have hgt := pow2_gt_baker12 (totalOddCircuits cs') hA_ge
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_trans h2_le_x437 hx437_bd)))

end CollatzLean
