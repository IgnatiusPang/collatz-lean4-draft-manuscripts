import CollatzLean.Sieve4MB
import CollatzLean.HigherConvergents

namespace CollatzLean

/-!
# Phase 17B: `492,531` Convergents, `m ≤ 183` / `m ≤ 15` Bounds, & Baker `m ≤ 13` / Laurent `m ≤ 5` Closure

Combining the `2^22 = 4,194,304` DropTree sieve (`Sieve4MB.lean`) with the next continued-fraction
convergents of `log₂(3)`: `(79335, 125743)`, `(111202, 176251)`, and `(190537, 301994)`:

1. **`simons_de_weger_183_circuits_bound`:**
   Pushes the `40,328` ceiling (`15,601 ≤ A`, `24,727 ≤ S`) from `m ≤ 91` (`2^21`) to **`m ≤ 183`**.
2. **`simons_de_weger_45_circuits_205k_bound`:**
   Pushes the `205,078` ceiling (`79,335 ≤ A`, `125,743 ≤ S`) from `m ≤ 22` (`2^21`) to **`m ≤ 45`**.
3. **`simons_de_weger_15_circuits_492k_bound`:**
   For any nontrivial cycle with **`cs.length ≤ 15`**, forces:
   **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**, and Collatz period
   **`492,531 ≤ totalCollatzPeriodCircuits cs`** (`> 12×` above `40,328` and `2.4×` above `205,078`).
4. **`baker_implies_no_nontrivial_le_thirteen_circuits`:**
   Extends `EffectiveBaker23` cycle exclusion from `1 ≤ m ≤ 12` to all **`1 ≤ m ≤ 13`** circuits.
5. **`laurent_implies_no_nontrivial_le_five_circuits`:**
   Proves `EffectiveLaurent23` completely closes all nontrivial Collatz cycles with **`1 ≤ m ≤ 5`**
   canonical circuits (`+4` beyond Phase 14's `m = 1` Laurent closure).
-/

private theorem pow_le_pow_left_17b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_17b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_17b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_17b {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_17b hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_17b {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_17b (b := 2) (by decide) hge
    omega

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_17b : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_ub_17b : 3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_17b : 2 ^ 50508 < 3 ^ 31867 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_ub_17b : 3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251_4m : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 524288 in
private theorem conv_111202_176251_ub : 3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

set_option exponentiation.threshold 524288 in
private theorem conv_190537_301994 : 3 ^ 190537 < 2 ^ 301994 := by decide

set_option exponentiation.threshold 32768 in
private theorem sdw183_d1_all_check :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 4194306 < 2 ^ (485 + 1054 * k) * (4194306 - 183)))) = true := by
  decide

private theorem sdw183_d2_contra :
    4194306 * 22907 ^ 2 < 4 * (4194306 - 665 * 183) * (22907 - 7800) ^ 2 := by
  decide

set_option exponentiation.threshold 32768 in
private theorem sdw45_d1_1 : 3 ^ 15601 * 4194306 < 2 ^ 24727 * (4194306 - 45) := by decide

set_option exponentiation.threshold 131072 in
private theorem sdw45_d1_2 : 3 ^ 47468 * 4194306 < 2 ^ 75235 * (4194306 - 45) := by decide

private theorem sdw45_d2_contra :
    4194306 * 137648 ^ 2 < 4 * (4194306 - 31867 * 45) * (137648 - 39668) ^ 2 := by
  decide

set_option exponentiation.threshold 131072 in
private theorem sdw15_d1_0 : 3 ^ 79335 * 4194306 < 2 ^ 125743 * (4194306 - 15) := by decide

private theorem sdw15_d2_contra :
    4194306 * 274887 ^ 2 < 4 * (4194306 - 111202 * 15) * (274887 - 95269) ^ 2 := by
  decide

private theorem stern_brocot_pos_gap_17b (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_17b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_17b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_17b hratio hp
    omega

private theorem mul_sub_ge_base_17b (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_17b (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_17b M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem bernoulli_sq_17b (Q A : Nat) (_hQ : 1 ≤ Q) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have h1 := gen_bernoulli_sub_17b Q 1 (A / 2) (by omega)
  have h2 := gen_bernoulli_sub_17b Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_17b
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_17b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_17b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_17b (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_17b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_17b Q A hQ hAQ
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

private theorem allOddSteps_collatz_eq_17b (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem allEvenSteps_collatz_eq_17b (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_17b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_17b :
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
    have hr := allOddSteps_collatz_eq_17b a x hodd
    have hf := allEvenSteps_collatz_eq_17b b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_17b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem allStartsGe_mono_17b (M1 M2 : Nat) (hM : M1 ≤ M2) :
    ∀ cs x, AllStartsGe M2 cs x → AllStartsGe M1 cs x := by
  intro cs
  induction cs with
  | nil => intro x h; exact h
  | cons ab rest ih =>
    intro x h
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := h
    exact ⟨Nat.le_trans hM hx, ih (iterShortcut (a + b) x) hrest⟩

private theorem valid_sandwich_at_4m (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm_le : cs.length ≤ 4194305) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (4194306 - cs.length) ≤ 3 ^ totalOddCircuits cs * 4194306 := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_17b cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_17b cs' x_min hne' hv'
  have hx_min_4m : 4194305 ≤ x_min :=
    nontrivial_cycle_all_ge_4194305 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  have hge4m : AllStartsGe 4194305 cs' x_min :=
    allStartsGe_mono_17b 4194305 x_min hx_min_4m cs' x_min hge'
  obtain ⟨hratio, _, _, hdiff⟩ :=
    m_circuit_vertex_squeeze 4194305 cs' x_min hne' (by decide) (by omega) hx_min_pos
      hge4m hv' hcyc' hx_min_nontriv
  have hA_pos : 1 ≤ totalOddCircuits cs' := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab _ =>
      obtain ⟨ha, _⟩ := hv'
      simp only [totalOddCircuits]
      omega
  have hlin :
      2 ^ totalStepsCircuits cs' * (4194306 - cs'.length) ≤ 3 ^ totalOddCircuits cs' * 4194306 := by
    have hsplit : 4194306 = cs'.length + (4194306 - cs'.length) := by omega
    have h3_le : 3 ^ totalOddCircuits cs' ≤ 2 ^ totalStepsCircuits cs' := Nat.le_of_lt hratio
    have hsub_add :
        2 ^ totalStepsCircuits cs' * (4194306 - cs'.length) =
          (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs') * (4194306 - cs'.length) +
            3 ^ totalOddCircuits cs' * (4194306 - cs'.length) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h3_le]
    have hR :
        3 ^ totalOddCircuits cs' * cs'.length + 3 ^ totalOddCircuits cs' * (4194306 - cs'.length) =
          3 ^ totalOddCircuits cs' * 4194306 := by
      rw [← Nat.mul_add, ← hsplit]
    rw [hsub_add, ← hR]
    exact Nat.add_le_add_right hdiff _
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hlen', hodd', hsteps'] at hlin
  exact ⟨hA_pos, hratio, hlin⟩

private theorem sub_ge2_to_add_le_17b (x y : Nat) (h : y - x ≥ 2) : x + 2 ≤ y := by omega

private theorem dioph_665_1054_d1_17b (A S : Nat) (hA : A < 15601)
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

private theorem dioph_31867_50508_d1_17b (A S : Nat) (hA : A < 79335)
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
  have hAq : A + 16266 = 31867 * q := by
    have hsub : 31867 * q = 31867 * L - 31867 * R := Nat.mul_sub 31867 L R
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact hsub.symm
  have ⟨q', hAq'⟩ : ∃ q' : Nat, A + 16266 = 31867 * q' := ⟨q, hAq⟩
  clear hAq q hLR hmul hc L R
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

private theorem dioph_111202_176251_d1 (A S : Nat) (hA_pos : 1 ≤ A) (hA : A < 190537)
    (heq_d1 : 111202 * S = 176251 * A + 1) :
    A = 79335 ∧ S = 125743 := by
  have hbz : 79335 * 176251 + 1 = 111202 * 125743 := by decide
  have hcross : 111202 * (79335 * S) + A = 111202 * (125743 * A) + 79335 := by
    calc
      111202 * (79335 * S) + A
          = 79335 * (111202 * S) + A := by rw [Nat.mul_left_comm]
      _ = 79335 * (176251 * A + 1) + A := by rw [heq_d1]
      _ = (79335 * 176251) * A + 79335 + A := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (79335 * 176251 + 1) * A + 79335 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
      _ = (111202 * 125743) * A + 79335 := by rw [hbz]
      _ = 111202 * (125743 * A) + 79335 := by rw [Nat.mul_assoc]
  obtain ⟨L, R, hcross'⟩ : ∃ L R : Nat, 111202 * L + A = 111202 * R + 79335 :=
    ⟨79335 * S, 125743 * A, hcross⟩
  clear hcross hbz
  rcases Nat.lt_or_ge A 79335 with hlt | hge
  · exfalso
    rcases Nat.lt_or_ge R L with hRL | hLR
    · have hm : 111202 * R + 111202 ≤ 111202 * L := by
        have hRl : R + 1 ≤ L := hRL
        have hmul := Nat.mul_le_mul_left 111202 hRl
        rw [Nat.mul_add, Nat.mul_one] at hmul
        exact hmul
      have hadd := Nat.add_le_add_right hm A
      rw [hcross', Nat.add_assoc] at hadd
      have hsub := Nat.le_of_add_le_add_left hadd
      have hbad : 79335 < 111202 + A :=
        Nat.lt_of_lt_of_le (by decide : 79335 < 111202) (Nat.le_add_right 111202 A)
      exact Nat.not_le_of_gt hbad hsub
    · have hm := Nat.mul_le_mul_left 111202 hLR
      have hlt2 := Nat.add_lt_add_of_le_of_lt hm hlt
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq hlt2 hcross'.symm)
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · refine ⟨rfl, ?_⟩
      have hS : 111202 * S = 111202 * 125743 := by
        rw [heq_d1]
      exact Nat.mul_left_cancel (by decide : 0 < 111202) hS
    · exfalso
      rcases Nat.lt_or_ge L R with hLR | hRL
      · have hm : 111202 * L + 111202 ≤ 111202 * R := by
          have hLr : L + 1 ≤ R := hLR
          have hmul := Nat.mul_le_mul_left 111202 hLr
          rw [Nat.mul_add, Nat.mul_one] at hmul
          exact hmul
        have hadd := Nat.add_le_add_right hm 79335
        rw [← hcross', Nat.add_assoc] at hadd
        have hsub := Nat.le_of_add_le_add_left hadd
        change 190537 ≤ A at hsub
        exact Nat.not_le_of_gt hA hsub
      · have hm := Nat.mul_le_mul_left 111202 hRL
        have hlt2 := Nat.add_lt_add_of_le_of_lt hm hgt
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq hlt2 hcross')

/-- Upgraded Simons–de Weger `m ≤ 183` Convergent Ceiling at `M = 2^22`:
    every nontrivial Collatz cycle decomposing into `m ≤ 183` canonical circuits satisfies
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
    Collatz period **`40,328 ≤ totalCollatzPeriodCircuits cs`** (`2×` Phase 16's `m ≤ 91`). -/
theorem simons_de_weger_183_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm183 : cs.length ≤ 183) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_4m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap : 1054 * A + 1 ≤ 665 * S :=
    stern_brocot_pos_gap_17b 665 1054 A S hA_pos conv_665_1054_17b hratio
  have hlin183 : 2 ^ S * (4194306 - 183) ≤ 3 ^ A * 4194306 := by
    have hm : 4194306 - 183 ≤ 4194306 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hA15601 : 15601 ≤ A := by
    rcases Nat.lt_or_ge A 15601 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (665 * S - 1054 * A) 2 with hD1 | hD2
      · obtain ⟨k, hk23, hA_eq, hS_eq⟩ := dioph_665_1054_d1_17b A S hlt (by omega)
        have hchk := List.all_eq_true.mp sdw183_d1_all_check k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin183 hstrict))
      · exact sb_two_sided_d2_contra_17b 665 1054 A S 4194306 183 22907 (4194306 - 665 * 183) (22907 - 7800)
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_665_1054_ub_17b (sub_ge2_to_add_le_17b (1054 * A) (665 * S) hD2) hlin183 sdw183_d2_contra
    · exact hge
  have hS24727 : 24727 ≤ S := by omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_17b cs
  omega

/-- Upgraded Simons–de Weger `m ≤ 45` `205k` Ceiling at `M = 2^22`:
    every nontrivial Collatz cycle with `m ≤ 45` circuits satisfies
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    Collatz period **`205,078 ≤ totalCollatzPeriodCircuits cs`** (`> 2×` Phase 16's `m ≤ 22`). -/
theorem simons_de_weger_45_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm45 : cs.length ≤ 45) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_4m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap : 50508 * A + 1 ≤ 31867 * S :=
    stern_brocot_pos_gap_17b 31867 50508 A S hA_pos conv_31867_50508_17b hratio
  have hlin45 : 2 ^ S * (4194306 - 45) ≤ 3 ^ A * 4194306 := by
    have hm : 4194306 - 45 ≤ 4194306 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hA79335 : 79335 ≤ A := by
    rcases Nat.lt_or_ge A 79335 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (31867 * S - 50508 * A) 2 with hD1 | hD2
      · rcases dioph_31867_50508_d1_17b A S hlt (by omega) with ⟨hA1, hS1⟩ | ⟨hA2, hS2⟩
        · rw [hA1, hS1] at hlin45
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin45 sdw45_d1_1))
        · rw [hA2, hS2] at hlin45
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin45 sdw45_d1_2))
      · exact sb_two_sided_d2_contra_17b 31867 50508 A S 4194306 45 137648
          (4194306 - 31867 * 45) (137648 - 39668)
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_31867_50508_ub_17b (sub_ge2_to_add_le_17b (50508 * A) (31867 * S) hD2) hlin45 sdw45_d2_contra
    · exact hge
  have hS125743 : 125743 ≤ S := by omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_17b cs
  omega

/-- Half-Million Period Convergent Theorem (`492,531` Period for `m ≤ 15` Circuits):
    using the higher continued-fraction convergents `(111202, 176251)` and `(190537, 301994)`
    of `log₂(3)` modulo `M = 2^22`, every nontrivial Collatz cycle with `m ≤ 15` circuits
    satisfies **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**,
    and Collatz period **`492,531 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_15_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm15 : cs.length ≤ 15) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_4m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap : 176251 * A + 1 ≤ 111202 * S :=
    stern_brocot_pos_gap_17b 111202 176251 A S hA_pos conv_111202_176251_4m hratio
  have hlin15 : 2 ^ S * (4194306 - 15) ≤ 3 ^ A * 4194306 := by
    have hm : 4194306 - 15 ≤ 4194306 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hA190537 : 190537 ≤ A := by
    rcases Nat.lt_or_ge A 190537 with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (111202 * S - 176251 * A) 2 with hD1 | hD2
      · have heq_d1 : 111202 * S = 176251 * A + 1 := by
          clear hlin15 hlin hratio
          omega
        obtain ⟨hA0, hS0⟩ := dioph_111202_176251_d1 A S hA_pos hlt heq_d1
        rw [hA0, hS0] at hlin15
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin15 sdw15_d1_0))
      · have hAQ : A ≤ 274887 := by clear hlin15 hlin hratio hD2 hgap; omega
        have hC1 : 274887 - 95269 ≤ 274887 - A / 2 := by clear hlin15 hlin hratio hD2 hgap; omega
        have hC2 : 274887 - 95269 ≤ 274887 - (A - A / 2) := by clear hlin15 hlin hratio hD2 hgap; omega
        exact sb_two_sided_d2_contra_17b 111202 176251 A S 4194306 15 274887
          (4194306 - 111202 * 15) (274887 - 95269)
          (by decide) (by decide) (by decide) (by decide) hAQ
          (by decide) hC1 hC2
          conv_111202_176251_ub (sub_ge2_to_add_le_17b (176251 * A) (111202 * S) hD2) hlin15
          sdw15_d2_contra
    · exact hge
  have hS301994 : 301994 ≤ S := by
    clear hlin15 hlin hratio
    have hmul : 176251 * 190537 + 1 ≤ 111202 * S := by
      have hm := Nat.mul_le_mul_left 176251 hA190537
      omega
    have hc : 111202 * 301993 < 176251 * 190537 + 1 := by decide
    have hlt_S : 301993 < S := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hc hmul)
    exact hlt_S
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_17b cs
  omega

private theorem baker13_ratio_check :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].all
      (fun m => decide (27 ^ m - 17 ^ m ≤ 696 * (10 * 17 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 4096 in
private theorem baker13_base_273 :
    14 * (696 * 273 + 695) ^ 10 < 2 ^ 273 := by
  decide

private theorem baker13_step_ratio :
    274 ^ 10 < 2 * 273 ^ 10 := by
  decide

set_option exponentiation.threshold 2048 in
private theorem baker13_poly_lt_pow2 (k : Nat) (hk : 273 ≤ k) :
    14 * (696 * k + 695) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 14 * (696 * (273 + d) + 695) ^ 10 < 2 ^ (273 + d) := by
    intro d
    induction d with
    | zero => exact baker13_base_273
    | succ d ih =>
      let m := 273 + d
      have hm : 273 ≤ m := by omega
      have hlin : 273 * (696 * (m + 1) + 695) ≤ 274 * (696 * m + 695) := by omega
      have hpow : (273 * (696 * (m + 1) + 695)) ^ 10 ≤ (274 * (696 * m + 695)) ^ 10 :=
        pow_le_pow_left_17b hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (696 * m + 695) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          273 ^ 10 * (696 * (m + 1) + 695) ^ 10 < 273 ^ 10 * (2 * (696 * m + 695) ^ 10) := by
        calc
          273 ^ 10 * (696 * (m + 1) + 695) ^ 10
              ≤ 274 ^ 10 * (696 * m + 695) ^ 10 := hpow
          _ < (2 * 273 ^ 10) * (696 * m + 695) ^ 10 := Nat.mul_lt_mul_of_pos_right baker13_step_ratio hm_pos
          _ = 273 ^ 10 * (2 * (696 * m + 695) ^ 10) := by rw [Nat.mul_comm 2 (273 ^ 10), Nat.mul_assoc]
      have hstep : (696 * (m + 1) + 695) ^ 10 < 2 * (696 * m + 695) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 273 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        14 * (696 * (m + 1) + 695) ^ 10 < 14 * (2 * (696 * m + 695) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (14 * (696 * m + 695) ^ 10) := Nat.mul_left_comm 14 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 273)
  have hsplit : 273 + (k - 273) = k := by omega
  rw [hsplit] at h
  exact h

private theorem div696_ge_273 (A : Nat) (hA : 190537 ≤ A) : 273 ≤ A / 696 := by omega

private theorem div696_rem_le (A : Nat) : A ≤ 696 * (A / 696) + 695 := by omega

set_option exponentiation.threshold 2048 in
private theorem pow2_gt_baker13 (A : Nat) (hA : 190537 ≤ A) :
    (14 * A ^ 10) ^ 696 < 2 ^ A := by
  have hk := div696_ge_273 A hA
  have hdm := div696_rem_le A
  have hstep2 : 14 * A ^ 10 ≤ 14 * (696 * (A / 696) + 695) ^ 10 :=
    Nat.mul_le_mul_left 14 (pow_le_pow_left_17b hdm)
  have hbase : 14 * A ^ 10 < 2 ^ (A / 696) :=
    Nat.lt_of_le_of_lt hstep2 (baker13_poly_lt_pow2 (A / 696) hk)
  have hlt696 : (14 * A ^ 10) ^ 696 < (2 ^ (A / 696)) ^ 696 :=
    pow_lt_pow_base_17b hbase (by decide)
  have hpow_le : (2 ^ (A / 696)) ^ 696 ≤ 2 ^ A := by
    rw [← Nat.pow_mul, Nat.mul_comm (A / 696) 696]
    exact pow_le_pow_exp_17b (by decide) (Nat.mul_div_le A 696)
  exact Nat.lt_of_lt_of_le hlt696 hpow_le

set_option exponentiation.threshold 2048 in
/-- Conditional `EffectiveBaker23` Exclusion for All `1 ≤ m ≤ 13`-Circuit Cycles:
    combining `m_circuit_sharp_telescoping` with the `190,537 ≤ A` floor
    (`simons_de_weger_15_circuits_492k_bound`), `EffectiveBaker23` eliminates all
    nontrivial Collatz cycles having **`1 ≤ m ≤ 13`** canonical circuits. -/
theorem baker_implies_no_nontrivial_le_thirteen_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 13 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm13 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm13' : cs'.length ≤ 13 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_15_circuits_492k_bound cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_17b cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_17b cs' x_min hne' hv'
    have hx_min_4m : 4194305 ≤ x_min :=
      nontrivial_cycle_all_ge_4194305 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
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
    have hxmin_bd : x_min + 1 ≤ 14 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          13 * totalOddCircuits cs' ^ 10 + 13 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm13'
        omega
      have ha10 : 13 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (totalOddCircuits cs'))
      omega
    have hsharp := m_circuit_sharp_telescoping cs' x_min hne' hv'
    have hmem13 : cs'.length ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat) := by
      rcases Nat.lt_or_ge cs'.length 7 with h7 | h7
      · have hsol : cs'.length = 1 ∨ cs'.length = 2 ∨ cs'.length = 3 ∨
            cs'.length = 4 ∨ cs'.length = 5 ∨ cs'.length = 6 := by omega
        rcases hsol with h | h | h | h | h | h <;> rw [h] <;> decide
      · have hsol : cs'.length = 7 ∨ cs'.length = 8 ∨ cs'.length = 9 ∨
            cs'.length = 10 ∨ cs'.length = 11 ∨ cs'.length = 12 ∨ cs'.length = 13 := by omega
        rcases hsol with h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hratio13 : 27 ^ cs'.length - 17 ^ cs'.length ≤ 696 * (10 * 17 ^ (cs'.length - 1)) := by
      have hall := List.all_eq_true.mp baker13_ratio_check cs'.length hmem13
      exact of_decide_eq_true hall
    have hpow_696 :
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1)) ≤
          ((x_min + 1) ^ 696) ^ (10 * 17 ^ (cs'.length - 1)) := by
      calc
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1))
            = 2 ^ (totalOddCircuits cs' * (10 * 17 ^ (cs'.length - 1))) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs') := by rw [Nat.mul_comm]
        _ ≤ (x_min + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length) := hsharp
        _ ≤ (x_min + 1) ^ (696 * (10 * 17 ^ (cs'.length - 1))) :=
              pow_le_pow_exp_17b (Nat.succ_pos x_min) hratio13
        _ = ((x_min + 1) ^ 696) ^ (10 * 17 ^ (cs'.length - 1)) := Nat.pow_mul (x_min + 1) 696 _
    have hden_pos : 1 ≤ 10 * 17 ^ (cs'.length - 1) :=
      Nat.mul_pos (by decide) (one_le_pow_pos 17 (cs'.length - 1) (by decide))
    have h2_le_x696 : 2 ^ totalOddCircuits cs' ≤ (x_min + 1) ^ 696 :=
      pow_le_cancel_left_17b hden_pos hpow_696
    have hx696_bd : (x_min + 1) ^ 696 ≤ (14 * totalOddCircuits cs' ^ 10) ^ 696 :=
      pow_le_pow_left_17b hxmin_bd
    have hgt := pow2_gt_baker13 (totalOddCircuits cs') hA_ge
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_trans h2_le_x696 hx696_bd)))

private theorem laurent5_ratio_check :
    ([1, 2, 3, 4, 5].all
      (fun m => decide (27 ^ m - 17 ^ m ≤ 16 * (10 * 17 ^ (m - 1))))) = true := by
  decide

private theorem laurent5_base_19 :
    16 * (4 + 30 * 19 ^ 2) < 2 ^ 18 := by
  decide

private theorem laurent5_step_ratio (b : Nat) (hb : 19 ≤ b) :
    16 * (4 + 30 * (b + 1) ^ 2) < 2 * (16 * (4 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent5_exp_lt_pow2 (b : Nat) (hb : 19 ≤ b) :
    16 * (4 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 16 * (4 + 30 * (19 + d) ^ 2) < 2 ^ (18 + d) := by
    intro d
    induction d with
    | zero => exact laurent5_base_19
    | succ d ih =>
      let m := 19 + d
      have hm : 19 ≤ m := by omega
      have hstep := laurent5_step_ratio m hm
      have h1 : 19 + (d + 1) = m + 1 := by omega
      have h2 : 18 + (d + 1) = (18 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (18 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 19)
  have h1 : 19 + (b - 19) = b := by omega
  have h2 : 18 + (b - 19) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent5_bound_contradiction (A : Nat) (hA : 190537 ≤ A)
    (hbad : A < 16 * (4 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 18 with hlt18 | hge18
  · have hlt2 := lt_two_pow_bitLen A
    have h217 : 2 ^ bitLen A ≤ 2 ^ 17 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 17 = 131072 := rfl
    omega
  · rcases Nat.eq_or_lt_of_le hge18 with h18 | h19
    · rw [← h18] at hbad
      have hnum : 16 * (4 + 30 * 18 ^ 2) = 155584 := by decide
      omega
    · have hlt := laurent5_exp_lt_pow2 (bitLen A) h19
      have hle := two_pow_bitLen_sub_one_le A (by omega)
      omega

/-- Conditional `EffectiveLaurent23` Closure for All `1 ≤ m ≤ 5`-Circuit Cycles:
    combining `m_circuit_sharp_telescoping` (`(27/17)^m`) with the `190,537 ≤ A` floor
    (`simons_de_weger_15_circuits_492k_bound`), `EffectiveLaurent23` rules out ALL
    nontrivial Collatz cycles decomposing into **`1 ≤ m ≤ 5`** canonical circuits. -/
theorem laurent_implies_no_nontrivial_le_five_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 5 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm5 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm5' : cs'.length ≤ 5 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_15_circuits_492k_bound cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_17b cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_17b cs' x_min hne' hv'
    have hx_min_4m : 4194305 ≤ x_min :=
      nontrivial_cycle_all_ge_4194305 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hl := hlaurent (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hmul := Nat.mul_le_mul_right cs'.length hl
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hmul
    have hcomb := Nat.le_trans hdiff hmul
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxm_lt : x_min + 1 < 2 ^ (4 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
      have hpow_pos : 1 ≤ 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        one_le_pow_pos 2 _ (by omega)
      have hm_le : cs'.length * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) ≤
          5 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm5'
      have h5 : 5 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 6 ≤
          16 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) := by omega
      have h16 : (16 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (4 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h24 : (16 : Nat) = 2 ^ 4 := rfl
        rw [h24, ← Nat.pow_add]
      omega
    have hsharp := m_circuit_sharp_telescoping cs' x_min hne' hv'
    have hmem5 : cs'.length ∈ ([1, 2, 3, 4, 5] : List Nat) := by
      have hsol : cs'.length = 1 ∨ cs'.length = 2 ∨ cs'.length = 3 ∨
          cs'.length = 4 ∨ cs'.length = 5 := by omega
      rcases hsol with h | h | h | h | h <;> rw [h] <;> decide
    have hratio5 : 27 ^ cs'.length - 17 ^ cs'.length ≤ 16 * (10 * 17 ^ (cs'.length - 1)) := by
      have hall := List.all_eq_true.mp laurent5_ratio_check cs'.length hmem5
      exact of_decide_eq_true hall
    have hpow_16 :
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1)) ≤
          ((x_min + 1) ^ 16) ^ (10 * 17 ^ (cs'.length - 1)) := by
      calc
        (2 ^ totalOddCircuits cs') ^ (10 * 17 ^ (cs'.length - 1))
            = 2 ^ (totalOddCircuits cs' * (10 * 17 ^ (cs'.length - 1))) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (10 * 17 ^ (cs'.length - 1) * totalOddCircuits cs') := by rw [Nat.mul_comm]
        _ ≤ (x_min + 1) ^ (27 ^ cs'.length - 17 ^ cs'.length) := hsharp
        _ ≤ (x_min + 1) ^ (16 * (10 * 17 ^ (cs'.length - 1))) :=
              pow_le_pow_exp_17b (Nat.succ_pos x_min) hratio5
        _ = ((x_min + 1) ^ 16) ^ (10 * 17 ^ (cs'.length - 1)) := Nat.pow_mul (x_min + 1) 16 _
    have hden_pos : 1 ≤ 10 * 17 ^ (cs'.length - 1) :=
      Nat.mul_pos (by decide) (one_le_pow_pos 17 (cs'.length - 1) (by decide))
    have h2_le_x16 : 2 ^ totalOddCircuits cs' ≤ (x_min + 1) ^ 16 :=
      pow_le_cancel_left_17b hden_pos hpow_16
    have hx16_lt : (x_min + 1) ^ 16 < 2 ^ (16 * (4 + 30 * (bitLen (totalOddCircuits cs')) ^ 2)) := by
      have h16 := pow_lt_pow_base_17b hxm_lt (by decide : 1 ≤ 16)
      rw [← Nat.pow_mul, Nat.mul_comm _ 16] at h16
      exact h16
    have hexp_lt : totalOddCircuits cs' < 16 * (4 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      two_pow_lt_cancel_17b (Nat.lt_of_le_of_lt h2_le_x16 hx16_lt)
    exact laurent5_bound_contradiction (totalOddCircuits cs') hA_ge hexp_lt

end CollatzLean
