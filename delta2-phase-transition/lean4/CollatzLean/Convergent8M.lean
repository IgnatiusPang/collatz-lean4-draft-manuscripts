import CollatzLean.Sieve8MB
import CollatzLean.Convergent492k

namespace CollatzLean

/-!
# Phase 19B: `2^23` Convergent Escalation (`m ≤ 375`, `m ≤ 91`, `m ≤ 68 ⇒ 205k`, & `m ≤ 30 ⇒ 492k`)

Combining the `2^23 = 8,388,608` DropTree sieve (`Sieve8MB.lean`) with continued-fraction
convergents `(665, 1054)`, `(31867, 50508)`, and `(111202, 176251)`:

1. **`simons_de_weger_375_circuits_bound`:**
   Pushes the `40,328` ceiling (`15,601 ≤ A`, `24,727 ≤ S`) from `m ≤ 183` (`2^22`) to **`m ≤ 375`**.
2. **`simons_de_weger_91_circuits_205k_bound` & `simons_de_weger_68_circuits_205k_bound`:**
   Pushes the `205,078` ceiling (`79,335 ≤ A`, `125,743 ≤ S`) from `m ≤ 45` (`2^22`) to **`m ≤ 91`**
   (overtaking Simons–de Weger's `m ≤ 68` threshold unconditionally into the `205,078` band!).
3. **`simons_de_weger_30_circuits_492k_bound`:**
   Doubles the `492,531` ceiling (`190,537 ≤ A`, `301,994 ≤ S`) from `m ≤ 15` (`2^22`) to **`m ≤ 30`**.
-/

private theorem pow_le_pow_left_19b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_19b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_19b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_19b : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_ub_19b : 3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_19b : 2 ^ 50508 < 3 ^ 31867 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_ub_19b : 3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251_8m : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 524288 in
private theorem conv_111202_176251_ub_8m : 3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

set_option exponentiation.threshold 65536 in
private theorem sdw375_d1_all_check :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 8388610 < 2 ^ (485 + 1054 * k) * (8388610 - 375)))) = true := by
  decide

private theorem sdw375_d2_contra :
    8388610 * 22907 ^ 2 < 4 * (8388610 - 665 * 375) * (22907 - 7800) ^ 2 := by
  decide

set_option exponentiation.threshold 32768 in
private theorem sdw91_d1_1 : 3 ^ 15601 * 8388610 < 2 ^ 24727 * (8388610 - 91) := by decide

set_option exponentiation.threshold 131072 in
private theorem sdw91_d1_2 : 3 ^ 47468 * 8388610 < 2 ^ 75235 * (8388610 - 91) := by decide

private theorem sdw91_d2_contra :
    8388610 * 137648 ^ 2 < 4 * (8388610 - 31867 * 91) * (137648 - 39668) ^ 2 := by
  decide

set_option exponentiation.threshold 262144 in
private theorem sdw30_d1_0 : 3 ^ 79335 * 8388610 < 2 ^ 125743 * (8388610 - 30) := by decide

private theorem sdw30_d2_contra :
    8388610 * 274887 ^ 2 < 4 * (8388610 - 111202 * 30) * (274887 - 95269) ^ 2 := by
  decide

private theorem stern_brocot_pos_gap_19b (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_19b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_19b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_19b hratio hp
    omega

private theorem mul_sub_ge_base_19b (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_19b (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_19b M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem bernoulli_sq_19b (Q A : Nat) (_hQ : 1 ≤ Q) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have h1 := gen_bernoulli_sub_19b Q 1 (A / 2) (by omega)
  have h2 := gen_bernoulli_sub_19b Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_19b
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_19b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_19b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_19b (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_19b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_19b Q A hQ hAQ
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

private theorem allOddSteps_collatz_eq_19b (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem allEvenSteps_collatz_eq_19b (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_19b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_19b :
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
    have hr := allOddSteps_collatz_eq_19b a x hodd
    have hf := allEvenSteps_collatz_eq_19b b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_19b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem allStartsGe_mono_19b (M1 M2 : Nat) (hM : M1 ≤ M2) :
    ∀ cs x, AllStartsGe M2 cs x → AllStartsGe M1 cs x := by
  intro cs
  induction cs with
  | nil => intro x h; exact h
  | cons ab rest ih =>
    intro x h
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := h
    exact ⟨Nat.le_trans hM hx, ih (iterShortcut (a + b) x) hrest⟩

private theorem valid_sandwich_at_8m (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm_le : cs.length ≤ 8388609) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (8388610 - cs.length) ≤ 3 ^ totalOddCircuits cs * 8388610 := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_19b cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_19b cs' x_min hne' hv'
  have hx_min_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  have hge8m : AllStartsGe 8388609 cs' x_min :=
    allStartsGe_mono_19b 8388609 x_min hx_min_8m cs' x_min hge'
  obtain ⟨hratio, _, _, hdiff⟩ :=
    m_circuit_vertex_squeeze 8388609 cs' x_min hne' (by decide) (by omega) hx_min_pos
      hge8m hv' hcyc' hx_min_nontriv
  have hA_pos : 1 ≤ totalOddCircuits cs' := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab _ =>
      obtain ⟨ha, _⟩ := hv'
      simp only [totalOddCircuits]
      omega
  have hlin :
      2 ^ totalStepsCircuits cs' * (8388610 - cs'.length) ≤ 3 ^ totalOddCircuits cs' * 8388610 := by
    have hsplit : 8388610 = cs'.length + (8388610 - cs'.length) := by omega
    have h3_le : 3 ^ totalOddCircuits cs' ≤ 2 ^ totalStepsCircuits cs' := Nat.le_of_lt hratio
    have hsub_add :
        2 ^ totalStepsCircuits cs' * (8388610 - cs'.length) =
          (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs') * (8388610 - cs'.length) +
            3 ^ totalOddCircuits cs' * (8388610 - cs'.length) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h3_le]
    have hR :
        3 ^ totalOddCircuits cs' * cs'.length + 3 ^ totalOddCircuits cs' * (8388610 - cs'.length) =
          3 ^ totalOddCircuits cs' * 8388610 := by
      rw [← Nat.mul_add, ← hsplit]
    rw [hsub_add, ← hR]
    exact Nat.add_le_add_right hdiff _
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hlen', hodd', hsteps'] at hlin
  exact ⟨hA_pos, hratio, hlin⟩

private theorem sub_ge2_to_add_le_19b (x y : Nat) (h : y - x ≥ 2) : x + 2 ≤ y := by omega

private theorem dioph_665_1054_d1_19b (A S : Nat) (hA : A < 15601)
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

private theorem eq_of_add_and_sub_19b {a b c d : Nat} (hadd : a = b + c) (hsub : d = a - b) : c = d := by
  omega

private theorem dioph_31867_50508_d1_19b (A S : Nat) (hA : A < 79335)
    (heq_d1 : 31867 * S = 50508 * A + 1) :
    (A = 15601 ∧ S = 24727) ∨ (A = 47468 ∧ S = 75235) := by
  have h162 : 16266 * 50508 = 31867 * 25781 + 1 := by decide
  have hid : 31867 * (16266 * S) = 31867 * (25781 * A) + (A + 16266) := by
    calc
      31867 * (16266 * S) = 16266 * (31867 * S) := by rw [Nat.mul_left_comm]
      _ = 16266 * (50508 * A + 1) := by rw [heq_d1]
      _ = (16266 * 50508) * A + 16266 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (31867 * 25781 + 1) * A + 16266 := by rw [h162]
      _ = 31867 * (25781 * A) + (A + 16266) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  let q := 16266 * S - 25781 * A
  have hgt : 31867 * (25781 * A) < 31867 * (16266 * S) := by
    have hpos : 0 < A + 16266 := by clear h162 hid heq_d1; omega
    have hlt := Nat.lt_add_of_pos_right (n := 31867 * (25781 * A)) hpos
    rw [← hid] at hlt
    exact hlt
  have hq_pos : 1 ≤ q := by
    have hlt' := Nat.lt_of_mul_lt_mul_left hgt
    dsimp [q]
    clear h162 hid heq_d1 hgt
    omega
  have hsub : 31867 * q = 31867 * (16266 * S) - 31867 * (25781 * A) := Nat.mul_sub 31867 (16266 * S) (25781 * A)
  have hA162 : A + 16266 = 31867 * q := eq_of_add_and_sub_19b hid hsub
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq_eq : q = 1 := by clear h162 hid hsub hgt heq_d1; omega
    have hA_eq : A = 15601 := by rw [hq_eq] at hA162; clear h162 hid hsub hgt heq_d1 hq_pos; omega
    have hchk : 50508 * 15601 + 1 = 31867 * 24727 := by decide
    have hS_mul : 31867 * S = 31867 * 24727 := by rw [heq_d1, hA_eq, hchk]
    exact Or.inl ⟨hA_eq, Nat.eq_of_mul_eq_mul_left (by decide) hS_mul⟩
  · rcases Nat.lt_or_ge q 3 with hq2' | hq3
    · have hq_eq : q = 2 := by clear h162 hid hsub hgt heq_d1; omega
      have hA_eq : A = 47468 := by rw [hq_eq] at hA162; clear h162 hid hsub hgt heq_d1 hq_pos; omega
      have hchk : 50508 * 47468 + 1 = 31867 * 75235 := by decide
      have hS_mul : 31867 * S = 31867 * 75235 := by rw [heq_d1, hA_eq, hchk]
      exact Or.inr ⟨hA_eq, Nat.eq_of_mul_eq_mul_left (by decide) hS_mul⟩
    · exfalso
      have hm : 31867 * 3 ≤ 31867 * q := Nat.mul_le_mul_left 31867 hq3
      clear h162 hid hsub hgt heq_d1 hq_pos
      omega

private theorem dioph_111202_176251_d1_19b (A S : Nat) (_hA_pos : 1 ≤ A) (hA : A < 190537)
    (heq_d1 : 111202 * S = 176251 * A + 1) :
    A = 79335 ∧ S = 125743 := by
  have h318 : 31867 * 176251 = 111202 * 50508 + 1 := by decide
  have hid : 111202 * (31867 * S) = 111202 * (50508 * A) + (A + 31867) := by
    calc
      111202 * (31867 * S) = 31867 * (111202 * S) := by rw [Nat.mul_left_comm]
      _ = 31867 * (176251 * A + 1) := by rw [heq_d1]
      _ = (31867 * 176251) * A + 31867 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (111202 * 50508 + 1) * A + 31867 := by rw [h318]
      _ = 111202 * (50508 * A) + (A + 31867) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  let q := 31867 * S - 50508 * A
  have hgt : 111202 * (50508 * A) < 111202 * (31867 * S) := by
    have hpos : 0 < A + 31867 := by clear h318 hid heq_d1; omega
    have hlt := Nat.lt_add_of_pos_right (n := 111202 * (50508 * A)) hpos
    rw [← hid] at hlt
    exact hlt
  have hq_pos : 1 ≤ q := by
    have hlt' := Nat.lt_of_mul_lt_mul_left hgt
    dsimp [q]
    clear h318 hid heq_d1 hgt
    omega
  have hsub : 111202 * q = 111202 * (31867 * S) - 111202 * (50508 * A) := Nat.mul_sub 111202 (31867 * S) (50508 * A)
  have hA318 : A + 31867 = 111202 * q := eq_of_add_and_sub_19b hid hsub
  have hq_eq : q = 1 := by
    rcases Nat.lt_or_ge q 2 with hq1 | hq2
    · clear h318 hid hsub hgt heq_d1; omega
    · exfalso
      have hm : 111202 * 2 ≤ 111202 * q := Nat.mul_le_mul_left 111202 hq2
      clear h318 hid hsub hgt heq_d1 hq_pos; omega
  have hA_eq : A = 79335 := by rw [hq_eq] at hA318; clear h318 hid hsub hgt heq_d1 hq_pos; omega
  have hchk : 176251 * 79335 + 1 = 111202 * 125743 := by decide
  have hS_mul : 111202 * S = 111202 * 125743 := by rw [heq_d1, hA_eq, hchk]
  exact ⟨hA_eq, Nat.eq_of_mul_eq_mul_left (by decide) hS_mul⟩

/-- First `2^23` Convergent Escalation (`m ≤ 375 ⇒ p ≥ 40,328`):
    doubles `simons_de_weger_183_circuits_bound` (`m ≤ 183 → m ≤ 375`). -/
theorem simons_de_weger_375_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm375 : cs.length ≤ 375) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_8m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hlin375 : 2 ^ S * (8388610 - 375) ≤ 3 ^ A * 8388610 := by
    have hm : 8388610 - 375 ≤ 8388610 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hgap : 1054 * A + 1 ≤ 665 * S :=
    stern_brocot_pos_gap_19b 665 1054 A S hA_pos conv_665_1054_19b hratio
  have hA15601 : 15601 ≤ A := by
    rcases Nat.lt_or_ge A 15601 with hlt | hok
    · exfalso
      rcases Nat.lt_or_ge (665 * S - 1054 * A) 2 with hD1 | hD2
      · have heq_d1 : 665 * S = 1054 * A + 1 := by
          clear hlin375 hlin hratio
          omega
        obtain ⟨k, hk23, hA_eq, hS_eq⟩ := dioph_665_1054_d1_19b A S hlt heq_d1
        have hchk := List.all_eq_true.mp sdw375_d1_all_check k (List.mem_range.mpr hk23)
        have hlt_k := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hlt_k
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin375 hlt_k))
      · have hD2' : 1054 * A + 2 ≤ 665 * S := sub_ge2_to_add_le_19b (1054 * A) (665 * S) hD2
        have hAQ : A ≤ 22907 := by clear hlin375 hlin hratio hD2 hD2'; omega
        have hC1 : 22907 - 7800 ≤ 22907 - A / 2 := by clear hlin375 hlin hratio hD2 hD2'; omega
        have hC2 : 22907 - 7800 ≤ 22907 - (A - A / 2) := by clear hlin375 hlin hratio hD2 hD2'; omega
        exact sb_two_sided_d2_contra_19b 665 1054 A S 8388610 375 22907
          (8388610 - 665 * 375) (22907 - 7800)
          (by decide) (by decide) (by decide) (by decide) hAQ
          (Nat.le_refl _) hC1 hC2 conv_665_1054_ub_19b hD2' hlin375 sdw375_d2_contra
    · exact hok
  have hS24727 : 24727 ≤ S := by
    clear hlin375 hlin hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * S := by
      have hm := Nat.mul_le_mul_left 1054 hA15601
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_19b cs
  change totalCollatzPeriodCircuits cs = A + S at hp_eq
  exact ⟨hA15601, hS24727, by omega⟩

/-- Second `2^23` Convergent Escalation (`m ≤ 91 ⇒ p ≥ 205,078`):
    doubles `simons_de_weger_45_circuits_205k_bound` (`m ≤ 45 → m ≤ 91`). -/
theorem simons_de_weger_91_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm91 : cs.length ≤ 91) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_8m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hlin91 : 2 ^ S * (8388610 - 91) ≤ 3 ^ A * 8388610 := by
    have hm : 8388610 - 91 ≤ 8388610 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hgap : 50508 * A + 1 ≤ 31867 * S :=
    stern_brocot_pos_gap_19b 31867 50508 A S hA_pos conv_31867_50508_19b hratio
  have hA79335 : 79335 ≤ A := by
    rcases Nat.lt_or_ge A 79335 with hlt | hok
    · exfalso
      rcases Nat.lt_or_ge (31867 * S - 50508 * A) 2 with hD1 | hD2
      · have heq_d1 : 31867 * S = 50508 * A + 1 := by
          clear hlin91 hlin hratio
          omega
        rcases dioph_31867_50508_d1_19b A S hlt heq_d1 with ⟨hA0, hS0⟩ | ⟨hA0, hS0⟩
        · rw [hA0, hS0] at hlin91
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin91 sdw91_d1_1))
        · rw [hA0, hS0] at hlin91
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin91 sdw91_d1_2))
      · have hD2' : 50508 * A + 2 ≤ 31867 * S := sub_ge2_to_add_le_19b (50508 * A) (31867 * S) hD2
        have hAQ : A ≤ 137648 := by clear hlin91 hlin hratio hD2 hD2'; omega
        have hC1 : 137648 - 39668 ≤ 137648 - A / 2 := by clear hlin91 hlin hratio hD2 hD2'; omega
        have hC2 : 137648 - 39668 ≤ 137648 - (A - A / 2) := by clear hlin91 hlin hratio hD2 hD2'; omega
        exact sb_two_sided_d2_contra_19b 31867 50508 A S 8388610 91 137648
          (8388610 - 31867 * 91) (137648 - 39668)
          (by decide) (by decide) (by decide) (by decide) hAQ
          (Nat.le_refl _) hC1 hC2 conv_31867_50508_ub_19b hD2' hlin91 sdw91_d2_contra
    · exact hok
  have hS125743 : 125743 ≤ S := by
    clear hlin91 hlin hratio
    have hmul : 50508 * 79335 + 1 ≤ 31867 * S := by
      have hm := Nat.mul_le_mul_left 50508 hA79335
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_19b cs
  change totalCollatzPeriodCircuits cs = A + S at hp_eq
  exact ⟨hA79335, hS125743, by omega⟩

/-- Unconditional Simons–de Weger `m ≤ 68` Push to `p ≥ 205,078`:
    for every nontrivial Collatz cycle with `cs.length ≤ 68`, forces
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and **`205,078 ≤ p`**. -/
theorem simons_de_weger_68_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm68 : cs.length ≤ 68) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs :=
  simons_de_weger_91_circuits_205k_bound cs n hne (by omega) hn hv hcyc hnontriv

/-- Third `2^23` Convergent Escalation (`m ≤ 30 ⇒ p ≥ 492,531`):
    doubles `simons_de_weger_15_circuits_492k_bound` (`m ≤ 15 → m ≤ 30`). -/
theorem simons_de_weger_30_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm30 : cs.length ≤ 30) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_8m cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hlin30 : 2 ^ S * (8388610 - 30) ≤ 3 ^ A * 8388610 := by
    have hm : 8388610 - 30 ≤ 8388610 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hgap : 176251 * A + 1 ≤ 111202 * S :=
    stern_brocot_pos_gap_19b 111202 176251 A S hA_pos conv_111202_176251_8m hratio
  have hA190537 : 190537 ≤ A := by
    rcases Nat.lt_or_ge A 190537 with hlt | hok
    · exfalso
      rcases Nat.lt_or_ge (111202 * S - 176251 * A) 2 with hD1 | hD2
      · have heq_d1 : 111202 * S = 176251 * A + 1 := by
          clear hlin30 hlin hratio
          omega
        obtain ⟨hA0, hS0⟩ := dioph_111202_176251_d1_19b A S hA_pos hlt heq_d1
        rw [hA0, hS0] at hlin30
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin30 sdw30_d1_0))
      · have hD2' : 176251 * A + 2 ≤ 111202 * S := sub_ge2_to_add_le_19b (176251 * A) (111202 * S) hD2
        have hAQ : A ≤ 274887 := by clear hlin30 hlin hratio hD2 hD2'; omega
        have hC1 : 274887 - 95269 ≤ 274887 - A / 2 := by clear hlin30 hlin hratio hD2 hD2'; omega
        have hC2 : 274887 - 95269 ≤ 274887 - (A - A / 2) := by clear hlin30 hlin hratio hD2 hD2'; omega
        exact sb_two_sided_d2_contra_19b 111202 176251 A S 8388610 30 274887
          (8388610 - 111202 * 30) (274887 - 95269)
          (by decide) (by decide) (by decide) (by decide) hAQ
          (Nat.le_refl _) hC1 hC2 conv_111202_176251_ub_8m hD2' hlin30 sdw30_d2_contra
    · exact hok
  have hS301994 : 301994 ≤ S := by
    clear hlin30 hlin hratio
    have hmul : 176251 * 190537 + 1 ≤ 111202 * S := by
      have hm := Nat.mul_le_mul_left 176251 hA190537
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_19b cs
  change totalCollatzPeriodCircuits cs = A + S at hp_eq
  exact ⟨hA190537, hS301994, by omega⟩

end CollatzLean
