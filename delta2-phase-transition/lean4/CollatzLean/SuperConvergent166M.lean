import CollatzLean.Convergent492k

namespace CollatzLean

/-!
# Phase 18C: `166.7M`-Period Super-Convergents & Conditional Baker / Laurent `m ≤ 16` Closure

Bootstraps the Phase 17 `492k` convergent bounds (`Convergent492k.lean`) through sharp `(27/17)`
circuit telescoping (`CircuitTelescoping.lean`) and a two-stage `64`-bit rational continued-fraction
accelerator across `(111202, 176251)`, `(190537, 301994)`, `(10590737, 16785921)`, and
`(10781274, 17087915)`:

1. **`m_circuit_bootstrap_two_pow_68`:**
   For every nontrivial `m ≤ 16`-circuit cycle, sharp `(27/17)` telescoping bootstraps `A ≥ 79,335`
   (`2^28 ≤ x_min + 1`) to `A ≥ 190,537` (`2^68 ≤ x_min + 1`).
2. **`simons_de_weger_16_circuits_166m_bound`:**
   Every nontrivial cycle with **`cs.length ≤ 16`** satisfies **`64,497,107 ≤ totalOddCircuits cs`**,
   **`102,225,496 ≤ totalStepsCircuits cs`**, and **`166,722,603 ≤ totalCollatzPeriodCircuits cs`**
   (`338×` above `492,531`!).
3. **`steiner_one_circuit_166m_bound`:**
   Every nontrivial `1`-circuit cycle satisfies `64,497,107 ≤ a`, `166,722,603 ≤ 2 * a + b`, and
   `2 ^ 64497107 ≤ n + 1`.
4. **`baker_implies_no_nontrivial_le_sixteen_circuits` & `laurent_implies_no_nontrivial_le_sixteen_circuits`:**
   Closes all **`1 ≤ m ≤ 16`**-circuit cycles under **both** `EffectiveBaker23` (`13 → 16`)
   and `EffectiveLaurent23` (`5 → 16`!).
-/

private abbrev D64 : Nat := 18446744073709551616
private abbrev N12_lo : Nat := 18446810486040103570
private abbrev N12_hi : Nat := 18446810486040103571
private abbrev N13_lo : Nat := 18446745263662984461
private abbrev N13_hi : Nat := 18446745263662984462
private abbrev R14_lo : Nat := 18446745038483883992
private abbrev R15_lo : Nat := 18446744298888640251
private abbrev R15_hi : Nat := 18446744298888640309

private theorem d64_eq : D64 = 2 ^ 64 := rfl

private theorem pow_le_pow_left_18c {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_18c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_18c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_18c {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_18c hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_18c {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_18c (b := 2) (by decide) hge
    omega

private theorem allOddSteps_collatz_eq_18c (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨hxodd, hr'⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
      unfold collatzStep
      have hev : (3 * x + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
    have hs : shortcutStep x = (3 * x + 1) / 2 := by
      unfold shortcutStep
      split <;> omega
    have h2s : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hs]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    have h1a : a + 1 = 1 + a := by omega
    rw [h2a, h1a, iterCollatz_add, iterShortcut_add, h2s]
    exact iha (shortcutStep x) hr'

private theorem allEvenSteps_collatz_eq_18c (b x : Nat) (heven : AllEvenSteps b x) :
    iterCollatz b x = iterShortcut b x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ihb =>
    obtain ⟨_, hf'⟩ := heven
    have h1 : collatzStep x = x / 2 := by unfold collatzStep; split <;> omega
    have hs : shortcutStep x = x / 2 := by unfold shortcutStep; split <;> omega
    have h1s : iterCollatz 1 x = shortcutStep x := by simp only [iterCollatz, h1, hs]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, iterShortcut_add, h1s]
    exact ihb (shortcutStep x) hf'

private theorem totalCollatzPeriod_eq_odd_add_steps_18c (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_18c :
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
    have hr := allOddSteps_collatz_eq_18c a x hodd
    have hf := allEvenSteps_collatz_eq_18c b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_18c (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem gen_bernoulli_sub_18c (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hab : E * m + m ≤ M := by rw [← hadd]; exact hMm
    have hbase : M * (M - (E * m + m)) ≤ (M - E * m) * (M - m) := by
      let r := M - (E * m + m)
      have hM : M = r + E * m + m := by dsimp [r]; omega
      have hMa : M - E * m = r + m := by omega
      have hMb : M - m = r + E * m := by omega
      have hMr : M - (E * m + m) = r := rfl
      rw [hMa, hMb, hMr]
      calc
        M * r = (r + E * m + m) * r := by rw [hM]
        _ = r * r + E * m * r + m * r := by rw [Nat.add_mul, Nat.add_mul]
        _ ≤ r * r + E * m * r + m * r + E * m * m := Nat.le_add_right _ _
        _ = (r + m) * (r + E * m) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r (E * m),
                  Nat.mul_comm m (E * m), ← Nat.add_assoc]
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem stern_brocot_pos_gap_18c (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_18c (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_18c hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_18c hratio hp
    omega

private theorem mul_sub_ge_base_18c (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem bernoulli_sq_18c (Q A : Nat) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have h1 := gen_bernoulli_sub_18c Q 1 (A / 2) (by omega)
  have h2 := gen_bernoulli_sub_18c Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_18c
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_18c (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_18c (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_18c (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_18c M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_18c Q A hAQ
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

private theorem dioph_111202_176251_d1_18c (A S : Nat) (_hA_pos : 1 ≤ A) (hA : A < 190537)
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
      have hS : 111202 * S = 111202 * 125743 := by rw [heq_d1]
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

set_option exponentiation.threshold 524288 in
private theorem conv_111202_176251_18c : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 524288 in
private theorem conv_111202_176251_ub_18c :
    3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_lo : 2 ^ 176251 * N12_lo ≤ 3 ^ 111202 * D64 := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_hi : 3 ^ 111202 * D64 ≤ 2 ^ 176251 * N12_hi := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_lo : 3 ^ 190537 * N13_lo ≤ 2 ^ 301994 * D64 := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_hi : 2 ^ 301994 * D64 ≤ 3 ^ 190537 * N13_hi := by decide

set_option exponentiation.threshold 524288 in
private theorem sdw16_m28_d1 : 3 ^ 79335 * (2 ^ 28) < 2 ^ 125743 * (2 ^ 28 - 16) := by decide

private theorem sdw16_m28_d2 :
    (2 ^ 28) * 274887 ^ 2 < 4 * (2 ^ 28 - 111202 * 16) * (274887 - 95269) ^ 2 := by
  decide

set_option exponentiation.threshold 8192 in
private theorem stage1_u55 : N13_hi ^ 55 * D64 < D64 ^ 55 * N12_lo := by decide

set_option exponentiation.threshold 8192 in
private theorem r14_lo_ok : R14_lo * (D64 * N13_hi ^ 55) ≤ D64 * (N12_lo * D64 ^ 55) := by decide

set_option exponentiation.threshold 8192 in
private theorem r15_lo_ok : R15_lo * (D64 ^ 56 * N12_hi) ≤ D64 * (N13_lo ^ 56 * D64) := by decide

set_option exponentiation.threshold 8192 in
private theorem r15_hi_ok : D64 * (N13_hi ^ 56 * D64) ≤ R15_hi * (D64 ^ 56 * N12_lo) := by decide

private theorem stage1_up : D64 * (2 ^ 68) < N13_lo * (2 ^ 68 - 190537 * 16) := by decide

private theorem stage2_up : D64 * (2 ^ 68) < R15_lo * (2 ^ 68 - 10781274 * 16) := by decide

private theorem stage2_u4 : R15_hi ^ 4 * D64 < D64 ^ 4 * R14_lo := by decide

private theorem ratio16_check :
    ((List.range 16).all (fun i =>
      let m := i + 1
      decide (27 ^ m - 17 ^ m ≤ 2785 * (10 * 17 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 2048 in
private theorem baker16_base_250 : 17 * (2785 * 250 + 2784) ^ 10 < 2 ^ 250 := by decide

private theorem baker16_step_ratio : 251 ^ 10 < 2 * 250 ^ 10 := by decide

private theorem laurent16_base_27 : 2785 * (5 + 30 * 27 ^ 2) < 2 ^ 26 := by decide

set_option exponentiation.threshold 4096 in
private theorem x_min_pow2_floor_of_odd_ge
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm1 : 1 ≤ cs.length) (hm16 : cs.length ≤ 16) (hv : ValidCircuits cs x_min) :
    2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 2785 ∧
    2 ^ (totalOddCircuits cs / 2785) ≤ x_min + 1 := by
  have hsharp := m_circuit_sharp_telescoping cs x_min hne hv
  have hmem16 : cs.length ∈ (List.range 16).map (· + 1) := by
    have hlt : cs.length - 1 < 16 := by omega
    have hmem0 := List.mem_range.mpr hlt
    have hm := List.mem_map_of_mem hmem0 (f := (· + 1))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    rw [heq] at hm
    exact hm
  have hratio : 27 ^ cs.length - 17 ^ cs.length ≤ 2785 * (10 * 17 ^ (cs.length - 1)) := by
    have hall := List.all_eq_true.mp ratio16_check (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hpow :
      (2 ^ totalOddCircuits cs) ^ (10 * 17 ^ (cs.length - 1)) ≤
        ((x_min + 1) ^ 2785) ^ (10 * 17 ^ (cs.length - 1)) := by
    calc
      (2 ^ totalOddCircuits cs) ^ (10 * 17 ^ (cs.length - 1))
          = 2 ^ (totalOddCircuits cs * (10 * 17 ^ (cs.length - 1))) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (10 * 17 ^ (cs.length - 1) * totalOddCircuits cs) := by rw [Nat.mul_comm]
      _ ≤ (x_min + 1) ^ (27 ^ cs.length - 17 ^ cs.length) := hsharp
      _ ≤ (x_min + 1) ^ (2785 * (10 * 17 ^ (cs.length - 1))) :=
            pow_le_pow_exp_18c (Nat.succ_pos x_min) hratio
      _ = ((x_min + 1) ^ 2785) ^ (10 * 17 ^ (cs.length - 1)) := Nat.pow_mul (x_min + 1) 2785 _
  have hden_pos : 1 ≤ 10 * 17 ^ (cs.length - 1) :=
    Nat.mul_pos (by decide) (one_le_pow_pos 17 (cs.length - 1) (by decide))
  have h2_le : 2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 2785 :=
    pow_le_cancel_left_18c hden_pos hpow
  refine ⟨h2_le, ?_⟩
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ (totalOddCircuits cs / 2785)) with hlt | hge
  · exfalso
    have hpow_lt := pow_lt_pow_base_18c hlt (by decide : 1 ≤ 2785)
    have hpow_le : (2 ^ (totalOddCircuits cs / 2785)) ^ 2785 ≤ 2 ^ totalOddCircuits cs := by
      rw [← Nat.pow_mul, Nat.mul_comm (totalOddCircuits cs / 2785) 2785]
      exact pow_le_pow_exp_18c (by decide) (Nat.mul_div_le (totalOddCircuits cs) 2785)
    omega
  · exact hge

private theorem linear_squeeze_lift_M (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
    (hM0 : M0 ≤ M_x) (_hm : m ≤ M0)
    (hlin : 2 ^ S * (M_x - m) ≤ 3 ^ A * M_x) :
    2 ^ S * (M0 - m) ≤ 3 ^ A * M0 := by
  have hM_mul : (M0 - m) * M_x ≤ M0 * (M_x - m) := by
    have hm_le : m * M0 ≤ m * M_x := Nat.mul_le_mul_left m hM0
    have hL : (M0 - m) * M_x = M0 * M_x - m * M_x := Nat.sub_mul M0 m M_x
    have hR : M0 * (M_x - m) = M0 * M_x - M0 * m := Nat.mul_sub M0 M_x m
    rw [Nat.mul_comm M0 m] at hR
    rw [hL, hR]
    omega
  have h1 : (2 ^ S * (M0 - m)) * M_x ≤ (2 ^ S * (M_x - m)) * M0 := by
    calc
      (2 ^ S * (M0 - m)) * M_x = 2 ^ S * ((M0 - m) * M_x) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ S * (M0 * (M_x - m)) := Nat.mul_le_mul_left _ hM_mul
      _ = (2 ^ S * (M_x - m)) * M0 := by
            rw [← Nat.mul_assoc, Nat.mul_right_comm (2 ^ S) M0 (M_x - m)]
  have h2 : (2 ^ S * (M_x - m)) * M0 ≤ (3 ^ A * M0) * M_x := by
    calc
      (2 ^ S * (M_x - m)) * M0 ≤ (3 ^ A * M_x) * M0 := Nat.mul_le_mul_right M0 hlin
      _ = (3 ^ A * M0) * M_x := by rw [Nat.mul_assoc, Nat.mul_comm M_x M0, ← Nat.mul_assoc]
  have hcomb := Nat.le_trans h1 h2
  have hpos : 0 < M_x := Nat.lt_of_lt_of_le hM0_pos hM0
  exact Nat.le_of_mul_le_mul_right hcomb hpos

private theorem le_div_of_mul_le_18c {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
    c ≤ a / b := by
  rcases Nat.lt_or_ge (a / b) c with hlt | hle
  · exfalso
    have hc1 : a / b + 1 ≤ c := hlt
    have hm1 : (a / b + 1) * b ≤ c * b := Nat.mul_le_mul_right b hc1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b] at hm1
    have hdm := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    omega
  · exact hle

private theorem gap_d1_eq_18c {X Y : Nat} (h1 : Y + 1 ≤ X) (h2 : X - Y < 2) : X = Y + 1 := by
  omega

private theorem sub_ge_two_imp_add_two_le_18c {X Y : Nat} (h : 2 ≤ X - Y) : Y + 2 ≤ X := by
  omega

private theorem c_half_bounds_190537_18c {A : Nat} (hlt : A < 190537) :
    274887 - 95269 ≤ 274887 - A / 2 ∧ 274887 - 95269 ≤ 274887 - (A - A / 2) := by
  omega

/-- Telescoping `2^68` Bootstrap for `m ≤ 16`-Circuit Cycles:
    given a nontrivial rotated min-vertex circuit list `(x_min, cs)` with `cs.length ≤ 16`,
    **`190,537 ≤ totalOddCircuits cs`** and **`2 ^ 68 ≤ x_min + 1`**. -/
theorem m_circuit_bootstrap_two_pow_68 (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm16 : cs.length ≤ 16) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    2 ^ 68 ≤ x_min + 1 ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 68 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 68 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_18c cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_18c cs x_min hne hv
  have hx_4m : 4194305 ≤ x_min :=
    nontrivial_cycle_all_ge_4194305 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  obtain ⟨hA_79k, _, _⟩ :=
    simons_de_weger_45_circuits_205k_bound cs x_min hne
      (Nat.le_trans hm16 (by decide : 16 ≤ 45)) hx_pos hv hcyc hnontriv
  have hx_28 : 2 ^ 28 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_of_odd_ge cs x_min hne hm_pos hm16 hv).2
    have hdiv : 28 ≤ totalOddCircuits cs / 2785 :=
      le_div_of_mul_le_18c (by decide) (Nat.le_trans (by decide : 28 * 2785 ≤ 79335) hA_79k)
    exact Nat.le_trans (pow_le_pow_exp_18c (by decide) hdiv) hfl
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos
      (Nat.le_trans hm16 (Nat.le_trans (by decide : 16 ≤ 4194305) hx_4m)) hx_pos
      hge hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hA_pos : 1 ≤ A := Nat.le_trans (by decide : 1 ≤ 79335) hA_79k
  have hm_28 : cs.length ≤ 2 ^ 28 := Nat.le_trans hm16 (by decide : 16 ≤ 2 ^ 28)
  have hlin_28 : 2 ^ S * (2 ^ 28 - cs.length) ≤ 3 ^ A * 2 ^ 28 :=
    linear_squeeze_lift_M A S (x_min + 1) (2 ^ 28) cs.length (by decide) hx_28 hm_28 hlin_x
  have hlin_28_16 : 2 ^ S * (2 ^ 28 - 16) ≤ 3 ^ A * 2 ^ 28 := by
    have hm : 2 ^ 28 - 16 ≤ 2 ^ 28 - cs.length := Nat.sub_le_sub_left hm16 (2 ^ 28)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin_28
  have hgap : 176251 * A + 1 ≤ 111202 * S :=
    stern_brocot_pos_gap_18c 111202 176251 A S hA_pos conv_111202_176251_18c hratio
  have hA190537 : 190537 ≤ A := by
    rcases Nat.lt_or_ge A 190537 with hlt | hok
    · exfalso
      rcases Nat.lt_or_ge (111202 * S - 176251 * A) 2 with hD1 | hD2
      · have heq_d1 : 111202 * S = 176251 * A + 1 := gap_d1_eq_18c hgap hD1
        obtain ⟨hA0, hS0⟩ := dioph_111202_176251_d1_18c A S hA_pos hlt heq_d1
        rw [hA0, hS0] at hlin_28_16
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin_28_16 sdw16_m28_d1))
      · have hAQ : A ≤ 274887 := Nat.le_trans (Nat.le_of_lt hlt) (by decide : 190537 ≤ 274887)
        obtain ⟨hC1, hC2⟩ := c_half_bounds_190537_18c hlt
        have hD_lo : 2 ^ 28 - 111202 * 16 ≤ 2 ^ 28 - 111202 * 16 := Nat.le_refl _
        exact sb_two_sided_d2_contra_18c 111202 176251 A S (2 ^ 28) 16 274887
          (2 ^ 28 - 111202 * 16) (274887 - 95269)
          (by decide) (by decide) (by decide) (by decide) hAQ
          hD_lo hC1 hC2
          conv_111202_176251_ub_18c
          (sub_ge_two_imp_add_two_le_18c hD2)
          hlin_28_16 sdw16_m28_d2
    · exact hok
  have hx_68 : 2 ^ 68 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_of_odd_ge cs x_min hne hm_pos hm16 hv).2
    have hdiv : 68 ≤ A / 2785 :=
      le_div_of_mul_le_18c (by decide) (Nat.le_trans (by decide : 68 * 2785 ≤ 190537) hA190537)
    exact Nat.le_trans (pow_le_pow_exp_18c (by decide) hdiv) hfl
  have hm_68 : cs.length ≤ 2 ^ 68 := Nat.le_trans hm16 (by decide : 16 ≤ 2 ^ 68)
  have hlin_68 : 2 ^ S * (2 ^ 68 - cs.length) ≤ 3 ^ A * 2 ^ 68 :=
    linear_squeeze_lift_M A S (x_min + 1) (2 ^ 68) cs.length (by decide) hx_68 hm_68 hlin_x
  exact ⟨hA190537, hx_68, hratio, hlin_68⟩

private theorem upper_conv_gap_pos
    (pU qU Rlo A S M m : Nat) (hA : 1 ≤ A)
    (hD_le : D64 ≤ Rlo) (hconv : 3 ^ pU * Rlo ≤ 2 ^ qU * D64)
    (hm : pU * m ≤ M) (hlin : 2 ^ S * (M - m) ≤ 3 ^ A * M)
    (hnum : D64 * M < Rlo * (M - pU * m)) :
    pU * S + 1 ≤ qU * A := by
  rcases Nat.lt_or_ge (pU * S) (qU * A) with hlt | hle
  · exact hlt
  · exfalso
    have hpowM := pow_le_pow_left_18c (e := pU) hlin
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S pU,
        ← Nat.pow_mul, Nat.mul_comm A pU] at hpowM
    have hq_le : 2 ^ (qU * A) ≤ 2 ^ (pU * S) := pow_le_pow_exp_18c (by decide) hle
    have hM_mul : 2 ^ (qU * A) * (M - m) ^ pU ≤ 3 ^ (pU * A) * M ^ pU :=
      Nat.le_trans (Nat.mul_le_mul_right ((M - m) ^ pU) hq_le) hpowM
    have hbern := gen_bernoulli_sub_18c M m pU hm
    have h1 : 2 ^ (qU * A) * (M ^ pU * (M - pU * m)) ≤ 2 ^ (qU * A) * (M * (M - m) ^ pU) :=
      Nat.mul_le_mul_left _ hbern
    have h2 : 2 ^ (qU * A) * (M * (M - m) ^ pU) ≤ M * (3 ^ (pU * A) * M ^ pU) := by
      have hm_m := Nat.mul_le_mul_left M hM_mul
      rw [Nat.mul_left_comm M (2 ^ (qU * A))] at hm_m
      exact hm_m
    have hL1 : 2 ^ (qU * A) * (M ^ pU * (M - pU * m)) = M ^ pU * (2 ^ (qU * A) * (M - pU * m)) :=
      Nat.mul_left_comm _ _ _
    have hR1 : M * (3 ^ (pU * A) * M ^ pU) = M ^ pU * (3 ^ (pU * A) * M) := by
      rw [Nat.mul_left_comm M (3 ^ (pU * A)), Nat.mul_comm M (M ^ pU),
          Nat.mul_left_comm (3 ^ (pU * A)) (M ^ pU) M]
    have h12 := Nat.le_trans h1 h2
    rw [hL1, hR1] at h12
    have hM_pos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hM_p
      · simp at hnum
      · exact hM_p
    have hMp_pos : 0 < M ^ pU := one_le_pow_pos M pU hM_pos
    have hmain := Nat.le_of_mul_le_mul_left h12 hMp_pos
    have h32_base : 3 ^ pU ≤ 2 ^ qU := by
      have h1' : 3 ^ pU * D64 ≤ 3 ^ pU * Rlo := Nat.mul_le_mul_left _ hD_le
      have hD_pos : 0 < D64 := by decide
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1' hconv) hD_pos
    have hconv_A : 3 ^ (pU * A) * Rlo ≤ 2 ^ (qU * A) * D64 := by
      have hsp : A = (A - 1) + 1 := (Nat.sub_add_cancel hA).symm
      have hexp_p : pU * (A - 1) + pU = pU * A := by
        calc
          pU * (A - 1) + pU = pU * (A - 1) + pU * 1 := by rw [Nat.mul_one]
          _ = pU * ((A - 1) + 1) := (Nat.mul_add pU (A - 1) 1).symm
          _ = pU * A := by rw [← hsp]
      have hexp_q : qU * (A - 1) + qU = qU * A := by
        calc
          qU * (A - 1) + qU = qU * (A - 1) + qU * 1 := by rw [Nat.mul_one]
          _ = qU * ((A - 1) + 1) := (Nat.mul_add qU (A - 1) 1).symm
          _ = qU * A := by rw [← hsp]
      have h3_prev : 3 ^ (pU * (A - 1)) ≤ 2 ^ (qU * (A - 1)) := by
        calc
          3 ^ (pU * (A - 1)) = (3 ^ pU) ^ (A - 1) := Nat.pow_mul 3 pU (A - 1)
          _ ≤ (2 ^ qU) ^ (A - 1) := pow_le_pow_left_18c h32_base
          _ = 2 ^ (qU * (A - 1)) := (Nat.pow_mul 2 qU (A - 1)).symm
      have hmul := Nat.mul_le_mul h3_prev hconv
      have hL3 : 3 ^ (pU * (A - 1)) * (3 ^ pU * Rlo) = 3 ^ (pU * A) * Rlo := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, hexp_p]
      have hR2 : 2 ^ (qU * (A - 1)) * (2 ^ qU * D64) = 2 ^ (qU * A) * D64 := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, hexp_q]
      rw [hL3, hR2] at hmul
      exact hmul
    have hm1 := Nat.mul_le_mul_left (2 ^ (qU * A)) (Nat.mul_le_mul_right (M - pU * m) hconv_A)
    have hm2 := Nat.mul_le_mul_left (2 ^ (qU * A) * D64) hmain
    have hL_eq :
        2 ^ (qU * A) * (3 ^ (pU * A) * Rlo * (M - pU * m)) =
          (2 ^ (qU * A) * 3 ^ (pU * A)) * (Rlo * (M - pU * m)) := by
      calc
        2 ^ (qU * A) * (3 ^ (pU * A) * Rlo * (M - pU * m))
            = 2 ^ (qU * A) * (3 ^ (pU * A) * (Rlo * (M - pU * m))) := by
                rw [Nat.mul_assoc (3 ^ (pU * A))]
        _ = (2 ^ (qU * A) * 3 ^ (pU * A)) * (Rlo * (M - pU * m)) := (Nat.mul_assoc _ _ _).symm
    have hmid_L :
        2 ^ (qU * A) * (2 ^ (qU * A) * D64 * (M - pU * m)) =
          (2 ^ (qU * A) * D64) * (2 ^ (qU * A) * (M - pU * m)) := by
      calc
        2 ^ (qU * A) * (2 ^ (qU * A) * D64 * (M - pU * m))
            = 2 ^ (qU * A) * ((2 ^ (qU * A) * D64) * (M - pU * m)) := rfl
        _ = (2 ^ (qU * A) * D64) * (2 ^ (qU * A) * (M - pU * m)) :=
              Nat.mul_left_comm (2 ^ (qU * A)) (2 ^ (qU * A) * D64) (M - pU * m)
    have hR_eq :
        (2 ^ (qU * A) * D64) * (3 ^ (pU * A) * M) =
          (2 ^ (qU * A) * 3 ^ (pU * A)) * (D64 * M) := by
      calc
        (2 ^ (qU * A) * D64) * (3 ^ (pU * A) * M)
            = 2 ^ (qU * A) * (D64 * (3 ^ (pU * A) * M)) := Nat.mul_assoc _ _ _
        _ = 2 ^ (qU * A) * (3 ^ (pU * A) * (D64 * M)) := by rw [Nat.mul_left_comm D64]
        _ = (2 ^ (qU * A) * 3 ^ (pU * A)) * (D64 * M) := (Nat.mul_assoc _ _ _).symm
    rw [hL_eq, hmid_L] at hm1
    rw [hR_eq] at hm2
    have htot := Nat.le_trans hm1 hm2
    have hpos23 : 0 < 2 ^ (qU * A) * 3 ^ (pU * A) :=
      Nat.mul_pos (one_le_pow_pos 2 _ (by omega)) (one_le_pow_pos 3 _ (by omega))
    have hfin := Nat.le_of_mul_le_mul_left htot hpos23
    omega

private theorem lower_conv_mult_step
    (pU qU pL qL R_L_lo R_U_hi k u v A S : Nat)
    (hA : A = pU * u + pL * v) (hS : S = qU * u + qL * v) (hv : 1 ≤ v)
    (hratio : 3 ^ A < 2 ^ S)
    (hL : 2 ^ qL * R_L_lo ≤ 3 ^ pL * D64)
    (hU : 2 ^ qU * D64 ≤ 3 ^ pU * R_U_hi)
    (hRU : D64 ≤ R_U_hi)
    (hk : R_U_hi ^ k * D64 < D64 ^ k * R_L_lo) :
    k * v + 1 ≤ u := by
  rcases Nat.lt_or_ge (k * v) u with hlt | hle
  · exact hlt
  · exfalso
    have hUu := pow_le_pow_left_18c (e := u) hU
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hUu
    have hrem : D64 ^ (k * v - u) ≤ R_U_hi ^ (k * v - u) := pow_le_pow_left_18c hRU
    have hUu_pad : 2 ^ (qU * u) * D64 ^ (k * v) ≤ 3 ^ (pU * u) * R_U_hi ^ (k * v) := by
      have hm := Nat.mul_le_mul hUu hrem
      have hsplit : u + (k * v - u) = k * v := by omega
      have hL_p : (2 ^ (qU * u) * D64 ^ u) * D64 ^ (k * v - u) = 2 ^ (qU * u) * D64 ^ (k * v) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hsplit]
      have hR_p : (3 ^ (pU * u) * R_U_hi ^ u) * R_U_hi ^ (k * v - u) = 3 ^ (pU * u) * R_U_hi ^ (k * v) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hsplit]
      rw [hL_p, hR_p] at hm
      exact hm
    have hLv := pow_le_pow_left_18c (e := v) hL
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hLv
    have hprod := Nat.mul_le_mul hUu_pad hLv
    have hL_c :
        (2 ^ (qU * u) * D64 ^ (k * v)) * (2 ^ (qL * v) * R_L_lo ^ v) =
          2 ^ S * (D64 ^ k * R_L_lo) ^ v := by
      calc
        (2 ^ (qU * u) * D64 ^ (k * v)) * (2 ^ (qL * v) * R_L_lo ^ v)
            = (2 ^ (qU * u) * 2 ^ (qL * v)) * (D64 ^ (k * v) * R_L_lo ^ v) := by
                rw [Nat.mul_assoc (2 ^ (qU * u)), Nat.mul_left_comm (D64 ^ (k * v)), ← Nat.mul_assoc]
        _ = 2 ^ S * (((D64 ^ k) ^ v) * R_L_lo ^ v) := by
              rw [← Nat.pow_add, ← hS, Nat.pow_mul]
        _ = 2 ^ S * (D64 ^ k * R_L_lo) ^ v := by rw [← Nat.mul_pow]
    have hR_c :
        (3 ^ (pU * u) * R_U_hi ^ (k * v)) * (3 ^ (pL * v) * D64 ^ v) =
          3 ^ A * (R_U_hi ^ k * D64) ^ v := by
      calc
        (3 ^ (pU * u) * R_U_hi ^ (k * v)) * (3 ^ (pL * v) * D64 ^ v)
            = (3 ^ (pU * u) * 3 ^ (pL * v)) * (R_U_hi ^ (k * v) * D64 ^ v) := by
                rw [Nat.mul_assoc (3 ^ (pU * u)), Nat.mul_left_comm (R_U_hi ^ (k * v)), ← Nat.mul_assoc]
        _ = 3 ^ A * (((R_U_hi ^ k) ^ v) * D64 ^ v) := by
              rw [← Nat.pow_add, ← hA, Nat.pow_mul]
        _ = 3 ^ A * (R_U_hi ^ k * D64) ^ v := by rw [← Nat.mul_pow]
    rw [hL_c, hR_c] at hprod
    have hpow_strict : (R_U_hi ^ k * D64) ^ v < (D64 ^ k * R_L_lo) ^ v :=
      pow_lt_pow_base_18c hk hv
    have hm_1 : 3 ^ A * (R_U_hi ^ k * D64) ^ v < 3 ^ A * (D64 ^ k * R_L_lo) ^ v :=
      Nat.mul_lt_mul_of_pos_left hpow_strict (one_le_pow_pos 3 A (by omega))
    have hpos_pow : 0 < (D64 ^ k * R_L_lo) ^ v := by
      have hpos_b : 0 < D64 ^ k * R_L_lo := by
        have hRU_pos : 1 ≤ R_U_hi := Nat.le_trans (by decide : 1 ≤ D64) hRU
        have h1 : 0 < R_U_hi ^ k * D64 := Nat.mul_pos (one_le_pow_pos R_U_hi k hRU_pos) (by decide)
        omega
      exact one_le_pow_pos _ v hpos_b
    have hm_2 : 3 ^ A * (D64 ^ k * R_L_lo) ^ v < 2 ^ S * (D64 ^ k * R_L_lo) ^ v :=
      Nat.mul_lt_mul_of_pos_right hratio hpos_pow
    omega

set_option exponentiation.threshold 17000000 in
private theorem c14_lo : 2 ^ 16785921 * R14_lo ≤ 3 ^ 10590737 * D64 := by
  have h55 := pow_le_pow_left_18c (e := 55) c13_hi
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h55
  have hprod := Nat.mul_le_mul c12_lo h55
  have hexp2 : 176251 + 301994 * 55 = 16785921 := by decide
  have hexp3 : 111202 + 190537 * 55 = 10590737 := by decide
  have hL_eq :
      (2 ^ 176251 * N12_lo) * (2 ^ (301994 * 55) * D64 ^ 55) =
        2 ^ 16785921 * (N12_lo * D64 ^ 55) := by
    calc
      (2 ^ 176251 * N12_lo) * (2 ^ (301994 * 55) * D64 ^ 55)
          = (2 ^ 176251 * 2 ^ (301994 * 55)) * (N12_lo * D64 ^ 55) := by
              rw [Nat.mul_assoc (2 ^ 176251), Nat.mul_left_comm N12_lo, ← Nat.mul_assoc]
      _ = 2 ^ 16785921 * (N12_lo * D64 ^ 55) := by rw [← Nat.pow_add, hexp2]
  have hR_eq :
      (3 ^ 111202 * D64) * (3 ^ (190537 * 55) * N13_hi ^ 55) =
        3 ^ 10590737 * (D64 * N13_hi ^ 55) := by
    calc
      (3 ^ 111202 * D64) * (3 ^ (190537 * 55) * N13_hi ^ 55)
          = (3 ^ 111202 * 3 ^ (190537 * 55)) * (D64 * N13_hi ^ 55) := by
              rw [Nat.mul_assoc (3 ^ 111202), Nat.mul_left_comm D64, ← Nat.mul_assoc]
      _ = 3 ^ 10590737 * (D64 * N13_hi ^ 55) := by rw [← Nat.pow_add, hexp3]
  rw [hL_eq, hR_eq] at hprod
  have hstep1 := Nat.mul_le_mul_left (2 ^ 16785921) r14_lo_ok
  have hstep2 := Nat.mul_le_mul_left D64 hprod
  have hL_tot :
      2 ^ 16785921 * (R14_lo * (D64 * N13_hi ^ 55)) =
        (2 ^ 16785921 * R14_lo) * (D64 * N13_hi ^ 55) := (Nat.mul_assoc _ _ _).symm
  have hmid1 :
      2 ^ 16785921 * (D64 * (N12_lo * D64 ^ 55)) =
        D64 * (2 ^ 16785921 * (N12_lo * D64 ^ 55)) := Nat.mul_left_comm _ _ _
  have hR_tot :
      D64 * (3 ^ 10590737 * (D64 * N13_hi ^ 55)) =
        (3 ^ 10590737 * D64) * (D64 * N13_hi ^ 55) := by
    rw [Nat.mul_left_comm D64 (3 ^ 10590737), ← Nat.mul_assoc]
  have htot := Nat.le_trans hstep1 (by rw [hmid1]; exact hstep2)
  rw [hL_tot, hR_tot] at htot
  have hpos : 0 < D64 * N13_hi ^ 55 := Nat.mul_pos (by decide) (one_le_pow_pos N13_hi 55 (by decide))
  exact Nat.le_of_mul_le_mul_right htot hpos

set_option exponentiation.threshold 18000000 in
private theorem c15_lo : 3 ^ 10781274 * R15_lo ≤ 2 ^ 17087915 * D64 := by
  have h56 := pow_le_pow_left_18c (e := 56) c13_lo
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h56
  have hprod := Nat.mul_le_mul h56 c12_hi
  have hexp3 : 190537 * 56 + 111202 = 10781274 := by decide
  have hexp2 : 301994 * 56 + 176251 = 17087915 := by decide
  have hL_eq :
      (3 ^ (190537 * 56) * N13_lo ^ 56) * (3 ^ 111202 * D64) =
        3 ^ 10781274 * (N13_lo ^ 56 * D64) := by
    calc
      (3 ^ (190537 * 56) * N13_lo ^ 56) * (3 ^ 111202 * D64)
          = (3 ^ (190537 * 56) * 3 ^ 111202) * (N13_lo ^ 56 * D64) := by
              rw [Nat.mul_assoc (3 ^ (190537 * 56)), Nat.mul_left_comm (N13_lo ^ 56), ← Nat.mul_assoc]
      _ = 3 ^ 10781274 * (N13_lo ^ 56 * D64) := by rw [← Nat.pow_add, hexp3]
  have hR_eq :
      (2 ^ (301994 * 56) * D64 ^ 56) * (2 ^ 176251 * N12_hi) =
        2 ^ 17087915 * (D64 ^ 56 * N12_hi) := by
    calc
      (2 ^ (301994 * 56) * D64 ^ 56) * (2 ^ 176251 * N12_hi)
          = (2 ^ (301994 * 56) * 2 ^ 176251) * (D64 ^ 56 * N12_hi) := by
              rw [Nat.mul_assoc (2 ^ (301994 * 56)), Nat.mul_left_comm (D64 ^ 56), ← Nat.mul_assoc]
      _ = 2 ^ 17087915 * (D64 ^ 56 * N12_hi) := by rw [← Nat.pow_add, hexp2]
  rw [hL_eq, hR_eq] at hprod
  have hstep1 := Nat.mul_le_mul_left (3 ^ 10781274) r15_lo_ok
  have hstep2 := Nat.mul_le_mul_left D64 hprod
  have hL_tot :
      3 ^ 10781274 * (R15_lo * (D64 ^ 56 * N12_hi)) =
        (3 ^ 10781274 * R15_lo) * (D64 ^ 56 * N12_hi) := (Nat.mul_assoc _ _ _).symm
  have hmid :
      3 ^ 10781274 * (D64 * (N13_lo ^ 56 * D64)) =
        D64 * (3 ^ 10781274 * (N13_lo ^ 56 * D64)) := Nat.mul_left_comm _ _ _
  have hR_tot :
      D64 * (2 ^ 17087915 * (D64 ^ 56 * N12_hi)) =
        (2 ^ 17087915 * D64) * (D64 ^ 56 * N12_hi) := by
    rw [Nat.mul_left_comm D64 (2 ^ 17087915), ← Nat.mul_assoc]
  have htot := Nat.le_trans hstep1 (by rw [hmid]; exact hstep2)
  rw [hL_tot, hR_tot] at htot
  have hpos : 0 < D64 ^ 56 * N12_hi := Nat.mul_pos (one_le_pow_pos D64 56 (by decide)) (by decide)
  exact Nat.le_of_mul_le_mul_right htot hpos

set_option exponentiation.threshold 18000000 in
private theorem c15_hi : 2 ^ 17087915 * D64 ≤ 3 ^ 10781274 * R15_hi := by
  have h56 := pow_le_pow_left_18c (e := 56) c13_hi
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h56
  have hprod := Nat.mul_le_mul h56 c12_lo
  have hexp2 : 301994 * 56 + 176251 = 17087915 := by decide
  have hexp3 : 190537 * 56 + 111202 = 10781274 := by decide
  have hL_eq :
      (2 ^ (301994 * 56) * D64 ^ 56) * (2 ^ 176251 * N12_lo) =
        2 ^ 17087915 * (D64 ^ 56 * N12_lo) := by
    calc
      (2 ^ (301994 * 56) * D64 ^ 56) * (2 ^ 176251 * N12_lo)
          = (2 ^ (301994 * 56) * 2 ^ 176251) * (D64 ^ 56 * N12_lo) := by
              rw [Nat.mul_assoc (2 ^ (301994 * 56)), Nat.mul_left_comm (D64 ^ 56), ← Nat.mul_assoc]
      _ = 2 ^ 17087915 * (D64 ^ 56 * N12_lo) := by rw [← Nat.pow_add, hexp2]
  have hR_eq :
      (3 ^ (190537 * 56) * N13_hi ^ 56) * (3 ^ 111202 * D64) =
        3 ^ 10781274 * (N13_hi ^ 56 * D64) := by
    calc
      (3 ^ (190537 * 56) * N13_hi ^ 56) * (3 ^ 111202 * D64)
          = (3 ^ (190537 * 56) * 3 ^ 111202) * (N13_hi ^ 56 * D64) := by
              rw [Nat.mul_assoc (3 ^ (190537 * 56)), Nat.mul_left_comm (N13_hi ^ 56), ← Nat.mul_assoc]
      _ = 3 ^ 10781274 * (N13_hi ^ 56 * D64) := by rw [← Nat.pow_add, hexp3]
  rw [hL_eq, hR_eq] at hprod
  have hstep1 := Nat.mul_le_mul_left D64 hprod
  have hstep2 := Nat.mul_le_mul_left (3 ^ 10781274) r15_hi_ok
  have hL_tot :
      D64 * (2 ^ 17087915 * (D64 ^ 56 * N12_lo)) =
        (2 ^ 17087915 * D64) * (D64 ^ 56 * N12_lo) := by
    rw [Nat.mul_left_comm D64 (2 ^ 17087915), ← Nat.mul_assoc]
  have hmid :
      D64 * (3 ^ 10781274 * (N13_hi ^ 56 * D64)) =
        3 ^ 10781274 * (D64 * (N13_hi ^ 56 * D64)) := Nat.mul_left_comm _ _ _
  have hR_tot :
      3 ^ 10781274 * (R15_hi * (D64 ^ 56 * N12_lo)) =
        (3 ^ 10781274 * R15_hi) * (D64 ^ 56 * N12_lo) := (Nat.mul_assoc _ _ _).symm
  have htot := Nat.le_trans (by rw [← hmid]; exact hstep1) hstep2
  rw [hL_tot, hR_tot] at htot
  have hpos : 0 < D64 ^ 56 * N12_lo := Nat.mul_pos (one_le_pow_pos D64 56 (by decide)) (by decide)
  exact Nat.le_of_mul_le_mul_right htot hpos

private theorem valid_sandwich_at_2p68 (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm16 : cs.length ≤ 16) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 68 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 68 := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm16' : cs'.length ≤ 16 := by omega
  obtain ⟨hA_ge, _, hratio, hlin68⟩ :=
    m_circuit_bootstrap_two_pow_68 cs' x_min hne' hm16' hx_min_pos hge' hv' hcyc' hx_min_nontriv
  rw [hodd'] at hA_ge
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin68
  exact ⟨Nat.le_trans (by decide : 1 ≤ 190537) hA_ge, hratio, hlin68⟩

private theorem stage1_unimodular_ident (A S u v : Nat)
    (hu : u = 111202 * S - 176251 * A) (hv : v = 301994 * A - 190537 * S)
    (hgap_lo : 176251 * A ≤ 111202 * S) (hgap_hi : 190537 * S ≤ 301994 * A) :
    A = 190537 * u + 111202 * v ∧ S = 301994 * u + 176251 * v := by
  have hdet1 : 111202 * 301994 = 190537 * 176251 + 1 := by decide
  have hu_mul : 190537 * u = 190537 * (111202 * S) - 190537 * (176251 * A) := by
    rw [hu, Nat.mul_sub]
  have hv_mul : 111202 * v = 111202 * (301994 * A) - 111202 * (190537 * S) := by
    rw [hv, Nat.mul_sub]
  have hAS1 : 190537 * (176251 * A) ≤ 190537 * (111202 * S) := Nat.mul_le_mul_left 190537 hgap_lo
  have hAS2 : 111202 * (190537 * S) ≤ 111202 * (301994 * A) := Nat.mul_le_mul_left 111202 hgap_hi
  have hS_eq_t : 190537 * (111202 * S) = 111202 * (190537 * S) := Nat.mul_left_comm _ _ _
  have hA_big : 111202 * (301994 * A) = 190537 * (176251 * A) + A := by
    rw [← Nat.mul_assoc, hdet1, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have huS : 301994 * u = 301994 * (111202 * S) - 301994 * (176251 * A) := by
    rw [hu, Nat.mul_sub]
  have hvS : 176251 * v = 176251 * (301994 * A) - 176251 * (190537 * S) := by
    rw [hv, Nat.mul_sub]
  have hSA1 : 301994 * (176251 * A) ≤ 301994 * (111202 * S) := Nat.mul_le_mul_left 301994 hgap_lo
  have hSA2 : 176251 * (190537 * S) ≤ 176251 * (301994 * A) := Nat.mul_le_mul_left 176251 hgap_hi
  have hA_eq_t : 301994 * (176251 * A) = 176251 * (301994 * A) := Nat.mul_left_comm _ _ _
  have hS_big : 301994 * (111202 * S) = 176251 * (190537 * S) + S := by
    rw [← Nat.mul_assoc, Nat.mul_comm 301994 111202, hdet1]
    rw [Nat.mul_comm 190537 176251, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · clear hu hv hdet1 hgap_lo hgap_hi huS hvS hSA1 hSA2 hA_eq_t hS_big
    omega
  · clear hu hv hdet1 hgap_lo hgap_hi hu_mul hv_mul hAS1 hAS2 hS_eq_t hA_big
    omega

/-- Super-Convergent `166.7M` Cycle Period Theorem (`m ≤ 16` Circuits):
    combining the `2^68` bootstrap with `64`-bit rational bounds on `(111202, 176251)`,
    `(190537, 301994)`, `(10590737, 16785921)`, and `(10781274, 17087915)`, every nontrivial
    Collatz cycle with `cs.length ≤ 16` circuits satisfies:
    * **`64,497,107 ≤ totalOddCircuits cs`**
    * **`102,225,496 ≤ totalStepsCircuits cs`**
    * **`166,722,603 ≤ totalCollatzPeriodCircuits cs`** (`> 166.7M`!). -/
theorem simons_de_weger_16_circuits_166m_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm16 : cs.length ≤ 16) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    64497107 ≤ totalOddCircuits cs ∧
    102225496 ≤ totalStepsCircuits cs ∧
    166722603 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin68⟩ :=
    valid_sandwich_at_2p68 cs n hne hm16 hn hv hcyc hnontriv
  have hlin68_16 : 2 ^ totalStepsCircuits cs * (2 ^ 68 - 16) ≤ 3 ^ totalOddCircuits cs * 2 ^ 68 := by
    have hm : 2 ^ 68 - 16 ≤ 2 ^ 68 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm) hlin68
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hgap1_lo : 176251 * A + 1 ≤ 111202 * S :=
    stern_brocot_pos_gap_18c 111202 176251 A S hA_pos conv_111202_176251_18c hratio
  have hgap1_hi : 190537 * S + 1 ≤ 301994 * A :=
    upper_conv_gap_pos 190537 301994 N13_lo A S (2 ^ 68) 16 hA_pos
      (by decide) c13_lo (by decide) hlin68_16 stage1_up
  let u := 111202 * S - 176251 * A
  let v := 301994 * A - 190537 * S
  have hv_pos : 1 ≤ v := by
    clear hlin68_16 hlin68 hratio hgap1_lo hA_pos
    dsimp [v]
    omega
  obtain ⟨hA_uv, hS_uv⟩ :=
    stage1_unimodular_ident A S u v rfl rfl (by clear hlin68_16 hlin68 hratio hgap1_hi; omega)
      (by clear hlin68_16 hlin68 hratio hgap1_lo; omega)
  have hA_uv' : A = 190537 * u + 111202 * v := by rw [hA_uv]
  have hS_uv' : S = 301994 * u + 176251 * v := by rw [hS_uv]
  have hu_55v : 55 * v + 1 ≤ u :=
    lower_conv_mult_step 190537 301994 111202 176251 N12_lo N13_hi 55 u v A S
      hA_uv' hS_uv' hv_pos hratio c12_lo c13_hi (by decide) stage1_u55
  have hgap2_hi : 10781274 * S + 1 ≤ 17087915 * A :=
    upper_conv_gap_pos 10781274 17087915 R15_lo A S (2 ^ 68) 16 hA_pos
      (by decide) c15_lo (by decide) hlin68_16 stage2_up
  have hA15_id : 17087915 * A - 10781274 * S = 56 * v - u := by
    have hp1 : 17087915 * 190537 = 10781274 * 301994 - 1 := by decide
    have hp2 : 17087915 * 111202 = 10781274 * 176251 + 56 := by decide
    have hL : 17087915 * A + u = 10781274 * S + 56 * v := by
      rw [hA_uv', hS_uv', Nat.mul_add 17087915, Nat.mul_add 10781274]
      rw [← Nat.mul_assoc 17087915, ← Nat.mul_assoc 17087915,
          ← Nat.mul_assoc 10781274, ← Nat.mul_assoc 10781274]
      have h10 : 17087915 * 190537 * u + u = 10781274 * 301994 * u := by
        have hx : 17087915 * 190537 + 1 = 10781274 * 301994 := by decide
        calc
          17087915 * 190537 * u + u = (17087915 * 190537 + 1) * u := by rw [Nat.add_mul, Nat.one_mul]
          _ = 10781274 * 301994 * u := by rw [hx]
      have h20 : 17087915 * 111202 * v = 10781274 * 176251 * v + 56 * v := by
        rw [hp2, Nat.add_mul]
      calc
        17087915 * 190537 * u + 17087915 * 111202 * v + u
            = (17087915 * 190537 * u + u) + 17087915 * 111202 * v := by rw [Nat.add_right_comm]
        _ = 10781274 * 301994 * u + (10781274 * 176251 * v + 56 * v) := by rw [h10, h20]
        _ = 10781274 * 301994 * u + 10781274 * 176251 * v + 56 * v := (Nat.add_assoc _ _ _).symm
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hu_55v hv_pos hA_uv' hS_uv' hp1 hp2
    omega
  have hu_56v : u + 1 ≤ 56 * v := by
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hu_55v hv_pos hA_uv' hS_uv'
    omega
  let u2 := u - 55 * v
  let v2 := 56 * v - u
  have hu2_pos : 1 ≤ u2 := by
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id hv_pos hA_uv' hS_uv' hu_56v
    dsimp [u2]
    omega
  have hv2_pos : 1 ≤ v2 := by
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id hv_pos hA_uv' hS_uv' hu_55v
    dsimp [v2]
    omega
  have hv_sum : v = u2 + v2 := by
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id hA_uv' hS_uv'
    dsimp [u2, v2]
    omega
  have hu_sum : u = 56 * u2 + 55 * v2 := by
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id hA_uv' hS_uv'
    dsimp [u2, v2]
    omega
  have hA_uv2 : A = 10781274 * u2 + 10590737 * v2 := by
    rw [hA_uv', hu_sum, hv_sum]
    have hc1 : 190537 * 56 + 111202 = 10781274 := by decide
    have hc2 : 190537 * 55 + 111202 = 10590737 := by decide
    rw [Nat.mul_add 190537, Nat.mul_add 111202,
        ← Nat.mul_assoc 190537 56, ← Nat.mul_assoc 190537 55]
    rw [← hc1, ← hc2]
    have hx : ∀ x1 x2 y1 y2 a b : Nat,
        (x1 * a + x2 * b) + (y1 * a + y2 * b) = (x1 + y1) * a + (x2 + y2) * b := by
      intro x1 x2 y1 y2 a b
      rw [Nat.add_mul, Nat.add_mul]
      omega
    exact hx (190537 * 56) (190537 * 55) 111202 111202 u2 v2
  have hS_uv2 : S = 17087915 * u2 + 16785921 * v2 := by
    rw [hS_uv', hu_sum, hv_sum]
    have hc1 : 301994 * 56 + 176251 = 17087915 := by decide
    have hc2 : 301994 * 55 + 176251 = 16785921 := by decide
    rw [Nat.mul_add 301994, Nat.mul_add 176251,
        ← Nat.mul_assoc 301994 56, ← Nat.mul_assoc 301994 55]
    rw [← hc1, ← hc2]
    have hx : ∀ x1 x2 y1 y2 a b : Nat,
        (x1 * a + x2 * b) + (y1 * a + y2 * b) = (x1 + y1) * a + (x2 + y2) * b := by
      intro x1 x2 y1 y2 a b
      rw [Nat.add_mul, Nat.add_mul]
      omega
    exact hx (301994 * 56) (301994 * 55) 176251 176251 u2 v2
  have hu2_4v2 : 4 * v2 + 1 ≤ u2 :=
    lower_conv_mult_step 10781274 17087915 10590737 16785921 R14_lo R15_hi 4 u2 v2 A S
      hA_uv2 hS_uv2 hv2_pos hratio c14_lo c15_hi (by decide) stage2_u4
  have hu2_ge5 : 5 ≤ u2 := by omega
  have hA_lo : 64497107 ≤ A := by
    have hm1 := Nat.mul_le_mul_left 10781274 hu2_ge5
    have hm2 := Nat.mul_le_mul_left 10590737 hv2_pos
    rw [Nat.mul_one] at hm2
    have hsum : 10781274 * 5 + 10590737 = 64497107 := by decide
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id
          hA_uv' hS_uv' hu_55v hu_56v hu_sum hv_sum hS_uv2
    omega
  have hS_lo : 102225496 ≤ S := by
    have hm1 := Nat.mul_le_mul_left 17087915 hu2_ge5
    have hm2 := Nat.mul_le_mul_left 16785921 hv2_pos
    rw [Nat.mul_one] at hm2
    have hsum : 17087915 * 5 + 16785921 = 102225496 := by decide
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id
          hA_uv' hS_uv' hu_55v hu_56v hu_sum hv_sum hA_uv2
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_18c cs
  have hP_lo : 166722603 ≤ totalCollatzPeriodCircuits cs := by
    have : 64497107 + 102225496 = 166722603 := rfl
    change totalCollatzPeriodCircuits cs = A + S at hp_eq
    clear hlin68_16 hlin68 hratio hgap1_lo hgap1_hi hgap2_hi hA15_id
          hA_uv' hS_uv' hu_55v hu_56v hu_sum hv_sum hA_uv2 hS_uv2 hu2_4v2
    omega
  exact ⟨hA_lo, hS_lo, hP_lo⟩

/-- Super-Astronomical `1`-Circuit Lower Bound (`p ≥ 166,722,603`, `n ≥ 2^64,497,107 - 1`):
    every nontrivial `1`-circuit cycle `(a, b)` at minimum element `n` satisfies
    **`64,497,107 ≤ a`**, **`102,225,496 ≤ a + b`**, **`166,722,603 ≤ 2 * a + b`**, and
    **`2 ^ 64497107 ≤ n + 1`**. -/
theorem steiner_one_circuit_166m_bound (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    64497107 ≤ a ∧ 102225496 ≤ a + b ∧ 166722603 ≤ 2 * a + b ∧ 2 ^ 64497107 ≤ n + 1 := by
  have hv : ValidCircuits [(a, b)] n := ⟨ha, hb, hodd, heven, trivial⟩
  have hsc : iterShortcut (totalStepsCircuits [(a, b)]) n = n := by
    simp only [totalStepsCircuits, Nat.add_zero]
    exact hcyc
  have hsdw := simons_de_weger_16_circuits_166m_bound [(a, b)] n
    (List.cons_ne_nil (a, b) []) (by simp) hn hv hsc hnontriv
  change 64497107 ≤ a + 0 ∧ 102225496 ≤ (a + b) + 0 ∧ 166722603 ≤ (2 * a + b) + 0 at hsdw
  have hmin : 2 ^ a ≤ n + 1 := by
    have hdiv := circuit_local_min_divisibility a n hodd
    have hpos := one_le_pow_pos 2 a (by omega)
    omega
  have ha64 : 64497107 ≤ a := by omega
  have hpow := pow_le_pow_exp_18c (by decide : 1 ≤ 2) ha64
  exact ⟨by omega, by omega, by omega, Nat.le_trans hpow hmin⟩

set_option exponentiation.threshold 2048 in
private theorem baker16_poly_lt_pow2 (k : Nat) (hk : 250 ≤ k) :
    17 * (2785 * k + 2784) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 17 * (2785 * (250 + d) + 2784) ^ 10 < 2 ^ (250 + d) := by
    intro d
    induction d with
    | zero => exact baker16_base_250
    | succ d ih =>
      let m := 250 + d
      have hm : 250 ≤ m := by omega
      have hlin : 250 * (2785 * (m + 1) + 2784) ≤ 251 * (2785 * m + 2784) := by omega
      have hpow : (250 * (2785 * (m + 1) + 2784)) ^ 10 ≤ (251 * (2785 * m + 2784)) ^ 10 :=
        pow_le_pow_left_18c hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (2785 * m + 2784) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          250 ^ 10 * (2785 * (m + 1) + 2784) ^ 10 < 250 ^ 10 * (2 * (2785 * m + 2784) ^ 10) := by
        calc
          250 ^ 10 * (2785 * (m + 1) + 2784) ^ 10
              ≤ 251 ^ 10 * (2785 * m + 2784) ^ 10 := hpow
          _ < (2 * 250 ^ 10) * (2785 * m + 2784) ^ 10 := Nat.mul_lt_mul_of_pos_right baker16_step_ratio hm_pos
          _ = 250 ^ 10 * (2 * (2785 * m + 2784) ^ 10) := by rw [Nat.mul_comm 2 (250 ^ 10), Nat.mul_assoc]
      have hstep : (2785 * (m + 1) + 2784) ^ 10 < 2 * (2785 * m + 2784) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 250 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        17 * (2785 * (m + 1) + 2784) ^ 10 < 17 * (2 * (2785 * m + 2784) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (17 * (2785 * m + 2784) ^ 10) := Nat.mul_left_comm 17 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 250)
  have hsplit : 250 + (k - 250) = k := by omega
  rw [hsplit] at h
  exact h

set_option exponentiation.threshold 4096 in
private theorem pow2_gt_baker16 (A : Nat) (hA : 64497107 ≤ A) :
    (17 * A ^ 10) ^ 2785 < 2 ^ A := by
  have hk : 250 ≤ A / 2785 := by omega
  have hdm : A ≤ 2785 * (A / 2785) + 2784 := by omega
  have hstep2 : 17 * A ^ 10 ≤ 17 * (2785 * (A / 2785) + 2784) ^ 10 :=
    Nat.mul_le_mul_left 17 (pow_le_pow_left_18c hdm)
  have hbase : 17 * A ^ 10 < 2 ^ (A / 2785) :=
    Nat.lt_of_le_of_lt hstep2 (baker16_poly_lt_pow2 (A / 2785) hk)
  have hlt2785 : (17 * A ^ 10) ^ 2785 < (2 ^ (A / 2785)) ^ 2785 :=
    pow_lt_pow_base_18c hbase (by decide)
  have hpow_le : (2 ^ (A / 2785)) ^ 2785 ≤ 2 ^ A := by
    rw [← Nat.pow_mul, Nat.mul_comm (A / 2785) 2785]
    exact pow_le_pow_exp_18c (by decide) (Nat.mul_div_le A 2785)
  exact Nat.lt_of_lt_of_le hlt2785 hpow_le

set_option exponentiation.threshold 4096 in
/-- Conditional `EffectiveBaker23` Closure for All `1 ≤ m ≤ 16`-Circuit Cycles:
    combining sharp `(27/17)` telescoping (`x_min_pow2_floor_of_odd_ge`) with the
    `64,497,107 ≤ A` super-convergent floor (`simons_de_weger_16_circuits_166m_bound`),
    `EffectiveBaker23` eliminates all nontrivial Collatz cycles with **`1 ≤ m ≤ 16`** circuits. -/
theorem baker_implies_no_nontrivial_le_sixteen_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 16 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm16 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm16' : cs'.length ≤ 16 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_16_circuits_166m_bound cs' x_min hne' hm16' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_18c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_18c cs' x_min hne' hv'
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
    have hxmin_bd : x_min + 1 ≤ 17 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          16 * totalOddCircuits cs' ^ 10 + 16 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm16'
        omega
      have ha10 : 16 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (totalOddCircuits cs'))
      omega
    have h2_le := (x_min_pow2_floor_of_odd_ge cs' x_min hne' hm_pos' hm16' hv').1
    have hx_pow := pow_le_pow_left_18c (e := 2785) hxmin_bd
    have hgt := pow2_gt_baker16 (totalOddCircuits cs') hA_ge
    omega

private theorem laurent16_step_ratio (b : Nat) (hb : 27 ≤ b) :
    2785 * (5 + 30 * (b + 1) ^ 2) < 2 * (2785 * (5 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent16_exp_lt_pow2 (b : Nat) (hb : 27 ≤ b) :
    2785 * (5 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 2785 * (5 + 30 * (27 + d) ^ 2) < 2 ^ (26 + d) := by
    intro d
    induction d with
    | zero => exact laurent16_base_27
    | succ d ih =>
      let m := 27 + d
      have hm : 27 ≤ m := by omega
      have hstep := laurent16_step_ratio m hm
      have h1 : 27 + (d + 1) = m + 1 := by omega
      have h2 : 26 + (d + 1) = (26 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (26 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 27)
  have h1 : 27 + (b - 27) = b := by omega
  have h2 : 26 + (b - 27) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent16_bound_contradiction (A : Nat) (hA : 64497107 ≤ A)
    (hbad : A < 2785 * (5 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 26 with hlt26 | hge26
  · have hlt2 := lt_two_pow_bitLen A
    have h225 : 2 ^ bitLen A ≤ 2 ^ 25 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 25 = 33554432 := rfl
    omega
  · rcases Nat.eq_or_lt_of_le hge26 with h26 | h27
    · rw [← h26] at hbad
      have hnum : 2785 * (5 + 30 * 26 ^ 2) = 56493725 := by decide
      omega
    · have hlt := laurent16_exp_lt_pow2 (bitLen A) h27
      have hle := two_pow_bitLen_sub_one_le A (by omega)
      omega

set_option exponentiation.threshold 4096 in
/-- Conditional `EffectiveLaurent23` Closure for All `1 ≤ m ≤ 16`-Circuit Cycles:
    boosting Phase 17's `1 ≤ m ≤ 5` ceiling via the `64,497,107 ≤ A` super-convergent floor
    (`simons_de_weger_16_circuits_166m_bound`), `EffectiveLaurent23` eliminates all nontrivial
    Collatz cycles decomposing into **`1 ≤ m ≤ 16`** canonical circuits. -/
theorem laurent_implies_no_nontrivial_le_sixteen_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 16 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm16 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm16' : cs'.length ≤ 16 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_16_circuits_166m_bound cs' x_min hne' hm16' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_18c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_18c cs' x_min hne' hv'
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
    have hxm_lt : x_min + 1 < 2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
      have hpow_pos : 1 ≤ 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        one_le_pow_pos 2 _ (by omega)
      have hm_le : cs'.length * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) ≤
          16 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm16'
      have h16 : 16 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 17 ≤
          32 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) := by omega
      have h32 : (32 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h25 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h25, ← Nat.pow_add]
      omega
    have h2_le := (x_min_pow2_floor_of_odd_ge cs' x_min hne' hm_pos' hm16' hv').1
    have hx_lt_pow : (x_min + 1) ^ 2785 < 2 ^ (2785 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2)) := by
      have h2785 := pow_lt_pow_base_18c hxm_lt (by decide : 1 ≤ 2785)
      rw [← Nat.pow_mul, Nat.mul_comm _ 2785] at h2785
      exact h2785
    have hexp_lt : totalOddCircuits cs' < 2785 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      two_pow_lt_cancel_18c (Nat.lt_of_le_of_lt h2_le hx_lt_pow)
    exact laurent16_bound_contradiction (totalOddCircuits cs') hA_ge hexp_lt

end CollatzLean
