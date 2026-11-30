import CollatzLean.StreamSieve33M
import CollatzLean.Convergent16M1000
import CollatzLean.CyclePopcountThreeSynthesis

namespace CollatzLean

/-!
# Phase 26B: Doubled Simons–de Weger `2^25` Escalation (`2,075 / 610 / 366 / 122` Circuits) & `c[15]` Convergent

Combines `StreamSieve33M.lean` (`collatz_verified_up_to_33554432`, i.e. `33,554,434 ≤ x_min + 1`)
with two-sided Stern–Brocot inequalities and `128`-bit binary-squaring CF propagation:

1. **`simons_de_weger_2075_circuits_bound` (`m ≤ 2,075`):** `p ≥ 40,328` (`A ≥ 15,601`, `S ≥ 24,727`).
2. **`simons_de_weger_610_circuits_122k_bound` (`m ≤ 610`):** `p ≥ 122,703` (`A ≥ 47,468`, `S ≥ 75,235`).
3. **`simons_de_weger_366_circuits_205k_bound` (`m ≤ 366`):** `p ≥ 205,078` (`A ≥ 79,335`, `S ≥ 125,743`).
4. **`simons_de_weger_122_circuits_492k_bound` (`m ≤ 122`):** `p ≥ 492,531` (`A ≥ 190,537`, `S ≥ 301,994`).
5. **`conv_10781274_17087915` (`c[15]` upper convergent):** proves `3 ^ 10,781,274 < 2 ^ 17,087,915`
   via `128`-bit propagation `c[13] + c[14] → c[15]` (`convergent_c14_c15_bracket`).
-/

set_option exponentiation.threshold 20000000

private theorem pow_le_pow_left_26b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_26b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_26b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_26b (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_26b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_26b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_26b hratio hp
    omega

private theorem mul_sub_ge_base_26b (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_26b (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_26b M (E * m) m (by omega)
    have hm_le := Nat.mul_le_mul_left (M ^ E) hbase
    have hL : M ^ E * (M * (M - (E * m + m))) = M ^ (E + 1) * (M - (E + 1) * m) := by
      rw [Nat.pow_succ, ← hadd, Nat.mul_assoc]
    have hMid : M ^ E * ((M - E * m) * (M - m)) = (M ^ E * (M - E * m)) * (M - m) :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hMid] at hm_le
    rw [hR] at hmul
    exact Nat.le_trans hm_le hmul

private theorem bernoulli_sq_26b (Q A : Nat) (hQ : 1 ≤ Q) (hA : A ≤ 2 * Q) :
    Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have hL := gen_bernoulli_sub_26b Q 1 (A / 2) (by omega)
  have hR := gen_bernoulli_sub_26b Q 1 (A - A / 2) (by omega)
  simp only [Nat.mul_one] at hL hR
  have hp := Nat.mul_le_mul hL hR
  have hLHS :
      (Q ^ (A / 2) * (Q - A / 2)) * (Q ^ (A - A / 2) * (Q - (A - A / 2))) =
        Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) := by
    rw [Nat.mul_mul_mul_comm (Q ^ (A / 2)) (Q - A / 2) (Q ^ (A - A / 2)) (Q - (A - A / 2))]
    rw [← Nat.pow_add]
    have hsum : A / 2 + (A - A / 2) = A := by omega
    rw [hsum]
  have hRHS :
      (Q * (Q - 1) ^ (A / 2)) * (Q * (Q - 1) ^ (A - A / 2)) =
        Q ^ 2 * (Q - 1) ^ A := by
    rw [Nat.mul_mul_mul_comm Q ((Q - 1) ^ (A / 2)) Q ((Q - 1) ^ (A - A / 2))]
    rw [← Nat.pow_two Q, ← Nat.pow_add]
    have hsum : A / 2 + (A - A / 2) = A := by omega
    rw [hsum]
  rw [hLHS, hRHS] at hp
  exact hp

private theorem sb_two_sided_d2_contra_26b
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hA : 1 ≤ A) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (hm_lt : p * m_step ≤ M)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hAQ : A ≤ 2 * Q)
    (hC1 : C_lo ≤ Q - A / 2)
    (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_26b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_26b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_26b (e := p) hlin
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
      _ = (3 ^ (p * A) * 2 ^ (p * S)) * ((4 * (Q - 1) ^ A) * (M - m_step) ^ p) :=
            Nat.mul_mul_mul_comm _ _ _ _
      _ = (2 ^ (p * S) * 3 ^ (p * A)) * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
            rw [Nat.mul_comm (3 ^ (p * A)), Nat.mul_assoc 4]
  have hR_c :
      (2 ^ (p * S) * Q ^ A) * (3 ^ (p * A) * M ^ p) =
        (2 ^ (p * S) * 3 ^ (p * A)) * (Q ^ A * M ^ p) :=
    Nat.mul_mul_mul_comm _ _ _ _
  rw [hL_c, hR_c] at hprod_4
  have hpos_p : 0 < 2 ^ (p * S) * 3 ^ (p * A) :=
    Nat.mul_pos (one_le_pow_pos 2 _ (by omega)) (one_le_pow_pos 3 _ (by omega))
  have hmain := Nat.le_of_mul_le_mul_left hprod_4 hpos_p
  have hbernM := gen_bernoulli_sub_26b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_26b Q A hQ hAQ
  have hC_sq : C_lo ^ 2 ≤ (Q - A / 2) * (Q - (A - A / 2)) := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hC1 hC2
  have hbernQ' : Q ^ A * C_lo ^ 2 ≤ Q ^ 2 * (Q - 1) ^ A := by
    have hl := Nat.mul_le_mul_left (Q ^ A) hC_sq
    exact Nat.le_trans hl hbernQ
  have hLHS :
      (4 * D_lo * C_lo ^ 2) * (M ^ p * Q ^ A) ≤
        M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
    have hp2 := Nat.mul_le_mul hbernM' hbernQ'
    have hm4 := Nat.mul_le_mul_left 4 hp2
    have hL_eq :
        4 * ((M ^ p * D_lo) * (Q ^ A * C_lo ^ 2)) =
          (4 * D_lo * C_lo ^ 2) * (M ^ p * Q ^ A) := by
      rw [Nat.mul_mul_mul_comm (M ^ p) D_lo (Q ^ A) (C_lo ^ 2),
          Nat.mul_comm (M ^ p * Q ^ A) (D_lo * C_lo ^ 2),
          ← Nat.mul_assoc, ← Nat.mul_assoc 4 D_lo (C_lo ^ 2), Nat.mul_assoc]
    have hR_eq :
        4 * ((M * (M - m_step) ^ p) * (Q ^ 2 * (Q - 1) ^ A)) =
          M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) := by
      rw [Nat.mul_mul_mul_comm M ((M - m_step) ^ p) (Q ^ 2) ((Q - 1) ^ A)]
      rw [Nat.mul_left_comm 4 (M * Q ^ 2), Nat.mul_comm ((M - m_step) ^ p), Nat.mul_assoc 4]
    rw [hL_eq, hR_eq] at hm4
    exact hm4
  have hRHS :
      M * Q ^ 2 * (4 * (Q - 1) ^ A * (M - m_step) ^ p) ≤
        M * Q ^ 2 * (M ^ p * Q ^ A) := by
    have hm := Nat.mul_le_mul_left (M * Q ^ 2) hmain
    rw [Nat.mul_comm (M ^ p) (Q ^ A)]
    exact hm
  have hfin_pow := Nat.le_trans hLHS hRHS
  have hpos_MQ : 0 < M ^ p * Q ^ A :=
    Nat.mul_pos (one_le_pow_pos M p hM) (one_le_pow_pos Q A hQ)
  have hfin := Nat.le_of_mul_le_mul_right hfin_pow hpos_MQ
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hnum hfin)

private theorem allEvenSteps_collatz_eq_26b (b x : Nat) (heven : AllEvenSteps b x) :
    iterCollatz b x = iterShortcut b x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    obtain ⟨hx0, hrest⟩ := heven
    have hs : collatzStep x = shortcutStep x := by
      unfold collatzStep shortcutStep
      split <;> omega
    have hadd1 : b + 1 = 1 + b := by omega
    rw [hadd1, iterCollatz_add, iterShortcut_add]
    change iterCollatz b (collatzStep x) = iterShortcut b (shortcutStep x)
    rw [hs]
    exact ih (shortcutStep x) hrest

private theorem allOddSteps_collatz_eq_26b (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨hx0, hrest⟩ := hodd
    have h1s : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2s : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have h2sc : iterCollatz 2 x = shortcutStep x := by
      simp only [iterCollatz, h1s, h2s]; unfold shortcutStep; split <;> omega
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2sc]
    exact iha (shortcutStep x) hrest

private theorem circuits_embed_it_26b (cs : List (Nat × Nat)) (n : Nat) (hv : ValidCircuits cs n) :
    iterCollatz (totalCollatzPeriodCircuits cs) n = iterShortcut (totalStepsCircuits cs) n := by
  induction cs generalizing n with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    obtain ⟨_, _, hodd, heven, hv_rest⟩ := hv
    have ha := allOddSteps_collatz_eq_26b a n hodd
    have hb := allEvenSteps_collatz_eq_26b b (iterShortcut a n) heven
    have h1 : iterCollatz (2 * a + b) n = iterShortcut (a + b) n := by
      rw [iterCollatz_add, ha, hb, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, h1, ih (iterShortcut (a + b) n) hv_rest, ← iterShortcut_add]

private theorem totalCollatzPeriod_pos_26b (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem totalCollatzPeriod_eq_odd_add_steps_26b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => simp [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits] at ih ⊢
    omega

private theorem valid_sandwich_at_33m_26b
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 2075) (hx_pos : 1 ≤ x_min)
    (hge : 33554433 ≤ x_min) (hge_min : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (33554434 - cs.length) ≤ 3 ^ totalOddCircuits cs * 33554434 := by
  have hx_m : cs.length ≤ x_min := Nat.le_trans hm (Nat.le_trans (by decide) hge)
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos hx_m hx_pos hge_min hv hcyc hnontriv
  have hA_pos : 1 ≤ totalOddCircuits cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      simp only [ValidCircuits] at hv
      simp only [totalOddCircuits]
      omega
  have hcross : (x_min + 1) * (33554434 - cs.length) ≤ 33554434 * (x_min + 1 - cs.length) := by
    have hL : (x_min + 1) * (33554434 - cs.length) + (x_min + 1) * cs.length =
        (x_min + 1) * 33554434 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ 33554434)]
    have hR : 33554434 * (x_min + 1 - cs.length) + 33554434 * cs.length =
        (x_min + 1) * 33554434 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ x_min + 1), Nat.mul_comm]
    have hm_le : 33554434 * cs.length ≤ (x_min + 1) * cs.length :=
      Nat.mul_le_mul_right cs.length (by omega)
    omega
  have h1 : (x_min + 1) * (2 ^ totalStepsCircuits cs * (33554434 - cs.length)) ≤
      (x_min + 1) * (3 ^ totalOddCircuits cs * 33554434) := by
    calc
      (x_min + 1) * (2 ^ totalStepsCircuits cs * (33554434 - cs.length))
          = 2 ^ totalStepsCircuits cs * ((x_min + 1) * (33554434 - cs.length)) := by
              rw [Nat.mul_left_comm]
      _ ≤ 2 ^ totalStepsCircuits cs * (33554434 * (x_min + 1 - cs.length)) :=
            Nat.mul_le_mul_left _ hcross
      _ = 33554434 * (2 ^ totalStepsCircuits cs * (x_min + 1 - cs.length)) := by
            rw [Nat.mul_left_comm]
      _ ≤ 33554434 * (3 ^ totalOddCircuits cs * (x_min + 1)) :=
            Nat.mul_le_mul_left 33554434 hlin_x
      _ = (x_min + 1) * (3 ^ totalOddCircuits cs * 33554434) := by
            rw [Nat.mul_comm 33554434 (3 ^ totalOddCircuits cs * (x_min + 1)),
                Nat.mul_comm (3 ^ totalOddCircuits cs) (x_min + 1), Nat.mul_assoc]
  exact ⟨hA_pos, hratio, Nat.le_of_mul_le_mul_left h1 (by omega)⟩

/-! ### Tier 1: `(665, 1054)` (`Q = 22,907`) ⇒ `m ≤ 2,075 ⇒ p ≥ 40,328` -/

private theorem conv_665_1054_26b : 2 ^ 1054 < 3 ^ 665 := by decide

private theorem conv_665_1054_ub_26b :
    3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

private theorem d1_665_2075_all_26b :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 33554434 <
        2 ^ (485 + 1054 * k) * (33554434 - 2075)))) = true := by
  decide

private theorem d2_665_2075_num_26b :
    33554434 * 22907 ^ 2 < 4 * 32174559 * 15106 ^ 2 := by
  decide

private theorem d1_665_cases_26b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 15601)
    (hdiv : 665 * S = 1054 * A + 1) :
    ∃ k, k < 23 ∧ A = 306 + 665 * k ∧ S = 485 + 1054 * k := by
  have h359 : 359 * 1054 = 665 * 569 + 1 := by decide
  have hmul : 665 * (359 * S) = 665 * (569 * A) + (A + 359) := by
    calc
      665 * (359 * S) = 359 * (665 * S) := Nat.mul_left_comm _ _ _
      _ = 359 * (1054 * A + 1) := by rw [hdiv]
      _ = (359 * 1054) * A + 359 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (665 * 569 + 1) * A + 359 := by rw [h359]
      _ = 665 * (569 * A) + (A + 359) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  have h569_lt : 569 * A < 359 * S := by
    apply Nat.lt_of_mul_lt_mul_left (a := 665)
    omega
  let q := 359 * S - 569 * A
  have hq_pos : 1 ≤ q := Nat.sub_pos_of_lt h569_lt
  have hA359 : A + 359 = 665 * q := by
    have hsub := Nat.mul_sub 665 (359 * S) (569 * A)
    omega
  let k := q - 1
  have hA_eq : A = 306 + 665 * k := by omega
  have hk_lt : k < 23 := by omega
  have hS_eq : S = 485 + 1054 * k := by
    have h306 : 1054 * 306 + 1 = 665 * 485 := by decide
    omega
  exact ⟨k, hk_lt, hA_eq, hS_eq⟩

/-- Global Simons–de Weger `2,075`-Circuit Bound (`p ≥ 40,328`):
    every nontrivial Collatz cycle decomposing into `m ≤ 2,075` canonical circuits obeys
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
    **`40,328 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_2075_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 2075) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 2075 := by omega
  have hp_pos := totalCollatzPeriod_pos_26b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_26b cs' x_min hv', hcyc']
  have hx33 : 33554433 ≤ x_min :=
    nontrivial_cycle_all_ge_33554433 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_33m_26b cs' x_min hne' hm' hx_pos hx33 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 33554434 - 2075 ≤ 33554434 - cs.length := Nat.sub_le_sub_left hm 33554434
  have hlin' : 2 ^ totalStepsCircuits cs * (33554434 - 2075) ≤ 3 ^ totalOddCircuits cs * 33554434 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_26b 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_665_1054_26b hratio
  have hA_ge : 15601 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 15601 with hlt | hge
    · exfalso
      have hD_cases : 665 * totalStepsCircuits cs - 1054 * totalOddCircuits cs = 1 ∨
          2 ≤ 665 * totalStepsCircuits cs - 1054 * totalOddCircuits cs := by
        clear hlin hlin' hratio
        omega
      rcases hD_cases with hD1 | hD2
      · have hdiv : 665 * totalStepsCircuits cs = 1054 * totalOddCircuits cs + 1 := by
          clear hlin hlin' hratio
          omega
        obtain ⟨k, hk23, hA_eq, hS_eq⟩ :=
          d1_665_cases_26b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv
        have hchk := List.all_eq_true.mp d1_665_2075_all_26b k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_26b 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
          33554434 2075 22907 32174559 15106
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          conv_665_1054_ub_26b (by clear hlin hlin' hratio; omega) hlin' d2_665_2075_num_26b
    · exact hge
  have hS_ge : 24727 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 1054 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_26b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 2 & 3: `(31867, 50508)` (`Q = 137,648`) ⇒ `m ≤ 610 ⇒ p ≥ 122,703`, `m ≤ 366 ⇒ p ≥ 205,078` -/

private theorem conv_31867_50508_26b : 2 ^ 50508 < 3 ^ 31867 := by decide

private theorem conv_31867_50508_ub_26b :
    3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

private theorem d1_31867_610_case0_26b :
    3 ^ 15601 * 33554434 < 2 ^ 24727 * (33554434 - 610) := by decide

private theorem d2_31867_610_num_26b :
    33554434 * 137648 ^ 2 < 4 * 14115564 * 113914 ^ 2 := by decide

private theorem d1_31867_366_case0_26b :
    3 ^ 15601 * 33554434 < 2 ^ 24727 * (33554434 - 366) := by decide

private theorem d1_31867_366_case1_26b :
    3 ^ 47468 * 33554434 < 2 ^ 75235 * (33554434 - 366) := by decide

private theorem d2_31867_366_num_26b :
    33554434 * 137648 ^ 2 < 4 * 21891112 * 97980 ^ 2 := by decide

private theorem d1_31867_cases_lt47468_26b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 47468)
    (hdiv : 31867 * S = 50508 * A + 1) :
    A = 15601 ∧ S = 24727 := by
  have h162 : 16266 * 50508 = 31867 * 25781 + 1 := by decide
  have hmul : 31867 * (16266 * S) = 31867 * (25781 * A) + (A + 16266) := by
    calc
      31867 * (16266 * S) = 16266 * (31867 * S) := Nat.mul_left_comm _ _ _
      _ = 16266 * (50508 * A + 1) := by rw [hdiv]
      _ = (16266 * 50508) * A + 16266 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (31867 * 25781 + 1) * A + 16266 := by rw [h162]
      _ = 31867 * (25781 * A) + (A + 16266) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt_q : 25781 * A < 16266 * S := by
    apply Nat.lt_of_mul_lt_mul_left (a := 31867)
    rw [hmul]
    calc
      31867 * (25781 * A) < 31867 * (25781 * A) + 1 := Nat.lt_succ_self _
      _ ≤ 31867 * (25781 * A) + (A + 16266) :=
        Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 16266) (Nat.le_add_left 16266 A)) _
  obtain ⟨q, hq_pos, hAq⟩ : ∃ q, 1 ≤ q ∧ A + 16266 = 31867 * q := by
    have hsub := Nat.mul_sub 31867 (16266 * S) (25781 * A)
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact ⟨16266 * S - 25781 * A, Nat.sub_pos_of_lt hlt_q, hsub.symm⟩
  have hlt2 : 31867 * q < 31867 * 2 := by
    rw [← hAq]
    calc
      A + 16266 < 47468 + 16266 := Nat.add_lt_add_right hA_lt 16266
      _ = 31867 * 2 := by decide
  have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt2
  have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt2) hq_pos
  have hA_eq : A = 15601 :=
    Nat.add_right_cancel ((hAq.trans (by rw [hq1])).trans (by decide : 31867 * 1 = 15601 + 16266))
  have h156 : 50508 * 15601 + 1 = 31867 * 24727 := by decide
  have hS_eq : S = 24727 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31867) (by rw [hdiv, hA_eq, h156])
  exact ⟨hA_eq, hS_eq⟩

private theorem d1_31867_cases_lt79335_26b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 79335)
    (hdiv : 31867 * S = 50508 * A + 1) :
    (A = 15601 ∧ S = 24727) ∨ (A = 47468 ∧ S = 75235) := by
  have h162 : 16266 * 50508 = 31867 * 25781 + 1 := by decide
  have hmul : 31867 * (16266 * S) = 31867 * (25781 * A) + (A + 16266) := by
    calc
      31867 * (16266 * S) = 16266 * (31867 * S) := Nat.mul_left_comm _ _ _
      _ = 16266 * (50508 * A + 1) := by rw [hdiv]
      _ = (16266 * 50508) * A + 16266 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (31867 * 25781 + 1) * A + 16266 := by rw [h162]
      _ = 31867 * (25781 * A) + (A + 16266) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt_q : 25781 * A < 16266 * S := by
    apply Nat.lt_of_mul_lt_mul_left (a := 31867)
    rw [hmul]
    calc
      31867 * (25781 * A) < 31867 * (25781 * A) + 1 := Nat.lt_succ_self _
      _ ≤ 31867 * (25781 * A) + (A + 16266) :=
        Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 16266) (Nat.le_add_left 16266 A)) _
  obtain ⟨q, hq_pos, hAq⟩ : ∃ q, 1 ≤ q ∧ A + 16266 = 31867 * q := by
    have hsub := Nat.mul_sub 31867 (16266 * S) (25781 * A)
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact ⟨16266 * S - 25781 * A, Nat.sub_pos_of_lt hlt_q, hsub.symm⟩
  have hlt3 : 31867 * q < 31867 * 3 := by
    rw [← hAq]
    calc
      A + 16266 < 79335 + 16266 := Nat.add_lt_add_right hA_lt 16266
      _ = 31867 * 3 := by decide
  have hq_lt3 : q < 3 := Nat.lt_of_mul_lt_mul_left hlt3
  have hq_le : q ≤ 2 := Nat.le_of_lt_succ hq_lt3
  have h156 : 50508 * 15601 + 1 = 31867 * 24727 := by decide
  have h474 : 50508 * 47468 + 1 = 31867 * 75235 := by decide
  rcases Nat.eq_or_lt_of_le hq_le with rfl | hq_lt2
  · right
    have hA_eq : A = 47468 :=
      Nat.add_right_cancel (hAq.trans (by decide : 31867 * 2 = 47468 + 16266))
    have hS_eq : S = 75235 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31867) (by rw [hdiv, hA_eq, h474])
    exact ⟨hA_eq, hS_eq⟩
  · left
    have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt2) hq_pos
    have hA_eq : A = 15601 :=
      Nat.add_right_cancel ((hAq.trans (by rw [hq1])).trans (by decide : 31867 * 1 = 15601 + 16266))
    have hS_eq : S = 24727 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31867) (by rw [hdiv, hA_eq, h156])
    exact ⟨hA_eq, hS_eq⟩

/-- Global Simons–de Weger `610`-Circuit Bound (`p ≥ 122,703`):
    every nontrivial Collatz cycle decomposing into `m ≤ 610` canonical circuits obeys
    **`47,468 ≤ totalOddCircuits cs`**, **`75,235 ≤ totalStepsCircuits cs`**, and
    **`122,703 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_610_circuits_122k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 610) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    47468 ≤ totalOddCircuits cs ∧
    75235 ≤ totalStepsCircuits cs ∧
    122703 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 610 := by omega
  have hp_pos := totalCollatzPeriod_pos_26b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_26b cs' x_min hv', hcyc']
  have hx33 : 33554433 ≤ x_min :=
    nontrivial_cycle_all_ge_33554433 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_33m_26b cs' x_min hne' (by omega) hx_pos hx33 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 33554434 - 610 ≤ 33554434 - cs.length := Nat.sub_le_sub_left hm 33554434
  have hlin' : 2 ^ totalStepsCircuits cs * (33554434 - 610) ≤ 3 ^ totalOddCircuits cs * 33554434 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_26b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_31867_50508_26b hratio
  have hA_ge : 47468 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 47468 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_31867_cases_lt47468_26b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_31867_610_case0_26b
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_26b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          33554434 610 137648 14115564 113914
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_26b hD2' hlin' d2_31867_610_num_26b
    · exact hge
  have hS_ge : 75235 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 47468 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_26b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-- Global Simons–de Weger `366`-Circuit Bound (`p ≥ 205,078`):
    every nontrivial Collatz cycle decomposing into `m ≤ 366` canonical circuits obeys
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    **`205,078 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_366_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 366) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 366 := by omega
  have hp_pos := totalCollatzPeriod_pos_26b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_26b cs' x_min hv', hcyc']
  have hx33 : 33554433 ≤ x_min :=
    nontrivial_cycle_all_ge_33554433 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_33m_26b cs' x_min hne' (by omega) hx_pos hx33 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 33554434 - 366 ≤ 33554434 - cs.length := Nat.sub_le_sub_left hm 33554434
  have hlin' : 2 ^ totalStepsCircuits cs * (33554434 - 366) ≤ 3 ^ totalOddCircuits cs * 33554434 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_26b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_31867_50508_26b hratio
  have hA_ge : 79335 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 79335 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · rcases d1_31867_cases_lt79335_26b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm with
            ⟨hA_eq, hS_eq⟩ | ⟨hA_eq, hS_eq⟩
        · have hstrict := d1_31867_366_case0_26b
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
        · have hstrict := d1_31867_366_case1_26b
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_26b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          33554434 366 137648 21891112 97980
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_26b hD2' hlin' d2_31867_366_num_26b
    · exact hge
  have hS_ge : 125743 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 79335 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_26b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 4: `(111202, 176251)` (`Q = 274,887`) ⇒ `m ≤ 122 ⇒ p ≥ 492,531` -/

private theorem conv_111202_176251_26b : 2 ^ 176251 < 3 ^ 111202 := by decide

private theorem conv_111202_176251_ub_26b :
    3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

private theorem d1_111202_122_case0_26b :
    3 ^ 79335 * 33554434 < 2 ^ 125743 * (33554434 - 122) := by decide

private theorem d2_111202_122_num_26b :
    33554434 * 274887 ^ 2 < 4 * 19987790 * 179618 ^ 2 := by decide

private theorem d1_111202_cases_26b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 190537)
    (hdiv : 111202 * S = 176251 * A + 1) :
    A = 79335 ∧ S = 125743 := by
  have h318 : 31867 * 176251 = 111202 * 50508 + 1 := by decide
  have hmul : 111202 * (31867 * S) = 111202 * (50508 * A) + (A + 31867) := by
    calc
      111202 * (31867 * S) = 31867 * (111202 * S) := Nat.mul_left_comm _ _ _
      _ = 31867 * (176251 * A + 1) := by rw [hdiv]
      _ = (31867 * 176251) * A + 31867 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (111202 * 50508 + 1) * A + 31867 := by rw [h318]
      _ = 111202 * (50508 * A) + (A + 31867) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt_q : 50508 * A < 31867 * S := by
    apply Nat.lt_of_mul_lt_mul_left (a := 111202)
    rw [hmul]
    calc
      111202 * (50508 * A) < 111202 * (50508 * A) + 1 := Nat.lt_succ_self _
      _ ≤ 111202 * (50508 * A) + (A + 31867) :=
        Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 31867) (Nat.le_add_left 31867 A)) _
  obtain ⟨q, hq_pos, hAq⟩ : ∃ q, 1 ≤ q ∧ A + 31867 = 111202 * q := by
    have hsub := Nat.mul_sub 111202 (31867 * S) (50508 * A)
    rw [hmul, Nat.add_sub_cancel_left] at hsub
    exact ⟨31867 * S - 50508 * A, Nat.sub_pos_of_lt hlt_q, hsub.symm⟩
  have hlt2 : 111202 * q < 111202 * 2 := by
    rw [← hAq]
    calc
      A + 31867 < 190537 + 31867 := Nat.add_lt_add_right hA_lt 31867
      _ = 111202 * 2 := by decide
  have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt2
  have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt2) hq_pos
  have hA_eq : A = 79335 :=
    Nat.add_right_cancel ((hAq.trans (by rw [hq1])).trans (by decide : 111202 * 1 = 79335 + 31867))
  have h793 : 176251 * 79335 + 1 = 111202 * 125743 := by decide
  have hS_eq : S = 125743 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 111202) (by rw [hdiv, hA_eq, h793])
  exact ⟨hA_eq, hS_eq⟩

/-- Global Simons–de Weger `122`-Circuit Bound (`p ≥ 492,531`):
    every nontrivial Collatz cycle decomposing into `m ≤ 122` canonical circuits obeys
    **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**, and
    **`492,531 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_122_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 122) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 122 := by omega
  have hp_pos := totalCollatzPeriod_pos_26b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_26b cs' x_min hv', hcyc']
  have hx33 : 33554433 ≤ x_min :=
    nontrivial_cycle_all_ge_33554433 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_33m_26b cs' x_min hne' (by omega) hx_pos hx33 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 33554434 - 122 ≤ 33554434 - cs.length := Nat.sub_le_sub_left hm 33554434
  have hlin' : 2 ^ totalStepsCircuits cs * (33554434 - 122) ≤ 3 ^ totalOddCircuits cs * 33554434 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_26b 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_111202_176251_26b hratio
  have hA_ge : 190537 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 190537 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_111202_cases_26b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_111202_122_case0_26b
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_26b 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
          33554434 122 274887 19987790 179618
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_111202_176251_ub_26b hD2' hlin' d2_111202_122_num_26b
    · exact hge
  have hS_ge : 301994 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 176251 * 190537 + 1 ≤ 111202 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 176251 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_26b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### `c[15] = (10,781,274, 17,087,915)` Upper Convergent (`3^10781274 < 2^17087915`) -/

private def ScaledBounds26b (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds26b (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds26b (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_26b {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds26b B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds26b B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds26b ScaledBounds26b at hP ⊢
  obtain ⟨h1, h2⟩ := hP
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul h1 h1
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hlo
    have hL : (B2 ^ p * B2 ^ p) * (P2lo * D) = ((B2 ^ p * B2 ^ p) * P2lo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM1 : (B2 ^ p * B2 ^ p) * (Plo * Plo) = (B2 ^ p * Plo) * (B2 ^ p * Plo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    rw [hL] at hm2
    rw [← hM1, hR1] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul h2 h2
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hhi
    have hL1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    have hM1 : (B2 ^ p * Phi) * (B2 ^ p * Phi) = (B2 ^ p * B2 ^ p) * (Phi * Phi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B2 ^ p * B2 ^ p) * (P2hi * D) = ((B2 ^ p * B2 ^ p) * P2hi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL1, hM1] at hm
    rw [hR1] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem scaled_pow_succ_26b {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds26b B2 B1 p q D Plo Phi)
    (h1 : PowBounds26b B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds26b B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds26b ScaledBounds26b at hP h1 ⊢
  obtain ⟨hP_lo, hP_hi⟩ := hP
  obtain ⟨h1_lo, h1_hi⟩ := h1
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul hP_lo h1_lo
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hlo
    have hL : (B2 ^ p * B2 ^ p1) * (Pnlo * D) = ((B2 ^ p * B2 ^ p1) * Pnlo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM : (B2 ^ p * B2 ^ p1) * (Plo * R1lo) = (B2 ^ p * Plo) * (B2 ^ p1 * R1lo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    rw [hL, hM] at hm2
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul hP_hi h1_hi
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hhi
    have hL : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    have hM : (B2 ^ p * Phi) * (B2 ^ p1 * R1hi) = (B2 ^ p * B2 ^ p1) * (Phi * R1hi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B2 ^ p * B2 ^ p1) * (Pnhi * D) = ((B2 ^ p * B2 ^ p1) * Pnhi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hM] at hm
    rw [hR] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem cf_propagate_from_pow_26b
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds26b B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds26b B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds26b B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds26b ScaledBounds26b at h0 ha ⊢
  obtain ⟨h0_lo, h0_hi⟩ := h0
  obtain ⟨ha_lo, ha_hi⟩ := ha
  refine ⟨?_, ?_⟩
  · have hprod := Nat.mul_le_mul h0_lo ha_hi
    have hL : (B1 ^ q0 * R0lo) * (B1 ^ qa * D) = B1 ^ q2 * (R0lo * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    have hR : (B2 ^ p0 * D) * (B2 ^ pa * Pahi) = (B2 ^ p2 * D) * Pahi := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left (B1 ^ q2) hr_lo
    rw [← Nat.mul_assoc] at hs1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hs1 hprod) hPahi
  · have hprod := Nat.mul_le_mul h0_hi ha_lo
    have hL : (B2 ^ p0 * D) * (B2 ^ pa * Palo) = (B2 ^ p2 * D) * Palo := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    have hR : (B1 ^ q0 * R0hi) * (B1 ^ qa * D) = B1 ^ q2 * (R0hi * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hR2 : B1 ^ q2 * (R2hi * Palo) = (B1 ^ q2 * R2hi) * Palo := (Nat.mul_assoc _ _ _).symm
    rw [hR2] at hs2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprod hs2) hPalo

private abbrev D128_26b : Nat := 340282366920938463463374607431768211456

private theorem c12_128_26b :
    PowBounds26b 3 2 111202 176251 D128_26b
      340281141834084014734791975606643112866 340281141834084014734791975606643112867 := by
  exact ⟨by decide, by decide⟩

private theorem c13_128_26b :
    PowBounds26b 2 3 301994 190537 D128_26b
      340282344970173444125912616851586510561 340282344970173444125912616851586510562 := by
  exact ⟨by decide, by decide⟩

private theorem p13_2_26b :
    PowBounds26b 2 3 603988 381074 D128_26b
      340282323019409840777440282380836182020 340282323019409840777440282380836182023 :=
  scaled_pow_double_26b (by decide) (by decide) (by decide) c13_128_26b (by decide) (by decide)

private theorem p13_3_26b :
    PowBounds26b 2 3 905982 571611 D128_26b
      340282301068647653417866262108788328282 340282301068647653417866262108788328287 :=
  scaled_pow_succ_26b (by decide) (by decide) (by decide) p13_2_26b c13_128_26b (by decide) (by decide)

private theorem p13_6_26b :
    PowBounds26b 2 3 1811964 1143222 D128_26b
      340282235216369587271620667465954213636 340282235216369587271620667465954213647 :=
  scaled_pow_double_26b (by decide) (by decide) (by decide) p13_3_26b (by decide) (by decide)

private theorem p13_12_26b :
    PowBounds26b 2 3 3623928 2286444 D128_26b
      340282103511851686667052806248358606687 340282103511851686667052806248358606710 :=
  scaled_pow_double_26b (by decide) (by decide) (by decide) p13_6_26b (by decide) (by decide)

private theorem p13_13_26b :
    PowBounds26b 2 3 3925922 2476981 D128_26b
      340282081561103659191438124169538388802 340282081561103659191438124169538388827 :=
  scaled_pow_succ_26b (by decide) (by decide) (by decide) p13_12_26b c13_128_26b (by decide) (by decide)

private theorem p13_26_26b :
    PowBounds26b 2 3 7851844 4953962 D128_26b
      340281796201508156873512208106044991309 340281796201508156873512208106044991360 :=
  scaled_pow_double_26b (by decide) (by decide) (by decide) p13_13_26b (by decide) (by decide)

private theorem p13_27_26b :
    PowBounds26b 2 3 8153838 5144499 D128_26b
      340281774250779953220095170704001345724 340281774250779953220095170704001345777 :=
  scaled_pow_succ_26b (by decide) (by decide) (by decide) p13_26_26b c13_128_26b (by decide) (by decide)

private theorem p13_54_26b :
    PowBounds26b 2 3 16307676 10288998 D128_26b
      340281181581653697218982118403749877978 340281181581653697218982118403749878085 :=
  scaled_pow_double_26b (by decide) (by decide) (by decide) p13_27_26b (by decide) (by decide)

private theorem p13_55_26b :
    PowBounds26b 2 3 16609670 10479535 D128_26b
      340281159630965141156251429630770200017 340281159630965141156251429630770200126 :=
  scaled_pow_succ_26b (by decide) (by decide) (by decide) p13_54_26b c13_128_26b (by decide) (by decide)

private theorem c14_128_26b :
    PowBounds26b 3 2 10590737 16785921 D128_26b
      340282349123994195150181743323958472381 340282349123994195150181743323958472492 :=
  cf_propagate_from_pow_26b (by decide) (by decide) (by decide) (by decide) (by decide)
    c12_128_26b p13_55_26b (by decide) (by decide)

private theorem c15_128_26b :
    PowBounds26b 2 3 17087915 10781274 D128_26b
      340282362767117495192114572229061868476 340282362767117495192114572229061868589 :=
  cf_propagate_from_pow_26b (by decide) (by decide) (by decide) (by decide) (by decide)
    c13_128_26b c14_128_26b (by decide) (by decide)

private theorem mul_bound_lt_26b {X Y lo D : Nat}
    (h1 : Y * D ≤ X * lo) (h2 : lo < D) (hX : 0 < X) : Y < X :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 hX))

/-- Strict Upper Continued-Fraction Convergent `c[15] = (10,781,274, 17,087,915)`:
    `3 ^ 10,781,274 < 2 ^ 17,087,915` proved via `128`-bit binary-squaring propagation `c[13] + c[14]`. -/
theorem conv_10781274_17087915 : 3 ^ 10781274 < 2 ^ 17087915 :=
  @mul_bound_lt_26b (2 ^ 17087915) (3 ^ 10781274)
    340282362767117495192114572229061868589 D128_26b
    c15_128_26b.2 (by decide) (one_le_pow_pos 2 17087915 (by decide))

/-- Exact Consecutive Convergent Bracket `(c[14], c[15])`:
    `2 ^ 16,785,921 < 3 ^ 10,590,737` and `3 ^ 10,781,274 < 2 ^ 17,087,915`. -/
theorem convergent_c14_c15_bracket :
    2 ^ 16785921 < 3 ^ 10590737 ∧ 3 ^ 10781274 < 2 ^ 17087915 :=
  ⟨conv_10590737_16785921, conv_10781274_17087915⟩

end CollatzLean
