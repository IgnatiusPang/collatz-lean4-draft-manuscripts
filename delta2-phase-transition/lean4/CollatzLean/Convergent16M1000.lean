import CollatzLean.StreamSieve16M
import CollatzLean.UnimodularConvergent518

namespace CollatzLean

/-!
# Phase 22C: Unimodular Convergent Escalation at `2^24` (`m ≤ 1,037 ⇒ 40k`, `m ≤ 305 ⇒ 122k`, `m ≤ 183 ⇒ 205k`, `m ≤ 61 ⇒ 492k`)

Combines `StreamSieve16M.lean` (`collatz_verified_up_to_16777216`, i.e., `16,777,218 ≤ x_min + 1`)
with two-sided Stern–Brocot inequalities and `128`-bit unimodular CF propagation:

1. **`simons_de_weger_1037_circuits_bound` (`m ≤ 1,037`):**
   Every nontrivial Collatz cycle decomposing into **`≤ 1,037`** circuits satisfies
   **`15,601 ≤ A`**, **`24,727 ≤ S`**, **`40,328 ≤ p`**.
2. **`simons_de_weger_305_circuits_122k_bound` (`m ≤ 305`):**
   Using stage-`9` (`(665, 1054)` → `(15601, 24727)`, `a_{10} = 2`) `128`-bit unimodular CF
   advance, every nontrivial cycle with **`≤ 305`** circuits satisfies
   **`47,468 ≤ A`**, **`75,235 ≤ S`**, **`122,703 ≤ p`**.
3. **`simons_de_weger_183_circuits_205k_bound` (`m ≤ 183`):**
   Every nontrivial cycle with **`≤ 183`** circuits satisfies
   **`79,335 ≤ A`**, **`125,743 ≤ S`**, **`205,078 ≤ p`**.
4. **`simons_de_weger_61_circuits_492k_bound` (`m ≤ 61`):**
   Every nontrivial cycle with **`≤ 61`** circuits satisfies
   **`190,537 ≤ A`**, **`301,994 ≤ S`**, **`492,531 ≤ p`**.
-/

private theorem pow_le_pow_left_22c {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_22c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_22c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_22c (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_22c (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_22c hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_22c hratio hp
    omega

private theorem mul_sub_ge_base_22c (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_22c (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_22c M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem bernoulli_sq_22c (Q A : Nat) (hQ : 1 ≤ Q) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have hb1 := gen_bernoulli_sub_22c Q 1 (A / 2) (by omega)
  have hb2 := gen_bernoulli_sub_22c Q 1 (A - A / 2) (by omega)
  rw [Nat.mul_one] at hb1 hb2
  have hprod := Nat.mul_le_mul hb1 hb2
  have hA : A / 2 + (A - A / 2) = A := by omega
  have hQ2 : Q * Q = Q ^ 2 := by rw [Nat.pow_two]
  have hL :
      (Q ^ (A / 2) * (Q - A / 2)) * (Q ^ (A - A / 2) * (Q - (A - A / 2))) =
        Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) := by
    calc
      (Q ^ (A / 2) * (Q - A / 2)) * (Q ^ (A - A / 2) * (Q - (A - A / 2)))
          = (Q ^ (A / 2) * Q ^ (A - A / 2)) * ((Q - A / 2) * (Q - (A - A / 2))) :=
              Nat.mul_mul_mul_comm _ _ _ _
      _ = Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) := by rw [← Nat.pow_add, hA]
      _ = Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) := (Nat.mul_assoc _ _ _).symm
  have hR :
      (Q * (Q - 1) ^ (A / 2)) * (Q * (Q - 1) ^ (A - A / 2)) =
        Q ^ 2 * (Q - 1) ^ A := by
    calc
      (Q * (Q - 1) ^ (A / 2)) * (Q * (Q - 1) ^ (A - A / 2))
          = (Q * Q) * ((Q - 1) ^ (A / 2) * (Q - 1) ^ (A - A / 2)) :=
              Nat.mul_mul_mul_comm _ _ _ _
      _ = Q ^ 2 * (Q - 1) ^ A := by rw [hQ2, ← Nat.pow_add, hA]
  rw [hL, hR] at hprod
  exact hprod

private theorem sb_two_sided_d2_contra_22c
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_22c (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_22c (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_22c (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_22c M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_22c Q A hQ hAQ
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
    Nat.mul_pos (one_le_pow_pos M p (by omega)) (one_le_pow_pos Q A hQ)
  have hfin := Nat.le_of_mul_le_mul_right hfin_pow hpos_MQ
  omega

private theorem allEvenSteps_collatz_eq_22c (b x : Nat) (heven : AllEvenSteps b x) :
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

private theorem allOddSteps_collatz_eq_22c (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem circuits_embed_it_22c (cs : List (Nat × Nat)) (n : Nat) (hv : ValidCircuits cs n) :
    iterCollatz (totalCollatzPeriodCircuits cs) n = iterShortcut (totalStepsCircuits cs) n := by
  induction cs generalizing n with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    obtain ⟨_, _, hodd, heven, hv_rest⟩ := hv
    have ha := allOddSteps_collatz_eq_22c a n hodd
    have hb := allEvenSteps_collatz_eq_22c b (iterShortcut a n) heven
    have h1 : iterCollatz (2 * a + b) n = iterShortcut (a + b) n := by
      rw [iterCollatz_add, ha, hb, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, h1, ih (iterShortcut (a + b) n) hv_rest, ← iterShortcut_add]

private theorem totalCollatzPeriod_pos_22c (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem linear_squeeze_lift_M_22c (A S M0 M1 m : Nat) (hM1 : 1 ≤ M1)
    (hM_le : M1 ≤ M0) (hm : m ≤ M1)
    (hlin : 2 ^ S * (M0 - m) ≤ 3 ^ A * M0) :
    2 ^ S * (M1 - m) ≤ 3 ^ A * M1 := by
  have hm0 : m ≤ M0 := Nat.le_trans hm hM_le
  have hcross : M0 * (M1 - m) ≤ M1 * (M0 - m) := by
    have hL : M0 * (M1 - m) + M0 * m = M0 * M1 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm]
    have hR : M1 * (M0 - m) + M1 * m = M0 * M1 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm0, Nat.mul_comm]
    have hm_le_mul : M1 * m ≤ M0 * m := Nat.mul_le_mul_right m hM_le
    omega
  have h1 : M0 * (2 ^ S * (M1 - m)) ≤ M0 * (3 ^ A * M1) := by
    calc
      M0 * (2 ^ S * (M1 - m)) = 2 ^ S * (M0 * (M1 - m)) := by rw [Nat.mul_left_comm]
      _ ≤ 2 ^ S * (M1 * (M0 - m)) := Nat.mul_le_mul_left _ hcross
      _ = M1 * (2 ^ S * (M0 - m)) := by rw [Nat.mul_left_comm]
      _ ≤ M1 * (3 ^ A * M0) := Nat.mul_le_mul_left _ hlin
      _ = M0 * (3 ^ A * M1) := by
          rw [Nat.mul_comm M1 (3 ^ A * M0), Nat.mul_comm (3 ^ A) M0, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

private theorem totalCollatzPeriod_eq_odd_add_steps_22c (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => simp [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits] at ih ⊢
    omega

/-- Valid-circuit squeeze at `M = 16,777,218`:
    for every nontrivial cycle decomposing into `cs` circuits at its minimum vertex `x_min`,
    `3^A < 2^S` and `2^S * (16,777,218 - cs.length) ≤ 3^A * 16,777,218` with `A ≥ 1`. -/
private theorem valid_sandwich_at_16m_22c (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm_le : cs.length ≤ 1037) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (16777218 - cs.length) ≤
      3 ^ totalOddCircuits cs * 16777218 := by
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_22c cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_22c cs x_min hne hv
  have hx_16m : 16777217 ≤ x_min :=
    nontrivial_cycle_all_ge_16777217 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  have hx_m : cs.length ≤ x_min := Nat.le_trans hm_le (Nat.le_trans (by decide) hx_16m)
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos hx_m hx_pos hge hv hcyc hnontriv
  have hA_pos : 1 ≤ totalOddCircuits cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      simp only [ValidCircuits] at hv
      simp only [totalOddCircuits]
      omega
  have hx1_16m : 16777218 ≤ x_min + 1 := by omega
  have hm_16m : cs.length ≤ 16777218 := Nat.le_trans hm_le (by decide)
  have hlin_16m :=
    linear_squeeze_lift_M_22c (totalOddCircuits cs) (totalStepsCircuits cs)
      (x_min + 1) 16777218 cs.length (by omega) hx1_16m hm_16m hlin_x
  exact ⟨hA_pos, hratio, hlin_16m⟩

/-! ### Stage 1: `(665, 1054)` (`Q = 22,907`) ⇒ `m ≤ 1,037 ⇒ p ≥ 40,328` -/

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_22c : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_ub_22c : 3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

set_option exponentiation.threshold 32768 in
private theorem d1_665_1037_all_22c :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 16777218 < 2 ^ (485 + 1054 * k) * (16777218 - 1037)))) = true := by
  decide

private theorem d2_665_1037_num_22c :
    16777218 * 22907 ^ 2 < 4 * 16087613 * 15107 ^ 2 := by
  decide

private theorem d1_665_cases_22c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 15601)
    (hdiv : 665 * S = 1054 * A + 1) :
    ∃ k, k < 23 ∧ A = 306 + 665 * k ∧ S = 485 + 1054 * k := by
  have hmul : 665 * (359 * S) = 665 * (569 * A) + (A + 359) := by
    have h359 : 359 * 1054 = 665 * 569 + 1 := by decide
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

private theorem simons_de_weger_1037_aux_22c (A S m : Nat) (hA1 : 1 ≤ A) (hm_le : m ≤ 1037)
    (hratio : 3 ^ A < 2 ^ S) (hlin : 2 ^ S * (16777218 - m) ≤ 3 ^ A * 16777218) :
    15601 ≤ A ∧ 24727 ≤ S := by
  have hm_sub : 16777218 - 1037 ≤ 16777218 - m := Nat.sub_le_sub_left hm_le 16777218
  have hlin' : 2 ^ S * (16777218 - 1037) ≤ 3 ^ A * 16777218 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_22c 665 1054 A S hA1 conv_665_1054_22c hratio
  have hA_ge : 15601 ≤ A := by
    rcases Nat.lt_or_ge A 15601 with hlt | hge
    · exfalso
      have hD_cases : 665 * S - 1054 * A = 1 ∨ 2 ≤ 665 * S - 1054 * A := by
        clear hlin hlin' hratio
        omega
      rcases hD_cases with hD1 | hD2
      · have hdiv : 665 * S = 1054 * A + 1 := by
          clear hlin hlin' hratio
          omega
        obtain ⟨k, hk23, hA_eq, hS_eq⟩ := d1_665_cases_22c A S hA1 hlt hdiv
        have hchk := List.all_eq_true.mp d1_665_1037_all_22c k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_22c 665 1054 A S 16777218 1037 22907 16087613 15107
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_665_1054_ub_22c (by clear hlin hlin' hratio; omega) hlin' d2_665_1037_num_22c
    · exact hge
  have hS_ge : 24727 ≤ S := by
    clear hlin hlin' hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * S := by
      have hm := Nat.mul_le_mul_left 1054 hA_ge
      omega
    omega
  exact ⟨hA_ge, hS_ge⟩

/-- Global Simons–de Weger `1,037`-Circuit Bound (`p ≥ 40,328`):
    every nontrivial Collatz cycle decomposing into `m ≤ 1,037` canonical circuits obeys
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
    **`40,328 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_1037_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 1037) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 1037 := by omega
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_16m_22c cs' x_min hne' hm' hx_pos hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  obtain ⟨hA, hS⟩ :=
    simons_de_weger_1037_aux_22c (totalOddCircuits cs) (totalStepsCircuits cs) cs.length
      hA_pos hm hratio hlin
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_22c cs
  exact ⟨hA, hS, by omega⟩

/-! ### Stage 2: Unimodular CF Advance `(665, 1054)` → `(15601, 24727)` (`a_{10} = 2`) ⇒ `m ≤ 305 ⇒ p ≥ 122,703` -/

private theorem cf_unimodular_advance_22c
    (pL qL pU qU a_next D R_L_lo R_U_lo R_U_hi M m_max A S : Nat)
    (hA_pos : 1 ≤ A)
    (_hpL : 1 ≤ pL) (_hpU : 1 ≤ pU)
    (_hqL : 1 ≤ qL) (_hqU : 1 ≤ qU)
    (hD_pos : 1 ≤ D) (hm_M : m_max ≤ M)
    (ha_pos : 1 ≤ a_next)
    (hconvL : 2 ^ qL < 3 ^ pL)
    (hunimod : qU * pL = pU * qL + 1)
    (h_ratio : 3 ^ A < 2 ^ S)
    (h_lin : 2 ^ S * (M - m_max) ≤ 3 ^ A * M)
    (hRL_lo : 2 ^ qL * R_L_lo ≤ 3 ^ pL * D)
    (hRU_lo : 3 ^ pU * R_U_lo ≤ 2 ^ qU * D)
    (hRU_hi : 2 ^ qU * D ≤ 3 ^ pU * R_U_hi)
    (h_ray : R_U_lo * m_max < (R_U_lo - D) * M)
    (h_mult : R_U_hi ^ a_next * D < D ^ a_next * R_L_lo) :
    (a_next + 1) * pU + pL ≤ A ∧ (a_next + 1) * qU + qL ≤ S := by
  have hD_lt_RU_lo : D < R_U_lo := by
    rcases Nat.lt_or_ge D R_U_lo with hlt | hge
    · exact hlt
    · exfalso
      have h0 : R_U_lo - D = 0 := by omega
      rw [h0, Nat.zero_mul] at h_ray
      omega
  have hconvU : 3 ^ pU < 2 ^ qU := by
    have hlt : 3 ^ pU * D < 3 ^ pU * R_U_lo :=
      Nat.mul_lt_mul_of_pos_left hD_lt_RU_lo (one_le_pow_pos 3 pU (by omega))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hlt hRU_lo)
  have hD_lt_RU_hi : D < R_U_hi := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ pU)
    have hlt : 3 ^ pU * D < 2 ^ qU * D := Nat.mul_lt_mul_of_pos_right hconvU hD_pos
    exact Nat.lt_of_lt_of_le hlt hRU_hi
  have hD_lt_RL_lo : D < R_L_lo := by
    apply Nat.lt_of_mul_lt_mul_left (a := D ^ a_next)
    have hpow : D ^ a_next < R_U_hi ^ a_next := pow_lt_pow_base_22c hD_lt_RU_hi ha_pos
    have hlt : D ^ a_next * D < R_U_hi ^ a_next * D := Nat.mul_lt_mul_of_pos_right hpow hD_pos
    exact Nat.lt_trans hlt h_mult
  have hy_pos_gap : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_22c pL qL A S hA_pos hconvL h_ratio
  have hqU_gt : pU * S < qU * A := by
    rcases Nat.lt_or_ge (pU * S) (qU * A) with hlt | hle
    · exact hlt
    · exfalso
      let u := pU * S - qU * A
      let y := pL * S - qL * A
      have hu_def : qU * A + u = pU * S := by dsimp [u]; omega
      have hy_def : qL * A + y = pL * S := by dsimp [y]; omega
      have hy1 : 1 ≤ y := by dsimp [y]; omega
      have hApU : A + pL * u = pU * y := by
        have h1 : pU * (qL * A + y) = (pU * qL) * A + pU * y := by rw [Nat.mul_add, Nat.mul_assoc]
        have h2 : pU * (pL * S) = pL * (qU * A + u) := by
          rw [Nat.mul_left_comm, hu_def]
        have h3 : pL * (qU * A) = (pU * qL) * A + A := by
          rw [← Nat.mul_assoc, Nat.mul_comm pL qU, hunimod, Nat.add_mul, Nat.one_mul]
        rw [hy_def] at h1
        rw [Nat.mul_add, h3] at h2
        omega
      have hSqU : S + qL * u = qU * y := by
        have h1 : qU * (qL * A + y) = qL * (qU * A) + qU * y := by
          rw [Nat.mul_add, Nat.mul_left_comm qU qL A]
        have h2 : qU * (pL * S) = pU * (qL * S) + S := by
          rw [← Nat.mul_assoc, hunimod, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        have h3 : pU * (qL * S) = qL * (qU * A) + qL * u := by
          rw [Nat.mul_left_comm, ← hu_def, Nat.mul_add]
        rw [hy_def] at h1
        rw [h3] at h2
        omega
      have hpowU := pow_le_pow_left_22c (e := y) hRU_lo
      have hpowL := pow_le_pow_left_22c (e := u) hRL_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowU hpowL
      have hcomb := Nat.mul_le_mul hpowU hpowL
      have hL_eq :
          (3 ^ (pU * y) * R_U_lo ^ y) * (2 ^ (qL * u) * R_L_lo ^ u) =
            (3 ^ (pL * u) * 2 ^ (qL * u)) * (3 ^ A * (R_U_lo ^ y * R_L_lo ^ u)) := by
        calc
          (3 ^ (pU * y) * R_U_lo ^ y) * (2 ^ (qL * u) * R_L_lo ^ u)
              = (3 ^ (A + pL * u) * 2 ^ (qL * u)) * (R_U_lo ^ y * R_L_lo ^ u) := by
                  rw [hApU]; exact Nat.mul_mul_mul_comm _ _ _ _
          _ = ((3 ^ A * 3 ^ (pL * u)) * 2 ^ (qL * u)) * (R_U_lo ^ y * R_L_lo ^ u) := by
                  rw [Nat.pow_add]
          _ = (3 ^ (pL * u) * 2 ^ (qL * u)) * (3 ^ A * (R_U_lo ^ y * R_L_lo ^ u)) := by
                  rw [Nat.mul_comm (3 ^ A) (3 ^ (pL * u)), Nat.mul_assoc (3 ^ (pL * u)),
                      Nat.mul_comm (3 ^ A) (2 ^ (qL * u)),
                      ← Nat.mul_assoc (3 ^ (pL * u)) (2 ^ (qL * u)) (3 ^ A), Nat.mul_assoc]
      have hR_eq :
          (2 ^ (qU * y) * D ^ y) * (3 ^ (pL * u) * D ^ u) =
            (3 ^ (pL * u) * 2 ^ (qL * u)) * (2 ^ S * D ^ (y + u)) := by
        calc
          (2 ^ (qU * y) * D ^ y) * (3 ^ (pL * u) * D ^ u)
              = (2 ^ (S + qL * u) * 3 ^ (pL * u)) * (D ^ y * D ^ u) := by
                  exact (Nat.mul_mul_mul_comm (2 ^ (qU * y)) (D ^ y) (3 ^ (pL * u)) (D ^ u)).trans
                    (by rw [hSqU])
          _ = ((2 ^ S * 2 ^ (qL * u)) * 3 ^ (pL * u)) * D ^ (y + u) := by
                  rw [Nat.pow_add, Nat.pow_add]
          _ = (3 ^ (pL * u) * 2 ^ (qL * u)) * (2 ^ S * D ^ (y + u)) := by
                  rw [Nat.mul_assoc (2 ^ S),
                      Nat.mul_comm (2 ^ S) (2 ^ (qL * u) * 3 ^ (pL * u)),
                      Nat.mul_comm (2 ^ (qL * u)) (3 ^ (pL * u)), Nat.mul_assoc]
      rw [hL_eq, hR_eq] at hcomb
      have hpos32 : 0 < 3 ^ (pL * u) * 2 ^ (qL * u) :=
        Nat.mul_pos (one_le_pow_pos 3 _ (by omega)) (one_le_pow_pos 2 _ (by omega))
      have hstep1 := Nat.le_of_mul_le_mul_left hcomb hpos32
      have hstep2 : 3 ^ A * (R_U_lo ^ y * R_L_lo ^ u * (M - m_max)) ≤ 3 ^ A * (D ^ (y + u) * M) := by
        calc
          3 ^ A * (R_U_lo ^ y * R_L_lo ^ u * (M - m_max))
              = (3 ^ A * (R_U_lo ^ y * R_L_lo ^ u)) * (M - m_max) := (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 ^ S * D ^ (y + u)) * (M - m_max) := Nat.mul_le_mul_right _ hstep1
          _ = D ^ (y + u) * (2 ^ S * (M - m_max)) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ D ^ (y + u) * (3 ^ A * M) := Nat.mul_le_mul_left _ h_lin
          _ = 3 ^ A * (D ^ (y + u) * M) := Nat.mul_left_comm (D ^ (y + u)) (3 ^ A) M
      have hstep3 := Nat.le_of_mul_le_mul_left hstep2 (one_le_pow_pos 3 A (by omega))
      have hD_pow_le : R_U_lo * D ^ (y - 1 + u) ≤ R_U_lo ^ y * R_L_lo ^ u := by
        have hDu : D ^ u ≤ R_L_lo ^ u := pow_le_pow_left_22c (by omega)
        have hDy : D ^ (y - 1) ≤ R_U_lo ^ (y - 1) := pow_le_pow_left_22c (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left R_U_lo hDy) hDu
        have hy1_eq : R_U_lo * R_U_lo ^ (y - 1) = R_U_lo ^ y := by
          calc
            R_U_lo * R_U_lo ^ (y - 1) = R_U_lo ^ (y - 1) * R_U_lo := Nat.mul_comm _ _
            _ = R_U_lo ^ ((y - 1) + 1) := (Nat.pow_succ R_U_lo (y - 1)).symm
            _ = R_U_lo ^ y := by rw [Nat.sub_add_cancel hy1]
        rw [hy1_eq, Nat.mul_assoc, ← Nat.pow_add] at hmul
        exact hmul
      have hstep4 : D ^ (y - 1 + u) * (R_U_lo * (M - m_max)) ≤ D ^ (y - 1 + u) * (D * M) := by
        have hL : D ^ (y - 1 + u) * (R_U_lo * (M - m_max)) = (R_U_lo * D ^ (y - 1 + u)) * (M - m_max) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (D ^ (y - 1 + u)) R_U_lo]
        have hR : D ^ (y - 1 + u) * (D * M) = D ^ (y + u) * M := by
          have hex : (y - 1 + u).succ = y + u := by omega
          rw [← Nat.mul_assoc, ← Nat.pow_succ, hex]
        rw [hL, hR]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hD_pow_le) hstep3
      have hstep5 := Nat.le_of_mul_le_mul_left hstep4 (one_le_pow_pos D (y - 1 + u) hD_pos)
      have hMm : R_U_lo * M = R_U_lo * (M - m_max) + R_U_lo * m_max := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hm_M]
      have hRsub : (R_U_lo - D) * M = R_U_lo * M - D * M := Nat.sub_mul R_U_lo D M
      omega
  let x := qU * A - pU * S
  let y := pL * S - qL * A
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  have hy1 : 1 ≤ y := by dsimp [y]; omega
  have hA_repr : pU * y + pL * x = A := by
    have hx_def : pU * S + x = qU * A := by dsimp [x]; omega
    have hy_def : qL * A + y = pL * S := by dsimp [y]; omega
    have h1 : pU * (qL * A + y) = (pU * qL) * A + pU * y := by rw [Nat.mul_add, Nat.mul_assoc]
    have h2 : pU * (pL * S) = pL * (pU * S) := Nat.mul_left_comm pU pL S
    have h3 : pL * (pU * S + x) = pL * (qU * A) := by rw [hx_def]
    have h4 : pL * (qU * A) = (pU * qL) * A + A := by
      rw [← Nat.mul_assoc, Nat.mul_comm pL qU, hunimod, Nat.add_mul, Nat.one_mul]
    rw [hy_def, h2] at h1
    rw [Nat.mul_add, h4] at h3
    omega
  have hS_repr : qU * y + qL * x = S := by
    have hx_def : pU * S + x = qU * A := by dsimp [x]; omega
    have hy_def : qL * A + y = pL * S := by dsimp [y]; omega
    have h1 : qU * (qL * A + y) = qL * (qU * A) + qU * y := by
      rw [Nat.mul_add, Nat.mul_left_comm qU qL A]
    have h2 : qU * (pL * S) = pU * (qL * S) + S := by
      rw [← Nat.mul_assoc, hunimod, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h3 : qL * (pU * S) + qL * x = qL * (qU * A) := by
      rw [← Nat.mul_add, hx_def]
    rw [hy_def, h2] at h1
    rw [Nat.mul_left_comm qL pU S] at h3
    omega
  have hy_lb : a_next * x + 1 ≤ y := by
    rcases Nat.lt_or_ge (a_next * x) y with hlt | hy_le
    · exact hlt
    · exfalso
      have h3A_eq : 3 ^ A = 3 ^ (pU * y) * 3 ^ (pL * x) := by rw [← hA_repr, Nat.pow_add]
      have h2S_eq : 2 ^ S = 2 ^ (qU * y) * 2 ^ (qL * x) := by rw [← hS_repr, Nat.pow_add]
      have hpowU := pow_le_pow_left_22c (e := y) hRU_hi
      have hpowL := pow_le_pow_left_22c (e := x) hRL_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowU hpowL
      have hStrict :
          (3 ^ (pU * y) * 3 ^ (pL * x)) * (D ^ y * R_L_lo ^ x) <
            (2 ^ (qU * y) * 2 ^ (qL * x)) * (D ^ y * R_L_lo ^ x) :=
        Nat.mul_lt_mul_of_pos_right
          (by rw [← h3A_eq, ← h2S_eq]; exact h_ratio)
          (Nat.mul_pos (one_le_pow_pos D y hD_pos) (one_le_pow_pos R_L_lo x (by omega)))
      have hLHS_le :
          (2 ^ (qU * y) * 2 ^ (qL * x)) * (D ^ y * R_L_lo ^ x) ≤
            (3 ^ (pU * y) * 3 ^ (pL * x)) * (R_U_hi ^ y * D ^ x) := by
        have hm := Nat.mul_le_mul hpowU hpowL
        have hL :
            (2 ^ (qU * y) * D ^ y) * (2 ^ (qL * x) * R_L_lo ^ x) =
              (2 ^ (qU * y) * 2 ^ (qL * x)) * (D ^ y * R_L_lo ^ x) :=
          Nat.mul_mul_mul_comm _ _ _ _
        have hR :
            (3 ^ (pU * y) * R_U_hi ^ y) * (3 ^ (pL * x) * D ^ x) =
              (3 ^ (pU * y) * 3 ^ (pL * x)) * (R_U_hi ^ y * D ^ x) :=
          Nat.mul_mul_mul_comm _ _ _ _
        rw [hL, hR] at hm
        exact hm
      have hcmp1 := Nat.lt_of_lt_of_le hStrict hLHS_le
      have hDR : D ^ y * R_L_lo ^ x < R_U_hi ^ y * D ^ x :=
        Nat.lt_of_mul_lt_mul_left hcmp1
      have hmult_x : (R_U_hi ^ a_next) ^ x * D ^ x < (D ^ a_next) ^ x * R_L_lo ^ x := by
        have hp := pow_lt_pow_base_22c h_mult hx1
        rw [Nat.mul_pow, Nat.mul_pow] at hp
        exact hp
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hmult_x
      have hgap_pow : D ^ (a_next * x - y) ≤ R_U_hi ^ (a_next * x - y) :=
        pow_le_pow_left_22c (by omega)
      have hDR' : (D ^ y * R_L_lo ^ x) * D ^ (a_next * x - y) < (R_U_hi ^ y * D ^ x) * D ^ (a_next * x - y) :=
        Nat.mul_lt_mul_of_pos_right hDR (one_le_pow_pos D _ hD_pos)
      have hL2 : (D ^ y * R_L_lo ^ x) * D ^ (a_next * x - y) = D ^ (a_next * x) * R_L_lo ^ x := by
        have hex : y + (a_next * x - y) = a_next * x := by omega
        rw [Nat.mul_right_comm (D ^ y), ← Nat.pow_add, hex]
      have hR2 : (R_U_hi ^ y * D ^ x) * D ^ (a_next * x - y) ≤ R_U_hi ^ (a_next * x) * D ^ x := by
        have hex : y + (a_next * x - y) = a_next * x := by omega
        calc
          (R_U_hi ^ y * D ^ x) * D ^ (a_next * x - y)
              = (R_U_hi ^ y * D ^ (a_next * x - y)) * D ^ x := Nat.mul_right_comm _ _ _
          _ ≤ (R_U_hi ^ y * R_U_hi ^ (a_next * x - y)) * D ^ x :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgap_pow)
          _ = R_U_hi ^ (a_next * x) * D ^ x := by rw [← Nat.pow_add, hex]
      rw [hL2] at hDR'
      have hfinal := Nat.lt_of_lt_of_le hDR' hR2
      exact Nat.lt_irrefl _ (Nat.lt_trans hfinal hmult_x)
  have hy_min : a_next + 1 ≤ y := by
    have h1 : a_next * 1 ≤ a_next * x := Nat.mul_le_mul_left a_next hx1
    omega
  have hA_le : (a_next + 1) * pU + pL ≤ pU * y + pL * x := by
    have h1 : (a_next + 1) * pU ≤ y * pU := Nat.mul_le_mul_right pU hy_min
    have h2 : pL * 1 ≤ pL * x := Nat.mul_le_mul_left pL hx1
    rw [Nat.mul_comm y pU] at h1
    omega
  have hS_le : (a_next + 1) * qU + qL ≤ qU * y + qL * x := by
    have h1 : (a_next + 1) * qU ≤ y * qU := Nat.mul_le_mul_right qU hy_min
    have h2 : qL * 1 ≤ qL * x := Nat.mul_le_mul_left qL hx1
    rw [Nat.mul_comm y qU] at h1
    omega
  exact ⟨by rw [← hA_repr]; exact hA_le, by rw [← hS_repr]; exact hS_le⟩

private def D128_22c : Nat := 340282366920938463463374607431768211456
private def R8_128_lo_22c : Nat := 340297221969255000316411954832559278831
private def R9_128_lo_22c : Nat := 340288558274858727512680695631221613884
private def R9_128_hi_22c : Nat := 340288558274858727512680695631221613885

set_option exponentiation.threshold 32768 in
private theorem stage8_lo_22c : 2 ^ 1054 * R8_128_lo_22c ≤ 3 ^ 665 * D128_22c := by decide

set_option exponentiation.threshold 32768 in
private theorem stage9_lo_22c : 3 ^ 15601 * R9_128_lo_22c ≤ 2 ^ 24727 * D128_22c := by decide

set_option exponentiation.threshold 32768 in
private theorem stage9_hi_22c : 2 ^ 24727 * D128_22c ≤ 3 ^ 15601 * R9_128_hi_22c := by decide

private theorem stage9_ray_22c : R9_128_lo_22c * 305 < (R9_128_lo_22c - D128_22c) * 16777218 := by
  decide

private theorem stage9_mult_22c :
    R9_128_hi_22c ^ 2 * D128_22c < D128_22c ^ 2 * R8_128_lo_22c := by
  decide

/-- Global Simons–de Weger `305`-Circuit Bound (`p ≥ 122,703`):
    combining `simons_de_weger_1037_circuits_bound` with stage-`9` (`(665, 1054)` → `(15601, 24727)`,
    `a₁₀ = 2`) unimodular CF propagation at `2^24`, every nontrivial cycle with `m ≤ 305` circuits obeys
    **`47,468 ≤ totalOddCircuits cs`**, **`75,235 ≤ totalStepsCircuits cs`**, and
    **`122,703 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_305_circuits_122k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 305) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    47468 ≤ totalOddCircuits cs ∧
    75235 ≤ totalStepsCircuits cs ∧
    122703 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 305 := by omega
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_16m_22c cs' x_min hne' (by omega) hx_pos hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 16777218 - 305 ≤ 16777218 - cs.length := Nat.sub_le_sub_left hm 16777218
  have hlin' : 2 ^ totalStepsCircuits cs * (16777218 - 305) ≤ 3 ^ totalOddCircuits cs * 16777218 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hadv :=
    cf_unimodular_advance_22c 665 1054 15601 24727 2
      D128_22c R8_128_lo_22c R9_128_lo_22c R9_128_hi_22c 16777218 305
      (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      conv_665_1054_22c (by decide) hratio hlin'
      stage8_lo_22c stage9_lo_22c stage9_hi_22c stage9_ray_22c stage9_mult_22c
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_22c cs
  have hA_lo : 47468 ≤ totalOddCircuits cs := by omega
  have hS_lo : 75235 ≤ totalStepsCircuits cs := by omega
  exact ⟨hA_lo, hS_lo, by omega⟩

/-! ### Stage 3: `(31867, 50508)` (`Q = 137,648`) ⇒ `m ≤ 183 ⇒ p ≥ 205,078` -/

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_22c : 2 ^ 50508 < 3 ^ 31867 := by decide

set_option exponentiation.threshold 65536 in
private theorem conv_31867_50508_ub_22c : 3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

set_option exponentiation.threshold 131072 in
private theorem d1_31867_183_case0_22c :
    3 ^ 15601 * 16777218 < 2 ^ 24727 * (16777218 - 183) := by decide

set_option exponentiation.threshold 131072 in
private theorem d1_31867_183_case1_22c :
    3 ^ 47468 * 16777218 < 2 ^ 75235 * (16777218 - 183) := by decide

private theorem d2_31867_183_num_22c :
    16777218 * 137648 ^ 2 < 4 * 10945557 * 97981 ^ 2 := by
  decide

private theorem d1_31867_cases_22c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 79335)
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

/-- Global Simons–de Weger `183`-Circuit Bound (`p ≥ 205,078`):
    every nontrivial Collatz cycle decomposing into `m ≤ 183` canonical circuits obeys
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    **`205,078 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_183_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 183) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 183 := by omega
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_16m_22c cs' x_min hne' (by omega) hx_pos hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 16777218 - 183 ≤ 16777218 - cs.length := Nat.sub_le_sub_left hm 16777218
  have hlin' : 2 ^ totalStepsCircuits cs * (16777218 - 183) ≤ 3 ^ totalOddCircuits cs * 16777218 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_22c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_31867_50508_22c hratio
  have hA_ge : 79335 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 79335 with hlt | hge
    · exfalso
      have hD_cases :
          31867 * totalStepsCircuits cs - 50508 * totalOddCircuits cs = 1 ∨
          2 ≤ 31867 * totalStepsCircuits cs - 50508 * totalOddCircuits cs := by
        clear hlin hlin' hratio
        omega
      rcases hD_cases with hD1 | hD2
      · have hdiv : 31867 * totalStepsCircuits cs = 50508 * totalOddCircuits cs + 1 := by
          clear hlin hlin' hratio
          omega
        rcases d1_31867_cases_22c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv with
            ⟨hA_eq, hS_eq⟩ | ⟨hA_eq, hS_eq⟩
        · have hstrict := d1_31867_183_case0_22c
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
        · have hstrict := d1_31867_183_case1_22c
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_22c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          16777218 183 137648 10945557 97981
          (by decide) (by decide) (by decide) (by decide) (by omega)
          (by decide) (by omega) (by omega)
          conv_31867_50508_ub_22c (by clear hlin hlin' hratio; omega) hlin' d2_31867_183_num_22c
    · exact hge
  have hS_ge : 125743 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 79335 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_22c cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Stage 4: `(111202, 176251)` (`Q = 274,887`) ⇒ `m ≤ 61 ⇒ p ≥ 492,531` -/

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251_22c : 2 ^ 176251 < 3 ^ 111202 := by decide

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251_ub_22c :
    3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

set_option exponentiation.threshold 262144 in
private theorem d1_111202_61_case0_22c :
    3 ^ 79335 * 16777218 < 2 ^ 125743 * (16777218 - 61) := by decide

private theorem d2_111202_61_num_22c :
    16777218 * 274887 ^ 2 < 4 * 9993896 * 179619 ^ 2 := by
  decide

private theorem d1_111202_cases_22c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 190537)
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

/-- Global Simons–de Weger `61`-Circuit Bound (`p ≥ 492,531`):
    every nontrivial Collatz cycle decomposing into `m ≤ 61` canonical circuits obeys
    **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**, and
    **`492,531 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_61_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 61) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 61 := by omega
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_16m_22c cs' x_min hne' (by omega) hx_pos hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 16777218 - 61 ≤ 16777218 - cs.length := Nat.sub_le_sub_left hm 16777218
  have hlin' : 2 ^ totalStepsCircuits cs * (16777218 - 61) ≤ 3 ^ totalOddCircuits cs * 16777218 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_22c 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
    hA_pos conv_111202_176251_22c hratio
  have hA_ge : 190537 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 190537 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_111202_cases_22c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_111202_61_case0_22c
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_22c 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
          16777218 61 274887 9993896 179619
          (by decide) (by decide) (by decide) (by decide)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by decide)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_111202_176251_ub_22c hD2' hlin' d2_111202_61_num_22c
    · exact hge
  have hS_ge : 301994 ≤ totalStepsCircuits cs := by
    have hmul : 176251 * 190537 + 1 ≤ 111202 * totalStepsCircuits cs :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 176251 hA_ge) 1) hgap
    have hlt_S : 111202 * 301993 < 111202 * totalStepsCircuits cs :=
      Nat.lt_of_lt_of_le (by decide : 111202 * 301993 < 176251 * 190537 + 1) hmul
    exact Nat.lt_of_mul_lt_mul_left hlt_S
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_22c cs
  exact ⟨hA_ge, hS_ge, by clear hlin hlin' hratio hgap; omega⟩

end CollatzLean

