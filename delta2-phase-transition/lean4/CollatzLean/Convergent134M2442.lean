import CollatzLean.StreamSieve134MB
import CollatzLean.Convergent67M4150
import CollatzLean.HigherConvergentC46C51

namespace CollatzLean

/-!
# Phase 33C: Doubled Simons–de Weger `2^27` Tiers (`8,300 / 2,442 / 1,466 / 491`) & `320`-Bit `c[52]..c[57]` Cascade

Doubles Phase 30B (`Convergent67M4150.lean`) using `StreamSieve134MB.nontrivial_cycle_all_ge_134217729`
(`134,217,730 ≤ x_min + 1`) and extends the `320`-bit binary-squaring continued-fraction cascade of
`log₂(3)` through **`c[57]`** (`1.3969 × 10²⁹`-scale):

1. **Doubled `2^27` Simons–de Weger Tiers:**
   * `simons_de_weger_8300_circuits_bound` (`m ≤ 8,300`): `p ≥ 40,328` (`A ≥ 15,601`, `S ≥ 24,727`)
   * `simons_de_weger_2442_circuits_122k_bound` (`m ≤ 2,442`): `p ≥ 122,703` (`A ≥ 47,468`, `S ≥ 75,235`)
   * `simons_de_weger_1466_circuits_205k_bound` (`m ≤ 1,466`): `p ≥ 205,078` (`A ≥ 79,335`, `S ≥ 125,743`)
   * `simons_de_weger_491_circuits_492k_bound` (`m ≤ 491`): `p ≥ 492,531` (`A ≥ 190,537`, `S ≥ 301,994`)
2. **`320`-Bit Convergent Cascade `c[52]..c[57]` (`D320_33c = 2^320`):**
   * `conv_522767741723052913024237917_828567267217721441067369971` (`c[52]` lower)
   * `conv_2438425051595107335801557824_3864812267597295609689840565` (`c[53]` upper)
   * `conv_2961192793318160248825795741_4693379534815017050757210536` (`c[54]` lower)
   * `conv_11322003431549588082278945047_17944950872042346761961472173` (`c[55]` upper)
   * `conv_25605199656417336413383685835_40583281278899710574680154882` (`c[56]` lower)
   * `conv_88137602400801597322430002552_139694794708741478486001936819` (`c[57]` upper)
   * `convergent_c56_c57_bracket`, `cycle_c56_even_odd_slope`, & `nontrivial_cycle_runs_c56_bound`.
-/

set_option exponentiation.threshold 20000000

private theorem pow_le_pow_left_33c {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_33c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_33c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_33c (p q A S : Nat) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_33c (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_33c hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := pow_lt_pow_base_33c hratio hp
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow2 hpow3)

private theorem mul_sub_ge_base_33c (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_33c (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_33c M (E * m) m (by omega)
    have hm_le := Nat.mul_le_mul_left (M ^ E) hbase
    have hL : M ^ E * (M * (M - (E * m + m))) = M ^ (E + 1) * (M - (E + 1) * m) := by
      rw [Nat.pow_succ, ← hadd, Nat.mul_assoc]
    have hMid : M ^ E * ((M - E * m) * (M - m)) = (M ^ E * (M - E * m)) * (M - m) :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hMid] at hm_le
    rw [hR] at hmul
    exact Nat.le_trans hm_le hmul

private theorem bernoulli_sq_33c (Q A : Nat) (hQ : 1 ≤ Q) (hA : A ≤ 2 * Q) :
    Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have hL := gen_bernoulli_sub_33c Q 1 (A / 2) (by omega)
  have hR := gen_bernoulli_sub_33c Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_33c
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
  have hpowQ := pow_le_pow_left_33c (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_33c (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_33c (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_33c M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_33c Q A hQ hAQ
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

private theorem allEvenSteps_collatz_eq_33c (b x : Nat) (heven : AllEvenSteps b x) :
    iterCollatz b x = iterShortcut b x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    obtain ⟨_, hrest⟩ := heven
    have hs : collatzStep x = shortcutStep x := by
      unfold collatzStep shortcutStep
      split <;> omega
    have hadd1 : b + 1 = 1 + b := by omega
    rw [hadd1, iterCollatz_add, iterShortcut_add]
    change iterCollatz b (collatzStep x) = iterShortcut b (shortcutStep x)
    rw [hs]
    exact ih (shortcutStep x) hrest

private theorem allOddSteps_collatz_eq_33c (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨_, hrest⟩ := hodd
    have h1s : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2s : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have h2sc : iterCollatz 2 x = shortcutStep x := by
      simp only [iterCollatz, h1s, h2s]; unfold shortcutStep; split <;> omega
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2sc]
    exact iha (shortcutStep x) hrest

private theorem circuits_embed_it_33c (cs : List (Nat × Nat)) (n : Nat) (hv : ValidCircuits cs n) :
    iterCollatz (totalCollatzPeriodCircuits cs) n = iterShortcut (totalStepsCircuits cs) n := by
  induction cs generalizing n with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    obtain ⟨_, _, hodd, heven, hv_rest⟩ := hv
    have ha := allOddSteps_collatz_eq_33c a n hodd
    have hb := allEvenSteps_collatz_eq_33c b (iterShortcut a n) heven
    have h1 : iterCollatz (2 * a + b) n = iterShortcut (a + b) n := by
      rw [iterCollatz_add, ha, hb, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, h1, ih (iterShortcut (a + b) n) hv_rest, ← iterShortcut_add]

private theorem totalCollatzPeriod_pos_33c (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem totalCollatzPeriod_eq_odd_add_steps_33c (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => simp [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits] at ih ⊢
    omega

private theorem valid_sandwich_at_134m_33c
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 8300) (hx_pos : 1 ≤ x_min)
    (hge : 134217729 ≤ x_min) (hge_min : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (134217730 - cs.length) ≤ 3 ^ totalOddCircuits cs * 134217730 := by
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
  have hcross : (x_min + 1) * (134217730 - cs.length) ≤ 134217730 * (x_min + 1 - cs.length) := by
    have hL : (x_min + 1) * (134217730 - cs.length) + (x_min + 1) * cs.length =
        (x_min + 1) * 134217730 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ 134217730)]
    have hR : 134217730 * (x_min + 1 - cs.length) + 134217730 * cs.length =
        (x_min + 1) * 134217730 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ x_min + 1), Nat.mul_comm]
    have hm_le : 134217730 * cs.length ≤ (x_min + 1) * cs.length :=
      Nat.mul_le_mul_right cs.length (by omega)
    omega
  have h1 : (x_min + 1) * (2 ^ totalStepsCircuits cs * (134217730 - cs.length)) ≤
      (x_min + 1) * (3 ^ totalOddCircuits cs * 134217730) := by
    calc
      (x_min + 1) * (2 ^ totalStepsCircuits cs * (134217730 - cs.length))
          = 2 ^ totalStepsCircuits cs * ((x_min + 1) * (134217730 - cs.length)) := by
              rw [Nat.mul_left_comm]
      _ ≤ 2 ^ totalStepsCircuits cs * (134217730 * (x_min + 1 - cs.length)) :=
            Nat.mul_le_mul_left _ hcross
      _ = 134217730 * (2 ^ totalStepsCircuits cs * (x_min + 1 - cs.length)) := by
            rw [Nat.mul_left_comm]
      _ ≤ 134217730 * (3 ^ totalOddCircuits cs * (x_min + 1)) :=
            Nat.mul_le_mul_left 134217730 hlin_x
      _ = (x_min + 1) * (3 ^ totalOddCircuits cs * 134217730) := by
            rw [Nat.mul_comm 134217730 (3 ^ totalOddCircuits cs * (x_min + 1)),
                Nat.mul_comm (3 ^ totalOddCircuits cs) (x_min + 1), Nat.mul_assoc]
  exact ⟨hA_pos, hratio, Nat.le_of_mul_le_mul_left h1 (by omega)⟩

/-! ### Tier 1: `(665, 1054)` (`Q = 22,907`) ⇒ `m ≤ 8,300 ⇒ p ≥ 40,328` -/

private theorem conv_665_1054_33c : 2 ^ 1054 < 3 ^ 665 := by decide

private theorem conv_665_1054_ub_33c :
    3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

private theorem d1_665_8300_all_33c :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 134217730 <
        2 ^ (485 + 1054 * k) * (134217730 - 8300)))) = true := by
  decide

private theorem d2_665_8300_num_33c :
    134217730 * 22907 ^ 2 < 4 * 128698230 * 15106 ^ 2 := by
  decide

private theorem d1_665_cases_33c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 15601)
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

/-- Global Simons–de Weger `8,300`-Circuit Bound (`p ≥ 40,328`):
    every nontrivial Collatz cycle decomposing into `m ≤ 8,300` canonical circuits obeys
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
    **`40,328 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_8300_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 8300) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 8300 := by omega
  have hp_pos := totalCollatzPeriod_pos_33c cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_33c cs' x_min hv', hcyc']
  have hx134 : 134217729 ≤ x_min :=
    nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_134m_33c cs' x_min hne' hm' hx_pos hx134 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 134217730 - 8300 ≤ 134217730 - cs.length := Nat.sub_le_sub_left hm 134217730
  have hlin' : 2 ^ totalStepsCircuits cs * (134217730 - 8300) ≤ 3 ^ totalOddCircuits cs * 134217730 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_33c 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_665_1054_33c hratio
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
          d1_665_cases_33c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv
        have hchk := List.all_eq_true.mp d1_665_8300_all_33c k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_33c 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
          134217730 8300 22907 128698230 15106
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          conv_665_1054_ub_33c (by clear hlin hlin' hratio; omega) hlin' d2_665_8300_num_33c
    · exact hge
  have hS_ge : 24727 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 1054 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_33c cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 2 & 3: `(31867, 50508)` (`Q = 137,648`) ⇒ `m ≤ 2,442 ⇒ p ≥ 122,703`, `m ≤ 1,466 ⇒ p ≥ 205,078` -/

private theorem conv_31867_50508_33c : 2 ^ 50508 < 3 ^ 31867 := by decide

private theorem conv_31867_50508_ub_33c :
    3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

private theorem d1_31867_2442_case0_33c :
    3 ^ 15601 * 134217730 < 2 ^ 24727 * (134217730 - 2442) := by decide

private theorem d2_31867_2442_num_33c :
    134217730 * 137648 ^ 2 < 4 * 56398516 * 113914 ^ 2 := by decide

private theorem d1_31867_1466_case0_33c :
    3 ^ 15601 * 134217730 < 2 ^ 24727 * (134217730 - 1466) := by decide

private theorem d1_31867_1466_case1_33c :
    3 ^ 47468 * 134217730 < 2 ^ 75235 * (134217730 - 1466) := by decide

private theorem d2_31867_1466_num_33c :
    134217730 * 137648 ^ 2 < 4 * 87500708 * 97980 ^ 2 := by decide

private theorem d1_31867_cases_lt47468_33c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 47468)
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

private theorem d1_31867_cases_lt79335_33c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 79335)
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

/-- Global Simons–de Weger `2,442`-Circuit Bound (`p ≥ 122,703`):
    every nontrivial Collatz cycle decomposing into `m ≤ 2,442` canonical circuits obeys
    **`47,468 ≤ totalOddCircuits cs`**, **`75,235 ≤ totalStepsCircuits cs`**, and
    **`122,703 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_2442_circuits_122k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 2442) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    47468 ≤ totalOddCircuits cs ∧
    75235 ≤ totalStepsCircuits cs ∧
    122703 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 2442 := by omega
  have hp_pos := totalCollatzPeriod_pos_33c cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_33c cs' x_min hv', hcyc']
  have hx134 : 134217729 ≤ x_min :=
    nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_134m_33c cs' x_min hne' (by omega) hx_pos hx134 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 134217730 - 2442 ≤ 134217730 - cs.length := Nat.sub_le_sub_left hm 134217730
  have hlin' : 2 ^ totalStepsCircuits cs * (134217730 - 2442) ≤ 3 ^ totalOddCircuits cs * 134217730 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_33c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_31867_50508_33c hratio
  have hA_ge : 47468 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 47468 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_31867_cases_lt47468_33c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_31867_2442_case0_33c
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_33c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          134217730 2442 137648 56398516 113914
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_33c hD2' hlin' d2_31867_2442_num_33c
    · exact hge
  have hS_ge : 75235 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 47468 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_33c cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-- Global Simons–de Weger `1,466`-Circuit Bound (`p ≥ 205,078`):
    every nontrivial Collatz cycle decomposing into `m ≤ 1,466` canonical circuits obeys
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    **`205,078 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_1466_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 1466) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 1466 := by omega
  have hp_pos := totalCollatzPeriod_pos_33c cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_33c cs' x_min hv', hcyc']
  have hx134 : 134217729 ≤ x_min :=
    nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_134m_33c cs' x_min hne' (by omega) hx_pos hx134 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 134217730 - 1466 ≤ 134217730 - cs.length := Nat.sub_le_sub_left hm 134217730
  have hlin' : 2 ^ totalStepsCircuits cs * (134217730 - 1466) ≤ 3 ^ totalOddCircuits cs * 134217730 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_33c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_31867_50508_33c hratio
  have hA_ge : 79335 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 79335 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · rcases d1_31867_cases_lt79335_33c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm with
            ⟨hA_eq, hS_eq⟩ | ⟨hA_eq, hS_eq⟩
        · have hstrict := d1_31867_1466_case0_33c
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
        · have hstrict := d1_31867_1466_case1_33c
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_33c 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          134217730 1466 137648 87500708 97980
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_33c hD2' hlin' d2_31867_1466_num_33c
    · exact hge
  have hS_ge : 125743 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 79335 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_33c cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 4: `(111202, 176251)` (`Q = 274,887`) ⇒ `m ≤ 491 ⇒ p ≥ 492,531` -/

private theorem conv_111202_176251_33c : 2 ^ 176251 < 3 ^ 111202 := by decide

private theorem conv_111202_176251_ub_33c :
    3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

private theorem d1_111202_491_case0_33c :
    3 ^ 79335 * 134217730 < 2 ^ 125743 * (134217730 - 491) := by decide

private theorem d2_111202_491_num_33c :
    134217730 * 274887 ^ 2 < 4 * 79617548 * 179618 ^ 2 := by decide

private theorem d1_111202_cases_33c (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 190537)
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

/-- Global Simons–de Weger `491`-Circuit Bound (`p ≥ 492,531`):
    every nontrivial Collatz cycle decomposing into `m ≤ 491` canonical circuits obeys
    **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**, and
    **`492,531 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_491_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 491) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 491 := by omega
  have hp_pos := totalCollatzPeriod_pos_33c cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_33c cs' x_min hv', hcyc']
  have hx134 : 134217729 ≤ x_min :=
    nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_134m_33c cs' x_min hne' (by omega) hx_pos hx134 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 134217730 - 491 ≤ 134217730 - cs.length := Nat.sub_le_sub_left hm 134217730
  have hlin' : 2 ^ totalStepsCircuits cs * (134217730 - 491) ≤ 3 ^ totalOddCircuits cs * 134217730 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_33c 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_111202_176251_33c hratio
  have hA_ge : 190537 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 190537 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_111202_cases_33c (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_111202_491_case0_33c
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_33c 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
          134217730 491 274887 79617548 179618
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_111202_176251_ub_33c hD2' hlin' d2_111202_491_num_33c
    · exact hge
  have hS_ge : 301994 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 176251 * 190537 + 1 ≤ 111202 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 176251 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_33c cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### `320`-Bit Continued-Fraction Cascade `c[52]..c[57]` (`1.3969 × 10²⁹`-Scale) -/

private def ScaledBounds33c (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds33c (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds33c (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_33c {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds33c B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds33c B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds33c ScaledBounds33c at hP ⊢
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

private theorem scaled_pow_succ_33c {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds33c B2 B1 p q D Plo Phi)
    (h1 : PowBounds33c B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds33c B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds33c ScaledBounds33c at hP h1 ⊢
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

private theorem cf_propagate_from_pow_33c
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (_hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds33c B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds33c B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds33c B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds33c ScaledBounds33c at h0 ha ⊢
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
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprod hs2) _hPalo

private theorem conv_strict_of_hi_33c {B1 B2 p q D lo hi : Nat}
    (hconv : PowBounds33c B1 B2 p q D lo hi) (hB1 : 1 ≤ B1) (hhi : hi < D) :
    B2 ^ q < B1 ^ p :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hconv.2 (Nat.mul_lt_mul_of_pos_left hhi (one_le_pow_pos B1 p hB1)))

private abbrev D320_33c : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576
set_option exponentiation.threshold 200000 in
private theorem c10_320_33c : PowBounds33c 3 2 31867 50508 D320_33c 2135971518172762461114800330662853769227132534663193082701909225481860389044749479329704333591412 2135971518172762461114800330662853769227132534663193082701909225481860389044749479329704333591413 := ⟨by decide, by decide⟩
set_option exponentiation.threshold 200000 in
private theorem c11_320_33c : PowBounds33c 2 3 125743 79335 D320_33c 2135979208139400889268586588457647499276314748191976179582658917364998310824591682448594503074819 2135979208139400889268586588457647499276314748191976179582658917364998310824591682448594503074820 := ⟨by decide, by decide⟩
private theorem c12_320_33c : PowBounds33c 3 2 111202 176251 D320_33c 2135979345926090022870846480430244970674315436809605535446125138282308081909186132564432595012136 2135979345926090022870846480430244970674315436809605535446125138282308081909186132564432595012139 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c10_320_33c c11_320_33c (by decide) (by decide)
private theorem c13_320_33c : PowBounds33c 2 3 301994 190537 D320_33c 2135986898133724886446591910144803111824823873053380232871876874245692821529476820272016307734680 2135986898133724886446591910144803111824823873053380232871876874245692821529476820272016307734685 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c11_320_33c c12_320_33c (by decide) (by decide)
private theorem p13_2_33c : PowBounds33c 2 3 603988 381074 D320_33c 2135986760346548578805106372917323229607524701859414001359412860421960897296011885121408059847341 2135986760346548578805106372917323229607524701859414001359412860421960897296011885121408059847352 := scaled_pow_double_33c (by decide) (by decide) (by decide) c13_320_33c (by decide) (by decide)
private theorem p13_3_33c : PowBounds33c 2 3 905982 571611 D320_33c 2135986622559381159469991732020762569857749563717022038142877691380553452129411250580373764147560 2135986622559381159469991732020762569857749563717022038142877691380553452129411250580373764147577 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p13_2_33c c13_320_33c (by decide) (by decide)
private theorem p13_6_33c : PowBounds33c 2 3 1811964 1143222 D320_33c 2135986209197932231297139563207889625582832118482519592728393804163496486341867188995965975145528 2135986209197932231297139563207889625582832118482519592728393804163496486341867188995965975145563 := scaled_pow_double_33c (by decide) (by decide) (by decide) p13_3_33c (by decide) (by decide)
private theorem p13_12_33c : PowBounds33c 2 3 3623928 2286444 D320_33c 2135985382475274359146045510203505516872383568769437014098311432727885223212615191533160238240599 2135985382475274359146045510203505516872383568769437014098311432727885223212615191533160238240670 := scaled_pow_double_33c (by decide) (by decide) (by decide) p13_6_33c (by decide) (by decide)
private theorem p13_13_33c : PowBounds33c 2 3 3925922 2476981 D320_33c 2135985244688195822843104905103851038421829204841957261319808819508182436336372869114517391935930 2135985244688195822843104905103851038421829204841957261319808819508182436336372869114517391936007 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p13_12_33c c13_320_33c (by decide) (by decide)
private theorem p13_26_33c : PowBounds33c 2 3 7851844 4953962 D320_33c 2135983453456983686001989259072036669507943025383352731089849064937672181835658218937319349757897 2135983453456983686001989259072036669507943025383352731089849064937672181835658218937319349758052 := scaled_pow_double_33c (by decide) (by decide) (by decide) p13_13_33c (by decide) (by decide)
private theorem p13_27_33c : PowBounds33c 2 3 8153838 5144499 D320_33c 2135983315670029585847767486376599457369137265461311669134738579560605581445190837581278211537599 2135983315670029585847767486376599457369137265461311669134738579560605581445190837581278211537760 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p13_26_33c c13_320_33c (by decide) (by decide)
private theorem p13_54_33c : PowBounds33c 2 3 16307676 10288998 D320_33c 2135979595425628654195376141291114318055752634323942899526112081605331087418758587030328530829641 2135979595425628654195376141291114318055752634323942899526112081605331087418758587030328530829964 := scaled_pow_double_33c (by decide) (by decide) (by decide) p13_27_33c (by decide) (by decide)
private theorem p13_55_33c : PowBounds33c 2 3 16609670 10479535 D320_33c 2135979457638923426001455548376640254532446004868321326213075923958904251539538281399101655853558 2135979457638923426001455548376640254532446004868321326213075923958904251539538281399101655853887 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p13_54_33c c13_320_33c (by decide) (by decide)
private theorem c14_320_33c : PowBounds33c 3 2 10590737 16785921 D320_33c 2135986924207680331186237251874480450123303652792942185402502426404898110908207962881314868694103 2135986924207680331186237251874480450123303652792942185402502426404898110908207962881314868694436 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c12_320_33c p13_55_33c (by decide) (by decide)
private theorem c15_320_33c : PowBounds33c 2 3 17087915 10781274 D320_33c 2135987009846953273973912723714233800278438328581071325034714618353576626816272047752669165970640 2135987009846953273973912723714233800278438328581071325034714618353576626816272047752669165970979 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c13_320_33c c14_320_33c (by decide) (by decide)
private theorem p15_2_33c : PowBounds33c 2 3 34175830 21562548 D320_33c 2135986983772996783837143587122374142986574845365603026630886490440643235699313893827933177028206 2135986983772996783837143587122374142986574845365603026630886490440643235699313893827933177028885 := scaled_pow_double_33c (by decide) (by decide) (by decide) c15_320_33c (by decide) (by decide)
private theorem p15_4_33c : PowBounds33c 2 3 68351660 43125096 D320_33c 2135986931625084758416609310363349456990777786122351518782018361309372940868491985316537985089261 2135986931625084758416609310363349456990777786122351518782018361309372940868491985316537985090620 := scaled_pow_double_33c (by decide) (by decide) (by decide) p15_2_33c (by decide) (by decide)
private theorem c16_320_33c : PowBounds33c 3 2 53715833 85137581 D320_33c 2135987028503505292988128318893580154345395945017880341871424490168145314431838711166507794826568 2135987028503505292988128318893580154345395945017880341871424490168145314431838711166507794828261 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c14_320_33c p15_4_33c (by decide) (by decide)
private theorem p16_2_33c : PowBounds33c 3 2 107431666 170275162 D320_33c 2135987021086100529338832185102758412215333587989483982399074897532839475259648269621468203658017 2135987021086100529338832185102758412215333587989483982399074897532839475259648269621468203661404 := scaled_pow_double_33c (by decide) (by decide) (by decide) c16_320_33c (by decide) (by decide)
private theorem p16_3_33c : PowBounds33c 3 2 161147499 255412743 D320_33c 2135987013668695791447133215351541564833112365481090773672504065456404268031767599802807968085229 2135987013668695791447133215351541564833112365481090773672504065456404268031767599802807968090310 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p16_2_33c c16_320_33c (by decide) (by decide)
private theorem c17_320_33c : PowBounds33c 2 3 272500658 171928773 D320_33c 2135987032099167525107779444065005715662542078888659173327297385772413203721144729417157855889576 2135987032099167525107779444065005715662542078888659173327297385772413203721144729417157855894997 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c15_320_33c p16_3_33c (by decide) (by decide)
private theorem c18_320_33c : PowBounds33c 3 2 225644606 357638239 D320_33c 2135987032325247843841953538846288653774334380678083809620741881682272341713468289832664771357144 2135987032325247843841953538846288653774334380678083809620741881682272341713468289832664771364259 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c16_320_33c c17_320_33c (by decide) (by decide)
private theorem c19_320_33c : PowBounds33c 2 3 630138897 397573379 D320_33c 2135987035694829763280270176857885009684251955760009952618726625552171911837847714188758250978028 2135987035694829763280270176857885009684251955760009952618726625552171911837847714188758250990565 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c17_320_33c c18_320_33c (by decide) (by decide)
private theorem p19_2_33c : PowBounds33c 2 3 1260277794 795146758 D320_33c 2135987035468749444189447777185804555613693750931852851090504971871675828542426447703996238995738 2135987035468749444189447777185804555613693750931852851090504971871675828542426447703996239020813 := scaled_pow_double_33c (by decide) (by decide) (by decide) c19_320_33c (by decide) (by decide)
private theorem p19_3_33c : PowBounds33c 2 3 1890416691 1192720137 D320_33c 2135987035242669125122554507150778009834976153024791932307932799988182237114489175943355992488491 2135987035242669125122554507150778009834976153024791932307932799988182237114489175943355992526104 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p19_2_33c c19_320_33c (by decide) (by decide)
private theorem p19_6_33c : PowBounds33c 2 3 3780833382 2385440274 D320_33c 2135987034564428168065449474842694396693350566967389432214995335469405907634254691608562345898868 2135987034564428168065449474842694396693350566967389432214995335469405907634254691608562345974095 := scaled_pow_double_33c (by decide) (by decide) (by decide) p19_3_33c (by decide) (by decide)
private theorem p19_7_33c : PowBounds33c 2 3 4410972279 2783013653 D320_33c 2135987034338347849094272723330556058526819334418750616865375852745657097798352742463751986516640 2135987034338347849094272723330556058526819334418750616865375852745657097798352742463751986604405 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p19_6_33c c19_320_33c (by decide) (by decide)
private theorem p19_14_33c : PowBounds33c 2 3 8821944558 5566027306 D320_33c 2135987032755785616966051092086679582767531128154592351021117356093498261504901316656842518119831 2135987032755785616966051092086679582767531128154592351021117356093498261504901316656842518295362 := scaled_pow_double_33c (by decide) (by decide) (by decide) p19_7_33c (by decide) (by decide)
private theorem p19_15_33c : PowBounds33c 2 3 9452083455 5963600685 D320_33c 2135987032529705298186307377498746017216286983076021027796551384944479562002145337476020056293651 2135987032529705298186307377498746017216286983076021027796551384944479562002145337476020056481720 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p19_14_33c c19_320_33c (by decide) (by decide)
private theorem c20_320_33c : PowBounds33c 3 2 6189245291 9809721694 D320_33c 2135987035716452627726060514204398568802922155687268324404442319915904636795459759144887278139868 2135987035716452627726060514204398568802922155687268324404442319915904636795459759144887278335053 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c18_320_33c p19_15_33c (by decide) (by decide)
private theorem c21_320_33c : PowBounds33c 2 3 10439860591 6586818670 D320_33c 2135987035899287217947161620386688428546549812828152596371153537347491661130248263121506268665027 2135987035899287217947161620386688428546549812828152596371153537347491661130248263121506268872750 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c19_320_33c c20_320_33c (by decide) (by decide)
private theorem p21_2_33c : PowBounds33c 2 3 20879721182 13173637340 D320_33c 2135987035877664353499520425570421341122987949011819220951325788091889213443738325394985246806910 2135987035877664353499520425570421341122987949011819220951325788091889213443738325394985247222357 := scaled_pow_double_33c (by decide) (by decide) (by decide) c21_320_33c (by decide) (by decide)
private theorem p21_4_33c : PowBounds33c 2 3 41759442364 26347274680 D320_33c 2135987035834418624604894708837668098730897139536910176841827505872877296448581796274984967927720 2135987035834418624604894708837668098730897139536910176841827505872877296448581796274984968758615 := scaled_pow_double_33c (by decide) (by decide) (by decide) p21_2_33c (by decide) (by decide)
private theorem p21_8_33c : PowBounds33c 2 3 83518884728 52694549360 D320_33c 2135987035747927166818269966971223299667629116527307697174690424480956301750193875201160710121905 2135987035747927166818269966971223299667629116527307697174690424480956301750193875201160711783696 := scaled_pow_double_33c (by decide) (by decide) (by decide) p21_4_33c (by decide) (by decide)
private theorem p21_9_33c : PowBounds33c 2 3 93958745319 59281368030 D320_33c 2135987035726304302372161008921070358572998938985278736235240065751737582861531871288938530473571 2135987035726304302372161008921070358572998938985278736235240065751737582861531871288938532343086 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p21_8_33c c21_320_33c (by decide) (by decide)
private theorem c22_320_33c : PowBounds33c 3 2 65470613321 103768467013 D320_33c 2135987035911058407748023643819290301824715424357561472500970723604144457306475774050026810663990 2135987035911058407748023643819290301824715424357561472500970723604144457306475774050026812728691 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c20_320_33c p21_9_33c (by decide) (by decide)
private theorem p22_2_33c : PowBounds33c 3 2 130941226642 207536934026 D320_33c 2135987035901206733101071019709859599644882057286280664619515716968229542602611811086644003214826 2135987035901206733101071019709859599644882057286280664619515716968229542602611811086644007344229 := scaled_pow_double_33c (by decide) (by decide) (by decide) c22_320_33c (by decide) (by decide)
private theorem c23_320_33c : PowBounds33c 2 3 217976794617 137528045312 D320_33c 2135987035918990567241094600335565651416403313485666898862273689429672774285910196488155866940118 2135987035918990567241094600335565651416403313485666898862273689429672774285910196488155871277245 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c21_320_33c p22_2_33c (by decide) (by decide)
private theorem p23_2_33c : PowBounds33c 2 3 435953589234 275056090624 D320_33c 2135987035917071052087169219483221957072009719848915607630082289245253465186561415648887741154469 2135987035917071052087169219483221957072009719848915607630082289245253465186561415648887749828724 := scaled_pow_double_33c (by decide) (by decide) (by decide) c23_320_33c (by decide) (by decide)
private theorem p23_4_33c : PowBounds33c 2 3 871907178468 550112181248 D320_33c 2135987035913232021779323632723462868708292756596710926305388977064980793020868159631627817060705 2135987035913232021779323632723462868708292756596710926305388977064980793020868159631627834409216 := scaled_pow_double_33c (by decide) (by decide) (by decide) p23_2_33c (by decide) (by decide)
private theorem p23_5_33c : PowBounds33c 2 3 1089883973085 687640226560 D320_33c 2135987035911312506625403426816047471588643076144037271179487459222328951041623697951456010975449 2135987035911312506625403426816047471588643076144037271179487459222328951041623697951456032661088 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p23_4_33c c23_320_33c (by decide) (by decide)
private theorem c24_320_33c : PowBounds33c 3 2 753110839881 1193652440098 D320_33c 2135987035920655983517640781436825752997066183948784915582347434818207828394045077754247162295036 2135987035920655983517640781436825752997066183948784915582347434818207828394045077754247186045377 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c22_320_33c p23_5_33c (by decide) (by decide)
private theorem p24_2_33c : PowBounds33c 3 2 1506221679762 2387304880196 D320_33c 2135987035920401884640259886931923062806697073439434459613943045713899066947162438622155036942451 2135987035920401884640259886931923062806697073439434459613943045713899066947162438622155084443134 := scaled_pow_double_33c (by decide) (by decide) (by decide) c24_320_33c (by decide) (by decide)
private theorem p24_3_33c : PowBounds33c 3 2 2259332519643 3580957320294 D320_33c 2135987035920147785762879022654844044028001262608342501448459478201118595580694516911162202242677 2135987035920147785762879022654844044028001262608342501448459478201118595580694516911162273493702 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p24_2_33c c24_320_33c (by decide) (by decide)
private theorem p24_6_33c : PowBounds33c 3 2 4518665039286 7161914640588 D320_33c 2135987035919385489130736611190549016125994345982035024457119474289066881194819084356350315603898 2135987035919385489130736611190549016125994345982035024457119474289066881194819084356350458105949 := scaled_pow_double_33c (by decide) (by decide) (by decide) p24_3_33c (by decide) (by decide)
private theorem p24_7_33c : PowBounds33c 3 2 5271775879167 8355567080686 D320_33c 2135987035919131390253355867824764682958032451661396607064663425916256470484767178235589475843324 2135987035919131390253355867824764682958032451661396607064663425916256470484767178235589642095717 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p24_6_33c c24_320_33c (by decide) (by decide)
private theorem c25_320_33c : PowBounds33c 2 3 8573543875303 5409303924479 D320_33c 2135987035920769259382760321413356110373595953482970525344829050266543958665306897255130872248410 2135987035920769259382760321413356110373595953482970525344829050266543958665306897255131042837931 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c23_320_33c p24_7_33c (by decide) (by decide)
private theorem c26_320_33c : PowBounds33c 3 2 6162414764360 9767196315401 D320_33c 2135987035920796806529902158724882543651074132454817825870577548388544926139322461068720496844744 2135987035920796806529902158724882543651074132454817825870577548388544926139322461068720691184607 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c24_320_33c c25_320_33c (by decide) (by decide)
private theorem c27_320_33c : PowBounds33c 2 3 18340740190704 11571718688839 D320_33c 2135987035920882535247879867397142786630168469578395955949830021814431059850800550918344551006423 2135987035920882535247879867397142786630168469578395955949830021814431059850800550918344915935808 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c25_320_33c c26_320_33c (by decide) (by decide)
private theorem p27_2_33c : PowBounds33c 2 3 36681480381408 23143437377678 D320_33c 2135987035920854988100738028980000275774313676999689450912834848325162410179631261315874285363175 2135987035920854988100738028980000275774313676999689450912834848325162410179631261315875015221946 := scaled_pow_double_33c (by decide) (by decide) (by decide) c27_320_33c (by decide) (by decide)
private theorem p27_4_33c : PowBounds33c 2 3 73362960762816 46286874755356 D320_33c 2135987035920799893806454353211515705412629545387211881997261277437881158548442570321415006173468 2135987035920799893806454353211515705412629545387211881997261277437881158548442570321416465891011 := scaled_pow_double_33c (by decide) (by decide) (by decide) p27_2_33c (by decide) (by decide)
private theorem c28_320_33c : PowBounds33c 3 2 52449289519716 83130157078217 D320_33c 2135987035920906995118469511523656447927702680174136549058844770075354379763679237687408397064500 2135987035920906995118469511523656447927702680174136549058844770075354379763679237687410051121907 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c26_320_33c p27_4_33c (by decide) (by decide)
private theorem p28_2_33c : PowBounds33c 3 2 104898579039432 166260314156434 D320_33c 2135987035920903907841917316882223016439264853231526867667562916156315239690516526923189203450992 2135987035920903907841917316882223016439264853231526867667562916156315239690516526923192511565807 := scaled_pow_double_33c (by decide) (by decide) (by decide) c28_320_33c (by decide) (by decide)
private theorem p28_4_33c : PowBounds33c 3 2 209797158078864 332520628312868 D320_33c 2135987035920897733288812927612742859022081219267829231378660296936458190922472945325676672967241 2135987035920897733288812927612742859022081219267829231378660296936458190922472945325683289196872 := scaled_pow_double_33c (by decide) (by decide) (by decide) p28_2_33c (by decide) (by decide)
private theorem p28_8_33c : PowBounds33c 3 2 419594316157728 665041256625736 D320_33c 2135987035920885384182604149127329366426481850439135620796434401549434191119028476636679793810614 2135987035920885384182604149127329366426481850439135620796434401549434191119028476636693026269877 := scaled_pow_double_33c (by decide) (by decide) (by decide) p28_4_33c (by decide) (by decide)
private theorem c29_320_33c : PowBounds33c 2 3 683381996816440 431166034846567 D320_33c 2135987035920907233460297424406423576919587437517723549298579412059140298041277387712109733460761 2135987035920907233460297424406423576919587437517723549298579412059140298041277387712123330849410 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c27_320_33c p28_8_33c (by decide) (by decide)
private theorem c30_320_33c : PowBounds33c 3 2 483615324366283 766512153894657 D320_33c 2135987035920909844053193793286467090277949896732340936583917121149166762675378895026404890815840 2135987035920909844053193793286467090277949896732340936583917121149166762675378895026420142261897 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c28_320_33c c29_320_33c (by decide) (by decide)
private theorem p30_2_33c : PowBounds33c 3 2 967230648732566 1533024307789314 D320_33c 2135987035920909605711365880403408661071038934734158196156928260371582368642755567725343748817817 2135987035920909605711365880403408661071038934734158196156928260371582368642755567725374251709932 := scaled_pow_double_33c (by decide) (by decide) (by decide) c30_320_33c (by decide) (by decide)
private theorem p30_4_33c : PowBounds33c 3 2 1934461297465132 3066048615578628 D320_33c 2135987035920909129027710054637371588010748001604309643039335220308190148248440183259742860614138 2135987035920909129027710054637371588010748001604309643039335220308190148248440183259803866398369 := scaled_pow_double_33c (by decide) (by decide) (by decide) p30_2_33c (by decide) (by decide)
private theorem p30_5_33c : PowBounds33c 3 2 2418076621831415 3832560769473285 D320_33c 2135987035920908890685882141754392944157368030466708654812719943752905516603022605832497415990785 2135987035920908890685882141754392944157368030466708654812719943752905516603022605832573673221074 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p30_4_33c c30_320_33c (by decide) (by decide)
private theorem p30_10_33c : PowBounds33c 3 2 4836153243662830 7665121538946570 D320_33c 2135987035920907698976742577339898651658123128933233086281234080153220559850406914255538613239297 2135987035920907698976742577339898651658123128933233086281234080153220559850406914255691127699876 := scaled_pow_double_33c (by decide) (by decide) (by decide) p30_5_33c (by decide) (by decide)
private theorem p30_11_33c : PowBounds33c 3 2 5319768568029113 8431633692841227 D320_33c 2135987035920907460634914664457079578511805139436670732719216181256218222872791238693043184433700 2135987035920907460634914664457079578511805139436670732719216181256218222872791238693210950340337 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p30_10_33c c30_320_33c (by decide) (by decide)
private theorem c31_320_33c : PowBounds33c 2 3 9115015689657667 5750934602875680 D320_33c 2135987035920909855220404466118617273608001566129278089576874699222847273462574783485618986562678 2135987035920909855220404466118617273608001566129278089576874699222847273462574783485800349857965 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c29_320_33c p30_11_33c (by decide) (by decide)
private theorem c32_320_33c : PowBounds33c 3 2 6234549927241963 9881527843552324 D320_33c 2135987035920910071227811033337400743574990097299355482676667865703296676244609926269177559270971 2135987035920910071227811033337400743574990097299355482676667865703296676244609926269374174012316 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c30_320_33c c31_320_33c (by decide) (by decide)
private theorem p32_2_33c : PowBounds33c 3 2 12469099854483926 19763055687104648 D320_33c 2135987035920910060060600360505249430930867011620329757035227146960441939292637710654621916937284 2135987035920910060060600360505249430930867011620329757035227146960441939292637710655015146419975 := scaled_pow_double_33c (by decide) (by decide) (by decide) c32_320_33c (by decide) (by decide)
private theorem p32_4_33c : PowBounds33c 3 2 24938199708967852 39526111374209296 D320_33c 2135987035920910037726179014840946980793394858397091769691913623248771717264815811774009110089538 2135987035920910037726179014840946980793394858397091769691913623248771717264815811774795569054921 := scaled_pow_double_33c (by decide) (by decide) (by decide) p32_2_33c (by decide) (by decide)
private theorem p32_5_33c : PowBounds33c 3 2 31172749636209815 49407639217761620 D320_33c 2135987035920910026558968342008795843300045790852878897516425240102877378792636853122760398799709 2135987035920910026558968342008795843300045790852878897516425240102877378792636853123743472506438 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p32_4_33c c32_320_33c (by decide) (by decide)
private theorem p32_10_33c : PowBounds33c 3 2 62345499272419630 98815278435523240 D320_33c 2135987035920909970722914977848041031587170543805863542128355547931379967423571003430252587720866 2135987035920909970722914977848041031587170543805863542128355547931379967423571003432218735134325 := scaled_pow_double_33c (by decide) (by decide) (by decide) p32_5_33c (by decide) (by decide)
private theorem p32_20_33c : PowBounds33c 3 2 124690998544839260 197630556871046480 D320_33c 2135987035920909859050808249526535786930770503081955764075961645966794575411565246078232103118462 2135987035920909859050808249526535786930770503081955764075961645966794575411565246082164397945381 := scaled_pow_double_33c (by decide) (by decide) (by decide) p32_10_33c (by decide) (by decide)
private theorem c33_320_33c : PowBounds33c 2 3 206745572560704147 130441933147714940 D320_33c 2135987035920910078564617922761633200763216223504215175105977539834859399401591362659003413492861 2135987035920910078564617922761633200763216223504215175105977539834859399401591362663117071615068 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c31_320_33c p32_20_33c (by decide) (by decide)
private theorem p33_2_33c : PowBounds33c 2 3 413491145121408294 260883866295429880 D320_33c 2135987035920910074734214139353714293792680262473440400999978199420662549065418512827492343975740 2135987035920910074734214139353714293792680262473440400999978199420662549065418512835719660220155 := scaled_pow_double_33c (by decide) (by decide) (by decide) c33_320_33c (by decide) (by decide)
private theorem c34_320_33c : PowBounds33c 3 2 267118416222671843 423372672964960618 D320_33c 2135987035920910078888618600153238551809151772279241094811594806436114312224158478075948682945834 2135987035920910078888618600153238551809151772279241094811594806436114312224158478084372613931595 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c32_320_33c p33_2_33c (by decide) (by decide)
private theorem c35_320_33c : PowBounds33c 2 3 630118245525664765 397560349370386783 D320_33c 2135987035920910082071021028777946763024894499414930411156635896222611488710789949055366436671740 2135987035920910082071021028777946763024894499414930411156635896222611488710789949067904025779709 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c33_320_33c c34_320_33c (by decide) (by decide)
private theorem p35_2_33c : PowBounds33c 2 3 1260236491051329530 795120698740773566 D320_33c 2135987035920910081747020351386341411496231047676511051006928917631569223311161635514802387243134 2135987035920910081747020351386341411496231047676511051006928917631569223311161635539877565459073 := scaled_pow_double_33c (by decide) (by decide) (by decide) c35_320_33c (by decide) (by decide)
private theorem p35_4_33c : PowBounds33c 2 3 2520472982102659060 1590241397481547132 D320_33c 2135987035920910081099018996603130708586343857809581326599791648226174180184996648781135189479610 2135987035920910081099018996603130708586343857809581326599791648226174180184996648831285545911489 := scaled_pow_double_33c (by decide) (by decide) (by decide) p35_2_33c (by decide) (by decide)
private theorem p35_5_33c : PowBounds33c 2 3 3150591227628323825 1987801746851933915 D320_33c 2135987035920910080775018319211525357205120119681070962327451601787317188792499377871321219421215 2135987035920910080775018319211525357205120119681070962327451601787317188792499377934009164961064 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p35_4_33c c35_320_33c (by decide) (by decide)
private theorem p35_10_33c : PowBounds33c 2 3 6301182455256647650 3975603493703867830 D320_33c 2135987035920910079155014932253498601036199997088064119979842139741353260318425770562051866287439 2135987035920910079155014932253498601036199997088064119979842139741353260318425770687427757367138 := scaled_pow_double_33c (by decide) (by decide) (by decide) p35_5_33c (by decide) (by decide)
private theorem c36_320_33c : PowBounds33c 3 2 4242721909926539673 6724555128221608268 D320_33c 2135987035920910082128625374069292064971568676211165214308967315319867441600113117991732923623138 2135987035920910082128625374069292064971568676211165214308967315319867441600113118125532745688599 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c34_320_33c p35_10_33c (by decide) (by decide)
private theorem c37_320_33c : PowBounds33c 2 3 7354673373747273033 4640282259296926456 D320_33c 2135987035920910082337417360878206812648846038708089542578178925200064172133764435742605814863863 2135987035920910082337417360878206812648846038708089542578178925200064172133764435888943226037294 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c35_320_33c c36_320_33c (by decide) (by decide)
private theorem p37_2_33c : PowBounds33c 2 3 14709346747494546066 9280564518593852912 D320_33c 2135987035920910082279813015586861510696541057276834436560201918889231851974127481390376632149785 2135987035920910082279813015586861510696541057276834436560201918889231851974127481683051454496648 := scaled_pow_double_33c (by decide) (by decide) (by decide) c37_320_33c (by decide) (by decide)
private theorem p37_4_33c : PowBounds33c 2 3 29418693494989092132 18561129037187705824 D320_33c 2135987035920910082164604325004170906796591601066248588576737352764692944143226457260882563973766 2135987035920910082164604325004170906796591601066248588576737352764692944143226457846232208667493 := scaled_pow_double_33c (by decide) (by decide) (by decide) p37_2_33c (by decide) (by decide)
private theorem c38_320_33c : PowBounds33c 3 2 22803850947114245497 36143248623210700400 D320_33c 2135987035920910082359042755234673272773800405569185640426050167922122261699320816152756230412798 2135987035920910082359042755234673272773800405569185640426050167922122261699320816871905697171987 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c36_320_33c p37_4_33c (by decide) (by decide)
private theorem c39_320_33c : PowBounds33c 2 3 43497921996957973433 27444133206411171953 D320_33c 2135987035920910082373396311813085654477385893452101310027115157271164248355593974751148280856287 2135987035920910082373396311813085654477385893452101310027115157271164248355593975616635158788908 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c37_320_33c c38_320_33c (by decide) (by decide)
private theorem c40_320_33c : PowBounds33c 3 2 50247984153525417450 79641170620168673833 D320_33c 2135987035920910082380668149591139732898973714621038558739419317541198646849227006242532338436980 2135987035920910082380668149591139732898973714621038558739419317541198646849227007827168683128791 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c38_320_33c c39_320_33c (by decide) (by decide)
private theorem c41_320_33c : PowBounds33c 2 3 123139092617126647266 77692117359936589403 D320_33c 2135987035920910082387749868391498036181067835378503652690866263499493068301002285642165746880049 2135987035920910082387749868391498036181067835378503652690866263499493068301002288092288969504482 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c39_320_33c c40_320_33c (by decide) (by decide)
private theorem c42_320_33c : PowBounds33c 3 2 127940101513462006853 202780263237295321099 D320_33c 2135987035920910082387939987369193811320586292318822217766794950001463354617397486522427472455809 2135987035920910082387939987369193811320586292318822217766794950001463354617397490557187039772054 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c40_320_33c c41_320_33c (by decide) (by decide)
private theorem c43_320_33c : PowBounds33c 2 3 325919355854421968365 205632218873398596256 D320_33c 2135987035920910082394831587191856339463185435089878092932328998647946754131678040051686176911320 2135987035920910082394831587191856339463185435089878092932328998647946754131678046536568966851999 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c41_320_33c c42_320_33c (by decide) (by decide)
private theorem p43_2_33c : PowBounds33c 2 3 651838711708843936730 411264437746797192512 D320_33c 2135987035920910082394641468214160564323666364745128256065104311409728005853961031118121208685227 2135987035920910082394641468214160564323666364745128256065104311409728005853961044087886788566586 := scaled_pow_double_33c (by decide) (by decide) (by decide) c43_320_33c (by decide) (by decide)
private theorem p43_4_33c : PowBounds33c 2 3 1303677423417687873460 822528875493594385024 D320_33c 2135987035920910082394261230258769014044628274821703102773118702735428427372016625254152522721690 2135987035920910082394261230258769014044628274821703102773118702735428427372016651193683682484409 := scaled_pow_double_33c (by decide) (by decide) (by decide) p43_2_33c (by decide) (by decide)
private theorem p43_8_33c : PowBounds33c 2 3 2607354846835375746920 1645057750987188770048 D320_33c 2135987035920910082393500754347985913486552298039150877959002548553207678420358023769066635865358 2135987035920910082393500754347985913486552298039150877959002548553207678420358075648128955390797 := scaled_pow_double_33c (by decide) (by decide) (by decide) p43_4_33c (by decide) (by decide)
private theorem p43_9_33c : PowBounds33c 2 3 2933274202689797715285 1850689969860587366304 D320_33c 2135987035920910082393310635370290138347033346148574922124193314825195229459631284329683804914804 2135987035920910082393310635370290138347033346148574922124193314825195229459631342693628914380923 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p43_8_33c c43_320_33c (by decide) (by decide)
private theorem p43_18_33c : PowBounds33c 2 3 5866548405379595430570 3701379939721174732608 D320_33c 2135987035920910082391599564571028162091363540624509126247866697672552995689511242875951401730505 2135987035920910082391599564571028162091363540624509126247866697672552995689511359603841620662744 := scaled_pow_double_33c (by decide) (by decide) (by decide) p43_9_33c (by decide) (by decide)
private theorem p43_36_33c : PowBounds33c 2 3 11733096810759190861140 7402759879442349465216 D320_33c 2135987035920910082388177422972504209580028041628413690334778486508371078461955213523319074824682 2135987035920910082388177422972504209580028041628413690334778486508371078461955446979099512689161 := scaled_pow_double_33c (by decide) (by decide) (by decide) p43_18_33c (by decide) (by decide)
private theorem p43_37_33c : PowBounds33c 2 3 12059016166613612829505 7608392098315748061472 D320_33c 2135987035920910082387987303994808434440509563554533258629631066083151701838945391090050110095648 2135987035920910082387987303994808434440509563554533258629631066083151701838945631030713337900807 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p43_36_33c c43_320_33c (by decide) (by decide)
private theorem c44_320_33c : PowBounds33c 3 2 7736332199829210068325 12261796429850908150604 D320_33c 2135987035920910082394974389543937491482781095294071749260165445944553275399100774512632996465774 2135987035920910082394974389543937491482781095294071749260165445944553275399101018488055791587179 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c42_320_33c p43_37_33c (by decide) (by decide)
private theorem p44_2_33c : PowBounds33c 3 2 15472664399658420136650 24523592859701816301208 D320_33c 2135987035920910082394927072918322868362857669279653953304259928560898833318350783923540779433971 2135987035920910082394927072918322868362857669279653953304259928560898833318351271874386369676782 := scaled_pow_double_33c (by decide) (by decide) (by decide) c44_320_33c (by decide) (by decide)
private theorem p44_4_33c : PowBounds33c 3 2 30945328799316840273300 49047185719403632602416 D320_33c 2135987035920910082394832439667093622123010820395308035585360827275533097939555454063914373511525 2135987035920910082394832439667093622123010820395308035585360827275533097939556429965605553997148 := scaled_pow_double_33c (by decide) (by decide) (by decide) p44_2_33c (by decide) (by decide)
private theorem c45_320_33c : PowBounds33c 2 3 49373105075258054570781 31150961018190238869556 D320_33c 2135987035920910082395020853694314831942879136975686317062616842877114460559795636162840743257585 2135987035920910082395020853694314831942879136975686317062616842877114460559796618549414713683888 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c43_320_33c p44_4_33c (by decide) (by decide)
private theorem p45_2_33c : PowBounds33c 2 3 98746210150516109141562 62301922036380477739112 D320_33c 2135987035920910082395020001219077549283053751595060088167363815329961403147364808580746438777661 2135987035920910082395020001219077549283053751595060088167363815329961403147366773353894379630268 := scaled_pow_double_33c (by decide) (by decide) (by decide) c45_320_33c (by decide) (by decide)
private theorem p45_3_33c : PowBounds33c 2 3 148119315225774163712343 93452883054570716608668 D320_33c 2135987035920910082395019148743840266623228366214774083261282525180760553407564225417645971828539 2135987035920910082395019148743840266623228366214774083261282525180760553407567172577367883107450 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p45_2_33c c45_320_33c (by decide) (by decide)
private theorem p45_6_33c : PowBounds33c 2 3 296238630451548327424686 186905766109141433217336 D320_33c 2135987035920910082395016591318128418643752210075957412478069079120871248866105523851975579483314 2135987035920910082395016591318128418643752210075957412478069079120871248866111418171419402041137 := scaled_pow_double_33c (by decide) (by decide) (by decide) p45_3_33c (by decide) (by decide)
private theorem p45_12_33c : PowBounds33c 2 3 592477260903096654849372 373811532218282866434672 D320_33c 2135987035920910082395011476466704722684799897807510118619279096745802228613386069063986182908531 2135987035920910082395011476466704722684799897807510118619279096745802228613397857702873828024178 := scaled_pow_double_33c (by decide) (by decide) (by decide) p45_6_33c (by decide) (by decide)
private theorem p45_13_33c : PowBounds33c 2 3 641850365978354709420153 404962493236473105304228 D320_33c 2135987035920910082395010623991467440024974512430626353604915180576123448131776627843997999512770 2135987035920910082395010623991467440024974512430626353604915180576123448131789398869459615054721 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p45_12_33c c45_320_33c (by decide) (by decide)
private theorem p45_26_33c : PowBounds33c 2 3 1283700731956709418840306 809924986472946210608456 D320_33c 2135987035920910082394999541813382765447244502562097791432812373583950014735261996532270553487490 2135987035920910082394999541813382765447244502562097791432812373583950014735287538583193784571393 := scaled_pow_double_33c (by decide) (by decide) (by decide) p45_13_33c (by decide) (by decide)
private theorem p45_27_33c : PowBounds33c 2 3 1333073837031967473411087 841075947491136449478012 D320_33c 2135987035920910082394998689338145482787419117189977162266852780985602108403434721715061686797757 2135987035920910082394998689338145482787419117189977162266852780985602108403461246152558888307964 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p45_26_33c c45_320_33c (by decide) (by decide)
private theorem p45_54_33c : PowBounds33c 2 3 2666147674063934946822174 1682151894982272898956024 D320_33c 2135987035920910082394975672506738850972133712271324842692860517256141409713159193973568442469407 2135987035920910082394975672506738850972133712271324842692860517256141409713212242848562845489822 := scaled_pow_double_33c (by decide) (by decide) (by decide) p45_27_33c (by decide) (by decide)
private theorem p45_55_33c : PowBounds33c 2 3 2715520779139193001392955 1713302856000463137825580 D320_33c 2135987035920910082394974820031501568312308326908730485223709571800455171839997238850395628251912 2135987035920910082394974820031501568312308326908730485223709571800455171840051270111964001698631 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p45_54_33c c45_320_33c (by decide) (by decide)
private theorem c46_320_33c : PowBounds33c 3 2 1721039188200292347893905 2727782575569043909543559 D320_33c 2135987035920910082395021275681988037773177290732544585546350236405815572948575466572284811013363 2135987035920910082395021275681988037773177290732544585546350236405815572948629741809275979581488 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c44_320_33c p45_55_33c (by decide) (by decide)
private theorem c47_320_33c : PowBounds33c 2 3 2777155680644301964114340 1752190149218482586763461 D320_33c 2135987035920910082395021284181878908772406368599709453922076061669110953595934176310789600017287 2135987035920910082395021284181878908772406368599709453922076061669110953595989433934354739011716 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c45_320_33c c46_320_33c (by decide) (by decide)
private theorem c48_320_33c : PowBounds33c 3 2 3473229337418774934657366 5504938256213345873657899 D320_33c 2135987035920910082395021697669661243603475444489486222324620537516052099614565914149429243693445 2135987035920910082395021697669661243603475444489486222324620537516052099614675447009985551256000 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c46_320_33c c47_320_33c (by decide) (by decide)
private theorem p48_2_33c : PowBounds33c 3 2 6946458674837549869314732 11009876512426691747315798 D320_33c 2135987035920910082395021689169770372604246366622319708526442594110206042141314828271158370780031 2135987035920910082395021689169770372604246366622319708526442594110206042141533893992270985905142 := scaled_pow_double_33c (by decide) (by decide) (by decide) c48_320_33c (by decide) (by decide)
private theorem p48_3_33c : PowBounds33c 3 2 10419688012256324803972098 16514814768640037620973697 D320_33c 2135987035920910082395021680669879501605017288755153228552507777604681553360887157788842198129219 2135987035920910082395021680669879501605017288755153228552507777604681553361215756370511120816886 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p48_2_33c c48_320_33c (by decide) (by decide)
private theorem p48_6_33c : PowBounds33c 3 2 20839376024512649607944196 33029629537280075241947394 D320_33c 2135987035920910082395021655170206888607330055153653991576162089490037499176543292724549181081238 2135987035920910082395021655170206888607330055153653991576162089490037499177200489887887026456573 := scaled_pow_double_33c (by decide) (by decide) (by decide) p48_3_33c (by decide) (by decide)
private theorem p48_12_33c : PowBounds33c 3 2 41678752049025299215888392 66059259074560150483894788 D320_33c 2135987035920910082395021604170861662611955587950656430878035139569431745514069607380258595014905 2135987035920910082395021604170861662611955587950656430878035139569431745515384001706934285765576 := scaled_pow_double_33c (by decide) (by decide) (by decide) p48_6_33c (by decide) (by decide)
private theorem p48_24_33c : PowBounds33c 3 2 83357504098050598431776784 132118518149120300967789576 D320_33c 2135987035920910082395021502172171210621206653544664962500038944962949657013876658752563044261249 2135987035920910082395021502172171210621206653544664962500038944962949657016505447405914425762592 := scaled_pow_double_33c (by decide) (by decide) (by decide) p48_12_33c (by decide) (by decide)
private theorem p48_48_33c : PowBounds33c 3 2 166715008196101196863553568 264237036298240601935579152 D320_33c 2135987035920910082395021298174790306639708784732696637817077376688903155311694393130345062353916 2135987035920910082395021298174790306639708784732696637817077376688903155316951970437047825356603 := scaled_pow_double_33c (by decide) (by decide) (by decide) p48_24_33c (by decide) (by decide)
private theorem p48_49_33c : PowBounds33c 3 2 170188237533519971798210934 269741974554453947809237051 D320_33c 2135987035920910082395021289674899435640479706865531713758326397598170826400998329010786159230673 2135987035920910082395021289674899435640479706865531713758326397598170826406365439178045229795916 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p48_48_33c c48_320_33c (by decide) (by decide)
private theorem c49_320_33c : PowBounds33c 2 3 272519130235098249773351391 171940427682738454384974395 D320_33c 2135987035920910082395021700676531587734631184090829439030471952464506254017317362511584356232036 2135987035920910082395021700676531587734631184090829439030471952464506254022739730302408565791709 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c47_320_33c p48_49_33c (by decide) (by decide)
private theorem c50_320_33c : PowBounds33c 3 2 175413657020157229319631761 278024068491311595647009290 D320_33c 2135987035920910082395021703162681770471548782755309545508558746998791976720348917776766381270054 2135987035920910082395021703162681770471548782755309545508558746998791976725880818428146898392283 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c48_320_33c c49_320_33c (by decide) (by decide)
private theorem c51_320_33c : PowBounds33c 2 3 550543198726409845420360681 347354084702895683704606156 D320_33c 2135987035920910082395021703683401931865786923692172659969153021511193002890195778886948190501145 2135987035920910082395021703683401931865786923692172659969153021511193002901150047329152917183048 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c49_320_33c c50_320_33c (by decide) (by decide)
private theorem c52_320_33c : PowBounds33c 3 2 522767741723052913024237917 828567267217721441067369971 D320_33c 2135987035920910082395021705648831953208466381419789654880362884933504889502310459857223791805499 2135987035920910082395021705648831953208466381419789654880362884933504889518796628950809035609632 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c50_320_33c c51_320_33c (by decide) (by decide)
private theorem p52_2_33c : PowBounds33c 3 2 1045535483446105826048475834 1657134534435442882134739942 D320_33c 2135987035920910082395021705128111791814228240482926539940627575989967837414806600660136930594632 2135987035920910082395021705128111791814228240482926539940627575989967837447778938847307418202899 := scaled_pow_double_33c (by decide) (by decide) (by decide) c52_320_33c (by decide) (by decide)
private theorem p52_4_33c : PowBounds33c 3 2 2091070966892211652096951668 3314269068870885764269479884 D320_33c 2135987035920910082395021704086671469025751958609200310441987199938427085812277575048130251142476 2135987035920910082395021704086671469025751958609200310441987199938427085878222251422471226359011 := scaled_pow_double_33c (by decide) (by decide) (by decide) p52_2_33c (by decide) (by decide)
private theorem c53_320_33c : PowBounds33c 2 3 3864812267597295609689840565 2438425051595107335801557824 D320_33c 2135987035920910082395021705766282577442739487439625119080964259012574949455717929550065100379734 2135987035920910082395021705766282577442739487439625119080964259012574949532616874366610802278173 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c51_320_33c p52_4_33c (by decide) (by decide)
private theorem c54_320_33c : PowBounds33c 3 2 2961192793318160248825795741 4693379534815017050757210536 D320_33c 2135987035920910082395021706052101490368431416336817305724265820660308248773450464828332974977231 2135987035920910082395021706052101490368431416336817305724265820660308248866835578738463920679804 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c52_320_33c c53_320_33c (by decide) (by decide)
private theorem p54_2_33c : PowBounds33c 3 2 5922385586636320497651591482 9386759069630034101514421072 D320_33c 2135987035920910082395021705934650866134158310316981841507948241765130465645978902903444831731339 2135987035920910082395021705934650866134158310316981841507948241765130465832749130723706723136486 := scaled_pow_double_33c (by decide) (by decide) (by decide) c54_320_33c (by decide) (by decide)
private theorem p54_3_33c : PowBounds33c 3 2 8883578379954480746477387223 14080138604445051152271631608 D320_33c 2135987035920910082395021705817200241899885204297146377298088871136686376398225864247942542406720 2135987035920910082395021705817200241899885204297146377298088871136686376678381205978335379514441 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p54_2_33c c54_320_33c (by decide) (by decide)
private theorem c55_320_33c : PowBounds33c 2 3 17944950872042346761961472173 11322003431549588082278945047 D320_33c 2135987035920910082395021706118634450145558805499131511721517630850187292544792970962514483921656 2135987035920910082395021706118634450145558805499131511721517630850187292901847257509453022927817 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c53_320_33c p54_3_33c (by decide) (by decide)
private theorem p55_2_33c : PowBounds33c 2 3 35889901744084693523922944346 22644006863099176164557890094 D320_33c 2135987035920910082395021706067716785688413088641610253497207429294470858722450443558844954241364 2135987035920910082395021706067716785688413088641610253497207429294470859436559016652722032253687 := scaled_pow_double_33c (by decide) (by decide) (by decide) c55_320_33c (by decide) (by decide)
private theorem c56_320_33c : PowBounds33c 3 2 25605199656417336413383685835 40583281278899710574680154882 D320_33c 2135987035920910082395021706153936819282722850051859822173355524288040442096096003070508050686406 2135987035920910082395021706153936819282722850051859822173355524288040442903589690074516074401303 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c54_320_33c p55_2_33c (by decide) (by decide)
private theorem p56_2_33c : PowBounds33c 3 2 51210399312834672826767371670 81166562557799421149360309764 D320_33c 2135987035920910082395021706138321523962741177747066874399783597555297508594377782504750340048568 2135987035920910082395021706138321523962741177747066874399783597555297510209365156512766387478363 := scaled_pow_double_33c (by decide) (by decide) (by decide) c56_320_33c (by decide) (by decide)
private theorem p56_3_33c : PowBounds33c 3 2 76815598969252009240151057505 121749843836699131724040464646 D320_33c 2135987035920910082395021706122706228642759505442273926626325827623990925275485888325688120471103 2135987035920910082395021706122706228642759505442273926626325827623990927697966949337712191615796 := scaled_pow_succ_33c (by decide) (by decide) (by decide) p56_2_33c c56_320_33c (by decide) (by decide)
private theorem c57_320_33c : PowBounds33c 2 3 139694794708741478486001936819 88137602400801597322430002552 D320_33c 2135987035920910082395021706165480336105503822413510355042144109911318232740749516435911714543807 2135987035920910082395021706165480336105503822413510355042144109911318235520284863994874324694662 := cf_propagate_from_pow_33c (by decide) (by decide) (by decide) (by decide) (by decide) c55_320_33c p56_3_33c (by decide) (by decide)

/-- Strict Convergent `c[52]` (`522,767,741,723,052,913,024,237,917, 828,567,267,217,721,441,067,369,971`):
    `2 ^ 828,567,267,217,721,441,067,369,971 < 3 ^ 522,767,741,723,052,913,024,237,917`. -/
theorem conv_522767741723052913024237917_828567267217721441067369971 :
    2 ^ 828567267217721441067369971 < 3 ^ 522767741723052913024237917 := by
  have h := conv_strict_of_hi_33c c52_320_33c (by decide) (by decide)
  exact h

/-- Strict Convergent `c[53]` (`2,438,425,051,595,107,335,801,557,824, 3,864,812,267,597,295,609,689,840,565`):
    `3 ^ 2,438,425,051,595,107,335,801,557,824 < 2 ^ 3,864,812,267,597,295,609,689,840,565`. -/
theorem conv_2438425051595107335801557824_3864812267597295609689840565 :
    3 ^ 2438425051595107335801557824 < 2 ^ 3864812267597295609689840565 := by
  have h := conv_strict_of_hi_33c c53_320_33c (by decide) (by decide)
  exact h

/-- Strict Convergent `c[54]` (`2,961,192,793,318,160,248,825,795,741, 4,693,379,534,815,017,050,757,210,536`):
    `2 ^ 4,693,379,534,815,017,050,757,210,536 < 3 ^ 2,961,192,793,318,160,248,825,795,741`. -/
theorem conv_2961192793318160248825795741_4693379534815017050757210536 :
    2 ^ 4693379534815017050757210536 < 3 ^ 2961192793318160248825795741 := by
  have h := conv_strict_of_hi_33c c54_320_33c (by decide) (by decide)
  exact h

/-- Strict Convergent `c[55]` (`11,322,003,431,549,588,082,278,945,047, 17,944,950,872,042,346,761,961,472,173`):
    `3 ^ 11,322,003,431,549,588,082,278,945,047 < 2 ^ 17,944,950,872,042,346,761,961,472,173`. -/
theorem conv_11322003431549588082278945047_17944950872042346761961472173 :
    3 ^ 11322003431549588082278945047 < 2 ^ 17944950872042346761961472173 := by
  have h := conv_strict_of_hi_33c c55_320_33c (by decide) (by decide)
  exact h

/-- Strict Convergent `c[56]` (`25,605,199,656,417,336,413,383,685,835, 40,583,281,278,899,710,574,680,154,882`):
    `2 ^ 40,583,281,278,899,710,574,680,154,882 < 3 ^ 25,605,199,656,417,336,413,383,685,835`. -/
theorem conv_25605199656417336413383685835_40583281278899710574680154882 :
    2 ^ 40583281278899710574680154882 < 3 ^ 25605199656417336413383685835 := by
  have h := conv_strict_of_hi_33c c56_320_33c (by decide) (by decide)
  exact h

/-- Strict Convergent `c[57]` (`88,137,602,400,801,597,322,430,002,552, 139,694,794,708,741,478,486,001,936,819`):
    `3 ^ 88,137,602,400,801,597,322,430,002,552 < 2 ^ 139,694,794,708,741,478,486,001,936,819`. -/
theorem conv_88137602400801597322430002552_139694794708741478486001936819 :
    3 ^ 88137602400801597322430002552 < 2 ^ 139694794708741478486001936819 := by
  have h := conv_strict_of_hi_33c c57_320_33c (by decide) (by decide)
  exact h

/-- Exact Consecutive Convergent Bracket `(c[56], c[57])` at `1.3969 × 10²⁹`-scale. -/
theorem convergent_c56_c57_bracket :
    2 ^ 40583281278899710574680154882 < 3 ^ 25605199656417336413383685835 ∧
    3 ^ 88137602400801597322430002552 < 2 ^ 139694794708741478486001936819 :=
  ⟨conv_25605199656417336413383685835_40583281278899710574680154882,
   conv_88137602400801597322430002552_139694794708741478486001936819⟩

/-- Global `c[56]` Convergent Cycle Slope:
    every Collatz cycle `(n, p)` obeys
    `40,583,281,278,899,710,574,680,154,882 * oddSteps p n + 1 ≤ 25,605,199,656,417,336,413,383,685,835 * evenSteps p n`. -/
theorem cycle_c56_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    40583281278899710574680154882 * oddSteps p n + 1 ≤
      25605199656417336413383685835 * evenSteps p n := by
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hratio := cycle_ratio_bound n p hn hp hcyc
  exact stern_brocot_pos_gap_33c 25605199656417336413383685835 40583281278899710574680154882
    (oddSteps p n) (evenSteps p n) (by decide) hodd_pos
    conv_25605199656417336413383685835_40583281278899710574680154882 hratio

private theorem sumPopcountMul3_le_33c (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

private theorem val2_halving_iterCollatz_33c :
    ∀ (z : Nat), 1 ≤ z → iterCollatz (val2 z) z = oddPart z := by
  intro z hz
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ihm hm
  rw [val2, oddPart]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; simp [hc.2]
    have hrec := ihm (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m
          = iterCollatz (val2 (m / 2)) (collatzStep m) := by
              rw [Nat.add_comm, iterCollatz_add]
              rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := hrec
  · rfl

private theorem syracuseStep_iterCollatz_33c (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_33c (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_33c (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_33c (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

/-- Sharpened `c[56]` Kummer Runs & Carry-Deficit Law Above `2^27 = 134,217,728`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 134,217,729` satisfying:
    * **`14,978,081,622,482,374,161,296,469,047 * oddSteps p n + 1 ≤ 25,605,199,656,417,336,413,383,685,835 * sumOnesRuns (oddSteps p n) x`**
    * **`14,978,081,622,482,374,161,296,469,047 * oddSteps p n + 1 ≤ 25,605,199,656,417,336,413,383,685,835 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_runs_c56_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      14978081622482374161296469047 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * sumOnesRuns (oddSteps p n) x ∧
      14978081622482374161296469047 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx67, hsy_eq, hval_eq, _, _⟩ :=
    nontrivial_cycle_runs_c50_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_33c x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_33c (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
    refine ⟨1 + val2 (3 * x + 1) + d2, by omega, ?_⟩
    rw [iterCollatz_add, h1, hd2]
    have hsp : oddSteps p n = 1 + (oddSteps p n - 1) := by omega
    calc
      iterSyracuse (oddSteps p n - 1) (syracuseStep x)
          = iterSyracuse (oddSteps p n - 1) (iterSyracuse 1 x) := rfl
      _ = iterSyracuse (1 + (oddSteps p n - 1)) x := (iterSyracuse_add 1 (oddSteps p n - 1) x).symm
      _ = iterSyracuse (oddSteps p n) x := congrArg (fun k => iterSyracuse k x) hsp.symm
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ := hc_emb
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  have hx134 : 134217729 ≤ x :=
    nontrivial_cycle_all_ge_134217729 x d_emb (by omega) hd_pos hcol_cyc hx_nontriv 0
  have hslope := cycle_c56_even_odd_slope n p hn hp hcyc
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hmul := sumPopcountMul3_le_33c (oddSteps p n) x
  have hruns :
      14978081622482374161296469047 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * sumOnesRuns (oddSteps p n) x := by
    omega
  have hdef :
      14978081622482374161296469047 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
    omega
  exact ⟨x, hxodd, hx134, hsy_eq, hval_eq, hruns, hdef⟩

end CollatzLean
