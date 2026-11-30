import CollatzLean.StreamSieve67M
import CollatzLean.Convergent33M2075
import CollatzLean.HigherConvergentC28C33

namespace CollatzLean

/-!
# Phase 30B: Doubled Simons–de Weger `2^26` Tiers (`4,150 / 1,221 / 733 / 245`) & `192`-Bit `c[34]..c[39]` Cascade

Doubles Phase 26B (`Convergent33M2075.lean`) using `StreamSieve67M.nontrivial_cycle_all_ge_67108865`
(`67,108,866 ≤ x_min + 1`) and extends the `192`-bit binary-squaring continued-fraction cascade of
`log₂(3)` through **`c[39]`** (`4.35 × 10¹⁹`-scale):

1. **Doubled `2^26` Simons–de Weger Tiers:**
   * `simons_de_weger_4150_circuits_bound` (`m ≤ 4,150`): `p ≥ 40,328` (`A ≥ 15,601`, `S ≥ 24,727`)
   * `simons_de_weger_1221_circuits_122k_bound` (`m ≤ 1,221`): `p ≥ 122,703` (`A ≥ 47,468`, `S ≥ 75,235`)
   * `simons_de_weger_733_circuits_205k_bound` (`m ≤ 733`): `p ≥ 205,078` (`A ≥ 79,335`, `S ≥ 125,743`)
   * `simons_de_weger_245_circuits_492k_bound` (`m ≤ 245`): `p ≥ 492,531` (`A ≥ 190,537`, `S ≥ 301,994`)
2. **`192`-Bit Convergent Cascade `c[34]..c[39]` (`D = 2^192`):**
   * `conv_267118416222671843_423372672964960618` (`c[34]` lower)
   * `conv_397560349370386783_630118245525664765` (`c[35]` upper)
   * `conv_4242721909926539673_6724555128221608268` (`c[36]` lower)
   * `conv_4640282259296926456_7354673373747273033` (`c[37]` upper)
   * `conv_22803850947114245497_36143248623210700400` (`c[38]` lower)
   * `conv_27444133206411171953_43497921996957973433` (`c[39]` upper)
   * `convergent_c38_c39_bracket`, `cycle_c38_even_odd_slope`, & `nontrivial_cycle_runs_c38_bound`.
-/

set_option exponentiation.threshold 20000000

private theorem pow_le_pow_left_30b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_30b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_30b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_30b (p q A S : Nat) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_30b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_30b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := pow_lt_pow_base_30b hratio hp
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow2 hpow3)

private theorem mul_sub_ge_base_30b (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_30b (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_30b M (E * m) m (by omega)
    have hm_le := Nat.mul_le_mul_left (M ^ E) hbase
    have hL : M ^ E * (M * (M - (E * m + m))) = M ^ (E + 1) * (M - (E + 1) * m) := by
      rw [Nat.pow_succ, ← hadd, Nat.mul_assoc]
    have hMid : M ^ E * ((M - E * m) * (M - m)) = (M ^ E * (M - E * m)) * (M - m) :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hMid] at hm_le
    rw [hR] at hmul
    exact Nat.le_trans hm_le hmul

private theorem bernoulli_sq_30b (Q A : Nat) (hQ : 1 ≤ Q) (hA : A ≤ 2 * Q) :
    Q ^ A * ((Q - A / 2) * (Q - (A - A / 2))) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have hL := gen_bernoulli_sub_30b Q 1 (A / 2) (by omega)
  have hR := gen_bernoulli_sub_30b Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_30b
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
  have hpowQ := pow_le_pow_left_30b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_30b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_30b (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_30b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_30b Q A hQ hAQ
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

private theorem allEvenSteps_collatz_eq_30b (b x : Nat) (heven : AllEvenSteps b x) :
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

private theorem allOddSteps_collatz_eq_30b (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem circuits_embed_it_30b (cs : List (Nat × Nat)) (n : Nat) (hv : ValidCircuits cs n) :
    iterCollatz (totalCollatzPeriodCircuits cs) n = iterShortcut (totalStepsCircuits cs) n := by
  induction cs generalizing n with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    obtain ⟨_, _, hodd, heven, hv_rest⟩ := hv
    have ha := allOddSteps_collatz_eq_30b a n hodd
    have hb := allEvenSteps_collatz_eq_30b b (iterShortcut a n) heven
    have h1 : iterCollatz (2 * a + b) n = iterShortcut (a + b) n := by
      rw [iterCollatz_add, ha, hb, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, h1, ih (iterShortcut (a + b) n) hv_rest, ← iterShortcut_add]

private theorem totalCollatzPeriod_pos_30b (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    simp only [ValidCircuits] at hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem totalCollatzPeriod_eq_odd_add_steps_30b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => simp [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits] at ih ⊢
    omega

private theorem valid_sandwich_at_67m_30b
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 4150) (hx_pos : 1 ≤ x_min)
    (hge : 67108865 ≤ x_min) (hge_min : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (67108866 - cs.length) ≤ 3 ^ totalOddCircuits cs * 67108866 := by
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
  have hcross : (x_min + 1) * (67108866 - cs.length) ≤ 67108866 * (x_min + 1 - cs.length) := by
    have hL : (x_min + 1) * (67108866 - cs.length) + (x_min + 1) * cs.length =
        (x_min + 1) * 67108866 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ 67108866)]
    have hR : 67108866 * (x_min + 1 - cs.length) + 67108866 * cs.length =
        (x_min + 1) * 67108866 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : cs.length ≤ x_min + 1), Nat.mul_comm]
    have hm_le : 67108866 * cs.length ≤ (x_min + 1) * cs.length :=
      Nat.mul_le_mul_right cs.length (by omega)
    omega
  have h1 : (x_min + 1) * (2 ^ totalStepsCircuits cs * (67108866 - cs.length)) ≤
      (x_min + 1) * (3 ^ totalOddCircuits cs * 67108866) := by
    calc
      (x_min + 1) * (2 ^ totalStepsCircuits cs * (67108866 - cs.length))
          = 2 ^ totalStepsCircuits cs * ((x_min + 1) * (67108866 - cs.length)) := by
              rw [Nat.mul_left_comm]
      _ ≤ 2 ^ totalStepsCircuits cs * (67108866 * (x_min + 1 - cs.length)) :=
            Nat.mul_le_mul_left _ hcross
      _ = 67108866 * (2 ^ totalStepsCircuits cs * (x_min + 1 - cs.length)) := by
            rw [Nat.mul_left_comm]
      _ ≤ 67108866 * (3 ^ totalOddCircuits cs * (x_min + 1)) :=
            Nat.mul_le_mul_left 67108866 hlin_x
      _ = (x_min + 1) * (3 ^ totalOddCircuits cs * 67108866) := by
            rw [Nat.mul_comm 67108866 (3 ^ totalOddCircuits cs * (x_min + 1)),
                Nat.mul_comm (3 ^ totalOddCircuits cs) (x_min + 1), Nat.mul_assoc]
  exact ⟨hA_pos, hratio, Nat.le_of_mul_le_mul_left h1 (by omega)⟩

/-! ### Tier 1: `(665, 1054)` (`Q = 22,907`) ⇒ `m ≤ 4,150 ⇒ p ≥ 40,328` -/

private theorem conv_665_1054_30b : 2 ^ 1054 < 3 ^ 665 := by decide

private theorem conv_665_1054_ub_30b :
    3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

private theorem d1_665_4150_all_30b :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 67108866 <
        2 ^ (485 + 1054 * k) * (67108866 - 4150)))) = true := by
  decide

private theorem d2_665_4150_num_30b :
    67108866 * 22907 ^ 2 < 4 * 64349116 * 15106 ^ 2 := by
  decide

private theorem d1_665_cases_30b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 15601)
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

/-- Global Simons–de Weger `4,150`-Circuit Bound (`p ≥ 40,328`):
    every nontrivial Collatz cycle decomposing into `m ≤ 4,150` canonical circuits obeys
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
    **`40,328 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_4150_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 4150) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 4150 := by omega
  have hp_pos := totalCollatzPeriod_pos_30b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_30b cs' x_min hv', hcyc']
  have hx67 : 67108865 ≤ x_min :=
    nontrivial_cycle_all_ge_67108865 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_67m_30b cs' x_min hne' hm' hx_pos hx67 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 67108866 - 4150 ≤ 67108866 - cs.length := Nat.sub_le_sub_left hm 67108866
  have hlin' : 2 ^ totalStepsCircuits cs * (67108866 - 4150) ≤ 3 ^ totalOddCircuits cs * 67108866 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_30b 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_665_1054_30b hratio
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
          d1_665_cases_30b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv
        have hchk := List.all_eq_true.mp d1_665_4150_all_30b k (List.mem_range.mpr hk23)
        have hstrict := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_30b 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
          67108866 4150 22907 64349116 15106
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          (by clear hlin hlin' hratio hgap hD2; omega)
          conv_665_1054_ub_30b (by clear hlin hlin' hratio; omega) hlin' d2_665_4150_num_30b
    · exact hge
  have hS_ge : 24727 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 1054 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_30b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 2 & 3: `(31867, 50508)` (`Q = 137,648`) ⇒ `m ≤ 1,221 ⇒ p ≥ 122,703`, `m ≤ 733 ⇒ p ≥ 205,078` -/

private theorem conv_31867_50508_30b : 2 ^ 50508 < 3 ^ 31867 := by decide

private theorem conv_31867_50508_ub_30b :
    3 ^ 31867 * (137648 - 1) ≤ 2 ^ 50508 * 137648 := by decide

private theorem d1_31867_1221_case0_30b :
    3 ^ 15601 * 67108866 < 2 ^ 24727 * (67108866 - 1221) := by decide

private theorem d2_31867_1221_num_30b :
    67108866 * 137648 ^ 2 < 4 * 28199259 * 113914 ^ 2 := by decide

private theorem d1_31867_733_case0_30b :
    3 ^ 15601 * 67108866 < 2 ^ 24727 * (67108866 - 733) := by decide

private theorem d1_31867_733_case1_30b :
    3 ^ 47468 * 67108866 < 2 ^ 75235 * (67108866 - 733) := by decide

private theorem d2_31867_733_num_30b :
    67108866 * 137648 ^ 2 < 4 * 43750355 * 97980 ^ 2 := by decide

private theorem d1_31867_cases_lt47468_30b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 47468)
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

private theorem d1_31867_cases_lt79335_30b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 79335)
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

/-- Global Simons–de Weger `1,221`-Circuit Bound (`p ≥ 122,703`):
    every nontrivial Collatz cycle decomposing into `m ≤ 1,221` canonical circuits obeys
    **`47,468 ≤ totalOddCircuits cs`**, **`75,235 ≤ totalStepsCircuits cs`**, and
    **`122,703 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_1221_circuits_122k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 1221) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    47468 ≤ totalOddCircuits cs ∧
    75235 ≤ totalStepsCircuits cs ∧
    122703 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 1221 := by omega
  have hp_pos := totalCollatzPeriod_pos_30b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_30b cs' x_min hv', hcyc']
  have hx67 : 67108865 ≤ x_min :=
    nontrivial_cycle_all_ge_67108865 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_67m_30b cs' x_min hne' (by omega) hx_pos hx67 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 67108866 - 1221 ≤ 67108866 - cs.length := Nat.sub_le_sub_left hm 67108866
  have hlin' : 2 ^ totalStepsCircuits cs * (67108866 - 1221) ≤ 3 ^ totalOddCircuits cs * 67108866 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_30b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_31867_50508_30b hratio
  have hA_ge : 47468 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 47468 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_31867_cases_lt47468_30b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_31867_1221_case0_30b
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_30b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          67108866 1221 137648 28199259 113914
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_30b hD2' hlin' d2_31867_1221_num_30b
    · exact hge
  have hS_ge : 75235 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 47468 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_30b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-- Global Simons–de Weger `733`-Circuit Bound (`p ≥ 205,078`):
    every nontrivial Collatz cycle decomposing into `m ≤ 733` canonical circuits obeys
    **`79,335 ≤ totalOddCircuits cs`**, **`125,743 ≤ totalStepsCircuits cs`**, and
    **`205,078 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_733_circuits_205k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 733) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    79335 ≤ totalOddCircuits cs ∧
    125743 ≤ totalStepsCircuits cs ∧
    205078 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 733 := by omega
  have hp_pos := totalCollatzPeriod_pos_30b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_30b cs' x_min hv', hcyc']
  have hx67 : 67108865 ≤ x_min :=
    nontrivial_cycle_all_ge_67108865 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_67m_30b cs' x_min hne' (by omega) hx_pos hx67 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 67108866 - 733 ≤ 67108866 - cs.length := Nat.sub_le_sub_left hm 67108866
  have hlin' : 2 ^ totalStepsCircuits cs * (67108866 - 733) ≤ 3 ^ totalOddCircuits cs * 67108866 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_30b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_31867_50508_30b hratio
  have hA_ge : 79335 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 79335 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · rcases d1_31867_cases_lt79335_30b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm with
            ⟨hA_eq, hS_eq⟩ | ⟨hA_eq, hS_eq⟩
        · have hstrict := d1_31867_733_case0_30b
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
        · have hstrict := d1_31867_733_case1_30b
          rw [← hA_eq, ← hS_eq] at hstrict
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_30b 31867 50508 (totalOddCircuits cs) (totalStepsCircuits cs)
          67108866 733 137648 43750355 97980
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_31867_50508_ub_30b hD2' hlin' d2_31867_733_num_30b
    · exact hge
  have hS_ge : 125743 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 50508 * 79335 + 1 ≤ 31867 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 50508 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_30b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### Tier 4: `(111202, 176251)` (`Q = 274,887`) ⇒ `m ≤ 245 ⇒ p ≥ 492,531` -/

private theorem conv_111202_176251_30b : 2 ^ 176251 < 3 ^ 111202 := by decide

private theorem conv_111202_176251_ub_30b :
    3 ^ 111202 * (274887 - 1) ≤ 2 ^ 176251 * 274887 := by decide

private theorem d1_111202_245_case0_30b :
    3 ^ 79335 * 67108866 < 2 ^ 125743 * (67108866 - 245) := by decide

private theorem d2_111202_245_num_30b :
    67108866 * 274887 ^ 2 < 4 * 39864376 * 179618 ^ 2 := by decide

private theorem d1_111202_cases_30b (A S : Nat) (_hA1 : 1 ≤ A) (hA_lt : A < 190537)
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

/-- Global Simons–de Weger `245`-Circuit Bound (`p ≥ 492,531`):
    every nontrivial Collatz cycle decomposing into `m ≤ 245` canonical circuits obeys
    **`190,537 ≤ totalOddCircuits cs`**, **`301,994 ≤ totalStepsCircuits cs`**, and
    **`492,531 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_245_circuits_492k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm : cs.length ≤ 245) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    190537 ≤ totalOddCircuits cs ∧
    301994 ≤ totalStepsCircuits cs ∧
    492531 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm' : cs'.length ≤ 245 := by omega
  have hp_pos := totalCollatzPeriod_pos_30b cs' x_min hne' hv'
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_30b cs' x_min hv', hcyc']
  have hx67 : 67108865 ≤ x_min :=
    nontrivial_cycle_all_ge_67108865 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv 0
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_67m_30b cs' x_min hne' (by omega) hx_pos hx67 hge' hv' hcyc' hx_nontriv
  rw [hodd'] at hA_pos
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin
  have hm_sub : 67108866 - 245 ≤ 67108866 - cs.length := Nat.sub_le_sub_left hm 67108866
  have hlin' : 2 ^ totalStepsCircuits cs * (67108866 - 245) ≤ 3 ^ totalOddCircuits cs * 67108866 :=
    Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm_sub) hlin
  have hgap := stern_brocot_pos_gap_30b 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
    (by decide) hA_pos conv_111202_176251_30b hratio
  have hA_ge : 190537 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 190537 with hlt | hge
    · exfalso
      rcases Nat.eq_or_lt_of_le hgap with hdiv_symm | hD2'
      · obtain ⟨hA_eq, hS_eq⟩ :=
          d1_111202_cases_30b (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt hdiv_symm.symm
        have hstrict := d1_111202_245_case0_30b
        rw [← hA_eq, ← hS_eq] at hstrict
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin' hstrict)
      · exact sb_two_sided_d2_contra_30b 111202 176251 (totalOddCircuits cs) (totalStepsCircuits cs)
          67108866 245 274887 39864376 179618
          (by decide) (by decide) hA_pos (by decide) (by decide)
          (by decide) (by decide) (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          (by clear hlin hlin' hratio hgap hD2'; omega)
          conv_111202_176251_ub_30b hD2' hlin' d2_111202_245_num_30b
    · exact hge
  have hS_ge : 301994 ≤ totalStepsCircuits cs := by
    clear hlin hlin' hratio
    have hmul : 176251 * 190537 + 1 ≤ 111202 * totalStepsCircuits cs := by
      have hm2 := Nat.mul_le_mul_left 176251 hA_ge
      omega
    omega
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_30b cs
  exact ⟨hA_ge, hS_ge, by omega⟩

/-! ### `192`-Bit Continued-Fraction Cascade `c[34]..c[39]` (`4.35 × 10¹⁹`-Scale) -/

private def ScaledBounds30b (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds30b (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds30b (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_30b {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds30b B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds30b B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds30b ScaledBounds30b at hP ⊢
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

private theorem scaled_pow_succ_30b {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds30b B2 B1 p q D Plo Phi)
    (h1 : PowBounds30b B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds30b B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds30b ScaledBounds30b at hP h1 ⊢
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

private theorem cf_propagate_from_pow_30b
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds30b B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds30b B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds30b B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds30b ScaledBounds30b at h0 ha ⊢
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

private theorem conv_strict_of_hi_30b {B1 B2 p q D lo hi : Nat}
    (hconv : PowBounds30b B1 B2 p q D lo hi) (hB1 : 1 ≤ B1) (hhi : hi < D) :
    B2 ^ q < B1 ^ p :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hconv.2 (Nat.mul_lt_mul_of_pos_left hhi (one_le_pow_pos B1 p hB1)))

private abbrev D192_30b : Nat := 6277101735386680763835789423207666416102355444464034512896

private theorem c10_192_30b : PowBounds30b 3 2 31867 50508 D192_30b 6277056132823468234257555454114037193669625961696883098180 6277056132823468234257555454114037193669625961696883098181 := ⟨by decide, by decide⟩
private theorem c11_192_30b : PowBounds30b 2 3 125743 79335 D192_30b 6277078731604321944635455836499166366429249289670239477497 6277078731604321944635455836499166366429249289670239477498 := ⟨by decide, by decide⟩
private theorem c12_192_30b : PowBounds30b 3 2 111202 176251 D192_30b 6277079136523008682275768059444643879411130794288291618349 6277079136523008682275768059444643879411130794288291618352 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c10_192_30b c11_192_30b (by decide) (by decide)
private theorem c13_192_30b : PowBounds30b 2 3 301994 190537 D192_30b 6277101330466536229981531269702750389115862804930337776516 6277101330466536229981531269702750389115862804930337776521 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c11_192_30b c12_192_30b (by decide) (by decide)
private theorem p13_2_30b : PowBounds30b 2 3 603988 381074 D192_30b 6277100925546417816513776493010071618205601549129343517062 6277100925546417816513776493010071618205601549129343517073 := scaled_pow_double_30b (by decide) (by decide) (by decide) c13_192_30b (by decide) (by decide)
private theorem p13_3_30b : PowBounds30b 2 3 905982 571611 D192_30b 6277100520626325523430840132279210505558865509176879982623 6277100520626325523430840132279210505558865509176879982640 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p13_2_30b c13_192_30b (by decide) (by decide)
private theorem p13_6_30b : PowBounds30b 2 3 1811964 1143222 D192_30b 6277099305866205366474091938983726295348773771623463948725 6277099305866205366474091938983726295348773771623463948760 := scaled_pow_double_30b (by decide) (by decide) (by decide) p13_3_30b (by decide) (by decide)
private theorem p13_12_30b : PowBounds30b 2 3 3623928 2286444 D192_30b 6277096876346670302723223117466859466785283807900763275069 6277096876346670302723223117466859466785283807900763275140 := scaled_pow_double_30b (by decide) (by decide) (by decide) p13_6_30b (by decide) (by decide)
private theorem p13_13_30b : PowBounds30b 2 3 3925922 2476981 D192_30b 6277096471426839213395798093493468495447754044234855457675 6277096471426839213395798093493468495447754044234855457752 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p13_12_30b c13_192_30b (by decide) (by decide)
private theorem p13_26_30b : PowBounds30b 2 3 7851844 4953962 D192_30b 6277091207471412004857778309920110094371475839101857778470 6277091207471412004857778309920110094371475839101857778625 := scaled_pow_double_30b (by decide) (by decide) (by decide) p13_13_30b (by decide) (by decide)
private theorem p13_27_30b : PowBounds30b 2 3 8153838 5144499 D192_30b 6277090802551946600504995959747682994302285097727913397762 6277090802551946600504995959747682994302285097727913397923 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p13_26_30b c13_192_30b (by decide) (by decide)
private theorem p13_54_30b : PowBounds30b 2 3 16307676 10288998 D192_30b 6277079869736254166998446792571460751833993582908621133801 6277079869736254166998446792571460751833993582908621134124 := scaled_pow_double_30b (by decide) (by decide) (by decide) p13_27_30b (by decide) (by decide)
private theorem p13_55_30b : PowBounds30b 2 3 16609670 10479535 D192_30b 6277079464817520131604194705986273077284828893841252028146 6277079464817520131604194705986273077284828893841252028475 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p13_54_30b c13_192_30b (by decide) (by decide)
private theorem c14_192_30b : PowBounds30b 3 2 10590737 16785921 D192_30b 6277101407091004552190226684077469088696272398135810627911 6277101407091004552190226684077469088696272398135810628244 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c12_192_30b p13_55_30b (by decide) (by decide)
private theorem c15_192_30b : PowBounds30b 2 3 17087915 10781274 D192_30b 6277101658762208434127451931978814547176227514659378886917 6277101658762208434127451931978814547176227514659378887256 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c13_192_30b c14_192_30b (by decide) (by decide)
private theorem p15_2_30b : PowBounds30b 2 3 34175830 21562548 D192_30b 6277101582137737039772723050783970578574284757422324122274 6277101582137737039772723050783970578574284757422324122953 := scaled_pow_double_30b (by decide) (by decide) (by decide) c15_192_30b (by decide) (by decide)
private theorem p15_4_30b : PowBounds30b 2 3 68351660 43125096 D192_30b 6277101428888797057124045447115147314026778721019665021682 6277101428888797057124045447115147314026778721019665023041 := scaled_pow_double_30b (by decide) (by decide) (by decide) p15_2_30b (by decide) (by decide)
private theorem c16_192_30b : PowBounds30b 3 2 53715833 85137581 D192_30b 6277101713588887194560833604027585583740931389300968050083 6277101713588887194560833604027585583740931389300968051776 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c14_192_30b p15_4_30b (by decide) (by decide)
private theorem p16_2_30b : PowBounds30b 3 2 107431666 170275162 D192_30b 6277101691791093700980652940416160619230813128949131792537 6277101691791093700980652940416160619230813128949131795924 := scaled_pow_double_30b (by decide) (by decide) (by decide) c16_192_30b (by decide) (by decide)
private theorem p16_3_30b : PowBounds30b 3 2 161147499 255412743 D192_30b 6277101669993300283095247169516558437943580294473084942763 6277101669993300283095247169516558437943580294473084947844 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p16_2_30b c16_192_30b (by decide) (by decide)
private theorem c17_192_30b : PowBounds30b 2 3 272500658 171928773 D192_30b 6277101724155588797865099998920400978654035643231278145956 6277101724155588797865099998920400978654035643231278151377 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c15_192_30b p16_3_30b (by decide) (by decide)
private theorem c18_192_30b : PowBounds30b 3 2 225644606 357638239 D192_30b 6277101724819979141625409554481561620424385109182805170219 6277101724819979141625409554481561620424385109182805177334 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c16_192_30b c17_192_30b (by decide) (by decide)
private theorem c19_192_30b : PowBounds30b 2 3 630138897 397573379 D192_30b 6277101734722290418957063306794241870232477823517507731268 6277101734722290418957063306794241870232477823517507743805 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c17_192_30b c18_192_30b (by decide) (by decide)
private theorem p19_2_30b : PowBounds30b 2 3 1260277794 795146758 D192_30b 6277101734057900074148658582159387996328397876265233034157 6277101734057900074148658582159387996328397876265233059232 := scaled_pow_double_30b (by decide) (by decide) (by decide) c19_192_30b (by decide) (by decide)
private theorem p19_3_30b : PowBounds30b 2 3 1890416691 1192720137 D192_30b 6277101733393509729410575249295661732973294628496872125464 6277101733393509729410575249295661732973294628496872163077 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p19_2_30b c19_192_30b (by decide) (by decide)
private theorem p19_6_30b : PowBounds30b 2 3 3780833382 2385440274 D192_30b 6277101731400338695618253601256817992045452333765277256367 6277101731400338695618253601256817992045452333765277331594 := scaled_pow_double_30b (by decide) (by decide) (by decide) p19_3_30b (by decide) (by decide)
private theorem p19_7_30b : PowBounds30b 2 3 4410972279 2783013653 D192_30b 6277101730735948351161455835403171556733802133526455639445 6277101730735948351161455835403171556733802133526455727210 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p19_6_30b c19_192_30b (by decide) (by decide)
private theorem p19_14_30b : PowBounds30b 2 3 8821944558 5566027306 D192_30b 6277101726085215941932870442560379567877409829170344240823 6277101726085215941932870442560379567877409829170344416354 := scaled_pow_double_30b (by decide) (by decide) (by decide) p19_7_30b (by decide) (by decide)
private theorem p19_15_30b : PowBounds30b 2 3 9452083455 5963600685 D192_30b 6277101725420825598038643810369625840884750035632119744669 6277101725420825598038643810369625840884750035632119932738 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p19_14_30b c19_192_30b (by decide) (by decide)
private theorem c20_192_30b : PowBounds30b 3 2 6189245291 9809721694 D192_30b 6277101734785834306468619892183480402511933755996283100431 6277101734785834306468619892183480402511933755996283295616 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c18_192_30b p19_15_30b (by decide) (by decide)
private theorem c21_192_30b : PowBounds30b 2 3 10439860591 6586818670 D192_30b 6277101735323136876318150393832045791021288563884036066617 6277101735323136876318150393832045791021288563884036274340 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c19_192_30b c20_192_30b (by decide) (by decide)
private theorem p21_2_30b : PowBounds30b 2 3 20879721182 13173637340 D192_30b 6277101735259592988801154627193125995263397185869933112196 6277101735259592988801154627193125995263397185869933527643 := scaled_pow_double_30b (by decide) (by decide) (by decide) c21_192_30b (by decide) (by decide)
private theorem p21_4_30b : PowBounds30b 2 3 41759442364 26347274680 D192_30b 6277101735132505213769092882125362844399950157801883383564 6277101735132505213769092882125362844399950157801884214459 := scaled_pow_double_30b (by decide) (by decide) (by decide) p21_2_30b (by decide) (by decide)
private theorem p21_8_30b : PowBounds30b 2 3 83518884728 52694549360 D192_30b 6277101734878329663712688544829959974062067246867283188630 6277101734878329663712688544829959974062067246867284850421 := scaled_pow_double_30b (by decide) (by decide) (by decide) p21_4_30b (by decide) (by decide)
private theorem p21_9_30b : PowBounds30b 2 3 93958745319 59281368030 D192_30b 6277101734814785776200195617347763652346072158734874878563 6277101734814785776200195617347763652346072158734876748078 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p21_8_30b c21_192_30b (by decide) (by decide)
private theorem c22_192_30b : PowBounds30b 3 2 65470613321 103768467013 D192_30b 6277101735357729294101575983836468163981144373557745508355 6277101735357729294101575983836468163981144373557747573056 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c20_192_30b p21_9_30b (by decide) (by decide)
private theorem p22_2_30b : PowBounds30b 3 2 130941226642 207536934026 D192_30b 6277101735328777824367496075453790594635375001030557612993 6277101735328777824367496075453790594635375001030561742396 := scaled_pow_double_30b (by decide) (by decide) (by decide) c22_192_30b (by decide) (by decide)
private theorem c23_192_30b : PowBounds30b 2 3 217976794617 137528045312 D192_30b 6277101735381039815786391706827331238524118135679679503798 6277101735381039815786391706827331238524118135679683840925 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c21_192_30b p22_2_30b (by decide) (by decide)
private theorem p23_2_30b : PowBounds30b 2 3 435953589234 275056090624 D192_30b 6277101735375398867736999059712436928253067749740698377388 6277101735375398867736999059712436928253067749740707051643 := scaled_pow_double_30b (by decide) (by decide) (by decide) c23_192_30b (by decide) (by decide)
private theorem p23_4_30b : PowBounds30b 2 3 871907178468 550112181248 D192_30b 6277101735364116971638228973278970891410447425904109634684 6277101735364116971638228973278970891410447425904126983195 := scaled_pow_double_30b (by decide) (by decide) (by decide) p23_2_30b (by decide) (by decide)
private theorem p23_5_30b : PowBounds30b 2 3 1089883973085 687640226560 D192_30b 6277101735358476023588851533960399155727837327769362550188 6277101735358476023588851533960399155727837327769384235827 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p23_4_30b c23_192_30b (by decide) (by decide)
private theorem c24_192_30b : PowBounds30b 3 2 753110839881 1193652440098 D192_30b 6277101735385934034348510517823280635307607811533042818672 6277101735385934034348510517823280635307607811533066569013 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c22_192_30b p23_5_30b (by decide) (by decide)
private theorem p24_2_30b : PowBounds30b 3 2 1506221679762 2387304880196 D192_30b 6277101735385187304861231701270484763015028376627090378311 6277101735385187304861231701270484763015028376627137878994 := scaled_pow_double_30b (by decide) (by decide) (by decide) c24_192_30b (by decide) (by decide)
private theorem p24_3_30b : PowBounds30b 3 2 2259332519643 3580957320294 D192_30b 6277101735384440575373952973549278799214049656473985241714 6277101735384440575373952973549278799214049656474056492739 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p24_2_30b c24_192_30b (by decide) (by decide)
private theorem p24_6_30b : PowBounds30b 3 2 4518665039286 7161914640588 D192_30b 6277101735382200386912117323375200358655042951809853010270 6277101735382200386912117323375200358655042951809995512321 := scaled_pow_double_30b (by decide) (by decide) (by decide) p24_3_30b (by decide) (by decide)
private theorem p24_7_30b : PowBounds30b 3 2 5271775879167 8355567080686 D192_30b 6277101735381453657424838950980354028714792257946242730076 6277101735381453657424838950980354028714792257946408982469 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p24_6_30b c24_192_30b (by decide) (by decide)
private theorem c25_192_30b : PowBounds30b 2 3 8573543875303 5409303924479 D192_30b 6277101735386266922197341834437912427690623586759257804071 6277101735386266922197341834437912427690623586759428393592 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c23_192_30b p24_7_30b (by decide) (by decide)
private theorem c26_192_30b : PowBounds30b 3 2 6162414764360 9767196315401 D192_30b 6277101735386347875986958084646145981939510511692808730685 6277101735386347875986958084646145981939510511693003070548 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c24_192_30b c25_192_30b (by decide) (by decide)
private theorem c27_192_30b : PowBounds30b 2 3 18340740190704 11571718688839 D192_30b 6277101735386599810046173168706283887036090373291787551821 6277101735386599810046173168706283887036090373292152481206 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c25_192_30b c26_192_30b (by decide) (by decide)
private theorem p27_2_30b : PowBounds30b 2 3 36681480381408 23143437377678 D192_30b 6277101735386518856256556915248936699358009246685320511971 6277101735386518856256556915248936699358009246686050370742 := scaled_pow_double_30b (by decide) (by decide) (by decide) c27_192_30b (by decide) (by decide)
private theorem p27_4_30b : PowBounds30b 2 3 73362960762816 46286874755356 D192_30b 6277101735386356948677324411466348348166344968799451770744 6277101735386356948677324411466348348166344968800911488287 := scaled_pow_double_30b (by decide) (by decide) (by decide) p27_2_30b (by decide) (by decide)
private theorem c28_192_30b : PowBounds30b 3 2 52449289519716 83130157078217 D192_30b 6277101735386671691145423095919433612816613275132607095063 6277101735386671691145423095919433612816613275134261152470 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c26_192_30b p27_4_30b (by decide) (by decide)
private theorem p28_2_30b : PowBounds30b 3 2 104898579039432 166260314156434 D192_30b 6277101735386662618455056768644314140165487195999565092122 6277101735386662618455056768644314140165487196002873206937 := scaled_pow_double_30b (by decide) (by decide) (by decide) c28_192_30b (by decide) (by decide)
private theorem p28_4_30b : PowBounds30b 3 2 209797158078864 332520628312868 D192_30b 6277101735386644473074324114133415186767083232514547622324 6277101735386644473074324114133415186767083232521163851955 := scaled_pow_double_30b (by decide) (by decide) (by decide) p28_2_30b (by decide) (by decide)
private theorem p28_8_30b : PowBounds30b 3 2 419594316157728 665041256625736 D192_30b 6277101735386608182312858805268977247585667553970150866897 6277101735386608182312858805268977247585667553983383326160 := scaled_pow_double_30b (by decide) (by decide) (by decide) p28_4_30b (by decide) (by decide)
private theorem c29_192_30b : PowBounds30b 2 3 683381996816440 431166034846567 D192_30b 6277101735386672391569103786548165342050369628662975662983 6277101735386672391569103786548165342050369628676573051632 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c27_192_30b p28_8_30b (by decide) (by decide)
private theorem c30_192_30b : PowBounds30b 3 2 483615324366283 766512153894657 D192_30b 6277101735386680063412108732578000476448745838894326778304 6277101735386680063412108732578000476448745838909578224361 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c28_192_30b c29_192_30b (by decide) (by decide)
private theorem p30_2_30b : PowBounds30b 3 2 967230648732566 1533024307789314 D192_30b 6277101735386679362988428041948412692822097932347096699107 6277101735386679362988428041948412692822097932377599591222 := scaled_pow_double_30b (by decide) (by decide) (by decide) c30_192_30b (by decide) (by decide)
private theorem p30_4_30b : PowBounds30b 3 2 1934461297465132 3066048615578628 D192_30b 6277101735386677962141066660689471593649687216285185680332 6277101735386677962141066660689471593649687216346191464563 := scaled_pow_double_30b (by decide) (by decide) (by decide) p30_2_30b (by decide) (by decide)
private theorem p30_5_30b : PowBounds30b 3 2 2418076621831415 3832560769473285 D192_30b 6277101735386677261717385970060118278103924406753062827470 6277101735386677261717385970060118278103924406829320057759 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p30_4_30b c30_192_30b (by decide) (by decide)
private theorem p30_10_30b : PowBounds30b 3 2 4836153243662830 7665121538946570 D192_30b 6277101735386673759598982516914524040779535843731936862722 6277101735386673759598982516914524040779535843884451323301 := scaled_pow_double_30b (by decide) (by decide) (by decide) p30_5_30b (by decide) (by decide)
private theorem p30_11_30b : PowBounds30b 3 2 5319768568029113 8431633692841227 D192_30b 6277101735386673059175301826285639661395543227994562633190 6277101735386673059175301826285639661395543228162328539827 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p30_10_30b c30_192_30b (by decide) (by decide)
private theorem c31_192_30b : PowBounds30b 2 3 9115015689657667 5750934602875680 D192_30b 6277101735386680096229591383469372661401161648576524707713 6277101735386680096229591383469372661401161648757888003000 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c29_192_30b p30_11_30b (by decide) (by decide)
private theorem c32_192_30b : PowBounds30b 3 2 6234549927241963 9881527843552324 D192_30b 6277101735386680731018306772316290740820206999317635327067 6277101735386680731018306772316290740820206999514250068412 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c30_192_30b c31_192_30b (by decide) (by decide)
private theorem p32_2_30b : PowBounds30b 3 2 12469099854483926 19763055687104648 D192_30b 6277101735386680698200824121424915237112013054561707546695 6277101735386680698200824121424915237112013054954937029386 := scaled_pow_double_30b (by decide) (by decide) (by decide) c32_192_30b (by decide) (by decide)
private theorem p32_4_30b : PowBounds30b 3 2 24938199708967852 39526111374209296 D192_30b 6277101735386680632565858819642164744417488666221262614282 6277101735386680632565858819642164744417488667007721579665 := scaled_pow_double_30b (by decide) (by decide) (by decide) p32_2_30b (by decide) (by decide)
private theorem p32_5_30b : PowBounds30b 3 2 31172749636209815 49407639217761620 D192_30b 6277101735386680599748376168750789755431158222636743668220 6277101735386680599748376168750789755431158223619817374949 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p32_4_30b c32_192_30b (by decide) (by decide)
private theorem p32_10_30b : PowBounds30b 3 2 62345499272419630 98815278435523240 D192_30b 6277101735386680435660962914293917384108823510571148258942 6277101735386680435660962914293917384108823512537295672401 := scaled_pow_double_30b (by decide) (by decide) (by decide) p32_5_30b (by decide) (by decide)
private theorem p32_20_30b : PowBounds30b 3 2 124690998544839260 197630556871046480 D192_30b 6277101735386680107486136405380185509510741615724595241404 6277101735386680107486136405380185509510741619656890068323 := scaled_pow_double_30b (by decide) (by decide) (by decide) p32_10_30b (by decide) (by decide)
private theorem c33_192_30b : PowBounds30b 2 3 206745572560704147 130441933147714940 D192_30b 6277101735386680752579244401296852390979922923911998860713 6277101735386680752579244401296852390979922928025656982920 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c31_192_30b p32_20_30b (by decide) (by decide)
private theorem p33_2_30b : PowBounds30b 2 3 413491145121408294 260883866295429880 D192_30b 6277101735386680741322699379386038386043527076302237342536 6277101735386680741322699379386038386043527084529553586951 := scaled_pow_double_30b (by decide) (by decide) (by decide) c33_192_30b (by decide) (by decide)
private theorem c34_192_30b : PowBounds30b 3 2 267118416222671843 423372672964960618 D192_30b 6277101735386680753531396816137918733921896796074039742177 6277101735386680753531396816137918733921896804497970727938 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c32_192_30b p33_2_30b (by decide) (by decide)
private theorem c35_192_30b : PowBounds30b 2 3 630118245525664765 397560349370386783 D192_30b 6277101735386680762883637008366600071597342964554246750110 6277101735386680762883637008366600071597342977091835858079 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c33_192_30b c34_192_30b (by decide) (by decide)
private theorem p35_2_30b : PowBounds30b 2 3 1260236491051329530 795120698740773566 D192_30b 6277101735386680761931484593525533727236759276673878956824 6277101735386680761931484593525533727236759301749057172763 := scaled_pow_double_30b (by decide) (by decide) (by decide) c35_192_30b (by decide) (by decide)
private theorem p35_4_30b : PowBounds30b 2 3 2520472982102659060 1590241397481547132 D192_30b 6277101735386680760027179763843401038948878277001403278666 6277101735386680760027179763843401038948878327151759710545 := scaled_pow_double_30b (by decide) (by decide) (by decide) p35_2_30b (by decide) (by decide)
private theorem p35_5_30b : PowBounds30b 2 3 3150591227628323825 1987801746851933915 D192_30b 6277101735386680759075027349002334695021580965209295393750 6277101735386680759075027349002334695021581027897240933599 := scaled_pow_succ_30b (by decide) (by decide) (by decide) p35_4_30b c35_192_30b (by decide) (by decide)
private theorem p35_10_30b : PowBounds30b 2 3 6301182455256647650 3975603493703867830 D192_30b 6277101735386680754314265274797002977551526286690055509923 6277101735386680754314265274797002977551526412065946589622 := scaled_pow_double_30b (by decide) (by decide) (by decide) p35_5_30b (by decide) (by decide)
private theorem c36_192_30b : PowBounds30b 3 2 4242721909926539673 6724555128221608268 D192_30b 6277101735386680763052920964548582171285219038175965649044 6277101735386680763052920964548582171285219171975787714505 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c34_192_30b p35_10_30b (by decide) (by decide)
private theorem c37_192_30b : PowBounds30b 2 3 7354673373747273033 4640282259296926456 D192_30b 6277101735386680763666505467025684316393366456743778766528 6277101735386680763666505467025684316393366603081189939959 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c35_192_30b c36_192_30b (by decide) (by decide)
private theorem p37_2_30b : PowBounds30b 2 3 14709346747494546066 9280564518593852912 D192_30b 6277101735386680763497221510843702216688942801724612005969 6277101735386680763497221510843702216688943094399434352832 := scaled_pow_double_30b (by decide) (by decide) (by decide) c37_192_30b (by decide) (by decide)
private theorem p37_4_30b : PowBounds30b 2 3 29418693494989092132 18561129037187705824 D192_30b 6277101735386680763158653598479738017293791489789545442281 6277101735386680763158653598479738017293792075139190136008 := scaled_pow_double_30b (by decide) (by decide) (by decide) p37_2_30b (by decide) (by decide)
private theorem c38_192_30b : PowBounds30b 3 2 22803850947114245497 36143248623210700400 D192_30b 6277101735386680763730056789276510570082376609523374670997 6277101735386680763730056789276510570082377328672841430186 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c36_192_30b p37_4_30b (by decide) (by decide)
private theorem c39_192_30b : PowBounds30b 2 3 43497921996957973433 27444133206411171953 D192_30b 6277101735386680763772238100956840162412274102599219947435 6277101735386680763772238100956840162412274968086097880056 := cf_propagate_from_pow_30b (by decide) (by decide) (by decide) (by decide) (by decide) c37_192_30b c38_192_30b (by decide) (by decide)

/-- Strict Convergent `c[34]` (`267,118,416,222,671,843, 423,372,672,964,960,618`):
    `2 ^ 423,372,672,964,960,618 < 3 ^ 267,118,416,222,671,843`. -/
theorem conv_267118416222671843_423372672964960618 :
    2 ^ 423372672964960618 < 3 ^ 267118416222671843 := by
  have h := conv_strict_of_hi_30b c34_192_30b (by decide) (by decide)
  exact h

/-- Strict Convergent `c[35]` (`397,560,349,370,386,783, 630,118,245,525,664,765`):
    `3 ^ 397,560,349,370,386,783 < 2 ^ 630,118,245,525,664,765`. -/
theorem conv_397560349370386783_630118245525664765 :
    3 ^ 397560349370386783 < 2 ^ 630118245525664765 := by
  have h := conv_strict_of_hi_30b c35_192_30b (by decide) (by decide)
  exact h

/-- Strict Convergent `c[36]` (`4,242,721,909,926,539,673, 6,724,555,128,221,608,268`):
    `2 ^ 6,724,555,128,221,608,268 < 3 ^ 4,242,721,909,926,539,673`. -/
theorem conv_4242721909926539673_6724555128221608268 :
    2 ^ 6724555128221608268 < 3 ^ 4242721909926539673 := by
  have h := conv_strict_of_hi_30b c36_192_30b (by decide) (by decide)
  exact h

/-- Strict Convergent `c[37]` (`4,640,282,259,296,926,456, 7,354,673,373,747,273,033`):
    `3 ^ 4,640,282,259,296,926,456 < 2 ^ 7,354,673,373,747,273,033`. -/
theorem conv_4640282259296926456_7354673373747273033 :
    3 ^ 4640282259296926456 < 2 ^ 7354673373747273033 := by
  have h := conv_strict_of_hi_30b c37_192_30b (by decide) (by decide)
  exact h

/-- Strict Convergent `c[38]` (`22,803,850,947,114,245,497, 36,143,248,623,210,700,400`):
    `2 ^ 36,143,248,623,210,700,400 < 3 ^ 22,803,850,947,114,245,497`. -/
theorem conv_22803850947114245497_36143248623210700400 :
    2 ^ 36143248623210700400 < 3 ^ 22803850947114245497 := by
  have h := conv_strict_of_hi_30b c38_192_30b (by decide) (by decide)
  exact h

/-- Strict Convergent `c[39]` (`27,444,133,206,411,171,953, 43,497,921,996,957,973,433`):
    `3 ^ 27,444,133,206,411,171,953 < 2 ^ 43,497,921,996,957,973,433`. -/
theorem conv_27444133206411171953_43497921996957973433 :
    3 ^ 27444133206411171953 < 2 ^ 43497921996957973433 := by
  have h := conv_strict_of_hi_30b c39_192_30b (by decide) (by decide)
  exact h

/-- Exact Consecutive Convergent Bracket `(c[38], c[39])` at `4.35 × 10¹⁹`-scale. -/
theorem convergent_c38_c39_bracket :
    2 ^ 36143248623210700400 < 3 ^ 22803850947114245497 ∧
    3 ^ 27444133206411171953 < 2 ^ 43497921996957973433 :=
  ⟨conv_22803850947114245497_36143248623210700400,
   conv_27444133206411171953_43497921996957973433⟩

/-- Global `c[38]` Convergent Cycle Slope:
    every Collatz cycle `(n, p)` obeys
    `36,143,248,623,210,700,400 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * evenSteps p n`. -/
theorem cycle_c38_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    36143248623210700400 * oddSteps p n + 1 ≤ 22803850947114245497 * evenSteps p n := by
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hratio := cycle_ratio_bound n p hn hp hcyc
  exact stern_brocot_pos_gap_30b 22803850947114245497 36143248623210700400
    (oddSteps p n) (evenSteps p n) (by decide) hodd_pos
    conv_22803850947114245497_36143248623210700400 hratio

private theorem sumPopcountMul3_le_30b (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

private theorem val2_halving_iterCollatz_30b :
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

private theorem syracuseStep_iterCollatz_30b (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_30b (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_30b (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_30b (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

/-- Sharpened `c[38]` Kummer Runs & Carry-Deficit Law Above `2^26 = 67,108,864`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
    * **`13,339,397,676,096,454,903 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * sumOnesRuns (oddSteps p n) x`**
    * **`13,339,397,676,096,454,903 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_runs_c38_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * sumOnesRuns (oddSteps p n) x ∧
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, _, _⟩ :=
    nontrivial_cycle_runs_c32_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_30b x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_30b (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hx67 : 67108865 ≤ x :=
    nontrivial_cycle_all_ge_67108865 x d_emb (by omega) hd_pos hcol_cyc hx_nontriv 0
  have hslope := cycle_c38_even_odd_slope n p hn hp hcyc
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hmul := sumPopcountMul3_le_30b (oddSteps p n) x
  have hruns :
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * sumOnesRuns (oddSteps p n) x := by
    omega
  have hdef :
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
    omega
  exact ⟨x, hxodd, hx67, hsy_eq, hval_eq, hruns, hdef⟩

end CollatzLean
