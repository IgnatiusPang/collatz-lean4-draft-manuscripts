import CollatzLean.VertexTelescoping860M
import CollatzLean.SuperConvergentOctillion

namespace CollatzLean

/-!
# Phase 21B: Unimodular Convergent Escalation (`m ≤ 518 ⇒ 40k`, `m ≤ 152 ⇒ 122k`) & `2^300` Bootstrap

Combines `Sieve8MB.lean` (`M = 8,388,609`, i.e., `x_min + 1 ≥ 8,388,610`) and
`SuperConvergentOctillion.lean` (`2^145` / `2.249 × 10²⁷` octillion bound) with two-sided
Stern–Brocot and `128`-bit unimodular CF propagation:

1. **`simons_de_weger_518_circuits_bound`:**
   Pushes the `40,328` (`15,601 ≤ A`, `24,727 ≤ S`) ceiling at `2^23` from `m ≤ 375` (`Convergent8M.lean`)
   all the way up to **`m ≤ 518`** circuits.
2. **`simons_de_weger_152_circuits_122k_bound`:**
   Uses stage-`9` (`(665, 1054)` → `(15601, 24727)`, `a_{10} = 2`) `128`-bit unimodular advance to
   prove that every nontrivial cycle with **`m ≤ 152`** circuits satisfies
   **`47,468 ≤ A`**, **`75,235 ≤ S`**, and **`122,703 ≤ p`**!
3. **`m_circuit_bootstrap_18_two_pow_300`:**
   Lifts the `m ≤ 18` vertex lower bound from `2 ^ 145` (`SuperConvergentOctillion.lean`) up to
   **`2 ^ 300 ≤ x_min + 1`**, unlocking Phase 21C's `640`-bit Eddington-scale CF cascade.
-/

private theorem pow_le_pow_left_21b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_21b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_21b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem le_div_of_mul_le_21b {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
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

private theorem stern_brocot_pos_gap_21b (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_21b (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_21b hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_21b hratio hp
    omega

private theorem mul_sub_ge_base_21b (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_21b (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_21b M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem bernoulli_sq_21b (Q A : Nat) (hQ : 1 ≤ Q) (hAQ : A ≤ Q) :
    Q ^ A * (Q - A / 2) * (Q - (A - A / 2)) ≤ Q ^ 2 * (Q - 1) ^ A := by
  have hhalf1 : A / 2 ≤ Q := by omega
  have hhalf2 : A - A / 2 ≤ Q := by omega
  have hb1 := gen_bernoulli_sub_21b Q 1 (A / 2) (by omega)
  have hb2 := gen_bernoulli_sub_21b Q 1 (A - A / 2) (by omega)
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

private theorem sb_two_sided_d2_contra_21b
    (p q A S M m_step Q D_lo C_lo : Nat)
    (_hp : 1 ≤ p) (_hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hm_lt : p * m_step ≤ M) (hAQ : A ≤ Q)
    (hD_lo : D_lo ≤ M - p * m_step)
    (hC1 : C_lo ≤ Q - A / 2) (hC2 : C_lo ≤ Q - (A - A / 2))
    (hconvQ : 3 ^ p * (Q - 1) ≤ 2 ^ q * Q)
    (hD2 : q * A + 2 ≤ p * S)
    (hlin : 2 ^ S * (M - m_step) ≤ 3 ^ A * M)
    (hnum : M * Q ^ 2 < 4 * D_lo * C_lo ^ 2) : False := by
  have hpowQ := pow_le_pow_left_21b (e := A) hconvQ
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpowQ
  have h4Q : 4 * (3 ^ (p * A) * (Q - 1) ^ A) ≤ 2 ^ (p * S) * Q ^ A := by
    have hm := Nat.mul_le_mul_left 4 hpowQ
    have h4_eq : 4 * (2 ^ (q * A) * Q ^ A) = 2 ^ (q * A + 2) * Q ^ A := by
      have h22 : (4 : Nat) = 2 ^ 2 := rfl
      rw [← Nat.mul_assoc, h22, Nat.mul_comm (2 ^ 2) (2 ^ (q * A)), ← Nat.pow_add]
    have hexp : 2 ^ (q * A + 2) ≤ 2 ^ (p * S) := pow_le_pow_exp_21b (by omega) hD2
    rw [h4_eq] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (Q ^ A) hexp)
  have hpowM := pow_le_pow_left_21b (e := p) hlin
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
  have hbernM := gen_bernoulli_sub_21b M m_step p hm_lt
  have hbernM' : M ^ p * D_lo ≤ M * (M - m_step) ^ p :=
    Nat.le_trans (Nat.mul_le_mul_left (M ^ p) hD_lo) hbernM
  have hbernQ := bernoulli_sq_21b Q A hQ hAQ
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
    rw [Nat.mul_comm (Q ^ A) (M ^ p)] at hmain
    exact Nat.mul_le_mul_left (M * Q ^ 2) hmain
  have htot := Nat.le_trans hLHS hRHS
  have hpos_MQ : 0 < M ^ p * Q ^ A :=
    Nat.mul_pos (one_le_pow_pos M p (by omega)) (one_le_pow_pos Q A hQ)
  have hfinal := Nat.le_of_mul_le_mul_right htot hpos_MQ
  omega

private theorem allOddSteps_collatz_eq_21b (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem allEvenSteps_collatz_eq_21b (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_21b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_21b :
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
    have hr := allOddSteps_collatz_eq_21b a x hodd
    have hf := allEvenSteps_collatz_eq_21b b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_21b (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem allStartsGe_mono_21b (M1 M2 : Nat) (hM : M1 ≤ M2) :
    ∀ cs x, AllStartsGe M2 cs x → AllStartsGe M1 cs x := by
  intro cs
  induction cs with
  | nil => intro x h; exact h
  | cons ab rest ih =>
    intro x h
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := h
    exact ⟨Nat.le_trans hM hx, ih (iterShortcut (a + b) x) hrest⟩

private theorem valid_sandwich_at_8m_21b (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm_le : cs.length ≤ 8388609) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1 ≤ totalOddCircuits cs ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (8388610 - cs.length) ≤ 3 ^ totalOddCircuits cs * 8388610 := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_21b cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_21b cs' x_min hne' hv'
  have hx_min_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  have hge8m : AllStartsGe 8388609 cs' x_min :=
    allStartsGe_mono_21b 8388609 x_min hx_min_8m cs' x_min hge'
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

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_21b : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 2048 in
private theorem conv_665_1054_ub_21b : 3 ^ 665 * (22907 - 1) ≤ 2 ^ 1054 * 22907 := by decide

set_option exponentiation.threshold 65536 in
private theorem sdw518_d1_all_check :
    ((List.range 23).all (fun k =>
      decide (3 ^ (306 + 665 * k) * 8388610 < 2 ^ (485 + 1054 * k) * (8388610 - 518)))) = true := by
  decide

private theorem sdw518_d2_contra :
    8388610 * 22907 ^ 2 < 4 * (8388610 - 665 * 518) * (22907 - 7800) ^ 2 := by
  decide

private theorem dioph_665_1054_d1_21b (A S : Nat) (hA : A < 15601)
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

/-- Sharp `2^23` Convergent Escalation (`m ≤ 518 ⇒ p ≥ 40,328`):
    pushes the unconditional `40,328` minimum period (`15,601 ≤ A`, `24,727 ≤ S`)
    from `m ≤ 375` (`Convergent8M.lean`) up to **`m ≤ 518`** circuits. -/
theorem simons_de_weger_518_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm518 : cs.length ≤ 518) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_8m_21b cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hlin518 : 2 ^ S * (8388610 - 518) ≤ 3 ^ A * 8388610 := by
    have hm : 8388610 - 518 ≤ 8388610 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  have hgap : 1054 * A + 1 ≤ 665 * S :=
    stern_brocot_pos_gap_21b 665 1054 A S hA_pos conv_665_1054_21b hratio
  have hA15601 : 15601 ≤ A := by
    rcases Nat.lt_or_ge A 15601 with hlt | hok
    · exfalso
      rcases Nat.lt_or_ge (665 * S - 1054 * A) 2 with hD1 | hD2
      · have heq_d1 : 665 * S = 1054 * A + 1 := by
          clear hlin518 hlin hratio
          omega
        obtain ⟨k, hk23, hA_eq, hS_eq⟩ := dioph_665_1054_d1_21b A S hlt heq_d1
        have hchk := List.all_eq_true.mp sdw518_d1_all_check k (List.mem_range.mpr hk23)
        have hlt_k := of_decide_eq_true hchk
        rw [← hA_eq, ← hS_eq] at hlt_k
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hlin518 hlt_k))
      · have hD2' : 1054 * A + 2 ≤ 665 * S := by
          clear hlin518 hlin hratio hlt hgap
          omega
        have hAQ : A ≤ 22907 := by clear hlin518 hlin hratio hD2 hD2'; omega
        have hC1 : 22907 - 7800 ≤ 22907 - A / 2 := by clear hlin518 hlin hratio hD2 hD2'; omega
        have hC2 : 22907 - 7800 ≤ 22907 - (A - A / 2) := by clear hlin518 hlin hratio hD2 hD2'; omega
        exact sb_two_sided_d2_contra_21b 665 1054 A S 8388610 518 22907
          (8388610 - 665 * 518) (22907 - 7800)
          (by decide) (by decide) (by decide) (by decide) hAQ
          (Nat.le_refl _) hC1 hC2 conv_665_1054_ub_21b hD2' hlin518 sdw518_d2_contra
    · exact hok
  have hS24727 : 24727 ≤ S := by
    clear hlin518 hlin hratio
    have hmul : 1054 * 15601 + 1 ≤ 665 * S := by
      have hm := Nat.mul_le_mul_left 1054 hA15601
      omega
    omega
  rw [totalCollatzPeriod_eq_odd_add_steps_21b cs]
  exact ⟨hA15601, hS24727, by omega⟩

private theorem conv_strict_of_scaled_21b {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident_21b (pL qL pU qU A S u v : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hv : v = qU * A - pU * S)
    (hgap_lo : qL * A ≤ pL * S) (hgap_hi : pU * S ≤ qU * A) :
    A = pU * u + pL * v ∧ S = qU * u + qL * v := by
  have hu_mul : pU * u = pU * (pL * S) - pU * (qL * A) := by rw [hu, Nat.mul_sub]
  have hv_mul : pL * v = pL * (qU * A) - pL * (pU * S) := by rw [hv, Nat.mul_sub]
  have hAS1 : pU * (qL * A) ≤ pU * (pL * S) := Nat.mul_le_mul_left pU hgap_lo
  have hAS2 : pL * (pU * S) ≤ pL * (qU * A) := Nat.mul_le_mul_left pL hgap_hi
  have hS_eq_t : pU * (pL * S) = pL * (pU * S) := Nat.mul_left_comm _ _ _
  have hA_big : pL * (qU * A) = pU * (qL * A) + A := by
    rw [← Nat.mul_assoc, hdet, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have huS : qU * u = qU * (pL * S) - qU * (qL * A) := by rw [hu, Nat.mul_sub]
  have hvS : qL * v = qL * (qU * A) - qL * (pU * S) := by rw [hv, Nat.mul_sub]
  have hSA1 : qU * (qL * A) ≤ qU * (pL * S) := Nat.mul_le_mul_left qU hgap_lo
  have hSA2 : qL * (pU * S) ≤ qL * (qU * A) := Nat.mul_le_mul_left qL hgap_hi
  have hA_eq_t : qU * (qL * A) = qL * (qU * A) := Nat.mul_left_comm _ _ _
  have hS_big : qU * (pL * S) = qL * (pU * S) + S := by
    rw [← Nat.mul_assoc, Nat.mul_comm qU pL, hdet]
    rw [Nat.mul_comm pU qL, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · clear hu hv hdet hgap_lo hgap_hi huS hvS hSA1 hSA2 hA_eq_t hS_big
    omega
  · clear hu hv hdet hgap_lo hgap_hi hu_mul hv_mul hAS1 hAS2 hS_eq_t hA_big
    omega

private theorem unimodular_ray_ident_21b (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident_21b pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance_21b
    (pL qL pU qU a_next D L_lo U_lo U_hi M m A S : Nat)
    (hA : 1 ≤ A) (hpU : 1 ≤ pU) (hD : 1 ≤ D)
    (hL_gt : D < L_lo) (hU_gt : D < U_lo)
    (hdet : pL * qU = pU * qL + 1)
    (hratio : 3 ^ A < 2 ^ S)
    (hlin : 2 ^ S * (M - m) ≤ 3 ^ A * M)
    (hL_lo : 2 ^ qL * L_lo ≤ 3 ^ pL * D)
    (hU_lo : 3 ^ pU * U_lo ≤ 2 ^ qU * D)
    (hU_hi : 2 ^ qU * D ≤ 3 ^ pU * U_hi)
    (hOv : 2 * pU * m < M)
    (hRay : U_lo * m < (U_lo - D) * M)
    (hMult : U_hi ^ a_next * D < D ^ a_next * L_lo) :
    (a_next + 1) * pU + pL ≤ A ∧ (a_next + 1) * qU + qL ≤ S := by
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled_21b (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled_21b (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_21b pL qL A S hA hL_strict hratio
  have hU_hi_gt : D ≤ U_hi := by
    have hprod_le : 3 ^ pU * U_lo ≤ 3 ^ pU * U_hi := Nat.le_trans hU_lo hU_hi
    have hlo_hi : U_lo ≤ U_hi := Nat.le_of_mul_le_mul_left hprod_le (one_le_pow_pos 3 pU (by decide))
    omega
  have hm_lt_M : pU * m ≤ M := by
    have : pU * m ≤ 2 * pU * m := by
      rw [Nat.mul_assoc 2 pU m]
      exact Nat.le_mul_of_pos_left (pU * m) (by decide)
    omega
  rcases Nat.lt_or_ge (qU * A) (pU * S) with hOv_case | hNonOv
  · exfalso
    have hexp_ov : qU * A + 1 ≤ pU * S := hOv_case
    have h2pow_gt : 2 * 3 ^ (pU * A) < 2 ^ (pU * S) := by
      have hU_A := pow_lt_pow_base_21b hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_21b (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_21b (e := pU) hlin
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S pU,
        ← Nat.pow_mul, Nat.mul_comm A pU] at hpowM
    have h2M_pos : 0 < M - pU * m := by
      have h2pm : pU * m ≤ 2 * pU * m := by
        rw [Nat.mul_assoc 2 pU m]
        exact Nat.le_mul_of_pos_left (pU * m) (by decide)
      omega
    have hlt_powM : 2 * 3 ^ (pU * A) * (M - m) ^ pU < 2 ^ (pU * S) * (M - m) ^ pU := by
      have hpos_m : 0 < (M - m) ^ pU := by
        have hm1 : 1 ≤ M - m := by
          have h1 : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
          omega
        exact one_le_pow_pos (M - m) pU hm1
      exact Nat.mul_lt_mul_of_pos_right h2pow_gt hpos_m
    have hcomb := Nat.lt_of_lt_of_le hlt_powM hpowM
    have hbern := gen_bernoulli_sub_21b M m pU hm_lt_M
    have hL_b : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) ≤
        M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
      have hm := Nat.mul_le_mul_left (2 * 3 ^ (pU * A)) hbern
      have hL1 : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) =
          (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
        rw [Nat.mul_assoc 2 (M - pU * m), Nat.mul_left_comm (M - pU * m),
            ← Nat.mul_assoc, Nat.mul_comm (M - pU * m) (M ^ pU)]
      have hR1 : (2 * 3 ^ (pU * A)) * (M * (M - m) ^ pU) =
          M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
        rw [Nat.mul_left_comm (2 * 3 ^ (pU * A)) M ((M - m) ^ pU)]
      rw [← hL1, hR1] at hm
      exact hm
    have hR_b : M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) < M * (3 ^ (pU * A) * M ^ pU) :=
      Nat.mul_lt_mul_of_pos_left hcomb (by omega)
    have htot := Nat.lt_of_le_of_lt hL_b hR_b
    have hpos_AM : 0 < 3 ^ (pU * A) * M ^ pU :=
      Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) (one_le_pow_pos M pU (by omega))
    have hfin := Nat.lt_of_mul_lt_mul_right htot
    have hOv' : 2 * (pU * m) < M := by rwa [← Nat.mul_assoc]
    omega
  · rcases Nat.eq_or_lt_of_le hNonOv with hRay_eq | hInt
    · exfalso
      let u := pL * S - qL * A
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      obtain ⟨hA_u, hS_u⟩ := unimodular_ray_ident_21b pL qL pU qU A S u hdet rfl (by omega) hRay_eq
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_21b (e := u) hU_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
      have hm1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) ≤ U_lo ^ u * (3 ^ (pU * u) * M) :=
        Nat.mul_le_mul_left (U_lo ^ u) hlin
      have hm2 : (3 ^ (pU * u) * U_lo ^ u) * M ≤ (2 ^ (qU * u) * D ^ u) * M :=
        Nat.mul_le_mul_right M hU_u
      have hL1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) = 2 ^ (qU * u) * (U_lo ^ u * (M - m)) :=
        Nat.mul_left_comm _ _ _
      have hM1 : U_lo ^ u * (3 ^ (pU * u) * M) = (3 ^ (pU * u) * U_lo ^ u) * M := by
        rw [Nat.mul_left_comm (U_lo ^ u), ← Nat.mul_assoc]
      have hR1 : (2 ^ (qU * u) * D ^ u) * M = 2 ^ (qU * u) * (D ^ u * M) := Nat.mul_assoc _ _ _
      rw [hL1, hM1] at hm1
      rw [hR1] at hm2
      have h2_le := Nat.le_trans hm1 hm2
      have hcancel2 := Nat.le_of_mul_le_mul_left h2_le (one_le_pow_pos 2 _ (by decide))
      have hu_split : u = (u - 1) + 1 := by omega
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_21b (by omega)
      have hU_exp : U_lo ^ u = U_lo * U_lo ^ (u - 1) := by
        calc
          U_lo ^ u = U_lo ^ ((u - 1) + 1) := by rw [← hu_split]
          _ = U_lo * U_lo ^ (u - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hD_exp : D ^ u = D * D ^ (u - 1) := by
        calc
          D ^ u = D ^ ((u - 1) + 1) := by rw [← hu_split]
          _ = D * D ^ (u - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hU_exp, hD_exp] at hcancel2
      have hl_sub : (U_lo * (M - m)) * D ^ (u - 1) ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) := by
        calc
          (U_lo * (M - m)) * D ^ (u - 1)
              = (U_lo * D ^ (u - 1)) * (M - m) := Nat.mul_right_comm U_lo (M - m) (D ^ (u - 1))
          _ ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) :=
                Nat.mul_le_mul_right (M - m) (Nat.mul_le_mul_left U_lo hpowD)
      have hr_sub : (D * D ^ (u - 1)) * M = (D * M) * D ^ (u - 1) := Nat.mul_right_comm D _ M
      rw [hr_sub] at hcancel2
      have hfin_u := Nat.le_of_mul_le_mul_right (Nat.le_trans hl_sub hcancel2) (one_le_pow_pos D (u - 1) hD)
      have hm_le_M : m ≤ M := by
        have : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
        omega
      have hsub1 : (U_lo - D) * M = U_lo * M - D * M := Nat.sub_mul U_lo D M
      have hsub2 : U_lo * (M - m) = U_lo * M - U_lo * m := Nat.mul_sub U_lo M m
      rw [hsub1] at hRay
      rw [hsub2] at hfin_u
      omega
    · let u := pL * S - qL * A
      let v := qU * A - pU * S
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      have hv_pos : 1 ≤ v := by dsimp [v]; omega
      obtain ⟨hA_uv, hS_uv⟩ :=
        stage_unimodular_ident_21b pL qL pU qU A S u v hdet rfl rfl (by omega) (by omega)
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_21b (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_21b (e := u) hU_hi
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
          have hprod := Nat.mul_le_mul hU_u hL_v
          have hL_id :
              (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v) =
                2 ^ S * (D ^ u * L_lo ^ v) := by
            rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, ← hS_uv]
          have hR_id :
              (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v) =
                3 ^ A * (U_hi ^ u * D ^ v) := by
            rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, ← hA_uv]
          rw [hL_id, hR_id] at hprod
          have hL_pos : 0 < D ^ u * L_lo ^ v :=
            Nat.mul_pos (one_le_pow_pos D u hD) (one_le_pow_pos L_lo v (by omega))
          have hlt3 := Nat.mul_lt_mul_of_pos_right hratio hL_pos
          have hltA := Nat.lt_of_lt_of_le hlt3 hprod
          have hcancelA := Nat.lt_of_mul_lt_mul_left hltA
          have hMult_v := pow_lt_pow_base_21b hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_21b (e := a_next * v - u) hU_hi_gt
          have hmul_c :
              (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) <
                (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) :=
            Nat.mul_lt_mul_of_pos_right hcancelA (one_le_pow_pos D _ hD)
          have hL_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) = D ^ (a_next * v) * L_lo ^ v := by
            rw [Nat.mul_right_comm (D ^ u) (L_lo ^ v), ← Nat.pow_add, ← hsp]
          have hR_c : (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) ≤ U_hi ^ (a_next * v) * D ^ v := by
            calc
              (U_hi ^ u * D ^ v) * D ^ (a_next * v - u)
                  = (U_hi ^ u * D ^ (a_next * v - u)) * D ^ v :=
                      Nat.mul_right_comm (U_hi ^ u) (D ^ v) _
              _ ≤ (U_hi ^ u * U_hi ^ (a_next * v - u)) * D ^ v :=
                    Nat.mul_le_mul_right (D ^ v) (Nat.mul_le_mul_left (U_hi ^ u) hpow_hi)
              _ = U_hi ^ (a_next * v) * D ^ v := by rw [← Nat.pow_add, ← hsp]
          rw [hL_c] at hmul_c
          have hcontra := Nat.lt_of_lt_of_le hmul_c hR_c
          exact Nat.lt_irrefl _ (Nat.lt_trans hcontra hMult_v)
      have hu_ge : a_next + 1 ≤ u := by
        have h1 : a_next ≤ a_next * v := Nat.le_mul_of_pos_right a_next hv_pos
        omega
      have hmA1 : (a_next + 1) * pU ≤ pU * u := by
        rw [Nat.mul_comm pU u]
        exact Nat.mul_le_mul_right pU hu_ge
      have hmA2 : pL ≤ pL * v := Nat.le_mul_of_pos_right pL hv_pos
      have hmS1 : (a_next + 1) * qU ≤ qU * u := by
        rw [Nat.mul_comm qU u]
        exact Nat.mul_le_mul_right qU hu_ge
      have hmS2 : qL ≤ qL * v := Nat.le_mul_of_pos_right qL hv_pos
      refine ⟨?_, ?_⟩
      · clear hu_pos hv_pos huv hu_ge hmS1 hmS2 hS_uv hdet hratio hlin hL_lo hU_lo hU_hi hOv hRay hMult
        omega
      · clear hu_pos hv_pos huv hu_ge hmA1 hmA2 hA_uv hdet hratio hlin hL_lo hU_lo hU_hi hOv hRay hMult
        omega

private abbrev D128_21b : Nat := 340282366920938463463374607431768211456
private abbrev R8_128_lo_21b : Nat := 340297221969255000316411954832559278831
private abbrev R9_128_lo_21b : Nat := 340288558274858727512680695631221613884
private abbrev R9_128_hi_21b : Nat := 340288558274858727512680695631221613885

set_option exponentiation.threshold 65536 in
private theorem c8_128_lo_21b : 2 ^ 1054 * R8_128_lo_21b ≤ 3 ^ 665 * D128_21b := by decide

set_option exponentiation.threshold 65536 in
private theorem c9_128_lo_21b : 3 ^ 15601 * R9_128_lo_21b ≤ 2 ^ 24727 * D128_21b := by decide

set_option exponentiation.threshold 65536 in
private theorem c9_128_hi_21b : 2 ^ 24727 * D128_21b ≤ 3 ^ 15601 * R9_128_hi_21b := by decide

private theorem stage9_ov_ok_21b : 2 * 15601 * 152 < 8388610 := by decide
private theorem stage9_ray_ok_21b : R9_128_lo_21b * 152 < (R9_128_lo_21b - D128_21b) * 8388610 := by decide
private theorem stage9_mult_ok_21b : R9_128_hi_21b ^ 2 * D128_21b < D128_21b ^ 2 * R8_128_lo_21b := by decide

/-- Unimodular Stage-`9` Convergent Bound (`m ≤ 152 ⇒ p ≥ 122,703`):
    every nontrivial cycle at `2^23` with `cs.length ≤ 152` circuits satisfies:
    * **`47,468 ≤ totalOddCircuits cs`**
    * **`75,235 ≤ totalStepsCircuits cs`**
    * **`122,703 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_152_circuits_122k_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm152 : cs.length ≤ 152) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    47468 ≤ totalOddCircuits cs ∧
    75235 ≤ totalStepsCircuits cs ∧
    122703 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hA_pos, hratio, hlin⟩ :=
    valid_sandwich_at_8m_21b cs n hne (by omega) hn hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hlin152 : 2 ^ S * (8388610 - 152) ≤ 3 ^ A * 8388610 := by
    have hm : 8388610 - 152 ≤ 8388610 - cs.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin
  obtain ⟨hA_lo, hS_lo⟩ :=
    cf_unimodular_advance_21b 665 1054 15601 24727 2 D128_21b
      R8_128_lo_21b R9_128_lo_21b R9_128_hi_21b 8388610 152 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin152 c8_128_lo_21b c9_128_lo_21b c9_128_hi_21b
      stage9_ov_ok_21b stage9_ray_ok_21b stage9_mult_ok_21b
  have hA_47k : 47468 ≤ A :=
    Nat.le_trans (by decide : 47468 ≤ (2 + 1) * 15601 + 665) hA_lo
  have hS_75k : 75235 ≤ S :=
    Nat.le_trans (by decide : 75235 ≤ (2 + 1) * 24727 + 1054) hS_lo
  rw [totalCollatzPeriod_eq_odd_add_steps_21b cs]
  exact ⟨hA_47k, hS_75k, by omega⟩

private theorem linear_squeeze_lift_M_21b (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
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

set_option exponentiation.threshold 2048 in
/-- `2^300` Vertex Bootstrap for `m ≤ 18`-Circuit Cycles:
    combines `simons_de_weger_18_circuits_octillion_bound` (`8.70 × 10²⁶ ≤ A`) with
    `x_min_pow2_floor_18` (`300 * 6810 ≤ A`) to prove **`2 ^ 300 ≤ x_min + 1`** and the
    lifted `2^300` linear-form squeeze, unlocking Phase 21C's `640`-bit Eddington cascade. -/
theorem m_circuit_bootstrap_18_two_pow_300 (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    870121826425948596728844073 ≤ totalOddCircuits cs ∧
    2 ^ 300 ≤ x_min + 1 ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 300 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 300 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_21b cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_21b cs x_min hne hv
  have hx_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  obtain ⟨hA_oct, _, _⟩ :=
    simons_de_weger_18_circuits_octillion_bound cs x_min hne hm18 hx_pos hv hcyc hnontriv
  have hx_300 : 2 ^ 300 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_18 cs x_min hne hm_pos hm18 hv).2
    have hdiv : 300 ≤ totalOddCircuits cs / 6810 :=
      le_div_of_mul_le_21b (by decide)
        (Nat.le_trans (by decide : 300 * 6810 ≤ 870121826425948596728844073) hA_oct)
    exact Nat.le_trans (pow_le_pow_exp_21b (by decide) hdiv) hfl
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos
      (Nat.le_trans hm18 (Nat.le_trans (by decide : 18 ≤ 8388609) hx_8m)) hx_pos
      hge hv hcyc hnontriv
  have hm_300 : cs.length ≤ 2 ^ 300 := Nat.le_trans hm18 (by decide : 18 ≤ 2 ^ 300)
  have hlin_300 :
      2 ^ totalStepsCircuits cs * (2 ^ 300 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 300 :=
    linear_squeeze_lift_M_21b (totalOddCircuits cs) (totalStepsCircuits cs)
      (x_min + 1) (2 ^ 300) cs.length (by decide) hx_300 hm_300 hlin_x
  exact ⟨hA_oct, hx_300, hratio, hlin_300⟩

end CollatzLean
