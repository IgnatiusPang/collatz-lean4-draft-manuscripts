import CollatzLean.EffectiveMeasureHierarchy
import CollatzLean.Convergent134M2442

namespace CollatzLean

/-!
# Phase 47: Excursion-Staircase Cascade & Unconditional `1 ≤ m ≤ 26` Cycle Closure (`ExcursionCascade26`)

Crosses the `a₁₄ = 55` continued-fraction cliff (`c[13] = (190537, 301994)`) at the existing
`2^27 = 134,217,728` zero-`native_decide` sieve floor (`StreamSieve134MB.lean`) via dual pure-`Nat`
excursion staircases (`excursion28Exp` and `excursion35Exp`), lifting the unconditional `m`-circuit
cycle exclusion record from `m ≤ 18` to **`1 ≤ m ≤ 26`**:

1. **`x_min_pow2_floor_26`:**
   Sharp `(485 / 306)` telescoping (`m_circuit_affine_telescoping_485`) gives
   `2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 271266` for all `1 ≤ cs.length ≤ 26`.
2. **Dual Excursion Staircases (`m_le_26_low28_le_8`, `m_le_26_nonHigh35_le_9`):**
   Starting from `AllStartsGe 134217729 cs' x_min` and `190537 ≤ totalOddCircuits cs'`
   (`simons_de_weger_491_circuits_492k_bound`), at most `8` circuits can have `x + 1 < 2 ^ 28`
   (each having `a ≤ 26` and next step `≤ 2 ^ 43`) and at most `9` circuits can have
   `x + 1 ≤ 2 ^ 35` (for `cs'.length ≤ 26`).
3. **Three-Tier Cycle Product Squeeze (`m_le_26_three_tier_squeeze`):**
   Collapses the weighted `(2^27 + 1, 2^28 - 1, 2^35)` three-tier product to the Stage-13-killing
   linear form `2 ^ S * (2147483664 - 138) ≤ 3 ^ A * 2147483664`.
4. **`simons_de_weger_26_circuits_29t_bound`, `laurent_implies_no_nontrivial_le_twenty_six_circuits`,
   & `scaledRhinForm_implies_no_nontrivial_le_twenty_six_circuits`:**
   Advances via Stage 13 (`10,781,274 ≤ A`, `2^39 ≤ x_min + 1`), Stage 19 (`6,586,818,670 ≤ A`,
   `2^68 ≤ x_min + 1`), and Stage 25 (`11,571,718,688,839 ≤ A`, `29,912,458,879,543 ≤ p`),
   closing all `1 ≤ m ≤ 26` nontrivial Collatz cycles unconditionally under `EffectiveLaurent23`
   and `ScaledRhinForm23`.
-/

private abbrev D128_47 : Nat := 340282366920938463463374607431768211456

private abbrev R12_lo_47 : Nat := 340283592012203493962236082130303380839
private abbrev R12_hi_47 : Nat := 340283592012203493962236082130303380840
private abbrev R13_lo_47 : Nat := 340282388871704898789917596038002421005
private abbrev R13_hi_47 : Nat := 340282388871704898789917596038002421006
private abbrev R14_lo_47 : Nat := 340282384717883662566031294223243797770
private abbrev R14_hi_47 : Nat := 340282384717883662566031294223243797827
private abbrev R15_lo_47 : Nat := 340282371074759482440255986454872247059
private abbrev R15_hi_47 : Nat := 340282371074759482440255986454872247118
private abbrev R16_lo_47 : Nat := 340282368102599224726719854845792649050
private abbrev R16_hi_47 : Nat := 340282368102599224726719854845792649344
private abbrev R17_lo_47 : Nat := 340282367529777179997214513401932454752
private abbrev R17_hi_47 : Nat := 340282367529777179997214513401932455694
private abbrev R18_lo_47 : Nat := 340282367493760507167977480237187535237
private abbrev R18_hi_47 : Nat := 340282367493760507167977480237187536474
private abbrev R19_lo_47 : Nat := 340282366956955136231982157237044332574
private abbrev R19_hi_47 : Nat := 340282366956955136231982157237044334754
private abbrev R20_lo_47 : Nat := 340282366953510415186877617789730495290
private abbrev R20_hi_47 : Nat := 340282366953510415186877617789730529228
private abbrev R21_lo_47 : Nat := 340282366924383184508149416929844272185
private abbrev R21_hi_47 : Nat := 340282366924383184508149416929844308304
private abbrev R22_lo_47 : Nat := 340282366922507925782505973191402192880
private abbrev R22_hi_47 : Nat := 340282366922507925782505973191402551890
private abbrev R23_lo_47 : Nat := 340282366921244259869876625871267660816
private abbrev R23_hi_47 : Nat := 340282366921244259869876625871268414956
private abbrev R24_lo_47 : Nat := 340282366920978943749992951050565503271
private abbrev R24_hi_47 : Nat := 340282366920978943749992951050569632982
private abbrev R25_lo_47 : Nat := 340282366920960897863548100730974375728
private abbrev R25_hi_47 : Nat := 340282366920960897863548100731004037846

private theorem pow_le_pow_left_47 {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_mul_comm_47 (b x y : Nat) : (b ^ x) ^ y = b ^ (y * x) := by
  rw [← Nat.pow_mul, Nat.mul_comm x y]

private theorem pow_le_pow_exp_47 {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_47 {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_47 {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_47 hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_47 {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_47 (b := 2) (by decide) hge
    omega

private theorem le_div_of_mul_le_47 {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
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

/-! ### Part A: Uniform `(271,266)` Vertex Floor for `1 ≤ m ≤ 26` Circuits -/

private theorem ratio26_485_check :
    ((List.range 26).all (fun i =>
      let m := i + 1
      decide (485 ^ m - 306 ^ m ≤ 271266 * (179 * 306 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 300000 in
/-- Uniform `(271,266)` Vertex Floor for `1 ≤ m ≤ 26` Circuits:
    for every nonempty valid circuit cycle of length `1 ≤ m ≤ 26`,
    `2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 271266` and
    `2 ^ (totalOddCircuits cs / 271266) ≤ x_min + 1`. -/
theorem x_min_pow2_floor_26
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm1 : 1 ≤ cs.length) (hm26 : cs.length ≤ 26) (hv : ValidCircuits cs x_min) :
    2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 271266 ∧
    2 ^ (totalOddCircuits cs / 271266) ≤ x_min + 1 := by
  have htel := m_circuit_affine_telescoping_485 cs x_min hne hv
  have hbase_le : 2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs) ≤
      (x_min + 1) ^ (485 ^ cs.length - 306 ^ cs.length) :=
    Nat.le_trans (pow_le_pow_exp_47 (by decide) (Nat.le_add_right _ _)) htel
  have hratio : 485 ^ cs.length - 306 ^ cs.length ≤ 271266 * (179 * 306 ^ (cs.length - 1)) := by
    have hall := List.all_eq_true.mp ratio26_485_check (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hpow :
      (2 ^ totalOddCircuits cs) ^ (179 * 306 ^ (cs.length - 1)) ≤
        ((x_min + 1) ^ 271266) ^ (179 * 306 ^ (cs.length - 1)) := by
    calc
      (2 ^ totalOddCircuits cs) ^ (179 * 306 ^ (cs.length - 1))
          = 2 ^ (totalOddCircuits cs * (179 * 306 ^ (cs.length - 1))) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs) := by rw [Nat.mul_comm]
      _ ≤ (x_min + 1) ^ (485 ^ cs.length - 306 ^ cs.length) := hbase_le
      _ ≤ (x_min + 1) ^ (271266 * (179 * 306 ^ (cs.length - 1))) :=
            pow_le_pow_exp_47 (Nat.succ_pos x_min) hratio
      _ = ((x_min + 1) ^ 271266) ^ (179 * 306 ^ (cs.length - 1)) :=
            Nat.pow_mul (x_min + 1) 271266 _
  have hden_pos : 1 ≤ 179 * 306 ^ (cs.length - 1) :=
    Nat.mul_pos (by decide) (one_le_pow_pos 306 (cs.length - 1) (by decide))
  have h2_le : 2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 271266 :=
    pow_le_cancel_left_47 hden_pos hpow
  refine ⟨h2_le, ?_⟩
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ (totalOddCircuits cs / 271266)) with hlt | hge
  · exfalso
    have hpow_lt := pow_lt_pow_base_47 hlt (by decide : 1 ≤ 271266)
    have hpow_le : (2 ^ (totalOddCircuits cs / 271266)) ^ 271266 ≤ 2 ^ totalOddCircuits cs := by
      rw [pow_mul_comm_47]
      exact pow_le_pow_exp_47 (by decide) (Nat.mul_div_le (totalOddCircuits cs) 271266)
    omega
  · exact hge

/-! ### Part B: Dual Pure-`Nat` Excursion Staircases (`countHigh28` & `countHigh35`) -/

private theorem two_pow_dvd_of_allOddSteps (a x : Nat) (hodd : AllOddSteps a x) :
    2 ^ a ∣ x + 1 := by
  have hrise := steiner_rising_chain a x hodd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ a) := Nat.Coprime.pow a a (by decide)
  exact hcop.dvd_of_dvd_mul_left ⟨iterShortcut a x + 1, hrise.symm⟩

private theorem two_pow_dvd_two_pow {u v : Nat} (h : u ≤ v) : 2 ^ u ∣ 2 ^ v := by
  have hsplit : v = u + (v - u) := by omega
  rw [hsplit, Nat.pow_add]
  exact Nat.dvd_mul_right (2 ^ u) (2 ^ (v - u))

private theorem low28_odd_steps_le_26 {a x : Nat}
    (hx_ge : 134217729 ≤ x) (hx_lt : x + 1 < 2 ^ 28) (hodd : AllOddSteps a x) : a ≤ 26 := by
  rcases Nat.lt_or_ge a 27 with hlt | hge
  · omega
  · exfalso
    have hdvd_a : 2 ^ a ∣ x + 1 := two_pow_dvd_of_allOddSteps a x hodd
    have hdvd_27 : 2 ^ 27 ∣ x + 1 := Nat.dvd_trans (two_pow_dvd_two_pow hge) hdvd_a
    rcases hdvd_27 with ⟨k, hk⟩
    have h27_val : (2 : Nat) ^ 27 = 134217728 := by decide
    have h28_val : (2 : Nat) ^ 28 = 268435456 := by decide
    omega

private theorem two_mul_three_pow_26_le_pow43 : 2 * 3 ^ 26 ≤ 2 ^ 43 := by decide

private theorem low28_next_succ_le_pow43 {a b x : Nat}
    (ha1 : 1 ≤ a) (ha26 : a ≤ 26) (hb : 1 ≤ b) (hx_lt : x + 1 < 2 ^ 28)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    iterShortcut (a + b) x + 1 ≤ 2 ^ 43 := by
  let y := iterShortcut a x
  let x' := iterShortcut (a + b) x
  have hrise : 2 ^ a * (y + 1) = 3 ^ a * (x + 1) := steiner_rising_chain a x hodd
  have hfall : 2 ^ b * x' = y := by
    change 2 ^ b * iterShortcut (a + b) x = iterShortcut a x
    rw [iterShortcut_add]
    exact steiner_falling_chain b y heven
  have h2_le_b : 2 ≤ 2 ^ b := by
    have h21 : 2 ^ 1 ≤ 2 ^ b := pow_le_pow_exp_47 (by decide) hb
    simpa using h21
  have h2x'_le_y : 2 * x' ≤ y := by
    calc
      2 * x' ≤ 2 ^ b * x' := Nat.mul_le_mul_right x' h2_le_b
      _ = y := hfall
  have h2a_pos : 0 < 2 ^ a := one_le_pow_pos 2 a (by decide)
  have hlt_y : 2 ^ (a + 1) * x' < 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + 1) * x' = 2 ^ a * (2 * x') := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ a * y := Nat.mul_le_mul_left (2 ^ a) h2x'_le_y
      _ < 2 ^ a * (y + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self y) h2a_pos
      _ = 3 ^ a * (x + 1) := hrise
  have h3a_pos : 0 < 3 ^ a := one_le_pow_pos 3 a (by decide)
  have hlt_28 : 2 ^ (a + 1) * x' < 3 ^ a * 2 ^ 28 :=
    Nat.lt_of_lt_of_le hlt_y (Nat.mul_le_mul_left (3 ^ a) (Nat.le_of_lt hx_lt))
  have hmul_26 : 2 ^ (26 - a) * (2 ^ (a + 1) * x') < 2 ^ (26 - a) * (3 ^ a * 2 ^ 28) :=
    Nat.mul_lt_mul_of_pos_left hlt_28 (one_le_pow_pos 2 (26 - a) (by decide))
  have hL : 2 ^ (26 - a) * (2 ^ (a + 1) * x') = 2 ^ 27 * x' := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 26 - a + (a + 1) = 27 by omega]
  have h23 : 2 ^ (26 - a) ≤ 3 ^ (26 - a) := pow_le_pow_left_47 (by decide : 2 ≤ 3)
  have hR : 2 ^ (26 - a) * (3 ^ a * 2 ^ 28) ≤ 2 ^ 27 * (2 * 3 ^ 26) := by
    calc
      2 ^ (26 - a) * (3 ^ a * 2 ^ 28)
          ≤ 3 ^ (26 - a) * (3 ^ a * 2 ^ 28) :=
            Nat.mul_le_mul_right _ h23
      _ = (3 ^ (26 - a) * 3 ^ a) * 2 ^ 28 := (Nat.mul_assoc _ _ _).symm
      _ = 3 ^ 26 * (2 ^ 27 * 2) := by
            rw [← Nat.pow_add, show 26 - a + a = 26 by omega, show (2 : Nat) ^ 28 = 2 ^ 27 * 2 by rfl]
      _ = 2 ^ 27 * (2 * 3 ^ 26) := by
            rw [Nat.mul_comm (3 ^ 26) (2 ^ 27 * 2), Nat.mul_assoc (2 ^ 27) 2 (3 ^ 26)]
  have hfin : 2 ^ 27 * x' < 2 ^ 27 * (2 * 3 ^ 26) := by
    rw [hL] at hmul_26
    exact Nat.lt_of_lt_of_le hmul_26 hR
  have hx'_lt : x' < 2 * 3 ^ 26 := Nat.lt_of_mul_lt_mul_left hfin
  have hx'_43 : x' < 2 ^ 43 := Nat.lt_of_lt_of_le hx'_lt two_mul_three_pow_26_le_pow43
  omega

set_option exponentiation.threshold 512 in
private theorem one_circuit_exp_step {a b x E E' : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hx : x + 1 ≤ 2 ^ E) (hstep : 485 * E ≤ 306 * E' + 179) :
    iterShortcut (a + b) x + 1 ≤ 2 ^ E' := by
  have hsharp := (one_circuit_sharp_485_306 a b x ha hb hodd heven).2
  have hpow_E : (x + 1) ^ 485 ≤ 2 ^ (485 * E) := by
    have hp := pow_le_pow_left_47 (e := 485) hx
    rw [pow_mul_comm_47] at hp
    exact hp
  have hpow_E' : 2 ^ (485 * E) ≤ 2 ^ 179 * (2 ^ E') ^ 306 := by
    calc
      2 ^ (485 * E) ≤ 2 ^ (179 + 306 * E') := pow_le_pow_exp_47 (by decide) (by omega)
      _ = 2 ^ 179 * (2 ^ E') ^ 306 := by rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm E' 306]
  have hcomb : 2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ 2 ^ 179 * (2 ^ E') ^ 306 :=
    Nat.le_trans hsharp (Nat.le_trans hpow_E hpow_E')
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (one_le_pow_pos 2 179 (by decide))
  exact pow_le_cancel_left_47 (by decide : 1 ≤ 306) hcancel

/-- Exponent sequence for the `2^28` excursion staircase (`x + 1 ≤ 2^E`). -/
def excursion28Exp : Nat → Nat
  | 0 => 28
  | 1 => 43
  | r + 2 => (485 * excursion28Exp (r + 1) + 126) / 306

/-- Number of circuits in `cs` (starting at `x`) with `2^28 ≤ x_i + 1`. -/
def countHigh28 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ 28 ≤ x + 1 then 1 else 0) + countHigh28 rest (iterShortcut (a + b) x)

/-- Cumulative odd-step exponent budget along `h` steps of `excursion28Exp` from index `j`. -/
def staircase28Sum : Nat → Nat → Nat
  | _, 0 => 0
  | j, h + 1 => excursion28Exp (j + 1) + staircase28Sum (j + 1) h

private theorem excursion28_step_check :
    ((List.range 16).all (fun i =>
      let r := i + 1
      decide (485 * excursion28Exp r ≤ 306 * excursion28Exp (r + 1) + 179))) = true := by
  decide

private theorem excursion28_succ_mono_check :
    ((List.range 17).all (fun r =>
      decide (excursion28Exp r ≤ excursion28Exp (r + 1)))) = true := by
  decide

private theorem excursion28_mono {r1 r2 : Nat} (h12 : r1 ≤ r2) (hr2 : r2 ≤ 17) :
    excursion28Exp r1 ≤ excursion28Exp r2 := by
  obtain ⟨d, hd⟩ : ∃ d, r2 = r1 + d := ⟨r2 - r1, by omega⟩
  subst hd
  clear h12
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have ih' := ih (by omega)
    have hstep : excursion28Exp (r1 + d) ≤ excursion28Exp (r1 + d + 1) := by
      have hall := List.all_eq_true.mp excursion28_succ_mono_check (r1 + d)
        (List.mem_range.mpr (by omega))
      exact of_decide_eq_true hall
    exact Nat.le_trans ih' hstep

private theorem staircase28_zero_mono_check :
    ((List.range 18).all (fun h =>
      decide (staircase28Sum 0 h ≤ staircase28Sum 0 17))) = true := by
  decide

private theorem staircase28_cap_check : 26 * 26 + staircase28Sum 0 17 < 190537 := by decide

private theorem excursion28_odd_sum_le :
    ∀ (l : List (Nat × Nat)) (x j : Nat),
      1 ≤ j →
      j + countHigh28 l x ≤ 18 →
      AllStartsGe 134217729 l x →
      ValidCircuits l x →
      (2 ^ 28 ≤ x + 1 → x + 1 ≤ 2 ^ excursion28Exp j) →
      totalOddCircuits l ≤ l.length * 26 + staircase28Sum (j - 1) (countHigh28 l x) := by
  intro l
  induction l with
  | nil =>
    intro x j _ _ _ _ _
    simp [totalOddCircuits, countHigh28, staircase28Sum]
  | cons ab rest ih =>
    intro x j hj hbd hge hv hx_exp
    rcases ab with ⟨a, b⟩
    obtain ⟨hx_134, hge_rest⟩ := hge
    obtain ⟨ha, hb, hodd, heven, hv_rest⟩ := hv
    let x' := iterShortcut (a + b) x
    by_cases hx_hi : 2 ^ 28 ≤ x + 1
    · have hch_eq : countHigh28 ((a, b) :: rest) x = 1 + countHigh28 rest x' := by
        simp [countHigh28, hx_hi, x']
      have hx_up : x + 1 ≤ 2 ^ excursion28Exp j := hx_exp hx_hi
      have ha_le : a ≤ excursion28Exp j := by
        have h2a : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h2a hx_up)
      have hj_le17 : j ≤ 17 := by rw [hch_eq] at hbd; omega
      have hst_eq : staircase28Sum (j - 1) (1 + countHigh28 rest x') =
          excursion28Exp j + staircase28Sum j (countHigh28 rest x') := by
        rw [Nat.add_comm 1 (countHigh28 rest x'), show countHigh28 rest x' + 1 = Nat.succ _ from rfl]
        simp only [staircase28Sum, show j - 1 + 1 = j by omega]
      cases rest with
      | nil =>
        have hch1 : countHigh28 [(a, b)] x = 1 := by simp [countHigh28, hx_hi]
        rw [hch1]
        have hst1 : staircase28Sum (j - 1) 1 = excursion28Exp j := by
          simp [staircase28Sum, show j - 1 + 1 = j by omega]
        rw [hst1]
        simp only [totalOddCircuits, List.length_singleton]
        omega
      | cons cd rest2 =>
        have hch_rest : j + 1 + countHigh28 (cd :: rest2) x' ≤ 18 := by
          rw [hch_eq] at hbd; omega
        have hx'_exp : 2 ^ 28 ≤ x' + 1 → x' + 1 ≤ 2 ^ excursion28Exp (j + 1) := by
          intro hx'_hi
          rcases cd with ⟨c, d⟩
          have hc_pos : 1 ≤ countHigh28 ((c, d) :: rest2) x' := by
            simp [countHigh28, hx'_hi]
          have hj16 : 1 ≤ j ∧ j ≤ 16 := ⟨hj, by omega⟩
          have hstep_ok : 485 * excursion28Exp j ≤ 306 * excursion28Exp (j + 1) + 179 := by
            have hall := List.all_eq_true.mp excursion28_step_check (j - 1)
              (List.mem_range.mpr (by omega))
            have heq : j - 1 + 1 = j := by omega
            simp only [heq] at hall
            exact of_decide_eq_true hall
          exact one_circuit_exp_step ha hb hodd heven hx_up hstep_ok
        have ih_rest := ih x' (j + 1) (by omega) hch_rest hge_rest hv_rest hx'_exp
        have hj_sub : j + 1 - 1 = j := by omega
        rw [hj_sub] at ih_rest
        rw [hch_eq, hst_eq, totalOddCircuits, List.length_cons]
        omega
    · have hx_low : x + 1 < 2 ^ 28 := Nat.lt_of_not_ge hx_hi
      have ha26 : a ≤ 26 := low28_odd_steps_le_26 hx_134 hx_low hodd
      have hch_eq : countHigh28 ((a, b) :: rest) x = countHigh28 rest x' := by
        simp [countHigh28, hx_hi, x']
      cases rest with
      | nil =>
        have hch0 : countHigh28 [(a, b)] x = 0 := by simp [countHigh28, hx_hi]
        rw [hch0]
        simp only [totalOddCircuits, List.length_singleton, staircase28Sum]
        omega
      | cons cd rest2 =>
        have hx'_exp : 2 ^ 28 ≤ x' + 1 → x' + 1 ≤ 2 ^ excursion28Exp j := by
          intro hx'_hi
          have hx'43 : x' + 1 ≤ 2 ^ 43 := low28_next_succ_le_pow43 ha ha26 hb hx_low hodd heven
          rcases cd with ⟨c, d⟩
          have hc_pos : 1 ≤ countHigh28 ((c, d) :: rest2) x' := by
            simp [countHigh28, hx'_hi]
          have hj17 : j ≤ 17 := by rw [hch_eq] at hbd; omega
          have hmono : excursion28Exp 1 ≤ excursion28Exp j := excursion28_mono hj hj17
          exact Nat.le_trans hx'43 (pow_le_pow_exp_47 (by decide) hmono)
        have ih_rest := ih x' j hj (by rw [hch_eq] at hbd; exact hbd) hge_rest hv_rest hx'_exp
        rw [hch_eq, totalOddCircuits, List.length_cons]
        omega

private theorem countHigh28_eq_length_of_all_ge {X : Nat} (hX : 2 ^ 28 ≤ X + 1) :
    ∀ (l : List (Nat × Nat)) (x : Nat), AllStartsGe X l x → countHigh28 l x = l.length := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons ab rest ih =>
    intro x hge
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := hge
    have hhi : 2 ^ 28 ≤ x + 1 := by omega
    simp only [countHigh28, hhi, ↓reduceIte, List.length_cons]
    rw [ih (iterShortcut (a + b) x) hrest]
    omega

/-- At `m ≤ 26` with `x_min ≥ 2^27 + 1` and `190537 ≤ A`, at most `8` circuits have `x_i + 1 < 2^28`. -/
theorem m_le_26_low28_le_8
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hm26 : cs.length ≤ 26)
    (h134 : AllStartsGe 134217729 cs x_min)
    (hge : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    cs.length - countHigh28 cs x_min ≤ 8 := by
  by_cases hx28 : 2 ^ 28 ≤ x_min + 1
  · have heq := countHigh28_eq_length_of_all_ge hx28 cs x_min hge
    rw [heq]
    omega
  · rcases Nat.lt_or_ge (countHigh28 cs x_min) 18 with hle17_lt | hch_ge18
    · exfalso
      have hle17 : countHigh28 cs x_min ≤ 17 := by omega
      have hex := excursion28_odd_sum_le cs x_min 1 (Nat.le_refl _) (by omega) h134 hv
        (fun h => absurd h hx28)
      have h10 : (1 : Nat) - 1 = 0 := rfl
      rw [h10] at hex
      have hst_le : staircase28Sum 0 (countHigh28 cs x_min) ≤ staircase28Sum 0 17 := by
        have hall := List.all_eq_true.mp staircase28_zero_mono_check (countHigh28 cs x_min)
          (List.mem_range.mpr (by omega))
        exact of_decide_eq_true hall
      have hlen_mul : cs.length * 26 ≤ 26 * 26 := Nat.mul_le_mul_right 26 hm26
      have hcap := staircase28_cap_check
      omega
    · omega

/-- Exponent sequence for the `2^35` excursion staircase (`x + 1 ≤ 2^E`). -/
def excursion35Exp : Nat → Nat
  | 0 => 35
  | r + 1 => (485 * excursion35Exp r + 126) / 306

/-- Number of circuits in `cs` (starting at `x`) with `2^35 < x_i + 1`. -/
def countHigh35 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ 35 < x + 1 then 1 else 0) + countHigh35 rest (iterShortcut (a + b) x)

/-- Cumulative odd-step exponent budget along `h` steps of `excursion35Exp` from index `j`. -/
def staircase35Sum : Nat → Nat → Nat
  | _, 0 => 0
  | j, h + 1 => excursion35Exp (j + 1) + staircase35Sum (j + 1) h

private theorem excursion35_step_check :
    ((List.range 16).all (fun r =>
      decide (485 * excursion35Exp r ≤ 306 * excursion35Exp (r + 1) + 179))) = true := by
  decide

private theorem excursion35_succ_mono_check :
    ((List.range 16).all (fun r =>
      decide (excursion35Exp r ≤ excursion35Exp (r + 1)))) = true := by
  decide

private theorem excursion35_mono {r1 r2 : Nat} (h12 : r1 ≤ r2) (hr2 : r2 ≤ 16) :
    excursion35Exp r1 ≤ excursion35Exp r2 := by
  obtain ⟨d, hd⟩ : ∃ d, r2 = r1 + d := ⟨r2 - r1, by omega⟩
  subst hd
  clear h12
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have ih' := ih (by omega)
    have hstep : excursion35Exp (r1 + d) ≤ excursion35Exp (r1 + d + 1) := by
      have hall := List.all_eq_true.mp excursion35_succ_mono_check (r1 + d)
        (List.mem_range.mpr (by omega))
      exact of_decide_eq_true hall
    exact Nat.le_trans ih' hstep

private theorem staircase35_zero_mono_check :
    ((List.range 17).all (fun h =>
      decide (staircase35Sum 0 h ≤ staircase35Sum 0 16))) = true := by
  decide

private theorem staircase35_cap_check : 26 * 35 + staircase35Sum 0 16 < 190537 := by decide

private theorem excursion35_odd_sum_le :
    ∀ (l : List (Nat × Nat)) (x j : Nat),
      1 ≤ j →
      j + countHigh35 l x ≤ 17 →
      ValidCircuits l x →
      (2 ^ 35 < x + 1 → x + 1 ≤ 2 ^ excursion35Exp j) →
      totalOddCircuits l ≤ l.length * 35 + staircase35Sum (j - 1) (countHigh35 l x) := by
  intro l
  induction l with
  | nil =>
    intro x j _ _ _ _
    simp [totalOddCircuits, countHigh35, staircase35Sum]
  | cons ab rest ih =>
    intro x j hj hbd hv hx_exp
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hv_rest⟩ := hv
    let x' := iterShortcut (a + b) x
    by_cases hx_hi : 2 ^ 35 < x + 1
    · have hch_eq : countHigh35 ((a, b) :: rest) x = 1 + countHigh35 rest x' := by
        simp [countHigh35, hx_hi, x']
      have hx_up : x + 1 ≤ 2 ^ excursion35Exp j := hx_exp hx_hi
      have ha_le : a ≤ excursion35Exp j := by
        have h2a : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h2a hx_up)
      have hj_le16 : j ≤ 16 := by rw [hch_eq] at hbd; omega
      have hst_eq : staircase35Sum (j - 1) (1 + countHigh35 rest x') =
          excursion35Exp j + staircase35Sum j (countHigh35 rest x') := by
        rw [Nat.add_comm 1 (countHigh35 rest x'), show countHigh35 rest x' + 1 = Nat.succ _ from rfl]
        simp only [staircase35Sum, show j - 1 + 1 = j by omega]
      cases rest with
      | nil =>
        have hch1 : countHigh35 [(a, b)] x = 1 := by simp [countHigh35, hx_hi]
        rw [hch1]
        have hst1 : staircase35Sum (j - 1) 1 = excursion35Exp j := by
          simp [staircase35Sum, show j - 1 + 1 = j by omega]
        rw [hst1]
        simp only [totalOddCircuits, List.length_singleton]
        omega
      | cons cd rest2 =>
        have hch_rest : j + 1 + countHigh35 (cd :: rest2) x' ≤ 17 := by
          rw [hch_eq] at hbd; omega
        have hx'_exp : 2 ^ 35 < x' + 1 → x' + 1 ≤ 2 ^ excursion35Exp (j + 1) := by
          intro hx'_hi
          rcases cd with ⟨c, d⟩
          have hc_pos : 1 ≤ countHigh35 ((c, d) :: rest2) x' := by
            simp [countHigh35, hx'_hi]
          have hj15 : 1 ≤ j ∧ j ≤ 15 := ⟨hj, by omega⟩
          have hstep_ok : 485 * excursion35Exp j ≤ 306 * excursion35Exp (j + 1) + 179 := by
            have hall := List.all_eq_true.mp excursion35_step_check j
              (List.mem_range.mpr (by omega))
            exact of_decide_eq_true hall
          exact one_circuit_exp_step ha hb hodd heven hx_up hstep_ok
        have ih_rest := ih x' (j + 1) (by omega) hch_rest hv_rest hx'_exp
        have hj_sub : j + 1 - 1 = j := by omega
        rw [hj_sub] at ih_rest
        rw [hch_eq, hst_eq, totalOddCircuits, List.length_cons]
        omega
    · have hx_low : x + 1 ≤ 2 ^ 35 := Nat.le_of_not_gt hx_hi
      have ha35 : a ≤ 35 := by
        have h2a : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h2a hx_low)
      have hch_eq : countHigh35 ((a, b) :: rest) x = countHigh35 rest x' := by
        simp [countHigh35, hx_hi, x']
      cases rest with
      | nil =>
        have hch0 : countHigh35 [(a, b)] x = 0 := by simp [countHigh35, hx_hi]
        rw [hch0]
        simp only [totalOddCircuits, List.length_singleton, staircase35Sum]
        omega
      | cons cd rest2 =>
        have hx'_exp : 2 ^ 35 < x' + 1 → x' + 1 ≤ 2 ^ excursion35Exp j := by
          intro _hx'_hi
          have hstep0 : 485 * excursion35Exp 0 ≤ 306 * excursion35Exp 1 + 179 := by
            exact of_decide_eq_true (List.all_eq_true.mp excursion35_step_check 0 (by decide))
          have hx'1 : x' + 1 ≤ 2 ^ excursion35Exp 1 :=
            one_circuit_exp_step ha hb hodd heven (by simpa [excursion35Exp] using hx_low) hstep0
          rcases cd with ⟨c, d⟩
          have hc_pos : 1 ≤ countHigh35 ((c, d) :: rest2) x' := by
            simp [countHigh35, _hx'_hi]
          have hj16 : j ≤ 16 := by rw [hch_eq] at hbd; omega
          have hmono : excursion35Exp 1 ≤ excursion35Exp j := excursion35_mono hj hj16
          exact Nat.le_trans hx'1 (pow_le_pow_exp_47 (by decide) hmono)
        have ih_rest := ih x' j hj (by rw [hch_eq] at hbd; exact hbd) hv_rest hx'_exp
        rw [hch_eq, totalOddCircuits, List.length_cons]
        omega

private theorem countHigh35_eq_length_of_all_ge {X : Nat} (hX : 2 ^ 35 < X + 1) :
    ∀ (l : List (Nat × Nat)) (x : Nat), AllStartsGe X l x → countHigh35 l x = l.length := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons ab rest ih =>
    intro x hge
    rcases ab with ⟨a, b⟩
    obtain ⟨hx, hrest⟩ := hge
    have hhi : 2 ^ 35 < x + 1 := by omega
    simp only [countHigh35, hhi, ↓reduceIte, List.length_cons]
    rw [ih (iterShortcut (a + b) x) hrest]
    omega

/-- At `m ≤ 26` with `190537 ≤ A`, at most `9` circuits have `x_i + 1 ≤ 2^35`. -/
theorem m_le_26_nonHigh35_le_9
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hm26 : cs.length ≤ 26)
    (hge : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    cs.length - countHigh35 cs x_min ≤ 9 := by
  by_cases hx35 : 2 ^ 35 < x_min + 1
  · have heq := countHigh35_eq_length_of_all_ge hx35 cs x_min hge
    rw [heq]
    omega
  · rcases Nat.lt_or_ge (countHigh35 cs x_min) 17 with hle16_lt | hch_ge17
    · exfalso
      have hle16 : countHigh35 cs x_min ≤ 16 := by omega
      have hex := excursion35_odd_sum_le cs x_min 1 (Nat.le_refl _) (by omega) hv
        (fun h => absurd h hx35)
      have h10 : (1 : Nat) - 1 = 0 := rfl
      rw [h10] at hex
      have hst_le : staircase35Sum 0 (countHigh35 cs x_min) ≤ staircase35Sum 0 16 := by
        have hall := List.all_eq_true.mp staircase35_zero_mono_check (countHigh35 cs x_min)
          (List.mem_range.mpr (by omega))
        exact of_decide_eq_true hall
      have hlen_mul : cs.length * 35 ≤ 26 * 35 := Nat.mul_le_mul_right 35 hm26
      have hcap := staircase35_cap_check
      omega
    · omega

/-! ### Part C: Three-Tier Cycle Product Squeeze (`m ≤ 26` Kills Stage 13) -/

private abbrev X0_26 : Nat := 134217729
private abbrev X1_26 : Nat := 268435455
private abbrev X2_26 : Nat := 34359738368
private abbrev Meff_26 : Nat := 2147483664

private def countTier0 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if x + 1 < 2 ^ 28 then 1 else 0) + countTier0 rest (iterShortcut (a + b) x)

private def countTier1 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35 then 1 else 0) +
        countTier1 rest (iterShortcut (a + b) x)

private def countTier2 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ 35 < x + 1 then 1 else 0) + countTier2 rest (iterShortcut (a + b) x)

private theorem countTier0_add_high28 :
    ∀ (l : List (Nat × Nat)) (x : Nat), countTier0 l x + countHigh28 l x = l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    have ih' := ih (iterShortcut (a + b) x)
    simp only [countTier0, countHigh28, List.length_cons]
    by_cases h : 2 ^ 28 ≤ x + 1
    · have hlt : ¬ x + 1 < 2 ^ 28 := by omega
      simp only [hlt, h, ↓reduceIte]
      omega
    · have hlt : x + 1 < 2 ^ 28 := Nat.lt_of_not_ge h
      simp only [hlt, h, ↓reduceIte]
      omega

private theorem countTier0_add_tier1_add_high35 :
    ∀ (l : List (Nat × Nat)) (x : Nat),
      (countTier0 l x + countTier1 l x) + countHigh35 l x = l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    have ih' := ih (iterShortcut (a + b) x)
    simp only [countTier0, countTier1, countHigh35, List.length_cons]
    by_cases h28 : x + 1 < 2 ^ 28
    · have h35_pow : 2 ^ 28 < 2 ^ 35 := by decide
      have h1 : ¬ (2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35) := by omega
      have h2 : ¬ 2 ^ 35 < x + 1 := by omega
      simp only [h28, h1, h2, ↓reduceIte]
      omega
    · by_cases h35 : x + 1 ≤ 2 ^ 35
      · have h1 : 2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35 := ⟨Nat.le_of_not_lt h28, h35⟩
        have h2 : ¬ 2 ^ 35 < x + 1 := by omega
        have hi0 : (if x + 1 < 2 ^ 28 then 1 else 0) = 0 := by simp [h28]
        have hi1 : (if 2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35 then 1 else 0) = 1 := by simp [h1]
        have hi2 : (if 2 ^ 35 < x + 1 then 1 else 0) = 0 := by simp [h2]
        rw [hi0, hi1, hi2]
        omega
      · have hgt : 2 ^ 35 < x + 1 := Nat.lt_of_not_ge h35
        have h1 : ¬ (2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35) := by omega
        simp only [h28, h1, hgt, ↓reduceIte]
        omega

private theorem countTier2_eq_high35 :
    ∀ (l : List (Nat × Nat)) (x : Nat), countTier2 l x = countHigh35 l x := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    simp only [countTier2, countHigh35]
    rw [ih (iterShortcut (a + b) x)]

private theorem one_circuit_step_ge_47 (X a b x : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hx_ge : X ≤ x)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * X * iterShortcut (a + b) x ≤ 3 ^ a * (X + 1) * x := by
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
  have hle : 2 ^ (a + b) * iterShortcut (a + b) x ≤ 3 ^ a * (x + 1) :=
    Nat.le_trans (Nat.le_add_right _ (2 ^ a)) (Nat.le_of_eq h1c)
  have hm := Nat.mul_le_mul_right X hle
  have hprod : (x + 1) * X ≤ x * (X + 1) := by
    calc
      (x + 1) * X = x * X + 1 * X := Nat.add_mul x 1 X
      _ = x * X + X := by rw [Nat.one_mul]
      _ ≤ x * X + x := Nat.add_le_add_left hx_ge _
      _ = x * (X + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hr : 3 ^ a * ((x + 1) * X) ≤ 3 ^ a * (x * (X + 1)) := Nat.mul_le_mul_left _ hprod
  calc
    2 ^ (a + b) * X * iterShortcut (a + b) x
        = (2 ^ (a + b) * iterShortcut (a + b) x) * X := Nat.mul_right_comm _ _ _
    _ ≤ 3 ^ a * (x + 1) * X := hm
    _ = 3 ^ a * ((x + 1) * X) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ a * (x * (X + 1)) := hr
    _ = 3 ^ a * (X + 1) * x := by rw [Nat.mul_comm x (X + 1), ← Nat.mul_assoc]

private theorem three_tier_chain_aux :
    ∀ (l : List (Nat × Nat)) (x : Nat),
      AllStartsGe X0_26 l x →
      ValidCircuits l x →
      2 ^ totalStepsCircuits l *
          (X0_26 ^ countTier0 l x * X1_26 ^ countTier1 l x * X2_26 ^ countTier2 l x) *
          iterShortcut (totalStepsCircuits l) x ≤
        3 ^ totalOddCircuits l *
          ((X0_26 + 1) ^ countTier0 l x * (X1_26 + 1) ^ countTier1 l x *
            (X2_26 + 1) ^ countTier2 l x) * x := by
  intro l
  induction l with
  | nil =>
    intro x _ _
    simp [totalStepsCircuits, totalOddCircuits, countTier0, countTier1, countTier2, iterShortcut]
  | cons ab rest ih =>
    intro x hge hv
    rcases ab with ⟨a, b⟩
    obtain ⟨hx0, hge_rest⟩ := hge
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    let x' := iterShortcut (a + b) x
    have ih' := ih x' hge_rest hrest
    let L0 := X0_26 ^ countTier0 rest x'
    let L1 := X1_26 ^ countTier1 rest x'
    let L2 := X2_26 ^ countTier2 rest x'
    let R0 := (X0_26 + 1) ^ countTier0 rest x'
    let R1 := (X1_26 + 1) ^ countTier1 rest x'
    let R2 := (X2_26 + 1) ^ countTier2 rest x'
    have hstep_choice :
        (X : Nat) → X ≤ x →
        2 ^ (a + b) * X * x' ≤ 3 ^ a * (X + 1) * x :=
      fun X hX => one_circuit_step_ge_47 X a b x ha hb hX hodd heven
    have combine_step :
        ∀ (X c0 c1 c2 : Nat),
          X ≤ x →
          (X = X0_26 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 0) ∨
          (X = X1_26 ∧ c0 = 0 ∧ c1 = 1 ∧ c2 = 0) ∨
          (X = X2_26 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 1) →
          2 ^ (a + b + totalStepsCircuits rest) *
              (X0_26 ^ (c0 + countTier0 rest x') *
               X1_26 ^ (c1 + countTier1 rest x') *
               X2_26 ^ (c2 + countTier2 rest x')) *
              iterShortcut (a + b + totalStepsCircuits rest) x ≤
            3 ^ (a + totalOddCircuits rest) *
              ((X0_26 + 1) ^ (c0 + countTier0 rest x') *
               (X1_26 + 1) ^ (c1 + countTier1 rest x') *
               (X2_26 + 1) ^ (c2 + countTier2 rest x')) * x := by
      intro X c0 c1 c2 hX hcase
      have hs := hstep_choice X hX
      have hm1 := Nat.mul_le_mul_left (2 ^ (a + b) * X) ih'
      have hm3 := Nat.mul_le_mul_left (3 ^ totalOddCircuits rest * (R0 * R1 * R2)) hs
      have hX_split :
          X * (L0 * L1 * L2) =
            X0_26 ^ (c0 + countTier0 rest x') *
            X1_26 ^ (c1 + countTier1 rest x') *
            X2_26 ^ (c2 + countTier2 rest x') := by
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · dsimp [L0, L1, L2]
          calc
            X0_26 * (X0_26 ^ countTier0 rest x' * X1_26 ^ countTier1 rest x' * X2_26 ^ countTier2 rest x')
                = (X0_26 * (X0_26 ^ countTier0 rest x' * X1_26 ^ countTier1 rest x')) *
                    X2_26 ^ countTier2 rest x' := (Nat.mul_assoc _ _ _).symm
            _ = (X0_26 * X0_26 ^ countTier0 rest x' * X1_26 ^ countTier1 rest x') *
                    X2_26 ^ countTier2 rest x' := by rw [← Nat.mul_assoc X0_26]
            _ = X0_26 ^ (1 + countTier0 rest x') * X1_26 ^ (0 + countTier1 rest x') *
                    X2_26 ^ (0 + countTier2 rest x') := by
                  rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (X0_26 ^ countTier0 rest x') X0_26,
                    Nat.zero_add, Nat.zero_add]
        · dsimp [L0, L1, L2]
          calc
            X1_26 * (X0_26 ^ countTier0 rest x' * X1_26 ^ countTier1 rest x' * X2_26 ^ countTier2 rest x')
                = (X1_26 * (X0_26 ^ countTier0 rest x' * X1_26 ^ countTier1 rest x')) *
                    X2_26 ^ countTier2 rest x' := (Nat.mul_assoc _ _ _).symm
            _ = (X0_26 ^ countTier0 rest x' * (X1_26 * X1_26 ^ countTier1 rest x')) *
                    X2_26 ^ countTier2 rest x' := by rw [Nat.mul_left_comm X1_26]
            _ = X0_26 ^ (0 + countTier0 rest x') * X1_26 ^ (1 + countTier1 rest x') *
                    X2_26 ^ (0 + countTier2 rest x') := by
                  rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (X1_26 ^ countTier1 rest x') X1_26,
                    Nat.zero_add, Nat.zero_add]
        · dsimp [L0, L1, L2]
          rw [Nat.add_comm 1, Nat.pow_succ, Nat.zero_add, Nat.zero_add]
          exact (Nat.mul_comm X2_26 _).trans (Nat.mul_assoc _ _ X2_26)
      have hXp_split :
          (R0 * R1 * R2) * (X + 1) =
            (X0_26 + 1) ^ (c0 + countTier0 rest x') *
            (X1_26 + 1) ^ (c1 + countTier1 rest x') *
            (X2_26 + 1) ^ (c2 + countTier2 rest x') := by
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · dsimp [R0, R1, R2]
          calc
            (X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x' *
                  (X2_26 + 1) ^ countTier2 rest x' * (X0_26 + 1)
                = ((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    ((X2_26 + 1) ^ countTier2 rest x' * (X0_26 + 1)) := Nat.mul_assoc _ _ _
            _ = ((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    ((X0_26 + 1) * (X2_26 + 1) ^ countTier2 rest x') := by
                      rw [Nat.mul_comm ((X2_26 + 1) ^ _)]
            _ = (((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    (X0_26 + 1)) * (X2_26 + 1) ^ countTier2 rest x' := (Nat.mul_assoc _ _ _).symm
            _ = (((X0_26 + 1) ^ countTier0 rest x' * (X0_26 + 1)) *
                    (X1_26 + 1) ^ countTier1 rest x') * (X2_26 + 1) ^ countTier2 rest x' := by
                      rw [Nat.mul_right_comm ((X0_26 + 1) ^ _) ((X1_26 + 1) ^ _) (X0_26 + 1)]
            _ = (X0_26 + 1) ^ (1 + countTier0 rest x') * (X1_26 + 1) ^ (0 + countTier1 rest x') *
                    (X2_26 + 1) ^ (0 + countTier2 rest x') := by
                      rw [Nat.add_comm 1, Nat.pow_succ, Nat.zero_add, Nat.zero_add]
        · dsimp [R0, R1, R2]
          calc
            (X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x' *
                  (X2_26 + 1) ^ countTier2 rest x' * (X1_26 + 1)
                = ((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    ((X2_26 + 1) ^ countTier2 rest x' * (X1_26 + 1)) := Nat.mul_assoc _ _ _
            _ = ((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    ((X1_26 + 1) * (X2_26 + 1) ^ countTier2 rest x') := by
                      rw [Nat.mul_comm ((X2_26 + 1) ^ _)]
            _ = (((X0_26 + 1) ^ countTier0 rest x' * (X1_26 + 1) ^ countTier1 rest x') *
                    (X1_26 + 1)) * (X2_26 + 1) ^ countTier2 rest x' := (Nat.mul_assoc _ _ _).symm
            _ = ((X0_26 + 1) ^ countTier0 rest x' * ((X1_26 + 1) ^ countTier1 rest x' *
                    (X1_26 + 1))) * (X2_26 + 1) ^ countTier2 rest x' := by
                      rw [Nat.mul_assoc ((X0_26 + 1) ^ _)]
            _ = (X0_26 + 1) ^ (0 + countTier0 rest x') * (X1_26 + 1) ^ (1 + countTier1 rest x') *
                    (X2_26 + 1) ^ (0 + countTier2 rest x') := by
                      rw [Nat.add_comm 1, Nat.pow_succ, Nat.zero_add, Nat.zero_add]
        · dsimp [R0, R1, R2]
          rw [Nat.add_comm 1, Nat.pow_succ, Nat.zero_add, Nat.zero_add]
          exact Nat.mul_assoc _ _ _
      have hL_eq :
          2 ^ (a + b + totalStepsCircuits rest) *
              (X0_26 ^ (c0 + countTier0 rest x') *
               X1_26 ^ (c1 + countTier1 rest x') *
               X2_26 ^ (c2 + countTier2 rest x')) *
              iterShortcut (a + b + totalStepsCircuits rest) x =
            (2 ^ (a + b) * X) * (2 ^ totalStepsCircuits rest * (L0 * L1 * L2) *
              iterShortcut (totalStepsCircuits rest) x') := by
        rw [← hX_split, Nat.pow_add, iterShortcut_add]
        dsimp [x']
        calc
          2 ^ (a + b) * 2 ^ totalStepsCircuits rest * (X * (L0 * L1 * L2)) *
              iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x)
              = (2 ^ (a + b) * X) * (2 ^ totalStepsCircuits rest * (L0 * L1 * L2)) *
                  iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) := by
                    rw [Nat.mul_assoc (2 ^ (a + b)) (2 ^ totalStepsCircuits rest),
                      Nat.mul_left_comm (2 ^ totalStepsCircuits rest) X (L0 * L1 * L2),
                      ← Nat.mul_assoc (2 ^ (a + b)) X]
          _ = (2 ^ (a + b) * X) * (2 ^ totalStepsCircuits rest * (L0 * L1 * L2) *
                iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x)) := by
                  rw [Nat.mul_assoc]
      have hm2_eq :
          (2 ^ (a + b) * X) * (3 ^ totalOddCircuits rest * (R0 * R1 * R2) * x') =
            (3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (2 ^ (a + b) * X * x') := by
        calc
          (2 ^ (a + b) * X) * (3 ^ totalOddCircuits rest * (R0 * R1 * R2) * x')
              = (2 ^ (a + b) * X) * ((3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * x') := rfl
          _ = ((2 ^ (a + b) * X) * (3 ^ totalOddCircuits rest * (R0 * R1 * R2))) * x' :=
                (Nat.mul_assoc _ _ _).symm
          _ = ((3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (2 ^ (a + b) * X)) * x' := by
                rw [Nat.mul_comm (2 ^ (a + b) * X)]
          _ = (3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (2 ^ (a + b) * X * x') :=
                Nat.mul_assoc _ _ _
      have hR_eq :
          (3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (3 ^ a * (X + 1) * x) =
            3 ^ (a + totalOddCircuits rest) *
              ((X0_26 + 1) ^ (c0 + countTier0 rest x') *
               (X1_26 + 1) ^ (c1 + countTier1 rest x') *
               (X2_26 + 1) ^ (c2 + countTier2 rest x')) * x := by
        rw [← hXp_split, Nat.pow_add]
        calc
          (3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (3 ^ a * (X + 1) * x)
              = ((3 ^ totalOddCircuits rest * (R0 * R1 * R2)) * (3 ^ a * (X + 1))) * x :=
                  (Nat.mul_assoc _ _ x).symm
          _ = ((3 ^ a * 3 ^ totalOddCircuits rest) * ((R0 * R1 * R2) * (X + 1))) * x := by
                  rw [Nat.mul_assoc (3 ^ totalOddCircuits rest),
                    Nat.mul_left_comm (R0 * R1 * R2) (3 ^ a) (X + 1),
                    ← Nat.mul_assoc (3 ^ totalOddCircuits rest) (3 ^ a),
                    Nat.mul_comm (3 ^ totalOddCircuits rest) (3 ^ a),
                    Nat.mul_assoc (3 ^ a * 3 ^ totalOddCircuits rest)]
      rw [hL_eq]
      exact Nat.le_trans hm1 (Nat.le_trans (by rw [hm2_eq]; exact hm3) (Nat.le_of_eq hR_eq))
    by_cases h28 : x + 1 < 2 ^ 28
    · have h35_pow : 2 ^ 28 < 2 ^ 35 := by decide
      have h1 : ¬ (2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35) := by omega
      have h2 : ¬ 2 ^ 35 < x + 1 := by omega
      simp only [totalStepsCircuits, totalOddCircuits, countTier0, countTier1, countTier2,
        h28, h1, h2, ↓reduceIte]
      exact combine_step X0_26 1 0 0 hx0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · by_cases h35 : x + 1 ≤ 2 ^ 35
      · have h1 : 2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35 := ⟨Nat.le_of_not_lt h28, h35⟩
        have h2 : ¬ 2 ^ 35 < x + 1 := by omega
        have hx1 : X1_26 ≤ x := by
          have h28_val : (2 : Nat) ^ 28 = 268435456 := by decide
          have hX1v : X1_26 = 268435455 := rfl
          omega
        simp only [totalStepsCircuits, totalOddCircuits, countTier0, countTier1, countTier2,
          h28, h1, h2, ↓reduceIte]
        exact combine_step X1_26 0 1 0 hx1 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      · have hgt : 2 ^ 35 < x + 1 := Nat.lt_of_not_ge h35
        have h1 : ¬ (2 ^ 28 ≤ x + 1 ∧ x + 1 ≤ 2 ^ 35) := by omega
        have hx2 : X2_26 ≤ x := by
          have h35_val : (2 : Nat) ^ 35 = 34359738368 := by decide
          have hX2v : X2_26 = 34359738368 := rfl
          omega
        simp only [totalStepsCircuits, totalOddCircuits, countTier0, countTier1, countTier2,
          h28, h1, hgt, ↓reduceIte]
        exact combine_step X2_26 0 0 1 hx2 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

private theorem ratio_pow_weaken {u v k1 k2 : Nat} (huv : u ≤ v) (hk : k1 ≤ k2) :
    u ^ k2 * v ^ k1 ≤ u ^ k1 * v ^ k2 := by
  have hsplit : k2 = k1 + (k2 - k1) := by omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  have hud : u ^ (k2 - k1) ≤ v ^ (k2 - k1) := pow_le_pow_left_47 huv
  calc
    u ^ k1 * u ^ (k2 - k1) * v ^ k1 = (u ^ k1 * v ^ k1) * u ^ (k2 - k1) :=
        Nat.mul_right_comm _ _ _
    _ ≤ (u ^ k1 * v ^ k1) * v ^ (k2 - k1) := Nat.mul_le_mul_left _ hud
    _ = u ^ k1 * (v ^ k1 * v ^ (k2 - k1)) := Nat.mul_assoc _ _ _

private theorem x0_x1_mono_check :
    ((List.range 9).all (fun c0 =>
      (List.range (10 - c0)).all (fun c1 =>
        decide (((X0_26 + 1) ^ c0 * (X1_26 + 1) ^ c1) * (X0_26 ^ 8 * X1_26 ^ 1) ≤
          (X0_26 ^ c0 * X1_26 ^ c1) * ((X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1))))) = true := by
  decide

set_option exponentiation.threshold 2048 in
private theorem tier_collapse_26 :
    (Meff_26 - 138) * ((X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1 * (X2_26 + 1) ^ 26) ≤
      Meff_26 * (X0_26 ^ 8 * X1_26 ^ 1 * X2_26 ^ 26) := by
  decide

private theorem three_tier_weight_mono (c0 c1 c2 : Nat)
    (hc0 : c0 ≤ 8) (hc01 : c0 + c1 ≤ 9) (hc2 : c2 ≤ 26) :
    ((X0_26 + 1) ^ c0 * (X1_26 + 1) ^ c1 * (X2_26 + 1) ^ c2) *
        (X0_26 ^ 8 * X1_26 ^ 1 * X2_26 ^ 26) ≤
      (X0_26 ^ c0 * X1_26 ^ c1 * X2_26 ^ c2) *
        ((X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1 * (X2_26 + 1) ^ 26) := by
  have h01 : ((X0_26 + 1) ^ c0 * (X1_26 + 1) ^ c1) * (X0_26 ^ 8 * X1_26 ^ 1) ≤
      (X0_26 ^ c0 * X1_26 ^ c1) * ((X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1) := by
    have hA := List.all_eq_true.mp x0_x1_mono_check c0 (List.mem_range.mpr (by omega))
    have hB := List.all_eq_true.mp hA c1 (List.mem_range.mpr (by omega))
    exact of_decide_eq_true hB
  have h2 : (X2_26 + 1) ^ c2 * X2_26 ^ 26 ≤ X2_26 ^ c2 * (X2_26 + 1) ^ 26 := by
    have h := ratio_pow_weaken (u := X2_26) (v := X2_26 + 1) (by omega) hc2
    rwa [Nat.mul_comm (X2_26 ^ 26)] at h
  have hmul := Nat.mul_le_mul h01 h2
  let A0 := (X0_26 + 1) ^ c0 * (X1_26 + 1) ^ c1
  let B0 := (X2_26 + 1) ^ c2
  let C0 := X0_26 ^ 8 * X1_26 ^ 1
  let D0 := X2_26 ^ 26
  have hL : (A0 * B0) * (C0 * D0) = (A0 * C0) * (B0 * D0) := by
    calc
      (A0 * B0) * (C0 * D0)
          = A0 * (B0 * (C0 * D0)) := Nat.mul_assoc A0 B0 (C0 * D0)
      _ = A0 * ((C0 * B0) * D0) := by rw [← Nat.mul_assoc B0 C0 D0, Nat.mul_comm B0 C0]
      _ = A0 * (C0 * (B0 * D0)) := by rw [Nat.mul_assoc C0 B0 D0]
      _ = (A0 * C0) * (B0 * D0) := (Nat.mul_assoc A0 C0 (B0 * D0)).symm
  let A1 := X0_26 ^ c0 * X1_26 ^ c1
  let B1 := X2_26 ^ c2
  let C1 := (X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1
  let D1 := (X2_26 + 1) ^ 26
  have hR : (A1 * C1) * (B1 * D1) = (A1 * B1) * (C1 * D1) := by
    calc
      (A1 * C1) * (B1 * D1)
          = A1 * (C1 * (B1 * D1)) := Nat.mul_assoc A1 C1 (B1 * D1)
      _ = A1 * ((B1 * C1) * D1) := by rw [← Nat.mul_assoc C1 B1 D1, Nat.mul_comm C1 B1]
      _ = A1 * (B1 * (C1 * D1)) := by rw [Nat.mul_assoc B1 C1 D1]
      _ = (A1 * B1) * (C1 * D1) := (Nat.mul_assoc A1 B1 (C1 * D1)).symm
  change (A0 * C0) * (B0 * D0) ≤ (A1 * C1) * (B1 * D1) at hmul
  change (A0 * B0) * (C0 * D0) ≤ (A1 * B1) * (C1 * D1)
  rw [hL, ← hR]
  exact hmul

/-- Three-Tier Cycle Product Squeeze for `m ≤ 26`: forces
    `2 ^ S * (Meff_26 - 138) ≤ 3 ^ A * Meff_26` where `Meff_26 = 2,147,483,664`. -/
theorem m_le_26_three_tier_squeeze
    (cs : List (Nat × Nat)) (x_min : Nat)
    (_hne : cs ≠ []) (hm26 : cs.length ≤ 26) (hx_pos : 1 ≤ x_min)
    (h134 : AllStartsGe 134217729 cs x_min)
    (hge : AllStartsGe x_min cs x_min)
    (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    2 ^ totalStepsCircuits cs * (Meff_26 - 138) ≤ 3 ^ totalOddCircuits cs * Meff_26 := by
  have hchain := three_tier_chain_aux cs x_min h134 hv
  rw [hcyc] at hchain
  have hsand := Nat.le_of_mul_le_mul_right hchain hx_pos
  have h0_sum := countTier0_add_high28 cs x_min
  have h01_sum := countTier0_add_tier1_add_high35 cs x_min
  have h2_eq := countTier2_eq_high35 cs x_min
  have hlow8 := m_le_26_low28_le_8 cs x_min hm26 h134 hge hv hA
  have hnon9 := m_le_26_nonHigh35_le_9 cs x_min hm26 hge hv hA
  have hc0 : countTier0 cs x_min ≤ 8 := by omega
  have hc01 : countTier0 cs x_min + countTier1 cs x_min ≤ 9 := by omega
  have hc2 : countTier2 cs x_min ≤ 26 := by omega
  have hwm := three_tier_weight_mono (countTier0 cs x_min) (countTier1 cs x_min)
    (countTier2 cs x_min) hc0 hc01 hc2
  let W_lo := X0_26 ^ countTier0 cs x_min * X1_26 ^ countTier1 cs x_min * X2_26 ^ countTier2 cs x_min
  let W_hi := (X0_26 + 1) ^ countTier0 cs x_min * (X1_26 + 1) ^ countTier1 cs x_min *
    (X2_26 + 1) ^ countTier2 cs x_min
  let B_lo := X0_26 ^ 8 * X1_26 ^ 1 * X2_26 ^ 26
  let B_hi := (X0_26 + 1) ^ 8 * (X1_26 + 1) ^ 1 * (X2_26 + 1) ^ 26
  have hm1 : (2 ^ totalStepsCircuits cs * (Meff_26 - 138)) * (W_lo * B_hi) ≤
      (3 ^ totalOddCircuits cs * W_hi) * ((Meff_26 - 138) * B_hi) := by
    have hL : (2 ^ totalStepsCircuits cs * (Meff_26 - 138)) * (W_lo * B_hi) =
        (2 ^ totalStepsCircuits cs * W_lo) * ((Meff_26 - 138) * B_hi) := by
      rw [Nat.mul_assoc (2 ^ totalStepsCircuits cs), Nat.mul_left_comm (Meff_26 - 138) W_lo B_hi,
        ← Nat.mul_assoc (2 ^ totalStepsCircuits cs) W_lo ((Meff_26 - 138) * B_hi)]
    rw [hL]
    exact Nat.mul_le_mul_right ((Meff_26 - 138) * B_hi) hsand
  have hm2 : (3 ^ totalOddCircuits cs * W_hi) * ((Meff_26 - 138) * B_hi) ≤
      (3 ^ totalOddCircuits cs * Meff_26) * (W_hi * B_lo) := by
    have hstep := Nat.mul_le_mul_left (3 ^ totalOddCircuits cs * W_hi) tier_collapse_26
    have hR : (3 ^ totalOddCircuits cs * W_hi) * (Meff_26 * B_lo) =
        (3 ^ totalOddCircuits cs * Meff_26) * (W_hi * B_lo) := by
      rw [Nat.mul_assoc (3 ^ totalOddCircuits cs), Nat.mul_left_comm W_hi Meff_26 B_lo,
        ← Nat.mul_assoc (3 ^ totalOddCircuits cs) Meff_26 (W_hi * B_lo)]
    exact Nat.le_trans hstep (Nat.le_of_eq hR)
  have hm3 : (3 ^ totalOddCircuits cs * Meff_26) * (W_hi * B_lo) ≤
      (3 ^ totalOddCircuits cs * Meff_26) * (W_lo * B_hi) :=
    Nat.mul_le_mul_left _ hwm
  have htot := Nat.le_trans hm1 (Nat.le_trans hm2 hm3)
  have hpos_WB : 0 < W_lo * B_hi := by
    dsimp [W_lo, B_hi]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (one_le_pow_pos X0_26 _ (by decide))
        (one_le_pow_pos X1_26 _ (by decide))) (one_le_pow_pos X2_26 _ (by decide)))
      (Nat.mul_pos (Nat.mul_pos (one_le_pow_pos (X0_26 + 1) _ (by decide))
        (one_le_pow_pos (X1_26 + 1) _ (by decide))) (one_le_pow_pos (X2_26 + 1) _ (by decide)))
  exact Nat.le_of_mul_le_mul_right htot hpos_WB

/-! ### Part D: `m ≤ 26` Super-Convergent `29.91T` Cascade & Laurent / Rhin Closure -/

private theorem mul_sub_ge_base_47 (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_47 (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_47 M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem stern_brocot_pos_gap_47 (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_47 (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_47 hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_47 hratio hp
    omega

private theorem cf_propagate_step_47
    (B1 B2 p0 q0 p1 q1 p2 q2 a D R0_lo R0_hi R1_lo R1_hi R2_lo R2_hi : Nat)
    (hD : 1 ≤ D) (hR1_lo : 1 ≤ R1_lo) (hR1_hi : 1 ≤ R1_hi)
    (hp : p0 + p1 * a = p2) (hq : q0 + q1 * a = q2)
    (h0_lo : B1 ^ q0 * R0_lo ≤ B2 ^ p0 * D)
    (h0_hi : B2 ^ p0 * D ≤ B1 ^ q0 * R0_hi)
    (h1_lo : B2 ^ p1 * R1_lo ≤ B1 ^ q1 * D)
    (h1_hi : B1 ^ q1 * D ≤ B2 ^ p1 * R1_hi)
    (hr_lo : R2_lo * (D * R1_hi ^ a) ≤ D * (R0_lo * D ^ a))
    (hr_hi : D * (R0_hi * D ^ a) ≤ R2_hi * (D * R1_lo ^ a)) :
    B1 ^ q2 * R2_lo ≤ B2 ^ p2 * D ∧ B2 ^ p2 * D ≤ B1 ^ q2 * R2_hi := by
  refine ⟨?_, ?_⟩
  · have h1a := pow_le_pow_left_47 (e := a) h1_hi
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h0_lo h1a
    have hL :
        (B1 ^ q0 * R0_lo) * (B1 ^ (q1 * a) * D ^ a) =
          B1 ^ q2 * (R0_lo * D ^ a) := by
      calc
        (B1 ^ q0 * R0_lo) * (B1 ^ (q1 * a) * D ^ a)
            = (B1 ^ q0 * B1 ^ (q1 * a)) * (R0_lo * D ^ a) := by
                rw [Nat.mul_assoc (B1 ^ q0), Nat.mul_left_comm R0_lo, ← Nat.mul_assoc]
        _ = B1 ^ q2 * (R0_lo * D ^ a) := by rw [← Nat.pow_add, hq]
    have hR :
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_hi ^ a) =
          B2 ^ p2 * (D * R1_hi ^ a) := by
      calc
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_hi ^ a)
            = (B2 ^ p0 * B2 ^ (p1 * a)) * (D * R1_hi ^ a) := by
                rw [Nat.mul_assoc (B2 ^ p0), Nat.mul_left_comm D, ← Nat.mul_assoc]
        _ = B2 ^ p2 * (D * R1_hi ^ a) := by rw [← Nat.pow_add, hp]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left (B1 ^ q2) hr_lo
    have hs2 := Nat.mul_le_mul_left D hprod
    have hL_tot :
        B1 ^ q2 * (R2_lo * (D * R1_hi ^ a)) =
          (B1 ^ q2 * R2_lo) * (D * R1_hi ^ a) := (Nat.mul_assoc _ _ _).symm
    have hmid :
        B1 ^ q2 * (D * (R0_lo * D ^ a)) =
          D * (B1 ^ q2 * (R0_lo * D ^ a)) := Nat.mul_left_comm _ _ _
    have hR_tot :
        D * (B2 ^ p2 * (D * R1_hi ^ a)) =
          (B2 ^ p2 * D) * (D * R1_hi ^ a) := by
      rw [Nat.mul_left_comm D (B2 ^ p2), ← Nat.mul_assoc]
    have htot := Nat.le_trans hs1 (by rw [hmid]; exact hs2)
    rw [hL_tot, hR_tot] at htot
    have hpos : 0 < D * R1_hi ^ a := Nat.mul_pos hD (one_le_pow_pos R1_hi a hR1_hi)
    exact Nat.le_of_mul_le_mul_right htot hpos
  · have h1a := pow_le_pow_left_47 (e := a) h1_lo
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h1a h0_hi
    have hL :
        (B2 ^ (p1 * a) * R1_lo ^ a) * (B2 ^ p0 * D) =
          B2 ^ p2 * (D * R1_lo ^ a) := by
      calc
        (B2 ^ (p1 * a) * R1_lo ^ a) * (B2 ^ p0 * D)
            = (B2 ^ p0 * B2 ^ (p1 * a)) * (D * R1_lo ^ a) := by
                rw [Nat.mul_comm (B2 ^ (p1 * a) * R1_lo ^ a),
                    Nat.mul_assoc (B2 ^ p0), Nat.mul_left_comm D, ← Nat.mul_assoc]
        _ = B2 ^ p2 * (D * R1_lo ^ a) := by rw [← Nat.pow_add, hp]
    have hR :
        (B1 ^ (q1 * a) * D ^ a) * (B1 ^ q0 * R0_hi) =
          B1 ^ q2 * (R0_hi * D ^ a) := by
      calc
        (B1 ^ (q1 * a) * D ^ a) * (B1 ^ q0 * R0_hi)
            = (B1 ^ q0 * B1 ^ (q1 * a)) * (R0_hi * D ^ a) := by
                rw [Nat.mul_comm (B1 ^ (q1 * a) * D ^ a),
                    Nat.mul_assoc (B1 ^ q0), Nat.mul_left_comm R0_hi, ← Nat.mul_assoc]
        _ = B1 ^ q2 * (R0_hi * D ^ a) := by rw [← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left D hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hL_tot :
        D * (B2 ^ p2 * (D * R1_lo ^ a)) =
          (B2 ^ p2 * D) * (D * R1_lo ^ a) := by
      rw [Nat.mul_left_comm D (B2 ^ p2), ← Nat.mul_assoc]
    have hmid :
        D * (B1 ^ q2 * (R0_hi * D ^ a)) =
          B1 ^ q2 * (D * (R0_hi * D ^ a)) := Nat.mul_left_comm _ _ _
    have hR_tot :
        B1 ^ q2 * (R2_hi * (D * R1_lo ^ a)) =
          (B1 ^ q2 * R2_hi) * (D * R1_lo ^ a) := (Nat.mul_assoc _ _ _).symm
    have htot := Nat.le_trans (by rw [← hmid]; exact hs1) hs2
    rw [hL_tot, hR_tot] at htot
    have hpos : 0 < D * R1_lo ^ a := Nat.mul_pos hD (one_le_pow_pos R1_lo a hR1_lo)
    exact Nat.le_of_mul_le_mul_right htot hpos

set_option exponentiation.threshold 524288 in
private theorem c12_128_lo_47 : 2 ^ 176251 * R12_lo_47 ≤ 3 ^ 111202 * D128_47 := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_128_hi_47 : 3 ^ 111202 * D128_47 ≤ 2 ^ 176251 * R12_hi_47 := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_lo_47 : 3 ^ 190537 * R13_lo_47 ≤ 2 ^ 301994 * D128_47 := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_hi_47 : 2 ^ 301994 * D128_47 ≤ 3 ^ 190537 * R13_hi_47 := by decide

private theorem c14_128_bounds_47 :
    2 ^ 16785921 * R14_lo_47 ≤ 3 ^ 10590737 * D128_47 ∧
    3 ^ 10590737 * D128_47 ≤ 2 ^ 16785921 * R14_hi_47 :=
  cf_propagate_step_47 2 3 111202 176251 190537 301994 10590737 16785921 55 D128_47
    R12_lo_47 R12_hi_47 R13_lo_47 R13_hi_47 R14_lo_47 R14_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c12_128_lo_47 c12_128_hi_47 c13_128_lo_47 c13_128_hi_47
    (by decide) (by decide)

private theorem c15_128_bounds_47 :
    3 ^ 10781274 * R15_lo_47 ≤ 2 ^ 17087915 * D128_47 ∧
    2 ^ 17087915 * D128_47 ≤ 3 ^ 10781274 * R15_hi_47 :=
  cf_propagate_step_47 3 2 301994 190537 16785921 10590737 17087915 10781274 1 D128_47
    R13_lo_47 R13_hi_47 R14_lo_47 R14_hi_47 R15_lo_47 R15_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c13_128_lo_47 c13_128_hi_47 c14_128_bounds_47.1 c14_128_bounds_47.2
    (by decide) (by decide)

private theorem c16_128_bounds_47 :
    2 ^ 85137581 * R16_lo_47 ≤ 3 ^ 53715833 * D128_47 ∧
    3 ^ 53715833 * D128_47 ≤ 2 ^ 85137581 * R16_hi_47 :=
  cf_propagate_step_47 2 3 10590737 16785921 10781274 17087915 53715833 85137581 4 D128_47
    R14_lo_47 R14_hi_47 R15_lo_47 R15_hi_47 R16_lo_47 R16_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c14_128_bounds_47.1 c14_128_bounds_47.2
    c15_128_bounds_47.1 c15_128_bounds_47.2 (by decide) (by decide)

private theorem c17_128_bounds_47 :
    3 ^ 171928773 * R17_lo_47 ≤ 2 ^ 272500658 * D128_47 ∧
    2 ^ 272500658 * D128_47 ≤ 3 ^ 171928773 * R17_hi_47 :=
  cf_propagate_step_47 3 2 17087915 10781274 85137581 53715833 272500658 171928773 3 D128_47
    R15_lo_47 R15_hi_47 R16_lo_47 R16_hi_47 R17_lo_47 R17_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c15_128_bounds_47.1 c15_128_bounds_47.2
    c16_128_bounds_47.1 c16_128_bounds_47.2 (by decide) (by decide)

private theorem c18_128_bounds_47 :
    2 ^ 357638239 * R18_lo_47 ≤ 3 ^ 225644606 * D128_47 ∧
    3 ^ 225644606 * D128_47 ≤ 2 ^ 357638239 * R18_hi_47 :=
  cf_propagate_step_47 2 3 53715833 85137581 171928773 272500658 225644606 357638239 1 D128_47
    R16_lo_47 R16_hi_47 R17_lo_47 R17_hi_47 R18_lo_47 R18_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c16_128_bounds_47.1 c16_128_bounds_47.2
    c17_128_bounds_47.1 c17_128_bounds_47.2 (by decide) (by decide)

private theorem c19_128_bounds_47 :
    3 ^ 397573379 * R19_lo_47 ≤ 2 ^ 630138897 * D128_47 ∧
    2 ^ 630138897 * D128_47 ≤ 3 ^ 397573379 * R19_hi_47 :=
  cf_propagate_step_47 3 2 272500658 171928773 357638239 225644606 630138897 397573379 1 D128_47
    R17_lo_47 R17_hi_47 R18_lo_47 R18_hi_47 R19_lo_47 R19_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c17_128_bounds_47.1 c17_128_bounds_47.2
    c18_128_bounds_47.1 c18_128_bounds_47.2 (by decide) (by decide)

private theorem c20_128_bounds_47 :
    2 ^ 9809721694 * R20_lo_47 ≤ 3 ^ 6189245291 * D128_47 ∧
    3 ^ 6189245291 * D128_47 ≤ 2 ^ 9809721694 * R20_hi_47 :=
  cf_propagate_step_47 2 3 225644606 357638239 397573379 630138897 6189245291 9809721694 15 D128_47
    R18_lo_47 R18_hi_47 R19_lo_47 R19_hi_47 R20_lo_47 R20_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c18_128_bounds_47.1 c18_128_bounds_47.2
    c19_128_bounds_47.1 c19_128_bounds_47.2 (by decide) (by decide)

private theorem c21_128_bounds_47 :
    3 ^ 6586818670 * R21_lo_47 ≤ 2 ^ 10439860591 * D128_47 ∧
    2 ^ 10439860591 * D128_47 ≤ 3 ^ 6586818670 * R21_hi_47 :=
  cf_propagate_step_47 3 2 630138897 397573379 9809721694 6189245291 10439860591 6586818670 1 D128_47
    R19_lo_47 R19_hi_47 R20_lo_47 R20_hi_47 R21_lo_47 R21_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c19_128_bounds_47.1 c19_128_bounds_47.2
    c20_128_bounds_47.1 c20_128_bounds_47.2 (by decide) (by decide)

private theorem c22_128_bounds_47 :
    2 ^ 103768467013 * R22_lo_47 ≤ 3 ^ 65470613321 * D128_47 ∧
    3 ^ 65470613321 * D128_47 ≤ 2 ^ 103768467013 * R22_hi_47 :=
  cf_propagate_step_47 2 3 6189245291 9809721694 6586818670 10439860591 65470613321 103768467013 9 D128_47
    R20_lo_47 R20_hi_47 R21_lo_47 R21_hi_47 R22_lo_47 R22_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c20_128_bounds_47.1 c20_128_bounds_47.2
    c21_128_bounds_47.1 c21_128_bounds_47.2 (by decide) (by decide)

private theorem c23_128_bounds_47 :
    3 ^ 137528045312 * R23_lo_47 ≤ 2 ^ 217976794617 * D128_47 ∧
    2 ^ 217976794617 * D128_47 ≤ 3 ^ 137528045312 * R23_hi_47 :=
  cf_propagate_step_47 3 2 10439860591 6586818670 103768467013 65470613321 217976794617 137528045312 2 D128_47
    R21_lo_47 R21_hi_47 R22_lo_47 R22_hi_47 R23_lo_47 R23_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c21_128_bounds_47.1 c21_128_bounds_47.2
    c22_128_bounds_47.1 c22_128_bounds_47.2 (by decide) (by decide)

private theorem c24_128_bounds_47 :
    2 ^ 1193652440098 * R24_lo_47 ≤ 3 ^ 753110839881 * D128_47 ∧
    3 ^ 753110839881 * D128_47 ≤ 2 ^ 1193652440098 * R24_hi_47 :=
  cf_propagate_step_47 2 3 65470613321 103768467013 137528045312 217976794617 753110839881 1193652440098 5 D128_47
    R22_lo_47 R22_hi_47 R23_lo_47 R23_hi_47 R24_lo_47 R24_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c22_128_bounds_47.1 c22_128_bounds_47.2
    c23_128_bounds_47.1 c23_128_bounds_47.2 (by decide) (by decide)

private theorem c25_128_bounds_47 :
    3 ^ 5409303924479 * R25_lo_47 ≤ 2 ^ 8573543875303 * D128_47 ∧
    2 ^ 8573543875303 * D128_47 ≤ 3 ^ 5409303924479 * R25_hi_47 :=
  cf_propagate_step_47 3 2 217976794617 137528045312 1193652440098 753110839881 8573543875303 5409303924479 7 D128_47
    R23_lo_47 R23_hi_47 R24_lo_47 R24_hi_47 R25_lo_47 R25_hi_47 (by decide) (by decide) (by decide)
    (by decide) (by decide) c23_128_bounds_47.1 c23_128_bounds_47.2
    c24_128_bounds_47.1 c24_128_bounds_47.2 (by decide) (by decide)

private theorem conv_strict_of_scaled_47 {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident_47 (pL qL pU qU A S u v : Nat)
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

private theorem unimodular_ray_ident_47 (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident_47 pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance_47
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
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled_47 (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled_47 (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_47 pL qL A S hA hL_strict hratio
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
      have hU_A := pow_lt_pow_base_47 hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_47 (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_47 (e := pU) hlin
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
    have hbern := gen_bernoulli_sub_47 M m pU hm_lt_M
    have hL_b : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) ≤
        M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
      have hm := Nat.mul_le_mul_left (2 * 3 ^ (pU * A)) hbern
      have hL1 : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) =
          (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
        calc
          (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU)
              = 2 * ((M - pU * m) * (3 ^ (pU * A) * M ^ pU)) := Nat.mul_assoc _ _ _
          _ = 2 * (3 ^ (pU * A) * ((M - pU * m) * M ^ pU)) := by
                rw [Nat.mul_left_comm (M - pU * m)]
          _ = (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (M - pU * m) (M ^ pU)]
      have hR1 : (2 * 3 ^ (pU * A)) * (M * (M - m) ^ pU) =
          M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
        rw [Nat.mul_left_comm (2 * 3 ^ (pU * A)) M ((M - m) ^ pU)]
      rw [← hL1, hR1] at hm
      exact hm
    have hR_b : M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) < M * (3 ^ (pU * A) * M ^ pU) :=
      Nat.mul_lt_mul_of_pos_left hcomb (by omega)
    have htot := Nat.lt_of_le_of_lt hL_b hR_b
    have hfin := Nat.lt_of_mul_lt_mul_right htot
    have hOv' : 2 * (pU * m) < M := by rwa [← Nat.mul_assoc]
    omega
  · rcases Nat.eq_or_lt_of_le hNonOv with hRay_eq | hInt
    · exfalso
      let u := pL * S - qL * A
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      obtain ⟨hA_u, hS_u⟩ := unimodular_ray_ident_47 pL qL pU qU A S u hdet rfl (by omega) hRay_eq
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_47 (e := u) hU_lo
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
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_47 (by omega)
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
        stage_unimodular_ident_47 pL qL pU qU A S u v hdet rfl rfl (by omega) (by omega)
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_47 (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_47 (e := u) hU_hi
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
          have hprod := Nat.mul_le_mul hU_u hL_v
          have hL_id :
              (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v) =
                2 ^ S * (D ^ u * L_lo ^ v) := by
            calc
              (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v)
                  = (2 ^ (qU * u) * 2 ^ (qL * v)) * (D ^ u * L_lo ^ v) := by
                      rw [Nat.mul_assoc (2 ^ (qU * u)), Nat.mul_left_comm (D ^ u), ← Nat.mul_assoc]
              _ = 2 ^ S * (D ^ u * L_lo ^ v) := by rw [← Nat.pow_add, ← hS_uv]
          have hR_id :
              (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v) =
                3 ^ A * (U_hi ^ u * D ^ v) := by
            calc
              (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v)
                  = (3 ^ (pU * u) * 3 ^ (pL * v)) * (U_hi ^ u * D ^ v) := by
                      rw [Nat.mul_assoc (3 ^ (pU * u)), Nat.mul_left_comm (U_hi ^ u), ← Nat.mul_assoc]
              _ = 3 ^ A * (U_hi ^ u * D ^ v) := by rw [← Nat.pow_add, ← hA_uv]
          rw [hL_id, hR_id] at hprod
          have hL_pos : 0 < D ^ u * L_lo ^ v :=
            Nat.mul_pos (one_le_pow_pos D u hD) (one_le_pow_pos L_lo v (by omega))
          have hlt3 := Nat.mul_lt_mul_of_pos_right hratio hL_pos
          have hltA := Nat.lt_of_lt_of_le hlt3 hprod
          have hcancelA := Nat.lt_of_mul_lt_mul_left hltA
          have hMult_v := pow_lt_pow_base_47 hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_47 (e := a_next * v - u) hU_hi_gt
          have hmul_c :
              (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) <
                (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) :=
            Nat.mul_lt_mul_of_pos_right hcancelA (one_le_pow_pos D _ hD)
          have hL_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) = D ^ (a_next * v) * L_lo ^ v := by
            calc
              (D ^ u * L_lo ^ v) * D ^ (a_next * v - u)
                  = (D ^ u * D ^ (a_next * v - u)) * L_lo ^ v := by
                      rw [Nat.mul_right_comm (D ^ u) (L_lo ^ v)]
              _ = D ^ (a_next * v) * L_lo ^ v := by rw [← Nat.pow_add, ← hsp]
          have hR_c : (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) ≤ U_hi ^ (a_next * v) * D ^ v := by
            calc
              (U_hi ^ u * D ^ v) * D ^ (a_next * v - u)
                  = (U_hi ^ u * D ^ (a_next * v - u)) * D ^ v := by
                      rw [Nat.mul_right_comm (U_hi ^ u) (D ^ v)]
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

private theorem allOddSteps_collatz_eq_47 (a x : Nat) (hodd : AllOddSteps a x) :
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
    rw [h2a, iterCollatz_add, h2s]
    exact iha (shortcutStep x) hr'

private theorem allEvenSteps_collatz_eq_47 (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_47 (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_47 :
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
    have hr := allOddSteps_collatz_eq_47 a x hodd
    have hf := allEvenSteps_collatz_eq_47 b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_47 (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem allStartsGe_of_all_collatz_47 (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x → (∀ j, X ≤ iterCollatz j x) → AllStartsGe X cs x := by
  intro cs
  induction cs with
  | nil => intro _ _ _; trivial
  | cons ab rest ih =>
    intro x hv hcol
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hx_ge : X ≤ x := by simpa [iterCollatz] using hcol 0
    have hr := allOddSteps_collatz_eq_47 a x hodd
    have hf := allEvenSteps_collatz_eq_47 b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    refine ⟨hx_ge, ih (iterShortcut (a + b) x) hrest ?_⟩
    intro j
    rw [← hstep, ← iterCollatz_add]
    exact hcol ((2 * a + b) + j)

private theorem linear_squeeze_lift_M_47 (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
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

private theorem stage13_ov_26 : 2 * 190537 * 138 < Meff_26 := by decide
private theorem stage13_ray_26 : R13_lo_47 * 138 < (R13_lo_47 - D128_47) * Meff_26 := by decide
private theorem stage13_mult_26 : R13_hi_47 ^ 55 * D128_47 < D128_47 ^ 55 * R12_lo_47 := by decide

private theorem stage19_ov_26 : 2 * 397573379 * 26 < 2 ^ 39 := by decide
private theorem stage19_ray_26 : R19_lo_47 * 26 < (R19_lo_47 - D128_47) * 2 ^ 39 := by decide
private theorem stage19_mult_26 : R19_hi_47 ^ 15 * D128_47 < D128_47 ^ 15 * R18_lo_47 := by decide

private theorem stage25_ov_26 : 2 * 5409303924479 * 26 < 2 ^ 68 := by decide
private theorem stage25_ray_26 : R25_lo_47 * 26 < (R25_lo_47 - D128_47) * 2 ^ 68 := by decide
private theorem stage25_mult_26 : R25_hi_47 ^ 1 * D128_47 < D128_47 ^ 1 * R24_lo_47 := by decide

/-- Unconditional `29.91`-Trillion Period Escalation for `1 ≤ m ≤ 26` Circuits:
    combines the `2^27` sieve (`StreamSieve134MB`), `Convergent134M2442` (`190537 ≤ A`), the
    dual excursion-staircase three-tier squeeze (`m_le_26_three_tier_squeeze`), and unimodular
    stages `13 → 19 → 25` to force:
    * **`11,571,718,688,839 ≤ totalOddCircuits cs`**
    * **`18,340,740,190,704 ≤ totalStepsCircuits cs`**
    * **`29,912,458,879,543 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_26_circuits_29t_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm26 : cs.length ≤ 26) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    11571718688839 ≤ totalOddCircuits cs ∧
    18340740190704 ≤ totalStepsCircuits cs ∧
    29912458879543 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm26' : cs'.length ≤ 26 := by omega
  have hm_pos' : 1 ≤ cs'.length := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons _ _ => simp
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_47 cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_47 cs' x_min hne' hv'
  have h134 : AllStartsGe 134217729 cs' x_min :=
    allStartsGe_of_all_collatz_47 134217729 cs' x_min hv'
      (nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv)
  have hx_134 : 134217729 ≤ x_min :=
    nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  obtain ⟨hA_190k, _, _⟩ :=
    simons_de_weger_491_circuits_492k_bound cs' x_min hne'
      (Nat.le_trans hm26' (by decide : 26 ≤ 491)) hx_min_pos hv' hcyc' hx_min_nontriv
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos
      (Nat.le_trans hm26' (by omega : 26 ≤ x_min))
      hx_min_pos hge' hv' hcyc' hx_min_nontriv
  have hlin_eff :=
    m_le_26_three_tier_squeeze cs' x_min hne' hm26' hx_min_pos h134 hge' hv' hcyc' hA_190k
  let A := totalOddCircuits cs'
  let S := totalStepsCircuits cs'
  have hA_pos : 1 ≤ A := Nat.le_trans (by decide : 1 ≤ 190537) hA_190k
  obtain ⟨hA_10m, _⟩ :=
    cf_unimodular_advance_47 111202 176251 190537 301994 55 D128_47
      R12_lo_47 R13_lo_47 R13_hi_47 Meff_26 138 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_eff c12_128_lo_47 c13_128_lo_47 c13_128_hi_47
      stage13_ov_26 stage13_ray_26 stage13_mult_26
  have hA_10m' : 10781274 ≤ A :=
    Nat.le_trans (by decide : 10781274 ≤ (55 + 1) * 190537 + 111202) hA_10m
  have hx_39 : 2 ^ 39 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_26 cs' x_min hne' hm_pos' hm26' hv').2
    have hdiv : 39 ≤ A / 271266 :=
      le_div_of_mul_le_47 (by decide) (Nat.le_trans (by decide : 39 * 271266 ≤ 10781274) hA_10m')
    exact Nat.le_trans (pow_le_pow_exp_47 (by decide) hdiv) hfl
  have hlin_39 : 2 ^ S * (2 ^ 39 - 26) ≤ 3 ^ A * 2 ^ 39 := by
    have h39_raw := linear_squeeze_lift_M_47 A S (x_min + 1) (2 ^ 39) cs'.length
      (by decide) hx_39 (Nat.le_trans hm26' (by decide : 26 ≤ 2 ^ 39)) hlin_x
    have hm : 2 ^ 39 - 26 ≤ 2 ^ 39 - cs'.length := Nat.sub_le_sub_left hm26' (2 ^ 39)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) h39_raw
  obtain ⟨hA_6b, _⟩ :=
    cf_unimodular_advance_47 225644606 357638239 397573379 630138897 15 D128_47
      R18_lo_47 R19_lo_47 R19_hi_47 (2 ^ 39) 26 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_39 c18_128_bounds_47.1 c19_128_bounds_47.1 c19_128_bounds_47.2
      stage19_ov_26 stage19_ray_26 stage19_mult_26
  have hA_6b' : 6586818670 ≤ A :=
    Nat.le_trans (by decide : 6586818670 ≤ (15 + 1) * 397573379 + 225644606) hA_6b
  have hx_68 : 2 ^ 68 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_26 cs' x_min hne' hm_pos' hm26' hv').2
    have hdiv : 68 ≤ A / 271266 :=
      le_div_of_mul_le_47 (by decide) (Nat.le_trans (by decide : 68 * 271266 ≤ 6586818670) hA_6b')
    exact Nat.le_trans (pow_le_pow_exp_47 (by decide) hdiv) hfl
  have hlin_68 : 2 ^ S * (2 ^ 68 - 26) ≤ 3 ^ A * 2 ^ 68 := by
    have h68_raw := linear_squeeze_lift_M_47 A S (x_min + 1) (2 ^ 68) cs'.length
      (by decide) hx_68 (Nat.le_trans hm26' (by decide : 26 ≤ 2 ^ 68)) hlin_x
    have hm : 2 ^ 68 - 26 ≤ 2 ^ 68 - cs'.length := Nat.sub_le_sub_left hm26' (2 ^ 68)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) h68_raw
  obtain ⟨hA_11t, hS_18t⟩ :=
    cf_unimodular_advance_47 753110839881 1193652440098 5409303924479 8573543875303 1 D128_47
      R24_lo_47 R25_lo_47 R25_hi_47 (2 ^ 68) 26 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_68 c24_128_bounds_47.1 c25_128_bounds_47.1 c25_128_bounds_47.2
      stage25_ov_26 stage25_ray_26 stage25_mult_26
  have hA_lo : 11571718688839 ≤ totalOddCircuits cs := by
    rw [← hodd']
    exact Nat.le_trans (by decide : 11571718688839 ≤ (1 + 1) * 5409303924479 + 753110839881) hA_11t
  have hS_lo : 18340740190704 ≤ totalStepsCircuits cs := by
    rw [← hsteps']
    exact Nat.le_trans (by decide : 18340740190704 ≤ (1 + 1) * 8573543875303 + 1193652440098) hS_18t
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_47 cs
  have hP_lo : 29912458879543 ≤ totalCollatzPeriodCircuits cs := by
    rw [hp_eq]
    exact Nat.le_trans (by decide : 29912458879543 ≤ 11571718688839 + 18340740190704)
      (Nat.add_le_add hA_lo hS_lo)
  exact ⟨hA_lo, hS_lo, hP_lo⟩

private theorem laurent26_base_35 : 271266 * (5 + 30 * 35 ^ 2) < 2 ^ 34 := by decide

private theorem laurent26_step_ratio (b : Nat) (hb : 35 ≤ b) :
    271266 * (5 + 30 * (b + 1) ^ 2) < 2 * (271266 * (5 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent26_exp_lt_pow2 (b : Nat) (hb : 35 ≤ b) :
    271266 * (5 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 271266 * (5 + 30 * (35 + d) ^ 2) < 2 ^ (34 + d) := by
    intro d
    induction d with
    | zero => exact laurent26_base_35
    | succ d ih =>
      let m := 35 + d
      have hm : 35 ≤ m := by omega
      have hstep := laurent26_step_ratio m hm
      have h1 : 35 + (d + 1) = m + 1 := by omega
      have h2 : 34 + (d + 1) = (34 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (34 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 35)
  have h1 : 35 + (b - 35) = b := by omega
  have h2 : 34 + (b - 35) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent26_bound_contradiction (A : Nat) (hA : 11571718688839 ≤ A)
    (hbad : A < 271266 * (5 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 35 with hlt35 | hge35
  · have hlt2 := lt_two_pow_bitLen A
    have h234 : 2 ^ bitLen A ≤ 2 ^ 34 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 34 = 17179869184 := rfl
    omega
  · have hlt := laurent26_exp_lt_pow2 (bitLen A) hge35
    have hle := two_pow_bitLen_sub_one_le A (by omega)
    omega

set_option exponentiation.threshold 300000 in
/-- Conditional `EffectiveLaurent23` Closure for All `1 ≤ m ≤ 26`-Circuit Cycles:
    combining `simons_de_weger_26_circuits_29t_bound` (`11.57T ≤ A`) with `x_min_pow2_floor_26`,
    `EffectiveLaurent23` eliminates all nontrivial Collatz cycles with **`1 ≤ m ≤ 26`** circuits. -/
theorem laurent_implies_no_nontrivial_le_twenty_six_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 26 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm26 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm26' : cs'.length ≤ 26 := by omega
    have hm_pos' : 1 ≤ cs'.length := by
      cases cs' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_26_circuits_29t_bound cs' x_min hne' hm26' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_47 cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_47 cs' x_min hne' hv'
    have hx_min_134m : 134217729 ≤ x_min :=
      nontrivial_cycle_all_ge_134217729 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos
        (Nat.le_trans hm26' (by omega : 26 ≤ x_min))
        hx_min_pos hge' hv' hcyc' hx_min_nontriv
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
          26 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm26'
      have h26 : 26 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 27 ≤
          32 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) := by omega
      have h32 : (32 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h25 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h25, ← Nat.pow_add]
      omega
    have h2_le := (x_min_pow2_floor_26 cs' x_min hne' hm_pos' hm26' hv').1
    have hx_lt_pow : (x_min + 1) ^ 271266 <
        2 ^ (271266 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2)) := by
      have h271 := pow_lt_pow_base_47 hxm_lt (by decide : 1 ≤ 271266)
      rw [pow_mul_comm_47] at h271
      exact h271
    have hexp_lt : totalOddCircuits cs' < 271266 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      two_pow_lt_cancel_47 (Nat.lt_of_le_of_lt h2_le hx_lt_pow)
    exact laurent26_bound_contradiction (totalOddCircuits cs') hA_ge hexp_lt

/-- Scaled Rhin form excludes nontrivial cycles with **`1 ≤ m ≤ 26`** circuits. -/
theorem scaledRhinForm_implies_no_nontrivial_le_twenty_six_circuits (K κ j : Nat)
    (hK : K ≤ 11801 ^ j) (hκ : 2 * κ + j ≤ 420) (hs : ScaledRhinForm23 K κ) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 26 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_implies_no_nontrivial_le_twenty_six_circuits
    (scaledRhinForm_implies_laurent K κ j hK hκ hs)

/-! ### Part E: Universal Parameterized Excursion Cap (`highExcursionCapK`) & Algebraic Superadditivity -/

/-- Parameterized integer recurrence cap for an arbitrary low-node odd-step ceiling `a_max`:
    at `K = 28, a_max = 26`, gives `highExcursionCapK 26 17 ≤ 178000`;
    at `K = 35, a_max = 34`, gives `highExcursionCapK 34 16 ≤ 149000`. -/
def highExcursionCapK (a_max : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => (485 * highExcursionCapK a_max j + (485 * a_max + 306)) / 306

theorem highExcursionCapK_mono_step (a_max j : Nat) :
    highExcursionCapK a_max j ≤ highExcursionCapK a_max (j + 1) := by
  simp only [highExcursionCapK]
  omega

theorem highExcursionCapK_mono (a_max : Nat) {i j : Nat} (hij : i ≤ j) :
    highExcursionCapK a_max i ≤ highExcursionCapK a_max j := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  subst hd
  clear hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans ih (highExcursionCapK_mono_step a_max (i + d))

/-- Unconditional algebraic superadditivity of `highExcursionCapK` for all `a_max, d1, d2 : Nat`. -/
theorem highExcursionCapK_superadd (a_max d1 d2 : Nat) :
    highExcursionCapK a_max d1 + highExcursionCapK a_max d2 ≤
      highExcursionCapK a_max (d1 + d2) := by
  induction d2 with
  | zero => simp [highExcursionCapK]
  | succ j ih =>
    rw [Nat.add_succ]
    simp only [highExcursionCapK]
    let C := 485 * a_max + 306
    let B1 := highExcursionCapK a_max d1
    let Bj := highExcursionCapK a_max j
    let Bsum := highExcursionCapK a_max (d1 + j)
    have h_add_div : B1 + (485 * Bj + C) / 306 = ((485 * Bj + C) + 306 * B1) / 306 := by
      rw [Nat.add_mul_div_left (485 * Bj + C) B1 (by decide : 0 < 306), Nat.add_comm]
    have h_num : (485 * Bj + C) + 306 * B1 ≤ 485 * Bsum + C := by
      change B1 + Bj ≤ Bsum at ih
      omega
    rw [h_add_div]
    exact Nat.div_le_div_right h_num

/-- Single-circuit monomial envelope without additive tail: `2 ^ a * (x' + 1) ≤ 3 ^ a * (x + 1)`. -/
theorem one_circuit_succ_monomial_bound (a b x : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ a * (iterShortcut (a + b) x + 1) ≤ 3 ^ a * (x + 1) := by
  let y := iterShortcut a x
  let x' := iterShortcut (a + b) x
  have hrise : 2 ^ a * (y + 1) = 3 ^ a * (x + 1) := steiner_rising_chain a x hodd
  have hfall : 2 ^ b * x' = y := by
    change 2 ^ b * iterShortcut (a + b) x = iterShortcut a x
    rw [iterShortcut_add]
    exact steiner_falling_chain b y heven
  have h2b : 2 ≤ 2 ^ b := by
    have h21 : 2 ^ 1 ≤ 2 ^ b := pow_le_pow_exp_47 (by decide) hb
    simpa using h21
  have h2x'_le_y : 2 * x' ≤ y :=
    Nat.le_trans (Nat.mul_le_mul_right x' h2b) (Nat.le_of_eq hfall)
  have h_step : 2 ^ (a + 1) * (x' + 1) ≤ 3 ^ a * (x + 1) + 2 ^ a := by
    calc
      2 ^ (a + 1) * (x' + 1)
          = 2 ^ a * (2 * x' + 2) := by
              rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ a * (y + 2) := Nat.mul_le_mul_left (2 ^ a) (by omega)
      _ = 2 ^ a * (y + 1) + 2 ^ a := by
              rw [show y + 2 = (y + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      _ = 3 ^ a * (x + 1) + 2 ^ a := by rw [hrise]
  have h2a_le : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
  have h3a_pos : 1 ≤ 3 ^ a := one_le_pow_pos 3 a (by decide)
  have h_aux : 2 ^ a ≤ 3 ^ a * (x + 1) := by
    have hm := Nat.mul_le_mul_right (x + 1) h3a_pos
    rw [Nat.one_mul] at hm
    exact Nat.le_trans h2a_le hm
  have h_double : 2 * (2 ^ a * (x' + 1)) ≤ 2 * (3 ^ a * (x + 1)) := by
    calc
      2 * (2 ^ a * (x' + 1))
          = 2 ^ (a + 1) * (x' + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      _ ≤ 3 ^ a * (x + 1) + 2 ^ a := h_step
      _ ≤ 3 ^ a * (x + 1) + 3 ^ a * (x + 1) := Nat.add_le_add_left h_aux _
      _ = 2 * (3 ^ a * (x + 1)) := (Nat.two_mul _).symm
  exact Nat.le_of_mul_le_mul_left h_double (by decide)

/-- Generic entry ceiling leaving any `K`-low node (`x + 1 < 2 ^ K`, `a ≤ a_max`, `K ≤ a_max + 2`). -/
theorem lowK_entry_succ_le (K a_max a b x : Nat)
    (_ha1 : 1 ≤ a) (ha_le : a ≤ a_max) (hb : 1 ≤ b) (hK : K ≤ a_max + 2)
    (hx_lt : x + 1 < 2 ^ K) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    iterShortcut (a + b) x + 1 ≤ 2 * 3 ^ a_max := by
  let y := iterShortcut a x
  let x' := iterShortcut (a + b) x
  have hrise : 2 ^ a * (y + 1) = 3 ^ a * (x + 1) := steiner_rising_chain a x hodd
  have hfall : 2 ^ b * x' = y := by
    change 2 ^ b * iterShortcut (a + b) x = iterShortcut a x
    rw [iterShortcut_add]
    exact steiner_falling_chain b y heven
  have h2b : 2 ≤ 2 ^ b := by
    have h21 : 2 ^ 1 ≤ 2 ^ b := pow_le_pow_exp_47 (by decide) hb
    simpa using h21
  have h2x'_le_y : 2 * x' ≤ y :=
    Nat.le_trans (Nat.mul_le_mul_right x' h2b) (Nat.le_of_eq hfall)
  have h_step : 2 ^ (a + 1) * (x' + 1) ≤ 3 ^ a * (x + 1) + 2 ^ a := by
    calc
      2 ^ (a + 1) * (x' + 1)
          = 2 ^ a * (2 * x' + 2) := by
              rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ a * (y + 2) := Nat.mul_le_mul_left (2 ^ a) (by omega)
      _ = 2 ^ a * (y + 1) + 2 ^ a := by
              rw [show y + 2 = (y + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      _ = 3 ^ a * (x + 1) + 2 ^ a := by rw [hrise]
  have h23 : 2 ^ a ≤ 3 ^ a := pow_le_pow_left_47 (by decide : 2 ≤ 3)
  have h_powK_pos : 1 ≤ 2 ^ K := one_le_pow_pos 2 K (by decide)
  have hx_le : x + 1 ≤ 2 ^ K - 1 := by omega
  have h_rhs : 3 ^ a * (x + 1) + 2 ^ a ≤ 3 ^ a * 2 ^ (a_max + 2) := by
    calc
      3 ^ a * (x + 1) + 2 ^ a
          ≤ 3 ^ a * (2 ^ K - 1) + 3 ^ a := Nat.add_le_add (Nat.mul_le_mul_left _ hx_le) h23
      _ = 3 ^ a * 2 ^ K := by
            have hsplit : (2 ^ K - 1) + 1 = 2 ^ K := by omega
            calc
              3 ^ a * (2 ^ K - 1) + 3 ^ a
                  = 3 ^ a * (2 ^ K - 1) + 3 ^ a * 1 := by rw [Nat.mul_one]
              _ = 3 ^ a * ((2 ^ K - 1) + 1) := (Nat.mul_add (3 ^ a) (2 ^ K - 1) 1).symm
              _ = 3 ^ a * 2 ^ K := by rw [hsplit]
      _ ≤ 3 ^ a * 2 ^ (a_max + 2) :=
            Nat.mul_le_mul_left _ (pow_le_pow_exp_47 (by decide) hK)
  have h_exp_split : a_max + 2 = (a + 1) + (1 + (a_max - a)) := by omega
  have h_scale : 2 ^ (a + 1) * (x' + 1) ≤ 2 ^ (a + 1) * (2 * (3 ^ a * 2 ^ (a_max - a))) := by
    calc
      2 ^ (a + 1) * (x' + 1) ≤ 3 ^ a * 2 ^ (a_max + 2) := Nat.le_trans h_step h_rhs
      _ = 3 ^ a * (2 ^ (a + 1) * (2 ^ 1 * 2 ^ (a_max - a))) := by
            rw [h_exp_split, Nat.pow_add 2 (a + 1), Nat.pow_add 2 1]
      _ = 2 ^ (a + 1) * (2 * (3 ^ a * 2 ^ (a_max - a))) := by
            rw [Nat.pow_one, Nat.mul_left_comm (3 ^ a) (2 ^ (a + 1)),
              Nat.mul_left_comm (3 ^ a) 2]
  have h_div : x' + 1 ≤ 2 * (3 ^ a * 2 ^ (a_max - a)) :=
    Nat.le_of_mul_le_mul_left h_scale (one_le_pow_pos 2 (a + 1) (by decide))
  have h23_rem : 2 ^ (a_max - a) ≤ 3 ^ (a_max - a) := pow_le_pow_left_47 (by decide : 2 ≤ 3)
  calc
    x' + 1 ≤ 2 * (3 ^ a * 2 ^ (a_max - a)) := h_div
    _ ≤ 2 * (3 ^ a * 3 ^ (a_max - a)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (3 ^ a) h23_rem)
    _ = 2 * 3 ^ a_max := by
          rw [← Nat.pow_add, show a + (a_max - a) = a_max by omega]

set_option exponentiation.threshold 1024 in
private theorem three_pow_306_le_two_pow_485_47 : 3 ^ 306 ≤ 2 ^ 485 := by decide

set_option exponentiation.threshold 1024 in
/-- Exact rational-free prefix linear recurrence from `2 ^ (S_j + a_j) ≤ 2 * 3 ^ (a_max + S_j)`. -/
theorem chain_prefix_linear_recurrenceK (a_max S_j a_j : Nat)
    (h_exp : 2 ^ (S_j + a_j) ≤ 2 * 3 ^ (a_max + S_j)) :
    306 * (S_j + a_j) ≤ 485 * S_j + (485 * a_max + 306) := by
  rcases Nat.eq_zero_or_pos (S_j + a_j) with h0 | hpos
  · rw [h0]
    omega
  · have h_pred : 2 ^ (S_j + a_j - 1) ≤ 3 ^ (a_max + S_j) := by
      have h_mul : 2 * 2 ^ (S_j + a_j - 1) ≤ 2 * 3 ^ (a_max + S_j) := by
        have hsub : (S_j + a_j - 1) + 1 = S_j + a_j := by omega
        have h_pow : 2 * 2 ^ (S_j + a_j - 1) = 2 ^ (S_j + a_j) := by
          calc
            2 * 2 ^ (S_j + a_j - 1) = 2 ^ (S_j + a_j - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((S_j + a_j - 1) + 1) := (Nat.pow_succ _ _).symm
            _ = 2 ^ (S_j + a_j) := by rw [hsub]
        rw [h_pow]
        exact h_exp
      exact Nat.le_of_mul_le_mul_left h_mul (by decide)
    have h_pow306 : (2 ^ (S_j + a_j - 1)) ^ 306 ≤ (3 ^ (a_max + S_j)) ^ 306 :=
      pow_le_pow_left_47 h_pred
    have h_3_to_2 : (3 ^ 306) ^ (a_max + S_j) ≤ (2 ^ 485) ^ (a_max + S_j) :=
      pow_le_pow_left_47 three_pow_306_le_two_pow_485_47
    have h_comb : 2 ^ (306 * (S_j + a_j - 1)) ≤ 2 ^ (485 * (a_max + S_j)) := by
      calc
        2 ^ (306 * (S_j + a_j - 1))
            = (2 ^ (S_j + a_j - 1)) ^ 306 := (pow_mul_comm_47 2 _ 306).symm
        _ ≤ (3 ^ (a_max + S_j)) ^ 306 := h_pow306
        _ = (3 ^ 306) ^ (a_max + S_j) := by
              rw [← Nat.pow_mul, Nat.mul_comm (a_max + S_j) 306, Nat.pow_mul]
        _ ≤ (2 ^ 485) ^ (a_max + S_j) := h_3_to_2
        _ = 2 ^ (485 * (a_max + S_j)) := by
              rw [← Nat.pow_mul, Nat.mul_comm 485 (a_max + S_j)]
    have h_le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h_comb
    omega

/-- Number of `K`-high circuits (`2 ^ K ≤ x_i + 1`) along `cs` starting at `x`. -/
def countHighK (K : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ K ≤ x + 1 then 1 else 0) + countHighK K rest (iterShortcut (a + b) x)

/-- Total odd steps on `K`-high circuits along `cs` starting at `x`. -/
def sumHighOddK (K : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      (if 2 ^ K ≤ x + 1 then a else 0) + sumHighOddK K rest (iterShortcut (a + b) x)

/-- Witness that every `K`-low circuit (`x_i + 1 < 2 ^ K`) along `cs` has `a_i ≤ a_max`. -/
def AllLowOddLe (K a_max : Nat) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (a, b) :: rest, x =>
      (x + 1 < 2 ^ K → a ≤ a_max) ∧ AllLowOddLe K a_max rest (iterShortcut (a + b) x)

theorem allLowOddLe_of_val (K : Nat) (hK : 1 ≤ K) :
    ∀ (l : List (Nat × Nat)) (x : Nat), ValidCircuits l x → AllLowOddLe K (K - 1) l x := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hv_rest⟩ := hv
    refine ⟨?_, ih (iterShortcut (a + b) x) hv_rest⟩
    intro hx_lt
    have h2a : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
    have hlt_pow : 2 ^ a < 2 ^ K := Nat.lt_of_le_of_lt h2a hx_lt
    have ha_lt : a < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
    omega

theorem allLowOddLe_28_26 :
    ∀ (l : List (Nat × Nat)) (x : Nat),
      AllStartsGe 134217729 l x → ValidCircuits l x → AllLowOddLe 28 26 l x := by
  intro l
  induction l with
  | nil => intro _ _ _; trivial
  | cons ab rest ih =>
    intro x hge hv
    rcases ab with ⟨a, b⟩
    obtain ⟨hx_134, hge_rest⟩ := hge
    obtain ⟨_, _, hodd, _, hv_rest⟩ := hv
    exact ⟨fun hx_lt => low28_odd_steps_le_26 hx_134 hx_lt hodd,
      ih (iterShortcut (a + b) x) hge_rest hv_rest⟩

private theorem high_run_state_aux (K a_max : Nat) (hK : K ≤ a_max + 2) :
    ∀ (l : List (Nat × Nat)) (x d S : Nat),
      ValidCircuits l x →
      AllLowOddLe K a_max l x →
      S ≤ highExcursionCapK a_max d →
      (2 ^ K ≤ x + 1 → 2 ^ S * (x + 1) ≤ 2 * 3 ^ (a_max + S)) →
      S + sumHighOddK K l x ≤ highExcursionCapK a_max (d + countHighK K l x) := by
  intro l
  induction l with
  | nil =>
    intro x d S _ _ hS _
    simpa [sumHighOddK, countHighK] using hS
  | cons ab rest ih =>
    intro x d S hv hlow hS h_exp
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hv_rest⟩ := hv
    obtain ⟨h_a_low, hlow_rest⟩ := hlow
    let x' := iterShortcut (a + b) x
    by_cases hx_hi : 2 ^ K ≤ x + 1
    · have hch_eq : countHighK K ((a, b) :: rest) x = 1 + countHighK K rest x' := by
        simp [countHighK, hx_hi, x']
      have hsh_eq : sumHighOddK K ((a, b) :: rest) x = a + sumHighOddK K rest x' := by
        simp [sumHighOddK, hx_hi, x']
      have h_exp_cur : 2 ^ S * (x + 1) ≤ 2 * 3 ^ (a_max + S) := h_exp hx_hi
      have h2a_le : 2 ^ a ≤ x + 1 := (one_circuit_sharp_485_306 a b x ha hb hodd heven).1
      have h_exp_next : 2 ^ (S + a) ≤ 2 * 3 ^ (a_max + S) := by
        calc
          2 ^ (S + a) = 2 ^ S * 2 ^ a := Nat.pow_add 2 S a
          _ ≤ 2 ^ S * (x + 1) := Nat.mul_le_mul_left _ h2a_le
          _ ≤ 2 * 3 ^ (a_max + S) := h_exp_cur
      have h_rec := chain_prefix_linear_recurrenceK a_max S a h_exp_next
      have hSa_cap : S + a ≤ highExcursionCapK a_max (d + 1) := by
        simp only [highExcursionCapK]
        have h485 : 485 * S ≤ 485 * highExcursionCapK a_max d := Nat.mul_le_mul_left 485 hS
        have h_num : (S + a) * 306 ≤ 485 * highExcursionCapK a_max d + (485 * a_max + 306) := by
          rw [Nat.mul_comm (S + a) 306]
          exact Nat.le_trans h_rec (Nat.add_le_add_right h485 (485 * a_max + 306))
        exact le_div_of_mul_le_47 (by decide) h_num
      have h_next_inv : 2 ^ K ≤ x' + 1 →
          2 ^ (S + a) * (x' + 1) ≤ 2 * 3 ^ (a_max + (S + a)) := by
        intro _
        have h_mono_step := one_circuit_succ_monomial_bound a b x ha hb hodd heven
        calc
          2 ^ (S + a) * (x' + 1)
              = 2 ^ S * (2 ^ a * (x' + 1)) := by rw [Nat.pow_add, Nat.mul_assoc]
          _ ≤ 2 ^ S * (3 ^ a * (x + 1)) := Nat.mul_le_mul_left _ h_mono_step
          _ = 3 ^ a * (2 ^ S * (x + 1)) := Nat.mul_left_comm _ _ _
          _ ≤ 3 ^ a * (2 * 3 ^ (a_max + S)) := Nat.mul_le_mul_left _ h_exp_cur
          _ = 2 * 3 ^ (a_max + (S + a)) := by
                rw [Nat.mul_left_comm (3 ^ a) 2, ← Nat.pow_add,
                  show a + (a_max + S) = a_max + (S + a) by omega]
      have ih_rest := ih x' (d + 1) (S + a) hv_rest hlow_rest hSa_cap h_next_inv
      rw [hsh_eq, hch_eq, show d + (1 + countHighK K rest x') = (d + 1) + countHighK K rest x' by omega]
      omega
    · have hx_low : x + 1 < 2 ^ K := Nat.lt_of_not_ge hx_hi
      have ha_le : a ≤ a_max := h_a_low hx_low
      have hch_eq : countHighK K ((a, b) :: rest) x = countHighK K rest x' := by
        simp [countHighK, hx_hi, x']
      have hsh_eq : sumHighOddK K ((a, b) :: rest) x = sumHighOddK K rest x' := by
        simp [sumHighOddK, hx_hi, x']
      have h_entry : 2 ^ K ≤ x' + 1 → 2 ^ 0 * (x' + 1) ≤ 2 * 3 ^ (a_max + 0) := by
        intro _
        rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
        exact lowK_entry_succ_le K a_max a b x ha ha_le hb hK hx_low hodd heven
      have ih_rest := ih x' 0 0 hv_rest hlow_rest (by simp [highExcursionCapK]) h_entry
      rw [Nat.zero_add, Nat.zero_add] at ih_rest
      have h_super := highExcursionCapK_superadd a_max d (countHighK K rest x')
      rw [hsh_eq, hch_eq]
      omega

/-- One-pass parameterized high-run bound (`sumHighOddK ≤ highExcursionCapK a_max countHighK`)
    for any threshold `K ≤ a_max + 2` whenever `x_min + 1 < 2 ^ K`. -/
theorem sumHighOddK_le_highExcursionCapK (K a_max : Nat)
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hK : K ≤ a_max + 2) (hx_low : x_min + 1 < 2 ^ K)
    (hv : ValidCircuits cs x_min) (hlow : AllLowOddLe K a_max cs x_min) :
    sumHighOddK K cs x_min ≤ highExcursionCapK a_max (countHighK K cs x_min) := by
  have h := high_run_state_aux K a_max hK cs x_min 0 0 hv hlow
    (by simp [highExcursionCapK]) (fun hhi => absurd hhi (by omega))
  simpa using h

private theorem countHighK_le_length (K : Nat) :
    ∀ (l : List (Nat × Nat)) (x : Nat), countHighK K l x ≤ l.length := by
  intro l
  induction l with
  | nil => intro _; simp [countHighK]
  | cons cd r ih =>
    intro x
    rcases cd with ⟨c, d⟩
    simp only [countHighK, List.length_cons]
    have := ih (iterShortcut (c + d) x)
    by_cases h : 2 ^ K ≤ x + 1 <;> simp [h] <;> omega

private theorem totalOddCircuits_le_low_plus_sumHighK (K a_max : Nat) :
    ∀ (l : List (Nat × Nat)) (x : Nat),
      AllLowOddLe K a_max l x →
      totalOddCircuits l ≤ (l.length - countHighK K l x) * a_max + sumHighOddK K l x := by
  intro l
  induction l with
  | nil => intro _ _; simp [totalOddCircuits, countHighK, sumHighOddK]
  | cons ab rest ih =>
    intro x hlow
    rcases ab with ⟨a, b⟩
    obtain ⟨ha_low, hlow_rest⟩ := hlow
    let x' := iterShortcut (a + b) x
    have ih_rest := ih x' hlow_rest
    have hch_le : countHighK K rest x' ≤ rest.length := countHighK_le_length K rest x'
    by_cases hx_hi : 2 ^ K ≤ x + 1
    · have hch_eq : countHighK K ((a, b) :: rest) x = 1 + countHighK K rest x' := by
        simp [countHighK, hx_hi, x']
      have hsh_eq : sumHighOddK K ((a, b) :: rest) x = a + sumHighOddK K rest x' := by
        simp [sumHighOddK, hx_hi, x']
      rw [totalOddCircuits, List.length_cons, hch_eq, hsh_eq,
        show rest.length + 1 - (1 + countHighK K rest x') = rest.length - countHighK K rest x' by omega]
      omega
    · have hx_low : x + 1 < 2 ^ K := Nat.lt_of_not_ge hx_hi
      have ha_le := ha_low hx_low
      have hch_eq : countHighK K ((a, b) :: rest) x = countHighK K rest x' := by
        simp [countHighK, hx_hi, x']
      have hsh_eq : sumHighOddK K ((a, b) :: rest) x = sumHighOddK K rest x' := by
        simp [sumHighOddK, hx_hi, x']
      rw [totalOddCircuits, List.length_cons, hch_eq, hsh_eq,
        show rest.length + 1 - countHighK K rest x' = (rest.length - countHighK K rest x') + 1 by omega,
        Nat.add_mul, Nat.one_mul]
      omega

/-- Unified total odd-step cap combining low nodes (`≤ a_max`) and high excursions
    (`≤ highExcursionCapK a_max countHighK`) for arbitrary `(K, a_max, cs)`. -/
theorem cycle_odd_sum_le_highExcursionCapK (K a_max : Nat)
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hK : K ≤ a_max + 2) (hx_low : x_min + 1 < 2 ^ K)
    (hv : ValidCircuits cs x_min) (hlow : AllLowOddLe K a_max cs x_min) :
    totalOddCircuits cs ≤
      (cs.length - countHighK K cs x_min) * a_max +
        highExcursionCapK a_max (countHighK K cs x_min) := by
  have h_split := totalOddCircuits_le_low_plus_sumHighK K a_max cs x_min hlow
  have h_cap := sumHighOddK_le_highExcursionCapK K a_max cs x_min hK hx_low hv hlow
  omega

end CollatzLean
