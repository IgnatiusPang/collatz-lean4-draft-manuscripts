import CollatzLean.Convergent8M
import CollatzLean.SuperConvergent166M

namespace CollatzLean

/-!
# Phase 19C: `29.9`-Trillion Super-Convergents (`m ≤ 17`) & Unimodular `128`-Bit CF Cascade

Extends `SuperConvergent166M.lean` across the **`128`-bit rational continued-fraction cascade**
`c[12]..c[25]` of `log₂(3)` up to **`(11,571,718,688,839, 18,340,740,190,704)`** using polymorphic
unimodular cone elimination (`cf_unimodular_advance`), which closes all three Diophantine
sectors (`qU * A < pU * S` interior, `pU * S = qU * A` `v = 0` ray, and `qU * A + 1 ≤ pU * S`
overshoot):

1. **`m_circuit_bootstrap_17_two_pow_68`:**
   For any nontrivial `m ≤ 17`-circuit cycle, bootstraps `190,537 ≤ A` (`Convergent8M.lean`,
   `2^43 ≤ x_min + 1`) via stage `k = 13` (`(190537, 301994)`) to `10,781,274 ≤ A` and hence
   **`2 ^ 68 ≤ x_min + 1`**.
2. **`simons_de_weger_17_circuits_29t_bound`:**
   Escalates directly from `2^68 ≤ x_min + 1` across `c[24]` and `c[25]` to prove unconditionally
   that every nontrivial Collatz cycle with `cs.length ≤ 17` satisfies:
   * **`11,571,718,688,839 ≤ totalOddCircuits cs`**
   * **`18,340,740,190,704 ≤ totalStepsCircuits cs`**
   * **`29,912,458,879,543 ≤ totalCollatzPeriodCircuits cs`** (`> 29.91` trillion!).
3. **`steiner_one_circuit_29t_bound`:**
   Specializes to `1`-circuit cycles (`a ≥ 11.57T`, `p ≥ 29.91T`, `n ≥ 2 ^ 11571718688839 - 1`).
4. **`baker_implies_no_nontrivial_le_seventeen_circuits` &
   `laurent_implies_no_nontrivial_le_seventeen_circuits`:**
   Closes all **`1 ≤ m ≤ 17`**-circuit cycles under **both** `EffectiveBaker23` and `EffectiveLaurent23`.
-/

private abbrev D128 : Nat := 340282366920938463463374607431768211456

private abbrev R12_lo : Nat := 340283592012203493962236082130303380839
private abbrev R12_hi : Nat := 340283592012203493962236082130303380840
private abbrev R13_lo : Nat := 340282388871704898789917596038002421005
private abbrev R13_hi : Nat := 340282388871704898789917596038002421006
private abbrev R14_lo : Nat := 340282384717883662566031294223243797770
private abbrev R14_hi : Nat := 340282384717883662566031294223243797827
private abbrev R15_lo : Nat := 340282371074759482440255986454872247059
private abbrev R15_hi : Nat := 340282371074759482440255986454872247118
private abbrev R16_lo : Nat := 340282368102599224726719854845792649050
private abbrev R16_hi : Nat := 340282368102599224726719854845792649344
private abbrev R17_lo : Nat := 340282367529777179997214513401932454752
private abbrev R17_hi : Nat := 340282367529777179997214513401932455694
private abbrev R18_lo : Nat := 340282367493760507167977480237187535237
private abbrev R18_hi : Nat := 340282367493760507167977480237187536474
private abbrev R19_lo : Nat := 340282366956955136231982157237044332574
private abbrev R19_hi : Nat := 340282366956955136231982157237044334754
private abbrev R20_lo : Nat := 340282366953510415186877617789730495290
private abbrev R20_hi : Nat := 340282366953510415186877617789730529228
private abbrev R21_lo : Nat := 340282366924383184508149416929844272185
private abbrev R21_hi : Nat := 340282366924383184508149416929844308304
private abbrev R22_lo : Nat := 340282366922507925782505973191402192880
private abbrev R22_hi : Nat := 340282366922507925782505973191402551890
private abbrev R23_lo : Nat := 340282366921244259869876625871267660816
private abbrev R23_hi : Nat := 340282366921244259869876625871268414956
private abbrev R24_lo : Nat := 340282366920978943749992951050565503271
private abbrev R24_hi : Nat := 340282366920978943749992951050569632982
private abbrev R25_lo : Nat := 340282366920960897863548100730974375728
private abbrev R25_hi : Nat := 340282366920960897863548100731004037846

private theorem pow_le_pow_left_19c {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_19c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_19c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_19c {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_19c hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_19c {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_19c (b := 2) (by decide) hge
    omega

private theorem le_div_of_mul_le_19c {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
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

private theorem div_mul_add_rem_19c {a b r : Nat} (hb : 0 < b) (hr : b = r + 1) :
    a ≤ b * (a / b) + r := by
  have hdm := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb
  omega

private theorem mul_sub_ge_base_19c (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_19c (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_19c M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem stern_brocot_pos_gap_19c (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_19c (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_19c hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_19c hratio hp
    omega

private theorem cf_propagate_step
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
  · have h1a := pow_le_pow_left_19c (e := a) h1_hi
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
  · have h1a := pow_le_pow_left_19c (e := a) h1_lo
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
private theorem c12_128_lo : 2 ^ 176251 * R12_lo ≤ 3 ^ 111202 * D128 := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_128_hi : 3 ^ 111202 * D128 ≤ 2 ^ 176251 * R12_hi := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_lo : 3 ^ 190537 * R13_lo ≤ 2 ^ 301994 * D128 := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_hi : 2 ^ 301994 * D128 ≤ 3 ^ 190537 * R13_hi := by decide

private theorem c14_128_bounds :
    2 ^ 16785921 * R14_lo ≤ 3 ^ 10590737 * D128 ∧
    3 ^ 10590737 * D128 ≤ 2 ^ 16785921 * R14_hi :=
  cf_propagate_step 2 3 111202 176251 190537 301994 10590737 16785921 55 D128
    R12_lo R12_hi R13_lo R13_hi R14_lo R14_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c12_128_lo c12_128_hi c13_128_lo c13_128_hi
    (by decide) (by decide)

private theorem c15_128_bounds :
    3 ^ 10781274 * R15_lo ≤ 2 ^ 17087915 * D128 ∧
    2 ^ 17087915 * D128 ≤ 3 ^ 10781274 * R15_hi :=
  cf_propagate_step 3 2 301994 190537 16785921 10590737 17087915 10781274 1 D128
    R13_lo R13_hi R14_lo R14_hi R15_lo R15_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c13_128_lo c13_128_hi c14_128_bounds.1 c14_128_bounds.2
    (by decide) (by decide)

private theorem c16_128_bounds :
    2 ^ 85137581 * R16_lo ≤ 3 ^ 53715833 * D128 ∧
    3 ^ 53715833 * D128 ≤ 2 ^ 85137581 * R16_hi :=
  cf_propagate_step 2 3 10590737 16785921 10781274 17087915 53715833 85137581 4 D128
    R14_lo R14_hi R15_lo R15_hi R16_lo R16_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c14_128_bounds.1 c14_128_bounds.2 c15_128_bounds.1 c15_128_bounds.2
    (by decide) (by decide)

private theorem c17_128_bounds :
    3 ^ 171928773 * R17_lo ≤ 2 ^ 272500658 * D128 ∧
    2 ^ 272500658 * D128 ≤ 3 ^ 171928773 * R17_hi :=
  cf_propagate_step 3 2 17087915 10781274 85137581 53715833 272500658 171928773 3 D128
    R15_lo R15_hi R16_lo R16_hi R17_lo R17_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c15_128_bounds.1 c15_128_bounds.2 c16_128_bounds.1 c16_128_bounds.2
    (by decide) (by decide)

private theorem c18_128_bounds :
    2 ^ 357638239 * R18_lo ≤ 3 ^ 225644606 * D128 ∧
    3 ^ 225644606 * D128 ≤ 2 ^ 357638239 * R18_hi :=
  cf_propagate_step 2 3 53715833 85137581 171928773 272500658 225644606 357638239 1 D128
    R16_lo R16_hi R17_lo R17_hi R18_lo R18_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c16_128_bounds.1 c16_128_bounds.2 c17_128_bounds.1 c17_128_bounds.2
    (by decide) (by decide)

private theorem c19_128_bounds :
    3 ^ 397573379 * R19_lo ≤ 2 ^ 630138897 * D128 ∧
    2 ^ 630138897 * D128 ≤ 3 ^ 397573379 * R19_hi :=
  cf_propagate_step 3 2 272500658 171928773 357638239 225644606 630138897 397573379 1 D128
    R17_lo R17_hi R18_lo R18_hi R19_lo R19_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c17_128_bounds.1 c17_128_bounds.2 c18_128_bounds.1 c18_128_bounds.2
    (by decide) (by decide)

private theorem c20_128_bounds :
    2 ^ 9809721694 * R20_lo ≤ 3 ^ 6189245291 * D128 ∧
    3 ^ 6189245291 * D128 ≤ 2 ^ 9809721694 * R20_hi :=
  cf_propagate_step 2 3 225644606 357638239 397573379 630138897 6189245291 9809721694 15 D128
    R18_lo R18_hi R19_lo R19_hi R20_lo R20_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c18_128_bounds.1 c18_128_bounds.2 c19_128_bounds.1 c19_128_bounds.2
    (by decide) (by decide)

private theorem c21_128_bounds :
    3 ^ 6586818670 * R21_lo ≤ 2 ^ 10439860591 * D128 ∧
    2 ^ 10439860591 * D128 ≤ 3 ^ 6586818670 * R21_hi :=
  cf_propagate_step 3 2 630138897 397573379 9809721694 6189245291 10439860591 6586818670 1 D128
    R19_lo R19_hi R20_lo R20_hi R21_lo R21_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c19_128_bounds.1 c19_128_bounds.2 c20_128_bounds.1 c20_128_bounds.2
    (by decide) (by decide)

private theorem c22_128_bounds :
    2 ^ 103768467013 * R22_lo ≤ 3 ^ 65470613321 * D128 ∧
    3 ^ 65470613321 * D128 ≤ 2 ^ 103768467013 * R22_hi :=
  cf_propagate_step 2 3 6189245291 9809721694 6586818670 10439860591 65470613321 103768467013 9 D128
    R20_lo R20_hi R21_lo R21_hi R22_lo R22_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c20_128_bounds.1 c20_128_bounds.2 c21_128_bounds.1 c21_128_bounds.2
    (by decide) (by decide)

private theorem c23_128_bounds :
    3 ^ 137528045312 * R23_lo ≤ 2 ^ 217976794617 * D128 ∧
    2 ^ 217976794617 * D128 ≤ 3 ^ 137528045312 * R23_hi :=
  cf_propagate_step 3 2 10439860591 6586818670 103768467013 65470613321 217976794617 137528045312 2 D128
    R21_lo R21_hi R22_lo R22_hi R23_lo R23_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c21_128_bounds.1 c21_128_bounds.2 c22_128_bounds.1 c22_128_bounds.2
    (by decide) (by decide)

private theorem c24_128_bounds :
    2 ^ 1193652440098 * R24_lo ≤ 3 ^ 753110839881 * D128 ∧
    3 ^ 753110839881 * D128 ≤ 2 ^ 1193652440098 * R24_hi :=
  cf_propagate_step 2 3 65470613321 103768467013 137528045312 217976794617 753110839881 1193652440098 5 D128
    R22_lo R22_hi R23_lo R23_hi R24_lo R24_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c22_128_bounds.1 c22_128_bounds.2 c23_128_bounds.1 c23_128_bounds.2
    (by decide) (by decide)

private theorem c25_128_bounds :
    3 ^ 5409303924479 * R25_lo ≤ 2 ^ 8573543875303 * D128 ∧
    2 ^ 8573543875303 * D128 ≤ 3 ^ 5409303924479 * R25_hi :=
  cf_propagate_step 3 2 217976794617 137528045312 1193652440098 753110839881 8573543875303 5409303924479 7 D128
    R23_lo R23_hi R24_lo R24_hi R25_lo R25_hi (by decide) (by decide) (by decide)
    (by decide) (by decide) c23_128_bounds.1 c23_128_bounds.2 c24_128_bounds.1 c24_128_bounds.2
    (by decide) (by decide)

private theorem conv_strict_of_scaled {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident (pL qL pU qU A S u v : Nat)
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

private theorem unimodular_ray_ident (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance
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
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_19c pL qL A S hA hL_strict hratio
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
      have hU_A := pow_lt_pow_base_19c hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_19c (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_19c (e := pU) hlin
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
    have hbern := gen_bernoulli_sub_19c M m pU hm_lt_M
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
    have hpos_AM : 0 < 3 ^ (pU * A) * M ^ pU :=
      Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) (one_le_pow_pos M pU (by omega))
    have hfin := Nat.lt_of_mul_lt_mul_right htot
    have hOv' : 2 * (pU * m) < M := by rwa [← Nat.mul_assoc]
    omega
  · rcases Nat.eq_or_lt_of_le hNonOv with hRay_eq | hInt
    · exfalso
      let u := pL * S - qL * A
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      obtain ⟨hA_u, hS_u⟩ := unimodular_ray_ident pL qL pU qU A S u hdet rfl (by omega) hRay_eq
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_19c (e := u) hU_lo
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
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_19c (by omega)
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
        stage_unimodular_ident pL qL pU qU A S u v hdet rfl rfl (by omega) (by omega)
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_19c (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_19c (e := u) hU_hi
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
          have hMult_v := pow_lt_pow_base_19c hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_19c (e := a_next * v - u) hU_hi_gt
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

private theorem allOddSteps_collatz_eq_19c (a x : Nat) (hodd : AllOddSteps a x) :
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

private theorem allEvenSteps_collatz_eq_19c (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_19c (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_19c :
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
    have hr := allOddSteps_collatz_eq_19c a x hodd
    have hf := allEvenSteps_collatz_eq_19c b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_19c (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem ratio17_check :
    ((List.range 17).all (fun i =>
      let m := i + 1
      decide (27 ^ m - 17 ^ m ≤ 4425 * (10 * 17 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 2048 in
private theorem baker17_base_240 : 18 * (4425 * 240 + 4424) ^ 10 < 2 ^ 240 := by decide

private theorem baker17_step_ratio : 241 ^ 10 < 2 * 240 ^ 10 := by decide

private theorem laurent17_base_28 : 4425 * (5 + 30 * 28 ^ 2) < 2 ^ 27 := by decide

set_option exponentiation.threshold 8192 in
private theorem x_min_pow2_floor_17
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm1 : 1 ≤ cs.length) (hm17 : cs.length ≤ 17) (hv : ValidCircuits cs x_min) :
    2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 4425 ∧
    2 ^ (totalOddCircuits cs / 4425) ≤ x_min + 1 := by
  have hsharp := m_circuit_sharp_telescoping cs x_min hne hv
  have hratio : 27 ^ cs.length - 17 ^ cs.length ≤ 4425 * (10 * 17 ^ (cs.length - 1)) := by
    have hall := List.all_eq_true.mp ratio17_check (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hpow :
      (2 ^ totalOddCircuits cs) ^ (10 * 17 ^ (cs.length - 1)) ≤
        ((x_min + 1) ^ 4425) ^ (10 * 17 ^ (cs.length - 1)) := by
    calc
      (2 ^ totalOddCircuits cs) ^ (10 * 17 ^ (cs.length - 1))
          = 2 ^ (totalOddCircuits cs * (10 * 17 ^ (cs.length - 1))) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (10 * 17 ^ (cs.length - 1) * totalOddCircuits cs) := by rw [Nat.mul_comm]
      _ ≤ (x_min + 1) ^ (27 ^ cs.length - 17 ^ cs.length) := hsharp
      _ ≤ (x_min + 1) ^ (4425 * (10 * 17 ^ (cs.length - 1))) :=
            pow_le_pow_exp_19c (Nat.succ_pos x_min) hratio
      _ = ((x_min + 1) ^ 4425) ^ (10 * 17 ^ (cs.length - 1)) := Nat.pow_mul (x_min + 1) 4425 _
  have hden_pos : 1 ≤ 10 * 17 ^ (cs.length - 1) :=
    Nat.mul_pos (by decide) (one_le_pow_pos 17 (cs.length - 1) (by decide))
  have h2_le : 2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 4425 :=
    pow_le_cancel_left_19c hden_pos hpow
  refine ⟨h2_le, ?_⟩
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ (totalOddCircuits cs / 4425)) with hlt | hge
  · exfalso
    have hpow_lt := pow_lt_pow_base_19c hlt (by decide : 1 ≤ 4425)
    have hpow_le : (2 ^ (totalOddCircuits cs / 4425)) ^ 4425 ≤ 2 ^ totalOddCircuits cs := by
      rw [← Nat.pow_mul, Nat.mul_comm (totalOddCircuits cs / 4425) 4425]
      exact pow_le_pow_exp_19c (by decide) (Nat.mul_div_le (totalOddCircuits cs) 4425)
    omega
  · exact hge

private theorem linear_squeeze_lift_M_19c (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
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

private theorem stage13_ov_ok : 2 * 190537 * 17 < 2 ^ 43 := by decide
private theorem stage13_ray_ok : R13_lo * 17 < (R13_lo - D128) * 2 ^ 43 := by decide
private theorem stage13_mult_ok : R13_hi ^ 55 * D128 < D128 ^ 55 * R12_lo := by decide

private theorem stage25_ov_ok : 2 * 5409303924479 * 17 < 2 ^ 68 := by decide
private theorem stage25_ray_ok : R25_lo * 17 < (R25_lo - D128) * 2 ^ 68 := by decide
private theorem stage25_mult_ok : R25_hi ^ 1 * D128 < D128 ^ 1 * R24_lo := by decide

/-- Telescoping `2^68` Bootstrap for `m ≤ 17`-Circuit Cycles:
    given a nontrivial rotated min-vertex circuit list `(x_min, cs)` with `cs.length ≤ 17`,
    uses `Convergent8M.lean` (`190,537 ≤ A`, hence `2 ^ 43 ≤ x_min + 1`) and unimodular stage
    `k = 13` (`(190537, 301994)`) to force **`10,781,274 ≤ totalOddCircuits cs`** and
    **`2 ^ 68 ≤ x_min + 1`**. -/
theorem m_circuit_bootstrap_17_two_pow_68 (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm17 : cs.length ≤ 17) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    10781274 ≤ totalOddCircuits cs ∧
    2 ^ 68 ≤ x_min + 1 ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 68 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 68 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_19c cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_19c cs x_min hne hv
  have hx_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  obtain ⟨hA_190k, _, _⟩ :=
    simons_de_weger_30_circuits_492k_bound cs x_min hne
      (Nat.le_trans hm17 (by decide : 17 ≤ 30)) hx_pos hv hcyc hnontriv
  have hx_43 : 2 ^ 43 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_17 cs x_min hne hm_pos hm17 hv).2
    have hdiv : 43 ≤ totalOddCircuits cs / 4425 :=
      le_div_of_mul_le_19c (by decide) (Nat.le_trans (by decide : 43 * 4425 ≤ 190537) hA_190k)
    exact Nat.le_trans (pow_le_pow_exp_19c (by decide) hdiv) hfl
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos
      (Nat.le_trans hm17 (Nat.le_trans (by decide : 17 ≤ 8388609) hx_8m)) hx_pos
      hge hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hA_pos : 1 ≤ A := Nat.le_trans (by decide : 1 ≤ 190537) hA_190k
  have hm_43 : cs.length ≤ 2 ^ 43 := Nat.le_trans hm17 (by decide : 17 ≤ 2 ^ 43)
  have hlin_43 : 2 ^ S * (2 ^ 43 - cs.length) ≤ 3 ^ A * 2 ^ 43 :=
    linear_squeeze_lift_M_19c A S (x_min + 1) (2 ^ 43) cs.length (by decide) hx_43 hm_43 hlin_x
  have hlin_43_17 : 2 ^ S * (2 ^ 43 - 17) ≤ 3 ^ A * 2 ^ 43 := by
    have hm : 2 ^ 43 - 17 ≤ 2 ^ 43 - cs.length := Nat.sub_le_sub_left hm17 (2 ^ 43)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin_43
  obtain ⟨hA_10m, _⟩ :=
    cf_unimodular_advance 111202 176251 190537 301994 55 D128 R12_lo R13_lo R13_hi (2 ^ 43) 17 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_43_17 c12_128_lo c13_128_lo c13_128_hi
      stage13_ov_ok stage13_ray_ok stage13_mult_ok
  have hA_10m' : 10781274 ≤ A :=
    Nat.le_trans (by decide : 10781274 ≤ (55 + 1) * 190537 + 111202) hA_10m
  have hx_68 : 2 ^ 68 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_17 cs x_min hne hm_pos hm17 hv).2
    have hdiv : 68 ≤ A / 4425 :=
      le_div_of_mul_le_19c (by decide) (Nat.le_trans (by decide : 68 * 4425 ≤ 10781274) hA_10m')
    exact Nat.le_trans (pow_le_pow_exp_19c (by decide) hdiv) hfl
  have hm_68 : cs.length ≤ 2 ^ 68 := Nat.le_trans hm17 (by decide : 17 ≤ 2 ^ 68)
  have hlin_68 : 2 ^ S * (2 ^ 68 - cs.length) ≤ 3 ^ A * 2 ^ 68 :=
    linear_squeeze_lift_M_19c A S (x_min + 1) (2 ^ 68) cs.length (by decide) hx_68 hm_68 hlin_x
  exact ⟨hA_10m', hx_68, hratio, hlin_68⟩

/-- Super-Astronomical `29.91`-Trillion Period Theorem (`m ≤ 17` Circuits):
    combining `m_circuit_bootstrap_17_two_pow_68` (`2^68 ≤ x_min + 1`) with the `128`-bit CF
    cascade `c24 = (65470613321, 103768467013)` & `c25 = (5409303924479, 8573543875303)` and
    unimodular advance `a_26 = 1`, every nontrivial cycle with `cs.length ≤ 17` satisfies:
    * **`11,571,718,688,839 ≤ totalOddCircuits cs`**
    * **`18,340,740,190,704 ≤ totalStepsCircuits cs`**
    * **`29,912,458,879,543 ≤ totalCollatzPeriodCircuits cs`** (`> 29.91T`!). -/
theorem simons_de_weger_17_circuits_29t_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm17 : cs.length ≤ 17) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    11571718688839 ≤ totalOddCircuits cs ∧
    18340740190704 ≤ totalStepsCircuits cs ∧
    29912458879543 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm17' : cs'.length ≤ 17 := by omega
  obtain ⟨hA_10m, _, hratio, hlin68⟩ :=
    m_circuit_bootstrap_17_two_pow_68 cs' x_min hne' hm17' hx_min_pos hge' hv' hcyc' hx_min_nontriv
  rw [hodd'] at hA_10m
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin68
  have hA_pos : 1 ≤ totalOddCircuits cs := Nat.le_trans (by decide : 1 ≤ 10781274) hA_10m
  have hlin68_17 : 2 ^ totalStepsCircuits cs * (2 ^ 68 - 17) ≤ 3 ^ totalOddCircuits cs * 2 ^ 68 := by
    have hm : 2 ^ 68 - 17 ≤ 2 ^ 68 - cs.length := Nat.sub_le_sub_left hm17 (2 ^ 68)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm) hlin68
  obtain ⟨hA_11t, hS_18t⟩ :=
    cf_unimodular_advance 753110839881 1193652440098 5409303924479 8573543875303 1 D128
      R24_lo R25_lo R25_hi (2 ^ 68) 17 (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin68_17 c24_128_bounds.1 c25_128_bounds.1 c25_128_bounds.2
      stage25_ov_ok stage25_ray_ok stage25_mult_ok
  have hA_lo : 11571718688839 ≤ totalOddCircuits cs :=
    Nat.le_trans (by decide : 11571718688839 ≤ (1 + 1) * 5409303924479 + 753110839881) hA_11t
  have hS_lo : 18340740190704 ≤ totalStepsCircuits cs :=
    Nat.le_trans (by decide : 18340740190704 ≤ (1 + 1) * 8573543875303 + 1193652440098) hS_18t
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_19c cs
  have hP_lo : 29912458879543 ≤ totalCollatzPeriodCircuits cs := by
    rw [hp_eq]
    exact Nat.le_trans (by decide : 29912458879543 ≤ 11571718688839 + 18340740190704)
      (Nat.add_le_add hA_lo hS_lo)
  exact ⟨hA_lo, hS_lo, hP_lo⟩

/-- Super-Astronomical `1`-Circuit Lower Bound (`p ≥ 29.91T`, `n ≥ 2^11,571,718,688,839 - 1`):
    every nontrivial `1`-circuit cycle `(a, b)` at minimum element `n` satisfies
    **`11,571,718,688,839 ≤ a`**, **`18,340,740,190,704 ≤ a + b`**,
    **`29,912,458,879,543 ≤ 2 * a + b`**, and **`2 ^ 11571718688839 ≤ n + 1`**. -/
theorem steiner_one_circuit_29t_bound (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    11571718688839 ≤ a ∧ 18340740190704 ≤ a + b ∧
    29912458879543 ≤ 2 * a + b ∧ 2 ^ 11571718688839 ≤ n + 1 := by
  have hv : ValidCircuits [(a, b)] n := ⟨ha, hb, hodd, heven, trivial⟩
  have hsc : iterShortcut (totalStepsCircuits [(a, b)]) n = n := by
    simp only [totalStepsCircuits, Nat.add_zero]
    exact hcyc
  have hsdw := simons_de_weger_17_circuits_29t_bound [(a, b)] n
    (List.cons_ne_nil (a, b) []) (by simp) hn hv hsc hnontriv
  change 11571718688839 ≤ a + 0 ∧ 18340740190704 ≤ (a + b) + 0 ∧ 29912458879543 ≤ (2 * a + b) + 0 at hsdw
  have hmin : 2 ^ a ≤ n + 1 := by
    have hdiv := circuit_local_min_divisibility a n hodd
    have hpos := one_le_pow_pos 2 a (by omega)
    omega
  have ha11 : 11571718688839 ≤ a := by omega
  have hab18 : 18340740190704 ≤ a + b := by omega
  have hp29 : 29912458879543 ≤ 2 * a + b := by omega
  have hpow := pow_le_pow_exp_19c (by decide : 1 ≤ 2) ha11
  exact ⟨ha11, hab18, hp29, Nat.le_trans hpow hmin⟩

set_option exponentiation.threshold 2048 in
private theorem baker17_poly_lt_pow2 (k : Nat) (hk : 240 ≤ k) :
    18 * (4425 * k + 4424) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 18 * (4425 * (240 + d) + 4424) ^ 10 < 2 ^ (240 + d) := by
    intro d
    induction d with
    | zero => exact baker17_base_240
    | succ d ih =>
      let m := 240 + d
      have hm : 240 ≤ m := by omega
      have hlin : 240 * (4425 * (m + 1) + 4424) ≤ 241 * (4425 * m + 4424) := by omega
      have hpow : (240 * (4425 * (m + 1) + 4424)) ^ 10 ≤ (241 * (4425 * m + 4424)) ^ 10 :=
        pow_le_pow_left_19c hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (4425 * m + 4424) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          240 ^ 10 * (4425 * (m + 1) + 4424) ^ 10 < 240 ^ 10 * (2 * (4425 * m + 4424) ^ 10) := by
        calc
          240 ^ 10 * (4425 * (m + 1) + 4424) ^ 10
              ≤ 241 ^ 10 * (4425 * m + 4424) ^ 10 := hpow
          _ < (2 * 240 ^ 10) * (4425 * m + 4424) ^ 10 := Nat.mul_lt_mul_of_pos_right baker17_step_ratio hm_pos
          _ = 240 ^ 10 * (2 * (4425 * m + 4424) ^ 10) := by rw [Nat.mul_comm 2 (240 ^ 10), Nat.mul_assoc]
      have hstep : (4425 * (m + 1) + 4424) ^ 10 < 2 * (4425 * m + 4424) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 240 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        18 * (4425 * (m + 1) + 4424) ^ 10 < 18 * (2 * (4425 * m + 4424) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (18 * (4425 * m + 4424) ^ 10) := Nat.mul_left_comm 18 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 240)
  have hsplit : 240 + (k - 240) = k := by omega
  rw [hsplit] at h
  exact h

set_option exponentiation.threshold 8192 in
private theorem pow2_gt_baker17 (A : Nat) (hA : 11571718688839 ≤ A) :
    (18 * A ^ 10) ^ 4425 < 2 ^ A := by
  have hk : 240 ≤ A / 4425 :=
    le_div_of_mul_le_19c (by decide) (Nat.le_trans (by decide : 240 * 4425 ≤ 11571718688839) hA)
  have hdm : A ≤ 4425 * (A / 4425) + 4424 := div_mul_add_rem_19c (by decide) rfl
  have hstep2 : 18 * A ^ 10 ≤ 18 * (4425 * (A / 4425) + 4424) ^ 10 :=
    Nat.mul_le_mul_left 18 (pow_le_pow_left_19c hdm)
  have hbase : 18 * A ^ 10 < 2 ^ (A / 4425) :=
    Nat.lt_of_le_of_lt hstep2 (baker17_poly_lt_pow2 (A / 4425) hk)
  have hlt4425 : (18 * A ^ 10) ^ 4425 < (2 ^ (A / 4425)) ^ 4425 :=
    pow_lt_pow_base_19c hbase (by decide)
  have hpow_le : (2 ^ (A / 4425)) ^ 4425 ≤ 2 ^ A := by
    rw [← Nat.pow_mul, Nat.mul_comm (A / 4425) 4425]
    exact pow_le_pow_exp_19c (by decide) (Nat.mul_div_le A 4425)
  exact Nat.lt_of_lt_of_le hlt4425 hpow_le

set_option exponentiation.threshold 8192 in
/-- Conditional `EffectiveBaker23` Closure for All `1 ≤ m ≤ 17`-Circuit Cycles:
    combining sharp `(27/17)` telescoping (`x_min_pow2_floor_17`) with the `11.57T ≤ A`
    super-convergent floor (`simons_de_weger_17_circuits_29t_bound`), `EffectiveBaker23`
    eliminates all nontrivial Collatz cycles with **`1 ≤ m ≤ 17`** circuits. -/
theorem baker_implies_no_nontrivial_le_seventeen_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 17 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm17 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm17' : cs'.length ≤ 17 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_17_circuits_29t_bound cs' x_min hne' hm17' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_19c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_19c cs' x_min hne' hv'
    have hx_min_8m : 8388609 ≤ x_min :=
      nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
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
    have hxmin_bd : x_min + 1 ≤ 18 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          17 * totalOddCircuits cs' ^ 10 + 17 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm17'
        omega
      have ha10 : 17 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (totalOddCircuits cs'))
      omega
    have h2_le := (x_min_pow2_floor_17 cs' x_min hne' hm_pos' hm17' hv').1
    have hx_pow := pow_le_pow_left_19c (e := 4425) hxmin_bd
    have hgt := pow2_gt_baker17 (totalOddCircuits cs') hA_ge
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_trans h2_le hx_pow)))

private theorem laurent17_step_ratio (b : Nat) (hb : 28 ≤ b) :
    4425 * (5 + 30 * (b + 1) ^ 2) < 2 * (4425 * (5 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent17_exp_lt_pow2 (b : Nat) (hb : 28 ≤ b) :
    4425 * (5 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 4425 * (5 + 30 * (28 + d) ^ 2) < 2 ^ (27 + d) := by
    intro d
    induction d with
    | zero => exact laurent17_base_28
    | succ d ih =>
      let m := 28 + d
      have hm : 28 ≤ m := by omega
      have hstep := laurent17_step_ratio m hm
      have h1 : 28 + (d + 1) = m + 1 := by omega
      have h2 : 27 + (d + 1) = (27 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (27 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 28)
  have h1 : 28 + (b - 28) = b := by omega
  have h2 : 27 + (b - 28) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent17_bound_contradiction (A : Nat) (hA : 11571718688839 ≤ A)
    (hbad : A < 4425 * (5 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 28 with hlt28 | hge28
  · have hlt2 := lt_two_pow_bitLen A
    have h227 : 2 ^ bitLen A ≤ 2 ^ 27 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 27 = 134217728 := rfl
    omega
  · have hlt := laurent17_exp_lt_pow2 (bitLen A) hge28
    have hle := two_pow_bitLen_sub_one_le A (by omega)
    omega

set_option exponentiation.threshold 8192 in
/-- Conditional `EffectiveLaurent23` Closure for All `1 ≤ m ≤ 17`-Circuit Cycles:
    boosting Phase 18's `1 ≤ m ≤ 16` ceiling via the `11,571,718,688,839 ≤ A` super-convergent
    floor (`simons_de_weger_17_circuits_29t_bound`), `EffectiveLaurent23` eliminates all
    nontrivial Collatz cycles decomposing into **`1 ≤ m ≤ 17`** canonical circuits. -/
theorem laurent_implies_no_nontrivial_le_seventeen_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 17 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm17 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm17' : cs'.length ≤ 17 := by omega
    have hm_pos' : 1 ≤ cs'.length := by cases cs' with | nil => exact absurd rfl hne' | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_17_circuits_29t_bound cs' x_min hne' hm17' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_19c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_19c cs' x_min hne' hv'
    have hx_min_8m : 8388609 ≤ x_min :=
      nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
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
          17 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm17'
      have h17 : 17 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 18 ≤
          32 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) := by omega
      have h32 : (32 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h25 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h25, ← Nat.pow_add]
      omega
    have h2_le := (x_min_pow2_floor_17 cs' x_min hne' hm_pos' hm17' hv').1
    have hx_lt_pow : (x_min + 1) ^ 4425 < 2 ^ (4425 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2)) := by
      have h4425 := pow_lt_pow_base_19c hxm_lt (by decide : 1 ≤ 4425)
      rw [← Nat.pow_mul, Nat.mul_comm _ 4425] at h4425
      exact h4425
    have hexp_lt : totalOddCircuits cs' < 4425 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      two_pow_lt_cancel_19c (Nat.lt_of_le_of_lt h2_le hx_lt_pow)
    exact laurent17_bound_contradiction (totalOddCircuits cs') hA_ge hexp_lt

end CollatzLean
