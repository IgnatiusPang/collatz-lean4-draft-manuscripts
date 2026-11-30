import CollatzLean.ChainOfMinimaHercher

namespace CollatzLean

/-!
# Phase 64 Milestone 5: parametric SieveFloor (2^28) → m ≤ 28 cycle closure (`ExcursionCascade28Cond`)

Conditional analogue of `ExcursionCascade26` (unconditional `1 ≤ m ≤ 26` at the kernel-verified
`2^27` sieve floor): assuming the open computation `SieveFloor (2 ^ 28)` (every `1 ≤ n ≤ 2^28`
reaches `1`), no nontrivial Collatz cycle has `1 ≤ m ≤ 28` circuits (in fact `m ≤ 29`) under
`EffectiveLaurent23` / `ScaledRhinForm23`.

Cascade (all finite checks by `decide`; no reflection axioms):

1. `sieveFloor_circuits_allStartsGe` turns `SieveFloor (2 ^ 28)` into `AllStartsGe (2 ^ 28 + 1)`;
   `simons_de_weger_491_circuits_492k_bound` gives `190537 ≤ A` unconditionally.
2. **Low-circuit count (`low_count_le_64e`)**: at the single threshold `K = 38`
   (`a_max = K - 1 = 37`), `cycle_odd_sum_le_highExcursionCapK` bounds
   `A ≤ (m - h) * 37 + highExcursionCapK 37 h`; with `190537 ≤ A` at most `12` circuits are
   `38`-low, and with `10781274 ≤ A` at most `3` are.
3. **Weighted two-tier squeeze (`tier_squeeze_64e`)** via `weighted_two_tier_squeeze`
   (`q = 2 ^ 10`, `X₀ = 2 ^ 28 + 1`): `2 ^ S * (2 ^ 38 - (c * 1023 + 29)) ≤ 3 ^ A * 2 ^ 38`.
4. **Stage 13** (`c = 12`): `10,781,274 ≤ A`.  **Stage 15** (`c = 3`, the binding stage):
   `64,497,107 ≤ A`.  Then `(485/306)` telescoping (`cycle_totalOdd_le_tele485`) lifts
   `2 ^ 39 ≤ x_min + 1`, **Stage 19** gives `6,586,818,670 ≤ A`, `2 ^ 68 ≤ x_min + 1`, and
   **Stage 25** gives `11,571,718,688,839 ≤ A`.
5. `EffectiveLaurent23` (or `ScaledRhinForm23` through `scaledRhinForm_implies_laurent`) closes.

The 128-bit convergent `PowBounds` chain `c[12]..c[25]` and `cf_unimodular_advance` are
re-derived here (suffix `_64e`) because the Phase 47 originals are `private`.
-/

/-! ### Part A: 128-bit convergent bounds and unimodular advance (re-derived, `_64e`) -/

private abbrev D128_64e : Nat := 340282366920938463463374607431768211456

private abbrev R12_lo_64e : Nat := 340283592012203493962236082130303380839
private abbrev R12_hi_64e : Nat := 340283592012203493962236082130303380840
private abbrev R13_lo_64e : Nat := 340282388871704898789917596038002421005
private abbrev R13_hi_64e : Nat := 340282388871704898789917596038002421006
private abbrev R14_lo_64e : Nat := 340282384717883662566031294223243797770
private abbrev R14_hi_64e : Nat := 340282384717883662566031294223243797827
private abbrev R15_lo_64e : Nat := 340282371074759482440255986454872247059
private abbrev R15_hi_64e : Nat := 340282371074759482440255986454872247118
private abbrev R16_lo_64e : Nat := 340282368102599224726719854845792649050
private abbrev R16_hi_64e : Nat := 340282368102599224726719854845792649344
private abbrev R17_lo_64e : Nat := 340282367529777179997214513401932454752
private abbrev R17_hi_64e : Nat := 340282367529777179997214513401932455694
private abbrev R18_lo_64e : Nat := 340282367493760507167977480237187535237
private abbrev R18_hi_64e : Nat := 340282367493760507167977480237187536474
private abbrev R19_lo_64e : Nat := 340282366956955136231982157237044332574
private abbrev R19_hi_64e : Nat := 340282366956955136231982157237044334754
private abbrev R20_lo_64e : Nat := 340282366953510415186877617789730495290
private abbrev R20_hi_64e : Nat := 340282366953510415186877617789730529228
private abbrev R21_lo_64e : Nat := 340282366924383184508149416929844272185
private abbrev R21_hi_64e : Nat := 340282366924383184508149416929844308304
private abbrev R22_lo_64e : Nat := 340282366922507925782505973191402192880
private abbrev R22_hi_64e : Nat := 340282366922507925782505973191402551890
private abbrev R23_lo_64e : Nat := 340282366921244259869876625871267660816
private abbrev R23_hi_64e : Nat := 340282366921244259869876625871268414956
private abbrev R24_lo_64e : Nat := 340282366920978943749992951050565503271
private abbrev R24_hi_64e : Nat := 340282366920978943749992951050569632982
private abbrev R25_lo_64e : Nat := 340282366920960897863548100730974375728
private abbrev R25_hi_64e : Nat := 340282366920960897863548100731004037846

private theorem pow_le_pow_left_64e {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_mul_comm_64e (b x y : Nat) : (b ^ x) ^ y = b ^ (y * x) := by
  rw [← Nat.pow_mul, Nat.mul_comm x y]

private theorem pow_le_pow_exp_64e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_64e {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_64e {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_64e hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_64e {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_64e (b := 2) (by decide) hge
    omega

private theorem le_div_of_mul_le_64e {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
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

private theorem mul_sub_ge_base_64e (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_64e (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_64e M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem stern_brocot_pos_gap_64e (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_64e (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_64e hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_64e hratio hp
    omega

private theorem cf_propagate_step_64e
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
  · have h1a := pow_le_pow_left_64e (e := a) h1_hi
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
  · have h1a := pow_le_pow_left_64e (e := a) h1_lo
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
private theorem c12_128_lo_64e : 2 ^ 176251 * R12_lo_64e ≤ 3 ^ 111202 * D128_64e := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_128_hi_64e : 3 ^ 111202 * D128_64e ≤ 2 ^ 176251 * R12_hi_64e := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_lo_64e : 3 ^ 190537 * R13_lo_64e ≤ 2 ^ 301994 * D128_64e := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_128_hi_64e : 2 ^ 301994 * D128_64e ≤ 3 ^ 190537 * R13_hi_64e := by decide

private theorem c14_128_bounds_64e :
    2 ^ 16785921 * R14_lo_64e ≤ 3 ^ 10590737 * D128_64e ∧
    3 ^ 10590737 * D128_64e ≤ 2 ^ 16785921 * R14_hi_64e :=
  cf_propagate_step_64e 2 3 111202 176251 190537 301994 10590737 16785921 55 D128_64e
    R12_lo_64e R12_hi_64e R13_lo_64e R13_hi_64e R14_lo_64e R14_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c12_128_lo_64e c12_128_hi_64e c13_128_lo_64e c13_128_hi_64e
    (by decide) (by decide)

private theorem c15_128_bounds_64e :
    3 ^ 10781274 * R15_lo_64e ≤ 2 ^ 17087915 * D128_64e ∧
    2 ^ 17087915 * D128_64e ≤ 3 ^ 10781274 * R15_hi_64e :=
  cf_propagate_step_64e 3 2 301994 190537 16785921 10590737 17087915 10781274 1 D128_64e
    R13_lo_64e R13_hi_64e R14_lo_64e R14_hi_64e R15_lo_64e R15_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c13_128_lo_64e c13_128_hi_64e c14_128_bounds_64e.1 c14_128_bounds_64e.2
    (by decide) (by decide)

private theorem c16_128_bounds_64e :
    2 ^ 85137581 * R16_lo_64e ≤ 3 ^ 53715833 * D128_64e ∧
    3 ^ 53715833 * D128_64e ≤ 2 ^ 85137581 * R16_hi_64e :=
  cf_propagate_step_64e 2 3 10590737 16785921 10781274 17087915 53715833 85137581 4 D128_64e
    R14_lo_64e R14_hi_64e R15_lo_64e R15_hi_64e R16_lo_64e R16_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c14_128_bounds_64e.1 c14_128_bounds_64e.2
    c15_128_bounds_64e.1 c15_128_bounds_64e.2 (by decide) (by decide)

private theorem c17_128_bounds_64e :
    3 ^ 171928773 * R17_lo_64e ≤ 2 ^ 272500658 * D128_64e ∧
    2 ^ 272500658 * D128_64e ≤ 3 ^ 171928773 * R17_hi_64e :=
  cf_propagate_step_64e 3 2 17087915 10781274 85137581 53715833 272500658 171928773 3 D128_64e
    R15_lo_64e R15_hi_64e R16_lo_64e R16_hi_64e R17_lo_64e R17_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c15_128_bounds_64e.1 c15_128_bounds_64e.2
    c16_128_bounds_64e.1 c16_128_bounds_64e.2 (by decide) (by decide)

private theorem c18_128_bounds_64e :
    2 ^ 357638239 * R18_lo_64e ≤ 3 ^ 225644606 * D128_64e ∧
    3 ^ 225644606 * D128_64e ≤ 2 ^ 357638239 * R18_hi_64e :=
  cf_propagate_step_64e 2 3 53715833 85137581 171928773 272500658 225644606 357638239 1 D128_64e
    R16_lo_64e R16_hi_64e R17_lo_64e R17_hi_64e R18_lo_64e R18_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c16_128_bounds_64e.1 c16_128_bounds_64e.2
    c17_128_bounds_64e.1 c17_128_bounds_64e.2 (by decide) (by decide)

private theorem c19_128_bounds_64e :
    3 ^ 397573379 * R19_lo_64e ≤ 2 ^ 630138897 * D128_64e ∧
    2 ^ 630138897 * D128_64e ≤ 3 ^ 397573379 * R19_hi_64e :=
  cf_propagate_step_64e 3 2 272500658 171928773 357638239 225644606 630138897 397573379 1 D128_64e
    R17_lo_64e R17_hi_64e R18_lo_64e R18_hi_64e R19_lo_64e R19_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c17_128_bounds_64e.1 c17_128_bounds_64e.2
    c18_128_bounds_64e.1 c18_128_bounds_64e.2 (by decide) (by decide)

private theorem c20_128_bounds_64e :
    2 ^ 9809721694 * R20_lo_64e ≤ 3 ^ 6189245291 * D128_64e ∧
    3 ^ 6189245291 * D128_64e ≤ 2 ^ 9809721694 * R20_hi_64e :=
  cf_propagate_step_64e 2 3 225644606 357638239 397573379 630138897 6189245291 9809721694 15 D128_64e
    R18_lo_64e R18_hi_64e R19_lo_64e R19_hi_64e R20_lo_64e R20_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c18_128_bounds_64e.1 c18_128_bounds_64e.2
    c19_128_bounds_64e.1 c19_128_bounds_64e.2 (by decide) (by decide)

private theorem c21_128_bounds_64e :
    3 ^ 6586818670 * R21_lo_64e ≤ 2 ^ 10439860591 * D128_64e ∧
    2 ^ 10439860591 * D128_64e ≤ 3 ^ 6586818670 * R21_hi_64e :=
  cf_propagate_step_64e 3 2 630138897 397573379 9809721694 6189245291 10439860591 6586818670 1 D128_64e
    R19_lo_64e R19_hi_64e R20_lo_64e R20_hi_64e R21_lo_64e R21_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c19_128_bounds_64e.1 c19_128_bounds_64e.2
    c20_128_bounds_64e.1 c20_128_bounds_64e.2 (by decide) (by decide)

private theorem c22_128_bounds_64e :
    2 ^ 103768467013 * R22_lo_64e ≤ 3 ^ 65470613321 * D128_64e ∧
    3 ^ 65470613321 * D128_64e ≤ 2 ^ 103768467013 * R22_hi_64e :=
  cf_propagate_step_64e 2 3 6189245291 9809721694 6586818670 10439860591 65470613321 103768467013 9 D128_64e
    R20_lo_64e R20_hi_64e R21_lo_64e R21_hi_64e R22_lo_64e R22_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c20_128_bounds_64e.1 c20_128_bounds_64e.2
    c21_128_bounds_64e.1 c21_128_bounds_64e.2 (by decide) (by decide)

private theorem c23_128_bounds_64e :
    3 ^ 137528045312 * R23_lo_64e ≤ 2 ^ 217976794617 * D128_64e ∧
    2 ^ 217976794617 * D128_64e ≤ 3 ^ 137528045312 * R23_hi_64e :=
  cf_propagate_step_64e 3 2 10439860591 6586818670 103768467013 65470613321 217976794617 137528045312 2 D128_64e
    R21_lo_64e R21_hi_64e R22_lo_64e R22_hi_64e R23_lo_64e R23_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c21_128_bounds_64e.1 c21_128_bounds_64e.2
    c22_128_bounds_64e.1 c22_128_bounds_64e.2 (by decide) (by decide)

private theorem c24_128_bounds_64e :
    2 ^ 1193652440098 * R24_lo_64e ≤ 3 ^ 753110839881 * D128_64e ∧
    3 ^ 753110839881 * D128_64e ≤ 2 ^ 1193652440098 * R24_hi_64e :=
  cf_propagate_step_64e 2 3 65470613321 103768467013 137528045312 217976794617 753110839881 1193652440098 5 D128_64e
    R22_lo_64e R22_hi_64e R23_lo_64e R23_hi_64e R24_lo_64e R24_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c22_128_bounds_64e.1 c22_128_bounds_64e.2
    c23_128_bounds_64e.1 c23_128_bounds_64e.2 (by decide) (by decide)

private theorem c25_128_bounds_64e :
    3 ^ 5409303924479 * R25_lo_64e ≤ 2 ^ 8573543875303 * D128_64e ∧
    2 ^ 8573543875303 * D128_64e ≤ 3 ^ 5409303924479 * R25_hi_64e :=
  cf_propagate_step_64e 3 2 217976794617 137528045312 1193652440098 753110839881 8573543875303 5409303924479 7 D128_64e
    R23_lo_64e R23_hi_64e R24_lo_64e R24_hi_64e R25_lo_64e R25_hi_64e (by decide) (by decide) (by decide)
    (by decide) (by decide) c23_128_bounds_64e.1 c23_128_bounds_64e.2
    c24_128_bounds_64e.1 c24_128_bounds_64e.2 (by decide) (by decide)

private theorem conv_strict_of_scaled_64e {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident_64e (pL qL pU qU A S u v : Nat)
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

private theorem unimodular_ray_ident_64e (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident_64e pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance_64e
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
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled_64e (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled_64e (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_64e pL qL A S hA hL_strict hratio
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
      have hU_A := pow_lt_pow_base_64e hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_64e (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_64e (e := pU) hlin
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
    have hbern := gen_bernoulli_sub_64e M m pU hm_lt_M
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
      obtain ⟨hA_u, hS_u⟩ := unimodular_ray_ident_64e pL qL pU qU A S u hdet rfl (by omega) hRay_eq
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_64e (e := u) hU_lo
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
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_64e (by omega)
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
        stage_unimodular_ident_64e pL qL pU qU A S u v hdet rfl rfl (by omega) (by omega)
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_64e (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_64e (e := u) hU_hi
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
          have hMult_v := pow_lt_pow_base_64e hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_64e (e := a_next * v - u) hU_hi_gt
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


/-! ### Part B: Single-threshold low-circuit count and weighted two-tier squeeze at floor `2 ^ 28` -/

/-- Finite certificate: for every high-count `h < m - c`, the excursion cap
    `(m - h) * a + highExcursionCapK a h` stays strictly below the known odd-step floor `Af`. -/
private def lowCapCheck_64e (m c a Af : Nat) : Bool :=
  (List.range (m - c)).all (fun h => decide ((m - h) * a + highExcursionCapK a h < Af))

/-- If `Af ≤ A`, `x_min + 1 < 2 ^ K` and the cap certificate holds, at most `c` circuits are `K`-low. -/
private theorem low_count_le_64e (K m c Af : Nat) (cs : List (Nat × Nat)) (x_min : Nat)
    (hK : 1 ≤ K) (hlen : cs.length ≤ m) (hv : ValidCircuits cs x_min)
    (hx_low : x_min + 1 < 2 ^ K) (hA : Af ≤ totalOddCircuits cs)
    (hchk : lowCapCheck_64e m c (K - 1) Af = true) :
    cs.length - countHighK K cs x_min ≤ c := by
  rcases Nat.lt_or_ge c (cs.length - countHighK K cs x_min) with hgt | hle
  · exfalso
    have hcap := cycle_odd_sum_le_highExcursionCapK K (K - 1) cs x_min (by omega) hx_low hv
      (allLowOddLe_of_val K hK cs x_min hv)
    have hh : countHighK K cs x_min < m - c := by omega
    unfold lowCapCheck_64e at hchk
    have hall := List.all_eq_true.mp hchk (countHighK K cs x_min) (List.mem_range.mpr hh)
    have hlt := of_decide_eq_true hall
    have hmul : (cs.length - countHighK K cs x_min) * (K - 1) ≤
        (m - countHighK K cs x_min) * (K - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · exact hle

/-- Weighted two-tier linear squeeze at threshold `2 ^ K` over the sieve floor `2 ^ 28 + 1`. -/
private theorem tier_squeeze_64e (K q c m Af : Nat) (cs : List (Nat × Nat)) (x_min : Nat)
    (hK : 1 ≤ K) (hq : 1 ≤ q) (hqM : q ≤ 2 ^ K) (hMX : 2 ^ K ≤ q * (2 ^ 28 + 1))
    (hne : cs ≠ []) (hx_pos : 1 ≤ x_min) (hlen : cs.length ≤ m)
    (hge : AllStartsGe (2 ^ 28 + 1) cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hlin_x : 2 ^ totalStepsCircuits cs * (x_min + 1 - cs.length) ≤
      3 ^ totalOddCircuits cs * (x_min + 1))
    (hA : Af ≤ totalOddCircuits cs) (hchk : lowCapCheck_64e m c (K - 1) Af = true) :
    2 ^ totalStepsCircuits cs * (2 ^ K - (c * (q - 1) + m)) ≤ 3 ^ totalOddCircuits cs * 2 ^ K := by
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ K) with hlow | hhigh
  · exact weighted_two_tier_squeeze K q (2 ^ 28 + 1) c m cs x_min hK hq hqM hMX hne hx_pos hlen
      (low_count_le_64e K m c Af cs x_min hK hlen hv hlow hA hchk) hge hv hcyc
  · have h := linear_squeeze_lift_51b (totalOddCircuits cs) (totalStepsCircuits cs)
      (x_min + 1) (2 ^ K) cs.length m hlen hhigh hlin_x
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_add_left m (c * (q - 1))) (2 ^ K))) h

/-- `(485/306)` telescoping floor: a large odd-step total forces `2 ^ K ≤ x_min + 1`. -/
private theorem tele_floor_64e (cs : List (Nat × Nat)) (x_min m K : Nat)
    (hK : 1 ≤ K) (hm : 1 ≤ m) (hlen : cs.length ≤ m) (hv : ValidCircuits cs x_min)
    (hA_gt : (485 ^ m / (179 * 306 ^ (m - 1)) + 1) * (K + 1) < totalOddCircuits cs) :
    2 ^ K ≤ x_min + 1 := by
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ K) with hlt | hge
  · exfalso
    have htele := cycle_totalOdd_le_tele485 cs x_min K m hK hm hlen hv hlt
    omega
  · exact hge

/-! ### Part C: Stage `13 → 15 → 19 → 25` cascade for `m ≤ 29` under `SieveFloor (2 ^ 28)` -/

private theorem lowCap13_ok_64e : lowCapCheck_64e 29 12 (38 - 1) 190537 = true := by decide
private theorem lowCap15_ok_64e : lowCapCheck_64e 29 3 (38 - 1) 10781274 = true := by decide

private theorem stage13_ov_64e : 2 * 190537 * (12 * (1024 - 1) + 29) < 2 ^ 38 := by decide
private theorem stage13_ray_64e :
    R13_lo_64e * (12 * (1024 - 1) + 29) < (R13_lo_64e - D128_64e) * 2 ^ 38 := by decide
private theorem stage13_mult_64e :
    R13_hi_64e ^ 55 * D128_64e < D128_64e ^ 55 * R12_lo_64e := by decide

private theorem stage15_ov_64e : 2 * 10781274 * (3 * (1024 - 1) + 29) < 2 ^ 38 := by decide
private theorem stage15_ray_64e :
    R15_lo_64e * (3 * (1024 - 1) + 29) < (R15_lo_64e - D128_64e) * 2 ^ 38 := by decide
private theorem stage15_mult_64e :
    R15_hi_64e ^ 4 * D128_64e < D128_64e ^ 4 * R14_lo_64e := by decide

private theorem stage19_ov_64e : 2 * 397573379 * 29 < 2 ^ 39 := by decide
private theorem stage19_ray_64e :
    R19_lo_64e * 29 < (R19_lo_64e - D128_64e) * 2 ^ 39 := by decide
private theorem stage19_mult_64e :
    R19_hi_64e ^ 15 * D128_64e < D128_64e ^ 15 * R18_lo_64e := by decide

private theorem stage25_ov_64e : 2 * 5409303924479 * 29 < 2 ^ 68 := by decide
private theorem stage25_ray_64e :
    R25_lo_64e * 29 < (R25_lo_64e - D128_64e) * 2 ^ 68 := by decide
private theorem stage25_mult_64e :
    R25_hi_64e ^ 1 * D128_64e < D128_64e ^ 1 * R24_lo_64e := by decide

private theorem tele29_ratio_64e : 485 ^ 29 / (179 * 306 ^ (29 - 1)) + 1 = 1080084 := by decide

/-- Conditional `11.57`-trillion odd-step escalation for `1 ≤ m ≤ 29` circuits under
    `SieveFloor (2 ^ 28)`: every nontrivial closed circuit list of length `≤ 29` has
    `11,571,718,688,839 ≤ totalOddCircuits cs`. -/
theorem sieve2_28_circuits_le_29_odd_bound (hfloor : SieveFloor (2 ^ 28))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm29 : cs.length ≤ 29) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    11571718688839 ≤ totalOddCircuits cs := by
  obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', _, hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm29' : cs'.length ≤ 29 := by omega
  obtain ⟨hge28, hx_ge⟩ :=
    sieveFloor_circuits_allStartsGe (2 ^ 28) hfloor cs' x_min hne' hx_min_pos hv' hcyc'
      hx_min_nontriv
  obtain ⟨hA_190k, _, _⟩ :=
    simons_de_weger_491_circuits_492k_bound cs' x_min hne'
      (Nat.le_trans hm29' (by decide : 29 ≤ 491)) hx_min_pos hv' hcyc' hx_min_nontriv
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos
      (Nat.le_trans hm29' (Nat.le_trans (by decide : 29 ≤ 2 ^ 28 + 1) hx_ge))
      hx_min_pos hge' hv' hcyc' hx_min_nontriv
  rw [← hodd']
  generalize hAdef : totalOddCircuits cs' = A at *
  generalize hSdef : totalStepsCircuits cs' = S at *
  have hA_pos : 1 ≤ A := Nat.le_trans (by decide : 1 ≤ 190537) hA_190k
  -- Stage 13: at most 12 circuits are 38-low.
  have hlin13 : 2 ^ S * (2 ^ 38 - (12 * (1024 - 1) + 29)) ≤ 3 ^ A * 2 ^ 38 := by
    have h := tier_squeeze_64e 38 1024 12 29 190537 cs' x_min (by decide) (by decide) (by decide)
      (by decide) hne' hx_min_pos hm29' hge28 hv' (by rw [hSdef]; exact hcyc')
      (by rw [hSdef, hAdef]; exact hlin_x) (by rw [hAdef]; exact hA_190k) lowCap13_ok_64e
    rw [hSdef, hAdef] at h
    exact h
  obtain ⟨hA_10m, _⟩ :=
    cf_unimodular_advance_64e 111202 176251 190537 301994 55 D128_64e
      R12_lo_64e R13_lo_64e R13_hi_64e (2 ^ 38) (12 * (1024 - 1) + 29) A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin13 c12_128_lo_64e c13_128_lo_64e c13_128_hi_64e
      stage13_ov_64e stage13_ray_64e stage13_mult_64e
  have hA_10m' : 10781274 ≤ A :=
    Nat.le_trans (by decide : 10781274 ≤ (55 + 1) * 190537 + 111202) hA_10m
  -- Stage 15 (binding): at most 3 circuits are 38-low.
  have hlin15 : 2 ^ S * (2 ^ 38 - (3 * (1024 - 1) + 29)) ≤ 3 ^ A * 2 ^ 38 := by
    have h := tier_squeeze_64e 38 1024 3 29 10781274 cs' x_min (by decide) (by decide) (by decide)
      (by decide) hne' hx_min_pos hm29' hge28 hv' (by rw [hSdef]; exact hcyc')
      (by rw [hSdef, hAdef]; exact hlin_x) (by rw [hAdef]; exact hA_10m') lowCap15_ok_64e
    rw [hSdef, hAdef] at h
    exact h
  obtain ⟨hA_64m, _⟩ :=
    cf_unimodular_advance_64e 10590737 16785921 10781274 17087915 4 D128_64e
      R14_lo_64e R15_lo_64e R15_hi_64e (2 ^ 38) (3 * (1024 - 1) + 29) A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin15 c14_128_bounds_64e.1 c15_128_bounds_64e.1 c15_128_bounds_64e.2
      stage15_ov_64e stage15_ray_64e stage15_mult_64e
  have hA_64m' : 64497107 ≤ A :=
    Nat.le_trans (by decide : 64497107 ≤ (4 + 1) * 10781274 + 10590737) hA_64m
  -- Telescoping lift to `2 ^ 39 ≤ x_min + 1`, then Stage 19.
  have hx_39 : 2 ^ 39 ≤ x_min + 1 :=
    tele_floor_64e cs' x_min 29 39 (by decide) (by decide) hm29' hv'
      (by rw [hAdef, tele29_ratio_64e]; omega)
  have hlin_39 : 2 ^ S * (2 ^ 39 - 29) ≤ 3 ^ A * 2 ^ 39 :=
    linear_squeeze_lift_51b A S (x_min + 1) (2 ^ 39) cs'.length 29 hm29' hx_39 hlin_x
  obtain ⟨hA_6b, _⟩ :=
    cf_unimodular_advance_64e 225644606 357638239 397573379 630138897 15 D128_64e
      R18_lo_64e R19_lo_64e R19_hi_64e (2 ^ 39) 29 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_39 c18_128_bounds_64e.1 c19_128_bounds_64e.1 c19_128_bounds_64e.2
      stage19_ov_64e stage19_ray_64e stage19_mult_64e
  have hA_6b' : 6586818670 ≤ A :=
    Nat.le_trans (by decide : 6586818670 ≤ (15 + 1) * 397573379 + 225644606) hA_6b
  -- Telescoping lift to `2 ^ 68 ≤ x_min + 1`, then Stage 25.
  have hx_68 : 2 ^ 68 ≤ x_min + 1 :=
    tele_floor_64e cs' x_min 29 68 (by decide) (by decide) hm29' hv'
      (by rw [hAdef, tele29_ratio_64e]; omega)
  have hlin_68 : 2 ^ S * (2 ^ 68 - 29) ≤ 3 ^ A * 2 ^ 68 :=
    linear_squeeze_lift_51b A S (x_min + 1) (2 ^ 68) cs'.length 29 hm29' hx_68 hlin_x
  obtain ⟨hA_11t, _⟩ :=
    cf_unimodular_advance_64e 753110839881 1193652440098 5409303924479 8573543875303 1 D128_64e
      R24_lo_64e R25_lo_64e R25_hi_64e (2 ^ 68) 29 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_68 c24_128_bounds_64e.1 c25_128_bounds_64e.1 c25_128_bounds_64e.2
      stage25_ov_64e stage25_ray_64e stage25_mult_64e
  exact Nat.le_trans (by decide : 11571718688839 ≤ (1 + 1) * 5409303924479 + 753110839881) hA_11t

/-! ### Part D: `EffectiveLaurent23` / `ScaledRhinForm23` closure for `m ≤ 29` and `m ≤ 28` -/

private theorem laurent29_base_37_64e : 1080084 * (7 + 30 * 37 ^ 2) < 2 ^ 36 := by decide

private theorem laurent29_step_ratio_64e (b : Nat) (hb : 37 ≤ b) :
    1080084 * (7 + 30 * (b + 1) ^ 2) < 2 * (1080084 * (7 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent29_exp_lt_pow2_64e (b : Nat) (hb : 37 ≤ b) :
    1080084 * (7 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 1080084 * (7 + 30 * (37 + d) ^ 2) < 2 ^ (36 + d) := by
    intro d
    induction d with
    | zero => exact laurent29_base_37_64e
    | succ d ih =>
      have hstep := laurent29_step_ratio_64e (37 + d) (by omega)
      have h1 : 37 + (d + 1) = (37 + d) + 1 := by omega
      have h2 : 36 + (d + 1) = (36 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (36 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 37)
  have h1 : 37 + (b - 37) = b := by omega
  have h2 : 36 + (b - 37) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent29_bound_contradiction_64e (A : Nat) (hA : 11571718688839 ≤ A)
    (hbad : A ≤ 1080084 * (7 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 37 with hlt37 | hge37
  · have hlt2 := lt_two_pow_bitLen A
    have h236 : 2 ^ bitLen A ≤ 2 ^ 36 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 36 = 68719476736 := rfl
    omega
  · have hlt := laurent29_exp_lt_pow2_64e (bitLen A) hge37
    have hle := two_pow_bitLen_sub_one_le A (by omega)
    omega

/-- **Conditional closure (`m ≤ 29` under `SieveFloor (2 ^ 28)` + `EffectiveLaurent23`).** -/
theorem sieve2_28_laurent_no_nontrivial_cycles_le_29
    (hfloor : SieveFloor (2 ^ 28)) (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 29 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm29 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm29' : cs'.length ≤ 29 := by omega
    have hA_ge :=
      sieve2_28_circuits_le_29_odd_bound hfloor cs' x_min hne' hm29' hx_min_pos hv' hcyc'
        hx_min_nontriv
    have hx_ge :=
      (sieveFloor_circuits_allStartsGe (2 ^ 28) hfloor cs' x_min hne' hx_min_pos hv' hcyc'
        hx_min_nontriv).2
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos
        (Nat.le_trans hm29' (Nat.le_trans (by decide : 29 ≤ 2 ^ 28 + 1) hx_ge))
        hx_min_pos hge' hv' hcyc' hx_min_nontriv
    have hl := hlaurent (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hmul := Nat.mul_le_mul_right cs'.length hl
    rw [Nat.mul_right_comm,
      Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hmul
    have hcomb := Nat.le_trans hdiff hmul
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxm_lt : x_min + 1 < 2 ^ (6 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
      have hpow_pos : 1 ≤ 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        one_le_pow_pos 2 _ (by omega)
      have hm_le : cs'.length * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) ≤
          29 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm29'
      have h64 : (64 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (6 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h26 : (64 : Nat) = 2 ^ 6 := rfl
        rw [h26, ← Nat.pow_add]
      omega
    have htele := cycle_totalOdd_le_tele485 cs' x_min
      (6 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) 29 (by omega) (by decide) hm29' hv' hxm_lt
    rw [tele29_ratio_64e] at htele
    exact laurent29_bound_contradiction_64e (totalOddCircuits cs') hA_ge (by omega)

/-- **Conditional closure (`m ≤ 29` under `SieveFloor (2 ^ 28)` + `ScaledRhinForm23`).** -/
theorem sieve2_28_scaledRhinForm_no_nontrivial_cycles_le_29
    (hfloor : SieveFloor (2 ^ 28)) (K κ j : Nat) (hK : K ≤ 11801 ^ j) (hκ : 2 * κ + j ≤ 420)
    (hs : ScaledRhinForm23 K κ) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 29 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_laurent_no_nontrivial_cycles_le_29 hfloor
    (scaledRhinForm_implies_laurent K κ j hK hκ hs)

/-- **Conditional closure (`m ≤ 28` under `SieveFloor (2 ^ 28)` + `EffectiveLaurent23`).** -/
theorem sieve2_28_laurent_no_nontrivial_cycles_le_28
    (hfloor : SieveFloor (2 ^ 28)) (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 28 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  fun cs n hne hm hn hv hcyc =>
    sieve2_28_laurent_no_nontrivial_cycles_le_29 hfloor hlaurent cs n hne
      (Nat.le_trans hm (by decide : 28 ≤ 29)) hn hv hcyc

/-- **Conditional closure (`m ≤ 28` under `SieveFloor (2 ^ 28)` + `ScaledRhinForm23`).** -/
theorem sieve2_28_scaledRhinForm_no_nontrivial_cycles_le_28
    (hfloor : SieveFloor (2 ^ 28)) (K κ j : Nat) (hK : K ≤ 11801 ^ j) (hκ : 2 * κ + j ≤ 420)
    (hs : ScaledRhinForm23 K κ) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 28 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_laurent_no_nontrivial_cycles_le_28 hfloor
    (scaledRhinForm_implies_laurent K κ j hK hκ hs)

/-! ### Non-vacuity of the cycle-side hypotheses

`SieveFloor (2 ^ 28)` is an open external computation and cannot be instantiated in-file. The
remaining (cycle-side) hypotheses are jointly satisfiable: the trivial cycle `n = 1` with the
single circuit `[(1, 1)]` meets all of them together with the conclusion. -/
example :
    ∃ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] ∧ cs.length ≤ 28 ∧ 1 ≤ n ∧ ValidCircuits cs n ∧
        iterShortcut (totalStepsCircuits cs) n = n ∧ (n = 1 ∨ n = 2 ∨ n = 4) :=
  ⟨[(1, 1)], 1, by decide, by decide, by decide,
    by simp [ValidCircuits, AllOddSteps, AllEvenSteps, iterShortcut, shortcutStep],
    by simp [totalStepsCircuits, iterShortcut, shortcutStep], Or.inl rfl⟩

end CollatzLean
