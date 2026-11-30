import CollatzLean.VertexTelescoping860M
import CollatzLean.StreamSieve16M
import CollatzLean.Convergent16M1000

namespace CollatzLean

/-!
# Phase 23A: Convergent-`(15601, 24727)` Sharp Telescoping & `864M` Floor (`m ≤ 18`)

Upgrades Phase 20B (`AffineTelescoping485.lean`) and Phase 21A (`VertexTelescoping860M.lean`)
from the `(306, 485)` semiconvergent (`485 / 306 ≈ 1.58496732`) to the `c[9]` upper convergent
**`(15601, 24727)`** (`3 ^ 15601 ≤ 2 ^ 24727`, `24727 / 15601 ≈ 1.5849625024`, ~`3,000×`
closer to `log₂ 3`), and couples with Phase 22 (`nontrivial_cycle_all_ge_16777217` &
`simons_de_weger_61_circuits_492k_bound`):

1. **`one_circuit_sharp_24727_15601` & `m_circuit_affine_telescoping_24727`:**
   Proves `2 ^ 9126 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (x + 1) ^ 24727` and telescopes
   across arbitrary `m ≥ 1` circuits with `telescopingBonus24727 m`.
2. **`one_circuit_vertex_24727_15601` & `m_circuit_vertex_telescoping_24727`:**
   Vertex-floored `(24727 / 15601)` exit and `m`-circuit telescoping laws preserving `X ≤ x'`.
3. **`x_min_floor_864m_at_18_circuits` & `nontrivial_18_circuit_min_vertex_ge_864m`:**
   Combines `m_circuit_vertex_telescoping_24727` at `X = 16,777,217` with `190,537 ≤ A` and
   Bernoulli `16777218 ^ 8388609 ≤ 2 * 16777217 ^ 8388609` to prove unconditionally:
   **`864,000,000 ≤ x_min + 1`**.
-/

private theorem pow_le_pow_left_23a {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_23a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_23a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_lt_cancel_left_23a {a b e : Nat} (he : 1 ≤ e) (h : a ^ e < b ^ e) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hle
  · exact hlt
  · have hle_pow := pow_le_pow_left_23a (e := e) hle
    have : 1 ≤ e := he
    omega

private theorem mul_sub_ge_base_23a (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_23a (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_23a M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem gen_bernoulli_half_23a (M0 K : Nat) (hK : 0 < K) (hM : M0 + 1 = 2 * K) :
    (M0 + 1) ^ K ≤ 2 * M0 ^ K := by
  have hMm : K * 1 ≤ M0 + 1 := by omega
  have hb := gen_bernoulli_sub_23a (M0 + 1) 1 K hMm
  have hL : (M0 + 1) - K * 1 = K := by omega
  have hR : (M0 + 1) - 1 = M0 := by omega
  rw [hL, hR] at hb
  have hb' : (M0 + 1) ^ K * K ≤ (2 * M0 ^ K) * K := by
    calc
      (M0 + 1) ^ K * K ≤ (M0 + 1) * M0 ^ K := hb
      _ = (2 * K) * M0 ^ K := by rw [hM]
      _ = (2 * M0 ^ K) * K := by rw [Nat.mul_assoc, Nat.mul_comm K (M0 ^ K), ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hb' hK

set_option exponentiation.threshold 32768 in
private theorem three_15601_le_two_24727_23a : 3 ^ 15601 ≤ 2 ^ 24727 := by decide

private theorem c15601_le_24727_pow_23a (k : Nat) : 15601 ^ k ≤ 24727 ^ k :=
  pow_le_pow_left_23a (by decide)

private theorem diff_24727_15601_pos_23a (m : Nat) (hm : 1 ≤ m) : 1 ≤ 24727 ^ m - 15601 ^ m := by
  have hm1 : 15601 < 24727 := by decide
  have hlt : 15601 ^ m < 24727 ^ m := pow_lt_pow_base_23a hm1 hm
  omega

set_option exponentiation.threshold 32768 in
/-- Sharp Affine `(24727 / 15601)` Single-Circuit Exit Law:
    for every valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`),
    `2 ^ a ≤ x + 1` and `2 ^ 9126 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (x + 1) ^ 24727`. -/
theorem one_circuit_sharp_24727_15601 (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ a ≤ x + 1 ∧
    2 ^ 9126 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (x + 1) ^ 24727 := by
  obtain ⟨h2a, hlin, _⟩ := one_circuit_linear_three_halves a b x ha hb hodd heven
  have hpow :
      (2 ^ (a - 1) * (iterShortcut (a + b) x + 1)) ^ 15601 ≤
        (3 ^ (a - 1) * (x + 1)) ^ 15601 :=
    pow_le_pow_left_23a hlin
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h3_to_2 :
      (3 ^ (a - 1)) ^ 15601 ≤ (2 ^ (a - 1)) ^ 15601 * 2 ^ (9126 * (a - 1)) := by
    calc
      (3 ^ (a - 1)) ^ 15601
          = (3 ^ 15601) ^ (a - 1) := by rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 15601, Nat.pow_mul]
      _ ≤ (2 ^ 24727) ^ (a - 1) := pow_le_pow_left_23a three_15601_le_two_24727_23a
      _ = 2 ^ (15601 * (a - 1) + 9126 * (a - 1)) := by
            rw [← Nat.pow_mul]
            congr 1
            omega
      _ = 2 ^ (15601 * (a - 1)) * 2 ^ (9126 * (a - 1)) := Nat.pow_add 2 _ _
      _ = (2 ^ (a - 1)) ^ 15601 * 2 ^ (9126 * (a - 1)) := by
            rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 15601]
  have hmul_c :
      (2 ^ (a - 1)) ^ 15601 * (iterShortcut (a + b) x + 1) ^ 15601 ≤
        (2 ^ (a - 1)) ^ 15601 * (2 ^ (9126 * (a - 1)) * (x + 1) ^ 15601) := by
    have hm := Nat.mul_le_mul_right ((x + 1) ^ 15601) h3_to_2
    calc
      (2 ^ (a - 1)) ^ 15601 * (iterShortcut (a + b) x + 1) ^ 15601
          ≤ (3 ^ (a - 1)) ^ 15601 * (x + 1) ^ 15601 := hpow
      _ ≤ ((2 ^ (a - 1)) ^ 15601 * 2 ^ (9126 * (a - 1))) * (x + 1) ^ 15601 := hm
      _ = (2 ^ (a - 1)) ^ 15601 * (2 ^ (9126 * (a - 1)) * (x + 1) ^ 15601) := Nat.mul_assoc _ _ _
  have hpos_2 : 0 < (2 ^ (a - 1)) ^ 15601 :=
    one_le_pow_pos _ 15601 (one_le_pow_pos 2 _ (by omega))
  have h15601_a :
      (iterShortcut (a + b) x + 1) ^ 15601 ≤ 2 ^ (9126 * (a - 1)) * (x + 1) ^ 15601 :=
    Nat.le_of_mul_le_mul_left hmul_c hpos_2
  have ha1 : 9126 + 9126 * (a - 1) = 9126 * a := by omega
  have h2_9126 : 2 ^ 9126 * 2 ^ (9126 * (a - 1)) ≤ (x + 1) ^ 9126 := by
    calc
      2 ^ 9126 * 2 ^ (9126 * (a - 1)) = 2 ^ (9126 + 9126 * (a - 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (9126 * a) := by rw [ha1]
      _ = (2 ^ a) ^ 9126 := by rw [Nat.mul_comm 9126 a, Nat.pow_mul]
      _ ≤ (x + 1) ^ 9126 := pow_le_pow_left_23a h2a
  have hstep1 := Nat.mul_le_mul_left (2 ^ 9126) h15601_a
  have hstep2 := Nat.mul_le_mul_right ((x + 1) ^ 15601) h2_9126
  have hfin : 2 ^ 9126 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (x + 1) ^ 24727 := by
    have h24727 : (x + 1) ^ 9126 * (x + 1) ^ 15601 = (x + 1) ^ 24727 :=
      (Nat.pow_add (x + 1) 9126 15601).symm
    calc
      2 ^ 9126 * (iterShortcut (a + b) x + 1) ^ 15601
          ≤ 2 ^ 9126 * (2 ^ (9126 * (a - 1)) * (x + 1) ^ 15601) := hstep1
      _ = (2 ^ 9126 * 2 ^ (9126 * (a - 1))) * (x + 1) ^ 15601 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (x + 1) ^ 9126 * (x + 1) ^ 15601 := hstep2
      _ = (x + 1) ^ 24727 := h24727
  exact ⟨h2a, hfin⟩

/-- Affine shift bonus accumulated across `m` stages of `(24727 / 15601)` telescoping. -/
def telescopingBonus24727 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => 15601 * telescopingBonus24727 (k + 1) + 9126 * (24727 ^ (k + 1) - 15601 ^ (k + 1))

set_option exponentiation.threshold 32768 in
/-- Affine-Sharpened `m`-Circuit `(24727 / 15601)` Telescoping Theorem:
    for ANY nonempty valid circuit chain `(cs, x)` of length `m`,
    `2 ^ (9126 * 15601 ^ (m - 1) * totalOddCircuits cs + telescopingBonus24727 m) ≤ (x + 1) ^ (24727 ^ m - 15601 ^ m)`. -/
theorem m_circuit_affine_telescoping_24727 (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    2 ^ (9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + telescopingBonus24727 cs.length) ≤
      (x + 1) ^ (24727 ^ cs.length - 15601 ^ cs.length) := by
  induction cs generalizing x with
  | nil => contradiction
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨h2a, h247⟩ := one_circuit_sharp_24727_15601 a b x ha hb hodd heven
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
        totalOddCircuits, Nat.add_zero, Nat.pow_one, telescopingBonus24727]
      have h9126 : 2 ^ (9126 * a) = (2 ^ a) ^ 9126 := by
        rw [Nat.mul_comm 9126 a, Nat.pow_mul]
      have hdiff : (24727 : Nat) - 15601 = 9126 := rfl
      rw [h9126, hdiff]
      exact pow_le_pow_left_23a h2a
    | cons p rest2 =>
      let cs' := p :: rest2
      let k := cs'.length
      have hne' : cs' ≠ [] := by simp [cs']
      have ih' := ih (iterShortcut (a + b) x) hne' hrest
      have hk_pos : 1 ≤ k := by simp [k, cs']
      have hk_split : k = (k - 1) + 1 := by omega
      have h15601_step : 15601 ^ (k - 1) * 15601 = 15601 ^ k := by
        calc
          15601 ^ (k - 1) * 15601 = 15601 ^ ((k - 1) + 1) := (Nat.pow_succ 15601 _).symm
          _ = 15601 ^ k := by rw [← hk_split]
      have hih_pow := pow_le_pow_left_23a (e := 15601) ih'
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hih_pow
      let D' := 24727 ^ k - 15601 ^ k
      let E' := 9126 * 15601 ^ (k - 1) * totalOddCircuits cs' + telescopingBonus24727 k
      change 2 ^ (E' * 15601) ≤ (iterShortcut (a + b) x + 1) ^ (D' * 15601) at hih_pow
      have hmul_9126 := Nat.mul_le_mul_left (2 ^ (9126 * D')) hih_pow
      have hL2 : 2 ^ (9126 * D') * 2 ^ (E' * 15601) = 2 ^ (15601 * E' + 9126 * D') := by
        rw [← Nat.pow_add, Nat.add_comm (9126 * D') (E' * 15601), Nat.mul_comm E' 15601]
      have hR2 :
          2 ^ (9126 * D') * (iterShortcut (a + b) x + 1) ^ (D' * 15601) ≤
            (x + 1) ^ (24727 * D') := by
        have h2pow : 2 ^ (9126 * D') = (2 ^ 9126) ^ D' := by rw [Nat.pow_mul]
        have hxpow : (iterShortcut (a + b) x + 1) ^ (D' * 15601) =
            ((iterShortcut (a + b) x + 1) ^ 15601) ^ D' := by
          rw [Nat.mul_comm D' 15601, Nat.pow_mul]
        have hbase := pow_le_pow_left_23a (e := D') h247
        rw [Nat.mul_pow, ← h2pow, ← hxpow, ← Nat.pow_mul] at hbase
        exact hbase
      have hpart2 : 2 ^ (15601 * E' + 9126 * D') ≤ (x + 1) ^ (24727 * D') := by
        rw [← hL2]
        exact Nat.le_trans hmul_9126 hR2
      have hpart1 : 2 ^ (9126 * 15601 ^ k * a) ≤ (x + 1) ^ (9126 * 15601 ^ k) := by
        have h9126k : 2 ^ (9126 * 15601 ^ k * a) = (2 ^ a) ^ (9126 * 15601 ^ k) := by
          rw [Nat.mul_comm (9126 * 15601 ^ k) a, Nat.pow_mul]
        rw [h9126k]
        exact pow_le_pow_left_23a h2a
      have hprod := Nat.mul_le_mul hpart1 hpart2
      rw [← Nat.pow_add, ← Nat.pow_add] at hprod
      have hlen_full : ((a, b) :: cs').length = k + 1 := rfl
      have hlen_sub : ((a, b) :: cs').length - 1 = k := by simp [k]
      have hodd_eq : totalOddCircuits ((a, b) :: cs') = a + totalOddCircuits cs' := by
        simp [totalOddCircuits]
      have hbon_eq : telescopingBonus24727 (k + 1) =
          15601 * telescopingBonus24727 k + 9126 * D' := by
        rw [hk_split]
        rfl
      have hexpL :
          9126 * 15601 ^ k * a + (15601 * E' + 9126 * D') =
            9126 * 15601 ^ (((a, b) :: cs').length - 1) * totalOddCircuits ((a, b) :: cs') +
              telescopingBonus24727 ((a, b) :: cs').length := by
        rw [hlen_sub, hlen_full, hodd_eq, hbon_eq]
        dsimp [E']
        have h15601_term : 15601 * (9126 * 15601 ^ (k - 1) * totalOddCircuits cs') =
            9126 * 15601 ^ k * totalOddCircuits cs' := by
          calc
            15601 * (9126 * 15601 ^ (k - 1) * totalOddCircuits cs')
                = (15601 * (9126 * 15601 ^ (k - 1))) * totalOddCircuits cs' := (Nat.mul_assoc _ _ _).symm
            _ = (9126 * (15601 ^ (k - 1) * 15601)) * totalOddCircuits cs' := by
                  rw [Nat.mul_left_comm 15601 9126 (15601 ^ (k - 1)), Nat.mul_comm 15601 (15601 ^ (k - 1))]
            _ = 9126 * 15601 ^ k * totalOddCircuits cs' := by rw [h15601_step]
        rw [Nat.mul_add, h15601_term, Nat.mul_add (9126 * 15601 ^ k) a (totalOddCircuits cs')]
        omega
      have hexpR : 9126 * 15601 ^ k + 24727 * D' = 24727 ^ ((a, b) :: cs').length - 15601 ^ ((a, b) :: cs').length := by
        rw [hlen_full]
        dsimp [D']
        have hle := c15601_le_24727_pow_23a k
        have h247_s : 24727 ^ (k + 1) = 24727 * 24727 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h156_s : 15601 ^ (k + 1) = 15601 * 15601 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsub : 24727 * (24727 ^ k - 15601 ^ k) = 24727 * 24727 ^ k - 24727 * 15601 ^ k :=
          Nat.mul_sub 24727 _ _
        have hmul_le : 24727 * 15601 ^ k ≤ 24727 * 24727 ^ k := Nat.mul_le_mul_left 24727 hle
        rw [h247_s, h156_s, hsub]
        omega
      rw [hexpL, hexpR] at hprod
      exact hprod

set_option exponentiation.threshold 32768 in
/-- Sharp Vertex-Floored `(24727 / 15601)` Single-Circuit Exit Law:
    raises `one_circuit_vertex_three_halves` to power `15601` via `3^15601 ≤ 2^24727`, yielding:
    `2 ^ 15601 * X ^ 15601 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (X + 1) ^ 15601 * (x + 1) ^ 24727`. -/
theorem one_circuit_vertex_24727_15601 (X a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hx' : X ≤ iterShortcut (a + b) x) :
    2 ^ a ≤ x + 1 ∧
    2 ^ 15601 * X ^ 15601 * (iterShortcut (a + b) x + 1) ^ 15601 ≤ (X + 1) ^ 15601 * (x + 1) ^ 24727 := by
  obtain ⟨h2a, hlin⟩ := one_circuit_vertex_three_halves X a b x ha hb hodd heven hx'
  let x' := iterShortcut (a + b) x
  have hpow : (2 ^ (a + 1) * X * (x' + 1)) ^ 15601 ≤ (3 ^ a * (X + 1) * (x + 1)) ^ 15601 :=
    pow_le_pow_left_23a hlin
  have h2split : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
  have hL_eq :
      (2 ^ (a + 1) * X * (x' + 1)) ^ 15601 =
        2 ^ (15601 * a) * (2 ^ 15601 * X ^ 15601 * (x' + 1) ^ 15601) := by
    rw [h2split, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 15601]
    simp only [Nat.mul_assoc]
  have hR_eq :
      (3 ^ a * (X + 1) * (x + 1)) ^ 15601 =
        (3 ^ 15601) ^ a * ((X + 1) ^ 15601 * (x + 1) ^ 15601) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 15601, Nat.pow_mul, Nat.mul_assoc]
  have h3_to_2 : (3 ^ 15601) ^ a ≤ 2 ^ (15601 * a) * 2 ^ (9126 * a) := by
    calc
      (3 ^ 15601) ^ a ≤ (2 ^ 24727) ^ a := pow_le_pow_left_23a three_15601_le_two_24727_23a
      _ = 2 ^ (24727 * a) := (Nat.pow_mul 2 24727 a).symm
      _ = 2 ^ (15601 * a + 9126 * a) := by
            congr 1
            omega
      _ = 2 ^ (15601 * a) * 2 ^ (9126 * a) := Nat.pow_add 2 _ _
  have hcomb :
      2 ^ (15601 * a) * (2 ^ 15601 * X ^ 15601 * (x' + 1) ^ 15601) ≤
        2 ^ (15601 * a) * (2 ^ (9126 * a) * ((X + 1) ^ 15601 * (x + 1) ^ 15601)) := by
    calc
      2 ^ (15601 * a) * (2 ^ 15601 * X ^ 15601 * (x' + 1) ^ 15601)
          = (2 ^ (a + 1) * X * (x' + 1)) ^ 15601 := hL_eq.symm
      _ ≤ (3 ^ a * (X + 1) * (x + 1)) ^ 15601 := hpow
      _ = (3 ^ 15601) ^ a * ((X + 1) ^ 15601 * (x + 1) ^ 15601) := hR_eq
      _ ≤ (2 ^ (15601 * a) * 2 ^ (9126 * a)) * ((X + 1) ^ 15601 * (x + 1) ^ 15601) :=
            Nat.mul_le_mul_right _ h3_to_2
      _ = 2 ^ (15601 * a) * (2 ^ (9126 * a) * ((X + 1) ^ 15601 * (x + 1) ^ 15601)) := Nat.mul_assoc _ _ _
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (one_le_pow_pos 2 (15601 * a) (by decide))
  have h2_9126 : 2 ^ (9126 * a) ≤ (x + 1) ^ 9126 := by
    rw [Nat.mul_comm 9126 a, Nat.pow_mul]
    exact pow_le_pow_left_23a h2a
  have hfin :
      2 ^ (9126 * a) * ((X + 1) ^ 15601 * (x + 1) ^ 15601) ≤ (X + 1) ^ 15601 * (x + 1) ^ 24727 := by
    calc
      2 ^ (9126 * a) * ((X + 1) ^ 15601 * (x + 1) ^ 15601)
          ≤ (x + 1) ^ 9126 * ((X + 1) ^ 15601 * (x + 1) ^ 15601) := Nat.mul_le_mul_right _ h2_9126
      _ = (X + 1) ^ 15601 * ((x + 1) ^ 9126 * (x + 1) ^ 15601) := Nat.mul_left_comm _ _ _
      _ = (X + 1) ^ 15601 * (x + 1) ^ 24727 := by
            have h24727 : (x + 1) ^ 9126 * (x + 1) ^ 15601 = (x + 1) ^ 24727 :=
              (Nat.pow_add (x + 1) 9126 15601).symm
            rw [h24727]
  exact ⟨h2a, Nat.le_trans hcancel hfin⟩

/-- Vertex-floored affine shift bonus across `m` stages of `(24727 / 15601)` telescoping (`15601` weight). -/
def vertexBonus24727 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => 15601 * vertexBonus24727 (k + 1) + 15601 * (24727 ^ (k + 1) - 15601 ^ (k + 1))

set_option exponentiation.threshold 32768 in
/-- Vertex-Floored `m`-Circuit `(24727 / 15601)` Telescoping Theorem:
    for ANY nonempty valid circuit chain `(cs, x)` of length `m` obeying `AllStartsGe X cs x`, proves:
    `2 ^ (9126 * 15601 ^ (m - 1) * totalOddCircuits cs + vertexBonus24727 m) * X ^ (vertexBonus24727 m) ≤`
    `(X + 1) ^ (vertexBonus24727 m) * (x + 1) ^ (24727 ^ m - 15601 ^ m)`. -/
theorem m_circuit_vertex_telescoping_24727 (X : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) (hge : AllStartsGe X cs x) :
    2 ^ (9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus24727 cs.length) *
        X ^ (vertexBonus24727 cs.length) ≤
      (X + 1) ^ (vertexBonus24727 cs.length) * (x + 1) ^ (24727 ^ cs.length - 15601 ^ cs.length) := by
  induction cs generalizing x with
  | nil => contradiction
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨_, hge_rest⟩ := hge
    cases rest with
    | nil =>
      have h2a : 2 ^ a ≤ x + 1 := by
        have hmin := circuit_local_min_divisibility a x hodd
        have h2pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
        omega
      simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
        totalOddCircuits, Nat.add_zero, Nat.pow_one, vertexBonus24727, Nat.one_mul]
      have h9126 : 2 ^ (9126 * a) = (2 ^ a) ^ 9126 := by
        rw [Nat.mul_comm 9126 a, Nat.pow_mul]
      have hdiff : (24727 : Nat) - 15601 = 9126 := rfl
      rw [h9126, hdiff]
      exact pow_le_pow_left_23a h2a
    | cons p rest2 =>
      let cs' := p :: rest2
      let k := cs'.length
      have hne' : cs' ≠ [] := by simp [cs']
      have hx' : X ≤ iterShortcut (a + b) x := by
        rcases p with ⟨a', b'⟩
        exact hge_rest.1
      obtain ⟨h2a, h247⟩ := one_circuit_vertex_24727_15601 X a b x ha hb hodd heven hx'
      have ih' := ih (iterShortcut (a + b) x) hne' hrest hge_rest
      have hk_pos : 1 ≤ k := by simp [k, cs']
      have hk_split : k = (k - 1) + 1 := by omega
      have h15601_step : 15601 ^ (k - 1) * 15601 = 15601 ^ k := by
        calc
          15601 ^ (k - 1) * 15601 = 15601 ^ ((k - 1) + 1) := (Nat.pow_succ 15601 _).symm
          _ = 15601 ^ k := by rw [← hk_split]
      let D' := 24727 ^ k - 15601 ^ k
      let B' := vertexBonus24727 k
      let E' := 9126 * 15601 ^ (k - 1) * totalOddCircuits cs' + B'
      have hih_pow := pow_le_pow_left_23a (e := 15601) ih'
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hih_pow
      change 2 ^ (E' * 15601) * X ^ (B' * 15601) ≤
        (X + 1) ^ (B' * 15601) * (iterShortcut (a + b) x + 1) ^ (D' * 15601) at hih_pow
      have hstep_pow := pow_le_pow_left_23a (e := D') h247
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hstep_pow
      let B_next := vertexBonus24727 (k + 1)
      have hB_eq : 15601 * B' + 15601 * D' = B_next := by
        dsimp [B_next, B', D']
        rw [hk_split]
        rfl
      have hm1 :
          (2 ^ (E' * 15601) * X ^ (B' * 15601)) * (2 ^ (15601 * D') * X ^ (15601 * D')) ≤
            ((X + 1) ^ (B' * 15601) * (iterShortcut (a + b) x + 1) ^ (D' * 15601)) *
              (2 ^ (15601 * D') * X ^ (15601 * D')) :=
        Nat.mul_le_mul_right _ hih_pow
      have hm1_L :
          (2 ^ (E' * 15601) * X ^ (B' * 15601)) * (2 ^ (15601 * D') * X ^ (15601 * D')) =
            2 ^ (15601 * E' + 15601 * D') * X ^ B_next := by
        calc
          (2 ^ (E' * 15601) * X ^ (B' * 15601)) * (2 ^ (15601 * D') * X ^ (15601 * D'))
              = (2 ^ (E' * 15601) * 2 ^ (15601 * D')) * (X ^ (B' * 15601) * X ^ (15601 * D')) :=
                  Nat.mul_mul_mul_comm _ _ _ _
          _ = 2 ^ (15601 * E' + 15601 * D') * X ^ B_next := by
                rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm E' 15601, Nat.mul_comm B' 15601, hB_eq]
      have hm1_M :
          ((X + 1) ^ (B' * 15601) * (iterShortcut (a + b) x + 1) ^ (D' * 15601)) *
              (2 ^ (15601 * D') * X ^ (15601 * D')) =
            (X + 1) ^ (B' * 15601) * (2 ^ (15601 * D') * X ^ (15601 * D') *
              (iterShortcut (a + b) x + 1) ^ (15601 * D')) := by
        rw [Nat.mul_comm D' 15601, Nat.mul_assoc ((X + 1) ^ (B' * 15601)),
            Nat.mul_comm ((iterShortcut (a + b) x + 1) ^ (15601 * D'))]
      have hm2 :
          (X + 1) ^ (B' * 15601) * (2 ^ (15601 * D') * X ^ (15601 * D') *
              (iterShortcut (a + b) x + 1) ^ (15601 * D')) ≤
            (X + 1) ^ (B' * 15601) * ((X + 1) ^ (15601 * D') * (x + 1) ^ (24727 * D')) :=
        Nat.mul_le_mul_left _ hstep_pow
      have hm2_R :
          (X + 1) ^ (B' * 15601) * ((X + 1) ^ (15601 * D') * (x + 1) ^ (24727 * D')) =
            (X + 1) ^ B_next * (x + 1) ^ (24727 * D') := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm B' 15601, hB_eq]
      have hpart2 :
          2 ^ (15601 * E' + 15601 * D') * X ^ B_next ≤ (X + 1) ^ B_next * (x + 1) ^ (24727 * D') := by
        rw [← hm1_L]
        calc
          (2 ^ (E' * 15601) * X ^ (B' * 15601)) * (2 ^ (15601 * D') * X ^ (15601 * D'))
              ≤ ((X + 1) ^ (B' * 15601) * (iterShortcut (a + b) x + 1) ^ (D' * 15601)) *
                  (2 ^ (15601 * D') * X ^ (15601 * D')) := hm1
          _ = (X + 1) ^ (B' * 15601) * (2 ^ (15601 * D') * X ^ (15601 * D') *
                (iterShortcut (a + b) x + 1) ^ (15601 * D')) := hm1_M
          _ ≤ (X + 1) ^ (B' * 15601) * ((X + 1) ^ (15601 * D') * (x + 1) ^ (24727 * D')) := hm2
          _ = (X + 1) ^ B_next * (x + 1) ^ (24727 * D') := hm2_R
      have hpart1 : 2 ^ (9126 * 15601 ^ k * a) ≤ (x + 1) ^ (9126 * 15601 ^ k) := by
        have h9126k : 2 ^ (9126 * 15601 ^ k * a) = (2 ^ a) ^ (9126 * 15601 ^ k) := by
          rw [Nat.mul_comm (9126 * 15601 ^ k) a, Nat.pow_mul]
        rw [h9126k]
        exact pow_le_pow_left_23a h2a
      have hprod := Nat.mul_le_mul hpart1 hpart2
      have hL_tot :
          2 ^ (9126 * 15601 ^ k * a) * (2 ^ (15601 * E' + 15601 * D') * X ^ B_next) =
            2 ^ (9126 * 15601 ^ k * a + (15601 * E' + 15601 * D')) * X ^ B_next := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hR_tot :
          (x + 1) ^ (9126 * 15601 ^ k) * ((X + 1) ^ B_next * (x + 1) ^ (24727 * D')) =
            (X + 1) ^ B_next * (x + 1) ^ (9126 * 15601 ^ k + 24727 * D') := by
        rw [Nat.mul_left_comm ((x + 1) ^ (9126 * 15601 ^ k)), ← Nat.pow_add]
      have hlen_full : ((a, b) :: cs').length = k + 1 := rfl
      have hlen_sub : ((a, b) :: cs').length - 1 = k := by simp [k]
      have hodd_eq : totalOddCircuits ((a, b) :: cs') = a + totalOddCircuits cs' := by
        simp [totalOddCircuits]
      have hexpL :
          9126 * 15601 ^ k * a + (15601 * E' + 15601 * D') =
            9126 * 15601 ^ (((a, b) :: cs').length - 1) * totalOddCircuits ((a, b) :: cs') +
              vertexBonus24727 ((a, b) :: cs').length := by
        rw [hlen_sub, hlen_full, hodd_eq]
        change 9126 * 15601 ^ k * a + (15601 * (9126 * 15601 ^ (k - 1) * totalOddCircuits cs' + B') + 15601 * D') =
          9126 * 15601 ^ k * (a + totalOddCircuits cs') + B_next
        have h15601_term : 15601 * (9126 * 15601 ^ (k - 1) * totalOddCircuits cs') =
            9126 * 15601 ^ k * totalOddCircuits cs' := by
          calc
            15601 * (9126 * 15601 ^ (k - 1) * totalOddCircuits cs')
                = (15601 * (9126 * 15601 ^ (k - 1))) * totalOddCircuits cs' := (Nat.mul_assoc _ _ _).symm
            _ = (9126 * (15601 ^ (k - 1) * 15601)) * totalOddCircuits cs' := by
                  rw [Nat.mul_left_comm 15601 9126 (15601 ^ (k - 1)), Nat.mul_comm 15601 (15601 ^ (k - 1))]
            _ = 9126 * 15601 ^ k * totalOddCircuits cs' := by rw [h15601_step]
        rw [Nat.mul_add, h15601_term, Nat.mul_add (9126 * 15601 ^ k) a (totalOddCircuits cs'), ← hB_eq]
        omega
      have hexpR : 9126 * 15601 ^ k + 24727 * D' = 24727 ^ ((a, b) :: cs').length - 15601 ^ ((a, b) :: cs').length := by
        rw [hlen_full]
        dsimp [D']
        have hle := c15601_le_24727_pow_23a k
        have h247_s : 24727 ^ (k + 1) = 24727 * 24727 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h156_s : 15601 ^ (k + 1) = 15601 * 15601 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsub : 24727 * (24727 ^ k - 15601 ^ k) = 24727 * 24727 ^ k - 24727 * 15601 ^ k :=
          Nat.mul_sub 24727 _ _
        have hmul_le : 24727 * 15601 ^ k ≤ 24727 * 24727 ^ k := Nat.mul_le_mul_left 24727 hle
        rw [h247_s, h156_s, hsub]
        omega
      rw [hL_tot, hR_tot, hexpL, hexpR] at hprod
      exact hprod

set_option exponentiation.threshold 262144 in
private theorem pow_864m_5000 : 864000000 ^ 5000 < 2 ^ 148433 := by decide

private theorem vertex24727_bonus18_ratio_ok :
    ((List.range 18).all (fun i =>
      let m := i + 1
      let Dm := 24727 ^ m - 15601 ^ m
      let Bm := vertexBonus24727 m
      let Em := 9126 * 15601 ^ (m - 1) * 190537 + Bm
      decide (148433 * (8388609 * Dm) ≤ 5000 * (8388609 * Em - Bm)))) = true := by
  decide

set_option exponentiation.threshold 262144 in
private theorem x_min_floor_864m_aux
    (M0 K : Nat) (cs : List (Nat × Nat)) (x_min : Nat)
    (hM0 : 1 ≤ M0) (hK : 1 ≤ K) (hne : cs ≠ [])
    (hge : AllStartsGe M0 cs x_min) (hv : ValidCircuits cs x_min)
    (hbernK : (M0 + 1) ^ K ≤ 2 * M0 ^ K)
    (hrat : 148433 * (K * (24727 ^ cs.length - 15601 ^ cs.length)) ≤
      5000 * (K * (9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus24727 cs.length) -
        vertexBonus24727 cs.length)) :
    864000000 ≤ x_min + 1 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have htel := m_circuit_vertex_telescoping_24727 M0 cs x_min hne hv hge
  let D_m := 24727 ^ cs.length - 15601 ^ cs.length
  let B_m := vertexBonus24727 cs.length
  let E_m := 9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + B_m
  have hD_pos : 1 ≤ D_m := diff_24727_15601_pos_23a cs.length hm_pos
  have hpowK := pow_le_pow_left_23a (e := K) htel
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpowK
  change 2 ^ (E_m * K) * M0 ^ (B_m * K) ≤ (M0 + 1) ^ (B_m * K) * (x_min + 1) ^ (D_m * K) at hpowK
  have hbernB : (M0 + 1) ^ (B_m * K) ≤ 2 ^ B_m * M0 ^ (B_m * K) := by
    have hb := pow_le_pow_left_23a (e := B_m) hbernK
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm K B_m] at hb
    exact hb
  have hstep1 :
      2 ^ (E_m * K) * M0 ^ (B_m * K) ≤
        2 ^ B_m * (x_min + 1) ^ (D_m * K) * M0 ^ (B_m * K) := by
    calc
      2 ^ (E_m * K) * M0 ^ (B_m * K)
          ≤ (M0 + 1) ^ (B_m * K) * (x_min + 1) ^ (D_m * K) := hpowK
      _ ≤ (2 ^ B_m * M0 ^ (B_m * K)) * (x_min + 1) ^ (D_m * K) := Nat.mul_le_mul_right _ hbernB
      _ = 2 ^ B_m * (x_min + 1) ^ (D_m * K) * M0 ^ (B_m * K) := by
            rw [Nat.mul_right_comm (2 ^ B_m) (M0 ^ (B_m * K)) ((x_min + 1) ^ (D_m * K))]
  have hnoM := Nat.le_of_mul_le_mul_right hstep1 (one_le_pow_pos M0 (B_m * K) hM0)
  have hBm_le : B_m ≤ K * E_m := by
    have h1 : B_m ≤ E_m := Nat.le_add_left B_m _
    have h2 : E_m ≤ K * E_m := Nat.le_mul_of_pos_left E_m hK
    omega
  have hL_split : 2 ^ (E_m * K) = 2 ^ B_m * 2 ^ (K * E_m - B_m) := by
    rw [Nat.mul_comm E_m K, ← Nat.pow_add]
    congr 1
    omega
  rw [hL_split] at hnoM
  have hclean := Nat.le_of_mul_le_mul_left hnoM (one_le_pow_pos 2 B_m (by decide))
  rw [Nat.mul_comm D_m K] at hclean
  have h864_pow := pow_lt_pow_base_23a pow_864m_5000 (by exact Nat.mul_pos hK hD_pos)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h864_pow
  have h2_mono : 2 ^ (148433 * (K * D_m)) ≤ 2 ^ (5000 * (K * E_m - B_m)) :=
    pow_le_pow_exp_23a (by decide) hrat
  have hclean_pow := pow_le_pow_left_23a (e := 5000) hclean
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (K * E_m - B_m) 5000,
      Nat.mul_comm (K * D_m) 5000] at hclean_pow
  have hchain : 864000000 ^ (5000 * (K * D_m)) < (x_min + 1) ^ (5000 * (K * D_m)) :=
    Nat.lt_of_lt_of_le h864_pow (Nat.le_trans h2_mono hclean_pow)
  have hpos_exp : 1 ≤ 5000 * (K * D_m) := Nat.mul_pos (by decide) (Nat.mul_pos hK hD_pos)
  have hlt : 864000000 < x_min + 1 := pow_lt_cancel_left_23a hpos_exp hchain
  omega

/-- Vertex-Floored `864,000,000` Floor at `m ≤ 18` Circuits:
    coupling `m_circuit_vertex_telescoping_24727` at `X = 16,777,217` (`nontrivial_cycle_all_ge_16777217`)
    with `190,537 ≤ totalOddCircuits cs` (`simons_de_weger_61_circuits_492k_bound`) and symbolic
    Bernoulli `16777218 ^ 8388609 ≤ 2 * 16777217 ^ 8388609` pushes `x_min + 1` unconditionally above
    **`864,000,000`**. -/
theorem x_min_floor_864m_at_18_circuits
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (_hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe 16777217 cs x_min) (hv : ValidCircuits cs x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    864000000 ≤ x_min + 1 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hbernK := gen_bernoulli_half_23a 16777217 8388609 (by decide) (by decide)
  have hrat_min :
      148433 * (8388609 * (24727 ^ cs.length - 15601 ^ cs.length)) ≤
        5000 * (8388609 * (9126 * 15601 ^ (cs.length - 1) * 190537 + vertexBonus24727 cs.length) -
          vertexBonus24727 cs.length) := by
    have hall := List.all_eq_true.mp vertex24727_bonus18_ratio_ok (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hE_mono :
      9126 * 15601 ^ (cs.length - 1) * 190537 + vertexBonus24727 cs.length ≤
        9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus24727 cs.length :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _
  have hrat :
      148433 * (8388609 * (24727 ^ cs.length - 15601 ^ cs.length)) ≤
        5000 * (8388609 * (9126 * 15601 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus24727 cs.length) -
          vertexBonus24727 cs.length) := by
    have h1 := Nat.mul_le_mul_left 8388609 hE_mono
    have h2 := Nat.sub_le_sub_right h1 (vertexBonus24727 cs.length)
    exact Nat.le_trans hrat_min (Nat.mul_le_mul_left 5000 h2)
  exact x_min_floor_864m_aux 16777217 8388609 cs x_min (by decide) (by decide) hne hge hv hbernK hrat

private theorem rising_chain_embeds_23a (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    obtain ⟨hox, hrx⟩ := hodd
    have hne : x % 2 ≠ 0 := by omega
    have hev : (3 * x + 1) % 2 = 0 := by omega
    have hc1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; simp [hne]
    have hc2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; simp [hev]
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; simp [hne]
    have h2eq : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, hc1, hc2, hsx]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2eq]
    exact ih (shortcutStep x) hrx

private theorem falling_chain_embeds_23a (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    obtain ⟨hey, hry⟩ := heven
    have hc1 : collatzStep y = y / 2 := by unfold collatzStep; simp [hey]
    have hs1 : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hey]
    have h1eq : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, hc1, hs1]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, h1eq, ih (shortcutStep y) hry, iterShortcut_add 1 b y]
    rfl

private theorem circuits_embed_all_ge_23a :
    ∀ (cs : List (Nat × Nat)) (x X : Nat),
      ValidCircuits cs x →
      (∀ t, X ≤ iterCollatz t x) →
      AllStartsGe X cs x := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _; trivial
  | cons ab rest ih =>
    intro x X hv hge
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    refine ⟨?_, ?_⟩
    · simpa [iterCollatz] using hge 0
    · apply ih (iterShortcut (a + b) x) X hrest
      intro t
      have hr := rising_chain_embeds_23a a x hodd
      have hf := falling_chain_embeds_23a b (iterShortcut a x) heven
      have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
        rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
      rw [← hstep, ← iterCollatz_add]
      exact hge ((2 * a + b) + t)

private theorem circuits_embed_it_full_23a (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  induction cs generalizing x with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := rising_chain_embeds_23a a x hodd
    have hf := falling_chain_embeds_23a b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, hstep, ih (iterShortcut (a + b) x) hrest, ← iterShortcut_add]

/-- Global `m ≤ 18` Nontrivial Cycle Vertex `864,000,000` Floor:
    for ANY closed nontrivial `m ≤ 18`-circuit cycle `(cs, n)`, there exists a rotated minimum
    vertex `x_min` with **`864,000,000 ≤ x_min + 1`**. -/
theorem nontrivial_18_circuit_min_vertex_ge_864m (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x_min cs',
      cs' ≠ [] ∧ cs'.length = cs.length ∧ 1 ≤ x_min ∧
      ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) ∧
      ValidCircuits cs' x_min ∧ iterShortcut (totalStepsCircuits cs') x_min = x_min ∧
      totalOddCircuits cs' = totalOddCircuits cs ∧
      864000000 ≤ x_min + 1 := by
  obtain ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', _, _⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_full_23a cs' x_min hv', hcyc']
  have hp_pos : 1 ≤ totalCollatzPeriodCircuits cs' := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := hv'
      simp only [totalCollatzPeriodCircuits]
      omega
  have hall_16m : ∀ t, 16777217 ≤ iterCollatz t x_min :=
    nontrivial_cycle_all_ge_16777217 x_min (totalCollatzPeriodCircuits cs') hx_pos hp_pos hcol hx_nontriv
  have hge_16m : AllStartsGe 16777217 cs' x_min :=
    circuits_embed_all_ge_23a cs' x_min 16777217 hv' hall_16m
  have hA_lo : 190537 ≤ totalOddCircuits cs' :=
    (simons_de_weger_61_circuits_492k_bound cs' x_min hne' (by omega) hx_pos hv' hcyc' hx_nontriv).1
  have h864 := x_min_floor_864m_at_18_circuits cs' x_min hne' (by omega) hx_pos hge_16m hv' hA_lo
  exact ⟨x_min, cs', hne', hlen', hx_pos, hx_nontriv, hv', hcyc', hodd', h864⟩

end CollatzLean
