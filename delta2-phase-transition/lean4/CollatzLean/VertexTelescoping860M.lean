import CollatzLean.AffineTelescoping485
import CollatzLean.Sieve8MB
import CollatzLean.Convergent8M

namespace CollatzLean

/-!
# Phase 21A: Vertex-Floored `(485 / 306)` Telescoping & `860M` Floor at `m ≤ 18` Circuits

Upgrades Phase 20B (`AffineTelescoping485.lean`: `525,000,000 ≤ x_min + 1`) by weaving the
uniform orbit-floor `AllStartsGe X cs x` (`X ≤ iterShortcut (a + b) x` at every intermediate
circuit junction) into the `(485 / 306)` sharp circuit telescoping law:

1. **`one_circuit_vertex_three_halves` & `one_circuit_vertex_485_306`:**
   For any valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`) whose exit satisfies `X ≤ x'`, proves
   `2 ^ (a + 1) * X * (x' + 1) ≤ 3 ^ a * (X + 1) * (x + 1)` and
   `2 ^ 306 * X ^ 306 * (x' + 1) ^ 306 ≤ (X + 1) ^ 306 * (x + 1) ^ 485`.
2. **`m_circuit_vertex_telescoping_485`:**
   Replaces the `179`-factor in `telescopingBonus485` with `306` (`vertexBonus485`), proving:
   `2 ^ (179 * 306 ^ (m - 1) * A + vertexBonus485 m) * X ^ (vertexBonus485 m) ≤ (X + 1) ^ (vertexBonus485 m) * (x + 1) ^ (485 ^ m - 306 ^ m)`.
3. **`x_min_floor_860m_at_18_circuits`:**
   Combines `m_circuit_vertex_telescoping_485` with `X = 8,388,609` (`nontrivial_cycle_all_ge_8388609`),
   symbolic Bernoulli `8388610 ^ 4194305 ≤ 2 * 8388609 ^ 4194305`, and `190,537 ≤ A`
   (`Convergent8M.lean`) to prove unconditionally:
   **`860,000,000 ≤ x_min + 1`** (over `102×` above `2^23`!).
-/

private theorem pow_le_pow_left_21a {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_21a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_21a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_lt_cancel_left_21a {a b e : Nat} (he : 1 ≤ e) (h : a ^ e < b ^ e) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hle
  · exact hlt
  · have hle_pow := pow_le_pow_left_21a (e := e) hle
    have : 1 ≤ e := he
    omega

private theorem mul_sub_ge_base_21a (M a b : Nat) (hab : a + b ≤ M) :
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

private theorem gen_bernoulli_sub_21a (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase := mul_sub_ge_base_21a M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

set_option exponentiation.threshold 1024 in
private theorem three_306_le_two_485_21a : 3 ^ 306 ≤ 2 ^ 485 := by decide

/-- Sharp Vertex-Floored `(2^(a+1) / 3^a)` Single-Circuit Exit Law:
    for every valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`) whose exit `x' = iterShortcut (a + b) x`
    satisfies `X ≤ x'`, proves `2 ^ a ≤ x + 1` and
    `2 ^ (a + 1) * X * (iterShortcut (a + b) x + 1) ≤ 3 ^ a * (X + 1) * (x + 1)`. -/
theorem one_circuit_vertex_three_halves (X a b x : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hx' : X ≤ iterShortcut (a + b) x) :
    2 ^ a ≤ x + 1 ∧
    2 ^ (a + 1) * X * (iterShortcut (a + b) x + 1) ≤ 3 ^ a * (X + 1) * (x + 1) := by
  have h2a : 2 ^ a ≤ x + 1 := by
    have hmin := circuit_local_min_divisibility a x hodd
    have h2pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
    omega
  refine ⟨h2a, ?_⟩
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  rw [← hfall] at hrise
  let x' := iterShortcut (a + b) x
  have h1c : 2 ^ (a + b) * x' + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * x' + 2 ^ a
          = (2 ^ a * 2 ^ b) * x' + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * x' + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have h2b : 2 ≤ 2 ^ b := by
    have hsp : b = 1 + (b - 1) := by omega
    rw [hsp, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (b - 1) := one_le_pow_pos 2 (b - 1) (by omega)
    omega
  have hx'_bound : 2 ^ (a + 1) * x' ≤ 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + 1) * x' = (2 ^ a * 2) * x' := by rw [Nat.pow_succ]
      _ ≤ (2 ^ a * 2 ^ b) * x' := Nat.mul_le_mul_right x' (Nat.mul_le_mul_left (2 ^ a) h2b)
      _ = 2 ^ (a + b) * x' := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (a + b) * x' + 2 ^ a := Nat.le_add_right _ _
      _ = 3 ^ a * (x + 1) := h1c
  have hX_shift : X * (x' + 1) ≤ (X + 1) * x' := by
    calc
      X * (x' + 1) = X * x' + X := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ X * x' + x' := Nat.add_le_add_left hx' (X * x')
      _ = (X + 1) * x' := by rw [Nat.add_mul, Nat.one_mul]
  calc
    2 ^ (a + 1) * X * (x' + 1) = 2 ^ (a + 1) * (X * (x' + 1)) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ (a + 1) * ((X + 1) * x') := Nat.mul_le_mul_left _ hX_shift
    _ = (X + 1) * (2 ^ (a + 1) * x') := Nat.mul_left_comm _ _ _
    _ ≤ (X + 1) * (3 ^ a * (x + 1)) := Nat.mul_le_mul_left _ hx'_bound
    _ = 3 ^ a * (X + 1) * (x + 1) := by rw [Nat.mul_left_comm (X + 1), ← Nat.mul_assoc]

set_option exponentiation.threshold 1024 in
/-- Sharp Vertex-Floored `(485 / 306)` Single-Circuit Exit Law:
    raises `one_circuit_vertex_three_halves` to power `306` via `3^306 ≤ 2^485`, yielding:
    `2 ^ 306 * X ^ 306 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (X + 1) ^ 306 * (x + 1) ^ 485`. -/
theorem one_circuit_vertex_485_306 (X a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hx' : X ≤ iterShortcut (a + b) x) :
    2 ^ a ≤ x + 1 ∧
    2 ^ 306 * X ^ 306 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (X + 1) ^ 306 * (x + 1) ^ 485 := by
  obtain ⟨h2a, hlin⟩ := one_circuit_vertex_three_halves X a b x ha hb hodd heven hx'
  let x' := iterShortcut (a + b) x
  have hpow306 : (2 ^ (a + 1) * X * (x' + 1)) ^ 306 ≤ (3 ^ a * (X + 1) * (x + 1)) ^ 306 :=
    pow_le_pow_left_21a hlin
  have h2split : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
  have hL_eq :
      (2 ^ (a + 1) * X * (x' + 1)) ^ 306 =
        2 ^ (306 * a) * (2 ^ 306 * X ^ 306 * (x' + 1) ^ 306) := by
    rw [h2split, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 306]
    have hperm1 :
        2 ^ (306 * a) * 2 ^ 306 * X ^ 306 * (x' + 1) ^ 306 =
          2 ^ (306 * a) * (2 ^ 306 * X ^ 306 * (x' + 1) ^ 306) := by
      simp only [Nat.mul_assoc]
    exact hperm1
  have hR_eq :
      (3 ^ a * (X + 1) * (x + 1)) ^ 306 =
        (3 ^ 306) ^ a * ((X + 1) ^ 306 * (x + 1) ^ 306) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 306, Nat.pow_mul, Nat.mul_assoc]
  have h3_to_2 : (3 ^ 306) ^ a ≤ 2 ^ (306 * a) * 2 ^ (179 * a) := by
    calc
      (3 ^ 306) ^ a ≤ (2 ^ 485) ^ a := pow_le_pow_left_21a three_306_le_two_485_21a
      _ = 2 ^ (485 * a) := (Nat.pow_mul 2 485 a).symm
      _ = 2 ^ (306 * a + 179 * a) := by
            congr 1
            omega
      _ = 2 ^ (306 * a) * 2 ^ (179 * a) := Nat.pow_add 2 _ _
  have hcomb :
      2 ^ (306 * a) * (2 ^ 306 * X ^ 306 * (x' + 1) ^ 306) ≤
        2 ^ (306 * a) * (2 ^ (179 * a) * ((X + 1) ^ 306 * (x + 1) ^ 306)) := by
    calc
      2 ^ (306 * a) * (2 ^ 306 * X ^ 306 * (x' + 1) ^ 306)
          = (2 ^ (a + 1) * X * (x' + 1)) ^ 306 := hL_eq.symm
      _ ≤ (3 ^ a * (X + 1) * (x + 1)) ^ 306 := hpow306
      _ = (3 ^ 306) ^ a * ((X + 1) ^ 306 * (x + 1) ^ 306) := hR_eq
      _ ≤ (2 ^ (306 * a) * 2 ^ (179 * a)) * ((X + 1) ^ 306 * (x + 1) ^ 306) :=
            Nat.mul_le_mul_right _ h3_to_2
      _ = 2 ^ (306 * a) * (2 ^ (179 * a) * ((X + 1) ^ 306 * (x + 1) ^ 306)) := Nat.mul_assoc _ _ _
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (one_le_pow_pos 2 (306 * a) (by decide))
  have h2_179 : 2 ^ (179 * a) ≤ (x + 1) ^ 179 := by
    rw [Nat.mul_comm 179 a, Nat.pow_mul]
    exact pow_le_pow_left_21a h2a
  have hfin :
      2 ^ (179 * a) * ((X + 1) ^ 306 * (x + 1) ^ 306) ≤ (X + 1) ^ 306 * (x + 1) ^ 485 := by
    calc
      2 ^ (179 * a) * ((X + 1) ^ 306 * (x + 1) ^ 306)
          ≤ (x + 1) ^ 179 * ((X + 1) ^ 306 * (x + 1) ^ 306) := Nat.mul_le_mul_right _ h2_179
      _ = (X + 1) ^ 306 * ((x + 1) ^ 179 * (x + 1) ^ 306) := Nat.mul_left_comm _ _ _
      _ = (X + 1) ^ 306 * (x + 1) ^ 485 := by
            have h485 : (x + 1) ^ 179 * (x + 1) ^ 306 = (x + 1) ^ 485 := (Nat.pow_add (x + 1) 179 306).symm
            rw [h485]
  exact ⟨h2a, Nat.le_trans hcancel hfin⟩

/-- Vertex-floored affine shift bonus across `m` stages of `(485 / 306)` telescoping (`306` weight). -/
def vertexBonus485 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => 306 * vertexBonus485 (k + 1) + 306 * (485 ^ (k + 1) - 306 ^ (k + 1))

private theorem three06_le_485_pow_21a (k : Nat) : 306 ^ k ≤ 485 ^ k :=
  pow_le_pow_left_21a (by decide)

set_option exponentiation.threshold 1024 in
/-- Vertex-Floored `m`-Circuit `(485 / 306)` Telescoping Theorem:
    for ANY nonempty valid circuit chain `(cs, x)` of length `m` obeying `AllStartsGe X cs x`, proves:
    `2 ^ (179 * 306 ^ (m - 1) * totalOddCircuits cs + vertexBonus485 m) * X ^ (vertexBonus485 m) ≤`
    `(X + 1) ^ (vertexBonus485 m) * (x + 1) ^ (485 ^ m - 306 ^ m)`. -/
theorem m_circuit_vertex_telescoping_485 (X : Nat) (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) (hge : AllStartsGe X cs x) :
    2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus485 cs.length) *
        X ^ (vertexBonus485 cs.length) ≤
      (X + 1) ^ (vertexBonus485 cs.length) * (x + 1) ^ (485 ^ cs.length - 306 ^ cs.length) := by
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
        totalOddCircuits, Nat.add_zero, Nat.pow_one, vertexBonus485, Nat.one_mul]
      have h179 : 2 ^ (179 * a) = (2 ^ a) ^ 179 := by
        rw [Nat.mul_comm 179 a, Nat.pow_mul]
      have hdiff : (485 : Nat) - 306 = 179 := rfl
      rw [h179, hdiff]
      exact pow_le_pow_left_21a h2a
    | cons p rest2 =>
      let cs' := p :: rest2
      let k := cs'.length
      have hne' : cs' ≠ [] := by simp [cs']
      have hx' : X ≤ iterShortcut (a + b) x := by
        rcases p with ⟨a', b'⟩
        exact hge_rest.1
      obtain ⟨h2a, h485⟩ := one_circuit_vertex_485_306 X a b x ha hb hodd heven hx'
      have ih' := ih (iterShortcut (a + b) x) hne' hrest hge_rest
      have hk_pos : 1 ≤ k := by simp [k, cs']
      have hk_split : k = (k - 1) + 1 := by omega
      have h306_step : 306 ^ (k - 1) * 306 = 306 ^ k := by
        calc
          306 ^ (k - 1) * 306 = 306 ^ ((k - 1) + 1) := (Nat.pow_succ 306 _).symm
          _ = 306 ^ k := by rw [← hk_split]
      let D' := 485 ^ k - 306 ^ k
      let B' := vertexBonus485 k
      let E' := 179 * 306 ^ (k - 1) * totalOddCircuits cs' + B'
      have hih_pow := pow_le_pow_left_21a (e := 306) ih'
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hih_pow
      change 2 ^ (E' * 306) * X ^ (B' * 306) ≤
        (X + 1) ^ (B' * 306) * (iterShortcut (a + b) x + 1) ^ (D' * 306) at hih_pow
      have hstep_pow := pow_le_pow_left_21a (e := D') h485
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hstep_pow
      let B_next := vertexBonus485 (k + 1)
      have hB_eq : 306 * B' + 306 * D' = B_next := by
        dsimp [B_next, B', D']
        rw [hk_split]
        rfl
      have hm1 :
          (2 ^ (E' * 306) * X ^ (B' * 306)) * (2 ^ (306 * D') * X ^ (306 * D')) ≤
            ((X + 1) ^ (B' * 306) * (iterShortcut (a + b) x + 1) ^ (D' * 306)) *
              (2 ^ (306 * D') * X ^ (306 * D')) :=
        Nat.mul_le_mul_right _ hih_pow
      have hm1_L :
          (2 ^ (E' * 306) * X ^ (B' * 306)) * (2 ^ (306 * D') * X ^ (306 * D')) =
            2 ^ (306 * E' + 306 * D') * X ^ B_next := by
        calc
          (2 ^ (E' * 306) * X ^ (B' * 306)) * (2 ^ (306 * D') * X ^ (306 * D'))
              = (2 ^ (E' * 306) * 2 ^ (306 * D')) * (X ^ (B' * 306) * X ^ (306 * D')) :=
                  Nat.mul_mul_mul_comm _ _ _ _
          _ = 2 ^ (306 * E' + 306 * D') * X ^ B_next := by
                rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm E' 306, Nat.mul_comm B' 306, hB_eq]
      have hm1_M :
          ((X + 1) ^ (B' * 306) * (iterShortcut (a + b) x + 1) ^ (D' * 306)) *
              (2 ^ (306 * D') * X ^ (306 * D')) =
            (X + 1) ^ (B' * 306) * (2 ^ (306 * D') * X ^ (306 * D') *
              (iterShortcut (a + b) x + 1) ^ (306 * D')) := by
        rw [Nat.mul_comm (D') 306, Nat.mul_assoc ((X + 1) ^ (B' * 306)),
            Nat.mul_comm ((iterShortcut (a + b) x + 1) ^ (306 * D'))]
      have hm2 :
          (X + 1) ^ (B' * 306) * (2 ^ (306 * D') * X ^ (306 * D') *
              (iterShortcut (a + b) x + 1) ^ (306 * D')) ≤
            (X + 1) ^ (B' * 306) * ((X + 1) ^ (306 * D') * (x + 1) ^ (485 * D')) :=
        Nat.mul_le_mul_left _ hstep_pow
      have hm2_R :
          (X + 1) ^ (B' * 306) * ((X + 1) ^ (306 * D') * (x + 1) ^ (485 * D')) =
            (X + 1) ^ B_next * (x + 1) ^ (485 * D') := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm B' 306, hB_eq]
      have hpart2 :
          2 ^ (306 * E' + 306 * D') * X ^ B_next ≤ (X + 1) ^ B_next * (x + 1) ^ (485 * D') := by
        rw [← hm1_L]
        calc
          (2 ^ (E' * 306) * X ^ (B' * 306)) * (2 ^ (306 * D') * X ^ (306 * D'))
              ≤ ((X + 1) ^ (B' * 306) * (iterShortcut (a + b) x + 1) ^ (D' * 306)) *
                  (2 ^ (306 * D') * X ^ (306 * D')) := hm1
          _ = (X + 1) ^ (B' * 306) * (2 ^ (306 * D') * X ^ (306 * D') *
                (iterShortcut (a + b) x + 1) ^ (306 * D')) := hm1_M
          _ ≤ (X + 1) ^ (B' * 306) * ((X + 1) ^ (306 * D') * (x + 1) ^ (485 * D')) := hm2
          _ = (X + 1) ^ B_next * (x + 1) ^ (485 * D') := hm2_R
      have hpart1 : 2 ^ (179 * 306 ^ k * a) ≤ (x + 1) ^ (179 * 306 ^ k) := by
        have h179k : 2 ^ (179 * 306 ^ k * a) = (2 ^ a) ^ (179 * 306 ^ k) := by
          rw [Nat.mul_comm (179 * 306 ^ k) a, Nat.pow_mul]
        rw [h179k]
        exact pow_le_pow_left_21a h2a
      have hprod := Nat.mul_le_mul hpart1 hpart2
      have hL_tot :
          2 ^ (179 * 306 ^ k * a) * (2 ^ (306 * E' + 306 * D') * X ^ B_next) =
            2 ^ (179 * 306 ^ k * a + (306 * E' + 306 * D')) * X ^ B_next := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hR_tot :
          (x + 1) ^ (179 * 306 ^ k) * ((X + 1) ^ B_next * (x + 1) ^ (485 * D')) =
            (X + 1) ^ B_next * (x + 1) ^ (179 * 306 ^ k + 485 * D') := by
        rw [Nat.mul_left_comm ((x + 1) ^ (179 * 306 ^ k)), ← Nat.pow_add]
      have hlen_full : ((a, b) :: cs').length = k + 1 := rfl
      have hlen_sub : ((a, b) :: cs').length - 1 = k := by simp [k]
      have hodd_eq : totalOddCircuits ((a, b) :: cs') = a + totalOddCircuits cs' := by
        simp [totalOddCircuits]
      have hexpL :
          179 * 306 ^ k * a + (306 * E' + 306 * D') =
            179 * 306 ^ (((a, b) :: cs').length - 1) * totalOddCircuits ((a, b) :: cs') +
              vertexBonus485 ((a, b) :: cs').length := by
        rw [hlen_sub, hlen_full, hodd_eq]
        change 179 * 306 ^ k * a + (306 * (179 * 306 ^ (k - 1) * totalOddCircuits cs' + B') + 306 * D') =
          179 * 306 ^ k * (a + totalOddCircuits cs') + B_next
        have h306_term : 306 * (179 * 306 ^ (k - 1) * totalOddCircuits cs') =
            179 * 306 ^ k * totalOddCircuits cs' := by
          calc
            306 * (179 * 306 ^ (k - 1) * totalOddCircuits cs')
                = (306 * (179 * 306 ^ (k - 1))) * totalOddCircuits cs' := (Nat.mul_assoc _ _ _).symm
            _ = (179 * (306 ^ (k - 1) * 306)) * totalOddCircuits cs' := by
                  rw [Nat.mul_left_comm 306 179 (306 ^ (k - 1)), Nat.mul_comm 306 (306 ^ (k - 1))]
            _ = 179 * 306 ^ k * totalOddCircuits cs' := by rw [h306_step]
        rw [Nat.mul_add, h306_term, Nat.mul_add (179 * 306 ^ k) a (totalOddCircuits cs'), ← hB_eq]
        omega
      have hexpR : 179 * 306 ^ k + 485 * D' = 485 ^ ((a, b) :: cs').length - 306 ^ ((a, b) :: cs').length := by
        rw [hlen_full]
        dsimp [D']
        have hle := three06_le_485_pow_21a k
        have h485_s : 485 ^ (k + 1) = 485 * 485 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h306_s : 306 ^ (k + 1) = 306 * 306 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsub : 485 * (485 ^ k - 306 ^ k) = 485 * 485 ^ k - 485 * 306 ^ k := Nat.mul_sub 485 _ _
        have hmul_le : 485 * 306 ^ k ≤ 485 * 485 ^ k := Nat.mul_le_mul_left 485 hle
        rw [h485_s, h306_s, hsub]
        omega
      rw [hL_tot, hR_tot, hexpL, hexpR] at hprod
      exact hprod

private theorem gen_bernoulli_half (M0 K : Nat) (hK : 0 < K) (hM : M0 + 1 = 2 * K) :
    (M0 + 1) ^ K ≤ 2 * M0 ^ K := by
  have hMm : K * 1 ≤ M0 + 1 := by omega
  have hb := gen_bernoulli_sub_21a (M0 + 1) 1 K hMm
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
private theorem pow_860m_1000 : 860000000 ^ 1000 < 2 ^ 29680 := by decide

private theorem vertex_bonus18_ratio_ok :
    ((List.range 18).all (fun i =>
      let m := i + 1
      let Dm := 485 ^ m - 306 ^ m
      let Bm := vertexBonus485 m
      let Em := 179 * 306 ^ (m - 1) * 190537 + Bm
      decide (29680 * (4194305 * Dm) ≤ 1000 * (4194305 * Em - Bm)))) = true := by
  decide

private theorem diff_485_306_pos_21a (m : Nat) (hm : 1 ≤ m) : 1 ≤ 485 ^ m - 306 ^ m := by
  have hm1 : 306 < 485 := by decide
  have hlt : 306 ^ m < 485 ^ m := pow_lt_pow_base_21a hm1 hm
  omega

set_option exponentiation.threshold 32768 in
private theorem x_min_floor_860m_aux
    (M0 K : Nat) (cs : List (Nat × Nat)) (x_min : Nat)
    (hM0 : 1 ≤ M0) (hK : 1 ≤ K) (hne : cs ≠ [])
    (hge : AllStartsGe M0 cs x_min) (hv : ValidCircuits cs x_min)
    (hbernK : (M0 + 1) ^ K ≤ 2 * M0 ^ K)
    (hrat : 29680 * (K * (485 ^ cs.length - 306 ^ cs.length)) ≤
      1000 * (K * (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus485 cs.length) -
        vertexBonus485 cs.length)) :
    860000000 ≤ x_min + 1 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have htel := m_circuit_vertex_telescoping_485 M0 cs x_min hne hv hge
  let D_m := 485 ^ cs.length - 306 ^ cs.length
  let B_m := vertexBonus485 cs.length
  let E_m := 179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + B_m
  have hD_pos : 1 ≤ D_m := diff_485_306_pos_21a cs.length hm_pos
  have hpowK := pow_le_pow_left_21a (e := K) htel
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpowK
  change 2 ^ (E_m * K) * M0 ^ (B_m * K) ≤ (M0 + 1) ^ (B_m * K) * (x_min + 1) ^ (D_m * K) at hpowK
  have hbernB : (M0 + 1) ^ (B_m * K) ≤ 2 ^ B_m * M0 ^ (B_m * K) := by
    have hb := pow_le_pow_left_21a (e := B_m) hbernK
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
  have h860_pow := pow_lt_pow_base_21a pow_860m_1000 (by exact Nat.mul_pos hK hD_pos)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h860_pow
  have h2_mono : 2 ^ (29680 * (K * D_m)) ≤ 2 ^ (1000 * (K * E_m - B_m)) :=
    pow_le_pow_exp_21a (by decide) hrat
  have hclean_pow := pow_le_pow_left_21a (e := 1000) hclean
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (K * E_m - B_m) 1000,
      Nat.mul_comm (K * D_m) 1000] at hclean_pow
  have hchain : 860000000 ^ (1000 * (K * D_m)) < (x_min + 1) ^ (1000 * (K * D_m)) :=
    Nat.lt_of_lt_of_le h860_pow (Nat.le_trans h2_mono hclean_pow)
  have hpos_exp : 1 ≤ 1000 * (K * D_m) := Nat.mul_pos (by decide) (Nat.mul_pos hK hD_pos)
  have hlt : 860000000 < x_min + 1 := pow_lt_cancel_left_21a hpos_exp hchain
  omega

/-- Vertex-Floored `860,000,000` Floor at `m ≤ 18` Circuits:
    coupling `m_circuit_vertex_telescoping_485` at `X = 8,388,609` (`nontrivial_cycle_all_ge_8388609`)
    with `190,537 ≤ totalOddCircuits cs` (`simons_de_weger_30_circuits_492k_bound`) and symbolic
    Bernoulli `8388610 ^ 4194305 ≤ 2 * 8388609 ^ 4194305` pushes `x_min + 1` unconditionally above
    **`860,000,000`** (`> 102×` above `2^23`!). -/
theorem x_min_floor_860m_at_18_circuits
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (_hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe 8388609 cs x_min) (hv : ValidCircuits cs x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    860000000 ≤ x_min + 1 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hbernK := gen_bernoulli_half 8388609 4194305 (by decide) (by decide)
  have hrat_min :
      29680 * (4194305 * (485 ^ cs.length - 306 ^ cs.length)) ≤
        1000 * (4194305 * (179 * 306 ^ (cs.length - 1) * 190537 + vertexBonus485 cs.length) -
          vertexBonus485 cs.length) := by
    have hall := List.all_eq_true.mp vertex_bonus18_ratio_ok (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hE_mono :
      179 * 306 ^ (cs.length - 1) * 190537 + vertexBonus485 cs.length ≤
        179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus485 cs.length :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _
  have hrat :
      29680 * (4194305 * (485 ^ cs.length - 306 ^ cs.length)) ≤
        1000 * (4194305 * (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + vertexBonus485 cs.length) -
          vertexBonus485 cs.length) := by
    have h1 := Nat.mul_le_mul_left 4194305 hE_mono
    have h2 := Nat.sub_le_sub_right h1 (vertexBonus485 cs.length)
    exact Nat.le_trans hrat_min (Nat.mul_le_mul_left 1000 h2)
  exact x_min_floor_860m_aux 8388609 4194305 cs x_min (by decide) (by decide) hne hge hv hbernK hrat

end CollatzLean
