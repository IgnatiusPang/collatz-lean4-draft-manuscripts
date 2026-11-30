import CollatzLean.CircuitTelescoping

namespace CollatzLean

/-!
# Phase 20B: Affine-Sharpened `(485 / 306)` Circuit Telescoping & `525M` Floor (`m ≤ 18`)

Refines Phase 15B's `(27 / 17 ≈ 1.588235)` telescoping law (`CircuitTelescoping.lean`) using the
sharper upper CF semiconvergent `(306, 485)` (`3^306 < 2^485`, `485 / 306 ≈ 1.584967` vs `log₂ 3 ≈ 1.5849625`),
while **preserving the `+2^179` affine shift bonus** (`telescopingBonus485`) across all `m` circuits:

1. **`one_circuit_sharp_485_306`:**
   Along every valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`), proves:
   `2 ^ a ≤ x + 1` and `2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (x + 1) ^ 485`.
2. **`m_circuit_affine_telescoping_485`:**
   Telescopes `(485 / 306)` with the preserved affine bonus `telescopingBonus485 m` to prove:
   **`2 ^ (179 * 306 ^ (m - 1) * A + telescopingBonus485 m) ≤ (x + 1) ^ (485 ^ m - 306 ^ m)`**.
3. **`x_min_pow2_floor_18` & `x_min_floor_525m_at_18_circuits`:**
   Establishes `2 ^ A ≤ (x_min + 1) ^ 6810` for all `1 ≤ m ≤ 18` circuits, and shows that
   coupling `m_circuit_affine_telescoping_485` with `190,537 ≤ A` (`Convergent8M.lean`) forces
   **`525,000,000 ≤ x_min + 1`** (over `62×` higher than the Phase 19 sieve bound `8,388,609`,
   unlocking stage-`13` unimodular CF bootstrapping for `m ≤ 18` circuits!).
-/

private theorem pow_le_pow_left_20b {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_20b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_20b {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem pow_le_cancel_left_20b {a b e : Nat} (_he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_20b hlt _he
    omega
  · exact hle

private theorem pow_lt_cancel_left_20b {a b e : Nat} (_he : 1 ≤ e) (h : a ^ e < b ^ e) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hle
  · exact hlt
  · have hle_pow := pow_le_pow_left_20b (e := e) hle
    omega

set_option exponentiation.threshold 1024 in
private theorem three_306_lt_two_485 : 3 ^ 306 ≤ 2 ^ 485 := by decide

set_option exponentiation.threshold 1024 in
/-- Sharp Affine `(485 / 306)` Single-Circuit Exit Law:
    for every valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`),
    `2 ^ a ≤ x + 1` and `2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (x + 1) ^ 485`. -/
theorem one_circuit_sharp_485_306 (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ a ≤ x + 1 ∧
    2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (x + 1) ^ 485 := by
  obtain ⟨h2a, hlin, _⟩ := one_circuit_linear_three_halves a b x ha hb hodd heven
  have hpow306 : (2 ^ (a - 1) * (iterShortcut (a + b) x + 1)) ^ 306 ≤ (3 ^ (a - 1) * (x + 1)) ^ 306 :=
    pow_le_pow_left_20b hlin
  rw [Nat.mul_pow, Nat.mul_pow] at hpow306
  have h3_to_2 : (3 ^ (a - 1)) ^ 306 ≤ (2 ^ (a - 1)) ^ 306 * 2 ^ (179 * (a - 1)) := by
    calc
      (3 ^ (a - 1)) ^ 306
          = (3 ^ 306) ^ (a - 1) := by rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 306, Nat.pow_mul]
      _ ≤ (2 ^ 485) ^ (a - 1) := pow_le_pow_left_20b three_306_lt_two_485
      _ = 2 ^ (306 * (a - 1) + 179 * (a - 1)) := by
            rw [← Nat.pow_mul]
            congr 1
            omega
      _ = 2 ^ (306 * (a - 1)) * 2 ^ (179 * (a - 1)) := Nat.pow_add 2 _ _
      _ = (2 ^ (a - 1)) ^ 306 * 2 ^ (179 * (a - 1)) := by rw [← Nat.pow_mul, Nat.mul_comm (a - 1) 306]
  have hmul_c :
      (2 ^ (a - 1)) ^ 306 * (iterShortcut (a + b) x + 1) ^ 306 ≤
        (2 ^ (a - 1)) ^ 306 * (2 ^ (179 * (a - 1)) * (x + 1) ^ 306) := by
    have hm := Nat.mul_le_mul_right ((x + 1) ^ 306) h3_to_2
    calc
      (2 ^ (a - 1)) ^ 306 * (iterShortcut (a + b) x + 1) ^ 306
          ≤ (3 ^ (a - 1)) ^ 306 * (x + 1) ^ 306 := hpow306
      _ ≤ ((2 ^ (a - 1)) ^ 306 * 2 ^ (179 * (a - 1))) * (x + 1) ^ 306 := hm
      _ = (2 ^ (a - 1)) ^ 306 * (2 ^ (179 * (a - 1)) * (x + 1) ^ 306) := Nat.mul_assoc _ _ _
  have hpos_2306 : 0 < (2 ^ (a - 1)) ^ 306 := one_le_pow_pos _ 306 (one_le_pow_pos 2 _ (by omega))
  have h306_a : (iterShortcut (a + b) x + 1) ^ 306 ≤ 2 ^ (179 * (a - 1)) * (x + 1) ^ 306 :=
    Nat.le_of_mul_le_mul_left hmul_c hpos_2306
  have ha1 : 179 + 179 * (a - 1) = 179 * a := by omega
  have h2_179 : 2 ^ 179 * 2 ^ (179 * (a - 1)) ≤ (x + 1) ^ 179 := by
    calc
      2 ^ 179 * 2 ^ (179 * (a - 1)) = 2 ^ (179 + 179 * (a - 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (179 * a) := by rw [ha1]
      _ = (2 ^ a) ^ 179 := by rw [Nat.mul_comm 179 a, Nat.pow_mul]
      _ ≤ (x + 1) ^ 179 := pow_le_pow_left_20b h2a
  have hstep1 := Nat.mul_le_mul_left (2 ^ 179) h306_a
  have hstep2 := Nat.mul_le_mul_right ((x + 1) ^ 306) h2_179
  have hfin : 2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306 ≤ (x + 1) ^ 485 := by
    have h485 : (x + 1) ^ 179 * (x + 1) ^ 306 = (x + 1) ^ 485 := (Nat.pow_add (x + 1) 179 306).symm
    calc
      2 ^ 179 * (iterShortcut (a + b) x + 1) ^ 306
          ≤ 2 ^ 179 * (2 ^ (179 * (a - 1)) * (x + 1) ^ 306) := hstep1
      _ = (2 ^ 179 * 2 ^ (179 * (a - 1))) * (x + 1) ^ 306 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (x + 1) ^ 179 * (x + 1) ^ 306 := hstep2
      _ = (x + 1) ^ 485 := h485
  exact ⟨h2a, hfin⟩

/-- Affine shift bonus accumulated across `m` stages of `(485 / 306)` telescoping. -/
def telescopingBonus485 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => 306 * telescopingBonus485 (k + 1) + 179 * (485 ^ (k + 1) - 306 ^ (k + 1))

private theorem three06_le_485_pow (k : Nat) : 306 ^ k ≤ 485 ^ k :=
  pow_le_pow_left_20b (by decide)

set_option exponentiation.threshold 1024 in
/-- Affine-Sharpened `m`-Circuit `(485 / 306)` Telescoping Theorem:
    for ANY nonempty valid circuit chain `(cs, x)` of length `m`,
    `2 ^ (179 * 306 ^ (m - 1) * totalOddCircuits cs + telescopingBonus485 m) ≤ (x + 1) ^ (485 ^ m - 306 ^ m)`. -/
theorem m_circuit_affine_telescoping_485 (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + telescopingBonus485 cs.length) ≤
      (x + 1) ^ (485 ^ cs.length - 306 ^ cs.length) := by
  induction cs generalizing x with
  | nil => contradiction
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨h2a, h485⟩ := one_circuit_sharp_485_306 a b x ha hb hodd heven
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
        totalOddCircuits, Nat.add_zero, Nat.pow_one, telescopingBonus485]
      have h179 : 2 ^ (179 * a) = (2 ^ a) ^ 179 := by
        rw [Nat.mul_comm 179 a, Nat.pow_mul]
      have hdiff : (485 : Nat) - 306 = 179 := rfl
      rw [h179, hdiff]
      exact pow_le_pow_left_20b h2a
    | cons p rest2 =>
      let cs' := p :: rest2
      let k := cs'.length
      have hne' : cs' ≠ [] := by simp [cs']
      have ih' := ih (iterShortcut (a + b) x) hne' hrest
      have hk_pos : 1 ≤ k := by simp [k, cs']
      have hk_split : k = (k - 1) + 1 := by omega
      have h306_step : 306 ^ (k - 1) * 306 = 306 ^ k := by
        calc
          306 ^ (k - 1) * 306 = 306 ^ ((k - 1) + 1) := (Nat.pow_succ 306 _).symm
          _ = 306 ^ k := by rw [← hk_split]
      have hih_pow := pow_le_pow_left_20b (e := 306) ih'
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hih_pow
      let D' := 485 ^ k - 306 ^ k
      let E' := 179 * 306 ^ (k - 1) * totalOddCircuits cs' + telescopingBonus485 k
      change 2 ^ (E' * 306) ≤ (iterShortcut (a + b) x + 1) ^ (D' * 306) at hih_pow
      have hmul_179 := Nat.mul_le_mul_left (2 ^ (179 * D')) hih_pow
      have hL2 : 2 ^ (179 * D') * 2 ^ (E' * 306) = 2 ^ (306 * E' + 179 * D') := by
        rw [← Nat.pow_add, Nat.add_comm (179 * D') (E' * 306), Nat.mul_comm E' 306]
      have hR2 :
          2 ^ (179 * D') * (iterShortcut (a + b) x + 1) ^ (D' * 306) ≤
            (x + 1) ^ (485 * D') := by
        have h2pow : 2 ^ (179 * D') = (2 ^ 179) ^ D' := by rw [Nat.pow_mul]
        have hxpow : (iterShortcut (a + b) x + 1) ^ (D' * 306) =
            ((iterShortcut (a + b) x + 1) ^ 306) ^ D' := by
          rw [Nat.mul_comm D' 306, Nat.pow_mul]
        have hbase := pow_le_pow_left_20b (e := D') h485
        rw [Nat.mul_pow, ← h2pow, ← hxpow, ← Nat.pow_mul] at hbase
        exact hbase
      have hpart2 : 2 ^ (306 * E' + 179 * D') ≤ (x + 1) ^ (485 * D') := by
        rw [← hL2]
        exact Nat.le_trans hmul_179 hR2
      have hpart1 : 2 ^ (179 * 306 ^ k * a) ≤ (x + 1) ^ (179 * 306 ^ k) := by
        have h179k : 2 ^ (179 * 306 ^ k * a) = (2 ^ a) ^ (179 * 306 ^ k) := by
          rw [Nat.mul_comm (179 * 306 ^ k) a, Nat.pow_mul]
        rw [h179k]
        exact pow_le_pow_left_20b h2a
      have hprod := Nat.mul_le_mul hpart1 hpart2
      rw [← Nat.pow_add, ← Nat.pow_add] at hprod
      have hlen_full : ((a, b) :: cs').length = k + 1 := rfl
      have hlen_sub : ((a, b) :: cs').length - 1 = k := by simp [k]
      have hodd_eq : totalOddCircuits ((a, b) :: cs') = a + totalOddCircuits cs' := by
        simp [totalOddCircuits]
      have hbon_eq : telescopingBonus485 (k + 1) =
          306 * telescopingBonus485 k + 179 * D' := by
        rw [hk_split]
        rfl
      have hexpL :
          179 * 306 ^ k * a + (306 * E' + 179 * D') =
            179 * 306 ^ (((a, b) :: cs').length - 1) * totalOddCircuits ((a, b) :: cs') +
              telescopingBonus485 ((a, b) :: cs').length := by
        rw [hlen_sub, hlen_full, hodd_eq, hbon_eq]
        dsimp [E']
        have h306_term : 306 * (179 * 306 ^ (k - 1) * totalOddCircuits cs') =
            179 * 306 ^ k * totalOddCircuits cs' := by
          calc
            306 * (179 * 306 ^ (k - 1) * totalOddCircuits cs')
                = (306 * (179 * 306 ^ (k - 1))) * totalOddCircuits cs' := (Nat.mul_assoc _ _ _).symm
            _ = (179 * (306 ^ (k - 1) * 306)) * totalOddCircuits cs' := by
                  rw [Nat.mul_left_comm 306 179 (306 ^ (k - 1)), Nat.mul_comm 306 (306 ^ (k - 1))]
            _ = 179 * 306 ^ k * totalOddCircuits cs' := by rw [h306_step]
        rw [Nat.mul_add, h306_term, Nat.mul_add (179 * 306 ^ k) a (totalOddCircuits cs')]
        omega
      have hexpR : 179 * 306 ^ k + 485 * D' = 485 ^ ((a, b) :: cs').length - 306 ^ ((a, b) :: cs').length := by
        rw [hlen_full]
        dsimp [D']
        have hle := three06_le_485_pow k
        have h485_s : 485 ^ (k + 1) = 485 * 485 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h306_s : 306 ^ (k + 1) = 306 * 306 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsub : 485 * (485 ^ k - 306 ^ k) = 485 * 485 ^ k - 485 * 306 ^ k := Nat.mul_sub 485 _ _
        have hmul_le : 485 * 306 ^ k ≤ 485 * 485 ^ k := Nat.mul_le_mul_left 485 hle
        rw [h485_s, h306_s, hsub]
        omega
      rw [hexpL, hexpR] at hprod
      exact hprod

private theorem ratio18_485_check :
    ((List.range 18).all (fun i =>
      let m := i + 1
      decide (485 ^ m - 306 ^ m ≤ 6810 * (179 * 306 ^ (m - 1))))) = true := by
  decide

set_option exponentiation.threshold 8192 in
/-- Uniform `(6810)` Vertex Floor for `1 ≤ m ≤ 18` Circuits:
    for any nonempty valid circuit cycle of length `1 ≤ m ≤ 18`,
    `2 ^ A ≤ (x_min + 1) ^ 6810` and `2 ^ (A / 6810) ≤ x_min + 1`. -/
theorem x_min_pow2_floor_18
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm1 : 1 ≤ cs.length) (hm18 : cs.length ≤ 18) (hv : ValidCircuits cs x_min) :
    2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 6810 ∧
    2 ^ (totalOddCircuits cs / 6810) ≤ x_min + 1 := by
  have htel := m_circuit_affine_telescoping_485 cs x_min hne hv
  have hbase_le : 2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs) ≤
      (x_min + 1) ^ (485 ^ cs.length - 306 ^ cs.length) :=
    Nat.le_trans (pow_le_pow_exp_20b (by decide) (Nat.le_add_right _ _)) htel
  have hratio : 485 ^ cs.length - 306 ^ cs.length ≤ 6810 * (179 * 306 ^ (cs.length - 1)) := by
    have hall := List.all_eq_true.mp ratio18_485_check (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hpow :
      (2 ^ totalOddCircuits cs) ^ (179 * 306 ^ (cs.length - 1)) ≤
        ((x_min + 1) ^ 6810) ^ (179 * 306 ^ (cs.length - 1)) := by
    calc
      (2 ^ totalOddCircuits cs) ^ (179 * 306 ^ (cs.length - 1))
          = 2 ^ (totalOddCircuits cs * (179 * 306 ^ (cs.length - 1))) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (179 * 306 ^ (cs.length - 1) * totalOddCircuits cs) := by rw [Nat.mul_comm]
      _ ≤ (x_min + 1) ^ (485 ^ cs.length - 306 ^ cs.length) := hbase_le
      _ ≤ (x_min + 1) ^ (6810 * (179 * 306 ^ (cs.length - 1))) :=
            pow_le_pow_exp_20b (Nat.succ_pos x_min) hratio
      _ = ((x_min + 1) ^ 6810) ^ (179 * 306 ^ (cs.length - 1)) := Nat.pow_mul (x_min + 1) 6810 _
  have hden_pos : 1 ≤ 179 * 306 ^ (cs.length - 1) :=
    Nat.mul_pos (by decide) (one_le_pow_pos 306 (cs.length - 1) (by decide))
  have h2_le : 2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ 6810 :=
    pow_le_cancel_left_20b hden_pos hpow
  refine ⟨h2_le, ?_⟩
  rcases Nat.lt_or_ge (x_min + 1) (2 ^ (totalOddCircuits cs / 6810)) with hlt | hge
  · exfalso
    have hpow_lt := pow_lt_pow_base_20b hlt (by decide : 1 ≤ 6810)
    have hpow_le : (2 ^ (totalOddCircuits cs / 6810)) ^ 6810 ≤ 2 ^ totalOddCircuits cs := by
      rw [← Nat.pow_mul, Nat.mul_comm (totalOddCircuits cs / 6810) 6810]
      exact pow_le_pow_exp_20b (by decide) (Nat.mul_div_le (totalOddCircuits cs) 6810)
    omega
  · exact hge

set_option exponentiation.threshold 32768 in
private theorem pow_525m_1000 : 525000000 ^ 1000 < 2 ^ 28977 := by decide

private theorem bonus18_ratio_ok :
    ((List.range 18).all (fun i =>
      let m := i + 1
      decide (28977 * (485 ^ m - 306 ^ m) ≤
        1000 * (179 * 306 ^ (m - 1) * 190537 + telescopingBonus485 m)))) = true := by
  decide

private theorem diff_485_306_pos (m : Nat) (hm : 1 ≤ m) : 1 ≤ 485 ^ m - 306 ^ m := by
  have hm1 : 306 < 485 := by decide
  have hlt : 306 ^ m < 485 ^ m := pow_lt_pow_base_20b hm1 hm
  omega

set_option exponentiation.threshold 32768 in
/-- Affine `525,000,000` Vertex Floor at `m ≤ 18` Circuits:
    coupling `m_circuit_affine_telescoping_485` with `190,537 ≤ totalOddCircuits cs`
    (`simons_de_weger_30_circuits_492k_bound`) pushes `x_min + 1` unconditionally above
    **`525,000,000`** (`> 62×` higher than `2^23 + 1`), unlocking stage-`13` unimodular
    CF bootstrapping for `m = 18` circuits. -/
theorem x_min_floor_525m_at_18_circuits
    (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hv : ValidCircuits cs x_min)
    (hA : 190537 ≤ totalOddCircuits cs) :
    525000000 ≤ x_min + 1 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have htel := m_circuit_affine_telescoping_485 cs x_min hne hv
  let D_m := 485 ^ cs.length - 306 ^ cs.length
  let E_m := 179 * 306 ^ (cs.length - 1) * totalOddCircuits cs + telescopingBonus485 cs.length
  have hD_pos : 1 ≤ D_m := diff_485_306_pos cs.length hm_pos
  have hrat_min : 28977 * D_m ≤ 1000 * (179 * 306 ^ (cs.length - 1) * 190537 + telescopingBonus485 cs.length) := by
    have hall := List.all_eq_true.mp bonus18_ratio_ok (cs.length - 1) (List.mem_range.mpr (by omega))
    have heq : cs.length - 1 + 1 = cs.length := by omega
    simp only [heq] at hall
    exact of_decide_eq_true hall
  have hA_mono : 179 * 306 ^ (cs.length - 1) * 190537 + telescopingBonus485 cs.length ≤ E_m := by
    dsimp [E_m]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _
  have hrat : 28977 * D_m ≤ 1000 * E_m :=
    Nat.le_trans hrat_min (Nat.mul_le_mul_left 1000 hA_mono)
  have h525_pow := pow_lt_pow_base_20b pow_525m_1000 hD_pos
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h525_pow
  have h2_mono : 2 ^ (28977 * D_m) ≤ 2 ^ (1000 * E_m) := pow_le_pow_exp_20b (by decide) hrat
  have htel_pow := pow_le_pow_left_20b (e := 1000) htel
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm E_m 1000, Nat.mul_comm D_m 1000] at htel_pow
  have hchain : 525000000 ^ (1000 * D_m) < (x_min + 1) ^ (1000 * D_m) :=
    Nat.lt_of_lt_of_le h525_pow (Nat.le_trans h2_mono htel_pow)
  have hpos_exp : 1 ≤ 1000 * D_m := by omega
  have hlt : 525000000 < x_min + 1 := pow_lt_cancel_left_20b hpos_exp hchain
  omega

end CollatzLean
