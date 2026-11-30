import CollatzLean.ThreeAdicProfiniteMeasure
import CollatzLean.AdelicRationalCycle

namespace CollatzLean

/-!
# Phase 25B: Full `(ℤ₂, ℤ₂ˣ)` Ring-Unit Algebra, `ℤ₃ˣ` Group Inversion, & Explicit Adelic Lorenz Coherence

Builds explicit constructive algebraic ring/group inversions on `TwoAdicInt` (`ℤ₂`) and
`ThreeAdicUnit` (`ℤ₃ˣ`) without Mathlib:

1. **Commutative Ring `TwoAdicInt` (`ℤ₂`):**
   Adds `zero2Adic`, `one2Adic`, `neg2Adic`, and `mul2Adic` alongside existing `add2Adic` and
   `mulNat2Adic`, proving `add2Adic_zero_right`, `add2Adic_neg_right`, `mul2Adic_assoc`,
   `mul2Adic_comm`, `one2Adic_mul`, `mul2Adic_add`, and `mul2Adic_ofNat_eq_mulNat2Adic`.
2. **Euler–Hensel Unit Inversion in `ℤ₂ˣ` (`inv2Adic`):**
   Proves `odd_pow_two_pow_mod : a ^ (2 ^ k) % 2 ^ k = 1 % 2 ^ k` for all odd `a`, constructs
   explicit `inv2Adic x hodd` modulo `2 ^ k` (`x.approx k ^ (2 ^ k - 1)`), and proves
   `mul2Adic_inv_right` & `mul2Adic_inv_left`.
3. **Euler–Hensel Abelian Group Inversion in `ℤ₃ˣ` (`ThreeAdicUnit.inv`):**
   Proves Euler's theorem `a ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1` (`unit_pow_totient_mod_three_pow`),
   unit cancellation `unit_mul_mod_three_pow_cancel`, and constructs `ThreeAdicUnit.inv` with
   `ThreeAdicUnit.mul_right_inv`, `ThreeAdicUnit.mul_left_inv`, `ThreeAdicUnit.inv_inv`, and
   `ThreeAdicUnit.mul_cancel_left`.
4. **Adelic Lorenz Integrality Criterion (`lorenz_integrality_iff_adelic_coherence`):**
   Constructs the explicit `ℤ₂` and `ℤ₃ˣ` solutions `lorenz2Adic` and `lorenz3AdicUnit` to
   `(2^p - 3^o) * z = shortcutDrift p x₀` (`adelic_lorenz_explicit_solution`) and proves an
   integer `n` (`3 ∤ n`) satisfies the Lorenz integrality equation iff its canonical embeddings
   match both local adelic solutions simultaneously!
-/

private theorem mod_pow_succ_mod_25b (z k : Nat) : (z % 2 ^ (k + 1)) % 2 ^ k = z % 2 ^ k :=
  Nat.mod_mod_of_dvd z ⟨2, Nat.pow_succ 2 k⟩

private theorem pow_le_pow_exp_25b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

/-- Additive zero `0 ∈ ℤ₂`. -/
def zero2Adic : TwoAdicInt :=
  TwoAdicInt.ofNat 0

/-- Multiplicative identity `1 ∈ ℤ₂`. -/
def one2Adic : TwoAdicInt :=
  TwoAdicInt.ofNat 1

/-- Additive inverse `-x ∈ ℤ₂` (`x ↦ 2^k - x_k (mod 2^k)`). -/
def neg2Adic (x : TwoAdicInt) : TwoAdicInt where
  approx k := (2 ^ k - x.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hb1 := x.bounded (k + 1)
    have hbk := x.bounded k
    have hcoh := x.coherent k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [mod_pow_succ_mod_25b]
    obtain ⟨q, hq_lt2, hdm⟩ :
        ∃ q, q < 2 ∧ x.approx (k + 1) = 2 ^ k * q + x.approx k := by
      refine ⟨x.approx (k + 1) / 2 ^ k, ?_, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm (2 ^ k) 2, ← hpow]
        exact hb1
      · have hm := Nat.div_add_mod (x.approx (k + 1)) (2 ^ k)
        rw [hcoh] at hm
        exact hm.symm
    have hsub : 2 ^ (k + 1) - x.approx (k + 1) =
        2 ^ k * (1 - q) + (2 ^ k - x.approx k) := by
      rw [hpow, hdm]
      rcases (show q = 0 ∨ q = 1 by omega) with hq | hq <;> rw [hq] <;> omega
    rw [hsub, Nat.mul_add_mod]

/-- Ring multiplication `x * y ∈ ℤ₂`. -/
def mul2Adic (x y : TwoAdicInt) : TwoAdicInt where
  approx k := (x.approx k * y.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 2 ^ k
          = (x.approx (k + 1) % 2 ^ k * (y.approx (k + 1) % 2 ^ k)) % 2 ^ k := Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 2 ^ k := by rw [x.coherent k, y.coherent k]

theorem add2Adic_zero_right (x : TwoAdicInt) :
    add2Adic x zero2Adic = x := by
  apply TwoAdicInt.ext
  intro k
  simp only [add2Adic, zero2Adic, TwoAdicInt.ofNat, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt (x.bounded k)

theorem add2Adic_neg_right (x : TwoAdicInt) :
    add2Adic x (neg2Adic x) = zero2Adic := by
  apply TwoAdicInt.ext
  intro k
  simp only [add2Adic, neg2Adic, zero2Adic, TwoAdicInt.ofNat, Nat.zero_mod]
  have hbk := x.bounded k
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x.approx k + (2 ^ k - x.approx k) = 2 ^ k := by omega
  rw [hsum, Nat.mod_self]

theorem mul2Adic_assoc (x y z : TwoAdicInt) :
    mul2Adic (mul2Adic x y) z = mul2Adic x (mul2Adic y z) := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic]
  calc
    ((x.approx k * y.approx k) % 2 ^ k * z.approx k) % 2 ^ k
        = ((x.approx k * y.approx k) % 2 ^ k % 2 ^ k * (z.approx k % 2 ^ k)) % 2 ^ k :=
            Nat.mul_mod _ _ _
    _ = ((x.approx k * y.approx k) % 2 ^ k * (z.approx k % 2 ^ k)) % 2 ^ k := by rw [Nat.mod_mod]
    _ = ((x.approx k * y.approx k) * z.approx k) % 2 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * (y.approx k * z.approx k)) % 2 ^ k := by rw [Nat.mul_assoc]
    _ = (x.approx k % 2 ^ k * ((y.approx k * z.approx k) % 2 ^ k % 2 ^ k)) % 2 ^ k := by
          rw [Nat.mod_mod]; exact Nat.mul_mod _ _ _
    _ = (x.approx k * ((y.approx k * z.approx k) % 2 ^ k)) % 2 ^ k := (Nat.mul_mod _ _ _).symm

theorem mul2Adic_comm (x y : TwoAdicInt) :
    mul2Adic x y = mul2Adic y x := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic, Nat.mul_comm]

theorem one2Adic_mul (x : TwoAdicInt) :
    mul2Adic one2Adic x = x := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic, one2Adic, TwoAdicInt.ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (x.bounded k)]

theorem mul2Adic_add (x y z : TwoAdicInt) :
    mul2Adic x (add2Adic y z) = add2Adic (mul2Adic x y) (mul2Adic x z) := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic, add2Adic]
  calc
    (x.approx k * ((y.approx k + z.approx k) % 2 ^ k)) % 2 ^ k
        = (x.approx k % 2 ^ k * ((y.approx k + z.approx k) % 2 ^ k % 2 ^ k)) % 2 ^ k :=
            Nat.mul_mod _ _ _
    _ = (x.approx k % 2 ^ k * ((y.approx k + z.approx k) % 2 ^ k)) % 2 ^ k := by rw [Nat.mod_mod]
    _ = (x.approx k * (y.approx k + z.approx k)) % 2 ^ k := (Nat.mul_mod _ _ _).symm
    _ = (x.approx k * y.approx k + x.approx k * z.approx k) % 2 ^ k := by rw [Nat.mul_add]
    _ = ((x.approx k * y.approx k) % 2 ^ k + (x.approx k * z.approx k) % 2 ^ k) % 2 ^ k :=
          Nat.add_mod _ _ _

theorem ofNat_mul2Adic (a b : Nat) :
    TwoAdicInt.ofNat (a * b) = mul2Adic (TwoAdicInt.ofNat a) (TwoAdicInt.ofNat b) := by
  apply TwoAdicInt.ext
  intro k
  simp only [TwoAdicInt.ofNat, mul2Adic]
  exact Nat.mul_mod a b (2 ^ k)

theorem mul2Adic_ofNat_eq_mulNat2Adic (a : Nat) (x : TwoAdicInt) :
    mul2Adic (TwoAdicInt.ofNat a) x = mulNat2Adic a x := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic, mulNat2Adic, TwoAdicInt.ofNat]
  calc
    (a % 2 ^ k * x.approx k) % 2 ^ k
        = ((a % 2 ^ k % 2 ^ k) * (x.approx k % 2 ^ k)) % 2 ^ k := Nat.mul_mod _ _ _
    _ = (a % 2 ^ k * (x.approx k % 2 ^ k)) % 2 ^ k := by rw [Nat.mod_mod]
    _ = (a * x.approx k) % 2 ^ k := (Nat.mul_mod _ _ _).symm

private theorem pow_pred_mul_self_25b (a n : Nat) (hn : 1 ≤ n) :
    a ^ (n - 1) * a = a ^ n := by
  have hsp : n = (n - 1) + 1 := by omega
  calc
    a ^ (n - 1) * a = a ^ ((n - 1) + 1) := (Nat.pow_succ a (n - 1)).symm
    _ = a ^ n := by rw [← hsp]

private theorem self_mul_pow_pred_25b (a n : Nat) (hn : 1 ≤ n) :
    a * a ^ (n - 1) = a ^ n := by
  rw [Nat.mul_comm]
  exact pow_pred_mul_self_25b a n hn

/-- Euler–Hensel `2`-Power Congruence:
    every odd integer `a` obeys `a ^ (2 ^ k) ≡ 1 (mod 2 ^ k)` for all `k`. -/
theorem odd_pow_two_pow_mod (a k : Nat) (ha : a % 2 = 1) :
    a ^ (2 ^ k) % 2 ^ k = 1 % 2 ^ k := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (2 : Nat) ^ 1 = 2 := rfl
      rw [h1, Nat.pow_two, Nat.mul_mod, ha]
    | succ k' =>
      have hm_gt : 1 < 2 ^ (k' + 1) := by
        have hle := pow_le_pow_exp_25b (b := 2) (by decide) (by omega : 1 ≤ k' + 1)
        have h21 : (2 : Nat) ^ 1 = 2 := rfl
        omega
      rw [Nat.mod_eq_of_lt hm_gt] at ih
      let m := k' + 1
      let q := a ^ (2 ^ m) / 2 ^ m
      have hdm : a ^ (2 ^ m) = 2 ^ m * q + 1 := by
        have h := Nat.div_add_mod (a ^ (2 ^ m)) (2 ^ m)
        rw [ih] at h
        exact h.symm
      have hsq : a ^ (2 ^ (m + 1)) = (2 ^ m * q + 1) * (2 ^ m * q + 1) := by
        have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        rw [hp2, Nat.pow_add, hdm]
      have hexp : (2 ^ m * q + 1) * (2 ^ m * q + 1) =
          2 ^ (m + 1) * (2 ^ k' * (q * q) + q) + 1 := by
        have hpow_m : 2 ^ m = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        calc
          (2 ^ m * q + 1) * (2 ^ m * q + 1)
              = (2 ^ m * q) * (2 ^ m * q) + (2 ^ m * q + 2 ^ m * q) + 1 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          _ = ((2 * 2 ^ m) * (2 ^ k' * (q * q)) + (2 * 2 ^ m) * q) + 1 := by
                have h1 : (2 ^ m * q) * (2 ^ m * q) = (2 * 2 ^ m) * (2 ^ k' * (q * q)) := by
                  calc
                    (2 ^ m * q) * (2 ^ m * q) = (2 ^ m * 2 ^ m) * (q * q) := Nat.mul_mul_mul_comm _ _ _ _
                    _ = ((2 * 2 ^ k') * 2 ^ m) * (q * q) := by rw [hpow_m]
                    _ = ((2 * 2 ^ m) * 2 ^ k') * (q * q) := by rw [Nat.mul_right_comm 2 (2 ^ k') (2 ^ m)]
                    _ = (2 * 2 ^ m) * (2 ^ k' * (q * q)) := Nat.mul_assoc _ _ _
                have h2 : 2 ^ m * q + 2 ^ m * q = (2 * 2 ^ m) * q := by
                  rw [Nat.mul_assoc 2 (2 ^ m) q]; omega
                rw [h1, h2]
          _ = 2 ^ (m + 1) * (2 ^ k' * (q * q) + q) + 1 := by rw [← Nat.mul_add, ← hpow_m1]
      rw [hsq, hexp, Nat.mul_add_mod]

private theorem two_adic_unit_approx_odd_25b (x : TwoAdicInt) (hodd : x.approx 1 = 1) :
    ∀ k, 1 ≤ k → x.approx k % 2 = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [hodd]
    | succ k' =>
      have hd2 : 2 ∣ 2 ^ (k' + 1) := ⟨2 ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hmod2 : x.approx (k' + 2) % 2 = x.approx (k' + 1) % 2 := by
        rw [← x.coherent (k' + 1), Nat.mod_mod_of_dvd _ hd2]
      exact hmod2.trans (ih (by omega))

/-- Euler–Hensel Multiplicative Inverse `x⁻¹ ∈ ℤ₂ˣ` for any `2`-adic unit (`x.approx 1 = 1`). -/
def inv2Adic (x : TwoAdicInt) (hodd : x.approx 1 = 1) : TwoAdicInt where
  approx k := (x.approx k ^ (2 ^ k - 1)) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  coherent k := by
    cases k with
    | zero => simp only [Nat.pow_zero, Nat.mod_one]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hu_odd := two_adic_unit_approx_odd_25b x hodd (k' + 2) (by omega)
      have hcoh := x.coherent (k' + 1)
      have hdvd : 2 ^ (k' + 1) ∣ 2 ^ (k' + 2) := ⟨2, Nat.pow_succ 2 (k' + 1)⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have h1 := two_adic_unit_approx_odd_25b x hodd (k' + 1) hk1
      have h2kp1_pos : 1 ≤ 2 ^ (k' + 1) := one_le_pow_pos 2 _ (by decide)
      have h2kp2_pos : 1 ≤ 2 ^ (k' + 2) := one_le_pow_pos 2 _ (by decide)
      have hL1 : (x.approx (k' + 2) * (x.approx (k' + 2) ^ (2 ^ (k' + 2) - 1) % 2 ^ (k' + 1))) %
          2 ^ (k' + 1) = 1 % 2 ^ (k' + 1) := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            self_mul_pow_pred_25b (x.approx (k' + 2)) (2 ^ (k' + 2)) h2kp2_pos]
        have hfull := odd_pow_two_pow_mod (x.approx (k' + 2)) (k' + 2) hu_odd
        have hsub := congrArg (· % 2 ^ (k' + 1)) hfull
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hsub
        exact hsub
      have hR1 : (x.approx (k' + 2) * (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1) % 2 ^ (k' + 1))) %
          2 ^ (k' + 1) = 1 % 2 ^ (k' + 1) := by
        calc
          (x.approx (k' + 2) * (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1) % 2 ^ (k' + 1))) %
              2 ^ (k' + 1)
              = ((x.approx (k' + 2) % 2 ^ (k' + 1)) *
                  (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1) % 2 ^ (k' + 1) % 2 ^ (k' + 1))) %
                  2 ^ (k' + 1) := Nat.mul_mod _ _ _
          _ = ((x.approx (k' + 1) % 2 ^ (k' + 1)) *
                (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1) % 2 ^ (k' + 1))) % 2 ^ (k' + 1) := by
                rw [hcoh, Nat.mod_mod, Nat.mod_eq_of_lt (x.bounded (k' + 1))]
          _ = (x.approx (k' + 1) * (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1))) % 2 ^ (k' + 1) :=
                (Nat.mul_mod (x.approx (k' + 1)) (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1))
                  (2 ^ (k' + 1))).symm
          _ = x.approx (k' + 1) ^ (2 ^ (k' + 1)) % 2 ^ (k' + 1) := by
                rw [self_mul_pow_pred_25b (x.approx (k' + 1)) (2 ^ (k' + 1)) h2kp1_pos]
          _ = 1 % 2 ^ (k' + 1) := odd_pow_two_pow_mod (x.approx (k' + 1)) (k' + 1) h1
      have hres := odd_mul_mod_two_pow_cancel (k' + 1) (x.approx (k' + 2))
        (x.approx (k' + 2) ^ (2 ^ (k' + 2) - 1) % 2 ^ (k' + 1))
        (x.approx (k' + 1) ^ (2 ^ (k' + 1) - 1) % 2 ^ (k' + 1)) hu_odd (hL1.trans hR1.symm)
      simpa only [Nat.mod_mod] using hres

theorem mul2Adic_inv_right (x : TwoAdicInt) (hodd : x.approx 1 = 1) :
    mul2Adic x (inv2Adic x hodd) = one2Adic := by
  apply TwoAdicInt.ext
  intro k
  simp only [mul2Adic, inv2Adic, one2Adic, TwoAdicInt.ofNat]
  cases k with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ k' =>
    have hxodd := two_adic_unit_approx_odd_25b x hodd (k' + 1) (by omega)
    have h2k_pos : 1 ≤ 2 ^ (k' + 1) := one_le_pow_pos 2 _ (by decide)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        self_mul_pow_pred_25b (x.approx (k' + 1)) (2 ^ (k' + 1)) h2k_pos]
    exact odd_pow_two_pow_mod (x.approx (k' + 1)) (k' + 1) hxodd

theorem mul2Adic_inv_left (x : TwoAdicInt) (hodd : x.approx 1 = 1) :
    mul2Adic (inv2Adic x hodd) x = one2Adic := by
  rw [mul2Adic_comm]
  exact mul2Adic_inv_right x hodd

/-- Euler–Fermat–Hensel Congruence in `(ℤ/3^(k+1)ℤ)ˣ`:
    every integer `a` coprime to `3` obeys `a ^ (2 * 3 ^ k) ≡ 1 (mod 3 ^ (k + 1))`. -/
theorem unit_pow_totient_mod_three_pow (a k : Nat) (ha : a % 3 ≠ 0) :
    a ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 := by
  induction k with
  | zero =>
    have h31 : (3 : Nat) ^ 1 = 3 := rfl
    have h20 : 2 * (3 : Nat) ^ 0 = 2 := rfl
    rw [h20, h31, Nat.pow_two, Nat.mul_mod]
    have hm : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h1 | h2 <;> simp [*]
  | succ k ih =>
    let M := 3 ^ (k + 1)
    let q := a ^ (2 * 3 ^ k) / M
    have hdm : a ^ (2 * 3 ^ k) = M * q + 1 := by
      have h := Nat.div_add_mod (a ^ (2 * 3 ^ k)) M
      rw [ih] at h
      exact h.symm
    have hexp_mul : 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hcube : a ^ (2 * 3 ^ (k + 1)) = (M * q + 1) ^ 3 := by
      rw [hexp_mul, Nat.pow_mul, hdm]
    have h3_dvd_M : 3 ∣ M := ⟨3 ^ k, by dsimp [M]; rw [Nat.pow_succ, Nat.mul_comm]⟩
    obtain ⟨t, ht⟩ := h3_dvd_M
    let B := M * q
    have hB_eq_M : B * B = (3 * M) * (t * (q * q)) := by
      calc
        (M * q) * (M * q) = (M * M) * (q * q) := Nat.mul_mul_mul_comm _ _ _ _
        _ = (M * (3 * t)) * (q * q) := by rw [ht]
        _ = ((3 * M) * t) * (q * q) := by rw [Nat.mul_left_comm M 3 t, ← Nat.mul_assoc 3 M t]
        _ = (3 * M) * (t * (q * q)) := Nat.mul_assoc _ _ _
    have ht1 : B * (B * B) = (3 * M) * (M * (t * (q * q * q))) := by
      calc
        B * (B * B) = (M * q) * ((3 * M) * (t * (q * q))) := by rw [hB_eq_M]
        _ = (3 * M) * (M * q * (t * (q * q))) := Nat.mul_left_comm _ _ _
        _ = (3 * M) * (M * (t * (q * q * q))) := by
              congr 1
              calc
                M * q * (t * (q * q)) = M * (q * (t * (q * q))) := Nat.mul_assoc _ _ _
                _ = M * (t * (q * (q * q))) := by rw [Nat.mul_left_comm q t (q * q)]
                _ = M * (t * (q * q * q)) := by rw [Nat.mul_assoc q q q]
    have ht2 : 3 * (B * B) = (3 * M) * (M * (q * q)) := by
      calc
        3 * ((M * q) * (M * q)) = 3 * ((M * M) * (q * q)) := by rw [Nat.mul_mul_mul_comm]
        _ = (3 * M) * (M * (q * q)) := by rw [Nat.mul_assoc 3 M (M * (q * q)), Nat.mul_assoc M M (q * q)]
    have hpoly : (B + 1) ^ 3 = (3 * M) * (M * (t * (q * q * q)) + M * (q * q) + q) + 1 := by
      have hcu : (B + 1) ^ 3 = (B + 1) * ((B + 1) * (B + 1)) := by
        rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
      have hsq : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hcu, hsq]
      have hL : (B + 1) * (B * B + 2 * B + 1) = B * (B * B) + 3 * (B * B) + 3 * B + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h2b : B * (2 * B) = 2 * (B * B) := Nat.mul_left_comm B 2 B
        omega
      rw [hL, ht1, ht2]
      have ht3 : 3 * B = (3 * M) * q := (Nat.mul_assoc 3 M q).symm
      rw [ht3, ← Nat.mul_add, ← Nat.mul_add]
    have h3M_eq : 3 ^ (k + 2) = 3 * M := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hcube]
    change (B + 1) ^ 3 % 3 ^ (k + 2) = 1
    rw [hpoly, h3M_eq, Nat.mul_add_mod]
    have hM_ge3 : 3 ≤ M := by
      have hm1 := pow_le_pow_exp_25b (b := 3) (by decide) (by omega : 1 ≤ k + 1)
      have h31 : (3 : Nat) ^ 1 = 3 := rfl
      omega
    exact Nat.mod_eq_of_lt (by omega)

/-- Unit Cancellation Modulo `3^(k+1)`:
    for every `u` coprime to `3`, `(u * x) ≡ (u * y) (mod 3^(k+1)) → x ≡ y (mod 3^(k+1))`. -/
theorem unit_mul_mod_three_pow_cancel (k u x y : Nat) (hu : u % 3 ≠ 0)
    (h : (u * x) % 3 ^ (k + 1) = (u * y) % 3 ^ (k + 1)) :
    x % 3 ^ (k + 1) = y % 3 ^ (k + 1) := by
  let e := 2 * 3 ^ k - 1
  have htot_pos : 1 ≤ 2 * 3 ^ k := by
    have hp := one_le_pow_pos 3 k (by decide)
    omega
  have hpow1 : (u ^ e * u) % 3 ^ (k + 1) = 1 := by
    rw [pow_pred_mul_self_25b u (2 * 3 ^ k) htot_pos]
    exact unit_pow_totient_mod_three_pow u k hu
  have hred : ∀ z, ((u ^ e) * (u * z)) % 3 ^ (k + 1) = z % 3 ^ (k + 1) := by
    intro z
    calc
      (u ^ e * (u * z)) % 3 ^ (k + 1)
          = ((u ^ e * u) * z) % 3 ^ (k + 1) := by rw [Nat.mul_assoc]
      _ = ((u ^ e * u) % 3 ^ (k + 1) * (z % 3 ^ (k + 1))) % 3 ^ (k + 1) := Nat.mul_mod _ _ _
      _ = (1 * (z % 3 ^ (k + 1))) % 3 ^ (k + 1) := by rw [hpow1]
      _ = z % 3 ^ (k + 1) := by rw [Nat.one_mul, Nat.mod_mod]
  have hmul := congrArg (fun t => (u ^ e * t) % 3 ^ (k + 1)) h
  rw [Nat.mul_mod (u ^ e), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (u ^ e) ((u * y) % 3 ^ (k + 1)), Nat.mod_mod, ← Nat.mul_mod] at hmul
  rw [hred x, hred y] at hmul
  exact hmul

/-- Euler–Hensel Group Inverse `u⁻¹ ∈ ℤ₃ˣ` for `ThreeAdicUnit`. -/
def ThreeAdicUnit.inv (u : ThreeAdicUnit) : ThreeAdicUnit where
  approx k := (u.approx k ^ (2 * 3 ^ k - 1)) % 3 ^ (k + 1)
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unit k := by
    have hdvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have aux (r : Nat) (hr : u.approx k % 3 ≠ 0) : (u.approx k ^ r) % 3 ≠ 0 := by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Nat.pow_succ, Nat.mul_mod]
        have h1 : u.approx k % 3 = 1 ∨ u.approx k % 3 = 2 := by omega
        have h2 : u.approx k ^ r % 3 = 1 ∨ u.approx k ^ r % 3 = 2 := by omega
        rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> simp [*]
    exact aux (2 * 3 ^ k - 1) (u.unit k)
  coherent k := by
    have hu_succ := u.unit (k + 1)
    have hu_k := u.unit k
    have hcoh := u.coherent k
    have hdvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, Nat.pow_succ 3 (k + 1)⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have htot1 : 1 ≤ 2 * 3 ^ k := by
      have hp := one_le_pow_pos 3 k (by decide)
      omega
    have htot2 : 1 ≤ 2 * 3 ^ (k + 1) := by
      have hp := one_le_pow_pos 3 (k + 1) (by decide)
      omega
    have hL : (u.approx (k + 1) * (u.approx (k + 1) ^ (2 * 3 ^ (k + 1) - 1) % 3 ^ (k + 1))) %
        3 ^ (k + 1) = 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          self_mul_pow_pred_25b (u.approx (k + 1)) (2 * 3 ^ (k + 1)) htot2]
      have hfull := unit_pow_totient_mod_three_pow (u.approx (k + 1)) (k + 1) hu_succ
      have hsub := congrArg (· % 3 ^ (k + 1)) hfull
      rw [Nat.mod_mod_of_dvd _ hdvd] at hsub
      have hlt : 1 < 3 ^ (k + 1) := by
        have hle := pow_le_pow_exp_25b (b := 3) (by decide) (by omega : 1 ≤ k + 1)
        have h31 : (3 : Nat) ^ 1 = 3 := rfl
        omega
      rwa [Nat.mod_eq_of_lt hlt] at hsub
    have hR : (u.approx (k + 1) * (u.approx k ^ (2 * 3 ^ k - 1) % 3 ^ (k + 1))) %
        3 ^ (k + 1) = 1 := by
      calc
        (u.approx (k + 1) * (u.approx k ^ (2 * 3 ^ k - 1) % 3 ^ (k + 1))) % 3 ^ (k + 1)
            = ((u.approx (k + 1) % 3 ^ (k + 1)) *
                (u.approx k ^ (2 * 3 ^ k - 1) % 3 ^ (k + 1) % 3 ^ (k + 1))) % 3 ^ (k + 1) :=
                Nat.mul_mod _ _ _
        _ = ((u.approx k % 3 ^ (k + 1)) *
              (u.approx k ^ (2 * 3 ^ k - 1) % 3 ^ (k + 1))) % 3 ^ (k + 1) := by
              rw [hcoh, Nat.mod_mod, Nat.mod_eq_of_lt (u.bounded k)]
        _ = (u.approx k * (u.approx k ^ (2 * 3 ^ k - 1))) % 3 ^ (k + 1) :=
              (Nat.mul_mod (u.approx k) (u.approx k ^ (2 * 3 ^ k - 1)) (3 ^ (k + 1))).symm
        _ = u.approx k ^ (2 * 3 ^ k) % 3 ^ (k + 1) := by
              rw [self_mul_pow_pred_25b (u.approx k) (2 * 3 ^ k) htot1]
        _ = 1 := unit_pow_totient_mod_three_pow (u.approx k) k hu_k
    have hres := unit_mul_mod_three_pow_cancel k (u.approx (k + 1))
      (u.approx (k + 1) ^ (2 * 3 ^ (k + 1) - 1) % 3 ^ (k + 1))
      (u.approx k ^ (2 * 3 ^ k - 1) % 3 ^ (k + 1)) hu_succ (hL.trans hR.symm)
    simpa only [Nat.mod_mod] using hres

theorem ThreeAdicUnit.mul_right_inv (u : ThreeAdicUnit) :
    ThreeAdicUnit.mul u u.inv = ThreeAdicUnit.one := by
  apply ThreeAdicUnit.ext
  intro k
  simp only [ThreeAdicUnit.mul, ThreeAdicUnit.inv, ThreeAdicUnit.one, ThreeAdicUnit.ofCoprime3]
  have htot : 1 ≤ 2 * 3 ^ k := by
    have hp := one_le_pow_pos 3 k (by decide)
    omega
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      self_mul_pow_pred_25b (u.approx k) (2 * 3 ^ k) htot,
      unit_pow_totient_mod_three_pow (u.approx k) k (u.unit k)]
  have hlt : 1 < 3 ^ (k + 1) := by
    have hle := pow_le_pow_exp_25b (b := 3) (by decide) (by omega : 1 ≤ k + 1)
    have h31 : (3 : Nat) ^ 1 = 3 := rfl
    omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem ThreeAdicUnit.mul_left_inv (u : ThreeAdicUnit) :
    ThreeAdicUnit.mul u.inv u = ThreeAdicUnit.one := by
  rw [ThreeAdicUnit.mul_comm]
  exact ThreeAdicUnit.mul_right_inv u

theorem ThreeAdicUnit.mul_cancel_left (a x y : ThreeAdicUnit)
    (h : ThreeAdicUnit.mul a x = ThreeAdicUnit.mul a y) : x = y := by
  calc
    x = ThreeAdicUnit.mul ThreeAdicUnit.one x := (ThreeAdicUnit.one_mul x).symm
    _ = ThreeAdicUnit.mul (ThreeAdicUnit.mul a.inv a) x := by rw [ThreeAdicUnit.mul_left_inv]
    _ = ThreeAdicUnit.mul a.inv (ThreeAdicUnit.mul a x) := ThreeAdicUnit.mul_assoc a.inv a x
    _ = ThreeAdicUnit.mul a.inv (ThreeAdicUnit.mul a y) := by rw [h]
    _ = ThreeAdicUnit.mul (ThreeAdicUnit.mul a.inv a) y := (ThreeAdicUnit.mul_assoc a.inv a y).symm
    _ = ThreeAdicUnit.mul ThreeAdicUnit.one y := by rw [ThreeAdicUnit.mul_left_inv]
    _ = y := ThreeAdicUnit.one_mul y

theorem ThreeAdicUnit.inv_inv (u : ThreeAdicUnit) :
    u.inv.inv = u := by
  apply ThreeAdicUnit.mul_cancel_left u.inv
  rw [ThreeAdicUnit.mul_right_inv, ThreeAdicUnit.mul_left_inv]

private theorem two_pow_mod_two_of_pos_25b (p : Nat) (hp : 1 ≤ p) : 2 ^ p % 2 = 0 := by
  have hsp : p = (p - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem three_pow_mod_two_25b (o : Nat) : 3 ^ o % 2 = 1 := by
  induction o with
  | zero => decide
  | succ o ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_three_ne_zero_25b (p : Nat) : 2 ^ p % 3 ≠ 0 := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h12 : 2 ^ p % 3 = 1 ∨ 2 ^ p % 3 = 2 := by omega
    rcases h12 with h1 | h2 <;> simp [*]

private theorem three_pow_mod_three_of_pos_25b (o : Nat) (ho : 1 ≤ o) : 3 ^ o % 3 = 0 := by
  have hsp : o = (o - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem lorenz_denom_odd_25b (p x0 : Nat) (hp : 1 ≤ p)
    (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    (2 ^ p - 3 ^ shortcutOddSteps p x0) % 2 = 1 := by
  have h2 := two_pow_mod_two_of_pos_25b p hp
  have h3 := three_pow_mod_two_25b (shortcutOddSteps p x0)
  omega

private theorem lorenz_denom_coprime3_25b (p x0 : Nat) (ho : 1 ≤ shortcutOddSteps p x0)
    (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    (2 ^ p - 3 ^ shortcutOddSteps p x0) % 3 ≠ 0 := by
  have h2 := two_pow_mod_three_ne_zero_25b p
  have h3 := three_pow_mod_three_of_pos_25b (shortcutOddSteps p x0) ho
  omega

/-- Explicit `2`-Adic Solution `lorenz2Adic = D * (2^p - 3^o)⁻¹ ∈ ℤ₂`
    solving `(2^p - 3^o) * z = shortcutDrift p x0` inside `ℤ₂`. -/
def lorenz2Adic (p x0 : Nat) (hp : 1 ≤ p) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    TwoAdicInt :=
  let U := TwoAdicInt.ofNat (2 ^ p - 3 ^ shortcutOddSteps p x0)
  have hU1 : U.approx 1 = 1 := by
    simp only [U, TwoAdicInt.ofNat, Nat.pow_one]
    exact lorenz_denom_odd_25b p x0 hp hshrink
  mul2Adic (inv2Adic U hU1) (TwoAdicInt.ofNat (shortcutDrift p x0))

/-- Explicit `3`-Adic Unit Solution `lorenz3AdicUnit = D * (2^p - 3^o)⁻¹ ∈ ℤ₃ˣ`
    solving `(2^p - 3^o) * z = shortcutDrift p x0` inside `ℤ₃ˣ`. -/
def lorenz3AdicUnit (p x0 : Nat) (ho : 1 ≤ shortcutOddSteps p x0)
    (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) : ThreeAdicUnit :=
  let U := ThreeAdicUnit.ofCoprime3 (2 ^ p - 3 ^ shortcutOddSteps p x0)
    (lorenz_denom_coprime3_25b p x0 ho hshrink)
  let D := ThreeAdicUnit.ofCoprime3 (shortcutDrift p x0) (shortcutDrift_mod_three_ne_zero p x0 ho)
  ThreeAdicUnit.mul U.inv D

/-- Explicit Adelic `(ℤ₂, ℤ₃ˣ)` Lorenz Knot Solution Theorem:
    both `lorenz2Adic` and `lorenz3AdicUnit` satisfy the exact linear equation
    `(2^p - 3^o) * z = shortcutDrift p x0` in their respective local completions. -/
theorem adelic_lorenz_explicit_solution (p x0 : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p) :
    mulNat2Adic (2 ^ p - 3 ^ shortcutOddSteps p x0) (lorenz2Adic p x0 hp hshrink) =
      TwoAdicInt.ofNat (shortcutDrift p x0) ∧
    ThreeAdicUnit.mul
      (ThreeAdicUnit.ofCoprime3 (2 ^ p - 3 ^ shortcutOddSteps p x0)
        (lorenz_denom_coprime3_25b p x0 ho hshrink))
      (lorenz3AdicUnit p x0 ho hshrink) =
      ThreeAdicUnit.ofCoprime3 (shortcutDrift p x0) (shortcutDrift_mod_three_ne_zero p x0 ho) := by
  let u := 2 ^ p - 3 ^ shortcutOddSteps p x0
  let U2 := TwoAdicInt.ofNat u
  have hU1 : U2.approx 1 = 1 := by
    simp only [U2, u, TwoAdicInt.ofNat, Nat.pow_one]
    exact lorenz_denom_odd_25b p x0 hp hshrink
  have h2_eq :
      mulNat2Adic u (lorenz2Adic p x0 hp hshrink) = TwoAdicInt.ofNat (shortcutDrift p x0) := by
    change mulNat2Adic u (mul2Adic (inv2Adic U2 hU1) (TwoAdicInt.ofNat (shortcutDrift p x0))) =
      TwoAdicInt.ofNat (shortcutDrift p x0)
    rw [← mul2Adic_ofNat_eq_mulNat2Adic]
    change mul2Adic U2 (mul2Adic (inv2Adic U2 hU1) (TwoAdicInt.ofNat (shortcutDrift p x0))) =
      TwoAdicInt.ofNat (shortcutDrift p x0)
    rw [← mul2Adic_assoc, mul2Adic_inv_right, one2Adic_mul]
  let U3 := ThreeAdicUnit.ofCoprime3 u (lorenz_denom_coprime3_25b p x0 ho hshrink)
  let D3 := ThreeAdicUnit.ofCoprime3 (shortcutDrift p x0) (shortcutDrift_mod_three_ne_zero p x0 ho)
  have h3_eq : ThreeAdicUnit.mul U3 (lorenz3AdicUnit p x0 ho hshrink) = D3 := by
    change ThreeAdicUnit.mul U3 (ThreeAdicUnit.mul U3.inv D3) = D3
    rw [← ThreeAdicUnit.mul_assoc, ThreeAdicUnit.mul_right_inv, ThreeAdicUnit.one_mul]
  exact ⟨h2_eq, h3_eq⟩

/-- Adelic Integrality Equivalence Theorem (`NoNontrivialCycles ↔ Simultaneous ℤ₂/ℤ₃ˣ Coherence`):
    for every `n : ℕ` with `n % 3 ≠ 0`, the exact rational cycle equation `(2^p - 3^o) * n = D`
    holds in `ℕ` iff `TwoAdicInt.ofNat n = lorenz2Adic` in `ℤ₂`, AND iff
    `ThreeAdicUnit.ofCoprime3 n hn3 = lorenz3AdicUnit` in `ℤ₃ˣ`. -/
theorem lorenz_integrality_iff_adelic_coherence (p x0 n : Nat) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x0) (hshrink : 3 ^ shortcutOddSteps p x0 < 2 ^ p)
    (hn3 : n % 3 ≠ 0) :
    ((2 ^ p - 3 ^ shortcutOddSteps p x0) * n = shortcutDrift p x0 ↔
      TwoAdicInt.ofNat n = lorenz2Adic p x0 hp hshrink) ∧
    ((2 ^ p - 3 ^ shortcutOddSteps p x0) * n = shortcutDrift p x0 ↔
      ThreeAdicUnit.ofCoprime3 n hn3 = lorenz3AdicUnit p x0 ho hshrink) := by
  let u := 2 ^ p - 3 ^ shortcutOddSteps p x0
  let d := shortcutDrift p x0
  have hu_odd := lorenz_denom_odd_25b p x0 hp hshrink
  have hu3 := lorenz_denom_coprime3_25b p x0 ho hshrink
  have hd3 := shortcutDrift_mod_three_ne_zero p x0 ho
  obtain ⟨hsol2, hsol3⟩ := adelic_lorenz_explicit_solution p x0 hp ho hshrink
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro heq
    have hmul : mulNat2Adic u (TwoAdicInt.ofNat n) = mulNat2Adic u (lorenz2Adic p x0 hp hshrink) := by
      rw [← mul2Adic_ofNat_eq_mulNat2Adic, ← ofNat_mul2Adic, heq, hsol2]
    exact mulNat2Adic_odd_injective u (TwoAdicInt.ofNat n) (lorenz2Adic p x0 hp hshrink) hu_odd hmul
  · intro heq2
    have hmul : TwoAdicInt.ofNat (u * n) = TwoAdicInt.ofNat d := by
      rw [ofNat_mul2Adic, mul2Adic_ofNat_eq_mulNat2Adic, heq2]
      exact hsol2
    exact ofNat_injective (u * n) d hmul
  · intro heq
    have hmul_3 : (u * n) % 3 ≠ 0 := by
      rw [Nat.mul_mod]
      have hxm : u % 3 = 1 ∨ u % 3 = 2 := by omega
      have hym : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hxm with h1 | h2 <;> rcases hym with h3 | h4 <;> simp [*]
    have hmul :
        ThreeAdicUnit.mul (ThreeAdicUnit.ofCoprime3 u hu3) (ThreeAdicUnit.ofCoprime3 n hn3) =
          ThreeAdicUnit.mul (ThreeAdicUnit.ofCoprime3 u hu3) (lorenz3AdicUnit p x0 ho hshrink) := by
      rw [← ofCoprime3_mul u n hu3 hn3]
      have hleft : ThreeAdicUnit.ofCoprime3 (u * n) hmul_3 =
          ThreeAdicUnit.ofCoprime3 d hd3 := by
        congr 1
      exact hleft.trans hsol3.symm
    exact ThreeAdicUnit.mul_cancel_left (ThreeAdicUnit.ofCoprime3 u hu3) _ _ hmul
  · intro heq3
    have hmul_3 : (u * n) % 3 ≠ 0 := by
      rw [Nat.mul_mod]
      have hxm : u % 3 = 1 ∨ u % 3 = 2 := by omega
      have hym : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hxm with h1 | h2 <;> rcases hym with h3 | h4 <;> simp [*]
    have hmul : ThreeAdicUnit.ofCoprime3 (u * n) hmul_3 =
        ThreeAdicUnit.ofCoprime3 d hd3 := by
      rw [ofCoprime3_mul u n hu3 hn3, heq3]
      exact hsol3
    exact ofCoprime3_injective (u * n) d hmul_3 hd3 hmul

end CollatzLean
