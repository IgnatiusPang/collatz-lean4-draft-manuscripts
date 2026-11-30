import CollatzLean.AdelicUnitInvertibility
import CollatzLean.AdelicProductCarrySynthesis

namespace CollatzLean

/-!
# Phase 26C: Constructive Garner CRT (`6^k`), Profinite Unit Group `(ℤ₆)ˣ ≃* ℤ₂ˣ × ℤ₃ˣ`, & Lorenz Coherent Uniqueness

Constructs the profinite `6`-adic unit group `(ℤ₆)ˣ = lim← (ℤ/6^(k+1)ℤ)ˣ` cleanly without
Mathlib and establishes the canonical constructive CRT ring-unit isomorphism **`(ℤ₆)ˣ ≃* ℤ₂ˣ × ℤ₃ˣ`**:

1. **Constructive Garner CRT Modulo `6^k = 2^k * 3^k` (`crtLift6Pow`):**
   Proves `crt_mod_six_pow` (`crtLift6Pow k a2 a3 < 6^k`, `≡ a2 (mod 2^k)`, `≡ a3 (mod 3^k)`)
   and uniqueness `crt_unique_mod_six_pow` via `unit_mul_mod_three_pow_cancel`.
2. **Profinite Groups `TwoAdicUnit` (`ℤ₂ˣ`) & `SixAdicUnit` (`(ℤ₆)ˣ`):**
   Packages odd `2`-adic units `ℤ₂ˣ` and coherent `6`-adic units `(ℤ₆)ˣ` as full abelian
   groups with explicit `mul`, `one`, and Euler–Hensel `inv` (`mul_right_inv`, `mul_left_inv`).
3. **Explicit Group Isomorphism `(ℤ₆)ˣ ≃* ℤ₂ˣ × ℤ₃ˣ` & Cycle Embedding:**
   Defines mutual inverses `SixAdicUnit.toAdelicPair` / `SixAdicUnit.ofAdelicPair`, proves
   multiplicativity (`toAdelicPair_mul`, `toAdelicPair_inv`), embeds `ℕ ∩ (ℤ \ (2ℤ ∪ 3ℤ))`
   injectively via `ofCoprime6_injective`, and proves `nontrivial_cycle_unique_sixAdicUnit`.
-/

private theorem pow_le_pow_exp_26c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem three_pow_odd_26c (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_coprime3_26c (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hm : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by omega
    rcases hm with h1 | h2 <;> simp [*]

private theorem six_pow_eq_26c (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := by
  rw [show (6 : Nat) = 2 * 3 by decide, Nat.mul_pow]

/-- Explicit Garner CRT lift modulo `6^k = 2^k * 3^k` matching `a2 (mod 2^k)` and `a3 (mod 3^k)`. -/
def crtLift6Pow (k a2 a3 : Nat) : Nat :=
  let r3 := a3 % 3 ^ k
  let inv3 := (3 ^ k) ^ (2 ^ k - 1) % 2 ^ k
  let t := ((a2 % 2 ^ k + 2 ^ k - r3 % 2 ^ k) * inv3) % 2 ^ k
  r3 + 3 ^ k * t

private theorem pow_pred_mul_self_26c (a m : Nat) (hm : 1 ≤ m) :
    a ^ (m - 1) * a = a ^ m := by
  have h : m = (m - 1) + 1 := by omega
  calc
    a ^ (m - 1) * a = a ^ ((m - 1) + 1) := (Nat.pow_succ a (m - 1)).symm
    _ = a ^ m := by rw [← h]

/-- Explicit Modular CRT Correctness (`crtLift6Pow`):
    * `crtLift6Pow k a2 a3 < 6^k`
    * `crtLift6Pow k a2 a3 ≡ a2 (mod 2^k)`
    * `crtLift6Pow k a2 a3 ≡ a3 (mod 3^k)`. -/
theorem crt_mod_six_pow (k a2 a3 : Nat) :
    crtLift6Pow k a2 a3 < 6 ^ k ∧
    crtLift6Pow k a2 a3 % 2 ^ k = a2 % 2 ^ k ∧
    crtLift6Pow k a2 a3 % 3 ^ k = a3 % 3 ^ k := by
  dsimp [crtLift6Pow]
  have h2pos : 0 < 2 ^ k := one_le_pow_pos 2 k (by decide)
  have h3pos : 0 < 3 ^ k := one_le_pow_pos 3 k (by decide)
  have hr3_lt : a3 % 3 ^ k < 3 ^ k := Nat.mod_lt a3 h3pos
  have ht_lt : ((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k < 2 ^ k :=
    Nat.mod_lt _ h2pos
  have hlt6 :
      a3 % 3 ^ k + 3 ^ k * (((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k) <
        6 ^ k := by
    rw [six_pow_eq_26c, Nat.mul_comm (2 ^ k) (3 ^ k)]
    have hmul : 3 ^ k * ((((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k) + 1) ≤
        3 ^ k * 2 ^ k :=
      Nat.mul_le_mul_left (3 ^ k) ht_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hmod3 :
      (a3 % 3 ^ k + 3 ^ k * (((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k)) % 3 ^ k =
        a3 % 3 ^ k := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr3_lt]
  have hmod2 :
      (a3 % 3 ^ k + 3 ^ k * (((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k)) % 2 ^ k =
        a2 % 2 ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.pow_zero]; simp [Nat.mod_one]
    · have hinv : (3 ^ k * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k = 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm (3 ^ k),
            pow_pred_mul_self_26c (3 ^ k) (2 ^ k) h2pos]
        rw [odd_pow_two_pow_mod (3 ^ k) k (three_pow_odd_26c k)]
        have h1_lt : 1 < 2 ^ k := by
          have := pow_le_pow_exp_26c (b := 2) (by decide) hk_pos
          have h21 : (2 : Nat) ^ 1 = 2 := rfl
          omega
        exact Nat.mod_eq_of_lt h1_lt
      have hr32_lt : a3 % 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2pos
      have ha2_lt : a2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2pos
      calc
        (a3 % 3 ^ k + 3 ^ k * (((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k)) % 2 ^ k
            = (a3 % 3 ^ k % 2 ^ k + (3 ^ k * (((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k)) % 2 ^ k)) % 2 ^ k) % 2 ^ k :=
                Nat.add_mod _ _ _
        _ = (a3 % 3 ^ k % 2 ^ k + ((a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) * (3 ^ k * ((3 ^ k) ^ (2 ^ k - 1) % 2 ^ k))) % 2 ^ k) % 2 ^ k := by
              congr 2
              rw [Nat.mul_mod (3 ^ k), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm]
        _ = (a3 % 3 ^ k % 2 ^ k + (a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k) % 2 ^ k) % 2 ^ k := by
              congr 2
              rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
        _ = (a3 % 3 ^ k % 2 ^ k + (a2 % 2 ^ k + 2 ^ k - a3 % 3 ^ k % 2 ^ k)) % 2 ^ k := by
              symm
              rw [Nat.add_mod, Nat.mod_eq_of_lt hr32_lt]
        _ = (a2 % 2 ^ k + 2 ^ k) % 2 ^ k := by
              congr 1
              omega
        _ = a2 % 2 ^ k := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha2_lt]
  exact ⟨hlt6, hmod2, hmod3⟩

/-- Uniqueness of CRT Modulo `6^k`: agreement mod `2^k` and mod `3^k` forces equality mod `6^k`. -/
theorem crt_unique_mod_six_pow (k x y : Nat)
    (h2 : x % 2 ^ k = y % 2 ^ k) (h3 : x % 3 ^ k = y % 3 ^ k) :
    x % 6 ^ k = y % 6 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  · let x' := x % 6 ^ k
    let y' := y % 6 ^ k
    have hx'_lt : x' < 6 ^ k := Nat.mod_lt x (Nat.pow_pos (by decide))
    have hy'_lt : y' < 6 ^ k := Nat.mod_lt y (Nat.pow_pos (by decide))
    have h6_2 : 2 ^ k ∣ 6 ^ k := ⟨3 ^ k, six_pow_eq_26c k⟩
    have h6_3 : 3 ^ k ∣ 6 ^ k := ⟨2 ^ k, by rw [six_pow_eq_26c k, Nat.mul_comm]⟩
    have h2' : x' % 2 ^ k = y' % 2 ^ k := by
      dsimp [x', y']
      rw [Nat.mod_mod_of_dvd x h6_2, Nat.mod_mod_of_dvd y h6_2, h2]
    have h3' : x' % 3 ^ k = y' % 3 ^ k := by
      dsimp [x', y']
      rw [Nat.mod_mod_of_dvd x h6_3, Nat.mod_mod_of_dvd y h6_3, h3]
    have aux : ∀ a b, a < 6 ^ k → b < 6 ^ k → a ≤ b →
        a % 2 ^ k = b % 2 ^ k → a % 3 ^ k = b % 3 ^ k → a = b := by
      intro a b ha_lt hb_lt hab ha2 ha3
      let qa := a / 2 ^ k
      let qb := b / 2 ^ k
      let q := qb - qa
      have hdm_a : 2 ^ k * qa + a % 2 ^ k = a := Nat.div_add_mod a (2 ^ k)
      have hdm_b : 2 ^ k * qb + b % 2 ^ k = b := Nat.div_add_mod b (2 ^ k)
      have hqa_le : qa ≤ qb := Nat.div_le_div_right hab
      have hmul_le : 2 ^ k * qa ≤ 2 ^ k * qb := Nat.mul_le_mul_left (2 ^ k) hqa_le
      have hb_eq : b = a + 2 ^ k * q := by
        dsimp [q]
        rw [Nat.mul_sub]
        omega
      have hq_lt : q < 3 ^ k := by
        have hlt : 2 ^ k * q < 2 ^ k * 3 ^ k := by
          rw [← six_pow_eq_26c k]
          omega
        exact Nat.lt_of_mul_lt_mul_left hlt
      have h3mul : (2 ^ k * q) % 3 ^ k = (2 ^ k * 0) % 3 ^ k := by
        have h0 : 0 < 3 ^ k := one_le_pow_pos 3 k (by decide)
        have ha3' : a % 3 ^ k = (a % 3 ^ k + (2 ^ k * q) % 3 ^ k) % 3 ^ k := by
          rw [← Nat.add_mod, ← hb_eq]
          exact ha3
        have h1 : a % 3 ^ k < 3 ^ k := Nat.mod_lt a h0
        have h2 : (2 ^ k * q) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h0
        have hm0 : (2 ^ k * q) % 3 ^ k = 0 := by
          rcases Nat.lt_or_ge (a % 3 ^ k + (2 ^ k * q) % 3 ^ k) (3 ^ k) with hlt_s | hge_s
          · rw [Nat.mod_eq_of_lt hlt_s] at ha3'
            omega
          · have hmod_sub :
                (a % 3 ^ k + (2 ^ k * q) % 3 ^ k) % 3 ^ k =
                  a % 3 ^ k + (2 ^ k * q) % 3 ^ k - 3 ^ k := by
              rw [Nat.mod_eq_sub_mod hge_s]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod_sub] at ha3'
            omega
        simp [hm0]
      have hk_split : k = (k - 1) + 1 := by omega
      have hcan := by
        have htmp := h3mul
        rw [hk_split] at htmp
        exact unit_mul_mod_three_pow_cancel (k - 1) (2 ^ (k - 1 + 1)) q 0
          (two_pow_coprime3_26c (k - 1 + 1)) htmp
      rw [← hk_split, Nat.zero_mod, Nat.mod_eq_of_lt hq_lt] at hcan
      rw [hb_eq, hcan, Nat.mul_zero, Nat.add_zero]
    rcases Nat.le_total x' y' with hxy | hyx
    · exact aux x' y' hx'_lt hy'_lt hxy h2' h3'
    · exact (aux y' x' hy'_lt hx'_lt hyx h2'.symm h3'.symm).symm

/-- `2`-adic profinite unit group `ℤ₂ˣ = { u ∈ ℤ₂ : u ≡ 1 (mod 2) }`. -/
structure TwoAdicUnit where
  val : TwoAdicInt
  isOdd : val.approx 1 = 1

theorem TwoAdicUnit.ext {x y : TwoAdicUnit} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only [TwoAdicUnit.mk.injEq]
  exact h

def TwoAdicUnit.one : TwoAdicUnit where
  val := one2Adic
  isOdd := rfl

def TwoAdicUnit.mul (x y : TwoAdicUnit) : TwoAdicUnit where
  val := mul2Adic x.val y.val
  isOdd := by
    change (x.val.approx 1 * y.val.approx 1) % 2 ^ 1 = 1
    rw [x.isOdd, y.isOdd]

def TwoAdicUnit.inv (x : TwoAdicUnit) : TwoAdicUnit where
  val := inv2Adic x.val x.isOdd
  isOdd := by
    have hmul := congrArg (fun t : TwoAdicInt => t.approx 1) (mul2Adic_inv_right x.val x.isOdd)
    change (x.val.approx 1 * (inv2Adic x.val x.isOdd).approx 1) % 2 ^ 1 = 1 % 2 ^ 1 at hmul
    rw [x.isOdd, Nat.one_mul] at hmul
    have hb := (inv2Adic x.val x.isOdd).bounded 1
    rw [Nat.mod_eq_of_lt hb] at hmul
    exact hmul

theorem TwoAdicUnit.mul_assoc (x y z : TwoAdicUnit) :
    TwoAdicUnit.mul (TwoAdicUnit.mul x y) z = TwoAdicUnit.mul x (TwoAdicUnit.mul y z) :=
  TwoAdicUnit.ext (mul2Adic_assoc x.val y.val z.val)

theorem TwoAdicUnit.mul_comm (x y : TwoAdicUnit) :
    TwoAdicUnit.mul x y = TwoAdicUnit.mul y x :=
  TwoAdicUnit.ext (mul2Adic_comm x.val y.val)

theorem TwoAdicUnit.one_mul (x : TwoAdicUnit) :
    TwoAdicUnit.mul TwoAdicUnit.one x = x :=
  TwoAdicUnit.ext (one2Adic_mul x.val)

theorem TwoAdicUnit.mul_right_inv (x : TwoAdicUnit) :
    TwoAdicUnit.mul x (TwoAdicUnit.inv x) = TwoAdicUnit.one :=
  TwoAdicUnit.ext (mul2Adic_inv_right x.val x.isOdd)

theorem TwoAdicUnit.mul_left_inv (x : TwoAdicUnit) :
    TwoAdicUnit.mul (TwoAdicUnit.inv x) x = TwoAdicUnit.one :=
  TwoAdicUnit.ext (mul2Adic_inv_left x.val x.isOdd)

/-- Profinite `6`-adic unit group `(ℤ₆)ˣ = lim← (ℤ/6^(k+1)ℤ)ˣ`. -/
structure SixAdicUnit where
  approx : Nat → Nat
  bounded : ∀ k, approx k < 6 ^ (k + 1)
  odd : ∀ k, approx k % 2 = 1
  coprime3 : ∀ k, approx k % 3 ≠ 0
  coherent : ∀ k, approx (k + 1) % 6 ^ (k + 1) = approx k

theorem SixAdicUnit.ext {x y : SixAdicUnit} (h : ∀ k, x.approx k = y.approx k) : x = y := by
  cases x
  cases y
  simp only [SixAdicUnit.mk.injEq]
  exact funext h

/-- Canonical projection `(ℤ₆)ˣ → ℤ₂ˣ × ℤ₃ˣ`. -/
def SixAdicUnit.toAdelicPair (z : SixAdicUnit) : TwoAdicUnit × ThreeAdicUnit :=
  let u2 : TwoAdicInt :=
    { approx := fun k => match k with
        | 0 => 0
        | k' + 1 => z.approx k' % 2 ^ (k' + 1)
      bounded := fun k => match k with
        | 0 => Nat.mod_lt 0 (by decide)
        | k' + 1 => Nat.mod_lt _ (Nat.pow_pos (by decide))
      coherent := fun k => match k with
        | 0 => by simp [Nat.mod_one]
        | k' + 1 => by
            have h62 : 2 ^ (k' + 1) ∣ 6 ^ (k' + 1) := ⟨3 ^ (k' + 1), six_pow_eq_26c (k' + 1)⟩
            have hd2 : 2 ^ (k' + 1) ∣ 2 ^ (k' + 2) := ⟨2, Nat.pow_succ 2 (k' + 1)⟩
            calc
              (z.approx (k' + 1) % 2 ^ (k' + 2)) % 2 ^ (k' + 1)
                  = z.approx (k' + 1) % 2 ^ (k' + 1) := Nat.mod_mod_of_dvd _ hd2
              _ = (z.approx (k' + 1) % 6 ^ (k' + 1)) % 2 ^ (k' + 1) := (Nat.mod_mod_of_dvd _ h62).symm
              _ = z.approx k' % 2 ^ (k' + 1) := by rw [z.coherent k'] }
  have hu2_odd : u2.approx 1 = 1 := by
    change z.approx 0 % 2 ^ 1 = 1
    rw [Nat.pow_one]
    exact z.odd 0
  let u3 : ThreeAdicUnit :=
    { approx := fun k => z.approx k % 3 ^ (k + 1)
      bounded := fun k => Nat.mod_lt _ (Nat.pow_pos (by decide))
      unit := fun k => by
        have hd3 : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        rw [Nat.mod_mod_of_dvd _ hd3]
        exact z.coprime3 k
      coherent := fun k => by
        have h63 : 3 ^ (k + 1) ∣ 6 ^ (k + 1) := ⟨2 ^ (k + 1), by rw [six_pow_eq_26c, Nat.mul_comm]⟩
        have hd3 : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, Nat.pow_succ 3 (k + 1)⟩
        calc
          (z.approx (k + 1) % 3 ^ (k + 2)) % 3 ^ (k + 1)
              = z.approx (k + 1) % 3 ^ (k + 1) := Nat.mod_mod_of_dvd _ hd3
          _ = (z.approx (k + 1) % 6 ^ (k + 1)) % 3 ^ (k + 1) := (Nat.mod_mod_of_dvd _ h63).symm
          _ = z.approx k % 3 ^ (k + 1) := by rw [z.coherent k] }
  (⟨u2, hu2_odd⟩, u3)

/-- Explicit Garner CRT reconstruction `ℤ₂ˣ × ℤ₃ˣ → (ℤ₆)ˣ`. -/
def SixAdicUnit.ofAdelicPair (p : TwoAdicUnit × ThreeAdicUnit) : SixAdicUnit where
  approx k := crtLift6Pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k)
  bounded k := (crt_mod_six_pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k)).1
  odd k := by
    have h2 := (crt_mod_six_pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k)).2.1
    have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hmod := congrArg (· % 2) h2
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod
    have hcoh : ∀ m, p.1.val.approx (m + 1) % 2 = 1 := by
      intro m
      induction m with
      | zero =>
        rw [p.1.isOdd]
      | succ m ih =>
        have hm := congrArg (· % 2) (p.1.val.coherent (m + 1))
        have hd2 : 2 ∣ 2 ^ (m + 1) := ⟨2 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        rw [Nat.mod_mod_of_dvd _ hd2] at hm
        omega
    rw [hmod, hcoh k]
  coprime3 k := by
    have h3 := (crt_mod_six_pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k)).2.2
    have hdvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hmod := congrArg (· % 3) h3
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod
    rw [hmod]
    exact p.2.unit k
  coherent k := by
    have h1 := crt_mod_six_pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1))
    have hk := crt_mod_six_pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k)
    have h62 : 2 ^ (k + 1) ∣ 6 ^ (k + 1) := ⟨3 ^ (k + 1), six_pow_eq_26c (k + 1)⟩
    have h63 : 3 ^ (k + 1) ∣ 6 ^ (k + 1) := ⟨2 ^ (k + 1), by rw [six_pow_eq_26c, Nat.mul_comm]⟩
    have h2_eq :
        crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 2 ^ (k + 1) =
          crtLift6Pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k) % 2 ^ (k + 1) := by
      have hd2 : 2 ^ (k + 1) ∣ 2 ^ (k + 2) := ⟨2, Nat.pow_succ 2 (k + 1)⟩
      calc
        crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 2 ^ (k + 1)
            = (crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 2 ^ (k + 2)) % 2 ^ (k + 1) :=
                (Nat.mod_mod_of_dvd _ hd2).symm
        _ = p.1.val.approx (k + 2) % 2 ^ (k + 1) := by rw [h1.2.1, Nat.mod_mod_of_dvd _ hd2]
        _ = p.1.val.approx (k + 1) % 2 ^ (k + 1) := by
            rw [p.1.val.coherent (k + 1)]
            exact (Nat.mod_eq_of_lt (p.1.val.bounded (k + 1))).symm
        _ = crtLift6Pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k) % 2 ^ (k + 1) := hk.2.1.symm
    have h3_eq :
        crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 3 ^ (k + 1) =
          crtLift6Pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k) % 3 ^ (k + 1) := by
      have hd3 : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := ⟨3, Nat.pow_succ 3 (k + 1)⟩
      calc
        crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 3 ^ (k + 1)
            = (crtLift6Pow (k + 2) (p.1.val.approx (k + 2)) (p.2.approx (k + 1)) % 3 ^ (k + 2)) % 3 ^ (k + 1) :=
                (Nat.mod_mod_of_dvd _ hd3).symm
        _ = p.2.approx (k + 1) % 3 ^ (k + 1) := by rw [h1.2.2, Nat.mod_mod_of_dvd _ hd3]
        _ = p.2.approx k % 3 ^ (k + 1) := by
            rw [p.2.coherent k]
            exact (Nat.mod_eq_of_lt (p.2.bounded k)).symm
        _ = crtLift6Pow (k + 1) (p.1.val.approx (k + 1)) (p.2.approx k) % 3 ^ (k + 1) := hk.2.2.symm
    have huniq := crt_unique_mod_six_pow (k + 1) _ _ h2_eq h3_eq
    rw [Nat.mod_eq_of_lt hk.1] at huniq
    exact huniq

theorem SixAdicUnit.ofAdelicPair_toAdelicPair (z : SixAdicUnit) :
    SixAdicUnit.ofAdelicPair (SixAdicUnit.toAdelicPair z) = z := by
  apply SixAdicUnit.ext
  intro k
  have hc := crt_mod_six_pow (k + 1) ((SixAdicUnit.toAdelicPair z).1.val.approx (k + 1))
    ((SixAdicUnit.toAdelicPair z).2.approx k)
  have h2_eq :
      crtLift6Pow (k + 1) ((SixAdicUnit.toAdelicPair z).1.val.approx (k + 1))
          ((SixAdicUnit.toAdelicPair z).2.approx k) % 2 ^ (k + 1) =
        z.approx k % 2 ^ (k + 1) := by
    rw [hc.2.1]
    simp [SixAdicUnit.toAdelicPair]
  have h3_eq :
      crtLift6Pow (k + 1) ((SixAdicUnit.toAdelicPair z).1.val.approx (k + 1))
          ((SixAdicUnit.toAdelicPair z).2.approx k) % 3 ^ (k + 1) =
        z.approx k % 3 ^ (k + 1) := by
    rw [hc.2.2]
    simp [SixAdicUnit.toAdelicPair]
  have huniq := crt_unique_mod_six_pow (k + 1) _ _ h2_eq h3_eq
  rw [Nat.mod_eq_of_lt hc.1, Nat.mod_eq_of_lt (z.bounded k)] at huniq
  exact huniq

theorem SixAdicUnit.toAdelicPair_ofAdelicPair (p : TwoAdicUnit × ThreeAdicUnit) :
    SixAdicUnit.toAdelicPair (SixAdicUnit.ofAdelicPair p) = p := by
  rcases p with ⟨u2, u3⟩
  apply Prod.ext
  · apply TwoAdicUnit.ext
    apply TwoAdicInt.ext
    intro k
    cases k with
    | zero =>
      simp only [SixAdicUnit.toAdelicPair]
      exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (u2.val.bounded 0))).symm
    | succ k' =>
      have hc := (crt_mod_six_pow (k' + 1) (u2.val.approx (k' + 1)) (u3.approx k')).2.1
      change crtLift6Pow (k' + 1) (u2.val.approx (k' + 1)) (u3.approx k') % 2 ^ (k' + 1) =
        u2.val.approx (k' + 1)
      rw [hc, Nat.mod_eq_of_lt (u2.val.bounded (k' + 1))]
  · apply ThreeAdicUnit.ext
    intro k
    have hc := (crt_mod_six_pow (k + 1) (u2.val.approx (k + 1)) (u3.approx k)).2.2
    change crtLift6Pow (k + 1) (u2.val.approx (k + 1)) (u3.approx k) % 3 ^ (k + 1) =
      u3.approx k
    rw [hc, Nat.mod_eq_of_lt (u3.bounded k)]

def SixAdicUnit.one : SixAdicUnit :=
  SixAdicUnit.ofAdelicPair (TwoAdicUnit.one, ThreeAdicUnit.one)

def SixAdicUnit.mul (x y : SixAdicUnit) : SixAdicUnit where
  approx k := (x.approx k * y.approx k) % 6 ^ (k + 1)
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  odd k := by
    have hd2 : 2 ∣ 6 ^ (k + 1) := ⟨3 * 6 ^ k, by rw [Nat.pow_succ]; omega⟩
    rw [Nat.mod_mod_of_dvd _ hd2, Nat.mul_mod, x.odd k, y.odd k]
  coprime3 k := by
    have hd3 : 3 ∣ 6 ^ (k + 1) := ⟨2 * 6 ^ k, by rw [Nat.pow_succ]; omega⟩
    rw [Nat.mod_mod_of_dvd _ hd3, Nat.mul_mod]
    have hx := x.coprime3 k
    have hy := y.coprime3 k
    have hxm : x.approx k % 3 = 1 ∨ x.approx k % 3 = 2 := by omega
    have hym : y.approx k % 3 = 1 ∨ y.approx k % 3 = 2 := by omega
    rcases hxm with h1 | h2 <;> rcases hym with h3 | h4 <;> simp [*]
  coherent k := by
    have hd6 : 6 ^ (k + 1) ∣ 6 ^ (k + 2) := ⟨6, Nat.pow_succ 6 (k + 1)⟩
    rw [Nat.mod_mod_of_dvd _ hd6]
    calc
      (x.approx (k + 1) * y.approx (k + 1)) % 6 ^ (k + 1)
          = (x.approx (k + 1) % 6 ^ (k + 1) * (y.approx (k + 1) % 6 ^ (k + 1))) % 6 ^ (k + 1) :=
              Nat.mul_mod _ _ _
      _ = (x.approx k * y.approx k) % 6 ^ (k + 1) := by rw [x.coherent k, y.coherent k]

def SixAdicUnit.inv (x : SixAdicUnit) : SixAdicUnit :=
  let p := x.toAdelicPair
  SixAdicUnit.ofAdelicPair (TwoAdicUnit.inv p.1, ThreeAdicUnit.inv p.2)

theorem SixAdicUnit.toAdelicPair_mul (x y : SixAdicUnit) :
    SixAdicUnit.toAdelicPair (SixAdicUnit.mul x y) =
      (TwoAdicUnit.mul (SixAdicUnit.toAdelicPair x).1 (SixAdicUnit.toAdelicPair y).1,
       ThreeAdicUnit.mul (SixAdicUnit.toAdelicPair x).2 (SixAdicUnit.toAdelicPair y).2) := by
  apply Prod.ext
  · apply TwoAdicUnit.ext
    apply TwoAdicInt.ext
    intro k
    cases k with
    | zero => rfl
    | succ k' =>
      have h62 : 2 ^ (k' + 1) ∣ 6 ^ (k' + 1) := ⟨3 ^ (k' + 1), six_pow_eq_26c (k' + 1)⟩
      change ((x.approx k' * y.approx k') % 6 ^ (k' + 1)) % 2 ^ (k' + 1) =
        ((x.approx k' % 2 ^ (k' + 1)) * (y.approx k' % 2 ^ (k' + 1))) % 2 ^ (k' + 1)
      rw [Nat.mod_mod_of_dvd _ h62, Nat.mul_mod]
  · apply ThreeAdicUnit.ext
    intro k
    have h63 : 3 ^ (k + 1) ∣ 6 ^ (k + 1) := ⟨2 ^ (k + 1), by rw [six_pow_eq_26c, Nat.mul_comm]⟩
    change ((x.approx k * y.approx k) % 6 ^ (k + 1)) % 3 ^ (k + 1) =
      ((x.approx k % 3 ^ (k + 1)) * (y.approx k % 3 ^ (k + 1))) % 3 ^ (k + 1)
    rw [Nat.mod_mod_of_dvd _ h63, Nat.mul_mod]

theorem SixAdicUnit.toAdelicPair_inv (x : SixAdicUnit) :
    SixAdicUnit.toAdelicPair (SixAdicUnit.inv x) =
      (TwoAdicUnit.inv (SixAdicUnit.toAdelicPair x).1,
       ThreeAdicUnit.inv (SixAdicUnit.toAdelicPair x).2) := by
  dsimp [SixAdicUnit.inv]
  exact SixAdicUnit.toAdelicPair_ofAdelicPair _

theorem SixAdicUnit.mul_assoc (x y z : SixAdicUnit) :
    SixAdicUnit.mul (SixAdicUnit.mul x y) z = SixAdicUnit.mul x (SixAdicUnit.mul y z) := by
  apply SixAdicUnit.ext
  intro k
  change (((x.approx k * y.approx k) % 6 ^ (k + 1)) * z.approx k) % 6 ^ (k + 1) =
    (x.approx k * ((y.approx k * z.approx k) % 6 ^ (k + 1))) % 6 ^ (k + 1)
  rw [Nat.mul_mod ((x.approx k * y.approx k) % 6 ^ (k + 1)), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (x.approx k) ((y.approx k * z.approx k) % 6 ^ (k + 1)), Nat.mod_mod,
      ← Nat.mul_mod, Nat.mul_assoc]

theorem SixAdicUnit.mul_comm (x y : SixAdicUnit) :
    SixAdicUnit.mul x y = SixAdicUnit.mul y x := by
  apply SixAdicUnit.ext
  intro k
  change (x.approx k * y.approx k) % 6 ^ (k + 1) = (y.approx k * x.approx k) % 6 ^ (k + 1)
  rw [Nat.mul_comm]

theorem SixAdicUnit.one_mul (x : SixAdicUnit) :
    SixAdicUnit.mul SixAdicUnit.one x = x := by
  calc
    SixAdicUnit.mul SixAdicUnit.one x
        = SixAdicUnit.ofAdelicPair (SixAdicUnit.toAdelicPair (SixAdicUnit.mul SixAdicUnit.one x)) :=
            (SixAdicUnit.ofAdelicPair_toAdelicPair _).symm
    _ = SixAdicUnit.ofAdelicPair
          (TwoAdicUnit.mul (SixAdicUnit.toAdelicPair SixAdicUnit.one).1 (SixAdicUnit.toAdelicPair x).1,
           ThreeAdicUnit.mul (SixAdicUnit.toAdelicPair SixAdicUnit.one).2 (SixAdicUnit.toAdelicPair x).2) := by
          rw [SixAdicUnit.toAdelicPair_mul]
    _ = SixAdicUnit.ofAdelicPair
          (TwoAdicUnit.mul TwoAdicUnit.one (SixAdicUnit.toAdelicPair x).1,
           ThreeAdicUnit.mul ThreeAdicUnit.one (SixAdicUnit.toAdelicPair x).2) := by
          dsimp [SixAdicUnit.one]
          rw [SixAdicUnit.toAdelicPair_ofAdelicPair]
    _ = SixAdicUnit.ofAdelicPair (SixAdicUnit.toAdelicPair x) := by
          rw [TwoAdicUnit.one_mul, ThreeAdicUnit.one_mul]
    _ = x := SixAdicUnit.ofAdelicPair_toAdelicPair x

theorem SixAdicUnit.mul_right_inv (x : SixAdicUnit) :
    SixAdicUnit.mul x (SixAdicUnit.inv x) = SixAdicUnit.one := by
  calc
    SixAdicUnit.mul x (SixAdicUnit.inv x)
        = SixAdicUnit.ofAdelicPair (SixAdicUnit.toAdelicPair (SixAdicUnit.mul x (SixAdicUnit.inv x))) :=
            (SixAdicUnit.ofAdelicPair_toAdelicPair _).symm
    _ = SixAdicUnit.ofAdelicPair
          (TwoAdicUnit.mul (SixAdicUnit.toAdelicPair x).1 (TwoAdicUnit.inv (SixAdicUnit.toAdelicPair x).1),
           ThreeAdicUnit.mul (SixAdicUnit.toAdelicPair x).2 (ThreeAdicUnit.inv (SixAdicUnit.toAdelicPair x).2)) := by
          rw [SixAdicUnit.toAdelicPair_mul, SixAdicUnit.toAdelicPair_inv]
    _ = SixAdicUnit.ofAdelicPair (TwoAdicUnit.one, ThreeAdicUnit.one) := by
          rw [TwoAdicUnit.mul_right_inv, ThreeAdicUnit.mul_right_inv]
    _ = SixAdicUnit.one := rfl

theorem SixAdicUnit.mul_left_inv (x : SixAdicUnit) :
    SixAdicUnit.mul (SixAdicUnit.inv x) x = SixAdicUnit.one := by
  rw [SixAdicUnit.mul_comm]
  exact SixAdicUnit.mul_right_inv x

private theorem self_lt_six_pow_succ_26c (n : Nat) : n < 6 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 6 ^ (n + 1) := one_le_pow_pos 6 (n + 1) (by decide)
    omega

/-- Canonical embedding `ℕ ∩ (ℤ \ (2ℤ ∪ 3ℤ)) ↪ (ℤ₆)ˣ`. -/
def SixAdicUnit.ofCoprime6 (n : Nat) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0) : SixAdicUnit where
  approx k := n % 6 ^ (k + 1)
  bounded k := Nat.mod_lt n (Nat.pow_pos (by decide))
  odd k := by
    have hd2 : 2 ∣ 6 ^ (k + 1) := ⟨3 * 6 ^ k, by rw [Nat.pow_succ]; omega⟩
    rw [Nat.mod_mod_of_dvd n hd2, hodd]
  coprime3 k := by
    have hd3 : 3 ∣ 6 ^ (k + 1) := ⟨2 * 6 ^ k, by rw [Nat.pow_succ]; omega⟩
    rw [Nat.mod_mod_of_dvd n hd3]
    exact h3
  coherent k := by
    have hd6 : 6 ^ (k + 1) ∣ 6 ^ (k + 2) := ⟨6, Nat.pow_succ 6 (k + 1)⟩
    exact Nat.mod_mod_of_dvd n hd6

/-- Global injectivity of `SixAdicUnit.ofCoprime6` into `(ℤ₆)ˣ`. -/
theorem ofCoprime6_injective (m n : Nat) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0)
    (h : SixAdicUnit.ofCoprime6 m hm2 hm3 = SixAdicUnit.ofCoprime6 n hn2 hn3) : m = n := by
  let k := Nat.max m n
  have hk : (SixAdicUnit.ofCoprime6 m hm2 hm3).approx k =
      (SixAdicUnit.ofCoprime6 n hn2 hn3).approx k := by rw [h]
  simp only [SixAdicUnit.ofCoprime6] at hk
  have hm_lt : m < 6 ^ (k + 1) :=
    Nat.lt_of_lt_of_le (self_lt_six_pow_succ_26c m)
      (pow_le_pow_exp_26c (by decide) (Nat.add_le_add_right (Nat.le_max_left m n) 1))
  have hn_lt : n < 6 ^ (k + 1) :=
    Nat.lt_of_lt_of_le (self_lt_six_pow_succ_26c n)
      (pow_le_pow_exp_26c (by decide) (Nat.add_le_add_right (Nat.le_max_right m n) 1))
  rw [Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hn_lt] at hk
  exact hk

/-- Unique Adelic `(ℤ₆)ˣ` Cycle Coherence:
    every odd nontrivial Collatz cycle point `(n, p)` (which avoids `3ℤ` unconditionally)
    embeds injectively into `(ℤ₆)ˣ` with `(ℤ₂ˣ, ℤ₃ˣ)` projection matching
    `(lorenz2Adic p n, lorenz3AdicUnit p n)` whenever `1 ≤ shortcutOddSteps p n` and
    `3 ^ shortcutOddSteps p n < 2 ^ p`. -/
theorem nontrivial_cycle_unique_sixAdicUnit (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hodd : n % 2 = 1) (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (ho : 1 ≤ shortcutOddSteps p n) (hshrink : 3 ^ shortcutOddSteps p n < 2 ^ p)
    (heq : (2 ^ p - 3 ^ shortcutOddSteps p n) * n = shortcutDrift p n) :
    ∃ (hn3 : n % 3 ≠ 0),
      (SixAdicUnit.toAdelicPair (SixAdicUnit.ofCoprime6 n hodd hn3)).1.val =
        lorenz2Adic p n hp hshrink ∧
      (SixAdicUnit.toAdelicPair (SixAdicUnit.ofCoprime6 n hodd hn3)).2 =
        lorenz3AdicUnit p n ho hshrink := by
  have hn3 : n % 3 ≠ 0 := ((master_phase24_cycle_obstructions n p hn hp hcyc hnontriv).1 0).2.1
  have hcoh := lorenz_integrality_iff_adelic_coherence p n n hp ho hshrink hn3
  have h2 : TwoAdicInt.ofNat n = lorenz2Adic p n hp hshrink := hcoh.1.mp heq
  have h3 : ThreeAdicUnit.ofCoprime3 n hn3 = lorenz3AdicUnit p n ho hshrink := hcoh.2.mp heq
  refine ⟨hn3, ?_, ?_⟩
  · have hu2 : (SixAdicUnit.toAdelicPair (SixAdicUnit.ofCoprime6 n hodd hn3)).1.val = TwoAdicInt.ofNat n := by
      apply TwoAdicInt.ext
      intro k
      cases k with
      | zero => simp [SixAdicUnit.toAdelicPair, TwoAdicInt.ofNat, Nat.mod_one]
      | succ k' =>
        have h62 : 2 ^ (k' + 1) ∣ 6 ^ (k' + 1) := ⟨3 ^ (k' + 1), six_pow_eq_26c (k' + 1)⟩
        change (n % 6 ^ (k' + 1)) % 2 ^ (k' + 1) = n % 2 ^ (k' + 1)
        exact Nat.mod_mod_of_dvd n h62
    exact hu2.trans h2
  · have hu3 : (SixAdicUnit.toAdelicPair (SixAdicUnit.ofCoprime6 n hodd hn3)).2 =
        ThreeAdicUnit.ofCoprime3 n hn3 := by
      apply ThreeAdicUnit.ext
      intro k
      have h63 : 3 ^ (k + 1) ∣ 6 ^ (k + 1) := ⟨2 ^ (k + 1), by rw [six_pow_eq_26c, Nat.mul_comm]⟩
      change (n % 6 ^ (k + 1)) % 3 ^ (k + 1) = n % 3 ^ (k + 1)
      exact Nat.mod_mod_of_dvd n h63
    exact hu3.trans h3

end CollatzLean
