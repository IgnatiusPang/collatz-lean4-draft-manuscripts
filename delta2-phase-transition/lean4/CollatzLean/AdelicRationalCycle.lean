import CollatzLean.AdelicCycleBridge
import CollatzLean.LorenzCycle

namespace CollatzLean

/-!
# Phase 17C: `2`-Adic Odd-Unit Cancellation, Unique Periodic Points, & Lorenz Integrality

Completes the exact arithmetic link between projective periodicity in `ℤ₂`, compressed
Bohm–Sontacchi equations (`two_adic_shortcut_bohm_sontacchi`), and integral Lorenz eigenvectors
(`integer_cycle_divisibility`):

1. **`odd_mul_mod_two_pow_cancel` & `mulNat2Adic_odd_injective`:**
   Every odd natural `u % 2 = 1` is a multiplicative unit in `(ℤ/2^kℤ)` and in `ℤ₂ = TwoAdicInt`,
   so scalar multiplication `mulNat2Adic u` is injective on `TwoAdicInt`.
2. **`two_adic_periodic_linear_eq`:**
   Any `p`-periodic point `iterShortcut2Adic p x = x` obeys the exact linear equation in `ℤ₂`:
   - `mulNat2Adic (2^p - 3^o) x = TwoAdicInt.ofNat D` when `3^o ≤ 2^p`,
   - `add2Adic (mulNat2Adic (3^o - 2^p) x) (TwoAdicInt.ofNat D) = TwoAdicInt.ofNat 0` when `2^p ≤ 3^o`.
3. **`unique_two_adic_periodic_of_prefix`:**
   Two `p`-periodic points `x, y ∈ ℤ₂` (`1 ≤ p`) with matching `p`-step prefix `x.approx p = y.approx p`
   must be identical (`x = y`) across all infinite `2`-adic digits.
4. **`two_adic_periodic_ofNat_iff_lorenz_integrality`:**
   For `1 ≤ p` and `1 ≤ n`, a `p`-periodic `2`-adic point `x` lies in `ℕ` (`x = TwoAdicInt.ofNat n`)
   if and only if `3^o < 2^p` and `(2^p - 3^o) * n = D`, equating `NoNontrivialCycles` to ruling
   out integral solutions of the projective `2`-adic shift equation beyond `{1, 2}`.
-/

private theorem add_two_pow_mod_succ_ne (y k : Nat) :
    (y + 2 ^ k) % 2 ^ (k + 1) ≠ y % 2 ^ (k + 1) := by
  intro heq
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmod1 : (y + 2 ^ k) % 2 ^ (k + 1) = (y % 2 ^ (k + 1) + 2 ^ k) % 2 ^ (k + 1) := by
    have hlt : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod1] at heq
  let r := y % 2 ^ (k + 1)
  have hr : r < 2 ^ (k + 1) := Nat.mod_lt y (Nat.pow_pos (by omega))
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  change (r + 2 ^ k) % 2 ^ (k + 1) = r at heq
  rcases Nat.lt_or_ge (r + 2 ^ k) (2 ^ (k + 1)) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hlt2 : r + 2 ^ k - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
    have hmod_sub : (r + 2 ^ k) % 2 ^ (k + 1) = r + 2 ^ k - 2 ^ (k + 1) := by
      have hsp : r + 2 ^ k = 2 ^ (k + 1) + (r + 2 ^ k - 2 ^ (k + 1)) := by omega
      calc
        (r + 2 ^ k) % 2 ^ (k + 1)
            = (2 ^ (k + 1) * 1 + (r + 2 ^ k - 2 ^ (k + 1))) % 2 ^ (k + 1) := by rw [Nat.mul_one, ← hsp]
        _ = (r + 2 ^ k - 2 ^ (k + 1)) % 2 ^ (k + 1) := by rw [Nat.mul_add_mod]
        _ = r + 2 ^ k - 2 ^ (k + 1) := Nat.mod_eq_of_lt hlt2
    rw [hmod_sub] at heq
    omega

private theorem mod_pow_succ_split (x k : Nat) :
    x % 2 ^ (k + 1) = 2 ^ k * ((x % 2 ^ (k + 1)) / 2 ^ k) + x % 2 ^ k ∧
    (x % 2 ^ (k + 1)) / 2 ^ k < 2 := by
  have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
  have hmod_k : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := Nat.mod_mod_of_dvd x hdvd
  have hdm := Nat.div_add_mod (x % 2 ^ (k + 1)) (2 ^ k)
  have hlt1 : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt x (Nat.pow_pos (by omega))
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  refine ⟨?_, ?_⟩
  · calc
      x % 2 ^ (k + 1)
          = 2 ^ k * ((x % 2 ^ (k + 1)) / 2 ^ k) + (x % 2 ^ (k + 1)) % 2 ^ k := hdm.symm
      _ = 2 ^ k * ((x % 2 ^ (k + 1)) / 2 ^ k) + x % 2 ^ k := by rw [hmod_k]
  · have hlt2 : x % 2 ^ (k + 1) < 2 ^ k * 2 := by
      rw [← hpow]
      exact hlt1
    exact Nat.div_lt_of_lt_mul hlt2

private theorem lt_two_cases_17c (q : Nat) (h : q < 2) : q = 0 ∨ q = 1 := by omega

/-- Odd-Unit Cancellation Modulo `2^k`:
    if `u` is odd (`u % 2 = 1`) and `u * a ≡ u * b (mod 2^k)`, then `a ≡ b (mod 2^k)`. -/
theorem odd_mul_mod_two_pow_cancel :
    ∀ (k u a b : Nat), u % 2 = 1 → (u * a) % 2 ^ k = (u * b) % 2 ^ k → a % 2 ^ k = b % 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro u a b _ _
    simp only [Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    intro u a b hu h
    have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
    have hmod_k : (u * a) % 2 ^ k = (u * b) % 2 ^ k := by
      rw [← Nat.mod_mod_of_dvd (u * a) hdvd, ← Nat.mod_mod_of_dvd (u * b) hdvd, h]
    have ihk := ih u a b hu hmod_k
    obtain ⟨hsa, hqa⟩ := mod_pow_succ_split a k
    obtain ⟨hsb, hqb⟩ := mod_pow_succ_split b k
    let qa := (a % 2 ^ (k + 1)) / 2 ^ k
    let qb := (b % 2 ^ (k + 1)) / 2 ^ k
    change a % 2 ^ (k + 1) = 2 ^ k * qa + a % 2 ^ k at hsa
    change b % 2 ^ (k + 1) = 2 ^ k * qb + b % 2 ^ k at hsb
    change qa < 2 at hqa
    change qb < 2 at hqb
    have hmul_a : (u * a) % 2 ^ (k + 1) = (u * (a % 2 ^ (k + 1))) % 2 ^ (k + 1) := by
      have hm := Nat.mul_mod u a (2 ^ (k + 1))
      have hm2 := Nat.mul_mod u (a % 2 ^ (k + 1)) (2 ^ (k + 1))
      rw [Nat.mod_mod] at hm2
      rw [hm, hm2]
    have hmul_b : (u * b) % 2 ^ (k + 1) = (u * (b % 2 ^ (k + 1))) % 2 ^ (k + 1) := by
      have hm := Nat.mul_mod u b (2 ^ (k + 1))
      have hm2 := Nat.mul_mod u (b % 2 ^ (k + 1)) (2 ^ (k + 1))
      rw [Nat.mod_mod] at hm2
      rw [hm, hm2]
    have hu_split : u = 2 * (u / 2) + 1 := by omega
    have hu_two_pow : ∀ y, (u * (2 ^ k + y)) % 2 ^ (k + 1) = (u * y + 2 ^ k) % 2 ^ (k + 1) := by
      intro y
      have hexp : u * (2 ^ k + y) = u * y + 2 ^ (k + 1) * (u / 2) + 2 ^ k := by
        have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc
          u * (2 ^ k + y) = u * y + u * 2 ^ k := by rw [Nat.mul_add, Nat.add_comm]
          _ = u * y + (2 * (u / 2) + 1) * 2 ^ k := by rw [← hu_split]
          _ = u * y + ((2 * 2 ^ k) * (u / 2) + 2 ^ k) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2 (u / 2) (2 ^ k)]
          _ = u * y + 2 ^ (k + 1) * (u / 2) + 2 ^ k := by
                rw [hpow, ← Nat.add_assoc]
      rw [hexp]
      have hr : u * y + 2 ^ (k + 1) * (u / 2) + 2 ^ k =
          2 ^ (k + 1) * (u / 2) + (u * y + 2 ^ k) := by
        rw [Nat.add_comm (u * y) (2 ^ (k + 1) * (u / 2)), Nat.add_assoc]
      rw [hr, Nat.mul_add_mod]
    rcases lt_two_cases_17c qa hqa with hqa0 | hqa1 <;>
      rcases lt_two_cases_17c qb hqb with hqb0 | hqb1
    · rw [hsa, hsb, hqa0, hqb0, ihk]
    · exfalso
      rw [hmul_a, hmul_b, hsa, hsb, hqa0, hqb1, Nat.mul_zero, Nat.zero_add,
          Nat.mul_one, ← ihk, hu_two_pow] at h
      exact add_two_pow_mod_succ_ne (u * (a % 2 ^ k)) k h.symm
    · exfalso
      rw [hmul_a, hmul_b, hsa, hsb, hqa1, hqb0, Nat.mul_one, Nat.mul_zero,
          Nat.zero_add, ← ihk, hu_two_pow] at h
      exact add_two_pow_mod_succ_ne (u * (a % 2 ^ k)) k h
    · rw [hsa, hsb, hqa1, hqb1, ihk]

/-- Odd Natural Multipliers Are Injective on `ℤ₂`:
    for any odd `u`, `mulNat2Adic u x = mulNat2Adic u y → x = y`. -/
theorem mulNat2Adic_odd_injective (u : Nat) (x y : TwoAdicInt) (hu : u % 2 = 1)
    (h : mulNat2Adic u x = mulNat2Adic u y) : x = y := by
  apply TwoAdicInt.ext
  intro k
  have hk : (mulNat2Adic u x).approx k = (mulNat2Adic u y).approx k := by rw [h]
  simp only [mulNat2Adic] at hk
  have hmod := odd_mul_mod_two_pow_cancel k u (x.approx k) (y.approx k) hu hk
  rw [Nat.mod_eq_of_lt (x.bounded k), Nat.mod_eq_of_lt (y.bounded k)] at hmod
  exact hmod

private theorem mod_sub_of_ge_17c (u m : Nat) (h1 : m ≤ u) (h2 : u < 2 * m) :
    u % m = u - m := by
  have hsp : m * 1 + (u - m) = u := by omega
  have hlt : u - m < m := by omega
  calc
    u % m = (m * 1 + (u - m)) % m := by rw [hsp]
    _ = (u - m) % m := Nat.mul_add_mod m 1 (u - m)
    _ = u - m := Nat.mod_eq_of_lt hlt

theorem add2Adic_cancel_left (z x y : TwoAdicInt) (h : add2Adic z x = add2Adic z y) : x = y := by
  apply TwoAdicInt.ext
  intro k
  have hk : (add2Adic z x).approx k = (add2Adic z y).approx k := by rw [h]
  simp only [add2Adic] at hk
  have hxm : x.approx k < 2 ^ k := x.bounded k
  have hym : y.approx k < 2 ^ k := y.bounded k
  have hzm : z.approx k < 2 ^ k := z.bounded k
  rcases Nat.lt_or_ge (z.approx k + x.approx k) (2 ^ k) with hx1 | hx2 <;>
    rcases Nat.lt_or_ge (z.approx k + y.approx k) (2 ^ k) with hy1 | hy2
  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hk
    omega
  · exfalso
    have hy_sub := mod_sub_of_ge_17c (z.approx k + y.approx k) (2 ^ k) hy2 (by omega)
    rw [Nat.mod_eq_of_lt hx1, hy_sub] at hk
    omega
  · exfalso
    have hx_sub := mod_sub_of_ge_17c (z.approx k + x.approx k) (2 ^ k) hx2 (by omega)
    rw [hx_sub, Nat.mod_eq_of_lt hy1] at hk
    omega
  · have hx_sub := mod_sub_of_ge_17c (z.approx k + x.approx k) (2 ^ k) hx2 (by omega)
    have hy_sub := mod_sub_of_ge_17c (z.approx k + y.approx k) (2 ^ k) hy2 (by omega)
    rw [hx_sub, hy_sub] at hk
    omega

theorem add2Adic_assoc (x y z : TwoAdicInt) :
    add2Adic (add2Adic x y) z = add2Adic x (add2Adic y z) := by
  apply TwoAdicInt.ext
  intro k
  simp only [add2Adic]
  have h1 : ((x.approx k + y.approx k) % 2 ^ k + z.approx k) % 2 ^ k =
      ((x.approx k + y.approx k) + z.approx k) % 2 ^ k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (x.approx k + (y.approx k + z.approx k) % 2 ^ k) % 2 ^ k =
      (x.approx k + (y.approx k + z.approx k)) % 2 ^ k := by
    rw [Nat.add_mod (x.approx k), Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.add_assoc]

theorem add2Adic_comm (x y : TwoAdicInt) : add2Adic x y = add2Adic y x := by
  apply TwoAdicInt.ext
  intro k
  simp only [add2Adic, Nat.add_comm]

theorem mulNat2Adic_add_left (a b : Nat) (x : TwoAdicInt) :
    mulNat2Adic (a + b) x = add2Adic (mulNat2Adic a x) (mulNat2Adic b x) := by
  apply TwoAdicInt.ext
  intro k
  simp only [mulNat2Adic, add2Adic, Nat.add_mul]
  exact Nat.add_mod (a * x.approx k) (b * x.approx k) (2 ^ k)

/-- Exact Linear Equation for `p`-Periodic Points in `ℤ₂`:
    any `iterShortcut2Adic p x = x` obeys `(2^p - 3^o) * x = D` (when `3^o ≤ 2^p`) or
    `(3^o - 2^p) * x + D = 0` (when `2^p ≤ 3^o`). -/
theorem two_adic_periodic_linear_eq (p : Nat) (x : TwoAdicInt)
    (hcyc : iterShortcut2Adic p x = x) :
    (3 ^ shortcutOddSteps p (x.approx p) ≤ 2 ^ p →
      mulNat2Adic (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) x =
        TwoAdicInt.ofNat (shortcutDrift p (x.approx p))) ∧
    (2 ^ p ≤ 3 ^ shortcutOddSteps p (x.approx p) →
      add2Adic
        (mulNat2Adic (3 ^ shortcutOddSteps p (x.approx p) - 2 ^ p) x)
        (TwoAdicInt.ofNat (shortcutDrift p (x.approx p))) = TwoAdicInt.ofNat 0) := by
  have hbs := two_adic_shortcut_bohm_sontacchi p x
  rw [hcyc] at hbs
  let o := shortcutOddSteps p (x.approx p)
  let D := shortcutDrift p (x.approx p)
  change mulNat2Adic (2 ^ p) x = add2Adic (mulNat2Adic (3 ^ o) x) (TwoAdicInt.ofNat D) at hbs
  constructor
  · intro hle
    have hsp : 3 ^ o + (2 ^ p - 3 ^ o) = 2 ^ p := Nat.add_sub_of_le hle
    have hmul : mulNat2Adic (2 ^ p) x =
        add2Adic (mulNat2Adic (3 ^ o) x) (mulNat2Adic (2 ^ p - 3 ^ o) x) := by
      calc
        mulNat2Adic (2 ^ p) x = mulNat2Adic (3 ^ o + (2 ^ p - 3 ^ o)) x := by rw [hsp]
        _ = add2Adic (mulNat2Adic (3 ^ o) x) (mulNat2Adic (2 ^ p - 3 ^ o) x) :=
              mulNat2Adic_add_left _ _ x
    rw [hmul] at hbs
    exact add2Adic_cancel_left (mulNat2Adic (3 ^ o) x)
      (mulNat2Adic (2 ^ p - 3 ^ o) x) (TwoAdicInt.ofNat D) hbs
  · intro hge
    have hsp : 2 ^ p + (3 ^ o - 2 ^ p) = 3 ^ o := Nat.add_sub_of_le hge
    have hmul : mulNat2Adic (3 ^ o) x =
        add2Adic (mulNat2Adic (2 ^ p) x) (mulNat2Adic (3 ^ o - 2 ^ p) x) := by
      calc
        mulNat2Adic (3 ^ o) x = mulNat2Adic (2 ^ p + (3 ^ o - 2 ^ p)) x := by rw [hsp]
        _ = add2Adic (mulNat2Adic (2 ^ p) x) (mulNat2Adic (3 ^ o - 2 ^ p) x) :=
              mulNat2Adic_add_left _ _ x
    have hz : add2Adic (mulNat2Adic (2 ^ p) x) (TwoAdicInt.ofNat 0) = mulNat2Adic (2 ^ p) x := by
      apply TwoAdicInt.ext
      intro k
      simp only [add2Adic, mulNat2Adic, TwoAdicInt.ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have h0 : add2Adic (mulNat2Adic (2 ^ p) x) (TwoAdicInt.ofNat 0) =
        add2Adic (mulNat2Adic (2 ^ p) x)
          (add2Adic (mulNat2Adic (3 ^ o - 2 ^ p) x) (TwoAdicInt.ofNat D)) := by
      calc
        add2Adic (mulNat2Adic (2 ^ p) x) (TwoAdicInt.ofNat 0)
            = mulNat2Adic (2 ^ p) x := hz
        _ = add2Adic (mulNat2Adic (3 ^ o) x) (TwoAdicInt.ofNat D) := hbs
        _ = add2Adic (add2Adic (mulNat2Adic (2 ^ p) x) (mulNat2Adic (3 ^ o - 2 ^ p) x))
              (TwoAdicInt.ofNat D) := by rw [hmul]
        _ = add2Adic (mulNat2Adic (2 ^ p) x)
              (add2Adic (mulNat2Adic (3 ^ o - 2 ^ p) x) (TwoAdicInt.ofNat D)) :=
            add2Adic_assoc _ _ _
    exact (add2Adic_cancel_left (mulNat2Adic (2 ^ p) x) (TwoAdicInt.ofNat 0)
      (add2Adic (mulNat2Adic (3 ^ o - 2 ^ p) x) (TwoAdicInt.ofNat D)) h0).symm

private theorem three_pow_mod_two (o : Nat) : (3 ^ o) % 2 = 1 := by
  induction o with
  | zero => decide
  | succ o ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_pow_mod_two (p : Nat) (hp : 1 ≤ p) : (2 ^ p) % 2 = 0 := by
  have hsp : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  rw [hsp, Nat.pow_succ]
  omega

/-- Uniqueness of `p`-Periodic Points by `p`-Step Parity Prefix in `ℤ₂`:
    for `1 ≤ p`, any two `p`-periodic points `x, y ∈ ℤ₂` sharing the same residue `mod 2^p`
    are equal at every `2`-adic level (`x = y`). -/
theorem unique_two_adic_periodic_of_prefix (p : Nat) (x y : TwoAdicInt) (hp : 1 ≤ p)
    (hx : iterShortcut2Adic p x = x) (hy : iterShortcut2Adic p y = y)
    (hpref : x.approx p = y.approx p) : x = y := by
  have hlin_x := two_adic_periodic_linear_eq p x hx
  have hlin_y := two_adic_periodic_linear_eq p y hy
  rw [← hpref] at hlin_y
  have h3o := three_pow_mod_two (shortcutOddSteps p (x.approx p))
  have h2p := two_pow_mod_two p hp
  rcases Nat.lt_or_ge (3 ^ shortcutOddSteps p (x.approx p)) (2 ^ p) with hlt | hge
  · have hx_eq := hlin_x.1 (Nat.le_of_lt hlt)
    have hy_eq := hlin_y.1 (Nat.le_of_lt hlt)
    have hu : (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) % 2 = 1 := by omega
    exact mulNat2Adic_odd_injective (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) x y hu
      (hx_eq.trans hy_eq.symm)
  · have hx_eq := hlin_x.2 hge
    have hy_eq := hlin_y.2 hge
    have hsum :
        add2Adic (TwoAdicInt.ofNat (shortcutDrift p (x.approx p)))
          (mulNat2Adic (3 ^ shortcutOddSteps p (x.approx p) - 2 ^ p) x) =
        add2Adic (TwoAdicInt.ofNat (shortcutDrift p (x.approx p)))
          (mulNat2Adic (3 ^ shortcutOddSteps p (x.approx p) - 2 ^ p) y) := by
      rw [add2Adic_comm (TwoAdicInt.ofNat _), add2Adic_comm (TwoAdicInt.ofNat _), hx_eq, hy_eq]
    have hmul_eq := add2Adic_cancel_left (TwoAdicInt.ofNat (shortcutDrift p (x.approx p))) _ _ hsum
    have hu : (3 ^ shortcutOddSteps p (x.approx p) - 2 ^ p) % 2 = 1 := by omega
    exact mulNat2Adic_odd_injective (3 ^ shortcutOddSteps p (x.approx p) - 2 ^ p) x y hu hmul_eq

private theorem shortcutDrift_pos_of_odd_pos (p n : Nat) (hodd : 1 ≤ shortcutOddSteps p n) :
    1 ≤ shortcutDrift p n := by
  induction p generalizing n with
  | zero => simp [shortcutOddSteps] at hodd
  | succ p ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hne1 : n % 2 ≠ 1 := by omega
      simp only [shortcutOddSteps, hne1, ↓reduceIte, Nat.zero_add] at hodd
      simp only [shortcutDrift, hpar, ↓reduceIte]
      have hd := ih (shortcutStep n) hodd
      omega
    · have hne : n % 2 ≠ 0 := by omega
      simp only [shortcutDrift, hne, ↓reduceIte]
      have h3p := one_le_pow_pos 3 (shortcutOddSteps p (shortcutStep n)) (by omega)
      omega

private theorem shortcutDrift_zero_of_odd_zero (p n : Nat) (h0 : shortcutOddSteps p n = 0) :
    shortcutDrift p n = 0 := by
  induction p generalizing n with
  | zero => rfl
  | succ p ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hp0 | hp1
    · have hne1 : n % 2 ≠ 1 := by omega
      simp only [shortcutOddSteps, hne1, ↓reduceIte, Nat.zero_add] at h0
      simp only [shortcutDrift, hp0, ↓reduceIte, ih (shortcutStep n) h0]
    · simp only [shortcutOddSteps, hp1, ↓reduceIte] at h0
      omega

/-- Exact `2`-Adic Integrality ↔ Lorenz Diophantine Equivalence:
    a `p`-periodic point `x ∈ ℤ₂` (`1 ≤ p`) is the canonical embedding `TwoAdicInt.ofNat n` (`n ≥ 1`)
    if and only if `3^(o_p) < 2^p` and `(2^p - 3^(o_p)) * n = D_p`. -/
theorem two_adic_periodic_ofNat_iff_lorenz_integrality (p n : Nat) (x : TwoAdicInt)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hcyc : iterShortcut2Adic p x = x) :
    x = TwoAdicInt.ofNat n ↔
      3 ^ shortcutOddSteps p (x.approx p) < 2 ^ p ∧
      (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) * n = shortcutDrift p (x.approx p) := by
  constructor
  · intro hx
    subst hx
    have hnat_ap : (TwoAdicInt.ofNat n).approx p = n % 2 ^ p := rfl
    obtain ⟨hod, hdr⟩ := shortcut_stats_periodic_two_pow p (n % 2 ^ p) n (Nat.mod_mod n (2 ^ p))
    rw [hnat_ap, hod, hdr]
    have hsc2 : iterShortcut2Adic p (TwoAdicInt.ofNat n) = TwoAdicInt.ofNat n := hcyc
    rw [iterShortcut2Adic_ofNat] at hsc2
    have hsc : iterShortcut p n = n := ofNat_injective (iterShortcut p n) n hsc2
    have hbs := shortcut_bohm_sontacchi p n
    rw [hsc] at hbs
    have h2p_ge : 2 ≤ 2 ^ p := by
      have hsp : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
      rw [hsp, Nat.pow_succ]
      have hp1 := one_le_pow_pos 2 (p - 1) (by omega)
      omega
    have hodd_pos : 1 ≤ shortcutOddSteps p n := by
      rcases Nat.eq_zero_or_pos (shortcutOddSteps p n) with h0 | hpos
      · exfalso
        rw [h0, Nat.pow_zero, Nat.one_mul] at hbs
        have hgt : n < 2 ^ p * n := by
          have : 2 * n ≤ 2 ^ p * n := Nat.mul_le_mul_right n h2p_ge
          omega
        have hdr0 : shortcutDrift p n = 0 := shortcutDrift_zero_of_odd_zero p n h0
        rw [hdr0, Nat.add_zero] at hbs
        omega
      · exact hpos
    have hdr_pos := shortcutDrift_pos_of_odd_pos p n hodd_pos
    have hlt_pow : 3 ^ shortcutOddSteps p n * n < 2 ^ p * n := by omega
    have hlt : 3 ^ shortcutOddSteps p n < 2 ^ p := by
      rcases Nat.lt_or_ge (3 ^ shortcutOddSteps p n) (2 ^ p) with hok | hbad
      · exact hok
      · have := Nat.mul_le_mul_right n hbad
        omega
    have hlin : (2 ^ p - 3 ^ shortcutOddSteps p n) * n = shortcutDrift p n := by
      rw [Nat.sub_mul]
      omega
    exact ⟨hlt, hlin⟩
  · rintro ⟨hlt, hlin⟩
    have hmul_x := (two_adic_periodic_linear_eq p x hcyc).1 (Nat.le_of_lt hlt)
    have hmul_n : mulNat2Adic (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) (TwoAdicInt.ofNat n) =
        TwoAdicInt.ofNat (shortcutDrift p (x.approx p)) := by
      rw [mulNat2Adic_ofNat, hlin]
    have h3o := three_pow_mod_two (shortcutOddSteps p (x.approx p))
    have h2p := two_pow_mod_two p hp
    have hu : (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p)) % 2 = 1 := by omega
    exact mulNat2Adic_odd_injective (2 ^ p - 3 ^ shortcutOddSteps p (x.approx p))
      x (TwoAdicInt.ofNat n) hu (hmul_x.trans hmul_n.symm)

end CollatzLean
