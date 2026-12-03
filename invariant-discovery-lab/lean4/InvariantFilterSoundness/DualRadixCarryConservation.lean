/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.ArchimedeanCarryIslands

/-!
# Track 2: Dual Base-2 / Base-3 Syracuse Carry Conservation (`DualRadixCarryConservation`)

Introduces ternary digit weight `s₃(n)`, ternary length `L₃(n)`, and base-3 carries
`carries₃(a, b) = (s₃(a) + s₃(b) - s₃(a + b)) / 2` to bridge radix-2 and radix-3 arithmetic
along odd Syracuse steps:

1. In base 2, `3n + 1` creates carries while division by `2^{v₂(3n+1)}` is carry-free.
2. Symmetrically in base 3, `3n + 1` has **zero carries** (`s₃(3n + 1) = s₃(n) + 1`,
   `L₃(3n + 1) = L₃(n) + 1`), while all ternary carries concentrate inside the
   `v₂(3n + 1)` doublings reversing `T_odd(n) ↦ 2^{v₂(3n+1)} · T_odd(n) = 3n + 1`.

Formalises `9` kernel-verified theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
`syracuse_ternary_upward_zero_carry`, `popcount3_mod_two_eq`,
`popcount3_succ_add_two_mul_padicValNat`, `kummer_base3_carry_conservation`,
`popcount3_add_le_tritLength3_duality`, `carries3_add_one_le_tritLength3`,
`tritLength3_bitLength2_cross_radix_bounds`, `syracuse_dual_radix_step_conservation`, and
`syracuse_dual_radix_cycle_conservation`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- Base-3 digit sum `s₃(n)`. -/
def popcount3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 3 + popcount3 (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Base-3 digit length `L₃(n)` (`0` for `0`, `⌊log₃ n⌋ + 1` for `n > 0`). -/
def tritLength3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + tritLength3 (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Exact base-3 addition carry count `(s₃(a) + s₃(b) - s₃(a + b)) / 2`. -/
def carries3 (a b : ℕ) : ℕ :=
  (popcount3 a + popcount3 b - popcount3 (a + b)) / 2

@[simp] lemma popcount3_zero : popcount3 0 = 0 := by rw [popcount3]; simp

@[simp] lemma tritLength3_zero : tritLength3 0 = 0 := by rw [tritLength3]; simp

lemma popcount3_three_mul_add_rem {q r : ℕ} (hr : r < 3) :
    popcount3 (3 * q + r) = popcount3 q + r := by
  rcases eq_or_ne (3 * q + r) 0 with h0 | hne
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · have hmod : (3 * q + r) % 3 = r := by omega
    have hdiv : (3 * q + r) / 3 = q := by omega
    rw [popcount3]
    simp only [hne, ↓reduceDIte, hmod, hdiv]
    ring

lemma tritLength3_three_mul_add_rem {q r : ℕ} (hr : r < 3) (hne : 3 * q + r ≠ 0) :
    tritLength3 (3 * q + r) = tritLength3 q + 1 := by
  have hdiv : (3 * q + r) / 3 = q := by omega
  rw [tritLength3]
  simp only [hne, ↓reduceDIte, hdiv]
  ring

lemma tritLength3_bounds {n : ℕ} (hn : 0 < n) :
    3 ^ (tritLength3 n - 1) ≤ n ∧ n < 3 ^ tritLength3 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hq_lt : n / 3 < n := Nat.div_lt_self hn (by decide)
    have hrem : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hdecomp : n = 3 * (n / 3) + n % 3 := by omega
    have hL : tritLength3 n = tritLength3 (n / 3) + 1 := by
      conv_lhs => rw [hdecomp]
      exact tritLength3_three_mul_add_rem hrem (by omega)
    rcases eq_or_ne (n / 3) 0 with hq0 | hq_ne
    · rw [hL, hq0, tritLength3_zero]
      omega
    · obtain ⟨hlo, hhi⟩ := ih (n / 3) hq_lt (Nat.pos_of_ne_zero hq_ne)
      have hLp : 0 < tritLength3 (n / 3) := by
        have hqdec : n / 3 = 3 * ((n / 3) / 3) + (n / 3) % 3 := by omega
        have hL' : tritLength3 (n / 3) = tritLength3 ((n / 3) / 3) + 1 := by
          conv_lhs => rw [hqdec]
          exact tritLength3_three_mul_add_rem (Nat.mod_lt _ (by decide)) (by omega)
        omega
      have hexp : (tritLength3 (n / 3) - 1) + 1 = tritLength3 (n / 3) := by omega
      have hp_lo : 3 ^ (tritLength3 n - 1) = 3 * 3 ^ (tritLength3 (n / 3) - 1) := by
        rw [hL, show tritLength3 (n / 3) + 1 - 1 = (tritLength3 (n / 3) - 1) + 1 by omega, pow_succ']
      have hp_hi : 3 ^ tritLength3 n = 3 * 3 ^ tritLength3 (n / 3) := by
        rw [hL, pow_succ']
      omega

private lemma padicValNat_three_non_dvd {n : ℕ} (hnd : ¬ (3 ∣ n)) : padicValNat 3 n = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnd

private lemma padicValNat_three_mul {k : ℕ} (hk : k ≠ 0) :
    padicValNat 3 (3 * k) = padicValNat 3 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h3ne0 : (3 : ℕ) ≠ 0 := by decide
  have h3ne1 : (3 : ℕ) ≠ 1 := by decide
  have hmul_ne : 3 * k ≠ 0 := Nat.mul_ne_zero h3ne0 hk
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : multiplicity 3 k + 2 ≤ multiplicity 3 (3 * k) := by omega
    have hd : 3 ^ (multiplicity 3 k + 2) ∣ 3 * k :=
      (Nat.pow_dvd_iff_le_multiplicity h3ne1 hmul_ne).mpr hge
    rw [show multiplicity 3 k + 2 = 1 + (multiplicity 3 k + 1) by ring, pow_add, pow_one] at hd
    have hd' : 3 ^ (multiplicity 3 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
    have hm := (Nat.pow_dvd_iff_le_multiplicity h3ne1 hk).mp hd'
    omega
  · have hd : 3 ^ (multiplicity 3 k + 1) ∣ 3 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 3 ((Nat.pow_dvd_iff_le_multiplicity h3ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h3ne1 hmul_ne).mp hd

/-- **Zero-Carry Ternary `3n + 1` Expansion:**
For every `n ≥ 1`, multiplying by `3` and adding `1` incurs zero ternary carries:
`s₃(3n + 1) = s₃(n) + 1` and `L₃(3n + 1) = L₃(n) + 1`. -/
theorem syracuse_ternary_upward_zero_carry (n : ℕ) (hn : 1 ≤ n) :
    popcount3 (3 * n + 1) = popcount3 n + 1 ∧
      tritLength3 (3 * n + 1) = tritLength3 n + 1 :=
  ⟨popcount3_three_mul_add_rem (by decide),
    tritLength3_three_mul_add_rem (by decide) (by omega)⟩

/-- **Base-3 Digit Sum Parity Conservation:**
Since `3 ≡ 1 (mod 2)`, `popcount3 n % 2 = n % 2` for every `n : ℕ`. -/
theorem popcount3_mod_two_eq (n : ℕ) : popcount3 n % 2 = n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hq_lt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hrem : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hdecomp : n = 3 * (n / 3) + n % 3 := by omega
      have hp : popcount3 n = popcount3 (n / 3) + n % 3 := by
        conv_lhs => rw [hdecomp]
        exact popcount3_three_mul_add_rem hrem
      have ihq := ih (n / 3) hq_lt
      omega

/-- **Ternary Trailing-Twos Run Identity:**
Analogous to base-2 `s₂(n + 1) + v₂(n + 1) = s₂(n) + 1`, every ternary `2 -> 0` carry
cascade satisfies `s₃(n + 1) + 2 * v₃(n + 1) = s₃(n) + 1`. -/
theorem popcount3_succ_add_two_mul_padicValNat (n : ℕ) :
    popcount3 (n + 1) + 2 * padicValNat 3 (n + 1) = popcount3 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hrem : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hdecomp : n = 3 * (n / 3) + n % 3 := by omega
    have hpn : popcount3 n = popcount3 (n / 3) + n % 3 := by
      conv_lhs => rw [hdecomp]
      exact popcount3_three_mul_add_rem hrem
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr0 | hr1 | hr2
    · have hn1 : n + 1 = 3 * (n / 3) + 1 := by omega
      have hnd : ¬ (3 ∣ n + 1) := by omega
      rw [hpn, padicValNat_three_non_dvd hnd, hn1, popcount3_three_mul_add_rem (by decide)]
      omega
    · have hn1 : n + 1 = 3 * (n / 3) + 2 := by omega
      have hnd : ¬ (3 ∣ n + 1) := by omega
      rw [hpn, padicValNat_three_non_dvd hnd, hn1, popcount3_three_mul_add_rem (by decide)]
      omega
    · have hq_lt : n / 3 < n := Nat.div_lt_self (by omega) (by decide)
      have hn1 : n + 1 = 3 * (n / 3 + 1) := by omega
      have hp1 : popcount3 (n + 1) = popcount3 (n / 3 + 1) := by
        rw [hn1, show 3 * (n / 3 + 1) = 3 * (n / 3 + 1) + 0 by ring,
          popcount3_three_mul_add_rem (by decide), add_zero]
      have hv1 : padicValNat 3 (n + 1) = padicValNat 3 (n / 3 + 1) + 1 := by
        rw [hn1, padicValNat_three_mul (by omega)]
      have ihq := ih (n / 3) hq_lt
      omega

private lemma popcount3_add_le (a b : ℕ) : popcount3 (a + b) ≤ popcount3 a + popcount3 b := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s → popcount3 (a + b) ≤ popcount3 a + popcount3 b from
    h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  | succ s ih =>
    intro a b hab
    set ra := a % 3
    set rb := b % 3
    set a' := a / 3
    set b' := b / 3
    have ha_rem : ra < 3 := Nat.mod_lt a (by decide)
    have hb_rem : rb < 3 := Nat.mod_lt b (by decide)
    have ha_eq : a = 3 * a' + ra := by omega
    have hb_eq : b = 3 * b' + rb := by omega
    have hpa : popcount3 a = popcount3 a' + ra := by
      conv_lhs => rw [ha_eq]
      exact popcount3_three_mul_add_rem ha_rem
    have hpb : popcount3 b = popcount3 b' + rb := by
      conv_lhs => rw [hb_eq]
      exact popcount3_three_mul_add_rem hb_rem
    have ihq := ih a' b' (by omega)
    by_cases hlt : ra + rb < 3
    · have hs : a + b = 3 * (a' + b') + (ra + rb) := by omega
      rw [hs, popcount3_three_mul_add_rem hlt, hpa, hpb]
      omega
    · have hrsub : ra + rb - 3 < 3 := by omega
      have hs : a + b = 3 * (a' + b' + 1) + (ra + rb - 3) := by omega
      have hsucc := popcount3_succ_add_two_mul_padicValNat (a' + b')
      rw [hs, popcount3_three_mul_add_rem hrsub, hpa, hpb]
      omega

/-- **Ternary Kummer Carry Conservation:**
Every base-3 addition `(a + b)` satisfies `s₃(a + b) + 2 * carries₃(a, b) = s₃(a) + s₃(b)`. -/
theorem kummer_base3_carry_conservation (a b : ℕ) :
    popcount3 (a + b) + 2 * carries3 a b = popcount3 a + popcount3 b := by
  have hle := popcount3_add_le a b
  have hma := popcount3_mod_two_eq a
  have hmb := popcount3_mod_two_eq b
  have hms := popcount3_mod_two_eq (a + b)
  unfold carries3
  omega

/-- **Mutual Ternary Kummer Carry–Length Duality:**
For all `a b : ℕ`, `0 < a + b → s₃(a) + s₃(b) + 2 ≤ 2 * L₃(a + b) + s₃(a + b)` and
`s₃(a) + s₃(b) + 3 ≤ 2 * L₃(a + b + 1) + s₃(a + b + 1)`. -/
theorem popcount3_add_le_tritLength3_duality (a b : ℕ) :
    (0 < a + b → popcount3 a + popcount3 b + 2 ≤ 2 * tritLength3 (a + b) + popcount3 (a + b)) ∧
      (popcount3 a + popcount3 b + 3 ≤
        2 * tritLength3 (a + b + 1) + popcount3 (a + b + 1)) := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s →
      (0 < a + b → popcount3 a + popcount3 b + 2 ≤ 2 * tritLength3 (a + b) + popcount3 (a + b)) ∧
      (popcount3 a + popcount3 b + 3 ≤ 2 * tritLength3 (a + b + 1) + popcount3 (a + b + 1)) from
    h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    refine ⟨by intro h0; omega, ?_⟩
    rw [show (0 : ℕ) + 0 + 1 = 3 * 0 + 1 by decide,
      popcount3_three_mul_add_rem (by decide),
      tritLength3_three_mul_add_rem (by decide) (by decide)]
    simp
  | succ s ih =>
    intro a b hab
    set ra := a % 3
    set rb := b % 3
    set a' := a / 3
    set b' := b / 3
    have ha_rem : ra < 3 := Nat.mod_lt a (by decide)
    have hb_rem : rb < 3 := Nat.mod_lt b (by decide)
    have ha_eq : a = 3 * a' + ra := by omega
    have hb_eq : b = 3 * b' + rb := by omega
    have hpa : popcount3 a = popcount3 a' + ra := by
      conv_lhs => rw [ha_eq]
      exact popcount3_three_mul_add_rem ha_rem
    have hpb : popcount3 b = popcount3 b' + rb := by
      conv_lhs => rw [hb_eq]
      exact popcount3_three_mul_add_rem hb_rem
    obtain ⟨ih1, ih2⟩ := ih a' b' (by omega)
    refine ⟨?_, ?_⟩
    · intro hpos
      by_cases hlt : ra + rb < 3
      · have hs : a + b = 3 * (a' + b') + (ra + rb) := by omega
        have hsne : 3 * (a' + b') + (ra + rb) ≠ 0 := by omega
        rw [hs, popcount3_three_mul_add_rem hlt, tritLength3_three_mul_add_rem hlt hsne, hpa, hpb]
        rcases eq_or_ne (a' + b') 0 with h0 | hnz
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          rw [ha0, hb0]; simp; omega
        · have := ih1 (by omega)
          omega
      · have hrsub : ra + rb - 3 < 3 := by omega
        have hs : a + b = 3 * (a' + b' + 1) + (ra + rb - 3) := by omega
        have hsne : 3 * (a' + b' + 1) + (ra + rb - 3) ≠ 0 := by omega
        rw [hs, popcount3_three_mul_add_rem hrsub, tritLength3_three_mul_add_rem hrsub hsne, hpa, hpb]
        omega
    · by_cases hlt1 : ra + rb + 1 < 3
      · have hs1 : a + b + 1 = 3 * (a' + b') + (ra + rb + 1) := by omega
        have hs1ne : 3 * (a' + b') + (ra + rb + 1) ≠ 0 := by omega
        rw [hs1, popcount3_three_mul_add_rem hlt1,
          tritLength3_three_mul_add_rem hlt1 hs1ne, hpa, hpb]
        rcases eq_or_ne (a' + b') 0 with h0 | hnz
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          rw [ha0, hb0]; simp; omega
        · have := ih1 (by omega)
          omega
      · have hrsub1 : ra + rb + 1 - 3 < 3 := by omega
        have hs1 : a + b + 1 = 3 * (a' + b' + 1) + (ra + rb + 1 - 3) := by omega
        have hs1ne : 3 * (a' + b' + 1) + (ra + rb + 1 - 3) ≠ 0 := by omega
        rw [hs1, popcount3_three_mul_add_rem hrsub1,
          tritLength3_three_mul_add_rem hrsub1 hs1ne, hpa, hpb]
        omega

/-- **Base-3 Archimedean Carry Ceiling:**
For all `a b : ℕ` with `0 < a + b`, ternary carries are strictly bounded by ternary length:
`carries₃(a, b) + 1 ≤ L₃(a + b)`. -/
theorem carries3_add_one_le_tritLength3 (a b : ℕ) (hpos : 0 < a + b) :
    carries3 a b + 1 ≤ tritLength3 (a + b) := by
  have hcons := kummer_base3_carry_conservation a b
  have hdual := (popcount3_add_le_tritLength3_duality a b).1 hpos
  omega

/-- **Cross-Radix Length Bridge (`L₃` vs `L₂`):**
For every `n ≥ 1`, dyadic and ternary digit lengths sandwich `n` simultaneously and satisfy
`L₃(n) ≤ L₂(n)`. -/
theorem tritLength3_bitLength2_cross_radix_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (bitLength2 n - 1) < 3 ^ tritLength3 n ∧
      3 ^ (tritLength3 n - 1) < 2 ^ bitLength2 n ∧
      tritLength3 n ≤ bitLength2 n := by
  obtain ⟨h2lo, h2hi⟩ := bitLength2_bounds hn
  obtain ⟨h3lo, h3hi⟩ := tritLength3_bounds hn
  refine ⟨lt_of_le_of_lt h2lo h3hi, lt_of_le_of_lt h3lo h2hi, ?_⟩
  by_contra hgt
  have hle : bitLength2 n ≤ tritLength3 n - 1 := by omega
  have hpow2 : 2 ^ bitLength2 n ≤ 2 ^ (tritLength3 n - 1) := Nat.pow_le_pow_right (by decide) hle
  have hpow23 : 2 ^ (tritLength3 n - 1) ≤ 3 ^ (tritLength3 n - 1) :=
    Nat.pow_le_pow_left (by decide) (tritLength3 n - 1)
  omega

private lemma ternary_doublings_carry_identity (y v : ℕ) :
    popcount3 y + ∑ j ∈ Finset.range v, popcount3 (2 ^ j * y) =
      popcount3 (2 ^ v * y) + 2 * ∑ j ∈ Finset.range v, carries3 (2 ^ j * y) (2 ^ j * y) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hk := kummer_base3_carry_conservation (2 ^ v * y) (2 ^ v * y)
    have hmul : 2 ^ (v + 1) * y = 2 ^ v * y + 2 ^ v * y := by
      rw [pow_succ']; ring
    rw [hmul]
    omega

/-- **Exact Dual-Radix Odd Syracuse Step Conservation:**
Simultaneously pairs the Wave-2 binary carry law (`s₂(T_odd(n)) + v₂(n + 1) + c₂ = 2 s₂(n) + 1`)
with the exact ternary multi-doubling identity:
`s₃(n) + 1 + 2 * ∑_{j < v₂(3n+1)} c₃(2^j y, 2^j y) = s₃(y) + ∑_{j < v₂(3n+1)} s₃(2^j y)`
where `y = T_odd(n)`. -/
theorem syracuse_dual_radix_step_conservation (k : ℕ) :
    let n := 2 * k + 1
    let v := padicValNat 2 (3 * n + 1)
    let y := syracuseOdd n
    (popcount2 y + padicValNat 2 (n + 1) + carries2 (2 * n) (n + 1) = 2 * popcount2 n + 1) ∧
      (popcount3 n + 1 + 2 * ∑ j ∈ Finset.range v, carries3 (2 ^ j * y) (2 ^ j * y) =
        popcount3 y + ∑ j ∈ Finset.range v, popcount3 (2 ^ j * y)) := by
  have hbin := syracuse_hamming_carry_run_conservation k
  dsimp only
  have hdvd : 2 ^ padicValNat 2 (3 * (2 * k + 1) + 1) ∣ 3 * (2 * k + 1) + 1 := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmul : 2 ^ padicValNat 2 (3 * (2 * k + 1) + 1) * syracuseOdd (2 * k + 1) =
      3 * (2 * k + 1) + 1 := by
    unfold syracuseOdd
    exact Nat.mul_div_cancel' hdvd
  have hdoub := ternary_doublings_carry_identity (syracuseOdd (2 * k + 1))
    (padicValNat 2 (3 * (2 * k + 1) + 1))
  rw [hmul, (syracuse_ternary_upward_zero_carry (2 * k + 1) (by omega)).1] at hdoub
  refine ⟨?_, ?_⟩
  · simpa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] using hbin
  · omega

/-- **Dual-Radix Periodic Syracuse Cycle Conservation:**
Around any periodic odd Syracuse orbit `orb` of period `m`, telescopes both the binary
halving-carry budget and the ternary doubling-carry budget simultaneously. -/
theorem syracuse_dual_radix_cycle_conservation (orb : ℕ → ℕ) (m : ℕ)
    (hper : orb m = orb 0)
    (hstep : ∀ t, t < m → orb t % 2 = 1 ∧ orb (t + 1) = syracuseOdd (orb t)) :
    (∑ t ∈ Finset.range m, (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) =
        (∑ t ∈ Finset.range m, popcount2 (orb t)) + m) ∧
      (m + 2 * ∑ t ∈ Finset.range m,
          ∑ j ∈ Finset.range (padicValNat 2 (3 * orb t + 1)),
            carries3 (2 ^ j * orb (t + 1)) (2 ^ j * orb (t + 1)) =
        ∑ t ∈ Finset.range m,
          ∑ j ∈ Finset.range (padicValNat 2 (3 * orb t + 1)),
            popcount3 (2 ^ j * orb (t + 1))) := by
  have hbin_cyc := (syracuse_odd_cycle_halving_budget orb m hper hstep).1
  have hshift3 : ∑ t ∈ Finset.range m, popcount3 (orb (t + 1)) =
      ∑ t ∈ Finset.range m, popcount3 (orb t) := by
    have h1 := Finset.sum_range_succ' (fun t => popcount3 (orb t)) m
    have h2 := Finset.sum_range_succ (fun t => popcount3 (orb t)) m
    rw [hper] at h2
    omega
  have hpt3 : ∀ t ∈ Finset.range m,
      popcount3 (orb t) + 1 +
          2 * ∑ j ∈ Finset.range (padicValNat 2 (3 * orb t + 1)),
            carries3 (2 ^ j * orb (t + 1)) (2 ^ j * orb (t + 1)) =
        popcount3 (orb (t + 1)) +
          ∑ j ∈ Finset.range (padicValNat 2 (3 * orb t + 1)),
            popcount3 (2 ^ j * orb (t + 1)) := by
    intro t ht
    obtain ⟨hodd, hnx⟩ := hstep t (Finset.mem_range.mp ht)
    have ho : orb t = 2 * (orb t / 2) + 1 := by omega
    rw [hnx, ho]
    exact (syracuse_dual_radix_step_conservation (orb t / 2)).2
  have hsum3 := Finset.sum_congr rfl hpt3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hshift3] at hsum3
  have hm1 : ∑ _t ∈ Finset.range m, (1 : ℕ) = m := by simp
  rw [hm1] at hsum3
  refine ⟨?_, ?_⟩
  · calc ∑ t ∈ Finset.range m, (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1))
        = ∑ t ∈ Finset.range m, (popcount2 (orb t) + 1) := hbin_cyc
    _ = (∑ t ∈ Finset.range m, popcount2 (orb t)) + m := by rw [Finset.sum_add_distrib, hm1]
  · omega

end InvariantFilterSoundness
