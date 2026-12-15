/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# `CollatzLean.SyracuseCore`
-/

namespace CollatzLean


/-- One step of the Collatz map, using propositional equality so `split` feeds `omega`. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate the Collatz map `k` times starting from `n`. -/
def iterCollatz : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCollatz k (collatzStep n)

theorem collatzStep_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ collatzStep n := by
  unfold collatzStep
  split <;> omega

theorem iterCollatz_pos (k n : Nat) (hn : 1 ≤ n) : 1 ≤ iterCollatz k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterCollatz]
    exact ih (collatzStep n) (collatzStep_pos n hn)

theorem iterCollatz_add (a b n : Nat) :
    iterCollatz (a + b) n = iterCollatz b (iterCollatz a n) := by
  induction a generalizing n with
  | zero =>
    simp [iterCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterCollatz]
    exact ih (collatzStep n)

theorem one_le_pow_pos (b m : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have hmul : 1 * 1 ≤ b ^ m * b := Nat.mul_le_mul ih hb
    omega

/-- Strip all factors of `2` from `n`, leaving its odd part. -/
def oddPart (n : Nat) : Nat :=
  if h : 0 < n ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

/-- True odd-to-odd Syracuse map: `Syrac(n) = oddPart(3n + 1)`. -/
def syracuseStep (n : Nat) : Nat :=
  oddPart (3 * n + 1)

theorem oddPart_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ oddPart n := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → 1 ≤ oddPart x) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    exact ih (x / 2) (by omega) (by omega)
  · exact hx

theorem oddPart_odd (n : Nat) (hn : 1 ≤ n) : (oddPart n) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → (oddPart x) % 2 = 1) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    exact ih (x / 2) (by omega) (by omega)
  · rename_i h
    omega

theorem oddPart_pow_two_mul (n : Nat) (hn : 1 ≤ n) : ∃ a, 2 ^ a * oddPart n = n := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → ∃ a, 2 ^ a * oddPart x = x) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨a + 1, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, ha]
    omega
  · exact ⟨0, by simp⟩

theorem oddPart_embeds_collatz (m : Nat) (hm : 1 ≤ m) :
    ∃ a, iterCollatz a m = oddPart m := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → ∃ a, iterCollatz a x = oddPart x) m ?_ hm
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨a + 1, ?_⟩
    have hstep : collatzStep x = x / 2 := by
      unfold collatzStep
      simp [h.2]
    simp only [iterCollatz, hstep]
    exact ha
  · exact ⟨0, rfl⟩

theorem syracuseStep_odd (n : Nat) : (syracuseStep n) % 2 = 1 :=
  oddPart_odd (3 * n + 1) (by omega)

theorem syracuseStep_embeds (n : Nat) (hodd : n % 2 = 1) :
    ∃ k, 2 ≤ k ∧ iterCollatz k n = syracuseStep n := by
  have h1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    unfold collatzStep; split <;> omega
  have heven : (3 * n + 1) % 2 = 0 := by omega
  have hfold : syracuseStep n = oddPart ((3 * n + 1) / 2) := by
    unfold syracuseStep
    rw [oddPart]
    have hcond : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, heven⟩
    simp [hcond]
  have hm_pos : 1 ≤ (3 * n + 1) / 2 := by omega
  obtain ⟨a, ha⟩ := oddPart_embeds_collatz ((3 * n + 1) / 2) hm_pos
  refine ⟨2 + a, by omega, ?_⟩
  rw [iterCollatz_add 2 a n]
  have htwo : iterCollatz 2 n = (3 * n + 1) / 2 := by
    simp only [iterCollatz, h1, h2]
  rw [htwo, hfold]
  exact ha

/-- Sum of `f i` for `i ∈ [0, N)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumBelow f N + f N

/-- Exact 2-adic valuation `v₂(m)` (for `m ≥ 1`, largest `v` with `2^v ∣ m`). -/
def val2 (m : Nat) : Nat :=
  if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0
termination_by m
decreasing_by omega

/-- Exact 2-adic halving exponent at an odd Syracuse step: `v₂(3x + 1)`. -/
def syracuseVal (x : Nat) : Nat :=
  val2 (3 * x + 1)

/-- Iterate `syracuseStep` `k` times from `x`. -/
def iterSyracuse : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterSyracuse k (syracuseStep x)

theorem iterSyracuse_add (a b x : Nat) :
    iterSyracuse (a + b) x = iterSyracuse b (iterSyracuse a x) := by
  induction a generalizing x with
  | zero => simp [iterSyracuse]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterSyracuse]
    exact ih (syracuseStep x)

theorem iterSyracuse_odd (k x : Nat) (hx : x % 2 = 1) :
    (iterSyracuse k x) % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep x) (syracuseStep_odd x)

/-- Fundamental factorization `2 ^ val2 m * oddPart m = m` for every `1 ≤ m`. -/
theorem two_pow_val2_mul_oddPart (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 2 ^ val2 z * oddPart z = z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · rename_i h
    have hsub := ih (z / 2) (by omega) (by omega)
    calc
      2 ^ (val2 (z / 2) + 1) * oddPart (z / 2)
          = (2 ^ val2 (z / 2) * 2) * oddPart (z / 2) := by rw [Nat.pow_succ]
      _ = (2 ^ val2 (z / 2) * oddPart (z / 2)) * 2 := Nat.mul_right_comm _ _ _
      _ = (z / 2) * 2 := by rw [hsub]
      _ = z := by omega
  · simp [Nat.pow_zero, Nat.one_mul]

/-- Total `2`-adic halving exponent along `o` odd Syracuse steps. -/
def sumSyracuseVal (o x : Nat) : Nat :=
  sumBelow (fun i => syracuseVal (iterSyracuse i x)) o

theorem oddPart_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    oddPart (2 ^ v * t) = t := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [oddPart]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    exact ih

private theorem val2_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

theorem syracuseStep_two_pow_add_of_val_lt (d u r : Nat)
    (hv : syracuseVal r < d) :
    syracuseVal (2 ^ d * u + r) = syracuseVal r ∧
    syracuseStep (2 ^ d * u + r) = 2 ^ (d - syracuseVal r) * (3 * u) + syracuseStep r := by
  let v := syracuseVal r
  have hfact : 2 ^ v * syracuseStep r = 3 * r + 1 := two_pow_val2_mul_oddPart (3 * r + 1) (by omega)
  have hsr_odd : syracuseStep r % 2 = 1 := oddPart_odd (3 * r + 1) (by omega)
  have hd_sub : d = v + (d - v) := by omega
  have hd_pow : 2 ^ d = 2 ^ v * 2 ^ (d - v) := by
    calc
      2 ^ d = 2 ^ (v + (d - v)) := by rw [← hd_sub]
      _ = 2 ^ v * 2 ^ (d - v) := Nat.pow_add 2 v (d - v)
  have hsplit : 3 * (2 ^ d * u + r) + 1 =
      2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by
    calc
      3 * (2 ^ d * u + r) + 1
          = 2 ^ d * (3 * u) + (3 * r + 1) := by grind
      _ = (2 ^ v * 2 ^ (d - v)) * (3 * u) + 2 ^ v * syracuseStep r := by
            rw [hd_pow, hfact]
      _ = 2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by grind
  have hdv_pos : 1 ≤ d - v := by omega
  have htwo_pow_even : (2 ^ (d - v) * (3 * u)) % 2 = 0 := by
    have hpow : 2 ^ (d - v) = 2 * 2 ^ (d - v - 1) := by
      calc
        2 ^ (d - v) = 2 ^ (1 + (d - v - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (d - v - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [hpow, Nat.mul_assoc]
    omega
  have hpar : (2 ^ (d - v) * (3 * u) + syracuseStep r) % 2 = 1 := by omega
  constructor
  · unfold syracuseVal
    rw [hsplit, val2_two_pow_mul_odd_62 v _ hpar]
    rfl
  · unfold syracuseStep
    rw [hsplit, oddPart_two_pow_mul_odd_62 v _ hpar]
    rfl

theorem sumSyracuseVal_succ (j x : Nat) :
    sumSyracuseVal (j + 1) x = sumSyracuseVal j x + syracuseVal (iterSyracuse j x) := by
  simp [sumSyracuseVal, sumBelow]

end CollatzLean

/- APAF Bioinformatics | SyracuseCore.lean | Approved | 2026-12-07 -/
