import CollatzLean.Blueprint

/-!
# Phase 35A: Parity-Sequence Rigidity (uniform in `n`, period, and circuit count)

Every statement in this module holds for **all** starting values and **all** periods; nothing is
checked by enumeration.

1. `parity_block_repetition_dvd`: if the length-`p` parity block of `x` repeats `r` more times,
   then `2 ^ (evenSteps p x * r)` divides `|T^p(x) - x|`.
2. `parity_block_repetition_bound`: hence in a non-closing orbit a parity block can repeat at most
   logarithmically often: `2 ^ (e * r) ≤ |T^p(x) - x|`.
3. `parity_period_forces_cycle`: a purely `p`-periodic parity sequence forces `T^p(x) = x`.
   In particular the parity word of a cycle of minimal period is never a proper power.
4. `noDivergentOrbits_iff_parity_eventually_periodic`: `NoDivergentOrbits` is equivalent to
   every parity sequence being eventually periodic (the Periodicity Conjecture).
5. `collatz_iff_parity_eventually_three_periodic`: the Collatz conjecture is equivalent to every
   parity sequence being eventually periodic with period exactly `3`.
-/

namespace CollatzLean

/-- Absolute difference on `Nat`. -/
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist; omega

/-- The step counters and the drift of the first `k` steps depend only on the first `k` parities. -/
theorem counters_eq_of_parity_agree (k a b : Nat)
    (h : ∀ j, j < k → iterCollatz j a % 2 = iterCollatz j b % 2) :
    evenSteps k a = evenSteps k b ∧ oddSteps k a = oddSteps k b ∧
      collatzDrift k a = collatzDrift k b := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨he, ho, hc⟩ := ih (fun j hj => h j (by omega))
    have hk := h k (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [evenSteps, oddSteps, collatzDrift, hk, he, ho, hc]

theorem two_pow_dvd_of_dvd_three_mul (m z : Nat) (h : 2 ^ m ∣ 3 * z) : 2 ^ m ∣ z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := h
    have hq' : 3 * z = 2 * (2 ^ m * q) := by rw [hq, Nat.pow_succ]; grind
    have hz : z = 2 * (z / 2) := by omega
    have h3 : 3 * (z / 2) = 2 ^ m * q := by omega
    obtain ⟨t, ht⟩ := ih (z / 2) ⟨q, h3⟩
    refine ⟨t, ?_⟩
    rw [Nat.pow_succ, hz, ht]; grind

theorem two_pow_dvd_of_dvd_three_pow_mul (m o z : Nat) (h : 2 ^ m ∣ 3 ^ o * z) : 2 ^ m ∣ z := by
  induction o with
  | zero => simpa using h
  | succ o ih =>
    apply ih
    apply two_pow_dvd_of_dvd_three_mul
    have : 3 * (3 ^ o * z) = 3 ^ (o + 1) * z := by rw [Nat.pow_succ]; grind
    rw [this]; exact h

/-- Two points pushed through the same affine map `y ↦ (O * y + C) / E` keep the scaled distance. -/
theorem affine_natDist (E O C a b a' b' : Nat)
    (ha : E * a' = O * a + C) (hb : E * b' = O * b + C) :
    E * natDist b' a' = O * natDist b a := by
  unfold natDist
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
  rcases Nat.le_total a b with h | h
  · have := Nat.mul_le_mul_left O h
    omega
  · have := Nat.mul_le_mul_left O h
    omega

/-- Iterating a fixed affine recurrence `E * X (i + 1) = O * X i + C` for `r` steps. -/
theorem affine_recurrence_natDist (E O C : Nat) (X : Nat → Nat) (r : Nat) :
    ∀ i, (∀ t, t ≤ r → E * X (i + t + 1) = O * X (i + t) + C) →
      E ^ r * natDist (X (i + r + 1)) (X (i + r)) = O ^ r * natDist (X (i + 1)) (X i) := by
  induction r with
  | zero => intro i _; simp
  | succ r ih =>
    intro i h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have hstep : E * natDist (X (i + 1 + 1)) (X (i + 1)) = O * natDist (X (i + 1)) (X i) :=
      affine_natDist E O C (X i) (X (i + 1)) (X (i + 1)) (X (i + 1 + 1)) h0 h1
    have hih := ih (i + 1) (fun t ht => by
      have := h (t + 1) (by omega)
      have e1 : i + 1 + t + 1 = i + (t + 1) + 1 := by omega
      have e2 : i + 1 + t = i + (t + 1) := by omega
      rw [e1, e2]; exact this)
    have e3 : i + 1 + r + 1 = i + (r + 1) + 1 := by omega
    have e4 : i + 1 + r = i + (r + 1) := by omega
    rw [e3, e4] at hih
    rw [Nat.pow_succ, Nat.pow_succ]
    calc E ^ r * E * natDist (X (i + (r + 1) + 1)) (X (i + (r + 1)))
        = E * (E ^ r * natDist (X (i + (r + 1) + 1)) (X (i + (r + 1)))) := by grind
      _ = E * (O ^ r * natDist (X (i + 1 + 1)) (X (i + 1))) := by rw [hih]
      _ = O ^ r * (E * natDist (X (i + 1 + 1)) (X (i + 1))) := by grind
      _ = O ^ r * (O * natDist (X (i + 1)) (X i)) := by rw [hstep]
      _ = O ^ r * O * natDist (X (i + 1)) (X i) := by grind

/-- If the first `p` parities repeat for `r` further blocks, every block start sees the same
    parities as `x` itself. -/
theorem parity_block_agree (x p r : Nat)
    (h : ∀ k, k < r * p → iterCollatz (k + p) x % 2 = iterCollatz k x % 2) :
    ∀ i, i ≤ r → ∀ j, j < p →
      iterCollatz j (iterCollatz (i * p) x) % 2 = iterCollatz j x % 2 := by
  intro i
  induction i with
  | zero => intro _ j _; simp [iterCollatz]
  | succ i ih =>
    intro hi j hj
    have hprev := ih (by omega) j hj
    rw [← iterCollatz_add] at hprev ⊢
    have hlt : i * p + j < r * p := by
      have : (i + 1) * p ≤ r * p := Nat.mul_le_mul_right p hi
      rw [Nat.succ_mul] at this
      omega
    have hk := h (i * p + j) hlt
    have e : (i + 1) * p + j = i * p + j + p := by rw [Nat.succ_mul]; omega
    rw [e, hk]; exact hprev

/-- **Parity block repetition law.** If the length-`p` parity block at `x` is followed by `r`
    further copies of itself, then `2 ^ (evenSteps p x * r)` divides `|T^p(x) - x|`. -/
theorem parity_block_repetition_dvd (x p r : Nat)
    (h : ∀ k, k < r * p → iterCollatz (k + p) x % 2 = iterCollatz k x % 2) :
    2 ^ (evenSteps p x * r) ∣ natDist (iterCollatz p x) x := by
  have hagree := parity_block_agree x p r h
  have hrec : ∀ t, t ≤ r →
      2 ^ evenSteps p x * iterCollatz ((0 + t + 1) * p) x
        = 3 ^ oddSteps p x * iterCollatz ((0 + t) * p) x + collatzDrift p x := by
    intro t ht
    obtain ⟨he, ho, hc⟩ :=
      counters_eq_of_parity_agree p (iterCollatz (t * p) x) x (hagree t ht)
    have hbs := bohm_sontacchi_identity p (iterCollatz (t * p) x)
    rw [he, ho, hc, ← iterCollatz_add] at hbs
    have e : (0 + t + 1) * p = t * p + p := by rw [Nat.zero_add, Nat.succ_mul]
    rw [e, Nat.zero_add]; exact hbs
  have hmain := affine_recurrence_natDist (2 ^ evenSteps p x) (3 ^ oddSteps p x)
    (collatzDrift p x) (fun i => iterCollatz (i * p) x) r 0 hrec
  simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, iterCollatz] at hmain
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hmain
  exact two_pow_dvd_of_dvd_three_pow_mul _ _ _ ⟨_, hmain.symm⟩

/-- **Logarithmic repetition bound.** Along an orbit that does not close up after `p` steps, a
    parity block can only be repeated `r` times if `2 ^ (e * r) ≤ |T^p(x) - x|`. -/
theorem parity_block_repetition_bound (x p r : Nat)
    (h : ∀ k, k < r * p → iterCollatz (k + p) x % 2 = iterCollatz k x % 2)
    (hne : iterCollatz p x ≠ x) :
    2 ^ (evenSteps p x * r) ≤ natDist (iterCollatz p x) x := by
  apply Nat.le_of_dvd
  · have : natDist (iterCollatz p x) x ≠ 0 :=
      fun h0 => hne ((natDist_eq_zero_iff _ _).mp h0)
    omega
  · exact parity_block_repetition_dvd x p r h

theorem evenSteps_mono (x : Nat) {a b : Nat} (h : a ≤ b) : evenSteps a x ≤ evenSteps b x := by
  induction b with
  | zero => have : a = 0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · rw [heq]; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [evenSteps]
      split <;> omega

theorem evenSteps_two_pos (x : Nat) : 1 ≤ evenSteps 2 x := by
  simp only [evenSteps, iterCollatz, collatzStep]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · simp only [hx, ↓reduceIte]; split <;> omega
  · have hne : x % 2 ≠ 0 := by omega
    have h3 : (3 * x + 1) % 2 = 0 := by omega
    simp only [hne, h3, ↓reduceIte]; omega

/-- A parity block that is immediately repeated contains at least one halving. -/
theorem evenSteps_pos_of_parity_period (x p : Nat) (hp : 1 ≤ p)
    (h0 : iterCollatz p x % 2 = x % 2) : 1 ≤ evenSteps p x := by
  rcases Nat.eq_or_lt_of_le hp with h1 | h2
  · rw [← h1] at h0 ⊢
    simp only [evenSteps, iterCollatz, collatzStep] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · simp only [hx, ↓reduceIte]; omega
    · have hne : x % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h0; omega
  · exact Nat.le_trans (evenSteps_two_pos x) (evenSteps_mono x h2)

/-- **Periodic parity forces a cycle.** If the parity sequence of `x` is purely periodic with
    period `p ≥ 1`, then `x` itself is `p`-periodic. -/
theorem parity_period_forces_cycle (x p : Nat) (hp : 1 ≤ p)
    (h : ∀ k, iterCollatz (k + p) x % 2 = iterCollatz k x % 2) :
    iterCollatz p x = x := by
  apply Classical.byContradiction
  intro hne
  let d := natDist (iterCollatz p x) x
  have hb := parity_block_repetition_bound x p d (fun k _ => h k) hne
  have he : 1 ≤ evenSteps p x :=
    evenSteps_pos_of_parity_period x p hp (by have := h 0; simpa [iterCollatz] using this)
  have hle : d ≤ evenSteps p x * d := by
    have := Nat.mul_le_mul_right d he
    omega
  have h2 : 2 ^ d ≤ 2 ^ (evenSteps p x * d) := Nat.pow_le_pow_right (by omega) hle
  have h3 : d < 2 ^ d := Nat.lt_two_pow_self
  have : 2 ^ (evenSteps p x * d) ≤ d := hb
  omega

/-- The parity sequence of `n` is eventually periodic. -/
def EventuallyPeriodicParity (n : Nat) : Prop :=
  ∃ N p, 1 ≤ p ∧ ∀ k, N ≤ k → iterCollatz (k + p) n % 2 = iterCollatz k n % 2

/-- The orbit of `n` eventually enters a cycle. -/
def EventuallyCyclic (n : Nat) : Prop :=
  ∃ N p, 1 ≤ p ∧ iterCollatz (N + p) n = iterCollatz N n

theorem eventual_parity_period_forces_cycle (n N p : Nat) (hp : 1 ≤ p)
    (h : ∀ k, N ≤ k → iterCollatz (k + p) n % 2 = iterCollatz k n % 2) :
    iterCollatz (N + p) n = iterCollatz N n := by
  rw [iterCollatz_add]
  apply parity_period_forces_cycle (iterCollatz N n) p hp
  intro k
  rw [← iterCollatz_add, ← iterCollatz_add]
  have := h (N + k) (by omega)
  rw [Nat.add_assoc] at this
  exact this

theorem cycle_tail_periodic (n N p : Nat) (h : iterCollatz (N + p) n = iterCollatz N n) :
    ∀ k, N ≤ k → iterCollatz (k + p) n = iterCollatz k n := by
  intro k hk
  have e1 : k + p = (N + p) + (k - N) := by omega
  have e2 : k = N + (k - N) := by omega
  rw [e1, iterCollatz_add, h, ← iterCollatz_add, ← e2]

theorem eventuallyPeriodicParity_iff_eventuallyCyclic (n : Nat) :
    EventuallyPeriodicParity n ↔ EventuallyCyclic n := by
  constructor
  · rintro ⟨N, p, hp, h⟩
    exact ⟨N, p, hp, eventual_parity_period_forces_cycle n N p hp h⟩
  · rintro ⟨N, p, hp, h⟩
    refine ⟨N, p, hp, fun k hk => ?_⟩
    rw [cycle_tail_periodic n N p h k hk]

theorem eventuallyCyclic_iff_bounded (n : Nat) :
    EventuallyCyclic n ↔ ∃ B, ∀ k, iterCollatz k n ≤ B := by
  constructor
  · rintro ⟨N, p, hp, h⟩
    refine ⟨prefixMax n (N + p), ?_⟩
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      rcases Nat.lt_or_ge (N + p) k with hlt | hle
      · have hper := cycle_tail_periodic n N p h (k - p) (by omega)
        have e : k - p + p = k := by omega
        rw [e] at hper
        rw [hper]
        exact ih (k - p) (by omega)
      · exact iterCollatz_le_prefixMax n (N + p) k hle
  · rintro ⟨B, hB⟩
    obtain ⟨i, j, hij, heq⟩ := bounded_seq_repeats B (fun k => iterCollatz k n) hB
    refine ⟨i, j - i, by omega, ?_⟩
    have e : i + (j - i) = j := by omega
    rw [e]; exact heq.symm

/-- **Periodicity Conjecture equivalence.** No orbit diverges iff every parity sequence is
    eventually periodic. -/
theorem noDivergentOrbits_iff_parity_eventually_periodic :
    NoDivergentOrbits ↔ ∀ n, 1 ≤ n → EventuallyPeriodicParity n := by
  constructor
  · intro h n hn
    exact (eventuallyPeriodicParity_iff_eventuallyCyclic n).mpr
      ((eventuallyCyclic_iff_bounded n).mpr (h n hn))
  · intro h n hn
    exact (eventuallyCyclic_iff_bounded n).mp
      ((eventuallyPeriodicParity_iff_eventuallyCyclic n).mp (h n hn))

/-- **Divergent orbits have aperiodic parity.** An unbounded orbit never settles into a periodic
    parity pattern: every candidate period fails arbitrarily late. -/
theorem unbounded_orbit_parity_aperiodic (n : Nat)
    (hunb : ¬ ∃ B, ∀ k, iterCollatz k n ≤ B) (N p : Nat) (hp : 1 ≤ p) :
    ∃ k, N ≤ k ∧ iterCollatz (k + p) n % 2 ≠ iterCollatz k n % 2 := by
  apply Classical.byContradiction
  intro hno
  apply hunb
  apply (eventuallyCyclic_iff_bounded n).mp
  refine ⟨N, p, hp, eventual_parity_period_forces_cycle n N p hp ?_⟩
  intro k hk
  apply Classical.byContradiction
  intro hne
  exact hno ⟨k, hk, hne⟩

/-- An orbit reaches `1` iff its parity sequence is eventually periodic with period `3`. -/
theorem reachesOne_iff_parity_eventually_three_periodic (n : Nat) (hn : 1 ≤ n) :
    CollatzReachesOne n ↔
      ∃ N, ∀ k, N ≤ k → iterCollatz (k + 3) n % 2 = iterCollatz k n % 2 := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hc : iterCollatz (K + 3) n = iterCollatz K n := by
      rw [iterCollatz_add, hK]; rfl
    rw [cycle_tail_periodic n K 3 hc k hk]
  · rintro ⟨N, h⟩
    have hc := eventual_parity_period_forces_cycle n N 3 (by omega) h
    rw [iterCollatz_add] at hc
    have hpos : 1 ≤ iterCollatz N n := iterCollatz_pos N n hn
    rcases unique_positive_three_cycle (iterCollatz N n) hpos hc with hm | hm | hm
    · exact ⟨N + 0, by rw [iterCollatz_add, hm]; rfl⟩
    · exact ⟨N + 1, by rw [iterCollatz_add, hm]; rfl⟩
    · exact ⟨N + 2, by rw [iterCollatz_add, hm]; rfl⟩

/-- **Collatz as a statement about parity sequences.** The Collatz conjecture holds iff every
    positive integer has a parity sequence that is eventually periodic with period `3`. -/
theorem collatz_iff_parity_eventually_three_periodic :
    CollatzConjecture ↔
      ∀ n, 1 ≤ n → ∃ N, ∀ k, N ≤ k → iterCollatz (k + 3) n % 2 = iterCollatz k n % 2 := by
  constructor
  · intro h n hn
    exact (reachesOne_iff_parity_eventually_three_periodic n hn).mp (h n hn)
  · intro h n hn
    exact (reachesOne_iff_parity_eventually_three_periodic n hn).mpr (h n hn)

end CollatzLean
