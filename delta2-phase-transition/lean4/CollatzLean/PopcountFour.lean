import CollatzLean.CarryObstruction

namespace CollatzLean

/-!
# Phase 10A: Universal `k`-Bit Separation Jump & Popcount-4 Cycle Obstruction

1. **Universal `k`-Bit Separation Theorem (`sparse_bits_jump_popcount`):**
   Any odd integer with `k` `1`-bits separated by gaps `≥ 2` (and lowest gap `≥ 3`)
   experiences zero inter-block carries under `3x + 1`, jumping from `s₂(x) = k` to
   `s₂(3x + 1) = 2k - 1` in a single Collatz step.
2. **Global Popcount-4 Cycle Obstruction (`no_nontrivial_cycle_odd_popcount_le_four`):**
   Extends `CarryObstruction` unconditionally across all of `ℕ`: no nontrivial Collatz cycle
   of any period `p ≥ 1` can keep all odd elements within `s₂(x) ≤ 4` (every nontrivial cycle
   must visit an integer with at least five `1`-bits in binary).
-/

/-- Canonical odd integer constructed from a descending list of exponent positions `exps`:
    `sparseSum [a₁, ..., aᵣ] = 2^{a₁} + ... + 2^{aᵣ} + 1`. -/
def sparseSum : List Nat → Nat
  | [] => 1
  | a :: rest => 2 ^ a + sparseSum rest

/-- Bit-separation invariant: consecutive `1`-bits are separated by gap `≥ 2`,
    and the smallest nonzero exponent is `≥ 3`. -/
def WellSeparatedExps : List Nat → Prop
  | [] => True
  | [a] => 3 ≤ a
  | a :: b :: rest => b + 2 ≤ a ∧ WellSeparatedExps (b :: rest)

private theorem popcount_three : popcount 3 = 2 := by
  decide

private theorem popcount_four : popcount 4 = 1 := by
  decide

private theorem popcount_nine : popcount 9 = 2 := by
  decide

private theorem popcount_ten : popcount 10 = 2 := by
  decide

private theorem popcount_sixteen : popcount 16 = 1 := by
  decide

private theorem popcount_twenty_two : popcount 22 = 3 := by
  decide

private theorem popcount_twenty_seven : popcount 27 = 4 := by
  decide

private theorem popcount_fifty_two : popcount 52 = 3 := by
  decide

private theorem sparseSum_core (exps : List Nat) (hsep : WellSeparatedExps exps) :
    (sparseSum exps) % 2 = 1 ∧
    popcount (sparseSum exps) = exps.length + 1 ∧
    popcount (iterCollatz 1 (sparseSum exps)) = 2 * exps.length + 1 ∧
    (∀ a rest, exps = a :: rest → 3 ≤ a ∧ 3 * sparseSum exps + 1 < 2 ^ (a + 2)) := by
  induction exps with
  | nil =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · exact popcount_one
    · have h4 : iterCollatz 1 (sparseSum []) = 4 := rfl
      rw [h4, popcount_four]
      rfl
    · intro a rest heq
      cases heq
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha3 : 3 ≤ a := hsep
      have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hodd : (2 ^ a + 1) % 2 = 1 := by rw [h2a]; omega
      have ha_pow1 : 1 < 2 ^ a := by
        have : 2 ^ 3 ≤ 2 ^ a := two_pow_mono_le ha3
        have h8 : 2 ^ 3 = 8 := rfl
        omega
      have ha_pow4 : 4 < 2 ^ a := by
        have : 2 ^ 3 ≤ 2 ^ a := two_pow_mono_le ha3
        have h8 : 2 ^ 3 = 8 := rfl
        omega
      have hpop : popcount (2 ^ a + 1) = 2 := by
        have hsum : 2 ^ a + 1 = 2 ^ a * 1 + 1 := by omega
        rw [hsum, popcount_add_mul_two_pow a 1 1 ha_pow1, popcount_one]
      have hstep : iterCollatz 1 (2 ^ a + 1) = 2 ^ a * 3 + 4 := by
        simp only [iterCollatz, collatzStep]
        have hne : (2 ^ a + 1) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        omega
      have hstep_pop : popcount (iterCollatz 1 (2 ^ a + 1)) = 3 := by
        rw [hstep, popcount_add_mul_two_pow a 3 4 ha_pow4]
        have h3 : popcount 3 = 2 := by decide
        have h4 : popcount 4 = 1 := by decide
        rw [h3, h4]
      have hlt : 3 * (2 ^ a + 1) + 1 < 2 ^ (a + 2) := by
        have h4a : 2 ^ (a + 2) = 4 * 2 ^ a := by
          rw [Nat.pow_add, Nat.mul_comm]
        omega
      refine ⟨hodd, hpop, hstep_pop, ?_⟩
      intro a' rest' heq
      cases heq
      exact ⟨ha3, hlt⟩
    | cons b rest' =>
      have hab : b + 2 ≤ a := hsep.1
      have hsep_rest : WellSeparatedExps (b :: rest') := hsep.2
      obtain ⟨hrest_odd, hrest_pop, hrest_step, hrest_bd⟩ := ih hsep_rest
      obtain ⟨hb3, hrest_lt⟩ := hrest_bd b rest' rfl
      have hlt_pow_a : 3 * sparseSum (b :: rest') + 1 < 2 ^ a := by
        have hmono : 2 ^ (b + 2) ≤ 2 ^ a := two_pow_mono_le hab
        omega
      have hrest_lt_a : sparseSum (b :: rest') < 2 ^ a := by omega
      have ha3 : 3 ≤ a := by omega
      have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hodd : (2 ^ a + sparseSum (b :: rest')) % 2 = 1 := by
        rw [h2a]
        omega
      have hpop : popcount (2 ^ a + sparseSum (b :: rest')) = (b :: rest').length + 2 := by
        have hsum : 2 ^ a + sparseSum (b :: rest') = 2 ^ a * 1 + sparseSum (b :: rest') := by omega
        rw [hsum, popcount_add_mul_two_pow a 1 (sparseSum (b :: rest')) hrest_lt_a,
            popcount_one, hrest_pop]
        omega
      have hstep : iterCollatz 1 (2 ^ a + sparseSum (b :: rest')) =
          2 ^ a * 3 + (3 * sparseSum (b :: rest') + 1) := by
        simp only [iterCollatz, collatzStep]
        have hne : (2 ^ a + sparseSum (b :: rest')) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        omega
      have hrest_step_eq : iterCollatz 1 (sparseSum (b :: rest')) = 3 * sparseSum (b :: rest') + 1 := by
        simp only [iterCollatz, collatzStep]
        have hne : (sparseSum (b :: rest')) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
      have hstep_pop :
          popcount (iterCollatz 1 (2 ^ a + sparseSum (b :: rest'))) =
            2 * ((b :: rest').length + 1) + 1 := by
        rw [hstep, popcount_add_mul_two_pow a 3 (3 * sparseSum (b :: rest') + 1) hlt_pow_a]
        have h3 : popcount 3 = 2 := by decide
        rw [h3, ← hrest_step_eq, hrest_step]
        simp only [List.length_cons]
        omega
      have hlt_top : 3 * (2 ^ a + sparseSum (b :: rest')) + 1 < 2 ^ (a + 2) := by
        have h4a : 2 ^ (a + 2) = 4 * 2 ^ a := by
          rw [Nat.pow_add, Nat.mul_comm]
        omega
      refine ⟨hodd, hpop, hstep_pop, ?_⟩
      intro a' rest'' heq
      cases heq
      exact ⟨ha3, hlt_top⟩

/-- Universal `k`-Bit Separation Jump Theorem:
    any well-separated odd integer `sparseSum exps` (`k = exps.length + 1` `1`-bits)
    jumps to `popcount = 2k - 1` (`= 2 * exps.length + 1`) in a single Collatz step. -/
theorem sparse_bits_jump_popcount (exps : List Nat) (hsep : WellSeparatedExps exps) :
    (sparseSum exps) % 2 = 1 ∧
    popcount (sparseSum exps) = exps.length + 1 ∧
    popcount (iterCollatz 1 (sparseSum exps)) = 2 * exps.length + 1 := by
  obtain ⟨h1, h2, h3, _⟩ := sparseSum_core exps hsep
  exact ⟨h1, h2, h3⟩

/-- Fuel-bounded convergence checker used to close small exceptional base cases cleanly. -/
def reachesOneIn : Nat → Nat → Bool
  | 0, x => x == 1
  | fuel + 1, x => if x == 1 then true else reachesOneIn fuel (collatzStep x)

theorem reachesOneIn_sound (fuel x : Nat) (h : reachesOneIn fuel x = true) :
    CollatzReachesOne x := by
  induction fuel generalizing x with
  | zero =>
    simp only [reachesOneIn, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ fuel ih =>
    simp only [reachesOneIn] at h
    split at h
    · rename_i h1
      simp only [beq_iff_eq] at h1
      exact ⟨0, h1⟩
    · obtain ⟨k, hk⟩ := ih (collatzStep x) h
      exact ⟨k + 1, hk⟩

theorem popcount_eq_three_iff (n : Nat) (h : popcount n = 3) :
    ∃ a b c, c < b ∧ b < a ∧ n = 2 ^ a + 2 ^ b + 2 ^ c := by
  refine Nat.strongRecOn
    (motive := fun x => popcount x = 3 → ∃ a b c, c < b ∧ b < a ∧ x = 2 ^ a + 2 ^ b + 2 ^ c) n ?_ h
  intro x ih hx
  cases x with
  | zero =>
    rw [popcount_zero] at hx
    omega
  | succ x' =>
    rcases Nat.mod_two_eq_zero_or_one (x' + 1) with _ | _
    · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) := by omega
      have hx' : popcount ((x' + 1) / 2) = 3 := by
        rw [hdiv, popcount_mul_two] at hx
        exact hx
      obtain ⟨a, b, c, hcb, hba, habc⟩ := ih ((x' + 1) / 2) (by omega) hx'
      refine ⟨a + 1, b + 1, c + 1, by omega, by omega, ?_⟩
      rw [hdiv, habc, Nat.mul_add, Nat.mul_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
          Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2, Nat.mul_comm (2 ^ c) 2]
    · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) + 1 := by omega
      have hx' : popcount ((x' + 1) / 2) = 2 := by
        rw [hdiv, popcount_two_mul_add_one] at hx
        omega
      obtain ⟨a, b, hba, hab⟩ := popcount_eq_two_iff ((x' + 1) / 2) hx'
      refine ⟨a + 1, b + 1, 0, by omega, by omega, ?_⟩
      rw [hdiv, hab, Nat.mul_add, Nat.pow_succ, Nat.pow_succ,
          Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2, Nat.pow_zero]

theorem popcount_eq_four_odd (n : Nat) (hodd : n % 2 = 1) (hp : popcount n = 4) :
    ∃ a b c, 1 ≤ c ∧ c < b ∧ b < a ∧ n = 2 ^ a + 2 ^ b + 2 ^ c + 1 := by
  have hdiv : n = 2 * (n / 2) + 1 := by omega
  have hp' : popcount (n / 2) = 3 := by
    rw [hdiv, popcount_two_mul_add_one] at hp
    omega
  obtain ⟨a, b, c, hcb, hba, habc⟩ := popcount_eq_three_iff (n / 2) hp'
  refine ⟨a + 1, b + 1, c + 1, by omega, by omega, by omega, ?_⟩
  rw [hdiv, habc, Nat.mul_add, Nat.mul_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
      Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2, Nat.mul_comm (2 ^ c) 2]

/-- Reusable helper for `c = 2` adjacent high bits:
    `2^(b+1) + 2^b + 5` (`7 ≤ b`) hits `popcount = 5` in `6` steps. -/
private theorem c2_adj_top_jumps_to_five (b : Nat) (hb : 7 ≤ b) :
    popcount (iterCollatz 6 (2 ^ (b + 1) + 2 ^ b + 5)) = 5 := by
  have hstep5 : iterCollatz 5 (2 ^ (b + 1) + 2 ^ b + 5) = 2 ^ (b - 1) + 2 ^ (b - 4) + 1 := by
    have h2b : 2 ^ b = 2 ^ (b - 4) * 16 := by
      have hb_eq : b = (b - 4) + 4 := by omega
      calc
        2 ^ b = 2 ^ ((b - 4) + 4) := by rw [← hb_eq]
        _ = 2 ^ (b - 4) * 2 ^ 4 := Nat.pow_add 2 (b - 4) 4
        _ = 2 ^ (b - 4) * 16 := rfl
    have h2b1 : 2 ^ (b + 1) = 2 ^ (b - 4) * 32 := by
      rw [Nat.pow_succ, h2b]; omega
    have h2bm1 : 2 ^ (b - 1) = 2 ^ (b - 4) * 8 := by
      have hbm : b - 1 = (b - 4) + 3 := by omega
      calc
        2 ^ (b - 1) = 2 ^ ((b - 4) + 3) := by rw [← hbm]
        _ = 2 ^ (b - 4) * 2 ^ 3 := Nat.pow_add 2 (b - 4) 3
        _ = 2 ^ (b - 4) * 8 := rfl
    have h1 : collatzStep (2 ^ (b + 1) + 2 ^ b + 5) = 2 ^ (b - 4) * 144 + 16 := by
      unfold collatzStep; rw [h2b1, h2b]; split <;> omega
    have h2 : collatzStep (2 ^ (b - 4) * 144 + 16) = 2 ^ (b - 4) * 72 + 8 := by
      unfold collatzStep; split <;> omega
    have h3 : collatzStep (2 ^ (b - 4) * 72 + 8) = 2 ^ (b - 4) * 36 + 4 := by
      unfold collatzStep; split <;> omega
    have h4 : collatzStep (2 ^ (b - 4) * 36 + 4) = 2 ^ (b - 4) * 18 + 2 := by
      unfold collatzStep; split <;> omega
    have h5 : collatzStep (2 ^ (b - 4) * 18 + 2) = 2 ^ (b - 4) * 9 + 1 := by
      unfold collatzStep; split <;> omega
    simp only [iterCollatz, h1, h2, h3, h4, h5]
    rw [h2bm1]; omega
  rw [show (6 : Nat) = 5 + 1 from rfl, iterCollatz_add, hstep5]
  exact well_separated_jumps_to_five (b - 1) (b - 4) (by omega) (by omega)

/-- Every odd integer `x` with `s₂(x) ≤ 4` either reaches `1`
    or escapes to `s₂(iterCollatz k x) ≥ 5`. -/
theorem odd_popcount_le_four_escapes_or_reaches_one (x : Nat) (hodd : x % 2 = 1)
    (hp : popcount x ≤ 4) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 5 ≤ popcount (iterCollatz k x)) := by
  match hpx : popcount x with
  | 0 =>
    have := (popcount_eq_zero_iff x).mp hpx
    omega
  | 1 =>
    obtain ⟨a, ha⟩ := (popcount_eq_one_iff x).mp hpx
    cases a with
    | zero => exact Or.inl ⟨0, by rw [ha]; rfl⟩
    | succ a' => rw [ha, Nat.pow_succ] at hodd; omega
  | 2 =>
    obtain ⟨a, _ha1, hxa⟩ := popcount_eq_two_odd x hodd hpx
    match a with
    | 0 => omega
    | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | 4 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | 5 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | 6 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxa]; decide))
    | a' + 7 =>
      right
      refine ⟨7, ?_⟩
      have hstep3 : iterCollatz 3 (2 ^ (a' + 7) + 1) = 2 ^ ((a' + 5) + 1) + 2 ^ (a' + 5) + 1 := by
        have h2a : 2 ^ (a' + 7) = 2 ^ (a' + 5) * 4 := by
          rw [show a' + 7 = (a' + 5) + 2 from by omega, Nat.pow_add]
        have h2a6 : 2 ^ ((a' + 5) + 1) = 2 ^ (a' + 5) * 2 := by rw [Nat.pow_succ]
        have h1 : collatzStep (2 ^ (a' + 7) + 1) = 2 ^ (a' + 5) * 12 + 4 := by
          unfold collatzStep; rw [h2a]; split <;> omega
        have h2 : collatzStep (2 ^ (a' + 5) * 12 + 4) = 2 ^ (a' + 5) * 6 + 2 := by
          unfold collatzStep; split <;> omega
        have h3 : collatzStep (2 ^ (a' + 5) * 6 + 2) = 2 ^ (a' + 5) * 3 + 1 := by
          unfold collatzStep; split <;> omega
        simp only [iterCollatz, h1, h2, h3]
        rw [h2a6]; omega
      rw [hxa, show (7 : Nat) = 3 + 4 from rfl, iterCollatz_add, hstep3]
      have h5 := adjacent_top_jumps_to_five (a' + 5) (by omega)
      omega
  | 3 =>
    obtain ⟨a, b, _hb1, _hba, hxab⟩ := popcount_eq_three_odd x hodd hpx
    match b with
    | 0 => omega
    | 1 =>
      match a with
      | 0 | 1 => omega
      | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 4 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 5 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 6 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 7 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | a' + 8 =>
        right
        refine ⟨8, ?_⟩
        have hstep2 : iterCollatz 2 (2 ^ (a' + 8) + 2 ^ 1 + 1) =
            2 ^ ((a' + 7) + 1) + 2 ^ (a' + 7) + 5 := by
          have h2a : 2 ^ (a' + 8) = 2 ^ (a' + 7) * 2 := by rw [Nat.pow_succ]
          have h1 : collatzStep (2 ^ (a' + 8) + 2 ^ 1 + 1) = 2 ^ (a' + 7) * 6 + 10 := by
            unfold collatzStep; rw [h2a]; split <;> omega
          have h2 : collatzStep (2 ^ (a' + 7) * 6 + 10) = 2 ^ (a' + 7) * 3 + 5 := by
            unfold collatzStep; split <;> omega
          have h2a' : 2 ^ ((a' + 7) + 1) = 2 ^ (a' + 7) * 2 := by rw [Nat.pow_succ]
          simp only [iterCollatz, h1, h2]
          rw [h2a']; omega
        rw [hxab, show (8 : Nat) = 2 + 6 from rfl, iterCollatz_add, hstep2]
        have h5 := c2_adj_top_jumps_to_five (a' + 7) (by omega)
        omega
    | 2 =>
      match a with
      | 0 | 1 | 2 => omega
      | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 4 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 5 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 6 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 7 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | 8 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
      | a' + 9 =>
        right
        refine ⟨9, ?_⟩
        have hstep5 :
            iterCollatz 5 (2 ^ (a' + 9) + 2 ^ 2 + 1) = 2 ^ ((a' + 5) + 1) + 2 ^ (a' + 5) + 1 := by
          have h2a : 2 ^ (a' + 9) = 2 ^ (a' + 5) * 16 := by
            rw [show a' + 9 = (a' + 5) + 4 from by omega, Nat.pow_add]
          have h2a6 : 2 ^ ((a' + 5) + 1) = 2 ^ (a' + 5) * 2 := by rw [Nat.pow_succ]
          have h1 : collatzStep (2 ^ (a' + 9) + 2 ^ 2 + 1) = 2 ^ (a' + 5) * 48 + 16 := by
            unfold collatzStep; rw [h2a]; split <;> omega
          have h2 : collatzStep (2 ^ (a' + 5) * 48 + 16) = 2 ^ (a' + 5) * 24 + 8 := by
            unfold collatzStep; split <;> omega
          have h3 : collatzStep (2 ^ (a' + 5) * 24 + 8) = 2 ^ (a' + 5) * 12 + 4 := by
            unfold collatzStep; split <;> omega
          have h4 : collatzStep (2 ^ (a' + 5) * 12 + 4) = 2 ^ (a' + 5) * 6 + 2 := by
            unfold collatzStep; split <;> omega
          have h5 : collatzStep (2 ^ (a' + 5) * 6 + 2) = 2 ^ (a' + 5) * 3 + 1 := by
            unfold collatzStep; split <;> omega
          simp only [iterCollatz, h1, h2, h3, h4, h5]
          rw [h2a6]; omega
        rw [hxab, show (9 : Nat) = 5 + 4 from rfl, iterCollatz_add, hstep5]
        have h5 := adjacent_top_jumps_to_five (a' + 5) (by omega)
        omega
    | b' + 3 =>
      rcases Nat.eq_or_lt_of_le (show b' + 3 + 1 ≤ a by omega) with ha_eq | _ha_gt
      · subst ha_eq
        match b' with
        | 0 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
        | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxab]; decide))
        | b'' + 2 =>
          right
          refine ⟨4, ?_⟩
          rw [hxab]
          have h5 := adjacent_top_jumps_to_five (b'' + 2 + 3) (by omega)
          omega
      · right
        refine ⟨1, ?_⟩
        rw [hxab]
        have h5 := well_separated_jumps_to_five a (b' + 3) (by omega) (by omega)
        omega
  | 4 =>
    obtain ⟨a, b, c, _hc1, _hcb, _hba, hxabc⟩ := popcount_eq_four_odd x hodd hpx
    match c with
    | 0 => omega
    | 1 =>
      match h_d1 : b - 1 with
      | 0 => omega
      | 1 =>
        have hb2 : b = 2 := by omega
        match h_d2 : a - 2 with
        | 0 => omega
        | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb2, show a = 3 by omega]; decide))
        | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb2, show a = 4 by omega]; decide))
        | _ + 3 =>
          right
          refine ⟨1, ?_⟩
          have ha5 : 5 ≤ a := by omega
          have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have hstep1 : iterCollatz 1 (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ a * 3 + 22 := by
            simp only [iterCollatz, collatzStep]
            have hne : (2 ^ a + 2 ^ b + 2 ^ 1 + 1) % 2 ≠ 0 := by rw [hb2, h2a]; omega
            simp only [hne, ↓reduceIte]
            rw [hb2]; omega
          have hr : 22 < 2 ^ a := by
            have : 2 ^ 5 ≤ 2 ^ a := two_pow_mono_le ha5
            have h32 : 2 ^ 5 = 32 := rfl
            omega
          rw [hxabc, hstep1, popcount_add_mul_two_pow a 3 22 hr, popcount_three, popcount_twenty_two]
          omega
      | 2 =>
        have hb3 : b = 3 := by omega
        match h_d2 : a - 3 with
        | 0 => omega
        | 1 =>
          right
          refine ⟨3, ?_⟩
          have ha4 : a = 4 := by omega
          rw [hxabc, hb3, ha4]
          decide
        | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 5 by omega]; decide))
        | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 6 by omega]; decide))
        | _ + 4 =>
          right
          refine ⟨3, ?_⟩
          have ha7 : 7 ≤ a := by omega
          have h2a1 : 2 ^ (a - 1) = 2 ^ (a - 2) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have hstep3 : iterCollatz 3 (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ (a - 1) * 9 + 52 := by
            have h1 : collatzStep (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ (a - 1) * 6 + 34 := by
              unfold collatzStep; rw [hb3, h2a]; split <;> omega
            have h2 : collatzStep (2 ^ (a - 1) * 6 + 34) = 2 ^ (a - 1) * 3 + 17 := by
              unfold collatzStep; split <;> omega
            have h3 : collatzStep (2 ^ (a - 1) * 3 + 17) = 2 ^ (a - 1) * 9 + 52 := by
              unfold collatzStep; rw [h2a1]; split <;> omega
            simp only [iterCollatz, h1, h2, h3]
          have hr : 52 < 2 ^ (a - 1) := by
            have : 2 ^ 6 ≤ 2 ^ (a - 1) := two_pow_mono_le (by omega)
            have h64 : 2 ^ 6 = 64 := rfl
            omega
          rw [hxabc, hstep3, popcount_add_mul_two_pow (a - 1) 9 52 hr, popcount_nine, popcount_fifty_two]
          omega
      | d1' + 3 =>
        have hb4 : 4 ≤ b := by omega
        match h_d2 : a - b with
        | 0 => omega
        | 1 =>
          have ha_eq : a = b + 1 := by omega
          match h_d1' : d1' with
          | 0 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, show b = 4 by omega]; decide))
          | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, show b = 5 by omega]; decide))
          | _ + 2 =>
            right
            refine ⟨3, ?_⟩
            have hb6 : 6 ≤ b := by omega
            have h2b1 : 2 ^ (b - 1) = 2 ^ (b - 2) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
            have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
            have h2a : 2 ^ a = 2 ^ (b - 1) * 4 := by
              rw [ha_eq, Nat.pow_succ, h2b]; omega
            have hstep3 : iterCollatz 3 (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ (b - 1) * 27 + 16 := by
              have h1 : collatzStep (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ (b - 1) * 18 + 10 := by
                unfold collatzStep; rw [h2a, h2b]; split <;> omega
              have h2 : collatzStep (2 ^ (b - 1) * 18 + 10) = 2 ^ (b - 1) * 9 + 5 := by
                unfold collatzStep; split <;> omega
              have h3 : collatzStep (2 ^ (b - 1) * 9 + 5) = 2 ^ (b - 1) * 27 + 16 := by
                unfold collatzStep; rw [h2b1]; split <;> omega
              simp only [iterCollatz, h1, h2, h3]
            have hr : 16 < 2 ^ (b - 1) := by
              have : 2 ^ 5 ≤ 2 ^ (b - 1) := two_pow_mono_le (by omega)
              have h32 : 2 ^ 5 = 32 := rfl
              omega
            rw [hxabc, hstep3, popcount_add_mul_two_pow (b - 1) 27 16 hr,
                popcount_twenty_seven, popcount_sixteen]
            omega
        | _ + 2 =>
          right
          refine ⟨1, ?_⟩
          have hab2 : b + 2 ≤ a := by omega
          have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have hstep1 : iterCollatz 1 (2 ^ a + 2 ^ b + 2 ^ 1 + 1) = 2 ^ a * 3 + (2 ^ b * 3 + 10) := by
            simp only [iterCollatz, collatzStep]
            have hne : (2 ^ a + 2 ^ b + 2 ^ 1 + 1) % 2 ≠ 0 := by rw [h2a, h2b]; omega
            simp only [hne, ↓reduceIte]
            omega
          have hr1 : 10 < 2 ^ b := by
            have : 2 ^ 4 ≤ 2 ^ b := two_pow_mono_le hb4
            have h16 : 2 ^ 4 = 16 := rfl
            omega
          have hr2 : 2 ^ b * 3 + 10 < 2 ^ a := by
            have hle : 2 ^ (b + 2) ≤ 2 ^ a := two_pow_mono_le hab2
            have h4 : 2 ^ (b + 2) = 2 ^ b * 4 := by rw [Nat.pow_add]
            omega
          rw [hxabc, hstep1, popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 10) hr2,
              popcount_add_mul_two_pow b 3 10 hr1, popcount_three, popcount_ten]
          omega
    | 2 =>
      match h_d1 : b - 2 with
      | 0 => omega
      | 1 =>
        have hb3 : b = 3 := by omega
        match h_d2 : a - 3 with
        | 0 => omega
        | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 4 by omega]; decide))
        | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 5 by omega]; decide))
        | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 6 by omega]; decide))
        | 4 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 7 by omega]; decide))
        | 5 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 8 by omega]; decide))
        | 6 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb3, show a = 9 by omega]; decide))
        | _ + 7 =>
          right
          refine ⟨10, ?_⟩
          have ha10 : 10 ≤ a := by omega
          have hstep4 : iterCollatz 4 (2 ^ a + 2 ^ b + 2 ^ 2 + 1) =
              2 ^ ((a - 3) + 1) + 2 ^ (a - 3) + 5 := by
            have h2a : 2 ^ a = 2 ^ (a - 3) * 8 := by
              have ha_eq : a = (a - 3) + 3 := by omega
              calc
                2 ^ a = 2 ^ ((a - 3) + 3) := by rw [← ha_eq]
                _ = 2 ^ (a - 3) * 2 ^ 3 := Nat.pow_add 2 (a - 3) 3
                _ = 2 ^ (a - 3) * 8 := rfl
            have h2a2 : 2 ^ ((a - 3) + 1) = 2 ^ (a - 3) * 2 := by rw [Nat.pow_succ]
            have h1 : collatzStep (2 ^ a + 2 ^ b + 2 ^ 2 + 1) = 2 ^ (a - 3) * 24 + 40 := by
              unfold collatzStep; rw [hb3, h2a]; split <;> omega
            have h2 : collatzStep (2 ^ (a - 3) * 24 + 40) = 2 ^ (a - 3) * 12 + 20 := by
              unfold collatzStep; split <;> omega
            have h3 : collatzStep (2 ^ (a - 3) * 12 + 20) = 2 ^ (a - 3) * 6 + 10 := by
              unfold collatzStep; split <;> omega
            have h4 : collatzStep (2 ^ (a - 3) * 6 + 10) = 2 ^ (a - 3) * 3 + 5 := by
              unfold collatzStep; split <;> omega
            simp only [iterCollatz, h1, h2, h3, h4]
            rw [h2a2]; omega
          rw [hxabc, show (10 : Nat) = 4 + 6 from rfl, iterCollatz_add, hstep4]
          have h5 := c2_adj_top_jumps_to_five (a - 3) (by omega)
          omega
      | 2 =>
        have hb4 : b = 4 := by omega
        match h_d2 : a - 4 with
        | 0 => omega
        | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 5 by omega]; decide))
        | 2 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 6 by omega]; decide))
        | 3 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 7 by omega]; decide))
        | 4 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 8 by omega]; decide))
        | 5 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 9 by omega]; decide))
        | 6 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, hb4, show a = 10 by omega]; decide))
        | _ + 7 =>
          right
          refine ⟨11, ?_⟩
          have ha11 : 11 ≤ a := by omega
          have hstep7 : iterCollatz 7 (2 ^ a + 2 ^ b + 2 ^ 2 + 1) =
              2 ^ ((a - 6) + 1) + 2 ^ (a - 6) + 1 := by
            have h2a : 2 ^ a = 2 ^ (a - 6) * 64 := by
              have ha_eq : a = (a - 6) + 6 := by omega
              calc
                2 ^ a = 2 ^ ((a - 6) + 6) := by rw [← ha_eq]
                _ = 2 ^ (a - 6) * 2 ^ 6 := Nat.pow_add 2 (a - 6) 6
                _ = 2 ^ (a - 6) * 64 := rfl
            have h2a5 : 2 ^ ((a - 6) + 1) = 2 ^ (a - 6) * 2 := by rw [Nat.pow_succ]
            have h1 : collatzStep (2 ^ a + 2 ^ b + 2 ^ 2 + 1) = 2 ^ (a - 6) * 192 + 64 := by
              unfold collatzStep; rw [hb4, h2a]; split <;> omega
            have h2 : collatzStep (2 ^ (a - 6) * 192 + 64) = 2 ^ (a - 6) * 96 + 32 := by
              unfold collatzStep; split <;> omega
            have h3 : collatzStep (2 ^ (a - 6) * 96 + 32) = 2 ^ (a - 6) * 48 + 16 := by
              unfold collatzStep; split <;> omega
            have h4 : collatzStep (2 ^ (a - 6) * 48 + 16) = 2 ^ (a - 6) * 24 + 8 := by
              unfold collatzStep; split <;> omega
            have h5 : collatzStep (2 ^ (a - 6) * 24 + 8) = 2 ^ (a - 6) * 12 + 4 := by
              unfold collatzStep; split <;> omega
            have h6 : collatzStep (2 ^ (a - 6) * 12 + 4) = 2 ^ (a - 6) * 6 + 2 := by
              unfold collatzStep; split <;> omega
            have h7 : collatzStep (2 ^ (a - 6) * 6 + 2) = 2 ^ (a - 6) * 3 + 1 := by
              unfold collatzStep; split <;> omega
            simp only [iterCollatz, h1, h2, h3, h4, h5, h6, h7]
            rw [h2a5]; omega
          rw [hxabc, show (11 : Nat) = 7 + 4 from rfl, iterCollatz_add, hstep7]
          have h5 := adjacent_top_jumps_to_five (a - 6) (by omega)
          omega
      | d1' + 3 =>
        have hb5 : 5 ≤ b := by omega
        match h_d2 : a - b with
        | 0 => omega
        | 1 =>
          have ha_eq : a = b + 1 := by omega
          match h_d1' : d1' with
          | 0 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, show b = 5 by omega]; decide))
          | 1 => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, show b = 6 by omega]; decide))
          | _ + 2 =>
            right
            refine ⟨6, ?_⟩
            have hb7 : 7 ≤ b := by omega
            have h5eq : 2 ^ a + 2 ^ b + 2 ^ 2 + 1 = 2 ^ (b + 1) + 2 ^ b + 5 := by
              rw [ha_eq]
            rw [hxabc, h5eq]
            have h5 := c2_adj_top_jumps_to_five b hb7
            omega
        | _ + 2 =>
          right
          refine ⟨1, ?_⟩
          have hab2 : b + 2 ≤ a := by omega
          have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have hstep1 : iterCollatz 1 (2 ^ a + 2 ^ b + 2 ^ 2 + 1) = 2 ^ a * 3 + (2 ^ b * 3 + 16) := by
            simp only [iterCollatz, collatzStep]
            have hne : (2 ^ a + 2 ^ b + 2 ^ 2 + 1) % 2 ≠ 0 := by rw [h2a, h2b]; omega
            simp only [hne, ↓reduceIte]
            omega
          have hr1 : 16 < 2 ^ b := by
            have : 2 ^ 5 ≤ 2 ^ b := two_pow_mono_le hb5
            have h32 : 2 ^ 5 = 32 := rfl
            omega
          have hr2 : 2 ^ b * 3 + 16 < 2 ^ a := by
            have hle : 2 ^ (b + 2) ≤ 2 ^ a := two_pow_mono_le hab2
            have h4 : 2 ^ (b + 2) = 2 ^ b * 4 := by rw [Nat.pow_add]
            omega
          rw [hxabc, hstep1, popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 16) hr2,
              popcount_add_mul_two_pow b 3 16 hr1, popcount_three, popcount_sixteen]
          omega
    | c' + 3 =>
      have hc3 : 3 ≤ c' + 3 := by omega
      match h_d1 : b - (c' + 3) with
      | 0 => omega
      | 1 =>
        have hb_eq : b = c' + 4 := by omega
        match h_d2 : a - b with
        | 0 => omega
        | 1 =>
          have ha_eq : a = c' + 5 := by omega
          cases c' with
          | zero => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, hb_eq]; decide))
          | succ c1 =>
            cases c1 with
            | zero => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, hb_eq]; decide))
            | succ c'' =>
              right
              refine ⟨4, ?_⟩
              have hstep3 : iterCollatz 3 x = sparseSum [c'' + 7, c'' + 5, c'' + 3] := by
                have h2c : 2 ^ (c'' + 2 + 3) = 2 ^ (c'' + 3) * 4 := by
                  rw [show (c'' + 2 + 3) = (c'' + 3) + 2 from by omega, Nat.pow_add]
                have h2b : 2 ^ b = 2 ^ (c'' + 3) * 8 := by
                  rw [hb_eq, show (c'' + 1 + 1 + 4) = (c'' + 3) + 3 from by omega, Nat.pow_add]
                have h2a : 2 ^ a = 2 ^ (c'' + 3) * 16 := by
                  rw [ha_eq, show (c'' + 1 + 1 + 5) = (c'' + 3) + 4 from by omega, Nat.pow_add]
                have h2c7 : 2 ^ (c'' + 7) = 2 ^ (c'' + 3) * 16 := by
                  rw [show (c'' + 7) = (c'' + 3) + 4 from by omega, Nat.pow_add]
                have h2c5 : 2 ^ (c'' + 5) = 2 ^ (c'' + 3) * 4 := by
                  rw [show (c'' + 5) = (c'' + 3) + 2 from by omega, Nat.pow_add]
                have h1 : collatzStep x = 2 ^ (c'' + 3) * 84 + 4 := by
                  rw [hxabc]; unfold collatzStep; rw [h2a, h2b, h2c]; split <;> omega
                have h2 : collatzStep (2 ^ (c'' + 3) * 84 + 4) = 2 ^ (c'' + 3) * 42 + 2 := by
                  unfold collatzStep; split <;> omega
                have h3 : collatzStep (2 ^ (c'' + 3) * 42 + 2) = 2 ^ (c'' + 3) * 21 + 1 := by
                  unfold collatzStep; split <;> omega
                simp only [iterCollatz, h1, h2, h3, sparseSum]
                rw [h2c7, h2c5]
                omega
              have hsep : WellSeparatedExps [c'' + 7, c'' + 5, c'' + 3] := by
                simp only [WellSeparatedExps]
                omega
              rw [show (4 : Nat) = 3 + 1 from rfl, iterCollatz_add, hstep3]
              have ⟨_, _, hpop7⟩ := sparse_bits_jump_popcount [c'' + 7, c'' + 5, c'' + 3] hsep
              simp only [List.length_cons, List.length_nil] at hpop7
              omega
        | 2 =>
          have ha_eq : a = c' + 6 := by omega
          cases c' with
          | zero => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, hb_eq]; decide))
          | succ c1 =>
            cases c1 with
            | zero => exact Or.inl (reachesOneIn_sound 50 _ (by rw [hxabc, ha_eq, hb_eq]; decide))
            | succ c'' =>
              right
              refine ⟨4, ?_⟩
              have hstep3 : iterCollatz 3 x = 2 ^ (c'' + 8) + 2 ^ (c'' + 3) + 1 := by
                have h2c : 2 ^ (c'' + 2 + 3) = 2 ^ (c'' + 3) * 4 := by
                  rw [show (c'' + 2 + 3) = (c'' + 3) + 2 from by omega, Nat.pow_add]
                have h2b : 2 ^ b = 2 ^ (c'' + 3) * 8 := by
                  rw [hb_eq, show (c'' + 1 + 1 + 4) = (c'' + 3) + 3 from by omega, Nat.pow_add]
                have h2a : 2 ^ a = 2 ^ (c'' + 3) * 32 := by
                  rw [ha_eq, show (c'' + 1 + 1 + 6) = (c'' + 3) + 5 from by omega, Nat.pow_add]
                have h2c8 : 2 ^ (c'' + 8) = 2 ^ (c'' + 3) * 32 := by
                  rw [show (c'' + 8) = (c'' + 3) + 5 from by omega, Nat.pow_add]
                have h1 : collatzStep x = 2 ^ (c'' + 3) * 132 + 4 := by
                  rw [hxabc]; unfold collatzStep; rw [h2a, h2b, h2c]; split <;> omega
                have h2 : collatzStep (2 ^ (c'' + 3) * 132 + 4) = 2 ^ (c'' + 3) * 66 + 2 := by
                  unfold collatzStep; split <;> omega
                have h3 : collatzStep (2 ^ (c'' + 3) * 66 + 2) = 2 ^ (c'' + 3) * 33 + 1 := by
                  unfold collatzStep; split <;> omega
                simp only [iterCollatz, h1, h2, h3]
                rw [h2c8]
                omega
              rw [show (4 : Nat) = 3 + 1 from rfl, iterCollatz_add, hstep3]
              have h5 := well_separated_jumps_to_five (c'' + 8) (c'' + 3) (by omega) (by omega)
              omega
        | _ + 3 =>
          right
          refine ⟨1, ?_⟩
          have ha_gt : (c' + 3) + 4 ≤ a := by omega
          have h2c : 2 ^ (c' + 3) = 2 ^ (c' + 2) * 2 := by rw [← Nat.pow_succ]
          have h2b : 2 ^ b = 2 ^ (c' + 3) * 2 := by rw [hb_eq, ← Nat.pow_succ]
          have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have hstep1 : iterCollatz 1 (2 ^ a + 2 ^ b + 2 ^ (c' + 3) + 1) =
              2 ^ a * 3 + (2 ^ (c' + 3) * 9 + 4) := by
            simp only [iterCollatz, collatzStep]
            have hne : (2 ^ a + 2 ^ b + 2 ^ (c' + 3) + 1) % 2 ≠ 0 := by rw [h2a, h2b, h2c]; omega
            simp only [hne, ↓reduceIte]
            omega
          have hr1 : 4 < 2 ^ (c' + 3) := by
            have : 2 ^ 3 ≤ 2 ^ (c' + 3) := two_pow_mono_le hc3
            have h8 : 2 ^ 3 = 8 := rfl
            omega
          have hr2 : 2 ^ (c' + 3) * 9 + 4 < 2 ^ a := by
            have hle : 2 ^ ((c' + 3) + 4) ≤ 2 ^ a := two_pow_mono_le ha_gt
            have h16 : 2 ^ ((c' + 3) + 4) = 2 ^ (c' + 3) * 16 := by rw [Nat.pow_add]
            omega
          rw [hxabc, hstep1, popcount_add_mul_two_pow a 3 (2 ^ (c' + 3) * 9 + 4) hr2,
              popcount_add_mul_two_pow (c' + 3) 9 4 hr1, popcount_three, popcount_nine, popcount_four]
          omega
      | _ + 2 =>
        have hbc : (c' + 3) + 2 ≤ b := by omega
        match h_d2 : a - b with
        | 0 => omega
        | 1 =>
          right
          refine ⟨1, ?_⟩
          have ha_eq : a = b + 1 := by omega
          have h2c : 2 ^ (c' + 3) = 2 ^ (c' + 2) * 2 := by rw [← Nat.pow_succ]
          have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
          have h2a : 2 ^ a = 2 ^ b * 2 := by rw [ha_eq, ← Nat.pow_succ]
          have hstep1 : iterCollatz 1 (2 ^ a + 2 ^ b + 2 ^ (c' + 3) + 1) =
              2 ^ b * 9 + (2 ^ (c' + 3) * 3 + 4) := by
            simp only [iterCollatz, collatzStep]
            have hne : (2 ^ a + 2 ^ b + 2 ^ (c' + 3) + 1) % 2 ≠ 0 := by rw [h2a, h2b, h2c]; omega
            simp only [hne, ↓reduceIte]
            omega
          have hr1 : 4 < 2 ^ (c' + 3) := by
            have : 2 ^ 3 ≤ 2 ^ (c' + 3) := two_pow_mono_le hc3
            have h8 : 2 ^ 3 = 8 := rfl
            omega
          have hr2 : 2 ^ (c' + 3) * 3 + 4 < 2 ^ b := by
            have hle : 2 ^ ((c' + 3) + 2) ≤ 2 ^ b := two_pow_mono_le hbc
            have h4 : 2 ^ ((c' + 3) + 2) = 2 ^ (c' + 3) * 4 := by rw [Nat.pow_add]
            omega
          rw [hxabc, hstep1, popcount_add_mul_two_pow b 9 (2 ^ (c' + 3) * 3 + 4) hr2,
              popcount_add_mul_two_pow (c' + 3) 3 4 hr1, popcount_nine, popcount_three, popcount_four]
          omega
        | _ + 2 =>
          right
          refine ⟨1, ?_⟩
          have hab2 : b + 2 ≤ a := by omega
          have hseq : 2 ^ a + 2 ^ b + 2 ^ (c' + 3) + 1 = sparseSum [a, b, c' + 3] := by
            dsimp [sparseSum]; omega
          have hsep : WellSeparatedExps [a, b, c' + 3] := ⟨hab2, hbc, hc3⟩
          rw [hxabc, hseq]
          have ⟨_, _, hpop7⟩ := sparse_bits_jump_popcount [a, b, c' + 3] hsep
          simp only [List.length_cons, List.length_nil] at hpop7
          omega
  | _ + 5 => omega

/-- Global Popcount-4 Cycle Obstruction Theorem:
    NO nontrivial Collatz cycle of ANY period `p ≥ 1` can stay within binary popcount `s₂(x) ≤ 4`. -/
theorem no_nontrivial_cycle_popcount_le_four (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 4) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 4 := hpop j
  rcases odd_popcount_le_four_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · have hreach : CollatzReachesOne n := ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
    exact periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Strengthened Odd-Element Form for `s₂(x) ≤ 4`:
    every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer
    with at least five `1`-bits in binary (`s₂(x) ≥ 5`). -/
theorem no_nontrivial_cycle_odd_popcount_le_four (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 4) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_four n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by
    rw [iterCollatz_add]
    exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

end CollatzLean
