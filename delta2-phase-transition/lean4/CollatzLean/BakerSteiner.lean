import CollatzLean.SternBrocotEliahou

namespace CollatzLean

/-!
# Phase 12B: Baker–Steiner Conditional 1-Circuit Closure & Simons–de Weger `m`-Circuit Bounds

Extends `SternBrocotEliahou.lean` (`nontrivial_cycle_all_ge_500001`, `steiner_one_circuit_astronomical_bound`):

1. `circuit_local_min_divisibility` & `steiner_one_circuit_exponential_squeeze`: proves every
   nontrivial 1-circuit `(a, b, n)` satisfies `13,101 ≤ a`, `3^a < 2^(a + b)`, `2^a - 1 ≤ n`,
   and the exponential squeeze `(2^(a + b) - 3^a) * (2^a - 1) < 3^a`.
2. `baker_implies_no_nontrivial_one_circuit`: proves conditionally from a pure-integer effective
   Baker bound (`EffectiveBaker23`) that no nontrivial 1-circuit Collatz cycle exists.
3. `simons_de_weger_m_circuit_sandwich`: generalizes Eliahou's sandwich to any canonical
   `m`-circuit cycle (`2^S * 500001^m ≤ 3^A * 500002^m`), and proves unconditionally
   (`nontrivial_two_circuit_astronomical_bound`) that any 2-circuit cycle requires
   `13,000 ≤ a1 + a2`, `20,605 ≤ (a1 + b1) + (a2 + b2)`, and period `33,605 ≤ 2 * (a1 + a2) + (b1 + b2)`.
-/

private theorem three_pow_mod_two_bs (t : Nat) : (3 ^ t) % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ]; omega

private theorem two_pow_dvd_of_mul_three_pow (a : Nat) :
    ∀ (t m k : Nat), 2 ^ a * k = 3 ^ t * m → ∃ q, m = 2 ^ a * q := by
  induction a with
  | zero =>
    intro t m k _
    exact ⟨m, by simp⟩
  | succ a ih =>
    intro t m k h
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, Nat.mul_assoc] at h
    have h3 : (3 ^ t) % 2 = 1 := three_pow_mod_two_bs t
    have hm_even : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact hm0
      · have hodd_rhs : (3 ^ t * m) % 2 = 1 := by
          rw [Nat.mul_mod, h3, hm1]
        omega
    have hm_eq : m = 2 * (m / 2) := by omega
    have hdiv : 2 ^ a * k = 3 ^ t * (m / 2) := by
      have h' : 2 * (2 ^ a * k) = 2 * (3 ^ t * (m / 2)) := by
        calc
          2 * (2 ^ a * k) = 3 ^ t * (2 * (m / 2)) := by rw [← hm_eq]; exact h
          _ = 2 * (3 ^ t * (m / 2)) := Nat.mul_left_comm (3 ^ t) 2 (m / 2)
      omega
    obtain ⟨q, hq⟩ := ih t (m / 2) k hdiv
    refine ⟨q, ?_⟩
    calc
      m = 2 * (m / 2) := hm_eq
      _ = 2 * (2 ^ a * q) := by rw [hq]
      _ = 2 ^ (a + 1) * q := by rw [hpow2, Nat.mul_assoc]

/-- Local Minimum Divisibility: every odd rising chain `AllOddSteps a x` enforces
    `2 ^ a ∣ (x + 1)` and hence `2 ^ a - 1 ≤ x`. -/
theorem circuit_local_min_divisibility (a x : Nat) (hodd : AllOddSteps a x) :
    2 ^ a - 1 ≤ x := by
  have hrise := steiner_rising_chain a x hodd
  obtain ⟨q, hq⟩ := two_pow_dvd_of_mul_three_pow a a (x + 1) (iterShortcut a x + 1) hrise
  have hq_pos : 1 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq
      omega
    · omega
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
  have hle : 2 ^ a ≤ x + 1 := by
    calc
      2 ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ a * q := Nat.mul_le_mul_left (2 ^ a) hq_pos
      _ = x + 1 := hq.symm
  omega

private theorem two_pow_lt_three_pow_bs (a : Nat) (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => decide
    | succ a' =>
      have hsub := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

set_option exponentiation.threshold 16384 in
/-- Steiner 1-Circuit Exponential Squeeze: any nontrivial 1-circuit Collatz cycle `(a, b, n)`
    forces `13,101 ≤ a`, `3^a < 2^(a + b)`, `2^a - 1 ≤ n`, and
    `(2^(a + b) - 3^a) * (2^a - 1) < 3^a`. -/
theorem steiner_one_circuit_exponential_squeeze (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n)
    (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    13101 ≤ a ∧
    3 ^ a < 2 ^ (a + b) ∧
    2 ^ a - 1 ≤ n ∧
    (2 ^ (a + b) - 3 ^ a) * (2 ^ a - 1) < 3 ^ a := by
  obtain ⟨ha_ge, _, _, _⟩ :=
    steiner_one_circuit_astronomical_bound a b n ha hb hn hodd heven hcyc hnontriv
  have hmin : 2 ^ a - 1 ≤ n := circuit_local_min_divisibility a n hodd
  have h1c := steiner_one_circuit_eq a b n hodd heven hcyc
  have h23 : 2 ^ a < 3 ^ a := two_pow_lt_three_pow_bs a ha
  have hlt : 3 ^ a < 2 ^ (a + b) := by
    have hmul : 3 ^ a * n < 2 ^ (a + b) * n := by omega
    rcases Nat.lt_or_ge (3 ^ a) (2 ^ (a + b)) with hok | hge
    · exact hok
    · have := Nat.mul_le_mul_right n hge
      omega
  have hdiff : (2 ^ (a + b) - 3 ^ a) * n = 3 ^ a - 2 ^ a := by
    rw [Nat.sub_mul]
    have hle_mul : 3 ^ a * n ≤ 2 ^ (a + b) * n := Nat.mul_le_mul_right n (Nat.le_of_lt hlt)
    omega
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
  have hsq : (2 ^ (a + b) - 3 ^ a) * (2 ^ a - 1) < 3 ^ a := by
    calc
      (2 ^ (a + b) - 3 ^ a) * (2 ^ a - 1)
          ≤ (2 ^ (a + b) - 3 ^ a) * n := Nat.mul_le_mul_left _ hmin
      _ = 3 ^ a - 2 ^ a := hdiff
      _ < 3 ^ a := by omega
  exact ⟨ha_ge, hlt, hmin, hsq⟩

/-- Pure-integer effective Baker linear-form hypothesis for `log 2` and `log 3`
    on large nontrivial 1-circuit parameters (`13,101 ≤ a`):
    `|2^k - 3^a| ≥ 3^a / a^10`, written division-free as `3^a ≤ (2^k - 3^a) * a^10`. -/
def EffectiveBaker23 : Prop :=
  ∀ a k : Nat, 13101 ≤ a → 3 ^ a < 2 ^ k → 3 ^ a ≤ (2 ^ k - 3 ^ a) * a ^ 10

/-- Absence of nontrivial 1-circuit Collatz cycles over `ℕ`. -/
def NoNontrivialOneCircuitCycles : Prop :=
  ∀ a b n : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ n →
    AllOddSteps a n → AllEvenSteps b (iterShortcut a n) →
    iterShortcut (a + b) n = n → n = 1 ∨ n = 2 ∨ n = 4

private theorem pow_le_pow_left_bs {x y m : Nat} (h : x ≤ y) : x ^ m ≤ y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem poly10_base_64 : 64 ^ 10 + 2 ≤ 2 ^ 64 := by
  decide

private theorem poly10_step_ratio : 65 ^ 10 < 2 * 64 ^ 10 := by
  decide

private theorem poly10_lt_two_pow (a : Nat) (ha : 64 ≤ a) : a ^ 10 < 2 ^ a - 1 := by
  have aux : ∀ d, (64 + d) ^ 10 + 2 ≤ 2 ^ (64 + d) := by
    intro d
    induction d with
    | zero => exact poly10_base_64
    | succ d ih =>
      let m := 64 + d
      have hm : 64 ≤ m := by omega
      have hlin : 64 * (m + 1) ≤ 65 * m := by omega
      have hpow : (64 * (m + 1)) ^ 10 ≤ (65 * m) ^ 10 := pow_le_pow_left_bs hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hlt_mul : 64 ^ 10 * (m + 1) ^ 10 < 64 ^ 10 * (2 * m ^ 10) := by
        calc
          64 ^ 10 * (m + 1) ^ 10 ≤ 65 ^ 10 * m ^ 10 := hpow
          _ < (2 * 64 ^ 10) * m ^ 10 := by
                have hm_pos : 0 < m ^ 10 := one_le_pow_pos m 10 (by omega)
                exact Nat.mul_lt_mul_of_pos_right poly10_step_ratio hm_pos
          _ = 64 ^ 10 * (2 * m ^ 10) := by
                rw [Nat.mul_comm 2 (64 ^ 10), Nat.mul_assoc]
      have h64_pos : 0 < 64 ^ 10 := by decide
      have hstep : (m + 1) ^ 10 < 2 * m ^ 10 := Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 64 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have ihm : m ^ 10 + 2 ≤ 2 ^ m := ih
      rw [hnext, hpow2]
      omega
  have h := aux (a - 64)
  have hsplit : 64 + (a - 64) = a := by omega
  rw [hsplit] at h
  omega

/-- Conditional Baker–Steiner Completeness Theorem:
    any effective polynomial linear-form bound `EffectiveBaker23` completely rules out all
    nontrivial 1-circuit Collatz cycles (`NoNontrivialOneCircuitCycles`). -/
theorem baker_implies_no_nontrivial_one_circuit (hbaker : EffectiveBaker23) :
    NoNontrivialOneCircuitCycles := by
  intro a b n ha hb hn hodd heven hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨ha_ge, hlt, _, hsq⟩ :=
      steiner_one_circuit_exponential_squeeze a b n ha hb hn hodd heven hcyc htriv
    have hbak := hbaker a (a + b) ha_ge hlt
    have hpoly := poly10_lt_two_pow a (by omega)
    have hdiff_pos : 0 < 2 ^ (a + b) - 3 ^ a := by omega
    have hmul : (2 ^ (a + b) - 3 ^ a) * a ^ 10 < (2 ^ (a + b) - 3 ^ a) * (2 ^ a - 1) :=
      Nat.mul_lt_mul_of_pos_left hpoly hdiff_pos
    omega

/-- Valid sequence of shortcut circuits `[(a_0, b_0), ..., (a_{m-1}, b_{m-1})]` starting from `x`. -/
def ValidCircuits : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (a, b) :: rest, x =>
    1 ≤ a ∧ 1 ≤ b ∧ AllOddSteps a x ∧ AllEvenSteps b (iterShortcut a x) ∧
      ValidCircuits rest (iterShortcut (a + b) x)

/-- Total odd shortcut steps `A = ∑ a_i` across a circuit list. -/
def totalOddCircuits : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => a + totalOddCircuits rest

/-- Total compressed shortcut steps `S = ∑ (a_i + b_i)` across a circuit list. -/
def totalStepsCircuits : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (a + b) + totalStepsCircuits rest

/-- Total standard Collatz steps `P = ∑ (2 * a_i + b_i)` across a circuit list. -/
def totalCollatzPeriodCircuits : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (2 * a + b) + totalCollatzPeriodCircuits rest

private theorem collatz_oddSteps_add (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem collatz_evenSteps_add (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem rising_chain_embeds_collatz (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x ∧
    oddSteps (2 * a) x = a ∧
    evenSteps (2 * a) x = a := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have hev1 : (3 * x + 1) % 2 = 0 := by omega
    have hxne : x % 2 ≠ 0 := by omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
      unfold collatzStep; split <;> omega
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by
      unfold shortcutStep; split <;> omega
    have htwo_iter : iterCollatz 2 x = shortcutStep x := by
      simp only [iterCollatz, h1, h2, hsx]
    have htwo_odd : oddSteps 2 x = 1 := by
      simp [oddSteps, iterCollatz, h1, hxne, hev1]
    have htwo_ev : evenSteps 2 x = 1 := by
      simp [evenSteps, iterCollatz, h1, hxne, hev1]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep x) hrest
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, collatz_oddSteps_add, collatz_evenSteps_add,
        htwo_iter, htwo_odd, htwo_ev, hi, ho, he]
    refine ⟨rfl, by omega, by omega⟩

private theorem falling_chain_embeds_collatz (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y ∧
    oddSteps b y = 0 ∧
    evenSteps b y = b := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have hone_iter : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have hone_odd : oddSteps 1 y = 0 := by simp [oddSteps, iterCollatz, hyeven]
    have hone_ev : evenSteps 1 y = 1 := by simp [evenSteps, iterCollatz, hyeven]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep y) hrest
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, collatz_oddSteps_add, collatz_evenSteps_add,
        hone_iter, hone_odd, hone_ev, hi, ho, he]
    have hsc : iterShortcut (1 + b) y = iterShortcut b (shortcutStep y) := by
      rw [iterShortcut_add 1 b y]
      rfl
    rw [hsc]
    refine ⟨rfl, by omega, by omega⟩

private theorem circuits_embed_collatz (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x ∧
    oddSteps (totalCollatzPeriodCircuits cs) x = totalOddCircuits cs ∧
    evenSteps (totalCollatzPeriodCircuits cs) x = totalStepsCircuits cs := by
  induction cs generalizing x with
  | nil => simp [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits, iterCollatz, iterShortcut, oddSteps, evenSteps]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    obtain ⟨hr1, hr2, hr3⟩ := rising_chain_embeds_collatz a x hodd
    obtain ⟨hf1, hf2, hf3⟩ := falling_chain_embeds_collatz b (iterShortcut a x) heven
    obtain ⟨ih1, ih2, ih3⟩ := ih (iterShortcut (a + b) x) hrest
    have hstep_it : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr1, hf1, ← iterShortcut_add]
    have hstep_o : oddSteps (2 * a + b) x = a := by
      rw [collatz_oddSteps_add, hr1, hr2, hf2, Nat.add_zero]
    have hstep_e : evenSteps (2 * a + b) x = a + b := by
      rw [collatz_evenSteps_add, hr1, hr3, hf3]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits]
    rw [iterCollatz_add, collatz_oddSteps_add, collatz_evenSteps_add,
        hstep_it, hstep_o, hstep_e, ih1, ih2, ih3, ← iterShortcut_add]
    exact ⟨rfl, rfl, rfl⟩

private theorem one_circuit_upper_step (a b x : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hx500 : 500001 ≤ x)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * 500001 * iterShortcut (a + b) x ≤ 3 ^ a * 500002 * x := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  rw [← hfall] at hrise
  have h1c : 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a
          = (2 ^ a * 2 ^ b) * iterShortcut (a + b) x + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have hle : 2 ^ (a + b) * iterShortcut (a + b) x ≤ 3 ^ a * (x + 1) :=
    Nat.le_trans (Nat.le_add_right _ (2 ^ a)) (Nat.le_of_eq h1c)
  have hm := Nat.mul_le_mul_right 500001 hle
  have h500 : (x + 1) * 500001 ≤ x * 500002 := by
    calc
      (x + 1) * 500001 = x * 500001 + 500001 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ x * 500001 + x := Nat.add_le_add_left hx500 _
      _ = x * 500002 := by
            have h502 : 500002 = 500001 + 1 := rfl
            rw [h502, Nat.mul_add, Nat.mul_one]
  have hr : 3 ^ a * ((x + 1) * 500001) ≤ 3 ^ a * (x * 500002) := Nat.mul_le_mul_left _ h500
  calc
    2 ^ (a + b) * 500001 * iterShortcut (a + b) x
        = (2 ^ (a + b) * iterShortcut (a + b) x) * 500001 := by
            rw [Nat.mul_right_comm]
    _ ≤ 3 ^ a * (x + 1) * 500001 := hm
    _ = 3 ^ a * ((x + 1) * 500001) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ a * (x * 500002) := hr
    _ = 3 ^ a * 500002 * x := by rw [Nat.mul_comm x 500002, ← Nat.mul_assoc]

private theorem simons_de_weger_chain_aux (cs : List (Nat × Nat)) (x : Nat) (hx : 1 ≤ x)
    (hge : ∀ j, 500001 ≤ iterCollatz j x) (hv : ValidCircuits cs x) :
    2 ^ totalStepsCircuits cs * 500001 ^ cs.length * iterShortcut (totalStepsCircuits cs) x ≤
      3 ^ totalOddCircuits cs * 500002 ^ cs.length * x := by
  induction cs generalizing x with
  | nil =>
    simp [totalStepsCircuits, totalOddCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hx500 : 500001 ≤ x := by simpa [iterCollatz] using hge 0
    have hstep1 := one_circuit_upper_step a b x ha hb hx500 hodd heven
    let x' := iterShortcut (a + b) x
    obtain ⟨hr1, _, _⟩ := rising_chain_embeds_collatz a x hodd
    obtain ⟨hf1, _, _⟩ := falling_chain_embeds_collatz b (iterShortcut a x) heven
    have hcol_eq : iterCollatz (2 * a + b) x = x' := by
      rw [iterCollatz_add, hr1, hf1, ← iterShortcut_add]
    have hx'_pos : 1 ≤ x' := by
      rw [← hcol_eq]
      exact iterCollatz_pos (2 * a + b) x hx
    have hx'_ge : ∀ j, 500001 ≤ iterCollatz j x' := by
      intro j
      rw [← hcol_eq, ← iterCollatz_add]
      exact hge ((2 * a + b) + j)
    have ih' := ih x' hx'_pos hx'_ge hrest
    let S2 := totalStepsCircuits rest
    let A2 := totalOddCircuits rest
    let m2 := rest.length
    have hL_eq :
        2 ^ (a + b + S2) * 500001 ^ (m2 + 1) * iterShortcut (a + b + S2) x =
          (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2 * iterShortcut S2 x') := by
      rw [Nat.pow_add, Nat.pow_succ, iterShortcut_add]
      calc
        (2 ^ (a + b) * 2 ^ S2) * (500001 ^ m2 * 500001) * iterShortcut S2 x'
            = ((2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2)) * iterShortcut S2 x' := by
                have hsw :
                    (2 ^ (a + b) * 2 ^ S2) * (500001 ^ m2 * 500001) =
                      (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2) := by
                  calc
                    (2 ^ (a + b) * 2 ^ S2) * (500001 ^ m2 * 500001)
                        = 2 ^ (a + b) * (2 ^ S2 * (500001 ^ m2 * 500001)) := Nat.mul_assoc _ _ _
                    _ = 2 ^ (a + b) * ((2 ^ S2 * 500001 ^ m2) * 500001) := by
                          rw [← Nat.mul_assoc (2 ^ S2)]
                    _ = 2 ^ (a + b) * (500001 * (2 ^ S2 * 500001 ^ m2)) := by
                          rw [Nat.mul_comm _ 500001]
                    _ = (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2) :=
                          (Nat.mul_assoc _ _ _).symm
                rw [hsw]
        _ = (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2 * iterShortcut S2 x') :=
              Nat.mul_assoc _ _ _
    have hm1 :
        (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2 * iterShortcut S2 x') ≤
          (2 ^ (a + b) * 500001) * (3 ^ A2 * 500002 ^ m2 * x') :=
      Nat.mul_le_mul_left _ ih'
    have hm2_eq :
        (2 ^ (a + b) * 500001) * (3 ^ A2 * 500002 ^ m2 * x') =
          (3 ^ A2 * 500002 ^ m2) * (2 ^ (a + b) * 500001 * x') := by
      calc
        (2 ^ (a + b) * 500001) * (3 ^ A2 * 500002 ^ m2 * x')
            = ((2 ^ (a + b) * 500001) * (3 ^ A2 * 500002 ^ m2)) * x' := (Nat.mul_assoc _ _ _).symm
        _ = ((3 ^ A2 * 500002 ^ m2) * (2 ^ (a + b) * 500001)) * x' := by
              rw [Nat.mul_comm (2 ^ (a + b) * 500001)]
        _ = (3 ^ A2 * 500002 ^ m2) * (2 ^ (a + b) * 500001 * x') := Nat.mul_assoc _ _ _
    have hm3 :
        (3 ^ A2 * 500002 ^ m2) * (2 ^ (a + b) * 500001 * x') ≤
          (3 ^ A2 * 500002 ^ m2) * (3 ^ a * 500002 * x) :=
      Nat.mul_le_mul_left _ hstep1
    have hR_eq :
        (3 ^ A2 * 500002 ^ m2) * (3 ^ a * 500002 * x) =
          3 ^ (a + A2) * 500002 ^ (m2 + 1) * x := by
      rw [Nat.pow_add, Nat.pow_succ]
      have hsw :
          (3 ^ A2 * 500002 ^ m2) * (3 ^ a * 500002) =
            (3 ^ a * 3 ^ A2) * (500002 ^ m2 * 500002) := by
        calc
          (3 ^ A2 * 500002 ^ m2) * (3 ^ a * 500002)
              = 3 ^ A2 * (500002 ^ m2 * (3 ^ a * 500002)) := Nat.mul_assoc _ _ _
          _ = 3 ^ A2 * (3 ^ a * (500002 ^ m2 * 500002)) := by
                rw [Nat.mul_left_comm (500002 ^ m2)]
          _ = (3 ^ a * 3 ^ A2) * (500002 ^ m2 * 500002) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ A2) (3 ^ a)]
      rw [← Nat.mul_assoc, hsw]
    simp only [totalStepsCircuits, totalOddCircuits, List.length_cons]
    calc
      2 ^ (a + b + S2) * 500001 ^ (m2 + 1) * iterShortcut (a + b + S2) x
          = (2 ^ (a + b) * 500001) * (2 ^ S2 * 500001 ^ m2 * iterShortcut S2 x') := hL_eq
      _ ≤ (2 ^ (a + b) * 500001) * (3 ^ A2 * 500002 ^ m2 * x') := hm1
      _ = (3 ^ A2 * 500002 ^ m2) * (2 ^ (a + b) * 500001 * x') := hm2_eq
      _ ≤ (3 ^ A2 * 500002 ^ m2) * (3 ^ a * 500002 * x) := hm3
      _ = 3 ^ (a + A2) * 500002 ^ (m2 + 1) * x := hR_eq

/-- Simons–de Weger `m`-Circuit Diophantine Sandwich:
    any nontrivial cycle decomposed into `m = cs.length` canonical rising-falling circuits starting
    from `n` obeys `3^A < 2^S` and `2^S * 500001^m ≤ 3^A * 500002^m` (where `A = totalOddCircuits cs`
    and `S = totalStepsCircuits cs`). -/
theorem simons_de_weger_m_circuit_sandwich (cs : List (Nat × Nat)) (n : Nat)
    (hnonempty : cs ≠ []) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * 500001 ^ cs.length ≤
      3 ^ totalOddCircuits cs * 500002 ^ cs.length := by
  obtain ⟨hcol, hodd_cnt, heven_cnt⟩ := circuits_embed_collatz cs n hv
  rw [hcyc] at hcol
  have hp_pos : 1 ≤ totalCollatzPeriodCircuits cs := by
    cases cs with
    | nil => contradiction
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := hv
      simp only [totalCollatzPeriodCircuits]
      omega
  have hratio : 3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs := by
    have hr := cycle_ratio_bound n (totalCollatzPeriodCircuits cs) hn hp_pos hcol
    rw [hodd_cnt, heven_cnt] at hr
    exact hr
  have hge : ∀ j, 500001 ≤ iterCollatz j n :=
    nontrivial_cycle_all_ge_500001 n (totalCollatzPeriodCircuits cs) hn hp_pos hcol hnontriv
  have hchain := simons_de_weger_chain_aux cs n hn hge hv
  rw [hcyc] at hchain
  exact ⟨hratio, Nat.le_of_mul_le_mul_right hchain hn⟩

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054_bs :
    2 ^ 1054 < 3 ^ 665 ∧ 3 ^ 665 * 22906 < 2 ^ 1054 * 22907 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem bernoulli_500002_1330 :
    500002 ^ 1330 * 498672 ≤ 500002 * 500001 ^ 1330 := by
  have h := bernoulli_nat_pow 500002 1330 (by decide)
  have h1 : 500002 - 1330 = 498672 := rfl
  have h2 : 500002 - 1 = 500001 := rfl
  rw [h1, h2] at h
  exact h

private theorem two_circuit_13000_num_contra :
    500002 * 22907 * 22907 < 2 * (16408 * 16407) * 498672 := by
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem two_circuit_13000_excl (A S : Nat) (_hA : 1 ≤ A) (hlt_A : A < 13000)
    (hsand2 : 2 ^ S * 500001 ^ 2 ≤ 3 ^ A * 500002 ^ 2)
    (hgap : 1054 * A + 1 ≤ 665 * S) : False := by
  have hp1 : (2 ^ S * 500001 ^ 2) ^ 665 ≤ (3 ^ A * 500002 ^ 2) ^ 665 :=
    pow_le_pow_left_bs hsand2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm S 665] at hp1
  have hpow2665 : 2 * 665 = 1330 := rfl
  rw [hpow2665] at hp1
  have hconv_A : (3 ^ 665 * 22906) ^ A ≤ (2 ^ 1054 * 22907) ^ A :=
    pow_le_pow_left_bs (Nat.le_of_lt conv_665_1054_bs.2)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hconv_A
  have hA665 : A * 665 = 665 * A := Nat.mul_comm A 665
  rw [hA665] at hp1
  have hL_mul :
      2 ^ (665 * S) * 500001 ^ 1330 * 22906 ^ A ≤
        (3 ^ (665 * A) * 500002 ^ 1330) * 22906 ^ A :=
    Nat.mul_le_mul_right (22906 ^ A) hp1
  have hR_mul :
      (3 ^ (665 * A) * 500002 ^ 1330) * 22906 ^ A ≤
        (2 ^ (1054 * A) * 22907 ^ A) * 500002 ^ 1330 := by
    have hm := Nat.mul_le_mul_right (500002 ^ 1330) hconv_A
    calc
      (3 ^ (665 * A) * 500002 ^ 1330) * 22906 ^ A
          = (3 ^ (665 * A) * 22906 ^ A) * 500002 ^ 1330 := Nat.mul_right_comm _ _ _
      _ ≤ (2 ^ (1054 * A) * 22907 ^ A) * 500002 ^ 1330 := hm
  have hcomb := Nat.le_trans hL_mul hR_mul
  have hsplitD : 665 * S = 1054 * A + (665 * S - 1054 * A) := by omega
  have hD_pos : 1 ≤ 665 * S - 1054 * A := by omega
  have h2D : 2 ≤ 2 ^ (665 * S - 1054 * A) := by
    have hm : 2 ^ 1 ≤ 2 ^ (665 * S - 1054 * A) := by
      have hsplit1 : 665 * S - 1054 * A = 1 + (665 * S - 1054 * A - 1) := by omega
      rw [hsplit1, Nat.pow_add]
      have hpos : 1 ≤ 2 ^ (665 * S - 1054 * A - 1) := one_le_pow_pos 2 _ (by omega)
      omega
    have h21 : 2 ^ 1 = 2 := rfl
    omega
  rw [hsplitD, Nat.pow_add] at hcomb
  have hreL :
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 500001 ^ 1330 * 22906 ^ A =
        2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 500001 ^ 1330) := by
    calc
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 500001 ^ 1330 * 22906 ^ A
          = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 500001 ^ 1330 * 22906 ^ A) := by
              rw [Nat.mul_assoc (2 ^ (1054 * A)), Nat.mul_assoc (2 ^ (1054 * A))]
      _ = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 500001 ^ 1330) := by
              rw [Nat.mul_right_comm (2 ^ (665 * S - 1054 * A))]
  have hreR :
      (2 ^ (1054 * A) * 22907 ^ A) * 500002 ^ 1330 =
        2 ^ (1054 * A) * (22907 ^ A * 500002 ^ 1330) := Nat.mul_assoc _ _ _
  rw [hreL, hreR] at hcomb
  have hpos2 : 0 < 2 ^ (1054 * A) := one_le_pow_pos 2 (1054 * A) (by omega)
  have hcancel := Nat.le_of_mul_le_mul_left hcomb hpos2
  have h2cancel :
      2 * 22906 ^ A * 500001 ^ 1330 ≤
        2 ^ (665 * S - 1054 * A) * 22906 ^ A * 500001 ^ 1330 :=
    Nat.mul_le_mul_right (500001 ^ 1330) (Nat.mul_le_mul_right (22906 ^ A) h2D)
  have h_core : 2 * 22906 ^ A * 500001 ^ 1330 ≤ 22907 ^ A * 500002 ^ 1330 :=
    Nat.le_trans h2cancel hcancel
  have hbernA := bernoulli_nat_pow_sq 22907 A (by omega)
  have ha_low1 : 16408 ≤ 22907 - A / 2 := by omega
  have ha_low2 : 16407 ≤ 22907 - (A - A / 2) := by omega
  have ha_prod : 16408 * 16407 ≤ (22907 - A / 2) * (22907 - (A - A / 2)) :=
    Nat.mul_le_mul ha_low1 ha_low2
  have hbernA' : 22907 ^ A * (16408 * 16407) ≤ (22907 * 22907) * 22906 ^ A :=
    Nat.le_trans (Nat.mul_le_mul_left (22907 ^ A) ha_prod) hbernA
  have hbernB := bernoulli_500002_1330
  have hp_ab :
      (22907 ^ A * (16408 * 16407)) * (500002 ^ 1330 * 498672) ≤
        ((22907 * 22907) * 22906 ^ A) * (500002 * 500001 ^ 1330) :=
    Nat.mul_le_mul hbernA' hbernB
  have hp_2 := Nat.mul_le_mul_left 2 hp_ab
  have mul_four_swap : ∀ x y z w : Nat, (x * y) * (z * w) = (y * w) * (x * z) := by
    intro x y z w
    calc
      (x * y) * (z * w) = (x * y) * z * w := (Nat.mul_assoc (x * y) z w).symm
      _ = (x * y) * w * z := Nat.mul_right_comm (x * y) z w
      _ = (x * (y * w)) * z := by rw [Nat.mul_assoc x y w]
      _ = ((y * w) * x) * z := by rw [Nat.mul_comm x (y * w)]
      _ = (y * w) * (x * z) := Nat.mul_assoc (y * w) x z
  have h_scale_core :
      2 * (((22907 * 22907) * 22906 ^ A) * (500002 * 500001 ^ 1330)) ≤
        (500002 * 22907 * 22907) * (22907 ^ A * 500002 ^ 1330) := by
    have h_core' := Nat.mul_le_mul_left (500002 * 22907 * 22907) h_core
    have hl_eq :
        2 * (((22907 * 22907) * 22906 ^ A) * (500002 * 500001 ^ 1330)) =
          (500002 * 22907 * 22907) * (2 * 22906 ^ A * 500001 ^ 1330) := by
      have pA :
          ((22907 * 22907) * 22906 ^ A) * (500002 * 500001 ^ 1330) =
            (500002 * (22907 * 22907)) * (22906 ^ A * 500001 ^ 1330) := by
        calc
          ((22907 * 22907) * 22906 ^ A) * (500002 * 500001 ^ 1330)
              = (22907 * 22907) * (22906 ^ A * (500002 * 500001 ^ 1330)) := Nat.mul_assoc _ _ _
          _ = (22907 * 22907) * (500002 * (22906 ^ A * 500001 ^ 1330)) := by
                rw [Nat.mul_left_comm (22906 ^ A)]
          _ = (500002 * (22907 * 22907)) * (22906 ^ A * 500001 ^ 1330) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (22907 * 22907) 500002]
      rw [pA, Nat.mul_left_comm 2 (500002 * (22907 * 22907)),
          ← Nat.mul_assoc 500002 22907 22907,
          ← Nat.mul_assoc 2 (22906 ^ A) (500001 ^ 1330)]
    rw [hl_eq]
    exact h_core'
  have hreL2 :
      2 * ((22907 ^ A * (16408 * 16407)) * (500002 ^ 1330 * 498672)) =
        (2 * (16408 * 16407) * 498672) * (22907 ^ A * 500002 ^ 1330) := by
    rw [mul_four_swap (22907 ^ A) (16408 * 16407) (500002 ^ 1330) 498672,
        ← Nat.mul_assoc 2, ← Nat.mul_assoc 2 (16408 * 16407) 498672]
  rw [hreL2] at hp_2
  have hcomb2 := Nat.le_trans hp_2 h_scale_core
  have hposA : 0 < 22907 ^ A := one_le_pow_pos 22907 A (by omega)
  have hposB : 0 < 500002 ^ 1330 := one_le_pow_pos 500002 1330 (by omega)
  have hposR : 0 < 22907 ^ A * 500002 ^ 1330 := Nat.mul_pos hposA hposB
  have hfinal := Nat.le_of_mul_le_mul_right hcomb2 hposR
  exact Nat.not_le_of_lt two_circuit_13000_num_contra hfinal

/-- Unconditional 2-Circuit Astronomical Lower Bound:
    combining `simons_de_weger_m_circuit_sandwich` (`m = 2`) with `(665, 1054)` and Bernoulli
    amplification proves every nontrivial 2-circuit Collatz cycle satisfies
    `13,000 ≤ a1 + a2`, `20,605 ≤ (a1 + b1) + (a2 + b2)`, and period
    `33,605 ≤ 2 * (a1 + a2) + (b1 + b2)`. -/
theorem nontrivial_two_circuit_astronomical_bound (a1 b1 a2 b2 n : Nat) (hn : 1 ≤ n)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] n)
    (hcyc : iterShortcut ((a1 + b1) + (a2 + b2)) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    13000 ≤ a1 + a2 ∧
    20605 ≤ (a1 + b1) + (a2 + b2) ∧
    33605 ≤ 2 * (a1 + a2) + (b1 + b2) := by
  have hcyc' : iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) n = n := by
    simp only [totalStepsCircuits, Nat.add_zero]
    exact hcyc
  obtain ⟨hratio, hsand2⟩ :=
    simons_de_weger_m_circuit_sandwich [(a1, b1), (a2, b2)] n
      (by intro h; cases h) hn hv hcyc' hnontriv
  simp only [totalOddCircuits, totalStepsCircuits, List.length_cons, List.length_nil,
    Nat.add_zero] at hratio hsand2
  have ha_pos : 1 ≤ a1 + a2 := by
    obtain ⟨ha1, _⟩ := hv
    omega
  have hgap : 1054 * (a1 + a2) + 1 ≤ 665 * ((a1 + b1) + (a2 + b2)) :=
    stern_brocot_lower_conv_step 665 1054 (a1 + a2) ((a1 + b1) + (a2 + b2))
      ha_pos conv_665_1054_bs.1 hratio
  have ha_ge : 13000 ≤ a1 + a2 := by
    rcases Nat.lt_or_ge (a1 + a2) 13000 with hlt_A | hge_A
    · exact False.elim (two_circuit_13000_excl (a1 + a2) ((a1 + b1) + (a2 + b2)) ha_pos hlt_A hsand2 hgap)
    · exact hge_A
  have hs_ge : 20605 ≤ (a1 + b1) + (a2 + b2) := by omega
  have hp_ge : 33605 ≤ 2 * (a1 + a2) + (b1 + b2) := by omega
  exact ⟨ha_ge, hs_ge, hp_ge⟩

end CollatzLean
