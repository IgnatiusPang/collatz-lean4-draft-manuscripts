import CollatzLean.BakerSteiner
import CollatzLean.CycleCarryLaw

namespace CollatzLean

/-!
# Phase 13A: Canonical `m`-Circuit Decomposition & Simons–de Weger `m ≤ 68` Bound

Formalizes the complete canonical circuit decomposition for arbitrary nontrivial Collatz cycles
and extends `BakerSteiner.lean` unconditionally to arbitrary `m`-circuit families:

1. `collatz_cycle_to_shortcut_cycle` & `canonical_circuit_decomposition`: every nontrivial Collatz
   cycle `(n, p)` rotates to an odd `even → odd` boundary `x₀` and factors into a non-empty list
   of rising-falling circuits `cs : List (Nat × Nat)` with `ValidCircuits cs x₀`, preserving exact
   odd steps `A = oddSteps p n`, shortcut steps `S = evenSteps p n`, and period `P = p`.
2. `m_circuit_linear_form_squeeze`: proves the general `m`-circuit Diophantine inequality
   `(2^S - 3^A) * (500002 - m) ≤ 3^A * m` for `1 ≤ m ≤ 500001`.
3. `simons_de_weger_68_circuits_bound`: proves unconditionally that every nontrivial Collatz cycle
   with at most `68` canonical circuits satisfies **`11,801 ≤ oddSteps p n`**,
   **`18,705 ≤ evenSteps p n`**, and period **`30,506 ≤ p`**.
4. `baker_m_circuit_min_rise_bound`: proves parametrically from `CircuitLocalMin` and
   `EffectiveBaker23` that every `m`-circuit cycle with minimum rising run `B` satisfies
   `2^B ≤ m * (A^10 + 1)`.
-/

/-- Number of odd (`3x + 1`) steps taken during `s` compressed shortcut iterations from `x`. -/
def shortcutOddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x => (if x % 2 = 1 then 1 else 0) + shortcutOddSteps s (shortcutStep x)

theorem shortcutOddSteps_add (a b x : Nat) :
    shortcutOddSteps (a + b) x = shortcutOddSteps a x + shortcutOddSteps b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [shortcutOddSteps, iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [shortcutOddSteps, iterShortcut]
    rw [ih (shortcutStep x), Nat.add_assoc]

private theorem evenSteps_add_sdw (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem oddSteps_add_sdw (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

theorem iterShortcut_pos (s x : Nat) (hx : 1 ≤ x) : 1 ≤ iterShortcut s x := by
  obtain ⟨k, hk⟩ := iterShortcut_embeds s x
  rw [← hk]
  exact iterCollatz_pos k x hx

/-- Whenever `iterCollatz k z` lands on an odd integer, standard Collatz evolution matches
    `evenSteps k z` compressed shortcut steps with identical odd-step count. -/
theorem iterCollatz_to_iterShortcut_of_end_odd (k z : Nat)
    (hend : (iterCollatz k z) % 2 = 1) :
    iterShortcut (evenSteps k z) z = iterCollatz k z ∧
    shortcutOddSteps (evenSteps k z) z = oddSteps k z := by
  refine Nat.strongRecOn
    (motive := fun k => ∀ z, (iterCollatz k z) % 2 = 1 →
      iterShortcut (evenSteps k z) z = iterCollatz k z ∧
      shortcutOddSteps (evenSteps k z) z = oddSteps k z) k ?_ z hend
  intro k ih z hz_end
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [iterShortcut, evenSteps, iterCollatz, shortcutOddSteps, oddSteps]
  · rcases Nat.mod_two_eq_zero_or_one z with hz_even | hz_odd
    · have h1_it : iterCollatz 1 z = shortcutStep z := by
        simp [iterCollatz, collatzStep, shortcutStep, hz_even]
      have h1_ev : evenSteps 1 z = 1 := by
        simp [evenSteps, iterCollatz, hz_even]
      have h1_od : oddSteps 1 z = 0 := by
        simp [oddSteps, iterCollatz, hz_even]
      have hsplit : k = 1 + (k - 1) := by omega
      have hk1_lt : k - 1 < k := by omega
      have hend' : (iterCollatz (k - 1) (shortcutStep z)) % 2 = 1 := by
        rw [← h1_it, ← iterCollatz_add, ← hsplit]
        exact hz_end
      obtain ⟨ih_it, ih_od⟩ := ih (k - 1) hk1_lt (shortcutStep z) hend'
      rw [hsplit, evenSteps_add_sdw, oddSteps_add_sdw, h1_it, h1_ev, h1_od, Nat.zero_add]
      refine ⟨?_, ?_⟩
      · rw [iterShortcut_add 1 (evenSteps (k - 1) (shortcutStep z)) z]
        change iterShortcut (evenSteps (k - 1) (shortcutStep z)) (shortcutStep z) = _
        rw [ih_it, ← h1_it, ← iterCollatz_add]
      · rw [shortcutOddSteps_add 1 (evenSteps (k - 1) (shortcutStep z)) z]
        have hsc1 : shortcutOddSteps 1 z = 0 := by
          simp [shortcutOddSteps, hz_even]
        rw [hsc1, Nat.zero_add]
        change shortcutOddSteps (evenSteps (k - 1) (shortcutStep z)) (shortcutStep z) = _
        exact ih_od
    · have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with hk_lt | hk_ge
        · have hk1 : k = 1 := by omega
          subst hk1
          have hc1 : iterCollatz 1 z = 3 * z + 1 := by
            simp only [iterCollatz]
            unfold collatzStep
            have hne : z % 2 ≠ 0 := by omega
            simp [hne]
          rw [hc1] at hz_end
          omega
        · exact hk_ge
      have hne : z % 2 ≠ 0 := by omega
      have hev1 : (3 * z + 1) % 2 = 0 := by omega
      have h1c : collatzStep z = 3 * z + 1 := by unfold collatzStep; simp [hne]
      have h2c : collatzStep (3 * z + 1) = (3 * z + 1) / 2 := by
        unfold collatzStep; simp [hev1]
      have h2_it : iterCollatz 2 z = shortcutStep z := by
        simp only [iterCollatz, h1c, h2c]
        unfold shortcutStep
        simp [hne]
      have h2_ev : evenSteps 2 z = 1 := by
        simp [evenSteps, iterCollatz, h1c, hne, hev1]
      have h2_od : oddSteps 2 z = 1 := by
        simp [oddSteps, iterCollatz, h1c, hne, hev1]
      have hsplit : k = 2 + (k - 2) := by omega
      have hk2_lt : k - 2 < k := by omega
      have hend' : (iterCollatz (k - 2) (shortcutStep z)) % 2 = 1 := by
        rw [← h2_it, ← iterCollatz_add, ← hsplit]
        exact hz_end
      obtain ⟨ih_it, ih_od⟩ := ih (k - 2) hk2_lt (shortcutStep z) hend'
      rw [hsplit, evenSteps_add_sdw, oddSteps_add_sdw, h2_it, h2_ev, h2_od]
      refine ⟨?_, ?_⟩
      · rw [iterShortcut_add 1 (evenSteps (k - 2) (shortcutStep z)) z]
        change iterShortcut (evenSteps (k - 2) (shortcutStep z)) (shortcutStep z) = _
        rw [ih_it, ← h2_it, ← iterCollatz_add]
      · rw [shortcutOddSteps_add 1 (evenSteps (k - 2) (shortcutStep z)) z]
        have hsc1 : shortcutOddSteps 1 z = 1 := by
          simp [shortcutOddSteps, hz_odd]
        rw [hsc1]
        change 1 + shortcutOddSteps (evenSteps (k - 2) (shortcutStep z)) (shortcutStep z) = _
        rw [ih_od]

private theorem exists_odd_iterate_in_cycle_sdw (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    ∃ a, a < p ∧ (iterCollatz a n) % 2 = 1 := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have aux : ∀ k, 1 ≤ oddSteps k n → ∃ a, a < k ∧ (iterCollatz a n) % 2 = 1 := by
    intro k
    induction k with
    | zero => intro hm; simp [oddSteps] at hm
    | succ k ih =>
      intro hm
      simp only [oddSteps] at hm
      rcases Nat.mod_two_eq_zero_or_one (iterCollatz k n) with hpar | hpar
      · have hk : 1 ≤ oddSteps k n := by split at hm <;> omega
        obtain ⟨a, ha_lt, ha_odd⟩ := ih hk
        exact ⟨a, by omega, ha_odd⟩
      · exact ⟨k, by omega, hpar⟩
  exact aux p hodd

private theorem cycle_rotate_preserves_stats (n p a : Nat) (hcyc : iterCollatz p n = n) :
    iterCollatz p (iterCollatz a n) = iterCollatz a n ∧
    oddSteps p (iterCollatz a n) = oddSteps p n ∧
    evenSteps p (iterCollatz a n) = evenSteps p n := by
  have hcyc_x : iterCollatz p (iterCollatz a n) = iterCollatz a n := by
    calc
      iterCollatz p (iterCollatz a n) = iterCollatz (a + p) n := (iterCollatz_add a p n).symm
      _ = iterCollatz (p + a) n := by rw [Nat.add_comm]
      _ = iterCollatz a (iterCollatz p n) := iterCollatz_add p a n
      _ = iterCollatz a n := by rw [hcyc]
  have hodd_x : oddSteps p (iterCollatz a n) = oddSteps p n := by
    have h1 : oddSteps (a + p) n = oddSteps a n + oddSteps p (iterCollatz a n) :=
      oddSteps_add_sdw a p n
    have h2 : oddSteps (p + a) n = oddSteps p n + oddSteps a (iterCollatz p n) :=
      oddSteps_add_sdw p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  have heven_x : evenSteps p (iterCollatz a n) = evenSteps p n := by
    have h1 : evenSteps (a + p) n = evenSteps a n + evenSteps p (iterCollatz a n) :=
      evenSteps_add_sdw a p n
    have h2 : evenSteps (p + a) n = evenSteps p n + evenSteps a (iterCollatz p n) :=
      evenSteps_add_sdw p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  exact ⟨hcyc_x, hodd_x, heven_x⟩

/-- Every Collatz cycle rotates to an odd vertex `x` closing an exact compressed shortcut cycle
    of length `evenSteps p n ≥ 1` with `shortcutOddSteps (evenSteps p n) x = oddSteps p n`. -/
theorem collatz_cycle_to_shortcut_cycle (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    ∃ (r x : Nat),
      r < p ∧ iterCollatz r n = x ∧ 1 ≤ x ∧ x % 2 = 1 ∧ 1 ≤ evenSteps p n ∧
      iterCollatz p x = x ∧
      evenSteps p x = evenSteps p n ∧
      oddSteps p x = oddSteps p n ∧
      iterShortcut (evenSteps p n) x = x ∧
      shortcutOddSteps (evenSteps p n) x = oddSteps p n := by
  obtain ⟨r, hr_lt, hr_odd⟩ := exists_odd_iterate_in_cycle_sdw n p hn hp hcyc
  let x := iterCollatz r n
  have hx_pos : 1 ≤ x := iterCollatz_pos r n hn
  obtain ⟨hcyc_x, hodd_x, heven_x⟩ := cycle_rotate_preserves_stats n p r hcyc
  have hev_pos : 1 ≤ evenSteps p n := by
    have _ := cycle_has_odd_step n p hn hp hcyc
    have hratio := cycle_ratio_bound n p hn hp hcyc
    rcases Nat.eq_zero_or_pos (evenSteps p n) with hev0 | hevpos
    · rw [hev0] at hratio
      have hpow : 3 ^ 1 ≤ 3 ^ oddSteps p n := by
        have hsplit : oddSteps p n = 1 + (oddSteps p n - 1) := by omega
        rw [hsplit, Nat.pow_add]
        have hpos : 1 ≤ 3 ^ (oddSteps p n - 1) := one_le_pow_pos 3 _ (by omega)
        omega
      omega
    · exact hevpos
  have hpx_odd : (iterCollatz p x) % 2 = 1 := by rw [hcyc_x]; exact hr_odd
  obtain ⟨hsc_it, hsc_od⟩ := iterCollatz_to_iterShortcut_of_end_odd p x hpx_odd
  dsimp only [x] at hsc_it hsc_od
  rw [hcyc_x] at hsc_it
  rw [heven_x] at hsc_it hsc_od
  rw [hodd_x] at hsc_od
  exact ⟨r, x, hr_lt, rfl, hx_pos, hr_odd, hev_pos, hcyc_x, heven_x, hodd_x, hsc_it, hsc_od⟩

private theorem two_pow_lt_three_pow_sdw (s : Nat) (hs : 1 ≤ s) : 2 ^ s < 3 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero => decide
    | succ s' =>
      have hsub := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem not_allOdd_in_shortcut_cycle (S x : Nat) (hS : 1 ≤ S)
    (hcyc : iterShortcut S x = x) : ¬ AllOddSteps S x := by
  intro hodd
  have hrise := steiner_rising_chain S x hodd
  rw [hcyc] at hrise
  have hlt := two_pow_lt_three_pow_sdw S hS
  have hm := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < x + 1)
  omega

private theorem not_AllOddSteps_exists_even :
    ∀ (s x : Nat), ¬ AllOddSteps s x → ∃ j, j < s ∧ (iterShortcut j x) % 2 = 0 := by
  intro s
  induction s with
  | zero =>
    intro x hnot
    exfalso
    exact hnot trivial
  | succ s ih =>
    intro x hnot
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
    · exact ⟨0, by omega, by simpa [iterShortcut] using hx0⟩
    · have hnot_sub : ¬ AllOddSteps s (shortcutStep x) := by
        intro hsub
        exact hnot ⟨hx1, hsub⟩
      obtain ⟨j, hj_lt, hj_ev⟩ := ih (shortcutStep x) hnot_sub
      exact ⟨j + 1, by omega, by simpa [iterShortcut] using hj_ev⟩

private theorem exists_even_to_odd_transition (x b : Nat) :
    ∀ a, a ≤ b → (iterShortcut a x) % 2 = 0 → (iterShortcut b x) % 2 = 1 →
      ∃ t, a ≤ t ∧ t < b ∧ (iterShortcut t x) % 2 = 0 ∧ (iterShortcut (t + 1) x) % 2 = 1 := by
  have aux : ∀ d a, a + d = b → (iterShortcut a x) % 2 = 0 → (iterShortcut b x) % 2 = 1 →
      ∃ t, a ≤ t ∧ t < b ∧ (iterShortcut t x) % 2 = 0 ∧ (iterShortcut (t + 1) x) % 2 = 1 := by
    intro d
    induction d with
    | zero =>
      intro a had ha hb
      have : a = b := by omega
      subst this
      omega
    | succ d ih =>
      intro a had ha hb
      rcases Nat.mod_two_eq_zero_or_one (iterShortcut (a + 1) x) with h1_even | h1_odd
      · obtain ⟨t, ht_ge, ht_lt, ht0, ht1⟩ := ih (a + 1) (by omega) h1_even hb
        exact ⟨t, by omega, ht_lt, ht0, ht1⟩
      · exact ⟨a, Nat.le_refl a, by omega, ha, h1_odd⟩
  intro a hab ha hb
  exact aux (b - a) a (by omega) ha hb

private theorem split_odd_prefix :
    ∀ (k x : Nat), x % 2 = 1 → (iterShortcut k x) % 2 = 0 →
      ∃ a, 1 ≤ a ∧ a ≤ k ∧ AllOddSteps a x ∧ (iterShortcut a x) % 2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx hk
    simp [iterShortcut] at hk
    omega
  | succ k ih =>
    intro x hx hk
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep x) with hs0 | hs1
    · refine ⟨1, by omega, by omega, ?_, hs0⟩
      exact ⟨hx, trivial⟩
    · have hk' : (iterShortcut k (shortcutStep x)) % 2 = 0 := hk
      obtain ⟨a', ha'_pos, ha'_le, hodd', hev'⟩ := ih (shortcutStep x) hs1 hk'
      refine ⟨a' + 1, by omega, by omega, ⟨hx, hodd'⟩, ?_⟩
      simpa [iterShortcut] using hev'

private theorem split_even_prefix :
    ∀ (r y : Nat), y % 2 = 0 →
      AllEvenSteps r y ∨ ∃ b, 1 ≤ b ∧ b < r ∧ AllEvenSteps b y ∧ (iterShortcut b y) % 2 = 1 := by
  intro r
  induction r with
  | zero =>
    intro y _
    exact Or.inl trivial
  | succ r ih =>
    intro y hy
    cases r with
    | zero =>
      exact Or.inl ⟨hy, trivial⟩
    | succ r' =>
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep y) with hs0 | hs1
      · rcases ih (shortcutStep y) hs0 with hleft | ⟨b', hb'_pos, hb'_lt, hev', hodd'⟩
        · exact Or.inl ⟨hy, hleft⟩
        · refine Or.inr ⟨b' + 1, by omega, by omega, ⟨hy, hev'⟩, ?_⟩
          simpa [iterShortcut] using hodd'
      · exact Or.inr ⟨1, by omega, by omega, ⟨hy, trivial⟩, hs1⟩

private theorem exists_valid_circuits_of_boundary :
    ∀ (S x₀ : Nat), 1 ≤ S → x₀ % 2 = 1 → (iterShortcut (S - 1) x₀) % 2 = 0 →
      ∃ cs : List (Nat × Nat), cs ≠ [] ∧ ValidCircuits cs x₀ ∧ totalStepsCircuits cs = S := by
  intro S
  refine Nat.strongRecOn (motive := fun S => ∀ x₀,
    1 ≤ S → x₀ % 2 = 1 → (iterShortcut (S - 1) x₀) % 2 = 0 →
      ∃ cs : List (Nat × Nat), cs ≠ [] ∧ ValidCircuits cs x₀ ∧ totalStepsCircuits cs = S) S ?_
  intro S ih x₀ hS hx₀ hlast
  rcases Nat.lt_or_ge S 2 with hS_lt | hS_ge
  · have hS1 : S = 1 := by omega
    subst hS1
    simp [iterShortcut] at hlast
    omega
  · obtain ⟨a, ha_pos, ha_le, hodd_a, hev_a⟩ :=
      split_odd_prefix (S - 1) x₀ hx₀ hlast
    let y := iterShortcut a x₀
    let R := S - a
    have hR_pos : 1 ≤ R := by omega
    rcases split_even_prefix R y hev_a with h_all_even | ⟨b, hb_pos, hb_lt, heven_b, hodd_b⟩
    · refine ⟨[(a, R)], ?_, ?_, ?_⟩
      · intro hnil; cases hnil
      · exact ⟨ha_pos, hR_pos, hodd_a, h_all_even, trivial⟩
      · simp only [totalStepsCircuits, Nat.add_zero]
        omega
    · let x' := iterShortcut (a + b) x₀
      let S' := S - (a + b)
      have hx'_eq : x' = iterShortcut b y := iterShortcut_add a b x₀
      have hx'_odd : x' % 2 = 1 := by rw [hx'_eq]; exact hodd_b
      have hS'_pos : 1 ≤ S' := by omega
      have hS'_lt : S' < S := by omega
      have hsplit_idx : (a + b) + (S' - 1) = S - 1 := by omega
      have hlast' : (iterShortcut (S' - 1) x') % 2 = 0 := by
        dsimp [x']
        rw [← iterShortcut_add, hsplit_idx]
        exact hlast
      obtain ⟨rest, _, hvalid_rest, hsteps_rest⟩ := ih S' hS'_lt x' hS'_pos hx'_odd hlast'
      refine ⟨(a, b) :: rest, ?_, ?_, ?_⟩
      · intro hnil; cases hnil
      · exact ⟨ha_pos, hb_pos, hodd_a, heven_b, hvalid_rest⟩
      · simp only [totalStepsCircuits]
        omega

private theorem rising_chain_embeds_collatz_sdw (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x ∧
    oddSteps (2 * a) x = a ∧
    evenSteps (2 * a) x = a := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have hne : x % 2 ≠ 0 := by omega
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; simp [hne]
    have hev1 : (3 * x + 1) % 2 = 0 := by omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; simp [hev1]
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; simp [hne]
    have htwo_iter : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have htwo_odd : oddSteps 2 x = 1 := by simp [oddSteps, iterCollatz, h1, hne, hev1]
    have htwo_ev : evenSteps 2 x = 1 := by simp [evenSteps, iterCollatz, h1, hne, hev1]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep x) hrest
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, oddSteps_add_sdw, evenSteps_add_sdw,
        htwo_iter, htwo_odd, htwo_ev, hi, ho, he]
    exact ⟨rfl, by omega, by omega⟩

private theorem falling_chain_embeds_collatz_sdw (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y ∧
    oddSteps b y = 0 ∧
    evenSteps b y = b := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; simp [hyeven]
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hyeven]
    have hone_iter : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have hone_odd : oddSteps 1 y = 0 := by simp [oddSteps, iterCollatz, hyeven]
    have hone_ev : evenSteps 1 y = 1 := by simp [evenSteps, iterCollatz, hyeven]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep y) hrest
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, oddSteps_add_sdw, evenSteps_add_sdw,
        hone_iter, hone_odd, hone_ev, hi, ho, he]
    have hsc : iterShortcut (1 + b) y = iterShortcut b (shortcutStep y) := by
      rw [iterShortcut_add 1 b y]
      rfl
    rw [hsc]
    exact ⟨rfl, by omega, by omega⟩

private theorem circuits_embed_collatz_sdw (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x ∧
    oddSteps (totalCollatzPeriodCircuits cs) x = totalOddCircuits cs ∧
    evenSteps (totalCollatzPeriodCircuits cs) x = totalStepsCircuits cs := by
  induction cs generalizing x with
  | nil =>
    simp [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits,
      iterCollatz, iterShortcut, oddSteps, evenSteps]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    obtain ⟨hr1, hr2, hr3⟩ := rising_chain_embeds_collatz_sdw a x hodd
    obtain ⟨hf1, hf2, hf3⟩ := falling_chain_embeds_collatz_sdw b (iterShortcut a x) heven
    obtain ⟨ih1, ih2, ih3⟩ := ih (iterShortcut (a + b) x) hrest
    have hstep_it : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr1, hf1, ← iterShortcut_add]
    have hstep_o : oddSteps (2 * a + b) x = a := by
      rw [oddSteps_add_sdw, hr1, hr2, hf2, Nat.add_zero]
    have hstep_e : evenSteps (2 * a + b) x = a + b := by
      rw [evenSteps_add_sdw, hr1, hr3, hf3]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits]
    rw [iterCollatz_add, oddSteps_add_sdw, evenSteps_add_sdw,
        hstep_it, hstep_o, hstep_e, ih1, ih2, ih3, ← iterShortcut_add]
    exact ⟨rfl, rfl, rfl⟩

/-- Canonical `m`-Circuit Decomposition Theorem:
    EVERY nontrivial Collatz cycle `(n, p)` rotates to an `even → odd` boundary `x₀` and
    factors canonically into a non-empty list of rising-falling circuits `cs` with exact period,
    odd count, and shortcut count invariants. -/
theorem canonical_circuit_decomposition (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ (x₀ : Nat) (cs : List (Nat × Nat)),
      cs ≠ [] ∧
      1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4) ∧
      ValidCircuits cs x₀ ∧
      iterShortcut (totalStepsCircuits cs) x₀ = x₀ ∧
      totalOddCircuits cs = oddSteps p n ∧
      totalStepsCircuits cs = evenSteps p n ∧
      totalCollatzPeriodCircuits cs = p := by
  obtain ⟨r, x, _, hrx, hx_pos, hx_odd, hS_pos, hcyc_x, heven_x, hodd_x, hsc_x, _⟩ :=
    collatz_cycle_to_shortcut_cycle n p hn hp hcyc
  let S := evenSteps p n
  have hnot_all_odd := not_allOdd_in_shortcut_cycle S x hS_pos hsc_x
  obtain ⟨j, hj_lt, hj_even⟩ := not_AllOddSteps_exists_even S x hnot_all_odd
  have hS_odd : (iterShortcut S x) % 2 = 1 := by rw [hsc_x]; exact hx_odd
  obtain ⟨t, _, _, ht_even, ht_odd⟩ :=
    exists_even_to_odd_transition x S j (by omega) hj_even hS_odd
  let x₀ := iterShortcut (t + 1) x
  have hx₀_pos : 1 ≤ x₀ := iterShortcut_pos (t + 1) x hx_pos
  have hsc_x₀ : iterShortcut S x₀ = x₀ := by
    dsimp [x₀]
    rw [← iterShortcut_add, Nat.add_comm (t + 1) S, iterShortcut_add, hsc_x]
  have hlast_x₀ : (iterShortcut (S - 1) x₀) % 2 = 0 := by
    have hsum : (t + 1) + (S - 1) = S + t := by omega
    dsimp [x₀]
    rw [← iterShortcut_add, hsum, iterShortcut_add, hsc_x]
    exact ht_even
  obtain ⟨cs, hcs_ne, hvalid, hsteps_cs⟩ :=
    exists_valid_circuits_of_boundary S x₀ hS_pos ht_odd hlast_x₀
  have hsc_cs : iterShortcut (totalStepsCircuits cs) x₀ = x₀ := by
    rw [hsteps_cs]
    exact hsc_x₀
  obtain ⟨u, hu⟩ := iterShortcut_embeds (t + 1) x
  have hx₀_nontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4) := by
    intro htriv
    have hreach_x₀ : CollatzReachesOne x₀ := by
      rcases htriv with heq1 | heq2 | heq4
      · exact ⟨0, heq1⟩
      · exact ⟨1, by rw [heq2]; rfl⟩
      · exact ⟨2, by rw [heq4]; rfl⟩
    obtain ⟨w, hw⟩ := hreach_x₀
    have hreach_n : CollatzReachesOne n :=
      ⟨r + (u + w), by rw [iterCollatz_add, hrx, iterCollatz_add, hu]; exact hw⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  obtain ⟨hcyc_x₀, hodd_x₀, heven_x₀⟩ := cycle_rotate_preserves_stats x p u hcyc_x
  rw [hu] at hcyc_x₀ hodd_x₀ heven_x₀
  rw [hodd_x] at hodd_x₀
  rw [heven_x] at heven_x₀
  have hP_end : (iterCollatz (totalCollatzPeriodCircuits cs) x₀) % 2 = 1 := by
    obtain ⟨hc1, _, _⟩ := circuits_embed_collatz_sdw cs x₀ hvalid
    rw [hc1, hsc_cs]
    exact ht_odd
  obtain ⟨_, hP_osc⟩ :=
    iterCollatz_to_iterShortcut_of_end_odd (totalCollatzPeriodCircuits cs) x₀ hP_end
  obtain ⟨_, hcs_odd, hcs_ev⟩ := circuits_embed_collatz_sdw cs x₀ hvalid
  rw [hcs_ev, hcs_odd] at hP_osc
  have hp_end : (iterCollatz p x₀) % 2 = 1 := by rw [hcyc_x₀]; exact ht_odd
  obtain ⟨_, hp_osc⟩ := iterCollatz_to_iterShortcut_of_end_odd p x₀ hp_end
  rw [heven_x₀, hodd_x₀] at hp_osc
  have hA_eq : totalOddCircuits cs = oddSteps p n := by
    rw [← hP_osc, hsteps_cs, hp_osc]
  have hP_eq : totalCollatzPeriodCircuits cs = p := by
    have hsum1 := evenSteps_add_oddSteps (totalCollatzPeriodCircuits cs) x₀
    have hsum2 := evenSteps_add_oddSteps p n
    rw [hcs_ev, hcs_odd, hsteps_cs, hA_eq] at hsum1
    omega
  exact ⟨x₀, cs, hcs_ne, hx₀_pos, ht_odd, hx₀_nontriv, hvalid, hsc_cs, hA_eq, hsteps_cs, hP_eq⟩

private theorem pow_le_pow_left_sdw {x y m : Nat} (h : x ≤ y) : x ^ m ≤ y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- General `m`-Circuit Linear-Form Squeeze (`1 ≤ m ≤ 500,001`):
    any nontrivial `m`-circuit cycle satisfies `2^S * (500002 - m) ≤ 3^A * 500002` and
    `(2^S - 3^A) * (500002 - m) ≤ 3^A * m`. -/
theorem m_circuit_linear_form_squeeze (cs : List (Nat × Nat)) (n : Nat)
    (hnonempty : cs ≠ []) (hm_le : cs.length ≤ 500001) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (500002 - cs.length) ≤ 3 ^ totalOddCircuits cs * 500002 ∧
    (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (500002 - cs.length) ≤
      3 ^ totalOddCircuits cs * cs.length := by
  obtain ⟨hratio, hsand⟩ :=
    simons_de_weger_m_circuit_sandwich cs n hnonempty hn hv hcyc hnontriv
  have hbern := bernoulli_nat_pow 500002 cs.length (by omega)
  have h501 : 500002 - 1 = 500001 := rfl
  rw [h501] at hbern
  have hmul1 :
      2 ^ totalStepsCircuits cs * (500002 - cs.length) * 500001 ^ cs.length ≤
        3 ^ totalOddCircuits cs * 500002 * 500001 ^ cs.length := by
    have hL :
        2 ^ totalStepsCircuits cs * (500002 - cs.length) * 500001 ^ cs.length =
          (2 ^ totalStepsCircuits cs * 500001 ^ cs.length) * (500002 - cs.length) :=
      Nat.mul_right_comm _ _ _
    have hm_a :
        (2 ^ totalStepsCircuits cs * 500001 ^ cs.length) * (500002 - cs.length) ≤
          (3 ^ totalOddCircuits cs * 500002 ^ cs.length) * (500002 - cs.length) :=
      Nat.mul_le_mul_right _ hsand
    have hmid :
        (3 ^ totalOddCircuits cs * 500002 ^ cs.length) * (500002 - cs.length) =
          3 ^ totalOddCircuits cs * (500002 ^ cs.length * (500002 - cs.length)) :=
      Nat.mul_assoc _ _ _
    have hm_b :
        3 ^ totalOddCircuits cs * (500002 ^ cs.length * (500002 - cs.length)) ≤
          3 ^ totalOddCircuits cs * (500002 * 500001 ^ cs.length) :=
      Nat.mul_le_mul_left _ hbern
    have hR :
        3 ^ totalOddCircuits cs * (500002 * 500001 ^ cs.length) =
          3 ^ totalOddCircuits cs * 500002 * 500001 ^ cs.length :=
      (Nat.mul_assoc _ _ _).symm
    calc
      2 ^ totalStepsCircuits cs * (500002 - cs.length) * 500001 ^ cs.length
          = (2 ^ totalStepsCircuits cs * 500001 ^ cs.length) * (500002 - cs.length) := hL
      _ ≤ (3 ^ totalOddCircuits cs * 500002 ^ cs.length) * (500002 - cs.length) := hm_a
      _ = 3 ^ totalOddCircuits cs * (500002 ^ cs.length * (500002 - cs.length)) := hmid
      _ ≤ 3 ^ totalOddCircuits cs * (500002 * 500001 ^ cs.length) := hm_b
      _ = 3 ^ totalOddCircuits cs * 500002 * 500001 ^ cs.length := hR
  have hpos_pow : 0 < 500001 ^ cs.length := one_le_pow_pos 500001 cs.length (by omega)
  have hlinear : 2 ^ totalStepsCircuits cs * (500002 - cs.length) ≤ 3 ^ totalOddCircuits cs * 500002 :=
    Nat.le_of_mul_le_mul_right hmul1 hpos_pow
  have hdiff :
      (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (500002 - cs.length) ≤
        3 ^ totalOddCircuits cs * cs.length := by
    rw [Nat.sub_mul]
    have h1 : 3 ^ totalOddCircuits cs * (500002 - cs.length) + 3 ^ totalOddCircuits cs * cs.length =
        3 ^ totalOddCircuits cs * 500002 := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2 : 3 ^ totalOddCircuits cs * (500002 - cs.length) ≤
        2 ^ totalStepsCircuits cs * (500002 - cs.length) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hratio)
    omega
  exact ⟨hratio, hlinear, hdiff⟩

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054_sdw :
    2 ^ 1054 < 3 ^ 665 ∧ 3 ^ 665 * 22906 < 2 ^ 1054 * 22907 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem bernoulli_7352_665 :
    7352 ^ 665 * 6687 ≤ 7352 * 7351 ^ 665 := by
  have h := bernoulli_nat_pow 7352 665 (by decide)
  have h1 : 7352 - 665 = 6687 := rfl
  have h2 : 7352 - 1 = 7351 := rfl
  rw [h1, h2] at h
  exact h

private theorem sdw_68_num_contra :
    7352 * 22907 * 22907 < 2 * (17007 * 17007) * 6687 := by
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem sdw_68_excl (A S : Nat) (hlt_A : A < 11801)
    (hsand7352 : 2 ^ S * 7351 ≤ 3 ^ A * 7352)
    (hgap : 1054 * A + 1 ≤ 665 * S) : False := by
  have hp1 : (2 ^ S * 7351) ^ 665 ≤ (3 ^ A * 7352) ^ 665 :=
    pow_le_pow_left_sdw hsand7352
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm S 665, Nat.mul_comm A 665] at hp1
  have hconv_A : (3 ^ 665 * 22906) ^ A ≤ (2 ^ 1054 * 22907) ^ A :=
    pow_le_pow_left_sdw (Nat.le_of_lt conv_665_1054_sdw.2)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hconv_A
  have hL_mul :
      2 ^ (665 * S) * 7351 ^ 665 * 22906 ^ A ≤
        (3 ^ (665 * A) * 7352 ^ 665) * 22906 ^ A :=
    Nat.mul_le_mul_right (22906 ^ A) hp1
  have hR_mul :
      (3 ^ (665 * A) * 7352 ^ 665) * 22906 ^ A ≤
        (2 ^ (1054 * A) * 22907 ^ A) * 7352 ^ 665 := by
    have hm := Nat.mul_le_mul_right (7352 ^ 665) hconv_A
    calc
      (3 ^ (665 * A) * 7352 ^ 665) * 22906 ^ A
          = (3 ^ (665 * A) * 22906 ^ A) * 7352 ^ 665 := Nat.mul_right_comm _ _ _
      _ ≤ (2 ^ (1054 * A) * 22907 ^ A) * 7352 ^ 665 := hm
  have hcomb := Nat.le_trans hL_mul hR_mul
  have hsplitD : 665 * S = 1054 * A + (665 * S - 1054 * A) := by omega
  have hD_pos : 1 ≤ 665 * S - 1054 * A := by omega
  have h2D : 2 ≤ 2 ^ (665 * S - 1054 * A) := by
    have hsplit1 : 665 * S - 1054 * A = 1 + (665 * S - 1054 * A - 1) := by omega
    rw [hsplit1, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (665 * S - 1054 * A - 1) := one_le_pow_pos 2 _ (by omega)
    have h21 : 2 ^ 1 = 2 := rfl
    omega
  rw [hsplitD, Nat.pow_add] at hcomb
  have hreL :
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 7351 ^ 665 * 22906 ^ A =
        2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 7351 ^ 665) := by
    calc
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 7351 ^ 665 * 22906 ^ A
          = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 7351 ^ 665 * 22906 ^ A) := by
              rw [Nat.mul_assoc (2 ^ (1054 * A)), Nat.mul_assoc (2 ^ (1054 * A))]
      _ = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 7351 ^ 665) := by
              rw [Nat.mul_right_comm (2 ^ (665 * S - 1054 * A))]
  have hreR :
      (2 ^ (1054 * A) * 22907 ^ A) * 7352 ^ 665 =
        2 ^ (1054 * A) * (22907 ^ A * 7352 ^ 665) := Nat.mul_assoc _ _ _
  rw [hreL, hreR] at hcomb
  have hpos2 : 0 < 2 ^ (1054 * A) := one_le_pow_pos 2 (1054 * A) (by omega)
  have hcancel := Nat.le_of_mul_le_mul_left hcomb hpos2
  have h2cancel :
      2 * 22906 ^ A * 7351 ^ 665 ≤
        2 ^ (665 * S - 1054 * A) * 22906 ^ A * 7351 ^ 665 :=
    Nat.mul_le_mul_right (7351 ^ 665) (Nat.mul_le_mul_right (22906 ^ A) h2D)
  have h_core : 2 * 22906 ^ A * 7351 ^ 665 ≤ 22907 ^ A * 7352 ^ 665 :=
    Nat.le_trans h2cancel hcancel
  have hbernA := bernoulli_nat_pow_sq 22907 A (by omega)
  have ha_low1 : 17007 ≤ 22907 - A / 2 := by omega
  have ha_low2 : 17007 ≤ 22907 - (A - A / 2) := by omega
  have ha_prod : 17007 * 17007 ≤ (22907 - A / 2) * (22907 - (A - A / 2)) :=
    Nat.mul_le_mul ha_low1 ha_low2
  have hbernA' : 22907 ^ A * (17007 * 17007) ≤ (22907 * 22907) * 22906 ^ A :=
    Nat.le_trans (Nat.mul_le_mul_left (22907 ^ A) ha_prod) hbernA
  have hbernB := bernoulli_7352_665
  have hp_ab :
      (22907 ^ A * (17007 * 17007)) * (7352 ^ 665 * 6687) ≤
        ((22907 * 22907) * 22906 ^ A) * (7352 * 7351 ^ 665) :=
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
      2 * (((22907 * 22907) * 22906 ^ A) * (7352 * 7351 ^ 665)) ≤
        (7352 * 22907 * 22907) * (22907 ^ A * 7352 ^ 665) := by
    have h_core' := Nat.mul_le_mul_left (7352 * 22907 * 22907) h_core
    have hl_eq :
        2 * (((22907 * 22907) * 22906 ^ A) * (7352 * 7351 ^ 665)) =
          (7352 * 22907 * 22907) * (2 * 22906 ^ A * 7351 ^ 665) := by
      have pA :
          ((22907 * 22907) * 22906 ^ A) * (7352 * 7351 ^ 665) =
            (7352 * (22907 * 22907)) * (22906 ^ A * 7351 ^ 665) := by
        calc
          ((22907 * 22907) * 22906 ^ A) * (7352 * 7351 ^ 665)
              = (22907 * 22907) * (22906 ^ A * (7352 * 7351 ^ 665)) := Nat.mul_assoc _ _ _
          _ = (22907 * 22907) * (7352 * (22906 ^ A * 7351 ^ 665)) := by
                rw [Nat.mul_left_comm (22906 ^ A)]
          _ = (7352 * (22907 * 22907)) * (22906 ^ A * 7351 ^ 665) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (22907 * 22907) 7352]
      rw [pA, Nat.mul_left_comm 2 (7352 * (22907 * 22907)),
          ← Nat.mul_assoc 7352 22907 22907,
          ← Nat.mul_assoc 2 (22906 ^ A) (7351 ^ 665)]
    rw [hl_eq]
    exact h_core'
  have hreL2 :
      2 * ((22907 ^ A * (17007 * 17007)) * (7352 ^ 665 * 6687)) =
        (2 * (17007 * 17007) * 6687) * (22907 ^ A * 7352 ^ 665) := by
    rw [mul_four_swap (22907 ^ A) (17007 * 17007) (7352 ^ 665) 6687,
        ← Nat.mul_assoc 2, ← Nat.mul_assoc 2 (17007 * 17007) 6687]
  rw [hreL2] at hp_2
  have hcomb2 := Nat.le_trans hp_2 h_scale_core
  have hposA : 0 < 22907 ^ A := one_le_pow_pos 22907 A (by omega)
  have hposB : 0 < 7352 ^ 665 := one_le_pow_pos 7352 665 (by omega)
  have hposR : 0 < 22907 ^ A * 7352 ^ 665 := Nat.mul_pos hposA hposB
  have hfinal := Nat.le_of_mul_le_mul_right hcomb2 hposR
  exact Nat.not_le_of_lt sdw_68_num_contra hfinal

private theorem totalCollatzPeriod_eq_sum_sdw (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits, ih]
    omega

/-- Unconditional Simons–de Weger `m ≤ 68` Circuits Theorem:
    combining `nontrivial_cycle_all_ge_500001` with `m_circuit_linear_form_squeeze` (`m ≤ 68`),
    `(665, 1054)`, and Bernoulli amplification proves that ANY nontrivial Collatz cycle
    with at most `68` canonical circuits satisfies **`11,801 ≤ oddSteps`**, **`18,705 ≤ evenSteps`**,
    and Collatz period **`30,506 ≤ p`**. -/
theorem simons_de_weger_68_circuits_bound (cs : List (Nat × Nat)) (n : Nat)
    (hnonempty : cs ≠ []) (hm68 : cs.length ≤ 68) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    11801 ≤ totalOddCircuits cs ∧
    18705 ≤ totalStepsCircuits cs ∧
    30506 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨hratio, hlin, _⟩ :=
    m_circuit_linear_form_squeeze cs n hnonempty (by omega) hn hv hcyc hnontriv
  have hA_pos : 1 ≤ totalOddCircuits cs := by
    cases cs with
    | nil => contradiction
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, _⟩ := hv
      simp only [totalOddCircuits]
      omega
  have hgap : 1054 * totalOddCircuits cs + 1 ≤ 665 * totalStepsCircuits cs :=
    stern_brocot_lower_conv_step 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos conv_665_1054_sdw.1 hratio
  have hratio_68 : 500002 * 7351 ≤ (500002 - cs.length) * 7352 := by
    have h499934 : 500002 * 7351 ≤ 499934 * 7352 := by decide
    have hle : 499934 ≤ 500002 - cs.length := by omega
    exact Nat.le_trans h499934 (Nat.mul_le_mul_right 7352 hle)
  have h7352 : 2 ^ totalStepsCircuits cs * 7351 ≤ 3 ^ totalOddCircuits cs * 7352 := by
    have hm1 := Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hratio_68
    have hm2 := Nat.mul_le_mul_right 7352 hlin
    have hL : 2 ^ totalStepsCircuits cs * (500002 * 7351) =
        500002 * (2 ^ totalStepsCircuits cs * 7351) := by
      rw [Nat.mul_left_comm]
    have hmid1 : 2 ^ totalStepsCircuits cs * ((500002 - cs.length) * 7352) =
        (2 ^ totalStepsCircuits cs * (500002 - cs.length)) * 7352 :=
      (Nat.mul_assoc _ _ _).symm
    have hR : (3 ^ totalOddCircuits cs * 500002) * 7352 =
        500002 * (3 ^ totalOddCircuits cs * 7352) := by
      calc
        (3 ^ totalOddCircuits cs * 500002) * 7352
            = (500002 * 3 ^ totalOddCircuits cs) * 7352 := by rw [Nat.mul_comm _ 500002]
        _ = 500002 * (3 ^ totalOddCircuits cs * 7352) := Nat.mul_assoc _ _ _
    have hcomb : 500002 * (2 ^ totalStepsCircuits cs * 7351) ≤
        500002 * (3 ^ totalOddCircuits cs * 7352) := by
      calc
        500002 * (2 ^ totalStepsCircuits cs * 7351)
            = 2 ^ totalStepsCircuits cs * (500002 * 7351) := hL.symm
        _ ≤ 2 ^ totalStepsCircuits cs * ((500002 - cs.length) * 7352) := hm1
        _ = (2 ^ totalStepsCircuits cs * (500002 - cs.length)) * 7352 := hmid1
        _ ≤ (3 ^ totalOddCircuits cs * 500002) * 7352 := hm2
        _ = 500002 * (3 ^ totalOddCircuits cs * 7352) := hR
    exact Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 500002)
  have hA_ge : 11801 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 11801 with hlt | hge
    · exact False.elim (sdw_68_excl (totalOddCircuits cs) (totalStepsCircuits cs) hlt h7352 hgap)
    · exact hge
  have hS_ge : 18705 ≤ totalStepsCircuits cs := by omega
  have hP_eq := totalCollatzPeriod_eq_sum_sdw cs
  have hP_ge : 30506 ≤ totalCollatzPeriodCircuits cs := by omega
  exact ⟨hA_ge, hS_ge, hP_ge⟩

/-- Predicate forcing every circuit in `cs` to begin with at least `B` consecutive odd steps. -/
def AllCircuitsRiseAtLeast (B : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, _) :: rest => B ≤ a ∧ AllCircuitsRiseAtLeast B rest

private theorem one_circuit_upper_min_step (B a b x : Nat) (_hB : 1 ≤ B) (hBa : B ≤ a)
    (_hb : 1 ≤ b) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * (2 ^ B - 1) * iterShortcut (a + b) x ≤ 3 ^ a * 2 ^ B * x := by
  have hmin_a : 2 ^ a - 1 ≤ x := circuit_local_min_divisibility a x hodd
  have hmono : 2 ^ B ≤ 2 ^ a := two_pow_mono_le hBa
  have h2B_pos : 1 ≤ 2 ^ B := one_le_pow_pos 2 B (by omega)
  have hmin : 2 ^ B - 1 ≤ x := by omega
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
  have hm := Nat.mul_le_mul_right (2 ^ B - 1) hle
  have hprod : (x + 1) * (2 ^ B - 1) ≤ x * 2 ^ B := by
    have h2B_split : 2 ^ B = (2 ^ B - 1) + 1 := by omega
    calc
      (x + 1) * (2 ^ B - 1) = x * (2 ^ B - 1) + 1 * (2 ^ B - 1) := Nat.add_mul x 1 _
      _ = x * (2 ^ B - 1) + (2 ^ B - 1) := by rw [Nat.one_mul]
      _ ≤ x * (2 ^ B - 1) + x := Nat.add_le_add_left hmin _
      _ = x * ((2 ^ B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = x * 2 ^ B := by rw [← h2B_split]
  have hr : 3 ^ a * ((x + 1) * (2 ^ B - 1)) ≤ 3 ^ a * (x * 2 ^ B) :=
    Nat.mul_le_mul_left _ hprod
  calc
    2 ^ (a + b) * (2 ^ B - 1) * iterShortcut (a + b) x
        = (2 ^ (a + b) * iterShortcut (a + b) x) * (2 ^ B - 1) := by
            rw [Nat.mul_right_comm]
    _ ≤ 3 ^ a * (x + 1) * (2 ^ B - 1) := hm
    _ = 3 ^ a * ((x + 1) * (2 ^ B - 1)) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ a * (x * 2 ^ B) := hr
    _ = 3 ^ a * 2 ^ B * x := by rw [Nat.mul_comm x (2 ^ B), ← Nat.mul_assoc]

private theorem min_rise_chain_aux (B : Nat) (hB : 1 ≤ B) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      AllCircuitsRiseAtLeast B cs → ValidCircuits cs x →
      2 ^ totalStepsCircuits cs * (2 ^ B - 1) ^ cs.length * iterShortcut (totalStepsCircuits cs) x ≤
        3 ^ totalOddCircuits cs * (2 ^ B) ^ cs.length * x := by
  intro cs
  induction cs with
  | nil =>
    intro x _ _
    simp [totalStepsCircuits, totalOddCircuits, iterShortcut]
  | cons ab rest ih =>
    intro x hmin hv
    rcases ab with ⟨a, b⟩
    obtain ⟨hBa, hmin_rest⟩ := hmin
    obtain ⟨_, hb, hodd, heven, hrest⟩ := hv
    have hstep1 := one_circuit_upper_min_step B a b x hB hBa hb hodd heven
    let x' := iterShortcut (a + b) x
    have ih' := ih x' hmin_rest hrest
    let S2 := totalStepsCircuits rest
    let A2 := totalOddCircuits rest
    let m2 := rest.length
    have hL_eq :
        2 ^ (a + b + S2) * (2 ^ B - 1) ^ (m2 + 1) * iterShortcut (a + b + S2) x =
          (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2 * iterShortcut S2 x') := by
      rw [Nat.pow_add, Nat.pow_succ, iterShortcut_add]
      calc
        (2 ^ (a + b) * 2 ^ S2) * ((2 ^ B - 1) ^ m2 * (2 ^ B - 1)) * iterShortcut S2 x'
            = ((2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2)) * iterShortcut S2 x' := by
                have hsw :
                    (2 ^ (a + b) * 2 ^ S2) * ((2 ^ B - 1) ^ m2 * (2 ^ B - 1)) =
                      (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2) := by
                  calc
                    (2 ^ (a + b) * 2 ^ S2) * ((2 ^ B - 1) ^ m2 * (2 ^ B - 1))
                        = 2 ^ (a + b) * (2 ^ S2 * ((2 ^ B - 1) ^ m2 * (2 ^ B - 1))) :=
                            Nat.mul_assoc _ _ _
                    _ = 2 ^ (a + b) * ((2 ^ S2 * (2 ^ B - 1) ^ m2) * (2 ^ B - 1)) := by
                          rw [← Nat.mul_assoc (2 ^ S2)]
                    _ = 2 ^ (a + b) * ((2 ^ B - 1) * (2 ^ S2 * (2 ^ B - 1) ^ m2)) := by
                          rw [Nat.mul_comm _ (2 ^ B - 1)]
                    _ = (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2) :=
                          (Nat.mul_assoc _ _ _).symm
                rw [hsw]
        _ = (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2 * iterShortcut S2 x') :=
              Nat.mul_assoc _ _ _
    have hm1 :
        (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2 * iterShortcut S2 x') ≤
          (2 ^ (a + b) * (2 ^ B - 1)) * (3 ^ A2 * (2 ^ B) ^ m2 * x') :=
      Nat.mul_le_mul_left _ ih'
    have hm2_eq :
        (2 ^ (a + b) * (2 ^ B - 1)) * (3 ^ A2 * (2 ^ B) ^ m2 * x') =
          (3 ^ A2 * (2 ^ B) ^ m2) * (2 ^ (a + b) * (2 ^ B - 1) * x') := by
      calc
        (2 ^ (a + b) * (2 ^ B - 1)) * (3 ^ A2 * (2 ^ B) ^ m2 * x')
            = ((2 ^ (a + b) * (2 ^ B - 1)) * (3 ^ A2 * (2 ^ B) ^ m2)) * x' :=
                (Nat.mul_assoc _ _ _).symm
        _ = ((3 ^ A2 * (2 ^ B) ^ m2) * (2 ^ (a + b) * (2 ^ B - 1))) * x' := by
              rw [Nat.mul_comm (2 ^ (a + b) * (2 ^ B - 1))]
        _ = (3 ^ A2 * (2 ^ B) ^ m2) * (2 ^ (a + b) * (2 ^ B - 1) * x') :=
              Nat.mul_assoc _ _ _
    have hm3 :
        (3 ^ A2 * (2 ^ B) ^ m2) * (2 ^ (a + b) * (2 ^ B - 1) * x') ≤
          (3 ^ A2 * (2 ^ B) ^ m2) * (3 ^ a * 2 ^ B * x) :=
      Nat.mul_le_mul_left _ hstep1
    have hR_eq :
        (3 ^ A2 * (2 ^ B) ^ m2) * (3 ^ a * 2 ^ B * x) =
          3 ^ (a + A2) * (2 ^ B) ^ (m2 + 1) * x := by
      rw [Nat.pow_add, Nat.pow_succ]
      have hsw :
          (3 ^ A2 * (2 ^ B) ^ m2) * (3 ^ a * 2 ^ B) =
            (3 ^ a * 3 ^ A2) * ((2 ^ B) ^ m2 * 2 ^ B) := by
        calc
          (3 ^ A2 * (2 ^ B) ^ m2) * (3 ^ a * 2 ^ B)
              = 3 ^ A2 * ((2 ^ B) ^ m2 * (3 ^ a * 2 ^ B)) := Nat.mul_assoc _ _ _
          _ = 3 ^ A2 * (3 ^ a * ((2 ^ B) ^ m2 * 2 ^ B)) := by
                rw [Nat.mul_left_comm ((2 ^ B) ^ m2)]
          _ = (3 ^ a * 3 ^ A2) * ((2 ^ B) ^ m2 * 2 ^ B) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ A2) (3 ^ a)]
      rw [← Nat.mul_assoc, hsw]
    simp only [totalStepsCircuits, totalOddCircuits, List.length_cons]
    calc
      2 ^ (a + b + S2) * (2 ^ B - 1) ^ (m2 + 1) * iterShortcut (a + b + S2) x
          = (2 ^ (a + b) * (2 ^ B - 1)) * (2 ^ S2 * (2 ^ B - 1) ^ m2 * iterShortcut S2 x') := hL_eq
      _ ≤ (2 ^ (a + b) * (2 ^ B - 1)) * (3 ^ A2 * (2 ^ B) ^ m2 * x') := hm1
      _ = (3 ^ A2 * (2 ^ B) ^ m2) * (2 ^ (a + b) * (2 ^ B - 1) * x') := hm2_eq
      _ ≤ (3 ^ A2 * (2 ^ B) ^ m2) * (3 ^ a * 2 ^ B * x) := hm3
      _ = 3 ^ (a + A2) * (2 ^ B) ^ (m2 + 1) * x := hR_eq

/-- Parametric Local-Minimum Sandwich & Conditional Baker `m`-Circuit Bound:
    for any nontrivial `m`-circuit cycle where every circuit rises by at least `B` odd steps
    (`m < 2^B`), `(2^S - 3^A) * (2^B - m) ≤ 3^A * m`; under `EffectiveBaker23`
    (with `13,101 ≤ A`), this forces `2^B ≤ m * (A^10 + 1)`. -/
theorem baker_m_circuit_min_rise_bound (B : Nat) (cs : List (Nat × Nat)) (n : Nat)
    (hB : 1 ≤ B) (hnonempty : cs ≠ []) (hm_lt : cs.length < 2 ^ B)
    (hmin : AllCircuitsRiseAtLeast B cs) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    2 ^ totalStepsCircuits cs * (2 ^ B - 1) ^ cs.length ≤
      3 ^ totalOddCircuits cs * (2 ^ B) ^ cs.length ∧
    (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (2 ^ B - cs.length) ≤
      3 ^ totalOddCircuits cs * cs.length ∧
    (EffectiveBaker23 → 13101 ≤ totalOddCircuits cs →
      2 ^ B ≤ cs.length * (totalOddCircuits cs ^ 10 + 1)) := by
  have hchain := min_rise_chain_aux B hB cs n hmin hv
  rw [hcyc] at hchain
  have hsand := Nat.le_of_mul_le_mul_right hchain hn
  obtain ⟨hratio, _⟩ :=
    simons_de_weger_m_circuit_sandwich cs n hnonempty hn hv hcyc hnontriv
  have hbern := bernoulli_nat_pow (2 ^ B) cs.length (by omega)
  have h2B_ge2 : 2 ≤ 2 ^ B := by
    have hsplit : B = 1 + (B - 1) := by omega
    rw [hsplit, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (B - 1) := one_le_pow_pos 2 (B - 1) (by omega)
    omega
  have hpos_pow : 0 < (2 ^ B - 1) ^ cs.length :=
    one_le_pow_pos (2 ^ B - 1) cs.length (by omega)
  have hmul1 :
      2 ^ totalStepsCircuits cs * (2 ^ B - cs.length) * (2 ^ B - 1) ^ cs.length ≤
        3 ^ totalOddCircuits cs * 2 ^ B * (2 ^ B - 1) ^ cs.length := by
    have hL :
        2 ^ totalStepsCircuits cs * (2 ^ B - cs.length) * (2 ^ B - 1) ^ cs.length =
          (2 ^ totalStepsCircuits cs * (2 ^ B - 1) ^ cs.length) * (2 ^ B - cs.length) :=
      Nat.mul_right_comm _ _ _
    have hm_a :
        (2 ^ totalStepsCircuits cs * (2 ^ B - 1) ^ cs.length) * (2 ^ B - cs.length) ≤
          (3 ^ totalOddCircuits cs * (2 ^ B) ^ cs.length) * (2 ^ B - cs.length) :=
      Nat.mul_le_mul_right _ hsand
    have hmid :
        (3 ^ totalOddCircuits cs * (2 ^ B) ^ cs.length) * (2 ^ B - cs.length) =
          3 ^ totalOddCircuits cs * ((2 ^ B) ^ cs.length * (2 ^ B - cs.length)) :=
      Nat.mul_assoc _ _ _
    have hm_b :
        3 ^ totalOddCircuits cs * ((2 ^ B) ^ cs.length * (2 ^ B - cs.length)) ≤
          3 ^ totalOddCircuits cs * (2 ^ B * (2 ^ B - 1) ^ cs.length) :=
      Nat.mul_le_mul_left _ hbern
    have hR :
        3 ^ totalOddCircuits cs * (2 ^ B * (2 ^ B - 1) ^ cs.length) =
          3 ^ totalOddCircuits cs * 2 ^ B * (2 ^ B - 1) ^ cs.length :=
      (Nat.mul_assoc _ _ _).symm
    calc
      2 ^ totalStepsCircuits cs * (2 ^ B - cs.length) * (2 ^ B - 1) ^ cs.length
          = (2 ^ totalStepsCircuits cs * (2 ^ B - 1) ^ cs.length) * (2 ^ B - cs.length) := hL
      _ ≤ (3 ^ totalOddCircuits cs * (2 ^ B) ^ cs.length) * (2 ^ B - cs.length) := hm_a
      _ = 3 ^ totalOddCircuits cs * ((2 ^ B) ^ cs.length * (2 ^ B - cs.length)) := hmid
      _ ≤ 3 ^ totalOddCircuits cs * (2 ^ B * (2 ^ B - 1) ^ cs.length) := hm_b
      _ = 3 ^ totalOddCircuits cs * 2 ^ B * (2 ^ B - 1) ^ cs.length := hR
  have hlinear :
      2 ^ totalStepsCircuits cs * (2 ^ B - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ B :=
    Nat.le_of_mul_le_mul_right hmul1 hpos_pow
  have hdiff :
      (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (2 ^ B - cs.length) ≤
        3 ^ totalOddCircuits cs * cs.length := by
    rw [Nat.sub_mul]
    have h1 : 3 ^ totalOddCircuits cs * (2 ^ B - cs.length) + 3 ^ totalOddCircuits cs * cs.length =
        3 ^ totalOddCircuits cs * 2 ^ B := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2 : 3 ^ totalOddCircuits cs * (2 ^ B - cs.length) ≤
        2 ^ totalStepsCircuits cs * (2 ^ B - cs.length) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hratio)
    omega
  refine ⟨hsand, hdiff, ?_⟩
  intro hbaker hA_ge
  have hbak := hbaker (totalOddCircuits cs) (totalStepsCircuits cs) hA_ge hratio
  have hbak_m := Nat.mul_le_mul_right cs.length hbak
  rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs)] at hbak_m
  have hcomb := Nat.le_trans hdiff hbak_m
  have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs := by omega
  have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
  have hadd : 2 ^ B ≤ cs.length * totalOddCircuits cs ^ 10 + cs.length := by omega
  calc
    2 ^ B ≤ cs.length * totalOddCircuits cs ^ 10 + cs.length := hadd
    _ = cs.length * totalOddCircuits cs ^ 10 + cs.length * 1 := by rw [Nat.mul_one]
    _ = cs.length * (totalOddCircuits cs ^ 10 + 1) := (Nat.mul_add _ _ _).symm

end CollatzLean
