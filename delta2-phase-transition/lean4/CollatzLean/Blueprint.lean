import CollatzLean.Basic
import CollatzLean.Cycles
import CollatzLean.Diophantine
import CollatzLean.Steiner
import CollatzLean.Parity

namespace CollatzLean

/-- Frontier Hypothesis A (open): every positive Collatz trajectory is bounded. -/
def NoDivergentOrbits : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ B : Nat, ∀ k : Nat, iterCollatz k n ≤ B

/-- Frontier Hypothesis B (open): the only positive periodic orbits lie in `{1, 2, 4}`. -/
def NoNontrivialCycles : Prop :=
  ∀ n p : Nat, 1 ≤ n → 1 ≤ p → iterCollatz p n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- Finite Pigeonhole Principle: any sequence `ℕ → ℕ` bounded above by `B`
    must eventually repeat a value. -/
theorem bounded_seq_repeats :
    ∀ (B : Nat) (f : Nat → Nat), (∀ k, f k ≤ B) → ∃ i j, i < j ∧ f i = f j := by
  intro B
  induction B with
  | zero =>
    intro f hf
    exact ⟨0, 1, by omega, by have h0 := hf 0; have h1 := hf 1; omega⟩
  | succ B ih =>
    intro f hf
    by_cases h1 : ∃ i, f i = B + 1
    · obtain ⟨i, hi⟩ := h1
      by_cases h2 : ∃ j, i < j ∧ f j = B + 1
      · obtain ⟨j, hij, hj⟩ := h2
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      · have hg : ∀ k, f (i + 1 + k) ≤ B := by
          intro k
          have hle := hf (i + 1 + k)
          have hne : f (i + 1 + k) ≠ B + 1 := fun h => h2 ⟨i + 1 + k, by omega, h⟩
          omega
        obtain ⟨a, b, hab, hfab⟩ := ih (fun k => f (i + 1 + k)) hg
        exact ⟨i + 1 + a, i + 1 + b, by omega, hfab⟩
    · have hf' : ∀ k, f k ≤ B := by
        intro k
        have hle := hf k
        have hne : f k ≠ B + 1 := fun h => h1 ⟨k, h⟩
        omega
      exact ih f hf'

/-- Maximum value reached during the first `K` Collatz steps from `n`. -/
def prefixMax (n : Nat) : Nat → Nat
  | 0 => n
  | K + 1 => Nat.max (prefixMax n K) (iterCollatz (K + 1) n)

theorem iterCollatz_le_prefixMax (n K k : Nat) (hk : k ≤ K) :
    iterCollatz k n ≤ prefixMax n K := by
  induction K with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
    exact Nat.le_refl n
  | succ K ih =>
    cases Nat.eq_or_lt_of_le hk with
    | inl hk_eq =>
      rw [hk_eq]
      simp only [prefixMax]
      exact Nat.le_max_right _ _
    | inr hk_lt =>
      simp only [prefixMax]
      exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Two-pillar sufficiency theorem: boundedness + no nontrivial cycles implies Collatz. -/
theorem collatz_from_two_pillars (hdiv : NoDivergentOrbits) (hcyc : NoNontrivialCycles) :
    CollatzConjecture := by
  intro n hn
  obtain ⟨B, hB⟩ := hdiv n hn
  obtain ⟨i, j, hij, heq⟩ := bounded_seq_repeats B (fun k => iterCollatz k n) hB
  let p := j - i
  have hp : 1 ≤ p := by omega
  have hsplit : j = i + p := by omega
  rw [hsplit, iterCollatz_add] at heq
  have hpos : 1 ≤ iterCollatz i n := iterCollatz_pos i n hn
  have htriv := hcyc (iterCollatz i n) p hpos hp heq.symm
  rcases htriv with hm | hm | hm
  · exact ⟨i + 0, by rw [iterCollatz_add, hm]; rfl⟩
  · exact ⟨i + 1, by rw [iterCollatz_add, hm]; rfl⟩
  · exact ⟨i + 2, by rw [iterCollatz_add, hm]; rfl⟩

/-- Phase 1 Global Dichotomy Theorem: the full Collatz Conjecture is equivalent to
    the conjunction of `NoDivergentOrbits` and `NoNontrivialCycles`. -/
theorem collatz_iff_dichotomy :
    CollatzConjecture ↔ (NoDivergentOrbits ∧ NoNontrivialCycles) := by
  constructor
  · intro hcol
    constructor
    · intro n hn
      obtain ⟨K, hK⟩ := hcol n hn
      refine ⟨Nat.max (prefixMax n K) 4, ?_⟩
      intro k
      rcases Nat.lt_or_ge K k with hlt | hle
      · have hsplit : k = K + (k - K) := by omega
        rw [hsplit, iterCollatz_add, hK]
        have h4 : 4 ≤ Nat.max (prefixMax n K) 4 := Nat.le_max_right _ _
        have htriv := in_trivial_cycle_iter (k - K) 1 (Or.inl rfl)
        rcases htriv with hc | hc | hc <;> rw [hc] <;> omega
      · exact Nat.le_trans (iterCollatz_le_prefixMax n K k hle) (Nat.le_max_left _ _)
    · intro n p hn hp hcyc
      exact periodic_reaches_one_in_trivial_cycle n p hp hcyc (hcol n hn)
  · intro ⟨hdiv, hcyc⟩
    exact collatz_from_two_pillars hdiv hcyc

end CollatzLean
