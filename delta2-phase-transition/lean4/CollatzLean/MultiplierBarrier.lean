import CollatzLean.CarryDynamics

namespace CollatzLean

/-!
# Phase 11D: `5n + 1` Multiplier Guardrail (`MultiplierBarrier`)

Complements `NegativeCycles.lean` (`3n - 1`) to complete the 2×2 necessity grid for Collatz proofs:
- **`3n - 1`** breaks `+1` carry avalanches (`addCarries (3n - 1) 1 = 0`) and admits cycles (`5`, `17`).
- **`5n + 1`** **preserves** `+1` carry avalanches (`addCarries (5 * 3) 1 = 4`, collapsing `3 → 1`),
  yet **still admits nontrivial cycles** (`13` and `17`, minimal period `10`) because `5 > 2^2` breaks
  archimedean contraction!

Thus any genuine global Collatz proof must use **both** the `+1` carry structure AND `3 < 4` contraction.
-/

/-- The `5n + 1` generalized Collatz step: `n / 2` when even, `5n + 1` when odd. -/
def collatzFiveStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

def iterCollatzFive : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCollatzFive k (collatzFiveStep n)

theorem iterCollatzFive_add (a b n : Nat) :
    iterCollatzFive (a + b) n = iterCollatzFive b (iterCollatzFive a n) := by
  induction a generalizing n with
  | zero => simp [iterCollatzFive]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterCollatzFive]
    exact ih (collatzFiveStep n)

private def checkAllBelowFive (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && checkAllBelowFive P n

private theorem checkAllBelowFive_sound (P : Nat → Bool) (N : Nat)
    (h : checkAllBelowFive P N = true) : ∀ r, r < N → P r = true := by
  induction N with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    simp only [checkAllBelowFive, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h_eq | h_lt
    · rw [h_eq]; exact h.1
    · exact ih h.2 r h_lt

private theorem check_thirteen_minimal :
    checkAllBelowFive (fun p => decide (p = 0 ∨ iterCollatzFive p 13 ≠ 13)) 10 = true := by
  decide

private theorem check_thirteen_avoids_one :
    checkAllBelowFive (fun r => decide (iterCollatzFive r 13 ≠ 1)) 10 = true := by
  decide

private theorem check_seventeen_minimal_5n1 :
    checkAllBelowFive (fun p => decide (p = 0 ∨ iterCollatzFive p 17 ≠ 17)) 10 = true := by
  decide

private theorem check_seventeen_avoids_one_5n1 :
    checkAllBelowFive (fun r => decide (iterCollatzFive r 17 ≠ 1)) 10 = true := by
  decide

/-- Nontrivial `5n + 1` cycle at `n = 13` (`13 → 66 → 33 → 166 → 83 → 416 → ... → 13`)
    of minimal period `10`. -/
theorem five_cycle_at_13 :
    iterCollatzFive 10 13 = 13 ∧
    (∀ p, 1 ≤ p → p < 10 → iterCollatzFive p 13 ≠ 13) := by
  refine ⟨by decide, ?_⟩
  intro p hp1 hp10
  have h := checkAllBelowFive_sound _ 10 check_thirteen_minimal p hp10
  simp only [decide_eq_true_eq] at h
  rcases h with h0 | hne
  · omega
  · exact hne

/-- Nontrivial `5n + 1` cycle at `n = 17` (`17 → 86 → 43 → 216 → ... → 17`)
    of minimal period `10`. -/
theorem five_cycle_at_17 :
    iterCollatzFive 10 17 = 17 ∧
    (∀ p, 1 ≤ p → p < 10 → iterCollatzFive p 17 ≠ 17) := by
  refine ⟨by decide, ?_⟩
  intro p hp1 hp10
  have h := checkAllBelowFive_sound _ 10 check_seventeen_minimal_5n1 p hp10
  simp only [decide_eq_true_eq] at h
  rcases h with h0 | hne
  · omega
  · exact hne

private theorem iterCollatzFive_period_mul (p q c : Nat) (hcyc : iterCollatzFive p c = c) :
    iterCollatzFive (p * q) c = c := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iterCollatzFive_add, ih, hcyc]

private theorem iterCollatzFive_mod_period (k p c : Nat) (hcyc : iterCollatzFive p c = c) :
    iterCollatzFive k c = iterCollatzFive (k % p) c := by
  have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
  calc
    iterCollatzFive k c = iterCollatzFive (p * (k / p) + k % p) c := by rw [hdm]
    _ = iterCollatzFive (k % p) (iterCollatzFive (p * (k / p)) c) := iterCollatzFive_add _ _ _
    _ = iterCollatzFive (k % p) c := by rw [iterCollatzFive_period_mul p (k / p) c hcyc]

/-- `13` never reaches `1` under `5n + 1`. -/
theorem thirteen_never_reaches_one_5n1 : ∀ k : Nat, iterCollatzFive k 13 ≠ 1 := by
  intro k
  rw [iterCollatzFive_mod_period k 10 13 five_cycle_at_13.1]
  have hmod : k % 10 < 10 := Nat.mod_lt k (by omega)
  have h := checkAllBelowFive_sound _ 10 check_thirteen_avoids_one (k % 10) hmod
  simp only [decide_eq_true_eq] at h
  exact h

/-- `17` never reaches `1` under `5n + 1`. -/
theorem seventeen_never_reaches_one_5n1 : ∀ k : Nat, iterCollatzFive k 17 ≠ 1 := by
  intro k
  rw [iterCollatzFive_mod_period k 10 17 five_cycle_at_17.1]
  have hmod : k % 10 < 10 := Nat.mod_lt k (by omega)
  have h := checkAllBelowFive_sound _ 10 check_seventeen_avoids_one_5n1 (k % 10) hmod
  simp only [decide_eq_true_eq] at h
  exact h

/-- `5n + 1` still enjoys `+1` trailing-ones carry avalanches (`5*3 + 1 = 16 → 1` with `4` carries),
    showing carry avalanches alone do not rule out cycles once `5 > 4` breaks contraction. -/
theorem five_preserves_plus_one_avalanche :
    addCarries (5 * 3) 1 = 4 ∧ iterCollatzFive 5 3 = 1 := by
  decide

end CollatzLean
