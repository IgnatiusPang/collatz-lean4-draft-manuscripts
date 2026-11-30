import CollatzLean.Basic
import CollatzLean.Cycles

namespace CollatzLean

/-- Fuel-bounded Terras stopping-time checker: tests whether `cur` drops into `[1, start - 1]` within `fuel` steps. -/
def dropsBelow : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, start, cur =>
    let next := collatzStep cur
    if 1 ≤ next ∧ next < start then true
    else dropsBelow fuel start next

/-- Checks that every `m ∈ [2, N]` drops below `m` within `fuel` steps. -/
def checkRangeDrops (fuel : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | n + 2 => dropsBelow fuel (n + 2) (n + 2) && checkRangeDrops fuel (n + 1)

theorem dropsBelow_sound (fuel start cur : Nat)
    (h : dropsBelow fuel start cur = true) :
    ∃ k, 1 ≤ iterCollatz k cur ∧ iterCollatz k cur < start := by
  induction fuel generalizing cur with
  | zero =>
    simp [dropsBelow] at h
  | succ fuel ih =>
    simp only [dropsBelow] at h
    split at h
    · rename_i hcond
      exact ⟨1, hcond⟩
    · obtain ⟨k, hk1, hklt⟩ := ih (collatzStep cur) h
      exact ⟨k + 1, hk1, hklt⟩

theorem checkRangeDrops_sound (fuel N : Nat)
    (h : checkRangeDrops fuel N = true) :
    ∀ m, 2 ≤ m → m ≤ N → ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  induction N with
  | zero =>
    intro m hm2 hm0
    omega
  | succ N ih =>
    cases N with
    | zero =>
      intro m hm2 hm1
      omega
    | succ N' =>
      intro m hm2 hmle
      simp only [checkRangeDrops, Bool.and_eq_true] at h
      obtain ⟨hdrops, hrest⟩ := h
      cases Nat.eq_or_lt_of_le hmle with
      | inl hm_eq =>
        rw [hm_eq]
        exact dropsBelow_sound fuel (N' + 2) (N' + 2) hdrops
      | inr hm_lt =>
        exact ih hrest m hm2 (by omega)

set_option maxRecDepth 10000 in
/-- Pure kernel verification (no `native_decide`) that every `m ∈ [2, 1000]` drops below `m` within 200 steps. -/
theorem drops_verified_1000 : checkRangeDrops 200 1000 = true := by
  decide

/-- Machine-checked bounded convergence: every `n ∈ [1, 1000]` reaches `1` under the Collatz map. -/
theorem collatz_verified_up_to_1000 :
    ∀ n, 1 ≤ n → n ≤ 1000 → CollatzReachesOne n :=
  stopping_time_implies_bounded 1000
    (checkRangeDrops_sound 200 1000 drops_verified_1000)

/-- No starting value `n ∈ [1, 1000]` can belong to a nontrivial cycle of any period `p ≥ 1`. -/
theorem no_nontrivial_cycle_up_to_1000 :
    ∀ n p, 1 ≤ n → n ≤ 1000 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn1000 hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_1000 n hn1 hn1000)

/-- Checks every `m ∈ [lo, lo + count)` drops below `m` within `fuel` steps. -/
def checkBlockDrops (fuel lo : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => dropsBelow fuel (lo + count) (lo + count) && checkBlockDrops fuel lo count

/-- Checks `b` consecutive blocks of size `blockSize` starting at `2`: `[2, 2 + b * blockSize)`. -/
def checkBlocksDrops (fuel blockSize : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => checkBlockDrops fuel (2 + b * blockSize) blockSize && checkBlocksDrops fuel blockSize b

theorem checkBlockDrops_sound (fuel lo count : Nat)
    (h : checkBlockDrops fuel lo count = true) :
    ∀ m, lo ≤ m → m < lo + count → ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  induction count with
  | zero =>
    intro m hlo hlt
    omega
  | succ count ih =>
    intro m hlo hlt
    simp only [checkBlockDrops, Bool.and_eq_true] at h
    obtain ⟨hdrops, hrest⟩ := h
    rcases Nat.lt_or_ge m (lo + count) with hlt' | hge'
    · exact ih hrest m hlo hlt'
    · have hm_eq : m = lo + count := by omega
      rw [hm_eq]
      exact dropsBelow_sound fuel (lo + count) (lo + count) hdrops

theorem checkBlocksDrops_sound (fuel blockSize b : Nat)
    (h : checkBlocksDrops fuel blockSize b = true) :
    ∀ m, 2 ≤ m → m < 2 + b * blockSize → ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  induction b with
  | zero =>
    intro m hm2 hlt
    omega
  | succ b ih =>
    intro m hm2 hlt
    simp only [checkBlocksDrops, Bool.and_eq_true] at h
    obtain ⟨hblk, hrest⟩ := h
    rcases Nat.lt_or_ge m (2 + b * blockSize) with hlt' | hge'
    · exact ih hrest m hm2 hlt'
    · have hlt_blk : m < (2 + b * blockSize) + blockSize := by
        rw [Nat.succ_mul] at hlt
        omega
      exact checkBlockDrops_sound fuel (2 + b * blockSize) blockSize hblk m hge' hlt_blk

set_option maxRecDepth 10000 in
/-- Pure kernel verification (no `native_decide`) that every `m ∈ [2, 5001]` drops below `m` within 250 steps. -/
theorem drops_verified_5002 : checkBlocksDrops 250 250 20 = true := by
  decide

/-- Machine-checked bounded convergence: every `n ∈ [1, 5000]` reaches `1` under the Collatz map. -/
theorem collatz_verified_up_to_5000 :
    ∀ n, 1 ≤ n → n ≤ 5000 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 5000 ?_
  intro m hm2 hm5000
  exact checkBlocksDrops_sound 250 250 20 drops_verified_5002 m hm2 (by omega)

/-- No starting value `n ∈ [1, 5000]` can belong to a nontrivial cycle of any period `p ≥ 1`. -/
theorem no_nontrivial_cycle_up_to_5000 :
    ∀ n p, 1 ≤ n → n ≤ 5000 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn5000 hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_5000 n hn1 hn5000)

end CollatzLean
