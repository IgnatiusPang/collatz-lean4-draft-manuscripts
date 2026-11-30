/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BoundedOnesRunsThree

/-!
# Phase 74 Track B: Collatz cycles with at most four binary runs of ones (`all m`)

Extends `CollatzAnalytic.BoundedOnesRunsThree` from `K = 3` (`onesRuns ≤ 3`) to `K = 4`
(`onesRuns ≤ 4`) across all periods `p ≥ 1` (`all m`), with `popcount` unrestricted.

Key kernel engineering:
* Reuses the 4-state `SymSeg` (`fix b | var b`) carry transducer from `BoundedOnesRunsThree`.
* Drops quadratic `List.eraseDups` in `verifyExit4`: without deduplication, the `fuel = 7`
  symbolic DFS on `pat4` visits only `3,440` tree nodes (`1,647` exited leaves + `1,045`
  concrete calls on `489` unique integers `< 2^16`), allowing a pure-kernel `by decide`
  certificate `verifyExit4_k4` with zero `ofReduceBool` and zero `sorryAx`.

Main results:
* `verifyExit4_k4` and `verifyExit4_sound`: pure-kernel certificate and symbolic soundness;
* `onesRuns_le_four_exit_or_one`: every odd `n` with `onesRuns n ≤ 4` either reaches `1` or
  attains `5 ≤ onesRuns (iterSyracuse j n)` within `j ≤ 69` Syracuse steps;
* `no_nontrivial_syracuse_cycle_onesRuns_le_four`: any odd Syracuse cycle keeping `onesRuns ≤ 4`
  on every vertex is `n = 1`;
* Foils inside `onesRuns ≤ 4`: `3n - 1` (`17`), `5n + 1` (`13, 17`), and `3n + 13` (`211`);
* `nonvacuous_k4_above_two_pow_27`: witness `2^30 - 43 = 1073741781 > 2^27` exiting at step `7`.
-/

namespace CollatzAnalytic.BoundedOnesRunsFour

open CollatzLean CollatzAnalytic.BoundedOnesRunsCycle CollatzAnalytic.BoundedOnesRunsThree

/-- The canonical 4-run symbolic odd integer pattern (LSB first). -/
def pat4 : List SymSeg :=
  [.var true, .var false, .var true, .var false, .var true, .var false, .var true]

/-! ### 1. Fast concrete and symbolic exit verifiers (`K = 4`, no quadratic `eraseDups`) -/

/-- Bounded concrete exit check for `K = 4` (`< 65536` guarantees `3n + 1 < 2^18`). -/
def checkConcreteExit4 : ℕ → ℕ → Bool
  | 0, n => n == 1 || (Nat.blt n 65536 && Nat.ble 5 (fastOnesRuns 16 n))
  | steps + 1, n =>
    if n == 1 then true
    else if Nat.blt n 65536 then
      if Nat.ble 5 (fastOnesRuns 16 n) then true
      else checkConcreteExit4 steps (fastOddPart 18 (3 * n + 1))
    else false

theorem checkConcreteExit4_sound (steps n : ℕ) (hc : checkConcreteExit4 steps n = true) :
    ∃ j ≤ steps, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) := by
  induction steps generalizing n with
  | zero =>
    simp only [checkConcreteExit4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨0, le_refl 0, ?_⟩
    rcases hc with rfl | ⟨hlt, hfr⟩
    · left; rfl
    · right
      have hlt' : n < 65536 := by simpa using hlt
      show 5 ≤ onesRuns n
      rw [← fastOnesRuns_eq 16 n hlt']
      exact Nat.le_of_ble_eq_true hfr
  | succ steps ih =>
    simp only [checkConcreteExit4] at hc
    split at hc
    · rename_i h1
      have hn1 : n = 1 := by simpa using h1
      exact ⟨0, by omega, Or.inl hn1⟩
    · split at hc
      · rename_i hne hlt
        have hlt' : n < 65536 := by simpa using hlt
        split at hc
        · rename_i hfr
          refine ⟨0, by omega, Or.inr ?_⟩
          show 5 ≤ onesRuns n
          rw [← fastOnesRuns_eq 16 n hlt']
          exact Nat.le_of_ble_eq_true hfr
        · have hsyr : fastOddPart 18 (3 * n + 1) = syracuseStep n :=
            fastOddPart_eq 18 (3 * n + 1) (by omega)
          rw [hsyr] at hc
          obtain ⟨j, hj, hres⟩ := ih (syracuseStep n) hc
          exact ⟨j + 1, by omega, hres⟩
      · simp at hc

/-- Pattern-matched 8-way Mealy transition identical to `BoundedOnesRunsThree.stepBit` without
intermediate `Nat` arithmetic allocations inside kernel `whnf`. -/
def stepBitFast : Bool → Bool → Bool → Bool × Bool × Bool
  | false, false, false => (false, false, false)
  | false, false, true  => (true,  true,  false)
  | false, true,  false => (true,  false, false)
  | false, true,  true  => (false, true,  true)
  | true,  false, false => (true,  false, false)
  | true,  false, true  => (false, true,  true)
  | true,  true,  false => (false, false, true)
  | true,  true,  true  => (true,  true,  true)

private theorem stepBitFast_eq (prev c b : Bool) :
    stepBitFast prev c b = stepBit prev c b := by
  cases prev <;> cases c <;> cases b <;> rfl

/-- Zero-allocation continuation-passing symbolic multiplier checking `k Q = true` on every
`Q ∈ symMul3Add prev c P`. -/
def allMul3 (k : List SymSeg → Bool) (acc : List SymSeg) : Bool → Bool → List SymSeg → Bool
  | false, false, [] => k acc.reverse
  | false, true,  [] => k ((.fix true :: acc).reverse)
  | true,  false, [] => k ((.fix true :: acc).reverse)
  | true,  true,  [] => k ((.fix true :: .fix false :: acc).reverse)
  | prev, c, .fix b :: rest =>
    match stepBitFast prev c b with
    | (o, np, nc) => allMul3 k (.fix o :: acc) np nc rest
  | prev, c, .var b :: rest =>
    if prev == b && c == b then
      allMul3 k (.var b :: acc) b b rest
    else
      match stepBitFast prev c b with
      | (o1, p1, c1) =>
        allMul3 k (.fix o1 :: acc) p1 c1 rest &&
        (if p1 == b && c1 == b then
          allMul3 k (.var b :: .fix o1 :: acc) b b rest
         else
          match stepBitFast p1 c1 b with
          | (o2, p2, c2) =>
            allMul3 k (.fix o2 :: .fix o1 :: acc) p2 c2 rest &&
            allMul3 k (.var b :: .fix o2 :: .fix o1 :: acc) b b rest)

private theorem allMul3_sound (k : List SymSeg → Bool) :
    ∀ (P acc : List SymSeg) (prev c : Bool) {Q : List SymSeg},
      Q ∈ symMul3Add prev c P → allMul3 k acc prev c P = true → k (acc.reverse ++ Q) = true := by
  intro P
  induction P with
  | nil =>
    intro acc prev c Q hQ hall
    cases prev <;> cases c
    · simp only [symMul3Add, Bool.toNat_false, List.mem_singleton] at hQ
      subst hQ
      simpa [allMul3] using hall
    · simp only [symMul3Add, Bool.toNat_false, Bool.toNat_true, List.mem_singleton] at hQ
      subst hQ
      simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
    · simp only [symMul3Add, Bool.toNat_true, Bool.toNat_false, List.mem_singleton] at hQ
      subst hQ
      simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
    · simp only [symMul3Add, Bool.toNat_true, List.mem_singleton] at hQ
      subst hQ
      simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
  | cons s rest ih =>
    intro acc prev c Q hQ hall
    cases s with
    | fix b =>
      rcases hsb : stepBitFast prev c b with ⟨o, np, nc⟩
      have hsb' : stepBit prev c b = (o, np, nc) := (stepBitFast_eq prev c b).symm.trans hsb
      simp only [symMul3Add, hsb', List.mem_map] at hQ
      obtain ⟨Q', hQmem, rfl⟩ := hQ
      simp only [allMul3, hsb] at hall
      have := ih (.fix o :: acc) np nc hQmem hall
      simpa [List.reverse_cons, List.append_assoc] using this
    | var b =>
      cases hpc : (prev == b && c == b)
      · rcases hsb1 : stepBitFast prev c b with ⟨o1, p1, c1⟩
        have hsb1' : stepBit prev c b = (o1, p1, c1) := (stepBitFast_eq prev c b).symm.trans hsb1
        simp only [allMul3, hpc, Bool.false_eq_true, ↓reduceIte, hsb1] at hall
        simp only [symMul3Add, hpc, Bool.false_eq_true, ↓reduceIte, hsb1'] at hQ
        cases hpc1 : (p1 == b && c1 == b)
        · rcases hsb2 : stepBitFast p1 c1 b with ⟨o2, p2, c2⟩
          have hsb2' : stepBit p1 c1 b = (o2, p2, c2) := (stepBitFast_eq p1 c1 b).symm.trans hsb2
          simp only [hpc1, Bool.false_eq_true, ↓reduceIte, hsb2, Bool.and_eq_true] at hall
          simp only [hpc1, Bool.false_eq_true, ↓reduceIte, hsb2', List.mem_append, List.mem_map] at hQ
          rcases hQ with (⟨Q', hQmem, rfl⟩ | ⟨Q', hQmem, rfl⟩) | ⟨Q', hQmem, rfl⟩
          · have := ih (.fix o1 :: acc) p1 c1 hQmem hall.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.fix o2 :: .fix o1 :: acc) p2 c2 hQmem hall.2.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.var b :: .fix o2 :: .fix o1 :: acc) b b hQmem hall.2.2
            simpa [List.reverse_cons, List.append_assoc] using this
        · simp only [hpc1, ↓reduceIte, Bool.and_eq_true] at hall
          simp only [hpc1, ↓reduceIte, List.mem_append, List.mem_map] at hQ
          rcases hQ with ⟨Q', hQmem, rfl⟩ | ⟨Q', hQmem, rfl⟩
          · have := ih (.fix o1 :: acc) p1 c1 hQmem hall.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.var b :: .fix o1 :: acc) b b hQmem hall.2
            simpa [List.reverse_cons, List.append_assoc] using this
      · simp only [allMul3, hpc, ↓reduceIte] at hall
        simp only [symMul3Add, hpc, ↓reduceIte, List.mem_map] at hQ
        obtain ⟨Q', hQmem, rfl⟩ := hQ
        have := ih (.var b :: acc) b b hQmem hall
        simpa [List.reverse_cons, List.append_assoc] using this

/-- Fused zero-allocation symbolic exit verifier for `K = 4`. -/
def verifyExit4 : ℕ → List SymSeg → Bool
  | fuel, P =>
    if Nat.ble 5 (symOnesRuns P) then true
    else match evalConcrete P with
      | some v => checkConcreteExit4 40 v
      | none =>
        match fuel with
        | 0 => false
        | fuel' + 1 => allMul3 (fun R => verifyExit4 fuel' (symOddPart R)) [] false true P

theorem verifyExit4_sound {fuel : ℕ} {P : List SymSeg} {n : ℕ}
    (h : Matches P n) (hv : verifyExit4 fuel P = true) :
    ∃ j ≤ fuel + 40, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) := by
  induction fuel generalizing P n with
  | zero =>
    simp only [verifyExit4] at hv
    split at hv
    · rename_i h5
      refine ⟨0, by omega, Or.inr ?_⟩
      show 5 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h5
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit4_sound 40 n hv
        exact ⟨j, by omega, hres⟩
      · simp at hv
  | succ fuel ih =>
    simp only [verifyExit4] at hv
    split at hv
    · rename_i h5
      refine ⟨0, by omega, Or.inr ?_⟩
      show 5 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h5
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit4_sound 40 n hv
        exact ⟨j, by omega, hres⟩
      · obtain ⟨R, hRmem, hR⟩ := symMul3Add_sound false true h
        have hpos : 1 ≤ 3 * n + (false : Bool).toNat + (true : Bool).toNat := by simp
        have heq : 3 * n + (false : Bool).toNat + (true : Bool).toNat = 3 * n + 1 := by simp
        rw [heq] at hR
        have hQ := oddPart_of_matches_pos hpos hR
        change Matches (symOddPart R) (syracuseStep n) at hQ
        have hRok := allMul3_sound (fun R' => verifyExit4 fuel (symOddPart R')) P [] false true hRmem hv
        simp only [List.reverse_nil, List.nil_append] at hRok
        obtain ⟨j, hj, hres⟩ := ih hQ hRok
        exact ⟨j + 1, by omega, hres⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- Pure-kernel `decide` certificate for `K = 4` (`onesRuns ≤ 4`, zero `ofReduceBool`). -/
theorem verifyExit4_k4 : verifyExit4 7 pat4 = true := by decide

/-! ### 2. Exhaustion of odd integers with `onesRuns n = 4` -/

theorem matches_odd_of_onesRuns_eq_four (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n = 4) :
    Matches pat4 n := by
  obtain ⟨c1, m1, hc1, hm1_even, en1⟩ := exists_append_ones n hodd
  have hr1 := onesRuns_append_ones_even c1 m1 hc1 hm1_even
  rw [← en1] at hr1
  have hm1_pos : 0 < m1 := by
    by_contra hm0
    have hm_eq : m1 = 0 := by omega
    subst hm_eq
    simp [onesRuns_zero] at hr1
    omega
  have hr_m1 : onesRuns m1 = 3 := by omega
  obtain ⟨g, M1, hM1_odd_nat, em1⟩ := Nat.exists_eq_two_pow_mul_odd (n := m1) (by omega)
  have hM1_odd : M1 % 2 = 1 := Nat.odd_iff.mp hM1_odd_nat
  have hg : 1 ≤ g := by
    by_contra hg0
    have : g = 0 := by omega
    subst this; norm_num at em1; omega
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
  obtain ⟨k1, rfl⟩ : ∃ k1, c1 = k1 + 1 := ⟨c1 - 1, by omega⟩
  have hr_M1 : onesRuns M1 = 3 := by rw [em1, onesRuns_two_pow_mul] at hr_m1; exact hr_m1
  have hM1_pat : Matches [.var true, .var false, .var true, .var false, .var true] M1 := by
    rcases matches_odd_of_onesRuns_le_three M1 hM1_odd (by omega) with hm | hm | hm
    · have := onesRuns_of_matches hm; simp [symOnesRuns, headBit, SymSeg.bit] at this; omega
    · have := onesRuns_of_matches hm; simp [symOnesRuns, headBit, SymSeg.bit] at this; omega
    · exact hm
  have hm1_form :
      m1 = 2 ^ (j + 1) * M1 + (if false then 2 ^ (j + 1) - 1 else 0) := by
    simp; exact em1
  have hm1_pat : Matches (.var false :: [.var true, .var false, .var true, .var false, .var true]) m1 := by
    rw [hm1_form]
    exact Matches.var false j _ M1 hM1_pat
  have hn_form :
      n = 2 ^ (k1 + 1) * m1 + (if true then 2 ^ (k1 + 1) - 1 else 0) := by
    simp; exact en1
  rw [hn_form]
  exact Matches.var true k1 _ m1 hm1_pat

/-! ### 3. Main `K = 4` exit and cycle theorems (`all m`) -/

/-- **`K = 4`, all `n`:** every odd integer with at most four runs of ones either reaches `1` or
attains at least five runs of ones within `69` Syracuse steps (`popcount` unrestricted). -/
theorem onesRuns_le_four_exit_or_one (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 4) :
    ∃ j ≤ 69, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) := by
  by_cases h4 : onesRuns n = 4
  · obtain ⟨j, hj, hres⟩ := verifyExit4_sound (matches_odd_of_onesRuns_eq_four n hodd h4) verifyExit4_k4
    exact ⟨j, by omega, hres⟩
  · obtain ⟨j1, hj1, hres1⟩ := onesRuns_le_three_exit_or_one n hodd (by omega)
    rcases hres1 with h1 | hge4
    · exact ⟨j1, by omega, Or.inl h1⟩
    · by_cases hge5 : 5 ≤ onesRuns (iterSyracuse j1 n)
      · exact ⟨j1, by omega, Or.inr hge5⟩
      · have hm4 : onesRuns (iterSyracuse j1 n) = 4 := by omega
        have hmodd : iterSyracuse j1 n % 2 = 1 := iterSyracuse_odd j1 n hodd
        obtain ⟨j2, hj2, hres2⟩ :=
          verifyExit4_sound (matches_odd_of_onesRuns_eq_four _ hmodd hm4) verifyExit4_k4
        refine ⟨j1 + j2, by omega, ?_⟩
        rw [iterSyracuse_add]
        exact hres2

private theorem iterSyracuse_mul_period_four (p n : ℕ) (hcyc : iterSyracuse p n = n) (j : ℕ) :
    iterSyracuse (j * p) n = n := by
  induction j with
  | zero => simp [iterSyracuse]
  | succ j ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]

/-- **`K = 4` cycle corollary (`all m`):** every odd Syracuse cycle all of whose vertices keep at
most four runs of ones is the fixed point `n = 1` (`popcount` unrestricted, all periods `p ≥ 1`). -/
theorem no_nontrivial_syracuse_cycle_onesRuns_le_four (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 4) : n = 1 := by
  obtain ⟨j, _, hj⟩ := onesRuns_le_four_exit_or_one n hodd (hruns 0)
  rcases hj with h1 | h5
  · obtain ⟨q, hq⟩ : ∃ q, j ≤ q * p := ⟨j, Nat.le_mul_of_pos_right j hp⟩
    have hper := iterSyracuse_mul_period_four p n hcyc q
    have hsplit : q * p = j + (q * p - j) := by omega
    rw [hsplit, iterSyracuse_add, h1, iterSyracuse_one] at hper
    exact hper.symm
  · have := hruns j
    omega

/-! ### 4. Machine-checked foils inside `onesRuns ≤ 4` and `> 2^27` non-vacuity -/

/-- **Foil 1 (`3n - 1`):** `17` cycles inside `onesRuns ≤ 4`. -/
theorem minus_cycle_seventeen_onesRuns_le_four :
    iterGenSyrD 3 1 true 7 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 3 1 true k 17) ≤ 4 :=
  ⟨minus_cycle_seventeen_onesRuns_le_three.1,
    fun k => le_trans (minus_cycle_seventeen_onesRuns_le_three.2 k) (by decide)⟩

/-- **Foil 3a (`5n + 1`):** `13 → 33 → 83 → 13` cycles inside `onesRuns ≤ 4`. -/
theorem five_plus_cycle_thirteen_onesRuns_le_four :
    iterGenSyrD 5 1 false 3 13 = 13 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 13) ≤ 4 :=
  ⟨five_plus_cycle_thirteen_onesRuns_le_three.1,
    fun k => le_trans (five_plus_cycle_thirteen_onesRuns_le_three.2 k) (by decide)⟩

/-- **Foil 3b (`5n + 1`):** `17 → 43 → 27 → 17` cycles inside `onesRuns ≤ 4`. -/
theorem five_plus_cycle_seventeen_onesRuns_le_four :
    iterGenSyrD 5 1 false 3 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 17) ≤ 4 :=
  ⟨five_plus_cycle_seventeen_onesRuns_le_three.1,
    fun k => le_trans (five_plus_cycle_seventeen_onesRuns_le_three.2 k) (by decide)⟩

/-- **Foil 5 (`3n + 13`):** `211 → 323 → 491 → 743 → 1121 → 211` cycles inside `onesRuns ≤ 4`. -/
theorem plus_thirteen_cycle_211_onesRuns_le_four :
    iterGenSyrD 3 13 false 5 211 = 211 ∧ ∀ k, onesRuns (iterGenSyrD 3 13 false k 211) ≤ 4 :=
  ⟨plus_thirteen_cycle_211_onesRuns_le_three.1,
    fun k => le_trans (plus_thirteen_cycle_211_onesRuns_le_three.2 k) (by decide)⟩

/-- Non-vacuity above `2^27`: `n = 2^30 - 43 = 1073741781` is odd, has four runs of ones, and its
seventh Syracuse iterate `286654463 = 2^17 * 2186 + (2^17 - 1)` has five runs of ones. -/
theorem nonvacuous_k4_above_two_pow_27 :
    ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 4 ∧
      iterSyracuse 7 n = 286654463 ∧ 5 ≤ onesRuns (iterSyracuse 7 n) := by
  have h1 : syracuseStep (2 ^ 30 - 43) = 25165823 :=
    syracuseStep_eq_of_factor _ 7 _ (by norm_num) (by norm_num)
  have h2 : syracuseStep 25165823 = 37748735 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h3 : syracuseStep 37748735 = 56623103 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h4 : syracuseStep 56623103 = 84934655 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h5 : syracuseStep 84934655 = 127401983 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h6 : syracuseStep 127401983 = 191102975 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h7 : syracuseStep 191102975 = 286654463 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have hstep7 : iterSyracuse 7 (2 ^ 30 - 43) = 286654463 := by
    change syracuseStep (syracuseStep (syracuseStep (syracuseStep (syracuseStep
      (syracuseStep (syracuseStep (2 ^ 30 - 43))))))) = 286654463
    rw [h1, h2, h3, h4, h5, h6, h7]
  refine ⟨2 ^ 30 - 43, by norm_num, by norm_num, ?_, hstep7, ?_⟩
  · have hm : Matches pat4 (2 ^ 30 - 43) := by
      have e : 2 ^ 30 - 43 =
          2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 *
            (2 ^ 24 * 0 + (2 ^ 24 - 1)) + 0) + (2 ^ 1 - 1)) + 0) + (2 ^ 1 - 1)) + 0) +
            (2 ^ 1 - 1) := by norm_num
      rw [e]
      exact Matches.var true 0 _ _ (Matches.var false 0 _ _ (Matches.var true 0 _ _
        (Matches.var false 0 _ _ (Matches.var true 0 _ _ (Matches.var false 0 _ _
          (Matches.var true 23 [] 0 Matches.nil))))))
    rw [onesRuns_of_matches hm]
    decide
  · rw [hstep7]
    have hm : 286654463 = 2 ^ 17 * 2186 + (2 ^ 17 - 1) := by norm_num
    rw [hm, onesRuns_append_ones_even 17 2186 (by omega) (by decide)]
    rw [← fastOnesRuns_eq 12 2186 (by decide)]
    decide

example : ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 4 ∧
    ∃ j ≤ 69, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) := by
  obtain ⟨n, hgt, hodd, hr, _, _⟩ := nonvacuous_k4_above_two_pow_27
  exact ⟨n, hgt, hodd, hr, onesRuns_le_four_exit_or_one n hodd hr⟩

/-- **Warm-Up (`onesRuns n ≤ popcount n`):** every maximal run of `1`s contains at least one `1`-bit. -/
theorem onesRuns_le_popcount (n : ℕ) : onesRuns n ≤ popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [onesRuns_zero, popcount_zero]
    · have ih_div := ih (n / 2) (by omega)
      rw [onesRuns_step n hn, popcount_step n hn]
      split_ifs with h
      · have hmod : n % 2 = 1 := h.1
        omega
      · omega

/-- Every odd `n` with `popcount n ≤ 4` either reaches `1` or attains `5 ≤ onesRuns` within `69` steps. -/
theorem popcount_le_four_exit_or_one (n : ℕ) (hodd : n % 2 = 1) (hp : popcount n ≤ 4) :
    ∃ j ≤ 69, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) :=
  onesRuns_le_four_exit_or_one n hodd (le_trans (onesRuns_le_popcount n) hp)

/-- **Warm-Up cycle corollary (`all m`):** every odd Syracuse cycle keeping `popcount ≤ 4` on every
vertex is `n = 1` (unconditional across all periods `p ≥ 1`). -/
theorem no_nontrivial_syracuse_cycle_popcount_le_four (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hpop : ∀ k, popcount (iterSyracuse k n) ≤ 4) : n = 1 :=
  no_nontrivial_syracuse_cycle_onesRuns_le_four n p hodd hp hcyc
    (fun k => le_trans (onesRuns_le_popcount _) (hpop k))

private theorem fastPopcount_two_pow_mul_add_three (k : ℕ) (hk : 2 ≤ k) :
    popcount (2 ^ k + 3) = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have hpos1 : 0 < 2 ^ (m + 2) + 3 := by rw [hp2]; omega
  have hpos2 : 0 < (2 ^ (m + 2) + 3) / 2 := by rw [hp2]; omega
  rw [popcount_step (2 ^ (m + 2) + 3) hpos1, popcount_step ((2 ^ (m + 2) + 3) / 2) hpos2]
  have hd1 : (2 ^ (m + 2) + 3) / 2 = 2 * 2 ^ m + 1 := by rw [hp2]; omega
  have hm1 : (2 ^ (m + 2) + 3) % 2 = 1 := by rw [hp2]; omega
  have hd2 : (2 * 2 ^ m + 1) / 2 = 2 ^ m := by omega
  have hm2 : (2 * 2 ^ m + 1) % 2 = 1 := by omega
  rw [hd1, hm1, hd2, hm2]
  have hpc := popcount_mul_two_pow m 1
  rw [mul_one, popcount_one] at hpc
  omega

private theorem genSyrStepD_eq_fastOddPart {q dAbs : ℕ} {minus : Bool} {x : ℕ}
    (hlt : genNumD q dAbs minus x < 16384) :
    genSyrStepD q dAbs minus x = fastOddPart 14 (genNumD q dAbs minus x) :=
  (fastOddPart_eq 14 (genNumD q dAbs minus x) hlt).symm

/-- **Foil 1 (`3n - 1`):** `5 → 7 → 5` keeps `popcount ≤ 3 ≤ 4`. -/
theorem minus_cycle_five_popcount_le_four :
    iterGenSyrD 3 1 true 2 5 = 5 ∧ ∀ k, popcount (iterGenSyrD 3 1 true k 5) ≤ 4 := by
  have h57 : genSyrStepD 3 1 true 5 = 7 := by
    rw [genSyrStepD_eq_fastOddPart (by decide)]; decide
  have h75 : genSyrStepD 3 1 true 7 = 5 := by
    rw [genSyrStepD_eq_fastOddPart (by decide)]; decide
  have hcyc : iterGenSyrD 3 1 true 2 5 = 5 := by
    change genSyrStepD 3 1 true (genSyrStepD 3 1 true 5) = 5
    rw [h57, h75]
  refine ⟨hcyc, fun k => ?_⟩
  have hmod : iterGenSyrD 3 1 true k 5 = iterGenSyrD 3 1 true (k % 2) 5 := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [iterGenSyrD_add]
    have hmul : ∀ t : ℕ, iterGenSyrD 3 1 true (2 * t) 5 = 5 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hcyc]
    rw [hmul]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; change popcount 5 ≤ 4; decide
  · rw [h]; change popcount (genSyrStepD 3 1 true 5) ≤ 4; rw [h57]; decide

/-- **Foil 3 (`5n + 1`):** `13 → 33 → 83 → 13` keeps `popcount ≤ 4` (`popcount 13 = 3`,
`popcount 33 = 2`, `popcount 83 = 4`). -/
theorem five_plus_cycle_thirteen_popcount_le_four :
    iterGenSyrD 5 1 false 3 13 = 13 ∧ ∀ k, popcount (iterGenSyrD 5 1 false k 13) ≤ 4 := by
  have h1 : genSyrStepD 5 1 false 13 = 33 := by
    rw [genSyrStepD_eq_fastOddPart (by decide)]; decide
  have h2 : genSyrStepD 5 1 false 33 = 83 := by
    rw [genSyrStepD_eq_fastOddPart (by decide)]; decide
  have h3 : genSyrStepD 5 1 false 83 = 13 := by
    rw [genSyrStepD_eq_fastOddPart (by decide)]; decide
  have hcyc : iterGenSyrD 5 1 false 3 13 = 13 := by
    change genSyrStepD 5 1 false (genSyrStepD 5 1 false (genSyrStepD 5 1 false 13)) = 13
    rw [h1, h2, h3]
  refine ⟨hcyc, fun k => ?_⟩
  have hmod : iterGenSyrD 5 1 false k 13 = iterGenSyrD 5 1 false (k % 3) 13 := by
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [iterGenSyrD_add]
    have hmul : ∀ t : ℕ, iterGenSyrD 5 1 false (3 * t) 13 = 13 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hcyc]
    rw [hmul]
  rw [hmod]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · rw [h]; change popcount 13 ≤ 4; decide
  · rw [h]; change popcount (genSyrStepD 5 1 false 13) ≤ 4; rw [h1]; decide
  · rw [h]; change popcount (genSyrStepD 5 1 false (genSyrStepD 5 1 false 13)) ≤ 4
    rw [h1, h2]; decide

/-- Non-vacuity above `2^27` for `popcount ≤ 4`: `n = 2^30 + 3 = 1073741827` (`popcount = 3 ≤ 4`)
satisfies the exit theorem cleanly. -/
theorem nonvacuous_popcount4_above_two_pow_27 :
    ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ popcount n ≤ 4 ∧
      ∃ j ≤ 69, iterSyracuse j n = 1 ∨ 5 ≤ onesRuns (iterSyracuse j n) := by
  have hpc : popcount (2 ^ 30 + 3) = 3 := fastPopcount_two_pow_mul_add_three 30 (by decide)
  refine ⟨2 ^ 30 + 3, by norm_num, by norm_num, by omega, ?_⟩
  exact popcount_le_four_exit_or_one (2 ^ 30 + 3) (by norm_num) (by omega)

end CollatzAnalytic.BoundedOnesRunsFour

#print axioms CollatzAnalytic.BoundedOnesRunsFour.verifyExit4_k4
#print axioms CollatzAnalytic.BoundedOnesRunsFour.verifyExit4_sound
#print axioms CollatzAnalytic.BoundedOnesRunsFour.onesRuns_le_four_exit_or_one
#print axioms CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_onesRuns_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.onesRuns_le_popcount
#print axioms CollatzAnalytic.BoundedOnesRunsFour.popcount_le_four_exit_or_one
#print axioms CollatzAnalytic.BoundedOnesRunsFour.no_nontrivial_syracuse_cycle_popcount_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.minus_cycle_five_popcount_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.five_plus_cycle_thirteen_popcount_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.nonvacuous_popcount4_above_two_pow_27
#print axioms CollatzAnalytic.BoundedOnesRunsFour.minus_cycle_seventeen_onesRuns_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.five_plus_cycle_thirteen_onesRuns_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.five_plus_cycle_seventeen_onesRuns_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.plus_thirteen_cycle_211_onesRuns_le_four
#print axioms CollatzAnalytic.BoundedOnesRunsFour.nonvacuous_k4_above_two_pow_27
