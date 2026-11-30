/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BoundedOnesRunsCycle
import CollatzLean.GenAffineStepOddD

/-!
# Phase 74 Track 1: Collatz cycles with at most three binary runs of ones (`all m`)

Extends `CollatzAnalytic.BoundedOnesRunsCycle` from `K = 2` (`onesRuns ≤ 2`) to `K = 3`
(`onesRuns ≤ 3`) across all periods `p ≥ 1` (`all m`), with `popcount` unrestricted.

Instead of a brute-force 5-tuple clipped case split, we formalize a sound 4-state symbolic
bit-segment carry transducer (`SymSeg`, `Matches`, `symMul3Add`, `symSyr`) whose finite exit
verifier `verifyExit 6` closes all three base patterns (`K = 1, 2, 3`) via a pure kernel
`by decide` check (zero `ofReduceBool`).

Main results:
* `verifyExit_k1`, `verifyExit_k2`, `verifyExit_k3`, and `verifyExit_sound`: pure-kernel
  certificates and symbolic soundness;
* `onesRuns_le_three_exit_or_one`: every odd `n` with `onesRuns n ≤ 3` either reaches `1` or hits
  `4 ≤ onesRuns (iterSyracuse j n)` within `j ≤ 22` Syracuse steps;
* `no_nontrivial_syracuse_cycle_onesRuns_le_three`: any odd Syracuse cycle keeping `onesRuns ≤ 3`
  on every vertex is `n = 1`;
* Foils: `minus_cycle_seventeen_onesRuns_le_three` (`3n - 1` at `17`),
  `five_plus_cycle_thirteen_onesRuns_le_three` (`5n + 1` at `13`),
  `five_plus_cycle_seventeen_onesRuns_le_three` (`5n + 1` at `17`), and
  `plus_thirteen_cycle_211_onesRuns_le_three` (`3n + 13` at `211`) — showing `K = 3` is the first
  run-bound threshold that genuinely breaks on all three dynamic foils;
* `nonvacuous_k3_above_two_pow_27`: explicit witness `2^30 - 11 = 1073741813 > 2^27` exiting at
  step `6`.
-/

namespace CollatzAnalytic.BoundedOnesRunsThree

open CollatzLean CollatzAnalytic.BoundedOnesRunsCycle

/-! ### 1. Symbolic bit-segment patterns -/

/-- A symbolic segment of binary bits (LSB first): either a single fixed bit `fix b` or a
nonempty block `var b` of `k + 1` identical bits (`b ∈ {false, true}`). -/
inductive SymSeg : Type
  | fix : Bool → SymSeg
  | var : Bool → SymSeg
  deriving DecidableEq, Repr

def SymSeg.bit : SymSeg → Bool
  | .fix b => b
  | .var b => b

def headBit : List SymSeg → Option Bool
  | [] => none
  | s :: _ => some s.bit

/-- Number of maximal blocks of `1`s in any integer matching a symbolic bit-segment pattern. -/
def symOnesRuns : List SymSeg → ℕ
  | [] => 0
  | s :: rest =>
    symOnesRuns rest +
      (if s.bit && !(match headBit rest with | some b => b | none => false) then 1 else 0)

/-- `Matches P n` holds when `n` is obtained by instantiating each `var b` segment in `P` to some
block of `k + 1 ≥ 1` identical `b`-bits (LSB first, zero above the MSB). -/
inductive Matches : List SymSeg → ℕ → Prop
  | nil : Matches [] 0
  | fix (b : Bool) (P : List SymSeg) (m : ℕ) :
      Matches P m → Matches (.fix b :: P) (2 * m + b.toNat)
  | var (b : Bool) (k : ℕ) (P : List SymSeg) (m : ℕ) :
      Matches P m →
      Matches (.var b :: P) (2 ^ (k + 1) * m + (if b then 2 ^ (k + 1) - 1 else 0))

theorem matches_mod_two {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    n % 2 = match headBit P with | none => 0 | some b => b.toNat := by
  cases h with
  | nil => rfl
  | fix b P m _ => cases b <;> simp [headBit, SymSeg.bit]
  | var b k P m _ =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [hpow, mul_assoc]
    cases b
    · simp only [headBit, SymSeg.bit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.toNat_false]
      rw [hmul]
      exact Nat.mul_mod_right 2 _
    · simp only [headBit, SymSeg.bit, ↓reduceIte, Bool.toNat_true]
      rw [hmul, hpow]
      omega

theorem onesRuns_of_matches {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    onesRuns n = symOnesRuns P := by
  induction h with
  | nil => exact onesRuns_zero
  | fix b P m hP ih =>
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, onesRuns_two_mul, ih]
      simp [symOnesRuns, SymSeg.bit]
    · rw [Bool.toNat_true, onesRuns_two_mul_add_one, ih]
      have hmod := matches_mod_two hP
      simp only [symOnesRuns, SymSeg.bit, Bool.true_and]
      cases hhb : headBit P with
      | none =>
        rw [hhb] at hmod
        simp [hmod]
      | some b' =>
        rw [hhb] at hmod
        cases b' <;> simp [hmod]
  | var b k P m hP ih =>
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, onesRuns_two_pow_mul, ih,
        symOnesRuns, SymSeg.bit, Bool.false_and, Bool.false_eq_true, Nat.add_zero]
    · simp only [↓reduceIte, onesRuns_append_ones (k + 1) m (by omega), ih, symOnesRuns,
        SymSeg.bit, Bool.true_and]
      have hmod := matches_mod_two hP
      cases hhb : headBit P with
      | none =>
        rw [hhb] at hmod
        simp [hmod]
      | some b' =>
        rw [hhb] at hmod
        cases b' <;> simp [hmod]

/-! ### 2. Symbolic `3n + prev + c` carry transducer and odd-part stripper -/

/-- One-bit carry transition for `3n + prev + c = (2n + prev) + (n + c)`:
`2 * (3m + b + c') + out = 3 * (2m + b) + prev + c`. -/
def stepBit (prev c b : Bool) : Bool × Bool × Bool :=
  let s := b.toNat + prev.toNat + c.toNat
  (decide (s % 2 = 1), b, decide (2 ≤ s))

private theorem stepBit_spec (prev c b : Bool) (m : ℕ) :
    let r := stepBit prev c b
    3 * (2 * m + b.toNat) + prev.toNat + c.toNat =
      2 * (3 * m + r.2.1.toNat + r.2.2.toNat) + r.1.toNat := by
  cases prev <;> cases c <;> cases b <;> simp [stepBit] <;> omega

/-- Symbolic multiplication-and-add `(prev, c, P) ↦ {Q}` over-approximating `3n + prev + c`. -/
def symMul3Add (prev c : Bool) : List SymSeg → List (List SymSeg)
  | [] =>
    match prev.toNat + c.toNat with
    | 0 => [[]]
    | 1 => [[.fix true]]
    | _ => [[.fix false, .fix true]]
  | .fix b :: rest =>
    let r := stepBit prev c b
    (symMul3Add r.2.1 r.2.2 rest).map (.fix r.1 :: ·)
  | .var b :: rest =>
    if prev == b && c == b then
      (symMul3Add b b rest).map (.var b :: ·)
    else
      let r1 := stepBit prev c b
      let br1 := (symMul3Add r1.2.1 r1.2.2 rest).map (.fix r1.1 :: ·)
      if r1.2.1 == b && r1.2.2 == b then
        br1 ++ (symMul3Add b b rest).map (fun q => .fix r1.1 :: .var b :: q)
      else
        let r2 := stepBit r1.2.1 r1.2.2 b
        br1 ++
          (symMul3Add r2.2.1 r2.2.2 rest).map (fun q => .fix r1.1 :: .fix r2.1 :: q) ++
          (symMul3Add b b rest).map (fun q => .fix r1.1 :: .fix r2.1 :: .var b :: q)

private theorem var_true_step_fixed (k m : ℕ) :
    3 * (2 ^ (k + 1) * m + (2 ^ (k + 1) - 1)) + 1 + 1 =
      2 ^ (k + 1) * (3 * m + 1 + 1) + (2 ^ (k + 1) - 1) := by
  set p := 2 ^ (k + 1)
  have hp : 1 ≤ p := Nat.one_le_two_pow
  have hexp : p * (3 * m + 1 + 1) = 3 * (p * m) + 2 * p := by ring
  omega

private theorem var_split_one (b : Bool) (k m : ℕ) :
    2 ^ (k + 2) * m + (if b then 2 ^ (k + 2) - 1 else 0) =
      2 * (2 ^ (k + 1) * m + (if b then 2 ^ (k + 1) - 1 else 0)) + b.toNat := by
  set p := 2 ^ (k + 1)
  have hp : 1 ≤ p := Nat.one_le_two_pow
  have hpow : 2 ^ (k + 2) = 2 * p := by rw [pow_succ]; ring
  have hmul : 2 ^ (k + 2) * m = 2 * (p * m) := by rw [hpow]; ring
  rw [hmul, hpow]
  cases b
  · simp
  · simp; omega

private theorem stepBit_second_stabilizes (prev c b : Bool) :
    let r1 := stepBit prev c b
    let r2 := stepBit r1.2.1 r1.2.2 b
    r2.2.1 = b ∧ r2.2.2 = b := by
  cases prev <;> cases c <;> cases b <;> decide

private theorem mem_symMul3Add_var_fp {b : Bool} {rest Q : List SymSeg} (hQ : Q ∈ symMul3Add b b rest) :
    .var b :: Q ∈ symMul3Add b b (.var b :: rest) := by
  simp [symMul3Add, hQ]

private theorem mem_symMul3Add_var_split_zero {prev c b : Bool} {rest Q : List SymSeg}
    (hne : ¬(prev = b ∧ c = b)) (hQ : Q ∈ symMul3Add (stepBit prev c b).2.1 (stepBit prev c b).2.2 rest) :
    .fix (stepBit prev c b).1 :: Q ∈ symMul3Add prev c (.var b :: rest) := by
  have hneb : (prev == b && c == b) = false := by
    cases prev <;> cases c <;> cases b <;> simp_all
  simp only [symMul3Add, hneb, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [List.mem_append, List.mem_map]
    exact Or.inl ⟨Q, hQ, rfl⟩
  · simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨Q, hQ, rfl⟩)

private theorem mem_symMul3Add_var_split_one_fp {prev c b : Bool} {rest Q : List SymSeg}
    (hne : ¬(prev = b ∧ c = b))
    (hfp1 : (stepBit prev c b).2.1 = b ∧ (stepBit prev c b).2.2 = b)
    (hQ : Q ∈ symMul3Add b b rest) :
    .fix (stepBit prev c b).1 :: .var b :: Q ∈ symMul3Add prev c (.var b :: rest) := by
  have hneb : (prev == b && c == b) = false := by
    cases prev <;> cases c <;> cases b <;> simp_all
  have hfp1b : ((stepBit prev c b).2.1 == b && (stepBit prev c b).2.2 == b) = true := by
    rw [hfp1.1, hfp1.2]; simp
  simp only [symMul3Add, hneb, Bool.false_eq_true, ↓reduceIte, hfp1b, List.mem_append, List.mem_map]
  exact Or.inr ⟨Q, hQ, rfl⟩

private theorem mem_symMul3Add_var_split_two {prev c b : Bool} {rest Q : List SymSeg}
    (hne : ¬(prev = b ∧ c = b))
    (hnfp1 : ¬((stepBit prev c b).2.1 = b ∧ (stepBit prev c b).2.2 = b))
    (hQ : Q ∈ symMul3Add (stepBit (stepBit prev c b).2.1 (stepBit prev c b).2.2 b).2.1
      (stepBit (stepBit prev c b).2.1 (stepBit prev c b).2.2 b).2.2 rest) :
    .fix (stepBit prev c b).1 ::
      .fix (stepBit (stepBit prev c b).2.1 (stepBit prev c b).2.2 b).1 :: Q ∈
        symMul3Add prev c (.var b :: rest) := by
  have hneb : (prev == b && c == b) = false := by
    cases prev <;> cases c <;> cases b <;> simp_all
  have hfp1b : ((stepBit prev c b).2.1 == b && (stepBit prev c b).2.2 == b) = false := by
    cases h1 : (stepBit prev c b).2.1 <;> cases h2 : (stepBit prev c b).2.2 <;> cases b <;> simp_all
  simp only [symMul3Add, hneb, Bool.false_eq_true, ↓reduceIte, hfp1b, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨Q, hQ, rfl⟩)

private theorem mem_symMul3Add_var_split_two_fp {prev c b : Bool} {rest Q : List SymSeg}
    (hne : ¬(prev = b ∧ c = b))
    (hnfp1 : ¬((stepBit prev c b).2.1 = b ∧ (stepBit prev c b).2.2 = b))
    (hQ : Q ∈ symMul3Add b b rest) :
    .fix (stepBit prev c b).1 ::
      .fix (stepBit (stepBit prev c b).2.1 (stepBit prev c b).2.2 b).1 :: .var b :: Q ∈
        symMul3Add prev c (.var b :: rest) := by
  have hneb : (prev == b && c == b) = false := by
    cases prev <;> cases c <;> cases b <;> simp_all
  have hfp1b : ((stepBit prev c b).2.1 == b && (stepBit prev c b).2.2 == b) = false := by
    cases h1 : (stepBit prev c b).2.1 <;> cases h2 : (stepBit prev c b).2.2 <;> cases b <;> simp_all
  simp only [symMul3Add, hneb, Bool.false_eq_true, ↓reduceIte, hfp1b, List.mem_append, List.mem_map]
  exact Or.inr ⟨Q, hQ, rfl⟩

theorem symMul3Add_sound {P : List SymSeg} {n : ℕ} (prev c : Bool) (h : Matches P n) :
    ∃ Q ∈ symMul3Add prev c P, Matches Q (3 * n + prev.toNat + c.toNat) := by
  induction P generalizing n prev c with
  | nil =>
    cases h
    cases prev <;> cases c
    · exact ⟨[], by simp [symMul3Add], Matches.nil⟩
    · exact ⟨[.fix true], by simp [symMul3Add], Matches.fix true [] 0 Matches.nil⟩
    · exact ⟨[.fix true], by simp [symMul3Add], Matches.fix true [] 0 Matches.nil⟩
    · refine ⟨[.fix false, .fix true], by simp [symMul3Add], ?_⟩
      simpa using Matches.fix false [.fix true] 1 (Matches.fix true [] 0 Matches.nil)
  | cons s rest ih =>
    cases h with
    | fix b _ m hm =>
      obtain ⟨Q, hQmem, hQ⟩ := ih (stepBit prev c b).2.1 (stepBit prev c b).2.2 hm
      refine ⟨.fix (stepBit prev c b).1 :: Q, ?_, ?_⟩
      · simp only [symMul3Add, List.mem_map]
        exact ⟨Q, hQmem, rfl⟩
      · rw [stepBit_spec prev c b m]
        exact Matches.fix _ Q _ hQ
    | var b k _ m hm =>
      by_cases hfp : prev = b ∧ c = b
      · obtain ⟨hpv, hcv⟩ := hfp
        rw [hpv, hcv]
        obtain ⟨Q, hQmem, hQ⟩ := ih b b hm
        refine ⟨.var b :: Q, mem_symMul3Add_var_fp hQmem, ?_⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at hQ ⊢
          have hmul : 3 * (2 ^ (k + 1) * m) = 2 ^ (k + 1) * (3 * m) := by ring
          rw [hmul]
          exact Matches.var false k Q (3 * m) hQ
        · simp only [↓reduceIte, Bool.toNat_true] at hQ ⊢
          rw [var_true_step_fixed k m]
          exact Matches.var true k Q (3 * m + 1 + 1) hQ
      · set r1 := stepBit prev c b
        rcases k with _ | k
        · have hn0 : 2 ^ (0 + 1) * m + (if b then 2 ^ (0 + 1) - 1 else 0) = 2 * m + b.toNat := by
            cases b <;> simp
          obtain ⟨Q, hQmem, hQ⟩ := ih r1.2.1 r1.2.2 hm
          refine ⟨.fix r1.1 :: Q, mem_symMul3Add_var_split_zero hfp hQmem, ?_⟩
          rw [hn0, stepBit_spec prev c b m]
          exact Matches.fix _ Q _ hQ
        · rw [var_split_one b k m, stepBit_spec prev c b _]
          by_cases hfp1 : r1.2.1 = b ∧ r1.2.2 = b
          · obtain ⟨Q, hQmem, hQ⟩ := ih b b hm
            refine ⟨.fix r1.1 :: .var b :: Q, mem_symMul3Add_var_split_one_fp hfp hfp1 hQmem,
              Matches.fix _ _ _ ?_⟩
            rw [hfp1.1, hfp1.2]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at hQ ⊢
              have hmul : 3 * (2 ^ (k + 1) * m) = 2 ^ (k + 1) * (3 * m) := by ring
              rw [hmul]
              exact Matches.var false k Q (3 * m) hQ
            · simp only [↓reduceIte, Bool.toNat_true] at hQ ⊢
              rw [var_true_step_fixed k m]
              exact Matches.var true k Q (3 * m + 1 + 1) hQ
          · set r2 := stepBit r1.2.1 r1.2.2 b
            have hstab := stepBit_second_stabilizes prev c b
            rcases k with _ | k
            · have hn1 : 2 ^ (0 + 1) * m + (if b then 2 ^ (0 + 1) - 1 else 0) =
                  2 * m + b.toNat := by cases b <;> simp
              obtain ⟨Q, hQmem, hQ⟩ := ih r2.2.1 r2.2.2 hm
              refine ⟨.fix r1.1 :: .fix r2.1 :: Q,
                mem_symMul3Add_var_split_two hfp hfp1 hQmem, Matches.fix _ _ _ ?_⟩
              rw [hn1, stepBit_spec r1.2.1 r1.2.2 b m]
              exact Matches.fix _ Q _ hQ
            · rw [var_split_one b k m, stepBit_spec r1.2.1 r1.2.2 b _]
              obtain ⟨Q, hQmem, hQ⟩ := ih b b hm
              refine ⟨.fix r1.1 :: .fix r2.1 :: .var b :: Q,
                mem_symMul3Add_var_split_two_fp hfp hfp1 hQmem,
                Matches.fix _ _ _ (Matches.fix _ _ _ ?_)⟩
              have hst1 : r2.2.1 = b := hstab.1
              have hst2 : r2.2.2 = b := hstab.2
              rw [hst1, hst2]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at hQ ⊢
                have hmul : 3 * (2 ^ (k + 1) * m) = 2 ^ (k + 1) * (3 * m) := by ring
                rw [hmul]
                exact Matches.var false k Q (3 * m) hQ
              · simp only [↓reduceIte, Bool.toNat_true] at hQ ⊢
                rw [var_true_step_fixed k m]
                exact Matches.var true k Q (3 * m + 1 + 1) hQ

/-- Strip leading `0`-segments (`fix false`, `var false`), preserving `oddPart`. -/
def symOddPart : List SymSeg → List SymSeg
  | [] => []
  | .fix false :: rest => symOddPart rest
  | .var false :: rest => symOddPart rest
  | s :: rest => s :: rest

private theorem oddPart_of_odd (m : ℕ) (hm : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  have hne : ¬(0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

theorem oddPart_of_matches_pos {Q : List SymSeg} {m : ℕ} (hm : 1 ≤ m) (h : Matches Q m) :
    Matches (symOddPart Q) (oddPart m) := by
  induction h with
  | nil => omega
  | fix b Q' m' hm' ih =>
    cases b
    · simp only [symOddPart, Bool.toNat_false, Nat.add_zero] at hm ⊢
      have hm'pos : 1 ≤ m' := by omega
      have hev : oddPart (2 * m') = oddPart m' := by
        simpa using oddPart_two_pow_mul_any_62 1 m'
      rw [hev]
      exact ih hm'pos
    · have hodd : (2 * m' + (true : Bool).toNat) % 2 = 1 := by
        rw [Bool.toNat_true]; omega
      rw [oddPart_of_odd _ hodd]
      exact Matches.fix true Q' m' hm'
  | var b k Q' m' hm' ih =>
    cases b
    · simp only [symOddPart, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm ⊢
      have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hm'pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm
        · exact hpos
      rw [oddPart_two_pow_mul_any_62 (k + 1) m']
      exact ih hm'pos
    · have hodd : (2 ^ (k + 1) * m' + (if true then 2 ^ (k + 1) - 1 else 0)) % 2 = 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have hmul : 2 ^ (k + 1) * m' = 2 * (2 ^ k * m') := by rw [hpow, mul_assoc]
        simp only [↓reduceIte]; rw [hmul, hpow]; omega
      rw [oddPart_of_odd _ hodd]
      exact Matches.var true k Q' m' hm'

/-- Symbolic Syracuse transition `n ↦ oddPart (3n + 1)` with duplicate elimination. -/
def symSyr (P : List SymSeg) : List (List SymSeg) :=
  ((symMul3Add false true P).map symOddPart).eraseDups

theorem symSyr_sound {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    ∃ Q ∈ symSyr P, Matches Q (syracuseStep n) := by
  obtain ⟨R, hRmem, hR⟩ := symMul3Add_sound false true h
  have hpos : 1 ≤ 3 * n + (false : Bool).toNat + (true : Bool).toNat := by simp
  refine ⟨symOddPart R, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨R, hRmem, rfl⟩), ?_⟩
  have heq : 3 * n + (false : Bool).toNat + (true : Bool).toNat = 3 * n + 1 := by simp
  rw [heq] at hR
  exact oddPart_of_matches_pos hpos hR

/-! ### 3. Fast kernel-decidable verifier and concrete exit check -/

/-- Exact evaluation of an all-`fix` symbolic pattern; returns `none` if any `var` occurs. -/
def evalConcrete : List SymSeg → Option ℕ
  | [] => some 0
  | .var _ :: _ => none
  | .fix b :: rest => (evalConcrete rest).map (fun m => 2 * m + b.toNat)

theorem evalConcrete_sound {P : List SymSeg} {n v : ℕ}
    (h : Matches P n) (he : evalConcrete P = some v) : n = v := by
  induction h generalizing v with
  | nil => simp [evalConcrete] at he; exact he
  | fix b P m _ ih =>
    simp only [evalConcrete, Option.map_eq_some_iff] at he
    obtain ⟨v', hv', rfl⟩ := he
    rw [ih hv']
  | var => simp [evalConcrete] at he

/-- Structurally recursive binary run-counter fast in kernel `decide` (exact for `x < 2^fuel`). -/
def fastOnesRuns : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else fastOnesRuns fuel (x / 2) + (if x % 2 = 1 ∧ (x / 2) % 2 = 0 then 1 else 0)

theorem fastOnesRuns_eq (fuel x : ℕ) (hx : x < 2 ^ fuel) :
    fastOnesRuns fuel x = onesRuns x := by
  induction fuel generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; rfl
  | succ fuel ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rfl
    · have hx2 : x / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hx; omega
      simp only [fastOnesRuns, Nat.ne_of_gt hpos, ↓reduceIte]
      rw [onesRuns_step x hpos, ih (x / 2) hx2]

/-- Structurally recursive odd-part extractor fast in kernel `decide` (exact for `x < 2^fuel`). -/
def fastOddPart : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x > 0 ∧ x % 2 = 0 then fastOddPart fuel (x / 2) else x

theorem fastOddPart_eq (fuel x : ℕ) (hx : x < 2 ^ fuel) :
    fastOddPart fuel x = oddPart x := by
  induction fuel generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; rw [oddPart]; simp [fastOddPart]
  | succ fuel ih =>
    simp only [fastOddPart]
    rw [oddPart]
    split
    · rename_i h
      have hx2 : x / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hx; omega
      exact ih (x / 2) hx2
    · rfl

/-- Bounded concrete exit check using fast evaluators (`< 4096` guarantees `< 2^14` for `3n+1`). -/
def checkConcreteExit : ℕ → ℕ → Bool
  | 0, n => n == 1 || (n < 4096 && Nat.ble 4 (fastOnesRuns 12 n))
  | steps + 1, n =>
    if n == 1 then true
    else if n < 4096 then
      if Nat.ble 4 (fastOnesRuns 12 n) then true
      else checkConcreteExit steps (fastOddPart 14 (3 * n + 1))
    else false

theorem checkConcreteExit_sound (steps n : ℕ) (hc : checkConcreteExit steps n = true) :
    ∃ j ≤ steps, iterSyracuse j n = 1 ∨ 4 ≤ onesRuns (iterSyracuse j n) := by
  induction steps generalizing n with
  | zero =>
    simp only [checkConcreteExit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    refine ⟨0, le_refl 0, ?_⟩
    rcases hc with rfl | ⟨hlt, hfr⟩
    · left; rfl
    · right
      show 4 ≤ onesRuns n
      rw [← fastOnesRuns_eq 12 n (by omega)]
      exact Nat.le_of_ble_eq_true hfr
  | succ steps ih =>
    simp only [checkConcreteExit] at hc
    split at hc
    · rename_i h1
      have hn1 : n = 1 := by simpa using h1
      exact ⟨0, by omega, Or.inl hn1⟩
    · split at hc
      · rename_i hne hlt
        split at hc
        · rename_i hfr
          refine ⟨0, by omega, Or.inr ?_⟩
          show 4 ≤ onesRuns n
          rw [← fastOnesRuns_eq 12 n (by omega)]
          exact Nat.le_of_ble_eq_true hfr
        · have hsyr : fastOddPart 14 (3 * n + 1) = syracuseStep n :=
            fastOddPart_eq 14 (3 * n + 1) (by omega)
          rw [hsyr] at hc
          obtain ⟨j, hj, hres⟩ := ih (syracuseStep n) hc
          exact ⟨j + 1, by omega, hres⟩
      · simp at hc

/-- Symbolic exit verifier: stops immediately if `symOnesRuns P ≥ 4` or concrete exit holds;
otherwise advances all symbolic Syracuse successors up to `fuel` steps. -/
def verifyExit : ℕ → List SymSeg → Bool
  | fuel, P =>
    if Nat.ble 4 (symOnesRuns P) then true
    else match evalConcrete P with
      | some v => checkConcreteExit 16 v
      | none =>
        match fuel with
        | 0 => false
        | fuel' + 1 => (symSyr P).all (verifyExit fuel')

theorem verifyExit_sound {fuel : ℕ} {P : List SymSeg} {n : ℕ}
    (h : Matches P n) (hv : verifyExit fuel P = true) :
    ∃ j ≤ fuel + 16, iterSyracuse j n = 1 ∨ 4 ≤ onesRuns (iterSyracuse j n) := by
  induction fuel generalizing P n with
  | zero =>
    simp only [verifyExit] at hv
    split at hv
    · rename_i h4
      refine ⟨0, by omega, Or.inr ?_⟩
      show 4 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h4
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit_sound 16 n hv
        exact ⟨j, by omega, hres⟩
      · simp at hv
  | succ fuel ih =>
    simp only [verifyExit] at hv
    split at hv
    · rename_i h4
      refine ⟨0, by omega, Or.inr ?_⟩
      show 4 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h4
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit_sound 16 n hv
        exact ⟨j, by omega, hres⟩
      · simp only [List.all_eq_true] at hv
        obtain ⟨Q, hQmem, hQ⟩ := symSyr_sound h
        obtain ⟨j, hj, hres⟩ := ih hQ (hv Q hQmem)
        exact ⟨j + 1, by omega, hres⟩

/-- Pure-kernel `decide` certificate for `K = 1` (zero `ofReduceBool`). -/
theorem verifyExit_k1 : verifyExit 6 [.var true] = true := by decide

/-- Pure-kernel `decide` certificate for `K = 2` (zero `ofReduceBool`). -/
theorem verifyExit_k2 : verifyExit 6 [.var true, .var false, .var true] = true := by decide

set_option maxHeartbeats 1000000 in
/-- Pure-kernel `decide` certificate for `K = 3` (zero `ofReduceBool`). -/
theorem verifyExit_k3 :
    verifyExit 6 [.var true, .var false, .var true, .var false, .var true] = true := by
  decide

/-! ### 4. Exhaustion of odd integers with `onesRuns n ≤ 3` -/

private theorem matches_onesRuns_eq_one {n : ℕ} (hodd : n % 2 = 1) (h : onesRuns n = 1) :
    Matches [.var true] n := by
  obtain ⟨p, hp, e⟩ := odd_onesRuns_eq_one n hodd h
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have en : n = 2 ^ (k + 1) * 0 + (if true then 2 ^ (k + 1) - 1 else 0) := by simp; omega
  rw [en]
  exact Matches.var true k [] 0 Matches.nil

private theorem matches_var_cons_of_even_pos {c m : ℕ} (P : List SymSeg) (hc : 1 ≤ c)
    (hm_even : m % 2 = 0) (hm_pos : 0 < m)
    (hrec : ∀ M : ℕ, M % 2 = 1 → onesRuns M = onesRuns m → Matches P M) :
    Matches (.var true :: .var false :: P) (2 ^ c * m + (2 ^ c - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  obtain ⟨g, M, hModd, em⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  have hMo : M % 2 = 1 := Nat.odd_iff.mp hModd
  have hg : 1 ≤ g := by
    by_contra hg0
    have : g = 0 := by omega
    subst this; norm_num at em; omega
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
  have hrM : onesRuns M = onesRuns m := by rw [em, onesRuns_two_pow_mul]
  have hPM := hrec M hMo hrM
  have hm_form : m = 2 ^ (j + 1) * M + (if false then 2 ^ (j + 1) - 1 else 0) := by
    simp; exact em
  have hmatch_m : Matches (.var false :: P) m := by
    rw [hm_form]
    exact Matches.var false j P M hPM
  have hn_form : 2 ^ (k + 1) * m + (2 ^ (k + 1) - 1) =
      2 ^ (k + 1) * m + (if true then 2 ^ (k + 1) - 1 else 0) := by simp
  rw [hn_form]
  exact Matches.var true k (.var false :: P) m hmatch_m

theorem matches_odd_of_onesRuns_le_three (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 3) :
    Matches [.var true] n ∨
    Matches [.var true, .var false, .var true] n ∨
    Matches [.var true, .var false, .var true, .var false, .var true] n := by
  obtain ⟨c1, m1, hc1, hm1_even, en1⟩ := exists_append_ones n hodd
  have hr1 := onesRuns_append_ones_even c1 m1 hc1 hm1_even
  rw [← en1] at hr1
  rcases Nat.eq_zero_or_pos m1 with rfl | hm1_pos
  · left
    obtain ⟨k1, rfl⟩ : ∃ k1, c1 = k1 + 1 := ⟨c1 - 1, by omega⟩
    rw [en1]
    simpa using Matches.var true k1 [] 0 Matches.nil
  · have hm1_pos_r := onesRuns_pos m1 hm1_pos
    by_cases hm1_le1 : onesRuns m1 ≤ 1
    · right; left
      rw [en1]
      exact matches_var_cons_of_even_pos [.var true] hc1 hm1_even hm1_pos
        (fun M hMo hrM => matches_onesRuns_eq_one hMo (by omega))
    · right; right
      rw [en1]
      refine matches_var_cons_of_even_pos [.var true, .var false, .var true] hc1 hm1_even
        hm1_pos (fun M1 hM1o hrM1 => ?_)
      obtain ⟨c2, m2, hc2, hm2_even, eM1⟩ := exists_append_ones M1 hM1o
      have hr2 := onesRuns_append_ones_even c2 m2 hc2 hm2_even
      rw [← eM1] at hr2
      have hm2_pos : 0 < m2 := by
        by_contra hm2_0
        have hm2_eq : m2 = 0 := by omega
        subst hm2_eq
        simp [onesRuns_zero] at hr2
        omega
      have hm2_pos_r := onesRuns_pos m2 hm2_pos
      have hm2_eq1 : onesRuns m2 = 1 := by omega
      rw [eM1]
      exact matches_var_cons_of_even_pos [.var true] hc2 hm2_even hm2_pos
        (fun M2 hM2o hrM2 => matches_onesRuns_eq_one hM2o (by omega))

/-! ### 5. Main `K = 3` theorems (`all m`) -/

/-- **`K = 3`, all `n`:** every odd integer with at most three runs of ones either reaches `1` or
attains at least four runs of ones within `22` Syracuse steps (`popcount` unrestricted). -/
theorem onesRuns_le_three_exit_or_one (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 3) :
    ∃ j ≤ 22, iterSyracuse j n = 1 ∨ 4 ≤ onesRuns (iterSyracuse j n) := by
  rcases matches_odd_of_onesRuns_le_three n hodd h with hm | hm | hm
  · exact verifyExit_sound hm verifyExit_k1
  · exact verifyExit_sound hm verifyExit_k2
  · exact verifyExit_sound hm verifyExit_k3

private theorem iterSyracuse_mul_period_three (p n : ℕ) (hcyc : iterSyracuse p n = n) (j : ℕ) :
    iterSyracuse (j * p) n = n := by
  induction j with
  | zero => simp [iterSyracuse]
  | succ j ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]

/-- **`K = 3` cycle corollary (`all m`):** every odd Syracuse cycle all of whose vertices keep at
most three runs of ones is the fixed point `n = 1` (`popcount` unrestricted, all periods `p ≥ 1`). -/
theorem no_nontrivial_syracuse_cycle_onesRuns_le_three (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 3) : n = 1 := by
  obtain ⟨j, _, hj⟩ := onesRuns_le_three_exit_or_one n hodd (hruns 0)
  rcases hj with h1 | h4
  · obtain ⟨q, hq⟩ : ∃ q, j ≤ q * p := ⟨j, Nat.le_mul_of_pos_right j hp⟩
    have hper := iterSyracuse_mul_period_three p n hcyc q
    have hsplit : q * p = j + (q * p - j) := by omega
    rw [hsplit, iterSyracuse_add, h1, iterSyracuse_one] at hper
    exact hper.symm
  · have := hruns j
    omega

/-! ### 6. Machine-checked foils inside `onesRuns ≤ 3` and `> 2^27` non-vacuity -/

/-- Decidable bounded cycle + `onesRuns ≤ 3` verifier for general `(q, dAbs, minus)` maps. -/
private def checkCycleRunsLe3D (q dAbs : ℕ) (minus : Bool) (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == target
  | k + 1, x =>
    let num := genNumD q dAbs minus x
    Nat.blt num 16384 && Nat.blt x 4096 && Nat.ble (fastOnesRuns 12 x) 3 &&
      checkCycleRunsLe3D q dAbs minus target k (fastOddPart 14 num)

private theorem checkCycleRunsLe3D_sound (q dAbs : ℕ) (minus : Bool) (target : ℕ) :
    ∀ k x, checkCycleRunsLe3D q dAbs minus target k x = true →
      iterGenSyrD q dAbs minus k x = target ∧
      ∀ r, r < k → onesRuns (iterGenSyrD q dAbs minus r x) ≤ 3
  | 0, x, hc => by
    simp only [checkCycleRunsLe3D, beq_iff_eq] at hc
    exact ⟨hc, fun r hr => by omega⟩
  | k + 1, x, hc => by
    simp only [checkCycleRunsLe3D, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hnum, hx⟩, hfr⟩, hrest⟩ := hc
    have hnum' : genNumD q dAbs minus x < 16384 := by simpa using hnum
    have hx' : x < 4096 := by simpa using hx
    have hfr' : fastOnesRuns 12 x ≤ 3 := Nat.le_of_ble_eq_true hfr
    have hsyr : fastOddPart 14 (genNumD q dAbs minus x) = genSyrStepD q dAbs minus x :=
      fastOddPart_eq 14 (genNumD q dAbs minus x) hnum'
    rw [hsyr] at hrest
    obtain ⟨hend, hrem⟩ := checkCycleRunsLe3D_sound q dAbs minus target k _ hrest
    refine ⟨hend, fun r hr => ?_⟩
    rcases r with _ | r
    · show onesRuns x ≤ 3
      rw [← fastOnesRuns_eq 12 x hx']
      exact hfr'
    · exact hrem r (by omega)

private theorem periodic_iterGenSyrD_runs_le_three {q dAbs : ℕ} {minus : Bool} {p n : ℕ}
    (hp : 0 < p) (hc : checkCycleRunsLe3D q dAbs minus n p n = true) :
    iterGenSyrD q dAbs minus p n = n ∧ ∀ k, onesRuns (iterGenSyrD q dAbs minus k n) ≤ 3 := by
  obtain ⟨hcyc, hrem⟩ := checkCycleRunsLe3D_sound q dAbs minus n p n hc
  refine ⟨hcyc, fun k => ?_⟩
  have hmod : iterGenSyrD q dAbs minus k n = iterGenSyrD q dAbs minus (k % p) n := by
    conv_lhs => rw [← Nat.div_add_mod k p]
    rw [iterGenSyrD_add]
    have hmul : ∀ t : ℕ, iterGenSyrD q dAbs minus (p * t) n = n := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hcyc]
    rw [hmul]
  rw [hmod]
  exact hrem _ (Nat.mod_lt k hp)

/-- **Foil 1 (`3n - 1`):** `17` generates a period-`7` nontrivial Syracuse cycle (`17 → 25 → 37 →
55 → 41 → 61 → 91 → 17`) every vertex of which has `onesRuns ≤ 3`. -/
theorem minus_cycle_seventeen_onesRuns_le_three :
    iterGenSyrD 3 1 true 7 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 3 1 true k 17) ≤ 3 :=
  periodic_iterGenSyrD_runs_le_three (by decide) (by decide)

/-- **Foil 3a (`5n + 1`):** `13 → 33 → 83 → 13` is a nontrivial `5n + 1` Syracuse cycle inside
`onesRuns ≤ 3` (`K = 3` is the first run threshold broken by `5n + 1`). -/
theorem five_plus_cycle_thirteen_onesRuns_le_three :
    iterGenSyrD 5 1 false 3 13 = 13 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 13) ≤ 3 :=
  periodic_iterGenSyrD_runs_le_three (by decide) (by decide)

/-- **Foil 3b (`5n + 1`):** `17 → 43 → 27 → 17` is a second nontrivial `5n + 1` cycle inside
`onesRuns ≤ 3`. -/
theorem five_plus_cycle_seventeen_onesRuns_le_three :
    iterGenSyrD 5 1 false 3 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 17) ≤ 3 :=
  periodic_iterGenSyrD_runs_le_three (by decide) (by decide)

/-- **Foil 5 (`3n + 13`):** `211 → 323 → 491 → 743 → 1121 → 211` is a primitive `3n + 13` cycle
every vertex of which has `onesRuns = 3`. -/
theorem plus_thirteen_cycle_211_onesRuns_le_three :
    iterGenSyrD 3 13 false 5 211 = 211 ∧ ∀ k, onesRuns (iterGenSyrD 3 13 false k 211) ≤ 3 :=
  periodic_iterGenSyrD_runs_le_three (by decide) (by decide)

/-- Non-vacuity above `2^27`: `n = 2^30 - 11 = 1073741813` is odd, has three runs of ones, and
its sixth Syracuse iterate `764411903 = 728 * 2^20 + (2^20 - 1)` has four runs of ones. -/
theorem nonvacuous_k3_above_two_pow_27 :
    ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 3 ∧
      iterSyracuse 6 n = 764411903 ∧ 4 ≤ onesRuns (iterSyracuse 6 n) := by
  have h1 : syracuseStep (2 ^ 30 - 11) = 3 * 2 ^ 25 - 1 :=
    syracuseStep_eq_of_factor _ 5 _ (by norm_num) (by norm_num)
  have h2 : syracuseStep (3 * 2 ^ 25 - 1) = 9 * 2 ^ 24 - 1 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h3 : syracuseStep (9 * 2 ^ 24 - 1) = 27 * 2 ^ 23 - 1 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h4 : syracuseStep (27 * 2 ^ 23 - 1) = 81 * 2 ^ 22 - 1 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h5 : syracuseStep (81 * 2 ^ 22 - 1) = 243 * 2 ^ 21 - 1 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h6 : syracuseStep (243 * 2 ^ 21 - 1) = 764411903 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have hstep6 : iterSyracuse 6 (2 ^ 30 - 11) = 764411903 := by
    change syracuseStep (syracuseStep (syracuseStep (syracuseStep (syracuseStep
      (syracuseStep (2 ^ 30 - 11)))))) = 764411903
    rw [h1, h2, h3, h4, h5, h6]
  refine ⟨2 ^ 30 - 11, by norm_num, by norm_num, ?_, hstep6, ?_⟩
  · have hm : Matches [.var true, .var false, .var true, .var false, .var true] (2 ^ 30 - 11) := by
      have e : 2 ^ 30 - 11 =
          2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 26 * 0 + (2 ^ 26 - 1)) + 0) + (2 ^ 1 - 1)) + 0) +
            (2 ^ 1 - 1) := by norm_num
      rw [e]
      exact Matches.var true 0 _ _ (Matches.var false 0 _ _ (Matches.var true 0 _ _
        (Matches.var false 0 _ _ (Matches.var true 25 [] 0 Matches.nil))))
    rw [onesRuns_of_matches hm]
    decide
  · rw [hstep6]
    have hm : 764411903 = 2 ^ 20 * 728 + (2 ^ 20 - 1) := by norm_num
    rw [hm, onesRuns_append_ones_even 20 728 (by omega) (by decide)]
    rw [← fastOnesRuns_eq 12 728 (by decide)]
    decide

example : ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 3 ∧
    ∃ j ≤ 22, iterSyracuse j n = 1 ∨ 4 ≤ onesRuns (iterSyracuse j n) := by
  obtain ⟨n, hgt, hodd, hr, _, _⟩ := nonvacuous_k3_above_two_pow_27
  exact ⟨n, hgt, hodd, hr, onesRuns_le_three_exit_or_one n hodd hr⟩

end CollatzAnalytic.BoundedOnesRunsThree

#print axioms CollatzAnalytic.BoundedOnesRunsThree.verifyExit_k1
#print axioms CollatzAnalytic.BoundedOnesRunsThree.verifyExit_k2
#print axioms CollatzAnalytic.BoundedOnesRunsThree.verifyExit_k3
#print axioms CollatzAnalytic.BoundedOnesRunsThree.verifyExit_sound
#print axioms CollatzAnalytic.BoundedOnesRunsThree.onesRuns_le_three_exit_or_one
#print axioms CollatzAnalytic.BoundedOnesRunsThree.no_nontrivial_syracuse_cycle_onesRuns_le_three
#print axioms CollatzAnalytic.BoundedOnesRunsThree.minus_cycle_seventeen_onesRuns_le_three
#print axioms CollatzAnalytic.BoundedOnesRunsThree.five_plus_cycle_thirteen_onesRuns_le_three
#print axioms CollatzAnalytic.BoundedOnesRunsThree.five_plus_cycle_seventeen_onesRuns_le_three
#print axioms CollatzAnalytic.BoundedOnesRunsThree.plus_thirteen_cycle_211_onesRuns_le_three
#print axioms CollatzAnalytic.BoundedOnesRunsThree.nonvacuous_k3_above_two_pow_27
