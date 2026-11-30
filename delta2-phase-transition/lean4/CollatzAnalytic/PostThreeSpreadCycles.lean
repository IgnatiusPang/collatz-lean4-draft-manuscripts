import Mathlib.Tactic
import CollatzLean.TwoSwapCycles
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzAnalytic.SturmianDiscrepancyCycles

/-!
# Post-3 Spread Cycles, All-m Phase-Slip Exclusion, and Image-Separated Orbits (Phase 76, Track 1 Side A)

1. **`IsAdjSwapWord` & Unconditional All-`m` Phase-Slip Exclusion (`CircularTwoSwap`):**
   Whenever `c, c' : List Bool` differ by a single adjacent transposition `b(!b) <-> (!b)b`,
   every periodic phase-slip word `c' ++ c^(m-1)` (`2 ≤ m`) has `CircularTwoSwap` against its
   rotation by `c.length`, and every consecutive double phase-slip word
   `c' ++ c^q ++ c' ++ c^(q+1)` (`q : ℕ`) has `CircularTwoSwap` against its rotation by
   `(q + 1) * c.length`.  By `CollatzAnalytic.no_nontrivial_two_swap_cycles`, no nontrivial
   positive integer Collatz cycle realizes any such word for any `m` or `q`.

2. **Generalized Zero-Inversion + Image-Separation Orbit Collapse:**
   `image_separated_zero_inversion_max_eq_two` extends `SpreadOrbit.max_eq_two` beyond the
   explicit `M ≤ 3 * m` hypothesis to any periodic shortcut orbit whose odd elements lie
   strictly below all even elements and whose even images lie strictly below all odd images.

3. **Non-vacuity (`> 2^27`) and Formal Foils (`3n - 1`, `5n + 1`, `3n + 13`).**
-/

namespace CollatzAnalytic.PostThreeSpreadCycles

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.UniformSpreadCycleExclusion

/-! ## 1. Adjacent-swap words and block indexing -/

/-- Two Boolean words `c` and `c'` of equal length differ by a single adjacent transposition
`[b, !b] <-> [!b, b]`. -/
def IsAdjSwapWord (c c' : List Bool) : Prop :=
  ∃ u v : List Bool, ∃ b : Bool, c = u ++ [b, !b] ++ v ∧ c' = u ++ [!b, b] ++ v

theorem isAdjSwapWord_symm {c c' : List Bool} (h : IsAdjSwapWord c c') :
    IsAdjSwapWord c' c := by
  rcases h with ⟨u, v, b, hc, hc'⟩
  refine ⟨u, v, !b, ?_, ?_⟩ <;> simp [hc, hc']

theorem isAdjSwapWord_length_eq {c c' : List Bool} (h : IsAdjSwapWord c c') :
    c'.length = c.length := by
  rcases h with ⟨u, v, b, hc, hc'⟩
  simp [hc, hc']

theorem isAdjSwapWord_length_ge {c c' : List Bool} (h : IsAdjSwapWord c c') :
    2 ≤ c.length := by
  rcases h with ⟨u, v, b, hc, _⟩
  simp only [hc, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Single phase-slip word `c' ++ c^(m - 1)`. -/
def phaseSlipWord (c c' : List Bool) (m : ℕ) : List Bool :=
  c' ++ (List.replicate (m - 1) c).flatten

/-- Consecutive double phase-slip word `c' ++ c^q ++ c' ++ c^(q + 1)`. -/
def consecDoubleSlipWord (c c' : List Bool) (q : ℕ) : List Bool :=
  c' ++ (List.replicate q c).flatten ++ c' ++ (List.replicate (q + 1) c).flatten

theorem replicate_flatten_length (k : ℕ) (c : List Bool) :
    (List.replicate k c).flatten.length = k * c.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    rw [Nat.succ_mul, Nat.add_comm c.length]

theorem wordAt_replicate_flatten (k : ℕ) (c : List Bool) (i : ℕ)
    (_hc : 0 < c.length) (hi : i < k * c.length) :
    wordAt (List.replicate k c).flatten i = wordAt c (i % c.length) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rcases Nat.lt_or_ge i c.length with hlt | hge
    · rw [wordAt_append_lt hlt, Nat.mod_eq_of_lt hlt]
    · rw [wordAt_append_ge hge]
      have hsub_lt : i - c.length < k * c.length := by
        rw [Nat.succ_mul] at hi
        omega
      rw [ih (i - c.length) hsub_lt]
      have hmod : i % c.length = (i - c.length) % c.length := by
        have h1 : i = (i - c.length) + c.length := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right]
      rw [hmod]

theorem phaseSlipWord_length {c c' : List Bool} {m : ℕ}
    (hlen : c'.length = c.length) (hm : 1 ≤ m) :
    (phaseSlipWord c c' m).length = m * c.length := by
  unfold phaseSlipWord
  rw [List.length_append, hlen, replicate_flatten_length]
  have h1 : m = 1 + (m - 1) := by omega
  conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]

theorem consecDoubleSlipWord_length {c c' : List Bool} (q : ℕ) (hlen : c'.length = c.length) :
    (consecDoubleSlipWord c c' q).length = (2 * q + 3) * c.length := by
  unfold consecDoubleSlipWord
  simp only [List.length_append, hlen, replicate_flatten_length]
  ring

private theorem wordAt_adj_outside {u v : List Bool} {b : Bool} {i : ℕ}
    (hi0 : i ≠ u.length) (hi1 : i ≠ u.length + 1) :
    wordAt (u ++ [b, !b] ++ v) i = wordAt (u ++ [!b, b] ++ v) i := by
  rw [List.append_assoc, List.append_assoc]
  rcases Nat.lt_or_ge i u.length with hlt | hge
  · rw [wordAt_append_lt hlt, wordAt_append_lt hlt]
  · rw [wordAt_append_ge hge, wordAt_append_ge hge]
    have hge2 : 2 ≤ i - u.length := by omega
    rw [wordAt_append_ge (show [b, !b].length ≤ i - u.length from by simp; omega),
        wordAt_append_ge (show [!b, b].length ≤ i - u.length from by simp; omega)]
    rfl

private theorem isAdjSwapPair_at_u {u v : List Bool} {b : Bool} :
    IsAdjSwapPair
      (wordAt (u ++ [b, !b] ++ v) u.length, wordAt (u ++ [b, !b] ++ v) (u.length + 1))
      (wordAt (u ++ [!b, b] ++ v) u.length, wordAt (u ++ [!b, b] ++ v) (u.length + 1)) := by
  have hL0 : wordAt (u ++ [b, !b] ++ v) u.length = b := by
    rw [List.append_assoc, wordAt_append_ge (Nat.le_refl _), Nat.sub_self]; rfl
  have hL1 : wordAt (u ++ [b, !b] ++ v) (u.length + 1) = !b := by
    rw [List.append_assoc, wordAt_append_ge (by omega), show u.length + 1 - u.length = 1 by omega]
    rfl
  have hR0 : wordAt (u ++ [!b, b] ++ v) u.length = !b := by
    rw [List.append_assoc, wordAt_append_ge (Nat.le_refl _), Nat.sub_self]; rfl
  have hR1 : wordAt (u ++ [!b, b] ++ v) (u.length + 1) = b := by
    rw [List.append_assoc, wordAt_append_ge (by omega), show u.length + 1 - u.length = 1 by omega]
    rfl
  rw [hL0, hL1, hR0, hR1]
  cases b <;> simp [IsAdjSwapPair]

private theorem isAdjSwapPair_symm {p q : Bool × Bool} (h : IsAdjSwapPair p q) :
    IsAdjSwapPair q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-! ## 2. All-`m` phase-slip exclusion via `CircularTwoSwap` -/

/-- Every periodic single phase-slip word `c' ++ c^(m - 1)` (`2 ≤ m`, `IsAdjSwapWord c c'`)
satisfies `CircularTwoSwap w (rotateWordLeft c.length w)`. -/
theorem phaseSlipWord_circularTwoSwap {c c' : List Bool} {m : ℕ}
    (hswap : IsAdjSwapWord c c') (hm : 2 ≤ m) :
    CircularTwoSwap (phaseSlipWord c c' m)
      (rotateWordLeft c.length (phaseSlipWord c c' m)) := by
  rcases hswap with ⟨u, v, b, rfl, rfl⟩
  set c := u ++ [b, !b] ++ v
  set c' := u ++ [!b, b] ++ v
  set L := c.length
  set m1L := (m - 1) * L
  have hc'len : c'.length = L := by
    simp only [c, c', L, List.length_append, List.length_cons, List.length_nil]
  have hL2 : 2 ≤ L := by
    simp only [c, L, List.length_append, List.length_cons, List.length_nil]; omega
  have huL : u.length + 2 ≤ L := by
    simp only [c, L, List.length_append, List.length_cons, List.length_nil]; omega
  have hLpos : 0 < L := by omega
  have hm1_ge : L ≤ m1L := by
    dsimp [m1L]
    have h1 : 1 ≤ m - 1 := by omega
    nlinarith
  have hmL : m * L = m1L + L := by
    dsimp [m1L]
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
  have hS_eq : (phaseSlipWord c c' m).length = m1L + L := by
    rw [phaseSlipWord_length hc'len (by omega), hmL]
  have hword_lo : ∀ i < L, wordAt (phaseSlipWord c c' m) i = wordAt c' i := fun i hi => by
    unfold phaseSlipWord
    rw [wordAt_append_lt (by rw [hc'len]; exact hi)]
  have hword_hi : ∀ i, L ≤ i → i < m1L + L →
      wordAt (phaseSlipWord c c' m) i = wordAt c (i % L) := fun i hiL hiS => by
    unfold phaseSlipWord
    rw [wordAt_append_ge (by rw [hc'len]; exact hiL), hc'len]
    have hsub_lt : i - L < (m - 1) * L := by
      show i - L < m1L; omega
    rw [wordAt_replicate_flatten (m - 1) c (i - L) hLpos hsub_lt]
    have hmod : (i - L) % L = i % L := by
      have hadd : i = (i - L) + L := by omega
      conv_rhs => rw [hadd]
      rw [Nat.add_mod_right]
    rw [hmod]
  have hrot_lo : ∀ i, i < m1L →
      wordAt (rotateWordLeft L (phaseSlipWord c c' m)) i = wordAt c (i % L) := fun i hi => by
    have hiS : i < (phaseSlipWord c c' m).length := by rw [hS_eq]; omega
    rw [wordAt_rotateWordLeft L hiS, hS_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [hword_hi (i + L) (by omega) (by omega), Nat.add_mod_right]
  have hrot_hi : ∀ i, m1L ≤ i → i < m1L + L →
      wordAt (rotateWordLeft L (phaseSlipWord c c' m)) i = wordAt c' (i - m1L) :=
    fun i hi1 hiS => by
      rw [wordAt_rotateWordLeft L (by rw [hS_eq]; exact hiS), hS_eq]
      have hmod : (i + L) % (m1L + L) = i - m1L := by
        have hadd : i + L = (i - m1L) + (m1L + L) := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hword_lo _ (by omega)]
  refine ⟨by rw [hS_eq]; omega, rotateWordLeft_length L _, ?_⟩
  refine ⟨u.length, m1L + u.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hS_eq]; omega
  · omega
  · rw [hS_eq]; omega
  · have hp1_0 : u.length < L := by omega
    have hp1_1 : u.length + 1 < L := by omega
    have hp1_lo0 : u.length < m1L := by omega
    have hp1_lo1 : u.length + 1 < m1L := by omega
    rw [hword_lo _ hp1_0, hword_lo _ hp1_1, hrot_lo _ hp1_lo0, hrot_lo _ hp1_lo1,
      Nat.mod_eq_of_lt hp1_0, Nat.mod_eq_of_lt hp1_1]
    exact isAdjSwapPair_symm isAdjSwapPair_at_u
  · rw [hS_eq]
    have hp2_lt : m1L + u.length + 1 < m1L + L := by omega
    rw [Nat.mod_eq_of_lt hp2_lt]
    rw [hword_hi _ (by omega) (by omega), hword_hi _ (by omega) hp2_lt,
      hrot_hi _ (by omega) (by omega), hrot_hi _ (by omega) hp2_lt]
    have hm1 : (m1L + u.length) % L = u.length := by
      dsimp [m1L]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (m1L + u.length + 1) % L = u.length + 1 := by
      dsimp [m1L]
      rw [Nat.add_assoc, Nat.add_comm _ (u.length + 1), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hs1 : m1L + u.length - m1L = u.length := by omega
    have hs2 : m1L + u.length + 1 - m1L = u.length + 1 := by omega
    rw [hm1, hm2, hs1, hs2]
    exact isAdjSwapPair_at_u
  · intro i hiS hi0 hi1 hi2 hi3
    rw [hS_eq] at hiS hi3
    have hp2_lt : m1L + u.length + 1 < m1L + L := by omega
    rw [Nat.mod_eq_of_lt hp2_lt] at hi3
    rcases Nat.lt_or_ge i L with hiL | hiL
    · have hilo : i < m1L := by omega
      rw [hword_lo i hiL, hrot_lo i hilo, Nat.mod_eq_of_lt hiL]
      exact (wordAt_adj_outside hi0 hi1).symm
    · rcases Nat.lt_or_ge i m1L with himid | hihi
      · rw [hword_hi i hiL hiS, hrot_lo i himid]
      · rw [hword_hi i hiL hiS, hrot_hi i hihi hiS]
        have hsub_lt : i - m1L < L := by omega
        have hmod : i % L = i - m1L := by
          have hadd : i = (i - m1L) + m1L := by omega
          conv_lhs => rw [hadd]
          dsimp [m1L]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
        rw [hmod]
        exact wordAt_adj_outside (by omega) (by omega)

/-- **All-`m` phase-slip exclusion theorem (Phase 76 Track 1 Side A):**
No nontrivial positive integer Collatz cycle realizes `c' ++ c^(m - 1)` for any `m ≥ 2` and any
single adjacent-swap block pair `IsAdjSwapWord c c'`. -/
theorem no_nontrivial_phase_slip_collatz_cycle {c c' : List Bool} {S x m : ℕ}
    (hswap : IsAdjSwapWord c c') (hm : 2 ≤ m)
    (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hword : parityVec S x = phaseSlipWord c c' m) : x = 1 ∨ x = 2 := by
  have hS : 1 ≤ S := by
    have := congrArg List.length hword
    rw [parityVec_length, phaseSlipWord_length (isAdjSwapWord_length_eq hswap) (by omega)] at this
    have := isAdjSwapWord_length_ge hswap
    nlinarith
  refine no_nontrivial_two_swap_cycles S x c.length hS hx hcyc ?_
  rw [hword]
  exact phaseSlipWord_circularTwoSwap hswap hm

/-- Concrete `c27`/`c27'` instantiation: rules out the entire infinite phase-slip family
`c27' ++ c27^(m - 1)` (`m ≥ 2`) unconditionally over `ℕ`. -/
theorem c27_isAdjSwapWord : IsAdjSwapWord c27 c27' := by
  refine ⟨c27.take 18, c27.drop 20, false, ?_, ?_⟩ <;> decide

theorem no_nontrivial_c27_phase_slip_cycle {S x m : ℕ}
    (hm : 2 ≤ m) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hword : parityVec S x = phaseSlipWord c27 c27' m) : x = 1 ∨ x = 2 :=
  no_nontrivial_phase_slip_collatz_cycle c27_isAdjSwapWord hm hx hcyc hword

/-! ## 3. Consecutive double phase-slip exclusion (`∀ q : ℕ`) -/

/-- For every `q : ℕ` and every `IsAdjSwapWord c c'`, the consecutive double phase-slip word
`w = c' ++ c^q ++ c' ++ c^(q + 1)` satisfies `CircularTwoSwap w (rotateWordLeft ((q + 1) * c.length) w)`. -/
theorem consecDoublePhaseSlip_circularTwoSwap {c c' : List Bool} (q : ℕ)
    (hswap : IsAdjSwapWord c c') :
    CircularTwoSwap (consecDoubleSlipWord c c' q)
      (rotateWordLeft ((q + 1) * c.length) (consecDoubleSlipWord c c' q)) := by
  rcases hswap with ⟨u, v, b, rfl, rfl⟩
  set c := u ++ [b, !b] ++ v
  set c' := u ++ [!b, b] ++ v
  set L := c.length
  set qL := q * L
  have hc'len : c'.length = L := by
    simp only [c, c', L, List.length_append, List.length_cons, List.length_nil]
  have hL2 : 2 ≤ L := by
    simp only [c, L, List.length_append, List.length_cons, List.length_nil]; omega
  have hLpos : 0 < L := by omega
  have huL : u.length + 2 ≤ L := by
    simp only [c, L, List.length_append, List.length_cons, List.length_nil]; omega
  have hq1 : (q + 1) * L = qL + L := by dsimp [qL]; ring
  have hq2 : (q + 2) * L = qL + 2 * L := by dsimp [qL]; ring
  have hq3 : (q + 3) * L = qL + 3 * L := by dsimp [qL]; ring
  have h2q2 : (2 * q + 2) * L = 2 * qL + 2 * L := by dsimp [qL]; ring
  have hS_eq : (consecDoubleSlipWord c c' q).length = 2 * qL + 3 * L := by
    rw [consecDoubleSlipWord_length q hc'len]
    dsimp [qL]; ring
  have hw0 : ∀ i < L, wordAt (consecDoubleSlipWord c c' q) i = wordAt c' i := fun i hi => by
    unfold consecDoubleSlipWord
    rw [List.append_assoc, List.append_assoc, wordAt_append_lt (by rw [hc'len]; exact hi)]
  have hw1 : ∀ i, L ≤ i → i < qL + L →
      wordAt (consecDoubleSlipWord c c' q) i = wordAt c (i % L) := fun i hiL hiq => by
    have hsplit1 : consecDoubleSlipWord c c' q =
        c' ++ ((List.replicate q c).flatten ++ (c' ++ (List.replicate (q + 1) c).flatten)) := by
      simp [consecDoubleSlipWord]
    rw [hsplit1, wordAt_append_ge (by rw [hc'len]; exact hiL), hc'len]
    rw [wordAt_append_lt (by rw [replicate_flatten_length]; show i - L < qL; omega)]
    rw [wordAt_replicate_flatten q c (i - L) hLpos (by show i - L < qL; omega)]
    have hmod : (i - L) % L = i % L := by
      have h1 : i = (i - L) + L := by omega
      conv_rhs => rw [h1]
      rw [Nat.add_mod_right]
    rw [hmod]
  have hw2 : ∀ i, qL + L ≤ i → i < qL + 2 * L →
      wordAt (consecDoubleSlipWord c c' q) i = wordAt c' (i - (qL + L)) := fun i hi1 hi2 => by
    unfold consecDoubleSlipWord
    have hpre1 : (c' ++ (List.replicate q c).flatten).length = qL + L := by
      rw [List.length_append, hc'len, replicate_flatten_length]
      show L + qL = qL + L; omega
    rw [List.append_assoc, wordAt_append_ge (by rw [hpre1]; exact hi1), hpre1]
    rw [wordAt_append_lt (by rw [hc'len]; omega)]
  have hw3 : ∀ i, qL + 2 * L ≤ i → i < 2 * qL + 3 * L →
      wordAt (consecDoubleSlipWord c c' q) i = wordAt c (i % L) := fun i hi2 hiS => by
    unfold consecDoubleSlipWord
    have hpre2 : (c' ++ (List.replicate q c).flatten ++ c').length = qL + 2 * L := by
      simp only [List.length_append, hc'len, replicate_flatten_length]
      show L + qL + L = qL + 2 * L; omega
    rw [wordAt_append_ge (by rw [hpre2]; exact hi2), hpre2]
    have hsub_lt : i - (qL + 2 * L) < (q + 1) * L := by rw [hq1]; omega
    rw [wordAt_replicate_flatten (q + 1) c (i - (qL + 2 * L)) hLpos hsub_lt]
    have hmod : (i - (qL + 2 * L)) % L = i % L := by
      have h1 : i = (i - (qL + 2 * L)) + (q + 2) * L := by rw [hq2]; omega
      conv_rhs => rw [h1]
      rw [Nat.add_mul_mod_self_right]
    rw [hmod]
  have hrot_mod : ∀ i, i < 2 * qL + 3 * L →
      wordAt (rotateWordLeft (qL + L) (consecDoubleSlipWord c c' q)) i =
        wordAt (consecDoubleSlipWord c c' q) ((i + (qL + L)) % (2 * qL + 3 * L)) :=
    fun i hi => by
      have h := wordAt_rotateWordLeft (qL + L) (w := consecDoubleSlipWord c c' q) (i := i)
        (by rw [hS_eq]; exact hi)
      rw [hS_eq] at h
      exact h
  rw [hq1]
  refine ⟨by rw [hS_eq]; omega, rotateWordLeft_length (qL + L) _, ?_⟩
  refine ⟨qL + L + u.length, qL + 2 * L + u.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hS_eq]; omega
  · omega
  · rw [hS_eq]; omega
  · have hp1_lo : qL + L ≤ qL + L + u.length := by omega
    have hp1_hi : qL + L + u.length + 1 < qL + 2 * L := by omega
    have hp1_s1 : qL + L + u.length < 2 * qL + 3 * L := by omega
    have hp1_s2 : qL + L + u.length + 1 < 2 * qL + 3 * L := by omega
    rw [hw2 _ hp1_lo (by omega), hw2 _ (by omega) hp1_hi]
    rw [hrot_mod _ hp1_s1, hrot_mod _ hp1_s2]
    have hm1 : (qL + L + u.length + (qL + L)) % (2 * qL + 3 * L) = 2 * qL + 2 * L + u.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hm2 : (qL + L + u.length + 1 + (qL + L)) % (2 * qL + 3 * L) =
        2 * qL + 2 * L + u.length + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm1, hm2]
    rw [hw3 _ (by omega) (by omega), hw3 _ (by omega) (by omega)]
    have hsub0 : qL + L + u.length - (qL + L) = u.length := by omega
    have hsub1 : qL + L + u.length + 1 - (qL + L) = u.length + 1 := by omega
    have hmod0 : (2 * qL + 2 * L + u.length) % L = u.length := by
      rw [← h2q2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod1 : (2 * qL + 2 * L + u.length + 1) % L = u.length + 1 := by
      rw [Nat.add_assoc, ← h2q2, Nat.add_comm _ (u.length + 1), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsub0, hsub1, hmod0, hmod1]
    exact isAdjSwapPair_symm isAdjSwapPair_at_u
  · rw [hS_eq]
    have hp2_lt : qL + 2 * L + u.length + 1 < 2 * qL + 3 * L := by omega
    rw [Nat.mod_eq_of_lt hp2_lt]
    rw [hw3 _ (by omega) (by omega), hw3 _ (by omega) hp2_lt]
    rw [hrot_mod _ (by omega), hrot_mod _ hp2_lt]
    have hm1 : (qL + 2 * L + u.length + (qL + L)) % (2 * qL + 3 * L) = u.length := by
      have hadd : qL + 2 * L + u.length + (qL + L) = u.length + (2 * qL + 3 * L) := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (qL + 2 * L + u.length + 1 + (qL + L)) % (2 * qL + 3 * L) = u.length + 1 := by
      have hadd : qL + 2 * L + u.length + 1 + (qL + L) = (u.length + 1) + (2 * qL + 3 * L) := by
        omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2, hw0 _ (by omega), hw0 _ (by omega)]
    have hmod0 : (qL + 2 * L + u.length) % L = u.length := by
      rw [← hq2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod1 : (qL + 2 * L + u.length + 1) % L = u.length + 1 := by
      rw [Nat.add_assoc, ← hq2, Nat.add_comm _ (u.length + 1), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod0, hmod1]
    exact isAdjSwapPair_at_u
  · intro i hiS hi0 hi1 hi2 hi3
    rw [hS_eq] at hiS hi3
    have hp2_lt : qL + 2 * L + u.length + 1 < 2 * qL + 3 * L := by omega
    rw [Nat.mod_eq_of_lt hp2_lt] at hi3
    rw [hrot_mod i hiS]
    rcases Nat.lt_or_ge i L with hi_b0 | hi_geL
    · have hmod : (i + (qL + L)) % (2 * qL + 3 * L) = i + (qL + L) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hw0 i hi_b0, hmod, hw2 _ (by omega) (by omega),
        show i + (qL + L) - (qL + L) = i by omega]
    · rcases Nat.lt_or_ge i (qL + L) with hi_b1 | hi_ge1
      · have hmod : (i + (qL + L)) % (2 * qL + 3 * L) = i + (qL + L) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hw1 i hi_geL hi_b1, hmod, hw3 _ (by omega) (by omega)]
        rw [← hq1, Nat.add_mul_mod_self_right]
      · rcases Nat.lt_or_ge i (qL + 2 * L) with hi_b2 | hi_ge2
        · have hmod : (i + (qL + L)) % (2 * qL + 3 * L) = i + (qL + L) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hw2 i hi_ge1 hi_b2, hmod, hw3 _ (by omega) (by omega)]
          have hsub_lt : i - (qL + L) < L := by omega
          have hmod_r : (i + (qL + L)) % L = i - (qL + L) := by
            have hadd : i + (qL + L) = (i - (qL + L)) + (2 * q + 2) * L := by rw [h2q2]; omega
            rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hmod_r]
          exact (wordAt_adj_outside (by omega) (by omega)).symm
        · rcases Nat.lt_or_ge i (qL + 3 * L) with hi_b3 | hi_ge3
          · have hmod : (i + (qL + L)) % (2 * qL + 3 * L) = i - (qL + 2 * L) := by
              have hadd : i + (qL + L) = (i - (qL + 2 * L)) + (2 * qL + 3 * L) := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hw3 i hi_ge2 hiS, hmod, hw0 _ (by omega)]
            have hsub_lt : i - (qL + 2 * L) < L := by omega
            have hmod_l : i % L = i - (qL + 2 * L) := by
              have hadd : i = (i - (qL + 2 * L)) + (q + 2) * L := by rw [hq2]; omega
              conv_lhs => rw [hadd]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
            rw [hmod_l]
            exact wordAt_adj_outside (by omega) (by omega)
          · have hmod : (i + (qL + L)) % (2 * qL + 3 * L) = i - (qL + 2 * L) := by
              have hadd : i + (qL + L) = (i - (qL + 2 * L)) + (2 * qL + 3 * L) := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hw3 i hi_ge2 hiS, hmod, hw1 _ (by omega) (by omega)]
            have hadd : i = (i - (qL + 2 * L)) + (q + 2) * L := by rw [hq2]; omega
            conv_lhs => rw [hadd]
            rw [Nat.add_mul_mod_self_right]

/-- Every consecutive double phase-slip word `c' ++ c^q ++ c' ++ c^(q + 1)` (`q : ℕ`,
`IsAdjSwapWord c c'`) cannot appear as a nontrivial integer Collatz cycle parity word. -/
theorem no_nontrivial_consec_double_phase_slip_cycle {c c' : List Bool} {S x q : ℕ}
    (hswap : IsAdjSwapWord c c') (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hword : parityVec S x = consecDoubleSlipWord c c' q) : x = 1 ∨ x = 2 := by
  have hS : 1 ≤ S := by
    have := congrArg List.length hword
    rw [parityVec_length, consecDoubleSlipWord_length q (isAdjSwapWord_length_eq hswap)] at this
    have := isAdjSwapWord_length_ge hswap
    nlinarith
  refine no_nontrivial_two_swap_cycles S x ((q + 1) * c.length) hS hx hcyc ?_
  rw [hword]
  exact consecDoublePhaseSlip_circularTwoSwap q hswap

/-! ## 4. Generalized zero-inversion + image-separation collapse beyond `M ≤ 3 * m` -/

/-- Periodic shortcut orbit satisfying zero parity inversions (`odd < even`) and strict image
separation (`T(even) < T(odd)`), without requiring `M ≤ 3 * m`. -/
structure ImageSeparatedZeroInversionOrbit (f : ℕ → ℕ) (S m M : ℕ) : Prop where
  step : ∀ k, f (k + 1) = shortcutStep (f k)
  per : ∀ k, f (k + S) = f k
  lo : ∀ k, m ≤ f k
  hi : ∀ k, f k ≤ M
  m_pos : 1 ≤ m
  S_pos : 1 ≤ S
  zero_inv : ∀ a b, f a % 2 = 1 → f b % 2 = 0 → f a < f b
  img_sep : ∀ a b, f a % 2 = 0 → f b % 2 = 1 → f (a + 1) < f (b + 1)

namespace ImageSeparatedZeroInversionOrbit

variable {f : ℕ → ℕ} {S m M : ℕ}

theorem step_cases (h : ImageSeparatedZeroInversionOrbit f S m M) (k : ℕ) :
    (f k % 2 = 0 ∧ 2 * f (k + 1) = f k) ∨ (f k % 2 = 1 ∧ 2 * f (k + 1) = 3 * f k + 1) := by
  have h1 := h.step k
  simp only [shortcutStep] at h1
  split_ifs at h1 with he <;> omega

theorem pred (h : ImageSeparatedZeroInversionOrbit f S m M) (k : ℕ) : ∃ k', f k = f (k' + 1) := by
  refine ⟨k + S - 1, ?_⟩
  have hS := h.S_pos
  have e : k + S - 1 + 1 = k + S := by omega
  rw [e, h.per k]

theorem iter_eq (h : ImageSeparatedZeroInversionOrbit f S m M) : ∀ t k, iterShortcut t (f k) = f (k + t)
  | 0, _ => rfl
  | t + 1, k => by
    have e : k + (t + 1) = k + 1 + t := by omega
    rw [e, ← iter_eq h t (k + 1), h.step k]; rfl

theorem min_odd (h : ImageSeparatedZeroInversionOrbit f S m M) {i : ℕ} (hi : f i = m) :
    f i % 2 = 1 := by
  have si := h.step_cases i
  have := h.lo (i + 1)
  have := h.m_pos
  omega

theorem max_even (h : ImageSeparatedZeroInversionOrbit f S m M) {j : ℕ} (hj : f j = M) :
    f j % 2 = 0 := by
  have sj := h.step_cases j
  have := h.hi (j + 1)
  omega

theorem adj_step (h : ImageSeparatedZeroInversionOrbit f S m M) {a b : ℕ} (hlt : f a < f b)
    (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 = f b % 2) :
    f (a + 1) < f (b + 1) ∧ ∀ k, ¬ (f (a + 1) < f k ∧ f k < f (b + 1)) := by
  have sa := h.step_cases a
  have sb := h.step_cases b
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  rw [hk']
  have sk := h.step_cases k'
  have hgk := hgap k'
  rcases Nat.mod_two_eq_zero_or_one (f k') with hk0 | hk1 <;>
    rcases Nat.mod_two_eq_zero_or_one (f a) with ha0 | ha1
  · omega
  · have him := h.img_sep k' a hk0 ha1
    omega
  · have him := h.img_sep b k' (by omega) hk1
    omega
  · omega

theorem adj_mixed (h : ImageSeparatedZeroInversionOrbit f S m M) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) {a b : ℕ}
    (hlt : f a < f b) (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 ≠ f b % 2) :
    f a % 2 = 1 ∧ f b % 2 = 0 ∧ f (a + 1) = M ∧ f (b + 1) = m := by
  have hao : f a % 2 = 1 := by
    by_contra hae
    have ha0 : f a % 2 = 0 := by omega
    have hb1 : f b % 2 = 1 := by omega
    have := h.zero_inv b a hb1 ha0
    omega
  have hb0 : f b % 2 = 0 := by omega
  obtain ⟨j', hj'⟩ := h.pred j
  obtain ⟨i', hi'⟩ := h.pred i
  have sj := h.step_cases j'
  have si := h.step_cases i'
  have hj'o : f j' % 2 = 1 := by
    by_contra hj'e
    have hj'0 : f j' % 2 = 0 := by omega
    have := h.hi j'
    have := h.hi a
    have := h.m_pos
    have := h.lo j
    omega
  have hi'e : f i' % 2 = 0 := by
    by_contra hi'o
    have hi'1 : f i' % 2 = 1 := by omega
    have := h.lo i'
    have := h.m_pos
    omega
  have hlt_j'b := h.zero_inv j' b hj'o hb0
  have hgapj := hgap j'
  have hj'_le_a : f j' ≤ f a := by omega
  have hlt_ai' := h.zero_inv a i' hao hi'e
  have hgapi := hgap i'
  have hb_le_i' : f b ≤ f i' := by omega
  have sa := h.step_cases a
  have sb := h.step_cases b
  have := h.hi (a + 1)
  have := h.lo (b + 1)
  exact ⟨hao, hb0, by omega, by omega⟩

theorem adj_start (h : ImageSeparatedZeroInversionOrbit f S m M) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) :
    f (j + 1) < f (i + 1) ∧ ∀ k, ¬ (f (j + 1) < f k ∧ f k < f (i + 1)) := by
  have hMe := h.max_even hj
  have hmo := h.min_odd hi
  refine ⟨h.img_sep j i hMe hmo, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  rw [hk']
  have sk := h.step_cases k'
  have := h.lo k'
  have := h.hi k'
  have si := h.step_cases i
  have sj := h.step_cases j
  omega

theorem adj_chain (h : ImageSeparatedZeroInversionOrbit f S m M) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) :
    ∀ t : ℕ, (∀ s < t, f (j + 1 + s) % 2 = f (i + 1 + s) % 2) →
      f (j + 1 + t) < f (i + 1 + t) ∧ ∀ k, ¬ (f (j + 1 + t) < f k ∧ f k < f (i + 1 + t))
  | 0, _ => h.adj_start hi hj
  | t + 1, hpar => by
    obtain ⟨hlt, hgap⟩ := adj_chain h hi hj t (fun s hs => hpar s (by omega))
    exact h.adj_step hlt hgap (hpar t (by omega))

theorem exists_parity_split (h : ImageSeparatedZeroInversionOrbit f S m M) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) :
    ∃ t, f (j + 1 + t) % 2 ≠ f (i + 1 + t) % 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨hlt, -⟩ := h.adj_chain hi hj (S - 1) (fun s _ => hne s)
  have hS := h.S_pos
  have e : j + 1 + (S - 1) = j + S := by omega
  rw [e, h.per j, hj] at hlt
  have := h.hi (i + 1 + (S - 1))
  omega

/-- Every periodic shortcut orbit with zero parity inversions and strict image separation
collapses to `M = 2`, without any explicit `M ≤ 3 * m` assumption. -/
theorem max_eq_two (h : ImageSeparatedZeroInversionOrbit f S m M) {i j : ℕ}
    (hi : f i = m) (hj : f j = M) : M = 2 := by
  classical
  have hex := h.exists_parity_split hi hj
  have hmin : ∀ s < Nat.find hex, f (j + 1 + s) % 2 = f (i + 1 + s) % 2 :=
    fun s hs => not_not.mp (Nat.find_min hex hs)
  have hsplit := Nat.find_spec hex
  generalize Nat.find hex = t at hmin hsplit
  obtain ⟨hlt, hgap⟩ := h.adj_chain hi hj t hmin
  obtain ⟨hpo, hqe, hpM, hqm⟩ := h.adj_mixed hi hj hlt hgap hsplit
  obtain ⟨hlt0, -⟩ := h.adj_start hi hj
  have hMe := h.max_even hj
  have hmo := h.min_odd hi
  have ht : t = 0 := by
    refine swap_pair_period (p := f (j + 1)) (q := f (i + 1)) hlt0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact parityVec_congr t (fun s hs => by rw [h.iter_eq, h.iter_eq]; exact hmin s hs)
    · rw [h.iter_eq]; exact hpo
    · rw [h.iter_eq, ← Nat.add_assoc, hpM, ← hj]; exact hMe
    · rw [h.iter_eq]; exact hqe
    · rw [h.iter_eq, ← Nat.add_assoc, hqm, ← hi]; exact hmo
    · have e : j + 1 + (t + 2) = j + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (j + 1 + t + 1), hpM, ← hj, ← h.step j]
    · have e : i + 1 + (t + 2) = i + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (i + 1 + t + 1), hqm, ← hi, ← h.step i]
  subst ht
  have sj := h.step_cases j
  have s1 := h.step_cases (j + 1)
  simp only [Nat.add_zero] at hpo hpM
  omega

end ImageSeparatedZeroInversionOrbit

/-- Bound-free orbit form of `ImageSeparatedZeroInversionOrbit.max_eq_two`: any periodic
shortcut cycle with zero parity inversions and separated even/odd images has `x = 1 ∨ x = 2`. -/
theorem no_nontrivial_cycle_of_image_separated_zero_inversion (S x m M : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hm : ∃ i, iterShortcut i x = m) (hM : ∃ j, iterShortcut j x = M)
    (hzero : ∀ a b, iterShortcut a x % 2 = 1 → iterShortcut b x % 2 = 0 →
      iterShortcut a x < iterShortcut b x)
    (himg : ∀ a b, iterShortcut a x % 2 = 0 → iterShortcut b x % 2 = 1 →
      iterShortcut (a + 1) x < iterShortcut (b + 1) x) :
    x = 1 ∨ x = 2 := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hM
  have hm1 : 1 ≤ m := by
    have hp : ∀ k y, 1 ≤ y → 1 ≤ iterShortcut k y := by
      intro k
      induction k with
      | zero => intro y hy; exact hy
      | succ k ih =>
        intro y hy
        exact ih (shortcutStep y) (by unfold shortcutStep; split <;> omega)
    exact hi ▸ hp i x hx
  have hO : ImageSeparatedZeroInversionOrbit (fun k => iterShortcut k x) S m M :=
    { step := fun k => iterShortcut_succ_right k x
      per := fun k => by show iterShortcut (k + S) x = iterShortcut k x; rw [Nat.add_comm, iterShortcut_add, hcyc]
      lo := hlo
      hi := hhi
      m_pos := hm1
      S_pos := hS
      zero_inv := hzero
      img_sep := himg }
  have hM2 := hO.max_eq_two hi hj
  have h0lo : m ≤ x := hlo 0
  have h0hi : x ≤ M := hhi 0
  omega

/-! ## 5. Non-vacuity (`> 2^27`) and Formal Foils -/

/-- Above-sieve non-vacuity for `c27`/`c27'` phase slips at `m = 2`: `cycleDen > 2 ^ 27` and
`CircularTwoSwap` holds on `phaseSlipWord c27 c27' 2`. -/
example : 2 ^ 27 < 2 ^ (phaseSlipWord c27 c27' 2).length -
      3 ^ shortcutOnes (phaseSlipWord c27 c27' 2) ∧
    CircularTwoSwap (phaseSlipWord c27 c27' 2)
      (rotateWordLeft c27.length (phaseSlipWord c27 c27' 2)) :=
  ⟨by decide, phaseSlipWord_circularTwoSwap c27_isAdjSwapWord (by omega)⟩

/-- Foil 1 (`3n - 1` carry foil): `{5, 7}` and `17` are `3n - 1` Syracuse cycles escaping
`no_nontrivial_phase_slip_collatz_cycle` (`3n + 1` sign lock). -/
example : CollatzLean.iterGenSyrD 3 1 true 2 5 = 5 ∧
    CollatzLean.iterGenSyrD 3 1 true 7 17 = 17 :=
  CollatzLean.minus1_cycles_5_17

/-- Foil 2 (`5n + 1` slope foil): `{13, 33, 83}` on `5n + 1`. -/
example : CollatzLean.genSyrStepD 5 1 false 13 = 33 ∧
    CollatzLean.genSyrStepD 5 1 false 33 = 83 ∧
    CollatzLean.genSyrStepD 5 1 false 83 = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 13 1 33 (by unfold CollatzLean.genNumD; decide) (by decide)).1
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 33 1 83 (by unfold CollatzLean.genNumD; decide) (by decide)).1
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 83 5 13 (by unfold CollatzLean.genNumD; decide) (by decide)).1

/-- Foil 3 (`3n + 13` `d > 1` foil): `211` returns in `5` Syracuse steps under `3n + 13`. -/
example : CollatzLean.iterGenSyrD 3 13 false 5 211 = 211 :=
  CollatzLean.plus13_cycle_211.1

/-! ## 6. Axiom audit -/

#print axioms phaseSlipWord_circularTwoSwap
#print axioms no_nontrivial_phase_slip_collatz_cycle
#print axioms no_nontrivial_c27_phase_slip_cycle
#print axioms consecDoublePhaseSlip_circularTwoSwap
#print axioms no_nontrivial_consec_double_phase_slip_cycle
#print axioms ImageSeparatedZeroInversionOrbit.max_eq_two
#print axioms no_nontrivial_cycle_of_image_separated_zero_inversion

end CollatzAnalytic.PostThreeSpreadCycles
