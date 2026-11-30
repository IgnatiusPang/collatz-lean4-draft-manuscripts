import CollatzAnalytic.EffectivePillai23
import CollatzAnalytic.EffectiveMultiTermSUnit

/-!
# Phase 67 Track 4: Sparse Base-2 / Base-3 Digit Gap (`SparseBase23DigitGap`)

A number with two binary digits that is a power of three up to a small error `d`,
`2 ^ a + 2 ^ b = 3 ^ c + d`, has a logarithmically small digit gap `a - b`.

* `sparse_two_term_pow_bound`: `2 ^ a ≤ max d (2 ^ b) * (11801 ^ 22890 * a ^ 14 + 1)`.
* `sparse_two_term_gap_bound`: `2 ^ (a - b) ≤ max d 1 * (11801 ^ 22890 * a ^ 14 + 1)`.
* `sparse_two_term_gap_le`: `a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 320475`.
* `sparse_two_two_term_gap_bound`: the instance `d = 3 ^ e`.
* Phase 69A (tight constant `K = 15 * 10 ^ 55 ≤ 2 ^ 187`): `sparse_two_term_pow_bound_tight`,
  `sparse_two_term_gap_bound_tight`, `sparse_two_two_term_gap_bound_tight` and
  `sparse_two_term_gap_le_tight : a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 202`,
  all instances of the generic `sparse_two_term_gap_le_of_measure`.
* `foil_24_gap_unbounded`, `foil_24_no_poly_gap_bound`: for the multiplicatively dependent
  pair `(2, 4)` the gap is unbounded at fixed `d = 2 ^ b` and no bound of this polynomial shape
  holds, so the `(2, 3)` statement genuinely uses the two-logarithm measure.
* `no_vanishing_subsum_of_pos_coeffs`, `sparse_three_term_no_vanishing_subsum`: the term lists
  attached to the equation carry no proper vanishing subsum (the `HasVanishingSubsum` guard of
  `EffectiveMultiTermSUnit`).

None of the gap theorems needs `b ≤ a` (for `a < b` the truncated gap is `0`), nor any size
hypothesis on `d`.  Route: `|2 ^ a - 3 ^ c| = |d - 2 ^ b| ≤ max d (2 ^ b)` and the workhorse
`EffectivePillai23.pillai_gap_lower`.
-/

namespace CollatzAnalytic.SparseBase23DigitGap

open CollatzAnalytic.EffectivePillai23
open CollatzAnalytic.EffectiveMultiTermSUnit

/-! ## 1. Generic-measure forms -/

/-- Generic-measure form of `sparse_two_term_pow_bound`. -/
theorem sparse_two_term_pow_bound_of_measure {K κ : ℕ} (hK : LinearFormMeasure23 K κ)
    {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ a ≤ max d (2 ^ b) * (K * a ^ κ + 1) := by
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hl := le_max_left d (2 ^ b)
  have hr := le_max_right d (2 ^ b)
  generalize max d (2 ^ b) = g at hl hr ⊢
  exact (pillai_gap_lower hK (x := a) (y := c) (g := g) (by omega) (by omega) (by omega)).1

/-- Generic-measure form of `sparse_two_term_gap_bound`. -/
theorem sparse_two_term_gap_bound_of_measure {K κ : ℕ} (hK : LinearFormMeasure23 K κ)
    {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ (a - b) ≤ max d 1 * (K * a ^ κ + 1) := by
  have hp := sparse_two_term_pow_bound_of_measure hK h
  generalize K * a ^ κ + 1 = M at hp ⊢
  rcases Nat.lt_or_ge (2 ^ b) d with hd | hd
  · rw [max_eq_left hd.le] at hp
    have hd1 : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) hd
    rw [max_eq_left hd1]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a b)) hp
  · rw [max_eq_right hd] at hp
    have hM : 2 ^ (a - b) ≤ M := by
      rcases Nat.lt_or_ge a b with hab | hba
      · have h0 : a - b = 0 := by omega
        rw [h0, pow_zero]
        have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · omega
        · exact hM
      · have hsplit : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by
          rw [← pow_add, Nat.sub_add_cancel hba]
        rw [hsplit, mul_comm] at hp
        exact Nat.le_of_mul_le_mul_left hp (by positivity)
    exact le_trans hM (Nat.le_mul_of_pos_left M (lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)))

/-- Generic closed logarithmic form: a `κ = 14` measure with `K ≤ 2 ^ E` gives
    `a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + (E + 15)`. -/
theorem sparse_two_term_gap_le_of_measure {K E : ℕ} (hK : LinearFormMeasure23 K 14)
    (hE : K ≤ 2 ^ E) {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + (E + 15) := by
  have h0 := exponent_le_of_pillai_shape hE (sparse_two_term_gap_bound_of_measure hK h)
  omega

/-! ## 2. Unconditional `(2, 3)` digit-gap theorems -/

/-- **Sparse two-term power bound.** `2 ^ a + 2 ^ b = 3 ^ c + d` gives
    `2 ^ a ≤ max d (2 ^ b) * (11801 ^ 22890 * a ^ 14 + 1)`. -/
theorem sparse_two_term_pow_bound (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ a ≤ max d (2 ^ b) * (11801 ^ 22890 * a ^ 14 + 1) :=
  sparse_two_term_pow_bound_of_measure linearFormMeasure23_kappa14 h

/-- **Sparse two-term digit-gap bound.** `2 ^ a + 2 ^ b = 3 ^ c + d` gives
    `2 ^ (a - b) ≤ max d 1 * (11801 ^ 22890 * a ^ 14 + 1)`; no ordering or size hypotheses. -/
theorem sparse_two_term_gap_bound (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ (a - b) ≤ max d 1 * (11801 ^ 22890 * a ^ 14 + 1) :=
  sparse_two_term_gap_bound_of_measure linearFormMeasure23_kappa14 h

/-- **Closed logarithmic digit-gap bound.**
    `a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 320475`. -/
theorem sparse_two_term_gap_le (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 320475 :=
  sparse_two_term_gap_le_of_measure linearFormMeasure23_kappa14 kappa14_const_le h

/-- **Two-plus-two variant.** `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` gives
    `2 ^ (a - b) ≤ 3 ^ e * (11801 ^ 22890 * a ^ 14 + 1)`. -/
theorem sparse_two_two_term_gap_bound (a b c e : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    2 ^ (a - b) ≤ 3 ^ e * (11801 ^ 22890 * a ^ 14 + 1) := by
  have h1 := sparse_two_term_gap_bound a b c (3 ^ e) h
  rwa [max_eq_left (Nat.one_le_pow _ _ (by norm_num))] at h1

/-! ### Tight constant `15 * 10 ^ 55` (Phase 69A) -/

/-- **Sparse two-term power bound, tight constant.** -/
theorem sparse_two_term_pow_bound_tight (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ a ≤ max d (2 ^ b) * (15 * 10 ^ 55 * a ^ 14 + 1) :=
  sparse_two_term_pow_bound_of_measure linearFormMeasure23_kappa14_tight h

/-- **Sparse two-term digit-gap bound, tight constant.** -/
theorem sparse_two_term_gap_bound_tight (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    2 ^ (a - b) ≤ max d 1 * (15 * 10 ^ 55 * a ^ 14 + 1) :=
  sparse_two_term_gap_bound_of_measure linearFormMeasure23_kappa14_tight h

/-- **Closed logarithmic digit-gap bound, tight constant.**
    `a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 202`. -/
theorem sparse_two_term_gap_le_tight (a b c d : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + d) :
    a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 202 :=
  sparse_two_term_gap_le_of_measure linearFormMeasure23_kappa14_tight kappa14_tight_const_le h

/-- **Two-plus-two variant, tight constant.** -/
theorem sparse_two_two_term_gap_bound_tight (a b c e : ℕ) (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    2 ^ (a - b) ≤ 3 ^ e * (15 * 10 ^ 55 * a ^ 14 + 1) := by
  have h1 := sparse_two_term_gap_bound_tight a b c (3 ^ e) h
  rwa [max_eq_left (Nat.one_le_pow _ _ (by norm_num))] at h1

/-! ## 3. The `(2, 4)` foil: multiplicative independence is needed -/

/-- The trivial `(2, 4)` family: `2 ^ (2 n) + 2 ^ b = 4 ^ n + 2 ^ b`. -/
theorem foil_24_identity (n b : ℕ) : 2 ^ (2 * n) + 2 ^ b = 4 ^ n + 2 ^ b := by
  rw [pow_mul]
  norm_num

/-- For every fixed `d = 2 ^ b` the `(2, 4)` digit gap `2 n - b` is unbounded. -/
theorem foil_24_gap_unbounded_fixed (b G : ℕ) :
    ∃ n, 2 ^ (2 * n) + 2 ^ b = 4 ^ n + 2 ^ b ∧ G ≤ 2 * n - b :=
  ⟨G + b, foil_24_identity _ _, by omega⟩

/-- The `(2, 4)` analogue of the sparse equation has unbounded gap. -/
theorem foil_24_gap_unbounded :
    ∀ G, ∃ a b c, 2 ^ a + 2 ^ b = 4 ^ c + 2 ^ b ∧ G ≤ a - b :=
  fun G => ⟨2 * G, 0, G, foil_24_identity _ _, by omega⟩

private lemma exists_poly_lt_two_pow (C κ : ℕ) : ∃ n, C * (2 * n) ^ κ + 1 < 2 ^ (2 * n) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * κ + C + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ (2 * s - 1), ?_⟩
  have h2n : 2 * 2 ^ (2 * s - 1) = 2 ^ (2 * s) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2n, ← pow_mul]
  have hC : C + 1 ≤ 2 ^ C := Nat.lt_two_pow_self
  have hXpos : 1 ≤ 2 ^ (2 * s * κ) := Nat.one_le_two_pow
  have h1 : C * 2 ^ (2 * s * κ) + 1 ≤ 2 ^ (C + 2 * s * κ) := by
    rw [pow_add]
    calc C * 2 ^ (2 * s * κ) + 1 ≤ (C + 1) * 2 ^ (2 * s * κ) := by
          rw [add_mul]
          omega
      _ ≤ 2 ^ C * 2 ^ (2 * s * κ) := Nat.mul_le_mul_right _ hC
  have hs1 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  have h2 : C + 2 * s * κ < 2 ^ (2 * s) := by
    have hsq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
    have hmul : (s + 1) * (s + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hs1 hs1
    have hss : s * s = 2 * s * κ + s * C + s := by
      rw [hs]
      ring
    rw [hsq]
    nlinarith [Nat.zero_le (s * C)]
  exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)

/-- **`(2, 4)` foil, strong form.** No polynomial digit-gap bound of the `(2, 3)` shape holds for
    `2 ^ a + 2 ^ b = 4 ^ c + d`, for any constant `C` and exponent `κ`. -/
theorem foil_24_no_poly_gap_bound (C κ : ℕ) :
    ¬ ∀ a b c d : ℕ, 2 ^ a + 2 ^ b = 4 ^ c + d → 2 ^ (a - b) ≤ max d 1 * (C * a ^ κ + 1) := by
  intro H
  obtain ⟨n, hn⟩ := exists_poly_lt_two_pow C κ
  have h := H (2 * n) 0 n 1 (by rw [pow_mul]; norm_num)
  rw [Nat.sub_zero, max_self, one_mul] at h
  omega

/-! ## 4. Vanishing-subsum guard -/

/-- A signed `{2, 3}` `S`-unit list with all coefficients positive has no vanishing subsum. -/
theorem no_vanishing_subsum_of_pos_coeffs (L : List SignedSUnitTerm)
    (hpos : ∀ t ∈ L, 0 < t.1) : ¬ HasVanishingSubsum L := by
  rintro ⟨sub, hsub, hlen, _, hsum⟩
  have hp : 0 < evalSUnitSum sub := by
    unfold evalSUnitSum
    apply List.sum_pos
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht0 := hpos t (hsub.subset ht)
      unfold evalSUnitTerm
      exact mul_pos (mul_pos ht0 (by positivity)) (by positivity)
    · intro hnil
      rw [List.map_eq_nil_iff] at hnil
      rw [hnil] at hlen
      simp at hlen
  omega

/-- Both sides of `2 ^ a + 2 ^ b = 3 ^ c + d` (`d ≥ 1`) are sign-locked: neither side's term
    list has a vanishing subsum. -/
theorem sparse_sides_no_vanishing_subsum (a b c d : ℕ) (hd : 1 ≤ d) :
    ¬ HasVanishingSubsum [((1 : ℤ), a, 0), (1, b, 0)] ∧
    ¬ HasVanishingSubsum [((1 : ℤ), 0, c), ((d : ℤ), 0, 0)] := by
  constructor
  · apply no_vanishing_subsum_of_pos_coeffs
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> norm_num
  · apply no_vanishing_subsum_of_pos_coeffs
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · norm_num
    · show (0 : ℤ) < (d : ℤ)
      exact_mod_cast hd

/-- The mixed-sign three-term list `2 ^ a + 2 ^ b - 3 ^ c` (whose value is `d`) has no proper
    vanishing subsum once `a, b ≥ 1`: the only candidate `2 ^ a = 3 ^ c` fails by parity. -/
theorem sparse_three_term_no_vanishing_subsum (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ HasVanishingSubsum [((1 : ℤ), a, 0), (1, b, 0), (-1, 0, c)] := by
  rintro ⟨sub, hsub, hlen, hlt, hsum⟩
  have hA : (2 : ℤ) ^ a ≠ 3 ^ c := by
    intro hE
    have hN : 2 ^ a = 3 ^ c := by exact_mod_cast hE
    have := two_pow_eq_three_pow hN
    omega
  have hB : (2 : ℤ) ^ b ≠ 3 ^ c := by
    intro hE
    have hN : 2 ^ b = 3 ^ c := by exact_mod_cast hE
    have := two_pow_eq_three_pow hN
    omega
  have h2a : (0 : ℤ) < 2 ^ a := by positivity
  have h2b : (0 : ℤ) < 2 ^ b := by positivity
  have h3c : (0 : ℤ) < 3 ^ c := by positivity
  simp only [List.sublist_cons_iff, List.sublist_nil] at hsub
  rcases hsub with ((rfl | ⟨r, rfl, rfl⟩) | ⟨r, rfl, (rfl | ⟨r, rfl, rfl⟩)⟩) |
    ⟨r, rfl, ((rfl | ⟨r, rfl, rfl⟩) | ⟨r, rfl, (rfl | ⟨r, rfl, rfl⟩)⟩)⟩ <;>
    simp [evalSUnitSum, evalSUnitTerm] at hlen hlt hsum <;>
    omega

/-! ## 5. Non-vacuity witnesses (above `2 ^ 27`) -/

/-- `2 ^ 29 + 2 ^ 3 = 3 ^ 18 + 149450431` with `d > 2 ^ 27`: the hypothesis of the three sparse
    theorems is satisfiable at large values, and the conclusions hold there. -/
example : ∃ a b c d : ℕ, 2 ^ 27 < d ∧ 2 ^ a + 2 ^ b = 3 ^ c + d ∧
    2 ^ a ≤ max d (2 ^ b) * (11801 ^ 22890 * a ^ 14 + 1) ∧
    2 ^ (a - b) ≤ max d 1 * (11801 ^ 22890 * a ^ 14 + 1) ∧
    a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 320475 := by
  have h : 2 ^ 29 + 2 ^ 3 = 3 ^ 18 + 149450431 := by norm_num
  exact ⟨29, 3, 18, 149450431, by norm_num, h, sparse_two_term_pow_bound _ _ _ _ h,
    sparse_two_term_gap_bound _ _ _ _ h, sparse_two_term_gap_le _ _ _ _ h⟩

/-- Non-vacuity of the tight-constant theorems at the same large witness (`d > 2 ^ 27`). -/
example : ∃ a b c d : ℕ, 2 ^ 27 < d ∧ 2 ^ a + 2 ^ b = 3 ^ c + d ∧
    2 ^ a ≤ max d (2 ^ b) * (15 * 10 ^ 55 * a ^ 14 + 1) ∧
    2 ^ (a - b) ≤ max d 1 * (15 * 10 ^ 55 * a ^ 14 + 1) ∧
    a - b ≤ Nat.log 2 (max d 1) + 14 * Nat.log 2 a + 202 := by
  have h : 2 ^ 29 + 2 ^ 3 = 3 ^ 18 + 149450431 := by norm_num
  exact ⟨29, 3, 18, 149450431, by norm_num, h, sparse_two_term_pow_bound_tight _ _ _ _ h,
    sparse_two_term_gap_bound_tight _ _ _ _ h, sparse_two_term_gap_le_tight _ _ _ _ h⟩

/-- The tight two-plus-two hypothesis is satisfiable (`2 ^ 5 + 2 ^ 2 = 3 ^ 3 + 3 ^ 2`). -/
example : ∃ a b c e : ℕ, 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e ∧
    2 ^ (a - b) ≤ 3 ^ e * (15 * 10 ^ 55 * a ^ 14 + 1) :=
  ⟨5, 2, 3, 2, by norm_num, sparse_two_two_term_gap_bound_tight 5 2 3 2 (by norm_num)⟩

/-- Same equation with the error below the low digit (`d < 2 ^ b`), values above `2 ^ 27`:
    `2 ^ 29 + 2 ^ 28 = 3 ^ 18 + 417885879` has `2 ^ 27 < d < 2 ^ 28 + 2 ^ 27`. -/
example : ∃ a b c d : ℕ, 2 ^ 27 < d ∧ 2 ^ a + 2 ^ b = 3 ^ c + d ∧
    LinearFormMeasure23 (11801 ^ 22890) 14 :=
  ⟨29, 28, 18, 417885879, by norm_num, by norm_num, linearFormMeasure23_kappa14⟩

/-- The two-plus-two hypothesis is satisfiable (`2 ^ 5 + 2 ^ 2 = 3 ^ 3 + 3 ^ 2`); the lab finds no
    large instance, consistent with finiteness of such solutions. -/
example : ∃ a b c e : ℕ, 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e ∧
    2 ^ (a - b) ≤ 3 ^ e * (11801 ^ 22890 * a ^ 14 + 1) :=
  ⟨5, 2, 3, 2, by norm_num, sparse_two_two_term_gap_bound 5 2 3 2 (by norm_num)⟩

/-- The guard hypotheses `1 ≤ a`, `1 ≤ b` of `sparse_three_term_no_vanishing_subsum` are
    satisfiable at the large witness. -/
example : ¬ HasVanishingSubsum [((1 : ℤ), 29, 0), (1, 3, 0), (-1, 0, 18)] :=
  sparse_three_term_no_vanishing_subsum 29 3 18 (by norm_num) (by norm_num)

end CollatzAnalytic.SparseBase23DigitGap

#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_pow_bound
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_gap_bound
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_gap_le
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_two_term_gap_bound
#print axioms CollatzAnalytic.SparseBase23DigitGap.foil_24_gap_unbounded
#print axioms CollatzAnalytic.SparseBase23DigitGap.foil_24_no_poly_gap_bound
#print axioms CollatzAnalytic.SparseBase23DigitGap.no_vanishing_subsum_of_pos_coeffs
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_three_term_no_vanishing_subsum
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_gap_le_of_measure
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_pow_bound_tight
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_gap_bound_tight
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_term_gap_le_tight
#print axioms CollatzAnalytic.SparseBase23DigitGap.sparse_two_two_term_gap_bound_tight
