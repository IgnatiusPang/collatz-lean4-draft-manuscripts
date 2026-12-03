/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Wave-2 Winner `W2-A`: Compressed Quotient Boundary Floors & Fixed-Span Stencil Dichotomy

Formalises the top Renormalised Quotient invariants and explains the `0.0000%` Wave-2 hit rate
of fixed-span shift stencils (`SHIFT_LATTICE_STENCIL` and `W2_RENORM_QUOTIENT`):

1. **Universal Boundary Congruence Floors (`five_three_cycle_boundary_floor_224` (`W2-A1`),
   `five_three_cycle_boundary_floor_160`):**
   Every integer cycle on `{11010, 110}^N` containing at least one `U = 11010` (`false`) and one
   `V = 110` (`true`) block attains a boundary quotient `q_j = Q_j / D ≥ 224` at a `V → U` edge
   and `q_i ≥ 160` at a `U → V` edge.
2. **Exact Mixed-Radix Run Divisibility (`renorm_run_transition_mixed_radix_dvd`):**
   Along any `V^s U^r` block run, `9^s ∣ q_s + 1` and `32^r ∣ q_s`.
3. **Coprime Orbit Injectivity Floor (`distinct_pos_multiples_max_floor`, `W2-A2`):**
   Any `N` distinct positive integer multiples of `D > 0` must reach at least `N * D`.
4. **Side-B Fixed-Span Stencil `U`-Run Dichotomy (`fixed_span_stencil_U_run_dichotomy`):**
   Proves why every fixed-span linear stencil `∑ c_r q_{j+r}` expands multiplicatively along
   consecutive `U`-runs whenever `27 ∤ c_0 * 32^(L-1)`, explaining `0%` Wave-2 stencil survival.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- Exact compressed integer quotient dynamics on `{11010, 110}^N` (`q_j = Q_j / D ≥ 1`). -/
def IsFiveThreeQuotientOrbit (N : ℕ) (hN : 0 < N) (sel : Fin N → Bool) (q : Fin N → ℕ) : Prop :=
  (∀ j, 1 ≤ q j) ∧
  ∀ j : Fin N,
    let j' : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
    if sel j = false then 32 * q j' = 27 * q j else 8 * q j' = 9 * q j + 1

private lemma mod_add_cancel_right_val {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + (b + N - a)) % N = b := by
  have hsum : a + (b + N - a) = b + N := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cyclic_const_of_no_transition (N : ℕ) (hN : 0 < N) (sel : Fin N → Bool)
    (target : Bool)
    (hclosed : ∀ j : Fin N, sel j = target →
      sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = target)
    (i k : Fin N) (hi : sel i = target) : sel k = target := by
  have hwalk : ∀ d : ℕ, sel ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ = target := by
    intro d
    induction d with
    | zero =>
      have hzero : (⟨(i.val + 0) % N, Nat.mod_lt _ hN⟩ : Fin N) = i := by
        apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [hzero]; exact hi
    | succ d ih =>
      have hnxt := hclosed ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ ih
      have hidx :
          (⟨((i.val + d) % N + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
            ⟨(i.val + (d + 1)) % N, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← hidx]; exact hnxt
  have hk := hwalk (k.val + N - i.val)
  have hmod : (⟨(i.val + (k.val + N - i.val)) % N, Nat.mod_lt _ hN⟩ : Fin N) = k := by
    apply Fin.ext; dsimp only; exact mod_add_cancel_right_val i.isLt k.isLt
  rw [← hmod]; exact hk

/-- Any mixed Boolean selector on `Fin N` admits a `true → false` cyclic edge. -/
theorem exists_true_to_false_cyclic_transition (N : ℕ) (hN : 0 < N) (sel : Fin N → Bool)
    (ht : ∃ i, sel i = true) (hf : ∃ k, sel k = false) :
    ∃ j : Fin N, sel j = true ∧ sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = false := by
  by_contra hno
  push Not at hno
  rcases ht with ⟨i, hi⟩
  rcases hf with ⟨k, hk⟩
  have hclosed : ∀ j : Fin N, sel j = true →
      sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = true := fun j hj => by
    cases hne : sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ with
    | true => rfl
    | false => exact absurd hne (hno j hj)
  have hkt := cyclic_const_of_no_transition N hN sel true hclosed i k hi
  rw [hk] at hkt
  exact Bool.false_ne_true hkt

/-- Any mixed Boolean selector on `Fin N` admits a `false → true` cyclic edge. -/
theorem exists_false_to_true_cyclic_transition (N : ℕ) (hN : 0 < N) (sel : Fin N → Bool)
    (ht : ∃ i, sel i = true) (hf : ∃ k, sel k = false) :
    ∃ j : Fin N, sel j = false ∧ sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = true := by
  by_contra hno
  push Not at hno
  rcases ht with ⟨i, hi⟩
  rcases hf with ⟨k, hk⟩
  have hclosed : ∀ j : Fin N, sel j = false →
      sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = false := fun j hj => by
    cases hne : sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ with
    | false => rfl
    | true => exact absurd hne (hno j hj)
  have hif := cyclic_const_of_no_transition N hN sel false hclosed k i hk
  rw [hi] at hif
  exact Bool.false_ne_true hif.symm

/-- **`W2-A1` Sharp Boundary Floor `q_j ≥ 224` (`V → U` / `1 → 0` Edge):**
Every compressed `{11010, 110}^N` integer quotient cycle with at least one `U` and one `V` block
must attain at least `224` immediately upon exiting a `V` block into a `U` block. -/
theorem five_three_cycle_boundary_floor_224 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q)
    (ht : ∃ i, sel i = true) (hf : ∃ k, sel k = false) :
    ∃ j' : Fin N, 224 ≤ q j' := by
  rcases exists_true_to_false_cyclic_transition N hN sel ht hf with ⟨j, hj_t, hj1_f⟩
  set j1 : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
  set j2 : Fin N := ⟨(j1.val + 1) % N, Nat.mod_lt _ hN⟩
  have hj_rel := horb.2 j
  have hj1_rel := horb.2 j1
  simp only [hj_t, Bool.true_eq_false, ↓reduceIte] at hj_rel
  simp only [hj1_f, ↓reduceIte] at hj1_rel
  have hdvd : 32 ∣ 27 * q j1 := ⟨q j2, hj1_rel.symm⟩
  have hcop : Nat.Coprime 32 27 := by decide
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨m, hm⟩
  have hq1 : 1 ≤ q j1 := horb.1 j1
  have hm1 : 1 ≤ m := by omega
  have heq : 256 * m = 9 * q j + 1 := by
    dsimp [j1] at hm
    omega
  have hm_mod : m = 9 * (m / 9) + m % 9 := by omega
  have hr : m % 9 = 7 := by omega
  have hm7 : 7 ≤ m := by omega
  refine ⟨j1, ?_⟩
  omega

private lemma mod_eight_five_of_eq {q2 k : ℕ} (h : 8 * q2 = 243 * k + 1) : 5 ≤ k := by omega

/-- **Boundary Floor `q_i ≥ 160` (`U → V` / `0 → 1` Edge):**
Every compressed `{11010, 110}^N` integer quotient cycle with both `U` and `V` attains `q_i ≥ 160`. -/
theorem five_three_cycle_boundary_floor_160 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q)
    (ht : ∃ i, sel i = true) (hf : ∃ k, sel k = false) :
    ∃ i : Fin N, 160 ≤ q i := by
  rcases exists_false_to_true_cyclic_transition N hN sel ht hf with ⟨i, hi_f, hi1_t⟩
  set i1 : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  set i2 : Fin N := ⟨(i1.val + 1) % N, Nat.mod_lt _ hN⟩
  have hi_rel := horb.2 i
  have hi1_rel := horb.2 i1
  simp only [hi_f, ↓reduceIte] at hi_rel
  simp only [hi1_t, Bool.true_eq_false, ↓reduceIte] at hi1_rel
  have hdvd : 32 ∣ 27 * q i := ⟨q i1, hi_rel.symm⟩
  have hcop : Nat.Coprime 32 27 := by decide
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨k, hk⟩
  have hq0 : 1 ≤ q i := horb.1 i
  have hqi1 : q i1 = 27 * k := by
    have h32 : 32 * q i1 = 32 * (27 * k) := by
      dsimp [i1] at hi_rel ⊢
      rw [hi_rel, hk]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) h32
  change 8 * q i2 = 9 * q i1 + 1 at hi1_rel
  have heq : 8 * q i2 = 243 * k + 1 := by
    rw [hqi1] at hi1_rel
    linarith
  have hk5 : 5 ≤ k := mod_eight_five_of_eq heq
  refine ⟨i, ?_⟩
  omega

/-- **Universal `V^s U^r` Mixed-Radix Run Divisibility:**
Across a contiguous block run of `s` `V`-blocks followed by `r` `U`-blocks, exact boundary
congruences force `9 ^ s ∣ q s + 1` and `32 ^ r ∣ q s`. -/
theorem renorm_run_transition_mixed_radix_dvd (q : ℕ → ℕ) (s r : ℕ)
    (hV : ∀ t, t < s → 8 * q (t + 1) = 9 * q t + 1)
    (hU : ∀ t, t < r → 32 * q (s + t + 1) = 27 * q (s + t)) :
    8 ^ s * (q s + 1) = 9 ^ s * (q 0 + 1) ∧
    9 ^ s ∣ q s + 1 ∧
    32 ^ r * q (s + r) = 27 ^ r * q s ∧
    32 ^ r ∣ q s := by
  have hV_run : ∀ k, k ≤ s → 8 ^ k * (q k + 1) = 9 ^ k * (q 0 + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < s := by omega
      have hstep := hV k hk_lt
      have ihk := ih (by omega)
      calc 8 ^ (k + 1) * (q (k + 1) + 1)
          = 8 ^ k * (8 * q (k + 1) + 8) := by ring
        _ = 8 ^ k * (9 * (q k + 1)) := by rw [hstep]; ring
        _ = 9 * (8 ^ k * (q k + 1)) := by ring
        _ = 9 * (9 ^ k * (q 0 + 1)) := by rw [ihk]
        _ = 9 ^ (k + 1) * (q 0 + 1) := by ring
  have hVs := hV_run s le_rfl
  have hcop98 : Nat.Coprime (9 ^ s) (8 ^ s) := (by decide : Nat.Coprime 9 8).pow s s
  have h9dvd : 9 ^ s ∣ q s + 1 :=
    hcop98.dvd_of_dvd_mul_left ⟨q 0 + 1, hVs⟩
  have hU_run : ∀ k, k ≤ r → 32 ^ k * q (s + k) = 27 ^ k * q s := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < r := by omega
      have hstep := hU k hk_lt
      have ihk := ih (by omega)
      rw [show s + (k + 1) = s + k + 1 by ring]
      calc 32 ^ (k + 1) * q (s + k + 1)
          = 32 ^ k * (32 * q (s + k + 1)) := by ring
        _ = 32 ^ k * (27 * q (s + k)) := by rw [hstep]
        _ = 27 * (32 ^ k * q (s + k)) := by ring
        _ = 27 * (27 ^ k * q s) := by rw [ihk]
        _ = 27 ^ (k + 1) * q s := by ring
  have hUr := hU_run r le_rfl
  have hcop3227 : Nat.Coprime (32 ^ r) (27 ^ r) := (by decide : Nat.Coprime 32 27).pow r r
  have h32dvd : 32 ^ r ∣ q s :=
    hcop3227.dvd_of_dvd_mul_left ⟨q (s + r), hUr.symm⟩
  exact ⟨hVs, h9dvd, hUr, h32dvd⟩

/-- **`W2-A2` Coprime Orbit Injectivity Pigeonhole Floor:**
Any `N` distinct positive integer multiples of `D > 0` must reach at least `N * D`. -/
theorem distinct_pos_multiples_max_floor (N D : ℕ) (hN : 0 < N) (hD : 0 < D)
    (Q : Fin N → ℕ) (hinj : Function.Injective Q)
    (hpos : ∀ j, 0 < Q j) (hdvd : ∀ j, D ∣ Q j) :
    ∃ j : Fin N, N * D ≤ Q j := by
  by_contra hlt
  push Not at hlt
  let f : Fin N → ℕ := fun j => Q j / D
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin N)) (Finset.Ico 1 N) := by
    intro j _
    rw [Finset.coe_Ico, Set.mem_Ico]
    have hmul : D * f j = Q j := Nat.mul_div_cancel' (hdvd j)
    refine ⟨?_, ?_⟩
    · by_contra hz
      have hf0 : f j = 0 := by omega
      rw [hf0, mul_zero] at hmul
      exact (hpos j).ne' hmul.symm
    · have hqj := hlt j
      have : D * f j < D * N := by rw [hmul]; exact Nat.mul_comm N D ▸ hqj
      exact (Nat.mul_lt_mul_left hD).mp this
  have hinjOn : Set.InjOn f (Finset.univ : Finset (Fin N)) := by
    intro j₁ _ j₂ _ heq
    apply hinj
    rw [← Nat.mul_div_cancel' (hdvd j₁), ← Nat.mul_div_cancel' (hdvd j₂)]
    exact congrArg (D * ·) heq
  have hcard := Finset.card_le_card_of_injOn f hmaps hinjOn
  simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
  omega

/-- **Side-B Fixed-Span Stencil `U`-Run Dichotomy:**
Along any `U`-run of length `L - 1`, every fixed-span linear stencil `∑_{r < L} c_r q_r` reduces
identically to `q_0 * (characteristic polynomial) / 32^(L-1)`, and is non-zero whenever
`0 < |c_0| < 27`, explaining why fixed-span stencils break at convergent `U`-runs. -/
theorem fixed_span_stencil_U_run_dichotomy (L : ℕ) (hL2 : 2 ≤ L)
    (q : ℕ → ℕ) (hU : ∀ t, t + 1 < L → 32 * q (t + 1) = 27 * q t)
    (c : Fin L → ℤ)
    (hc0_pos : 0 < (c ⟨0, by omega⟩).natAbs) (hc0_lt : (c ⟨0, by omega⟩).natAbs < 27) :
    (32 : ℤ) ^ (L - 1) * ∑ r : Fin L, c r * (q r.val : ℤ) =
      (q 0 : ℤ) * ∑ r : Fin L, c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val ∧
    ∑ r : Fin L, c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val ≠ 0 := by
  have hpow_run : ∀ r, r < L → (32 : ℤ) ^ r * (q r : ℤ) = (27 : ℤ) ^ r * (q 0 : ℤ) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : (32 : ℤ) * (q (r + 1) : ℤ) = (27 : ℤ) * (q r : ℤ) := by
        exact_mod_cast hU r hr
      have ihr := ih (by omega)
      calc (32 : ℤ) ^ (r + 1) * (q (r + 1) : ℤ)
          = (32 : ℤ) ^ r * ((32 : ℤ) * (q (r + 1) : ℤ)) := by ring
        _ = (32 : ℤ) ^ r * ((27 : ℤ) * (q r : ℤ)) := by rw [hstep]
        _ = (27 : ℤ) * ((32 : ℤ) ^ r * (q r : ℤ)) := by ring
        _ = (27 : ℤ) * ((27 : ℤ) ^ r * (q 0 : ℤ)) := by rw [ihr]
        _ = (27 : ℤ) ^ (r + 1) * (q 0 : ℤ) := by ring
  have hsum_id : (32 : ℤ) ^ (L - 1) * ∑ r : Fin L, c r * (q r.val : ℤ) =
      (q 0 : ℤ) * ∑ r : Fin L, c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsplit : (32 : ℤ) ^ (L - 1) = (32 : ℤ) ^ (L - 1 - r.val) * (32 : ℤ) ^ r.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (32 : ℤ) ^ (L - 1) * (c r * (q r.val : ℤ))
        = c r * (32 : ℤ) ^ (L - 1 - r.val) * ((32 : ℤ) ^ r.val * (q r.val : ℤ)) := by
          rw [hsplit]; ring
      _ = c r * (32 : ℤ) ^ (L - 1 - r.val) * ((27 : ℤ) ^ r.val * (q 0 : ℤ)) := by
          rw [hpow_run r.val r.isLt]
      _ = (q 0 : ℤ) * (c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val) := by ring
  have hpoly_ne : ∑ r : Fin L, c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val ≠ 0 := by
    intro hzero
    let r0 : Fin L := ⟨0, by omega⟩
    have hsplit_sum := Finset.add_sum_erase Finset.univ
      (fun r : Fin L => c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val)
      (Finset.mem_univ r0)
    have htail_dvd : (27 : ℤ) ∣ ∑ r ∈ Finset.univ.erase r0,
        c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val := by
      refine Finset.dvd_sum fun r hr => ?_
      have hr_ne : r ≠ r0 := Finset.ne_of_mem_erase hr
      have hr_pos : 1 ≤ r.val := by
        by_contra hlt
        have hr0_val : r0.val = 0 := rfl
        exact hr_ne (Fin.ext (by omega))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr_pos
      refine ⟨c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ k, ?_⟩
      rw [hk, pow_add, pow_one]
      ring
    have hhead_dvd : (27 : ℤ) ∣ c r0 * (32 : ℤ) ^ (L - 1) := by
      have hhead_eq : c r0 * (32 : ℤ) ^ (L - 1) =
          -∑ r ∈ Finset.univ.erase r0, c r * (32 : ℤ) ^ (L - 1 - r.val) * (27 : ℤ) ^ r.val := by
        have h0 : c r0 * (32 : ℤ) ^ (L - 1 - r0.val) * (27 : ℤ) ^ r0.val =
            c r0 * (32 : ℤ) ^ (L - 1) := by
          have hr0z : r0.val = 0 := rfl
          rw [hr0z, Nat.sub_zero, pow_zero, mul_one]
        linarith [hzero, hsplit_sum, h0]
      rw [hhead_eq]
      exact dvd_neg.mpr htail_dvd
    have hcop27_32 : IsCoprime (27 : ℤ) ((32 : ℤ) ^ (L - 1)) :=
      (show IsCoprime (27 : ℤ) 32 from ⟨19, -16, by norm_num⟩).pow_right
    have hc0_dvd : (27 : ℤ) ∣ c r0 := hcop27_32.dvd_of_dvd_mul_right hhead_dvd
    have hc0_nat : 27 ∣ (c r0).natAbs := Int.natCast_dvd.mp (by simpa using hc0_dvd)
    have hc0_le := Nat.le_of_dvd hc0_pos hc0_nat
    exact absurd hc0_le (not_le_of_gt hc0_lt)
  exact ⟨hsum_id, hpoly_ne⟩

end InvariantFilterSoundness
