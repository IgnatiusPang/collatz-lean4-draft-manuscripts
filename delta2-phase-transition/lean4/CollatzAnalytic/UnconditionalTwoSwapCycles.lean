import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalCycles
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Small-Period Closure (`S ≤ 44`) & Fully Unconditional Periodic Two-Swap Classification

Bridges the gap between:
- `CollatzAnalytic.TwoSwapCutRotation.no_periodic_two_swap_cycle` (`45 ≤ S`) /
  `no_periodic_two_swap_cycle_unconditional` (`17 ≤ S`), and
- `CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits` (`1 ≤ m ≤ 26`).

Main results:
1. **`circuit_count_le_min_and_22`:** In any `m`-circuit decomposition (`1 ≤ a_i, 1 ≤ b_i`),
   `m ≤ min A (S - A)`, so `S ≤ 44 → m ≤ 22 ≤ 26`.
2. **`extract_circuits_of_periodic_trajectory`:** Packages any non-constant `S`-periodic
   Collatz trajectory (`∃ k < S, w k = true` and `∃ k < S, w k = false`) into `m ≥ 1`
   circuits `(xc, yc, ac, bc : Fin m → ℕ)` with `∑ i, (ac i + bc i) = S`.
3. **`fin_circuits_to_validCircuits` & `no_nontrivial_cycle_m_le_26_unconditional`:**
   Converts `(xc, yc, ac, bc)` into `CollatzLean.ValidCircuits` and proves unconditionally
   (no `2^27` floor assumption, no Rhin assumption) that every `1 ≤ m ≤ 26` circuit cycle
   has `xc i = 1`, `yc i = 2`, `ac i = 1`, `bc i = 1` for all `i : Fin m`.
4. **`no_periodic_two_swap_cycle_rhin`, `no_periodic_two_swap_cycle_unconditional`,
   `periodic_two_swap_cycle_classification`, and
   `no_nontrivial_periodic_two_swap_cycle_unconditional`:** Eliminates the `45 ≤ S` (and
   `17 ≤ S`) restriction completely, classifying all `S`-periodic `IsCircularTwoSwap` Collatz
   trajectories over `ℕ_{≥1}` as uniquely the `S = 4` trivial repeat `[1, 2, 1, 2]`.
-/

namespace CollatzAnalytic.UnconditionalTwoSwapCycles

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation

/-!
## 1. Short Circuit-Count Bound: `S ≤ 44 → m ≤ min(A, S - A) ≤ 22 ≤ 26`
-/

/-- In any `m`-circuit decomposition (`1 ≤ a i`, `1 ≤ b i`), `m ≤ min A (S - A)` and
when `S ≤ 44`, `m ≤ 22` (hence `m ≤ 26`). -/
theorem circuit_count_le_min_and_22 {m : ℕ}
    (a b : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) :
    let A := ∑ i, a i
    let S := ∑ i, (a i + b i)
    m ≤ min A (S - A) ∧ (S ≤ 44 → m ≤ 22 ∧ m ≤ 26) := by
  intro A S
  have hm_le_A : m ≤ A := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_sum (fun i _ => ha i)
  have hm_le_B : m ≤ ∑ i : Fin m, b i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, b i := Finset.sum_le_sum (fun i _ => hb i)
  have hS_split : S = A + ∑ i : Fin m, b i := by
    dsimp [S, A]; exact Finset.sum_add_distrib
  have hm_le_SA : m ≤ S - A := by omega
  refine ⟨le_min hm_le_A hm_le_SA, fun hS44 => ?_⟩
  omega

/-!
## 2. Parsing a Non-Constant `S`-Periodic Trajectory into `m ≥ 1` Circuits
Given an `S`-periodic Collatz trajectory `x` (`S ≥ 2`) whose parity word `w` contains both `true`
and `false` (guaranteed automatically by `IsCircularTwoSwap`), we package its maximal `true`-runs
and `false`-runs into `(m, xc, yc, ac, bc)` with `∑ i, (ac i + bc i) = S`.
-/

/-- Rising-edge predicate on `0 .. S - 1`: `k` starts an odd circuit iff `w ((k + S - 1) % S) = false`
and `w k = true`. -/
def isCircuitStart (S : ℕ) (w : ℕ → Bool) (k : ℕ) : Bool :=
  (!w ((k + S - 1) % S)) && w k

/-- Run length of consecutive `val` bits starting at `t` (capped at `S`). -/
def bitRunLen (S : ℕ) (w : ℕ → Bool) (val : Bool) (t : ℕ) : ℕ :=
  ((Finset.range S).filter (fun d =>
    decide (∀ j ≤ d, w (t + j) = val))).card

/-- Every non-constant `S`-periodic Collatz trajectory (`∃ k < S, w k = true` and `∃ k < S, w k = false`)
admits an `m`-circuit decomposition `(xc, yc, ac, bc)` (`1 ≤ m`) whose step sum equals `S` and whose
circuit minima `xc i` are trajectory values `x (idx i)`. -/
theorem extract_circuits_of_periodic_trajectory
    {S : ℕ} (hS : 2 ≤ S)
    (x : ℕ → ℕ) (w : ℕ → Bool)
    (h_per_x : ∀ k, x (k + S) = x k)
    (h_per_w : ∀ k, w (k + S) = w k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h_has_true  : ∃ k < S, w k = true)
    (h_has_false : ∃ k < S, w k = false) :
    ∃ (m : ℕ) (hm_pos : 1 ≤ m) (xc yc ac bc : Fin m → ℕ),
      (∀ i, ∃ k, xc i = x k) ∧
      (∀ i, 1 ≤ ac i) ∧
      (∀ i, 1 ≤ bc i) ∧
      (∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1)) ∧
      (∀ i, Even (yc i)) ∧
      (∀ i : Fin m, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
      (∑ i : Fin m, (ac i + bc i)) = S := by
  classical
  have hw_mod : ∀ n, w n = w (n % S) := by
    intro n
    have h_mul : ∀ q r, w (r + q * S) = w r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per_w, ih]
    conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
    exact h_mul (n / S) (n % S)
  have hx_mod : ∀ n, x n = x (n % S) := by
    intro n
    have h_mul : ∀ q r, x (r + q * S) = x r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per_x, ih]
    conv_lhs => rw [(Nat.div_add_mod n S).symm, mul_comm, add_comm]
    exact h_mul (n / S) (n % S)

  -- 1. Locate a `false` bit `k_f < S`, then find the first `true` after `k_f` to get a rising edge.
  obtain ⟨k_f, hkf_lt, hkf_false⟩ := h_has_false
  obtain ⟨k_t, hkt_lt, hkt_true⟩ := h_has_true
  have h_ex_after : ∃ d, w (k_f + 1 + d) = true :=
    ⟨k_t + S - (k_f + 1), by
      have : k_f + 1 + (k_t + S - (k_f + 1)) = k_t + S := by omega
      rw [this, h_per_w, hkt_true]⟩
  let d0 := Nat.find h_ex_after
  have hd0_true : w (k_f + 1 + d0) = true := Nat.find_spec h_ex_after
  have hd0_prev_false : w (k_f + d0) = false := by
    rcases Nat.eq_zero_or_pos d0 with h0 | hpos
    · rw [h0, add_zero]; exact hkf_false
    · have h_not := Nat.find_min h_ex_after (by omega : d0 - 1 < d0)
      rw [show k_f + 1 + (d0 - 1) = k_f + d0 by omega] at h_not
      exact Bool.eq_false_iff.mpr h_not

  -- Rotate origin to `k_f + 1 + d0` so index `0` is a circuit start (`w' 0 = true`, `w' (S - 1) = false`).
  let x' : ℕ → ℕ := fun k => x (k_f + 1 + d0 + k)
  let w' : ℕ → Bool := fun k => w (k_f + 1 + d0 + k)
  have hw'0 : w' 0 = true := by simpa [w'] using hd0_true
  have hw'_last : w' (S - 1) = false := by
    dsimp [w']
    rw [hw_mod, show (k_f + 1 + d0 + (S - 1)) = (k_f + d0) + S by omega,
        Nat.add_mod_right, ← hw_mod]
    exact hd0_prev_false
  have h_per_w' : ∀ k, w' (k + S) = w' k := fun k => by
    dsimp [w']; rw [← add_assoc, h_per_w]
  have h_per_x' : ∀ k, x' (k + S) = x' k := fun k => by
    dsimp [x']; rw [← add_assoc, h_per_x]
  have h_step' : ∀ k, IsCollatzStep (w' k) (x' k) (x' (k + 1)) := fun k => by
    dsimp [w', x']; rw [← add_assoc]; exact h_step _

  -- 2. Parse `[0, S)` greedily into `(start_idx, a_len, b_len)` blocks by fuel recursion.
  have h_parse : ∀ (fuel pos : ℕ), pos ≤ S → (pos < S → w' pos = true) → S - pos ≤ fuel →
      ∃ L : List (ℕ × ℕ × ℕ),
        (pos < S → L ≠ []) ∧
        (∀ p ∈ L, p.1 < S ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
          2 ^ p.2.1 * (x' (p.1 + p.2.1) + 1) = 3 ^ p.2.1 * (x' p.1 + 1) ∧
          Even (x' (p.1 + p.2.1)) ∧
          x' (p.1 + p.2.1) = 2 ^ p.2.2 * x' (p.1 + p.2.1 + p.2.2)) ∧
        (List.map (fun p => p.2.1 + p.2.2) L).sum = S - pos ∧
        (∀ i : ℕ, (hi : i < L.length) →
          let cur := L[i]
          cur.1 + cur.2.1 + cur.2.2 = if hnext : i + 1 < L.length then L[i + 1].1 else S) ∧
        (∀ h_ne : L ≠ [], (L.head h_ne).1 = pos) := by
    intro fuel
    induction fuel with
    | zero =>
      intro pos hpos_le _ h_rem
      have h_eq : pos = S := by omega
      subst h_eq
      exact ⟨[], by omega, by simp, by simp, by simp, fun h => (h rfl).elim⟩
    | succ fuel ih =>
      intro pos hpos_le hw_pos h_rem
      rcases eq_or_lt_of_le hpos_le with rfl | hpos_lt
      · exact ⟨[], by omega, by simp, by simp, by simp, fun h => (h rfl).elim⟩
      · have hw_t : w' pos = true := hw_pos hpos_lt
        have h_ex_f : ∃ a, pos + a < S ∧ w' (pos + a) = false :=
          ⟨S - 1 - pos, by omega, by rw [show pos + (S - 1 - pos) = S - 1 by omega]; exact hw'_last⟩
        let a := Nat.find h_ex_f
        obtain ⟨hpa_lt, hw_pa_false⟩ := Nat.find_spec h_ex_f
        have ha_pos : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with ha0 | hp
          · change w' (pos + a) = false at hw_pa_false
            rw [ha0, add_zero] at hw_pa_false
            simp [hw_t] at hw_pa_false
          · exact hp
        have hw_odd_run : ∀ j < a, w' (pos + j) = true := by
          intro j hj
          have h_not := Nat.find_min h_ex_f hj
          cases h : w' (pos + j)
          · exact (h_not ⟨by omega, h⟩).elim
          · rfl
        have h_ex_t : ∃ b, 1 ≤ b ∧ pos + a + b ≤ S ∧ (pos + a + b < S → w' (pos + a + b) = true) := by
          by_cases h_any : ∃ b, 1 ≤ b ∧ pos + a + b < S ∧ w' (pos + a + b) = true
          · let b := Nat.find h_any
            obtain ⟨hb1, h_lt, h_tr⟩ := Nat.find_spec h_any
            exact ⟨b, hb1, le_of_lt h_lt, fun _ => h_tr⟩
          · exact ⟨S - (pos + a), by omega, by omega, by omega⟩
        let b := Nat.find h_ex_t
        obtain ⟨hb_pos, hpab_le, hw_next_true⟩ := Nat.find_spec h_ex_t
        have hw_even_run : ∀ j < b, w' (pos + a + j) = false := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · simpa using hw_pa_false
          · have h_not := Nat.find_min h_ex_t hj
            have h_lt_S : pos + a + j < S := by omega
            cases h : w' (pos + a + j)
            · rfl
            · exact (h_not ⟨hj_pos, le_of_lt h_lt_S, fun _ => h⟩).elim

        have h_odd_eq : 2 ^ a * (x' (pos + a) + 1) = 3 ^ a * (x' pos + 1) := by
          have h_ind : ∀ j ≤ a, 2 ^ j * (x' (pos + j) + 1) = 3 ^ j * (x' pos + 1) := by
            intro j hj; induction j with
            | zero => simp
            | succ j ihj =>
              have hj_lt : j < a := Nat.lt_of_succ_le hj
              have hst := h_step' (pos + j)
              simp only [IsCollatzStep, hw_odd_run j hj_lt, ↓reduceIte] at hst
              have ih_step := ihj (le_of_lt hj_lt)
              calc 2 ^ (j + 1) * (x' (pos + (j + 1)) + 1)
                  = 2 ^ j * (2 * x' (pos + j + 1) + 2) := by rw [pow_succ, ← add_assoc]; ring
                _ = 2 ^ j * (3 * x' (pos + j) + 3) := by rw [hst.2]
                _ = 3 * (2 ^ j * (x' (pos + j) + 1)) := by ring
                _ = 3 ^ (j + 1) * (x' pos + 1) := by rw [ih_step, pow_succ]; ring
          exact h_ind a le_rfl
        have hy_even : Even (x' (pos + a)) := by
          have hst := h_step' (pos + a)
          rw [hw_pa_false] at hst
          simp [IsCollatzStep] at hst
          exact hst.1
        have h_fall_eq : x' (pos + a) = 2 ^ b * x' (pos + a + b) := by
          have h_ind : ∀ j ≤ b, x' (pos + a) = 2 ^ j * x' (pos + a + j) := by
            intro j hj; induction j with
            | zero => simp
            | succ j ihj =>
              have hj_lt : j < b := Nat.lt_of_succ_le hj
              have hst := h_step' (pos + a + j)
              simp [IsCollatzStep, hw_even_run j hj_lt] at hst
              rw [ihj (le_of_lt hj_lt), pow_succ, ← add_assoc, ← hst.2]
              ring
          exact h_ind b le_rfl

        obtain ⟨L_tail, h_tail_ne, h_tail_props, h_tail_sum, h_tail_adj, h_tail_head⟩ :=
          ih (pos + a + b) hpab_le hw_next_true (by omega)
        refine ⟨(pos, a, b) :: L_tail, fun _ => List.cons_ne_nil _ _, ?_, ?_, ?_, fun _ => rfl⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_tail
          · exact ⟨hpos_lt, ha_pos, hb_pos, h_odd_eq, hy_even, h_fall_eq⟩
          · exact h_tail_props p hp_tail
        · simp only [List.map_cons, List.sum_cons, h_tail_sum]; omega
        · intro i hi
          cases i with
          | zero =>
            simp only [List.length_cons, List.getElem_cons_zero] at hi ⊢
            split_ifs with hnext
            · have h_lne : L_tail ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
              have hh := h_tail_head h_lne
              have h0_eq : L_tail[0]'(by omega) = L_tail.head h_lne := List.getElem_zero _
              simp [h0_eq, hh]
            · have h_len0 : L_tail.length = 0 := by omega
              have h_nil : L_tail = [] := List.eq_nil_of_length_eq_zero h_len0
              have : pos + a + b = S := by
                by_contra h_lt_S
                exact h_tail_ne (by omega) h_nil
              exact this
          | succ i' =>
            simp only [List.length_cons, List.getElem_cons_succ, Nat.add_lt_add_iff_right] at hi ⊢
            exact h_tail_adj i' (by omega)

  -- 3. Instantiate `h_parse` at `pos = 0`, `fuel = S`, and package as `Fin L.length` arrays.
  obtain ⟨L, hL_ne_imp, hL_props, hL_sum, hL_adj, hL_head⟩ :=
    h_parse S 0 (by omega) (fun _ => hw'0) (by omega)
  have hL_ne : L ≠ [] := hL_ne_imp (by omega)
  set m := L.length
  have hm_pos : 1 ≤ m := List.length_pos_iff_ne_nil.mpr hL_ne
  let xc : Fin m → ℕ := fun i => x' (L[i.val]'i.isLt).1
  let ac : Fin m → ℕ := fun i => (L[i.val]'i.isLt).2.1
  let bc : Fin m → ℕ := fun i => (L[i.val]'i.isLt).2.2
  let yc : Fin m → ℕ := fun i => x' ((L[i.val]'i.isLt).1 + (L[i.val]'i.isLt).2.1)

  refine ⟨m, hm_pos, xc, yc, ac, bc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨k_f + 1 + d0 + (L[i.val]'i.isLt).1, rfl⟩
  · intro i; exact (hL_props _ (List.getElem_mem i.isLt)).2.1
  · intro i; exact (hL_props _ (List.getElem_mem i.isLt)).2.2.1
  · intro i; exact (hL_props _ (List.getElem_mem i.isLt)).2.2.2.1
  · intro i; exact (hL_props _ (List.getElem_mem i.isLt)).2.2.2.2.1
  · intro i
    have h_fall_i := (hL_props _ (List.getElem_mem i.isLt)).2.2.2.2.2
    have h_adj_i := hL_adj i.val i.isLt
    dsimp [yc, bc, xc]
    by_cases h_next : i.val + 1 < m
    · have h_next' : i.val + 1 < L.length := h_next
      simp only [h_next', ↓reduceDIte] at h_adj_i
      have h_mod_eq : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt h_next
      simp only [h_mod_eq]
      rw [← h_adj_i]; exact h_fall_i
    · have h_next' : ¬ (i.val + 1 < L.length) := h_next
      simp only [h_next', ↓reduceDIte] at h_adj_i
      have hi_top : i.val + 1 = m := by have := i.isLt; omega
      simp only [hi_top, Nat.mod_self]
      have h0_pos : (L[0]'hm_pos).1 = 0 := by
        rw [List.getElem_zero, hL_head hL_ne]
      rw [h0_pos]
      rw [h_adj_i] at h_fall_i
      rw [h_fall_i, show x' S = x' 0 by simpa using h_per_x' 0]
  · have h_fin_list : (∑ i : Fin m, (ac i + bc i)) = (List.map (fun p => p.2.1 + p.2.2) L).sum := by
      dsimp [ac, bc]
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [m])
      intro j hj1 hj2; simp
    rw [h_fin_list, hL_sum, Nat.sub_zero]

/-!
## 3. `Fin m` Circuit Bridge to `CollatzLean.ValidCircuits` & Unconditional `m ≤ 26` Classification
-/

/-- Odd cofactor factoring for a single rising Steiner circuit equation
`2 ^ a * (y + 1) = 3 ^ a * (x + 1)` when `Even y`. -/
theorem exists_odd_cofactor_of_circuit (x y a : ℕ)
    (h_odd : 2 ^ a * (y + 1) = 3 ^ a * (x + 1)) (hy_ev : Even y) :
    ∃ q, Odd q ∧ x + 1 = q * 2 ^ a ∧ y + 1 = q * 3 ^ a := by
  have h_cop : Nat.Coprime (2 ^ a) (3 ^ a) :=
    (by decide : Nat.Coprime 2 3).pow a a
  have h_dvd_y1 : 3 ^ a ∣ y + 1 := by
    have h_dvd_prod : 3 ^ a ∣ 2 ^ a * (y + 1) := ⟨x + 1, by rw [h_odd]⟩
    exact h_cop.symm.dvd_of_dvd_mul_left h_dvd_prod
  rcases h_dvd_y1 with ⟨q, hq_y⟩
  have hq_odd : Odd q := by
    rcases hy_ev with ⟨k, hk⟩
    have h_y1_odd : (y + 1) % 2 = 1 := by omega
    have h_3_odd : ∀ t, (3 ^ t) % 2 = 1 := by
      intro t; induction t with
      | zero => simp
      | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
    have h_mul_mod := congrArg (· % 2) hq_y
    rw [Nat.mul_mod, h_3_odd a, Nat.one_mul, Nat.mod_mod, h_y1_odd] at h_mul_mod
    exact Nat.odd_iff.mpr h_mul_mod.symm
  have h3_pos : 0 < 3 ^ a := Nat.pow_pos (by omega)
  have h_eq_mul : 3 ^ a * (2 ^ a * q) = 3 ^ a * (x + 1) := by
    calc 3 ^ a * (2 ^ a * q) = 2 ^ a * (3 ^ a * q) := by ring
      _ = 2 ^ a * (y + 1) := by rw [← hq_y]
      _ = 3 ^ a * (x + 1) := h_odd
  have hx1 : x + 1 = q * 2 ^ a := by
    have h_rev := (Nat.eq_of_mul_eq_mul_left h3_pos h_eq_mul).symm
    rw [h_rev, mul_comm]
  exact ⟨q, hq_odd, hx1, by rw [hq_y, mul_comm]⟩

/-- From `x + 1 = q * 2 ^ a` with `Odd q`, `a` consecutive shortcut steps are odd and reach `q * 3 ^ a - 1`. -/
lemma allOddSteps_and_iterShortcut_of_cofactor :
    ∀ (a : ℕ) {q : ℕ}, Odd q →
      CollatzLean.AllOddSteps a (q * 2 ^ a - 1) ∧
      CollatzLean.iterShortcut a (q * 2 ^ a - 1) = q * 3 ^ a - 1
  | 0, q, hq => by
    simp [CollatzLean.AllOddSteps, CollatzLean.iterShortcut]
  | a + 1, q, hq => by
    have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at hq)
    have h2_pos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    have hx_mod : (q * 2 ^ (a + 1) - 1) % 2 = 1 := by
      have h_mul : q * 2 ^ (a + 1) = 2 * (q * 2 ^ a) := by rw [pow_succ]; ring
      have h_ge2 : 2 ≤ 2 * (q * 2 ^ a) := by nlinarith
      omega
    have hstep : CollatzLean.shortcutStep (q * 2 ^ (a + 1) - 1) = (3 * q) * 2 ^ a - 1 := by
      unfold CollatzLean.shortcutStep
      have h_mul : q * 2 ^ (a + 1) = 2 * (q * 2 ^ a) := by rw [pow_succ]; ring
      have h_ge1 : 1 ≤ q * 2 ^ a := by nlinarith
      have h_mul3 : 3 * q * 2 ^ a = 3 * (q * 2 ^ a) := by ring
      rw [h_mul, h_mul3]
      have hx_ne : (2 * (q * 2 ^ a) - 1) % 2 ≠ 0 := by omega
      simp only [hx_ne, ↓reduceIte]
      omega
    have h3q_odd : Odd (3 * q) := (by decide : Odd 3).mul hq
    have ih := allOddSteps_and_iterShortcut_of_cofactor a h3q_odd
    rw [← hstep] at ih
    refine ⟨⟨hx_mod, ih.1⟩, ?_⟩
    change CollatzLean.iterShortcut a (CollatzLean.shortcutStep (q * 2 ^ (a + 1) - 1)) =
      q * 3 ^ (a + 1) - 1
    rw [ih.2, pow_succ]
    ring_nf

/-- Falling chain of `b` consecutive even shortcut steps starting at `2 ^ b * z`. -/
lemma allEvenSteps_and_iterShortcut_of_mul_two_pow :
    ∀ (b z : ℕ),
      CollatzLean.AllEvenSteps b (2 ^ b * z) ∧
      CollatzLean.iterShortcut b (2 ^ b * z) = z
  | 0, z => by simp [CollatzLean.AllEvenSteps, CollatzLean.iterShortcut]
  | b + 1, z => by
    have hev : (2 ^ (b + 1) * z) % 2 = 0 := by
      rw [pow_succ]; ring_nf; omega
    have hstep : CollatzLean.shortcutStep (2 ^ (b + 1) * z) = 2 ^ b * z := by
      unfold CollatzLean.shortcutStep
      have : 2 ^ (b + 1) * z = 2 * (2 ^ b * z) := by rw [pow_succ]; ring
      rw [this]
      simp
    have ih := allEvenSteps_and_iterShortcut_of_mul_two_pow b z
    refine ⟨⟨hev, ?_⟩, ?_⟩
    · simpa [hstep] using ih.1
    · change CollatzLean.iterShortcut b (CollatzLean.shortcutStep (2 ^ (b + 1) * z)) = z
      rw [hstep, ih.2]

/-- Converts any closed `Fin m` circuit system (`1 ≤ m`) into a `CollatzLean.ValidCircuits`
list `cs` of length `m` closing on `xc ⟨0, hm_pos⟩`. -/
theorem fin_circuits_to_validCircuits {m : ℕ} (hm_pos : 1 ≤ m)
    (xc yc ac bc : Fin m → ℕ)
    (_hx_pos : ∀ i, 1 ≤ xc i)
    (hac : ∀ i, 1 ≤ ac i)
    (hbc : ∀ i, 1 ≤ bc i)
    (h_odd : ∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1))
    (hy_ev : ∀ i, Even (yc i))
    (h_fall : ∀ i : Fin m, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) :
    ∃ cs : List (ℕ × ℕ),
      cs.length = m ∧
      CollatzLean.ValidCircuits cs (xc ⟨0, hm_pos⟩) ∧
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) (xc ⟨0, hm_pos⟩) =
        xc ⟨0, hm_pos⟩ := by
  have h_single : ∀ i : Fin m,
      1 ≤ ac i ∧ 1 ≤ bc i ∧
      CollatzLean.AllOddSteps (ac i) (xc i) ∧
      CollatzLean.AllEvenSteps (bc i) (CollatzLean.iterShortcut (ac i) (xc i)) ∧
      CollatzLean.iterShortcut (ac i + bc i) (xc i) =
        xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro i
    obtain ⟨q, hq_odd, hqx, hqy⟩ := exists_odd_cofactor_of_circuit (xc i) (yc i) (ac i) (h_odd i) (hy_ev i)
    have hxc_eq : xc i = q * 2 ^ (ac i) - 1 := by omega
    have hyc_eq : yc i = q * 3 ^ (ac i) - 1 := by
      have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at hq_odd)
      have h3_pos : 1 ≤ 3 ^ (ac i) := Nat.one_le_pow _ _ (by omega)
      omega
    obtain ⟨h_odd_steps, h_it_odd⟩ := allOddSteps_and_iterShortcut_of_cofactor (ac i) hq_odd
    rw [← hxc_eq] at h_odd_steps
    rw [← hxc_eq, ← hyc_eq] at h_it_odd
    obtain ⟨h_even_steps, h_it_even⟩ :=
      allEvenSteps_and_iterShortcut_of_mul_two_pow (bc i) (xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩)
    rw [← h_fall i, ← h_it_odd] at h_even_steps h_it_even
    refine ⟨hac i, hbc i, h_odd_steps, h_even_steps, ?_⟩
    rw [CollatzLean.iterShortcut_add, h_it_even]
  have h_build : ∀ d s : ℕ, ∃ cs : List (ℕ × ℕ),
      cs.length = d ∧
      CollatzLean.ValidCircuits cs (xc ⟨s % m, Nat.mod_lt _ hm_pos⟩) ∧
      CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) (xc ⟨s % m, Nat.mod_lt _ hm_pos⟩) =
        xc ⟨(s + d) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro d
    induction d with
    | zero =>
      intro s
      exact ⟨[], rfl, trivial, by simp [CollatzLean.totalStepsCircuits, CollatzLean.iterShortcut]⟩
    | succ d ih =>
      intro s
      let idx : Fin m := ⟨s % m, Nat.mod_lt _ hm_pos⟩
      have h_next_mod : ((s % m) + 1) % m = (s + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      obtain ⟨ha_i, hb_i, hodd_i, hev_i, hstep_i⟩ := h_single idx
      obtain ⟨cs_tail, hlen_tail, hv_tail, hcyc_tail⟩ := ih (s + 1)
      refine ⟨(ac idx, bc idx) :: cs_tail, by simp [hlen_tail], ?_, ?_⟩
      · refine ⟨ha_i, hb_i, hodd_i, hev_i, ?_⟩
        have h_idx_next : (⟨(idx.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
            ⟨(s + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
          ext; exact h_next_mod
        rw [hstep_i, h_idx_next]
        exact hv_tail
      · rw [CollatzLean.totalStepsCircuits, CollatzLean.iterShortcut_add]
        have h_idx_next : (⟨(idx.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
            ⟨(s + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
          ext; exact h_next_mod
        change CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs_tail)
            (CollatzLean.iterShortcut (ac idx + bc idx) (xc idx)) = _
        rw [hstep_i, h_idx_next, hcyc_tail, show s + 1 + d = s + (d + 1) by omega]
  obtain ⟨cs, hlen, hv, hcyc⟩ := h_build m 0
  simp only [Nat.zero_mod, zero_add, Nat.mod_self] at hv hcyc
  exact ⟨cs, hlen, hv, hcyc⟩

/-- **Unconditional `1 ≤ m ≤ 26` Classification on `Fin m`:**
Discharges both `EffectiveLaurent23` and the `2^27` sieve via
`CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits`: every `1 ≤ m ≤ 26` circuit
cycle over `ℕ_{≥1}` satisfies `xc i = 1`, `yc i = 2`, `ac i = 1`, `bc i = 1` for every `i`. -/
theorem no_nontrivial_cycle_m_le_26_unconditional {m : ℕ}
    (hm_pos : 1 ≤ m) (hm26 : m ≤ 26)
    (xc yc ac bc : Fin m → ℕ)
    (hx_pos : ∀ i, 1 ≤ xc i)
    (hac : ∀ i, 1 ≤ ac i)
    (hbc : ∀ i, 1 ≤ bc i)
    (h_odd : ∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1))
    (hy_ev : ∀ i, Even (yc i))
    (h_fall : ∀ i : Fin m, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) :
    ∀ i : Fin m, xc i = 1 ∧ yc i = 2 ∧ ac i = 1 ∧ bc i = 1 := by
  have hxc_odd : ∀ i : Fin m, Odd (xc i) := by
    intro i
    obtain ⟨q, _, hqx, _⟩ := exists_odd_cofactor_of_circuit (xc i) (yc i) (ac i) (h_odd i) (hy_ev i)
    have ha1 := hac i
    have h_even_succ : Even (xc i + 1) := by
      rw [hqx, show ac i = (ac i - 1) + 1 by omega, pow_succ]
      exact ⟨q * 2 ^ (ac i - 1), by ring⟩
    rcases h_even_succ with ⟨u, hu⟩
    have hx1 := hx_pos i
    exact ⟨u - 1, by omega⟩
  have hxc_one : ∀ i : Fin m, xc i = 1 := by
    intro i
    let rot : Fin m → Fin m := fun j => ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩
    let xc' := fun j => xc (rot j)
    let yc' := fun j => yc (rot j)
    let ac' := fun j => ac (rot j)
    let bc' := fun j => bc (rot j)
    have h_fall' : ∀ j : Fin m,
        yc' j = 2 ^ (bc' j) * xc' ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      intro j
      dsimp [yc', bc', xc', rot]
      have h_mod_eq : (i.val + (j.val + 1) % m) % m = ((rot j).val + 1) % m := by
        dsimp [rot]
        rw [Nat.add_mod i.val ((j.val + 1) % m) m, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((i.val + j.val) % m) 1 m, Nat.mod_mod, ← Nat.add_mod,
            add_assoc]
      have h_fin_eq : (⟨(i.val + (j.val + 1) % m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
          ⟨((rot j).val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; exact h_mod_eq
      rw [h_fin_eq]
      exact h_fall (rot j)
    obtain ⟨cs, hlen, hv, hcyc⟩ := fin_circuits_to_validCircuits hm_pos xc' yc' ac' bc'
      (fun j => hx_pos (rot j)) (fun j => hac (rot j)) (fun j => hbc (rot j))
      (fun j => h_odd (rot j)) (fun j => hy_ev (rot j)) h_fall'
    have hne : cs ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    have h_xc0 : xc' ⟨0, hm_pos⟩ = xc i := by
      dsimp [xc', rot]
      simp [Nat.mod_eq_of_lt i.isLt]
    have h_triv := CollatzAnalytic.no_nontrivial_cycles_le_twenty_six_circuits cs (xc' ⟨0, hm_pos⟩)
      hne (by omega) (hx_pos (rot ⟨0, hm_pos⟩)) hv hcyc
    rw [h_xc0] at h_triv
    rcases h_triv with h1 | h2 | h4
    · exact h1
    · exfalso; obtain ⟨u, hu⟩ := hxc_odd i; omega
    · exfalso; obtain ⟨u, hu⟩ := hxc_odd i; omega
  intro i
  have hxi : xc i = 1 := hxc_one i
  have hxnext : xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = 1 := hxc_one _
  have h_odd_i : 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * 2 := by
    simpa [hxi] using h_odd i
  have h_fall_i : yc i = 2 ^ (bc i) := by
    simpa [hxnext] using h_fall i
  have ha1 : ac i = 1 := by
    have ha_pos := hac i
    by_contra h_ne
    have ha2 : 2 ≤ ac i := by omega
    have h_dvd4 : 4 ∣ 2 ^ (ac i) := by
      have : 2 ^ 2 ∣ 2 ^ (ac i) := Nat.pow_dvd_pow 2 ha2
      simpa using this
    have h_dvd_rhs : 4 ∣ 3 ^ (ac i) * 2 :=
      dvd_trans h_dvd4 ⟨yc i + 1, by rw [h_odd_i]⟩
    have h_3_odd : 3 ^ (ac i) % 2 = 1 := by
      induction (ac i) with
      | zero => simp
      | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
    rcases h_dvd_rhs with ⟨q, hq⟩
    omega
  have hyi : yc i = 2 := by
    rw [ha1, pow_one, pow_one] at h_odd_i
    omega
  have hb1 : bc i = 1 := by
    rw [hyi] at h_fall_i
    have hb_pos := hbc i
    by_contra h_ne
    have hb2 : 2 ≤ bc i := by omega
    have h4 : 2 ^ 2 ≤ 2 ^ (bc i) := Nat.pow_le_pow_right (by omega) hb2
    omega
  exact ⟨hxi, hyi, ha1, hb1⟩

/-- Floor corollary: any `1 ≤ m ≤ 26` circuit cycle with `∀ i, 2 ^ 27 < xc i` yields `False`. -/
theorem no_nontrivial_cycle_m_le_26_of_floor {m : ℕ}
    (hm_pos : 1 ≤ m) (hm26 : m ≤ 26)
    (xc yc ac bc : Fin m → ℕ)
    (h_floor : ∀ i, 2 ^ 27 < xc i)
    (hac : ∀ i, 1 ≤ ac i) (hbc : ∀ i, 1 ≤ bc i)
    (h_odd : ∀ i, 2 ^ (ac i) * (yc i + 1) = 3 ^ (ac i) * (xc i + 1))
    (hy_ev : ∀ i, Even (yc i))
    (h_fall : ∀ i : Fin m, yc i = 2 ^ (bc i) * xc ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩) :
    False := by
  have hx_pos : ∀ i, 1 ≤ xc i := fun i => by have := h_floor i; omega
  have h_all := no_nontrivial_cycle_m_le_26_unconditional hm_pos hm26 xc yc ac bc
    hx_pos hac hbc h_odd hy_ev h_fall
  have h1 := (h_all ⟨0, hm_pos⟩).1
  have hfl := h_floor ⟨0, hm_pos⟩
  omega

/-!
## 4. Unconditional Periodic Two-Swap Non-Existence & Full `S = 4` Classification
-/

/-- Helper: every `IsCircularTwoSwap S p1 p2 w w'` parity word contains both `true` and `false` on `0 .. S - 1`. -/
lemma isCircularTwoSwap_has_true_and_false {S p1 p2 : ℕ} {w w' : ℕ → Bool}
    (h2sw : IsCircularTwoSwap S p1 p2 w w') :
    (∃ k < S, w k = true) ∧ (∃ k < S, w k = false) := by
  have hS4 : 4 ≤ S := h2sw.hS
  have hp1 := h2sw.hp1
  have hw_p1_mod : w (p1 + 1) = w ((p1 + 1) % S) := by
    rcases lt_or_ge (p1 + 1) S with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : p1 + 1 = 0 + S := by omega
      rw [heq, h2sw.h_per_w 0, Nat.add_mod_right, Nat.zero_mod]
  rcases h2sw.h_swap1 with ⟨ht, hf, _, _⟩ | ⟨hf, ht, _, _⟩
  · exact ⟨⟨p1, hp1, ht⟩, ⟨(p1 + 1) % S, Nat.mod_lt _ (by omega), hw_p1_mod ▸ hf⟩⟩
  · exact ⟨⟨(p1 + 1) % S, Nat.mod_lt _ (by omega), hw_p1_mod ▸ ht⟩, ⟨p1, hp1, hf⟩⟩

/-- **Parameterized Master Theorem (`no_periodic_two_swap_cycle_rhin`):**
For ANY period `S : ℕ` (no `45 ≤ S` restriction), no Collatz trajectory obeying the `2^27` sieve
floor (`∀ k, Odd (x k) → 2^27 < x k`) and Rhin's bound for `S' ≥ 1200` can admit a 2-swap cyclic shift. -/
theorem no_periodic_two_swap_cycle_rhin
    (S p1 p2 r : ℕ)
    (x : ℕ → ℕ)
    (hx_odd_floor : ∀ k, Odd (x k) → 2 ^ 27 < x k)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r)))
    {C mu : ℝ} (hC : (1 : ℝ) / 10 ^ 15 ≤ C) (_hmu_nn : 0 ≤ mu) (hmu_le : mu ≤ 14)
    (h_rhin : ∀ S' A' : ℕ, 1200 ≤ S' → 3 ^ A' < 2 ^ S' →
      C * (S' : ℝ) ^ (-mu) ≤ (S' : ℝ) * Real.log 2 - (A' : ℝ) * Real.log 3) :
    False := by
  rcases le_or_gt S 44 with hS_le_44 | hS_ge_45
  · have hS4 : 4 ≤ S := h2sw.hS
    obtain ⟨h_has_t, h_has_f⟩ := isCircularTwoSwap_has_true_and_false h2sw
    obtain ⟨m, hm_pos, xc, yc, ac, bc, hxc_mem, hac, hbc, h_odd, hy_ev, h_fall, hS_eq⟩ :=
      extract_circuits_of_periodic_trajectory (by omega : 2 ≤ S) x w h_per h2sw.h_per_w
        h_step h_has_t h_has_f
    obtain ⟨_, h_m_bounds⟩ := circuit_count_le_min_and_22 ac bc hac hbc
    obtain ⟨_, hm26⟩ := h_m_bounds (hS_eq ▸ hS_le_44)
    have hxc_floor : ∀ i : Fin m, 2 ^ 27 < xc i := by
      intro i
      obtain ⟨k, hxk⟩ := hxc_mem i
      have h_odd_xc : Odd (xc i) := by
        obtain ⟨q, _, hqx, _⟩ := exists_odd_cofactor_of_circuit (xc i) (yc i) (ac i) (h_odd i) (hy_ev i)
        have ha1 := hac i
        have h_even_succ : Even (xc i + 1) := by
          rw [hqx, show ac i = (ac i - 1) + 1 by omega, pow_succ]
          exact ⟨q * 2 ^ (ac i - 1), by ring⟩
        rcases h_even_succ with ⟨u, hu⟩
        have hx1 : 1 ≤ xc i := hxk ▸ hx_pos k
        exact ⟨u - 1, by omega⟩
      exact hxk ▸ hx_odd_floor k (hxk ▸ h_odd_xc)
    exact no_nontrivial_cycle_m_le_26_of_floor hm_pos hm26 xc yc ac bc
      hxc_floor hac hbc h_odd hy_ev h_fall
  · exact no_periodic_two_swap_cycle S p1 p2 r (by omega) x hx_pos h_per w h_step h2sw
      hC hmu_le h_rhin

/-- **100% Unconditional Floor-Hypothesis Two-Swap Theorem (`no_periodic_two_swap_cycle_unconditional`):**
Removes both `45 ≤ S` (and `17 ≤ S`) AND all `{C, mu, h_rhin}` hypotheses!
No `S`-periodic Collatz trajectory obeying `∀ k, Odd (x k) → 2^27 < x k` can admit a circular 2-swap shift. -/
theorem no_periodic_two_swap_cycle_unconditional
    (S p1 p2 r : ℕ)
    (x : ℕ → ℕ)
    (hx_odd_floor : ∀ k, Odd (x k) → 2 ^ 27 < x k)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r))) :
    False := by
  rcases le_or_gt S 44 with hS_le_44 | hS_ge_45
  · have hS4 : 4 ≤ S := h2sw.hS
    obtain ⟨h_has_t, h_has_f⟩ := isCircularTwoSwap_has_true_and_false h2sw
    obtain ⟨m, hm_pos, xc, yc, ac, bc, hxc_mem, hac, hbc, h_odd, hy_ev, h_fall, hS_eq⟩ :=
      extract_circuits_of_periodic_trajectory (by omega : 2 ≤ S) x w h_per h2sw.h_per_w
        h_step h_has_t h_has_f
    obtain ⟨_, h_m_bounds⟩ := circuit_count_le_min_and_22 ac bc hac hbc
    obtain ⟨_, hm26⟩ := h_m_bounds (hS_eq ▸ hS_le_44)
    have hxc_floor : ∀ i : Fin m, 2 ^ 27 < xc i := by
      intro i
      obtain ⟨k, hxk⟩ := hxc_mem i
      have h_odd_xc : Odd (xc i) := by
        obtain ⟨q, _, hqx, _⟩ := exists_odd_cofactor_of_circuit (xc i) (yc i) (ac i) (h_odd i) (hy_ev i)
        have ha1 := hac i
        have h_even_succ : Even (xc i + 1) := by
          rw [hqx, show ac i = (ac i - 1) + 1 by omega, pow_succ]
          exact ⟨q * 2 ^ (ac i - 1), by ring⟩
        rcases h_even_succ with ⟨u, hu⟩
        have hx1 : 1 ≤ xc i := hxk ▸ hx_pos k
        exact ⟨u - 1, by omega⟩
      exact hxk ▸ hx_odd_floor k (hxk ▸ h_odd_xc)
    exact no_nontrivial_cycle_m_le_26_of_floor hm_pos hm26 xc yc ac bc
      hxc_floor hac hbc h_odd hy_ev h_fall
  · exact TwoSwapCutRotation.no_periodic_two_swap_cycle_unconditional
      S p1 p2 r (by omega) x hx_pos h_per w h_step h2sw

/-- **Complete Sieve-Free, Rhin-Free Classification of Periodic 2-Swap Collatz Trajectories:**
With **zero** external sieve hypothesis (`hx_odd_floor` dropped!), **zero** Rhin hypothesis, and
**zero** lower bound on `S : ℕ`, EVERY `S`-periodic positive integer Collatz trajectory admitting a
circular 2-swap cyclic shift is uniquely the `S = 4` trivial repeat `[1, 2, 1, 2, ...]`. -/
theorem periodic_two_swap_cycle_classification
    (S p1 p2 r : ℕ)
    (x : ℕ → ℕ)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r))) :
    S = 4 ∧ ∀ k, x k = 1 ∨ x k = 2 := by
  rcases le_or_gt S 16 with hS_le_16 | hS_ge_17
  · have hS4 : 4 ≤ S := h2sw.hS
    obtain ⟨h_has_t, h_has_f⟩ := isCircularTwoSwap_has_true_and_false h2sw
    obtain ⟨m, hm_pos, xc, yc, ac, bc, hxc_mem, hac, hbc, h_odd, hy_ev, h_fall, hS_eq⟩ :=
      extract_circuits_of_periodic_trajectory (by omega : 2 ≤ S) x w h_per h2sw.h_per_w
        h_step h_has_t h_has_f
    obtain ⟨_, h_m_bounds⟩ := circuit_count_le_min_and_22 ac bc hac hbc
    obtain ⟨_, hm26⟩ := h_m_bounds (by omega : ∑ i : Fin m, (ac i + bc i) ≤ 44)
    have h_all1 := no_nontrivial_cycle_m_le_26_unconditional hm_pos hm26 xc yc ac bc
      (fun i => by obtain ⟨k, hxk⟩ := hxc_mem i; exact hxk ▸ hx_pos k)
      hac hbc h_odd hy_ev h_fall
    obtain ⟨k₀, hxk₀⟩ := hxc_mem ⟨0, hm_pos⟩
    have hx_k0_1 : x k₀ = 1 := hxk₀.symm.trans (h_all1 ⟨0, hm_pos⟩).1
    have h_triv_fwd : ∀ j : ℕ, x (k₀ + j) = 1 ∨ x (k₀ + j) = 2 := by
      intro j
      induction j with
      | zero => left; simpa using hx_k0_1
      | succ j ih =>
        have hst := h_step (k₀ + j)
        rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega]
        rcases ih with h1 | h2
        · cases hwj : w (k₀ + j)
          · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h1] at hst
            rcases hst.1 with ⟨u, hu⟩; omega
          · simp only [IsCollatzStep, hwj, ↓reduceIte, h1] at hst
            right; omega
        · cases hwj : w (k₀ + j)
          · simp only [IsCollatzStep, hwj, Bool.false_eq_true, ↓reduceIte, h2] at hst
            left; omega
          · simp only [IsCollatzStep, hwj, ↓reduceIte, h2] at hst
            rcases hst.1 with ⟨u, hu⟩; omega
    have h_per_mul : ∀ q t : ℕ, x (t + q * S) = x t := by
      intro q t; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, h_per, ih]
    have hx_all : ∀ k, x k = 1 ∨ x k = 2 := by
      intro k
      have h_eq : x k = x (k₀ + (k + k₀ * S - k₀)) := by
        have h_ge : k₀ ≤ k + k₀ * S := by
          have : k₀ ≤ k₀ * S := Nat.le_mul_of_pos_right k₀ (by omega)
          omega
        rw [show k₀ + (k + k₀ * S - k₀) = k + k₀ * S by omega, h_per_mul]
      rw [h_eq]
      exact h_triv_fwd _
    have hw_alt : ∀ k, w (k + 1) = !(w k) := by
      intro k
      have hst0 := h_step k
      rcases hx_all k with hk1 | hk2
      · have hwk : w k = true := by
          cases h : w k
          · simp [IsCollatzStep, h, hk1] at hst0
          · rfl
        have hxk1 : x (k + 1) = 2 := by
          simp [IsCollatzStep, hwk, hk1] at hst0; omega
        have hst1 := h_step (k + 1)
        have hwk1 : w (k + 1) = false := by
          cases h : w (k + 1)
          · rfl
          · simp [IsCollatzStep, h, hxk1] at hst1
            rcases hst1.1 with ⟨u, hu⟩; omega
        simp [hwk, hwk1]
      · have hwk : w k = false := by
          cases h : w k
          · rfl
          · simp [IsCollatzStep, h, hk2] at hst0
            rcases hst0.1 with ⟨u, hu⟩; omega
        have hxk1 : x (k + 1) = 1 := by
          simp [IsCollatzStep, hwk, hk2] at hst0; omega
        have hst1 := h_step (k + 1)
        have hwk1 : w (k + 1) = true := by
          cases h : w (k + 1)
          · simp [IsCollatzStep, h, hxk1] at hst1
          · rfl
        simp [hwk, hwk1]
    have hw_iter : ∀ n t, w (t + n) = Nat.iterate Bool.not n (w t) := by
      intro n; induction n with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        rw [← add_assoc, hw_alt (t + n), ih t, Function.iterate_succ_apply']
    have hr_odd : r % 2 = 1 := by
      by_contra hr_ev
      have hr_even : r % 2 = 0 := by omega
      have h_iter_even : ∀ n : ℕ, n % 2 = 0 → ∀ b : Bool, Nat.iterate Bool.not n b = b := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          intro hn b
          rcases Nat.lt_or_ge n 2 with hlt2 | hge2
          · have : n = 0 := by omega
            subst this; rfl
          · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
                Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
            exact ihn (n - 2) (by omega) (by omega) b
      have h_eq_p1 : w (p1 + r) = w p1 := by
        rw [hw_iter r p1, h_iter_even r hr_even]
      rcases h2sw.h_swap1 with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;> simp [h_eq_p1] at h1 h3 <;>
        exact Bool.noConfusion (h1.symm.trans h3)
    have h_iter_odd : ∀ n : ℕ, n % 2 = 1 → ∀ b : Bool, Nat.iterate Bool.not n b = !b := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro hn b
        rcases Nat.lt_or_ge n 2 with hlt2 | hge2
        · have : n = 1 := by omega
          subst this; simp
        · rw [show n = (n - 2) + 2 by omega, Function.iterate_add_apply,
              Function.iterate_succ_apply', Function.iterate_one, Bool.not_not]
          exact ihn (n - 2) (by omega) (by omega) b
    have hS4_eq : S = 4 := by
      by_contra h_ne4
      have hS5 : 5 ≤ S := by omega
      let B : Finset ℕ := {p1, (p1 + 1) % S, p2, (p2 + 1) % S}
      have hB_card : B.card ≤ 4 := by
        have c1 : ({p1, (p1 + 1) % S, p2, (p2 + 1) % S} : Finset ℕ).card ≤
            ({(p1 + 1) % S, p2, (p2 + 1) % S} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        have c2 : ({(p1 + 1) % S, p2, (p2 + 1) % S} : Finset ℕ).card ≤
            ({p2, (p2 + 1) % S} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        have c3 : ({p2, (p2 + 1) % S} : Finset ℕ).card ≤
            ({(p2 + 1) % S} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        simp only [Finset.card_singleton] at c3
        change ({p1, (p1 + 1) % S, p2, (p2 + 1) % S} : Finset ℕ).card ≤ 4
        omega
      have h_ex_not : ∃ k ∈ Finset.range S, k ∉ B := by
        by_contra h_all
        have h_sub : Finset.range S ⊆ B := fun k hk => by
          by_contra hkB; exact h_all ⟨k, hk, hkB⟩
        have h_card := Finset.card_le_card h_sub
        rw [Finset.card_range] at h_card
        omega
      obtain ⟨k, hk_range, hk_notB⟩ := h_ex_not
      have hkS : k < S := Finset.mem_range.mp hk_range
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hk_notB
      have h_ag := h2sw.h_agree k hkS hk_notB.1 hk_notB.2.1 hk_notB.2.2.1 hk_notB.2.2.2
      have h_flip : w (k + r) = !(w k) := by rw [hw_iter r k, h_iter_odd r hr_odd]
      rw [h_ag] at h_flip
      cases hwk : w k <;> simp [hwk] at h_flip
    exact ⟨hS4_eq, hx_all⟩
  · exact (TwoSwapCutRotation.no_periodic_two_swap_cycle_unconditional
      S p1 p2 r hS_ge_17 x hx_pos h_per w h_step h2sw).elim

/-- **100% Unconditional Nontrivial Two-Swap Exclusion (Zero Sieve, Zero Rhin, Zero Period Cap):**
No nontrivial (`¬ (x 0 = 1 ∨ x 0 = 2)`) `S`-periodic positive integer Collatz trajectory of ANY
period `S : ℕ` can admit a circular 2-swap cyclic shift. -/
theorem no_nontrivial_periodic_two_swap_cycle_unconditional
    (S p1 p2 r : ℕ)
    (x : ℕ → ℕ)
    (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (w : ℕ → Bool)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (h2sw : IsCircularTwoSwap S p1 p2 w (fun k => w (k + r)))
    (hnontriv : ¬ (x 0 = 1 ∨ x 0 = 2)) :
    False :=
  hnontriv ((periodic_two_swap_cycle_classification S p1 p2 r x hx_pos h_per w h_step h2sw).2 0)

end CollatzAnalytic.UnconditionalTwoSwapCycles
