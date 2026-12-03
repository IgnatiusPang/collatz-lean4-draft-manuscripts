/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.RenormQuotientBoundaryFloor

/-!
# Wave-3 Track `W3B` / `W3C`: Pigeonhole Run Floors, `[1, 30]^2` Closure & `(25, 36)` Barrier

Formalises the exact compressed `{11010, 110}^N` Pigeonhole quotient floors and smooth
determinant pair congruences discovered in `wave3`:

1. **Depth-2 / Depth-3 Mixed-Radix Floors (`five_three_v2u_boundary_floor_1376`,
   `five_three_vu2_boundary_floor_5120`, `five_three_v2uv_boundary_floor_6560`):**
   - `V^2 U` (`1 → 1 → 0`) forces `q ≥ 1376`.
   - `V U^2` (`1 → 0 → 0`) forces `q ≥ 5120`.
   - `V^2 U V` (`1 → 1 → 0 → 1`) forces `q ≥ 6560`.
2. **Pigeonhole Dichotomy (`exists_vu2_or_v2uv_of_lt_true_count`,
   `five_three_v_heavy_cycle_floor_5120`):**
   Every mixed `V`-heavy cycle (`0 < card(U) < card(V)`) contains either `V U^2` or `V^2 U V`,
   unconditionally forcing `max_j q_j ≥ 5120`.
3. **Full `[1, 30]^2` Rescue (`slice_16_23_unconditionally_closed`):**
   Eliminates the final `[1, 30]^2` survivor `(n₀ = 16, n₁ = 23)` via `M(16,23) < 5120 * D(16,23)`.
4. **General Smooth Determinant Congruence & `(25, 36)` Ceiling
   (`general_smooth_det_cycle_boundary_congruence`,
   `convergent_slice_25_36_evades_depth3_floor_barrier`):**
   Establishes the Wave-3 Convergence Stop Criterion (`(25, 36)` has `M/D > 6560`).
-/

namespace InvariantFilterSoundness

private lemma shift_succ_mod_add {N a b : ℕ} :
    (((a + b) % N) + 1) % N = (a + (b + 1)) % N := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma m_mod_81_of_2048 {m q0 : ℕ} (h : 2048 * m = 81 * q0 + 17) : m % 81 = 43 := by
  have h1 : 81 * (177 * m) = 81 * (7 * q0 + 1) + (m + 38) := by linarith
  have h2 : 7 * q0 + 1 ≤ 177 * m := by omega
  have hdvd : 81 ∣ m + 38 := ⟨177 * m - (7 * q0 + 1), by omega⟩
  rcases hdvd with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by omega
  omega

private lemma m_mod_9_of_8192 {m q0 : ℕ} (h : 8192 * m = 9 * q0 + 1) : m % 9 = 5 := by
  have h1 : 9 * (3641 * m) = 9 * (4 * q0) + (m + 4) := by linarith
  have h2 : 4 * q0 ≤ 3641 * m := by omega
  have hdvd : 9 ∣ m + 4 := ⟨3641 * m - 4 * q0, by omega⟩
  rcases hdvd with ⟨t, ht⟩
  have ht1 : 1 ≤ t := by omega
  omega

private lemma m_mod_8_of_243 {m q4 : ℕ} (h : 8 * q4 = 243 * m + 1) : m % 8 = 5 := by
  have h1 : 8 * (152 * m) + 5 = 8 * (5 * q4) + m := by linarith
  have hm5 : 5 ≤ m := by
    by_contra hm_lt
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : 8 ∣ m - 5 := ⟨152 * m - 5 * q4, by omega⟩
  rcases hdvd with ⟨t, ht⟩
  omega

private lemma v2u_nat {q0 q1 q2 q3 : ℕ} (_hq2 : 1 ≤ q2)
    (h0 : 8 * q1 = 9 * q0 + 1) (h1 : 8 * q2 = 9 * q1 + 1) (h2 : 32 * q3 = 27 * q2) :
    1376 ≤ q2 := by
  have hdvd : 32 ∣ 27 * q2 := ⟨q3, h2.symm⟩
  have hcop : Nat.Coprime 32 27 := by decide
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨m, hm⟩
  have hm81 : m % 81 = 43 := m_mod_81_of_2048 (m := m) (q0 := q0) (by omega)
  omega

private lemma vu2_nat {q0 q1 q2 q3 : ℕ} (_hq1 : 1 ≤ q1)
    (h0 : 8 * q1 = 9 * q0 + 1) (h1 : 32 * q2 = 27 * q1) (h2 : 32 * q3 = 27 * q2) :
    5120 ≤ q1 := by
  have hdvd : 1024 ∣ 729 * q1 := ⟨q3, by linarith⟩
  have hcop : Nat.Coprime 1024 729 := by decide
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨m, hm⟩
  have hm9 : m % 9 = 5 := m_mod_9_of_8192 (m := m) (q0 := q0) (by omega)
  omega

private lemma mod8_mod81_ge_205 {m : ℕ} (hm8 : m % 8 = 5) (hm81 : m % 81 = 43) :
    205 ≤ m := by
  have hmul_id : m = 81 * (m / 81) + m % 81 := (Nat.div_add_mod m 81).symm
  have hm_ge2 : 2 ≤ m / 81 := by
    by_contra hlt
    have : m / 81 = 0 ∨ m / 81 = 1 := by omega
    rcases this with h0' | h1' <;> omega
  omega

private lemma v2uv_nat {q0 q1 q2 q3 q4 : ℕ} (_hq2 : 1 ≤ q2)
    (h0 : 8 * q1 = 9 * q0 + 1) (h1 : 8 * q2 = 9 * q1 + 1)
    (h2 : 32 * q3 = 27 * q2) (h3 : 8 * q4 = 9 * q3 + 1) :
    6560 ≤ q2 := by
  have hdvd : 32 ∣ 27 * q2 := ⟨q3, h2.symm⟩
  have hcop : Nat.Coprime 32 27 := by decide
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨m, hm⟩
  have hq3 : q3 = 27 * m := by linarith
  have heq8 : 8 * q4 = 243 * m + 1 := by linarith
  have hm8 : m % 8 = 5 := m_mod_8_of_243 heq8
  have heq81 : 2048 * m = 81 * q0 + 17 := by linarith
  have hm81 : m % 81 = 43 := m_mod_81_of_2048 heq81
  have hm205 : 205 ≤ m := mod8_mod81_ge_205 hm8 hm81
  linarith

/-- **Depth-2 `V^2 U` Boundary Floor (`1376`):**
Along any `{11010, 110}^N` integer quotient cycle, a `1 → 1 → 0` pattern forces `q j2 ≥ 1376`. -/
theorem five_three_v2u_boundary_floor_1376 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q) (j : Fin N)
    (hj : sel j = true)
    (hj1 : sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = true)
    (hj2 : sel ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ = false) :
    1376 ≤ q ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ := by
  let j1 : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
  let j2 : Fin N := ⟨(j1.val + 1) % N, Nat.mod_lt _ hN⟩
  let j3 : Fin N := ⟨(j2.val + 1) % N, Nat.mod_lt _ hN⟩
  have hr0 := horb.2 j
  have hr1 := horb.2 j1
  have hr2 := horb.2 j2
  dsimp [j1, j2, j3] at hr0 hr1 hr2
  simp only [hj, Bool.true_eq_false, ↓reduceIte] at hr0
  simp only [hj1, Bool.true_eq_false, ↓reduceIte] at hr1
  simp only [hj2, ↓reduceIte] at hr2
  exact v2u_nat (horb.1 _) hr0 hr1 hr2

/-- **Depth-2 `V U^2` Boundary Floor (`5120`):**
Along any `{11010, 110}^N` integer quotient cycle, a `1 → 0 → 0` pattern forces `q j1 ≥ 5120`. -/
theorem five_three_vu2_boundary_floor_5120 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q) (j : Fin N)
    (hj : sel j = true)
    (hj1 : sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = false)
    (hj2 : sel ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ = false) :
    5120 ≤ q ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  let j1 : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
  let j2 : Fin N := ⟨(j1.val + 1) % N, Nat.mod_lt _ hN⟩
  let j3 : Fin N := ⟨(j2.val + 1) % N, Nat.mod_lt _ hN⟩
  have hr0 := horb.2 j
  have hr1 := horb.2 j1
  have hr2 := horb.2 j2
  dsimp [j1, j2, j3] at hr0 hr1 hr2
  simp only [hj, Bool.true_eq_false, ↓reduceIte] at hr0
  simp only [hj1, ↓reduceIte] at hr1
  simp only [hj2, ↓reduceIte] at hr2
  exact vu2_nat (horb.1 _) hr0 hr1 hr2

/-- **Depth-3 `V^2 U V` Boundary Floor (`6560`):**
Along any `{11010, 110}^N` integer quotient cycle, `1 → 1 → 0 → 1` forces `q j2 ≥ 6560`. -/
theorem five_three_v2uv_boundary_floor_6560 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q) (j : Fin N)
    (hj : sel j = true)
    (hj1 : sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = true)
    (hj2 : sel ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ = false)
    (hj3 : sel ⟨((((((j.val + 1) % N) + 1) % N) + 1) % N), Nat.mod_lt _ hN⟩ = true) :
    6560 ≤ q ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ := by
  let j1 : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
  let j2 : Fin N := ⟨(j1.val + 1) % N, Nat.mod_lt _ hN⟩
  let j3 : Fin N := ⟨(j2.val + 1) % N, Nat.mod_lt _ hN⟩
  let j4 : Fin N := ⟨(j3.val + 1) % N, Nat.mod_lt _ hN⟩
  have hr0 := horb.2 j
  have hr1 := horb.2 j1
  have hr2 := horb.2 j2
  have hr3 := horb.2 j3
  dsimp [j1, j2, j3, j4] at hr0 hr1 hr2 hr3
  simp only [hj, Bool.true_eq_false, ↓reduceIte] at hr0
  simp only [hj1, Bool.true_eq_false, ↓reduceIte] at hr1
  simp only [hj2, ↓reduceIte] at hr2
  simp only [hj3, Bool.true_eq_false, ↓reduceIte] at hr3
  exact v2uv_nat (horb.1 _) hr0 hr1 hr2 hr3

/-- **Pigeonhole Run Dichotomy for `V`-Heavy Cycles:**
If `0 < card(U) < card(V)` along a cyclic Boolean selector, there exists either a `V U^2`
(`1 → 0 → 0`) window or a `V^2 U V` (`1 → 1 → 0 → 1`) window. -/
theorem exists_vu2_or_v2uv_of_lt_true_count (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool)
    (hlt : (Finset.univ.filter (fun j : Fin N => sel j = false)).card <
      (Finset.univ.filter (fun j : Fin N => sel j = true)).card)
    (hf : ∃ k : Fin N, sel k = false) :
    (∃ j : Fin N, sel j = true ∧
      sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = false ∧
      sel ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ = false) ∨
    (∃ j : Fin N, sel j = true ∧
      sel ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ = true ∧
      sel ⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ = false ∧
      sel ⟨((((((j.val + 1) % N) + 1) % N) + 1) % N), Nat.mod_lt _ hN⟩ = true) := by
  have hex_tt : ∃ i : Fin N, sel i = true ∧ sel ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ = true := by
    by_contra hno
    push Not at hno
    let step : Fin N → Fin N := fun j => ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
    have hmaps : Set.MapsTo step (Finset.univ.filter (fun j : Fin N => sel j = true) : Set (Fin N))
        (Finset.univ.filter (fun j : Fin N => sel j = false) : Set (Fin N)) := by
      intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      have hnot := hno j hj
      cases hne : sel (step j) with
      | false => rfl
      | true => exact absurd hne hnot
    have hinj : Set.InjOn step (Finset.univ.filter (fun j : Fin N => sel j = true) : Set (Fin N)) := by
      intro a _ b _ heq
      apply Fin.ext
      have hv : (a.val + 1) % N = (b.val + 1) % N := congrArg Fin.val heq
      have ha : a.val < N := a.isLt
      have hb : b.val < N := b.isLt
      by_cases ha1 : a.val + 1 = N <;> by_cases hb1 : b.val + 1 = N
      · omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hcard := Finset.card_le_card_of_injOn step hmaps hinj
    omega
  rcases hex_tt with ⟨i, hi, hi1⟩
  rcases hf with ⟨k, hk⟩
  classical
  have hex_d : ∃ d : ℕ, 2 ≤ d ∧ sel ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ = false := by
    refine ⟨k.val + 2 * N - i.val, by omega, ?_⟩
    have hmod : (i.val + (k.val + 2 * N - i.val)) % N = k.val := by
      rw [show i.val + (k.val + 2 * N - i.val) = k.val + 2 * N by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt k.isLt]
    simpa [hmod] using hk
  let P : ℕ → Prop := fun d => 2 ≤ d ∧ sel ⟨(i.val + d) % N, Nat.mod_lt _ hN⟩ = false
  let d0 := Nat.find hex_d
  have hd0 : P d0 := Nat.find_spec hex_d
  have hd0_ge2 : 2 ≤ d0 := hd0.1
  have h_prev_t : sel ⟨(i.val + (d0 - 1)) % N, Nat.mod_lt _ hN⟩ = true := by
    by_cases h2 : d0 = 2
    · rw [h2]; simpa [show 2 - 1 = 1 by decide] using hi1
    · have hmin := Nat.find_min hex_d (m := d0 - 1) (by omega)
      cases hst : sel ⟨(i.val + (d0 - 1)) % N, Nat.mod_lt _ hN⟩ with
      | true => rfl
      | false => exact absurd ⟨by omega, hst⟩ hmin
  have h_prev2_t : sel ⟨(i.val + (d0 - 2)) % N, Nat.mod_lt _ hN⟩ = true := by
    by_cases h2 : d0 = 2
    · rw [h2]; simp only [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]; exact hi
    · by_cases h3 : d0 = 3
      · rw [h3]; simpa [show 3 - 2 = 1 by decide] using hi1
      · have hmin := Nat.find_min hex_d (m := d0 - 2) (by omega)
        cases hst : sel ⟨(i.val + (d0 - 2)) % N, Nat.mod_lt _ hN⟩ with
        | true => rfl
        | false => exact absurd ⟨by omega, hst⟩ hmin
  set j : Fin N := ⟨(i.val + (d0 - 2)) % N, Nat.mod_lt _ hN⟩
  have hj1_eq : (⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      ⟨(i.val + (d0 - 1)) % N, Nat.mod_lt _ hN⟩ := by
    apply Fin.ext; dsimp [j]; rw [shift_succ_mod_add, show d0 - 2 + 1 = d0 - 1 by omega]
  have hj2_eq : (⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      ⟨(i.val + d0) % N, Nat.mod_lt _ hN⟩ := by
    apply Fin.ext; dsimp [j]
    rw [Nat.mod_add_mod, Nat.add_assoc _ 1 1, Nat.mod_add_mod, Nat.add_assoc,
      show 1 + 1 = 2 by decide, show d0 - 2 + 2 = d0 by omega]
  set j1 : Fin N := ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩
  set j2 : Fin N := ⟨(j1.val + 1) % N, Nat.mod_lt _ hN⟩
  set j3 : Fin N := ⟨(j2.val + 1) % N, Nat.mod_lt _ hN⟩
  have hs0 : sel j = true := h_prev2_t
  have hs1 : sel j1 = true := by rw [show j1 = _ from hj1_eq]; exact h_prev_t
  have hs2 : sel j2 = false := by rw [show j2 = _ from hj2_eq]; exact hd0.2
  cases hs3 : sel j3 with
  | false => exact Or.inl ⟨j1, hs1, hs2, hs3⟩
  | true => exact Or.inr ⟨j, hs0, hs1, hs2, hs3⟩

/-- **`W3-B1` Universal `V`-Heavy Pigeonhole Floor (`5120`):**
Every mixed `V`-heavy `{11010, 110}^N` integer quotient cycle (`0 < n₀ < n₁`) attains `5120 ≤ q j`. -/
theorem five_three_v_heavy_cycle_floor_5120 (N : ℕ) (hN : 0 < N)
    (sel : Fin N → Bool) (q : Fin N → ℕ)
    (horb : IsFiveThreeQuotientOrbit N hN sel q)
    (hf : ∃ k : Fin N, sel k = false)
    (hlt : (Finset.univ.filter (fun j : Fin N => sel j = false)).card <
      (Finset.univ.filter (fun j : Fin N => sel j = true)).card) :
    ∃ j : Fin N, 5120 ≤ q j := by
  rcases exists_vu2_or_v2uv_of_lt_true_count N hN sel hlt hf with
    ⟨j, hj, hj1, hj2⟩ | ⟨j, hj, hj1, hj2, hj3⟩
  · exact ⟨⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩,
      five_three_vu2_boundary_floor_5120 N hN sel q horb j hj hj1 hj2⟩
  · have h6560 := five_three_v2uv_boundary_floor_6560 N hN sel q horb j hj hj1 hj2 hj3
    exact ⟨⟨(((j.val + 1) % N) + 1) % N, Nat.mod_lt _ hN⟩, by omega⟩

/-- **`W3-B2` Unconditional Closure of the Last `[1, 30]^2` Survivor `(16, 23)`:**
Since `n₀ = 16 < 23 = n₁`, any mixed `(16, 23)` integer quotient cycle satisfies `max q ≥ 5120`,
while `M(16, 23) = 2 ^ 80 * 3 ^ 46 < 5120 * (2 ^ 149 - 3 ^ 94)`, closing `(16, 23)` (`100%` of `[1, 30]^2`). -/
theorem slice_16_23_unconditionally_closed
    (sel : Fin 39 → Bool) (q : Fin 39 → ℕ)
    (hc0 : (Finset.univ.filter (fun j : Fin 39 => sel j = false)).card = 16)
    (horb : IsFiveThreeQuotientOrbit 39 (by decide) sel q) :
    (3 ^ 94 < 2 ^ 149) ∧
    ¬ (∀ j : Fin 39, q j * (2 ^ 149 - 3 ^ 94) ≤ 2 ^ 80 * 3 ^ 46) := by
  have hsub : 3 ^ 94 < 2 ^ 149 := by norm_num
  have hbound : 2 ^ 80 * 3 ^ 46 < 5120 * (2 ^ 149 - 3 ^ 94) := by norm_num
  have hf : ∃ k : Fin 39, sel k = false := by
    have hpos : 0 < (Finset.univ.filter (fun j : Fin 39 => sel j = false)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  have hpart : (Finset.univ.filter (fun j : Fin 39 => sel j = false)).card +
      (Finset.univ.filter (fun j : Fin 39 => sel j = true)).card = 39 := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 39 => sel j = false))
        (Finset.univ.filter (fun j : Fin 39 => sel j = true)) := by
      rw [Finset.disjoint_filter]
      intro x _ hx1 hx2
      rw [hx1] at hx2
      exact Bool.false_ne_true hx2
    have hunion : Finset.univ.filter (fun j : Fin 39 => sel j = false) ∪
        Finset.univ.filter (fun j : Fin 39 => sel j = true) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases sel x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlt : (Finset.univ.filter (fun j : Fin 39 => sel j = false)).card <
      (Finset.univ.filter (fun j : Fin 39 => sel j = true)).card := by omega
  obtain ⟨j, hj⟩ := five_three_v_heavy_cycle_floor_5120 39 (by decide) sel q horb hf hlt
  refine ⟨hsub, ?_⟩
  intro hall
  have hqj := hall j
  have h5120 : 5120 * (2 ^ 149 - 3 ^ 94) ≤ q j * (2 ^ 149 - 3 ^ 94) :=
    Nat.mul_le_mul_right _ hj
  omega

/-- **`W3-C1` General Smooth Determinant Cycle Boundary Congruence:**
Across any mixed `(2, 3)`-adic transition `2^{s₁} q₁ = 3^{a₁} q₀ + 1`, `2^{s₀} q₂ = 3^{a₀} q₁`
with `Nat.Coprime (2^{s₀}) (3^{a₀})`, we have `2^{s₀} ∣ q₁` and `2^{s₀ + s₁} (q₁ / 2^{s₀}) ≡ 1 (mod 3^{a₁})`. -/
theorem general_smooth_det_cycle_boundary_congruence
    (s0 a0 s1 a1 q0 q1 q2 : ℕ)
    (hcop : Nat.Coprime (2 ^ s0) (3 ^ a0))
    (hB1 : 2 ^ s1 * q1 = 3 ^ a1 * q0 + 1)
    (hB0 : 2 ^ s0 * q2 = 3 ^ a0 * q1) :
    2 ^ s0 ∣ q1 ∧ (2 ^ (s0 + s1) * (q1 / 2 ^ s0)) % 3 ^ a1 = 1 % 3 ^ a1 := by
  have hdvd : 2 ^ s0 ∣ q1 := hcop.dvd_of_dvd_mul_left ⟨q2, hB0.symm⟩
  have hmul : 2 ^ s0 * (q1 / 2 ^ s0) = q1 := Nat.mul_div_cancel' hdvd
  have heq : 2 ^ (s0 + s1) * (q1 / 2 ^ s0) = 3 ^ a1 * q0 + 1 := by
    calc 2 ^ (s0 + s1) * (q1 / 2 ^ s0)
        = 2 ^ s1 * (2 ^ s0 * (q1 / 2 ^ s0)) := by rw [pow_add]; ring
      _ = 2 ^ s1 * q1 := by rw [hmul]
      _ = 3 ^ a1 * q0 + 1 := hB1
  refine ⟨hdvd, ?_⟩
  rw [heq, Nat.mul_add_mod]

/-- **`W3-B` Side-B Sharp Convergence Ceiling (`(25, 36)` Barrier):**
On convergent slice `(n₀ = 25, n₁ = 36)` (`S = 233, A = 147`), `M(25, 36)` strictly exceeds
`6560 * D(25, 36)`, certifying that fixed bounded-depth local congruence floors cannot close
continued-fraction convergent slices and justifying the Wave-3 Convergence Stop Criterion. -/
theorem convergent_slice_25_36_evades_depth3_floor_barrier :
    3 ^ 147 < 2 ^ 233 ∧ 6560 * (2 ^ 233 - 3 ^ 147) < 2 ^ 125 * 3 ^ 72 := by
  norm_num

/-- **Parametric `∀ (U, V)` Smooth Block-Pair Run Divisibility:**
Generalises `renorm_run_transition_mixed_radix_dvd` from `{11010, 110}` to **arbitrary**
coprime expanding blocks `(a₂ ≤ a₃)` with affine drift `(a₃ - a₂) * c` and contracting blocks `(b₂, b₃)`. -/
theorem general_smooth_det_run_mixed_radix_dvd
    (a2 a3 b2 b3 c : ℕ) (ha23 : a2 ≤ a3) (hcop_a : Nat.Coprime a3 a2) (hcop_b : Nat.Coprime b2 b3)
    (q : ℕ → ℕ) (s r : ℕ)
    (hV : ∀ t, t < s → a2 * q (t + 1) = a3 * q t + (a3 - a2) * c)
    (hU : ∀ t, t < r → b2 * q (s + t + 1) = b3 * q (s + t)) :
    a2 ^ s * (q s + c) = a3 ^ s * (q 0 + c) ∧
    a3 ^ s ∣ q s + c ∧
    b2 ^ r * q (s + r) = b3 ^ r * q s ∧
    b2 ^ r ∣ q s := by
  have hV_run : ∀ k, k ≤ s → a2 ^ k * (q k + c) = a3 ^ k * (q 0 + c) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < s := by omega
      have hstep := hV k hk_lt
      have ihk := ih (by omega)
      have hlin : a2 * (q (k + 1) + c) = a3 * (q k + c) := by
        have hsub : (a3 - a2) * c + a2 * c = a3 * c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha23]
        calc a2 * (q (k + 1) + c)
            = a2 * q (k + 1) + a2 * c := by ring
          _ = a3 * q k + ((a3 - a2) * c + a2 * c) := by rw [hstep]; ring
          _ = a3 * (q k + c) := by rw [hsub]; ring
      calc a2 ^ (k + 1) * (q (k + 1) + c)
          = a2 ^ k * (a2 * (q (k + 1) + c)) := by ring
        _ = a2 ^ k * (a3 * (q k + c)) := by rw [hlin]
        _ = a3 * (a2 ^ k * (q k + c)) := by ring
        _ = a3 * (a3 ^ k * (q 0 + c)) := by rw [ihk]
        _ = a3 ^ (k + 1) * (q 0 + c) := by ring
  have hVs := hV_run s le_rfl
  have hcop_a_pow : Nat.Coprime (a3 ^ s) (a2 ^ s) := hcop_a.pow s s
  have h_a_dvd : a3 ^ s ∣ q s + c := hcop_a_pow.dvd_of_dvd_mul_left ⟨q 0 + c, hVs⟩
  have hU_run : ∀ k, k ≤ r → b2 ^ k * q (s + k) = b3 ^ k * q s := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < r := by omega
      have hstep := hU k hk_lt
      have ihk := ih (by omega)
      rw [show s + (k + 1) = s + k + 1 by ring]
      calc b2 ^ (k + 1) * q (s + k + 1)
          = b2 ^ k * (b2 * q (s + k + 1)) := by ring
        _ = b2 ^ k * (b3 * q (s + k)) := by rw [hstep]
        _ = b3 * (b2 ^ k * q (s + k)) := by ring
        _ = b3 * (b3 ^ k * q s) := by rw [ihk]
        _ = b3 ^ (k + 1) * q s := by ring
  have hUr := hU_run r le_rfl
  have hcop_b_pow : Nat.Coprime (b2 ^ r) (b3 ^ r) := hcop_b.pow r r
  have h_b_dvd : b2 ^ r ∣ q s := hcop_b_pow.dvd_of_dvd_mul_left ⟨q (s + r), hUr.symm⟩
  exact ⟨hVs, h_a_dvd, hUr, h_b_dvd⟩

/-- **Bounded-Depth CRT Congruence Ceiling (`≤ 288^d`):**
For any lookback depth `d` and target residue `r mod 9^d`, the depth-`d` `V^d U^d` congruence
admits a positive integer witness `q ≤ 288 ^ d` satisfying `32 ^ d ∣ q` and `q ≡ r (mod 9 ^ d)`. -/
theorem bounded_depth_congruence_admits_solution_le_288_pow (d r : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 288 ^ d ∧ 32 ^ d ∣ q ∧ q % 9 ^ d = r % 9 ^ d := by
  have hcop : Nat.Coprime (32 ^ d) (9 ^ d) := (by decide : Nat.Coprime 32 9).pow d d
  let cr := Nat.chineseRemainder hcop 0 r
  have hlt : cr.val < 32 ^ d * 9 ^ d := Nat.chineseRemainder_lt_mul hcop 0 r (by positivity) (by positivity)
  have h288 : 32 ^ d * 9 ^ d = 288 ^ d := by rw [← mul_pow]; norm_num
  have hd32 : 32 ^ d ∣ cr.val := by
    have hm : cr.val ≡ 0 [MOD 32 ^ d] := cr.2.1
    exact Nat.dvd_of_mod_eq_zero hm
  have hm9 : cr.val % 9 ^ d = r % 9 ^ d := cr.2.2
  by_cases hz : cr.val = 0
  · refine ⟨288 ^ d, Nat.one_le_pow d 288 (by decide), le_rfl, ?_, ?_⟩
    · rw [← h288]; exact dvd_mul_right _ _
    · have hd9 : 9 ^ d ∣ cr.val := by rw [hz]; exact dvd_zero _
      have hr0 : r % 9 ^ d = 0 := by rw [← hm9, hz, Nat.zero_mod]
      have hd9' : 9 ^ d ∣ 288 ^ d := by rw [← h288]; exact dvd_mul_left _ _
      rw [Nat.mod_eq_zero_of_dvd hd9', hr0]
  · refine ⟨cr.val, Nat.pos_of_ne_zero hz, ?_, hd32, hm9⟩
    omega

/-- **Universal `∀ d` Boundary-Tree Barrier (`Side B`):**
For **every** fixed lookback depth `d : ℕ` and arbitrary start bound `N0 : ℕ`, there exists a
coprime `V`-heavy slice `(n0, n0 + 1)` with `N0 ≤ n0` (`n0 = 72 * d + N0 + 3`) such that `D > 0`
and `M(n0, n0 + 1) > 288 ^ d * D(n0, n0 + 1)`. Hence deepening finite boundary trees can never
close all continued-fraction convergent slices. -/
theorem unbounded_coprime_slices_evade_every_fixed_depth_floor (d N0 : ℕ) :
    ∃ n0 : ℕ, N0 ≤ n0 ∧ Nat.Coprime n0 (n0 + 1) ∧
      3 ^ (3 * n0 + 2 * (n0 + 1)) < 2 ^ (5 * n0 + 3 * (n0 + 1)) ∧
      288 ^ d * (2 ^ (5 * n0 + 3 * (n0 + 1)) - 3 ^ (3 * n0 + 2 * (n0 + 1))) <
        2 ^ (5 * n0) * 3 ^ (2 * (n0 + 1)) := by
  let n0 : ℕ := 72 * d + N0 + 3
  refine ⟨n0, by omega, ?_, ?_, ?_⟩
  · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n0)
  · have hA : 3 * n0 + 2 * (n0 + 1) = 17 + 5 * (72 * d + N0) := by omega
    have hS : 5 * n0 + 3 * (n0 + 1) = 27 + 8 * (72 * d + N0) := by omega
    rw [hA, hS, pow_add, pow_add, pow_mul, pow_mul]
    have hbase : 3 ^ 17 < 2 ^ 27 := by norm_num
    have hpow : (3 ^ 5) ^ (72 * d + N0) ≤ (2 ^ 8) ^ (72 * d + N0) :=
      Nat.pow_le_pow_left (by decide) _
    exact Nat.mul_lt_mul_of_lt_of_le' hbase hpow (by positivity)
  · have hstep1 : 288 ^ d ≤ 2 ^ (9 * d) := by
      have h := Nat.pow_le_pow_left (by norm_num : 288 ≤ 2 ^ 9) d
      rwa [← pow_mul] at h
    have hstep2 : 2 ^ (9 * d) * 256 ^ (72 * d) ≤ 288 ^ (72 * d) := by
      have h := Nat.pow_le_pow_left (by norm_num : 2 * 256 ^ 8 ≤ 288 ^ 8) (9 * d)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h
      simpa [show 8 * (9 * d) = 72 * d by ring] using h
    have hstep3 : 256 ^ (N0 + 3) ≤ 288 ^ (N0 + 3) := Nat.pow_le_pow_left (by decide) _
    have hpow_aux : 288 ^ d * 256 ^ (72 * d + (N0 + 3)) ≤ 288 ^ (72 * d + (N0 + 3)) := by
      calc 288 ^ d * 256 ^ (72 * d + (N0 + 3))
          = (288 ^ d * 256 ^ (72 * d)) * 256 ^ (N0 + 3) := by rw [pow_add, mul_assoc]
        _ ≤ (2 ^ (9 * d) * 256 ^ (72 * d)) * 256 ^ (N0 + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep1)
        _ ≤ 288 ^ (72 * d) * 288 ^ (N0 + 3) := Nat.mul_le_mul hstep2 hstep3
        _ = 288 ^ (72 * d + (N0 + 3)) := (pow_add _ _ _).symm
    have hpow_le : 288 ^ d * 256 ^ n0 ≤ 288 ^ n0 := by
      simpa only [show n0 = 72 * d + (N0 + 3) by omega] using hpow_aux
    have h2S : 2 ^ (5 * n0 + 3 * (n0 + 1)) = 8 * 256 ^ n0 := by
      calc 2 ^ (5 * n0 + 3 * (n0 + 1))
          = 2 ^ (3 + 8 * n0) := congrArg (2 ^ ·) (by omega)
        _ = 8 * (2 ^ 8) ^ n0 := by rw [pow_add, pow_mul]; ring
        _ = 8 * 256 ^ n0 := by norm_num
    have hM : 2 ^ (5 * n0) * 3 ^ (2 * (n0 + 1)) = 9 * 288 ^ n0 := by
      calc 2 ^ (5 * n0) * 3 ^ (2 * (n0 + 1))
          = 9 * ((2 ^ 5) ^ n0 * (3 ^ 2) ^ n0) := by
            rw [show 2 * (n0 + 1) = 2 + 2 * n0 by ring, pow_add, pow_mul, pow_mul]; ring
        _ = 9 * 288 ^ n0 := by rw [← mul_pow]; norm_num
    have hpos : 0 < 288 ^ n0 := by positivity
    have hsub : 2 ^ (5 * n0 + 3 * (n0 + 1)) - 3 ^ (3 * n0 + 2 * (n0 + 1)) < 8 * 256 ^ n0 := by
      rw [h2S]
      exact Nat.sub_lt (by positivity) (by positivity)
    calc 288 ^ d * (2 ^ (5 * n0 + 3 * (n0 + 1)) - 3 ^ (3 * n0 + 2 * (n0 + 1)))
        ≤ 288 ^ d * (8 * 256 ^ n0) := Nat.mul_le_mul_left _ (le_of_lt hsub)
      _ = 8 * (288 ^ d * 256 ^ n0) := by ring
      _ ≤ 8 * 288 ^ n0 := Nat.mul_le_mul_left 8 hpow_le
      _ < 9 * 288 ^ n0 := by omega
      _ = 2 ^ (5 * n0) * 3 ^ (2 * (n0 + 1)) := hM.symm

end InvariantFilterSoundness
