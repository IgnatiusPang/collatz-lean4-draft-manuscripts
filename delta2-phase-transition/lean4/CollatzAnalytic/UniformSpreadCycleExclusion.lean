/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzLean.ChristoffelCycles
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Uniform Spread Cycle Exclusion (`x_max > 3 * x_min`)

Self-contained proof that every positive periodic trajectory of the shortcut Collatz map
`T(x) = x / 2` (even) or `(3 * x + 1) / 2` (odd) confined to `[m, M]` with `M ≤ 3 * m` is
the trivial `{1, 2}` orbit. Consequently, every non-trivial positive periodic Collatz cycle
satisfies `x_max > 3 * x_min`, uniformly in the period `S` and circuit count.

Also includes the bridge `no_nontrivial_isCollatzStep_cycle_of_spread_le_three` for
`IsCollatzStep` trajectories along arbitrary parity words `w : List Bool`, and the `3n - 1`
sharpness foil `{5, 7, 10}` (`minus_foil`, spread `2 ≤ 3`).
-/

namespace CollatzAnalytic.UniformSpreadCycleExclusion

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation

/-! ## 0. Self-Contained Shortcut Orbit Algebra -/

/-- Compressed shortcut Collatz map `T(n)`. -/
def shortcutStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut map `T^[t](x)`. -/
def iterShortcut : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterShortcut t (shortcutStep x)

/-- Parity word read along `t` shortcut steps starting from `x`. -/
def parityVec : ℕ → ℕ → List Bool
  | 0, _ => []
  | t + 1, x => (x % 2 == 1) :: parityVec t (shortcutStep x)

/-- Shortcut step for the `3n - 1` foil (`T_-(n)`). -/
def shortcutStepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Iterated `3n - 1` shortcut map. -/
def iterShortcutMinus : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterShortcutMinus t (shortcutStepMinus x)

theorem iterShortcut_add (a b x : ℕ) :
    iterShortcut (a + b) x = iterShortcut b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (shortcutStep x)

theorem iterShortcut_succ_right (t y : ℕ) :
    iterShortcut (t + 1) y = shortcutStep (iterShortcut t y) := by
  rw [iterShortcut_add]; rfl

theorem parityVec_add (a b x : ℕ) :
    parityVec (a + b) x = parityVec a x ++ parityVec b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [parityVec, iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parityVec, iterShortcut, List.cons_append]
    rw [ih (shortcutStep x)]

theorem parityVec_length (t x : ℕ) : (parityVec t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [parityVec, ih]

theorem parityVec_add_one (t y : ℕ) :
    parityVec (t + 1) y = parityVec t y ++ [iterShortcut t y % 2 == 1] := by
  rw [parityVec_add]; rfl

theorem parityVec_add_two (t y : ℕ) :
    parityVec (t + 2) y =
      parityVec t y ++ [iterShortcut t y % 2 == 1, iterShortcut (t + 1) y % 2 == 1] := by
  rw [parityVec_add, iterShortcut_succ_right]; rfl

/-- Two starting points whose orbits have the same parities for `t` steps read the same word. -/
theorem parityVec_congr {a b : ℕ} :
    ∀ t : ℕ, (∀ s < t, iterShortcut s a % 2 = iterShortcut s b % 2) →
      parityVec t a = parityVec t b
  | 0, _ => rfl
  | t + 1, h => by
    rw [parityVec_add_one, parityVec_add_one, parityVec_congr t (fun s hs => h s (by omega)),
      h t (by omega)]

private theorem iterShortcut_pos_local : ∀ (k x : ℕ), 1 ≤ x → 1 ≤ iterShortcut k x
  | 0, _, hx => hx
  | k + 1, x, hx =>
    iterShortcut_pos_local k (shortcutStep x) (by unfold shortcutStep; split <;> omega)

private theorem isCollatzStep_shortcutStep (n : ℕ) :
    IsCollatzStep (n % 2 == 1) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  by_cases he : n % 2 = 0
  · have hfalse : (n % 2 == 1) = false := by simp [he]
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩
  · have htrue : (n % 2 == 1) = true := by simp; omega
    rw [htrue]
    simp only [↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩

private theorem wordAt_parityVec_eq (t x : ℕ) :
    ∀ k < t, wordAt (parityVec t x) k = (iterShortcut k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < t := by omega
      simpa [parityVec, wordAt, iterShortcut] using ih (shortcutStep x) k hk'

theorem parityVec_shortcut_diophantine (t x : ℕ) :
    2 ^ t * iterShortcut t x =
      3 ^ shortcutOnes (parityVec t x) * x + shortcutWordDrift (parityVec t x) := by
  have hstep : ∀ k < t,
      IsCollatzStep (wordAt (parityVec t x) k) (iterShortcut k x) (iterShortcut (k + 1) x) := by
    intro k hk
    rw [wordAt_parityVec_eq t x k hk, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut k x)
  have hblk := collatz_block_eq_wordC t (wordAt (parityVec t x)) (fun k => iterShortcut k x) hstep
  have hlen : (parityVec t x).length = t := parityVec_length t x
  have h1 := onesTotal_eq_shortcutOnes (parityVec t x)
  have h2 := wordC_eq_shortcutWordDrift (parityVec t x)
  rw [hlen] at h1 h2
  rw [h1, h2] at hblk
  exact hblk

/-! ## 1. The Single Final Swap Forces Period Two -/

/-- Two distinct cycles of the same period `t + 2` whose parity words are `u ++ [1, 0]` and
`u ++ [0, 1]` have `t = 0`: the cycle equation gives
`(2 ^ (t + 2) - 3 ^ (A + 1)) * (q - p) = 2 ^ t`. -/
theorem swap_pair_period {p q t : ℕ} (hpq : p < q)
    (hword : parityVec t p = parityVec t q)
    (hp1 : iterShortcut t p % 2 = 1) (hp2 : iterShortcut (t + 1) p % 2 = 0)
    (hq1 : iterShortcut t q % 2 = 0) (hq2 : iterShortcut (t + 1) q % 2 = 1)
    (hpc : iterShortcut (t + 2) p = p) (hqc : iterShortcut (t + 2) q = q) : t = 0 := by
  have wp : parityVec (t + 2) p = parityVec t p ++ [true, false] := by
    rw [parityVec_add_two]; simp [hp1, hp2]
  have wq : parityVec (t + 2) q = parityVec t p ++ [false, true] := by
    rw [parityVec_add_two, hword]; simp [hq1, hq2]
  have o1 : shortcutOnes [true, false] = 1 := rfl
  have o2 : shortcutOnes [false, true] = 1 := rfl
  have d1 : shortcutWordDrift [true, false] = 1 := rfl
  have d2 : shortcutWordDrift [false, true] = 2 := rfl
  have Ep := parityVec_shortcut_diophantine (t + 2) p
  have Eq := parityVec_shortcut_diophantine (t + 2) q
  rw [wp, hpc, shortcutOnes_append, shortcutWordDrift_append, parityVec_length, o1, d1] at Ep
  rw [wq, hqc, shortcutOnes_append, shortcutWordDrift_append, parityVec_length, o2, d2] at Eq
  generalize shortcutOnes (parityVec t p) = a at Ep Eq
  generalize shortcutWordDrift (parityVec t p) = d at Ep Eq
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  have key : 2 ^ (t + 2) * (e + 1) = 3 ^ (a + 1) * (e + 1) + 2 ^ t := by nlinarith [Ep, Eq]
  have h2t : 0 < 2 ^ t := by positivity
  have hlt : 3 ^ (a + 1) < 2 ^ (t + 2) := by
    by_contra hge
    have := Nat.mul_le_mul_right (e + 1) (Nat.le_of_not_lt hge)
    omega
  have hmul : (2 ^ (t + 2) - 3 ^ (a + 1)) * (e + 1) = 2 ^ t := by
    rw [Nat.sub_mul]; omega
  by_contra ht
  exact not_dvd_smooth_of_ge_three (S := t + 2) (A := a + 1) (by omega) (by omega) hlt 0 t
    (Dvd.intro (e + 1) (by rw [hmul]; simp))

/-! ## 2. Orbits of Bounded Spread `≤ 3` -/

/-- A periodic shortcut orbit `f` with all values in `[m, M]`, `M ≤ 3 * m`. -/
structure SpreadOrbit (f : ℕ → ℕ) (S m M : ℕ) : Prop where
  step : ∀ k, f (k + 1) = shortcutStep (f k)
  per : ∀ k, f (k + S) = f k
  lo : ∀ k, m ≤ f k
  hi : ∀ k, f k ≤ M
  spread : M ≤ 3 * m
  m_pos : 1 ≤ m
  S_pos : 1 ≤ S

namespace SpreadOrbit

variable {f : ℕ → ℕ} {S m M : ℕ}

theorem step_cases (h : SpreadOrbit f S m M) (k : ℕ) :
    (f k % 2 = 0 ∧ 2 * f (k + 1) = f k) ∨ (f k % 2 = 1 ∧ 2 * f (k + 1) = 3 * f k + 1) := by
  have h1 := h.step k
  simp only [shortcutStep] at h1
  split_ifs at h1 with he <;> omega

theorem pred (h : SpreadOrbit f S m M) (k : ℕ) : ∃ k', f k = f (k' + 1) := by
  refine ⟨k + S - 1, ?_⟩
  have hS := h.S_pos
  have e : k + S - 1 + 1 = k + S := by omega
  rw [e, h.per k]

theorem iter_eq (h : SpreadOrbit f S m M) : ∀ t k, iterShortcut t (f k) = f (k + t)
  | 0, _ => rfl
  | t + 1, k => by
    have e : k + (t + 1) = k + 1 + t := by omega
    rw [e, ← iter_eq h t (k + 1), h.step k]; rfl

/-- Threshold parity: in an orbit of spread `≤ 3`, odd means below `2 * m`. -/
theorem odd_iff_lt (h : SpreadOrbit f S m M) (k : ℕ) : f k % 2 = 1 ↔ f k < 2 * m := by
  have := h.step_cases k
  have := h.lo (k + 1)
  have := h.hi (k + 1)
  have := h.spread
  omega

/-- Image separation: every even image is below every odd image. -/
theorem even_image_lt_odd_image (h : SpreadOrbit f S m M) {a b : ℕ}
    (ha : f a % 2 = 0) (hb : f b % 2 = 1) : f (a + 1) < f (b + 1) := by
  have := h.step_cases a
  have := h.step_cases b
  have := h.hi a
  have := h.lo b
  have := h.spread
  omega

/-- Adjacency propagation: an adjacent pair of equal parities maps to an adjacent pair. -/
theorem adj_step (h : SpreadOrbit f S m M) {a b : ℕ} (hlt : f a < f b)
    (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 = f b % 2) :
    f (a + 1) < f (b + 1) ∧ ∀ k, ¬ (f (a + 1) < f k ∧ f k < f (b + 1)) := by
  have sa := h.step_cases a
  have sb := h.step_cases b
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  have sk := h.step_cases k'
  have := hgap k'
  have := h.lo a
  have := h.hi b
  have := h.lo k'
  have := h.hi k'
  have := h.spread
  omega

/-- Adjacency exit: an adjacent pair of different parities maps to `(M, m)`. -/
theorem adj_mixed (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) {a b : ℕ}
    (hlt : f a < f b) (hgap : ∀ k, ¬ (f a < f k ∧ f k < f b)) (hpar : f a % 2 ≠ f b % 2) :
    f a % 2 = 1 ∧ f b % 2 = 0 ∧ f (a + 1) = M ∧ f (b + 1) = m := by
  have oa := h.odd_iff_lt a
  have ob := h.odd_iff_lt b
  have sa := h.step_cases a
  have sb := h.step_cases b
  obtain ⟨j', hj'⟩ := h.pred j
  obtain ⟨i', hi'⟩ := h.pred i
  have sj := h.step_cases j'
  have si := h.step_cases i'
  have oj := h.odd_iff_lt j'
  have oi := h.odd_iff_lt i'
  have := hgap j'
  have := hgap i'
  have := h.hi (a + 1)
  have := h.lo (b + 1)
  have := h.hi j'
  have := h.lo i'
  have := h.spread
  have := h.m_pos
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Start pair: `T M = M / 2` and `T m = (3 m + 1) / 2` are adjacent in the orbit. -/
theorem adj_start (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    f (j + 1) < f (i + 1) ∧ ∀ k, ¬ (f (j + 1) < f k ∧ f k < f (i + 1)) := by
  have si := h.step_cases i
  have sj := h.step_cases j
  have := h.lo (i + 1)
  have := h.hi (j + 1)
  have := h.spread
  have := h.m_pos
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨k', hk'⟩ := h.pred k
  have sk := h.step_cases k'
  have := h.lo k'
  have := h.hi k'
  omega

/-- Chain: while the two orbits agree in parity, they stay adjacent. -/
theorem adj_chain (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∀ t : ℕ, (∀ s < t, f (j + 1 + s) % 2 = f (i + 1 + s) % 2) →
      f (j + 1 + t) < f (i + 1 + t) ∧ ∀ k, ¬ (f (j + 1 + t) < f k ∧ f k < f (i + 1 + t))
  | 0, _ => h.adj_start hi hj
  | t + 1, hpar => by
    obtain ⟨hlt, hgap⟩ := adj_chain h hi hj t (fun s hs => hpar s (by omega))
    exact h.adj_step hlt hgap (hpar t (by omega))

/-- The parities of the two orbits must disagree somewhere. -/
theorem exists_parity_split (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    ∃ t, f (j + 1 + t) % 2 ≠ f (i + 1 + t) % 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨hlt, -⟩ := h.adj_chain hi hj (S - 1) (fun s _ => hne s)
  have hS := h.S_pos
  have e : j + 1 + (S - 1) = j + S := by omega
  rw [e, h.per j, hj] at hlt
  have := h.hi (i + 1 + (S - 1))
  omega

/-- Orbits of spread `≤ 3` have maximum `2`. -/
theorem max_eq_two (h : SpreadOrbit f S m M) {i j : ℕ} (hi : f i = m) (hj : f j = M) :
    M = 2 := by
  classical
  have hex := h.exists_parity_split hi hj
  have hmin : ∀ s < Nat.find hex, f (j + 1 + s) % 2 = f (i + 1 + s) % 2 :=
    fun s hs => not_not.mp (Nat.find_min hex hs)
  have hsplit := Nat.find_spec hex
  generalize Nat.find hex = t at hmin hsplit
  obtain ⟨hlt, hgap⟩ := h.adj_chain hi hj t hmin
  obtain ⟨hpo, hqe, hpM, hqm⟩ := h.adj_mixed hi hj hlt hgap hsplit
  obtain ⟨hlt0, -⟩ := h.adj_start hi hj
  have sj := h.step_cases j
  have si := h.step_cases i
  have hMe : M % 2 = 0 := by
    have := h.hi (j + 1); omega
  have hmo : m % 2 = 1 := by
    have := h.lo (i + 1); have := h.m_pos; omega
  have ht : t = 0 := by
    refine swap_pair_period (p := f (j + 1)) (q := f (i + 1)) hlt0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact parityVec_congr t (fun s hs => by rw [h.iter_eq, h.iter_eq]; exact hmin s hs)
    · rw [h.iter_eq]; exact hpo
    · rw [h.iter_eq, ← Nat.add_assoc, hpM]; exact hMe
    · rw [h.iter_eq]; exact hqe
    · rw [h.iter_eq, ← Nat.add_assoc, hqm]; exact hmo
    · have e : j + 1 + (t + 2) = j + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (j + 1 + t + 1), hpM, ← hj, ← h.step j]
    · have e : i + 1 + (t + 2) = i + 1 + t + 1 + 1 := by omega
      rw [h.iter_eq, e, h.step (i + 1 + t + 1), hqm, ← hi, ← h.step i]
  subst ht
  have s1 := h.step_cases (j + 1)
  simp only [Nat.add_zero] at hpo hpM
  omega

end SpreadOrbit

/-! ## 3. Main Uniform `x_max > 3 * x_min` Theorems & `IsCollatzStep` Bridge -/

theorem spreadOrbit_of_cycle {S x m M : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x = x)
    (hm : 1 ≤ m) (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hspread : M ≤ 3 * m) : SpreadOrbit (fun k => iterShortcut k x) S m M where
  step := fun k => iterShortcut_succ_right k x
  per := fun k => by
    show iterShortcut (k + S) x = iterShortcut k x
    rw [Nat.add_comm, iterShortcut_add, hcyc]
  lo := hlo
  hi := hhi
  spread := hspread
  m_pos := hm
  S_pos := hS

/-- **Uniform Spread Cycle Exclusion:** a positive shortcut cycle of any period `S` whose
elements lie in `[m, M]` with `M ≤ 3 * m` is the trivial cycle `{1, 2}`. -/
theorem no_nontrivial_cycle_of_spread_le_three (S x m M : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hlo : ∀ k, m ≤ iterShortcut k x) (hhi : ∀ k, iterShortcut k x ≤ M)
    (hm : ∃ i, iterShortcut i x = m) (hM : ∃ j, iterShortcut j x = M)
    (hspread : M ≤ 3 * m) : x = 1 ∨ x = 2 := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hM
  have hm1 : 1 ≤ m := hi ▸ iterShortcut_pos_local i x hx
  have h := spreadOrbit_of_cycle hS hcyc hm1 hlo hhi hspread
  have hM2 : M = 2 := h.max_eq_two (i := i) (j := j) hi hj
  have h0 : x ≤ M := hhi 0
  omega

/-- **Bound-Free Form:** a positive shortcut cycle in which every element is at most `3`
times every other element is the trivial cycle `{1, 2}`. -/
theorem no_nontrivial_cycle_of_orbit_spread_le_three (S x : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hspread : ∀ i j, iterShortcut i x ≤ 3 * iterShortcut j x) : x = 1 ∨ x = 2 := by
  classical
  have hP : ∃ v, ∃ i, iterShortcut i x = v := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hP
  have hlo : ∀ k, iterShortcut i x ≤ iterShortcut k x :=
    fun k => hi ▸ Nat.find_min' hP ⟨k, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ k, iterShortcut k x ≤ iterShortcut j x := by
    by_contra hne
    push Not at hne
    have hunb : ∀ n, ∃ k, n ≤ iterShortcut k x := by
      intro n
      induction n with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨k', hk'⟩ := hne k
        exact ⟨k', by omega⟩
    obtain ⟨k, hk⟩ := hunb (3 * iterShortcut 0 x + 1)
    have := hspread k 0
    omega
  exact no_nontrivial_cycle_of_spread_le_three S x _ _ hS hx hcyc hlo hj ⟨i, rfl⟩ ⟨j, rfl⟩
    (hspread j i)

/-- **Unconditional `x_max > 3 * x_min` Spread Floor:**
every non-trivial positive periodic Collatz cycle has `x_max > 3 * x_min`. -/
-- [Manuscript: Section 2, Proposition 2.2 (prop:spread-three-floor)]
theorem nontrivial_cycle_spread_gt_three (S x : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x) (hnontriv : ¬ (x = 1 ∨ x = 2)) :
    ∃ i j, 3 * iterShortcut j x < iterShortcut i x := by
  by_contra hne
  push Not at hne
  exact hnontriv (no_nontrivial_cycle_of_orbit_spread_le_three S x hS hx hcyc hne)

private theorem isCollatzStep_eq_shortcutStep {b : Bool} {u v : ℕ}
    (h : IsCollatzStep b u v) : v = shortcutStep u := by
  unfold IsCollatzStep at h
  unfold shortcutStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨⟨t, ht⟩, hmul⟩
    have hmod : u % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega
  · simp only [↓reduceIte] at h
    rcases h with ⟨⟨t, ht⟩, hmul⟩
    have hmod : u % 2 = 1 := by omega
    have hne : u % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega

/-- **`IsCollatzStep` Spread-`≤ 3` Bridge:**
every positive `w.length`-periodic `IsCollatzStep` trajectory with `∀ i j, x i ≤ 3 * x j`
collapses to the trivial `{1, 2}` orbit (`∀ k, x k = 1 ∨ x k = 2`). -/
-- [Manuscript: Section 2, Proposition 2.2 (prop:spread-three-floor)]
theorem no_nontrivial_isCollatzStep_cycle_of_spread_le_three (w : List Bool) (hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hspread : ∀ i j, x i ≤ 3 * x j) :
    ∀ k, x k = 1 ∨ x k = 2 := by
  have hiter : ∀ t r, iterShortcut t (x r) = x (r + t) := by
    intro t
    induction t with
    | zero => intro r; rfl
    | succ t ih =>
      intro r
      rw [iterShortcut_succ_right, ih r, ← isCollatzStep_eq_shortcutStep (hstep (r + t))]
      ring_nf
  intro k
  have hcyc : iterShortcut w.length (x k) = x k := by
    rw [hiter w.length k, hx_per k]
  exact no_nontrivial_cycle_of_orbit_spread_le_three w.length (x k) hw_len (hx_pos k) hcyc
    (fun i j => by rw [hiter i k, hiter j k]; exact hspread (k + i) (k + j))

/-! ## 4. Non-Vacuity & `3n - 1` Sharpness Foil -/

private theorem iterMinus_five : ∀ k n : ℕ, n = 5 ∨ n = 7 ∨ n = 10 →
    5 ≤ iterShortcutMinus k n ∧ iterShortcutMinus k n ≤ 10
  | 0, n, h => by show 5 ≤ n ∧ n ≤ 10; omega
  | k + 1, n, h => by
    rcases h with rfl | rfl | rfl
    · exact iterMinus_five k 7 (Or.inr (Or.inl rfl))
    · exact iterMinus_five k 10 (Or.inr (Or.inr rfl))
    · exact iterMinus_five k 5 (Or.inl rfl)

/-- **`3n - 1` Foil:** under `3n - 1`, `{5, 7, 10}` is a non-trivial period-`3` cycle
satisfying spread `10 ≤ 3 * 5` (`minus_foil`). -/
theorem minus_foil :
    iterShortcutMinus 3 5 = 5 ∧
    (∀ k, 5 ≤ iterShortcutMinus k 5) ∧ (∀ k, iterShortcutMinus k 5 ≤ 10) ∧
    iterShortcutMinus 0 5 = 5 ∧ iterShortcutMinus 2 5 = 10 ∧ 10 ≤ 3 * 5 ∧
    ¬ ((5 : ℕ) = 1 ∨ (5 : ℕ) = 2) :=
  ⟨rfl, fun k => (iterMinus_five k 5 (Or.inl rfl)).1,
    fun k => (iterMinus_five k 5 (Or.inl rfl)).2, rfl, rfl, by decide, by decide⟩

end CollatzAnalytic.UniformSpreadCycleExclusion

#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.no_nontrivial_isCollatzStep_cycle_of_spread_le_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.minus_foil
