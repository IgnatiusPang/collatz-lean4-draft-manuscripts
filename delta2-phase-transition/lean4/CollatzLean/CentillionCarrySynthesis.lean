import CollatzLean.Telescoping24727
import CollatzLean.SuperConvergentCentillion
import CollatzLean.StationaryMod243
import CollatzLean.BorelCohomologyDeterminant

namespace CollatzLean

/-!
# Phase 23E: Effective Baker Arbitrary-`m` Finiteness & `3.82 × 10³⁰³` Centillion Carry Synthesis

Unifies all five Phase 23 tracks (`Telescoping24727`, `SuperConvergentCentillion`,
`StationaryMod243`, `BorelCohomologyDeterminant`, and `CentillionCarrySynthesis`):

1. **`baker_implies_finiteness_for_every_m`:**
   Proves conditionally from `EffectiveBaker23` that for **every** circuit count `m ≥ 1`
   (arbitrary `m ∈ ℕ`, without any `m ≤ 68` cap), any nontrivial `m`-circuit cycle `(cs, x₀)` obeys
   explicit effective upper bounds:
   * `totalOddCircuits cs < 2 ^ (2 * cs.length + 14)`
   * `totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 14)`
   * `x₀ < 2 ^ (2 ^ cs.length * (21 * cs.length + 26217))`.
2. **`m_le_18_cycle_runs_and_carries_centillion_floor`:**
   Upgrades `m_le_18_cycle_runs_and_carries_googol_floor` via
   `simons_de_weger_18_circuits_centillion_bound` to at least:
   * **`1.118 × 10³⁰³`** contiguous binary `1`-runs along the rotated odd Syracuse orbit;
   * **`3.824 × 10³⁰³`** combined `×3`/halving carry-valuation steps.
3. **`master_phase23_cycle_obstructions`:**
   Master Phase 23 unconditional synthesis combining `master_phase22_cycle_obstructions`, the
   `m = 18` **`864,000,000`** minimum-vertex obstruction (`nontrivial_18_circuit_min_vertex_ge_864m`),
   and the **`4.942653 × 10³⁰³`** (`c[581]`) Centillion `m ≤ 18` period bound.
-/

private theorem pow_le_pow_left_23e {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_23e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_23e {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => rw [Nat.pow_one, Nat.pow_one]; exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem pow_le_cancel_left_23e {k a b : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · exfalso
    exact Nat.not_lt_of_ge h (pow_lt_pow_base_23e hgt hk)
  · exact hle

private theorem two_mul_le_pow2_23e (k : Nat) (hk : 1 ≤ k) : k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ]
      have h2 : 1 ≤ 2 ^ (k' + 1) := one_le_pow_pos 2 _ (by omega)
      omega

private theorem validCircuits_append_23e (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs1 ++ cs2) x ↔
      ValidCircuits cs1 x ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil => simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits, iterShortcut_add]
    have hih := ih (iterShortcut b (iterShortcut a x))
    constructor
    · intro h
      obtain ⟨ha, hb, hodd, heven, hrest⟩ := h
      obtain ⟨hv1, hv2⟩ := hih.mp hrest
      exact ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩
    · intro h
      obtain ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩ := h
      exact ⟨ha, hb, hodd, heven, hih.mpr ⟨hv1, hv2⟩⟩

private theorem totalStepsCircuits_append_23e (cs1 cs2 : List (Nat × Nat)) :
    totalStepsCircuits (cs1 ++ cs2) = totalStepsCircuits cs1 + totalStepsCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalStepsCircuits, ih, Nat.add_assoc]

private theorem totalOddCircuits_append_23e (cs1 cs2 : List (Nat × Nat)) :
    totalOddCircuits (cs1 ++ cs2) = totalOddCircuits cs1 + totalOddCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalOddCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalOddCircuits, ih, Nat.add_assoc]

private theorem collatz_oddSteps_add_23e (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem collatz_evenSteps_add_23e (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem rising_chain_embeds_23e (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
      unfold collatzStep; split <;> omega
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by
      unfold shortcutStep; split <;> omega
    have htwo : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, htwo, ih (shortcutStep x) hrest]
    rfl

private theorem falling_chain_embeds_23e (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have hone : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have hs1 : iterShortcut 1 y = shortcutStep y := by simp [iterShortcut]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, hone, ih (shortcutStep y) hrest, ← hs1, ← iterShortcut_add]

private theorem circuits_embed_it_23e (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  induction cs generalizing x with
  | nil => simp [totalCollatzPeriodCircuits, totalStepsCircuits, iterCollatz, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := rising_chain_embeds_23e a x hodd
    have hf := falling_chain_embeds_23e b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, hstep, ih (iterShortcut (a + b) x) hrest, ← iterShortcut_add]

private theorem iterShortcut_embeds_23e (k x : Nat) :
    ∃ s, iterCollatz s x = iterShortcut k x := by
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
    · have h1 : collatzStep x = x / 2 := by unfold collatzStep; split <;> omega
      have hs : shortcutStep x = x / 2 := by unfold shortcutStep; split <;> omega
      obtain ⟨s, hs_eq⟩ := ih (shortcutStep x)
      refine ⟨s + 1, ?_⟩
      rw [Nat.add_comm s 1, iterCollatz_add]
      simp only [iterCollatz, h1, ← hs]
      exact hs_eq
    · have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
      have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
      have hs : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; split <;> omega
      obtain ⟨s, hs_eq⟩ := ih (shortcutStep x)
      refine ⟨s + 2, ?_⟩
      rw [Nat.add_comm s 2, iterCollatz_add]
      simp only [iterCollatz, h1, h2, ← hs]
      exact hs_eq

private theorem iterShortcut_pos_23e (k x : Nat) (hx : 1 ≤ x) : 1 ≤ iterShortcut k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    apply ih
    unfold shortcutStep
    split <;> omega

private theorem totalCollatzPeriod_pos_23e (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, _, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem min_index_below_23e (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∃ j, j < n ∧ ∀ i, i < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0, by omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      rw [this]
      exact Nat.le_refl _
    | succ n' =>
      obtain ⟨j, hj_lt, hj_min⟩ := ih (by omega)
      rcases Nat.lt_or_ge (f (n' + 1)) (f j) with hnew | hold
      · refine ⟨n' + 1, by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact Nat.le_trans (Nat.le_of_lt hnew) (hj_min i hi_lt)
        · have : i = n' + 1 := by omega
          rw [this]
          exact Nat.le_refl _
      · refine ⟨j, by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact hj_min i hi_lt
        · have : i = n' + 1 := by omega
          rw [this]
          exact hold

private theorem allStartsGe_iff_forall_idx_23e (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      AllStartsGe X cs x ↔
        ∀ i, i < cs.length → X ≤ iterShortcut (totalStepsCircuits (cs.take i)) x := by
  intro cs
  induction cs with
  | nil => intro x; simp [AllStartsGe]
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    constructor
    · intro h i hi
      obtain ⟨hge0, hrest⟩ := h
      cases i with
      | zero => simp only [List.take, totalStepsCircuits, iterShortcut]; exact hge0
      | succ i' =>
        rw [List.take, totalStepsCircuits, iterShortcut_add]
        exact (ih (iterShortcut (a + b) x)).mp hrest i' (by simp at hi; omega)
    · intro hall
      refine ⟨by
        have h0 := hall 0 (by simp)
        simp only [List.take, totalStepsCircuits, iterShortcut] at h0
        exact h0, ?_⟩
      rw [ih (iterShortcut (a + b) x)]
      intro i' hi'
      have hsub := hall (i' + 1) (by simp; omega)
      rw [List.take, totalStepsCircuits, iterShortcut_add] at hsub
      exact hsub

private theorem take_take_le_23e {α : Type} (i j : Nat) (xs : List α) (h : i ≤ j) :
    (xs.take j).take i = xs.take i := by
  induction i generalizing j xs with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => simp
      | cons x xs => simp only [List.take_succ_cons, ih j xs (by omega)]

private theorem take_drop_append_23e {α : Type} (j i : Nat) (xs : List α) :
    ((xs.drop j) ++ (xs.take j)).take i =
      if i < (xs.drop j).length then (xs.drop j).take i
      else (xs.drop j) ++ (xs.take j).take (i - (xs.drop j).length) := by
  by_cases hi : i < (xs.drop j).length
  · simp only [hi, ↓reduceIte]
    exact List.take_append_of_le_length (Nat.le_of_lt hi)
  · simp only [hi, ↓reduceIte]
    rw [List.take_append, List.take_of_length_le (by omega)]

private theorem take_drop_eq_slice_23e {α : Type} (j i : Nat) (xs : List α) (h : j + i ≤ xs.length) :
    xs.take j ++ (xs.drop j).take i = xs.take (j + i) := by
  induction j generalizing i xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hji : j + 1 + i = (j + i) + 1 := by omega
      rw [hji, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          ih i xs (by simp at h; omega)]

private theorem rotate_circuits_with_bridge_23e (cs : List (Nat × Nat)) (x₀ : Nat)
    (hnonempty : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    ∃ (x_min : Nat) (cs' cs2 : List (Nat × Nat)),
      cs' ≠ [] ∧
      cs'.length = cs.length ∧
      cs2.length ≤ cs.length ∧
      1 ≤ x_min ∧
      ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) ∧
      ValidCircuits cs' x_min ∧
      ValidCircuits cs2 x_min ∧
      iterShortcut (totalStepsCircuits cs') x_min = x_min ∧
      iterShortcut (totalStepsCircuits cs2) x_min = x₀ ∧
      totalOddCircuits cs' = totalOddCircuits cs ∧
      totalStepsCircuits cs' = totalStepsCircuits cs ∧
      AllStartsGe x_min cs' x_min := by
  have hm_pos : 1 ≤ cs.length := by cases cs with | nil => contradiction | cons _ _ => simp
  let startAt := fun i => iterShortcut (totalStepsCircuits (cs.take i)) x₀
  obtain ⟨j, hj_lt, hj_min⟩ := min_index_below_23e startAt cs.length hm_pos
  let cs1 := cs.take j
  let cs2 := cs.drop j
  let cs' := cs2 ++ cs1
  let x_min := startAt j
  have hsplit_cs : cs1 ++ cs2 = cs := List.take_append_drop j cs
  have hv_split : ValidCircuits cs1 x₀ ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x₀) := by
    rw [← hsplit_cs] at hv
    exact (validCircuits_append_23e cs1 cs2 x₀).mp hv
  have hlen_cs2 : cs2.length = cs.length - j := List.length_drop
  have hlen_cs1 : cs1.length = j := List.length_take_of_le (by omega)
  have hne_cs' : cs' ≠ [] := by
    intro h0
    have : (cs2 ++ cs1).length = 0 := by change cs'.length = 0; rw [h0]; rfl
    rw [List.length_append] at this
    omega
  have hlen_cs' : cs'.length = cs.length := by
    dsimp [cs']; rw [List.length_append, hlen_cs2, hlen_cs1]; omega
  have hsteps_cs' : totalStepsCircuits cs' = totalStepsCircuits cs := by
    dsimp [cs']
    rw [totalStepsCircuits_append_23e, Nat.add_comm, ← totalStepsCircuits_append_23e, hsplit_cs]
  have hodd_cs' : totalOddCircuits cs' = totalOddCircuits cs := by
    dsimp [cs']
    rw [totalOddCircuits_append_23e, Nat.add_comm, ← totalOddCircuits_append_23e, hsplit_cs]
  have hcyc_xmin : iterShortcut (totalStepsCircuits cs') x_min = x_min := by
    dsimp only [x_min, startAt]
    rw [hsteps_cs', ← iterShortcut_add, Nat.add_comm (totalStepsCircuits (List.take j cs)),
        iterShortcut_add, hcyc]
  have hcyc_cs2_back : iterShortcut (totalStepsCircuits cs2) x_min = x₀ := by
    dsimp [x_min]
    rw [← iterShortcut_add, ← totalStepsCircuits_append_23e, hsplit_cs, hcyc]
  have hv_cs' : ValidCircuits cs' x_min := by
    dsimp [cs']
    rw [validCircuits_append_23e, hcyc_cs2_back]
    exact ⟨hv_split.2, hv_split.1⟩
  have hx_pos : 1 ≤ x_min := iterShortcut_pos_23e (totalStepsCircuits cs1) x₀ hx₀
  have hx_nontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) := by
    intro htriv
    have hreach_min : CollatzReachesOne x_min := by
      rcases htriv with hm1 | hm2 | hm4
      · exact ⟨0, by rw [hm1]; rfl⟩
      · exact ⟨1, by rw [hm2]; rfl⟩
      · exact ⟨2, by rw [hm4]; rfl⟩
    obtain ⟨w, hw⟩ := hreach_min
    obtain ⟨w0, hw0⟩ := iterShortcut_embeds_23e (totalStepsCircuits cs1) x₀
    have hreach_x0 : CollatzReachesOne x₀ := ⟨w0 + w, by rw [iterCollatz_add, hw0]; exact hw⟩
    have hcol_p : iterCollatz (totalCollatzPeriodCircuits cs) x₀ = x₀ := by
      rw [circuits_embed_it_23e cs x₀ hv, hcyc]
    have hp_pos := totalCollatzPeriod_pos_23e cs x₀ hnonempty hv
    exact hnontriv (periodic_reaches_one_in_trivial_cycle x₀ (totalCollatzPeriodCircuits cs)
      hp_pos hcol_p hreach_x0)
  have hge_cs' : AllStartsGe x_min cs' x_min := by
    rw [allStartsGe_iff_forall_idx_23e]
    intro i hi
    rw [hlen_cs'] at hi
    dsimp only [cs']
    rw [take_drop_append_23e j i cs]
    by_cases hdi : i < (cs.drop j).length
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [← iterShortcut_add, ← totalStepsCircuits_append_23e]
      change startAt j ≤ iterShortcut (totalStepsCircuits (cs.take j ++ (cs.drop j).take i)) x₀
      rw [take_drop_eq_slice_23e j i cs (by rw [List.length_drop] at hdi; omega)]
      exact hj_min (j + i) (by rw [List.length_drop] at hdi; omega)
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [totalStepsCircuits_append_23e, iterShortcut_add]
      have hback :
          iterShortcut (totalStepsCircuits (cs.drop j))
            (iterShortcut (totalStepsCircuits (cs.take j)) x₀) = x₀ := by
        rw [← iterShortcut_add, ← totalStepsCircuits_append_23e, List.take_append_drop, hcyc]
      have hsub_lt : i - (cs.drop j).length < j := by rw [List.length_drop] at hdi ⊢; omega
      rw [hback, take_take_le_23e _ j cs (Nat.le_of_lt hsub_lt)]
      exact hj_min (i - (cs.drop j).length) (Nat.lt_trans hsub_lt hj_lt)
  exact ⟨x_min, cs', cs2, hne_cs', hlen_cs', by omega, hx_pos, hx_nontriv, hv_cs',
    hv_split.2, hcyc_xmin, hcyc_cs2_back, hodd_cs', hsteps_cs', hge_cs'⟩

private theorem one_circuit_quad_step_23e (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    iterShortcut (a + b) x + 1 ≤ (x + 1) ^ 2 := by
  have h3 := (one_circuit_linear_three_halves a b x ha hb hodd heven).2.2
  have h1 : (iterShortcut (a + b) x + 1) ^ 17 ≤ ((x + 1) ^ 2) ^ 17 := by
    have h27_34 : (27 : Nat) ≤ 34 := by decide
    have hx_le := pow_le_pow_exp_23e (by omega : 1 ≤ x + 1) h27_34
    rw [← Nat.pow_mul]
    exact Nat.le_trans h3 hx_le
  exact pow_le_cancel_left_23e (by omega : 1 ≤ 17) h1

private theorem valid_chain_quad_bound_23e :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      iterShortcut (totalStepsCircuits cs) x + 1 ≤ (x + 1) ^ (2 ^ cs.length) := by
  intro cs
  induction cs with
  | nil => intro x _; simp [totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hs1 := one_circuit_quad_step_23e a b x ha hb hodd heven
    have ih' := ih (iterShortcut (a + b) x) hrest
    have hpow := Nat.le_trans ih' (pow_le_pow_left_23e hs1)
    simp only [totalStepsCircuits, List.length_cons]
    rw [← iterShortcut_add (a + b) (totalStepsCircuits rest) x,
      ← Nat.pow_mul, Nat.mul_comm 2 (2 ^ rest.length), ← Nat.pow_succ] at hpow
    exact hpow

private theorem bitLen_zero_23e : bitLen 0 = 0 := by rw [bitLen]; rfl

private theorem bitLen_succ_23e (z : Nat) (hz : z ≠ 0) :
    bitLen z = bitLen (z / 2) + 1 := by
  rw [bitLen]; simp only [hz, ↓reduceDIte]

private theorem bitLen_lt_of_lt_pow2_23e {n k : Nat} (h : n < 2 ^ k) : bitLen n ≤ k := by
  refine Nat.strongRecOn (motive := fun k => ∀ n, n < 2 ^ k → bitLen n ≤ k) k ?_ n h
  intro k ih n hn
  cases k with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; rw [bitLen_zero_23e]; exact Nat.le_refl _
  | succ k' =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [bitLen_zero_23e]; exact Nat.zero_le _
    · rw [bitLen_succ_23e n (by omega)]
      rw [Nat.pow_succ] at hn
      have ih' := ih k' (by omega) (n / 2) (by omega)
      omega

private theorem baker_poly_lt_pow2_23e (k : Nat) (hk : 1 ≤ k) :
    21 * k + 150 < 2 ^ (k + 14) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have ih' := ih (by omega)
      have hexp : (k' + 1 + 1) + 14 = (k' + 1 + 14) + 1 := by omega
      have hbig : 21 < 2 ^ (k' + 1 + 14) := by
        have hp := pow_le_pow_exp_23e (by omega : 1 ≤ 2) (by omega : 15 ≤ k' + 1 + 14)
        have h15 : (2 : Nat) ^ 15 = 32768 := rfl
        omega
      rw [hexp, Nat.pow_succ, Nat.mul_two]
      have h1 : 21 * (k' + 1 + 1) + 150 = (21 * (k' + 1) + 150) + 21 := by omega
      rw [h1]
      exact Nat.add_lt_add ih' hbig

/-- Conditional All-`m` EffectiveBaker23 Finiteness Theorem:
    assuming `EffectiveBaker23`, for **EVERY** circuit count `m ≥ 1` (without any `m ≤ 68` cap),
    any nontrivial `m`-circuit cycle `(cs, x₀)` obeys computable effective finiteness ceilings:
    * `totalOddCircuits cs < 2 ^ (2 * cs.length + 14)`,
    * `totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 14)`, and
    * `x₀ < 2 ^ (2 ^ cs.length * (21 * cs.length + 26217))`. -/
theorem baker_implies_finiteness_for_every_m (hbaker : EffectiveBaker23)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 14) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 14) ∧
    x₀ < 2 ^ (2 ^ cs.length * (21 * cs.length + 26217)) := by
  let m := cs.length
  have hm_pos : 1 ≤ m := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp [m]
  obtain ⟨x_min, cs', cs2, hne', hlen', hcs2_le, hx_min_pos, hx_min_nontriv, hv',
      hv2, hcyc', hback, hodd', hsteps', hge'⟩ :=
    rotate_circuits_with_bridge_23e cs x₀ hne hx₀ hv hcyc hnontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_23e cs' x_min hv', hcyc']
  have hp_pos' := totalCollatzPeriod_pos_23e cs' x_min hne' hv'
  have hx_min_2m : 2097153 ≤ x_min :=
    nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  let A := totalOddCircuits cs'
  let S := totalStepsCircuits cs'
  have hA_eq : A = totalOddCircuits cs := hodd'
  have hS_eq : S = totalStepsCircuits cs := hsteps'
  have h13101_lt : 13101 < 2 ^ (2 * m + 14) := by
    have h14 : (13101 : Nat) < 2 ^ 14 := by decide
    exact Nat.lt_of_lt_of_le h14 (pow_le_pow_exp_23e (by omega) (by omega))
  have hA_bd : A < 2 ^ (2 * m + 14) := by
    rcases Nat.lt_or_ge A 13101 with hlt | hA_13101
    · exact Nat.lt_trans hlt h13101_lt
    · rcases Nat.lt_or_ge x_min m with hxm_lt | hxm_ge
      · have hsum := m_circuit_odd_sum_bound cs' x_min hv'
        have hx1_le : x_min + 1 ≤ 2 ^ m :=
          Nat.le_trans hxm_lt (Nat.le_of_lt (two_mul_le_pow2_23e m hm_pos))
        have hpow_le : 2 ^ A ≤ 2 ^ (m * 2 ^ m) := by
          have hexp_le : 2 ^ cs'.length - 1 ≤ 2 ^ m := by
            have h2len : 2 ^ cs'.length ≤ 2 ^ m := pow_le_pow_exp_23e (by omega) (by omega)
            omega
          calc
            2 ^ A ≤ (x_min + 1) ^ (2 ^ cs'.length - 1) := hsum
            _ ≤ (2 ^ m) ^ (2 ^ cs'.length - 1) := pow_le_pow_left_23e hx1_le
            _ ≤ (2 ^ m) ^ (2 ^ m) := pow_le_pow_exp_23e (one_le_pow_pos 2 m (by omega)) hexp_le
            _ = 2 ^ (m * 2 ^ m) := (Nat.pow_mul 2 m (2 ^ m)).symm
        have hA_le_mul : A ≤ m * 2 ^ m := by
          rcases Nat.lt_or_ge (m * 2 ^ m) A with hgt | hok
          · exact absurd hpow_le (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by omega : 1 < 2) hgt))
          · exact hok
        have hm_lt_2m : m < 2 ^ m := two_mul_le_pow2_23e m hm_pos
        have hmul_lt : m * 2 ^ m < 2 ^ (2 * m + 14) := by
          calc
            m * 2 ^ m < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hm_lt_2m (one_le_pow_pos 2 m (by omega))
            _ = 2 ^ (m + m) := (Nat.pow_add 2 m m).symm
            _ ≤ 2 ^ (2 * m + 14) := pow_le_pow_exp_23e (by omega) (by omega)
        exact Nat.lt_of_le_of_lt hA_le_mul hmul_lt
      · obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hbk := hbaker A S hA_13101 hratio
        have hmul := Nat.mul_le_mul_right cs'.length hbk
        rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ S - 3 ^ A)] at hmul
        have hcomb := Nat.le_trans hdiff hmul
        have hdiff_pos : 0 < 2 ^ S - 3 ^ A := by dsimp only [A, S]; exact Nat.sub_pos_of_lt hratio
        have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
        rw [hlen'] at hcancel
        have hApow_lt : A ^ 10 < 2 ^ (10 * bitLen A) := by
          have hltA := lt_two_pow_bitLen A
          have hp := pow_lt_pow_base_23e hltA (by decide : 1 ≤ 10)
          rw [← Nat.pow_mul, Nat.mul_comm (bitLen A) 10] at hp
          exact hp
        have hx_le : x_min + 1 ≤ m * 2 ^ (10 * bitLen A) := by
          have hx_sub : x_min + 1 ≤ m * (A ^ 10 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; dsimp only [m]; exact Nat.sub_le_iff_le_add.mp hcancel
          exact Nat.le_trans hx_sub (Nat.mul_le_mul_left m (Nat.succ_le_of_lt hApow_lt))
        have hm_2m := two_mul_le_pow2_23e m hm_pos
        have hxm_lt : x_min + 1 < 2 ^ (m + 10 * bitLen A) := by
          calc
            x_min + 1 ≤ m * 2 ^ (10 * bitLen A) := hx_le
            _ < 2 ^ m * 2 ^ (10 * bitLen A) :=
                  Nat.mul_lt_mul_of_pos_right hm_2m (one_le_pow_pos 2 _ (by omega))
            _ = 2 ^ (m + 10 * bitLen A) := (Nat.pow_add 2 m _).symm
        have hsum := m_circuit_odd_sum_bound cs' x_min hv'
        have hpow_2a : 2 ^ A < 2 ^ (2 ^ m * (m + 10 * bitLen A)) := by
          have h2ge_pos : 1 ≤ 2 ^ cs'.length - 1 := by
            have h2ge : 2 ≤ 2 ^ cs'.length := by
              have hsp : cs'.length = 1 + (cs'.length - 1) := by omega
              rw [hsp, Nat.pow_add]; have hp := one_le_pow_pos 2 (cs'.length - 1) (by omega); omega
            omega
          have hps := pow_lt_pow_base_23e hxm_lt h2ge_pos
          have hsub_le : 2 ^ cs'.length - 1 ≤ 2 ^ m := by rw [hlen']; exact Nat.sub_le _ 1
          have hmono := pow_le_pow_exp_23e (one_le_pow_pos 2 (m + 10 * bitLen A) (by omega)) hsub_le
          have hfin := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hsum hps) hmono
          rw [← Nat.pow_mul, Nat.mul_comm (m + 10 * bitLen A) (2 ^ m)] at hfin
          exact hfin
        have hA_lt_prod : A < 2 ^ m * (m + 10 * bitLen A) := by
          rcases Nat.lt_or_ge A (2 ^ m * (m + 10 * bitLen A)) with hok | hbad
          · exact hok
          · exact absurd hpow_2a (Nat.not_lt_of_ge (pow_le_pow_exp_23e (by omega : 1 ≤ 2) hbad))
        rcases Nat.lt_or_ge A (2 ^ (2 * m + 14)) with hok | hge_pow
        · exact hok
        · exfalso
          have hb_ge : 2 * m + 15 ≤ bitLen A := by
            rcases Nat.lt_or_ge (bitLen A) (2 * m + 15) with hbl_lt | hbl_ge
            · have hp := lt_two_pow_bitLen A
              have h2bl : 2 ^ bitLen A ≤ 2 ^ (2 * m + 14) := pow_le_pow_exp_23e (by omega) (by omega)
              exact absurd (Nat.lt_of_lt_of_le hp h2bl) (Nat.not_lt_of_ge hge_pow)
            · exact hbl_ge
          let b := bitLen A
          let d := b - (2 * m + 15)
          have hb_eq : b = 2 * m + 15 + d := by dsimp [d]; omega
          have hpoly_lt := baker_poly_lt_pow2_23e (m + d) (by omega)
          have hb_mul : 2 ^ m * (m + 10 * b) < 2 ^ (b - 1) := by
            have hexp : b - 1 = m + ((m + d) + 14) := by omega
            have hpoly' : m + 10 * b ≤ 21 * (m + d) + 150 := by omega
            have hstep : m + 10 * b < 2 ^ ((m + d) + 14) := Nat.lt_of_le_of_lt hpoly' hpoly_lt
            have hmul2 := Nat.mul_lt_mul_of_pos_left hstep (one_le_pow_pos 2 m (by omega))
            rw [← Nat.pow_add, ← hexp] at hmul2
            exact hmul2
          have h2bl_le : 2 ^ (b - 1) ≤ A := by
            have hp_lt := lt_two_pow_bitLen A
            -- Wait: use exact bitLen_succ? Simpler: 2^(b-1) <= A holds whenever A != 0; use Nat.lt_or_ge A (2^(b-1)):
            -- No, if A < 2^(b-1), then bitLen A <= b-1 contradicting hb_eq!
            rcases Nat.lt_or_ge A (2 ^ (b - 1)) with hlt | hle
            · exfalso
              have := bitLen_lt_of_lt_pow2_23e hlt
              change b ≤ b - 1 at this
              omega
            · exact hle
          exact absurd (Nat.lt_trans hA_lt_prod hb_mul) (Nat.not_lt_of_ge h2bl_le)
  have hA_pos : 1 ≤ A := by
    cases cs' with
    | nil => exact absurd rfl hne'
    | cons ab _ => rcases ab with ⟨a, b⟩; obtain ⟨ha, _⟩ := hv'; simp only [A, totalOddCircuits]; omega
  have hs_le : 2 ^ S * 500001 ^ m ≤ 3 ^ A * 500002 ^ m := by
    have h_bad := simons_de_weger_m_circuit_sandwich cs' x_min hne' hx_min_pos hv' hcyc' hx_min_nontriv
    have hchain := h_bad.2
    dsimp only [A, S, m]
    rw [← hlen']
    exact hchain
  have hS_bd : S < m + 2 * 2 ^ (2 * m + 14) := by
    have h3_lt_4 : 3 ^ A < 4 ^ A := pow_lt_pow_base_23e (by omega) hA_pos
    have h4_eq : 4 ^ A = 2 ^ (2 * A) := by have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_mul]
    have hx_pow : 500002 ^ m ≤ (2 * 500001) ^ m := pow_le_pow_left_23e (by decide : 500002 ≤ 2 * 500001)
    rw [Nat.mul_pow] at hx_pow
    have hxm_pos : 0 < 500001 ^ m := one_le_pow_pos 500001 m (by omega)
    have hcomb : 2 ^ S * 500001 ^ m < 2 ^ (2 * A + m) * 500001 ^ m := by
      calc
        2 ^ S * 500001 ^ m ≤ 3 ^ A * 500002 ^ m := hs_le
        _ ≤ 3 ^ A * (2 ^ m * 500001 ^ m) := Nat.mul_le_mul_left _ hx_pow
        _ < 4 ^ A * (2 ^ m * 500001 ^ m) :=
              Nat.mul_lt_mul_of_pos_right h3_lt_4
                (Nat.mul_pos (one_le_pow_pos 2 m (by omega)) hxm_pos)
        _ = (2 ^ (2 * A) * 2 ^ m) * 500001 ^ m := by rw [h4_eq, Nat.mul_assoc]
        _ = 2 ^ (2 * A + m) * 500001 ^ m := by rw [← Nat.pow_add]
    have hlt_pow : 2 ^ S < 2 ^ (2 * A + m) := Nat.lt_of_mul_lt_mul_right hcomb
    have hS_lt : S < 2 * A + m := by
      rcases Nat.lt_or_ge S (2 * A + m) with hok | hbad
      · exact hok
      · exact absurd hlt_pow (Nat.not_lt_of_ge (pow_le_pow_exp_23e (by omega : 1 ≤ 2) hbad))
    omega
  have hxmin_lt_fin : x_min + 1 < 2 ^ (21 * m + 26217) := by
    have hbl_A : bitLen A ≤ 2 * m + 14 := bitLen_lt_of_lt_pow2_23e hA_bd
    rcases Nat.lt_or_ge x_min m with hxm_lt | hxm_ge
    · have hm_2m : m + 1 ≤ 2 ^ (m + 1) := by
        have := two_mul_le_pow2_23e (m + 1) (by omega)
        omega
      have hpow : 2 ^ (m + 1) < 2 ^ (21 * m + 26217) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      omega
    · rcases Nat.lt_or_ge A 13101 with hlt13 | hA_13101
      · obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hdiff_pos : 1 ≤ 2 ^ S - 3 ^ A := by dsimp only [A, S]; exact Nat.sub_pos_of_lt hratio
        have hx_le : x_min + 1 - cs'.length ≤ 3 ^ A * cs'.length := by
          have hm1 : 1 * (x_min + 1 - cs'.length) ≤ (2 ^ S - 3 ^ A) * (x_min + 1 - cs'.length) :=
            Nat.mul_le_mul_right _ hdiff_pos
          rw [Nat.one_mul] at hm1
          exact Nat.le_trans hm1 hdiff
        let cap13 : Nat := 13101
        have h1_2 : (1 : Nat) ≤ 2 := by omega
        have h3_lt : 3 ^ A + 1 ≤ 2 ^ (2 * cap13) := by
          have h3a : 3 ^ A < 2 ^ (2 * A) := by
            have hlt := pow_lt_pow_base_23e (by omega : 3 < 4) hA_pos
            have h4 : (4 : Nat) = 2 ^ 2 := rfl
            rw [h4, ← Nat.pow_mul] at hlt
            exact hlt
          have h2a := pow_le_pow_exp_23e h1_2 (by dsimp [cap13]; omega : 2 * A ≤ 2 * cap13)
          exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h3a h2a)
        have hm2 := two_mul_le_pow2_23e m hm_pos
        have hsum_le : x_min + 1 ≤ m * (3 ^ A + 1) := by
          rw [hlen'] at hx_le
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (3 ^ A)]
          dsimp only [m]
          exact Nat.sub_le_iff_le_add.mp hx_le
        have hpow_tot : x_min + 1 < 2 ^ (m + 2 * cap13) := by
          calc
            x_min + 1 ≤ m * (3 ^ A + 1) := hsum_le
            _ ≤ m * 2 ^ (2 * cap13) := Nat.mul_le_mul_left m h3_lt
            _ < 2 ^ m * 2 ^ (2 * cap13) := Nat.mul_lt_mul_of_pos_right hm2 (one_le_pow_pos 2 _ h1_2)
            _ = 2 ^ (m + 2 * cap13) := (Nat.pow_add 2 m _).symm
        exact Nat.lt_of_lt_of_le hpow_tot (pow_le_pow_exp_23e h1_2 (by dsimp [cap13]; omega))
      · obtain ⟨hratio, _, _, hdiff⟩ :=
          m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by rw [hlen']; exact hxm_ge)
            hx_min_pos hge' hv' hcyc' hx_min_nontriv
        have hbk := hbaker A S hA_13101 hratio
        have hmul := Nat.mul_le_mul_right cs'.length hbk
        rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ S - 3 ^ A)] at hmul
        have hcomb := Nat.le_trans hdiff hmul
        have hdiff_pos : 0 < 2 ^ S - 3 ^ A := by dsimp only [A, S]; exact Nat.sub_pos_of_lt hratio
        have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
        rw [hlen'] at hcancel
        have hApow_lt : A ^ 10 < 2 ^ (10 * bitLen A) := by
          have hltA := lt_two_pow_bitLen A
          have hp := pow_lt_pow_base_23e hltA (by decide : 1 ≤ 10)
          rw [← Nat.pow_mul, Nat.mul_comm (bitLen A) 10] at hp
          exact hp
        have hx_le : x_min + 1 ≤ m * 2 ^ (10 * bitLen A) := by
          have hx_sub : x_min + 1 ≤ m * (A ^ 10 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; dsimp only [m]; exact Nat.sub_le_iff_le_add.mp hcancel
          exact Nat.le_trans hx_sub (Nat.mul_le_mul_left m (Nat.succ_le_of_lt hApow_lt))
        have hm_2m := two_mul_le_pow2_23e m hm_pos
        have hxm_lt : x_min + 1 < 2 ^ (m + 10 * bitLen A) := by
          calc
            x_min + 1 ≤ m * 2 ^ (10 * bitLen A) := hx_le
            _ < 2 ^ m * 2 ^ (10 * bitLen A) :=
                  Nat.mul_lt_mul_of_pos_right hm_2m (one_le_pow_pos 2 _ (by omega))
            _ = 2 ^ (m + 10 * bitLen A) := (Nat.pow_add 2 m _).symm
        exact Nat.lt_of_lt_of_le hxm_lt (pow_le_pow_exp_23e (by omega : 1 ≤ 2) (by omega))
  have hx0_bd : x₀ < 2 ^ (2 ^ m * (21 * m + 26217)) := by
    have hq := valid_chain_quad_bound_23e cs2 x_min hv2
    rw [hback] at hq
    have hq_exp : (x_min + 1) ^ (2 ^ cs2.length) <
        (2 ^ (21 * m + 26217)) ^ (2 ^ cs2.length) :=
      pow_lt_pow_base_23e hxmin_lt_fin (one_le_pow_pos 2 cs2.length (by omega))
    have hmono : (2 ^ (21 * m + 26217)) ^ (2 ^ cs2.length) ≤
        (2 ^ (21 * m + 26217)) ^ (2 ^ m) :=
      pow_le_pow_exp_23e (one_le_pow_pos 2 _ (by omega)) (pow_le_pow_exp_23e (by omega) hcs2_le)
    have hfin := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq hq_exp) hmono
    rw [← Nat.pow_mul, Nat.mul_comm (21 * m + 26217) (2 ^ m)] at hfin
    exact Nat.lt_of_le_of_lt (Nat.le_add_right x₀ 1) hfin
  rw [← hA_eq, ← hS_eq]
  exact ⟨hA_bd, hS_bd, hx0_bd⟩

private theorem iterSyracuse_pos_23e (o x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse o x := by
  induction o generalizing x with
  | zero => exact hx
  | succ k ihk => exact ihk (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem syracuse_le_sumPopcount_23e (o x : Nat) (hx : 1 ≤ x) :
    o ≤ sumPopcountSyracuse o x := by
  induction o with
  | zero => exact Nat.zero_le 0
  | succ o ih =>
    have hpos : 1 ≤ iterSyracuse o x := iterSyracuse_pos_23e o x hx
    have hpop : 1 ≤ popcount (iterSyracuse o x) := by
      refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 1 ≤ popcount z) (iterSyracuse o x) ?_ hpos
      intro z ihz hz
      rw [popcount_step z (by omega)]
      rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
      · have := ihz (z / 2) (by omega) (by omega)
        omega
      · omega
    simp only [sumPopcountSyracuse, sumBelow] at ih ⊢
    omega

/-- Centillion-Scale Cycle-Averaged Run & Carry Floor (`m ≤ 18` Circuits):
    upgrades `m_le_18_cycle_runs_and_carries_googol_floor` via
    `simons_de_weger_18_circuits_centillion_bound` to at least:
    * **`1.118 × 10³⁰³`** contiguous binary `1`-runs;
    * **`3.824 × 10³⁰³`** combined `×3`/halving carry-valuation steps. -/
theorem m_le_18_cycle_runs_and_carries_centillion_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      1118494469136140682632093052974997364835657397907926423140202940326657494009678399134514798553974700099892278795550212192880831237202572784399268577295645966658575858784747033828798787968226156499449024166529413208361256084499960020075314295535244959804433676492571849615833994428006336936884999904320890 ≤
        sumOnesRuns (oddSteps p n) x ∧
      3824158467740532411055742314798834177972813211356149467291696428366206856125635657709266534901764398799117559892241085389541145361129619031493643207720331968267110262683068264761702796909359352555956817844432183977173446252917601096915599005300451919125698688265091413853622654471075650709658225893950598 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hx_odd, hx_pos, hscyc, _, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_23e (oddSteps p n) x hx_pos
  have h665_runs :
      665 * 1118494469136140682632093052974997364835657397907926423140202940326657494009678399134514798553974700099892278795550212192880831237202572784399268577295645966658575858784747033828798787968226156499449024166529413208361256084499960020075314295535244959804433676492571849615833994428006336936884999904320889 <
        665 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        665 * 1118494469136140682632093052974997364835657397907926423140202940326657494009678399134514798553974700099892278795550212192880831237202572784399268577295645966658575858784747033828798787968226156499449024166529413208361256084499960020075314295535244959804433676492571849615833994428006336936884999904320889 <
          389 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm :
        389 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 ≤
          389 * oddSteps p n + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 389 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494469136140682632093052974997364835657397907926423140202940326657494009678399134514798553974700099892278795550212192880831237202572784399268577295645966658575858784747033828798787968226156499449024166529413208361256084499960020075314295535244959804433676492571849615833994428006336936884999904320890 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h665_runs
  have h2o : 2 * oddSteps p n ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    clear hA_c h665_runs hruns_lo hruns
    omega
  have h2A :
      3824158467740532411055742314798834177972813211356149467291696428366206856125635657709266534901764398799117559892241085389541145361129619031493643207720331968267110262683068264761702796909359352555956817844432183977173446252917601096915599005300451919125698688265091413853622654471075650709658225893950598 =
        2 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 := by
    decide
  have hcar_lo :
      3824158467740532411055742314798834177972813211356149467291696428366206856125635657709266534901764398799117559892241085389541145361129619031493643207720331968267110262683068264761702796909359352555956817844432183977173446252917601096915599005300451919125698688265091413853622654471075650709658225893950598 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    rw [h2A]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hA_c) h2o
  exact ⟨x, hx_odd, hx_pos, hscyc, hruns_lo, hcar_lo⟩

/-- Master Phase 23 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase22_cycle_obstructions` across all Phase 23 tracks:
    1. Every iterate obeys **`16,777,217 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**,
       **`val2 (collatzDrift p (T^j(n))) = val2 (T^j(n))`**, and **`3 ∤ oddPart (collatzDrift p (T^j(n)))`**;
    2. Global period **`31,733 ≤ p`** (`12,276 ≤ oddSteps p n ∧ 19,457 ≤ evenSteps p n`),
       Hamming weight **`10 ≤ popcount`**;
    3. Upgraded Phase 23 `864,000,000` `m = 18` minimum-vertex obstruction (`nontrivial_18_circuit_min_vertex_ge_864m`)
       and `2240`-bit `c[581]` Centillion `m ≤ 18` period bound:
       * `m ≤ 1,037 ⇒ p ≥ 40,328`
       * `m ≤ 305   ⇒ p ≥ 122,703`
       * `m ≤ 183   ⇒ p ≥ 205,078`
       * `m ≤ 61    ⇒ p ≥ 492,531`
       * `m ≤ 18    ⇒ p ≥ 4.942653 × 10³⁰³` (`P_cent`, 304 digits). -/
theorem master_phase23_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 16777217 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      oddPart (collatzDrift p (iterCollatz j n)) % 3 ≠ 0) ∧
    (12276 ≤ oddSteps p n ∧ 19457 ≤ evenSteps p n ∧ 31733 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 1037 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 305 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 183 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 61 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
        totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 →
      ValidCircuits cs n → iterShortcut (totalStepsCircuits cs) n = n →
      ∃ x_min cs',
        cs' ≠ [] ∧ cs'.length = cs.length ∧ 1 ≤ x_min ∧
        ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) ∧
        ValidCircuits cs' x_min ∧ iterShortcut (totalStepsCircuits cs') x_min = x_min ∧
        totalOddCircuits cs' = totalOddCircuits cs ∧
        864000000 ≤ x_min + 1) := by
  have hm22 := master_phase22_cycle_obstructions n p hn hp hcyc hnontriv
  refine ⟨hm22.1, hm22.2.1, hm22.2.2.1, hm22.2.2.2.1, hm22.2.2.2.2.1, hm22.2.2.2.2.2.1,
    hm22.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_18_circuits_centillion_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm18 hv hsc
    exact nontrivial_18_circuit_min_vertex_ge_864m cs n hne hm18 hn hv hsc hnontriv

end CollatzLean
