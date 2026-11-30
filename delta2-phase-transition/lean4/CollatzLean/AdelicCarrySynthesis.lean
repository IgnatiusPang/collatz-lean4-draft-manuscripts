import CollatzLean.AdelicCocycleHeight
import CollatzLean.AdelicRationalCycle
import CollatzLean.SuperConvergent29T

namespace CollatzLean

/-!
# Phase 19D: Adelic Shortcut Drift Rigidity, `8M` Carry-Avalanche Frontier, & Global Synthesis

Bridges the Phase 13D/17C `2`-adic compressed Bohm–Sontacchi formulation (`shortcutDrift`,
`two_adic_periodic_ofNat_iff_lorenz_integrality`), Phase 12A Kummer cycle-run bounds (`onesRuns`),
Phase 18D Arakelov multi-step carry-height laws (`syracuseCarrySum`, `carry_sum_gt_two_steps_drops_value`),
and Phase 19A–19C `2^23` / `29.9T` bounds:

1. **`shortcutDrift_mod_three_ne_zero` & `lorenz_denominator_coprime_six`:**
   Every nonempty compressed odd orbit has `3 ∤ shortcutDrift k n`, and every shrinking
   Lorenz denominator `2^p - 3^o` (`1 ≤ p`, `1 ≤ o`, `3^o < 2^p`) satisfies
   `(2^p - 3^o) % 2 = 1` and `(2^p - 3^o) % 3 ≠ 0`.
2. **`syracuse_cycle_runs_and_carries_8m_floor`:**
   Along every nontrivial Collatz cycle in `ℕ`, the rotated Syracuse orbit must accumulate
   at least **`6,014 ≤ sumOnesRuns (oddSteps p n) x`** contiguous `1`-bit blocks and
   **`20,562 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**.
3. **`UniformCarryAvalancheAbove` & `uniform_carry_avalanche_8m_implies_collatz`:**
   Reduces the unconditional global `CollatzConjecture` to exhibiting, for every odd `n > 2^23`,
   a `k`-step Syracuse window with `2 * k < syracuseCarrySum k n`.
4. **`master_phase19_cycle_obstructions`:**
   Synthesizes the Phase 19 unconditional cycle frontier (`n ≥ 8,388,609`, `3 ∤ T^j(n)`,
   `p ≥ 26,576`, `10 ≤ popcount`, `m ≤ 375 ⇒ p ≥ 40,328`, `m ≤ 91 ⇒ p ≥ 205,078`,
   `m ≤ 30 ⇒ p ≥ 492,531`, `m ≤ 17 ⇒ p ≥ 29,912,458,879,543`).
-/

private theorem three_pow_mod_three_zero_19d (e : Nat) (he : 1 ≤ e) : 3 ^ e % 3 = 0 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

private theorem two_pow_mod_three_ne_zero_19d : ∀ (e : Nat), 2 ^ e % 3 ≠ 0 := by
  intro e
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

private theorem shortcutOddSteps_zero_imp_drift_zero :
    ∀ (k n : Nat), shortcutOddSteps k n = 0 → shortcutDrift k n = 0 := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro n h0
    simp only [shortcutOddSteps] at h0
    simp only [shortcutDrift]
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have h01 : (0 : Nat) ≠ 1 := by decide
      simp only [hpar, h01, ↓reduceIte, Nat.zero_add] at h0
      simp only [hpar, ↓reduceIte]
      have hsub := ih (shortcutStep n) h0
      omega
    · simp only [hpar, ↓reduceIte] at h0
      omega

/-- Adelic `3`-Adic Rigidity for Compressed Shortcut Drift:
    once `k` shortcut steps include at least one odd step (`1 ≤ shortcutOddSteps k n`),
    the compressed Bohm–Sontacchi drift is never divisible by `3` (`shortcutDrift k n % 3 ≠ 0`). -/
theorem shortcutDrift_mod_three_ne_zero (k n : Nat) (hodd : 1 ≤ shortcutOddSteps k n) :
    shortcutDrift k n % 3 ≠ 0 := by
  induction k generalizing n with
  | zero =>
    simp only [shortcutOddSteps] at hodd
    omega
  | succ k ih =>
    simp only [shortcutOddSteps] at hodd
    simp only [shortcutDrift]
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have h01 : (0 : Nat) ≠ 1 := by decide
      simp only [hpar, h01, ↓reduceIte, Nat.zero_add] at hodd
      simp only [hpar, ↓reduceIte]
      have ih' := ih (shortcutStep n) hodd
      omega
    · have hne : ¬ (n % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte] at hodd
      simp only [hne, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (shortcutOddSteps k (shortcutStep n)) with hz | hpos
      · have hdr0 := shortcutOddSteps_zero_imp_drift_zero k (shortcutStep n) hz
        rw [hz, hdr0]
        decide
      · have h3 := three_pow_mod_three_zero_19d (shortcutOddSteps k (shortcutStep n)) hpos
        have ih' := ih (shortcutStep n) hpos
        omega

/-- Lorenz Denominator Coprimality to `6`:
    every nontrivial positive cycle denominator `2^p - 3^o` (`1 ≤ p`, `1 ≤ o`, `3^o < 2^p`)
    is coprime to `6`: `(2^p - 3^o) % 2 = 1` and `(2^p - 3^o) % 3 ≠ 0`. -/
theorem lorenz_denominator_coprime_six (p o : Nat) (hp : 1 ≤ p) (ho : 1 ≤ o)
    (hlt : 3 ^ o < 2 ^ p) :
    (2 ^ p - 3 ^ o) % 2 = 1 ∧ (2 ^ p - 3 ^ o) % 3 ≠ 0 := by
  have h2ev : 2 ^ p % 2 = 0 := by
    have hsp : p = (p - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]
    omega
  have h3odd : 3 ^ o % 2 = 1 := by
    induction o with
    | zero => omega
    | succ o' ih =>
      rcases Nat.eq_zero_or_pos o' with rfl | ho'
      · decide
      · have := ih ho'
        rw [Nat.pow_succ]
        omega
  have h3mod : 3 ^ o % 3 = 0 := three_pow_mod_three_zero_19d o ho
  have h2mod : 2 ^ p % 3 ≠ 0 := two_pow_mod_three_ne_zero_19d p
  omega

private theorem popcount_pos_of_pos_19d (x : Nat) (hx : 1 ≤ x) : 1 ≤ popcount x := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 1 ≤ popcount z) x ?_ hx
  intro z ih hz
  rw [popcount_step z (by omega)]
  rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
  · have hdz : 1 ≤ z / 2 := by omega
    have hlt : z / 2 < z := by omega
    have ih' := ih (z / 2) hlt hdz
    omega
  · omega

private theorem iterSyracuse_pos_19d (k x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    have hs := oddPart_pos (3 * x + 1) (by omega)
    exact ih (syracuseStep x) hs

private theorem syracuse_le_sumPopcount_19d (o x : Nat) (hx : 1 ≤ x) :
    o ≤ sumPopcountSyracuse o x := by
  induction o with
  | zero => exact Nat.zero_le 0
  | succ o ih =>
    have hp := popcount_pos_of_pos_19d (iterSyracuse o x) (iterSyracuse_pos_19d o x hx)
    simp only [sumPopcountSyracuse, sumBelow] at ih ⊢
    omega

/-- Cycle-Averaged Run & Carry Floor at `2^23`:
    around the odd Syracuse orbit of any nontrivial Collatz cycle `(n, p)`, the cycle must
    contain at least **`6,014`** contiguous binary `1`-runs (`6014 ≤ sumOnesRuns (oddSteps p n) x`)
    and at least **`20,562`** combined `×3`/halving carry-valuation steps
    (`20562 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`). -/
theorem syracuse_cycle_runs_and_carries_8m_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      6014 ≤ sumOnesRuns (oddSteps p n) x ∧
      20562 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨ho_ge, _, _⟩ := nontrivial_cycle_min_period_26576 n p hn hp hcyc hnontriv
  obtain ⟨x, hx_odd, hx_pos, hscyc, hval, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_19d (oddSteps p n) x hx_pos
  have h389 : 389 * 10281 + 1 ≤ 665 * sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.mul_le_mul_left 389 ho_ge
    omega
  exact ⟨x, hx_odd, hx_pos, hscyc, by omega, by omega⟩

/-- Uniform `2`-Adic Carry-Avalanche Hypothesis above threshold `M`:
    every odd `n > M` eventually hits a `k`-step Syracuse window (`k ≥ 1`) with strictly more
    than `2 * k` `+1`-carries (`2 * k < syracuseCarrySum k n`). -/
def UniformCarryAvalancheAbove (M : Nat) : Prop :=
  ∀ n, M < n → n % 2 = 1 → ∃ k, 1 ≤ k ∧ 2 * k < syracuseCarrySum k n

private theorem iterCollatz_val2_oddPart_19d (m : Nat) (hm : 1 ≤ m) :
    iterCollatz (val2 m) m = oddPart m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → iterCollatz (val2 z) z = oddPart z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · rename_i h
    have hstep : collatzStep z = z / 2 := by
      unfold collatzStep
      simp only [h.2, ↓reduceIte]
    have hd_pos : 1 ≤ z / 2 := by omega
    have hd_lt : z / 2 < z := by omega
    have ih' := ih (z / 2) hd_lt hd_pos
    change iterCollatz (val2 (z / 2) + 1) z = oddPart (z / 2)
    rw [Nat.add_comm (val2 (z / 2)) 1, iterCollatz_add]
    change iterCollatz (val2 (z / 2)) (collatzStep z) = oddPart (z / 2)
    rw [hstep]
    exact ih'
  · rfl

private theorem syracuseStep_embeds_collatz_19d (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d, 2 ≤ d ∧ iterCollatz d n = syracuseStep n := by
  have hev : (3 * n + 1) % 2 = 0 := by omega
  have hv_pos : 1 ≤ val2 (3 * n + 1) := by
    have hcond : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, hev⟩
    rw [val2]
    simp only [hcond, and_self, ↓reduceDIte]
    omega
  have hc1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep
    split <;> omega
  have hid := iterCollatz_val2_oddPart_19d (3 * n + 1) (by omega)
  refine ⟨1 + val2 (3 * n + 1), by omega, ?_⟩
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact hid

private theorem iterSyracuse_embeds_collatz_pos_19d :
    ∀ (k n : Nat), 1 ≤ k → 1 ≤ n → n % 2 = 1 →
      ∃ d, 2 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ h0 _ _; omega
  | succ k ih =>
    intro n _ hn hodd
    obtain ⟨d1, hd1, hid1⟩ := syracuseStep_embeds_collatz_19d n hn hodd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨d1, hd1, hid1⟩
    · have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
      have hs_odd : (syracuseStep n) % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
      obtain ⟨d2, hd2, hid2⟩ := ih (syracuseStep n) hk_pos hs_pos hs_odd
      refine ⟨d1 + d2, by omega, ?_⟩
      rw [iterCollatz_add, hid1]
      exact hid2

/-- Reduction of Global `CollatzConjecture` to Uniform `+1`-Carry Avalanches Above `2^23`:
    combining `carry_sum_gt_two_steps_drops_value` (`AdelicCocycleHeight.lean`) with
    `lyapunov_8m_implies_collatz` (`Sieve8MB.lean`), any uniform `+1`-carry avalanche
    above `8,388,608` proves the full global `CollatzConjecture` over `ℕ`. -/
theorem uniform_carry_avalanche_8m_implies_collatz (h : UniformCarryAvalancheAbove 8388608) :
    CollatzConjecture := by
  refine lyapunov_8m_implies_collatz ?_
  classical
  let K : Nat → Nat := fun n =>
    if hn : 8388608 < n ∧ n % 2 = 1 then
      let k := Classical.choose (h n hn.1 hn.2)
      Classical.choose (iterSyracuse_embeds_collatz_pos_19d k n
        (Classical.choose_spec (h n hn.1 hn.2)).1 (by omega) hn.2)
    else 1
  refine ⟨fun x => x, K, ?_⟩
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · have hk_eq : K n = 1 := by
      dsimp [K]
      split
      · rename_i hbad
        omega
      · rfl
    rw [hk_eq]
    exact ⟨Nat.le_refl 1, even_drops_in_one n (by omega) hpar⟩
  · have hcond : 8388608 < n ∧ n % 2 = 1 := ⟨hn, hpar⟩
    let k := Classical.choose (h n hn hpar)
    have hk_spec := Classical.choose_spec (h n hn hpar)
    have hemb := iterSyracuse_embeds_collatz_pos_19d k n hk_spec.1 (by omega) hpar
    have hd_spec := Classical.choose_spec hemb
    have hk_eq : K n = Classical.choose hemb := by
      dsimp [K]
      simp only [hcond, and_self, ↓reduceDIte]
    rw [hk_eq, hd_spec.2]
    have hdrop := carry_sum_gt_two_steps_drops_value k n (by omega) hpar hk_spec.2
    exact ⟨by omega, hdrop⟩

/-- Master Phase 19 Unconditional Cycle Obstruction Synthesis:
    every hypothetical nontrivial Collatz cycle `(n, p)` in `ℕ` simultaneously obeys:
    1. Every element satisfies **`8,388,609 ≤ T^j(n)`** (`2^23`) and **`3 ∤ T^j(n)`**;
    2. Global period **`26,576 ≤ p`** (`o ≥ 10,281`, `e ≥ 16,295`);
    3. Double-digit binary Hamming weight: visits an odd state with **`10 ≤ popcount`**;
    4. Every `≤ 375`-circuit decomposition has period **`40,328 ≤ p`**;
    5. Every `≤ 91`-circuit decomposition has period **`205,078 ≤ p`** (hence `m ≤ 68 ⇒ p ≥ 205,078`);
    6. Every `≤ 30`-circuit decomposition has period **`492,531 ≤ p`**;
    7. Every `≤ 17`-circuit decomposition has period **`29,912,458,879,543 ≤ p`**! -/
theorem master_phase19_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 8388609 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0) ∧
    (10281 ≤ oddSteps p n ∧ 16295 ≤ evenSteps p n ∧ 26576 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 375 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 91 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 30 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 17 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 29912458879543 ≤ totalCollatzPeriodCircuits cs) := by
  have hm18 := master_phase18_cycle_obstructions n p hn hp hcyc hnontriv
  refine ⟨?_, nontrivial_cycle_min_period_26576 n p hn hp hcyc hnontriv, hm18.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro j
    have h8m := nontrivial_cycle_all_ge_8388609 n p hn hp hcyc hnontriv j
    exact ⟨h8m, (hm18.1 j).2⟩
  · intro cs hne hm375 hv hsc
    exact (simons_de_weger_375_circuits_bound cs n hne hm375 hn hv hsc hnontriv).2.2
  · intro cs hne hm91 hv hsc
    exact (simons_de_weger_91_circuits_205k_bound cs n hne hm91 hn hv hsc hnontriv).2.2
  · intro cs hne hm30 hv hsc
    exact (simons_de_weger_30_circuits_492k_bound cs n hne hm30 hn hv hsc hnontriv).2.2
  · intro cs hne hm17 hv hsc
    exact (simons_de_weger_17_circuits_29t_bound cs n hne hm17 hn hv hsc hnontriv).2.2

end CollatzLean
