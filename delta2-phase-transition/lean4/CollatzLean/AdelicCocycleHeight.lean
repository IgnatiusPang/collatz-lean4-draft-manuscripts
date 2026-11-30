import CollatzLean.SyracuseHeightLyapunov
import CollatzLean.PopcountNineB
import CollatzLean.SuperConvergent166M

namespace CollatzLean

/-!
# Phase 18D: Adelic `(2, 3)` Borel Cocycle Coprimality, Multi-Step Arakelov Height & Synthesis

Unifies the Phase 2/7 Borel `1`-cocycle (`collatzDrift`), Phase 16E Arakelov carry-height
(`bitLen`), Phase 18A `popcount ≥ 10` obstruction, Phase 18B `2^22` cycle exclusion floor,
and Phase 18C `166.7M` super-convergent bounds:

1. **`collatzDrift_mod_three_ne_zero` & `cycle_never_visits_multiple_of_three`:**
   Because each odd transition transforms `C ↦ 3C + 2^e` with `3 ∤ 2^e`, every nonempty odd step
   leaves `3 ∤ collatzDrift k n`, forcing every positive Collatz cycle to avoid `3ℤ` identically
   and making `odd_cycle_drift_coprime_six` (`gcd(C_p, 6) = 1` and `n ≡ 1 or 5 (mod 6)`) exact.
2. **`iterSyracuse_bitLen_carry_sandwich`, `iterSyracuse_bitLen_le_add_steps`, & `carry_sum_gt_two_steps_drops_value`:**
   Telescopes the `1`-step Arakelov carry-height sandwich across arbitrary `k ≥ 0` Syracuse steps:
   `bitLen n + k ≤ bitLen (iterSyracuse k n) + syracuseCarrySum k n ≤ bitLen n + 2 * k`,
   so `2 * k < syracuseCarrySum k n` strictly forces `iterSyracuse k n < n`.
3. **`master_phase18_cycle_obstructions`:**
   Synthesizes the Phase 17–18 unconditional cycle frontier (`∀ j, 4,194,305 ≤ T^j(n) ∧ 3 ∤ T^j(n)`,
   `p ≥ 19,700`, odd `popcount ≥ 10`, `m ≤ 183 ⇒ p ≥ 40,328`, `m ≤ 45 ⇒ p ≥ 205,078`,
   `m ≤ 16 ⇒ p ≥ 166,722,603`).
-/

private theorem two_pow_mod_three_ne_zero : ∀ (e : Nat), 2 ^ e % 3 ≠ 0 := by
  intro e
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

/-- Borel `1`-Cocycle `3`-Adic Rigidity:
    once a trajectory has taken at least one odd step (`1 ≤ oddSteps k n`), its accumulated
    Bohm–Sontacchi drift is never divisible by `3` (`collatzDrift k n % 3 ≠ 0`). -/
theorem collatzDrift_mod_three_ne_zero (k n : Nat) (hodd : 1 ≤ oddSteps k n) :
    collatzDrift k n % 3 ≠ 0 := by
  induction k with
  | zero =>
    simp only [oddSteps] at hodd
    omega
  | succ k ih =>
    simp only [oddSteps] at hodd
    simp only [collatzDrift]
    by_cases hev : (iterCollatz k n) % 2 = 0
    · simp only [hev, ↓reduceIte] at hodd ⊢
      exact ih hodd
    · simp only [hev, ↓reduceIte]
      have h2 := two_pow_mod_three_ne_zero (evenSteps k n)
      omega

/-- Exact `3`-Adic Cycle Exclusion Theorem:
    no positive Collatz cycle (`iterCollatz p n = n`, `n ≥ 1`, `p ≥ 1`) can visit any multiple of `3`. -/
theorem cycle_never_visits_multiple_of_three (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    n % 3 ≠ 0 := by
  intro hmod3
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have hdr := collatzDrift_mod_three_ne_zero p n hodd
  have hbs := bohm_sontacchi_identity p n
  rw [hcyc] at hbs
  have hL3 : (2 ^ evenSteps p n * n) % 3 = 0 := by
    rw [Nat.mul_mod, hmod3, Nat.mul_zero, Nat.zero_mod]
  have hR3 : (3 ^ oddSteps p n * n + collatzDrift p n) % 3 = collatzDrift p n % 3 := by
    have h3 : (3 ^ oddSteps p n * n) % 3 = 0 := by
      rw [Nat.mul_mod, hmod3, Nat.mul_zero, Nat.zero_mod]
    omega
  rw [hbs, hR3] at hL3
  exact hdr hL3

/-- Adelic `(2, 3)` Odd-Vertex Coprimality Law:
    for every odd vertex `n` of a positive cycle (`n ≥ 1`, `p ≥ 1`), the cycle drift satisfies
    `collatzDrift p n % 2 = 1` and `collatzDrift p n % 3 ≠ 0`, and `n ≡ 1` or `5 (mod 6)`. -/
theorem odd_cycle_drift_coprime_six (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hodd_n : n % 2 = 1) (hcyc : iterCollatz p n = n) :
    collatzDrift p n % 2 = 1 ∧
    collatzDrift p n % 3 ≠ 0 ∧
    (n % 6 = 1 ∨ n % 6 = 5) := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have hdr3 := collatzDrift_mod_three_ne_zero p n hodd
  have hn3 := cycle_never_visits_multiple_of_three n p hn hp hcyc
  have hratio := cycle_ratio_bound n p hn hp hcyc
  have hev_pos : 1 ≤ evenSteps p n := by
    rcases Nat.eq_zero_or_pos (evenSteps p n) with hev0 | hpos
    · exfalso
      rw [hev0, Nat.pow_zero] at hratio
      have h3ge : 3 ≤ 3 ^ oddSteps p n := by
        have hsp : oddSteps p n = (oddSteps p n - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]
        have h3p := one_le_pow_pos 3 (oddSteps p n - 1) (by omega)
        omega
      omega
    · exact hpos
  have h2_ev : (2 ^ evenSteps p n * n) % 2 = 0 := by
    have hsp : evenSteps p n = (evenSteps p n - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
    omega
  have h3o_odd : (3 ^ oddSteps p n) % 2 = 1 := by
    induction oddSteps p n with
    | zero => rfl
    | succ m ihm =>
      rw [Nat.pow_succ]
      omega
  have hbs := bohm_sontacchi_identity p n
  rw [hcyc] at hbs
  have hdr2 : collatzDrift p n % 2 = 1 := by
    have hmul3 : (3 ^ oddSteps p n * n) % 2 = 1 := by
      have hm := Nat.mul_mod (3 ^ oddSteps p n) n 2
      rw [h3o_odd, hodd_n] at hm
      exact hm
    omega
  have hn6 : n % 6 = 1 ∨ n % 6 = 5 := by omega
  exact ⟨hdr2, hdr3, hn6⟩

/-- Cumulative `+1` binary carry avalanches `∑_{j=0}^{k-1} addCarries (3 * S^j(n)) 1`
    over `k` odd Syracuse steps. -/
def syracuseCarrySum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => addCarries (3 * n) 1 + syracuseCarrySum k (syracuseStep n)

private theorem iterSyracuse_pos_odd_18e (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    1 ≤ iterSyracuse k n ∧ (iterSyracuse k n) % 2 = 1 := by
  induction k generalizing n with
  | zero => exact ⟨hn, hodd⟩
  | succ k ih =>
    have hsyr_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hsyr_odd : (syracuseStep n) % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
    exact ih (syracuseStep n) hsyr_pos hsyr_odd

/-- Multi-Step Telescoped Arakelov Carry-Height Law:
    for every odd `n ≥ 1` and every `k ≥ 0`,
    `bitLen n + k ≤ bitLen (iterSyracuse k n) + syracuseCarrySum k n ≤ bitLen n + 2 * k`. -/
theorem iterSyracuse_bitLen_carry_sandwich (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    bitLen n + k ≤ bitLen (iterSyracuse k n) + syracuseCarrySum k n ∧
    bitLen (iterSyracuse k n) + syracuseCarrySum k n ≤ bitLen n + 2 * k := by
  induction k generalizing n with
  | zero =>
    simp only [iterSyracuse, syracuseCarrySum, Nat.add_zero, Nat.mul_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    have hsyr_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hsyr_odd : (syracuseStep n) % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
    have hstep := syracuse_bitLen_carry_sandwich n hn hodd
    have ih' := ih (syracuseStep n) hsyr_pos hsyr_odd
    simp only [iterSyracuse, syracuseCarrySum]
    omega

private theorem syracuseCarrySum_ge_steps (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    k ≤ syracuseCarrySum k n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hsyr_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hsyr_odd : (syracuseStep n) % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
    have hval1 : 1 ≤ addCarries (3 * n) 1 := by
      rw [addCarries_plus_one_eq_val2]
      have hev : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := by omega
      rw [val2]
      simp only [hev, and_self, ↓reduceDIte]
      omega
    have ih' := ih (syracuseStep n) hsyr_pos hsyr_odd
    simp only [syracuseCarrySum]
    omega

/-- Upper Arakelov Bit-Length Growth Bound:
    `bitLen (iterSyracuse k n) ≤ bitLen n + k` (`≤ +1` bit per Syracuse step). -/
theorem iterSyracuse_bitLen_le_add_steps (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    bitLen (iterSyracuse k n) ≤ bitLen n + k := by
  have hup := (iterSyracuse_bitLen_carry_sandwich k n hn hodd).2
  have hc := syracuseCarrySum_ge_steps k n hn hodd
  omega

private theorem lt_of_bitLen_lt_18e {a b : Nat} (hb : 1 ≤ b) (h : bitLen a < bitLen b) : a < b := by
  have ha := lt_two_pow_bitLen a
  have hbl := two_pow_bitLen_sub_one_le b hb
  have hpow : 2 ^ bitLen a ≤ 2 ^ (bitLen b - 1) := by
    have hle : bitLen a ≤ bitLen b - 1 := by omega
    have hsp : bitLen b - 1 = bitLen a + (bitLen b - 1 - bitLen a) := by omega
    rw [hsp, Nat.pow_add]
    have hp := one_le_pow_pos 2 (bitLen b - 1 - bitLen a) (by omega)
    have hm := Nat.mul_le_mul_left (2 ^ bitLen a) hp
    omega
  omega

/-- Multi-Step Carry-Avalanche Contraction Criterion:
    whenever `k` Syracuse steps trigger strictly more than `2 * k` `+1`-carries
    (`2 * k < syracuseCarrySum k n`), the integer strictly decreases (`iterSyracuse k n < n`). -/
theorem carry_sum_gt_two_steps_drops_value (k n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1)
    (hc : 2 * k < syracuseCarrySum k n) :
    iterSyracuse k n < n := by
  have hup := (iterSyracuse_bitLen_carry_sandwich k n hn hodd).2
  have hbl_lt : bitLen (iterSyracuse k n) < bitLen n := by omega
  exact lt_of_bitLen_lt_18e hn hbl_lt

/-- Master Phase 18 Unconditional Cycle Obstruction Synthesis:
    every hypothetical nontrivial Collatz cycle `(n, p)` in `ℕ` simultaneously obeys:
    1. Every element satisfies **`4,194,305 ≤ T^j(n)`** (`2^22`) and **`3 ∤ T^j(n)`**;
    2. Global period **`19,700 ≤ p`** (`o ≥ 7,621`, `e ≥ 12,079`);
    3. Double-digit binary Hamming weight: visits an odd state with **`10 ≤ popcount`**;
    4. Every `≤ 183`-circuit decomposition has period **`40,328 ≤ p`**;
    5. Every `≤ 45`-circuit decomposition has period **`205,078 ≤ p`**;
    6. Every `≤ 16`-circuit decomposition has period **`166,722,603 ≤ p`**! -/
theorem master_phase18_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 4194305 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0) ∧
    (7621 ≤ oddSteps p n ∧ 12079 ≤ evenSteps p n ∧ 19700 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 183 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 45 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 16 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 166722603 ≤ totalCollatzPeriodCircuits cs) := by
  refine ⟨?_, nontrivial_cycle_min_period_19700 n p hn hp hcyc hnontriv, ?_, ?_, ?_, ?_⟩
  · intro j
    have h4m := nontrivial_cycle_all_ge_4194305 n p hn hp hcyc hnontriv j
    have hj_pos := iterCollatz_pos j n hn
    have hj_cyc : iterCollatz p (iterCollatz j n) = iterCollatz j n := by
      rw [← iterCollatz_add, Nat.add_comm j p, iterCollatz_add, hcyc]
    exact ⟨h4m, cycle_never_visits_multiple_of_three (iterCollatz j n) p hj_pos hp hj_cyc⟩
  · by_cases hex : ∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)
    · exact hex
    · exfalso
      have hall : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 9 := by
        intro k hk
        rcases Nat.lt_or_ge (popcount (iterCollatz k n)) 10 with hlt | hge
        · omega
        · exact False.elim (hex ⟨k, hk, hge⟩)
      exact hnontriv (no_nontrivial_cycle_odd_popcount_le_nine n p hn hp hcyc hall)
  · intro cs hne hm183 hv hsc
    exact (simons_de_weger_183_circuits_bound cs n hne hm183 hn hv hsc hnontriv).2.2
  · intro cs hne hm45 hv hsc
    exact (simons_de_weger_45_circuits_205k_bound cs n hne hm45 hn hv hsc hnontriv).2.2
  · intro cs hne hm16 hv hsc
    exact (simons_de_weger_16_circuits_166m_bound cs n hne hm16 hn hv hsc hnontriv).2.2

end CollatzLean
