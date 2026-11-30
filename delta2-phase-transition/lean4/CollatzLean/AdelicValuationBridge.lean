import CollatzLean.AdelicCarrySynthesis
import CollatzLean.SuperConvergentOctillion
import CollatzLean.UniversalMod3PowMixing
import CollatzLean.StreamDropTree2M

namespace CollatzLean

/-!
# Phase 20E: `2`-Adic Drift Valuation Invariance, Octillion Cycle-Carry Bridge, & Phase 20 Synthesis

Unifies all five Phase 20 tracks (`StreamDropTree2M`, `AffineTelescoping485`,
`SuperConvergentOctillion`, `UniversalMod3PowMixing`, and `AdelicCarrySynthesis`):

1. **`cycle_collatzDrift_val2_and_oddPart`:**
   For every nontrivial Collatz cycle vertex `(x, p)`, the Bohm–Sontacchi drift polynomial
   `collatzDrift p x = x * (2^e - 3^o)` preserves exact `2`-adic valuation
   (**`val2 (collatzDrift p x) = val2 x`**), splits its odd part multiplicatively
   (**`oddPart (collatzDrift p x) = oddPart x * (2^e - 3^o)`**), and remains globally
   coprime to `6` in its odd component (`% 2 = 1` and `% 3 ≠ 0`).
2. **`m_le_18_cycle_runs_and_carries_octillion_floor`:**
   Upgrades `syracuse_cycle_runs_and_carries_8m_floor` (`AdelicCarrySynthesis.lean`) for every
   `≤ 18`-circuit cycle via `simons_de_weger_18_circuits_octillion_bound` to at least
   **`508,988,557,112,321,810,718,075,706`** contiguous binary `1`-runs and
   **`1,740,243,652,851,897,193,457,688,146`** combined `×3`/halving carry-valuation steps.
3. **`master_phase20_cycle_obstructions`:**
   Combines `master_phase19_cycle_obstructions` with global orbit-drift valuation invariance
   and the `2,249,232,292,370,079,883,216,574,725` (`> 2.249` octillion) `m ≤ 18` period bound.
-/

private theorem val2_oddPart_mul_odd (a d : Nat) (ha : 1 ≤ a) (hd : d % 2 = 1) :
    val2 (a * d) = val2 a ∧ oddPart (a * d) = oddPart a * d := by
  refine Nat.strongRecOn
    (motive := fun z => 1 ≤ z → val2 (z * d) = val2 z ∧ oddPart (z * d) = oddPart z * d) a ?_ ha
  intro z ih hz
  have hd_pos : 1 ≤ d := by omega
  rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
  · have hzd_pos : 0 < z * d := Nat.mul_pos hz hd_pos
    have hzd_ev : (z * d) % 2 = 0 := by
      rw [Nat.mul_mod, hz0]
      simp
    have hdiv_eq : (z * d) / 2 = (z / 2) * d := by
      have hz_eq : z = 2 * (z / 2) := by omega
      calc
        (z * d) / 2 = ((2 * (z / 2)) * d) / 2 := by rw [← hz_eq]
        _ = (2 * ((z / 2) * d)) / 2 := by rw [Nat.mul_assoc]
        _ = (z / 2) * d := Nat.mul_div_cancel_left ((z / 2) * d) (by decide)
    have hdz_pos : 1 ≤ z / 2 := by omega
    have hdz_lt : z / 2 < z := by omega
    obtain ⟨ihv, iho⟩ := ih (z / 2) hdz_lt hdz_pos
    have hcz : 0 < z ∧ z % 2 = 0 := ⟨hz, hz0⟩
    have hczd : 0 < z * d ∧ (z * d) % 2 = 0 := ⟨hzd_pos, hzd_ev⟩
    refine ⟨?_, ?_⟩
    · have hv1 : val2 (z * d) = val2 ((z * d) / 2) + 1 := by
        rw [val2]
        split
        · rfl
        · contradiction
      have hv2 : val2 z = val2 (z / 2) + 1 := by
        rw [val2]
        split
        · rfl
        · contradiction
      rw [hv1, hv2, hdiv_eq, ihv]
    · have ho1 : oddPart (z * d) = oddPart ((z * d) / 2) := by
        rw [oddPart]
        split
        · rfl
        · contradiction
      have ho2 : oddPart z = oddPart (z / 2) := by
        rw [oddPart]
        split
        · rfl
        · contradiction
      rw [ho1, ho2, hdiv_eq, iho]
  · have hzd_odd : (z * d) % 2 = 1 := by
      rw [Nat.mul_mod, hz1, hd]
    have hv1 : val2 (z * d) = 0 := by
      rw [val2]
      split
      · omega
      · rfl
    have hv2 : val2 z = 0 := by
      rw [val2]
      split
      · omega
      · rfl
    have ho1 : oddPart (z * d) = z * d := by
      rw [oddPart]
      split
      · omega
      · rfl
    have ho2 : oddPart z = z := by
      rw [oddPart]
      split
      · omega
      · rfl
    exact ⟨by rw [hv1, hv2], by rw [ho1, ho2]⟩

private theorem iterSyracuse_pos_20e (o x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse o x := by
  induction o generalizing x with
  | zero => exact hx
  | succ k ihk => exact ihk (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem syracuse_le_sumPopcount_20e (o x : Nat) (hx : 1 ≤ x) :
    o ≤ sumPopcountSyracuse o x := by
  induction o with
  | zero => exact Nat.zero_le 0
  | succ o ih =>
    have hpos : 1 ≤ iterSyracuse o x := iterSyracuse_pos_20e o x hx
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

/-- Cycle Bohm–Sontacchi `2`-Adic Valuation Invariance & Coprime-`6` Odd Splitting:
    around any nontrivial Collatz cycle `(x, p)`, `collatzDrift p x = x * (2^e - 3^o)` obeys:
    1. **`val2 (collatzDrift p x) = val2 x`** (`v₂` invariance);
    2. **`oddPart (collatzDrift p x) = oddPart x * (2 ^ evenSteps p x - 3 ^ oddSteps p x)`**;
    3. **`oddPart (collatzDrift p x) % 2 = 1`** and **`oddPart (collatzDrift p x) % 3 ≠ 0`**. -/
theorem cycle_collatzDrift_val2_and_oddPart (x p : Nat) (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hcyc : iterCollatz p x = x) (_hnontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    val2 (collatzDrift p x) = val2 x ∧
    oddPart (collatzDrift p x) = oddPart x * (2 ^ evenSteps p x - 3 ^ oddSteps p x) ∧
    oddPart (collatzDrift p x) % 2 = 1 ∧
    oddPart (collatzDrift p x) % 3 ≠ 0 := by
  have ho_pos := cycle_has_odd_step x p hx hp hcyc
  have hratio := cycle_ratio_bound x p hx hp hcyc
  have he_pos : 1 ≤ evenSteps p x := by
    rcases Nat.eq_zero_or_pos (evenSteps p x) with he0 | hepos
    · have h3_1 : 1 ≤ 3 ^ oddSteps p x := one_le_pow_pos 3 (oddSteps p x) (by decide)
      rw [he0] at hratio
      have h20 : (2 : Nat) ^ 0 = 1 := rfl
      omega
    · exact hepos
  have hcop6 := lorenz_denominator_coprime_six (evenSteps p x) (oddSteps p x) he_pos ho_pos hratio
  have hdrift_eq : collatzDrift p x = x * (2 ^ evenSteps p x - 3 ^ oddSteps p x) := by
    have hid := bohm_sontacchi_identity p x
    rw [hcyc] at hid
    have hsub : (2 ^ evenSteps p x - 3 ^ oddSteps p x) * x =
        2 ^ evenSteps p x * x - 3 ^ oddSteps p x * x :=
      Nat.sub_mul (2 ^ evenSteps p x) (3 ^ oddSteps p x) x
    rw [Nat.mul_comm] at hsub
    omega
  obtain ⟨hv, ho⟩ := val2_oddPart_mul_odd x (2 ^ evenSteps p x - 3 ^ oddSteps p x) hx hcop6.1
  rw [← hdrift_eq] at hv ho
  have hx_3 : x % 3 ≠ 0 := cycle_never_visits_multiple_of_three x p hx hp hcyc
  have hop_odd : oddPart x % 2 = 1 := oddPart_odd x hx
  have hop_3 : oddPart x % 3 ≠ 0 := by
    intro hdiv
    have hfac := two_pow_val2_mul_oddPart x hx
    have hm : (2 ^ val2 x * oddPart x) % 3 = 0 := by
      rw [Nat.mul_mod, hdiv, Nat.mul_zero]
    rw [hfac] at hm
    omega
  have hodd_d_mod2 : (oddPart x * (2 ^ evenSteps p x - 3 ^ oddSteps p x)) % 2 = 1 := by
    rw [Nat.mul_mod, hop_odd, hcop6.1]
  have hodd_d_mod3 : (oddPart x * (2 ^ evenSteps p x - 3 ^ oddSteps p x)) % 3 ≠ 0 := by
    have hmul3 : (oddPart x * (2 ^ evenSteps p x - 3 ^ oddSteps p x)) % 3 =
        ((oddPart x % 3) * ((2 ^ evenSteps p x - 3 ^ oddSteps p x) % 3)) % 3 :=
      Nat.mul_mod _ _ 3
    rw [hmul3]
    have hax : oddPart x % 3 = 1 ∨ oddPart x % 3 = 2 := by omega
    have hdx : (2 ^ evenSteps p x - 3 ^ oddSteps p x) % 3 = 1 ∨
        (2 ^ evenSteps p x - 3 ^ oddSteps p x) % 3 = 2 := by omega
    rcases hax with ha1 | ha2 <;> rcases hdx with hb1 | hb2
    · rw [ha1, hb1]; decide
    · rw [ha1, hb2]; decide
    · rw [ha2, hb1]; decide
    · rw [ha2, hb2]; decide
  exact ⟨hv, ho, by rw [ho]; exact hodd_d_mod2, by rw [ho]; exact hodd_d_mod3⟩

/-- Octillion Cycle-Averaged Run & Carry Floor (`m ≤ 18` Circuits):
    every nontrivial Collatz cycle `(n, p)` decomposing into `≤ 18` canonical circuits
    must accumulate along its rotated odd Syracuse orbit at least:
    * **`508,988,557,112,321,810,718,075,706 ≤ sumOnesRuns (oddSteps p n) x`**
    * **`1,740,243,652,851,897,193,457,688,146 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem m_le_18_cycle_runs_and_carries_octillion_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      508988557112321810718075706 ≤ sumOnesRuns (oddSteps p n) x ∧
      1740243652851897193457688146 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_oct, _, _⟩ :=
    simons_de_weger_18_circuits_octillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_oct
  obtain ⟨x, hx_odd, hx_pos, hscyc, _, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_20e (oddSteps p n) x hx_pos
  have h389 : 389 * 870121826425948596728844073 + 1 ≤ 665 * sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.mul_le_mul_left 389 hA_oct
    omega
  exact ⟨x, hx_odd, hx_pos, hscyc, by omega, by omega⟩

/-- Master Phase 20 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase19_cycle_obstructions` across all Phase 20 tracks, proving simultaneously
    for every hypothetical nontrivial Collatz cycle `(n, p)` in `ℕ`:
    1. Every iterate obeys **`8,388,609 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**,
       **`val2 (collatzDrift p (T^j(n))) = val2 (T^j(n))`**, and **`3 ∤ oddPart (collatzDrift p (T^j(n)))`**;
    2. Global period **`26,576 ≤ p`**, Hamming weight **`10 ≤ popcount`**, and `≤ 375 / 91 / 30 / 17` ceilings;
    3. Every `≤ 18`-circuit decomposition has period **`2,249,232,292,370,079,883,216,574,725 ≤ p`**
       (`> 2.249` octillion!). -/
theorem master_phase20_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 8388609 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      oddPart (collatzDrift p (iterCollatz j n)) % 3 ≠ 0) ∧
    (10281 ≤ oddSteps p n ∧ 16295 ≤ evenSteps p n ∧ 26576 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 375 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 91 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 30 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      2249232292370079883216574725 ≤ totalCollatzPeriodCircuits cs) := by
  have hm19 := master_phase19_cycle_obstructions n p hn hp hcyc hnontriv
  refine ⟨?_, hm19.2.1, hm19.2.2.1, hm19.2.2.2.1, hm19.2.2.2.2.1, hm19.2.2.2.2.2.1, ?_⟩
  · intro j
    have h8m := (hm19.1 j).1
    have hmod3 := (hm19.1 j).2
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    have hcyc_j : iterCollatz p (iterCollatz j n) = iterCollatz j n := by
      calc
        iterCollatz p (iterCollatz j n) = iterCollatz (j + p) n := (iterCollatz_add j p n).symm
        _ = iterCollatz (p + j) n := by rw [Nat.add_comm]
        _ = iterCollatz j (iterCollatz p n) := iterCollatz_add p j n
        _ = iterCollatz j n := by rw [hcyc]
    have hj_nontriv : ¬ (iterCollatz j n = 1 ∨ iterCollatz j n = 2 ∨ iterCollatz j n = 4) := by
      omega
    obtain ⟨hv, _, _, ho3⟩ :=
      cycle_collatzDrift_val2_and_oddPart (iterCollatz j n) p hj_pos hp hcyc_j hj_nontriv
    exact ⟨h8m, hmod3, hv, ho3⟩
  · intro cs hne hm18 hv hsc
    exact (simons_de_weger_18_circuits_octillion_bound cs n hne hm18 hn hv hsc hnontriv).2.2

end CollatzLean
