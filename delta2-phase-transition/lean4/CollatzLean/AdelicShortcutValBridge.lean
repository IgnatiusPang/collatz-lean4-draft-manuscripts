import CollatzLean.AdelicValuationBridge
import CollatzLean.UnimodularConvergent518
import CollatzLean.SuperConvergentEddington
import CollatzLean.ProfiniteTowerMod3Pow

namespace CollatzLean

/-!
# Phase 21E: Shortcut Drift `2`-Adic Valuation Invariance & Eddington Cycle-Carry Bridge

Unifies all five Phase 21 tracks (`VertexTelescoping860M`, `UnimodularConvergent518`,
`SuperConvergentEddington`, `ProfiniteTowerMod3Pow`, and `AdelicShortcutValBridge`):

1. **`odd_shortcutDrift_odd_and_coprime_six`:**
   For every odd start `x % 2 = 1` and horizon `1 ≤ k`, the compressed Bohm–Sontacchi drift
   `shortcutDrift k x` is odd (`shortcutDrift k x % 2 = 1`, hence `val2 (shortcutDrift k x) = 0`)
   and avoids `3ℤ` (`shortcutDrift k x % 3 ≠ 0`).
2. **`cycle_shortcutDrift_val2_and_oddPart`:**
   For every nontrivial compressed shortcut cycle `iterShortcut p x = x` with `1 ≤ shortcutOddSteps p x`,
   the drift polynomial `shortcutDrift p x = x * (2 ^ p - 3 ^ shortcutOddSteps p x)` preserves exact
   `2`-adic valuation (**`val2 (shortcutDrift p x) = val2 x`**), splits its odd part multiplicatively
   (**`oddPart (shortcutDrift p x) = oddPart x * (2 ^ p - 3 ^ shortcutOddSteps p x)`**), and has
   Lorenz denominator coprime to `6` (`% 2 = 1` and `% 3 ≠ 0`).
3. **`m_le_18_cycle_runs_and_carries_eddington_floor`:**
   Upgrades `m_le_18_cycle_runs_and_carries_octillion_floor` via `simons_de_weger_18_circuits_eddington_bound`
   to at least:
   * **`5587821852056271144830171435546166034685958973871780439878957408461499132386215916`**
     (`> 5.58 × 10⁸¹`) contiguous binary `1`-runs;
   * **`19104892193405759955331948609965040684144795463366241606784096023788673126153386036`**
     (`> 1.91 × 10⁸²`) combined `×3`/halving carry-valuation steps.
4. **`master_phase21_cycle_obstructions`:**
   Combines `master_phase20_cycle_obstructions` with the Phase 21 unimodular/Eddington circuit ladder:
   `m ≤ 518 ⇒ p ≥ 40,328`, `m ≤ 152 ⇒ p ≥ 122,703`, `m ≤ 91 ⇒ p ≥ 205,078`, `m ≤ 30 ⇒ p ≥ 492,531`,
   and **`m ≤ 18 ⇒ p ≥ 2.469 × 10⁸²`** (`c[171]` Eddington bound).
-/

private theorem three_pow_mod_two_21e (e : Nat) : 3 ^ e % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

private theorem val2_oddPart_mul_odd_21e (a d : Nat) (ha : 1 ≤ a) (hd : d % 2 = 1) :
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

private theorem shortcutDrift_pos_of_oddSteps_pos_21e (k n : Nat) (ho : 1 ≤ shortcutOddSteps k n) :
    1 ≤ shortcutDrift k n := by
  induction k generalizing n with
  | zero =>
    simp [shortcutOddSteps] at ho
  | succ k ih =>
    simp only [shortcutOddSteps] at ho
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hne : ¬ (n % 2 = 1) := by omega
      simp only [hne, ↓reduceIte, Nat.zero_add] at ho
      have ihk := ih (shortcutStep n) ho
      have hd : shortcutDrift (k + 1) n = 2 * shortcutDrift k (shortcutStep n) := by
        simp only [shortcutDrift, hn0, ↓reduceIte]
      omega
    · have hd :
          shortcutDrift (k + 1) n =
            3 ^ shortcutOddSteps k (shortcutStep n) + 2 * shortcutDrift k (shortcutStep n) := by
        simp only [shortcutDrift]
        split
        · omega
        · rfl
      have h3 : 1 ≤ 3 ^ shortcutOddSteps k (shortcutStep n) :=
        one_le_pow_pos 3 (shortcutOddSteps k (shortcutStep n)) (by decide)
      omega

private theorem iterSyracuse_pos_21e (o x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse o x := by
  induction o generalizing x with
  | zero => exact hx
  | succ k ihk => exact ihk (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem syracuse_le_sumPopcount_21e (o x : Nat) (hx : 1 ≤ x) :
    o ≤ sumPopcountSyracuse o x := by
  induction o with
  | zero => exact Nat.zero_le 0
  | succ o ih =>
    have hpos : 1 ≤ iterSyracuse o x := iterSyracuse_pos_21e o x hx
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

/-- Odd Shortcut Drift Coprimality (`2`-adic Unit & `3`-adic Avoidance):
    from any odd start `x` (`x % 2 = 1`) and positive shortcut horizon `1 ≤ k`,
    the compressed drift satisfies `shortcutDrift k x % 2 = 1`,
    `val2 (shortcutDrift k x) = 0`, and `shortcutDrift k x % 3 ≠ 0`. -/
theorem odd_shortcutDrift_odd_and_coprime_six (k x : Nat) (hk : 1 ≤ k) (hx_odd : x % 2 = 1) :
    shortcutDrift k x % 2 = 1 ∧ val2 (shortcutDrift k x) = 0 ∧ shortcutDrift k x % 3 ≠ 0 := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hsd :
      shortcutDrift k x =
        3 ^ shortcutOddSteps (k - 1) (shortcutStep x) + 2 * shortcutDrift (k - 1) (shortcutStep x) := by
    have h1 :
        shortcutDrift ((k - 1) + 1) x =
          3 ^ shortcutOddSteps (k - 1) (shortcutStep x) + 2 * shortcutDrift (k - 1) (shortcutStep x) := by
      simp only [shortcutDrift]
      split
      · omega
      · rfl
    rwa [← hk_eq] at h1
  have hodd_step : 1 ≤ shortcutOddSteps k x := by
    have ho1 : shortcutOddSteps ((k - 1) + 1) x = 1 + shortcutOddSteps (k - 1) (shortcutStep x) := by
      simp only [shortcutOddSteps, hx_odd, ↓reduceIte]
    rw [← hk_eq] at ho1
    omega
  have hmod2 : shortcutDrift k x % 2 = 1 := by
    rw [hsd, Nat.add_mod, three_pow_mod_two_21e, Nat.mul_mod_right]
  have hv2 : val2 (shortcutDrift k x) = 0 := by
    rw [val2]
    split
    · omega
    · rfl
  exact ⟨hmod2, hv2, shortcutDrift_mod_three_ne_zero k x hodd_step⟩

/-- Cycle Shortcut-Drift `2`-Adic Valuation Invariance & Coprime-`6` Lorenz Denominator:
    around any nontrivial compressed shortcut cycle `iterShortcut p x = x` (`1 ≤ shortcutOddSteps p x`),
    `shortcutDrift p x = x * (2 ^ p - 3 ^ shortcutOddSteps p x)` obeys:
    1. **`val2 (shortcutDrift p x) = val2 x`**;
    2. **`oddPart (shortcutDrift p x) = oddPart x * (2 ^ p - 3 ^ shortcutOddSteps p x)`**;
    3. **`(2 ^ p - 3 ^ shortcutOddSteps p x) % 2 = 1`** and **`% 3 ≠ 0`**. -/
theorem cycle_shortcutDrift_val2_and_oddPart (x p : Nat) (hx : 1 ≤ x) (hp : 1 ≤ p)
    (ho : 1 ≤ shortcutOddSteps p x) (hcyc : iterShortcut p x = x) :
    val2 (shortcutDrift p x) = val2 x ∧
    oddPart (shortcutDrift p x) = oddPart x * (2 ^ p - 3 ^ shortcutOddSteps p x) ∧
    (2 ^ p - 3 ^ shortcutOddSteps p x) % 2 = 1 ∧
    (2 ^ p - 3 ^ shortcutOddSteps p x) % 3 ≠ 0 := by
  have hid := shortcut_bohm_sontacchi p x
  rw [hcyc] at hid
  have hd_pos : 1 ≤ shortcutDrift p x := shortcutDrift_pos_of_oddSteps_pos_21e p x ho
  have hratio : 3 ^ shortcutOddSteps p x < 2 ^ p := by
    rcases Nat.lt_or_ge (3 ^ shortcutOddSteps p x) (2 ^ p) with hlt | hle
    · exact hlt
    · exfalso
      have hmul := Nat.mul_le_mul_right x hle
      omega
  have hcop6 := lorenz_denominator_coprime_six p (shortcutOddSteps p x) hp ho hratio
  have hdrift_eq : shortcutDrift p x = x * (2 ^ p - 3 ^ shortcutOddSteps p x) := by
    have hsub : (2 ^ p - 3 ^ shortcutOddSteps p x) * x =
        2 ^ p * x - 3 ^ shortcutOddSteps p x * x :=
      Nat.sub_mul (2 ^ p) (3 ^ shortcutOddSteps p x) x
    rw [Nat.mul_comm] at hsub
    omega
  obtain ⟨hv, ho_split⟩ :=
    val2_oddPart_mul_odd_21e x (2 ^ p - 3 ^ shortcutOddSteps p x) hx hcop6.1
  rw [← hdrift_eq] at hv ho_split
  exact ⟨hv, ho_split, hcop6.1, hcop6.2⟩

/-- Eddington-Scale Cycle-Averaged Run & Carry Floor (`m ≤ 18` Circuits):
    every nontrivial Collatz cycle `(n, p)` decomposing into `≤ 18` canonical circuits
    must accumulate along its rotated odd Syracuse orbit at least:
    * **`5587821852056271144830171435546166034685958973871780439878957408461499132386215916`**
      (`> 5.58 × 10⁸¹`) contiguous binary `1`-runs;
    * **`19104892193405759955331948609965040684144795463366241606784096023788673126153386036`**
      (`> 1.91 × 10⁸²`) combined `×3`/halving carry-valuation steps. -/
theorem m_le_18_cycle_runs_and_carries_eddington_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      5587821852056271144830171435546166034685958973871780439878957408461499132386215916 ≤
        sumOnesRuns (oddSteps p n) x ∧
      19104892193405759955331948609965040684144795463366241606784096023788673126153386036 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_edd, _, _⟩ :=
    simons_de_weger_18_circuits_eddington_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_edd
  obtain ⟨x, hx_odd, hx_pos, hscyc, _, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_21e (oddSteps p n) x hx_pos
  have h389 :
      389 * 9552446096702879977665974304982520342072397731683120803392048011894336563076693018 + 1 ≤
        665 * sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.mul_le_mul_left 389 hA_edd
    omega
  exact ⟨x, hx_odd, hx_pos, hscyc, by omega, by omega⟩

/-- Master Phase 21 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase20_cycle_obstructions` across all Phase 21 tracks:
    1. Every iterate obeys **`8,388,609 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**,
       **`val2 (collatzDrift p (T^j(n))) = val2 (T^j(n))`**, and **`3 ∤ oddPart (collatzDrift p (T^j(n)))`**;
    2. Global period **`26,576 ≤ p`**, Hamming weight **`10 ≤ popcount`**;
    3. Upgraded Phase 21 unimodular/Eddington circuit period ladder:
       * `m ≤ 518 ⇒ p ≥ 40,328`
       * `m ≤ 152 ⇒ p ≥ 122,703`
       * `m ≤ 91  ⇒ p ≥ 205,078`
       * `m ≤ 30  ⇒ p ≥ 492,531`
       * `m ≤ 18  ⇒ p ≥ 24692714950137123934908303524774744218784907038292734711499837626131328418477963377`. -/
theorem master_phase21_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 8388609 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      oddPart (collatzDrift p (iterCollatz j n)) % 3 ≠ 0) ∧
    (10281 ≤ oddSteps p n ∧ 16295 ≤ evenSteps p n ∧ 26576 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 518 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 152 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 91 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 30 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      24692714950137123934908303524774744218784907038292734711499837626131328418477963377 ≤
        totalCollatzPeriodCircuits cs) := by
  have hm20 := master_phase20_cycle_obstructions n p hn hp hcyc hnontriv
  refine ⟨hm20.1, hm20.2.1, hm20.2.2.1, ?_, ?_, hm20.2.2.2.2.1, hm20.2.2.2.2.2.1, ?_⟩
  · intro cs hne hm518 hv hsc
    exact (simons_de_weger_518_circuits_bound cs n hne hm518 hn hv hsc hnontriv).2.2
  · intro cs hne hm152 hv hsc
    exact (simons_de_weger_152_circuits_122k_bound cs n hne hm152 hn hv hsc hnontriv).2.2
  · intro cs hne hm18 hv hsc
    exact (simons_de_weger_18_circuits_eddington_bound cs n hne hm18 hn hv hsc hnontriv).2.2

end CollatzLean
