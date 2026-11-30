import CollatzLean.AdelicProductCarrySynthesis
import CollatzLean.SteinerGeneralCircuitVal
import CollatzLean.AdelicUnitInvertibility
import CollatzLean.BorelAdjugateRigidity
import CollatzLean.InverseTreeQuantitativeDensity

namespace CollatzLean

/-!
# Phase 25E: Amortized Popcount-3 Orbit Synthesis, `c[14]` Carry-Runs Law, & `4o + 7` Synthesis

Synthesizes all five Phase 25 tracks (`SteinerGeneralCircuitVal`, `AdelicUnitInvertibility`,
`BorelAdjugateRigidity`, `InverseTreeQuantitativeDensity`, and `CyclePopcountThreeSynthesis`):

1. **`oddPart_iterCollatz_eq_iterSyracuse` & `popcount_syracuseStep_le_two_mul`:**
   Exact commutation `oddPart (iterCollatz j z) = iterSyracuse (oddSteps j z) (oddPart z)`
   and single-step Kummer carry ceiling `popcount (syracuseStep x) + c_{×3}(x) ≤ 2 * popcount x`.
2. **`iterSyracuse_three_two_pow_add_one` & Amortized Cycle `popcount = 2` Potential:**
   Proves for all `a ≥ 7` that `iterSyracuse 3 (2 ^ a + 1) = 2 ^ (a - 6) * 27 + 1` jumps
   strictly to Hamming weight `5`, yielding the amortized cycle-averaged potential law forcing:
   * **`3 * o + 7 ≤ sumPopcountSyracuse o x`** (amortized odd Hamming weight `> 3`!)
   * **`4 * o + 7 ≤ sumMul3Carries o x + sumSyracuseVal o x`** (`+o + 7` above Phase 24's `3 * o`!)
3. **128-Bit `c[14] = (10590737, 16785921)` Convergent & `49,111` / `7.648 × 10³⁰³` Carry Floors:**
   Verifies `2 ^ 16785921 < 3 ^ 10590737` cleanly in `128`-bit binary-squaring arithmetic,
   proves `nontrivial_cycle_carry_and_runs_10590737`, upgrades global (`2^24`) cycle carries to
   **`49,111`** (`36,835` odd popcount sum), and upgrades `m ≤ 18` Centillion carries by `(4/3)×`
   to **`> 7.648 × 10³⁰³`** (`m_le_18_cycle_runs_and_carries_centillion_4x_floor`).
4. **`master_phase25_cycle_obstructions`:**
   Master synthesis uniting `master_phase24_cycle_obstructions` with universal `m`-circuit trough
   `v_2` locking (`AllTroughsExactVal2 cs n`) and the upgraded `36,835` / `7,181` / `49,111` cycle floors.
-/

set_option exponentiation.threshold 20000000

private theorem pow_le_pow_exp_25e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_25e {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem oddPart_two_mul_25e (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_25e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_25e (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_25e u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_25e _ hpos, ih]

private theorem oddPart_collatzStep_25e (y : Nat) (hy : 1 ≤ y) :
    oddPart (collatzStep y) = if y % 2 = 0 then oddPart y else syracuseStep (oddPart y) := by
  rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
  · have hc : collatzStep y = y / 2 := by unfold collatzStep; simp [hev]
    have hy_eq : 2 * (y / 2) = y := by omega
    have hpos_d : 1 ≤ y / 2 := by omega
    simp only [hev, ↓reduceIte, hc]
    calc
      oddPart (y / 2) = oddPart (2 * (y / 2)) := (oddPart_two_mul_25e (y / 2) hpos_d).symm
      _ = oddPart y := by rw [hy_eq]
  · have hne : y % 2 ≠ 0 := by omega
    have hc : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hne]
    simp only [eq_false hne, ↓reduceIte, hc, oddPart_of_odd_25e y hodd]
    rfl

/-- Exact Commutation Law Between Standard `iterCollatz` and Compressed `iterSyracuse`:
    for every step count `j` and `z ≥ 1`, `oddPart (iterCollatz j z) = iterSyracuse (oddSteps j z) (oddPart z)`. -/
theorem oddPart_iterCollatz_eq_iterSyracuse (j z : Nat) (hz : 1 ≤ z) :
    oddPart (iterCollatz j z) = iterSyracuse (oddSteps j z) (oddPart z) := by
  induction j with
  | zero =>
    simp [iterCollatz, oddSteps, iterSyracuse]
  | succ j ih =>
    have hj_pos : 1 ≤ iterCollatz j z := iterCollatz_pos j z hz
    have hstep_c : iterCollatz (j + 1) z = collatzStep (iterCollatz j z) := by
      rw [iterCollatz_add j 1 z]
      rfl
    rw [hstep_c, oddPart_collatzStep_25e (iterCollatz j z) hj_pos, ih]
    simp only [oddSteps]
    rcases Nat.mod_two_eq_zero_or_one (iterCollatz j z) with hev | hodd
    · simp [hev]
    · have hne : iterCollatz j z % 2 ≠ 0 := by omega
      simp only [eq_false hne, ↓reduceIte]
      rw [iterSyracuse_add (oddSteps j z) 1 (oddPart z)]
      rfl

/-- Single-Step Kummer Carry Ceiling:
    for every odd `x`, `popcount (syracuseStep x) + addCarries (2 * x) x ≤ 2 * popcount x`. -/
theorem popcount_syracuseStep_le_two_mul (x : Nat) (_hx : x % 2 = 1) :
    popcount (syracuseStep x) + addCarries (2 * x) x ≤ 2 * popcount x ∧
    popcount (syracuseStep x) ≤ 2 * popcount x := by
  have hbal := syracuse_popcount_balance x
  dsimp [syracuseCarries] at hbal
  have hcar1 : addCarries (3 * x) 1 = val2 (3 * x + 1) := addCarries_plus_one_eq_val2 (3 * x)
  have hv_pos : 1 ≤ val2 (3 * x + 1) := by
    have hcond : 0 < 3 * x + 1 ∧ (3 * x + 1) % 2 = 0 := by omega
    rw [val2]
    simp only [hcond, and_self, ↓reduceDIte]
    omega
  omega

/-- Three-Step Syracuse Boost on Sparse `popcount = 2` Odd Numbers (`2^a + 1`, `a ≥ 7`):
    `iterSyracuse 3 (2 ^ a + 1) = 2 ^ (a - 6) * 27 + 1` and its Hamming weight jumps strictly to **`5`**. -/
theorem iterSyracuse_three_two_pow_add_one (a : Nat) (ha : 7 ≤ a) :
    iterSyracuse 3 (2 ^ a + 1) = 2 ^ (a - 6) * 27 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 1)) = 5 := by
  let k := a - 7
  have ha_eq : a = k + 7 := by dsimp [k]; omega
  have ha6_eq : a - 6 = k + 1 := by dsimp [k]; omega
  have h1 : syracuseStep (2 ^ (k + 7) + 1) = 2 ^ (k + 5) * 3 + 1 := by
    have h3 : 3 * (2 ^ (k + 7) + 1) + 1 = 2 ^ 2 * (2 ^ (k + 5) * 3 + 1) := by
      have hpow : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
        rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpow, h22]
      omega
    have hu_odd : (2 ^ (k + 5) * 3 + 1) % 2 = 1 := by
      have hpow : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega
    dsimp [syracuseStep]
    rw [h3]
    exact oddPart_two_pow_mul_25e 2 (2 ^ (k + 5) * 3 + 1) (by omega) hu_odd
  have h2 : syracuseStep (2 ^ (k + 5) * 3 + 1) = 2 ^ (k + 3) * 9 + 1 := by
    have h3 : 3 * (2 ^ (k + 5) * 3 + 1) + 1 = 2 ^ 2 * (2 ^ (k + 3) * 9 + 1) := by
      have hpow : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
        rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpow, h22]
      omega
    have hu_odd : (2 ^ (k + 3) * 9 + 1) % 2 = 1 := by
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega
    dsimp [syracuseStep]
    rw [h3]
    exact oddPart_two_pow_mul_25e 2 (2 ^ (k + 3) * 9 + 1) (by omega) hu_odd
  have h3 : syracuseStep (2 ^ (k + 3) * 9 + 1) = 2 ^ (k + 1) * 27 + 1 := by
    have h3eq : 3 * (2 ^ (k + 3) * 9 + 1) + 1 = 2 ^ 2 * (2 ^ (k + 1) * 27 + 1) := by
      have hpow : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
        rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpow, h22]
      omega
    have hu_odd : (2 ^ (k + 1) * 27 + 1) % 2 = 1 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega
    dsimp [syracuseStep]
    rw [h3eq]
    exact oddPart_two_pow_mul_25e 2 (2 ^ (k + 1) * 27 + 1) (by omega) hu_odd
  have hit3 : iterSyracuse 3 (2 ^ a + 1) = 2 ^ (a - 6) * 27 + 1 := by
    rw [ha6_eq, ha_eq]
    simp only [iterSyracuse, h1, h2, h3]
  have hr : 1 < 2 ^ (a - 6) := by
    have hle := pow_le_pow_exp_25e (b := 2) (by decide) (by omega : 1 ≤ a - 6)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop27 : popcount 27 = 4 := by decide
  have hpop1 : popcount 1 = 1 := by decide
  have hpop : popcount (2 ^ (a - 6) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (a - 6) 27 1 hr, hpop27, hpop1]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private def isPop2_25e (z : Nat) : Nat :=
  if popcount z == 2 then 1 else 0

private theorem sumBelow_shift1_periodic_25e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
    sumBelow (fun i => f (i + 1)) o = sumBelow f o := by
  have aux : ∀ k, sumBelow (fun i => f (i + 1)) k + f 0 = sumBelow f k + f k := by
    intro k
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      simp only [sumBelow]
      omega
  have h := aux o
  rw [hper] at h
  omega

private theorem sumBelow_shift3_periodic_25e (f : Nat → Nat) (o : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + 3)) o = sumBelow f o := by
  have s1 := sumBelow_shift1_periodic_25e (fun i => f (i + 2)) o
    (by rw [Nat.add_comm o 2]; exact hper 2)
  have s2 := sumBelow_shift1_periodic_25e (fun i => f (i + 1)) o
    (by rw [Nat.add_comm o 1]; exact hper 1)
  have s3 := sumBelow_shift1_periodic_25e f o (by simpa [Nat.zero_add] using hper 0)
  have h12 : (fun i => f (i + 3)) = (fun i => f (i + 1 + 2)) := by
    funext i; congr 1
  have h23 : (fun i => f (i + 2)) = (fun i => f (i + 1 + 1)) := by
    funext i; congr 1
  rw [h12, s1]
  rw [h23, s2]
  exact s3

private theorem sumBelow_le_add_bump_25e (g h : Nat → Nat) (o i1 B : Nat)
    (hi1 : i1 < o) (hle : ∀ i, i < o → g i ≤ h i) (hbump : g i1 + B ≤ h i1) :
    sumBelow g o + B ≤ sumBelow h o := by
  induction o with
  | zero => omega
  | succ o ih =>
    simp only [sumBelow]
    rcases Nat.lt_or_ge i1 o with hlt | hge
    · have ih' := ih hlt (fun i hi => hle i (by omega))
      have hlast := hle o (by omega)
      omega
    · have hi_eq : i1 = o := by omega
      rw [hi_eq] at hbump
      have hsum : ∀ k, (∀ i, i < k → g i ≤ h i) → sumBelow g k ≤ sumBelow h k := by
        intro k hk
        induction k with
        | zero => simp [sumBelow]
        | succ k ihk =>
          simp only [sumBelow]
          have h1 := ihk (fun i hi => hk i (by omega))
          have h2 := hk k (by omega)
          omega
      have hsub := hsum o (fun i hi => hle i (by omega))
      omega

private theorem odd_gt_one_popcount_ge_two_25e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hz2_pos : 1 ≤ z / 2 := by omega
  have hpop2 : 1 ≤ popcount (z / 2) := by
    refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 1 ≤ popcount m) (z / 2) ?_ hz2_pos
    intro m ih hm
    rw [popcount_step m (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have := ih (m / 2) (by omega) (by omega)
      omega
    · omega
  rw [popcount_step z (by omega)]
  omega

private theorem iterSyracuse_mod_period_25e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
    ∀ m, iterSyracuse (m + o) x = iterSyracuse m x ∧ iterSyracuse m x = iterSyracuse (m % o) x := by
  have hper : ∀ m, iterSyracuse (m + o) x = iterSyracuse m x := by
    intro m
    rw [Nat.add_comm m o, iterSyracuse_add, hcyc]
  have hmul : ∀ q, iterSyracuse (o * q) x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iterSyracuse_add, ih, hcyc]
  intro m
  refine ⟨hper m, ?_⟩
  have hdm : o * (m / o) + m % o = m := Nat.div_add_mod m o
  calc
    iterSyracuse m x = iterSyracuse (o * (m / o) + m % o) x := by rw [hdm]
    _ = iterSyracuse (m % o) (iterSyracuse (o * (m / o)) x) := iterSyracuse_add _ _ x
    _ = iterSyracuse (m % o) x := by rw [hmul]

private theorem iterSyracuse_pos_25e (k x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem val2_halving_iterCollatz_25e :
    ∀ (z : Nat), 1 ≤ z → iterCollatz (val2 z) z = oddPart z := by
  intro z hz
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ihm hm
  rw [val2, oddPart]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; simp [hc.2]
    have ih' := ihm (m / 2) (by omega) (by omega)
    change iterCollatz (val2 (m / 2) + 1) m = oddPart (m / 2)
    rw [Nat.add_comm (val2 (m / 2)) 1, iterCollatz_add]
    change iterCollatz (val2 (m / 2)) (collatzStep m) = oddPart (m / 2)
    rw [hstep]
    exact ih'
  · rfl

private theorem syracuseStep_embeds_collatz_25e (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    iterCollatz (1 + val2 (3 * n + 1)) n = syracuseStep n := by
  have hc1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact val2_halving_iterCollatz_25e (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_25e :
    ∀ (k n : Nat), 1 ≤ n → n % 2 = 1 →
      ∃ d, iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ _ _; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n hn hodd
    have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
    obtain ⟨d2, hd2⟩ := ih (syracuseStep n) hs_pos hs_odd
    exact ⟨1 + val2 (3 * n + 1) + d2,
      by rw [iterCollatz_add, syracuseStep_embeds_collatz_25e n hn hodd]; exact hd2⟩

private theorem amortized_popcount_cycle_bound_25e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    3 * o + 7 ≤ sumPopcountSyracuse o x := by
  have hm24 := master_phase24_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv
  have hall_16m : ∀ i, 16777217 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_25e i x hx_pos hx_odd
    rw [← hd]
    exact (hm24.1 d).1
  obtain ⟨k0, hk0_odd, hk0_pop⟩ := hm24.2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_25e _ hk0_odd, oddPart_of_odd_25e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_25e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let i1 := (i0 + (o - 3 % o)) % o
  have hi1_lt : i1 < o := Nat.mod_lt _ ho
  have hi1_shift : iterSyracuse (i1 + 3) x = iterSyracuse i0 x := by
    have hmlt : 3 % o < o := Nat.mod_lt 3 ho
    have h3div : (o - 3 % o + 3) % o = 0 := by
      have hdm := Nat.div_add_mod 3 o
      have : o - 3 % o + 3 = o * (3 / o + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [this, Nat.mul_mod_right]
    have hmod_eq : (i1 + 3) % o = i0 := by
      dsimp [i1]
      rw [Nat.mod_add_mod, Nat.add_assoc]
      calc
        (i0 + (o - 3 % o + 3)) % o = (i0 % o + (o - 3 % o + 3) % o) % o := Nat.add_mod _ _ o
        _ = (i0 % o + 0) % o := by rw [h3div]
        _ = i0 := by rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi0_lt]
    have hper := (iterSyracuse_mod_period_25e o x ho hcyc_syr (i1 + 3)).2
    rw [hper, hmod_eq]
  let f : Nat → Nat := fun i => popcount (iterSyracuse i x) + isPop2_25e (iterSyracuse i x)
  let g : Nat → Nat := fun i => 3 + 2 * isPop2_25e (iterSyracuse i x)
  have hper_f : ∀ i, f (i + o) = f i := by
    intro i
    dsimp [f]
    rw [(iterSyracuse_mod_period_25e o x ho hcyc_syr i).1]
  have hshift := sumBelow_shift3_periodic_25e f o hper_f
  have hstep_le : ∀ i, g i ≤ f (i + 3) := by
    intro i
    let z := iterSyracuse i x
    let w := iterSyracuse (i + 3) x
    have hw_eq : w = iterSyracuse 3 z := by
      dsimp [w, z]
      exact iterSyracuse_add i 3 x
    have hz_ge : 16777217 ≤ z := hall_16m i
    have hw_ge : 16777217 ≤ w := hall_16m (i + 3)
    have hz_odd : z % 2 = 1 := iterSyracuse_odd i x hx_odd
    have hw_odd : w % 2 = 1 := iterSyracuse_odd (i + 3) x hx_odd
    dsimp [g, f]
    change 3 + 2 * isPop2_25e z ≤ popcount w + isPop2_25e w
    by_cases hpz : popcount z = 2
    · obtain ⟨a, _, hza⟩ := popcount_eq_two_odd z hz_odd hpz
      have ha7 : 7 ≤ a := by
        rcases Nat.lt_or_ge a 7 with hlt | hge
        · exfalso
          have hpow : 2 ^ a ≤ 64 := by
            have h6 : a ≤ 6 := by omega
            have hl := pow_le_pow_exp_25e (b := 2) (by decide) h6
            have h26 : (2 : Nat) ^ 6 = 64 := rfl
            omega
          omega
        · exact hge
      have h5 := (iterSyracuse_three_two_pow_add_one a ha7).2
      rw [← hza, ← hw_eq] at h5
      have his_z : isPop2_25e z = 1 := by simp [isPop2_25e, hpz]
      have his_w : isPop2_25e w = 0 := by simp [isPop2_25e, h5]
      rw [his_z, his_w, h5]
      omega
    · have his_z : isPop2_25e z = 0 := by
        dsimp [isPop2_25e]
        have hbeq : (popcount z == 2) = false := beq_false_of_ne hpz
        simp [hbeq]
      have hpw_ge2 : 2 ≤ popcount w := odd_gt_one_popcount_ge_two_25e w hw_odd (by omega)
      by_cases hpw2 : popcount w = 2
      · have his_w : isPop2_25e w = 1 := by simp [isPop2_25e, hpw2]
        rw [his_z, his_w, hpw2]
        omega
      · have hpw3 : 3 ≤ popcount w := by omega
        rw [his_z]
        omega
  have hbump : g i1 + 7 ≤ f (i1 + 3) := by
    let z := iterSyracuse i1 x
    let w := iterSyracuse (i1 + 3) x
    have hw_pop10 : 10 ≤ popcount w := by dsimp [w]; rw [hi1_shift]; exact hi0_pop
    have hpz_ne2 : popcount z ≠ 2 := by
      intro hpz
      obtain ⟨a, _, hza⟩ := popcount_eq_two_odd z (iterSyracuse_odd i1 x hx_odd) hpz
      have hz_ge : 16777217 ≤ z := hall_16m i1
      have ha7 : 7 ≤ a := by
        rcases Nat.lt_or_ge a 7 with hlt | hge
        · exfalso
          have h6 : a ≤ 6 := by omega
          have hl := pow_le_pow_exp_25e (b := 2) (by decide) h6
          have h26 : (2 : Nat) ^ 6 = 64 := rfl
          omega
        · exact hge
      have h5 := (iterSyracuse_three_two_pow_add_one a ha7).2
      rw [← hza, ← iterSyracuse_add i1 3 x] at h5
      change popcount w = 5 at h5
      omega
    have his_z : isPop2_25e z = 0 := by
      dsimp [isPop2_25e]
      have hbeq : (popcount z == 2) = false := beq_false_of_ne hpz_ne2
      simp [hbeq]
    dsimp [g, f]
    change 3 + 2 * isPop2_25e z + 7 ≤ popcount w + isPop2_25e w
    rw [his_z]
    omega
  have hsum_ineq := sumBelow_le_add_bump_25e g (fun i => f (i + 3)) o i1 7 hi1_lt
    (fun i _ => hstep_le i) hbump
  rw [hshift] at hsum_ineq
  have hg_sum : sumBelow g o = 3 * o + 2 * sumBelow (fun i => isPop2_25e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow (fun i => 3 + 2 * isPop2_25e (iterSyracuse i x)) k =
        3 * k + 2 * sumBelow (fun i => isPop2_25e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        simp only [sumBelow] at ih ⊢
        omega
    exact aux o
  have hf_sum : sumBelow f o = sumPopcountSyracuse o x + sumBelow (fun i => isPop2_25e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow (fun i => popcount (iterSyracuse i x) + isPop2_25e (iterSyracuse i x)) k =
        sumBelow (fun i => popcount (iterSyracuse i x)) k +
          sumBelow (fun i => isPop2_25e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        simp only [sumBelow] at ih ⊢
        omega
    exact aux o
  rw [hg_sum, hf_sum] at hsum_ineq
  omega

private def ScaledBounds25e (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds25e (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds25e (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_25e {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds25e B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds25e B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds25e ScaledBounds25e at hP ⊢
  obtain ⟨h1, h2⟩ := hP
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul h1 h1
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hlo
    have hL : (B2 ^ p * B2 ^ p) * (P2lo * D) = ((B2 ^ p * B2 ^ p) * P2lo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM1 : (B2 ^ p * B2 ^ p) * (Plo * Plo) = (B2 ^ p * Plo) * (B2 ^ p * Plo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    rw [hL] at hm2
    rw [← hM1, hR1] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul h2 h2
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hhi
    have hL1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    have hM1 : (B2 ^ p * Phi) * (B2 ^ p * Phi) = (B2 ^ p * B2 ^ p) * (Phi * Phi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B2 ^ p * B2 ^ p) * (P2hi * D) = ((B2 ^ p * B2 ^ p) * P2hi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL1, hM1] at hm
    rw [hR1] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem scaled_pow_succ_25e {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds25e B2 B1 p q D Plo Phi)
    (h1 : PowBounds25e B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds25e B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds25e ScaledBounds25e at hP h1 ⊢
  obtain ⟨hP_lo, hP_hi⟩ := hP
  obtain ⟨h1_lo, h1_hi⟩ := h1
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul hP_lo h1_lo
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hlo
    have hL : (B2 ^ p * B2 ^ p1) * (Pnlo * D) = ((B2 ^ p * B2 ^ p1) * Pnlo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM : (B2 ^ p * B2 ^ p1) * (Plo * R1lo) = (B2 ^ p * Plo) * (B2 ^ p1 * R1lo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    rw [hL, hM] at hm2
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul hP_hi h1_hi
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hhi
    have hL : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    have hM : (B2 ^ p * Phi) * (B2 ^ p1 * R1hi) = (B2 ^ p * B2 ^ p1) * (Phi * R1hi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B2 ^ p * B2 ^ p1) * (Pnhi * D) = ((B2 ^ p * B2 ^ p1) * Pnhi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hM] at hm
    rw [hR] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem cf_propagate_from_pow_25e
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds25e B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds25e B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds25e B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds25e ScaledBounds25e at h0 ha ⊢
  obtain ⟨h0_lo, h0_hi⟩ := h0
  obtain ⟨ha_lo, ha_hi⟩ := ha
  refine ⟨?_, ?_⟩
  · have hprod := Nat.mul_le_mul h0_lo ha_hi
    have hL : (B1 ^ q0 * R0lo) * (B1 ^ qa * D) = B1 ^ q2 * (R0lo * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    have hR : (B2 ^ p0 * D) * (B2 ^ pa * Pahi) = (B2 ^ p2 * D) * Pahi := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left (B1 ^ q2) hr_lo
    rw [← Nat.mul_assoc] at hs1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hs1 hprod) hPahi
  · have hprod := Nat.mul_le_mul h0_hi ha_lo
    have hL : (B2 ^ p0 * D) * (B2 ^ pa * Palo) = (B2 ^ p2 * D) * Palo := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    have hR : (B1 ^ q0 * R0hi) * (B1 ^ qa * D) = B1 ^ q2 * (R0hi * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hR2 : B1 ^ q2 * (R2hi * Palo) = (B1 ^ q2 * R2hi) * Palo := (Nat.mul_assoc _ _ _).symm
    rw [hR2] at hs2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprod hs2) hPalo

private abbrev D128_25e : Nat := 340282366920938463463374607431768211456

private theorem c12_128_25e :
    PowBounds25e 3 2 111202 176251 D128_25e
      340281141834084014734791975606643112866 340281141834084014734791975606643112867 := by
  exact ⟨by decide, by decide⟩

private theorem c13_128_25e :
    PowBounds25e 2 3 301994 190537 D128_25e
      340282344970173444125912616851586510561 340282344970173444125912616851586510562 := by
  exact ⟨by decide, by decide⟩

private theorem p13_2_25e :
    PowBounds25e 2 3 603988 381074 D128_25e
      340282323019409840777440282380836182020 340282323019409840777440282380836182023 :=
  scaled_pow_double_25e (by decide) (by decide) (by decide) c13_128_25e (by decide) (by decide)

private theorem p13_3_25e :
    PowBounds25e 2 3 905982 571611 D128_25e
      340282301068647653417866262108788328282 340282301068647653417866262108788328287 :=
  scaled_pow_succ_25e (by decide) (by decide) (by decide) p13_2_25e c13_128_25e (by decide) (by decide)

private theorem p13_6_25e :
    PowBounds25e 2 3 1811964 1143222 D128_25e
      340282235216369587271620667465954213636 340282235216369587271620667465954213647 :=
  scaled_pow_double_25e (by decide) (by decide) (by decide) p13_3_25e (by decide) (by decide)

private theorem p13_12_25e :
    PowBounds25e 2 3 3623928 2286444 D128_25e
      340282103511851686667052806248358606687 340282103511851686667052806248358606710 :=
  scaled_pow_double_25e (by decide) (by decide) (by decide) p13_6_25e (by decide) (by decide)

private theorem p13_13_25e :
    PowBounds25e 2 3 3925922 2476981 D128_25e
      340282081561103659191438124169538388802 340282081561103659191438124169538388827 :=
  scaled_pow_succ_25e (by decide) (by decide) (by decide) p13_12_25e c13_128_25e (by decide) (by decide)

private theorem p13_26_25e :
    PowBounds25e 2 3 7851844 4953962 D128_25e
      340281796201508156873512208106044991309 340281796201508156873512208106044991360 :=
  scaled_pow_double_25e (by decide) (by decide) (by decide) p13_13_25e (by decide) (by decide)

private theorem p13_27_25e :
    PowBounds25e 2 3 8153838 5144499 D128_25e
      340281774250779953220095170704001345724 340281774250779953220095170704001345777 :=
  scaled_pow_succ_25e (by decide) (by decide) (by decide) p13_26_25e c13_128_25e (by decide) (by decide)

private theorem p13_54_25e :
    PowBounds25e 2 3 16307676 10288998 D128_25e
      340281181581653697218982118403749877978 340281181581653697218982118403749878085 :=
  scaled_pow_double_25e (by decide) (by decide) (by decide) p13_27_25e (by decide) (by decide)

private theorem p13_55_25e :
    PowBounds25e 2 3 16609670 10479535 D128_25e
      340281159630965141156251429630770200017 340281159630965141156251429630770200126 :=
  scaled_pow_succ_25e (by decide) (by decide) (by decide) p13_54_25e c13_128_25e (by decide) (by decide)

private theorem c14_128_25e :
    PowBounds25e 3 2 10590737 16785921 D128_25e
      340282349123994195150181743323958472381 340282349123994195150181743323958472492 :=
  cf_propagate_from_pow_25e (by decide) (by decide) (by decide) (by decide) (by decide)
    c12_128_25e p13_55_25e (by decide) (by decide)

private theorem mul_bound_lt_25e {X Y lo D : Nat}
    (h1 : Y * D ≤ X * lo) (h2 : lo < D) (hX : 0 < X) : Y < X :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 hX))

/-- Strict Continued-Fraction Convergent `c[14] = (10,590,737, 16,785,921)`:
    `2 ^ 16,785,921 < 3 ^ 10,590,737` proved via `128`-bit binary-squaring propagation. -/
theorem conv_10590737_16785921 : 2 ^ 16785921 < 3 ^ 10590737 :=
  @mul_bound_lt_25e (3 ^ 10590737) (2 ^ 16785921)
    340282349123994195150181743323958472492 D128_25e
    c14_128_25e.2 (by decide) (one_le_pow_pos 3 10590737 (by decide))

private theorem iterSyracuse_embeds_collatz_pos_25e (k n : Nat) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d, 1 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  have hk_split : k = 1 + (k - 1) := by omega
  have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
  have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
  obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_25e (k - 1) (syracuseStep n) hs_pos hs_odd
  refine ⟨1 + val2 (3 * n + 1) + d2, by omega, ?_⟩
  rw [iterCollatz_add, syracuseStep_embeds_collatz_25e n hn hodd, hd2]
  have hstep : iterSyracuse (1 + (k - 1)) n = iterSyracuse (k - 1) (syracuseStep n) :=
    iterSyracuse_add 1 (k - 1) n
  rw [← hstep, ← hk_split]

private theorem sumPopcountMul3_le_25e (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

/-- Sharpened `c[14] = (10590737, 16785921)` Kummer Cycle Carry-Runs & Amortized `4 * o + 7` Carry Law:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 16,777,217` whose
    `oddSteps p n`-step Syracuse orbit simultaneously obeys:
    * **`3 * oddSteps p n + 7 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    * **`6,195,184 * oddSteps p n + 1 ≤ 10,590,737 * sumOnesRuns (oddSteps p n) x`**
    * **`4 * oddSteps p n + 7 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem nontrivial_cycle_carry_and_runs_10590737 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      3 * oddSteps p n + 7 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      6195184 * oddSteps p n + 1 ≤ 10590737 * sumOnesRuns (oddSteps p n) x ∧
      4 * oddSteps p n + 7 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx16m, hsy_eq, hval_eq, _, _⟩ :=
    nontrivial_cycle_carry_and_runs_111202 n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ :=
    iterSyracuse_embeds_collatz_pos_25e (oddSteps p n) x hodd_pos (by omega) hxodd
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hpop : 3 * oddSteps p n + 7 ≤ sumPopcountSyracuse (oddSteps p n) x :=
    amortized_popcount_cycle_bound_25e (oddSteps p n) x d_emb hodd_pos hd_pos (by omega)
      hxodd hsy_eq hcol_cyc (by omega)
  have hcar : 4 * oddSteps p n + 7 ≤
      sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
    omega
  have he_le : evenSteps p n ≤ oddSteps p n + sumOnesRuns (oddSteps p n) x := by
    have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
    have hmul := sumPopcountMul3_le_25e (oddSteps p n) x
    omega
  have hratio := cycle_ratio_bound n p hn hp hcyc
  have hgap : 16785921 * oddSteps p n + 1 ≤ 10590737 * evenSteps p n :=
    stern_brocot_lower_conv_step 10590737 16785921 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_10590737_16785921 hratio
  have hruns_c14 : 6195184 * oddSteps p n + 1 ≤ 10590737 * sumOnesRuns (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx16m, hsy_eq, hval_eq, hpop, hruns_c14, hcar⟩

/-- Global (`2²⁴`) Syracuse Cycle Hamming-Weight, Ones-Runs, and `49,111`-Carry Floor:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 16,777,217` satisfying:
    * **`36,835 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    * **`7,181 ≤ sumOnesRuns (oddSteps p n) x`**
    * **`49,111 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem syracuse_cycle_runs_and_carries_49k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      36835 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      7181 ≤ sumOnesRuns (oddSteps p n) x ∧
      49111 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have hm24 := master_phase24_cycle_obstructions n p hn hp hcyc hnontriv
  have ho_ge : 12276 ≤ oddSteps p n := hm24.2.1.1
  obtain ⟨x, hxodd, hx16m, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_carry_and_runs_10590737 n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx16m, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` Centillion `(4/3)×` Carry & `c[14]` Runs Upgrade:
    every closed `m ≤ 18`-circuit cycle `(n, p)` rotates to an odd vertex `x ≥ 16,777,217` with:
    * **`sumPopcountSyracuse ≥ 5.736 × 10³⁰³`** (`3 * A_c + 7`)
    * **`sumOnesRuns ≥ 1.118 × 10³⁰³`** (`c[14]` ratio)
    * **`sumMul3Carries + sumSyracuseVal ≥ 7.648 × 10³⁰³`** (`4 * A_c + 7`). -/
theorem m_le_18_cycle_runs_and_carries_centillion_4x_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925904 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964538 ≤
        sumOnesRuns (oddSteps p n) x ∧
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901203 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx16m, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_carry_and_runs_10590737 n p hn hp hcyc hnontriv
  have hpop_eq :
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925904 =
        3 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 7 := by
    decide
  have hpop_lo :
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925904 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    rw [hpop_eq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hA_c) 7) hpop
  have h14_runs :
      10590737 * 1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964537 <
        10590737 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        10590737 * 1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964537 <
          6195184 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm :
        6195184 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 ≤
          6195184 * oddSteps p n + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 6195184 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964538 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h14_runs
  have hcar_eq :
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901203 =
        4 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 7 := by
    decide
  have hcar_lo :
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901203 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    rw [hcar_eq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hA_c) 7) hcar
  exact ⟨x, hxodd, hx16m, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩

/-- Master Phase 25 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase24_cycle_obstructions` across all Phase 25 tracks:
    1. Every iterate obeys **`16,777,217 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`31,733 ≤ p`** (`12,276 ≤ oddSteps ∧ 19,457 ≤ evenSteps`),
       Hamming weight **`10 ≤ popcount`**, and **`36,835` / `7,181` / `49,111`**
       amortized popcount-3 / ones-runs / carry-conservation cycle floors;
    3. Phase 23/24 `m ≤ 1,037 / 305 / 183 / 61 / 18` Centillion bounds;
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`) across
       arbitrary circuit lengths `m` (replacing Phase 24's `2`-circuit specialization). -/
theorem master_phase25_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 16777217 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (12276 ≤ oddSteps p n ∧ 19457 ≤ evenSteps p n ∧ 31733 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      36835 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      7181 ≤ sumOnesRuns (oddSteps p n) x ∧
      49111 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
    (∀ cs : List (Nat × Nat), ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → AllTroughsExactVal2 cs n) := by
  have hm24 := master_phase24_cycle_obstructions n p hn hp hcyc hnontriv
  have h49k := syracuse_cycle_runs_and_carries_49k_floor n p hn hp hcyc hnontriv
  refine ⟨hm24.1, hm24.2.1, hm24.2.2.1, h49k, hm24.2.2.2.2.1, hm24.2.2.2.2.2.1,
    hm24.2.2.2.2.2.2.1, hm24.2.2.2.2.2.2.2.1, hm24.2.2.2.2.2.2.2.2.1, ?_⟩
  intro cs hv _
  exact m_circuit_all_troughs_exact_val2 cs n hv

end CollatzLean
