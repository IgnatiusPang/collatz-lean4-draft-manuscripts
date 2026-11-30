import CollatzLean.StreamSieve33M
import CollatzLean.Convergent33M2075
import CollatzLean.SixAdicProductCRT
import CollatzLean.PopcountThreeClassification

namespace CollatzLean

/-!
# Phase 26E: Half-Integer `7/2` Popcount Law, `(9/2)o` Carry Lower Bound, & Master Phase 26 Synthesis

Synthesizes all five Phase 26 tracks (`StreamSieve33M`, `Convergent33M2075`, `SixAdicProductCRT`,
`PopcountThreeClassification`, and `HalfIntegerCarrySynthesis`):

1. **Amortized Half-Integer `7/2` Popcount & `(9/2)` Carry Law:**
   Combines `iterSyracuse_three_two_pow_add_one` (`pop = 2 ↦ 5` in 3 steps) with Phase 26D's
   complete 11-regime `odd_popcount_three_three_step_bounds` (`pop = 3 ↦ [4, 9]` in 3 steps) via
   the dual potential `f = 2 * s₂ + 3 * [s₂=2] + [s₂=3]` and `g = 7 + 3 * [s₂=2] + [s₂=3]` around
   any nontrivial cycle above `2^25 = 33,554,432` to prove unconditionally:
   * **`7 * o + 13 ≤ 2 * sumPopcountSyracuse o x`** (`amortized s₂ ≥ 3.5 + 6.5/o`)
   * **`9 * o + 13 ≤ 2 * (sumMul3Carries o x + sumSyracuseVal o x)`**.
2. **Global (`2^25 = 33,554,432`) & Centillion `(9/2)×` Carry Upgrades:**
   * `syracuse_cycle_runs_and_carries_64k_floor`: upgrades Phase 25's `(36,835, 7,181, 49,111)` to
     **`(49,955 popcount, 8,348 runs, 64,226 carries)`** (`14,271 ≤ oddSteps`).
   * `m_le_18_cycle_runs_and_carries_centillion_9half_floor`: upgrades `m ≤ 18` Centillion
     carries from `7.648 × 10³⁰³` (`4 * A_c + 7`) to **`8.604 × 10³⁰³`** (`(9 * A_c + 14) / 2`)
     and odd popcount sum to **`6.692 × 10³⁰³`**.
3. **`master_phase26_cycle_obstructions`:**
   Master synthesis uniting `33,554,433 ≤ T^j(n)`, `{2, 3, 6^⊥}` drift splitting, `36,890 ≤ p`,
   `(49,955, 8,348, 64,226)` global carry/runs floors, doubled `m ≤ 2,075 / 610 / 366 / 122 / 18`
   circuit bounds, and universal `AllTroughsExactVal2 cs n`.
-/

set_option exponentiation.threshold 20000000

private theorem pow_le_pow_exp_26e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_26e (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_26e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_26e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_26e :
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

private theorem syracuseStep_embeds_collatz_26e (n : Nat) (hn : 1 ≤ n) (_hodd : n % 2 = 1) :
    iterCollatz (1 + val2 (3 * n + 1)) n = syracuseStep n := by
  have hc1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact val2_halving_iterCollatz_26e (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_26e :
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
      by rw [iterCollatz_add, syracuseStep_embeds_collatz_26e n hn hodd]; exact hd2⟩

private theorem iterSyracuse_embeds_collatz_pos_26e (k n : Nat) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d, 1 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  have hk_split : k = 1 + (k - 1) := by omega
  have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
  have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
  obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_26e (k - 1) (syracuseStep n) hs_pos hs_odd
  refine ⟨1 + val2 (3 * n + 1) + d2, by omega, ?_⟩
  rw [iterCollatz_add, syracuseStep_embeds_collatz_26e n hn hodd, hd2]
  have hstep : iterSyracuse (1 + (k - 1)) n = iterSyracuse (k - 1) (syracuseStep n) :=
    iterSyracuse_add 1 (k - 1) n
  rw [← hstep, ← hk_split]

private def isPop2_26e (z : Nat) : Nat :=
  if popcount z == 2 then 1 else 0

private def isPop3_26e (z : Nat) : Nat :=
  if popcount z == 3 then 1 else 0

private theorem odd_gt_one_popcount_ge_two_26e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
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

private theorem sumBelow_shift1_periodic_26e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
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

private theorem sumBelow_shift3_periodic_26e (f : Nat → Nat) (o : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + 3)) o = sumBelow f o := by
  have s1 := sumBelow_shift1_periodic_26e (fun i => f (i + 2)) o
    (by rw [Nat.add_comm o 2]; exact hper 2)
  have s2 := sumBelow_shift1_periodic_26e (fun i => f (i + 1)) o
    (by rw [Nat.add_comm o 1]; exact hper 1)
  have s3 := sumBelow_shift1_periodic_26e f o (by simpa [Nat.zero_add] using hper 0)
  have h12 : (fun i => f (i + 3)) = (fun i => f (i + 1 + 2)) := by
    funext i; congr 1
  have h23 : (fun i => f (i + 2)) = (fun i => f (i + 1 + 1)) := by
    funext i; congr 1
  rw [h12, s1]
  rw [h23, s2]
  exact s3

private theorem sumBelow_le_add_bump_26e (g h : Nat → Nat) (o i1 B : Nat)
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

private theorem amortized_half_integer_popcount_cycle_bound_26e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    7 * o + 13 ≤ 2 * sumPopcountSyracuse o x := by
  have hm24 := master_phase24_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv
  have hall_16m : ∀ i, 16777217 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_26e i x hx_pos hx_odd
    rw [← hd]
    exact (hm24.1 d).1
  obtain ⟨k0, hk0_odd, hk0_pop⟩ := hm24.2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_26e _ hk0_odd, oddPart_of_odd_26e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_26e o x ho hcyc_syr m0).2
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
    have hper := (iterSyracuse_mod_period_26e o x ho hcyc_syr (i1 + 3)).2
    rw [hper, hmod_eq]
  let f : Nat → Nat := fun i =>
    2 * popcount (iterSyracuse i x) + 3 * isPop2_26e (iterSyracuse i x) +
      isPop3_26e (iterSyracuse i x)
  let g : Nat → Nat := fun i =>
    7 + 3 * isPop2_26e (iterSyracuse i x) + isPop3_26e (iterSyracuse i x)
  have hper_f : ∀ i, f (i + o) = f i := by
    intro i
    dsimp [f]
    rw [(iterSyracuse_mod_period_26e o x ho hcyc_syr i).1]
  have hshift := sumBelow_shift3_periodic_26e f o hper_f
  have pop2_ge_a7 : ∀ z, 16777217 ≤ z → z % 2 = 1 → popcount z = 2 →
      popcount (iterSyracuse 3 z) = 5 := by
    intro z hz_ge hz_odd hpz
    obtain ⟨a, _, hza⟩ := popcount_eq_two_odd z hz_odd hpz
    have ha7 : 7 ≤ a := by
      rcases Nat.lt_or_ge a 7 with hlt | hge
      · exfalso
        have h6 : a ≤ 6 := by omega
        have hl := pow_le_pow_exp_26e (b := 2) (by decide) h6
        have h26 : (2 : Nat) ^ 6 = 64 := rfl
        omega
      · exact hge
    have h5 := (iterSyracuse_three_two_pow_add_one a ha7).2
    rw [← hza] at h5
    exact h5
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
    change 7 + 3 * isPop2_26e z + isPop3_26e z ≤
      2 * popcount w + 3 * isPop2_26e w + isPop3_26e w
    by_cases hpz2 : popcount z = 2
    · have h5 : popcount w = 5 := by rw [hw_eq]; exact pop2_ge_a7 z hz_ge hz_odd hpz2
      have hiz2 : isPop2_26e z = 1 := by simp [isPop2_26e, hpz2]
      have hiz3 : isPop3_26e z = 0 := by simp [isPop3_26e, hpz2]
      have hiw2 : isPop2_26e w = 0 := by simp [isPop2_26e, h5]
      have hiw3 : isPop3_26e w = 0 := by simp [isPop3_26e, h5]
      rw [hiz2, hiz3, hiw2, hiw3, h5]
      decide
    · have hiz2 : isPop2_26e z = 0 := by
        dsimp [isPop2_26e]
        have hbeq : (popcount z == 2) = false := beq_false_of_ne hpz2
        simp [hbeq]
      by_cases hpz3 : popcount z = 3
      · have h3bnd := odd_popcount_three_three_step_bounds z (by omega) hz_odd hpz3
        rw [← hw_eq] at h3bnd
        have hiz3 : isPop3_26e z = 1 := by simp [isPop3_26e, hpz3]
        have hiw2 : isPop2_26e w = 0 := by
          dsimp [isPop2_26e]
          have hbeq : (popcount w == 2) = false := beq_false_of_ne (by omega)
          simp [hbeq]
        have hiw3 : isPop3_26e w = 0 := by
          dsimp [isPop3_26e]
          have hbeq : (popcount w == 3) = false := beq_false_of_ne (by omega)
          simp [hbeq]
        rw [hiz2, hiz3, hiw2, hiw3]
        omega
      · have hiz3 : isPop3_26e z = 0 := by
          dsimp [isPop3_26e]
          have hbeq : (popcount z == 3) = false := beq_false_of_ne hpz3
          simp [hbeq]
        have hpw_ge2 : 2 ≤ popcount w := odd_gt_one_popcount_ge_two_26e w hw_odd (by omega)
        rw [hiz2, hiz3]
        by_cases hpw2 : popcount w = 2
        · have hiw2 : isPop2_26e w = 1 := by simp [isPop2_26e, hpw2]
          have hiw3 : isPop3_26e w = 0 := by simp [isPop3_26e, hpw2]
          rw [hiw2, hiw3, hpw2]
          decide
        · by_cases hpw3 : popcount w = 3
          · have hiw2 : isPop2_26e w = 0 := by simp [isPop2_26e, hpw3]
            have hiw3 : isPop3_26e w = 1 := by simp [isPop3_26e, hpw3]
            rw [hiw2, hiw3, hpw3]
            decide
          · have hpw4 : 4 ≤ popcount w := by omega
            omega
  have hbump : g i1 + 13 ≤ f (i1 + 3) := by
    let z := iterSyracuse i1 x
    let w := iterSyracuse (i1 + 3) x
    have hw_eq : w = iterSyracuse 3 z := by
      dsimp [w, z]
      exact iterSyracuse_add i1 3 x
    have hz_ge : 16777217 ≤ z := hall_16m i1
    have hz_odd : z % 2 = 1 := iterSyracuse_odd i1 x hx_odd
    have hw_pop10 : 10 ≤ popcount w := by dsimp [w]; rw [hi1_shift]; exact hi0_pop
    have hpz_ne2 : popcount z ≠ 2 := by
      intro hpz
      have h5 := pop2_ge_a7 z hz_ge hz_odd hpz
      rw [← hw_eq] at h5
      omega
    have hpz_ne3 : popcount z ≠ 3 := by
      intro hpz
      have h3bnd := (odd_popcount_three_three_step_bounds z (by omega) hz_odd hpz).2
      rw [← hw_eq] at h3bnd
      omega
    have hiz2 : isPop2_26e z = 0 := by
      dsimp [isPop2_26e]
      have hbeq : (popcount z == 2) = false := beq_false_of_ne hpz_ne2
      simp [hbeq]
    have hiz3 : isPop3_26e z = 0 := by
      dsimp [isPop3_26e]
      have hbeq : (popcount z == 3) = false := beq_false_of_ne hpz_ne3
      simp [hbeq]
    dsimp [g, f]
    change 7 + 3 * isPop2_26e z + isPop3_26e z + 13 ≤
      2 * popcount w + 3 * isPop2_26e w + isPop3_26e w
    rw [hiz2, hiz3]
    omega
  have hsum_ineq := sumBelow_le_add_bump_26e g (fun i => f (i + 3)) o i1 13 hi1_lt
    (fun i _ => hstep_le i) hbump
  rw [hshift] at hsum_ineq
  have hg_sum :
      sumBelow g o = 7 * o +
        3 * sumBelow (fun i => isPop2_26e (iterSyracuse i x)) o +
        sumBelow (fun i => isPop3_26e (iterSyracuse i x)) o := by
    have aux : ∀ k,
        sumBelow (fun i => 7 + 3 * isPop2_26e (iterSyracuse i x) + isPop3_26e (iterSyracuse i x)) k =
          7 * k + 3 * sumBelow (fun i => isPop2_26e (iterSyracuse i x)) k +
            sumBelow (fun i => isPop3_26e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        simp only [sumBelow] at ih ⊢
        omega
    exact aux o
  have hf_sum :
      sumBelow f o = 2 * sumPopcountSyracuse o x +
        3 * sumBelow (fun i => isPop2_26e (iterSyracuse i x)) o +
        sumBelow (fun i => isPop3_26e (iterSyracuse i x)) o := by
    have aux : ∀ k,
        sumBelow (fun i => 2 * popcount (iterSyracuse i x) +
            3 * isPop2_26e (iterSyracuse i x) + isPop3_26e (iterSyracuse i x)) k =
          2 * sumBelow (fun i => popcount (iterSyracuse i x)) k +
            3 * sumBelow (fun i => isPop2_26e (iterSyracuse i x)) k +
            sumBelow (fun i => isPop3_26e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        simp only [sumBelow] at ih ⊢
        omega
    exact aux o
  rw [hg_sum, hf_sum] at hsum_ineq
  omega

/-- Half-Integer `7/2` Popcount, `c[14]` Runs, & `(9/2) * o` Cycle Carry Theorem above `2^25`:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` whose
    `oddSteps p n`-step Syracuse orbit simultaneously obeys:
    * **`7 * oddSteps p n + 13 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x`**
    * **`6,195,184 * oddSteps p n + 1 ≤ 10,590,737 * sumOnesRuns (oddSteps p n) x`**
    * **`9 * oddSteps p n + 13 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_half_int_carry_and_runs_33m (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      7 * oddSteps p n + 13 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x ∧
      6195184 * oddSteps p n + 1 ≤ 10590737 * sumOnesRuns (oddSteps p n) x ∧
      9 * oddSteps p n + 13 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx16m, hsy_eq, hval_eq, _, hruns_c14, _⟩ :=
    nontrivial_cycle_carry_and_runs_10590737 n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ :=
    iterSyracuse_embeds_collatz_pos_26e (oddSteps p n) x hodd_pos (by omega) hxodd
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  have hx33 : 33554433 ≤ x :=
    nontrivial_cycle_all_ge_33554433 x d_emb (by omega) hd_pos hcol_cyc hx_nontriv 0
  have hpop72 : 7 * oddSteps p n + 13 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x :=
    amortized_half_integer_popcount_cycle_bound_26e (oddSteps p n) x d_emb
      hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcar92 :
      9 * oddSteps p n + 13 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hpop72, hruns_c14, hcar92⟩

/-- Global (`2^25 = 33,554,432`) Syracuse Cycle Popcount, Ones-Runs, and `64,226`-Carry Floor:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
    * **`49,955 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    * **`8,348 ≤ sumOnesRuns (oddSteps p n) x`**
    * **`64,226 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem syracuse_cycle_runs_and_carries_64k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      49955 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      64226 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14271 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_36890 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_half_int_carry_and_runs_33m n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx33, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` Centillion `(9/2)×` Carry & `7/2×` Popcount Upgrade:
    every closed `m ≤ 18`-circuit cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` with:
    * **`sumPopcountSyracuse ≥ 6.692 × 10³⁰³`**
    * **`sumOnesRuns ≥ 1.118 × 10³⁰³`**
    * **`sumMul3Carries + sumSyracuseVal ≥ 8.604 × 10³⁰³`**. -/
theorem m_le_18_cycle_runs_and_carries_centillion_9half_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      6692277318545931719347549050897959811452423119873261567760468749640861998219862400991216436078087697898455729811421899431697004381976833305113875613510580944467442959695369463332979894591378866972924431227756321960053530942605801919602298259275790858469972704463909974243839645324382388741901895314413553 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964538 ≤
        sumOnesRuns (oddSteps p n) x ∧
      8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388852 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_half_int_carry_and_runs_33m n p hn hp hcyc hnontriv
  have hpop_num :
      2 * 6692277318545931719347549050897959811452423119873261567760468749640861998219862400991216436078087697898455729811421899431697004381976833305113875613510580944467442959695369463332979894591378866972924431227756321960053530942605801919602298259275790858469972704463909974243839645324382388741901895314413552 <
        7 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 13 := by
    decide
  have hpop_lo :
      6692277318545931719347549050897959811452423119873261567760468749640861998219862400991216436078087697898455729811421899431697004381976833305113875613510580944467442959695369463332979894591378866972924431227756321960053530942605801919602298259275790858469972704463909974243839645324382388741901895314413553 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 7 hA_c) 13
    have h2lt := Nat.lt_of_lt_of_le hpop_num (Nat.le_trans hm hpop)
    exact Nat.lt_of_mul_lt_mul_left h2lt
  have h14_runs :
      10590737 * 1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964537 <
        10590737 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        10590737 * 1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964537 <
          6195184 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 6195184 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221729731578357478651613231356341151800022769018531998569668515786948538919903529318065984228005677091379650743282505791756722773401176636818461127138598061004155876251079834206444391509534359251898180233370033617629022212240468642930764635272163896731685532633061391809499958976701210053964538 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h14_runs
  have hcar_num :
      2 * 8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388851 <
        9 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 13 := by
    decide
  have hcar_lo :
      8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388852 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 9 hA_c) 13
    have h2lt := Nat.lt_of_lt_of_le hcar_num (Nat.le_trans hm hcar)
    exact Nat.lt_of_mul_lt_mul_left h2lt
  exact ⟨x, hxodd, hx33, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩

/-- Master Phase 26 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase25_cycle_obstructions` across every global and circuit-parameterized frontier:
    1. Every iterate obeys **`33,554,433 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`36,890 ≤ p`** (`14,271 ≤ oddSteps ∧ 22,619 ≤ evenSteps`),
       Hamming weight **`10 ≤ popcount`**, and **`49,955` / `8,348` / `64,226`**
       amortized `(7/2)o` popcount / `c[14]` runs / `(9/2)o` carry cycle floors;
    3. Doubled Phase 26 circuit bounds **`m ≤ 2,075`** (`40,328`), **`m ≤ 610`** (`122,703`),
       **`m ≤ 366`** (`205,078`), **`m ≤ 122`** (`492,531`), and **`m ≤ 18`** Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`). -/
theorem master_phase26_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 33554433 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14271 ≤ oddSteps p n ∧ 22619 ≤ evenSteps p n ∧ 36890 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      49955 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      64226 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 2075 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 610 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 366 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 122 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
        totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → AllTroughsExactVal2 cs n) := by
  have hm25 := master_phase25_cycle_obstructions n p hn hp hcyc hnontriv
  have h33 := nontrivial_cycle_all_ge_33554433 n p hn hp hcyc hnontriv
  have hp36 := nontrivial_cycle_min_period_36890 n p hn hp hcyc hnontriv
  have h64k := syracuse_cycle_runs_and_carries_64k_floor n p hn hp hcyc hnontriv
  refine ⟨?_, hp36, hm25.2.2.1, h64k, ?_, ?_, ?_, ?_, hm25.2.2.2.2.2.2.2.2.1, hm25.2.2.2.2.2.2.2.2.2⟩
  · intro j
    have hm1 := hm25.1 j
    exact ⟨h33 j, hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, hm1.2.2.2.2⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_2075_circuits_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_610_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_366_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_122_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).2.2

end CollatzLean
