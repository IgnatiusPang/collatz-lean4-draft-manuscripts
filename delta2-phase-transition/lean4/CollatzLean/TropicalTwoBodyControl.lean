import CollatzLean.SyracuseTwoBodyControl

namespace CollatzLean

/-!
# Phase 59 Milestone 1: Tropical Piecewise-Maximum Control-Lyapunov (`popcount ≤ 8`)

Extends `CollatzLean.SyracuseTwoBodyControl` (`popcount ≤ 6`, Phase 55) past the explicit
`popcount = 7` Phase-55 wall witness **`805,306,399`** (`= 3 * 2^28 + 31 > 2^27`, where `twoBodyPot`
fails to drop across all `1 ≤ k ≤ 8` Syracuse steps) up to **`popcount ≤ 8`** using the pure-kernel
piecewise-maximum tropical 2-body potential:

  `tropicalBonusFrom p a101 a11 := Nat.max (7 * min p 24 + 2 * min a101 24 + 2 * min a11 24)`
                                        `(6 * min p 24 + 3 * min a101 24 + 3 * min a11 24)`
  `tropicalTwoBodyPot n := 16 * bitLen n + 512 - tropicalBonusFrom (popcount n) (adj101Count n) (adj11Count n)`

1. **Packing Identity (`adj101_add_adj11_add_one_le_popcount`):**
   Every positive integer `1 ≤ n` satisfies `adj101Count n + adj11Count n + 1 ≤ popcount n`.
2. **Hard-Wall Separation (`twoBodyPot_fails_on_805306399_and_tropical_drops`):**
   Kernel-verifies that `twoBodyPot (iterSyracuse k 805306399) ≥ twoBodyPot 805306399` for all
   `1 ≤ k ≤ 8`, while `tropicalTwoBodyPot (iterSyracuse 8 805306399) < tropicalTwoBodyPot 805306399`.
3. **All-`popcount ≤ 8` Reflected Closure (`odd_gt_134m_popcount_le_eight_tropical_drop`):**
   Certifies strict decrease within `1 ≤ k ≤ 8` Syracuse steps for every odd `x > 134,217,728` with
   `popcount x ≤ 8`, with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

/-- Exact adjacent `11_2` motif counter on `Nat`. -/
def adj11Count (n : Nat) : Nat :=
  if _h : n < 3 then 0
  else (if n % 4 == 3 then 1 else 0) + adj11Count (n / 2)
termination_by n
decreasing_by omega

def adj11Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n < 3 then 0
    else (if n % 4 == 3 then 1 else 0) + adj11Fuel k (n / 2)

def adj11Fast64 (n : Nat) : Nat :=
  if n < 2 ^ 64 then adj11Fuel 64 n else adj11Count n

private theorem adj11Fuel_eq_adj11Count_59 :
    ∀ (k n : Nat), n < 2 ^ k → adj11Fuel k n = adj11Count n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [adj11Count]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · rw [adj11Fuel, adj11Count]
      simp [hn3]
    · have hge3 : ¬ (n < 3) := by omega
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [adj11Fuel, adj11Count]
      simp only [hge3, ↓reduceIte, ↓reduceDIte]
      rw [ih (n / 2) hdiv_lt]

theorem adj11Fast64_eq_adj11Count (n : Nat) : adj11Fast64 n = adj11Count n := by
  unfold adj11Fast64
  split
  · rename_i hlt
    exact adj11Fuel_eq_adj11Count_59 64 n hlt
  · rfl

private theorem adj11Count_zero : adj11Count 0 = 0 := by
  rw [adj11Count]; simp

private theorem adj11Count_lt_three {n : Nat} (hn : n < 3) : adj11Count n = 0 := by
  rw [adj11Count]; simp [hn]

private theorem adj11Count_step {n : Nat} (hn : 3 ≤ n) :
    adj11Count n = (if n % 4 == 3 then 1 else 0) + adj11Count (n / 2) := by
  rw [adj11Count]
  have hnot : ¬ (n < 3) := by omega
  simp [hnot]

private theorem adj11Count_two_mul (m : Nat) : adj11Count (2 * m) = adj11Count m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h2m : 2 * m < 3 := by omega
    have hm3 : m < 3 := by omega
    rw [adj11Count_lt_three h2m, adj11Count_lt_three hm3]
  · have h2m : 3 ≤ 2 * m := by omega
    rw [adj11Count_step h2m]
    have hmod : (2 * m) % 4 ≠ 3 := by omega
    have hbeq : ((2 * m) % 4 == 3) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj11Count_two_pow_mul (g m : Nat) :
    adj11Count (2 ^ g * m) = adj11Count m := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ g) 2, Nat.mul_assoc, adj11Count_two_mul, ih]

private theorem adj11Count_div_two_le (n : Nat) : adj11Count (n / 2) ≤ adj11Count n := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · have hd : n / 2 < 3 := by omega
    rw [adj11Count_lt_three hd, adj11Count_lt_three hn3]
    exact Nat.le_refl 0
  · rw [adj11Count_step hn3]
    omega

private theorem adj11Count_shift_superadd :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj11Count c0 + adj11Count m ≤ adj11Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz
    simp [adj11Count_zero]
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj11Count_zero, Nat.zero_add, Nat.zero_add, adj11Count_two_pow_mul]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj11Count_zero, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq
          have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj11Count_lt_three (by omega), Nat.zero_add]
          have h4m : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          have hle := adj11Count_div_two_le (1 + 2 ^ 2 * m)
          rw [h4m, adj11Count_two_mul] at hle
          exact hle
        · have hc0_lt_pow : c0 < 2 ^ g := by
            rw [Nat.pow_succ] at hc0
            omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hsum_ge3 : 3 ≤ c0 + 2 ^ (g + 1) * m := by
            have h1 : 1 ≤ 2 ^ (g + 1) := one_le_pow_pos 2 _ (by decide)
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj11Count_step hsum_ge3, hhalf_eq]
          rcases Nat.lt_or_ge c0 3 with hc0_lt3 | hc0_ge3
          · rw [adj11Count_lt_three hc0_lt3, Nat.zero_add]
            omega
          · have hmod4 : (c0 + 2 ^ (g + 1) * m) % 4 = c0 % 4 := by
              have h4dvd : 4 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 2 + (g - 1) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 1), by rfl⟩
              rcases h4dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj11Count_step hc0_ge3, hmod4]
            omega

private theorem adj101Count_lt_five_59 {n : Nat} (hn : n < 5) : adj101Count n = 0 := by
  rw [adj101Count]; simp [hn]

private theorem adj101Count_step_59 {n : Nat} (hn : 5 ≤ n) :
    adj101Count n = (if n % 8 == 5 then 1 else 0) + adj101Count (n / 2) := by
  rw [adj101Count]
  have hnot : ¬ (n < 5) := by omega
  simp [hnot]

/-- **Fundamental 2-Motif Packing Bound:** `n % 8 == 5` and `n % 4 == 3` are mutually exclusive
    and require `n % 2 = 1`, so `adj101Count n + adj11Count n + 1 ≤ popcount n` for every `1 ≤ n`. -/
theorem adj101_add_adj11_add_one_le_popcount (n : Nat) (hn : 1 ≤ n) :
    adj101Count n + adj11Count n + 1 ≤ popcount n := by
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → adj101Count m + adj11Count m + 1 ≤ popcount m) n ?_ hn
  intro m ih hm
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · rw [adj101Count_lt_five_59 (by omega), adj11Count_lt_three hm3]
    rcases Nat.eq_zero_or_pos (popcount m) with hp0 | _
    · have hz := (popcount_eq_zero_iff m).mp hp0
      omega
    · omega
  · have hdiv_pos : 1 ≤ m / 2 := by omega
    have ih' := ih (m / 2) (by omega) hdiv_pos
    rw [adj11Count_step hm3, popcount_step m (by omega)]
    rcases Nat.lt_or_ge m 5 with hm5 | hm5
    · rw [adj101Count_lt_five_59 hm5]
      rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_odd
      · have hbeq : (m % 4 == 3) = false := beq_false_of_ne (by omega)
        simp [hbeq, hm_ev]
        omega
      · rw [hm_odd]
        by_cases h3 : m % 4 = 3
        · have hbeq : (m % 4 == 3) = true := beq_iff_eq.mpr h3
          simp [hbeq]; omega
        · have hbeq : (m % 4 == 3) = false := beq_false_of_ne h3
          simp [hbeq]; omega
    · rw [adj101Count_step_59 hm5]
      rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_odd
      · have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne (by omega)
        have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
        simp [hbeq8, hbeq4, hm_ev]
        omega
      · rw [hm_odd]
        by_cases h5 : m % 8 = 5
        · have hbeq8 : (m % 8 == 5) = true := beq_iff_eq.mpr h5
          have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
          simp [hbeq8, hbeq4]; omega
        · have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne h5
          by_cases h3 : m % 4 = 3
          · have hbeq4 : (m % 4 == 3) = true := beq_iff_eq.mpr h3
            simp [hbeq8, hbeq4]; omega
          · have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne h3
            simp [hbeq8, hbeq4]; omega

/-- Piecewise-maximum tropical bonus coupling `popcount`, `adj101Count`, and `adj11Count`. -/
def tropicalBonusFrom (p a101 a11 : Nat) : Nat :=
  Nat.max
    (7 * Nat.min p 24 + 2 * Nat.min a101 24 + 2 * Nat.min a11 24)
    (6 * Nat.min p 24 + 3 * Nat.min a101 24 + 3 * Nat.min a11 24)

theorem tropicalBonusFrom_mono {p1 p2 a1 a2 b1 b2 : Nat}
    (hp : p1 ≤ p2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    tropicalBonusFrom p1 a1 b1 ≤ tropicalBonusFrom p2 a2 b2 := by
  have min_mono : ∀ x y : Nat, x ≤ y → Nat.min x 24 ≤ Nat.min y 24 := by
    intro x y hxy
    simp only [Nat.min_def]
    split <;> split <;> omega
  have hp' := min_mono p1 p2 hp
  have ha' := min_mono a1 a2 ha
  have hb' := min_mono b1 b2 hb
  unfold tropicalBonusFrom
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem tropicalBonus_le_of_popcount {n k : Nat} (hn : 1 ≤ n)
    (hpop : popcount n = k + 1) (hk : k ≤ 7) :
    tropicalBonusFrom (popcount n) (adj101Count n) (adj11Count n) ≤ 7 * (k + 1) + 2 * k := by
  have hpack := adj101_add_adj11_add_one_le_popcount n hn
  have mp : Nat.min (popcount n) 24 = k + 1 := by rw [hpop]; exact Nat.min_eq_left (by omega)
  have ma : Nat.min (adj101Count n) 24 = adj101Count n := Nat.min_eq_left (by omega)
  have mb : Nat.min (adj11Count n) 24 = adj11Count n := Nat.min_eq_left (by omega)
  unfold tropicalBonusFrom
  rw [mp, ma, mb]
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- Piecewise-maximum tropical 2-body Control-Lyapunov potential on `Nat`. -/
def tropicalTwoBodyPot (n : Nat) : Nat :=
  16 * bitLen n + 512 - tropicalBonusFrom (popcount n) (adj101Count n) (adj11Count n)

def tropicalTwoBodyPotFast64 (n : Nat) : Nat :=
  16 * bitLenFast64 n + 512 - tropicalBonusFrom (popFast64 n) (adj101Fast64 n) (adj11Fast64 n)

theorem tropicalTwoBodyPotFast64_eq (n : Nat) :
    tropicalTwoBodyPotFast64 n = tropicalTwoBodyPot n := by
  unfold tropicalTwoBodyPotFast64 tropicalTwoBodyPot
  rw [bitLenFast64_eq_bitLen, popFast64_eq_popcount, adj101Fast64_eq_adj101Count,
    adj11Fast64_eq_adj11Count]

private theorem oddPart_two_pow_mul_odd_59 (k m : Nat) (hm : m % 2 = 1) :
    oddPart (2 ^ k * m) = m := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    split <;> omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ k * m) := by
      have hp := one_le_pow_pos 2 k (by decide)
      have hm_pos : 1 ≤ m := by omega
      have hkm : 1 ≤ 2 ^ k * m := Nat.mul_pos hp hm_pos
      omega
    have hev : (2 * (2 ^ k * m)) % 2 = 0 := by omega
    have hstep : oddPart (2 * (2 ^ k * m)) = oddPart (2 ^ k * m) := by
      rw [oddPart]
      simp [hpos, hev]
    rw [hstep, ih]

private theorem syracuse_step_eval_59 {n v q : Nat} (hq : q % 2 = 1)
    (heq : 3 * n + 1 = 2 ^ v * q) : syracuseStep n = q := by
  unfold syracuseStep
  rw [heq]
  exact oddPart_two_pow_mul_odd_59 v q hq

/-- **Hard-Wall Separation Witness (`805,306,399 = 3 * 2^28 + 31`):**
    kernel-verifies that the Phase-55 potential `twoBodyPot` FAILS to drop across all `1 ≤ k ≤ 8`
    on this `popcount = 7` seed above `2^27`, while `tropicalTwoBodyPot` strictly drops
    from `933` to `919` at step `k = 8`. -/
theorem twoBodyPot_fails_on_805306399_and_tropical_drops :
    134217728 < 805306399 ∧ popcount 805306399 = 7 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 8 → twoBodyPot 805306399 ≤ twoBodyPot (iterSyracuse k 805306399)) ∧
    tropicalTwoBodyPot (iterSyracuse 8 805306399) < tropicalTwoBodyPot 805306399 := by
  have hs1 : syracuseStep 805306399 = 1207959599 :=
    syracuse_step_eval_59 (v := 1) (by decide) (by decide)
  have hs2 : syracuseStep 1207959599 = 1811939399 :=
    syracuse_step_eval_59 (v := 1) (by decide) (by decide)
  have hs3 : syracuseStep 1811939399 = 2717909099 :=
    syracuse_step_eval_59 (v := 1) (by decide) (by decide)
  have hs4 : syracuseStep 2717909099 = 4076863649 :=
    syracuse_step_eval_59 (v := 1) (by decide) (by decide)
  have hs5 : syracuseStep 4076863649 = 3057647737 :=
    syracuse_step_eval_59 (v := 2) (by decide) (by decide)
  have hs6 : syracuseStep 3057647737 = 2293235803 :=
    syracuse_step_eval_59 (v := 2) (by decide) (by decide)
  have hs7 : syracuseStep 2293235803 = 3439853705 :=
    syracuse_step_eval_59 (v := 1) (by decide) (by decide)
  have hs8 : syracuseStep 3439853705 = 2579890279 :=
    syracuse_step_eval_59 (v := 2) (by decide) (by decide)
  have hit1 : iterSyracuse 1 805306399 = 1207959599 := by simp [iterSyracuse, hs1]
  have hit2 : iterSyracuse 2 805306399 = 1811939399 := by simp [iterSyracuse, hs1, hs2]
  have hit3 : iterSyracuse 3 805306399 = 2717909099 := by simp [iterSyracuse, hs1, hs2, hs3]
  have hit4 : iterSyracuse 4 805306399 = 4076863649 := by simp [iterSyracuse, hs1, hs2, hs3, hs4]
  have hit5 : iterSyracuse 5 805306399 = 3057647737 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5]
  have hit6 : iterSyracuse 6 805306399 = 2293235803 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  have hit7 : iterSyracuse 7 805306399 = 3439853705 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hit8 : iterSyracuse 8 805306399 = 2579890279 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  have hpop7 : popcount 805306399 = 7 := by
    rw [← popFast64_eq_popcount]; decide
  refine ⟨by decide, hpop7, ?_, ?_⟩
  · intro k hk1 hk8
    rw [← twoBodyPotFast64_eq 805306399]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hit1, ← twoBodyPotFast64_eq]; decide
    · rw [hit2, ← twoBodyPotFast64_eq]; decide
    · rw [hit3, ← twoBodyPotFast64_eq]; decide
    · rw [hit4, ← twoBodyPotFast64_eq]; decide
    · rw [hit5, ← twoBodyPotFast64_eq]; decide
    · rw [hit6, ← twoBodyPotFast64_eq]; decide
    · rw [hit7, ← twoBodyPotFast64_eq]; decide
    · rw [hit8, ← twoBodyPotFast64_eq]; decide
  · rw [hit8, ← tropicalTwoBodyPotFast64_eq 2579890279, ← tropicalTwoBodyPotFast64_eq 805306399]
    decide

/-- Total internal `11_2` lower bound across a symbolic cluster chain. -/
def sumCluster11 : Nat → List (Nat × Nat) → Nat
  | c0, [] => adj11Fast64 c0
  | c0, (_, c1) :: rs => adj11Fast64 c0 + sumCluster11 c1 rs

private theorem pow_le_pow_59 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 _ (by decide)
  exact Nat.le_mul_of_pos_right (2 ^ a) hpos

private theorem isDisjointStrict_of_splitOverlapStrict_none_59 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat),
      splitOverlapStrict c0 rest = none → isDisjointStrict c0 rest = true
  | [], _, _ => rfl
  | (gmin, c1) :: rs, c0, hsp => by
    dsimp [splitOverlapStrict] at hsp
    split at hsp
    · rename_i hlt
      cases hsub : splitOverlapStrict c1 rs with
      | some _ => rw [hsub] at hsp; cases hsp
      | none =>
        have ih := isDisjointStrict_of_splitOverlapStrict_none_59 rs c1 hsub
        simp [isDisjointStrict, hlt, ih]
    · cases hsp

private theorem evalClusters_merge_head_59 (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
    (gs' : List Nat) (hv : ValidGaps rs gs') (hlast : 1 ≤ lastCluster c1 rs) :
    ∃ gsA, ValidGaps (bumpHeadGap gmin rs) gsA ∧
      sumGaps (gmin :: gs') = sumGaps gsA + (if rs.isEmpty then gmin else 0) ∧
      evalClusters c0 ((gmin, c1) :: rs) (gmin :: gs') =
        evalClusters (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) gsA ∧
      1 ≤ lastCluster (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) := by
  cases rs with
  | nil =>
    cases gs' with
    | nil =>
      have h2g : 1 ≤ 2 ^ gmin := one_le_pow_pos 2 gmin (by decide)
      have hc1 : 1 ≤ c1 := hlast
      have hm1 : 1 ≤ 2 ^ gmin * c1 := Nat.mul_pos h2g hc1
      refine ⟨[], trivial, ?_, ?_, ?_⟩
      · simp [sumGaps]
      · simp [bumpHeadGap, evalClusters]
      · simp only [bumpHeadGap, lastCluster]; omega
    | cons _ _ => cases hv
  | cons p2 rs2 =>
    rcases p2 with ⟨gmin2, c2⟩
    cases gs' with
    | nil => cases hv
    | cons g2 gs2 =>
      obtain ⟨hg2_pos, hg2_le, hv2⟩ := hv
      refine ⟨(gmin + g2) :: gs2, ⟨by omega, by omega, hv2⟩, ?_, ?_, hlast⟩
      · simp only [sumGaps, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [bumpHeadGap, evalClusters, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ gmin) (2 ^ g2) (evalClusters c2 rs2 gs2),
            Nat.mul_add (2 ^ gmin) c1 (2 ^ g2 * evalClusters c2 rs2 gs2),
            ← Nat.add_assoc]

private theorem splitOverlapStrict_sound_59 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat)
      (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat)),
      splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB)) →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      (∃ gsA, ValidGaps rsA gsA ∧ sumGaps gs = sumGaps gsA + dropA ∧
        evalClusters c0 rest gs = evalClusters cA rsA gsA ∧
        1 ≤ lastCluster cA rsA) ∨
      (∃ gsB, ValidGaps rsB gsB ∧ sumGaps gs = sumGaps gsB ∧
        evalClusters c0 rest gs = evalClusters cB rsB gsB ∧
        1 ≤ lastCluster cB rsB) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs cA rsA dropA cB rsB hs _ _
    cases hs
  | cons p rs ih =>
    intro c0 gs cA rsA dropA cB rsB hs hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨hg_pos, hg_le, hv_rs⟩ := hv
      dsimp only [splitOverlapStrict] at hs
      by_cases hc0 : 2 * c0 < 2 ^ gmin
      · simp only [hc0, ↓reduceIte] at hs
        cases hsub : splitOverlapStrict c1 rs with
        | none => rw [hsub] at hs; cases hs
        | some pair =>
          rcases pair with ⟨⟨c1A, rs1A, drop1A⟩, ⟨c1B, rs1B⟩⟩
          rw [hsub] at hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
          rcases ih c1 gs' c1A rs1A drop1A c1B rs1B hsub hv_rs hlast with
            ⟨gsA, hvA, hgapA, heqA, hlastA⟩ | ⟨gsB, hvB, hgapB, heqB, hlastB⟩
          · refine Or.inl ⟨g :: gsA, ⟨hg_pos, hg_le, hvA⟩, ?_, ?_, hlastA⟩
            · simp only [sumGaps]; omega
            · simp only [evalClusters, heqA]
          · refine Or.inr ⟨g :: gsB, ⟨hg_pos, hg_le, hvB⟩, ?_, ?_, hlastB⟩
            · simp only [sumGaps, hgapB]
            · simp only [evalClusters, heqB]
      · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
        rcases Nat.lt_or_ge gmin g with hgt | hle
        · exact Or.inr ⟨g :: gs', ⟨by omega, by omega, hv_rs⟩, rfl, rfl, hlast⟩
        · have hgeq : g = gmin := by omega
          obtain ⟨gsA, hvA, hgapA, heqA, hlastA⟩ :=
            evalClusters_merge_head_59 c0 gmin c1 rs gs' hv_rs hlast
          rw [hgeq]
          exact Or.inl ⟨gsA, hvA, hgapA, heqA, hlastA⟩

private theorem adj101Count_shift_superadd_59 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj101Count c0 + adj101Count m ≤ adj101Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz
    rw [adj101Count]; simp
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · have ha0 : adj101Count 0 = 0 := by rw [adj101Count]; simp
      have hm_eq : adj101Count (2 ^ (g + 1) * m) = adj101Count m := by
        have hstep2 : ∀ k x : Nat, adj101Count (2 ^ k * x) = adj101Count x := by
          intro k
          induction k with
          | zero => intro x; simp
          | succ k ihk =>
            intro x
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
            have hev2 : ∀ z : Nat, adj101Count (2 * z) = adj101Count z := by
              intro z
              rcases Nat.lt_or_ge z 3 with hz | hz
              · rw [adj101Count_lt_five_59 (by omega), adj101Count_lt_five_59 (by omega)]
              · rw [adj101Count_step_59 (by omega)]
                have hmod : (2 * z) % 8 ≠ 5 := by omega
                have hbeq : ((2 * z) % 8 == 5) = false := beq_false_of_ne hmod
                have hdiv : (2 * z) / 2 = z := by omega
                simp [hbeq, hdiv]
            rw [hev2, ihk]
        exact hstep2 (g + 1) m
      rw [ha0, Nat.zero_add, Nat.zero_add, hm_eq]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have ha0 : adj101Count 0 = 0 := by rw [adj101Count]; simp
        rw [Nat.mul_zero, Nat.add_zero, ha0, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq
          have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj101Count_lt_five_59 (by omega), Nat.zero_add]
          have h5 : 5 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj101Count_step_59 h5, hhalf]
          have hev2 : ∀ z : Nat, adj101Count (2 * z) = adj101Count z := by
            intro z
            rcases Nat.lt_or_ge z 3 with hz | hz
            · rw [adj101Count_lt_five_59 (by omega), adj101Count_lt_five_59 (by omega)]
            · rw [adj101Count_step_59 (by omega)]
              have hmod : (2 * z) % 8 ≠ 5 := by omega
              have hbeq : ((2 * z) % 8 == 5) = false := beq_false_of_ne hmod
              have hdiv : (2 * z) / 2 = z := by omega
              simp [hbeq, hdiv]
          rw [hev2]
          omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hpow8 : 8 ≤ 2 ^ (g + 1) := by
            have hsp : g + 1 = 3 + (g - 2) := by omega
            rw [hsp, Nat.pow_add]
            have h1 := one_le_pow_pos 2 (g - 2) (by omega)
            have h23 : 2 ^ 3 = 8 := rfl
            omega
          have hsum_ge5 : 5 ≤ c0 + 2 ^ (g + 1) * m := by
            have h1 : 1 ≤ 2 ^ (g + 1) := one_le_pow_pos 2 _ (by decide)
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj101Count_step_59 hsum_ge5, hhalf_eq]
          rcases Nat.lt_or_ge c0 5 with hc0_lt5 | hc0_ge5
          · rw [adj101Count_lt_five_59 hc0_lt5, Nat.zero_add]; omega
          · have hmod8 : (c0 + 2 ^ (g + 1) * m) % 8 = c0 % 8 := by
              have h8dvd : 8 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 3 + (g - 2) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 2), by rfl⟩
              rcases h8dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj101Count_step_59 hc0_ge5, hmod8]
            omega

private theorem strict_disjoint_invariants_59 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjointStrict c0 rest = true →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      popcount (evalClusters c0 rest gs) = sumClusterPop64 c0 rest ∧
      sumCluster101 c0 rest ≤ adj101Count (evalClusters c0 rest gs) ∧
      sumCluster11 c0 rest ≤ adj11Count (evalClusters c0 rest gs) ∧
      2 ^ (sumGaps gs) * lastCluster c0 rest ≤ evalClusters c0 rest gs ∧
      evalClusters c0 rest gs < 2 ^ (sumGaps gs) * (lastCluster c0 rest + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv hlast
    cases gs with
    | cons _ _ => cases hv
    | nil =>
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumGaps, lastCluster,
        Nat.pow_zero, Nat.one_mul, popFast64_eq_popcount, adj101Fast64_eq_adj101Count,
        adj11Fast64_eq_adj11Count]
      exact ⟨trivial, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | cons p rs ih =>
    intro c0 gs hdisj hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨_, hgmin, hv_rs⟩ := hv
      simp only [isDisjointStrict, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      have h2g : 2 ^ gmin ≤ 2 ^ g := pow_le_pow_59 hgmin
      have hc0_2g : 2 * c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 h2g
      have hc0_g : c0 < 2 ^ g := by omega
      have hlast_rs : 1 ≤ lastCluster c1 rs := hlast
      obtain ⟨ih_pop, ih_101, ih_11, ih_lo, ih_hi⟩ := ih c1 gs' hdisj.2 hv_rs hlast_rs
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumGaps, lastCluster]
      have hpop : popcount (c0 + 2 ^ g * evalClusters c1 rs gs') =
          popFast64 c0 + sumClusterPop64 c1 rs := by
        rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_g,
          ih_pop, popFast64_eq_popcount, Nat.add_comm]
      have h101 : adj101Fast64 c0 + sumCluster101 c1 rs ≤
          adj101Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj101Fast64_eq_adj101Count]
        have hs := adj101Count_shift_superadd_59 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h11 : adj11Fast64 c0 + sumCluster11 c1 rs ≤
          adj11Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj11Fast64_eq_adj11Count]
        have hs := adj11Count_shift_superadd g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have hlo : 2 ^ (g + sumGaps gs') * lastCluster c1 rs ≤
          c0 + 2 ^ g * evalClusters c1 rs gs' := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm := Nat.mul_le_mul_left (2 ^ g) ih_lo
        omega
      have hhi : c0 + 2 ^ g * evalClusters c1 rs gs' <
          2 ^ (g + sumGaps gs') * (lastCluster c1 rs + 1) := by
        rw [Nat.pow_add, Nat.mul_assoc]
        have hm : 2 ^ g * (evalClusters c1 rs gs' + 1) ≤
            2 ^ g * (2 ^ sumGaps gs' * (lastCluster c1 rs + 1)) :=
          Nat.mul_le_mul_left (2 ^ g) ih_hi
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      exact ⟨hpop, h101, h11, hlo, hhi⟩

private theorem bitLen_of_gap_bracket_59 (S_gap L m : Nat) (hL : 1 ≤ L)
    (hlo : 2 ^ S_gap * L ≤ m) (hhi : m < 2 ^ S_gap * (L + 1)) :
    bitLen m = S_gap + bitLen L := by
  have hL_lo : 2 ^ (bitLen L - 1) ≤ L := two_pow_bitLen_sub_one_le L hL
  have hL_hi : L < 2 ^ bitLen L := lt_two_pow_bitLen L
  have hm_lo : 2 ^ (S_gap + bitLen L - 1) ≤ m := by
    have hsp : S_gap + (bitLen L - 1) = S_gap + bitLen L - 1 := by
      have hbl1 : 1 ≤ bitLen L := by
        rcases Nat.eq_zero_or_pos (bitLen L) with hz | hpos_bl
        · rw [hz, Nat.pow_zero] at hL_hi; omega
        · exact hpos_bl
      omega
    rw [← hsp, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S_gap) hL_lo) hlo
  have hm_hi : m < 2 ^ (S_gap + bitLen L) := by
    rw [Nat.pow_add]
    have hL1_le : L + 1 ≤ 2 ^ bitLen L := hL_hi
    have hm1 := Nat.mul_le_mul_left (2 ^ S_gap) hL1_le
    omega
  have hbl_m : bitLen m ≤ S_gap + bitLen L := by
    rcases Nat.lt_or_ge (S_gap + bitLen L) (bitLen m) with hgt | hle
    · exfalso
      have hm_pos : 1 ≤ m := by
        have hp : 1 ≤ 2 ^ (S_gap + bitLen L - 1) := one_le_pow_pos 2 _ (by omega)
        omega
      have hpow_le : 2 ^ (S_gap + bitLen L) ≤ 2 ^ (bitLen m - 1) := pow_le_pow_59 (by omega)
      have hlo_m := two_pow_bitLen_sub_one_le m hm_pos
      omega
    · exact hle
  have hbl_m_ge : S_gap + bitLen L ≤ bitLen m := by
    rcases Nat.lt_or_ge (bitLen m) (S_gap + bitLen L) with hlt | hge
    · exfalso
      have hm_lt := lt_two_pow_bitLen m
      have hpow_le : 2 ^ bitLen m ≤ 2 ^ (S_gap + bitLen L - 1) := pow_le_pow_59 (by omega)
      omega
    · exact hge
  omega

private theorem lastCluster_mul3_59 (rest : List (Nat × Nat)) (c0 : Nat) :
    lastCluster (3 * c0 + 1) (mul3Clusters rest) =
      if rest.isEmpty then 3 * c0 + 1 else 3 * lastCluster c0 rest := by
  induction rest generalizing c0 with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨_, c1⟩
    cases rs with
    | nil => simp [mul3Clusters, lastCluster]
    | cons p2 rs2 =>
      have ih' := ih c1
      simp only [mul3Clusters, List.isEmpty_cons] at ih' ⊢
      exact ih'

private theorem lastCluster_pos_mul3_59 (rest : List (Nat × Nat)) (c0 : Nat)
    (hl : 1 ≤ lastCluster c0 rest) :
    1 ≤ lastCluster (3 * c0 + 1) (mul3Clusters rest) := by
  rw [lastCluster_mul3_59]
  split <;> omega

private theorem evalClusters_mul3_59 :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], _, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_59 rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_59 (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
    (_hc0_odd : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    ValidGaps (mul3Clusters rest) gs ∧
    3 * evalClusters c0 rest gs + 1 = evalClusters (3 * c0 + 1) (mul3Clusters rest) gs := by
  cases rest with
  | nil =>
    cases gs with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_59 rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_59 (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
    (g1 : Nat) (gs' : List Nat) (_hc0_ev : c0 % 2 = 0) (hg1 : 1 ≤ g1) :
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 0 ∧
    (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) / 2 =
      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hq :
      evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') =
        c0 + 2 * (2 ^ (g1 - 1) * evalClusters c1 rs gs') := by
    simp only [evalClusters]
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
  rw [hq]
  constructor <;> omega

private theorem evalClusters_odd_of_c0_odd_59 (c0 : Nat) (rest : List (Nat × Nat))
    (gs : List Nat) (hc0 : c0 % 2 = 1) (hv : ValidGaps rest gs) :
    (evalClusters c0 rest gs) % 2 = 1 := by
  cases rest with
  | nil =>
    cases gs with
    | nil => simpa [evalClusters] using hc0
    | cons _ _ => cases hv
  | cons p rs =>
    rcases p with ⟨gmin1, c1⟩
    cases gs with
    | nil => cases hv
    | cons g1 gs' =>
      obtain ⟨hg1_pos, _, _⟩ := hv
      have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      simp only [evalClusters]
      rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
      omega

private theorem oddPart_half_of_even_59 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_of_odd_59 (m : Nat) (hodd : m % 2 = 1) :
    oddPart m = m := by
  rw [oddPart]; split <;> omega

private theorem oddPart_zero_eq_zero_59 : oddPart 0 = 0 := by
  rw [oddPart]; split <;> omega

/-- Reflected Variable-Horizon (`1 ≤ step ≤ 8`) Symbolic `tropicalTwoBodyPot` Drop Automaton. -/
def certifyTropicalDrop :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, step, remBits, gapLoss, rhsLB, c0, rest =>
    match splitOverlapStrict c0 rest with
    | some ((cA, rsA, dropA), (cB, rsB)) =>
      certifyTropicalDrop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
      certifyTropicalDrop fuel step remBits gapLoss rhsLB cB rsB
    | none =>
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false
          else certifyTropicalDrop fuel step 0 gapLoss rhsLB (c0 / 2) []
        else
          let lhs := 16 * bitLenFast64 c0 + 512 -
            tropicalBonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0)
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyTropicalDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
          else if 8 ≤ step then false
          else certifyTropicalDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
              ((gmin1 - 1, c1) :: rs)
          else
            certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
            certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
        else
          let cLast := lastCluster c0 ((gmin1, c1) :: rs)
          let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
          let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
          let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
          let lhs := 16 * bitLenFast64 cLast + 512 - tropicalBonusFrom curPop cur101 cur11
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyTropicalDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))
          else if 8 ≤ step then false
          else certifyTropicalDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs))

/-- Soundness of `certifyTropicalDrop`: every certified configuration forces a strict decrease in
    `tropicalTwoBodyPot (iterSyracuse k z0)` for some `1 ≤ k ≤ 8` whenever
    `sumGaps gs + gapLoss = initGaps` and `16 * initGaps + rhsLB ≤ tropicalTwoBodyPot z0`. -/
theorem certifyTropicalDrop_sound :
    ∀ (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
      (gs : List Nat) (initGaps z0 : Nat),
      certifyTropicalDrop fuel step remBits gapLoss rhsLB c0 rest = true →
      step ≤ 8 →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      sumGaps gs + gapLoss = initGaps →
      1 ≤ lastCluster c0 rest →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      16 * initGaps + rhsLB ≤ tropicalTwoBodyPot z0 →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
        tropicalTwoBodyPot (iterSyracuse k z0) < tropicalTwoBodyPot z0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ hcert
    cases hcert
  | succ fuel ih =>
    intro step remBits gapLoss rhsLB c0 rest gs initGaps z0
      hcert hstep8 hz0_odd hv hrem hsum_eq hlast hoddPart hpot_z0
    have hiter_odd : (iterSyracuse step z0) % 2 = 1 := iterSyracuse_odd step z0 hz0_odd
    have hm_pos : 1 ≤ evalClusters c0 rest gs := by
      rcases Nat.eq_zero_or_pos (evalClusters c0 rest gs) with h0 | hpos
      · rw [h0, oddPart_zero_eq_zero_59] at hoddPart
        rw [← hoddPart] at hiter_odd
        omega
      · exact hpos
    unfold certifyTropicalDrop at hcert
    cases hsp : splitOverlapStrict c0 rest with
    | some pair =>
      rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
      simp only [hsp, Bool.and_eq_true] at hcert
      rcases splitOverlapStrict_sound_59 rest c0 gs cA rsA dropA cB rsB hsp hv hlast with
        ⟨gsA, hvA, hgapA, heqA, hlastA⟩ | ⟨gsB, hvB, hgapB, heqB, hlastB⟩
      · rw [heqA] at hoddPart
        exact ih step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA gsA initGaps z0
          hcert.1 hstep8 hz0_odd hvA (by omega) (by omega) hlastA hoddPart hpot_z0
      · rw [heqB] at hoddPart
        exact ih step remBits gapLoss rhsLB cB rsB gsB initGaps z0
          hcert.2 hstep8 hz0_odd hvB (by omega) (by omega) hlastB hoddPart hpot_z0
    | none =>
      simp only [hsp] at hcert
      have hdisj : isDisjointStrict c0 rest = true :=
        isDisjointStrict_of_splitOverlapStrict_none_59 rest c0 hsp
      cases rest with
      | nil =>
        cases gs with
        | cons _ _ => cases hv
        | nil =>
          dsimp only at hcert
          by_cases hrem1 : 1 ≤ remBits
          · simp only [sumGaps] at hrem; omega
          · simp only [hrem1, ↓reduceIte] at hcert
            rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
            · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
              have hc0_ne : (c0 == 0) = false := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos
                exact beq_false_of_ne (by omega)
              simp only [hbeq, ↓reduceIte, hc0_ne, Bool.false_eq_true] at hcert
              have hhalf : oddPart (evalClusters (c0 / 2) [] []) = iterSyracuse step z0 := by
                change oddPart (c0 / 2) = iterSyracuse step z0
                rw [oddPart_half_of_even_59 c0 hm_pos hc0_ev]
                exact hoddPart
              have hdiv_pos : 1 ≤ c0 / 2 := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos
                omega
              exact ih step 0 gapLoss rhsLB (c0 / 2) [] [] initGaps z0
                hcert hstep8 hz0_odd trivial (by omega) hsum_eq hdiv_pos hhalf hpot_z0
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_eq : evalClusters c0 [] [] = c0 := rfl
              rw [hev_eq, oddPart_of_odd_59 c0 hc0_odd] at hoddPart
              have hpot_c0 : tropicalTwoBodyPot c0 =
                  16 * bitLenFast64 c0 + 512 -
                    tropicalBonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0) := by
                rw [← tropicalTwoBodyPotFast64_eq c0]; rfl
              have hsg0 : sumGaps [] = 0 := rfl
              rw [hsg0, Nat.zero_add] at hsum_eq
              by_cases h1s : 1 ≤ step
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases hlt :
                    16 * bitLenFast64 c0 + 512 -
                      tropicalBonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0) <
                        rhsLB + 16 * gapLoss
                · refine ⟨step, h1s, hstep8, ?_⟩
                  rw [← hoddPart, hpot_c0]
                  rw [← hsum_eq] at hpot_z0
                  omega
                · simp only [hlt, ↓reduceIte] at hcert
                  by_cases h8 : 8 ≤ step
                  · simp only [h8, ↓reduceIte] at hcert; cases hcert
                  · simp only [h8, ↓reduceIte] at hcert
                    have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                        iterSyracuse (step + 1) z0 := by
                      change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                      rw [hoddPart, iterSyracuse_add step 1 z0]
                      rfl
                    exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                      hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                      (by simp [lastCluster]) hnext hpot_z0
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases h8 : 8 ≤ step
                · simp only [h8, ↓reduceIte] at hcert; cases hcert
                · simp only [h8, ↓reduceIte] at hcert
                  have hnext : oddPart (evalClusters (3 * c0 + 1) [] []) =
                      iterSyracuse (step + 1) z0 := by
                    change oddPart (3 * c0 + 1) = iterSyracuse (step + 1) z0
                    rw [hoddPart, iterSyracuse_add step 1 z0]
                    rfl
                  exact ih (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) [] [] initGaps z0
                    hcert (by omega) hz0_odd trivial (by omega) (by simpa [hsg0] using hsum_eq)
                    (by simp [lastCluster]) hnext hpot_z0
      | cons p rs =>
        rcases p with ⟨gmin1, c1⟩
        cases gs with
        | nil => cases hv
        | cons g1 gs' =>
          obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
          rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
          · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
            simp only [hbeq, ↓reduceIte] at hcert
            obtain ⟨hev_tot, hhalf_tot⟩ :=
              evalClusters_even_halve_59 c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
            have hhalf_odd :
                oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                  iterSyracuse step z0 := by
              rw [← hhalf_tot, oddPart_half_of_even_59 _ hm_pos hev_tot]
              exact hoddPart
            by_cases hg2 : 2 ≤ gmin1
            · simp only [hg2, ↓reduceIte] at hcert
              have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
                ⟨by omega, by omega, hv_rs⟩
              have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                simp only [sumGaps] at hrem ⊢; omega
              have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
                simp only [sumGaps] at hsum_eq ⊢; omega
              exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') initGaps z0
                hcert hstep8 hz0_odd hv_next hrem_next hsum_next hlast hhalf_odd hpot_z0
            · simp only [hg2, ↓reduceIte, Bool.and_eq_true] at hcert
              rcases Nat.lt_or_ge g1 2 with hg1_lt | hg1_ge2
              · have hg1_eq : g1 = 1 := by omega
                have hsub0 : g1 - 1 = 0 := by omega
                have hnext_ev :
                    evalClusters (c0 / 2 + c1) rs gs' =
                      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
                  rw [hsub0, Nat.pow_zero, Nat.one_mul]
                  cases rs with
                  | nil =>
                    cases gs' with
                    | nil => rfl
                    | cons _ _ => cases hv_rs
                  | cons _ _ =>
                    cases gs' with
                    | nil => cases hv_rs
                    | cons _ _ => simp only [evalClusters]; omega
                have hrem_next : remBits - 1 ≤ sumGaps gs' := by
                  simp only [sumGaps, hg1_eq] at hrem; omega
                have hsum_next : sumGaps gs' + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps, hg1_eq] at hsum_eq; omega
                have hlast_next : 1 ≤ lastCluster (c0 / 2 + c1) rs := by
                  cases rs with
                  | nil =>
                    have hc1_pos : 1 ≤ c1 := hlast
                    simp only [lastCluster]
                    omega
                  | cons _ _ => exact hlast
                rw [← hnext_ev] at hhalf_odd
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs gs' initGaps z0
                  hcert.1 hstep8 hz0_odd hv_rs hrem_next hsum_next hlast_next hhalf_odd hpot_z0
              · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                have hrem_next : remBits - 1 ≤ sumGaps ((g1 - 1) :: gs') := by
                  simp only [sumGaps] at hrem ⊢; omega
                have hsum_next : sumGaps ((g1 - 1) :: gs') + (gapLoss + 1) = initGaps := by
                  simp only [sumGaps] at hsum_eq ⊢; omega
                exact ih step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                  ((1, c1) :: rs) ((g1 - 1) :: gs') initGaps z0
                  hcert.2 hstep8 hz0_odd hv_next hrem_next hsum_next hlast hhalf_odd hpot_z0
          · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
            have hev_odd :
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) % 2 = 1 :=
              evalClusters_odd_of_c0_odd_59 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                ⟨hg1_pos, hg1_le, hv_rs⟩
            have hev_eq :
                evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
              rw [← oddPart_of_odd_59 _ hev_odd]
              exact hoddPart
            obtain ⟨hpop_eq, h101_le, h11_le, hlo_ev, hhi_ev⟩ :=
              strict_disjoint_invariants_59 ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                ⟨hg1_pos, hg1_le, hv_rs⟩ hlast
            have hbl_eq : bitLen (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                sumGaps (g1 :: gs') + bitLen (lastCluster c0 ((gmin1, c1) :: rs)) :=
              bitLen_of_gap_bracket_59 (sumGaps (g1 :: gs')) (lastCluster c0 ((gmin1, c1) :: rs))
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) hlast hlo_ev hhi_ev
            have hbonus_mono :
                tropicalBonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                  (sumCluster101 c0 ((gmin1, c1) :: rs))
                  (sumCluster11 c0 ((gmin1, c1) :: rs)) ≤
                tropicalBonusFrom
                  (popcount (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj101Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj11Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) := by
              rw [hpop_eq]
              exact tropicalBonusFrom_mono (Nat.le_refl _) h101_le h11_le
            have hpot_ub :
                tropicalTwoBodyPot (iterSyracuse step z0) ≤
                  16 * sumGaps (g1 :: gs') +
                    (16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 512 -
                      tropicalBonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                        (sumCluster101 c0 ((gmin1, c1) :: rs))
                        (sumCluster11 c0 ((gmin1, c1) :: rs))) := by
              rw [← hev_eq]
              unfold tropicalTwoBodyPot
              rw [hbl_eq, bitLenFast64_eq_bitLen]
              omega
            have hdist : 16 * initGaps = 16 * sumGaps (g1 :: gs') + 16 * gapLoss := by
              rw [← hsum_eq, Nat.mul_add]
            by_cases h1s : 1 ≤ step
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases hlt :
                  16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 512 -
                    tropicalBonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                      (sumCluster101 c0 ((gmin1, c1) :: rs))
                      (sumCluster11 c0 ((gmin1, c1) :: rs)) < rhsLB + 16 * gapLoss
              · refine ⟨step, h1s, hstep8, ?_⟩
                omega
              · simp only [hlt, ↓reduceIte] at hcert
                by_cases h8 : 8 ≤ step
                · simp only [h8, ↓reduceIte] at hcert; cases hcert
                · simp only [h8, ↓reduceIte] at hcert
                  obtain ⟨hv_next, hstep_eq⟩ :=
                    evalClusters_odd_step_59 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  have hlast' := lastCluster_pos_mul3_59 ((gmin1, c1) :: rs) c0 hlast
                  exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                    hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases h8 : 8 ≤ step
              · simp only [h8, ↓reduceIte] at hcert; cases hcert
              · simp only [h8, ↓reduceIte] at hcert
                obtain ⟨hv_next, hstep_eq⟩ :=
                  evalClusters_odd_step_59 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                    ⟨hg1_pos, hg1_le, hv_rs⟩
                have hoddPart' :
                    oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                      (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                  rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                  rfl
                have hlast' := lastCluster_pos_mul3_59 ((gmin1, c1) :: rs) c0 hlast
                exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                  (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                  hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0

private theorem two_pow_sumGaps_le_evalUnit_59 :
    ∀ (k : Nat) (gs : List Nat),
      ValidGaps (List.replicate k (1, 1)) gs →
      2 ^ (sumGaps gs) ≤ evalClusters 1 (List.replicate k (1, 1)) gs ∧
      evalClusters 1 (List.replicate k (1, 1)) gs < 2 ^ (sumGaps gs + 1) ∧
      lastCluster 1 (List.replicate k (1, 1)) = 1
  | 0, [], _ => by simp [evalClusters, sumGaps, lastCluster]
  | 0, _ :: _, hv => by cases hv
  | _ + 1, [], hv => by cases hv
  | k + 1, g :: gs', hv => by
    obtain ⟨hg1, _, hv'⟩ := hv
    obtain ⟨ih_lo, ih_hi, ih_last⟩ := two_pow_sumGaps_le_evalUnit_59 k gs' hv'
    simp only [List.replicate_succ, evalClusters, sumGaps, lastCluster]
    have h2g : 2 ≤ 2 ^ g := by
      have hsp : g = 1 + (g - 1) := by omega
      rw [hsp, Nat.pow_add, Nat.pow_one]
      have hpos := one_le_pow_pos 2 (g - 1) (by decide)
      omega
    have hmul_lo : 2 ^ g * 2 ^ sumGaps gs' ≤ 2 ^ g * evalClusters 1 (List.replicate k (1, 1)) gs' :=
      Nat.mul_le_mul_left (2 ^ g) ih_lo
    have hmul_hi : 2 ^ g * (evalClusters 1 (List.replicate k (1, 1)) gs' + 1) ≤
        2 ^ g * 2 ^ (sumGaps gs' + 1) :=
      Nat.mul_le_mul_left (2 ^ g) ih_hi
    rw [← Nat.pow_add] at hmul_lo
    have hexp : 2 ^ g * 2 ^ (sumGaps gs' + 1) = 2 ^ (g + sumGaps gs' + 1) := by
      rw [← Nat.pow_add, Nat.add_assoc]
    rw [Nat.mul_add, Nat.mul_one, hexp] at hmul_hi
    exact ⟨by omega, by omega, ih_last⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem tropical_q2_cert_59 :
    certifyTropicalDrop 250 0 27 0 512 1 [(1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem tropical_q3_cert_59 :
    certifyTropicalDrop 250 0 27 0 503 1 [(1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem tropical_q4_cert_59 :
    certifyTropicalDrop 250 0 27 0 494 1 [(1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem tropical_q5_cert_59 :
    certifyTropicalDrop 250 0 27 0 485 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem tropical_q6_cert_59 :
    certifyTropicalDrop 250 0 27 0 476 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem tropical_q7_cert_59 :
    certifyTropicalDrop 250 0 27 0 467 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem tropical_q8_A1_59 :
    certifyTropicalDrop 248 0 27 0 458 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem tropical_q8_A2_59 :
    certifyTropicalDrop 248 0 27 0 458 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem tropical_q8_B1_59 :
    certifyTropicalDrop 248 0 27 0 458 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem tropical_q8_B2_59 :
    certifyTropicalDrop 248 0 27 0 458 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem certifyTropicalDrop_unfold
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat)) :
    certifyTropicalDrop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      match splitOverlapStrict c0 rest with
      | some ((cA', rsA', dropA'), (cB', rsB')) =>
        certifyTropicalDrop fuel step (remBits - dropA') (gapLoss + dropA') rhsLB cA' rsA' &&
        certifyTropicalDrop fuel step remBits gapLoss rhsLB cB' rsB'
      | none =>
        match rest with
        | [] =>
          if 1 ≤ remBits then true
          else if c0 % 2 == 0 then
            if c0 == 0 then false
            else certifyTropicalDrop fuel step 0 gapLoss rhsLB (c0 / 2) []
          else
            let lhs := 16 * bitLenFast64 c0 + 512 -
              tropicalBonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0)
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyTropicalDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
            else if 8 ≤ step then false
            else certifyTropicalDrop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
        | (gmin1, c1) :: rs =>
          if c0 % 2 == 0 then
            if 2 ≤ gmin1 then
              certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                ((gmin1 - 1, c1) :: rs)
            else
              certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
              certifyTropicalDrop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
          else
            let cLast := lastCluster c0 ((gmin1, c1) :: rs)
            let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
            let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
            let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
            let lhs := 16 * bitLenFast64 cLast + 512 - tropicalBonusFrom curPop cur101 cur11
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyTropicalDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                (mul3Clusters ((gmin1, c1) :: rs))
            else if 8 ≤ step then false
            else certifyTropicalDrop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs)) := rfl

private theorem certifyTropicalDrop_split_eq
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
    (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat))
    (hsp : splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB))) :
    certifyTropicalDrop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      (certifyTropicalDrop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
       certifyTropicalDrop fuel step remBits gapLoss rhsLB cB rsB) := by
  rw [certifyTropicalDrop_unfold, hsp]

private theorem tropical_q8_cert_59 :
    certifyTropicalDrop 250 0 27 0 458 1
      [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyTropicalDrop_split_eq 249 0 27 0 458 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyTropicalDrop_split_eq 248 0 27 0 458 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyTropicalDrop_split_eq 248 0 27 0 458 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [tropical_q8_A1_59, tropical_q8_A2_59, tropical_q8_B1_59, tropical_q8_B2_59]
  rfl

/-- **Phase 59 Milestone 1 Theorem (Variable-Horizon Tropical 2-Body Drop on `popcount ≤ 8` Above `2^27`):**
    for **every** odd `x > 134,217,728` with `popcount x ≤ 8`, there exists a state-dependent
    Syracuse stopping time `1 ≤ k ≤ 8` strictly decreasing
    `tropicalTwoBodyPot (iterSyracuse k x) < tropicalTwoBodyPot x`. -/
theorem odd_gt_134m_popcount_le_eight_tropical_drop (x : Nat)
    (hx : 134217728 < x) (hx_odd : x % 2 = 1) (hpop : popcount x ≤ 8) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
      tropicalTwoBodyPot (iterSyracuse k x) < tropicalTwoBodyPot x := by
  have hge2 : 2 ≤ popcount x := by
    rcases Nat.eq_zero_or_pos (x / 2) with h0 | _
    · omega
    · have hp_nz : popcount (x / 2) ≠ 0 := by
        intro hz
        have := (popcount_eq_zero_iff (x / 2)).mp hz
        omega
      rw [popcount_step x (by omega), hx_odd]
      omega
  have run_cert : ∀ (k rhsLB : Nat),
      popcount x = k + 1 →
      k ≤ 7 →
      rhsLB = 16 + 512 - (7 * (k + 1) + 2 * k) →
      certifyTropicalDrop 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) = true →
      ∃ t : Nat, 1 ≤ t ∧ t ≤ 8 ∧
        tropicalTwoBodyPot (iterSyracuse t x) < tropicalTwoBodyPot x := by
    intro k rhsLB hpk hk7 hrhs hcert
    obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp k x hx_odd hpk
    obtain ⟨hlo, hhi, hlast_eq⟩ := two_pow_sumGaps_le_evalUnit_59 k gs hv
    rw [← heq] at hlo hhi
    have hpow27 : 2 ^ 27 < 2 ^ (sumGaps gs + 1) := by
      have h27 : 2 ^ 27 = 134217728 := by decide
      omega
    have hrem27 : 27 ≤ sumGaps gs := by
      rcases Nat.lt_or_ge (sumGaps gs) 27 with hbad | hok
      · have hle_exp : sumGaps gs + 1 ≤ 27 := hbad
        have hpow_le := pow_le_pow_59 hle_exp
        omega
      · exact hok
    have hodd_ev : oddPart (evalClusters 1 (List.replicate k (1, 1)) gs) = iterSyracuse 0 x := by
      rw [← heq]
      exact oddPart_of_odd_59 x hx_odd
    have hbl_x : bitLen x = sumGaps gs + 1 := by
      have hlo' : 2 ^ sumGaps gs * 1 ≤ x := by simpa using hlo
      have hhi' : x < 2 ^ sumGaps gs * (1 + 1) := by
        rw [Nat.pow_succ] at hhi
        omega
      have h1 : bitLen 1 = 1 := by
        rw [← bitLenFast64_eq_bitLen]
        decide
      simpa [h1] using bitLen_of_gap_bracket_59 (sumGaps gs) 1 x (by decide) hlo' hhi'
    have hbonus_le := tropicalBonus_le_of_popcount (by omega : 1 ≤ x) hpk hk7
    have hpot_ge : 16 * sumGaps gs + rhsLB ≤ tropicalTwoBodyPot x := by
      unfold tropicalTwoBodyPot
      rw [hbl_x]
      omega
    exact certifyTropicalDrop_sound 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) gs
      (sumGaps gs) x hcert (by decide) hx_odd hv hrem27 (Nat.add_zero _)
      (by rw [hlast_eq]; decide) hodd_ev hpot_ge
  rcases (show popcount x = 2 ∨ popcount x = 3 ∨ popcount x = 4 ∨ popcount x = 5 ∨
      popcount x = 6 ∨ popcount x = 7 ∨ popcount x = 8 by omega) with
    hp | hp | hp | hp | hp | hp | hp
  · exact run_cert 1 512 hp (by omega) rfl tropical_q2_cert_59
  · exact run_cert 2 503 hp (by omega) rfl tropical_q3_cert_59
  · exact run_cert 3 494 hp (by omega) rfl tropical_q4_cert_59
  · exact run_cert 4 485 hp (by omega) rfl tropical_q5_cert_59
  · exact run_cert 5 476 hp (by omega) rfl tropical_q6_cert_59
  · exact run_cert 6 467 hp (by omega) rfl tropical_q7_cert_59
  · exact run_cert 7 458 hp (by omega) rfl tropical_q8_cert_59

/-- Explicit Non-Vacuity Witness for `popcount = 7` (`805,306,399`). -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n = 7 ∧
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ tropicalTwoBodyPot (iterSyracuse k n) < tropicalTwoBodyPot n) :=
  ⟨805306399, by decide, by decide, by rw [← popFast64_eq_popcount]; decide,
    odd_gt_134m_popcount_le_eight_tropical_drop 805306399 (by decide) (by decide)
      (by rw [← popFast64_eq_popcount]; decide)⟩

/-- Explicit Non-Vacuity Witness for `popcount = 8` (`134,238,503`, also defeating `B-07`). -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n = 8 ∧
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ tropicalTwoBodyPot (iterSyracuse k n) < tropicalTwoBodyPot n) :=
  ⟨134238503, by decide, by decide, by rw [← popFast64_eq_popcount]; decide,
    odd_gt_134m_popcount_le_eight_tropical_drop 134238503 (by decide) (by decide)
      (by rw [← popFast64_eq_popcount]; decide)⟩

end CollatzLean
