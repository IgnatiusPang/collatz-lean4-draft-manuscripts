import CollatzLean.TropicalTwoBodyControl
import CollatzLean.CycleCarryLaw

namespace CollatzLean

/-!
# Phase 60 Milestone 2: Euler–NAF Motif Bridge & Tropical v2 Control (`popcount ≤ 9`)

1. **Euler Intra-Run Defect Identity (`popcount_eq_onesRuns_add_adj11Count`):**
   Eliminates `adj11Count` as an isolated motif by proving `popcount n = onesRuns n + adj11Count n`
   (and `adj11Count n = popcount n - onesRuns n`) for all `n : Nat`.
2. **3-Motif Packing Law (`three_motif_packing_le_popcount`):**
   Introduces `adj1001Count` (`1001_2` motifs, `n % 16 == 9`) and proves
   `adj101Count n + adj11Count n + adj1001Count n + 1 ≤ popcount n` for every `1 ≤ n`.
3. **`popcount = 10` Hard-Wall Separation (`tropicalTwoBodyPot_fails_on_268436223_and_v2_drops`):**
   Kernel-verifies that `n_wall = 268,436,223 = 2^28 + 767` (`> 2^27`, `popcount = 10`) defeats
   v1's `tropicalTwoBodyPot` across all `1 ≤ k ≤ 9` Syracuse steps (`diffs ≥ 0`), while the
   3-branch `tropicalV2Pot` strictly drops at `k = 5`.
4. **Reflected `popcount ≤ 9` Closure (`odd_gt_134m_popcount_le_nine_tropicalV2_drop`):**
   Certifies `∃ k, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV2Pot (iterSyracuse k x) < tropicalV2Pot x` for every
   odd `x > 134,217,728` with `popcount x ≤ 9`, with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

private theorem adj11Count_zero_60 : adj11Count 0 = 0 := by
  rw [adj11Count]; simp

private theorem adj11Count_lt_three_60 {n : Nat} (hn : n < 3) : adj11Count n = 0 := by
  rw [adj11Count]; simp [hn]

private theorem adj11Count_step_60 {n : Nat} (hn : 3 ≤ n) :
    adj11Count n = (if n % 4 == 3 then 1 else 0) + adj11Count (n / 2) := by
  rw [adj11Count]
  have hnot : ¬ (n < 3) := by omega
  simp [hnot]

/-- **Euler Intra-Run Defect Identity:** `popcount n = onesRuns n + adj11Count n` for all `n : Nat`,
    showing `adj11Count n` is identically the contiguous-run Euler defect `popcount n - onesRuns n`. -/
theorem popcount_eq_onesRuns_add_adj11Count (n : Nat) :
    popcount n = onesRuns n + adj11Count n := by
  refine Nat.strongRecOn (motive := fun m => popcount m = onesRuns m + adj11Count m) n ?_
  intro m ih
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [popcount_zero, onesRuns_zero, adj11Count_zero_60]
  · have ih' := ih (m / 2) (by omega)
    rw [popcount_step m hm_pos, onesRuns_step m hm_pos]
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · rw [adj11Count_lt_three_60 hm3]
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · simp [popcount_zero, onesRuns_zero]
      · simp [popcount_step 1 (by decide), popcount_zero, onesRuns_step 1 (by decide), onesRuns_zero]
    · rw [adj11Count_step_60 hm3]
      rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
      · have hmod4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
        simp [hev, hmod4, ih']
      · by_cases hmod4 : m % 4 = 3
        · have hbeq : (m % 4 == 3) = true := beq_iff_eq.mpr hmod4
          have hm2 : (m / 2) % 2 = 1 := by omega
          simp [hodd, hbeq, hm2]
          omega
        · have hbeq : (m % 4 == 3) = false := beq_false_of_ne hmod4
          have hm2 : (m / 2) % 2 = 0 := by omega
          simp [hodd, hbeq, hm2]
          omega

theorem adj11Count_eq_popcount_sub_onesRuns (n : Nat) :
    adj11Count n = popcount n - onesRuns n := by
  have h := popcount_eq_onesRuns_add_adj11Count n
  omega

/-- Exact `1001_2` motif counter on `Nat`. -/
def adj1001Count (n : Nat) : Nat :=
  if _h : n < 9 then 0
  else (if n % 16 == 9 then 1 else 0) + adj1001Count (n / 2)
termination_by n
decreasing_by omega

def adj1001Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n < 9 then 0
    else (if n % 16 == 9 then 1 else 0) + adj1001Fuel k (n / 2)

def adj1001Fast64 (n : Nat) : Nat :=
  if n < 2 ^ 64 then adj1001Fuel 64 n else adj1001Count n

private theorem adj1001Fuel_eq_adj1001Count_60 :
    ∀ (k n : Nat), n < 2 ^ k → adj1001Fuel k n = adj1001Count n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [adj1001Count]; rfl
  | succ k ih =>
    intro n hn
    rcases Nat.lt_or_ge n 9 with hn9 | hn9
    · rw [adj1001Fuel, adj1001Count]
      simp [hn9]
    · have hge9 : ¬ (n < 9) := by omega
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [adj1001Fuel, adj1001Count]
      simp only [hge9, ↓reduceIte, ↓reduceDIte]
      rw [ih (n / 2) hdiv_lt]

theorem adj1001Fast64_eq_adj1001Count (n : Nat) : adj1001Fast64 n = adj1001Count n := by
  unfold adj1001Fast64
  split
  · rename_i hlt
    exact adj1001Fuel_eq_adj1001Count_60 64 n hlt
  · rfl

private theorem adj1001Count_zero_60 : adj1001Count 0 = 0 := by
  rw [adj1001Count]; simp

private theorem adj1001Count_lt_nine_60 {n : Nat} (hn : n < 9) : adj1001Count n = 0 := by
  rw [adj1001Count]; simp [hn]

private theorem adj1001Count_step_60 {n : Nat} (hn : 9 ≤ n) :
    adj1001Count n = (if n % 16 == 9 then 1 else 0) + adj1001Count (n / 2) := by
  rw [adj1001Count]
  have hnot : ¬ (n < 9) := by omega
  simp [hnot]

private theorem adj1001Count_two_mul_60 (m : Nat) : adj1001Count (2 * m) = adj1001Count m := by
  rcases Nat.lt_or_ge m 5 with hm | hm
  · have h2m : 2 * m < 9 := by omega
    have hm9 : m < 9 := by omega
    rw [adj1001Count_lt_nine_60 h2m, adj1001Count_lt_nine_60 hm9]
  · have h2m : 9 ≤ 2 * m := by omega
    rw [adj1001Count_step_60 h2m]
    have hmod : (2 * m) % 16 ≠ 9 := by omega
    have hbeq : ((2 * m) % 16 == 9) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj1001Count_two_pow_mul_60 (g m : Nat) :
    adj1001Count (2 ^ g * m) = adj1001Count m := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ g) 2, Nat.mul_assoc, adj1001Count_two_mul_60, ih]

private theorem adj1001Count_div_two_le_60 (n : Nat) : adj1001Count (n / 2) ≤ adj1001Count n := by
  rcases Nat.lt_or_ge n 9 with hn9 | hn9
  · have hd : n / 2 < 9 := by omega
    rw [adj1001Count_lt_nine_60 hd, adj1001Count_lt_nine_60 hn9]
    exact Nat.le_refl 0
  · rw [adj1001Count_step_60 hn9]
    omega

private theorem adj1001Count_shift_superadd :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj1001Count c0 + adj1001Count m ≤ adj1001Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz
    simp [adj1001Count_zero_60]
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj1001Count_zero_60, Nat.zero_add, Nat.zero_add, adj1001Count_two_pow_mul_60]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj1001Count_zero_60, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 3 with hg3 | hg3
        · have hc0_lt4 : c0 < 4 := by
            cases g with
            | zero => omega
            | succ g' =>
              cases g' with
              | zero => simp at hc0; omega
              | succ g'' =>
                cases g'' with
                | zero => simp at hc0; omega
                | succ _ => omega
          rw [adj1001Count_lt_nine_60 (by omega), Nat.zero_add]
          have hdiv2 : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rcases (show g = 1 ∨ g = 2 by omega) with rfl | rfl
          · have hc0_eq : c0 = 1 := by omega
            subst hc0_eq
            have hle := adj1001Count_div_two_le_60 (1 + 2 ^ 2 * m)
            have h4m : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
            rw [h4m, adj1001Count_two_mul_60] at hle
            exact hle
          · rw [show (2 : Nat) + 1 = 3 by rfl]
            have hle1 := adj1001Count_div_two_le_60 (c0 + 2 ^ 3 * m)
            have hle2 := adj1001Count_div_two_le_60 ((c0 + 2 ^ 3 * m) / 2)
            have hdiv4 : ((c0 + 2 ^ 3 * m) / 2) / 2 = 2 * m := by omega
            rw [hdiv4, adj1001Count_two_mul_60] at hle2
            omega
        · have hc0_lt_pow : c0 < 2 ^ g := by
            rw [Nat.pow_succ] at hc0
            omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hpow16 : 16 ≤ 2 ^ (g + 1) := by
            have hsp : g + 1 = 4 + (g - 3) := by omega
            rw [hsp, Nat.pow_add]
            have h1 := one_le_pow_pos 2 (g - 3) (by omega)
            have h24 : 2 ^ 4 = 16 := rfl
            omega
          have hsum_ge9 : 9 ≤ c0 + 2 ^ (g + 1) * m := by
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj1001Count_step_60 hsum_ge9, hhalf_eq]
          rcases Nat.lt_or_ge c0 9 with hc0_lt9 | hc0_ge9
          · rw [adj1001Count_lt_nine_60 hc0_lt9, Nat.zero_add]
            omega
          · have hmod16 : (c0 + 2 ^ (g + 1) * m) % 16 = c0 % 16 := by
              have h16dvd : 16 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 4 + (g - 3) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 3), by rfl⟩
              rcases h16dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj1001Count_step_60 hc0_ge9, hmod16]
            omega

private theorem adj101Count_lt_five_60 {n : Nat} (hn : n < 5) : adj101Count n = 0 := by
  rw [adj101Count]; simp [hn]

private theorem adj101Count_step_60 {n : Nat} (hn : 5 ≤ n) :
    adj101Count n = (if n % 8 == 5 then 1 else 0) + adj101Count (n / 2) := by
  rw [adj101Count]
  have hnot : ¬ (n < 5) := by omega
  simp [hnot]

/-- **3-Motif Packing Law:** `n % 4 == 3`, `n % 8 == 5`, and `n % 16 == 9` are pairwise mutually
    exclusive and require `n % 2 = 1` without firing on the MSB, so
    `adj101Count n + adj11Count n + adj1001Count n + 1 ≤ popcount n` for every `1 ≤ n`. -/
theorem three_motif_packing_le_popcount (n : Nat) (hn : 1 ≤ n) :
    adj101Count n + adj11Count n + adj1001Count n + 1 ≤ popcount n := by
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → adj101Count m + adj11Count m + adj1001Count m + 1 ≤ popcount m)
    n ?_ hn
  intro m ih hm
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · rw [adj101Count_lt_five_60 (by omega), adj11Count_lt_three_60 hm3, adj1001Count_lt_nine_60 (by omega)]
    rcases Nat.eq_zero_or_pos (popcount m) with hp0 | _
    · have hz := (popcount_eq_zero_iff m).mp hp0
      omega
    · omega
  · have hdiv_pos : 1 ≤ m / 2 := by omega
    have ih' := ih (m / 2) (by omega) hdiv_pos
    rw [adj11Count_step_60 hm3, popcount_step m (by omega)]
    rcases Nat.lt_or_ge m 5 with hm5 | hm5
    · rw [adj101Count_lt_five_60 hm5, adj1001Count_lt_nine_60 (by omega)]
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
    · rw [adj101Count_step_60 hm5]
      rcases Nat.lt_or_ge m 9 with hm9 | hm9
      · rw [adj1001Count_lt_nine_60 hm9]
        rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_odd
        · have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne (by omega)
          have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
          simp [hbeq8, hbeq4, hm_ev]; omega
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
      · rw [adj1001Count_step_60 hm9]
        rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_odd
        · have hbeq16 : (m % 16 == 9) = false := beq_false_of_ne (by omega)
          have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne (by omega)
          have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
          simp [hbeq16, hbeq8, hbeq4, hm_ev]; omega
        · rw [hm_odd]
          by_cases h9 : m % 16 = 9
          · have hbeq16 : (m % 16 == 9) = true := beq_iff_eq.mpr h9
            have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne (by omega)
            have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
            simp [hbeq16, hbeq8, hbeq4]; omega
          · have hbeq16 : (m % 16 == 9) = false := beq_false_of_ne h9
            by_cases h5 : m % 8 = 5
            · have hbeq8 : (m % 8 == 5) = true := beq_iff_eq.mpr h5
              have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne (by omega)
              simp [hbeq16, hbeq8, hbeq4]; omega
            · have hbeq8 : (m % 8 == 5) = false := beq_false_of_ne h5
              by_cases h3 : m % 4 = 3
              · have hbeq4 : (m % 4 == 3) = true := beq_iff_eq.mpr h3
                simp [hbeq16, hbeq8, hbeq4]; omega
              · have hbeq4 : (m % 4 == 3) = false := beq_false_of_ne h3
                simp [hbeq16, hbeq8, hbeq4]; omega

/-- 3-branch piecewise-maximum tropical bonus coupling `popcount`, `adj101Count`, `adj11Count`,
    and `adj1001Count`. -/
def tropicalV2BonusFrom (p a101 a11 a1001 : Nat) : Nat :=
  Nat.max
    (Nat.max
      (8 * Nat.min p 24 + Nat.min a101 24 + Nat.min a11 24 + Nat.min a1001 24)
      (7 * Nat.min p 24 + 2 * Nat.min a101 24 + 2 * Nat.min a11 24 + 2 * Nat.min a1001 24))
    (6 * Nat.min p 24 + 3 * Nat.min a101 24 + 3 * Nat.min a11 24 + 2 * Nat.min a1001 24)

theorem tropicalV2BonusFrom_mono {p1 p2 a1 a2 b1 b2 c1 c2 : Nat}
    (hp : p1 ≤ p2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    tropicalV2BonusFrom p1 a1 b1 c1 ≤ tropicalV2BonusFrom p2 a2 b2 c2 := by
  have min_mono : ∀ x y : Nat, x ≤ y → Nat.min x 24 ≤ Nat.min y 24 := by
    intro x y hxy
    simp only [Nat.min_def]
    split <;> split <;> omega
  have hp' := min_mono p1 p2 hp
  have ha' := min_mono a1 a2 ha
  have hb' := min_mono b1 b2 hb
  have hc' := min_mono c1 c2 hc
  unfold tropicalV2BonusFrom
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  · exact Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem tropicalV2Bonus_le_of_popcount {n k : Nat} (hn : 1 ≤ n)
    (hpop : popcount n = k + 1) (hk : k ≤ 8) :
    tropicalV2BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n) ≤
      9 * k + 8 := by
  have hpack := three_motif_packing_le_popcount n hn
  have mp : Nat.min (popcount n) 24 = k + 1 := by rw [hpop]; exact Nat.min_eq_left (by omega)
  have ma : Nat.min (adj101Count n) 24 = adj101Count n := Nat.min_eq_left (by omega)
  have mb : Nat.min (adj11Count n) 24 = adj11Count n := Nat.min_eq_left (by omega)
  have mc : Nat.min (adj1001Count n) 24 = adj1001Count n := Nat.min_eq_left (by omega)
  unfold tropicalV2BonusFrom
  rw [mp, ma, mb, mc]
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- 3-branch piecewise-maximum tropical v2 Control-Lyapunov potential on `Nat`. -/
def tropicalV2Pot (n : Nat) : Nat :=
  16 * bitLen n + 512 -
    tropicalV2BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n)

def tropicalV2PotFast64 (n : Nat) : Nat :=
  16 * bitLenFast64 n + 512 -
    tropicalV2BonusFrom (popFast64 n) (adj101Fast64 n) (adj11Fast64 n) (adj1001Fast64 n)

theorem tropicalV2PotFast64_eq (n : Nat) :
    tropicalV2PotFast64 n = tropicalV2Pot n := by
  unfold tropicalV2PotFast64 tropicalV2Pot
  rw [bitLenFast64_eq_bitLen, popFast64_eq_popcount, adj101Fast64_eq_adj101Count,
    adj11Fast64_eq_adj11Count, adj1001Fast64_eq_adj1001Count]

private theorem oddPart_two_pow_mul_odd_60 (k m : Nat) (hm : m % 2 = 1) :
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

private theorem syracuse_step_eval_60 {n v q : Nat} (hq : q % 2 = 1)
    (heq : 3 * n + 1 = 2 ^ v * q) : syracuseStep n = q := by
  unfold syracuseStep
  rw [heq]
  exact oddPart_two_pow_mul_odd_60 v q hq

/-- **Hard-Wall Separation (`268,436,223 = 2^28 + 767`, `popcount = 10`):**
    kernel-verifies that v1's `tropicalTwoBodyPot` FAILS to decrease across all `1 ≤ k ≤ 9`
    Syracuse steps (`k = 5` hits a `0`-gap draw), while `tropicalV2Pot` strictly drops at `k = 5`. -/
theorem tropicalTwoBodyPot_fails_on_268436223_and_v2_drops :
    134217728 < 268436223 ∧ popcount 268436223 = 10 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 9 →
      tropicalTwoBodyPot 268436223 ≤ tropicalTwoBodyPot (iterSyracuse k 268436223)) ∧
    tropicalV2Pot (iterSyracuse 5 268436223) < tropicalV2Pot 268436223 := by
  have hs1 : syracuseStep 268436223 = 402654335 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs2 : syracuseStep 402654335 = 603981503 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs3 : syracuseStep 603981503 = 905972255 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs4 : syracuseStep 905972255 = 1358958383 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs5 : syracuseStep 1358958383 = 2038437575 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs6 : syracuseStep 2038437575 = 3057656363 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs7 : syracuseStep 3057656363 = 4586484545 :=
    syracuse_step_eval_60 (v := 1) (by decide) (by decide)
  have hs8 : syracuseStep 4586484545 = 3439863409 :=
    syracuse_step_eval_60 (v := 2) (by decide) (by decide)
  have hs9 : syracuseStep 3439863409 = 2579897557 :=
    syracuse_step_eval_60 (v := 2) (by decide) (by decide)
  have hit1 : iterSyracuse 1 268436223 = 402654335 := by simp [iterSyracuse, hs1]
  have hit2 : iterSyracuse 2 268436223 = 603981503 := by simp [iterSyracuse, hs1, hs2]
  have hit3 : iterSyracuse 3 268436223 = 905972255 := by simp [iterSyracuse, hs1, hs2, hs3]
  have hit4 : iterSyracuse 4 268436223 = 1358958383 := by simp [iterSyracuse, hs1, hs2, hs3, hs4]
  have hit5 : iterSyracuse 5 268436223 = 2038437575 := by simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5]
  have hit6 : iterSyracuse 6 268436223 = 3057656363 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  have hit7 : iterSyracuse 7 268436223 = 4586484545 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hit8 : iterSyracuse 8 268436223 = 3439863409 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  have hit9 : iterSyracuse 9 268436223 = 2579897557 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
  have hpop10 : popcount 268436223 = 10 := by
    rw [← popFast64_eq_popcount]; decide
  refine ⟨by decide, hpop10, ?_, ?_⟩
  · intro k hk1 hk9
    rw [← tropicalTwoBodyPotFast64_eq 268436223]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hit1, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit2, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit3, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit4, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit5, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit6, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit7, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit8, ← tropicalTwoBodyPotFast64_eq]; decide
    · rw [hit9, ← tropicalTwoBodyPotFast64_eq]; decide
  · rw [hit5, ← tropicalV2PotFast64_eq 2038437575, ← tropicalV2PotFast64_eq 268436223]
    decide

/-- Total internal `1001_2` lower bound across a symbolic cluster chain. -/
def sumCluster1001 : Nat → List (Nat × Nat) → Nat
  | c0, [] => adj1001Fast64 c0
  | c0, (_, c1) :: rs => adj1001Fast64 c0 + sumCluster1001 c1 rs

private theorem pow_le_pow_60 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 _ (by decide)
  exact Nat.le_mul_of_pos_right (2 ^ a) hpos

private theorem isDisjointStrict_of_splitOverlapStrict_none_60 :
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
        have ih := isDisjointStrict_of_splitOverlapStrict_none_60 rs c1 hsub
        simp [isDisjointStrict, hlt, ih]
    · cases hsp

private theorem evalClusters_merge_head_60 (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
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

private theorem splitOverlapStrict_sound_60 :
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
            evalClusters_merge_head_60 c0 gmin c1 rs gs' hv_rs hlast
          rw [hgeq]
          exact Or.inl ⟨gsA, hvA, hgapA, heqA, hlastA⟩

private theorem adj11Count_shift_superadd_60 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj11Count c0 + adj11Count m ≤ adj11Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz
    simp [adj11Count_zero_60]
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · have ha0 : adj11Count 0 = 0 := adj11Count_zero_60
      have hm_eq : adj11Count (2 ^ (g + 1) * m) = adj11Count m := by
        have hstep2 : ∀ k x : Nat, adj11Count (2 ^ k * x) = adj11Count x := by
          intro k
          induction k with
          | zero => intro x; simp
          | succ k ihk =>
            intro x
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
            have hev2 : ∀ z : Nat, adj11Count (2 * z) = adj11Count z := by
              intro z
              rcases Nat.lt_or_ge z 2 with hz | hz
              · rw [adj11Count_lt_three_60 (by omega), adj11Count_lt_three_60 (by omega)]
              · rw [adj11Count_step_60 (by omega)]
                have hmod : (2 * z) % 4 ≠ 3 := by omega
                have hbeq : ((2 * z) % 4 == 3) = false := beq_false_of_ne hmod
                have hdiv : (2 * z) / 2 = z := by omega
                simp [hbeq, hdiv]
            rw [hev2, ihk]
        exact hstep2 (g + 1) m
      rw [ha0, Nat.zero_add, Nat.zero_add, hm_eq]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj11Count_zero_60, Nat.add_zero]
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
          rw [adj11Count_lt_three_60 (by omega), Nat.zero_add]
          have h3 : 3 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj11Count_step_60 h3, hhalf]
          have hev2 : ∀ z : Nat, adj11Count (2 * z) = adj11Count z := by
            intro z
            rcases Nat.lt_or_ge z 2 with hz | hz
            · rw [adj11Count_lt_three_60 (by omega), adj11Count_lt_three_60 (by omega)]
            · rw [adj11Count_step_60 (by omega)]
              have hmod : (2 * z) % 4 ≠ 3 := by omega
              have hbeq : ((2 * z) % 4 == 3) = false := beq_false_of_ne hmod
              have hdiv : (2 * z) / 2 = z := by omega
              simp [hbeq, hdiv]
          rw [hev2]
          omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
          have hdiv_lt : 2 * (c0 / 2) < 2 ^ g := by omega
          have ih' := ih (c0 / 2) m hdiv_lt
          have hsum_ge3 : 3 ≤ c0 + 2 ^ (g + 1) * m := by
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            have h1 : 1 ≤ 2 ^ (g + 1) := one_le_pow_pos 2 _ (by decide)
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj11Count_step_60 hsum_ge3, hhalf_eq]
          rcases Nat.lt_or_ge c0 3 with hc0_lt3 | hc0_ge3
          · rw [adj11Count_lt_three_60 hc0_lt3, Nat.zero_add]; omega
          · have hmod4 : (c0 + 2 ^ (g + 1) * m) % 4 = c0 % 4 := by
              have h4dvd : 4 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 2 + (g - 1) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 1), by rfl⟩
              rcases h4dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj11Count_step_60 hc0_ge3, hmod4]
            omega

private theorem adj101Count_shift_superadd_60 :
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
              · rw [adj101Count_lt_five_60 (by omega), adj101Count_lt_five_60 (by omega)]
              · rw [adj101Count_step_60 (by omega)]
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
          rw [adj101Count_lt_five_60 (by omega), Nat.zero_add]
          have h5 : 5 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj101Count_step_60 h5, hhalf]
          have hev2 : ∀ z : Nat, adj101Count (2 * z) = adj101Count z := by
            intro z
            rcases Nat.lt_or_ge z 3 with hz | hz
            · rw [adj101Count_lt_five_60 (by omega), adj101Count_lt_five_60 (by omega)]
            · rw [adj101Count_step_60 (by omega)]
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
            have hm1 : 2 ^ (g + 1) ≤ 2 ^ (g + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
            omega
          have hhalf_eq : (c0 + 2 ^ (g + 1) * m) / 2 = c0 / 2 + 2 ^ g * m := by
            have hpow : 2 ^ (g + 1) * m = 2 * (2 ^ g * m) := by
              rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ g) 2 m, Nat.mul_comm (2 ^ g * m) 2]
            rw [hpow]
            omega
          rw [adj101Count_step_60 hsum_ge5, hhalf_eq]
          rcases Nat.lt_or_ge c0 5 with hc0_lt5 | hc0_ge5
          · rw [adj101Count_lt_five_60 hc0_lt5, Nat.zero_add]; omega
          · have hmod8 : (c0 + 2 ^ (g + 1) * m) % 8 = c0 % 8 := by
              have h8dvd : 8 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 3 + (g - 2) := by omega
                rw [hsp, Nat.pow_add]
                exact ⟨2 ^ (g - 2), by rfl⟩
              rcases h8dvd with ⟨q, hq⟩
              rw [hq, Nat.mul_assoc]
              omega
            rw [adj101Count_step_60 hc0_ge5, hmod8]
            omega

private theorem strict_disjoint_invariants_60 :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjointStrict c0 rest = true →
      ValidGaps rest gs →
      1 ≤ lastCluster c0 rest →
      popcount (evalClusters c0 rest gs) = sumClusterPop64 c0 rest ∧
      sumCluster101 c0 rest ≤ adj101Count (evalClusters c0 rest gs) ∧
      sumCluster11 c0 rest ≤ adj11Count (evalClusters c0 rest gs) ∧
      sumCluster1001 c0 rest ≤ adj1001Count (evalClusters c0 rest gs) ∧
      2 ^ (sumGaps gs) * lastCluster c0 rest ≤ evalClusters c0 rest gs ∧
      evalClusters c0 rest gs < 2 ^ (sumGaps gs) * (lastCluster c0 rest + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv hlast
    cases gs with
    | cons _ _ => cases hv
    | nil =>
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumCluster1001,
        sumGaps, lastCluster, Nat.pow_zero, Nat.one_mul, popFast64_eq_popcount,
        adj101Fast64_eq_adj101Count, adj11Fast64_eq_adj11Count, adj1001Fast64_eq_adj1001Count]
      exact ⟨trivial, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega⟩
  | cons p rs ih =>
    intro c0 gs hdisj hv hlast
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨_, hgmin, hv_rs⟩ := hv
      simp only [isDisjointStrict, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      have h2g : 2 ^ gmin ≤ 2 ^ g := pow_le_pow_60 hgmin
      have hc0_2g : 2 * c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 h2g
      have hc0_g : c0 < 2 ^ g := by omega
      have hlast_rs : 1 ≤ lastCluster c1 rs := hlast
      obtain ⟨ih_pop, ih_101, ih_11, ih_1001, ih_lo, ih_hi⟩ :=
        ih c1 gs' hdisj.2 hv_rs hlast_rs
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumCluster1001,
        sumGaps, lastCluster]
      have hpop : popcount (c0 + 2 ^ g * evalClusters c1 rs gs') =
          popFast64 c0 + sumClusterPop64 c1 rs := by
        rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_g,
          ih_pop, popFast64_eq_popcount, Nat.add_comm]
      have h101 : adj101Fast64 c0 + sumCluster101 c1 rs ≤
          adj101Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj101Fast64_eq_adj101Count]
        have hs := adj101Count_shift_superadd_60 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h11 : adj11Fast64 c0 + sumCluster11 c1 rs ≤
          adj11Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj11Fast64_eq_adj11Count]
        have hs := adj11Count_shift_superadd_60 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h1001 : adj1001Fast64 c0 + sumCluster1001 c1 rs ≤
          adj1001Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj1001Fast64_eq_adj1001Count]
        have hs := adj1001Count_shift_superadd g c0 (evalClusters c1 rs gs') hc0_2g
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
      exact ⟨hpop, h101, h11, h1001, hlo, hhi⟩

private theorem bitLen_of_gap_bracket_60 (S_gap L m : Nat) (hL : 1 ≤ L)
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
      have hpow_le : 2 ^ (S_gap + bitLen L) ≤ 2 ^ (bitLen m - 1) := pow_le_pow_60 (by omega)
      have hlo_m := two_pow_bitLen_sub_one_le m hm_pos
      omega
    · exact hle
  have hbl_m_ge : S_gap + bitLen L ≤ bitLen m := by
    rcases Nat.lt_or_ge (bitLen m) (S_gap + bitLen L) with hlt | hge
    · exfalso
      have hm_lt := lt_two_pow_bitLen m
      have hpow_le : 2 ^ bitLen m ≤ 2 ^ (S_gap + bitLen L - 1) := pow_le_pow_60 (by omega)
      omega
    · exact hge
  omega

private theorem lastCluster_mul3_60 (rest : List (Nat × Nat)) (c0 : Nat) :
    lastCluster (3 * c0 + 1) (mul3Clusters rest) =
      if rest.isEmpty then 3 * c0 + 1 else 3 * lastCluster c0 rest := by
  induction rest generalizing c0 with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨_, c1⟩
    cases rs with
    | nil => simp [mul3Clusters, lastCluster]
    | cons _ _ =>
      have ih' := ih c1
      simp only [mul3Clusters, List.isEmpty_cons] at ih' ⊢
      exact ih'

private theorem lastCluster_pos_mul3_60 (rest : List (Nat × Nat)) (c0 : Nat)
    (hl : 1 ≤ lastCluster c0 rest) :
    1 ≤ lastCluster (3 * c0 + 1) (mul3Clusters rest) := by
  rw [lastCluster_mul3_60]
  split <;> omega

private theorem evalClusters_mul3_60 :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], _, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_60 rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_60 (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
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
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_60 rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_60 (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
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

private theorem evalClusters_odd_of_c0_odd_60 (c0 : Nat) (rest : List (Nat × Nat))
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

private theorem oddPart_half_of_even_60 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_of_odd_60 (m : Nat) (hodd : m % 2 = 1) :
    oddPart m = m := by
  rw [oddPart]; split <;> omega

private theorem oddPart_zero_eq_zero_60 : oddPart 0 = 0 := by
  rw [oddPart]; split <;> omega

/-- Reflected Variable-Horizon (`1 ≤ step ≤ 8`) Symbolic `tropicalV2Pot` Drop Automaton. -/
def certifyV2Drop :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, step, remBits, gapLoss, rhsLB, c0, rest =>
    match splitOverlapStrict c0 rest with
    | some ((cA, rsA, dropA), (cB, rsB)) =>
      certifyV2Drop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
      certifyV2Drop fuel step remBits gapLoss rhsLB cB rsB
    | none =>
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false
          else certifyV2Drop fuel step 0 gapLoss rhsLB (c0 / 2) []
        else
          let lhs := 16 * bitLenFast64 c0 + 512 -
            tropicalV2BonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0) (adj1001Fast64 c0)
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyV2Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
          else if 8 ≤ step then false
          else certifyV2Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
              ((gmin1 - 1, c1) :: rs)
          else
            certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
            certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
        else
          let cLast := lastCluster c0 ((gmin1, c1) :: rs)
          let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
          let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
          let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
          let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
          let lhs := 16 * bitLenFast64 cLast + 512 -
            tropicalV2BonusFrom curPop cur101 cur11 cur1001
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyV2Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))
          else if 8 ≤ step then false
          else certifyV2Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs))

/-- Soundness of `certifyV2Drop`: every certified tree forces `tropicalV2Pot` to drop strictly
    within `1 ≤ k ≤ 8` Syracuse steps. -/
theorem certifyV2Drop_sound :
    ∀ (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
      (gs : List Nat) (initGaps z0 : Nat),
      certifyV2Drop fuel step remBits gapLoss rhsLB c0 rest = true →
      step ≤ 8 →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      sumGaps gs + gapLoss = initGaps →
      1 ≤ lastCluster c0 rest →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      16 * initGaps + rhsLB ≤ tropicalV2Pot z0 →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
        tropicalV2Pot (iterSyracuse k z0) < tropicalV2Pot z0 := by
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
      · rw [h0, oddPart_zero_eq_zero_60] at hoddPart
        rw [← hoddPart] at hiter_odd
        omega
      · exact hpos
    unfold certifyV2Drop at hcert
    cases hsp : splitOverlapStrict c0 rest with
    | some pair =>
      rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
      simp only [hsp, Bool.and_eq_true] at hcert
      rcases splitOverlapStrict_sound_60 rest c0 gs cA rsA dropA cB rsB hsp hv hlast with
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
        isDisjointStrict_of_splitOverlapStrict_none_60 rest c0 hsp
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
                rw [oddPart_half_of_even_60 c0 hm_pos hc0_ev]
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
              rw [hev_eq, oddPart_of_odd_60 c0 hc0_odd] at hoddPart
              have hpot_c0 : tropicalV2Pot c0 =
                  16 * bitLenFast64 c0 + 512 -
                    tropicalV2BonusFrom (popFast64 c0) (adj101Fast64 c0)
                      (adj11Fast64 c0) (adj1001Fast64 c0) := by
                rw [← tropicalV2PotFast64_eq c0]; rfl
              have hsg0 : sumGaps [] = 0 := rfl
              rw [hsg0, Nat.zero_add] at hsum_eq
              by_cases h1s : 1 ≤ step
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases hlt :
                    16 * bitLenFast64 c0 + 512 -
                      tropicalV2BonusFrom (popFast64 c0) (adj101Fast64 c0)
                        (adj11Fast64 c0) (adj1001Fast64 c0) < rhsLB + 16 * gapLoss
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
              evalClusters_even_halve_60 c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
            have hhalf_odd :
                oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                  iterSyracuse step z0 := by
              rw [← hhalf_tot, oddPart_half_of_even_60 _ hm_pos hev_tot]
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
              evalClusters_odd_of_c0_odd_60 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                ⟨hg1_pos, hg1_le, hv_rs⟩
            have hev_eq :
                evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
              rw [← oddPart_of_odd_60 _ hev_odd]
              exact hoddPart
            obtain ⟨hpop_eq, h101_le, h11_le, h1001_le, hlo_ev, hhi_ev⟩ :=
              strict_disjoint_invariants_60 ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                ⟨hg1_pos, hg1_le, hv_rs⟩ hlast
            have hbl_eq : bitLen (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                sumGaps (g1 :: gs') + bitLen (lastCluster c0 ((gmin1, c1) :: rs)) :=
              bitLen_of_gap_bracket_60 (sumGaps (g1 :: gs')) (lastCluster c0 ((gmin1, c1) :: rs))
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) hlast hlo_ev hhi_ev
            have hbonus_mono :
                tropicalV2BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                  (sumCluster101 c0 ((gmin1, c1) :: rs))
                  (sumCluster11 c0 ((gmin1, c1) :: rs))
                  (sumCluster1001 c0 ((gmin1, c1) :: rs)) ≤
                tropicalV2BonusFrom
                  (popcount (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj101Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj11Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj1001Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) := by
              rw [hpop_eq]
              exact tropicalV2BonusFrom_mono (Nat.le_refl _) h101_le h11_le h1001_le
            have hpot_ub :
                tropicalV2Pot (iterSyracuse step z0) ≤
                  16 * sumGaps (g1 :: gs') +
                    (16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 512 -
                      tropicalV2BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                        (sumCluster101 c0 ((gmin1, c1) :: rs))
                        (sumCluster11 c0 ((gmin1, c1) :: rs))
                        (sumCluster1001 c0 ((gmin1, c1) :: rs))) := by
              rw [← hev_eq]
              unfold tropicalV2Pot
              rw [hbl_eq, bitLenFast64_eq_bitLen]
              omega
            have hdist : 16 * initGaps = 16 * sumGaps (g1 :: gs') + 16 * gapLoss := by
              rw [← hsum_eq, Nat.mul_add]
            by_cases h1s : 1 ≤ step
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases hlt :
                  16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 512 -
                    tropicalV2BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                      (sumCluster101 c0 ((gmin1, c1) :: rs))
                      (sumCluster11 c0 ((gmin1, c1) :: rs))
                      (sumCluster1001 c0 ((gmin1, c1) :: rs)) < rhsLB + 16 * gapLoss
              · refine ⟨step, h1s, hstep8, ?_⟩
                omega
              · simp only [hlt, ↓reduceIte] at hcert
                by_cases h8 : 8 ≤ step
                · simp only [h8, ↓reduceIte] at hcert; cases hcert
                · simp only [h8, ↓reduceIte] at hcert
                  obtain ⟨hv_next, hstep_eq⟩ :=
                    evalClusters_odd_step_60 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  have hlast' := lastCluster_pos_mul3_60 ((gmin1, c1) :: rs) c0 hlast
                  exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                    hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases h8 : 8 ≤ step
              · simp only [h8, ↓reduceIte] at hcert; cases hcert
              · simp only [h8, ↓reduceIte] at hcert
                obtain ⟨hv_next, hstep_eq⟩ :=
                  evalClusters_odd_step_60 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                    ⟨hg1_pos, hg1_le, hv_rs⟩
                have hoddPart' :
                    oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                      (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                  rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                  rfl
                have hlast' := lastCluster_pos_mul3_60 ((gmin1, c1) :: rs) c0 hlast
                exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                  (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                  hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0

private theorem two_pow_sumGaps_le_evalUnit_60 :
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
    obtain ⟨ih_lo, ih_hi, ih_last⟩ := two_pow_sumGaps_le_evalUnit_60 k gs' hv'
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

private theorem certifyV2Drop_unfold
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat)) :
    certifyV2Drop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      match splitOverlapStrict c0 rest with
      | some ((cA', rsA', dropA'), (cB', rsB')) =>
        certifyV2Drop fuel step (remBits - dropA') (gapLoss + dropA') rhsLB cA' rsA' &&
        certifyV2Drop fuel step remBits gapLoss rhsLB cB' rsB'
      | none =>
        match rest with
        | [] =>
          if 1 ≤ remBits then true
          else if c0 % 2 == 0 then
            if c0 == 0 then false
            else certifyV2Drop fuel step 0 gapLoss rhsLB (c0 / 2) []
          else
            let lhs := 16 * bitLenFast64 c0 + 512 -
              tropicalV2BonusFrom (popFast64 c0) (adj101Fast64 c0)
                (adj11Fast64 c0) (adj1001Fast64 c0)
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyV2Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
            else if 8 ≤ step then false
            else certifyV2Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
        | (gmin1, c1) :: rs =>
          if c0 % 2 == 0 then
            if 2 ≤ gmin1 then
              certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                ((gmin1 - 1, c1) :: rs)
            else
              certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
              certifyV2Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
          else
            let cLast := lastCluster c0 ((gmin1, c1) :: rs)
            let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
            let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
            let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
            let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
            let lhs := 16 * bitLenFast64 cLast + 512 -
              tropicalV2BonusFrom curPop cur101 cur11 cur1001
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyV2Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                (mul3Clusters ((gmin1, c1) :: rs))
            else if 8 ≤ step then false
            else certifyV2Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs)) := rfl

private theorem certifyV2Drop_split_eq
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
    (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat))
    (hsp : splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB))) :
    certifyV2Drop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      (certifyV2Drop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
       certifyV2Drop fuel step remBits gapLoss rhsLB cB rsB) := by
  rw [certifyV2Drop_unfold, hsp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem v2_q2_cert_60 :
    certifyV2Drop 250 0 27 0 511 1 [(1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem v2_q3_cert_60 :
    certifyV2Drop 250 0 27 0 502 1 [(1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem v2_q4_cert_60 :
    certifyV2Drop 250 0 27 0 493 1 [(1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem v2_q5_cert_60 :
    certifyV2Drop 250 0 27 0 484 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
private theorem v2_q6_cert_60 :
    certifyV2Drop 250 0 27 0 475 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q7_cert_60 :
    certifyV2Drop 250 0 27 0 466 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q8_AA_60 :
    certifyV2Drop 248 0 27 0 457 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q8_AB_60 :
    certifyV2Drop 248 0 27 0 457 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q8_BA_60 :
    certifyV2Drop 248 0 27 0 457 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q8_BB_60 :
    certifyV2Drop 248 0 27 0 457 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem v2_q8_cert_60 :
    certifyV2Drop 250 0 27 0 457 1
      [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV2Drop_split_eq 249 0 27 0 457 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 248 0 27 0 457 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 248 0 27 0 457 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v2_q8_AA_60, v2_q8_AB_60, v2_q8_BA_60, v2_q8_BB_60]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_AAA_60 :
    certifyV2Drop 247 0 27 0 448 15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_AAB_60 :
    certifyV2Drop 247 0 27 0 448 7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_ABA_60 :
    certifyV2Drop 247 0 27 0 448 3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_ABBA_60 :
    certifyV2Drop 246 0 27 0 448 3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_ABBB_60 :
    certifyV2Drop 246 0 27 0 448 3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_BAA_60 :
    certifyV2Drop 247 0 27 0 448 1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_BAB_60 :
    certifyV2Drop 247 0 27 0 448 1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_BBA_60 :
    certifyV2Drop 247 0 27 0 448 1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v2_q9_BBB_60 :
    certifyV2Drop 247 0 27 0 448 1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem v2_q9_cert_60 :
    certifyV2Drop 250 0 27 0 448 1
      [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV2Drop_split_eq 249 0 27 0 448 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 248 0 27 0 448 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 247 0 27 0 448 7
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 247 0 27 0 448 3
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 246 0 27 0 448 3
    [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 248 0 27 0 448 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 247 0 27 0 448 1
    [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [certifyV2Drop_split_eq 247 0 27 0 448 1
    [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v2_q9_AAA_60, v2_q9_AAB_60, v2_q9_ABA_60, v2_q9_ABBA_60, v2_q9_ABBB_60,
    v2_q9_BAA_60, v2_q9_BAB_60, v2_q9_BBA_60, v2_q9_BBB_60]
  rfl

/-- **Phase 60 Milestone 2 Theorem (Variable-Horizon Tropical v2 Control on `popcount ≤ 9` Above `2^27`):**
    for **every** odd `x > 134,217,728` with `popcount x ≤ 9`, there exists a Syracuse stopping
    time `1 ≤ k ≤ 8` strictly decreasing `tropicalV2Pot (iterSyracuse k x) < tropicalV2Pot x`. -/
theorem odd_gt_134m_popcount_le_nine_tropicalV2_drop (x : Nat)
    (hx : 134217728 < x) (hx_odd : x % 2 = 1) (hpop : popcount x ≤ 9) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
      tropicalV2Pot (iterSyracuse k x) < tropicalV2Pot x := by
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
      k ≤ 8 →
      rhsLB = 16 + 512 - (9 * k + 8) →
      certifyV2Drop 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) = true →
      ∃ t : Nat, 1 ≤ t ∧ t ≤ 8 ∧
        tropicalV2Pot (iterSyracuse t x) < tropicalV2Pot x := by
    intro k rhsLB hpk hk8 hrhs hcert
    obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp k x hx_odd hpk
    obtain ⟨hlo, hhi, hlast_eq⟩ := two_pow_sumGaps_le_evalUnit_60 k gs hv
    rw [← heq] at hlo hhi
    have hpow27 : 2 ^ 27 < 2 ^ (sumGaps gs + 1) := by
      have h27 : 2 ^ 27 = 134217728 := by decide
      omega
    have hrem27 : 27 ≤ sumGaps gs := by
      rcases Nat.lt_or_ge (sumGaps gs) 27 with hbad | hok
      · have hle_exp : sumGaps gs + 1 ≤ 27 := hbad
        have hpow_le := pow_le_pow_60 hle_exp
        omega
      · exact hok
    have hodd_ev : oddPart (evalClusters 1 (List.replicate k (1, 1)) gs) = iterSyracuse 0 x := by
      rw [← heq]
      exact oddPart_of_odd_60 x hx_odd
    have hbl_x : bitLen x = sumGaps gs + 1 := by
      have hlo' : 2 ^ sumGaps gs * 1 ≤ x := by simpa using hlo
      have hhi' : x < 2 ^ sumGaps gs * (1 + 1) := by
        rw [Nat.pow_succ] at hhi
        omega
      have h1 : bitLen 1 = 1 := by
        rw [← bitLenFast64_eq_bitLen]
        decide
      simpa [h1] using bitLen_of_gap_bracket_60 (sumGaps gs) 1 x (by decide) hlo' hhi'
    have hbonus_le := tropicalV2Bonus_le_of_popcount (by omega : 1 ≤ x) hpk hk8
    have hpot_ge : 16 * sumGaps gs + rhsLB ≤ tropicalV2Pot x := by
      unfold tropicalV2Pot
      rw [hbl_x]
      omega
    exact certifyV2Drop_sound 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) gs
      (sumGaps gs) x hcert (by decide) hx_odd hv hrem27 (Nat.add_zero _)
      (by rw [hlast_eq]; decide) hodd_ev hpot_ge
  rcases (show popcount x = 2 ∨ popcount x = 3 ∨ popcount x = 4 ∨ popcount x = 5 ∨
      popcount x = 6 ∨ popcount x = 7 ∨ popcount x = 8 ∨ popcount x = 9 by omega) with
    hp | hp | hp | hp | hp | hp | hp | hp
  · exact run_cert 1 511 hp (by omega) rfl v2_q2_cert_60
  · exact run_cert 2 502 hp (by omega) rfl v2_q3_cert_60
  · exact run_cert 3 493 hp (by omega) rfl v2_q4_cert_60
  · exact run_cert 4 484 hp (by omega) rfl v2_q5_cert_60
  · exact run_cert 5 475 hp (by omega) rfl v2_q6_cert_60
  · exact run_cert 6 466 hp (by omega) rfl v2_q7_cert_60
  · exact run_cert 7 457 hp (by omega) rfl v2_q8_cert_60
  · exact run_cert 8 448 hp (by omega) rfl v2_q9_cert_60

/-- Explicit Non-Vacuity Witness for `popcount = 9` (`805,306,687 = 3 * 2^28 + 2^8 + 63`). -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n = 9 ∧
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV2Pot (iterSyracuse k n) < tropicalV2Pot n) :=
  ⟨805306687, by decide, by decide, by rw [← popFast64_eq_popcount]; decide,
    odd_gt_134m_popcount_le_nine_tropicalV2_drop 805306687 (by decide) (by decide)
      (by rw [← popFast64_eq_popcount]; decide)⟩

/-- Explicit Non-Vacuity Witness for `popcount = 10` (`268,436,223`) wall separation. -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n = 10 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 9 → tropicalTwoBodyPot n ≤ tropicalTwoBodyPot (iterSyracuse k n)) ∧
    tropicalV2Pot (iterSyracuse 5 n) < tropicalV2Pot n :=
  ⟨268436223,
   tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.1,
   by decide,
   tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.1,
   tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.2.1,
   tropicalTwoBodyPot_fails_on_268436223_and_v2_drops.2.2.2⟩

end CollatzLean
