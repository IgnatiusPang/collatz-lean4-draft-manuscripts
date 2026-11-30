import CollatzLean.TropicalV2Control

namespace CollatzLean

/-!
# Phase 61 Milestone 2A: All-Popcount Tight-vs-Wide Gap Partition & Tropical v3 Control

Bridges tight binary motifs (`11_2`, `101_2`, `1001_2`) with wide gaps (`d_i ≥ 4`) across
**arbitrary, unbounded `popcount`**:

1. **Exact All-Popcount Gap Partition (`all_popcount_gap_count_partition`,
   `all_popcount_bitLen_span_partition`, `four_mul_wideGapCount_le_wideGapSpan`):**
   Proves for **every** odd `n ≥ 1` (arbitrary `popcount`):
   - `adj11Count n + adj101Count n + adj1001Count n + wideGapCount n + 1 = popcount n`,
   - `adj11Count n + 2 * adj101Count n + 3 * adj1001Count n + wideGapSpan n + 1 = bitLen n`,
   - `4 * wideGapCount n ≤ wideGapSpan n`.
2. **Unbounded-Popcount Zero-Tight-Motif Contraction (`zero_tight_motifs_implies_syracuse_strict_drop`):**
   For **every** odd `n ≥ 9` of arbitrary `popcount`, `adj11Count n + adj101Count n + adj1001Count n = 0`
   forces `n % 16 = 1`, `syracuseVal n = 2`, `4 * syracuseStep n = 3 * n + 1`, and `syracuseStep n < n`.
3. **3-Branch Tropical v3 Potential (`tropicalV3Pot`) & `popcount = 10` Hard-Wall Separation:**
   Defeats Phase 60's `tropicalV2Pot` across all `1 ≤ k ≤ 8` Syracuse steps on
   `247,464,027 > 2^27` (`popcount = 10`), while `tropicalV3Pot` strictly drops at `k = 7`, and
   provides `certifyV3Drop` + `certifyV3Drop_sound` + `certifyV3Drop_split_eq` for `TropicalV3Cert10`.
-/

/-- Recursive LSB gap scanner accumulating `(wideGapCount, wideGapSpan)` after stripping to `1`. -/
def wideGapPair (d m : Nat) : Nat × Nat :=
  if _h : m = 0 then (0, 0)
  else if m % 2 = 1 then
    let recPair := wideGapPair 1 (m / 2)
    ((if 4 ≤ d then 1 else 0) + recPair.1, (if 4 ≤ d then d else 0) + recPair.2)
  else
    wideGapPair (d + 1) (m / 2)
termination_by m
decreasing_by all_goals omega

/-- Count of wide exponent gaps (`d_i ≥ 4`, i.e. separated by at least 3 zeros) in `n`. -/
def wideGapCount (n : Nat) : Nat :=
  if n = 0 then 0 else (wideGapPair 1 (oddPart n / 2)).1

/-- Total bit-span sum of wide exponent gaps (`d_i ≥ 4`) in `n`. -/
def wideGapSpan (n : Nat) : Nat :=
  if n = 0 then 0 else (wideGapPair 1 (oddPart n / 2)).2

def wideGapPairFuel : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, d, m =>
    if m = 0 then (0, 0)
    else if m % 2 = 1 then
      let recPair := wideGapPairFuel fuel 1 (m / 2)
      ((if 4 ≤ d then 1 else 0) + recPair.1, (if 4 ≤ d then d else 0) + recPair.2)
    else
      wideGapPairFuel fuel (d + 1) (m / 2)

theorem wideGapPairFuel_eq :
    ∀ fuel d m : Nat, m < 2 ^ fuel → wideGapPairFuel fuel d m = wideGapPair d m
  | 0, d, m, hm => by
    have hz : m = 0 := by
      have h0 : 2 ^ 0 = 1 := rfl
      omega
    subst hz
    rw [wideGapPair]; rfl
  | fuel + 1, d, m, hm => by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [wideGapPair, wideGapPairFuel]; simp
    · have hdiv : m / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hm; omega
      have ih1 := wideGapPairFuel_eq fuel 1 (m / 2) hdiv
      have ihd := wideGapPairFuel_eq fuel (d + 1) (m / 2) hdiv
      have hne : m ≠ 0 := by omega
      rw [wideGapPairFuel, wideGapPair]
      simp only [hne, ↓reduceIte, ↓reduceDIte]
      by_cases hodd : m % 2 = 1
      · simp [hodd, ih1]
      · simp [hodd, ihd]

private theorem wideGapPair_zero (d : Nat) : wideGapPair d 0 = (0, 0) := by
  rw [wideGapPair]; simp

private theorem wideGapPair_odd {d m : Nat} (_hm_pos : 0 < m) (hodd : m % 2 = 1) :
    wideGapPair d m =
      ((if 4 ≤ d then 1 else 0) + (wideGapPair 1 (m / 2)).1,
       (if 4 ≤ d then d else 0) + (wideGapPair 1 (m / 2)).2) := by
  rw [wideGapPair]
  have hne : m ≠ 0 := by omega
  simp [hne, hodd]

private theorem wideGapPair_even {d m : Nat} (hm_pos : 0 < m) (hev : m % 2 = 0) :
    wideGapPair d m = wideGapPair (d + 1) (m / 2) := by
  rw [wideGapPair]
  have hne : m ≠ 0 := by omega
  have hne1 : m % 2 ≠ 1 := by omega
  simp [hne, hne1]

private theorem wideGapPair_two_pow_mul (k d u : Nat) (hu : u % 2 = 1) :
    wideGapPair d (2 ^ k * u) =
      ((if 4 ≤ d + k then 1 else 0) + (wideGapPair 1 (u / 2)).1,
       (if 4 ≤ d + k then d + k else 0) + (wideGapPair 1 (u / 2)).2) := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    exact wideGapPair_odd (by omega) hu
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) * u := by
      have hp := one_le_pow_pos 2 (k + 1) (by decide)
      exact Nat.mul_pos hp (by omega)
    have hev : (2 ^ (k + 1) * u) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
      omega
    have hdiv : (2 ^ (k + 1) * u) / 2 = 2 ^ k * u := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
      omega
    rw [wideGapPair_even hpos hev, hdiv, ih (d + 1), show d + 1 + k = d + (k + 1) by omega]

theorem wideGapPair_four_le_span :
    ∀ m d : Nat, 4 * (wideGapPair d m).1 ≤ (wideGapPair d m).2 := by
  intro m
  refine Nat.strongRecOn (motive := fun m => ∀ d : Nat, 4 * (wideGapPair d m).1 ≤ (wideGapPair d m).2) m ?_
  intro m ih d
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [wideGapPair_zero]; decide
  · rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
    · rw [wideGapPair_even hm_pos hev]
      exact ih (m / 2) (by omega) (d + 1)
    · rw [wideGapPair_odd hm_pos hodd]
      dsimp only
      have ih' := ih (m / 2) (by omega) 1
      by_cases hd : 4 ≤ d
      · simp only [hd, ↓reduceIte]; omega
      · simp only [hd, ↓reduceIte]; omega

/-- For every `n : Nat`, each wide gap contributes at least `4` bits:
    `4 * wideGapCount n ≤ wideGapSpan n`. -/
theorem four_mul_wideGapCount_le_wideGapSpan (n : Nat) :
    4 * wideGapCount n ≤ wideGapSpan n := by
  unfold wideGapCount wideGapSpan
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact wideGapPair_four_le_span (oddPart n / 2) 1

private theorem oddPart_of_odd_61 {n : Nat} (hodd : n % 2 = 1) : oddPart n = n := by
  rw [oddPart]
  split <;> omega

private theorem wideGap_step_add {g u : Nat} (hg : 1 ≤ g) (hu : u % 2 = 1) :
    wideGapCount (1 + 2 ^ g * u) = (if 4 ≤ g then 1 else 0) + wideGapCount u ∧
    wideGapSpan (1 + 2 ^ g * u) = (if 4 ≤ g then g else 0) + wideGapSpan u := by
  have hpow : 2 ^ g * u = 2 * (2 ^ (g - 1) * u) := by
    have hsp : g = (g - 1) + 1 := by omega
    calc
      2 ^ g * u = 2 ^ ((g - 1) + 1) * u := by rw [← hsp]
      _ = (2 ^ (g - 1) * 2) * u := by rw [Nat.pow_succ]
      _ = 2 * (2 ^ (g - 1) * u) := by rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ (g - 1) * u) 2]
  have hn_odd : (1 + 2 ^ g * u) % 2 = 1 := by rw [hpow]; omega
  have hn_div : (1 + 2 ^ g * u) / 2 = 2 ^ (g - 1) * u := by rw [hpow]; omega
  have hp_eq := wideGapPair_two_pow_mul (g - 1) 1 u hu
  rw [show 1 + (g - 1) = g by omega] at hp_eq
  have hne1 : 1 + 2 ^ g * u ≠ 0 := by omega
  have hne2 : u ≠ 0 := by omega
  constructor
  · unfold wideGapCount
    simp [hne2, oddPart_of_odd_61 hn_odd, oddPart_of_odd_61 hu, hn_div, hp_eq]
  · unfold wideGapSpan
    simp [hne2, oddPart_of_odd_61 hn_odd, oddPart_of_odd_61 hu, hn_div, hp_eq]

private theorem adj11Count_zero_61 : adj11Count 0 = 0 := by rw [adj11Count]; simp
private theorem adj11Count_lt_three_61 {n : Nat} (hn : n < 3) : adj11Count n = 0 := by
  rw [adj11Count]; simp [hn]
private theorem adj11Count_step_61 {n : Nat} (hn : 3 ≤ n) :
    adj11Count n = (if n % 4 == 3 then 1 else 0) + adj11Count (n / 2) := by
  rw [adj11Count]
  have hnot : ¬ (n < 3) := by omega
  simp [hnot]

private theorem adj101Count_zero_61 : adj101Count 0 = 0 := by rw [adj101Count]; simp
private theorem adj101Count_lt_five_61 {n : Nat} (hn : n < 5) : adj101Count n = 0 := by
  rw [adj101Count]; simp [hn]
private theorem adj101Count_step_61 {n : Nat} (hn : 5 ≤ n) :
    adj101Count n = (if n % 8 == 5 then 1 else 0) + adj101Count (n / 2) := by
  rw [adj101Count]
  have hnot : ¬ (n < 5) := by omega
  simp [hnot]

private theorem adj1001Count_zero_61 : adj1001Count 0 = 0 := by rw [adj1001Count]; simp
private theorem adj1001Count_lt_nine_61 {n : Nat} (hn : n < 9) : adj1001Count n = 0 := by
  rw [adj1001Count]; simp [hn]
private theorem adj1001Count_step_61 {n : Nat} (hn : 9 ≤ n) :
    adj1001Count n = (if n % 16 == 9 then 1 else 0) + adj1001Count (n / 2) := by
  rw [adj1001Count]
  have hnot : ¬ (n < 9) := by omega
  simp [hnot]

private theorem adj11Count_two_mul_61 (m : Nat) : adj11Count (2 * m) = adj11Count m := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rw [adj11Count_lt_three_61 (by omega), adj11Count_lt_three_61 (by omega)]
  · rw [adj11Count_step_61 (by omega)]
    have hmod : (2 * m) % 4 ≠ 3 := by omega
    have hbeq : ((2 * m) % 4 == 3) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj11Count_two_pow_mul_61 (k m : Nat) : adj11Count (2 ^ k * m) = adj11Count m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj11Count_two_mul_61, ih]

private theorem adj101Count_two_mul_61 (m : Nat) : adj101Count (2 * m) = adj101Count m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · rw [adj101Count_lt_five_61 (by omega), adj101Count_lt_five_61 (by omega)]
  · rw [adj101Count_step_61 (by omega)]
    have hmod : (2 * m) % 8 ≠ 5 := by omega
    have hbeq : ((2 * m) % 8 == 5) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj101Count_two_pow_mul_61 (k m : Nat) : adj101Count (2 ^ k * m) = adj101Count m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj101Count_two_mul_61, ih]

private theorem adj1001Count_two_mul_61 (m : Nat) : adj1001Count (2 * m) = adj1001Count m := by
  rcases Nat.lt_or_ge m 5 with hm | hm
  · rw [adj1001Count_lt_nine_61 (by omega), adj1001Count_lt_nine_61 (by omega)]
  · rw [adj1001Count_step_61 (by omega)]
    have hmod : (2 * m) % 16 ≠ 9 := by omega
    have hbeq : ((2 * m) % 16 == 9) = false := beq_false_of_ne hmod
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hbeq, hdiv]

private theorem adj1001Count_two_pow_mul_61 (k m : Nat) :
    adj1001Count (2 ^ k * m) = adj1001Count m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, adj1001Count_two_mul_61, ih]

private theorem adj_tight_step_add {g u : Nat} (hg : 1 ≤ g) (hu : u % 2 = 1) :
    adj11Count (1 + 2 ^ g * u) = (if g = 1 then 1 else 0) + adj11Count u ∧
    adj101Count (1 + 2 ^ g * u) = (if g = 2 then 1 else 0) + adj101Count u ∧
    adj1001Count (1 + 2 ^ g * u) = (if g = 3 then 1 else 0) + adj1001Count u := by
  have hpow : 2 ^ g * u = 2 * (2 ^ (g - 1) * u) := by
    have hsp : g = (g - 1) + 1 := by omega
    calc
      2 ^ g * u = 2 ^ ((g - 1) + 1) * u := by rw [← hsp]
      _ = (2 ^ (g - 1) * 2) * u := by rw [Nat.pow_succ]
      _ = 2 * (2 ^ (g - 1) * u) := by rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ (g - 1) * u) 2]
  have hpow_ge2 : 2 ≤ 2 ^ g := by
    have hp := one_le_pow_pos 2 (g - 1) (by decide)
    have hsp : g = (g - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]; omega
  have hdiv : (1 + 2 ^ g * u) / 2 = 2 ^ (g - 1) * u := by rw [hpow]; omega
  have hge3 : 3 ≤ 1 + 2 ^ g * u := by
    have hm := Nat.mul_le_mul_left (2 ^ g) (by omega : 1 ≤ u)
    omega
  have h11 : adj11Count (1 + 2 ^ g * u) = (if g = 1 then 1 else 0) + adj11Count u := by
    rw [adj11Count_step_61 hge3, hdiv, adj11Count_two_pow_mul_61]
    by_cases hg1 : g = 1
    · subst hg1
      have hmod : (1 + 2 ^ 1 * u) % 4 = 3 := by omega
      have hbeq : ((1 + 2 ^ 1 * u) % 4 == 3) = true := beq_iff_eq.mpr hmod
      simp [hbeq]
    · have h4dvd : 4 ∣ 2 ^ g := by
        have hsp : g = 2 + (g - 2) := by omega
        rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 2), rfl⟩
      rcases h4dvd with ⟨q, hq⟩
      have hmod : (1 + 2 ^ g * u) % 4 = 1 := by rw [hq, Nat.mul_assoc]; omega
      have hbeq : ((1 + 2 ^ g * u) % 4 == 3) = false := beq_false_of_ne (by omega)
      simp [hg1, hbeq]
  have h101 : adj101Count (1 + 2 ^ g * u) = (if g = 2 then 1 else 0) + adj101Count u := by
    by_cases hg1 : g = 1
    · subst hg1
      by_cases hu1 : u = 1
      · subst hu1
        rw [adj101Count_lt_five_61 (by decide), adj101Count_lt_five_61 (by decide)]
        decide
      · have hge5 : 5 ≤ 1 + 2 ^ 1 * u := by omega
        rw [adj101Count_step_61 hge5]
        have hdiv1 : (1 + 2 ^ 1 * u) / 2 = u := by omega
        have hmod8 : (1 + 2 ^ 1 * u) % 8 ≠ 5 := by omega
        have hbeq : ((1 + 2 ^ 1 * u) % 8 == 5) = false := beq_false_of_ne hmod8
        simp [hbeq, hdiv1]
    · have h2g : 4 ≤ 2 ^ g := by
        have hp := one_le_pow_pos 2 (g - 2) (by decide)
        have hsp : g = 2 + (g - 2) := by omega
        rw [hsp, Nat.pow_add]; omega
      have hge5 : 5 ≤ 1 + 2 ^ g * u := by
        have hm := Nat.mul_le_mul_left (2 ^ g) (by omega : 1 ≤ u)
        omega
      rw [adj101Count_step_61 hge5, hdiv, adj101Count_two_pow_mul_61]
      by_cases hg2 : g = 2
      · subst hg2
        have hmod : (1 + 2 ^ 2 * u) % 8 = 5 := by omega
        have hbeq : ((1 + 2 ^ 2 * u) % 8 == 5) = true := beq_iff_eq.mpr hmod
        simp [hbeq]
      · have h8dvd : 8 ∣ 2 ^ g := by
          have hsp : g = 3 + (g - 3) := by omega
          rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 3), rfl⟩
        rcases h8dvd with ⟨q, hq⟩
        have hmod : (1 + 2 ^ g * u) % 8 = 1 := by rw [hq, Nat.mul_assoc]; omega
        have hbeq : ((1 + 2 ^ g * u) % 8 == 5) = false := beq_false_of_ne (by omega)
        simp [hg2, hbeq]
  have h1001 : adj1001Count (1 + 2 ^ g * u) = (if g = 3 then 1 else 0) + adj1001Count u := by
    rcases Nat.lt_or_ge g 3 with hg3 | hg3
    · have hlt_cases : g = 1 ∨ g = 2 := by omega
      rcases hlt_cases with rfl | rfl
      · by_cases hlt9 : 1 + 2 ^ 1 * u < 9
        · have hu_cases : u = 1 ∨ u = 3 := by omega
          rcases hu_cases with rfl | rfl <;>
            simp [adj1001Count_lt_nine_61 (by decide : 1 < 9),
              adj1001Count_lt_nine_61 (by decide : 3 < 9),
              adj1001Count_lt_nine_61 (by decide : 7 < 9)]
        · rw [adj1001Count_step_61 (by omega)]
          have hdiv1 : (1 + 2 ^ 1 * u) / 2 = u := by omega
          have hmod16 : (1 + 2 ^ 1 * u) % 16 ≠ 9 := by omega
          have hbeq : ((1 + 2 ^ 1 * u) % 16 == 9) = false := beq_false_of_ne hmod16
          simp [hbeq, hdiv1]
      · by_cases hlt9 : 1 + 2 ^ 2 * u < 9
        · have hu1 : u = 1 := by omega
          subst hu1
          rw [adj1001Count_lt_nine_61 (by decide), adj1001Count_lt_nine_61 (by decide)]
          decide
        · rw [adj1001Count_step_61 (by omega)]
          have hdiv2 : (1 + 2 ^ 2 * u) / 2 = 2 * u := by omega
          have hmod16 : (1 + 2 ^ 2 * u) % 16 ≠ 9 := by omega
          have hbeq : ((1 + 2 ^ 2 * u) % 16 == 9) = false := beq_false_of_ne hmod16
          simp [hbeq, hdiv2, adj1001Count_two_mul_61]
    · have h2g : 8 ≤ 2 ^ g := by
        have hp := one_le_pow_pos 2 (g - 3) (by decide)
        have hsp : g = 3 + (g - 3) := by omega
        rw [hsp, Nat.pow_add]; omega
      have hge9 : 9 ≤ 1 + 2 ^ g * u := by
        have hm := Nat.mul_le_mul_left (2 ^ g) (by omega : 1 ≤ u)
        omega
      rw [adj1001Count_step_61 hge9, hdiv, adj1001Count_two_pow_mul_61]
      by_cases hg_ne3 : g = 3
      · subst hg_ne3
        have hmod : (1 + 2 ^ 3 * u) % 16 = 9 := by omega
        have hbeq : ((1 + 2 ^ 3 * u) % 16 == 9) = true := beq_iff_eq.mpr hmod
        simp [hbeq]
      · have h16dvd : 16 ∣ 2 ^ g := by
          have hsp : g = 4 + (g - 4) := by omega
          rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 4), rfl⟩
        rcases h16dvd with ⟨q, hq⟩
        have hmod : (1 + 2 ^ g * u) % 16 = 1 := by rw [hq, Nat.mul_assoc]; omega
        have hbeq : ((1 + 2 ^ g * u) % 16 == 9) = false := beq_false_of_ne (by omega)
        simp [hg_ne3, hbeq]
  exact ⟨h11, h101, h1001⟩

private theorem pow_le_pow_61 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, Nat.pow_add]
  exact Nat.le_mul_of_pos_right (2 ^ a) (one_le_pow_pos 2 _ (by decide))

private theorem bitLen_of_gap_bracket_61 (S_gap L m : Nat) (hL : 1 ≤ L)
    (hlo : 2 ^ S_gap * L ≤ m) (hhi : m < 2 ^ S_gap * (L + 1)) :
    bitLen m = S_gap + bitLen L := by
  have hL_lo : 2 ^ (bitLen L - 1) ≤ L := two_pow_bitLen_sub_one_le L hL
  have hL_hi : L < 2 ^ bitLen L := lt_two_pow_bitLen L
  have hbl1 : 1 ≤ bitLen L := by
    rcases Nat.eq_zero_or_pos (bitLen L) with hz | hp
    · rw [hz, Nat.pow_zero] at hL_hi; omega
    · exact hp
  have hm_lo : 2 ^ (S_gap + bitLen L - 1) ≤ m := by
    rw [show S_gap + bitLen L - 1 = S_gap + (bitLen L - 1) by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S_gap) hL_lo) hlo
  have hm_hi : m < 2 ^ (S_gap + bitLen L) := by
    rw [Nat.pow_add]
    have hm1 := Nat.mul_le_mul_left (2 ^ S_gap) hL_hi
    rw [Nat.mul_succ] at hm1
    rw [Nat.mul_add, Nat.mul_one] at hhi
    omega
  have hbl_m : bitLen m ≤ S_gap + bitLen L := by
    rcases Nat.lt_or_ge (S_gap + bitLen L) (bitLen m) with hgt | hle
    · exfalso
      have hm_pos : 1 ≤ m := by
        have hp := one_le_pow_pos 2 (S_gap + bitLen L - 1) (by decide)
        omega
      have hpow_le := pow_le_pow_61 (by omega : S_gap + bitLen L ≤ bitLen m - 1)
      have hlo_m := two_pow_bitLen_sub_one_le m hm_pos
      omega
    · exact hle
  have hbl_m_ge : S_gap + bitLen L ≤ bitLen m := by
    rcases Nat.lt_or_ge (bitLen m) (S_gap + bitLen L) with hlt | hge
    · exfalso
      have hm_lt := lt_two_pow_bitLen m
      have hpow_le := pow_le_pow_61 (by omega : bitLen m ≤ S_gap + bitLen L - 1)
      omega
    · exact hge
  omega

private theorem popcount_and_bitLen_step_add {g u : Nat} (hg : 1 ≤ g) (_hu : u % 2 = 1) :
    popcount (1 + 2 ^ g * u) = 1 + popcount u ∧
    bitLen (1 + 2 ^ g * u) = g + bitLen u := by
  have h2g : 2 ≤ 2 ^ g := by
    have hp := one_le_pow_pos 2 (g - 1) (by decide)
    have hsp : g = (g - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]; omega
  have hpop : popcount (1 + 2 ^ g * u) = 1 + popcount u := by
    rw [Nat.add_comm 1 (2 ^ g * u), popcount_add_mul_two_pow g u 1 (by omega)]
    have h1 : popcount 1 = 1 := by rw [← popFast64_eq_popcount]; decide
    omega
  have hlo : 2 ^ g * u ≤ 1 + 2 ^ g * u := by omega
  have hhi : 1 + 2 ^ g * u < 2 ^ g * (u + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hbl := bitLen_of_gap_bracket_61 g u (1 + 2 ^ g * u) (by omega) hlo hhi
  exact ⟨hpop, hbl⟩

private theorem odd_decomp_gap_head {n : Nat} (hn : 3 ≤ n) (_hodd : n % 2 = 1) :
    let g := val2 (n / 2) + 1
    let u := oddPart (n / 2)
    1 ≤ g ∧ u % 2 = 1 ∧ 1 ≤ u ∧ u < n ∧ n = 1 + 2 ^ g * u := by
  have hdiv_pos : 1 ≤ n / 2 := by omega
  let g := val2 (n / 2) + 1
  let u := oddPart (n / 2)
  have hfac := two_pow_val2_mul_oddPart (n / 2) hdiv_pos
  have hu_odd : u % 2 = 1 := oddPart_odd (n / 2) hdiv_pos
  have hu_pos : 1 ≤ u := oddPart_pos (n / 2) hdiv_pos
  have hn_eq : n = 1 + 2 ^ g * u := by
    have h1 : 2 ^ g * u = 2 * (2 ^ val2 (n / 2) * u) := by
      dsimp [g]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ val2 (n / 2)) 2, Nat.mul_assoc]
    rw [h1, hfac]
    omega
  have hu_lt : u < n := by
    have h2g : 2 ≤ 2 ^ g := by
      have hp := one_le_pow_pos 2 (val2 (n / 2)) (by decide)
      dsimp [g]; rw [Nat.pow_succ]; omega
    have hm : 2 * u ≤ 2 ^ g * u := Nat.mul_le_mul_right u h2g
    omega
  exact ⟨by omega, hu_odd, hu_pos, hu_lt, hn_eq⟩

private theorem gap_count_step_ind (g u : Nat) (hg : 1 ≤ g) (hu : u % 2 = 1)
    (ih : adj11Count u + adj101Count u + adj1001Count u + wideGapCount u + 1 = popcount u) :
    adj11Count (1 + 2 ^ g * u) + adj101Count (1 + 2 ^ g * u) + adj1001Count (1 + 2 ^ g * u) +
      wideGapCount (1 + 2 ^ g * u) + 1 = popcount (1 + 2 ^ g * u) := by
  have hwg := (wideGap_step_add hg hu).1
  obtain ⟨h11, h101, h1001⟩ := adj_tight_step_add hg hu
  have hpop := (popcount_and_bitLen_step_add hg hu).1
  rw [h11, h101, h1001, hwg, hpop]
  rcases Nat.lt_or_ge g 4 with hlt4 | h4
  · rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl <;> · simp; omega
  · have h1 : g ≠ 1 := by omega
    have h2 : g ≠ 2 := by omega
    have h3 : g ≠ 3 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; omega

private theorem bitLen_span_step_ind (g u : Nat) (hg : 1 ≤ g) (hu : u % 2 = 1)
    (ih : adj11Count u + 2 * adj101Count u + 3 * adj1001Count u + wideGapSpan u + 1 = bitLen u) :
    adj11Count (1 + 2 ^ g * u) + 2 * adj101Count (1 + 2 ^ g * u) +
      3 * adj1001Count (1 + 2 ^ g * u) + wideGapSpan (1 + 2 ^ g * u) + 1 =
      bitLen (1 + 2 ^ g * u) := by
  have hws := (wideGap_step_add hg hu).2
  obtain ⟨h11, h101, h1001⟩ := adj_tight_step_add hg hu
  have hbl := (popcount_and_bitLen_step_add hg hu).2
  rw [h11, h101, h1001, hws, hbl]
  rcases Nat.lt_or_ge g 4 with hlt4 | h4
  · rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl <;> · simp; omega
  · have h1 : g ≠ 1 := by omega
    have h2 : g ≠ 2 := by omega
    have h3 : g ≠ 3 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; omega

/-- **All-Popcount Gap-Count Partition (`∀ odd n ≥ 1`):**
    `adj11Count n + adj101Count n + adj1001Count n + wideGapCount n + 1 = popcount n`. -/
theorem all_popcount_gap_count_partition (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    adj11Count n + adj101Count n + adj1001Count n + wideGapCount n + 1 = popcount n := by
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m % 2 = 1 →
      adj11Count m + adj101Count m + adj1001Count m + wideGapCount m + 1 = popcount m)
    n ?_ hn hodd
  intro m ih hm hm_odd
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have hm1 : m = 1 := by omega
    subst hm1
    have hp1 : popcount 1 = 1 := by rw [← popFast64_eq_popcount]; decide
    have ha11 : adj11Count 1 = 0 := adj11Count_lt_three_61 (by decide)
    have ha101 : adj101Count 1 = 0 := adj101Count_lt_five_61 (by decide)
    have ha1001 : adj1001Count 1 = 0 := adj1001Count_lt_nine_61 (by decide)
    have hwg : wideGapCount 1 = 0 := by
      unfold wideGapCount
      rw [oddPart_of_odd_61 (by decide)]
      simp [wideGapPair_zero]
    omega
  · obtain ⟨hg, hu_odd, hu_pos, hu_lt, hm_eq⟩ := odd_decomp_gap_head hm3 hm_odd
    have ih' := ih (oddPart (m / 2)) hu_lt hu_pos hu_odd
    rw [hm_eq]
    exact gap_count_step_ind (val2 (m / 2) + 1) (oddPart (m / 2)) hg hu_odd ih'

/-- **All-Popcount Bit-Length Span Partition (`∀ odd n ≥ 1`):**
    `adj11Count n + 2 * adj101Count n + 3 * adj1001Count n + wideGapSpan n + 1 = bitLen n`. -/
theorem all_popcount_bitLen_span_partition (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    adj11Count n + 2 * adj101Count n + 3 * adj1001Count n + wideGapSpan n + 1 = bitLen n := by
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m % 2 = 1 →
      adj11Count m + 2 * adj101Count m + 3 * adj1001Count m + wideGapSpan m + 1 = bitLen m)
    n ?_ hn hodd
  intro m ih hm hm_odd
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have hm1 : m = 1 := by omega
    subst hm1
    have hbl1 : bitLen 1 = 1 := by rw [← bitLenFast64_eq_bitLen]; decide
    have ha11 : adj11Count 1 = 0 := adj11Count_lt_three_61 (by decide)
    have ha101 : adj101Count 1 = 0 := adj101Count_lt_five_61 (by decide)
    have ha1001 : adj1001Count 1 = 0 := adj1001Count_lt_nine_61 (by decide)
    have hws : wideGapSpan 1 = 0 := by
      unfold wideGapSpan
      rw [oddPart_of_odd_61 (by decide)]
      simp [wideGapPair_zero]
    omega
  · obtain ⟨hg, hu_odd, hu_pos, hu_lt, hm_eq⟩ := odd_decomp_gap_head hm3 hm_odd
    have ih' := ih (oddPart (m / 2)) hu_lt hu_pos hu_odd
    rw [hm_eq]
    exact bitLen_span_step_ind (val2 (m / 2) + 1) (oddPart (m / 2)) hg hu_odd ih'

/-- **Unbounded-Popcount Zero-Tight-Motif Modulo-16 Characterization:**
    every odd `n ≥ 9` (of arbitrary Hamming weight) having zero tight motifs (`11_2, 101_2, 1001_2`)
    satisfies `n % 16 = 1`. -/
theorem zero_tight_motifs_mod_sixteen_eq_one (n : Nat) (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (hz : adj11Count n + adj101Count n + adj1001Count n = 0) : n % 16 = 1 := by
  obtain ⟨hg, hu_odd, _, _, hn_eq⟩ := odd_decomp_gap_head (by omega) hodd
  generalize hg_eq : val2 (n / 2) + 1 = g at hg hn_eq ⊢
  let u := oddPart (n / 2)
  obtain ⟨h11, h101, h1001⟩ := adj_tight_step_add hg hu_odd
  rw [hn_eq] at hz
  rw [h11, h101, h1001] at hz
  have hge4 : 4 ≤ g := by
    rcases Nat.lt_or_ge g 4 with hlt4 | hok
    · rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl <;> simp at hz
    · exact hok
  have h16 : 16 ∣ 2 ^ g := by
    have hsp : g = 4 + (g - 4) := by omega
    rw [hsp, Nat.pow_add]
    exact ⟨2 ^ (g - 4), rfl⟩
  rcases h16 with ⟨q, hq⟩
  rw [hn_eq, hq, Nat.mul_assoc]
  omega

private theorem oddPart_two_pow_mul_odd_61 (k m : Nat) (hm : m % 2 = 1) :
    oddPart (2 ^ k * m) = m := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul, oddPart]; split <;> omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ k * m) := by
      have hp := one_le_pow_pos 2 k (by decide)
      have hm_pos : 1 ≤ m := by omega
      have hkm : 1 ≤ 2 ^ k * m := Nat.mul_pos hp hm_pos
      omega
    have hev : (2 * (2 ^ k * m)) % 2 = 0 := by omega
    have hstep : oddPart (2 * (2 ^ k * m)) = oddPart (2 ^ k * m) := by
      rw [oddPart]; simp [hpos, hev]
    rw [hstep, ih]

private theorem syracuse_step_eval_61 {n v q : Nat} (hq : q % 2 = 1)
    (heq : 3 * n + 1 = 2 ^ v * q) : syracuseStep n = q := by
  unfold syracuseStep
  rw [heq]
  exact oddPart_two_pow_mul_odd_61 v q hq

/-- **Unbounded-Popcount Zero-Tight-Motif Escape Theorem:**
    for **every** odd `n ≥ 9` (of arbitrary, arbitrarily large `popcount`), if
    `adj11Count n + adj101Count n + adj1001Count n = 0`, then `syracuseVal n = 2`,
    `4 * syracuseStep n = 3 * n + 1`, and **`syracuseStep n < n`** in 1 Syracuse step! -/
theorem zero_tight_motifs_implies_syracuse_strict_drop (n : Nat) (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (hz : adj11Count n + adj101Count n + adj1001Count n = 0) :
    syracuseVal n = 2 ∧ 4 * syracuseStep n = 3 * n + 1 ∧ syracuseStep n < n := by
  have h16 := zero_tight_motifs_mod_sixteen_eq_one n hn hodd hz
  let q := n / 8
  have hq : n = 8 * q + 1 := by omega
  have h3n : 3 * n + 1 = 4 * (6 * q + 1) := by omega
  have hodd_q : (6 * q + 1) % 2 = 1 := by omega
  have hv0 : val2 (6 * q + 1) = 0 := by rw [val2]; split <;> omega
  have hv1 : val2 (2 * (6 * q + 1)) = 1 := by
    rw [val2]
    split
    · have hd : (2 * (6 * q + 1)) / 2 = 6 * q + 1 := by omega
      rw [hd, hv0]
    · omega
  have hv2 : val2 (4 * (6 * q + 1)) = 2 := by
    rw [val2]
    split
    · have hd : (4 * (6 * q + 1)) / 2 = 2 * (6 * q + 1) := by omega
      rw [hd, hv1]
    · omega
  have hsval : syracuseVal n = 2 := by unfold syracuseVal; rw [h3n, hv2]
  have hsstep : syracuseStep n = 6 * q + 1 :=
    syracuse_step_eval_61 (v := 2) hodd_q (by simpa using h3n)
  exact ⟨hsval, by omega, by omega⟩

/-- **3-Branch Tropical v3 Bonus (`T3_13_12_11`):**
    couples `popcount` and total tight motif count `adj101 + adj11 + adj1001`. -/
def tropicalV3BonusFrom (p a101 a11 a1001 : Nat) : Nat :=
  Nat.max
    (Nat.max (13 * Nat.min p 28)
      (12 * Nat.min p 28 + 2 * (Nat.min a101 28 + Nat.min a11 28 + Nat.min a1001 28)))
    (11 * Nat.min p 28 + 3 * (Nat.min a101 28 + Nat.min a11 28 + Nat.min a1001 28))

theorem tropicalV3BonusFrom_mono {p1 p2 a1 a2 b1 b2 c1 c2 : Nat}
    (hp : p1 ≤ p2) (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    tropicalV3BonusFrom p1 a1 b1 c1 ≤ tropicalV3BonusFrom p2 a2 b2 c2 := by
  have min_mono : ∀ x y : Nat, x ≤ y → Nat.min x 28 ≤ Nat.min y 28 := by
    intro x y hxy; simp only [Nat.min_def]; split <;> split <;> omega
  have hp' := min_mono p1 p2 hp
  have ha' := min_mono a1 a2 ha
  have hb' := min_mono b1 b2 hb
  have hc' := min_mono c1 c2 hc
  unfold tropicalV3BonusFrom
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  · exact Nat.le_trans (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem tropicalV3Bonus_le_of_popcount {n k : Nat} (hn : 1 ≤ n)
    (hpop : popcount n = k + 1) (hk1 : 1 ≤ k) (hk : k ≤ 27) :
    tropicalV3BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n) ≤
      14 * k + 12 := by
  have hpack := three_motif_packing_le_popcount n hn
  have ha_le : adj101Count n ≤ 28 := by omega
  have hb_le : adj11Count n ≤ 28 := by omega
  have hc_le : adj1001Count n ≤ 28 := by omega
  have mp : Nat.min (popcount n) 28 = k + 1 := by
    rw [hpop]; exact Nat.min_eq_left (by omega)
  have ma : Nat.min (adj101Count n) 28 = adj101Count n := Nat.min_eq_left ha_le
  have mb : Nat.min (adj11Count n) 28 = adj11Count n := Nat.min_eq_left hb_le
  have mc : Nat.min (adj1001Count n) 28 = adj1001Count n := Nat.min_eq_left hc_le
  unfold tropicalV3BonusFrom
  rw [mp, ma, mb, mc]
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- **Piecewise-Maximum Tropical v3 Control-Lyapunov Potential on `Nat`:**
    certifies `popcount ≤ 10` within `1 ≤ k ≤ 8` and defeats `247,464,027` (`tropicalV2Pot` wall). -/
def tropicalV3Pot (n : Nat) : Nat :=
  16 * bitLen n + 768 -
    tropicalV3BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n)

def tropicalV3PotFast64 (n : Nat) : Nat :=
  16 * bitLenFast64 n + 768 -
    tropicalV3BonusFrom (popFast64 n) (adj101Fast64 n) (adj11Fast64 n) (adj1001Fast64 n)

theorem tropicalV3PotFast64_eq (n : Nat) :
    tropicalV3PotFast64 n = tropicalV3Pot n := by
  unfold tropicalV3PotFast64 tropicalV3Pot
  rw [bitLenFast64_eq_bitLen, popFast64_eq_popcount, adj101Fast64_eq_adj101Count,
    adj11Fast64_eq_adj11Count, adj1001Fast64_eq_adj1001Count]

/-- **Hard-Wall Separation (`247,464,027 > 2^27`, `popcount = 10`):**
    kernel-verifies that Phase 60's `tropicalV2Pot` strictly INCREASES across ALL `1 ≤ k ≤ 8`
    Syracuse steps (`tropicalV2Pot 247464027 < tropicalV2Pot (iterSyracuse k 247464027)`),
    while `tropicalV3Pot` strictly drops at step `k = 7`! -/
theorem tropicalV2Pot_fails_on_247464027_and_v3_drops :
    134217728 < 247464027 ∧ 247464027 % 2 = 1 ∧ popcount 247464027 = 10 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 8 →
      tropicalV2Pot 247464027 < tropicalV2Pot (iterSyracuse k 247464027)) ∧
    tropicalV3Pot (iterSyracuse 7 247464027) < tropicalV3Pot 247464027 := by
  have hs1 : syracuseStep 247464027 = 371196041 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hs2 : syracuseStep 371196041 = 278397031 :=
    syracuse_step_eval_61 (v := 2) (by decide) (by decide)
  have hs3 : syracuseStep 278397031 = 417595547 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hs4 : syracuseStep 417595547 = 626393321 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hs5 : syracuseStep 626393321 = 469794991 :=
    syracuse_step_eval_61 (v := 2) (by decide) (by decide)
  have hs6 : syracuseStep 469794991 = 704692487 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hs7 : syracuseStep 704692487 = 1057038731 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hs8 : syracuseStep 1057038731 = 1585558097 :=
    syracuse_step_eval_61 (v := 1) (by decide) (by decide)
  have hit1 : iterSyracuse 1 247464027 = 371196041 := by simp [iterSyracuse, hs1]
  have hit2 : iterSyracuse 2 247464027 = 278397031 := by simp [iterSyracuse, hs1, hs2]
  have hit3 : iterSyracuse 3 247464027 = 417595547 := by simp [iterSyracuse, hs1, hs2, hs3]
  have hit4 : iterSyracuse 4 247464027 = 626393321 := by simp [iterSyracuse, hs1, hs2, hs3, hs4]
  have hit5 : iterSyracuse 5 247464027 = 469794991 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5]
  have hit6 : iterSyracuse 6 247464027 = 704692487 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  have hit7 : iterSyracuse 7 247464027 = 1057038731 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hit8 : iterSyracuse 8 247464027 = 1585558097 := by
    simp [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  have hpop10 : popcount 247464027 = 10 := by
    rw [← popFast64_eq_popcount]; decide
  refine ⟨by decide, by decide, hpop10, ?_, ?_⟩
  · intro k hk1 hk8
    rw [← tropicalV2PotFast64_eq 247464027]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hit1, ← tropicalV2PotFast64_eq]; decide
    · rw [hit2, ← tropicalV2PotFast64_eq]; decide
    · rw [hit3, ← tropicalV2PotFast64_eq]; decide
    · rw [hit4, ← tropicalV2PotFast64_eq]; decide
    · rw [hit5, ← tropicalV2PotFast64_eq]; decide
    · rw [hit6, ← tropicalV2PotFast64_eq]; decide
    · rw [hit7, ← tropicalV2PotFast64_eq]; decide
    · rw [hit8, ← tropicalV2PotFast64_eq]; decide
  · rw [hit7, ← tropicalV3PotFast64_eq 1057038731, ← tropicalV3PotFast64_eq 247464027]
    decide

/-! ### 4. Reflected Symbolic `tropicalV3Pot` Drop Verifier (`certifyV3Drop`) -/

private theorem lastCluster_mul3_61 (rest : List (Nat × Nat)) (c0 : Nat) :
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

private theorem lastCluster_pos_mul3_61 (rest : List (Nat × Nat)) (c0 : Nat)
    (hl : 1 ≤ lastCluster c0 rest) :
    1 ≤ lastCluster (3 * c0 + 1) (mul3Clusters rest) := by
  rw [lastCluster_mul3_61]
  split <;> omega

private theorem evalClusters_mul3_61 :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs
  | [], _, [], _ => ⟨trivial, rfl⟩
  | [], _, _ :: _, hv => by cases hv
  | _ :: _, _, [], hv => by cases hv
  | (gmin, c1) :: rs, c, g :: gs', hv => by
    obtain ⟨hpos, hle, hv_rs⟩ := hv
    obtain ⟨ih_v, ih_eq⟩ := evalClusters_mul3_61 rs c1 gs' hv_rs
    refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
    simp only [mul3Clusters, evalClusters]
    rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_odd_step_61 (c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat)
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
      obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_61 rs c1 gs' hv_rs
      refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
      simp only [evalClusters, mul3Clusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
      omega

private theorem evalClusters_even_halve_61 (c0 gmin1 c1 : Nat) (rs : List (Nat × Nat))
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

private theorem evalClusters_odd_of_c0_odd_61 (c0 : Nat) (rest : List (Nat × Nat))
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

private theorem isDisjointStrict_of_splitOverlapStrict_none_61 :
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
        have ih := isDisjointStrict_of_splitOverlapStrict_none_61 rs c1 hsub
        simp [isDisjointStrict, hlt, ih]
    · cases hsp

private theorem evalClusters_merge_head_61 (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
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

private theorem splitOverlapStrict_sound_61 :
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
        1 ≤ lastCluster cB rsB)
  | [], _, _, _, _, _, _, _, hsp, _, _ => by cases hsp
  | (gmin, c1) :: rs, c0, [], _, _, _, _, _, _, hv, _ => by cases hv
  | (gmin, c1) :: rs, c0, g :: gs', cA, rsA, dropA, cB, rsB, hsp, hv, hlast => by
    obtain ⟨hg_pos, hg_le, hv'⟩ := hv
    dsimp [splitOverlapStrict] at hsp
    split at hsp
    · cases hsub : splitOverlapStrict c1 rs with
      | none => rw [hsub] at hsp; cases hsp
      | some subPair =>
        rw [hsub] at hsp
        rcases subPair with ⟨⟨c1A, rs1A, drop1A⟩, ⟨c1B, rs1B⟩⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hsp
        have hlast1 : 1 ≤ lastCluster c1 rs := hlast
        rcases splitOverlapStrict_sound_61 rs c1 gs' c1A rs1A drop1A c1B rs1B hsub hv' hlast1 with
          ⟨gs1A, hv1A, hgap1A, heq1A, hlast1A⟩ | ⟨gs1B, hv1B, hgap1B, heq1B, hlast1B⟩
        · left
          refine ⟨g :: gs1A, ⟨hg_pos, hg_le, hv1A⟩, ?_, ?_, hlast1A⟩
          · simp only [sumGaps]; omega
          · simp only [evalClusters, heq1A]
        · right
          refine ⟨g :: gs1B, ⟨hg_pos, hg_le, hv1B⟩, ?_, ?_, hlast1B⟩
          · simp only [sumGaps]; rw [hgap1B]
          · simp only [evalClusters, heq1B]
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hsp
      rcases Nat.eq_or_lt_of_le hg_le with h_eq | h_gt
      · left
        rw [← h_eq]
        exact evalClusters_merge_head_61 c0 gmin c1 rs gs' hv' hlast
      · right
        refine ⟨g :: gs', ⟨by omega, by omega, hv'⟩, rfl, rfl, hlast⟩

private theorem adj11Count_shift_superadd_61 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj11Count c0 + adj11Count m ≤ adj11Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0
    have hz : c0 = 0 := by omega
    subst hz; rw [adj11Count_zero_61, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj11Count_zero_61, Nat.zero_add, Nat.zero_add, adj11Count_two_pow_mul_61]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj11Count_zero_61, Nat.add_zero]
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
          rw [adj11Count_lt_three_61 (by decide), Nat.zero_add]
          have h3 : 3 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj11Count_step_61 h3, hhalf, adj11Count_two_mul_61]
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
            rw [hpow]; omega
          rw [adj11Count_step_61 hsum_ge3, hhalf_eq]
          rcases Nat.lt_or_ge c0 3 with hc0_lt3 | hc0_ge3
          · rw [adj11Count_lt_three_61 hc0_lt3, Nat.zero_add]
            omega
          · have hmod4 : (c0 + 2 ^ (g + 1) * m) % 4 = c0 % 4 := by
              have h4dvd : 4 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 2 + (g - 1) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 1), rfl⟩
              rcases h4dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj11Count_step_61 hc0_ge3, hmod4]
            omega

private theorem adj101Count_shift_superadd_61 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj101Count c0 + adj101Count m ≤ adj101Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0; have hz : c0 = 0 := by omega
    subst hz; rw [adj101Count_zero_61, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj101Count_zero_61, Nat.zero_add, Nat.zero_add, adj101Count_two_pow_mul_61]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj101Count_zero_61, Nat.add_zero]
        exact Nat.le_refl _
      · have hg1 : 1 ≤ g := by
          cases g with
          | zero => simp at hc0; omega
          | succ _ => omega
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have hg_eq : g = 1 := by omega
          subst hg_eq; have hc0_eq : c0 = 1 := by omega
          subst hc0_eq
          rw [adj101Count_lt_five_61 (by decide), Nat.zero_add]
          have h5 : 5 ≤ 1 + 2 ^ 2 * m := by omega
          have hhalf : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
          rw [adj101Count_step_61 h5, hhalf, adj101Count_two_mul_61]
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
            rw [hpow]; omega
          rw [adj101Count_step_61 hsum_ge5, hhalf_eq]
          rcases Nat.lt_or_ge c0 5 with hc0_lt5 | hc0_ge5
          · rw [adj101Count_lt_five_61 hc0_lt5, Nat.zero_add]
            omega
          · have hmod8 : (c0 + 2 ^ (g + 1) * m) % 8 = c0 % 8 := by
              have h8dvd : 8 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 3 + (g - 2) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 2), rfl⟩
              rcases h8dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj101Count_step_61 hc0_ge5, hmod8]
            omega

private theorem adj1001Count_div_two_le_61 (n : Nat) : adj1001Count (n / 2) ≤ adj1001Count n := by
  rcases Nat.lt_or_ge n 9 with hn9 | hn9
  · have hd : n / 2 < 9 := by omega
    rw [adj1001Count_lt_nine_61 hd, adj1001Count_lt_nine_61 hn9]
    exact Nat.le_refl 0
  · rw [adj1001Count_step_61 hn9]
    omega

private theorem adj1001Count_shift_superadd_61 :
    ∀ (g c0 m : Nat), 2 * c0 < 2 ^ g →
      adj1001Count c0 + adj1001Count m ≤ adj1001Count (c0 + 2 ^ g * m) := by
  intro g
  induction g with
  | zero =>
    intro c0 m hc0; have hz : c0 = 0 := by omega
    subst hz; rw [adj1001Count_zero_61, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | succ g ih =>
    intro c0 m hc0
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [adj1001Count_zero_61, Nat.zero_add, Nat.zero_add, adj1001Count_two_pow_mul_61]
      exact Nat.le_refl _
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.mul_zero, Nat.add_zero, adj1001Count_zero_61, Nat.add_zero]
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
          rw [adj1001Count_lt_nine_61 (by omega), Nat.zero_add]
          rcases (show g = 1 ∨ g = 2 by omega) with rfl | rfl
          · have hc0_eq : c0 = 1 := by omega
            subst hc0_eq
            have hle := adj1001Count_div_two_le_61 (1 + 2 ^ 2 * m)
            have h4m : (1 + 2 ^ 2 * m) / 2 = 2 * m := by omega
            rw [h4m, adj1001Count_two_mul_61] at hle
            exact hle
          · rw [show (2 : Nat) + 1 = 3 by rfl]
            have hle1 := adj1001Count_div_two_le_61 (c0 + 2 ^ 3 * m)
            have hle2 := adj1001Count_div_two_le_61 ((c0 + 2 ^ 3 * m) / 2)
            have hdiv4 : ((c0 + 2 ^ 3 * m) / 2) / 2 = 2 * m := by omega
            rw [hdiv4, adj1001Count_two_mul_61] at hle2
            omega
        · have hc0_lt_pow : c0 < 2 ^ g := by rw [Nat.pow_succ] at hc0; omega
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
            rw [hpow]; omega
          rw [adj1001Count_step_61 hsum_ge9, hhalf_eq]
          rcases Nat.lt_or_ge c0 9 with hc0_lt9 | hc0_ge9
          · rw [adj1001Count_lt_nine_61 hc0_lt9, Nat.zero_add]
            omega
          · have hmod16 : (c0 + 2 ^ (g + 1) * m) % 16 = c0 % 16 := by
              have h16dvd : 16 ∣ 2 ^ (g + 1) := by
                have hsp : g + 1 = 4 + (g - 3) := by omega
                rw [hsp, Nat.pow_add]; exact ⟨2 ^ (g - 3), rfl⟩
              rcases h16dvd with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
            rw [adj1001Count_step_61 hc0_ge9, hmod16]
            omega

private theorem strict_disjoint_invariants_61 :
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
    intro c0 gs _ hv _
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
      have h2g : 2 ^ gmin ≤ 2 ^ g := pow_le_pow_61 hgmin
      have hc0_2g : 2 * c0 < 2 ^ g := Nat.lt_of_lt_of_le hdisj.1 h2g
      have hc0_g : c0 < 2 ^ g := by omega
      obtain ⟨ih_pop, ih_101, ih_11, ih_1001, ih_lo, ih_hi⟩ := ih c1 gs' hdisj.2 hv_rs hlast
      simp only [evalClusters, sumClusterPop64, sumCluster101, sumCluster11, sumCluster1001,
        sumGaps, lastCluster]
      have hpop : popcount (c0 + 2 ^ g * evalClusters c1 rs gs') =
          popFast64 c0 + sumClusterPop64 c1 rs := by
        rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_g,
          ih_pop, popFast64_eq_popcount, Nat.add_comm]
      have h101 : adj101Fast64 c0 + sumCluster101 c1 rs ≤
          adj101Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj101Fast64_eq_adj101Count]
        have hs := adj101Count_shift_superadd_61 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h11 : adj11Fast64 c0 + sumCluster11 c1 rs ≤
          adj11Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj11Fast64_eq_adj11Count]
        have hs := adj11Count_shift_superadd_61 g c0 (evalClusters c1 rs gs') hc0_2g
        omega
      have h1001 : adj1001Fast64 c0 + sumCluster1001 c1 rs ≤
          adj1001Count (c0 + 2 ^ g * evalClusters c1 rs gs') := by
        rw [adj1001Fast64_eq_adj1001Count]
        have hs := adj1001Count_shift_superadd_61 g c0 (evalClusters c1 rs gs') hc0_2g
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

private theorem oddPart_half_of_even_61 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    oddPart (m / 2) = oddPart m := by
  have h : oddPart m = oddPart (m / 2) := by
    rw [oddPart]
    split
    · rfl
    · omega
  exact h.symm

private theorem oddPart_zero_eq_zero_61 : oddPart 0 = 0 := by
  rw [oddPart]; split <;> omega

/-- Reflected Variable-Horizon (`1 ≤ step ≤ 8`) Symbolic `tropicalV3Pot` Drop Automaton. -/
def certifyV3Drop :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, step, remBits, gapLoss, rhsLB, c0, rest =>
    match splitOverlapStrict c0 rest with
    | some ((cA, rsA, dropA), (cB, rsB)) =>
      certifyV3Drop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
      certifyV3Drop fuel step remBits gapLoss rhsLB cB rsB
    | none =>
      match rest with
      | [] =>
        if 1 ≤ remBits then true
        else if c0 % 2 == 0 then
          if c0 == 0 then false
          else certifyV3Drop fuel step 0 gapLoss rhsLB (c0 / 2) []
        else
          let lhs := 16 * bitLenFast64 c0 + 768 -
            tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0) (adj11Fast64 c0) (adj1001Fast64 c0)
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyV3Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
          else if 8 ≤ step then false
          else certifyV3Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
      | (gmin1, c1) :: rs =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
              ((gmin1 - 1, c1) :: rs)
          else
            certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
            certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
        else
          let cLast := lastCluster c0 ((gmin1, c1) :: rs)
          let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
          let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
          let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
          let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
          let lhs := 16 * bitLenFast64 cLast + 768 -
            tropicalV3BonusFrom curPop cur101 cur11 cur1001
          if 1 ≤ step then
            if lhs < rhsLB + 16 * gapLoss then true
            else if 8 ≤ step then false
            else certifyV3Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs))
          else if 8 ≤ step then false
          else certifyV3Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
            (mul3Clusters ((gmin1, c1) :: rs))

/-- Soundness of `certifyV3Drop`: every certified tree forces `tropicalV3Pot` to drop strictly
    within `1 ≤ k ≤ 8` Syracuse steps. -/
theorem certifyV3Drop_sound :
    ∀ (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
      (gs : List Nat) (initGaps z0 : Nat),
      certifyV3Drop fuel step remBits gapLoss rhsLB c0 rest = true →
      step ≤ 8 →
      z0 % 2 = 1 →
      ValidGaps rest gs →
      remBits ≤ sumGaps gs →
      sumGaps gs + gapLoss = initGaps →
      1 ≤ lastCluster c0 rest →
      oddPart (evalClusters c0 rest gs) = iterSyracuse step z0 →
      16 * initGaps + rhsLB ≤ tropicalV3Pot z0 →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
        tropicalV3Pot (iterSyracuse k z0) < tropicalV3Pot z0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hcert; cases hcert
  | succ fuel ih =>
    intro step remBits gapLoss rhsLB c0 rest gs initGaps z0
      hcert hstep8 hz0_odd hv hrem hsum_eq hlast hoddPart hpot_z0
    have hiter_odd : (iterSyracuse step z0) % 2 = 1 := iterSyracuse_odd step z0 hz0_odd
    have hm_pos : 1 ≤ evalClusters c0 rest gs := by
      rcases Nat.eq_zero_or_pos (evalClusters c0 rest gs) with h0 | hpos
      · rw [h0, oddPart_zero_eq_zero_61] at hoddPart
        rw [← hoddPart] at hiter_odd; omega
      · exact hpos
    unfold certifyV3Drop at hcert
    cases hsp : splitOverlapStrict c0 rest with
    | some pair =>
      rcases pair with ⟨⟨cA, rsA, dropA⟩, ⟨cB, rsB⟩⟩
      simp only [hsp, Bool.and_eq_true] at hcert
      rcases splitOverlapStrict_sound_61 rest c0 gs cA rsA dropA cB rsB hsp hv hlast with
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
        isDisjointStrict_of_splitOverlapStrict_none_61 rest c0 hsp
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
                rw [oddPart_half_of_even_61 c0 hm_pos hc0_ev]
                exact hoddPart
              have hdiv_pos : 1 ≤ c0 / 2 := by
                have hm_eq : evalClusters c0 [] [] = c0 := rfl
                rw [hm_eq] at hm_pos; omega
              exact ih step 0 gapLoss rhsLB (c0 / 2) [] [] initGaps z0
                hcert hstep8 hz0_odd trivial (by omega) hsum_eq hdiv_pos hhalf hpot_z0
            · have hbeq : (c0 % 2 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              have hev_eq : evalClusters c0 [] [] = c0 := rfl
              rw [hev_eq, oddPart_of_odd_61 hc0_odd] at hoddPart
              have hpot_c0 : tropicalV3Pot c0 =
                  16 * bitLenFast64 c0 + 768 -
                    tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
                      (adj11Fast64 c0) (adj1001Fast64 c0) := by
                rw [← tropicalV3PotFast64_eq c0]; rfl
              have hsg0 : sumGaps [] = 0 := rfl
              rw [hsg0, Nat.zero_add] at hsum_eq
              by_cases h1s : 1 ≤ step
              · simp only [h1s, ↓reduceIte] at hcert
                by_cases hlt :
                    16 * bitLenFast64 c0 + 768 -
                      tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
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
                      rw [hoddPart, iterSyracuse_add step 1 z0]; rfl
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
                    rw [hoddPart, iterSyracuse_add step 1 z0]; rfl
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
              evalClusters_even_halve_61 c0 gmin1 c1 rs g1 gs' hc0_ev (by omega)
            have hhalf_odd :
                oddPart (c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs') =
                  iterSyracuse step z0 := by
              rw [← hhalf_tot, oddPart_half_of_even_61 _ hm_pos hev_tot]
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
                    simp only [lastCluster]; omega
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
              evalClusters_odd_of_c0_odd_61 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                ⟨hg1_pos, hg1_le, hv_rs⟩
            have hev_eq :
                evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs') = iterSyracuse step z0 := by
              rw [← oddPart_of_odd_61 hev_odd]
              exact hoddPart
            obtain ⟨hpop_eq, h101_le, h11_le, h1001_le, hlo_ev, hhi_ev⟩ :=
              strict_disjoint_invariants_61 ((gmin1, c1) :: rs) c0 (g1 :: gs') hdisj
                ⟨hg1_pos, hg1_le, hv_rs⟩ hlast
            have hbl_eq : bitLen (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                sumGaps (g1 :: gs') + bitLen (lastCluster c0 ((gmin1, c1) :: rs)) :=
              bitLen_of_gap_bracket_61 (sumGaps (g1 :: gs')) (lastCluster c0 ((gmin1, c1) :: rs))
                (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) hlast hlo_ev hhi_ev
            have hbonus_mono :
                tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                  (sumCluster101 c0 ((gmin1, c1) :: rs))
                  (sumCluster11 c0 ((gmin1, c1) :: rs))
                  (sumCluster1001 c0 ((gmin1, c1) :: rs)) ≤
                tropicalV3BonusFrom
                  (popcount (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj101Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj11Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')))
                  (adj1001Count (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs'))) := by
              rw [hpop_eq]
              exact tropicalV3BonusFrom_mono (Nat.le_refl _) h101_le h11_le h1001_le
            have hpot_ub :
                tropicalV3Pot (iterSyracuse step z0) ≤
                  16 * sumGaps (g1 :: gs') +
                    (16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 768 -
                      tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
                        (sumCluster101 c0 ((gmin1, c1) :: rs))
                        (sumCluster11 c0 ((gmin1, c1) :: rs))
                        (sumCluster1001 c0 ((gmin1, c1) :: rs))) := by
              rw [← hev_eq]
              unfold tropicalV3Pot
              rw [hbl_eq, bitLenFast64_eq_bitLen]
              omega
            have hdist : 16 * initGaps = 16 * sumGaps (g1 :: gs') + 16 * gapLoss := by
              rw [← hsum_eq, Nat.mul_add]
            by_cases h1s : 1 ≤ step
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases hlt :
                  16 * bitLenFast64 (lastCluster c0 ((gmin1, c1) :: rs)) + 768 -
                    tropicalV3BonusFrom (sumClusterPop64 c0 ((gmin1, c1) :: rs))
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
                    evalClusters_odd_step_61 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                      ⟨hg1_pos, hg1_le, hv_rs⟩
                  have hoddPart' :
                      oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                        (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                    rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                    rfl
                  have hlast' := lastCluster_pos_mul3_61 ((gmin1, c1) :: rs) c0 hlast
                  exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                    (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                    hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0
            · simp only [h1s, ↓reduceIte] at hcert
              by_cases h8 : 8 ≤ step
              · simp only [h8, ↓reduceIte] at hcert; cases hcert
              · simp only [h8, ↓reduceIte] at hcert
                obtain ⟨hv_next, hstep_eq⟩ :=
                  evalClusters_odd_step_61 c0 ((gmin1, c1) :: rs) (g1 :: gs') hc0_odd
                    ⟨hg1_pos, hg1_le, hv_rs⟩
                have hoddPart' :
                    oddPart (evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                      (g1 :: gs')) = iterSyracuse (step + 1) z0 := by
                  rw [← hstep_eq, hev_eq, iterSyracuse_add step 1 z0]
                  rfl
                have hlast' := lastCluster_pos_mul3_61 ((gmin1, c1) :: rs) c0 hlast
                exact ih (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                  (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') initGaps z0
                  hcert (by omega) hz0_odd hv_next hrem hsum_eq hlast' hoddPart' hpot_z0

private theorem certifyV3Drop_unfold
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat)) :
    certifyV3Drop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      match splitOverlapStrict c0 rest with
      | some ((cA', rsA', dropA'), (cB', rsB')) =>
        certifyV3Drop fuel step (remBits - dropA') (gapLoss + dropA') rhsLB cA' rsA' &&
        certifyV3Drop fuel step remBits gapLoss rhsLB cB' rsB'
      | none =>
        match rest with
        | [] =>
          if 1 ≤ remBits then true
          else if c0 % 2 == 0 then
            if c0 == 0 then false
            else certifyV3Drop fuel step 0 gapLoss rhsLB (c0 / 2) []
          else
            let lhs := 16 * bitLenFast64 c0 + 768 -
              tropicalV3BonusFrom (popFast64 c0) (adj101Fast64 c0)
                (adj11Fast64 c0) (adj1001Fast64 c0)
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyV3Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
            else if 8 ≤ step then false
            else certifyV3Drop fuel (step + 1) 0 gapLoss rhsLB (3 * c0 + 1) []
        | (gmin1, c1) :: rs =>
          if c0 % 2 == 0 then
            if 2 ≤ gmin1 then
              certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2)
                ((gmin1 - 1, c1) :: rs)
            else
              certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2 + c1) rs &&
              certifyV3Drop fuel step (remBits - 1) (gapLoss + 1) rhsLB (c0 / 2) ((1, c1) :: rs)
          else
            let cLast := lastCluster c0 ((gmin1, c1) :: rs)
            let curPop := sumClusterPop64 c0 ((gmin1, c1) :: rs)
            let cur101 := sumCluster101 c0 ((gmin1, c1) :: rs)
            let cur11 := sumCluster11 c0 ((gmin1, c1) :: rs)
            let cur1001 := sumCluster1001 c0 ((gmin1, c1) :: rs)
            let lhs := 16 * bitLenFast64 cLast + 768 -
              tropicalV3BonusFrom curPop cur101 cur11 cur1001
            if 1 ≤ step then
              if lhs < rhsLB + 16 * gapLoss then true
              else if 8 ≤ step then false
              else certifyV3Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
                (mul3Clusters ((gmin1, c1) :: rs))
            else if 8 ≤ step then false
            else certifyV3Drop fuel (step + 1) remBits gapLoss rhsLB (3 * c0 + 1)
              (mul3Clusters ((gmin1, c1) :: rs)) := rfl

theorem certifyV3Drop_split_eq
    (fuel step remBits gapLoss rhsLB c0 : Nat) (rest : List (Nat × Nat))
    (cA : Nat) (rsA : List (Nat × Nat)) (dropA cB : Nat) (rsB : List (Nat × Nat))
    (hsp : splitOverlapStrict c0 rest = some ((cA, rsA, dropA), (cB, rsB))) :
    certifyV3Drop (fuel + 1) step remBits gapLoss rhsLB c0 rest =
      (certifyV3Drop fuel step (remBits - dropA) (gapLoss + dropA) rhsLB cA rsA &&
       certifyV3Drop fuel step remBits gapLoss rhsLB cB rsB) := by
  rw [certifyV3Drop_unfold, hsp]

theorem two_pow_sumGaps_le_evalUnit_61 :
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
    obtain ⟨ih_lo, ih_hi, ih_last⟩ := two_pow_sumGaps_le_evalUnit_61 k gs' hv'
    simp only [List.replicate_succ, evalClusters, sumGaps, lastCluster]
    have h2g : 2 ≤ 2 ^ g := by
      have hsp : g = 1 + (g - 1) := by omega
      rw [hsp, Nat.pow_add, Nat.pow_one]
      exact Nat.le_mul_of_pos_right 2 (one_le_pow_pos 2 (g - 1) (by decide))
    have hmul_lo := Nat.mul_le_mul_left (2 ^ g) ih_lo
    have hmul_hi := Nat.mul_le_mul_left (2 ^ g) ih_hi
    rw [← Nat.pow_add] at hmul_lo
    have hexp : 2 ^ g * 2 ^ (sumGaps gs' + 1) = 2 ^ (g + sumGaps gs' + 1) := by
      rw [← Nat.pow_add, Nat.add_assoc]
    rw [Nat.mul_succ] at hmul_hi
    rw [hexp] at hmul_hi
    exact ⟨by omega, by omega, ih_last⟩

theorem bitLen_of_unit_bracket_61 (S_gap x : Nat)
    (hlo : 2 ^ S_gap ≤ x) (hhi : x < 2 ^ (S_gap + 1)) :
    bitLen x = S_gap + 1 := by
  have h1 : bitLen 1 = 1 := by rw [← bitLenFast64_eq_bitLen]; decide
  have hlo' : 2 ^ S_gap * 1 ≤ x := by simpa using hlo
  have hhi' : x < 2 ^ S_gap * (1 + 1) := by rw [Nat.pow_succ] at hhi; omega
  simpa [h1] using bitLen_of_gap_bracket_61 S_gap 1 x (by decide) hlo' hhi'

/-- Explicit Non-Vacuity Witness for unbounded-popcount zero-tight-motif drop (`268,435,473 = 2^28 + 17`). -/
example : 134217728 < 268435473 ∧ 268435473 % 2 = 1 ∧
    adj11Count 268435473 + adj101Count 268435473 + adj1001Count 268435473 = 0 ∧
    syracuseVal 268435473 = 2 ∧ syracuseStep 268435473 < 268435473 :=
  ⟨by decide, by decide, by rw [← adj11Fast64_eq_adj11Count, ← adj101Fast64_eq_adj101Count,
    ← adj1001Fast64_eq_adj1001Count]; decide,
    (zero_tight_motifs_implies_syracuse_strict_drop 268435473 (by decide) (by decide)
      (by rw [← adj11Fast64_eq_adj11Count, ← adj101Fast64_eq_adj101Count,
        ← adj1001Fast64_eq_adj1001Count]; decide)).1,
    (zero_tight_motifs_implies_syracuse_strict_drop 268435473 (by decide) (by decide)
      (by rw [← adj11Fast64_eq_adj11Count, ← adj101Fast64_eq_adj101Count,
        ← adj1001Fast64_eq_adj1001Count]; decide)).2.2⟩

end CollatzLean
