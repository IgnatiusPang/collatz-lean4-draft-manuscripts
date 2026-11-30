import CollatzLean.WideTightGapPartition

namespace CollatzLean

/-!
# Phase 62 Object #1 v4 (Mathlib-Free): LSB-Window Unbounded-`popcount` Localization

Proves structural arbitrary-`popcount` Syracuse contraction by isolating the low `W`-bit residue `r`:
if `r ≥ 1` is odd, `3^k * (r + 1) ≤ 2^W`, and the low-bit core drops (`iterSyracuse k r < r`),
then **for every upper quotient `u : Nat` (arbitrary `popcount`, including maximally dense
upper blocks)**, the coupled integer `2^W * u + r` strictly drops within the exact same `k` steps:
`iterSyracuse k (2^W * u + r) < 2^W * u + r` (`lsb_window_isolated_syracuse_drop`).

Also proves explicit 4-foil break witnesses separating `3n + 1` from `3n - 1` (`r = 5` goes to `7`
under `3n - 1` vs `1` under `3n + 1`), `5n + 1` (`r = 13` goes to `33` vs `5`), and dense upper blocks
above `2^27`.
-/

private theorem syracuseStep_odd_bound {x : Nat} (hx : x % 2 = 1) :
    2 * syracuseStep x ≤ 3 * x + 1 := by
  have hfact := two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  have hvpos : 1 ≤ val2 (3 * x + 1) := by
    rw [val2]
    have hpos : 0 < 3 * x + 1 := by omega
    have hev : (3 * x + 1) % 2 = 0 := by omega
    simp only [hpos, hev, and_self, ↓reduceDIte]
    omega
  have h2pow : 2 ≤ 2 ^ val2 (3 * x + 1) := by
    have hsp : val2 (3 * x + 1) = 1 + (val2 (3 * x + 1) - 1) := by omega
    rw [hsp, Nat.pow_add, Nat.pow_one]
    exact Nat.le_mul_of_pos_right 2 (one_le_pow_pos 2 _ (by decide))
  have hmul : 2 * syracuseStep x ≤ 2 ^ val2 (3 * x + 1) * syracuseStep x :=
    Nat.mul_le_mul_right (syracuseStep x) h2pow
  change 2 ^ val2 (3 * x + 1) * syracuseStep x = 3 * x + 1 at hfact
  omega

theorem two_pow_mul_iterSyracuse_succ_le (j m : Nat) (hm : m % 2 = 1) :
    2 ^ j * (iterSyracuse j m + 1) ≤ 3 ^ j * (m + 1) := by
  induction j generalizing m with
  | zero => simp [iterSyracuse]
  | succ j ih =>
    have hs_odd : syracuseStep m % 2 = 1 := oddPart_odd (3 * m + 1) (by omega)
    have ih' := ih (syracuseStep m) hs_odd
    have h1 := syracuseStep_odd_bound hm
    have h1_succ : 2 * (syracuseStep m + 1) ≤ 3 * (m + 1) := by omega
    calc
      2 ^ (j + 1) * (iterSyracuse (j + 1) m + 1)
          = 2 * (2 ^ j * (iterSyracuse j (syracuseStep m) + 1)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]; rfl
      _ ≤ 2 * (3 ^ j * (syracuseStep m + 1)) := Nat.mul_le_mul_left 2 ih'
      _ = 3 ^ j * (2 * (syracuseStep m + 1)) := by rw [Nat.mul_left_comm]
      _ ≤ 3 ^ j * (3 * (m + 1)) := Nat.mul_le_mul_left (3 ^ j) h1_succ
      _ = 3 ^ (j + 1) * (m + 1) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]

theorem iterSyracuse_succ_le_three_pow (j m : Nat) (hm : m % 2 = 1) :
    iterSyracuse j m + 1 ≤ 3 ^ j * (m + 1) := by
  have hp := one_le_pow_pos 2 j (by decide)
  have hmul : iterSyracuse j m + 1 ≤ 2 ^ j * (iterSyracuse j m + 1) :=
    Nat.le_mul_of_pos_left _ hp
  exact Nat.le_trans hmul (two_pow_mul_iterSyracuse_succ_le j m hm)

theorem oddPart_le_62 (z : Nat) : oddPart z ≤ z := by
  refine Nat.strongRecOn (motive := fun n => oddPart n ≤ n) z ?_
  intro n ih
  rw [oddPart]
  split
  · rename_i h
    exact Nat.le_trans (ih (n / 2) (by omega)) (by omega)
  · exact Nat.le_refl n

theorem oddPart_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    oddPart (2 ^ v * t) = t := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [oddPart]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    exact ih

private theorem val2_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

theorem oddPart_two_pow_mul_any_62 (d B : Nat) :
    oddPart (2 ^ d * B) = oddPart B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    · rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
      have hpos : 0 < 2 * (2 ^ d * B) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 d (by decide)) hB)
      have hev : (2 * (2 ^ d * B)) % 2 = 0 := by omega
      have hdiv : (2 * (2 ^ d * B)) / 2 = 2 ^ d * B := by omega
      rw [oddPart]
      simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
      exact ih

theorem syracuseStep_two_pow_add_of_val_lt (d u r : Nat)
    (hv : syracuseVal r < d) :
    syracuseVal (2 ^ d * u + r) = syracuseVal r ∧
    syracuseStep (2 ^ d * u + r) = 2 ^ (d - syracuseVal r) * (3 * u) + syracuseStep r := by
  let v := syracuseVal r
  have hfact : 2 ^ v * syracuseStep r = 3 * r + 1 := two_pow_val2_mul_oddPart (3 * r + 1) (by omega)
  have hsr_odd : syracuseStep r % 2 = 1 := oddPart_odd (3 * r + 1) (by omega)
  have hd_sub : d = v + (d - v) := by omega
  have hd_pow : 2 ^ d = 2 ^ v * 2 ^ (d - v) := by
    calc
      2 ^ d = 2 ^ (v + (d - v)) := by rw [← hd_sub]
      _ = 2 ^ v * 2 ^ (d - v) := Nat.pow_add 2 v (d - v)
  have hsplit : 3 * (2 ^ d * u + r) + 1 =
      2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by
    calc
      3 * (2 ^ d * u + r) + 1
          = 2 ^ d * (3 * u) + (3 * r + 1) := by grind
      _ = (2 ^ v * 2 ^ (d - v)) * (3 * u) + 2 ^ v * syracuseStep r := by
            rw [hd_pow, hfact]
      _ = 2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by grind
  have hdv_pos : 1 ≤ d - v := by omega
  have htwo_pow_even : (2 ^ (d - v) * (3 * u)) % 2 = 0 := by
    have hpow : 2 ^ (d - v) = 2 * 2 ^ (d - v - 1) := by
      calc
        2 ^ (d - v) = 2 ^ (1 + (d - v - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (d - v - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [hpow, Nat.mul_assoc]
    omega
  have hpar : (2 ^ (d - v) * (3 * u) + syracuseStep r) % 2 = 1 := by omega
  constructor
  · unfold syracuseVal
    rw [hsplit, val2_two_pow_mul_odd_62 v _ hpar]
    rfl
  · unfold syracuseStep
    rw [hsplit, oddPart_two_pow_mul_odd_62 v _ hpar]
    rfl

theorem sumSyracuseVal_succ (j x : Nat) :
    sumSyracuseVal (j + 1) x = sumSyracuseVal j x + syracuseVal (iterSyracuse j x) := by
  simp [sumSyracuseVal, sumBelow]

theorem sumSyracuseVal_mono {a b x : Nat} (hab : a ≤ b) :
    sumSyracuseVal a x ≤ sumSyracuseVal b x := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      rw [sumSyracuseVal_succ]
      omega

theorem iterSyracuse_two_pow_add_of_sumVal_lt (j W u r : Nat)
    (hsum : sumSyracuseVal j r < W) :
    iterSyracuse j (2 ^ W * u + r) =
      2 ^ (W - sumSyracuseVal j r) * (3 ^ j * u) + iterSyracuse j r := by
  induction j with
  | zero =>
    simp [iterSyracuse, sumSyracuseVal, sumBelow]
  | succ j ih =>
    have hlt : sumSyracuseVal j r < W := by
      have hsucc := sumSyracuseVal_succ j r
      omega
    have ih' := ih hlt
    have hv : syracuseVal (iterSyracuse j r) < W - sumSyracuseVal j r := by
      have hsucc := sumSyracuseVal_succ j r
      omega
    have hstep := (syracuseStep_two_pow_add_of_val_lt (W - sumSyracuseVal j r)
      (3 ^ j * u) (iterSyracuse j r) hv).2
    have hcomm : iterSyracuse (j + 1) (2 ^ W * u + r) =
        syracuseStep (iterSyracuse j (2 ^ W * u + r)) := by
      rw [iterSyracuse_add j 1 _]; rfl
    have hcomm_r : iterSyracuse (j + 1) r = syracuseStep (iterSyracuse j r) := by
      rw [iterSyracuse_add j 1 r]; rfl
    rw [hcomm, ih', hstep, ← hcomm_r, sumSyracuseVal_succ, Nat.pow_succ]
    have hsub : W - sumSyracuseVal j r - syracuseVal (iterSyracuse j r) =
        W - (sumSyracuseVal j r + syracuseVal (iterSyracuse j r)) := by omega
    rw [hsub]
    grind

private theorem find_first_overflow (r W k : Nat) (hW : 1 ≤ W) (hk : 1 ≤ k)
    (hle : W ≤ sumSyracuseVal k r) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ sumSyracuseVal (t - 1) r < W ∧ W ≤ sumSyracuseVal t r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (sumSyracuseVal k r) W with hprev | hprev
    · exact ⟨k + 1, by omega, Nat.le_refl _, hprev, hle⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hz : sumSyracuseVal 0 r = 0 := by simp [sumSyracuseVal, sumBelow]
        omega
      · obtain ⟨t, ht1, htk, hlt, hge⟩ := ih hkpos hprev
        exact ⟨t, ht1, by omega, hlt, hge⟩

/-- **LSB-Window Unbounded-`popcount` Localization (`lsb_window_isolated_syracuse_drop`):**
    for every odd `r ≥ 1`, buffer width `W`, horizon `k ≥ 1`, and **arbitrary** upper quotient `u : Nat`
    (unbounded Hamming weight / arbitrary upper bit density), if `3^k * (r + 1) ≤ 2^W` and
    `iterSyracuse k r < r`, then `iterSyracuse k (2^W * u + r) < 2^W * u + r`. -/
theorem lsb_window_isolated_syracuse_drop (r W k u : Nat)
    (hr_pos : 1 ≤ r) (hr_odd : r % 2 = 1) (hk : 1 ≤ k)
    (hbuf : 3 ^ k * (r + 1) ≤ 2 ^ W)
    (hdrop : iterSyracuse k r < r) :
    iterSyracuse k (2 ^ W * u + r) < 2 ^ W * u + r := by
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · simpa using hdrop
  · have hW1 : 1 ≤ W := by
      rcases Nat.eq_zero_or_pos W with h0 | hpos
      · subst h0
        have h3k : 3 ≤ 3 ^ k := by
          have hsp : k = 1 + (k - 1) := by omega
          rw [hsp, Nat.pow_add, Nat.pow_one]
          exact Nat.le_mul_of_pos_right 3 (one_le_pow_pos 3 _ (by decide))
        have : 3 * 2 ≤ 3 ^ k * (r + 1) := Nat.mul_le_mul h3k (by omega)
        have h20 : (2 ^ 0 : Nat) = 1 := rfl
        omega
      · exact hpos
    rcases Nat.lt_or_ge (sumSyracuseVal k r) W with hlt | hge
    · -- Case 1: no carry hits bit `W` during all `k` Syracuse steps
      have hev := iterSyracuse_two_pow_add_of_sumVal_lt k W u r hlt
      have hpow_eq : 2 ^ sumSyracuseVal k r * iterSyracuse k r ≥ 3 ^ k * r + 1 := by
        have hbase : ∀ j, 1 ≤ j → ∀ x, x % 2 = 1 →
            3 ^ j * x + 1 ≤ 2 ^ sumSyracuseVal j x * iterSyracuse j x := by
          intro j hj
          induction j with
          | zero => omega
          | succ j ih =>
            intro x hx
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · have hfact := two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
              simp only [sumSyracuseVal, sumBelow, iterSyracuse, syracuseVal, Nat.zero_add, Nat.pow_one]
              change 3 * x + 1 ≤ 2 ^ val2 (3 * x + 1) * oddPart (3 * x + 1)
              omega
            · have ih' := ih hjpos x hx
              have hfact := two_pow_val2_mul_oddPart (3 * iterSyracuse j x + 1) (by omega)
              have hsc : iterSyracuse (j + 1) x = oddPart (3 * iterSyracuse j x + 1) := by
                rw [iterSyracuse_add j 1 x]; rfl
              rw [sumSyracuseVal_succ, Nat.pow_add, hsc]
              have hmul3 := Nat.mul_le_mul_left 3 ih'
              have hstep_le : 3 ^ (j + 1) * x + 3 ≤
                  2 ^ sumSyracuseVal j x * (3 * iterSyracuse j x + 1) := by
                calc
                  3 ^ (j + 1) * x + 3 = 3 * (3 ^ j * x + 1) := by
                        rw [Nat.pow_succ]; grind
                  _ ≤ 3 * (2 ^ sumSyracuseVal j x * iterSyracuse j x) := hmul3
                  _ = 2 ^ sumSyracuseVal j x * (3 * iterSyracuse j x) := by grind
                  _ ≤ 2 ^ sumSyracuseVal j x * (3 * iterSyracuse j x + 1) :=
                        Nat.mul_le_mul_left _ (by omega)
              have hfact' : 3 * iterSyracuse j x + 1 =
                  2 ^ syracuseVal (iterSyracuse j x) * oddPart (3 * iterSyracuse j x + 1) := hfact.symm
              rw [hfact'] at hstep_le
              calc
                3 ^ (j + 1) * x + 1 ≤ 3 ^ (j + 1) * x + 3 := by omega
                _ ≤ 2 ^ sumSyracuseVal j x *
                      (2 ^ syracuseVal (iterSyracuse j x) * oddPart (3 * iterSyracuse j x + 1)) := hstep_le
                _ = (2 ^ sumSyracuseVal j x * 2 ^ syracuseVal (iterSyracuse j x)) *
                      oddPart (3 * iterSyracuse j x + 1) := by rw [Nat.mul_assoc]
                _ = 2 ^ (sumSyracuseVal j x + syracuseVal (iterSyracuse j x)) *
                      oddPart (3 * iterSyracuse j x + 1) := by rw [Nat.pow_add]
        exact hbase k hk r hr_odd
      have hpow_lt : 2 ^ sumSyracuseVal k r * iterSyracuse k r < 2 ^ sumSyracuseVal k r * r :=
        Nat.mul_lt_mul_of_pos_left hdrop (one_le_pow_pos 2 (sumSyracuseVal k r) (by decide))
      have h3lt2 : 3 ^ k < 2 ^ sumSyracuseVal k r := by
        rcases Nat.lt_or_ge (3 ^ k) (2 ^ sumSyracuseVal k r) with hlt2 | hle2
        · exact hlt2
        · have : 2 ^ sumSyracuseVal k r * r ≤ 3 ^ k * r := Nat.mul_le_mul_right r hle2
          omega
      have h2split : 2 ^ (W - sumSyracuseVal k r) * 3 ^ k ≤ 2 ^ W := by
        have hmul := Nat.mul_le_mul_left (2 ^ (W - sumSyracuseVal k r)) (Nat.le_of_lt h3lt2)
        have hd : W - sumSyracuseVal k r + sumSyracuseVal k r = W := by omega
        rw [← Nat.pow_add, hd] at hmul
        exact hmul
      calc
        iterSyracuse k (2 ^ W * u + r)
            = 2 ^ (W - sumSyracuseVal k r) * (3 ^ k * u) + iterSyracuse k r := hev
        _ = (2 ^ (W - sumSyracuseVal k r) * 3 ^ k) * u + iterSyracuse k r := by grind
        _ ≤ 2 ^ W * u + iterSyracuse k r := Nat.add_le_add_right (Nat.mul_le_mul_right u h2split) _
        _ < 2 ^ W * u + r := by omega
    · -- Case 2: a step `t ≤ k` overflows the `W`-bit buffer into `u`, absorbing `2^d` factors
      obtain ⟨t, ht1, htk, hS_lt, hS_ge⟩ := find_first_overflow r W k hW1 hk hge
      let S_prev := sumSyracuseVal (t - 1) r
      let r_prev := iterSyracuse (t - 1) r
      let d := W - S_prev
      have hd1 : 1 ≤ d := by dsimp [d, S_prev]; omega
      have hS_step : sumSyracuseVal t r = S_prev + syracuseVal r_prev := by
        have htm : t = (t - 1) + 1 := by omega
        rw [htm, sumSyracuseVal_succ]
      have hdv : d ≤ syracuseVal r_prev := by dsimp [d]; omega
      have hn_prev : iterSyracuse (t - 1) (2 ^ W * u + r) =
          2 ^ d * (3 ^ (t - 1) * u) + r_prev :=
        iterSyracuse_two_pow_add_of_sumVal_lt (t - 1) W u r hS_lt
      have hfact_r : 2 ^ syracuseVal r_prev * syracuseStep r_prev = 3 * r_prev + 1 :=
        two_pow_val2_mul_oddPart (3 * r_prev + 1) (by omega)
      have hv_split : syracuseVal r_prev = d + (syracuseVal r_prev - d) := by omega
      have hpow_v : 2 ^ syracuseVal r_prev = 2 ^ d * 2 ^ (syracuseVal r_prev - d) := by
        calc
          2 ^ syracuseVal r_prev = 2 ^ (d + (syracuseVal r_prev - d)) := by rw [← hv_split]
          _ = 2 ^ d * 2 ^ (syracuseVal r_prev - d) := Nat.pow_add 2 d _
      have h3r_div : 3 * r_prev + 1 =
          2 ^ d * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev) := by
        rw [← hfact_r, hpow_v, Nat.mul_assoc]
      let B := 3 ^ t * u + 2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev
      have h3t : 3 ^ t = 3 * 3 ^ (t - 1) := by
        have htm : t = (t - 1) + 1 := by omega
        calc
          3 ^ t = 3 ^ ((t - 1) + 1) := by rw [← htm]
          _ = 3 * 3 ^ (t - 1) := by rw [Nat.pow_succ']
      have h3n_eq : 3 * iterSyracuse (t - 1) (2 ^ W * u + r) + 1 = 2 ^ d * B := by
        rw [hn_prev]
        calc
          3 * (2 ^ d * (3 ^ (t - 1) * u) + r_prev) + 1
              = 2 ^ d * (3 * 3 ^ (t - 1) * u) + (3 * r_prev + 1) := by grind
          _ = 2 ^ d * (3 ^ t * u) + 2 ^ d * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev) := by
                rw [← h3t, h3r_div]
          _ = 2 ^ d * B := by grind
      have hn_t : iterSyracuse t (2 ^ W * u + r) = oddPart B := by
        have htm : t = (t - 1) + 1 := by omega
        calc
          iterSyracuse t (2 ^ W * u + r)
              = iterSyracuse ((t - 1) + 1) (2 ^ W * u + r) := by rw [← htm]
          _ = syracuseStep (iterSyracuse (t - 1) (2 ^ W * u + r)) := by
                rw [iterSyracuse_add (t - 1) 1 _]; rfl
          _ = oddPart (2 ^ d * B) := by unfold syracuseStep; rw [h3n_eq]
          _ = oddPart B := oddPart_two_pow_mul_any_62 d B
      have hn_t_le : iterSyracuse t (2 ^ W * u + r) ≤ B := by
        rw [hn_t]; exact oddPart_le_62 B
      have h2d : 2 ≤ 2 ^ d := by
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          calc
            2 ^ d = 2 ^ (1 + (d - 1)) := by congr 1; omega
            _ = 2 * 2 ^ (d - 1) := by rw [Nat.pow_add, Nat.pow_one]
        rw [hpow]
        exact Nat.le_mul_of_pos_right 2 (one_le_pow_pos 2 _ (by decide))
      have hrem_bound : 2 * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev) ≤ 3 * r_prev + 1 := by
        calc
          2 * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev)
              ≤ 2 ^ d * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev) :=
                Nat.mul_le_mul_right _ h2d
          _ = 3 * r_prev + 1 := h3r_div.symm
      have hr_prev_bound : r_prev + 1 ≤ 3 ^ (t - 1) * (r + 1) :=
        iterSyracuse_succ_le_three_pow (t - 1) r hr_odd
      have h3r_succ : 3 * r_prev + 3 ≤ 3 ^ t * (r + 1) := by
        rw [h3t, Nat.mul_assoc]
        omega
      have hn_t_succ : iterSyracuse t (2 ^ W * u + r) + 1 ≤
          3 ^ t * u + 3 ^ t * (r + 1) / 2 := by
        have h1 : 2 * (2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev + 1) ≤ 3 ^ t * (r + 1) := by
          omega
        have h2 : 2 ^ (syracuseVal r_prev - d) * syracuseStep r_prev + 1 ≤ 3 ^ t * (r + 1) / 2 := by
          omega
        dsimp [B] at hn_t_le
        omega
      have hn_t_odd : iterSyracuse t (2 ^ W * u + r) % 2 = 1 :=
        iterSyracuse_odd t (2 ^ W * u + r) (by
          have hpowW : 2 ^ W = 2 * 2 ^ (W - 1) := by
            calc
              2 ^ W = 2 ^ (1 + (W - 1)) := by congr 1; omega
              _ = 2 * 2 ^ (W - 1) := by rw [Nat.pow_add, Nat.pow_one]
          have h2W : (2 ^ W * u) % 2 = 0 := by
            rw [hpowW, Nat.mul_assoc]
            omega
          omega)
      have hn_k_le : iterSyracuse k (2 ^ W * u + r) + 1 ≤
          3 ^ (k - t) * (iterSyracuse t (2 ^ W * u + r) + 1) := by
        have hkt : k = t + (k - t) := by omega
        calc
          iterSyracuse k (2 ^ W * u + r) + 1
              = iterSyracuse (t + (k - t)) (2 ^ W * u + r) + 1 := by rw [← hkt]
          _ = iterSyracuse (k - t) (iterSyracuse t (2 ^ W * u + r)) + 1 := by
                rw [iterSyracuse_add]
          _ ≤ 3 ^ (k - t) * (iterSyracuse t (2 ^ W * u + r) + 1) :=
                iterSyracuse_succ_le_three_pow (k - t) (iterSyracuse t (2 ^ W * u + r)) hn_t_odd
      have h3kt : 3 ^ k = 3 ^ (k - t) * 3 ^ t := by
        have hkt : k = (k - t) + t := by omega
        calc
          3 ^ k = 3 ^ ((k - t) + t) := by rw [← hkt]
          _ = 3 ^ (k - t) * 3 ^ t := Nat.pow_add 3 (k - t) t
      have hdiv_mul : 3 ^ (k - t) * (3 ^ t * (r + 1) / 2) ≤ 3 ^ k * (r + 1) / 2 := by
        have hmul2 : 2 * (3 ^ (k - t) * (3 ^ t * (r + 1) / 2)) ≤ 3 ^ k * (r + 1) := by
          calc
            2 * (3 ^ (k - t) * (3 ^ t * (r + 1) / 2))
                = 3 ^ (k - t) * (2 * (3 ^ t * (r + 1) / 2)) := by grind
            _ ≤ 3 ^ (k - t) * (3 ^ t * (r + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 ^ k * (r + 1) := by rw [← Nat.mul_assoc, ← h3kt]
        omega
      have hcomb : 3 ^ (k - t) * (3 ^ t * u + 3 ^ t * (r + 1) / 2) ≤
          3 ^ k * u + 3 ^ k * (r + 1) / 2 := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← h3kt]
        omega
      have hr2_ge : 1 ≤ (r + 1) / 2 := by omega
      have hr_even : r + 1 = 2 * ((r + 1) / 2) := by omega
      have hhalf_eq : 3 ^ k * (r + 1) / 2 = 3 ^ k * ((r + 1) / 2) := by
        have hm2 : 3 ^ k * (r + 1) = 2 * (3 ^ k * ((r + 1) / 2)) := by
          rw [hr_even]; grind
        rw [hm2]
        omega
      have h3k_le_half : 3 ^ k ≤ 3 ^ k * (r + 1) / 2 := by
        rw [hhalf_eq]
        exact Nat.le_mul_of_pos_right _ hr2_ge
      have h_u1 : 3 ^ k * u ≤ (3 ^ k * (r + 1) / 2) * u := Nat.mul_le_mul_right u h3k_le_half
      have h_u2 : 3 ^ k * (r + 1) / 2 ≤ (3 ^ k * (r + 1) / 2) * u :=
        Nat.le_mul_of_pos_right _ hu_pos
      have h_two_half : 2 * (3 ^ k * (r + 1) / 2) * u = 3 ^ k * (r + 1) * u := by
        rw [hhalf_eq]; grind
      have h_final : iterSyracuse k (2 ^ W * u + r) + 1 ≤ 2 ^ W * u := by
        calc
          iterSyracuse k (2 ^ W * u + r) + 1
              ≤ 3 ^ (k - t) * (3 ^ t * u + 3 ^ t * (r + 1) / 2) :=
                Nat.le_trans hn_k_le (Nat.mul_le_mul_left _ hn_t_succ)
          _ ≤ 3 ^ k * u + 3 ^ k * (r + 1) / 2 := hcomb
          _ ≤ (3 ^ k * (r + 1) / 2) * u + (3 ^ k * (r + 1) / 2) * u := by omega
          _ = 2 * (3 ^ k * (r + 1) / 2) * u := by grind
          _ = 3 ^ k * (r + 1) * u := h_two_half
          _ ≤ 2 ^ W * u := Nat.mul_le_mul_right u hbuf
      omega

/-- **Window Halving-Excess Drop:** even if `iterSyracuse k r = r` (a sub-window fixed point),
    any upper quotient `u ≥ 1` strictly drops when `sumSyracuseVal k r < W` and `3^k < 2^S_k`. -/
theorem lsb_window_halving_excess_drop (r W k u : Nat)
    (hu : 1 ≤ u) (hsum : sumSyracuseVal k r < W)
    (hexcess : 3 ^ k < 2 ^ sumSyracuseVal k r)
    (hr_le : iterSyracuse k r ≤ r) :
    iterSyracuse k (2 ^ W * u + r) < 2 ^ W * u + r := by
  rw [iterSyracuse_two_pow_add_of_sumVal_lt k W u r hsum]
  have h2split : 2 ^ (W - sumSyracuseVal k r) * 3 ^ k < 2 ^ W := by
    have hmul := Nat.mul_lt_mul_of_pos_left hexcess (one_le_pow_pos 2 (W - sumSyracuseVal k r) (by decide))
    have hd : W - sumSyracuseVal k r + sumSyracuseVal k r = W := by omega
    rwa [← Nat.pow_add, hd] at hmul
  have hu_lt : (2 ^ (W - sumSyracuseVal k r) * 3 ^ k) * u < 2 ^ W * u :=
    Nat.mul_lt_mul_of_pos_right h2split hu
  calc
    2 ^ (W - sumSyracuseVal k r) * (3 ^ k * u) + iterSyracuse k r
        = (2 ^ (W - sumSyracuseVal k r) * 3 ^ k) * u + iterSyracuse k r := by grind
    _ < 2 ^ W * u + r := by omega

/-- **Dense-Upper-Bits Non-Vacuity Witness Above `2^27` (`popcount > 20`):**
    `n := 2^8 * (2^24 - 1) + 5 = 4,294,967,045` has `popcount = 26 > 20` yet drops in 1 step
    solely via its `W = 8`-bit window residue `r = 5`. -/
example :
    let n := 2 ^ 8 * (2 ^ 24 - 1) + 5
    134217728 < n ∧ 20 < popcount n ∧
    iterSyracuse 1 n < n := by
  intro n
  have h1 : 134217728 < n := by decide
  have hpop : 20 < popcount n := by
    rw [← popFast64_eq_popcount]
    decide
  have hs5 : syracuseStep 5 = 1 := by
    change oddPart (3 * 5 + 1) = 1
    rw [show (3 * 5 + 1 : Nat) = 2 ^ 4 * 1 by decide]
    exact oddPart_two_pow_mul_odd_62 4 1 (by decide)
  have hdrop : iterSyracuse 1 n < n :=
    lsb_window_isolated_syracuse_drop 5 8 1 (2 ^ 24 - 1) (by decide) (by decide) (by decide)
      (by decide) (by change syracuseStep 5 < 5; omega)
  exact ⟨h1, hpop, hdrop⟩

/-- **4-Foil Break Separation on `lsb_window_isolated_syracuse_drop`:**
    - `3n - 1` (`Foil 1`): `r = 5` goes to `7 > 5`, whereas under `3n + 1` `syracuseStep 5 = 1 < 5`.
    - `5n + 1` (`Foil 3`): `r = 13` goes to `33 > 13`, whereas under `3n + 1` `syracuseStep 13 = 5 < 13`. -/
theorem window_localized_breaks_foils :
    oddPart (3 * 5 - 1) = 7 ∧
    oddPart (5 * 13 + 1) = 33 ∧
    syracuseStep 5 = 1 ∧
    syracuseStep 13 = 5 := by
  have hm5 : oddPart (3 * 5 - 1) = 7 := by
    rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide]
    exact oddPart_two_pow_mul_odd_62 1 7 (by decide)
  have hf13 : oddPart (5 * 13 + 1) = 33 := by
    rw [show 5 * 13 + 1 = 2 ^ 1 * 33 by decide]
    exact oddPart_two_pow_mul_odd_62 1 33 (by decide)
  have hs5 : syracuseStep 5 = 1 := by
    change oddPart (3 * 5 + 1) = 1
    rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide]
    exact oddPart_two_pow_mul_odd_62 4 1 (by decide)
  have hs13 : syracuseStep 13 = 5 := by
    change oddPart (3 * 13 + 1) = 5
    rw [show 3 * 13 + 1 = 2 ^ 3 * 5 by decide]
    exact oddPart_two_pow_mul_odd_62 3 5 (by decide)
  exact ⟨hm5, hf13, hs5, hs13⟩

end CollatzLean
