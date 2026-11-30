import CollatzLean.StreamDropTree8M

namespace CollatzLean

/-!
# Phase 24A: Universal `DropTree` Depth Monotonicity & Infinite `2^d` Density Theorem

Proves all-depth monotonicity laws for the single-pass streaming `DropTree` (`streamDrops` and
`streamSurvCount`) and lifts our verified depth-23 (`2^23 = 8,388,608`) density certificate
to **every** dyadic depth `d ≥ 23`:

1. **`dropsModTwoPow` & `dropsModTwoPow_periodic`:**
   Exact `2^d`-periodicity of `dropsModTwoPow d` for every depth `d`.
2. **`streamDrops_mono_depth` & `streamDrops_mono_add`:**
   Universal depth monotonicity: if a residue class descends at depth `d`, it descends at all
   depths `d + k`.
3. **`streamSurvCount_le_two_mul` & `streamSurvCount_add_le_pow_mul`:**
   Exact branching growth ceiling `streamSurvCount (d + k) ≤ 2^k * streamSurvCount d`.
4. **`universal_droptree_density_monotone` & `droptree_density_above_8m_all_depths`:**
   Proves for **all** `d ≥ 23` (`2^24`, `2^100`, `2^1000`, ...):
   - **`8,219,801 * 2 ^ (d - 23) ≤ countBelow (dropsModTwoPow d) (2 ^ d)`** (`> 97.987%` density)
   - **`streamSurvCount d 1 0 1 0 ≤ 168,807 * 2 ^ (d - 23)`** (`< 2.013%` survivors)
   - Every integer `2 ^ d * q + r ≥ 2` with `dropsModTwoPow d r = true` strictly drops in finite steps.
-/

/-- Streaming binary `DropTree` predicate modulo `2^d`. -/
def dropsModTwoPow (d n : Nat) : Bool :=
  streamDrops d 1 0 1 0 n

private theorem div_linear_eq_24a (a0 b0 q : Nat) (hb0 : b0 < a0) :
    (a0 * q + b0) / a0 = q := by
  have ha0 : 0 < a0 := by omega
  rw [Nat.add_comm (a0 * q) b0, Nat.add_mul_div_left b0 q ha0, Nat.div_eq_of_lt hb0, Nat.zero_add]

private theorem streamDrops_periodic_24a :
    ∀ (d a0 b0 a b m q : Nat),
      0 < a0 →
      streamDrops d a0 b0 a b (2 ^ d * a0 * q + m) = streamDrops d a0 b0 a b m := by
  intro d
  induction d with
  | zero =>
    intro _ _ _ _ _ _ _
    rfl
  | succ d ih =>
    intro a0 b0 a b m q ha0
    simp only [streamDrops]
    cases hnd : streamNodeDrops a0 b0 a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : ((2 ^ (d + 1) * a0 * q + m) / a0) % 2 = (m / a0) % 2 := by
        have hexp : 2 ^ (d + 1) * a0 * q + m = m + a0 * (2 ^ (d + 1) * q) := by
          rw [Nat.add_comm, Nat.mul_right_comm (2 ^ (d + 1)) a0 q, Nat.mul_comm (2 ^ (d + 1) * q) a0]
        rw [hexp, Nat.add_mul_div_left m (2 ^ (d + 1) * q) ha0]
        have hev : (2 ^ (d + 1) * q) % 2 = 0 := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
          omega
        omega
      rw [hdiv]
      have hpow : 2 ^ (d + 1) * a0 * q + m = 2 ^ d * (2 * a0) * q + m := by
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ d) 2 a0]
      rw [hpow]
      split
      · exact ih (2 * a0) b0 _ _ m q (by omega)
      · exact ih (2 * a0) (b0 + a0) _ _ m q (by omega)
    · rfl

/-- Exact `2^d`-periodicity of `dropsModTwoPow d` for every depth `d`. -/
theorem dropsModTwoPow_periodic (d q r : Nat) :
    dropsModTwoPow d (2 ^ d * q + r) = dropsModTwoPow d r := by
  unfold dropsModTwoPow
  have hmul : 2 ^ d * q + r = 2 ^ d * 1 * q + r := by rw [Nat.mul_one]
  rw [hmul]
  exact streamDrops_periodic_24a d 1 0 1 0 r q (by decide)

/-- Universal `DropTree` Depth Monotonicity:
    if `streamDrops d` certifies descent for `m`, then `streamDrops (d + 1)` also does. -/
theorem streamDrops_mono_depth :
    ∀ (d a0 b0 a b m : Nat),
      streamDrops d a0 b0 a b m = true →
      streamDrops (d + 1) a0 b0 a b m = true := by
  intro d
  induction d with
  | zero =>
    intro a0 b0 a b m h
    simp only [streamDrops] at h ⊢
    simp [h]
  | succ d ih =>
    intro a0 b0 a b m h
    simp only [streamDrops] at h ⊢
    cases hnd : streamNodeDrops a0 b0 a b
    · rw [hnd] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hev : ((m / a0) % 2 == 0)
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih _ _ _ _ m h
      · simp only [hev, ↓reduceIte] at h ⊢
        exact ih _ _ _ _ m h
    · simp

/-- Multi-step `DropTree` Depth Monotonicity across any `k ≥ 0` extra bits. -/
theorem streamDrops_mono_add (d k a0 b0 a b m : Nat)
    (h : streamDrops d a0 b0 a b m = true) :
    streamDrops (d + k) a0 b0 a b m = true := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact streamDrops_mono_depth (d + k) a0 b0 a b m ih

private theorem if_bool_zero_one_le_24a (c : Bool) : (if c = true then 0 else 1) ≤ 1 := by
  cases c <;> decide

/-- Universal 1-Step Survivor Growth Ceiling:
    refining the binary `DropTree` by 1 bit at most doubles the survivor count. -/
theorem streamSurvCount_le_two_mul :
    ∀ (d a0 b0 a b : Nat),
      streamSurvCount (d + 1) a0 b0 a b ≤ 2 * streamSurvCount d a0 b0 a b := by
  intro d
  induction d with
  | zero =>
    intro a0 b0 a b
    simp only [streamSurvCount]
    cases hnd : streamNodeDrops a0 b0 a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := if_bool_zero_one_le_24a (streamNodeDrops (2 * a0) b0
        (if b % 2 == 0 then a else 3 * a) (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2))
      have h2 := if_bool_zero_one_le_24a (streamNodeDrops (2 * a0) (b0 + a0)
        (if (b + a) % 2 == 0 then a else 3 * a) (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2))
      omega
    · simp
  | succ d ih =>
    intro a0 b0 a b
    cases hnd : streamNodeDrops a0 b0 a b
    · have hL : streamSurvCount (d + 1 + 1) a0 b0 a b =
          streamSurvCount (d + 1) (2 * a0) b0 (if b % 2 == 0 then a else 3 * a)
            (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) +
          streamSurvCount (d + 1) (2 * a0) (b0 + a0) (if (b + a) % 2 == 0 then a else 3 * a)
            (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) := by
        simp only [streamSurvCount, hnd, Bool.false_eq_true, ↓reduceIte]
      have hR : streamSurvCount (d + 1) a0 b0 a b =
          streamSurvCount d (2 * a0) b0 (if b % 2 == 0 then a else 3 * a)
            (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) +
          streamSurvCount d (2 * a0) (b0 + a0) (if (b + a) % 2 == 0 then a else 3 * a)
            (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) := by
        simp only [streamSurvCount, hnd, Bool.false_eq_true, ↓reduceIte]
      rw [hL, hR]
      have ihL := ih (2 * a0) b0 (if b % 2 == 0 then a else 3 * a)
        (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2)
      have ihR := ih (2 * a0) (b0 + a0) (if (b + a) % 2 == 0 then a else 3 * a)
        (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2)
      omega
    · have hL : streamSurvCount (d + 1 + 1) a0 b0 a b = 0 := by
        simp only [streamSurvCount, hnd, ↓reduceIte]
      rw [hL]
      exact Nat.zero_le _

/-- Multi-step Survivor Growth Ceiling across `k` extra bits:
    `streamSurvCount (d + k) ≤ 2 ^ k * streamSurvCount d`. -/
theorem streamSurvCount_add_le_pow_mul (d k a0 b0 a b : Nat) :
    streamSurvCount (d + k) a0 b0 a b ≤ 2 ^ k * streamSurvCount d a0 b0 a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    exact Nat.le_trans (streamSurvCount_le_two_mul (d + k) a0 b0 a b) (Nat.mul_le_mul_left 2 ih)

private theorem countBelow_even_odd_24a (P : Nat → Bool) (N : Nat) :
    countBelow P (2 * N) =
      countBelow (fun i => P (2 * i)) N + countBelow (fun i => P (2 * i + 1)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2]
    simp only [countBelow, ih]
    by_cases h1 : P (2 * N) = true <;> by_cases h2b : P (2 * N + 1) = true <;>
      simp [h1, h2b] <;> omega

private theorem countBelow_complement_24a (P : Nat → Bool) (N : Nat) :
    countBelow P N + countBelow (fun i => !P i) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBelow]
    by_cases h1 : P N = true <;> simp [h1] <;> omega

private theorem countBelow_false_24a (n : Nat) : countBelow (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countBelow, ih]

private theorem countBelow_not_streamDrops_eq_24a (d a0 b0 a b : Nat) (hb0 : b0 < a0) :
    countBelow (fun q => !streamDrops d a0 b0 a b (a0 * q + b0)) (2 ^ d) =
      streamSurvCount d a0 b0 a b := by
  induction d generalizing a0 b0 a b with
  | zero =>
    have h20 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h20]
    simp only [countBelow, streamDrops, streamSurvCount, Nat.zero_add]
    by_cases h : streamNodeDrops a0 b0 a b = true <;> simp [h]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, countBelow_even_odd_24a]
    simp only [streamSurvCount]
    cases hnd : streamNodeDrops a0 b0 a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha0 : 0 < a0 := by omega
      have hl :
          (fun q => !streamDrops (d + 1) a0 b0 a b (a0 * (2 * q) + b0)) =
            (fun q => !streamDrops d (2 * a0) b0
              (if b % 2 == 0 then a else 3 * a)
              (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2)
              ((2 * a0) * q + b0)) := by
        funext q
        have hdiv : (a0 * (2 * q) + b0) / a0 = 2 * q := div_linear_eq_24a a0 b0 (2 * q) hb0
        have heq : a0 * (2 * q) + b0 = (2 * a0) * q + b0 := by
          rw [Nat.mul_left_comm a0 2 q, ← Nat.mul_assoc 2 a0 q]
        rw [streamDrops, hnd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdiv, Nat.mul_mod_right]
        simp only [beq_self_eq_true, ↓reduceIte, heq]
      have hr :
          (fun q => !streamDrops (d + 1) a0 b0 a b (a0 * (2 * q + 1) + b0)) =
            (fun q => !streamDrops d (2 * a0) (b0 + a0)
              (if (b + a) % 2 == 0 then a else 3 * a)
              (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2)
              ((2 * a0) * q + (b0 + a0))) := by
        funext q
        have hdiv : (a0 * (2 * q + 1) + b0) / a0 = 2 * q + 1 :=
          div_linear_eq_24a a0 b0 (2 * q + 1) hb0
        have hodd_m : (2 * q + 1) % 2 = 1 := by omega
        have hodd : ((2 * q + 1) % 2 == 0) = false := by rw [hodd_m]; rfl
        have heq : a0 * (2 * q + 1) + b0 = (2 * a0) * q + (b0 + a0) := by
          calc
            a0 * (2 * q + 1) + b0 = a0 * (2 * q) + a0 + b0 := by rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * a0) * q + (b0 + a0) := by
                  rw [Nat.mul_left_comm a0 2 q, ← Nat.mul_assoc 2 a0 q]; omega
        rw [streamDrops, hnd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdiv, hodd]
        simp only [Bool.false_eq_true, ↓reduceIte, heq]
      rw [hl, hr, ih (2 * a0) b0 _ _ (by omega), ih (2 * a0) (b0 + a0) _ _ (by omega)]
    · simp only [↓reduceIte]
      have htrue : ∀ m, streamDrops (d + 1) a0 b0 a b m = true := by
        intro m
        simp [streamDrops, hnd]
      simp only [htrue, Bool.not_true, countBelow_false_24a]

private theorem dropsModTwoPow_sum_eq_24a (d : Nat) :
    countBelow (dropsModTwoPow d) (2 ^ d) + streamSurvCount d 1 0 1 0 = 2 ^ d := by
  have hc := countBelow_not_streamDrops_eq_24a d 1 0 1 0 (by decide)
  have hfun : (fun q => !streamDrops d 1 0 1 0 (1 * q + 0)) = (fun r => !dropsModTwoPow d r) := by
    funext q
    simp [dropsModTwoPow]
  rw [hfun] at hc
  have hcomp := countBelow_complement_24a (dropsModTwoPow d) (2 ^ d)
  rw [hc] at hcomp
  exact hcomp

/-- Universal `DropTree` Density Monotonicity Theorem:
    the certified stopping-time density `countBelow (dropsModTwoPow d) (2^d) / 2^d` is
    monotonically non-decreasing in the binary depth `d` for every `(d, k)`. -/
theorem universal_droptree_density_monotone (d k : Nat) :
    2 ^ k * countBelow (dropsModTwoPow d) (2 ^ d) ≤
      countBelow (dropsModTwoPow (d + k)) (2 ^ (d + k)) := by
  have h1 := dropsModTwoPow_sum_eq_24a d
  have h2 := dropsModTwoPow_sum_eq_24a (d + k)
  have hs := streamSurvCount_add_le_pow_mul d k 1 0 1 0
  have hm := Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_eq h1)
  rw [Nat.mul_add] at hm
  have hpow : 2 ^ k * 2 ^ d = 2 ^ (d + k) := by rw [Nat.add_comm d k, Nat.pow_add]
  rw [hpow] at hm
  omega

/-- All-Depth `> 97.987%` Stopping-Time Density Theorem (`∀ d ≥ 23`):
    combining `stopping_time_density_mod_8388608` (`8,219,801 / 8,388,608` at `d = 23`) with
    `universal_droptree_density_monotone`, **every** dyadic modulus `2^d` with `d ≥ 23`
    certifies at least `8,219,801 * 2^(d - 23)` descending classes, at most
    `168,807 * 2^(d - 23)` survivors, and finite strict descent for every certified `2^d * q + r`. -/
theorem droptree_density_above_8m_all_depths (d : Nat) (hd : 23 ≤ d) :
    8219801 * 2 ^ (d - 23) ≤ countBelow (dropsModTwoPow d) (2 ^ d) ∧
    streamSurvCount d 1 0 1 0 ≤ 168807 * 2 ^ (d - 23) ∧
    (∀ q r, 2 ≤ 2 ^ d * q + r → dropsModTwoPow d r = true →
      ∃ t, 1 ≤ iterCollatz t (2 ^ d * q + r) ∧ iterCollatz t (2 ^ d * q + r) < 2 ^ d * q + r) := by
  have hsplit : d = 23 + (d - 23) := by omega
  have h8m := stopping_time_density_mod_8388608.1
  have h23_eq : countBelow (dropsModTwoPow 23) (2 ^ 23) = countBelow dropsMod8388608 8388608 := by
    have hpow : (2 : Nat) ^ 23 = 8388608 := rfl
    have hfn : dropsModTwoPow 23 = dropsMod8388608 := rfl
    rw [hpow, hfn]
  have hcnt23 : countBelow (dropsModTwoPow 23) (2 ^ 23) = 8219801 := h23_eq.trans h8m
  have hmono := universal_droptree_density_monotone 23 (d - 23)
  rw [← hsplit, hcnt23, Nat.mul_comm (2 ^ (d - 23)) 8219801] at hmono
  have hsum23 := dropsModTwoPow_sum_eq_24a 23
  have h223 : (2 : Nat) ^ 23 = 8388608 := rfl
  have hsurv23 : streamSurvCount 23 1 0 1 0 = 168807 := by omega
  have hs := streamSurvCount_add_le_pow_mul 23 (d - 23) 1 0 1 0
  rw [← hsplit, hsurv23, Nat.mul_comm (2 ^ (d - 23)) 168807] at hs
  refine ⟨hmono, hs, ?_⟩
  intro q r hge hr
  rw [← dropsModTwoPow_periodic d q r] at hr
  exact streamDrops_sound d 1 0 1 0 (2 ^ d * q + r) 0 (2 ^ d * q + r)
    (by decide) (by decide) hge (by omega) (by simp [iterShortcut]) hr

end CollatzLean
