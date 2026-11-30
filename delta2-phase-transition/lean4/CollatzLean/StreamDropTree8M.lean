import CollatzLean.StreamDropTree2M

namespace CollatzLean

/-!
# Phase 22A: Streaming `DropTree` Modulo `2^22` (`97.78%`) and `2^23` (`97.99%`)

Extends `StreamDropTree2M.lean` (`2^20` at `97.39%`, `2^21` at `97.78%`) two more binary depths
across the single-pass fuel-free streaming `DropTree` (`streamDrops` / `streamSurvCount`):

1. **`dropsMod4194304` & `stopping_time_density_mod_4194304`:**
   Certifies **`4,101,082 / 4,194,304` (`97.78%`)** stopping-time density modulo `2^22 = 4,194,304`
   with only **`93,222`** surviving residue classes (`< 2.23%`).
2. **`dropsMod8388608` & `stopping_time_density_mod_8388608`:**
   Certifies **`8,219,801 / 8,388,608` (`97.99%`)** stopping-time density modulo `2^23 = 8,388,608`
   with only **`168,807`** surviving residue classes (`< 2.02%`).
-/

/-- Depth-22 single-pass streaming `DropTree` modulo `4,194,304 = 2^22`. -/
def dropsMod4194304 (n : Nat) : Bool :=
  streamDrops 22 1 0 1 0 n

/-- Depth-23 single-pass streaming `DropTree` modulo `8,388,608 = 2^23`. -/
def dropsMod8388608 (n : Nat) : Bool :=
  streamDrops 23 1 0 1 0 n

private theorem div_linear_eq_22a (a0 b0 q : Nat) (hb0 : b0 < a0) :
    (a0 * q + b0) / a0 = q := by
  have ha0 : 0 < a0 := by omega
  rw [Nat.add_comm (a0 * q) b0, Nat.add_mul_div_left b0 q ha0, Nat.div_eq_of_lt hb0, Nat.zero_add]

private theorem streamDrops_periodic_22a :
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

/-- Exact `2^22 = 4,194,304`-periodicity of `dropsMod4194304`. -/
theorem dropsMod4194304_periodic (q r : Nat) :
    dropsMod4194304 (4194304 * q + r) = dropsMod4194304 r := by
  unfold dropsMod4194304
  have h22 : (4194304 : Nat) = 2 ^ 22 * 1 := rfl
  rw [h22]
  exact streamDrops_periodic_22a 22 1 0 1 0 r q (by decide)

/-- Exact `2^23 = 8,388,608`-periodicity of `dropsMod8388608`. -/
theorem dropsMod8388608_periodic (q r : Nat) :
    dropsMod8388608 (8388608 * q + r) = dropsMod8388608 r := by
  unfold dropsMod8388608
  have h23 : (8388608 : Nat) = 2 ^ 23 * 1 := rfl
  rw [h23]
  exact streamDrops_periodic_22a 23 1 0 1 0 r q (by decide)

private theorem countBelow_even_odd_22a (P : Nat → Bool) (N : Nat) :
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

private theorem countBelow_complement_22a (P : Nat → Bool) (N : Nat) :
    countBelow P N + countBelow (fun i => !P i) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBelow]
    by_cases h1 : P N = true <;> simp [h1] <;> omega

private theorem countBelow_false_22a (n : Nat) : countBelow (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countBelow, ih]

private theorem countBelow_not_streamDrops_eq_22a (d a0 b0 a b : Nat) (hb0 : b0 < a0) :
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
    rw [hpow, countBelow_even_odd_22a]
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
        have hdiv : (a0 * (2 * q) + b0) / a0 = 2 * q := div_linear_eq_22a a0 b0 (2 * q) hb0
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
          div_linear_eq_22a a0 b0 (2 * q + 1) hb0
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
      simp only [htrue, Bool.not_true, countBelow_false_22a]

private theorem streamSurvCount_false_step_22a (d a0 b0 a b a2 b2 aL bL aR bR : Nat)
    (h : streamNodeDrops a0 b0 a b = false)
    (ha2 : 2 * a0 = a2) (hb2 : b0 + a0 = b2)
    (haL : (if b % 2 == 0 then a else 3 * a) = aL)
    (hbL : (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = bL)
    (haR : (if (b + a) % 2 == 0 then a else 3 * a) = aR)
    (hbR : (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) = bR) :
    streamSurvCount (d + 1) a0 b0 a b =
      streamSurvCount d a2 b0 aL bL +
      streamSurvCount d a2 b2 aR bR := by
  simp only [streamSurvCount, h, Bool.false_eq_true, ↓reduceIte, ha2, hb2, haL, hbL, haR, hbR]

private theorem streamSurvCount_true_step_22a (d a0 b0 a b : Nat)
    (h : streamNodeDrops a0 b0 a b = true) :
    streamSurvCount (d + 1) a0 b0 a b = 0 := by
  simp [streamSurvCount, h]

private theorem streamSurvCount_top_split_22a (d : Nat) :
    streamSurvCount (d + 7) 1 0 1 0 =
      streamSurvCount (d + 1) 64 27 243 107 +
      streamSurvCount (d + 1) 64 59 81 76 +
      streamSurvCount (d + 1) 64 7 81 10 +
      streamSurvCount (d + 1) 64 39 243 152 +
      streamSurvCount (d + 1) 64 15 81 20 +
      streamSurvCount (d + 1) 64 47 243 182 +
      streamSurvCount (d + 1) 64 31 243 121 +
      streamSurvCount d 128 63 729 364 +
      streamSurvCount d 128 127 2187 2186 := by
  have s0 := streamSurvCount_false_step_22a (d + 6) 1 0 1 0 2 1 1 0 3 2 (by decide) rfl rfl rfl rfl rfl rfl
  have z2_0 := streamSurvCount_true_step_22a (d + 5) 2 0 1 0 (by decide)
  have s2_1 := streamSurvCount_false_step_22a (d + 5) 2 1 3 2 4 3 3 1 9 8 (by decide) rfl rfl rfl rfl rfl rfl
  have z4_1 := streamSurvCount_true_step_22a (d + 4) 4 1 3 1 (by decide)
  have s4_3 := streamSurvCount_false_step_22a (d + 4) 4 3 9 8 8 7 9 4 27 26 (by decide) rfl rfl rfl rfl rfl rfl
  have s8_3 := streamSurvCount_false_step_22a (d + 3) 8 3 9 4 16 11 9 2 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have z16_3 := streamSurvCount_true_step_22a (d + 2) 16 3 9 2 (by decide)
  have s8_7 := streamSurvCount_false_step_22a (d + 3) 8 7 27 26 16 15 27 13 81 80 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_11 := streamSurvCount_false_step_22a (d + 2) 16 11 27 20 32 27 27 10 81 71 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_11 := streamSurvCount_true_step_22a (d + 1) 32 11 27 10 (by decide)
  have s32_27 := streamSurvCount_false_step_22a (d + 1) 32 27 81 71 64 59 243 107 81 76 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_7 := streamSurvCount_false_step_22a (d + 2) 16 7 27 13 32 23 81 20 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_7 := streamSurvCount_false_step_22a (d + 1) 32 7 81 20 64 39 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_23 := streamSurvCount_true_step_22a (d + 1) 32 23 27 20 (by decide)
  have s16_15 := streamSurvCount_false_step_22a (d + 2) 16 15 81 80 32 31 81 40 243 242 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_15 := streamSurvCount_false_step_22a (d + 1) 32 15 81 40 64 47 81 20 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_31 := streamSurvCount_false_step_22a (d + 1) 32 31 243 242 64 63 243 121 729 728 (by decide) rfl rfl rfl rfl rfl rfl
  have s64_63 := streamSurvCount_false_step_22a d 64 63 729 728 128 127 729 364 2187 2186 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s0, z2_0, Nat.zero_add, s2_1, z4_1, Nat.zero_add, s4_3, s8_3, z16_3, Nat.zero_add,
      s8_7, s16_11, z32_11, Nat.zero_add, s32_27, s16_7, s32_7, z32_23, Nat.add_zero,
      s16_15, s32_15, s32_31, s64_63]
  simp only [Nat.add_assoc, Nat.zero_add]


set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_27_L0 : streamSurvCount 14 256 27 2187 242 = 7174 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_27_L1 : streamSurvCount 14 256 155 729 445 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_27_L2 : streamSurvCount 14 256 91 729 263 = 3254 := by decide

private theorem s22_64_27 : streamSurvCount 16 64 27 243 107 = 13682 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 27 243 107 128 91 729 161 243 175 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 128 27 729 161 256 155 2187 242 729 445 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 14 128 91 243 175 256 219 729 263 243 209 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 13 256 219 243 209 (by decide)
  rw [s_0, s_1, s_2, z_3]
  rw [s22_64_27_L0, s22_64_27_L1, s22_64_27_L2]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_59_L0 : streamSurvCount 14 256 251 729 719 = 3254 := by decide

private theorem s22_64_59 : streamSurvCount 16 64 59 81 76 = 3254 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 59 81 76 128 123 81 38 243 236 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 14 128 59 81 38 (by decide)
  have s_2 := streamSurvCount_false_step_22a 14 128 123 243 236 256 251 243 118 729 719 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 13 256 123 243 118 (by decide)
  rw [s_0, z_1, s_2, z_3]
  rw [s22_64_59_L0]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_7_L0 : streamSurvCount 14 256 71 729 206 = 3254 := by decide

private theorem s22_64_7 : streamSurvCount 16 64 7 81 10 = 3254 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 7 81 10 128 71 81 5 243 137 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 14 128 7 81 5 (by decide)
  have s_2 := streamSurvCount_false_step_22a 14 128 71 243 137 256 199 729 206 243 190 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 13 256 199 243 190 (by decide)
  rw [s_0, z_1, s_2, z_3]
  rw [s22_64_7_L0]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_39_L0 : streamSurvCount 14 256 167 729 479 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_39_L1 : streamSurvCount 14 256 103 2187 890 = 7174 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_39_L2 : streamSurvCount 14 256 231 729 661 = 3254 := by decide

private theorem s22_64_39 : streamSurvCount 16 64 39 243 152 = 13682 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 39 243 152 128 103 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 128 39 243 76 256 167 243 38 729 479 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := streamSurvCount_true_step_22a 13 256 39 243 38 (by decide)
  have s_3 := streamSurvCount_false_step_22a 14 128 103 729 593 256 231 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_3]
  rw [s22_64_39_L0, s22_64_39_L1, s22_64_39_L2]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_15_L0 : streamSurvCount 14 256 207 729 593 = 3254 := by decide

private theorem s22_64_15 : streamSurvCount 16 64 15 81 20 = 3254 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 15 81 20 128 79 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 14 128 15 81 10 (by decide)
  have s_2 := streamSurvCount_false_step_22a 14 128 79 243 152 256 207 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 13 256 79 243 76 (by decide)
  rw [s_0, z_1, s_2, z_3]
  rw [s22_64_15_L0]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_47_L0 : streamSurvCount 14 256 47 729 137 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_47_L1 : streamSurvCount 14 256 111 729 319 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_47_L2 : streamSurvCount 14 256 239 2187 2051 = 7174 := by decide

private theorem s22_64_47 : streamSurvCount 16 64 47 243 182 = 13682 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 47 243 182 128 111 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 128 47 243 91 256 175 729 137 243 167 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := streamSurvCount_true_step_22a 13 256 175 243 167 (by decide)
  have s_3 := streamSurvCount_false_step_22a 14 128 111 729 638 256 239 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_3]
  rw [s22_64_47_L0, s22_64_47_L1, s22_64_47_L2]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_31_L0 : streamSurvCount 14 256 31 729 91 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_31_L1 : streamSurvCount 14 256 159 2187 1367 = 7174 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_64_31_L2 : streamSurvCount 14 256 223 729 638 = 3254 := by decide

private theorem s22_64_31 : streamSurvCount 16 64 31 243 121 = 13682 := by
  have s_0 := streamSurvCount_false_step_22a 15 64 31 243 121 128 95 729 182 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 128 31 729 182 256 159 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 14 128 95 243 182 256 223 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 13 256 95 243 91 (by decide)
  rw [s_0, s_1, s_2, z_3]
  rw [s22_64_31_L0, s22_64_31_L1, s22_64_31_L2]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_63_L0 : streamSurvCount 14 256 63 729 182 = 3254 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_63_L1 : streamSurvCount 14 256 191 2187 1640 = 7174 := by decide

private theorem s22_128_63 : streamSurvCount 15 128 63 729 364 = 10428 := by
  have s_0 := streamSurvCount_false_step_22a 14 128 63 729 364 256 191 729 182 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0]
  rw [s22_128_63_L0, s22_128_63_L1]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_127_L0 : streamSurvCount 13 512 127 6561 1640 = 4654 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_127_L1 : streamSurvCount 13 512 383 2187 1640 = 2520 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_127_L2 : streamSurvCount 13 512 255 6561 3280 = 4654 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s22_128_127_L3 : streamSurvCount 13 512 511 19683 19682 = 6476 := by decide

private theorem s22_128_127 : streamSurvCount 15 128 127 2187 2186 = 18304 := by
  have s_0 := streamSurvCount_false_step_22a 14 128 127 2187 2186 256 255 2187 1093 6561 6560 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 13 256 127 2187 1093 512 383 6561 1640 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 13 256 255 6561 6560 512 511 6561 3280 19683 19682 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  rw [s22_128_127_L0, s22_128_127_L1, s22_128_127_L2, s22_128_127_L3]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L0 : streamSurvCount 13 1024 27 6561 182 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L1 : streamSurvCount 13 1024 539 2187 1154 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L2 : streamSurvCount 13 1024 283 6561 1822 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L3 : streamSurvCount 13 1024 795 19683 15308 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L4 : streamSurvCount 13 1024 155 2187 334 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L5 : streamSurvCount 13 1024 667 6561 4283 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L6 : streamSurvCount 13 1024 411 2187 881 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L7 : streamSurvCount 13 1024 91 6561 593 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L8 : streamSurvCount 13 1024 603 2187 1291 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_27_L9 : streamSurvCount 13 1024 859 2187 1838 = 1295 := by decide

private theorem s23_64_27 : streamSurvCount 17 64 27 243 107 = 24675 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 27 243 107 128 91 729 161 243 175 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 15 128 27 729 161 256 155 2187 242 729 445 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 14 256 27 2187 242 512 283 2187 121 6561 3644 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := streamSurvCount_false_step_22a 13 512 27 2187 121 1024 539 6561 182 2187 1154 (by decide) rfl rfl rfl rfl rfl rfl
  have s_4 := streamSurvCount_false_step_22a 13 512 283 6561 3644 1024 795 6561 1822 19683 15308 (by decide) rfl rfl rfl rfl rfl rfl
  have s_5 := streamSurvCount_false_step_22a 14 256 155 729 445 512 411 2187 668 729 587 (by decide) rfl rfl rfl rfl rfl rfl
  have s_6 := streamSurvCount_false_step_22a 13 512 155 2187 668 1024 667 2187 334 6561 4283 (by decide) rfl rfl rfl rfl rfl rfl
  have s_7 := streamSurvCount_false_step_22a 13 512 411 729 587 1024 923 2187 881 729 658 (by decide) rfl rfl rfl rfl rfl rfl
  have z_8 := streamSurvCount_true_step_22a 12 1024 923 729 658 (by decide)
  have s_9 := streamSurvCount_false_step_22a 15 128 91 243 175 256 219 729 263 243 209 (by decide) rfl rfl rfl rfl rfl rfl
  have s_10 := streamSurvCount_false_step_22a 14 256 91 729 263 512 347 2187 395 729 496 (by decide) rfl rfl rfl rfl rfl rfl
  have s_11 := streamSurvCount_false_step_22a 13 512 91 2187 395 1024 603 6561 593 2187 1291 (by decide) rfl rfl rfl rfl rfl rfl
  have s_12 := streamSurvCount_false_step_22a 13 512 347 729 496 1024 859 729 248 2187 1838 (by decide) rfl rfl rfl rfl rfl rfl
  have z_13 := streamSurvCount_true_step_22a 12 1024 347 729 248 (by decide)
  have z_14 := streamSurvCount_true_step_22a 14 256 219 243 209 (by decide)
  rw [s_0, s_1, s_2, s_3, s_4, s_5, s_6, s_7, z_8, s_9, s_10, s_11, s_12, z_13, z_14]
  rw [s23_64_27_L0, s23_64_27_L1, s23_64_27_L2, s23_64_27_L3, s23_64_27_L4, s23_64_27_L5, s23_64_27_L6, s23_64_27_L7, s23_64_27_L8, s23_64_27_L9]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_59_L0 : streamSurvCount 14 512 251 2187 1079 = 4515 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_59_L1 : streamSurvCount 14 512 507 729 724 = 1295 := by decide

private theorem s23_64_59 : streamSurvCount 17 64 59 81 76 = 5810 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 59 81 76 128 123 81 38 243 236 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 15 128 59 81 38 (by decide)
  have s_2 := streamSurvCount_false_step_22a 15 128 123 243 236 256 251 243 118 729 719 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 14 256 123 243 118 (by decide)
  have s_4 := streamSurvCount_false_step_22a 14 256 251 729 719 512 507 2187 1079 729 724 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  rw [s23_64_59_L0, s23_64_59_L1]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_7_L0 : streamSurvCount 14 512 71 729 103 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_7_L1 : streamSurvCount 14 512 327 2187 1403 = 4515 := by decide

private theorem s23_64_7 : streamSurvCount 17 64 7 81 10 = 5810 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 7 81 10 128 71 81 5 243 137 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 15 128 7 81 5 (by decide)
  have s_2 := streamSurvCount_false_step_22a 15 128 71 243 137 256 199 729 206 243 190 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := streamSurvCount_false_step_22a 14 256 71 729 206 512 327 729 103 2187 1403 (by decide) rfl rfl rfl rfl rfl rfl
  have z_4 := streamSurvCount_true_step_22a 14 256 199 243 190 (by decide)
  rw [s_0, z_1, s_2, s_3, z_4]
  rw [s23_64_7_L0, s23_64_7_L1]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L0 : streamSurvCount 13 1024 167 6561 1079 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L1 : streamSurvCount 13 1024 679 2187 1453 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L2 : streamSurvCount 13 1024 935 2187 2000 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L3 : streamSurvCount 13 1024 103 6561 668 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L4 : streamSurvCount 13 1024 615 2187 1316 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L5 : streamSurvCount 13 1024 359 6561 2308 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L6 : streamSurvCount 13 1024 871 19683 16766 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L7 : streamSurvCount 13 1024 231 2187 496 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L8 : streamSurvCount 13 1024 743 6561 4769 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_39_L9 : streamSurvCount 13 1024 487 2187 1043 = 1295 := by decide

private theorem s23_64_39 : streamSurvCount 17 64 39 243 152 = 24675 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 39 243 152 128 103 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 15 128 39 243 76 256 167 243 38 729 479 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := streamSurvCount_true_step_22a 14 256 39 243 38 (by decide)
  have s_3 := streamSurvCount_false_step_22a 14 256 167 729 479 512 423 2187 719 729 604 (by decide) rfl rfl rfl rfl rfl rfl
  have s_4 := streamSurvCount_false_step_22a 13 512 167 2187 719 1024 679 6561 1079 2187 1453 (by decide) rfl rfl rfl rfl rfl rfl
  have s_5 := streamSurvCount_false_step_22a 13 512 423 729 604 1024 935 729 302 2187 2000 (by decide) rfl rfl rfl rfl rfl rfl
  have z_6 := streamSurvCount_true_step_22a 12 1024 423 729 302 (by decide)
  have s_7 := streamSurvCount_false_step_22a 15 128 103 729 593 256 231 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  have s_8 := streamSurvCount_false_step_22a 14 256 103 2187 890 512 359 2187 445 6561 4616 (by decide) rfl rfl rfl rfl rfl rfl
  have s_9 := streamSurvCount_false_step_22a 13 512 103 2187 445 1024 615 6561 668 2187 1316 (by decide) rfl rfl rfl rfl rfl rfl
  have s_10 := streamSurvCount_false_step_22a 13 512 359 6561 4616 1024 871 6561 2308 19683 16766 (by decide) rfl rfl rfl rfl rfl rfl
  have s_11 := streamSurvCount_false_step_22a 14 256 231 729 661 512 487 2187 992 729 695 (by decide) rfl rfl rfl rfl rfl rfl
  have s_12 := streamSurvCount_false_step_22a 13 512 231 2187 992 1024 743 2187 496 6561 4769 (by decide) rfl rfl rfl rfl rfl rfl
  have s_13 := streamSurvCount_false_step_22a 13 512 487 729 695 1024 999 2187 1043 729 712 (by decide) rfl rfl rfl rfl rfl rfl
  have z_14 := streamSurvCount_true_step_22a 12 1024 999 729 712 (by decide)
  rw [s_0, s_1, z_2, s_3, s_4, s_5, z_6, s_7, s_8, s_9, s_10, s_11, s_12, s_13, z_14]
  rw [s23_64_39_L0, s23_64_39_L1, s23_64_39_L2, s23_64_39_L3, s23_64_39_L4, s23_64_39_L5, s23_64_39_L6, s23_64_39_L7, s23_64_39_L8, s23_64_39_L9]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_15_L0 : streamSurvCount 14 512 207 2187 890 = 4515 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_15_L1 : streamSurvCount 14 512 463 729 661 = 1295 := by decide

private theorem s23_64_15 : streamSurvCount 17 64 15 81 20 = 5810 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 15 81 20 128 79 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := streamSurvCount_true_step_22a 15 128 15 81 10 (by decide)
  have s_2 := streamSurvCount_false_step_22a 15 128 79 243 152 256 207 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 14 256 79 243 76 (by decide)
  have s_4 := streamSurvCount_false_step_22a 14 256 207 729 593 512 463 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  rw [s23_64_15_L0, s23_64_15_L1]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L0 : streamSurvCount 13 1024 47 2187 103 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L1 : streamSurvCount 13 1024 559 6561 3590 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L2 : streamSurvCount 13 1024 303 2187 650 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L3 : streamSurvCount 13 1024 111 6561 719 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L4 : streamSurvCount 13 1024 623 2187 1333 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L5 : streamSurvCount 13 1024 879 2187 1880 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L6 : streamSurvCount 13 1024 239 19683 4616 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L7 : streamSurvCount 13 1024 751 6561 4819 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L8 : streamSurvCount 13 1024 495 6561 3179 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_47_L9 : streamSurvCount 13 1024 1007 2187 2153 = 1295 := by decide

private theorem s23_64_47 : streamSurvCount 17 64 47 243 182 = 24675 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 47 243 182 128 111 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 15 128 47 243 91 256 175 729 137 243 167 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 14 256 47 729 137 512 303 2187 206 729 433 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := streamSurvCount_false_step_22a 13 512 47 2187 206 1024 559 2187 103 6561 3590 (by decide) rfl rfl rfl rfl rfl rfl
  have s_4 := streamSurvCount_false_step_22a 13 512 303 729 433 1024 815 2187 650 729 581 (by decide) rfl rfl rfl rfl rfl rfl
  have z_5 := streamSurvCount_true_step_22a 12 1024 815 729 581 (by decide)
  have z_6 := streamSurvCount_true_step_22a 14 256 175 243 167 (by decide)
  have s_7 := streamSurvCount_false_step_22a 15 128 111 729 638 256 239 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  have s_8 := streamSurvCount_false_step_22a 14 256 111 729 319 512 367 2187 479 729 524 (by decide) rfl rfl rfl rfl rfl rfl
  have s_9 := streamSurvCount_false_step_22a 13 512 111 2187 479 1024 623 6561 719 2187 1333 (by decide) rfl rfl rfl rfl rfl rfl
  have s_10 := streamSurvCount_false_step_22a 13 512 367 729 524 1024 879 729 262 2187 1880 (by decide) rfl rfl rfl rfl rfl rfl
  have z_11 := streamSurvCount_true_step_22a 12 1024 367 729 262 (by decide)
  have s_12 := streamSurvCount_false_step_22a 14 256 239 2187 2051 512 495 6561 3077 2187 2119 (by decide) rfl rfl rfl rfl rfl rfl
  have s_13 := streamSurvCount_false_step_22a 13 512 239 6561 3077 1024 751 19683 4616 6561 4819 (by decide) rfl rfl rfl rfl rfl rfl
  have s_14 := streamSurvCount_false_step_22a 13 512 495 2187 2119 1024 1007 6561 3179 2187 2153 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2, s_3, s_4, z_5, z_6, s_7, s_8, s_9, s_10, z_11, s_12, s_13, s_14]
  rw [s23_64_47_L0, s23_64_47_L1, s23_64_47_L2, s23_64_47_L3, s23_64_47_L4, s23_64_47_L5, s23_64_47_L6, s23_64_47_L7, s23_64_47_L8, s23_64_47_L9]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L0 : streamSurvCount 13 1024 31 6561 206 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L1 : streamSurvCount 13 1024 543 2187 1162 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L2 : streamSurvCount 13 1024 799 2187 1709 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L3 : streamSurvCount 13 1024 159 19683 3077 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L4 : streamSurvCount 13 1024 671 6561 4306 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L5 : streamSurvCount 13 1024 415 6561 2666 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L6 : streamSurvCount 13 1024 927 2187 1982 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L7 : streamSurvCount 13 1024 223 2187 479 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L8 : streamSurvCount 13 1024 479 6561 3077 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_64_31_L9 : streamSurvCount 13 1024 991 2187 2119 = 1295 := by decide

private theorem s23_64_31 : streamSurvCount 17 64 31 243 121 = 24675 := by
  have s_0 := streamSurvCount_false_step_22a 16 64 31 243 121 128 95 729 182 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 15 128 31 729 182 256 159 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 14 256 31 729 91 512 287 2187 137 729 410 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := streamSurvCount_false_step_22a 13 512 31 2187 137 1024 543 6561 206 2187 1162 (by decide) rfl rfl rfl rfl rfl rfl
  have s_4 := streamSurvCount_false_step_22a 13 512 287 729 410 1024 799 729 205 2187 1709 (by decide) rfl rfl rfl rfl rfl rfl
  have z_5 := streamSurvCount_true_step_22a 12 1024 287 729 205 (by decide)
  have s_6 := streamSurvCount_false_step_22a 14 256 159 2187 1367 512 415 6561 2051 2187 1777 (by decide) rfl rfl rfl rfl rfl rfl
  have s_7 := streamSurvCount_false_step_22a 13 512 159 6561 2051 1024 671 19683 3077 6561 4306 (by decide) rfl rfl rfl rfl rfl rfl
  have s_8 := streamSurvCount_false_step_22a 13 512 415 2187 1777 1024 927 6561 2666 2187 1982 (by decide) rfl rfl rfl rfl rfl rfl
  have s_9 := streamSurvCount_false_step_22a 15 128 95 243 182 256 223 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have z_10 := streamSurvCount_true_step_22a 14 256 95 243 91 (by decide)
  have s_11 := streamSurvCount_false_step_22a 14 256 223 729 638 512 479 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  have s_12 := streamSurvCount_false_step_22a 13 512 223 729 319 1024 735 2187 479 729 524 (by decide) rfl rfl rfl rfl rfl rfl
  have z_13 := streamSurvCount_true_step_22a 12 1024 735 729 524 (by decide)
  have s_14 := streamSurvCount_false_step_22a 13 512 479 2187 2051 1024 991 6561 3077 2187 2119 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2, s_3, s_4, z_5, s_6, s_7, s_8, s_9, z_10, s_11, s_12, z_13, s_14]
  rw [s23_64_31_L0, s23_64_31_L1, s23_64_31_L2, s23_64_31_L3, s23_64_31_L4, s23_64_31_L5, s23_64_31_L6, s23_64_31_L7, s23_64_31_L8, s23_64_31_L9]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L0 : streamSurvCount 13 1024 63 2187 137 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L1 : streamSurvCount 13 1024 319 6561 2051 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L2 : streamSurvCount 13 1024 831 2187 1777 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L3 : streamSurvCount 13 1024 191 2187 410 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L4 : streamSurvCount 13 1024 703 6561 4511 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L5 : streamSurvCount 13 1024 447 19683 8612 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_63_L6 : streamSurvCount 13 1024 959 6561 6151 = 3220 := by decide

private theorem s23_128_63 : streamSurvCount 16 128 63 729 364 = 18865 := by
  have s_0 := streamSurvCount_false_step_22a 15 128 63 729 364 256 191 729 182 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 256 63 729 182 512 319 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 13 512 63 729 91 1024 575 2187 137 729 410 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := streamSurvCount_true_step_22a 12 1024 575 729 410 (by decide)
  have s_4 := streamSurvCount_false_step_22a 13 512 319 2187 1367 1024 831 6561 2051 2187 1777 (by decide) rfl rfl rfl rfl rfl rfl
  have s_5 := streamSurvCount_false_step_22a 14 256 191 2187 1640 512 447 2187 820 6561 5741 (by decide) rfl rfl rfl rfl rfl rfl
  have s_6 := streamSurvCount_false_step_22a 13 512 191 2187 820 1024 703 2187 410 6561 4511 (by decide) rfl rfl rfl rfl rfl rfl
  have s_7 := streamSurvCount_false_step_22a 13 512 447 6561 5741 1024 959 19683 8612 6561 6151 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2, z_3, s_4, s_5, s_6, s_7]
  rw [s23_128_63_L0, s23_128_63_L1, s23_128_63_L2, s23_128_63_L3, s23_128_63_L4, s23_128_63_L5, s23_128_63_L6]
  try simp only [Nat.zero_add, Nat.add_zero]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L0 : streamSurvCount 13 1024 127 6561 820 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L1 : streamSurvCount 13 1024 639 19683 12302 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L2 : streamSurvCount 13 1024 383 2187 820 = 1295 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L3 : streamSurvCount 13 1024 895 6561 5741 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L4 : streamSurvCount 13 1024 255 6561 1640 = 3220 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L5 : streamSurvCount 13 1024 767 19683 14762 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L6 : streamSurvCount 13 1024 511 19683 9841 = 5320 := by decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
private theorem s23_128_127_L7 : streamSurvCount 13 1024 1023 59049 59048 = 6897 := by decide

private theorem s23_128_127 : streamSurvCount 16 128 127 2187 2186 = 33812 := by
  have s_0 := streamSurvCount_false_step_22a 15 128 127 2187 2186 256 255 2187 1093 6561 6560 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := streamSurvCount_false_step_22a 14 256 127 2187 1093 512 383 6561 1640 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := streamSurvCount_false_step_22a 13 512 127 6561 1640 1024 639 6561 820 19683 12302 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := streamSurvCount_false_step_22a 13 512 383 2187 1640 1024 895 2187 820 6561 5741 (by decide) rfl rfl rfl rfl rfl rfl
  have s_4 := streamSurvCount_false_step_22a 14 256 255 6561 6560 512 511 6561 3280 19683 19682 (by decide) rfl rfl rfl rfl rfl rfl
  have s_5 := streamSurvCount_false_step_22a 13 512 255 6561 3280 1024 767 6561 1640 19683 14762 (by decide) rfl rfl rfl rfl rfl rfl
  have s_6 := streamSurvCount_false_step_22a 13 512 511 19683 19682 1024 1023 19683 9841 59049 59048 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2, s_3, s_4, s_5, s_6]
  rw [s23_128_127_L0, s23_128_127_L1, s23_128_127_L2, s23_128_127_L3, s23_128_127_L4, s23_128_127_L5, s23_128_127_L6, s23_128_127_L7]
  try simp only [Nat.zero_add, Nat.add_zero]

private theorem streamSurvCount_root_4194304 : streamSurvCount 22 1 0 1 0 = 93222 := by
  have h := streamSurvCount_top_split_22a 15
  rw [s22_64_27, s22_64_59, s22_64_7, s22_64_39, s22_64_15, s22_64_47,
      s22_64_31, s22_128_63, s22_128_127] at h
  exact h

private theorem streamSurvCount_root_8388608 : streamSurvCount 23 1 0 1 0 = 168807 := by
  have h := streamSurvCount_top_split_22a 16
  rw [s23_64_27, s23_64_59, s23_64_7, s23_64_39, s23_64_15, s23_64_47,
      s23_64_31, s23_128_63, s23_128_127] at h
  exact h

/-- Certified `97.78%` (`4,101,082 / 4,194,304`) Stopping-Time Density Theorem Modulo `2^22`:
    the single-pass streaming `DropTree` (`dropsMod4194304`) certifies **`4,101,082`** dropping
    classes (`93,222` survivors), and every integer `4194304 * q + r ≥ 2` with
    `dropsMod4194304 r = true` strictly drops below itself in finite steps. -/
theorem stopping_time_density_mod_4194304 :
    countBelow dropsMod4194304 4194304 = 4101082 ∧
    ∀ q r, 2 ≤ 4194304 * q + r → dropsMod4194304 r = true →
      ∃ k, 1 ≤ iterCollatz k (4194304 * q + r) ∧ iterCollatz k (4194304 * q + r) < 4194304 * q + r := by
  have hsurv : countBelow (fun r => !dropsMod4194304 r) 4194304 = 93222 := by
    have hc := countBelow_not_streamDrops_eq_22a 22 1 0 1 0 (by omega)
    have hfun : (fun q => !streamDrops 22 1 0 1 0 (1 * q + 0)) = (fun r => !dropsMod4194304 r) := by
      funext q
      simp [dropsMod4194304]
    have h222 : (2 : Nat) ^ 22 = 4194304 := rfl
    rw [hfun, h222] at hc
    rw [hc, streamSurvCount_root_4194304]
  have hcomp := countBelow_complement_22a dropsMod4194304 4194304
  have hdrop : countBelow dropsMod4194304 4194304 = 4101082 := by omega
  refine ⟨hdrop, ?_⟩
  intro q r hge hr
  rw [← dropsMod4194304_periodic q r] at hr
  exact streamDrops_sound 22 1 0 1 0 (4194304 * q + r) 0 (4194304 * q + r)
    (by decide) (by decide) hge (by omega) (by simp [iterShortcut]) hr

/-- Certified `97.99%` (`8,219,801 / 8,388,608`) Stopping-Time Density Theorem Modulo `2^23`:
    the single-pass streaming `DropTree` (`dropsMod8388608`) certifies **`8,219,801`** dropping
    classes (`168,807` survivors), and every integer `8388608 * q + r ≥ 2` with
    `dropsMod8388608 r = true` strictly drops below itself in finite steps. -/
theorem stopping_time_density_mod_8388608 :
    countBelow dropsMod8388608 8388608 = 8219801 ∧
    ∀ q r, 2 ≤ 8388608 * q + r → dropsMod8388608 r = true →
      ∃ k, 1 ≤ iterCollatz k (8388608 * q + r) ∧ iterCollatz k (8388608 * q + r) < 8388608 * q + r := by
  have hsurv : countBelow (fun r => !dropsMod8388608 r) 8388608 = 168807 := by
    have hc := countBelow_not_streamDrops_eq_22a 23 1 0 1 0 (by omega)
    have hfun : (fun q => !streamDrops 23 1 0 1 0 (1 * q + 0)) = (fun r => !dropsMod8388608 r) := by
      funext q
      simp [dropsMod8388608]
    have h223 : (2 : Nat) ^ 23 = 8388608 := rfl
    rw [hfun, h223] at hc
    rw [hc, streamSurvCount_root_8388608]
  have hcomp := countBelow_complement_22a dropsMod8388608 8388608
  have hdrop : countBelow dropsMod8388608 8388608 = 8219801 := by omega
  refine ⟨hdrop, ?_⟩
  intro q r hge hr
  rw [← dropsMod8388608_periodic q r] at hr
  exact streamDrops_sound 23 1 0 1 0 (8388608 * q + r) 0 (8388608 * q + r)
    (by decide) (by decide) hge (by omega) (by simp [iterShortcut]) hr

end CollatzLean
