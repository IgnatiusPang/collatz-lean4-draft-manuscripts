/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core

/-!
# `h_min = 2` `(110)^M` Glide-Epoch Counter & `111`-Free Separation (`SB #761` File 1A)

Defines `h2GlideAscCount` (counting maximal `11`-starts not immediately preceded by an
isolated `110` block, collapsing every `(110)^M` chain alongside every `u = 1` glide
`1 0^(v-1)` simultaneously) and proves unconditionally (`0` axioms):

1. `gammaH2_bounds`: `(8 / 5 : ℝ) < gammaH2 < 2`, `0 < Real.log gammaH2 < 1` for
   `gammaH2 = (2 / 3) * (log 3 / log 2)^2`.
2. `h2GlideAscCount_domination_chain`:
   `h2GlideAscCount L w ≤ ascRunCount L w ≤ superBlockCount L w ≤ 2 * altRunCount L w`.
3. `regime_b_111free_infinite_family_linear_ascRun_const_h2Glide`: explicit `111`-free
   (`u_max = 2`) infinite strict-ballot family `(110)^(11M) (10 100)^M` (`L = 38M`, `∀ M ≥ 1`)
   with `ascRunCount = 11 * M` and `h2GlideAscCount = 1`.
4. `foil1a_neg1_at_five_h2Glide_const`: on `3x - 1` at `x₀ = 5`, the periodic `(110)^∞` orbit
   satisfies `IsStrictBallotWord L` (`∀ L ≥ 1`) and `h2GlideAscCount L ≤ 1` (`ascRunCount = M`).
5. `countH2Epoch_le_h2GlideAscCount_add_one`: valley-level epoch injection into `h2GlideAscCount`.
6. `u2r1_chain_bounds` & `time_from_h2Epoch_bound_upto_k`: exact `8 * (v_{n+1} + 5) = 9 * (v_n + 5)`
   telescoping, `8^M ∣ (v_a + 5)`, and backward-telescoping valley-time bound with base `gammaH2`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
-/

namespace CollatzAnalytic.H2GlideEpochSeparationBase

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase
open CollatzAnalytic.ConstantValSuperBlockContractionBase
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core

/-! ## 1. Macro-Epoch Counter, Growth Base `gammaH2`, & Domination Chain -/

/-- Maximal `11`-start at position `t` in `w`. -/
def is11StartAt (w : ℕ → Bool) (t : ℕ) : Prop :=
  w t = true ∧ w (t + 1) = true ∧ (t = 0 ∨ w (t - 1) = false)

/-- Position `t` is immediately preceded by an isolated `110` block. -/
def isPrevIsolated110At (w : ℕ → Bool) (t : ℕ) : Prop :=
  3 ≤ t ∧ (t = 3 ∨ w (t - 4) = false) ∧
    w (t - 3) = true ∧ w (t - 2) = true ∧ w (t - 1) = false

/-- Count of maximal `11`-starts on `[0, L)` not preceded by an isolated `110` block. -/
def h2GlideAscCount (L : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range (L - 1)).filter (fun t =>
    is11StartAt w t ∧ ¬ isPrevIsolated110At w t)).card

/-- Unconditional macro-epoch growth base `gammaH2 = (2 / 3) * (log₂ 3)^2`. -/
noncomputable def gammaH2 : ℝ :=
  (2 / 3 : ℝ) * (Real.log 3 / Real.log 2) ^ 2

lemma gammaH2_bounds :
    (8 / 5 : ℝ) < gammaH2 ∧ gammaH2 < 2 ∧
      0 < Real.log gammaH2 ∧ Real.log gammaH2 < 1 := by
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  have hlo : (8 / 5 : ℝ) < gammaH2 := by unfold gammaH2; nlinarith
  have hhi : gammaH2 < 2 := by unfold gammaH2; nlinarith
  have hlog_pos : 0 < Real.log gammaH2 := Real.log_pos (by linarith)
  have hlog_lt1 : Real.log gammaH2 < 1 :=
    lt_of_lt_of_le (Real.log_lt_log (by linarith) hhi) (by linarith [Real.log_two_lt_d9])
  exact ⟨hlo, hhi, hlog_pos, hlog_lt1⟩

/-- Universal domination chain `h2GlideAscCount ≤ ascRunCount ≤ superBlockCount ≤ 2 * altRunCount`. -/
theorem h2GlideAscCount_domination_chain (L : ℕ) (w : ℕ → Bool) :
    h2GlideAscCount L w ≤ ascRunCount L w ∧
      ascRunCount L w ≤ superBlockCount L w ∧
      superBlockCount L w ≤ 2 * altRunCount L w := by
  have h1 : h2GlideAscCount L w ≤ ascRunCount L w := by
    unfold h2GlideAscCount ascRunCount
    exact Finset.card_le_card (fun t ht => by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.1⟩)
  exact ⟨h1, ascRunCount_le_superBlockCount L w⟩

/-! ## 2. Exact `u = 2, r = 1` `(110)` Step Algebra & Infinite `111`-Free Witness -/

private lemma block_110_chain_spec : ∀ (k q : ℕ), 1 ≤ q →
    iterShortcut (3 * k) (2 * 8 ^ k * q - 5) = 2 * 9 ^ k * q - 5 ∧
    (∀ j < k,
      shortcutParityWord (2 * 8 ^ k * q - 5) (3 * j) = true ∧
      shortcutParityWord (2 * 8 ^ k * q - 5) (3 * j + 1) = true ∧
      shortcutParityWord (2 * 8 ^ k * q - 5) (3 * j + 2) = false) := by
  intro k
  induction k with
  | zero => intro q _; simp [iterShortcut]
  | succ k ih =>
      intro q hq
      have h8 : 1 ≤ 8 ^ k * q := Nat.mul_pos (by positivity) hq
      set t := 8 ^ k * q
      have h0_eq : 2 * 8 ^ (k + 1) * q - 5 = 16 * t - 5 := by
        dsimp [t]; rw [pow_succ']; ring_nf
      have hs0 : shortcutStep (16 * t - 5) = 24 * t - 7 := by
        simp only [shortcutStep, show (16 * t - 5) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      have hs1 : shortcutStep (24 * t - 7) = 36 * t - 10 := by
        simp only [shortcutStep, show (24 * t - 7) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      have hs2 : shortcutStep (36 * t - 10) = 18 * t - 5 := by
        simp only [shortcutStep, show (36 * t - 10) % 2 = 0 by omega, ↓reduceIte]; omega
      have hnext_eq : 18 * t - 5 = 2 * 8 ^ k * (9 * q) - 5 := by dsimp [t]; ring
      have h3 : iterShortcut 3 (2 * 8 ^ (k + 1) * q - 5) = 2 * 8 ^ k * (9 * q) - 5 := by
        rw [h0_eq, show (3 : ℕ) = 1 + (1 + 1) from rfl, iterShortcut_add, iterShortcut_add]
        change shortcutStep (shortcutStep (shortcutStep (16 * t - 5))) = _
        rw [hs0, hs1, hs2, hnext_eq]
      obtain ⟨hih_end, hih_par⟩ := ih (9 * q) (by omega)
      refine ⟨?_, ?_⟩
      · rw [show 3 * (k + 1) = 3 + 3 * k by omega, iterShortcut_add, h3, hih_end]
        congr 1; rw [pow_succ']; ring
      · intro j hj
        cases j with
        | zero =>
            unfold shortcutParityWord
            have h0 : iterShortcut 0 (16 * t - 5) = 16 * t - 5 := rfl
            have h1 : iterShortcut 1 (16 * t - 5) = 24 * t - 7 := hs0
            have h2 : iterShortcut 2 (16 * t - 5) = 36 * t - 10 := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, iterShortcut_add]
              change shortcutStep (iterShortcut 1 (16 * t - 5)) = _; rw [h1]; exact hs1
            simp only [mul_zero, zero_add, h0_eq, h0, h1, h2]
            simp [show (16 * t - 5) % 2 = 1 by omega,
                  show (24 * t - 7) % 2 = 1 by omega,
                  show (36 * t - 10) % 2 = 0 by omega]
        | succ i =>
            have hsh : ∀ a : ℕ, shortcutParityWord (2 * 8 ^ (k + 1) * q - 5) (3 + a) =
                shortcutParityWord (2 * 8 ^ k * (9 * q) - 5) a := fun a => by
              unfold shortcutParityWord; rw [iterShortcut_add, h3]
            have hi := hih_par i (by omega)
            refine ⟨by rw [show 3 * (i + 1) = 3 + 3 * i by omega, hsh]; exact hi.1,
                    by rw [show 3 * (i + 1) + 1 = 3 + (3 * i + 1) by omega, hsh]; exact hi.2.1,
                    by rw [show 3 * (i + 1) + 2 = 3 + (3 * i + 2) by omega, hsh]; exact hi.2.2⟩

private lemma exists_seed_110_10100 (M : ℕ) (hM : 1 ≤ M) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      (∀ t < 33 * M, shortcutParityWord x₀ t = (t % 3 != 2)) ∧
      (∀ t, 33 * M ≤ t → t < 38 * M →
        shortcutParityWord x₀ t = ((t - 33 * M) % 5 == 0 || (t - 33 * M) % 5 == 2)) := by
  set mod : ℕ := 32 ^ M
  have hmod_ge32 : 32 ≤ mod := by
    calc 32 = 32 ^ 1 := by norm_num
      _ ≤ 32 ^ M := Nat.pow_le_pow_right (by decide) hM
  set A : ℕ := 23 * 9 ^ (11 * M)
  have hcop : Nat.Coprime A mod :=
    Nat.Coprime.mul_left ((show Nat.Coprime 23 32 by decide).pow_right M)
      (((show Nat.Coprime 9 32 by decide).pow_left (11 * M)).pow_right M)
  have hinv : (A : ℤ) * Nat.gcdA A mod + (mod : ℤ) * Nat.gcdB A mod = 1 := by
    have h := Nat.gcd_eq_gcd_ab A mod; rw [hcop.gcd_eq_one] at h; simpa using h.symm
  set q_z : ℤ := (61 * Nat.gcdA A mod) % (mod : ℤ)
  have hq_nn : 0 ≤ q_z := Int.emod_nonneg _ (by omega)
  set q : ℕ := q_z.toNat + mod
  have hq1 : 1 ≤ q := by omega
  have hqz_eq : (q : ℤ) = q_z + (mod : ℤ) := by
    dsimp [q]; rw [Int.toNat_of_nonneg hq_nn]
  set x₀ : ℕ := 2 * 8 ^ (11 * M) * q - 5
  have hx0_ge : 5 ≤ 8 ^ (11 * M) * q := by
    have : 1 ≤ 8 ^ (11 * M) := Nat.one_le_pow _ 8 (by decide)
    nlinarith
  have hx0_pos : 1 ≤ x₀ := by
    have : 2 * 8 ^ (11 * M) * q = 2 * (8 ^ (11 * M) * q) := by ring
    dsimp [x₀]; omega
  have hx0_odd : x₀ % 2 = 1 := by
    have : 2 * 8 ^ (11 * M) * q = 2 * (8 ^ (11 * M) * q) := by ring
    dsimp [x₀]; omega
  obtain ⟨hend1, hpar1⟩ := block_110_chain_spec (11 * M) q hq1
  set r : ℕ := 2 * 9 ^ (11 * M) * q - 5
  have hr_mod : (23 * r) % (32 ^ M) = 7 % (32 ^ M) := by
    have h9q : 5 ≤ 2 * 9 ^ (11 * M) * q := by
      have : 1 ≤ 9 ^ (11 * M) := Nat.one_le_pow _ 9 (by decide)
      nlinarith
    have hr_cast : ((23 * r : ℕ) : ℤ) = 2 * ((A : ℤ) * (q : ℤ)) - 115 := by
      dsimp [r, A]; rw [Nat.cast_sub h9q]; push_cast; ring
    have hAq_mod : ((A : ℤ) * (q : ℤ)) % (mod : ℤ) = 61 % (mod : ℤ) := by
      calc ((A : ℤ) * (q : ℤ)) % (mod : ℤ)
          = ((A : ℤ) * (q_z + (mod : ℤ))) % (mod : ℤ) := by rw [hqz_eq]
        _ = ((A : ℤ) * q_z + (mod : ℤ) * (A : ℤ)) % (mod : ℤ) := by ring_nf
        _ = ((A : ℤ) * ((61 * Nat.gcdA A mod) % (mod : ℤ))) % (mod : ℤ) := by
            rw [Int.add_mul_emod_self_left]
        _ = (61 * ((A : ℤ) * Nat.gcdA A mod)) % (mod : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; ring_nf
        _ = (61 * (1 - (mod : ℤ) * Nat.gcdB A mod)) % (mod : ℤ) := by
            congr 2; linarith
        _ = 61 % (mod : ℤ) := by
            rw [mul_sub, mul_one,
              show 61 * ((mod : ℤ) * Nat.gcdB A mod) = (mod : ℤ) * (61 * Nat.gcdB A mod) by ring,
              Int.sub_mul_emod_self_left]
    have hr_zmod : ((23 * r : ℕ) : ℤ) % (mod : ℤ) = 7 := by
      rw [hr_cast, Int.sub_emod, Int.mul_emod, hAq_mod, ← Int.mul_emod, ← Int.sub_emod]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    have h1 : (23 * r) % mod = 7 := by exact_mod_cast hr_zmod
    have h2 : 7 % mod = 7 := Nat.mod_eq_of_lt (by omega)
    change (23 * r) % mod = 7 % mod; omega
  have hpar2 := block_10100_chain_parity M r hr_mod
  have hsh : ∀ a : ℕ, shortcutParityWord x₀ (33 * M + a) = shortcutParityWord r a := fun a => by
    dsimp [x₀, r]; unfold shortcutParityWord
    rw [show 33 * M = 3 * (11 * M) by omega, iterShortcut_add, hend1]
  have hbit1 : ∀ t < 33 * M, shortcutParityWord x₀ t = (t % 3 != 2) := fun t ht => by
    have hj := hpar1 (t / 3) (by omega)
    have hdiv : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
    have hm := Nat.mod_lt t (by decide : 0 < 3)
    by_cases h0 : t % 3 = 0
    · rw [show t = 3 * (t / 3) by omega]; simpa [h0] using hj.1
    · by_cases h1 : t % 3 = 1
      · rw [show t = 3 * (t / 3) + 1 by omega]; simpa [h1] using hj.2.1
      · have h2 : t % 3 = 2 := by omega
        rw [show t = 3 * (t / 3) + 2 by omega]; simpa [h2] using hj.2.2
  have hbit2 : ∀ t, 33 * M ≤ t → t < 38 * M →
      shortcutParityWord x₀ t = ((t - 33 * M) % 5 == 0 || (t - 33 * M) % 5 == 2) := fun t hlo hhi => by
    set d := t - 33 * M
    have ht_eq : t = 33 * M + d := by omega
    rw [ht_eq, hsh]
    have hj := hpar2 (d / 5) (by omega)
    have hdiv : 5 * (d / 5) + d % 5 = d := Nat.div_add_mod d 5
    have hm := Nat.mod_lt d (by decide : 0 < 5)
    by_cases h0 : d % 5 = 0
    · rw [show d = 5 * (d / 5) by omega]; simpa [h0] using hj.1
    · by_cases h1 : d % 5 = 1
      · rw [show d = 5 * (d / 5) + 1 by omega]; simpa [h1] using hj.2.1
      · by_cases h2 : d % 5 = 2
        · rw [show d = 5 * (d / 5) + 2 by omega]; simpa [h2] using hj.2.2.1
        · by_cases h3 : d % 5 = 3
          · rw [show d = 5 * (d / 5) + 3 by omega]; simpa [h3] using hj.2.2.2.1
          · have h4 : d % 5 = 4 := by omega
            rw [show d = 5 * (d / 5) + 4 by omega]; simpa [h4] using hj.2.2.2.2
  exact ⟨x₀, hx0_pos, hx0_odd, hbit1, hbit2⟩

private lemma word_110_10100_properties {M : ℕ} (hM : 1 ≤ M) {w : ℕ → Bool}
    (hbit1 : ∀ t < 33 * M, w t = (t % 3 != 2))
    (hbit2 : ∀ t, 33 * M ≤ t → t < 38 * M →
      w t = ((t - 33 * M) % 5 == 0 || (t - 33 * M) % 5 == 2)) :
    IsStrictBallotWord (38 * M) w ∧
      (∀ t : ℕ, t + 2 < 38 * M → ¬ (w t = true ∧ w (t + 1) = true ∧ w (t + 2) = true)) ∧
      ascRunCount (38 * M) w = 11 * M ∧
      h2GlideAscCount (38 * M) w = 1 := by
  have hones_1 : ∀ t ≤ 33 * M, onesTotal t w = 2 * (t / 3) + min (t % 3) 2 := by
    intro t ht; induction t with
    | zero => simp [onesTotal]
    | succ t ih =>
        rw [onesTotal_succ_eq, ih (by omega), hbit1 t (by omega)]
        have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases this with hm | hm | hm <;> simp [hm] <;> omega
  have hones_2 : ∀ d ≤ 5 * M, onesTotal (33 * M + d) w =
      22 * M + (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) := by
    intro d hd; induction d with
    | zero =>
        simp only [add_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte, mul_zero]
        have := hones_1 (33 * M) le_rfl
        have hd3 : 33 * M / 3 = 11 * M := by omega
        have hm3 : 33 * M % 3 = 0 := by omega
        rw [this, hd3, hm3]; omega
    | succ d ih =>
        rw [show 33 * M + (d + 1) = (33 * M + d) + 1 by omega, onesTotal_succ_eq, ih (by omega),
          hbit2 (33 * M + d) (by omega) (by omega), Nat.add_sub_cancel_left]
        rcases (by omega : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with hm | hm | hm | hm | hm
        · have h1 : (d + 1) % 5 = 1 := by omega
          have hq : (d + 1) / 5 = d / 5 := by omega
          simp [hm, h1, hq]; omega
        · have h1 : (d + 1) % 5 = 2 := by omega
          have hq : (d + 1) / 5 = d / 5 := by omega
          simp [hm, h1, hq]
        · have h1 : (d + 1) % 5 = 3 := by omega
          have hq : (d + 1) / 5 = d / 5 := by omega
          simp [hm, h1, hq]; omega
        · have h1 : (d + 1) % 5 = 4 := by omega
          have hq : (d + 1) / 5 = d / 5 := by omega
          simp [hm, h1, hq]
        · have h1 : (d + 1) % 5 = 0 := by omega
          have hq : (d + 1) / 5 = d / 5 + 1 := by omega
          simp [hm, h1, hq]; omega
  have hbal : IsStrictBallotWord (38 * M) w := by
    intro t ht1 ht2
    by_cases hle : t ≤ 33 * M
    · have ho := hones_1 t hle
      have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      have hdecomp : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      rw [ho]
      conv_lhs => rw [hdecomp]
      rw [show 2 ^ (3 * (t / 3) + t % 3) = 8 ^ (t / 3) * 2 ^ (t % 3) by rw [pow_add, pow_mul]; norm_num,
        show 3 ^ (2 * (t / 3) + min (t % 3) 2) = 9 ^ (t / 3) * 3 ^ (min (t % 3) 2) by rw [pow_add, pow_mul]; norm_num]
      rcases hm with r | r | r
      · simp [r]; exact Nat.pow_lt_pow_left (by decide) (by omega)
      · simp [r]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by decide) _))
          (Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity))
      · simp [r]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_left (by decide) _))
          (Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity))
    · set d := t - 33 * M
      have ht_eq : t = 33 * M + d := by omega
      rw [ht_eq, hones_2 d (by omega)]
      have hstep1 : 2 ^ (33 * M) * 32 ^ M < 3 ^ (22 * M) * 3 ^ (2 * M) := by
        rw [show 32 ^ M = 2 ^ (5 * M) by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul],
          ← pow_add, ← pow_add, show 33 * M + 5 * M = 38 * M by omega,
          show 22 * M + 2 * M = 24 * M by omega, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left (by norm_num : 2 ^ 38 < 3 ^ 24) (by omega)
      have hrem : 2 ^ d * 3 ^ (2 * M) ≤
          32 ^ M * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) := by
        have hd_split : d = 5 * (d / 5) + d % 5 := (Nat.div_add_mod d 5).symm
        have hq_le : d / 5 ≤ M := by omega
        set k := M - d / 5
        have hM_eq : M = d / 5 + k := by omega
        conv_lhs => rw [hd_split]
        rw [hM_eq,
          show 2 ^ (5 * (d / 5) + d % 5) = 32 ^ (d / 5) * 2 ^ (d % 5) by rw [pow_add, pow_mul]; norm_num,
          show 32 ^ (d / 5 + k) = 32 ^ (d / 5) * 32 ^ k by rw [pow_add],
          show 2 * (d / 5 + k) = 2 * (d / 5) + 2 * k by omega,
          show 3 ^ (2 * (d / 5) + 2 * k) = 3 ^ (2 * (d / 5)) * 9 ^ k by
            rw [pow_add, show 3 ^ (2 * k) = 9 ^ k by rw [pow_mul]; norm_num],
          show 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) =
            3 ^ (2 * (d / 5)) * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2) by rw [pow_add]]
        have hcancel : 2 ^ (d % 5) * 9 ^ k ≤
            32 ^ k * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2) := by
          by_cases h0 : d % 5 = 0
          · simp [h0]; exact Nat.pow_le_pow_left (by decide) k
          · have hk1 : 1 ≤ k := by omega
            have hbase : 2 ^ (d % 5) * 9 ≤
                32 * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2) := by
              rcases (by omega : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with r | r | r | r <;> simp [r]
            have hpow : 9 ^ (k - 1) ≤ 32 ^ (k - 1) := Nat.pow_le_pow_left (by decide) (k - 1)
            calc 2 ^ (d % 5) * 9 ^ k
                = (2 ^ (d % 5) * 9) * 9 ^ (k - 1) := by
                    rw [show 9 ^ k = 9 * 9 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk1]]; ring
              _ ≤ (32 * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) * 32 ^ (k - 1) :=
                    Nat.mul_le_mul hbase hpow
              _ = 32 ^ k * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2) := by
                    have h32 : 32 * 32 ^ (k - 1) = 32 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
                    calc (32 * 3 ^ _) * 32 ^ (k - 1) = (32 * 32 ^ (k - 1)) * 3 ^ _ := by ring
                      _ = 32 ^ k * 3 ^ _ := by rw [h32]
        calc (32 ^ (d / 5) * 2 ^ (d % 5)) * (3 ^ (2 * (d / 5)) * 9 ^ k)
            = (32 ^ (d / 5) * 3 ^ (2 * (d / 5))) * (2 ^ (d % 5) * 9 ^ k) := by ring
          _ ≤ (32 ^ (d / 5) * 3 ^ (2 * (d / 5))) *
                (32 ^ k * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) :=
              Nat.mul_le_mul_left _ hcancel
          _ = (32 ^ (d / 5) * 32 ^ k) *
                (3 ^ (2 * (d / 5)) * 3 ^ (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) := by ring
      rw [pow_add, pow_add]
      have hcomb : 2 ^ (33 * M) * 32 ^ M * 2 ^ d <
          3 ^ (22 * M) * 32 ^ M * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) := by
        calc 2 ^ (33 * M) * 32 ^ M * 2 ^ d
            < 3 ^ (22 * M) * 3 ^ (2 * M) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hstep1 (by positivity)
          _ = 3 ^ (22 * M) * (2 ^ d * 3 ^ (2 * M)) := by ring
          _ ≤ 3 ^ (22 * M) * (32 ^ M * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2))) :=
              Nat.mul_le_mul_left _ hrem
          _ = _ := by ring
      have hcomb' : 32 ^ M * (2 ^ (33 * M) * 2 ^ d) <
          32 ^ M * (3 ^ (22 * M) * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2))) := by
        calc 32 ^ M * (2 ^ (33 * M) * 2 ^ d) = 2 ^ (33 * M) * 32 ^ M * 2 ^ d := by ring
          _ < 3 ^ (22 * M) * 32 ^ M * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2)) := hcomb
          _ = 32 ^ M * (3 ^ (22 * M) * 3 ^ (2 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else 2))) := by ring
      exact Nat.lt_of_mul_lt_mul_left hcomb'
  have h111_free : ∀ t : ℕ, t + 2 < 38 * M → ¬ (w t = true ∧ w (t + 1) = true ∧ w (t + 2) = true) := by
    intro t ht ⟨a0, a1, a2⟩
    by_cases h1 : t + 2 < 33 * M
    · rw [hbit1 t (by omega)] at a0; rw [hbit1 (t + 1) (by omega)] at a1; rw [hbit1 (t + 2) h1] at a2
      simp at a0 a1 a2; omega
    · by_cases h2 : 33 * M ≤ t
      · rw [hbit2 t h2 (by omega)] at a0; rw [hbit2 (t + 1) (by omega) (by omega)] at a1
        rw [hbit2 (t + 2) (by omega) ht] at a2
        simp at a0 a1 a2; omega
      · by_cases h3 : t = 33 * M - 1
        · rw [hbit1 t (by omega)] at a0; simp [show t % 3 = 2 by omega] at a0
        · have ht_eq : t = 33 * M - 2 := by omega
          rw [hbit1 (t + 1) (by omega)] at a1; simp [show (t + 1) % 3 = 2 by omega] at a1
  have h11_set : (Finset.range (38 * M - 1)).filter (fun t => is11StartAt w t) =
      (Finset.range (11 * M)).image (fun j => 3 * j) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ht, ht0, ht1, _⟩
      by_cases h1 : t + 1 < 33 * M
      · rw [hbit1 t (by omega)] at ht0; rw [hbit1 (t + 1) h1] at ht1
        simp at ht0 ht1
        exact ⟨t / 3, Finset.mem_range.mpr (by omega), by omega⟩
      · by_cases h2 : 33 * M ≤ t
        · rw [hbit2 t h2 (by omega)] at ht0; rw [hbit2 (t + 1) (by omega) (by omega)] at ht1
          simp at ht0 ht1; omega
        · have ht_eq : t = 33 * M - 1 := by omega
          rw [hbit1 t (by omega)] at ht0; simp [show t % 3 = 2 by omega] at ht0
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hbit1 (3 * j) (by omega)]; simp
      · rw [hbit1 (3 * j + 1) (by omega)]; simp
      · by_cases h0 : j = 0
        · left; omega
        · right; rw [hbit1 (3 * j - 1) (by omega)]; simp [show (3 * j - 1) % 3 = 2 by omega]
  have hasc : ascRunCount (38 * M) w = 11 * M := by
    unfold ascRunCount
    have heq : (Finset.range (38 * M - 1)).filter (fun t => w t = true ∧ w (t + 1) = true ∧ (t = 0 ∨ w (t - 1) = false)) =
        (Finset.range (11 * M)).image (fun j => 3 * j) := by
      ext t; rw [← h11_set, Finset.mem_filter, Finset.mem_filter]; rfl
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hh2_set : (Finset.range (38 * M - 1)).filter (fun t => is11StartAt w t ∧ ¬ isPrevIsolated110At w t) = {0} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hst, hnot⟩
      have hmem : t ∈ (Finset.range (11 * M)).image (fun j => 3 * j) := by
        rw [← h11_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hst⟩
      rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      by_cases h0 : j = 0
      · omega
      · exfalso; apply hnot
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · by_cases h1 : j = 1
          · left; omega
          · right; rw [hbit1 (3 * j - 4) (by omega)]; simp [show (3 * j - 4) % 3 = 2 by omega]
        · rw [hbit1 (3 * j - 3) (by omega)]; simp [show (3 * j - 3) % 3 = 0 by omega]
        · rw [hbit1 (3 * j - 2) (by omega)]; simp [show (3 * j - 2) % 3 = 1 by omega]
        · rw [hbit1 (3 * j - 1) (by omega)]; simp [show (3 * j - 1) % 3 = 2 by omega]
    · rintro rfl
      refine ⟨by omega, ⟨?_, ?_, Or.inl rfl⟩, fun h => by have := h.1; omega⟩
      · rw [hbit1 0 (by omega)]; simp
      · rw [hbit1 1 (by omega)]; simp
  have hh2 : h2GlideAscCount (38 * M) w = 1 := by
    unfold h2GlideAscCount; rw [hh2_set, Finset.card_singleton]
  exact ⟨hbal, h111_free, hasc, hh2⟩

/-- **Explicit `111`-Free (`u_max = 2`) Infinite Regime-B Separation Family (`∀ M ≥ 1`):**
Constructs odd `x₀(M)` emitting `(110)^(11M) (10 100)^M` (`L = 38M`), satisfying
`IsStrictBallotWord`, `111`-freeness, `ascRunCount = 11 * M`, and `h2GlideAscCount = 1`. -/
theorem regime_b_111free_infinite_family_linear_ascRun_const_h2Glide (M : ℕ) (hM : 1 ≤ M) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (38 * M) (shortcutParityWord x₀) ∧
      (∀ t : ℕ, t + 2 < 38 * M →
        ¬ (shortcutParityWord x₀ t = true ∧ shortcutParityWord x₀ (t + 1) = true ∧
           shortcutParityWord x₀ (t + 2) = true)) ∧
      ascRunCount (38 * M) (shortcutParityWord x₀) = 11 * M ∧
      h2GlideAscCount (38 * M) (shortcutParityWord x₀) = 1 := by
  obtain ⟨x₀, hx0_pos, hx0_odd, hbit1, hbit2⟩ := exists_seed_110_10100 M hM
  obtain ⟨hbal, h111, hasc, hh2⟩ := word_110_10100_properties hM hbit1 hbit2
  exact ⟨x₀, hx0_pos, hx0_odd, hbal, h111, hasc, hh2⟩

/-! ## 3. `Foil 1a` Separation on `3x - 1 @ x₀ = 5` -/

/-- Shortcut map for `Foil 1a` (`3x - 1`). -/
def shortcutNeg1 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- Iterated `3x - 1` shortcut map. -/
def iterShortcutNeg1 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => iterShortcutNeg1 k (shortcutNeg1 x)

/-- Parity word emitted by `3x - 1` shortcut iteration. -/
def shortcutParityWordNeg1 (x₀ : ℕ) (k : ℕ) : Bool := (iterShortcutNeg1 k x₀ % 2 == 1)

/-- **`Foil 1a`: On `3x - 1 @ x₀ = 5`, `(110)^∞` is strict-ballot with `h2GlideAscCount ≤ 1`.** -/
theorem foil1a_neg1_at_five_h2Glide_const :
    (∀ k : ℕ, shortcutParityWordNeg1 5 k = (k % 3 != 2)) ∧
    (∀ L : ℕ, 1 ≤ L → IsStrictBallotWord L (shortcutParityWordNeg1 5)) ∧
    (∀ L : ℕ, h2GlideAscCount L (shortcutParityWordNeg1 5) ≤ 1) ∧
    (∀ M : ℕ, 1 ≤ M → ascRunCount (3 * M) (shortcutParityWordNeg1 5) = M) := by
  have hcyc : ∀ k : ℕ, iterShortcutNeg1 k 5 = match k % 3 with | 0 => 5 | 1 => 7 | _ => 10 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        have hstep : ∀ n x, iterShortcutNeg1 (n + 1) x = shortcutNeg1 (iterShortcutNeg1 n x) := fun n => by
          induction n with
          | zero => intro _; rfl
          | succ n ihn => intro x; exact ihn (shortcutNeg1 x)
        rw [hstep, ih]
        have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with r | r | r
        · rw [show (k + 1) % 3 = 1 by omega, r]; norm_num [shortcutNeg1]
        · rw [show (k + 1) % 3 = 2 by omega, r]; norm_num [shortcutNeg1]
        · rw [show (k + 1) % 3 = 0 by omega, r]; norm_num [shortcutNeg1]
  have hpar : ∀ k : ℕ, shortcutParityWordNeg1 5 k = (k % 3 != 2) := fun k => by
    unfold shortcutParityWordNeg1; rw [hcyc]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with r | r | r <;> simp [r]
  have hones : ∀ t : ℕ, onesTotal t (shortcutParityWordNeg1 5) = 2 * (t / 3) + min (t % 3) 2 := fun t => by
    induction t with
    | zero => simp [onesTotal]
    | succ t ih =>
        rw [onesTotal_succ_eq, ih, hpar t]
        have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases this with r | r | r <;> simp [r] <;> omega
  have hbal : ∀ L : ℕ, 1 ≤ L → IsStrictBallotWord L (shortcutParityWordNeg1 5) := fun L _ t ht1 _ => by
    rw [hones t]
    conv_lhs => rw [show t = 3 * (t / 3) + t % 3 from (Nat.div_add_mod t 3).symm]
    rw [show 2 ^ (3 * (t / 3) + t % 3) = 8 ^ (t / 3) * 2 ^ (t % 3) by rw [pow_add, pow_mul]; norm_num,
      show 3 ^ (2 * (t / 3) + min (t % 3) 2) = 9 ^ (t / 3) * 3 ^ (min (t % 3) 2) by rw [pow_add, pow_mul]; norm_num]
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with r | r | r
    · simp [r]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    · simp [r]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by decide) _))
        (Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity))
    · simp [r]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_left (by decide) _))
        (Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity))
  have hh2 : ∀ L : ℕ, h2GlideAscCount L (shortcutParityWordNeg1 5) ≤ 1 := fun L => by
    unfold h2GlideAscCount
    have hsub : (Finset.range (L - 1)).filter (fun t =>
        is11StartAt (shortcutParityWordNeg1 5) t ∧ ¬ isPrevIsolated110At (shortcutParityWordNeg1 5) t) ⊆ {0} := by
      intro t ht; rcases Finset.mem_filter.mp ht with ⟨_, ⟨h0, h1, _⟩, hnot⟩
      rw [hpar t] at h0; rw [hpar (t + 1)] at h1; simp at h0 h1
      rw [Finset.mem_singleton]; by_contra hne
      apply hnot
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · by_cases h3 : t = 3
        · left; exact h3
        · right; rw [hpar]; simp [show (t - 4) % 3 = 2 by omega]
      · rw [hpar]; simp [show (t - 3) % 3 = 0 by omega]
      · rw [hpar]; simp [show (t - 2) % 3 = 1 by omega]
      · rw [hpar]; simp [show (t - 1) % 3 = 2 by omega]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hasc : ∀ M : ℕ, 1 ≤ M → ascRunCount (3 * M) (shortcutParityWordNeg1 5) = M := fun M hM => by
    unfold ascRunCount
    have hset : (Finset.range (3 * M - 1)).filter (fun t =>
        shortcutParityWordNeg1 5 t = true ∧ shortcutParityWordNeg1 5 (t + 1) = true ∧
          (t = 0 ∨ shortcutParityWordNeg1 5 (t - 1) = false)) =
        (Finset.range M).image (fun j => 3 * j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ht, h0, h1, _⟩
        rw [hpar] at h0 h1; simp at h0 h1
        exact ⟨t / 3, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨by omega, by rw [hpar]; simp, by rw [hpar]; simp, ?_⟩
        by_cases h0 : j = 0
        · left; omega
        · right; rw [hpar]; simp [show (3 * j - 1) % 3 = 2 by omega]
    rw [hset, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  exact ⟨hpar, hbal, hh2, hasc⟩


end

end CollatzAnalytic.H2GlideEpochSeparationBase

/- APAF Bioinformatics | H2GlideEpochSeparationBase.lean | Approved | 2026-12-30 -/
