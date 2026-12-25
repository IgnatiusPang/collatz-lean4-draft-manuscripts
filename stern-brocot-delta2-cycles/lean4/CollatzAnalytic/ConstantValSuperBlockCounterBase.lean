/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore

/-!
# Period-2-Collapsing Super-Block Counter & Regime-B Family (`#632` Counter Base)

Defines `superBlockCount` (collapsing `1^u`, `0^r`, and `(10)^M` constant-valuation chains
to zero internal period-2 defects) and proves:
1. `superBlockCount_le_two_mul_altRunCount`: universal domination `≤ 2 * altRunCount`.
2. `regime_b_infinite_family_linear_altRun_const_superBlock`: explicit infinite strict-ballot
   family (`L = 4M`, `altRunCount = 2M`, `superBlockCount = 2`, `∀ M ≥ 1`).
3. `two_mul_countAsc_le_superBlockCount`: ascending-valley (`u ≥ 2`) period-2 defect sandwich.
-/

namespace CollatzAnalytic.ConstantValSuperBlockCounterBase

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore

/-- Period-2-collapsing super-block count on `[0, L)`. Every `1^u`, `0^r`, and `(10)^M`
constant-valuation chain contributes zero internal period-2 defects. -/
def superBlockCount (L : ℕ) (w : ℕ → Bool) : ℕ :=
  if L = 0 then 0 else 1 + ((Finset.range (L - 2)).filter (fun t => w (t + 2) ≠ w t)).card

/-- Universal domination `superBlockCount L w ≤ 2 * altRunCount L w`. -/
theorem superBlockCount_le_two_mul_altRunCount (L : ℕ) (w : ℕ → Bool) :
    superBlockCount L w ≤ 2 * altRunCount L w := by
  unfold superBlockCount altRunCount
  by_cases hL : L = 0
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    set S_def := (Finset.range (L - 2)).filter (fun t => w (t + 2) ≠ w t)
    set S_sw := (Finset.range (L - 1)).filter (fun t => w (t + 1) ≠ w t)
    have hsub : S_def ⊆ S_sw ∪ S_sw.image (fun s => s - 1) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htr, hne⟩
      have hlt : t < L - 2 := Finset.mem_range.mp htr
      by_cases h1 : w (t + 1) ≠ w t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩)
      · push Not at h1
        have h2 : w (t + 2) ≠ w (t + 1) := by rw [h1]; exact hne
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩, by omega⟩)
    have hcard : S_def.card ≤ 2 * S_sw.card := by
      calc S_def.card ≤ (S_sw ∪ S_sw.image (fun s => s - 1)).card := Finset.card_le_card hsub
        _ ≤ S_sw.card + (S_sw.image (fun s => s - 1)).card := Finset.card_union_le _ _
        _ ≤ S_sw.card + S_sw.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * S_sw.card := by omega
    omega

private lemma iterShortcut_ones_eq_step (k u q : ℕ) (hk : k ≤ u) (hq : 1 ≤ q) :
    iterShortcut k (2 ^ u * q - 1) = 2 ^ (u - k) * (3 ^ k * q) - 1 := by
  induction k generalizing u q with
  | zero => simp [iterShortcut]
  | succ k ih =>
      have hu1 : 1 ≤ u := by omega
      have h2 : 2 ^ u * q = 2 * (2 ^ (u - 1) * q) := by
        calc 2 ^ u * q = 2 ^ ((u - 1) + 1) * q := by congr 2; omega
          _ = 2 * (2 ^ (u - 1) * q) := by rw [pow_succ']; ring
      have hp : 1 ≤ 2 ^ (u - 1) * q := Nat.mul_pos Nat.one_le_two_pow hq
      have hst : shortcutStep (2 ^ u * q - 1) = 2 ^ (u - 1) * (3 * q) - 1 := by
        have hne : (2 * (2 ^ (u - 1) * q) - 1) % 2 ≠ 0 := by omega
        simp only [shortcutStep, h2, hne, ↓reduceIte]
        rw [show 2 ^ (u - 1) * (3 * q) = 3 * (2 ^ (u - 1) * q) by ring]; omega
      rw [show k + 1 = 1 + k by omega, iterShortcut_add]
      change iterShortcut k (shortcutStep (2 ^ u * q - 1)) = _
      rw [hst, ih (u - 1) (3 * q) (by omega) (by omega)]
      rw [show u - 1 - k = u - (1 + k) by omega,
        show 3 ^ k * (3 * q) = 3 ^ (1 + k) * q by rw [pow_add, pow_one]; ring]

private lemma iterShortcut_v2_chain_parity (m d : ℕ) :
    ∀ j < m,
      iterShortcut (2 * j) (2 * 4 ^ m * (2 * d + 1) + 1) % 2 = 1 ∧
      iterShortcut (2 * j + 1) (2 * 4 ^ m * (2 * d + 1) + 1) % 2 = 0 := by
  induction m generalizing d with
  | zero => intro _ h; omega
  | succ m ih =>
      have hs0 : shortcutStep (2 * 4 ^ (m + 1) * (2 * d + 1) + 1) =
          3 * 4 ^ (m + 1) * (2 * d + 1) + 2 := by
        set y := 4 ^ (m + 1) * (2 * d + 1)
        have h1 : 2 * 4 ^ (m + 1) * (2 * d + 1) + 1 = 2 * y + 1 := by dsimp only [y]; ring
        have h2 : 3 * 4 ^ (m + 1) * (2 * d + 1) + 2 = 3 * y + 2 := by dsimp only [y]; ring
        rw [h1, h2]
        have hne : (2 * y + 1) % 2 ≠ 0 := by omega
        simp only [shortcutStep, hne, ↓reduceIte]; omega
      have hs1 : shortcutStep (3 * 4 ^ (m + 1) * (2 * d + 1) + 2) =
          2 * 4 ^ m * (2 * (3 * d + 1) + 1) + 1 := by
        have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
        rw [h4]
        set z := 4 ^ m * (2 * d + 1)
        have hev : (3 * (4 * z) + 2) % 2 = 0 := by omega
        have hlhs : 3 * (4 * 4 ^ m) * (2 * d + 1) + 2 = 3 * (4 * z) + 2 := by dsimp only [z]; ring
        have hrhs : 2 * 4 ^ m * (2 * (3 * d + 1) + 1) + 1 = 6 * z + 1 := by dsimp only [z]; ring
        rw [hlhs, hrhs]; simp only [shortcutStep, hev, ↓reduceIte]; omega
      intro j hj
      cases j with
      | zero =>
          constructor
          · set y := 4 ^ (m + 1) * (2 * d + 1)
            have h1 : 2 * 4 ^ (m + 1) * (2 * d + 1) + 1 = 2 * y + 1 := by dsimp only [y]; ring
            change (2 * 4 ^ (m + 1) * (2 * d + 1) + 1) % 2 = 1; rw [h1]; omega
          · change shortcutStep (2 * 4 ^ (m + 1) * (2 * d + 1) + 1) % 2 = 0
            rw [hs0]
            exact Nat.dvd_iff_mod_eq_zero.mp
              ⟨6 * (4 ^ m * (2 * d + 1)) + 1, by rw [pow_succ']; ring⟩
      | succ i =>
          have h2eq : 2 * (i + 1) = 2 + 2 * i := by omega
          have h2eq1 : 2 * (i + 1) + 1 = 2 + (2 * i + 1) := by omega
          have hst2 : iterShortcut 2 (2 * 4 ^ (m + 1) * (2 * d + 1) + 1) =
              2 * 4 ^ m * (2 * (3 * d + 1) + 1) + 1 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, iterShortcut_add]
            change shortcutStep (shortcutStep _) = _; rw [hs0, hs1]
          constructor
          · rw [h2eq, iterShortcut_add, hst2]; exact (ih (3 * d + 1) i (by omega)).1
          · rw [h2eq1, iterShortcut_add, hst2]; exact (ih (3 * d + 1) i (by omega)).2

lemma onesTotal_succ_eq (t : ℕ) (w : ℕ → Bool) :
    onesTotal (t + 1) w = onesTotal t w + if w t = true then 1 else 0 := by
  unfold onesTotal
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem, Nat.add_comm]

/-- **Explicit Infinite Regime-B Strict-Ballot Separation (`∀ M ≥ 1`):**
`x₀(M)` satisfies `IsStrictBallotWord (4M)`, has linear shortcut run count `altRunCount = 2M`,
and yet constant super-block count `superBlockCount = 2`. -/
theorem regime_b_infinite_family_linear_altRun_const_superBlock (M : ℕ) (hM : 1 ≤ M) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (4 * M) (shortcutParityWord x₀) ∧
      altRunCount (4 * M) (shortcutParityWord x₀) = 2 * M ∧
      superBlockCount (4 * M) (shortcutParityWord x₀) = 2 := by
  set mod : ℕ := 2 * 4 ^ M
  have hmod_pos : 0 < mod := by dsimp only [mod]; positivity
  have hcop : Nat.Coprime (3 ^ (2 * M)) mod :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).mul_right
      ((show Nat.Coprime 3 4 by decide).pow _ _)
  let a_inv : ℤ := Nat.gcdA (3 ^ (2 * M)) mod
  have hbez : (3 ^ (2 * M) : ℤ) * a_inv + (mod : ℤ) * Nat.gcdB (3 ^ (2 * M)) mod = 1 := by
    have h := Nat.gcd_eq_gcd_ab (3 ^ (2 * M)) mod
    rw [hcop.gcd_eq_one] at h; simpa [a_inv] using h.symm
  let q_z : ℤ := ((4 ^ M + 1 : ℕ) : ℤ) * a_inv % (mod : ℤ)
  have hq_nn : 0 ≤ q_z := Int.emod_nonneg _ (by exact_mod_cast hmod_pos.ne')
  set q0 : ℕ := q_z.toNat
  set q : ℕ := if q0 = 0 then mod else q0
  have hq_pos : 1 ≤ q := by dsimp only [q]; split_ifs <;> omega
  have hrem_z : ((3 ^ (2 * M) * q : ℕ) : ℤ) % (mod : ℤ) = ((4 ^ M + 1 : ℕ) : ℤ) := by
    have hq_mod : (q : ℤ) % (mod : ℤ) = ((4 ^ M + 1 : ℕ) : ℤ) * a_inv % (mod : ℤ) := by
      dsimp only [q, q0]
      split_ifs with hz
      · rw [Int.emod_self]; exact (show q_z = 0 by omega).symm
      · rw [Int.toNat_of_nonneg hq_nn, Int.emod_emod]
    calc ((3 ^ (2 * M) * q : ℕ) : ℤ) % (mod : ℤ)
        = ((((3 ^ (2 * M) : ℕ) : ℤ) % (mod : ℤ)) * ((q : ℤ) % (mod : ℤ))) % (mod : ℤ) := by
            push_cast; rw [Int.mul_emod]
      _ = ((((3 ^ (2 * M) : ℕ) : ℤ) % (mod : ℤ)) *
            ((((4 ^ M + 1 : ℕ) : ℤ) * a_inv) % (mod : ℤ))) % (mod : ℤ) := by
            rw [hq_mod]
      _ = (((3 ^ (2 * M) : ℕ) : ℤ) * (((4 ^ M + 1 : ℕ) : ℤ) * a_inv)) % (mod : ℤ) := by
            rw [← Int.mul_emod]
      _ = (((4 ^ M + 1 : ℕ) : ℤ) * ((3 ^ (2 * M) : ℤ) * a_inv)) % (mod : ℤ) := by
            congr 1; push_cast; ring
      _ = (((4 ^ M + 1 : ℕ) : ℤ) * (1 - (mod : ℤ) * Nat.gcdB (3 ^ (2 * M)) mod)) % (mod : ℤ) := by
            congr 2; linarith
      _ = ((4 ^ M + 1 : ℕ) : ℤ) % (mod : ℤ) := by
            rw [mul_sub, mul_one,
              show ((4 ^ M + 1 : ℕ) : ℤ) * ((mod : ℤ) * Nat.gcdB (3 ^ (2 * M)) mod) =
                (mod : ℤ) * (((4 ^ M + 1 : ℕ) : ℤ) * Nat.gcdB (3 ^ (2 * M)) mod) by ring,
              Int.sub_mul_emod_self_left]
      _ = ((4 ^ M + 1 : ℕ) : ℤ) := Int.emod_eq_of_lt (by positivity) (by
            have : 2 ≤ 4 ^ M := by
              calc 2 ≤ 4 ^ 1 := by decide
                _ ≤ 4 ^ M := Nat.pow_le_pow_right (by decide) hM
            dsimp only [mod]; exact_mod_cast (by omega : 4 ^ M + 1 < 2 * 4 ^ M))
  have hrem_n : (3 ^ (2 * M) * q) % mod = 4 ^ M + 1 := by exact_mod_cast hrem_z
  set d : ℕ := (3 ^ (2 * M) * q) / mod
  have h3q_eq : 3 ^ (2 * M) * q = 4 ^ M * (2 * d + 1) + 1 := by
    have hdiv := Nat.div_add_mod (3 ^ (2 * M) * q) mod
    rw [hrem_n] at hdiv; dsimp only [mod, d] at hdiv ⊢; linarith
  set x₀ : ℕ := 2 ^ (2 * M + 1) * q - 1
  have h2M_pos : 1 ≤ 2 ^ (2 * M) * q := Nat.mul_pos Nat.one_le_two_pow hq_pos
  have hx0_pos : 1 ≤ x₀ := by
    have h2 : 2 ^ (2 * M + 1) * q = 2 * (2 ^ (2 * M) * q) := by rw [pow_succ']; ring
    dsimp only [x₀]; rw [h2]; omega
  have hx0_odd : x₀ % 2 = 1 := by
    have h2 : 2 ^ (2 * M + 1) * q = 2 * (2 ^ (2 * M) * q) := by rw [pow_succ']; ring
    dsimp only [x₀]; rw [h2]; omega
  have hw_lo : ∀ t < 2 * M, shortcutParityWord x₀ t = true := fun t ht => by
    unfold shortcutParityWord
    rw [show x₀ = 2 ^ (2 * M + 1) * q - 1 from rfl,
      iterShortcut_ones_eq_step t (2 * M + 1) q (by omega) hq_pos]
    have hp : 1 ≤ 2 ^ (2 * M + 1 - t - 1) * (3 ^ t * q) :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (Nat.one_le_pow _ 3 (by decide)) hq_pos)
    have h2e : 2 ^ (2 * M + 1 - t) * (3 ^ t * q) = 2 * (2 ^ (2 * M + 1 - t - 1) * (3 ^ t * q)) := by
      have hexp : 2 ^ (2 * M + 1 - t) = 2 * 2 ^ (2 * M + 1 - t - 1) := by
        calc 2 ^ (2 * M + 1 - t) = 2 ^ ((2 * M + 1 - t - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (2 * M + 1 - t - 1) := pow_succ' 2 _
      rw [hexp]; ring
    rw [h2e]; simp [show (2 * (2 ^ (2 * M + 1 - t - 1) * (3 ^ t * q)) - 1) % 2 = 1 by omega]
  have hmid : iterShortcut (2 * M) x₀ = 2 * 4 ^ M * (2 * d + 1) + 1 := by
    rw [show x₀ = 2 ^ (2 * M + 1) * q - 1 from rfl,
      iterShortcut_ones_eq_step (2 * M) (2 * M + 1) q (by omega) hq_pos,
      show 2 * M + 1 - 2 * M = 1 by omega, pow_one, h3q_eq]
    have hp4 : 1 ≤ 4 ^ M := Nat.one_le_pow _ 4 (by decide)
    have hpos_rhs : 1 ≤ 4 ^ M * (2 * d + 1) := Nat.mul_pos hp4 (by omega)
    linarith [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (4 ^ M * (2 * d + 1) + 1))]
  have hw_hi_alt : ∀ s < 2 * M, shortcutParityWord x₀ (2 * M + s) = (s % 2 == 0) := fun s hs => by
    unfold shortcutParityWord
    by_cases he : s % 2 = 0
    · rw [show s = 2 * (s / 2) by omega, iterShortcut_add, hmid]
      simp [(iterShortcut_v2_chain_parity M d (s / 2) (by omega)).1]
    · rw [show s = 2 * (s / 2) + 1 by omega, iterShortcut_add, hmid]
      simp [(iterShortcut_v2_chain_parity M d (s / 2) (by omega)).2]
  have hbal : IsStrictBallotWord (4 * M) (shortcutParityWord x₀) := by
    have hones_lo : ∀ t ≤ 2 * M, onesTotal t (shortcutParityWord x₀) = t := fun t ht => by
      induction t with
      | zero => rfl
      | succ t ih => rw [onesTotal_succ_eq, ih (by omega), hw_lo t (by omega)]; simp
    have hones_hi : ∀ s ≤ 2 * M, onesTotal (2 * M + s) (shortcutParityWord x₀) = 2 * M + (s + 1) / 2 := by
      intro s hs; induction s with
      | zero => simpa using hones_lo (2 * M) le_rfl
      | succ s ih =>
          rw [show 2 * M + (s + 1) = (2 * M + s) + 1 by omega, onesTotal_succ_eq,
            ih (by omega), hw_hi_alt s (by omega)]
          by_cases he : s % 2 = 0
          · simp [he]; omega
          · simp [he]; omega
    intro t ht1 htL
    by_cases hle : t ≤ 2 * M
    · rw [hones_lo t hle]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    · have hs : t = 2 * M + (t - 2 * M) := by omega
      rw [hs, hones_hi (t - 2 * M) (by omega)]
      set s := t - 2 * M
      have hsplit : 2 ^ (2 * M + s) = 2 ^ (2 * M - (s + 1) / 2) * (2 ^ ((s + 1) / 2) * 2 ^ s) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h3split : 3 ^ (2 * M + (s + 1) / 2) = 3 ^ (2 * M - (s + 1) / 2) * (9 ^ ((s + 1) / 2)) := by
        rw [show 2 * M + (s + 1) / 2 = (2 * M - (s + 1) / 2) + 2 * ((s + 1) / 2) by omega,
          pow_add, pow_mul]; norm_num
      have htail : 2 ^ ((s + 1) / 2) * 2 ^ s ≤ 9 ^ ((s + 1) / 2) := by
        have : 2 ^ ((s + 1) / 2) * 2 ^ s ≤ 2 ^ (3 * ((s + 1) / 2)) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ ((s + 1) / 2) * 2 ^ s ≤ 8 ^ ((s + 1) / 2) := by rwa [pow_mul] at this
          _ ≤ 9 ^ ((s + 1) / 2) := Nat.pow_le_pow_left (by decide) _
      have hhead : 2 ^ (2 * M - (s + 1) / 2) < 3 ^ (2 * M - (s + 1) / 2) :=
        Nat.pow_lt_pow_left (by decide) (by omega)
      rw [hsplit, h3split]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ htail)
        (Nat.mul_lt_mul_of_pos_right hhead (Nat.one_le_pow _ 9 (by decide)))
  have hrc : altRunCount (4 * M) (shortcutParityWord x₀) = 2 * M := by
    unfold altRunCount; rw [ite_eq_right (by omega : 4 * M ≠ 0)]
    have hflt : (Finset.range (4 * M - 1)).filter
        (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) =
        Finset.Ico (2 * M) (4 * M - 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨ht, hne⟩; refine ⟨?_, ht⟩
        by_contra hlt; push Not at hlt
        by_cases hlast : t + 1 = 2 * M
        · rw [hw_lo t hlt, hlast, show 2 * M = 2 * M + 0 by omega, hw_hi_alt 0 (by omega)] at hne
          exact hne rfl
        · rw [hw_lo t hlt, hw_lo (t + 1) (by omega)] at hne; exact hne rfl
      · rintro ⟨hlo, hhi⟩; refine ⟨hhi, ?_⟩
        rw [show t = 2 * M + (t - 2 * M) by omega,
          show 2 * M + (t - 2 * M) + 1 = 2 * M + (t - 2 * M + 1) by omega,
          hw_hi_alt (t - 2 * M) (by omega), hw_hi_alt (t - 2 * M + 1) (by omega)]
        by_cases he : (t - 2 * M) % 2 = 0
        · have he1 : ((t - 2 * M) + 1) % 2 = 1 := by omega
          simp [he, he1]
        · have he1 : ((t - 2 * M) + 1) % 2 = 0 := by omega
          simp [he, he1]
    rw [hflt, Nat.card_Ico]; omega
  have hsbc : superBlockCount (4 * M) (shortcutParityWord x₀) = 2 := by
    unfold superBlockCount; rw [ite_eq_right (by omega : 4 * M ≠ 0)]
    have hflt : (Finset.range (4 * M - 2)).filter
        (fun t => shortcutParityWord x₀ (t + 2) ≠ shortcutParityWord x₀ t) = {2 * M - 1} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hne⟩; by_contra hne_t
        by_cases h1 : t < 2 * M - 1
        · by_cases hlast : t + 2 = 2 * M
          · rw [hw_lo t (by omega), hlast, show 2 * M = 2 * M + 0 by omega,
              hw_hi_alt 0 (by omega)] at hne; exact hne rfl
          · rw [hw_lo t (by omega), hw_lo (t + 2) (by omega)] at hne; exact hne rfl
        · have hge : 2 * M ≤ t := by omega
          rw [show t = 2 * M + (t - 2 * M) by omega,
            show 2 * M + (t - 2 * M) + 2 = 2 * M + (t - 2 * M + 2) by omega,
            hw_hi_alt (t - 2 * M) (by omega), hw_hi_alt (t - 2 * M + 2) (by omega)] at hne
          exact hne (by congr 1; exact (by omega : (t - 2 * M + 2) % 2 = (t - 2 * M) % 2))
      · rintro rfl; refine ⟨by omega, ?_⟩
        rw [hw_lo (2 * M - 1) (by omega),
          show 2 * M - 1 + 2 = 2 * M + 1 by omega, hw_hi_alt 1 (by omega)]
        decide
    rw [hflt, Finset.card_singleton]
  exact ⟨x₀, hx0_pos, hx0_odd, hbal, hrc, hsbc⟩

/-- Count of ascending (`u ≥ 2`) valleys in `Finset.range n`. -/
def countAsc (x₀ n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => 2 ≤ orbitRunU x₀ j)).card

/-- **Exact Ascending-Valley Period-2 Defect Sandwich (`0` Axioms).** -/
theorem two_mul_countAsc_le_superBlockCount {x₀ L k : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hL : 4 ≤ L) (htime : valleyTime x₀ k ≤ L) :
    2 * countAsc x₀ k ≤ superBlockCount L (shortcutParityWord x₀) + 1 ∧
    2 * countAsc x₀ (k + 1) ≤ superBlockCount L (shortcutParityWord x₀) + 3 := by
  set w := shortcutParityWord x₀
  set S_def := (Finset.range (L - 2)).filter (fun t => w (t + 2) ≠ w t)
  have hmono_t : ∀ i j : ℕ, i ≤ j → valleyTime x₀ i ≤ valleyTime x₀ j := by
    intro i j hij; induction hij with
    | refl => rfl
    | @step m _ ih =>
        have hvt : valleyTime x₀ (m + 1) = valleyTime x₀ m + orbitRunU x₀ m + orbitRunR x₀ m := rfl
        have : valleyTime x₀ m ≤ valleyTime x₀ (m + 1) := by rw [hvt]; omega
        exact ih.trans this
  set asc := (Finset.range k).filter (fun j => 2 ≤ orbitRunU x₀ j)
  let t_out : ℕ → ℕ := fun n => valleyTime x₀ n + orbitRunU x₀ n - 2
  let t_in : ℕ → ℕ := fun n => valleyTime x₀ n - 1
  have hout_mem : ∀ n ∈ asc, t_out n ∈ S_def ∧ w (t_out n) = true := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnr, hu2⟩
    have hlt : n < k := Finset.mem_range.mp hnr
    have hr1 : 1 ≤ orbitRunR x₀ n := (valleyState_spec hx₀_pos hx₀_odd n).2.2.2.2.2.1
    have htm1 : valleyTime x₀ (n + 1) ≤ L := (hmono_t (n + 1) k (by omega)).trans htime
    have hvt : valleyTime x₀ (n + 1) = valleyTime x₀ n + orbitRunU x₀ n + orbitRunR x₀ n := rfl
    have ⟨h1, h0⟩ := valley_interval_parity hx₀_pos hx₀_odd n
    have hwt : w (t_out n) = true := by
      have hh := h1 (orbitRunU x₀ n - 2) (by omega)
      rwa [show valleyTime x₀ n + (orbitRunU x₀ n - 2) = t_out n by dsimp only [t_out]; omega] at hh
    have hwf : w (t_out n + 2) = false := by
      have hh := h0 0 (by omega)
      rwa [show valleyTime x₀ n + orbitRunU x₀ n + 0 = t_out n + 2 by dsimp only [t_out]; omega] at hh
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [t_out]; omega), ?_⟩, hwt⟩
    rw [hwt, hwf]; decide
  have hin_mem : ∀ n ∈ asc.erase 0, t_in n ∈ S_def ∧ w (t_in n) = false := by
    intro n hn
    have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hn) with ⟨hnr, hu2⟩
    have hlt : n < k := Finset.mem_range.mp hnr
    have hr_n : 1 ≤ orbitRunR x₀ n := (valleyState_spec hx₀_pos hx₀_odd n).2.2.2.2.2.1
    have htm_n1 : valleyTime x₀ (n + 1) ≤ L := (hmono_t (n + 1) k (by omega)).trans htime
    have hvt_n1 : valleyTime x₀ (n + 1) = valleyTime x₀ n + orbitRunU x₀ n + orbitRunR x₀ n := rfl
    have hr_p : 1 ≤ orbitRunR x₀ (n - 1) := (valleyState_spec hx₀_pos hx₀_odd (n - 1)).2.2.2.2.2.1
    have hvt : valleyTime x₀ n = valleyTime x₀ (n - 1) + orbitRunU x₀ (n - 1) + orbitRunR x₀ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rfl
    have ⟨_, h0p⟩ := valley_interval_parity hx₀_pos hx₀_odd (n - 1)
    have ⟨h1n, _⟩ := valley_interval_parity hx₀_pos hx₀_odd n
    have hwf : w (t_in n) = false := by
      have hh := h0p (orbitRunR x₀ (n - 1) - 1) (by omega)
      rwa [show valleyTime x₀ (n - 1) + orbitRunU x₀ (n - 1) + (orbitRunR x₀ (n - 1) - 1) =
          t_in n by dsimp only [t_in]; omega] at hh
    have hwt : w (t_in n + 2) = true := by
      have hh := h1n 1 (by omega)
      rwa [show valleyTime x₀ n + 1 = t_in n + 2 by dsimp only [t_in]; omega] at hh
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [t_in]; omega), ?_⟩, hwf⟩
    rw [hwf, hwt]; decide
  have hdisj : Disjoint (asc.image t_out) ((asc.erase 0).image t_in) := by
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases Finset.mem_image.mp ht1 with ⟨n1, hn1, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨n2, hn2, heq⟩
    have h1 := (hout_mem n1 hn1).2
    have h2 := (hin_mem n2 hn2).2
    rw [← heq] at h1; rw [h1] at h2; cases h2
  have hout_inj : Set.InjOn t_out (asc : Set ℕ) := by
    intro a ha b hb heq; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := valleyState_spec hx₀_pos hx₀_odd a
      have : valleyTime x₀ (a + 1) = valleyTime x₀ a + orbitRunU x₀ a + orbitRunR x₀ a := rfl
      have := hmono_t (a + 1) b (by omega); have := (Finset.mem_filter.mp hb).2
      dsimp only [t_out] at heq; omega
    · have := valleyState_spec hx₀_pos hx₀_odd b
      have : valleyTime x₀ (b + 1) = valleyTime x₀ b + orbitRunU x₀ b + orbitRunR x₀ b := rfl
      have := hmono_t (b + 1) a (by omega); have := (Finset.mem_filter.mp ha).2
      dsimp only [t_out] at heq; omega
  have hin_inj : Set.InjOn t_in ((asc.erase 0) : Set ℕ) := by
    intro a ha b hb heq; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := valleyState_spec hx₀_pos hx₀_odd a
      have : valleyTime x₀ (a + 1) = valleyTime x₀ a + orbitRunU x₀ a + orbitRunR x₀ a := rfl
      have := hmono_t (a + 1) b (by omega); dsimp only [t_in] at heq; omega
    · have := valleyState_spec hx₀_pos hx₀_odd b
      have : valleyTime x₀ (b + 1) = valleyTime x₀ b + orbitRunU x₀ b + orbitRunR x₀ b := rfl
      have := hmono_t (b + 1) a (by omega); dsimp only [t_in] at heq; omega
  have hcard_sum : asc.card + (asc.erase 0).card ≤ S_def.card := by
    calc asc.card + (asc.erase 0).card
        = (asc.image t_out).card + ((asc.erase 0).image t_in).card := by
            rw [Finset.card_image_of_injOn hout_inj, Finset.card_image_of_injOn hin_inj]
      _ = (asc.image t_out ∪ (asc.erase 0).image t_in).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S_def.card := Finset.card_le_card (Finset.union_subset
            (fun t ht => by rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩; exact (hout_mem n hn).1)
            (fun t ht => by rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩; exact (hin_mem n hn).1))
  have herase_le : asc.card ≤ (asc.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ asc
    · rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have hsbc_eq : superBlockCount L w = 1 + S_def.card := by
    unfold superBlockCount; rw [ite_eq_right (by omega : L ≠ 0)]
  have hstep1 : countAsc x₀ (k + 1) ≤ countAsc x₀ k + 1 := by
    unfold countAsc; rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  exact ⟨by change 2 * asc.card ≤ _; omega, by change countAsc x₀ (k + 1) ≤ asc.card + 1 at hstep1; omega⟩

end

end CollatzAnalytic.ConstantValSuperBlockCounterBase

/- APAF Bioinformatics | ConstantValSuperBlockCounterBase.lean | Approved | 2026-12-24 -/
