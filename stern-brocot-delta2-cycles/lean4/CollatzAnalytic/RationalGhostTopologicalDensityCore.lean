/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RationalGhostShellAccumulationCore
import CollatzAnalytic.GarnerTerrasStoppingTimeCore

/-!
# `[0, 1]` Topological Density & Linear-Weight Evacuation of `2`-Adic Rational Ghost Shells (`#572`)

Resolves the global spatial distribution and linear-weight evacuation of `nonEmptyTranslatedShells B`
at critical linear horizon `L = 21 * B` (`#566`, `#568`, `#569`, `#570`):

1. **Universal Even-Step Defect Duality & Single-Zero-Run Exact Formula:**
   For every horizon `L : ℕ` and parity word `w : ℕ → Bool`, defining `zeroWordC L w` via
   `zeroWordC 0 w = 0` and `zeroWordC (L + 1) w = if w L then 3 * zeroWordC L w else zeroWordC L w + 2 ^ L`
   yields the exact subtraction-free balance identity
   `wordC L w + 2 ^ L = 3 ^ onesTotal L w + zeroWordC L w`.
   On the single-zero-run family `singleZeroRunWord u r k = decide (k < u ∨ u + r ≤ k)`,
   `onesTotal (u + r + b) w = u + b`, `zeroWordC (u + r + b) w + 2 ^ u * 3 ^ b = 2 ^ (u + r) * 3 ^ b`,
   and `2 ^ (u + r) < 3 ^ u` suffices for strict ballot membership at every length `u + r + b`.
2. **Kronecker Density Across `[0, 1]` (Measure-Zero vs. Topological-Density Dichotomy):**
   By Dirichlet pigeonhole on `Real.log (3 / 2) / Real.log 2`, the ratios `(2 ^ r - 1) * (2 / 3) ^ u`
   with `2 ^ (u + r) < 3 ^ u` are dense in `(0, 1)`. Lifting via Euler-totient horizons
   `B = k * Nat.totient D` proves that `nonEmptyTranslatedShells B / 2 ^ (20 * B)` is topologically
   dense across EVERY open subinterval `(α, β) ⊂ [0, 1]` despite `#566`'s `< 2 ^ (-B / 20)` measure
   decay.
3. **Uniform Linear-Weight (`m ≤ 11 * B`) Periodic Ghost Evacuation (`∀ B ≥ 2`):**
   Every periodic supercritical rational ghost with odd-step count `onesTotal S w ≤ 11 * B`
   evacuates `[0, 2 ^ (B + 1))` (hence target shell `k = 1`, `[2 ^ B, 2 ^ (B + 1))`).
4. **Bottom-Shell (`k = 0` vs. `k = 1`) Cascade Equivalence & `3x - 1` Bottom-Shell Separation:**
   Because `[0, 32)` holds zero `3x + 1` witnesses for `B ≥ 3` (`#569`), emptying shell `k = 1`
   for all `B ≥ 5` is equivalent to emptying both shells `k = 0` and `k = 1` for all `B ≥ 5`,
   whereas `[0, 2 ^ B)` permanently retains `≥ 3` witnesses `{1, 5, 17}` for `3x - 1`.
-/

namespace CollatzAnalytic.RationalGhostTopologicalDensityCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.RationalGhostShellAccumulationCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore

/-! ## 1. Universal Even-Step Defect Duality & Single-Zero-Run Family -/

/-- Dual `0`-step weighted carry sum accumulating `2 ^ k * 3 ^ (onesAfter k)` on even steps
(`w k = false`). -/
def zeroWordC : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | L + 1, w => if w L then 3 * zeroWordC L w else zeroWordC L w + 2 ^ L

/-- Universal subtraction-free even-step defect identity:
`wordC L w + 2 ^ L = 3 ^ onesTotal L w + zeroWordC L w`. -/
theorem wordC_add_two_pow_eq_three_pow_add_zeroWordC :
    ∀ (L : ℕ) (w : ℕ → Bool), wordC L w + 2 ^ L = 3 ^ onesTotal L w + zeroWordC L w
  | 0, w => by simp [wordC, onesTotal, zeroWordC]
  | L + 1, w => by
      have ih := wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
      rw [wordC_succ, onesTotal_succ, zeroWordC]
      cases hw : w L
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [pow_succ]; linarith
      · simp only [↓reduceIte]
        rw [pow_succ, pow_succ]; linarith

/-- Parametric single-zero-run family `1 ^ u 0 ^ r 1 ^ b`: false on `[u, u + r)` and true elsewhere. -/
def singleZeroRunWord (u r : ℕ) (k : ℕ) : Bool :=
  decide (k < u ∨ u + r ≤ k)

private lemma singleZeroRun_prefix_eval (u r : ℕ) :
    ∀ t : ℕ, t ≤ u →
      onesTotal t (singleZeroRunWord u r) = t ∧ zeroWordC t (singleZeroRunWord u r) = 0
  | 0, _ => by simp [onesTotal, zeroWordC]
  | t + 1, ht => by
      have ih := singleZeroRun_prefix_eval u r t (by omega)
      have hwt : singleZeroRunWord u r t = true := by
        simp [singleZeroRunWord]; omega
      rw [onesTotal_succ, zeroWordC, hwt]
      simp only [↓reduceIte, ih.1, ih.2, mul_zero, and_self]

private lemma singleZeroRun_mid_eval (u r : ℕ) :
    ∀ s : ℕ, s ≤ r →
      onesTotal (u + s) (singleZeroRunWord u r) = u ∧
        zeroWordC (u + s) (singleZeroRunWord u r) + 2 ^ u = 2 ^ (u + s)
  | 0, _ => by
      have hp := singleZeroRun_prefix_eval u r u le_rfl
      simp [hp.1, hp.2]
  | s + 1, hs => by
      have ih := singleZeroRun_mid_eval u r s (by omega)
      have hwf : singleZeroRunWord u r (u + s) = false := by
        simp [singleZeroRunWord]; omega
      rw [show u + (s + 1) = u + s + 1 by ring, onesTotal_succ, zeroWordC, hwf]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih.1, true_and]
      rw [pow_succ]; linarith

/-- Closed-form `onesTotal`, `zeroWordC`, and strict-ballot invariance for `1 ^ u 0 ^ r 1 ^ b`. -/
theorem singleZeroRunWord_eval_and_strictBallot (u r b : ℕ) :
    onesTotal (u + r + b) (singleZeroRunWord u r) = u + b ∧
      zeroWordC (u + r + b) (singleZeroRunWord u r) + 2 ^ u * 3 ^ b = 2 ^ (u + r) * 3 ^ b ∧
      (1 ≤ u → 1 ≤ r → 2 ^ (u + r) < 3 ^ u →
        IsStrictBallotWord (u + r + b) (singleZeroRunWord u r)) := by
  have hmain : ∀ c : ℕ,
      onesTotal (u + r + c) (singleZeroRunWord u r) = u + c ∧
        zeroWordC (u + r + c) (singleZeroRunWord u r) + 2 ^ u * 3 ^ c = 2 ^ (u + r) * 3 ^ c := by
    intro c
    induction c with
    | zero =>
        have hm := singleZeroRun_mid_eval u r r le_rfl
        simpa using hm
    | succ c ih =>
        have hwt : singleZeroRunWord u r (u + r + c) = true := by
          simp [singleZeroRunWord]
        rw [show u + r + (c + 1) = (u + r + c) + 1 by ring, onesTotal_succ, zeroWordC, hwt]
        simp only [↓reduceIte, ih.1]
        refine ⟨by ring, ?_⟩
        rw [pow_succ]
        linarith
  obtain ⟨ho, hz⟩ := hmain b
  refine ⟨ho, hz, fun hu _hr hball t ht1 _htL => ?_⟩
  by_cases htu : t ≤ u
  · rw [(singleZeroRun_prefix_eval u r t htu).1]
    exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  · by_cases htm : t ≤ u + r
    · have hts : t = u + (t - u) := by omega
      rw [hts, (singleZeroRun_mid_eval u r (t - u) (by omega)).1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : t - u ≤ r |> fun h => u + (t - u) ≤ u + r)) hball
    · have htc : t = u + r + (t - (u + r)) := by omega
      have hmid : onesTotal (u + r + (t - (u + r))) (singleZeroRunWord u r) = u + (t - (u + r)) :=
        (hmain (t - (u + r))).1
      rw [htc, hmid, pow_add 2 (u + r), pow_add 3 u]
      have hc_le : 2 ^ (t - (u + r)) ≤ 3 ^ (t - (u + r)) :=
        Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
      exact Nat.mul_lt_mul_of_lt_of_le hball hc_le (pow_pos (by decide) (t - (u + r)))

/-! ## 2. Kronecker Density of `(2 ^ r - 1) * (2 / 3) ^ u` in `(0, 1)` -/

private lemma three_pow_ne_two_pow {d k : ℕ} (hd : 1 ≤ d) : 3 ^ d ≠ 2 ^ k := by
  intro heq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  · have h3 : 3 ^ d % 2 = 1 := three_pow_mod_two d
    have h2 : 2 ^ k % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega

private lemma log_three_halves_div_log_two_mem :
    1 / 2 < Real.log (3 / 2) / Real.log 2 ∧ Real.log (3 / 2) / Real.log 2 < 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_pow : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hhi_pow : (3 / 2 : ℝ) < 2 := by norm_num
  have hlo := Real.log_lt_log (by norm_num) hlo_pow
  have hhi := Real.log_lt_log (by norm_num) hhi_pow
  rw [Real.log_pow] at hlo
  push_cast at hlo
  exact ⟨(lt_div_iff₀ hl2).mpr (by linarith), (div_lt_one hl2).mpr hhi⟩

private lemma int_combo_log_three_halves_ne_zero {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    (d : ℝ) * (Real.log (3 / 2) / Real.log 2) - (m : ℝ) ≠ 0 := by
  intro heq
  let θ := Real.log (3 / 2) / Real.log 2
  have hθ_pos : 0 < θ := lt_trans (by norm_num) log_three_halves_div_log_two_mem.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
    have : (m : ℝ) = (d : ℝ) * θ := by linarith
    rw [this]; exact mul_pos hd_pos hθ_pos
  have hm_pos_int : (0 : ℤ) < m := by exact_mod_cast hm_pos_real
  let k : ℕ := m.toNat
  have hk_eq : (k : ℝ) = (m : ℝ) := by
    have : (k : ℤ) = m := Int.toNat_of_nonneg hm_pos_int.le
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : (d : ℝ) * Real.log (3 / 2) = (k : ℝ) * Real.log 2 := by
    have hmul : (d : ℝ) * (Real.log (3 / 2) / Real.log 2) = (k : ℝ) := by linarith
    have h1 := congrArg (· * Real.log 2) hmul
    rw [mul_assoc, div_mul_cancel₀ _ hl2.ne'] at h1
    exact h1
  have hexp := congrArg Real.exp hlog_eq
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hpow32 : ((3 : ℝ) / 2) ^ d = (3 : ℝ) ^ d / (2 : ℝ) ^ d := by rw [div_pow]
  rw [hpow32, div_eq_iff (by positivity)] at hexp
  have hnat_eq : (3 : ℝ) ^ d = (2 : ℝ) ^ (k + d) := by
    rw [pow_add]; linarith
  have hnat : 3 ^ d = 2 ^ (k + d) := by exact_mod_cast hnat_eq
  exact three_pow_ne_two_pow hd hnat

private lemma kronecker_step_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ m : ℤ, 1 ≤ d ∧
      (d : ℝ) * (Real.log (3 / 2) / Real.log 2) - (m : ℝ) ≠ 0 ∧
      |(d : ℝ) * (Real.log (3 / 2) / Real.log 2) - (m : ℝ)| < ε := by
  let θ := Real.log (3 / 2) / Real.log 2
  obtain ⟨N₀, hN0⟩ := exists_nat_gt (1 / ε)
  let N := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hinv_lt : 1 / (N : ℝ) < ε := by
    have hgt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N₀)
    have h1 := mul_lt_mul_of_pos_right hgt hε
    rw [div_mul_cancel₀ _ hε.ne'] at h1
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  let g : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract (((k.1 + 1 : ℕ) : ℝ) * θ)), by
      refine Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _)) |>.mpr ?_
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (((k.1 + 1 : ℕ) : ℝ) * θ)) hN_pos⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have build_diff : ∀ {a b : Fin (N + 1)}, a.1 < b.1 → g a = g b →
      ∃ d : ℕ, ∃ m : ℤ, 1 ≤ d ∧ (d : ℝ) * θ - (m : ℝ) ≠ 0 ∧ |(d : ℝ) * θ - (m : ℝ)| < ε := by
    intro a b hab hgab
    let s₁ := a.1 + 1
    let s₂ := b.1 + 1
    have hs : s₁ < s₂ := Nat.add_lt_add_right hab 1
    let q := (g a).1
    have hq1 : (q : ℝ) ≤ (N : ℝ) * Int.fract ((s₁ : ℝ) * θ) ∧
        (N : ℝ) * Int.fract ((s₁ : ℝ) * θ) < (q : ℝ) + 1 := by
      have hnon : 0 ≤ (N : ℝ) * Int.fract ((s₁ : ℝ) * θ) :=
        mul_nonneg hN_pos.le (Int.fract_nonneg _)
      exact ⟨Nat.floor_le hnon, Nat.lt_floor_add_one _⟩
    have hq2 : (q : ℝ) ≤ (N : ℝ) * Int.fract ((s₂ : ℝ) * θ) ∧
        (N : ℝ) * Int.fract ((s₂ : ℝ) * θ) < (q : ℝ) + 1 := by
      have hqb : (g b).1 = q := congrArg Fin.val hgab.symm
      have hnon : 0 ≤ (N : ℝ) * Int.fract ((s₂ : ℝ) * θ) :=
        mul_nonneg hN_pos.le (Int.fract_nonneg _)
      exact ⟨hqb ▸ Nat.floor_le hnon, hqb ▸ Nat.lt_floor_add_one _⟩
    have hN_abs : |(N : ℝ) * (Int.fract ((s₂ : ℝ) * θ) - Int.fract ((s₁ : ℝ) * θ))| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith
    have habs_fract : |Int.fract ((s₂ : ℝ) * θ) - Int.fract ((s₁ : ℝ) * θ)| < 1 / (N : ℝ) := by
      rw [abs_mul, abs_of_pos hN_pos] at hN_abs
      exact (lt_div_iff₀' hN_pos).mpr hN_abs
    let d := s₂ - s₁
    let m : ℤ := ⌊(s₂ : ℝ) * θ⌋ - ⌊(s₁ : ℝ) * θ⌋
    have hd1 : 1 ≤ d := by omega
    have heq_diff : Int.fract ((s₂ : ℝ) * θ) - Int.fract ((s₁ : ℝ) * θ) = (d : ℝ) * θ - (m : ℝ) := by
      have hd_r : (d : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := by exact_mod_cast Nat.cast_sub hs.le
      have hm_r : (m : ℝ) = (⌊(s₂ : ℝ) * θ⌋ : ℝ) - (⌊(s₁ : ℝ) * θ⌋ : ℝ) := by exact_mod_cast rfl
      rw [Int.fract, Int.fract, hd_r, hm_r]
      ring
    refine ⟨d, m, hd1, int_combo_log_three_halves_ne_zero hd1 m, ?_⟩
    rw [← heq_diff]
    exact habs_fract.trans hinv_lt
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heqi | hgt
  · exact build_diff hlt heq
  · exact absurd (Fin.ext heqi) hij
  · exact build_diff hgt heq.symm

private lemma nat_floor_succ_mul_gap {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    a < ((Nat.floor (a / δ) + 1 : ℕ) : ℝ) * δ ∧
      ((Nat.floor (a / δ) + 1 : ℕ) : ℝ) * δ ≤ a + δ := by
  have hnon : 0 ≤ a / δ := div_nonneg ha hδ.le
  have hlo : (Nat.floor (a / δ) : ℝ) ≤ a / δ := Nat.floor_le hnon
  have hhi : a / δ < (Nat.floor (a / δ) : ℝ) + 1 := Nat.lt_floor_add_one (a / δ)
  have ht : ((Nat.floor (a / δ) + 1 : ℕ) : ℝ) = (Nat.floor (a / δ) : ℝ) + 1 := by push_cast; rfl
  have h1 := mul_lt_mul_of_pos_right (ht ▸ hhi) hδ
  have h2 := mul_le_mul_of_nonneg_right hlo hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at h1 h2
  exact ⟨h1, by rw [ht, add_mul, one_mul]; linarith⟩

lemma kronecker_approx_interval (U₀ : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∃ u r : ℕ, max 2 U₀ ≤ u ∧ 1 ≤ r ∧
      A < (u : ℝ) * (Real.log (3 / 2) / Real.log 2) - (r : ℝ) ∧
      (u : ℝ) * (Real.log (3 / 2) / Real.log 2) - (r : ℝ) < B := by
  let θ := Real.log (3 / 2) / Real.log 2
  have hθ_pos : 0 < θ := lt_trans (by norm_num) log_three_halves_div_log_two_mem.1
  obtain ⟨d, m, hd1, hne, hsmall⟩ := kronecker_step_exists (by linarith : 0 < (B - A) / 2)
  let Δ : ℝ := (d : ℝ) * θ - (m : ℝ)
  let u₀ := max (max 2 U₀) (Nat.ceil (B / θ) + 1)
  have hu0_ge : max 2 U₀ ≤ u₀ := le_max_left _ _
  have hu0_θ : B < (u₀ : ℝ) * θ := by
    have hlt_n : B / θ < (u₀ : ℝ) := by
      have h1 : (Nat.ceil (B / θ) : ℝ) + 1 ≤ (u₀ : ℝ) := by exact_mod_cast le_max_right (max 2 U₀) _
      linarith [Nat.le_ceil (B / θ)]
    have hm := mul_lt_mul_of_pos_right hlt_n hθ_pos
    rwa [div_mul_cancel₀ _ hθ_pos.ne'] at hm
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let δ := -Δ
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt : δ < (B - A) / 2 := by dsimp [δ]; linarith [(abs_lt.mp hsmall).1]
    have hm_pos_z : 1 ≤ m := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hm_r : 0 < (m : ℝ) := by linarith [mul_pos hd_pos hθ_pos]
      have hmz : (0 : ℤ) < m := Int.cast_pos.mp hm_r
      omega
    let x₀ := (u₀ : ℝ) * θ
    let t := Nat.floor ((x₀ - B) / δ) + 1
    obtain ⟨ht_gt, ht_ub⟩ := nat_floor_succ_mul_gap (by dsimp [x₀]; linarith : 0 ≤ x₀ - B) hδ_pos
    let u := u₀ + t * d
    let r := t * m.toNat
    have hx_eq : (u : ℝ) * θ - (r : ℝ) = x₀ - (t : ℝ) * δ := by
      have hm_r : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      dsimp [u, r, x₀, δ, Δ]; push_cast; rw [hm_r]; ring
    exact ⟨u, r, le_trans hu0_ge (Nat.le_add_right _ _),
      Nat.mul_pos (Nat.succ_pos _) (by omega : 0 < m.toNat), by rw [hx_eq]; linarith, by rw [hx_eq]; linarith⟩
  · have hΔ_pos : 0 < Δ := hpos
    have hΔ_lt : Δ < (B - A) / 2 := (abs_lt.mp hsmall).2
    let r₀ := Nat.ceil ((u₀ : ℝ) * θ)
    let x₀ := (u₀ : ℝ) * θ - (r₀ : ℝ)
    have hx0_le : x₀ ≤ 0 := by dsimp [x₀]; linarith [Nat.le_ceil ((u₀ : ℝ) * θ)]
    let t := Nat.floor ((A - x₀) / Δ) + 1
    obtain ⟨ht_gt, ht_ub⟩ := nat_floor_succ_mul_gap (by linarith : 0 ≤ A - x₀) hΔ_pos
    let u := u₀ + t * d
    let r_z : ℤ := (r₀ : ℤ) + (t : ℤ) * m
    have hx_eq : (u : ℝ) * θ - (r_z : ℝ) = x₀ + (t : ℝ) * Δ := by dsimp [u, r_z, x₀, Δ]; push_cast; ring
    have hu_ge_u0 : (u₀ : ℝ) * θ ≤ (u : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right u₀ (t * d)) hθ_pos.le
    have hrz_pos : 1 ≤ r_z := by
      have h1 : (0 : ℝ) < (r_z : ℝ) := by linarith
      exact Int.lt_iff_add_one_le.mp (by exact_mod_cast h1)
    have hr_eq : ((r_z.toNat : ℕ) : ℝ) = (r_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨u, r_z.toNat, le_trans hu0_ge (Nat.le_add_right _ _), by omega,
      by rw [hr_eq, hx_eq]; linarith, by rw [hr_eq, hx_eq]; linarith⟩

private lemma kronecker_singleZeroRun_limit_dense {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ u r : ℕ, 2 ≤ u ∧ 1 ≤ r ∧ 2 ^ (u + r) < 3 ^ u ∧
      a < ((2 ^ r - 1 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ u ∧
      ((2 ^ r - 1 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ u < b := by
  have h23_lt1 : (2 : ℝ) / 3 < 1 := by norm_num
  have htend : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h23_lt1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨U₀, hU0⟩ := htend ((b - a) / 4) (by linarith)
  let mid := (a + b) / 2
  have hmid_pos : 0 < mid := by dsimp [mid]; linarith
  have hmid_lt_b : mid < b := by dsimp [mid]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := -Real.log b / Real.log 2
  let B := -Real.log mid / Real.log 2
  have hA_pos : 0 < A := div_pos (by linarith [Real.log_neg (lt_trans ha hab) hb]) hl2
  have hAB : A < B := div_lt_div_of_pos_right (by linarith [Real.log_lt_log hmid_pos hmid_lt_b]) hl2
  obtain ⟨u, r, hu_ge, hr1, hlo, hhi⟩ := kronecker_approx_interval U₀ hA_pos hAB
  have hu2 : 2 ≤ u := le_trans (le_max_left 2 U₀) hu_ge
  have hu_U0 : U₀ ≤ u := le_trans (le_max_right 2 U₀) hu_ge
  have h23_u_lt : ((2 : ℝ) / 3) ^ u < (b - a) / 4 := by
    have hd := hU0 u hu_U0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hlog_mid : Real.log mid < (r : ℝ) * Real.log 2 - (u : ℝ) * Real.log (3 / 2) := by
    have h1 := mul_lt_mul_of_pos_right hhi hl2
    have h2 : ((u : ℝ) * (Real.log (3 / 2) / Real.log 2) - (r : ℝ)) * Real.log 2 =
        (u : ℝ) * Real.log (3 / 2) - (r : ℝ) * Real.log 2 := by
      field_simp [hl2.ne']
    have h3 : B * Real.log 2 = -Real.log mid := by dsimp [B]; field_simp [hl2.ne']
    linarith
  have hlog_b : (r : ℝ) * Real.log 2 - (u : ℝ) * Real.log (3 / 2) < Real.log b := by
    have h1 := mul_lt_mul_of_pos_right hlo hl2
    have h2 : ((u : ℝ) * (Real.log (3 / 2) / Real.log 2) - (r : ℝ)) * Real.log 2 =
        (u : ℝ) * Real.log (3 / 2) - (r : ℝ) * Real.log 2 := by
      field_simp [hl2.ne']
    have h3 : A * Real.log 2 = -Real.log b := by dsimp [A]; field_simp [hl2.ne']
    linarith
  have hexp_eq : Real.exp ((r : ℝ) * Real.log 2 - (u : ℝ) * Real.log (3 / 2)) =
      (2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num), div_eq_mul_inv, ← inv_pow, show ((3 / 2 : ℝ)⁻¹) = 2 / 3 by norm_num]
  have hpow_lo : mid < (2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u := by
    rw [← hexp_eq, ← Real.exp_log hmid_pos]
    exact Real.exp_lt_exp.mpr hlog_mid
  have hpow_hi : (2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u < b := by
    rw [← hexp_eq, ← Real.exp_log (lt_trans ha hab)]
    exact Real.exp_lt_exp.mpr hlog_b
  have hball_nat : 2 ^ (u + r) < 3 ^ u := by
    have hlt1 : (2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u < 1 := hpow_hi.trans hb
    have hmul : (2 : ℝ) ^ (u + r) < (3 : ℝ) ^ u := by
      have h3u_pos : (0 : ℝ) < (3 : ℝ) ^ u := by positivity
      have hrew : (2 : ℝ) ^ (u + r) = ((2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u) * (3 : ℝ) ^ u := by
        rw [pow_add, div_pow]; field_simp
      rw [hrew]; nlinarith
    exact_mod_cast hmul
  have hcast_r : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r - 1 := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.cast_sub h1]; push_cast; rfl
  refine ⟨u, r, hu2, hr1, hball_nat, ?_, ?_⟩
  · rw [hcast_r, sub_mul, one_mul]
    dsimp [mid] at hpow_lo
    linarith
  · rw [hcast_r, sub_mul, one_mul]
    linarith [(by positivity : (0 : ℝ) < ((2 : ℝ) / 3) ^ u)]

/-! ## 3. `[0, 1]` Topological Density of `nonEmptyTranslatedShells B / 2 ^ (20 * B)` -/

private lemma real_div_bounds_of_shell_ineqs {D Z k_B M : ℕ} {α β : ℝ}
    (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hupper_nat : D * k_B < Z * M)
    (hlower_nat : Z * M < D * (k_B + 2))
    (hlo_eps : α < (Z : ℝ) / (D : ℝ) - 2 / (M : ℝ))
    (hhi_eps : (Z : ℝ) / (D : ℝ) < β) :
    α < (k_B : ℝ) / (M : ℝ) ∧ (k_B : ℝ) / (M : ℝ) < β := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hu_r : (D : ℝ) * (k_B : ℝ) < (Z : ℝ) * (M : ℝ) := by exact_mod_cast hupper_nat
  have hl_r : (Z : ℝ) * (M : ℝ) < (D : ℝ) * ((k_B : ℝ) + 2) := by exact_mod_cast hlower_nat
  have hk_lt_div : (k_B : ℝ) / (M : ℝ) < (Z : ℝ) / (D : ℝ) := by
    rw [div_lt_div_iff₀ hM_pos hD_pos]; linarith
  have hdiv_sub_lt : (Z : ℝ) / (D : ℝ) - 2 / (M : ℝ) < (k_B : ℝ) / (M : ℝ) := by
    have h1 : (Z : ℝ) / (D : ℝ) < ((k_B : ℝ) + 2) / (M : ℝ) := by
      rw [div_lt_div_iff₀ hD_pos hM_pos]; linarith
    have h2 : ((k_B : ℝ) + 2) / (M : ℝ) = (k_B : ℝ) / (M : ℝ) + 2 / (M : ℝ) := by ring
    linarith
  exact ⟨hlo_eps.trans hdiv_sub_lt, hk_lt_div.trans hhi_eps⟩

private lemma lifted_ghost_shell_in_interval {D Z S B : ℕ} {w : ℕ → Bool} {α β rad : ℝ}
    (hS : 1 ≤ S) (hw_strict : IsStrictBallotWord S w)
    (hD_def : 2 ^ S + D = 3 ^ onesTotal S w) (hD_pos : 1 ≤ D)
    (hZ_pos : 1 ≤ Z) (hZ_lt_D : Z < D) (hC_eq : wordC S w = D + Z)
    (hB_pos : 1 ≤ B) (hDZ_lt_2B : D + Z < 2 ^ B) (hmod_1 : 2 ^ (21 * B) ≡ 1 [MOD D])
    (hrad_20B : 2 < rad * (2 : ℝ) ^ (20 * B))
    (hlo_mid : α + rad ≤ (Z : ℝ) / (D : ℝ)) (hhi_mid : (Z : ℝ) / (D : ℝ) < β) :
    ∃ k_B : ℕ, 1 ≤ k_B ∧ k_B ∈ nonEmptyTranslatedShells B ∧
      α < (k_B : ℝ) / (2 : ℝ) ^ (20 * B) ∧ (k_B : ℝ) / (2 : ℝ) ^ (20 * B) < β := by
  let C := wordC S w
  have hmod_CZ : Z * 2 ^ (21 * B) ≡ D + Z [MOD D] := by
    have h1 : Z * 2 ^ (21 * B) ≡ Z * 1 [MOD D] := (Nat.ModEq.refl Z).mul hmod_1
    have h2 : D + Z ≡ Z [MOD D] := by rw [Nat.ModEq, Nat.add_mod_left]
    exact (mul_one Z ▸ h1).trans h2.symm
  have hDZ_le_Z21 : D + Z ≤ Z * 2 ^ (21 * B) := by
    have h2B_le : 2 ^ B ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 * (D + Z) ≤ Z * 2 ^ (21 * B) :=
      Nat.mul_le_mul hZ_pos (le_trans hDZ_lt_2B.le h2B_le)
    omega
  have hdvd_num : D ∣ Z * 2 ^ (21 * B) - (D + Z) :=
    (Nat.modEq_iff_dvd' hDZ_le_Z21).mp hmod_CZ.symm
  let z_B := (Z * 2 ^ (21 * B) - (D + Z)) / D
  have hz_eq : D * z_B + (D + Z) = Z * 2 ^ (21 * B) := by
    have hm : D * z_B = Z * 2 ^ (21 * B) - (D + Z) := Nat.mul_div_cancel' hdvd_num
    omega
  have hz_lt : z_B < 2 ^ (21 * B) := by
    have hmul : Z * 2 ^ (21 * B) < D * 2 ^ (21 * B) :=
      Nat.mul_lt_mul_of_pos_right hZ_lt_D (pow_pos (by decide) (21 * B))
    exact Nat.lt_of_mul_lt_mul_left (by omega : D * z_B < D * 2 ^ (21 * B))
  have hz_ge_2B : 2 ^ B ≤ z_B := by
    have h2B_2 : 2 ^ B ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by decide) (by omega)
    have hDZ_sum : D * 2 ^ B + (D + Z) ≤ Z * 2 ^ (21 * B) := by
      calc
        D * 2 ^ B + (D + Z) ≤ 2 ^ B * 2 ^ B + 2 ^ B :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : D ≤ 2 ^ B)) hDZ_lt_2B.le
        _ = 2 ^ (2 * B) + 2 ^ B := by rw [← pow_add, show B + B = 2 * B by ring]
        _ ≤ 2 ^ (2 * B) + 2 ^ (2 * B) := Nat.add_le_add_left h2B_2 _
        _ = 2 ^ (2 * B + 1) := by rw [pow_succ']; ring
        _ ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 1 * 2 ^ (21 * B) := (one_mul _).symm
        _ ≤ Z * 2 ^ (21 * B) := Nat.mul_le_mul_right _ hZ_pos
    exact Nat.le_of_mul_le_mul_left (by omega : D * 2 ^ B ≤ D * z_B) hD_pos
  have hz_dvd : 2 ^ (21 * B) ∣ D * z_B + C := ⟨Z, by dsimp [C]; rw [hC_eq, hz_eq, mul_comm]⟩
  have hz_mem := periodic_supercritical_rational_cycle_lifting hS hw_strict hD_def hz_lt hz_dvd
  let k_B := z_B / 2 ^ B
  have hk_pos : 1 ≤ k_B := Nat.div_pos hz_ge_2B (pow_pos (by decide) B)
  have hk_lo : k_B * 2 ^ B ≤ z_B := Nat.div_mul_le_self z_B (2 ^ B)
  have hk_hi : z_B < (k_B + 1) * 2 ^ B := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (pow_pos (by decide) B)
  have hk_lt : k_B < 2 ^ (20 * B) := by
    rw [show 2 ^ (21 * B) = 2 ^ B * 2 ^ (20 * B) by rw [← pow_add, show B + 20 * B = 21 * B by ring]] at hz_lt
    exact Nat.div_lt_of_lt_mul hz_lt
  have hk_mem : k_B ∈ nonEmptyTranslatedShells B := by
    rw [nonEmptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk_lt, ⟨z_B, ?_⟩⟩
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hz_mem ⊢
    exact ⟨⟨hk_lo, hk_hi⟩, hz_mem.2⟩
  have h21_eq : 2 ^ (21 * B) = 2 ^ (20 * B) * 2 ^ B := by
    rw [← pow_add, show 20 * B + B = 21 * B by ring]
  have hupper_nat : D * k_B < Z * 2 ^ (20 * B) := by
    have hmul : D * k_B * 2 ^ B < (Z * 2 ^ (20 * B)) * 2 ^ B := by
      calc D * k_B * 2 ^ B = D * (k_B * 2 ^ B) := by ring
        _ ≤ D * z_B := Nat.mul_le_mul_left D hk_lo
        _ < Z * 2 ^ (21 * B) := by omega
        _ = (Z * 2 ^ (20 * B)) * 2 ^ B := by rw [h21_eq]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hlower_nat : Z * 2 ^ (20 * B) < D * (k_B + 2) := by
    have hDZ_lt_D2B : D + Z < D * 2 ^ B := by
      calc D + Z < 2 ^ B := hDZ_lt_2B
        _ = 1 * 2 ^ B := (one_mul _).symm
        _ ≤ D * 2 ^ B := Nat.mul_le_mul_right _ hD_pos
    have hmul : (Z * 2 ^ (20 * B)) * 2 ^ B < D * (k_B + 2) * 2 ^ B := by
      calc (Z * 2 ^ (20 * B)) * 2 ^ B = Z * 2 ^ (21 * B) := by rw [h21_eq]; ring
        _ = D * z_B + (D + Z) := hz_eq.symm
        _ < D * ((k_B + 1) * 2 ^ B) + D * 2 ^ B :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hk_hi hD_pos) hDZ_lt_D2B
        _ = D * (k_B + 2) * 2 ^ B := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2_lt : 2 / ((2 ^ (20 * B) : ℕ) : ℝ) < rad := by
    have hcast : ((2 ^ (20 * B) : ℕ) : ℝ) = (2 : ℝ) ^ (20 * B) := by norm_cast
    rw [hcast, div_lt_iff₀ (by positivity)]
    linarith
  have hlo_eps : α < (Z : ℝ) / (D : ℝ) - 2 / ((2 ^ (20 * B) : ℕ) : ℝ) := by linarith
  have hbounds := real_div_bounds_of_shell_ineqs (α := α) (β := β) hD_pos
    (Nat.one_le_pow (20 * B) 2 (by decide)) hupper_nat hlower_nat hlo_eps hhi_mid
  have hcast_20B : ((2 ^ (20 * B) : ℕ) : ℝ) = (2 : ℝ) ^ (20 * B) := by norm_cast
  rw [hcast_20B] at hbounds
  exact ⟨k_B, hk_pos, hk_mem, hbounds.1, hbounds.2⟩

/-- Global topological density of `nonEmptyTranslatedShells B / 2 ^ (20 * B)` across `[0, 1]`:
every open interval `(α, β)` with `0 ≤ α < β ≤ 1` contains arbitrarily large occupied shell ratios
`k_B / 2 ^ (20 * B)` (`k_B ∈ nonEmptyTranslatedShells B`, `1 ≤ k_B`). -/
theorem rational_ghost_shells_dense_in_unit_interval :
    ∀ (α β : ℝ) (B₀ : ℕ), 0 ≤ α → α < β → β ≤ 1 →
      ∃ B k_B : ℕ, B₀ ≤ B ∧ 1 ≤ k_B ∧
        k_B ∈ nonEmptyTranslatedShells B ∧
        α < (k_B : ℝ) / (2 : ℝ) ^ (20 * B) ∧ (k_B : ℝ) / (2 : ℝ) ^ (20 * B) < β := by
  intro α β B₀ hα0 hαβ hβ1
  let a₀ : ℝ := (3 * α + β) / 4
  let b₀ : ℝ := (α + 3 * β) / 4
  have ha0_pos : 0 < a₀ := by dsimp [a₀]; linarith
  have hb0_lt1 : b₀ < 1 := by dsimp [b₀]; linarith
  let mid : ℝ := (a₀ + b₀) / 2
  let rad : ℝ := (b₀ - a₀) / 4
  have hrad_pos : 0 < rad := by dsimp [rad, a₀, b₀]; linarith
  have hmid_lo : 0 < mid - rad / 2 := by dsimp [mid, rad, a₀, b₀]; linarith
  have hmid_hi : mid + rad / 2 < 1 := by dsimp [mid, rad, a₀, b₀]; linarith
  obtain ⟨u, r, hu2, hr1, hball, hρ_lo, hρ_hi⟩ :=
    kronecker_singleZeroRun_limit_dense hmid_lo (by linarith) hmid_hi
  let ρ : ℝ := ((2 ^ r - 1 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ u
  have htend : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨b, hb⟩ := htend (min (1 / 2) (rad / 4)) (lt_min (by norm_num) (by positivity))
  have hb_lt : ((2 : ℝ) / 3) ^ b < min (1 / 2) (rad / 4) := by
    have hd := hb b le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hb_half : ((2 : ℝ) / 3) ^ b < 1 / 2 := lt_of_lt_of_le hb_lt (min_le_left _ _)
  have hb_rad : ((2 : ℝ) / 3) ^ b < rad / 4 := lt_of_lt_of_le hb_lt (min_le_right _ _)
  let m := u + b
  let S := u + r + b
  let w := singleZeroRunWord u r
  have hev := singleZeroRunWord_eval_and_strictBallot u r b
  have hm_eq : onesTotal S w = m := hev.1
  have hw_strict : IsStrictBallotWord S w := hev.2.2 (by omega) hr1 hball
  have h2S_lt_3m : 2 ^ S < 3 ^ m := by
    have := hw_strict S (by omega) le_rfl
    rwa [hm_eq] at this
  let D := 3 ^ m - 2 ^ S
  have hD_pos : 1 ≤ D := by omega
  have hD_def : 2 ^ S + D = 3 ^ onesTotal S w := by rw [hm_eq]; omega
  let Z := zeroWordC S w
  have hZ_eq : Z + 2 ^ u * 3 ^ b = 2 ^ (u + r) * 3 ^ b := hev.2.1
  have hZ_pos : 1 ≤ Z := by
    have hpow_lt : 2 ^ u < 2 ^ (u + r) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hmul : 2 ^ u * 3 ^ b < 2 ^ (u + r) * 3 ^ b :=
      Nat.mul_lt_mul_of_pos_right hpow_lt (pow_pos (by decide) b)
    omega
  have hZ_real : (Z : ℝ) = ρ * (3 : ℝ) ^ m := by
    have hz_add : (Z : ℝ) + (2 : ℝ) ^ u * (3 : ℝ) ^ b = (2 : ℝ) ^ (u + r) * (3 : ℝ) ^ b := by
      exact_mod_cast hZ_eq
    have hcast_r : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; push_cast; rfl
    dsimp [ρ, m]
    rw [hcast_r, sub_mul, one_mul, pow_add (3 : ℝ) u b]
    have h1 : ((2 : ℝ) ^ r * ((2 : ℝ) / 3) ^ u - ((2 : ℝ) / 3) ^ u) * ((3 : ℝ) ^ u * (3 : ℝ) ^ b) =
        (2 : ℝ) ^ (u + r) * (3 : ℝ) ^ b - (2 : ℝ) ^ u * (3 : ℝ) ^ b := by
      rw [pow_add (2 : ℝ) u r, div_pow]; field_simp
    linarith
  let δ_b : ℝ := (2 : ℝ) ^ S / (3 : ℝ) ^ m
  have hδb_pos : 0 < δ_b := by dsimp [δ_b]; positivity
  have hδb_le : δ_b ≤ ((2 : ℝ) / 3) ^ b := by
    have hball_r : (2 : ℝ) ^ (u + r) ≤ (3 : ℝ) ^ u := by exact_mod_cast hball.le
    dsimp [δ_b, S, m]
    rw [pow_add (2 : ℝ) (u + r) b, pow_add (3 : ℝ) u b, div_pow]
    calc
      (2 : ℝ) ^ (u + r) * (2 : ℝ) ^ b / ((3 : ℝ) ^ u * (3 : ℝ) ^ b)
          = ((2 : ℝ) ^ (u + r) / (3 : ℝ) ^ u) * ((2 : ℝ) ^ b / (3 : ℝ) ^ b) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ b / (3 : ℝ) ^ b) := by
            gcongr; exact (div_le_one (by positivity)).mpr hball_r
      _ = (2 : ℝ) ^ b / (3 : ℝ) ^ b := one_mul _
  have hD_real : (D : ℝ) = (3 : ℝ) ^ m * (1 - δ_b) := by
    have hd_sub : (D : ℝ) = (3 : ℝ) ^ m - (2 : ℝ) ^ S := by
      rw [Nat.cast_sub h2S_lt_3m.le]; push_cast; rfl
    dsimp [δ_b]
    rw [hd_sub]; field_simp
  have h1mδ_ge : 1 / 2 < 1 - δ_b := by linarith
  have hZD_lo : ρ < (Z : ℝ) / (D : ℝ) := by
    rw [hZ_real, hD_real]
    have h1 : ρ * (3 : ℝ) ^ m / ((3 : ℝ) ^ m * (1 - δ_b)) = ρ / (1 - δ_b) := by
      have h3m_ne : (3 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h3m_ne]
    rw [h1, lt_div_iff₀ (by linarith)]
    have hρ_pos : 0 < ρ := hmid_lo.trans hρ_lo
    nlinarith
  have hZD_hi : (Z : ℝ) / (D : ℝ) < mid + rad := by
    rw [hZ_real, hD_real]
    have h1 : ρ * (3 : ℝ) ^ m / ((3 : ℝ) ^ m * (1 - δ_b)) = ρ / (1 - δ_b) := by
      have h3m_ne : (3 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h3m_ne]
    rw [h1]
    have hρ_lt1 : ρ < 1 := hρ_hi.trans hmid_hi
    have hsub : ρ / (1 - δ_b) - ρ = ρ * δ_b / (1 - δ_b) := by
      have hne : 1 - δ_b ≠ 0 := by linarith
      field_simp [hne]; ring
    have hnum_lt : ρ * δ_b ≤ 1 * (rad / 4) := by
      have h1' : δ_b < rad / 4 := hδb_le.trans_lt hb_rad
      have hρ_pos : 0 < ρ := hmid_lo.trans hρ_lo
      nlinarith
    have hden_ge : 1 / 2 < 1 - δ_b := h1mδ_ge
    have htail : ρ * δ_b / (1 - δ_b) < rad / 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hZ_lt_D : Z < D := by
    have hZD_lt1 : (Z : ℝ) / (D : ℝ) < 1 := by dsimp [mid, rad, a₀, b₀] at hZD_hi; linarith
    have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    exact_mod_cast (div_lt_one hD_r).mp hZD_lt1
  have hD_odd : D % 2 = 1 := by
    have h2S_even : 2 ^ S % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h3m_odd : 3 ^ m % 2 = 1 := three_pow_mod_two m
    omega
  have hcop_2D : Nat.Coprime 2 D := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hD_odd)
  have hphi_pos : 0 < Nat.totient D := Nat.totient_pos.mpr hD_pos
  obtain ⟨K_rad, hK_rad⟩ := exists_nat_gt (2 / rad)
  let B := (max (max B₀ 1) (max (D + Z) K_rad)) * Nat.totient D
  have hB_ge_B0 : B₀ ≤ B := by
    have h1 : B₀ ≤ max (max B₀ 1) (max (D + Z) K_rad) := le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hphi_pos)
  have hB_ge_DZ : D + Z ≤ B := by
    have h1 : D + Z ≤ max (max B₀ 1) (max (D + Z) K_rad) := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hphi_pos)
  have hB_gt_K : (2 / rad) < (B : ℝ) := by
    have h1 : K_rad ≤ B :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_mul_of_pos_right _ hphi_pos)
    exact lt_of_lt_of_le hK_rad (by exact_mod_cast h1)
  have hDZ_lt_2B : D + Z < 2 ^ B := lt_of_le_of_lt hB_ge_DZ Nat.lt_two_pow_self
  have hrad_20B : 2 < rad * (2 : ℝ) ^ (20 * B) := by
    have hB_20B : (B : ℝ) ≤ ((2 ^ (20 * B) : ℕ) : ℝ) := by
      have h1 : B < 2 ^ B := Nat.lt_two_pow_self
      have h2 : 2 ^ B ≤ 2 ^ (20 * B) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h2)
    have hcast : ((2 ^ (20 * B) : ℕ) : ℝ) = (2 : ℝ) ^ (20 * B) := by norm_cast
    have hlt_20B : 2 / rad < (2 : ℝ) ^ (20 * B) := lt_of_lt_of_le hB_gt_K (hcast ▸ hB_20B)
    rw [mul_comm rad _]
    exact (div_lt_iff₀ hrad_pos).mp hlt_20B
  have hmod_1 : 2 ^ (21 * B) ≡ 1 [MOD D] := by
    have ha_eq : 21 * B = (21 * max (max B₀ 1) (max (D + Z) K_rad)) * Nat.totient D := by
      dsimp [B]; ring
    rw [ha_eq]
    exact two_pow_totient_mul_modeq hcop_2D
  have hB_pos : 1 ≤ B := by
    have h1 : 1 ≤ max (max B₀ 1) (max (D + Z) K_rad) := le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hphi_pos)
  have hC_eq : wordC S w = D + Z := by
    have hbal := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
    dsimp [D, Z]; omega
  have hlo_mid : α + rad ≤ (Z : ℝ) / (D : ℝ) := by
    have hρ_gt : mid - rad / 2 < (Z : ℝ) / (D : ℝ) := hρ_lo.trans hZD_lo
    have hα_mid : α + rad ≤ mid - rad / 2 := by dsimp [mid, rad, a₀, b₀]; linarith
    linarith
  have hhi_mid : (Z : ℝ) / (D : ℝ) < β := by
    have hmid_β : mid + rad ≤ β := by dsimp [mid, rad, a₀, b₀]; linarith
    exact hZD_hi.trans_le hmid_β
  obtain ⟨k_B, hk_pos, hk_mem, hk_lo_r, hk_hi_r⟩ :=
    lifted_ghost_shell_in_interval (by omega : 1 ≤ S) hw_strict hD_def hD_pos hZ_pos hZ_lt_D
      hC_eq hB_pos hDZ_lt_2B hmod_1 hrad_20B hlo_mid hhi_mid
  exact ⟨B, k_B, hB_ge_B0, hk_pos, hk_mem, hk_lo_r, hk_hi_r⟩

/-! ## 4. Uniform Linear-Weight (`m ≤ 11 * B`) Periodic Ghost Evacuation (`∀ B ≥ 2`) -/

private lemma two_pow_add_eleven_mul_lt_three_pow {B : ℕ} (hB : 2 ≤ B) :
    2 ^ (B + 1) + 11 * B < 2 ^ (3 * B) := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
      have h2B : 2 * (2 ^ (B + 1) + 11 * B) < 2 * 2 ^ (3 * B) := by omega
      have h11 : 11 * (B + 1) ≤ 22 * B := by omega
      have h23 : 2 * 2 ^ (3 * B) ≤ 2 ^ (3 * (B + 1)) := by
        rw [show 3 * (B + 1) = 3 * B + 3 by ring, pow_add]
        omega
      calc
        2 ^ (B + 1 + 1) + 11 * (B + 1) = 2 * 2 ^ (B + 1) + 11 * (B + 1) := by rw [pow_succ']
        _ ≤ 2 * (2 ^ (B + 1) + 11 * B) := by omega
        _ < 2 * 2 ^ (3 * B) := h2B
        _ ≤ 2 ^ (3 * (B + 1)) := h23

/-- Uniform linear-weight periodic ghost evacuation: for every `B ≥ 2` and every periodic
supercritical rational ghost with odd-step count `onesTotal S w ≤ 11 * B`, no congruence witness
`z < 2 ^ (B + 1)` can exist (evacuating both `[0, 2 ^ B)` and target shell `k = 1`). -/
theorem linear_weight_periodic_ghost_evacuates_target_shell {B S D z : ℕ} {w : ℕ → Bool}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hw : IsStrictBallotWord S w)
    (hD_eq : 2 ^ S + D = 3 ^ onesTotal S w) (hD : 1 ≤ D)
    (hm_le : onesTotal S w ≤ 11 * B) (hdvd : 2 ^ (21 * B) ∣ D * z + wordC S w) :
    2 ^ (B + 1) ≤ z := by
  set m := onesTotal S w
  set C := wordC S w
  have hw0 : w 0 = true := by
    by_contra hnot
    have h0f : w 0 = false := Bool.eq_false_iff.mpr hnot
    have h1 := hw 1 le_rfl hS
    have ho1 : onesTotal 1 w = 0 := by simp [onesTotal, Finset.range_one, h0f]
    rw [ho1] at h1
    omega
  have hC_pos : 1 ≤ C := wordC_ge_one_of_w_zero hw0 S hS
  have h3C_le : 3 * C ≤ m * 3 ^ m := strictBallotWord_three_mul_wordC_le hw
  have hC_le_m3m : C ≤ m * 3 ^ m := by omega
  have h2S_pos : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
  have hD_lt_3m : D < 3 ^ m := by change 2 ^ S + D = 3 ^ m at hD_eq; omega
  have h3m_le_18B : 3 ^ m ≤ 2 ^ (18 * B) := by
    have h3_11 : 3 ^ 11 ≤ 2 ^ 18 := by decide
    calc
      3 ^ m ≤ 3 ^ (11 * B) := Nat.pow_le_pow_right (by decide) hm_le
      _ = (3 ^ 11) ^ B := by rw [pow_mul]
      _ ≤ (2 ^ 18) ^ B := Nat.pow_le_pow_left h3_11 B
      _ = 2 ^ (18 * B) := by rw [← pow_mul]
  have hrem_lt : 2 ^ (B + 1) + m < 2 ^ (3 * B) :=
    lt_of_le_of_lt (Nat.add_le_add_left hm_le _) (two_pow_add_eleven_mul_lt_three_pow hB)
  have hbound : D * 2 ^ (B + 1) + C < 2 ^ (21 * B) := by
    calc
      D * 2 ^ (B + 1) + C
          < 3 ^ m * 2 ^ (B + 1) + m * 3 ^ m :=
            Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD_lt_3m (pow_pos (by decide) _)) hC_le_m3m
      _ = 3 ^ m * (2 ^ (B + 1) + m) := by ring
      _ < 2 ^ (18 * B) * 2 ^ (3 * B) :=
            Nat.mul_lt_mul_of_le_of_lt' h3m_le_18B hrem_lt (pow_pos (by decide) _)
      _ = 2 ^ (21 * B) := by rw [← pow_add, show 18 * B + 3 * B = 21 * B by ring]
  exact (fixed_rational_ghost_evacuates_target_shell D C B z hD hC_pos hbound).1 hdvd

/-! ## 5. Bottom-Shell (`k = 0` vs `k = 1`) Cascade Equivalence & `3x - 1` Separation -/

/-- For `B ≥ 5`, emptying target shell `k = 1` (`[2 ^ B, 2 ^ (B + 1))`) across all `B ≥ 5` is
equivalent to emptying BOTH bottom shells `k = 0` (`[0, 2 ^ B)`) and `k = 1`, whereas `3x - 1`
permanently retains at least three witnesses (`{1, 5, 17}`) in shell `k = 0`. -/
theorem bottom_shell_zero_one_cascade_and_minus_separation :
    ((∀ B : ℕ, 5 ≤ B → 1 ∈ emptyTranslatedShells B) ↔
      (∀ B : ℕ, 5 ≤ B → 0 ∈ emptyTranslatedShells B ∧ 1 ∈ emptyTranslatedShells B)) ∧
    (∀ B : ℕ, 5 ≤ B → 3 ≤ (minusBallotWitnessFinset 0 (2 ^ B) (21 * B)).card) := by
  refine ⟨⟨fun h1 B hB => ⟨?_, h1 B hB⟩, fun hboth B hB => (hboth B hB).2⟩, fun B hB => ?_⟩
  · have h20_pos : 0 < 2 ^ (20 * B) := pow_pos (by decide) (20 * B)
    rw [emptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
    refine ⟨h20_pos, ?_⟩
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Finset.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨_hx0, hx_lt_2B⟩, hw⟩
    by_cases hx_32 : x₀ < 32
    · have hemp32 := low_shell_thirtytwo_sign_asymmetry_separation.1 B (by omega)
      have hx32_mem : x₀ ∈ ballotWitnessFinset 0 32 (21 * B) := by
        rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.zero_le _, hx_32⟩, hw⟩
      rw [hemp32] at hx32_mem
      simp at hx32_mem
    · have hx_ge32 : 32 ≤ x₀ := not_lt.mp hx_32
      let b := Nat.log 2 x₀
      have hb5 : 5 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using hx_ge32)
      have hb_lt_B : b < B := Nat.log_lt_of_lt_pow (by omega : x₀ ≠ 0) hx_lt_2B
      have hw_b := isBallotCongruenceWitness_mono_len (by omega : 21 * b ≤ 21 * B) hw
      have h1b := h1 b hb5
      rw [emptyTranslatedShells, Finset.mem_filter, Nat.one_mul,
        show (1 + 1) * 2 ^ b = 2 ^ (b + 1) by rw [pow_succ]; ring] at h1b
      have hmem_b : x₀ ∈ ballotWitnessFinset (2 ^ b) (2 ^ (b + 1)) (21 * b) := by
        rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) x₀⟩, hw_b⟩
      rw [h1b.2] at hmem_b
      simp at hmem_b
  · have h32_le : 32 ≤ 2 ^ B := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hB)
    have hsub : minusBallotWitnessFinset 0 32 (21 * B) ⊆ minusBallotWitnessFinset 0 (2 ^ B) (21 * B) := by
      intro x₀ hx₀; rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀ ⊢
      exact ⟨⟨hx₀.1.1, lt_of_lt_of_le hx₀.1.2 h32_le⟩, hx₀.2⟩
    exact le_trans (low_shell_thirtytwo_sign_asymmetry_separation.2 B (by omega)) (Finset.card_le_card hsub)

/-- **Principal Declaration `#572` (`RationalGhostTopologicalDensityCore`):**
Zero-premise unconditional theorem unifying:
1. Universal even-step defect balance `wordC L w + 2 ^ L = 3 ^ onesTotal L w + zeroWordC L w`
   and closed-form single-zero-run evaluation (`1 ^ u 0 ^ r 1 ^ b`).
2. Topological density of `nonEmptyTranslatedShells B / 2 ^ (20 * B)` across EVERY open interval
   `(α, β) ⊂ [0, 1]`.
3. Uniform linear-weight (`onesTotal S w ≤ 11 * B`, `∀ B ≥ 2`) periodic ghost evacuation from
   `[0, 2 ^ (B + 1))`.
4. Bottom-shell (`k = 0` vs `k = 1`) cascade equivalence vs. `3x - 1`'s `≥ 3` bottom-shell
   witnesses (`{1, 5, 17}`). -/
theorem rational_ghost_topological_density_and_linear_weight_evacuation :
    ((∀ (L : ℕ) (w : ℕ → Bool), wordC L w + 2 ^ L = 3 ^ onesTotal L w + zeroWordC L w) ∧
      (∀ u r b : ℕ,
        onesTotal (u + r + b) (singleZeroRunWord u r) = u + b ∧
          zeroWordC (u + r + b) (singleZeroRunWord u r) + 2 ^ u * 3 ^ b = 2 ^ (u + r) * 3 ^ b ∧
          (1 ≤ u → 1 ≤ r → 2 ^ (u + r) < 3 ^ u →
            IsStrictBallotWord (u + r + b) (singleZeroRunWord u r)))) ∧
    (∀ (α β : ℝ) (B₀ : ℕ), 0 ≤ α → α < β → β ≤ 1 →
      ∃ B k_B : ℕ, B₀ ≤ B ∧ 1 ≤ k_B ∧
        k_B ∈ nonEmptyTranslatedShells B ∧
        α < (k_B : ℝ) / (2 : ℝ) ^ (20 * B) ∧ (k_B : ℝ) / (2 : ℝ) ^ (20 * B) < β) ∧
    (∀ {B S D z : ℕ} {w : ℕ → Bool},
      2 ≤ B → 1 ≤ S → IsStrictBallotWord S w →
      2 ^ S + D = 3 ^ onesTotal S w → 1 ≤ D → onesTotal S w ≤ 11 * B →
      2 ^ (21 * B) ∣ D * z + wordC S w → 2 ^ (B + 1) ≤ z) ∧
    (((∀ B : ℕ, 5 ≤ B → 1 ∈ emptyTranslatedShells B) ↔
        (∀ B : ℕ, 5 ≤ B → 0 ∈ emptyTranslatedShells B ∧ 1 ∈ emptyTranslatedShells B)) ∧
      (∀ B : ℕ, 5 ≤ B → 3 ≤ (minusBallotWitnessFinset 0 (2 ^ B) (21 * B)).card)) :=
  ⟨⟨wordC_add_two_pow_eq_three_pow_add_zeroWordC, singleZeroRunWord_eval_and_strictBallot⟩,
   rational_ghost_shells_dense_in_unit_interval,
   fun hB hS hw hD_eq hD hm hdvd =>
     linear_weight_periodic_ghost_evacuates_target_shell hB hS hw hD_eq hD hm hdvd,
   bottom_shell_zero_one_cascade_and_minus_separation⟩

end CollatzAnalytic.RationalGhostTopologicalDensityCore

-- APAF Bioinformatics | RationalGhostTopologicalDensityCore.lean | Approved | 2026-12-18
