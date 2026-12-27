/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase
import CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
import Mathlib.Tactic

/-!
# Multi-Window Hölder Escape & Windowed Last-Step Anti-Collision (`SB #716` Core)

Unconditional, non-closing Side-A theorems escaping `DE-0547` and closing exact windowed
`lcp = b - 1` last-step anti-collision (`collatz_conjecture_closed = false`; pure
`Finset`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689` hub imports,
zero private helper clones):

1. Unconditional windowed `lcp = b - 1` per-shell & total off-diagonal carry non-positivity
   (`syrPrefixRes_lastStep_eq_iff`, `windowed_lcp_shell_offdiag_nonpos`/`_neg`,
   `windowed_lcp_total_offdiag_nonpos`/`_neg`, `syrPrefixRes_windowed_lcp_offDiagCarryCov_le_zero`).
2. Positive-mass bulk-mode `(W_bulk)` single-speed Hölder carry-escape step
   (`bulk_mode_holder_carry_escape_step`, reusing `SB #712` `single_speed_holder_carry_escape_step`).
3. Multi-window `(W_K)` union single-speed Hölder carry-escape step
   (`multi_window_bad_set_card_le`, `multi_window_holder_bad_mass_bound`/`_decay`,
   `multi_window_holder_carry_escape_step`, incurring only the constant factor `K ^ (1 / q')`).
4. Explicit non-vacuity witnesses (including a bimodal width-`12` vs `K = 2` width-`0` witness)
   and principal theorem `krasikov_multi_window_holder_and_last_step_anti_collision_core`.
-/

namespace CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase

/-! ## 1. Unconditional Windowed `lcp = b - 1` Per-Shell & Total Anti-Collision -/

/-- Exact `lcp = b - 1` last-step word update `k ↦ Function.update u₀ ⟨b - 1, hb⟩ k`. -/
def lastStepWord {b : ℕ} (hb : 1 ≤ b) (u₀ : Fin b → ℕ) (k : ℕ) : Fin b → ℕ :=
  Function.update u₀ ⟨b - 1, by omega⟩ k

/-- Exact `p^(b+e)` residue collision criterion for `lastStepWord` under a non-Wieferich odd prime
`p` with `orderOf (2 : ZMod p) = r` and `¬ (p ^ 2 ∣ 2 ^ r - 1)`. -/
theorem syrPrefixRes_lastStep_eq_iff {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {b r e k₁ k₂ : ℕ} (hb : 1 ≤ b) (_hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1))
    (u₀ : Fin b → ℕ) (hk : k₁ ≤ k₂) :
    syrPrefixRes p hp2 b (b + e) (lastStepWord hb u₀ k₁) =
      syrPrefixRes p hp2 b (b + e) (lastStepWord hb u₀ k₂) ↔ r * p ^ e ∣ k₂ - k₁ := by
  have hp : p.Prime := hp_fact.out
  have hd1 : p ∣ 2 ^ r - 1 := by
    have hpow : (2 : ZMod p) ^ r = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  by_cases hkeq : k₁ = k₂
  · subst hkeq; simp
  have hpos_d : 1 ≤ k₂ - k₁ := by omega
  let jLast : Fin b := ⟨b - 1, by omega⟩
  let u := lastStepWord hb u₀ k₁
  let v := lastStepWord hb u₀ k₂
  have hps_eq : ∀ j : Fin b, j ≠ jLast → prefixPartialSum u j = prefixPartialSum v j := fun j hj =>
    Finset.sum_congr rfl fun i hi => by
      have hij : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
      have hne : i ≠ jLast := fun heq => hj (Fin.ext (by
        have := congrArg Fin.val heq; dsimp only [jLast] at this; omega))
      simp [u, v, lastStepWord, jLast, hne]
  have hps_last : prefixPartialSum v jLast = prefixPartialSum u jLast + (k₂ - k₁) := by
    unfold prefixPartialSum
    have hmem : jLast ∈ Finset.univ.filter (fun i : Fin b => i ≤ jLast) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.add_sum_erase _ v hmem, ← Finset.add_sum_erase _ u hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ jLast)).erase jLast, v i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ jLast)).erase jLast, u i :=
      Finset.sum_congr rfl fun i hi => by simp [u, v, lastStepWord, jLast, (Finset.mem_erase.mp hi).1]
    rw [hrest]; simp only [u, v, lastStepWord, jLast, Function.update_self]; omega
  set M := b + e
  set inv2 : ZMod (p ^ M) := (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
  have hdiff : syrPrefixRes p hp2 b M u - syrPrefixRes p hp2 b M v =
      (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum v jLast *
        ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M)) := by
    unfold syrPrefixRes
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jLast
      (fun j _ hj => by rw [hps_eq j hj, sub_self]) (fun h => absurd (Finset.mem_univ jLast) h)]
    have hinv2_mul : inv2 * (2 : ZMod (p ^ M)) = 1 := by
      dsimp only [inv2]; rw [← twoUnit_val p M hp2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hpow_cancel : inv2 ^ (k₂ - k₁) * (2 : ZMod (p ^ M)) ^ (k₂ - k₁) = 1 := by
      rw [← mul_pow, hinv2_mul, one_pow]
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hps_last]
    calc (p : ZMod (p ^ M)) ^ jLast.val * inv2 ^ prefixPartialSum u jLast -
            (p : ZMod (p ^ M)) ^ jLast.val * inv2 ^ (prefixPartialSum u jLast + (k₂ - k₁))
        = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum u jLast * (1 - inv2 ^ (k₂ - k₁)) := by
            change (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum u jLast -
              (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ (prefixPartialSum u jLast + (k₂ - k₁)) = _
            rw [pow_add inv2]; ring
      _ = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum u jLast *
            (inv2 ^ (k₂ - k₁) * (2 : ZMod (p ^ M)) ^ (k₂ - k₁) - inv2 ^ (k₂ - k₁)) := by rw [hpow_cancel]
      _ = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ (prefixPartialSum u jLast + (k₂ - k₁)) *
            ((2 : ZMod (p ^ M)) ^ (k₂ - k₁) - 1) := by rw [pow_add inv2]; ring
  have hunit : IsUnit (inv2 ^ prefixPartialSum v jLast) :=
    ((twoUnit p M hp2)⁻¹ ^ prefixPartialSum v jLast).isUnit
  have hM_eq : p ^ M = p ^ (b - 1) * p ^ (1 + e) := by rw [← pow_add]; congr 1; omega
  have hiff_dvd : syrPrefixRes p hp2 b M u = syrPrefixRes p hp2 b M v ↔
      p ^ (1 + e) ∣ 2 ^ (k₂ - k₁) - 1 := by
    rw [← sub_eq_zero, hdiff]
    constructor
    · intro h0
      have hmul0 : (p : ZMod (p ^ M)) ^ (b - 1) * ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M)) = 0 :=
        hunit.mul_right_cancel (by
          calc (p : ZMod (p ^ M)) ^ (b - 1) * ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M)) *
                inv2 ^ prefixPartialSum v jLast
              = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum v jLast *
                ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M)) := by ring
            _ = 0 := h0
            _ = 0 * inv2 ^ prefixPartialSum v jLast := (zero_mul _).symm)
      have hdvd_all : p ^ M ∣ p ^ (b - 1) * (2 ^ (k₂ - k₁) - 1) :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hmul0)
      rw [hM_eq] at hdvd_all; exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_all
    · intro ⟨q, hq⟩
      have hcast : ((p ^ (b - 1) * (2 ^ (k₂ - k₁) - 1) : ℕ) : ZMod (p ^ M)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hq, hM_eq]; exact ⟨q, by ring⟩)
      have hmul0 : (p : ZMod (p ^ M)) ^ (b - 1) * ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M)) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      calc (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum v jLast *
              ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M))
          = ((p : ZMod (p ^ M)) ^ (b - 1) * ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod (p ^ M))) *
              inv2 ^ prefixPartialSum v jLast := by ring
        _ = 0 := by rw [hmul0, zero_mul]
  rw [hiff_dvd]
  constructor
  · intro hdvd
    have hr_dvd : r ∣ k₂ - k₁ := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one]
      have h0 : ((2 ^ (k₂ - k₁) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p (by omega : 1 + e ≠ 0)).trans hdvd)
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨t, ht⟩ := hr_dvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht; omega
    obtain ⟨s, hs⟩ := (odd_prime_nonwieferich_lte (e := e) hp hp2 (Nat.one_le_two_pow (n := r))
      hd1 hnd2 ht_pos).mp (by rw [← pow_mul, ← ht]; exact hdvd)
    exact ⟨s, by rw [ht, hs]; ring⟩
  · intro ⟨s, hs⟩
    have ht_pos : 1 ≤ p ^ e * s := Nat.pos_of_ne_zero fun h0 => by
      rw [show k₂ - k₁ = r * (p ^ e * s) by rw [hs]; ring, h0, mul_zero] at hpos_d; omega
    rw [show 2 ^ (k₂ - k₁) = (2 ^ r) ^ (p ^ e * s) by rw [← pow_mul]; congr 1; rw [hs]; ring]
    exact (odd_prime_nonwieferich_lte hp hp2 (Nat.one_le_two_pow (n := r)) hd1 hnd2 ht_pos).mpr
      (dvd_mul_right _ _)

/-- Helper: rewriting ordered off-diagonal pair sums on `Icc A B` as `2 * ∑_{t=1}^{M} lag(t) * f(t)`. -/
lemma pair_sum_Icc_eq_two_mul_lag {q0 : ℝ} {r A B : ℕ} (hA : 1 ≤ A) (hr : 1 ≤ r)
    (f : ℕ → ℝ) (hf0 : ∀ d : ℕ, ¬ (r ∣ d) → f d = 0) :
    ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).erase a,
      q0 ^ (a - 1) * q0 ^ (a' - 1) * f (if a ≤ a' then a' - a else a - a') =
    2 * ∑ t ∈ Finset.Icc 1 ((B - A) / r), windowedGeomLag q0 r A B t * f (t * r) := by
  have hsplit : ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).erase a,
        q0 ^ (a - 1) * q0 ^ (a' - 1) * f (if a ≤ a' then a' - a else a - a') =
      2 * ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).filter (fun a' => a < a'),
        q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a' - a) := by
    have h1 : ∀ a ∈ Finset.Icc A B,
        ∑ a' ∈ (Finset.Icc A B).erase a,
          q0 ^ (a - 1) * q0 ^ (a' - 1) * f (if a ≤ a' then a' - a else a - a') =
        (∑ a' ∈ (Finset.Icc A B).filter (fun a' => a < a'), q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a' - a)) +
        (∑ a' ∈ (Finset.Icc A B).filter (fun a' => a' < a), q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a - a')) :=
      fun a _ => by
        rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc A B).erase a) (fun a' => a < a')]
        congr 1
        · exact Finset.sum_congr (by
            ext a'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
            exact ⟨fun ⟨⟨_, ha'⟩, hlt⟩ => ⟨ha', hlt⟩, fun ⟨ha', hlt⟩ => ⟨⟨ne_of_gt hlt, ha'⟩, hlt⟩⟩)
            fun a' ha' => by simp [(Finset.mem_filter.mp ha').2.le]
        · exact Finset.sum_congr (by
            ext a'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
            exact ⟨fun ⟨⟨hne, ha'⟩, hnlt⟩ => ⟨ha', lt_of_le_of_ne (not_lt.mp hnlt) hne⟩,
              fun ⟨ha', hlt⟩ => ⟨⟨ne_of_lt hlt, ha'⟩, not_lt.mpr hlt.le⟩⟩)
            fun a' ha' => by simp [not_le.mpr (Finset.mem_filter.mp ha').2]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hswap : ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).filter (fun a' => a' < a),
          q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a - a') =
        ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).filter (fun a' => a < a'),
          q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a' - a) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    linarith
  rw [hsplit]; congr 1
  calc ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).filter (fun a' => a < a'),
          q0 ^ (a - 1) * q0 ^ (a' - 1) * f (a' - a)
      = ∑ a ∈ Finset.Icc A B, ∑ a' ∈ Finset.Icc A B, ∑ t ∈ Finset.Icc 1 ((B - A) / r),
          if a' = a + t * r then q0 ^ (a - 1) * q0 ^ (a' - 1) * f (t * r) else 0 :=
        Finset.sum_congr rfl fun a ha => by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a' ha' => ?_
          by_cases hlt : a < a'
          · simp only [hlt, ↓reduceIte]
            by_cases hdvd : r ∣ a' - a
            · obtain ⟨t, ht⟩ := hdvd
              have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht; omega
              have ht_le : t ≤ (B - A) / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by
                have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha').2
                rw [mul_comm]; omega)
              rw [Finset.sum_eq_single t
                (fun t' _ hne => by
                  have : a' ≠ a + t' * r := fun heq => hne (Nat.eq_of_mul_eq_mul_right hr
                    (by have h1 : a' - a = t' * r := by rw [heq, Nat.add_sub_cancel_left]
                        have h2 : a' - a = t * r := by rw [ht, mul_comm]
                        exact h1.symm.trans h2))
                  simp [this])
                (fun h => absurd (Finset.mem_Icc.mpr ⟨ht1, ht_le⟩) h)]
              simp [show a' = a + t * r by rw [mul_comm t r]; omega]
            · rw [hf0 (a' - a) hdvd, mul_zero]; symm
              exact Finset.sum_eq_zero fun t _ => by
                simp [show a' ≠ a + t * r from fun heq => hdvd ⟨t, by rw [mul_comm] at heq; omega⟩]
          · simp only [hlt, ↓reduceIte]; symm
            exact Finset.sum_eq_zero fun t ht => by
              have ht1 := (Finset.mem_Icc.mp ht).1
              simp [show a' ≠ a + t * r from fun heq => hlt (by nlinarith)]
    _ = ∑ t ∈ Finset.Icc 1 ((B - A) / r),
          (∑ a ∈ Finset.Icc A B, ∑ a' ∈ Finset.Icc A B,
            if a' = a + t * r then q0 ^ (a - 1) * q0 ^ (a' - 1) else 0) * f (t * r) := by
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> ring
    _ = ∑ t ∈ Finset.Icc 1 ((B - A) / r), windowedGeomLag q0 r A B t * f (t * r) :=
        Finset.sum_congr rfl fun _ _ => by rw [windowedGeomLag_eq_pair_sum hA]

/-- Exact shell `e ≥ 1` off-diagonal sum kernel for `lcp = b - 1` last-step pairs. -/
noncomputable def lcpShellOffDiagSum (p e : ℕ) (q0 : ℝ) (r A B : ℕ) : ℝ :=
  2 * ∑ t ∈ Finset.Icc 1 ((B - A) / r),
    windowedGeomLag q0 r A B t * (if p ^ e ∣ t then (p : ℝ) - 1 else if p ^ (e - 1) ∣ t then -1 else 0)

/-- Exact total off-diagonal sum kernel for `lcp = b - 1` last-step pairs. -/
noncomputable def lcpTotalOffDiagSum (p d : ℕ) (q0 : ℝ) (r A B : ℕ) : ℝ :=
  2 * ∑ t ∈ Finset.Icc 1 ((B - A) / r),
    windowedGeomLag q0 r A B t * ((if p ^ d ∣ t then (1 : ℝ) else 0) - 1 / (p : ℝ) ^ d)

private lemma sum_mult_pow_Icc_eq {p s M : ℕ} (hp : 1 ≤ p) (g : ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ s ∣ t), g t =
      ∑ j ∈ Finset.Icc 1 (M / p ^ s), g (p ^ s * j) := by
  have hps_pos : 0 < p ^ s := pow_pos (by omega) s
  symm; refine Finset.sum_nbij (fun j => p ^ s * j)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hps_pos (Nat.pos_of_ne_zero fun h0 => by have := (Finset.mem_Icc.mp hj).1; omega),
        le_trans (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hj).2) (Nat.mul_div_le M (p ^ s))⟩,
      dvd_mul_right _ _⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hps_pos h)
    (fun t ht => by
      rcases Finset.mem_filter.mp ht with ⟨ht_icc, ⟨j, rfl⟩⟩
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun h0 => by have := (Finset.mem_Icc.mp ht_icc).1; simp [h0] at this,
          (Nat.le_div_iff_mul_le hps_pos).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp ht_icc).2)⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma lcpShellOffDiagSum_le_dec {p e r A B : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    {q0 : ℝ} (hq0 : 0 ≤ q0) :
    let M := (B - A) / r; let N := M / p ^ e; let g := windowedGeomLag q0 r A B
    lcpShellOffDiagSum p e q0 r A B ≤
      2 * (((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
        ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s)) := by
  intro M N g
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos (by omega) (e - 1)
  have hpow : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
  have hsub : ((Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s))).image (fun s => p ^ (e - 1) * s) ⊆
      (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)) := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hs with ⟨hs_icc, hs_ndvd⟩
    rcases Finset.mem_Icc.mp hs_icc with ⟨hs1, hsN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hpe1_pos (by omega),
      calc p ^ (e - 1) * s ≤ p ^ (e - 1) * (p * N) := Nat.mul_le_mul_left _ hsN
        _ = p ^ e * N := by rw [← mul_assoc, ← hpow]
        _ ≤ M := Nat.mul_div_le M (p ^ e)⟩, dvd_mul_right _ _,
      fun hbad => hs_ndvd (by rw [hpow] at hbad; exact Nat.dvd_of_mul_dvd_mul_left hpe1_pos hbad)⟩
  have hneg_ge : ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s) ≤
      ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)), g t := by
    rw [← Finset.sum_image (f := g) (s := (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)))
      (g := fun s => p ^ (e - 1) * s) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpe1_pos h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => windowedGeomLag_nonneg hq0 r A B t
  have hsum_eq : lcpShellOffDiagSum p e q0 r A B =
      2 * (((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
        ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)), g t) := by
    unfold lcpShellOffDiagSum
    rw [← sum_mult_pow_Icc_eq (s := e) (M := M) (by omega) g]; congr 1
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : p ^ e ∣ t
    · simp only [h1, ↓reduceIte, not_true_eq_false, and_false, sub_zero]; ring
    · by_cases h2 : p ^ (e - 1) ∣ t
      · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, zero_sub]; ring
      · simp [h1, h2]
  rw [hsum_eq]; linarith

/-- **Unconditional windowed `lcp = b - 1` per-shell off-diagonal non-positivity.** -/
theorem windowed_lcp_shell_offdiag_nonpos {p e r A B : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hr : 1 ≤ r)
    {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) : lcpShellOffDiagSum p e q0 r A B ≤ 0 := by
  have hdec := decrement_shell_e_nonpos (p := p) (e := e) (N := (B - A) / r / p ^ e) hp he
    (g := windowedGeomLag q0 r A B) (fun _ _ _ hab _ => windowedGeomLag_antitone hq0 hq1 hr A B hab)
  linarith [lcpShellOffDiagSum_le_dec (r := r) (A := A) (B := B) hp he hq0.le]

/-- **Unconditional strict windowed `lcp = b - 1` per-shell negativity** (`B - A ≥ r * p ^ (e - 1)`). -/
theorem windowed_lcp_shell_offdiag_neg {p e r A B : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hr : 1 ≤ r)
    {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hspan : r * p ^ (e - 1) ≤ B - A) :
    lcpShellOffDiagSum p e q0 r A B < 0 := by
  set M := (B - A) / r; set N := M / p ^ e; let g := windowedGeomLag q0 r A B
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos (by omega) (e - 1)
  have hM_ge : p ^ (e - 1) ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hAB : A ≤ B := by
    by_contra hlt; have : B - A = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hlt)
    have := Nat.mul_pos (by omega : 0 < r) hpe1_pos; omega
  by_cases hN1 : 1 ≤ N
  · have hstrict_lag : g (p ^ e) < g (p ^ (e - 1)) := by
      dsimp only [g, windowedGeomLag]
      have hAB_e : A + p ^ e * r ≤ B := by
        have := le_trans (Nat.mul_le_mul_right r (le_trans (Nat.le_mul_of_pos_right _ hN1)
          (Nat.mul_div_le M (p ^ e)))) (Nat.div_mul_le_self (B - A) r); omega
      refine Finset.sum_lt_sum (fun a _ => ?_) ⟨A, Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩, ?_⟩
      · by_cases h2 : a + p ^ e * r ≤ B
        · have hle := Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : e - 1 ≤ e)
          simp only [show a + p ^ (e - 1) * r ≤ B by nlinarith, h2, ↓reduceIte]
          exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
        · simp only [h2, ↓reduceIte]; split_ifs; exact pow_nonneg hq0.le _; exact le_rfl
      · have hlt_p := Nat.pow_lt_pow_right (by omega : 1 < p) (by omega : e - 1 < e)
        simp only [show A + p ^ (e - 1) * r ≤ B by nlinarith, hAB_e, ↓reduceIte]
        exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by nlinarith)
    have hdec := decrement_shell_e_neg hp he hN1 (g := g)
      (fun _ _ _ hab _ => windowedGeomLag_antitone hq0 hq1 hr A B hab) hstrict_lag
    linarith [lcpShellOffDiagSum_le_dec (r := r) (A := A) (B := B) hp he hq0.le]
  · have hno : ∀ t ∈ Finset.Icc 1 M, ¬ (p ^ e ∣ t) := fun t ht ⟨j, hj⟩ => by
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by
        have := (Finset.mem_Icc.mp ht).1; simp [h0] at hj; omega
      exact hN1 ((Nat.le_div_iff_mul_le (pow_pos (by omega) e)).mpr (by
        rw [one_mul]; exact le_trans (Nat.le_mul_of_pos_right _ hj1) (hj ▸ (Finset.mem_Icc.mp ht).2)))
    have hsum_eq : lcpShellOffDiagSum p e q0 r A B =
        -2 * ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)), g t := by
      unfold lcpShellOffDiagSum; rw [Finset.sum_filter]
      rw [show -2 * ∑ t ∈ Finset.Icc 1 M, (if p ^ (e - 1) ∣ t ∧ ¬ p ^ e ∣ t then g t else 0) =
        2 * ∑ t ∈ Finset.Icc 1 M, -(if p ^ (e - 1) ∣ t ∧ ¬ p ^ e ∣ t then g t else 0) by
        rw [Finset.sum_neg_distrib]; ring]
      congr 1; exact Finset.sum_congr rfl fun t ht => by
        by_cases h2 : p ^ (e - 1) ∣ t <;> simp [hno t ht, h2, g]
    have hmem : p ^ (e - 1) ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpe1_pos, hM_ge⟩, dvd_refl _, fun hbad => by
        have := Nat.le_of_dvd hpe1_pos hbad
        have := Nat.pow_lt_pow_right (by omega : 1 < p) (by omega : e - 1 < e); omega⟩
    have hAB1 : A + p ^ (e - 1) * r ≤ B := by
      have := le_trans (Nat.mul_le_mul_right r hM_ge) (Nat.div_mul_le_self (B - A) r); omega
    have hg_pos : 0 < g (p ^ (e - 1)) := by
      refine lt_of_lt_of_le (show (0 : ℝ) < if A + p ^ (e - 1) * r ≤ B
        then q0 ^ (p ^ (e - 1) * r + 2 * (A - 1)) else 0 by
          simp only [hAB1, ↓reduceIte]; exact pow_pos hq0 _) ?_
      exact Finset.single_le_sum
        (f := fun a => if a + p ^ (e - 1) * r ≤ B then q0 ^ (p ^ (e - 1) * r + 2 * (a - 1)) else 0)
        (fun _ _ => by split_ifs; exact pow_nonneg hq0.le _; exact le_rfl)
        (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)
    rw [hsum_eq]
    linarith [lt_of_lt_of_le hg_pos (Finset.single_le_sum (fun t _ => windowedGeomLag_nonneg hq0.le r A B t) hmem)]

private lemma lcpTotalOffDiagSum_eq_split (p d r A B : ℕ) (hp : 1 ≤ p) (q0 : ℝ) :
    let M := (B - A) / r; let N := M / p ^ d; let g := windowedGeomLag q0 r A B
    lcpTotalOffDiagSum p d q0 r A B =
      2 * (∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) - (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 M, g t) := by
  intro M N g; unfold lcpTotalOffDiagSum
  rw [← sum_mult_pow_Icc_eq (s := d) (M := M) hp g]; congr 1
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- **Unconditional windowed `lcp = b - 1` total off-diagonal non-positivity.** -/
theorem windowed_lcp_total_offdiag_nonpos {p d r A B : ℕ} (hp : 2 ≤ p) (_hd : 1 ≤ d) (hr : 1 ≤ r)
    {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) : lcpTotalOffDiagSum p d q0 r A B ≤ 0 := by
  set M := (B - A) / r; set N := M / p ^ d; let g := windowedGeomLag q0 r A B
  have hpd_rpos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have htot_ge : ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t ≤ ∑ t ∈ Finset.Icc 1 M, g t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.mul_div_le M (p ^ d)))
      fun t _ _ => windowedGeomLag_nonneg hq0.le r A B t
  have hdec' : ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) ≤
      (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpd_rpos]
    linarith [decrement_pow_d_sum_le (d := d) (N := N) hp (g := g)
      (fun _ _ _ hab _ => windowedGeomLag_antitone hq0 hq1 hr A B hab)]
  rw [lcpTotalOffDiagSum_eq_split p d r A B (by omega) q0]
  linarith [mul_le_mul_of_nonneg_left htot_ge (div_nonneg zero_le_one hpd_rpos.le)]

/-- **Unconditional strict windowed `lcp = b - 1` total off-diagonal negativity** (`B - A ≥ r`). -/
theorem windowed_lcp_total_offdiag_neg {p d r A B : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hspan : r ≤ B - A) :
    lcpTotalOffDiagSum p d q0 r A B < 0 := by
  set M := (B - A) / r; set N := M / p ^ d; let g := windowedGeomLag q0 r A B
  have hpd_rpos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hAB : A ≤ B := by
    by_contra hlt; have : B - A = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hlt); omega
  rw [lcpTotalOffDiagSum_eq_split p d r A B (by omega) q0]
  by_cases hN1 : 1 ≤ N
  · have hpd_mul : p ^ d * r ≤ B - A :=
      le_trans (Nat.mul_le_mul_right r (le_trans (Nat.le_mul_of_pos_right _ hN1)
        (Nat.mul_div_le M (p ^ d)))) (Nat.div_mul_le_self (B - A) r)
    have hstrict_lag : g (p ^ d) < g 1 :=
      windowedGeomLag_strict_first hq0 hq1 hr (by omega) (le_trans hp (Nat.le_self_pow (by omega) p))
    have hdec' : ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) <
        (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpd_rpos]
      linarith [decrement_pow_d_sum_lt (d := d) (N := N) hp hd hN1 (g := g)
        (fun _ _ _ hab _ => windowedGeomLag_antitone hq0 hq1 hr A B hab) hstrict_lag]
    have htot_ge : ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t ≤ ∑ t ∈ Finset.Icc 1 M, g t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.mul_div_le M (p ^ d)))
        fun t _ _ => windowedGeomLag_nonneg hq0.le r A B t
    linarith [mul_le_mul_of_nonneg_left htot_ge (div_nonneg zero_le_one hpd_rpos.le)]
  · have hIcc : Finset.Icc 1 N = ∅ := by rw [Nat.eq_zero_of_not_pos (fun h => hN1 h)]; simp
    rw [hIcc, Finset.sum_empty, zero_sub]
    have hg1_pos : 0 < g 1 := by
      refine lt_of_lt_of_le (show (0 : ℝ) < if A + 1 * r ≤ B
        then q0 ^ (1 * r + 2 * (A - 1)) else 0 by
          simp only [show A + 1 * r ≤ B by omega, ↓reduceIte]; exact pow_pos hq0 _) ?_
      exact Finset.single_le_sum
        (f := fun a => if a + 1 * r ≤ B then q0 ^ (1 * r + 2 * (a - 1)) else 0)
        (fun _ _ => by split_ifs; exact pow_nonneg hq0.le _; exact le_rfl)
        (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)
    linarith [mul_pos (div_pos one_pos hpd_rpos)
      (lt_of_lt_of_le hg1_pos (Finset.single_le_sum (fun t _ => windowedGeomLag_nonneg hq0.le r A B t)
        (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩)))]

/-- **Exact `offDiagCarryCov` non-positivity for `lcp = b - 1` Syracuse prefix words.** -/
theorem syrPrefixRes_windowed_lcp_offDiagCarryCov_le_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b d r A B : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1))
    (u₀ : Fin b → ℕ) {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    offDiagCarryCov p d (Finset.Icc A B) (fun k => q0 ^ (k - 1))
      (fun k => syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ k)) (addProj p b d) ≤ 0 := by
  let f : ℕ → ℝ := fun diff =>
    (if r * p ^ d ∣ diff then (1 : ℝ) else 0) - (1 / (p : ℝ) ^ d) * (if r ∣ diff then (1 : ℝ) else 0)
  have hinner : ∀ a ∈ Finset.Icc A B, ∀ a' ∈ (Finset.Icc A B).erase a,
      q0 ^ (a - 1) * q0 ^ (a' - 1) *
        ((if syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ a) =
              syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ a') then (1 : ℝ) else 0) -
          1 / (p : ℝ) ^ d *
            (if addProj p b d (syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ a)) =
                addProj p b d (syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ a'))
              then (1 : ℝ) else 0)) =
      q0 ^ (a - 1) * q0 ^ (a' - 1) * f (if a ≤ a' then a' - a else a - a') := fun a _ a' _ => by
    congr 1; rw [addProj_syrPrefixRes, addProj_syrPrefixRes]
    by_cases hle : a ≤ a'
    · simp only [hle, ↓reduceIte, f,
        syrPrefixRes_lastStep_eq_iff hp2 (e := d) hb hr hord hnd2 u₀ hle,
        show syrPrefixRes p hp2 b b (lastStepWord hb u₀ a) =
          syrPrefixRes p hp2 b b (lastStepWord hb u₀ a') ↔ r ∣ a' - a by
          simpa using syrPrefixRes_lastStep_eq_iff hp2 (e := 0) hb hr hord hnd2 u₀ hle]
    · have hle' : a' ≤ a := by omega
      simp only [hle, ↓reduceIte, f,
        eq_comm.trans (syrPrefixRes_lastStep_eq_iff hp2 (e := d) hb hr hord hnd2 u₀ hle'),
        eq_comm.trans (show syrPrefixRes p hp2 b b (lastStepWord hb u₀ a') =
          syrPrefixRes p hp2 b b (lastStepWord hb u₀ a) ↔ r ∣ a - a' by
          simpa using syrPrefixRes_lastStep_eq_iff hp2 (e := 0) hb hr hord hnd2 u₀ hle')]
  have hstep1 := Finset.sum_congr (s₁ := Finset.Icc A B) rfl fun a ha =>
    Finset.sum_congr (s₁ := (Finset.Icc A B).erase a) rfl fun a' ha' => hinner a ha a' ha'
  have hstep2 :
      ∑ a ∈ Finset.Icc A B, ∑ a' ∈ (Finset.Icc A B).erase a,
        q0 ^ (a - 1) * q0 ^ (a' - 1) * f (if a ≤ a' then a' - a else a - a') =
      lcpTotalOffDiagSum p d q0 r A B := by
    rw [pair_sum_Icc_eq_two_mul_lag hA hr f fun diff hndvd => by
      simp [f, hndvd, show ¬ (r * p ^ d ∣ diff) from fun h => hndvd ((dvd_mul_right r _).trans h)]]
    unfold lcpTotalOffDiagSum; congr 1; exact Finset.sum_congr rfl fun t _ => by
      congr 1; dsimp only [f]
      have hd2 : r * p ^ d ∣ t * r ↔ p ^ d ∣ t := by
        rw [mul_comm t r]; exact mul_dvd_mul_iff_left (by omega : r ≠ 0)
      simp [dvd_mul_left r t, hd2]
  have heq : offDiagCarryCov p d (Finset.Icc A B) (fun k => q0 ^ (k - 1))
      (fun k => syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ k)) (addProj p b d) =
      lcpTotalOffDiagSum p d q0 r A B := by
    unfold offDiagCarryCov
    refine Eq.trans ?_ (hstep1.trans hstep2)
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr (by ext v; simp) fun v _ => by
      dsimp only
      by_cases h1 : syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ u) =
          syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ v) <;>
        by_cases h2 : addProj p b d (syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ u)) =
          addProj p b d (syrPrefixRes p hp2 b (b + d) (lastStepWord hb u₀ v)) <;>
        simp [h1, h2]
  rw [heq]; exact windowed_lcp_total_offdiag_nonpos (Fact.out : p.Prime).two_le hd hr hq0 hq1

/-! ## 2. Positive-Mass Bulk-Mode `(W_bulk)` Single-Speed Hölder Carry-Escape Step -/

/-- **Positive-mass bulk-mode `(W_bulk)` single-speed Hölder carry-escape step (direct escape
from `DE-0547`):** restricts to ANY single window `I_bulk ⊆ words` of width `J` capturing
positive unit-carry mass `≥ c_bulk > 0` (discarding low-sum pole peaks since `H_d ≥ 0`) and
invokes `SB #712` `single_speed_holder_carry_escape_step` with `δ_0 = 0`. -/
theorem bulk_mode_holder_carry_escape_step
    {p l sRef J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words I_bulk : Finset W) (hbulk_sub : I_bulk ⊆ words)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ_bulk : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb cBulk hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (hcBulk_pos : 0 < cBulk) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ_nn : ∀ c, 0 ≤ μ_bulk c)
    (hbulk_win : ∀ w ∈ I_bulk, sRef ≤ sW w ∧ sW w ≤ sRef + J)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)), ∑ w ∈ I_bulk.filter (fun w => cW w = c), π w ≤ μ_bulk c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ_bulk c) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hcBulk_mass : cBulk ≤ ∑ w ∈ I_bulk.filter (fun w => IsUnit (a - cW w)), π w)
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧ (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤ cBulk / 2) :
    (cBulk / 2) * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) * hb ≤ hchild := by
  have hτ_nn : 0 ≤ (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hchild_bulk : hb * ∑ w ∈ I_bulk.filter (fun w =>
      IsUnit (a - cW w) ∧ (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild :=
    le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hbulk_sub)
      (fun w hw _ => mul_nonneg (hπ_nn w (Finset.mem_filter.mp hw).1) hτ_nn)) hhb.le) hchild_ge
  have htail0 : ∑ w ∈ I_bulk.filter (fun w => ¬ (sRef ≤ sW w ∧ sW w ≤ sRef + J)), π w ≤ 0 := by
    rw [Finset.sum_eq_zero fun w hw => absurd (hbulk_win w (Finset.mem_filter.mp hw).1) (Finset.mem_filter.mp hw).2]
  have hstep := single_speed_holder_carry_escape_step (l := l) (sRef := sRef) (J := J) (hp2 := hp2)
    I_bulk (δ0 := 0) (c0 := cBulk) hq hq' hcSb hε hγ hcBulk_pos hhb
    (fun w hw => hπ_nn w (hbulk_sub hw)) hμ_nn hW_width htail0
    (fun c => le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
      (fun w hw _ => hπ_nn w (hbulk_sub (Finset.mem_filter.mp hw).1))) (hcond_dom c))
    hR hSB (fun w hw => hshift w (hbulk_sub hw)) hcBulk_mass hchild_bulk (by simpa only [sub_zero] using hd_large)
  simpa only [sub_zero] using hstep.2.2

/-! ## 3. Multi-Window `(W_K)` Union Single-Speed Hölder Carry-Escape Step -/

/-- Exact union bad-set cardinality bound: `|⋃_{j < K} E_j| ≤ K * |B|`. -/
theorem multi_window_bad_set_card_le {p M K : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ZMod (p ^ M)) (sTop : Fin K → ℕ) (B : Finset (ZMod (p ^ M))ˣ) :
    ((Finset.univ : Finset (Fin K)).biUnion (fun j => singleSpeedBadSet p M hp2 a (sTop j) B)).card ≤
      K * B.card :=
  calc ((Finset.univ : Finset (Fin K)).biUnion (fun j => singleSpeedBadSet p M hp2 a (sTop j) B)).card
      ≤ ∑ j : Fin K, (singleSpeedBadSet p M hp2 a (sTop j) B).card := Finset.card_biUnion_le
    _ = ∑ _j : Fin K, B.card := Finset.sum_congr rfl fun j _ => singleSpeedBadSet_card_eq p M hp2 a (sTop j) B
    _ = K * B.card := by simp

/-- Multi-window Hölder bad-mass bound incurring only the constant factor `K ^ (1 / q')`. -/
theorem multi_window_holder_bad_mass_bound {ι : Type*} [Fintype ι]
    {p K : ℕ} (hp : 0 < p) (hK : 1 ≤ K) {q q' ε γ qStar d cSb : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (E : Finset ι)
    (hR : ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hSB : (E.card : ℝ) ≤ (K : ℝ) * cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) :
    ∑ i ∈ E, μ i ≤ (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ ((γ - qStar * ε / 2) * d / q') := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := single_speed_holder_bad_mass_bound hp hq hq' (mul_pos hK_pos hcSb) hμ E hR hSB
  rwa [Real.mul_rpow hK_pos.le hcSb.le] at h

/-- Multi-window Hölder bad-mass decay when `γ ≤ qStar * ε / 4` (constant factor `K ^ (1 / q')`). -/
theorem multi_window_holder_bad_mass_decay {ι : Type*} [Fintype ι]
    {p K : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K) {q q' ε γ qStar d cSb : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hd : 0 ≤ d) (hγ : γ ≤ qStar * ε / 4)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (E : Finset ι)
    (hR : ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d))
    (hSB : (E.card : ℝ) ≤ (K : ℝ) * cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d)) :
    ∑ i ∈ E, μ i ≤ (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := single_speed_holder_bad_mass_decay hp hq hq' (mul_pos hK_pos hcSb) hd hγ hμ E hR hSB
  rwa [Real.mul_rpow hK_pos.le hcSb.le] at h

/-- **Multi-window `(W_K)` union single-speed Hölder carry-escape step (direct escape from
`DE-0547`):** a union of `K ≥ 1` windows `[sRef j, sRef j + J]` with combined tail `δ_0 < c_0`
incurs only the constant factor `K ^ (1 / q')` on the bad-mass decay bound. -/
theorem multi_window_holder_carry_escape_step
    {p l K J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} (hK : 1 ≤ K) {sRef : Fin K → ℕ}
    {W : Type*} (words : Finset W) {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb c0 δ0 hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (_hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (_hδ0 : δ0 < c0) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ_nn : ∀ c, 0 ≤ μ c)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hW_tail : ∑ w ∈ words.filter (fun w => ¬ ∃ j : Fin K, sRef j ≤ sW w ∧ sW w ≤ sRef j + J), π w ≤ δ0)
    (hcond_dom : ∀ c : ZMod (p ^ (l + 2)),
      ∑ w ∈ words.filter (fun w => (∃ j : Fin K, sRef j ≤ sW w ∧ sW w ≤ sRef j + J) ∧ cW w = c), π w ≤ μ c)
    (hR : ∑ c : ZMod (p ^ (l + 2)), (μ c) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hc0 : c0 ≤ ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w)
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧ (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') *
        (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤ (c0 - δ0) / 2) :
    let d : ℝ := ((l + 2 : ℕ) : ℝ); let τ : ℝ := (p : ℝ) ^ (-(ε * d))
    let Eunion : Finset (ZMod (p ^ (l + 2))) := (Finset.univ : Finset (Fin K)).biUnion fun j =>
      singleSpeedBadSet p (l + 2) hp2 a (sRef j + J) (syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((2 : ℝ) ^ J * τ))
    (∀ w ∈ words.filter (fun w =>
        (IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ) ∧
        (∃ j : Fin K, sRef j ≤ sW w ∧ sW w ≤ sRef j + J)), cW w ∈ Eunion) ∧
    (∑ w ∈ words.filter (fun w => IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ),
      π w ≤ δ0 + (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d)) ∧
    ((c0 - δ0) / 2) * (p : ℝ) ^ (-(ε * d)) * hb ≤ hchild := by
  intro d τ Eunion
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_nn : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hBsub : syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((2 : ℝ) ^ J * τ) ⊆
      syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * d / 2))) :=
    syrColdSet_mono p (threshold_mul_two_pow_le hp_pos hW_width)
  have hE_card : (Eunion.card : ℝ) ≤ (K : ℝ) * cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d) := by
    have hnat : Eunion.card ≤ K * (syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * d / 2)))).card :=
      (by dsimp only [Eunion]; exact multi_window_bad_set_card_le hp2 a (fun j => sRef j + J) _ :
        Eunion.card ≤ K * _).trans (Nat.mul_le_mul_left K (Finset.card_le_card hBsub))
    have h2 : (Eunion.card : ℝ) ≤ (K : ℝ) * ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1)
        ((p : ℝ) ^ (-(ε * d / 2)))).card : ℝ) := by
      simpa only [Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr hnat
    linarith [mul_le_mul_of_nonneg_left hSB hK_pos.le]
  have hbad_holder := multi_window_holder_bad_mass_decay (Fact.out : p.Prime).one_le hK hq hq'
    hcSb (Nat.cast_nonneg _) hγ hμ_nn Eunion hR hE_card
  let inUnion : W → Prop := fun w => ∃ j : Fin K, sRef j ≤ sW w ∧ sW w ≤ sRef j + J
  let isBad : W → Prop := fun w => IsUnit (a - cW w) ∧ syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w) ≤ τ
  have hbad_pull : ∀ w ∈ words.filter (fun w => isBad w ∧ inUnion w), cW w ∈ Eunion := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hmem, ⟨hunit, hcold⟩, ⟨j, hlo, hhi⟩⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by
      simpa [inv_inv] using singleSpeed_window_pullback_mem p (l := l) (hp2 := hp2)
        (q := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) hτ_nn a (cW w) hlo hhi
        (hshift w hmem hunit) ((mem_syrColdSet_iff p).mpr hcold)⟩
  have hin_le : ∑ w ∈ words.filter (fun w => isBad w ∧ inUnion w), π w ≤ ∑ c ∈ Eunion, μ c := by
    rw [← Finset.sum_fiberwise_of_maps_to hbad_pull]
    exact Finset.sum_le_sum fun c _ => (Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1.1, hw.1.2.2, hw.2⟩)
      (fun w hw _ => hπ_nn w (Finset.mem_filter.mp hw).1)).trans (hcond_dom c)
  have hout_le : ∑ w ∈ words.filter (fun w => isBad w ∧ ¬ inUnion w), π w ≤ δ0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
      (fun w hw _ => hπ_nn w (Finset.mem_filter.mp hw).1)).trans hW_tail
  have hbad_split : ∑ w ∈ words.filter isBad, π w =
      ∑ w ∈ words.filter (fun w => isBad w ∧ inUnion w), π w +
      ∑ w ∈ words.filter (fun w => isBad w ∧ ¬ inUnion w), π w := by
    rw [← Finset.sum_filter_add_sum_filter_not (words.filter isBad) inUnion]
    congr 1 <;> exact Finset.sum_congr (by ext w; simp [and_assoc]) (fun _ _ => rfl)
  have hbad_bound : ∑ w ∈ words.filter isBad, π w ≤
      δ0 + (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) := by
    have hb' : ∑ i ∈ Eunion, μ i ≤
        (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * d) := hbad_holder
    linarith
  refine ⟨hbad_pull, hbad_bound, ?_⟩
  let isGood : W → Prop := fun w => IsUnit (a - cW w) ∧ τ < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)
  have hunit_split : ∑ w ∈ words.filter (fun w => IsUnit (a - cW w)), π w =
      ∑ w ∈ words.filter isGood, π w + ∑ w ∈ words.filter isBad, π w := by
    rw [← Finset.sum_filter_add_sum_filter_not (words.filter fun w => IsUnit (a - cW w))
      (fun w => τ < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w))]
    congr 1
    · exact Finset.sum_congr (by ext w; simp [isGood, and_assoc]) (fun _ _ => rfl)
    · exact Finset.sum_congr (by ext w; simp [isBad, not_lt, and_assoc]) (fun _ _ => rfl)
  have hgood_ge : (c0 - δ0) / 2 ≤ ∑ w ∈ words.filter isGood, π w := by linarith
  calc ((c0 - δ0) / 2) * τ * hb
      ≤ (∑ w ∈ words.filter isGood, π w) * τ * hb :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgood_ge hτ_nn) hhb.le
    _ = hb * ∑ w ∈ words.filter isGood, π w * τ := by rw [Finset.sum_mul]; ring
    _ ≤ hchild := hchild_ge

/-! ## 4. Non-Vacuity Witnesses (`example : ∃ ...`) -/

/-- Witness 1: Strict negativity at `p = 3, r = 2` on `[1, 4]` (`q0 = 1/2`), contrasting `SB #677`. -/
example : lcpShellOffDiagSum 3 1 (1 / 2) 2 1 4 < 0 ∧
    lcpTotalOffDiagSum 3 1 (1 / 2) 2 1 4 < 0 ∧ 0 < sb677LcpLastStepRatio (1 / 4) :=
  ⟨windowed_lcp_shell_offdiag_neg (p := 3) (e := 1) (r := 2) (A := 1) (B := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    windowed_lcp_total_offdiag_neg (p := 3) (d := 1) (r := 2) (A := 1) (B := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sb677LcpLastStepRatio_pos (by norm_num) (by norm_num)⟩

/-- Witness 2: Bimodal law where a single window spans width `12 ≥ 10`, yet `K = 2` width-`0`
windows capture mass `1` and `I_bulk = {1}` captures `c_bulk = 1/2 > 0`. -/
example : ∃ (sW : Fin 2 → ℕ) (π : Fin 2 → ℝ) (sRef : Fin 2 → ℕ) (I_bulk : Finset (Fin 2)),
    10 ≤ sW 1 - sW 0 ∧ (∀ w : Fin 2, ∃ j : Fin 2, sRef j ≤ sW w ∧ sW w ≤ sRef j + 0) ∧
    (∑ w ∈ I_bulk, π w = 1 / 2) ∧ (∀ w ∈ I_bulk, sRef 1 ≤ sW w ∧ sW w ≤ sRef 1 + 0) :=
  ⟨![2, 14], ![1 / 2, 1 / 2], ![2, 14], {1}, by decide,
    fun w => ⟨w, by fin_cases w <;> simp, by fin_cases w <;> simp⟩,
    by simp, fun w hw => by simp [Finset.mem_singleton.mp hw]⟩

/-- Witness 3: Unconditional `offDiagCarryCov ≤ 0` on `syrPrefixRes` at `p = 3, r = 2, b = 2, d = 1`. -/
example : let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    offDiagCarryCov 3 1 (Finset.Icc 1 5) (fun k => (1 / 2 : ℝ) ^ (k - 1))
      (fun k => syrPrefixRes 3 (by norm_num) 2 3 (lastStepWord (by norm_num) ![1, 1] k))
      (addProj 3 2 1) ≤ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    have hm1 : m = 1 := by omega
    rw [hm1]; decide
  exact syrPrefixRes_windowed_lcp_offDiagCarryCov_le_zero (p := 3) (by norm_num)
    (b := 2) (d := 1) (r := 2) (A := 1) (B := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hord (by norm_num)
    ![1, 1] (by norm_num) (by norm_num)

/-! ## 5. Principal Theorem (`SB #716`) -/

/-- **Principal Theorem (`SB #716`, `KrasikovMultiWindowHolderAndLastStepAntiCollisionCore`):**
Unconditional, non-closing Side-A synthesis escaping `DE-0547` and completing exact windowed
`lcp = b - 1` last-step anti-collision (`collatz_conjecture_closed = false`). -/
theorem krasikov_multi_window_holder_and_last_step_anti_collision_core :
    (∀ (p e N : ℕ), 2 ≤ p → 1 ≤ e → ∀ (g : ℕ → ℝ),
      (∀ a b, 1 ≤ a → a ≤ b → b ≤ p ^ e * N → g b ≤ g a) →
      ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
        ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s) ≤ 0) ∧
    (∀ (p e d : ℕ), 2 ≤ p → 1 ≤ e → 1 ≤ d → ∀ (x : ℝ), 0 < x → x < 1 →
      exactLcpLastStepShellRatio p x e < 0 ∧ exactLcpLastStepTotalRatio p d x < 0 ∧
      0 < sb677LcpLastStepRatio x) ∧
    (exactLcpLastStepShellRatio 3 (1 / 4) 1 = -2 / 7 ∧
      exactLcpLastStepShellRatio 3 (1 / 16) 1 = -6 / 91 ∧
      exactLcpLastStepShellRatio 5 (1 / 16) 1 = -466 / 13981 ∧
      exactLcpLastStepShellRatio 3 (1 / 4) 1 < exactLcpLastStepShellRatio 3 (1 / 16) 1 ∧
      exactLcpLastStepShellRatio 3 (1 / 4) 1 < exactLcpLastStepShellRatio 5 (1 / 16) 1) ∧
    (∀ (p a : ℕ), p.Prime → p ≠ 2 → 1 ≤ a → p ∣ a - 1 → ¬ (p ^ 2 ∣ a - 1) →
      ∀ (e t : ℕ), 1 ≤ t → (p ^ (1 + e) ∣ a ^ t - 1 ↔ p ^ e ∣ t)) ∧
    (∀ (p e d r A B : ℕ), 2 ≤ p → 1 ≤ e → 1 ≤ d → 1 ≤ r → ∀ (q0 : ℝ), 0 < q0 → q0 < 1 →
      lcpShellOffDiagSum p e q0 r A B ≤ 0 ∧ lcpTotalOffDiagSum p d q0 r A B ≤ 0) ∧
    (∀ (p M K : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod (p ^ M))
        (sTop : Fin K → ℕ) (B : Finset (ZMod (p ^ M))ˣ),
      ((Finset.univ : Finset (Fin K)).biUnion (fun j => singleSpeedBadSet p M hp2 a (sTop j) B)).card ≤
        K * B.card) ∧
    (∀ (ι : Type*) [Fintype ι] (p K : ℕ), 0 < p → 1 ≤ K →
      ∀ (q q' ε γ qStar d cSb : ℝ), 1 < q → q' = q / (q - 1) → 0 < cSb →
      ∀ (μ : ι → ℝ), (∀ i, 0 ≤ μ i) → ∀ (E : Finset ι),
      ∑ i : ι, (μ i) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) →
      (E.card : ℝ) ≤ (K : ℝ) * cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * d) →
      ∑ i ∈ E, μ i ≤ (K : ℝ) ^ (1 / q') * cSb ^ (1 / q') * (p : ℝ) ^ ((γ - qStar * ε / 2) * d / q')) :=
  ⟨fun _ _ _ hp he _ hanti => decrement_shell_e_nonpos hp he hanti,
    fun _ _ _ hp he hd _ hx0 hx1 =>
      ⟨exactLcpLastStepShellRatio_neg hp he hx0 hx1, exactLcpLastStepTotalRatio_neg hp hd hx0 hx1,
        sb677LcpLastStepRatio_pos hx0 hx1⟩,
    let h := exactLcpLastStepShellRatio_four_regime_values; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    fun _ _ hp hp2 ha hd1 hd2 _ _ ht => odd_prime_nonwieferich_lte hp hp2 ha hd1 hd2 ht,
    fun _ _ _ _ _ _ hp he hd hr _ hq0 hq1 =>
      ⟨windowed_lcp_shell_offdiag_nonpos hp he hr hq0 hq1, windowed_lcp_total_offdiag_nonpos hp hd hr hq0 hq1⟩,
    fun _ _ _ _ hp2 a sTop B => multi_window_bad_set_card_le hp2 a sTop B,
    fun _ _ _ _ hp hK _ _ _ _ _ _ _ hq hq' hcSb _ hμ E hR hSB =>
      multi_window_holder_bad_mass_bound hp hK hq hq' hcSb hμ E hR hSB⟩

end CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore

/- APAF Bioinformatics | KrasikovMultiWindowHolderAndLastStepAntiCollisionCore.lean | Approved | 2026-12-28 -/
