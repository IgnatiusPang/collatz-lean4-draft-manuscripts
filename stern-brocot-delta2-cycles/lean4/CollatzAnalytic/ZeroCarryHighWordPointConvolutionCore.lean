/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.TwoBucketPairCarryForcing

/-!
# Zero-Carry High-Word Point Convolution, Korobov `<3> mod 2^M`, & `DE-0118` Barrier (`Track 51C` Part 1)

Formalises Track 51C Part 1:
1. **`zero_carry_high_word_point_convolution`:** Splitting a `K + M` word at `S₁ = K` gives
   zero binary carry out of the bottom `K` bits (`y₀ % 2^K = α₁ % 2^K`), exact `ZMod (2^M)`
   high-word point convolution `(y₀ / 2^K : ZMod (2^M)) = (α₁ / 2^K : ZMod (2^M)) + (inv3ZMod M)^A₁ * V`,
   and the exact dyadic shell equivalence `[2^K, 2^(K+1)) ↔ highWord = 1`.
2. **`korobov_three_pow_orthogonality_and_m3_sharpness`:** Proves exact full-period Korobov
   exponential sum vanishing `∑ a < 2^(M - 2), eZMod M (ξ * (inv3ZMod M)^a) = 0` for all `M ≥ 4`
   and odd `ξ`, and exact sharpness at `M = 3` (`‖sum‖^2 = 2`).
3. **`de0118_factorised_cauchy_schwarz_minimax_barrier`:** Formalises `DE-0118`: any factorised
   Cauchy-Schwarz / `L²` bound `max ((h/2)(K+M), h(K+M) - M)` has minimax floor
   `h / (2 - h) > 81 / 100`.
-/

namespace CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore

open scoped BigOperators
open Real
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.TwoBucketPairCarryForcing

private instance instNeZeroTwoPowZC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Zero-Carry High-Word Point Convolution in `ZMod (2 ^ M)` -/

theorem zero_carry_high_word_point_convolution (K M : ℕ) (_hK : 1 ≤ K) (hM : 1 ≤ M)
    (w : ℕ → Bool) :
    let y₀ : ℕ := (wordLift (K + M) w).val
    let A₁ : ℕ := onesTotal K w
    let α₁ : ℕ := (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))).val
    y₀ % 2 ^ K = α₁ % 2 ^ K ∧
    y₀ % 2 ^ K = (wordLift K w).val ∧
    ((y₀ / 2 ^ K : ℕ) : ZMod (2 ^ M)) =
      ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w) ∧
    ((2 ^ K ≤ y₀ ∧ y₀ < 2 ^ (K + 1)) ↔
      ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w) = 1) := by
  intro y₀ A₁ α₁
  have hbi := bilinear_prefix_suffix_wordC_and_carry_convolution K M w
  rcases hbi with ⟨hA, _hC, hconv⟩
  have hlin := wordLift_linear_eq_zero (K + M) w
  rw [hA] at hlin
  obtain ⟨hmod, hhigh, hshell⟩ := hconv y₀ hlin
  have hα_K : α₁ % 2 ^ K = (wordLift K w).val := by
    have hdvd_α₁ : 2 ^ (K + M) ∣ 3 ^ A₁ * α₁ + wordC K w := by
      have hz : ((3 ^ A₁ * α₁ + wordC K w : ℕ) : ZMod (2 ^ (K + M))) = 0 := by
        dsimp [α₁]; push_cast; rw [ZMod.natCast_zmod_val]
        calc (3 : ZMod (2 ^ (K + M))) ^ A₁ * (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))) +
              (wordC K w : ZMod (2 ^ (K + M)))
            = -(((3 : ZMod (2 ^ (K + M))) ^ A₁ * (inv3ZMod (K + M)) ^ A₁) *
                (wordC K w : ZMod (2 ^ (K + M)))) + (wordC K w : ZMod (2 ^ (K + M))) := by ring
          _ = -(1 * (wordC K w : ZMod (2 ^ (K + M)))) + (wordC K w : ZMod (2 ^ (K + M))) := by
              rw [inv3_pow_cancel]
          _ = 0 := by ring
      exact (ZMod.natCast_eq_zero_iff _ (2 ^ (K + M))).mp hz
    have hdvdK : 2 ^ K ∣ 3 ^ A₁ * α₁ + wordC K w :=
      dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right K M)) hdvd_α₁
    have hzK : (3 : ZMod (2 ^ K)) ^ A₁ * (α₁ : ZMod (2 ^ K)) + (wordC K w : ZMod (2 ^ K)) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ (2 ^ K)).mpr hdvdK
      push_cast at h0; exact h0
    have hwl := wordLift_linear_eq_zero K w
    have hwl' : (3 : ZMod (2 ^ K)) ^ A₁ * wordLift K w + (wordC K w : ZMod (2 ^ K)) = 0 := by
      simpa [A₁, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hwl
    have h3 : (3 : ZMod (2 ^ K)) ^ A₁ * ((α₁ : ZMod (2 ^ K)) - wordLift K w) = 0 := by
      calc (3 : ZMod (2 ^ K)) ^ A₁ * ((α₁ : ZMod (2 ^ K)) - wordLift K w)
          = ((3 : ZMod (2 ^ K)) ^ A₁ * (α₁ : ZMod (2 ^ K)) + (wordC K w : ZMod (2 ^ K))) -
            ((3 : ZMod (2 ^ K)) ^ A₁ * wordLift K w + (wordC K w : ZMod (2 ^ K))) := by ring
        _ = 0 := by rw [hzK, hwl', sub_self]
    have hmul := congrArg (fun z : ZMod (2 ^ K) => (inv3ZMod K) ^ A₁ * z) h3
    simp only [mul_zero] at hmul
    have hcancel : (inv3ZMod K) ^ A₁ * ((3 : ZMod (2 ^ K)) ^ A₁ * ((α₁ : ZMod (2 ^ K)) - wordLift K w)) =
        (α₁ : ZMod (2 ^ K)) - wordLift K w := by
      calc (inv3ZMod K) ^ A₁ * ((3 : ZMod (2 ^ K)) ^ A₁ * ((α₁ : ZMod (2 ^ K)) - wordLift K w))
          = ((3 : ZMod (2 ^ K)) ^ A₁ * (inv3ZMod K) ^ A₁) * ((α₁ : ZMod (2 ^ K)) - wordLift K w) := by ring
        _ = (α₁ : ZMod (2 ^ K)) - wordLift K w := by rw [inv3_pow_cancel, one_mul]
    rw [hcancel] at hmul
    have hcast_eq : (α₁ : ZMod (2 ^ K)) = wordLift K w := sub_eq_zero.mp hmul
    have hv := congrArg ZMod.val hcast_eq
    simpa [ZMod.val_natCast] using hv
  have hV_val : ((-((inv3ZMod M) ^ onesTotal M (shiftWord K w) *
      (wordC M (shiftWord K w) : ZMod (2 ^ M)))).val : ZMod (2 ^ M)) =
      wordLift M (shiftWord K w) := by
    rw [ZMod.natCast_zmod_val]; rfl
  rw [hV_val] at hhigh
  refine ⟨hmod, hmod.trans hα_K, hhigh, ?_⟩
  rw [← hhigh]
  have hy_lt : y₀ < 2 ^ (K + M) := ZMod.val_lt _
  have hy_div_lt : y₀ / 2 ^ K < 2 ^ M := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) K), mul_comm, ← pow_add]
    exact hy_lt
  have h1M : 1 < 2 ^ M := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have h2K1 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ, mul_comm]
  have hdm := Nat.div_add_mod y₀ (2 ^ K)
  have hmod_lt : y₀ % 2 ^ K < 2 ^ K := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) K)
  constructor
  · rintro ⟨hlo, hhi⟩
    have hq1 : y₀ / 2 ^ K = 1 := by nlinarith
    rw [hq1]; norm_num
  · intro h1
    have hv := congrArg ZMod.val h1
    have : Fact (1 < 2 ^ M) := ⟨h1M⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_div_lt, ZMod.val_one] at hv
    constructor <;> nlinarith

/-! ## 2. Korobov `<3> mod 2^M` Exponential Orthogonality (`M ≥ 4`) & `M = 3` Sharpness -/

private lemma three_pow_two_pow_sub3_cong :
    ∀ M : ℕ, 4 ≤ M → ∃ m : ℕ, 3 ^ (2 ^ (M - 3)) = 1 + 2 ^ (M - 1) + m * 2 ^ M
  | 4, _ => ⟨0, by decide⟩
  | M + 1, hM => by
    by_cases h4 : 4 ≤ M
    · rcases three_pow_two_pow_sub3_cong M h4 with ⟨m, hm⟩
      have hexp1 : M + 1 - 3 = (M - 3) + 1 := by omega
      have hexp2 : 2 ^ (M - 1) * 2 ^ (M - 1) = 2 ^ (M - 3) * 2 ^ (M + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hexp3 : 2 ^ (M - 1) * 2 ^ M = 2 ^ (M - 2) * 2 ^ (M + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hexp4 : 2 ^ M * 2 ^ M = 2 ^ (M - 1) * 2 ^ (M + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      refine ⟨2 ^ (M - 3) + m + 2 * m * 2 ^ (M - 2) + m ^ 2 * 2 ^ (M - 1), ?_⟩
      rw [hexp1, pow_succ, mul_two, pow_add, hm]
      have h2M : 2 * 2 ^ (M - 1) = 2 ^ M := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2M1 : 2 * 2 ^ M = 2 ^ (M + 1) := by rw [← pow_succ']
      calc (1 + 2 ^ (M - 1) + m * 2 ^ M) * (1 + 2 ^ (M - 1) + m * 2 ^ M)
          = 1 + (2 * 2 ^ (M - 1)) + (2 ^ (M - 1) * 2 ^ (M - 1)) +
              m * (2 * 2 ^ M) + 2 * m * (2 ^ (M - 1) * 2 ^ M) + m ^ 2 * (2 ^ M * 2 ^ M) := by ring
        _ = 1 + 2 ^ M + (2 ^ (M - 3) + m + 2 * m * 2 ^ (M - 2) + m ^ 2 * 2 ^ (M - 1)) * 2 ^ (M + 1) := by
            rw [h2M, h2M1, hexp2, hexp3, hexp4]; ring
    · have hM4 : M + 1 = 4 := by omega
      rw [hM4]; exact ⟨0, by decide⟩

private lemma zmod_odd_mul_half_pow {M : ℕ} (hM : 1 ≤ M) {u : ZMod (2 ^ M)}
    (hu : u.val % 2 = 1) :
    u * (2 : ZMod (2 ^ M)) ^ (M - 1) = (2 : ZMod (2 ^ M)) ^ (M - 1) := by
  have h2M : (2 : ZMod (2 ^ M)) ^ M = 0 := by
    calc (2 : ZMod (2 ^ M)) ^ M = ((2 ^ M : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self _
  have hmul : (2 : ZMod (2 ^ M)) * (2 : ZMod (2 ^ M)) ^ (M - 1) = 0 := by
    rw [← pow_succ', Nat.sub_add_cancel hM, h2M]
  have hu_decomp : u = ((2 * (u.val / 2) : ℕ) : ZMod (2 ^ M)) + 1 := by
    have hd := (Nat.div_add_mod u.val 2).symm
    rw [hu] at hd
    conv_lhs => rw [← ZMod.natCast_zmod_val u, hd]
    push_cast; rfl
  rw [hu_decomp, add_mul, one_mul]
  have hz : ((2 * (u.val / 2) : ℕ) : ZMod (2 ^ M)) * (2 : ZMod (2 ^ M)) ^ (M - 1) = 0 := by
    push_cast
    calc ((2 : ZMod (2 ^ M)) * ((u.val / 2 : ℕ) : ZMod (2 ^ M))) * (2 : ZMod (2 ^ M)) ^ (M - 1)
        = ((u.val / 2 : ℕ) : ZMod (2 ^ M)) * (2 * (2 : ZMod (2 ^ M)) ^ (M - 1)) := by ring
      _ = ((u.val / 2 : ℕ) : ZMod (2 ^ M)) * 0 := by rw [hmul]
      _ = 0 := mul_zero _
  rw [hz, zero_add]

private lemma inv3ZMod_val_odd_zc {L : ℕ} (hL : 1 ≤ L) : (inv3ZMod L).val % 2 = 1 := by
  have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
  have hmod := congrArg (fun z : ZMod (2 ^ L) => z.val % 2) (three_inv3_cancel L)
  have h3d : (3 : ZMod (2 ^ L)).val % 2 = 1 := by
    show ((3 : ℕ) : ZMod (2 ^ L)).val % 2 = 1
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd 3 (dvd_pow_self 2 (by omega))]
  have h3v : ((3 : ZMod (2 ^ L)) * inv3ZMod L).val % 2 = (3 * (inv3ZMod L).val) % 2 := by
    rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, h3d]; omega
  rw [ZMod.val_one] at hmod; omega

private lemma zmod_odd_pow_zc {L : ℕ} (hL : 1 ≤ L) {u : ZMod (2 ^ L)} (hu : u.val % 2 = 1) :
    ∀ k : ℕ, (u ^ k).val % 2 = 1
  | 0 => by
    have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
    simp [ZMod.val_one]
  | k + 1 => by
    rw [pow_succ, ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)),
      Nat.mul_mod, zmod_odd_pow_zc hL hu k, hu]

private lemma eZMod_half_pow {M : ℕ} (hM : 1 ≤ M) :
    eZMod M ((2 : ZMod (2 ^ M)) ^ (M - 1)) = -1 := by
  have hlt : 2 ^ (M - 1) < 2 ^ M := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hval : ((2 : ZMod (2 ^ M)) ^ (M - 1)).val = 2 ^ (M - 1) := by
    have hcast : ((2 : ZMod (2 ^ M)) ^ (M - 1)) = ((2 ^ (M - 1) : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold eZMod
  rw [hval]
  have hpow : (2 ^ M : ℂ) = 2 * (2 ^ (M - 1) : ℂ) := by
    have : (2 : ℕ) ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM]
    exact_mod_cast this
  have hne : (2 ^ (M - 1) : ℂ) ≠ 0 := by
    have hp : (0 : ℕ) < 2 ^ (M - 1) := pow_pos (by decide : 0 < 2) (M - 1)
    exact_mod_cast hp.ne'
  have harg : -((2 : ℂ) * Real.pi * Complex.I * ((2 ^ (M - 1) : ℕ) : ℂ) / ((2 ^ M : ℕ) : ℂ)) =
      -(Real.pi * Complex.I) := by
    push_cast [hpow]; field_simp [hne]
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem korobov_three_pow_orthogonality_and_m3_sharpness :
    (∀ (M : ℕ) (ξ : ZMod (2 ^ M)), 4 ≤ M → ξ.val % 2 = 1 →
      ∑ a ∈ Finset.range (2 ^ (M - 2)), eZMod M (ξ * (inv3ZMod M) ^ a) = 0) ∧
    (‖∑ a ∈ Finset.range 2, eZMod 3 ((1 : ZMod (2 ^ 3)) * (inv3ZMod 3) ^ a)‖ ^ 2 = 2) := by
  constructor
  · intro M ξ hM hξ_odd
    have hM1 : 1 ≤ M := by omega
    rcases three_pow_two_pow_sub3_cong M hM with ⟨m, hm⟩
    have hcast : (3 : ZMod (2 ^ M)) ^ (2 ^ (M - 3)) = 1 + (2 : ZMod (2 ^ M)) ^ (M - 1) := by
      have h0 : ((3 ^ (2 ^ (M - 3)) : ℕ) : ZMod (2 ^ M)) =
          ((1 + 2 ^ (M - 1) + m * 2 ^ M : ℕ) : ZMod (2 ^ M)) := congrArg _ hm
      push_cast at h0
      have h2M : (2 : ZMod (2 ^ M)) ^ M = 0 := by
        calc (2 : ZMod (2 ^ M)) ^ M = ((2 ^ M : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
          _ = 0 := ZMod.natCast_self _
      rw [h2M, mul_zero, add_zero] at h0
      exact h0
    have hinv_odd : ∀ k : ℕ, ((inv3ZMod M) ^ k).val % 2 = 1 :=
      zmod_odd_pow_zc hM1 (inv3ZMod_val_odd_zc hM1)
    have hstep_inv : (inv3ZMod M) ^ (2 ^ (M - 3)) = 1 + (2 : ZMod (2 ^ M)) ^ (M - 1) := by
      have h1 : (inv3ZMod M) ^ (2 ^ (M - 3)) * ((3 : ZMod (2 ^ M)) ^ (2 ^ (M - 3))) = 1 := by
        rw [mul_comm, inv3_pow_cancel]
      rw [hcast, mul_add, mul_one, zmod_odd_mul_half_pow hM1 (hinv_odd _)] at h1
      have hhalf2 : (2 : ZMod (2 ^ M)) ^ (M - 1) + (2 : ZMod (2 ^ M)) ^ (M - 1) = 0 := by
        have h2M : (2 : ZMod (2 ^ M)) ^ M = 0 := by
          calc (2 : ZMod (2 ^ M)) ^ M = ((2 ^ M : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
            _ = 0 := ZMod.natCast_self _
        calc (2 : ZMod (2 ^ M)) ^ (M - 1) + (2 : ZMod (2 ^ M)) ^ (M - 1)
            = 2 * (2 : ZMod (2 ^ M)) ^ (M - 1) := by ring
          _ = (2 : ZMod (2 ^ M)) ^ M := by rw [← pow_succ', Nat.sub_add_cancel hM1]
          _ = 0 := h2M
      calc (inv3ZMod M) ^ (2 ^ (M - 3))
          = ((inv3ZMod M) ^ (2 ^ (M - 3)) + (2 : ZMod (2 ^ M)) ^ (M - 1)) - (2 : ZMod (2 ^ M)) ^ (M - 1) := by ring
        _ = 1 - (2 : ZMod (2 ^ M)) ^ (M - 1) := by rw [h1]
        _ = 1 + (2 : ZMod (2 ^ M)) ^ (M - 1) - ((2 : ZMod (2 ^ M)) ^ (M - 1) + (2 : ZMod (2 ^ M)) ^ (M - 1)) := by ring
        _ = 1 + (2 : ZMod (2 ^ M)) ^ (M - 1) := by rw [hhalf2, sub_zero]
    have hsplit : 2 ^ (M - 2) = 2 ^ (M - 3) + 2 ^ (M - 3) := by
      rw [show M - 2 = (M - 3) + 1 by omega, pow_succ, mul_two]
    rw [hsplit, Finset.sum_range_add]
    have hneg : ∀ a : ℕ, eZMod M (ξ * (inv3ZMod M) ^ (2 ^ (M - 3) + a)) =
        -eZMod M (ξ * (inv3ZMod M) ^ a) := fun a => by
      have ha_odd : (ξ * (inv3ZMod M) ^ a).val % 2 = 1 := by
        rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)),
          Nat.mul_mod, hξ_odd, hinv_odd a]
      have harg : ξ * (inv3ZMod M) ^ (2 ^ (M - 3) + a) =
          ξ * (inv3ZMod M) ^ a + (2 : ZMod (2 ^ M)) ^ (M - 1) := by
        calc ξ * (inv3ZMod M) ^ (2 ^ (M - 3) + a)
            = (ξ * (inv3ZMod M) ^ a) * (inv3ZMod M) ^ (2 ^ (M - 3)) := by rw [pow_add]; ring
          _ = (ξ * (inv3ZMod M) ^ a) * (1 + (2 : ZMod (2 ^ M)) ^ (M - 1)) := by rw [hstep_inv]
          _ = ξ * (inv3ZMod M) ^ a + (ξ * (inv3ZMod M) ^ a) * (2 : ZMod (2 ^ M)) ^ (M - 1) := by ring
          _ = ξ * (inv3ZMod M) ^ a + (2 : ZMod (2 ^ M)) ^ (M - 1) := by
              rw [zmod_odd_mul_half_pow hM1 ha_odd]
      rw [harg, eZMod_add, eZMod_half_pow hM1]; ring
    simp_rw [hneg, Finset.sum_neg_distrib, add_neg_cancel]
  · have hinv3 : inv3ZMod 3 = 3 := by
      have h3 : (3 : ZMod (2 ^ 3)) * 3 = 1 := by decide
      calc inv3ZMod 3 = inv3ZMod 3 * ((3 : ZMod (2 ^ 3)) * 3) := by rw [h3, mul_one]
        _ = ((3 : ZMod (2 ^ 3)) * inv3ZMod 3) * 3 := by ring
        _ = 3 := by rw [three_inv3_cancel, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_mul, one_mul, hinv3]
    have he3 : (3 : ZMod (2 ^ 3)) = 1 + 2 := by decide
    rw [he3, eZMod_add]
    have he2 : eZMod 3 2 = -Complex.I := by
      unfold eZMod
      have h2v : (2 : ZMod (2 ^ 3)).val = 2 := by decide
      rw [h2v]
      have harg : -((2 : ℂ) * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((2 ^ 3 : ℕ) : ℂ)) =
          -(Real.pi / 2 * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [he2]
    have hfac : eZMod 3 1 + eZMod 3 1 * (-Complex.I) = eZMod 3 1 * (1 - Complex.I) := by ring
    rw [hfac, norm_mul, norm_eZMod, one_mul, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; norm_num

/-! ## 3. `DE-0118`: Factorised Cauchy-Schwarz / `L²` Minimax Ceiling at `0.904681 > 0.81` -/

theorem de0118_factorised_cauchy_schwarz_minimax_barrier :
    let h := binEntropy (Real.log 2 / Real.log 3)
    (81 / 100 : ℝ) < h / (2 - h) ∧
    ∀ K M : ℝ, 0 < K → 0 ≤ M →
      (h / (2 - h)) * K ≤ max ((h / 2) * (K + M)) (h * (K + M) - M) := by
  intro h
  have h18 : (18 / 19 : ℝ) < h := two_bucket_low_switch_strict_subentropy_bound.1.2
  have hh0 : 0 < h := by linarith
  have h20 : h < 1 := by
    have hbd := binEntropy_p0_bounds.2
    have hmul : (10526 / 10000 : ℝ) * h < 1 := (lt_div_iff₀ hh0).mp hbd
    linarith
  have h2mh : 0 < 2 - h := by linarith
  have hfloor_lt : (81 / 100 : ℝ) < h / (2 - h) := by
    rw [lt_div_iff₀ h2mh]; nlinarith
  refine ⟨hfloor_lt, fun K M _hK _hM => ?_⟩
  set a := (h / 2) * (K + M)
  set b := h * (K + M) - M
  have hh0 : 0 < h := by linarith
  have h1h : 0 < 1 - h := by linarith
  have hcomb : ((1 - h) * a + (h / 2) * b) = ((2 - h) / 2) * ((h / (2 - h)) * K) := by
    have h2ne : 2 - h ≠ 0 := h2mh.ne'
    dsimp [a, b]; field_simp [h2ne]; ring
  have hle_max : (1 - h) * a + (h / 2) * b ≤ ((2 - h) / 2) * max a b := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) h1h.le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) (by positivity : 0 ≤ h / 2)
    linarith
  rw [hcomb] at hle_max
  exact le_of_mul_le_mul_left hle_max (by positivity)

end CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore

-- APAF Bioinformatics | ZeroCarryHighWordPointConvolutionCore.lean | Approved | 2026-12-13