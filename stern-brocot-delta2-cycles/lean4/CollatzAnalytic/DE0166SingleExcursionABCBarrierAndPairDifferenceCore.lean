/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore
import CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore

/-!
# `DE-0166` Single-Excursion `abc` / Subspace Barrier & Pair-Difference Carry Cancellation (`Track 79C`, `#527`)

Certifies `DE-0166` and extracts the structural bypass on Branch-3 return excursions:

1. **Carry Power Bounds (`0` Premises):**
   For every Boolean parity word `w` with `L = w.length` and `K = shortcutOnes w`:
   - Upper bound: `shortcutWordDrift w + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K`.
   - Lower bound (`1 ≤ K`): `3 ^ (K - 1) ≤ shortcutWordDrift w`.
   Every return excursion (`1 ≤ L`, `x < 2 * X₀`, `X₀ ≤ iterShortcut L x`) forces `1 ≤ K`.
2. **`DE-0166` Radical & `{2, 3}`-Subspace Saturation Barrier (`0` Premises):**
   Whenever `1 ≤ K`, `3 ^ (K - 1) ≤ C`, and `x, x_next ∈ [X₀, 2 * X₀)` satisfy either `L ≤ Nat.log 2 X₀`
   or `2 ^ L ≤ 2 * 3 ^ K`:
   - `2 ^ L * x_next < 6 * x * x_next * C` whenever `6 ≤ X₀` (3-term `abc` quality `< 1`).
   - `(X₀ : ℝ) / 3 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K` and `1 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K`
     whenever `3 ≤ X₀` (`d = 2`, `{2, 3}`-subspace product saturation).
3. **Pair-Difference Carry Cancellation & Unique Log-Scale Fibre (`#527`):**
   Between any two points `x₁ < x₂` in `[X₀, 2 * X₀)` sharing return type `(L_*, K_*, C)`, `C` cancels
   identically: `2 ^ L_* * (f x₂ - f x₁) = 3 ^ K_* * (x₂ - x₁)` (hence `2 ^ L_* ∣ (x₂ - x₁)` and
   `3 ^ K_* ∣ (f x₂ - f x₁)`), forcing `S_t.card ≤ 1` whenever `L_* ≥ Nat.log 2 X₀ + 1`.
-/

namespace CollatzAnalytic.DE0166SingleExcursionABCBarrierAndPairDifferenceCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore
open CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore

/-! ## 1. Shortcut Carry Power Lower & Upper Bounds (`0` Premises) -/

lemma shortcutOnes_le_length : ∀ w : List Bool, shortcutOnes w ≤ w.length
  | [] => by simp [shortcutOnes]
  | b :: bs => by
      have ih := shortcutOnes_le_length bs
      cases b <;> simp [shortcutOnes] <;> omega

/-- Exact upper bound on shortcut drift: `shortcutWordDrift w + 2 ^ w.length ≤ 2 ^ (w.length - K) * 3 ^ K`. -/
theorem shortcutWordDrift_add_pow_two_le :
    ∀ w : List Bool, shortcutWordDrift w + 2 ^ w.length ≤ 2 ^ (w.length - shortcutOnes w) * 3 ^ shortcutOnes w
  | [] => by simp [shortcutWordDrift, shortcutOnes]
  | false :: bs => by
      have ih := shortcutWordDrift_add_pow_two_le bs
      have hK_le : shortcutOnes bs ≤ bs.length := shortcutOnes_le_length bs
      have hsub : bs.length + 1 - shortcutOnes bs = (bs.length - shortcutOnes bs) + 1 := by omega
      have hones : shortcutOnes (false :: bs) = shortcutOnes bs := by simp [shortcutOnes]
      simp only [List.length_cons, hones, shortcutWordDrift, hsub, pow_succ]
      calc 2 * shortcutWordDrift bs + 2 ^ bs.length * 2
          = 2 * (shortcutWordDrift bs + 2 ^ bs.length) := by ring
        _ ≤ 2 * (2 ^ (bs.length - shortcutOnes bs) * 3 ^ shortcutOnes bs) :=
            Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (bs.length - shortcutOnes bs) * 2 * 3 ^ shortcutOnes bs := by ring
  | true :: bs => by
      have ih := shortcutWordDrift_add_pow_two_le bs
      have hK_le : shortcutOnes bs ≤ bs.length := shortcutOnes_le_length bs
      have hsub : bs.length + 1 - (shortcutOnes bs + 1) = bs.length - shortcutOnes bs := by omega
      have hones : shortcutOnes (true :: bs) = shortcutOnes bs + 1 := by simp [shortcutOnes]; omega
      simp only [List.length_cons, hones, shortcutWordDrift, hsub, pow_succ]
      calc 3 ^ shortcutOnes bs + 2 * shortcutWordDrift bs + 2 ^ bs.length * 2
          = 3 ^ shortcutOnes bs + 2 * (shortcutWordDrift bs + 2 ^ bs.length) := by ring
        _ ≤ 3 ^ shortcutOnes bs + 2 * (2 ^ (bs.length - shortcutOnes bs) * 3 ^ shortcutOnes bs) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih) _
        _ ≤ 2 ^ (bs.length - shortcutOnes bs) * 3 ^ shortcutOnes bs +
              2 * (2 ^ (bs.length - shortcutOnes bs) * 3 ^ shortcutOnes bs) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
        _ = 2 ^ (bs.length - shortcutOnes bs) * (3 ^ shortcutOnes bs * 3) := by ring

/-- Any Boolean word with at least one odd step has carry drift at least `3 ^ (K - 1)`. -/
lemma shortcutWordDrift_ge_three_pow_pred :
    ∀ w : List Bool, 1 ≤ shortcutOnes w → 3 ^ (shortcutOnes w - 1) ≤ shortcutWordDrift w
  | [], h => by simp [shortcutOnes] at h
  | false :: bs, h => by
      have h1 : 1 ≤ shortcutOnes bs := by simpa [shortcutOnes] using h
      have ih := shortcutWordDrift_ge_three_pow_pred bs h1
      simpa [shortcutOnes, shortcutWordDrift] using ih.trans (Nat.le_mul_of_pos_left _ (by decide))
  | true :: bs, _ => by
      simp [shortcutOnes, shortcutWordDrift]

/-- For any shortcut block `(L, x)` with `K = shortcutOnes (parityVec L x) ≥ 1`, the exact affine
identity `2 ^ L * iterShortcut L x = 3 ^ K * x + C` holds with `3 ^ (K - 1) ≤ C` and `C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K`. -/
theorem shortcut_carry_lower_bound_three_pow {L x : ℕ}
    (hK : 1 ≤ shortcutOnes (parityVec L x)) :
    let K := shortcutOnes (parityVec L x)
    let C := shortcutWordDrift (parityVec L x)
    2 ^ L * iterShortcut L x = 3 ^ K * x + C ∧
    3 ^ (K - 1) ≤ C ∧
    C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K := by
  have h1 := parityVec_shortcut_diophantine L x
  have h2 := shortcutWordDrift_ge_three_pow_pred (parityVec L x) hK
  have h3 := shortcutWordDrift_add_pow_two_le (parityVec L x)
  rw [parityVec_length] at h3
  exact ⟨h1, h2, h3⟩

lemma return_excursion_has_odd_step {L X₀ x : ℕ} (hL : 1 ≤ L) (_hX : 1 ≤ X₀)
    (hx_hi : x < 2 * X₀) (hret_lo : X₀ ≤ iterShortcut L x) :
    1 ≤ shortcutOnes (parityVec L x) := by
  by_contra hK0
  have hK : shortcutOnes (parityVec L x) = 0 := by omega
  have hzero_drift : ∀ w : List Bool, shortcutOnes w = 0 → shortcutWordDrift w = 0 := by
    intro w hw
    induction w with
    | nil => rfl
    | cons b bs ih =>
        cases b
        · simp [shortcutOnes] at hw; simp [shortcutWordDrift, ih hw]
        · simp [shortcutOnes] at hw
  have hdioph := parityVec_shortcut_diophantine L x
  rw [hK, hzero_drift _ hK, pow_zero, one_mul, add_zero] at hdioph
  have h2_ge : 2 * X₀ ≤ 2 ^ L * iterShortcut L x := by
    have hpow2 : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    exact Nat.mul_le_mul hpow2 hret_lo
  omega

/-! ## 2. `DE-0166`: Single-Excursion `abc` & `{2, 3}`-Subspace Saturation Barrier (`0` Premises) -/

/-- **`DE-0166` Radical & `{2, 3}`-Subspace Saturation Barrier (`Track 79C`, `#527`):**
Whenever `1 ≤ K`, `3 ^ (K - 1) ≤ C`, `X₀ ≤ x`, `1 ≤ x_next`, and `2 ^ L < 2 * X₀ * 3 ^ K`
(which holds unconditionally whenever `L ≤ Nat.log 2 X₀` OR `2 ^ L ≤ 2 * 3 ^ K` with `2 ≤ X₀`):
1. `2 ^ L * x_next < 6 * x * x_next * C` (showing 3-term `abc` quality on `2 ^ L * x_next = 3 ^ K * x + C` is `< 1`).
2. For `3 ≤ X₀`, `(X₀ : ℝ) / 3 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K` and `1 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K`. -/
theorem de0166_single_excursion_abc_radical_barrier {L K C x x_next X₀ : ℕ}
    (hK : 1 ≤ K) (hC : 3 ^ (K - 1) ≤ C)
    (hx_lo : X₀ ≤ x) (hxn_pos : 1 ≤ x_next)
    (hdom : L ≤ Nat.log 2 X₀ ∨ (2 ≤ X₀ ∧ 2 ^ L ≤ 2 * 3 ^ K)) :
    (1 ≤ X₀ → 2 ^ L * x_next < 6 * x * x_next * C) ∧
    (3 ≤ X₀ → (X₀ : ℝ) / 3 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K ∧
      (1 : ℝ) ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K) := by
  have h3_mul : 3 * 3 ^ (K - 1) = 3 ^ K := by
    conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  have h3C : 3 ^ K ≤ 3 * C := by
    have := Nat.mul_le_mul_left 3 hC
    linarith
  have h2L_lt : 1 ≤ X₀ → 2 ^ L < 2 * X₀ * 3 ^ K := fun hX1 => by
    rcases hdom with hlog | ⟨hX2, h32⟩
    · have hpow : 2 ^ L ≤ X₀ := (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self 2 (by omega))
      have h3K_pos : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide)
      have h2K : 2 ≤ 2 * 3 ^ K := by omega
      calc 2 ^ L ≤ X₀ := hpow
        _ < X₀ * 2 := by omega
        _ ≤ X₀ * (2 * 3 ^ K) := Nat.mul_le_mul_left X₀ h2K
        _ = 2 * X₀ * 3 ^ K := by ring
    · have h3K_pos : 0 < 3 ^ K := by positivity
      calc 2 ^ L ≤ 2 * 3 ^ K := h32
        _ < X₀ * (2 * 3 ^ K) := by nlinarith
        _ = 2 * X₀ * 3 ^ K := by ring
  refine ⟨fun hX1 => ?_, fun hX3 => ?_⟩
  · have h6 : 2 ^ L < 6 * x * C := by
      calc 2 ^ L < 2 * X₀ * 3 ^ K := h2L_lt hX1
        _ ≤ 2 * x * (3 * C) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx_lo) h3C
        _ = 6 * x * C := by ring
    calc 2 ^ L * x_next < (6 * x * C) * x_next := Nat.mul_lt_mul_of_pos_right h6 hxn_pos
      _ = 6 * x * x_next * C := by ring
  · have h3C_R : (3 : ℝ) ^ K ≤ 3 * (C : ℝ) := by exact_mod_cast h3C
    have hX_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast (by omega : 0 < X₀)
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hdiv1 : (X₀ : ℝ) / 3 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K := by
      rw [div_le_div_iff₀ (by norm_num) h3K_pos]
      nlinarith
    have hdiv2 : (1 : ℝ) ≤ (X₀ : ℝ) / 3 := by
      have : (3 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX3
      linarith
    exact ⟨hdiv1, hdiv2.trans hdiv1⟩

/-! ## 3. Pair-Difference Carry Cancellation & Unique Log-Scale Fibre (`#527`) -/

/-- **Same-Type Pair-Difference Carry Cancellation (`Track 79C`, `#527`):**
Between any two distinct points `x₁ < x₂` in `[X₀, 2 * X₀)` sharing return type `(L_*, K_*, C)`
(`2^L_* f x_i = 3^K_* x_i + C`), `C` cancels identically: `2^L_* (f x₂ - f x₁) = 3^K_* (x₂ - x₁)`,
forcing `2^L_* ∣ (x₂ - x₁)` and `3^K_* ∣ (f x₂ - f x₁)`; hence `S_t.card ≤ 1` when `L_* ≥ Nat.log 2 X₀ + 1`. -/
theorem same_type_pair_difference_carry_cancellation {X₀ L_star K_star C x₁ x₂ : ℕ}
    {f : ℕ → ℕ} (hx_lt : x₁ < x₂)
    (h1 : 2 ^ L_star * f x₁ = 3 ^ K_star * x₁ + C)
    (h2 : 2 ^ L_star * f x₂ = 3 ^ K_star * x₂ + C) :
    f x₁ ≤ f x₂ ∧
    2 ^ L_star * (f x₂ - f x₁) = 3 ^ K_star * (x₂ - x₁) ∧
    2 ^ L_star ∣ (x₂ - x₁) ∧
    3 ^ K_star ∣ (f x₂ - f x₁) ∧
    (X₀ ≤ x₁ → x₂ < 2 * X₀ → 2 ^ L_star ≤ x₂ - x₁ ∧ L_star ≤ Nat.log 2 X₀) := by
  have hf_le : f x₁ ≤ f x₂ := by
    have hmul : 2 ^ L_star * f x₁ ≤ 2 ^ L_star * f x₂ := by
      have hx_le : 3 ^ K_star * x₁ ≤ 3 ^ K_star * x₂ := Nat.mul_le_mul_left _ hx_lt.le
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) L_star)
  have hdiff : 2 ^ L_star * (f x₂ - f x₁) = 3 ^ K_star * (x₂ - x₁) := by
    zify [hf_le, hx_lt.le]
    zify at h1 h2
    linarith
  have hdvd2 : 2 ^ L_star ∣ (x₂ - x₁) := by
    have hcop : Nat.Coprime (2 ^ L_star) (3 ^ K_star) := (by decide : Nat.Coprime 2 3).pow L_star K_star
    exact hcop.dvd_of_dvd_mul_left ⟨f x₂ - f x₁, by rw [← hdiff]⟩
  have hdvd3 : 3 ^ K_star ∣ (f x₂ - f x₁) := by
    have hcop : Nat.Coprime (3 ^ K_star) (2 ^ L_star) := (by decide : Nat.Coprime 3 2).pow K_star L_star
    exact hcop.dvd_of_dvd_mul_left ⟨x₂ - x₁, by rw [hdiff]⟩
  refine ⟨hf_le, hdiff, hdvd2, hdvd3, fun hx1_lo hx2_hi => ?_⟩
  have hpos_diff : 0 < x₂ - x₁ := Nat.sub_pos_of_lt hx_lt
  have h2L_le : 2 ^ L_star ≤ x₂ - x₁ := Nat.le_of_dvd hpos_diff hdvd2
  have h2L_lt : 2 ^ L_star < X₀ := by omega
  have hlog : L_star ≤ Nat.log 2 X₀ := by
    by_contra hgt
    have hge : Nat.log 2 X₀ + 1 ≤ L_star := by omega
    have hX_lt : X₀ < 2 ^ (Nat.log 2 X₀ + 1) := Nat.lt_pow_succ_log_self (by decide) X₀
    have hpow_le : 2 ^ (Nat.log 2 X₀ + 1) ≤ 2 ^ L_star := Nat.pow_le_pow_right (by decide) hge
    omega
  exact ⟨h2L_le, hlog⟩

/-- At `L_star ≥ Nat.log 2 X₀ + 1`, every `[X₀, 2 * X₀)` return fibre of type `(L_star, K_star, C)`
contains at most one excursion (`S_t.card ≤ 1`). -/
theorem long_type_fibre_card_le_one {E X₀ L_star K_star C : ℕ}
    (hX₀ : 1 ≤ X₀) (hL_log : Nat.log 2 X₀ + 1 ≤ L_star)
    (x_start : Fin E → ℕ)
    (hx_bd : ∀ e, X₀ ≤ x_start e ∧ x_start e < 2 * X₀)
    (S_t : Finset (Fin E)) (hinj : Set.InjOn x_start (S_t : Set (Fin E)))
    (f : ℕ → ℕ) (hf_bd : ∀ e ∈ S_t, X₀ ≤ f (x_start e) ∧ f (x_start e) < 2 * X₀)
    (hf_step : ∀ e ∈ S_t, 2 ^ L_star * f (x_start e) = 3 ^ K_star * x_start e + C) :
    S_t.card ≤ 1 := by
  let F_t := S_t.image x_start
  have hcard_eq : S_t.card = F_t.card := (Finset.card_image_of_injOn hinj).symm
  have hcap := low_shell_branch2_concrete_orbit_bridge_and_branch3_closed_fibre_expulsion.2.2.2 hX₀ F_t
    (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact hx_bd e)
    f
    (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hf_bd e he)
    (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hf_step e he)
  have hX_lt : X₀ < 2 ^ L_star :=
    (Nat.lt_pow_succ_log_self (by decide) X₀).trans_le (Nat.pow_le_pow_right (by decide) hL_log)
  have h2_le : 2 ^ L_star ≤ max (2 ^ L_star) (3 ^ K_star) := le_max_left _ _
  have hmul_le : (S_t.card - 1) * 2 ^ L_star < X₀ := calc
    (S_t.card - 1) * 2 ^ L_star = (F_t.card - 1) * 2 ^ L_star := by rw [hcard_eq]
    _ ≤ (F_t.card - 1) * max (2 ^ L_star) (3 ^ K_star) := Nat.mul_le_mul_left _ h2_le
    _ < X₀ := hcap
  by_contra hgt
  have h2_sc : 1 ≤ S_t.card - 1 := by omega
  have : 2 ^ L_star ≤ (S_t.card - 1) * 2 ^ L_star := Nat.le_mul_of_pos_left _ h2_sc
  omega

/-- **Principal Declaration `#527` (`Track 79C`: `DE-0166` Barrier & Pair-Difference Cancellation):** -/
theorem de0166_single_excursion_abc_barrier_and_pair_difference_cancellation :
    (∀ {L x : ℕ}, 1 ≤ shortcutOnes (parityVec L x) →
      let K := shortcutOnes (parityVec L x)
      let C := shortcutWordDrift (parityVec L x)
      2 ^ L * iterShortcut L x = 3 ^ K * x + C ∧ 3 ^ (K - 1) ≤ C ∧ C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K) ∧
    (∀ {L K C x x_next X₀ : ℕ}, 1 ≤ K → 3 ^ (K - 1) ≤ C → X₀ ≤ x → 1 ≤ x_next →
      (L ≤ Nat.log 2 X₀ ∨ (2 ≤ X₀ ∧ 2 ^ L ≤ 2 * 3 ^ K)) →
      (6 ≤ X₀ → 2 ^ L * x_next < 6 * x * x_next * C) ∧
      (3 ≤ X₀ → (X₀ : ℝ) / 3 ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K ∧
        (1 : ℝ) ≤ (C : ℝ) * (X₀ : ℝ) / (3 : ℝ) ^ K)) ∧
    (∀ {L_star K_star C x₁ x₂ : ℕ} {f : ℕ → ℕ}, x₁ < x₂ →
      2 ^ L_star * f x₁ = 3 ^ K_star * x₁ + C →
      2 ^ L_star * f x₂ = 3 ^ K_star * x₂ + C →
      2 ^ L_star * (f x₂ - f x₁) = 3 ^ K_star * (x₂ - x₁) ∧
      2 ^ L_star ∣ (x₂ - x₁) ∧
      3 ^ K_star ∣ (f x₂ - f x₁)) :=
  ⟨fun hK => shortcut_carry_lower_bound_three_pow hK,
   fun hK hC hx hxn hdom => ⟨fun h6 => (de0166_single_excursion_abc_radical_barrier hK hC hx hxn hdom).1 (by omega),
     (de0166_single_excursion_abc_radical_barrier hK hC hx hxn hdom).2⟩,
   fun hlt h1 h2 =>
     let s := same_type_pair_difference_carry_cancellation (X₀ := 0) hlt h1 h2
     ⟨s.2.1, s.2.2.1, s.2.2.2.1⟩⟩

end CollatzAnalytic.DE0166SingleExcursionABCBarrierAndPairDifferenceCore

-- APAF Bioinformatics | DE0166SingleExcursionABCBarrierAndPairDifferenceCore.lean | Approved | 2026-12-17
