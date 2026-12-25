/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Self-Contained Odd-`c` `ascRunCount` Horizon & Wu-Floor Base (`#243` Base)

Self-contained odd-`c` (`c ≥ 1`, `c % 2 = 1`) ascending-run horizon bound using
`log2Three = Real.log 3 / Real.log 2` (`3 / 2 < log2Three < 8 / 5`) for single-block growth and
`ascRunBase = 33 / 20` for strict `A`-slack across `u ≥ 2` ascending runs (`0` axioms; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCAscRunSuffixMinBase

noncomputable section

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-- Growth base `33 / 20 = 1.65` with strict `A`-slack past `log₂ 3 < 8 / 5`. -/
def ascRunBase : ℝ := 33 / 20

/-- Parity word `t ↦ (iterShortcutC c t x % 2 == 1)`. -/
def shortcutParityWordC (c x t : ℕ) : Bool :=
  Nat.iterate (collatzShortcutC c) t x % 2 == 1

/-- Count of `0 -> 1` ascending-run starts in `w[0..L)`. -/
def ascRunCount (L : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range (L - 1)).filter (fun t => w t = false ∧ w (t + 1) = true)).card

private lemma log2_three_bounds : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [lt_div_iff₀ hl2]
    have h1 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) h1
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith
  · rw [div_lt_iff₀ hl2]
    have h1 : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) h1
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith

private lemma shortcutStepC_ge_half {c x : ℕ} (hx : 1 ≤ x) :
    1 ≤ collatzShortcutC c x := by
  unfold collatzShortcutC; split_ifs <;> omega

private lemma iterShortcutC_pos {c : ℕ} :
    ∀ (t x : ℕ), 1 ≤ x → 1 ≤ Nat.iterate (collatzShortcutC c) t x
  | 0, _, hx => hx
  | t + 1, x, hx => by
      rw [Function.iterate_succ_apply]
      exact iterShortcutC_pos t _ (shortcutStepC_ge_half hx)

lemma ascRunCount_shift_le (L t : ℕ) (w : ℕ → Bool) (ht : t ≤ L) :
    ascRunCount (L - t) (fun k => w (t + k)) ≤ ascRunCount L w := by
  unfold ascRunCount
  let f : ℕ → ℕ := fun k => t + k
  have hsub : ((Finset.range (L - t - 1)).filter (fun k => w (t + k) = false ∧ w (t + (k + 1)) = true)).image f ⊆
      (Finset.range (L - 1)).filter (fun i => w i = false ∧ w (i + 1) = true) := by
    intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨by dsimp [f]; omega, hk.2.1, ?_⟩
    simpa [f, Nat.add_assoc] using hk.2.2
  calc _ = (((Finset.range (L - t - 1)).filter (fun k => w (t + k) = false ∧ w (t + (k + 1)) = true)).image f).card :=
        (Finset.card_image_of_injective _ fun a b h => by dsimp [f] at h; omega).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma ascRunCount_shift_lt {L t : ℕ} {w : ℕ → Bool}
    (ht : 1 ≤ t) (htL : t < L) (h0 : w (t - 1) = false) (h1 : w t = true) :
    ascRunCount (L - t) (fun k => w (t + k)) + 1 ≤ ascRunCount L w := by
  unfold ascRunCount
  let S_src := (Finset.range (L - t - 1)).filter (fun k => w (t + k) = false ∧ w (t + (k + 1)) = true)
  let S_dst := (Finset.range (L - 1)).filter (fun i => w i = false ∧ w (i + 1) = true)
  let f : ℕ → ℕ := fun k => t + k
  have hsub : S_src.image f ⊆ S_dst.erase (t - 1) := by
    intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, hk.2.1, ?_⟩
    simpa [f, Nat.add_assoc] using hk.2.2
  have hmem : t - 1 ∈ S_dst := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h0, by simpa [Nat.sub_add_cancel ht] using h1⟩
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by dsimp [f] at h; omega),
    Finset.card_erase_of_mem hmem] at hcard1
  have hpos : 1 ≤ S_dst.card := Finset.card_pos.mpr ⟨t - 1, hmem⟩
  have hle : S_src.card ≤ S_dst.card - 1 := hcard1
  change S_src.card + 1 ≤ S_dst.card
  omega

private lemma zero_run_len_le {c x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    ∀ u : ℕ, (∀ j < u, shortcutParityWordC c x₀ j = false) →
      2 ^ u ≤ x₀ ∧ Nat.iterate (collatzShortcutC c) u x₀ * 2 ^ u = x₀
  | 0, _ => by simp [Nat.iterate, hx₀]
  | u + 1, hall => by
      obtain ⟨hpow, heq⟩ := zero_run_len_le (c := c) hx₀ u (fun j hj => hall j (by omega))
      have hev_u : Nat.iterate (collatzShortcutC c) u x₀ % 2 = 0 := by
        have h := hall u (by omega); unfold shortcutParityWordC at h
        have hne : Nat.iterate (collatzShortcutC c) u x₀ % 2 ≠ 1 := by
          intro h1; simp [h1] at h
        omega
      have hpos_u : 1 ≤ Nat.iterate (collatzShortcutC c) u x₀ := iterShortcutC_pos u x₀ hx₀
      have h2_le : 2 ≤ Nat.iterate (collatzShortcutC c) u x₀ := by omega
      have hstep : collatzShortcutC c (Nat.iterate (collatzShortcutC c) u x₀) =
          Nat.iterate (collatzShortcutC c) u x₀ / 2 := by
        let val := Nat.iterate (collatzShortcutC c) u x₀
        change collatzShortcutC c val = val / 2
        have hve : val % 2 = 0 := hev_u
        unfold collatzShortcutC; rw [ite_eq_left hve]
      have hdiv2 : Nat.iterate (collatzShortcutC c) u x₀ / 2 * 2 = Nat.iterate (collatzShortcutC c) u x₀ := by
        omega
      have hnew_eq : Nat.iterate (collatzShortcutC c) (u + 1) x₀ * 2 ^ (u + 1) = x₀ := by
        rw [Function.iterate_succ_apply', hstep, pow_succ]
        calc Nat.iterate (collatzShortcutC c) u x₀ / 2 * (2 ^ u * 2)
            = (Nat.iterate (collatzShortcutC c) u x₀ / 2 * 2) * 2 ^ u := by ring
          _ = x₀ := by rw [hdiv2, heq]
      refine ⟨?_, hnew_eq⟩
      have hpos_next : 1 ≤ Nat.iterate (collatzShortcutC c) (u + 1) x₀ :=
        iterShortcutC_pos (u + 1) x₀ hx₀
      calc 2 ^ (u + 1) = 1 * 2 ^ (u + 1) := (one_mul _).symm
        _ ≤ Nat.iterate (collatzShortcutC c) (u + 1) x₀ * 2 ^ (u + 1) := Nat.mul_le_mul_right _ hpos_next
        _ = x₀ := hnew_eq

private lemma one_run_len_growth {c x₀ : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hx₀ : 1 ≤ x₀) :
    ∀ u : ℕ, (∀ j < u, shortcutParityWordC c x₀ j = true) →
      2 ^ u * (Nat.iterate (collatzShortcutC c) u x₀ + c) = 3 ^ u * (x₀ + c) ∧
      2 ^ u ≤ x₀ + c
  | 0, _ => by simp; omega
  | u + 1, hall => by
      obtain ⟨heq, _⟩ := one_run_len_growth hc_pos hc_odd hx₀ u (fun j hj => hall j (by omega))
      have hodd_u : Nat.iterate (collatzShortcutC c) u x₀ % 2 = 1 := by
        have h := hall u (by omega); unfold shortcutParityWordC at h
        exact beq_iff_eq.mp h
      have hstep : 2 * collatzShortcutC c (Nat.iterate (collatzShortcutC c) u x₀) =
          3 * Nat.iterate (collatzShortcutC c) u x₀ + c := by
        let val := Nat.iterate (collatzShortcutC c) u x₀
        change 2 * collatzShortcutC c val = 3 * val + c
        have hvo : val % 2 = 1 := hodd_u
        unfold collatzShortcutC
        rw [ite_eq_right (by omega : ¬ val % 2 = 0)]
        omega
      have hnew : 2 ^ (u + 1) * (Nat.iterate (collatzShortcutC c) (u + 1) x₀ + c) =
          3 ^ (u + 1) * (x₀ + c) := by
        rw [Function.iterate_succ_apply', pow_succ, mul_assoc,
          show 2 * (collatzShortcutC c (Nat.iterate (collatzShortcutC c) u x₀) + c) =
            3 * (Nat.iterate (collatzShortcutC c) u x₀ + c) by omega]
        rw [show 2 ^ u * (3 * (Nat.iterate (collatzShortcutC c) u x₀ + c)) =
          3 * (2 ^ u * (Nat.iterate (collatzShortcutC c) u x₀ + c)) by ring, heq, pow_succ']; ring
      have hdvd_pow : 2 ^ (u + 1) ∣ x₀ + c := by
        have hcop : Nat.Coprime (2 ^ (u + 1)) (3 ^ (u + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
        exact hcop.dvd_of_dvd_mul_left ⟨Nat.iterate (collatzShortcutC c) (u + 1) x₀ + c, hnew.symm⟩
      exact ⟨hnew, Nat.le_of_dvd (by omega) hdvd_pow⟩

private lemma max_false_run_prefix {L : ℕ} {w : ℕ → Bool} (h0 : w 0 = false) (hL : 1 ≤ L) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ L ∧ (∀ j < u, w j = false) ∧ (u < L → w u = true) := by
  by_cases hall : ∀ j < L, w j = false
  · exact ⟨L, hL, le_rfl, hall, fun h => absurd h (lt_irrefl L)⟩
  · push Not at hall
    let u := Nat.find hall
    have hu_lt : u < L := (Nat.find_spec hall).1
    have hu_true : w u = true := by
      have hne : w u ≠ false := (Nat.find_spec hall).2
      cases hv : w u with
      | false => exact absurd hv hne
      | true => rfl
    have hu_pos : 1 ≤ u := by
      by_contra hz; have hu0 : u = 0 := by omega
      rw [hu0, h0] at hu_true; cases hu_true
    refine ⟨u, hu_pos, hu_lt.le, fun j hj => ?_, fun _ => hu_true⟩
    have := Nat.find_min hall hj
    push Not at this
    exact this (lt_trans hj hu_lt)

private lemma max_true_run_prefix {L : ℕ} {w : ℕ → Bool} (h0 : w 0 = true) (hL : 1 ≤ L) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ L ∧ (∀ j < u, w j = true) ∧ (u < L → w u = false) := by
  by_cases hall : ∀ j < L, w j = true
  · exact ⟨L, hL, le_rfl, hall, fun h => absurd h (lt_irrefl L)⟩
  · push Not at hall
    let u := Nat.find hall
    have hu_lt : u < L := (Nat.find_spec hall).1
    have hu_false : w u = false := by
      have hne : w u ≠ true := (Nat.find_spec hall).2
      cases hv : w u with
      | true => exact absurd hv hne
      | false => rfl
    have hu_pos : 1 ≤ u := by
      by_contra hz; have hu0 : u = 0 := by omega
      rw [hu0, h0] at hu_false; cases hu_false
    refine ⟨u, hu_pos, hu_lt.le, fun j hj => ?_, fun _ => hu_false⟩
    have := Nat.find_min hall hj
    push Not at this
    exact this (lt_trans hj hu_lt)

/-- **Self-Contained Odd-`c` `ascRunCount` Horizon Bound (`0` Axioms):**
For every odd `c ≥ 1`, `L : ℕ`, and `x₀ ≥ 3 * c` with `∀ t ≤ L, 3 * c ≤ iterShortcutC c t x₀`,
`(L : ℝ) ≤ 40 * (Real.log x₀ / Real.log 2 + 2) * ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀)`. -/
theorem odd_c_step_horizon_le_of_ascRun {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) :
    ∀ (L x₀ : ℕ), 3 * c ≤ x₀ →
      (∀ t ≤ L, 3 * c ≤ Nat.iterate (collatzShortcutC c) t x₀) →
      (L : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) *
        ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog23 := log2_three_bounds
  have hb_gt1 : (1 : ℝ) < ascRunBase := by unfold ascRunBase; norm_num
  have hstep_log_x0 : ∀ x : ℕ, 3 * c ≤ x →
      Real.log ((x + c : ℕ) : ℝ) / Real.log 2 ≤ Real.log (x : ℝ) / Real.log 2 + 1 / 2 := fun x hx => by
    have hxc : ((x + c : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * (x : ℝ) := by
      have : (3 * c : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      push_cast; linarith
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x + c)) hxc
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : x ≠ 0))] at hl
    have h43 : Real.log (4 / 3 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by
      have hsq : (4 / 3 : ℝ) ^ (2 : ℕ) ≤ 2 := by norm_num
      have := Real.log_le_log (by norm_num) hsq
      rw [Real.log_pow] at this; push_cast at this; linarith
    rw [← sub_le_iff_le_add']
    have := div_le_div_of_nonneg_right (by linarith : Real.log ((x + c : ℕ) : ℝ) - Real.log (x : ℝ) ≤ (1 / 2) * Real.log 2) hl2.le
    rw [sub_div] at this
    calc _ ≤ (1 / 2 : ℝ) * Real.log 2 / Real.log 2 := this
      _ = 1 / 2 := by field_simp [hl2.ne']
  -- Strong induction on `L`.
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro x₀ hx₀ hstay
      have hA_nn : 0 ≤ Real.log (x₀ : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x₀))) hl2.le
      have hpg_ge1 : (1 : ℝ) ≤ ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
        one_le_pow₀ hb_gt1.le
      by_cases hL0 : L = 0
      · subst hL0; simp; positivity
      have hL1 : 1 ≤ L := by omega
      cases hw0 : shortcutParityWordC c x₀ 0 with
      | false =>
          obtain ⟨u, hu1, huL, hall_f, hu_t⟩ := max_false_run_prefix (L := L) hw0 hL1
          obtain ⟨h2u_le, hxu_eq⟩ := zero_run_len_le (c := c) (by omega : 1 ≤ x₀) u hall_f
          set y := Nat.iterate (collatzShortcutC c) u x₀
          have hu_le_A : (u : ℝ) ≤ Real.log (x₀ : ℝ) / Real.log 2 := by
            rw [le_div_iff₀ hl2]
            have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u)
              (by exact_mod_cast h2u_le : (2 : ℝ) ^ u ≤ (x₀ : ℝ))
            rwa [Real.log_pow] at this
          by_cases heqL : u = L
          · subst heqL; nlinarith
          · have hu_lt : u < L := lt_of_le_of_ne huL heqL
            have hwt : shortcutParityWordC c x₀ u = true := hu_t hu_lt
            have hstay_y : ∀ t ≤ L - u, 3 * c ≤ Nat.iterate (collatzShortcutC c) t y := fun t ht => by
              rw [show Nat.iterate (collatzShortcutC c) t y =
                Nat.iterate (collatzShortcutC c) (u + t) x₀ by
                dsimp [y]; rw [Nat.add_comm u t, Function.iterate_add_apply]]
              exact hstay (u + t) (by omega)
            have hy_ge : 3 * c ≤ y := by simpa [Nat.iterate] using hstay_y 0 (Nat.zero_le _)
            have hih_y := ih (L - u) (by omega) y hy_ge hstay_y
            have hw_shift : shortcutParityWordC c y = fun k => shortcutParityWordC c x₀ (u + k) := by
              ext k; unfold shortcutParityWordC; dsimp [y]
              rw [show u + k = k + u by omega, Function.iterate_add_apply]
            rw [hw_shift] at hih_y
            have hdrop := ascRunCount_shift_lt (L := L) (t := u) (w := shortcutParityWordC c x₀)
              hu1 hu_lt (hall_f (u - 1) (by omega)) hwt
            set d' := ascRunCount (L - u) (fun k => shortcutParityWordC c x₀ (u + k))
            have hlog_y : Real.log (y : ℝ) / Real.log 2 = Real.log (x₀ : ℝ) / Real.log 2 - (u : ℝ) := by
              have hyR : (y : ℝ) * (2 : ℝ) ^ u = (x₀ : ℝ) := by exact_mod_cast hxu_eq
              have hlg := congrArg Real.log hyR
              rw [Real.log_mul (by exact_mod_cast (by omega : y ≠ 0)) (by positivity), Real.log_pow] at hlg
              rw [eq_sub_iff_add_eq]; field_simp [hl2.ne']; linarith
            rw [hlog_y] at hih_y
            have hpow_le : ascRunBase ^ (d' + 1) ≤
                ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
              pow_le_pow_right₀ hb_gt1.le hdrop
            have hbd' : (L : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) * ascRunBase ^ (d' + 1) := by
              have hpg' : (1 : ℝ) ≤ ascRunBase ^ d' := one_le_pow₀ hb_gt1.le
              have h1 : (u : ℝ) + 40 * (Real.log (x₀ : ℝ) / Real.log 2 - (u : ℝ) + 2) * ascRunBase ^ d' ≤
                  40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) * ascRunBase ^ (d' + 1) := by
                have hb_def : ascRunBase = 33 / 20 := rfl
                rw [pow_succ, hb_def]
                rw [hb_def] at hpg'
                have hdiff_nn : 0 ≤ 26 * (Real.log (x₀ : ℝ) / Real.log 2) + 52 + 40 * (u : ℝ) := by
                  positivity
                have hmul_p := mul_le_mul_of_nonneg_left hpg' hdiff_nn
                linarith [hmul_p, hu_le_A, hA_nn, show (0 : ℝ) ≤ (u : ℝ) by positivity]
              have hLu : (L : ℝ) = (u : ℝ) + ((L - u : ℕ) : ℝ) := by exact_mod_cast (by omega : L = u + (L - u))
              linarith [hLu, hih_y, h1]
            exact hbd'.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      | true =>
          obtain ⟨u, hu1, huL, hall_t, hu_f⟩ := max_true_run_prefix (L := L) hw0 hL1
          obtain ⟨h1_eq, h2u_le⟩ := one_run_len_growth hc_pos hc_odd (by omega : 1 ≤ x₀) u hall_t
          set y := Nat.iterate (collatzShortcutC c) u x₀
          have hu_le_A1 : (u : ℝ) ≤ Real.log (x₀ : ℝ) / Real.log 2 + 1 / 2 := by
            have hlg := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u)
              (by exact_mod_cast h2u_le : (2 : ℝ) ^ u ≤ ((x₀ + c : ℕ) : ℝ))
            rw [Real.log_pow] at hlg
            have hd := (le_div_iff₀ hl2).mpr hlg
            exact hd.trans (hstep_log_x0 x₀ hx₀)
          by_cases heqL : u = L
          · subst heqL; nlinarith
          · have hu_lt : u < L := lt_of_le_of_ne huL heqL
            have hwf : shortcutParityWordC c x₀ u = false := hu_f hu_lt
            have hstay_y : ∀ t ≤ L - u, 3 * c ≤ Nat.iterate (collatzShortcutC c) t y := fun t ht => by
              rw [show Nat.iterate (collatzShortcutC c) t y =
                Nat.iterate (collatzShortcutC c) (u + t) x₀ by
                dsimp [y]; rw [Nat.add_comm u t, Function.iterate_add_apply]]
              exact hstay (u + t) (by omega)
            have hy_ge : 3 * c ≤ y := by simpa [Nat.iterate] using hstay_y 0 (Nat.zero_le _)
            -- Now peel the immediately following false run starting at `u`!
            have hwy0 : shortcutParityWordC c y 0 = false := by
              unfold shortcutParityWordC at hwf ⊢; dsimp [y]; simpa using hwf
            obtain ⟨v, hv1, hvL, hall_vf, hv_t⟩ := max_false_run_prefix (L := L - u) hwy0 (by omega)
            obtain ⟨h2v_le, hyv_eq⟩ := zero_run_len_le (c := c) (by omega : 1 ≤ y) v hall_vf
            have hlog_y_le : Real.log (y : ℝ) / Real.log 2 ≤
                Real.log (x₀ : ℝ) / Real.log 2 + 1 / 2 + (u : ℝ) * (Real.log 3 / Real.log 2 - 1) := by
              have h1R : (2 : ℝ) ^ u * ((y : ℝ) + (c : ℝ)) = (3 : ℝ) ^ u * ((x₀ : ℝ) + (c : ℝ)) := by
                exact_mod_cast h1_eq
              have hle_y : (y : ℝ) ≤ (3 : ℝ) ^ u / (2 : ℝ) ^ u * ((x₀ + c : ℕ) : ℝ) := by
                push_cast; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
                have hc_nn : (0 : ℝ) ≤ (2 : ℝ) ^ u * (c : ℝ) := by positivity
                linarith [h1R, hc_nn]
              have hlg := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hle_y
              rw [Real.log_mul (by positivity) (by exact_mod_cast (by omega : x₀ + c ≠ 0)),
                Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlg
              have hd := div_le_div_of_nonneg_right hlg hl2.le
              rw [add_div, sub_div] at hd
              have hs := hstep_log_x0 x₀ hx₀
              have hrw1 : ((u : ℕ) : ℝ) * Real.log 3 / Real.log 2 - ((u : ℕ) : ℝ) * Real.log 2 / Real.log 2 =
                  (u : ℝ) * (Real.log 3 / Real.log 2 - 1) := by field_simp [hl2.ne']
              linarith
            have hv_le : (v : ℝ) ≤ Real.log (y : ℝ) / Real.log 2 := by
              rw [le_div_iff₀ hl2]
              have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)
                (by exact_mod_cast h2v_le : (2 : ℝ) ^ v ≤ (y : ℝ))
              rwa [Real.log_pow] at this
            have hlog_y_bound : Real.log (y : ℝ) / Real.log 2 ≤
                (8 / 5 : ℝ) * (Real.log (x₀ : ℝ) / Real.log 2) + 4 / 5 := by
              nlinarith [hlog_y_le, hu_le_A1, hlog23.2]
            by_cases heqv : u + v = L
            · have hL_eq : (L : ℝ) = (u : ℝ) + (v : ℝ) := by exact_mod_cast heqv.symm
              have h1 : (L : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) := by
                rw [hL_eq]; nlinarith [hu_le_A1, hv_le, hlog_y_bound, hA_nn]
              exact h1.trans (le_mul_of_one_le_right (by positivity) hpg_ge1)
            · have huv_lt : u + v < L := by omega
              set z := Nat.iterate (collatzShortcutC c) v y
              have hstay_z : ∀ t ≤ L - (u + v), 3 * c ≤ Nat.iterate (collatzShortcutC c) t z := fun t ht => by
                rw [show Nat.iterate (collatzShortcutC c) t z =
                  Nat.iterate (collatzShortcutC c) (v + t) y by
                  dsimp [z]; rw [Nat.add_comm v t, Function.iterate_add_apply]]
                exact hstay_y (v + t) (by omega)
              have hz_ge : 3 * c ≤ z := by simpa [Nat.iterate] using hstay_z 0 (Nat.zero_le _)
              have hih_z := ih (L - (u + v)) (by omega) z hz_ge hstay_z
              have hw_z : shortcutParityWordC c z = fun k => shortcutParityWordC c x₀ ((u + v) + k) := by
                ext k; unfold shortcutParityWordC; dsimp [z, y]
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
                congr 3; omega
              rw [hw_z] at hih_z
              have hwf_last : shortcutParityWordC c x₀ (u + v - 1) = false := by
                have := hall_vf (v - 1) (by omega)
                unfold shortcutParityWordC at this ⊢; dsimp [y] at this
                rw [← Function.iterate_add_apply,
                  show (v - 1) + u = u + v - 1 by omega] at this
                exact this
              have hwt_next : shortcutParityWordC c x₀ (u + v) = true := by
                have := hv_t (by omega)
                unfold shortcutParityWordC at this ⊢; dsimp [y] at this
                rw [Nat.add_comm u v, Function.iterate_add_apply]
                exact this
              have hdrop := ascRunCount_shift_lt (L := L) (t := u + v) (w := shortcutParityWordC c x₀)
                (by omega) huv_lt hwf_last hwt_next
              set d' := ascRunCount (L - (u + v)) (fun k => shortcutParityWordC c x₀ ((u + v) + k))
              have hlog_z : Real.log (z : ℝ) / Real.log 2 = Real.log (y : ℝ) / Real.log 2 - (v : ℝ) := by
                have hzR : (z : ℝ) * (2 : ℝ) ^ v = (y : ℝ) := by exact_mod_cast hyv_eq
                have hlg := congrArg Real.log hzR
                rw [Real.log_mul (by exact_mod_cast (by omega : z ≠ 0)) (by positivity), Real.log_pow] at hlg
                rw [eq_sub_iff_add_eq]; field_simp [hl2.ne']; linarith
              rw [hlog_z] at hih_z
              have hpow_le : ascRunBase ^ (d' + 1) ≤
                  ascRunBase ^ ascRunCount L (shortcutParityWordC c x₀) :=
                pow_le_pow_right₀ hb_gt1.le hdrop
              have hpg' : (1 : ℝ) ≤ ascRunBase ^ d' := one_le_pow₀ hb_gt1.le
              have hstep_comb : (u : ℝ) + (v : ℝ) +
                  40 * (Real.log (y : ℝ) / Real.log 2 - (v : ℝ) + 2) * ascRunBase ^ d' ≤
                  40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) * ascRunBase ^ (d' + 1) := by
                have hb_def : ascRunBase = 33 / 20 := rfl
                rw [pow_succ, hb_def]
                rw [hb_def] at hpg'
                have h1 : 40 * (Real.log (y : ℝ) / Real.log 2 - (v : ℝ) + 2) ≤
                    64 * (Real.log (x₀ : ℝ) / Real.log 2) + 112 - 40 * (v : ℝ) := by
                  linarith [hlog_y_bound]
                have hdiff_nn : 0 ≤ 2 * (Real.log (x₀ : ℝ) / Real.log 2) + 20 + 40 * (v : ℝ) := by
                  positivity
                have hmul_p : (2 * (Real.log (x₀ : ℝ) / Real.log 2) + 20 + 40 * (v : ℝ)) * 1 ≤
                    (2 * (Real.log (x₀ : ℝ) / Real.log 2) + 20 + 40 * (v : ℝ)) * (33 / 20 : ℝ) ^ d' :=
                  mul_le_mul_of_nonneg_left hpg' hdiff_nn
                have hsub_p : 40 * (Real.log (y : ℝ) / Real.log 2 - (v : ℝ) + 2) * (33 / 20 : ℝ) ^ d' ≤
                    (64 * (Real.log (x₀ : ℝ) / Real.log 2) + 112 - 40 * (v : ℝ)) * (33 / 20 : ℝ) ^ d' :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
                linarith [hmul_p, hsub_p, hu_le_A1, hA_nn, show (0 : ℝ) ≤ (v : ℝ) by positivity]
              have hL_eq : (L : ℝ) = (u : ℝ) + (v : ℝ) + ((L - (u + v) : ℕ) : ℝ) := by
                exact_mod_cast (by omega : L = u + v + (L - (u + v)))
              exact (by linarith [hL_eq, hih_z, hstep_comb] :
                (L : ℝ) ≤ 40 * (Real.log (x₀ : ℝ) / Real.log 2 + 2) * ascRunBase ^ (d' + 1)).trans
                (mul_le_mul_of_nonneg_left hpow_le (by positivity))

end

end PostTaoBridge.OddCAscRunSuffixMinBase

/- APAF Bioinformatics | OddCAscRunSuffixMinBase.lean | Approved | 2026-12-24 -/
