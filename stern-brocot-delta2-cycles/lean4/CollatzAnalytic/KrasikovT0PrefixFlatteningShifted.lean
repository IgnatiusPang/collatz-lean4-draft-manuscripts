/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovT0PrefixFlatteningHighShell

/-!
# Unconditional `T0-prefix` Low-Shell `L¹` Decay (`SB #723` Shifted)

Proves Lemma 3 of `T0_PREFIX_PROOF_ANALYSIS.md` unconditionally on `p = 3`, `α = 1`
(`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. Spectral gap `twistedStepChar_gap_mod_phi_three_pow`:
   `1 - ‖twistedStepChar (2π j / φ(3^d))‖ ≥ 4 / 9^d` for `1 ≤ j < φ(3^d)`.
2. Low-shell superpolynomial `L¹` decay `p3_a1_twisted_low_shell_l1_superpoly`.
3. Re-exports `highShellProj` and `p3_a1_pref_high_shell_twisted_l1_superpoly` from
   `KrasikovT0PrefixFlatteningHighShell`.
-/

namespace CollatzAnalytic.KrasikovT0PrefixFlatteningShifted

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase

export CollatzAnalytic.KrasikovT0PrefixFlatteningHighShell
  (highShellProj highShellProj_add highShellProj_sum sum_highShellProj_norm_le_two
   zmodFTC_highShellProj p3_a1_pref_high_shell_twisted_l1_superpoly)

/-! ## 1. Low-Shell `L¹` Decay for Non-Trivial Characters `1 ≤ j < φ(3^d)` (Lemma 3) -/

/-- Spectral gap `1 - ‖twistedStepChar (2π j / φ(3^d))‖ ≥ 4 / 9^d` for `1 ≤ j < φ(3^d)`. -/
theorem twistedStepChar_gap_mod_phi_three_pow {d j : ℕ} (hd : 1 ≤ d)
    (hj1 : 1 ≤ j) (hj2 : j < Nat.totient (3 ^ d)) :
    ‖twistedStepChar (2 * Real.pi * (j : ℝ) / (Nat.totient (3 ^ d) : ℝ))‖ ≤ 1 - 4 / (9 : ℝ) ^ d := by
  set φ : ℕ := Nat.totient (3 ^ d)
  have hφ_eq : (φ : ℝ) = 2 * (3 : ℝ) ^ (d - 1) := by
    dsimp [φ]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < d)]; push_cast; ring
  have hφ_pos : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast (by omega : 0 < φ)
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (φ : ℝ)
  set ψ : ℝ := if 2 * j ≤ φ then θ else 2 * Real.pi - θ
  have hcos_eq : Real.cos θ = Real.cos ψ := by dsimp [ψ]; split_ifs <;> [rfl; exact (Real.cos_two_pi_sub θ).symm]
  have hψ_lo : 2 * Real.pi / (φ : ℝ) ≤ ψ := by
    dsimp [ψ, θ]; split_ifs with h
    · exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]) hφ_pos.le
    · have hj_le : (j : ℝ) ≤ (φ : ℝ) - 1 := by
        have h1 : (j : ℝ) + 1 ≤ (φ : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ φ)
        linarith
      rw [show 2 * Real.pi - 2 * Real.pi * (j : ℝ) / (φ : ℝ) = 2 * Real.pi * ((φ : ℝ) - (j : ℝ)) / (φ : ℝ) by
        field_simp [hφ_pos.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hj_le]) hφ_pos.le
  have hψ_hi : ψ ≤ Real.pi := by
    dsimp [ψ, θ]; split_ifs with h
    · rw [div_le_iff₀ hφ_pos]; nlinarith [Real.pi_pos, show 2 * (j : ℝ) ≤ (φ : ℝ) by exact_mod_cast h]
    · rw [show 2 * Real.pi - 2 * Real.pi * (j : ℝ) / (φ : ℝ) = 2 * Real.pi * ((φ : ℝ) - (j : ℝ)) / (φ : ℝ) by
        field_simp [hφ_pos.ne'], div_le_iff₀ hφ_pos]
      nlinarith [Real.pi_pos, show (φ : ℝ) < 2 * (j : ℝ) by exact_mod_cast (Nat.lt_of_not_ge h)]
  have hsin_lb : 2 / (φ : ℝ) ≤ Real.sin (ψ / 2) := by
    have hψ_pos : 0 < ψ := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) Real.pi_pos) hφ_pos) hψ_lo
    have h1 := Real.mul_le_sin (by linarith : 0 ≤ ψ / 2) (by linarith)
    have h2 : 2 / (φ : ℝ) ≤ 2 / Real.pi * (ψ / 2) :=
      (show 2 / (φ : ℝ) = 2 / Real.pi * ((2 * Real.pi / (φ : ℝ)) / 2) by field_simp [Real.pi_pos.ne', hφ_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith
  have h1m_cos : 8 / (φ : ℝ) ^ 2 ≤ 1 - Real.cos θ := by
    rw [hcos_eq, show 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 by
      have := Real.cos_two_mul (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring, Real.cos_sq'] at this; linarith]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (φ : ℝ)) hsin_lb 2
    rw [show (2 / (φ : ℝ)) ^ 2 = 4 / (φ : ℝ) ^ 2 by ring] at hsq
    rw [show 8 / (φ : ℝ) ^ 2 = 2 * (4 / (φ : ℝ) ^ 2) by ring]; linarith
  have h5_pos : 0 < 5 - 4 * Real.cos θ := by linarith [Real.cos_le_one θ]
  have h1m_sq : 8 / (9 : ℝ) ^ d ≤ 1 - ‖twistedStepChar θ‖ ^ 2 := by
    rw [twisted_geometric_characteristic_modulus_and_gaussian_decay.2.1 θ,
      show 1 - 1 / (5 - 4 * Real.cos θ) = 4 * (1 - Real.cos θ) / (5 - 4 * Real.cos θ) by
        field_simp [h5_pos.ne']; ring]
    have hφ_sq : (φ : ℝ) ^ 2 = 4 * (9 : ℝ) ^ (d - 1) := by
      rw [hφ_eq, mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul]; norm_num
    have h9d : (9 : ℝ) ^ d = 9 * (9 : ℝ) ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    calc 8 / (9 : ℝ) ^ d = 4 * (8 / (φ : ℝ) ^ 2) / 9 := by rw [hφ_sq, h9d]; field_simp
      _ ≤ 4 * (1 - Real.cos θ) / 9 := by gcongr
      _ ≤ 4 * (1 - Real.cos θ) / (5 - 4 * Real.cos θ) :=
          div_le_div_of_nonneg_left (by linarith [Real.cos_le_one θ]) h5_pos (by linarith [Real.neg_one_le_cos θ])
  have hnorm_le1 : ‖twistedStepChar θ‖ ≤ 1 := by
    nlinarith [h1m_sq, show 0 ≤ 8 / (9 : ℝ) ^ d by positivity, norm_nonneg (twistedStepChar θ)]
  have hfact : 1 - ‖twistedStepChar θ‖ ^ 2 ≤ 2 * (1 - ‖twistedStepChar θ‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnorm_le1) (sub_nonneg.mpr hnorm_le1)]
  rw [show 8 / (9 : ℝ) ^ d = 2 * (4 / (9 : ℝ) ^ d) by ring] at h1m_sq; linarith

/-- **Low-shell superpolynomial `L¹` decay for non-trivial characters (Lemma 3).** -/
theorem p3_a1_twisted_low_shell_l1_superpoly :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ d j b : ℕ, 1 ≤ d → 1 ≤ j →
      j < Nat.totient (3 ^ d) → 1 ≤ b →
      let θ : ℝ := 2 * Real.pi * (j : ℝ) / (Nat.totient (3 ^ d) : ℝ)
      let r : ℝ := 1 - 4 / (9 : ℝ) ^ d
      ∑ u : ZMod (3 ^ b), ‖syrTwistedDist b θ u‖ ≤
        r ^ b + (9 : ℝ) ^ d * Real.exp (Real.exp (c₁ * (p_deg : ℝ))) *
          (r ^ (b / 2) + (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg) := by
  obtain ⟨c₁, hc1_pos, hstep_de⟩ :=
    twisted_liftDiffC_l1_double_exp_decay CollatzAnalytic.tao_twisted_proposition_1_17_double_exp
  refine ⟨c₁, hc1_pos, fun p_deg hp1 d j b hd hj1 hj2 _ => ?_⟩
  intro θ r; have := neZero_three_pow b
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ d := by positivity
  have h9ge9 : (9 : ℝ) ≤ (9 : ℝ) ^ d := (pow_one (9 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith [div_le_one_of_le₀ (by linarith : (4 : ℝ) ≤ (9 : ℝ) ^ d) h9pos.le]
  have hr_lt1 : r < 1 := by dsimp [r]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) h9pos]
  have htau_le := twistedStepChar_gap_mod_phi_three_pow hd hj1 hj2
  let Cp : ℝ := Real.exp (Real.exp (c₁ * (p_deg : ℝ)))
  let E : ℕ → ℝ := fun m => ∑ u : ZMod (3 ^ m), ‖syrTwistedDist m θ u‖
  have hE0 : E 0 = 1 := by
    change ∑ u : ZMod 1, ‖geomTupleExpect 0 (fun l => if syracIterOffset (halfMod3Pow 0) l = u then
      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)‖ = 1
    rw [show (Finset.univ : Finset (ZMod 1)) = {0} by decide, Finset.sum_singleton]
    simp [geomTupleExpect, syracIterOffset]
  have hE_step : ∀ m : ℕ, E (m + 1) ≤ r * E m + Cp / ((m + 1 : ℕ) : ℝ) ^ p_deg := fun m => by
    have := neZero_three_pow (m + 1); have := neZero_three_pow m
    have havg : (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (m + 1)),
        ‖syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w)‖ = E m := by
      have hp := projMod3Pow_succ_avg m (fun u => ‖syrTwistedDist m θ u‖)
      have hmul := congrArg ((3 : ℝ) ^ m * ·) hp
      simp only [pow_succ'] at hmul
      field_simp [show (3 : ℝ) ^ m ≠ 0 by positivity] at hmul
      linarith
    calc E (m + 1) ≤ (∑ w, ‖syrTwistedDist (m + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w)‖) +
            ‖twistedStepChar θ‖ * ((1 / 3 : ℝ) * ∑ w, ‖syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w)‖) := by
          have htri : ∀ w : ZMod (3 ^ (m + 1)), ‖syrTwistedDist (m + 1) θ w‖ ≤
              ‖syrTwistedDist (m + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ *
                syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w)‖ +
              (1 / 3 : ℝ) * ‖twistedStepChar θ‖ * ‖syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w)‖ := fun w => by
            have h := norm_add_le
              (syrTwistedDist (m + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ *
                syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w))
              ((1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist m θ (projMod3Pow (m + 1) m (Nat.le_succ m) w))
            rwa [sub_add_cancel, norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num] at h
          refine (Finset.sum_le_sum fun w _ => htri w).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ Cp / ((m + 1 : ℕ) : ℝ) ^ p_deg + r * E m := by
          rw [havg]
          exact add_le_add (hstep_de p_deg hp1 θ m)
            (mul_le_mul_of_nonneg_right htau_le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      _ = _ := add_comm _ _
  have hunroll : ∀ n : ℕ, E n ≤ r ^ n + Cp * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg := by
    intro n; induction n with
    | zero => simp [hE0]
    | succ n ih =>
      have hrec := (hE_step n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr_nn) le_rfl)
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_add]
      have hsh : r * (Cp * ∑ k ∈ Finset.range n, r ^ (n - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg) =
          Cp * ∑ k ∈ Finset.range n, r ^ (n - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg := by
        rw [mul_left_comm, Finset.mul_sum]
        exact congrArg (Cp * ·) (Finset.sum_congr rfl fun k hk => by
          rw [show n - k = (n - 1 - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']; ring)
      rw [mul_add, hsh] at hrec; rw [pow_succ' r n]
      calc E (n + 1) ≤ r * r ^ n + Cp * ∑ k ∈ Finset.range n, r ^ (n - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg +
              Cp / ((n + 1 : ℕ) : ℝ) ^ p_deg := hrec
        _ = r * r ^ n + (Cp * ∑ k ∈ Finset.range n, r ^ (n - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg +
              Cp * (1 / ((n + 1 : ℕ) : ℝ) ^ p_deg)) := by ring
  have hgeom_sum : ∀ m : ℕ, ∑ k ∈ Finset.range m, r ^ k ≤ (9 : ℝ) ^ d / 4 := fun m => by
    have h1 := geom_sum_mul r m
    have hμ : (4 / (9 : ℝ) ^ d) * ∑ k ∈ Finset.range m, r ^ k ≤ 1 := by
      linarith [pow_nonneg hr_nn m, show 1 - r = 4 / (9 : ℝ) ^ d by dsimp [r]; ring]
    calc _ ≤ 1 / (4 / (9 : ℝ) ^ d) := (le_div_iff₀' (by positivity)).mpr hμ
      _ = _ := by field_simp
  have hsplit : ∑ k ∈ Finset.range b, r ^ (b - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg ≤
      (9 : ℝ) ^ d * (r ^ (b / 2) + (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg) := by
    have hpart := (Finset.sum_range_add (f := fun k => r ^ (b - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg) (b / 2) (b - b / 2)).symm
    rw [show b / 2 + (b - b / 2) = b by omega] at hpart
    rw [← hpart]
    have hlo : ∑ k ∈ Finset.range (b / 2), r ^ (b - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg ≤ (9 : ℝ) ^ d * r ^ (b / 2) := by
      have h1 : ∑ k ∈ Finset.range (b / 2), r ^ (b - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg ≤
          r ^ (b / 2) * ∑ k ∈ Finset.range (b / 2), r ^ k := by
        rw [← Finset.sum_range_reflect (fun k => r ^ k) (b / 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk =>
          (div_le_self (pow_nonneg hr_nn _) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos k))).trans ?_
        rw [← pow_add]; exact pow_le_pow_of_le_one hr_nn hr_lt1.le (by have := Finset.mem_range.mp hk; omega)
      nlinarith [hgeom_sum (b / 2), pow_nonneg hr_nn (b / 2), h9pos]
    have hhi : ∑ i ∈ Finset.range (b - b / 2), r ^ (b - 1 - (b / 2 + i)) / ((b / 2 + i + 1 : ℕ) : ℝ) ^ p_deg ≤
        (9 : ℝ) ^ d * ((2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg) := by
      have h1 : ∑ i ∈ Finset.range (b - b / 2), r ^ (b - 1 - (b / 2 + i)) / ((b / 2 + i + 1 : ℕ) : ℝ) ^ p_deg ≤
          ((2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg) * ∑ i ∈ Finset.range (b - b / 2), r ^ i := by
        rw [← Finset.sum_range_reflect (fun i => r ^ i) (b - b / 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hinv : 1 / ((b / 2 + i + 1 : ℕ) : ℝ) ^ p_deg ≤ (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ 2 * (b / 2 + i + 1))) p_deg
        rw [show b - 1 - (b / 2 + i) = b - b / 2 - 1 - i by omega, div_eq_mul_one_div, mul_comm (r ^ _)]
        exact mul_le_mul_of_nonneg_right hinv (pow_nonneg hr_nn _)
      nlinarith [hgeom_sum (b - b / 2), show 0 ≤ (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg by positivity, h9pos]
    linarith [hlo, hhi]
  calc E b ≤ r ^ b + Cp * ∑ k ∈ Finset.range b, r ^ (b - 1 - k) / ((k + 1 : ℕ) : ℝ) ^ p_deg := hunroll b
    _ ≤ r ^ b + Cp * ((9 : ℝ) ^ d * (r ^ (b / 2) + (2 : ℝ) ^ p_deg / ((b + 1 : ℕ) : ℝ) ^ p_deg)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsplit (by positivity))
    _ = _ := by ring

/-! ## 2. `ExactPrefixGood` Polynomial `L²` Bound & Exact Joint Fourier Inversion -/

private lemma sh_sum_take_ge {l₀ : List ℕ} (hl₀ : ∀ a ∈ l₀, 1 ≤ a) :
    ∀ k ≤ l₀.length, k ≤ (l₀.take k).sum := by
  induction l₀ with
  | nil => intro k hk; simp at hk; subst hk; simp
  | cons a l' ih =>
    intro k hk; cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.sum_cons]
      have ha1 := hl₀ a (by simp)
      have hih := ih (fun x hx => hl₀ x (by simp [hx])) k' (by simp at hk; omega); omega

private lemma sh_exactPrefixGood_fiber_card_le_ext {b d d' S : ℕ} (u : ZMod (3 ^ (b + d))) :
    (((boundedTuples S b).filter (fun l =>
      ExactPrefixGood d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = u)).card : ℝ) ≤
      (b : ℝ) * (2 : ℝ) ^ d' * (2 : ℝ) ^ S / (3 : ℝ) ^ (b + d) + 1 := by
  have := neZero_three_pow (b + d)
  let S_f := (boundedTuples S b).filter (fun l => ExactPrefixGood d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = u)
  let Q : ℕ := 3 ^ (b + d); let M : ℕ := b * 2 ^ d' * 2 ^ S; let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S l) / Q
  have hmap : ∀ l ∈ S_f, qmap l ∈ Finset.range (M / Q + 1) := fun l hl => by
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by
      rw [← hsum]; exact (syracIterScaledNat_le_of_exactPrefixGood hpg).trans_eq (by rw [(mem_boundedTuples_iff.mp hbd).1, hsum]))))
  have hinj : Set.InjOn qmap S_f := fun l₁ hl₁ l₂ hl₂ heq => by
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hz1 : ((syracIterScaledNat S l₁ : ℕ) : ZMod Q) = (2 : ZMod Q) ^ S * u := by
      rw [show syracIterScaledNat S l₁ = syracIterScaledNat l₁.sum l₁ by rw [hsum1],
        syracIterScaledNat_zmod_eq (b + d) l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S l₂ : ℕ) : ZMod Q) = (2 : ZMod Q) ^ S * u := by
      rw [show syracIterScaledNat S l₂ = syracIterScaledNat l₂.sum l₂ by rw [hsum2],
        syracIterScaledNat_zmod_eq (b + d) l₂, hsum2, hoff2]
    refine syracIterScaledNat_injective ((mem_boundedTuples_iff.mp hbd1).1.trans (mem_boundedTuples_iff.mp hbd2).1.symm)
      (hsum1.trans hsum2.symm) (fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1)
      (fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1) ?_
    rw [hsum1, hsum2]
    calc syracIterScaledNat S l₁ = Q * qmap l₁ + syracIterScaledNat S l₁ % Q := (Nat.div_add_mod _ Q).symm
      _ = Q * qmap l₂ + syracIterScaledNat S l₂ % Q := by rw [heq, ← ZMod.val_natCast, hz1, ← hz2, ZMod.val_natCast]
      _ = syracIterScaledNat S l₂ := Nat.div_add_mod _ Q
  have hc1 : (S_f.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hdiv : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) :=
    (le_div_iff₀ (by dsimp [Q]; positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self M Q)
  calc (S_f.card : ℝ) ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = _ := by dsimp [M, Q]; push_cast; ring

/-- **Haar-normalised `ExactPrefixGood` polynomial `L²` bound on `ZMod (3^(b+d))` (Lemma 4).** -/
theorem p3_a1_pref_l2_poly_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    (1 / (Nat.totient (3 ^ (b + d)) : ℝ)) * ∑ w : ZMod (3 ^ (b + d)),
      (p3PrefDensity c b d w) ^ 2 ≤ (44 / 3 : ℝ) * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 ∧
    ∀ θ : ℝ, (1 / (Nat.totient (3 ^ (b + d)) : ℝ)) * ∑ w : ZMod (3 ^ (b + d)),
      ‖p3TwistedDensity c b d θ w‖ ^ 2 ≤ (44 / 3 : ℝ) * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
  have := neZero_three_pow (b + d)
  let Q : ℝ := (3 : ℝ) ^ (b + d)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  let g_core : ℕ → ZMod (3 ^ (b + d)) → ℝ := fun d' w => Q * geomRealTupleExpect b (fun l =>
    if IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)
  let g_tail : ZMod (3 ^ (b + d)) → ℝ := fun w => Q * geomRealTupleExpect b (fun l =>
    if 5 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)
  have hgc_nn : ∀ d' w, 0 ≤ g_core d' w := fun _ _ => mul_nonneg hQ_pos.le (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hgt_nn : ∀ w, 0 ≤ g_tail w := fun _ => mul_nonneg hQ_pos.le (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hdecomp : ∀ w, Q * syracIterDist b (b + d) w = (∑ d' ∈ Finset.range (b + 1), g_core d' w) + g_tail w := fun w => by
    change Q * geomRealTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0) = _
    have hsp : geomRealTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
        (∑ d' ∈ Finset.range (b + 1), geomRealTupleExpect b (fun l =>
          if IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)) +
          geomRealTupleExpect b (fun l => if 5 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (b + 1)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num),
        ← geomRealTupleExpect_add_of_bd b (b + 1 : ℝ) (by positivity) _ _
          (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
            (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans (by simp)⟩)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> [exact_mod_cast Nat.le_add_left 1 b; positivity]⟩)]
      refine geomRealTupleExpect_congr_len b _ _ fun l hlen hpos => ?_
      by_cases hw : syracIterOffset (halfMod3Pow (b + d)) l = w
      · by_cases h5 : l.sum ≤ 5 * b
        · obtain ⟨d₀, hd₀, hbk₀⟩ := exists_isExactBucket_le (exactPrefixGood_of_ge_len le_rfl hlen hpos)
          have hsd : (∑ d' ∈ Finset.range (b + 1), if IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single d₀ (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd (isExactBucket_unique h.1 hbk₀) hne) (fun h => absurd hd₀ h)]
            simp [hbk₀, h5, hw]
          rw [show (if 5 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) = 0 by
            simp [not_lt.mpr h5], add_zero]
          simpa [hw, h5] using hsd.symm
        · simp [hw, h5, show 5 * b < l.sum by omega]
      · simp [hw]
    rw [hsp, mul_add, Finset.mul_sum]
  have hbk_dens : ∀ d' S w, Q * geomRealTupleExpect b (fun l =>
      if IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) ≤
      ((b + 1 : ℕ) : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ d' := fun d' S w => by
    let P_f := (boundedTuples S b).filter (fun l => IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w)
    have hce : geomRealTupleExpect b (fun l => if IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
        (P_f.card : ℝ) * (1 / 2 : ℝ) ^ S := by
      have h1 := geomRealTupleExpect_eq_finset_sum_of_sum_eq b S S le_rfl (fun l => IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w)
      rw [show ((boundedTuples S b).filter (fun l => l.sum = S ∧ (IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w))).card = P_f.card by
        congr 1; ext l; simp only [Finset.mem_filter, P_f]; tauto] at h1
      exact (geomRealTupleExpect_congr_len b _ _ fun l _ _ => by
        by_cases hc : IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w
        · simp [hc]
        · simp [hc]).trans h1
    rw [hce]; by_cases hne : P_f.Nonempty
    · obtain ⟨l₀, hl₀⟩ := hne; rcases Finset.mem_filter.mp hl₀ with ⟨hbd₀, hbk₀, hsum₀, _⟩
      have h32 : Q * (1 / 2 : ℝ) ^ S ≤ (3 : ℝ) ^ d * (2 : ℝ) ^ d' := by
        have hr : (3 : ℝ) ^ b ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ d' := by
          rw [← pow_add]; exact_mod_cast (by rw [← (mem_boundedTuples_iff.mp hbd₀).1, ← hsum₀]; exact hbk₀.1.2 : 3 ^ b ≤ 2 ^ (S + d'))
        calc Q * (1 / 2 : ℝ) ^ S = (3 : ℝ) ^ d * ((3 : ℝ) ^ b / (2 : ℝ) ^ S) := by dsimp [Q]; rw [pow_add, one_div, inv_pow]; ring
          _ ≤ (3 : ℝ) ^ d * (((2 : ℝ) ^ S * (2 : ℝ) ^ d') / (2 : ℝ) ^ S) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr (by positivity)) (by positivity)
          _ = _ := by field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity]
      have hcl : (P_f.card : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ d' * (2 : ℝ) ^ S / Q + 1 :=
        (Nat.cast_le.mpr (Finset.card_le_card fun l hl => by rcases Finset.mem_filter.mp hl with ⟨h1, h2, h3, h4⟩; exact Finset.mem_filter.mpr ⟨h1, h2.1, h3, h4⟩)).trans
          (sh_exactPrefixGood_fiber_card_le_ext w)
      calc Q * ((P_f.card : ℝ) * (1 / 2 : ℝ) ^ S) ≤ Q * (((b : ℝ) * (2 : ℝ) ^ d' * (2 : ℝ) ^ S / Q + 1) * (1 / 2 : ℝ) ^ S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcl (by positivity)) hQ_pos.le
        _ = (b : ℝ) * (2 : ℝ) ^ d' + Q * (1 / 2 : ℝ) ^ S := by rw [one_div, inv_pow]; field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity, hQ_pos.ne']
        _ ≤ _ := by push_cast; nlinarith [h32, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := d), show (0 : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ d' by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]; positivity
  have hlinf_c : ∀ d' ∈ Finset.range (b + 1), ∀ w, g_core d' w ≤ 5 * ((b + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ d * (2 : ℝ) ^ d' := fun d' _ w => by
    dsimp [g_core]; rw [show geomRealTupleExpect b (fun l => if IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.Icc b (5 * b), geomRealTupleExpect b (fun l => if IsExactBucket d' l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0) by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc b (5 * b)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_congr_len b _ _ fun l hlen hpos => ?_
      by_cases hc : IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w
      · rw [Finset.sum_eq_single l.sum (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd h.2.1.symm hne)
          (fun h => absurd (Finset.mem_Icc.mpr ⟨by rw [← hlen]; simpa using sh_sum_take_ge hpos l.length le_rfl, hc.2.1⟩) h)]; simp [hc]
      · rw [Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun (h : IsExactBucket d' l ∧ l.sum = S ∧ _) => absurd ⟨h.1, h.2.1 ▸ (Finset.mem_Icc.mp hS).2, h.2.2⟩ hc]; simp [hc], Finset.mul_sum]
    calc _ ≤ ∑ _S ∈ Finset.Icc b (5 * b), ((b + 1 : ℕ) : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ d' := Finset.sum_le_sum fun S _ => hbk_dens d' S w
      _ = (((Finset.Icc b (5 * b)).card : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ d') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * ((b + 1 : ℕ) : ℝ)) * (((b + 1 : ℕ) : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ d') :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc b (5 * b)).card ≤ 5 * (b + 1))) (by positivity)
      _ = _ := by ring
  have hl1_c : ∀ d' ∈ Finset.range (b + 1), (1 / Q) * ∑ w, g_core d' w ≤ 2 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d' : ℝ)) := fun d' _ => by
    have hsw : (1 / Q) * ∑ w, g_core d' w ≤ geomRealTupleExpect b (fun l => if IsExactBucket d' l then (1 : ℝ) else 0) := by
      dsimp [g_core]; rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hws : ∀ l : List ℕ, (∑ w : ZMod (3 ^ (b + d)), if IsExactBucket d' l ∧ l.sum ≤ 5 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
          if IsExactBucket d' l ∧ l.sum ≤ 5 * b then 1 else 0 := fun l => by
        by_cases hls : IsExactBucket d' l ∧ l.sum ≤ 5 * b
        · rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [hls, Ne.symm hne]) (by simp)]; simp [hls]
        · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hls]; simp [hls]
      simp_rw [hws]; rw [← mul_assoc, one_div_mul_cancel hQ_pos.ne', one_mul]
      exact geomRealTupleExpect_mono_of_bd b 1 (by norm_num) _ _ (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num) (fun l _ _ => by by_cases hbk : IsExactBucket d' l <;> simp [hbk]; split_ifs <;> norm_num)
    refine hsw.trans ?_; by_cases hd0 : d' = 0
    · subst hd0; exact (geomRealTupleExpect_le_const b 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num).trans (by simp; exact_mod_cast (by omega : 1 ≤ 2 * (b + 1)))
    · have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero hd0
      have hbad : geomRealTupleExpect b (fun l => if IsExactBucket d' l then (1 : ℝ) else 0) ≤ geomRealTupleExpect b (fun l => if ¬ ExactPrefixGood (d' - 1) l then (1 : ℝ) else 0) :=
        geomRealTupleExpect_mono_of_bd b 1 (by norm_num) _ _ (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num) (fun l _ _ => by by_cases hbk : IsExactBucket d' l <;> [simp [hbk, hbk.2.resolve_left hd0]; (simp only [hbk, ↓reduceIte]; split_ifs <;> norm_num)])
      have htail : geomRealTupleExpect b (fun l => if ¬ ExactPrefixGood (d' - 1) l then (1 : ℝ) else 0) ≤ (b : ℝ) * (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) := by
        have hsumm := summable_geomRealExpect_pow_ratio (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hval : geomRealExpect (fun a : ℕ => (1 / 2 : ℝ) ^ a) = 1 / 3 := by rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)]; norm_num
        let ind_r : ℕ → List ℕ → ℝ := fun r l => if 2 ^ ((l.take r).sum + (d' - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ ((l.take r).sum + (d' - 1)) < 3 ^ b) then 1 else 0
        have hmono := geomRealTupleExpect_mono_of_bd b (max 1 (b : ℝ)) (by positivity)
          (fun l => if ¬ ExactPrefixGood (d' - 1) l then (1 : ℝ) else 0)
          (fun l => ∑ r ∈ Finset.Icc 1 b, ind_r r l)
          (fun _ _ _ => by split_ifs <;> exact ⟨by norm_num, le_trans (by norm_num) (le_max_left (1 : ℝ) (b : ℝ))⟩)
          (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num,
            (Finset.sum_le_sum fun _ _ => (by dsimp [ind_r]; split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans
              (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact le_trans (by exact_mod_cast (by omega : b + 1 - 1 ≤ b)) (le_max_right _ _))⟩)
          (fun l hlen _ => by
            by_cases hpg : ExactPrefixGood (d' - 1) l
            · simp only [hpg, not_true_eq_false, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num
            · simp only [hpg, not_false_eq_true, ↓reduceIte]; unfold ExactPrefixGood at hpg; push Not at hpg
              by_cases h1 : ∀ r < l.length, 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + (d' - 1))
              · linarith [Finset.single_le_sum (s := Finset.Icc 1 b) (f := fun r => ind_r r l) (fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num) (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩),
                  show ind_r b l = 1 by dsimp [ind_r]; simp [show 2 ^ ((l.take b).sum + (d' - 1)) < 3 ^ b by rw [← hlen, List.take_length]; exact hpg h1]]
              · push Not at h1; obtain ⟨r0, hr0, hbad0⟩ := h1
                have hmem : r0 + 1 ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr ⟨Nat.succ_pos r0, by omega⟩
                linarith [Finset.single_le_sum (s := Finset.Icc 1 b) (f := fun r => ind_r r l) (fun _ _ => by dsimp [ind_r]; split_ifs <;> norm_num) hmem,
                  show ind_r (r0 + 1) l = 1 by dsimp [ind_r]; simp [hbad0]])
        rw [geomRealTupleExpect_finset_sum_of_bd (Finset.Icc 1 b) b 1 (by norm_num) _ (fun _ _ _ _ _ => by dsimp [ind_r]; split_ifs <;> norm_num)] at hmono
        calc _ ≤ ∑ _r ∈ Finset.Icc 1 b, (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) := hmono.trans (Finset.sum_le_sum fun r hr => by
              rw [Finset.mem_Icc] at hr
              let ind₁ : List ℕ → ℝ := fun l₁ => if 2 ^ (l₁.sum + (d' - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ (l₁.sum + (d' - 1)) < 3 ^ b) then 1 else 0
              rw [show geomRealTupleExpect b (ind_r r) = geomRealTupleExpect (r + (b - r)) (fun l => ind₁ (l.take r)) by conv_lhs => arg 1; rw [show b = r + (b - r) by omega],
                geomRealTupleExpect_append_split r (b - r) (fun l₁ _ => ind₁ l₁)]
              simp_rw [show ∀ l₁, geomRealTupleExpect (b - r) (fun _ => ind₁ l₁) = ind₁ l₁ from fun l₁ => by
                rw [show (fun _ : List ℕ => ind₁ l₁) = fun _ => ind₁ l₁ * 1 by funext _; ring, geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]]
              have hind := geomRealTupleExpect_indicator_le_prod (m := r) (P := fun l₁ => 2 ^ (l₁.sum + (d' - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ (l₁.sum + (d' - 1)) < 3 ^ b))
                (f := fun a : ℕ => (1 / 2 : ℝ) ^ a) (C := (3 : ℝ) ^ r * (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ))) (by positivity) (fun _ => by positivity) hsumm fun l₁ _ _ hP => by
                have h3r : 2 ^ (l₁.sum + (d' - 1)) < 3 ^ r := by rcases hP with h1 | ⟨rfl, h2⟩ <;> [exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)); exact h2]
                have hp_le : (2 : ℝ) ^ l₁.sum * (2 : ℝ) ^ (d' - 1) ≤ (3 : ℝ) ^ r := by rw [← pow_add]; exact_mod_cast h3r.le
                rw [list_map_pow_prod, show ((1 / 2 : ℝ) ^ l₁.sum) = ((2 : ℝ) ^ l₁.sum)⁻¹ by simp [one_div],
                  show (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (d' - 1))⁻¹ by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]]
                calc (1 : ℝ) = ((2 : ℝ) ^ l₁.sum * (2 : ℝ) ^ (d' - 1)) * ((2 : ℝ) ^ (d' - 1))⁻¹ * ((2 : ℝ) ^ l₁.sum)⁻¹ := by
                        field_simp [show (2 : ℝ) ^ l₁.sum ≠ 0 by positivity, show (2 : ℝ) ^ (d' - 1) ≠ 0 by positivity]
                  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le (by positivity)) (by positivity)
              rw [hval] at hind; exact hind.trans_eq (by rw [show (3 : ℝ) ^ r * (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ r = ((3 : ℝ) * (1 / 3 : ℝ)) ^ r * (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) by rw [mul_pow]; ring]; norm_num))
          _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      have ht := hbad.trans htail
      rw [show (2 : ℝ) ^ (-((d' - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(d' : ℝ)) by
        rw [Nat.cast_sub hd1, Nat.cast_one, show -((d' : ℝ) - 1) = 1 + -(d' : ℝ) by ring, Real.rpow_add (by norm_num), Real.rpow_one]] at ht
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ b : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ)) (show 0 ≤ 2 * (2 : ℝ) ^ (-(d' : ℝ)) by positivity)]
  have hcore_tot : (1 / Q) * ∑ w, (∑ d' ∈ Finset.range (b + 1), g_core d' w) ^ 2 ≤ 10 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    have hl2_c : ∀ d' ∈ Finset.range (b + 1), (1 / Q) * ∑ w, (g_core d' w) ^ 2 ≤ 10 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 3 := fun d' hd' => by
      let Md : ℝ := 5 * ((b + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ d * (2 : ℝ) ^ d'
      have hpt : ∑ w, (g_core d' w) ^ 2 ≤ Md * ∑ w, g_core d' w := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_c d' hd' w) (hgc_nn d' w)
      have h2id : (2 : ℝ) ^ d' * (2 : ℝ) ^ (-(d' : ℝ)) = 1 := by rw [← Real.rpow_natCast (2 : ℝ) d', ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc (1 / Q) * ∑ w, (g_core d' w) ^ 2 ≤ Md * ((1 / Q) * ∑ w, g_core d' w) := by linarith [mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 / Q)]
        _ ≤ Md * (2 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d' : ℝ))) := mul_le_mul_of_nonneg_left (hl1_c d' hd') (by positivity)
        _ = 10 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ d' * (2 : ℝ) ^ (-(d' : ℝ))) := by dsimp [Md]; ring
        _ = _ := by rw [h2id, mul_one]
    calc _ ≤ (1 / Q) * ∑ w, ((b + 1 : ℕ) : ℝ) * ∑ d' ∈ Finset.range (b + 1), (g_core d' w) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (b + 1)) (fun _ => (1 : ℝ)) (fun d' => g_core d' w)) (by positivity)
      _ = ((b + 1 : ℕ) : ℝ) * ∑ d' ∈ Finset.range (b + 1), ((1 / Q) * ∑ w, (g_core d' w) ^ 2) := by rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring_nf
      _ ≤ ((b + 1 : ℕ) : ℝ) * ∑ _d' ∈ Finset.range (b + 1), (10 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl2_c) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have htail_tot : (1 / Q) * ∑ w, (g_tail w) ^ 2 ≤ (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    have hl1_t : (1 / Q) * ∑ w, g_tail w ≤ (32 / 81 : ℝ) ^ b := by
      dsimp [g_tail]; rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hws : (fun l => ∑ w : ZMod (3 ^ (b + d)), if 5 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) = fun l => if 5 * b < l.sum then 1 else 0 :=
        funext fun l => by by_cases h5 : 5 * b < l.sum <;> [rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [h5, Ne.symm hne]) (by simp)]; rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 h5]] <;> simp [h5]
      rw [hws, ← mul_assoc, one_div_mul_cancel hQ_pos.ne', one_mul]
      have hsumm := summable_geomRealExpect_pow_ratio (t := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      have hind := geomRealTupleExpect_indicator_le_prod (m := b) (P := fun l => 5 * b < l.sum) (f := fun a => (3 / 2 : ℝ) ^ a) (C := (2 / 3 : ℝ) ^ (5 * b)) (by positivity) (fun _ => by positivity) hsumm fun l _ _ hlt => by
        rw [list_map_pow_prod]; calc (1 : ℝ) = (2 / 3 : ℝ) ^ (5 * b) * (3 / 2 : ℝ) ^ (5 * b) := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt.le) (by positivity)
      rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num), show (3 / 2 : ℝ) / (2 - 3 / 2) = (3 : ℝ) by norm_num] at hind
      exact hind.trans_eq (by rw [pow_mul, ← mul_pow]; norm_num)
    have hlinf_t : ∀ w, g_tail w ≤ (3 : ℝ) ^ d * (32 / 27 : ℝ) ^ b := fun w => by
      have hsb : ∑ u, g_tail u ≤ Q * (32 / 81 : ℝ) ^ b := by have := mul_le_mul_of_nonneg_left hl1_t hQ_pos.le; rwa [← mul_assoc, mul_one_div_cancel hQ_pos.ne', one_mul] at this
      exact (Finset.single_le_sum (fun u _ => hgt_nn u) (Finset.mem_univ w)).trans
        (hsb.trans_eq (by dsimp [Q]; rw [pow_add, mul_right_comm ((3 : ℝ) ^ b), ← mul_pow]; norm_num; ring))
    have h1 : (1 / Q) * ∑ w, (g_tail w) ^ 2 ≤ (3 : ℝ) ^ d := by
      have hpt : ∑ w, (g_tail w) ^ 2 ≤ ((3 : ℝ) ^ d * (32 / 27 : ℝ) ^ b) * ∑ w, g_tail w := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_t w) (hgt_nn w)
      have hmul : (1 / Q) * ∑ w, (g_tail w) ^ 2 ≤ ((3 : ℝ) ^ d * (32 / 27 : ℝ) ^ b) * (32 / 81 : ℝ) ^ b :=
        (by linarith [mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 / Q)] : _ ≤ ((3 : ℝ) ^ d * (32 / 27 : ℝ) ^ b) * ((1 / Q) * ∑ w, g_tail w)).trans (mul_le_mul_of_nonneg_left hl1_t (by positivity))
      exact hmul.trans (by rw [mul_assoc, ← mul_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos b)))
  have hzmod : (1 / Q) * ∑ w, (Q * syracIterDist b (b + d) w) ^ 2 ≤ 22 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    calc _ ≤ (1 / Q) * ∑ w, (2 * (∑ d' ∈ Finset.range (b + 1), g_core d' w) ^ 2 + 2 * (g_tail w) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => by rw [hdecomp w]; nlinarith [sq_nonneg ((∑ d' ∈ Finset.range (b + 1), g_core d' w) - g_tail w)]) (by positivity)
      _ = 2 * ((1 / Q) * ∑ w, (∑ d' ∈ Finset.range (b + 1), g_core d' w) ^ 2) + 2 * ((1 / Q) * ∑ w, (g_tail w) ^ 2) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ _ := by linarith [hcore_tot, htail_tot]
  have hunit := isUnit_intCast_zmod_three_pow hc (b + d)
  have hφ := totient_three_pow_eq_two_thirds (b + d) (by omega)
  have hpref : (1 / (Nat.totient (3 ^ (b + d)) : ℝ)) * ∑ w, (p3PrefDensity c b d w) ^ 2 ≤ (44 / 3 : ℝ) * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    have hconj : ∑ w : ZMod (3 ^ (b + d)), (p3PrefDist c b d w) ^ 2 = ∑ w : ZMod (3 ^ (b + d)), (syracIterDist b (b + d) w) ^ 2 :=
      Fintype.sum_equiv
        { toFun := fun w => (c : ZMod (3 ^ (b + d)))⁻¹ * w, invFun := fun w => (c : ZMod (3 ^ (b + d))) * w
          left_inv := fun w => by dsimp only; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
          right_inv := fun w => by dsimp only; rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] } _ _ (fun _ => rfl)
    have hse : ∑ w, (p3PrefDensity c b d w) ^ 2 = (4 / 9 : ℝ) * ∑ w, (Q * syracIterDist b (b + d) w) ^ 2 := by
      unfold p3PrefDensity; simp_rw [mul_pow, ← Finset.mul_sum, hconj, hφ]; dsimp [Q]; ring
    rw [hse, hφ, show 1 / ((2 / 3 : ℝ) * Q) * ((4 / 9 : ℝ) * ∑ w, (Q * syracIterDist b (b + d) w) ^ 2) =
      (2 / 3 : ℝ) * ((1 / Q) * ∑ w, (Q * syracIterDist b (b + d) w) ^ 2) by ring]; linarith [hzmod]
  exact ⟨hpref, fun θ => (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_p3TwistedDensity_le_pref c b d θ w) 2) (by positivity)).trans hpref⟩

/-- Exact joint `(Y_b mod 3^(b+d), S_b mod φ(3^d))` distribution. -/
def p3JointDist (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) (s : ZMod (Nat.totient (3 ^ d))) : ℝ :=
  geomRealTupleExpect b (fun l =>
    if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w ∧
        (l.sum : ZMod (Nat.totient (3 ^ d))) = s then 1 else 0)

/-- Haar-normalised joint density `H_{b,d}^{joint}(w, s) = φ(3^(b+d)) * φ(3^d) * p3JointDist`. -/
def p3JointDensity (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d))) (s : ZMod (Nat.totient (3 ^ d))) : ℝ :=
  (Nat.totient (3 ^ (b + d)) : ℝ) * (Nat.totient (3 ^ d) : ℝ) * p3JointDist c b d w s

/-- Exact discrete Fourier inversion on `ZMod (Nat.totient (3 ^ d))`. -/
theorem p3JointDist_fourier_inversion (c : ℤ) (b d : ℕ) (w : ZMod (3 ^ (b + d)))
    (s : ZMod (Nat.totient (3 ^ d))) :
    let φ := Nat.totient (3 ^ d)
    letI : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
    (p3JointDist c b d w s : ℂ) =
      (∑ j : ZMod φ, stdChar φ (-j * s) *
        p3TwistedDist c b d (2 * Real.pi * (j.val : ℝ) / (φ : ℝ)) w) / (φ : ℂ) := by
  intro φ; have : NeZero φ := ⟨(Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)).ne'⟩
  have hφ_pos : 1 ≤ φ := Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) d)
  unfold p3TwistedDist
  have hpull : ∀ j : ZMod φ, stdChar φ (-j * s) *
      geomTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w then
        Complex.exp (((2 * Real.pi * (j.val : ℝ) / (φ : ℝ) * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
      geomTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w then
        stdChar φ (j * ((l.sum : ZMod φ) - s)) else 0) := fun j => by
    rw [← geomTupleExpect_mul_left]; refine geomTupleExpect_congr_len b _ _ fun l _ => ?_
    by_cases ho : syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w
    · simp only [ho, ↓reduceIte]
      have he : Complex.exp (((2 * Real.pi * (j.val : ℝ) / (φ : ℝ) * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) =
          stdChar φ (j * (l.sum : ZMod φ)) := by
        unfold stdChar
        have hvm : (j * (l.sum : ZMod φ)).val = (j.val * l.sum) % φ := by
          rw [show j * (l.sum : ZMod φ) = ((j.val * l.sum : ℕ) : ZMod φ) by rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.val_natCast]
        have hdm : ((j.val * l.sum : ℕ) : ℝ) = ((j.val * l.sum / φ : ℕ) : ℝ) * (φ : ℝ) + ((j.val * l.sum % φ : ℕ) : ℝ) := by
          have hn := (Nat.div_add_mod (j.val * l.sum) φ).symm
          rw [mul_comm φ] at hn; exact_mod_cast hn
        rw [hvm]; apply Complex.exp_eq_exp_iff_exists_int.mpr
        refine ⟨((j.val * l.sum / φ : ℕ) : ℤ), ?_⟩
        have hφ_ne : (φ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdm_c : ((j.val : ℂ) * (l.sum : ℂ)) = ((j.val * l.sum / φ : ℕ) : ℂ) * (φ : ℂ) + ((j.val * l.sum % φ : ℕ) : ℂ) := by
          exact_mod_cast (show j.val * l.sum = (j.val * l.sum / φ) * φ + j.val * l.sum % φ by
            have hn := (Nat.div_add_mod (j.val * l.sum) φ).symm; rwa [mul_comm φ] at hn)
        have hlhs : ((2 * Real.pi * (j.val : ℝ) / (φ : ℝ) * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I =
            2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) * (l.sum : ℂ)) / (φ : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast]; ring
        have hrhs : 2 * (Real.pi : ℂ) * Complex.I * ((j.val * l.sum % φ : ℕ) : ℂ) / (φ : ℂ) +
            (((j.val * l.sum / φ : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            2 * (Real.pi : ℂ) * Complex.I * (((j.val * l.sum / φ : ℕ) : ℂ) * (φ : ℂ) + ((j.val * l.sum % φ : ℕ) : ℂ)) / (φ : ℂ) := by
          rw [Int.cast_natCast]; field_simp [hφ_ne]; ring
        rw [hlhs, hdm_c, ← hrhs]
      rw [he, ← stdChar_add]; congr 1; ring
    · simp [ho]
  simp_rw [hpull]
  rw [← geomTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> simp [norm_stdChar])]
  have hinner : (fun l => ∑ j : ZMod φ, if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w then
      stdChar φ (j * ((l.sum : ZMod φ) - s)) else 0) =
      fun l => (φ : ℂ) * (if syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w ∧ (l.sum : ZMod φ) = s then 1 else 0) :=
    funext fun l => by
      by_cases ho : syracIterOffset (halfMod3Pow (b + d)) l = (c : ZMod (3 ^ (b + d)))⁻¹ * w
      · simp only [ho, true_and, ↓reduceIte]
        have hs := sum_stdChar_mul φ hφ_pos ((l.sum : ZMod φ) - s)
        have hcom : ∑ j : ZMod φ, stdChar φ (j * ((l.sum : ZMod φ) - s)) = ∑ j : ZMod φ, stdChar φ (((l.sum : ZMod φ) - s) * j) :=
          Finset.sum_congr rfl fun _ _ => by ring_nf
        rw [hcom, hs]; by_cases hls : (l.sum : ZMod φ) = s <;> simp [hls, sub_eq_zero]
      · simp [ho]
  rw [hinner, geomTupleExpect_mul_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  unfold p3JointDist
  rw [← geomTupleExpect_ofReal b 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> norm_num)]
  exact geomTupleExpect_congr_len b _ _ fun _ _ => by split_ifs <;> simp

/-! ## 3. Unit Type, Positivity, Interpolation, & Fibre Helpers -/

/-- Type of unit residues `(ℤ / 3^k ℤ)ˣ` (cardinality `φ(3^k)`). -/
abbrev P3Unit (k : ℕ) := { w : ZMod (3 ^ k) // ¬ 3 ∣ w.val }

lemma card_p3Unit (k : ℕ) (hk : 1 ≤ k) : Fintype.card (P3Unit k) = Nat.totient (3 ^ k) := by
  have := neZero_three_pow k
  rw [Fintype.card_subtype, Finset.filter_congr fun w _ =>
    (ramanujan_coprime_prime_pow_iff (p := 3) (d := k) (by decide) hk w).symm]
  exact zmod_coprime_filter_card (3 ^ k)

/-- Exact `3`-adic unit lifting bijection `P3Unit b × ZMod (3^d) ≃ P3Unit (b + d)`. -/
def p3UnitLiftEquiv (b d : ℕ) (hb : 1 ≤ b) : P3Unit b × ZMod (3 ^ d) ≃ P3Unit (b + d) where
  toFun p := ⟨((p.1.val.val + p.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + d))), by
    have hlt : p.1.val.val + p.2.val * 3 ^ b < 3 ^ (b + d) := by
      rw [pow_add]; have := ZMod.val_lt p.1.val; have := ZMod.val_lt p.2; nlinarith
    have hb3 : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', show b - 1 + 1 = b by omega]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    intro hd; exact p.1.property ((Nat.dvd_add_left ⟨p.2.val * 3 ^ (b - 1), by rw [hb3]; ring⟩).mp hd)⟩
  invFun w := (⟨projMod3Pow (b + d) b (Nat.le_add_right b d) w.val, by
      rw [show (projMod3Pow (b + d) b (Nat.le_add_right b d) w.val).val = w.val.val % 3 ^ b by
        rw [show projMod3Pow (b + d) b (Nat.le_add_right b d) w.val = ((w.val.val : ℕ) : ZMod (3 ^ b)) by
          simpa [ZMod.natCast_zmod_val] using map_natCast (projMod3Pow (b + d) b (Nat.le_add_right b d)) w.val.val, ZMod.val_natCast]]
      intro h3; exact w.property (Nat.dvd_of_mod_eq_zero (by
        rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : b ≠ 0))]; exact Nat.dvd_iff_mod_eq_zero.mp h3))⟩,
    ((w.val.val / 3 ^ b : ℕ) : ZMod (3 ^ d)))
  left_inv p := by
    have hlt : p.1.val.val + p.2.val * 3 ^ b < 3 ^ (b + d) := by
      rw [pow_add]; have := ZMod.val_lt p.1.val; have := ZMod.val_lt p.2; nlinarith
    ext <;> dsimp
    · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (pow_pos (by decide) b),
        Nat.div_eq_of_lt (ZMod.val_lt p.1.val), zero_add, ZMod.natCast_zmod_val]
  right_inv w := by
    ext; dsimp
    have hmv : (projMod3Pow (b + d) b (Nat.le_add_right b d) w.val).val = w.val.val % 3 ^ b := by
      rw [show projMod3Pow (b + d) b (Nat.le_add_right b d) w.val = ((w.val.val : ℕ) : ZMod (3 ^ b)) by
        simpa [ZMod.natCast_zmod_val] using map_natCast (projMod3Pow (b + d) b (Nat.le_add_right b d)) w.val.val, ZMod.val_natCast]
    have hqv : ((w.val.val / 3 ^ b : ℕ) : ZMod (3 ^ d)).val = w.val.val / 3 ^ b := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact ZMod.val_lt w.val))]
    rw [hmv, hqv, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma sh_geomRealTupleExpect_single_le : ∀ (l : List ℕ) (P : List ℕ → Prop),
    (∀ a ∈ l, 1 ≤ a) → P l →
    (1 / 2 : ℝ) ^ l.sum ≤ geomRealTupleExpect l.length (fun l' => if P l' then (1 : ℝ) else 0)
  | [], P, _, hP => by simp [geomRealTupleExpect, hP]
  | a :: l', P, hpos, hP => by
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hsumm : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) *
        geomRealTupleExpect l'.length (fun xs => if P ((j + 1) :: xs) then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le
        (fun _ => mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num))
        (fun _ => mul_le_of_le_one_right (by positivity)
          (geomRealTupleExpect_le_const l'.length 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective Nat.succ_injective)
    have hih := sh_geomRealTupleExpect_single_le l' (fun xs => P ((a - 1 + 1) :: xs))
      (fun x hx => hpos x (by simp [hx])) (by rwa [Nat.sub_add_cancel ha1])
    simp only [List.length_cons, List.sum_cons, pow_add, geomRealTupleExpect, geomRealExpect]
    rw [show (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a - 1 + 1) by rw [Nat.sub_add_cancel ha1]]
    refine (mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_
    have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 1 * geomRealTupleExpect l'.length (fun l => if P ((k + 1) :: l) then (1 : ℝ) else 0)) =
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect l'.length (fun xs => if P ((k + 1) :: xs) then (1 : ℝ) else 0) :=
      tsum_congr fun k => by rw [← pow_add]
    rw [hts]; exact hsumm.le_tsum (a - 1) fun _ _ => mul_nonneg (by positivity)
      (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)

private lemma sh_exists_syracIterOffset_unit : ∀ (b : ℕ) (w : ZMod (3 ^ b)),
    (1 ≤ b → ¬ 3 ∣ w.val) →
    ∃ l : List ℕ, l.length = b ∧ (∀ a ∈ l, 1 ≤ a) ∧ syracIterOffset (halfMod3Pow b) l = w
  | 0, w, _ => ⟨[], rfl, by simp, (show (0 : ZMod 1) = w from Subsingleton.elim _ _)⟩
  | b + 1, w, hw => by
    have := neZero_three_pow (b + 1); have := neZero_three_pow b
    have hndvd : ¬ 3 ∣ w.val := hw (Nat.succ_pos b)
    have ⟨k, hk1, h3d, h9nd⟩ : ∃ k : ℕ, 1 ≤ k ∧ 3 ∣ (2 ^ k * w.val - 1) ∧ ¬ 9 ∣ (2 ^ k * w.val - 1) := by
      have hm : w.val % 9 = 1 ∨ w.val % 9 = 2 ∨ w.val % 9 = 4 ∨ w.val % 9 = 5 ∨ w.val % 9 = 7 ∨ w.val % 9 = 8 := by omega
      rcases hm with h | h | h | h | h | h <;> [exact ⟨2, by omega, by omega, by omega⟩; exact ⟨1, by omega, by omega, by omega⟩;
        exact ⟨2, by omega, by omega, by omega⟩; exact ⟨3, by omega, by omega, by omega⟩; exact ⟨4, by omega, by omega, by omega⟩; exact ⟨1, by omega, by omega, by omega⟩]
    set m : ℕ := (2 ^ k * w.val - 1) / 3
    have hpos_v : 1 ≤ 2 ^ k * w.val := Nat.mul_pos (pow_pos (by decide) k) (Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero 3))
    have h1_eq : 1 + 3 * m = 2 ^ k * w.val := by have := Nat.mul_div_cancel' h3d; omega
    have hm_ndvd : ¬ 3 ∣ m := fun h3 => h9nd (by have := Nat.mul_div_cancel' h3d; omega)
    set u : ZMod (3 ^ b) := (m : ZMod (3 ^ b))
    have hu_ndvd : 1 ≤ b → ¬ 3 ∣ u.val := fun hb h3 => hm_ndvd (Nat.dvd_of_mod_eq_zero (by
      have hvu : u.val = m % 3 ^ b := by dsimp [u]; exact ZMod.val_natCast (3 ^ b) m
      rw [← Nat.mod_mod_of_dvd m (dvd_pow_self 3 (by omega : b ≠ 0)), ← hvu]; exact Nat.dvd_iff_mod_eq_zero.mp h3))
    obtain ⟨l', hlen', hpos', hoff'⟩ := sh_exists_syracIterOffset_unit b u hu_ndvd
    refine ⟨k :: l', by simp [hlen'], fun a ha => by rcases List.mem_cons.mp ha with rfl | h <;> [exact hk1; exact hpos' a h], ?_⟩
    rw [syracIterOffset_cons]
    set diff : ZMod (3 ^ (b + 1)) := syracIterOffset (halfMod3Pow (b + 1)) l' - (m : ZMod (3 ^ (b + 1)))
    have hdvd_b : 3 ^ b ∣ diff.val := by
      have h0 : projMod3Pow (b + 1) b (Nat.le_succ b) diff = 0 := by
        dsimp [diff]; rw [map_sub, map_syracIterOffset, projMod3Pow_halfMod3Pow, hoff', map_natCast, sub_self]
      have h1 : (diff.val : ZMod (3 ^ b)) = 0 := by
        calc (diff.val : ZMod (3 ^ b)) = projMod3Pow (b + 1) b (Nat.le_succ b) (diff.val : ZMod (3 ^ (b + 1))) := (map_natCast _ _).symm
          _ = 0 := by rw [ZMod.natCast_zmod_val, h0]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have h3_eq : (3 : ZMod (3 ^ (b + 1))) * syracIterOffset (halfMod3Pow (b + 1)) l' = ((3 * m : ℕ) : ZMod (3 ^ (b + 1))) := by
      apply sub_eq_zero.mp
      rw [show (3 : ZMod (3 ^ (b + 1))) * syracIterOffset (halfMod3Pow (b + 1)) l' - ((3 * m : ℕ) : ZMod (3 ^ (b + 1))) =
        (3 : ZMod (3 ^ (b + 1))) * diff by dsimp [diff]; push_cast; ring, ← ZMod.natCast_zmod_val diff,
        show (3 : ZMod (3 ^ (b + 1))) * (diff.val : ZMod (3 ^ (b + 1))) = ((3 * diff.val : ℕ) : ZMod (3 ^ (b + 1))) by push_cast; ring]
      have hdvd' : 3 ^ (b + 1) ∣ 3 * diff.val := by
        rcases hdvd_b with ⟨t, ht⟩; refine ⟨t, ?_⟩
        calc 3 * diff.val = 3 * (3 ^ b * t) := by rw [ht]
          _ = (3 * 3 ^ b) * t := by ring
          _ = 3 ^ (b + 1) * t := by rw [← pow_succ' 3 b]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd'
    rw [h3_eq, show (1 : ZMod (3 ^ (b + 1))) + ((3 * m : ℕ) : ZMod (3 ^ (b + 1))) = ((1 + 3 * m : ℕ) : ZMod (3 ^ (b + 1))) by push_cast; ring,
      h1_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val, ← mul_assoc, ← mul_pow,
      mul_comm (halfMod3Pow (b + 1)) 2, two_mul_halfMod3Pow, one_pow, one_mul]

/-- Exact strict positivity of `p3Hb` on every unit residue `(ℤ / 3^b ℤ)ˣ`. -/
lemma p3_unit_Hb_pos {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b : ℕ) (hb : 1 ≤ b) (x : P3Unit b) :
    0 < (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) := by
  have hunit := isUnit_intCast_zmod_three_pow hc b
  have hndvd : ¬ 3 ∣ ((c : ZMod (3 ^ b))⁻¹ * x.val).val := fun h3 => by
    have hp1 : projMod3Pow b 1 hb ((c : ZMod (3 ^ b))⁻¹ * x.val) = 0 := by
      have hc1 : projMod3Pow b 1 hb ((c : ZMod (3 ^ b))⁻¹ * x.val) = ((((c : ZMod (3 ^ b))⁻¹ * x.val).val : ℕ) : ZMod (3 ^ 1)) := by
        calc _ = projMod3Pow b 1 hb ((((c : ZMod (3 ^ b))⁻¹ * x.val).val : ℕ) : ZMod (3 ^ b)) := by rw [ZMod.natCast_zmod_val]
          _ = _ := map_natCast _ _
      rw [hc1]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa using h3)
    rw [map_mul] at hp1
    have hc_u : IsUnit (projMod3Pow b 1 hb (c : ZMod (3 ^ b))⁻¹) :=
      ⟨⟨projMod3Pow b 1 hb (c : ZMod (3 ^ b))⁻¹, projMod3Pow b 1 hb (c : ZMod (3 ^ b)),
        by rw [← map_mul, ZMod.inv_mul_of_unit _ hunit, map_one],
        by rw [← map_mul, ZMod.mul_inv_of_unit _ hunit, map_one]⟩, rfl⟩
    have hx0 : projMod3Pow b 1 hb x.val = 0 := hc_u.mul_left_cancel (by rw [hp1, mul_zero])
    exact x.property (by
      have hcast : ((x.val.val : ℕ) : ZMod (3 ^ 1)) = 0 := by
        rw [← ZMod.natCast_zmod_val x.val] at hx0
        exact (map_natCast (projMod3Pow b 1 hb) x.val.val).symm.trans hx0
      simpa using (ZMod.natCast_eq_zero_iff x.val.val (3 ^ 1)).mp hcast)
  obtain ⟨l, hlen, hpos, hoff⟩ := sh_exists_syracIterOffset_unit b ((c : ZMod (3 ^ b))⁻¹ * x.val) (fun _ => hndvd)
  have hlow := sh_geomRealTupleExpect_single_le l (fun l' => syracIterOffset (halfMod3Pow b) l' = (c : ZMod (3 ^ b))⁻¹ * x.val) hpos hoff
  rw [hlen] at hlow
  have hcongr : geomRealTupleExpect b (fun l' => @ite ℝ (syracIterOffset (halfMod3Pow b) l' = (c : ZMod (3 ^ b))⁻¹ * x.val)
      (Classical.propDecidable _) 1 0) = syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) :=
    geomRealTupleExpect_congr_len b _ _ fun l' _ _ => by by_cases h : syracIterOffset (halfMod3Pow b) l' = (c : ZMod (3 ^ b))⁻¹ * x.val <;> simp [h]
  exact mul_pos (by exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide) b))
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ l.sum) (hlow.trans_eq hcongr))

lemma sh_holder_lq_interp {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {q L1 M2 : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q < 2) (hL1 : 0 ≤ L1) (hM2 : 0 < M2)
    (h1 : (∑ x : α, f x) / (Fintype.card α : ℝ) ≤ L1)
    (h2 : (∑ x : α, (f x) ^ 2) / (Fintype.card α : ℝ) ≤ M2 ^ 2) :
    ((∑ x : α, (f x) ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤ L1 ^ (1 - 2 * (q - 1) / q) * M2 ^ (2 * (q - 1) / q) := by
  by_cases hqe : q = 1
  · subst hqe; simpa using h1
  · by_cases hL0 : L1 = 0
    · have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
      have hf0 : ∀ x : α, f x = 0 := fun x => le_antisymm
        ((Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)).trans (by rw [hL0, div_le_iff₀ hk, zero_mul] at h1; exact h1)) (hf x)
      have h1mβ : 0 < 1 - 2 * (q - 1) / q := by rw [show 1 - 2 * (q - 1) / q = (2 - q) / q by field_simp [(by linarith : q ≠ 0)]; ring]; exact div_pos (by linarith) (by linarith)
      simp only [hf0, hL0, Real.zero_rpow (by linarith : q ≠ 0), Finset.sum_const_zero, zero_div,
        Real.zero_rpow (by positivity : (1 : ℝ) / q ≠ 0), Real.zero_rpow h1mβ.ne', zero_mul, le_refl]
    · have hinterp := finset_lp_holder_interp_l1_lp (Finset.univ : Finset α) Finset.univ_nonempty f
        (fun x _ => hf x) q 2 L1 M2 (lt_of_le_of_ne hq1 (Ne.symm hqe)) hq2 (lt_of_le_of_ne hL1 (Ne.symm hL0)) hM2
        (by simpa [div_eq_inv_mul] using h1) (by simpa [div_eq_inv_mul, Real.rpow_two] using h2)
      have hq_ne : q ≠ 0 := by linarith
      have hrhs : M2 ^ (2 * (q - 1) / (q * (2 - 1))) * L1 ^ ((2 - q) / (q * (2 - 1))) =
          L1 ^ (1 - 2 * (q - 1) / q) * M2 ^ (2 * (q - 1) / q) := by
        rw [mul_comm, show (2 - 1 : ℝ) = 1 by norm_num, mul_one,
          show (2 - q) / q = 1 - 2 * (q - 1) / q by field_simp [hq_ne]; ring]
      have hinterp' : ((∑ x : α, (f x) ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤
          M2 ^ (2 * (q - 1) / (q * (2 - 1))) * L1 ^ ((2 - q) / (q * (2 - 1))) := by
        simpa [Finset.card_univ, div_eq_inv_mul] using hinterp
      exact hinterp'.trans_eq hrhs

lemma sh_lpNorm_le_l2 {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {q M2 : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hM2 : 0 ≤ M2)
    (h2 : (∑ x : α, (f x) ^ 2) / (Fintype.card α : ℝ) ≤ M2 ^ 2) : lpNorm q f ≤ M2 := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hq_pos : 0 < q := by linarith
  have hj := (convexOn_rpow ((one_le_div hq_pos).mpr hq2.le)).map_sum_le
    (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := fun x => |f x| ^ q)
    (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg _) q))
  simp only [smul_eq_mul, inv_mul_eq_div] at hj
  have hr_eq : (∑ x : α, (|f x| ^ q) ^ (2 / q)) = ∑ x : α, (f x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two, sq_abs]
  have hj' : (lpMean q f) ^ (2 / q) ≤ (∑ x : α, (f x) ^ 2) / (Fintype.card α : ℝ) := by
    change ((∑ x : α, |f x| ^ q) / (Fintype.card α : ℝ)) ^ (2 / q) ≤ _
    simpa [← Finset.sum_div, hr_eq] using hj
  have hmean_le : lpMean q f ≤ M2 ^ q := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (lpMean_nonneg q f) _) (hj'.trans h2) (by positivity : (0 : ℝ) ≤ q / 2)
    rwa [← Real.rpow_mul (lpMean_nonneg q f), show (2 / q) * (q / 2) = 1 by field_simp [hq_pos.ne'], Real.rpow_one,
      ← Real.rpow_natCast M2 2, ← Real.rpow_mul hM2, show ((2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring] at h1
  exact (Real.rpow_le_rpow (lpMean_nonneg q f) hmean_le (by positivity)).trans_eq
    (by rw [← Real.rpow_mul hM2, mul_one_div_cancel hq_pos.ne', Real.rpow_one])

lemma sh_proj_inv_c {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) :
    projMod3Pow (b + d) b (Nat.le_add_right b d) (c : ZMod (3 ^ (b + d)))⁻¹ = (c : ZMod (3 ^ b))⁻¹ := by
  have hu := isUnit_intCast_zmod_three_pow hc (b + d); have hub := isUnit_intCast_zmod_three_pow hc b
  apply hub.mul_left_cancel
  rw [← map_intCast (projMod3Pow (b + d) b (Nat.le_add_right b d)) c, ← map_mul,
    ZMod.mul_inv_of_unit _ hu, map_one, map_intCast, ZMod.mul_inv_of_unit _ hub]

lemma sh_card_p3Unit_prod (b d : ℕ) (hb : 1 ≤ b) :
    (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) = (Nat.totient (3 ^ (b + d)) : ℝ) := by
  rw [Fintype.card_prod, card_p3Unit b hb, ZMod.card, Nat.cast_mul,
    totient_three_pow_eq_two_thirds b hb, totient_three_pow_eq_two_thirds (b + d) (by omega), pow_add]; push_cast; ring

lemma sh_asym_rpow_le {b p_deg A : ℕ} {β C_hi C_l2 : ℝ}
    (hb : 1 ≤ b) (hβ0 : 0 ≤ β) (hChi : 0 ≤ C_hi) (hCl2 : 0 ≤ C_l2)
    (hexp : (5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β) ≤ -(A : ℝ)) :
    C_hi ^ (1 - β) * C_l2 ^ β * ((b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) ≤
      ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * C_l2 ^ β) / ((b + 1 : ℕ) : ℝ) ^ A := by
  have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hb_half : ((b + 1 : ℕ) : ℝ) / 2 ≤ (b : ℝ) := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : b + 1 ≤ b * 2))
  have hle_b : (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) ≤ (2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb_half (by nlinarith)).trans_eq ?_
    rw [Real.div_rpow hb1_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(-(p_deg : ℝ) * (1 - β)) = (p_deg : ℝ) * (1 - β) by ring, mul_comm]
  have hcomb : ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β) ≤ 1 / ((b + 1 : ℕ) : ℝ) ^ A := by
    rw [← Real.rpow_add hb1_pos, one_div, ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) A, ← Real.rpow_neg hb1_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) (by linarith)
  calc _ ≤ C_hi ^ (1 - β) * C_l2 ^ β * (((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β))) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_b (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * C_l2 ^ β) * (((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) := by ring
    _ ≤ ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * C_l2 ^ β) * (1 / ((b + 1 : ℕ) : ℝ) ^ A) := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring

def shMulEquiv {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (k : ℕ) : ZMod (3 ^ k) ≃ ZMod (3 ^ k) where
  toFun w := (c : ZMod (3 ^ k))⁻¹ * w
  invFun w := (c : ZMod (3 ^ k)) * w
  left_inv w := by dsimp; rw [← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod_three_pow hc k), one_mul]
  right_inv w := by dsimp; rw [← mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_intCast_zmod_three_pow hc k), one_mul]

lemma sh_avg_over_units_eq (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    let R := ZMod (3 ^ (b + d))
    (∀ w : R, 3 ∣ w.val → p3PrefDensity c b d w = 0) ∧
    ((∑ w : R, ‖p3TwistedDensity c b d 0 w - (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : R)⁻¹ * w)) : ℂ)‖) /
      (Nat.totient (3 ^ (b + d)) : ℝ) = ∑ w : R, ‖highShellProj b d (p3TwistedDist 1 b d 0) w‖) := by
  intro R
  have hndvd_off : ∀ w : R, 3 ∣ w.val → ∀ l : List ℕ, l.length = b → syracIterOffset (halfMod3Pow (b + d)) l ≠ (c : R)⁻¹ * w := by
    intro w hw l hlen heq; have h1 := congrArg (projMod3Pow (b + d) 1 (by omega)) heq
    have hw0 : projMod3Pow (b + d) 1 (by omega) ((c : R)⁻¹ * w) = 0 := by
      rw [map_mul, show projMod3Pow (b + d) 1 (by omega) w = ((w.val : ℕ) : ZMod (3 ^ 1)) by
        simpa [ZMod.natCast_zmod_val] using map_natCast (projMod3Pow (b + d) 1 (by omega)) w.val,
        (ZMod.natCast_eq_zero_iff w.val (3 ^ 1)).mpr (by simpa using hw), mul_zero]
    rw [hw0] at h1
    cases l with
    | nil => simp at hlen; omega
    | cons a l' =>
      rw [syracIterOffset_cons, map_mul, map_pow, projMod3Pow_halfMod3Pow, map_add, map_one, map_mul, map_ofNat] at h1
      have h30 : (3 : ZMod (3 ^ 1)) = 0 := by decide
      have hh : halfMod3Pow 1 = 2 := by decide
      rw [h30, hh, zero_mul, add_zero, mul_one] at h1
      rcases ((ZMod.isUnit_iff_coprime 2 (3 ^ 1)).mpr (by decide)).pow a with ⟨u, hu⟩
      have h0 : (1 : ZMod (3 ^ 1)) = 0 := by
        calc (1 : ZMod (3 ^ 1)) = (u : ZMod (3 ^ 1)) * (u⁻¹ : (ZMod (3 ^ 1))ˣ) := (Units.mul_inv u).symm
          _ = (2 : ZMod (3 ^ 1)) ^ a * (u⁻¹ : (ZMod (3 ^ 1))ˣ) := by rw [hu]; rfl
          _ = 0 := by rw [h1, zero_mul]
      exact absurd h0 (by decide)
  refine ⟨fun w hw => by
      unfold p3PrefDensity p3PrefDist syracIterDist
      rw [geomRealTupleExpect_congr_len b _ (fun _ => 0) fun l hl _ => by rw [ite_eq_right_iff]; exact fun h => absurd h (hndvd_off w hw l hl),
        show (fun _ : List ℕ => (0 : ℝ)) = fun _ => 0 * 1 by funext _; ring, geomRealTupleExpect_mul_left, zero_mul, mul_zero], ?_⟩
  have hφ_rel : (Nat.totient (3 ^ (b + d)) : ℝ) = (3 : ℝ) ^ d * (Nat.totient (3 ^ b) : ℝ) := by
    rw [totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]; ring
  have hφ_pos : (0 : ℝ) < (Nat.totient (3 ^ (b + d)) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide) _)
  have hmarg : ∀ w : R, marginal3C (b + d) b (Nat.le_add_right b d) (p3TwistedDist 1 b d 0)
      (projMod3Pow (b + d) b (Nat.le_add_right b d) w) = (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) w) : ℂ) := fun w => by
    unfold marginal3C; simp_rw [p3TwistedDist_zero, p3PrefDist]
    have h1eq : ((1 : ℤ) : R)⁻¹ = 1 := by
      rw [Int.cast_one]; exact (isUnit_one (M := R)).mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ isUnit_one, mul_one])
    simp_rw [h1eq, one_mul]
    have hsum_c : (∑ x : R, if projMod3Pow (b + d) b (Nat.le_add_right b d) x = projMod3Pow (b + d) b (Nat.le_add_right b d) w then (syracIterDist b (b + d) x : ℂ) else 0) =
        ((marginal3 (b + d) b (Nat.le_add_right b d) (syracIterDist b (b + d)) (projMod3Pow (b + d) b (Nat.le_add_right b d) w) : ℝ) : ℂ) := by
      unfold marginal3; rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    exact hsum_c.trans (congrArg Complex.ofReal (marginal3_syracIterDist (Nat.le_add_right b d) _))
  have hreidx : ∑ w : R, ‖p3TwistedDensity c b d 0 w - (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : R)⁻¹ * w)) : ℂ)‖ =
      ∑ w : R, ‖p3TwistedDensity 1 b d 0 w - (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) w) : ℂ)‖ :=
    Fintype.sum_equiv (shMulEquiv hc (b + d)) _ _ fun _ => by unfold p3TwistedDensity p3TwistedDist; simp [shMulEquiv]
  rw [hreidx, div_eq_iff hφ_pos.ne', mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold p3TwistedDensity highShellProj; rw [hmarg w]
  have hcoef : (Nat.totient (3 ^ b) : ℂ) = (Nat.totient (3 ^ (b + d)) : ℂ) * (1 / (3 : ℂ) ^ d) := by
    have : (Nat.totient (3 ^ (b + d)) : ℂ) = (3 : ℂ) ^ d * (Nat.totient (3 ^ b) : ℂ) := by exact_mod_cast hφ_rel
    rw [this]; field_simp [pow_ne_zero d (by norm_num : (3 : ℂ) ≠ 0)]
  rw [hcoef, mul_assoc, ← mul_sub, norm_mul, Complex.norm_natCast]

lemma sh_unit_Hb_avg_eq_one {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b : ℕ) (hb : 1 ≤ b) :
    ∑ x : P3Unit b, (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) = (Fintype.card (P3Unit b) : ℝ) := by
  have := neZero_three_pow b; rw [card_p3Unit b hb, ← Finset.mul_sum]
  have hs0 : ∑ w : ZMod (3 ^ b), syracIterDist b b w = 1 := by
    unfold syracIterDist
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    exact (geomRealTupleExpect_congr_len b _ (fun _ => 1) fun l _ _ => by
      rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow b) l) (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]; simp).trans
      (geomRealTupleExpect_const_one b)
  have hs : ∑ w : ZMod (3 ^ b), syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w) = 1 :=
    (Fintype.sum_equiv (shMulEquiv hc b) _ (fun w => syracIterDist b b w) fun _ => rfl).trans hs0
  have h1 : ∑ x : P3Unit b, syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) = 1 := by
    rw [← hs]
    have hst : ∑ x : P3Unit b, syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) =
        ∑ w ∈ (Finset.univ : Finset (ZMod (3 ^ b))).filter (fun w => ¬ 3 ∣ w.val), syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w) :=
      Finset.sum_bij (fun (x : P3Unit b) _ => x.val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    refine hst.trans (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_)
    have hz := (sh_avg_over_units_eq c hc b 0 hb).1 w (by simpa using hw); unfold p3PrefDensity p3PrefDist at hz
    simpa using (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) b)).ne')
  rw [h1, mul_one]

lemma sh_pref_sum_eq {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) (x : P3Unit b) :
    ∑ c' : ZMod (3 ^ d), p3PrefDist c b d (p3UnitLiftEquiv b d hb (x, c')).val = syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val) := by
  have := neZero_three_pow (b + d); have := neZero_three_pow b
  rw [← marginal3_syracIterDist (m := b) (k₁ := b) (k₂ := b + d) (Nat.le_add_right b d) ((c : ZMod (3 ^ b))⁻¹ * x.val)]
  unfold marginal3 p3PrefDist; have hub := isUnit_intCast_zmod_three_pow hc b
  have hbij : ∑ c' : ZMod (3 ^ d), syracIterDist b (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb (x, c')).val) =
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ (b + d)) => projMod3Pow (b + d) b (Nat.le_add_right b d) w = x.val),
        syracIterDist b (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w) :=
    Finset.sum_bij (fun c' _ => (p3UnitLiftEquiv b d hb (x, c')).val)
      (fun c' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv (x, c'))⟩)
      (fun _ _ _ _ heq => congrArg Prod.snd ((p3UnitLiftEquiv b d hb).injective (Subtype.ext heq)))
      (fun w hw => by
        have hpx : projMod3Pow (b + d) b (Nat.le_add_right b d) w = x.val := (Finset.mem_filter.mp hw).2
        have hnd : ¬ 3 ∣ w.val := fun h3 => x.property (by
          have h1 : projMod3Pow (b + d) b (Nat.le_add_right b d) w = ((w.val : ℕ) : ZMod (3 ^ b)) := by
            simpa [ZMod.natCast_zmod_val] using map_natCast (projMod3Pow (b + d) b (Nat.le_add_right b d)) w.val
          rw [← hpx, h1, ZMod.val_natCast]
          exact Nat.dvd_of_mod_eq_zero (by
            rw [Nat.mod_mod_of_dvd w.val (dvd_pow_self 3 (by omega : b ≠ 0)), Nat.mod_eq_zero_of_dvd h3]))
        refine ⟨((p3UnitLiftEquiv b d hb).symm ⟨w, hnd⟩).2, Finset.mem_univ _, ?_⟩
        have hpair : (x, ((p3UnitLiftEquiv b d hb).symm ⟨w, hnd⟩).2) = (p3UnitLiftEquiv b d hb).symm ⟨w, hnd⟩ :=
          Prod.ext (Subtype.ext hpx.symm) rfl
        rw [hpair]; exact congrArg Subtype.val ((p3UnitLiftEquiv b d hb).apply_symm_apply ⟨w, hnd⟩))
      (fun _ _ => rfl)
  rw [hbij, Finset.sum_filter]
  refine Fintype.sum_equiv (shMulEquiv hc (b + d)) _ _ fun w => by
    dsimp [shMulEquiv]; congr 1; apply propext; rw [map_mul, sh_proj_inv_c hc b d]
    exact ⟨fun h => by rw [h], fun h => by
      have h1 := congrArg ((c : ZMod (3 ^ b)) * ·) h
      rwa [← mul_assoc, ZMod.mul_inv_of_unit _ hub, one_mul, ← mul_assoc, ZMod.mul_inv_of_unit _ hub, one_mul] at h1⟩

end

end CollatzAnalytic.KrasikovT0PrefixFlatteningShifted

/- APAF Bioinformatics | KrasikovT0PrefixFlatteningShifted.lean | Approved | 2026-12-28 -/
