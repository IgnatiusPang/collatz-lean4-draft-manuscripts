/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RunTranspositionEffectiveFiniteness
import CollatzAnalytic.SubshiftFreeSubwordVise

/-!
# Localised Christoffel Defect Foundations (`LocalizedDefectFoundations`)

Foundational definitions, `2`-adic fixed-weight `wordC` injectivity, non-coprime cyclotomic
quotient elimination, and universal non-vanishing of `localizedDefectY` / `localizedDefectYTilde2`
supporting `CollatzAnalytic.LocalizedChristoffelDefectFiniteness`.
-/

namespace CollatzAnalytic.LocalizedChristoffelDefectFiniteness

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness
open CollatzAnalytic.SubshiftFreeSubwordVise

/-! ## 1. Fixed-Weight `wordC` Injectivity & `3^W` Window Bound -/

/-- Reduced `{2, 3}`-unit integer governing an arbitrary weight-preserving window-`W` defect
with local numerator difference `Δ = wordC W w - wordC W wc` (`b = onesTotal W wc`). -/
def localizedDefectY (A S c r A_r jStar b : ℕ) (Δ : ℤ) : ℤ :=
  (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
    ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * Δ

/-- Dual `2`-adic stripped companion `(localizedDefectY - Δ * (2^S - 3^A)) / 2 ^ min s_j* (S - r)`. -/
def localizedDefectYTilde2 (A S c r A_r jStar b : ℕ) (Δ : ℤ) : ℤ :=
  let m2 := min (mechPos A S c jStar) (S - r)
  (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
    ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) * Δ

private lemma locDefectFound_ones_and_wordC_one (u : ℕ → Bool) :
    onesTotal 1 u = (if u 0 then 1 else 0) ∧ wordC 1 u = (if u 0 then 1 else 0) := by
  rw [show (1 : ℕ) = 0 + 1 by decide, onesTotal_succ, wordC_succ]
  simp [onesTotal, wordC]

private lemma locDefectFound_wordC_lt_three_pow (W : ℕ) (u : ℕ → Bool) :
    wordC W u < 3 ^ W := by
  have h1 := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow' W u
  have hb : onesTotal W u ≤ W :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range W)
  have hprod : 2 ^ (W - onesTotal W u) * 3 ^ onesTotal W u ≤ 3 ^ W := by
    calc 2 ^ (W - onesTotal W u) * 3 ^ onesTotal W u
        ≤ 3 ^ (W - onesTotal W u) * 3 ^ onesTotal W u :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ W := by rw [← pow_add, Nat.sub_add_cancel hb]
  have h2W : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
  omega

/-- **Principal Declaration 1 (`fixed_weight_wordC_injective_and_window_bound`):**
1. Any two words `u, v : ℕ → Bool` on `[0, W)` with equal weight `onesTotal W u = onesTotal W v`
   and equal numerator `wordC W u = wordC W v` agree at every index `k < W`.
2. Consequently, if `onesTotal W u = onesTotal W v` and `∃ k < W, u k ≠ v k`, then
   `0 < |(wordC W u : ℤ) - (wordC W v : ℤ)| < (3 : ℤ) ^ W`. -/
theorem fixed_weight_wordC_injective_and_window_bound :
    (∀ (W : ℕ) (u v : ℕ → Bool),
      onesTotal W u = onesTotal W v → wordC W u = wordC W v → ∀ k < W, u k = v k) ∧
    (∀ (W : ℕ) (u v : ℕ → Bool),
      onesTotal W u = onesTotal W v → (∃ k < W, u k ≠ v k) →
      (wordC W u : ℤ) - (wordC W v : ℤ) ≠ 0 ∧
        |(wordC W u : ℤ) - (wordC W v : ℤ)| < (3 : ℤ) ^ W) := by
  have hinj : ∀ (W : ℕ) (u v : ℕ → Bool),
      onesTotal W u = onesTotal W v → wordC W u = wordC W v → ∀ k < W, u k = v k := by
    intro W
    induction W with
    | zero => intro _ _ _ _ k hk; omega
    | succ t ih =>
      intro u v hones hwc
      have h1t : 1 + t = t + 1 := Nat.add_comm 1 t
      have ho_u := onesTotal_append 1 t u
      have ho_v := onesTotal_append 1 t v
      have hc_u := wordC_append 1 t u
      have hc_v := wordC_append 1 t v
      rw [h1t, (locDefectFound_ones_and_wordC_one u).1] at ho_u
      rw [h1t, (locDefectFound_ones_and_wordC_one v).1] at ho_v
      rw [h1t, (locDefectFound_ones_and_wordC_one u).2, pow_one] at hc_u
      rw [h1t, (locDefectFound_ones_and_wordC_one v).2, pow_one] at hc_v
      have h3odd_u : 3 ^ onesTotal t (fun k => u (k + 1)) % 2 = 1 := by simp [Nat.pow_mod]
      have h3odd_v : 3 ^ onesTotal t (fun k => v (k + 1)) % 2 = 1 := by simp [Nat.pow_mod]
      have hu0_eq : u 0 = v 0 := by
        have hmod : wordC (t + 1) u % 2 = wordC (t + 1) v % 2 := congrArg (· % 2) hwc
        rw [hc_u, hc_v] at hmod
        cases hu0 : u 0 <;> cases hv0 : v 0
        · rfl
        · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one] at hmod; omega
        · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one] at hmod; omega
        · rfl
      have hones_tail : onesTotal t (fun k => u (k + 1)) = onesTotal t (fun k => v (k + 1)) := by
        rw [ho_u, ho_v, hu0_eq] at hones; omega
      have hwc_tail : wordC t (fun k => u (k + 1)) = wordC t (fun k => v (k + 1)) := by
        rw [hc_u, hc_v, hu0_eq, hones_tail] at hwc; omega
      intro k hk
      cases k with
      | zero => exact hu0_eq
      | succ j => exact ih (fun i => u (i + 1)) (fun i => v (i + 1)) hones_tail hwc_tail j (by omega)
  refine ⟨hinj, fun W u v hones ⟨k, hk, hne⟩ => ?_⟩
  have hwc_ne : wordC W u ≠ wordC W v := fun heq => hne (hinj W u v hones heq k hk)
  have hu_lt : (wordC W u : ℤ) < (3 : ℤ) ^ W := by exact_mod_cast locDefectFound_wordC_lt_three_pow W u
  have hv_lt : (wordC W v : ℤ) < (3 : ℤ) ^ W := by exact_mod_cast locDefectFound_wordC_lt_three_pow W v
  have hu_nn : (0 : ℤ) ≤ (wordC W u : ℤ) := Nat.cast_nonneg _
  have hv_nn : (0 : ℤ) ≤ (wordC W v : ℤ) := Nat.cast_nonneg _
  refine ⟨by omega, ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-! ## 2. Non-Coprime Cyclotomic Quotient Elimination (`gcd(A, S) ≥ 2`) -/

private def locDefectFoundCyclotomicQ (g A₁ S₁ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range g, 3 ^ ((g - 1 - j) * A₁) * 2 ^ (j * S₁)

private lemma locDefectFound_cyclotomicQ_succ (n A₁ S₁ : ℕ) (_hn : 1 ≤ n) :
    locDefectFoundCyclotomicQ (n + 1) A₁ S₁ = 3 ^ A₁ * locDefectFoundCyclotomicQ n A₁ S₁ + 2 ^ (n * S₁) := by
  unfold locDefectFoundCyclotomicQ
  rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, zero_mul, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt_j : j < n := Finset.mem_range.mp hj
  rw [← mul_assoc, ← pow_add]; congr 2
  have hsub : n - j = (n - 1 - j) + 1 := by omega
  rw [show n + 1 - 1 - j = n - j by omega, hsub, add_mul, one_mul, add_comm]

private lemma locDefectFound_cyclotomic_props (g A₁ S₁ : ℕ) (hg : 2 ≤ g) (hA₁ : 1 ≤ A₁)
    (hlt1 : 3 ^ A₁ < 2 ^ S₁) (wc : ℕ → Bool)
    (hwc_per : ∀ k, wc (k + S₁) = wc k) (hones1 : onesTotal S₁ wc = A₁) :
    (2 ^ S₁ - 3 ^ A₁) * locDefectFoundCyclotomicQ g A₁ S₁ = 2 ^ (g * S₁) - 3 ^ (g * A₁) ∧
      onesTotal (g * S₁) wc = g * A₁ ∧
      wordC (g * S₁) wc = wordC S₁ wc * locDefectFoundCyclotomicQ g A₁ S₁ ∧
      Nat.Coprime (locDefectFoundCyclotomicQ g A₁ S₁) 3 ∧
      2 ^ ((g - 1) * S₁) ≤ locDefectFoundCyclotomicQ g A₁ S₁ := by
  have hshift_all : ∀ d k, wc (k + d * S₁) = wc k := fun d => by
    induction d with
    | zero => intro k; simp
    | succ d ihd => intro k; rw [Nat.succ_mul, ← Nat.add_assoc, hwc_per, ihd]
  have hgen : ∀ m : ℕ, 1 ≤ m →
      (2 ^ S₁ - 3 ^ A₁) * locDefectFoundCyclotomicQ m A₁ S₁ = 2 ^ (m * S₁) - 3 ^ (m * A₁) ∧
      onesTotal (m * S₁) wc = m * A₁ ∧
      wordC (m * S₁) wc = wordC S₁ wc * locDefectFoundCyclotomicQ m A₁ S₁ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => unfold locDefectFoundCyclotomicQ; simp [hones1]
    | succ n hn ih =>
      obtain ⟨hQ_n, ho_n, hc_n⟩ := ih
      have ho_step : onesTotal ((n + 1) * S₁) wc = (n + 1) * A₁ := by
        rw [Nat.succ_mul, onesTotal_append (n * S₁) S₁ wc, ho_n,
          onesTotal_congr (fun k _ => hshift_all n k), hones1]; ring
      have hQ_rec := locDefectFound_cyclotomicQ_succ n A₁ S₁ hn
      have hc_step : wordC ((n + 1) * S₁) wc = wordC S₁ wc * locDefectFoundCyclotomicQ (n + 1) A₁ S₁ := by
        rw [Nat.succ_mul, wordC_append (n * S₁) S₁ wc,
          onesTotal_congr (fun k _ => hshift_all n k), hones1,
          wordC_congr (fun k _ => hshift_all n k), hc_n, hQ_rec]; ring
      have hlt_n : 3 ^ (n * A₁) < 2 ^ (n * S₁) := by
        rw [mul_comm n A₁, mul_comm n S₁, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left hlt1 (by omega)
      have hlt_n1 : 3 ^ ((n + 1) * A₁) < 2 ^ ((n + 1) * S₁) := by
        rw [mul_comm (n + 1) A₁, mul_comm (n + 1) S₁, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left hlt1 (by omega)
      have hQ_step : (2 ^ S₁ - 3 ^ A₁) * locDefectFoundCyclotomicQ (n + 1) A₁ S₁ =
          2 ^ ((n + 1) * S₁) - 3 ^ ((n + 1) * A₁) := by
        have hZ : ((2 ^ S₁ - 3 ^ A₁ : ℕ) : ℤ) * (locDefectFoundCyclotomicQ (n + 1) A₁ S₁ : ℤ) =
            ((2 ^ ((n + 1) * S₁) - 3 ^ ((n + 1) * A₁) : ℕ) : ℤ) := by
          have hQnZ : ((2 ^ S₁ - 3 ^ A₁ : ℕ) : ℤ) * (locDefectFoundCyclotomicQ n A₁ S₁ : ℤ) =
              ((2 ^ (n * S₁) - 3 ^ (n * A₁) : ℕ) : ℤ) := by exact_mod_cast hQ_n
          rw [hQ_rec]; push_cast [hlt1.le, hlt_n.le, hlt_n1.le] at hQnZ ⊢
          have hp2 : (2 : ℤ) ^ ((n + 1) * S₁) = (2 : ℤ) ^ (n * S₁) * (2 : ℤ) ^ S₁ := by
            rw [← pow_add, Nat.succ_mul]
          have hp3 : (3 : ℤ) ^ ((n + 1) * A₁) = (3 : ℤ) ^ (n * A₁) * (3 : ℤ) ^ A₁ := by
            rw [← pow_add, Nat.succ_mul]
          calc ((2 : ℤ) ^ S₁ - (3 : ℤ) ^ A₁) * ((3 : ℤ) ^ A₁ * (locDefectFoundCyclotomicQ n A₁ S₁ : ℤ) + (2 : ℤ) ^ (n * S₁))
              = (3 : ℤ) ^ A₁ * (((2 : ℤ) ^ S₁ - (3 : ℤ) ^ A₁) * (locDefectFoundCyclotomicQ n A₁ S₁ : ℤ)) +
                  ((2 : ℤ) ^ S₁ - (3 : ℤ) ^ A₁) * (2 : ℤ) ^ (n * S₁) := by ring
            _ = (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (n * S₁) - (3 : ℤ) ^ (n * A₁)) +
                  ((2 : ℤ) ^ S₁ - (3 : ℤ) ^ A₁) * (2 : ℤ) ^ (n * S₁) := by rw [hQnZ]
            _ = (2 : ℤ) ^ ((n + 1) * S₁) - (3 : ℤ) ^ ((n + 1) * A₁) := by rw [hp2, hp3]; ring
        exact_mod_cast hZ
      exact ⟨hQ_step, ho_step, hc_step⟩
  obtain ⟨hQ, ho, hc⟩ := hgen g (by omega)
  have hQ_rec_g : locDefectFoundCyclotomicQ g A₁ S₁ =
      3 ^ A₁ * locDefectFoundCyclotomicQ (g - 1) A₁ S₁ + 2 ^ ((g - 1) * S₁) := by
    conv_lhs => rw [show g = (g - 1) + 1 by omega]
    exact locDefectFound_cyclotomicQ_succ (g - 1) A₁ S₁ (by omega)
  have hcop3 : Nat.Coprime (locDefectFoundCyclotomicQ g A₁ S₁) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3Q; rw [hQ_rec_g] at h3Q
    have h3_lhs : 3 ∣ 3 ^ A₁ * locDefectFoundCyclotomicQ (g - 1) A₁ S₁ :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three ((Nat.dvd_add_right h3_lhs).mp h3Q)) (by decide)
  exact ⟨hQ, ho, hc, hcop3, by rw [hQ_rec_g]; omega⟩

/-- **Principal Declaration 2 (`noncoprime_localized_christoffel_defect_exclusion`):**
For any non-primitive `(A, S)` (`g = gcd(A, S) ≥ 2`, `S₁ = S / g`, `A₁ = A / g`, `1 ≤ A < S`,
`3^A < 2^S`) and `S₁`-periodic word `wc` (`onesTotal S₁ wc = A₁`), no word `w` agreeing with `wc`
on `[W, S)` with `onesTotal W w = onesTotal W wc`, `∃ k < W, w k ≠ wc k`, and `4 * W ≤ S` can
satisfy `(2^S - 3^A) ∣ wordC S w`. -/
theorem noncoprime_localized_christoffel_defect_exclusion (A S W : ℕ)
    (hA : 1 ≤ A) (_hAS : A < S) (hg : 2 ≤ Nat.gcd A S) (hlt : 3 ^ A < 2 ^ S)
    (h4W : 4 * W ≤ S) (w wc : ℕ → Bool)
    (hwc_per : ∀ k, wc (k + S / Nat.gcd A S) = wc k)
    (hones1 : onesTotal (S / Nat.gcd A S) wc = A / Nat.gcd A S)
    (htail : ∀ k < S - W, w (k + W) = wc (k + W))
    (honesW : onesTotal W w = onesTotal W wc)
    (hneW : ∃ k < W, w k ≠ wc k) :
    ¬ ((2 ^ S - 3 ^ A) ∣ wordC S w) := by
  intro hdvd
  set g := Nat.gcd A S
  set S₁ := S / g
  set A₁ := A / g
  have hgS : g * S₁ = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right A S)
  have hgA : g * A₁ = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A S)
  have hA₁_pos : 1 ≤ A₁ := Nat.div_pos (Nat.gcd_le_left S hA) (by omega)
  have hlt1 : 3 ^ A₁ < 2 ^ S₁ := by
    by_contra hge
    have hpow := Nat.pow_le_pow_left (Nat.not_lt.mp hge) g
    rw [← pow_mul, ← pow_mul, mul_comm A₁ g, mul_comm S₁ g, hgA, hgS] at hpow; omega
  obtain ⟨hQ_mul, hones_wc, hwc_prod, hcop3, hQ_lb⟩ :=
    locDefectFound_cyclotomic_props g A₁ S₁ hg hA₁_pos hlt1 wc hwc_per hones1
  rw [hgS, hgA] at hQ_mul hones_wc; rw [hgS] at hwc_prod
  have hsplit : W + (S - W) = S := Nat.add_sub_cancel' (by omega)
  have ho_tail_wc := onesTotal_append W (S - W) wc
  rw [hsplit, hones_wc] at ho_tail_wc
  have htail_cnt : onesTotal (S - W) (fun k => wc (k + W)) = A - onesTotal W wc := by omega
  have hc_w := wordC_append W (S - W) w
  have hc_wc := wordC_append W (S - W) wc
  rw [hsplit, onesTotal_congr htail, htail_cnt, wordC_congr htail] at hc_w
  rw [hsplit, htail_cnt] at hc_wc
  have hdiffZ : (wordC S w : ℤ) - (wordC S wc : ℤ) =
      (3 : ℤ) ^ (A - onesTotal W wc) * ((wordC W w : ℤ) - (wordC W wc : ℤ)) := by
    have h1 : (wordC S w : ℤ) = (3 : ℤ) ^ (A - onesTotal W wc) * (wordC W w : ℤ) +
        (2 : ℤ) ^ W * (wordC (S - W) (fun k => wc (k + W)) : ℤ) := by exact_mod_cast hc_w
    have h2 : (wordC S wc : ℤ) = (3 : ℤ) ^ (A - onesTotal W wc) * (wordC W wc : ℤ) +
        (2 : ℤ) ^ W * (wordC (S - W) (fun k => wc (k + W)) : ℤ) := by exact_mod_cast hc_wc
    linarith
  set Q := locDefectFoundCyclotomicQ g A₁ S₁
  have hQ_dvd_w : Q ∣ wordC S w := dvd_trans ⟨2 ^ S₁ - 3 ^ A₁, by rw [mul_comm, hQ_mul]⟩ hdvd
  have hQ_dvd_wc : Q ∣ wordC S wc := ⟨wordC S₁ wc, by rw [hwc_prod, mul_comm]⟩
  have hQ_dvd_diff : (Q : ℤ) ∣ (3 : ℤ) ^ (A - onesTotal W wc) * ((wordC W w : ℤ) - (wordC W wc : ℤ)) := by
    rw [← hdiffZ]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hQ_dvd_w) (Int.natCast_dvd_natCast.mpr hQ_dvd_wc)
  have hQ_dvd_del : (Q : ℤ) ∣ ((wordC W w : ℤ) - (wordC W wc : ℤ)) :=
    ((hcop3.pow_right (A - onesTotal W wc)).isCoprime).dvd_of_dvd_mul_left hQ_dvd_diff
  obtain ⟨hdel_ne, hdel_lt3⟩ := (fixed_weight_wordC_injective_and_window_bound).2 W w wc honesW hneW
  have hQ_le_abs : (Q : ℤ) ≤ |(wordC W w : ℤ) - (wordC W wc : ℤ)| := Int.le_abs_of_dvd hdel_ne hQ_dvd_del
  have h3W_lt_4W : (3 : ℤ) ^ W ≤ (2 : ℤ) ^ (2 * W) := by
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 3 ≤ 4) W).trans_eq
      (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul])
  have h2W_le_exp : 2 * W ≤ (g - 1) * S₁ := by
    have : g ≤ 2 * (g - 1) := by omega
    have h2g : g * S₁ ≤ 2 * ((g - 1) * S₁) := by nlinarith
    omega
  have hpow_le_Q : (2 : ℤ) ^ (2 * W) ≤ (Q : ℤ) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) h2W_le_exp) hQ_lb
  linarith

/-! ## 3. Universal Non-Vanishing of `localizedDefectY` and `localizedDefectYTilde2` -/

lemma localizedDefect_ytilde2_eq (A S c r A_r jStar b : ℕ) (_hr : r ≤ S) (Δ : ℤ) :
    let m2 := min (mechPos A S c jStar) (S - r)
    localizedDefectY A S c r A_r jStar b Δ - Δ * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (2 : ℤ) ^ m2 * localizedDefectYTilde2 A S c r A_r jStar b Δ := by
  intro m2
  have hm2_sj : m2 ≤ mechPos A S c jStar := min_le_left _ _
  have hm2_Sr : m2 ≤ S - r := min_le_right _ _
  have hm2_S : m2 ≤ S := le_trans hm2_Sr (Nat.sub_le S r)
  have h1 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2) = (2 : ℤ) ^ mechPos A S c jStar := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_sj]
  have h2 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) = (2 : ℤ) ^ (S - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_Sr]
  have h3 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_S]
  dsimp only [localizedDefectY, localizedDefectYTilde2]
  calc (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
        ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * Δ - Δ * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)
      = (3 : ℤ) ^ (A + b - 1 - jStar) * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2)) +
          ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r -
            (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) * Δ := by rw [h1, h2, h3]; ring
    _ = (2 : ℤ) ^ m2 * ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
          ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) * Δ) := by ring

private lemma locDefectFound_cat_not_dvd_smooth {p q e3 e2 : ℕ} (hp4 : 4 ≤ p) (hq1 : 1 ≤ q)
    (hdvd : ((2 : ℤ) ^ p - (3 : ℤ) ^ q) ∣ (3 : ℤ) ^ e3 * (2 : ℤ) ^ e2) : False := by
  set cat : ℤ := (2 : ℤ) ^ p - (3 : ℤ) ^ q
  have hnot2 : ¬ (2 ∣ cat.natAbs) := fun h2n => by
    have h2Z : (2 : ℤ) ∣ cat := Int.natCast_dvd.mpr h2n
    have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ p := dvd_pow_self 2 (by omega)
    have h2_3q : (2 : ℤ) ∣ (3 : ℤ) ^ q := by
      rcases h2Z with ⟨k1, hk1⟩; rcases h2p with ⟨k2, hk2⟩; exact ⟨k2 - k1, by dsimp [cat] at hk1; linarith⟩
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
      (Nat.Coprime.pow_right q (by decide : Nat.Coprime 2 3)) (Int.natCast_dvd_natCast.mp h2_3q)
  have hnot3 : ¬ (3 ∣ cat.natAbs) := fun h3n => by
    have h3Z : (3 : ℤ) ∣ cat := Int.natCast_dvd.mpr h3n
    have h3q : (3 : ℤ) ∣ (3 : ℤ) ^ q := dvd_pow_self 3 (by omega)
    have h3_2p : (3 : ℤ) ∣ (2 : ℤ) ^ p := by
      rcases h3Z with ⟨k1, hk1⟩; rcases h3q with ⟨k2, hk2⟩; exact ⟨k1 + k2, by dsimp [cat] at hk1; linarith⟩
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
      (Nat.Coprime.pow_right p (by decide : Nat.Coprime 3 2)) (Int.natCast_dvd_natCast.mp h3_2p)
  have hcop : Nat.Coprime cat.natAbs (3 ^ e3 * 2 ^ e2) :=
    (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3).symm.pow_right e3).mul_right
      (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr hnot2).symm.pow_right e2)
  have hdvd_nat : cat.natAbs ∣ 3 ^ e3 * 2 ^ e2 := by
    have h : cat.natAbs ∣ ((3 : ℤ) ^ e3 * (2 : ℤ) ^ e2).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hrhs : ((3 : ℤ) ^ e3 * (2 : ℤ) ^ e2).natAbs = 3 ^ e3 * 2 ^ e2 := by
      rw [show (3 : ℤ) ^ e3 * (2 : ℤ) ^ e2 = ((3 ^ e3 * 2 ^ e2 : ℕ) : ℤ) by push_cast; rfl,
        Int.natAbs_natCast]
    rwa [hrhs] at h
  have heq1 : cat.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd_nat))
  have hnot := abs_pow2_sub_pow3_ne_one_of_four_le p q hp4
  rcases Int.natAbs_eq_iff.mp heq1 with h | h
  · exact hnot.1 (by simpa [cat] using h)
  · exact hnot.2 (by simpa [cat] using h)

lemma localizedDefect_Y_and_YTilde2_ne_zero (A S c r A_r jStar b : ℕ) (Δ : ℤ)
    (hA : 2 ≤ A) (_hS_le_2A : S ≤ 2 * A) (hSAr : S * A_r = r * A + 1)
    (hr4 : 4 ≤ r) (hSr4 : 4 ≤ S - r) :
    localizedDefectY A S c r A_r jStar b Δ ≠ 0 ∧
      localizedDefectYTilde2 A S c r A_r jStar b Δ ≠ 0 := by
  have hAr_pos : 1 ≤ A_r := Nat.pos_of_mul_pos_left (by omega : 0 < S * A_r)
  have hA_sub_pos : 1 ≤ A - A_r := by
    have hSrA : 4 * A ≤ (S - r) * A := Nat.mul_le_mul_right A hSr4
    have hsub : (S - r) * A = S * A - r * A := Nat.sub_mul S r A
    have hlt_Ar : A_r < A := by
      by_contra hge
      have : S * A ≤ S * A_r := Nat.mul_le_mul_left S (Nat.not_lt.mp hge); omega
    omega
  constructor
  · intro hz; dsimp only [localizedDefectY] at hz
    have h3A_eq : (3 : ℤ) ^ A = (3 : ℤ) ^ A_r * (3 : ℤ) ^ (A - A_r) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : A_r ≤ A)]
    have hfac : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar =
        ((2 : ℤ) ^ (S - r) - (3 : ℤ) ^ (A - A_r)) * (-(3 : ℤ) ^ A_r * Δ) := by
      calc (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar
          = -(((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * Δ) := eq_neg_of_add_eq_zero_left hz
        _ = ((2 : ℤ) ^ (S - r) - (3 : ℤ) ^ (A - A_r)) * (-(3 : ℤ) ^ A_r * Δ) := by rw [h3A_eq]; ring
    exact locDefectFound_cat_not_dvd_smooth hSr4 hA_sub_pos ⟨-(3 : ℤ) ^ A_r * Δ, hfac⟩
  · intro hz
    have hr_le : r ≤ S := by omega
    have heq := localizedDefect_ytilde2_eq A S c r A_r jStar b hr_le Δ
    dsimp only at heq; rw [hz, mul_zero] at heq
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le]
    have hfac : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar =
        ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r) * ((2 : ℤ) ^ (S - r) * Δ) := by
      have h0 : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
          ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ S) * Δ = 0 := by
        dsimp only [localizedDefectY] at heq; linarith
      calc (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar
          = -(((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ S) * Δ) := eq_neg_of_add_eq_zero_left h0
        _ = ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r) * ((2 : ℤ) ^ (S - r) * Δ) := by rw [h2S]; ring
    exact locDefectFound_cat_not_dvd_smooth hr4 hAr_pos ⟨(2 : ℤ) ^ (S - r) * Δ, hfac⟩

end CollatzAnalytic.LocalizedChristoffelDefectFiniteness

/- APAF Bioinformatics | LocalizedDefectFoundations.lean | Approved | 2026-12-07 -/
