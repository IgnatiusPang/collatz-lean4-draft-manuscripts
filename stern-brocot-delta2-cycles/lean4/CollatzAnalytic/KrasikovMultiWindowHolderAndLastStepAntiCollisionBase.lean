/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
import Mathlib.Tactic

/-!
# Multi-Window Hölder & Last-Step Anti-Collision Foundations (`SB #716` Base)

Unconditional, non-closing Side-A foundations for Wave 6 (`collatz_conjecture_closed = false`;
pure `Finset`/`Real`/`Complex`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689` hub
imports, zero private helper clones):

1. **Universal decrement anti-collision inequalities** (`decrement_mult_p_sum_le`,
   `decrement_mult_p_sum_lt`, `decrement_mult_p_sum_le_total`, `decrement_shell_e_nonpos`,
   `decrement_shell_e_neg`, `decrement_pow_d_sum_le`, `decrement_pow_d_sum_lt`) for every
   `p ≥ 2` and antitone non-negative `g : ℕ → ℝ`.
2. **Windowed geometric lag autocorrelation antitonicity** (`windowedGeomLag`,
   `windowedGeomLag_nonneg`, `windowedGeomLag_antitone`, `windowedGeomLag_strict_first`,
   `windowedGeomLag_eq_pair_sum`).
3. **Exact closed-form geometric negative shell & total ratios** (`geom_pow_ratio_lt`,
   `exactLcpLastStepShellRatio`, `exactLcpLastStepTotalRatio`, strict negativity for all
   `p ≥ 2, e ≥ 1, d ≥ 1, 0 < x < 1`, exact rational checks `-2/7` at `p3_a1`, `-6/91` at
   `p3_a2`, and `-466/13981` at `p5_a1`, plus the `SB #677` positive contrast
   `sb677LcpLastStepRatio`).
4. **General odd non-Wieferich prime LTE valuation law** (`odd_prime_nonwieferich_lte`) with
   unconditional instantiations `three_pow_dvd_four_pow_sub_one_iff` (`p = 3, a = 4`) and
   `five_pow_dvd_sixteen_pow_sub_one_iff` (`p = 5, a = 16`).
-/

namespace CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase

open scoped BigOperators Classical

/-! ## 1. Universal Decrement Anti-Collision Inequalities -/

/-- Exact partition identity on `Icc 1 (p * N)` for non-multiples of `p` via `(j, r) ↦ p * j - r`. -/
lemma sum_nonmult_p_eq_biSum {p N : ℕ} (hp : 2 ≤ p) (g : ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 (p * N)).filter (fun t => ¬ (p ∣ t)), g t =
      ∑ j ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Ico 1 p, g (p * j - r) := by
  have hp_pos : 0 < p := by omega
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.Ico 1 p
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun jr => p * jr.1 - jr.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro jr hjr
    rcases Finset.mem_product.mp hjr with ⟨hj, hr⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have : p ≤ p * jr.1 := Nat.le_mul_of_pos_right p (by omega)
      omega
    · have : p * jr.1 ≤ p * N := Nat.mul_le_mul_left p hjN
      omega
    · intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hge : jr.2 ≤ p * jr.1 := le_trans hrp.le (Nat.le_mul_of_pos_right p (by omega))
      have heq : p * q + jr.2 = p * jr.1 := by omega
      have hr_dvd : p ∣ jr.2 := by
        have h1 : p ∣ p * jr.1 - p * q := ⟨jr.1 - q, by rw [Nat.mul_sub_left_distrib]⟩
        have h2 : p * jr.1 - p * q = jr.2 := by omega
        rwa [h2] at h1
      have := Nat.le_of_dvd (by omega) hr_dvd
      omega
  · intro a ha b hb hab
    rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_product.mp hb with ⟨hb1, hb2⟩
    rcases Finset.mem_Icc.mp ha1 with ⟨haj1, _⟩
    rcases Finset.mem_Icc.mp hb1 with ⟨hbj1, _⟩
    rcases Finset.mem_Ico.mp ha2 with ⟨har1, harp⟩
    rcases Finset.mem_Ico.mp hb2 with ⟨hbr1, hbrp⟩
    have hage : a.2 ≤ p * a.1 := le_trans harp.le (Nat.le_mul_of_pos_right p (by omega))
    have hbge : b.2 ≤ p * b.1 := le_trans hbrp.le (Nat.le_mul_of_pos_right p (by omega))
    have hq_eq : (p * a.1 - a.2) / p = a.1 - 1 := by
      have : p * a.1 - a.2 = (p - a.2) + p * (a.1 - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; have := Nat.le_mul_of_pos_right p (by omega : 0 < a.1); omega
      rw [this, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hq_eq' : (p * b.1 - b.2) / p = b.1 - 1 := by
      have : p * b.1 - b.2 = (p - b.2) + p * (b.1 - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; have := Nat.le_mul_of_pos_right p (by omega : 0 < b.1); omega
      rw [this, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have h1 : a.1 = b.1 := by
      have hdiv := congrArg (· / p) hab
      rw [hq_eq, hq_eq'] at hdiv
      omega
    have h2 : a.2 = b.2 := by
      dsimp only at hab; rw [h1] at hab hage; omega
    exact Prod.ext h1 h2
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_icc, hndvd⟩
    rcases Finset.mem_Icc.mp ht_icc with ⟨ht1, htN⟩
    set q := t / p + 1
    set r := p - t % p
    have hmod_pos : 0 < t % p := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : t % p < p := Nat.mod_lt t hp_pos
    have ht_eq : p * q - r = t := by
      have hdm := Nat.div_add_mod t p
      dsimp only [q, r]; rw [Nat.mul_add, mul_one]; omega
    have hq_le : q ≤ N := by
      have hdm := Nat.div_add_mod t p
      have hmul : p * (t / p) < p * N := by omega
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
    have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
    refine ⟨(q, r), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, ht_eq⟩

/-- **Universal decrement anti-collision inequality (non-multiples form):**
for any `p ≥ 2`, `N : ℕ`, and `g` antitone on `Icc 1 (p * N)`,
`(p - 1) * ∑_{j=1}^N g(p j) ≤ ∑_{1 ≤ t ≤ p N, p ∤ t} g(t)`. -/
theorem decrement_mult_p_sum_le {p N : ℕ} (hp : 2 ≤ p) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → g b ≤ g a) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p * j) ≤
      ∑ t ∈ (Finset.Icc 1 (p * N)).filter (fun t => ¬ (p ∣ t)), g t := by
  rw [sum_nonmult_p_eq_biSum hp g]
  have hcard : (Finset.Ico 1 p).card = p - 1 := by simp
  have hlhs : ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p * j) =
      ∑ j ∈ Finset.Icc 1 N, ∑ _r ∈ Finset.Ico 1 p, g (p * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hlhs]
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun r hr => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
  rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
  have hlo : 1 ≤ p * j - r := by
    have : p ≤ p * j := Nat.le_mul_of_pos_right p (by omega); omega
  exact hanti (p * j - r) (p * j) hlo (Nat.sub_le _ _) (Nat.mul_le_mul_left p hjN)

/-- **Strict decrement anti-collision inequality:**
when `1 ≤ N` and `g p < g 1`, `(p - 1) * ∑_{j=1}^N g(p j) < ∑_{1 ≤ t ≤ p N, p ∤ t} g(t)`. -/
theorem decrement_mult_p_sum_lt {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → g b ≤ g a)
    (hstrict : g p < g 1) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p * j) <
      ∑ t ∈ (Finset.Icc 1 (p * N)).filter (fun t => ¬ (p ∣ t)), g t := by
  rw [sum_nonmult_p_eq_biSum hp g]
  have hcard : (Finset.Ico 1 p).card = p - 1 := by simp
  have hlhs : ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p * j) =
      ∑ j ∈ Finset.Icc 1 N, ∑ _r ∈ Finset.Ico 1 p, g (p * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hlhs]
  refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_⟩
  · intro j hj
    refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
    have hlo : 1 ≤ p * j - r := by
      have : p ≤ p * j := Nat.le_mul_of_pos_right p (by omega); omega
    exact hanti (p * j - r) (p * j) hlo (Nat.sub_le _ _) (Nat.mul_le_mul_left p hjN)
  · refine Finset.sum_lt_sum ?_ ⟨p - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
      exact hanti (p * 1 - r) (p * 1) (by omega) (Nat.sub_le _ _) (by
        rw [mul_one]; exact Nat.le_mul_of_pos_right p (by omega))
    · simp only [mul_one]
      have : p - (p - 1) = 1 := by omega
      rwa [this]

/-- Exact sum over multiples of `p` in `Icc 1 (p * N)`. -/
lemma sum_mult_p_eq {p N : ℕ} (hp : 1 ≤ p) (g : ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 (p * N)).filter (fun t => p ∣ t), g t =
      ∑ j ∈ Finset.Icc 1 N, g (p * j) := by
  symm
  refine Finset.sum_nbij (fun j => p * j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul_left p hjN⟩,
        dvd_mul_right p j⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hab
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_icc, ⟨j, rfl⟩⟩
    rcases Finset.mem_Icc.mp ht_icc with ⟨h1, hN⟩
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    have hjN : j ≤ N := Nat.le_of_mul_le_mul_left hN (by omega)
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩, rfl⟩

/-- **Universal decrement anti-collision inequality (total-sum form):**
`p * ∑_{j=1}^N g(p j) ≤ ∑_{t=1}^{p N} g(t)`. -/
theorem decrement_mult_p_sum_le_total {p N : ℕ} (hp : 2 ≤ p) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → g b ≤ g a) :
    (p : ℝ) * ∑ j ∈ Finset.Icc 1 N, g (p * j) ≤ ∑ t ∈ Finset.Icc 1 (p * N), g t := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * N)) (fun t => p ∣ t) g
  rw [sum_mult_p_eq (by omega) g] at hsplit
  linarith [decrement_mult_p_sum_le hp hanti]

/-- **Rescaled `p^(e - 1)` shell non-positivity lemma:**
for any `p ≥ 2`, `e ≥ 1`, `N : ℕ`, and `g` antitone on `Icc 1 (p ^ e * N)`,
`(p - 1) * ∑_{j=1}^N g(p^e j) - ∑_{1 ≤ s ≤ p N, p ∤ s} g(p^(e-1) s) ≤ 0`. -/
theorem decrement_shell_e_nonpos {p e N : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p ^ e * N → g b ≤ g a) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
      ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s) ≤ 0 := by
  let h : ℕ → ℝ := fun s => g (p ^ (e - 1) * s)
  have hp_pow : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  have hh_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → h b ≤ h a := fun a b ha hab hb => by
    apply hanti
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
    · exact Nat.mul_le_mul_left _ hab
    · rw [hp_pow, mul_assoc]; exact Nat.mul_le_mul_left _ hb
  have hle := decrement_mult_p_sum_le hp hh_anti
  have hrew : ∀ j : ℕ, h (p * j) = g (p ^ e * j) := fun j => by
    dsimp only [h]; rw [hp_pow, mul_assoc]
  simp_rw [hrew] at hle
  linarith

/-- Strict shell negativity when `1 ≤ N` and `g (p ^ e) < g (p ^ (e - 1))`. -/
theorem decrement_shell_e_neg {p e N : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hN : 1 ≤ N) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p ^ e * N → g b ≤ g a)
    (hstrict : g (p ^ e) < g (p ^ (e - 1))) :
    ((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
      ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s) < 0 := by
  let h : ℕ → ℝ := fun s => g (p ^ (e - 1) * s)
  have hp_pow : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  have hh_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → h b ≤ h a := fun a b ha hab hb => by
    apply hanti
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
    · exact Nat.mul_le_mul_left _ hab
    · rw [hp_pow, mul_assoc]; exact Nat.mul_le_mul_left _ hb
  have hlt := decrement_mult_p_sum_lt hp hN hh_anti (by
    dsimp only [h]; rwa [mul_one, ← hp_pow])
  have hrew : ∀ j : ℕ, h (p * j) = g (p ^ e * j) := fun j => by
    dsimp only [h]; rw [hp_pow, mul_assoc]
  simp_rw [hrew] at hlt
  linarith

/-- **Universal `p^d`-power decrement anti-collision inequality:**
`p ^ d * ∑_{j=1}^N g(p^d j) ≤ ∑_{t=1}^{p^d N} g(t)`. -/
theorem decrement_pow_d_sum_le {p d N : ℕ} (hp : 2 ≤ p) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p ^ d * N → g b ≤ g a) :
    (p : ℝ) ^ d * ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) ≤ ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
  induction d generalizing N g with
  | zero => simp
  | succ d ih =>
      have h1 : (p : ℝ) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (d + 1) * j) ≤
          ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ d * s) := by
        let h : ℕ → ℝ := fun s => g (p ^ d * s)
        have hh_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → h b ≤ h a := fun a b ha hab hb =>
          hanti _ _ (Nat.mul_pos (pow_pos (by omega) _) (by omega))
            (Nat.mul_le_mul_left _ hab)
            (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hb)
        have hle := decrement_mult_p_sum_le_total hp hh_anti
        have hrew : ∀ j : ℕ, h (p * j) = g (p ^ (d + 1) * j) := fun j => by
          dsimp only [h]; rw [pow_succ, mul_assoc]
        simpa only [hrew] using hle
      have h2 : (p : ℝ) ^ d * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ d * s) ≤
          ∑ t ∈ Finset.Icc 1 (p ^ d * (p * N)), g t :=
        ih (fun a b ha hab hb => hanti a b ha hab (by rwa [pow_succ, mul_assoc]))
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg p) d)
      rw [← mul_assoc, ← pow_succ] at hmul
      calc (p : ℝ) ^ (d + 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (d + 1) * j)
          ≤ (p : ℝ) ^ d * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ d * s) := hmul
        _ ≤ ∑ t ∈ Finset.Icc 1 (p ^ d * (p * N)), g t := h2
        _ = ∑ t ∈ Finset.Icc 1 (p ^ (d + 1) * N), g t := by rw [pow_succ, mul_assoc]

/-- Strict `p^d`-power decrement inequality when `1 ≤ d`, `1 ≤ N`, and `g (p ^ d) < g 1`. -/
theorem decrement_pow_d_sum_lt {p d N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hN : 1 ≤ N) {g : ℕ → ℝ}
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p ^ d * N → g b ≤ g a)
    (hstrict : g (p ^ d) < g 1) :
    (p : ℝ) ^ d * ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) < ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let h : ℕ → ℝ := fun s => g (p ^ k * s)
  have hh_anti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p * N → h b ≤ h a := fun a b ha hab hb =>
    hanti _ _ (Nat.mul_pos (pow_pos (by omega) _) (by omega))
      (Nat.mul_le_mul_left _ hab)
      (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hb)
  have h1 : (p : ℝ) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (k + 1) * j) ≤
      ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) := by
    have hle := decrement_mult_p_sum_le_total hp hh_anti
    have hrew : ∀ j : ℕ, h (p * j) = g (p ^ (k + 1) * j) := fun j => by
      dsimp only [h]; rw [pow_succ, mul_assoc]
    simpa only [hrew] using hle
  have hcases : g (p ^ (k + 1)) < g (p ^ k) ∨ g (p ^ k) < g 1 := by
    by_contra hc; push Not at hc; linarith
  have h2 : (p : ℝ) ^ k * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) ≤
      ∑ t ∈ Finset.Icc 1 (p ^ k * (p * N)), g t :=
    decrement_pow_d_sum_le hp fun a b ha hab hb =>
      hanti a b ha hab (by rwa [pow_succ, mul_assoc])
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rcases hcases with hlt_top | hlt_bot
  · have h1_lt : (p : ℝ) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (k + 1) * j) <
        ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * N)) (fun t => p ∣ t) h
      rw [sum_mult_p_eq (by omega) h] at hsplit
      have hst := decrement_mult_p_sum_lt hp hN hh_anti (by
        dsimp only [h]; rwa [mul_one, ← pow_succ])
      have hrew : ∀ j : ℕ, h (p * j) = g (p ^ (k + 1) * j) := fun j => by
        dsimp only [h]; rw [pow_succ, mul_assoc]
      have h1' : (p : ℝ) * ∑ j ∈ Finset.Icc 1 N, h (p * j) < ∑ s ∈ Finset.Icc 1 (p * N), h s := by
        linarith
      simpa only [hrew] using h1'
    have hmul := mul_lt_mul_of_pos_left h1_lt hp_pos
    rw [← mul_assoc, ← pow_succ] at hmul
    calc (p : ℝ) ^ (k + 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (k + 1) * j)
        < (p : ℝ) ^ k * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) := hmul
      _ ≤ ∑ t ∈ Finset.Icc 1 (p ^ k * (p * N)), g t := h2
      _ = ∑ t ∈ Finset.Icc 1 (p ^ (k + 1) * N), g t := by rw [pow_succ, mul_assoc]
  · have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hlt_bot
    have h2_lt : (p : ℝ) ^ k * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) <
        ∑ t ∈ Finset.Icc 1 (p ^ k * (p * N)), g t :=
      decrement_pow_d_sum_lt hp hk_pos (by nlinarith : 1 ≤ p * N)
        (fun a b ha hab hb => hanti a b ha hab (by rwa [pow_succ, mul_assoc])) hlt_bot
    have hmul := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rw [← mul_assoc, ← pow_succ] at hmul
    calc (p : ℝ) ^ (k + 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ (k + 1) * j)
        ≤ (p : ℝ) ^ k * ∑ s ∈ Finset.Icc 1 (p * N), g (p ^ k * s) := hmul
      _ < ∑ t ∈ Finset.Icc 1 (p ^ k * (p * N)), g t := h2_lt
      _ = ∑ t ∈ Finset.Icc 1 (p ^ (k + 1) * N), g t := by rw [pow_succ, mul_assoc]

/-! ## 2. Windowed Geometric Lag Autocorrelation Antitonicity -/

/-- Exact windowed geometric lag autocorrelation at lag `t * r` on window `[A, B]`. -/
def windowedGeomLag (q0 : ℝ) (r A B t : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc A B, if a + t * r ≤ B then q0 ^ (t * r + 2 * (a - 1)) else 0

lemma windowedGeomLag_nonneg {q0 : ℝ} (hq0 : 0 ≤ q0) (r A B t : ℕ) :
    0 ≤ windowedGeomLag q0 r A B t :=
  Finset.sum_nonneg fun _ _ => by split_ifs; exact pow_nonneg hq0 _; exact le_rfl

/-- Antitonicity of `windowedGeomLag` in `t` for `0 < q0 < 1` and `1 ≤ r`. -/
theorem windowedGeomLag_antitone {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    {r : ℕ} (_hr : 1 ≤ r) (A B : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    windowedGeomLag q0 r A B t₂ ≤ windowedGeomLag q0 r A B t₁ := by
  unfold windowedGeomLag
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h2 : a + t₂ * r ≤ B
  · have h1 : a + t₁ * r ≤ B := by
      have : t₁ * r ≤ t₂ * r := Nat.mul_le_mul_right r ht
      omega
    simp only [h1, h2, ↓reduceIte]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by
      have : t₁ * r ≤ t₂ * r := Nat.mul_le_mul_right r ht; omega)
  · simp only [h2, ↓reduceIte]
    split_ifs
    · exact pow_nonneg hq0.le _
    · exact le_rfl

/-- Strict drop of `windowedGeomLag` between `t = 1` and any `t = p ≥ 2` when `A + r ≤ B`. -/
theorem windowedGeomLag_strict_first {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1)
    {r A B p : ℕ} (hr : 1 ≤ r) (hAB : A + r ≤ B) (hp : 2 ≤ p) :
    windowedGeomLag q0 r A B p < windowedGeomLag q0 r A B 1 := by
  unfold windowedGeomLag
  refine Finset.sum_lt_sum (fun a _ => ?_)
    ⟨A, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  · by_cases h2 : a + p * r ≤ B
    · have h1 : a + 1 * r ≤ B := by nlinarith
      simp only [h1, h2, ↓reduceIte]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    · simp only [h2, ↓reduceIte]
      split_ifs
      · exact pow_nonneg hq0.le _
      · exact le_rfl
  · have h1 : A + 1 * r ≤ B := by omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : A + p * r ≤ B
    · simp only [h2, ↓reduceIte]
      exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by nlinarith)
    · simp only [h2, ↓reduceIte]
      exact pow_pos hq0 _

/-- Ordered-pair rewriting: for `1 ≤ A` and `t ≥ 1`, `windowedGeomLag` equals the sum of
`q0^(a - 1) * q0^(a' - 1)` over all `a, a' ∈ Icc A B` with `a' = a + t * r`. -/
lemma windowedGeomLag_eq_pair_sum {q0 : ℝ} {r A B t : ℕ} (hA : 1 ≤ A) :
    windowedGeomLag q0 r A B t =
      ∑ a ∈ Finset.Icc A B, ∑ a' ∈ Finset.Icc A B,
        if a' = a + t * r then q0 ^ (a - 1) * q0 ^ (a' - 1) else 0 := by
  unfold windowedGeomLag
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases Finset.mem_Icc.mp ha with ⟨haA, _⟩
  by_cases hle : a + t * r ≤ B
  · have hmem : a + t * r ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (a + t * r)
      (fun a' _ hne => by simp [hne])
      (fun h => absurd hmem h)]
    simp only [↓reduceIte, ← pow_add]
    congr 1; omega
  · simp only [hle, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a' ha' => ?_
    have hne : a' ≠ a + t * r := fun heq => hle (heq ▸ (Finset.mem_Icc.mp ha').2)
    simp [hne]

/-! ## 3. Exact Closed-Form Geometric Negative Ratios & `SB #677` Positive Contrast -/

/-- **Elementary geometric power ratio inequality:**
for all `0 < x < 1` and `N ≥ 2`, `x ^ N / (1 - x ^ N) < (1 / N) * (x / (1 - x))`. -/
theorem geom_pow_ratio_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {N : ℕ} (hN : 2 ≤ N) :
    x ^ N / (1 - x ^ N) < (1 / (N : ℝ)) * (x / (1 - x)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1x : 0 < 1 - x := by linarith
  have h1xN : 0 < 1 - x ^ N := by linarith [pow_lt_one₀ hx0.le hx1 (by omega : N ≠ 0)]
  have hgeom : (∑ j ∈ Finset.range N, x ^ j) * (1 - x) = 1 - x ^ N := by
    have h := geom_sum_mul x N
    linarith
  have hsum_gt : (N : ℝ) * x ^ (N - 1) < ∑ j ∈ Finset.range N, x ^ j := by
    have hlhs : (N : ℝ) * x ^ (N - 1) = ∑ _j ∈ Finset.range N, x ^ (N - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hlhs]
    refine Finset.sum_lt_sum (fun j hj => ?_)
      ⟨0, Finset.mem_range.mpr (by omega), by
        simpa using pow_lt_one₀ hx0.le hx1 (by omega : N - 1 ≠ 0)⟩
    have hj_lt : j < N := Finset.mem_range.mp hj
    exact pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have hmul : (N : ℝ) * x ^ N * (1 - x) < x * (1 - x ^ N) := by
    have hxN_eq : x ^ N = x * x ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ']
    have h1 : (N : ℝ) * x ^ (N - 1) * (1 - x) < 1 - x ^ N := by
      have := mul_lt_mul_of_pos_right hsum_gt h1x
      rwa [hgeom] at this
    calc (N : ℝ) * x ^ N * (1 - x)
        = x * ((N : ℝ) * x ^ (N - 1) * (1 - x)) := by rw [hxN_eq]; ring
      _ < x * (1 - x ^ N) := mul_lt_mul_of_pos_left h1 hx0
  rw [show (1 / (N : ℝ)) * (x / (1 - x)) = x / ((N : ℝ) * (1 - x)) by
    field_simp [hN_pos.ne', h1x.ne']]
  rw [div_lt_div_iff₀ h1xN (mul_pos hN_pos h1x)]
  linarith

/-- Closed-form geometric `lcp = b - 1` last-step anti-collision shell ratio. -/
noncomputable def exactLcpLastStepShellRatio (p : ℕ) (x : ℝ) (e : ℕ) : ℝ :=
  (2 / ((p : ℝ) - 1)) *
    (-(x ^ (p ^ (e - 1)) / (1 - x ^ (p ^ (e - 1)))) + (p : ℝ) * (x ^ (p ^ e) / (1 - x ^ (p ^ e))))

/-- Closed-form geometric `lcp = b - 1` last-step anti-collision total ratio. -/
noncomputable def exactLcpLastStepTotalRatio (p d : ℕ) (x : ℝ) : ℝ :=
  (2 / (1 - 1 / (p : ℝ) ^ d)) *
    (-(1 / (p : ℝ) ^ d) * (x / (1 - x)) + x ^ (p ^ d) / (1 - x ^ (p ^ d)))

/-- `SB #677` zero-carry positive last-step contrast ratio `2 x / (1 - x)`. -/
noncomputable def sb677LcpLastStepRatio (x : ℝ) : ℝ :=
  2 * x / (1 - x)

/-- Unconditional strict negativity of `exactLcpLastStepShellRatio` for all `p ≥ 2, e ≥ 1, 0 < x < 1`. -/
theorem exactLcpLastStepShellRatio_neg {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    exactLcpLastStepShellRatio p x e < 0 := by
  unfold exactLcpLastStepShellRatio
  set y := x ^ (p ^ (e - 1))
  have hy0 : 0 < y := pow_pos hx0 _
  have hy1 : y < 1 := pow_lt_one₀ hx0.le hx1 (pow_ne_zero _ (by omega))
  have hyp : y ^ p = x ^ (p ^ e) := by
    dsimp only [y]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : 0 < 2 / ((p : ℝ) - 1) := div_pos (by norm_num) (by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  have hlt := geom_pow_ratio_lt hy0 hy1 hp
  rw [hyp] at hlt
  have hmul : (p : ℝ) * (x ^ (p ^ e) / (1 - x ^ (p ^ e))) < y / (1 - y) := by
    have := mul_lt_mul_of_pos_left hlt hp_pos
    rw [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at this
    exact this
  exact mul_neg_of_pos_of_neg hfac_pos (by linarith)

/-- Unconditional strict negativity of `exactLcpLastStepTotalRatio` for all `p ≥ 2, d ≥ 1, 0 < x < 1`. -/
theorem exactLcpLastStepTotalRatio_neg {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    exactLcpLastStepTotalRatio p d x < 0 := by
  unfold exactLcpLastStepTotalRatio
  have hpd_ge2 : 2 ≤ p ^ d := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpd_gt1 : (1 : ℝ) < (p : ℝ) ^ d := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
  have hfac_pos : 0 < 2 / (1 - 1 / (p : ℝ) ^ d) :=
    div_pos (by norm_num) (by linarith [(div_lt_one (by linarith)).mpr hpd_gt1])
  have hlt := geom_pow_ratio_lt hx0 hx1 hpd_ge2
  have hlt' : x ^ (p ^ d) / (1 - x ^ (p ^ d)) < (1 / (p : ℝ) ^ d) * (x / (1 - x)) := by
    simpa only [Nat.cast_pow] using hlt
  exact mul_neg_of_pos_of_neg hfac_pos (by linarith)

/-- Strict positivity of `SB #677` zero-carry contrast ratio for all `0 < x < 1`. -/
theorem sb677LcpLastStepRatio_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < sb677LcpLastStepRatio x :=
  div_pos (by linarith) (by linarith)

/-- Exact four-regime rational evaluations separating unfrozen `p3_a1` (`-2/7`) from
frozen `p3_a2` (`-6/91`) and frozen `p5_a1` (`-466/13981`), contrasting with `SB #677` (`+2/3`). -/
theorem exactLcpLastStepShellRatio_four_regime_values :
    exactLcpLastStepShellRatio 3 (1 / 4) 1 = -2 / 7 ∧
    exactLcpLastStepShellRatio 3 (1 / 16) 1 = -6 / 91 ∧
    exactLcpLastStepShellRatio 5 (1 / 16) 1 = -466 / 13981 ∧
    exactLcpLastStepShellRatio 3 (1 / 4) 1 < exactLcpLastStepShellRatio 3 (1 / 16) 1 ∧
    exactLcpLastStepShellRatio 3 (1 / 4) 1 < exactLcpLastStepShellRatio 5 (1 / 16) 1 ∧
    sb677LcpLastStepRatio (1 / 4) = 2 / 3 := by
  unfold exactLcpLastStepShellRatio sb677LcpLastStepRatio
  norm_num

/-! ## 4. General Odd Non-Wieferich Prime LTE Valuation Law -/

/-- Exact binomial expansion modulo `p ^ (k + 1)` (`k ≥ 1`): `(1 + p ^ k * u) ^ m ≡ 1 + m * p ^ k * u`. -/
lemma one_add_pk_pow_mod_of_pos (p : ℕ) {k : ℕ} (hk : 1 ≤ k) (u m : ℕ) :
    (1 + p ^ k * u) ^ m % p ^ (k + 1) = (1 + m * p ^ k * u) % p ^ (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h1 : p ^ (k' + 1) * p ^ (k' + 1) = p ^ (k' + 2) * p ^ k' := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h2 : (1 + m * p ^ (k' + 1) * u) * (1 + p ^ (k' + 1) * u) =
          (1 + (m + 1) * p ^ (k' + 1) * u) + p ^ (k' + 2) * (m * p ^ k' * u ^ 2) := by
        calc (1 + m * p ^ (k' + 1) * u) * (1 + p ^ (k' + 1) * u)
            = (1 + (m + 1) * p ^ (k' + 1) * u) +
                m * u ^ 2 * (p ^ (k' + 1) * p ^ (k' + 1)) := by ring
          _ = (1 + (m + 1) * p ^ (k' + 1) * u) + p ^ (k' + 2) * (m * p ^ k' * u ^ 2) := by
                rw [h1]; ring
      rw [h2, Nat.add_mul_mod_self_left]

/-- Coprime-multiplier preservation of exact `p`-adic valuation `v_p(x - 1) = k` (`k ≥ 1`). -/
lemma exact_pval_mul_coprime {p k a m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hd1 : p ^ k ∣ a - 1) (hd2 : ¬ (p ^ (k + 1) ∣ a - 1)) (hm : ¬ (p ∣ m)) :
    p ^ k ∣ a ^ m - 1 ∧ ¬ (p ^ (k + 1) ∣ a ^ m - 1) := by
  obtain ⟨u, hu⟩ := hd1
  have hu_ndvd : ¬ (p ∣ u) := fun h => hd2 (by
    obtain ⟨v, hv⟩ := h; exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩)
  have ha_eq : a = 1 + p ^ k * u := by omega
  have hmod : a ^ m % p ^ (k + 1) = (1 + m * p ^ k * u) % p ^ (k + 1) := by
    rw [ha_eq]; exact one_add_pk_pow_mod_of_pos p hk u m
  have hsub : (a ^ m - 1) % p ^ (k + 1) = (m * p ^ k * u) % p ^ (k + 1) := by
    have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
    have hadd : ((a ^ m - 1) + 1) % p ^ (k + 1) = (m * p ^ k * u + 1) % p ^ (k + 1) := by
      rw [Nat.sub_add_cancel h1, hmod, add_comm]
    set x := (a ^ m - 1) % p ^ (k + 1)
    set y := (m * p ^ k * u) % p ^ (k + 1)
    have hxlt : x < p ^ (k + 1) := Nat.mod_lt _ hpos
    have hylt : y < p ^ (k + 1) := Nat.mod_lt _ hpos
    have hxy : (x + 1) % p ^ (k + 1) = (y + 1) % p ^ (k + 1) := by
      have hx' : (x + 1) % p ^ (k + 1) = ((a ^ m - 1) + 1) % p ^ (k + 1) := by
        simp [x, Nat.add_mod]
      have hy' : (y + 1) % p ^ (k + 1) = (m * p ^ k * u + 1) % p ^ (k + 1) := by
        simp [y, Nat.add_mod]
      rw [hx', hy', hadd]
    by_cases h1x : x + 1 < p ^ (k + 1) <;> by_cases h1y : y + 1 < p ^ (k + 1)
    · rw [Nat.mod_eq_of_lt h1x, Nat.mod_eq_of_lt h1y] at hxy; omega
    · rw [Nat.mod_eq_of_lt h1x] at hxy
      have : y + 1 = p ^ (k + 1) := le_antisymm (Nat.succ_le_of_lt hylt) (Nat.not_lt.mp h1y)
      rw [this, Nat.mod_self] at hxy; exact (Nat.succ_ne_zero x hxy).elim
    · rw [Nat.mod_eq_of_lt h1y] at hxy
      have : x + 1 = p ^ (k + 1) := le_antisymm (Nat.succ_le_of_lt hxlt) (Nat.not_lt.mp h1x)
      rw [this, Nat.mod_self] at hxy; exact (Nat.succ_ne_zero y hxy.symm).elim
    · omega
  refine ⟨?_, ?_⟩
  · have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    have hmodk : (a ^ m - 1) % p ^ k = 0 := by
      rw [← Nat.mod_mod_of_dvd _ hdvd, hsub, Nat.mod_mod_of_dvd _ hdvd]
      exact Nat.mod_eq_zero_of_dvd ⟨m * u, by ring⟩
    exact Nat.dvd_of_mod_eq_zero hmodk
  · intro hbad
    have h0 : (m * p ^ k * u) % p ^ (k + 1) = 0 := by
      rw [← hsub]; exact Nat.mod_eq_zero_of_dvd hbad
    have hpk1 : p ^ k * p ∣ p ^ k * (m * u) := by
      have h' : p ^ (k + 1) ∣ m * p ^ k * u := Nat.dvd_of_mod_eq_zero h0
      rw [pow_succ] at h'; convert h' using 1; ring
    have hpmu : p ∣ m * u := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos k) hpk1
    exact (hp.dvd_mul.mp hpmu).elim hm hu_ndvd

/-- Exact single `p`-th-power LTE lift for odd prime `p` and `k ≥ 1`. -/
lemma exact_pval_pow_p {p k a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hd1 : p ^ k ∣ a - 1) (hd2 : ¬ (p ^ (k + 1) ∣ a - 1)) :
    p ^ (k + 1) ∣ a ^ p - 1 ∧ ¬ (p ^ (k + 2) ∣ a ^ p - 1) := by
  obtain ⟨u, hu⟩ := hd1
  have hu_ndvd : ¬ (p ∣ u) := fun h => hd2 (by
    obtain ⟨v, hv⟩ := h; exact ⟨v, by rw [hu, hv, pow_succ]; ring⟩)
  have ha_eq : a = 1 + p ^ k * u := by omega
  have hterm_dvd : ∀ j : ℕ, 2 ≤ j → j ≤ p →
      p ^ (k + 2) ∣ (p ^ k * u) ^ j * Nat.choose p j := fun j hj2 hjp => by
    by_cases hjeq : j = 2
    · subst hjeq
      have hch : p ∣ Nat.choose p 2 := by
        rw [Nat.choose_two_right]
        have hodd : 2 ∣ p - 1 := by
          have := hp.eq_two_or_odd
          rcases this with rfl | hodd
          · exact absurd rfl hp2
          · omega
        obtain ⟨q, hq⟩ := hodd
        refine ⟨q, ?_⟩
        rw [hq, show p * (2 * q) = 2 * (p * q) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      have hpow : p ^ (k + 1) ∣ (p ^ k * u) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
      have := mul_dvd_mul hpow hch
      rwa [← pow_succ] at this
    · have hj3 : 3 ≤ j := by omega
      have hpow : p ^ (k + 2) ∣ (p ^ k * u) ^ j := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p (by nlinarith)) _
      exact dvd_mul_of_dvd_left hpow _
  have hbin : a ^ p = 1 + p ^ (k + 1) * u +
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        (p ^ k * u) ^ j * Nat.choose p j := by
    rw [ha_eq, add_comm 1 (p ^ k * u), add_pow]
    have hmem0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hmem1 : 1 ∈ (Finset.range (p + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by have := hp.two_le; omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
    have hrest_eq : ((Finset.range (p + 1)).erase 0).erase 1 =
        (Finset.range (p + 1)).filter (fun j => 2 ≤ j) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
    rw [hrest_eq]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one,
      Nat.choose_one_right, Nat.cast_id]
    have hhead : p ^ k * u * p = p ^ (k + 1) * u := by rw [pow_succ]; ring
    rw [hhead]; ring
  have htail_dvd : p ^ (k + 2) ∣
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        (p ^ k * u) ^ j * Nat.choose p j :=
    Finset.dvd_sum fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hjr, hj2⟩
      exact hterm_dvd j hj2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr))
  obtain ⟨w, hw⟩ := htail_dvd
  have hdiff : a ^ p - 1 = p ^ (k + 1) * u + p ^ (k + 2) * w := by
    rw [hbin, hw]; omega
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    exact dvd_add (dvd_mul_right _ _) ⟨p * w, by rw [pow_succ]; ring⟩
  · intro hbad
    rw [hdiff] at hbad
    have h1 : p ^ (k + 2) ∣ p ^ (k + 1) * u :=
      (Nat.dvd_add_left (dvd_mul_right _ _)).mp hbad
    have h2 : p ^ (k + 1) * p ∣ p ^ (k + 1) * u := by rwa [← pow_succ]
    exact hu_ndvd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h2)

/-- Exact `p`-th power tower valuation for odd non-Wieferich prime `p`. -/
lemma exact_pval_pow_p_iter {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hd1 : p ∣ a - 1) (hd2 : ¬ (p ^ 2 ∣ a - 1)) (v : ℕ) :
    p ^ (1 + v) ∣ a ^ (p ^ v) - 1 ∧ ¬ (p ^ (2 + v) ∣ a ^ (p ^ v) - 1) := by
  induction v with
  | zero => simpa using And.intro hd1 hd2
  | succ v ih =>
      have hstep := exact_pval_pow_p hp hp2 (k := 1 + v) (a := a ^ (p ^ v)) (by omega)
        (Nat.one_le_pow _ a ha) ih.1 (by rw [show 1 + v + 1 = 2 + v by omega]; exact ih.2)
      rw [← pow_mul, ← pow_succ] at hstep
      simpa only [show 1 + v + 1 = 1 + (v + 1) by omega,
        show 1 + v + 2 = 2 + (v + 1) by omega] using hstep

/-- **General Odd Non-Wieferich Prime LTE Valuation Law:**
if `p` is an odd prime, `1 ≤ a`, `p ∣ a - 1`, and `¬ (p ^ 2 ∣ a - 1)`, then for all `e : ℕ`
and `t ≥ 1`, `p ^ (1 + e) ∣ a ^ t - 1 ↔ p ^ e ∣ t`. -/
theorem odd_prime_nonwieferich_lte {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hd1 : p ∣ a - 1) (hd2 : ¬ (p ^ 2 ∣ a - 1)) {e t : ℕ} (ht : 1 ≤ t) :
    p ^ (1 + e) ∣ a ^ t - 1 ↔ p ^ e ∣ t := by
  have hdecomp : ∃ v m : ℕ, t = p ^ v * m ∧ ¬ (p ∣ m) := by
    induction t using Nat.strong_induction_on with
    | ind n ih =>
        by_cases hdiv : p ∣ n
        · obtain ⟨q, rfl⟩ := hdiv
          have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht
          have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
          obtain ⟨v, m, hqm, hm⟩ := ih q hq_lt hq_pos
          exact ⟨v + 1, m, by rw [hqm, pow_succ']; ring, hm⟩
        · exact ⟨0, n, by simp, hdiv⟩
  obtain ⟨v, m, rfl, hm⟩ := hdecomp
  have hiter := exact_pval_pow_p_iter hp hp2 ha hd1 hd2 v
  have hcov := exact_pval_mul_coprime hp (k := 1 + v) (a := a ^ (p ^ v)) (m := m)
    (by omega) (Nat.one_le_pow _ a ha) hiter.1
    (by rw [show 1 + v + 1 = 2 + v by omega]; exact hiter.2) hm
  rw [← pow_mul] at hcov
  constructor
  · intro hdvd
    have hev : e ≤ v := by
      by_contra hlt; push Not at hlt
      exact hcov.2 ((pow_dvd_pow p (by omega : 1 + v + 1 ≤ 1 + e)).trans hdvd)
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hev) m
  · intro hdvd
    have hev : e ≤ v := by
      by_contra hlt; push Not at hlt
      have h1 : p ^ v * p ∣ p ^ v * m := by
        rw [← pow_succ]; exact (pow_dvd_pow p (by omega : v + 1 ≤ e)).trans hdvd
      exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1)
    exact (pow_dvd_pow p (by omega : 1 + e ≤ 1 + v)).trans hcov.1

/-- Unconditional LTE instantiation at `p = 3, a = 4` (`r = 2`):
`3 ^ (1 + e) ∣ 4 ^ t - 1 ↔ 3 ^ e ∣ t`. -/
theorem three_pow_dvd_four_pow_sub_one_iff {e t : ℕ} (ht : 1 ≤ t) :
    3 ^ (1 + e) ∣ 4 ^ t - 1 ↔ 3 ^ e ∣ t :=
  odd_prime_nonwieferich_lte (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht

/-- Unconditional LTE instantiation at `p = 5, a = 16` (`r = 4`):
`5 ^ (1 + e) ∣ 16 ^ t - 1 ↔ 5 ^ e ∣ t`. -/
theorem five_pow_dvd_sixteen_pow_sub_one_iff {e t : ℕ} (ht : 1 ≤ t) :
    5 ^ (1 + e) ∣ 16 ^ t - 1 ↔ 5 ^ e ∣ t :=
  odd_prime_nonwieferich_lte (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht

end CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase

/- APAF Bioinformatics | KrasikovMultiWindowHolderAndLastStepAntiCollisionBase.lean | Approved | 2026-12-28 -/
