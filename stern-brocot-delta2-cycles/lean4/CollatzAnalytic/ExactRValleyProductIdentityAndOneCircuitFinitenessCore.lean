/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

/-!
# Exact `r`-Valley Product Identity & Unconditional `1`-Circuit Finiteness (`Track 39C`)

Formalises Track 39C on top of `ValleyGeometricSteinerAndTwoAdicDivCore`:

1. **`rising_run_valley_two_pow_succ_divisibility`:**
   Across any cycle (`c` odd `≥ 1`, all `x_t` odd) and any maximal rising run of `k` steps
   `a = 1` from `t₀` to peak `t_peak = t₀ + k` (`a_{t_peak} ≥ 2`), odd parity of `c` and
   `x_{t_peak}` forces `4 ∣ 3 x_{t_peak} + c ⇒ x_{t_peak} + c ≡ 2 (mod 4)`, upgrading
   `2^k ∣ x_{t₀} + c` to the exact `2`-adic valuation `2^(k + 1) ∥ (x_{t₀} + c)` (`h = k + 1`,
   `u = (x_{t₀} + c) / 2^h` odd `≥ 1`, `x_{t_peak} + c = 2 * 3^k * u`,
   `2^d * x_{t_next} + c = 3^h * u`, and `2^d * (x_{t_next} + c) = 3^h * u + c * (2^d - 1)`).
2. **`primitive_r_valley_exact_product_identity_and_two_pow_m_floor`:**
   Partitions `Fin m` into the `r = (cycleValleys hm1 a).card` disjoint valley blocks via a
   constructive sigma-block bijection, deriving `2^m ≤ ∏_{v ∈ V} (x_v + c)`, the exact real
   product identity `2^P * ∏ (x_v + c) = 3^m * ∏ (x_v + c) * ∏ (1 + c*(2^d - 1)/(3^h * u))`,
   the exact log-drift sum `δ = ∑ log(1 + c*(2^d - 1)/(3^h * u))`, and the sharpened upper
   bound `δ < ∑ (c / x_{next(v)}) * (1 - 2^(-d))`.
3. **`collatz_one_circuit_effective_finiteness_and_f2_contrast`:**
   Combines `2^m ≤ x_min + 1` on `c = 1` `1`-circuits with unconditional `κ = 9`
   (`primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit`) and an inductive
   `n^10 ≤ 2^n` growth bound (`n ≥ 60`) to prove unconditional effective finiteness (`m < M₀`),
   paired with the certified `Foil F2` scale-matched `1`-circuit witness `c = 5, [19, 31, 49]`.
-/

namespace CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

/-! ## 1. Upgraded `2^(k + 1) ∥ (x_{t₀} + c)` Divisibility & Exact Algebraic Recurrence -/

private def ervalShift {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j : ℕ) : Fin m :=
  ⟨(t.1 + j) % m, Nat.mod_lt _ hm⟩

private def ervalNext {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ervalShift hm t 1

private def ervalPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma erval_shift_zero {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    ervalShift hm t 0 = t := by
  apply Fin.ext; simp [ervalShift, Nat.mod_eq_of_lt t.isLt]

private lemma erval_shift_add {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j₁ j₂ : ℕ) :
    ervalShift hm (ervalShift hm t j₁) j₂ = ervalShift hm t (j₁ + j₂) := by
  apply Fin.ext
  change ((t.1 + j₁) % m + j₂) % m = (t.1 + (j₁ + j₂)) % m
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma erval_next_prev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    ervalNext hm (ervalPrev hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + m - 1) % m + 1) % m = t.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + m - 1 + 1 = t.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma erval_prev_next {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    ervalPrev hm (ervalNext hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + 1) % m + m - 1) % m = t.1
  rw [show (t.1 + 1) % m + m - 1 = (t.1 + 1) % m + (m - 1) by omega, Nat.add_mod, Nat.mod_mod,
    ← Nat.add_mod, show t.1 + 1 + (m - 1) = t.1 + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ht]

private lemma erval_shift_m {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    ervalShift hm t m = t := by
  apply Fin.ext; simp [ervalShift, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private lemma erval_prev_shift_succ {m : ℕ} (hm : 1 ≤ m) (t : Fin m) (j : ℕ) :
    ervalPrev hm (ervalShift hm t (j + 1)) = ervalShift hm t j := by
  rw [← erval_shift_add]
  change ervalPrev hm (ervalNext hm (ervalShift hm t j)) = ervalShift hm t j
  rw [erval_prev_next]

private lemma erval_shift_sub {m : ℕ} (hm : 1 ≤ m) (v₁ v₂ : Fin m) :
    ∃ s : ℕ, s < m ∧ ervalShift hm v₁ s = v₂ := by
  refine ⟨(v₂.1 + m - v₁.1) % m, Nat.mod_lt _ hm, ?_⟩
  apply Fin.ext
  change (v₁.1 + (v₂.1 + m - v₁.1) % m) % m = v₂.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hv1 : v₁.1 < m := v₁.2
  have hv2 : v₂.1 < m := v₂.2
  rw [show v₁.1 + (v₂.1 + m - v₁.1) = v₂.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv2]

/-- **Upgraded Exact `2^(k + 1) ∥ (x_{t₀} + c)` Valley Divisibility (`Track 39C`):**
On any odd `3x + c` cycle (`c` odd), every `k`-step rising run (`a = 1`) ending at peak
`t_peak` (`2 ≤ a t_peak`) upgrades `2^k ∣ x_{t₀} + c` to `2^(k+1) ∥ x_{t₀} + c` (`h = k + 1`),
yielding `u` odd `≥ 1` with `x_{t₀} + c = 2^h u`, `x_{t_peak} + c = 2 * 3^k u`,
`2^d x_{t_next} + c = 3^h u`, and `2^d (x_{t_next} + c) = 3^h u + c (2^d - 1)`. -/
theorem rising_run_valley_two_pow_succ_divisibility {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hc : 1 ≤ c) (hcodd : c % 2 = 1) (hxodd : ∀ t : Fin m, x t % 2 = 1)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x (ervalNext hm t) = 3 * x t + c)
    (t₀ : Fin m) (k : ℕ) (hones : ∀ j < k, a (ervalShift hm t₀ j) = 1)
    (hpeak : 2 ≤ a (ervalShift hm t₀ k)) :
    let h := k + 1
    let d := a (ervalShift hm t₀ k) - 1
    let u := (x t₀ + c) / 2 ^ h
    let t_peak := ervalShift hm t₀ k
    let t_next := ervalNext hm t_peak
    2 ^ h ∣ (x t₀ + c) ∧ ¬ (2 ^ (h + 1) ∣ (x t₀ + c)) ∧
    1 ≤ u ∧ u % 2 = 1 ∧ 1 ≤ d ∧
    x t₀ + c = 2 ^ h * u ∧
    x t_peak + c = 2 * 3 ^ k * u ∧
    2 ^ d * x t_next + c = 3 ^ h * u ∧
    2 ^ d * (x t_next + c) = 3 ^ h * u + c * (2 ^ d - 1) := by
  dsimp only
  let t_peak := ervalShift hm t₀ k
  let t_next := ervalNext hm t_peak
  have hr := rising_run_two_adic_valley_divisibility hm x a hstep t₀ k hones
  have heq_base : 2 ^ k * (x t_peak + c) = 3 ^ k * (x t₀ + c) := hr.1
  have hpk2 : 2 ≤ a t_peak := hpeak
  have h4_dvd : 4 ∣ 3 * x t_peak + c := by
    have h4a : 4 ∣ 2 ^ a t_peak := by
      rw [show a t_peak = (a t_peak - 2) + 2 by omega, pow_add]
      exact ⟨2 ^ (a t_peak - 2), by norm_num; ring⟩
    rw [← hstep t_peak]
    exact dvd_mul_of_dvd_left h4a _
  have hxp_odd : x t_peak % 2 = 1 := hxodd t_peak
  have hmod4 : (x t_peak + c) % 4 = 2 := by
    have h4m : (3 * x t_peak + c) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4_dvd
    omega
  have h2_peak : 2 ∣ x t_peak + c := ⟨(x t_peak + c) / 2, by omega⟩
  have h4_npeak : ¬ (4 ∣ x t_peak + c) := by omega
  have hdvd_mul : 2 ^ (k + 1) ∣ 3 ^ k * (x t₀ + c) := by
    rcases h2_peak with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← heq_base, hq, pow_succ]
    ring
  have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ k) := (by decide : Nat.Coprime 2 3).pow (k + 1) k
  have hdvd_succ : 2 ^ (k + 1) ∣ x t₀ + c := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hndvd_succ2 : ¬ (2 ^ (k + 2) ∣ x t₀ + c) := by
    intro hdvd2
    have hmul2 : 2 ^ (k + 2) ∣ 3 ^ k * (x t₀ + c) := dvd_mul_of_dvd_right hdvd2 (3 ^ k)
    rw [← heq_base] at hmul2
    rcases hmul2 with ⟨q, hq⟩
    have h4q : 4 * q = x t_peak + c := by
      have hcanc : 2 ^ k * (4 * q) = 2 ^ k * (x t_peak + c) := by
        calc 2 ^ k * (4 * q) = 2 ^ (k + 2) * q := by rw [pow_add]; norm_num; ring
          _ = 2 ^ k * (x t_peak + c) := hq.symm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) hcanc
    exact h4_npeak ⟨q, h4q.symm⟩
  let h := k + 1
  let d := a t_peak - 1
  let u := (x t₀ + c) / 2 ^ h
  have hxu : x t₀ + c = 2 ^ h * u := (Nat.mul_div_cancel' hdvd_succ).symm
  have hx01 : 1 ≤ x t₀ + c := by omega
  have hu1 : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
    rw [hu0, mul_zero] at hxu
    linarith only [hxu, hx01]
  have huodd : u % 2 = 1 := by
    by_contra he
    have h2u : 2 ∣ u := by omega
    rcases h2u with ⟨q, hq⟩
    apply hndvd_succ2
    refine ⟨q, ?_⟩
    rw [hxu, hq, show h + 1 = k + 2 by omega, pow_succ]
    ring
  have hd1 : 1 ≤ d := by omega
  have hpeak_eq : x t_peak + c = 2 * 3 ^ k * u := by
    have hcanc : 2 ^ k * (x t_peak + c) = 2 ^ k * (2 * 3 ^ k * u) := by
      calc 2 ^ k * (x t_peak + c) = 3 ^ k * (x t₀ + c) := heq_base
        _ = 3 ^ k * (2 ^ (k + 1) * u) := by rw [hxu]
        _ = 2 ^ k * (2 * 3 ^ k * u) := by rw [pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) k) hcanc
  have hnext_eq : 2 ^ d * x t_next + c = 3 ^ h * u := by
    have hst : 2 ^ (d + 1) * x t_next = 3 * x t_peak + c := by
      dsimp [t_next, d]
      rw [show a t_peak - 1 + 1 = a t_peak by omega]
      exact hstep t_peak
    rw [pow_succ'] at hst
    have hdouble : 2 * (2 ^ d * x t_next + c) = 2 * (3 ^ h * u) := by
      calc 2 * (2 ^ d * x t_next + c) = (2 * 2 ^ d * x t_next) + 2 * c := by ring
        _ = (3 * x t_peak + c) + 2 * c := by rw [hst]
        _ = 3 * (x t_peak + c) := by ring
        _ = 3 * (2 * 3 ^ k * u) := by rw [hpeak_eq]
        _ = 2 * (3 ^ (k + 1) * u) := by rw [pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hdouble
  have h2d1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hnext_c : 2 ^ d * (x t_next + c) = 3 ^ h * u + c * (2 ^ d - 1) := by
    calc 2 ^ d * (x t_next + c) = (2 ^ d * x t_next + c) + c * (2 ^ d - 1) := by
          have hsub : 1 + (2 ^ d - 1) = 2 ^ d := by omega
          zify [h2d1]
          ring
      _ = 3 ^ h * u + c * (2 ^ d - 1) := by rw [hnext_eq]
  exact ⟨hdvd_succ, hndvd_succ2, hu1, huodd, hd1, hxu, hpeak_eq, hnext_eq, hnext_c⟩

/-! ## 2. Disjoint Valley-Block Partition & Exact `r`-Valley Product/Log Identity -/

private noncomputable def ervalK {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) : ℕ :=
  Nat.find (by
    rcases hnon with ⟨tp, htp⟩
    rcases erval_shift_sub hm v tp with ⟨s, _, hs⟩
    exact ⟨s, by rw [hs]; exact htp⟩ : ∃ k : ℕ, 2 ≤ a (ervalShift hm v k))

private lemma ervalK_spec {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) :
    ervalK hm a hnon v < m ∧
    (∀ j < ervalK hm a hnon v, a (ervalShift hm v j) = 1) ∧
    2 ≤ a (ervalShift hm v (ervalK hm a hnon v)) := by
  have hex : ∃ k : ℕ, 2 ≤ a (ervalShift hm v k) := by
    rcases hnon with ⟨tp, htp⟩
    rcases erval_shift_sub hm v tp with ⟨s, _, hs⟩
    exact ⟨s, by rw [hs]; exact htp⟩
  have hge2 : 2 ≤ a (ervalShift hm v (ervalK hm a hnon v)) := Nat.find_spec hex
  have hmin : ∀ j < ervalK hm a hnon v, a (ervalShift hm v j) = 1 := fun j hj => by
    have hlt2 := Nat.find_min hex hj
    have hj1 := h1 (ervalShift hm v j)
    omega
  have hltm : ervalK hm a hnon v < m := by
    rcases hnon with ⟨tp, htp⟩
    rcases erval_shift_sub hm v tp with ⟨s, hsm, hs⟩
    exact lt_of_le_of_lt (Nat.find_min' hex (by rw [hs]; exact htp)) hsm
  exact ⟨hltm, hmin, hge2⟩

private noncomputable def ervalH {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) : ℕ :=
  ervalK hm a hnon v + 1

private noncomputable def ervalD {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) : ℕ :=
  a (ervalShift hm v (ervalK hm a hnon v)) - 1

private noncomputable def ervalNextV {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) : Fin m :=
  ervalShift hm v (ervalH hm a hnon v)

private lemma erval_nextV_mem_valleys {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t) (v : Fin m) :
    ervalNextV hm a hnon v ∈ cycleValleys hm a := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change 2 ≤ a (ervalPrev hm (ervalShift hm v (ervalK hm a hnon v + 1)))
  rw [erval_prev_shift_succ]
  exact (ervalK_spec hm a h1 hnon v).2.2

private lemma erval_block_inj_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t)
    {v₁ v₂ : Fin m} {j₁ j₂ : ℕ}
    (hv1 : v₁ ∈ cycleValleys hm a) (hj1 : j₁ < ervalH hm a hnon v₁)
    (hj2 : j₂ < ervalH hm a hnon v₂) (hle : j₁ ≤ j₂)
    (heq : ervalShift hm v₁ j₁ = ervalShift hm v₂ j₂) : v₁ = v₂ ∧ j₁ = j₂ := by
  have hk1 : ervalK hm a hnon v₁ < m := (ervalK_spec hm a h1 hnon v₁).1
  have hk2 : ervalK hm a hnon v₂ < m := (ervalK_spec hm a h1 hnon v₂).1
  have hj1m : j₁ ≤ m := by dsimp [ervalH] at hj1; omega
  have hj2m : j₂ < m := by dsimp [ervalH] at hj2; omega
  have hv1_eq : v₁ = ervalShift hm v₂ (j₂ - j₁) := by
    have hshift := congrArg (fun t => ervalShift hm t (m - j₁)) heq
    rw [erval_shift_add, erval_shift_add, show j₁ + (m - j₁) = m by omega, erval_shift_m] at hshift
    rw [hshift, show j₂ + (m - j₁) = m + (j₂ - j₁) by omega, ← erval_shift_add, erval_shift_m]
  have hj_diff : j₂ - j₁ = 0 := by
    by_contra hpos
    let s := j₂ - j₁ - 1
    have hs_lt : s < ervalK hm a hnon v₂ := by dsimp [ervalH] at hj2; omega
    have hv1_prev : ervalPrev hm v₁ = ervalShift hm v₂ s := by
      rw [hv1_eq, show j₂ - j₁ = s + 1 by omega, erval_prev_shift_succ]
    have hge2 : 2 ≤ a (ervalPrev hm v₁) := (Finset.mem_filter.mp hv1).2
    have ha1 := (ervalK_spec hm a h1 hnon v₂).2.1 s hs_lt
    rw [hv1_prev] at hge2
    omega
  have hj_eq : j₁ = j₂ := by omega
  subst hj_eq
  simp only [Nat.sub_self, erval_shift_zero] at hv1_eq
  exact ⟨hv1_eq, rfl⟩

private lemma erval_block_injOn {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t) :
    Set.InjOn (fun p : Σ _ : Fin m, ℕ => ervalShift hm p.1 p.2)
      (((cycleValleys hm a).sigma (fun v => Finset.range (ervalH hm a hnon v))) :
        Set (Σ _ : Fin m, ℕ)) := by
  rintro ⟨v₁, j₁⟩ hp1 ⟨v₂, j₂⟩ hp2 heq
  rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp1) with ⟨hv1, hj1⟩
  rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp2) with ⟨hv2, hj2⟩
  rw [Finset.mem_range] at hj1 hj2
  rcases le_total j₁ j₂ with hle | hle
  · obtain ⟨rfl, rfl⟩ := erval_block_inj_le hm a h1 hnon hv1 hj1 hj2 hle heq
    rfl
  · obtain ⟨hv_eq, hj_eq⟩ := erval_block_inj_le hm a h1 hnon hv2 hj2 hj1 hle heq.symm
    subst hv_eq; subst hj_eq; rfl

private lemma erval_block_surj {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t) :
    ∀ t : Fin m, ∃ p ∈ (cycleValleys hm a).sigma (fun v => Finset.range (ervalH hm a hnon v)),
      ervalShift hm p.1 p.2 = t := by
  have hne : (cycleValleys hm a).Nonempty := by
    rcases hnon with ⟨tp, htp⟩
    exact ⟨ervalNext hm tp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change 2 ≤ a (ervalPrev hm (ervalNext hm tp)); rw [erval_prev_next]; exact htp⟩⟩
  rcases hne with ⟨v₀, hv0⟩
  intro t
  have hind : ∀ s : ℕ, ∀ v ∈ cycleValleys hm a, ervalShift hm v s = t →
      ∃ p ∈ (cycleValleys hm a).sigma (fun v => Finset.range (ervalH hm a hnon v)),
        ervalShift hm p.1 p.2 = t := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro v hv heq
      by_cases hlt : s < ervalH hm a hnon v
      · exact ⟨⟨v, s⟩, Finset.mem_sigma.mpr ⟨hv, Finset.mem_range.mpr hlt⟩, heq⟩
      · have hnext_mem := erval_nextV_mem_valleys hm a h1 hnon v
        have hh1 : 1 ≤ ervalH hm a hnon v := by dsimp [ervalH]; omega
        have hs_lt : s - ervalH hm a hnon v < s := by omega
        have heq_next : ervalShift hm (ervalNextV hm a hnon v) (s - ervalH hm a hnon v) = t := by
          dsimp [ervalNextV]
          rw [erval_shift_add, Nat.add_sub_cancel' (by omega)]
          exact heq
        exact ih (s - ervalH hm a hnon v) hs_lt (ervalNextV hm a hnon v) hnext_mem heq_next
  rcases erval_shift_sub hm v₀ t with ⟨s, _, hs⟩
  exact hind s v₀ hv0 hs

private lemma erval_nextV_injOn {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (h1 : ∀ t : Fin m, 1 ≤ a t) (hnon : ∃ t : Fin m, 2 ≤ a t) :
    Set.InjOn (ervalNextV hm a hnon) (cycleValleys hm a : Set (Fin m)) := by
  intro v₁ hv1 v₂ hv2 heq
  have hprev := congrArg (ervalPrev hm) heq
  dsimp [ervalNextV, ervalH] at hprev
  rw [erval_prev_shift_succ, erval_prev_shift_succ] at hprev
  have hk1 : ervalK hm a hnon v₁ < ervalH hm a hnon v₁ := by dsimp [ervalH]; omega
  have hk2 : ervalK hm a hnon v₂ < ervalH hm a hnon v₂ := by dsimp [ervalH]; omega
  have hp1 : (⟨v₁, ervalK hm a hnon v₁⟩ : Σ _ : Fin m, ℕ) ∈
      (cycleValleys hm a).sigma (fun v => Finset.range (ervalH hm a hnon v)) :=
    Finset.mem_sigma.mpr ⟨Finset.mem_coe.mp hv1, Finset.mem_range.mpr hk1⟩
  have hp2 : (⟨v₂, ervalK hm a hnon v₂⟩ : Σ _ : Fin m, ℕ) ∈
      (cycleValleys hm a).sigma (fun v => Finset.range (ervalH hm a hnon v)) :=
    Finset.mem_sigma.mpr ⟨Finset.mem_coe.mp hv2, Finset.mem_range.mpr hk2⟩
  have heq_p := erval_block_injOn hm a h1 hnon hp1 hp2 hprev
  exact congrArg Sigma.fst heq_p

/-- **Exact `r`-Valley Product Identity, `2^m` Floor, & Sharpened Log Bound (`Track 39C`):**
On any scale-matched primitive affine `3x + c` cycle (`∀ t, c < x t`), sums over the
`r = (cycleValleys hm a).card` valley blocks yield `∑ h_v = m`, `∑ (h_v + d_v) = P`,
`2^m ≤ ∏_{v ∈ V} (x_v + c)`, the exact real product identity
`2^P * ∏ (x_v + c) = 3^m * ∏ (x_v + c) * ∏ (1 + c*(2^d_v - 1)/(3^h_v * u_v))`, the exact
log identity `δ = ∑ log(1 + c*(2^d_v - 1)/(3^h_v * u_v))`, and the strict sharpened bound
`δ < ∑ (c / x_{next(v)}) * (1 - 2^(-d_v))`. -/
theorem primitive_r_valley_exact_product_identity_and_two_pow_m_floor
    {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, (h v + d v) = P) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧
        2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
        2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1)) ∧
      2 ^ m ≤ ∏ v ∈ V, (x v + c) ∧
      ((2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ) =
        (3 : ℝ) ^ m * (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
      δ = ∑ v ∈ V, Real.log (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) ∧
      δ < ∑ v ∈ V, ((c : ℝ) / (x (nextV v) : ℝ)) * (1 - (2 : ℝ) ^ (-(d v : ℤ))) := by
  rcases hp with ⟨hc, hcodd, _, hm, _, hprops, hstep⟩
  have h1a : ∀ t : Fin m, 1 ≤ a t := fun t => (hprops t).1
  have hx1 : ∀ t : Fin m, 1 ≤ x t := fun t => by have := hgt t; omega
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨hx1 t, h1a t⟩
  have hm_lt_P := ((affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a hc hxa
    (fun t => by simpa [ervalNext, ervalShift] using hstep t)).2.1 hgt).2.2.1
  have hnon : ∃ t : Fin m, 2 ≤ a t := by
    by_contra hnone
    push Not at hnone
    have hP_le : (∑ t : Fin m, a t) ≤ m := calc
      (∑ t : Fin m, a t) ≤ ∑ _t : Fin m, 1 := Finset.sum_le_sum fun t _ => by have := hnone t; omega
      _ = m := by simp
    omega
  let V := cycleValleys hm a
  let P := ∑ t : Fin m, a t
  let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  let h := ervalH hm a hnon
  let d := ervalD hm a hnon
  let u : Fin m → ℕ := fun v => (x v + c) / 2 ^ h v
  let nextV := ervalNextV hm a hnon
  have hbij_nextV : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) := by
    have hmaps : Set.MapsTo nextV (V : Set (Fin m)) (V : Set (Fin m)) := fun v _ =>
      erval_nextV_mem_valleys hm a h1a hnon v
    have hinj := erval_nextV_injOn hm a h1a hnon
    have hcard_eq : (V.image nextV).card = V.card := Finset.card_image_of_injOn hinj
    have hsub : V.image nextV ⊆ V := fun _ hy => by
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact hmaps hv
    have himg_eq : V.image nextV = V := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    refine ⟨hmaps, hinj, ?_⟩
    intro y hy
    have hy' : y ∈ V.image nextV := himg_eq.symm ▸ hy
    rcases Finset.mem_image.mp hy' with ⟨v, hv, hveq⟩
    exact ⟨v, hv, hveq⟩
  let B := V.sigma (fun v => Finset.range (h v))
  have hsum_h : ∑ v ∈ V, h v = m := by
    have hcard_B : B.card = m := by
      have himg : B.image (fun p => ervalShift hm p.1 p.2) = Finset.univ := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, iff_true]
        exact erval_block_surj hm a h1a hnon t
      calc B.card = (B.image (fun p => ervalShift hm p.1 p.2)).card :=
            (Finset.card_image_of_injOn (erval_block_injOn hm a h1a hnon)).symm
        _ = (Finset.univ : Finset (Fin m)).card := by rw [himg]
        _ = m := Finset.card_fin m
    rw [Finset.card_sigma] at hcard_B
    simpa only [Finset.card_range] using hcard_B
  have hsum_hd : ∑ v ∈ V, (h v + d v) = P := by
    have hP_B : ∑ p ∈ B, a (ervalShift hm p.1 p.2) = P := by
      have himg : B.image (fun p => ervalShift hm p.1 p.2) = Finset.univ := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, iff_true]
        exact erval_block_surj hm a h1a hnon t
      have h1 : ∑ p ∈ B, a (ervalShift hm p.1 p.2) =
          ∑ t ∈ B.image (fun p => ervalShift hm p.1 p.2), a t := by
        rw [Finset.sum_image (fun p hp q hq heq => erval_block_injOn hm a h1a hnon hp hq heq)]
      rw [himg] at h1
      exact h1
    rw [← hP_B, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hk_spec := ervalK_spec hm a h1a hnon v
    dsimp [h, d, ervalH, ervalD]
    rw [Finset.sum_range_succ]
    have hsum1 : ∑ j ∈ Finset.range (ervalK hm a hnon v), a (ervalShift hm v j) =
        ervalK hm a hnon v := by
      calc ∑ j ∈ Finset.range (ervalK hm a hnon v), a (ervalShift hm v j)
          = ∑ _j ∈ Finset.range (ervalK hm a hnon v), 1 :=
            Finset.sum_congr rfl fun j hj => hk_spec.2.1 j (Finset.mem_range.mp hj)
        _ = ervalK hm a hnon v := by simp
    rw [hsum1]
    have hk_ge2 := hk_spec.2.2
    omega
  have hv_spec : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧
      2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
      2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1) := by
    intro v _
    have hk_spec := ervalK_spec hm a h1a hnon v
    have hr := rising_run_valley_two_pow_succ_divisibility hm x a hc hcodd
      (fun t => (hprops t).2.1) (fun t => by simpa [ervalNext, ervalShift] using hstep t)
      v (ervalK hm a hnon v) hk_spec.2.1 hk_spec.2.2
    have hnxt_eq : nextV v = ervalNext hm (ervalShift hm v (ervalK hm a hnon v)) := by
      dsimp [nextV, ervalNextV, ervalH, ervalNext]
      rw [erval_shift_add]
    rw [hnxt_eq]
    refine ⟨by dsimp [h, ervalH]; omega, hr.2.2.2.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2⟩
  have h2m_floor : 2 ^ m ≤ ∏ v ∈ V, (x v + c) := by
    calc 2 ^ m = 2 ^ (∑ v ∈ V, h v) := by rw [hsum_h]
      _ = ∏ v ∈ V, 2 ^ h v := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ v ∈ V, (2 ^ h v * u v) := Finset.prod_le_prod fun v hv =>
            Nat.le_mul_of_pos_right _ (hv_spec v hv).2.2.1
      _ = ∏ v ∈ V, (x v + c) := Finset.prod_congr rfl fun v hv => (hv_spec v hv).2.2.2.2.1.symm
  have hstepR : ∀ v ∈ V, (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ) =
      (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
        (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    intro v hv
    have hs := hv_spec v hv
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    have h3_ne : (3 : ℝ) ^ h v ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1d : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
    have hceqN : 2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1) := hs.2.2.2.2.2.2
    have hceqR : (2 : ℝ) ^ d v * ((x (nextV v) + c : ℕ) : ℝ) =
        (3 : ℝ) ^ h v * (u v : ℝ) + (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hceqN
      push_cast [Nat.cast_sub h1d] at hcast
      rw [Nat.cast_add]
      exact hcast
    have hxvcR : ((x v + c : ℕ) : ℝ) = (2 : ℝ) ^ h v * (u v : ℝ) := by
      exact_mod_cast hs.2.2.2.2.1
    calc (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ)
        = (2 : ℝ) ^ h v * ((2 : ℝ) ^ d v * ((x (nextV v) + c : ℕ) : ℝ)) := by
            rw [pow_add]; ring
      _ = (2 : ℝ) ^ h v * ((3 : ℝ) ^ h v * (u v : ℝ) + (c : ℝ) * ((2 : ℝ) ^ d v - 1)) := by
            rw [hceqR]
      _ = (3 : ℝ) ^ h v * ((2 : ℝ) ^ h v * (u v : ℝ)) *
            (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
            field_simp [h3_ne, hu_pos.ne']
      _ = (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
            (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
            rw [← hxvcR]
  have hprod_nextV : ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) = ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
    Finset.prod_bij (fun v _ => nextV v) (fun _ hv => hbij_nextV.1 hv)
      (fun v₁ hv1 v₂ hv2 heq => hbij_nextV.2.1 hv1 hv2 heq)
      (fun y hy => by rcases hbij_nextV.2.2 hy with ⟨v, hv, hveq⟩; exact ⟨v, hv, hveq⟩)
      (fun _ _ => rfl)
  have hprodR : (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ) =
      (3 : ℝ) ^ m * (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
        ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    calc (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)
        = (2 : ℝ) ^ (∑ v ∈ V, (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
            rw [hsum_hd, hprod_nextV]
      _ = (∏ v ∈ V, (2 : ℝ) ^ (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ v ∈ V, ((2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ)) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
            (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) :=
            Finset.prod_congr rfl hstepR
      _ = (∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ))) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
            rw [Finset.prod_mul_distrib]
      _ = (3 : ℝ) ^ m * (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
  have hprod_x_pos : 0 < ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
    Finset.prod_pos fun v _ => by exact_mod_cast (by omega : 1 ≤ x v + c)
  have hratio_eq : (2 : ℝ) ^ P = (3 : ℝ) ^ m *
      ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    have hmul := hprodR
    rw [mul_comm ((3 : ℝ) ^ m), mul_assoc] at hmul
    have hcanc : (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) * (2 : ℝ) ^ P =
        (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
          ((3 : ℝ) ^ m * ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) := by
      linarith only [hmul]
    exact mul_left_cancel₀ hprod_x_pos.ne' hcanc
  have hfac_pos : ∀ v ∈ V, 0 < 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) := by
    intro v hv
    have hs := hv_spec v hv
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      have : 2 ≤ 2 ^ d v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs.2.1)
      exact_mod_cast this
    have h2d_sub : 0 < (2 : ℝ) ^ d v - 1 := by linarith
    positivity
  have hδ_log : δ = ∑ v ∈ V, Real.log (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    have hlog := congrArg Real.log hratio_eq
    rw [Real.log_pow, Real.log_mul (pow_ne_zero m (by norm_num))
      (Finset.prod_pos hfac_pos).ne', Real.log_pow,
      Real.log_prod (fun v hv => (hfac_pos v hv).ne')] at hlog
    dsimp [δ]
    linarith
  have hneV : V.Nonempty := by
    rcases hnon with ⟨tp, htp⟩
    exact ⟨ervalNext hm tp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change 2 ≤ a (ervalPrev hm (ervalNext hm tp)); rw [erval_prev_next]; exact htp⟩⟩
  have hδ_sharp : δ < ∑ v ∈ V, ((c : ℝ) / (x (nextV v) : ℝ)) * (1 - (2 : ℝ) ^ (-(d v : ℤ))) := by
    rw [hδ_log]
    refine Finset.sum_lt_sum_of_nonempty hneV fun v hv => ?_
    have hs := hv_spec v hv
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    have hxnext_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast hx1 (nextV v)
    have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      have : 2 ≤ 2 ^ d v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs.2.1)
      exact_mod_cast this
    have h2d_sub : 0 < (2 : ℝ) ^ d v - 1 := by linarith
    let z := (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))
    have hz_pos : 0 < z := by dsimp [z]; positivity
    have hlog_lt : Real.log (1 + z) < z := by
      have hexp : 1 + z < Real.exp z := by linarith [Real.add_one_lt_exp hz_pos.ne']
      exact (Real.log_lt_iff_lt_exp (by linarith)).mpr hexp
    have hden_lt : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have hN : 2 ^ d v * x (nextV v) < 3 ^ h v * u v := by
        have := hs.2.2.2.2.2.1
        omega
      exact_mod_cast hN
    have hz_lt_rhs : z < ((c : ℝ) / (x (nextV v) : ℝ)) * (1 - (2 : ℝ) ^ (-(d v : ℤ))) := by
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d v := by positivity
      have hnum_pos : 0 < (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by positivity
      have hfrac_lt : z < (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) :=
        div_lt_div_of_pos_left hnum_pos (by positivity) hden_lt
      have hrhs_eq : (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) =
          ((c : ℝ) / (x (nextV v) : ℝ)) * (1 - (2 : ℝ) ^ (-(d v : ℤ))) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [hxnext_pos.ne', h2d_pos.ne']
      exact hfrac_lt.trans_eq hrhs_eq
    exact hlog_lt.trans hz_lt_rhs
  exact ⟨h, d, u, nextV, hbij_nextV, hsum_h, hsum_hd, hv_spec, h2m_floor, hprodR, hδ_log, hδ_sharp⟩

/-! ## 3. Unconditional `c = 1` `1`-Circuit Effective Finiteness & `Foil F2` Contrast -/

private lemma erval_pow10_le_two_pow : ∀ n : ℕ, 60 ≤ n → n ^ 10 ≤ 2 ^ n
  | n, hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          have hstep : (k + 1) ^ 10 ≤ 2 * k ^ 10 := by
            have hlin : 60 * (k + 1) ≤ 61 * k := by omega
            have hpow : (60 * (k + 1)) ^ 10 ≤ (61 * k) ^ 10 := Nat.pow_le_pow_left hlin 10
            have h61 : 61 ^ 10 ≤ 2 * 60 ^ 10 := by norm_num
            have hmul : 60 ^ 10 * (k + 1) ^ 10 ≤ 60 ^ 10 * (2 * k ^ 10) := calc
              60 ^ 10 * (k + 1) ^ 10 = (60 * (k + 1)) ^ 10 := by rw [mul_pow]
              _ ≤ (61 * k) ^ 10 := hpow
              _ = 61 ^ 10 * k ^ 10 := by rw [mul_pow]
              _ ≤ (2 * 60 ^ 10) * k ^ 10 := Nat.mul_le_mul_right _ h61
              _ = 60 ^ 10 * (2 * k ^ 10) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
          calc (k + 1) ^ 10 ≤ 2 * k ^ 10 := hstep
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Unconditional `1`-Circuit Effective Finiteness & `Foil F2` Witness Contrast (`Track 39C`):**
Every scale-matched primitive `1`-circuit of `3x + 1` satisfies `m < M₀` unconditionally via
`2^m ≤ x_min + 1` paired with unconditional `κ = 9` (`x_min ≤ C₉ * (2m)^9`), whereas `Foil F2`
(`3x + 5`) admits an explicit scale-matched `1`-circuit (`[19, 31, 49]`, `a = [1, 1, 3]`). -/
theorem collatz_one_circuit_effective_finiteness_and_f2_contrast :
    (∃ M₀ : ℕ, ∀ m : ℕ, (hm : 1 ≤ m) → ∀ x a : Fin m → ℕ,
      IsPrimitiveAffineSyracuseCycle 1 m x a → (∀ t : Fin m, 1 < x t) →
      (cycleValleys hm a).card = 1 → m < M₀) ∧
    (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
      (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧
      (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1) := by
  have h1c : ∃ M₀ : ℕ, ∀ m : ℕ, (hm : 1 ≤ m) → ∀ x a : Fin m → ℕ,
      IsPrimitiveAffineSyracuseCycle 1 m x a → (∀ t : Fin m, 1 < x t) →
      (cycleValleys hm a).card = 1 → m < M₀ := by
    obtain ⟨C₉, hC9_pos, hkap⟩ := primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit
    let B := Nat.ceil C₉ + 1
    have hCB : C₉ ≤ (B : ℝ) := (Nat.le_ceil C₉).trans (by exact_mod_cast Nat.le_succ (Nat.ceil C₉))
    refine ⟨2 * (60 + B * 2000000) + 2, fun m hm x a hp hgt hr1 => ?_⟩
    by_contra hm_ge
    have hm_large : 2 * (60 + B * 2000000) + 2 ≤ m := Nat.le_of_not_lt hm_ge
    rcases primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt with
      ⟨_, _, _, _, _, _, _, hv_spec, h2m_floor, _, _, _⟩
    rcases Finset.card_eq_one.mp hr1 with ⟨v₀, hv0⟩
    have hv0_mem : v₀ ∈ cycleValleys hm a := by rw [hv0]; exact Finset.mem_singleton_self v₀
    have h2m_le : 2 ^ m ≤ x v₀ + 1 := by
      have hf := h2m_floor
      rw [hv0, Finset.prod_singleton] at hf
      exact hf
    have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hp.2.2.2.2.2.1 t).1⟩
    have hstep' : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + 1 :=
      hp.2.2.2.2.2.2
    have hP_lt_2m : ∑ t : Fin m, a t < 2 * m :=
      ((affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a le_rfl hxa hstep').2.1 hgt).2.2.2.1
    have hnon : ∃ t : Fin m, 2 ≤ a t := by
      have ha_prev := (Finset.mem_filter.mp hv0_mem).2
      exact ⟨⟨(v₀.1 + m - 1) % m, Nat.mod_lt _ hm⟩, ha_prev⟩
    have hxmin_v0 : ∀ t : Fin m, x v₀ ≤ x t := fun t => by
      rcases erval_block_surj hm a (fun s => (hxa s).2) hnon t with ⟨p, hpB, hsh⟩
      rcases Finset.mem_sigma.mp hpB with ⟨hv_mem, hj_mem⟩
      rw [hv0, Finset.mem_singleton] at hv_mem
      have hk_spec := ervalK_spec hm a (fun s => (hxa s).2) hnon v₀
      have hmono : ∀ j : ℕ, j ≤ ervalK hm a hnon v₀ → x v₀ ≤ x (ervalShift hm v₀ j) := by
        intro j hj
        induction j with
        | zero => rw [erval_shift_zero]
        | succ j ihj =>
            have ih := ihj (by omega)
            have ha1 : a (ervalShift hm v₀ j) = 1 := hk_spec.2.1 j (by omega)
            have hst := hstep' (ervalShift hm v₀ j)
            rw [ha1, pow_one] at hst
            have hnext : (⟨((ervalShift hm v₀ j).1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
                ervalShift hm v₀ (j + 1) := by
              rw [← erval_shift_add]; rfl
            rw [hnext] at hst
            have hxv : 1 ≤ x (ervalShift hm v₀ j) := (hxa _).1
            omega
      rw [Finset.mem_range] at hj_mem
      have hp2_le : p.2 ≤ ervalK hm a hnon v₀ := by
        rw [hv_mem] at hj_mem
        dsimp [ervalH] at hj_mem
        omega
      rw [← hsh, hv_mem]
      exact hmono p.2 hp2_le
    have hkap_v0 := hkap x a (x v₀) hp hgt ⟨v₀, rfl⟩ hxmin_v0
    have hrc := hkap_v0.2.2.2.2.1 hr1
    let P := ∑ t : Fin m, a t
    have hxv0_pos : (0 : ℝ) < (x v₀ : ℝ) := by exact_mod_cast (hxa v₀).1
    have hxv0_ub : (x v₀ : ℝ) ≤ C₉ * (P : ℝ) ^ 9 := by
      have h1 : 1 ≤ C₉ * (P : ℝ) ^ 9 * ((1 : ℝ) / (x v₀ : ℝ)) := hrc.2
      rw [mul_div_assoc', mul_one, le_div_iff₀ hxv0_pos] at h1
      linarith
    have h2m_ub : (2 : ℝ) ^ m ≤ 1 + (B : ℝ) * (((2 * m : ℕ) : ℝ) ^ 9) := by
      have hm1 : (2 : ℝ) ^ m ≤ (x v₀ : ℝ) + 1 := by exact_mod_cast h2m_le
      have hP_le : (P : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hP_lt_2m.le
      have hP9 : C₉ * (P : ℝ) ^ 9 ≤ (B : ℝ) * (((2 * m : ℕ) : ℝ) ^ 9) :=
        mul_le_mul hCB (pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le 9) (by positivity) (by positivity)
      linarith
    let k := m / 2
    have hk60 : 60 ≤ k := by dsimp [k]; omega
    have hk_pow10 : k ^ 10 ≤ 2 ^ k := erval_pow10_le_two_pow k hk60
    have hk_self : k < 2 ^ k := Nat.lt_two_pow_self
    have h2m_5k : 2 * m ≤ 5 * k := by dsimp [k]; omega
    have h1B_le_k : 1 + B * 5 ^ 9 ≤ k := by
      have h59 : 5 ^ 9 ≤ 2000000 := by norm_num
      have hm2 : 60 + B * 2000000 ≤ k := by dsimp [k]; omega
      nlinarith only [hm2, h59]
    have hnat_lt : 1 + B * (2 * m) ^ 9 < 2 ^ m := calc
      1 + B * (2 * m) ^ 9 ≤ 1 + B * (5 * k) ^ 9 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h2m_5k 9)) 1
      _ = 1 + (B * 5 ^ 9) * k ^ 9 := by rw [mul_pow]; ring
      _ ≤ (1 + B * 5 ^ 9) * k ^ 9 := by
          have hk9_pos : 1 ≤ k ^ 9 := Nat.one_le_pow 9 k (by omega)
          nlinarith only [hk9_pos]
      _ ≤ k * k ^ 9 := Nat.mul_le_mul_right (k ^ 9) h1B_le_k
      _ = k ^ 10 := by rw [show k ^ 10 = k * k ^ 9 by ring]
      _ < 2 ^ k * 2 ^ k := by
          have hk1 : 1 ≤ k ^ 10 := Nat.one_le_pow 10 k (by omega)
          have h2k_gt1 : 1 < 2 ^ k := by omega
          calc k ^ 10 ≤ 2 ^ k := hk_pow10
            _ < 2 ^ k * 2 ^ k := by nlinarith only [h2k_gt1, show 1 ≤ 2 ^ k from by omega]
      _ = 2 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by ring]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
    have hreal_lt : 1 + (B : ℝ) * (((2 * m : ℕ) : ℝ) ^ 9) < (2 : ℝ) ^ m := by exact_mod_cast hnat_lt
    linarith
  refine ⟨h1c, ?_⟩
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · decide

end CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

-- APAF Bioinformatics | ExactRValleyProductIdentityAndOneCircuitFinitenessCore.lean | Approved | 2026-12-13
