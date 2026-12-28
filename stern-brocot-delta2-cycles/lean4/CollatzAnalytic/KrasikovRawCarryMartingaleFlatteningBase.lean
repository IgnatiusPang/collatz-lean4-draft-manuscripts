/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Tactic

/-!
# Raw-Carry Martingale KL/TV/`L^q` Flattening Base (`SB #722` Base)

Pure-`Finset`/`Real`, zero-`MeasureTheory` foundations for unconditional raw-carry martingale
flattening (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy hub imports):

1. **Exact conditional `KL` chain rule & nonnegativity** (`raw_carry_kl_chain_rule_and_nonneg`).
2. **Exact elementary Pinsker inequality on `Unif_d`, `TV` identity, & `L^q` martingale-difference
   identity** (`pinsker_unif_sq_le_half_kl`, `raw_carry_tv_pinsker_and_lq_diff_identity`).
3. **Elementary `2`-uniform convexity scalar inequality on `[-1, 1]` and full martingale `L^q`
   increment bound for `1 < q ≤ 2`** (`two_uniform_convexity_scalar`,
   `martingale_lq_two_uniform_convexity_inc`).
4. **`C_0`-free Minkowski-Jensen bound** (`raw_carry_minkowski_jensen_c0_free`).
5. **Hölder bridge uniform-in-`b` bound and exponential Markov tail bound**
   (`raw_carry_holder_bridge_unif_b`, `raw_carry_gamma_markov_tail`).
-/

namespace CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase

noncomputable section

open scoped BigOperators Classical
open Real Filter Topology

/-! ## 1. Definitions & Elementary Helpers -/

/-- Exact raw density carry `μ_x(c) = H_{b+d}(x, c) / (|γ| * H_b(x))`. -/
def rawCarry {κ γ : Type*} [Fintype γ] (Hb : κ → ℝ) (Hbd : κ × γ → ℝ) (x : κ) (c : γ) : ℝ :=
  Hbd (x, c) / ((Fintype.card γ : ℝ) * Hb x)

/-- Conditional KL divergence `KL(μ || Unif_γ) = ∑ c, μ(c) * log(|γ| * μ(c))`. -/
def condKL {γ : Type*} [Fintype γ] (μ : γ → ℝ) : ℝ :=
  ∑ c : γ, μ c * Real.log ((Fintype.card γ : ℝ) * μ c)

/-- Haar KL divergence `KL(ν || Haar) = (∑ u, H(u) * log (H(u))) / |α|`. -/
def haarKL {α : Type*} [Fintype α] (H : α → ℝ) : ℝ :=
  (∑ u : α, H u * Real.log (H u)) / (Fintype.card α : ℝ)

/-- Total variation distance `TV(μ, Unif_γ) = (1 / 2) * ∑ c, |μ(c) - |γ|⁻¹|`. -/
def condTV {γ : Type*} [Fintype γ] (μ : γ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : γ, |μ c - ((Fintype.card γ : ℝ))⁻¹|

/-- Normalised Rényi-`q` energy `Z_q(μ) = |γ|^(q - 1) * ∑ c, μ(c)^q`. -/
def condRenyiZ {γ : Type*} [Fintype γ] (q : ℝ) (μ : γ → ℝ) : ℝ :=
  (Fintype.card γ : ℝ) ^ (q - 1) * ∑ c : γ, (μ c) ^ q

/-- Centred `L^q` fluctuation `W_q(μ) = |γ|^(q - 1) * ∑ c, |μ(c) - |γ|⁻¹|^q`. -/
def condDiffW {γ : Type*} [Fintype γ] (q : ℝ) (μ : γ → ℝ) : ℝ :=
  (Fintype.card γ : ℝ) ^ (q - 1) * ∑ c : γ, |μ c - ((Fintype.card γ : ℝ))⁻¹| ^ q

/-- Normalised Rényi-`q` entropy deficit `γ_μ(q) = log Z_q(μ) / ((q - 1) * d * log p)`. -/
def condGamma {γ : Type*} [Fintype γ] (p d : ℕ) (q : ℝ) (μ : γ → ℝ) : ℝ :=
  Real.log (condRenyiZ q μ) / ((q - 1) * (d : ℝ) * Real.log (p : ℝ))

/-- Mean `q`-th absolute power `E_Haar[|H|^q]`. -/
def lpMean {α : Type*} [Fintype α] (q : ℝ) (H : α → ℝ) : ℝ :=
  (∑ u : α, |H u| ^ q) / (Fintype.card α : ℝ)

/-- `L^q(Haar)` norm `(E_Haar[|H|^q])^(1 / q)`. -/
def lpNorm {α : Type*} [Fintype α] (q : ℝ) (H : α → ℝ) : ℝ :=
  (lpMean q H) ^ (1 / q)

/-- Expectation under `ν_b = H_b dHaar`: `(∑ x, H_b(x) * f(x)) / |κ|`. -/
def nuExpect {κ : Type*} [Fintype κ] (Hb : κ → ℝ) (f : κ → ℝ) : ℝ :=
  (∑ x : κ, Hb x * f x) / (Fintype.card κ : ℝ)

lemma rawCarry_pos {κ γ : Type*} [Fintype γ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (x : κ) (c : γ) : 0 < rawCarry Hb Hbd x c :=
  div_pos (hHbd (x, c)) (mul_pos (by exact_mod_cast Fintype.card_pos (α := γ)) (hHb x))

lemma rawCarry_sum_eq_one {κ γ : Type*} [Fintype γ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} (hHb : ∀ x, 0 < Hb x)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) (x : κ) :
    ∑ c : γ, rawCarry Hb Hbd x c = 1 := by
  have hcard : (Fintype.card γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := γ)
  unfold rawCarry; rw [← Finset.sum_div]
  have hs := hmart x; field_simp [hcard, (hHb x).ne'] at hs ⊢; linarith

lemma card_mul_rawCarry {κ γ : Type*} [Fintype γ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} (hHb : ∀ x, 0 < Hb x) (x : κ) (c : γ) :
    (Fintype.card γ : ℝ) * rawCarry Hb Hbd x c = Hbd (x, c) / Hb x := by
  have hcard : (Fintype.card γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := γ)
  unfold rawCarry; field_simp [hcard, (hHb x).ne']

lemma lpMean_nonneg {α : Type*} [Fintype α] (q : ℝ) (H : α → ℝ) : 0 ≤ lpMean q H :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) (Nat.cast_nonneg _)

lemma lpNorm_nonneg {α : Type*} [Fintype α] (q : ℝ) (H : α → ℝ) : 0 ≤ lpNorm q H :=
  Real.rpow_nonneg (lpMean_nonneg q H) _

lemma lpMean_eq_sum_rpow {α : Type*} [Fintype α] (q : ℝ) {H : α → ℝ} (hH : ∀ u, 0 ≤ H u) :
    lpMean q H = (∑ u : α, (H u) ^ q) / (Fintype.card α : ℝ) := by
  unfold lpMean; congr 1
  exact Finset.sum_congr rfl fun u _ => by rw [abs_of_nonneg (hH u)]

lemma lpNorm_rpow_eq_lpMean {α : Type*} [Fintype α] {q : ℝ} (hq : 0 < q) (H : α → ℝ) :
    (lpNorm q H) ^ q = lpMean q H := by
  unfold lpNorm
  rw [← Real.rpow_mul (lpMean_nonneg q H), one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Shared helper: `f ≥ 0` on an open interval `I` whenever `f(x₀) = 0`, `f'(x₀) = 0`,
and `f'` is monotone on `I`. -/
private lemma nonneg_of_deriv_mono_at {I : Set ℝ} {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hI : Convex ℝ I) (hx₀ : x₀ ∈ I) (hf₀ : f x₀ = 0) (hf'₀ : f' x₀ = 0)
    (hd : ∀ x ∈ I, HasDerivAt f (f' x) x) (hmono : MonotoneOn f' I) :
    ∀ x ∈ I, 0 ≤ f x := by
  intro x hx
  rcases le_or_gt x x₀ with hle | hgt
  · have hanti : AntitoneOn f (I ∩ Set.Iic x₀) :=
      antitoneOn_of_deriv_nonpos (hI.inter (convex_Iic x₀))
        (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hd t ht'.1).deriv, ← hf'₀]; exact hmono ht'.1 hx₀ ht'.2)
    rw [← hf₀]; exact hanti ⟨hx, hle⟩ ⟨hx₀, Set.mem_Iic.mpr le_rfl⟩ hle
  · have hmon : MonotoneOn f (I ∩ Set.Ici x₀) :=
      monotoneOn_of_deriv_nonneg (hI.inter (convex_Ici x₀))
        (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hd t ht'.1).deriv, ← hf'₀]; exact hmono hx₀ ht'.1 ht'.2)
    rw [← hf₀]; exact hmon ⟨hx₀, Set.mem_Ici.mpr le_rfl⟩ ⟨hx, hgt.le⟩ hgt.le

private lemma hasDerivAt_const_add_rpow {p s : ℝ} (hp : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ p) (p * (1 + s) ^ (p - 1)) s := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s :=
    ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
  exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hp.ne')).comp s hlin).congr_deriv (mul_one _)

private lemma hasDerivAt_const_sub_rpow {p s : ℝ} (hp : 0 < 1 - s) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ p) (-p * (1 - s) ^ (p - 1)) s := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
  exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hp.ne')).comp s hlin).congr_deriv (by ring)

private lemma condRenyiZ_pos {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} {q : ℝ} (hμ : ∀ c, 0 < μ c) : 0 < condRenyiZ q μ :=
  mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := γ)) _)
    (Finset.sum_pos (fun c _ => Real.rpow_pos_of_pos (hμ c) q) Finset.univ_nonempty)

/-! ## 2. Exact Conditional `KL` Chain Rule & Nonnegativity -/

/-- Nonnegativity of `KL(μ || Unif_γ)` for any strictly positive probability vector `μ`. -/
theorem condKL_nonneg {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ_pos : ∀ c, 0 < μ c) (hμ_sum : ∑ c : γ, μ c = 1) : 0 ≤ condKL μ := by
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hpt : ∀ c : γ, μ c - (Fintype.card γ : ℝ)⁻¹ ≤
      μ c * Real.log ((Fintype.card γ : ℝ) * μ c) := fun c => by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hg (hμ_pos c)))
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hμ_pos c).le
    have hsimp : μ c * (((Fintype.card γ : ℝ) * μ c)⁻¹ - 1) =
        (Fintype.card γ : ℝ)⁻¹ - μ c := by field_simp [hg.ne', (hμ_pos c).ne']
    linarith
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
  have hlhs : ∑ c : γ, (μ c - (Fintype.card γ : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hμ_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hg.ne', sub_self]
  unfold condKL; linarith [hlhs, hsum]

/-- **Exact conditional `KL` chain rule and nonnegativity.** -/
theorem raw_carry_kl_chain_rule_and_nonneg {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ}
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    nuExpect Hb (fun x => condKL (rawCarry Hb Hbd x)) = haarKL Hbd - haarKL Hb ∧
    0 ≤ nuExpect Hb (fun x => condKL (rawCarry Hb Hbd x)) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  refine ⟨?_, div_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hHb x).le (condKL_nonneg (rawCarry_pos hHb hHbd x) (rawCarry_sum_eq_one hHb hmart x))) hk.le⟩
  unfold nuExpect haarKL condKL
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  have hinner : ∀ x : κ,
      (∑ c : γ, Hbd (x, c) * Real.log (Hbd (x, c))) / (Fintype.card γ : ℝ) =
        Hb x * (∑ c : γ, rawCarry Hb Hbd x c *
          Real.log ((Fintype.card γ : ℝ) * rawCarry Hb Hbd x c)) +
        Hb x * Real.log (Hb x) := fun x => by
    have hterm : ∀ c : γ, Hbd (x, c) * Real.log (Hbd (x, c)) =
        (Fintype.card γ : ℝ) * Hb x *
          (rawCarry Hb Hbd x c * Real.log ((Fintype.card γ : ℝ) * rawCarry Hb Hbd x c)) +
        (Fintype.card γ : ℝ) * (rawCarry Hb Hbd x c * (Hb x * Real.log (Hb x))) := fun c => by
      have hEq : Hbd (x, c) = (Fintype.card γ : ℝ) * rawCarry Hb Hbd x c * Hb x := by
        rw [card_mul_rawCarry hHb x c, div_mul_cancel₀ _ (hHb x).ne']
      rw [hEq, Real.log_mul (mul_pos hg (rawCarry_pos hHb hHbd x c)).ne' (hHb x).ne']; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      rawCarry_sum_eq_one hHb hmart x, one_mul]
    field_simp [hg.ne']
  have hsum_eq : (∑ x : κ, ∑ c : γ, Hbd (x, c) * Real.log (Hbd (x, c))) / (Fintype.card γ : ℝ) =
      (∑ x : κ, Hb x * ∑ c : γ, rawCarry Hb Hbd x c *
        Real.log ((Fintype.card γ : ℝ) * rawCarry Hb Hbd x c)) +
      ∑ x : κ, Hb x * Real.log (Hb x) := by
    rw [Finset.sum_div]; simp_rw [hinner]; exact Finset.sum_add_distrib
  rw [show (∑ x : κ, ∑ c : γ, Hbd (x, c) * Real.log (Hbd (x, c))) /
        ((Fintype.card κ : ℝ) * (Fintype.card γ : ℝ)) =
      ((∑ x : κ, ∑ c : γ, Hbd (x, c) * Real.log (Hbd (x, c))) / (Fintype.card γ : ℝ)) /
        (Fintype.card κ : ℝ) by field_simp [hk.ne', hg.ne'], hsum_eq, add_div]; ring

/-! ## 3. Elementary Pinsker Inequality, `TV` Identity, & `L^q` Difference Identity -/

/-- Exact scalar inequality underlying Pinsker on `Unif`:
`3 * (u - 1)^2 ≤ (2 * u + 4) * (u * log u - u + 1)` for all `u > 0`. -/
lemma pinsker_scalar_ineq {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * (u * Real.log u - u + 1) := by
  let h : ℝ → ℝ := fun x => (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let h1 : ℝ → ℝ := fun x => (4 * x + 4) * Real.log x - 8 * (x - 1)
  let h2 : ℝ → ℝ := fun x => 4 * Real.log x + 4 / x - 4
  have hd_h : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h1 x) x := fun x hx => by
    have hx0 : 0 < x := hx
    have hlog : HasDerivAt (fun t => t * Real.log t - t + 1) (Real.log x) x :=
      ((((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).sub (hasDerivAt_id x)).add
        (hasDerivAt_const x (1 : ℝ))).congr_deriv (by simp only [id_eq]; field_simp [hx0.ne']; ring)
    have hlin : HasDerivAt (fun t => 2 * t + 4) 2 x :=
      (((hasDerivAt_id x).const_mul (2 : ℝ)).add (hasDerivAt_const x (4 : ℝ))).congr_deriv (by ring)
    have hsq : HasDerivAt (fun t => 3 * (t - 1) ^ 2) (6 * (x - 1)) x :=
      ((((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).pow 2).const_mul (3 : ℝ)).congr_deriv
        (by norm_num; ring)
    exact ((hlin.mul hlog).sub hsq).congr_deriv (by dsimp [h1]; ring)
  have hd_h1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h1 (h2 x) x := fun x hx => by
    have hx0 : 0 < x := hx
    have hlin : HasDerivAt (fun t => 4 * t + 4) 4 x :=
      (((hasDerivAt_id x).const_mul (4 : ℝ)).add (hasDerivAt_const x (4 : ℝ))).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun t => 8 * (t - 1)) 8 x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).const_mul (8 : ℝ)
    convert (hlin.mul (Real.hasDerivAt_log hx0.ne')).sub hlin2 using 1
    dsimp [h2]; field_simp [hx0.ne']; ring
  have hd_h2 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h2 (4 * (x - 1) / x ^ 2) x := fun x hx => by
    have hx0 : 0 < x := hx
    have ht := ((Real.hasDerivAt_log hx0.ne').const_mul 4).add ((hasDerivAt_inv hx0.ne').const_mul 4)
      |>.sub (hasDerivAt_const x (4 : ℝ))
    convert ht using 1
    · ext t; dsimp [h2]; ring
    · field_simp [hx0.ne']; ring
  have hh2_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ h2 x := fun x hx => by
    have h2_one : h2 1 = 0 := by simp [h2]
    rcases le_or_gt x 1 with hx1 | hx1
    · have ha : AntitoneOn h2 (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun t ht => (hd_h2 t ht.1).continuousAt.continuousWithinAt)
          (fun t ht => (hd_h2 t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' := interior_subset ht
            rw [(hd_h2 t ht'.1).deriv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht'.2]) (sq_nonneg t))
      rw [← h2_one]; exact ha ⟨hx, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
    · have hm : MonotoneOn h2 (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun t ht => (hd_h2 t (show 0 < t by linarith [show (1 : ℝ) ≤ t from ht])).continuousAt.continuousWithinAt)
          (fun t ht => (hd_h2 t (show 0 < t by rw [interior_Ici] at ht; exact lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            have ht1 : (1 : ℝ) < t := ht
            rw [(hd_h2 t (lt_trans zero_lt_one ht1)).deriv]
            exact div_nonneg (by linarith) (sq_nonneg t))
      rw [← h2_one]; exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx1.le) hx1.le
  have hh1_mono : MonotoneOn h1 (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hd_h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd_h1 t (interior_subset ht)).deriv]; exact hh2_nn t (interior_subset ht))
  have hh_nn := nonneg_of_deriv_mono_at (convex_Ioi 0) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by simp [h]) (by simp [h1]) hd_h hh1_mono u hu
  dsimp [h] at hh_nn; linarith

/-- **Exact Pinsker inequality against `Unif_γ`** on any finite nonempty type. -/
theorem pinsker_unif_sq_le_half_kl {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ_pos : ∀ c, 0 < μ c) (hμ_sum : ∑ c : γ, μ c = 1) :
    (condTV μ) ^ 2 ≤ (1 / 2 : ℝ) * condKL μ := by
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  let u : γ → ℝ := fun c => (Fintype.card γ : ℝ) * μ c
  let w : γ → ℝ := fun c => 2 * u c + 4
  have hw_pos : ∀ c, 0 < w c := fun c => by dsimp [w, u]; linarith [mul_pos hg (hμ_pos c)]
  have hsu : ∑ c : γ, u c = (Fintype.card γ : ℝ) := by
    dsimp [u]; rw [← Finset.mul_sum, hμ_sum, mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c : γ => |u c - 1| / Real.sqrt (w c)) (fun c : γ => Real.sqrt (w c))
  rw [Finset.sum_congr rfl fun c _ => div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hw_pos c)).ne',
    Finset.sum_congr rfl fun c _ => show (|u c - 1| / Real.sqrt (w c)) ^ 2 = (u c - 1) ^ 2 / w c by
      rw [div_pow, sq_abs, Real.sq_sqrt (hw_pos c).le],
    Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hw_pos c).le] at hcs
  have hsw : ∑ c : γ, w c = 6 * (Fintype.card γ : ℝ) := by
    dsimp [w]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsu, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  have hkl_bd : ∑ c : γ, (u c - 1) ^ 2 / w c ≤ (1 / 3 : ℝ) * ((Fintype.card γ : ℝ) * condKL μ) := by
    calc ∑ c : γ, (u c - 1) ^ 2 / w c
        ≤ ∑ c : γ, (1 / 3 : ℝ) * (u c * Real.log (u c) - u c + 1) := Finset.sum_le_sum fun c _ => by
            rw [div_le_iff₀ (hw_pos c)]; linarith [pinsker_scalar_ineq (mul_pos hg (hμ_pos c))]
      _ = (1 / 3 : ℝ) * ((∑ c : γ, u c * Real.log (u c)) - (∑ c : γ, u c) + ∑ _c : γ, (1 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (1 / 3 : ℝ) * ((Fintype.card γ : ℝ) * condKL μ) := by
            have hskl : ∑ c : γ, u c * Real.log (u c) = (Fintype.card γ : ℝ) * condKL μ := by
              unfold condKL; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [u]; ring
            rw [hsu, show ∑ _c : γ, (1 : ℝ) = (Fintype.card γ : ℝ) by simp, hskl]; ring
  have hsq_bd : (∑ c : γ, |u c - 1|) ^ 2 ≤ 2 * (Fintype.card γ : ℝ) ^ 2 * condKL μ := by
    rw [hsw] at hcs
    calc (∑ c : γ, |u c - 1|) ^ 2
        ≤ (∑ c : γ, (u c - 1) ^ 2 / w c) * (6 * (Fintype.card γ : ℝ)) := hcs
      _ ≤ ((1 / 3 : ℝ) * ((Fintype.card γ : ℝ) * condKL μ)) * (6 * (Fintype.card γ : ℝ)) :=
          mul_le_mul_of_nonneg_right hkl_bd (by positivity)
      _ = 2 * (Fintype.card γ : ℝ) ^ 2 * condKL μ := by ring
  have htv_eq : condTV μ = (∑ c : γ, |u c - 1|) / (2 * (Fintype.card γ : ℝ)) := by
    unfold condTV
    have hpt : ∀ c : γ, |μ c - (Fintype.card γ : ℝ)⁻¹| = |u c - 1| / (Fintype.card γ : ℝ) := fun c => by
      rw [show μ c - (Fintype.card γ : ℝ)⁻¹ = (u c - 1) / (Fintype.card γ : ℝ) by
        dsimp [u]; field_simp [hg.ne'], abs_div, abs_of_pos hg]
    simp_rw [hpt]; rw [← Finset.sum_div]; ring
  rw [htv_eq, div_pow, div_le_iff₀ (by positivity)]; linarith [hsq_bd]

/-- **Exact `TV` identity, Pinsker `KL` bound, and `L^q` martingale-difference identity.** -/
theorem raw_carry_tv_pinsker_and_lq_diff_identity {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ}
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hHb_mean : (∑ x : κ, Hb x) / (Fintype.card κ : ℝ) = 1)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    nuExpect Hb (fun x => condTV (rawCarry Hb Hbd x)) =
      (1 / 2 : ℝ) * lpMean 1 (fun y => Hbd y - Hb y.1) ∧
    (nuExpect Hb (fun x => condTV (rawCarry Hb Hbd x))) ^ 2 ≤
      (1 / 2 : ℝ) * (haarKL Hbd - haarKL Hb) ∧
    (∑ x : κ, (Hb x) ^ q * condDiffW q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ) =
      lpMean q (fun y => Hbd y - Hb y.1) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hdiff_pt : ∀ (x : κ) (c : γ), |rawCarry Hb Hbd x c - (Fintype.card γ : ℝ)⁻¹| =
      |Hbd (x, c) - Hb x| / ((Fintype.card γ : ℝ) * Hb x) := fun x c => by
    rw [show rawCarry Hb Hbd x c - (Fintype.card γ : ℝ)⁻¹ =
      (Hbd (x, c) - Hb x) / ((Fintype.card γ : ℝ) * Hb x) by
      unfold rawCarry; field_simp [hg.ne', (hHb x).ne'], abs_div, abs_of_pos (mul_pos hg (hHb x))]
  refine ⟨?_, ?_, ?_⟩
  · unfold nuExpect condTV lpMean
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    have hinner : ∀ x : κ,
        Hb x * ((1 / 2 : ℝ) * ∑ c : γ, |rawCarry Hb Hbd x c - (Fintype.card γ : ℝ)⁻¹|) =
          (1 / 2 : ℝ) * ((∑ c : γ, |Hbd (x, c) - Hb x| ^ (1 : ℝ)) / (Fintype.card γ : ℝ)) := fun x => by
      simp_rw [hdiff_pt x, Real.rpow_one, ← Finset.sum_div]; field_simp [hg.ne', (hHb x).ne']
    simp_rw [hinner]; rw [← Finset.mul_sum, ← Finset.sum_div]; field_simp [hk.ne', hg.ne']
  · rw [← (raw_carry_kl_chain_rule_and_nonneg hHb hHbd hmart).1]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : κ => Real.sqrt (Hb x))
      (fun x : κ => Real.sqrt (Hb x) * condTV (rawCarry Hb Hbd x))
    rw [Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt (hHb x).le],
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hHb x).le,
      Finset.sum_congr rfl fun x _ => show (Real.sqrt (Hb x) * condTV (rawCarry Hb Hbd x)) ^ 2 =
        Hb x * (condTV (rawCarry Hb Hbd x)) ^ 2 by rw [mul_pow, Real.sq_sqrt (hHb x).le]] at hcs
    have hsum_Hb : ∑ x : κ, Hb x = (Fintype.card κ : ℝ) := by field_simp [hk.ne'] at hHb_mean; linarith
    have hsum_pt : ∑ x : κ, Hb x * (condTV (rawCarry Hb Hbd x)) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ x : κ, Hb x * condKL (rawCarry Hb Hbd x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        have hp := pinsker_unif_sq_le_half_kl (rawCarry_pos hHb hHbd x) (rawCarry_sum_eq_one hHb hmart x)
        linarith [mul_le_mul_of_nonneg_left hp (hHb x).le]
    rw [hsum_Hb] at hcs
    unfold nuExpect; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hk)]
    calc (∑ x : κ, Hb x * condTV (rawCarry Hb Hbd x)) ^ 2
        ≤ (Fintype.card κ : ℝ) * ((1 / 2 : ℝ) * ∑ x : κ, Hb x * condKL (rawCarry Hb Hbd x)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_pt hk.le)
      _ = (1 / 2 : ℝ) * ((∑ x : κ, Hb x * condKL (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ)) *
          (Fintype.card κ : ℝ) ^ 2 := by field_simp [hk.ne']
  · unfold condDiffW lpMean
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    have hinner : ∀ x : κ, (Hb x) ^ q * ((Fintype.card γ : ℝ) ^ (q - 1) *
          ∑ c : γ, |rawCarry Hb Hbd x c - (Fintype.card γ : ℝ)⁻¹| ^ q) =
        (∑ c : γ, |Hbd (x, c) - Hb x| ^ q) / (Fintype.card γ : ℝ) := fun x => by
      simp_rw [hdiff_pt x, Real.div_rpow (abs_nonneg _) (mul_pos hg (hHb x)).le,
        Real.mul_rpow hg.le (hHb x).le, ← Finset.sum_div]
      rw [Real.rpow_sub hg, Real.rpow_one]
      field_simp [hg.ne', (Real.rpow_pos_of_pos hg q).ne', (Real.rpow_pos_of_pos (hHb x) q).ne']
    simp_rw [hinner]; rw [← Finset.sum_div]; field_simp [hk.ne', hg.ne']

/-! ## 4. Elementary `2`-Uniform Convexity & Martingale `L^q` Increment Bound (`1 < q ≤ 2`) -/

/-- Elementary `2`-uniform convexity scalar inequality on `[-1, 1]` for `1 < q ≤ 2`. -/
theorem two_uniform_convexity_scalar {q t : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    q * (q - 1) * t ^ 2 / 2 ≤ ((1 + t) ^ q + (1 - t) ^ q) / 2 - 1 := by
  let g : ℝ → ℝ := fun s => ((1 + s) ^ q + (1 - s) ^ q) / 2 - 1 - q * (q - 1) * s ^ 2 / 2
  let g1 : ℝ → ℝ := fun s => q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)) / 2 - q * (q - 1) * s
  let g2 : ℝ → ℝ := fun s => q * (q - 1) * (((1 + s) ^ (q - 2) + (1 - s) ^ (q - 2)) / 2 - 1)
  have hd_g : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g1 s) s := fun s hs => by
    have hsq : HasDerivAt (fun x : ℝ => q * (q - 1) * x ^ 2 / 2) (q * (q - 1) * s) s :=
      ((((hasDerivAt_id s).pow 2).const_mul (q * (q - 1))).div_const 2).congr_deriv
        (by simp only [id_eq]; ring)
    convert (((hasDerivAt_const_add_rpow (p := q) (by linarith [hs.1])).add
      (hasDerivAt_const_sub_rpow (p := q) (by linarith [hs.2]))).div_const 2
      |>.sub (hasDerivAt_const s (1 : ℝ))).sub hsq using 1; dsimp [g1]; ring
  have hd_g1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g1 (g2 s) s := fun s hs => by
    have hlin : HasDerivAt (fun x : ℝ => q * (q - 1) * x) (q * (q - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (q * (q - 1))
    have ha := hasDerivAt_const_add_rpow (p := q - 1) (s := s) (by linarith [hs.1])
    have hb := hasDerivAt_const_sub_rpow (p := q - 1) (s := s) (by linarith [hs.2])
    rw [show q - 1 - 1 = q - 2 by ring] at ha hb
    convert (((ha.sub hb).const_mul q).div_const 2).sub hlin using 1; dsimp [g2]; ring
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u ^ (q - 2)) := by
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
      (fun u hu => (Real.continuousAt_rpow_const u (q - 2) (Or.inl (ne_of_gt hu))).continuousWithinAt)
      (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (interior_subset hu)))).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : 0 < u := interior_subset hu
        have heq : deriv (fun x : ℝ => x ^ (q - 2)) =ᶠ[𝓝 u] fun x => (q - 2) * x ^ (q - 3) := by
          filter_upwards [eventually_gt_nhds hu'] with x hx
          rw [(Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).deriv]; ring_nf
        exact ((Real.hasDerivAt_rpow_const (p := q - 3) (Or.inl hu'.ne')).const_mul (q - 2)).congr_of_eventuallyEq heq
          |>.differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : 0 < u := interior_subset hu
        have heq : deriv (fun x : ℝ => x ^ (q - 2)) =ᶠ[𝓝 u] fun x => (q - 2) * x ^ (q - 3) := by
          filter_upwards [eventually_gt_nhds hu'] with x hx
          rw [(Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).deriv]; ring_nf
        have hd2 := ((Real.hasDerivAt_rpow_const (p := q - 3) (Or.inl hu'.ne')).const_mul (q - 2)).congr_of_eventuallyEq heq |>.deriv
        change 0 ≤ deriv (deriv (fun x : ℝ => x ^ (q - 2))) u
        rw [hd2, show q - 3 - 1 = q - 4 by ring]
        calc 0 ≤ ((q - 2) * (q - 3)) * u ^ (q - 4) :=
              mul_nonneg (by nlinarith [hq1, hq2]) (Real.rpow_nonneg hu'.le _)
          _ = (q - 2) * ((q - 3) * u ^ (q - 4)) := by ring)
  have hg1_mono : MonotoneOn g1 (Set.Ioo (-1) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun s hs => (hd_g1 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd_g1 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        rw [(hd_g1 s hs').deriv]
        have hj := hconv.2 (show 0 < 1 + s by linarith [hs'.1]) (show 0 < 1 - s by linarith [hs'.2])
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hj
        change ((1 / 2 : ℝ) * (1 + s) + (1 / 2 : ℝ) * (1 - s)) ^ (q - 2) ≤
          (1 / 2 : ℝ) * (1 + s) ^ (q - 2) + (1 / 2 : ℝ) * (1 - s) ^ (q - 2) at hj
        rw [show (1 / 2 : ℝ) * (1 + s) + (1 / 2 : ℝ) * (1 - s) = 1 by ring, Real.one_rpow] at hj
        dsimp [g2]; nlinarith [hj, mul_pos (by linarith : 0 < q) (by linarith : 0 < q - 1)])
  have hg_nn_open := nonneg_of_deriv_mono_at (convex_Ioo (-1) 1) (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
    (by simp [g]) (by simp [g1]) hd_g hg1_mono
  have hg_cont : Continuous g :=
    ((((continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by linarith)).add
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith))).div_const 2
      |>.sub continuous_const).sub ((continuous_const.mul (continuous_id.pow 2)).div_const 2)
  have hmem : t ∈ closure (Set.Ioo (-1 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ⟨ht1, ht2⟩
  have hg_nn : 0 ≤ g t := (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr hg_nn_open hmem
  dsimp [g] at hg_nn; linarith

/-- **Elementary martingale `L^q` `2`-uniform convexity increment bound (`1 < q ≤ 2`).** -/
theorem martingale_lq_two_uniform_convexity_inc {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    (lpNorm q (fun y => Hbd y - Hb y.1)) ^ 2 ≤
      (4 / (q * (q - 1))) * (lpNorm q Hbd) ^ (2 - q) * (lpMean q Hbd - lpMean q Hb) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hkg : (0 : ℝ) < (Fintype.card (κ × γ) : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ × γ)
  have hq_pos : 0 < q := by linarith
  have hqq : 0 < q * (q - 1) := mul_pos hq_pos (by linarith)
  let m : κ × γ → ℝ := fun y => (Hbd y + Hb y.1) / 2
  let h : κ × γ → ℝ := fun y => (Hbd y - Hb y.1) / 2
  have hm_pos : ∀ y, 0 < m y := fun y => by dsimp [m]; linarith [hHbd y, hHb y.1]
  have hpt : ∀ y : κ × γ, q * (q - 1) / 2 * ((m y) ^ (q - 2) * (h y) ^ 2) ≤
      ((Hbd y) ^ q + (Hb y.1) ^ q) / 2 - (m y) ^ q := fun y => by
    let t := h y / m y
    have hne : Hbd y + Hb y.1 ≠ 0 := by linarith [hHbd y, hHb y.1]
    have ht1 : -1 ≤ t := by
      change -1 ≤ h y / m y; rw [le_div_iff₀ (hm_pos y)]; dsimp [h, m]; linarith [hHbd y]
    have ht2 : t ≤ 1 := by
      change h y / m y ≤ 1; rw [div_le_iff₀ (hm_pos y)]; dsimp [h, m]; linarith [hHb y.1]
    have hs := two_uniform_convexity_scalar hq1 hq2 ht1 ht2
    have h1p : (m y) ^ q * (1 + t) ^ q = (Hbd y) ^ q := by
      rw [← Real.mul_rpow (hm_pos y).le (by linarith)]
      congr 1; change m y * (1 + h y / m y) = Hbd y; dsimp [h, m]; field_simp [hne]; ring
    have h1m : (m y) ^ q * (1 - t) ^ q = (Hb y.1) ^ q := by
      rw [← Real.mul_rpow (hm_pos y).le (by linarith)]
      congr 1; change m y * (1 - h y / m y) = Hb y.1; dsimp [h, m]; field_simp [hne]; ring
    have ht2_eq : (m y) ^ q * t ^ 2 = (m y) ^ (q - 2) * (h y) ^ 2 := by
      change (m y) ^ q * (h y / m y) ^ 2 = _; rw [div_pow, Real.rpow_sub (hm_pos y), Real.rpow_two]
      field_simp [(hm_pos y).ne']
    have hmul : q * (q - 1) / 2 * ((m y) ^ q * t ^ 2) ≤
        ((m y) ^ q * (1 + t) ^ q + (m y) ^ q * (1 - t) ^ q) / 2 - (m y) ^ q := by
      linarith [mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (hm_pos y) q).le]
    rwa [ht2_eq, h1p, h1m] at hmul
  have hcond_jensen : ∀ (f : κ × γ → ℝ), (∀ y, 0 < f y) →
      (∀ x, (∑ c : γ, f (x, c)) / (Fintype.card γ : ℝ) = Hb x) → lpMean q Hb ≤ lpMean q f := by
    intro f hf hmf
    rw [lpMean_eq_sum_rpow q (fun x => (hHb x).le), lpMean_eq_sum_rpow q (fun y => (hf y).le),
      Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    have hfib : ∀ x : κ, (Hb x) ^ q ≤ (∑ c : γ, (f (x, c)) ^ q) / (Fintype.card γ : ℝ) := fun x => by
      have hj := (convexOn_rpow hq1.le).map_sum_le
        (t := Finset.univ) (w := fun _ : γ => (Fintype.card γ : ℝ)⁻¹) (p := fun c : γ => f (x, c))
        (fun _ _ => inv_nonneg.mpr hg.le)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hg.ne'])
        (fun c _ => (hf (x, c)).le)
      simp only [smul_eq_mul] at hj
      rwa [show ∑ c : γ, (Fintype.card γ : ℝ)⁻¹ * f (x, c) = Hb x by rw [← Finset.mul_sum, ← hmf x]; ring,
        show ∑ c : γ, (Fintype.card γ : ℝ)⁻¹ * (f (x, c)) ^ q =
          (∑ c : γ, (f (x, c)) ^ q) / (Fintype.card γ : ℝ) by rw [← Finset.mul_sum]; ring] at hj
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hfib x
    rw [← Finset.sum_div] at hsum
    simpa [div_div, mul_comm (Fintype.card γ : ℝ)] using div_le_div_of_nonneg_right hsum hk.le
  have hm_mart : ∀ x, (∑ c : γ, m (x, c)) / (Fintype.card γ : ℝ) = Hb x := fun x => by
    dsimp [m]; rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm := hmart x; field_simp [hg.ne'] at hm ⊢; linarith
  have hHb_le_m := hcond_jensen m hm_pos hm_mart
  have hHb_le_Hbd := hcond_jensen Hbd hHbd hmart
  have hHb_prod : lpMean q (fun y : κ × γ => Hb y.1) = lpMean q Hb := by
    unfold lpMean
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hk.ne', hg.ne']
  set E_mh : ℝ := (∑ y : κ × γ, (m y) ^ (q - 2) * (h y) ^ 2) / (Fintype.card (κ × γ) : ℝ)
  have hE_mh_nn : 0 ≤ E_mh := div_nonneg (Finset.sum_nonneg fun y _ =>
    mul_nonneg (Real.rpow_nonneg (hm_pos y).le _) (sq_nonneg _)) hkg.le
  have hstep3 : q * (q - 1) * E_mh ≤ lpMean q Hbd - lpMean q Hb := by
    have havg := div_le_div_of_nonneg_right (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y) hkg.le
    have hl : (∑ y : κ × γ, q * (q - 1) / 2 * ((m y) ^ (q - 2) * (h y) ^ 2)) / (Fintype.card (κ × γ) : ℝ) =
        q * (q - 1) / 2 * E_mh := by rw [← Finset.mul_sum]; dsimp [E_mh]; ring
    have hr : (∑ y : κ × γ, (((Hbd y) ^ q + (Hb y.1) ^ q) / 2 - (m y) ^ q)) / (Fintype.card (κ × γ) : ℝ) =
        (lpMean q Hbd + lpMean q Hb) / 2 - lpMean q m := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, sub_div, div_div,
        mul_comm (2 : ℝ), ← div_div, add_div,
        ← lpMean_eq_sum_rpow q (fun y => (hHbd y).le),
        ← lpMean_eq_sum_rpow q (fun y => (hm_pos y).le),
        ← lpMean_eq_sum_rpow q (H := fun y : κ × γ => Hb y.1) (fun y => (hHb y.1).le), hHb_prod]
    rw [hl, hr] at havg; linarith [havg, hHb_le_m]
  have hm_norm_le : lpNorm q m ≤ lpNorm q Hbd := by
    have hmink := Real.Lp_add_le Finset.univ Hbd (fun y : κ × γ => Hb y.1) hq1.le
    have hsc : ∀ f : κ × γ → ℝ, lpNorm q f =
        (∑ y : κ × γ, |f y| ^ q) ^ (1 / q) / (Fintype.card (κ × γ) : ℝ) ^ (1 / q) :=
      fun f => Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) hkg.le (1 / q)
    have hhalf : lpNorm q m = lpNorm q (fun y => Hbd y + Hb y.1) / 2 := by
      unfold lpNorm lpMean
      have hs : ∑ y : κ × γ, |m y| ^ q = (1 / 2 : ℝ) ^ q * ∑ y : κ × γ, |Hbd y + Hb y.1| ^ q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [m]; rw [show (Hbd y + Hb y.1) / 2 = (1 / 2 : ℝ) * (Hbd y + Hb y.1) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.mul_rpow (by norm_num) (abs_nonneg _)]
      rw [hs, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg (by norm_num) q)
        (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q) hkg.le),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one_div_cancel hq_pos.ne', Real.rpow_one]; ring
    have hsum_le : lpNorm q (fun y => Hbd y + Hb y.1) ≤ lpNorm q Hbd + lpNorm q Hb := by
      rw [hsc, hsc, show lpNorm q Hb = lpNorm q (fun y : κ × γ => Hb y.1) by unfold lpNorm; rw [hHb_prod],
        hsc, ← add_div]
      exact div_le_div_of_nonneg_right hmink (Real.rpow_nonneg hkg.le _)
    have hHb_nle : lpNorm q Hb ≤ lpNorm q Hbd :=
      Real.rpow_le_rpow (lpMean_nonneg q Hb) hHb_le_Hbd (by positivity)
    linarith [hhalf, hsum_le, hHb_nle]
  have hholder : (lpNorm q h) ^ 2 ≤ E_mh * (lpNorm q m) ^ (2 - q) := by
    by_cases hq_eq2 : q = 2
    · subst hq_eq2
      rw [show (lpNorm 2 h) ^ 2 = lpMean 2 h by
          simpa [Real.rpow_two] using lpNorm_rpow_eq_lpMean (by norm_num : (0 : ℝ) < 2) h,
        sub_self, Real.rpow_zero, mul_one]
      refine le_of_eq ?_
      dsimp [E_mh]; unfold lpMean; congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_two, sq_abs]
    · have hq_lt2 : q < 2 := lt_of_le_of_ne hq2 hq_eq2
      have hconj : Real.HolderConjugate (2 / q) (2 / (2 - q)) :=
        Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hq_pos]; linarith,
          by field_simp [hq_pos.ne', (sub_pos.mpr hq_lt2).ne']; ring⟩
      have hhi := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun y : κ × γ => ((m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2))
        (fun y : κ × γ => ((m y) ^ q) ^ ((2 - q) / 2)) hconj
      have hl_eq : ∑ y : κ × γ, ((m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2) * ((m y) ^ q) ^ ((2 - q) / 2) =
          ∑ y : κ × γ, |h y| ^ q := Finset.sum_congr rfl fun y _ => by
        rw [Real.mul_rpow (Real.rpow_nonneg (hm_pos y).le _) (sq_nonneg _),
          ← Real.rpow_mul (hm_pos y).le, ← Real.rpow_mul (hm_pos y).le,
          mul_right_comm, ← Real.rpow_add (hm_pos y),
          show (q - 2) * (q / 2) + q * ((2 - q) / 2) = 0 by ring, Real.rpow_zero, one_mul,
          ← sq_abs (h y), ← Real.rpow_natCast |h y| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      have hr1 : (∑ y : κ × γ, |((m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2)| ^ (2 / q)) ^ (1 / (2 / q)) =
          (∑ y : κ × γ, (m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2) := by
        rw [Finset.sum_congr rfl fun y _ => show |((m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2)| ^ (2 / q) =
            (m y) ^ (q - 2) * (h y) ^ 2 by
          have hnn := mul_nonneg (Real.rpow_nonneg (hm_pos y).le (q - 2)) (sq_nonneg (h y))
          rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
            show q / 2 * (2 / q) = 1 by field_simp [hq_pos.ne'], Real.rpow_one], one_div_div]
      have hr2 : (∑ y : κ × γ, |((m y) ^ q) ^ ((2 - q) / 2)| ^ (2 / (2 - q))) ^ (1 / (2 / (2 - q))) =
          (∑ y : κ × γ, (m y) ^ q) ^ ((2 - q) / 2) := by
        rw [Finset.sum_congr rfl fun y _ => show |((m y) ^ q) ^ ((2 - q) / 2)| ^ (2 / (2 - q)) =
            (m y) ^ q by
          have hnn := Real.rpow_nonneg (hm_pos y).le q
          rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
            show (2 - q) / 2 * (2 / (2 - q)) = 1 by field_simp [(sub_pos.mpr hq_lt2).ne'], Real.rpow_one], one_div_div]
      rw [hl_eq, hr1, hr2] at hhi
      have hdiv_hi : lpMean q h ≤ E_mh ^ (q / 2) * (lpMean q m) ^ ((2 - q) / 2) := by
        have hd := div_le_div_of_nonneg_right hhi hkg.le
        have hsplit : (Fintype.card (κ × γ) : ℝ) =
            (Fintype.card (κ × γ) : ℝ) ^ (q / 2) * (Fintype.card (κ × γ) : ℝ) ^ ((2 - q) / 2) := by
          rw [← Real.rpow_add hkg, show q / 2 + (2 - q) / 2 = 1 by ring, Real.rpow_one]
        rwa [show (∑ y : κ × γ, (m y) ^ (q - 2) * (h y) ^ 2) ^ (q / 2) *
              (∑ y : κ × γ, (m y) ^ q) ^ ((2 - q) / 2) / (Fintype.card (κ × γ) : ℝ) =
            E_mh ^ (q / 2) * (lpMean q m) ^ ((2 - q) / 2) by
          rw [lpMean_eq_sum_rpow q (fun y => (hm_pos y).le)]; dsimp [E_mh]
          rw [Real.div_rpow (Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hm_pos y).le _) (sq_nonneg _)) hkg.le,
            Real.div_rpow (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hm_pos y).le _) hkg.le,
            div_mul_div_comm, ← hsplit]] at hd
      have hrpow := Real.rpow_le_rpow (lpMean_nonneg q h) hdiv_hi (by positivity : (0 : ℝ) ≤ 2 / q)
      rwa [show (lpMean q h) ^ (2 / q) = (lpNorm q h) ^ 2 by
          unfold lpNorm; rw [← Real.rpow_natCast (lpMean q h ^ (1 / q)) 2,
            ← Real.rpow_mul (lpMean_nonneg q h)]; congr 1; push_cast; ring,
        show (E_mh ^ (q / 2) * (lpMean q m) ^ ((2 - q) / 2)) ^ (2 / q) =
            E_mh * (lpNorm q m) ^ (2 - q) by
          rw [Real.mul_rpow (Real.rpow_nonneg hE_mh_nn _) (Real.rpow_nonneg (lpMean_nonneg q m) _),
            ← Real.rpow_mul hE_mh_nn, show q / 2 * (2 / q) = 1 by field_simp [hq_pos.ne'], Real.rpow_one]
          congr 1; unfold lpNorm; rw [← Real.rpow_mul (lpMean_nonneg q m), ← Real.rpow_mul (lpMean_nonneg q m)]
          congr 1; field_simp [hq_pos.ne']] at hrpow
  have h2h : (lpNorm q (fun y => Hbd y - Hb y.1)) ^ 2 = 4 * (lpNorm q h) ^ 2 := by
    have hmean : lpMean q (fun y => Hbd y - Hb y.1) = (2 : ℝ) ^ q * lpMean q h := by
      unfold lpMean; dsimp only; rw [← mul_div_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show Hbd y - Hb y.1 = 2 * h y by dsimp [h]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.mul_rpow (by norm_num) (abs_nonneg _)]
    have hn : lpNorm q (fun y => Hbd y - Hb y.1) = 2 * lpNorm q h := by
      unfold lpNorm; rw [hmean, Real.mul_rpow (Real.rpow_nonneg (by norm_num) q) (lpMean_nonneg q h),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hn]; ring
  rw [h2h]
  calc 4 * (lpNorm q h) ^ 2
      ≤ 4 * (((lpMean q Hbd - lpMean q Hb) / (q * (q - 1))) * (lpNorm q Hbd) ^ (2 - q)) := by
        refine mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul
          ((le_div_iff₀ hqq).mpr (by linarith [hstep3]))
          (Real.rpow_le_rpow (lpNorm_nonneg q m) hm_norm_le (by linarith))
          (Real.rpow_nonneg (lpNorm_nonneg q m) _)
          (div_nonneg (sub_nonneg.mpr hHb_le_Hbd) hqq.le))) (by norm_num)
    _ = (4 / (q * (q - 1))) * (lpNorm q Hbd) ^ (2 - q) * (lpMean q Hbd - lpMean q Hb) := by ring

/-! ## 5. `C_0`-Free Minkowski-Jensen Bound -/

/-- **Pointwise Minkowski bound `Z_q(μ)^(1/q) ≤ 1 + W_q(μ)^(1/q)`.** -/
theorem condRenyiZ_rpow_inv_le_one_add {γ : Type*} [Fintype γ] [Nonempty γ]
    {μ : γ → ℝ} {q : ℝ} (hq : 1 < q) (hμ : ∀ c, 0 < μ c) :
    (condRenyiZ q μ) ^ (1 / q) ≤ 1 + (condDiffW q μ) ^ (1 / q) := by
  have hg : (0 : ℝ) < (Fintype.card γ : ℝ) := by exact_mod_cast Fintype.card_pos (α := γ)
  have hmink := Real.Lp_add_le Finset.univ
    (fun _ : γ => (Fintype.card γ : ℝ)⁻¹) (fun c : γ => μ c - (Fintype.card γ : ℝ)⁻¹) hq.le
  rw [Finset.sum_congr rfl fun c _ => show |(Fintype.card γ : ℝ)⁻¹ + (μ c - (Fintype.card γ : ℝ)⁻¹)| ^ q =
      (μ c) ^ q by rw [add_sub_cancel, abs_of_pos (hμ c)],
    show (∑ _c : γ, |(Fintype.card γ : ℝ)⁻¹| ^ q) ^ (1 / q) = (Fintype.card γ : ℝ) ^ (-(q - 1) / q) by
      rw [abs_of_pos (inv_pos.mpr hg), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.inv_rpow hg.le, ← Real.rpow_neg hg.le,
        ← Real.rpow_one_add' hg.le (by linarith), ← Real.rpow_mul hg.le]; congr 1; ring] at hmink
  have hmul := mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg hg.le ((q - 1) / q))
  have hl : (Fintype.card γ : ℝ) ^ ((q - 1) / q) * (∑ c : γ, (μ c) ^ q) ^ (1 / q) =
      (condRenyiZ q μ) ^ (1 / q) := by
    unfold condRenyiZ
    rw [Real.mul_rpow (Real.rpow_nonneg hg.le _) (Finset.sum_nonneg fun c _ => Real.rpow_nonneg (hμ c).le q),
      ← Real.rpow_mul hg.le]; congr 2; ring
  have h1 : (Fintype.card γ : ℝ) ^ ((q - 1) / q) * (Fintype.card γ : ℝ) ^ (-(q - 1) / q) = 1 := by
    rw [← Real.rpow_add hg, show (q - 1) / q + -(q - 1) / q = 0 by ring, Real.rpow_zero]
  have h2 : (Fintype.card γ : ℝ) ^ ((q - 1) / q) *
      (∑ c : γ, |μ c - (Fintype.card γ : ℝ)⁻¹| ^ q) ^ (1 / q) = (condDiffW q μ) ^ (1 / q) := by
    unfold condDiffW
    rw [Real.mul_rpow (Real.rpow_nonneg hg.le _) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q),
      ← Real.rpow_mul hg.le]; congr 2; ring
  linarith [hmul, hl, h1, h2]

/-- **`C_0`-free Minkowski-Jensen bound:**
`E_{ν_b}[d * γ_μ(q)] ≤ (q / ((q - 1) * log p)) * ||H_{b+d} - H_b||_{L^q}`. -/
theorem raw_carry_minkowski_jensen_c0_free {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q : ℝ} (hq : 1 < q)
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hHb_mean : (∑ x : κ, Hb x) / (Fintype.card κ : ℝ) = 1)
    (hmart : ∀ x, (∑ c : γ, Hbd (x, c)) / (Fintype.card γ : ℝ) = Hb x) :
    nuExpect Hb (fun x => (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x)) ≤
      (q / ((q - 1) * Real.log (p : ℝ))) * lpNorm q (fun y => Hbd y - Hb y.1) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hW_nn : ∀ x : κ, 0 ≤ condDiffW q (rawCarry Hb Hbd x) := fun _ =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)
  have hpt : ∀ x : κ, (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x) ≤
      (q / ((q - 1) * Real.log (p : ℝ))) * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := fun x => by
    have hZ_pos := condRenyiZ_pos (q := q) (rawCarry_pos hHb hHbd x)
    have hlog_le : Real.log ((condRenyiZ q (rawCarry Hb Hbd x)) ^ (1 / q)) ≤
        (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZ_pos (1 / q)),
        condRenyiZ_rpow_inv_le_one_add hq (rawCarry_pos hHb hHbd x)]
    rw [Real.log_rpow hZ_pos] at hlog_le
    have hlogZ : Real.log (condRenyiZ q (rawCarry Hb Hbd x)) ≤
        q * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by
      have := mul_le_mul_of_nonneg_left hlog_le hq_pos.le; field_simp [hq_pos.ne'] at this ⊢; linarith
    rw [show (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x) =
        Real.log (condRenyiZ q (rawCarry Hb Hbd x)) / ((q - 1) * Real.log (p : ℝ)) by
      unfold condGamma; field_simp [hd_pos.ne', hq1_pos.ne', hlogp.ne']]
    calc Real.log (condRenyiZ q (rawCarry Hb Hbd x)) / ((q - 1) * Real.log (p : ℝ))
        ≤ (q * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) / ((q - 1) * Real.log (p : ℝ)) :=
          div_le_div_of_nonneg_right hlogZ (mul_pos hq1_pos hlogp).le
      _ = (q / ((q - 1) * Real.log (p : ℝ))) * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) := by ring
  have hjensen : nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ≤
      lpNorm q (fun y => Hbd y - Hb y.1) := by
    have havg := (convexOn_rpow hq.le).map_sum_le
      (t := Finset.univ) (w := fun _ : κ => (Fintype.card κ : ℝ)⁻¹)
      (p := fun x : κ => Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q))
      (fun _ _ => inv_nonneg.mpr hk.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
      (fun x _ => mul_nonneg (hHb x).le (Real.rpow_nonneg (hW_nn x) _))
    simp only [smul_eq_mul] at havg
    have hl : ∑ x : κ, (Fintype.card κ : ℝ)⁻¹ * (Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) =
        nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) := by
      unfold nuExpect; dsimp only; rw [← Finset.mul_sum, inv_mul_eq_div]
    have hdiff_id := (raw_carry_tv_pinsker_and_lq_diff_identity (q := q) hHb hHbd hHb_mean hmart).2.2
    have hr : ∑ x : κ, (Fintype.card κ : ℝ)⁻¹ * (Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ^ q =
        lpMean q (fun y => Hbd y - Hb y.1) := by
      rw [← hdiff_id, ← Finset.mul_sum, inv_mul_eq_div]
      refine congrArg (· / (Fintype.card κ : ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
      rw [Real.mul_rpow (hHb x).le (Real.rpow_nonneg (hW_nn x) _),
        ← Real.rpow_mul (hW_nn x), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    rw [hl, hr] at havg
    have hnn : 0 ≤ nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) :=
      div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hHb x).le (Real.rpow_nonneg (hW_nn x) _)) hk.le
    calc nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q))
        = (nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hnn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ (lpMean q (fun y => Hbd y - Hb y.1)) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hnn q) havg (by positivity)
  calc nuExpect Hb (fun x => (d : ℝ) * condGamma p d q (rawCarry Hb Hbd x))
      ≤ nuExpect Hb (fun x => (q / ((q - 1) * Real.log (p : ℝ))) *
          (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hHb x).le) hk.le
    _ = (q / ((q - 1) * Real.log (p : ℝ))) * nuExpect Hb (fun x => (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) := by
        unfold nuExpect; rw [show ∑ x : κ, Hb x * (q / ((q - 1) * Real.log (p : ℝ)) *
            (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q)) =
          (q / ((q - 1) * Real.log (p : ℝ))) * ∑ x : κ, Hb x * (condDiffW q (rawCarry Hb Hbd x)) ^ (1 / q) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
    _ ≤ (q / ((q - 1) * Real.log (p : ℝ))) * lpNorm q (fun y => Hbd y - Hb y.1) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)

/-! ## 6. Hölder Bridge Uniform-in-`b` Bound & Exponential Markov Tail -/

/-- **Hölder bridge bound (uniform in `b` given `L^q` and `L^{-q₀}` moment caps).** -/
theorem raw_carry_holder_bridge_unif_b {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q q0 Cq C0 : ℝ}
    (hq : 1 < q) (hq0 : 0 < q0) (hCq : 0 < Cq) (hC0 : 0 < C0)
    (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hHb_mean : (∑ x : κ, Hb x) / (Fintype.card κ : ℝ) = 1)
    (hdis : (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ) ≤ Cq)
    (hneg : (∑ x : κ, (Hb x) ^ (-q0)) / (Fintype.card κ : ℝ) ≤ C0) :
    let θ := (1 + q0) / (q + q0)
    nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) ≤ Cq ^ θ * C0 ^ (1 - θ) ∧
    nuExpect Hb (fun x => condGamma p d q (rawCarry Hb Hbd x)) ≤
      (θ * Real.log Cq + (1 - θ) * Real.log C0) / (θ * (q - 1) * Real.log (p : ℝ) * (d : ℝ)) := by
  intro θ
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hZ_pos : ∀ x : κ, 0 < condRenyiZ q (rawCarry Hb Hbd x) := fun x => condRenyiZ_pos (rawCarry_pos hHb hHbd x)
  have hconj : Real.HolderConjugate (1 / θ) (1 / (1 - θ)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ_pos).mpr hθ_lt1, by simp [one_div]⟩
  have hhi := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun x : κ => ((Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) ^ θ)
    (fun x : κ => ((Hb x) ^ (-q0)) ^ (1 - θ)) hconj
  rw [Finset.sum_congr rfl fun x _ => show ((Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) ^ θ *
        ((Hb x) ^ (-q0)) ^ (1 - θ) = Hb x * (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hHb x).le q) (hZ_pos x).le,
        ← Real.rpow_mul (hHb x).le, ← Real.rpow_mul (hHb x).le,
        mul_right_comm, ← Real.rpow_add (hHb x),
        show q * θ + -q0 * (1 - θ) = 1 by dsimp [θ]; field_simp [(by linarith : q + q0 ≠ 0)]; ring,
        Real.rpow_one],
    show (∑ x : κ, |((Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) ^ θ| ^ (1 / θ)) ^ (1 / (1 / θ)) =
        (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) ^ θ by
      rw [Finset.sum_congr rfl fun x _ => by
        have hnn := mul_nonneg (Real.rpow_nonneg (hHb x).le q) (hZ_pos x).le
        rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
          mul_one_div_cancel hθ_pos.ne', Real.rpow_one], one_div_one_div],
    show (∑ x : κ, |((Hb x) ^ (-q0)) ^ (1 - θ)| ^ (1 / (1 - θ))) ^ (1 / (1 / (1 - θ))) =
        (∑ x : κ, (Hb x) ^ (-q0)) ^ (1 - θ) by
      rw [Finset.sum_congr rfl fun x _ => by
        have hnn := Real.rpow_nonneg (hHb x).le (-q0)
        rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
          mul_one_div_cancel h1θ_pos.ne', Real.rpow_one], one_div_one_div]] at hhi
  have hpart1 : nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) ≤ Cq ^ θ * C0 ^ (1 - θ) := by
    unfold nuExpect
    have hd1 := div_le_div_of_nonneg_right hhi hk.le
    have hsplit : (Fintype.card κ : ℝ) = (Fintype.card κ : ℝ) ^ θ * (Fintype.card κ : ℝ) ^ (1 - θ) := by
      rw [← Real.rpow_add hk, add_sub_cancel, Real.rpow_one]
    have hs1 : (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) ^ θ *
          (∑ x : κ, (Hb x) ^ (-q0)) ^ (1 - θ) / (Fintype.card κ : ℝ) =
        ((∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ)) ^ θ *
        ((∑ x : κ, (Hb x) ^ (-q0)) / (Fintype.card κ : ℝ)) ^ (1 - θ) := by
      rw [Real.div_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hHb x).le q) (hZ_pos x).le) hk.le,
        Real.div_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hHb x).le (-q0)) hk.le,
        div_mul_div_comm, ← hsplit]
    rw [hs1] at hd1
    have hnn1 : 0 ≤ (∑ x : κ, (Hb x) ^ q * condRenyiZ q (rawCarry Hb Hbd x)) / (Fintype.card κ : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hHb x).le q) (hZ_pos x).le) hk.le
    have hnn2 : 0 ≤ (∑ x : κ, (Hb x) ^ (-q0)) / (Fintype.card κ : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hHb x).le (-q0)) hk.le
    exact hd1.trans (mul_le_mul (Real.rpow_le_rpow hnn1 hdis hθ_pos.le)
      (Real.rpow_le_rpow hnn2 hneg h1θ_pos.le) (Real.rpow_nonneg hnn2 _) (Real.rpow_nonneg hCq.le _))
  refine ⟨hpart1, ?_⟩
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < θ * (q - 1) * Real.log (p : ℝ) * (d : ℝ) := by positivity
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun x : κ => Hb x / (Fintype.card κ : ℝ))
    (p := fun x : κ => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ)
    (fun x _ => div_nonneg (hHb x).le hk.le) (by rw [← Finset.sum_div]; exact hHb_mean)
    (fun x _ => Real.rpow_pos_of_pos (hZ_pos x) θ)
  simp only [smul_eq_mul] at hj
  have hmean_pos : 0 < nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) :=
    div_pos (Finset.sum_pos (fun x _ => mul_pos (hHb x) (Real.rpow_pos_of_pos (hZ_pos x) θ)) Finset.univ_nonempty) hk
  rw [show ∑ x : κ, Hb x / (Fintype.card κ : ℝ) * (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ =
        nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) by
      unfold nuExpect; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring,
    show ∑ x : κ, Hb x / (Fintype.card κ : ℝ) * Real.log ((condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) =
        (θ * (q - 1) * Real.log (p : ℝ) * (d : ℝ)) *
          nuExpect Hb (fun x => condGamma p d q (rawCarry Hb Hbd x)) by
      unfold nuExpect condGamma; rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.log_rpow (hZ_pos x)]
      field_simp [hk.ne', hθ_pos.ne', (sub_pos.mpr hq).ne', hlogp.ne', hd_pos.ne']] at hj
  have hlog_ub : Real.log (nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ)) ≤
      θ * Real.log Cq + (1 - θ) * Real.log C0 := by
    have h1 := Real.log_le_log hmean_pos hpart1
    rwa [Real.log_mul (Real.rpow_pos_of_pos hCq θ).ne' (Real.rpow_pos_of_pos hC0 (1 - θ)).ne',
      Real.log_rpow hCq, Real.log_rpow hC0] at h1
  exact (le_div_iff₀' hden_pos).mpr (hj.trans hlog_ub)

/-- **Exponential Markov tail bound for bad parents under `ν_b`.** -/
theorem raw_carry_gamma_markov_tail {κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ]
    {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    {Hb : κ → ℝ} {Hbd : κ × γ → ℝ} {q θ B γ0 : ℝ}
    (hq : 1 < q) (hθ : 0 < θ) (hHb : ∀ x, 0 < Hb x) (hHbd : ∀ y, 0 < Hbd y)
    (hE : nuExpect Hb (fun x => (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ) ≤ B) :
    (∑ x ∈ Finset.univ.filter (fun x : κ => γ0 ≤ condGamma p d q (rawCarry Hb Hbd x)), Hb x) /
        (Fintype.card κ : ℝ) ≤
      B * (p : ℝ) ^ (-(θ * (q - 1) * γ0 * (d : ℝ))) := by
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hZ_pos : ∀ x : κ, 0 < condRenyiZ q (rawCarry Hb Hbd x) := fun x => condRenyiZ_pos (rawCarry_pos hHb hHbd x)
  let bad := Finset.univ.filter (fun x : κ => γ0 ≤ condGamma p d q (rawCarry Hb Hbd x))
  let thresh := (p : ℝ) ^ (θ * (q - 1) * γ0 * (d : ℝ))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos hp_pos _
  have hsum : thresh * (∑ x ∈ bad, Hb x) ≤ ∑ x : κ, Hb x * (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ bad, thresh * Hb x
        ≤ ∑ x ∈ bad, Hb x * (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ := Finset.sum_le_sum fun x hx => by
          have hγ := (Finset.mem_filter.mp hx).2; unfold condGamma at hγ
          have hlg := (le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hq) hd_pos) hlogp)).mp hγ
          have hpow : thresh ≤ (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ := by
            dsimp [thresh]
            rw [← Real.log_le_log_iff hthresh_pos (Real.rpow_pos_of_pos (hZ_pos x) θ),
              Real.log_rpow hp_pos, Real.log_rpow (hZ_pos x)]; nlinarith
          linarith [mul_le_mul_of_nonneg_left hpow (hHb x).le]
      _ ≤ ∑ x : κ, Hb x * (condRenyiZ q (rawCarry Hb Hbd x)) ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            mul_nonneg (hHb x).le (Real.rpow_nonneg (hZ_pos x).le θ)
  have hdiv : thresh * ((∑ x ∈ bad, Hb x) / (Fintype.card κ : ℝ)) ≤ B := by
    have := div_le_div_of_nonneg_right hsum hk.le
    rw [mul_div_assoc] at this; exact this.trans hE
  rw [Real.rpow_neg hp_pos.le, show B * thresh⁻¹ = B / thresh by ring, le_div_iff₀ hthresh_pos]
  linarith

end

end CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase

/- APAF Bioinformatics | KrasikovRawCarryMartingaleFlatteningBase.lean | Approved | 2026-12-28 -/
