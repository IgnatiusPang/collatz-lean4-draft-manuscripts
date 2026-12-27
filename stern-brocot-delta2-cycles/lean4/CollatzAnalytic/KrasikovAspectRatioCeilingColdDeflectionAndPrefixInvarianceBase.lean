/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore
import Mathlib.Tactic

/-!
# Rényi-`q` Aspect-Ratio Ceiling & 3-Adic `7 mod 9` Deflection Confluence (`SB #720` Base)

Unconditional, non-closing Side-A foundations for Wave 11 (`collatz_conjecture_closed = false`;
pure `Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Pillar 1: Universal Rényi-`q` conditional-entropy aspect-ratio ceiling & scale-`d` Hölder
   dichotomy** (reusing `SB #713` `renyi_q_disintegration`, `renyi_q_pushforward_ge`, and
   `SB #712` `renyiCap`):
   - Exact joint-to-word Rényi-`q` data-processing inequality.
   - Exact worst-parent / `L^q`-average Rényi-`q` aspect-ratio ceiling unconditionally explaining
     `DE-0551`, including the `s_2(3, 1) = 1` zero-budget specialisation and frozen controls.
   - Exact scale-`d` unsigned Hölder dichotomy: exponential growth on positive Haar plateaus vs.
     the sharp feasibility bound `d / b < (s_q - 1) / (1 - σ)` on shrinking sets
     `|B_d| ≤ C_B * p ^ ((1 - σ) * d)`.
2. **Pillar 2: Exact 3-adic `7 mod 9` backward-lift annihilation & universal `1/40` confluence**
   (directly on `SB #712` `syrH` and `syrNextLift`):
   - Zero unit preimage for every odd `k` and every `k ≡ 2 mod 6` at `y ≡ 7 mod 9`, giving exact
     zero-lift scaling `syrH y = q^3 * syrH (2^3 * y)` across `k = 1, 2, 3`, first unit lift at
     `k = 4` (`v₄ ≡ 1 mod 3`), and second unit lift at `k = 6` (`v₆ ≡ 2 mod 3`).
   - Universal `1/40` algebraic confluence for all `M : ℕ`:
     `x₄ ≡ x₆₁ [ZMOD 3^M] ↔ 80 * y ≡ 2 [ZMOD 3^(M + 2)] ↔ 40 * y ≡ 1 [ZMOD 3^(M + 2)]`.
   - Unique `M = 4` specialisation `565 mod 729` (unique lift of `79 mod 243` satisfying
     `40 * y ≡ 1 mod 729`), deflecting to `97 mod 243 ≡ 16 mod 81` (`-1/5`) and
     `146 mod 243 ≡ 65 mod 81` (`+1/5`), with `f₁⁻¹(146) ≡ 97 ≡ 16 mod 81` returning to `7 mod 9`.
-/

namespace CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

/-! ## 1. Pillar 1: Rényi-`q` Aspect-Ratio Ceiling & Scale-`d` Unsigned Hölder Dichotomy -/

/-- **Exact joint-to-word Rényi-`q` data-processing inequality** (`q > 1`):
pushing any non-negative finite word law `p : W → ℝ` forward along `(τ, ψ) : W → X × G`
and disintegrating into parent marginal `ν(x)` and conditional carry law `κ_x(g)` satisfies
`∑ w, p(w)^q ≤ ∑ x, ν(x)^q * ∑ g, κ_x(g)^q`. -/
theorem renyi_q_joint_le_parent_mul_cond {W X G : Type*} [Fintype W] [Fintype X] [Fintype G]
    {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (τ : W → X) (ψ : W → G) {q : ℝ} (hq : 1 < q) :
    let ν : X → ℝ := fun x => ∑ w ∈ Finset.univ.filter (fun w => τ w = x), p w
    let κ : X → G → ℝ := fun x g =>
      (∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), p w) / ν x
    ∑ w : W, (p w) ^ q ≤ ∑ x : X, (ν x) ^ q * ∑ g : G, (κ x g) ^ q := by
  intro ν κ
  let J : X × G → ℝ := fun xg =>
    ∑ w ∈ Finset.univ.filter (fun w => (τ w, ψ w) = xg), p w
  have hJ_nn : ∀ xg : X × G, 0 ≤ J xg := fun _ =>
    Finset.sum_nonneg fun w _ => hp w
  have hpush : ∑ w : W, (p w) ^ q ≤ ∑ xg : X × G, (J xg) ^ q := by
    dsimp only [J]
    refine (renyi_q_pushforward_ge (Finset.univ : Finset W) (fun w _ => hp w)
      (fun w => (τ w, ψ w)) hq.le).trans_eq ?_
    refine Finset.sum_congr rfl fun xg _ => ?_
    congr 1
    exact Finset.sum_congr (by ext w; simp) (fun _ _ => rfl)
  have hdis := renyi_q_disintegration hJ_nn (show 0 < q by linarith)
  have hν_eq : ∀ x : X, (∑ g : G, J (x, g)) = ν x := fun x => by
    dsimp only [J, ν]
    calc ∑ g : G, ∑ w ∈ Finset.univ.filter (fun w => (τ w, ψ w) = (x, g)), p w
        = ∑ g : G, ∑ w ∈ (Finset.univ.filter (fun w => τ w = x)).filter (fun w => ψ w = g), p w :=
          Finset.sum_congr rfl fun g _ => Finset.sum_congr (by ext w; simp [Prod.mk.injEq]) (fun _ _ => rfl)
      _ = ∑ w ∈ Finset.univ.filter (fun w => τ w = x), p w :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p
  have hκ_eq : ∀ x : X, ∀ g : G, J (x, g) / (∑ g' : G, J (x, g')) = κ x g := fun x g => by
    rw [hν_eq x]
    dsimp only [J, κ]
    congr 1
  refine hpush.trans_eq ?_
  rw [← hdis]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [hν_eq x]
  have hterm : ∀ g : G, (J (x, g) / ν x) ^ q = (κ x g) ^ q := fun g => by
    have h := hκ_eq x g
    rw [hν_eq x] at h
    rw [h]
  simp_rw [hterm]

/-- **Universal Rényi-`q` conditional-entropy aspect-ratio ceiling** (unconditionally explaining
`DE-0551`): for any `p ≥ 2`, `q > 1`, `C_q > 0`, word law `pW` pushed forward along `(τ, ψ)`
with word energy `≥ p^(-(q - 1) * s_q * b)`, parent energy `≤ C_q * p^(-(q - 1) * b)`, and
conditional carry energy `≤ p^(-(q - 1) * (1 - γ) * d)` on every positive-mass parent,
`(1 - γ) * d ≤ (s_q - 1) * b + Real.log C_q / ((q - 1) * Real.log p)`. -/
theorem renyi_q_aspect_ratio_ceiling {W X G : Type*} [Fintype W] [Fintype X] [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {q Cq b d sq γ : ℝ}
    (hq : 1 < q) (hCq : 0 < Cq)
    {pW : W → ℝ} (hpW : ∀ w, 0 ≤ pW w) (τ : W → X) (ψ : W → G)
    (hword : (p : ℝ) ^ (-(q - 1) * sq * b) ≤ ∑ w : W, (pW w) ^ q)
    (hpar : ∑ x : X, (∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w) ^ q ≤
      Cq * (p : ℝ) ^ (-(q - 1) * b))
    (hcarry : ∀ x : X,
      let νx := ∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w
      0 < νx →
      ∑ g : G, ((∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), pW w) / νx) ^ q ≤
        (p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) :
    (1 - γ) * d ≤ (sq - 1) * b + Real.log Cq / ((q - 1) * Real.log p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hq1_pos : 0 < q - 1 := by linarith
  have hden_pos : 0 < (q - 1) * Real.log (p : ℝ) := mul_pos hq1_pos hlogp_pos
  have hdis := renyi_q_joint_le_parent_mul_cond hpW τ ψ hq
  let ν : X → ℝ := fun x => ∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w
  have hstep : ∑ x : X, (ν x) ^ q *
        ∑ g : G, ((∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), pW w) / ν x) ^ q ≤
      (∑ x : X, (ν x) ^ q) * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hν_nn : 0 ≤ ν x := Finset.sum_nonneg fun w _ => hpW w
    by_cases hν0 : ν x = 0
    · simp [hν0, Real.zero_rpow (by linarith : q ≠ 0)]
    · have hν_pos : 0 < ν x := lt_of_le_of_ne hν_nn (Ne.symm hν0)
      exact mul_le_mul_of_nonneg_left (hcarry x hν_pos) (Real.rpow_nonneg hν_nn q)
  have hcomb : (p : ℝ) ^ (-(q - 1) * sq * b) ≤
      Cq * (p : ℝ) ^ (-(q - 1) * b) * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) :=
    hword.trans (hdis.trans (hstep.trans
      (mul_le_mul_of_nonneg_right hpar (Real.rpow_nonneg hp_pos.le _))))
  have hrhs_pos : 0 < Cq * (p : ℝ) ^ (-(q - 1) * b) * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) :=
    mul_pos (mul_pos hCq (Real.rpow_pos_of_pos hp_pos _)) (Real.rpow_pos_of_pos hp_pos _)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp_pos _) hcomb
  rw [Real.log_rpow hp_pos,
    Real.log_mul (mul_pos hCq (Real.rpow_pos_of_pos hp_pos _)).ne'
      (Real.rpow_pos_of_pos hp_pos _).ne',
    Real.log_mul hCq.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
    Real.log_rpow hp_pos, Real.log_rpow hp_pos] at hlog
  have hsub : (1 - γ) * d - (sq - 1) * b ≤ Real.log Cq / ((q - 1) * Real.log (p : ℝ)) := by
    have hmul : ((1 - γ) * d - (sq - 1) * b) * ((q - 1) * Real.log (p : ℝ)) ≤ Real.log Cq := by
      linarith
    exact (le_div_iff₀ hden_pos).mpr hmul
  linarith

/-- **Zero-overhead (`C_q = 1`) aspect-ratio and `γ` floor corollary:**
`d / b ≤ (s_q - 1) / (1 - γ)` and `1 - (s_q - 1) * (b / d) ≤ γ`. -/
theorem renyi_q_aspect_ratio_ceiling_Cq_one {W X G : Type*} [Fintype W] [Fintype X] [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {q b d sq γ : ℝ}
    (hq : 1 < q) (hb : 0 < b) (hd : 0 < d) (hγ : γ < 1)
    {pW : W → ℝ} (hpW : ∀ w, 0 ≤ pW w) (τ : W → X) (ψ : W → G)
    (hword : (p : ℝ) ^ (-(q - 1) * sq * b) ≤ ∑ w : W, (pW w) ^ q)
    (hpar : ∑ x : X, (∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w) ^ q ≤
      (p : ℝ) ^ (-(q - 1) * b))
    (hcarry : ∀ x : X,
      let νx := ∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w
      0 < νx →
      ∑ g : G, ((∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), pW w) / νx) ^ q ≤
        (p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) :
    (1 - γ) * d ≤ (sq - 1) * b ∧
    d / b ≤ (sq - 1) / (1 - γ) ∧
    1 - (sq - 1) * (b / d) ≤ γ := by
  have h0 := renyi_q_aspect_ratio_ceiling hp hq one_pos hpW τ ψ hword (by simpa using hpar) hcarry
  simp only [Real.log_one, zero_div, add_zero] at h0
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨h0, ?_, ?_⟩
  · exact (div_le_div_iff₀ hb h1γ).mpr (by linarith)
  · have hdiv : 1 - γ ≤ (sq - 1) * (b / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd]; linarith
    linarith

/-- **`s_2(3, 1) = 1` specialisation:** zero positive aspect-ratio budget at `q = 2`!
`(1 - γ) * d ≤ Real.log C_2 / Real.log 3`, and at `C_2 = 1`, `γ < 1` forces `d ≤ 0`. -/
theorem renyi_two_p3_a1_zero_budget {W X G : Type*} [Fintype W] [Fintype X] [Fintype G]
    {C2 b d γ : ℝ} (hC2 : 0 < C2)
    {pW : W → ℝ} (hpW : ∀ w, 0 ≤ pW w) (τ : W → X) (ψ : W → G)
    (hword : (3 : ℝ) ^ (-((2 : ℝ) - 1) * renyiCap 3 1 2 * b) ≤ ∑ w : W, (pW w) ^ (2 : ℝ))
    (hpar : ∑ x : X, (∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w) ^ (2 : ℝ) ≤
      C2 * (3 : ℝ) ^ (-((2 : ℝ) - 1) * b))
    (hcarry : ∀ x : X,
      let νx := ∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w
      0 < νx →
      ∑ g : G, ((∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), pW w) / νx) ^ (2 : ℝ) ≤
        (3 : ℝ) ^ (-((2 : ℝ) - 1) * (1 - γ) * d)) :
    (1 - γ) * d ≤ Real.log C2 / Real.log 3 := by
  have h := renyi_q_aspect_ratio_ceiling (p := 3) (by norm_num) (q := 2) (by norm_num) hC2 hpW τ ψ
    (by simpa using hword) (by simpa using hpar) (by simpa using hcarry)
  rw [renyiCap_three_one_two] at h
  norm_num at h
  exact h

/-- **Frozen-regime `q = 2` negative budget (`p = 3, α = 2` and `p = 5, α = 1`):**
at `C_2 = 1` and `b > 0`, both proven-frozen controls yield strictly negative RHS
`(s_2(p, α) - 1) * b < 0`. -/
theorem renyi_two_frozen_controls_neg_budget {b : ℝ} (hb : 0 < b) :
    (renyiCap 3 2 2 - 1) * b < 0 ∧ (renyiCap 5 1 2 - 1) * b < 0 :=
  ⟨mul_neg_of_neg_of_pos (sub_neg.mpr renyiCap_three_two_two_lt_one) hb,
   mul_neg_of_neg_of_pos (sub_neg.mpr renyiCap_five_one_two_lt_one) hb⟩

/-- **Scale-`d` unsigned Hölder dichotomy (a): positive Haar plateau growth:**
if `|B_d| ≥ c_0 * p^d` and `∑ κ^q ≥ c_1 * p^(-(q - 1) * (1 - γ) * d)`, then the unsigned
Hölder bound grows exponentially as `c_1^(1/q) * c_0^((q-1)/q) * p^(((q-1)/q) * γ * d)`. -/
theorem unsigned_holder_haar_plateau_growth {G : Type*} [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {q c0 c1 γ d : ℝ}
    (hq : 1 < q) (hc0 : 0 < c0) (hc1 : 0 < c1)
    {κ : G → ℝ} (B : Finset G)
    (hB : c0 * (p : ℝ) ^ d ≤ (B.card : ℝ))
    (hκ : c1 * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d) ≤ ∑ g : G, (κ g) ^ q) :
    c1 ^ (1 / q) * c0 ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * γ * d) ≤
      (∑ g : G, (κ g) ^ q) ^ (1 / q) * (B.card : ℝ) ^ ((q - 1) / q) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have h1 := Real.rpow_le_rpow
    (mul_nonneg hc1.le (Real.rpow_nonneg hp_pos.le _)) hκ (div_nonneg zero_le_one hq_pos.le)
  have h2 := Real.rpow_le_rpow
    (mul_nonneg hc0.le (Real.rpow_nonneg hp_pos.le _)) hB (div_nonneg hq1_pos.le hq_pos.le)
  have hmul := mul_le_mul h1 h2
    (Real.rpow_nonneg (mul_nonneg hc0.le (Real.rpow_nonneg hp_pos.le _)) _)
    (Real.rpow_nonneg (le_trans (mul_nonneg hc1.le (Real.rpow_nonneg hp_pos.le _)) hκ) _)
  refine le_trans ?_ hmul
  rw [Real.mul_rpow hc1.le (Real.rpow_nonneg hp_pos.le _),
    Real.mul_rpow hc0.le (Real.rpow_nonneg hp_pos.le _),
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le]
  have heq : (p : ℝ) ^ (-(q - 1) * (1 - γ) * d * (1 / q)) * (p : ℝ) ^ (d * ((q - 1) / q)) =
      (p : ℝ) ^ (((q - 1) / q) * γ * d) := by
    rw [← Real.rpow_add hp_pos]; congr 1; field_simp [hq_pos.ne']; ring
  calc c1 ^ (1 / q) * c0 ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * γ * d)
      = c1 ^ (1 / q) * c0 ^ ((q - 1) / q) *
          ((p : ℝ) ^ (-(q - 1) * (1 - γ) * d * (1 / q)) * (p : ℝ) ^ (d * ((q - 1) / q))) := by
          rw [heq]
    _ = c1 ^ (1 / q) * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d * (1 / q)) *
          (c0 ^ ((q - 1) / q) * (p : ℝ) ^ (d * ((q - 1) / q))) := by ring
    _ ≤ (c1 ^ (1 / q) * (p : ℝ) ^ (-(q - 1) * (1 - γ) * d * (1 / q))) *
          (c0 ^ ((q - 1) / q) * (p : ℝ) ^ (d * ((q - 1) / q))) := le_rfl

/-- **Scale-`d` unsigned Hölder dichotomy (b): shrinking-set exact exponent & feasibility bound:**
for `|B_d| ≤ C_B * p^((1 - σ) * d)` (`0 < σ < 1`):
1. The unsigned Hölder upper bound equals `C_B^((q-1)/q) * p^(((q-1)/q) * (γ - σ) * d)`.
2. Its exponent is strictly negative (exponential Hölder decay) iff `γ < σ`.
3. Combining `γ < σ` with the `C_q = 1` aspect-ratio ceiling forces `d / b < (s_q - 1) / (1 - σ)`. -/
theorem unsigned_holder_shrinking_feasibility {p : ℕ} (hp : 2 ≤ p)
    {q CB σ γ sq b d : ℝ}
    (hq : 1 < q) (hCB : 0 < CB) (hσ1 : σ < 1) (hb : 0 < b) (hd : 0 < d) :
    ((p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) ^ (1 / q) *
        (CB * (p : ℝ) ^ ((1 - σ) * d)) ^ ((q - 1) / q) =
      CB ^ ((q - 1) / q) * (p : ℝ) ^ (((q - 1) / q) * (γ - σ) * d) ∧
    (((q - 1) / q) * (γ - σ) * d < 0 ↔ γ < σ) ∧
    (γ < σ → (1 - γ) * d ≤ (sq - 1) * b → d / b < (sq - 1) / (1 - σ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hfac_pos : 0 < (q - 1) / q := div_pos hq1_pos hq_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.mul_rpow hCB.le (Real.rpow_nonneg hp_pos.le _),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le,
      mul_left_comm _ (CB ^ ((q - 1) / q)) _, ← Real.rpow_add hp_pos]
    congr 2; field_simp [hq_pos.ne']; ring
  · constructor
    · intro h; by_contra hge; push Not at hge
      have := mul_nonneg (mul_nonneg hfac_pos.le (sub_nonneg.mpr hge)) hd.le; linarith
    · intro h; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac_pos (sub_neg.mpr h)) hd
  · intro hγσ hceil
    have h1σ : 0 < 1 - σ := by linarith
    have hlt : (1 - σ) * d < (1 - γ) * d := mul_lt_mul_of_pos_right (by linarith) hd
    exact (div_lt_div_iff₀ hb h1σ).mpr (by linarith)

/-! ## 2. Pillar 2: Exact 3-Adic `7 mod 9` Backward-Lift Annihilation & `1/40` Confluence -/

/-- Any `syrNextLift 3 l v` has canonical representative `≡ 4` or `7 (mod 9)`. -/
lemma syrNextLift_three_val_mod_nine (l : ℕ) (v : (ZMod (3 ^ (l + 1)))ˣ) :
    ((syrNextLift 3 l v : (ZMod (3 ^ (l + 2)))ˣ) : ZMod (3 ^ (l + 2))).val % 9 = 4 ∨
    ((syrNextLift 3 l v : (ZMod (3 ^ (l + 2)))ˣ) : ZMod (3 ^ (l + 2))).val % 9 = 7 := by
  have hdvd : 9 ∣ 3 ^ (l + 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    exact pow_dvd_pow 3 (by omega)
  have hval : ((syrNextLift 3 l v : (ZMod (3 ^ (l + 2)))ˣ) : ZMod (3 ^ (l + 2))).val =
      (3 * v.val.val + 1) % 3 ^ (l + 2) := by
    change (((3 * v.val.val + 1 : ℕ) : ZMod (3 ^ (l + 2)))).val = _
    exact ZMod.val_natCast (3 ^ (l + 2)) (3 * v.val.val + 1)
  have hcop : Nat.Coprime v.val.val (3 ^ (l + 1)) := by
    have hu : IsUnit ((v.val.val : ℕ) : ZMod (3 ^ (l + 1))) := by simp
    exact (ZMod.isUnit_iff_coprime v.val.val (3 ^ (l + 1))).mp hu
  have hndvd3 : ¬ (3 ∣ v.val.val) := fun h3 => by
    have hd : 3 ∣ Nat.gcd v.val.val (3 ^ (l + 1)) :=
      Nat.dvd_gcd h3 (dvd_pow_self 3 (by omega))
    rw [hcop.gcd_eq_one] at hd; omega
  rw [hval, Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- If `y.val.val % 9 ≠ 4` and `y.val.val % 9 ≠ 7`, then `y` has no `syrNextLift 3 l` preimage. -/
lemma not_syrNextLift_three_of_mod_nine (l : ℕ) {y : (ZMod (3 ^ (l + 2)))ˣ}
    (h4 : y.val.val % 9 ≠ 4) (h7 : y.val.val % 9 ≠ 7) :
    ∀ v : (ZMod (3 ^ (l + 1)))ˣ, y ≠ syrNextLift 3 l v := fun v heq => by
  rcases syrNextLift_three_val_mod_nine l v with hm | hm
  · exact h4 (by rwa [heq])
  · exact h7 (by rwa [heq])

/-- Exact `mod 9` value of `twoUnit 3 (l + 2) hp2 ^ k * y`. -/
lemma twoUnit_pow_mul_val_mod_nine (l k : ℕ) (y : (ZMod (3 ^ (l + 2)))ˣ) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ((twoUnit 3 (l + 2) (by decide) ^ k * y : (ZMod (3 ^ (l + 2)))ˣ) : ZMod (3 ^ (l + 2))).val % 9 =
      (2 ^ k * y.val.val) % 9 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  have hdvd : 9 ∣ 3 ^ (l + 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)
  have hval : ((twoUnit 3 (l + 2) (by decide) ^ k * y : (ZMod (3 ^ (l + 2)))ˣ) :
      ZMod (3 ^ (l + 2))).val = (2 ^ k * y.val.val) % 3 ^ (l + 2) := by
    have hcast : ((twoUnit 3 (l + 2) (by decide) ^ k * y : (ZMod (3 ^ (l + 2)))ˣ) :
        ZMod (3 ^ (l + 2))) = ((2 ^ k * y.val.val : ℕ) : ZMod (3 ^ (l + 2))) := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, twoUnit_val, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  rw [hval, Nat.mod_mod_of_dvd _ hdvd]

/-- **3-adic `7 mod 9` zero-unit-preimage theorem (integer form):**
for every `y : ℤ` with `y % 9 = 7` and every `k : ℕ`:
- odd `k` gives `(2^k * y) % 3 = 2` (not even `1 mod 3`, zero preimage);
- `k % 6 = 2` gives `(2^k * y) % 9 = 1` (so `3 ∣ (2^k * y - 1) / 3`, zero unit preimage). -/
theorem seven_mod_nine_no_unit_preimage_int (y : ℤ) (hy : y % 9 = 7) (k : ℕ) :
    (k % 2 = 1 → (2 ^ k * y) % 3 = 2) ∧
    (k % 6 = 2 → (2 ^ k * y) % 9 = 1 ∧ 3 ∣ (2 ^ k * y - 1) / 3) := by
  have h2_mod6 : ∀ m : ℕ, (2 : ℤ) ^ m % 9 = (2 : ℤ) ^ (m % 6) % 9 := by
    intro m
    have hpow : (2 : ℤ) ^ m = ((2 : ℤ) ^ 6) ^ (m / 6) * (2 : ℤ) ^ (m % 6) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hpow, Int.mul_emod]
    have h64 : ((2 : ℤ) ^ 6) ^ (m / 6) % 9 = 1 := by
      have : ∀ q : ℕ, ((2 : ℤ) ^ 6) ^ q % 9 = 1 := fun q => by
        induction q with
        | zero => norm_num
        | succ q ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      exact this (m / 6)
    rw [h64, one_mul, Int.emod_emod]
  constructor
  · intro hodd
    have h2 : (2 : ℤ) ^ k % 3 = 2 := by
      have hpow : (2 : ℤ) ^ k = ((2 : ℤ) ^ 2) ^ (k / 2) * 2 := by
        rw [← pow_mul, show 2 * (k / 2) = k - 1 by omega, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow, Int.mul_emod]
      have h4 : (4 : ℤ) ^ (k / 2) % 3 = 1 := by
        induction (k / 2) with
        | zero => norm_num
        | succ q ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      rw [show (2 : ℤ) ^ 2 = 4 by norm_num, h4]; norm_num
    rw [Int.mul_emod, h2, show y % 3 = 1 by omega]; norm_num
  · intro h26
    have hm1 : (2 ^ k * y) % 9 = 1 := by
      rw [Int.mul_emod, h2_mod6 k, h26, hy]; norm_num
    exact ⟨hm1, by omega⟩

/-- **Exact 3-adic `7 mod 9` lift-annihilation and first/second lift theorem on `SB #712` `syrH`:**
for every `l : ℕ`, `0 < q < 1`, and `y ∈ (ZMod (3^(l+2)))ˣ` with `y.val.val % 9 = 7`:
1. Both every odd `k` and every `k % 6 = 2` satisfy `∀ v, 2^k * y ≠ syrNextLift 3 l v`
   (zero unit preimage on `(ZMod (3^(l+2)))ˣ`).
2. `k = 1, 2, 3` carry zero lift terms, giving exact `syrH y = q^3 * syrH (2^3 * y)`.
3. `k = 4` (`2^4 * y ≡ 4 mod 9`) carries the unique first unit lift `v₄` with `v₄ % 3 = 1`.
4. `k = 6` (`2^6 * y ≡ 7 mod 9`) carries the unique second unit lift `v₆` with `v₆ % 3 = 2`. -/
theorem syrH_seven_mod_nine_annihilation_and_lifts (l : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : (ZMod (3 ^ (l + 2)))ˣ) (hy : y.val.val % 9 = 7) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u2 := twoUnit 3 (l + 2) (by decide)
    (∀ k : ℕ, (k % 2 = 1 ∨ k % 6 = 2) → ∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ k * y ≠ syrNextLift 3 l v) ∧
    (syrH 3 (by decide) q (l + 1) y = q ^ 3 * syrH 3 (by decide) q (l + 1) (u2 ^ 3 * y)) ∧
    (∃ v₄ : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 4 * y = syrNextLift 3 l v₄ ∧ v₄.val.val % 3 = 1 ∧
      syrH 3 (by decide) q (l + 1) (u2 ^ 3 * y) =
        q * syrH 3 (by decide) q (l + 1) (u2 ^ 4 * y) +
          3 * (1 - q) * syrH 3 (by decide) q l v₄) ∧
    (∃ v₆ : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ 6 * y = syrNextLift 3 l v₆ ∧ v₆.val.val % 3 = 2 ∧
      syrH 3 (by decide) q (l + 1) (u2 ^ 5 * y) =
        q * syrH 3 (by decide) q (l + 1) (u2 ^ 6 * y) +
          3 * (1 - q) * syrH 3 (by decide) q l v₆) := by
  intro _ u2
  have hmod : ∀ k : ℕ, (u2 ^ k * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = (2 ^ k * y.val.val) % 9 :=
    fun k => by simpa only [u2] using twoUnit_pow_mul_val_mod_nine l k y
  have hno_lift : ∀ k : ℕ, (k % 2 = 1 ∨ k % 6 = 2) →
      ∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ k * y ≠ syrNextLift 3 l v := fun k hk => by
    have hint := seven_mod_nine_no_unit_preimage_int (y.val.val : ℤ) (by omega) k
    have hm_int : (((u2 ^ k * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 : ℕ) : ℤ) =
        ((2 : ℤ) ^ k * (y.val.val : ℤ)) % 9 := by
      rw [hmod k]; push_cast; rfl
    rcases hk with hodd | h26
    · have h3 : ((2 : ℤ) ^ k * (y.val.val : ℤ)) % 3 = 2 := hint.1 hodd
      exact not_syrNextLift_three_of_mod_nine l (by omega) (by omega)
    · have h9 : ((2 : ℤ) ^ k * (y.val.val : ℤ)) % 9 = 1 := (hint.2 h26).1
      exact not_syrNextLift_three_of_mod_nine l (by omega) (by omega)
  have hstep_zero : ∀ k : ℕ, (k % 2 = 1 ∨ k % 6 = 2) →
      syrH 3 (by decide) q (l + 1) (u2⁻¹ * (u2 ^ k * y)) =
        q * syrH 3 (by decide) q (l + 1) (u2 ^ k * y) := fun k hk => by
    have h := syrH_halving_eq 3 (hp2 := by decide) hq0 hq1 l (u2 ^ k * y)
    have hsum0 : ∑ v : (ZMod (3 ^ (l + 1)))ˣ,
        (if u2 ^ k * y = syrNextLift 3 l v then syrH 3 (by decide) q l v else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hno_lift k hk v]
    rw [hsum0, mul_zero, add_zero] at h
    exact h
  have hcancel : ∀ m : ℕ, u2⁻¹ * (u2 ^ (m + 1) * y) = u2 ^ m * y := fun m => by
    rw [pow_succ' u2 m, mul_assoc, inv_mul_cancel_left]
  have h1 : syrH 3 (by decide) q (l + 1) y = q * syrH 3 (by decide) q (l + 1) (u2 ^ 1 * y) := by
    have h0 := hstep_zero 1 (Or.inl (by norm_num))
    rw [hcancel 0, pow_zero, one_mul] at h0
    exact h0
  have h2 : syrH 3 (by decide) q (l + 1) (u2 ^ 1 * y) =
      q * syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) := by
    simpa [hcancel 1] using hstep_zero 2 (Or.inr (by norm_num))
  have h3 : syrH 3 (by decide) q (l + 1) (u2 ^ 2 * y) =
      q * syrH 3 (by decide) q (l + 1) (u2 ^ 3 * y) := by
    simpa [hcancel 2] using hstep_zero 3 (Or.inl (by norm_num))
  have hex_lift : ∀ k : ℕ, ∀ r3 : ℕ, (r3 = 1 ∨ r3 = 2) →
      (u2 ^ k * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 3 * r3 + 1 →
      ∃ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ k * y = syrNextLift 3 l v ∧ v.val.val % 3 = r3 ∧
        syrH 3 (by decide) q (l + 1) (u2⁻¹ * (u2 ^ k * y)) =
          q * syrH 3 (by decide) q (l + 1) (u2 ^ k * y) +
            3 * (1 - q) * syrH 3 (by decide) q l v := by
    intro k r3 hr3 hm9
    set z := u2 ^ k * y
    set vNat := z.val.val / 3
    have hz_eq : z.val.val = 3 * vNat + 1 := by omega
    have hv_mod3 : vNat % 3 = r3 := by omega
    have hv_lt : vNat < 3 ^ (l + 1) := by
      have hz_lt : z.val.val < 3 ^ (l + 2) := z.val.val_lt
      have : 3 ^ (l + 2) = 3 * 3 ^ (l + 1) := by ring
      omega
    have hv_cop : Nat.Coprime vNat (3 ^ (l + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by
        intro hd; rcases hd with ⟨t, ht⟩; rcases hr3 with rfl | rfl <;> omega)).symm.pow_right (l + 1)
    let v : (ZMod (3 ^ (l + 1)))ˣ := ((ZMod.isUnit_iff_coprime vNat (3 ^ (l + 1))).mpr hv_cop).unit
    have hv_val : v.val.val = vNat := by
      change ((vNat : ZMod (3 ^ (l + 1)))).val = vNat
      exact ZMod.val_natCast_of_lt hv_lt
    have hz_lift : z = syrNextLift 3 l v := by
      apply Units.ext
      change (z : ZMod (3 ^ (l + 2))) = ((3 * v.val.val + 1 : ℕ) : ZMod (3 ^ (l + 2)))
      rw [hv_val, ← hz_eq, ZMod.natCast_zmod_val]
    have huniq : ∀ v' : (ZMod (3 ^ (l + 1)))ˣ, z = syrNextLift 3 l v' ↔ v' = v := fun v' =>
      ⟨fun h' => syrNextLift_injective 3 l (h'.symm.trans hz_lift), fun h' => by rw [h', hz_lift]⟩
    have hhalv := syrH_halving_eq 3 (hp2 := by decide) hq0 hq1 l z
    have hsum_eq : ∑ v' : (ZMod (3 ^ (l + 1)))ˣ,
        (if z = syrNextLift 3 l v' then syrH 3 (by decide) q l v' else 0) =
        syrH 3 (by decide) q l v := by simp [huniq]
    rw [hsum_eq] at hhalv
    exact ⟨v, hz_lift, by rwa [hv_val], by simpa using hhalv⟩
  have hm4 : (u2 ^ 4 * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 4 := by rw [hmod 4]; omega
  have hm6 : (u2 ^ 6 * y : (ZMod (3 ^ (l + 2)))ˣ).val.val % 9 = 7 := by rw [hmod 6]; omega
  obtain ⟨v₄, h4_eq, h4_mod, h4_H⟩ := hex_lift 4 1 (Or.inl rfl) (by omega)
  obtain ⟨v₆, h6_eq, h6_mod, h6_H⟩ := hex_lift 6 2 (Or.inr rfl) (by omega)
  refine ⟨hno_lift, by rw [h1, h2, h3]; ring,
    ⟨v₄, h4_eq, h4_mod, by rwa [hcancel 3] at h4_H⟩,
    ⟨v₆, h6_eq, h6_mod, by rwa [hcancel 5] at h6_H⟩⟩

/-- **Universal `1/40` two-branch algebraic deflection confluence (`∀ M ≥ 2`):**
For any `y, x₄, x₆, x₆₁ : ℤ` representing `f₄⁻¹(y)`, `f₆⁻¹(y)`, and `f₁⁻¹(f₆⁻¹(y))`
(so `3 x₄ + 1 ≡ 16 y`, `3 x₆ + 1 ≡ 64 y mod 3^(M+2)`, and `3 x₆₁ + 1 ≡ 2 x₆ mod 3^(M+1)`):
`x₄ ≡ x₆₁ [ZMOD 3^M] ↔ 80 * y ≡ 2 [ZMOD 3^(M + 2)] ↔ 40 * y ≡ 1 [ZMOD 3^(M + 2)]`. -/
theorem one_fortieth_confluence_all_M (M : ℕ) (_hM : 2 ≤ M)
    {y x₄ x₆ x₆₁ : ℤ}
    (hx₄ : 3 * x₄ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 2)])
    (hx₆ : 3 * x₆ + 1 ≡ 64 * y [ZMOD (3 : ℤ) ^ (M + 2)])
    (hx₆₁ : 3 * x₆₁ + 1 ≡ 2 * x₆ [ZMOD (3 : ℤ) ^ (M + 1)]) :
    (x₄ ≡ x₆₁ [ZMOD (3 : ℤ) ^ M] ↔ 80 * y ≡ 2 [ZMOD (3 : ℤ) ^ (M + 2)]) ∧
    (80 * y ≡ 2 [ZMOD (3 : ℤ) ^ (M + 2)] ↔ 40 * y ≡ 1 [ZMOD (3 : ℤ) ^ (M + 2)]) := by
  have h1 : (3 : ℤ) ^ (M + 2) ∣ 3 * x₄ + 1 - 16 * y := (Int.modEq_iff_dvd.mp hx₄.symm)
  have h2 : (3 : ℤ) ^ (M + 2) ∣ 3 * x₆ + 1 - 64 * y := (Int.modEq_iff_dvd.mp hx₆.symm)
  have h3 : (3 : ℤ) ^ (M + 1) ∣ 3 * x₆₁ + 1 - 2 * x₆ := (Int.modEq_iff_dvd.mp hx₆₁.symm)
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  rcases h3 with ⟨k₃, hk₃⟩
  have hpow2 : (3 : ℤ) ^ (M + 2) = 9 * (3 : ℤ) ^ M := by ring
  have hpow1 : (3 : ℤ) ^ (M + 1) = 3 * (3 : ℤ) ^ M := by ring
  have hrel : 9 * (x₆₁ - x₄) - (80 * y - 2) =
      (3 : ℤ) ^ (M + 2) * (k₃ + 2 * k₂ - 3 * k₁) := by
    rw [hpow2] at hk₁ hk₂ ⊢
    rw [hpow1] at hk₃
    linarith
  have hdvd_iff : (3 : ℤ) ^ (M + 2) ∣ 9 * (x₆₁ - x₄) ↔ (3 : ℤ) ^ (M + 2) ∣ 80 * y - 2 := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q - (k₃ + 2 * k₂ - 3 * k₁), by linarith⟩
    · rintro ⟨q, hq⟩
      exact ⟨q + (k₃ + 2 * k₂ - 3 * k₁), by linarith⟩
  have hcop2 : IsCoprime (2 : ℤ) ((3 : ℤ) ^ (M + 2)) :=
    (show IsCoprime (2 : ℤ) 3 by decide).pow_right
  refine ⟨?_, ?_⟩
  · rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show (2 : ℤ) - 80 * y = -(80 * y - 2) by ring, dvd_neg, ← hdvd_iff, hpow2,
      mul_dvd_mul_iff_left (by norm_num : (9 : ℤ) ≠ 0)]
  · rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      show (2 : ℤ) - 80 * y = 2 * (1 - 40 * y) by ring]
    exact ⟨fun h => hcop2.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩

/-- Unique existence of `y : ZMod (3^(M+2))` satisfying `40 * y = 1`. -/
theorem unique_one_fortieth_zmod (M : ℕ) :
    ∃! y : ZMod (3 ^ (M + 2)), (40 : ZMod (3 ^ (M + 2))) * y = 1 := by
  have hcop : Nat.Coprime 40 (3 ^ (M + 2)) :=
    (show Nat.Coprime 40 3 by decide).pow_right (M + 2)
  have hu : IsUnit (40 : ZMod (3 ^ (M + 2))) :=
    (ZMod.isUnit_iff_coprime 40 (3 ^ (M + 2))).mpr hcop
  refine ⟨↑hu.unit⁻¹, ?_, ?_⟩
  · change (hu.unit : ZMod (3 ^ (M + 2))) * (hu.unit⁻¹ : (ZMod (3 ^ (M + 2)))ˣ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · intro y hy
    have := congrArg (fun z : ZMod (3 ^ (M + 2)) => (↑hu.unit⁻¹ : ZMod (3 ^ (M + 2))) * z) hy
    simpa [← mul_assoc] using this

/-- **`M = 4` (`565 mod 729`) unique two-branch deflection confluence:**
1. `565` is the UNIQUE `y : ZMod 729` with `40 * y = 1`, and is the unique lift of `79 mod 243`
   satisfying `40 * y ≡ 1 mod 729` (with `565 % 9 = 7`).
2. `f₄⁻¹(565) = 3013 ≡ 97 mod 243 ≡ 16 mod 81` (`-1/5 mod 81`, returning to `7 mod 9`).
3. `f₆⁻¹(565) = 12053 ≡ 146 mod 243 ≡ 65 mod 81` (`+1/5 mod 81`).
4. `f₁⁻¹(146) = 97 ≡ 16 mod 81` (returning to the `7 mod 9` annihilated spine and matching
   `f₄⁻¹(565) mod 81` via `one_fortieth_confluence_all_M`). -/
theorem confluence_565_mod_729 :
    ((40 : ZMod 729) * 565 = 1 ∧
      ∀ y : ZMod 729, y.val % 243 = 79 → (40 : ZMod 729) * y = 1 → y = 565) ∧
    (565 % 243 = 79 ∧ 565 % 9 = 7) ∧
    (3 * 3013 + 1 = 16 * 565 ∧ 3013 % 243 = 97 ∧ 97 % 81 = 16 ∧
      (-5 : ZMod 81) * 16 = 1 ∧ 16 % 9 = 7) ∧
    (3 * 12053 + 1 = 64 * 565 ∧ 12053 % 243 = 146 ∧ 146 % 81 = 65 ∧
      (5 : ZMod 81) * 65 = 1) ∧
    (3 * 97 + 1 = 2 * 146 ∧ (3013 : ℤ) ≡ (97 : ℤ) [ZMOD (3 : ℤ) ^ 4]) := by
  have huniq : ∀ y : ZMod 729, (40 : ZMod 729) * y = 1 → y = 565 := fun y hy => by
    have h40 : (40 : ZMod 729) * 565 = 1 := by decide
    calc y = 1 * y := (one_mul y).symm
      _ = (565 * (40 : ZMod 729)) * y := by rw [mul_comm (565 : ZMod 729), h40]
      _ = 565 * ((40 : ZMod 729) * y) := by rw [mul_assoc]
      _ = 565 := by rw [hy, mul_one]
  have hconf := (one_fortieth_confluence_all_M 4 (by norm_num)
    (y := 565) (x₄ := 3013) (x₆ := 12053) (x₆₁ := 8035)
    (by decide) (by decide) (by decide))
  have _ : (3013 : ℤ) ≡ (8035 : ℤ) [ZMOD (3 : ℤ) ^ 4] :=
    (hconf.1.trans hconf.2).mpr (by decide)
  exact ⟨⟨by decide, fun y _ hy => huniq y hy⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by decide⟩,
    ⟨by norm_num, by decide⟩⟩

end CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase

/- APAF Bioinformatics | KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase.lean | Approved | 2026-12-28 -/
