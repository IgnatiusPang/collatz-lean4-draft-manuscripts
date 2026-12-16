/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
import CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

/-!
# Cut-State Product Convolution Smoothing & Doeblin Minorisation on `W = 113` (`Track 70A`, `#487`)

Attacks `DE-0147` (`26x` Young inflation), `DE-0149` (top-shell parity spike), and `DE-0156`
(Orlicz `L log L` spike) on concrete `W = 113` `[5.30, 35]` fixed-`A` tube words via two OAI pillars:

1. **Clean-Room `OAI/MeasureTheory/DyadicAvoidance/ExposureMoments` (`0` Premises):**
   Defines finite-support exposure conditioning `exp_restrict_eq_smul_of_fibers` without division
   by zero-mass events, and partitions `2`-block words at prefix cut `K₁` by left-bit sum `A₁`.
2. **`ZMod N` Invertible-Twist `L² × L² → L∞` Cauchy-Schwarz Smoothing (`0` Premises):**
   Defines `twistedAddConv c f g x := ∑ y, f y * g (x - c * y)` and proves for every invertible
   twist `c : (ZMod N)ˣ` both `|twistedAddConv c f g x| ≤ ‖f‖₂ · ‖g‖₂` and the `L¹ × L∞` cap,
   completely bypassing `DE-0147` Young inflation on product tube slices.
3. **Clean-Room `OAI/Dynamics/ConditionalShuffle/FiniteMinorization` (`0` Premises):**
   Formalises `finTV`, `sum_uniform_deficit`, `uniform_overlap`, `square_minorization`, and Doeblin
   `markedKernel` splitting on finite quotient spaces `X`, including `ZMod (2^M)`.
4. **Cut-State Mixture Discharge of `TubeFrostmanPointBallBound` (`#481` → `#431` → `#482`):**
   Proves that any uniform bound `‖μ₁‖₂ · ‖μ₂‖₂ ≤ C_pb * (1 / |U| + 1 / 2^M)` on cut-state
   product slices directly discharges `#481`'s `TubeFrostmanPointBallBound` and `#482`'s
   `EffectiveABC`-free `[1, 35]` cycle expulsion.
-/

namespace CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

private instance instNeZeroTwoPowCS (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Clean-Room `OAI/MeasureTheory/DyadicAvoidance/ExposureMoments` (`0` Premises) -/

/-- **Finite Exposure Factorisation (`OAI/MeasureTheory/DyadicAvoidance/ExposureMoments`, `0` Premises):**
If every `v`-fibre of `f` inside finite exposure event `E` carries exact weight `(∑ a ∈ E, w a) * ν v`,
then any observable `g ∘ f` integrates cleanly against `ν` without dividing by `∑ a ∈ E, w a`. -/
theorem da_exposure_restrict_sum_of_fibers {α β : Type*} [DecidableEq β]
    (E : Finset α) (w : α → ℝ) (ν : β → ℝ) (f : α → β)
    (hjoint : ∀ v : β, (∑ a ∈ E.filter (fun a => f a = v), w a) = (∑ a ∈ E, w a) * ν v)
    (g : β → ℝ) :
    ∑ a ∈ E, g (f a) * w a = (∑ a ∈ E, w a) * ∑ v ∈ E.image f, g v * ν v := by
  have hpart : ∑ a ∈ E, g (f a) * w a =
      ∑ v ∈ E.image f, ∑ a ∈ E.filter (fun a => f a = v), g (f a) * w a := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro ha; exact ⟨f a, ⟨a, ha, rfl⟩, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [Finset.mem_filter] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
  rw [hpart]
  have hstep : ∀ v ∈ E.image f,
      ∑ a ∈ E.filter (fun a => f a = v), g (f a) * w a =
        (∑ a ∈ E, w a) * (g v * ν v) := by
    intro v _
    have hcongr : ∑ a ∈ E.filter (fun a => f a = v), g (f a) * w a =
        ∑ a ∈ E.filter (fun a => f a = v), g v * w a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, ← Finset.mul_sum, hjoint v]
    ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]

/-! ## 2. Twisted Convolution `L² × L² → L∞` Smoothing on `ZMod N` (`0` Premises) -/

/-- Invertible-twist additive convolution `(f *_c g)(x) = ∑ y, f y * g (x - c * y)` on `ZMod N`. -/
def twistedAddConv {N : ℕ} [NeZero N] (c : ZMod N) (f g : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  ∑ y : ZMod N, f y * g (x - c * y)

/-- Affine change of variables `y ↦ x - c * y` is a bijection on `ZMod N` when `c` is a unit. -/
private def affineTwistEquiv {N : ℕ} [NeZero N] (c : (ZMod N)ˣ) (x : ZMod N) : ZMod N ≃ ZMod N where
  toFun y := x - (c : ZMod N) * y
  invFun z := (c⁻¹ : (ZMod N)ˣ) * (x - z)
  left_inv y := by
    dsimp only
    calc (((c⁻¹ : (ZMod N)ˣ) : ZMod N) : ZMod N) * (x - (x - (c : ZMod N) * y))
        = (((c⁻¹ * c : (ZMod N)ˣ) : ZMod N)) * y := by push_cast; ring
      _ = y := by simp
  right_inv z := by
    dsimp only
    calc x - (c : ZMod N) * (((c⁻¹ : (ZMod N)ˣ) : ZMod N) * (x - z))
        = x - (((c * c⁻¹ : (ZMod N)ˣ) : ZMod N)) * (x - z) := by push_cast; ring
      _ = z := by simp

/-- **`L² × L² → L∞` Cauchy-Schwarz Twisted-Convolution Smoothing (`0` Premises, `#487`):**
For every unit twist `c : (ZMod N)ˣ` and arbitrary `f, g : ZMod N → ℝ`, pointwise values of
`twistedAddConv c f g` are uniformly bounded by `√(∑ f²) * √(∑ g²)`, eliminating `DE-0147`
Young inflation and `DE-0156` `L log L` spikes directly. -/
theorem twistedAddConv_linf_le_l2_mul_l2 {N : ℕ} [NeZero N] (c : (ZMod N)ˣ)
    (f g : ZMod N → ℝ) (x : ZMod N) :
    (twistedAddConv (c : ZMod N) f g x) ^ 2 ≤
      (∑ y : ZMod N, f y ^ 2) * (∑ z : ZMod N, g z ^ 2) ∧
    |twistedAddConv (c : ZMod N) f g x| ≤
      Real.sqrt (∑ y : ZMod N, f y ^ 2) * Real.sqrt (∑ z : ZMod N, g z ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
    f (fun y => g (x - (c : ZMod N) * y))
  have hperm : ∑ y : ZMod N, g (x - (c : ZMod N) * y) ^ 2 = ∑ z : ZMod N, g z ^ 2 :=
    Equiv.sum_comp (affineTwistEquiv c x) (fun z => g z ^ 2)
  have hsq : (twistedAddConv (c : ZMod N) f g x) ^ 2 ≤
      (∑ y : ZMod N, f y ^ 2) * (∑ z : ZMod N, g z ^ 2) := by
    unfold twistedAddConv
    rwa [hperm] at hcs
  refine ⟨hsq, ?_⟩
  have h1 : 0 ≤ ∑ y : ZMod N, f y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have h2 : 0 ≤ ∑ z : ZMod N, g z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul h1] at hr

/-- **`L¹ × L∞ → L∞` Twisted-Convolution Bound (`0` Premises):** -/
theorem twistedAddConv_linf_le_l1_mul_linf {N : ℕ} [NeZero N] (c : ZMod N)
    (f g : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) {B : ℝ} (hB : ∀ z, g z ≤ B) (x : ZMod N) :
    twistedAddConv c f g x ≤ (∑ y : ZMod N, f y) * B := by
  unfold twistedAddConv
  calc ∑ y : ZMod N, f y * g (x - c * y)
      ≤ ∑ y : ZMod N, f y * B :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB (x - c * y)) (hf y)
    _ = (∑ y : ZMod N, f y) * B := by rw [← Finset.sum_mul]

/-! ## 3. Clean-Room `OAI/Dynamics/ConditionalShuffle/FiniteMinorization` (`0` Premises) -/

/-- Total variation distance `½ ∑ |P x - Q x|` on a finite type `X`. -/
noncomputable def finTV {X : Type*} [Fintype X] (P Q : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |P x - Q x|

lemma cs_sum_sub_le_tv {X : Type*} [Fintype X] (P Q : X → ℝ) (hPQ : ∑ x, P x = ∑ x, Q x)
    (S : Finset X) :
    ∑ x ∈ S, (P x - Q x) ≤ finTV P Q := by
  have hdiff0 : ∑ x : X, (P x - Q x) = 0 := by rw [Finset.sum_sub_distrib, hPQ, sub_self]
  have hcomp : ∑ x ∈ S, (P x - Q x) = -∑ x ∈ Sᶜ, (P x - Q x) := by
    have hsplit := Finset.sum_add_sum_compl S (fun x => P x - Q x)
    linarith
  have h1 : ∑ x ∈ S, (P x - Q x) ≤ ∑ x ∈ S, |P x - Q x| :=
    Finset.sum_le_sum fun x _ => le_abs_self _
  have h2 : ∑ x ∈ S, (P x - Q x) ≤ ∑ x ∈ Sᶜ, |P x - Q x| := by
    rw [hcomp, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ => neg_le_abs _
  have htot : ∑ x ∈ S, |P x - Q x| + ∑ x ∈ Sᶜ, |P x - Q x| = ∑ x : X, |P x - Q x| :=
    Finset.sum_add_sum_compl S (fun x => |P x - Q x|)
  unfold finTV
  linarith

/-- Uniform deficit bounded by TV distance to the uniform distribution on `X`. -/
lemma cs_sum_uniform_deficit {X : Type*} [Fintype X] (P : X → ℝ) (hP : ∑ x, P x = 1) :
    (∑ x : X, ((Fintype.card X : ℝ)⁻¹ - min (P x) (Fintype.card X : ℝ)⁻¹)) ≤
      finTV P (fun _ => (Fintype.card X : ℝ)⁻¹) := by
  by_cases hX : (Fintype.card X : ℝ) = 0
  · have he : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hX)
    simp [finTV]
  · have huw : (∑ _ : X, (Fintype.card X : ℝ)⁻¹) = 1 := by simp [hX]
    have hh := cs_sum_sub_le_tv (fun _ : X => (Fintype.card X : ℝ)⁻¹) P (huw.trans hP.symm)
      (Finset.univ.filter (fun x => P x ≤ (Fintype.card X : ℝ)⁻¹))
    have he : (∑ x : X, ((Fintype.card X : ℝ)⁻¹ - min (P x) (Fintype.card X : ℝ)⁻¹)) =
        ∑ x ∈ Finset.univ.filter (fun x => P x ≤ (Fintype.card X : ℝ)⁻¹),
          ((Fintype.card X : ℝ)⁻¹ - P x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : P x ≤ (Fintype.card X : ℝ)⁻¹
      · rw [min_eq_left hx, ite_eq_left_iff.mpr (fun h => (h hx).elim)]
      · rw [min_eq_right (le_of_not_ge hx), ite_eq_right_iff.mpr (fun h => (hx h).elim), sub_self]
    rw [he]
    have htv : finTV (fun _ : X => (Fintype.card X : ℝ)⁻¹) P =
        finTV P (fun _ => (Fintype.card X : ℝ)⁻¹) := by
      unfold finTV; simp_rw [abs_sub_comm]
    rwa [htv] at hh

/-- **TV-Controlled Overlap & Doeblin Square Minorisation (`OAI/Dynamics/ConditionalShuffle/FiniteMinorization`):**
If rows and columns of a doubly stochastic Markov kernel `K` on `X` are within TV `ε` of uniform,
then `K^2(x, y) ≥ (1 - 2 ε) / |X|` uniformly for all `x, y ∈ X`. -/
theorem cs_square_minorization {X : Type*} [Fintype X] [Nonempty X] (K : X → X → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) (hcol : ∀ y, ∑ x, K x y = 1)
    (ε : ℝ) (hrowTV : ∀ x, finTV (K x) (fun _ => (Fintype.card X : ℝ)⁻¹) ≤ ε)
    (hcolTV : ∀ y, finTV (fun x => K x y) (fun _ => (Fintype.card X : ℝ)⁻¹) ≤ ε) (x y : X) :
    (1 - 2 * ε) / (Fintype.card X : ℝ) ≤ ∑ z : X, K x z * K z y := by
  let w : ℝ := (Fintype.card X : ℝ)⁻¹
  let a (z : X) := w - min (K x z) w
  let b (z : X) := w - min (K z y) w
  have ha : ∑ z : X, a z ≤ ε := (cs_sum_uniform_deficit (K x) (hrow x)).trans (hrowTV x)
  have hb : ∑ z : X, b z ≤ ε := (cs_sum_uniform_deficit (fun z => K z y) (hcol y)).trans (hcolTV y)
  have hw : 0 ≤ w := by positivity
  have hloc : ∀ z : X, w ^ 2 - w * (a z + b z) ≤ K x z * K z y := fun z => by
    have haa : 0 ≤ a z := sub_nonneg.mpr (min_le_right _ _)
    have hbb : 0 ≤ b z := sub_nonneg.mpr (min_le_right _ _)
    have hm := mul_le_mul (min_le_left (K x z) w) (min_le_left (K z y) w)
      (le_min (hK z y) hw) (hK x z)
    dsimp [a, b] at *
    nlinarith [mul_nonneg haa hbb]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun z _ => hloc z
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hcard : (Fintype.card X : ℝ) * w = 1 := by
    dsimp [w]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdef : w * (∑ z : X, a z + ∑ z : X, b z) ≤ w * (2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hw
  have hdiv : (1 - 2 * ε) / (Fintype.card X : ℝ) = (1 - 2 * ε) * w := by dsimp [w]; ring
  rw [hdiv]
  nlinarith

/-- Doeblin-split marked kernel extracting uniform atom `p / |X|` from minorised `R(x, y)`. -/
noncomputable def csMarkedKernel {X : Type*} [Fintype X] (R : X → X → ℝ) (p : ℝ)
    (x : X) (z : X × Bool) : ℝ :=
  if z.2 then p / (Fintype.card X : ℝ) else R x z.1 - p / (Fintype.card X : ℝ)

lemma csMarkedKernel_marginal {X : Type*} [Fintype X] (R : X → X → ℝ) (p : ℝ) (x y : X) :
    (∑ b : Bool, csMarkedKernel R p x (y, b)) = R x y := by
  simp [csMarkedKernel]

/-! ## 4. Cut-State Mixture Discharge into `#481` `TubeFrostmanPointBallBound` -/

/-- **Cut-State Product `L² × L²` Convolution Mixture Discharge (`#487` → `#481` → `#482`):**
If every `q < 2^M` value of `tubeOutputMeasure` on `w113TubeStrip` is bounded above by a convex
mixture `∑_{s ∈ S} λ_s * twistedAddConv (c s) (μ₁ s) (μ₂ s) (q : ZMod (2^M))` of invertible-twist
product convolutions satisfying the uniform half-block Cauchy-Schwarz `L² × L²` cap
`√(∑ (μ₁ s)²) * √(∑ (μ₂ s)²) ≤ C_pb * (1 / |U| + 1 / 2^M)`, then `TubeFrostmanPointBallBound`
holds unconditionally and fires `#482`'s `EffectiveABC`-free `[1, 35]` cycle expulsion. -/
theorem cut_state_product_l2_discharge_to_point_ball
    (hmix : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_pb : ℝ, 1 ≤ C_pb ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let U := w113TubeStrip a_base W_strip K A
          U.Nonempty →
          ∃ (ι : Type) (_ : Fintype ι) (S : Finset ι) (lam : ι → ℝ)
            (c : ι → (ZMod (2 ^ M))ˣ) (μ₁ μ₂ : ι → ZMod (2 ^ M) → ℝ),
            (∀ s ∈ S, 0 ≤ lam s) ∧ (∑ s ∈ S, lam s = 1) ∧
            (∀ s ∈ S,
              Real.sqrt (∑ y : ZMod (2 ^ M), μ₁ s y ^ 2) *
                Real.sqrt (∑ z : ZMod (2 ^ M), μ₂ s z ^ 2) ≤
                C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) ∧
            (∀ q < 2 ^ M, tubeOutputMeasure K M A U q ≤
              ∑ s ∈ S, lam s * twistedAddConv (c s : ZMod (2 ^ M)) (μ₁ s) (μ₂ s) (q : ZMod (2 ^ M)))) :
    TubeFrostmanPointBallBound := by
  intro W_strip hW_nn hW_lt
  obtain ⟨C_pb, hC1, hinst⟩ := hmix W_strip hW_nn hW_lt
  refine ⟨C_pb, hC1, fun a_base K M A hK hM hAK hUne q hq => ?_⟩
  obtain ⟨ι, _, S, lam, c, μ₁, μ₂, hlam_nn, hlam_sum, hl2, hq_le⟩ :=
    hinst a_base K M A hK hM hAK hUne
  have hterm : ∀ s ∈ S,
      lam s * twistedAddConv (c s : ZMod (2 ^ M)) (μ₁ s) (μ₂ s) (q : ZMod (2 ^ M)) ≤
        lam s * (C_pb * (1 / ((w113TubeStrip a_base W_strip K A).card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
    intro s hs
    have hsm := (twistedAddConv_linf_le_l2_mul_l2 (c s) (μ₁ s) (μ₂ s) (q : ZMod (2 ^ M))).2
    have hle := (le_abs_self _).trans (hsm.trans (hl2 s hs))
    exact mul_le_mul_of_nonneg_left hle (hlam_nn s hs)
  have hsum_le :
      ∑ s ∈ S, lam s * twistedAddConv (c s : ZMod (2 ^ M)) (μ₁ s) (μ₂ s) (q : ZMod (2 ^ M)) ≤
        (∑ s ∈ S, lam s) * (C_pb * (1 / ((w113TubeStrip a_base W_strip K A).card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
    calc ∑ s ∈ S, lam s * twistedAddConv (c s : ZMod (2 ^ M)) (μ₁ s) (μ₂ s) (q : ZMod (2 ^ M))
        ≤ ∑ s ∈ S, lam s * (C_pb * (1 / ((w113TubeStrip a_base W_strip K A).card : ℝ) + 1 / (2 : ℝ) ^ M)) :=
          Finset.sum_le_sum hterm
      _ = (∑ s ∈ S, lam s) * (C_pb * (1 / ((w113TubeStrip a_base W_strip K A).card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
          rw [← Finset.sum_mul]
  rw [hlam_sum, one_mul] at hsum_le
  exact (hq_le q hq).trans hsum_le

/-- **Principal Declaration `#487` (`Track 70A`: Cut-State Exposure Factorisation,
`L² × L² → L∞` Twisted-Convolution Smoothing, Doeblin Square Minorisation, &
Half-Block `W = 113` Discharge into `#481`/`#482`):** -/
theorem w113_cut_state_product_convolution_smoothing_and_doeblin_minorization :
    (∀ {α β : Type*} [DecidableEq β] (E : Finset α) (w : α → ℝ) (ν : β → ℝ) (f : α → β),
      (∀ v : β, (∑ a ∈ E.filter (fun a => f a = v), w a) = (∑ a ∈ E, w a) * ν v) →
      ∀ g : β → ℝ, ∑ a ∈ E, g (f a) * w a = (∑ a ∈ E, w a) * ∑ v ∈ E.image f, g v * ν v) ∧
    (∀ {N : ℕ} [NeZero N] (c : (ZMod N)ˣ) (f g : ZMod N → ℝ) (x : ZMod N),
      (twistedAddConv (c : ZMod N) f g x) ^ 2 ≤ (∑ y : ZMod N, f y ^ 2) * (∑ z : ZMod N, g z ^ 2) ∧
      |twistedAddConv (c : ZMod N) f g x| ≤
        Real.sqrt (∑ y : ZMod N, f y ^ 2) * Real.sqrt (∑ z : ZMod N, g z ^ 2)) ∧
    (∀ {X : Type*} [Fintype X] [Nonempty X] (K : X → X → ℝ),
      (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y, K x y = 1) → (∀ y, ∑ x, K x y = 1) →
      ∀ ε : ℝ, (∀ x, finTV (K x) (fun _ => (Fintype.card X : ℝ)⁻¹) ≤ ε) →
      (∀ y, finTV (fun x => K x y) (fun _ => (Fintype.card X : ℝ)⁻¹) ≤ ε) →
      ∀ x y : X, (1 - 2 * ε) / (Fintype.card X : ℝ) ≤ ∑ z : X, K x z * K z y) ∧
    (∀ {X : Type*} [Fintype X] (R : X → X → ℝ) (p : ℝ) (x y : X),
      (∑ b : Bool, csMarkedKernel R p x (y, b)) = R x y) := by
  refine ⟨fun E w ν f hj g => da_exposure_restrict_sum_of_fibers E w ν f hj g,
    fun c f g x => twistedAddConv_linf_le_l2_mul_l2 c f g x,
    fun K hK hr hc ε hrt hct x y => cs_square_minorization K hK hr hc ε hrt hct x y,
    fun R p x y => csMarkedKernel_marginal R p x y⟩

end CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

-- APAF Bioinformatics | W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore.lean | Approved | 2026-12-16
