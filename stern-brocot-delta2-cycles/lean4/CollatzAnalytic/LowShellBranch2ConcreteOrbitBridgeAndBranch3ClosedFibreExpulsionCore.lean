/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore
import CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore
import CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

/-!
# Low-Shell Branch-2 Concrete Orbit Bridge & Branch-3 Closed-Fibre Impossibility (`Track 77D`, `#520`)

Closes the orbit-step bridge for `#516`'s Branch 2 and proves algebraic impossibility of closed
monochromatic fibres in Branch 3:

1. **Concrete Orbit-Step Bridge (`0` Extra Premises, `#516` → `#376` + `#501`):**
   `low_shell_branch2_concrete_orbit_bridge_expulsion`: given excursion-start injection
   `τ : Fin E → Finset.range S` with excursion-step contiguity `τ (shift 1 e) = (τ e + L e) % S`
   and band containment `∀ e ∈ S_band, ∀ j < L e, iterShortcut (τ e + j) x_min ≤ 35 * x_min`,
   proves that every deep-run excursion `e ∈ I_deep` (`hoverBoxScale x_min 35 + 128` steps)
   injects into the concrete `[x_min, 35 * x_min]` deep-residence orbit set `I_deep_orbit`, and
   wires `S_esc = ∅` cleanly against `#517` (`W113BohrBallCollisionL2Bound`) + `#376` + `#501`.
2. **Branch-3 Closed Monochromatic Fibre Impossibility (`0` Premises):**
   `monochromatic_closed_fibre_impossible`: proves that no `S ⊆ ℕ` with `|S| ≥ 2` can be closed
   (`f(S) ⊆ S`) under `2^{L_*} * f(x) = 3^{K_*} * x + C` (`L_* ≥ 1`), via pigeonhole cycle extraction,
   `#516`'s iterated homothety, and `2^{r L_*} ≠ 3^{r K_*}`.
3. **Forced Chain Exit & Unified Branch-3 Fibre Cap (`0` Premises):**
   `monochromatic_chain_forced_exit_and_unified_fibre_cap`: deduces `r ≤ 1 + Nat.log 2 X₀ / L_*`
   for every non-trivial monochromatic chain in `[X₀, 2 * X₀)` alongside `#512` + `#516` fibre caps.
-/

namespace CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore
open CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore
open CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore
open CollatzAnalytic.LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore
open CollatzAnalytic.LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore
open CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore
open CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

/-! ## 1. Branch-2 Concrete Orbit-Step Bridge (`#516` → `#376` + `#501`) -/

private def cumExcursionLen {E : ℕ} (hE : 1 ≤ E) (L : Fin E → ℕ) (e : Fin E) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cumExcursionLen hE L e r + L (cyclicShiftRight E hE r e)

private lemma cumExcursionLen_ge_steps {E : ℕ} (hE : 1 ≤ E) (L : Fin E → ℕ)
    (hL : ∀ e, 1 ≤ L e) (e : Fin E) :
    ∀ r : ℕ, r ≤ cumExcursionLen hE L e r
  | 0 => le_refl 0
  | r + 1 => by
      have ih := cumExcursionLen_ge_steps hE L hL e r
      have h1 := hL (cyclicShiftRight E hE r e)
      dsimp [cumExcursionLen]
      omega

private lemma cyclicShiftRight_add {E : ℕ} (hE : 1 ≤ E) (a b : ℕ) (e : Fin E) :
    cyclicShiftRight E hE (a + b) e = cyclicShiftRight E hE b (cyclicShiftRight E hE a e) := by
  apply Fin.ext
  dsimp only [cyclicShiftRight]
  rw [Nat.add_mod ((e.1 + a) % E) b E, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma tau_cyclicShiftRight_eq {E S : ℕ} (hE : 1 ≤ E) (hS : 1 ≤ S)
    (τ : Fin E → ℕ) (hτ_lt : ∀ e, τ e < S) (L : Fin E → ℕ)
    (hcontig : ∀ e : Fin E, τ (cyclicShiftRight E hE 1 e) = (τ e + L e) % S)
    (e : Fin E) :
    ∀ r : ℕ, τ (cyclicShiftRight E hE r e) = (τ e + cumExcursionLen hE L e r) % S
  | 0 => by
      have h0 : cyclicShiftRight E hE 0 e = e := by
        apply Fin.ext; exact Nat.mod_eq_of_lt e.isLt
      rw [h0, cumExcursionLen, add_zero, Nat.mod_eq_of_lt (hτ_lt e)]
  | r + 1 => by
      have ih := tau_cyclicShiftRight_eq hE hS τ hτ_lt L hcontig e r
      have hcomp : cyclicShiftRight E hE (r + 1) e =
          cyclicShiftRight E hE 1 (cyclicShiftRight E hE r e) :=
        cyclicShiftRight_add hE r 1 e
      rw [hcomp, hcontig, ih, cumExcursionLen]
      rw [Nat.add_mod ((τ e + cumExcursionLen hE L e r) % S) _ S, Nat.mod_mod, ← Nat.add_mod,
        add_assoc]

private lemma iterShortcut_le_35_on_cumLen {E S x_min : ℕ} (hE : 1 ≤ E) (hS : 1 ≤ S)
    (hcyc : iterShortcut S x_min = x_min)
    (τ : Fin E → ℕ) (hτ_lt : ∀ e, τ e < S) (L : Fin E → ℕ)
    (hcontig : ∀ e : Fin E, τ (cyclicShiftRight E hE 1 e) = (τ e + L e) % S)
    (S_band : Finset (Fin E))
    (hband_step : ∀ e ∈ S_band, ∀ j < L e, (iterShortcut (τ e + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
    (e : Fin E) :
    ∀ r : ℕ, (∀ q < r, cyclicShiftRight E hE q e ∈ S_band) →
      ∀ d < cumExcursionLen hE L e r,
        (iterShortcut (τ e + d) x_min : ℝ) ≤ 35 * (x_min : ℝ)
  | 0, _, d, hd => by dsimp [cumExcursionLen] at hd; omega
  | r + 1, hall, d, hd => by
      by_cases hdr : d < cumExcursionLen hE L e r
      · exact iterShortcut_le_35_on_cumLen hE hS hcyc τ hτ_lt L hcontig S_band hband_step e r
          (fun q hq => hall q (by omega)) d hdr
      · have hd_ge : cumExcursionLen hE L e r ≤ d := Nat.le_of_not_lt hdr
        set j := d - cumExcursionLen hE L e r
        have hj_lt : j < L (cyclicShiftRight E hE r e) := by
          dsimp [cumExcursionLen] at hd
          omega
        have hd_eq : d = cumExcursionLen hE L e r + j := (Nat.add_sub_cancel' hd_ge).symm
        have hmod_eq : (τ e + d) % S = (τ (cyclicShiftRight E hE r e) + j) % S := by
          rw [tau_cyclicShiftRight_eq hE hS τ hτ_lt L hcontig e r, hd_eq,
            Nat.add_mod ((τ e + cumExcursionLen hE L e r) % S) j S, Nat.mod_mod, ← Nat.add_mod,
            add_assoc]
        have hper1 := iterShortcut_periodic_mod hcyc (τ e + d)
        have hper2 := iterShortcut_periodic_mod hcyc (τ (cyclicShiftRight E hE r e) + j)
        rw [hper1, hmod_eq, ← hper2]
        exact hband_step (cyclicShiftRight E hE r e) (hall r (Nat.lt_succ_self r)) j hj_lt

/-- **Branch-2 Concrete Orbit-Step Bridge & `[1, 35]` Expulsion (`0` Extra Premises, `#520`):**
1. Extracts the concrete `[x_min, 35 * x_min]` deep-residence orbit set `I_deep_orbit` and proves
   unconditionally `I_deep.card ≤ I_deep_orbit.card` from excursion-step contiguity.
2. Wires `#516` + `#517` + `#501` + `#376` to conclude that either linear `Ω(S)` Pinsker KL collapse
   fires, OR `S_esc = ∅` (forcing `S < S₀` when exit-free `[x_min, 35 * x_min]` or `S ≤ (|E_low| + 2 |E_hov|) * (k₀ + 128) + C_135 S^{0.9794}`),
   OR `I_deep_orbit` has linear `Ω(S)` density with `1 ≤ |S_esc|` and `I_long.Nonempty`. -/
theorem low_shell_branch2_concrete_orbit_bridge_expulsion
    (hball : W113BohrBallCollisionL2Bound) (hmu : TwoThreeLogIrrationalityExponentTwo)
    {E S x_min : ℕ} (hE : 1 ≤ E) (hS : 1 ≤ S) (hx3 : 3 ≤ x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min)
    (τ : Fin E → ℕ) (hτ_lt : ∀ e, τ e < S) (hτ_inj : Function.Injective τ)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ S)
    (hcontig : ∀ e : Fin E, τ (cyclicShiftRight E hE 1 e) = (τ e + L e) % S)
    (hcov : ∀ t < S, ∃ e : Fin E, ∃ j < L e, t = (τ e + j) % S)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    (hh_ret : ∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2)
    (hband_step : ∀ e : Fin E, h e ≤ Real.log (35 / 2 : ℝ) / Real.log 2 →
      ∀ j < L e, (iterShortcut (τ e + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
    {c_h : ℝ} (hch : 0 < c_h)
    (hE_dense : (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (S : ℝ) ≤ (E : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
    let k₀ := hoverBoxScale x_min 35
    let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
    let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
    let I_deep := S_band.filter (fun e => ∀ j < k₀ + 128, cyclicShiftRight E hE j e ∈ S_band)
    let I_long := S_band.filter (fun e => ∀ j < 2 * (k₀ + 128), cyclicShiftRight E hE j e ∈ S_band)
    let I_deep_orbit := (Finset.range S).filter (fun t =>
      ∀ j < k₀ + 128, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
    I_deep.card ≤ I_deep_orbit.card ∧
    ((((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (S : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      (S_esc = ∅ ∧ ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
        let E_low := (Finset.range S).filter (fun t =>
          10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
        let E_hov := hoverExitSet S x_min (53 / 10) 35
        (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
            ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
        (E_low = ∅ → E_hov = ∅ → S < S₀)) ∨
      (1 ≤ S_esc.card ∧
        (c_h / (2 * log35_2)) * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) ∧
        I_long.Nonempty ∧
        (∀ {C_res θ : ℝ}, 0 < C_res → θ < 1 →
          (I_deep_orbit.card : ℝ) ≤ C_res * (S : ℝ) ^ θ →
          (S : ℝ) ≤ (C_res / (c_h / (2 * log35_2))) ^ (1 / (1 - θ))))) := by
  intro p₀ log35_2 k₀ S_esc S_band I_deep I_long I_deep_orbit
  have hk₀_pos : 1 ≤ k₀ := by dsimp [k₀, hoverBoxScale]; omega
  have hmaps : Set.MapsTo τ (I_deep : Set (Fin E)) (I_deep_orbit : Set ℕ) := by
    intro e he
    have hef := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hτ_lt e), fun j hj => ?_⟩)
    refine ⟨by exact_mod_cast hmin (τ e + j), ?_⟩
    have hj_cum : j < cumExcursionLen hE L e (k₀ + 128) :=
      lt_of_lt_of_le hj (cumExcursionLen_ge_steps hE L hL e (k₀ + 128))
    exact iterShortcut_le_35_on_cumLen hE hS hcyc τ hτ_lt L hcontig S_band
      (fun e' he' => hband_step e' (Finset.mem_filter.mp he').2) e (k₀ + 128) hef.2 j hj_cum
  have hcard_bridge : I_deep.card ≤ I_deep_orbit.card :=
    Finset.card_le_card_of_injOn τ hmaps fun a _ b _ hab => hτ_inj hab
  refine ⟨hcard_bridge, ?_⟩
  rcases low_shell_branch2_deep_run_or_pinsker_dichotomy hE hS hk₀_pos L K hL hL_sum hK h
      hh_nn hh_skew hh_ret hch hE_dense with
    hkl | hS_empty | ⟨hS1, hI_lb, hlong_ne, hcap⟩
  · exact Or.inl hkl
  · right; left
    refine ⟨hS_empty, ?_⟩
    have hband_all : ∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
        (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ) := by
      intro t
      refine ⟨by exact_mod_cast hmin t, ?_⟩
      obtain ⟨e, j, hj, ht_eq⟩ := hcov (t % S) (Nat.mod_lt t hS)
      have he_le : h e ≤ log35_2 := by
        by_contra hlt
        have he_esc : e ∈ S_esc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩
        exact Finset.notMem_empty e (hS_empty ▸ he_esc)
      have hper1 := iterShortcut_periodic_mod hcyc t
      have hper2 := iterShortcut_periodic_mod hcyc (τ e + j)
      rw [hper1, ht_eq, ← hper2]
      exact hband_step e he_le j hj
    obtain ⟨C_135, S₀, hC135, hS0, hexp⟩ :=
      (w113_bohr_ball_pointwise_and_l2_discharges_1_35_expulsion.2.2.2 hball).2 hmu
    exact ⟨C_135, S₀, hC135, hS0, hexp S x_min hS hx3 hcyc hprim hband_all⟩
  · right; right
    have hI_orb_lb : (c_h / (2 * log35_2)) * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) :=
      hI_lb.trans (by exact_mod_cast hcard_bridge)
    refine ⟨hS1, hI_orb_lb, hlong_ne, ?_⟩
    intro C_res θ hCres hθ hcap_orb
    exact hcap hCres hθ ((by exact_mod_cast hcard_bridge : (I_deep.card : ℝ) ≤ (I_deep_orbit.card : ℝ)).trans hcap_orb)

/-! ## 2. Branch-3 Closed Monochromatic Fibre Impossibility & Forced Exit Cap (`0` Premises) -/

private lemma two_pow_ne_three_pow_of_pos {a b : ℕ} (ha : 1 ≤ a) :
    (2 : ℤ) ^ a ≠ (3 : ℤ) ^ b := by
  intro heq
  have hnat : 2 ^ a = 3 ^ b := by exact_mod_cast heq
  have h2_mod : 2 ^ a % 2 = 0 := by
    have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
    rw [ha1, pow_add]; omega
  have h3_mod : 3 ^ b % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  omega

/-- **Branch-3 Closed Monochromatic Fibre Impossibility (`0` Premises, `#520`):**
No finite set `S` of cardinality `≥ 2` can be invariant (`f(S) ⊆ S`) under a single monochromatic
affine return map `2^{L_*} * f(x) = 3^{K_*} * x + C` with `L_* ≥ 1`. -/
theorem monochromatic_closed_fibre_impossible {L_star K_star C : ℕ} (hL1 : 1 ≤ L_star)
    (S : Finset ℕ) (hS2 : 2 ≤ S.card) (f : ℕ → ℕ)
    (hclosed : ∀ x ∈ S, f x ∈ S)
    (hstep : ∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) : False := by
  have hfinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := fun x hx y hy hfeq => by
    have hsx := hstep x hx
    have hsy := hstep y hy
    rw [hfeq] at hsx
    have h3pos : 0 < 3 ^ K_star := pow_pos (by decide) K_star
    exact Nat.mul_left_cancel h3pos (by omega)
  have hfix_uniq : ∀ x ∈ S, ∀ y ∈ S, f x = x → f y = y → x = y := fun x hx y hy hfx hfy => by
    have hsx : (2 : ℤ) ^ L_star * (x : ℤ) = (3 : ℤ) ^ K_star * (x : ℤ) + (C : ℤ) := by
      have h1 := hstep x hx
      rw [hfx] at h1
      exact_mod_cast h1
    have hsy : (2 : ℤ) ^ L_star * (y : ℤ) = (3 : ℤ) ^ K_star * (y : ℤ) + (C : ℤ) := by
      have h1 := hstep y hy
      rw [hfy] at h1
      exact_mod_cast h1
    have hmul : ((2 : ℤ) ^ L_star - (3 : ℤ) ^ K_star) * ((x : ℤ) - (y : ℤ)) = 0 := by linarith
    have hne : (2 : ℤ) ^ L_star - (3 : ℤ) ^ K_star ≠ 0 :=
      sub_ne_zero.mpr (two_pow_ne_three_pow_of_pos hL1)
    have hxy0 : (x : ℤ) - (y : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_left hne
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hb_ex : (S.erase a).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha]
    omega)
  obtain ⟨b, hb_er⟩ := hb_ex
  have hb : b ∈ S := (Finset.mem_erase.mp hb_er).2
  have hab : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hex_nonfix : ∃ x₀ ∈ S, f x₀ ≠ x₀ := by
    by_cases hfa : f a = a
    · exact ⟨b, hb, fun hfb => hab (hfix_uniq b hb a ha hfb hfa)⟩
    · exact ⟨a, ha, hfa⟩
  obtain ⟨x₀, hx0_S, hfx0⟩ := hex_nonfix
  let x : ℕ → ℕ := fun n => f^[n] x₀
  have hxS : ∀ n : ℕ, x n ∈ S := by
    intro n
    induction n with
    | zero => simpa [x] using hx0_S
    | succ n ih =>
        change f^[n + 1] x₀ ∈ S
        rw [Function.iterate_succ_apply']
        exact hclosed (x n) ih
  have hxstep : ∀ n : ℕ, 2 ^ L_star * x (n + 1) = 3 ^ K_star * x n + C := fun n => by
    have hn : x (n + 1) = f (x n) := by
      change f^[n + 1] x₀ = f (f^[n] x₀)
      exact Function.iterate_succ_apply' f n x₀
    rw [hn]
    exact hstep (x n) (hxS n)
  have hmaps : ∀ n ∈ Finset.range (S.card + 1), x n ∈ S := fun n _ => hxS n
  have hlt : S.card < (Finset.range (S.card + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨p, hp, q, hq, hpq, hxeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hshift_zero : ∀ {m r : ℕ}, x m = x (m + r) → x 0 = x r := by
    intro m r hm
    induction m with
    | zero => simpa using hm
    | succ m ih =>
        have heq_f : f (x m) = f (x (m + r)) := by
          calc f (x m) = x (m + 1) := (Function.iterate_succ_apply' f m x₀).symm
            _ = x (m + 1 + r) := hm
            _ = x ((m + r) + 1) := by rw [show (m + r) + 1 = m + 1 + r by omega]
            _ = f (x (m + r)) := Function.iterate_succ_apply' f (m + r) x₀
        exact ih (hfinj (x m) (hxS m) (x (m + r)) (hxS (m + r)) heq_f)
  obtain ⟨r, hr1, hr_eq⟩ : ∃ r : ℕ, 1 ≤ r ∧ x 0 = x r := by
    rcases lt_or_gt_of_ne hpq with hlt_pq | hgt_pq
    · refine ⟨q - p, by omega, hshift_zero (m := p) (r := q - p) ?_⟩
      rwa [Nat.add_sub_cancel' hlt_pq.le]
    · refine ⟨p - q, by omega, hshift_zero (m := q) (r := p - q) ?_⟩
      rwa [Nat.add_sub_cancel' hgt_pq.le, eq_comm]
  have hxr1 : x (r + 1) = x 1 := by
    have h1 : x (r + 1) = f (x r) := Function.iterate_succ_apply' f r x₀
    have h2 : x 1 = f (x 0) := Function.iterate_succ_apply' f 0 x₀
    rw [h1, h2, ← hr_eq]
  have hid := monochromatic_iterated_homothety_step x hxstep r
  rw [← hr_eq, hxr1] at hid
  have hmul : ((2 : ℤ) ^ (r * L_star) - (3 : ℤ) ^ (r * K_star)) * ((x 1 : ℤ) - (x 0 : ℤ)) = 0 := by
    linarith
  have hx10 : (x 1 : ℤ) - (x 0 : ℤ) ≠ 0 := by
    have h1 : x 1 = f x₀ := Function.iterate_succ_apply' f 0 x₀
    have h0 : x 0 = x₀ := rfl
    rw [h1, h0]
    omega
  have h23 : (2 : ℤ) ^ (r * L_star) = (3 : ℤ) ^ (r * K_star) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx10)
  have hrL1 : 1 ≤ r * L_star := Nat.mul_pos hr1 hL1
  exact two_pow_ne_three_pow_of_pos hrL1 h23

/-- **Forced Chain Exit & Unified Branch-3 Fibre Cap (`0` Premises, `#520`):**
Unifies closed-fibre impossibility (`#520`), small-valley `|S| ≤ 2^{L_*}` (`#512`), large-valley
`(|S| - 1) * max(2^{L_*}, 3^{K_*}) < X₀` (`#516`), and the forced chain exit bound
`r ≤ 1 + Nat.log 2 X₀ / L_*`. -/
theorem monochromatic_chain_forced_exit_and_unified_fibre_cap :
    (∀ {L_star K_star C : ℕ}, 1 ≤ L_star → ∀ (S : Finset ℕ), 2 ≤ S.card →
      ∀ (f : ℕ → ℕ), (∀ x ∈ S, f x ∈ S) →
      (∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) → False) ∧
    (∀ {X₀ L_star K_star C r : ℕ}, 1 ≤ X₀ → 1 ≤ r → 1 ≤ L_star → ∀ (x : ℕ → ℕ),
      (∀ j ≤ r, X₀ ≤ x j ∧ x j < 2 * X₀) →
      (∀ j < r, 2 ^ L_star * x (j + 1) = 3 ^ K_star * x j + C) →
      x 0 ≠ x 1 →
      r ≤ 1 + Nat.log 2 X₀ / L_star) ∧
    (∀ {X₀ L_star K_star C : ℕ}, 1 ≤ X₀ → ∀ (S : Finset ℕ),
      (∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀) →
      ∀ (f : ℕ → ℕ), (∀ x ∈ S, X₀ ≤ f x ∧ f x < 2 * X₀) →
      (∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) →
      (S.card - 1) * max (2 ^ L_star) (3 ^ K_star) < X₀) := by
  refine ⟨fun hL1 S hS2 f hcl hst => monochromatic_closed_fibre_impossible hL1 S hS2 f hcl hst,
    fun {X₀ L_star K_star C r} hX₀ hr hL1 x hxb hst hne => ?_,
    fun {_ _ _ _} hX₀ S hSb f hfb hst => monochromatic_large_valley_max_lattice_fibre_cap hX₀ S hSb f hfb hst⟩
  have hcap := (monochromatic_iterated_run_double_exponential_cap hX₀ hr x hxb hst hne).2.1
  have hlog : (r - 1) * L_star ≤ Nat.log 2 X₀ :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hcap.le
  have hdiv : r - 1 ≤ Nat.log 2 X₀ / L_star := (Nat.le_div_iff_mul_le hL1).mpr hlog
  omega

/-! ## 3. Principal Declaration `#520` (`Track 77D`) -/

/-- **Principal Declaration `#520` (`Track 77D`: Concrete Orbit-Step Branch-2 & Closed-Fibre Branch-3):**
1. Connects `#516`'s Branch-2 deep-run extraction to concrete `[x_min, 35 * x_min]` orbit indices
   `I_deep_orbit` and wires `S_esc = ∅` against `#517` + `#376` + `#501`.
2. Proves algebraic impossibility of closed monochromatic fibres (`|S| ≥ 2`, `L_* ≥ 1`) and deduces
   `r ≤ 1 + Nat.log 2 X₀ / L_*` alongside `#516`'s `(|S| - 1) * max(2^{L_*}, 3^{K_*}) < X₀`. -/
theorem low_shell_branch2_concrete_orbit_bridge_and_branch3_closed_fibre_expulsion :
    (W113BohrBallCollisionL2Bound → TwoThreeLogIrrationalityExponentTwo →
      ∀ {E S x_min : ℕ} (hE : 1 ≤ E), 1 ≤ S → 3 ≤ x_min →
      iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
      ∀ (τ : Fin E → ℕ), (∀ e, τ e < S) → Function.Injective τ →
      ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ S) →
      (∀ e : Fin E, τ (cyclicShiftRight E hE 1 e) = (τ e + L e) % S) →
      (∀ t < S, ∃ e : Fin E, ∃ j < L e, t = (τ e + j) % S) →
      (∀ e, K e ≤ L e) → ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E, h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      (∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) →
      (∀ e : Fin E, h e ≤ Real.log (35 / 2 : ℝ) / Real.log 2 →
        ∀ j < L e, (iterShortcut (τ e + j) x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
      ∀ {c_h : ℝ}, 0 < c_h →
      (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (S : ℝ) ≤ (E : ℝ) →
      let p₀ := Real.log 2 / Real.log 3
      let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
      let k₀ := hoverBoxScale x_min 35
      let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
      let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
      let I_deep := S_band.filter (fun e => ∀ j < k₀ + 128, cyclicShiftRight E hE j e ∈ S_band)
      let I_long := S_band.filter (fun e => ∀ j < 2 * (k₀ + 128), cyclicShiftRight E hE j e ∈ S_band)
      let I_deep_orbit := (Finset.range S).filter (fun t =>
        ∀ j < k₀ + 128, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
          (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
      I_deep.card ≤ I_deep_orbit.card ∧
      ((((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (S : ℝ) ≤
          ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
            ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
        (S_esc = ∅ ∧ ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
          let E_low := (Finset.range S).filter (fun t =>
            10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
          let E_hov := hoverExitSet S x_min (53 / 10) 35
          (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
              ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
              C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
          (E_low = ∅ → E_hov = ∅ → S < S₀)) ∨
        (1 ≤ S_esc.card ∧
          (c_h / (2 * log35_2)) * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) ∧
          I_long.Nonempty ∧
          (∀ {C_res θ : ℝ}, 0 < C_res → θ < 1 →
            (I_deep_orbit.card : ℝ) ≤ C_res * (S : ℝ) ^ θ →
            (S : ℝ) ≤ (C_res / (c_h / (2 * log35_2))) ^ (1 / (1 - θ)))))) ∧
    ((∀ {L_star K_star C : ℕ}, 1 ≤ L_star → ∀ (S : Finset ℕ), 2 ≤ S.card →
        ∀ (f : ℕ → ℕ), (∀ x ∈ S, f x ∈ S) →
        (∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) → False) ∧
      (∀ {X₀ L_star K_star C r : ℕ}, 1 ≤ X₀ → 1 ≤ r → 1 ≤ L_star → ∀ (x : ℕ → ℕ),
        (∀ j ≤ r, X₀ ≤ x j ∧ x j < 2 * X₀) →
        (∀ j < r, 2 ^ L_star * x (j + 1) = 3 ^ K_star * x j + C) →
        x 0 ≠ x 1 →
        r ≤ 1 + Nat.log 2 X₀ / L_star) ∧
      (∀ {X₀ L_star K_star C : ℕ}, 1 ≤ X₀ → ∀ (S : Finset ℕ),
        (∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀) →
        ∀ (f : ℕ → ℕ), (∀ x ∈ S, X₀ ≤ f x ∧ f x < 2 * X₀) →
        (∀ x ∈ S, 2 ^ L_star * f x = 3 ^ K_star * x + C) →
        (S.card - 1) * max (2 ^ L_star) (3 ^ K_star) < X₀)) :=
  ⟨fun hball hmu {_ _ _} hE hS hx3 hcyc hprim hmin τ hτ_lt hτ_inj L K hL hL_sum hcontig hcov
      hK h hh_nn hh_skew hh_ret hband_step _ hch hE_dense =>
      low_shell_branch2_concrete_orbit_bridge_expulsion hball hmu hE hS hx3 hcyc hprim hmin
        τ hτ_lt hτ_inj L K hL hL_sum hcontig hcov hK h hh_nn hh_skew hh_ret hband_step hch hE_dense,
   monochromatic_chain_forced_exit_and_unified_fibre_cap⟩

end CollatzAnalytic.LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore

-- APAF Bioinformatics | LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore.lean | Approved | 2026-12-17
