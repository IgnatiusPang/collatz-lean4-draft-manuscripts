/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore
import CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore

/-!
# Halász Fiber-Energy Partition, Sum-Product Cauchy-Schwarz, & Parikh Carry Decoupling (`#465`)

Resolves Track 66C (`OAI/NumberTheory/TwoPoint/Halasz` + `OAI/Combinatorics/SumProduct` +
Parikh-stratified `wordShortcutOut` mod-`2^M` collision decoupling):
1. **Clean-Room `OAI/NumberTheory/TwoPoint/Halasz` Fiber-Energy Primitives (`0` Premises):**
   Defines `halaszFiberEnergy F f := ∑ t ∈ F.image f, ((F.filter fun x => f x = t).card)^2`,
   proves the row-sum identity `halasz_fiber_energy_rows`, universal Cauchy-Schwarz lower
   bound `(F.card : ℝ)^2 ≤ (F.image f).card * halaszFiberEnergy F f`, and the hierarchical
   fiber-partition inequality `halasz_fiber_energy_partition`.
2. **Clean-Room `OAI/Combinatorics/SumProduct` Energy Bounds & `3^A`-Unit Invariance:**
   Defines additive energy `zmodAddEnergy N A` and multiplicative energy `zmodMulEnergy N A`,
   proving `|A|^4 ≤ |A + A| * E_+(A)`, `|A|^4 ≤ |A · A| * E_×(A)`, and exact `(3 : ZMod (2^M))^A`
   unit-dilation invariance on `ZMod (2^M)`.
3. **Parikh-Stratified `iterShortcut` / `wordShortcutOut` Mod-`2^M` Decoupling (`#465`):**
   Stratifying any input finset `U ⊆ ℕ` by `π(y) = onesTotal K (wordAt (parityVec K y)) ≤ K`
   bounds `halaszFiberEnergy U f_out` by `(K + 1) * ∑_{A ≤ K} halaszFiberEnergy U_A f_out`,
   and inside each fixed-`A` stratum writes `f_out(y) = 3^A * (y / 2^K) + wordShortcutOut`.
-/

namespace CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore

private instance hfepInstNeZeroTwoPow (M : ℕ) : NeZero (2 ^ M) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) M)⟩

/-! ## 1. Clean-Room `OAI/NumberTheory/TwoPoint/Halasz` Fiber-Energy & Partition -/

/-- Exact Halász `L²` fiber collision energy `∑_{t ∈ f(F)} |{x ∈ F : f x = t}|²`. -/
def halaszFiberEnergy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (f : α → β) : ℕ :=
  ∑ t ∈ F.image f, ((F.filter fun x => f x = t).card) ^ 2

/-- Equivalence between `halaszFiberEnergy F f` and the elementwise fibre-size row sum
`∑ x ∈ F, |{y ∈ F : f y = f x}|`. -/
theorem hfep_halasz_fiber_energy_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (f : α → β) :
    ∑ x ∈ F, (F.filter fun y => f y = f x).card = halaszFiberEnergy F f := by
  classical
  have hmaps : ∀ x ∈ F, f x ∈ F.image f := fun x hx => Finset.mem_image_of_mem f hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => (F.filter fun y => f y = f x).card)]
  unfold halaszFiberEnergy
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcongr : ∑ x ∈ F with f x = t, (F.filter fun y => f y = f x).card =
      ∑ _x ∈ F with f _x = t, (F.filter fun y => f y = t).card := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfx : f x = t := (Finset.mem_filter.mp hx).2
    rw [hfx]
  rw [hcongr, Finset.sum_const, smul_eq_mul, sq]

/-- Exact real-valued Halász Cauchy-Schwarz bound: `(F.card : ℝ)^2 ≤ (F.image f).card * halaszFiberEnergy F f`. -/
theorem hfep_halasz_cs_lower_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (f : α → β) :
    ((F.card : ℝ) ^ 2) ≤ ((F.image f).card : ℝ) * (halaszFiberEnergy F f : ℝ) := by
  classical
  have hmaps : ∀ x ∈ F, f x ∈ F.image f := fun x hx => Finset.mem_image_of_mem f hx
  have hcard : (F.card : ℝ) = ∑ t ∈ F.image f, (1 : ℝ) * ((F.filter fun x => f x = t).card : ℝ) := by
    have hfib : (∑ t ∈ F.image f, (F.filter fun x => f x = t).card) = F.card := by
      have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
      simpa using h1
    rw [← hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => (one_mul _).symm
  rw [hcard]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F.image f) (fun _ => (1 : ℝ))
    (fun t => ((F.filter fun x => f x = t).card : ℝ))
  have h1sq : ∑ _t ∈ F.image f, (1 : ℝ) ^ 2 = ((F.image f).card : ℝ) := by
    simp [Finset.sum_const]
  have henergy : (halaszFiberEnergy F f : ℝ) =
      ∑ t ∈ F.image f, ((F.filter fun x => f x = t).card : ℝ) ^ 2 := by
    unfold halaszFiberEnergy
    push_cast
    rfl
  rw [h1sq, ← henergy] at hcs
  exact hcs

/-- Exact hierarchical fiber-partition inequality (`OAI/NumberTheory/TwoPoint/Halasz`):
stratifying `F` along any map `π : α → γ` with image in `C` yields
`(halaszFiberEnergy F f : ℝ) ≤ (C.card : ℝ) * ∑ c ∈ C, halaszFiberEnergy (F.filter fun x => π x = c) f`. -/
theorem hfep_halasz_fiber_energy_partition {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (F : Finset α) (f : α → β) (π : α → γ) {C : Finset γ}
    (hC : ∀ x ∈ F, π x ∈ C) :
    (halaszFiberEnergy F f : ℝ) ≤
      (C.card : ℝ) * ∑ c ∈ C, (halaszFiberEnergy (F.filter fun x => π x = c) f : ℝ) := by
  classical
  have hpoint : ∀ t : β,
      ((F.filter fun x => f x = t).card : ℝ) ^ 2 ≤
        (C.card : ℝ) * ∑ c ∈ C, (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2 := by
    intro t
    let Ft := F.filter fun x => f x = t
    have hmaps_t : ∀ x ∈ Ft, π x ∈ C := fun x hx => hC x (Finset.mem_filter.mp hx).1
    have hsplit : (Ft.card : ℝ) =
        ∑ c ∈ C, (1 : ℝ) * (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) := by
      have hfib : (∑ c ∈ C, (Ft.filter fun x => π x = c).card) = Ft.card := by
        have h1 := Finset.sum_fiberwise_of_maps_to hmaps_t (fun _ => (1 : ℕ))
        simpa using h1
      rw [← hfib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [one_mul, Finset.filter_comm]
    rw [show ((F.filter fun x => f x = t).card : ℝ) = (Ft.card : ℝ) from rfl, hsplit]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ))
      (fun c => (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ))
    have h1sq : ∑ _c ∈ C, (1 : ℝ) ^ 2 = (C.card : ℝ) := by simp [Finset.sum_const]
    rw [h1sq] at hcs
    exact hcs
  have hsum_t := Finset.sum_le_sum fun t (_ht : t ∈ F.image f) => hpoint t
  have hlhs : (halaszFiberEnergy F f : ℝ) =
      ∑ t ∈ F.image f, ((F.filter fun x => f x = t).card : ℝ) ^ 2 := by
    unfold halaszFiberEnergy
    push_cast
    rfl
  have hrhs_swap :
      (∑ t ∈ F.image f, (C.card : ℝ) *
        ∑ c ∈ C, (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2) =
      (C.card : ℝ) * ∑ c ∈ C, ∑ t ∈ F.image f,
        (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hc_sub : ∀ c ∈ C,
      ∑ t ∈ F.image f, (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2 =
        (halaszFiberEnergy (F.filter fun x => π x = c) f : ℝ) := by
    intro c _
    have hsub : (F.filter fun x => π x = c).image f ⊆ F.image f :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    unfold halaszFiberEnergy
    push_cast
    symm
    refine Finset.sum_subset hsub fun t _ hnt => ?_
    have hzero : ((F.filter fun x => π x = c).filter fun x => f x = t).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hfx
      exact hnt (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    simp [hzero]
  rw [hlhs]
  calc ∑ t ∈ F.image f, ((F.filter fun x => f x = t).card : ℝ) ^ 2
      ≤ ∑ t ∈ F.image f, (C.card : ℝ) *
          ∑ c ∈ C, (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2 := hsum_t
    _ = (C.card : ℝ) * ∑ c ∈ C, ∑ t ∈ F.image f,
          (((F.filter fun x => π x = c).filter fun x => f x = t).card : ℝ) ^ 2 := hrhs_swap
    _ = (C.card : ℝ) * ∑ c ∈ C, (halaszFiberEnergy (F.filter fun x => π x = c) f : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl hc_sub

/-! ## 2. Clean-Room `OAI/Combinatorics/SumProduct` Energies & `3^A`-Dilation Invariance -/

/-- Additive energy `E_+(A) = |{(a₁, a₂, b₁, b₂) ∈ A⁴ : a₁ + a₂ = b₁ + b₂}|` on `ZMod N`. -/
def zmodAddEnergy (N : ℕ) (A : Finset (ZMod N)) : ℕ :=
  halaszFiberEnergy (A ×ˢ A) (fun p => p.1 + p.2)

/-- Multiplicative energy `E_×(A) = |{(a₁, a₂, b₁, b₂) ∈ A⁴ : a₁ * a₂ = b₁ * b₂}|` on `ZMod N`. -/
def zmodMulEnergy (N : ℕ) (A : Finset (ZMod N)) : ℕ :=
  halaszFiberEnergy (A ×ˢ A) (fun p => p.1 * p.2)

/-- Sumset `A + A` in `ZMod N`. -/
def zmodSumset (N : ℕ) (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Product set `A · A` in `ZMod N`. -/
def zmodProdset (N : ℕ) (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).image (fun p => p.1 * p.2)

/-- **`0`-Premise Cauchy-Schwarz Sum-Product Energy Bounds on `ZMod N`:**
`|A|^4 ≤ |A + A| * E_+(A)` and `|A|^4 ≤ |A · A| * E_×(A)`. -/
theorem hfep_zmod_sum_product_energy_bounds (N : ℕ) (A : Finset (ZMod N)) :
    ((A.card : ℝ) ^ 4 ≤ ((zmodSumset N A).card : ℝ) * (zmodAddEnergy N A : ℝ)) ∧
    ((A.card : ℝ) ^ 4 ≤ ((zmodProdset N A).card : ℝ) * (zmodMulEnergy N A : ℝ)) := by
  have hprod_card : ((A ×ˢ A).card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hprod_card]
    exact hfep_halasz_cs_lower_bound (A ×ˢ A) (fun p : ZMod N × ZMod N => p.1 + p.2)
  · rw [← hprod_card]
    exact hfep_halasz_cs_lower_bound (A ×ˢ A) (fun p : ZMod N × ZMod N => p.1 * p.2)

/-- Unit-scaling invariance of `halaszFiberEnergy`: multiplying a map `f` by any unit `u : (ZMod N)ˣ`
(in particular `u = (3 : ZMod (2 ^ M)) ^ A`) and translating by `c` leaves the collision energy invariant. -/
theorem hfep_halasz_unit_affine_invariance {α : Type*} [DecidableEq α] {N : ℕ}
    (F : Finset α) (f : α → ZMod N) (u : (ZMod N)ˣ) (c : ZMod N) :
    halaszFiberEnergy F (fun x => (u : ZMod N) * f x + c) = halaszFiberEnergy F f := by
  classical
  let g : α → ZMod N := fun x => (u : ZMod N) * f x + c
  have hinv : ∀ x y : α, g x = g y ↔ f x = f y := by
    intro x y
    constructor
    · intro hxy
      have h1 : (u : ZMod N) * f x = (u : ZMod N) * f y := by
        dsimp [g] at hxy
        exact add_right_cancel hxy
      exact u.isUnit.mul_right_inj.mp h1
    · intro hxy
      simp [g, hxy]
  rw [← hfep_halasz_fiber_energy_rows F g, ← hfep_halasz_fiber_energy_rows F f]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  ext y
  simp [hinv y x]

/-- Exact unit witness `(3 : ZMod (2 ^ M))` in `ZMod (2 ^ M)` for all `M : ℕ`. -/
noncomputable def threeZModUnit (M : ℕ) : (ZMod (2 ^ M))ˣ :=
  ZMod.unitOfCoprime 3 ((Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by decide))).pow_right M)

lemma hfep_threeZModUnit_val (M : ℕ) : ((threeZModUnit M : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) = 3 := by
  simp [threeZModUnit]

/-! ## 3. Parikh-Stratified `iterShortcut` / `wordShortcutOut` Mod-`2^M` Decoupling (`#465`) -/

/-- Odd-step Parikh count `onesTotal K (wordAt (parityVec K y))` associated with starting `y : ℕ`. -/
def parikhClass (K y : ℕ) : ℕ :=
  onesTotal K (CollatzLean.wordAt (parityVec K y))

/-- Mod-`2^M` shortcut output map `y ↦ (iterShortcut K y : ZMod (2 ^ M))`. -/
def shortcutModOut (K M y : ℕ) : ZMod (2 ^ M) :=
  (iterShortcut K y : ZMod (2 ^ M))

private lemma hfep_parikhClass_le (K y : ℕ) : parikhClass K y ≤ K := by
  unfold parikhClass onesTotal
  exact (Finset.card_filter_le (Finset.range K) _).trans (by simp)

/-- **Parikh-Stratified `iterShortcut` / `wordShortcutOut` Mod-`2^M` Carry Decoupling (`#465`):**
For every starting finset `U ⊆ ℕ`, horizon `K`, and residue modulus `2 ^ M`:
1. The global `mod 2^M` collision energy satisfies
   `E_{mod 2^M}(U) ≤ (K + 1) * ∑_{A ≤ K} E_{mod 2^M}(U_A)`,
   where `U_A = U.filter (fun y => parikhClass K y = A)`.
2. Inside every stratum `U_A`, the residue map decomposes as the affine `2`-adic form
   `shortcutModOut K M y = 3^A * (y / 2^K) + wordShortcutOut K w (mod 2^M)`.
3. Scaling and translating `wordShortcutOut` fibers by `3^A` (`threeZModUnit M ^ A`) preserves
   collision energy identically. -/
theorem halasz_fiber_energy_and_parikh_sumproduct_carry_decoupling :
    (∀ {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (F : Finset α) (f : α → β) (π : α → γ) {C : Finset γ},
      (∀ x ∈ F, π x ∈ C) →
      (halaszFiberEnergy F f : ℝ) ≤
        (C.card : ℝ) * ∑ c ∈ C, (halaszFiberEnergy (F.filter fun x => π x = c) f : ℝ)) ∧
    (∀ (N : ℕ) (A : Finset (ZMod N)),
      ((A.card : ℝ) ^ 4 ≤ ((zmodSumset N A).card : ℝ) * (zmodAddEnergy N A : ℝ)) ∧
      ((A.card : ℝ) ^ 4 ≤ ((zmodProdset N A).card : ℝ) * (zmodMulEnergy N A : ℝ))) ∧
    (∀ (K M : ℕ) (U : Finset ℕ),
      (halaszFiberEnergy U (shortcutModOut K M) : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) *
          ∑ A ∈ Finset.range (K + 1),
            (halaszFiberEnergy (U.filter fun y => parikhClass K y = A) (shortcutModOut K M) : ℝ)) ∧
    (∀ (K M A y : ℕ), parikhClass K y = A →
      shortcutModOut K M y =
        (3 : ZMod (2 ^ M)) ^ A * ((y / 2 ^ K : ℕ) : ZMod (2 ^ M)) +
          (wordShortcutOut K (CollatzLean.wordAt (parityVec K y)) : ZMod (2 ^ M))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β γ _ _ _ F f π C hC
    exact hfep_halasz_fiber_energy_partition F f π hC
  · exact hfep_zmod_sum_product_energy_bounds
  · intro K M U
    have hC : ∀ y ∈ U, parikhClass K y ∈ Finset.range (K + 1) := fun y _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hfep_parikhClass_le K y))
    have hpart := hfep_halasz_fiber_energy_partition U (shortcutModOut K M) (parikhClass K) hC
    simpa [Finset.card_range] using hpart
  · intro K M A y hA
    have hid := (iterShortcut_eq_quot_add_wordShortcutOut K y).2
    have hones : onesTotal K (CollatzLean.wordAt (parityVec K y)) = A := hA
    unfold shortcutModOut
    rw [hid, hones]
    push_cast
    rfl

end CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore
