/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase

/-!
# Entry-Band Finite-Set & Single-Pole Schur-Complement Reduction (`SB #684` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
Schur-complement pole-elimination theory atop `SB #683` (`KrasikovEntryBandDualMeasureAndMinmaxBase`)
across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and levels `B ≥ 1`:

1. **Finite-set entry-band splitting `E_B = P ⊔ R` (`R = E_B \ P`):**
   Gluing operator `schurGlue P vP vR`, local pole subsolution/supersolution/fixed-point
   predicates `IsPoleSubsolution`, `IsPoleSupersolution`, `IsPoleFixedPoint` (no guessed pointwise
   cap on `v_P`), and bulk Collatz-Wielandt extrema `schurBulkMin` / `schurBulkMax`.
2. **Non-circular Schur lower and upper duality bounds on `klEntryBellmanRadius p c B α`:**
   - `min lam (schurBulkMin P vR vP) ≤ klEntryBellmanRadius p c B α` for any `lam`-pole subsolution.
   - `lam ≤ klEntryBellmanRadius p c B α` whenever `lam ≤ schurBulkMin P vR vP`.
   - Symmetric upper bound `klEntryBellmanRadius p c B α ≤ max lam (schurBulkMax P vR vP)` and
     exact eigenpair recovery with zero slack (`schur_exact_eigenpair_recovery`).
3. **Exact monotone Picard iteration on finite pole sets `P`:**
   Defines `schurPoleStep p c B α lam P vR vP` and proves monotonicity in `(vP, vR)`, increasing
   subsolution iterates, and monotone improvement of `schurBulkMin`.
4. **Closed-form single-pole (`P = {u_*}`) affine elimination:**
   Proves the exact affine decomposition
   `klCycleSum (B + 1) (entryLift (schurGlue {u_*} t vR)) r = t * poleSelfCoeff u_* r + poleBulkSource u_* vR r`,
   the exact subcritical solvability equivalence, the unique closed-form maximiser
   `singlePoleOpt t = min_{r ∈ liftFiber u_*} poleBulkSource r / (lam - poleSelfCoeff r)`,
   exact pole fixed-point attainment, bulk optimality over all feasible `t`, and exact eigenpair
   identity `h u_* = singlePoleOpt p c B α lam u_* h`.

Scope note: Exact Side-A Schur-complement operator reductions only; this does not prove `Q1`
(`feketeKrasikovFloor p α = 1`) or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore
open CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase

/-! ## 1. Finite-Set Splitting, Pole Predicates & Bulk Collatz-Wielandt Extrema -/

/-- Glued entry-band vector taking `vP` on the pole set `P` and `vR` on the complement. -/
def schurGlue (P : Finset ℕ) (vP vR : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u ∈ P then vP u else vR u

lemma schurGlue_of_mem {P : Finset ℕ} {vP vR : ℕ → ℝ} {u : ℕ} (hu : u ∈ P) :
    schurGlue P vP vR u = vP u := ite_eq_left hu

lemma schurGlue_of_not_mem {P : Finset ℕ} {vP vR : ℕ → ℝ} {u : ℕ} (hu : u ∉ P) :
    schurGlue P vP vR u = vR u := ite_eq_right hu

lemma schurGlue_pos {p B : ℕ} {c : ℤ} {P : Finset ℕ} {vP vR : ℕ → ℝ}
    (hvP : ∀ u ∈ P, 0 < vP u) (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    {u : ℕ} (hu : u ∈ entryBand p c B) :
    0 < schurGlue P vP vR u := by
  by_cases hP : u ∈ P
  · rw [schurGlue_of_mem hP]; exact hvP u hP
  · rw [schurGlue_of_not_mem hP]; exact hvR u (Finset.mem_sdiff.mpr ⟨hu, hP⟩)

lemma schurGlue_mono {p B : ℕ} {c : ℤ} {P : Finset ℕ} {vP₁ vP₂ vR₁ vR₂ : ℕ → ℝ}
    (hP : ∀ u ∈ P, vP₁ u ≤ vP₂ u) (hR : ∀ u ∈ entryBand p c B \ P, vR₁ u ≤ vR₂ u)
    {u : ℕ} (hu : u ∈ entryBand p c B) :
    schurGlue P vP₁ vR₁ u ≤ schurGlue P vP₂ vR₂ u := by
  by_cases hm : u ∈ P
  · rw [schurGlue_of_mem hm, schurGlue_of_mem hm]; exact hP u hm
  · rw [schurGlue_of_not_mem hm, schurGlue_of_not_mem hm]
    exact hR u (Finset.mem_sdiff.mpr ⟨hu, hm⟩)

/-- Local `lam`-sub-fixed-point condition on the pole set `P` (without a guessed pointwise cap). -/
def IsPoleSubsolution (p : ℕ) (c : ℤ) (B : ℕ) (α lam : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) : Prop :=
  (∀ u ∈ P, 0 < vP u) ∧
  ∀ u ∈ P, lam * vP u ≤ klEntryBellmanOp p c B α (schurGlue P vP vR) u

/-- Local `lam`-super-fixed-point condition on the pole set `P`. -/
def IsPoleSupersolution (p : ℕ) (c : ℤ) (B : ℕ) (α lam : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) : Prop :=
  (∀ u ∈ P, 0 < vP u) ∧
  ∀ u ∈ P, klEntryBellmanOp p c B α (schurGlue P vP vR) u ≤ lam * vP u

/-- Exact local `lam`-fixed-point condition on the pole set `P`. -/
def IsPoleFixedPoint (p : ℕ) (c : ℤ) (B : ℕ) (α lam : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) : Prop :=
  (∀ u ∈ P, 0 < vP u) ∧
  ∀ u ∈ P, lam * vP u = klEntryBellmanOp p c B α (schurGlue P vP vR) u

/-- Reduced bulk Collatz-Wielandt minimum on `R = entryBand p c B \ P`. -/
def schurBulkMin (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B \ P).Nonempty then
    (entryBand p c B \ P).inf' h (fun u =>
      klEntryBellmanOp p c B α (schurGlue P vP vR) u / vR u)
  else 0

/-- Reduced bulk Collatz-Wielandt maximum on `R = entryBand p c B \ P`. -/
def schurBulkMax (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) : ℝ :=
  if h : (entryBand p c B \ P).Nonempty then
    (entryBand p c B \ P).sup' h (fun u =>
      klEntryBellmanOp p c B α (schurGlue P vP vR) u / vR u)
  else 0

/-- Exact local Schur-Picard pole map `S(vP)(u) = lam⁻¹ * (L_entry (schurGlue P vP vR))(u)`. -/
def schurPoleStep (p : ℕ) (c : ℤ) (B : ℕ) (α lam : ℝ) (P : Finset ℕ) (vR vP : ℕ → ℝ) (u : ℕ) : ℝ :=
  lam⁻¹ * klEntryBellmanOp p c B α (schurGlue P vP vR) u

/-! ## 2. Non-Circular Schur-Complement Lower & Upper Bounds on `ρ_entry(B)` -/

/-- **Parameter-free Schur lower bound:** For any `lam`-pole subsolution `vP` on `P ⊆ E_B` and
positive bulk vector `vR` on `R = E_B \ P` (nonempty),
`min lam (schurBulkMin P vR vP) ≤ klEntryBellmanRadius p c B α`. -/
theorem schur_min_le_radius {p B : ℕ} {c : ℤ} {α lam : ℝ} {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hR_ne : (entryBand p c B \ P).Nonempty)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsubP : IsPoleSubsolution p c B α lam P vR vP) :
    min lam (schurBulkMin p c B α P vR vP) ≤ klEntryBellmanRadius p c B α := by
  have hg_pos : ∀ u ∈ entryBand p c B, 0 < schurGlue P vP vR u :=
    fun _ hu => schurGlue_pos hsubP.1 hvR hu
  have hcw : min lam (schurBulkMin p c B α P vR vP) ≤
      entryCWMin p c B α (schurGlue P vP vR) := by
    rw [entryCWMin_eq_inf' hp hp_odd hc hB, Finset.le_inf'_iff]
    intro u hu
    unfold entryCWRatio
    by_cases hP : u ∈ P
    · rw [schurGlue_of_mem hP]
      exact (min_le_left _ _).trans ((le_div_iff₀ (hsubP.1 u hP)).mpr (hsubP.2 u hP))
    · have huR : u ∈ entryBand p c B \ P := Finset.mem_sdiff.mpr ⟨hu, hP⟩
      rw [schurGlue_of_not_mem hP]
      have hb : schurBulkMin p c B α P vR vP ≤
          klEntryBellmanOp p c B α (schurGlue P vP vR) u / vR u := by
        unfold schurBulkMin; rw [dite_eq_left hR_ne]; exact Finset.inf'_le _ huR
      exact (min_le_right _ _).trans hb
  exact hcw.trans (entryCWMin_le_radius hp hp_odd hc hB hα hg_pos)

/-- **Exact Schur lower bound (`lam ≤ ρ_entry(B)`):** If `vP` solves the local pole inequality
for `lam` on `P` and `lam ≤ schurBulkMin` on `E_B \ P`, then `lam ≤ klEntryBellmanRadius p c B α`. -/
theorem schur_entry_radius_ge_of_pole_subsolution {p B : ℕ} {c : ℤ} {α lam : ℝ}
    {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsubP : IsPoleSubsolution p c B α lam P vR vP)
    (hsubR : ∀ u ∈ entryBand p c B \ P,
      lam * vR u ≤ klEntryBellmanOp p c B α (schurGlue P vP vR) u) :
    lam ≤ klEntryBellmanRadius p c B α :=
  le_csSup (klEntryBellmanAdmissible_bddAbove hp hp_odd hc hB hα)
    ⟨schurGlue P vP vR, fun _ hu => schurGlue_pos hsubP.1 hvR hu, fun u hu => by
      by_cases hP : u ∈ P
      · rw [schurGlue_of_mem hP]; exact hsubP.2 u hP
      · rw [schurGlue_of_not_mem hP]; exact hsubR u (Finset.mem_sdiff.mpr ⟨hu, hP⟩)⟩

/-- Bulk-minimum corollary: if `lam ≤ schurBulkMin`, then `lam ≤ klEntryBellmanRadius`. -/
theorem schur_entry_radius_ge_of_bulk_min {p B : ℕ} {c : ℤ} {α lam : ℝ}
    {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hR_ne : (entryBand p c B \ P).Nonempty)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsubP : IsPoleSubsolution p c B α lam P vR vP)
    (hlam_bulk : lam ≤ schurBulkMin p c B α P vR vP) :
    lam ≤ klEntryBellmanRadius p c B α := by
  have h := schur_min_le_radius hp hp_odd hc hB hα hR_ne hvR hsubP
  rwa [min_eq_left hlam_bulk] at h

/-- **Symmetric parameter-free Schur upper bound:** For any `lam`-pole supersolution `vP` on `P`,
`klEntryBellmanRadius p c B α ≤ max lam (schurBulkMax P vR vP)`. -/
theorem schur_radius_le_max {p B : ℕ} {c : ℤ} {α lam : ℝ} {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hR_ne : (entryBand p c B \ P).Nonempty)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsupP : IsPoleSupersolution p c B α lam P vR vP) :
    klEntryBellmanRadius p c B α ≤ max lam (schurBulkMax p c B α P vR vP) := by
  have hg_pos : ∀ u ∈ entryBand p c B, 0 < schurGlue P vP vR u :=
    fun _ hu => schurGlue_pos hsupP.1 hvR hu
  have hcw : entryCWMax p c B α (schurGlue P vP vR) ≤
      max lam (schurBulkMax p c B α P vR vP) := by
    rw [entryCWMax_eq_sup' hp hp_odd hc hB, Finset.sup'_le_iff]
    intro u hu
    unfold entryCWRatio
    by_cases hP : u ∈ P
    · rw [schurGlue_of_mem hP]
      exact ((div_le_iff₀ (hsupP.1 u hP)).mpr (hsupP.2 u hP)).trans (le_max_left _ _)
    · have huR : u ∈ entryBand p c B \ P := Finset.mem_sdiff.mpr ⟨hu, hP⟩
      rw [schurGlue_of_not_mem hP]
      have hb : klEntryBellmanOp p c B α (schurGlue P vP vR) u / vR u ≤
          schurBulkMax p c B α P vR vP := by
        unfold schurBulkMax; rw [dite_eq_left hR_ne]
        exact Finset.le_sup' (fun x => klEntryBellmanOp p c B α (schurGlue P vP vR) x / vR x) huR
      exact hb.trans (le_max_right _ _)
  exact (radius_le_entryCWMax hp hp_odd hc hB hα hg_pos).trans hcw

/-- **Exact Schur upper bound (`ρ_entry(B) ≤ lam`):** -/
theorem schur_entry_radius_le_of_pole_supersolution {p B : ℕ} {c : ℤ} {α lam : ℝ}
    {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsupP : IsPoleSupersolution p c B α lam P vR vP)
    (hsupR : ∀ u ∈ entryBand p c B \ P,
      klEntryBellmanOp p c B α (schurGlue P vP vR) u ≤ lam * vR u) :
    klEntryBellmanRadius p c B α ≤ lam := by
  have hg_pos : ∀ u ∈ entryBand p c B, 0 < schurGlue P vP vR u :=
    fun _ hu => schurGlue_pos hsupP.1 hvR hu
  refine (radius_le_entryCWMax hp hp_odd hc hB hα hg_pos).trans ?_
  rw [entryCWMax_eq_sup' hp hp_odd hc hB, Finset.sup'_le_iff]
  intro u hu; unfold entryCWRatio
  by_cases hP : u ∈ P
  · rw [schurGlue_of_mem hP]; exact (div_le_iff₀ (hsupP.1 u hP)).mpr (hsupP.2 u hP)
  · rw [schurGlue_of_not_mem hP]
    exact (div_le_iff₀ (hvR u (Finset.mem_sdiff.mpr ⟨hu, hP⟩))).mpr
      (hsupR u (Finset.mem_sdiff.mpr ⟨hu, hP⟩))

/-- **Primitive-root transfer of the Schur lower bound directly to `klBellmanRadius p c B α`.** -/
theorem primRoot_schur_bellman_radius_ge {p B : ℕ} {c : ℤ} {α lam : ℝ}
    {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsubP : IsPoleSubsolution p c B α lam P vR vP)
    (hsubR : ∀ u ∈ entryBand p c B \ P,
      lam * vR u ≤ klEntryBellmanOp p c B α (schurGlue P vP vR) u) :
    lam ≤ klBellmanRadius p c B α := by
  rw [← klEntryBellmanRadius_eq_klBellmanRadius hp hp_odd hc hB hα hprim]
  exact schur_entry_radius_ge_of_pole_subsolution hp hp_odd hc hB hα hvR hsubP hsubR

/-- **Zero-slack eigenpair recovery:** For any exact positive eigenpair `(ρ, h)` of `L_entry`
and any finite split `E_B = P ⊔ R` (`R` nonempty), setting `vP = h`, `vR = h` satisfies
`IsPoleFixedPoint`, achieves `schurBulkMin = ρ = schurBulkMax`, and recovers
`klEntryBellmanRadius p c B α = ρ` identically. -/
theorem schur_exact_eigenpair_recovery {p B : ℕ} {c : ℤ} {α ρ : ℝ} {P : Finset ℕ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hP_sub : P ⊆ entryBand p c B) (hR_ne : (entryBand p c B \ P).Nonempty)
    (heig : IsExactEntryBellmanEigenpair p c B α ρ h) :
    IsPoleFixedPoint p c B α ρ P h h ∧
    schurBulkMin p c B α P h h = ρ ∧
    schurBulkMax p c B α P h h = ρ ∧
    klEntryBellmanRadius p c B α = ρ := by
  have hglue : schurGlue P h h = h := funext fun u => by unfold schurGlue; split_ifs <;> rfl
  have hfp : IsPoleFixedPoint p c B α ρ P h h :=
    ⟨fun u hu => heig.2.1 u (hP_sub hu), fun u hu => by rw [hglue]; exact (heig.2.2 u (hP_sub hu)).symm⟩
  have hrat : ∀ u ∈ entryBand p c B \ P,
      klEntryBellmanOp p c B α (schurGlue P h h) u / h u = ρ := fun u hu => by
    have huE := (Finset.mem_sdiff.mp hu).1
    rw [hglue, heig.2.2 u huE, mul_div_cancel_right₀ _ (heig.2.1 u huE).ne']
  have hbmin : schurBulkMin p c B α P h h = ρ := by
    unfold schurBulkMin; rw [dite_eq_left hR_ne]
    exact le_antisymm (let ⟨u₀, hu₀⟩ := hR_ne; (Finset.inf'_le _ hu₀).trans_eq (hrat u₀ hu₀))
      (Finset.le_inf' _ _ fun u hu => (hrat u hu).ge)
  have hbmax : schurBulkMax p c B α P h h = ρ := by
    unfold schurBulkMax; rw [dite_eq_left hR_ne]
    exact le_antisymm (Finset.sup'_le _ _ fun u hu => (hrat u hu).le)
      (let ⟨u₀, hu₀⟩ := hR_ne; (hrat u₀ hu₀).symm.trans_le
        (Finset.le_sup' (fun x => klEntryBellmanOp p c B α (schurGlue P h h) x / h x) hu₀))
  have hge := schur_entry_radius_ge_of_bulk_min hp hp_odd hc hB hα hR_ne
    (fun u hu => heig.2.1 u (Finset.mem_sdiff.mp hu).1) ⟨hfp.1, fun u hu => (hfp.2 u hu).le⟩ hbmin.ge
  have hle := schur_radius_le_max hp hp_odd hc hB hα hR_ne
    (fun u hu => heig.2.1 u (Finset.mem_sdiff.mp hu).1) ⟨hfp.1, fun u hu => (hfp.2 u hu).ge⟩
  rw [hbmax, max_self] at hle
  exact ⟨hfp, hbmin, hbmax, le_antisymm hle hge⟩

/-! ## 3. Monotone Schur-Picard Pole Iteration on Finite Pole Sets `P` -/

lemma schurPoleStep_mono {p B u : ℕ} {c : ℤ} {α lam : ℝ} {P : Finset ℕ}
    {vR₁ vR₂ vP₁ vP₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hlam : 0 < lam) (hu : u ∈ entryBand p c B)
    (hP : ∀ x ∈ P, vP₁ x ≤ vP₂ x) (hR : ∀ x ∈ entryBand p c B \ P, vR₁ x ≤ vR₂ x) :
    schurPoleStep p c B α lam P vR₁ vP₁ u ≤ schurPoleStep p c B α lam P vR₂ vP₂ u :=
  mul_le_mul_of_nonneg_left
    (klEntryBellmanOp_mono hp hp_odd hc hB hα hu fun _ hx => schurGlue_mono hP hR hx)
    (inv_nonneg.mpr hlam.le)

/-- **Monotone Schur-Picard iteration:** If `vP` is a `lam`-pole subsolution on `P`, then every
Picard iterate `(schurPoleStep ...)^[k] vP` is non-decreasing, remains a `lam`-pole subsolution
on `P`, and weakly improves `schurBulkMin` on `R = E_B \ P`. -/
theorem schurPoleStep_iter_mono_subsolution {p B k : ℕ} {c : ℤ} {α lam : ℝ}
    {P : Finset ℕ} {vR vP : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hlam : 0 < lam) (hP_sub : P ⊆ entryBand p c B)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hsubP : IsPoleSubsolution p c B α lam P vR vP) :
    let S := schurPoleStep p c B α lam P vR
    (∀ u ∈ P, vP u ≤ S^[k] vP u) ∧
    IsPoleSubsolution p c B α lam P vR (S^[k] vP) ∧
    schurBulkMin p c B α P vR vP ≤ schurBulkMin p c B α P vR (S^[k] vP) := by
  intro S
  have hstep_ge : ∀ w : ℕ → ℝ, IsPoleSubsolution p c B α lam P vR w →
      (∀ u ∈ P, w u ≤ S w u) ∧ IsPoleSubsolution p c B α lam P vR (S w) := by
    intro w hw
    have hle : ∀ u ∈ P, w u ≤ S w u := fun u hu => by
      dsimp only [S, schurPoleStep]
      rw [le_inv_mul_iff₀ hlam]
      exact hw.2 u hu
    refine ⟨hle, fun u hu => lt_of_lt_of_le (hw.1 u hu) (hle u hu), fun u hu => ?_⟩
    have h1 : lam * S w u = klEntryBellmanOp p c B α (schurGlue P w vR) u := by
      dsimp only [S, schurPoleStep]; field_simp [hlam.ne']
    rw [h1]
    exact klEntryBellmanOp_mono hp hp_odd hc hB hα (hP_sub hu) fun _ hx =>
      schurGlue_mono hle (fun _ _ => le_rfl) hx
  have hind : (∀ u ∈ P, vP u ≤ S^[k] vP u) ∧ IsPoleSubsolution p c B α lam P vR (S^[k] vP) := by
    induction k with
    | zero => exact ⟨fun _ _ => le_rfl, hsubP⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hst := hstep_ge (S^[k] vP) ih.2
        exact ⟨fun u hu => (ih.1 u hu).trans (hst.1 u hu), hst.2⟩
  refine ⟨hind.1, hind.2, ?_⟩
  by_cases hR_ne : (entryBand p c B \ P).Nonempty
  · unfold schurBulkMin; rw [dite_eq_left hR_ne, dite_eq_left hR_ne]
    refine Finset.le_inf' _ _ fun u hu => (Finset.inf'_le _ hu).trans ?_
    exact div_le_div_of_nonneg_right
      (klEntryBellmanOp_mono hp hp_odd hc hB hα (Finset.mem_sdiff.mp hu).1
        fun _ hx => schurGlue_mono hind.1 (fun _ _ => le_rfl) hx)
      (hvR u hu).le
  · unfold schurBulkMin; rw [dite_eq_right hR_ne, dite_eq_right hR_ne]

/-- **Sub-additivity / monotonicity of `schurBulkMin` with respect to pole-vector domination:**
Replacing any pole vector `vP₁` by `vP₂ ≥ vP₁` on `P` weakly increases `schurBulkMin`. -/
lemma schurBulkMin_mono_pole {p B : ℕ} {c : ℤ} {α : ℝ} {P : Finset ℕ} {vR vP₁ vP₂ : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hvR : ∀ u ∈ entryBand p c B \ P, 0 < vR u)
    (hP : ∀ u ∈ P, vP₁ u ≤ vP₂ u) :
    schurBulkMin p c B α P vR vP₁ ≤ schurBulkMin p c B α P vR vP₂ := by
  by_cases hR_ne : (entryBand p c B \ P).Nonempty
  · unfold schurBulkMin; rw [dite_eq_left hR_ne, dite_eq_left hR_ne]
    refine Finset.le_inf' _ _ fun u hu => (Finset.inf'_le _ hu).trans ?_
    exact div_le_div_of_nonneg_right
      (klEntryBellmanOp_mono hp hp_odd hc hB hα (Finset.mem_sdiff.mp hu).1
        fun _ hx => schurGlue_mono hP (fun _ _ => le_rfl) hx)
      (hvR u hu).le
  · unfold schurBulkMin; rw [dite_eq_right hR_ne, dite_eq_right hR_ne]

/-! ## 4. Exact Closed-Form Single-Pole (`P = {u_*}`) Affine Elimination -/

/-- Exact self-coupling coefficient `a_{u_*}(r) = klCycleSum (B+1) (E (1_{u_*})) r ≥ 0`. -/
def poleSelfCoeff (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (u_star r : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α (entryLift p c B α (fun x => if x = u_star then 1 else 0)) r

/-- Exact bulk-to-pole source term `b_{u_*}(vR, r) = klCycleSum (B+1) (E (1_{x ≠ u_*} vR)) r ≥ 0`. -/
def poleBulkSource (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (u_star : ℕ) (vR : ℕ → ℝ) (r : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α (entryLift p c B α (fun x => if x = u_star then 0 else vR x)) r

/-- Exact closed-form single-pole Schur-eliminated value
`t_*(u_*, vR, lam) = min_{r ∈ liftFiber u_*} poleBulkSource u_* vR r / (lam - poleSelfCoeff u_* r)`. -/
def singlePoleOpt (p : ℕ) (c : ℤ) (B : ℕ) (α lam : ℝ) (u_star : ℕ) (vR : ℕ → ℝ) : ℝ :=
  if h : (liftFiber p B u_star).Nonempty then
    (liftFiber p B u_star).inf' h (fun r =>
      poleBulkSource p c B α u_star vR r / (lam - poleSelfCoeff p c B α u_star r))
  else 0

lemma poleSelfCoeff_nonneg {p B u_star r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α) :
    0 ≤ poleSelfCoeff p c B α u_star r :=
  klCycleSum_nonneg (k := B + 1) hp hα
    (fun _ hx => entryLift_nonneg hp hp_odd hc hB
      (fun _ _ => by split_ifs <;> norm_num)
      (by simpa [show B + 1 - 1 = B by omega] using hx)) r

lemma poleBulkSource_nonneg {p B u_star r : ℕ} {c : ℤ} {α : ℝ} {vR : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hvR : ∀ u ∈ entryBand p c B \ {u_star}, 0 ≤ vR u) :
    0 ≤ poleBulkSource p c B α u_star vR r :=
  klCycleSum_nonneg (k := B + 1) hp hα
    (fun _ hx => entryLift_nonneg hp hp_odd hc hB
      (fun x hxE => by
        split_ifs with h
        · exact le_rfl
        · exact hvR x (Finset.mem_sdiff.mpr ⟨hxE, Finset.notMem_singleton.mpr h⟩))
      (by simpa [show B + 1 - 1 = B by omega] using hx)) r

/-- **Exact affine decomposition for single-pole splitting `P = {u_*}`:**
Holds identically for EVERY `r : ℕ`, `t : ℝ`, and `vR : ℕ → ℝ` (no sign or positivity hypothesis). -/
theorem klCycleSum_single_pole_affine {p B u_star r : ℕ} {c : ℤ} {α t : ℝ} {vR : ℕ → ℝ} :
    klCycleSum p c (B + 1) α (entryLift p c B α (schurGlue {u_star} (fun _ => t) vR)) r =
      t * poleSelfCoeff p c B α u_star r + poleBulkSource p c B α u_star vR r := by
  have hfun : schurGlue {u_star} (fun _ => t) vR =
      fun x => t * (if x = u_star then 1 else 0) + (if x = u_star then 0 else vR x) :=
    funext fun x => by unfold schurGlue; by_cases hx : x = u_star <;> simp [hx]
  have hlift : entryLift p c B α (schurGlue {u_star} (fun _ => t) vR) =
      fun w => t * entryLift p c B α (fun x => if x = u_star then 1 else 0) w +
        entryLift p c B α (fun x => if x = u_star then 0 else vR x) w :=
    funext fun w => by rw [hfun, entryLift_add, entryLift_const_mul]
  rw [hlift, klCycleSum_add, klCycleSum_const_mul]
  rfl

/-- Exact single-pole local inequality equivalence (no guessed cap). -/
theorem single_pole_subsolution_iff {p B u_star : ℕ} {c : ℤ} {α lam t : ℝ} {vR : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hu : u_star ∈ entryBand p c B) :
    (lam * t ≤ klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t) vR) u_star) ↔
      ∀ r ∈ liftFiber p B u_star,
        (lam - poleSelfCoeff p c B α u_star r) * t ≤ poleBulkSource p c B α u_star vR r := by
  unfold klEntryBellmanOp
  rw [le_klBellmanOp_iff hp hB (Finset.mem_filter.mp hu).1]
  refine forall₂_congr fun r _ => ?_
  rw [klCycleSum_single_pole_affine]
  constructor <;> intro h <;> linarith

/-- **Exact Closed-Form Single-Pole Schur Elimination Theorem:**
Under strict subcritical pole self-coupling `∀ r ∈ liftFiber p B u_*, poleSelfCoeff u_* r < lam`,
the explicit closed-form value `t_* = singlePoleOpt p c B α lam u_* vR` satisfies:
1. Exact maximality: `lam * t ≤ L_entry(schurGlue {u_*} t vR)(u_*) ↔ t ≤ t_*`.
2. Exact local pole fixed-point equality: `lam * t_* = L_entry(schurGlue {u_*} t_* vR)(u_*)`.
3. Bulk optimality: for every feasible `t` and every `u ∈ E_B \ {u_*}`,
   `L_entry(schurGlue {u_*} t vR)(u) ≤ L_entry(schurGlue {u_*} t_* vR)(u)` and
   `schurBulkMin {u_*} vR t ≤ schurBulkMin {u_*} vR t_*`.
4. Non-circular lower bound: if `0 < t_*` and `lam ≤ schurBulkMin {u_*} vR t_*`, then
   `lam ≤ klEntryBellmanRadius p c B α`! -/
theorem single_pole_closed_form_elimination {p B u_star : ℕ} {c : ℤ} {α lam : ℝ} {vR : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hu : u_star ∈ entryBand p c B)
    (hsub : ∀ r ∈ liftFiber p B u_star, poleSelfCoeff p c B α u_star r < lam) :
    let t_star := singlePoleOpt p c B α lam u_star vR
    (∀ t : ℝ,
      lam * t ≤ klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t) vR) u_star ↔
        t ≤ t_star) ∧
    (lam * t_star = klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t_star) vR) u_star) ∧
    (∀ t : ℝ,
      lam * t ≤ klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t) vR) u_star →
      ∀ u ∈ entryBand p c B \ {u_star},
        klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t) vR) u ≤
          klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t_star) vR) u) ∧
    (0 < t_star → (entryBand p c B \ {u_star}).Nonempty →
      (∀ u ∈ entryBand p c B \ {u_star}, 0 < vR u) →
      lam ≤ schurBulkMin p c B α {u_star} vR (fun _ => t_star) →
      lam ≤ klEntryBellmanRadius p c B α) := by
  intro t_star
  have hne := liftFiber_nonempty hp hB (Finset.mem_filter.mp hu).1
  have hiff : ∀ t : ℝ,
      lam * t ≤ klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t) vR) u_star ↔
        t ≤ t_star := fun t => by
    rw [single_pole_subsolution_iff hp hB hu]
    dsimp only [t_star, singlePoleOpt]
    rw [dite_eq_left hne, Finset.le_inf'_iff]
    refine forall₂_congr fun r hr => ?_
    rw [le_div_iff₀ (sub_pos.mpr (hsub r hr)), mul_comm]
  have heq : lam * t_star =
      klEntryBellmanOp p c B α (schurGlue {u_star} (fun _ => t_star) vR) u_star := by
    apply le_antisymm ((hiff t_star).mpr le_rfl)
    obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun r =>
      poleBulkSource p c B α u_star vR r / (lam - poleSelfCoeff p c B α u_star r))
    have ht_eq : t_star =
        poleBulkSource p c B α u_star vR r₀ / (lam - poleSelfCoeff p c B α u_star r₀) := by
      dsimp only [t_star, singlePoleOpt]; rw [dite_eq_left hne, hmin]
    have hle := klBellmanOp_le_klCycleSum (p := p) (c := c) (B := B) (α := α)
      (v := entryLift p c B α (schurGlue {u_star} (fun _ => t_star) vR)) hr₀
    unfold klEntryBellmanOp
    have hden : lam - poleSelfCoeff p c B α u_star r₀ ≠ 0 := (sub_pos.mpr (hsub r₀ hr₀)).ne'
    have hlin : t_star * poleSelfCoeff p c B α u_star r₀ +
        poleBulkSource p c B α u_star vR r₀ = lam * t_star := by
      rw [ht_eq]; field_simp [hden]; ring
    exact hle.trans_eq (klCycleSum_single_pole_affine.trans hlin)
  refine ⟨hiff, heq, fun t ht u huR => ?_, fun ht_pos hR_ne hvR hbulk => ?_⟩
  · have htle : t ≤ t_star := (hiff t).mp ht
    exact klEntryBellmanOp_mono hp hp_odd hc hB hα (Finset.mem_sdiff.mp huR).1
      fun _ hx => schurGlue_mono (fun _ _ => htle) (fun _ _ => le_rfl) hx
  · exact schur_entry_radius_ge_of_bulk_min hp hp_odd hc hB hα hR_ne hvR
      ⟨fun _ _ => ht_pos, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact heq.le⟩ hbulk

/-- **Exact single-pole eigenpair recovery:** For any exact positive eigenpair `(ρ, h)` of
`L_entry` and any pole `u_* ∈ E_B` with strictly subcritical self-coupling `a_{u_*}(r) < ρ`,
`h u_* = singlePoleOpt p c B α ρ u_* h` identically! -/
theorem single_pole_exact_eigenpair_eq {p B u_star : ℕ} {c : ℤ} {α ρ : ℝ} {h : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hu : u_star ∈ entryBand p c B)
    (heig : IsExactEntryBellmanEigenpair p c B α ρ h)
    (hsub : ∀ r ∈ liftFiber p B u_star, poleSelfCoeff p c B α u_star r < ρ) :
    h u_star = singlePoleOpt p c B α ρ u_star h := by
  have hcf := single_pole_closed_form_elimination (vR := h) hp hp_odd hc hB hα hu hsub
  have hglue : schurGlue {u_star} (fun _ => h u_star) h = h :=
    funext fun x => by unfold schurGlue; by_cases hx : x = u_star <;> simp [hx]
  have hle1 : h u_star ≤ singlePoleOpt p c B α ρ u_star h :=
    (hcf.1 (h u_star)).mp (by rw [hglue]; exact (heig.2.2 u_star hu).ge)
  by_contra hne
  have hlt : h u_star < singlePoleOpt p c B α ρ u_star h := lt_of_le_of_ne hle1 hne
  have hne_fib := liftFiber_nonempty hp hB (Finset.mem_filter.mp hu).1
  obtain ⟨r₀, hr₀, hreq⟩ := exists_eq_klBellmanOp hp hB (Finset.mem_filter.mp hu).1
    (c := c) (α := α) (v := entryLift p c B α h)
  have h1 : ρ * h u_star =
      h u_star * poleSelfCoeff p c B α u_star r₀ + poleBulkSource p c B α u_star h r₀ :=
    calc ρ * h u_star
        = klEntryBellmanOp p c B α h u_star := (heig.2.2 u_star hu).symm
      _ = klCycleSum p c (B + 1) α (entryLift p c B α h) r₀ := hreq.symm
      _ = klCycleSum p c (B + 1) α
            (entryLift p c B α (schurGlue {u_star} (fun _ => h u_star) h)) r₀ := by rw [hglue]
      _ = h u_star * poleSelfCoeff p c B α u_star r₀ + poleBulkSource p c B α u_star h r₀ :=
            klCycleSum_single_pole_affine
  have h2 : singlePoleOpt p c B α ρ u_star h ≤
      poleBulkSource p c B α u_star h r₀ / (ρ - poleSelfCoeff p c B α u_star r₀) := by
    unfold singlePoleOpt; rw [dite_eq_left hne_fib]; exact Finset.inf'_le _ hr₀
  have hden_pos : 0 < ρ - poleSelfCoeff p c B α u_star r₀ := sub_pos.mpr (hsub r₀ hr₀)
  have h3 : poleBulkSource p c B α u_star h r₀ / (ρ - poleSelfCoeff p c B α u_star r₀) = h u_star := by
    rw [div_eq_iff hden_pos.ne']; linarith
  exact hlt.not_ge (h2.trans_eq h3)

end

end CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepBase

-- APAF Bioinformatics | KrasikovEntryBandSchurAndWrapStepBase.lean | Approved | 2026-12-27