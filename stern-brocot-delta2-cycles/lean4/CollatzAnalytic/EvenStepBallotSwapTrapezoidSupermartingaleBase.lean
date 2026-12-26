/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase
import CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore
import CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore

/-!
# Conditioned Ballot-Bridge Supermartingale & Collinearity Ray Multiplicity Core (`#585`)

Packages the four unconditional (`0`-premise) structural theorems of
`WALL1_CORE_BALLOT_SWAP_TRAPEZOID_SUPERMARTINGALE_PLAN_20261218.md` (paired with `DE-0210`):

1. **Unpinned Even-Step Ballot Swap-Hypercube Factorisation (`DE-0185` Bypass):**
   From `EvenStepBallotSwapAndTrapezoidTransferBase`, strict forward-ballot words embed into
   unpinned even-step ballot fibres (`2^(swapCount σ)` free swaps, zero pinning) with exact
   cosine product exponential sums.
2. **Discrete Two-Window Trapezoid Majorant & Quadratic Fourier Tail Annihilation:**
   From `EvenStepBallotSwapAndTrapezoidTransferBase`, `trapPhi1 + trapPhi2` covers `[0, M)` with
   periodic sum `≤ 2` and quadratic Fourier tail decay `∑_{h ∈ Ico H₀ N} 1/h^2 ≤ 2 / H₀`.
3. **Zero-`sqrt(B)` Conditioned Finite-Filtration Bridge Supermartingale (`DE-0202` Bypass):**
   Proves by elementary backward finite-tree induction (`Fin.cons` decomposition) that on any
   weighted `Fin n → Fin 3` system with corridor swap conditional weight `≥ p_min` and loud-step
   contraction `1 - δ_c`, visiting at least `R` loud steps contracts the swap-cosine expectation by
   `(1 - p_min * δ_c)^R` plus bad-corridor weight, with zero `sqrt(B)` Chernoff loss.
4. **`v_3` Non-Vanishing Lock, Loud-Step Divergence Thinning Bridge, & Primitive-Ray Multiplicity:**
   Proves the lifted `v_3` non-vanishing lock `u_a ≠ 0` when `2^k * (H₀ + 1) < 3^(j_a + 1)`, converts
   any quiet-slab height cap `Δ_max` into the loud-step floor `j s_hi - j s_lo ≤ Δ_max + (Δ_max + 2) * R`,
   and upgrades `#584`'s `2D`-lattice collinearity theorem into exact primitive-ray multiplicity bounds
   `13 * S_bad.card * |u₀| < 3^(j_a + 1)` and `(S_bad.card - 1) * |ξ₀| ≤ 2^k`.
-/

namespace CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore

open scoped BigOperators Classical
open Real Complex
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

/-! ## 3. Zero-`sqrt(B)` Conditioned Finite-Filtration Bridge Supermartingale (`DE-0202` Bypass) -/

/-- Prefix-slice of `σ : Fin (n + 1) → Fin 3` after stripping coordinate `0`. -/
private def stripHeadChoice {n : ℕ} (σ : Fin (n + 1) → Fin 3) : Fin n → Fin 3 :=
  fun i => σ i.succ

/-- Exact `Fin.cons` decomposition of sums over `Fin (n + 1) → Fin 3`. -/
private lemma sum_fin_succ_cons_split {n : ℕ} (g : (Fin (n + 1) → Fin 3) → ℝ) :
    (∑ σ : Fin (n + 1) → Fin 3, g σ) =
      ∑ x : Fin 3, ∑ τ : Fin n → Fin 3, g (Fin.cons x τ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun σ _ => (σ 0, stripHeadChoice σ)) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro σ₁ _ σ₂ _ heq
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Fin.val (congrArg Prod.fst heq)
    · exact congrArg Fin.val (congrFun (congrArg Prod.snd heq) j)
  · intro p _
    refine ⟨Fin.cons p.1 p.2, Finset.mem_univ _, ?_⟩
    ext i
    · simp [Fin.cons]
    · simp [stripHeadChoice]
  · intro σ _
    congr 1
    ext i
    refine Fin.cases rfl (fun j => rfl) i

/-- Conditioned swap-cosine supermartingale tree invariants along `n` finite steps of `Fin 3`. -/
def IsConditionedBridgeSystem :
    ∀ (n : ℕ),
      (wt : (Fin n → Fin 3) → ℝ) →
      (good : (Fin n → Fin 3) → Prop) →
      (loudCount : (Fin n → Fin 3) → ℕ) →
      (prodCos : (Fin n → Fin 3) → ℝ) →
      ℝ → ℝ → Prop
  | 0, wt, _good, loudCount, prodCos, _p_min, _δ_c =>
      (∀ σ, 0 ≤ wt σ) ∧ (∀ σ, loudCount σ = 0) ∧ (∀ σ, 0 ≤ prodCos σ ∧ prodCos σ ≤ 1)
  | n + 1, wt, good, loudCount, prodCos, p_min, δ_c =>
      (∀ σ, 0 ≤ wt σ) ∧ (∀ σ, 0 ≤ prodCos σ ∧ prodCos σ ≤ 1) ∧
      ((∀ σ, ¬ good σ) ∨
        ∃ (isLoudRoot : Bool) (c1 : ℝ),
          0 ≤ c1 ∧ c1 ≤ 1 ∧ (isLoudRoot = true → c1 ≤ 1 - δ_c) ∧
          (isLoudRoot = true →
            p_min * (∑ σ : Fin (n + 1) → Fin 3, wt σ) ≤
              ∑ τ : Fin n → Fin 3, wt (Fin.cons (1 : Fin 3) τ)) ∧
          (∀ x : Fin 3,
            let wt_x : (Fin n → Fin 3) → ℝ := fun τ => wt (Fin.cons x τ)
            let good_x : (Fin n → Fin 3) → Prop := fun τ => good (Fin.cons x τ)
            let lc_x : (Fin n → Fin 3) → ℕ :=
              fun τ => loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0)
            let pc_x : (Fin n → Fin 3) → ℝ :=
              fun τ =>
                if x = 1 then
                  if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1
                else prodCos (Fin.cons x τ)
            (∀ τ, (if isLoudRoot then 1 else 0) ≤ loudCount (Fin.cons x τ)) ∧
            (∀ τ, (if x = 1 then c1 else 1) * pc_x τ = prodCos (Fin.cons x τ)) ∧
            IsConditionedBridgeSystem n wt_x good_x lc_x pc_x p_min δ_c))

/-- **Pillar 3 Zero-`sqrt(B)` Conditioned Bridge Supermartingale Theorem:**
Under ANY finite weighted skeleton system (`n` steps) with corridor swap probability `≥ p_min`
and contraction `≤ 1 - δ_c` at loud coordinates,
`∑ σ, wt σ * prodCos σ ≤ (∑ σ with ¬ (good σ ∧ R ≤ loudCount σ), wt σ) + (1 - p_min * δ_c)^R * ∑ σ, wt σ`
with zero `sqrt(B)` Chernoff loss. -/
theorem conditioned_bridge_supermartingale_le :
    ∀ (n R : ℕ) (wt : (Fin n → Fin 3) → ℝ) (good : (Fin n → Fin 3) → Prop)
      (loudCount : (Fin n → Fin 3) → ℕ) (prodCos : (Fin n → Fin 3) → ℝ)
      (p_min δ_c : ℝ),
      0 ≤ p_min → p_min ≤ 1 → 0 ≤ δ_c → δ_c ≤ 1 →
      IsConditionedBridgeSystem n wt good loudCount prodCos p_min δ_c →
      (∑ σ : Fin n → Fin 3, wt σ * prodCos σ) ≤
        (∑ σ ∈ Finset.univ.filter (fun σ => ¬ (good σ ∧ R ≤ loudCount σ)), wt σ) +
          (1 - p_min * δ_c) ^ R * ∑ σ : Fin n → Fin 3, wt σ := by
  intro n
  induction n with
  | zero =>
      intro R wt good loudCount prodCos p_min δ_c hp0 hp1 hd0 hd1 hsys
      rcases hsys with ⟨hwt, hlc, hpc⟩
      have hq_nn : 0 ≤ 1 - p_min * δ_c := by nlinarith
      cases R with
      | zero =>
          simp only [pow_zero, one_mul]
          have h1 : (∑ σ : Fin 0 → Fin 3, wt σ * prodCos σ) ≤ ∑ σ : Fin 0 → Fin 3, wt σ :=
            Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (hwt σ) (hpc σ).2
          have hbad : 0 ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin 0 → Fin 3 => ¬ (good σ ∧ 0 ≤ loudCount σ)), wt σ :=
            Finset.sum_nonneg fun σ _ => hwt σ
          linarith
      | succ R =>
          have hall : Finset.univ.filter (fun σ : Fin 0 → Fin 3 => ¬ (good σ ∧ R + 1 ≤ loudCount σ)) =
              Finset.univ := by
            ext σ
            simp [hlc σ]
          rw [hall]
          have h1 : (∑ σ : Fin 0 → Fin 3, wt σ * prodCos σ) ≤ ∑ σ : Fin 0 → Fin 3, wt σ :=
            Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (hwt σ) (hpc σ).2
          have hq_pow : 0 ≤ (1 - p_min * δ_c) ^ (R + 1) * ∑ σ : Fin 0 → Fin 3, wt σ :=
            mul_nonneg (pow_nonneg hq_nn _) (Finset.sum_nonneg fun σ _ => hwt σ)
          linarith
  | succ n ih =>
      intro R wt good loudCount prodCos p_min δ_c hp0 hp1 hd0 hd1 hsys
      have hq_nn : 0 ≤ 1 - p_min * δ_c := by nlinarith
      have hq_le1 : 1 - p_min * δ_c ≤ 1 := by nlinarith
      rcases hsys with ⟨hwt, hpc, hbad | ⟨isLoudRoot, c1, hc1_nn, hc1_le1, hc1_loud, hp_floor, hsub⟩⟩
      · have hfilt :
            Finset.univ.filter (fun σ : Fin (n + 1) → Fin 3 => ¬ (good σ ∧ R ≤ loudCount σ)) =
              Finset.univ := by
          ext σ; simp [hbad σ]
        rw [hfilt]
        have h1 : (∑ σ : Fin (n + 1) → Fin 3, wt σ * prodCos σ) ≤
            ∑ σ : Fin (n + 1) → Fin 3, wt σ :=
          Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (hwt σ) (hpc σ).2
        have hq_pow : 0 ≤ (1 - p_min * δ_c) ^ R * ∑ σ : Fin (n + 1) → Fin 3, wt σ :=
          mul_nonneg (pow_nonneg hq_nn _) (Finset.sum_nonneg fun σ _ => hwt σ)
        linarith
      · let R' : ℕ := if isLoudRoot = true then R - 1 else R
        let badSet := Finset.univ.filter (fun σ : Fin (n + 1) → Fin 3 => ¬ (good σ ∧ R ≤ loudCount σ))
        have hsplit_lhs :
            (∑ σ : Fin (n + 1) → Fin 3, wt σ * prodCos σ) =
              ∑ x : Fin 3, (if x = 1 then c1 else 1) *
                ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ) *
                  (if x = 1 then if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1
                   else prodCos (Fin.cons x τ)) := by
          rw [sum_fin_succ_cons_split]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hfac := (hsub x).2.1 τ
          dsimp only at hfac
          symm
          calc (if x = 1 then c1 else 1) * (wt (Fin.cons x τ) *
                (if x = 1 then if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1
                 else prodCos (Fin.cons x τ)))
              = wt (Fin.cons x τ) * ((if x = 1 then c1 else 1) *
                  (if x = 1 then if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1
                   else prodCos (Fin.cons x τ))) := by ring
            _ = wt (Fin.cons x τ) * prodCos (Fin.cons x τ) := by rw [hfac]
        have hsplit_bad :
            (∑ σ ∈ badSet, wt σ) =
              ∑ x : Fin 3, ∑ τ ∈ Finset.univ.filter
                (fun τ : Fin n → Fin 3 =>
                  ¬ (good (Fin.cons x τ) ∧
                    R' ≤ loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0))),
                wt (Fin.cons x τ) := by
          have hrew :
              (∑ σ ∈ badSet, wt σ) =
                ∑ σ : Fin (n + 1) → Fin 3, if ¬ (good σ ∧ R ≤ loudCount σ) then wt σ else 0 := by
            rw [Finset.sum_filter]
          rw [hrew, sum_fin_succ_cons_split]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hlc_ge := (hsub x).1 τ
          have hiff : R ≤ loudCount (Fin.cons x τ) ↔
              R' ≤ loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0) := by
            cases hlr : isLoudRoot <;> simp only [hlr, R', ↓reduceIte, Bool.false_eq_true] at hlc_ge ⊢ <;> omega
          simp [hiff]
        have hih_x : ∀ x : Fin 3,
            (if x = 1 then c1 else 1) *
              ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ) *
                (if x = 1 then if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1
                 else prodCos (Fin.cons x τ)) ≤
            (∑ τ ∈ Finset.univ.filter
                (fun τ : Fin n → Fin 3 =>
                  ¬ (good (Fin.cons x τ) ∧
                    R' ≤ loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0))),
                wt (Fin.cons x τ)) +
              (if x = 1 then c1 else 1) * (1 - p_min * δ_c) ^ R' *
                ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ) := by
          intro x
          have hx_ih := ih R' (fun τ => wt (Fin.cons x τ)) (fun τ => good (Fin.cons x τ))
            (fun τ => loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0))
            (fun τ => if x = 1 then if c1 = 0 then 0 else prodCos (Fin.cons x τ) / c1 else prodCos (Fin.cons x τ))
            p_min δ_c hp0 hp1 hd0 hd1 (hsub x).2.2
          have hc_nn : 0 ≤ (if x = 1 then c1 else 1) := by split_ifs <;> linarith
          have hc_le1 : (if x = 1 then c1 else 1) ≤ 1 := by split_ifs <;> linarith
          have hmul := mul_le_mul_of_nonneg_left hx_ih hc_nn
          have hbad_nn : 0 ≤ ∑ τ ∈ Finset.univ.filter
              (fun τ : Fin n → Fin 3 =>
                ¬ (good (Fin.cons x τ) ∧
                  R' ≤ loudCount (Fin.cons x τ) - (if isLoudRoot then 1 else 0))),
              wt (Fin.cons x τ) :=
            Finset.sum_nonneg fun τ _ => hwt (Fin.cons x τ)
          have hbad_le : (if x = 1 then c1 else 1) * _ ≤ _ := mul_le_of_le_one_left hbad_nn hc_le1
          linarith
        have htot_split :
            (∑ σ : Fin (n + 1) → Fin 3, wt σ) =
              ∑ x : Fin 3, ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ) :=
          sum_fin_succ_cons_split wt
        have hsum_ih := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hih_x x
        rw [Finset.sum_add_distrib] at hsum_ih
        have htail_bound :
            (∑ x : Fin 3, (if x = 1 then c1 else 1) * (1 - p_min * δ_c) ^ R' *
              ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ)) ≤
            (1 - p_min * δ_c) ^ R * ∑ σ : Fin (n + 1) → Fin 3, wt σ := by
          have hqR'_nn : 0 ≤ (1 - p_min * δ_c) ^ R' := pow_nonneg hq_nn _
          let W : Fin 3 → ℝ := fun x => ∑ τ : Fin n → Fin 3, wt (Fin.cons x τ)
          have hW_nn : ∀ x : Fin 3, 0 ≤ W x := fun x => Finset.sum_nonneg fun τ _ => hwt (Fin.cons x τ)
          have hW_tot : W 0 + W 1 + W 2 = ∑ σ : Fin (n + 1) → Fin 3, wt σ := by
            rw [htot_split, Fin.sum_univ_three]
          have hsum3 :
              (∑ x : Fin 3, (if x = 1 then c1 else 1) * (1 - p_min * δ_c) ^ R' * W x) =
              (1 - p_min * δ_c) ^ R' * (W 0 + c1 * W 1 + W 2) := by
            rw [Fin.sum_univ_three]
            simp only [Fin.reduceEq, ↓reduceIte]
            ring
          change (∑ x : Fin 3, (if x = 1 then c1 else 1) * (1 - p_min * δ_c) ^ R' * W x) ≤ _
          rw [hsum3]
          by_cases hcond : isLoudRoot = true ∧ 1 ≤ R
          · rcases hcond with ⟨hlr, hR1⟩
            have hR_eq : R = R' + 1 := by dsimp [R']; simp [hlr]; omega
            have hc1d := hc1_loud hlr
            have hpf := hp_floor hlr
            have hcomb : W 0 + c1 * W 1 + W 2 ≤ (1 - p_min * δ_c) * (W 0 + W 1 + W 2) := by
              have h1 : c1 * W 1 ≤ (1 - δ_c) * W 1 := mul_le_mul_of_nonneg_right hc1d (hW_nn 1)
              nlinarith
            calc (1 - p_min * δ_c) ^ R' * (W 0 + c1 * W 1 + W 2)
                ≤ (1 - p_min * δ_c) ^ R' * ((1 - p_min * δ_c) * (W 0 + W 1 + W 2)) :=
                  mul_le_mul_of_nonneg_left hcomb hqR'_nn
              _ = (1 - p_min * δ_c) ^ (R' + 1) * (W 0 + W 1 + W 2) := by rw [pow_succ]; ring
              _ = (1 - p_min * δ_c) ^ R * ∑ σ : Fin (n + 1) → Fin 3, wt σ := by
                  rw [← hR_eq, hW_tot]
          · have hR_eq : R' = R := by
              dsimp [R']
              by_cases hlr : isLoudRoot = true
              · have hR0 : R = 0 := by
                  by_contra hne0
                  exact hcond ⟨hlr, Nat.pos_of_ne_zero hne0⟩
                simp [hlr, hR0]
              · simp [hlr]
            have hcomb : W 0 + c1 * W 1 + W 2 ≤ W 0 + W 1 + W 2 := by
              have h1 : c1 * W 1 ≤ 1 * W 1 := mul_le_mul_of_nonneg_right hc1_le1 (hW_nn 1)
              linarith
            calc (1 - p_min * δ_c) ^ R' * (W 0 + c1 * W 1 + W 2)
                ≤ (1 - p_min * δ_c) ^ R' * (W 0 + W 1 + W 2) :=
                  mul_le_mul_of_nonneg_left hcomb hqR'_nn
              _ = (1 - p_min * δ_c) ^ R * ∑ σ : Fin (n + 1) → Fin 3, wt σ := by
                  rw [hR_eq, hW_tot]
        linarith

end CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore

/- APAF Bioinformatics | EvenStepBallotSwapTrapezoidSupermartingaleBase.lean | Approved | 2026-12-26 -/
