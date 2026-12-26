/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.DoobMaximalL2EnvelopeBase

/-!
# Doob $L^2$ Maximal Envelope, Top-Shell Injectivity, & Every-Horizon `liminf` Tree Growth (`Track 58D`, `#419`)

Continues `CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore` atop
`DoobMaximalL2EnvelopeBase` (keeping all public declarations and namespaces unchanged): proves
`optStopTerm2_doob_top_shell_bound`, `LinearMartingaleVarianceAndPointwiseFloor`,
`every_horizon_doob_top_shell_win_win`, and
`doob_maximal_top_shell_injectivity_annihilates_exp_depth_and_forces_liminf_alpha_one`.
-/

namespace CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore

/-- **Doob $L^2$ Maximal + Top-Shell Injectivity Bound on `Term₂` (`Track 58D`, `#419`):**
For every non-periodic `w ≥ 5` (`w` odd, `3 ∤ w`), `3 ≤ X`, `w ≤ X`, and `1 ≤ d ≤ Nat.log 3 X`,
`(optStopTerm2 w X d)^2 ≤ (64 / 9) * (w^2 / X) * |oddAllSet w X| * 𝔼_{d+1}[(v^(d+1))^2]`. -/
theorem optStopTerm2_doob_top_shell_bound {w X d : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    (hwX : w ≤ X) (hd1 : 1 ≤ d) (hd_log : d ≤ Nat.log 3 X) :
    (optStopTerm2 w X d) ^ 2 ≤
      (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
        coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2) := by
  let U : Finset (List ℕ) := (Finset.range d).biUnion (interiorPaths w X)
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) (interiorPaths w X) := fun j₁ _ j₂ _ hne => by
    change Disjoint (interiorPaths w X j₁) (interiorPaths w X j₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_interiorPaths_spec (by omega) hp1).2.1.symm.trans
      (mem_interiorPaths_spec (by omega) hp2).2.1)
  have hU_spec : ∀ path ∈ U, validGenPath w path ∧ 1 ≤ genNode w path ∧ genNode w path ≤ X ∧
      (genNode w path) % 2 = 1 ∧ (genNode w path) % 3 ≠ 0 ∧ ReachesSeed w (genNode w path) := by
    intro path hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hjm⟩
    have hm := mem_interiorPaths_spec (by omega) hjm
    have hg := genNode_props hw5 hw_odd hw3 path hm.1
    exact ⟨hm.1, hm.2.2.1, hm.2.2.2, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hterm_le : ∀ j ∈ Finset.range d, ∀ path ∈ interiorPaths w X j,
      (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
        towerEigVec (d - j + 1) (topShellTarget X (genNode w path)) ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) * towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by
    intro j hj path hp
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hm := mem_interiorPaths_spec (by omega) hp
    have hg := genNode_props hw5 hw_odd hw3 path hm.1
    set p := genNode w path
    have htb := topShellTarget_bounds hm.2.2.1 hm.2.2.2
    have hq_gt : 3 * (X : ℝ) < 2 * (topShellTarget X p : ℝ) := by
      exact_mod_cast (by have := htb.2.2.1; omega : 3 * X < 2 * topShellTarget X p)
    have hq_pos : (0 : ℝ) < (topShellTarget X p : ℝ) :=
      by exact_mod_cast (by have := htb.2.2.1; omega : 0 < topShellTarget X p)
    have hw_bd := (genWeight_div_root_le_inv_node hw5 hw_odd hw3 path hm.1).1
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hwt : genWeight path ≤ (w : ℝ) / (p : ℝ) := (div_le_iff₀ hw_pos).mp hw_bd |>.trans_eq (by ring)
    have hinv_q : (w : ℝ) / (p : ℝ) / (2 : ℝ) ^ (minExitExp X p - 1) ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) := by
      have hqp_eq : (p : ℝ) * (2 : ℝ) ^ (minExitExp X p - 1) = (topShellTarget X p : ℝ) := by
        unfold topShellTarget; push_cast; ring
      calc (w : ℝ) / (p : ℝ) / (2 : ℝ) ^ (minExitExp X p - 1)
          = (w : ℝ) / (topShellTarget X p : ℝ) := by rw [div_div, hqp_eq]
        _ ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) := by
            rw [div_le_div_iff₀ hq_pos (by positivity)]
            nlinarith only [hq_gt, hw_pos]
    have hval_le : towerEigVec (d - j + 1) (topShellTarget X p) ≤ towerMaxEnv (d + 1) (topShellTarget X p) :=
      towerEigVec_le_towerMaxEnv (by omega) (by omega) _
    have hwt_div : genWeight path / (2 : ℝ) ^ (minExitExp X p - 1) ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) :=
      (div_le_div_of_nonneg_right hwt (by positivity)).trans hinv_q
    exact mul_le_mul hwt_div hval_le (towerEigVec_nonneg (by omega) _) (by positivity)
  have hsum_U : optStopTerm2 w X d ≤ (2 * (w : ℝ) / (3 * (X : ℝ))) *
      ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by
    unfold optStopTerm2
    calc ∑ j ∈ Finset.range d, ∑ path ∈ interiorPaths w X j,
          (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
            towerEigVec (d - j + 1) (topShellTarget X (genNode w path))
        ≤ ∑ j ∈ Finset.range d, ∑ path ∈ interiorPaths w X j,
            (2 * (w : ℝ) / (3 * (X : ℝ))) * towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun path hp => hterm_le j hj path hp
      _ = ∑ path ∈ U, (2 * (w : ℝ) / (3 * (X : ℝ))) *
            towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := (Finset.sum_biUnion hdisj).symm
      _ = (2 * (w : ℝ) / (3 * (X : ℝ))) *
            ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by rw [← Finset.mul_sum]
  have hinj_U : ∀ p₁ ∈ U, ∀ p₂ ∈ U, genNode w p₁ = genNode w p₂ → p₁ = p₂ := fun p₁ hp1 p₂ hp2 =>
    genNode_injective_all_depths hw5 hw_odd hw3 hnp (hU_spec p₁ hp1).1 (hU_spec p₂ hp2).1
  have hU_sub : U.image (genNode w) ⊆ oddAllSet w X := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨path, hp, rfl⟩
    obtain ⟨_, h1, hX, hodd, hcop3, hr⟩ := hU_spec path hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hX⟩, hcop3, hr⟩, hodd⟩
  have hsum_odd : ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) ≤
      ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := by
    have himg : ∑ p ∈ U.image (genNode w), towerMaxEnv (d + 1) (topShellTarget X p) =
        ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) :=
      Finset.sum_image (fun p₁ hp1 p₂ hp2 h => hinj_U p₁ hp1 p₂ hp2 h)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => towerMaxEnv_nonneg _ _)
  have hopt_ub : optStopTerm2 w X d ≤ (2 * (w : ℝ) / (3 * (X : ℝ))) *
      ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) :=
    hsum_U.trans (mul_le_mul_of_nonneg_left hsum_odd (by positivity))
  have hcs : (∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 ≤
      ((oddAllSet w X).card : ℝ) * ∑ p ∈ oddAllSet w X, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 :=
    cs_finset (oddAllSet w X) (fun p => towerMaxEnv (d + 1) (topShellTarget X p))
  -- Map `p ∈ oddAllSet w X` injectively via `q_p = topShellTarget X p` into `Finset.range B ×ˢ coprimeClasses (d + 1)`
  let Q_set := (oddAllSet w X).image (topShellTarget X)
  let B := (3 * X + 1) / 3 ^ (d + 1) + 1
  let box := Finset.range B ×ˢ coprimeClasses (d + 1)
  have hq_inj : ∀ p₁ ∈ oddAllSet w X, ∀ p₂ ∈ oddAllSet w X,
      topShellTarget X p₁ = topShellTarget X p₂ → p₁ = p₂ := fun p₁ hp1 p₂ hp2 heq =>
    topShellTarget_injective_on_odds X (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2 heq
  have hsum_q : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ 2 =
      ∑ p ∈ oddAllSet w X, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 :=
    Finset.sum_image (fun p₁ hp1 p₂ hp2 h => hq_inj p₁ hp1 p₂ hp2 h)
  have hbox_map : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ 2 ≤
      ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ 2 := by
    let ψ : ℕ → ℕ × ℕ := fun q => (q / 3 ^ (d + 1), q % 3 ^ (d + 1))
    have hψ_inj : ∀ q₁ ∈ Q_set, ∀ q₂ ∈ Q_set, ψ q₁ = ψ q₂ → q₁ = q₂ := fun q₁ _ q₂ _ h => by
      set m := 3 ^ (d + 1)
      have ha : q₁ / m = q₂ / m := congrArg Prod.fst h
      have hb : q₁ % m = q₂ % m := congrArg Prod.snd h
      rw [← Nat.div_add_mod q₁ m, ← Nat.div_add_mod q₂ m, ha, hb]
    have hψ_mem : Q_set.image ψ ⊆ box := by
      intro qr hqr
      rcases Finset.mem_image.mp hqr with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : p % 3 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hq_le := (topShellTarget_bounds hp_Icc.1 hp_Icc.2).2.1
      have hq_div : topShellTarget X p / 3 ^ (d + 1) < B := by
        dsimp [B]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hq_le)
      have hq_cop3 : topShellTarget X p % 3 ≠ 0 := by
        unfold topShellTarget
        have h2p : Nat.Coprime (2 ^ (minExitExp X p - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
        have h2_3 : (2 ^ (minExitExp X p - 1)) % 3 ≠ 0 := fun hz =>
          absurd (Nat.dvd_of_mod_eq_zero hz) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp h2p.symm)
        rw [Nat.mul_mod]
        rcases (by omega : (2 ^ (minExitExp X p - 1)) % 3 = 1 ∨ (2 ^ (minExitExp X p - 1)) % 3 = 2) with h | h <;>
          rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h' | h' <;> simp [h, h']
      have hq_mod : topShellTarget X p % 3 ^ (d + 1) ∈ coprimeClasses (d + 1) := by
        refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), ?_⟩
        rwa [mod_three_of_mod_three_pow _ (d + 1) (by omega)]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_div, hq_mod⟩
    have h_eq : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ 2 =
        ∑ qr ∈ Q_set.image ψ, (towerMaxEnv (d + 1) qr.2) ^ 2 := by
      rw [Finset.sum_image hψ_inj]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [ψ]
      rw [towerMaxEnv_mod_eq]
    rw [h_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hψ_mem (fun _ _ _ => sq_nonneg _)
  have hbox_eval : ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ 2 =
      (B : ℝ) * ∑ r ∈ coprimeClasses (d + 1), (towerMaxEnv (d + 1) r) ^ 2 := by
    dsimp [box]
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hB_card_le : (B : ℝ) * ((coprimeClasses (d + 1)).card : ℝ) ≤ 4 * (X : ℝ) := by
    have h3d_le : 3 ^ d ≤ X :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) hd_log).trans
        (Nat.pow_log_le_self 3 (by omega : X ≠ 0))
    have hcard_k1 : (coprimeClasses (d + 1)).card = 2 * 3 ^ d := coprimeClasses_card (by omega)
    have hB_mul : B * (2 * 3 ^ d) ≤ 4 * X := by
      have hdiv_mul : (3 * X + 1) / (3 * 3 ^ d) * (3 * 3 ^ d) ≤ 3 * X + 1 :=
        Nat.div_mul_le_self _ _
      have h3p : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
      dsimp [B]
      rw [h3p]
      have hmul3 : 3 * ((3 * X + 1) / (3 * 3 ^ d) * 3 ^ d) ≤ 3 * X + 1 := by
        calc 3 * ((3 * X + 1) / (3 * 3 ^ d) * 3 ^ d)
            = (3 * X + 1) / (3 * 3 ^ d) * (3 * 3 ^ d) := by ring
          _ ≤ 3 * X + 1 := hdiv_mul
      have h1 : (3 * X + 1) / (3 * 3 ^ d) * 3 ^ d ≤ X := by omega
      nlinarith only [h1, h3d_le]
    exact_mod_cast (by rwa [hcard_k1] : B * (coprimeClasses (d + 1)).card ≤ 4 * X)
  have hdoob := tower_doob_l2_maximal_inequality (K := d + 1) (by omega)
  have hmean_sum : ∑ r ∈ coprimeClasses (d + 1), (towerMaxEnv (d + 1) r) ^ 2 =
      ((coprimeClasses (d + 1)).card : ℝ) * coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ 2) := by
    have hne : ((coprimeClasses (d + 1)).card : ℝ) ≠ 0 := by
      rw [coprimeClasses_card (by omega)]; positivity
    unfold coprimeMean
    field_simp [hne]
  have hsq_final : ∑ p ∈ oddAllSet w X, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 ≤
      16 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2) := by
    calc ∑ p ∈ oddAllSet w X, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2
        = ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ 2 := hsum_q.symm
      _ ≤ ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ 2 := hbox_map
      _ = (B : ℝ) * ((coprimeClasses (d + 1)).card : ℝ) *
            coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ 2) := by rw [hbox_eval, hmean_sum]; ring
      _ ≤ (4 * (X : ℝ)) * coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ 2) :=
            mul_le_mul_of_nonneg_right hB_card_le (by
              unfold coprimeMean; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      _ ≤ (4 * (X : ℝ)) * (4 * coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdoob (by positivity)
      _ = 16 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2) := by ring
  have hopt_nn : 0 ≤ optStopTerm2 w X d := (syracuse_bounded_horizon_optional_stopping hwX).2.1
  have hopt_sq : (optStopTerm2 w X d) ^ 2 ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 2 *
        (∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 := by
    have := mul_self_le_mul_self hopt_nn hopt_ub
    linarith only [this, show ((2 * (w : ℝ) / (3 * (X : ℝ))) *
      ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) *
      ((2 * (w : ℝ) / (3 * (X : ℝ))) *
        ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) =
      (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 2 *
        (∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 2 by ring,
      show optStopTerm2 w X d * optStopTerm2 w X d = (optStopTerm2 w X d) ^ 2 by ring]
  have hprod_le : (optStopTerm2 w X d) ^ 2 ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 2 *
        (((oddAllSet w X).card : ℝ) *
          (16 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2))) :=
    hopt_sq.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hsq_final (Nat.cast_nonneg _))) (sq_nonneg _))
  have hid_alg : (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 2 *
      (((oddAllSet w X).card : ℝ) *
        (16 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2))) =
      (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
        coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2) := by
    field_simp [hX_pos.ne']; ring
  exact hprod_le.trans_eq hid_alg

/-! ## 4. Clean-Room Linear Variance & Every-Horizon `liminf` Win-Win (`#419`) -/

/-- Clean-room Linear Martingale Variance (`𝔼_k[(v^(k))^2] ≤ C_var * k`) & Pointwise Sub-Harmonic Floor (`#419`):
eliminates `(3 / 2)^D` inflation (`DE-0138`) up to the Cauchy-Schwarz `1 / w^2` vs `1 / w` factor. -/
def LinearMartingaleVarianceAndPointwiseFloor : Prop :=
  ∃ c_floor C_var : ℝ, 0 < c_floor ∧ 0 < C_var ∧
    (∀ k : ℕ, 2 ≤ k → coprimeMean k (fun r => (towerEigVec k r) ^ 2) ≤ C_var * (k : ℝ)) ∧
    (∀ w : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → ∀ D : ℕ, 1 ≤ D →
      (D : ℝ) * c_floor ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w)

/-- **Every-Horizon `liminf` Win-Win (`Track 58D`, `#419`):**
Under `LinearMartingaleVarianceAndPointwiseFloor`, there exist `c₁, c₂ > 0` such that for every
non-periodic odd `w ≥ 5` (`3 ∤ w`) and every horizon `X ≥ max w 9`, either:
- `(c₁ / w) * log X ≤ logHarmonicSum (ReachesSeed w) X`, or
- `c₂ * X / (w^2 * log X) ≤ |oddAllSet w X|`. -/
theorem every_horizon_doob_top_shell_win_win
    (hlin : LinearMartingaleVarianceAndPointwiseFloor) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ w X : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → max w 9 ≤ X →
        (c₁ / (w : ℝ)) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X ∨
        c₂ * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) ≤ ((oddAllSet w X).card : ℝ) := by
  rcases hlin with ⟨c_fl, C_var, hcfl_pos, hCvar_pos, hvar_le, hfl_sum⟩
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c_fl / (56 * Real.log 3), 9 * c_fl ^ 2 * Real.log 3 / (1024 * C_var),
    by positivity, by positivity, fun w X hw5 hwo hw3 hnp hX_ge => ?_⟩
  have hwX : w ≤ X := (le_max_left w 9).trans hX_ge
  have hX9 : 9 ≤ X := (le_max_right w 9).trans hX_ge
  set D := Nat.log 3 X
  have hD2 : 2 ≤ D := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hX9)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hfl := hfl_sum w hw5 hwo hw3 D (by omega)
  have hopt_sum : ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w =
      ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d + ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => (syracuse_bounded_horizon_optional_stopping hwX).2.2.1
  have hlog_D : Real.log (X : ℝ) / (2 * Real.log 3) ≤ (D : ℝ) := by
    have hlt_pow : X < 3 ^ (D + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) X
    have hlt_R : (X : ℝ) < (3 : ℝ) ^ (D + 1) := by exact_mod_cast hlt_pow
    have hln := Real.log_lt_log (by positivity) hlt_R
    rw [Real.log_pow] at hln; push_cast at hln
    have hD_ge_half : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith only [this]
    have hln_le : Real.log (X : ℝ) ≤ 2 * (D : ℝ) * Real.log 3 := by nlinarith only [hln, hD_ge_half, hl3_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hln_le])
  have hD_ub : (D : ℝ) ≤ Real.log (X : ℝ) / Real.log 3 := by
    have hpow_le : (3 : ℝ) ^ D ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 3 (by omega : X ≠ 0)
    have hln := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hln
    exact (le_div_iff₀ hl3_pos).mpr hln
  by_cases hcase : (D : ℝ) * c_fl / 2 ≤ ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d
  · left
    have htree := optStopTerm1_sum_le_fourteen_mul_tree_harmonic (X := X) (D := D)
      hw5 hwo hw3 hnp
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hbd1 : (c_fl / (56 * Real.log 3) / (w : ℝ)) * Real.log (X : ℝ) ≤
        ((D : ℝ) * c_fl / 2) / (14 * (w : ℝ)) := by
      have h1 : Real.log (X : ℝ) / (2 * Real.log 3) * c_fl / (28 * (w : ℝ)) ≤
          (D : ℝ) * c_fl / 2 / (14 * (w : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hlog_D hcfl_pos.le
        have hdiv := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 28 * (w : ℝ))
        linarith only [hdiv, show (D : ℝ) * c_fl / (28 * (w : ℝ)) = (D : ℝ) * c_fl / 2 / (14 * (w : ℝ)) by ring]
      linarith only [h1, show (c_fl / (56 * Real.log 3) / (w : ℝ)) * Real.log (X : ℝ) =
        Real.log (X : ℝ) / (2 * Real.log 3) * c_fl / (28 * (w : ℝ)) by ring]
    have hbd2 : ((D : ℝ) * c_fl / 2) / (14 * (w : ℝ)) ≤ logHarmonicSum (ReachesSeed w) X :=
      (div_le_iff₀ (by positivity : 0 < 14 * (w : ℝ))).mpr (by linarith only [hcase, htree])
    exact hbd1.trans hbd2
  · right
    have ht2_ge : (D : ℝ) * c_fl / 2 ≤ ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d := by
      linarith only [hfl, hopt_sum, not_le.mp hcase]
    have hsq2 : ((D : ℝ) * c_fl / 2) ^ 2 ≤ (∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d) ^ 2 := by
      have := mul_self_le_mul_self (by positivity : 0 ≤ (D : ℝ) * c_fl / 2) ht2_ge
      simpa [sq] using this
    have hcs_D : (∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d) ^ 2 ≤
        (D : ℝ) * ∑ d ∈ Finset.Icc 1 D, (optStopTerm2 w X d) ^ 2 := by
      have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
      simpa [hcard] using cs_finset (Finset.Icc 1 D) (fun d => optStopTerm2 w X d)
    have hsum_doob : ∑ d ∈ Finset.Icc 1 D, (optStopTerm2 w X d) ^ 2 ≤
        (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
          (2 * C_var * (D : ℝ) ^ 2) := by
      have hterm_d : ∀ d ∈ Finset.Icc 1 D, (optStopTerm2 w X d) ^ 2 ≤
          (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) * (2 * C_var * (D : ℝ)) := by
        intro d hd
        have hd_m := Finset.mem_Icc.mp hd
        have hdb := optStopTerm2_doob_top_shell_bound hw5 hwo hw3 hnp hwX hd_m.1 hd_m.2
        have hv_le := hvar_le (d + 1) (by omega)
        have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
          exact_mod_cast (by omega : d + 1 ≤ 2 * D)
        have hv_2D : coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2) ≤ 2 * C_var * (D : ℝ) :=
          hv_le.trans (by nlinarith only [hCvar_pos, hd1_le])
        exact hdb.trans (mul_le_mul_of_nonneg_left hv_2D (by positivity))
      have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
      calc ∑ d ∈ Finset.Icc 1 D, (optStopTerm2 w X d) ^ 2
          ≤ ∑ _d ∈ Finset.Icc 1 D,
              (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) * (2 * C_var * (D : ℝ)) :=
            Finset.sum_le_sum hterm_d
        _ = (D : ℝ) * ((64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) *
              ((oddAllSet w X).card : ℝ) * (2 * C_var * (D : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) * (2 * C_var * (D : ℝ) ^ 2) := by ring
    have hcomb : (D : ℝ) ^ 2 * c_fl ^ 2 / 4 ≤
        (128 / 9 : ℝ) * C_var * ((w : ℝ) ^ 2 / (X : ℝ)) * (D : ℝ) ^ 3 * ((oddAllSet w X).card : ℝ) := by
      have hc := hsq2.trans (hcs_D.trans (mul_le_mul_of_nonneg_left hsum_doob hD_pos.le))
      linarith only [hc, show ((D : ℝ) * c_fl / 2) ^ 2 = (D : ℝ) ^ 2 * c_fl ^ 2 / 4 by ring,
        show (D : ℝ) * ((64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
          (2 * C_var * (D : ℝ) ^ 2)) =
          (128 / 9 : ℝ) * C_var * ((w : ℝ) ^ 2 / (X : ℝ)) * (D : ℝ) ^ 3 * ((oddAllSet w X).card : ℝ) by ring]
    have hD_sq_pos : 0 < (D : ℝ) ^ 2 := by positivity
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hcount_D : 9 * c_fl ^ 2 * (X : ℝ) / (512 * C_var * (w : ℝ) ^ 2 * (D : ℝ)) ≤
        ((oddAllSet w X).card : ℝ) := by
      have h1 : (D : ℝ) ^ 2 * (c_fl ^ 2 / 4) ≤ (D : ℝ) ^ 2 *
          ((128 / 9 : ℝ) * C_var * ((w : ℝ) ^ 2 / (X : ℝ)) * (D : ℝ) * ((oddAllSet w X).card : ℝ)) := by
        linarith only [hcomb]
      have h2 := le_of_mul_le_mul_left h1 hD_sq_pos
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      have h2X : c_fl ^ 2 / 4 * (X : ℝ) ≤
          (128 / 9 : ℝ) * C_var * (w : ℝ) ^ 2 * (D : ℝ) * ((oddAllSet w X).card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h2 hX_pos.le
        have hrhs : (128 / 9 : ℝ) * C_var * ((w : ℝ) ^ 2 / (X : ℝ)) * (D : ℝ) *
            ((oddAllSet w X).card : ℝ) * (X : ℝ) =
            (128 / 9 : ℝ) * C_var * (w : ℝ) ^ 2 * (D : ℝ) * ((oddAllSet w X).card : ℝ) := by
          field_simp [hX_pos.ne']
        linarith only [hm, hrhs]
      rw [div_le_iff₀ (by positivity)]
      linarith only [h2X]
    have h1_D_ge : Real.log 3 / Real.log (X : ℝ) ≤ 1 / (D : ℝ) := by
      rw [div_le_div_iff₀ hlogX_pos hD_pos, one_mul]
      have := (le_div_iff₀ hl3_pos).mp hD_ub
      linarith only [this]
    have h2_final : 9 * c_fl ^ 2 * Real.log 3 / (1024 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) ≤
        9 * c_fl ^ 2 * (X : ℝ) / (512 * C_var * (w : ℝ) ^ 2 * (D : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h1_D_ge
        (by positivity : 0 ≤ 9 * c_fl ^ 2 * (X : ℝ) / (512 * C_var * (w : ℝ) ^ 2))
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      have h_le1 : 9 * c_fl ^ 2 * Real.log 3 / (1024 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) ≤
          9 * c_fl ^ 2 * (X : ℝ) / (512 * C_var * (w : ℝ) ^ 2) * (Real.log 3 / Real.log (X : ℝ)) := by
        have hnorm : 9 * c_fl ^ 2 * (X : ℝ) / (512 * C_var * (w : ℝ) ^ 2) * (Real.log 3 / Real.log (X : ℝ)) =
            9 * c_fl ^ 2 * Real.log 3 / (512 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) := by
          field_simp [hCvar_pos.ne', hw_pos.ne', hlogX_pos.ne']
        rw [hnorm]
        have hpos_rhs : 0 ≤ 9 * c_fl ^ 2 * Real.log 3 / (1024 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) := by
          positivity
        linarith only [hpos_rhs, show 9 * c_fl ^ 2 * Real.log 3 / (512 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) =
          2 * (9 * c_fl ^ 2 * Real.log 3 / (1024 * C_var) * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ))) by ring]
      exact h_le1.trans (hm.trans_eq (by field_simp [hCvar_pos.ne', hw_pos.ne', hD_pos.ne']))
    exact h2_final.trans hcount_D

/-- **Principal Declaration `#419` (`Track 58D`: Variance-Increment Correlation, Doob's $L^2$ Maximal
Inequality, Top-Shell Cauchy-Schwarz Annihilation of `(3/2)^D`, & Every-Horizon Win-Win):** -/
theorem doob_maximal_top_shell_injectivity_annihilates_exp_depth_and_forces_liminf_alpha_one :
    (∀ {k : ℕ}, 1 ≤ k →
      coprimeMean (k + 1) (fun r => (towerRHS (towerEigVec k) k r) ^ 2) =
        (3 / 4 : ℝ) * coprimeMean k (fun r => (towerEigVec k r) ^ 2) ∧
      coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) -
        coprimeMean k (fun r => (towerEigVec k r) ^ 2) =
        (8 / 3 : ℝ) * towerStepCorr k) ∧
    towerStepCorr 1 = (105 / 8 : ℝ) ∧
    (∀ {K : ℕ}, 1 ≤ K →
      coprimeMean K (fun r => (towerMaxEnv K r) ^ 2) ≤
        4 * coprimeMean K (fun r => (towerEigVec K r) ^ 2)) ∧
    (∀ {w X d : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → w ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (optStopTerm2 w X d) ^ 2 ≤
        (64 / 9 : ℝ) * ((w : ℝ) ^ 2 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
          coprimeMean (d + 1) (fun r => (towerEigVec (d + 1) r) ^ 2)) ∧
    (LinearMartingaleVarianceAndPointwiseFloor →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ w X : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
          (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → max w 9 ≤ X →
          (c₁ / (w : ℝ)) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X ∨
          c₂ * (X : ℝ) / ((w : ℝ) ^ 2 * Real.log (X : ℝ)) ≤ ((oddAllSet w X).card : ℝ)) :=
  ⟨fun {_} hk => ⟨(tower_variance_increment_correlation_identity hk).1,
     (tower_variance_increment_correlation_identity hk).2.1⟩,
   (tower_variance_increment_correlation_identity le_rfl).2.2,
   fun {_} hK => tower_doob_l2_maximal_inequality hK,
   fun {_ _ _} hw5 hwo hw3 hnp hwX hd1 hd_log =>
     optStopTerm2_doob_top_shell_bound hw5 hwo hw3 hnp hwX hd1 hd_log,
   every_horizon_doob_top_shell_win_win⟩

end CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

-- APAF Bioinformatics | DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore.lean | Approved | 2026-12-15
