/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.ChernoffLocalLimitMain
import CollatzAnalytic.Section7Proposition117Main
import CollatzAnalytic.TwistedProposition117
import CollatzAnalytic.Section6FineScaleDecay
import CollatzSynthesis.FirstPassageStabilizationMain
import CollatzSynthesis.TaoTheorem13Harmonic
import CollatzSynthesis.TwistedZModKLCore
import CollatzSynthesis.TwistedSection6StepDecay
import CollatzSynthesis.TwistedMultiscaleDFT
import CollatzSynthesis.ModularSliceOrliczBound
import CollatzSynthesis.PreExhaustionDriftWeight
import CollatzSynthesis.PreExhaustionOrliczBridge
import CollatzSynthesis.UnconditionalNaturalDensityOne
import CollatzSynthesis.CriticalL2SubpolyEndpoint
import CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part3`)

Continuation of `KernelVerification.Part2` explicitly resolving, type-checking, and printing the
kernel axiom footprint of declarations `392-420`:
- `392-415`: Standalone unconditional Tao (2019) + Tao (2022) Remark 1.16 natural-density-one
  and critical-`L^p` / critical `p = 2` sub-polynomial shell bounds (`74` integrated modules).
- `416-420`: Campaign 58 OpenAI composite `abc` carry pinch (`DE-0139`), exact tree-martingale
  optional stopping, critical `α = 1` tree growth (`ErdosReciprocal`), Doob `L^2` maximal
  top-shell injectivity (`DE-0138`), and unconditional Tao (2019 / Remark 1.16) `Tier 3C`
  discharge.
-/

-- Tao (2019) / (2022) Remark 1.16 Layer 1 & 2: Multi-Dimensional Chernoff & Fourier Decay (#392-#395)
#check @CollatzAnalytic.tao_lemma_2_2_tail
#print axioms CollatzAnalytic.tao_lemma_2_2_tail

#check @CollatzAnalytic.tao_lemma_2_2_pointwise
#print axioms CollatzAnalytic.tao_lemma_2_2_pointwise

#check @CollatzAnalytic.tao_proposition_1_17
#print axioms CollatzAnalytic.tao_proposition_1_17

#check @CollatzAnalytic.tao_twisted_proposition_1_17
#print axioms CollatzAnalytic.tao_twisted_proposition_1_17

-- Layer 3 & 4: Section 6 Fine-Scale Decay & Tao (2019) Theorem 1.3 Harmonic Density (#396-#399)
#check @CollatzAnalytic.syracIterDist_fine_scale_osc_decay
#print axioms CollatzAnalytic.syracIterDist_fine_scale_osc_decay

#check @CollatzSynthesis.syracuse_first_passage_stabilization
#print axioms CollatzSynthesis.syracuse_first_passage_stabilization

#check @CollatzSynthesis.tao_almost_bounded_orbits
#print axioms CollatzSynthesis.tao_almost_bounded_orbits

#check @CollatzSynthesis.tao_theorem_1_3_harmonic
#print axioms CollatzSynthesis.tao_theorem_1_3_harmonic

-- Layer 5: Twisted Section 6, Multiscale DFT, & Pre-Exhaustion L log L Orlicz Bridge (#400-#405)
#check @CollatzSynthesis.Tier3BClosure.syracIterDist_kl_regularity
#print axioms CollatzSynthesis.Tier3BClosure.syracIterDist_kl_regularity

#check @CollatzSynthesis.Tier3BClosure.unconditional_twisted_liftDiffC_l1_inv_sq_decay
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_twisted_liftDiffC_l1_inv_sq_decay

#check @CollatzSynthesis.Tier3BClosure.unconditional_track_3_1_weighted_dft_collision_bound
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_track_3_1_weighted_dft_collision_bound

#check @CollatzSynthesis.Tier3BClosure.unconditional_modular_slice_orlicz_bound
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_modular_slice_orlicz_bound

#check @CollatzSynthesis.Tier3BClosure.drift_weight_sum_uniform_bound
#print axioms CollatzSynthesis.Tier3BClosure.drift_weight_sum_uniform_bound

#check @CollatzSynthesis.Tier3BClosure.unconditional_green_uniform_integrability
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_green_uniform_integrability

-- Unconditional Natural-Density-One Closure (Remark 1.16 of Tao 2022) (#406-#410)
#check @CollatzSynthesis.unconditional_collatz_exceptional_nat_density_zero
#print axioms CollatzSynthesis.unconditional_collatz_exceptional_nat_density_zero

#check @CollatzSynthesis.unconditional_collatz_natural_density_one
#print axioms CollatzSynthesis.unconditional_collatz_natural_density_one

#check @CollatzSynthesis.syrOrbitMin_eq_collatzMin
#print axioms CollatzSynthesis.syrOrbitMin_eq_collatzMin

#check @CollatzSynthesis.unconditional_syracuse_odd_natural_density_one
#print axioms CollatzSynthesis.unconditional_syracuse_odd_natural_density_one

#check @CollatzSynthesis.tao_remark_1_16_unconditional_natural_density_one
#print axioms CollatzSynthesis.tao_remark_1_16_unconditional_natural_density_one

-- Quantitative Critical-L^p (p ∈ (1, 2)) & Critical p = 2 Sub-Polynomial Transfer (#411-#415)
#check @CollatzAnalytic.tao_twisted_proposition_1_17_double_exp
#print axioms CollatzAnalytic.tao_twisted_proposition_1_17_double_exp

#check @CollatzSynthesis.Tier3BClosure.stationary_l2_poly_bound
#print axioms CollatzSynthesis.Tier3BClosure.stationary_l2_poly_bound

#check @CollatzSynthesis.Tier3BClosure.unconditional_critical_lp_full_dyadic_shell_transfer_bound
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_critical_lp_full_dyadic_shell_transfer_bound

#check @CollatzSynthesis.Tier3BClosure.unconditional_critical_lp_asymptotic_shell_density_bound
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_critical_lp_asymptotic_shell_density_bound

#check @CollatzSynthesis.Tier3BClosure.unconditional_critical_l2_subpoly_asymptotic_shell_density_bound
#print axioms CollatzSynthesis.Tier3BClosure.unconditional_critical_l2_subpoly_asymptotic_shell_density_bound

-- Campaign 58: Composite-Modulus Effective ABC Carry Pinch (DE-0139), Tree-Martingale Optional Stopping, Critical α = 1 Growth (ErdosReciprocal), Doob L^2 Top-Shell Injectivity (DE-0138), & Unconditional Tao (2019 / Remark 1.16) Discharge (#416-#420)
#check @CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.openai_effective_abc_composite_radical_surplus_and_twoblock_carry_pinch
#print axioms CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.openai_effective_abc_composite_radical_surplus_and_twoblock_carry_pinch

#check @CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.syracuse_tree_generation_martingale_duality_and_optional_stopping
#print axioms CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.syracuse_tree_generation_martingale_duality_and_optional_stopping

#check @CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.tower_nonsummability_forces_alpha_one_tree_growth_and_openai_erdos_aps
#print axioms CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.tower_nonsummability_forces_alpha_one_tree_growth_and_openai_erdos_aps

#check @CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.doob_maximal_top_shell_injectivity_annihilates_exp_depth_and_forces_liminf_alpha_one
#print axioms CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.doob_maximal_top_shell_injectivity_annihilates_exp_depth_and_forces_liminf_alpha_one

#check @CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.unconditional_tao_2019_and_remark116_discharge_closes_tier3c_bridges
#print axioms CollatzAnalytic.Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.unconditional_tao_2019_and_remark116_discharge_closes_tier3c_bridges

/- APAF Bioinformatics | KernelVerification/Part3.lean | Approved | 2026-12-15 -/
