//! Anti-Meta-Treadmill Audit Gate (`treadmill-audit`) protecting Lean 4 investment.
//!
//! Screens proposed Lean 4 theorem bundles BEFORE authoring `.lean` files, blocking:
//! 1. Finite-horizon or bounded `decide` tables (`BlockedFiniteHorizonTreadmill`),
//! 2. Tautological / Plancherel-equivalent conditional bridges (`BlockedTautologicalBridge`),
//! 3. Diminishing-returns barrier cataloguing on already-diagnosed walls (`BlockedBarrierCataloguing`).
//!
//! Strictly iterator-only: zero imperative repetition or raw pointer aliasing anywhere in source.

use serde::{Deserialize, Serialize};

/// Pre-Lean proposal specification inspected by `treadmill-audit`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanProposalSpec {
    /// Human-readable identifier of the proposed Lean theorem or module.
    pub name: String,
    /// True iff the main claim introduces no unproven hypothesis (`Hyp -> Tier3A`).
    pub is_unconditional: bool,
    /// True iff the theorem quantifies universally over `S`, `n`, `M`, or `X` without artificial cutoff.
    pub quantifies_infinitely: bool,
    /// True iff the main result relies on a bounded `decide` enumeration table (`S <= N`, `N <= 17`).
    pub uses_bounded_decide_table: bool,
    /// True iff the claim only formalises another negative barrier (`Side B`) without positive advance.
    pub is_barrier_only: bool,
    /// Concise statement of the hypothesis or core mechanism.
    pub hypothesis_summary: String,
    /// Machine-readable mechanism tags screened against known tautology/trap signatures.
    #[serde(default)]
    pub mechanism_tags: Vec<String>,
}

/// Deterministic decision returned by [`audit_lean_proposal`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict")]
pub enum TreadmillAuditVerdict {
    /// Genuine unconditional or non-tautological universal advance ready to formalise in Lean 4.
    ApprovedForLean {
        /// Proposal name.
        name: String,
        /// Rationale supporting Lean formalisation.
        reason: String,
    },
    /// Rejected because it rests on a finite-horizon cutoff or bounded `decide` sweep.
    BlockedFiniteHorizonTreadmill {
        /// Proposal name.
        name: String,
        /// Diagnostic reason.
        reason: String,
    },
    /// Rejected because the conditional hypothesis repackages the conclusion tautologically.
    BlockedTautologicalBridge {
        /// Proposal name.
        name: String,
        /// Matched tautology signature tag.
        matched_tag: String,
        /// Diagnostic reason.
        reason: String,
    },
    /// Rejected as diminishing-returns barrier cataloguing; log in Rust/Python instead of Lean 4.
    BlockedBarrierCataloguing {
        /// Proposal name.
        name: String,
        /// Matched trap family tag.
        matched_tag: String,
        /// Diagnostic reason.
        reason: String,
    },
}

const TAUTOLOGY_TAGS: &[&str] = &[
    "plancherel_active_sum",
    "post_exhaustion_hazard_assumed",
    "finite_dag_poincare_equiv",
    "spectral_norm_majorant",
    "horner_cancellation_hyp",
];

const KNOWN_BARRIER_FAMILIES: &[&str] = &[
    "open_mixture_moments",
    "pure_3adic_closed_circuit",
    "undilated_fejer",
    "beurling_selberg_norm",
    "low_rank_poincare",
    "three_adic_fourier_low_band",
    "unweighted_l2_renewal_norm",
    "cramer_fast_linf_3adic",
    "positional_kummer_moment_coboundary",
    "nonabelian_carry_transducer_holonomy",
    "zsigmondy_single_prime_valley_zero",
];

const REFUTED_DEAD_END_TAGS: &[&str] = &[
    "k_path_binary_moments",
    "korobov_fejer_phase_cancel",
    "hankel_mahler_newton_flat",
    "bilinear_word_split_bbmst",
    "high_bit_zero_truncation",
    "inverse_circuit_complexity_growth",
    "lll_knapsack_2s_sub_3m",
    "single_wave_lowfreq_pi_over_3",
    "unweighted_l2_renewal_norm",
    "cramer_fast_linf_3adic",
    "positional_kummer_moment_coboundary",
    "nonabelian_carry_transducer_holonomy",
    "zsigmondy_single_prime_valley_zero",
];

const REFUTED_SUMMARY_SUBSTRINGS: &[&str] = &[
    "|theta| < pi/3",
    "unweighted l2 renewal",
    "korobov-fejer",
    "knapsack lll",
    "positional kummer",
    "carry transducer holonomy",
    "zsigmondy valley",
];

/// Evaluates whether a proposed Lean 4 theorem should be formalised or blocked pre-flight.
#[must_use]
pub fn audit_lean_proposal(spec: &LeanProposalSpec) -> TreadmillAuditVerdict {
    if !spec.quantifies_infinitely || spec.uses_bounded_decide_table {
        return TreadmillAuditVerdict::BlockedFiniteHorizonTreadmill {
            name: spec.name.clone(),
            reason: "Fails universal infinite-quantification gate or relies on a bounded decide table."
                .to_string(),
        };
    }

    let matched_tautology = spec
        .mechanism_tags
        .iter()
        .find(|tag| TAUTOLOGY_TAGS.contains(&tag.as_str()));

    if !spec.is_unconditional {
        if let Some(tag) = matched_tautology {
            return TreadmillAuditVerdict::BlockedTautologicalBridge {
                name: spec.name.clone(),
                matched_tag: tag.clone(),
                reason: "Conditional hypothesis is algebraically or Plancherel-equivalent to assuming zero closed circuits; screen mechanisms in Rust/Python first."
                    .to_string(),
            };
        }
    }

    let matched_dead_end_tag = spec
        .mechanism_tags
        .iter()
        .find(|tag| REFUTED_DEAD_END_TAGS.contains(&tag.as_str()))
        .cloned();

    let summary_lower = spec.hypothesis_summary.to_ascii_lowercase();
    let matched_dead_end_summary = REFUTED_SUMMARY_SUBSTRINGS
        .iter()
        .find(|needle| summary_lower.contains(**needle))
        .map(|needle| (*needle).to_string());

    if let Some(tag) = matched_dead_end_tag.or(matched_dead_end_summary) {
        return TreadmillAuditVerdict::BlockedBarrierCataloguing {
            name: spec.name.clone(),
            matched_tag: tag,
            reason: "Matches refuted dead-end family (DE-0016..DE-0031); see DEAD_ENDS_AND_TREADMILL_CATALOGUE.md and record counterexamples via rust_sieve AF-* instead."
                .to_string(),
        };
    }

    if spec.is_barrier_only {
        let tag = spec
            .mechanism_tags
            .iter()
            .find(|t| KNOWN_BARRIER_FAMILIES.contains(&t.as_str()))
            .cloned()
            .unwrap_or_else(|| "generic_side_b_barrier".to_string());
        return TreadmillAuditVerdict::BlockedBarrierCataloguing {
            name: spec.name.clone(),
            matched_tag: tag,
            reason: "Refuting another variant of known convex/local/spectral walls in Lean yields diminishing returns; record counterexamples via rust_sieve AF-* instead."
                .to_string(),
        };
    }

    TreadmillAuditVerdict::ApprovedForLean {
        name: spec.name.clone(),
        reason: "Cleared finite-horizon, tautology-bridge, and barrier-cataloguing gates."
            .to_string(),
    }
}

/// Consolidated self-check report across pruned Campaign 6 proposals vs blocked fluff.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreadmillSelfCheckSummary {
    /// Checker version.
    pub version: String,
    /// Per-proposal verdicts.
    pub results: Vec<TreadmillAuditVerdict>,
    /// True iff all pruned unconditional proposals are approved and all tautological/fluff proposals are blocked.
    pub self_check_passed: bool,
}

/// Runs the canonical self-check screening pruned Campaign 6 proposals against dropped fluff.
#[must_use]
pub fn run_treadmill_audit_self_check() -> TreadmillSelfCheckSummary {
    let candidates = vec![
        LeanProposalSpec {
            name: "PeriodFreeValleySparsity".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Unconditional O(X^{0.95}) period-free non-dropping seed sparsity.".to_string(),
            mechanism_tags: vec!["terras_mod_pow2_bijection".to_string(), "valley_binomial_bound".to_string()],
        },
        LeanProposalSpec {
            name: "LacunaryDichotomyAndPinskerDeficit".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Unconditional 2*S1 < S2 repulsion, x_min < (2/5)*S^2 on non-convergent slices, GCD compression, and quadratic Pinsker deficit.".to_string(),
            mechanism_tags: vec!["one_sided_quadratic_repulsion".to_string(), "pinsker_convexity".to_string()],
        },
        LeanProposalSpec {
            name: "PhaseCoherentHornerCancellationHyp".to_string(),
            is_unconditional: false,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Assume Korobov-Fejer signed Fourier sum over active tails < 3/4.".to_string(),
            mechanism_tags: vec!["plancherel_active_sum".to_string(), "horner_cancellation_hyp".to_string()],
        },
        LeanProposalSpec {
            name: "BoundedCantorPeakSweepN17".to_string(),
            is_unconditional: true,
            quantifies_infinitely: false,
            uses_bounded_decide_table: true,
            is_barrier_only: false,
            hypothesis_summary: "Decide sweep eliminating [167, 175, 233] up to N = 17.".to_string(),
            mechanism_tags: vec!["cantor_finite_table".to_string()],
        },
        LeanProposalSpec {
            name: "Trap14OpenMixtureMomentLeanBarrier".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: true,
            hypothesis_summary: "Formalise D=5, D=6 open-orbit stationary mixture counterexamples in Lean.".to_string(),
            mechanism_tags: vec!["open_mixture_moments".to_string()],
        },
        LeanProposalSpec {
            name: "DE0024SingleWaveLowFreqContraction".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Unconditional proof that e(2^x/3^{m+1}) prevents 3-adic Fourier mass in |theta| < pi/3 via unweighted L2 renewal.".to_string(),
            mechanism_tags: vec![
                "single_wave_lowfreq_pi_over_3".to_string(),
                "unweighted_l2_renewal_norm".to_string(),
            ],
        },
        LeanProposalSpec {
            name: "CoupledUnitPinchAndShiftIntegrality".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Unconditional coupled {2, 3}-unit pinch 5*3^m < 9*x_min*(2^S - 3^m), 13*S < 18*x_min on convergents, and Bohm-Sontacchi single-divisibility equivalence.".to_string(),
            mechanism_tags: vec![
                "coupled_two_three_unit_pinch".to_string(),
                "bohm_sontacchi_shift_integrality".to_string(),
            ],
        },
        LeanProposalSpec {
            name: "DE0030NonAbelianCarryHolonomy".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Exclude 3x+1 cycles via calibrated SL_2(Z) carry transducer holonomy.".to_string(),
            mechanism_tags: vec!["nonabelian_carry_transducer_holonomy".to_string()],
        },
    ];

    let results: Vec<TreadmillAuditVerdict> = candidates.iter().map(audit_lean_proposal).collect();
    let self_check_passed = matches!(results.first(), Some(TreadmillAuditVerdict::ApprovedForLean { .. }))
        && matches!(results.get(1), Some(TreadmillAuditVerdict::ApprovedForLean { .. }))
        && matches!(results.get(2), Some(TreadmillAuditVerdict::BlockedTautologicalBridge { .. }))
        && matches!(results.get(3), Some(TreadmillAuditVerdict::BlockedFiniteHorizonTreadmill { .. }))
        && matches!(results.get(4), Some(TreadmillAuditVerdict::BlockedBarrierCataloguing { .. }))
        && matches!(results.get(5), Some(TreadmillAuditVerdict::BlockedBarrierCataloguing { .. }))
        && matches!(results.get(6), Some(TreadmillAuditVerdict::ApprovedForLean { .. }))
        && matches!(results.get(7), Some(TreadmillAuditVerdict::BlockedBarrierCataloguing { .. }));

    TreadmillSelfCheckSummary {
        version: "0.8.0".to_string(),
        results,
        self_check_passed,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_treadmill_audit_separates_unconditional_from_fluff() {
        let summary = run_treadmill_audit_self_check();
        assert!(summary.self_check_passed);
    }

    #[test]
    fn test_treadmill_audit_blocks_de0024_unconditional_proposal() {
        let tag_blocked = audit_lean_proposal(&LeanProposalSpec {
            name: "UnconditionalLowFreqBridge".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Unconditional 3-adic phase exclusion.".to_string(),
            mechanism_tags: vec!["single_wave_lowfreq_pi_over_3".to_string()],
        });
        assert!(matches!(
            tag_blocked,
            TreadmillAuditVerdict::BlockedBarrierCataloguing { ref matched_tag, .. }
                if matched_tag == "single_wave_lowfreq_pi_over_3"
        ));

        let summary_blocked = audit_lean_proposal(&LeanProposalSpec {
            name: "UnconditionalSummaryHit".to_string(),
            is_unconditional: true,
            quantifies_infinitely: true,
            uses_bounded_decide_table: false,
            is_barrier_only: false,
            hypothesis_summary: "Prove unweighted L2 renewal excludes |theta| < pi/3.".to_string(),
            mechanism_tags: vec!["generic_untagged_method".to_string()],
        });
        assert!(matches!(
            summary_blocked,
            TreadmillAuditVerdict::BlockedBarrierCataloguing { .. }
        ));
    }
}
