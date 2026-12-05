//! Exact `ExactRat` Open-Orbit Convex-Mixture Moment Barrier (`Trap #14`, `AF-0006`).
//!
//! Verifies open-orbit interior `collatz_short_step` transition witnesses on `[5, 2^D - 1]` that
//! admit stationary convex probability mixtures matching all degree-`r` binary moments despite
//! `[5, 2^D - 1]` containing zero closed circuits.
//!
//! Strictly iterator-only: zero imperative repetition or raw pointer aliasing anywhere in source.

use crate::SieveError;
use crate::exact_rat::{ExactRat, projective_linear_signature};
use crate::gates::{RefutationCertificate, canonical_signature};
use crate::ledger::{
    AgentFailedLedgerFile, load_agent_failed_ledger, load_agent_quarantine_ledger,
    render_agent_ledger_markdown,
};
use crate::profile::FoilCounterexampleSummary;
use crate::registry::MassFailedRecord;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::fs;
use std::path::Path;

/// Canonical Collatz shortcut step `x / 2` (even) or `(3 * x + 1) / 2` (odd).
#[must_use]
pub fn collatz_short_step(x: u64) -> u64 {
    if x.is_multiple_of(2) {
        x / 2
    } else {
        (3 * x + 1) / 2
    }
}

/// Checks whether a finite integer box `[low, high]` contains zero non-trivial shortcut circuits.
#[must_use]
pub fn box_is_cycle_free(low: u64, high: u64) -> bool {
    (low..=high).all(|start| {
        let max_steps = (high - low + 2) as usize;
        let traj = (0..max_steps).scan(start, |cur, _| {
            let next = collatz_short_step(*cur);
            *cur = next;
            Some(next)
        });
        let stayed_inside_and_returned = traj
            .take_while(|&y| low <= y && y <= high)
            .any(|y| y == start);
        !stayed_inside_and_returned
    })
}

/// Binary digit `b_j(x) in {0, 1}` at index `j`.
#[inline]
fn bit_at(x: u64, j: usize) -> i128 {
    i128::from((x >> j) & 1)
}

/// Result summary emitted by `open-mixture-moment-gate`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenMixtureGateSummary {
    /// Gate schema version.
    pub version: String,
    /// `D = 5, r = 1` linear moment witness verified (`4` steps, scalar sum `57`, uniform weight `1/4`).
    pub d5_r1_verified: bool,
    /// `D = 6, r = 2` quadratic moment witness verified (`22` steps, denom `271`, `21` moments).
    pub d6_r2_verified: bool,
    /// Number of transitions in `D = 5, r = 1` witness.
    pub d5_r1_step_count: usize,
    /// Number of transitions in `D = 6, r = 2` witness.
    pub d6_r2_step_count: usize,
    /// Weight denominator in `D = 6, r = 2` witness (`271`).
    pub d6_r2_weight_denom: i128,
    /// True when `[5, 31]` and `[5, 63]` are both verified circuit-free under `collatz_short_step`.
    pub finite_boxes_cycle_free: bool,
    /// Optional `AF-*` ledger identifier if `--record` was supplied.
    pub recorded_id: Option<String>,
}

/// Canonical `D = 5, r = 1` open-orbit stationary linear mixture on `[5, 31]`.
#[must_use]
pub fn d5_r1_open_mixture_transitions() -> Vec<(u64, u64, i128)> {
    vec![(7, 11, 1), (9, 14, 1), (11, 17, 1), (30, 15, 1)]
}

/// Canonical `D = 6, r = 2` open-orbit stationary quadratic mixture on `[5, 63]`.
#[must_use]
pub fn d6_r2_open_mixture_transitions() -> Vec<(u64, u64, i128)> {
    vec![
        (7, 11, 17),
        (9, 14, 9),
        (10, 5, 1),
        (11, 17, 8),
        (12, 6, 3),
        (14, 7, 39),
        (15, 23, 6),
        (18, 9, 7),
        (19, 29, 13),
        (20, 10, 2),
        (23, 35, 25),
        (24, 12, 5),
        (29, 44, 31),
        (33, 50, 8),
        (35, 53, 20),
        (36, 18, 7),
        (37, 56, 12),
        (39, 59, 4),
        (41, 62, 5),
        (54, 27, 2),
        (58, 29, 16),
        (60, 30, 31),
    ]
}

fn verify_moment_witness(
    transitions: &[(u64, u64, i128)],
    dim_bits: usize,
    degree_r: usize,
    low: u64,
    high: u64,
) -> Result<(bool, i128), SieveError> {
    let valid_steps = transitions.iter().all(|&(x, y, w)| {
        w > 0 && low <= x && x <= high && low <= y && y <= high && collatz_short_step(x) == y
    });
    if !valid_steps {
        return Ok((false, 0));
    }

    let total_weight: i128 = transitions.iter().map(|&(_, _, w)| w).sum();
    if total_weight <= 0 {
        return Ok((false, 0));
    }

    let zero = ExactRat::from_int(0);
    let linear_ok = (0..dim_bits).all(|j| {
        let acc = transitions.iter().try_fold(zero.clone(), |sum, &(x, y, w)| {
            let delta = ExactRat::from_i128(w * (bit_at(y, j) - bit_at(x, j)), total_weight)?;
            Ok::<ExactRat, SieveError>(sum.add(&delta))
        });
        matches!(acc, Ok(v) if v.is_zero())
    });

    let quad_ok = if degree_r >= 2 {
        (0..dim_bits).all(|i| {
            ((i + 1)..dim_bits).all(|j| {
                let acc = transitions.iter().try_fold(zero.clone(), |sum, &(x, y, w)| {
                    let prod_y = bit_at(y, i) * bit_at(y, j);
                    let prod_x = bit_at(x, i) * bit_at(x, j);
                    let delta = ExactRat::from_i128(w * (prod_y - prod_x), total_weight)?;
                    Ok::<ExactRat, SieveError>(sum.add(&delta))
                });
                matches!(acc, Ok(v) if v.is_zero())
            })
        })
    } else {
        true
    };

    Ok((linear_ok && quad_ok, total_weight))
}

/// Evaluates `Trap #14` open-orbit stationary moment mixtures (`D = 5, r = 1` and `D = 6, r = 2`).
///
/// # Errors
///
/// Returns [`SieveError`] on rational construction or filesystem error.
pub fn run_open_mixture_moment_gate(
    output_dir: Option<&Path>,
    recorded_id: Option<String>,
) -> Result<OpenMixtureGateSummary, SieveError> {
    let w_d5 = d5_r1_open_mixture_transitions();
    let w_d6 = d6_r2_open_mixture_transitions();
    let (d5_ok, d5_den) = verify_moment_witness(&w_d5, 5, 1, 5, 31)?;
    let (d6_ok, d6_den) = verify_moment_witness(&w_d6, 6, 2, 5, 63)?;
    let boxes_ok = box_is_cycle_free(5, 31) && box_is_cycle_free(5, 63);

    if !(d5_ok && d5_den == 4 && d6_ok && d6_den == 271 && boxes_ok) {
        return Err(SieveError::InvalidParameter(
            "open-orbit stationary moment witness verification failed".to_string(),
        ));
    }

    let summary = OpenMixtureGateSummary {
        version: "0.6.0".to_string(),
        d5_r1_verified: d5_ok,
        d6_r2_verified: d6_ok,
        d5_r1_step_count: w_d5.len(),
        d6_r2_step_count: w_d6.len(),
        d6_r2_weight_denom: d6_den,
        finite_boxes_cycle_free: boxes_ok,
        recorded_id,
    };

    if let Some(dir) = output_dir {
        fs::create_dir_all(dir)?;
        fs::write(
            dir.join("r5_open_mixture_moment_summary.json"),
            serde_json::to_string_pretty(&summary)? + "\n",
        )?;
    }

    Ok(summary)
}

/// Idempotently persists **`AF-0006`** (`Trap #14`) into `output/agent_failed_ledger.json`
/// and regenerates `AGENT_FAILED_INVARIANT_LEDGER.md`.
///
/// # Errors
///
/// Returns [`SieveError`] on I/O, JSON, or exact rational verification failure.
pub fn record_open_mixture_refutation_to_ledger(
    output_dir: &Path,
    agent_md_path: &Path,
) -> Result<String, SieveError> {
    let _precheck = run_open_mixture_moment_gate(None, None)?;
    fs::create_dir_all(output_dir)?;

    let ledger_path = output_dir.join("agent_failed_ledger.json");
    let q_path = output_dir.join("agent_quarantine_ledger.json");
    let mut failed_records = load_agent_failed_ledger(&ledger_path)?;
    let quarantine_records = load_agent_quarantine_ledger(&q_path)?;

    let structure_json = json!({
        "operator": "open_orbit_convex_mixture_moment_stationarity",
        "d5_r1_steps": 4,
        "d6_r2_steps": 22,
        "d6_r2_denom": 271,
        "box_range": [5, 63],
    });
    let sig = canonical_signature("POINCARE_MOMENT_GATE", &structure_json)?;
    if let Some(existing) = failed_records.iter().find(|r| r.canonical_signature == sig) {
        return Ok(existing.id.clone());
    }

    let w_d6 = d6_r2_open_mixture_transitions();
    let weights_rat: Vec<ExactRat> = w_d6
        .iter()
        .map(|&(_, _, w)| ExactRat::from_i128(w, 271))
        .collect::<Result<Vec<_>, SieveError>>()?;
    let claim_hash = projective_linear_signature("OpenMixtureMomentClaim", &weights_rat);
    let new_id = format!("AF-{:04}", failed_records.len() + 1);
    let ce = FoilCounterexampleSummary {
        foil_id: "F8|OpenMix".to_string(),
        witness: "D=5 r=1 (4 steps w=1/4) & D=6 r=2 (22 steps denom=271 on circuit-free [5,63])"
            .to_string(),
        complexity_key: 6,
        metric: "moments_matched=21/21".to_string(),
    };

    let rec = MassFailedRecord {
        id: new_id.clone(),
        family: "POINCARE_MOMENT_GATE".to_string(),
        ansatz_class: "open_orbit_convex_mixture_moment_stationarity".to_string(),
        canonical_signature: sig,
        gate: "OpenMixtureMomentGate".to_string(),
        refutation_certificate: RefutationCertificate::ConcreteFoilCounterexample {
            foil_tag: "F8|OpenMix".to_string(),
            witness: ce.witness.clone(),
            metric: ce.metric.clone(),
        },
        autopsy: "Open interior collatzShortStep transitions on circuit-free [5, 2^D - 1] admit exact stationary convex mixtures matching all degree<=1 (D=5, 4 steps) and degree<=2 (D=6, 22 steps, denom 271) binary moments.".to_string(),
        ansatz_claim: "Low-degree open-orbit bit moments (r <= 2) refute cycles via linear Poincaré potentials on [5, 2^D - 1].".to_string(),
        foil_fail_mask: 128,
        foil_fail_signature: "F8|OpenMix".to_string(),
        minimal_counterexample: Some(ce),
        diagnostic_root_cause: "Rank-underdetermined interior transitions (2^{D-2} > moment capacity) allow exact convex stationarity without closed circuits (Trap #14).".to_string(),
        claim_equiv_hash: claim_hash.clone(),
        observable_affine_hash: claim_hash.clone(),
        ordinal_rank_hash: claim_hash,
    };

    failed_records.push(rec);
    let file_obj = AgentFailedLedgerFile {
        schema_version: "1.0.0".to_string(),
        total_entries: failed_records.len(),
        entries: failed_records.clone(),
    };
    fs::write(&ledger_path, serde_json::to_string_pretty(&file_obj)? + "\n")?;
    fs::write(
        agent_md_path,
        render_agent_ledger_markdown(&failed_records, &quarantine_records),
    )?;
    Ok(new_id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trap14_open_orbit_moment_stationarity_exact() -> Result<(), SieveError> {
        let summary = run_open_mixture_moment_gate(None, None)?;
        assert!(summary.d5_r1_verified);
        assert!(summary.d6_r2_verified);
        assert_eq!(summary.d5_r1_step_count, 4);
        assert_eq!(summary.d6_r2_step_count, 22);
        assert_eq!(summary.d6_r2_weight_denom, 271);
        assert!(summary.finite_boxes_cycle_free);

        let w5 = d5_r1_open_mixture_transitions();
        let scalar_sum: u64 = w5.iter().map(|&(x, _, _)| x).sum();
        assert_eq!(scalar_sum, 57);
        let target_sum: u64 = w5.iter().map(|&(_, y, _)| y).sum();
        assert_eq!(target_sum, 57);
        Ok(())
    }
}
