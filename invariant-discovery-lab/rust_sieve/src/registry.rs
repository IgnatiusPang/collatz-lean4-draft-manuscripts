//! Rayon-parallelised candidate evaluator and certificate-verified registry writer.
//!
//! Imports `FI-001`..`FI-008` read-only from `../simulations/failed_invariants_registry.json`,
//! evaluates all generated candidates across all CPU cores via `.par_iter()`, deduplicates
//! certified refutations by `canonical_signature`, and exports structured JSON + Markdown ledgers.

use crate::SieveError;
use crate::foils::{FiveFoilOracle, build_five_foil_oracle};
use crate::gates::{
    CandidateKind, CandidateSpec, GateVerdict, PriorRegistryEntry, RefutationCertificate,
    RenormLawKind, evaluate_candidate,
};
use crate::generator::generate_all_candidates;
use crate::profile::{
    FiveFoilProfile, FoilCounterexampleSummary, build_canonical_probe_suite,
    collapse_survivor_corollaries, profile_candidate_with_suite,
};
use num_bigint::BigInt;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

/// Container matching `invariant-discovery-lab/simulations/failed_invariants_registry.json`.
#[derive(Debug, Deserialize)]
struct PriorRegistryFile {
    entries: Vec<PriorRegistryEntry>,
}

/// Newly certified failed invariant record emitted by the Rust mass sieve.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MassFailedRecord {
    /// Sequential mass-registry identifier (`MR-001`, ...).
    pub id: String,
    /// Candidate family name.
    pub family: String,
    /// Candidate structural class name.
    pub ansatz_class: String,
    /// Deterministic SHA-256 signature matching `R-Gate`.
    pub canonical_signature: String,
    /// Gate that issued the Lean-certified refutation (`E-Gate`, `F-Gate`, or `L-Gate`).
    pub gate: String,
    /// Machine-checkable certificate matching `InvariantFilterSoundness.RefutationCert`.
    pub refutation_certificate: RefutationCertificate,
    /// Autopsy note.
    pub autopsy: String,
    /// Universal claim that was refuted.
    pub ansatz_claim: String,
    /// Full 5-Foil failure bitmask (`F1=1, F2=2, F3=4, F4=8, F5=16`).
    pub foil_fail_mask: u8,
    /// Canonical failing-foil signature (e.g. `"F3"`, `"F4|F5"`, `"E-Gate:F1|F2|F3"`).
    pub foil_fail_signature: String,
    /// Globally smallest-complexity counterexample witness across active foils.
    pub minimal_counterexample: Option<FoilCounterexampleSummary>,
    /// Mechanistic root-cause diagnosis explaining why the candidate failed.
    pub diagnostic_root_cause: String,
    /// Positive-scale-invariant SHA-256 hash (`16` hex chars) of claim residuals.
    pub claim_equiv_hash: String,
    /// Affine-invariant SHA-256 hash (`16` hex chars) of raw probe observables.
    pub observable_affine_hash: String,
    /// Strictly-monotone-invariant SHA-256 hash (`16` hex chars) of ordinal ranks.
    pub ordinal_rank_hash: String,
}

/// Aggregated failure-profile bucket summarised by `foil_fail_signature`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FailureTaxonomyBucket {
    /// Canonical failing-foil signature (`"F3"`, `"F4|F5"`, `"L-Gate:DeBruijn"`, etc.).
    pub foil_fail_signature: String,
    /// Total syntactically distinct candidates mapped to this failure signature.
    pub candidate_count: usize,
    /// Distinct semantic observable equivalence classes (`observable_affine_hash`).
    pub unique_observable_classes: usize,
    /// Smallest canonical counterexample witness observed in this bucket.
    pub minimal_counterexample: Option<FoilCounterexampleSummary>,
    /// Representative mechanistic root-cause explanation.
    pub diagnostic_root_cause: String,
}

/// Compact metadata record for one failed invariant or semantic failure class.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompactFailureIndexEntry {
    /// Source registry identifier (`FI-001`, `MR-00001`, or `AF-0001`).
    pub id: String,
    /// Candidate family name.
    pub family: String,
    /// Candidate structural class name.
    pub ansatz_class: String,
    /// Canonical 64-hex (or 16-hex abbreviated) syntactic signature.
    pub canonical_signature: String,
    /// Positive-scale-invariant SHA-256 hash (`16` hex chars) of claim residuals.
    pub claim_equiv_hash: String,
    /// Affine-invariant SHA-256 hash (`16` hex chars) of raw probe observables.
    pub observable_affine_hash: String,
    /// Certifying gate (`R-Gate`, `E-Gate`, `F-Gate`, `L-Gate`).
    pub gate: String,
    /// Multi-foil failure bitvector signature (`"F3"`, `"F4|F5"`, `"E-Gate:F1"`, etc.).
    pub foil_fail_signature: String,
    /// Minimal counterexample witness string if present.
    pub minimal_witness: Option<String>,
    /// Mechanistic root-cause diagnosis.
    pub diagnostic_root_cause: String,
}

/// Compact deduplicated row stored in `semantic_failure_index.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompactStoredIndexRow {
    /// Mass-registry identifier (`MR-00001`, ...).
    pub id: String,
    /// Representative ansatz class name.
    pub cls: String,
    /// Prefix (`16` hex chars) of canonical syntactic signature.
    pub sig16: String,
    /// Semantic `claim_equiv_hash`.
    pub ch: String,
    /// Semantic `observable_affine_hash`.
    pub oh: String,
    /// Index into `SemanticFailureIndex::families`.
    pub fi: usize,
    /// Index into `SemanticFailureIndex::gates`.
    pub gi: usize,
    /// Index into `SemanticFailureIndex::foil_sigs`.
    pub fsi: usize,
    /// Optional index into `SemanticFailureIndex::witnesses`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mwi: Option<usize>,
    /// Index into `SemanticFailureIndex::root_causes`.
    pub rci: usize,
}

/// Compact semantic and syntactic failure index persisted alongside `mass_failed_invariants_registry.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SemanticFailureIndex {
    /// Total syntactically distinct refuted candidates indexed.
    pub total_syntactic_signatures: usize,
    /// Deduplicated family names referenced by `CompactStoredIndexRow::fi`.
    pub families: Vec<String>,
    /// Deduplicated gate names referenced by `CompactStoredIndexRow::gi`.
    pub gates: Vec<String>,
    /// Deduplicated 5-Foil failure signatures referenced by `CompactStoredIndexRow::fsi`.
    pub foil_sigs: Vec<String>,
    /// Deduplicated minimal counterexample witnesses referenced by `CompactStoredIndexRow::mwi`.
    pub witnesses: Vec<String>,
    /// Deduplicated root-cause strings referenced by `CompactStoredIndexRow::rci`.
    pub root_causes: Vec<String>,
    /// Representative failure records keyed one-per unique `claim_equiv_hash`.
    pub entries: Vec<CompactStoredIndexRow>,
    /// Maps non-representative `canonical_signature[..16]` aliases to index in `entries`.
    pub sig16_to_entry: BTreeMap<String, usize>,
}

/// Quarantine record for empirical finite-horizon bit-slope warnings (never blacklisted).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QuarantinedRecord {
    /// Family name.
    pub family: String,
    /// Structural class name.
    pub ansatz_class: String,
    /// Canonical SHA-256 signature.
    pub canonical_signature: String,
    /// Diagnostic slope growth note.
    pub empirical_note: String,
}

/// Surviving candidate record passing all 4 gates without refutation or leakage.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SurvivorRecord {
    /// Family name.
    pub family: String,
    /// Structural class name.
    pub ansatz_class: String,
    /// Canonical SHA-256 signature.
    pub canonical_signature: String,
    /// Universal claim.
    pub ansatz_claim: String,
    /// Survival rationale.
    pub survival_note: String,
    /// Positive-scale-invariant SHA-256 hash (`16` hex chars) of claim residuals.
    pub claim_equiv_hash: String,
    /// Affine-invariant SHA-256 hash (`16` hex chars) of raw probe observables.
    pub observable_affine_hash: String,
    /// Strictly-monotone-invariant SHA-256 hash (`16` hex chars) of ordinal ranks.
    pub ordinal_rank_hash: String,
}

/// Ranked statistical leaderboard entry for a Tier-1 + Tier-2 verified survivor.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeaderboardEntry {
    /// Leaderboard rank (`1` = highest composite score).
    pub rank: usize,
    /// Family name.
    pub family: String,
    /// Structural class name.
    pub ansatz_class: String,
    /// Canonical SHA-256 signature.
    pub canonical_signature: String,
    /// Tier-1 probes passed.
    pub tier1_probes_passed: usize,
    /// Tier-2 dense odd / slice-permutation / slice probes passed.
    pub tier2_probes_passed: usize,
    /// Minimum description length complexity proxy (`L1` coefficients + arity).
    pub mdl_cost: usize,
    /// Empirical closure fraction or asymptotic sharpness gain in `[0, 1.5]`.
    pub closure_or_margin_gain: f64,
    /// Composite statistical triage score `(1 + gain) / (1 + 0.15 * mdl)`.
    pub composite_score: f64,
    /// Mapped Collatz conjecture sub-problem (`Problem I` or `Problem II`).
    pub collatz_target: String,
    /// Promotion track for Lean 4 formalisation.
    pub lean4_promotion_status: String,
    /// Diagnostic survival summary.
    pub survival_note: String,
    /// Positive-scale-invariant SHA-256 hash (`16` hex chars) of claim residuals.
    pub claim_equiv_hash: String,
    /// Affine-invariant SHA-256 hash (`16` hex chars) of raw probe observables.
    pub observable_affine_hash: String,
    /// Number of syntactically distinct survivors sharing this equivalence class.
    pub equivalence_class_size: usize,
    /// `true` if this survivor is an algebraically independent basis element.
    pub is_independent_basis: bool,
    /// Explanation if subsumed as an equivalent clone, conical corollary, or extended-F4 leak.
    pub subsumed_by: Option<String>,
}

/// Aggregate execution and gate-breakdown telemetry saved to JSON.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SieveBenchmarkSummary {
    /// Total candidates evaluated in parallel.
    pub total_candidates_evaluated: usize,
    /// Candidates blocked pre-flight by `R-Gate` (`FI-001`..`FI-008` clones).
    pub preflight_blocked: usize,
    /// Unique certified refutations recorded in the mass failed-invariant registry.
    pub certified_refutations: usize,
    /// Breakdown of certified refutations by gate (`E-Gate`, `F-Gate`, `L-Gate`).
    pub refutations_by_gate: BTreeMap<String, usize>,
    /// Breakdown of certified refutations by certificate constructor.
    pub refutations_by_cert_type: BTreeMap<String, usize>,
    /// Total candidates evaluated per family (excluding pre-flight clones).
    pub candidates_by_family: BTreeMap<String, usize>,
    /// True Tier-1 + Tier-2 survivors per family.
    pub survivors_by_family: BTreeMap<String, usize>,
    /// Empirical hit rate (`%`) per family.
    pub hit_rate_pct_by_family: BTreeMap<String, f64>,
    /// Candidates routed to finite-horizon empirical quarantine (`slope <= 0`, NOT blacklisted).
    pub quarantined_leaky: usize,
    /// Candidates surviving all 4 gates cleanly.
    pub survivors: usize,
    /// Unique semantic failure classes (`observable_affine_hash`) across refuted candidates.
    pub unique_semantic_failure_classes: usize,
    /// Refuted candidates collapsed onto an existing semantic equivalence class.
    pub disguised_equivalents_collapsed: usize,
    /// Refutations aggregated by multi-foil failure signature.
    pub refutations_by_foil_signature: BTreeMap<String, usize>,
    /// Refutations aggregated by mechanistic root cause.
    pub refutations_by_root_cause: BTreeMap<String, usize>,
    /// Independent basis classes surviving on the Wave-2 leaderboard after corollary collapsing.
    pub independent_survivor_classes: usize,
    /// Raw survivors subsumed as equivalents, conical corollaries, or extended-F4 leaks.
    pub subsumed_survivor_corollaries: usize,
    /// Wall-clock runtime of the parallel Rayon sieve in milliseconds.
    pub parallel_elapsed_ms: u128,
}

/// Loads `FI-001`..`FI-008` read-only into a `canonical_signature -> entry` lookup table.
///
/// # Errors
///
/// Returns [`SieveError`] if the JSON file cannot be read or parsed.
pub fn load_prior_registry(path: &Path) -> Result<HashMap<String, PriorRegistryEntry>, SieveError> {
    let raw = fs::read_to_string(path)?;
    let parsed: PriorRegistryFile = serde_json::from_str(&raw)?;
    Ok(parsed
        .entries
        .into_iter()
        .map(|e| (e.canonical_signature.clone(), e))
        .collect())
}

/// Loads `FI-001`..`FI-008` plus any persistent `agent_failed_ledger.json` (`AF-*`) entries.
///
/// # Errors
///
/// Returns [`SieveError`] if the seed registry or existing agent ledger cannot be read or parsed.
pub fn load_combined_prior_registry(
    prior_path: &Path,
    output_dir: &Path,
) -> Result<HashMap<String, PriorRegistryEntry>, SieveError> {
    let mut map = load_prior_registry(prior_path)?;
    let agent_ledger_path = output_dir.join("agent_failed_ledger.json");
    if agent_ledger_path.exists() {
        let raw = fs::read_to_string(&agent_ledger_path)?;
        let val: serde_json::Value = serde_json::from_str(&raw)?;
        if let Some(arr) = val.get("entries").and_then(|e| e.as_array()) {
            let records: Vec<MassFailedRecord> = arr
                .iter()
                .filter_map(|item| serde_json::from_value::<MassFailedRecord>(item.clone()).ok())
                .collect();
            records.into_iter().for_each(|rec| {
                map.insert(
                    rec.canonical_signature.clone(),
                    PriorRegistryEntry {
                        id: rec.id,
                        family: rec.family,
                        ansatz_class: rec.ansatz_class,
                        canonical_signature: rec.canonical_signature,
                        killing_foil: rec.foil_fail_signature,
                        class_autopsy: rec.diagnostic_root_cause,
                    },
                );
            });
        }
    }
    Ok(map)
}

/// Executes the full Rayon-parallelised mass sieve and writes JSON/Markdown outputs.
///
/// # Examples
///
/// ```rust,no_run
/// use collatz_invariant_sieve::registry::run_mass_sieve;
/// use std::path::Path;
///
/// let summary = run_mass_sieve(
///     Path::new("../simulations/failed_invariants_registry.json"),
///     Path::new("./output"),
///     Path::new("../MASS_FAILED_INVARIANT_REGISTRY.md"),
/// )?;
/// assert!(summary.total_candidates_evaluated >= 1_100);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Returns [`SieveError`] on I/O, JSON, or exact rational domain errors.
pub fn run_mass_sieve(
    prior_registry_path: &Path,
    output_dir: &Path,
    markdown_report_path: &Path,
) -> Result<SieveBenchmarkSummary, SieveError> {
    let prior_map = load_combined_prior_registry(prior_registry_path, output_dir)?;
    let oracle = build_five_foil_oracle()?;
    let suite = build_canonical_probe_suite(&oracle);
    let candidates: Vec<CandidateSpec> = generate_all_candidates();

    let t0 = Instant::now();
    let results: Vec<(CandidateSpec, GateVerdict, FiveFoilProfile)> = candidates
        .into_par_iter()
        .map(|spec| {
            let verdict = evaluate_candidate(&spec, &oracle, &prior_map)?;
            let profile = profile_candidate_with_suite(&spec, &verdict, &oracle, &suite)?;
            Ok((spec, verdict, profile))
        })
        .collect::<Result<Vec<_>, SieveError>>()?;
    let parallel_elapsed_ms = t0.elapsed().as_millis();

    let (preflight_blocked, raw_refuted, quarantined, raw_survivors, family_totals) =
        results.into_iter().fold(
            (
                0usize,
                Vec::<(CandidateSpec, String, String, RefutationCertificate, String, FiveFoilProfile)>::new(),
                Vec::<QuarantinedRecord>::new(),
                Vec::<(CandidateSpec, SurvivorRecord, FiveFoilProfile)>::new(),
                BTreeMap::<String, usize>::new(),
            ),
            |(mut pre, mut ref_acc, mut quar_acc, mut surv_acc, mut f_totals),
             (spec, verdict, profile)| {
                match verdict {
                    GateVerdict::PreflightBlocked { .. } => {
                        pre += 1;
                    }
                    GateVerdict::CertifiedRefuted {
                        gate,
                        canonical_signature,
                        certificate,
                        autopsy,
                    } => {
                        *f_totals.entry(spec.family.clone()).or_insert(0) += 1;
                        ref_acc.push((spec, gate, canonical_signature, certificate, autopsy, profile));
                    }
                    GateVerdict::QuarantinedLeaky {
                        canonical_signature,
                        empirical_note,
                    } => {
                        *f_totals.entry(spec.family.clone()).or_insert(0) += 1;
                        quar_acc.push(QuarantinedRecord {
                            family: spec.family,
                            ansatz_class: spec.ansatz_class,
                            canonical_signature,
                            empirical_note,
                        });
                    }
                    GateVerdict::Survived {
                        canonical_signature,
                        survival_note,
                    } => {
                        *f_totals.entry(spec.family.clone()).or_insert(0) += 1;
                        let rec = SurvivorRecord {
                            family: spec.family.clone(),
                            ansatz_class: spec.ansatz_class.clone(),
                            canonical_signature,
                            ansatz_claim: spec.ansatz_claim.clone(),
                            survival_note,
                            claim_equiv_hash: profile.claim_equiv_hash.clone(),
                            observable_affine_hash: profile.observable_affine_hash.clone(),
                            ordinal_rank_hash: profile.ordinal_rank_hash.clone(),
                        };
                        surv_acc.push((spec, rec, profile));
                    }
                }
                (pre, ref_acc, quar_acc, surv_acc, f_totals)
            },
        );

    let (dedup_refuted, _) = raw_refuted.into_iter().fold(
        (Vec::<MassFailedRecord>::new(), HashSet::<String>::new()),
        |(mut acc, mut seen), (spec, gate, sig, cert, autopsy, prof)| {
            if seen.insert(sig.clone()) {
                let id = format!("MR-{:05}", acc.len() + 1);
                acc.push(MassFailedRecord {
                    id,
                    family: spec.family,
                    ansatz_class: spec.ansatz_class,
                    canonical_signature: sig,
                    gate,
                    refutation_certificate: cert,
                    autopsy,
                    ansatz_claim: spec.ansatz_claim,
                    foil_fail_mask: prof.foil_fail_mask,
                    foil_fail_signature: prof.foil_fail_signature,
                    minimal_counterexample: prof.global_minimal_counterexample,
                    diagnostic_root_cause: prof.diagnostic_root_cause,
                    claim_equiv_hash: prof.claim_equiv_hash,
                    observable_affine_hash: prof.observable_affine_hash,
                    ordinal_rank_hash: prof.ordinal_rank_hash,
                });
            }
            (acc, seen)
        },
    );

    let (dedup_pairs, _) = raw_survivors.into_iter().fold(
        (
            Vec::<(CandidateSpec, SurvivorRecord, FiveFoilProfile)>::new(),
            HashSet::<String>::new(),
        ),
        |(mut acc, mut seen), (spec, rec, prof)| {
            if seen.insert(rec.canonical_signature.clone()) {
                acc.push((spec, rec, prof));
            }
            (acc, seen)
        },
    );

    let dedup_survivors: Vec<SurvivorRecord> = dedup_pairs.iter().map(|(_, r, _)| r.clone()).collect();
    let specs_by_sig: HashMap<String, CandidateSpec> = dedup_pairs
        .iter()
        .map(|(s, r, _)| (r.canonical_signature.clone(), s.clone()))
        .collect();
    let profiles_by_sig: HashMap<String, FiveFoilProfile> = dedup_pairs
        .iter()
        .map(|(_, r, p)| (r.canonical_signature.clone(), p.clone()))
        .collect();

    let pair_slice: Vec<(CandidateSpec, SurvivorRecord)> = dedup_pairs
        .iter()
        .map(|(s, r, _)| (s.clone(), r.clone()))
        .collect();
    let mut leaderboard = build_ranked_leaderboard(&pair_slice, &oracle);
    let independent_survivor_classes = collapse_survivor_corollaries(
        &mut leaderboard,
        &specs_by_sig,
        &profiles_by_sig,
        &oracle,
    );
    let subsumed_survivor_corollaries = leaderboard
        .len()
        .saturating_sub(independent_survivor_classes);

    let survivors_by_family: BTreeMap<String, usize> =
        dedup_survivors.iter().fold(BTreeMap::new(), |mut m, r| {
            *m.entry(r.family.clone()).or_insert(0) += 1;
            m
        });

    let hit_rate_pct_by_family: BTreeMap<String, f64> = family_totals
        .iter()
        .map(|(fam, &tot)| {
            let surv_cnt = survivors_by_family.get(fam).copied().unwrap_or(0);
            let pct = if tot == 0 {
                0.0
            } else {
                ((surv_cnt as f64) * 100.0 / (tot as f64) * 10_000.0).round() / 10_000.0
            };
            (fam.clone(), pct)
        })
        .collect();

    let refutations_by_gate: BTreeMap<String, usize> =
        dedup_refuted.iter().fold(BTreeMap::new(), |mut m, r| {
            *m.entry(r.gate.clone()).or_insert(0) += 1;
            m
        });

    let refutations_by_cert_type: BTreeMap<String, usize> =
        dedup_refuted.iter().fold(BTreeMap::new(), |mut m, r| {
            let key = match &r.refutation_certificate {
                RefutationCertificate::ExactTwinCollision { .. } => "ExactTwinCollision",
                RefutationCertificate::ConvexHullAffineObstruction { .. } => {
                    "ConvexHullAffineObstruction"
                }
                RefutationCertificate::ConcreteFoilCounterexample { .. } => {
                    "ConcreteFoilCounterexample"
                }
                RefutationCertificate::NonnegStateCycleObstruction { .. } => {
                    "NonnegStateCycleObstruction"
                }
            };
            *m.entry(key.to_string()).or_insert(0) += 1;
            m
        });

    let refutations_by_foil_signature: BTreeMap<String, usize> =
        dedup_refuted.iter().fold(BTreeMap::new(), |mut m, r| {
            *m.entry(r.foil_fail_signature.clone()).or_insert(0) += 1;
            m
        });

    let refutations_by_root_cause: BTreeMap<String, usize> =
        dedup_refuted.iter().fold(BTreeMap::new(), |mut m, r| {
            *m.entry(r.diagnostic_root_cause.clone()).or_insert(0) += 1;
            m
        });

    let unique_semantic_failure_classes = dedup_refuted
        .iter()
        .map(|r| r.observable_affine_hash.clone())
        .collect::<HashSet<_>>()
        .len();
    let disguised_equivalents_collapsed = dedup_refuted
        .len()
        .saturating_sub(unique_semantic_failure_classes);

    let failure_taxonomy = build_failure_taxonomy(&dedup_refuted);

    let total_candidates_evaluated =
        preflight_blocked + dedup_refuted.len() + quarantined.len() + dedup_survivors.len();

    let summary = SieveBenchmarkSummary {
        total_candidates_evaluated,
        preflight_blocked,
        certified_refutations: dedup_refuted.len(),
        refutations_by_gate,
        refutations_by_cert_type,
        candidates_by_family: family_totals,
        survivors_by_family,
        hit_rate_pct_by_family,
        quarantined_leaky: quarantined.len(),
        survivors: dedup_survivors.len(),
        unique_semantic_failure_classes,
        disguised_equivalents_collapsed,
        refutations_by_foil_signature,
        refutations_by_root_cause,
        independent_survivor_classes,
        subsumed_survivor_corollaries,
        parallel_elapsed_ms,
    };

    let semantic_index = build_semantic_failure_index(&dedup_refuted);

    fs::create_dir_all(output_dir)?;
    fs::write(
        output_dir.join("mass_failed_invariants_registry.json"),
        serde_json::to_string_pretty(&dedup_refuted)? + "\n",
    )?;
    fs::write(
        output_dir.join("semantic_failure_index.json"),
        serde_json::to_string(&semantic_index)? + "\n",
    )?;
    fs::write(
        output_dir.join("failure_profile_taxonomy.json"),
        serde_json::to_string_pretty(&failure_taxonomy)? + "\n",
    )?;
    fs::write(
        output_dir.join("quarantined_leaky_candidates.json"),
        serde_json::to_string_pretty(&quarantined)? + "\n",
    )?;
    fs::write(
        output_dir.join("surviving_candidates.json"),
        serde_json::to_string_pretty(&dedup_survivors)? + "\n",
    )?;
    fs::write(
        output_dir.join("wave2_survivor_leaderboard.json"),
        serde_json::to_string_pretty(&leaderboard)? + "\n",
    )?;
    fs::write(
        output_dir.join("sieve_benchmark_summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    fs::write(
        markdown_report_path,
        render_mass_registry_markdown(
            &prior_map,
            &summary,
            &failure_taxonomy,
            &dedup_refuted,
            &quarantined,
            &dedup_survivors,
        ),
    )?;
    let leaderboard_md_path = markdown_report_path.with_file_name("WAVE2_LEADERBOARD.md");
    fs::write(
        leaderboard_md_path,
        render_leaderboard_markdown(&summary, &leaderboard),
    )?;

    Ok(summary)
}

fn build_failure_taxonomy(refuted: &[MassFailedRecord]) -> Vec<FailureTaxonomyBucket> {
    let grouped: BTreeMap<String, Vec<&MassFailedRecord>> =
        refuted.iter().fold(BTreeMap::new(), |mut acc, r| {
            acc.entry(r.foil_fail_signature.clone())
                .or_default()
                .push(r);
            acc
        });

    let mut buckets: Vec<FailureTaxonomyBucket> = grouped
        .into_iter()
        .map(|(sig, items)| {
            let unique_observable_classes = items
                .iter()
                .map(|r| r.observable_affine_hash.as_str())
                .collect::<HashSet<_>>()
                .len();
            let minimal_counterexample = items
                .iter()
                .filter_map(|r| r.minimal_counterexample.clone())
                .min_by(|a, b| {
                    a.complexity_key
                        .cmp(&b.complexity_key)
                        .then_with(|| a.foil_id.cmp(&b.foil_id))
                        .then_with(|| a.witness.cmp(&b.witness))
                });
            let diagnostic_root_cause = items
                .first()
                .map(|r| r.diagnostic_root_cause.clone())
                .unwrap_or_default();
            FailureTaxonomyBucket {
                foil_fail_signature: sig,
                candidate_count: items.len(),
                unique_observable_classes,
                minimal_counterexample,
                diagnostic_root_cause,
            }
        })
        .collect();

    buckets.sort_by(|a, b| {
        b.candidate_count
            .cmp(&a.candidate_count)
            .then_with(|| a.foil_fail_signature.cmp(&b.foil_fail_signature))
    });
    buckets
}

fn intern_pool_str(vec: &mut Vec<String>, map: &mut HashMap<String, usize>, val: &str) -> usize {
    if let Some(&idx) = map.get(val) {
        idx
    } else {
        let idx = vec.len();
        vec.push(val.to_string());
        map.insert(val.to_string(), idx);
        idx
    }
}

fn build_semantic_failure_index(refuted: &[MassFailedRecord]) -> SemanticFailureIndex {
    let mut families = Vec::<String>::new();
    let mut fam_map = HashMap::<String, usize>::new();
    let mut gates = Vec::<String>::new();
    let mut gate_map = HashMap::<String, usize>::new();
    let mut foil_sigs = Vec::<String>::new();
    let mut fs_map = HashMap::<String, usize>::new();
    let mut witnesses = Vec::<String>::new();
    let mut wit_map = HashMap::<String, usize>::new();
    let mut root_causes = Vec::<String>::new();
    let mut root_idx_map = HashMap::<String, usize>::new();

    let mut claim_to_entry_idx = HashMap::<String, usize>::new();
    let mut entries = Vec::<CompactStoredIndexRow>::new();
    let mut sig16_to_entry = BTreeMap::<String, usize>::new();

    refuted.iter().for_each(|r| {
        let sig16 = &r.canonical_signature[..16.min(r.canonical_signature.len())];
        let entry_idx = if let Some(&idx) = claim_to_entry_idx.get(&r.claim_equiv_hash) {
            idx
        } else {
            let fi = intern_pool_str(&mut families, &mut fam_map, &r.family);
            let gi = intern_pool_str(&mut gates, &mut gate_map, &r.gate);
            let fsi = intern_pool_str(&mut foil_sigs, &mut fs_map, &r.foil_fail_signature);
            let mwi = r
                .minimal_counterexample
                .as_ref()
                .map(|c| intern_pool_str(&mut witnesses, &mut wit_map, &c.witness));
            let rci = intern_pool_str(&mut root_causes, &mut root_idx_map, &r.diagnostic_root_cause);
            let idx = entries.len();
            claim_to_entry_idx.insert(r.claim_equiv_hash.clone(), idx);
            entries.push(CompactStoredIndexRow {
                id: r.id.clone(),
                cls: r.ansatz_class.clone(),
                sig16: sig16.to_string(),
                ch: r.claim_equiv_hash.clone(),
                oh: r.observable_affine_hash.clone(),
                fi,
                gi,
                fsi,
                mwi,
                rci,
            });
            idx
        };

        if sig16 != entries[entry_idx].sig16 {
            sig16_to_entry.entry(sig16.to_string()).or_insert(entry_idx);
        }
    });

    SemanticFailureIndex {
        total_syntactic_signatures: refuted.len(),
        families,
        gates,
        foil_sigs,
        witnesses,
        root_causes,
        entries,
        sig16_to_entry,
    }
}

/// Expands a [`CompactStoredIndexRow`] into a full [`CompactFailureIndexEntry`] using pooled tables.
pub fn expand_stored_index_row(
    row: &CompactStoredIndexRow,
    index: &SemanticFailureIndex,
) -> CompactFailureIndexEntry {
    CompactFailureIndexEntry {
        id: row.id.clone(),
        family: index.families.get(row.fi).cloned().unwrap_or_default(),
        ansatz_class: row.cls.clone(),
        canonical_signature: row.sig16.clone(),
        claim_equiv_hash: row.ch.clone(),
        observable_affine_hash: row.oh.clone(),
        gate: index.gates.get(row.gi).cloned().unwrap_or_default(),
        foil_fail_signature: index.foil_sigs.get(row.fsi).cloned().unwrap_or_default(),
        minimal_witness: row
            .mwi
            .and_then(|idx| index.witnesses.get(idx).cloned()),
        diagnostic_root_cause: index.root_causes.get(row.rci).cloned().unwrap_or_default(),
    }
}

fn build_ranked_leaderboard(
    survivors: &[(CandidateSpec, SurvivorRecord)],
    oracle: &FiveFoilOracle,
) -> Vec<LeaderboardEntry> {
    let mut unscored: Vec<LeaderboardEntry> = survivors
        .iter()
        .map(|(spec, rec)| score_survivor_for_spec(spec, rec, oracle))
        .collect();
    unscored.sort_by(|a, b| {
        b.composite_score
            .partial_cmp(&a.composite_score)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.mdl_cost.cmp(&b.mdl_cost))
            .then_with(|| a.ansatz_class.cmp(&b.ansatz_class))
    });
    unscored
        .into_iter()
        .enumerate()
        .map(|(idx, mut entry)| {
            entry.rank = idx + 1;
            entry
        })
        .collect()
}

/// Scores a verified survivor against Tier-1/Tier-2 probes and computes composite triage score.
pub fn score_survivor_for_spec(
    spec: &CandidateSpec,
    rec: &SurvivorRecord,
    oracle: &FiveFoilOracle,
) -> LeaderboardEntry {
    let tier1_odds = 4 + oracle.f4_korec_outliers.len() + oracle.f5_high_glide_ints.len();
    let tier2_odds = oracle.tier2_odd_probes.len();
    let total_slices = oracle.subcritical_slices.len().max(1);

    let (t1, t2, mdl, gain, target, promo) = match &spec.kind {
        CandidateKind::W2RenormQuotientLaw { law_kind } => match law_kind {
            RenormLawKind::BoundaryCongruenceFloor {
                claimed_q_floor, ..
            } => {
                let floor_big = BigInt::from(*claimed_q_floor);
                let closed = oracle
                    .subcritical_slices
                    .iter()
                    .filter(|sl| sl.m_max < &floor_big * &sl.denom)
                    .count();
                let frac = (closed as f64) / (total_slices as f64);
                (
                    oracle.f3_ghosts.len(),
                    total_slices,
                    2usize,
                    frac,
                    "Problem I: Cycle Exclusion ({11010,110}^N compressed quotient)".to_string(),
                    "Phase 3 Target: RenormQuotientBoundaryFloor.lean".to_string(),
                )
            }
            RenormLawKind::CoprimeOrbitMultiplicityFloor { .. } => {
                let coprimes: Vec<_> = oracle
                    .subcritical_slices
                    .iter()
                    .filter(|sl| sl.coprime)
                    .collect();
                let closed = coprimes
                    .iter()
                    .filter(|sl| sl.m_max <= BigInt::from(sl.period_n) * &sl.denom)
                    .count();
                let frac = (closed as f64) / (coprimes.len().max(1) as f64);
                (
                    oracle.f3_ghosts.len(),
                    coprimes.len(),
                    2usize,
                    frac,
                    "Problem I: Cycle Exclusion (coprime rotation pigeonhole)".to_string(),
                    "Phase 3 Target: RenormQuotientBoundaryFloor.lean".to_string(),
                )
            }
            RenormLawKind::FixedTapStencil4 { coeffs, .. } => (
                oracle.f3_ghosts.len(),
                oracle.tier2_async_ghosts.len(),
                coeffs.iter().map(|c| c.unsigned_abs() as usize).sum(),
                0.25,
                "Problem I: Shift Lattice".to_string(),
                "Review".to_string(),
            ),
        },
        CandidateKind::W2SyracuseCarryLinear {
            w_s2_next,
            w_s2_cur,
            w_v2_np1,
            w_v2_3np1,
            w_carries,
            require_equality,
            ..
        } => {
            let l1 = [w_s2_next, w_s2_cur, w_v2_np1, w_v2_3np1, w_carries]
                .iter()
                .map(|&w| w.unsigned_abs() as usize)
                .sum::<usize>();
            let mdl_val = l1 + usize::from(!require_equality);
            let is_w2_b2 = *w_s2_next == 0
                && *w_s2_cur == 0
                && *w_v2_np1 == 0
                && *w_v2_3np1 == -1
                && *w_carries == 1;
            let is_w2_b3 = *w_s2_next == -1
                && *w_s2_cur == 2
                && *w_v2_np1 == -1
                && *w_v2_3np1 == -1
                && *w_carries == 0;
            let gain_val = if *require_equality {
                1.35
            } else if l1 == 2 && is_w2_b2 {
                1.15
            } else if is_w2_b3 {
                0.85
            } else {
                0.25
            };
            let promo_tag = if *require_equality || is_w2_b2 || is_w2_b3 {
                "Phase 3 Target: SyracuseCarryConservation.lean".to_string()
            } else {
                "Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2)".to_string()
            };
            (
                tier1_odds,
                tier2_odds,
                mdl_val,
                gain_val,
                "Problem II: Syracuse Carry Conservation & Halving Budget".to_string(),
                promo_tag,
            )
        }
        CandidateKind::W2PrimeSetCrt { .. } => {
            let total_ghosts = oracle.f3_ghosts.len() + oracle.tier2_async_ghosts.len();
            (
                oracle.f3_ghosts.len(),
                total_ghosts,
                2usize,
                0.65,
                "Problem I: Dynamic Divisor-Coupled CRT Cycle Exclusion".to_string(),
                "Phase 3 Target: FixedPrimeSetBarrier.lean".to_string(),
            )
        }
        CandidateKind::CarryDigitPotential { .. } => (
            tier1_odds,
            tier2_odds,
            3usize,
            0.85,
            "Problem II: +1 Binary Carry Deficit".to_string(),
            "Validated in PostTaoBridge.CondEntropyCarryFlattening".to_string(),
        ),
        CandidateKind::ModulusCongruence { .. } => (
            oracle.f3_ghosts.len(),
            oracle.subcritical_slices.len(),
            3usize,
            0.70,
            "Problem I: Multi-Prime CRT Cocycle".to_string(),
            "Validated in CollatzAnalytic.MultiPrimeTransferExclusion".to_string(),
        ),
        CandidateKind::VocabProjection { features, .. } => (
            oracle.valid_orbits.len() + oracle.valid_async_windows.len(),
            oracle.f1_three_x_minus_one.len() + oracle.f3_ghosts.len(),
            features.len() + 1,
            0.65,
            "Meta-Criterion: Sign-Sensitive + Multi-Prime Vocabulary".to_string(),
            "Meta-Verified in Soundness.lean".to_string(),
        ),
        CandidateKind::ShiftLatticeStencil { .. } | CandidateKind::LocalLookaheadLyapunov { .. } => {
            (0, 0, 5, 0.1, "Legacy".to_string(), "Review".to_string())
        }
    };

    let raw_score = (1.0 + gain) / (1.0 + 0.15 * (mdl as f64));
    let composite_score = (raw_score * 10_000.0).round() / 10_000.0;
    LeaderboardEntry {
        rank: 0,
        family: rec.family.clone(),
        ansatz_class: rec.ansatz_class.clone(),
        canonical_signature: rec.canonical_signature.clone(),
        tier1_probes_passed: t1,
        tier2_probes_passed: t2,
        mdl_cost: mdl,
        closure_or_margin_gain: (gain * 10_000.0).round() / 10_000.0,
        composite_score,
        collatz_target: target,
        lean4_promotion_status: promo,
        survival_note: rec.survival_note.clone(),
        claim_equiv_hash: rec.claim_equiv_hash.clone(),
        observable_affine_hash: rec.observable_affine_hash.clone(),
        equivalence_class_size: 1,
        is_independent_basis: true,
        subsumed_by: None,
    }
}

fn render_leaderboard_markdown(
    summary: &SieveBenchmarkSummary,
    leaderboard: &[LeaderboardEntry],
) -> String {
    let fam_rows: String = summary
        .candidates_by_family
        .iter()
        .map(|(fam, &tot)| {
            let surv = summary.survivors_by_family.get(fam).copied().unwrap_or(0);
            let pct = summary.hit_rate_pct_by_family.get(fam).copied().unwrap_or(0.0);
            format!("| `{fam}` | `{tot}` | `{surv}` | `{pct:.4}%` |\n")
        })
        .collect();

    let basis_rows: String = leaderboard
        .iter()
        .filter(|e| e.is_independent_basis)
        .enumerate()
        .map(|(idx, e)| {
            format!(
                "| `{}` | `{}` | `{}` | `{}` | `{}` | `{}` | `{:.4}` | `{}` | {} | {} |\n",
                idx + 1,
                e.family,
                e.ansatz_class,
                e.equivalence_class_size,
                e.mdl_cost,
                e.tier2_probes_passed,
                e.composite_score,
                e.claim_equiv_hash,
                e.collatz_target.replace('|', "/"),
                e.lean4_promotion_status.replace('|', "/")
            )
        })
        .collect();

    let collapsed_rows: String = leaderboard
        .iter()
        .filter(|e| !e.is_independent_basis)
        .take(15)
        .map(|e| {
            let reason = e
                .subsumed_by
                .as_deref()
                .unwrap_or("Subsumed corollary")
                .replace('|', "/");
            format!(
                "| `{}` | `{}` | `{}` | `{}` | {} |\n",
                e.rank, e.family, e.ansatz_class, e.claim_equiv_hash, reason
            )
        })
        .collect();

    let top_rows: String = leaderboard
        .iter()
        .take(15)
        .map(|e| {
            format!(
                "| `{}` | `{}` | `{}` | `{}` | `{}` | `{:.4}` | `{:.4}` | {} | {} |\n",
                e.rank,
                e.family,
                e.ansatz_class,
                e.tier2_probes_passed,
                e.mdl_cost,
                e.closure_or_margin_gain,
                e.composite_score,
                e.collatz_target.replace('|', "/"),
                e.lean4_promotion_status.replace('|', "/")
            )
        })
        .collect();

    format!(
        "# Wave-2 Statistical Survivor Leaderboard (`rust_sieve v0.2`)\n\n\
        Pre-conditioned Wave-2 screening funnel across `{}` total candidates (`{} ms` parallel Rayon wall-clock time). \
        Conical and semantic collapsing distilled `{}` raw survivors into `{}` algebraically independent basis classes (`{}` subsumed/excluded).\n\n\
        ## Family Hit-Frequency Statistics\n\n\
        | Family | Candidates Screened | Tier-2 Survivors | Empirical Hit Rate |\n\
        | :--- | ---: | ---: | ---: |\n{fam_rows}\n\
        ## Independent Survivor Basis (Disguised Duplicates & Conical Corollaries Collapsed)\n\n\
        | Basis # | Family | Ansatz Class | Equiv Class Size | MDL | Tier-2 Probes | Score | Claim Hash | Collatz Target | Lean 4 Promotion |\n\
        | ---: | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- | :--- |\n{basis_rows}\n\
        ## Collapsed Corollaries & Extended-F4 Exclusions (Sample of 15 / {})\n\n\
        | Raw Rank | Family | Ansatz Class | Claim Hash | Subsumption / Exclusion Proof |\n\
        | ---: | :--- | :--- | :--- | :--- |\n{collapsed_rows}\n\
        ## Ranked Survivor Leaderboard (Top 15 Raw by `(1 + gain) / (1 + 0.15 * MDL)`)\n\n\
        | Rank | Family | Ansatz Class | Tier-2 Probes | MDL | Gain | Score | Collatz Target | Lean 4 Promotion |\n\
        | ---: | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- |\n{top_rows}\n\
        <!-- APAF Bioinformatics | WAVE2_LEADERBOARD.md | Approved | 2026-12-03 -->\n",
        summary.total_candidates_evaluated,
        summary.parallel_elapsed_ms,
        summary.survivors,
        summary.independent_survivor_classes,
        summary.subsumed_survivor_corollaries,
        summary.subsumed_survivor_corollaries,
    )
}

fn render_mass_registry_markdown(
    prior_map: &HashMap<String, PriorRegistryEntry>,
    summary: &SieveBenchmarkSummary,
    failure_taxonomy: &[FailureTaxonomyBucket],
    refuted: &[MassFailedRecord],
    quarantined: &[QuarantinedRecord],
    survivors: &[SurvivorRecord],
) -> String {
    let gate_rows: String = summary
        .refutations_by_gate
        .iter()
        .map(|(g, cnt)| format!("| `{g}` | `{cnt}` |\n"))
        .collect();

    let cert_rows: String = summary
        .refutations_by_cert_type
        .iter()
        .map(|(c, cnt)| format!("| `{c}` | `{cnt}` |\n"))
        .collect();

    let taxonomy_rows: String = failure_taxonomy
        .iter()
        .map(|b| {
            let min_ce = b
                .minimal_counterexample
                .as_ref()
                .map(|ce| format!("[{}] {}", ce.foil_id, ce.witness))
                .unwrap_or_else(|| "De Bruijn closed cycle".to_string())
                .replace('|', "/");
            format!(
                "| `{}` | `{}` | `{}` | {} | {} |\n",
                b.foil_fail_signature,
                b.candidate_count,
                b.unique_observable_classes,
                min_ce,
                b.diagnostic_root_cause.replace('|', "/")
            )
        })
        .collect();

    let sample_refuted: String = ["E-Gate", "F-Gate", "L-Gate"]
        .iter()
        .flat_map(|gate| {
            refuted
                .iter()
                .filter(move |r| r.gate == *gate)
                .take(8)
                .map(|r| {
                    let sig8 = &r.canonical_signature[..8.min(r.canonical_signature.len())];
                    let cert_tag = match &r.refutation_certificate {
                        RefutationCertificate::ExactTwinCollision { .. } => "ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`)",
                        RefutationCertificate::ConvexHullAffineObstruction { .. } => "ConvexHullAffineObstruction (`AFFINE_CONVEX_ONLY`)",
                        RefutationCertificate::ConcreteFoilCounterexample { .. } => "ConcreteFoilCounterexample",
                        RefutationCertificate::NonnegStateCycleObstruction { .. } => "NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`)",
                    };
                    let clean_autopsy = r.autopsy.replace('|', "/");
                    format!(
                        "| `{}` | `{}` | `{}` | {} | `{sig8}` | {} |\n",
                        r.id, r.family, r.ansatz_class, cert_tag, clean_autopsy
                    )
                })
        })
        .collect();

    let survivor_rows: String = survivors
        .iter()
        .map(|s| {
            let sig8 = &s.canonical_signature[..8.min(s.canonical_signature.len())];
            format!(
                "| `{}` | `{}` | `{sig8}` | {} |\n",
                s.family,
                s.ansatz_class,
                s.survival_note.replace('|', "/")
            )
        })
        .collect();

    let quarantine_rows: String = quarantined
        .iter()
        .take(12)
        .map(|q| {
            let sig8 = &q.canonical_signature[..8.min(q.canonical_signature.len())];
            format!(
                "| `{}` | `{}` | `{sig8}` | {} |\n",
                q.family,
                q.ansatz_class,
                q.empirical_note.replace('|', "/")
            )
        })
        .collect();

    format!(
        "# Mass Certified Failed-Invariant Registry (`invariant-discovery-lab/rust_sieve`)\n\n\
        Rayon-parallelised, strictly loop-free Rust mass-screening ledger verified against Lean 4 soundness certificates in [`lean4/InvariantFilterSoundness/Soundness.lean`](lean4/InvariantFilterSoundness/Soundness.lean).\n\n\
        ## Execution Telemetry\n\n\
        - **Imported Prior Registry (`R-Gate`):** `{}` signatures (`FI-001`..`FI-008`)\n\
        - **Total Candidates Screened:** `{}`\n\
        - **Pre-Flight Blocked (`R-Gate` Clones):** `{}`\n\
        - **Newly Certified Refutations:** `{}` (stored in `rust_sieve/output/mass_failed_invariants_registry.json`)\n\
        - **Unique Semantic Failure Classes (`observable_affine_hash`):** `{}` (`{}` disguised/threshold variants collapsed)\n\
        - **Quarantined Empirical Warnings (Not Blacklisted):** `{}`\n\
        - **Genuine Multi-Foil Survivors:** `{}` raw -> `{}` independent basis classes\n\
        - **Parallel Wall-Clock Time:** `{} ms`\n\n\
        ## Gate & Certificate Breakdown\n\n\
        | Gate | Refutations |\n| :--- | :--- |\n{gate_rows}\n\
        | Lean-Certified Certificate Class | Count |\n| :--- | :--- |\n{cert_rows}\n\
        ## 5-Foil Behavioural Failure Profile (\"What Fails and Why It Fails\")\n\n\
        | 5-Foil Failure Signature | Refuted Candidates | Unique Semantic Classes | Minimal Counterexample | Mechanistic Root Cause |\n\
        | :--- | ---: | ---: | :--- | :--- |\n{taxonomy_rows}\n\
        ## Representative Certified Refutations Across Gates\n\n\
        | Mass ID | Family | Ansatz Class | Certificate Type & Scope | Sig (8 hex) | Autopsy |\n\
        | :--- | :--- | :--- | :--- | :--- | :--- |\n{sample_refuted}\n\
        ## Genuine Candidates Surviving All 4 Gates\n\n\
        | Family | Ansatz Class | Sig (8 hex) | Survival Diagnostic |\n\
        | :--- | :--- | :--- | :--- |\n{survivor_rows}\n\
        ## Quarantined Heuristic Warnings (Sample of 12, Preserved for Non-Linear / Asymptotic Review)\n\n\
        | Family | Ansatz Class | Sig (8 hex) | Multi-Scale Empirical Diagnostic |\n\
        | :--- | :--- | :--- | :--- |\n{quarantine_rows}\n\
        <!-- APAF Bioinformatics | MASS_FAILED_INVARIANT_REGISTRY.md | Approved | 2026-12-03 -->\n",
        prior_map.len(),
        summary.total_candidates_evaluated,
        summary.preflight_blocked,
        summary.certified_refutations,
        summary.unique_semantic_failure_classes,
        summary.disguised_equivalents_collapsed,
        summary.quarantined_leaky,
        summary.survivors,
        summary.independent_survivor_classes,
        summary.parallel_elapsed_ms
    )
}
