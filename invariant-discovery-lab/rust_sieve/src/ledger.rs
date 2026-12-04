//! Persistent Agent Failed-Invariant Ledger and Fast Profile Query Engine.
//!
//! Provides loop-free, incremental candidate screening (`check_and_record_candidates`) and
//! compact taxonomy inspection (`query_failure_profile`) across all three registry layers:
//! - Read-only seed invariants (`FI-001`..`FI-008` in `failed_invariants_registry.json`)
//! - Mass-sieve compact index (`semantic_failure_index.json`, keyed by `canonical_signature` and `claim_equiv_hash`)
//! - Append-only agent discoveries (`agent_failed_ledger.json` -> `AF-*`, and non-blacklisted `agent_quarantine_ledger.json`).

use crate::SieveError;
use crate::foils::{FiveFoilOracle, build_five_foil_oracle};
use crate::gates::{
    CandidateSpec, GateVerdict, PriorRegistryEntry, RefutationCertificate, canonical_signature,
    evaluate_candidate,
};
use crate::generator::generate_all_candidates;
use crate::profile::{
    FiveFoilProfile, FoilCounterexampleSummary, build_canonical_probe_suite,
    collapse_survivor_corollaries, profile_candidate_with_suite,
};
use crate::registry::{
    CompactFailureIndexEntry, FailureTaxonomyBucket, LeaderboardEntry, MassFailedRecord,
    QuarantinedRecord, SemanticFailureIndex, SieveBenchmarkSummary, SurvivorRecord,
    expand_stored_index_row, load_prior_registry, score_survivor_for_spec,
};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::path::Path;

/// JSON persistence wrapper for `output/agent_failed_ledger.json` (`AF-*`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AgentFailedLedgerFile {
    /// Ledger schema version.
    pub schema_version: String,
    /// Total certified refutations logged by agents.
    pub total_entries: usize,
    /// Chronological list of persistent `AF-*` records.
    pub entries: Vec<MassFailedRecord>,
}

/// JSON persistence wrapper for `output/agent_quarantine_ledger.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AgentQuarantineLedgerFile {
    /// Ledger schema version.
    pub schema_version: String,
    /// Total quarantined warnings (never permanently blacklisted).
    pub total_entries: usize,
    /// Quarantined empirical warning entries.
    pub entries: Vec<QuarantinedRecord>,
}

/// Structured outcome returned for each candidate inspected by `check`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "status")]
pub enum CandidateCheckOutcome {
    /// Blocked immediately via exact syntactic `canonical_signature` match (`R-Gate`).
    SyntacticPreflightBlocked {
        /// Matching identifier (`FI-*`, `MR-*`, or `AF-*`).
        blocked_by_id: String,
        /// Canonical 64-hex SHA-256 signature.
        canonical_signature: String,
        /// Killing foil signature of the prior entry.
        foil_fail_signature: String,
        /// Prior diagnosis explaining why this form fails.
        reason: String,
    },
    /// Blocked pre-flight after semantic `claim_equiv_hash` matched a known refutation.
    SemanticPreflightBlocked {
        /// Matching identifier (`MR-*`, `AF-*`, or earlier batch item).
        blocked_by_id: String,
        /// Representative ansatz class of the matched refutation.
        matched_ansatz_class: String,
        /// Shared `claim_equiv_hash` across exact algebraic transformations.
        claim_equiv_hash: String,
        /// Multi-foil failure signature.
        foil_fail_signature: String,
        /// Minimal counterexample witness if available.
        minimal_witness: Option<String>,
        /// Mechanistic root-cause explanation.
        reason: String,
    },
    /// Newly certified refutation (`E-Gate`, `F-Gate`, or `L-Gate`).
    CertifiedRefuted {
        /// Assigned `AF-xxxx` identifier when `--record` persisted it (or `None` in dry-run).
        recorded_id: Option<String>,
        /// Certifying gate.
        gate: String,
        /// Canonical 64-hex signature.
        canonical_signature: String,
        /// Multi-foil bitvector signature (`F1..F5`).
        foil_fail_signature: String,
        /// Globally smallest counterexample witness.
        minimal_counterexample: Option<FoilCounterexampleSummary>,
        /// Mechanistic root-cause diagnosis.
        diagnostic_root_cause: String,
        /// Positive-scale-invariant claim hash.
        claim_equiv_hash: String,
        /// Affine-invariant observable hash.
        observable_affine_hash: String,
        /// Optional warning if raw observable matches an existing failure (`threshold` shift).
        threshold_tweak_of: Option<String>,
        /// Lean-certified refutation witness.
        certificate: Box<RefutationCertificate>,
    },
    /// Finite-horizon warning logged to quarantine only (`Soundness.finite_horizon_slope_not_sound_barrier`).
    QuarantinedLeaky {
        /// Whether `--record` logged this entry into `agent_quarantine_ledger.json`.
        quarantined: bool,
        /// Canonical 64-hex signature.
        canonical_signature: String,
        /// Multi-foil / quarantine signature.
        foil_fail_signature: String,
        /// Multi-scale or slack diagnostic note.
        empirical_note: String,
        /// Soundness reminder: non-linear or asymptotic rescue remains open.
        non_blacklist_note: String,
    },
    /// Candidate cleared `R-Gate`, `E-Gate`, `F-Gate`, and `L-Gate`.
    Survived {
        /// Basis classification: `"INDEPENDENT_BASIS_CANDIDATE"`, `"SUBSUMED_COROLLARY"`, or `"EXTENDED_F4_EXCLUDED"`.
        disposition: String,
        /// Conical/equivalence/extended-F4 subsumption explanation if not independent.
        subsumed_by: Option<String>,
        /// Canonical 64-hex signature.
        canonical_signature: String,
        /// Positive-scale-invariant claim hash.
        claim_equiv_hash: String,
        /// Affine-invariant observable hash.
        observable_affine_hash: String,
        /// Survival diagnostic summary.
        survival_note: String,
    },
}

/// Consolidated summary emitted by `check_and_record_candidates`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BatchCheckReport {
    /// Total candidate specs submitted in the JSON input.
    pub candidates_submitted: usize,
    /// Whether `--record` persisted new failures/quarantines to disk.
    pub record_mode: bool,
    /// Candidates stopped by syntactic `canonical_signature`.
    pub syntactic_blocked: usize,
    /// Disguised equivalents stopped by `claim_equiv_hash`.
    pub semantic_blocked: usize,
    /// Newly certified refutations in this batch.
    pub newly_refuted: usize,
    /// Assigned `AF-*` identifiers appended in this run.
    pub newly_recorded_af_ids: Vec<String>,
    /// Empirical warnings routed to non-blacklisted quarantine.
    pub quarantined: usize,
    /// Survivors classifying as genuinely independent basis elements.
    pub independent_survivors: usize,
    /// Survivors subsumed as corollaries or falsified on extended `F4` probes.
    pub subsumed_or_excluded_survivors: usize,
    /// Per-candidate outcomes in submission order.
    pub results: Vec<CandidateCheckOutcome>,
}

/// Compact multi-layer failure profile returned by `query_failure_profile`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProfileQuerySummary {
    /// Number of Day-1 seed invariants loaded (`FI-001`..`FI-008`).
    pub prior_seed_count: usize,
    /// Certified refutations indexed in the mass-sieve run (`MR-*`).
    pub mass_refuted_count: usize,
    /// Unique `observable_affine_hash` semantic classes across `MR-*`.
    pub unique_semantic_classes: usize,
    /// Persistent agent-logged refutations (`AF-*`).
    pub agent_logged_failures: usize,
    /// Quarantined empirical warnings (never blacklisted).
    pub agent_quarantined_count: usize,
    /// Count of Wave-2 independent basis survivors.
    pub independent_survivor_basis_count: usize,
    /// Aggregated failure-profile buckets (filtered by `--foil` when provided).
    pub taxonomy_buckets: Vec<FailureTaxonomyBucket>,
    /// Recent agent-logged failures matching filter (up to 25).
    pub recent_agent_failures: Vec<CompactFailureIndexEntry>,
}

/// Parses either a single `CandidateSpec` JSON object or a JSON array `[CandidateSpec, ...]`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::ledger::parse_candidate_specs_json;
///
/// let one = r#"{"family":"MODULUS_CONGRUENCE","ansatz_class":"m5","ansatz_structure":{"m":5},"ansatz_claim":"mod 5","kind":{"ModulusCongruence":{"modulus":5,"multi_prime_crt":false}}}"#;
/// assert_eq!(parse_candidate_specs_json(one)?.len(), 1);
/// let many = format!("[{one}]");
/// assert_eq!(parse_candidate_specs_json(&many)?.len(), 1);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Returns [`SieveError::Json`] or [`SieveError::InvalidParameter`] if the payload is not a valid `CandidateSpec` or array thereof.
pub fn parse_candidate_specs_json(raw_json: &str) -> Result<Vec<CandidateSpec>, SieveError> {
    let val: serde_json::Value = serde_json::from_str(raw_json)?;
    match val {
        serde_json::Value::Array(items) => items
            .into_iter()
            .map(serde_json::from_value::<CandidateSpec>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(SieveError::from),
        serde_json::Value::Object(_) => Ok(vec![serde_json::from_value::<CandidateSpec>(val)?]),
        _ => Err(SieveError::InvalidParameter(
            "expected a CandidateSpec JSON object or array of objects".to_string(),
        )),
    }
}

pub(crate) fn load_agent_failed_ledger(path: &Path) -> Result<Vec<MassFailedRecord>, SieveError> {
    if !path.exists() {
        return Ok(Vec::new());
    }
    let raw = fs::read_to_string(path)?;
    let parsed: AgentFailedLedgerFile = serde_json::from_str(&raw)?;
    Ok(parsed.entries)
}

pub(crate) fn load_agent_quarantine_ledger(path: &Path) -> Result<Vec<QuarantinedRecord>, SieveError> {
    if !path.exists() {
        return Ok(Vec::new());
    }
    let raw = fs::read_to_string(path)?;
    let parsed: AgentQuarantineLedgerFile = serde_json::from_str(&raw)?;
    Ok(parsed.entries)
}

type SemanticIndexLookupMaps = (
    HashMap<String, CompactFailureIndexEntry>,
    HashMap<String, CompactFailureIndexEntry>,
    HashMap<String, CompactFailureIndexEntry>,
);

fn load_semantic_index_entries(
    output_dir: &Path,
) -> Result<SemanticIndexLookupMaps, SieveError> {
    let idx_path = output_dir.join("semantic_failure_index.json");
    if !idx_path.exists() {
        return Ok((HashMap::new(), HashMap::new(), HashMap::new()));
    }
    let raw = fs::read_to_string(&idx_path)?;
    let parsed: SemanticFailureIndex = serde_json::from_str(&raw)?;
    let expanded: Vec<CompactFailureIndexEntry> = parsed
        .entries
        .iter()
        .map(|row| expand_stored_index_row(row, &parsed))
        .collect();

    let mut syntactic_sig16: HashMap<String, CompactFailureIndexEntry> = expanded
        .iter()
        .map(|e| (e.canonical_signature.clone(), e.clone()))
        .collect();
    parsed.sig16_to_entry.iter().for_each(|(sig16, &idx)| {
        if let Some(e) = expanded.get(idx) {
            syntactic_sig16
                .entry(sig16.clone())
                .or_insert_with(|| e.clone());
        }
    });
    let by_claim: HashMap<String, CompactFailureIndexEntry> = expanded
        .iter()
        .map(|e| (e.claim_equiv_hash.clone(), e.clone()))
        .collect();
    let by_obs: HashMap<String, CompactFailureIndexEntry> = expanded
        .iter()
        .map(|e| (e.observable_affine_hash.clone(), e.clone()))
        .collect();
    Ok((syntactic_sig16, by_claim, by_obs))
}

fn classify_survived_disposition(
    spec: &CandidateSpec,
    rec: &SurvivorRecord,
    prof: &FiveFoilProfile,
    output_dir: &Path,
    oracle: &FiveFoilOracle,
    suite: &crate::profile::CanonicalProbeSuite,
) -> Result<(String, Option<String>), SieveError> {
    let lb_path = output_dir.join("wave2_survivor_leaderboard.json");
    let target_basis_sigs: Vec<String> = if lb_path.exists() {
        let raw = fs::read_to_string(&lb_path)?;
        let entries: Vec<LeaderboardEntry> = serde_json::from_str(&raw)?;
        entries
            .into_iter()
            .filter(|e| e.is_independent_basis)
            .map(|e| e.canonical_signature)
            .collect()
    } else {
        Vec::new()
    };

    let all_gen = generate_all_candidates();
    let base_specs: Vec<CandidateSpec> = if target_basis_sigs.is_empty() {
        // Fallback when running on an isolated dir without prebuilt Wave-2 outputs:
        // seed the canonical independent Wave-2 basis candidates directly.
        all_gen
            .into_iter()
            .filter(|c| {
                matches!(
                    c.ansatz_class.as_str(),
                    "w2_boundary_floor_V_to_U_1_0_ge_224"
                        | "w2_boundary_floor_U_to_V_0_1_ge_160"
                        | "w2_coprime_pigeonhole_mult_1_1"
                        | "w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_eq_-1"
                        | "w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1"
                        | "carry_exact_plus1_carry_deficit"
                        | "w2_dynamic_divisor_crt_P_dvd_D"
                        | "vocab_phi_plus1_carry_sign__multi_prime_crt"
                        | "w2_carry_wn1_wc0_vnp-1_v3n0_cr0_ge_0"
                        | "w2_carry_wn0_wc1_vnp-1_v3n-1_cr1_ge_0"
                )
            })
            .collect()
    } else {
        let sig_set: std::collections::HashSet<String> = target_basis_sigs.into_iter().collect();
        all_gen
            .into_iter()
            .filter(|c| {
                canonical_signature(&c.family, &c.ansatz_structure)
                    .map(|s| sig_set.contains(&s))
                    .unwrap_or(false)
            })
            .collect()
    };

    let mut specs_map: HashMap<String, CandidateSpec> = HashMap::new();
    let mut profiles_map: HashMap<String, FiveFoilProfile> = HashMap::new();
    let mut combined: Vec<LeaderboardEntry> = Vec::new();
    let empty_prior = HashMap::new();

    base_specs
        .into_iter()
        .try_for_each(|b_spec| -> Result<(), SieveError> {
            let sig = canonical_signature(&b_spec.family, &b_spec.ansatz_structure)?;
            let b_verdict = evaluate_candidate(&b_spec, oracle, &empty_prior)?;
            if let GateVerdict::Survived { survival_note, .. } = &b_verdict {
                let b_prof = profile_candidate_with_suite(&b_spec, &b_verdict, oracle, suite)?;
                let b_rec = SurvivorRecord {
                    family: b_spec.family.clone(),
                    ansatz_class: b_spec.ansatz_class.clone(),
                    canonical_signature: sig.clone(),
                    ansatz_claim: b_spec.ansatz_claim.clone(),
                    survival_note: survival_note.clone(),
                    claim_equiv_hash: b_prof.claim_equiv_hash.clone(),
                    observable_affine_hash: b_prof.observable_affine_hash.clone(),
                    ordinal_rank_hash: b_prof.ordinal_rank_hash.clone(),
                };
                let mut lb_entry = score_survivor_for_spec(&b_spec, &b_rec, oracle);
                // Ensure existing basis entries precede submitted candidate on tie so new corollaries fold onto basis.
                lb_entry.composite_score += 10.0;
                specs_map.insert(sig.clone(), b_spec);
                profiles_map.insert(sig, b_prof);
                combined.push(lb_entry);
            }
            Ok(())
        })?;

    let mut cand_entry = score_survivor_for_spec(spec, rec, oracle);
    cand_entry.composite_score -= 10.0;
    let cand_sig = rec.canonical_signature.clone();
    specs_map.insert(cand_sig.clone(), spec.clone());
    profiles_map.insert(cand_sig.clone(), prof.clone());
    let cand_pos = combined.len();
    combined.push(cand_entry);

    let _cnt = collapse_survivor_corollaries(&mut combined, &specs_map, &profiles_map, oracle);
    let evaluated = &combined[cand_pos];
    if evaluated.is_independent_basis {
        Ok(("INDEPENDENT_BASIS_CANDIDATE".to_string(), None))
    } else if evaluated
        .subsumed_by
        .as_deref()
        .unwrap_or("")
        .contains("extended F4")
    {
        Ok((
            "EXTENDED_F4_EXCLUDED".to_string(),
            evaluated.subsumed_by.clone(),
        ))
    } else {
        Ok(("SUBSUMED_COROLLARY".to_string(), evaluated.subsumed_by.clone()))
    }
}

/// Screens candidate invariant specs pre-flight and across all 5 Foils, optionally recording
/// new certified failures to `output/agent_failed_ledger.json` and `AGENT_FAILED_INVARIANT_LEDGER.md`.
///
/// Quarantined empirical warnings (`QuarantinedLeaky`) are stored strictly in
/// `output/agent_quarantine_ledger.json` and never permanently blacklisted.
///
/// # Errors
///
/// Returns [`SieveError`] on invalid JSON, filesystem I/O failures, or exact rational domain errors.
pub fn check_and_record_candidates(
    specs: &[CandidateSpec],
    record_failures: bool,
    prior_seed_path: &Path,
    output_dir: &Path,
    agent_md_path: &Path,
) -> Result<BatchCheckReport, SieveError> {
    let prior_seed_map: HashMap<String, PriorRegistryEntry> = if prior_seed_path.exists() {
        load_prior_registry(prior_seed_path)?
    } else {
        HashMap::new()
    };

    let (mut mass_sig16_map, mut claim_hash_map, mut obs_hash_map) =
        load_semantic_index_entries(output_dir)?;

    let agent_failed_path = output_dir.join("agent_failed_ledger.json");
    let mut agent_failed_records = load_agent_failed_ledger(&agent_failed_path)?;

    let agent_quarantine_path = output_dir.join("agent_quarantine_ledger.json");
    let mut agent_quarantine_records = load_agent_quarantine_ledger(&agent_quarantine_path)?;

    let mut exact_sig_map: HashMap<String, CompactFailureIndexEntry> = prior_seed_map
        .values()
        .map(|e| {
            (
                e.canonical_signature.clone(),
                CompactFailureIndexEntry {
                    id: e.id.clone(),
                    family: e.family.clone(),
                    ansatz_class: e.ansatz_class.clone(),
                    canonical_signature: e.canonical_signature.clone(),
                    claim_equiv_hash: String::new(),
                    observable_affine_hash: String::new(),
                    gate: "R-Gate".to_string(),
                    foil_fail_signature: e.killing_foil.clone(),
                    minimal_witness: None,
                    diagnostic_root_cause: e.class_autopsy.clone(),
                },
            )
        })
        .collect();

    agent_failed_records.iter().for_each(|rec| {
        let compact = CompactFailureIndexEntry {
            id: rec.id.clone(),
            family: rec.family.clone(),
            ansatz_class: rec.ansatz_class.clone(),
            canonical_signature: rec.canonical_signature.clone(),
            claim_equiv_hash: rec.claim_equiv_hash.clone(),
            observable_affine_hash: rec.observable_affine_hash.clone(),
            gate: rec.gate.clone(),
            foil_fail_signature: rec.foil_fail_signature.clone(),
            minimal_witness: rec
                .minimal_counterexample
                .as_ref()
                .map(|c| c.witness.clone()),
            diagnostic_root_cause: rec.diagnostic_root_cause.clone(),
        };
        exact_sig_map.insert(rec.canonical_signature.clone(), compact.clone());
        claim_hash_map
            .entry(rec.claim_equiv_hash.clone())
            .or_insert_with(|| compact.clone());
        obs_hash_map
            .entry(rec.observable_affine_hash.clone())
            .or_insert(compact);
    });

    let oracle = build_five_foil_oracle()?;
    let suite = build_canonical_probe_suite(&oracle);
    let empty_prior = HashMap::new();

    let mut syntactic_blocked = 0usize;
    let mut semantic_blocked = 0usize;
    let mut newly_refuted = 0usize;
    let mut newly_recorded_af_ids = Vec::<String>::new();
    let mut quarantined = 0usize;
    let mut independent_survivors = 0usize;
    let mut subsumed_or_excluded_survivors = 0usize;
    let mut results = Vec::with_capacity(specs.len());
    let mut failed_modified = false;
    let mut quarantine_modified = false;

    specs
        .iter()
        .try_for_each(|spec| -> Result<(), SieveError> {
            let sig = canonical_signature(&spec.family, &spec.ansatz_structure)?;
            let sig16 = &sig[..16.min(sig.len())];

            if let Some(hit) = exact_sig_map.get(&sig).or_else(|| mass_sig16_map.get(sig16)) {
                syntactic_blocked += 1;
                results.push(CandidateCheckOutcome::SyntacticPreflightBlocked {
                    blocked_by_id: hit.id.clone(),
                    canonical_signature: sig,
                    foil_fail_signature: hit.foil_fail_signature.clone(),
                    reason: format!("[{}] {}", hit.ansatz_class, hit.diagnostic_root_cause),
                });
                return Ok(());
            }

            let verdict = evaluate_candidate(spec, &oracle, &empty_prior)?;
            let profile = profile_candidate_with_suite(spec, &verdict, &oracle, &suite)?;

            match verdict {
                GateVerdict::PreflightBlocked {
                    blocked_by_id,
                    reason,
                    ..
                } => {
                    syntactic_blocked += 1;
                    results.push(CandidateCheckOutcome::SyntacticPreflightBlocked {
                        blocked_by_id,
                        canonical_signature: sig,
                        foil_fail_signature: profile.foil_fail_signature,
                        reason,
                    });
                }
                GateVerdict::CertifiedRefuted {
                    gate,
                    certificate,
                    autopsy,
                    ..
                } => {
                    if let Some(sem_hit) = claim_hash_map.get(&profile.claim_equiv_hash) {
                        semantic_blocked += 1;
                        results.push(CandidateCheckOutcome::SemanticPreflightBlocked {
                            blocked_by_id: sem_hit.id.clone(),
                            matched_ansatz_class: sem_hit.ansatz_class.clone(),
                            claim_equiv_hash: profile.claim_equiv_hash,
                            foil_fail_signature: sem_hit.foil_fail_signature.clone(),
                            minimal_witness: sem_hit.minimal_witness.clone(),
                            reason: sem_hit.diagnostic_root_cause.clone(),
                        });
                        return Ok(());
                    }

                    let threshold_tweak_of = obs_hash_map
                        .get(&profile.observable_affine_hash)
                        .map(|obs_hit| format!("{} ({})", obs_hit.id, obs_hit.ansatz_class));

                    newly_refuted += 1;
                    let recorded_id = if record_failures {
                        let next_id = format!("AF-{:04}", agent_failed_records.len() + 1);
                        let record = MassFailedRecord {
                            id: next_id.clone(),
                            family: spec.family.clone(),
                            ansatz_class: spec.ansatz_class.clone(),
                            canonical_signature: sig.clone(),
                            gate: gate.clone(),
                            refutation_certificate: certificate.clone(),
                            autopsy,
                            ansatz_claim: spec.ansatz_claim.clone(),
                            foil_fail_mask: profile.foil_fail_mask,
                            foil_fail_signature: profile.foil_fail_signature.clone(),
                            minimal_counterexample: profile.global_minimal_counterexample.clone(),
                            diagnostic_root_cause: profile.diagnostic_root_cause.clone(),
                            claim_equiv_hash: profile.claim_equiv_hash.clone(),
                            observable_affine_hash: profile.observable_affine_hash.clone(),
                            ordinal_rank_hash: profile.ordinal_rank_hash.clone(),
                        };
                        agent_failed_records.push(record);
                        newly_recorded_af_ids.push(next_id.clone());
                        failed_modified = true;
                        Some(next_id)
                    } else {
                        None
                    };

                    let batch_id = recorded_id
                        .clone()
                        .unwrap_or_else(|| format!("BATCH-{}", spec.ansatz_class));
                    let compact_entry = CompactFailureIndexEntry {
                        id: batch_id,
                        family: spec.family.clone(),
                        ansatz_class: spec.ansatz_class.clone(),
                        canonical_signature: sig.clone(),
                        claim_equiv_hash: profile.claim_equiv_hash.clone(),
                        observable_affine_hash: profile.observable_affine_hash.clone(),
                        gate: gate.clone(),
                        foil_fail_signature: profile.foil_fail_signature.clone(),
                        minimal_witness: profile
                            .global_minimal_counterexample
                            .as_ref()
                            .map(|c| c.witness.clone()),
                        diagnostic_root_cause: profile.diagnostic_root_cause.clone(),
                    };
                    exact_sig_map.insert(sig.clone(), compact_entry.clone());
                    mass_sig16_map.insert(sig16.to_string(), compact_entry.clone());
                    claim_hash_map.insert(profile.claim_equiv_hash.clone(), compact_entry.clone());
                    obs_hash_map
                        .entry(profile.observable_affine_hash.clone())
                        .or_insert(compact_entry);

                    results.push(CandidateCheckOutcome::CertifiedRefuted {
                        recorded_id,
                        gate,
                        canonical_signature: sig,
                        foil_fail_signature: profile.foil_fail_signature,
                        minimal_counterexample: profile.global_minimal_counterexample,
                        diagnostic_root_cause: profile.diagnostic_root_cause,
                        claim_equiv_hash: profile.claim_equiv_hash,
                        observable_affine_hash: profile.observable_affine_hash,
                        threshold_tweak_of,
                        certificate: Box::new(certificate),
                    });
                }
                GateVerdict::QuarantinedLeaky { empirical_note, .. } => {
                    quarantined += 1;
                    let logged = if record_failures
                        && !agent_quarantine_records
                            .iter()
                            .any(|q| q.canonical_signature == sig)
                    {
                        agent_quarantine_records.push(QuarantinedRecord {
                            family: spec.family.clone(),
                            ansatz_class: spec.ansatz_class.clone(),
                            canonical_signature: sig.clone(),
                            empirical_note: empirical_note.clone(),
                        });
                        quarantine_modified = true;
                        true
                    } else {
                        false
                    };
                    results.push(CandidateCheckOutcome::QuarantinedLeaky {
                        quarantined: logged,
                        canonical_signature: sig,
                        foil_fail_signature: profile.foil_fail_signature,
                        empirical_note,
                        non_blacklist_note: "Preserved in empirical quarantine only (NOT permanently blacklisted per Soundness.finite_horizon_slope_not_sound_barrier).".to_string(),
                    });
                }
                GateVerdict::Survived { survival_note, .. } => {
                    let s_rec = SurvivorRecord {
                        family: spec.family.clone(),
                        ansatz_class: spec.ansatz_class.clone(),
                        canonical_signature: sig.clone(),
                        ansatz_claim: spec.ansatz_claim.clone(),
                        survival_note: survival_note.clone(),
                        claim_equiv_hash: profile.claim_equiv_hash.clone(),
                        observable_affine_hash: profile.observable_affine_hash.clone(),
                        ordinal_rank_hash: profile.ordinal_rank_hash.clone(),
                    };
                    let (disposition, subsumed_by) = classify_survived_disposition(
                        spec,
                        &s_rec,
                        &profile,
                        output_dir,
                        &oracle,
                        &suite,
                    )?;
                    if disposition == "INDEPENDENT_BASIS_CANDIDATE" {
                        independent_survivors += 1;
                    } else {
                        subsumed_or_excluded_survivors += 1;
                    }
                    results.push(CandidateCheckOutcome::Survived {
                        disposition,
                        subsumed_by,
                        canonical_signature: sig,
                        claim_equiv_hash: profile.claim_equiv_hash,
                        observable_affine_hash: profile.observable_affine_hash,
                        survival_note,
                    });
                }
            }
            Ok(())
        })?;

    if failed_modified {
        fs::create_dir_all(output_dir)?;
        let ledger_file = AgentFailedLedgerFile {
            schema_version: "1.0.0".to_string(),
            total_entries: agent_failed_records.len(),
            entries: agent_failed_records.clone(),
        };
        fs::write(
            &agent_failed_path,
            serde_json::to_string_pretty(&ledger_file)? + "\n",
        )?;
        fs::write(
            agent_md_path,
            render_agent_ledger_markdown(&agent_failed_records, &agent_quarantine_records),
        )?;
    }

    if quarantine_modified {
        fs::create_dir_all(output_dir)?;
        let q_file = AgentQuarantineLedgerFile {
            schema_version: "1.0.0".to_string(),
            total_entries: agent_quarantine_records.len(),
            entries: agent_quarantine_records.clone(),
        };
        fs::write(
            &agent_quarantine_path,
            serde_json::to_string_pretty(&q_file)? + "\n",
        )?;
        if !failed_modified && agent_md_path.exists() {
            fs::write(
                agent_md_path,
                render_agent_ledger_markdown(&agent_failed_records, &agent_quarantine_records),
            )?;
        }
    }

    Ok(BatchCheckReport {
        candidates_submitted: specs.len(),
        record_mode: record_failures,
        syntactic_blocked,
        semantic_blocked,
        newly_refuted,
        newly_recorded_af_ids,
        quarantined,
        independent_survivors,
        subsumed_or_excluded_survivors,
        results,
    })
}

pub(crate) fn render_agent_ledger_markdown(
    failed: &[MassFailedRecord],
    quarantined: &[QuarantinedRecord],
) -> String {
    let rows: String = failed
        .iter()
        .map(|r| {
            let sig8 = &r.canonical_signature[..8.min(r.canonical_signature.len())];
            let ce = r
                .minimal_counterexample
                .as_ref()
                .map(|c| format!("[{}] {}", c.foil_id, c.witness))
                .unwrap_or_else(|| "De Bruijn / E-Gate obstruction".to_string())
                .replace('|', "/");
            format!(
                "| `{}` | `{}` | `{}` | `{}` | `{}` | `{sig8}` | `{}` | {} | {} |\n",
                r.id,
                r.family,
                r.ansatz_class,
                r.gate,
                r.foil_fail_signature,
                r.claim_equiv_hash,
                ce,
                r.diagnostic_root_cause.replace('|', "/")
            )
        })
        .collect();

    let q_rows: String = quarantined
        .iter()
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
        "# Agent-Logged Failed Invariant Ledger (`invariant-discovery-lab`)\n\n\
        Append-only record of candidate invariants screened and certified refuted by `collatz_invariant_sieve check --record` (`AF-0001` onwards).\n\n\
        ## Certified Agent Refutations (`{}` entries)\n\n\
        | Agent ID | Family | Ansatz Class | Gate | 5-Foil Signature | Sig (8 hex) | Claim Hash | Minimal Counterexample | Root Cause |\n\
        | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |\n{rows}\n\
        ## Non-Blacklisted Empirical Quarantine Warnings (`{}` entries)\n\n\
        | Family | Ansatz Class | Sig (8 hex) | Empirical Diagnostic |\n\
        | :--- | :--- | :--- | :--- |\n{q_rows}\n\
        <!-- APAF Bioinformatics | AGENT_FAILED_INVARIANT_LEDGER.md | Approved | 2026-12-03 -->\n",
        failed.len(),
        quarantined.len()
    )
}

/// Queries the consolidated failure taxonomy across seed (`FI-*`), mass-sieve (`MR-*`),
/// and agent-logged (`AF-*`) ledgers in milliseconds without loading multi-megabyte JSON logs.
///
/// # Errors
///
/// Returns [`SieveError`] if existing JSON metadata files fail to read or deserialise.
pub fn query_failure_profile(
    foil_filter: Option<&str>,
    prior_seed_path: &Path,
    output_dir: &Path,
) -> Result<ProfileQuerySummary, SieveError> {
    let prior_seed_count = if prior_seed_path.exists() {
        load_prior_registry(prior_seed_path)?.len()
    } else {
        0
    };

    let summary_path = output_dir.join("sieve_benchmark_summary.json");
    let (mass_refuted_count, unique_semantic_classes, independent_survivor_basis_count) =
        if summary_path.exists() {
            let s: SieveBenchmarkSummary = serde_json::from_str(&fs::read_to_string(&summary_path)?)?;
            (
                s.certified_refutations,
                s.unique_semantic_failure_classes,
                s.independent_survivor_classes,
            )
        } else {
            (0, 0, 0)
        };

    let taxonomy_path = output_dir.join("failure_profile_taxonomy.json");
    let all_buckets: Vec<FailureTaxonomyBucket> = if taxonomy_path.exists() {
        serde_json::from_str(&fs::read_to_string(&taxonomy_path)?)?
    } else {
        Vec::new()
    };

    let agent_failed = load_agent_failed_ledger(&output_dir.join("agent_failed_ledger.json"))?;
    let agent_quarantined =
        load_agent_quarantine_ledger(&output_dir.join("agent_quarantine_ledger.json"))?;

    let needle = foil_filter.map(str::to_ascii_uppercase);
    let taxonomy_buckets: Vec<FailureTaxonomyBucket> = all_buckets
        .into_iter()
        .filter(|b| match &needle {
            None => true,
            Some(f) => {
                b.foil_fail_signature.to_ascii_uppercase().contains(f)
                    || b.diagnostic_root_cause.to_ascii_uppercase().contains(f)
            }
        })
        .collect();

    let recent_agent_failures: Vec<CompactFailureIndexEntry> = agent_failed
        .iter()
        .rev()
        .filter(|r| match &needle {
            None => true,
            Some(f) => {
                r.foil_fail_signature.to_ascii_uppercase().contains(f)
                    || r.family.to_ascii_uppercase().contains(f)
                    || r.diagnostic_root_cause.to_ascii_uppercase().contains(f)
            }
        })
        .take(25)
        .map(|r| CompactFailureIndexEntry {
            id: r.id.clone(),
            family: r.family.clone(),
            ansatz_class: r.ansatz_class.clone(),
            canonical_signature: r.canonical_signature[..16.min(r.canonical_signature.len())].to_string(),
            claim_equiv_hash: r.claim_equiv_hash.clone(),
            observable_affine_hash: r.observable_affine_hash.clone(),
            gate: r.gate.clone(),
            foil_fail_signature: r.foil_fail_signature.clone(),
            minimal_witness: r
                .minimal_counterexample
                .as_ref()
                .map(|c| c.witness.clone()),
            diagnostic_root_cause: r.diagnostic_root_cause.clone(),
        })
        .collect();

    Ok(ProfileQuerySummary {
        prior_seed_count,
        mass_refuted_count,
        unique_semantic_classes,
        agent_logged_failures: agent_failed.len(),
        agent_quarantined_count: agent_quarantined.len(),
        independent_survivor_basis_count,
        taxonomy_buckets,
        recent_agent_failures,
    })
}
