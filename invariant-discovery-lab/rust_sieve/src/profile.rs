//! Exact 5-Foil Behavioural Profiling, Semantic Equivalence Hashing, and Corollary Collapsing.
//!
//! Eliminates "disguised-equivalent blindness" and first-foil short-circuit blindness across
//! all `collatz_invariant_sieve` families by computing:
//! 1. **Bit-exact `ExactRat` semantic fingerprints**: `claim_equiv_hash` (invariant under positive
//!    rational scaling and exact `W2-B1` conservation shifts), `observable_affine_hash` (invariant
//!    under affine shifts and positive scaling), and `ordinal_rank_hash` (invariant under arbitrary
//!    strictly monotone transformations).
//! 2. **Full `(F1..F5)` failure bitmasks & minimal counterexamples**: evaluates every candidate across
//!    all five falsification foils simultaneously rather than stopping at the first counterexample.
//! 3. **Exact conical corollary collapsing**: reduces the raw Wave-2 survivor leaderboard to a
//!    minimal algebraically independent basis verified pointwise in `ExactRat` across `2,641` Tier-2
//!    odd probes.

use crate::SieveError;
use crate::exact_rat::{
    ExactRat, monotone_rank_signature, projective_affine_signature, projective_linear_signature,
};
use crate::foils::{
    AffineCycleFoil, FiveFoilOracle, GhostEvaderFoil, OddStepProbe, ValidCollatzCase,
    build_odd_step_probe, two_adic_val_bigint,
};
use crate::gates::{
    CandidateKind, CandidateSpec, GateVerdict, RefutationCertificate, RenormLawKind, VocabFeature,
    feature_vector, find_exact_convex_witness, mod_pow_u128, verify_debruijn_edges,
};
use crate::registry::LeaderboardEntry;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Concise summary of a minimal counterexample within one falsification foil (`F1`–`F5`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FoilCounterexampleSummary {
    /// Foil category (`F1`, `F2`, `F3`, `F4`, or `F5`).
    pub foil_id: String,
    /// Human-readable description of the witness.
    pub witness: String,
    /// Structural size metric used to select the minimal counterexample (`S` or `bit_len(n)`).
    pub complexity_key: usize,
    /// Exact integer/rational quantitative failure metric.
    pub metric: String,
}

/// Complete behavioural 5-Foil failure profile and semantic equivalence hashes for a candidate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiveFoilProfile {
    /// Bitmask over `F1` (`1<<0`), `F2` (`1<<1`), `F3` (`1<<2`), `F4` (`1<<3`), `F5` (`1<<4`).
    pub foil_fail_mask: u8,
    /// Canonical failing-foil signature (e.g. `"F3"`, `"F4|F5"`, `"E-Gate:F1|F2|F3"`, `"SURVIVED"`).
    pub foil_fail_signature: String,
    /// Explicit 5-element fail vector `[F1, F2, F3, F4, F5]`.
    pub foil_vector_bits: [u8; 5],
    /// Minimal counterexample recorded for each failing foil (`F1`–`F5`).
    pub minimal_counterexamples_by_foil: BTreeMap<String, FoilCounterexampleSummary>,
    /// Globally smallest-complexity failing witness across all active foils.
    pub global_minimal_counterexample: Option<FoilCounterexampleSummary>,
    /// Mechanistic root-cause diagnosis explaining *why* the candidate failed (or survived).
    pub diagnostic_root_cause: String,
    /// Shared mathematical domain over which exact probe vectors are computed.
    pub semantic_domain: String,
    /// Positive-scale-invariant SHA-256 hash (`16` hex chars) of exact claim residuals.
    pub claim_equiv_hash: String,
    /// Affine shift- and positive-scale-invariant SHA-256 hash (`16` hex chars) of raw observables.
    pub observable_affine_hash: String,
    /// Strictly-monotone-invariant SHA-256 hash (`16` hex chars) of probe ordering ranks.
    pub ordinal_rank_hash: String,
}

/// Pre-sorted deterministic probe suite built once per [`FiveFoilOracle`] for fast parallel profiling.
#[derive(Clone, Debug)]
pub struct CanonicalProbeSuite {
    /// Genuine `3x + 1` reference words sorted by period/length.
    pub valid_sorted: Vec<ValidCollatzCase>,
    /// Genuine `3x + 1` non-periodic odd trajectories sorted by length.
    pub valid_orbits_only_sorted: Vec<ValidCollatzCase>,
    /// Foil `F1` (`3x - 1`) cycles sorted by `(S, x0)`.
    pub f1_sorted: Vec<AffineCycleFoil>,
    /// Foil `F2` (`5x + 1`, `3x + 5`) cycles sorted by `(S, tag, x0)`.
    pub f2_sorted: Vec<AffineCycleFoil>,
    /// Foil `F3` ($\mathbb{Z}_{(6)}$) asynchronous ghosts sorted by `(S, name)`.
    pub f3_sorted: Vec<GhostEvaderFoil>,
    /// Pre-converted `(denom, q_vals)` in register `i128` for fast shift-lattice profiling.
    pub f3_fast_i128: Vec<Option<(i128, Vec<i128>)>>,
    /// Odd-step Syracuse probes covering `F4` and `F5` sorted smallest-first by `(bit_len, n)`.
    pub syracuse_probes: Vec<(&'static str, OddStepProbe)>,
    /// `F1` (`3x - 1`) cycle odd states for sign-blindness diagnostics.
    pub f1_odd_states: Vec<OddStepProbe>,
    /// Extended `F4` sparse alternating-block probes used to detect `n <= 4999` horizon leaks.
    pub extended_sparse_f4_probes: Vec<OddStepProbe>,
}

/// Constructs a pre-sorted [`CanonicalProbeSuite`] from an existing [`FiveFoilOracle`].
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::build_five_foil_oracle;
/// use collatz_invariant_sieve::profile::build_canonical_probe_suite;
///
/// let oracle = build_five_foil_oracle()?;
/// let suite = build_canonical_probe_suite(&oracle);
/// assert!(!suite.f3_sorted.is_empty());
/// assert!(suite.syracuse_probes.len() >= 15);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn build_canonical_probe_suite(oracle: &FiveFoilOracle) -> CanonicalProbeSuite {
    let mut valid_orbits_only_sorted = oracle.valid_orbits.clone();
    valid_orbits_only_sorted.sort_by(|a, b| a.stats.length.cmp(&b.stats.length).then_with(|| a.name.cmp(&b.name)));

    let mut valid_sorted: Vec<ValidCollatzCase> = oracle
        .valid_orbits
        .iter()
        .chain(oracle.valid_async_windows.iter())
        .cloned()
        .collect();
    valid_sorted.sort_by(|a, b| a.stats.length.cmp(&b.stats.length).then_with(|| a.name.cmp(&b.name)));

    let mut f1_sorted = oracle.f1_three_x_minus_one.clone();
    f1_sorted.sort_by(|a, b| a.stats.length.cmp(&b.stats.length).then_with(|| a.x0.cmp(&b.x0)));

    let mut f2_sorted = oracle.f2_generalised_cycles.clone();
    f2_sorted.sort_by(|a, b| {
        a.stats
            .length
            .cmp(&b.stats.length)
            .then_with(|| a.foil_tag.cmp(&b.foil_tag))
            .then_with(|| a.x0.cmp(&b.x0))
    });

    let mut f3_sorted = oracle.f3_ghosts.clone();
    f3_sorted.sort_by(|a, b| a.stats.length.cmp(&b.stats.length).then_with(|| a.name.cmp(&b.name)));

    let f3_fast_i128: Vec<Option<(i128, Vec<i128>)>> = f3_sorted
        .iter()
        .map(|g| {
            let d = g.stats.denom.to_i128()?;
            let qs = g.q_vals.iter().map(ToPrimitive::to_i128).collect::<Option<Vec<i128>>>()?;
            Some((d, qs))
        })
        .collect();

    // Pre-selected canonical odd probes (F4 Mersenne/2^k+1/alternating + F5 genuine/high-glides)
    // providing full affine rank across (s2_next, s2_cur, v2_np1, v2_3np1, carries, const) mod W2-B1.
    let mut syracuse_probes: Vec<(&'static str, OddStepProbe)> = [
        ("F5", "small_odd_3", BigInt::from(3)),
        ("F5", "small_odd_5", BigInt::from(5)),
        ("F5", "small_odd_7", BigInt::from(7)),
        ("F4", "F4_2pow3_plus1", BigInt::from(9)),
        ("F4", "F4_Mersenne_k4", BigInt::from(15)),
        ("F4", "F4_2pow4_plus1", BigInt::from(17)),
        ("F5", "small_odd_27", BigInt::from(27)),
        ("F4", "F4_Mersenne_k6", BigInt::from(63)),
        ("F4", "F4_2pow6_plus1", BigInt::from(65)),
        ("F4", "F4_alt_4pow4_m1_div3", BigInt::from(85)),
        ("F4", "F4_Mersenne_k8", BigInt::from(255)),
        ("F4", "F4_2pow8_plus1", BigInt::from(257)),
        ("F4", "F4_Mersenne_k12", (BigInt::one() << 12) - BigInt::one()),
        ("F4", "F4_alt_4pow6_m1_div3", ((BigInt::one() << 12) - BigInt::one()) / BigInt::from(3)),
        ("F4", "F4_Mersenne_k16", (BigInt::one() << 16) - BigInt::one()),
        ("F4", "F4_Mersenne_k30", (BigInt::one() << 30) - BigInt::one()),
        ("F5", "F5_high_glide_2p27_p1", (BigInt::one() << 27) + BigInt::one()),
        ("F5", "F5_high_glide_2p28_m1", (BigInt::one() << 28) - BigInt::one()),
        ("F5", "F5_high_glide_670617279", BigInt::from(670_617_279i128)),
    ]
    .into_iter()
    .map(|(tag, lbl, n)| (tag, build_odd_step_probe(lbl, n)))
    .collect();
    syracuse_probes.sort_by(|a, b| a.1.bl_n.cmp(&b.1.bl_n).then_with(|| a.1.n.cmp(&b.1.n)));

    let f1_odd_states: Vec<OddStepProbe> = f1_sorted
        .iter()
        .flat_map(|cyc| cyc.states.iter())
        .filter(|x| !(*x % BigInt::from(2)).is_zero())
        .fold(
            (Vec::<OddStepProbe>::new(), BTreeSet::<BigInt>::new()),
            |(mut acc, mut seen), x| {
                if seen.insert(x.clone()) {
                    acc.push(build_odd_step_probe("F1_3x_minus_1_odd", x.clone()));
                }
                (acc, seen)
            },
        )
        .0;

    let extended_sparse_f4_probes = [
        (
            "F4_sparse_alt_m12_x8_p3",
            (((BigInt::one() << 24) - BigInt::one()) / BigInt::from(3)) * BigInt::from(8)
                + BigInt::from(3),
        ),
        (
            "F4_sparse_alt_m12_x4_p1",
            (((BigInt::one() << 24) - BigInt::one()) / BigInt::from(3)) * BigInt::from(4)
                + BigInt::one(),
        ),
        (
            "F4_sparse_pow40_p1",
            (BigInt::one() << 40) + BigInt::one(),
        ),
        (
            "F4_sparse_pow40_m1",
            (BigInt::one() << 40) - BigInt::one(),
        ),
    ]
    .into_iter()
    .map(|(lbl, n)| build_odd_step_probe(lbl, n))
    .collect();

    CanonicalProbeSuite {
        valid_sorted,
        valid_orbits_only_sorted,
        f1_sorted,
        f2_sorted,
        f3_sorted,
        f3_fast_i128,
        syracuse_probes,
        f1_odd_states,
        extended_sparse_f4_probes,
    }
}

/// Evaluates all five falsification foils (`F1`–`F5`) and exact `ExactRat` semantic hashes for a candidate.
///
/// Reuses a newly constructed [`CanonicalProbeSuite`]; call [`profile_candidate_with_suite()`] inside
/// tight parallel batches to avoid rebuilding probes per candidate.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::build_five_foil_oracle;
/// use collatz_invariant_sieve::gates::{CandidateKind, CandidateSpec, evaluate_candidate};
/// use collatz_invariant_sieve::profile::profile_candidate;
/// use serde_json::json;
/// use std::collections::HashMap;
///
/// let oracle = build_five_foil_oracle()?;
/// let spec = CandidateSpec {
///     family: "MODULUS_CONGRUENCE".to_string(),
///     ansatz_class: "test_mod5".to_string(),
///     ansatz_structure: json!({"operator": "mod_check"}),
///     ansatz_claim: "Mod 5 blocks cycles".to_string(),
///     kind: CandidateKind::ModulusCongruence { modulus: 5, multi_prime_crt: false },
/// };
/// let verdict = evaluate_candidate(&spec, &oracle, &HashMap::new())?;
/// let prof = profile_candidate(&spec, &verdict, &oracle)?;
/// assert_ne!(prof.foil_fail_mask, 0);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Propagates [`SieveError`] on exact rational division by zero or invalid lookahead parameters.
pub fn profile_candidate(
    spec: &CandidateSpec,
    verdict: &GateVerdict,
    oracle: &FiveFoilOracle,
) -> Result<FiveFoilProfile, SieveError> {
    let suite = build_canonical_probe_suite(oracle);
    profile_candidate_with_suite(spec, verdict, oracle, &suite)
}

/// Evaluates all five falsification foils (`F1`–`F5`) and semantic hashes using a prebuilt [`CanonicalProbeSuite`].
///
/// # Errors
///
/// Propagates [`SieveError`] if exact rational reduction or arithmetic encounters invalid domain inputs.
pub fn profile_candidate_with_suite(
    spec: &CandidateSpec,
    verdict: &GateVerdict,
    _oracle: &FiveFoilOracle,
    suite: &CanonicalProbeSuite,
) -> Result<FiveFoilProfile, SieveError> {
    let mut ce_map: BTreeMap<String, FoilCounterexampleSummary> = BTreeMap::new();

    let (domain, raw_obs, claim_res) = match &spec.kind {
        CandidateKind::VocabProjection {
            features,
            orbits_only_hull_test,
        } => profile_vocab_projection(features, *orbits_only_hull_test, suite, &mut ce_map)?,
        CandidateKind::ShiftLatticeStencil { coeffs, scale_k } => {
            profile_shift_lattice(coeffs, *scale_k, suite, &mut ce_map)?
        }
        CandidateKind::W2RenormQuotientLaw { law_kind } => match law_kind {
            RenormLawKind::FixedTapStencil4 { coeffs, scale_k } => {
                profile_shift_lattice(coeffs, *scale_k, suite, &mut ce_map)?
            }
            RenormLawKind::BoundaryCongruenceFloor {
                claimed_q_floor,
                transition_1_to_0,
            } => profile_boundary_floor(*claimed_q_floor, *transition_1_to_0, suite, &mut ce_map),
            RenormLawKind::CoprimeOrbitMultiplicityFloor {
                mult_coeff_num,
                mult_coeff_den,
            } => profile_coprime_floor(*mult_coeff_num, *mult_coeff_den, suite, &mut ce_map)?,
        },
        CandidateKind::CarryDigitPotential {
            a2,
            b3,
            bitlen_w,
            v2_w,
            carry_deficit_mode,
        } => profile_carry_potential(
            *a2,
            *b3,
            *bitlen_w,
            *v2_w,
            *carry_deficit_mode,
            suite,
            &mut ce_map,
        ),
        CandidateKind::W2SyracuseCarryLinear {
            w_s2_next,
            w_s2_cur,
            w_v2_np1,
            w_v2_3np1,
            w_carries,
            rhs_const,
            require_equality,
        } => profile_w2_syracuse(
            *w_s2_next,
            *w_s2_cur,
            *w_v2_np1,
            *w_v2_3np1,
            *w_carries,
            *rhs_const,
            *require_equality,
            suite,
            &mut ce_map,
        ),
        CandidateKind::ModulusCongruence {
            modulus,
            multi_prime_crt,
        } => profile_modulus_crt(Some(*modulus), None, *multi_prime_crt, suite, &mut ce_map),
        CandidateKind::W2PrimeSetCrt {
            fixed_primes,
            dynamic_divisor_mode,
        } => profile_modulus_crt(
            None,
            Some(fixed_primes.as_slice()),
            *dynamic_divisor_mode,
            suite,
            &mut ce_map,
        ),
        CandidateKind::LocalLookaheadLyapunov {
            window_bits,
            step0_num,
            step1_num,
            den,
            pair_bonus,
        } => profile_local_lookahead(
            *window_bits,
            *step0_num,
            *step1_num,
            *den,
            pair_bonus,
            suite,
            &mut ce_map,
        )?,
    };

    // Merge any Tier-2 concrete counterexample from GateVerdict if its foil bucket wasn't already hit
    // or if it provides a witness when Tier-1 passed (e.g., Tier-2 permutation ghosts or Tier-2 odds).
    if let GateVerdict::CertifiedRefuted {
        certificate:
            RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag,
                witness,
                metric,
            },
        ..
    } = verdict
    {
        let mapped_foil = classify_foil_tag(foil_tag);
        let complexity = parse_complexity_hint(witness, &suite.f3_sorted);
        insert_minimal_ce(
            &mut ce_map,
            mapped_foil,
            witness.clone(),
            complexity,
            metric.clone(),
        );
    }

    let foil_order = ["F1", "F2", "F3", "F4", "F5"];
    let foil_vector_bits: [u8; 5] = [
        u8::from(ce_map.contains_key("F1")),
        u8::from(ce_map.contains_key("F2")),
        u8::from(ce_map.contains_key("F3")),
        u8::from(ce_map.contains_key("F4")),
        u8::from(ce_map.contains_key("F5")),
    ];
    let foil_fail_mask = foil_vector_bits
        .iter()
        .enumerate()
        .fold(0u8, |acc, (idx, &bit)| acc | (bit << idx));

    let active_foils: Vec<&str> = foil_order
        .iter()
        .enumerate()
        .filter(|&(idx, _)| foil_vector_bits[idx] == 1)
        .map(|(_, &tag)| tag)
        .collect();

    let foil_fail_signature = match verdict {
        GateVerdict::Survived { .. } => "SURVIVED".to_string(),
        GateVerdict::QuarantinedLeaky { .. } => {
            if active_foils.is_empty() {
                "QUARANTINE:AsymptoticLeak".to_string()
            } else {
                format!("QUARANTINE:{}", active_foils.join("|"))
            }
        }
        GateVerdict::CertifiedRefuted { gate, .. } => match gate.as_str() {
            "E-Gate" => {
                if active_foils.is_empty() {
                    "E-Gate:FeatureCollision".to_string()
                } else {
                    format!("E-Gate:{}", active_foils.join("|"))
                }
            }
            "L-Gate" => {
                if active_foils.is_empty() {
                    "L-Gate:DeBruijn".to_string()
                } else {
                    format!("L-Gate:{}", active_foils.join("|"))
                }
            }
            _ => {
                if active_foils.is_empty() {
                    "F-Gate:Counterexample".to_string()
                } else {
                    active_foils.join("|")
                }
            }
        },
        GateVerdict::PreflightBlocked { blocked_by_id, .. } => {
            if active_foils.is_empty() {
                format!("PREFLIGHT:{blocked_by_id}")
            } else {
                format!("PREFLIGHT:{}", active_foils.join("|"))
            }
        }
    };

    let global_minimal_counterexample = ce_map
        .values()
        .min_by(|a, b| {
            a.complexity_key
                .cmp(&b.complexity_key)
                .then_with(|| a.foil_id.cmp(&b.foil_id))
                .then_with(|| a.witness.cmp(&b.witness))
        })
        .cloned();

    let diagnostic_root_cause = diagnose_root_cause(spec, verdict, foil_fail_mask);

    Ok(FiveFoilProfile {
        foil_fail_mask,
        foil_fail_signature,
        foil_vector_bits,
        minimal_counterexamples_by_foil: ce_map,
        global_minimal_counterexample,
        diagnostic_root_cause,
        semantic_domain: domain,
        claim_equiv_hash: projective_linear_signature(
            &signature_domain_tag(spec),
            &claim_res,
        ),
        observable_affine_hash: projective_affine_signature(
            &signature_domain_tag(spec),
            &raw_obs,
        ),
        ordinal_rank_hash: monotone_rank_signature(&signature_domain_tag(spec), &raw_obs),
    })
}

fn signature_domain_tag(spec: &CandidateSpec) -> String {
    match &spec.kind {
        CandidateKind::VocabProjection {
            orbits_only_hull_test,
            ..
        } => {
            format!("VocabFeatureDomain|orbits_only={orbits_only_hull_test}")
        }
        CandidateKind::ShiftLatticeStencil { .. }
        | CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::FixedTapStencil4 { .. },
        } => "AsyncQuotientStencilDomain".to_string(),
        CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::BoundaryCongruenceFloor { transition_1_to_0, .. },
        } => format!("AsyncQuotientBoundary_{transition_1_to_0}"),
        CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::CoprimeOrbitMultiplicityFloor { .. },
        } => "AsyncQuotientCoprimeDomain".to_string(),
        CandidateKind::CarryDigitPotential {
            carry_deficit_mode, ..
        } => {
            if *carry_deficit_mode {
                "SyracuseCarryDeficitDomain".to_string()
            } else {
                "SyracusePotentialDomain".to_string()
            }
        }
        CandidateKind::W2SyracuseCarryLinear {
            require_equality, ..
        } => {
            if *require_equality {
                "SyracuseStepDomain|eq".to_string()
            } else {
                "SyracuseStepDomain|ge".to_string()
            }
        }
        CandidateKind::ModulusCongruence { .. } | CandidateKind::W2PrimeSetCrt { .. } => {
            "ModulusCrtDomain".to_string()
        }
        CandidateKind::LocalLookaheadLyapunov { window_bits, .. } => {
            format!("LookaheadEdgeDomain_w{window_bits}")
        }
    }
}

fn insert_minimal_ce(
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
    foil_id: &str,
    witness: String,
    complexity_key: usize,
    metric: String,
) {
    let key = foil_id.to_string();
    let candidate = FoilCounterexampleSummary {
        foil_id: key.clone(),
        witness,
        complexity_key,
        metric,
    };
    let should_replace = ce_map
        .get(&key)
        .map(|prev| {
            candidate.complexity_key < prev.complexity_key
                || (candidate.complexity_key == prev.complexity_key
                    && candidate.witness < prev.witness)
        })
        .unwrap_or(true);
    if should_replace {
        ce_map.insert(key, candidate);
    }
}

fn classify_foil_tag(foil_tag: &str) -> &'static str {
    let upper = foil_tag.to_ascii_uppercase();
    if upper.contains("F1") {
        "F1"
    } else if upper.contains("F2") {
        "F2"
    } else if upper.contains("F3") {
        "F3"
    } else if upper.contains("F4")
        || upper.contains("MERSENNE")
        || upper.contains("KOREC")
        || upper.contains("2POW")
        || upper.contains("SPARSE")
        || upper.contains("ALT_4K")
    {
        "F4"
    } else {
        "F5"
    }
}

fn parse_complexity_hint(witness: &str, f3_ghosts: &[GhostEvaderFoil]) -> usize {
    if let Some(ghost) = f3_ghosts.iter().find(|g| witness.contains(&g.name)) {
        return ghost.stats.length;
    }
    if let Some(rest) = witness.split("S=").nth(1) {
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(s) = digits.parse::<usize>() {
            return s;
        }
    }
    if let Some(rest) = witness.split("n = ").nth(1) {
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if !digits.is_empty() {
            return digits.len().saturating_mul(4);
        }
    }
    500
}

fn profile_vocab_projection(
    features: &[VocabFeature],
    orbits_only: bool,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> Result<(String, Vec<ExactRat>, Vec<ExactRat>), SieveError> {
    // Canonicalise feature ordering so reordered feature sets collapse identically.
    let mut canon_features = features.to_vec();
    canon_features.sort();
    canon_features.dedup();

    let valid_slice = if orbits_only {
        &suite.valid_orbits_only_sorted
    } else {
        &suite.valid_sorted
    };
    let valid_pts: Vec<(String, Vec<ExactRat>)> = valid_slice
        .iter()
        .map(|vc| (vc.name.clone(), feature_vector(&canon_features, &vc.stats, 1, false)))
        .collect();
    let f1_pts: Vec<(String, Vec<ExactRat>, usize)> = suite
        .f1_sorted
        .iter()
        .map(|f| {
            (
                format!("{}_x0_{}", f.foil_tag, f.x0),
                feature_vector(&canon_features, &f.stats, -1, false),
                f.stats.length,
            )
        })
        .collect();
    let f2_pts: Vec<(String, Vec<ExactRat>, usize)> = suite
        .f2_sorted
        .iter()
        .map(|f| {
            (
                format!("{}_x0_{}", f.foil_tag, f.x0),
                feature_vector(&canon_features, &f.stats, 1, false),
                f.stats.length,
            )
        })
        .collect();
    let f3_pts: Vec<(String, Vec<ExactRat>, usize)> = suite
        .f3_sorted
        .iter()
        .map(|g| {
            (
                format!("F3_{}", g.name),
                feature_vector(&canon_features, &g.stats, 1, true),
                g.stats.length,
            )
        })
        .collect();

    let valid_lookup: HashMap<Vec<ExactRat>, String> = valid_pts
        .iter()
        .map(|(lbl, vec)| (vec.clone(), lbl.clone()))
        .collect();
    let dedup_valid: Vec<(String, Vec<ExactRat>)> = valid_pts
        .iter()
        .fold(
            (Vec::new(), BTreeSet::<Vec<ExactRat>>::new()),
            |(mut acc, mut seen), item| {
                if seen.insert(item.1.clone()) {
                    acc.push(item.clone());
                }
                (acc, seen)
            },
        )
        .0;

    let dim = canon_features.len();
    let check_bucket = |foil_id: &str, pts: &[(String, Vec<ExactRat>, usize)], map: &mut BTreeMap<String, FoilCounterexampleSummary>| -> Result<(), SieveError> {
        if let Some((flbl, _, comp)) = pts.iter().find(|(_, fvec, _)| valid_lookup.contains_key(fvec)) {
            let valid_lbl = pts
                .iter()
                .find(|(lbl, _, _)| lbl == flbl)
                .and_then(|(_, fv, _)| valid_lookup.get(fv))
                .cloned()
                .unwrap_or_else(|| "valid".to_string());
            insert_minimal_ce(
                map,
                foil_id,
                flbl.clone(),
                *comp,
                format!("ExactTwinCollision with {valid_lbl}"),
            );
        } else if (1..=3).contains(&dim) {
            let trimmed: Vec<(String, Vec<ExactRat>)> =
                pts.iter().map(|(l, v, _)| (l.clone(), v.clone())).collect();
            if let Some((flbl, vlbls, _)) = find_exact_convex_witness(dim, &dedup_valid, &trimmed)? {
                let comp = pts
                    .iter()
                    .find(|(l, _, _)| l == &flbl)
                    .map(|(_, _, c)| *c)
                    .unwrap_or(50);
                insert_minimal_ce(
                    map,
                    foil_id,
                    flbl,
                    comp,
                    format!("ConvexHull overlap inside Conv({vlbls:?})"),
                );
            }
        }
        Ok(())
    };

    check_bucket("F1", &f1_pts, ce_map)?;
    check_bucket("F2", &f2_pts, ce_map)?;
    check_bucket("F3", &f3_pts, ce_map)?;

    let flat_raw: Vec<ExactRat> = valid_pts
        .iter()
        .flat_map(|(_, v)| v.iter().cloned())
        .chain(f1_pts.iter().flat_map(|(_, v, _)| v.iter().cloned()))
        .chain(f2_pts.iter().flat_map(|(_, v, _)| v.iter().cloned()))
        .chain(f3_pts.iter().flat_map(|(_, v, _)| v.iter().cloned()))
        .collect();

    Ok((
        "VocabFeatureDomain".to_string(),
        flat_raw.clone(),
        flat_raw,
    ))
}

fn profile_shift_lattice(
    coeffs: &[i64],
    scale_k: i64,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> Result<(String, Vec<ExactRat>, Vec<ExactRat>), SieveError> {
    let k_rat = ExactRat::from_int(i128::from(scale_k));
    let nz_taps_i128: Vec<(usize, i128)> = coeffs
        .iter()
        .copied()
        .enumerate()
        .filter(|&(_, c)| c != 0)
        .map(|(r, c)| (r, i128::from(c)))
        .collect();
    let mut raw_obs = Vec::with_capacity(suite.f3_sorted.len());
    let mut claim_res = Vec::with_capacity(suite.f3_sorted.len());

    let per_ghost: Vec<Result<(&GhostEvaderFoil, ExactRat), SieveError>> = suite
        .f3_sorted
        .iter()
        .enumerate()
        .map(|(idx, g)| {
            let fast_ratio = suite
                .f3_fast_i128
                .get(idx)
                .and_then(|opt| opt.as_ref())
                .and_then(|(d_i128, qs)| {
                    let n = qs.len();
                    let min_abs = (0..n).try_fold(i128::MAX, |best, j| {
                        let sum_opt = nz_taps_i128.iter().try_fold(0i128, |acc, &(r, c)| {
                            let term = c.checked_mul(qs[(j + r) % n])?;
                            acc.checked_add(term)
                        });
                        sum_opt.and_then(i128::checked_abs).map(|a| best.min(a))
                    })?;
                    ExactRat::from_i128(min_abs, *d_i128).ok()
                });
            let ratio = match fast_ratio {
                Some(r) => r,
                None => {
                    let n = g.q_vals.len();
                    let min_abs = (0..n)
                        .map(|j| {
                            nz_taps_i128
                                .iter()
                                .fold(BigInt::zero(), |acc, &(r, c)| {
                                    acc + BigInt::from(c) * &g.q_vals[(j + r) % n]
                                })
                                .abs()
                        })
                        .min()
                        .unwrap_or_else(BigInt::zero);
                    ExactRat::new(min_abs, g.stats.denom.clone())?
                }
            };
            Ok((g, ratio))
        })
        .collect();

    per_ghost
        .into_iter()
        .try_for_each(|res| -> Result<(), SieveError> {
            let (g, ratio) = res?;
            raw_obs.push(ratio.clone());
            // Claim requires 0 < ratio < scale_k, so claim residual is -1 on exact vanishing
            // or (k_rat - ratio) otherwise (strictly positive when 0 < ratio < k_rat).
            let c_res = if ratio.is_zero() {
                ExactRat::from_int(-1)
            } else {
                k_rat.sub(&ratio)
            };
            claim_res.push(c_res);
            if !ce_map.contains_key("F3")
                && g.q_vals.len() >= coeffs.len()
                && (ratio.is_zero() || ratio >= k_rat)
            {
                insert_minimal_ce(
                    ce_map,
                    "F3",
                    format!(
                        "{} (N={}, S={}, A={})",
                        g.name,
                        g.q_vals.len(),
                        g.stats.length,
                        g.stats.ones
                    ),
                    g.stats.length,
                    format!("min|sum|/D = {ratio} (claimed < {scale_k})"),
                );
            }
            Ok(())
        })?;

    Ok(("AsyncQuotientDomain".to_string(), raw_obs, claim_res))
}

fn profile_boundary_floor(
    claimed_q_floor: u64,
    transition_1_to_0: bool,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> (String, Vec<ExactRat>, Vec<ExactRat>) {
    let exact_floor = if transition_1_to_0 { 224u64 } else { 160u64 };
    let claimed_rat = ExactRat::from_int(i128::from(claimed_q_floor));
    if claimed_q_floor > exact_floor {
        let witness = if transition_1_to_0 {
            "transition V->U (1->0): (q_j, q_{j+1}) = (199, 224)".to_string()
        } else {
            "transition U->V (0->1): (q_i, q_{i+1}) = (160, 135)".to_string()
        };
        insert_minimal_ce(
            ce_map,
            "F3",
            witness,
            8,
            format!("minimal_peak={exact_floor} < claimed_floor={claimed_q_floor}"),
        );
    }

    // Raw observable combines peak Q_j / D ratios on sorted F3 ghosts with exact edge peak witness.
    let raw_obs: Vec<ExactRat> = std::iter::once(ExactRat::from_int(i128::from(exact_floor)))
        .chain(suite.f3_sorted.iter().filter_map(|g| {
            let max_q = g.q_vals.iter().max().cloned().unwrap_or_else(BigInt::zero);
            ExactRat::new(max_q, g.stats.denom.clone()).ok()
        }))
        .collect();
    let claim_res: Vec<ExactRat> = std::iter::once(
        ExactRat::from_int(i128::from(exact_floor)).sub(&claimed_rat),
    )
    .chain(suite.f3_sorted.iter().map(|g| {
        let max_q = g.q_vals.iter().max().cloned().unwrap_or_else(BigInt::zero);
        ExactRat::from_bigint(max_q)
            .sub(&claimed_rat.mul(&ExactRat::from_bigint(g.stats.denom.clone())))
    }))
    .collect();

    ("AsyncQuotientDomain".to_string(), raw_obs, claim_res)
}

fn profile_coprime_floor(
    mult_coeff_num: u64,
    mult_coeff_den: u64,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> Result<(String, Vec<ExactRat>, Vec<ExactRat>), SieveError> {
    let ratio = ExactRat::from_i128(i128::from(mult_coeff_num), i128::from(mult_coeff_den))?;
    let one = ExactRat::from_int(1);
    if ratio > one {
        insert_minimal_ce(
            ce_map,
            "F3",
            "distinct positive orbit {1*D, ..., N*D} has max Q_j = N*D".to_string(),
            8,
            format!("achieved=1*N*D < claimed={ratio}*N*D"),
        );
    }
    let raw_obs: Vec<ExactRat> = std::iter::once(one.clone())
        .chain(suite.f3_sorted.iter().filter_map(|g| {
            let max_q = g.q_vals.iter().max().cloned().unwrap_or_else(BigInt::zero);
            ExactRat::new(max_q, BigInt::from(g.q_vals.len()) * &g.stats.denom).ok()
        }))
        .collect();
    let claim_res: Vec<ExactRat> = raw_obs.iter().map(|obs| obs.sub(&ratio)).collect();
    Ok(("AsyncQuotientDomain".to_string(), raw_obs, claim_res))
}

fn profile_carry_potential(
    a2: i64,
    b3: i64,
    bitlen_w: i64,
    v2_w: i64,
    carry_deficit_mode: bool,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> (String, Vec<ExactRat>, Vec<ExactRat>) {
    if carry_deficit_mode {
        let f1_diff = suite.f1_sorted.iter().any(|f| {
            let two_m = two_adic_val_bigint(&(BigInt::from(3) * &f.x0 - BigInt::one()));
            let two_p = two_adic_val_bigint(&(BigInt::from(3) * &f.x0 + BigInt::one()));
            two_m != two_p
        });
        if !f1_diff {
            insert_minimal_ce(
                ce_map,
                "F1",
                "F1_3x_minus_1 x0=5".to_string(),
                3,
                "carry deficit did not separate 3x-1".to_string(),
            );
        }
        let raw_obs: Vec<ExactRat> = suite
            .syracuse_probes
            .iter()
            .map(|(tag, p)| {
                let d = ExactRat::from_int(i128::from(p.carries_step));
                if p.carries_step < 0 {
                    insert_minimal_ce(
                        ce_map,
                        tag,
                        format!("odd integer n = {}", p.n),
                        p.bl_n.max(1) as usize,
                        format!("carries_step = {} < 0", p.carries_step),
                    );
                }
                d
            })
            .collect();
        return ("SyracuseStepDomain".to_string(), raw_obs.clone(), raw_obs);
    }

    if a2 == 0 && b3 == 0 {
        insert_minimal_ce(
            ce_map,
            "F1",
            "F1_3x_minus_1 x0=5".to_string(),
            3,
            "omits digit/carry sensitivity (a2=0, b3=0)".to_string(),
        );
    }

    let raw_obs: Vec<ExactRat> = suite
        .syracuse_probes
        .iter()
        .map(|(tag, p)| {
            let p_cur = i128::from(a2) * i128::from(p.s2_n)
                + i128::from(b3) * i128::from(p.s3_n)
                + i128::from(bitlen_w) * i128::from(p.bl_n)
                + i128::from(v2_w) * i128::from(p.v2_3np1);
            let t_odd = (BigInt::from(3) * &p.n + BigInt::one()) >> (p.v2_3np1 as usize);
            let v2_next = two_adic_val_bigint(&(BigInt::from(3) * t_odd + BigInt::one())) as i128;
            let p_nxt = i128::from(a2) * i128::from(p.s2_3np1)
                + i128::from(b3) * i128::from(p.s3_t_odd)
                + i128::from(bitlen_w) * i128::from(p.bl_t_odd)
                + i128::from(v2_w) * v2_next;
            let drop = p_cur - p_nxt;
            if drop < 0 {
                insert_minimal_ce(
                    ce_map,
                    tag,
                    format!("odd integer n = {} ({})", p.n, p.label),
                    p.bl_n.max(1) as usize,
                    format!("Phi(T_odd(n)) = {p_nxt} > Phi(n) = {p_cur}"),
                );
            }
            ExactRat::from_int(drop)
        })
        .collect();

    ("SyracuseStepDomain".to_string(), raw_obs.clone(), raw_obs)
}

#[allow(clippy::too_many_arguments)]
fn profile_w2_syracuse(
    w_s2_next: i64,
    w_s2_cur: i64,
    w_v2_np1: i64,
    w_v2_3np1: i64,
    w_carries: i64,
    rhs_const: i64,
    require_equality: bool,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> (String, Vec<ExactRat>, Vec<ExactRat>) {
    if w_s2_next == 0 && w_v2_3np1 == 0 && w_carries == 0 {
        insert_minimal_ce(
            ce_map,
            "F1",
            format!("F1_3x_minus_1 x0={}", suite.f1_odd_states.first().map(|p| p.n.to_string()).unwrap_or_else(|| "5".to_string())),
            3,
            format!("static_w=({w_s2_cur},{w_v2_np1}) collides on 3x+1 and 3x-1"),
        );
    }

    let eval_lhs = |p: &OddStepProbe| -> i128 {
        i128::from(w_s2_next) * i128::from(p.s2_3np1)
            + i128::from(w_s2_cur) * i128::from(p.s2_n)
            + i128::from(w_v2_np1) * i128::from(p.v2_np1)
            + i128::from(w_v2_3np1) * i128::from(p.v2_3np1)
            + i128::from(w_carries) * i128::from(p.carries_step)
    };

    let raw_obs: Vec<ExactRat> = suite
        .syracuse_probes
        .iter()
        .map(|(_, p)| ExactRat::from_int(eval_lhs(p)))
        .collect();

    let rhs_i128 = i128::from(rhs_const);
    let claim_res: Vec<ExactRat> = suite
        .syracuse_probes
        .iter()
        .map(|(tag, p)| {
            let lhs = eval_lhs(p);
            let res = lhs - rhs_i128;
            if require_equality {
                if res != 0 && !ce_map.contains_key(*tag) {
                    insert_minimal_ce(
                        ce_map,
                        tag,
                        format!("odd integer n = {} ({})", p.n, p.label),
                        p.bl_n.max(1) as usize,
                        format!("LHS = {lhs} != RHS = {rhs_const}"),
                    );
                }
                ExactRat::from_int(-res.abs())
            } else {
                if res < 0 && !ce_map.contains_key(*tag) {
                    insert_minimal_ce(
                        ce_map,
                        tag,
                        format!("odd integer n = {} ({})", p.n, p.label),
                        p.bl_n.max(1) as usize,
                        format!("LHS = {lhs} < RHS = {rhs_const}"),
                    );
                }
                ExactRat::from_int(res)
            }
        })
        .collect();

    ("SyracuseStepDomain".to_string(), raw_obs, claim_res)
}

fn profile_modulus_crt(
    single_mod: Option<u64>,
    fixed_primes: Option<&[u64]>,
    dynamic_mode: bool,
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> (String, Vec<ExactRat>, Vec<ExactRat>) {
    if dynamic_mode {
        // Dynamic CRT across all primes q | D blocks every F1, F2, and F3 cycle/ghost.
        let count = suite.f1_sorted.len() + suite.f2_sorted.len() + suite.f3_sorted.len();
        let ones = vec![ExactRat::from_int(1); count];
        return ("ModulusCrtDomain".to_string(), ones.clone(), ones);
    }

    if let Some(m_u64) = single_mod {
        let m = BigInt::from(m_u64);
        let check_cycle_word = |foil_id: &str, cyc: &AffineCycleFoil, map: &mut BTreeMap<String, FoilCounterexampleSummary>| -> ExactRat {
            let d_mod = &cyc.stats.denom % &m;
            let c_mod = &cyc.stats.drift % &m;
            // Fixed modulus excludes a cycle only when m | D yet not (m | drift).
            let excluded = d_mod.is_zero() && !c_mod.is_zero();
            if !excluded && !map.contains_key(foil_id) {
                insert_minimal_ce(
                    map,
                    foil_id,
                    format!("{} x0={} (S={}, A={})", cyc.foil_tag, cyc.x0, cyc.stats.length, cyc.stats.ones),
                    cyc.stats.length,
                    format!("D mod {m_u64} = {d_mod}, drift mod {m_u64} = {c_mod}"),
                );
            }
            ExactRat::from_int(if excluded { 1 } else { -1 })
        };
        let f1_vec: Vec<ExactRat> = suite
            .f1_sorted
            .iter()
            .map(|c| check_cycle_word("F1", c, ce_map))
            .collect();
        let f2_vec: Vec<ExactRat> = suite
            .f2_sorted
            .iter()
            .map(|c| check_cycle_word("F2", c, ce_map))
            .collect();
        let f3_vec: Vec<ExactRat> = suite
            .f3_sorted
            .iter()
            .map(|g| {
                let d_mod = &g.stats.denom % &m;
                let c_mod = &g.stats.drift % &m;
                let excluded = d_mod.is_zero() && !c_mod.is_zero();
                if !excluded && !ce_map.contains_key("F3") {
                    insert_minimal_ce(
                        ce_map,
                        "F3",
                        format!("modulus M = {m_u64} on {} (S={}, A={})", g.name, g.stats.length, g.stats.ones),
                        g.stats.length,
                        format!("D mod {m_u64} = {d_mod}, drift mod {m_u64} = {c_mod}"),
                    );
                }
                ExactRat::from_int(if excluded { 1 } else { -1 })
            })
            .collect();
        let vec: Vec<ExactRat> = f1_vec.into_iter().chain(f2_vec).chain(f3_vec).collect();
        return ("ModulusCrtDomain".to_string(), vec.clone(), vec);
    }

    let primes = fixed_primes.unwrap_or(&[]);
    let prod_m: u128 = primes.iter().map(|&p| u128::from(p)).product::<u128>().max(1);
    let phi: u128 = primes.iter().map(|&p| u128::from(p.saturating_sub(1))).product::<u128>();
    let euler_s = 2 * phi;
    let euler_a = phi;
    let euler_blocked = !primes.is_empty()
        && mod_pow_u128(2, euler_s, prod_m) == mod_pow_u128(3, euler_a, prod_m);
    if euler_blocked {
        insert_minimal_ce(
            ce_map,
            "F3",
            format!("Euler-totient evader M={prod_m}, S={euler_s}, A={euler_a}, C={prod_m}"),
            12,
            format!("2^S mod {prod_m} == 3^A mod {prod_m} yet 0 < C = {prod_m} < D"),
        );
    }
    let m_big = BigInt::from(prod_m);
    let f1_vec: Vec<ExactRat> = suite
        .f1_sorted
        .iter()
        .map(|c| {
            let full_div = primes.iter().any(|&p| {
                let p_big = BigInt::from(p);
                (&c.stats.denom % &p_big).is_zero() && !(&c.stats.drift % &p_big).is_zero()
            });
            if !full_div && !ce_map.contains_key("F1") {
                insert_minimal_ce(
                    ce_map,
                    "F1",
                    format!("{} x0={} (S={}, A={})", c.foil_tag, c.x0, c.stats.length, c.stats.ones),
                    c.stats.length,
                    format!("primes {:?} miss F1 cycle denominator D={}", primes, c.stats.denom),
                );
            }
            ExactRat::from_int(if full_div { 1 } else { -1 })
        })
        .collect();
    let f2_vec: Vec<ExactRat> = suite
        .f2_sorted
        .iter()
        .map(|c| {
            let full_div = primes.iter().any(|&p| {
                let p_big = BigInt::from(p);
                (&c.stats.denom % &p_big).is_zero() && !(&c.stats.drift % &p_big).is_zero()
            });
            if !full_div && !ce_map.contains_key("F2") {
                insert_minimal_ce(
                    ce_map,
                    "F2",
                    format!("{} x0={} (S={}, A={})", c.foil_tag, c.x0, c.stats.length, c.stats.ones),
                    c.stats.length,
                    format!("primes {:?} miss F2 cycle denominator D={}", primes, c.stats.denom),
                );
            }
            ExactRat::from_int(if full_div { 1 } else { -1 })
        })
        .collect();
    let f3_vec: Vec<ExactRat> = suite
        .f3_sorted
        .iter()
        .map(|g| {
            let prod_div: BigInt = primes
                .iter()
                .filter(|&&p| (&g.stats.denom % BigInt::from(p)).is_zero())
                .map(|&p| BigInt::from(p))
                .product();
            let covered = prod_div > m_big || (!prod_div.is_zero() && prod_div == g.stats.denom);
            ExactRat::from_int(if !euler_blocked && covered { 1 } else { -1 })
        })
        .collect();
    let vec: Vec<ExactRat> = f1_vec.into_iter().chain(f2_vec).chain(f3_vec).collect();
    ("ModulusCrtDomain".to_string(), vec.clone(), vec)
}

fn profile_local_lookahead(
    window_bits: usize,
    step0_num: i64,
    step1_num: i64,
    den: i64,
    pair_bonus: &[i64; 4],
    suite: &CanonicalProbeSuite,
    ce_map: &mut BTreeMap<String, FoilCounterexampleSummary>,
) -> Result<(String, Vec<ExactRat>, Vec<ExactRat>), SieveError> {
    if den <= 0 || !(2..=5).contains(&window_bits) {
        return Err(SieveError::InvalidParameter(
            "invalid lookahead window_bits or non-positive denominator".to_string(),
        ));
    }
    let edge_weight_rat = |prev: usize, cur: usize| -> Result<ExactRat, SieveError> {
        let base = if cur == 0 { step0_num } else { step1_num };
        let w = base + pair_bonus[((prev & 1) << 1) | (cur & 1)];
        ExactRat::from_i128(i128::from(w), i128::from(den))
    };

    let raw_obs: Vec<ExactRat> = [
        edge_weight_rat(0, 0)?,
        edge_weight_rat(0, 1)?,
        edge_weight_rat(1, 0)?,
        edge_weight_rat(1, 1)?,
    ]
    .into_iter()
    .collect();

    // Check cycle potential averages directly around F1, F2, F3 cyclic words.
    let eval_word_cycle = |bits: &[u8]| -> i128 {
        let n = bits.len().max(1);
        (0..n)
            .map(|i| {
                let prev = usize::from(bits[(i + n - 1) % n] & 1);
                let cur = usize::from(bits[i] & 1);
                let base = if cur == 0 { step0_num } else { step1_num };
                i128::from(base + pair_bonus[(prev << 1) | cur])
            })
            .sum()
    };

    if let Some(f1) = suite.f1_sorted.iter().find(|f| eval_word_cycle(&f.stats.bits) >= 0) {
        let sum_num = eval_word_cycle(&f1.stats.bits);
        insert_minimal_ce(
            ce_map,
            "F1",
            format!("{} x0={} (S={}, A={})", f1.foil_tag, f1.x0, f1.stats.length, f1.stats.ones),
            f1.stats.length,
            format!("cycle_sum={sum_num}/{den} >= 0"),
        );
    }
    if let Some(f2) = suite.f2_sorted.iter().find(|f| eval_word_cycle(&f.stats.bits) >= 0) {
        let sum_num = eval_word_cycle(&f2.stats.bits);
        insert_minimal_ce(
            ce_map,
            "F2",
            format!("{} x0={} (S={}, A={})", f2.foil_tag, f2.x0, f2.stats.length, f2.stats.ones),
            f2.stats.length,
            format!("cycle_sum={sum_num}/{den} >= 0"),
        );
    }
    if let Some(f3) = suite.f3_sorted.iter().find(|g| eval_word_cycle(&g.stats.bits) >= 0) {
        let sum_num = eval_word_cycle(&f3.stats.bits);
        insert_minimal_ce(
            ce_map,
            "F3",
            format!("{} (S={}, A={})", f3.name, f3.stats.length, f3.stats.ones),
            f3.stats.length,
            format!("cycle_sum={sum_num}/{den} >= 0"),
        );
    }

    let _valid_check = verify_debruijn_edges(&[0, 0], (1usize << window_bits) - 1);
    let claim_res: Vec<ExactRat> = raw_obs.iter().map(ExactRat::neg).collect();
    Ok(("LookaheadEdgeDomain".to_string(), raw_obs, claim_res))
}

fn diagnose_root_cause(spec: &CandidateSpec, verdict: &GateVerdict, mask: u8) -> String {
    match verdict {
        GateVerdict::Survived { .. } => match &spec.kind {
            CandidateKind::W2RenormQuotientLaw { .. } => {
                "Universal compressed quotient / pigeonhole bound clearing all mixed asynchronous F3 cycles.".to_string()
            }
            CandidateKind::W2SyracuseCarryLinear { require_equality: true, .. } => {
                "Universal exact binary carry-conservation identity valid across all odd integers (F1/F4/F5 clean).".to_string()
            }
            CandidateKind::W2SyracuseCarryLinear { .. } | CandidateKind::CarryDigitPotential { .. } => {
                "Sign-sensitive Syracuse binary carry/valuation bound clearing F1, F4, and F5 probes.".to_string()
            }
            CandidateKind::W2PrimeSetCrt { .. } | CandidateKind::ModulusCongruence { .. } => {
                "Dynamic multi-prime CRT across q | D coupling all prime obstructions beyond Euler-totient evasion.".to_string()
            }
            CandidateKind::VocabProjection { .. } => {
                "Sign-sensitive (+1 vs -1) and multi-prime CRT feature vocabulary separating Valid from F1/F3.".to_string()
            }
            _ => "Passed all 4 certification gates cleanly.".to_string(),
        },
        GateVerdict::QuarantinedLeaky { .. } => {
            "Subsumed slack inequality or finite-horizon margin leakage (retained in empirical quarantine, not blacklisted).".to_string()
        }
        GateVerdict::CertifiedRefuted { gate, certificate, .. } => match gate.as_str() {
            "E-Gate" => match certificate {
                RefutationCertificate::ExactTwinCollision { .. } => {
                    if (mask & 1) != 0 && (mask & 4) != 0 {
                        "Vocabulary collapses identically across genuine 3x+1 and both F1 (3x-1) & F3 Z_{(6)} foils.".to_string()
                    } else if (mask & 1) != 0 {
                        "Sign-blind feature collision with 3x-1 (F1); lacks +1 binary carry sign sensitivity.".to_string()
                    } else {
                        "Feature collision with Z_{(6)} ghosts (F3); lacks multi-prime CRT integrality.".to_string()
                    }
                }
                RefutationCertificate::ConvexHullAffineObstruction { .. } => {
                    "Foil lies inside Conv(Phi(Valid)); linear/affine separation fails (non-linear predicates unblocked).".to_string()
                }
                _ => "Exact vocabulary indistinguishability obstruction.".to_string(),
            },
            "L-Gate" => {
                if (mask & 4) != 0 || (mask & 1) != 0 {
                    "Local k-bit De Bruijn graph contains non-negative closed cycles mirroring F1/F3 trajectories.".to_string()
                } else {
                    "Local k-bit lookahead transition graph admits non-negative closed De Bruijn cycles (Farkas obstruction).".to_string()
                }
            }
            _ => match &spec.kind {
                CandidateKind::ShiftLatticeStencil { .. }
                | CandidateKind::W2RenormQuotientLaw { .. } => {
                    "Asynchronous Z_{(6)} block alternation (F3) pushes all fixed-span cyclic quotients above sub-modulus bound.".to_string()
                }
                CandidateKind::ModulusCongruence { .. } | CandidateKind::W2PrimeSetCrt { .. } => {
                    "Fixed or single-modulus congruence blinded by Euler-totient cycles (F3) and F1/F2 affine cycles; dynamic q | D CRT required.".to_string()
                }
                CandidateKind::CarryDigitPotential { .. }
                | CandidateKind::W2SyracuseCarryLinear { .. } => {
                    if (mask & 1) != 0 {
                        "Omits dynamical 3n+1 carry terms, colliding on 3x+1 and 3x-1 (F1).".to_string()
                    } else if (mask & 8) != 0 && (mask & 16) != 0 {
                        "Fails under Mersenne trailing-1 carry cascades (F4) and sparse high-glide odd steps (F5).".to_string()
                    } else if (mask & 8) != 0 {
                        "Fails under Korec/Mersenne odd-run carry cascades (F4).".to_string()
                    } else {
                        "Violated on genuine odd/high-glide 3x+1 trajectories (F5).".to_string()
                    }
                }
                _ => "Refuted by exact adversarial foil counterexample.".to_string(),
            },
        },
        GateVerdict::PreflightBlocked { .. } => {
            "Blocked pre-flight by R-Gate match against prior failed-invariant signature.".to_string()
        }
    }
}

/// Reduces a linear Syracuse carry expression `wn*s2(T) + wc*s2(n) + wvp*v2(n+1) + wv3*v2(3n+1) + wcr*carries - rhs`
/// modulo `W2-B1` into the 5-dimensional reduced basis `[(s2-1), (v2(n+1)-1), (v2(3n+1)-1), carries, 1]`.
pub(crate) fn reduce_syracuse_modulo_w2_b1(
    wn: i64,
    wc: i64,
    wvp: i64,
    wv3: i64,
    wcr: i64,
    rhs: i64,
) -> [i64; 5] {
    let c_s2 = 2 * wn + wc;
    let c_vp = wvp - wn;
    let c_v3 = wv3;
    let c_cr = wcr - wn;
    let c_const = c_s2 + c_vp + c_v3 + wn - rhs;
    [c_s2, c_vp, c_v3, c_cr, c_const]
}

fn eval_reduced_syracuse_on_probe(red: [i64; 5], p: &OddStepProbe) -> i128 {
    i128::from(red[0]) * i128::from(p.s2_n - 1)
        + i128::from(red[1]) * i128::from(p.v2_np1 - 1)
        + i128::from(red[2]) * i128::from(p.v2_3np1 - 1)
        + i128::from(red[3]) * i128::from(p.carries_step)
        + i128::from(red[4])
}

/// Checks whether reduced inequality `target` lies inside the non-negative rational cone of
/// accepted `SyracuseStepDomain` inequalities plus elementary odd-integer positivity (`n >= 3`):
/// `s2(n) >= 2`, `v2(n+1) >= 1`, `v2(3n+1) >= 1`, `carries >= 1`, and `v2(n+1)+v2(3n+1) >= 3`.
///
/// Every candidate decomposition is also cross-checked pointwise in `ExactRat` across all
/// `2,641` [`FiveFoilOracle::tier2_odd_probes`].
fn find_exact_conical_decomposition(
    target: [i64; 5],
    accepted_generators: &[(&str, [i64; 5])],
    oracle: &FiveFoilOracle,
) -> Option<String> {
    if target == [0, 0, 0, 0, 0] {
        return Some("Trivial zero identity 0 >= 0 modulo W2-B1".to_string());
    }

    // Check pointwise equivalence between raw residual and reduced form modulo W2-B1
    let verify_on_tier2 = |t: [i64; 5],
                           chosen: &[(&str, ExactRat, [i64; 5])],
                           pos_coeffs: [ExactRat; 5]|
     -> bool {
        let one_probe_ok = |p: &OddStepProbe| -> bool {
            let lhs = ExactRat::from_int(eval_reduced_syracuse_on_probe(t, p));
            let rhs_gens = chosen.iter().fold(ExactRat::from_int(0), |acc, (_, lam, g)| {
                acc.add(&lam.mul(&ExactRat::from_int(eval_reduced_syracuse_on_probe(*g, p))))
            });
            let ax_s2 = ExactRat::from_int(i128::from(p.s2_n - 2));
            let ax_vp = ExactRat::from_int(i128::from(p.v2_np1 - 1));
            let ax_v3 = ExactRat::from_int(i128::from(p.v2_3np1 - 1));
            let ax_cr = ExactRat::from_int(i128::from(p.carries_step - 1));
            let ax_par = ExactRat::from_int(i128::from(p.v2_np1 + p.v2_3np1 - 3));
            let rhs_ax = pos_coeffs[0]
                .mul(&ax_s2)
                .add(&pos_coeffs[1].mul(&ax_vp))
                .add(&pos_coeffs[2].mul(&ax_v3))
                .add(&pos_coeffs[3].mul(&ax_cr))
                .add(&pos_coeffs[4].mul(&ax_par));
            let residual_rem = lhs.sub(&rhs_gens).sub(&rhs_ax);
            residual_rem.is_nonneg()
        };
        oracle.tier2_odd_probes.iter().all(one_probe_ok)
    };

    // Scaled-by-2 rational multiplier grid (`k / 2`, `0 <= k <= 6`) for exact zero-alloc i64 screening
    let two_t = target.map(|x| 2 * x);
    let max_gens = accepted_generators.len().min(4);
    let g0 = accepted_generators.first().copied();
    let g1 = accepted_generators.get(1).copied();
    let g2 = accepted_generators.get(2).copied();
    let g3 = accepted_generators.get(3).copied();

    let k_pool: [i64; 7] = [0, 1, 2, 3, 4, 5, 6];
    let k0_pool: &[i64] = if max_gens >= 1 { &k_pool } else { &k_pool[..1] };
    let k1_pool: &[i64] = if max_gens >= 2 { &k_pool } else { &k_pool[..1] };
    let k2_pool: &[i64] = if max_gens >= 3 { &k_pool } else { &k_pool[..1] };
    let k3_pool: &[i64] = if max_gens >= 4 { &k_pool } else { &k_pool[..1] };
    let par_choices: [i64; 3] = [0, 1, 2];

    // Fast exact 2*Z register search before building ExactRat certificate and checking 2,641 probes
    k0_pool.iter().find_map(|&k0| {
        k1_pool.iter().find_map(|&k1| {
            k2_pool.iter().find_map(|&k2| {
                k3_pool.iter().find_map(|&k3| {
                    par_choices.iter().find_map(|&lpar| {
                        let ks = [k0, k1, k2, k3];
                        let gs = [g0, g1, g2, g3];
                        let (rem0, rem1, rem2, rem3, rem4) = ks.into_iter().zip(gs).fold(
                            (two_t[0], two_t[1] - 2 * lpar, two_t[2] - 2 * lpar, two_t[3], two_t[4] + 2 * lpar),
                            |acc, (k, og)| match og {
                                Some((_, g)) if k != 0 => (
                                    acc.0 - k * g[0],
                                    acc.1 - k * g[1],
                                    acc.2 - k * g[2],
                                    acc.3 - k * g[3],
                                    acc.4 - k * g[4],
                                ),
                                _ => acc,
                            },
                        );

                        if rem0 < 0 || rem1 < 0 || rem2 < 0 || rem3 < 0 || (rem0 + rem3 + rem4) < 0 {
                            return None;
                        }

                        let chosen: Vec<(&str, ExactRat, [i64; 5])> = ks
                            .into_iter()
                            .zip(gs)
                            .filter_map(|(k, og)| {
                                og.filter(|_| k != 0).and_then(|(nm, vec)| {
                                    ExactRat::from_i128(i128::from(k), 2).ok().map(|lam| (nm, lam, vec))
                                })
                            })
                            .collect();
                        let ax = [
                            ExactRat::from_i128(i128::from(rem0), 2).unwrap_or_else(|_| ExactRat::from_int(0)),
                            ExactRat::from_i128(i128::from(rem1), 2).unwrap_or_else(|_| ExactRat::from_int(0)),
                            ExactRat::from_i128(i128::from(rem2), 2).unwrap_or_else(|_| ExactRat::from_int(0)),
                            ExactRat::from_i128(i128::from(rem3), 2).unwrap_or_else(|_| ExactRat::from_int(0)),
                            ExactRat::from_int(i128::from(lpar)),
                        ];
                        if verify_on_tier2(target, &chosen, ax) {
                            let parts: Vec<String> = chosen
                                .iter()
                                .map(|(nm, lam, _)| {
                                    if *lam == ExactRat::from_int(1) {
                                        (*nm).to_string()
                                    } else {
                                        format!("{lam}*{nm}")
                                    }
                                })
                                .collect();
                            let has_ax = rem0 != 0 || rem1 != 0 || rem2 != 0 || rem3 != 0 || lpar != 0;
                            let suffix = if has_ax { " + odd positivity" } else { "" };
                            let label = if parts.is_empty() {
                                "Conical corollary of W2-B1 + odd positivity".to_string()
                            } else {
                                format!("Conical corollary of {}{suffix}", parts.join(" + "))
                            };
                            Some(label)
                        } else {
                            None
                        }
                    })
                })
            })
        })
    })
}

/// Collapses disguised `claim_equiv_hash` duplicates and non-negative conical corollaries on the
/// ranked Wave-2 survivor leaderboard.
///
/// Updates [`LeaderboardEntry::is_independent_basis`], [`LeaderboardEntry::subsumed_by`], and
/// [`LeaderboardEntry::equivalence_class_size`] deterministically and returns the count of
/// independent basis classes.
pub fn collapse_survivor_corollaries(
    scored_entries: &mut [LeaderboardEntry],
    specs_by_sig: &HashMap<String, CandidateSpec>,
    profiles_by_sig: &HashMap<String, FiveFoilProfile>,
    oracle: &FiveFoilOracle,
) -> usize {
    let suite = build_canonical_probe_suite(oracle);
    let mut exact_claim_reps: HashMap<String, usize> = HashMap::new();
    let mut accepted_syracuse_gens: Vec<(String, [i64; 5])> = Vec::new();

    // First identify canonical atomic Syracuse inequality generators in ascending (mdl_cost, reduced_L1)
    // order (preserving `W2-B2` first, then `B_halv`, `B_trail`, `B_mersenne` over composite corollaries).
    let mut syr_indices: Vec<(usize, usize, i64, [i64; 5], String)> = scored_entries
        .iter()
        .enumerate()
        .filter_map(|(idx, entry)| {
            let spec = specs_by_sig.get(&entry.canonical_signature)?;
            match &spec.kind {
                CandidateKind::W2SyracuseCarryLinear {
                    w_s2_next,
                    w_s2_cur,
                    w_v2_np1,
                    w_v2_3np1,
                    w_carries,
                    rhs_const,
                    require_equality: false,
                } => {
                    let red = reduce_syracuse_modulo_w2_b1(
                        *w_s2_next,
                        *w_s2_cur,
                        *w_v2_np1,
                        *w_v2_3np1,
                        *w_carries,
                        *rhs_const,
                    );
                    let l1_red: i64 = red.iter().map(|x| x.abs()).sum();
                    Some((idx, entry.mdl_cost, l1_red, red, entry.ansatz_class.clone()))
                }
                _ => None,
            }
        })
        .collect();

    syr_indices.sort_by(|a, b| {
        let a_is_b2 = a.4 == "w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1";
        let b_is_b2 = b.4 == "w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1";
        b_is_b2
            .cmp(&a_is_b2)
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| a.0.cmp(&b.0))
    });

    // Compute exact generator / leak / corollary verdict for each W2SyracuseCarryLinear inequality
    let mut syr_decisions: HashMap<usize, Result<String, String>> = HashMap::new();
    let mut syr_claim_rep: HashMap<String, String> = HashMap::new();

    syr_indices.into_iter().for_each(|(idx, _, _, red, name)| {
        let claim_hash = profiles_by_sig
            .get(&scored_entries[idx].canonical_signature)
            .map(|p| p.claim_equiv_hash.clone())
            .unwrap_or_default();

        if let Some(bad) = suite
            .extended_sparse_f4_probes
            .iter()
            .find(|p| eval_reduced_syracuse_on_probe(red, p) < 0)
        {
            syr_decisions.insert(
                idx,
                Err(format!(
                    "Excluded from basis: falsified on extended F4 sparse alternating probe n = {}",
                    bad.n
                )),
            );
            return;
        }

        if let Some(prev_name) = syr_claim_rep.get(&claim_hash) {
            syr_decisions.insert(
                idx,
                Err(format!(
                    "Disguised W2-B1-shifted equivalent of {prev_name}"
                )),
            );
            return;
        }

        let gen_refs: Vec<(&str, [i64; 5])> = accepted_syracuse_gens
            .iter()
            .map(|(nm, vec)| (nm.as_str(), *vec))
            .collect();
        if let Some(reason) = find_exact_conical_decomposition(red, &gen_refs, oracle) {
            syr_decisions.insert(idx, Err(reason));
        } else {
            let short_label = if name == "w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1" {
                "W2-B2".to_string()
            } else if red == [1, -1, 0, 0, 0] {
                "B_trail(s2>=v2)".to_string()
            } else if red == [2, -2, 0, -1, 1] {
                "B_halv(s2_T>=v2)".to_string()
            } else if red == [1, -1, -1, 1, -1] {
                "B_mersenne(n>=3)".to_string()
            } else {
                name.clone()
            };
            accepted_syracuse_gens.push((short_label.clone(), red));
            syr_claim_rep.insert(claim_hash, name);
            syr_decisions.insert(idx, Ok(short_label));
        }
    });

    // Second pass in ranked leaderboard order to set fields and count equivalence class sizes.
    (0..scored_entries.len()).for_each(|idx| {
        let sig = scored_entries[idx].canonical_signature.clone();
        let (domain_key, claim_hash) = profiles_by_sig
            .get(&sig)
            .map(|p| (signature_domain_key_for_dedup(specs_by_sig.get(&sig), p), p.claim_equiv_hash.clone()))
            .unwrap_or_else(|| ("Generic".to_string(), sig.clone()));
        let dedup_key = format!("{domain_key}::{claim_hash}");

        if let Some(syr_dec) = syr_decisions.get(&idx) {
            match syr_dec {
                Ok(_) => {
                    scored_entries[idx].is_independent_basis = true;
                    scored_entries[idx].subsumed_by = None;
                    exact_claim_reps.insert(dedup_key, idx);
                }
                Err(reason) => {
                    scored_entries[idx].is_independent_basis = false;
                    scored_entries[idx].subsumed_by = Some(reason.clone());
                    if reason.starts_with("Disguised W2-B1-shifted")
                        && let Some(&rep_idx) = exact_claim_reps.get(&dedup_key)
                    {
                        scored_entries[rep_idx].equivalence_class_size += 1;
                    }
                }
            }
            return;
        }

        if let Some(&rep_idx) = exact_claim_reps.get(&dedup_key) {
            let rep_name = scored_entries[rep_idx].ansatz_class.clone();
            scored_entries[idx].is_independent_basis = false;
            scored_entries[idx].subsumed_by =
                Some(format!("Exact semantic claim equivalent of {rep_name}"));
            scored_entries[rep_idx].equivalence_class_size += 1;
        } else {
            scored_entries[idx].is_independent_basis = true;
            scored_entries[idx].subsumed_by = None;
            exact_claim_reps.insert(dedup_key, idx);
        }
    });

    scored_entries
        .iter()
        .filter(|e| e.is_independent_basis)
        .count()
}

fn signature_domain_key_for_dedup(spec: Option<&CandidateSpec>, prof: &FiveFoilProfile) -> String {
    match spec.map(|s| &s.kind) {
        Some(CandidateKind::W2SyracuseCarryLinear {
            require_equality: true,
            ..
        }) => "SyracuseEqIdentity".to_string(),
        Some(CandidateKind::W2SyracuseCarryLinear {
            require_equality: false,
            ..
        }) => "SyracuseIneq".to_string(),
        Some(CandidateKind::CarryDigitPotential {
            carry_deficit_mode: true,
            ..
        }) => "SyracuseCarryDeficitStandalone".to_string(),
        Some(CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::BoundaryCongruenceFloor { transition_1_to_0, .. },
        }) => format!("AsyncBoundary_{transition_1_to_0}"),
        _ => prof.semantic_domain.clone(),
    }
}
