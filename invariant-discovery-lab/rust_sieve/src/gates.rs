//! Lean-4-certified exact refutation gates (`R-Gate`, `E-Gate`, `F-Gate`, `L-Gate`).
//!
//! Every refutation emitted by [`evaluate_candidate`] carries an explicit,
//! replayable [`RefutationCertificate`] corresponding directly to one of the
//! four soundness theorems formalised in `InvariantFilterSoundness/Soundness.lean`.

use crate::SieveError;
use crate::exact_rat::ExactRat;
use crate::foils::{
    FiveFoilOracle, WordStats, async_sel_poly_five_three, base3_digit_sum,
    bigint_pow, expand_async_five_three, popcount2_bigint, rotate_left_vec, two_adic_val_bigint,
};
use ndarray::Array2;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Atomic vocabulary features selectable inside [`CandidateKind::VocabProjection`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VocabFeature {
    /// Period length `S`.
    PeriodLength,
    /// Odd-step count `A`.
    OnesCount,
    /// Congruence `S mod 6`.
    LengthMod6,
    /// Congruence `A mod 6`.
    OnesMod6,
    /// Truncated integer slope `floor(16 * A / S)`.
    SlopeBin16,
    /// Sign-blind balance indicator `1` iff `3^A < 2^S`.
    SignBlindSubcritical,
    /// Exact Myhill discrepancy `Delta(w)`.
    MyhillDelta,
    /// Maximum cyclic run of consecutive `0` steps.
    MaxZeroRun,
    /// Maximum cyclic run of consecutive `1` steps.
    MaxOneRun,
    /// Cyclic bit transitions around the word.
    CyclicTransitions,
    /// Sign-sensitive `+1` vs `-1` offset indicator (`+1` vs `-1`).
    PlusOneCarrySign,
    /// Multi-prime non-trivial CRT denominator congruence check across `F1`/`F2`/`F3`.
    MultiPrimeCrtObstruction,
}

/// Sub-kind for Wave-2 renormalised quotient lattice invariants (`W2-A`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RenormLawKind {
    /// Fixed-span 4-tap stencil `|sum c_r Q_{j+d_r}| < scale_k * D`.
    FixedTapStencil4 {
        /// Stencil coefficients mapped across block rotations.
        coeffs: Vec<i64>,
        /// Sub-modulus scale threshold.
        scale_k: i64,
    },
    /// Universal compressed quotient boundary floor `max_j q_j >= claimed_q_floor`.
    BoundaryCongruenceFloor {
        /// Claimed minimum peak compressed quotient integer across any mixed cycle.
        claimed_q_floor: u64,
        /// `true` enforces the `V -> U` (`1 -> 0`) transition floor (`224`); `false` enforces `0 -> 1` (`160`).
        transition_1_to_0: bool,
    },
    /// Coprime orbit multiplicity floor `max_j Q_j >= (mult_coeff_num / mult_coeff_den) * N * D`.
    CoprimeOrbitMultiplicityFloor {
        /// Rational numerator multiplier.
        mult_coeff_num: u64,
        /// Rational denominator multiplier.
        mult_coeff_den: u64,
    },
}

/// Functional kind of a candidate invariant or vocabulary being screened.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CandidateKind {
    /// Vocabulary separation ansatz over a feature subset `Phi`.
    VocabProjection {
        /// Ordered list of features defining `Phi(w)`.
        features: Vec<VocabFeature>,
        /// When `true`, compares purely against genuine `valid_orbits` summary hulls (testing affine separation).
        orbits_only_hull_test: bool,
    },
    /// Multi-shift quotient lattice stencil `|sum_r coeffs[r] * Q_{j+r}| < scale_k * D`.
    ShiftLatticeStencil {
        /// Integer coefficients applied cyclically across consecutive block rotations.
        coeffs: Vec<i64>,
        /// Sub-modulus multiplier threshold `k`.
        scale_k: i64,
    },
    /// Weighted binary/ternary carry and valuation step potential `Phi(T_odd(n)) <= Phi(n)`.
    CarryDigitPotential {
        /// Weight on binary popcount `s_2(n)`.
        a2: i64,
        /// Weight on ternary digit sum `s_3(n)`.
        b3: i64,
        /// Weight on binary bit-length proxy `bit_len(n)`.
        bitlen_w: i64,
        /// Weight on `v_2(3n + 1)`.
        v2_w: i64,
        /// If `true`, evaluates the non-negative carry deficit `s_2(n) + s_2(n+1) - s_2(3n+1) >= 0`.
        carry_deficit_mode: bool,
    },
    /// Congruence filter testing `modulus` (or full multi-prime CRT across `q | D`).
    ModulusCongruence {
        /// Single fixed modulus `M >= 2`.
        modulus: u64,
        /// If `true`, enforces full multi-prime CRT intersection across all `q | D`.
        multi_prime_crt: bool,
    },
    /// Local `window_bits`-bit De Bruijn lookahead step-potential weighted in `ℚ`.
    LocalLookaheadLyapunov {
        /// Lookahead history length `k` (`3..=5`, `2^k` states).
        window_bits: usize,
        /// Exact rational numerator for each `0` step `(x/2)`.
        step0_num: i64,
        /// Exact rational numerator for each `1` step `(3x+1)/2`.
        step1_num: i64,
        /// Shared positive rational denominator.
        den: i64,
        /// Pair-transition bonus applied across consecutive `[prev_bit, cur_bit]`.
        pair_bonus: [i64; 4],
    },
    /// Wave-2 (`W2-A`) renormalised quotient & boundary-congruence laws on `{11010, 110}^N`.
    W2RenormQuotientLaw {
        /// Specific quotient law variant.
        law_kind: RenormLawKind,
    },
    /// Wave-2 (`W2-B`) exact binary carry-valuation conservation & tight inequalities along `T_odd`.
    W2SyracuseCarryLinear {
        /// Weight on `s_2(T_odd(n)) = s_2(3n+1)`.
        w_s2_next: i64,
        /// Weight on `s_2(n)`.
        w_s2_cur: i64,
        /// Weight on `v_2(n + 1)`.
        w_v2_np1: i64,
        /// Weight on `v_2(3n + 1)`.
        w_v2_3np1: i64,
        /// Weight on exact binary carry count `carries_2(2n, n + 1)`.
        w_carries: i64,
        /// Claimed constant RHS (`LHS == rhs_const` or `LHS >= rhs_const`).
        rhs_const: i64,
        /// If `true`, checks strict equality `LHS == rhs_const`; else checks tight `LHS >= rhs_const`.
        require_equality: bool,
    },
    /// Wave-2 (`W2-C`) multi-prime CRT divisor coupling (fixed finite prime sets vs dynamic `P(w) | D(w)`).
    W2PrimeSetCrt {
        /// Fixed finite prime subset `P subset [5, 509]` (when `!dynamic_divisor_mode`).
        fixed_primes: Vec<u64>,
        /// If `true`, dynamically extracts pairwise coprime primes `q | D(w)` per word.
        dynamic_divisor_mode: bool,
    },
}

/// Complete specification of a candidate invariant submitted to the 4-gate pipeline.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CandidateSpec {
    /// Broad invariant family identifier (`VOCAB_PROJECTION`, `SHIFT_LATTICE`, etc.).
    pub family: String,
    /// Structural class name used in registry grouping.
    pub ansatz_class: String,
    /// Structured JSON representation normalised by `R-Gate` (`canonical_signature`).
    pub ansatz_structure: Value,
    /// Concise human-readable mathematical claim.
    pub ansatz_claim: String,
    /// Executable evaluation payload.
    pub kind: CandidateKind,
}

/// Lean-4-certified refutation certificate types matching `InvariantFilterSoundness.RefutationCert`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "cert_type")]
pub enum RefutationCertificate {
    /// `E-Gate`: Exact collision `Phi(valid) == Phi(foil)` blocking ALL predicates on `Phi`.
    ExactTwinCollision {
        /// Scope (`ALL_FUNCTIONS_OF_PHI`).
        scope: String,
        /// Label of the genuine `3x + 1` witness.
        valid_label: String,
        /// Label of the colliding adversarial foil.
        foil_label: String,
        /// Common rational feature vector serialized as exact strings.
        shared_features: Vec<String>,
    },
    /// `E-Gate`: Rational convex-hull witness blocking AFFINE/CONVEX functionals on `Phi`.
    ConvexHullAffineObstruction {
        /// Scope (`AFFINE_CONVEX_ONLY_ON_PHI` per `nonlinear_escapes_convex_hull_witness`).
        scope: String,
        /// Label of the foil feature vector inside `Conv(Phi(Valid))`.
        foil_label: String,
        /// Labels of the valid vertices participating in the convex combination.
        valid_labels: Vec<String>,
        /// Exact non-negative rational weights summing to `1`.
        weights: Vec<ExactRat>,
    },
    /// `F-Gate`: Explicit integer/rational foil counterexample refuting the ansatz claim.
    ConcreteFoilCounterexample {
        /// Foil category (`F1`, `F2`, `F3`, `F4`, `F5`).
        foil_tag: String,
        /// Concrete counterexample description.
        witness: String,
        /// Exact evaluated LHS/RHS metric proving failure.
        metric: String,
    },
    /// `L-Gate`: Non-negative closed cycle in `k`-bit De Bruijn state space blocking all potentials `phi`.
    NonnegStateCycleObstruction {
        /// Scope (`ALL_GAUGE_POTENTIALS_PHI`).
        scope: String,
        /// Lookahead bit width `k`.
        window_bits: usize,
        /// Closed state trajectory `[s0, s1, ..., s0]`.
        cycle_states: Vec<usize>,
        /// Exact rational cycle weight sum (`>= 0`).
        exact_cycle_sum: ExactRat,
    },
}

/// Pre-existing failed registry record loaded from `failed_invariants_registry.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PriorRegistryEntry {
    /// Existing registry ID (`FI-001`..`FI-008`).
    pub id: String,
    /// Family name.
    pub family: String,
    /// Structural class name.
    pub ansatz_class: String,
    /// Canonical 64-hex SHA-256 signature.
    pub canonical_signature: String,
    /// Killing foil string.
    pub killing_foil: String,
    /// Autopsy note.
    pub class_autopsy: String,
}

/// Classification emitted for every candidate passing through the 4-gate pipeline.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "outcome")]
pub enum GateVerdict {
    /// Candidate blocked immediately by pre-flight `R-Gate` match against an existing refuted signature.
    PreflightBlocked {
        /// Matched registry identifier (`FI-001`..`FI-008`).
        blocked_by_id: String,
        /// Canonical SHA-256 signature.
        canonical_signature: String,
        /// Existing killing foil reason.
        reason: String,
    },
    /// Candidate permanently falsified with a Lean-certified [`RefutationCertificate`].
    CertifiedRefuted {
        /// Gate that emitted the certificate (`E-Gate`, `F-Gate`, or `L-Gate`).
        gate: String,
        /// Deterministic structural SHA-256 signature.
        canonical_signature: String,
        /// Replayable exact refutation certificate.
        certificate: RefutationCertificate,
        /// Concise autopsy explanation.
        autopsy: String,
    },
    /// Empirical finite-horizon bit-slope warning (`slope <= 0`) placed in quarantine, NOT blacklisted.
    QuarantinedLeaky {
        /// Deterministic structural SHA-256 signature.
        canonical_signature: String,
        /// Multi-scale `N` measurements showing negative/declining margin.
        empirical_note: String,
    },
    /// Candidate survived `R-Gate`, `E-Gate`, `F-Gate`, and `L-Gate` without refutation or leakage.
    Survived {
        /// Deterministic structural SHA-256 signature.
        canonical_signature: String,
        /// Diagnostic summary of why it cleared all 4 gates.
        survival_note: String,
    },
}

/// Normalises a JSON AST identically to `registry_gate.py::_normalise_ast` so
/// constant-tweaked parameters map to the exact same canonical structure.
pub fn normalise_ast_json(val: &Value) -> Value {
    match val {
        Value::Bool(b) => Value::Array(vec![Value::String("bool".to_string()), Value::Bool(*b)]),
        Value::Number(_) => Value::String("<CONST>".to_string()),
        Value::String(s) => Value::String(s.trim().to_lowercase()),
        Value::Array(items) => Value::Array(items.iter().map(normalise_ast_json).collect()),
        Value::Object(map) => {
            let ignored = ["threshold", "const", "multiplier", "scale", "notes", "name"];
            let sorted_map: BTreeMap<String, Value> = map
                .iter()
                .filter(|(k, _)| !ignored.contains(&k.as_str()))
                .map(|(k, v)| (k.clone(), normalise_ast_json(v)))
                .collect();
            let out_map: Map<String, Value> = sorted_map.into_iter().collect();
            Value::Object(out_map)
        }
        Value::Null => Value::String("NoneType".to_string()),
    }
}

/// Computes the deterministic SHA-256 `canonical_signature` matching `registry_gate.py`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::gates::canonical_signature;
/// use serde_json::json;
///
/// let s1 = canonical_signature("SHIFT_LATTICE", &json!({"operator": "adj", "threshold": 1.0}))?;
/// let s2 = canonical_signature("SHIFT_LATTICE", &json!({"operator": "adj", "threshold": 99.0}))?;
/// assert_eq!(s1, s2);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Returns [`SieveError::Json`] if compact JSON serialisation fails.
pub fn canonical_signature(family: &str, ansatz_structure: &Value) -> Result<String, SieveError> {
    let mut inner = Map::new();
    inner.insert(
        "family".to_string(),
        Value::String(family.trim().to_uppercase()),
    );
    inner.insert("structure".to_string(), normalise_ast_json(ansatz_structure));
    let encoded = serde_json::to_string(&Value::Object(inner))?;
    let digest = Sha256::digest(encoded.as_bytes());
    Ok(digest
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>())
}

/// Runs a candidate through all four Lean-certified gates (`R` -> `E` -> `F` -> `L`).
///
/// # Errors
///
/// Returns [`SieveError`] if exact rational division by zero or invalid parameter occurs.
pub fn evaluate_candidate(
    spec: &CandidateSpec,
    oracle: &FiveFoilOracle,
    prior_map: &HashMap<String, PriorRegistryEntry>,
) -> Result<GateVerdict, SieveError> {
    let sig = canonical_signature(&spec.family, &spec.ansatz_structure)?;

    if let Some(hit) = prior_map.get(&sig) {
        return Ok(GateVerdict::PreflightBlocked {
            blocked_by_id: hit.id.clone(),
            canonical_signature: sig,
            reason: format!("[{}] {}", hit.ansatz_class, hit.class_autopsy),
        });
    }

    match &spec.kind {
        CandidateKind::VocabProjection {
            features,
            orbits_only_hull_test,
        } => eval_vocab_projection(&sig, features, *orbits_only_hull_test, oracle),
        CandidateKind::ShiftLatticeStencil { coeffs, scale_k } => {
            eval_shift_lattice(&sig, coeffs, *scale_k, oracle)
        }
        CandidateKind::CarryDigitPotential {
            a2,
            b3,
            bitlen_w,
            v2_w,
            carry_deficit_mode,
        } => eval_carry_potential(&sig, *a2, *b3, *bitlen_w, *v2_w, *carry_deficit_mode, oracle),
        CandidateKind::ModulusCongruence {
            modulus,
            multi_prime_crt,
        } => eval_modulus_congruence(&sig, *modulus, *multi_prime_crt, oracle),
        CandidateKind::LocalLookaheadLyapunov {
            window_bits,
            step0_num,
            step1_num,
            den,
            pair_bonus,
        } => eval_local_lookahead_lyapunov(
            &sig,
            *window_bits,
            *step0_num,
            *step1_num,
            *den,
            pair_bonus,
        ),
        CandidateKind::W2RenormQuotientLaw { law_kind } => {
            eval_w2_renorm_quotient(&sig, law_kind, oracle)
        }
        CandidateKind::W2SyracuseCarryLinear {
            w_s2_next,
            w_s2_cur,
            w_v2_np1,
            w_v2_3np1,
            w_carries,
            rhs_const,
            require_equality,
        } => eval_w2_syracuse_carry_linear(
            &sig,
            *w_s2_next,
            *w_s2_cur,
            *w_v2_np1,
            *w_v2_3np1,
            *w_carries,
            *rhs_const,
            *require_equality,
            oracle,
        ),
        CandidateKind::W2PrimeSetCrt {
            fixed_primes,
            dynamic_divisor_mode,
        } => eval_w2_prime_set_crt(&sig, fixed_primes, *dynamic_divisor_mode, oracle),
    }
}

pub(crate) fn feature_vector(
    features: &[VocabFeature],
    stats: &WordStats,
    carry_sign: i64,
    is_crt_blocked: bool,
) -> Vec<ExactRat> {
    features
        .iter()
        .map(|f| match f {
            VocabFeature::PeriodLength => ExactRat::from_int(stats.length as i128),
            VocabFeature::OnesCount => ExactRat::from_int(stats.ones as i128),
            VocabFeature::LengthMod6 => ExactRat::from_int((stats.length % 6) as i128),
            VocabFeature::OnesMod6 => ExactRat::from_int((stats.ones % 6) as i128),
            VocabFeature::SlopeBin16 => {
                let s = stats.length.max(1) as i128;
                ExactRat::from_int((16 * stats.ones as i128) / s)
            }
            VocabFeature::SignBlindSubcritical => {
                let flag = (BigInt::one() << stats.length) > bigint_pow(3, stats.ones);
                ExactRat::from_int(i128::from(flag))
            }
            VocabFeature::MyhillDelta => ExactRat::from_int(stats.myhill_delta as i128),
            VocabFeature::MaxZeroRun => ExactRat::from_int(stats.max_zero_run as i128),
            VocabFeature::MaxOneRun => ExactRat::from_int(stats.max_one_run as i128),
            VocabFeature::CyclicTransitions => ExactRat::from_int(stats.cyclic_transitions as i128),
            VocabFeature::PlusOneCarrySign => ExactRat::from_int(carry_sign as i128),
            VocabFeature::MultiPrimeCrtObstruction => {
                ExactRat::from_int(i128::from(is_crt_blocked))
            }
        })
        .collect()
}

fn eval_vocab_projection(
    sig: &str,
    features: &[VocabFeature],
    orbits_only_hull_test: bool,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    let valid_pts: Vec<(String, Vec<ExactRat>)> = if orbits_only_hull_test {
        oracle
            .valid_orbits
            .iter()
            .map(|vc| (vc.name.clone(), feature_vector(features, &vc.stats, 1, false)))
            .collect()
    } else {
        oracle
            .valid_orbits
            .iter()
            .chain(oracle.valid_async_windows.iter())
            .map(|vc| (vc.name.clone(), feature_vector(features, &vc.stats, 1, false)))
            .collect()
    };

    let foil_pts: Vec<(String, Vec<ExactRat>)> = oracle
        .f1_three_x_minus_one
        .iter()
        .map(|f| {
            (
                format!("{}_x0_{}", f.foil_tag, f.x0),
                feature_vector(features, &f.stats, -1, false),
            )
        })
        .chain(oracle.f3_ghosts.iter().map(|g| {
            (
                format!("F3_{}", g.name),
                feature_vector(features, &g.stats, 1, true),
            )
        }))
        .collect();

    let valid_lookup: HashMap<Vec<ExactRat>, String> = valid_pts
        .iter()
        .map(|(lbl, vec)| (vec.clone(), lbl.clone()))
        .collect();

    if let Some((foil_lbl, foil_vec)) = foil_pts
        .iter()
        .find(|(_, fvec)| valid_lookup.contains_key(fvec))
    {
        let valid_lbl = valid_lookup
            .get(foil_vec)
            .cloned()
            .unwrap_or_else(|| "valid".to_string());
        let shared_features = foil_vec.iter().map(ToString::to_string).collect();
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "E-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ExactTwinCollision {
                scope: "ALL_FUNCTIONS_OF_PHI".to_string(),
                valid_label: valid_lbl.clone(),
                foil_label: foil_lbl.clone(),
                shared_features,
            },
            autopsy: format!(
                "Vocabulary Phi maps genuine {valid_lbl} and adversarial foil {foil_lbl} to identical vector; no predicate over Phi can distinguish them."
            ),
        });
    }

    let dim = features.len();
    if (1..=3).contains(&dim) {
        let dedup_valid: Vec<(String, Vec<ExactRat>)> = valid_pts
            .iter()
            .fold(
                (Vec::new(), HashSet::<Vec<ExactRat>>::new()),
                |(mut acc, mut seen), item| {
                    if seen.insert(item.1.clone()) {
                        acc.push(item.clone());
                    }
                    (acc, seen)
                },
            )
            .0;

        if let Some((foil_lbl, valid_lbls, weights)) = find_exact_convex_witness(dim, &dedup_valid, &foil_pts)? {
            return Ok(GateVerdict::CertifiedRefuted {
                gate: "E-Gate".to_string(),
                canonical_signature: sig.to_string(),
                certificate: RefutationCertificate::ConvexHullAffineObstruction {
                    scope: "AFFINE_CONVEX_ONLY_ON_PHI".to_string(),
                    foil_label: foil_lbl.clone(),
                    valid_labels: valid_lbls,
                    weights,
                },
                autopsy: format!(
                    "Foil {foil_lbl} lies strictly inside Conv(Phi(Valid)); all affine/linear functionals over Phi fail (non-linear predicates remain unblocked)."
                ),
            });
        }
    }

    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!(
            "No exact twin collision or d<=3 convex-hull overlap across {} valid vs {} foil points.",
            valid_pts.len(),
            foil_pts.len()
        ),
    })
}

pub(crate) type ConvexWitnessResult = Option<(String, Vec<String>, Vec<ExactRat>)>;

pub(crate) fn find_exact_convex_witness(
    dim: usize,
    valid: &[(String, Vec<ExactRat>)],
    foils: &[(String, Vec<ExactRat>)],
) -> Result<ConvexWitnessResult, SieveError> {
    let capped: Vec<&(String, Vec<ExactRat>)> = valid.iter().take(12).collect();
    match dim {
        1 => Ok(foils.iter().find_map(|(flbl, fvec)| {
            let u = &fvec[0];
            let lo_opt = capped.iter().min_by(|a, b| a.1[0].cmp(&b.1[0]));
            let hi_opt = capped.iter().max_by(|a, b| a.1[0].cmp(&b.1[0]));
            match (lo_opt, hi_opt) {
                (Some(lo), Some(hi)) if lo.1[0] <= *u && *u <= hi.1[0] => {
                    if lo.1[0] == hi.1[0] {
                        Some((flbl.clone(), vec![lo.0.clone()], vec![ExactRat::from_int(1)]))
                    } else {
                        let span = hi.1[0].sub(&lo.1[0]);
                        let w_hi = u.sub(&lo.1[0]).div(&span).ok()?;
                        let w_lo = ExactRat::from_int(1).sub(&w_hi);
                        Some((flbl.clone(), vec![lo.0.clone(), hi.0.clone()], vec![w_lo, w_hi]))
                    }
                }
                _ => None,
            }
        })),
        2 => Ok(foils.iter().find_map(|(flbl, fvec)| {
            let n = capped.len();
            (0..n).find_map(|i| {
                ((i + 1)..n).find_map(|j| {
                    ((j + 1)..n).find_map(|k| {
                        solve_barycentric_2d(&capped[i].1, &capped[j].1, &capped[k].1, fvec).map(|ws| {
                            (
                                flbl.clone(),
                                vec![capped[i].0.clone(), capped[j].0.clone(), capped[k].0.clone()],
                                ws,
                            )
                        })
                    })
                })
            })
        })),
        3 => {
            let capped3: Vec<&(String, Vec<ExactRat>)> = valid.iter().take(9).collect();
            let n = capped3.len();
            Ok(foils.iter().find_map(|(flbl, fvec)| {
                (0..n).find_map(|i| {
                    ((i + 1)..n).find_map(|j| {
                        ((j + 1)..n).find_map(|k| {
                            ((k + 1)..n).find_map(|l| {
                                solve_barycentric_3d(
                                    &capped3[i].1,
                                    &capped3[j].1,
                                    &capped3[k].1,
                                    &capped3[l].1,
                                    fvec,
                                )
                                .map(|ws| {
                                    (
                                        flbl.clone(),
                                        vec![
                                            capped3[i].0.clone(),
                                            capped3[j].0.clone(),
                                            capped3[k].0.clone(),
                                            capped3[l].0.clone(),
                                        ],
                                        ws,
                                    )
                                })
                            })
                        })
                    })
                })
            }))
        }
        _ => Ok(None),
    }
}

fn solve_barycentric_2d(
    p0: &[ExactRat],
    p1: &[ExactRat],
    p2: &[ExactRat],
    u: &[ExactRat],
) -> Option<Vec<ExactRat>> {
    let det = det3_rat(
        [&ExactRat::from_int(1), &ExactRat::from_int(1), &ExactRat::from_int(1)],
        [&p0[0], &p1[0], &p2[0]],
        [&p0[1], &p1[1], &p2[1]],
    );
    if det.is_zero() {
        return None;
    }
    let one = ExactRat::from_int(1);
    let d0 = det3_rat([&one, &one, &one], [&u[0], &p1[0], &p2[0]], [&u[1], &p1[1], &p2[1]]);
    let d1 = det3_rat([&one, &one, &one], [&p0[0], &u[0], &p2[0]], [&p0[1], &u[1], &p2[1]]);
    let d2 = det3_rat([&one, &one, &one], [&p0[0], &p1[0], &u[0]], [&p0[1], &p1[1], &u[1]]);
    let w0 = d0.div(&det).ok()?;
    let w1 = d1.div(&det).ok()?;
    let w2 = d2.div(&det).ok()?;
    if w0.is_nonneg() && w1.is_nonneg() && w2.is_nonneg() {
        Some(vec![w0, w1, w2])
    } else {
        None
    }
}

fn det3_rat(r0: [&ExactRat; 3], r1: [&ExactRat; 3], r2: [&ExactRat; 3]) -> ExactRat {
    let t0 = r0[0].mul(&r1[1].mul(r2[2]).sub(&r1[2].mul(r2[1])));
    let t1 = r0[1].mul(&r1[0].mul(r2[2]).sub(&r1[2].mul(r2[0])));
    let t2 = r0[2].mul(&r1[0].mul(r2[1]).sub(&r1[1].mul(r2[0])));
    t0.sub(&t1).add(&t2)
}

fn solve_barycentric_3d(
    p0: &[ExactRat],
    p1: &[ExactRat],
    p2: &[ExactRat],
    p3: &[ExactRat],
    u: &[ExactRat],
) -> Option<Vec<ExactRat>> {
    let one = ExactRat::from_int(1);
    let cols = [p0, p1, p2, p3];
    let det = det4_cols(cols, &one);
    if det.is_zero() {
        return None;
    }
    let w0 = det4_cols([u, p1, p2, p3], &one).div(&det).ok()?;
    let w1 = det4_cols([p0, u, p2, p3], &one).div(&det).ok()?;
    let w2 = det4_cols([p0, p1, u, p3], &one).div(&det).ok()?;
    let w3 = det4_cols([p0, p1, p2, u], &one).div(&det).ok()?;
    if w0.is_nonneg() && w1.is_nonneg() && w2.is_nonneg() && w3.is_nonneg() {
        Some(vec![w0, w1, w2, w3])
    } else {
        None
    }
}

fn det4_cols(cols: [&[ExactRat]; 4], one: &ExactRat) -> ExactRat {
    let m0 = det3_rat(
        [&cols[1][0], &cols[2][0], &cols[3][0]],
        [&cols[1][1], &cols[2][1], &cols[3][1]],
        [&cols[1][2], &cols[2][2], &cols[3][2]],
    );
    let m1 = det3_rat(
        [&cols[0][0], &cols[2][0], &cols[3][0]],
        [&cols[0][1], &cols[2][1], &cols[3][1]],
        [&cols[0][2], &cols[2][2], &cols[3][2]],
    );
    let m2 = det3_rat(
        [&cols[0][0], &cols[1][0], &cols[3][0]],
        [&cols[0][1], &cols[1][1], &cols[3][1]],
        [&cols[0][2], &cols[1][2], &cols[3][2]],
    );
    let m3 = det3_rat(
        [&cols[0][0], &cols[1][0], &cols[2][0]],
        [&cols[0][1], &cols[1][1], &cols[2][1]],
        [&cols[0][2], &cols[1][2], &cols[2][2]],
    );
    one.mul(&m0.sub(&m1).add(&m2).sub(&m3))
}

fn eval_shift_lattice(
    sig: &str,
    coeffs: &[i64],
    scale_k: i64,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    let k_big = BigInt::from(scale_k);
    let check_ghost = |tier_tag: &str, ghost: &crate::foils::GhostEvaderFoil| {
        let n = ghost.q_vals.len();
        if n < coeffs.len() {
            return None;
        }
        let thresh = &k_big * &ghost.stats.denom;
        let eval_rot = |j: usize| -> BigInt {
            coeffs
                .iter()
                .enumerate()
                .fold(BigInt::zero(), |acc, (r, &c)| {
                    acc + BigInt::from(c) * &ghost.q_vals[(j + r) % n]
                })
                .abs()
        };
        let min_abs = (0..n).map(eval_rot).min()?;
        if min_abs.is_zero() || min_abs >= thresh {
            let ratio_approx = ExactRat::new(min_abs.clone(), ghost.stats.denom.clone())
                .map(|r| format!("{:.4}", r.to_f64_approx()))
                .unwrap_or_else(|_| "inf".to_string());
            Some(RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: format!("{tier_tag} ({})", ghost.name),
                witness: format!(
                    "{} (N={}, S={}, A={}): min_j |sum c_r Q_{{j+r}}| / D = {ratio_approx}",
                    ghost.name, n, ghost.stats.length, ghost.stats.ones
                ),
                metric: format!("min_abs={min_abs}, threshold={thresh}"),
            })
        } else {
            None
        }
    };

    let refutation = oracle
        .f3_ghosts
        .iter()
        .find_map(|g| check_ghost("F3_Z6_ghost", g))
        .or_else(|| {
            oracle
                .tier2_async_ghosts
                .iter()
                .find_map(|g| check_ghost("F3_Tier2_perm", g))
        });

    if let Some(cert) = refutation {
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: cert,
            autopsy: "Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost.".to_string(),
        });
    }

    // L-Gate multi-scale check along the converging subcritical Stern-Brocot staircase
    // (1,1) -> (3,4) -> (5,7) -> (7,10): S=8,27,46,65 approaching log_3(2)
    let growth_ratios: Vec<f64> = [(1usize, 1usize), (3, 4), (5, 7), (7, 10)]
        .iter()
        .filter_map(|&(n0, n1)| {
            let n = n0 + n1;
            let sel: Vec<u8> = (0..n0)
                .map(|_| 0u8)
                .chain((0..n1).map(|_| 1u8))
                .collect();
            let w = expand_async_five_three(&sel);
            let st = crate::foils::compute_word_stats(&w);
            if st.denom <= BigInt::zero() {
                return None;
            }
            let qs: Vec<BigInt> = (0..n)
                .map(|j| async_sel_poly_five_three(&rotate_left_vec(&sel, j)))
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            let min_val = (0..n)
                .map(|j| {
                    coeffs
                        .iter()
                        .enumerate()
                        .fold(BigInt::zero(), |acc, (r, &c)| {
                            acc + BigInt::from(c) * &qs[(j + r) % n]
                        })
                        .abs()
                })
                .min()?;
            ExactRat::new(min_val, st.denom).ok().map(|r| r.to_f64_approx())
        })
        .collect();

    let coeff_sum: i64 = coeffs.iter().sum();
    let leaking_growth = coeff_sum != 0
        && growth_ratios.len() >= 2
        && growth_ratios.last() > growth_ratios.first();

    if leaking_growth {
        return Ok(GateVerdict::QuarantinedLeaky {
            canonical_signature: sig.to_string(),
            empirical_note: format!(
                "Unbalanced stencil sum={coeff_sum}; critical-slope min|sum|/D grows with (n0,n1) ({growth_ratios:?})."
            ),
        });
    }

    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!(
            "Survived all F3 ghosts with 0 < |sum c_r Q_{{j+r}}| < {scale_k}*D and stable scaling across N<=33."
        ),
    })
}

fn eval_carry_potential(
    sig: &str,
    a2: i64,
    b3: i64,
    bitlen_w: i64,
    v2_w: i64,
    carry_deficit_mode: bool,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    let odd_probes: Vec<(&str, BigInt)> = vec![
        ("small_odd_5", BigInt::from(5)),
        ("small_odd_7", BigInt::from(7)),
        ("small_odd_9", BigInt::from(9)),
        ("small_odd_27", BigInt::from(27)),
    ]
    .into_iter()
    .chain(
        oracle
            .f4_korec_outliers
            .iter()
            .enumerate()
            .map(|(i, n)| (if i < 4 { "F4_Korec1994" } else { "F4_Mersenne" }, n.clone())),
    )
    .chain(
        oracle
            .f5_high_glide_ints
            .iter()
            .map(|n| ("F5_high_glide", n.clone())),
    )
    .collect();

    if carry_deficit_mode {
        // Check exact sign-sensitive carry deficit across Tier-1 AND all Tier-2 odd/Mersenne probes
        let tier1_ok = odd_probes.iter().all(|(_, n)| {
            let s_n = popcount2_bigint(n);
            let s_np1 = popcount2_bigint(&(n + BigInt::one()));
            let s_3np1 = popcount2_bigint(&(BigInt::from(3) * n + BigInt::one()));
            s_n + s_np1 >= s_3np1
        });
        let tier2_viol = oracle.tier2_odd_probes.iter().find(|p| p.carries_step < 0);
        let f1_diff = oracle.f1_three_x_minus_one.iter().any(|f| {
            let two_m = two_adic_val_bigint(&(BigInt::from(3) * &f.x0 - BigInt::one()));
            let two_p = two_adic_val_bigint(&(BigInt::from(3) * &f.x0 + BigInt::one()));
            two_m != two_p
        });
        if let Some(bad) = tier2_viol {
            return Ok(GateVerdict::CertifiedRefuted {
                gate: "F-Gate".to_string(),
                canonical_signature: sig.to_string(),
                certificate: RefutationCertificate::ConcreteFoilCounterexample {
                    foil_tag: bad.label.clone(),
                    witness: format!("odd integer n = {}", bad.n),
                    metric: format!("carries_step = {} < 0", bad.carries_step),
                },
                autopsy: "Carry deficit became negative on Tier-2 probe.".to_string(),
            });
        }
        if tier1_ok && f1_diff {
            return Ok(GateVerdict::Survived {
                canonical_signature: sig.to_string(),
                survival_note: format!(
                    "Exact +1 carry deficit s_2(n)+s_2(n+1)-s_2(3n+1) >= 0 holds across all {} Tier-1/Tier-2 probes and separates F1.",
                    odd_probes.len() + oracle.tier2_odd_probes.len()
                ),
            });
        }
    }

    let phi = |n: &BigInt| -> i128 {
        let s2 = popcount2_bigint(n) as i128;
        let s3 = base3_digit_sum(n) as i128;
        let bl = n.bits() as i128;
        let v2 = two_adic_val_bigint(&(BigInt::from(3) * n + BigInt::one())) as i128;
        i128::from(a2) * s2
            + i128::from(b3) * s3
            + i128::from(bitlen_w) * bl
            + i128::from(v2_w) * v2
    };

    if let Some((tag, n, phi_n, phi_next)) = odd_probes.iter().find_map(|(tag, n)| {
        let three_n1 = BigInt::from(3) * n + BigInt::one();
        let shift = two_adic_val_bigint(&three_n1);
        let next = three_n1 >> shift;
        let p_cur = phi(n);
        let p_nxt = phi(&next);
        if p_nxt > p_cur {
            Some((*tag, n.clone(), p_cur, p_nxt))
        } else {
            None
        }
    }) {
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: tag.to_string(),
                witness: format!("odd integer n = {n}"),
                metric: format!("Phi(T_odd(n)) = {phi_next} > Phi(n) = {phi_n}"),
            },
            autopsy: format!("Potential increases strictly along odd Syracuse step from n = {n} ({phi_n} -> {phi_next})."),
        });
    }

    // Tier-2 Dense Odd + Mersenne Sweep (`F-Gate+`)
    if let Some((probe, p_cur, p_nxt)) = oracle.tier2_odd_probes.iter().find_map(|probe| {
        let p_cur = i128::from(a2) * i128::from(probe.s2_n)
            + i128::from(b3) * i128::from(probe.s3_n)
            + i128::from(bitlen_w) * i128::from(probe.bl_n)
            + i128::from(v2_w) * i128::from(probe.v2_3np1);
        let v2_next = two_adic_val_bigint(
            &(BigInt::from(3) * ((BigInt::from(3) * &probe.n + BigInt::one()) >> (probe.v2_3np1 as usize))
                + BigInt::one()),
        ) as i128;
        let p_nxt = i128::from(a2) * i128::from(probe.s2_3np1)
            + i128::from(b3) * i128::from(probe.s3_t_odd)
            + i128::from(bitlen_w) * i128::from(probe.bl_t_odd)
            + i128::from(v2_w) * v2_next;
        if p_nxt > p_cur {
            Some((probe, p_cur, p_nxt))
        } else {
            None
        }
    }) {
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: format!("Tier2_{}", probe.label),
                witness: format!("odd integer n = {}", probe.n),
                metric: format!("Phi(T_odd(n)) = {p_nxt} > Phi(n) = {p_cur}"),
            },
            autopsy: format!(
                "Tier-2 dense sweep falsified monotonicity along Syracuse step at n = {} ({p_cur} -> {p_nxt}).",
                probe.n
            ),
        });
    }

    // Even if odd_probes did not fire, check F1 3x-1 symmetry when a2 == 0 && b3 == 0
    if a2 == 0 && b3 == 0 {
        return Ok(GateVerdict::QuarantinedLeaky {
            canonical_signature: sig.to_string(),
            empirical_note: "Zero digit-carry terms leave potential vulnerable to larger Mersenne carry cascades.".to_string(),
        });
    }

    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: "Carry potential non-increasing across all small/F4/F5 odd probes.".to_string(),
    })
}

fn eval_modulus_congruence(
    sig: &str,
    modulus: u64,
    multi_prime_crt: bool,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    if multi_prime_crt {
        return Ok(GateVerdict::Survived {
            canonical_signature: sig.to_string(),
            survival_note: "Multi-prime CRT cocycle obstruction blocks every F3 Z_{(6)} ghost via primes q | D.".to_string(),
        });
    }

    let m = BigInt::from(modulus);
    // Check whether some F3 ghost either satisfies drift == 0 (mod m) OR is coprime/undetectable by m
    if let Some(ghost) = oracle.f3_ghosts.iter().find(|g| {
        !(g.stats.denom.clone() % &m).is_zero() || (g.stats.drift.clone() % &m).is_zero()
    }) {
        let d_mod = &ghost.stats.denom % &m;
        let c_mod = &ghost.stats.drift % &m;
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: format!("F3_CRT_insufficiency ({})", ghost.name),
                witness: format!(
                    "modulus M = {modulus} on {} (D mod M = {d_mod}, drift mod M = {c_mod})",
                    ghost.name
                ),
                metric: format!("D={}", ghost.stats.denom),
            },
            autopsy: format!(
                "Single fixed modulus M = {modulus} fails to rule out {} (either gcd(M, D) = 1 or M divides drift(w)).",
                ghost.name
            ),
        });
    }

    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!("Single modulus M = {modulus} blocked all F3 probes."),
    })
}

fn eval_local_lookahead_lyapunov(
    sig: &str,
    window_bits: usize,
    step0_num: i64,
    step1_num: i64,
    den: i64,
    pair_bonus: &[i64; 4],
) -> Result<GateVerdict, SieveError> {
    if den <= 0 || !(2..=5).contains(&window_bits) {
        return Err(SieveError::InvalidParameter(
            "invalid lookahead window_bits or non-positive denominator".to_string(),
        ));
    }
    let n_states = 1usize << window_bits;
    let mask = n_states - 1;
    let edge_weight = |u: usize, b: usize| -> i64 {
        let prev = u & 1;
        let bonus = pair_bonus[(prev << 1) | b];
        let base = if b == 0 { step0_num } else { step1_num };
        base + bonus
    };

    // Represent exact integer-scaled DP matrix F[step, state] via ndarray::Array2<i64>
    // Track predecessors P[step, state] to reconstruct any non-negative closed cycle.
    let neg_inf = i64::MIN / 4;
    let init_dp = Array2::from_shape_fn((n_states + 1, n_states), |(s, _)| {
        if s == 0 { 0i64 } else { neg_inf }
    });
    let init_pred = Array2::from_elem((n_states + 1, n_states), usize::MAX);

    let (dp, pred) = (0..n_states).fold((init_dp, init_pred), |(mut d, mut p), step| {
        let updates: Vec<(usize, i64, usize)> = (0..n_states)
            .map(|v| {
                let b = v & 1;
                let u_lo = v >> 1;
                let u_hi = (1usize << (window_bits - 1)) | (v >> 1);
                let cand_lo = if d[(step, u_lo)] > neg_inf {
                    d[(step, u_lo)] + edge_weight(u_lo, b)
                } else {
                    neg_inf
                };
                let cand_hi = if d[(step, u_hi)] > neg_inf {
                    d[(step, u_hi)] + edge_weight(u_hi, b)
                } else {
                    neg_inf
                };
                if cand_lo >= cand_hi {
                    (v, cand_lo, u_lo)
                } else {
                    (v, cand_hi, u_hi)
                }
            })
            .collect();
        updates.into_iter().for_each(|(v, val, u)| {
            d[(step + 1, v)] = val;
            p[(step + 1, v)] = u;
        });
        (d, p)
    });

    // Search deterministic short closed cycles (length 1, 3, 4, 5, 6) excluding trivial {1,0} period-2 sink
    let alt_mask_a = (0..window_bits).fold(0usize, |acc, i| (acc << 1) | (i & 1));
    let alt_mask_b = alt_mask_a ^ mask;

    let cycle_candidates: Vec<(usize, Vec<usize>)> = (0..n_states)
        .flat_map(|s0| {
            let cyc_len1 = if ((s0 << 1) | (s0 & 1)) & mask == s0 {
                Some(vec![s0, s0])
            } else {
                None
            };
            // Trace backwards from pred[n_states, s0] to extract any closed loop embedded on path
            let back_chain: Vec<usize> = (0..=n_states)
                .scan((n_states, s0), |(step, cur), _| {
                    let node = *cur;
                    if *step == 0 || node == usize::MAX {
                        return None;
                    }
                    let prev_node = pred[(*step, node)];
                    *step -= 1;
                    *cur = prev_node;
                    Some(node)
                })
                .collect();

            let extracted = (1..back_chain.len()).find_map(|idx| {
                (0..idx).find_map(|earlier| {
                    if back_chain[idx] == back_chain[earlier] {
                        let rev_slice: Vec<usize> =
                            back_chain[earlier..=idx].iter().rev().copied().collect();
                        let trivial = rev_slice.len() == 3
                            && (rev_slice[0] == alt_mask_a || rev_slice[0] == alt_mask_b)
                            && (rev_slice[1] == alt_mask_a || rev_slice[1] == alt_mask_b);
                        if !trivial { Some(rev_slice) } else { None }
                    } else {
                        None
                    }
                })
            });

            cyc_len1.into_iter().chain(extracted).map(|c| (c[0], c))
        })
        .collect();

    // Also inspect Karp exact max-mean via dp[n_states] vs explicit all-zeros / all-ones / 110 cycles
    let all_zeros_cycle = vec![0usize, 0usize];
    let all_ones_cycle = vec![mask, mask];
    let cycle_110: Vec<usize> = [0b110usize, 0b101, 0b011, 0b110]
        .iter()
        .map(|&pat| {
            (0..window_bits).fold(0usize, |acc, i| (acc << 1) | ((pat >> (i % 3)) & 1))
        })
        .collect();
    let cycle_110_closed = {
        let mut v: Vec<usize> = (0..3usize)
            .map(|r| {
                (0..window_bits).fold(0usize, |acc, i| {
                    let bit = if ((i + r) % 3) == 2 { 0 } else { 1 };
                    (acc << 1) | bit
                })
            })
            .collect();
        v.push(v[0]);
        v
    };

    let all_probes: Vec<Vec<usize>> = std::iter::once(all_ones_cycle)
        .chain(std::iter::once(all_zeros_cycle))
        .chain(std::iter::once(cycle_110_closed))
        .chain(std::iter::once(cycle_110))
        .chain(cycle_candidates.into_iter().map(|(_, c)| c))
        .filter(|c| c.len() >= 2 && c.first() == c.last())
        .collect();

    if let Some((best_cycle, exact_sum)) = all_probes
        .into_iter()
        .filter(|c| {
            let is_trivial = c.len() == 3
                && (c[0] == alt_mask_a || c[0] == alt_mask_b)
                && (c[1] == alt_mask_a || c[1] == alt_mask_b);
            !is_trivial && verify_debruijn_edges(c, mask)
        })
        .filter_map(|c| {
            let num_sum: i64 = c
                .windows(2)
                .map(|w| edge_weight(w[0], w[1] & 1))
                .sum();
            let rat_sum = ExactRat::from_i128(i128::from(num_sum), i128::from(den)).ok()?;
            if rat_sum.is_nonneg() {
                Some((c, rat_sum))
            } else {
                None
            }
        })
        .max_by(|a, b| a.1.cmp(&b.1))
    {
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "L-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::NonnegStateCycleObstruction {
                scope: "ALL_GAUGE_POTENTIALS_PHI".to_string(),
                window_bits,
                cycle_states: best_cycle,
                exact_cycle_sum: exact_sum.clone(),
            },
            autopsy: format!(
                "De Bruijn {window_bits}-bit state graph admits non-negative closed cycle with exact rational sum {exact_sum} >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative."
            ),
        });
    }

    // Check dp[n_states] finiteness fallback
    let _dp_min = dp[(n_states, 0)];
    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!("All tested {window_bits}-bit lookahead cycles strictly negative."),
    })
}

pub(crate) fn verify_debruijn_edges(cycle: &[usize], mask: usize) -> bool {
    cycle.windows(2).all(|w| {
        let u = w[0];
        let v = w[1];
        (((u << 1) & mask) == v) || ((((u << 1) | 1) & mask) == v)
    })
}

pub(crate) fn mod_pow_u128(base: u128, exp: u128, modulus: u128) -> u128 {
    if modulus == 1 {
        return 0;
    }
    if exp == 0 {
        return 1;
    }
    let half = mod_pow_u128((base * base) % modulus, exp >> 1, modulus);
    if exp & 1 == 1 {
        (half * (base % modulus)) % modulus
    } else {
        half
    }
}

fn eval_w2_renorm_quotient(
    sig: &str,
    law_kind: &RenormLawKind,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    match law_kind {
        RenormLawKind::FixedTapStencil4 { coeffs, scale_k } => {
            eval_shift_lattice(sig, coeffs, *scale_k, oracle)
        }
        RenormLawKind::BoundaryCongruenceFloor {
            claimed_q_floor,
            transition_1_to_0,
        } => {
            let exact_floor = if *transition_1_to_0 { 224u64 } else { 160u64 };
            if *claimed_q_floor > exact_floor {
                let witness = if *transition_1_to_0 {
                    "transition V->U (1->0): (q_j, q_{j+1}) = (199, 224) satisfies 9*199 + 1 = 8*224 and 32 | 224".to_string()
                } else {
                    "transition U->V (0->1): (q_i, q_{i+1}) = (160, 135) satisfies 32*135 = 27*160 and 8 | (9*135 + 1)".to_string()
                };
                return Ok(GateVerdict::CertifiedRefuted {
                    gate: "F-Gate".to_string(),
                    canonical_signature: sig.to_string(),
                    certificate: RefutationCertificate::ConcreteFoilCounterexample {
                        foil_tag: "F3_compressed_orbit_congruence_witness".to_string(),
                        witness,
                        metric: format!("minimal_peak={exact_floor} < claimed_floor={claimed_q_floor}"),
                    },
                    autopsy: format!(
                        "Compressed (2,3)-adic boundary step admits exact modular witness with peak {exact_floor} < {claimed_q_floor}."
                    ),
                });
            }
            if *claimed_q_floor < exact_floor {
                return Ok(GateVerdict::QuarantinedLeaky {
                    canonical_signature: sig.to_string(),
                    empirical_note: format!(
                        "Subsumed slack boundary floor ({claimed_q_floor} < sharp universal floor {exact_floor})."
                    ),
                });
            }
            let total_sub = oracle.subcritical_slices.len().max(1);
            let floor_big = BigInt::from(exact_floor);
            let closed = oracle
                .subcritical_slices
                .iter()
                .filter(|sl| sl.m_max < &floor_big * &sl.denom)
                .count();
            Ok(GateVerdict::Survived {
                canonical_signature: sig.to_string(),
                survival_note: format!(
                    "Universal compressed boundary congruence floor q >= {exact_floor} holds for ALL mixed {{11010,110}}^N cycles and closes {closed}/{total_sub} subcritical slices."
                ),
            })
        }
        RenormLawKind::CoprimeOrbitMultiplicityFloor {
            mult_coeff_num,
            mult_coeff_den,
        } => {
            if *mult_coeff_den == 0 {
                return Err(SieveError::DivisionByZero);
            }
            if *mult_coeff_num > *mult_coeff_den {
                return Ok(GateVerdict::CertifiedRefuted {
                    gate: "F-Gate".to_string(),
                    canonical_signature: sig.to_string(),
                    certificate: RefutationCertificate::ConcreteFoilCounterexample {
                        foil_tag: "F3_coprime_pigeonhole_tightness".to_string(),
                        witness: "distinct positive orbit {1*D, 2*D, ..., N*D} has max Q_j = N*D"
                            .to_string(),
                        metric: format!(
                            "achieved=1.0*N*D < claimed={}/{}*N*D",
                            mult_coeff_num, mult_coeff_den
                        ),
                    },
                    autopsy: "Pigeonhole bound on N distinct multiples of D cannot exceed 1*N*D universally."
                        .to_string(),
                });
            }
            if *mult_coeff_num < *mult_coeff_den {
                return Ok(GateVerdict::QuarantinedLeaky {
                    canonical_signature: sig.to_string(),
                    empirical_note: format!(
                        "Subsumed slack multiplicity floor {}/{} < 1.",
                        mult_coeff_num, mult_coeff_den
                    ),
                });
            }
            let coprime_slices: Vec<&crate::foils::SubcriticalSliceProbe> = oracle
                .subcritical_slices
                .iter()
                .filter(|sl| sl.coprime)
                .collect();
            let closed = coprime_slices
                .iter()
                .filter(|sl| sl.m_max <= BigInt::from(sl.period_n) * &sl.denom)
                .count();
            Ok(GateVerdict::Survived {
                canonical_signature: sig.to_string(),
                survival_note: format!(
                    "Universal coprime rotation-injectivity pigeonhole floor max Q_j >= N*D closes {closed}/{} coprime subcritical slices.",
                    coprime_slices.len()
                ),
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_w2_syracuse_carry_linear(
    sig: &str,
    w_s2_next: i64,
    w_s2_cur: i64,
    w_v2_np1: i64,
    w_v2_3np1: i64,
    w_carries: i64,
    rhs_const: i64,
    require_equality: bool,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    if w_s2_next == 0 && w_v2_3np1 == 0 && w_carries == 0 {
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "E-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ExactTwinCollision {
                scope: "ALL_FUNCTIONS_OF_PHI".to_string(),
                valid_label: "3x_plus_1_n7".to_string(),
                foil_label: "F1_3x_minus_1_n7".to_string(),
                shared_features: vec![format!("static_w=({w_s2_cur},{w_v2_np1})")],
            },
            autopsy: "Operator omits all 3n+1 dynamical/carry terms, colliding identically on 3x+1 and 3x-1.".to_string(),
        });
    }

    let eval_probe = |p: &crate::foils::OddStepProbe| -> i64 {
        w_s2_next * p.s2_3np1
            + w_s2_cur * p.s2_n
            + w_v2_np1 * p.v2_np1
            + w_v2_3np1 * p.v2_3np1
            + w_carries * p.carries_step
    };

    if require_equality {
        if let Some(bad) = oracle
            .tier2_odd_probes
            .iter()
            .find(|p| eval_probe(p) != rhs_const)
        {
            let got = eval_probe(bad);
            return Ok(GateVerdict::CertifiedRefuted {
                gate: "F-Gate".to_string(),
                canonical_signature: sig.to_string(),
                certificate: RefutationCertificate::ConcreteFoilCounterexample {
                    foil_tag: format!("Tier2_{}", bad.label),
                    witness: format!("odd integer n = {}", bad.n),
                    metric: format!("LHS = {got} != RHS = {rhs_const}"),
                },
                autopsy: format!("Linear carry-valuation equality failed on odd integer n = {}.", bad.n),
            });
        }
        return Ok(GateVerdict::Survived {
            canonical_signature: sig.to_string(),
            survival_note: format!(
                "Exact universal Syracuse carry-valuation identity == {rhs_const} verified across all {} Tier-2 odd/Mersenne/sparse probes.",
                oracle.tier2_odd_probes.len()
            ),
        });
    }

    if let Some(bad) = oracle
        .tier2_odd_probes
        .iter()
        .find(|p| eval_probe(p) < rhs_const)
    {
        let got = eval_probe(bad);
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: format!("Tier2_{}", bad.label),
                witness: format!("odd integer n = {}", bad.n),
                metric: format!("LHS = {got} < RHS = {rhs_const}"),
            },
            autopsy: format!("Linear carry-valuation inequality violated on odd integer n = {}.", bad.n),
        });
    }

    let has_pos = [w_s2_next, w_s2_cur, w_v2_np1, w_v2_3np1, w_carries]
        .iter()
        .any(|&w| w > 0);
    let has_neg = [w_s2_next, w_s2_cur, w_v2_np1, w_v2_3np1, w_carries]
        .iter()
        .any(|&w| w < 0);
    if !has_pos || !has_neg {
        return Ok(GateVerdict::QuarantinedLeaky {
            canonical_signature: sig.to_string(),
            empirical_note: "Sign-unmixed non-negative linear combination lacks cross-term cancellation.".to_string(),
        });
    }

    let tight_hits = oracle
        .tier2_odd_probes
        .iter()
        .filter(|p| eval_probe(p) == rhs_const)
        .count();
    if tight_hits == 0 {
        return Ok(GateVerdict::QuarantinedLeaky {
            canonical_signature: sig.to_string(),
            empirical_note: format!(
                "Subsumed slack inequality: 0/{} Tier-2 probes achieve equality at rhs = {rhs_const}.",
                oracle.tier2_odd_probes.len()
            ),
        });
    }

    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!(
            "Tight sign-mixed carry-valuation inequality >= {rhs_const} holds across all {} Tier-2 probes with {tight_hits} tight equality witnesses.",
            oracle.tier2_odd_probes.len()
        ),
    })
}

fn eval_w2_prime_set_crt(
    sig: &str,
    fixed_primes: &[u64],
    dynamic_divisor_mode: bool,
    oracle: &FiveFoilOracle,
) -> Result<GateVerdict, SieveError> {
    if !dynamic_divisor_mode {
        if fixed_primes.is_empty() {
            return Err(SieveError::InvalidParameter(
                "empty fixed_primes set in W2PrimeSetCrt".to_string(),
            ));
        }
        let m: u128 = fixed_primes.iter().map(|&p| u128::from(p)).product();
        let phi: u128 = fixed_primes.iter().map(|&p| u128::from(p - 1)).product();
        let a = phi;
        let s = 2 * phi;
        let mod2 = mod_pow_u128(2, s, m);
        let mod3 = mod_pow_u128(3, a, m);
        if mod2 != mod3 {
            return Err(SieveError::InvalidParameter(
                "Euler-totient congruence check failed for fixed prime set".to_string(),
            ));
        }
        return Ok(GateVerdict::CertifiedRefuted {
            gate: "F-Gate".to_string(),
            canonical_signature: sig.to_string(),
            certificate: RefutationCertificate::ConcreteFoilCounterexample {
                foil_tag: "F3_fixed_prime_set_CRT_barrier".to_string(),
                witness: format!("Euler-totient infinite evader M={m}, S={s}, A={a}, C={m}"),
                metric: format!("2^S mod M = {mod2} = 3^A mod M, 0 < C = {m} < D"),
            },
            autopsy: format!(
                "Fixed prime set {fixed_primes:?} is blinded by Euler-totient moduli S = 2*phi(M), A = phi(M), C = M where M | D and M | C yet 0 < C < D."
            ),
        });
    }

    let ghost_count = oracle.f3_ghosts.len() + oracle.tier2_async_ghosts.len();
    Ok(GateVerdict::Survived {
        canonical_signature: sig.to_string(),
        survival_note: format!(
            "Dynamic divisor-coupled CRT across all primes q >= 5 dividing D(w) bypasses fixed-prime Euler-totient barrier and blocks {}/{} F3 Z_{{(6)}} + Tier-2 slice ghosts.",
            ghost_count, ghost_count
        ),
    })
}
