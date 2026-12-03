//! Combinatorial generator producing `1,100+` structurally distinct Collatz invariant candidates.
//!
//! Generates candidates across five mathematical families plus exact clones of `FI-001`..`FI-008`
//! to verify pre-flight `R-Gate` constant-tweak blocking, strictly without imperative loops.

use crate::gates::{CandidateKind, CandidateSpec, RenormLawKind, VocabFeature};
use serde_json::json;

/// Generates all `28,000+` Wave-1 + Wave-2 candidate specifications for parallel screening.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::generator::generate_all_candidates;
///
/// let candidates = generate_all_candidates();
/// assert!(candidates.len() >= 25_000);
/// ```
pub fn generate_all_candidates() -> Vec<CandidateSpec> {
    std::iter::empty()
        .chain(preflight_clone_probes())
        .chain(vocab_projection_candidates())
        .chain(shift_lattice_candidates())
        .chain(carry_potential_candidates())
        .chain(modulus_congruence_candidates())
        .chain(local_lookahead_candidates())
        .chain(w2_renorm_quotient_candidates())
        .chain(w2_syracuse_carry_linear_candidates())
        .chain(w2_prime_set_crt_candidates())
        .collect()
}

fn preflight_clone_probes() -> Vec<CandidateSpec> {
    vec![
        CandidateSpec {
            family: "LYAPUNOV_2ADIC".to_string(),
            ansatz_class: "continuous_2adic_lyapunov".to_string(),
            ansatz_structure: json!({
                "operator": "norm_2adic_continuous_descent",
                "ring": "Z_2",
                "invariant_type": "continuous_lyapunov_potential",
                "threshold": 0.99
            }),
            ansatz_claim: "Clone of FI-001 with modified threshold.".to_string(),
            kind: CandidateKind::VocabProjection {
                features: vec![VocabFeature::LengthMod6],
                orbits_only_hull_test: false,
            },
        },
        CandidateSpec {
            family: "SIGN_SYMMETRIC_2_3".to_string(),
            ansatz_class: "sign_symmetric_mult2_mult3".to_string(),
            ansatz_structure: json!({
                "operator": "pure_2_3_valuation_symmetric_potential",
                "ring": "Z",
                "sign_sensitive": false,
                "scale": 42
            }),
            ansatz_claim: "Clone of FI-002 with modified scale.".to_string(),
            kind: CandidateKind::VocabProjection {
                features: vec![VocabFeature::SignBlindSubcritical],
                orbits_only_hull_test: false,
            },
        },
        CandidateSpec {
            family: "SMOOTH_DET_SUBMODULUS".to_string(),
            ansatz_class: "single_point_smooth_det_submodulus".to_string(),
            ansatz_structure: json!({
                "operator": "abs_Q_j_lt_const_mul_D",
                "arity": 1,
                "quantifier": "exists_j_rotation",
                "threshold": 1.5
            }),
            ansatz_claim: "Clone of FI-003 with raised constant 1.5*D.".to_string(),
            kind: CandidateKind::ShiftLatticeStencil {
                coeffs: vec![1],
                scale_k: 2,
            },
        },
        CandidateSpec {
            family: "CF_SLOPE_PARSING".to_string(),
            ansatz_class: "cf_slope_only_subshift_parsing".to_string(),
            ansatz_structure: json!({
                "operator": "rotation_parses_into_higher_sb_convergents",
                "invariant_type": "stammering_slope_threshold_17_27",
                "threshold": 0.6296
            }),
            ansatz_claim: "Clone of FI-004.".to_string(),
            kind: CandidateKind::VocabProjection {
                features: vec![VocabFeature::SlopeBin16],
                orbits_only_hull_test: false,
            },
        },
        CandidateSpec {
            family: "SHIFT_LATTICE".to_string(),
            ansatz_class: "adjacent_1_shift_diff_submodulus".to_string(),
            ansatz_structure: json!({
                "operator": "abs_Q_j_plus_1_sub_Q_j_lt_const_mul_D",
                "arity": 2,
                "shift_delta": 1,
                "quantifier": "exists_j_rotation",
                "threshold": 10.5
            }),
            ansatz_claim: "Clone of FI-005 with relaxed threshold 10.5*D.".to_string(),
            kind: CandidateKind::ShiftLatticeStencil {
                coeffs: vec![1, -1],
                scale_k: 10,
            },
        },
        CandidateSpec {
            family: "SHIFT_LATTICE".to_string(),
            ansatz_class: "pairwise_shift_diff_submodulus".to_string(),
            ansatz_structure: json!({
                "operator": "abs_Q_j_sub_Q_k_lt_const_mul_D",
                "arity": 2,
                "quantifier": "exists_j_ne_k_pair",
                "threshold": 2.0
            }),
            ansatz_claim: "Clone of FI-006 pairwise difference.".to_string(),
            kind: CandidateKind::ShiftLatticeStencil {
                coeffs: vec![1, 0, -1],
                scale_k: 2,
            },
        },
        CandidateSpec {
            family: "CARRY_ASYMMETRY".to_string(),
            ansatz_class: "popcount_3n_plus_1_monotonicity".to_string(),
            ansatz_structure: json!({
                "operator": "popcount2_3n_plus_1_le_popcount2_n_plus_const",
                "base": 2,
                "additive_carry": true,
                "threshold": 2
            }),
            ansatz_claim: "Clone of FI-007 popcount monotonicity.".to_string(),
            kind: CandidateKind::CarryDigitPotential {
                a2: 1,
                b3: 0,
                bitlen_w: 0,
                v2_w: 0,
                carry_deficit_mode: false,
            },
        },
        CandidateSpec {
            family: "PRIME_ORDER_CONFLICT".to_string(),
            ansatz_class: "single_prime_congruence_only".to_string(),
            ansatz_structure: json!({
                "operator": "single_prime_q_dvd_drift_implies_cycle",
                "num_primes": 1,
                "uses_crt": false,
                "threshold": 5
            }),
            ansatz_claim: "Clone of FI-008.".to_string(),
            kind: CandidateKind::ModulusCongruence {
                modulus: 5,
                multi_prime_crt: false,
            },
        },
    ]
}

fn feature_code(f: VocabFeature) -> &'static str {
    match f {
        VocabFeature::PeriodLength => "len",
        VocabFeature::OnesCount => "ones",
        VocabFeature::LengthMod6 => "len_mod6",
        VocabFeature::OnesMod6 => "ones_mod6",
        VocabFeature::SlopeBin16 => "slope_bin16",
        VocabFeature::SignBlindSubcritical => "sign_blind_bal",
        VocabFeature::MyhillDelta => "myhill_delta",
        VocabFeature::MaxZeroRun => "max_zero_run",
        VocabFeature::MaxOneRun => "max_one_run",
        VocabFeature::CyclicTransitions => "cyc_trans",
        VocabFeature::PlusOneCarrySign => "plus1_carry_sign",
        VocabFeature::MultiPrimeCrtObstruction => "multi_prime_crt",
    }
}

fn vocab_projection_candidates() -> Vec<CandidateSpec> {
    let blind_pool = [
        VocabFeature::PeriodLength,
        VocabFeature::OnesCount,
        VocabFeature::LengthMod6,
        VocabFeature::OnesMod6,
        VocabFeature::SlopeBin16,
        VocabFeature::SignBlindSubcritical,
        VocabFeature::MyhillDelta,
        VocabFeature::MaxZeroRun,
        VocabFeature::MaxOneRun,
        VocabFeature::CyclicTransitions,
    ];
    let n = blind_pool.len();

    let singles = (0..n).map(|i| vec![blind_pool[i]]);
    let pairs = (0..n).flat_map(|i| ((i + 1)..n).map(move |j| vec![blind_pool[i], blind_pool[j]]));
    let triples = (0..n).flat_map(|i| {
        ((i + 1)..n).flat_map(move |j| {
            ((j + 1)..n).map(move |k| vec![blind_pool[i], blind_pool[j], blind_pool[k]])
        })
    });

    let hull_pool = [
        VocabFeature::MyhillDelta,
        VocabFeature::MaxZeroRun,
        VocabFeature::MaxOneRun,
        VocabFeature::CyclicTransitions,
        VocabFeature::LengthMod6,
        VocabFeature::OnesMod6,
    ];
    let hp = hull_pool.len();
    let hull_singles = (0..hp).map(|i| (vec![hull_pool[i]], true));
    let hull_pairs = (0..hp).flat_map(|i| ((i + 1)..hp).map(move |j| (vec![hull_pool[i], hull_pool[j]], true)));

    let surviving_pair = std::iter::once((
        vec![
            VocabFeature::PlusOneCarrySign,
            VocabFeature::MultiPrimeCrtObstruction,
        ],
        false,
    ));

    singles
        .chain(pairs)
        .chain(triples)
        .map(|f| (f, false))
        .chain(hull_singles)
        .chain(hull_pairs)
        .chain(surviving_pair)
        .map(|(feats, orbits_only_hull_test)| {
            let codes: Vec<&str> = feats.iter().map(|&f| feature_code(f)).collect();
            let desc = codes.join("__");
            let mode_tag = if orbits_only_hull_test { "_orbit_hull" } else { "" };
            CandidateSpec {
                family: "VOCAB_PROJECTION".to_string(),
                ansatz_class: format!("vocab_phi_{desc}{mode_tag}"),
                ansatz_structure: json!({
                    "operator": "vocabulary_projection",
                    "feature_key": format!("{desc}{mode_tag}"),
                    "arity": feats.len()
                }),
                ansatz_claim: format!("Vocabulary Phi({desc}{mode_tag}) separates valid 3x+1 orbits from F1/F3 foils."),
                kind: CandidateKind::VocabProjection {
                    features: feats,
                    orbits_only_hull_test,
                },
            }
        })
        .collect()
}

fn shift_lattice_candidates() -> Vec<CandidateSpec> {
    // 2-term unequal stencils with distance d in 1..=8 and weights (a, -b)
    let two_term = (1usize..=8).flat_map(|d| {
        (-3i64..=3).filter(|&a| a != 0).flat_map(move |a| {
            (1i64..=4).map(move |b| {
                let mut v = vec![0i64; d + 1];
                v[0] = a;
                v[d] = -b;
                (v, 1i64)
            })
        })
    });

    // 3-term stencils across spacings (d1, d2)
    let three_term = (1usize..=3).flat_map(|d1| {
        (1usize..=3).flat_map(move |d2| {
            [-2i64, -1, 1, 2].into_iter().flat_map(move |c1| {
                [-2i64, -1, 1, 2].into_iter().map(move |c2| {
                    let mut v = vec![0i64; d1 + d2 + 1];
                    v[0] = 1;
                    v[d1] = c1;
                    v[d1 + d2] = c2;
                    (v, 1i64)
                })
            })
        })
    });

    // High-threshold unbalanced stencils (tests L-Gate empirical bit-slope quarantine without false blacklisting)
    let high_thresh_unbalanced = (2usize..=7).flat_map(|d| {
        [120i64, 250].into_iter().map(move |k| {
            let mut v = vec![0i64; d + 1];
            v[0] = 2;
            v[d] = -1;
            (v, k)
        })
    });

    // Genuine surviving second-difference ternary stencils (from I1 lab)
    let i1_survivors = vec![
        (vec![1, 0, -2, 0, 1], 1i64),
        (vec![1, 0, 0, 1, -2], 1i64),
        (vec![1, 0, 0, -2, 0, 0, 1], 1i64),
    ];

    two_term
        .chain(three_term)
        .chain(high_thresh_unbalanced)
        .chain(i1_survivors)
        .map(|(coeffs, scale_k)| {
            let tag = coeffs
                .iter()
                .map(|c| c.to_string())
                .collect::<Vec<_>>()
                .join("_");
            CandidateSpec {
                family: "SHIFT_LATTICE_STENCIL".to_string(),
                ansatz_class: format!("stencil_{tag}_k{scale_k}"),
                ansatz_structure: json!({
                    "operator": "cyclic_shift_stencil_submodulus",
                    "stencil_id": format!("{tag}_k{scale_k}"),
                    "threshold": scale_k
                }),
                ansatz_claim: format!("Cyclic shift stencil [{tag}] satisfies 0 < |sum| < {scale_k}*D on F3."),
                kind: CandidateKind::ShiftLatticeStencil { coeffs, scale_k },
            }
        })
        .collect()
}

fn carry_potential_candidates() -> Vec<CandidateSpec> {
    let w_a2 = [-2i64, -1, 0, 1, 2];
    let w_b3 = [-1i64, 0, 1, 2];
    let w_bl = [-1i64, 0, 1];
    let w_v2 = [-2i64, -1, 0, 1, 2];

    let grid = w_a2.into_iter().flat_map(|a2| {
        w_b3.into_iter().flat_map(move |b3| {
            w_bl.into_iter().flat_map(move |bl| {
                w_v2.into_iter()
                    .filter(move |&v2| a2 != 0 || b3 != 0 || bl != 0 || v2 != 0)
                    .map(move |v2| (a2, b3, bl, v2, false))
            })
        })
    });

    // Genuine surviving exact +1 carry-deficit identity
    let i2_survivor = std::iter::once((1i64, 0i64, 0i64, 0i64, true));

    grid.chain(i2_survivor)
        .map(|(a2, b3, bitlen_w, v2_w, carry_deficit_mode)| {
            let tag = if carry_deficit_mode {
                "exact_plus1_carry_deficit".to_string()
            } else {
                format!("a2_{a2}_b3_{b3}_bl_{bitlen_w}_v2_{v2_w}")
            };
            CandidateSpec {
                family: "CARRY_DIGIT_POTENTIAL".to_string(),
                ansatz_class: format!("carry_{tag}"),
                ansatz_structure: json!({
                    "operator": "weighted_binary_ternary_step_potential",
                    "potential_id": tag
                }),
                ansatz_claim: format!("Carry/digit functional ({tag}) is non-increasing / non-negative under 3x+1."),
                kind: CandidateKind::CarryDigitPotential {
                    a2,
                    b3,
                    bitlen_w,
                    v2_w,
                    carry_deficit_mode,
                },
            }
        })
        .collect()
}

fn modulus_congruence_candidates() -> Vec<CandidateSpec> {
    let singles = (3u64..=205).map(|m| (m, false));
    let crt_survivor = std::iter::once((1u64, true));

    singles
        .chain(crt_survivor)
        .map(|(modulus, multi_prime_crt)| {
            let tag = if multi_prime_crt {
                "full_multi_prime_crt_D".to_string()
            } else {
                format!("single_mod_{modulus}")
            };
            CandidateSpec {
                family: "MODULUS_CONGRUENCE".to_string(),
                ansatz_class: format!("congruence_{tag}"),
                ansatz_structure: json!({
                    "operator": "modular_obstruction_test",
                    "modulus_tag": tag,
                    "multi_prime": multi_prime_crt
                }),
                ansatz_claim: format!("Congruence obstruction ({tag}) excludes F3 Z_(6) ghost cycles."),
                kind: CandidateKind::ModulusCongruence {
                    modulus,
                    multi_prime_crt,
                },
            }
        })
        .collect()
}

const LOOKAHEAD_BONUSES: [[i64; 4]; 10] = [
    [0, 0, 0, 0],
    [0, 1, -1, 0],
    [0, -1, 1, 0],
    [-1, 0, 0, 1],
    [1, 0, 0, 1],
    [0, 2, -2, 1],
    [-2, 1, 1, 2],
    [1, -1, 1, -1],
    [-1, -1, 2, 2],
    [0, 1, 1, -1],
];

fn local_lookahead_candidates() -> Vec<CandidateSpec> {
    // Pruned per Wave-1 empirical signal (0/300 L-Gate survival): retain compact 12-probe regression suite.
    let wins = [3usize, 4, 5];
    let s0_nums = [-10i64, -8];
    let s1_nums = [4i64, 6];

    wins.into_iter()
        .flat_map(|w| {
            s0_nums.into_iter().flat_map(move |s0| {
                s1_nums.into_iter().map(move |s1| {
                    let pb = LOOKAHEAD_BONUSES[(w + s1 as usize) % LOOKAHEAD_BONUSES.len()];
                    let tag = format!("w{w}_s0_{s0}_s1_{s1}");
                    CandidateSpec {
                        family: "LOCAL_LOOKAHEAD_LYAPUNOV".to_string(),
                        ansatz_class: format!("lookahead_{tag}"),
                        ansatz_structure: json!({
                            "operator": "debruijn_kbit_step_potential",
                            "lookahead_id": tag
                        }),
                        ansatz_claim: format!("Local {w}-bit step potential ({tag}) telescopes negatively outside trivial cycle."),
                        kind: CandidateKind::LocalLookaheadLyapunov {
                            window_bits: w,
                            step0_num: s0,
                            step1_num: s1,
                            den: 10,
                            pair_bonus: pb,
                        },
                    }
                })
            })
        })
        .collect()
}

fn gcd_i64(a: i64, b: i64) -> i64 {
    let x = a.abs();
    let y = b.abs();
    if y == 0 { x } else { gcd_i64(y, x % y) }
}

fn gcd_u64(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd_u64(b, a % b) }
}

fn is_prime_gen(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n.is_multiple_of(2) || n.is_multiple_of(3) {
        return false;
    }
    let lim = (n as f64).sqrt() as u64 + 1;
    (5..=lim)
        .step_by(6)
        .all(|d| !n.is_multiple_of(d) && !n.is_multiple_of(d + 2))
}

fn w2_renorm_quotient_candidates() -> Vec<CandidateSpec> {
    // 1. Fixed-span 4-tap quotient stencils up to span 12 (~4,096 stencils)
    let stencils_4tap = (1usize..=4).flat_map(|d1| {
        (1usize..=4).flat_map(move |d2| {
            (1usize..=4).flat_map(move |d3| {
                [-2i64, -1, 1, 2].into_iter().flat_map(move |c1| {
                    [-2i64, -1, 1, 2].into_iter().flat_map(move |c2| {
                        [-2i64, -1, 1, 2].into_iter().filter_map(move |c3| {
                            let g = [1i64, c1, c2, c3].into_iter().fold(0i64, gcd_i64);
                            if g != 1 {
                                return None;
                            }
                            let mut v = vec![0i64; d1 + d2 + d3 + 1];
                            v[0] = 1;
                            v[d1] = c1;
                            v[d1 + d2] = c2;
                            v[d1 + d2 + d3] = c3;
                            let tag = v.iter().map(|c| c.to_string()).collect::<Vec<_>>().join("_");
                            Some(CandidateSpec {
                                family: "W2_RENORM_QUOTIENT".to_string(),
                                ansatz_class: format!("w2_stencil4_{tag}_k1"),
                                ansatz_structure: json!({
                                    "operator": "w2_4tap_shift_stencil",
                                    "stencil_id": tag,
                                    "threshold": 1
                                }),
                                ansatz_claim: format!("4-tap cyclic stencil [{tag}] satisfies 0 < |sum| < D."),
                                kind: CandidateKind::W2RenormQuotientLaw {
                                    law_kind: RenormLawKind::FixedTapStencil4 {
                                        coeffs: v,
                                        scale_k: 1,
                                    },
                                },
                            })
                        })
                    })
                })
            })
        })
    });

    // Wider-span 3-tap stencils up to spacing 1..=11 across primitive pairs (~4,356 stencils)
    let wide_3tap = (1usize..=11).flat_map(|d1| {
        (1usize..=11).flat_map(move |d2| {
            (-3i64..=3).filter(|&c1| c1 != 0).flat_map(move |c1| {
                (-3i64..=3)
                    .filter(move |&c2| c2 != 0 && gcd_i64(gcd_i64(1, c1), c2) == 1)
                    .map(move |c2| {
                        let mut v = vec![0i64; d1 + d2 + 1];
                        v[0] = 1;
                        v[d1] = c1;
                        v[d1 + d2] = c2;
                        let tag = v.iter().map(|c| c.to_string()).collect::<Vec<_>>().join("_");
                        CandidateSpec {
                            family: "W2_RENORM_QUOTIENT".to_string(),
                            ansatz_class: format!("w2_wide3_{tag}_k1"),
                            ansatz_structure: json!({
                                "operator": "w2_wide3_shift_stencil",
                                "stencil_id": tag,
                                "threshold": 1
                            }),
                            ansatz_claim: format!("Wide 3-tap stencil [{tag}] satisfies 0 < |sum| < D."),
                            kind: CandidateKind::W2RenormQuotientLaw {
                                law_kind: RenormLawKind::FixedTapStencil4 {
                                    coeffs: v,
                                    scale_k: 1,
                                },
                            },
                        }
                    })
            })
        })
    });

    // 2. Boundary congruence peak floors for `1 -> 0` and `0 -> 1` transitions
    let boundary_floors = [true, false].into_iter().flat_map(|trans_10| {
        (100u64..=320).map(move |b| {
            let edge_tag = if trans_10 { "V_to_U_1_0" } else { "U_to_V_0_1" };
            CandidateSpec {
                family: "W2_RENORM_QUOTIENT".to_string(),
                ansatz_class: format!("w2_boundary_floor_{edge_tag}_ge_{b}"),
                ansatz_structure: json!({
                    "operator": "w2_boundary_congruence_floor",
                    "transition": edge_tag,
                    "bound": b
                }),
                ansatz_claim: format!(
                    "Compressed orbit boundary {edge_tag} forces max_j q_j >= {b} across ALL mixed {{11010,110}}^N integer cycles."
                ),
                kind: CandidateKind::W2RenormQuotientLaw {
                    law_kind: RenormLawKind::BoundaryCongruenceFloor {
                        claimed_q_floor: b,
                        transition_1_to_0: trans_10,
                    },
                },
            }
        })
    });

    // 3. Coprime orbit multiplicity floors `max_j Q_j >= (num / den) * N * D`
    let mult_floors = (1u64..=10).flat_map(|den| {
        (1u64..=20)
            .filter(move |&num| gcd_u64(num, den) == 1)
            .map(move |num| CandidateSpec {
                family: "W2_RENORM_QUOTIENT".to_string(),
                ansatz_class: format!("w2_coprime_pigeonhole_mult_{num}_{den}"),
                ansatz_structure: json!({
                    "operator": "w2_coprime_orbit_multiplicity_floor",
                    "ratio": format!("{num}/{den}")
                }),
                ansatz_claim: format!(
                    "Coprime cyclic orbit injectivity forces max_j Q_j >= ({num}/{den}) * N * D."
                ),
                kind: CandidateKind::W2RenormQuotientLaw {
                    law_kind: RenormLawKind::CoprimeOrbitMultiplicityFloor {
                        mult_coeff_num: num,
                        mult_coeff_den: den,
                    },
                },
            })
    });

    stencils_4tap
        .chain(wide_3tap)
        .chain(boundary_floors)
        .chain(mult_floors)
        .collect()
}

fn w2_syracuse_carry_linear_candidates() -> Vec<CandidateSpec> {
    let w_next_pool = [-2i64, -1, 0, 1, 2];
    let w_cur_pool = [-2i64, -1, 0, 1, 2];
    let w_np1_pool = [-1i64, 0, 1];
    let w_3np1_pool = [-2i64, -1, 0, 1];
    let w_carries_pool = [-2i64, -1, 0, 1, 2];

    let normalized_weights = w_next_pool.into_iter().flat_map(|wn| {
        w_cur_pool.into_iter().flat_map(move |wc| {
            w_np1_pool.into_iter().flat_map(move |wvp| {
                w_3np1_pool.into_iter().flat_map(move |wv3| {
                    w_carries_pool.into_iter().filter_map(move |wcr| {
                        let arr = [wn, wc, wvp, wv3, wcr];
                        let l1: i64 = arr.iter().map(|x| x.abs()).sum();
                        if l1 == 0 || l1 > 6 {
                            return None;
                        }
                        let g = arr.iter().copied().fold(0i64, gcd_i64);
                        if g != 1 {
                            return None;
                        }
                        Some((wn, wc, wvp, wv3, wcr))
                    })
                })
            })
        })
    });

    normalized_weights
        .flat_map(|(wn, wc, wvp, wv3, wcr)| {
            (-4i64..=1).flat_map(move |rhs| {
                [true, false]
                    .into_iter()
                    .filter(move |&req_eq| {
                        if req_eq {
                            // Canonicalize equality sign via first non-zero coefficient < 0 or unique leading pattern
                            let first_nz = [wn, wc, wvp, wv3, wcr]
                                .into_iter()
                                .find(|&x| x != 0)
                                .unwrap_or(0);
                            first_nz < 0
                        } else {
                            true
                        }
                    })
                    .map(move |req_eq| {
                        let mode = if req_eq { "eq" } else { "ge" };
                        let tag = format!("wn{wn}_wc{wc}_vnp{wvp}_v3n{wv3}_cr{wcr}_{mode}_{rhs}");
                        CandidateSpec {
                            family: "W2_SYRACUSE_CARRY".to_string(),
                            ansatz_class: format!("w2_carry_{tag}"),
                            ansatz_structure: json!({
                                "operator": "w2_syracuse_carry_linear",
                                "weight_key": format!("{wn}_{wc}_{wvp}_{wv3}_{wcr}_{mode}"),
                                "rhs_key": format!("{rhs}")
                            }),
                            ansatz_claim: format!(
                                "Universal Syracuse identity/bound {wn}*s2(T) + {wc}*s2(n) + {wvp}*v2(n+1) + {wv3}*v2(3n+1) + {wcr}*carries {mode} {rhs}."
                            ),
                            kind: CandidateKind::W2SyracuseCarryLinear {
                                w_s2_next: wn,
                                w_s2_cur: wc,
                                w_v2_np1: wvp,
                                w_v2_3np1: wv3,
                                w_carries: wcr,
                                rhs_const: rhs,
                                require_equality: req_eq,
                            },
                        }
                    })
            })
        })
        .collect()
}

fn w2_prime_set_crt_candidates() -> Vec<CandidateSpec> {
    let primes: Vec<u64> = (5u64..=659).filter(|&p| is_prime_gen(p)).collect();
    let n = primes.len();

    let fixed_pairs = (0..n).flat_map(|i| {
        let p_ref = &primes;
        ((i + 1)..n).map(move |j| {
            let q1 = p_ref[i];
            let q2 = p_ref[j];
            CandidateSpec {
                family: "W2_PRIME_CRT".to_string(),
                ansatz_class: format!("w2_fixed_primes_{q1}_{q2}"),
                ansatz_structure: json!({
                    "operator": "w2_fixed_prime_set_crt",
                    "primes_key": format!("{q1}_{q2}")
                }),
                ansatz_claim: format!("Fixed prime pair {{{q1}, {q2}}} closes all Collatz cycles via CRT."),
                kind: CandidateKind::W2PrimeSetCrt {
                    fixed_primes: vec![q1, q2],
                    dynamic_divisor_mode: false,
                },
            }
        })
    });

    let dynamic_winner = std::iter::once(CandidateSpec {
        family: "W2_PRIME_CRT".to_string(),
        ansatz_class: "w2_dynamic_divisor_crt_P_dvd_D".to_string(),
        ansatz_structure: json!({
            "operator": "w2_dynamic_divisor_crt",
            "mode": "all_q_dvd_D"
        }),
        ansatz_claim: "Dynamic pairwise-coprime divisor set P(w) = {q >= 5 : q | D(w)} closes slices whenever M_max < prod_{q in P(w)} q.".to_string(),
        kind: CandidateKind::W2PrimeSetCrt {
            fixed_primes: Vec::new(),
            dynamic_divisor_mode: true,
        },
    });

    fixed_pairs.chain(dynamic_winner).collect()
}
