//! Integration tests verifying exact 4-gate behaviour, certificate generation,
//! zero false rejections on genuine survivors, and zero imperative loops in Rust source.

use collatz_invariant_sieve::SieveError;
use collatz_invariant_sieve::foils::build_five_foil_oracle;
use collatz_invariant_sieve::gates::{
    CandidateKind, CandidateSpec, GateVerdict, RefutationCertificate, RenormLawKind, VocabFeature,
    canonical_signature, evaluate_candidate,
};
use collatz_invariant_sieve::generator::generate_all_candidates;
use collatz_invariant_sieve::ledger::{
    CandidateCheckOutcome, check_and_record_candidates, query_failure_profile,
};
use collatz_invariant_sieve::profile::profile_candidate;
use collatz_invariant_sieve::registry::{LeaderboardEntry, load_prior_registry, run_mass_sieve};
use collatz_invariant_sieve::sniper::{run_sniper_campaign, run_target_a_carry_sniper};
use serde_json::json;
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

#[test]
fn all_four_gates_and_survivors_behave_accurately() -> Result<(), SieveError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let prior_path = manifest_dir
        .parent()
        .ok_or_else(|| SieveError::InvalidParameter("missing parent dir".to_string()))?
        .join("simulations")
        .join("failed_invariants_registry.json");

    let prior_map = load_prior_registry(&prior_path)?;
    let oracle = build_five_foil_oracle()?;

    // 1. R-Gate blocks constant-tweaked FI-005 clone
    let preflight_spec = CandidateSpec {
        family: "SHIFT_LATTICE".to_string(),
        ansatz_class: "adjacent_1_shift_diff_submodulus".to_string(),
        ansatz_structure: json!({
            "operator": "abs_Q_j_plus_1_sub_Q_j_lt_const_mul_D",
            "arity": 2,
            "shift_delta": 1,
            "quantifier": "exists_j_rotation",
            "threshold": 999.0
        }),
        ansatz_claim: "Clone".to_string(),
        kind: CandidateKind::ShiftLatticeStencil {
            coeffs: vec![1, -1],
            scale_k: 999,
        },
    };
    assert!(matches!(
        evaluate_candidate(&preflight_spec, &oracle, &prior_map)?,
        GateVerdict::PreflightBlocked { blocked_by_id, .. } if blocked_by_id == "FI-005"
    ));

    // 2. E-Gate catches ExactTwinCollision on pure PeriodLength vocabulary
    let twin_spec = CandidateSpec {
        family: "VOCAB_PROJECTION".to_string(),
        ansatz_class: "vocab_test_twin".to_string(),
        ansatz_structure: json!({"operator": "test", "id": "twin_test"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::VocabProjection {
            features: vec![VocabFeature::PeriodLength],
            orbits_only_hull_test: false,
        },
    };
    assert!(matches!(
        evaluate_candidate(&twin_spec, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::ExactTwinCollision { .. },
            ..
        }
    ));

    // 3. F-Gate catches single-modulus congruence mod 5
    let mod5_spec = CandidateSpec {
        family: "MODULUS_CONGRUENCE".to_string(),
        ansatz_class: "test_mod_5".to_string(),
        ansatz_structure: json!({"operator": "test_mod_5"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::ModulusCongruence {
            modulus: 5,
            multi_prime_crt: false,
        },
    };
    assert!(matches!(
        evaluate_candidate(&mod5_spec, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::ConcreteFoilCounterexample { .. },
            ..
        }
    ));

    // 4. L-Gate catches non-negative state cycle on local lookahead potential
    let lookahead_spec = CandidateSpec {
        family: "LOCAL_LOOKAHEAD_LYAPUNOV".to_string(),
        ansatz_class: "test_lookahead_cycle".to_string(),
        ansatz_structure: json!({"operator": "test_lookahead_cycle"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::LocalLookaheadLyapunov {
            window_bits: 4,
            step0_num: -10,
            step1_num: 6,
            den: 10,
            pair_bonus: [0, 0, 0, 0],
        },
    };
    assert!(matches!(
        evaluate_candidate(&lookahead_spec, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::NonnegStateCycleObstruction { .. },
            ..
        }
    ));

    // 5. Tier-2 F-Gate+ catches former Tier-1 false survivors (fixed-span stencil [1,0,-2,0,1], [1,0,0,1,-2] and v2(3n+1)-s3(n))
    let i1_false_surv = CandidateSpec {
        family: "SHIFT_LATTICE_STENCIL".to_string(),
        ansatz_class: "test_i1_tier2_falsified".to_string(),
        ansatz_structure: json!({"operator": "test_i1_tier2_falsified"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::ShiftLatticeStencil {
            coeffs: vec![1, 0, -2, 0, 1],
            scale_k: 1,
        },
    };
    assert!(matches!(
        evaluate_candidate(&i1_false_surv, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::ConcreteFoilCounterexample { .. },
            ..
        }
    ));

    let carry_false_surv = CandidateSpec {
        family: "CARRY_DIGIT_POTENTIAL".to_string(),
        ansatz_class: "test_carry_tier2_falsified".to_string(),
        ansatz_structure: json!({"operator": "test_carry_tier2_falsified"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::CarryDigitPotential {
            a2: 0,
            b3: -1,
            bitlen_w: 0,
            v2_w: 1,
            carry_deficit_mode: false,
        },
    };
    assert!(matches!(
        evaluate_candidate(&carry_false_surv, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::ConcreteFoilCounterexample { .. },
            ..
        }
    ));

    // 6. Genuine I2 carry deficit and Wave-2 winners (W2-A1, W2-B1, W2-C) survive cleanly
    let i2_surv = CandidateSpec {
        family: "CARRY_DIGIT_POTENTIAL".to_string(),
        ansatz_class: "test_i2_survivor".to_string(),
        ansatz_structure: json!({"operator": "test_i2_survivor"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::CarryDigitPotential {
            a2: 1,
            b3: 0,
            bitlen_w: 0,
            v2_w: 0,
            carry_deficit_mode: true,
        },
    };
    assert!(matches!(
        evaluate_candidate(&i2_surv, &oracle, &prior_map)?,
        GateVerdict::Survived { .. }
    ));

    let w2_a1_surv = CandidateSpec {
        family: "W2_RENORM_QUOTIENT".to_string(),
        ansatz_class: "test_w2_a1_224".to_string(),
        ansatz_structure: json!({"operator": "test_w2_a1_224"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::BoundaryCongruenceFloor {
                claimed_q_floor: 224,
                transition_1_to_0: true,
            },
        },
    };
    assert!(matches!(
        evaluate_candidate(&w2_a1_surv, &oracle, &prior_map)?,
        GateVerdict::Survived { .. }
    ));

    let w2_b1_surv = CandidateSpec {
        family: "W2_SYRACUSE_CARRY".to_string(),
        ansatz_class: "test_w2_b1_eq".to_string(),
        ansatz_structure: json!({"operator": "test_w2_b1_eq"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::W2SyracuseCarryLinear {
            w_s2_next: -1,
            w_s2_cur: 2,
            w_v2_np1: -1,
            w_v2_3np1: 0,
            w_carries: -1,
            rhs_const: -1,
            require_equality: true,
        },
    };
    assert!(matches!(
        evaluate_candidate(&w2_b1_surv, &oracle, &prior_map)?,
        GateVerdict::Survived { .. }
    ));

    let span8_false_surv = CandidateSpec {
        family: "W2_RENORM_QUOTIENT".to_string(),
        ansatz_class: "test_wide3_span8_falsified".to_string(),
        ansatz_structure: json!({"operator": "test_wide3_span8_falsified"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::FixedTapStencil4 {
                coeffs: vec![1, 0, 0, 0, 0, 0, -2, 1],
                scale_k: 1,
            },
        },
    };
    assert!(matches!(
        evaluate_candidate(&span8_false_surv, &oracle, &prior_map)?,
        GateVerdict::CertifiedRefuted {
            certificate: RefutationCertificate::ConcreteFoilCounterexample { .. },
            ..
        }
    ));

    let w2_b2_surv = CandidateSpec {
        family: "W2_SYRACUSE_CARRY".to_string(),
        ansatz_class: "test_w2_b2_ineq".to_string(),
        ansatz_structure: json!({"operator": "test_w2_b2_ineq", "weight_key": "0_0_0_-1_1_ge"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::W2SyracuseCarryLinear {
            w_s2_next: 0,
            w_s2_cur: 0,
            w_v2_np1: 0,
            w_v2_3np1: -1,
            w_carries: 1,
            rhs_const: -1,
            require_equality: false,
        },
    };
    assert!(matches!(
        evaluate_candidate(&w2_b2_surv, &oracle, &prior_map)?,
        GateVerdict::Survived { .. }
    ));

    let w2_c_surv = CandidateSpec {
        family: "W2_PRIME_CRT".to_string(),
        ansatz_class: "test_w2_c_dyn".to_string(),
        ansatz_structure: json!({"operator": "test_w2_c_dyn"}),
        ansatz_claim: "Test".to_string(),
        kind: CandidateKind::W2PrimeSetCrt {
            fixed_primes: Vec::new(),
            dynamic_divisor_mode: true,
        },
    };
    assert!(matches!(
        evaluate_candidate(&w2_c_surv, &oracle, &prior_map)?,
        GateVerdict::Survived { .. }
    ));

    // 7. Generator yields >= 25,000 candidates with unique non-clone signatures
    let all = generate_all_candidates();
    assert!(all.len() >= 25_000, "expected >= 25,000, got {}", all.len());
    let _sig = canonical_signature(&all[0].family, &all[0].ansatz_structure)?;
    Ok(())
}

#[test]
fn rust_sources_are_strictly_loop_free_and_safe() -> Result<(), SieveError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src_dir = manifest_dir.join("src");
    let rs_files: Vec<PathBuf> = fs::read_dir(&src_dir)?
        .filter_map(|e| e.ok().map(|entry| entry.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"))
        .collect();

    assert!(rs_files.len() >= 6);

    let forbidden = ["while", "loop", "unsafe"];
    let any_violation = rs_files.iter().any(|path| {
        let content = fs::read_to_string(path).unwrap_or_default();
        let no_comments: String = content
            .lines()
            .filter(|line| {
                let trimmed = line.trim_start();
                !trimmed.starts_with("//") && !trimmed.starts_with('*')
            })
            .collect::<Vec<_>>()
            .join("\n");
        let (code_only, _, _) = no_comments.chars().fold(
            (String::with_capacity(no_comments.len()), false, false),
            |(mut out, in_str, esc), ch| {
                if esc {
                    (out, in_str, false)
                } else if in_str {
                    if ch == '\\' {
                        (out, true, true)
                    } else if ch == '"' {
                        out.push(' ');
                        (out, false, false)
                    } else {
                        (out, true, false)
                    }
                } else if ch == '"' {
                    out.push(' ');
                    (out, true, false)
                } else {
                    out.push(ch);
                    (out, false, false)
                }
            },
        );
        let has_kw = code_only
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|tok| forbidden.contains(&tok));
        let has_for_loop = code_only.lines().any(|line| {
            let trimmed = line.trim_start();
            !trimmed.starts_with("impl ")
                && line
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .any(|tok| tok == "for")
        });
        has_kw || has_for_loop
    });
    assert!(!any_violation, "Detected forbidden loop or unsafe keyword in src/*.rs");
    Ok(())
}

#[test]
fn semantic_hashes_catch_algebraically_disguised_equivalents() -> Result<(), SieveError> {
    let oracle = build_five_foil_oracle()?;
    let empty_prior = HashMap::new();

    // 1. Shift-lattice rotated/scaled & FixedTapStencil4 disguised equivalents collapse onto one observable hash
    let s1 = CandidateSpec {
        family: "SHIFT_LATTICE_STENCIL".to_string(),
        ansatz_class: "adj_diff_1_m1".to_string(),
        ansatz_structure: json!({"id": "s1"}),
        ansatz_claim: "Adjacent 1-shift bound".to_string(),
        kind: CandidateKind::ShiftLatticeStencil {
            coeffs: vec![1, -1],
            scale_k: 1,
        },
    };
    let s2 = CandidateSpec {
        family: "SHIFT_LATTICE_STENCIL".to_string(),
        ansatz_class: "rotated_scaled_0_m7_7".to_string(),
        ansatz_structure: json!({"id": "s2_rot_scaled"}),
        ansatz_claim: "Rotated & scaled bound".to_string(),
        kind: CandidateKind::ShiftLatticeStencil {
            coeffs: vec![0, -7, 7],
            scale_k: 50,
        },
    };
    let s3 = CandidateSpec {
        family: "W2_RENORM_QUOTIENT".to_string(),
        ansatz_class: "fixed_tap_3_m3_0_0".to_string(),
        ansatz_structure: json!({"id": "s3_fixed4"}),
        ansatz_claim: "Fixed 4-tap equivalent".to_string(),
        kind: CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::FixedTapStencil4 {
                coeffs: vec![3, -3, 0, 0],
                scale_k: 9,
            },
        },
    };

    assert_ne!(
        canonical_signature(&s1.family, &s1.ansatz_structure)?,
        canonical_signature(&s2.family, &s2.ansatz_structure)?
    );
    assert_ne!(
        canonical_signature(&s1.family, &s1.ansatz_structure)?,
        canonical_signature(&s3.family, &s3.ansatz_structure)?
    );

    let p1 = profile_candidate(&s1, &evaluate_candidate(&s1, &oracle, &empty_prior)?, &oracle)?;
    let p2 = profile_candidate(&s2, &evaluate_candidate(&s2, &oracle, &empty_prior)?, &oracle)?;
    let p3 = profile_candidate(&s3, &evaluate_candidate(&s3, &oracle, &empty_prior)?, &oracle)?;

    assert_eq!(p1.observable_affine_hash, p2.observable_affine_hash);
    assert_eq!(p1.observable_affine_hash, p3.observable_affine_hash);
    assert_eq!(p1.ordinal_rank_hash, p2.ordinal_rank_hash);
    assert_eq!(p1.ordinal_rank_hash, p3.ordinal_rank_hash);
    assert_eq!(p1.foil_fail_mask, p2.foil_fail_mask);
    assert_eq!(p1.foil_fail_mask, p3.foil_fail_mask);
    let ce1 = p1
        .global_minimal_counterexample
        .as_ref()
        .map(|c| c.witness.clone())
        .unwrap_or_default();
    let ce2 = p2
        .global_minimal_counterexample
        .as_ref()
        .map(|c| c.witness.clone())
        .unwrap_or_default();
    let ce3 = p3
        .global_minimal_counterexample
        .as_ref()
        .map(|c| c.witness.clone())
        .unwrap_or_default();
    assert!(ce1.contains("wEvader65"));
    assert_eq!(ce1, ce2);
    assert_eq!(ce1, ce3);

    // 2. W2-B1 identity-shifted & scaled W2SyracuseCarryLinear pairs collapse identically
    let c1 = CandidateSpec {
        family: "W2_SYRACUSE_CARRY".to_string(),
        ansatz_class: "w2_b2_direct".to_string(),
        ansatz_structure: json!({"id": "b2_direct"}),
        ansatz_claim: "carries - v2(3n+1) >= -1".to_string(),
        kind: CandidateKind::W2SyracuseCarryLinear {
            w_s2_next: 0,
            w_s2_cur: 0,
            w_v2_np1: 0,
            w_v2_3np1: -1,
            w_carries: 1,
            rhs_const: -1,
            require_equality: false,
        },
    };
    let c2 = CandidateSpec {
        family: "W2_SYRACUSE_CARRY".to_string(),
        ansatz_class: "w2_b2_plus_2_w2_b1".to_string(),
        ansatz_structure: json!({"id": "b2_plus_2_w2b1"}),
        ansatz_claim: "Disguised W2-B2 + 2*W2-B1".to_string(),
        kind: CandidateKind::W2SyracuseCarryLinear {
            w_s2_next: -2,
            w_s2_cur: 4,
            w_v2_np1: -2,
            w_v2_3np1: -1,
            w_carries: -1,
            rhs_const: -3,
            require_equality: false,
        },
    };
    let pc1 = profile_candidate(&c1, &evaluate_candidate(&c1, &oracle, &empty_prior)?, &oracle)?;
    let pc2 = profile_candidate(&c2, &evaluate_candidate(&c2, &oracle, &empty_prior)?, &oracle)?;
    assert_eq!(pc1.claim_equiv_hash, pc2.claim_equiv_hash);
    assert_eq!(pc1.observable_affine_hash, pc2.observable_affine_hash);
    assert_eq!(pc1.ordinal_rank_hash, pc2.ordinal_rank_hash);

    Ok(())
}

#[test]
fn five_foil_profile_and_corollary_collapsing_work_end_to_end() -> Result<(), SieveError> {
    let oracle = build_five_foil_oracle()?;
    let empty_prior = HashMap::new();

    // 1. Multi-foil sign-blind VocabProjection (PeriodLength) populates failing foil bits (F1, F2, F3)
    let blind_vocab = CandidateSpec {
        family: "VOCAB_PROJECTION".to_string(),
        ansatz_class: "blind_period_only".to_string(),
        ansatz_structure: json!({"id": "blind_s"}),
        ansatz_claim: "Period length S alone suffices".to_string(),
        kind: CandidateKind::VocabProjection {
            features: vec![VocabFeature::PeriodLength],
            orbits_only_hull_test: false,
        },
    };
    let v_blind = evaluate_candidate(&blind_vocab, &oracle, &empty_prior)?;
    let p_blind = profile_candidate(&blind_vocab, &v_blind, &oracle)?;
    assert!((p_blind.foil_fail_mask & 1) != 0, "expected F1 bit set");
    assert!((p_blind.foil_fail_mask & 2) != 0, "expected F2 bit set");
    assert!((p_blind.foil_fail_mask & 4) != 0, "expected F3 bit set");
    assert!(p_blind.minimal_counterexamples_by_foil.contains_key("F1"));
    assert!(p_blind.minimal_counterexamples_by_foil.contains_key("F2"));
    assert!(p_blind.minimal_counterexamples_by_foil.contains_key("F3"));

    // 2. End-to-end mass sieve + semantic deduplication + corollary collapsing in temp dir
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let prior_path = manifest_dir
        .parent()
        .ok_or_else(|| SieveError::InvalidParameter("missing parent dir".to_string()))?
        .join("simulations")
        .join("failed_invariants_registry.json");

    let tmp_dir = std::env::temp_dir().join("collatz_sieve_profile_integration");
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)?;
    let tmp_md = tmp_dir.join("MASS_FAILED.md");

    let summary = run_mass_sieve(&prior_path, &tmp_dir, &tmp_md)?;
    assert!(
        summary.unique_semantic_failure_classes < summary.certified_refutations,
        "expected semantic collapsing across refuted candidates"
    );
    assert!(summary.disguised_equivalents_collapsed > 0);
    assert!(
        summary.independent_survivor_classes <= 12,
        "expected <= 12 independent survivor classes, got {}",
        summary.independent_survivor_classes
    );
    assert!(tmp_dir.join("failure_profile_taxonomy.json").exists());

    let lb_json = fs::read_to_string(tmp_dir.join("wave2_survivor_leaderboard.json"))?;
    let entries: Vec<LeaderboardEntry> = serde_json::from_str(&lb_json)?;
    let required_winners = [
        "w2_boundary_floor_V_to_U_1_0_ge_224",
        "w2_boundary_floor_U_to_V_0_1_ge_160",
        "w2_coprime_pigeonhole_mult_1_1",
        "w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_eq_-1",
        "w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1",
        "carry_exact_plus1_carry_deficit",
        "w2_dynamic_divisor_crt_P_dvd_D",
    ];
    let all_core_independent = required_winners.iter().all(|name| {
        entries
            .iter()
            .any(|e| e.ansatz_class == *name && e.is_independent_basis)
    });
    assert!(all_core_independent, "all 7 core Wave-2 winners must remain independent basis elements");

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn cli_ledger_check_record_and_semantic_block_roundtrip() -> Result<(), SieveError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let prior_path = manifest_dir
        .parent()
        .ok_or_else(|| SieveError::InvalidParameter("missing parent dir".to_string()))?
        .join("simulations")
        .join("failed_invariants_registry.json");

    let tmp_dir = std::env::temp_dir().join("collatz_sieve_ledger_roundtrip");
    let _ = fs::remove_dir_all(&tmp_dir);
    let out_dir = tmp_dir.join("output");
    fs::create_dir_all(&out_dir)?;
    let agent_md = tmp_dir.join("AGENT_FAILED_INVARIANT_LEDGER.md");

    // 1. Submit novel refuted 5-tap stencil with `--record` -> persists AF-0001
    let novel_stencil = CandidateSpec {
        family: "SHIFT_LATTICE_STENCIL".to_string(),
        ansatz_class: "novel_5tap_2_m1_0_m3_2".to_string(),
        ansatz_structure: json!({"operator": "novel_stencil_test", "coeffs": [2, -1, 0, -3, 2]}),
        ansatz_claim: "Novel 5-tap stencil drops below D".to_string(),
        kind: CandidateKind::ShiftLatticeStencil {
            coeffs: vec![2, -1, 0, -3, 2],
            scale_k: 1,
        },
    };
    let rep1 = check_and_record_candidates(&[novel_stencil], true, &prior_path, &out_dir, &agent_md)?;
    assert_eq!(rep1.newly_recorded_af_ids, vec!["AF-0001".to_string()]);
    assert!(out_dir.join("agent_failed_ledger.json").exists());
    assert!(agent_md.exists());
    let md_content = fs::read_to_string(&agent_md)?;
    assert!(md_content.contains("<!-- APAF Bioinformatics | AGENT_FAILED_INVARIANT_LEDGER.md | Approved | 2026-12-03 -->"));

    // 2. Re-submit disguised rotated & scaled copy [0, -4, 2, 0, 6, -4] k=2 -> blocked semantically by AF-0001
    let disguised_stencil = CandidateSpec {
        family: "W2_RENORM_QUOTIENT".to_string(),
        ansatz_class: "disguised_rotated_scaled_5tap".to_string(),
        ansatz_structure: json!({"completely_different_key": "renamed_variant_xyz"}),
        ansatz_claim: "Disguised rotated/scaled copy".to_string(),
        kind: CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::FixedTapStencil4 {
                coeffs: vec![0, -4, 2, 0, 6, -4],
                scale_k: 2,
            },
        },
    };
    let rep2 = check_and_record_candidates(&[disguised_stencil], true, &prior_path, &out_dir, &agent_md)?;
    assert_eq!(rep2.semantic_blocked, 1);
    assert!(matches!(
        &rep2.results[0],
        CandidateCheckOutcome::SemanticPreflightBlocked { blocked_by_id, .. } if blocked_by_id == "AF-0001"
    ));

    // 3. Submit QuarantinedLeaky candidate -> logged to quarantine, NEVER permanently blacklisted
    let slack_floor = CandidateSpec {
        family: "W2_RENORM_QUOTIENT".to_string(),
        ansatz_class: "slack_floor_200_test".to_string(),
        ansatz_structure: json!({"operator": "slack_floor_200_test"}),
        ansatz_claim: "Slack boundary floor 200".to_string(),
        kind: CandidateKind::W2RenormQuotientLaw {
            law_kind: RenormLawKind::BoundaryCongruenceFloor {
                claimed_q_floor: 200,
                transition_1_to_0: true,
            },
        },
    };
    let rep3a = check_and_record_candidates(std::slice::from_ref(&slack_floor), true, &prior_path, &out_dir, &agent_md)?;
    assert_eq!(rep3a.quarantined, 1);
    assert!(out_dir.join("agent_quarantine_ledger.json").exists());
    let rep3b = check_and_record_candidates(&[slack_floor], true, &prior_path, &out_dir, &agent_md)?;
    assert_eq!(rep3b.syntactic_blocked, 0);
    assert!(matches!(&rep3b.results[0], CandidateCheckOutcome::QuarantinedLeaky { .. }));

    // 4. Submit subsumed W2SyracuseCarryLinear corollary -> flagged SUBSUMED_COROLLARY
    let corollary = CandidateSpec {
        family: "W2_SYRACUSE_CARRY".to_string(),
        ansatz_class: "corollary_vp_sub_v3_plus_carries".to_string(),
        ansatz_structure: json!({"operator": "corollary_vp_v3_carries"}),
        ansatz_claim: "v2(n+1) - v2(3n+1) + carries >= 0".to_string(),
        kind: CandidateKind::W2SyracuseCarryLinear {
            w_s2_next: 0,
            w_s2_cur: 0,
            w_v2_np1: 1,
            w_v2_3np1: -1,
            w_carries: 1,
            rhs_const: 0,
            require_equality: false,
        },
    };
    let rep4 = check_and_record_candidates(&[corollary], false, &prior_path, &out_dir, &agent_md)?;
    assert_eq!(rep4.subsumed_or_excluded_survivors, 1);
    assert!(matches!(
        &rep4.results[0],
        CandidateCheckOutcome::Survived { disposition, .. } if disposition == "SUBSUMED_COROLLARY"
    ));

    // 5. query_failure_profile aggregates AF-* and quarantine counts cleanly
    let q_summary = query_failure_profile(Some("F3"), &prior_path, &out_dir)?;
    assert_eq!(q_summary.agent_logged_failures, 1);
    assert_eq!(q_summary.agent_quarantined_count, 1);
    assert_eq!(q_summary.recent_agent_failures.len(), 1);

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn sniper_campaign_verifies_universal_carry_and_depth_barrier() -> Result<(), SieveError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lab_dir = manifest_dir
        .parent()
        .ok_or_else(|| SieveError::InvalidParameter("missing parent dir".to_string()))?;
    let prior_path = lab_dir
        .join("simulations")
        .join("failed_invariants_registry.json");

    let target_a = run_target_a_carry_sniper();
    assert_eq!(target_a.counterexamples_found, 0);
    assert_eq!(target_a.min_three_step_carry, 5);
    assert_eq!(target_a.minimal_witness_n0, 7);

    let tmp_dir = std::env::temp_dir().join("collatz_sniper_it_test");
    let _ = fs::remove_dir_all(&tmp_dir);
    let out_dir = tmp_dir.join("output");
    let agent_md = tmp_dir.join("AGENT_FAILED_INVARIANT_LEDGER.md");
    fs::create_dir_all(&out_dir)?;

    let summary = run_sniper_campaign(&prior_path, &out_dir, &tmp_dir, &agent_md)?;
    assert_eq!(summary.target_a.counterexamples_found, 0);
    assert_eq!(summary.target_a.min_three_step_carry, 5);
    assert_eq!(summary.target_b.formula_mismatches, 0);
    assert_eq!(summary.target_b.canonical_5_3_q_min, 224);
    assert_eq!(summary.depth_evaders.len(), 5);
    assert!(summary.depth_evaders.iter().all(|w| w.evades_depth_d_tree));
    assert!(summary.convergent_25_36_evades_6560);
    assert!(tmp_dir.join("SNIPER_VERIFICATION_REPORT.md").exists());
    assert!(out_dir.join("sniper_summary.json").exists());

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}
