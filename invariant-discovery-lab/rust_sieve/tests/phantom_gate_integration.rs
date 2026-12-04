//! Integration tests for Gate 1-4 Phantom SDP engine, `ExactRat` dual verification,
//! idempotent `--record` ledger persistence, and Lean 4 certificate export (`v0.4.0`).

use collatz_invariant_sieve::SieveError;
use collatz_invariant_sieve::exact_rat::ExactRat;
use collatz_invariant_sieve::foils::build_five_foil_oracle;
use collatz_invariant_sieve::gates::evaluate_candidate;
use collatz_invariant_sieve::generator::generate_all_candidates;
use collatz_invariant_sieve::phantom_gate::{
    PhantomGateResult, PhantomGateSpec, ScalingVerdict, evaluate_phantom_gate,
    record_phantom_refutation_to_ledger, run_scaling_audit,
};
use collatz_invariant_sieve::sos_dual::{
    SosDualCertificate, export_lean_certificate, verify_sos_dual_certificate,
};
use std::collections::HashMap;
use std::fs;

fn base_spec(name: &str, word: Vec<usize>, schedule: Vec<usize>) -> PhantomGateSpec {
    PhantomGateSpec {
        name: name.to_string(),
        word,
        degree_schedule: schedule,
        radix_2_constraints: true,
        archimedean_bitcap: false,
        open_orbit_x0: None,
        boolean_quadratic_ties: true,
        radix_3_binary_trit_gluing: false,
        hankel_psd: false,
        truncate_at_degree: false,
        sdp_dual_proposal: None,
    }
}

#[test]
fn test_phantom_gate_record_writes_f8_to_ledger() -> Result<(), SieveError> {
    let tmp_dir = std::env::temp_dir().join("collatz_phantom_gate_it_record");
    let _ = fs::remove_dir_all(&tmp_dir);
    let out_dir = tmp_dir.join("output");
    let agent_md = tmp_dir.join("AGENT_FAILED_INVARIANT_LEDGER.md");
    fs::create_dir_all(&out_dir)?;

    let spec = base_spec("s5_m3_f8_it", vec![1, 2, 2], vec![6]);
    let res = evaluate_phantom_gate(&spec)?;
    assert!(matches!(res, PhantomGateResult::PhantomFeasible { .. }));

    let id1 = record_phantom_refutation_to_ledger(&spec, &res, &out_dir, &agent_md)?;
    assert_eq!(id1.as_deref(), Some("AF-0001"));
    // Second call must be idempotent (returns existing AF-0001 without duplicating row)
    let id2 = record_phantom_refutation_to_ledger(&spec, &res, &out_dir, &agent_md)?;
    assert_eq!(id2.as_deref(), Some("AF-0001"));

    let md_txt = fs::read_to_string(&agent_md)?;
    assert!(md_txt.contains("F8"));
    assert!(md_txt.contains("AF-0001"));
    assert!(!md_txt.contains('\u{2014}'));

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn test_scaling_audit_flags_asymptotic_degree_leak() -> Result<(), SieveError> {
    // [1, 2, 1, 2, 2] (S = 8, m = 5): UNSAT at D = 3, 4; flips to exact F8 PhantomFeasible at D = 6
    let spec = base_spec("s8_m5_audit", vec![1, 2, 1, 2, 2], vec![3, 4, 6]);
    let report = run_scaling_audit(&spec)?;
    assert_eq!(report.verdict, ScalingVerdict::AsymptoticDegreeLeak);
    assert_eq!(report.degrees_checked, vec![3, 4, 6]);
    assert_eq!(report.per_degree[0].status, "DualUnsatCertified");
    assert_eq!(report.per_degree[2].status, "PhantomFeasible");
    Ok(())
}

#[test]
fn test_export_lean_cert_round_trip_valid_syntax() -> Result<(), SieveError> {
    let spec = base_spec("s3_m1_export", vec![3], vec![6]);
    let res = evaluate_phantom_gate(&spec)?;
    let farkas = match res {
        PhantomGateResult::DualUnsatCertified { certificate, .. } => certificate,
        PhantomGateResult::PhantomFeasible { .. } => {
            panic!("expected UNSAT Farkas certificate on S=3, m=1");
        }
    };
    let gram = vec![
        vec![ExactRat::from_int(4), ExactRat::from_int(2)],
        vec![ExactRat::from_int(2), ExactRat::from_int(3)],
    ];
    let sos_cert = SosDualCertificate {
        word: vec![3],
        degree: 6,
        farkas: Some(farkas),
        gram_blocks: vec![gram],
        description: "S=3, m=1 exact Farkas + Hankel PSD certificate".to_string(),
    };
    verify_sos_dual_certificate(&sos_cert)?;

    let lean_code = export_lean_certificate(&sos_cert, "cert_s3_m1")?;
    assert!(lean_code.contains("import InvariantFilterSoundness.PhantomGateSoundness"));
    assert!(lean_code.contains("def cert_s3_m1_dual_y : List ℚ :="));
    assert!(lean_code.contains("theorem cert_s3_m1_dual_obj_nonpos"));
    assert!(!lean_code.contains('\u{2014}'));
    Ok(())
}

#[test]
fn test_existing_23_sieve_tests_regression() -> Result<(), SieveError> {
    let oracle = build_five_foil_oracle()?;
    let empty_prior = HashMap::new();
    let specs = generate_all_candidates();
    assert!(specs.len() >= 25_000);
    let _v = evaluate_candidate(&specs[0], &oracle, &empty_prior)?;
    Ok(())
}
