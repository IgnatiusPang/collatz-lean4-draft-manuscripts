//! CLI entry point for `collatz_invariant_sieve`.
//!
//! Supports:
//! - `mass-sieve` (default when no subcommand is passed): runs the Rayon-parallelised 4-gate sweep.
//! - `sniper`: runs surgical falsification probes against universal `\forall` conjectures (`SNIPER_VERIFICATION_REPORT.md`).
//! - `check <spec.json> [--record]`: screens ad-hoc candidate specs and optionally persists failures.
//! - `query-profile [--foil <tag>]`: prints the compact multi-layer failure taxonomy profile.
//! - `phantom-gate <spec.json> [--record]`: runs Gate-1 ExactRat LP phantom check (`F8`/`F9`).
//! - `verify-sos-dual <cert.json>`: validates an exact rational Farkas/`LDL^T` SOS certificate.
//! - `scaling-audit <spec.json>`: sweeps `degree_schedule` to detect `AsymptoticDegreeLeak`.
//! - `export-lean-cert <cert.json>`: exports a verified rational dual certificate as Lean 4 syntax.
//! - `frey-biradix-cg [<spec.json> | --battery] [--record]`: Campaign 5 Scanner `R1` RLT + Stokes engine.
//! - `cantor-intersection-sieve [--max-n <N>]`: Campaign 5 Scanner `R2` `3`-adic Cantor pinch.
//! - `scrambled-word-sniper [<batch.json>] [--record]`: Campaign 5 Scanner `R3` `r(w) = Theta(S)` sniper.
//! - `open-mixture-moment-gate [--record]`: Campaign 6 `Trap #14` open-orbit moment barrier (`AF-0006`).
//! - `three-adic-fourier-gate [--record]`: `DE-0024` 3-adic low-frequency Fourier & renewal barrier (`AF-0007`).
//! - `treadmill-audit [<spec.json> | --self-check]`: Pre-Lean anti-treadmill & tautology gate (`v0.8.0`).

use collatz_invariant_sieve::SieveError;
use collatz_invariant_sieve::cantor_sieve::run_cantor_intersection_sieve;
use collatz_invariant_sieve::ledger::{
    check_and_record_candidates, parse_candidate_specs_json, query_failure_profile,
};
use collatz_invariant_sieve::phantom_gate::{
    PhantomGateSpec, evaluate_phantom_gate, record_phantom_refutation_to_ledger,
    run_frey_biradix_cg_battery, run_scaling_audit,
};
use collatz_invariant_sieve::fourier_3adic_gate::{
    record_three_adic_fourier_refutation_to_ledger, run_three_adic_fourier_barrier_gate,
};
use collatz_invariant_sieve::poincare_moment_gate::{
    record_open_mixture_refutation_to_ledger, run_open_mixture_moment_gate,
};
use collatz_invariant_sieve::treadmill_audit::{
    LeanProposalSpec, audit_lean_proposal, run_treadmill_audit_self_check,
};
use collatz_invariant_sieve::registry::run_mass_sieve;
use collatz_invariant_sieve::sniper::{run_scrambled_word_sniper, run_sniper_campaign};
use collatz_invariant_sieve::sos_dual::{
    SosDualCertificate, export_lean_certificate, verify_sos_dual_certificate,
};
use serde_json::json;
use std::fs;
use std::path::PathBuf;

fn main() -> Result<(), SieveError> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lab_dir = manifest_dir.parent().ok_or_else(|| {
        SieveError::InvalidParameter("expected parent invariant-discovery-lab directory".to_string())
    })?;

    let prior_path = lab_dir
        .join("simulations")
        .join("failed_invariants_registry.json");
    let output_dir = manifest_dir.join("output");
    let markdown_path = lab_dir.join("MASS_FAILED_INVARIANT_REGISTRY.md");
    let agent_md_path = lab_dir.join("AGENT_FAILED_INVARIANT_LEDGER.md");

    let args: Vec<String> = std::env::args().skip(1).collect();
    let subcmd = args.first().map(String::as_str).unwrap_or("mass-sieve");

    match subcmd {
        "mass-sieve" => {
            let summary = run_mass_sieve(&prior_path, &output_dir, &markdown_path)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(())
        }
        "sniper" => {
            let summary = run_sniper_campaign(&prior_path, &output_dir, lab_dir, &agent_md_path)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(())
        }
        "check" => {
            let spec_path = args.get(1).ok_or_else(|| {
                SieveError::InvalidParameter(
                    "missing <spec.json>; usage: collatz_invariant_sieve check <spec.json> [--record]".to_string(),
                )
            })?;
            let record_failures = args.iter().any(|a| a == "--record");
            let raw = fs::read_to_string(spec_path)?;
            let specs = parse_candidate_specs_json(&raw)?;
            let report = check_and_record_candidates(
                &specs,
                record_failures,
                &prior_path,
                &output_dir,
                &agent_md_path,
            )?;
            println!("{}", serde_json::to_string_pretty(&report)?);
            Ok(())
        }
        "query-profile" => {
            let foil_filter = args
                .windows(2)
                .find_map(|w| if w[0] == "--foil" { Some(w[1].as_str()) } else { None });
            let profile = query_failure_profile(foil_filter, &prior_path, &output_dir)?;
            println!("{}", serde_json::to_string_pretty(&profile)?);
            Ok(())
        }
        "phantom-gate" => {
            let spec_path = args.get(1).ok_or_else(|| {
                SieveError::InvalidParameter(
                    "missing <spec.json>; usage: collatz_invariant_sieve phantom-gate <spec.json> [--record]".to_string(),
                )
            })?;
            let record_failures = args.iter().any(|a| a == "--record");
            let raw = fs::read_to_string(spec_path)?;
            let spec: PhantomGateSpec = serde_json::from_str(&raw)?;
            let result = evaluate_phantom_gate(&spec)?;
            let recorded_id = if record_failures {
                record_phantom_refutation_to_ledger(&spec, &result, &output_dir, &agent_md_path)?
            } else {
                None
            };
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "spec_name": spec.name,
                    "record_mode": record_failures,
                    "recorded_id": recorded_id,
                    "result": result,
                }))?
            );
            Ok(())
        }
        "verify-sos-dual" => {
            let cert_path = args.get(1).ok_or_else(|| {
                SieveError::InvalidParameter(
                    "missing <cert.json>; usage: collatz_invariant_sieve verify-sos-dual <cert.json>".to_string(),
                )
            })?;
            let raw = fs::read_to_string(cert_path)?;
            let cert: SosDualCertificate = serde_json::from_str(&raw)?;
            verify_sos_dual_certificate(&cert)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "status": "VALID_EXACT_SOS_DUAL",
                    "word": cert.word,
                    "degree": cert.degree,
                    "gram_blocks": cert.gram_blocks.len(),
                }))?
            );
            Ok(())
        }
        "scaling-audit" => {
            let spec_path = args.get(1).ok_or_else(|| {
                SieveError::InvalidParameter(
                    "missing <spec.json>; usage: collatz_invariant_sieve scaling-audit <spec.json>".to_string(),
                )
            })?;
            let raw = fs::read_to_string(spec_path)?;
            let spec: PhantomGateSpec = serde_json::from_str(&raw)?;
            let report = run_scaling_audit(&spec)?;
            println!("{}", serde_json::to_string_pretty(&report)?);
            Ok(())
        }
        "export-lean-cert" => {
            let cert_path = args.get(1).ok_or_else(|| {
                SieveError::InvalidParameter(
                    "missing <cert.json>; usage: collatz_invariant_sieve export-lean-cert <cert.json>".to_string(),
                )
            })?;
            let thm_name = args.get(2).map(String::as_str).unwrap_or("exported_dual_cert");
            let raw = fs::read_to_string(cert_path)?;
            let cert: SosDualCertificate = serde_json::from_str(&raw)?;
            let lean_src = export_lean_certificate(&cert, thm_name)?;
            println!("{lean_src}");
            Ok(())
        }
        "frey-biradix-cg" => {
            let record_failures = args.iter().any(|a| a == "--record");
            let use_battery = args.iter().any(|a| a == "--battery")
                || args.get(1).is_none_or(|a| a.starts_with("--"));
            if use_battery {
                let summary = run_frey_biradix_cg_battery(&output_dir)?;
                println!("{}", serde_json::to_string_pretty(&summary)?);
            } else {
                let spec_path = &args[1];
                let raw = fs::read_to_string(spec_path)?;
                let mut spec: PhantomGateSpec = serde_json::from_str(&raw)?;
                spec.rlt_mccormick_stokes = true;
                let report = run_scaling_audit(&spec)?;
                if record_failures && report.verdict != collatz_invariant_sieve::phantom_gate::ScalingVerdict::UniformUnsat {
                    let first_res = evaluate_phantom_gate(&spec)?;
                    let _ = record_phantom_refutation_to_ledger(&spec, &first_res, &output_dir, &agent_md_path)?;
                }
                println!("{}", serde_json::to_string_pretty(&report)?);
            }
            Ok(())
        }
        "cantor-intersection-sieve" => {
            let max_n = args
                .windows(2)
                .find_map(|w| if w[0] == "--max-n" { w[1].parse::<usize>().ok() } else { None })
                .unwrap_or(19);
            let summary = run_cantor_intersection_sieve(max_n, &output_dir)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(())
        }
        "scrambled-word-sniper" => {
            let record_failures = args.iter().any(|a| a == "--record");
            let spec_opt = args.get(1).filter(|a| !a.starts_with("--"));
            let summary = run_scrambled_word_sniper(&output_dir)?;
            if let Some(spec_path) = spec_opt {
                let raw = fs::read_to_string(spec_path)?;
                let specs = parse_candidate_specs_json(&raw)?;
                let report = check_and_record_candidates(
                    &specs,
                    record_failures,
                    &prior_path,
                    &output_dir,
                    &agent_md_path,
                )?;
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({
                        "scrambled_sniper": summary,
                        "candidate_audit": report,
                    }))?
                );
            } else {
                println!("{}", serde_json::to_string_pretty(&summary)?);
            }
            Ok(())
        }
        "open-mixture-moment-gate" => {
            let record_failures = args.iter().any(|a| a == "--record");
            let rec_id = if record_failures {
                Some(record_open_mixture_refutation_to_ledger(
                    &output_dir,
                    &agent_md_path,
                )?)
            } else {
                None
            };
            let summary = run_open_mixture_moment_gate(Some(&output_dir), rec_id)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(())
        }
        "three-adic-fourier-gate" => {
            let record_failures = args.iter().any(|a| a == "--record");
            let rec_id = if record_failures {
                Some(record_three_adic_fourier_refutation_to_ledger(
                    &output_dir,
                    &agent_md_path,
                )?)
            } else {
                None
            };
            let summary = run_three_adic_fourier_barrier_gate(Some(&output_dir), rec_id)?;
            println!("{}", serde_json::to_string_pretty(&summary)?);
            Ok(())
        }
        "treadmill-audit" => {
            let use_self_check = args.iter().any(|a| a == "--self-check")
                || args.get(1).is_none_or(|a| a.starts_with("--"));
            if use_self_check {
                let summary = run_treadmill_audit_self_check();
                println!("{}", serde_json::to_string_pretty(&summary)?);
            } else {
                let spec_path = &args[1];
                let raw = fs::read_to_string(spec_path)?;
                let spec: LeanProposalSpec = serde_json::from_str(&raw)?;
                let verdict = audit_lean_proposal(&spec);
                println!("{}", serde_json::to_string_pretty(&verdict)?);
            }
            Ok(())
        }
        "-h" | "--help" | "help" => {
            println!(
                "Usage: collatz_invariant_sieve [mass-sieve | sniper | check <spec.json> [--record] | query-profile [--foil <tag>] | phantom-gate <spec.json> [--record] | verify-sos-dual <cert.json> | scaling-audit <spec.json> | export-lean-cert <cert.json> | frey-biradix-cg [<spec.json> | --battery] | cantor-intersection-sieve [--max-n <N>] | scrambled-word-sniper [<spec.json>] [--record] | open-mixture-moment-gate [--record] | three-adic-fourier-gate [--record] | treadmill-audit [<spec.json> | --self-check]]"
            );
            Ok(())
        }
        other => Err(SieveError::InvalidParameter(format!(
            "unknown subcommand '{other}'; usage: collatz_invariant_sieve [mass-sieve | sniper | check <spec.json> [--record] | query-profile [--foil <tag>] | phantom-gate <spec.json> [--record] | verify-sos-dual <cert.json> | scaling-audit <spec.json> | export-lean-cert <cert.json>]"
        ))),
    }
}
