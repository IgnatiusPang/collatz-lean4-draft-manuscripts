//! CLI entry point for `collatz_invariant_sieve`.
//!
//! Supports:
//! - `mass-sieve` (default when no subcommand is passed): runs the Rayon-parallelised 4-gate sweep.
//! - `sniper`: runs surgical falsification probes against universal `\forall` conjectures (`SNIPER_VERIFICATION_REPORT.md`).
//! - `check <spec.json> [--record]`: screens ad-hoc candidate specs and optionally persists failures.
//! - `query-profile [--foil <tag>]`: prints the compact multi-layer failure taxonomy profile.

use collatz_invariant_sieve::SieveError;
use collatz_invariant_sieve::ledger::{
    check_and_record_candidates, parse_candidate_specs_json, query_failure_profile,
};
use collatz_invariant_sieve::registry::run_mass_sieve;
use collatz_invariant_sieve::sniper::run_sniper_campaign;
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
        "-h" | "--help" | "help" => {
            println!("Usage: collatz_invariant_sieve [mass-sieve | sniper | check <spec.json> [--record] | query-profile [--foil <tag>]]");
            Ok(())
        }
        other => Err(SieveError::InvalidParameter(format!(
            "unknown subcommand '{other}'; usage: collatz_invariant_sieve [mass-sieve | sniper | check <spec.json> [--record] | query-profile [--foil <tag>]]"
        ))),
    }
}
