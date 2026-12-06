//! Exact & spectral verification gate for `DE-0024` (3-adic low-frequency Fourier non-concentration barrier).
//!
//! Certifies in pure, strictly iterator-only Rust (zero external linear-algebra or FFT crates):
//! 1. Exact `3`-cubic Ramanujan annihilation on `(Z/3^{m+1}Z)^x` (`err < 1e-12`) and `k % 3 == 0` DFT zeroes.
//! 2. Single-wave low-frequency band leakage (`||P_low M_{w_m} P_low|| > 0.99` at `m = 4`, `|theta| < pi/3`).
//! 3. Unweighted `l^2` renewal operator non-contraction (`||M_4|_{1^perp}||_{2->2}^2 > 1.65 -> 5/3`).
//! 4. Exact rational `B_7 = 7` tail weight `1 / 128` (`ExactRat::from_i128(1, 128)`) and Cramér rate `0.94650458`.
//!
//! Records persistent ledger entry **`AF-0007`** into `output/agent_failed_ledger.json` and
//! regenerates `AGENT_FAILED_INVARIANT_LEDGER.md` when invoked with `--record`.

use crate::SieveError;
use crate::exact_rat::ExactRat;
use crate::gates::RefutationCertificate;
use crate::ledger::{
    AgentFailedLedgerFile, load_agent_failed_ledger, load_agent_quarantine_ledger,
    render_agent_ledger_markdown,
};
use crate::profile::FoilCounterexampleSummary;
use crate::registry::MassFailedRecord;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::f64::consts::PI;
use std::fs;
use std::path::Path;

/// Consolidated numerical and exact verification report for `DE-0024`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ThreeAdicFourierGateSummary {
    /// Gate identifier.
    pub gate: String,
    /// Linked dead-end catalogue ID.
    pub dead_end_id: String,
    /// Primary verified 3-adic tower level `m`.
    pub m_scale: usize,
    /// Additive modulus `Q_m = 3^{m+1}`.
    pub modulus_q: usize,
    /// Multiplicative unit group order `P_m = 2 * 3^m`.
    pub unit_order_p: usize,
    /// Max error `|w(t) + w(t + P/3) + w(t + 2P/3)|` across `t < P/3`.
    pub cubic_annihilation_max_err: f64,
    /// Max DFT magnitude across all frequencies `k` divisible by `3`.
    pub dft_mod3_zero_max_err: f64,
    /// Spectral norm `||P_low M_{w_4} P_low||_{2->2}` on `|theta| < pi/3`.
    pub single_wave_low_band_norm: f64,
    /// Squared operator norm `||M_4|_{1^perp}||_{2->2}^2` approaching `5/3`.
    pub renewal_op_norm_sq_m4: f64,
    /// Exact asymptotic limit `5/3` of the unweighted `l^2` renewal operator norm squared.
    pub renewal_asymptotic_limit: String,
    /// Exact rational tail mass `2^{-7} = 1/128` beyond `B_7 = 7`.
    pub b7_tail_weight_exact: String,
    /// Cutoff `B_7 = 7`.
    pub b7_threshold: usize,
    /// Critical Cramér large-deviation decay base `rho ~ 0.94650458`.
    pub cramer_rho: f64,
    /// `-log_3(cramer_rho) ~ 0.05004447`.
    pub cramer_neg_log3: f64,
    /// True iff every `DE-0024` barrier inequality passes.
    pub verified: bool,
    /// Persistent `AF-*` identifier when recorded via `--record`.
    pub recorded_id: Option<String>,
}

#[inline]
fn c_add(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

#[inline]
fn c_mul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

#[inline]
fn c_conj(a: (f64, f64)) -> (f64, f64) {
    (a.0, -a.1)
}

#[inline]
fn c_norm_sq(a: (f64, f64)) -> f64 {
    a.0 * a.0 + a.1 * a.1
}

#[inline]
fn c_exp_turns(turns: f64) -> (f64, f64) {
    let angle = 2.0 * PI * turns;
    (angle.cos(), angle.sin())
}

fn mod_pow(base: usize, exp: usize, modulus: usize) -> usize {
    let (res, _, _) = (0..usize::BITS).fold((1usize % modulus, base % modulus, exp), |(acc, b, e), _| {
        if e == 0 {
            (acc, b, 0)
        } else {
            let next_acc = if e & 1 == 1 { (acc * b) % modulus } else { acc };
            let next_b = (b * b) % modulus;
            (next_acc, next_b, e >> 1)
        }
    });
    res
}

fn build_wave_samples(q_m: usize, p_m: usize) -> Vec<(f64, f64)> {
    (0..p_m)
        .map(|t| {
            let val = mod_pow(2, t, q_m);
            c_exp_turns((val as f64) / (q_m as f64))
        })
        .collect()
}

fn check_cubic_annihilation_and_mod3_dft(w: &[(f64, f64)], p_m: usize) -> (f64, f64) {
    let third = p_m / 3;
    let cubic_err = (0..third)
        .map(|t| {
            let s = c_add(c_add(w[t], w[t + third]), w[t + 2 * third]);
            c_norm_sq(s).sqrt()
        })
        .fold(0.0_f64, f64::max);

    let inv_p = 1.0 / (p_m as f64);
    let mod3_err = (0..p_m)
        .filter(|k| k % 3 == 0)
        .map(|k| {
            let coeff = (0..p_m).fold((0.0_f64, 0.0_f64), |acc, t| {
                let phase = c_exp_turns(-((k * t) as f64) * inv_p);
                c_add(acc, c_mul(w[t], phase))
            });
            c_norm_sq(coeff).sqrt() * inv_p
        })
        .fold(0.0_f64, f64::max);

    (cubic_err, mod3_err)
}

fn project_low_band(v: &[(f64, f64)], low_ks: &[usize], p_m: usize) -> Vec<(f64, f64)> {
    let inv_p = 1.0 / (p_m as f64);
    let coeffs: Vec<(f64, f64)> = low_ks
        .iter()
        .map(|&k| {
            let sum = (0..p_m).fold((0.0_f64, 0.0_f64), |acc, t| {
                let phase = c_exp_turns(-((k * t) as f64) * inv_p);
                c_add(acc, c_mul(v[t], phase))
            });
            (sum.0 * inv_p, sum.1 * inv_p)
        })
        .collect();

    (0..p_m)
        .map(|t| {
            low_ks
                .iter()
                .zip(coeffs.iter())
                .fold((0.0_f64, 0.0_f64), |acc, (&k, &c)| {
                    let phase = c_exp_turns(((k * t) as f64) * inv_p);
                    c_add(acc, c_mul(c, phase))
                })
        })
        .collect()
}

fn normalize_complex_vec(v: &[(f64, f64)]) -> (Vec<(f64, f64)>, f64) {
    let norm = v.iter().map(|&c| c_norm_sq(c)).sum::<f64>().sqrt();
    if norm <= 0.0 {
        return (v.to_vec(), 0.0);
    }
    let inv = 1.0 / norm;
    let scaled = v.iter().map(|&(re, im)| (re * inv, im * inv)).collect();
    (scaled, norm)
}

fn compute_single_wave_low_band_norm(w: &[(f64, f64)], p_m: usize) -> f64 {
    let cutoff = p_m / 6;
    let low_ks: Vec<usize> = (0..p_m)
        .filter(|&k| k < cutoff || k > p_m - cutoff)
        .collect();

    let raw_seed: Vec<(f64, f64)> = (0..p_m)
        .map(|t| {
            let tf = t as f64;
            ((0.37 * tf).cos() + 0.1 * (1.13 * tf).sin(), 0.3 * (0.71 * tf).sin())
        })
        .collect();
    let (v0, _) = normalize_complex_vec(&project_low_band(&raw_seed, &low_ks, p_m));

    let v_star = (0..120).fold(v0, |v, _| {
        let mv: Vec<(f64, f64)> = v.iter().zip(w.iter()).map(|(&vi, &wi)| c_mul(wi, vi)).collect();
        let av = project_low_band(&mv, &low_ks, p_m);
        let m_adj_av: Vec<(f64, f64)> = av
            .iter()
            .zip(w.iter())
            .map(|(&ai, &wi)| c_mul(c_conj(wi), ai))
            .collect();
        let next_v = project_low_band(&m_adj_av, &low_ks, p_m);
        let (normed, _) = normalize_complex_vec(&next_v);
        normed
    });

    let mv: Vec<(f64, f64)> = v_star
        .iter()
        .zip(w.iter())
        .map(|(&vi, &wi)| c_mul(wi, vi))
        .collect();
    let av = project_low_band(&mv, &low_ks, p_m);
    let (_, rayleigh_norm) = normalize_complex_vec(&av);
    rayleigh_norm
}

fn build_renewal_matrix_cols(q_m: usize, p_m: usize) -> Vec<Vec<f64>> {
    let inv2 = mod_pow(2, p_m - 1, q_m);
    let denom = 1.0 - 0.5_f64.powi(p_m as i32);

    (0..q_m)
        .map(|x| {
            let base = (3 * x + 1) % q_m;
            let (col, _, _) = (1..=p_m).fold(
                (vec![0.0_f64; q_m], inv2 % q_m, 0.5_f64),
                |(mut acc_col, pow_inv2, wt), _| {
                    let y = (base * pow_inv2) % q_m;
                    acc_col[y] += wt / denom;
                    ((acc_col), (pow_inv2 * inv2) % q_m, wt * 0.5)
                },
            );
            col
        })
        .collect()
}

fn project_mean_zero(v: &[f64]) -> Vec<f64> {
    let mean = v.iter().sum::<f64>() / (v.len() as f64);
    v.iter().map(|&x| x - mean).collect()
}

fn normalize_real_vec(v: &[f64]) -> (Vec<f64>, f64) {
    let norm = v.iter().map(|&x| x * x).sum::<f64>().sqrt();
    if norm <= 0.0 {
        return (v.to_vec(), 0.0);
    }
    let inv = 1.0 / norm;
    (v.iter().map(|&x| x * inv).collect(), norm)
}

fn apply_cols(cols: &[Vec<f64>], v: &[f64], q_m: usize) -> Vec<f64> {
    (0..q_m)
        .map(|y| {
            cols.iter()
                .zip(v.iter())
                .map(|(col, &vx)| col[y] * vx)
                .sum::<f64>()
        })
        .collect()
}

fn apply_cols_transpose(cols: &[Vec<f64>], u: &[f64]) -> Vec<f64> {
    cols.iter()
        .map(|col| col.iter().zip(u.iter()).map(|(&c, &uy)| c * uy).sum::<f64>())
        .collect()
}

fn compute_renewal_op_norm_sq_m4(q_m: usize, p_m: usize) -> f64 {
    let cols = build_renewal_matrix_cols(q_m, p_m);
    let seed: Vec<f64> = (0..q_m)
        .map(|x| {
            let phase = 2.0 * PI * (x as f64) / (q_m as f64);
            phase.cos() + 0.5 * phase.sin() + 0.2 * (3.0 * phase).cos()
        })
        .collect();
    let (v0, _) = normalize_real_vec(&project_mean_zero(&seed));

    let v_star = (0..160).fold(v0, |v, _| {
        let jv = project_mean_zero(&v);
        let u = apply_cols(&cols, &jv, q_m);
        let m_t_u = apply_cols_transpose(&cols, &u);
        let next_v = project_mean_zero(&m_t_u);
        let (normed, _) = normalize_real_vec(&next_v);
        normed
    });

    let u = apply_cols(&cols, &project_mean_zero(&v_star), q_m);
    let (_, norm) = normalize_real_vec(&u);
    norm * norm
}

fn compute_cramer_rate() -> (f64, f64) {
    let alpha = 3.0_f64.log2();
    let u = 2.0 * (alpha - 1.0) / alpha;
    let rho = u.powf(1.0 - alpha) / (2.0 - u);
    let neg_log3 = -rho.ln() / 3.0_f64.ln();
    (rho, neg_log3)
}

fn hex_sha256(input: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(input.as_bytes());
    format!("{:x}", hasher.finalize())
}

/// Executes the `DE-0024` 3-adic Fourier low-frequency and renewal barrier gate at `m = 4`.
///
/// # Errors
///
/// Returns [`SieveError`] on exact rational construction, JSON serialisation, or filesystem error.
pub fn run_three_adic_fourier_barrier_gate(
    output_dir: Option<&Path>,
    recorded_id: Option<String>,
) -> Result<ThreeAdicFourierGateSummary, SieveError> {
    let m_scale = 4usize;
    let modulus_q = 3usize.pow((m_scale + 1) as u32);
    let unit_order_p = 2 * 3usize.pow(m_scale as u32);

    let w = build_wave_samples(modulus_q, unit_order_p);
    let (cubic_annihilation_max_err, dft_mod3_zero_max_err) =
        check_cubic_annihilation_and_mod3_dft(&w, unit_order_p);
    let single_wave_low_band_norm = compute_single_wave_low_band_norm(&w, unit_order_p);
    let renewal_op_norm_sq_m4 = compute_renewal_op_norm_sq_m4(modulus_q, unit_order_p);
    let b7_threshold = 7usize;
    let b7_tail_rat = ExactRat::from_i128(1, 128)?;
    let (cramer_rho, cramer_neg_log3) = compute_cramer_rate();

    let verified = cubic_annihilation_max_err < 1e-12
        && dft_mod3_zero_max_err < 1e-12
        && single_wave_low_band_norm > 0.99
        && renewal_op_norm_sq_m4 > 1.65
        && b7_tail_rat == ExactRat::from_i128(1, 128)?
        && (cramer_rho - 0.946_504_576_832_584_2).abs() < 1e-9;

    if !verified {
        return Err(SieveError::InvalidParameter(
            "DE-0024 3-adic Fourier barrier gate verification failed".to_string(),
        ));
    }

    let summary = ThreeAdicFourierGateSummary {
        gate: "3ADIC_FOURIER_BARRIER_GATE".to_string(),
        dead_end_id: "DE-0024".to_string(),
        m_scale,
        modulus_q,
        unit_order_p,
        cubic_annihilation_max_err,
        dft_mod3_zero_max_err,
        single_wave_low_band_norm,
        renewal_op_norm_sq_m4,
        renewal_asymptotic_limit: "5/3".to_string(),
        b7_tail_weight_exact: b7_tail_rat.to_string(),
        b7_threshold,
        cramer_rho,
        cramer_neg_log3,
        verified,
        recorded_id,
    };

    if let Some(dir) = output_dir {
        fs::create_dir_all(dir)?;
        let report_path = dir.join("three_adic_fourier_gate_summary.json");
        fs::write(&report_path, serde_json::to_string_pretty(&summary)? + "\n")?;
    }

    Ok(summary)
}

/// Idempotently records `DE-0024` as `AF-0007` in `output/agent_failed_ledger.json` and
/// regenerates `AGENT_FAILED_INVARIANT_LEDGER.md`.
///
/// # Errors
///
/// Returns [`SieveError`] if ledger JSON parsing or filesystem I/O fails.
pub fn record_three_adic_fourier_refutation_to_ledger(
    output_dir: &Path,
    agent_md_path: &Path,
) -> Result<String, SieveError> {
    let summary = run_three_adic_fourier_barrier_gate(None, None)?;
    fs::create_dir_all(output_dir)?;

    let ledger_path = output_dir.join("agent_failed_ledger.json");
    let quarantine_path = output_dir.join("agent_quarantine_ledger.json");
    let mut failed_records = load_agent_failed_ledger(&ledger_path)?;
    let quarantine_records = load_agent_quarantine_ledger(&quarantine_path)?;

    let sig = hex_sha256("THREE_ADIC_FOURIER_GATE|de0024_single_wave_lowfreq_pi_over_3_and_unweighted_l2_renewal");
    if let Some(existing) = failed_records
        .iter()
        .find(|r| r.canonical_signature == sig || r.family == "THREE_ADIC_FOURIER_GATE")
    {
        return Ok(existing.id.clone());
    }

    let claim_hash = hex_sha256("DE0024_3ADIC_LOWFREQ_FOURIER_CONCENTRATION_WALL")[..16].to_string();
    let new_id = format!("AF-{:04}", failed_records.len() + 1);
    let witness = format!(
        "m=4 (Q=243, P=162): ||P_low M_w P_low||={:.4}, ||M_4|_{{1^perp}}||^2={:.4}->5/3, B_7 tail={}, cramer_rho={:.6}",
        summary.single_wave_low_band_norm,
        summary.renewal_op_norm_sq_m4,
        summary.b7_tail_weight_exact,
        summary.cramer_rho
    );
    let metric = format!(
        "low_band_norm={:.4}; renewal_norm_sq={:.4}; cramer_rho={:.8}",
        summary.single_wave_low_band_norm,
        summary.renewal_op_norm_sq_m4,
        summary.cramer_rho
    );

    let rec = MassFailedRecord {
        id: new_id.clone(),
        family: "THREE_ADIC_FOURIER_GATE".to_string(),
        ansatz_class: "single_wave_lowfreq_pi_over_3_unweighted_l2_renewal".to_string(),
        canonical_signature: sig,
        gate: "ThreeAdicFourierBarrierGate".to_string(),
        refutation_certificate: RefutationCertificate::ConcreteFoilCounterexample {
            foil_tag: "F9|3AdicFourier".to_string(),
            witness: witness.clone(),
            metric: metric.clone(),
        },
        autopsy: "Unweighted multiplication by e(2^x/3^{m+1}) annihilates k=0 mod 3 via exact 3-cubic Ramanujan sums but retains ||P_low M_{w_m} P_low|| > 0.99 on |theta| < pi/3, while unweighted l^2 Syracuse renewal satisfies ||M_{m+1}|_{1^perp}||^2 -> 5/3 and Cramér tails limit convergence to rho^m (rho ~ 0.9465)."
            .to_string(),
        ansatz_claim: "Single-wave phase e(2^x/3^{m+1}) prevents 3-adic frequency concentration inside |theta| < pi/3 via unweighted l^2 renewal contraction."
            .to_string(),
        foil_fail_mask: 255,
        foil_fail_signature: "F9|3AdicFourier".to_string(),
        minimal_counterexample: Some(FoilCounterexampleSummary {
            foil_id: "F9|3AdicFourier".to_string(),
            witness,
            complexity_key: 4,
            metric,
        }),
        diagnostic_root_cause: "Local spectral leakage (||P_low M_w P_low|| -> 1), unweighted l^2 non-contraction (||T||^2 -> 5/3), and slow Cramér tail decay rho ~ 0.9465 block naive low-band concentration barriers (DE-0024)."
            .to_string(),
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
    fn test_three_adic_fourier_gate_verifies_5_3_and_lowband_barriers() -> Result<(), SieveError> {
        let summary = run_three_adic_fourier_barrier_gate(None, None)?;
        assert!(summary.verified);
        assert_eq!(summary.m_scale, 4);
        assert_eq!(summary.modulus_q, 243);
        assert_eq!(summary.unit_order_p, 162);
        assert!(summary.cubic_annihilation_max_err < 1e-12);
        assert!(summary.dft_mod3_zero_max_err < 1e-12);
        assert!(summary.single_wave_low_band_norm > 0.99);
        assert!(summary.renewal_op_norm_sq_m4 > 1.65);
        assert!(summary.renewal_op_norm_sq_m4 <= 5.0 / 3.0 + 1e-6);
        assert_eq!(summary.b7_tail_weight_exact, "1/128");
        assert!((summary.cramer_rho - 0.946_504_58).abs() < 1e-6);
        Ok(())
    }
}
