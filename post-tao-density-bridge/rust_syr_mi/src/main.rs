//! Exact Rayon-parallelised forward Syracuse `(R_s, A_s) mod 3^s` joint-distribution
//! and pre-exhaustion Orlicz `L log L` Green density benchmark engine (Campaign 15 Phase 0).
//!
//! Safety & Coding Standards:
//! - Zero `unsafe`, zero `panic!`, zero `unwrap()`, zero `expect()`.
//! - Iterator-combinator & `rayon` `.into_par_iter()` architecture (zero imperative `for` loops).

use rayon::prelude::*;
use serde::Serialize;
use std::f64::consts::PI;
use std::fs;
use std::path::Path;
use std::time::Instant;

#[derive(Debug, Clone, Serialize)]
struct StepMetrics {
    s: usize,
    a_min: usize,
    a_max: usize,
    captured_mass: f64,
    theoretic_tail_bound: f64,
    kl_pi_s: f64,
    mi_rs_as: f64,
    mi_fs_slice: f64,
    delta_mi: f64,
    cond_var_over_s: f64,
    weighted_renyi_factor: f64,
    weighted_renyi_fs_factor: f64,
    expected_log_peak: f64,
    twisted_char_sq_theta_005: f64,
    twisted_char_sq_theta_010: f64,
    twisted_char_sq_theta_025: f64,
    digit_mi_scaled: Vec<f64>,
}

#[derive(Debug, Clone, Serialize)]
struct ShellOrliczMetrics {
    m: usize,
    s1: usize,
    s2: usize,
    odd_shell_count: usize,
    target_window_count: usize,
    good_seed_fraction: f64,
    mean_g_mu: f64,
    orlicz_psi_g_mu: f64,
    lp_125_norm_mu: f64,
}

#[derive(Debug, Serialize)]
struct Phase0Report {
    max_s: usize,
    elapsed_seconds: f64,
    kill_switch_triggered: bool,
    step_metrics: Vec<StepMetrics>,
    shell_orlicz_metrics: Vec<ShellOrliczMetrics>,
}

fn pow3(exp: usize) -> Result<usize, String> {
    (0..exp).try_fold(1usize, |acc, _| {
        acc.checked_mul(3)
            .ok_or_else(|| format!("pow3 overflow at exp={exp}"))
    })
}

fn evolve_step(
    s_prev: usize,
    a_min_prev: usize,
    a_max_prev: usize,
    prev_table: &[f64],
    a_min_next: usize,
    a_max_next: usize,
) -> Result<Vec<f64>, String> {
    let mod_prev = pow3(s_prev)?;
    let mod_next = pow3(s_prev + 1)?;
    let width_prev = a_max_prev
        .checked_sub(a_min_prev)
        .and_then(|d| d.checked_add(1))
        .ok_or_else(|| "invalid prev A range".to_string())?;
    let width_next = a_max_next
        .checked_sub(a_min_next)
        .and_then(|d| d.checked_add(1))
        .ok_or_else(|| "invalid next A range".to_string())?;

    if prev_table.len() != mod_prev.saturating_mul(width_prev) {
        return Err("prev_table dimension mismatch".to_string());
    }

    let max_b = a_max_next.saturating_sub(a_min_prev);
    let weights: Vec<f64> = (0..=max_b).map(|b| 0.5_f64.powi(b as i32)).collect();

    let rows: Vec<Vec<f64>> = (0..mod_next)
        .into_par_iter()
        .map(|w_next| {
            if s_prev + 1 >= 1 && w_next % 3 == 0 {
                return vec![0.0_f64; width_next];
            }
            let mut row = vec![0.0_f64; width_next];
            let _ = (1..=max_b).fold(w_next % mod_next, |u_prev, b| {
                let u = (u_prev * 2) % mod_next;
                if u % 3 == 1 {
                    let w_prev = (u - 1) / 3;
                    let prev_offset = w_prev * width_prev;
                    let prev_slice = &prev_table[prev_offset..prev_offset + width_prev];
                    let wb = weights[b];
                    let k_end = width_prev.min(
                        (a_max_next + 1)
                            .saturating_sub(a_min_prev + b),
                    );
                    prev_slice[..k_end]
                        .iter()
                        .enumerate()
                        .for_each(|(idx, &p_val)| {
                            if p_val > 0.0 {
                                let a_new = a_min_prev + idx + b;
                                if a_new >= a_min_next && a_new <= a_max_next {
                                    row[a_new - a_min_next] += p_val * wb;
                                }
                            }
                        });
                }
                u
            });
            row
        })
        .collect();

    Ok(rows.into_iter().flatten().collect())
}

fn compute_digit_mi_profile(
    s: usize,
    width_a: usize,
    table: &[f64],
    total_mass: f64,
) -> Result<Vec<f64>, String> {
    (0..s)
        .map(|k| {
            let mod_k = pow3(k)?;
            let mod_k1 = pow3(k + 1)?;
            let stride = pow3(s - k - 1)?;
            // Project onto Z / 3^{k+1} Z: w mod 3^{k+1}
            let mut proj_k1 = vec![0.0_f64; mod_k1 * width_a];
            table
                .chunks_exact(width_a)
                .enumerate()
                .for_each(|(w, row)| {
                    let r = w % mod_k1;
                    let dst = &mut proj_k1[r * width_a..(r + 1) * width_a];
                    dst.iter_mut().zip(row.iter()).for_each(|(d, &v)| *d += v);
                });
            let _ = stride;
            // Conditional MI: I(digit_k(R_s); A_s | R_s mod 3^k)
            let mi_k: f64 = (0..mod_k)
                .into_par_iter()
                .map(|base| {
                    let mut p_base_a = vec![0.0_f64; width_a];
                    let mut p_base_j = [0.0_f64; 3];
                    (0..3usize).for_each(|j| {
                        let r = base + j * mod_k;
                        let slice = &proj_k1[r * width_a..(r + 1) * width_a];
                        let sum_j: f64 = slice.iter().sum();
                        p_base_j[j] = sum_j;
                        p_base_a
                            .iter_mut()
                            .zip(slice.iter())
                            .for_each(|(acc, &v)| *acc += v);
                    });
                    let p_base: f64 = p_base_j.iter().sum();
                    if p_base <= 1e-30 {
                        return 0.0;
                    }
                    (0..3usize)
                        .map(|j| {
                            let pj = p_base_j[j];
                            if pj <= 1e-30 {
                                return 0.0;
                            }
                            let r = base + j * mod_k;
                            let slice = &proj_k1[r * width_a..(r + 1) * width_a];
                            slice
                                .iter()
                                .zip(p_base_a.iter())
                                .map(|(&p_ja, &p_a)| {
                                    if p_ja > 1e-30 && p_a > 1e-30 {
                                        p_ja * ((p_ja * p_base) / (pj * p_a)).ln()
                                    } else {
                                        0.0
                                    }
                                })
                                .sum::<f64>()
                        })
                        .sum::<f64>()
                })
                .sum();
            Ok((s as f64) * (mi_k / total_mass.max(1e-30)))
        })
        .collect()
}

fn summarize_step(
    s: usize,
    a_min: usize,
    a_max: usize,
    table: &[f64],
    prev_mi: f64,
) -> Result<StepMetrics, String> {
    let mod_s = pow3(s)?;
    let width_a = a_max - a_min + 1;
    let mod_s_f = mod_s as f64;
    let fs_lo = ((1.9 * (s as f64)).ceil() as usize).max(a_min);
    let fs_hi = ((2.1 * (s as f64)).floor() as usize).min(a_max);

    let mut q_a = vec![0.0_f64; width_a];
    table.chunks_exact(width_a).for_each(|row| {
        q_a.iter_mut().zip(row.iter()).for_each(|(q, &v)| *q += v);
    });
    let captured_mass: f64 = q_a.iter().sum();

    let h_a: f64 = q_a
        .iter()
        .map(|&q| if q > 1e-300 { -q * q.ln() } else { 0.0 })
        .sum();

    let cos_005: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.05 * (a as f64)).cos())
        .collect();
    let sin_005: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.05 * (a as f64)).sin())
        .collect();
    let cos_010: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.10 * (a as f64)).cos())
        .collect();
    let sin_010: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.10 * (a as f64)).sin())
        .collect();
    let cos_025: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.25 * (a as f64)).cos())
        .collect();
    let sin_025: Vec<f64> = (a_min..=a_max)
        .map(|a| (2.0 * PI * 0.25 * (a as f64)).sin())
        .collect();

    // Accumulate row-level functionals in parallel over w in Z / 3^s Z
    let (
        kl_sum,
        neg_h_a_given_w,
        mi_fs_raw,
        cond_var_sum,
        renyi_sum,
        renyi_fs_sum,
        log_peak_sum,
        tw_005_sum,
        tw_010_sum,
        tw_025_sum,
    ) = table
        .par_chunks_exact(width_a)
        .map(|row| {
            let pi_w: f64 = row.iter().sum();
            if pi_w <= 1e-300 {
                return (0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
            }
            let kl_w = pi_w * (mod_s_f * pi_w).ln();
            let neg_h_w: f64 = row
                .iter()
                .map(|&p| if p > 1e-300 { p * (p / pi_w).ln() } else { 0.0 })
                .sum();
            let mi_fs_w: f64 = if fs_lo <= fs_hi {
                (fs_lo..=fs_hi)
                    .map(|a| {
                        let idx = a - a_min;
                        let p = row[idx];
                        let q = q_a[idx];
                        if p > 1e-300 && q > 1e-300 {
                            p * (p / (pi_w * q)).ln()
                        } else {
                            0.0
                        }
                    })
                    .sum()
            } else {
                0.0
            };
            let mean_a: f64 = row
                .iter()
                .enumerate()
                .map(|(idx, &p)| ((a_min + idx) as f64) * (p / pi_w))
                .sum();
            let var_a: f64 = row
                .iter()
                .enumerate()
                .map(|(idx, &p)| {
                    let diff = ((a_min + idx) as f64) - mean_a;
                    diff * diff * (p / pi_w)
                })
                .sum();
            let sq_sum: f64 = row.iter().map(|&p| p * p).sum();
            let sq_fs_sum: f64 = if fs_lo <= fs_hi {
                row[(fs_lo - a_min)..=(fs_hi - a_min)]
                    .iter()
                    .map(|&p| p * p)
                    .sum()
            } else {
                0.0
            };
            let max_p: f64 = row.iter().copied().fold(0.0_f64, f64::max);
            let log_peak_w = if max_p > 1e-300 {
                pi_w * ((s as f64).sqrt() * mod_s_f * max_p).ln()
            } else {
                0.0
            };
            let (re05, im05) = row.iter().enumerate().fold((0.0, 0.0), |(r, im), (i, &p)| {
                (r + p * cos_005[i], im + p * sin_005[i])
            });
            let (re10, im10) = row.iter().enumerate().fold((0.0, 0.0), |(r, im), (i, &p)| {
                (r + p * cos_010[i], im + p * sin_010[i])
            });
            let (re25, im25) = row.iter().enumerate().fold((0.0, 0.0), |(r, im), (i, &p)| {
                (r + p * cos_025[i], im + p * sin_025[i])
            });
            (
                kl_w,
                neg_h_w,
                mi_fs_w,
                pi_w * var_a,
                sq_sum / pi_w,
                sq_fs_sum / pi_w,
                log_peak_w,
                (re05 * re05 + im05 * im05) / pi_w,
                (re10 * re10 + im10 * im10) / pi_w,
                (re25 * re25 + im25 * im25) / pi_w,
            )
        })
        .reduce(
            || (0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
            |a, b| {
                (
                    a.0 + b.0,
                    a.1 + b.1,
                    a.2 + b.2,
                    a.3 + b.3,
                    a.4 + b.4,
                    a.5 + b.5,
                    a.6 + b.6,
                    a.7 + b.7,
                    a.8 + b.8,
                    a.9 + b.9,
                )
            },
        );

    let mi_rs_as = h_a + neg_h_a_given_w;
    let digit_mi_scaled = compute_digit_mi_profile(s, width_a, table, captured_mass)?;
    let theoretic_tail_bound = 0.5_f64.powi((2 * s + 25) as i32);

    Ok(StepMetrics {
        s,
        a_min,
        a_max,
        captured_mass,
        theoretic_tail_bound,
        kl_pi_s: kl_sum,
        mi_rs_as,
        mi_fs_slice: mi_fs_raw,
        delta_mi: mi_rs_as - prev_mi,
        cond_var_over_s: cond_var_sum / (s as f64),
        weighted_renyi_factor: (s as f64).sqrt() * renyi_sum,
        weighted_renyi_fs_factor: (s as f64).sqrt() * renyi_fs_sum,
        expected_log_peak: log_peak_sum,
        twisted_char_sq_theta_005: tw_005_sum,
        twisted_char_sq_theta_010: tw_010_sum,
        twisted_char_sq_theta_025: tw_025_sum,
        digit_mi_scaled,
    })
}

fn syracuse_step(x: u128) -> (u128, u32) {
    let val = 3 * x + 1;
    let tz = val.trailing_zeros();
    (val >> tz, tz)
}

fn compute_shell_orlicz(m: usize) -> Result<ShellOrliczMetrics, String> {
    let s1 = ((0.10 * (m as f64)).floor() as usize).max(1);
    let s2 = ((0.30 * (m as f64)).floor() as usize).max(s1);
    let l_steps = s2 - s1 + 1;
    let m_lo_exp = (0.60 * (m as f64)).floor() as usize;
    let y_lo: u128 = 1u128 << m_lo_exp;
    let y_hi: u128 = 1u128 << m;
    let x_lo: u128 = 1u128 << m;
    let x_hi: u128 = 1u128 << (m + 1);

    let num_odd_x = ((x_hi - x_lo) / 2) as usize;
    let num_odd_y = ((y_hi.saturating_sub(y_lo)) / 2) as usize;
    if num_odd_y == 0 {
        return Err(format!("empty target window at m={m}"));
    }

    let chunk_size = 65_536usize;
    let num_chunks = num_odd_x.div_ceil(chunk_size);

    let (counts, good_total) = (0..num_chunks)
        .into_par_iter()
        .map(|cid| {
            let start_idx = cid * chunk_size;
            let end_idx = (start_idx + chunk_size).min(num_odd_x);
            let mut local_counts = vec![0u32; num_odd_y];
            let mut local_good = 0usize;
            (start_idx..end_idx).for_each(|k| {
                let x0 = x_lo + 2 * (k as u128) + 1;
                let (_, _, hits_in_win) =
                    (1..=s2).fold((x0, 0u32, 0usize), |(curr_x, a_sum, h_cnt), step| {
                        let (nx, b) = syracuse_step(curr_x);
                        let na = a_sum + b;
                        let new_hits = if step >= s1 && nx >= y_lo && nx < y_hi && (nx & 1) == 1 {
                            let y_idx = ((nx - y_lo) / 2) as usize;
                            local_counts[y_idx] += 1;
                            h_cnt + 1
                        } else {
                            h_cnt
                        };
                        (nx, na, new_hits)
                    });
                if hits_in_win > 0 {
                    local_good += 1;
                }
            });
            (local_counts, local_good)
        })
        .reduce(
            || (vec![0u32; num_odd_y], 0usize),
            |(mut acc_v, acc_g), (v, g)| {
                acc_v.iter_mut().zip(v.iter()).for_each(|(a, &b)| *a += b);
                (acc_v, acc_g + g)
            },
        );

    let z_m: f64 = (0..num_odd_y)
        .into_par_iter()
        .map(|idx| 1.0 / ((y_lo + 2 * (idx as u128) + 1) as f64))
        .sum();

    let norm_denom = (l_steps as f64) * (num_odd_x as f64);
    let (mean_g, orlicz_psi, lp_125_sum) = counts
        .par_iter()
        .enumerate()
        .map(|(idx, &cnt)| {
            if cnt == 0 {
                return (0.0, 0.0, 0.0);
            }
            let y = (y_lo + 2 * (idx as u128) + 1) as f64;
            let mu_y = (1.0 / y) / z_m;
            let g_y = ((cnt as f64) / norm_denom) / mu_y;
            let psi = g_y * (1.0 + g_y).ln();
            (mu_y * g_y, mu_y * psi, mu_y * g_y.powf(1.25))
        })
        .reduce(
            || (0.0, 0.0, 0.0),
            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
        );

    Ok(ShellOrliczMetrics {
        m,
        s1,
        s2,
        odd_shell_count: num_odd_x,
        target_window_count: num_odd_y,
        good_seed_fraction: (good_total as f64) / (num_odd_x as f64),
        mean_g_mu: mean_g,
        orlicz_psi_g_mu: orlicz_psi,
        lp_125_norm_mu: lp_125_sum.powf(1.0 / 1.25),
    })
}

fn run_phase0() -> Result<(), String> {
    let t0 = Instant::now();
    let max_s = 14usize;

    let (step_metrics, _, _, _) = (1..=max_s).try_fold(
        (Vec::with_capacity(max_s), 0usize, 0usize, vec![1.0_f64]),
        |(mut acc, a_min_prev, a_max_prev, prev_table), s| -> Result<_, String> {
            let a_min_next = s;
            let a_max_next = 4 * s + 30;
            let next_table = evolve_step(
                s - 1,
                a_min_prev,
                a_max_prev,
                &prev_table,
                a_min_next,
                a_max_next,
            )?;
            let prev_mi = acc.last().map_or(0.0, |m: &StepMetrics| m.mi_rs_as);
            let metrics = summarize_step(s, a_min_next, a_max_next, &next_table, prev_mi)?;
            println!(
                "s={:2}: KL={:.6}, I(R;A)={:.6} (dI={:+.6}), Var/s={:.4}, sqrt(s)*Renyi={:.4}, E[log_peak]={:.5}",
                metrics.s,
                metrics.kl_pi_s,
                metrics.mi_rs_as,
                metrics.delta_mi,
                metrics.cond_var_over_s,
                metrics.weighted_renyi_factor,
                metrics.expected_log_peak
            );
            acc.push(metrics);
            Ok((acc, a_min_next, a_max_next, next_table))
        },
    )?;

    let kill_switch_triggered = step_metrics
        .windows(2)
        .filter(|w| w[1].s >= 12)
        .any(|w| w[1].mi_rs_as > w[0].mi_rs_as + 0.05 || w[1].weighted_renyi_factor > w[0].weighted_renyi_factor + 0.05);

    let shell_ms = [12usize, 14, 16, 18, 20, 22, 24];
    let shell_orlicz_metrics: Vec<ShellOrliczMetrics> = shell_ms
        .iter()
        .map(|&m| {
            let sm = compute_shell_orlicz(m)?;
            println!(
                "shell m={:2} [s={:2}..{:2}]: mean_G={:.4}, E[G ln(1+G)]={:.5}, ||G||_L1.25={:.5}",
                sm.m, sm.s1, sm.s2, sm.mean_g_mu, sm.orlicz_psi_g_mu, sm.lp_125_norm_mu
            );
            Ok(sm)
        })
        .collect::<Result<Vec<_>, String>>()?;

    let report = Phase0Report {
        max_s,
        elapsed_seconds: t0.elapsed().as_secs_f64(),
        kill_switch_triggered,
        step_metrics,
        shell_orlicz_metrics,
    };

    let out_dir = Path::new("post-tao-density-bridge/rust_syr_mi/output");
    fs::create_dir_all(out_dir).map_err(|e| format!("failed creating output dir: {e}"))?;
    let out_path = out_dir.join("syr_mi_dp_s14_metrics.json");
    let json_str = serde_json::to_string_pretty(&report)
        .map_err(|e| format!("serde_json serialize error: {e}"))?;
    fs::write(&out_path, json_str).map_err(|e| format!("failed writing json: {e}"))?;

    println!(
        "PHASE0_RUST_SYR_MI_PASSED: max_s={}, kill_switch={}, elapsed={:.2}s",
        report.max_s, report.kill_switch_triggered, report.elapsed_seconds
    );
    Ok(())
}

fn main() -> Result<(), String> {
    run_phase0()
}

// APAF Bioinformatics | main.rs | Approved | 2026-12-07
