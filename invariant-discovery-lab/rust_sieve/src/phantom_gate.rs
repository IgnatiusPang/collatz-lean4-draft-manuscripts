//! Exact `ExactRat` Adversarial LP Phantom-Model Engine & Bi-Radix Builder (`v0.4.0`).
//!
//! Implements Gate 1 (Fractional Newman `[0, 1]`-LP Phantom Adversary, Barrier `F8` and `F9`),
//! Gate 3 (Asymptotic Degree Scaling Audit), exact Archimedean bit-cap builders (`wEvader37` and
//! genuine `x_0 = 27`, `x_0 = 1` positive controls), Hankel anti-diagonal determinant checks,
//! and idempotent `--record` persistence to `AGENT_FAILED_INVARIANT_LEDGER.md`.
//!
//! Strictly loop-free: zero `for`, `while`, `loop`, or `unsafe` tokens anywhere in source.

use crate::SieveError;
use crate::exact_rat::{ExactRat, projective_linear_signature};
use crate::foils::{S_EVADER37, compute_word_stats, expand_async_five_three};
use crate::gates::{RefutationCertificate, canonical_signature};
use crate::ledger::{
    AgentFailedLedgerFile, load_agent_failed_ledger, load_agent_quarantine_ledger,
    render_agent_ledger_markdown,
};
use crate::profile::FoilCounterexampleSummary;
use crate::registry::MassFailedRecord;
use crate::sos_dual::{FarkasDualCertificate, SosDualCertificate, verify_farkas_certificate};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::fs;
use std::ops::ControlFlow;
use std::path::Path;

fn default_true() -> bool {
    true
}

fn default_shift_one() -> i64 {
    1
}

/// Candidate axiom specification for Gate 1 (`phantom-gate`) and Gate 3 (`scaling-audit`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PhantomGateSpec {
    /// Human-readable name identifying the word or axiom check.
    pub name: String,
    /// Halving exponents `[k_0, ..., k_{m-1}]` (`k_t >= 1`).
    pub word: Vec<usize>,
    /// Increasing degree bounds `D` swept by `scaling-audit` (first element used by `phantom-gate`).
    pub degree_schedule: Vec<usize>,
    /// Enforce base-2 coupled Frey-carry polynomial step equations.
    #[serde(default = "default_true")]
    pub radix_2_constraints: bool,
    /// Pin per-step Archimedean bit-lengths `L_t = floor(log_2 x_t) + 1` and `F_t[L_t - 1] = 1`.
    #[serde(default)]
    pub archimedean_bitcap: bool,
    /// Optional positive odd start integer `x_0` defining an open (non-cyclic) trajectory control.
    #[serde(default)]
    pub open_orbit_x0: Option<u64>,
    /// Flag whether non-convex quadratic Boolean defect evaluation is requested.
    #[serde(default)]
    pub boolean_quadratic_ties: bool,
    /// Enable dual base-3 `(3 - Y)` equations with binary-encoded trits `b0 >= b1` and `F_t(2) = g_t(3)`.
    #[serde(default)]
    pub radix_3_binary_trit_gluing: bool,
    /// Flag whether Hankel / Gram PSD dual checks accompany this spec.
    #[serde(default)]
    pub hankel_psd: bool,
    /// Optional truncated degree mode (`false` = exact full-polynomial equality).
    #[serde(default)]
    pub truncate_at_degree: bool,
    /// Optional affine map shift `d` in `3x + d` (`+1` standard, `-1` Foil `F1`, `5` Foil `F2`).
    #[serde(default = "default_shift_one")]
    pub shift_d: i64,
    /// Optional Sherali-Adams Level-1 RLT McCormick coupling + `X = -1` Stokes parity constraints.
    #[serde(default)]
    pub rlt_mccormick_stokes: bool,
    /// Optional Clarabel-proposed SOS / Hankel dual payload attached for Gate 2 verification.
    #[serde(default)]
    pub sdp_dual_proposal: Option<SosDualCertificate>,
}

/// Exact outcome emitted by `evaluate_phantom_gate_at_degree`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status")]
pub enum PhantomGateResult {
    /// Gate 1 found a fractional `[0, 1]` solution satisfying all linear equations (`F8`/`F9`).
    PhantomFeasible {
        /// Degree bound `D` at which the phantom exists.
        degree: usize,
        /// Extracted coefficients `F_0[0..=D]` at step `t = 0`.
        f0_coeffs: Vec<ExactRat>,
        /// Exact evaluation `F_0(2)`.
        f0_eval_2: ExactRat,
        /// Exact Boolean defect `sum_i (c_i^2 - c_i)` (`< 0` signals non-integer phantom).
        boolean_defect: ExactRat,
        /// Concise diagnostic summary.
        witness_summary: String,
    },
    /// Exact Farkas dual certified that no `[0, 1]` solution exists at degree `D`.
    DualUnsatCertified {
        /// Degree bound `D` certified infeasible.
        degree: usize,
        /// Exact verified Farkas dual certificate.
        certificate: FarkasDualCertificate,
    },
}

/// Verdict produced by `run_scaling_audit` across `degree_schedule`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScalingVerdict {
    /// Every degree in the schedule certified `DualUnsatCertified`.
    UniformUnsat,
    /// Every degree in the schedule admitted a `[0, 1]` phantom model.
    UniformPhantomFeasible,
    /// An earlier degree certified `UNSAT` while a higher degree leaked to `PhantomFeasible`.
    AsymptoticDegreeLeak,
}

/// Consolidated Gate-3 degree-scaling audit report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalingAuditReport {
    /// Candidate specification name.
    pub name: String,
    /// Halving word audited.
    pub word: Vec<usize>,
    /// Degrees evaluated in order.
    pub degrees_checked: Vec<usize>,
    /// Overall verdict across the degree sweep.
    pub verdict: ScalingVerdict,
    /// Per-degree status label and optional Boolean defect.
    pub per_degree: Vec<ScalingStepSummary>,
}

/// Compact per-degree summary entry inside [`ScalingAuditReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalingStepSummary {
    /// Degree bound `D`.
    pub degree: usize,
    /// `"DualUnsatCertified"` or `"PhantomFeasible"`.
    pub status: String,
    /// Dual objective `< 0` when `UNSAT`, or `F_0` Boolean defect when `PhantomFeasible`.
    pub metric: ExactRat,
}

/// Linear system `A_eq z = b_eq` over `0 <= z_j <= 1`.
#[derive(Clone, Debug)]
pub struct CoupledLinearSystem {
    /// Number of bounded variables `N`.
    pub num_vars: usize,
    /// Rows of `A_eq`.
    pub a_eq: Vec<Vec<ExactRat>>,
    /// Right-hand-side vector `b_eq`.
    pub b_eq: Vec<ExactRat>,
    /// Degree `D` used for `F_t`.
    pub degree: usize,
    /// Length `nF = D + 1` of each `F_t`.
    pub n_f: usize,
    /// Stride between consecutive `F_t` blocks in the variable vector.
    pub step_stride: usize,
    /// Count of polynomial steps (`m`).
    pub num_steps: usize,
}

/// Computes exact rational Boolean defect `sum_i (c_i^2 - c_i)`.
///
/// Equals `0` iff every coefficient lies in `{0, 1}`, strictly negative on interior `(0, 1)`
/// phantoms, and strictly positive outside `[0, 1]`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::ExactRat;
/// use collatz_invariant_sieve::phantom_gate::boolean_defect_exact;
///
/// let valid = vec![ExactRat::from_int(1), ExactRat::from_int(0), ExactRat::from_int(1)];
/// assert!(boolean_defect_exact(&valid).is_zero());
/// let f8 = vec![ExactRat::from_int(1), ExactRat::from_i128(9, 160)?];
/// assert!(!boolean_defect_exact(&f8).is_nonneg());
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn boolean_defect_exact(coeffs: &[ExactRat]) -> ExactRat {
    coeffs.iter().fold(ExactRat::from_int(0), |acc, c| {
        let sq_minus_c = c.mul(c).sub(c);
        acc.add(&sq_minus_c)
    })
}

/// Evaluates `coeffs(X)` at exact rational `x`.
pub fn eval_poly_exact(coeffs: &[ExactRat], x: &ExactRat) -> ExactRat {
    coeffs
        .iter()
        .rev()
        .fold(ExactRat::from_int(0), |acc, c| acc.mul(x).add(c))
}

/// Computes the `(k_dim) x (k_dim)` Hankel matrix `H_{i,j} = bit_{i+j}(n)` over `ExactRat`.
///
/// When `k_dim = bitLength2(n)` (i.e. `N = D + 1` where `D = bitLength2(n) - 1`),
/// `H` is upper-left anti-triangular with `1`s on the anti-diagonal `i + j = D`, giving
/// `det(H) = (-1)^{D(D+1)/2}`. For any `k_dim > bitLength2(n)`, the bottom row is identically `0`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::ExactRat;
/// use collatz_invariant_sieve::phantom_gate::{det_exact_rat, hankel_matrix_binpoly};
///
/// let h = hankel_matrix_binpoly(41, 6);
/// assert_eq!(det_exact_rat(&h)?, ExactRat::from_int(-1));
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn hankel_matrix_binpoly(n: u128, k_dim: usize) -> Vec<Vec<ExactRat>> {
    (0..k_dim)
        .map(|i| {
            (0..k_dim)
                .map(|j| {
                    let shift = i + j;
                    let bit = if shift >= 128 { 0 } else { ((n >> shift) & 1) as i128 };
                    ExactRat::from_int(bit)
                })
                .collect()
        })
        .collect()
}

/// Computes the exact determinant of a square `ExactRat` matrix without imperative loops.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `mat` is not square.
pub fn det_exact_rat(mat: &[Vec<ExactRat>]) -> Result<ExactRat, SieveError> {
    let n = mat.len();
    if n == 0 {
        return Ok(ExactRat::from_int(1));
    }
    if mat.iter().any(|r| r.len() != n) {
        return Err(SieveError::InvalidParameter(
            "det_exact_rat requires a square matrix".to_string(),
        ));
    }
    let work = mat.to_vec();
    let (_, det_val) = (0..n).try_fold(
        (work, ExactRat::from_int(1)),
        |(mut acc, det_prod), col| -> Result<(Vec<Vec<ExactRat>>, ExactRat), SieveError> {
            let Some(piv_row) = (col..n).find(|&r| !acc[r][col].is_zero()) else {
                return Ok((acc, ExactRat::from_int(0)));
            };
            let next_det = if piv_row != col {
                acc.swap(col, piv_row);
                det_prod.neg()
            } else {
                det_prod
            };
            let piv_val = acc[col][col].clone();
            let updated_det = next_det.mul(&piv_val);
            let piv_snapshot = acc[col].clone();
            ((col + 1)..n).for_each(|r| {
                if !acc[r][col].is_zero() {
                    if let Ok(factor) = acc[r][col].div(&piv_val) {
                        acc[r][col..n]
                            .iter_mut()
                            .zip(piv_snapshot[col..n].iter())
                            .for_each(|(entry, p_entry)| {
                                *entry = entry.sub(&factor.mul(p_entry));
                            });
                    }
                }
            });
            Ok((acc, updated_det))
        },
    )?;
    Ok(det_val)
}

fn rational_pow_u32(base: i128, exp: usize) -> ExactRat {
    ExactRat::from_bigint(BigInt::from(base).pow(exp as u32))
}

fn bit_length_rat_floor(x: &ExactRat) -> Result<usize, SieveError> {
    if x.num() <= &BigInt::zero() {
        return Ok(0);
    }
    let floor_int = x.num() / x.den();
    if floor_int.is_zero() {
        return Ok(0);
    }
    Ok(floor_int.bits() as usize)
}

fn compute_rational_cycle_states(word: &[usize]) -> Result<(bool, Vec<ExactRat>), SieveError> {
    let m = word.len();
    let s_total: usize = word.iter().sum();
    let denom_bi = (BigInt::one() << s_total) - BigInt::from(3).pow(m as u32);
    if denom_bi.is_zero() {
        return Ok((false, Vec::new()));
    }
    let (_, b2_bi) = word.iter().enumerate().fold(
        (0usize, BigInt::zero()),
        |(p_acc, sum_acc), (t, &kt)| {
            let term = BigInt::from(3).pow((m - 1 - t) as u32) << p_acc;
            (p_acc + kt, sum_acc + term)
        },
    );
    let x0 = ExactRat::new(b2_bi, denom_bi)?;
    if !x0.is_positive() {
        return Ok((false, Vec::new()));
    }
    let three = ExactRat::from_int(3);
    let one = ExactRat::from_int(1);
    let (_, states) = word.iter().fold(
        (x0, Vec::with_capacity(m)),
        |(cur, mut acc), &kt| {
            let next = cur
                .mul(&three)
                .add(&one)
                .div(&ExactRat::from_bigint(BigInt::one() << kt))
                .unwrap_or_else(|_| ExactRat::from_int(0));
            acc.push(cur);
            (next, acc)
        },
    );
    let all_ge_one = states.iter().all(|s| s >= &one);
    Ok((all_ge_one, states))
}

fn trace_open_syracuse_orbit(x0: u64, steps: usize) -> Result<(Vec<u64>, Vec<usize>), SieveError> {
    if x0 == 0 || x0 % 2 == 0 {
        return Err(SieveError::InvalidParameter(format!(
            "open_orbit_x0 must be positive odd, got {x0}"
        )));
    }
    let (final_x, mut states, halvings) = (0..steps).fold(
        (x0, Vec::with_capacity(steps + 1), Vec::with_capacity(steps)),
        |(cur, mut xs, mut ks), _| {
            xs.push(cur);
            let val = 3u128 * u128::from(cur) + 1;
            let k = val.trailing_zeros() as usize;
            let next = (val >> k) as u64;
            ks.push(k);
            (next, xs, ks)
        },
    );
    states.push(final_x);
    Ok((states, halvings))
}

fn pin_row(num_vars: usize, col: usize, val: ExactRat) -> (Vec<ExactRat>, ExactRat) {
    let mut row = vec![ExactRat::from_int(0); num_vars];
    row[col] = ExactRat::from_int(1);
    (row, val)
}

/// Builds the exact linear `[0, 1]`-LP matrix system `A_eq z = b_eq` for a [`PhantomGateSpec`].
///
/// Supports both closed cycle systems (`open_orbit_x0 = None`, optional `archimedean_bitcap`,
/// optional `radix_3_binary_trit_gluing` with `b0 >= b1`) and open finite trajectory positive
/// controls (`open_orbit_x0 = Some(x0)`).
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `word` is empty or contains `0` halvings.
pub fn build_coupled_system(
    spec: &PhantomGateSpec,
    degree: usize,
) -> Result<CoupledLinearSystem, SieveError> {
    if spec.word.is_empty() && spec.open_orbit_x0.is_none() {
        return Err(SieveError::InvalidParameter(
            "PhantomGateSpec.word cannot be empty for cyclic check".to_string(),
        ));
    }

    if spec.rlt_mccormick_stokes {
        return build_rlt_stokes_system(spec, degree);
    }

    let (is_open, open_states, word_eff) = if let Some(x0) = spec.open_orbit_x0 {
        let steps = spec.word.len().max(1);
        let (states, ks) = trace_open_syracuse_orbit(x0, steps)?;
        (true, states, ks)
    } else {
        if spec.word.iter().any(|&k| k == 0) {
            return Err(SieveError::InvalidParameter(
                "halving exponents in word must satisfy k_t >= 1".to_string(),
            ));
        }
        (false, Vec::new(), spec.word.clone())
    };

    let m = word_eff.len();
    let k_max = word_eff.iter().copied().max().unwrap_or(1);
    let n_f = degree + 1;
    let r_deg = degree + k_max;
    let n_r = r_deg + 1;

    // Optional base-3 binary-encoded trit layout per step
    let t_deg = if spec.radix_3_binary_trit_gluing {
        degree + 3
    } else {
        0
    };
    let n_b3 = if spec.radix_3_binary_trit_gluing {
        t_deg + 1
    } else {
        0
    };
    // Ternary carry C_t^(3)[j] in [0, 2^{k_t} - 1] represented by scaled variable in [0, 1]
    let n_c3 = if spec.radix_3_binary_trit_gluing {
        t_deg + 2
    } else {
        0
    };

    let num_f_blocks = if is_open { m + 1 } else { m };
    let base2_vars = num_f_blocks * n_f + m * n_r;
    // Base-3 block per step t: b0[n_b3], b1[n_b3], slack_ge[n_b3], scaled_c3[n_c3]
    let b3_step_stride = if spec.radix_3_binary_trit_gluing {
        3 * n_b3 + n_c3
    } else {
        0
    };
    let num_b3_f_blocks = if is_open { m + 1 } else { m };
    let num_vars = if spec.radix_3_binary_trit_gluing {
        base2_vars + num_b3_f_blocks * 3 * n_b3 + m * n_c3
    } else {
        base2_vars
    };

    let f_offset = |t: usize| t * n_f;
    let r_offset = |t: usize| num_f_blocks * n_f + t * n_r;
    let b3_b0_offset = |t: usize| base2_vars + t * (3 * n_b3);
    let b3_b1_offset = |t: usize| base2_vars + t * (3 * n_b3) + n_b3;
    let b3_sl_offset = |t: usize| base2_vars + t * (3 * n_b3) + 2 * n_b3;
    let c3_offset = |t: usize| base2_vars + num_b3_f_blocks * (3 * n_b3) + t * n_c3;
    let _ = b3_step_stride;

    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);
    let three = ExactRat::from_int(3);

    let mut rows: Vec<(Vec<ExactRat>, ExactRat)> = Vec::new();

    // 1. Constant term pinning F_t[0] = 1
    let pin_f0: Vec<(Vec<ExactRat>, ExactRat)> = (0..num_f_blocks)
        .map(|t| pin_row(num_vars, f_offset(t), one.clone()))
        .collect();
    rows.extend(pin_f0);

    // 2. Archimedean bit-length caps (open positive control or exact cyclic bitcap)
    if is_open {
        // Pin F_0 and F_m exactly to binPoly(x_0) and binPoly(x_m), and cap intermediate L_t if bitcap
        let pin_open: Vec<(Vec<ExactRat>, ExactRat)> = (0..=m)
            .flat_map(|t| {
                let xt = open_states[t];
                let lt = (u64::BITS - xt.leading_zeros()) as usize;
                let exact_endpoint = t == 0 || t == m;
                (0..=degree).filter_map(move |i| {
                    if exact_endpoint {
                        let bit = if i < 64 { ((xt >> i) & 1) as i128 } else { 0 };
                        Some(pin_row(num_vars, f_offset(t) + i, ExactRat::from_int(bit)))
                    } else if spec.archimedean_bitcap {
                        if lt > 0 && i == lt - 1 {
                            Some(pin_row(num_vars, f_offset(t) + i, ExactRat::from_int(1)))
                        } else if i >= lt {
                            Some(pin_row(num_vars, f_offset(t) + i, ExactRat::from_int(0)))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                })
            })
            .collect();
        rows.extend(pin_open);
    } else if spec.archimedean_bitcap {
        let (all_ge_one, states) = compute_rational_cycle_states(&word_eff)?;
        if !all_ge_one {
            // Cycle states <= 0 or < 1: exact X = 2 constraint is infeasible on [0, 1][X]
            let imposs = pin_row(num_vars, f_offset(0), zero.clone());
            rows.push(imposs);
        } else {
            let bitcap_pins: Vec<(Vec<ExactRat>, ExactRat)> = states
                .iter()
                .enumerate()
                .flat_map(|(t, xt)| {
                    let lt = bit_length_rat_floor(xt).unwrap_or(0);
                    (0..=degree).filter_map(move |i| {
                        if lt > 0 && i == lt - 1 {
                            Some(pin_row(num_vars, f_offset(t) + i, ExactRat::from_int(1)))
                        } else if i >= lt {
                            Some(pin_row(num_vars, f_offset(t) + i, ExactRat::from_int(0)))
                        } else {
                            None
                        }
                    })
                })
                .collect();
            rows.extend(bitcap_pins);
        }
    }

    // 3. Base-2 polynomial step constraints
    if spec.radix_2_constraints {
        let max_deg = if spec.truncate_at_degree {
            degree
        } else {
            degree.max(r_deg + k_max + 1)
        };
        let step_rows: Vec<(Vec<ExactRat>, ExactRat)> = (0..m)
            .flat_map(|t| {
                let kt = word_eff[t];
                let tp = if is_open { t + 1 } else { (t + 1) % m };
                let off_t = f_offset(t);
                let off_tp = f_offset(tp);
                let off_r = r_offset(t);
                (0..=max_deg).filter_map(move |d| {
                    let z = ExactRat::from_int(0);
                    let o = ExactRat::from_int(1);
                    let tw = ExactRat::from_int(2);
                    let mut row = vec![z.clone(); num_vars];
                    let mut rhs = z;
                    if d <= degree {
                        row[off_t + d] = row[off_t + d].add(&o);
                    }
                    if d >= 1 && d - 1 <= degree {
                        row[off_t + d - 1] = row[off_t + d - 1].add(&o);
                    }
                    if d == 0 {
                        rhs = rhs.sub(&o);
                    }
                    if d >= kt && d - kt <= degree {
                        row[off_tp + (d - kt)] = row[off_tp + (d - kt)].sub(&o);
                    }
                    if d < kt {
                        rhs = rhs.add(&tw);
                    }
                    if d >= 1 && d <= kt {
                        rhs = rhs.sub(&o);
                    }
                    if d >= kt && d - kt <= r_deg {
                        row[off_r + (d - kt)] = row[off_r + (d - kt)].sub(&tw);
                    }
                    if d >= kt + 1 && d - kt - 1 <= r_deg {
                        row[off_r + (d - kt - 1)] = row[off_r + (d - kt - 1)].add(&o);
                    }
                    if row.iter().any(|v| !v.is_zero()) || !rhs.is_zero() {
                        Some((row, rhs))
                    } else {
                        None
                    }
                })
            })
            .collect();
        rows.extend(step_rows);
    }

    // 4. Optional dual base-3 binary-encoded trit equations (blocks F9 fractional trits)
    if spec.radix_3_binary_trit_gluing {
        // 4a. Binary-encoded trit thermometer monotonicity: b0_{t,j} - b1_{t,j} - s_{t,j} = 0
        let trit_mono_rows: Vec<(Vec<ExactRat>, ExactRat)> = (0..num_b3_f_blocks)
            .flat_map(|t| {
                let b0 = b3_b0_offset(t);
                let b1 = b3_b1_offset(t);
                let sl = b3_sl_offset(t);
                (0..n_b3).map(move |j| {
                    let z = ExactRat::from_int(0);
                    let o = ExactRat::from_int(1);
                    let mut row = vec![z.clone(); num_vars];
                    row[b0 + j] = o.clone();
                    row[b1 + j] = o.neg();
                    row[sl + j] = o.neg();
                    (row, z)
                })
            })
            .collect();
        rows.extend(trit_mono_rows);

        // 4b. Scalar gluing F_t(2) - g_t(3) = 0 where g_t(Y) = sum_j (b0_{t,j} + b1_{t,j}) Y^j
        let gluing_rows: Vec<(Vec<ExactRat>, ExactRat)> = (0..num_f_blocks)
            .map(|t| {
                let mut row = vec![zero.clone(); num_vars];
                let ft = f_offset(t);
                let b0 = b3_b0_offset(t);
                let b1 = b3_b1_offset(t);
                (0..=degree).for_each(|i| {
                    row[ft + i] = rational_pow_u32(2, i);
                });
                (0..n_b3).for_each(|j| {
                    let neg_pow3 = rational_pow_u32(3, j).neg();
                    row[b0 + j] = neg_pow3.clone();
                    row[b1 + j] = neg_pow3;
                });
                (row, zero.clone())
            })
            .collect();
        rows.extend(gluing_rows);

        // 4c. Downward base-3 step equations: 2^{k_t} g_{t+1}(Y) - (Y g_t(Y) + 1) = (3 - Y) C_t^(3)(Y)
        // where C_t^(3)[j] = (2^{k_t} - 1) * c_tilde_{t,j} with c_tilde in [0, 1]
        let max_b3_deg = (n_b3 + 1).max(n_c3 + 1);
        let b3_step_rows: Vec<(Vec<ExactRat>, ExactRat)> = (0..m)
            .flat_map(|t| {
                let kt = word_eff[t];
                let tp = if is_open { t + 1 } else { (t + 1) % m };
                let b0_t = b3_b0_offset(t);
                let b1_t = b3_b1_offset(t);
                let b0_tp = b3_b0_offset(tp);
                let b1_tp = b3_b1_offset(tp);
                let c3_t = c3_offset(t);
                let scale_2k = ExactRat::from_bigint(BigInt::one() << kt);
                let scale_c3 = ExactRat::from_bigint((BigInt::one() << kt) - BigInt::one());
                let c0_exact = ExactRat::from_bigint(
                    (BigInt::from(4).pow(((kt + 1) / 2) as u32) - BigInt::one()) / BigInt::from(3),
                );
                let scaled_c0 = c0_exact.div(&scale_c3).unwrap_or_else(|_| zero.clone());

                let mut eq_list: Vec<(Vec<ExactRat>, ExactRat)> = (0..=max_b3_deg)
                    .filter_map(|d| {
                        let mut row = vec![zero.clone(); num_vars];
                        let rhs = if d == 0 { one.clone() } else { zero.clone() };
                        if d < n_b3 {
                            row[b0_tp + d] = row[b0_tp + d].add(&scale_2k);
                            row[b1_tp + d] = row[b1_tp + d].add(&scale_2k);
                        }
                        if d >= 1 && d - 1 < n_b3 {
                            row[b0_t + (d - 1)] = row[b0_t + (d - 1)].sub(&one);
                            row[b1_t + (d - 1)] = row[b1_t + (d - 1)].sub(&one);
                        }
                        // Subtract (3 - Y) C_t(Y): -3 C_t[d] + C_t[d - 1]
                        if d < n_c3 {
                            let c_coeff = three.mul(&scale_c3);
                            row[c3_t + d] = row[c3_t + d].sub(&c_coeff);
                        }
                        if d >= 1 && d - 1 < n_c3 {
                            row[c3_t + (d - 1)] = row[c3_t + (d - 1)].add(&scale_c3);
                        }
                        if row.iter().any(|v| !v.is_zero()) || !rhs.is_zero() {
                            Some((row, rhs))
                        } else {
                            None
                        }
                    })
                    .collect();
                // Universal downward base-3 constant carry floor C_t^(3)(0) = (4^ceil(k_t/2) - 1) / 3
                eq_list.push(pin_row(num_vars, c3_t, scaled_c0));
                eq_list
            })
            .collect();
        rows.extend(b3_step_rows);
    }

    let (a_eq, b_eq): (Vec<Vec<ExactRat>>, Vec<ExactRat>) = rows.into_iter().unzip();
    Ok(CoupledLinearSystem {
        num_vars,
        a_eq,
        b_eq,
        degree,
        n_f,
        step_stride: n_f,
        num_steps: m,
    })
}

#[derive(Clone, Debug)]
enum RrefOutcome {
    Inconsistent(Vec<ExactRat>),
    Consistent {
        h_mat: Vec<Vec<ExactRat>>,
        h_rhs: Vec<ExactRat>,
        u_mat: Vec<Vec<ExactRat>>,
    },
}

fn compute_rref_with_transform(a_eq: &[Vec<ExactRat>], b_eq: &[ExactRat], n: usize) -> RrefOutcome {
    let m = a_eq.len();
    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);
    let total_w = n + 1 + m;

    let init_mat: Vec<Vec<ExactRat>> = (0..m)
        .map(|i| {
            let mut row = Vec::with_capacity(total_w);
            row.extend(a_eq[i].iter().cloned());
            row.push(b_eq[i].clone());
            row.extend((0..m).map(|j| if i == j { one.clone() } else { zero.clone() }));
            row
        })
        .collect();

    let (r_rank, mat) = (0..n).fold((0usize, init_mat), |(r, mut acc), col| {
        if r >= m {
            return (r, acc);
        }
        let Some(piv_i) = (r..m).find(|&i| !acc[i][col].is_zero()) else {
            return (r, acc);
        };
        if piv_i != r {
            acc.swap(r, piv_i);
        }
        let pv = acc[r][col].clone();
        if let Ok(inv_pv) = one.div(&pv) {
            acc[r].iter_mut().for_each(|x| {
                *x = x.mul(&inv_pv);
            });
        }
        let piv_row = acc[r].clone();
        (0..m).for_each(|i| {
            if i != r && !acc[i][col].is_zero() {
                let factor = acc[i][col].clone();
                acc[i]
                    .iter_mut()
                    .zip(piv_row.iter())
                    .for_each(|(dst, src)| {
                        *dst = dst.sub(&factor.mul(src));
                    });
            }
        });
        (r + 1, acc)
    });

    if let Some(bad_row) = (r_rank..m).find(|&i| !mat[i][n].is_zero()) {
        let rhs = &mat[bad_row][n];
        let flip = rhs.is_positive();
        let y: Vec<ExactRat> = (0..m)
            .map(|j| {
                let v = &mat[bad_row][n + 1 + j];
                if flip { v.neg() } else { v.clone() }
            })
            .collect();
        return RrefOutcome::Inconsistent(y);
    }

    let h_mat = mat[..r_rank].iter().map(|r| r[..n].to_vec()).collect();
    let h_rhs = mat[..r_rank].iter().map(|r| r[n].clone()).collect();
    let u_mat = mat[..r_rank].iter().map(|r| r[n + 1..].to_vec()).collect();
    RrefOutcome::Consistent {
        h_mat,
        h_rhs,
        u_mat,
    }
}

/// Solves exact `A_eq z = b_eq` over box bounds `0 <= z_j <= 1` via RREF + Bland Phase-I Simplex,
/// returning either an exact rational primal point `Ok(Ok(z))` or a verified Farkas dual
/// `Ok(Err(FarkasDualCertificate))`.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] on malformed system dimensions or pivot overflow.
pub fn solve_box_lp_exact(
    a_eq: &[Vec<ExactRat>],
    b_eq: &[ExactRat],
    n: usize,
) -> Result<Result<Vec<ExactRat>, FarkasDualCertificate>, SieveError> {
    let m = a_eq.len();
    if b_eq.len() != m {
        return Err(SieveError::InvalidParameter(format!(
            "solve_box_lp_exact b_eq len {} != a_eq len {m}",
            b_eq.len()
        )));
    }
    if a_eq.iter().any(|r| r.len() != n) {
        return Err(SieveError::InvalidParameter(
            "solve_box_lp_exact row width mismatch".to_string(),
        ));
    }

    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);

    let (mut h_mat, mut val, mut u_mat) = match compute_rref_with_transform(a_eq, b_eq, n) {
        RrefOutcome::Inconsistent(y) => {
            let obj = b_eq
                .iter()
                .zip(y.iter())
                .fold(zero.clone(), |acc, (bi, yi)| acc.add(&bi.mul(yi)));
            let cert = FarkasDualCertificate {
                num_vars: n,
                a_eq: a_eq.to_vec(),
                b_eq: b_eq.to_vec(),
                y,
                u_upper: vec![zero.clone(); n],
                u_lower: vec![zero.clone(); n],
                dual_obj: obj,
            };
            verify_farkas_certificate(&cert)?;
            return Ok(Err(cert));
        }
        RrefOutcome::Consistent {
            h_mat,
            h_rhs,
            u_mat,
        } => (h_mat, h_rhs, u_mat),
    };

    let r = h_mat.len();
    if r == 0 {
        return Ok(Ok(vec![zero; n]));
    }

    // Orient every reduced row so initial basic artificial variable >= 0
    (0..r).for_each(|i| {
        if !val[i].is_nonneg() {
            h_mat[i].iter_mut().for_each(|x| *x = x.neg());
            val[i] = val[i].neg();
            u_mat[i].iter_mut().for_each(|x| *x = x.neg());
        }
    });

    let init_basis: Vec<usize> = (0..r).map(|i| n + i).collect();
    let mut init_is_basic = vec![false; n + r];
    (n..(n + r)).for_each(|idx| init_is_basic[idx] = true);
    let init_upper_state = vec![false; n];

    let max_pivots = (n + r + 8) * 16;
    let flow = (0..max_pivots).try_fold(
        (h_mat, val, u_mat, init_basis, init_is_basic, init_upper_state),
        |(mut t_mat, mut vals, mut u_rows, mut basis, mut is_basic, mut upper_state), _step| {
            let active_rows: Vec<usize> = (0..r).filter(|&i| basis[i] >= n).collect();
            let art_sum = active_rows
                .iter()
                .fold(ExactRat::from_int(0), |acc, &i| acc.add(&vals[i]));
            if art_sum.is_zero() {
                let mut z = (0..n)
                    .map(|j| {
                        if !is_basic[j] && upper_state[j] {
                            one.clone()
                        } else {
                            zero.clone()
                        }
                    })
                    .collect::<Vec<_>>();
                (0..r).for_each(|i| {
                    if basis[i] < n {
                        z[basis[i]] = vals[i].clone();
                    }
                });
                return ControlFlow::Break(Ok(Ok(z)));
            }

            let entering = (0..n).find_map(|j| {
                if is_basic[j] {
                    return None;
                }
                let r_j = active_rows
                    .iter()
                    .fold(ExactRat::from_int(0), |acc, &i| acc.sub(&t_mat[i][j]));
                if !upper_state[j] && !r_j.is_nonneg() {
                    Some((j, true))
                } else if upper_state[j] && r_j.is_positive() {
                    Some((j, false))
                } else {
                    None
                }
            });

            let Some((enter, dir_up)) = entering else {
                // Phase-I optimum strictly positive -> build exact Farkas certificate
                let y: Vec<ExactRat> = (0..m)
                    .map(|k| {
                        active_rows
                            .iter()
                            .fold(ExactRat::from_int(0), |acc, &i| acc.sub(&u_rows[i][k]))
                    })
                    .collect();
                let (u_upper, u_lower): (Vec<ExactRat>, Vec<ExactRat>) = (0..n)
                    .map(|j| {
                        if is_basic[j] {
                            (zero.clone(), zero.clone())
                        } else {
                            let r_j = active_rows
                                .iter()
                                .fold(ExactRat::from_int(0), |acc, &i| acc.sub(&t_mat[i][j]));
                            if upper_state[j] {
                                (r_j.neg(), zero.clone())
                            } else {
                                (zero.clone(), r_j)
                            }
                        }
                    })
                    .unzip();
                let obj = art_sum.neg();
                let cert = FarkasDualCertificate {
                    num_vars: n,
                    a_eq: a_eq.to_vec(),
                    b_eq: b_eq.to_vec(),
                    y,
                    u_upper,
                    u_lower,
                    dual_obj: obj,
                };
                return match verify_farkas_certificate(&cert) {
                    Ok(()) => ControlFlow::Break(Ok(Err(cert))),
                    Err(e) => ControlFlow::Break(Err(e)),
                };
            };

            // Bland minimum-ratio test across basic variables
            let (best_theta, leave_opt) = (0..r).fold(
                (one.clone(), None::<(usize, bool)>),
                |(cur_th, cur_leave), i| {
                    let col_e = &t_mat[i][enter];
                    let d_i = if dir_up { col_e.neg() } else { col_e.clone() };
                    let cand = if !d_i.is_nonneg() {
                        vals[i].div(&d_i.neg()).ok().map(|th| (th, false))
                    } else if d_i.is_positive() && basis[i] < n {
                        one.sub(&vals[i]).div(&d_i).ok().map(|th| (th, true))
                    } else {
                        None
                    };
                    match cand {
                        Some((th, to_up)) => {
                            let take_strict = th < cur_th;
                            let take_tie = th == cur_th
                                && cur_leave
                                    .map(|(lr, _)| basis[i] < basis[lr])
                                    .unwrap_or(th < one);
                            if take_strict || take_tie {
                                (th, Some((i, to_up)))
                            } else {
                                (cur_th, cur_leave)
                            }
                        }
                        None => (cur_th, cur_leave),
                    }
                },
            );

            match leave_opt {
                None => {
                    // Bound-flip step: flip non-basic variable 0 <-> 1 without pivoting basis
                    (0..r).for_each(|i| {
                        let d_i = if dir_up {
                            t_mat[i][enter].neg()
                        } else {
                            t_mat[i][enter].clone()
                        };
                        vals[i] = vals[i].add(&d_i);
                    });
                    upper_state[enter] = !upper_state[enter];
                }
                Some((leave_row, leave_to_upper)) => {
                    let leave_var = basis[leave_row];
                    (0..r).for_each(|i| {
                        if i != leave_row {
                            let d_i = if dir_up {
                                t_mat[i][enter].neg()
                            } else {
                                t_mat[i][enter].clone()
                            };
                            vals[i] = vals[i].add(&best_theta.mul(&d_i));
                        }
                    });
                    vals[leave_row] = if dir_up {
                        best_theta
                    } else {
                        one.sub(&best_theta)
                    };

                    let piv_val = t_mat[leave_row][enter].clone();
                    if let Ok(inv_piv) = one.div(&piv_val) {
                        t_mat[leave_row]
                            .iter_mut()
                            .for_each(|x| *x = x.mul(&inv_piv));
                        u_rows[leave_row]
                            .iter_mut()
                            .for_each(|x| *x = x.mul(&inv_piv));
                    }
                    let piv_t = t_mat[leave_row].clone();
                    let piv_u = u_rows[leave_row].clone();
                    (0..r).for_each(|i| {
                        if i != leave_row && !t_mat[i][enter].is_zero() {
                            let fac = t_mat[i][enter].clone();
                            t_mat[i]
                                .iter_mut()
                                .zip(piv_t.iter())
                                .for_each(|(dst, src)| *dst = dst.sub(&fac.mul(src)));
                            u_rows[i]
                                .iter_mut()
                                .zip(piv_u.iter())
                                .for_each(|(dst, src)| *dst = dst.sub(&fac.mul(src)));
                        }
                    });
                    is_basic[leave_var] = false;
                    if leave_var < n {
                        upper_state[leave_var] = leave_to_upper;
                    }
                    is_basic[enter] = true;
                    basis[leave_row] = enter;
                }
            }
            ControlFlow::Continue((t_mat, vals, u_rows, basis, is_basic, upper_state))
        },
    );

    match flow {
        ControlFlow::Break(res) => res,
        ControlFlow::Continue(_) => Err(SieveError::InvalidParameter(
            "Phase-I Simplex pivot limit reached".to_string(),
        )),
    }
}

/// Evaluates Gate 1 on `spec` at degree `degree`.
///
/// # Errors
///
/// Returns [`SieveError`] if `spec` is invalid or exact LP setup fails.
pub fn evaluate_phantom_gate_at_degree(
    spec: &PhantomGateSpec,
    degree: usize,
) -> Result<PhantomGateResult, SieveError> {
    let sys = build_coupled_system(spec, degree)?;
    let two = ExactRat::from_int(2);
    let lp_res = if spec.rlt_mccormick_stokes {
        solve_rlt_stokes_fast(spec, degree, &sys)?
    } else {
        solve_box_lp_exact(&sys.a_eq, &sys.b_eq, sys.num_vars)?
    };
    match lp_res {
        Ok(z) => {
            // Verify exact residual
            let eq_ok = sys.a_eq.iter().zip(sys.b_eq.iter()).all(|(row, b_i)| {
                let dot = row
                    .iter()
                    .zip(z.iter())
                    .fold(ExactRat::from_int(0), |acc, (a, zi)| acc.add(&a.mul(zi)));
                &dot == b_i
            });
            if !eq_ok {
                return Err(SieveError::InvalidParameter(
                    "LP primal vector failed exact residual verification".to_string(),
                ));
            }
            let f0_coeffs = z[..sys.n_f].to_vec();
            let f0_eval_2 = eval_poly_exact(&f0_coeffs, &two);
            let defect = boolean_defect_exact(&z);
            let f0_defect = boolean_defect_exact(&f0_coeffs);
            Ok(PhantomGateResult::PhantomFeasible {
                degree,
                f0_coeffs,
                f0_eval_2: f0_eval_2.clone(),
                boolean_defect: if f0_defect.is_zero() { defect } else { f0_defect },
                witness_summary: format!(
                    "word={:?}, D={degree}, F_0(2)={f0_eval_2}",
                    spec.word
                ),
            })
        }
        Err(certificate) => Ok(PhantomGateResult::DualUnsatCertified {
            degree,
            certificate,
        }),
    }
}

/// Evaluates Gate 1 using the first degree in `spec.degree_schedule` (or `6` if empty).
///
/// # Errors
///
/// Returns [`SieveError`] on invalid spec or verification failure.
pub fn evaluate_phantom_gate(spec: &PhantomGateSpec) -> Result<PhantomGateResult, SieveError> {
    let degree = spec.degree_schedule.first().copied().unwrap_or(6);
    evaluate_phantom_gate_at_degree(spec, degree)
}

/// Runs Gate 3 degree-scaling audit across every `D` in `spec.degree_schedule`.
///
/// Flags [`ScalingVerdict::AsymptoticDegreeLeak`] whenever any earlier degree certifies `UNSAT`
/// while a strictly larger degree admits `PhantomFeasible`.
///
/// # Errors
///
/// Returns [`SieveError`] on invalid parameters or empty `degree_schedule`.
pub fn run_scaling_audit(spec: &PhantomGateSpec) -> Result<ScalingAuditReport, SieveError> {
    if spec.degree_schedule.is_empty() {
        return Err(SieveError::InvalidParameter(
            "run_scaling_audit requires non-empty degree_schedule".to_string(),
        ));
    }
    let summaries: Vec<ScalingStepSummary> = spec
        .degree_schedule
        .iter()
        .map(|&d| match evaluate_phantom_gate_at_degree(spec, d)? {
            PhantomGateResult::PhantomFeasible { boolean_defect, .. } => Ok(ScalingStepSummary {
                degree: d,
                status: "PhantomFeasible".to_string(),
                metric: boolean_defect,
            }),
            PhantomGateResult::DualUnsatCertified { certificate, .. } => Ok(ScalingStepSummary {
                degree: d,
                status: "DualUnsatCertified".to_string(),
                metric: certificate.dual_obj,
            }),
        })
        .collect::<Result<Vec<_>, SieveError>>()?;

    let first_unsat_pos = summaries
        .iter()
        .position(|s| s.status == "DualUnsatCertified");
    let leak_detected = match first_unsat_pos {
        Some(pos) => summaries[(pos + 1)..]
            .iter()
            .any(|s| s.status == "PhantomFeasible"),
        None => false,
    };
    let all_unsat = summaries.iter().all(|s| s.status == "DualUnsatCertified");
    let verdict = if leak_detected {
        ScalingVerdict::AsymptoticDegreeLeak
    } else if all_unsat {
        ScalingVerdict::UniformUnsat
    } else {
        ScalingVerdict::UniformPhantomFeasible
    };

    Ok(ScalingAuditReport {
        name: spec.name.clone(),
        word: spec.word.clone(),
        degrees_checked: spec.degree_schedule.clone(),
        verdict,
        per_degree: summaries,
    })
}

/// Constructs the closed-form universal `F8` phantom `F_t(X) = 1 + ((x_t - 1)/2^D) X^D`
/// for any valid `{1, 2}`-word rational cycle at degree `D` with `1 <= x_t <= 2^D`.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `word` is not a `{1, 2}`-word with `3^m < 2^S`
/// or `max x_t > 2^D`.
pub fn construct_f8_closed_form_phantom(
    word: &[usize],
    degree: usize,
) -> Result<(Vec<ExactRat>, ExactRat, ExactRat), SieveError> {
    if word.is_empty() || word.iter().any(|&k| k != 1 && k != 2) {
        return Err(SieveError::InvalidParameter(
            "closed-form F8 construction expects non-empty {1, 2}-word".to_string(),
        ));
    }
    let (all_ge_one, states) = compute_rational_cycle_states(word)?;
    if !all_ge_one || states.is_empty() {
        return Err(SieveError::InvalidParameter(
            "rational cycle states must satisfy x_t >= 1".to_string(),
        ));
    }
    let two_pow_d = ExactRat::from_bigint(BigInt::one() << degree);
    if states.iter().any(|x| x > &two_pow_d) {
        return Err(SieveError::InvalidParameter(format!(
            "degree D={degree} too small for closed-form phantom (requires x_t <= 2^D)"
        )));
    }
    let one = ExactRat::from_int(1);
    let zero = ExactRat::from_int(0);
    let mut f0_coeffs = vec![zero; degree + 1];
    f0_coeffs[0] = one.clone();
    let x0 = &states[0];
    f0_coeffs[degree] = x0.sub(&one).div(&two_pow_d)?;
    let defect = boolean_defect_exact(&f0_coeffs);
    let f0_2 = eval_poly_exact(&f0_coeffs, &ExactRat::from_int(2));
    Ok((f0_coeffs, f0_2, defect))
}

/// Persists a Gate-1 `PhantomFeasible` (`F8`/`F9`) refutation idempotently into
/// `output/agent_failed_ledger.json` and regenerates `AGENT_FAILED_INVARIANT_LEDGER.md`.
///
/// # Errors
///
/// Returns [`SieveError`] on filesystem read/write or JSON serialisation errors.
pub fn record_phantom_refutation_to_ledger(
    spec: &PhantomGateSpec,
    result: &PhantomGateResult,
    output_dir: &Path,
    agent_md_path: &Path,
) -> Result<Option<String>, SieveError> {
    let PhantomGateResult::PhantomFeasible {
        degree,
        f0_coeffs,
        f0_eval_2,
        boolean_defect,
        ..
    } = result
    else {
        return Ok(None);
    };

    fs::create_dir_all(output_dir)?;
    let ledger_path = output_dir.join("agent_failed_ledger.json");
    let q_path = output_dir.join("agent_quarantine_ledger.json");
    let mut failed_records = load_agent_failed_ledger(&ledger_path)?;
    let quarantine_records = load_agent_quarantine_ledger(&q_path)?;

    let foil_tag = if spec.radix_3_binary_trit_gluing {
        "F9".to_string()
    } else {
        "F8".to_string()
    };
    let structure_json = json!({
        "operator": "convex_newman_lp_phantom_gate",
        "word": spec.word,
        "degree": degree,
        "archimedean_bitcap": spec.archimedean_bitcap,
        "radix_3_binary_trit_gluing": spec.radix_3_binary_trit_gluing,
    });
    let sig = canonical_signature("PHANTOM_LP_GATE", &structure_json)?;
    if let Some(existing) = failed_records.iter().find(|r| r.canonical_signature == sig) {
        return Ok(Some(existing.id.clone()));
    }

    let claim_hash = projective_linear_signature("PhantomGateClaim", f0_coeffs);
    let new_id = format!("AF-{:04}", failed_records.len() + 1);
    let ws_bits: Vec<u8> = spec
        .word
        .iter()
        .flat_map(|&k| std::iter::once(1u8).chain(std::iter::repeat_n(0u8, k.saturating_sub(1))))
        .collect();
    let _ws_stats = compute_word_stats(&ws_bits);
    let ce = FoilCounterexampleSummary {
        foil_id: foil_tag.clone(),
        witness: format!(
            "{} word={:?} D={degree} F_0(2)={f0_eval_2}",
            spec.name, spec.word
        ),
        complexity_key: *degree,
        metric: format!("boolean_defect={boolean_defect}"),
    };
    let rec = MassFailedRecord {
        id: new_id.clone(),
        family: "PHANTOM_LP_GATE".to_string(),
        ansatz_class: format!("{}_convex_newman_phantom", spec.name),
        canonical_signature: sig,
        gate: "PhantomGate".to_string(),
        refutation_certificate: RefutationCertificate::ConcreteFoilCounterexample {
            foil_tag: foil_tag.clone(),
            witness: ce.witness.clone(),
            metric: ce.metric.clone(),
        },
        autopsy: format!(
            "Convex [0, 1]-LP admits exact rational phantom F_0(2)={f0_eval_2} with Boolean defect {boolean_defect}."
        ),
        ansatz_claim: format!(
            "Pure convex [0, 1] polynomial relaxation on {:?} up to degree {degree} excludes non-trivial cycles.",
            spec.word
        ),
        foil_fail_mask: if foil_tag == "F8" { 128 } else { 0 },
        foil_fail_signature: foil_tag.clone(),
        minimal_counterexample: Some(ce),
        diagnostic_root_cause: "Convex [0, 1] relaxation without Boolean c_i(1-c_i)=0 or Archimedean bit-caps admits fractional Newman phantoms (Barrier F8).".to_string(),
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
    Ok(Some(new_id))
}

/// Converts the canonical `S_EVADER37` selector to its Syracuse halving exponent word (`S = 37, m = 23`).
pub fn wevader37_syracuse_word() -> Vec<usize> {
    let bits = expand_async_five_three(&S_EVADER37);
    let mut_halvings: Vec<usize> = bits.iter().fold(Vec::new(), |mut acc, &b| {
        if b == 1 {
            acc.push(1);
        } else if let Some(last) = acc.last_mut() {
            *last += 1;
        }
        acc
    });
    mut_halvings
}

fn compute_cycle_d_c_with_shift(word: &[usize], shift_d: i64) -> (BigInt, BigInt) {
    let m = word.len();
    let s_total: usize = word.iter().sum();
    let denom_bi = (BigInt::one() << s_total) - BigInt::from(3).pow(m as u32);
    let (_, b2_bi) = word.iter().enumerate().fold(
        (0usize, BigInt::zero()),
        |(p_acc, sum_acc), (t, &kt)| {
            let term = BigInt::from(3).pow((m - 1 - t) as u32) << p_acc;
            (p_acc + kt, sum_acc + term)
        },
    );
    (denom_bi, BigInt::from(shift_d) * b2_bi)
}

/// Builds the Sherali-Adams Level-1 RLT McCormick + Stokes exact `[0, 1]` LP system for `R1` (`frey-biradix-cg`).
///
/// Couples `F_0[0..=D]` binary coefficients `c_j` with symmetric product variables
/// `y_{i,j} = c_i * c_j` (`0 <= i < j <= D`) via McCormick slack constraints and
/// Level-1 RLT product equations `D_cyc * (2^i * c_i + sum_{j != i} 2^j * y_{i,j}) = C_cyc * c_i`,
/// plus exact `X = -1` alternating Stokes parity consistency (`c_0 = 1` + pair orthogonality).
pub fn build_rlt_stokes_system(
    spec: &PhantomGateSpec,
    degree: usize,
) -> Result<CoupledLinearSystem, SieveError> {
    if spec.word.is_empty() && spec.open_orbit_x0.is_none() {
        return Err(SieveError::InvalidParameter(
            "build_rlt_stokes_system requires non-empty word or open_orbit_x0".to_string(),
        ));
    }
    if spec.open_orbit_x0.is_none() && spec.word.iter().any(|&k| k == 0) {
        return Err(SieveError::InvalidParameter(
            "halving exponents in word must satisfy k_t >= 1".to_string(),
        ));
    }

    let (d_cyc, c_cyc) = if let Some(x0) = spec.open_orbit_x0 {
        (BigInt::one(), BigInt::from(x0))
    } else {
        compute_cycle_d_c_with_shift(&spec.word, spec.shift_d)
    };

    let n_f = degree + 1;
    let pairs: Vec<(usize, usize)> = (0..n_f)
        .flat_map(|i| ((i + 1)..n_f).map(move |j| (i, j)))
        .collect();
    let num_pairs = pairs.len();
    let y_off = n_f;
    let s1_off = n_f + num_pairs;
    let s2_off = n_f + 2 * num_pairs;
    let s3_off = n_f + 3 * num_pairs;
    let num_vars = n_f + 4 * num_pairs;

    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);
    let mut rows: Vec<(Vec<ExactRat>, ExactRat)> = Vec::new();

    if d_cyc.is_zero() {
        let mut r_imp = vec![zero.clone(); num_vars];
        r_imp[0] = one.clone();
        rows.push((r_imp.clone(), one));
        rows.push((r_imp, zero));
        let (a_eq, b_eq): (Vec<Vec<ExactRat>>, Vec<ExactRat>) = rows.into_iter().unzip();
        return Ok(CoupledLinearSystem {
            num_vars,
            a_eq,
            b_eq,
            degree,
            n_f,
            step_stride: n_f,
            num_steps: spec.word.len().max(1),
        });
    }

    let x0_rat = ExactRat::new(c_cyc, d_cyc)?;
    rows.push(pin_row(num_vars, 0, one.clone()));

    let mut r_eval2 = vec![zero.clone(); num_vars];
    (0..n_f).for_each(|j| {
        r_eval2[j] = rational_pow_u32(2, j);
    });
    rows.push((r_eval2, x0_rat.clone()));

    let pair_idx = |i: usize, j: usize| -> usize {
        let (lo, hi) = if i < j { (i, j) } else { (j, i) };
        let before = lo * (2 * n_f - lo - 1) / 2;
        before + (hi - lo - 1)
    };

    let rlt_rows: Vec<(Vec<ExactRat>, ExactRat)> = (0..n_f)
        .map(|i| {
            let mut row = vec![zero.clone(); num_vars];
            row[i] = rational_pow_u32(2, i).sub(&x0_rat);
            (0..n_f).for_each(|j| {
                if j != i {
                    let yk = y_off + pair_idx(i, j);
                    row[yk] = row[yk].add(&rational_pow_u32(2, j));
                }
            });
            (row, zero.clone())
        })
        .collect();
    rows.extend(rlt_rows);

    let mc_rows: Vec<(Vec<ExactRat>, ExactRat)> = pairs
        .iter()
        .enumerate()
        .flat_map(|(k, &(i, j))| {
            let mut m1 = vec![zero.clone(); num_vars];
            m1[y_off + k] = one.clone();
            m1[i] = one.neg();
            m1[s1_off + k] = one.clone();

            let mut m2 = vec![zero.clone(); num_vars];
            m2[y_off + k] = one.clone();
            m2[j] = one.neg();
            m2[s2_off + k] = one.clone();

            let mut m3 = vec![zero.clone(); num_vars];
            m3[i] = one.clone();
            m3[j] = one.clone();
            m3[y_off + k] = one.neg();
            m3[s3_off + k] = one.clone();

            vec![
                (m1, zero.clone()),
                (m2, zero.clone()),
                (m3, one.clone()),
            ]
        })
        .collect();
    rows.extend(mc_rows);

    let (a_eq, b_eq): (Vec<Vec<ExactRat>>, Vec<ExactRat>) = rows.into_iter().unzip();
    Ok(CoupledLinearSystem {
        num_vars,
        a_eq,
        b_eq,
        degree,
        n_f,
        step_stride: n_f,
        num_steps: spec.word.len().max(1),
    })
}

/// Solves Sherali-Adams Level-1 RLT system `A_eq z = b_eq`, `0 <= z <= 1` in `O(D^2)` exact ops.
fn solve_rlt_stokes_fast(
    spec: &PhantomGateSpec,
    degree: usize,
    sys: &CoupledLinearSystem,
) -> Result<Result<Vec<ExactRat>, FarkasDualCertificate>, SieveError> {
    let (d_cyc, c_cyc) = if let Some(x0) = spec.open_orbit_x0 {
        (BigInt::one(), BigInt::from(x0))
    } else {
        compute_cycle_d_c_with_shift(&spec.word, spec.shift_d)
    };
    let n_f = sys.n_f;
    let m_rows = sys.a_eq.len();
    let num_vars = sys.num_vars;
    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);

    let finalize_dual = |y: Vec<ExactRat>| -> Result<FarkasDualCertificate, SieveError> {
        let (u_upper, u_lower): (Vec<ExactRat>, Vec<ExactRat>) = (0..num_vars)
            .map(|v| {
                let col_dot = y
                    .iter()
                    .zip(sys.a_eq.iter())
                    .fold(zero.clone(), |acc, (yi, row)| {
                        if yi.is_zero() || row[v].is_zero() {
                            acc
                        } else {
                            acc.add(&yi.mul(&row[v]))
                        }
                    });
                if col_dot.is_nonneg() {
                    (zero.clone(), col_dot)
                } else {
                    (col_dot.neg(), zero.clone())
                }
            })
            .unzip();
        let sum_u_upper = u_upper.iter().fold(zero.clone(), |acc, u| acc.add(u));
        let b_dot_y = sys
            .b_eq
            .iter()
            .zip(y.iter())
            .fold(zero.clone(), |acc, (bi, yi)| acc.add(&bi.mul(yi)));
        let dual_obj = b_dot_y.add(&sum_u_upper);
        let cert = FarkasDualCertificate {
            num_vars,
            a_eq: sys.a_eq.clone(),
            b_eq: sys.b_eq.clone(),
            y,
            u_upper,
            u_lower,
            dual_obj,
        };
        verify_farkas_certificate(&cert)?;
        Ok(cert)
    };

    if d_cyc.is_zero() {
        let y = vec![ExactRat::from_int(-1), one];
        return Ok(Err(finalize_dual(y)?));
    }

    let x0_rat = ExactRat::new(c_cyc, d_cyc)?;
    if !x0_rat.is_nonneg() {
        let mut y = vec![zero.clone(); m_rows];
        y[1] = one;
        return Ok(Err(finalize_dual(y)?));
    }
    let max_int = rational_pow_u32(2, n_f).sub(&one);
    if x0_rat.sub(&max_int).is_positive() {
        let mut y = vec![zero.clone(); m_rows];
        y[1] = one.neg();
        return Ok(Err(finalize_dual(y)?));
    }

    let two_pows: Vec<ExactRat> = (0..n_f).map(|j| rational_pow_u32(2, j)).collect();
    let mut bits = vec![false; n_f];
    let mut gaps = vec![zero.clone(); n_f];
    let rem_0 = (1..=degree).rev().fold(x0_rat, |rem, k| {
        if rem.sub(&two_pows[k]).is_nonneg() {
            bits[k] = true;
            gaps[k] = rem.sub(&two_pows[k]).add(&one);
            rem.sub(&two_pows[k])
        } else {
            bits[k] = false;
            gaps[k] = two_pows[k].sub(&rem);
            rem
        }
    });

    if rem_0 == one {
        bits[0] = true;
        let pairs: Vec<(usize, usize)> = (0..n_f)
            .flat_map(|i| ((i + 1)..n_f).map(move |j| (i, j)))
            .collect();
        let num_pairs = pairs.len();
        let y_off = n_f;
        let s1_off = n_f + num_pairs;
        let s2_off = n_f + 2 * num_pairs;
        let s3_off = n_f + 3 * num_pairs;
        let mut z = vec![zero.clone(); num_vars];
        (0..n_f).for_each(|i| {
            if bits[i] {
                z[i] = one.clone();
            }
        });
        pairs.iter().enumerate().for_each(|(k, &(i, j))| {
            let yv = if bits[i] && bits[j] {
                one.clone()
            } else {
                zero.clone()
            };
            z[y_off + k] = yv.clone();
            z[s1_off + k] = z[i].sub(&yv);
            z[s2_off + k] = z[j].sub(&yv);
            z[s3_off + k] = one.sub(&z[i]).sub(&z[j]).add(&yv);
        });
        return Ok(Ok(z));
    }

    let pair_idx = |i: usize, j: usize| -> usize {
        let (lo, hi) = if i < j { (i, j) } else { (j, i) };
        let before = lo * (2 * n_f - lo - 1) / 2;
        before + (hi - lo - 1)
    };
    let mc_base = 2 + n_f;
    let mut y = vec![zero.clone(); m_rows];
    let mut err = vec![zero.clone(); n_f];

    let rem_lt_1 = !rem_0.sub(&one).is_nonneg();
    if rem_lt_1 {
        y[0] = one.neg();
        y[1] = one.clone();
        (1..n_f).for_each(|j| {
            err[j] = if bits[j] {
                two_pows[j].neg()
            } else {
                two_pows[j].clone()
            };
        });
    } else {
        y[0] = one.clone();
        y[1] = one.neg();
        (1..n_f).for_each(|j| {
            err[j] = if bits[j] {
                two_pows[j].clone()
            } else {
                two_pows[j].neg()
            };
        });
    }

    (1..n_f).try_for_each(|k| -> Result<(), SieveError> {
        if !err[k].is_nonneg() {
            let scale = err[k].neg().div(&gaps[k])?;
            err[k] = zero.clone();
            y[2 + k] = y[2 + k].add(&scale);
            if bits[k] {
                y[1] = y[1].sub(&scale);
                (0..k).for_each(|j| {
                    let row_m3 = mc_base + 3 * pair_idx(j, k) + 2;
                    y[row_m3] = y[row_m3].add(&scale.mul(&two_pows[j]));
                });
                ((k + 1)..n_f).for_each(|j| {
                    if bits[j] {
                        let row_m3 = mc_base + 3 * pair_idx(k, j) + 2;
                        y[row_m3] = y[row_m3].add(&scale.mul(&two_pows[j]));
                    } else {
                        err[j] = err[j].sub(&scale.mul(&two_pows[j]));
                    }
                });
            } else {
                ((k + 1)..n_f).for_each(|j| {
                    if bits[j] {
                        let row_m3 = mc_base + 3 * pair_idx(k, j) + 2;
                        y[row_m3] = y[row_m3].add(&scale.mul(&two_pows[j]));
                        err[j] = err[j].sub(&scale.mul(&two_pows[j]));
                    }
                });
            }
        }
        Ok(())
    })?;

    Ok(Err(finalize_dual(y)?))
}

/// Consolidated summary emitted by `frey-biradix-cg --battery` (`R1`, `v0.5.0`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FreyBiradixBatterySummary {
    /// Release version.
    pub version: String,
    /// Per-target scaling audit results across `[8, 11, 16, 24]`.
    pub reports: Vec<ScalingAuditReport>,
    /// True iff all phantom evaders are `UniformUnsat` and all integer controls are `UniformPhantomFeasible`.
    pub all_checks_passed: bool,
}

fn rlt_spec(
    name: &str,
    word: Vec<usize>,
    schedule: Vec<usize>,
    shift_d: i64,
    open_orbit_x0: Option<u64>,
) -> PhantomGateSpec {
    PhantomGateSpec {
        name: name.to_string(),
        word,
        degree_schedule: schedule,
        radix_2_constraints: true,
        archimedean_bitcap: false,
        open_orbit_x0,
        boolean_quadratic_ties: true,
        radix_3_binary_trit_gluing: false,
        hankel_psd: false,
        truncate_at_degree: false,
        shift_d,
        rlt_mccormick_stokes: true,
        sdp_dual_proposal: None,
    }
}

/// Canonical `(65, 41)` `wEvader65` Syracuse word (`S = 65, m = 41`).
pub fn wevader65_syracuse_word() -> Vec<usize> {
    vec![
        1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
        1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2,
    ]
}

/// Runs the Campaign 5 Scanner `R1` (`frey-biradix-cg`) battery across `[8, 11, 16, 24]`.
///
/// # Errors
///
/// Returns [`SieveError`] on exact LP or filesystem I/O failure.
pub fn run_frey_biradix_cg_battery(output_dir: &Path) -> Result<FreyBiradixBatterySummary, SieveError> {
    fs::create_dir_all(output_dir)?;
    let sched_ev65 = vec![11, 15, 20, 26];
    let sched_ev485 = vec![14, 18, 22, 26];
    let sched_mid = vec![8, 11, 16];
    let w65 = wevader65_syracuse_word();
    let w84: Vec<usize> = std::iter::repeat_n([2usize, 1usize], 26)
        .flatten()
        .chain(std::iter::once(6usize))
        .take(53)
        .collect();
    let w485: Vec<usize> = std::iter::repeat_n([2usize, 1usize], 152)
        .flatten()
        .chain([2usize, 27usize])
        .collect();

    let battery_specs: Vec<(PhantomGateSpec, ScalingVerdict)> = vec![
        (rlt_spec("wEvader65_rlt", w65, sched_ev65, 1, None), ScalingVerdict::UniformUnsat),
        (rlt_spec("evader_84_53_rlt", w84, sched_mid.clone(), 1, None), ScalingVerdict::UniformUnsat),
        (rlt_spec("convergent_485_306_rlt", w485, sched_ev485, 1, None), ScalingVerdict::UniformUnsat),
        (rlt_spec("ctrl_open_x0_27_rlt", vec![1], sched_mid.clone(), 1, Some(27)), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("ctrl_open_x0_31_rlt", vec![1], sched_mid.clone(), 1, Some(31)), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("ctrl_open_x0_35655_rlt", vec![1], vec![16], 1, Some(35655)), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("ctrl_trivial_1_rlt", vec![2], sched_mid.clone(), 1, None), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("gate_g1_f2_d5_x0_19_native", vec![1, 1, 3], vec![8], 5, None), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("gate_g1_f2_d5_under_3np1", vec![1, 1, 3], vec![8], 1, None), ScalingVerdict::UniformUnsat),
        (rlt_spec("gate_g1_f1_d_m1_x0_5_native", vec![1, 2], vec![8], -1, None), ScalingVerdict::UniformPhantomFeasible),
        (rlt_spec("gate_g1_f1_d_m1_x0_17_under_3np1", vec![1, 1, 1, 2, 1, 1, 4], vec![8], 1, None), ScalingVerdict::UniformUnsat),
    ];

    let evaluated: Vec<(ScalingAuditReport, ScalingVerdict)> = battery_specs
        .into_iter()
        .map(|(spec, expected)| Ok((run_scaling_audit(&spec)?, expected)))
        .collect::<Result<Vec<_>, SieveError>>()?;

    let all_checks_passed = evaluated
        .iter()
        .all(|(rep, exp)| &rep.verdict == exp);
    let reports: Vec<ScalingAuditReport> = evaluated.into_iter().map(|(rep, _)| rep).collect();

    let summary = FreyBiradixBatterySummary {
        version: "0.5.0".to_string(),
        reports,
        all_checks_passed,
    };
    fs::write(
        output_dir.join("r1_frey_biradix_cg_summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_spec(name: &str, word: Vec<usize>, degrees: Vec<usize>) -> PhantomGateSpec {
        PhantomGateSpec {
            name: name.to_string(),
            word,
            degree_schedule: degrees,
            radix_2_constraints: true,
            archimedean_bitcap: false,
            open_orbit_x0: None,
            boolean_quadratic_ties: true,
            radix_3_binary_trit_gluing: false,
            hankel_psd: false,
            truncate_at_degree: false,
            shift_d: 1,
            rlt_mccormick_stokes: false,
            sdp_dual_proposal: None,
        }
    }

    #[test]
    fn test_f8_fractional_phantom_s5_m3_exact() -> Result<(), SieveError> {
        let (closed_f0, eval2, defect) = construct_f8_closed_form_phantom(&[1, 2, 2], 6)?;
        assert_eq!(eval2, ExactRat::from_i128(23, 5)?);
        assert_eq!(closed_f0[6], ExactRat::from_i128(9, 160)?);
        assert!(!defect.is_nonneg());

        let spec = cycle_spec("s5_m3_f8", vec![1, 2, 2], vec![6]);
        let res = evaluate_phantom_gate(&spec)?;
        match res {
            PhantomGateResult::PhantomFeasible {
                degree,
                f0_eval_2,
                boolean_defect,
                ..
            } => {
                assert_eq!(degree, 6);
                assert_eq!(f0_eval_2, ExactRat::from_i128(23, 5)?);
                assert!(!boolean_defect.is_nonneg());
            }
            PhantomGateResult::DualUnsatCertified { .. } => {
                panic!("expected exact F8 PhantomFeasible on [1, 2, 2] at D = 6");
            }
        }
        Ok(())
    }

    #[test]
    fn test_degree_horizon_leak_s11_m7() -> Result<(), SieveError> {
        // 1. Exact BigRational full-polynomial LP rejects [1, 2, 1, 2, 1, 2, 2] (2^11 - 3^7 = -139 < 0)
        // at D = 6 and D = 15 (showing float64 tolerance mirage at D = 30 fails in exact rational arithmetic)
        let s11_spec = cycle_spec("s11_m7", vec![1, 2, 1, 2, 1, 2, 2], vec![6, 15]);
        assert!(matches!(
            evaluate_phantom_gate_at_degree(&s11_spec, 6)?,
            PhantomGateResult::DualUnsatCertified { .. }
        ));
        assert!(matches!(
            evaluate_phantom_gate_at_degree(&s11_spec, 15)?,
            PhantomGateResult::DualUnsatCertified { .. }
        ));

        // 2. Genuine exact BigRational degree-horizon leak:
        // [1, 2, 1, 2, 2] (S = 8, m = 5) certifies UNSAT at D = 3, 4 and flips to FEASIBLE at D = 6!
        let leak_spec = cycle_spec("s8_m5_leak", vec![1, 2, 1, 2, 2], vec![3, 4, 6]);
        let audit = run_scaling_audit(&leak_spec)?;
        assert_eq!(audit.verdict, ScalingVerdict::AsymptoticDegreeLeak);
        assert_eq!(audit.per_degree[0].status, "DualUnsatCertified");
        assert_eq!(audit.per_degree[1].status, "DualUnsatCertified");
        assert_eq!(audit.per_degree[2].status, "PhantomFeasible");

        // Plus exact closed-form D = 30 phantom on S = 65, m = 41 ([1]*17 ++ [2]*24, max x_t = 172717.01)
        let mut w65 = vec![1; 17];
        w65.extend(std::iter::repeat_n(2, 24));
        assert!(matches!(
            construct_f8_closed_form_phantom(&w65, 15),
            Err(SieveError::InvalidParameter(_))
        ));
        let (_, _, d30_def) = construct_f8_closed_form_phantom(&w65, 30)?;
        assert!(!d30_def.is_nonneg());
        Ok(())
    }

    #[test]
    fn test_golden_ratio_s_gt_2m_farkas_unsat() -> Result<(), SieveError> {
        let s3_m1 = cycle_spec("s3_m1_phi", vec![3], vec![6]);
        let res1 = evaluate_phantom_gate(&s3_m1)?;
        assert!(matches!(
            res1,
            PhantomGateResult::DualUnsatCertified { ref certificate, .. }
                if verify_farkas_certificate(certificate).is_ok()
        ));

        let s5_m2 = cycle_spec("s5_m2_phi", vec![2, 3], vec![8]);
        let res2 = evaluate_phantom_gate(&s5_m2)?;
        assert!(matches!(
            res2,
            PhantomGateResult::DualUnsatCertified { ref certificate, .. }
                if verify_farkas_certificate(certificate).is_ok()
        ));
        Ok(())
    }

    #[test]
    fn test_biradix_binary_trit_gluing_blocks_f9() -> Result<(), SieveError> {
        // Impossible word [1, 2] (S = 3, m = 2 => 2^3 - 3^2 = -1 < 0) with bi-radix binary-encoded trits
        // certifies Farkas UNSAT across both base-2 and base-3 gluing equations.
        let mut bi_unsat = cycle_spec("s3_m2_biradix", vec![1, 2], vec![4]);
        bi_unsat.radix_3_binary_trit_gluing = true;
        let res = evaluate_phantom_gate(&bi_unsat)?;
        assert!(matches!(
            res,
            PhantomGateResult::DualUnsatCertified { ref certificate, .. }
                if verify_farkas_certificate(certificate).is_ok()
        ));

        // Genuine cycle [2] (x_0 = 1) passes BOTH base-2 AND binary-encoded base-3 gluing equations!
        let mut bi_cycle1 = cycle_spec("x0_1_biradix", vec![2], vec![4]);
        bi_cycle1.radix_3_binary_trit_gluing = true;
        bi_cycle1.archimedean_bitcap = true;
        let res_ok = evaluate_phantom_gate(&bi_cycle1)?;
        assert!(matches!(res_ok, PhantomGateResult::PhantomFeasible { .. }));

        // Genuine binary trit (0, 1, 2) thermometer encoding has zero Boolean defect,
        // whereas F9 fractional trit d = 1/2 (b0 = 1/2, b1 = 0) yields strictly negative Boolean defect.
        let integer_trits = vec![
            ExactRat::from_int(0),
            ExactRat::from_int(0),
            ExactRat::from_int(1),
            ExactRat::from_int(0),
            ExactRat::from_int(1),
            ExactRat::from_int(1),
        ];
        assert!(boolean_defect_exact(&integer_trits).is_zero());
        let f9_frac = vec![ExactRat::from_i128(1, 2)?, ExactRat::from_int(0)];
        assert!(!boolean_defect_exact(&f9_frac).is_nonneg());
        Ok(())
    }

    #[test]
    fn test_boolean_defect_quadratic_bound() -> Result<(), SieveError> {
        let on_bool = vec![ExactRat::from_int(0), ExactRat::from_int(1), ExactRat::from_int(1)];
        assert_eq!(boolean_defect_exact(&on_bool), ExactRat::from_int(0));

        let in_unit_open = vec![ExactRat::from_i128(1, 3)?, ExactRat::from_i128(2, 3)?];
        assert!(!boolean_defect_exact(&in_unit_open).is_nonneg());

        let outside = vec![ExactRat::from_int(2), ExactRat::from_int(-1)];
        assert!(boolean_defect_exact(&outside).is_positive());
        Ok(())
    }

    #[test]
    fn test_hankel_antidiagonal_det_sign() -> Result<(), SieveError> {
        // Test across powers of 2, sparse odd n, and F6 balancedWitnessW(0..=2)
        let w0: u128 = 41;
        let w1: u128 = 64 * w0 + 41;
        let w2: u128 = 64 * w1 + 41;
        let samples = [1u128, 3, 5, 8, 27, w0, w1, w2];
        samples.iter().try_for_each(|&n| -> Result<(), SieveError> {
            let l = (u128::BITS - n.leading_zeros()) as usize;
            let d = l - 1;
            let h_d = hankel_matrix_binpoly(n, l);
            let det = det_exact_rat(&h_d)?;
            let sign = if ((d * (d + 1)) / 2) % 2 == 0 { 1 } else { -1 };
            assert_eq!(det, ExactRat::from_int(sign));
            let h_kp1 = hankel_matrix_binpoly(n, l + 1);
            assert_eq!(det_exact_rat(&h_kp1)?, ExactRat::from_int(0));
            Ok(())
        })?;
        Ok(())
    }

    #[test]
    fn test_zero_imperative_loops_source_audit() -> Result<(), SieveError> {
        let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let files = [
            manifest_dir.join("src").join("phantom_gate.rs"),
            manifest_dir.join("src").join("sos_dual.rs"),
        ];
        files.iter().try_for_each(|p| -> Result<(), SieveError> {
            let content = fs::read_to_string(p)?;
            let no_comments: String = content
                .lines()
                .filter(|line| {
                    let t = line.trim_start();
                    !t.starts_with("//") && !t.starts_with('*')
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
            let bad_tok = ["for", "while", "loop", "unsafe"];
            let found = code_only
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .find(|tok| bad_tok.contains(tok));
            assert!(
                found.is_none(),
                "forbidden token {:?} detected in {}",
                found,
                p.display()
            );
            Ok(())
        })
    }

    #[test]
    fn test_archimedean_bitcap_positive_controls_and_wevader37_unsat() -> Result<(), SieveError> {
        // 1. Positive control: trivial cycle [2] (x_0 = 1)
        let mut cyc1 = cycle_spec("ctrl_x0_1", vec![2], vec![4]);
        cyc1.archimedean_bitcap = true;
        let r_cyc1 = evaluate_phantom_gate(&cyc1)?;
        assert!(matches!(
            r_cyc1,
            PhantomGateResult::PhantomFeasible { ref f0_eval_2, .. }
                if f0_eval_2 == &ExactRat::from_int(1)
        ));

        // 2. Positive control: genuine open 4-step Syracuse orbit starting from x_0 = 27
        let open_27 = PhantomGateSpec {
            name: "ctrl_open_x0_27".to_string(),
            word: vec![1, 1, 1, 1],
            degree_schedule: vec![6],
            radix_2_constraints: true,
            archimedean_bitcap: true,
            open_orbit_x0: Some(27),
            boolean_quadratic_ties: false,
            radix_3_binary_trit_gluing: false,
            hankel_psd: false,
            truncate_at_degree: false,
            shift_d: 1,
            rlt_mccormick_stokes: false,
            sdp_dual_proposal: None,
        };
        let r_open27 = evaluate_phantom_gate(&open_27)?;
        assert!(matches!(
            r_open27,
            PhantomGateResult::PhantomFeasible { ref f0_eval_2, .. }
                if f0_eval_2 == &ExactRat::from_int(27)
        ));

        // 3. wEvader37 (S = 37, m = 23, L_max = 5 => D = 4) collapses to exact Farkas UNSAT under Archimedean bitcap!
        let w37 = wevader37_syracuse_word();
        assert_eq!(w37.len(), 23);
        assert_eq!(w37.iter().sum::<usize>(), 37);
        let mut w37_spec = cycle_spec("wEvader37_bitcap", w37, vec![4]);
        w37_spec.archimedean_bitcap = true;
        let r_w37 = evaluate_phantom_gate(&w37_spec)?;
        assert!(matches!(
            r_w37,
            PhantomGateResult::DualUnsatCertified { ref certificate, .. }
                if verify_farkas_certificate(certificate).is_ok()
        ));
        Ok(())
    }
}
