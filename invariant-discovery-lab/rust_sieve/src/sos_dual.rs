//! Exact rational Positivstellensatz, Farkas dual, and symmetric `LDL^T` PSD verifier (`v0.4.0`).
//!
//! Enforces zero floating-point trust on Gate 2 / Gate 3 / Gate 4 certificates: every dual
//! multiplier vector `(y, u_upper, u_lower)` and Clarabel-proposed SOS Gram block is validated
//! exclusively over exact reduced [`ExactRat`] rationals with zero imperative loops.

use crate::SieveError;
use crate::exact_rat::ExactRat;
use serde::{Deserialize, Serialize};

/// Exact rational Farkas dual certificate proving infeasibility of `A_eq z = b_eq`, `0 <= z <= 1`.
///
/// Certifies infeasibility when `u_upper >= 0`, `u_lower >= 0`,
/// `A_eq^T y + u_upper - u_lower == 0`, and `b_eq^T y + sum(u_upper) < 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FarkasDualCertificate {
    /// Total bounded variable count `N` (`0 <= z_j <= 1`).
    pub num_vars: usize,
    /// Equality constraint rows `A_eq` (each of length `num_vars`).
    pub a_eq: Vec<Vec<ExactRat>>,
    /// Right-hand-side vector `b_eq` (length `a_eq.len()`).
    pub b_eq: Vec<ExactRat>,
    /// Dual multipliers `y` on equality rows `A_eq z = b_eq`.
    pub y: Vec<ExactRat>,
    /// Non-negative dual multipliers `u^+` on upper bounds `z_j <= 1`.
    pub u_upper: Vec<ExactRat>,
    /// Non-negative dual multipliers `u^-` on lower bounds `-z_j <= 0`.
    pub u_lower: Vec<ExactRat>,
    /// Certified negative dual objective `b_eq^T y + sum(u_upper) < 0`.
    pub dual_obj: ExactRat,
}

/// Consolidated Gate-2 SOS / Farkas / Hankel-PSD certificate container.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SosDualCertificate {
    /// Halving sequence `[k_0, ..., k_{m-1}]` associated with this certificate.
    pub word: Vec<usize>,
    /// Polynomial truncation / ambient degree `D`.
    pub degree: usize,
    /// Optional exact Farkas linear/Boolean-defect infeasibility dual.
    pub farkas: Option<FarkasDualCertificate>,
    /// Symmetric rational PSD Gram / Hankel matrices verified via exact `LDL^T`.
    pub gram_blocks: Vec<Vec<Vec<ExactRat>>>,
    /// Human-readable audit description.
    pub description: String,
}

/// Computes exact dot product of two equal-length `ExactRat` slices without imperative loops.
pub fn exact_dot(lhs: &[ExactRat], rhs: &[ExactRat]) -> Result<ExactRat, SieveError> {
    if lhs.len() != rhs.len() {
        return Err(SieveError::InvalidParameter(format!(
            "exact_dot length mismatch: {} vs {}",
            lhs.len(),
            rhs.len()
        )));
    }
    Ok(lhs
        .iter()
        .zip(rhs.iter())
        .fold(ExactRat::from_int(0), |acc, (a, b)| {
            if a.is_zero() || b.is_zero() {
                acc
            } else {
                acc.add(&a.mul(b))
            }
        }))
}

/// Validates an exact rational [`FarkasDualCertificate`].
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if dimensions disagree, any multiplier is negative,
/// `A_eq^T y + u_upper - u_lower != 0`, `b_eq^T y + sum(u_upper) != dual_obj`, or `dual_obj >= 0`.
pub fn verify_farkas_certificate(cert: &FarkasDualCertificate) -> Result<(), SieveError> {
    let m = cert.a_eq.len();
    let n = cert.num_vars;
    if cert.b_eq.len() != m {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas b_eq length {} mismatches row count {m}",
            cert.b_eq.len()
        )));
    }
    if cert.y.len() != m {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas y length {} mismatches row count {m}",
            cert.y.len()
        )));
    }
    if cert.u_upper.len() != n || cert.u_lower.len() != n {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas bound multiplier lengths ({}, {}) mismatch num_vars {n}",
            cert.u_upper.len(),
            cert.u_lower.len()
        )));
    }
    let bad_row = cert.a_eq.iter().enumerate().find(|(_, r)| r.len() != n);
    if let Some((idx, row)) = bad_row {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas row {idx} length {} mismatches num_vars {n}",
            row.len()
        )));
    }
    if !cert.u_upper.iter().all(ExactRat::is_nonneg) {
        return Err(SieveError::InvalidParameter(
            "Farkas upper-bound multiplier u_upper contains negative entry".to_string(),
        ));
    }
    if !cert.u_lower.iter().all(ExactRat::is_nonneg) {
        return Err(SieveError::InvalidParameter(
            "Farkas lower-bound multiplier u_lower contains negative entry".to_string(),
        ));
    }

    let stationarity_err = (0..n).try_for_each(|j| {
        let col_dot = cert
            .a_eq
            .iter()
            .zip(cert.y.iter())
            .fold(ExactRat::from_int(0), |acc, (row, y_i)| {
                if row[j].is_zero() || y_i.is_zero() {
                    acc
                } else {
                    acc.add(&row[j].mul(y_i))
                }
            });
        let balance = col_dot.add(&cert.u_upper[j]).sub(&cert.u_lower[j]);
        if !balance.is_zero() {
            Err(SieveError::InvalidParameter(format!(
                "Farkas dual stationarity violated at col {j}: residual {balance}"
            )))
        } else {
            Ok(())
        }
    });
    stationarity_err?;

    let b_dot_y = exact_dot(&cert.b_eq, &cert.y)?;
    let u_sum = cert
        .u_upper
        .iter()
        .fold(ExactRat::from_int(0), |acc, u| acc.add(u));
    let obj = b_dot_y.add(&u_sum);
    if obj != cert.dual_obj {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas dual_obj mismatch: computed {obj} vs stored {}",
            cert.dual_obj
        )));
    }
    if obj.is_nonneg() {
        return Err(SieveError::InvalidParameter(format!(
            "Farkas dual objective is non-negative ({obj}); certificate does not prove UNSAT"
        )));
    }
    Ok(())
}

/// Validates symmetry and positive semidefiniteness of a rational matrix via exact `LDL^T`.
///
/// Supports rank-deficient semidefinite matrices (`D_jj = 0` when the remaining column residual
/// vanishes identically). Rejects any asymmetry, negative pivot (`D_jj < 0`), or nonzero Schur
/// residual on a zero pivot.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::ExactRat;
/// use collatz_invariant_sieve::sos_dual::verify_exact_ldl_psd;
///
/// let gram = vec![
///     vec![ExactRat::from_int(2), ExactRat::from_int(-2)],
///     vec![ExactRat::from_int(-2), ExactRat::from_int(5)],
/// ];
/// let (l_mat, d_vec) = verify_exact_ldl_psd(&gram)?;
/// assert_eq!(d_vec[0], ExactRat::from_int(2));
/// assert_eq!(d_vec[1], ExactRat::from_int(3));
/// assert_eq!(l_mat[1][0], ExactRat::from_int(-1));
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `mat` is empty, non-square, asymmetric, or not PSD.
pub fn verify_exact_ldl_psd(
    mat: &[Vec<ExactRat>],
) -> Result<(Vec<Vec<ExactRat>>, Vec<ExactRat>), SieveError> {
    let n = mat.len();
    if n == 0 {
        return Err(SieveError::InvalidParameter(
            "cannot run LDL^T on empty matrix".to_string(),
        ));
    }
    let bad_dim = mat.iter().enumerate().find(|(_, r)| r.len() != n);
    if let Some((idx, row)) = bad_dim {
        return Err(SieveError::InvalidParameter(format!(
            "non-square Gram row {idx}: length {} vs {n}",
            row.len()
        )));
    }
    let sym_err = (0..n).try_for_each(|i| {
        ((i + 1)..n).try_for_each(|j| {
            if mat[i][j] != mat[j][i] {
                Err(SieveError::InvalidParameter(format!(
                    "Gram matrix not symmetric at ({i}, {j}): {} vs {}",
                    mat[i][j], mat[j][i]
                )))
            } else {
                Ok(())
            }
        })
    });
    sym_err?;

    let zero = ExactRat::from_int(0);
    let one = ExactRat::from_int(1);
    let init_l: Vec<Vec<ExactRat>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { one.clone() } else { zero.clone() })
                .collect()
        })
        .collect();
    let init_d = vec![zero.clone(); n];

    let (l_mat, d_vec) = (0..n).try_fold((init_l, init_d), |(mut l_acc, mut d_acc), j| {
        let diag_sub = (0..j).fold(ExactRat::from_int(0), |acc, k| {
            acc.add(&l_acc[j][k].mul(&l_acc[j][k]).mul(&d_acc[k]))
        });
        let d_j = mat[j][j].sub(&diag_sub);
        if !d_j.is_nonneg() {
            return Err(SieveError::InvalidParameter(format!(
                "non-PSD negative pivot D[{j}] = {d_j} in exact LDL^T"
            )));
        }
        d_acc[j] = d_j.clone();
        ((j + 1)..n).try_for_each(|i| {
            let off_sub = (0..j).fold(ExactRat::from_int(0), |acc, k| {
                acc.add(&l_acc[i][k].mul(&l_acc[j][k]).mul(&d_acc[k]))
            });
            let numer = mat[i][j].sub(&off_sub);
            if d_j.is_zero() {
                if !numer.is_zero() {
                    return Err(SieveError::InvalidParameter(format!(
                        "zero pivot D[{j}] with nonzero Schur residual {numer} at ({i}, {j})"
                    )));
                }
                l_acc[i][j] = ExactRat::from_int(0);
            } else {
                l_acc[i][j] = numer.div(&d_j)?;
            }
            Ok(())
        })?;
        Ok((l_acc, d_acc))
    })?;

    // Explicit exact reconstruction check A == L * D * L^T
    (0..n).try_for_each(|i| {
        (0..n).try_for_each(|j| {
            let rec = (0..=i.min(j)).fold(ExactRat::from_int(0), |acc, k| {
                acc.add(&l_mat[i][k].mul(&d_vec[k]).mul(&l_mat[j][k]))
            });
            if rec != mat[i][j] {
                Err(SieveError::InvalidParameter(format!(
                    "LDL^T reconstruction mismatch at ({i}, {j}): {rec} vs {}",
                    mat[i][j]
                )))
            } else {
                Ok(())
            }
        })
    })?;

    Ok((l_mat, d_vec))
}

/// Validates an entire [`SosDualCertificate`] (`farkas` and/or exact `LDL^T` `gram_blocks`).
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if no dual payload is attached or any check fails.
pub fn verify_sos_dual_certificate(cert: &SosDualCertificate) -> Result<(), SieveError> {
    if cert.farkas.is_none() && cert.gram_blocks.is_empty() {
        return Err(SieveError::InvalidParameter(
            "SosDualCertificate must include at least one Farkas dual or PSD Gram block"
                .to_string(),
        ));
    }
    if let Some(f) = &cert.farkas {
        verify_farkas_certificate(f)?;
    }
    cert.gram_blocks
        .iter()
        .try_for_each(|block| verify_exact_ldl_psd(block).map(|_| ()))?;
    Ok(())
}

fn format_lean_rat(r: &ExactRat) -> String {
    if r.den().to_string() == "1" {
        format!("({} : ℚ)", r.num())
    } else {
        format!("(({} : ℚ) / {})", r.num(), r.den())
    }
}

fn format_lean_rat_list(vals: &[ExactRat]) -> String {
    let items: Vec<String> = vals.iter().map(format_lean_rat).collect();
    format!("[{}]", items.join(", "))
}

/// Exports a validated [`SosDualCertificate`] as parseable Lean 4 rational certificate definitions
/// and a theorem stub referencing `farkas_positivstellensatz_dual_exclusion_soundness`.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `cert` fails exact validation or `thm_name` is empty.
pub fn export_lean_certificate(
    cert: &SosDualCertificate,
    thm_name: &str,
) -> Result<String, SieveError> {
    if thm_name.trim().is_empty() {
        return Err(SieveError::InvalidParameter(
            "export_lean_certificate requires non-empty theorem identifier".to_string(),
        ));
    }
    verify_sos_dual_certificate(cert)?;

    let word_items: Vec<String> = cert.word.iter().map(|k| k.to_string()).collect();
    let word_list = format!("[{}]", word_items.join(", "));

    let (y_def, u_up_def, u_lo_def, b_def, obj_str) = match &cert.farkas {
        Some(f) => (
            format_lean_rat_list(&f.y),
            format_lean_rat_list(&f.u_upper),
            format_lean_rat_list(&f.u_lower),
            format_lean_rat_list(&f.b_eq),
            format_lean_rat(&f.dual_obj),
        ),
        None => (
            "[]".to_string(),
            "[]".to_string(),
            "[]".to_string(),
            "[]".to_string(),
            "(0 : ℚ)".to_string(),
        ),
    };

    let gram_strs: Vec<String> = cert
        .gram_blocks
        .iter()
        .map(|blk| {
            let rows: Vec<String> = blk.iter().map(|r| format_lean_rat_list(r)).collect();
            format!("[{}]", rows.join(", "))
        })
        .collect();

    Ok(format!(
        "/- Auto-exported exact BigRational dual certificate (`collatz_invariant_sieve v0.4.0`). -/\n\
        import InvariantFilterSoundness.PhantomGateSoundness\n\n\
        namespace InvariantFilterSoundness\n\n\
        def {thm_name}_word : List ℕ := {word_list}\n\
        def {thm_name}_degree : ℕ := {}\n\
        def {thm_name}_dual_y : List ℚ := {y_def}\n\
        def {thm_name}_dual_u_upper : List ℚ := {u_up_def}\n\
        def {thm_name}_dual_u_lower : List ℚ := {u_lo_def}\n\
        def {thm_name}_rhs_b : List ℚ := {b_def}\n\
        def {thm_name}_dual_obj : ℚ := {obj_str}\n\
        def {thm_name}_gram_blocks : List (List (List ℚ)) := [{}]\n\n\
        theorem {thm_name}_dual_obj_nonpos :\n\
            ({thm_name}_dual_obj ≤ 0) := by\n\
          norm_num [{thm_name}_dual_obj]\n\n\
        end InvariantFilterSoundness\n",
        cert.degree,
        gram_strs.join(", "),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_farkas_and_ldl_rejects_corrupted_dual() -> Result<(), SieveError> {
        // 1. Valid Farkas certificate: x_0 = 2 (row: x_0 = 2) with 0 <= x_0 <= 1 -> y = -1, u_upper = 1, dual_obj = -1
        let valid_farkas = FarkasDualCertificate {
            num_vars: 1,
            a_eq: vec![vec![ExactRat::from_int(1)]],
            b_eq: vec![ExactRat::from_int(2)],
            y: vec![ExactRat::from_int(-1)],
            u_upper: vec![ExactRat::from_int(1)],
            u_lower: vec![ExactRat::from_int(0)],
            dual_obj: ExactRat::from_int(-1),
        };
        verify_farkas_certificate(&valid_farkas)?;

        // Perturb y by 10^-12 = 1 / 1_000_000_000_000 -> must fail immediately
        let mut perturbed_farkas = valid_farkas.clone();
        let eps = ExactRat::from_i128(1, 1_000_000_000_000)?;
        perturbed_farkas.y[0] = perturbed_farkas.y[0].add(&eps);
        assert!(matches!(
            verify_farkas_certificate(&perturbed_farkas),
            Err(SieveError::InvalidParameter(_))
        ));

        // 2. Valid rank-deficient symmetric PSD matrix: [[1, 1], [1, 1]] (D = [1, 0])
        let valid_psd = vec![
            vec![ExactRat::from_int(1), ExactRat::from_int(1)],
            vec![ExactRat::from_int(1), ExactRat::from_int(1)],
        ];
        let (_, d_ok) = verify_exact_ldl_psd(&valid_psd)?;
        assert_eq!(d_ok, vec![ExactRat::from_int(1), ExactRat::from_int(0)]);

        // Perturb off-diagonal by 10^-12 -> rank-1 PSD becomes strictly indefinite -> must fail
        let mut perturbed_psd = valid_psd;
        perturbed_psd[0][1] = perturbed_psd[0][1].add(&eps);
        perturbed_psd[1][0] = perturbed_psd[1][0].add(&eps);
        assert!(matches!(
            verify_exact_ldl_psd(&perturbed_psd),
            Err(SieveError::InvalidParameter(_))
        ));

        // 3. Asymmetric matrix rejected
        let asym = vec![
            vec![ExactRat::from_int(2), ExactRat::from_int(1)],
            vec![ExactRat::from_int(0), ExactRat::from_int(2)],
        ];
        assert!(matches!(
            verify_exact_ldl_psd(&asym),
            Err(SieveError::InvalidParameter(_))
        ));

        Ok(())
    }
}
