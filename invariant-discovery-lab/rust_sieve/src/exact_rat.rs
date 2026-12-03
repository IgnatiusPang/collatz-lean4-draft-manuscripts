//! Exact reduced rational arithmetic (`ExactRat`) backed by `num_bigint::BigInt`.
//!
//! Every rational number is normalised into lowest terms with a strictly positive
//! denominator so zero floating-point rounding enters `E-Gate`, `F-Gate`, or `L-Gate`.

use crate::SieveError;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::fmt;

/// Exact arbitrary-precision rational number `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExactRat {
    num: BigInt,
    den: BigInt,
}

impl ExactRat {
    /// Constructs a normalised rational `num / den`, returning [`SieveError::DivisionByZero`] if `den == 0`.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use collatz_invariant_sieve::exact_rat::ExactRat;
    /// use num_bigint::BigInt;
    ///
    /// let r = ExactRat::new(BigInt::from(-6), BigInt::from(-9))?;
    /// assert_eq!(r.num(), &BigInt::from(2));
    /// assert_eq!(r.den(), &BigInt::from(3));
    /// # Ok::<(), collatz_invariant_sieve::SieveError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`SieveError::DivisionByZero`] when `den` is zero.
    pub fn new(num: BigInt, den: BigInt) -> Result<Self, SieveError> {
        if den.is_zero() {
            return Err(SieveError::DivisionByZero);
        }
        let (signed_num, signed_den) = if den.is_negative() {
            (-num, -den)
        } else {
            (num, den)
        };
        if signed_num.is_zero() {
            return Ok(Self {
                num: BigInt::from(0),
                den: BigInt::from(1),
            });
        }
        let g = signed_num.abs().gcd(&signed_den);
        Ok(Self {
            num: signed_num / &g,
            den: signed_den / g,
        })
    }

    /// Creates an exact rational from a signed `i128` numerator and denominator.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use collatz_invariant_sieve::exact_rat::ExactRat;
    ///
    /// let half = ExactRat::from_i128(1, 2)?;
    /// let quarter = half.mul(&half);
    /// assert_eq!(quarter.to_string(), "1/4");
    /// # Ok::<(), collatz_invariant_sieve::SieveError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`SieveError::DivisionByZero`] if `den == 0`.
    pub fn from_i128(num: i128, den: i128) -> Result<Self, SieveError> {
        Self::new(BigInt::from(num), BigInt::from(den))
    }

    /// Creates an exact integer rational `n / 1`.
    pub fn from_bigint(num: BigInt) -> Self {
        Self {
            num,
            den: BigInt::from(1),
        }
    }

    /// Creates an exact integer rational `n / 1` from `i128`.
    pub fn from_int(num: i128) -> Self {
        Self::from_bigint(BigInt::from(num))
    }

    /// Returns the reduced numerator.
    pub fn num(&self) -> &BigInt {
        &self.num
    }

    /// Returns the reduced positive denominator.
    pub fn den(&self) -> &BigInt {
        &self.den
    }

    /// Returns `true` when the rational value is strictly zero.
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// Returns `true` when the rational value is non-negative (`>= 0`).
    pub fn is_nonneg(&self) -> bool {
        !self.num.is_negative()
    }

    /// Returns `true` when the rational value is strictly positive (`> 0`).
    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    /// Computes `self + rhs` in exact reduced form.
    ///
    /// # Errors
    ///
    /// Propagates [`SieveError::DivisionByZero`] only if an invariant-violating denominator occurs.
    pub fn checked_add(&self, rhs: &Self) -> Result<Self, SieveError> {
        Self::new(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    /// Computes `self + rhs`, preserving denominator positivity unconditionally.
    pub fn add(&self, rhs: &Self) -> Self {
        let num = &self.num * &rhs.den + &rhs.num * &self.den;
        let den = &self.den * &rhs.den;
        Self::normalise_positive_den(num, den)
    }

    /// Computes `self - rhs`, preserving denominator positivity unconditionally.
    pub fn sub(&self, rhs: &Self) -> Self {
        let num = &self.num * &rhs.den - &rhs.num * &self.den;
        let den = &self.den * &rhs.den;
        Self::normalise_positive_den(num, den)
    }

    /// Computes `self * rhs` in exact reduced form.
    pub fn mul(&self, rhs: &Self) -> Self {
        let num = &self.num * &rhs.num;
        let den = &self.den * &rhs.den;
        Self::normalise_positive_den(num, den)
    }

    /// Computes `self / rhs`, returning [`SieveError::DivisionByZero`] if `rhs == 0`.
    ///
    /// # Errors
    ///
    /// Returns [`SieveError::DivisionByZero`] if `rhs` equals zero.
    pub fn div(&self, rhs: &Self) -> Result<Self, SieveError> {
        if rhs.is_zero() {
            return Err(SieveError::DivisionByZero);
        }
        Self::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }

    /// Returns the absolute value `|self|`.
    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    /// Returns the negation `-self`.
    pub fn neg(&self) -> Self {
        Self {
            num: -(&self.num),
            den: self.den.clone(),
        }
    }

    /// Converts to `f64` solely for heuristic slope reporting (`L-Gate` quarantine).
    pub fn to_f64_approx(&self) -> f64 {
        use num_traits::ToPrimitive;
        let n = self.num.to_f64().unwrap_or(0.0);
        let d = self.den.to_f64().unwrap_or(1.0);
        if d == 0.0 { 0.0 } else { n / d }
    }

    fn normalise_positive_den(num: BigInt, den: BigInt) -> Self {
        if num.is_zero() {
            return Self {
                num: BigInt::from(0),
                den: BigInt::from(1),
            };
        }
        let g = num.abs().gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }
}

fn sha256_hex16(payload: &str) -> String {
    let digest = Sha256::digest(payload.as_bytes());
    digest
        .iter()
        .take(8)
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Computes a positive-scale-invariant exact SHA-256 signature (`16` hex characters) over rational residuals.
///
/// Clears denominators exactly using `lcm` and divides out the positive integer GCD so any positive
/// rational scaling `k * vals` (`k > 0`) hashes identically while preserving sign and zero levels.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::{ExactRat, projective_linear_signature};
///
/// let a = vec![ExactRat::from_int(0), ExactRat::from_i128(1, 2)?, ExactRat::from_int(-1)];
/// let b = vec![ExactRat::from_int(0), ExactRat::from_int(3), ExactRat::from_int(-6)];
/// assert_eq!(
///     projective_linear_signature("DemoDomain", &a),
///     projective_linear_signature("DemoDomain", &b)
/// );
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn projective_linear_signature(domain: &str, vals: &[ExactRat]) -> String {
    if vals.is_empty() {
        return sha256_hex16(&format!("{domain}|empty"));
    }
    let one = BigInt::from(1);
    let all_int = vals.iter().all(|r| r.den() == &one);
    if all_int {
        let ints: Vec<&BigInt> = vals.iter().map(ExactRat::num).collect();
        let g = ints
            .iter()
            .fold(BigInt::zero(), |acc, x| acc.gcd(&x.abs()));
        let reduced_str: String = if g.is_zero() {
            vec!["0"; ints.len()].join(",")
        } else if g == one {
            ints.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(",")
        } else {
            ints.iter()
                .map(|x| (*x / &g).to_string())
                .collect::<Vec<_>>()
                .join(",")
        };
        return sha256_hex16(&format!("{domain}|lin|{reduced_str}"));
    }

    let lcm_den = vals
        .iter()
        .fold(BigInt::from(1), |acc, r| acc.lcm(r.den()));
    let ints: Vec<BigInt> = vals
        .iter()
        .map(|r| {
            if r.den() == &lcm_den {
                r.num().clone()
            } else {
                r.num() * (&lcm_den / r.den())
            }
        })
        .collect();
    let g = ints
        .iter()
        .fold(BigInt::zero(), |acc, x| acc.gcd(&x.abs()));
    let reduced_str: String = ints
        .iter()
        .map(|x| {
            if g.is_zero() {
                "0".to_string()
            } else if g == one {
                x.to_string()
            } else {
                (x / &g).to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    sha256_hex16(&format!("{domain}|lin|{reduced_str}"))
}

/// Computes an exact shift- and positive-scale-invariant SHA-256 signature (`16` hex characters).
///
/// Subtracts `vals[0]` before calling [`projective_linear_signature()`], collapsing any positive affine
/// transformation `alpha * vals + beta` (`alpha > 0`) onto one representative.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::{ExactRat, projective_affine_signature};
///
/// let a = vec![ExactRat::from_int(1), ExactRat::from_int(3), ExactRat::from_int(7)];
/// let b = vec![ExactRat::from_int(12), ExactRat::from_int(16), ExactRat::from_int(24)];
/// assert_eq!(
///     projective_affine_signature("DemoDomain", &a),
///     projective_affine_signature("DemoDomain", &b)
/// );
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn projective_affine_signature(domain: &str, vals: &[ExactRat]) -> String {
    let Some(base) = vals.first() else {
        return sha256_hex16(&format!("{domain}|empty"));
    };
    let diffs: Vec<ExactRat> = vals.iter().map(|v| v.sub(base)).collect();
    projective_linear_signature(domain, &diffs)
}

/// Computes a tie-aware ordinal rank SHA-256 signature (`16` hex characters) over rational values.
///
/// Invariant under every strictly increasing monotone transformation over the rational probes.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::exact_rat::{ExactRat, monotone_rank_signature};
///
/// let a = vec![ExactRat::from_int(1), ExactRat::from_int(5), ExactRat::from_int(2), ExactRat::from_int(5)];
/// let b = vec![ExactRat::from_int(10), ExactRat::from_int(100), ExactRat::from_int(20), ExactRat::from_int(100)];
/// assert_eq!(
///     monotone_rank_signature("DemoDomain", &a),
///     monotone_rank_signature("DemoDomain", &b)
/// );
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
pub fn monotone_rank_signature(domain: &str, vals: &[ExactRat]) -> String {
    if vals.is_empty() {
        return sha256_hex16(&format!("{domain}|empty"));
    }
    let mut unique = vals.to_vec();
    unique.sort();
    unique.dedup();
    let ranks: String = vals
        .iter()
        .map(|v| unique.binary_search(v).unwrap_or(0).to_string())
        .collect::<Vec<_>>()
        .join(",");
    sha256_hex16(&format!("{domain}|rank|{ranks}"))
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigInt::from(1) {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ExactRat;
    use crate::SieveError;

    #[test]
    fn exact_rat_operations_match_algebra() -> Result<(), SieveError> {
        let a = ExactRat::from_i128(3, 4)?;
        let b = ExactRat::from_i128(-5, 6)?;
        assert_eq!(a.add(&b), ExactRat::from_i128(-1, 12)?);
        assert_eq!(a.sub(&b), ExactRat::from_i128(19, 12)?);
        assert_eq!(a.mul(&b), ExactRat::from_i128(-5, 8)?);
        assert_eq!(a.div(&b)?, ExactRat::from_i128(-9, 10)?);
        assert!(matches!(a.div(&ExactRat::from_int(0)), Err(SieveError::DivisionByZero)));
        Ok(())
    }
}
