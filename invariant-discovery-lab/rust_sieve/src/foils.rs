//! Exact `BigInt` 5-Foil Adversarial Oracle and Valid `3x + 1` Reference Corpus.
//!
//! Constructs genuine positive Collatz orbits (`3x + 1`), asynchronous `{11010, 110}`
//! trajectory windows, and exact integer/rational counterexamples across all five
//! falsification foils (`F1`–`F5`) using strictly loop-free functional folds.

use crate::SieveError;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::ops::ControlFlow;

/// Base-5 block (`11010`, `S = 5`, `A = 3`, `d = 23`) from `{11010, 110}^*`.
pub const BLOCK5_BASE: [u8; 5] = [1, 1, 0, 1, 0];
/// Base-3 tail block (`110`, `S = 3`, `A = 2`, `d = 5`) from `{11010, 110}^*`.
pub const TAIL3_BLOCK: [u8; 3] = [1, 1, 0];

/// Canonical verified selector for `wEvader37` (`N = 9`, `S = 37`, `A = 23`).
pub const S_EVADER37: [u8; 9] = [0, 0, 1, 0, 0, 1, 0, 1, 1];
/// Canonical verified selector for `wEvader65` (`N = 17`, `S = 65`, `A = 41`).
pub const S_EVADER65: [u8; 17] = [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1];
/// Canonical verified selector for `wSlope78` (`N = 20`, `S = 78`, `A = 49`).
pub const S_SLOPE78: [u8; 20] = [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1];
/// Canonical verified selector for `wHighQ65` (`N = 17`, `S = 65`, `A = 41`).
pub const S_HIGHQ65: [u8; 17] = [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1];

/// Exact algebraic summary of a binary shortcut Collatz word (`1` = `(3x + 1)/2`, `0` = `x/2`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WordStats {
    /// Shortcut bit vector (`0` or `1` per step).
    pub bits: Vec<u8>,
    /// Word length `S`.
    pub length: usize,
    /// Odd step count `A`.
    pub ones: usize,
    /// Exact Horner drift integer `C(w)`.
    pub drift: BigInt,
    /// Exact cycle denominator `2^S - 3^A`.
    pub denom: BigInt,
    /// Maximum cyclic run of consecutive `0` steps.
    pub max_zero_run: usize,
    /// Maximum cyclic run of consecutive `1` steps.
    pub max_one_run: usize,
    /// Number of cyclic bit transitions `w[i] != w[(i + 1) mod S]`.
    pub cyclic_transitions: usize,
    /// Exact Myhill discrepancy `Delta(w)`.
    pub myhill_delta: usize,
}

/// Verified genuine `3x + 1` reference word (`Valid`) or integer trajectory segment.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidCollatzCase {
    /// Descriptive label of the reference orbit or trajectory window.
    pub name: String,
    /// Starting positive integer `x0`.
    pub x0: BigInt,
    /// Terminal integer after executing `stats.bits`.
    pub x_end: BigInt,
    /// Word statistics along the trajectory prefix or block window.
    pub stats: WordStats,
}

/// Verified non-trivial cycle in an adversarial affine map (`F1`: `3x - 1`, `F2`: `5x + 1` or `3x + 5`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AffineCycleFoil {
    /// Foil tag (`F1_3x_minus_1`, `F2_5x_plus_1`, `F2_3x_plus_5`).
    pub foil_tag: String,
    /// Odd multiplier `a` (`3` or `5`).
    pub mul_a: u32,
    /// Signed additive offset `c` (`-1`, `+1`, or `+5`).
    pub add_c: i32,
    /// Cycle starting integer `x0`.
    pub x0: BigInt,
    /// Exact integer orbit values around one full period.
    pub states: Vec<BigInt>,
    /// Word statistics under `(a*x + c)/2` parity bits.
    pub stats: WordStats,
}

/// Asynchronous rational `Z_{(6)}` ghost evader (`F3`) on `{11010, 110}^*`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GhostEvaderFoil {
    /// Witness name (`wEvader37`, `wEvader65`, etc.).
    pub name: String,
    /// Block selector over `{0 -> 11010, 1 -> 110}`.
    pub selector: Vec<u8>,
    /// Expanded shortcut word statistics.
    pub stats: WordStats,
    /// Exact block-boundary quotients `Q_j = (5 * drift_j - 23 * D) / 48`.
    pub q_vals: Vec<BigInt>,
}

/// Precomputed Syracuse / odd-step probe features for fast Tier-2 (`F-Gate+`) evaluation.
#[derive(Clone, Debug)]
pub struct OddStepProbe {
    /// Source category (`tier2_dense_odd`, `F4_Mersenne_minus1`, `F4_alt_4k_minus1_div3`, etc.).
    pub label: String,
    /// Exact odd integer `n`.
    pub n: BigInt,
    /// Binary Hamming weight `s_2(n)`.
    pub s2_n: i64,
    /// Binary Hamming weight `s_2(n + 1)`.
    pub s2_np1: i64,
    /// Binary Hamming weight `s_2(3n + 1) = s_2(T_odd(n))`.
    pub s2_3np1: i64,
    /// Base-3 digit sum `s_3(n)`.
    pub s3_n: i64,
    /// Base-3 digit sum `s_3(T_odd(n))`.
    pub s3_t_odd: i64,
    /// Bit length of `n`.
    pub bl_n: i64,
    /// Bit length of `T_odd(n)`.
    pub bl_t_odd: i64,
    /// 2-adic valuation `v_2(n + 1)`.
    pub v2_np1: i64,
    /// 2-adic valuation `v_2(3n + 1)`.
    pub v2_3np1: i64,
    /// Exact binary `+1` carry deficit `carries_2(2n, n + 1) = s_2(n) + s_2(n + 1) - s_2(3n + 1)`.
    pub carries_step: i64,
}

/// Precomputed subcritical `{11010, 110}^N` slice metadata for `W2-A` / `W2-C` screening.
#[derive(Clone, Debug)]
pub struct SubcriticalSliceProbe {
    /// Count of `U = 11010` blocks.
    pub n0: usize,
    /// Count of `V = 110` blocks.
    pub n1: usize,
    /// Total selector block length `N = n0 + n1`.
    pub period_n: usize,
    /// Whether `gcd(n0, n1) = 1`.
    pub coprime: bool,
    /// Cycle denominator `D = 2^S - 3^A > 0`.
    pub denom: BigInt,
    /// Sorted upper bound `M_max = 2^(5*n0) * 3^(2*n1)`.
    pub m_max: BigInt,
    /// Odd primes `q in [5, 509]` dividing `denom`.
    pub small_prime_divisors: Vec<u64>,
}

/// Complete verified 5-Foil Adversarial Oracle alongside genuine `3x + 1` orbits.
#[derive(Clone, Debug)]
pub struct FiveFoilOracle {
    /// Genuine `3x + 1` trajectories and non-periodic integer block windows.
    pub valid_orbits: Vec<ValidCollatzCase>,
    /// Genuine `{11010, 110}^N` finite integer trajectory segments matching `F3` local structure.
    pub valid_async_windows: Vec<ValidCollatzCase>,
    /// Foil `F1`: genuine `3x - 1` cycles (`x0 = 17` first for fast short-circuit).
    pub f1_three_x_minus_one: Vec<AffineCycleFoil>,
    /// Foil `F2`: genuine `5x + 1` and `3x + 5` cycles.
    pub f2_generalised_cycles: Vec<AffineCycleFoil>,
    /// Foil `F3`: core asynchronous rational `Z_{(6)}` ghosts (`wEvader37`, `wEvader65`, ...).
    pub f3_ghosts: Vec<GhostEvaderFoil>,
    /// Tier-2 (`F-Gate+`) asynchronous slice-permutation ghost ensemble across `N <= 61`.
    pub tier2_async_ghosts: Vec<GhostEvaderFoil>,
    /// Foil `F4`: `Korec1994` Mersenne odd-run outliers (`2^k - 1` etc.).
    pub f4_korec_outliers: Vec<BigInt>,
    /// Foil `F5`: high-glide integers strictly exceeding `2^27`.
    pub f5_high_glide_ints: Vec<BigInt>,
    /// Precomputed Tier-2 (`F-Gate+`) dense odd integers + Mersenne/alternating Syracuse probes.
    pub tier2_odd_probes: Vec<OddStepProbe>,
    /// All odd primes `q in [5, 509]`.
    pub small_primes_509: Vec<u64>,
    /// Subcritical `{11010, 110}` slices in `1 <= n0, n1 <= 30`.
    pub subcritical_slices: Vec<SubcriticalSliceProbe>,
}

/// Raises `base` to exponent `exp` for `BigInt`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::bigint_pow;
/// use num_bigint::BigInt;
///
/// assert_eq!(bigint_pow(2, 10), BigInt::from(1024));
/// assert_eq!(bigint_pow(3, 5), BigInt::from(243));
/// ```
pub fn bigint_pow(base: u32, exp: usize) -> BigInt {
    BigInt::from(base).pow(exp as u32)
}

/// Counts exact base-2 set bits (`popcount_2(n)`) in a non-negative `BigInt`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::popcount2_bigint;
/// use num_bigint::BigInt;
///
/// assert_eq!(popcount2_bigint(&BigInt::from(27)), 4);
/// ```
pub fn popcount2_bigint(n: &BigInt) -> usize {
    if n <= &BigInt::zero() {
        return 0;
    }
    n.to_str_radix(2)
        .bytes()
        .filter(|&b| b == b'1')
        .count()
}

/// Counts exact non-zero ternary digits (`s_3(n)`) and weighted digit sum in base 3.
pub fn base3_digit_sum(n: &BigInt) -> usize {
    if n <= &BigInt::zero() {
        return 0;
    }
    n.to_str_radix(3)
        .bytes()
        .map(|b| usize::from(b - b'0'))
        .sum()
}

/// Computes `v_2(n)` for a non-zero integer `n`.
pub fn two_adic_val_bigint(n: &BigInt) -> usize {
    if n.is_zero() {
        return 0;
    }
    let s = n.to_str_radix(2);
    s.bytes().rev().take_while(|&b| b == b'0').count()
}

/// Left-rotates a slice by `r mod len` positions cleanly without mutation loops.
pub fn rotate_left_vec(seq: &[u8], shift: usize) -> Vec<u8> {
    if seq.is_empty() {
        return Vec::new();
    }
    let r = shift % seq.len();
    let mut out = Vec::with_capacity(seq.len());
    out.extend_from_slice(&seq[r..]);
    out.extend_from_slice(&seq[..r]);
    out
}

/// Expands a `{0 -> 11010, 1 -> 110}` selector into its full binary shortcut word.
pub fn expand_async_five_three(selector: &[u8]) -> Vec<u8> {
    selector
        .iter()
        .flat_map(|&b| {
            if b == 1 {
                TAIL3_BLOCK.iter().copied()
            } else {
                BLOCK5_BASE.iter().copied()
            }
        })
        .collect()
}

/// Computes exact `WordStats` (`S, A, drift, D, runs, Delta(w)`) for a shortcut binary word.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::compute_word_stats;
/// use num_bigint::BigInt;
///
/// let st = compute_word_stats(&[1, 1, 0, 1, 0]);
/// assert_eq!(st.length, 5);
/// assert_eq!(st.ones, 3);
/// assert_eq!(st.drift, BigInt::from(23));
/// assert_eq!(st.denom, BigInt::from(5));
/// ```
pub fn compute_word_stats(bits: &[u8]) -> WordStats {
    let n = bits.len();
    let (length, ones, drift) = bits.iter().fold(
        (0usize, 0usize, BigInt::zero()),
        |(len_acc, ones_acc, drift_acc), &bit| {
            if bit == 1 {
                (
                    len_acc + 1,
                    ones_acc + 1,
                    BigInt::from(3) * drift_acc + (BigInt::one() << len_acc),
                )
            } else {
                (len_acc + 1, ones_acc, drift_acc)
            }
        },
    );
    let denom = (BigInt::one() << length) - bigint_pow(3, ones);

    if n == 0 {
        return WordStats {
            bits: Vec::new(),
            length: 0,
            ones: 0,
            drift,
            denom,
            max_zero_run: 0,
            max_one_run: 0,
            cyclic_transitions: 0,
            myhill_delta: 0,
        };
    }

    let cyclic_transitions = (0..n)
        .filter(|&i| bits[i] != bits[(i + 1) % n])
        .count();

    let (max_zero_run, max_one_run) = max_cyclic_runs(bits, ones);
    let myhill_delta = compute_myhill_delta(bits);

    WordStats {
        bits: bits.to_vec(),
        length,
        ones,
        drift,
        denom,
        max_zero_run,
        max_one_run,
        cyclic_transitions,
        myhill_delta,
    }
}

fn max_cyclic_runs(bits: &[u8], ones: usize) -> (usize, usize) {
    let n = bits.len();
    if ones == 0 {
        return (n, 0);
    }
    if ones == n {
        return (0, n);
    }
    let doubled: Vec<u8> = bits.iter().chain(bits.iter()).copied().collect();
    let (_, max_z, _, max_o) = doubled.iter().fold(
        (0usize, 0usize, 0usize, 0usize),
        |(cur_z, best_z, cur_o, best_o), &b| {
            if b == 0 {
                let nz = cur_z + 1;
                (nz, best_z.max(nz), 0, best_o)
            } else {
                let no = cur_o + 1;
                (0, best_z, no, best_o.max(no))
            }
        },
    );
    (max_z.min(n), max_o.min(n))
}

fn compute_myhill_delta(bits: &[u8]) -> usize {
    let n = bits.len();
    if n == 0 {
        return 0;
    }
    let prefix: Vec<usize> = std::iter::once(0usize)
        .chain(bits.iter().chain(bits.iter()).scan(0usize, |acc, &b| {
            *acc += usize::from(b == 1);
            Some(*acc)
        }))
        .collect();

    (1..=n)
        .map(|k| {
            let (min_w, max_w) = (0..n).fold((n, 0usize), |(lo, hi), r| {
                let w = prefix[r + k] - prefix[r];
                (lo.min(w), hi.max(w))
            });
            max_w - min_w
        })
        .max()
        .unwrap_or(0)
}

/// Computes `Q_U(sel) = (5 * drift - 23 * D) / 48` for `{11010, 110}^*`.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if exact divisibility by `48` fails.
pub fn async_sel_poly_five_three(selector: &[u8]) -> Result<BigInt, SieveError> {
    let w = expand_async_five_three(selector);
    let st = compute_word_stats(&w);
    let num = BigInt::from(5) * st.drift - BigInt::from(23) * st.denom;
    let forty_eight = BigInt::from(48);
    if !(num.clone() % &forty_eight).is_zero() {
        return Err(SieveError::InvalidParameter(
            "48 did not divide 5*drift - 23*D".to_string(),
        ));
    }
    Ok(num / forty_eight)
}

/// Traces `steps` shortcut Collatz steps `(3x + 1)/2` or `x/2` from `x0` without loops.
pub fn trace_collatz_prefix(x0: &BigInt, steps: usize) -> ValidCollatzCase {
    let (x_end, bits) = (0..steps).fold(
        (x0.clone(), Vec::with_capacity(steps)),
        |(cur, mut acc), _| {
            let is_odd = !(cur.clone() % BigInt::from(2)).is_zero();
            let nxt = if is_odd {
                (BigInt::from(3) * &cur + BigInt::one()) >> 1
            } else {
                cur >> 1
            };
            acc.push(u8::from(is_odd));
            (nxt, acc)
        },
    );
    let stats = compute_word_stats(&bits);
    ValidCollatzCase {
        name: format!("collatz_x0_{x0}_S_{steps}"),
        x0: x0.clone(),
        x_end,
        stats,
    }
}

/// Constructs an exact positive integer trajectory executing a target word `w`.
pub fn construct_valid_window(name: &str, w: &[u8]) -> Result<ValidCollatzCase, SieveError> {
    let st = compute_word_stats(w);
    let modulus = BigInt::one() << st.length;
    let a_pow = bigint_pow(3, st.ones);
    let x0_res = mod_inverse_odd(&a_pow, &modulus)
        .map(|inv| ((-&st.drift * inv) % &modulus + &modulus) % &modulus)?;
    let x0 = if x0_res.is_zero() { modulus } else { x0_res };
    let x_end = (0..st.length).try_fold(x0.clone(), |cur, idx| {
        let bit = w[idx];
        let is_odd = !(cur.clone() % BigInt::from(2)).is_zero();
        if u8::from(is_odd) != bit {
            return Err(SieveError::InvalidParameter(
                "constructed residue parity mismatch".to_string(),
            ));
        }
        Ok(if bit == 1 {
            (BigInt::from(3) * cur + BigInt::one()) >> 1
        } else {
            cur >> 1
        })
    })?;
    Ok(ValidCollatzCase {
        name: name.to_string(),
        x0,
        x_end,
        stats: st,
    })
}

fn mod_inverse_odd(a: &BigInt, m: &BigInt) -> Result<BigInt, SieveError> {
    let egcd = a.extended_gcd(m);
    if egcd.gcd != BigInt::one() {
        return Err(SieveError::InvalidParameter(
            "modulus is not coprime to 3^A".to_string(),
        ));
    }
    Ok(((egcd.x % m) + m) % m)
}

/// Traces an exact integer cycle for `(mul_a * x + add_c) / 2` shortcut dynamics.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `x0` does not return to `x0` within `256` steps.
pub fn verify_affine_cycle(
    foil_tag: &str,
    mul_a: u32,
    add_c: i32,
    x0: i128,
) -> Result<AffineCycleFoil, SieveError> {
    let start = BigInt::from(x0);
    let flow = (0..256usize).try_fold(
        (start.clone(), Vec::<BigInt>::new(), Vec::<u8>::new()),
        |(cur, mut states, mut bits), step| {
            let is_odd = !(cur.clone() % BigInt::from(2)).is_zero();
            let bit = u8::from(is_odd);
            states.push(cur.clone());
            bits.push(bit);
            let nxt = if is_odd {
                (BigInt::from(mul_a) * &cur + BigInt::from(add_c)) >> 1
            } else {
                cur >> 1
            };
            if step > 0 && nxt == start {
                ControlFlow::Break((states, bits))
            } else {
                ControlFlow::Continue((nxt, states, bits))
            }
        },
    );

    match flow {
        ControlFlow::Break((states, bits)) => Ok(AffineCycleFoil {
            foil_tag: foil_tag.to_string(),
            mul_a,
            add_c,
            x0: start,
            states,
            stats: compute_word_stats(&bits),
        }),
        ControlFlow::Continue(_) => Err(SieveError::InvalidParameter(format!(
            "cycle trace exceeded 256 steps for {mul_a}x + {add_c} at x0 = {x0}"
        ))),
    }
}

/// Builds an asynchronous `F3` ghost descriptor from a `{11010, 110}` selector.
///
/// Uses the exact step transition (`32 * Q_{j+1} = 27 * Q_j` on `0`,
/// `8 * Q_{j+1} = 9 * Q_j + D` on `1`) from verified initial `Q_0` for `O(N)` speed.
///
/// # Errors
///
/// Returns [`SieveError::InvalidParameter`] if `Q_j` divisibility fails or `D | drift`.
pub fn build_ghost_foil(name: &str, selector: &[u8]) -> Result<GhostEvaderFoil, SieveError> {
    if selector.is_empty() {
        return Err(SieveError::InvalidParameter("empty ghost selector".to_string()));
    }
    let w = expand_async_five_three(selector);
    let stats = compute_word_stats(&w);
    if !stats.denom.is_zero() && (stats.drift.clone() % &stats.denom).is_zero() {
        return Err(SieveError::InvalidParameter(format!(
            "ghost {name} unexpectedly divided D"
        )));
    }
    let q0 = async_sel_poly_five_three(selector)?;
    let thirty_two = BigInt::from(32);
    let twenty_seven = BigInt::from(27);
    let eight = BigInt::from(8);
    let nine = BigInt::from(9);

    let q_vals = (0..(selector.len() - 1))
        .try_fold(vec![q0], |mut acc, j| {
            let cur = acc.last().ok_or_else(|| {
                SieveError::InvalidParameter("missing initial Q_0".to_string())
            })?;
            let nxt = if selector[j] == 0 {
                let num = &twenty_seven * cur;
                if !(&num % &thirty_two).is_zero() {
                    return Err(SieveError::InvalidParameter(
                        "32 did not divide 27*Q_j along U step".to_string(),
                    ));
                }
                num / &thirty_two
            } else {
                let num = &nine * cur + &stats.denom;
                if !(&num % &eight).is_zero() {
                    return Err(SieveError::InvalidParameter(
                        "8 did not divide 9*Q_j + D along V step".to_string(),
                    ));
                }
                num / &eight
            };
            acc.push(nxt);
            Ok(acc)
        })?;

    Ok(GhostEvaderFoil {
        name: name.to_string(),
        selector: selector.to_vec(),
        stats,
        q_vals,
    })
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let x1 = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let x2 = (x1 ^ (x1 >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x2 ^ (x2 >> 31)
}

fn deterministic_perm_selector(n0: usize, n1: usize, seed: u64) -> Vec<u8> {
    let n = n0 + n1;
    let mut indexed: Vec<(u64, usize, u8)> = (0..n)
        .map(|i| {
            let b = u8::from(i >= n0);
            let h = splitmix64(seed ^ ((i as u64).wrapping_mul(0xd6e8_feb8_6659_fd93)));
            (h, i, b)
        })
        .collect();
    indexed.sort_unstable_by_key(|&(h, i, _)| (h, i));
    indexed.into_iter().map(|(_, _, b)| b).collect()
}

pub(crate) fn build_odd_step_probe(label: &str, n: BigInt) -> OddStepProbe {
    let s2_n = popcount2_bigint(&n) as i64;
    let np1 = &n + BigInt::one();
    let s2_np1 = popcount2_bigint(&np1) as i64;
    let three_np1 = BigInt::from(3) * &n + BigInt::one();
    let s2_3np1 = popcount2_bigint(&three_np1) as i64;
    let v2_np1 = two_adic_val_bigint(&np1) as i64;
    let v2_3np1 = two_adic_val_bigint(&three_np1) as i64;
    let t_odd = &three_np1 >> (v2_3np1 as usize);
    let s3_n = base3_digit_sum(&n) as i64;
    let s3_t_odd = base3_digit_sum(&t_odd) as i64;
    let bl_n = n.bits() as i64;
    let bl_t_odd = t_odd.bits() as i64;
    let carries_step = s2_n + s2_np1 - s2_3np1;
    OddStepProbe {
        label: label.to_string(),
        n,
        s2_n,
        s2_np1,
        s2_3np1,
        s3_n,
        s3_t_odd,
        bl_n,
        bl_t_odd,
        v2_np1,
        v2_3np1,
        carries_step,
    }
}

fn is_prime_u64(n: u64) -> bool {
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

fn gcd_usize(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd_usize(b, a % b) }
}

/// Builds the complete verified 5-Foil Adversarial Oracle alongside genuine `3x + 1` references
/// and precomputed Tier-2 (`F-Gate+`) dense odd/asynchronous permutation tables.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::foils::build_five_foil_oracle;
///
/// let oracle = build_five_foil_oracle()?;
/// assert!(!oracle.f1_three_x_minus_one.is_empty());
/// assert!(!oracle.f3_ghosts.is_empty());
/// assert!(oracle.tier2_odd_probes.len() >= 2_500);
/// # Ok::<(), collatz_invariant_sieve::SieveError>(())
/// ```
///
/// # Errors
///
/// Propagates [`SieveError`] if any oracle cycle trace or ghost construction fails validation.
pub fn build_five_foil_oracle() -> Result<FiveFoilOracle, SieveError> {
    let valid_starts: [(i128, usize); 10] = [
        (3, 5),
        (7, 11),
        (9, 13),
        (15, 12),
        (27, 41),
        (27, 70),
        (31, 65),
        (97, 78),
        (871, 115),
        (6171, 150),
    ];
    let valid_orbits: Vec<ValidCollatzCase> = valid_starts
        .iter()
        .map(|&(x0, steps)| trace_collatz_prefix(&BigInt::from(x0), steps))
        .collect();

    let valid_async_windows = vec![
        construct_valid_window("valid_win_evader37", &expand_async_five_three(&S_EVADER37))?,
        construct_valid_window("valid_win_evader65", &expand_async_five_three(&S_EVADER65))?,
        construct_valid_window("valid_win_slope78", &expand_async_five_three(&S_SLOPE78))?,
        construct_valid_window("valid_win_highq65", &expand_async_five_three(&S_HIGHQ65))?,
    ];

    // Ordered by empirical F1 lethality (x0 = 17 highest)
    let f1_three_x_minus_one = vec![
        verify_affine_cycle("F1_3x_minus_1", 3, -1, 17)?,
        verify_affine_cycle("F1_3x_minus_1", 3, -1, 5)?,
        verify_affine_cycle("F1_3x_minus_1", 3, -1, 1)?,
    ];

    let f2_generalised_cycles = vec![
        verify_affine_cycle("F2_5x_plus_1", 5, 1, 1)?,
        verify_affine_cycle("F2_5x_plus_1", 5, 1, 13)?,
        verify_affine_cycle("F2_5x_plus_1", 5, 1, 17)?,
        verify_affine_cycle("F2_3x_plus_5", 3, 5, 1)?,
        verify_affine_cycle("F2_3x_plus_5", 3, 5, 5)?,
        verify_affine_cycle("F2_3x_plus_5", 3, 5, 19)?,
        verify_affine_cycle("F2_3x_plus_5", 3, 5, 23)?,
        verify_affine_cycle("F2_3x_plus_5", 3, 5, 187)?,
    ];

    let sel_29_alt: Vec<u8> = (0..29usize).map(|i| u8::from(i % 2 == 1 || i == 28)).collect();
    let f3_ghosts = vec![
        build_ghost_foil("wEvader37", &S_EVADER37)?,
        build_ghost_foil("wEvader65", &S_EVADER65)?,
        build_ghost_foil("wSlope78", &S_SLOPE78)?,
        build_ghost_foil("wHighQ65", &S_HIGHQ65)?,
        build_ghost_foil("wCoprimeAsync115", &sel_29_alt)?,
    ];

    let slices_n61: [(usize, usize, usize); 7] = [
        (5, 4, 16),
        (5, 7, 24),
        (7, 10, 24),
        (12, 17, 24),
        (16, 23, 24),
        (25, 36, 96),
        (52, 75, 16),
    ];
    let mut tier2_async_ghosts: Vec<GhostEvaderFoil> = slices_n61
        .into_iter()
        .flat_map(|(n0, n1, seeds)| {
            let n = n0 + n1;
            let base: Vec<u8> = std::iter::repeat_n(0u8, n0)
                .chain(std::iter::repeat_n(1u8, n1))
                .collect();
            let sturmian: Vec<u8> = (0..n)
                .map(|i| u8::from(((i + 1) * n1) % n < n1))
                .collect();
            let perm_iter = (0..seeds).map(move |s| {
                let sel = deterministic_perm_selector(
                    n0,
                    n1,
                    0x2026_1203u64
                        .wrapping_add((n0 as u64) << 16)
                        .wrapping_add((n1 as u64) << 8)
                        .wrapping_add(s as u64),
                );
                (format!("t2_slice_{n0}_{n1}_s{s}"), sel)
            });
            std::iter::once((format!("t2_slice_{n0}_{n1}_sorted"), base))
                .chain(std::iter::once((format!("t2_slice_{n0}_{n1}_sturmian"), sturmian)))
                .chain(perm_iter)
        })
        .filter_map(|(name, sel)| build_ghost_foil(&name, &sel).ok())
        .collect();
    // Place larger near-critical slice N=61..12 ghosts with strongest stencil discrimination first after core
    tier2_async_ghosts.reverse();

    let f4_korec_outliers = vec![
        (BigInt::one() << 8) - BigInt::one(),
        (BigInt::one() << 12) - BigInt::one(),
        (BigInt::one() << 16) - BigInt::one(),
        (BigInt::one() << 24) - BigInt::one(),
        (BigInt::one() << 30) - BigInt::one(),
        (BigInt::one() << 32) - BigInt::one(),
        BigInt::from(3) * (BigInt::one() << 28) - BigInt::one(),
    ];

    let f5_high_glide_ints = vec![
        (BigInt::one() << 27) + BigInt::one(),
        (BigInt::one() << 28) - BigInt::one(),
        BigInt::from(670_617_279i128),
        BigInt::from(9_780_657_630i128),
    ];

    let dense_odds = (3u64..=4999)
        .step_by(2)
        .map(|n| build_odd_step_probe("tier2_dense_odd", BigInt::from(n)));
    let mersenne_m1 = (4usize..=45).map(|k| {
        build_odd_step_probe("F4_Mersenne_minus1", (BigInt::one() << k) - BigInt::one())
    });
    let fermat_p1 = (4usize..=45)
        .map(|k| build_odd_step_probe("F4_2pow_plus1", (BigInt::one() << k) + BigInt::one()));
    let alt_4k_m1_div3 = (2usize..=24).map(|k| {
        let v = ((BigInt::one() << (2 * k)) - BigInt::one()) / BigInt::from(3);
        build_odd_step_probe("F4_alt_4k_minus1_div3", v)
    });
    let sparse_bit_spaced = (1usize..=16).flat_map(|k| {
        let tail_sum = (2usize..=(k + 1)).fold(BigInt::zero(), |acc, j| acc + (BigInt::one() << (4 * j)));
        [
            build_odd_step_probe("F4_sparse_bit_spaced_1", &tail_sum + BigInt::one()),
            build_odd_step_probe("F4_sparse_bit_spaced_3", &tail_sum + BigInt::from(3)),
        ]
    });
    let high_glides = f5_high_glide_ints
        .iter()
        .filter(|n| (*n % BigInt::from(2)) == BigInt::one())
        .map(|n| build_odd_step_probe("F5_high_glide", n.clone()));

    let tier2_odd_probes: Vec<OddStepProbe> = dense_odds
        .chain(mersenne_m1)
        .chain(fermat_p1)
        .chain(alt_4k_m1_div3)
        .chain(sparse_bit_spaced)
        .chain(high_glides)
        .collect();

    let small_primes_509: Vec<u64> = (5u64..=509).filter(|&p| is_prime_u64(p)).collect();

    let subcritical_slices: Vec<SubcriticalSliceProbe> = (1usize..=30)
        .flat_map(|n0| {
            let primes_ref = &small_primes_509;
            (1usize..=30).filter_map(move |n1| {
                let len_s = 5 * n0 + 3 * n1;
                let ones_a = 3 * n0 + 2 * n1;
                let denom = (BigInt::one() << len_s) - bigint_pow(3, ones_a);
                if denom <= BigInt::zero() {
                    return None;
                }
                let m_max = (BigInt::one() << (5 * n0)) * bigint_pow(3, 2 * n1);
                let small_prime_divisors: Vec<u64> = primes_ref
                    .iter()
                    .copied()
                    .filter(|&p| (&denom % BigInt::from(p)).is_zero())
                    .collect();
                Some(SubcriticalSliceProbe {
                    n0,
                    n1,
                    period_n: n0 + n1,
                    coprime: gcd_usize(n0, n1) == 1,
                    denom,
                    m_max,
                    small_prime_divisors,
                })
            })
        })
        .collect();

    Ok(FiveFoilOracle {
        valid_orbits,
        valid_async_windows,
        f1_three_x_minus_one,
        f2_generalised_cycles,
        f3_ghosts,
        tier2_async_ghosts,
        f4_korec_outliers,
        f5_high_glide_ints,
        tier2_odd_probes,
        small_primes_509,
        subcritical_slices,
    })
}
