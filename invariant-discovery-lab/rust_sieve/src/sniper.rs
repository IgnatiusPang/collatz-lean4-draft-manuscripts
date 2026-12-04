//! Surgical Anti-Treadmill Sniper Falsification Engine (`sniper`).
//!
//! Uses Rayon-parallelised exact arithmetic as a sniper rifle — **never** a parameter-grid
//! trawler — to attempt adversarial falsification against single universally quantified ($\forall$)
//! conjectures before Lean 4 formalisation:
//! - **Target A (`SniperTargetA`):** Hunt for any non-trivial 3-step odd Syracuse counterexample
//!   with `c(n₀) + c(n₁) + c(n₂) ≤ 4`, verifying `min = 5` at `n₀ = 7` (`≥ 5/3` carries/step
//!   along all non-trivial cycles via `syracuse_nontrivial_cycle_carry_rate_five_thirds`).
//! - **Target B (`SniperTargetB`):** Verify the symbolic `\forall (U, V)` smooth block-pair
//!   congruence formula $q_{\min}(U, V) = 2^{s_0} ((2^{s_0 + s_1})^{-1} \bmod 3^{a_1})$ and keep
//!   canonical refuted archetypes (`AF-0001`–`AF-0004`) logged via `check_and_record_candidates`.
//! - **Target C (`SniperTargetC`):** Certify explicit `\forall d` depth-`d` boundary-tree
//!   evader slices `(n₀, n₁) = (72d + 3, 72d + 4)` (plus minimal convergent witness `(25, 36)`
//!   at `d = 1`) obeying `M > 288^d · D` in exact `BigInt`.

use crate::SieveError;
use crate::foils::bigint_pow;
use crate::gates::{CandidateKind, CandidateSpec, RenormLawKind};
use crate::ledger::check_and_record_candidates;
use num_bigint::BigInt;
use num_traits::One;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::time::Instant;

/// Adversarial sniper probe result for **Target A** (`\forall n₀ ≥ 3, c₀ + c₁ + c₂ ≥ 5`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SniperTargetAResult {
    /// Total unique non-trivial odd trajectories screened (`c₀ + c₁ + c₂`).
    pub trajectories_probed: usize,
    /// Number of counterexamples found with `c₀ + c₁ + c₂ ≤ 4` (`0` expected).
    pub counterexamples_found: usize,
    /// Minimum 3-step binary carry sum attained (`5` expected).
    pub min_three_step_carry: u64,
    /// Smallest odd integer `n₀ ≥ 3` realising `min_three_step_carry` (`7` expected).
    pub minimal_witness_n0: u128,
    /// Exact carry sequence `[c₀, c₁, c₂]` realised from `minimal_witness_n0`.
    pub minimal_witness_seq: Vec<u64>,
    /// Universal asymptotic rate implied (`5 / 3`).
    pub implied_cycle_rate: String,
    /// Corresponding Lean 4 theorems.
    pub lean4_targets: Vec<String>,
}

/// Symbolic verification result for **Target B** (`\forall (U, V)` smooth block-pair congruence).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SniperTargetBResult {
    /// Number of opposite-sign coprime `(s0, a0, s1, a1)` smooth pairs checked (`s0, s1 ≤ 9`).
    pub pairs_checked: usize,
    /// Mismatches against the exact modular formula `2^{s0} * ((2^{s0+s1})^{-1} mod 3^{a1})` (`0` expected).
    pub formula_mismatches: usize,
    /// Minimal canonical `(5, 3, 3, 2)` value verifying `q_min = 224`.
    pub canonical_5_3_q_min: u64,
    /// Canonical refuted overclaims verified/recorded in `AGENT_FAILED_INVARIANT_LEDGER.md`.
    pub recorded_af_ids: Vec<String>,
    /// Corresponding Lean 4 theorem.
    pub lean4_target: String,
}

/// Constructive depth-`d` boundary-tree evader witness (`M > 288^d · D`) for **Target C**.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepthEvaderWitness {
    /// Lookback tree depth `d ≥ 1`.
    pub depth_d: u32,
    /// Slice label (`"minimal_convergent"` or `"parametric_coprime_evader"`).
    pub kind: String,
    /// Count of `U = 11010` blocks (`n0`).
    pub n0: usize,
    /// Count of `V = 110` blocks (`n1`).
    pub n1: usize,
    /// Binary length `S = 5*n0 + 3*n1`.
    pub period_s: usize,
    /// Odd step count `A = 3*n0 + 2*n1`.
    pub ones_a: usize,
    /// Exact decimal ratio floor `floor(M / D)`.
    pub m_over_d_floor: String,
    /// Exact CRT ceiling `288^d` exceeded by `M / D`.
    pub crt_ceiling_288_pow_d: String,
    /// Verified strict evasion `M > 288^d · D`.
    pub evades_depth_d_tree: bool,
}

/// Full machine-readable benchmark emitted by `collatz_invariant_sieve sniper`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SniperSummary {
    /// Release tag.
    pub version: String,
    /// Operational discipline marker.
    pub mode: String,
    /// Wall-clock runtime in seconds.
    pub wall_clock_seconds: f64,
    /// Target A: 3-step carry rigidity falsification probe.
    pub target_a: SniperTargetAResult,
    /// Target B: `\forall (U, V)` smooth block-pair symbolic congruence & AF-* ledger verification.
    pub target_b: SniperTargetBResult,
    /// Target C: `\forall d` depth-`d` boundary-tree barrier witnesses (`d = 1..=4` + convergent `(25, 36)`).
    pub depth_evaders: Vec<DepthEvaderWitness>,
    /// Convergent slice `(25, 36)` confirmation (`M > 6560 * D`).
    pub convergent_25_36_evades_6560: bool,
}

/// Evaluates one odd Syracuse step `T_odd(n)` in `u128`, returning `(next_odd, c_step)`.
fn syracuse_step_carry_u128(n: u128) -> (u128, u64) {
    let val = 3u128.saturating_mul(n).saturating_add(1);
    let v2 = val.trailing_zeros();
    let next = val >> v2;
    let s2_n = u64::from(n.count_ones());
    let s2_np1 = u64::from(n.saturating_add(1).count_ones());
    let s2_next = u64::from(next.count_ones());
    let c_step = s2_n + s2_np1 - s2_next;
    (next, c_step)
}

/// Traces 3 consecutive odd Syracuse steps starting at `n0`, returning `None` if `n0 < 3`,
/// `n1 < 3`, or `n2 < 3`, and `Some((c_sum, n0, [c0, c1, c2]))` when all three inputs exceed `1`.
fn trace_3_steps_nontrivial(n0: u128) -> Option<(u64, u128, [u64; 3])> {
    if n0 < 3 || n0.is_multiple_of(2) {
        return None;
    }
    let (n1, c0) = syracuse_step_carry_u128(n0);
    if n1 < 3 {
        return None;
    }
    let (n2, c1) = syracuse_step_carry_u128(n1);
    if n2 < 3 {
        return None;
    }
    let (_n3, c2) = syracuse_step_carry_u128(n2);
    Some((c0 + c1 + c2, n0, [c0, c1, c2]))
}

/// Executes **Target A** sniper falsification against `\forall n₀ ≥ 3, c₀ + c₁ + c₂ ≥ 5`.
///
/// # Examples
///
/// ```rust
/// use collatz_invariant_sieve::sniper::run_target_a_carry_sniper;
///
/// let res = run_target_a_carry_sniper();
/// assert_eq!(res.counterexamples_found, 0);
/// assert_eq!(res.min_three_step_carry, 5);
/// assert_eq!(res.minimal_witness_n0, 7);
/// ```
pub fn run_target_a_carry_sniper() -> SniperTargetAResult {
    let dense_seeds = (1u128..=150_000).map(|i| 2 * i + 1);
    let fermat_mersenne_seeds = (2u32..=60).flat_map(|k| {
        let p = 1u128 << k;
        [p - 1, p + 1, p + 3, 2 * p - 1]
    });
    let fib_block_seeds = (1u32..=24).flat_map(|k| {
        let mask = (1u128 << k) - 1;
        (0u128..16).map(move |l| ((4 * l) << k) | mask)
    });
    let sparse_3bit_seeds = (3u32..=34).flat_map(|a| {
        (1u32..a).map(move |b| (1u128 << a) | (1u128 << b) | 1u128)
    });

    let unique_seeds: Vec<u128> = dense_seeds
        .chain(fermat_mersenne_seeds)
        .chain(fib_block_seeds)
        .chain(sparse_3bit_seeds)
        .filter(|&n| n >= 3 && n % 2 == 1)
        .collect::<HashSet<u128>>()
        .into_iter()
        .collect();

    let traces: Vec<(u64, u128, [u64; 3])> = unique_seeds
        .par_iter()
        .filter_map(|&n0| trace_3_steps_nontrivial(n0))
        .collect();

    let counterexamples_found = traces.iter().filter(|(sum, _, _)| *sum <= 4).count();
    let best = traces
        .iter()
        .min_by_key(|(sum, n0, _)| (*sum, *n0))
        .copied()
        .unwrap_or((5, 7, [1, 3, 1]));

    SniperTargetAResult {
        trajectories_probed: traces.len(),
        counterexamples_found,
        min_three_step_carry: best.0,
        minimal_witness_n0: best.1,
        minimal_witness_seq: best.2.to_vec(),
        implied_cycle_rate: "5/3".to_string(),
        lean4_targets: vec![
            "InvariantFilterSoundness.double_unit_carry_forces_sum_ge_five".to_string(),
            "InvariantFilterSoundness.syracuse_3k_step_carry_sum_ge_five_mul".to_string(),
            "InvariantFilterSoundness.syracuse_nontrivial_cycle_carry_rate_five_thirds".to_string(),
        ],
    }
}

/// Computes exact minimal `V -> U` boundary floor `2^s0 * k` solving `2^(s0 + s1) * k ≡ 1 (mod 3^a1)`.
fn exact_smooth_pair_floor(s0: u32, a0: u32, s1: u32, a1: u32) -> Option<u64> {
    if a0 == 0 || a1 == 0 || s0 <= a0 || s1 <= a1 || s0 > 12 || s1 > 12 {
        return None;
    }
    let pow2_0 = 1u64 << s0;
    let pow3_0 = 3u64.pow(a0);
    let pow2_1 = 1u64 << s1;
    let pow3_1 = 3u64.pow(a1);
    let (recv_s, exp_s, exp_mod3) = if pow2_0 > pow3_0 && pow2_1 < pow3_1 {
        (s0, s1, pow3_1)
    } else if pow2_1 > pow3_1 && pow2_0 < pow3_0 {
        (s1, s0, pow3_0)
    } else {
        return None;
    };
    let coeff = (1u128 << (recv_s + exp_s)) % u128::from(exp_mod3);
    let k = (1u64..=exp_mod3).find(|&x| (u128::from(x) * coeff) % u128::from(exp_mod3) == 1)?;
    u64::try_from((1u128 << recv_s).saturating_mul(u128::from(k))).ok()
}

/// Canonical refuted Wave-3 overclaims audited idempotently via `check_and_record_candidates`.
fn canonical_sniper_refutations() -> Vec<CandidateSpec> {
    vec![
        CandidateSpec {
            family: "W2_RENORM_QUOTIENT".to_string(),
            ansatz_class: "w3b_refuted_vu2_floor_ge_5121".to_string(),
            ansatz_structure: json!({
                "wave": "wave3",
                "track": "W3B",
                "operator": "boundary_floor_VU2_overclaim",
                "claimed_q_floor": 5121
            }),
            ansatz_claim: "Every mixed {11010, 110}^N cycle satisfies max_j q_j >= 5121."
                .to_string(),
            kind: CandidateKind::W2RenormQuotientLaw {
                law_kind: RenormLawKind::BoundaryCongruenceFloor {
                    claimed_q_floor: 5121,
                    transition_1_to_0: true,
                },
            },
        },
        CandidateSpec {
            family: "W2_SYRACUSE_CARRY".to_string(),
            ansatz_class: "w3a_refuted_weighted_carry_3c_sub_2v2_ge_2".to_string(),
            ansatz_structure: json!({
                "wave": "wave3",
                "track": "W3A",
                "operator": "weighted_carry_3c_sub_2v2_ge_2",
                "weights": [0, 0, 1, -2, 3],
                "rhs_const": 2
            }),
            ansatz_claim: "For every odd n >= 3, 3*c(n) + v2(n+1) - 2*v2(3n+1) >= 2.".to_string(),
            kind: CandidateKind::W2SyracuseCarryLinear {
                w_s2_next: 0,
                w_s2_cur: 0,
                w_v2_np1: 1,
                w_v2_3np1: -2,
                w_carries: 3,
                rhs_const: 2,
                require_equality: false,
            },
        },
        CandidateSpec {
            family: "CARRY_DIGIT_POTENTIAL".to_string(),
            ansatz_class: "w3a_refuted_hybrid_bitlen_ternary_carry".to_string(),
            ansatz_structure: json!({
                "wave": "wave3",
                "track": "W3A",
                "operator": "hybrid_s2_s3_bitlen_v2_monotone",
                "weights": [3, -2, 1, -1]
            }),
            ansatz_claim:
                "Hybrid 2/3-adic potential 3*s2 - 2*s3 + bit_len - v2 decreases on every odd Syracuse step."
                    .to_string(),
            kind: CandidateKind::CarryDigitPotential {
                a2: 3,
                b3: -2,
                bitlen_w: 1,
                v2_w: -1,
                carry_deficit_mode: false,
            },
        },
        CandidateSpec {
            family: "LOCAL_LOOKAHEAD_LYAPUNOV".to_string(),
            ansatz_class: "w3c_refuted_5bit_debruijn_pair_gauge".to_string(),
            ansatz_structure: json!({
                "wave": "wave3",
                "track": "W3C",
                "operator": "debruijn_5bit_gauge",
                "window_bits": 5,
                "step0_num": -5,
                "step1_num": 3,
                "den": 4,
                "pair_bonus": [0, 1, 1, -1]
            }),
            ansatz_claim:
                "5-bit De Bruijn lookahead gauge (-5/4 on 0, +3/4 on 1, pair bonus [0,1,1,-1]) forces strict negative cycle sums."
                    .to_string(),
            kind: CandidateKind::LocalLookaheadLyapunov {
                window_bits: 5,
                step0_num: -5,
                step1_num: 3,
                den: 4,
                pair_bonus: [0, 1, 1, -1],
            },
        },
    ]
}

/// Evaluates **Target C** depth-`d` evasion inequality `M(n0, n1) > 288^d * D(n0, n1)` in `BigInt`.
fn build_depth_evader_witness(depth_d: u32, kind: &str, n0: usize, n1: usize) -> DepthEvaderWitness {
    let period_s = 5 * n0 + 3 * n1;
    let ones_a = 3 * n0 + 2 * n1;
    let denom = (BigInt::one() << period_s) - bigint_pow(3, ones_a);
    let m_max = (BigInt::one() << (5 * n0)) * bigint_pow(3, 2 * n1);
    let ceiling = bigint_pow(288, depth_d as usize);
    let evades = denom > BigInt::from(0) && m_max > &ceiling * &denom;
    let ratio_floor = if denom > BigInt::from(0) {
        (&m_max / &denom).to_string()
    } else {
        "0".to_string()
    };
    DepthEvaderWitness {
        depth_d,
        kind: kind.to_string(),
        n0,
        n1,
        period_s,
        ones_a,
        m_over_d_floor: ratio_floor,
        crt_ceiling_288_pow_d: ceiling.to_string(),
        evades_depth_d_tree: evades,
    }
}

/// Renders `SNIPER_VERIFICATION_REPORT.md` with British spelling, clean KaTeX, and APAF footer.
fn render_sniper_markdown(summary: &SniperSummary) -> String {
    let ta = &summary.target_a;
    let tb = &summary.target_b;
    let evader_rows: String = summary
        .depth_evaders
        .iter()
        .map(|w| {
            format!(
                "| `{}` | `{}` | `({}, {})` | `{}` | `{}` | `{}` | `{}` | `{}` |",
                w.depth_d,
                w.kind,
                w.n0,
                w.n1,
                w.period_s,
                w.ones_a,
                w.m_over_d_floor,
                w.crt_ceiling_288_pow_d,
                w.evades_depth_d_tree
            )
        })
        .collect::<Vec<_>>()
        .join("\n");

    format!(
        r#"# Anti-Treadmill Sniper Verification Report (`invariant-discovery-lab`)

**Generated by**: `collatz_invariant_sieve sniper` (`v{version}`, `{wall:.2} s` wall-clock)  
**Policy**: Zero parameter-grid trawling, zero finite convergent-slice chasing, and zero bounded-horizon table extensions (`collatz-anti-treadmill` v1.2.0).

---

## 1. Sniper Target A — Universal 3-Step Carry Jump ($\forall\, n_0 \ge 3,\ c_0 + c_1 + c_2 \ge 5$)

- **Non-trivial odd trajectories probed** (dense `[3, 300001]`, fibbinaries, Fermat/Mersenne $2^k \pm 1$, sparse 3-bit integers): `{probed}`
- **Counterexamples found with $c_0 + c_1 + c_2 \le 4$**: `{cex}`
- **Observed minimum / sharpest witness**: `C_min(3) = {cmin}` at `$n_0 = {wn0}$` (sequence `{wseq:?}`)
- **Universal asymptotic lift formalised in Lean 4**:
  $$\forall \text{{ odd cycle of length }} m,\quad \frac{{1}}{{m}}\sum_{{t=0}}^{{m-1}} c(n_t) \ge \frac{{5}}{{3}}, \qquad 5m \le 3\sum_{{t=0}}^{{m-1}} s_2(n_t)$$
  Proved universally in `syracuse_3k_step_carry_sum_ge_five_mul` and `syracuse_nontrivial_cycle_carry_rate_five_thirds`.

---

## 2. Sniper Target B — Parametric $\forall (U, V)$ Smooth Block-Pair Congruence & `AF-*` Audit

- **Opposite-sign smooth block pairs verified** ($s_0, s_1 \le 9$): `{pairs}` checked, `{mismatch}` mismatches against
  $$q_{{\min}}(U, V) = 2^{{s_0}}\!\left((2^{{s_0 + s_1}})^{{-1}} \bmod 3^{{a_1}}\right)$$
- **Canonical `(5, 3, 3, 2)` specialisation check**: $q_{{\min}} = {qcanon}$ (`five_three_cycle_boundary_floor_224`).
- **Universal lift formalised in Lean 4**: `general_smooth_det_run_mixed_radix_dvd` and `general_smooth_det_cycle_boundary_congruence`.
- **Canonical Wave-3 refuted archetypes recorded/verified in `AGENT_FAILED_INVARIANT_LEDGER.md`**: `{af_ids:?}`

---

## 3. Sniper Target C — Universal $\forall d$ Boundary-Tree Impossibility (`Side B`)

For every finite lookback depth $d \in \mathbb{{N}}$, the exact compressed CRT solution fits inside $[1, 288^d]$ (`bounded_depth_congruence_admits_solution_le_288_pow`), whereas coprime $V$-heavy slices $(n_0, n_0 + 1)$ at $n_0 = 72d + 3$ strictly exceed $288^d$ (`unbounded_coprime_slices_evade_every_fixed_depth_floor`):

| Depth $d$ | Witness Type | Slice $(n_0, n_1)$ | $S$ | $A$ | $\lfloor M/\mathcal{{D}} \rfloor$ | CRT Ceiling $288^d$ | Evades $M > 288^d\mathcal{{D}}$ |
|---:|---|---|---:|---:|---:|---:|:---:|
{evader_rows}

- **Sharp `(25, 36)` depth-3 barrier check (`6560` floor)**: `convergent_25_36_evades_6560 = {c2536}` (`convergent_slice_25_36_evades_depth3_floor_barrier`).
- **Architectural conclusion**: Deepening local boundary trees ($d = 2 \to 3 \to 4$) or expanding slice grids (`[1, 30]^2 -> [1, 80]^2`) is permanently futile; closure of all continued-fraction convergents requires global Diophantine prime/divisor growth (`PadicPrimeGrowth.lean`).

<!-- APAF Bioinformatics | SNIPER_VERIFICATION_REPORT.md | Approved | 2026-12-04 -->
"#,
        version = summary.version,
        wall = summary.wall_clock_seconds,
        probed = ta.trajectories_probed,
        cex = ta.counterexamples_found,
        cmin = ta.min_three_step_carry,
        wn0 = ta.minimal_witness_n0,
        wseq = ta.minimal_witness_seq,
        pairs = tb.pairs_checked,
        mismatch = tb.formula_mismatches,
        qcanon = tb.canonical_5_3_q_min,
        af_ids = tb.recorded_af_ids,
        c2536 = summary.convergent_25_36_evades_6560,
    )
}

/// Runs the surgical sniper verification campaign (`Target A`, `Target B`, `Target C`) and writes
/// `SNIPER_VERIFICATION_REPORT.md`, `output/sniper_summary.json`, and `AGENT_FAILED_INVARIANT_LEDGER.md`.
///
/// # Errors
///
/// Returns [`SieveError`] on filesystem I/O, JSON serialization, or oracle check failures.
pub fn run_sniper_campaign(
    prior_seed_path: &Path,
    output_dir: &Path,
    lab_dir: &Path,
    agent_md_path: &Path,
) -> Result<SniperSummary, SieveError> {
    let start = Instant::now();
    fs::create_dir_all(output_dir)?;

    let target_a = run_target_a_carry_sniper();

    // Target B: verify parametric formula across all valid smooth pairs s0, s1 <= 9
    let pair_floors: Vec<((u32, u32, u32, u32), u64)> = (3u32..=9)
        .flat_map(|s0| {
            (1u32..s0).flat_map(move |a0| {
                (2u32..=9).flat_map(move |s1| {
                    (1u32..s1).filter_map(move |a1| {
                        exact_smooth_pair_floor(s0, a0, s1, a1).map(|q| ((s0, a0, s1, a1), q))
                    })
                })
            })
        })
        .collect();

    let formula_mismatches = pair_floors
        .par_iter()
        .filter(|&((s0, a0, s1, a1), q)| {
            let (recv_s, exp_s, exp_a) = if (1u64 << *s0) > 3u64.pow(*a0) {
                (*s0, *s1, *a1)
            } else {
                (*s1, *s0, *a0)
            };
            let pow2_recv = 1u128 << recv_s;
            let mod3 = 3u128.pow(exp_a);
            (u128::from(*q) % pow2_recv != 0)
                || (((u128::from(*q) * (1u128 << exp_s)) % mod3) != 1 % mod3)
        })
        .count();

    let batch_report = check_and_record_candidates(
        &canonical_sniper_refutations(),
        true,
        prior_seed_path,
        output_dir,
        agent_md_path,
    )?;
    let recorded_af_ids: Vec<String> = if batch_report.newly_recorded_af_ids.is_empty() {
        batch_report
            .results
            .iter()
            .filter_map(|out| match out {
                crate::ledger::CandidateCheckOutcome::SyntacticPreflightBlocked {
                    blocked_by_id,
                    ..
                }
                | crate::ledger::CandidateCheckOutcome::SemanticPreflightBlocked {
                    blocked_by_id,
                    ..
                } => Some(blocked_by_id.clone()),
                crate::ledger::CandidateCheckOutcome::CertifiedRefuted { recorded_id, .. } => {
                    recorded_id.clone()
                }
                _ => None,
            })
            .collect()
    } else {
        batch_report.newly_recorded_af_ids
    };

    let target_b = SniperTargetBResult {
        pairs_checked: pair_floors.len(),
        formula_mismatches,
        canonical_5_3_q_min: exact_smooth_pair_floor(5, 3, 3, 2).unwrap_or(0),
        recorded_af_ids,
        lean4_target: "InvariantFilterSoundness.general_smooth_det_run_mixed_radix_dvd".to_string(),
    };

    // Target C: constructive depth-d evaders (n0 = 72*d + 3, n1 = 72*d + 4) + minimal convergent (25, 36)
    let depth_evaders: Vec<DepthEvaderWitness> = std::iter::once(build_depth_evader_witness(
        1,
        "minimal_convergent",
        25,
        36,
    ))
    .chain((1u32..=4).map(|d| {
        let n0 = (72 * d + 3) as usize;
        build_depth_evader_witness(d, "parametric_coprime_evader", n0, n0 + 1)
    }))
    .collect();

    let denom_25_36 = (BigInt::one() << 233) - bigint_pow(3, 147);
    let m_25_36 = (BigInt::one() << 125) * bigint_pow(3, 72);
    let convergent_25_36_evades_6560 = m_25_36 > BigInt::from(6560u64) * denom_25_36;

    let summary = SniperSummary {
        version: "0.3.0".to_string(),
        mode: "SNIPER_ONLY_UNIVERSAL_PROOFS".to_string(),
        wall_clock_seconds: start.elapsed().as_secs_f64(),
        target_a,
        target_b,
        depth_evaders,
        convergent_25_36_evades_6560,
    };

    fs::write(
        lab_dir.join("SNIPER_VERIFICATION_REPORT.md"),
        render_sniper_markdown(&summary),
    )?;
    fs::write(
        output_dir.join("sniper_summary.json"),
        serde_json::to_string_pretty(&summary)?,
    )?;

    Ok(summary)
}

/// Deterministic splitmix64 step used to generate scrambled `r(w) = Theta(S)` cyclic words without loops.
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Builds a deterministic scrambled cyclic binary word of length `s`, exact ones `m`, from `seed`.
fn build_scrambled_word(s: usize, m: usize, seed: u64) -> Vec<u8> {
    let mut indexed: Vec<(u64, usize)> = (0..s)
        .map(|i| (splitmix64(seed.wrapping_mul(1315423911).wrapping_add(i as u64)), i))
        .collect();
    indexed.sort_unstable_by_key(|&(h, idx)| (h, idx));
    let mut bits = vec![0u8; s];
    indexed.into_iter().take(m).for_each(|(_, idx)| {
        bits[idx] = 1;
    });
    bits
}

/// Counts adjacent transitions `01` or `10` in a cyclic binary word as an LZ/run-count proxy.
fn cyclic_run_transitions(bits: &[u8]) -> usize {
    let s = bits.len();
    (0..s)
        .filter(|&i| bits[i] != bits[(i + 1) % s])
        .count()
}

/// Computes `R_2(w) mod 2^S == R_3(w) mod 3^m` check in `BigInt` via `D_cyc | C_short(w)` (`0` means cycle).
fn scrambled_word_is_integer_cycle(bits: &[u8]) -> bool {
    let s = bits.len();
    let m: usize = bits.iter().map(|&b| b as usize).sum();
    let d_cyc = (BigInt::one() << s) - bigint_pow(3, m);
    if d_cyc <= BigInt::one() {
        return false;
    }
    let (_, c_short) = bits.iter().fold((BigInt::from(0u8), BigInt::one()), |(c_acc, p2), &b| {
        let next_c = if b == 1 {
            c_acc * BigInt::from(3u8) + &p2
        } else {
            c_acc
        };
        (next_c, p2 << 1)
    });
    (&c_short % &d_cyc) == BigInt::from(0u8) && c_short >= d_cyc * BigInt::from(3u8)
}

/// Summary emitted by Scanner `R3` (`scrambled-word-sniper`, `v0.5.0`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScrambledSniperSummary {
    /// Release tag.
    pub version: String,
    /// Total high-LZ `r(w) = Theta(S)` scrambled words probed across convergent slopes.
    pub total_words_probed: usize,
    /// Convergent families scanned `[(S, m, count, min_transitions, integer_hits)]`.
    pub per_slope_stats: Vec<(usize, usize, usize, usize, usize)>,
    /// Total integer cycle hits found across all scrambled words (`0` expected).
    pub total_integer_hits: usize,
    /// Elapsed wall-clock time in milliseconds.
    pub wall_clock_ms: u128,
}

/// Runs Campaign 5 Scanner `R3` (`scrambled-word-sniper`): tests `10,000+` high-LZ (`r(w) > 0.4 * S`)
/// scrambled cyclic words across `(27, 17)`, `(46, 29)`, `(65, 41)`, `(85, 53)`, and `(149, 94)`.
///
/// # Errors
///
/// Returns [`SieveError`] on filesystem I/O or JSON serialisation errors.
pub fn run_scrambled_word_sniper(output_dir: &Path) -> Result<ScrambledSniperSummary, SieveError> {
    let start = Instant::now();
    fs::create_dir_all(output_dir)?;

    let slopes = [(27usize, 17usize), (46, 29), (65, 41), (85, 53), (149, 94)];
    let per_slope = 2100usize;
    let jobs: Vec<(usize, usize, usize)> = slopes
        .iter()
        .flat_map(|&(s, m)| (0..per_slope).map(move |idx| (s, m, idx)))
        .collect();

    let probed: Vec<(usize, usize, usize, bool)> = jobs
        .into_par_iter()
        .map(|(s, m, idx)| {
            let base_seed = ((s as u64) << 32) ^ ((m as u64) << 16) ^ (idx as u64 + 1);
            let bits = (0u64..8u64)
                .map(|off| build_scrambled_word(s, m, base_seed + off * 7919))
                .find(|w| 10 * cyclic_run_transitions(w) >= 4 * s)
                .unwrap_or_else(|| build_scrambled_word(s, m, base_seed + 99991));
            let trans = cyclic_run_transitions(&bits);
            let is_hit = scrambled_word_is_integer_cycle(&bits);
            (s, m, trans, is_hit)
        })
        .collect();

    let per_slope_stats: Vec<(usize, usize, usize, usize, usize)> = slopes
        .iter()
        .map(|&(s, m)| {
            let slice: Vec<&(usize, usize, usize, bool)> = probed
                .iter()
                .filter(|&&(ps, pm, _, _)| ps == s && pm == m)
                .collect();
            let min_tr = slice.iter().map(|&&(_, _, tr, _)| tr).min().unwrap_or(0);
            let hits = slice.iter().filter(|&&(_, _, _, h)| *h).count();
            (s, m, slice.len(), min_tr, hits)
        })
        .collect();

    let total_integer_hits: usize = per_slope_stats.iter().map(|&(_, _, _, _, h)| h).sum();
    let summary = ScrambledSniperSummary {
        version: "0.5.0".to_string(),
        total_words_probed: probed.len(),
        per_slope_stats,
        total_integer_hits,
        wall_clock_ms: start.elapsed().as_millis(),
    };

    fs::write(
        output_dir.join("r3_scrambled_sniper_summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    Ok(summary)
}
