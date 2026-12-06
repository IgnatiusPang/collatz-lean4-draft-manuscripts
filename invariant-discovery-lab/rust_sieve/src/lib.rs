//! High-performance, Rayon-parallelised, strictly loop-free Collatz invariant filter.
//!
//! Screens candidate mathematical vocabularies, lattice stencils, carry potentials,
//! modular congruences, and finite-lookahead Lyapunov schemas across the four
//! Lean-4-certified refutation gates (`R-Gate`, `E-Gate`, `F-Gate`, `L-Gate`)
//! without imperative `for`, `while`, or `loop` constructs.

pub mod cantor_sieve;
pub mod exact_rat;
pub mod foils;
pub mod fourier_3adic_gate;
pub mod gates;
pub mod generator;
pub mod ledger;
pub mod phantom_gate;
pub mod poincare_moment_gate;
pub mod profile;
pub mod registry;
pub mod sniper;
pub mod sos_dual;
pub mod treadmill_audit;

use thiserror::Error;

/// Unified error type returned across exact arithmetic, certificate validation, and registry I/O.
#[derive(Debug, Error)]
pub enum SieveError {
    /// Division by zero during exact rational reduction or division.
    #[error("division by zero in exact rational arithmetic")]
    DivisionByZero,
    /// Invalid parameter outside the mathematical domain of an invariant or foil constructor.
    #[error("invalid sieve parameter: {0}")]
    InvalidParameter(String),
    /// Filesystem read or write error.
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// JSON serialisation or deserialisation error.
    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),
}
