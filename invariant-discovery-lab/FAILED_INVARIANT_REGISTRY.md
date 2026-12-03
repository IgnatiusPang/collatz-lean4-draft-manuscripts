# Failed-Invariant Registry (`invariant-discovery-lab`)

Machine-maintained ledger of structurally refuted Collatz ansatz classes tested against the 5 Falsification Foils (`F1`: `3x - 1`; `F2`: `5x + 1` / `3x + 5`; `F3`: $\mathbb{Z}_{(6)}$ asynchronous ghosts; `F4`: `Korec1994` odd-run outliers; `F5`: $> 2^{27}$ high-glide integers). Entries are auto-normalised by structural AST hash (`canonical_signature`), blocking constant-tweaked repeats before scan or formalisation.

| ID | Family | Refuted Ansatz Class | Killing Foil | Minimal Counterexample | Lean 4 Barrier / Target | Signature (8 hex) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `FI-001` | `LYAPUNOV_2ADIC` | `continuous_2adic_lyapunov` | F1_3x_minus_1 & MatthewsWatts1984 2-adic dense orbit | x0 = 5 under 3x - 1; Z_2 closure = entire integer 2-adic unit ball | `MatthewsWatts1984 (collatz-ccchallenge) & Sync/Async Z_(6) ghosts` | `8f3a2a2b` |
| `FI-002` | `SIGN_SYMMETRIC_2_3` | `sign_symmetric_mult2_mult3` | F1_3x_minus_1 | 3x - 1 nontrivial cycles at x0 = 5 (S=3, A=2) and x0 = 17 (S=11, A=7) | `PostTaoBridge.CondEntropyCarryFlattening (carry asymmetry)` | `c72d85b7` |
| `FI-003` | `SMOOTH_DET_SUBMODULUS` | `single_point_smooth_det_submodulus` | F3_Z6_ghost (wEvader37, wEvader65) | wEvader37 (N=9, S=37, A=23) and wEvader65 (N=17, S=65, A=41) | `CollatzSynthesis.AsyncSmoothDetEvaderBarrier (B-67)` | `af1dab4b` |
| `FI-004` | `CF_SLOPE_PARSING` | `cf_slope_only_subshift_parsing` | F3_Z6_ghost (wSlope78 / wSlopeFamily k) | wSlope78 (S=78, A=49, gcd=1) in {11010, 110}* with slope 49/78 < 17/27 | `CollatzSynthesis.CFTowerRenormBarrier (B-68)` | `538ae90b` |
| `FI-005` | `SHIFT_LATTICE` | `adjacent_1_shift_diff_submodulus` | F3_Z6_ghost (sEvader65) | sEvader65 (N=17, S=65, A=41): min_j /Q_{j+1} - Q_j/ / D ≈ 10.8205 | `CollatzSynthesis.AdjacentShiftEvaderBarrier` | `fb856744` |
| `FI-006` | `SHIFT_LATTICE` | `pairwise_shift_diff_submodulus` | F3_Z6_ghost (wHighQ65) | wHighQ65 (S=65, A=41): min_{j<k} /Q_j - Q_k/ / D = 1.5253 | `Logged Barrier (2-term pairwise difference refuted by wHighQ65)` | `25d47720` |
| `FI-007` | `CARRY_ASYMMETRY` | `popcount_3n_plus_1_monotonicity` | F5_high_glide_gt_2_27 & sparse odd integers (n=9, 2^27+1) | n = 9: popcount_2(3*9+1) = 3 > popcount_2(9) = 2 | `PostTaoBridge.CondEntropyCarryFlattening (popcount2_add_le deficit)` | `195e9b79` |
| `FI-008` | `PRIME_ORDER_CONFLICT` | `single_prime_congruence_only` | F1_3x_minus_1 & CRT prime splitting | D = 2^5 - 3^3 = 5 admits 3x - 1 cycle congruence, and wEvader37 splits across multiple primes | `CollatzAnalytic.MultiPrimeTransferExclusion (single_prime_congruence_insufficient_barrier)` | `e7a7c3dd` |

## Class Autopsies

- **`FI-001` (`continuous_2adic_lyapunov`):** Syracuse/Collatz shortcut orbits extend continuously to Z_2, where dense trajectories and unit 2-adic cycles prevent any continuous global Lyapunov descent.
- **`FI-002` (`sign_symmetric_mult2_mult3`):** Replacing +1 by -1 preserves identical (times 2, times 3) valuation constraints while creating genuine cycles; therefore any invariant blind to the +1 carry sign fails F1.
- **`FI-003` (`single_point_smooth_det_submodulus`):** Once block minima clear the smooth-det floor (x_min >= 5), asynchronous parity selectors with Myhill Delta=2 and spread < 4 push every single-rotation Q_j above D across all rotations.
- **`FI-004` (`cf_slope_only_subshift_parsing`):** Unimodal 1-swap asynchronous blocks build infinite coprime families strictly below the Stern-Brocot slope cone 17/27, so CF-slope parsing misses an infinite asymptotic cone.
- **`FI-005` (`adjacent_1_shift_diff_submodulus`):** Alternating heavy V- and U-block prefixes push adjacent cyclic rotations Q_{j+1} and Q_j apart by factors exceeding 10*D across all N = 17 boundaries simultaneously.
- **`FI-006` (`pairwise_shift_diff_submodulus`):** 2-term differences across ALL pairs (j, k) still remain bounded below away from D on asynchronous Z_(6) ghosts, requiring multi-term ternary lattice cancellation.
- **`FI-007` (`popcount_3n_plus_1_monotonicity`):** Sparse binary blocks double nonzero bit counts under 2n + n + 1 without carry cancellation; only the carry deficit relative to s_2(n) + s_2(n + 1) is universally nonnegative.
- **`FI-008` (`single_prime_congruence_only`):** A single prime divisor q | D provides only 1-adic congruence information; multi-prime CRT combining all q | D is necessary to exceed M_max in Positive-Entropy / Transfer-Matrix bounds.

<!-- APAF Bioinformatics | FAILED_INVARIANT_REGISTRY.md | Approved | 2026-12-03 -->
