# Agent-Logged Failed Invariant Ledger (`invariant-discovery-lab`)

Append-only record of candidate invariants screened and certified refuted by `collatz_invariant_sieve check --record` (`AF-0001` onwards).

## Certified Agent Refutations (`7` entries)

| Agent ID | Family | Ansatz Class | Gate | 5-Foil Signature | Sig (8 hex) | Claim Hash | Minimal Counterexample | Root Cause |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `AF-0001` | `W2_RENORM_QUOTIENT` | `w3b_refuted_vu2_floor_ge_5121` | `F-Gate` | `F3` | `af78d6dd` | `09142e0fd0aa0759` | [F3] transition V->U (1->0): (q_j, q_{j+1}) = (199, 224) | Asynchronous Z_{(6)} block alternation (F3) pushes all fixed-span cyclic quotients above sub-modulus bound. |
| `AF-0002` | `W2_SYRACUSE_CARRY` | `w3a_refuted_weighted_carry_3c_sub_2v2_ge_2` | `F-Gate` | `F4|F5` | `13441aec` | `a39b51525879c985` | [F4] odd integer n = 9 (F4_2pow3_plus1) | Fails under Mersenne trailing-1 carry cascades (F4) and sparse high-glide odd steps (F5). |
| `AF-0003` | `CARRY_DIGIT_POTENTIAL` | `w3a_refuted_hybrid_bitlen_ternary_carry` | `F-Gate` | `F4|F5` | `4cbd75e8` | `db5cc1a5f01465cf` | [F5] odd integer n = 5 (small_odd_5) | Fails under Mersenne trailing-1 carry cascades (F4) and sparse high-glide odd steps (F5). |
| `AF-0004` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `w3c_refuted_5bit_debruijn_pair_gauge` | `L-Gate` | `L-Gate:F1|F2|F3` | `291909e4` | `ed109c5dec704dd2` | [F1] F1_3x_minus_1 x0=1 (S=2, A=2) | Local k-bit De Bruijn graph contains non-negative closed cycles mirroring F1/F3 trajectories. |
| `AF-0005` | `PHANTOM_LP_GATE` | `s5_m3_convex_newman_f8_convex_newman_phantom` | `PhantomGate` | `F8` | `92325960` | `a0fb6b82dfc13991` | [F8] s5_m3_convex_newman_f8 word=[1, 2, 2] D=6 F_0(2)=23/5 | Convex [0, 1] relaxation without Boolean c_i(1-c_i)=0 or Archimedean bit-caps admits fractional Newman phantoms (Barrier F8). |
| `AF-0006` | `POINCARE_MOMENT_GATE` | `open_orbit_convex_mixture_moment_stationarity` | `OpenMixtureMomentGate` | `F8|OpenMix` | `a1d9201e` | `64b990e5b4d26b54` | [F8/OpenMix] D=5 r=1 (4 steps w=1/4) & D=6 r=2 (22 steps denom=271 on circuit-free [5,63]) | Rank-underdetermined interior transitions (2^{D-2} > moment capacity) allow exact convex stationarity without closed circuits (Trap #14). |
| `AF-0007` | `THREE_ADIC_FOURIER_GATE` | `single_wave_lowfreq_pi_over_3_unweighted_l2_renewal` | `ThreeAdicFourierBarrierGate` | `F9|3AdicFourier` | `77540cf5` | `76395c22d9b3d42d` | [F9/3AdicFourier] m=4 (Q=243, P=162): //P_low M_w P_low//=0.9936, //M_4/_{1^perp}//^2=1.6613->5/3, B_7 tail=1/128, cramer_rho=0.946505 | Local spectral leakage (//P_low M_w P_low// -> 1), unweighted l^2 non-contraction (//T//^2 -> 5/3), and slow Cramér tail decay rho ~ 0.9465 block naive low-band concentration barriers (DE-0024). |

## Non-Blacklisted Empirical Quarantine Warnings (`0` entries)

| Family | Ansatz Class | Sig (8 hex) | Empirical Diagnostic |
| :--- | :--- | :--- | :--- |

<!-- APAF Bioinformatics | AGENT_FAILED_INVARIANT_LEDGER.md | Approved | 2026-12-03 -->
