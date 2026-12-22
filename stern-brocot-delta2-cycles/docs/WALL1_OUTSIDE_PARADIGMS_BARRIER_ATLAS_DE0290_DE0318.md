# Outside-Paradigms Formal and Computational Collatz Barrier Atlas (`DE-0290` to `DE-0318`)

**Date:** `2026-12-22`  
**Sequel to:** [`WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md) and [`WALL1_BARRIER_ATLAS_DE0001_DE0247.md`](WALL1_BARRIER_ATLAS_DE0001_DE0247.md)  
**Master Dead-End Catalogue:** [`../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) (synchronised byte-identically with `../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`, `2,021` lines, `DE = 322`; atlas scope: `DE-0290` to `DE-0318`; followed by paper-first kill audit `DE-0319` to `DE-0322`)  
**Verified Lean `v4.36.0` Frontier (Untouched in Round 15):** `842` kernel-verified declarations (`619` in `stern-brocot-delta2-cycles/lean4/` + `223` in `post-tao-density-bridge/lean4/`), zero `sorryAx`, zero `Lean.ofReduceBool`.  
**Honest Closure Flag:** `collatz_conjecture_closed = False`.

> **Scope note:** This atlas synthesises all `29` post-`DE-0289` entries (`DE-0290` to `DE-0318`): `8` paper-first kills (`DE-0290` to `DE-0297`), `6` pre-overnight outside-paradigm code sprints (`DE-0298` to `DE-0303`), `1` read-only structural interlude (`DE-0306`), and all `14` overnight code sprints (`DE-0304`, `DE-0305`, `DE-0307` to `DE-0318`). Every executable sprint verified its exact algebraic identities (`exact_viols = 0`) and `Foil 2` (`5x+1`) separation (`foil2_separated = True`), yet **`0 / 14` overnight rounds** (`0 / 20` executable sprints; `0 / 29` total tracks) achieved a genuine monotone $+\varepsilon$ separation across the full foil matrix.

---

## 1. Machine-Checked Lean `v4.36.0` Frontier (`#594` to `#619`)

By `wu_horizon_record_floor_collatz_reduction` (`#594`) and `wu_horizon_aperiodic_strict_ballot_collatz_reduction` (`#596`), paired with `#550` and finite checks below $X_0$, the full Collatz conjecture reduces unconditionally to one aperiodic record-floor lower bound on $\mathcal{C}_L^{\mathrm{aper}}$:

$$\exists L_0 \in \mathbb{N},\ \forall L \ge L_0,\ \forall w \in \mathcal{C}_L^{\mathrm{aper}},\quad 3 z_L^{+1}(w) > C_9 (L + 1)^{10}.$$

On top of the `#594` to `#615` baseline (`838 = 615 + 223` declarations summarised in [`WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md)), four additional `0`-axiom unconditional theorems (`#616` to `#619`) advance the verified frontier to **`842 = 619 + 223` declarations**:

- **`#616` (`BoundedAndLinearZeroZeroDecayCore.lean`, `Side A`):** Exact stars-and-bars bijection for `k00Slice L m k` (`m < L`), calculus-free Bernoulli absorption, bounded-`k` (`<= C (39/40)^L`) and linear-`k` (`k <= L / 100`, `<= C (999/1000)^L`) boundary-slice density and uniform all-frequency Fourier-spike decay directly on unweighted $\mathcal{C}_L$. Does not close unconstrained `000`-free or general $\mathcal{C}_L^{\mathrm{aper}}$.
- **`#617` (`TwoThirdsBitPolytopePhantomCore.lean`, `Side B`):** Exact integer strict-ballot orbit soundness into `CollatzMod3PolytopePoint B L`, universal closed-form `2/3`-stationary rational phantom (`\forall B >= 4, \forall L >= 1`) with parity sum `(2L + 2)/3` surviving full-adder hull, mux hull, ballot, `v_2(x_t + 1)` `1`-run/prefix-bit cuts, `0`-run cuts, and alternating-bit `mod 3` quotient lifting, plus certified empty binary hull at `(4, 7)` and Farkas impossibility.
- **`#618` (`BruhatTitsPgl2AndHashimotoBarrierCore.lean`, `Side B`, `DE-0316`):** Universal mod-$Q$ Collatz 2-lift quotient digraph isomorphism via $\phi_c(x) = c x \bmod Q$ ($\gcd(c, Q) = 1$), directed Hashimoto `charpoly`, Bass-Ihara zeta determinant, and closed-walk $\mathrm{Tr}(H^k)$ invariance; exact $Q = 2^n$ de Bruijn `dB(2, n)` conjugacy for all odd $(a, c)$; global $\mathrm{GL}_2(\mathbb{Q})$ diagonal conjugacy with strictly parabolic/unipotent commutators; and odd-$Q \ge 3$ sharpness (`3x + Q` vs `3x + 1`, specialising to `Foil 3`, $Q = 9$).
- **`#619` (`OrientedMatroidBlandMintyBarrierCore.lean`, `Side B`, `DE-0312`):** Realisable oriented-matroid sign calculus and orthogonality, universal Bland-Minty positive-cocircuit impossibility (`\forall B >= 4, \forall L >= 1`) over `#617`'s `CollatzMod3PolytopePoint B L`, `(4, 7)` binary-vs-phantom covector gap, `K2` full-adder pure-sign leak of `(1,1,1,0,1)` and `(1,1,0,1,1)`, `K4a` reorientation invariance preserving `ThreeTermGP`, and `K4b` `c == 1 mod 8` / `5x + 1` Config `1A` hyperplane-normal identity.

---

## 2. Taxonomic Summary of `DE-0290` to `DE-0318`

### 2.1 Paper-First Kills (`DE-0290` to `DE-0297`, `8` Entries, Zero Code)

| DE ID | Paradigm Evaluated | Fatal Paper Obstruction |
| :--- | :--- | :--- |
| `DE-0290` | Set-level sum-product & Bombieri-Pila on `#597` Pillar 4 set $A$ | Degree-1 two-line incidence holds identically on `5x+1` and `3x-1`; sparse exponential tube saturates $|A+A|, |A \cdot A| \sim |A|^2$ |
| `DE-0291` | Frey-Hellegouarch elliptic curves & Szpiro chains along `h_min = 2` | Quadratic twist by $c$ makes $E_t^{(9)} \cong E_t^{(+1)}$ over $\mathbb{Q}$; 4-power slack persists across variable arity |
| `DE-0292` | Adelic potential theory, Berkovich $\mathbb{P}^1$ capacity, Arakelov heights | Potential/capacity invariants are symmetric under odd-$c$ scaling and periodic `3x-1` cycles |
| `DE-0293` | Bi-directional algorithmic compression / Kolmogorov complexity | Incompressible random-like orbits overlap `3x+1`, `3x-1`, and `5x+1` symmetrically |
| `DE-0294` | Unwrapped $\mathbb{Z}[q]$ polynomials & $\mathbb{Z}[q]/(q^{2^L}-1)$ quotient rings | Exact Adams covariance $F_L^{(c)}(q) = F_L^{(+1)}(q^c)$ and $q \leftrightarrow q^{-1}$ reciprocal symmetry |
| `DE-0295` | Correlative-sparse matrix Positivstellensatz (pointwise commutation) | Real-algebraic SOS misses $\mathbb{Z}_{>0}$ integrality; open convex polytope survives; non-commuting Mealy carries |
| `DE-0296` | Module $S$-unit equations & $p$-normalisation | Module structure holds verbatim on `3x-1` (`5, 17, 11025`) and `Foil 3` (`c = 9`) |
| `DE-0297` | Sticky spread-out discretised dual Furstenberg estimates (2026) | Symmetric in $+1/-1$; dimension drop $s < 1$ still leaves $2^{sL} \gg C_9 (L+1)^{10}$ exceptions behind `#612` |

### 2.2 Pre-Overnight Code Sprints & Interlude (`DE-0298` to `DE-0303`, `DE-0306`, `7` Entries)

| DE ID | CLI / Module | Paradigm | Exact Audit Summary & Kill Mechanism |
| :--- | :--- | :--- | :--- |
| `DE-0298` | `evolve-tree-codes` (`tree_code_evolution_engines.py`) | GP/ES tree-code mutation (`M1`--`M3`) | `226,368` evals, `0` blind survivors; `M1` inverted on `3x+17` (`L=13..17`), `M2` leaked `v_2(x+1)` & `c mod 3`, `M3` oscillated around `1.0` |
| `DE-0299` | `unwrapped-poly-intgap` (`unwrapped_poly_and_intgap.py`) | Unwrapped $\mathbb{Z}[q]/\mathbb{F}_p[q]$, minima `L<=120`, `000`-free int gap | `0/3` pillars (`exact_viols=0`); `8/8` irreducible over $\mathbb{Z}[q]$ at `L=8`; `N_Z^{aper}/V_R ~ 1.0` across `B=10..16` |
| `DE-0300` | `base6-ca-srs` (`base6_ca_srs.py`) | Kari base-6 CA, SRS interpretations, base-6 DFA | `0/3` pillars (`exact_viols=0`); CA velocity overlaps at `n=200`; `dim=1` SRS `PROVED_UNSAT_FARKAS`; DFA compresses only `mod 36` |
| `DE-0301` | `bit-circuit-proof` (`bit_circuit_proof.py`) | Boolean ANF/ROBDD, full-adder SA-1/MILP, $\mathbb{F}_2$ PC | `0/3` pillars (`exact_viols=0`); `anf_density` is `~q` artefact; truncated `-1` phantom heals as $O(2^{-B})$; `deg<=2` `F_2` PC stalls at `B=4` |
| `DE-0302` | `proof-complexity-cuts` (`proof_complexity_cuts.py`) | `v_2(x_t+1)` cuts, Tseitin DPLL, `mod 3`/`9` lifting | `0/3` pillars (`sound_viols=0`); `2/3`-stationary soliton-notch phantom (`#617`); tree-like DPLL; `mod 3` lifting fails |
| `DE-0303` | `algebraic-sos-pb-proof` (`algebraic_sos_pb_proof.py`) | Carry-free `PC_Q`, `CS-SOS-2`, `CDCL`/`RoundingSat` | `0/3` pillars (`exact_viols=0`); `deg<=3` `PC_Q` `OPEN`; `CS-SOS-2` zero drop across `24/24`; `RoundingSat` `3x+1 == 3x-1_exc` (`8c, 19c`) |
| `DE-0306` | Read-only interlude (existing `wall1_lab` tools) | Mod-$Q$ Hashimoto, $T_2$ horoballs, `-5` cuts, `k_{00}` seams | Quotient isomorphism $x \mapsto cx \bmod Q$; `0.5` bitwise branch mixing defeats `-5` cuts; `k_{00}` phases align constructively (`88%..99%`) |

### 2.3 Overnight Rounds 1 to 14 (`DE-0304`, `DE-0305`, `DE-0307` to `DE-0318`, `14` Full-Scale Sprints)

| Round | DE ID | CLI (`cbr.py lab ...`) | Exact Checks | Full-Scale Kill Mechanism (`0 / 14` Survived) |
| :--- | :--- | :--- | :--- | :--- |
| R1 | `DE-0304` | `bit-polytope-cuts` | `sound_viols=0`, `exact_viols=0` | CG/Balas rank-`<=2` stall at `B>=6`; SA-2/`N_+` shifts `-1` deficit only to $O(2^{-(B-k)})$; `+v2_runs` holds `d_sa1=d_psd=0.0`; duals hit `2.89e24` at `L=59` |
| R2 | `DE-0305` | `sat-proof-anatomy` | `proof_verify_errors=0`, `c_errs=0` | `1-UIP` CDCL tree-like (`<=1.0012`); `proof_width ~ 1.1..1.4 L` (`2x` learned width); `tw_core_ub ~ L`; `99.2%..100%` of `3L+O(1)` groups critical |
| R3 | `DE-0307` | `signed-digit-bt` | `exact_viols=0`, `farkas_errs=0` | `K1` `pop2` & `c mod 9` `t_1` artefacts; `Foil 3` clones after `k_0`-strip; hold-out margin `-0.129`; `k=1,4,8` & `L=14..18` LPs Farkas-infeasible |
| R4 | `DE-0308` | `padic-cf` | `exact_viols=0`, `farkas_errs=0` | `z_L^{(+1)} mod 16 in {7,11,15}` `-1`-attractor mirage collapses vs `rnd_mod16` & `c=257`; `tail_after_8bits = 2.032`; `0/34` orbit separations |
| R5 | `DE-0309` | `coding-delsarte` | `exact_viols=0`, `dual_viols=0` | `K1` raw `L<=B` lock; `K3` `Q_3` pins `D2=D3_block=2^{n-2}` on `c==+-1 mod 4`; `0.714` raw `~q` syndrome mirage; `10x..293x` Delsarte slack at `L=72` |
| R6 | `DE-0310` | `termination-theory` | `exact_viols=0`, `sct_viols=0` | `w=110` (`-5c mod M`) kills 2D `(x,u)` `NRF_d`; scaled SCT matches `920/40/16`; `cap=1` flips (`3x-1` holds); SRS VASS keeps `supp=1` T-semiflows |
| R7 | `DE-0311` | `tensor-bp` | `exact_viols=0`, `false_refutes=0` | Identical spatial MPS ranks at `B=14, L=24`; pre-`B` overlaps `ballot_rand`; unbiased `F_bethe` higher on SAT `3x-1_raw`; tilted matches `-1`-seed `42/42` |
| R8 | `DE-0312` | `oriented-matroid` | `exact_viols=0`, `gp_viols=0` | Bland-Minty keeps `D+=False` on `34/35` `L>=5` rows (`#619`); `1A` matroids identical on `3x+1`/`3x+17`/`5x+1`; `min_sign_backdoor == n_free - 1` |
| R9 | `DE-0313` | `covering-system` | `exact_viols=0`, `lll_viols=0` | `K1`/`K2` force odd-`c` & `2^L`-refl equivalence; `#613` pins `cum_bbmst=1.00000`; `own-Z_4` `tv=0.012`; LLL/Shearer & Korec-Znam overlap all `a=3` maps |
| R10 | `DE-0314` | `kloosterman-hyperbolic` | `exact_viols=0`, `k1..k6=0` | `K1` `(ac^{-1}, bc)` covariance; `K2` `50/50` Parseval on `a`/`b`/`a=b`; `K3` free-depth vanishing; `K4` rotated Kloosterman; `Null_Haar_Syr` overlap |
| R11 | `DE-0315` | `chevalley-stickelberger` | `exact_viols=0`, `ak_viols=0` | `50/50` carry circuits overdetermined (`mu_AK=0`); non-Boolean adds `p^4` roots; top monomial reduces to `p | #S`; Eisenstein/Teichmuller noise |
| R12 | `DE-0316` | `bruhat-tits-ihara` | `exact_viols=0`, `trace_err<=3.2e-13` | `D_c` conjugacy, `dB(2,a)` universality, & `phi_c` isomorphism (`#618`); weighted Hashimoto overlaps; `v_3(x_out-z_L)` hits Haar-`Z_3` `0.500/0.333` |
| R13 | `DE-0317` | `witt-dwork-formal-group` | `exact_viols=0`, `k1..k5=0` | `W_k(F_2)` odd-`c` automorphism; `3x+257` matches `n<=7`; Dwork `p=2` mod-4 mirage; `|c_2|_p=1` pins `Gm`/`E_{17a1}`; `L_p` hits Haar `3.0/1.5/1.25` |
| R14 | `DE-0318` | `abstract-interp-hybrid` | `exact_viols=0`, `sound_viols=0` | `K3a` Karr join collapses at $r(a)=v_2(a-1)+1$; `K4` leak fix `0.409 -> 4.66e-10` leaves `w_sum=55.0`; `3x+1` `B=6..9` `PhantomFeasible`; `B=9` ratios `0.83..0.91` |

---

## 3. Eight Universal Outside-Paradigm Structural Obstructions & Anti-Mirage Laws

1. **Truncated `-1` / `2/3`-Stationary Soliton-Notch Phantom & `O(2^{-(B-k)})` Lift Shift (`#617`, `DE-0301`--`DE-0304`, `DE-0311`, `DE-0318`):** Local full-adder and mux convex hulls regenerate the truncated $2$-adic fixed point `-1 = ...1111_2` (`w_t -> 1`) and the `2/3`-stationary rational wave (`#617`). Lifting $k$ MSB bits shifts the healing deficit only from $O(2^{-B})$ to $O(2^{-(B-k)})$; `+v2_runs` locks `d_sa1 = d_psd = 0.0000`; and `K4`'s dyadic-scaled McCormick word-envelope fix shrinks mass leak by $10^9\times$ (`0.409 -> 4.66e-10`) without lowering `w_sum = 55.0`.
2. **Ripple-Carry Dual Amplification (`~2^{1.4 L}`) & HiGHS Numerical Conditioning (`DE-0303`, `DE-0304`, `DE-0318`):** Float Phase-I duals on long ripple-carry LPs amplify to `2.89e24 ~ 2^{81}` at `L = 59`, exceeding 53-bit precision. On wide `(5/2)^t` bit polytopes (`5x+1`, `57..77` bits at `B = 8, 9`), unbounded HiGHS Balas probing enters `HEkkDual <-> HEkkPrimal` cycling (`task-30846`, `16h 36m 53s`). Always scale rows by `2^{-W_t}`, treat only `res.status == 2` as `INFEASIBLE` with `highs-ipm` fallback, pass explicit `options={"time_limit": ...}`, and guard Balas probing (`n_vars > 4200` or `max_w > 45`).
3. **Tree-Like `1-UIP` CDCL, Linear Proof Width, & `3L + O(1)` Group-MUS Flatness (`DE-0302`, `DE-0303`, `DE-0305`, `DE-0318`):** `1-UIP` CDCL produces virtually tree-like refutations (`tree_overhead_ratio <= 1.0012`), true DAG `proof_width ~ 1.1..1.4 L` is `~2x` wider than learned clause width, primal treewidth tracks `L` linearly, `99.2%..100%` of all `3L + O(1)` temporal gate groups are critical across all maps including `3x+17`, and hybrid `UP + Bit-Octagon + Karr GF(2) XOR` converges uniformly (`0.8302..0.9057`) across all maps at `B = 9`.
4. **Universal Mod-$Q$ Quotient Isomorphism, de Bruijn `dB(2, a)`, & Karr Collapse (`#618`, `DE-0306`, `DE-0310`, `DE-0316`, `DE-0318`):** For $\gcd(c, Q) = 1$, $\phi_c(x) = cx \bmod Q$ is an exact digraph isomorphism across all coprime `3x+c`; mod-$2^a$ quotients are universally de Bruijn `dB(2, a)` for every odd $(a, c)$ including `5x+1`; single-step Karr mod-$2^k$ join invariants collapse universally to $r(a) = v_2(a - 1) + 1$ (`mod 4` for all `a = 3` maps vs `mod 8` for `5x+1`).
5. **Odd-`c` Covariance, `Foil 3` (`k_0 = v_3(c)`), `~q` Complements, & Prefix-Attractor Mirages (`DE-0298`, `DE-0301`, `DE-0307`--`DE-0309`, `DE-0314`, `DE-0315`, `DE-0317`):** Apparent gaps repeatedly dissolved under `v_2(x + c)` replacement, `c == 1 mod 16`/`24`/`210`/`256` controls (`3x+17`, `3x+25`, `3x+211`, `3x+257`), `k_0`-stripping of both digits and $\log_3 x$ on `Foil 3`, `t_0..t_2` stripping (`c mod 9` `t_1` artefact), `~q` complement checks (`0.714` raw `RM` syndrome mirage), and `mod 16`/`mod 256` random nulls (`z_L^{(+1)} mod 16 in {7, 11, 15}`).
6. **Bland-Minty LP Equivalence & Pure-Sign / Non-Boolean Overdetermination (`#619`, `DE-0312`, `DE-0315`):** Realisable LP oriented-matroid elimination is Farkas-equivalent to `DE-0301` (`D+ = False` on `34/35` `L >= 5` rows), raw full-adder signs leak `(1,1,1,0,1)` and `(1,1,0,1,1)`, `min_sign_backdoor == n_free - 1` universally through `B = 8`, carry-circuit Ax-Katz systems are strictly overdetermined (`mu_AK = 0`), and omitting Booleanity admits `p^4` spurious roots per full adder.
7. **Ultrametric, Covering, Kloosterman, & Formal-Group Haar-$\mathbb{Z}_p$ Equipartition (`DE-0308`, `DE-0313`, `DE-0314`, `DE-0316`, `DE-0317`):** Across `L <= 18` trees and deep `[6B, 21B]` orbits, Schneider/Ruban/Browkin CF tails (`2.032 / 1.50`), covering BBMST/TV (`cum_bbmst = 1.00000`, `tv = 0.012`), mod-$2^L$ Kloosterman/Salié `50/50` Parseval, `v_3(x_out - z_L)` (`0.500 / 0.333`), and formal-group / Iwasawa `L_p` logs (`3.0 / 1.5 / 1.25`) all converge onto generic Haar-$\mathbb{Z}_p$ baselines.
8. **What Remains Genuinely Open:** Closing the post-`#619` core still requires a fundamentally new exact algebraic cancellation operating **globally** across linearly many (`~0.24 L`) short carry-coupled steps (`h_min = 2`) simultaneously without losing integrality or falling into odd-$c$ covariance, or signed cancellation across composite `a * 3^v` rays breaking `#614`/`#615` `50/50` Parseval equipartition.

---

## 4. Formal Round 15 Lean 4 Promotion Go/No-Go Verdict & Refactor Summary

- **Positive Closure (`Side A`):** **HARD NO-GO.** `0 / 14` overnight rounds (`0 / 20` executable sprints; `0 / 29` post-`DE-0289` tracks) survived full-scale multi-horizon foil auditing. `collatz_conjecture_closed = False`.
- **Additional Barrier Modules (`Side B`):** **NO-GO** under `collatz-anti-treadmill` Pattern `#9`. Theorems `#616` to `#619` already anchor the sharpest universal theorems from this cycle inside the `842`-declaration (`619 + 223`) kernel-audited Lean 4 suite; `rust_sieve treadmill-audit` blocks redundant Side-B barrier cataloguing as `BlockedBarrierCataloguing`.
- **Consolidated Reusable Toolkit (`wall1_lab/`):** Round 15 unified all `55` `DE-0298` to `DE-0318` modules under `wall1_lab/overnight_common.py`, `wall1_lab/tree_code_features_ops.py`, and `OVERNIGHT_ROUND_REGISTRY` (`round_triage_common.py`): strictly `< 750` lines/file (`tree_code_evolution_engines.py`: `901 -> 486`, `unwrapped_poly_and_intgap.py`: `782 -> 734`, `tree_code_evolution.py`: `757 -> 738`), AST zero-loop, Python `3.9.6`-safe, `100%` `__init__.py` export parity (`1,716` `wall1_lab.__all__` / `1,797` `collatz_cbr.__all__`, `90` `*Analyzer` classes, `0` non-`HAS_*` collisions across all `55` modules), and uniform `BaseRoundTriageAnalyzer` / `BaseSymbolicTriageEngine` contracts.

<!-- APAF Bioinformatics | WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md | Approved | 2026-12-22 -->
