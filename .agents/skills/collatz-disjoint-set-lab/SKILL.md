---
name: collatz-disjoint-set-lab
description: >-
  Reusable zero-loop OOP workbench, 5-check Wall 3 Q1 paper-gate, ansatz-family sunset ledger,
  and < 2 s Stage-0 instant falsifier for the Wall 3 disjoint-set, p-adic Kirchhoff, and
  Krasikov-Lagarias Bellman view of Collatz. Enforces four-regime phase discrimination
  ((3, 1) and (5, s_*(5)) unfrozen vs. (3, 2) and (5, 1) frozen) and Pattern #18 sunset rules.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-29 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "2.4.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Disjoint-Set & Wall 3 `Q1` Lab (`collatz-disjoint-set-lab`)

Use this skill alongside [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) and [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md) for all Wall 3 disjoint-set, $p$-adic Kirchhoff, Krasikov-Lagarias Bellman, and `Q1` ($\rho_*(3, 1) = 1$) investigations. Full `#389..#677` module table and CLI index: [wall3_module_and_cli_index.md](./references/wall3_module_and_cli_index.md).

> [!WARNING]
> **Two-Axis Evaluation & `Pattern #18` Scope:** **`15 / 103`** `Q1` families **`RETIRED`**, **`86`** at `1` kill, **`2`** (`W3-R20B`, `W3-R35C`) at `0`; **`SB #672..#709` & `PT #265..#304`** banked (`1,013` decls). Always report two separate axes: **(a) Conjecture-Closure** (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; honest cliff `T0 -> T2` / escaping `SB #677`) vs. **(b) Frontier-Yield** (tightening $\alpha_{\max}(\nu_{3, 1})$ `> 30 -> 2.1403 -> 1.8212`, stronger universal regimes such as polynomial-block `T0`, or live unexplained positive anomalies such as Wave 28's deep-cold escape). **`Pattern #18` retires exhausted ansatz families (e.g. Hour-1 `DE-0552`), NOT Wall 3 / `Q1` itself:** continue whenever Frontier Yield is positive and fresh non-retired mechanisms exist, while banning micro-lemma Lean bloat, finite-$k$ bumps, near-circular bootstraps, redundant barrier-only Lean files, and blind sweeps.

## 1. Deduplication & Retired `DE-0136..DE-0544` Guardrails

1. **Already proved unconditionally (do not re-prove):** `K_r` nilpotency, odd-`c` conjugacy, `#389` parity, and `DE-0136` corner growth (`#623..#628`); macro-chain and signed-weight algebra (`#629..#633`); `mod 2^b` KL LP collapse (`#634`); Fekete collapse and 4-way equivalence (`#638`); power scaling, strictness defect, Haar log-ratio, Doob `h`-transform, tower nilpotency, adjoint `M_B^{rev}`, Donsker-Varadhan zero-gap, truncated-geometric free-energy dichotomy, full-wrap policy independence, odometer isometry, ultrametric Coifman-Fefferman, `hbase` discharge of `#668` Thm `4c`, `(CV_0)/(WD_eps) => Q1` (`#653..#669`); rank-1 pullback conjugacy, mod-$p^{M-1}$ shear, pure-Jensen no-go, KP duality, and `tau` gap floors (`#670`, non-closing); and all-$\alpha \in (0, 1]$ `[2/7, 11/7]` Tree-Doubling, 2-branch cover $3(2^\alpha - 1) 2^{-6\alpha}$, sharpened parametric CF ($\alpha_0^{\mathrm{sharp}} = 2^{-q'} C_{\mathrm{RH}}^{-1/(q - 1)}$, $q_0 < -\log(1 - \alpha_0) / \log(2 / c_{\mathrm{lo}})$), sharp $\theta = 1$ Jensen defect floor, and `#657 + #658` shell conservation (`#671`, non-closing).
2. **Pre-`Q1` retired routes (`DE-0107..DE-0385`):** Lower-boundary truncated Krasikov LPs (`DE-0107`), `c_0 / w^beta` for $\beta < 0.81$ (`DE-0109..DE-0111`), Stage 3 $Q_{B-1}$ Hamming/Cordoba ratios (`DE-0332`), 1-step negative-moment contractions and Wiener `L^1` bounds (`DE-0333`), finite-`m` `T_min^(m)` bumps (`DE-0334`), finite-cutoff dual-weighted truncation (`DE-0337`), macro/subshift starvation amplification (`DE-0339..DE-0340`), `mod 2^b` KL LP refinement (`DE-0345`), `Q_B` `L^2`-mixing escape (`DE-0349`), capped escape `< 0.84` (`DE-0352`), and `DE-0376..DE-0385` (pointwise $\alpha$-antitonicity, $\kappa_B$ collapse, top-`3` locality, `1`-step telescoping, pointwise two-shift dominance, additive digit-pair potentials, naive unique ergodicity, `Phi_B_opt`, factor-free Holder, singular finite-`B` eigenmeasures).
3. **Retired & active Wall 3 `Q1` ansatz families (`wall3_q1_family_ledger.json`, `Pattern #18`, `15 / 105` `RETIRED`, `90` active):**
   - `W3-Q1-Sinkhorn-BottomLifting-FixedHorizon` (`RETIRED`, `DE-0386..DE-0391`): Sinkhorn collapse, bottom-digit lifting, `m = B` horizon saturation, `q_spread` circularity (`#660` Thm 6), fixed-constant $\rho_B$ monotonicity vacuity, and Kakutani sibling geometric overclaim.
   - `W3-Q1-ParentRatio-SiblingDecoupling` (`RETIRED`, `DE-0392..DE-0395`): `W(r_star) * avg_parent_ratio(r_star) -> 1` `Pattern #8` tautology, 2-sibling and stride/cousin Laplace decoupling failures, and unrestricted `sup_r TV -> 0` corner hijack.
   - `W3-Q1-TrackM2-TruncatedLinf` (`RETIRED`, `DE-0396..DE-0401`, `DE-0403`): sub-Kakutani single-path dominance, `eta = 0.20` `chi_3` non-decay, two-scale bad-set avoidance, fixed-`B` TV rebound, exact Cramer-Kakutani obstruction on $h_A^{(\eta)}$, `chi_p`-cancelled global $L^\infty$ failure, and isolated `N = 1` boundary-$s_{\mathrm{cut}}$ pinning on $D_A(\eta, \tau_*)$.
   - `W3-Q1-SwapGraph-ParityBias` (`RETIRED`, `DE-0402`, `DE-0404`, `DE-0405`): bounded `L_0 <= 3` swap-graph fragmentation, fixed-radius `3 * ord_p(2)` spectral decay with $\alpha$-blindness vs. frozen `p3_a2`, and `(A + s) mod ord_p(2)` parity bias wash-out by `A = 8`.
   - `W3-Q1-KC1b-L2-BadSet-Covering` (`RETIRED`, `DE-0406..DE-0407`): fixed-`K` multiplicity domains admit $y_*$-funnel/half-plane bad witnesses (`DE-0406`) and $L^2(\mathrm{Haar})$ Chebyshev cannot exclude measure-$p^{-A}$ residue `r_star` (`DE-0407`).
   - `W3-Q1-Primal-Thermodynamic-PolicyDV` (`RETIRED`, `DE-0408..DE-0409`): fixed-`k`/scalar-tilt raw DV bounds widen below $\rho_B$ (`DE-0408`), and $\pi_{B-1}$-invariant Sinkhorn circulations on $G_{\sigma_B^*}$ explode linearly to `22.44..26.76` KL (`DE-0409`).
   - `W3-Q1-MolchanLiu-LaplaceCascade` (`RETIRED`, `DE-0410`, `DE-0411`): backed non-closing `#668`, while single-step Zech high-conductor dispersion (`DE-0410`) and internal `(WD_eps)` transfer routes `M-1..M-3` (`DE-0411`) hit quantitative barriers.
   - `W3-Q1-UltrametricMuckenhoupt-OdometerCondVanishing` (`RETIRED`, `DE-0412`, `DE-0413`): banked unconditional non-closing `#669`, while `K-K1b` killed `E-1..E-3` (`DE-0412`) and outside-machinery falsifiers killed `C1-S1`, `C2-H1`, and `C3-P1` (`DE-0413`).
   - `W3-Q1-SymbolicPullbackElevation-JohnNirenberg` (`RETIRED`, `DE-0414`, `DE-0415`): Overnight B2 Attack I banked non-closing `#670`, while `W3-A2` (multi-step pullback AM-GM/Holder/Gram/`K`-packet elevation even with sharp prefactor $\eta^q (1 - \eta)^\delta$, `DE-0414`) and `W3-B2`/`W3-B3` (growing deep-cylinder $\mathrm{BMO}^-$ and finite-$M$ empty-set $\alpha_{\mathrm{eff}}(n) = 1.0$, `DE-0415`) failed `K-B2b`.
   - `W3-Strictness-AllAlphaCF-ShellLogDefect` (`RETIRED`, `DE-0416`, `DE-0417`): Overnight B3 Attack II banked non-closing `#671`, while `S1-B1` (martingale cross-term $X_M < 0$, mod-$p$ `#651` Parseval aliasing, and `ExactPrefixGood` $2^{(1 - \alpha) S}$ tail loss, `DE-0416`) and `S2-B` cap / `S2-C1` / `S2-C2` (linearly growing shell log-shift, `TV -> 1` per `DE-0385`, `KL(w_B || Haar)` `> 2x` `#664`'s cap, and flat $\mathbb{E}_{w_B}[\log(1 + R_B^{-1})]$ per `DE-0383`, `DE-0417`) failed `K-B3b`.
   - `W3-EXT-A`/`W3-EXT-B`/`W3-R6B` (`RETIRED`, `DE-0428..DE-0431`, `DE-0437/0439/0440`): coupled-sibling non-AM-GM, ultrametric `W_1`/Hellmann-Feynman circularity, and Doob-`k` susceptibility/Green-Kubo/Poisson-martingale limits (non-closing `SB #672` blueprint retained).
   - **Active (`1` kill each unless noted):** `W3-R6A` (`DE-0436`), `W3-R7A` (`DE-0438`), `W3-R11` (`DE-0441`), `W3-R15A` (`DE-0445`), `W3-R15B` (`DE-0446`), `W3-R16A` (`DE-0449`), `AffBranchPairing` (`DE-0450`), `W3-R17A..C` (`DE-0451..DE-0453`; `#674`), `W3-R18A/B` (`DE-0454..DE-0455`), `W3-R19A/B` (`DE-0456..DE-0457`), `W3-R20A` (`DE-0458`), `W3-R21` (`DE-0459`), `W3-R22A/B` (`DE-0460..DE-0461`), `W3-R23A/B` (`DE-0462..DE-0463`; `#677`), `W3-R24A` (`DE-0464`), `W3-R25A` (`DE-0466`), `W3-R26A..C` (`DE-0467..DE-0469`), `W3-R27` (`DE-0470`), `W3-R27B` (`DE-0471..DE-0473`), `W3-R28A/C/D/E` (`DE-0474,0476..0478`), `W3-R29A/B` (`DE-0479..0480`), `W3-R30A/B` (`DE-0482..0483`), `W3-R31A..C` (`DE-0485..0487`), `W3-R32A/B` (`DE-0488..0489`), `W3-R33A..C` (`DE-0491..0493`), `W3-R34A..C` (`DE-0494..0496`), `W3-R35A/B` (`DE-0497..0498`), `W3-R36A..C` (`DE-0500..0502`), `W3-R37A/B` (`DE-0503..0504`), `W3-R38A/B` (`DE-0505..0506`), `W3-R39A` (`DE-0507`), `W3-R40A` (`DE-0508`), `W3-R41A` (`DE-0510`), and `W3-R20B`/`W3-R35C` (`DE-0499`, `0` kills, empirical only).

## 2. Mandatory 5-Check Wall 3 `Q1` Paper-Gate & Four-Regime Foil Matrix

Wall 3 is $c$-blind (`klBellmanRadius_odd_c_eq_one`), so Wall 1's `3x - 1` gate does **not** apply. Screen every Wall 3 `Q1` proposal **before writing sweep code**:

| Regime | `(p, alpha)` | Phase | Proven Status | Gate Role |
| :--- | :--- | :--- | :--- | :--- |
| `p3_a1` | `(3, 1.0)` | unfrozen (left root) | open (`Q1`) | Target: mechanism must succeed |
| `p5_twin` | `(5, 0.65091864)` | unfrozen (left root) | open | Positive control: must also succeed |
| `p3_a2` | `(3, 2.0)` | frozen (right root) | $\rho_* < 1$ (`#650`) | Negative control: must fail (catches $\alpha$-blindness) |
| `p5_a1` | `(5, 1.0)` | frozen (right root) | $\mu < 39/40$ (`#666`) | Negative control: must fail |

**Five required checks enforced by `audit_disjoint_set_gate.py --mode q1-paper-gate`:**
1. **`family_sunset_ok` (`Pattern #18`):** `ansatz_family` must not be `RETIRED`, `< 2` consecutive kills, and `< 3` total kills (unless `override_counterexample` names a verified counterexample).
2. **`four_regime_ok`:** non-empty rationale for all four regimes plus `separates_alpha_at_fixed_prime: true` (blocks `DE-0404`).
3. **`operator_invariance_ok`:** if `restricts_domain: true`, requires `closed_operator_transfer_proved: true` and explicit `transfer_rationale`.
4. **`cramer_and_isolated_path_ok`:** explicit analytical survival against Cramer-Kakutani corner growth (`DE-0400`) and isolated `N = 1` boundary-$s_{\mathrm{cut}}$ paths (`DE-0396`, `DE-0403`).
5. **`non_tautology_and_linf_ok`:** not a `Pattern #8` tautology (`DE-0389`, `DE-0392`), and no global $L^\infty$ decay claim without explicit `r_max` control (`DE-0394`, `DE-0401`).
6. **`handle_redundancy_ok` (`0`-Bit Alarm, `proof_lab v0.3.0`):** pass `candidate_handles` + `--require-handle-check` (or `proof_lab handle-redundancy --regime p5_twin --candidate <H> --ledger references/wall3_q1_family_ledger.json`); exit `1` halts immediately unless overridden.

```bash
# Self-test all 3 gate modes (stage3, q1-paper-gate, q1-audit)
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py --self-test

# Pre-code Wall 3 Q1 paper-gate against live sunset ledger
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py \
  --mode q1-paper-gate --spec <scratch>/q1_candidate_spec.json

# Post-sweep 4-regime empirical audit
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py \
  --mode q1-audit --input <scratch>/q1_audit_output.json
```

## 3. Shared Primitives, 8-Model Symbolic-First OOP Suite, & `< 2 s` Stage-0 Instant Falsifier

Reuse `stern-brocot-delta2-cycles/tools/collatz_cbr/wall1_lab/disjoint_q1_primitives.py` (zero-loop, Python `3.9.6`-safe, `HAS_NUMPY`-guarded with pure-stdlib fallback; no `*Analyzer` suffix) instead of duplicating `kirchhoff_lam`, `coprime_mod_p`, `exact_cycle_sum_step_frac`, `pow2_cycle_np`, `solve_roll_cycle_np`, `q1_fwd_step_np`, `q1_trans_step_np`, `dirichlet_char_table_np`, `syracuse_rs_dp_np`, `enum_kesten_paths`, `eval_swap_graph_shell_np`, or `cramer_kakutani_profile`.

**Mandatory 8-Model Symbolic-First Wall 3 OOP Suite (SymPy pre-proof before sweeps):** `< 600`-line `RamBudgetSpec`-guarded modules:
1. `disjoint_padic_transfer_base.py`: `PadicTransferModel` ABC, `FourRegimeVerifier`, `PadicRegimeSpec`, `RamBudgetSpec`, `ord_p_2`, `exact_h0_seed_frac`.
2. `disjoint_odometer_ifs_models.py`: `OdometerPullbackSymbolicModel` (resolvent, pullback derivatives, `rfft`/`irfft`) and `KestenSelfSimilarIFSModel` (`s_sim`, `alpha_crit`).
3. `disjoint_strictness_defect_model.py`: `StrictnessDefectSymbolicModel` (`rpowDefectPhi`, `lambda_p` log-derivatives, Doob `delta_B`, `#671` `sharp_jensen_defect_floor`, `exact_shell_conservation_657_658_frac`).
4. `disjoint_symbolic_elevation_model.py`: `Rank1OdometerElevationModel` (`#670` `W3-C1` rank-1 pullback/shear, `W3-C2a` pure-Jensen `K_r`, `W3-B1` Kahane-Peyriere duality and `s_kp_exponent`, `W3-A3` `tau` gaps).
5. `disjoint_all_alpha_cf_model.py`: `AllAlphaCoifmanFeffermanModel` (`#671` `S1-A` all-$\alpha$ `[2/7, 11/7]` Tree-Doubling & `p3_two_branch_cmin`, `S1-B2` `cf_alpha_sharp`, `cf_layer_cake_q_star`, and RAM-guarded `empirical_rh_q_np`).
6. `disjoint_tropical_double_shift_model.py` (`438`L): `TropicalDoubleShiftSymbolicModel` (`SB #672`/`#673`, `R14` `S_0` cores, `p=7` `active_only=False` fix, `PT #262` `prime_radical(c)` & `(18,12,9)` witness).
7. `disjoint_conductor_cocycle_model.py` (`438`L): `ConductorFourierCocycleModel` (`SB #674` / `R17` conductor-raising Fourier cocycle, `p=7` multi-orbit support `n_orbits=2`, 5-regime `neg_kp_entropy` separation, `cocycle_max_err <= 9.99e-16`, zero `*Analyzer`).
8. `disjoint_subexp_min_bridge_model.py` (`359`L): `SubexpMinBridgeSymbolicModel` (`SB #675/#676` `cMinBranch`, `SubexpMin`/`PolyMin => Q1`, `#670` rank-1 odometer `argmin_r` oracle, `q1_s_sim_margin`).

```bash
# 10-model symbolic-first OOP preflight (< 20 s, model_count: 10, collatz_conjecture_closed: false)
python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-padic-symbolic-preflight --json
```

Before allocating any $\ge 3^{15}$ or $5^{10}$ array, also run `Wall3Q1FastScreener().run_stage0_preflight(eta=0.35, tau_star=0.25, max_ram_mb=2048.0, planned_prime=3, planned_power=15)` to check Cramer-Kakutani corner exponent $g(\eta)$, isolated `N = 1` / `s_min = s_cut` weight vs. `tau_*`, `(3, 1)` vs. `(3, 2)` $\alpha$-blindness, small-horizon 4-regime `min_h` separation, and `estimate_q1_array_ram_mb`.

## 4. Promotion, Sunset Cap, & Dead-End Logging Protocol

- **Live frontier (`2027-01-01`, `v1.88.0`):** `1,101 = 762 (SB) + 339 (PT)` Lean `v4.36.0` decls (`0` `sorryAx`/`native_decide`), `6/6` CI `--paranoid`, `DE-0001..DE-0682`, `AF-0001..AF-0007`, `79/168` `Q1` `RETIRED`, `collatz_conjecture_closed = false`.
- **Lean promotion gate:** Only promote a universal structural theorem after passing `q1-paper-gate`, `disjoint-padic-symbolic-preflight`, `Wall3Q1FastScreener`, `q1-audit` (or Stage 3 `5`-Foil gate), `proof_lab paper-gate` (where applicable), and `rust_sieve treadmill-audit` (`ApprovedForLean`).
- **Sunset enforcement:** Log every failed probe sequentially as `DE-XXXX` identically in both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors (`diff -u` exit `0`) and update `references/wall3_q1_family_ledger.json`. `current_consecutive_zero_lean_rounds = 0` (reset by non-closing `#670` and `#671`; strategy fork triggers at `>= 3` consecutive zero-Lean rounds).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-29 -->
