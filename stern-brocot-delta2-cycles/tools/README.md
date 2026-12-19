# Carry-Ballot-Reciprocity (`CBR`) 7-Layer Collatz Research Workbench

A Python 3.9+ library and CLI workbench merging our four legacy Carry-Ballot-Reciprocity (`CBR`) diagnostic layers with Layers 5 to 7 (`collatz_cbr/wall1_lab/`), an immutable object-oriented, strictly loop-free, SymPy-powered Wall 1 research engine.

## 7-Layer Architecture

1. **Layer 1 (`carry-scan` / `orbit`)**: Splits each shortcut Collatz step identically as
   $$T(x) = T_0(x) + C_{\mathrm{exact}}(x),$$
   where $T_0$ is the carry-free $\mathbb{F}_2[t]$ map and $C_{\mathrm{exact}}(x) \ge 0$ captures binary carries, scanning $r$-bit carry-ripple maps $T_0, T_1, \dots, T_\infty$.
2. **Layer 2 (`orbit` + Lean `#550`, `#551`)**: Evaluates strict forward ballot-cone survival ($2^L < 3^{\mathrm{ones}(L)}$) in [UnifiedBallotConeCollatzReductionCore.lean](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean).
3. **Layer 3 (`walsh`)**: Computes the exact signed Walsh-Hadamard spectrum, signed cancellation mass, negative coefficient fraction, and Parseval $L^1$ norm across Hamming weight bands.
4. **Layer 4 (`sturmian` / `witt`)**: Measures adjacent-swap defect transitions modulo $D = 2^S - 3^m$ and Layer-2 Witt quotients modulo $p^2$.
5. **Layer 5 (`wall1_lab/models.py`, `symbolic.py`, `grid2d.py`)**: Immutable `@dataclass(frozen=True)` OOP domain hierarchy (`AffineMap`, `ShortcutMap`, `ParityWord`, `Orbit`, `Shell`, `Ghost`, `Verdict`), dual-mode `(x_0, c)`-homogeneity detector (`HomogeneityProbe`), and core 2D swap-grid / Bohr / carry-transducer primitives (`grid2d.py` + PEP 562 compat facade).
6. **Layer 6 (`wall1_lab/foil_gate.py`)**: Unified `23`/`24`/`26`-case 5-Foil & `16`-case Wu-horizon Adversarial Gate (`Hypothesis`, `FoilCase`, `FoilGate`, `FoilReport`, `build_extended_24_foil_gate`, `build_mod3_augmented_26_foil_gate`, `build_wu_horizon_foil_gate`) separating primitive ($\gcd(x_0, c) = 1$) from scaled Foil 1b (`3x - k`, `3x + 5k`), Foil 1c (`3x + 5`, `3x + 13`), Foil 1d (`x_0 = 1`, large positive `c`), Foil 2 (`5x + 1`), and Foil 3 (`nonEmptyTranslatedShells B`).
7. **Layer 7 (`21` Domain Libraries + `math_primitives.py` + `sprint_framework.py` + `44` Reusable Probe/Sprint Modules + `sprint_exports.py` under `wall1_lab/`)**:
   - **Shared Engines & Frameworks (`< 450L` each, AST zero-loop):** [`math_primitives.py`](./collatz_cbr/wall1_lab/math_primitives.py) (`FoilSystemSpec`, `TwoAdicSpectrumEngine`, `Lattice2DReducer`, `InformationMetrics`, `Base3BitOps`), [`sprint_framework.py`](./collatz_cbr/wall1_lab/sprint_framework.py) (`BarrierSprintProbe`, `Foil26BenchmarkRunner`, `mode_k_selector`), and [`cli_framework.py`](./collatz_cbr/cli_framework.py) (`AsciiTable`, `CliOutputEmitter`, `ArgSpec`, `SubcommandSpec`, `ProbeSubcommandSpec`, `CliCommandRegistry`).
   - **Domain Libraries (`< 960L` each, AST zero-loop, frozen `*Analyzer` facades):** [`grid2d.py`](./collatz_cbr/wall1_lab/grid2d.py), [`fourier_2adic.py`](./collatz_cbr/wall1_lab/fourier_2adic.py), [`harmonic_barriers.py`](./collatz_cbr/wall1_lab/harmonic_barriers.py), [`three_adic_ops.py`](./collatz_cbr/wall1_lab/three_adic_ops.py), [`spectral_operators.py`](./collatz_cbr/wall1_lab/spectral_operators.py), [`orbit_census.py`](./collatz_cbr/wall1_lab/orbit_census.py), [`msb_shadow_ops.py`](./collatz_cbr/wall1_lab/msb_shadow_ops.py), [`bilin_walsh_ops.py`](./collatz_cbr/wall1_lab/bilin_walsh_ops.py), [`peeling_mellin_ops.py`](./collatz_cbr/wall1_lab/peeling_mellin_ops.py), [`renorm_discrepancy_ops.py`](./collatz_cbr/wall1_lab/renorm_discrepancy_ops.py), [`toeplitz_sieve_slice_ops.py`](./collatz_cbr/wall1_lab/toeplitz_sieve_slice_ops.py), [`saddle_gowers_ultrametric_ops.py`](./collatz_cbr/wall1_lab/saddle_gowers_ultrametric_ops.py), [`target_benford_circuit_ops.py`](./collatz_cbr/wall1_lab/target_benford_circuit_ops.py), [`mahler_incidence_syracuse_ops.py`](./collatz_cbr/wall1_lab/mahler_incidence_syracuse_ops.py), [`burgess_kummer_complexity_ops.py`](./collatz_cbr/wall1_lab/burgess_kummer_complexity_ops.py), [`odd_jacobi_newton_ops.py`](./collatz_cbr/wall1_lab/odd_jacobi_newton_ops.py), [`signed_transport_zsigmondy_ops.py`](./collatz_cbr/wall1_lab/signed_transport_zsigmondy_ops.py), [`chang_pade_coalescence_ops.py`](./collatz_cbr/wall1_lab/chang_pade_coalescence_ops.py), [`haar_lattice_entropy_ops.py`](./collatz_cbr/wall1_lab/haar_lattice_entropy_ops.py), [`cascade_bhargava_supercrit_ops.py`](./collatz_cbr/wall1_lab/cascade_bhargava_supercrit_ops.py), [`wu_horizon_record_ops.py`](./collatz_cbr/wall1_lab/wu_horizon_record_ops.py).
   - **Stage 1–7 Probes (`#580`–`#593`):** `probes.py`, `determinant.py`, `ghosts.py`, `multi_cut.py`, `quiet_slabs.py`, `bohr_l2_sieve.py`, `upward_chain.py`, `quotient_chain.py`, `base32_probe.py`, `ballot_swap_trapezoid.py`, `carry_unwrap.py`, `farey_vertex_loud.py`, `vertical_base3_corridor.py`, `three_regime_k_invariant.py`, `transducer_twin_gap_k.py`, `coset_complex_diamond.py`, `transfer_coset.py`, `mellin_coset.py`.
   - **Zero-Lean Post-$L^2$ Falsification Sprints (`27` `BarrierSprintProbe` subclasses, `DE-0219`–`DE-0247`):** `post_l2_signed_sprint.py`, `bilinear_decoupling_sprint.py`, `convergent_lyapunov_sprint.py`, `ridout_halo_excision_sprint.py`, `dual_three_adic_transfer_sprint.py`, `full_halo_gauss_automaton_sprint.py`, `orbit_postnikov_bernstein_sprint.py`, `v3_lyapunov_syracuse_sprint.py`, `affine_spectral_shmerkin_sprint.py`, `signed_mellin_modp_backward_sprint.py`, `sobolev_sumproduct_return_sprint.py`, `vdc_vanderput_percolation_sprint.py`, `msb_vdc_shadow_sprint.py`, `bilin_walsh_shadow_sprint.py`, `peeling_mellin_shadow_sprint.py`, `renorm_discrepancy_sprint.py`, `toeplitz_sieve_slice_sprint.py`, `saddle_gowers_ultrametric_sprint.py`, `target_benford_circuit_sprint.py`, `mahler_incidence_syracuse_sprint.py`, `burgess_kummer_complexity_sprint.py`, `odd_jacobi_newton_sprint.py`, `signed_transport_zsigmondy_sprint.py`, `chang_pade_coalescence_sprint.py`, `haar_lattice_entropy_sprint.py`, `cascade_bhargava_supercrit_sprint.py`, `wu_horizon_record_sprint.py`.
   - **Modular CLI (`< 910L` each, loop-free):** `cli.py` router + `cli_framework.py` + `cli_legacy.py` + `cli_lab_core.py` + `cli_lab_sprints_a.py` + `cli_lab_sprints_b.py` + `cli_lab_sprints_c.py` + `cli_lab_sprints_d.py` + `cli_lab_sprints_e.py`.

### OOP Hierarchy Summary

```text
Legacy Layers 1-4 (collatz_cbr/*.py, strictly loop-free)
 ├─ CarryRippleMap -> OrbitTrace          core.py carry-ripple & ballot tracing
 ├─ CarryFiltrationAnalyzer               carry.py Layer 1 filtration & phase scans
 ├─ WalshSpectrumAnalyzer                 walsh.py Layer 3 signed FWHT spectra
 ├─ ChristoffelReciprocityAnalyzer        reciprocity.py Layer 4 Christoffel/Witt/Seam2B
 └─ 7 *LegacySuite classes                merged ballot/shell & Fourier/Bohr + 5 suites

Wall 1 Lab Layers 5-7 (collatz_cbr/wall1_lab/*.py)
 ├─ AffineMap (ABC) -> ShortcutMap(a, c)  3x+1, 3x-1, 3x-k, 3x+5k, 5x+1
 ├─ ParityWord / Orbit / Shell / Ghost    exact #564/#580 checkpoints & 2-adic ghosts
 ├─ TwoAdicSpectrumEngine / Lattice2DReducer / InformationMetrics / Base3BitOps
 ├─ 21 Domain *Analyzer frozen facades    (fourier_2adic .. wu_horizon_record)
 ├─ Hypothesis (ABC) -> FoilGate -> FoilReport (23/24/26-case 5-Foil & 16-case Wu-horizon Gate)
 ├─ Probe (ABC) -> BarrierSprintProbe (ABC) -> 27 Sprint *Probe subclasses
 └─ Foil26BenchmarkRunner                 shared 26-foil & non-periodic scan runner

Declarative CLI (collatz_cbr/cli_framework.py)
 └─ AsciiTable / CliOutputEmitter / ArgSpec / SubcommandSpec / ProbeSubcommandSpec / CliCommandRegistry
```

---

## Optional SymPy Virtual Environment

Legacy Layers 1 to 4 require only the Python 3.9+ standard library. Full symbolic algebra and SymPy `DomainMatrix` / Hermite Normal Form support are declared as an optional extra in [pyproject.toml](./pyproject.toml) and provisioned locally inside `.venv/` (gitignored):

```bash
python3 -m venv stern-brocot-delta2-cycles/tools/.venv
stern-brocot-delta2-cycles/tools/.venv/bin/pip install sympy numpy scipy
```

When SymPy is absent (system `python3`), `HAS_SYMPY` is `False` and `wall1_lab` falls back cleanly to exact `Fraction` rank arithmetic without breaking imports or non-SymPy tests.

---

## Quick Start

```bash
# Legacy Layers 1-4 diagnostics (zero dependencies)
python3 stern-brocot-delta2-cycles/tools/cbr.py orbit 27
python3 stern-brocot-delta2-cycles/tools/cbr.py report --bits 10

# Layer 5: Direction 1 dual-mode (x0, c) homogeneity & shifted-defect algebra
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab symbolic

# Layer 6: 5-Foil adversarial gate benchmark
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab foil-screen

# Layer 7: Determinant rank/valuations, multi-run ghost scans, multi-cut tower, & quiet-slab cofactors
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab det-rank --bits 6,8,10 --max-degree 5
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab det-val --bits 6,8,10,12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab ghost-scan --bits 2,3,4 --k-runs 1,2,3
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab multi-cut --bits 2,3,4,5,6 --k-max 6
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab quiet-slabs --bits 20,40,60,80,100
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bohr-l2 --bits 20,40,60,80,100 --conv-bits 10,12,14 [--unbounded-xi]
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bohr-3block --max-bits 27
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab ballot-trapezoid --max-p 50
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab carry-unwrap --max-bits 60
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab farey-loud --max-bits 60
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab vertical-base3 --max-bits 60 --c-thresh 16
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab three-regime --max-bits 72 --c-shell 24
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab twin-transducer --max-bits 72 --c-gap2 194
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab coset-diamond --max-bits 96 --max-diamond-bits 32
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab transfer-coset --max-fft-bits 16 --max-spike-bits 64 --l-max 6
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab mellin-coset --max-bits 16 --max-ham-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab post-l2-sprint --max-bits 16 --max-ballot-bits 14 --max-extinct-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bilinear-decoupling --max-bilin-n 16 --max-ballot-bits 14 --max-census-bits 16
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab convergent-sprint --max-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab ridout-halo --max-bits 16
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab dual-3adic --max-m 8 --max-bits 16 --max-ham-t 10
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab halo-gauss --max-bits 16 --max-auto-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab orbit-postnikov --max-bits 16 --max-ballot-l 14 --max-coal-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab v3-syracuse --max-bits 16 --max-m 8 --max-abc-bits 14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab affine-spectral --max-bits 14 --max-k 9 --max-post-bits 16 --max-lq-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab modp-backward --max-bits 16 --max-ballot-l 12 --max-up-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab sobolev-sumprod --max-bits 14 --max-sp-bits 14 --max-kras-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab vdc-vanderput --max-bits 14 --max-tp-bits 14 --max-perc-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab msb-shadow --max-bits 14 --max-msb-bits 14 --max-shadow-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bilin-walsh --max-bits 14 --max-d 4 --max-walsh-bits 14 --max-shadow-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab peeling-mellin --max-bits 14 --max-d 6 --max-ballot-bits 12 --max-shadow-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab renorm-discrepancy --max-bits 14 --max-ballot-bits 12 --max-census-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab toeplitz-sieve-slice --max-bits 14 --max-toeplitz-bits 10 --max-ballot-bits 12 --max-census-bits 14 --max-prime 53 --max-vslice-k 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab saddle-gowers-ultrametric --max-bits 12 --max-toeplitz-bits 10 --max-census-bits 14 --max-direct-u3-bits 8 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab target-benford-circuit --max-horizon-l 14 --max-bits 14 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab mahler-incidence-syracuse --max-bits 14 --max-mahler-k 8 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab burgess-kummer-complexity --max-bits 14 --max-ballot-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab odd-jacobi-newton --max-bits 14 --max-ballot-bits 12 --max-foil-bits 12 --fft-size 128
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab signed-transport-zsigmondy --max-bits 14 --max-ballot-bits 12 --max-foil-bits 12 --max-mult 21
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab chang-pade-coalescence --max-bits 14 --max-ballot-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab haar-lattice-entropy --max-bits 14 --max-ballot-bits 12 --max-foil-bits 12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab cascade-bhargava-supercrit --max-bits 12 --max-bhargava-l 10 --max-exact-l 14 --max-record-bits 10 --max-foil-bits 8
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab wu-horizon-record --max-foil-horizon 2000 --max-exact-l 20 --max-record-bits 17 --cmp-record-bits 15 --record-l-cap 600
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab upward-chain --bits 6,8,10,12,14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab quotient-chain --bits 2,3,4,5,6,7,8,9,10,11,12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab base32 --bits 8,10,12
```

---

## Functional Extension Recipes (`wall1_lab`)

All modules under `stern-brocot-delta2-cycles/tools/` (plus `scripts/zenodo_deposit.py`) enforce an AST-tested **zero-loops standard**: zero `for` statements, zero `while` statements, zero loop-emulating recursion, zero multi-clause or nested comprehensions, and zero private cross-module imports (`functools.reduce`, `itertools.accumulate`, `takewhile`, `combinations`, `map`, `filter`).

To add a custom Wall 1 hypothesis and screen it against all 5 foils:

```python
from collatz_cbr import FoilGate, Hypothesis, Orbit

class MyWall1Hypothesis(Hypothesis):
    @property
    def name(self) -> str:
        return "MyWall1Hypothesis"

    def applies(self, orbit: Orbit) -> bool:
        cp = orbit.checkpoints
        return orbit.map.a == 3 and cp["x0"] < (1 << 10) and orbit.in_strict_ballot

report = FoilGate.default().screen(MyWall1Hypothesis())
print(report.verdict, report.primitive_summary, report.scaled_summary)
```

To add a new zero-Lean sprint probe and CLI subcommand, subclass `BarrierSprintProbe` (implementing `default_config` and `run_audits`) and register a `ProbeSubcommandSpec` on `CliCommandRegistry`:

```python
from collatz_cbr.cli_framework import ArgSpec, CliCommandRegistry, ProbeSubcommandSpec
from collatz_cbr.wall1_lab.sprint_framework import BarrierSprintProbe

class MySprintProbe(BarrierSprintProbe):
    name = "MySprintProbe"

    def default_config(self):
        ...

    def run_audits(self, cfg):
        ...

spec = ProbeSubcommandSpec(
    name="my-sprint",
    help_text="Run MySprintProbe",
    args=(ArgSpec(("--max-bits",), {"type": int, "default": 12}),),
    config_factory=lambda ns: ...,
    probe_cls=MySprintProbe,
    printer=lambda payload: print(payload["verdict"]),
)
registry = CliCommandRegistry(specs=(spec.to_subcommand(),), dest_attr="lab_command")
```

---

## Running the Automated Tests (`66` Tests Across `tools/tests/`)

The suite lives modularly under [`tools/tests/`](./tests/) (`test_legacy_cbr.py`, `test_wall1_core.py`, `test_wall1_sprints_a.py`, `test_wall1_sprints_b.py`, `test_wall1_sprints_c.py`, `test_wall1_sprints_d.py`) and is re-exported cleanly through [test_collatz_cbr.py](./test_collatz_cbr.py):

```bash
# System Python 3.9+ (65 pass, 1 SymPy-only skip)
python3 -m unittest discover -s stern-brocot-delta2-cycles/tools -p 'test_collatz_cbr.py' -v

# Full .venv suite including SymPy DomainMatrix, HNF, OOP layer tests, and repo-wide AST zero-loop / <1,000L guardrails (66/66 pass)
stern-brocot-delta2-cycles/tools/.venv/bin/python -m unittest discover -s stern-brocot-delta2-cycles/tools -p 'test_collatz_cbr.py' -v
```

## Link to Lean 4 Formalisations

- **Layer 1 Carry Split, Carry-Free Zero-Divergence, & `r = 1` Single-Bit Extinction (`#552`–`#554`)**: [`CarryRippleFiltrationCore.lean`](../lean4/CollatzAnalytic/CarryRippleFiltrationCore.lean)
- **Layer 2 Unconditional Unified Ballot-Cone Reduction (`#550`, `#551`)**: [`UnifiedBallotConeCollatzReductionCore.lean`](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean) and [`MainTheorem.lean`](../lean4/MainTheorem.lean)
- **Layers 5–7 Companion Lean `#580` (`1`-Zero-Run Supercritical Evacuation & `3x + c` Shifted-Defect Algebra)**: [`SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean`](../lean4/CollatzAnalytic/SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean)
- **Layer 7 Companion Lean `#582` (Multi-Cut `2`-Adic/`3`-Adic Prefix Tower, `k = 2` Supercritical Evacuation, & Strict-Ballot `4`-Cut Horizon Ceiling)**: [`MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean`](../lean4/CollatzAnalytic/MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean)
- **Layer 7 Companion Lean `#583` (Odd-Quotient Run-Pair Recurrence, Universal Single-Shell Step Ceiling, Exponential-Horizon Upward Exit, & Two-Block `3`-Adic Bohr-Grid Injectivity)**: [`OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean`](../lean4/CollatzAnalytic/OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean)
- **Layer 7 Companion Lean `#584` (`3`-Block Zero-Wrap Bohr Buffer, Injective `(q, r)` Lifting, `2D`-Lattice Quiet-Slab Collinearity, & Universal Linear-in-`B` Zero-Run Evacuation)**: [`ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean`](../lean4/CollatzAnalytic/ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean)
- **Layer 7 Companion Lean `#585` (Even-Step Ballot Swap-Hypercube, Two-Window Trapezoid Transfer, Zero-`sqrt(B)` Conditioned Bridge Supermartingale, & Primitive-Ray Multiplicity)**: [`EvenStepBallotSwapTrapezoidSupermartingaleCore.lean`](../lean4/CollatzAnalytic/EvenStepBallotSwapTrapezoidSupermartingaleCore.lean) (paired with [`EvenStepBallotSwapAndTrapezoidTransferBase.lean`](../lean4/CollatzAnalytic/EvenStepBallotSwapAndTrapezoidTransferBase.lean))
- **Layer 7 Companion Lean `#586` (Carry-Quotient Unwrapping, Linear $\mathbb{Z}/2^k\mathbb{Z}$ Subset-Sum Collision Reduction, Ballot Survival Monotonicity, & Effective Iterated $3$-Adic Two-Logarithm)**: [`CarryQuotientUnwrapAndEffectiveTwoLogCore.lean`](../lean4/CollatzAnalytic/CarryQuotientUnwrapAndEffectiveTwoLogCore.lean) (paired with [`CarryQuotientUnwrapAndBallotMonotonicityBase.lean`](../lean4/CollatzAnalytic/CarryQuotientUnwrapAndBallotMonotonicityBase.lean))
- **Layer 7 Companion Lean `#587` (Universal Farey-Lifting All-Frequency Quiet-Slab Lock, Exact Ballot DP Log-Concavity, & Concrete Vertex-Loud Supermartingale)**: [`VertexLoudSupermartingaleAndAllFreqThinningCore.lean`](../lean4/CollatzAnalytic/VertexLoudSupermartingaleAndAllFreqThinningCore.lean) (paired with [`FareyLiftingQuietSlabBase.lean`](../lean4/CollatzAnalytic/FareyLiftingQuietSlabBase.lean) and [`FareyLiftingQuietSlabAndLogConcavityBase.lean`](../lean4/CollatzAnalytic/FareyLiftingQuietSlabAndLogConcavityBase.lean))
- **Layer 7 Companion Lean `#588` (2D Vertical Recurrence, Base-`3` Zero-Block Expansion, 2-Step Vertical Supermartingale, & Unconditional Left-of-Mode Log-Concave Corridor Closure)**: [`TwoStepVerticalSupermartingaleAndLeftModeCore.lean`](../lean4/CollatzAnalytic/TwoStepVerticalSupermartingaleAndLeftModeCore.lean) (paired with [`VerticalRecurrenceAndBaseThreeZeroBlockBase.lean`](../lean4/CollatzAnalytic/VerticalRecurrenceAndBaseThreeZeroBlockBase.lean) and [`LogConcavityKRootAndCorridorEscapeBase.lean`](../lean4/CollatzAnalytic/LogConcavityKRootAndCorridorEscapeBase.lean))
- **Layer 7 Companion Lean `#589` (`100%`-Frequency 3-Regime 2D Partition, Near-`1/2` Parity Collapse, Exact `4^L` Zero-Block Equality, Small-`γ` `K(s, j)` Conservation Law, `2 x 2` Lattice Collinearity, & Self-or-Child 2-Step Supermartingale)**: [`AllFrequencyThreeRegimeSupermartingaleCore.lean`](../lean4/CollatzAnalytic/AllFrequencyThreeRegimeSupermartingaleCore.lean) (paired with [`NearHalfParityAndExactFourPowZeroBlockBase.lean`](../lean4/CollatzAnalytic/NearHalfParityAndExactFourPowZeroBlockBase.lean) and [`SmallGammaKInvariantAndLatticeCollinearityBase.lean`](../lean4/CollatzAnalytic/SmallGammaKInvariantAndLatticeCollinearityBase.lean))
- **Layer 7 Companion Lean `#590` (Exact 2D Carry-Digit Transducer, `4`-State `Z_half` Even-Carry Propagation, `bad2_zv` `4`-Zero Collapse, Terminal `Z_V` Bezout Exclusion, Pythagorean Twin Pairing & Coupled Cross-Correlation Supermartingales, Unified Odd-Frequency Collinearity, Gap-`G` `K`-Persistence, & Jensen Diagonal Lower Bound)**: [`TwinGeometricMeanAndJensenDiagonalBarrierCore.lean`](../lean4/CollatzAnalytic/TwinGeometricMeanAndJensenDiagonalBarrierCore.lean) (paired with [`CarryDigitTransducerAndEndpointZVBase.lean`](../lean4/CollatzAnalytic/CarryDigitTransducerAndEndpointZVBase.lean) and [`PythagoreanTwinPairingAndGapKPersistenceBase.lean`](../lean4/CollatzAnalytic/PythagoreanTwinPairingAndGapKPersistenceBase.lean))
- **Layer 7 Companion Lean `#591` (Exact `v_2(a) <-> q_H` Mod-`4` Trichotomy, `Z_4 ⊂ Z_V` Collapse of `Z_half`, Backward `4^t` Zero-Carry Tower, `2^m`-Coset Cyclotomic Contraction & Supermartingales, `L`-Bit Fixed-Popcount `wordC mod 2^L` Injectivity & Cramér-Tilted Parseval Hierarchy, `2`-Step Complex Diamond Supermartingale, & Sharp Cosine Minorant `c_0 <= 1/2` / Unsigned `|cos|` Cauchy-Schwarz Barrier)**: [`CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean`](../lean4/CollatzAnalytic/CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean) (paired with [`DyadicValuationZeroCarryTowerAndCosetProductBase.lean`](../lean4/CollatzAnalytic/DyadicValuationZeroCarryTowerAndCosetProductBase.lean) and [`BlockWordCInjectivityAndComplexDiamondBase.lean`](../lean4/CollatzAnalytic/BlockWordCInjectivityAndComplexDiamondBase.lean))
- **Layer 7 Companion Lean `#592` (`1`-Step `2`-Adic Fourier Transfer Operator, Odd-Shell `L^2` Energy & Hamming-Slice Recurrence, Prefix-Rigid `wordC mod 2^(L-v)` + Zero-Loss `v = 1` Injectivity, `2^(L-v)`-Coset AM-GM Contraction, Global `L^4` `1 + (2p-1)^4 > 1` Barrier, & `r = 3^m` Archimedean Unwrapping Congruence)**: [`TransferOperatorCosetAMGMAndSpikeBarrierCore.lean`](../lean4/CollatzAnalytic/TransferOperatorCosetAMGMAndSpikeBarrierCore.lean) (paired with [`TwoAdicFourierTransferAndOddShellBase.lean`](../lean4/CollatzAnalytic/TwoAdicFourierTransferAndOddShellBase.lean) and [`BlockPrefixRigidityAndCosetAMGMBase.lean`](../lean4/CollatzAnalytic/BlockPrefixRigidityAndCosetAMGMBase.lean))
- **Layer 7 Companion Lean `#593` (Multiplicative LTE Additive-Multiplicative Coset Equivalence, `Q_{B,L}` Markov Contraction, Hamming Odd-Shell `choose B m` & `V_B` Twin Conservation / Binomial Saddle Cap, Dirichlet-Character Mellin Eigenvalue Diagonalisation, Low-Conductor Short Character Annihilation & Unconditional `91.82%` / `93.18%` Exponential Bit-Clearance, & Top-Shell Mellin-CS / Dyadic-Clone Barriers)**: [`MellinConductorShellAndTopShellBarrierCore.lean`](../lean4/CollatzAnalytic/MellinConductorShellAndTopShellBarrierCore.lean) (paired with [`MultiplicativeCosetAndMellinEigenvalueBase.lean`](../lean4/CollatzAnalytic/MultiplicativeCosetAndMellinEigenvalueBase.lean), [`HammingSliceOddShellAndVConservationBase.lean`](../lean4/CollatzAnalytic/HammingSliceOddShellAndVConservationBase.lean), [`DiscreteLogAndShortCharSumBase.lean`](../lean4/CollatzAnalytic/DiscreteLogAndShortCharSumBase.lean), and [`LowConductorAnnihilationAndCosetWindowBase.lean`](../lean4/CollatzAnalytic/LowConductorAnnihilationAndCosetWindowBase.lean))
- **Layer 7 Companion Lean `#594` (`Side A` Non-Closure Framing: Positive-Offset Cycle Ballot-Exit, `Foil 1d` Coupling, & `3x + c` Multiplicative Residue Dictionary)**: [`PositiveOffsetCycleExitAndResidueDictionaryCore.lean`](../lean4/CollatzAnalytic/PositiveOffsetCycleExitAndResidueDictionaryCore.lean) (paired with [`PositiveOffsetCycleExitAndFoil1dBase.lean`](../lean4/CollatzAnalytic/PositiveOffsetCycleExitAndFoil1dBase.lean))

<!-- APAF Bioinformatics | tools/README.md | Approved | 2026-12-19 -->
