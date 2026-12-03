# Lean 4 Formalisation Manifest (`krasikov-lagarias-reachability`)

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Root Target:** `KernelVerification` (`lake build` inside `krasikov-lagarias-reachability/lean4/`)
- **Audited Files:** 8 Lean 4 source files (`7` library modules under `KrasikovLagarias/` plus `KernelVerification.lean`)
- **Audited Principal Declarations:** 58 `#print axioms` checks (`54` core definitions/theorems + `4` pure-kernel `rfl` certificates)
- **Allowed Axiom Footprint:** `['Classical.choice', 'Quot.sound', 'propext']` (`zero sorryAx`, `zero Lean.ofReduceBool`)

## Module Inventory

| Module File | Scope | Principal Audited Declarations |
| :--- | :--- | :--- |
| `KrasikovLagarias/ExactTreeIdentities.lean` | Collatz shortcut `T`, `ReachesOne`, mod-$3^k$ doubling bijection, odd preimage injectivity & fiber partition | 26 |
| `KrasikovLagarias/MellinDualLPTheorem.lean` | Finite Dirichlet sums, radix-2 `BitTrie ℕ`, balanced `checkBinPowCap`, universal & sharded dual-LP theorem | 15 |
| `KrasikovLagarias/ZModSpectralDual.lean` | Track `R2.4`: self-contained `ZMod M` DFT & `parseval_zmodFT`, exact 0-th Fourier mode conservation, `α ∈ [1, 2]` spectral barrier, and symbolic `k₀ → k ≥ k₀` certificate lifting | 13 |
| `KrasikovLagarias/CertK2.lean` | Pure-kernel `rfl` certificate `reachesOne_count_k2_lower_bound` ($k = 2$, $M = 6$, $\alpha = 43/100$) | 1 |
| `KrasikovLagarias/CertK5.lean` | Pure-kernel `rfl` certificate `reachesOne_count_k5_lower_bound` ($k = 5$, $M = 162$, $\alpha = 73/100$) | 1 |
| `KrasikovLagarias/CertK8.lean` | Pure-kernel `rfl` certificate `reachesOne_count_k8_lower_bound` ($k = 8$, $M = 4374$, $\alpha = 4/5$) | 1 |
| `KrasikovLagarias/CertK9.lean` | Pure-kernel `rfl` certificate `reachesOne_count_k9_lower_bound` ($k = 9$, $M = 13122$, $\alpha = 81/100$) | 1 |
| `KernelVerification.lean` | Central `#check` and `#print axioms` harness across all 58 principal declarations | — |

<!-- APAF Bioinformatics | MANIFEST.md | Approved | 2026-12-03 -->
