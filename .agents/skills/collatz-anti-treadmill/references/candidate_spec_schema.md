# `CandidateSpec` JSON Schema Reference (`collatz_invariant_sieve`)

Reference schema for authoring candidate JSON files passed to `collatz_invariant_sieve check <spec.json> [--record]`. The parser accepts either a single JSON object or a JSON array `[CandidateSpec, ...]`.

## Top-Level `CandidateSpec` Object

```json
{
  "family": "SHIFT_LATTICE_STENCIL | W2_RENORM_QUOTIENT | CARRY_DIGIT_POTENTIAL | W2_SYRACUSE_CARRY | MODULUS_CONGRUENCE | W2_PRIME_CRT | VOCAB_PROJECTION | LOCAL_LOOKAHEAD_LYAPUNOV",
  "ansatz_class": "short_unique_class_name",
  "ansatz_structure": { "operator": "...", "threshold": 1 },
  "ansatz_claim": "Human-readable universal claim being screened.",
  "kind": { "<VariantName>": { ... } }
}
```

## All 8 `CandidateKind` Variants

1. **`VocabProjection`** (Vocabulary separation across `Valid` vs `F1`, `F2`, `F3`):
   ```json
   {
     "VocabProjection": {
       "features": ["PeriodLength", "OnesCount", "PlusOneCarrySign", "MultiPrimeCrtObstruction"],
       "orbits_only_hull_test": false
     }
   }
   ```
   Allowed `VocabFeature` values: `PeriodLength`, `OnesCount`, `LengthMod6`, `OnesMod6`, `SlopeBin16`, `SignBlindSubcritical`, `MyhillDelta`, `MaxZeroRun`, `MaxOneRun`, `CyclicTransitions`, `PlusOneCarrySign`, `MultiPrimeCrtObstruction`.

2. **`ShiftLatticeStencil`** ($0 < |\sum_r c_r Q_{j+r}| < k \cdot \mathcal{D}$ on `{11010, 110}` ghosts):
   ```json
   { "ShiftLatticeStencil": { "coeffs": [1, -2, 1], "scale_k": 1 } }
   ```

3. **`W2RenormQuotientLaw`** (`RenormLawKind` tagged externally inside `law_kind`):
   - `FixedTapStencil4`: `{ "W2RenormQuotientLaw": { "law_kind": { "FixedTapStencil4": { "coeffs": [1, 0, -1, 1], "scale_k": 1 } } } }`
   - `BoundaryCongruenceFloor`: `{ "W2RenormQuotientLaw": { "law_kind": { "BoundaryCongruenceFloor": { "claimed_q_floor": 224, "transition_1_to_0": true } } } }`
   - `CoprimeOrbitMultiplicityFloor`: `{ "W2RenormQuotientLaw": { "law_kind": { "CoprimeOrbitMultiplicityFloor": { "mult_coeff_num": 1, "mult_coeff_den": 1 } } } }`

4. **`CarryDigitPotential`** (Stepwise Syracuse descent or exact $+1$ carry deficit):
   ```json
   {
     "CarryDigitPotential": {
       "a2": 1, "b3": 0, "bitlen_w": 0, "v2_w": 0,
       "carry_deficit_mode": true
     }
   }
   ```

5. **`W2SyracuseCarryLinear`** (Linear odd-step identity/inequality over $s_2(T_{\mathrm{odd}}(n)), s_2(n), v_2(n+1), v_2(3n+1), \mathrm{carries}_2$):
   ```json
   {
     "W2SyracuseCarryLinear": {
       "w_s2_next": 0, "w_s2_cur": 0, "w_v2_np1": 0, "w_v2_3np1": -1, "w_carries": 1,
       "rhs_const": -1,
       "require_equality": false
     }
   }
   ```

6. **`ModulusCongruence`** (Single modulus vs full dynamic $q \mid \mathcal{D}$ CRT):
   ```json
   { "ModulusCongruence": { "modulus": 11, "multi_prime_crt": false } }
   ```

7. **`W2PrimeSetCrt`** (Fixed finite prime subset vs dynamic divisor-coupled $P(w) = \{q \ge 5 : q \mid \mathcal{D}\}$):
   ```json
   { "W2PrimeSetCrt": { "fixed_primes": [5, 7, 11], "dynamic_divisor_mode": false } }
   ```

8. **`LocalLookaheadLyapunov`** (Bounded $k$-bit De Bruijn gauge potential, `2 <= window_bits <= 5`, `den > 0`):
   ```json
   {
     "LocalLookaheadLyapunov": {
       "window_bits": 4,
       "step0_num": -10, "step1_num": 6, "den": 10,
       "pair_bonus": [0, 0, 0, 0]
     }
   }
   ```

<!-- APAF Bioinformatics | candidate_spec_schema.md | Approved | 2026-12-03 -->
