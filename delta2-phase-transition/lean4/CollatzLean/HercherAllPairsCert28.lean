import CollatzLean.HercherAllPairsCert

namespace CollatzLean

/-!
# Kernel-verified `AllPairs 39 45` (two-rise certificate for the `2^28` sieve-floor chain)

`allPairs39 : AllPairs 39 45` — for every circuit start with `x + 1 < 2 ^ 39`, two consecutive
circuits contribute at most `45` odd steps (certified by the `2`-adic Hensel enumeration
`allPairs_of_hensel_cuts`, pure-kernel `decide`, no reflection axioms).  It is the head link of
the `[(39, 45, 85), (85, 91, 137), …]` chain consumed by `ExcursionCascade28Pairs`.
-/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 39 45` (`(3^39)⁻¹ mod 2^39 = 403875615651`). -/
theorem allPairs39 : AllPairs 39 45 :=
  allPairs_of_hensel_cuts 39 45 403875615651 []
    (by decide) (by decide) (by decide) (by decide)

end CollatzLean
