import CollatzLean.HercherAllPairsCert

namespace CollatzLean

/-!
# Phase 51A-71: Kernel-Verified `2^71` `AllPairs` Certificates (`[72]`, `[85]`)

Parallel helper module containing the pure-kernel `decide` two-rise `AllPairs K S_max`
certificates for the `2^71` (`P = 5` / `m ≤ 95`) Hercher chain-of-minima elimination.

## References & Attribution
- Mathematical method: J. Simons & B. de Weger, *Acta Arithmetica* 117 (2005) (`simons-deweger2005`);
  C. Hercher, "There are no Collatz m-Cycles with m ≤ 91" (`hercher2022`);
  external sieve floor reference: D. Barina (`barina2021`).
- Lean 4 two-rise / `AllPairs` growth-table inspiration:
  J. Alick (`alick-lean`, `justinalick/collatz-m-cycles-101-lean`) and
  L. Marshall (`marshall-m-cycles`, `LeeMarshall1113/collatz-m-cycles`).
  Independent clean-room formalization in `CollatzLean` + `CollatzAnalytic` using
  `CollatzAnalytic.effectiveLaurent23_unconditional` (zero unproved transcendence axioms).
-/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 72 84` (`2^71` threshold 1, tier 0). -/
theorem allPairs72 : AllPairs 72 84 :=
  allPairs_of_hensel_cuts 72 84 3838525130290591395169 [36]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 120 125` (`2^71` threshold 1, tier 1). -/
theorem allPairs120 : AllPairs 120 125 :=
  allPairs_of_hensel_cuts 120 125 720953241671790300372346857830440865 [45, 85]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-verified `AllPairs 192 197` (`2^71` threshold 1, tier 2). -/
theorem allPairs192 : AllPairs 192 197 :=
  allPairs_of_hensel_cuts 192 197
    4511412119981716999287194484211335043379434123734673901825 [50, 100, 150]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
/-- Kernel-verified `AllPairs 306 313` (`2^71` threshold 1, tier 3). -/
theorem allPairs306 : AllPairs 306 313 :=
  allPairs_of_hensel_cuts 306 313
    1138198289197280762305110939987937678199816735652288291594050325306008386665252101932208761
    [50, 100, 150, 200, 255]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6400000 in
/-- Kernel-verified `AllPairs 488 495` (`2^71` threshold 1, tier 4). -/
theorem allPairs488 : AllPairs 488 495 :=
  allPairs_of_hensel_cuts 488 495
    426034827268466286573350713464929200953634783600554629861513829817308166543735740170030431172860370996936206871231416871976559908312985367553757409
    [50, 100, 150, 200, 250, 300, 350, 400, 445]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Kernel-verified `AllPairs 85 91` (`2^71` threshold 2, tier 0). -/
theorem allPairs85 : AllPairs 85 91 :=
  allPairs_of_hensel_cuts 85 91 7016970435230754453511547 [43]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-verified `AllPairs 137 143` (`2^71` threshold 2, tier 1). -/
theorem allPairs137 : AllPairs 137 143 :=
  allPairs_of_hensel_cuts 137 143 82180815573620586492856515376371694869195 [45, 90]
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-verified `AllPairs 219 223` (`2^71` threshold 2, tier 2). -/
theorem allPairs219 : AllPairs 219 223 :=
  allPairs_of_hensel_cuts 219 223
    230240994057556066477968327913587448787160760105183639508138571891 [50, 100, 150, 185]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3200000 in
/-- Kernel-verified `AllPairs 348 356` (`2^71` threshold 2, tier 3). -/
theorem allPairs348 : AllPairs 348 356 :=
  allPairs_of_hensel_cuts 348 356
    147352223457012209874703910704065265156379742152178346876574137900401251468660432947040370521958300317905
    [50, 100, 150, 200, 250, 300]
    (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6400000 in
/-- Kernel-verified `AllPairs 555 567` (`2^71` threshold 2, tier 4). -/
theorem allPairs555 : AllPairs 555 567 :=
  allPairs_of_hensel_cuts 555 567
    81753841108328030618044104778902417300252742949086947145674288855735306532224970156857314733915215359695205799857062101842923847430068177946903090010022973528132940723
    [50, 100, 150, 200, 250, 300, 350, 400, 450, 500]
    (by decide) (by decide) (by decide) (by decide)

end CollatzLean
