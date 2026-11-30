import CollatzLean.AdelicShortcutValBridge
import CollatzLean.StreamDropTree8M
import CollatzLean.StreamSieve16M
import CollatzLean.Convergent16M1000
import CollatzLean.SuperConvergentGoogol

namespace CollatzLean

/-!
# Phase 22E: Profinite `(ℤ/3^kℤ)ˣ` Iterated Tower Intertwining & `1.65 × 10¹⁰²` Cycle Synthesis

Unifies all five Phase 22 tracks (`StreamDropTree8M`, `StreamSieve16M`, `Convergent16M1000`,
`SuperConvergentGoogol`, and `ProfiniteStationarySynthesis`):

1. **`sumInt_projectMod3Pow`, `projectTowerMod3Pow_sumInt`, `stationary_eigenvector_projects_down_steps`:**
   Packages `projectMod3Pow_sumInt` and composes projections `projectTowerMod3Pow steps k` across
   arbitrary `steps` down the `(ℤ/3^kℤ)ˣ` profinite tower, preserving total mass and projecting
   any level-`(k + steps)` stationary left-eigenvector coherently to level `k`.
2. **`projectMod3Pow_intertwines_iterMatVecMul`:**
   Extends single-step matrix intertwining to arbitrary `t`-step iterated Markov pushforwards
   `iterMatVecMul (2 * 3^k) t (syracMatrixMod3Pow (k + 1))`.
3. **`syracuse_cycle_runs_and_carries_16m_floor` & `m_le_18_cycle_runs_and_carries_googol_floor`:**
   Combines `nontrivial_cycle_min_period_31733` (`o ≥ 12,276`) and
   `simons_de_weger_18_circuits_googol_bound` (`A ≥ 6.385 × 10¹⁰¹`) with Kummer's binary
   carry-run law to force:
   * **`7,181`** runs / **`24,552`** carries globally at `2^24`;
   * **`3.735 × 10¹⁰¹`** runs / **`1.277 × 10¹⁰²`** carries at `m ≤ 18`.
4. **`master_phase22_cycle_obstructions`:**
   Unified Phase 22 theorem across `2^24`, `p ≥ 31,733`, `10 ≤ popcount`, and the circuit period
   ladder `m ≤ 1,037 ⇒ 40,328`, `m ≤ 305 ⇒ 122,703`, `m ≤ 183 ⇒ 205,078`,
   `m ≤ 61 ⇒ 492,531`, and **`m ≤ 18 ⇒ 1.650675 × 10¹⁰²`**.
-/

/-- Multi-step profinite projection from `(ℤ/3^(k + steps)ℤ)ˣ` down to `(ℤ/3^kℤ)ˣ`. -/
def projectTowerMod3Pow : Nat → Nat → List Int → List Int
  | 0, _, v => v
  | steps + 1, k, v => projectMod3Pow k (projectTowerMod3Pow steps (k + 1) v)

/-- Signed total-mass preservation for `projectMod3Pow` (`∀ k ≥ 1`). -/
theorem sumInt_projectMod3Pow (k : Nat) (hk : 1 ≤ k) (v : List Int)
    (hv : v.length = 2 * 3 ^ k) :
    sumInt (projectMod3Pow k v) = sumInt v :=
  projectMod3Pow_sumInt k hk v hv

/-- Output length of multi-step profinite projection `projectTowerMod3Pow steps k v`. -/
theorem projectTowerMod3Pow_length :
    ∀ (steps k : Nat) (v : List Int),
      1 ≤ k → v.length = 2 * 3 ^ (k + steps - 1) →
      (projectTowerMod3Pow steps k v).length = 2 * 3 ^ (k - 1) := by
  intro steps
  induction steps with
  | zero =>
    intro k v _ hv
    simp only [projectTowerMod3Pow]
    simpa [Nat.add_zero] using hv
  | succ steps _ =>
    intro k v hk _
    simp only [projectTowerMod3Pow]
    exact projectMod3Pow_length k hk _

/-- Multi-step profinite mass preservation along `projectTowerMod3Pow steps k`. -/
theorem projectTowerMod3Pow_sumInt :
    ∀ (steps k : Nat) (v : List Int),
      1 ≤ k → v.length = 2 * 3 ^ (k + steps - 1) →
      sumInt (projectTowerMod3Pow steps k v) = sumInt v := by
  intro steps
  induction steps with
  | zero =>
    intro k v _ _
    rfl
  | succ steps ih =>
    intro k v hk hv
    have hv' : v.length = 2 * 3 ^ ((k + 1) + steps - 1) := by
      have hex : (k + 1) + steps - 1 = k + (steps + 1) - 1 := by omega
      rwa [hex]
    have hlen_sub : (projectTowerMod3Pow steps (k + 1) v).length = 2 * 3 ^ k := by
      have hl := projectTowerMod3Pow_length steps (k + 1) v (by omega) hv'
      have hs : k + 1 - 1 = k := by omega
      rwa [hs] at hl
    simp only [projectTowerMod3Pow]
    rw [projectMod3Pow_sumInt k hk _ hlen_sub, ih (k + 1) v (by omega) hv']

/-- Multi-step projective coherence for stationary left-eigenvectors across arbitrary `steps`:
    any stationary eigenvector of `syracMatrixMod3Pow (k + steps)` projects coherently under
    `projectTowerMod3Pow steps k` to a stationary eigenvector at level `k`. -/
theorem stationary_eigenvector_projects_down_steps :
    ∀ (steps k : Nat), 1 ≤ k → ∀ (v : List Int),
      v.length = 2 * 3 ^ (k + steps - 1) →
      matVecMul (2 * 3 ^ (k + steps - 1)) (syracMatrixMod3Pow (k + steps)) v =
        scaleVecNat (2 ^ (2 * 3 ^ (k + steps - 1)) - 1) v →
      matVecMul (2 * 3 ^ (k - 1)) (syracMatrixMod3Pow k) (projectTowerMod3Pow steps k v) =
        scaleVecNat (2 ^ (2 * 3 ^ (k - 1)) - 1) (projectTowerMod3Pow steps k v) := by
  intro steps
  induction steps with
  | zero =>
    intro k _ v _ hstat
    simp only [projectTowerMod3Pow]
    simpa [Nat.add_zero] using hstat
  | succ steps ih =>
    intro k hk v hv hstat
    have hv' : v.length = 2 * 3 ^ ((k + 1) + steps - 1) := by
      have hex : (k + 1) + steps - 1 = k + (steps + 1) - 1 := by omega
      rwa [hex]
    have hstat' :
        matVecMul (2 * 3 ^ ((k + 1) + steps - 1)) (syracMatrixMod3Pow ((k + 1) + steps)) v =
          scaleVecNat (2 ^ (2 * 3 ^ ((k + 1) + steps - 1)) - 1) v := by
      have he1 : (k + 1) + steps - 1 = k + (steps + 1) - 1 := by omega
      have he2 : (k + 1) + steps = k + (steps + 1) := by omega
      rwa [he1, he2]
    have hih := ih (k + 1) (by omega) v hv' hstat'
    have hs : k + 1 - 1 = k := by omega
    rw [hs] at hih
    have hlen_sub : (projectTowerMod3Pow steps (k + 1) v).length = 2 * 3 ^ k := by
      have hl := projectTowerMod3Pow_length steps (k + 1) v (by omega) hv'
      rwa [hs] at hl
    simp only [projectTowerMod3Pow]
    exact stationary_eigenvector_projects_down_all_mod_three_pow k hk
      (projectTowerMod3Pow steps (k + 1) v) hlen_sub hih

private theorem scaleRowInt_length_22e (c : Int) (r : List Nat) :
    (scaleRowInt c r).length = r.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => simp [scaleRowInt, ih]

private theorem addVecInt_length_22e (xs ys : List Int) (h : xs.length = ys.length) :
    (addVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases ys with
    | nil => simp at h
    | cons _ _ => simp only [addVecInt, List.length_cons] at h ⊢; rw [ih _ (by omega)]

private theorem matVecMul_length_22e (m : Nat) (W : List (List Nat)) (d : List Int)
    (hW : ∀ r ∈ W, r.length = m) :
    (matVecMul m W d).length = m := by
  induction W generalizing d with
  | nil => simp [matVecMul]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul]
    | cons c cs =>
      simp only [matVecMul]
      have hr : r.length = m := hW r (by simp)
      have hrs : ∀ u ∈ rs, u.length = m := fun u hu => hW u (by simp [hu])
      have hsc : (scaleRowInt c r).length = m := by rw [scaleRowInt_length_22e, hr]
      rw [addVecInt_length_22e _ _ (by rw [hsc, ih cs hrs]), hsc]

private theorem unitsMod3Pow_length_22e (k : Nat) (hk : 1 ≤ k) :
    (unitsMod3Pow k).length = 2 * 3 ^ (k - 1) := by
  have aux : ∀ q : Nat, ((List.range (3 * q)).filter (fun r => decide (r % 3 ≠ 0))).length = 2 * q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have h1 : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
      have h2 : 3 * q + 2 = (3 * q + 1) + 1 := by omega
      rw [h1, List.range_succ, List.filter_append, List.length_append,
          h2, List.range_succ, List.filter_append, List.length_append,
          List.range_succ, List.filter_append, List.length_append, ih]
      have hm0 : (3 * q) % 3 = 0 := by omega
      have hm1 : (3 * q + 1) % 3 = 1 := by omega
      have hm2 : (3 * q + 2) % 3 = 2 := by omega
      simp [hm0, hm1, hm2]
      omega
  unfold unitsMod3Pow
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      3 ^ k = 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := Nat.mul_comm _ 3
  rw [h3k, aux]

private theorem syracMatrixMod3Pow_row_len_22e (k : Nat) (hk : 1 ≤ k) :
    ∀ r ∈ syracMatrixMod3Pow k, r.length = 2 * 3 ^ (k - 1) := by
  intro r hr
  unfold syracMatrixMod3Pow at hr
  rw [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  unfold rowMod3Pow
  rw [List.length_map, unitsMod3Pow_length_22e k hk]

private theorem scaleVecNat_mul_22e (a b : Nat) (xs : List Int) :
    scaleVecNat a (scaleVecNat b xs) = scaleVecNat (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [scaleVecNat, ih, Int.natCast_mul, Int.mul_assoc]

private theorem scaleVecNat_addVecInt_22e (s : Nat) (xs ys : List Int) :
    scaleVecNat s (addVecInt xs ys) = addVecInt (scaleVecNat s xs) (scaleVecNat s ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addVecInt, scaleVecNat]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVecInt, scaleVecNat]
    | cons y ys =>
      simp only [addVecInt, scaleVecNat, List.cons.injEq, ih ys, and_true]
      rw [Int.mul_add]

private theorem scaleVecNat_scaleRowInt_22e (s : Nat) (c : Int) (r : List Nat) :
    scaleVecNat s (scaleRowInt c r) = scaleRowInt ((s : Int) * c) r := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [scaleRowInt, scaleVecNat, List.cons.injEq, ih, and_true]
    rw [Int.mul_assoc]

private theorem scaleVecNat_matVecMul_22e (m s : Nat) (W : List (List Nat)) (d : List Int) :
    scaleVecNat s (matVecMul m W d) = matVecMul m W (scaleVecNat s d) := by
  induction W generalizing d with
  | nil =>
    simp only [matVecMul]
    have aux : ∀ k, scaleVecNat s (List.replicate k 0) = List.replicate k 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, scaleVecNat, ihk]
    exact aux m
  | cons r rs ih =>
    cases d with
    | nil =>
      simp only [scaleVecNat, matVecMul]
      have aux : ∀ k, scaleVecNat s (List.replicate k 0) = List.replicate k 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => simp [List.replicate_succ, scaleVecNat, ihk]
      exact aux m
    | cons c cs =>
      simp only [scaleVecNat, matVecMul, scaleVecNat_addVecInt_22e,
                 scaleVecNat_scaleRowInt_22e, ih cs]

private theorem iterMatVecMul_scaleVecNat_22e (m t s : Nat) (W : List (List Nat)) (d : List Int) :
    iterMatVecMul m t W (scaleVecNat s d) = scaleVecNat s (iterMatVecMul m t W d) := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
    simp only [iterMatVecMul]
    rw [← scaleVecNat_matVecMul_22e, ih]

/-- Iterated Profinite Intertwining Theorem (`∀ k ≥ 1`, `∀ t`):
    for EVERY `3`-adic level `k ≥ 1`, EVERY step count `t`, and EVERY vector `v` on
    `(ℤ/3^(k+1)ℤ)ˣ`, projecting after `t` steps of `syracMatrixMod3Pow (k+1)` equals
    `syracMatrixMod3Pow k` iterated `t` times on `projectMod3Pow k v` scaled by
    `(mod3PowScaleFactor k) ^ t`. -/
theorem projectMod3Pow_intertwines_iterMatVecMul (k t : Nat) (hk : 1 ≤ k) (v : List Int)
    (hv : v.length = 2 * 3 ^ k) :
    projectMod3Pow k (iterMatVecMul (2 * 3 ^ k) t (syracMatrixMod3Pow (k + 1)) v) =
      scaleVecNat ((mod3PowScaleFactor k) ^ t)
        (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) (projectMod3Pow k v)) := by
  induction t generalizing v with
  | zero =>
    simp only [iterMatVecMul, Nat.pow_zero]
    have h1 : ∀ l : List Int, scaleVecNat 1 l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [scaleVecNat, ih]
    exact (h1 _).symm
  | succ t ih =>
    simp only [iterMatVecMul]
    have hlen_next :
        (matVecMul (2 * 3 ^ k) (syracMatrixMod3Pow (k + 1)) v).length = 2 * 3 ^ k := by
      have h := matVecMul_length_22e (2 * 3 ^ k) (syracMatrixMod3Pow (k + 1)) v
        (by
          have hr := syracMatrixMod3Pow_row_len_22e (k + 1) (by omega)
          have hs : k + 1 - 1 = k := by omega
          simpa [hs] using hr)
      exact h
    rw [ih _ hlen_next, projectMod3Pow_intertwines_syracMatrix k hk v hv,
        iterMatVecMul_scaleVecNat_22e, scaleVecNat_mul_22e]
    rw [Nat.pow_succ, Nat.mul_comm ((mod3PowScaleFactor k) ^ t) (mod3PowScaleFactor k)]

private theorem iterSyracuse_pos_22e (o x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse o x := by
  induction o generalizing x with
  | zero => exact hx
  | succ k ihk => exact ihk (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem syracuse_le_sumPopcount_22e (o x : Nat) (hx : 1 ≤ x) :
    o ≤ sumPopcountSyracuse o x := by
  induction o with
  | zero => exact Nat.zero_le 0
  | succ o ih =>
    have hpos : 1 ≤ iterSyracuse o x := iterSyracuse_pos_22e o x hx
    have hpop : 1 ≤ popcount (iterSyracuse o x) := by
      refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 1 ≤ popcount z) (iterSyracuse o x) ?_ hpos
      intro z ihz hz
      rw [popcount_step z (by omega)]
      rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
      · have := ihz (z / 2) (by omega) (by omega)
        omega
      · omega
    simp only [sumPopcountSyracuse, sumBelow] at ih ⊢
    omega

/-- Global `2^24` Cycle-Averaged Run & Carry Floor (`p ≥ 31,733`):
    every nontrivial Collatz cycle `(n, p)` must accumulate along its rotated odd Syracuse orbit
    at least **`7,181`** contiguous binary `1`-runs and **`24,552`** combined `×3`/halving
    carry-valuation steps. -/
theorem syracuse_cycle_runs_and_carries_16m_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      7181 ≤ sumOnesRuns (oddSteps p n) x ∧
      24552 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hodd, _, _⟩ := nontrivial_cycle_min_period_31733 n p hn hp hcyc hnontriv
  obtain ⟨x, hx_odd, hx_pos, hscyc, _, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_22e (oddSteps p n) x hx_pos
  exact ⟨x, hx_odd, hx_pos, hscyc, by omega, by omega⟩

/-- Googol-Scale Cycle-Averaged Run & Carry Floor (`m ≤ 18` Circuits):
    upgrades `m_le_18_cycle_runs_and_carries_eddington_floor` via
    `simons_de_weger_18_circuits_googol_bound` to at least:
    * **`3.735 × 10¹⁰¹`** contiguous binary `1`-runs;
    * **`1.277 × 10¹⁰²`** combined `×3`/halving carry-valuation steps. -/
theorem m_le_18_cycle_runs_and_carries_googol_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      373538557623235879951491493830369023262602303156251335580872100782311841930644526496570777956674573455 ≤
        sumOnesRuns (oddSteps p n) x ∧
      1277136970794096967443402793815914655370851062205178088232801784165744858014800052031977209980404068622 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_g, _, _⟩ :=
    simons_de_weger_18_circuits_googol_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_g
  obtain ⟨x, hx_odd, hx_pos, hscyc, _, _, _, hruns⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hscyc
  have hspop := syracuse_le_sumPopcount_22e (oddSteps p n) x hx_pos
  have h665_runs :
      665 * 373538557623235879951491493830369023262602303156251335580872100782311841930644526496570777956674573454 <
        665 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        665 * 373538557623235879951491493830369023262602303156251335580872100782311841930644526496570777956674573454 <
          389 * 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 + 1 := by
      decide
    have hm :
        389 * 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 + 1 ≤
          389 * oddSteps p n + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 389 hA_g) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      373538557623235879951491493830369023262602303156251335580872100782311841930644526496570777956674573455 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h665_runs
  have h2o : 2 * oddSteps p n ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    clear hA_g h665_runs hruns_lo hruns
    omega
  have h2A :
      1277136970794096967443402793815914655370851062205178088232801784165744858014800052031977209980404068622 =
        2 * 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 := by
    decide
  have hcar_lo :
      1277136970794096967443402793815914655370851062205178088232801784165744858014800052031977209980404068622 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    rw [h2A]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hA_g) h2o
  exact ⟨x, hx_odd, hx_pos, hscyc, hruns_lo, hcar_lo⟩

/-- Master Phase 22 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase21_cycle_obstructions` across all Phase 22 tracks:
    1. Every iterate obeys **`16,777,217 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**,
       **`val2 (collatzDrift p (T^j(n))) = val2 (T^j(n))`**, and **`3 ∤ oddPart (collatzDrift p (T^j(n)))`**;
    2. Global period **`31,733 ≤ p`** (`12,276 ≤ oddSteps p n ∧ 19,457 ≤ evenSteps p n`),
       Hamming weight **`10 ≤ popcount`**;
    3. Upgraded Phase 22 unimodular/Googol circuit period ladder:
       * `m ≤ 1,037 ⇒ p ≥ 40,328`
       * `m ≤ 305   ⇒ p ≥ 122,703`
       * `m ≤ 183   ⇒ p ≥ 205,078`
       * `m ≤ 61    ⇒ p ≥ 492,531`
       * `m ≤ 18    ⇒ p ≥ 1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947`. -/
theorem master_phase22_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 16777217 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      oddPart (collatzDrift p (iterCollatz j n)) % 3 ≠ 0) ∧
    (12276 ≤ oddSteps p n ∧ 19457 ≤ evenSteps p n ∧ 31733 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 1037 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 305 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 183 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 61 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤
        totalCollatzPeriodCircuits cs) := by
  have hm21 := master_phase21_cycle_obstructions n p hn hp hcyc hnontriv
  have h16m := nontrivial_cycle_all_ge_16777217 n p hn hp hcyc hnontriv
  have hp31 := nontrivial_cycle_min_period_31733 n p hn hp hcyc hnontriv
  refine ⟨?_, hp31, hm21.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨_, h3, hv2, hodd3⟩ := hm21.1 j
    exact ⟨h16m j, h3, hv2, hodd3⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_1037_circuits_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_305_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_183_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_61_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_18_circuits_googol_bound cs n hne hm hn hv hsc hnontriv).2.2

end CollatzLean
