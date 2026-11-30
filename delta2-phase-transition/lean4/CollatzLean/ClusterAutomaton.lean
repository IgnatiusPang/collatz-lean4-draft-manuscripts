import CollatzLean.PopcountFour
import CollatzLean.CycleCarryLaw

namespace CollatzLean

/-!
# Phase 13B: Symbolic Bit-Cluster Automaton & Global `popcount ≤ 5, 6` Cycle Obstructions

Extends `PopcountFour.lean` (`odd_popcount_le_four_escapes_or_reaches_one`,
`no_nontrivial_cycle_odd_popcount_le_four`) using a reflected Horner symbolic bit-cluster
automaton (`evalClusters`, `certifyCluster`, `certifyCluster_sound`):

1. `popFast` & `popFast_eq_popcount`: verified `O(log n)` binary Hamming weight (`popFuel 30`)
   for rapid kernel reduction inside `decide`.
2. `certifyCluster` & `certifyCluster_sound`: splits overlapping bit clusters (`c0 ≥ 2^gmin`),
   halves even bottom clusters, applies `3c + 1` with `×3` scaling to all upper clusters, and
   discharges disjoint clusters exceeding the target Hamming weight via `popcount_add_mul_two_pow`
   or concrete Collatz trajectories on merged singletons.
3. Unconditional global `popcount ≤ 5` and `popcount ≤ 6` cycle exclusions:
   - `odd_popcount_le_five_escapes_or_reaches_one` & `no_nontrivial_cycle_odd_popcount_le_five`
   - `odd_popcount_le_six_escapes_or_reaches_one` & `no_nontrivial_cycle_odd_popcount_le_six`
   Every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer containing at
   least **seven `1`-bits** in binary (`7 ≤ popcount x`).
-/

/-- Fuel-bounded `O(log n)` binary popcount helper for fast kernel evaluation. -/
def popFuel : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else popFuel k (n / 2) + n % 2

/-- Fast kernel-verified Hamming weight using 30 binary shifts below `2^30`. -/
def popFast (n : Nat) : Nat :=
  if n < 2 ^ 30 then popFuel 30 n else popcount n

private theorem popFuel_eq_popcount :
    ∀ (k n : Nat), n < 2 ^ k → popFuel k n = popcount n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rfl
    · have hne : n ≠ 0 := by omega
      simp only [popFuel, hne, ↓reduceIte]
      have hdiv_lt : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [ih (n / 2) hdiv_lt, popcount_step n hn_pos]

/-- Soundness of fast popcount: `popFast n = popcount n` for every `n : Nat`. -/
theorem popFast_eq_popcount (n : Nat) : popFast n = popcount n := by
  unfold popFast
  split
  · rename_i hlt
    exact popFuel_eq_popcount 30 n hlt
  · rfl

/-- Nested Horner evaluation of symbolic bit-clusters:
    `evalClusters c0 [(gmin1, c1), (gmin2, c2), ...] [g1, g2, ...] = c0 + 2^g1 * (c1 + 2^g2 * ...)`. -/
def evalClusters : Nat → List (Nat × Nat) → List Nat → Nat
  | c0, [], _ => c0
  | c0, (_, c1) :: rs, g :: gs => c0 + 2 ^ g * evalClusters c1 rs gs
  | c0, _ :: _, [] => c0

/-- Gap-lower-bound invariant for concrete gap widths `gs` matching symbolic bounds `rest`. -/
def ValidGaps : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | (gmin, _) :: rs, g :: gs => 1 ≤ gmin ∧ gmin ≤ g ∧ ValidGaps rs gs
  | _, _ => False

/-- Predicate checking that every cluster strictly fits inside the zero-carry gap to the next. -/
def isDisjoint : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | c0, (gmin, c1) :: rs => decide (c0 < 2 ^ gmin) && isDisjoint c1 rs

/-- Exact sum of Hamming weights across a disjoint symbolic cluster chain. -/
def sumClusterPop : Nat → List (Nat × Nat) → Nat
  | c0, [] => popFast c0
  | c0, (_, c1) :: rs => popFast c0 + sumClusterPop c1 rs

/-- Bump the minimum gap bound of the next upper cluster after merging two adjacent clusters. -/
def bumpHeadGap (d : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (gmin2, c2) :: rs2 => (d + gmin2, c2) :: rs2

/-- Find the lowest-index overlapping cluster pair (`c_i ≥ 2^gmin`) and split into
    its boundary-merge case (`g = gmin`) and widened-gap case (`gmin + 1 ≤ g`). -/
def splitOverlap : Nat → List (Nat × Nat) →
    Option ((Nat × List (Nat × Nat)) × (Nat × List (Nat × Nat)))
  | _, [] => none
  | c0, (gmin, c1) :: rs =>
    if c0 < 2 ^ gmin then
      match splitOverlap c1 rs with
      | none => none
      | some ((c1A, rsA), (c1B, rsB)) =>
        some ((c0, (gmin, c1A) :: rsA), (c0, (gmin, c1B) :: rsB))
    else
      some ((c0 + 2 ^ gmin * c1, bumpHeadGap gmin rs), (c0, (gmin + 1, c1) :: rs))

/-- Scale all upper cluster coefficients by `3` when applying `3n + 1` to an odd bottom cluster. -/
def mul3Clusters : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (gmin, c) :: rs => (gmin, 3 * c) :: mul3Clusters rs

/-- Concrete Collatz orbit check verifying either reaching `1` or hitting `targetPop ≤ popcount`. -/
def reachesOneOrTarget : Nat → Nat → Nat → Bool
  | 0, targetPop, n => decide (n = 1) || decide (targetPop ≤ popFast n)
  | k + 1, targetPop, n =>
    if n = 1 then true
    else if targetPop ≤ popFast n then true
    else reachesOneOrTarget k targetPop (collatzStep n)

/-- Reflected symbolic bit-cluster automaton proving that every valuation either reaches `1`
    or exceeds `targetPop` in binary Hamming weight. -/
def certifyCluster : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, targetPop, c0, [] => reachesOneOrTarget 400 targetPop c0
  | 0, targetPop, c0, rest =>
    isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop c0 rest)
  | _ + 1, targetPop, c0, [] => reachesOneOrTarget 400 targetPop c0
  | fuel + 1, targetPop, c0, (gmin1, c1) :: rs =>
    let rest := (gmin1, c1) :: rs
    if isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop c0 rest) then
      true
    else
      match splitOverlap c0 rest with
      | some ((cA, rsA), (cB, rsB)) =>
        certifyCluster fuel targetPop cA rsA && certifyCluster fuel targetPop cB rsB
      | none =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyCluster fuel targetPop (c0 / 2) ((gmin1 - 1, c1) :: rs)
          else
            certifyCluster fuel targetPop (c0 / 2 + c1) rs &&
            certifyCluster fuel targetPop (c0 / 2) ((1, c1) :: rs)
        else
          certifyCluster fuel targetPop (3 * c0 + 1) (mul3Clusters rest)

private theorem reachesOneOrTarget_sound :
    ∀ (k targetPop n : Nat), reachesOneOrTarget k targetPop n = true →
      (∃ m, iterCollatz m n = 1) ∨ (∃ m, targetPop ≤ popcount (iterCollatz m n)) := by
  intro k
  induction k with
  | zero =>
    intro targetPop n h
    simp only [reachesOneOrTarget, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hpop
    · exact Or.inl ⟨0, rfl⟩
    · rw [popFast_eq_popcount] at hpop
      exact Or.inr ⟨0, hpop⟩
  | succ k ih =>
    intro targetPop n h
    simp only [reachesOneOrTarget] at h
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨0, rfl⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases hp : targetPop ≤ popFast n
      · rw [popFast_eq_popcount] at hp
        exact Or.inr ⟨0, hp⟩
      · simp only [hp, ↓reduceIte] at h
        rcases ih targetPop (collatzStep n) h with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m + 1, by simpa [iterCollatz] using hm⟩
        · exact Or.inr ⟨m + 1, by simpa [iterCollatz] using hm⟩

private theorem disjoint_popcount_eq :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjoint c0 rest = true → ValidGaps rest gs →
      popcount (evalClusters c0 rest gs) = sumClusterPop c0 rest := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv
    cases gs with
    | nil =>
      simp only [evalClusters, sumClusterPop]
      exact (popFast_eq_popcount c0).symm
    | cons _ _ => cases hv
  | cons p rs ih =>
    intro c0 gs hdisj hv
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨_, hgmin, hv_rs⟩ := hv
      simp only [isDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      obtain ⟨hc0_lt, hdisj_rs⟩ := hdisj
      have hpow_le : 2 ^ gmin ≤ 2 ^ g := two_pow_mono_le hgmin
      have hc0_lt_g : c0 < 2 ^ g := Nat.lt_of_lt_of_le hc0_lt hpow_le
      simp only [evalClusters, sumClusterPop]
      rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_lt_g]
      rw [ih c1 gs' hdisj_rs hv_rs, popFast_eq_popcount c0, Nat.add_comm]

private theorem evalClusters_merge_head (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
    (gs : List Nat) (hv : ValidGaps rs gs) :
    ∃ gs', ValidGaps (bumpHeadGap gmin rs) gs' ∧
      c0 + 2 ^ gmin * evalClusters c1 rs gs =
        evalClusters (c0 + 2 ^ gmin * c1) (bumpHeadGap gmin rs) gs' := by
  cases rs with
  | nil =>
    cases gs with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons _ _ => cases hv
  | cons p2 rs2 =>
    rcases p2 with ⟨gmin2, c2⟩
    cases gs with
    | nil => cases hv
    | cons g2 gs2 =>
      obtain ⟨hg2_pos, hg2_le, hv2⟩ := hv
      refine ⟨(gmin + g2) :: gs2, ⟨by omega, by omega, hv2⟩, ?_⟩
      simp only [bumpHeadGap, evalClusters]
      rw [Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc (2 ^ gmin) (2 ^ g2), Nat.add_assoc]

private theorem splitOverlap_sound :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat)
      (cA : Nat) (rsA : List (Nat × Nat)) (cB : Nat) (rsB : List (Nat × Nat)),
      splitOverlap c0 rest = some ((cA, rsA), (cB, rsB)) →
      ValidGaps rest gs →
      (∃ gsA, ValidGaps rsA gsA ∧ evalClusters c0 rest gs = evalClusters cA rsA gsA) ∨
      (∃ gsB, ValidGaps rsB gsB ∧ evalClusters c0 rest gs = evalClusters cB rsB gsB) := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs cA rsA cB rsB hs _
    simp [splitOverlap] at hs
  | cons p rs ih =>
    intro c0 gs cA rsA cB rsB hs hv
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨hg_pos, hg_le, hv_rs⟩ := hv
      simp only [splitOverlap] at hs
      by_cases hc0 : c0 < 2 ^ gmin
      · simp only [hc0, ↓reduceIte] at hs
        cases hsub : splitOverlap c1 rs with
        | none => simp [hsub] at hs
        | some pair =>
          rcases pair with ⟨⟨c1A, rs1A⟩, ⟨c1B, rs1B⟩⟩
          simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
          rcases ih c1 gs' c1A rs1A c1B rs1B hsub hv_rs with
            ⟨gsA, hvA, heqA⟩ | ⟨gsB, hvB, heqB⟩
          · exact Or.inl ⟨g :: gsA, ⟨hg_pos, hg_le, hvA⟩, by simp only [evalClusters, heqA]⟩
          · exact Or.inr ⟨g :: gsB, ⟨hg_pos, hg_le, hvB⟩, by simp only [evalClusters, heqB]⟩
      · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hs
        rcases Nat.lt_or_ge gmin g with hgt | hle
        · exact Or.inr ⟨g :: gs', ⟨by omega, by omega, hv_rs⟩, rfl⟩
        · have hgeq : g = gmin := by omega
          have ⟨gs', hv', heq'⟩ := evalClusters_merge_head c0 gmin c1 rs gs' hv_rs
          rw [hgeq]
          exact Or.inl ⟨gs', hv', heq'⟩

private theorem evalClusters_mul3 :
    ∀ (rs : List (Nat × Nat)) (c : Nat) (gs : List Nat),
      ValidGaps rs gs →
      ValidGaps (mul3Clusters rs) gs ∧
      3 * evalClusters c rs gs = evalClusters (3 * c) (mul3Clusters rs) gs := by
  intro rs
  induction rs with
  | nil =>
    intro c gs hv
    cases gs with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => cases hv
  | cons p rs ih =>
    intro c gs hv
    rcases p with ⟨gmin, c1⟩
    cases gs with
    | nil => cases hv
    | cons g gs' =>
      obtain ⟨hpos, hle, hv_rs⟩ := hv
      obtain ⟨ih_v, ih_eq⟩ := ih c1 gs' hv_rs
      refine ⟨⟨hpos, hle, ih_v⟩, ?_⟩
      simp only [mul3Clusters, evalClusters]
      rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g), ih_eq]

private theorem evalClusters_even_halve (c0 : Nat) (g1 : Nat) (c1 : Nat)
    (rs : List (Nat × Nat)) (gs' : List Nat) (hc0_even : c0 % 2 = 0) (hg1 : 1 ≤ g1) :
    collatzStep (c0 + 2 ^ g1 * evalClusters c1 rs gs') =
      c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' := by
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hq_eq :
      c0 + 2 ^ g1 * evalClusters c1 rs gs' =
        c0 + 2 * (2 ^ (g1 - 1) * evalClusters c1 rs gs') := by
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
  have hev : (c0 + 2 ^ g1 * evalClusters c1 rs gs') % 2 = 0 := by
    rw [hq_eq]
    omega
  unfold collatzStep
  simp only [hev, ↓reduceIte]
  rw [hq_eq]
  omega

private theorem evalClusters_odd_step (c0 : Nat) (gmin1 c1 : Nat)
    (rs : List (Nat × Nat)) (g1 : Nat) (gs' : List Nat)
    (hc0_odd : c0 % 2 = 1) (hv : ValidGaps ((gmin1, c1) :: rs) (g1 :: gs')) :
    ValidGaps (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') ∧
    collatzStep (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
      evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') := by
  obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
  obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3 rs c1 gs' hv_rs
  have h2g1 : 2 ^ g1 = 2 ^ (g1 - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hodd : (c0 + 2 ^ g1 * evalClusters c1 rs gs') % 2 ≠ 0 := by
    rw [h2g1, Nat.mul_comm (2 ^ (g1 - 1)) 2, Nat.mul_assoc]
    omega
  refine ⟨⟨hg1_pos, hg1_le, h3_v⟩, ?_⟩
  simp only [evalClusters, mul3Clusters]
  unfold collatzStep
  simp only [hodd, ↓reduceIte]
  rw [Nat.mul_add, Nat.mul_left_comm 3 (2 ^ g1), h3_eq]
  omega

/-- Soundness of the Reflected Symbolic Bit-Cluster Automaton:
    every symbolic tree certified by `certifyCluster` proves that every concrete instantiation
    satisfying `ValidGaps` either reaches `1` or reaches binary Hamming weight `≥ targetPop`. -/
theorem certifyCluster_sound :
    ∀ (fuel targetPop c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat),
      certifyCluster fuel targetPop c0 rest = true →
      ValidGaps rest gs →
      (∃ k, iterCollatz k (evalClusters c0 rest gs) = 1) ∨
      (∃ k, targetPop ≤ popcount (iterCollatz k (evalClusters c0 rest gs))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro targetPop c0 rest gs hcert hv
    cases rest with
    | nil =>
      cases gs with
      | nil => exact reachesOneOrTarget_sound 400 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      simp only [certifyCluster, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨hdisj, hpop⟩ := hcert
      have heq := disjoint_popcount_eq (p :: rs) c0 gs hdisj hv
      exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
  | succ fuel ih =>
    intro targetPop c0 rest gs hcert hv
    cases rest with
    | nil =>
      cases gs with
      | nil => exact reachesOneOrTarget_sound 400 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      rcases p with ⟨gmin1, c1⟩
      simp only [certifyCluster] at hcert
      by_cases hbase : (isDisjoint c0 ((gmin1, c1) :: rs) &&
          decide (targetPop ≤ sumClusterPop c0 ((gmin1, c1) :: rs))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
        have heq := disjoint_popcount_eq ((gmin1, c1) :: rs) c0 gs hbase.1 hv
        exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
      · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hcert
        cases hsp : splitOverlap c0 ((gmin1, c1) :: rs) with
        | some pair =>
          rcases pair with ⟨⟨cA, rsA⟩, ⟨cB, rsB⟩⟩
          simp only [hsp, Bool.and_eq_true] at hcert
          rcases splitOverlap_sound ((gmin1, c1) :: rs) c0 gs cA rsA cB rsB hsp hv with
            ⟨gsA, hvA, heqA⟩ | ⟨gsB, hvB, heqB⟩
          · rw [heqA]
            exact ih targetPop cA rsA gsA hcert.1 hvA
          · rw [heqB]
            exact ih targetPop cB rsB gsB hcert.2 hvB
        | none =>
          simp only [hsp] at hcert
          cases gs with
          | nil => cases hv
          | cons g1 gs' =>
            obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
            rcases Nat.mod_two_eq_zero_or_one c0 with hc0_ev | hc0_odd
            · have hbeq : (c0 % 2 == 0) = true := beq_iff_eq.mpr hc0_ev
              simp only [hbeq, ↓reduceIte] at hcert
              have hstep :
                  collatzStep (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                    c0 / 2 + 2 ^ (g1 - 1) * evalClusters c1 rs gs' :=
                evalClusters_even_halve c0 g1 c1 rs gs' hc0_ev (by omega)
              by_cases hg2 : 2 ≤ gmin1
              · simp only [hg2, ↓reduceIte] at hcert
                have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                rcases ih targetPop (c0 / 2) ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') hcert hv_next with
                  ⟨k, hk⟩ | ⟨k, hk⟩
                · refine Or.inl ⟨k + 1, ?_⟩
                  simp only [iterCollatz, hstep]
                  exact hk
                · refine Or.inr ⟨k + 1, ?_⟩
                  simp only [iterCollatz, hstep]
                  exact hk
              · simp only [hg2, ↓reduceIte, Bool.and_eq_true] at hcert
                rcases Nat.lt_or_ge g1 2 with hg1_lt | hg1_ge2
                · have hg1_eq : g1 = 1 := by omega
                  have hsub0 : g1 - 1 = 0 := by omega
                  have hstep1 :
                      collatzStep (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
                        evalClusters (c0 / 2 + c1) rs gs' := by
                    rw [hstep, hsub0, Nat.pow_zero, Nat.one_mul]
                    cases rs with
                    | nil =>
                      cases gs' with
                      | nil => rfl
                      | cons _ _ => cases hv_rs
                    | cons p2 rs2 =>
                      cases gs' with
                      | nil => cases hv_rs
                      | cons g2 gs2 =>
                        simp only [evalClusters]
                        omega
                  rcases ih targetPop (c0 / 2 + c1) rs gs' hcert.1 hv_rs with
                    ⟨k, hk⟩ | ⟨k, hk⟩
                  · refine Or.inl ⟨k + 1, ?_⟩
                    simp only [iterCollatz, hstep1]
                    exact hk
                  · refine Or.inr ⟨k + 1, ?_⟩
                    simp only [iterCollatz, hstep1]
                    exact hk
                · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                    ⟨by omega, by omega, hv_rs⟩
                  rcases ih targetPop (c0 / 2) ((1, c1) :: rs) ((g1 - 1) :: gs') hcert.2 hv_next with
                    ⟨k, hk⟩ | ⟨k, hk⟩
                  · refine Or.inl ⟨k + 1, ?_⟩
                    simp only [iterCollatz, hstep]
                    exact hk
                  · refine Or.inr ⟨k + 1, ?_⟩
                    simp only [iterCollatz, hstep]
                    exact hk
            · have hbeq : (c0 % 2 == 0) = false := by
                have hne : c0 % 2 ≠ 0 := by omega
                exact beq_false_of_ne hne
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              obtain ⟨hv_next, hstep⟩ :=
                evalClusters_odd_step c0 gmin1 c1 rs g1 gs' hc0_odd ⟨hg1_pos, hg1_le, hv_rs⟩
              rcases ih targetPop (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                  (g1 :: gs') hcert hv_next with ⟨k, hk⟩ | ⟨k, hk⟩
              · refine Or.inl ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk
              · refine Or.inr ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk

/-- Canonical Horner Bit-Cluster Decomposition:
    every odd integer `x` with `popcount x = k + 1` decomposes into `k` strictly positive gaps
    over unit singleton clusters `[(1, 1), ..., (1, 1)]`. -/
theorem odd_popcount_horner_decomp :
    ∀ (k x : Nat), x % 2 = 1 → popcount x = k + 1 →
      ∃ gs : List Nat,
        ValidGaps (List.replicate k (1, 1)) gs ∧
        x = evalClusters 1 (List.replicate k (1, 1)) gs := by
  intro k
  induction k with
  | zero =>
    intro x hx hpop
    obtain ⟨a, ha⟩ := (popcount_eq_one_iff x).mp hpop
    cases a with
    | zero =>
      subst ha
      exact ⟨[], trivial, rfl⟩
    | succ a' =>
      rw [ha, Nat.pow_succ, Nat.mul_comm] at hx
      omega
  | succ k ih =>
    intro x hx hpop
    have hdiv_pos : 1 ≤ x / 2 := by
      rcases Nat.eq_zero_or_pos (x / 2) with h0 | hpos
      · have hx1 : x = 1 := by omega
        subst hx1
        rw [popcount_one] at hpop
        omega
      · exact hpos
    let v := val2 (x / 2)
    let y := oddPart (x / 2)
    have hfac : 2 ^ v * y = x / 2 := two_pow_val2_mul_oddPart (x / 2) hdiv_pos
    have hy_odd : y % 2 = 1 := oddPart_odd (x / 2) hdiv_pos
    have hx_eq : x = 1 + 2 ^ (v + 1) * y := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, hfac]
      omega
    have hpop_div : popcount (x / 2) = k + 1 := by
      have hx2 : x = 2 * (x / 2) + 1 := by omega
      rw [hx2, popcount_two_mul_add_one] at hpop
      omega
    have hy_pop : popcount y = k + 1 := by
      dsimp [y]
      rw [popcount_oddPart, hpop_div]
    obtain ⟨gs', hv', hy_eq⟩ := ih y hy_odd hy_pop
    refine ⟨(v + 1) :: gs', ⟨by omega, by omega, hv'⟩, ?_⟩
    simp only [List.replicate_succ, evalClusters]
    rw [← hy_eq]
    exact hx_eq

set_option maxRecDepth 20000 in
private theorem pop5_cert :
    certifyCluster 70 6 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 20000 in
private theorem pop6_cert_g1_eq_1 :
    certifyCluster 80 7 3 [(2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 20000 in
private theorem pop6_cert_g1_eq_2 :
    certifyCluster 80 7 5 [(3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 20000 in
private theorem pop6_cert_g1_ge_3 :
    certifyCluster 80 7 1 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

/-- Uniform Symbolic Popcount-5 Escape Theorem:
    every odd integer with `popcount x ≤ 5` either reaches `1` or visits an integer with
    `6 ≤ popcount (iterCollatz k x)`. -/
theorem odd_popcount_le_five_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x ≤ 5) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 6 ≤ popcount (iterCollatz k x)) := by
  rcases Nat.lt_or_ge (popcount x) 5 with hlt | hge
  · rcases odd_popcount_le_four_escapes_or_reaches_one x hx (by omega) with
      ⟨k, hk⟩ | ⟨k, hk5⟩
    · exact Or.inl ⟨k, hk⟩
    · have hk_pos : 1 ≤ iterCollatz k x := iterCollatz_pos k x (by omega)
      obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k x) hk_pos
      rw [← iterCollatz_add] at hm_odd hm_pop
      rcases Nat.lt_or_ge (popcount (iterCollatz (k + m) x)) 6 with h5 | h6
      · have hpop5 : popcount (iterCollatz (k + m) x) = 5 := by omega
        obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 4 (iterCollatz (k + m) x) hm_odd hpop5
        rcases certifyCluster_sound 70 6 1 [(1, 1), (1, 1), (1, 1), (1, 1)] gs pop5_cert hv with
          ⟨t, ht⟩ | ⟨t, ht⟩
        · change iterCollatz t (evalClusters 1 (List.replicate 4 (1, 1)) gs) = 1 at ht
          rw [← heq] at ht
          exact Or.inl ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
        · change 6 ≤ popcount (iterCollatz t (evalClusters 1 (List.replicate 4 (1, 1)) gs)) at ht
          rw [← heq] at ht
          exact Or.inr ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
      · exact Or.inr ⟨k + m, h6⟩
  · have hpop5 : popcount x = 5 := by omega
    obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 4 x hx hpop5
    rw [heq]
    exact certifyCluster_sound 70 6 1 [(1, 1), (1, 1), (1, 1), (1, 1)] gs pop5_cert hv

/-- Global Popcount-5 Cycle Obstruction (`popcount (iterCollatz k n) ≤ 5`). -/
theorem no_nontrivial_cycle_popcount_le_five (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 5) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 5 := hpop j
  rcases odd_popcount_le_five_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
      ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Global Odd Popcount-5 Cycle Obstruction:
    every nontrivial Collatz cycle in `ℕ` must visit an odd integer with `6 ≤ popcount x`. -/
theorem no_nontrivial_cycle_odd_popcount_le_five (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 5) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_five n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by rw [iterCollatz_add]; exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

private theorem odd_popcount_eq_six_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x = 6) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 7 ≤ popcount (iterCollatz k x)) := by
  obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 5 x hx hpop
  cases gs with
  | nil => cases hv
  | cons g1 gs1 =>
    cases gs1 with
    | nil => cases hv.2.2
    | cons g2 gs2 =>
      rcases hv with ⟨_, hg1, _, hg2, hv2⟩
      rw [heq]
      rcases Nat.lt_or_ge g1 3 with hg1_lt3 | hg1_ge3
      · rcases Nat.lt_or_ge g1 2 with hg1_lt2 | hg1_ge2
        · have hg1_eq : g1 = 1 := by omega
          subst hg1_eq
          have heq1 :
              evalClusters 1 (List.replicate 5 (1, 1)) (1 :: g2 :: gs2) =
                evalClusters 3 [(2, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) := by
            simp only [List.replicate_succ, List.replicate_zero, evalClusters]
            rw [Nat.pow_add, Nat.pow_one, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ g2)]
            omega
          have hv1 : ValidGaps [(2, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) :=
            ⟨by omega, by omega, hv2⟩
          rw [heq1]
          exact certifyCluster_sound 80 7 3 [(2, 1), (1, 1), (1, 1), (1, 1)]
            ((1 + g2) :: gs2) pop6_cert_g1_eq_1 hv1
        · have hg1_eq : g1 = 2 := by omega
          subst hg1_eq
          have heq2 :
              evalClusters 1 (List.replicate 5 (1, 1)) (2 :: g2 :: gs2) =
                evalClusters 5 [(3, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) := by
            simp only [List.replicate_succ, List.replicate_zero, evalClusters]
            rw [Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc (2 ^ 2) (2 ^ g2)]
            have h22 : 2 ^ 2 = 4 := rfl
            rw [h22]
            omega
          have hv2' : ValidGaps [(3, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) :=
            ⟨by omega, by omega, hv2⟩
          rw [heq2]
          exact certifyCluster_sound 80 7 5 [(3, 1), (1, 1), (1, 1), (1, 1)]
            ((2 + g2) :: gs2) pop6_cert_g1_eq_2 hv2'
      · have hv3 : ValidGaps [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) :=
          ⟨by omega, hg1_ge3, by omega, hg2, hv2⟩
        have heq3 :
            evalClusters 1 (List.replicate 5 (1, 1)) (g1 :: g2 :: gs2) =
              evalClusters 1 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) := rfl
        rw [heq3]
        exact certifyCluster_sound 80 7 1 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
          (g1 :: g2 :: gs2) pop6_cert_g1_ge_3 hv3

/-- Uniform Symbolic Popcount-6 Escape Theorem:
    every odd integer with `popcount x ≤ 6` either reaches `1` or visits an integer with
    `7 ≤ popcount (iterCollatz k x)`. -/
theorem odd_popcount_le_six_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x ≤ 6) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 7 ≤ popcount (iterCollatz k x)) := by
  rcases Nat.lt_or_ge (popcount x) 6 with hlt | hge
  · rcases odd_popcount_le_five_escapes_or_reaches_one x hx (by omega) with
      ⟨k, hk⟩ | ⟨k, hk6⟩
    · exact Or.inl ⟨k, hk⟩
    · have hk_pos : 1 ≤ iterCollatz k x := iterCollatz_pos k x (by omega)
      obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k x) hk_pos
      rw [← iterCollatz_add] at hm_odd hm_pop
      rcases Nat.lt_or_ge (popcount (iterCollatz (k + m) x)) 7 with hlt7 | h7
      · have hpop6 : popcount (iterCollatz (k + m) x) = 6 := by omega
        rcases odd_popcount_eq_six_escapes_or_reaches_one (iterCollatz (k + m) x) hm_odd hpop6 with
          ⟨t, ht⟩ | ⟨t, ht⟩
        · exact Or.inl ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
        · exact Or.inr ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
      · exact Or.inr ⟨k + m, h7⟩
  · exact odd_popcount_eq_six_escapes_or_reaches_one x hx (by omega)

/-- Global Popcount-6 Cycle Obstruction (`popcount (iterCollatz k n) ≤ 6`). -/
theorem no_nontrivial_cycle_popcount_le_six (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 6) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 6 := hpop j
  rcases odd_popcount_le_six_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
      ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Global Odd Popcount-6 Cycle Obstruction Theorem:
    every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer containing at
    least **seven `1`-bits** in binary (`7 ≤ popcount x`). -/
theorem no_nontrivial_cycle_odd_popcount_le_six (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 6) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_six n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by rw [iterCollatz_add]; exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

end CollatzLean
