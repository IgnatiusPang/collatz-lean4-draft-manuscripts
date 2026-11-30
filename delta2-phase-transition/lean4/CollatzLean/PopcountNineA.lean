import CollatzLean.PopcountEight

namespace CollatzLean

/-!
# Phase 18A-1: Symbolic Popcount-9 Horner Automaton (`g1 = 1` & `g1 ≥ 3` Branches)

Splits the `popcount = 9` case (`evalClusters 1 (List.replicate 8 (1, 1)) gs`) into tiny
Horner sub-trees (`certifyFast9 110 10`) using nibble-based `popFast16_9` and singleton leaf
fuel `300`, discharging the `g1 = 1` (`pop9_branch_g1_eq_1`) and `g1 ≥ 3` (`pop9_branch_g1_ge_3`)
sub-families purely inside Lean's kernel via `decide`.
-/

private def popNib9 (r : Nat) : Nat :=
  (r % 2) + ((r / 2) % 2) + ((r / 4) % 2) + ((r / 8) % 2)

private def popFast16Aux9 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n = 0 then 0
    else popNib9 (n % 16) + popFast16Aux9 k (n / 16)

private def popFast16_9 (n : Nat) : Nat :=
  if n < 1152921504606846976 then popFast16Aux9 15 n else popcount n

private theorem popcount_eq_zero_or_step_18a (m : Nat) :
    popcount m = if m = 0 then 0 else popcount (m / 2) + m % 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rfl
  · have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact popcount_step m hpos

private theorem popNib9_add_div16 (n : Nat) :
    popcount n = popcount (n / 16) + popNib9 (n % 16) := by
  rw [popcount_eq_zero_or_step_18a n]
  by_cases h0 : n = 0
  · subst h0
    rfl
  · simp only [h0, ↓reduceIte]
    rw [popcount_eq_zero_or_step_18a (n / 2)]
    by_cases h1 : n / 2 = 0
    · have hp : popcount (n / 16) = 0 := by
        have hz : n / 16 = 0 := by omega
        rw [hz]
        rfl
      have hnb : popNib9 (n % 16) = n % 2 := by
        unfold popNib9
        omega
      simp only [h1, ↓reduceIte, hp, hnb]
    · simp only [h1, ↓reduceIte]
      rw [popcount_eq_zero_or_step_18a (n / 2 / 2)]
      by_cases h2 : n / 2 / 2 = 0
      · have hp : popcount (n / 16) = 0 := by
          have hz : n / 16 = 0 := by omega
          rw [hz]
          rfl
        have hnb : popNib9 (n % 16) = n % 2 + (n / 2) % 2 := by
          unfold popNib9
          omega
        simp only [h2, ↓reduceIte, hp, hnb]
        omega
      · simp only [h2, ↓reduceIte]
        rw [popcount_eq_zero_or_step_18a (n / 2 / 2 / 2)]
        by_cases h3 : n / 2 / 2 / 2 = 0
        · have hp : popcount (n / 16) = 0 := by
            have hz : n / 16 = 0 := by omega
            rw [hz]
            rfl
          have hnb : popNib9 (n % 16) = n % 2 + (n / 2) % 2 + (n / 2 / 2) % 2 := by
            unfold popNib9
            omega
          simp only [h3, ↓reduceIte, hp, hnb]
          omega
        · simp only [h3, ↓reduceIte]
          have hdiv16 : n / 2 / 2 / 2 / 2 = n / 16 := by omega
          have hnb : popNib9 (n % 16) =
              n % 2 + (n / 2) % 2 + (n / 2 / 2) % 2 + (n / 2 / 2 / 2) % 2 := by
            unfold popNib9
            omega
          rw [hdiv16, hnb]
          omega

private theorem popFast16Aux9_eq_popcount :
    ∀ (k n : Nat), n < 16 ^ k → popFast16Aux9 k n = popcount n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hz : (16 : Nat) ^ 0 = 1 := rfl
    rw [hz] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rfl
    · have hne : n ≠ 0 := by omega
      simp only [popFast16Aux9, hne, ↓reduceIte]
      have hdiv_lt : n / 16 < 16 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [ih (n / 16) hdiv_lt, popNib9_add_div16 n, Nat.add_comm]

private theorem popFast16_9_eq_popcount (n : Nat) : popFast16_9 n = popcount n := by
  unfold popFast16_9
  split
  · rename_i hlt
    have hpow : (1152921504606846976 : Nat) = 16 ^ 15 := rfl
    rw [hpow] at hlt
    exact popFast16Aux9_eq_popcount 15 n hlt
  · rfl

private def sumClusterPop16_9 : Nat → List (Nat × Nat) → Nat
  | c0, [] => popFast16_9 c0
  | c0, (_, c1) :: rs => popFast16_9 c0 + sumClusterPop16_9 c1 rs

private def reachesFast9 : Nat → Nat → Nat → Bool
  | 0, targetPop, n => decide (n = 1) || decide (targetPop ≤ popFast16_9 n)
  | k + 1, targetPop, n =>
    if n = 1 then true
    else if n % 2 == 0 then reachesFast9 k targetPop (n / 2)
    else if targetPop ≤ popFast16_9 n then true
    else reachesFast9 k targetPop (3 * n + 1)

/-- Reflected Horner bit-cluster certifier tuned for `popcount = 9` (`targetPop = 10`, leaf fuel `300`). -/
def certifyFast9 : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, targetPop, c0, [] => reachesFast9 300 targetPop c0
  | 0, targetPop, c0, rest =>
    isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop16_9 c0 rest)
  | _ + 1, targetPop, c0, [] => reachesFast9 300 targetPop c0
  | fuel + 1, targetPop, c0, (gmin1, c1) :: rs =>
    let rest := (gmin1, c1) :: rs
    if isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop16_9 c0 rest) then
      true
    else
      match splitOverlap c0 rest with
      | some ((cA, rsA), (cB, rsB)) =>
        certifyFast9 fuel targetPop cA rsA && certifyFast9 fuel targetPop cB rsB
      | none =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyFast9 fuel targetPop (c0 / 2) ((gmin1 - 1, c1) :: rs)
          else
            certifyFast9 fuel targetPop (c0 / 2 + c1) rs &&
            certifyFast9 fuel targetPop (c0 / 2) ((1, c1) :: rs)
        else
          certifyFast9 fuel targetPop (3 * c0 + 1) (mul3Clusters rest)

private theorem reachesFast9_sound :
    ∀ (k targetPop n : Nat), reachesFast9 k targetPop n = true →
      (∃ m, iterCollatz m n = 1) ∨ (∃ m, targetPop ≤ popcount (iterCollatz m n)) := by
  intro k
  induction k with
  | zero =>
    intro targetPop n h
    simp only [reachesFast9, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hpop
    · exact Or.inl ⟨0, rfl⟩
    · rw [popFast16_9_eq_popcount] at hpop
      exact Or.inr ⟨0, hpop⟩
  | succ k ih =>
    intro targetPop n h
    simp only [reachesFast9] at h
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨0, rfl⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases hev : (n % 2 == 0) = true
      · simp only [hev, ↓reduceIte] at h
        have hmod : n % 2 = 0 := beq_iff_eq.mp hev
        have hstep : collatzStep n = n / 2 := by
          unfold collatzStep
          simp only [eq_true hmod, ↓reduceIte]
        rcases ih targetPop (n / 2) h with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩
        · exact Or.inr ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : targetPop ≤ popFast16_9 n
        · rw [popFast16_9_eq_popcount] at hp
          exact Or.inr ⟨0, hp⟩
        · simp only [hp, ↓reduceIte] at h
          have hne : n % 2 ≠ 0 := by
            intro hmod
            exact hev (beq_iff_eq.mpr hmod)
          have hstep : collatzStep n = 3 * n + 1 := by
            unfold collatzStep
            simp [hne]
          rcases ih targetPop (3 * n + 1) h with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact Or.inl ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩
          · exact Or.inr ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩

private theorem disjoint_popcount16_9_eq :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjoint c0 rest = true → ValidGaps rest gs →
      popcount (evalClusters c0 rest gs) = sumClusterPop16_9 c0 rest := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv
    cases gs with
    | nil =>
      simp only [evalClusters, sumClusterPop16_9]
      exact (popFast16_9_eq_popcount c0).symm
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
      have hpow_le : 2 ^ gmin ≤ 2 ^ g := Nat.pow_le_pow_right (by omega : 0 < 2) hgmin
      have hc0_lt_g : c0 < 2 ^ g := Nat.lt_of_lt_of_le hc0_lt hpow_le
      simp only [evalClusters, sumClusterPop16_9]
      rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_lt_g]
      rw [ih c1 gs' hdisj_rs hv_rs, popFast16_9_eq_popcount c0, Nat.add_comm]

private theorem evalClusters_merge_head_18a (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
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

private theorem splitOverlap_sound_18a :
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
    simp only [splitOverlap] at hs
    cases hs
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
        | none =>
          simp only [hsub] at hs
          cases hs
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
          have ⟨gs', hv', heq'⟩ := evalClusters_merge_head_18a c0 gmin c1 rs gs' hv_rs
          rw [hgeq]
          exact Or.inl ⟨gs', hv', heq'⟩

private theorem evalClusters_mul3_18a :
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

private theorem evalClusters_even_halve_18a (c0 : Nat) (g1 : Nat) (c1 : Nat)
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

private theorem evalClusters_odd_step_18a (c0 : Nat) (gmin1 c1 : Nat)
    (rs : List (Nat × Nat)) (g1 : Nat) (gs' : List Nat)
    (hc0_odd : c0 % 2 = 1) (hv : ValidGaps ((gmin1, c1) :: rs) (g1 :: gs')) :
    ValidGaps (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') ∧
    collatzStep (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
      evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') := by
  obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
  obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_18a rs c1 gs' hv_rs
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

/-- Soundness of `certifyFast9`: every symbolic branch returning `true` guarantees either
    hitting `1` or hitting a state with `targetPop ≤ popcount` along every concrete `ValidGaps` instance. -/
theorem certifyFast9_sound :
    ∀ (fuel targetPop c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat),
      certifyFast9 fuel targetPop c0 rest = true →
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
      | nil => exact reachesFast9_sound 300 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      simp only [certifyFast9, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨hdisj, hpop⟩ := hcert
      have heq := disjoint_popcount16_9_eq (p :: rs) c0 gs hdisj hv
      exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
  | succ fuel ih =>
    intro targetPop c0 rest gs hcert hv
    cases rest with
    | nil =>
      cases gs with
      | nil => exact reachesFast9_sound 300 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      rcases p with ⟨gmin1, c1⟩
      simp only [certifyFast9] at hcert
      by_cases hbase : (isDisjoint c0 ((gmin1, c1) :: rs) &&
          decide (targetPop ≤ sumClusterPop16_9 c0 ((gmin1, c1) :: rs))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
        have heq := disjoint_popcount16_9_eq ((gmin1, c1) :: rs) c0 gs hbase.1 hv
        exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
      · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hcert
        cases hsp : splitOverlap c0 ((gmin1, c1) :: rs) with
        | some pair =>
          rcases pair with ⟨⟨cA, rsA⟩, ⟨cB, rsB⟩⟩
          simp only [hsp, Bool.and_eq_true] at hcert
          rcases splitOverlap_sound_18a ((gmin1, c1) :: rs) c0 gs cA rsA cB rsB hsp hv with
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
                evalClusters_even_halve_18a c0 g1 c1 rs gs' hc0_ev (by omega)
              by_cases hg2 : 2 ≤ gmin1
              · simp only [hg2, ↓reduceIte] at hcert
                have hv_next : ValidGaps ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') :=
                  ⟨by omega, by omega, hv_rs⟩
                rcases ih targetPop (c0 / 2) ((gmin1 - 1, c1) :: rs) ((g1 - 1) :: gs') hcert hv_next with
                  ⟨k, hk⟩ | ⟨k, hk⟩
                · refine Or.inl ⟨k + 1, ?_⟩
                  rw [iterCollatz, hstep]
                  exact hk
                · refine Or.inr ⟨k + 1, ?_⟩
                  rw [iterCollatz, hstep]
                  exact hk
              · simp only [hg2, ↓reduceIte, Bool.and_eq_true] at hcert
                rcases Nat.lt_or_ge gmin1 g1 with hgt | hle
                · have hv_next : ValidGaps ((1, c1) :: rs) ((g1 - 1) :: gs') :=
                    ⟨by omega, by omega, hv_rs⟩
                  rcases ih targetPop (c0 / 2) ((1, c1) :: rs) ((g1 - 1) :: gs') hcert.2 hv_next with
                    ⟨k, hk⟩ | ⟨k, hk⟩
                  · refine Or.inl ⟨k + 1, ?_⟩
                    rw [iterCollatz, hstep]
                    exact hk
                  · refine Or.inr ⟨k + 1, ?_⟩
                    rw [iterCollatz, hstep]
                    exact hk
                · have hg1_eq : g1 = 1 := by omega
                  subst hg1_eq
                  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hstep
                  have ⟨gs'', hv'', heq''⟩ :=
                    evalClusters_merge_head_18a (c0 / 2) 0 c1 rs gs' hv_rs
                  simp only [Nat.pow_zero, Nat.one_mul] at heq''
                  have hbump_eq : bumpHeadGap 0 rs = rs := by
                    cases rs with
                    | nil => rfl
                    | cons p2 _ => rcases p2 with ⟨_, _⟩; simp [bumpHeadGap]
                  rw [hbump_eq] at hv'' heq''
                  rw [heq''] at hstep
                  rcases ih targetPop (c0 / 2 + c1) rs gs'' hcert.1 hv'' with
                    ⟨k, hk⟩ | ⟨k, hk⟩
                  · refine Or.inl ⟨k + 1, ?_⟩
                    rw [iterCollatz, hstep]
                    exact hk
                  · refine Or.inr ⟨k + 1, ?_⟩
                    rw [iterCollatz, hstep]
                    exact hk
            · have hbeq : (c0 % 2 == 0) = false := by rw [hc0_odd]; rfl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              obtain ⟨hv_next, hstep⟩ :=
                evalClusters_odd_step_18a c0 gmin1 c1 rs g1 gs' hc0_odd ⟨hg1_pos, hg1_le, hv_rs⟩
              rcases ih targetPop (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                  (g1 :: gs') hcert hv_next with
                ⟨k, hk⟩ | ⟨k, hk⟩
              · refine Or.inl ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk
              · refine Or.inr ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_1_1 :
    certifyFast9 110 10 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_1_2 :
    certifyFast9 110 10 11 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_1_ge3 :
    certifyFast9 110 10 3 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_3 :
    certifyFast9 110 10 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_4 :
    certifyFast9 110 10 17 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_ge5 :
    certifyFast9 110 10 1 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

theorem evalClusters_start_peel (c0 m1 g : Nat) (rs : List (Nat × Nat)) (gs : List Nat) :
    evalClusters c0 ((m1, 1) :: rs) (g :: gs) =
      c0 + 2 ^ g * evalClusters 1 rs gs := rfl

theorem evalClusters_absorb (a k m1 g : Nat) (rs : List (Nat × Nat)) (gs : List Nat) :
    a + 2 ^ k * evalClusters 1 ((m1, 1) :: rs) (g :: gs) =
      (a + 2 ^ k) + 2 ^ (k + g) * evalClusters 1 rs gs := by
  dsimp only [evalClusters]
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]

theorem eq_evalClusters_absorb (a k m_new c_new K g : Nat)
    (rs : List (Nat × Nat)) (gs : List Nat)
    (h1 : a = c_new) (h2 : k = K) :
    a + 2 ^ (k + g) * evalClusters 1 rs gs =
      evalClusters c_new ((m_new, 1) :: rs) ((K + g) :: gs) := by
  dsimp only [evalClusters]
  rw [h1, h2]

/-- Certified `popcount = 9` Horner branch (`g1 = 1`): every odd integer with first gap `1`
    and `9` ones either reaches `1` or hits `10 ≤ popcount`. -/
theorem pop9_branch_g1_eq_1 (g2 : Nat) (gs2 : List Nat)
    (hv : ValidGaps (List.replicate 8 (1, 1)) (1 :: g2 :: gs2)) :
    (∃ k, iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (1 :: g2 :: gs2)) = 1) ∨
    (∃ k, 10 ≤ popcount (iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (1 :: g2 :: gs2)))) := by
  rcases hv with ⟨_, _, _, hg2, hv2⟩
  rcases Nat.lt_or_ge g2 3 with hg2_lt3 | hg2_ge3
  · rcases Nat.lt_or_ge g2 2 with hg2_lt2 | hg2_ge2
    · have hg2_eq : g2 = 1 := by omega
      subst hg2_eq
      cases gs2 with
      | nil => cases hv2
      | cons g3 gs3 =>
        obtain ⟨_, hg3, hv3⟩ := hv2
        have heq :
            evalClusters 1 (List.replicate 8 (1, 1)) (1 :: 1 :: g3 :: gs3) =
              evalClusters 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g3) :: gs3) := by
          dsimp only [List.replicate_succ, List.replicate_zero]
          rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb]
          exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
        have hv' : ValidGaps [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g3) :: gs3) :=
          ⟨by omega, by omega, hv3⟩
        rw [heq]
        exact certifyFast9_sound 110 10 7
          [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g3) :: gs3) pop9_1_1 hv'
    · have hg2_eq : g2 = 2 := by omega
      subst hg2_eq
      cases gs2 with
      | nil => cases hv2
      | cons g3 gs3 =>
        obtain ⟨_, hg3, hv3⟩ := hv2
        have heq :
            evalClusters 1 (List.replicate 8 (1, 1)) (1 :: 2 :: g3 :: gs3) =
              evalClusters 11 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) := by
          dsimp only [List.replicate_succ, List.replicate_zero]
          rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb]
          exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
        have hv' : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) :=
          ⟨by omega, by omega, hv3⟩
        rw [heq]
        exact certifyFast9_sound 110 10 11
          [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) pop9_1_2 hv'
  · have heq :
        evalClusters 1 (List.replicate 8 (1, 1)) (1 :: g2 :: gs2) =
          evalClusters 3 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) := by
      dsimp only [List.replicate_succ, List.replicate_zero]
      rw [evalClusters_start_peel, evalClusters_absorb]
      exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
    have hv' : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) :=
      ⟨by omega, by omega, hv2⟩
    rw [heq]
    exact certifyFast9_sound 110 10 3
      [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) pop9_1_ge3 hv'

/-- Certified `popcount = 9` Horner branch (`3 ≤ g1`): every odd integer with first gap `≥ 3`
    and `9` ones either reaches `1` or hits `10 ≤ popcount`. -/
theorem pop9_branch_g1_ge_3 (g1 g2 : Nat) (gs2 : List Nat) (hg1_ge3 : 3 ≤ g1)
    (hv : ValidGaps (List.replicate 8 (1, 1)) (g1 :: g2 :: gs2)) :
    (∃ k, iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (g1 :: g2 :: gs2)) = 1) ∨
    (∃ k, 10 ≤ popcount (iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (g1 :: g2 :: gs2)))) := by
  rcases hv with ⟨_, hg1, _, hg2, hv2⟩
  rcases Nat.lt_or_ge g1 5 with hg1_lt5 | hg1_ge5
  · rcases Nat.lt_or_ge g1 4 with hg1_lt4 | hg1_ge4
    · have hg1_eq : g1 = 3 := by omega
      subst hg1_eq
      have heq :
          evalClusters 1 (List.replicate 8 (1, 1)) (3 :: g2 :: gs2) =
            evalClusters 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) := by
        dsimp only [List.replicate_succ, List.replicate_zero]
        rw [evalClusters_start_peel, evalClusters_absorb]
        exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
      have hv' : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) :=
        ⟨by omega, by omega, hv2⟩
      rw [heq]
      exact certifyFast9_sound 110 10 9
        [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) pop9_3 hv'
    · have hg1_eq : g1 = 4 := by omega
      subst hg1_eq
      have heq :
          evalClusters 1 (List.replicate 8 (1, 1)) (4 :: g2 :: gs2) =
            evalClusters 17 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g2) :: gs2) := by
        dsimp only [List.replicate_succ, List.replicate_zero]
        rw [evalClusters_start_peel, evalClusters_absorb]
        exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
      have hv' : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g2) :: gs2) :=
        ⟨by omega, by omega, hv2⟩
      rw [heq]
      exact certifyFast9_sound 110 10 17
        [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g2) :: gs2) pop9_4 hv'
  · have hv' : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) :=
      ⟨by omega, hg1_ge5, by omega, hg2, hv2⟩
    have heq :
        evalClusters 1 (List.replicate 8 (1, 1)) (g1 :: g2 :: gs2) =
          evalClusters 1 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) := rfl
    rw [heq]
    exact certifyFast9_sound 110 10 1
      [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) pop9_ge5 hv'

end CollatzLean
