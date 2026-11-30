import CollatzLean.PopcountSeven

namespace CollatzLean

/-!
# Phase 15C: Symbolic Popcount-8 Bit-Cluster Automaton (`9 ≤ popcount`)

Extends `ClusterAutomaton.lean` (`popcount ≤ 6`) and `PopcountSeven.lean` (`popcount ≤ 7`)
by splitting `popcount = 8` into 10 bounded Horner prefix sub-branches (`g1..g4`), verifying
each branch purely inside Lean's kernel via `certifyCluster 130 9` (`decide`):

* **`odd_popcount_le_eight_escapes_or_reaches_one`:** every odd integer with `popcount x ≤ 8`
  either reaches `1` or hits an integer with `9 ≤ popcount (iterCollatz k x)`.
* **`no_nontrivial_cycle_odd_popcount_le_eight`:** no nontrivial Collatz cycle in `ℕ` can stay
  within odd `popcount ≤ 8` (every nontrivial cycle must visit an odd integer with **`9 ≤ popcount`**).
-/

private def popNib (r : Nat) : Nat :=
  (r % 2) + ((r / 2) % 2) + ((r / 4) % 2) + ((r / 8) % 2)

private def popFast16Aux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n = 0 then 0
    else popNib (n % 16) + popFast16Aux k (n / 16)

private def popFast16 (n : Nat) : Nat :=
  if n < 1152921504606846976 then popFast16Aux 15 n else popcount n

private theorem popcount_eq_zero_or_step (m : Nat) :
    popcount m = if m = 0 then 0 else popcount (m / 2) + m % 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rfl
  · have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact popcount_step m hpos

private theorem popNib_add_div16 (n : Nat) :
    popcount n = popcount (n / 16) + popNib (n % 16) := by
  rw [popcount_eq_zero_or_step n]
  by_cases h0 : n = 0
  · subst h0
    rfl
  · simp only [h0, ↓reduceIte]
    rw [popcount_eq_zero_or_step (n / 2)]
    by_cases h1 : n / 2 = 0
    · have hp : popcount (n / 16) = 0 := by
        have hz : n / 16 = 0 := by omega
        rw [hz]
        rfl
      have hnb : popNib (n % 16) = n % 2 := by
        unfold popNib
        omega
      simp only [h1, ↓reduceIte, hp, hnb]
    · simp only [h1, ↓reduceIte]
      rw [popcount_eq_zero_or_step (n / 2 / 2)]
      by_cases h2 : n / 2 / 2 = 0
      · have hp : popcount (n / 16) = 0 := by
          have hz : n / 16 = 0 := by omega
          rw [hz]
          rfl
        have hnb : popNib (n % 16) = n % 2 + (n / 2) % 2 := by
          unfold popNib
          omega
        simp only [h2, ↓reduceIte, hp, hnb]
        omega
      · simp only [h2, ↓reduceIte]
        rw [popcount_eq_zero_or_step (n / 2 / 2 / 2)]
        by_cases h3 : n / 2 / 2 / 2 = 0
        · have hp : popcount (n / 16) = 0 := by
            have hz : n / 16 = 0 := by omega
            rw [hz]
            rfl
          have hnb : popNib (n % 16) = n % 2 + (n / 2) % 2 + (n / 2 / 2) % 2 := by
            unfold popNib
            omega
          simp only [h3, ↓reduceIte, hp, hnb]
          omega
        · simp only [h3, ↓reduceIte]
          have hdiv16 : n / 2 / 2 / 2 / 2 = n / 16 := by omega
          have hnb : popNib (n % 16) =
              n % 2 + (n / 2) % 2 + (n / 2 / 2) % 2 + (n / 2 / 2 / 2) % 2 := by
            unfold popNib
            omega
          rw [hdiv16, hnb]
          omega

private theorem popFast16Aux_eq_popcount :
    ∀ (k n : Nat), n < 16 ^ k → popFast16Aux k n = popcount n := by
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
      simp only [popFast16Aux, hne, ↓reduceIte]
      have hdiv_lt : n / 16 < 16 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [ih (n / 16) hdiv_lt, popNib_add_div16 n, Nat.add_comm]

private theorem popFast16_eq_popcount (n : Nat) : popFast16 n = popcount n := by
  unfold popFast16
  split
  · rename_i hlt
    have hpow : (1152921504606846976 : Nat) = 16 ^ 15 := rfl
    rw [hpow] at hlt
    exact popFast16Aux_eq_popcount 15 n hlt
  · rfl

private def sumClusterPop16 : Nat → List (Nat × Nat) → Nat
  | c0, [] => popFast16 c0
  | c0, (_, c1) :: rs => popFast16 c0 + sumClusterPop16 c1 rs

private def reachesFast : Nat → Nat → Nat → Bool
  | 0, targetPop, n => decide (n = 1) || decide (targetPop ≤ popFast16 n)
  | k + 1, targetPop, n =>
    if n = 1 then true
    else if n % 2 == 0 then reachesFast k targetPop (n / 2)
    else if targetPop ≤ popFast16 n then true
    else reachesFast k targetPop (3 * n + 1)

private def certifyFast : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, targetPop, c0, [] => reachesFast 250 targetPop c0
  | 0, targetPop, c0, rest =>
    isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop16 c0 rest)
  | _ + 1, targetPop, c0, [] => reachesFast 250 targetPop c0
  | fuel + 1, targetPop, c0, (gmin1, c1) :: rs =>
    let rest := (gmin1, c1) :: rs
    if isDisjoint c0 rest && decide (targetPop ≤ sumClusterPop16 c0 rest) then
      true
    else
      match splitOverlap c0 rest with
      | some ((cA, rsA), (cB, rsB)) =>
        certifyFast fuel targetPop cA rsA && certifyFast fuel targetPop cB rsB
      | none =>
        if c0 % 2 == 0 then
          if 2 ≤ gmin1 then
            certifyFast fuel targetPop (c0 / 2) ((gmin1 - 1, c1) :: rs)
          else
            certifyFast fuel targetPop (c0 / 2 + c1) rs &&
            certifyFast fuel targetPop (c0 / 2) ((1, c1) :: rs)
        else
          certifyFast fuel targetPop (3 * c0 + 1) (mul3Clusters rest)

private theorem reachesFast_sound :
    ∀ (k targetPop n : Nat), reachesFast k targetPop n = true →
      (∃ m, iterCollatz m n = 1) ∨ (∃ m, targetPop ≤ popcount (iterCollatz m n)) := by
  intro k
  induction k with
  | zero =>
    intro targetPop n h
    simp only [reachesFast, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hpop
    · exact Or.inl ⟨0, rfl⟩
    · rw [popFast16_eq_popcount] at hpop
      exact Or.inr ⟨0, hpop⟩
  | succ k ih =>
    intro targetPop n h
    simp only [reachesFast] at h
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨0, rfl⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases hev : (n % 2 == 0) = true
      · simp only [hev, ↓reduceIte] at h
        have hmod : n % 2 = 0 := beq_iff_eq.mp hev
        have hstep : collatzStep n = n / 2 := by
          unfold collatzStep
          simp [hmod]
        rcases ih targetPop (n / 2) h with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩
        · exact Or.inr ⟨m + 1, by simp only [iterCollatz, hstep]; exact hm⟩
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hp : targetPop ≤ popFast16 n
        · rw [popFast16_eq_popcount] at hp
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

private theorem disjoint_popcount16_eq :
    ∀ (rest : List (Nat × Nat)) (c0 : Nat) (gs : List Nat),
      isDisjoint c0 rest = true → ValidGaps rest gs →
      popcount (evalClusters c0 rest gs) = sumClusterPop16 c0 rest := by
  intro rest
  induction rest with
  | nil =>
    intro c0 gs _ hv
    cases gs with
    | nil =>
      simp only [evalClusters, sumClusterPop16]
      exact (popFast16_eq_popcount c0).symm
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
      simp only [evalClusters, sumClusterPop16]
      rw [Nat.add_comm c0 _, popcount_add_mul_two_pow g (evalClusters c1 rs gs') c0 hc0_lt_g]
      rw [ih c1 gs' hdisj_rs hv_rs, popFast16_eq_popcount c0, Nat.add_comm]

private theorem evalClusters_merge_head_15c (c0 gmin c1 : Nat) (rs : List (Nat × Nat))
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

private theorem splitOverlap_sound_15c :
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
          have ⟨gs', hv', heq'⟩ := evalClusters_merge_head_15c c0 gmin c1 rs gs' hv_rs
          rw [hgeq]
          exact Or.inl ⟨gs', hv', heq'⟩

private theorem evalClusters_mul3_15c :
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

private theorem evalClusters_even_halve_15c (c0 : Nat) (g1 : Nat) (c1 : Nat)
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

private theorem evalClusters_odd_step_15c (c0 : Nat) (gmin1 c1 : Nat)
    (rs : List (Nat × Nat)) (g1 : Nat) (gs' : List Nat)
    (hc0_odd : c0 % 2 = 1) (hv : ValidGaps ((gmin1, c1) :: rs) (g1 :: gs')) :
    ValidGaps (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') ∧
    collatzStep (evalClusters c0 ((gmin1, c1) :: rs) (g1 :: gs')) =
      evalClusters (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs)) (g1 :: gs') := by
  obtain ⟨hg1_pos, hg1_le, hv_rs⟩ := hv
  obtain ⟨h3_v, h3_eq⟩ := evalClusters_mul3_15c rs c1 gs' hv_rs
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

private theorem certifyFast_sound :
    ∀ (fuel targetPop c0 : Nat) (rest : List (Nat × Nat)) (gs : List Nat),
      certifyFast fuel targetPop c0 rest = true →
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
      | nil => exact reachesFast_sound 250 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      simp only [certifyFast, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨hdisj, hpop⟩ := hcert
      have heq := disjoint_popcount16_eq (p :: rs) c0 gs hdisj hv
      exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
  | succ fuel ih =>
    intro targetPop c0 rest gs hcert hv
    cases rest with
    | nil =>
      cases gs with
      | nil => exact reachesFast_sound 250 targetPop c0 hcert
      | cons _ _ => cases hv
    | cons p rs =>
      rcases p with ⟨gmin1, c1⟩
      simp only [certifyFast] at hcert
      by_cases hbase : (isDisjoint c0 ((gmin1, c1) :: rs) &&
          decide (targetPop ≤ sumClusterPop16 c0 ((gmin1, c1) :: rs))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
        have heq := disjoint_popcount16_eq ((gmin1, c1) :: rs) c0 gs hbase.1 hv
        exact Or.inr ⟨0, by simp only [iterCollatz]; omega⟩
      · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hcert
        cases hsp : splitOverlap c0 ((gmin1, c1) :: rs) with
        | some pair =>
          rcases pair with ⟨⟨cA, rsA⟩, ⟨cB, rsB⟩⟩
          simp only [hsp, Bool.and_eq_true] at hcert
          rcases splitOverlap_sound_15c ((gmin1, c1) :: rs) c0 gs cA rsA cB rsB hsp hv with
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
                evalClusters_even_halve_15c c0 g1 c1 rs gs' hc0_ev (by omega)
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
            · have hbeq : (c0 % 2 == 0) = false := by rw [hc0_odd]; rfl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hcert
              obtain ⟨hv_next, hstep⟩ :=
                evalClusters_odd_step_15c c0 gmin1 c1 rs g1 gs' hc0_odd ⟨hg1_pos, hg1_le, hv_rs⟩
              rcases ih targetPop (3 * c0 + 1) (mul3Clusters ((gmin1, c1) :: rs))
                  (g1 :: gs') hcert hv_next with
                ⟨k, hk⟩ | ⟨k, hk⟩
              · refine Or.inl ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk
              · refine Or.inr ⟨k + 1, ?_⟩
                simp only [iterCollatz, hstep]
                exact hk

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_1 :
    certifyFast 95 9 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_1 :
    certifyFast 95 9 13 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_2_g3_1 :
    certifyFast 95 9 53 [(6, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_2_g3_2_g4_1 :
    certifyFast 95 9 213 [(8, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_2_g3_2_g4_2 :
    certifyFast 95 9 341 [(9, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_2_g3_2_g4_ge3 :
    certifyFast 95 9 85 [(9, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_2_g3_ge3 :
    certifyFast 95 9 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_2_g2_ge3 :
    certifyFast 95 9 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_3 :
    certifyFast 95 9 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 900000 in
private theorem pop8_g1_ge4 :
    certifyFast 95 9 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem odd_popcount_eq_eight_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x = 8) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 9 ≤ popcount (iterCollatz k x)) := by
  obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 7 x hx hpop
  cases gs with
  | nil => cases hv
  | cons g1 gs1 =>
    cases gs1 with
    | nil => cases hv.2.2
    | cons g2 gs2 =>
      rcases hv with ⟨_, hg1, _, hg2, hv2⟩
      rw [heq]
      rcases Nat.lt_or_ge g1 4 with hg1_lt4 | hg1_ge4
      · rcases Nat.lt_or_ge g1 3 with hg1_lt3 | hg1_ge3
        · rcases Nat.lt_or_ge g1 2 with hg1_lt2 | hg1_ge2
          · have hg1_eq : g1 = 1 := by omega
            subst hg1_eq
            have heq1 :
                evalClusters 1 (List.replicate 7 (1, 1)) (1 :: g2 :: gs2) =
                  evalClusters 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) := by
              simp only [List.replicate_succ, List.replicate_zero, evalClusters]
              rw [Nat.pow_add, Nat.pow_one, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ g2)]
              omega
            have hv1 : ValidGaps [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) :=
              ⟨by omega, by omega, hv2⟩
            rw [heq1]
            exact certifyFast_sound 95 9 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
              ((1 + g2) :: gs2) pop8_g1_1 hv1
          · have hg1_eq : g1 = 2 := by omega
            subst hg1_eq
            rcases Nat.lt_or_ge g2 3 with hg2_lt3 | hg2_ge3
            · rcases Nat.lt_or_ge g2 2 with hg2_lt2 | hg2_ge2
              · have hg2_eq : g2 = 1 := by omega
                subst hg2_eq
                cases gs2 with
                | nil => cases hv2
                | cons g3 gs3 =>
                  obtain ⟨_, hg3, hv3⟩ := hv2
                  have heq21 :
                      evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 1 :: g3 :: gs3) =
                        evalClusters 13 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) := by
                    simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                    have h22 : 2 ^ 2 = 4 := rfl
                    have h23 : 2 ^ 3 = 8 := rfl
                    rw [h22, Nat.pow_one, Nat.pow_add, h23, Nat.mul_assoc 8]
                    omega
                  have hv21 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) :=
                    ⟨by omega, by omega, hv3⟩
                  rw [heq21]
                  exact certifyFast_sound 95 9 13 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                    ((3 + g3) :: gs3) pop8_g1_2_g2_1 hv21
              · have hg2_eq : g2 = 2 := by omega
                subst hg2_eq
                cases gs2 with
                | nil => cases hv2
                | cons g3 gs3 =>
                  obtain ⟨_, hg3, hv3⟩ := hv2
                  rcases Nat.lt_or_ge g3 3 with hg3_lt3 | hg3_ge3
                  · cases gs3 with
                    | nil => cases hv3
                    | cons g4 gs4 =>
                      obtain ⟨_, hg4, hv4⟩ := hv3
                      rcases Nat.lt_or_ge g3 2 with hg3_lt2 | hg3_ge2
                      · have hg3_eq : g3 = 1 := by omega
                        subst hg3_eq
                        have heq221 :
                            evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 2 :: 1 :: g4 :: gs4) =
                              evalClusters 53 [(6, 1), (1, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) := by
                          simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                          have h22 : 2 ^ 2 = 4 := rfl
                          have h25 : 2 ^ 5 = 32 := rfl
                          rw [h22, Nat.pow_one, Nat.pow_add, h25, Nat.mul_assoc 32]
                          omega
                        have hv221 : ValidGaps [(6, 1), (1, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) :=
                          ⟨by omega, by omega, hv4⟩
                        rw [heq221]
                        exact certifyFast_sound 95 9 53 [(6, 1), (1, 1), (1, 1), (1, 1)]
                          ((5 + g4) :: gs4) pop8_g1_2_g2_2_g3_1 hv221
                      · have hg3_eq : g3 = 2 := by omega
                        subst hg3_eq
                        rcases Nat.lt_or_ge g4 3 with hg4_lt3 | hg4_ge3
                        · cases gs4 with
                          | nil => cases hv4
                          | cons g5 gs5 =>
                            obtain ⟨_, hg5, hv5⟩ := hv4
                            rcases Nat.lt_or_ge g4 2 with hg4_lt2 | hg4_ge2
                            · have hg4_eq : g4 = 1 := by omega
                              subst hg4_eq
                              have heq2221 :
                                  evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 2 :: 2 :: 1 :: g5 :: gs5) =
                                    evalClusters 213 [(8, 1), (1, 1), (1, 1)] ((7 + g5) :: gs5) := by
                                simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                                have h22 : 2 ^ 2 = 4 := rfl
                                have h27 : 2 ^ 7 = 128 := rfl
                                rw [h22, Nat.pow_one, Nat.pow_add, h27, Nat.mul_assoc 128]
                                omega
                              have hv2221 : ValidGaps [(8, 1), (1, 1), (1, 1)] ((7 + g5) :: gs5) :=
                                ⟨by omega, by omega, hv5⟩
                              rw [heq2221]
                              exact certifyFast_sound 95 9 213 [(8, 1), (1, 1), (1, 1)]
                                ((7 + g5) :: gs5) pop8_g1_2_g2_2_g3_2_g4_1 hv2221
                            · have hg4_eq : g4 = 2 := by omega
                              subst hg4_eq
                              have heq2222 :
                                  evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 2 :: 2 :: 2 :: g5 :: gs5) =
                                    evalClusters 341 [(9, 1), (1, 1), (1, 1)] ((8 + g5) :: gs5) := by
                                simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                                have h22 : 2 ^ 2 = 4 := rfl
                                have h28 : 2 ^ 8 = 256 := rfl
                                rw [h22, Nat.pow_add, h28, Nat.mul_assoc 256]
                                omega
                              have hv2222 : ValidGaps [(9, 1), (1, 1), (1, 1)] ((8 + g5) :: gs5) :=
                                ⟨by omega, by omega, hv5⟩
                              rw [heq2222]
                              exact certifyFast_sound 95 9 341 [(9, 1), (1, 1), (1, 1)]
                                ((8 + g5) :: gs5) pop8_g1_2_g2_2_g3_2_g4_2 hv2222
                        · have heq2223 :
                              evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 2 :: 2 :: g4 :: gs4) =
                                evalClusters 85 [(9, 1), (1, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) := by
                            simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                            have h22 : 2 ^ 2 = 4 := rfl
                            have h26 : 2 ^ 6 = 64 := rfl
                            rw [h22, Nat.pow_add, h26, Nat.mul_assoc 64]
                            omega
                          have hv2223 : ValidGaps [(9, 1), (1, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) :=
                            ⟨by omega, by omega, hv4⟩
                          rw [heq2223]
                          exact certifyFast_sound 95 9 85 [(9, 1), (1, 1), (1, 1), (1, 1)]
                            ((6 + g4) :: gs4) pop8_g1_2_g2_2_g3_2_g4_ge3 hv2223
                  · have heq223 :
                        evalClusters 1 (List.replicate 7 (1, 1)) (2 :: 2 :: g3 :: gs3) =
                          evalClusters 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) := by
                      simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                      have h22 : 2 ^ 2 = 4 := rfl
                      have h24 : 2 ^ 4 = 16 := rfl
                      rw [h22, Nat.pow_add, h24, Nat.mul_assoc 16]
                      omega
                    have hv223 : ValidGaps [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) :=
                      ⟨by omega, by omega, hv3⟩
                    rw [heq223]
                    exact certifyFast_sound 95 9 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                      ((4 + g3) :: gs3) pop8_g1_2_g2_2_g3_ge3 hv223
            · have heq23 :
                  evalClusters 1 (List.replicate 7 (1, 1)) (2 :: g2 :: gs2) =
                    evalClusters 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) := by
                simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                have h22 : 2 ^ 2 = 4 := rfl
                rw [Nat.pow_add, h22, Nat.mul_assoc 4]
                omega
              have hv23 : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) :=
                ⟨by omega, by omega, hv2⟩
              rw [heq23]
              exact certifyFast_sound 95 9 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                ((2 + g2) :: gs2) pop8_g1_2_g2_ge3 hv23
        · have hg1_eq : g1 = 3 := by omega
          subst hg1_eq
          have heq3 :
              evalClusters 1 (List.replicate 7 (1, 1)) (3 :: g2 :: gs2) =
                evalClusters 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) := by
            simp only [List.replicate_succ, List.replicate_zero, evalClusters]
            have h23 : 2 ^ 3 = 8 := rfl
            rw [Nat.pow_add, h23, Nat.mul_assoc 8]
            omega
          have hv3 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) :=
            ⟨by omega, by omega, hv2⟩
          rw [heq3]
          exact certifyFast_sound 95 9 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
            ((3 + g2) :: gs2) pop8_g1_3 hv3
      · have hv4 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) :=
          ⟨by omega, hg1_ge4, by omega, hg2, hv2⟩
        have heq4 :
            evalClusters 1 (List.replicate 7 (1, 1)) (g1 :: g2 :: gs2) =
              evalClusters 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) := rfl
        rw [heq4]
        exact certifyFast_sound 95 9 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
          (g1 :: g2 :: gs2) pop8_g1_ge4 hv4

/-- Uniform Symbolic Popcount-8 Escape Theorem:
    every odd integer with `popcount x ≤ 8` either reaches `1` or visits an integer with
    `9 ≤ popcount (iterCollatz k x)`. -/
theorem odd_popcount_le_eight_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x ≤ 8) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 9 ≤ popcount (iterCollatz k x)) := by
  rcases Nat.lt_or_ge (popcount x) 8 with hlt | hge
  · rcases odd_popcount_le_seven_escapes_or_reaches_one x hx (by omega) with
      ⟨k, hk⟩ | ⟨k, hk8⟩
    · exact Or.inl ⟨k, hk⟩
    · have hk_pos : 1 ≤ iterCollatz k x := iterCollatz_pos k x (by omega)
      obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k x) hk_pos
      rw [← iterCollatz_add] at hm_odd hm_pop
      rcases Nat.lt_or_ge (popcount (iterCollatz (k + m) x)) 9 with hlt9 | h9
      · have hpop8 : popcount (iterCollatz (k + m) x) = 8 := by omega
        rcases odd_popcount_eq_eight_escapes_or_reaches_one (iterCollatz (k + m) x) hm_odd hpop8 with
          ⟨t, ht⟩ | ⟨t, ht⟩
        · exact Or.inl ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
        · exact Or.inr ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
      · exact Or.inr ⟨k + m, h9⟩
  · exact odd_popcount_eq_eight_escapes_or_reaches_one x hx (by omega)

/-- Global Popcount-8 Cycle Obstruction (`popcount (iterCollatz k n) ≤ 8`). -/
theorem no_nontrivial_cycle_popcount_le_eight (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 8) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 8 := hpop j
  rcases odd_popcount_le_eight_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
      ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Global Odd Popcount-8 Cycle Obstruction Theorem:
    every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer containing at
    least **nine `1`-bits** in binary (`9 ≤ popcount x`). -/
theorem no_nontrivial_cycle_odd_popcount_le_eight (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 8) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_eight n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by rw [iterCollatz_add]; exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

end CollatzLean
