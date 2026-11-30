import CollatzLean.PopcountNineA

namespace CollatzLean

/-!
# Phase 18A-2: Global Double-Digit Popcount-9 Cycle Obstruction (`10 ≤ popcount`)

Completes the `g1 = 2` Horner sub-tree of `popcount = 9` across 11 kernel-verified branches
and combines with `PopcountNineA.lean` and `PopcountEight.lean`:

* **`odd_popcount_le_nine_escapes_or_reaches_one`:** every odd integer with `popcount x ≤ 9`
  either reaches `1` or visits an integer with **`10 ≤ popcount (iterCollatz k x)`**.
* **`no_nontrivial_cycle_odd_popcount_le_nine`:** no nontrivial Collatz cycle in `ℕ` can stay
  within odd `popcount ≤ 9` (every nontrivial cycle must hit double-digit Hamming weight
  **`10 ≤ popcount x`**).
-/

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_1_1 :
    certifyFast9 110 10 29 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_1_ge2 :
    certifyFast9 110 10 13 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_1 :
    certifyFast9 110 10 53 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_2_1 :
    certifyFast9 110 10 213 [(8, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_2_2_1 :
    certifyFast9 110 10 853 [(10, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_2_2_2 :
    certifyFast9 110 10 1365 [(11, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_2_2_ge3 :
    certifyFast9 110 10 341 [(11, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_2_ge3 :
    certifyFast9 110 10 85 [(9, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_2_ge3 :
    certifyFast9 110 10 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_3 :
    certifyFast9 110 10 37 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem pop9_2_ge4 :
    certifyFast9 110 10 5 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem pop9_branch_g1_eq_2 (g2 : Nat) (gs2 : List Nat)
    (hv : ValidGaps (List.replicate 8 (1, 1)) (2 :: g2 :: gs2)) :
    (∃ k, iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (2 :: g2 :: gs2)) = 1) ∨
    (∃ k, 10 ≤ popcount (iterCollatz k (evalClusters 1 (List.replicate 8 (1, 1)) (2 :: g2 :: gs2)))) := by
  rcases hv with ⟨_, _, _, hg2, hv2⟩
  rcases Nat.lt_or_ge g2 4 with hg2_lt4 | hg2_ge4
  · rcases Nat.lt_or_ge g2 3 with hg2_lt3 | hg2_ge3
    · rcases Nat.lt_or_ge g2 2 with hg2_lt2 | hg2_ge2
      · have hg2_eq : g2 = 1 := by omega
        subst hg2_eq
        cases gs2 with
        | nil => cases hv2
        | cons g3 gs3 =>
          obtain ⟨_, hg3, hv3⟩ := hv2
          rcases Nat.lt_or_ge g3 2 with hg3_lt2 | hg3_ge2
          · have hg3_eq : g3 = 1 := by omega
            subst hg3_eq
            cases gs3 with
            | nil => cases hv3
            | cons g4 gs4 =>
              obtain ⟨_, hg4, hv4⟩ := hv3
              have heq211 :
                  evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 1 :: 1 :: g4 :: gs4) =
                    evalClusters 29 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g4) :: gs4) := by
                dsimp only [List.replicate_succ, List.replicate_zero]
                rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb, evalClusters_absorb]
                exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
              have hv211 : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g4) :: gs4) :=
                ⟨by omega, by omega, hv4⟩
              rw [heq211]
              exact certifyFast9_sound 110 10 29 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                ((4 + g4) :: gs4) pop9_2_1_1 hv211
          · have heq21g :
                evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 1 :: g3 :: gs3) =
                  evalClusters 13 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) := by
              dsimp only [List.replicate_succ, List.replicate_zero]
              rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb]
              exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
            have hv21g : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) :=
              ⟨by omega, by omega, hv3⟩
            rw [heq21g]
            exact certifyFast9_sound 110 10 13 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
              ((3 + g3) :: gs3) pop9_2_1_ge2 hv21g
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
                    evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 2 :: 1 :: g4 :: gs4) =
                      evalClusters 53 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) := by
                  dsimp only [List.replicate_succ, List.replicate_zero]
                  rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb, evalClusters_absorb]
                  exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                have hv221 : ValidGaps [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) :=
                  ⟨by omega, by omega, hv4⟩
                rw [heq221]
                exact certifyFast9_sound 110 10 53 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                  ((5 + g4) :: gs4) pop9_2_2_1 hv221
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
                          evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 2 :: 2 :: 1 :: g5 :: gs5) =
                            evalClusters 213 [(8, 1), (1, 1), (1, 1), (1, 1)] ((7 + g5) :: gs5) := by
                        dsimp only [List.replicate_succ, List.replicate_zero]
                        rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb,
                            evalClusters_absorb, evalClusters_absorb]
                        exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                      have hv2221 : ValidGaps [(8, 1), (1, 1), (1, 1), (1, 1)] ((7 + g5) :: gs5) :=
                        ⟨by omega, by omega, hv5⟩
                      rw [heq2221]
                      exact certifyFast9_sound 110 10 213 [(8, 1), (1, 1), (1, 1), (1, 1)]
                        ((7 + g5) :: gs5) pop9_2_2_2_1 hv2221
                    · have hg4_eq : g4 = 2 := by omega
                      subst hg4_eq
                      rcases Nat.lt_or_ge g5 3 with hg5_lt3 | hg5_ge3
                      · cases gs5 with
                        | nil => cases hv5
                        | cons g6 gs6 =>
                          obtain ⟨_, hg6, hv6⟩ := hv5
                          rcases Nat.lt_or_ge g5 2 with hg5_lt2 | hg5_ge2
                          · have hg5_eq : g5 = 1 := by omega
                            subst hg5_eq
                            have heq22221 :
                                evalClusters 1 (List.replicate 8 (1, 1))
                                  (2 :: 2 :: 2 :: 2 :: 1 :: g6 :: gs6) =
                                  evalClusters 853 [(10, 1), (1, 1), (1, 1)] ((9 + g6) :: gs6) := by
                              dsimp only [List.replicate_succ, List.replicate_zero]
                              rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb,
                                  evalClusters_absorb, evalClusters_absorb, evalClusters_absorb]
                              exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                            have hv22221 : ValidGaps [(10, 1), (1, 1), (1, 1)] ((9 + g6) :: gs6) :=
                              ⟨by omega, by omega, hv6⟩
                            rw [heq22221]
                            exact certifyFast9_sound 110 10 853 [(10, 1), (1, 1), (1, 1)]
                              ((9 + g6) :: gs6) pop9_2_2_2_2_1 hv22221
                          · have hg5_eq : g5 = 2 := by omega
                            subst hg5_eq
                            have heq22222 :
                                evalClusters 1 (List.replicate 8 (1, 1))
                                  (2 :: 2 :: 2 :: 2 :: 2 :: g6 :: gs6) =
                                  evalClusters 1365 [(11, 1), (1, 1), (1, 1)] ((10 + g6) :: gs6) := by
                              dsimp only [List.replicate_succ, List.replicate_zero]
                              rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb,
                                  evalClusters_absorb, evalClusters_absorb, evalClusters_absorb]
                              exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                            have hv22222 : ValidGaps [(11, 1), (1, 1), (1, 1)] ((10 + g6) :: gs6) :=
                              ⟨by omega, by omega, hv6⟩
                            rw [heq22222]
                            exact certifyFast9_sound 110 10 1365 [(11, 1), (1, 1), (1, 1)]
                              ((10 + g6) :: gs6) pop9_2_2_2_2_2 hv22222
                      · have heq2222g :
                            evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 2 :: 2 :: 2 :: g5 :: gs5) =
                              evalClusters 341 [(11, 1), (1, 1), (1, 1), (1, 1)] ((8 + g5) :: gs5) := by
                          dsimp only [List.replicate_succ, List.replicate_zero]
                          rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb,
                              evalClusters_absorb, evalClusters_absorb]
                          exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                        have hv2222g : ValidGaps [(11, 1), (1, 1), (1, 1), (1, 1)] ((8 + g5) :: gs5) :=
                          ⟨by omega, by omega, hv5⟩
                        rw [heq2222g]
                        exact certifyFast9_sound 110 10 341 [(11, 1), (1, 1), (1, 1), (1, 1)]
                          ((8 + g5) :: gs5) pop9_2_2_2_2_ge3 hv2222g
                · have heq222g :
                      evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 2 :: 2 :: g4 :: gs4) =
                        evalClusters 85 [(9, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) := by
                    dsimp only [List.replicate_succ, List.replicate_zero]
                    rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb,
                        evalClusters_absorb]
                    exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
                  have hv222g : ValidGaps [(9, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) :=
                    ⟨by omega, by omega, hv4⟩
                  rw [heq222g]
                  exact certifyFast9_sound 110 10 85 [(9, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                    ((6 + g4) :: gs4) pop9_2_2_2_ge3 hv222g
          · have heq22g :
                evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 2 :: g3 :: gs3) =
                  evalClusters 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) := by
              dsimp only [List.replicate_succ, List.replicate_zero]
              rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb]
              exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
            have hv22g : ValidGaps [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) :=
              ⟨by omega, by omega, hv3⟩
            rw [heq22g]
            exact certifyFast9_sound 110 10 21 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
              ((4 + g3) :: gs3) pop9_2_2_ge3 hv22g
    · have hg2_eq : g2 = 3 := by omega
      subst hg2_eq
      cases gs2 with
      | nil => cases hv2
      | cons g3 gs3 =>
        obtain ⟨_, hg3, hv3⟩ := hv2
        have heq23 :
            evalClusters 1 (List.replicate 8 (1, 1)) (2 :: 3 :: g3 :: gs3) =
              evalClusters 37 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((5 + g3) :: gs3) := by
          dsimp only [List.replicate_succ, List.replicate_zero]
          rw [evalClusters_start_peel, evalClusters_absorb, evalClusters_absorb]
          exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
        have hv23 : ValidGaps [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((5 + g3) :: gs3) :=
          ⟨by omega, by omega, hv3⟩
        rw [heq23]
        exact certifyFast9_sound 110 10 37 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
          ((5 + g3) :: gs3) pop9_2_3 hv23
  · have heq2g :
        evalClusters 1 (List.replicate 8 (1, 1)) (2 :: g2 :: gs2) =
          evalClusters 5 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) := by
      dsimp only [List.replicate_succ, List.replicate_zero]
      rw [evalClusters_start_peel, evalClusters_absorb]
      exact eq_evalClusters_absorb _ _ _ _ _ _ _ _ rfl rfl
    have hv2g : ValidGaps [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) :=
      ⟨by omega, by omega, hv2⟩
    rw [heq2g]
    exact certifyFast9_sound 110 10 5 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
      ((2 + g2) :: gs2) pop9_2_ge4 hv2g

private theorem odd_popcount_eq_nine_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x = 9) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 10 ≤ popcount (iterCollatz k x)) := by
  obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 8 x hx hpop
  cases gs with
  | nil => cases hv
  | cons g1 gs1 =>
    cases gs1 with
    | nil => cases hv.2.2
    | cons g2 gs2 =>
      rw [heq]
      rcases Nat.lt_or_ge g1 3 with hg1_lt3 | hg1_ge3
      · rcases Nat.lt_or_ge g1 2 with hg1_lt2 | hg1_ge2
        · have hg1_eq : g1 = 1 := by
            have := hv.1
            have := hv.2.1
            omega
          subst hg1_eq
          exact pop9_branch_g1_eq_1 g2 gs2 hv
        · have hg1_eq : g1 = 2 := by
            have := hv.2.1
            omega
          subst hg1_eq
          exact pop9_branch_g1_eq_2 g2 gs2 hv
      · exact pop9_branch_g1_ge_3 g1 g2 gs2 hg1_ge3 hv

/-- Uniform Symbolic Popcount-9 Escape Theorem:
    every odd integer with `popcount x ≤ 9` either reaches `1` or visits an integer with
    double-digit binary Hamming weight `10 ≤ popcount (iterCollatz k x)`. -/
theorem odd_popcount_le_nine_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x ≤ 9) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 10 ≤ popcount (iterCollatz k x)) := by
  rcases Nat.lt_or_ge (popcount x) 9 with hlt | hge
  · rcases odd_popcount_le_eight_escapes_or_reaches_one x hx (by omega) with
      ⟨k, hk⟩ | ⟨k, hk9⟩
    · exact Or.inl ⟨k, hk⟩
    · have hk_pos : 1 ≤ iterCollatz k x := iterCollatz_pos k x (by omega)
      obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k x) hk_pos
      rw [← iterCollatz_add] at hm_odd hm_pop
      rcases Nat.lt_or_ge (popcount (iterCollatz (k + m) x)) 10 with hlt10 | h10
      · have hpop9 : popcount (iterCollatz (k + m) x) = 9 := by omega
        rcases odd_popcount_eq_nine_escapes_or_reaches_one (iterCollatz (k + m) x) hm_odd hpop9 with
          ⟨t, ht⟩ | ⟨t, ht⟩
        · exact Or.inl ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
        · exact Or.inr ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
      · exact Or.inr ⟨k + m, h10⟩
  · exact odd_popcount_eq_nine_escapes_or_reaches_one x hx (by omega)

/-- Global Popcount-9 Cycle Obstruction (`popcount (iterCollatz k n) ≤ 9`). -/
theorem no_nontrivial_cycle_popcount_le_nine (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 9) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 9 := hpop j
  rcases odd_popcount_le_nine_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
      ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Global Odd Popcount-9 Cycle Obstruction Theorem:
    every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer containing at
    least **ten `1`-bits** in binary (`10 ≤ popcount x`). -/
theorem no_nontrivial_cycle_odd_popcount_le_nine (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 9) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_nine n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by rw [iterCollatz_add]; exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

end CollatzLean
