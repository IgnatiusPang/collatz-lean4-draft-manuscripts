import CollatzLean.ClusterAutomaton
import CollatzLean.MultiplierBarrier
import CollatzLean.AdelicCycleBridge
import CollatzLean.Sieve2MB

namespace CollatzLean

/-!
# Phase 14C: Popcount-7 Cluster Automaton, `5n + 1` Contrast, & Adelic-Carry Cycle Synthesis

Extends `ClusterAutomaton.lean` (`popcount ≤ 6`), `MultiplierBarrier.lean` (`5n + 1`),
`CycleCarryLaw.lean`, `Sieve2MB.lean`, and `AdelicCycleBridge.lean`:

1. **Global Popcount-7 Cycle Obstruction (`no_nontrivial_cycle_odd_popcount_le_seven`):**
   Splits the `popcount = 7` reflected Horner bit-cluster tree into 8 bounded sub-branches
   (`≤ 1,800` nodes each), certifying unconditionally via pure kernel `decide` that EVERY nontrivial
   Collatz cycle in `ℕ` must visit an odd integer with **`8 ≤ popcount x`**.
2. **`5n + 1` Contrast (`five_n_plus_one_cycles_stay_popcount_le_four`):**
   Proves that under `5n + 1`, both periodic cycles (`n = 13` and `n = 17`) remain permanently
   inside `popcount ≤ 4`, demonstrating why `+1` carry avalanches require `3 < 4` contraction to
   force unbounded Hamming-weight growth.
3. **Adelic-Carry-Baker Synthesis (`syracuse_cycle_carry_deficit_lower`,
   `baker_cycle_drift_lower_bound`, `adelic_cycle_synthesis`):**
   Couples `iterShift2Adic p y = y` periodicity directly with `M = 2,097,153`, `p ≥ 12,824`,
   `8 ≤ popcount`, Syracuse Kummer carry-deficit `389 * o + 1 ≤ 665 * (∑ s₂(x_i) - ∑ c_{×3}(x_i))`,
   and `EffectiveBaker23` drift lower bounds.
-/

set_option maxRecDepth 40000 in
private theorem pop7_g1_1 :
    certifyCluster 110 8 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_2_g2_1 :
    certifyCluster 110 8 13 [(4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_2_g2_2_g3_1 :
    certifyCluster 110 8 53 [(6, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_2_g2_2_g3_2 :
    certifyCluster 110 8 85 [(7, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_2_g2_2_g3_ge3 :
    certifyCluster 110 8 21 [(7, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_2_g2_ge3 :
    certifyCluster 110 8 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_3 :
    certifyCluster 110 8 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxRecDepth 40000 in
private theorem pop7_g1_ge4 :
    certifyCluster 110 8 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem odd_popcount_eq_seven_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x = 7) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 8 ≤ popcount (iterCollatz k x)) := by
  obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp 6 x hx hpop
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
                evalClusters 1 (List.replicate 6 (1, 1)) (1 :: g2 :: gs2) =
                  evalClusters 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) := by
              simp only [List.replicate_succ, List.replicate_zero, evalClusters]
              rw [Nat.pow_add, Nat.pow_one, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ g2)]
              omega
            have hv1 : ValidGaps [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((1 + g2) :: gs2) :=
              ⟨by omega, by omega, hv2⟩
            rw [heq1]
            exact certifyCluster_sound 110 8 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
              ((1 + g2) :: gs2) pop7_g1_1 hv1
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
                      evalClusters 1 (List.replicate 6 (1, 1)) (2 :: 1 :: g3 :: gs3) =
                        evalClusters 13 [(4, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) := by
                    simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                    have h22 : 2 ^ 2 = 4 := rfl
                    have h23 : 2 ^ 3 = 8 := rfl
                    rw [h22, Nat.pow_one, Nat.pow_add, h23, Nat.mul_assoc 8]
                    omega
                  have hv21 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1)] ((3 + g3) :: gs3) :=
                    ⟨by omega, by omega, hv3⟩
                  rw [heq21]
                  exact certifyCluster_sound 110 8 13 [(4, 1), (1, 1), (1, 1), (1, 1)]
                    ((3 + g3) :: gs3) pop7_g1_2_g2_1 hv21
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
                            evalClusters 1 (List.replicate 6 (1, 1)) (2 :: 2 :: 1 :: g4 :: gs4) =
                              evalClusters 53 [(6, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) := by
                          simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                          have h22 : 2 ^ 2 = 4 := rfl
                          have h25 : 2 ^ 5 = 32 := rfl
                          rw [h22, Nat.pow_one, Nat.pow_add, h25, Nat.mul_assoc 32]
                          omega
                        have hv221 : ValidGaps [(6, 1), (1, 1), (1, 1)] ((5 + g4) :: gs4) :=
                          ⟨by omega, by omega, hv4⟩
                        rw [heq221]
                        exact certifyCluster_sound 110 8 53 [(6, 1), (1, 1), (1, 1)]
                          ((5 + g4) :: gs4) pop7_g1_2_g2_2_g3_1 hv221
                      · have hg3_eq : g3 = 2 := by omega
                        subst hg3_eq
                        have heq222 :
                            evalClusters 1 (List.replicate 6 (1, 1)) (2 :: 2 :: 2 :: g4 :: gs4) =
                              evalClusters 85 [(7, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) := by
                          simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                          have h22 : 2 ^ 2 = 4 := rfl
                          have h26 : 2 ^ 6 = 64 := rfl
                          rw [h22, Nat.pow_add, h26, Nat.mul_assoc 64]
                          omega
                        have hv222 : ValidGaps [(7, 1), (1, 1), (1, 1)] ((6 + g4) :: gs4) :=
                          ⟨by omega, by omega, hv4⟩
                        rw [heq222]
                        exact certifyCluster_sound 110 8 85 [(7, 1), (1, 1), (1, 1)]
                          ((6 + g4) :: gs4) pop7_g1_2_g2_2_g3_2 hv222
                  · have heq223 :
                        evalClusters 1 (List.replicate 6 (1, 1)) (2 :: 2 :: g3 :: gs3) =
                          evalClusters 21 [(7, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) := by
                      simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                      have h22 : 2 ^ 2 = 4 := rfl
                      have h24 : 2 ^ 4 = 16 := rfl
                      rw [h22, Nat.pow_add, h24, Nat.mul_assoc 16]
                      omega
                    have hv223 : ValidGaps [(7, 1), (1, 1), (1, 1), (1, 1)] ((4 + g3) :: gs3) :=
                      ⟨by omega, by omega, hv3⟩
                    rw [heq223]
                    exact certifyCluster_sound 110 8 21 [(7, 1), (1, 1), (1, 1), (1, 1)]
                      ((4 + g3) :: gs3) pop7_g1_2_g2_2_g3_ge3 hv223
            · have heq23 :
                  evalClusters 1 (List.replicate 6 (1, 1)) (2 :: g2 :: gs2) =
                    evalClusters 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) := by
                simp only [List.replicate_succ, List.replicate_zero, evalClusters]
                have h22 : 2 ^ 2 = 4 := rfl
                rw [Nat.pow_add, h22, Nat.mul_assoc 4]
                omega
              have hv23 : ValidGaps [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((2 + g2) :: gs2) :=
                ⟨by omega, by omega, hv2⟩
              rw [heq23]
              exact certifyCluster_sound 110 8 5 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
                ((2 + g2) :: gs2) pop7_g1_2_g2_ge3 hv23
        · have hg1_eq : g1 = 3 := by omega
          subst hg1_eq
          have heq3 :
              evalClusters 1 (List.replicate 6 (1, 1)) (3 :: g2 :: gs2) =
                evalClusters 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) := by
            simp only [List.replicate_succ, List.replicate_zero, evalClusters]
            have h23 : 2 ^ 3 = 8 := rfl
            rw [Nat.pow_add, h23, Nat.mul_assoc 8]
            omega
          have hv3 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] ((3 + g2) :: gs2) :=
            ⟨by omega, by omega, hv2⟩
          rw [heq3]
          exact certifyCluster_sound 110 8 9 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
            ((3 + g2) :: gs2) pop7_g1_3 hv3
      · have hv4 : ValidGaps [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) :=
          ⟨by omega, hg1_ge4, by omega, hg2, hv2⟩
        have heq4 :
            evalClusters 1 (List.replicate 6 (1, 1)) (g1 :: g2 :: gs2) =
              evalClusters 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (g1 :: g2 :: gs2) := rfl
        rw [heq4]
        exact certifyCluster_sound 110 8 1 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
          (g1 :: g2 :: gs2) pop7_g1_ge4 hv4

/-- Uniform Symbolic Popcount-7 Escape Theorem:
    every odd integer with `popcount x ≤ 7` either reaches `1` or visits an integer with
    `8 ≤ popcount (iterCollatz k x)`. -/
theorem odd_popcount_le_seven_escapes_or_reaches_one (x : Nat)
    (hx : x % 2 = 1) (hpop : popcount x ≤ 7) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 8 ≤ popcount (iterCollatz k x)) := by
  rcases Nat.lt_or_ge (popcount x) 7 with hlt | hge
  · rcases odd_popcount_le_six_escapes_or_reaches_one x hx (by omega) with
      ⟨k, hk⟩ | ⟨k, hk7⟩
    · exact Or.inl ⟨k, hk⟩
    · have hk_pos : 1 ≤ iterCollatz k x := iterCollatz_pos k x (by omega)
      obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k x) hk_pos
      rw [← iterCollatz_add] at hm_odd hm_pop
      rcases Nat.lt_or_ge (popcount (iterCollatz (k + m) x)) 8 with hlt8 | h8
      · have hpop7 : popcount (iterCollatz (k + m) x) = 7 := by omega
        rcases odd_popcount_eq_seven_escapes_or_reaches_one (iterCollatz (k + m) x) hm_odd hpop7 with
          ⟨t, ht⟩ | ⟨t, ht⟩
        · exact Or.inl ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
        · exact Or.inr ⟨(k + m) + t, by rw [iterCollatz_add]; exact ht⟩
      · exact Or.inr ⟨k + m, h8⟩
  · exact odd_popcount_eq_seven_escapes_or_reaches_one x hx (by omega)

/-- Global Popcount-7 Cycle Obstruction (`popcount (iterCollatz k n) ≤ 7`). -/
theorem no_nontrivial_cycle_popcount_le_seven (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 7) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 7 := hpop j
  rcases odd_popcount_le_seven_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
      ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Global Odd Popcount-7 Cycle Obstruction Theorem:
    every hypothetical nontrivial Collatz cycle in `ℕ` must visit an odd integer containing at
    least **eight `1`-bits** in binary (`8 ≤ popcount x`). -/
theorem no_nontrivial_cycle_odd_popcount_le_seven (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 7) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_seven n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by rw [iterCollatz_add]; exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

private def checkFivePopBound : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, n => decide (popFast (iterCollatzFive k n) ≤ 4) && checkFivePopBound k n

private theorem checkFivePopBound_sound (N n r : Nat) (h : checkFivePopBound N n = true)
    (hr : r < N) : popcount (iterCollatzFive r n) ≤ 4 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [checkFivePopBound, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge r N with hlt | hge
    · exact ih h.2 hlt
    · have hr_eq : r = N := by omega
      rw [hr_eq, ← popFast_eq_popcount]
      exact h.1

private theorem five_13_pop4_check : checkFivePopBound 10 13 = true := by decide

private theorem five_17_pop4_check : checkFivePopBound 10 17 = true := by decide

private theorem iterCollatzFive_period_mul_ps (p q c : Nat) (hcyc : iterCollatzFive p c = c) :
    iterCollatzFive (p * q) c = c := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iterCollatzFive_add, ih, hcyc]

private theorem iterCollatzFive_mod_period_ps (k p c : Nat) (hcyc : iterCollatzFive p c = c) :
    iterCollatzFive k c = iterCollatzFive (k % p) c := by
  have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
  calc
    iterCollatzFive k c = iterCollatzFive (p * (k / p) + k % p) c := by rw [hdm]
    _ = iterCollatzFive (k % p) (iterCollatzFive (p * (k / p)) c) := iterCollatzFive_add _ _ _
    _ = iterCollatzFive (k % p) c := by rw [iterCollatzFive_period_mul_ps p (k / p) c hcyc]

/-- Sharp `5n + 1` Contrasting Cycle Theorem:
    although `5n + 1` preserves `+1` carry avalanches (`five_preserves_plus_one_avalanche`),
    both nontrivial cycles `13` and `17` remain permanently within `popcount ≤ 4` for all `k`,
    demonstrating why `+1` carry growth without `3 < 4` contraction cannot prevent low-popcount cycles. -/
theorem five_n_plus_one_cycles_stay_popcount_le_four :
    ∀ k : Nat, popcount (iterCollatzFive k 13) ≤ 4 ∧ popcount (iterCollatzFive k 17) ≤ 4 := by
  intro k
  rw [iterCollatzFive_mod_period_ps k 10 13 five_cycle_at_13.1,
      iterCollatzFive_mod_period_ps k 10 17 five_cycle_at_17.1]
  have hk10 : k % 10 < 10 := Nat.mod_lt k (by omega)
  exact ⟨checkFivePopBound_sound 10 13 (k % 10) five_13_pop4_check hk10,
         checkFivePopBound_sound 10 17 (k % 10) five_17_pop4_check hk10⟩

private theorem oddSteps_add_p7 (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem evenSteps_add_p7 (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem sumBelow_shift_p7 (f : Nat → Nat) (o : Nat) :
    sumBelow f (o + 1) = f 0 + sumBelow (fun i => f (i + 1)) o := by
  induction o with
  | zero => simp [sumBelow]
  | succ o ih =>
    calc
      sumBelow f (o + 1 + 1) = sumBelow f (o + 1) + f (o + 1) := rfl
      _ = (f 0 + sumBelow (fun i => f (i + 1)) o) + f (o + 1) := by rw [ih]
      _ = f 0 + (sumBelow (fun i => f (i + 1)) o + f (o + 1)) := Nat.add_assoc _ _ _
      _ = f 0 + sumBelow (fun i => f (i + 1)) (o + 1) := rfl

private theorem sumSyracuseVal_succ_p7 (o x : Nat) :
    sumSyracuseVal (o + 1) x = syracuseVal x + sumSyracuseVal o (syracuseStep x) := by
  unfold sumSyracuseVal
  rw [sumBelow_shift_p7]
  rfl

private theorem iterCollatz_prefix_halving_p7 (x v i : Nat) (hx : x % 2 = 1)
    (hv : 2 ^ v * syracuseStep x = 3 * x + 1) (hi : i ≤ v) :
    iterCollatz (1 + i) x = 2 ^ (v - i) * syracuseStep x ∧
    oddSteps (1 + i) x = 1 ∧
    evenSteps (1 + i) x = i := by
  induction i with
  | zero =>
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · calc
        iterCollatz 1 x = collatzStep x := rfl
        _ = 3 * x + 1 := h1
        _ = 2 ^ v * syracuseStep x := hv.symm
        _ = 2 ^ (v - 0) * syracuseStep x := rfl
    · change (if (iterCollatz 0 x) % 2 = 0 then 0 else 1) = 1
      have h0 : iterCollatz 0 x = x := rfl
      rw [h0]; split <;> omega
    · change (if (iterCollatz 0 x) % 2 = 0 then 1 else 0) = 0
      have h0 : iterCollatz 0 x = x := rfl
      rw [h0]; split <;> omega
  | succ i ih =>
    obtain ⟨hiter_i, hodd_i, heven_i⟩ := ih (by omega)
    have hsplit : 1 + (i + 1) = (1 + i) + 1 := by omega
    have hsub : v - i = (v - (i + 1)) + 1 := by omega
    have hev_cur : (iterCollatz (1 + i) x) % 2 = 0 := by
      rw [hiter_i, hsub, Nat.pow_succ, Nat.mul_right_comm _ 2 _]
      omega
    have hc_cur : collatzStep (iterCollatz (1 + i) x) = iterCollatz (1 + i) x / 2 := by
      unfold collatzStep; split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, iterCollatz_add]
      change collatzStep (iterCollatz (1 + i) x) = _
      rw [hc_cur, hiter_i, hsub, Nat.pow_succ, Nat.mul_right_comm _ 2 _]
      omega
    · rw [hsplit, oddSteps_add_p7, hodd_i]
      have h1_odd : oddSteps 1 (iterCollatz (1 + i) x) = 0 := by
        change (if (iterCollatz 0 (iterCollatz (1 + i) x)) % 2 = 0 then 0 else 1) = 0
        have h0 : iterCollatz 0 (iterCollatz (1 + i) x) = iterCollatz (1 + i) x := rfl
        rw [h0]; split <;> omega
      rw [h1_odd]
    · rw [hsplit, evenSteps_add_p7, heven_i]
      have h1_ev : evenSteps 1 (iterCollatz (1 + i) x) = 1 := by
        change (if (iterCollatz 0 (iterCollatz (1 + i) x)) % 2 = 0 then 1 else 0) = 1
        have h0 : iterCollatz 0 (iterCollatz (1 + i) x) = iterCollatz (1 + i) x := rfl
        rw [h0]; split <;> omega
      rw [h1_ev]

private theorem iterCollatz_odd_eq_iterSyracuse_p7 :
    ∀ (k x : Nat), x % 2 = 1 → (iterCollatz k x) % 2 = 1 →
      iterSyracuse (oddSteps k x) x = iterCollatz k x ∧
      sumSyracuseVal (oddSteps k x) x = evenSteps k x := by
  intro k
  refine Nat.strongRecOn (motive := fun k => ∀ x, x % 2 = 1 → (iterCollatz k x) % 2 = 1 →
      iterSyracuse (oddSteps k x) x = iterCollatz k x ∧
      sumSyracuseVal (oddSteps k x) x = evenSteps k x) k ?_
  intro k ih x hxodd hkodd
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · simp [oddSteps, evenSteps, iterSyracuse, iterCollatz, sumSyracuseVal, sumBelow]
  · let v := syracuseVal x
    have hv_mul : 2 ^ v * syracuseStep x = 3 * x + 1 :=
      two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
    have hv_pos : 1 ≤ v := by
      by_cases hv0 : v = 0
      · have h20 : 2 ^ 0 = 1 := rfl
        have hsy_odd := syracuseStep_odd x
        rw [hv0, h20, Nat.one_mul] at hv_mul
        omega
      · omega
    have hnot_short : ¬ k < 1 + v := by
      intro hlt
      let i := k - 1
      have hi : 1 + i = k := by omega
      obtain ⟨hiter_i, _, _⟩ := iterCollatz_prefix_halving_p7 x v i hxodd hv_mul (by omega)
      rw [← hi, hiter_i] at hkodd
      have hsub_pos : 1 ≤ v - i := by omega
      have hsub_split : v - i = (v - i - 1) + 1 := by omega
      rw [hsub_split, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hkodd
      omega
    have hk_ge : 1 + v ≤ k := by omega
    let k' := k - (1 + v)
    have hsplit : k = (1 + v) + k' := by omega
    obtain ⟨hiter_v, hodd_v, heven_v⟩ :=
      iterCollatz_prefix_halving_p7 x v v hxodd hv_mul (Nat.le_refl v)
    have hsub0 : v - v = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.one_mul] at hiter_v
    have hk'_lt : k' < k := by omega
    have hk'_odd : (iterCollatz k' (syracuseStep x)) % 2 = 1 := by
      rw [← hiter_v, ← iterCollatz_add, ← hsplit]
      exact hkodd
    obtain ⟨ih1, ih2⟩ := ih k' hk'_lt (syracuseStep x) (syracuseStep_odd x) hk'_odd
    rw [hsplit, oddSteps_add_p7, evenSteps_add_p7, hiter_v, hodd_v, heven_v]
    refine ⟨?_, ?_⟩
    · rw [iterSyracuse_add 1 (oddSteps k' (syracuseStep x)) x]
      change iterSyracuse (oddSteps k' (syracuseStep x)) (syracuseStep x) = _
      rw [ih1, ← hiter_v, ← iterCollatz_add]
    · rw [Nat.add_comm 1, sumSyracuseVal_succ_p7, ih2]

private theorem exists_odd_iterate_in_cycle_p7 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    ∃ a, a < p ∧ (iterCollatz a n) % 2 = 1 := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have aux : ∀ k, 1 ≤ oddSteps k n → ∃ a, a < k ∧ (iterCollatz a n) % 2 = 1 := by
    intro k
    induction k with
    | zero => intro hm; simp [oddSteps] at hm
    | succ k ih =>
      intro hm
      simp only [oddSteps] at hm
      rcases Nat.mod_two_eq_zero_or_one (iterCollatz k n) with _hpar | hpar
      · have hk : 1 ≤ oddSteps k n := by
          split at hm <;> omega
        obtain ⟨a, ha_lt, ha_odd⟩ := ih hk
        exact ⟨a, by omega, ha_odd⟩
      · exact ⟨k, by omega, hpar⟩
  exact aux p hodd

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054_lt_p7 : 2 ^ 1054 < 3 ^ 665 := by
  decide

/-- Syracuse Cycle Carry-Deficit & `M = 2^21` Synthesis:
    any nontrivial Collatz cycle `(n, p)` satisfies `p ≥ 12,824` (`o ≥ 4,961`, `e ≥ 7,863`),
    must hit `8 ≤ popcount`, and its Syracuse carry deficit obeys
    `389 * o + 1 ≤ 665 * (sumPopcountSyracuse o x - sumMul3Carries o x)`. -/
theorem syracuse_cycle_carry_deficit_lower (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    4961 ≤ oddSteps p n ∧ 7863 ≤ evenSteps p n ∧ 12824 ≤ p ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n)) ∧
    ∃ x, x % 2 = 1 ∧ 2097153 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      389 * oddSteps p n + 1 ≤
        665 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨ho_ge, he_ge, hp_ge⟩ := nontrivial_cycle_min_period_12824 n p hn hp hcyc hnontriv
  have hpop8 : ∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n) := by
    by_cases hnot : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 7
    · exfalso
      exact hnontriv (no_nontrivial_cycle_odd_popcount_le_seven n p hn hp hcyc hnot)
    · rcases Classical.em (∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n)) with hex | hnex
      · exact hex
      · exfalso
        apply hnot
        intro k hk
        rcases Nat.lt_or_ge (popcount (iterCollatz k n)) 8 with h7 | h8
        · omega
        · exact False.elim (hnex ⟨k, hk, h8⟩)
  obtain ⟨a, _, hxodd⟩ := exists_odd_iterate_in_cycle_p7 n p hn hp hcyc
  let x := iterCollatz a n
  have hx_ge : 2097153 ≤ x := nontrivial_cycle_all_ge_2097153 n p hn hp hcyc hnontriv a
  have hcyc_x : iterCollatz p x = x := by
    calc
      iterCollatz p (iterCollatz a n) = iterCollatz (a + p) n := (iterCollatz_add a p n).symm
      _ = iterCollatz (p + a) n := by rw [Nat.add_comm]
      _ = iterCollatz a (iterCollatz p n) := iterCollatz_add p a n
      _ = iterCollatz a n := by rw [hcyc]
  have hodd_x : oddSteps p x = oddSteps p n := by
    have h1 : oddSteps (a + p) n = oddSteps a n + oddSteps p x := oddSteps_add_p7 a p n
    have h2 : oddSteps (p + a) n = oddSteps p n + oddSteps a (iterCollatz p n) := oddSteps_add_p7 p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  have heven_x : evenSteps p x = evenSteps p n := by
    have h1 : evenSteps (a + p) n = evenSteps a n + evenSteps p x := evenSteps_add_p7 a p n
    have h2 : evenSteps (p + a) n = evenSteps p n + evenSteps a (iterCollatz p n) := evenSteps_add_p7 p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  have hpx_odd : (iterCollatz p x) % 2 = 1 := by rw [hcyc_x]; exact hxodd
  obtain ⟨hsy, hval⟩ := iterCollatz_odd_eq_iterSyracuse_p7 p x hxodd hpx_odd
  rw [hcyc_x, hodd_x] at hsy
  rw [hodd_x, heven_x] at hval
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n := by
    have hr := cycle_ratio_bound n p hn hp hcyc
    exact stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      (by omega) conv_665_1054_lt_p7 hr
  refine ⟨ho_ge, he_ge, hp_ge, hpop8, x, hxodd, hx_ge, hsy, hval, ?_⟩
  omega

/-- Baker Drift Lower Bound for Periodic Shortcut Orbits:
    every nontrivial shortcut cycle `iterShortcut p x = x` satisfies
    `(2^p - 3^A) * x = shortcutDrift p x` (`3^A < 2^p`), and under `EffectiveBaker23`
    (`13,101 ≤ A`), **`3^A * x ≤ A^10 * shortcutDrift p x`**. -/
theorem baker_cycle_drift_lower_bound (p x : Nat) (hp : 1 ≤ p) (hx : 1 ≤ x)
    (hcyc : iterShortcut p x = x) (_hnontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    3 ^ shortcutOddSteps p x < 2 ^ p ∧
    (2 ^ p - 3 ^ shortcutOddSteps p x) * x = shortcutDrift p x ∧
    (EffectiveBaker23 → 13101 ≤ shortcutOddSteps p x →
      3 ^ shortcutOddSteps p x * x ≤ shortcutOddSteps p x ^ 10 * shortcutDrift p x) := by
  have hbs := shortcut_bohm_sontacchi p x
  rw [hcyc] at hbs
  have hA_pos : 1 ≤ shortcutOddSteps p x := by
    rcases Nat.eq_zero_or_pos (shortcutOddSteps p x) with h0 | hpos
    · exfalso
      have hd0 : ∀ k n, shortcutOddSteps k n = 0 → shortcutDrift k n = 0 := by
        intro k
        induction k with
        | zero => intro n _; rfl
        | succ k ih =>
          intro n ho
          simp only [shortcutOddSteps] at ho
          simp only [shortcutDrift]
          split
          · have : shortcutOddSteps k (shortcutStep n) = 0 := by omega
            rw [ih _ this]
          · exfalso
            rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
            · contradiction
            · simp [hm1] at ho
      rw [hd0 p x h0, h0, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hbs
      have h2p : 2 ≤ 2 ^ p := by
        have hsplit : p = 1 + (p - 1) := by omega
        rw [hsplit, Nat.pow_add]
        have h1 : 1 ≤ 2 ^ (p - 1) := one_le_pow_pos 2 _ (by omega)
        omega
      have hmul := Nat.mul_le_mul_right x h2p
      omega
    · exact hpos
  have hd_pos : 1 ≤ shortcutDrift p x := by
    have aux : ∀ k n, 1 ≤ shortcutOddSteps k n → 1 ≤ shortcutDrift k n := by
      intro k
      induction k with
      | zero => intro n ho; simp [shortcutOddSteps] at ho
      | succ k ih =>
        intro n ho
        simp only [shortcutOddSteps] at ho
        simp only [shortcutDrift]
        split
        · have : 1 ≤ shortcutOddSteps k (shortcutStep n) := by
            rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
            · simp [hm0] at ho; exact ho
            · omega
          have := ih _ this
          omega
        · have hpow : 1 ≤ 3 ^ shortcutOddSteps k (shortcutStep n) := one_le_pow_pos 3 _ (by omega)
          omega
    exact aux p x hA_pos
  have hlt : 3 ^ shortcutOddSteps p x < 2 ^ p := by
    have hmul : 3 ^ shortcutOddSteps p x * x < 2 ^ p * x := by omega
    rcases Nat.lt_or_ge (3 ^ shortcutOddSteps p x) (2 ^ p) with hok | hge
    · exact hok
    · have := Nat.mul_le_mul_right x hge
      omega
  have heq : (2 ^ p - 3 ^ shortcutOddSteps p x) * x = shortcutDrift p x := by
    rw [Nat.sub_mul]
    omega
  refine ⟨hlt, heq, ?_⟩
  intro hbaker hA_ge
  have hbak := hbaker (shortcutOddSteps p x) p hA_ge hlt
  have hmul := Nat.mul_le_mul_right x hbak
  rw [Nat.mul_right_comm _ (shortcutOddSteps p x ^ 10) x, heq,
      Nat.mul_comm _ (shortcutOddSteps p x ^ 10)] at hmul
  exact hmul

/-- Adelic-Carry-Period Synthesis Theorem:
    every nontrivial `2`-adic shift periodic point `y ∈ ℤ₂` (`1 ≤ p`, `iterShift2Adic p y = y`)
    whose inverse `invParityMap y = TwoAdicInt.ofNat n` (`1 ≤ n`, `n ∉ {1, 2}`) satisfies:
    - `2,097,153 ≤ n`,
    - embeds into a Collatz cycle `iterCollatz q n = n` of minimal period `12,824 ≤ q`,
    - visits an odd integer with `8 ≤ popcount`, and
    - obeys the `EffectiveBaker23` drift inequality `3^A * n ≤ A^10 * shortcutDrift p n`. -/
theorem adelic_cycle_synthesis (p : Nat) (y : TwoAdicInt) (n : Nat)
    (hp : 1 ≤ p) (hshift : iterShift2Adic p y = y) (hn : 1 ≤ n)
    (hinv : invParityMap y = TwoAdicInt.ofNat n)
    (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    2097153 ≤ n ∧
    (∃ q, 12824 ≤ q ∧ iterCollatz q n = n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n)) ∧
    (3 ^ shortcutOddSteps p n < 2 ^ p ∧
     (2 ^ p - 3 ^ shortcutOddSteps p n) * n = shortcutDrift p n ∧
     (EffectiveBaker23 → 13101 ≤ shortcutOddSteps p n →
       3 ^ shortcutOddSteps p n * n ≤ shortcutOddSteps p n ^ 10 * shortcutDrift p n)) := by
  have hy : y = parityMap (TwoAdicInt.ofNat n) := by
    have hr := congrArg parityMap hinv
    rw [parityMap_right_inv] at hr
    exact hr
  rw [hy] at hshift
  have hsc2 := (bernstein_lagarias_periodic_iff p (TwoAdicInt.ofNat n)).mpr hshift
  rw [iterShortcut2Adic_ofNat] at hsc2
  have hsc : iterShortcut p n = n := ofNat_injective (iterShortcut p n) n hsc2
  have hn4 : n ≠ 4 := by
    intro h4
    subst h4
    have hsplit : p = 1 + (p - 1) := by omega
    rw [hsplit, iterShortcut_add] at hsc
    have h1 : iterShortcut 1 4 = 2 := rfl
    rw [h1] at hsc
    have h12 : ∀ t m, (m = 1 ∨ m = 2) → iterShortcut t m = 1 ∨ iterShortcut t m = 2 := by
      intro t
      induction t with
      | zero => intro m hm; exact hm
      | succ t ih =>
        intro m hm
        simp only [iterShortcut]
        apply ih
        rcases hm with rfl | rfl <;> simp [shortcutStep]
    rcases h12 (p - 1) 2 (Or.inr rfl) with h41 | h42 <;> omega
  have hntriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4) := by
    intro h
    rcases h with rfl | rfl | rfl <;> contradiction
  have hemb_pos : ∀ m z, 1 ≤ m → ∃ k, 1 ≤ k ∧ iterCollatz k z = iterShortcut m z := by
    intro m z hm
    cases m with
    | zero => omega
    | succ m' =>
      obtain ⟨k', hk'⟩ := iterShortcut_embeds m' (shortcutStep z)
      rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
      · refine ⟨1 + k', by omega, ?_⟩
        rw [iterCollatz_add]
        have h1c : iterCollatz 1 z = shortcutStep z := by
          simp [iterCollatz, collatzStep, shortcutStep, hz0]
        rw [h1c, hk']
        rfl
      · refine ⟨2 + k', by omega, ?_⟩
        rw [iterCollatz_add]
        have hne : z % 2 ≠ 0 := by omega
        have hev : (3 * z + 1) % 2 = 0 := by omega
        have h1c : collatzStep z = 3 * z + 1 := by unfold collatzStep; simp [hne]
        have h2c : collatzStep (3 * z + 1) = (3 * z + 1) / 2 := by unfold collatzStep; simp [hev]
        have h2c_it : iterCollatz 2 z = shortcutStep z := by
          simp only [iterCollatz, h1c, h2c]
          unfold shortcutStep
          simp [hne]
        rw [h2c_it, hk']
        rfl
  obtain ⟨q, hq_pos, hq_it⟩ := hemb_pos p n hp
  have hcyc_q : iterCollatz q n = n := by rw [hq_it, hsc]
  have hn_2m : 2097153 ≤ n := nontrivial_cycle_all_ge_2097153 n q hn hq_pos hcyc_q hntriv 0
  obtain ⟨_, _, hq_12824⟩ := nontrivial_cycle_min_period_12824 n q hn hq_pos hcyc_q hntriv
  have hpop8 : ∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n) := by
    rcases Classical.em (∃ k, (iterCollatz k n) % 2 = 1 ∧ 8 ≤ popcount (iterCollatz k n)) with hex | hnex
    · exact hex
    · exfalso
      apply hntriv
      refine no_nontrivial_cycle_odd_popcount_le_seven n q hn hq_pos hcyc_q ?_
      intro k hk
      rcases Nat.lt_or_ge (popcount (iterCollatz k n)) 8 with h7 | h8
      · omega
      · exact False.elim (hnex ⟨k, hk, h8⟩)
  exact ⟨hn_2m, ⟨q, hq_12824, hcyc_q⟩, hpop8, baker_cycle_drift_lower_bound p n hp hn hsc hntriv⟩

end CollatzLean
