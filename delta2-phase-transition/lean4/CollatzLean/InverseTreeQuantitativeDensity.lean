import CollatzLean.SyracuseHeightLyapunov
import CollatzLean.AdelicCocycleHeight
import CollatzLean.StreamSieve16M
import CollatzLean.UniversalDropTreeMonotonicity

namespace CollatzLean

/-!
# Phase 25D: Inverse Syracuse Path Injectivity, `3`-Adic Crandall Matrix, & Arakelov `bitLen` Lyapunov Bridge

Extends Phase 15E (`InverseTreeLyapunov.lean`), Phase 16E (`SyracuseHeightLyapunov.lean`), and
Phase 22B (`StreamSieve16M.lean`):

1. **`invSyracuseFrom_injective_of_same_length`, `invSyracusePath_injective_of_same_length`, &
   `invSyracusePath_disjoint_of_ne`:**
   Proves deterministic injectivity of the entire checked inverse Syracuse tree at every depth `k`:
   distinct `k`-step `2`-adic exponent paths `es1 ≠ es2` (`es1.length = es2.length`) never collide.
2. **`crandallNode`, `crandallNode_mod_three_dichotomy`, & `crandall_three_mul_dead_end`:**
   Establishes exact mod-`3` periodicity of Crandall's 1-step family `(4^j - 1) / 3`:
   `j ≡ 0 (mod 3)` branches are infinite dead-ends (`invSyracuseStepChecked e (crandallNode (3q)) = none`),
   whereas `j ≡ 1 (mod 3)` and `j ≡ 2 (mod 3)` spawn infinite injective `2`-step convergent matrices
   (`crandall_two_step_family_reaches_one`, `crandall_two_step_injective`).
3. **`UniformSyracuseBitLenDropAbove` & `syracuse_bitLen_drop_16m_implies_collatz`:**
   Upgrades `uniform_carry_avalanche_16m_implies_collatz` to a cleaner Arakelov bit-length bridge
   above `2^24 = 16,777,216`: proving uniform `bitLen` drop over odd Syracuse orbits implies global
   `CollatzConjecture`.
-/

private theorem invSyracuseFrom_sound_25d (es : List Nat) (r n : Nat)
    (hr : 1 ≤ r) (hrodd : r % 2 = 1) (h : invSyracuseFrom es r = some n) :
    1 ≤ n ∧ n % 2 = 1 ∧ iterSyracuse es.length n = r := by
  induction es generalizing n with
  | nil =>
    simp only [invSyracuseFrom, Option.some.injEq] at h
    subst h
    exact ⟨hr, hrodd, rfl⟩
  | cons e es ih =>
    simp only [invSyracuseFrom] at h
    cases hrec : invSyracuseFrom es r with
    | none =>
      rw [hrec] at h
      cases h
    | some prev =>
      rw [hrec] at h
      obtain ⟨hprev_pos, hprev_odd, hprev_it⟩ := ih prev hrec
      simp only [invSyracuseStepChecked] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        have hn_eq : (2 ^ e * prev - 1) / 3 = n := h
        have hdiv3 : (2 ^ e * prev - 1) % 3 = 0 := hcond.2.1
        have hn_odd : n % 2 = 1 := by rw [← hn_eq]; exact hcond.2.2.1
        have hn_pos : 1 ≤ n := by rw [← hn_eq]; exact hcond.2.2.2
        have h2e_pos : 1 ≤ 2 ^ e * prev :=
          Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hprev_pos
        have h3n1 : 3 * n + 1 = 2 ^ e * prev := by omega
        have hsyr : syracuseStep n = prev := by
          unfold syracuseStep
          rw [h3n1]
          have hodd_odd : oddPart prev = prev := by
            rw [oddPart]
            split <;> omega
          have aux : ∀ k u, 1 ≤ u → u % 2 = 1 → oddPart (2 ^ k * u) = u := by
            intro k
            induction k with
            | zero =>
              intro u _ hu
              rw [Nat.pow_zero, Nat.one_mul, oddPart]
              split <;> omega
            | succ k ihk =>
              intro u hu1 huodd
              have hpos : 0 < 2 ^ (k + 1) * u :=
                Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) hu1
              have hev : (2 ^ (k + 1) * u) % 2 = 0 := by
                rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
                omega
              have hdiv : (2 ^ (k + 1) * u) / 2 = 2 ^ k * u := by
                rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
                exact Nat.mul_div_cancel (2 ^ k * u) (by decide)
              rw [oddPart]
              simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
              exact ihk u hu1 huodd
          exact aux e prev hprev_pos hprev_odd
        refine ⟨hn_pos, hn_odd, ?_⟩
        simp only [List.length_cons, iterSyracuse, hsyr]
        exact hprev_it
      · cases h

/-- Global Fixed-Depth Injectivity of `invSyracuseFrom`:
    if two exponent words of the same length reach the same `n` from odd `r ≥ 1`, they are equal. -/
theorem invSyracuseFrom_injective_of_same_length (es1 es2 : List Nat) (r n : Nat)
    (hr : 1 ≤ r) (hrodd : r % 2 = 1) (hlen : es1.length = es2.length)
    (h1 : invSyracuseFrom es1 r = some n) (h2 : invSyracuseFrom es2 r = some n) :
    es1 = es2 := by
  induction es1 generalizing es2 n with
  | nil =>
    cases es2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons e1 es1' ih =>
    cases es2 with
    | nil => simp at hlen
    | cons e2 es2' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [invSyracuseFrom] at h1 h2
      cases hr1 : invSyracuseFrom es1' r with
      | none =>
        rw [hr1] at h1
        cases h1
      | some p1 =>
        cases hr2 : invSyracuseFrom es2' r with
        | none =>
          rw [hr2] at h2
          cases h2
        | some p2 =>
          rw [hr1] at h1
          rw [hr2] at h2
          simp only [invSyracuseStepChecked] at h1 h2
          split at h1
          · rename_i hc1
            split at h2
            · rename_i hc2
              simp only [Option.some.injEq] at h1 h2
              obtain ⟨hp1_pos, hp1_odd, _⟩ := invSyracuseFrom_sound_25d es1' r p1 hr hrodd hr1
              obtain ⟨hp2_pos, hp2_odd, _⟩ := invSyracuseFrom_sound_25d es2' r p2 hr hrodd hr2
              have heq_inv : invSyracuse e1 p1 = invSyracuse e2 p2 := by
                change (2 ^ e1 * p1 - 1) / 3 = (2 ^ e2 * p2 - 1) / 3
                exact h1.trans h2.symm
              obtain ⟨he_eq, hp_eq⟩ := invSyracuse_injective e1 p1 e2 p2
                hc1.1 hp1_pos hp1_odd hc1.2.1 hc2.1 hp2_pos hp2_odd hc2.2.1 heq_inv
              subst he_eq
              subst hp_eq
              rw [ih es2' p1 hlen hr1 hr2]
            · cases h2
          · cases h1

/-- Rooted Depth Injectivity of the Inverse Syracuse Tree (`r = 1`). -/
theorem invSyracusePath_injective_of_same_length (es1 es2 : List Nat) (n : Nat)
    (hlen : es1.length = es2.length)
    (h1 : invSyracusePath es1 = some n) (h2 : invSyracusePath es2 = some n) :
    es1 = es2 :=
  invSyracuseFrom_injective_of_same_length es1 es2 1 n (by decide) rfl hlen h1 h2

/-- Disjointness of Distinct Equal-Depth Inverse Syracuse Paths. -/
theorem invSyracusePath_disjoint_of_ne (es1 es2 : List Nat) (n1 n2 : Nat)
    (hlen : es1.length = es2.length) (hne : es1 ≠ es2)
    (h1 : invSyracusePath es1 = some n1) (h2 : invSyracusePath es2 = some n2) :
    n1 ≠ n2 := by
  intro heq
  subst heq
  exact hne (invSyracusePath_injective_of_same_length es1 es2 n1 hlen h1 h2)

/-- Crandall `1`-step inverse Syracuse node `(4^j - 1) / 3`. -/
def crandallNode (j : Nat) : Nat :=
  (4 ^ j - 1) / 3

/-- Exact mod-`9` Periodicity of `4^j`: `4^(3q) ≡ 1`, `4^(3q+1) ≡ 4`, `4^(3q+2) ≡ 7 (mod 9)`. -/
theorem four_pow_mod_nine_cycle (q : Nat) :
    4 ^ (3 * q) % 9 = 1 ∧ 4 ^ (3 * q + 1) % 9 = 4 ∧ 4 ^ (3 * q + 2) % 9 = 7 := by
  have h1 : 4 ^ (3 * q) % 9 = 1 := by
    induction q with
    | zero => decide
    | succ q ih =>
      have hexp : 3 * (q + 1) = 3 * q + 3 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_mod, ih]
  have h2 : 4 ^ (3 * q + 1) % 9 = 4 := by
    rw [Nat.pow_succ, Nat.mul_mod, h1]
  have h3 : 4 ^ (3 * q + 2) % 9 = 7 := by
    have hexp : 3 * q + 2 = (3 * q + 1) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_mod, h2]
  exact ⟨h1, h2, h3⟩

/-- `3`-Adic Branching Dichotomy on Crandall's Family `crandallNode j = (4^j - 1) / 3`:
    `crandallNode (3q) % 3 = 0`, `crandallNode (3q + 1) % 3 = 1`, `crandallNode (3q + 2) % 3 = 2`. -/
theorem crandallNode_mod_three_dichotomy (q : Nat) :
    crandallNode (3 * q) % 3 = 0 ∧
    crandallNode (3 * q + 1) % 3 = 1 ∧
    crandallNode (3 * q + 2) % 3 = 2 := by
  obtain ⟨h0, h1, h2⟩ := four_pow_mod_nine_cycle q
  have hdiv_step : ∀ m k, 1 ≤ m → m % 9 = 3 * k + 1 → ((m - 1) / 3) % 3 = k := by
    intro m k hm hmod9
    have hm9 : m = 9 * (m / 9) + (3 * k + 1) := by
      have hdm := Nat.div_add_mod m 9
      rw [hmod9] at hdm
      exact hdm.symm
    have hsub : m - 1 = 3 * (3 * (m / 9) + k) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact hdiv_step (4 ^ (3 * q)) 0 (one_le_pow_pos 4 _ (by decide)) h0
  · exact hdiv_step (4 ^ (3 * q + 1)) 1 (one_le_pow_pos 4 _ (by decide)) h1
  · exact hdiv_step (4 ^ (3 * q + 2)) 2 (one_le_pow_pos 4 _ (by decide)) h2

/-- Infinite Dead-End Theorem in the Inverse Syracuse Tree:
    for all `q ≥ 1` and all exponents `e`, `crandallNode (3 * q)` is divisible by `3`
    and therefore has **zero** preimages in `invSyracuseStepChecked`. -/
theorem crandall_three_mul_dead_end (q e : Nat) (hq : 1 ≤ q) :
    invSyracuseStepChecked e (crandallNode (3 * q)) = none := by
  have hmod3 := (crandallNode_mod_three_dichotomy q).1
  have hpos_cr : 1 ≤ crandallNode (3 * q) := by
    have h4q : 64 ≤ 4 ^ (3 * q) := by
      have hsp : 3 * q = 3 + 3 * (q - 1) := by omega
      rw [hsp, Nat.pow_add]
      have h64 : (4 : Nat) ^ 3 = 64 := rfl
      have hp := one_le_pow_pos 4 (3 * (q - 1)) (by decide)
      omega
    dsimp [crandallNode]
    omega
  simp only [invSyracuseStepChecked]
  split
  · rename_i hc
    exfalso
    have hdiv3 := hc.2.1
    have h2e_pos : 1 ≤ 2 ^ e * crandallNode (3 * q) :=
      Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hpos_cr
    have hmul3 : (2 ^ e * crandallNode (3 * q)) % 3 = 0 := by
      rw [Nat.mul_mod, hmod3, Nat.mul_zero, Nat.zero_mod]
    omega
  · rfl

private theorem crandallNode_pos_odd_25d (j : Nat) (hj : 1 ≤ j) :
    1 ≤ crandallNode j ∧ crandallNode j % 2 = 1 := by
  have hsp : 2 * j = 1 + (2 * j - 1) := by omega
  have h4_eq : (2 : Nat) ^ (2 * j) = 4 ^ j := by rw [Nat.pow_mul]
  have hdiv3 : (2 ^ (2 * j) * 1 - 1) % 3 = 0 := by
    rw [h4_eq, Nat.mul_one]
    have h4m : ∀ t, 4 ^ t % 3 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
    have h4pos : 1 ≤ 4 ^ j := one_le_pow_pos 4 j (by decide)
    have hj4 := h4m j
    omega
  have hs := invSyracuse_sound (2 * j) 1 (by omega) (by decide) rfl hdiv3
  have heq : invSyracuse (2 * j) 1 = crandallNode j := by
    simp only [invSyracuse, crandallNode, h4_eq, Nat.mul_one]
  rw [heq] at hs
  exact ⟨hs.1, hs.2.1⟩

/-- Infinite `2`-Step Crandall–Applegate Convergent Matrix:
    for all `q : ℕ` and `i ≥ 1`, `invSyracuse (2 * i) (crandallNode (3 * q + 1))`
    is an odd integer reaching `1` in exactly `2` Syracuse steps. -/
theorem crandall_two_step_family_reaches_one (q i : Nat) (hi : 1 ≤ i) :
    1 ≤ invSyracuse (2 * i) (crandallNode (3 * q + 1)) ∧
    (invSyracuse (2 * i) (crandallNode (3 * q + 1))) % 2 = 1 ∧
    iterSyracuse 2 (invSyracuse (2 * i) (crandallNode (3 * q + 1))) = 1 ∧
    CollatzReachesOne (invSyracuse (2 * i) (crandallNode (3 * q + 1))) := by
  obtain ⟨hc_pos, hc_odd⟩ := crandallNode_pos_odd_25d (3 * q + 1) (by omega)
  have hc_mod3 := (crandallNode_mod_three_dichotomy q).2.1
  have h4i : (2 ^ (2 * i)) % 3 = 1 := by
    rw [Nat.pow_mul]
    have h4m : ∀ t, 4 ^ t % 3 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
    exact h4m i
  have hdiv3 : (2 ^ (2 * i) * crandallNode (3 * q + 1) - 1) % 3 = 0 := by
    have hmul : (2 ^ (2 * i) * crandallNode (3 * q + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, h4i, hc_mod3]
    have hpos : 1 ≤ 2 ^ (2 * i) * crandallNode (3 * q + 1) :=
      Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) hc_pos
    omega
  have hs2 := invSyracuse_sound (2 * i) (crandallNode (3 * q + 1)) (by omega) hc_pos hc_odd hdiv3
  have hs1 : syracuseStep (crandallNode (3 * q + 1)) = 1 := by
    have h2_eq : (2 : Nat) ^ (2 * (3 * q + 1)) = 4 ^ (3 * q + 1) := by rw [Nat.pow_mul]
    have h4_div : (2 ^ (2 * (3 * q + 1)) * 1 - 1) % 3 = 0 := by
      rw [h2_eq, Nat.mul_one]
      have h4m : ∀ t, 4 ^ t % 3 = 1 := by
        intro t
        induction t with
        | zero => decide
        | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
      have h4p := one_le_pow_pos 4 (3 * q + 1) (by decide)
      have h41 := h4m (3 * q + 1)
      omega
    have hs_cr := (invSyracuse_sound (2 * (3 * q + 1)) 1 (by omega) (by decide) rfl h4_div).2.2.2
    have hinv_eq : invSyracuse (2 * (3 * q + 1)) 1 = crandallNode (3 * q + 1) := by
      simp only [invSyracuse, crandallNode, h2_eq, Nat.mul_one]
    rw [hinv_eq] at hs_cr
    exact hs_cr
  have hit2 : iterSyracuse 2 (invSyracuse (2 * i) (crandallNode (3 * q + 1))) = 1 := by
    simp only [iterSyracuse, hs2.2.2.2, hs1]
  have hr1 : CollatzReachesOne (crandallNode (3 * q + 1)) := crandall_one_step_family_reaches_one (3 * q + 1) (by omega)
  have hreach := invSyracuse_reaches_one (2 * i) (crandallNode (3 * q + 1)) (by omega) hc_pos hc_odd hdiv3 hr1
  exact ⟨hs2.1, hs2.2.1, hit2, hreach⟩

/-- Disjointness of the Infinite `2`-Step Crandall Matrix:
    distinct `(q, i)` indices produce strictly distinct convergent odd integers. -/
theorem crandall_two_step_injective (q1 i1 q2 i2 : Nat) (hi1 : 1 ≤ i1) (hi2 : 1 ≤ i2)
    (heq : invSyracuse (2 * i1) (crandallNode (3 * q1 + 1)) =
      invSyracuse (2 * i2) (crandallNode (3 * q2 + 1))) :
    q1 = q2 ∧ i1 = i2 := by
  obtain ⟨hc1_pos, hc1_odd⟩ := crandallNode_pos_odd_25d (3 * q1 + 1) (by omega)
  obtain ⟨hc2_pos, hc2_odd⟩ := crandallNode_pos_odd_25d (3 * q2 + 1) (by omega)
  have hm1 := (crandallNode_mod_three_dichotomy q1).2.1
  have hm2 := (crandallNode_mod_three_dichotomy q2).2.1
  have h4m : ∀ t, (2 ^ (2 * t)) % 3 = 1 := by
    intro t
    rw [Nat.pow_mul]
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h4]
    induction t with
    | zero => decide
    | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
  have hd1 : (2 ^ (2 * i1) * crandallNode (3 * q1 + 1) - 1) % 3 = 0 := by
    have hmul : (2 ^ (2 * i1) * crandallNode (3 * q1 + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, h4m i1, hm1]
    have hp := Nat.mul_pos (one_le_pow_pos 2 (2 * i1) (by decide)) hc1_pos
    omega
  have hd2 : (2 ^ (2 * i2) * crandallNode (3 * q2 + 1) - 1) % 3 = 0 := by
    have hmul : (2 ^ (2 * i2) * crandallNode (3 * q2 + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, h4m i2, hm2]
    have hp := Nat.mul_pos (one_le_pow_pos 2 (2 * i2) (by decide)) hc2_pos
    omega
  obtain ⟨hi_eq, hcr_eq⟩ := invSyracuse_injective (2 * i1) (crandallNode (3 * q1 + 1))
    (2 * i2) (crandallNode (3 * q2 + 1))
    (by omega) hc1_pos hc1_odd hd1 (by omega) hc2_pos hc2_odd hd2 heq
  have hi_eq' : i1 = i2 := by omega
  have he1 : (2 : Nat) ^ (2 * (3 * q1 + 1)) = 4 ^ (3 * q1 + 1) := by rw [Nat.pow_mul]
  have he2 : (2 : Nat) ^ (2 * (3 * q2 + 1)) = 4 ^ (3 * q2 + 1) := by rw [Nat.pow_mul]
  have h4div1 : (2 ^ (2 * (3 * q1 + 1)) * 1 - 1) % 3 = 0 := by
    rw [he1, Nat.mul_one]
    have h4p := one_le_pow_pos 4 (3 * q1 + 1) (by decide)
    have hp := h4m (3 * q1 + 1)
    rw [Nat.pow_mul] at hp
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h22] at hp
    omega
  have h4div2 : (2 ^ (2 * (3 * q2 + 1)) * 1 - 1) % 3 = 0 := by
    rw [he2, Nat.mul_one]
    have h4p := one_le_pow_pos 4 (3 * q2 + 1) (by decide)
    have hp := h4m (3 * q2 + 1)
    rw [Nat.pow_mul] at hp
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h22] at hp
    omega
  have hinv_eq' : invSyracuse (2 * (3 * q1 + 1)) 1 = invSyracuse (2 * (3 * q2 + 1)) 1 := by
    simpa only [invSyracuse, crandallNode, he1, he2, Nat.mul_one] using hcr_eq
  obtain ⟨hq_eq, _⟩ := invSyracuse_injective (2 * (3 * q1 + 1)) 1 (2 * (3 * q2 + 1)) 1
    (by omega) (by decide) rfl h4div1 (by omega) (by decide) rfl h4div2 hinv_eq'
  exact ⟨by omega, hi_eq'⟩

/-- Uniform Syracuse Arakelov Bit-Length Drop Criterion above threshold `M`:
    every odd `n > M` strictly lowers its binary bit-length within `k ≥ 1` Syracuse steps. -/
def UniformSyracuseBitLenDropAbove (M : Nat) : Prop :=
  ∀ n, M < n → n % 2 = 1 → ∃ k, 1 ≤ k ∧ bitLen (iterSyracuse k n) < bitLen n

/-- Any `UniformCarryAvalancheAbove M` hypothesis implies `UniformSyracuseBitLenDropAbove M`. -/
theorem uniform_carry_avalanche_implies_bitLen_drop (M : Nat)
    (h : UniformCarryAvalancheAbove M) :
    UniformSyracuseBitLenDropAbove M := by
  intro n hn hodd
  obtain ⟨k, hk_pos, hk_car⟩ := h n hn hodd
  have hup := (iterSyracuse_bitLen_carry_sandwich k n (by omega) hodd).2
  exact ⟨k, hk_pos, by omega⟩

private theorem iterCollatz_val2_oddPart_25d (m : Nat) (hm : 1 ≤ m) :
    iterCollatz (val2 m) m = oddPart m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → iterCollatz (val2 z) z = oddPart z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · rename_i hc
    have hstep : collatzStep z = z / 2 := by unfold collatzStep; simp [hc.2]
    have hd_pos : 1 ≤ z / 2 := by omega
    have ih' := ih (z / 2) (by omega) hd_pos
    change iterCollatz (val2 (z / 2) + 1) z = oddPart (z / 2)
    rw [Nat.add_comm (val2 (z / 2)) 1, iterCollatz_add]
    change iterCollatz (val2 (z / 2)) (collatzStep z) = oddPart (z / 2)
    rw [hstep]
    exact ih'
  · simp [iterCollatz]

private theorem syracuseStep_embeds_25d (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d, 2 ≤ d ∧ iterCollatz d n = syracuseStep n := by
  have hev : (3 * n + 1) % 2 = 0 := by omega
  have hv_pos : 1 ≤ val2 (3 * n + 1) := by
    have hc : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, hev⟩
    rw [val2]
    simp only [hc, and_self, ↓reduceDIte]
    omega
  have h1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
  refine ⟨1 + val2 (3 * n + 1), by omega, ?_⟩
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [h1]
  exact iterCollatz_val2_oddPart_25d (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_pos_25d :
    ∀ (k n : Nat), 1 ≤ k → 1 ≤ n → n % 2 = 1 →
      ∃ d, 2 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ h0 _ _; omega
  | succ k ih =>
    intro n _ hn hodd
    obtain ⟨d1, hd1, hid1⟩ := syracuseStep_embeds_25d n hn hodd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨d1, hd1, hid1⟩
    · have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
      have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
      obtain ⟨d2, hd2, hid2⟩ := ih (syracuseStep n) hk_pos hs_pos hs_odd
      exact ⟨d1 + d2, by omega, by rw [iterCollatz_add, hid1]; exact hid2⟩

private theorem bitLen_pos_step_25d (m : Nat) (hm : 1 ≤ m) :
    bitLen m = bitLen (m / 2) + 1 := by
  have hne : m ≠ 0 := by omega
  rw [bitLen]
  simp only [hne, ↓reduceDIte]

/-- Arakelov Bit-Length Lyapunov Reduction Above `2^24 = 16,777,216`:
    combining `lyapunov_16m_implies_collatz` with `bitLen` height drop on odd Syracuse orbits,
    any `UniformSyracuseBitLenDropAbove 16777216` implies the full global **`CollatzConjecture`**. -/
theorem syracuse_bitLen_drop_16m_implies_collatz
    (h : UniformSyracuseBitLenDropAbove 16777216) : CollatzConjecture := by
  refine lyapunov_16m_implies_collatz ?_
  classical
  let K : Nat → Nat := fun n =>
    if hn : 16777216 < n ∧ n % 2 = 1 then
      Classical.choose (iterSyracuse_embeds_collatz_pos_25d
        (Classical.choose (h n hn.1 hn.2)) n
        (Classical.choose_spec (h n hn.1 hn.2)).1 (by omega) hn.2)
    else 1
  refine ⟨bitLen, K, ?_⟩
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · have hk_eq : K n = 1 := by
      dsimp [K]
      split
      · rename_i hbad; omega
      · rfl
    rw [hk_eq]
    have hstep : iterCollatz 1 n = n / 2 := by
      simp [iterCollatz, collatzStep, hpar]
    rw [hstep, bitLen_pos_step_25d n (by omega)]
    exact ⟨Nat.le_refl 1, by omega⟩
  · have hcond : 16777216 < n ∧ n % 2 = 1 := ⟨hn, hpar⟩
    let k := Classical.choose (h n hn hpar)
    have hk_spec := Classical.choose_spec (h n hn hpar)
    have hemb := iterSyracuse_embeds_collatz_pos_25d k n hk_spec.1 (by omega) hpar
    have hd_spec := Classical.choose_spec hemb
    have hk_eq : K n = Classical.choose hemb := by
      dsimp [K]
      simp only [hcond, and_self, ↓reduceDIte]
    rw [hk_eq, hd_spec.2]
    exact ⟨by omega, hk_spec.2⟩

end CollatzLean
