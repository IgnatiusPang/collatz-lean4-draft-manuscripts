import CollatzLean.CentillionCarrySynthesis
import CollatzLean.UniversalDropTreeMonotonicity
import CollatzLean.SteinerTwoCircuitObstruction
import CollatzLean.LorenzBorelEigenvalueRigidity
import CollatzLean.ThreeAdicProfiniteMeasure

namespace CollatzLean

/-!
# Phase 24E: `{2, 3, 6^⊥}` Adelic Valuation Splitting & `(111202, 176251)` Carry Synthesis

Unifies all five Phase 24 tracks (`UniversalDropTreeMonotonicity`, `SteinerTwoCircuitObstruction`,
`LorenzBorelEigenvalueRigidity`, `ThreeAdicProfiniteMeasure`, and `AdelicProductCarrySynthesis`):

1. **`val3`, `noThreePart`, `coprime6Part`, & `adelic_two_three_factorization`:**
   Proves the exact global `{2, 3, 6^⊥}` valuation factorization for every positive integer:
   `2 ^ val2 m * 3 ^ val3 m * coprime6Part m = m` with `coprime6Part m % 2 = 1` and `3 ∤ coprime6Part m`.
2. **`val3_syracuseStep_eq_zero`, `wordToBorel_det_pure_two_three`, & `cycle_collatzDrift_adelic_splitting`:**
   Proves `val3 (syracuseStep x) = 0`, shows `det (wordToBorel w)` is a pure `{2, 3}` `S`-unit
   (`coprime6Part = 1`, `val2 = e(w)`, `val3 = o(w)`), and decomposes every nontrivial cycle drift
   into exact local components at places `2`, `3`, and `6^⊥`.
3. **`nontrivial_cycle_carry_and_runs_111202`:**
   Sharpens `(665, 1054)` (`389/665 ≈ 0.58496`) to **`(111202, 176251)` (`65049/111202 ≈ 0.5849625`)**
   and upgrades Kummer's nontrivial-cycle carry law (`popcount ≥ 2` on every odd vertex `≥ 3`)
   to **`3 * oddSteps p n ≤ sumMul3Carries + sumSyracuseVal`**.
4. **`syracuse_cycle_runs_and_carries_36k_floor` & `m_le_18_cycle_runs_and_carries_centillion_3x_floor`:**
   Upgrades the global (`2^24`) combined carry floor to **`36,828`** and the Centillion `m ≤ 18`
   combined carry floor by `1.5×` to **`> 5.736 × 10³⁰³`**.
5. **`master_phase24_cycle_obstructions`:**
   Master synthesis of Phase 1–24 obstructions across `{2, 3, 6^⊥}`, `det P(w) ≥ 5`, `2`-circuit
   `v_2` locking, `(111202, 176251)` runs/carries, Centillion `m ≤ 18` bounds, and `864M` vertex floors.
-/

/-- Exact `3`-adic valuation `v₃(m)` (largest `k` with `3^k ∣ m`, `val3 0 = 0`). -/
def val3 (m : Nat) : Nat :=
  if h : 0 < m ∧ m % 3 = 0 then val3 (m / 3) + 1 else 0
termination_by m
decreasing_by omega

/-- Maximal divisor of `m` coprime to `3` (`m / 3 ^ val3 m`). -/
def noThreePart (m : Nat) : Nat :=
  if h : 0 < m ∧ m % 3 = 0 then noThreePart (m / 3) else m
termination_by m
decreasing_by omega

/-- Maximal divisor of `m` coprime to `6` (`m / (2 ^ val2 m * 3 ^ val3 m)`). -/
def coprime6Part (m : Nat) : Nat :=
  noThreePart (oddPart m)

/-- Exact `3`-adic factorization `3 ^ val3 m * noThreePart m = m` for `1 ≤ m`. -/
theorem three_pow_val3_mul_noThreePart (m : Nat) (hm : 1 ≤ m) :
    3 ^ val3 m * noThreePart m = m ∧ 1 ≤ noThreePart m ∧ noThreePart m % 3 ≠ 0 := by
  refine Nat.strongRecOn
    (motive := fun z => 1 ≤ z → 3 ^ val3 z * noThreePart z = z ∧ 1 ≤ noThreePart z ∧ noThreePart z % 3 ≠ 0)
    m ?_ hm
  intro z ih hz
  have hv : val3 z = if h : 0 < z ∧ z % 3 = 0 then val3 (z / 3) + 1 else 0 := by rw [val3]
  have hn : noThreePart z = if h : 0 < z ∧ z % 3 = 0 then noThreePart (z / 3) else z := by
    rw [noThreePart]
  rw [hv, hn]
  split
  · rename_i hc
    have hzd_lt : z / 3 < z := by omega
    have hzd_pos : 1 ≤ z / 3 := by omega
    obtain ⟨hmul, hpos, hmod⟩ := ih (z / 3) hzd_lt hzd_pos
    refine ⟨?_, hpos, hmod⟩
    calc
      3 ^ (val3 (z / 3) + 1) * noThreePart (z / 3)
          = (3 ^ val3 (z / 3) * 3) * noThreePart (z / 3) := by rw [Nat.pow_succ]
      _ = (3 ^ val3 (z / 3) * noThreePart (z / 3)) * 3 := Nat.mul_right_comm _ _ _
      _ = (z / 3) * 3 := by rw [hmul]
      _ = z := by omega
  · rename_i hc
    have hmod3 : z % 3 ≠ 0 := by omega
    refine ⟨by simp, hz, hmod3⟩

private theorem val3_two_mul_24e (z : Nat) (hz : 1 ≤ z) : val3 (2 * z) = val3 z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → val3 (2 * m) = val3 m) z ?_ hz
  intro m ih hm
  have hv1 : val3 (2 * m) = if h : 0 < 2 * m ∧ (2 * m) % 3 = 0 then val3 ((2 * m) / 3) + 1 else 0 := by
    rw [val3]
  have hv2 : val3 m = if h : 0 < m ∧ m % 3 = 0 then val3 (m / 3) + 1 else 0 := by rw [val3]
  rw [hv1, hv2]
  split
  · rename_i h2c
    have hm3 : 0 < m ∧ m % 3 = 0 := ⟨hm, by omega⟩
    simp only [hm3, and_self, ↓reduceDIte]
    have hdiv : (2 * m) / 3 = 2 * (m / 3) := by omega
    rw [hdiv, ih (m / 3) (by omega) (by omega)]
  · rename_i h2c
    have hm_neg : ¬ (0 < m ∧ m % 3 = 0) := by omega
    simp only [hm_neg, ↓reduceDIte]

/-- Stripping powers of `2` preserves `3`-adic valuation: `val3 (oddPart m) = val3 m`. -/
theorem val3_oddPart_eq (m : Nat) (hm : 1 ≤ m) : val3 (oddPart m) = val3 m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → val3 (oddPart z) = val3 z) m ?_ hm
  intro z ih hz
  have ho : oddPart z = if h : 0 < z ∧ z % 2 = 0 then oddPart (z / 2) else z := by rw [oddPart]
  rw [ho]
  split
  · rename_i hc
    have h2 : 1 ≤ z / 2 := by omega
    have hmul : 2 * (z / 2) = z := by omega
    have ih' := ih (z / 2) (by omega) h2
    have hv2 := val3_two_mul_24e (z / 2) h2
    rw [hmul] at hv2
    exact ih'.trans hv2.symm
  · rfl

private theorem noThreePart_odd_24e (m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    noThreePart m % 2 = 1 := by
  refine Nat.strongRecOn
    (motive := fun z => 1 ≤ z → z % 2 = 1 → noThreePart z % 2 = 1) m ?_ hm hodd
  intro z ih hz ho
  have hn : noThreePart z = if h : 0 < z ∧ z % 3 = 0 then noThreePart (z / 3) else z := by
    rw [noThreePart]
  rw [hn]
  split
  · rename_i hc
    have hdiv_odd : (z / 3) % 2 = 1 := by omega
    exact ih (z / 3) (by omega) (by omega) hdiv_odd
  · exact ho

/-- Exact Global `{2, 3, 6^⊥}` Adelic Factorization Theorem:
    every `m ≥ 1` decomposes uniquely as `2 ^ val2 m * 3 ^ val3 m * coprime6Part m`
    where `coprime6Part m ≥ 1` is odd and not divisible by `3`. -/
theorem adelic_two_three_factorization (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * 3 ^ val3 m * coprime6Part m = m ∧
    1 ≤ coprime6Part m ∧ coprime6Part m % 2 = 1 ∧ coprime6Part m % 3 ≠ 0 := by
  have h2 := two_pow_val2_mul_oddPart m hm
  have ho_pos : 1 ≤ oddPart m := oddPart_pos m hm
  have ho_odd : (oddPart m) % 2 = 1 := oddPart_odd m hm
  obtain ⟨h3, hc_pos, hc_mod3⟩ := three_pow_val3_mul_noThreePart (oddPart m) ho_pos
  have hv3 := val3_oddPart_eq m hm
  have hc_odd : coprime6Part m % 2 = 1 := noThreePart_odd_24e (oddPart m) ho_pos ho_odd
  refine ⟨?_, hc_pos, hc_odd, hc_mod3⟩
  calc
    2 ^ val2 m * 3 ^ val3 m * coprime6Part m
        = 2 ^ val2 m * (3 ^ val3 (oddPart m) * noThreePart (oddPart m)) := by
            rw [← hv3, coprime6Part, Nat.mul_assoc]
    _ = 2 ^ val2 m * oddPart m := by rw [h3]
    _ = m := h2

/-- `3`-Adic Valuation Annihilation of the Syracuse Map:
    every Syracuse output satisfies `val3 (syracuseStep x) = 0` and
    `coprime6Part (3 * x + 1) = syracuseStep x`. -/
theorem val3_syracuseStep_eq_zero (x : Nat) :
    val3 (syracuseStep x) = 0 ∧ coprime6Part (3 * x + 1) = syracuseStep x := by
  have h3x : (3 * x + 1) % 3 ≠ 0 := by omega
  have hv0 : val3 (3 * x + 1) = 0 := by
    rw [val3]
    split
    · rename_i hc; omega
    · rfl
  have hv_syr : val3 (syracuseStep x) = 0 := by
    change val3 (oddPart (3 * x + 1)) = 0
    rw [val3_oddPart_eq (3 * x + 1) (by omega), hv0]
  have hcop : coprime6Part (3 * x + 1) = syracuseStep x := by
    have hfac := adelic_two_three_factorization (3 * x + 1) (by omega)
    have h2 : 2 ^ val2 (3 * x + 1) * oddPart (3 * x + 1) = 3 * x + 1 :=
      two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
    have hfac1 := hfac.1
    rw [hv0, Nat.pow_zero, Nat.mul_one] at hfac1
    have heq : 2 ^ val2 (3 * x + 1) * coprime6Part (3 * x + 1) =
        2 ^ val2 (3 * x + 1) * oddPart (3 * x + 1) := hfac1.trans h2.symm
    exact Nat.eq_of_mul_eq_mul_left (one_le_pow_pos 2 _ (by decide)) heq
  exact ⟨hv_syr, hcop⟩

private theorem val3_three_pow_24e (k : Nat) : val3 (3 ^ k) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, val3]
    split
    · omega
    · rfl
  | succ k ih =>
    rw [val3]
    have hpos : 0 < 3 ^ (k + 1) := one_le_pow_pos 3 (k + 1) (by decide)
    have hmod : 3 ^ (k + 1) % 3 = 0 := by rw [Nat.pow_succ]; omega
    have hdiv : 3 ^ (k + 1) / 3 = 3 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (3 ^ k) (by decide)
    simp only [hpos, hmod, and_self, ↓reduceDIte, hdiv, ih]

/-- Borel Determinant Pure `{2, 3}` S-Unit Theorem:
    for every symbolic parity word `w`, `det (wordToBorel w)` has
    `val2 = wordEvenCount w`, `val3 = wordOddCount w`, and `coprime6Part = 1`. -/
theorem wordToBorel_det_pure_two_three (w : List Bool) :
    val2 (wordToBorel w).det = wordEvenCount w ∧
    val3 (wordToBorel w).det = wordOddCount w ∧
    coprime6Part (wordToBorel w).det = 1 := by
  obtain ⟨hdet, hv2, hodd⟩ := wordToBorel_det_adelic_splitting w
  have hd_pos : 1 ≤ (wordToBorel w).det := by
    rw [hdet]
    exact Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) (one_le_pow_pos 2 _ (by decide))
  have hv3 : val3 (wordToBorel w).det = wordOddCount w := by
    calc
      val3 (wordToBorel w).det = val3 (oddPart (wordToBorel w).det) :=
        (val3_oddPart_eq _ hd_pos).symm
      _ = val3 (3 ^ wordOddCount w) := by rw [hodd]
      _ = wordOddCount w := val3_three_pow_24e (wordOddCount w)
  have hfac := adelic_two_three_factorization (wordToBorel w).det hd_pos
  have heq : 2 ^ wordEvenCount w * 3 ^ wordOddCount w * coprime6Part (wordToBorel w).det =
      2 ^ wordEvenCount w * 3 ^ wordOddCount w * 1 := by
    calc
      2 ^ wordEvenCount w * 3 ^ wordOddCount w * coprime6Part (wordToBorel w).det
          = 2 ^ val2 (wordToBorel w).det * 3 ^ val3 (wordToBorel w).det *
              coprime6Part (wordToBorel w).det := by rw [hv2, hv3]
      _ = (wordToBorel w).det := hfac.1
      _ = 3 ^ wordOddCount w * 2 ^ wordEvenCount w := hdet
      _ = 2 ^ wordEvenCount w * 3 ^ wordOddCount w * 1 := by
            rw [Nat.mul_comm (3 ^ wordOddCount w), Nat.mul_one]
  have hpos_mul : 0 < 2 ^ wordEvenCount w * 3 ^ wordOddCount w :=
    Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) (one_le_pow_pos 3 _ (by decide))
  exact ⟨hv2, hv3, Nat.eq_of_mul_eq_mul_left hpos_mul heq⟩

/-- Cycle Drift `{2, 3, 6^⊥}` Splitting Theorem:
    around every nontrivial cycle `(n, p)`, the Borel 1-cocycle `collatzDrift p (T^j(n))`
    has exact `2`-adic valuation equal to `val2 (T^j(n))`, trivial `3`-adic valuation `0`,
    and `coprime6Part` equal to its full odd part. -/
theorem cycle_collatzDrift_adelic_splitting (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j,
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n)) := by
  intro j
  obtain ⟨_, _, hv2_d, hmod3⟩ :=
    (master_phase23_cycle_obstructions n p hn hp hcyc hnontriv).1 j
  let d := collatzDrift p (iterCollatz j n)
  have hd_pos : 1 ≤ d := by
    have h1 : 1 ≤ oddPart d := by
      rcases Nat.eq_zero_or_pos (oddPart d) with h0 | hp0
      · exfalso; apply hmod3; rw [h0]
      · exact hp0
    rcases Nat.eq_zero_or_pos d with h0 | hdp
    · have : oddPart 0 = 0 := by rw [oddPart]; split <;> first | omega | rfl
      rw [h0] at h1
      omega
    · exact hdp
  have ho_pos : 1 ≤ oddPart d := oddPart_pos d hd_pos
  have hv3_odd : val3 (oddPart d) = 0 := by
    rw [val3]
    split
    · rename_i hc; exact absurd hc.2 hmod3
    · rfl
  have hv3_d : val3 d = 0 := (val3_oddPart_eq d hd_pos).symm.trans hv3_odd
  have hcop : coprime6Part d = oddPart d := by
    change noThreePart (oddPart d) = oddPart d
    rw [noThreePart]
    split
    · rename_i hc; exact absurd hc.2 hmod3
    · rfl
  exact ⟨hv2_d, hv3_d, hcop⟩

private theorem odd_gt_one_popcount_ge_two_24e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hz2_pos : 1 ≤ z / 2 := by omega
  have hpop2 : 1 ≤ popcount (z / 2) := by
    refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 1 ≤ popcount m) (z / 2) ?_ hz2_pos
    intro m ih hm
    rw [popcount_step m (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have := ih (m / 2) (by omega) (by omega)
      omega
    · omega
  rw [popcount_step z (by omega)]
  omega

private theorem syracuseStep_one_24e : syracuseStep 1 = 1 := by
  change oddPart 4 = 1
  have h4 : oddPart 4 = oddPart 2 := by rw [oddPart]; split <;> first | rfl | omega
  have h2 : oddPart 2 = oddPart 1 := by rw [oddPart]; split <;> first | rfl | omega
  have h1 : oddPart 1 = 1 := by rw [oddPart]; split <;> first | omega | rfl
  rw [h4, h2, h1]

private theorem syracuseVal_one_24e : syracuseVal 1 = 2 := by
  change val2 4 = 2
  have h4 : val2 4 = val2 2 + 1 := by rw [val2]; split <;> first | rfl | omega
  have h2 : val2 2 = val2 1 + 1 := by rw [val2]; split <;> first | rfl | omega
  have h1 : val2 1 = 0 := by rw [val2]; split <;> first | omega | rfl
  rw [h4, h2, h1]

private theorem iterSyracuse_pos_24e (k x : Nat) (hx : 1 ≤ x) : 1 ≤ iterSyracuse k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep x) (oddPart_pos (3 * x + 1) (by omega))

private theorem sumPopcount_ge_two_mul_24e (o x : Nat) (hodd : x % 2 = 1) (hx : 3 ≤ x)
    (hcyc : iterSyracuse o x = x) :
    2 * o ≤ sumPopcountSyracuse o x := by
  have aux : ∀ k, k ≤ o → 2 * k ≤ sumPopcountSyracuse k x := by
    intro k
    induction k with
    | zero => intro _; simp [sumPopcountSyracuse, sumBelow]
    | succ k ihk =>
      intro hk
      have hk_le : k ≤ o := by omega
      have hk_odd : (iterSyracuse k x) % 2 = 1 := iterSyracuse_odd k x hodd
      have hk_ge3 : 3 ≤ iterSyracuse k x := by
        have hk_pos : 1 ≤ iterSyracuse k x := iterSyracuse_pos_24e k x (by omega)
        rcases Nat.lt_or_ge (iterSyracuse k x) 3 with hlt | hge
        · exfalso
          have hk1 : iterSyracuse k x = 1 := by omega
          have h1s : ∀ t, iterSyracuse t 1 = 1 := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
              have heq : t + 1 = 1 + t := by omega
              rw [heq, iterSyracuse_add]
              change iterSyracuse t (syracuseStep 1) = 1
              rw [syracuseStep_one_24e, iht]
          have hsp : o = k + (o - k) := by omega
          have hx1 : x = 1 := by rw [← hcyc, hsp, iterSyracuse_add, hk1, h1s]
          omega
        · exact hge
      have hpop := odd_gt_one_popcount_ge_two_24e (iterSyracuse k x) hk_odd hk_ge3
      have ih' := ihk hk_le
      simp only [sumPopcountSyracuse, sumBelow] at ih' ⊢
      omega
  exact aux o (Nat.le_refl o)

private theorem iterCollatz_val2_oddPart_24e (z : Nat) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro z ih hz
  have hval : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart z = if h : 0 < z ∧ z % 2 = 0 then oddPart (z / 2) else z := by rw [oddPart]
  rw [hval, hodd]
  split
  · have hstep : collatzStep z = z / 2 := by unfold collatzStep; split <;> omega
    have hd_pos : 1 ≤ z / 2 := by omega
    have hd_lt : z / 2 < z := by omega
    have ih' := ih (z / 2) hd_lt hd_pos
    change iterCollatz (val2 (z / 2) + 1) z = oddPart (z / 2)
    rw [Nat.add_comm (val2 (z / 2)) 1, iterCollatz_add]
    change iterCollatz (val2 (z / 2)) (collatzStep z) = oddPart (z / 2)
    rw [hstep]
    exact ih'
  · rfl

private theorem syracuseStep_embeds_collatz_24e (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ d, 2 ≤ d ∧ iterCollatz d n = syracuseStep n := by
  have hev : (3 * n + 1) % 2 = 0 := by omega
  have hv_pos : 1 ≤ val2 (3 * n + 1) := by
    have hcond : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, hev⟩
    rw [val2]
    simp only [hcond, and_self, ↓reduceDIte]
    omega
  have hc1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep
    split <;> omega
  have hid := iterCollatz_val2_oddPart_24e (3 * n + 1) (by omega)
  refine ⟨1 + val2 (3 * n + 1), by omega, ?_⟩
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact hid

private theorem iterSyracuse_embeds_collatz_pos_24e :
    ∀ (k n : Nat), 1 ≤ k → 1 ≤ n → n % 2 = 1 →
      ∃ d, 2 ≤ d ∧ iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ h0 _ _; omega
  | succ k ih =>
    intro n _ hn hodd
    obtain ⟨d1, hd1, hid1⟩ := syracuseStep_embeds_collatz_24e n hn hodd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨d1, hd1, hid1⟩
    · have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
      have hs_odd : (syracuseStep n) % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
      obtain ⟨d2, hd2, hid2⟩ := ih (syracuseStep n) hk_pos hs_pos hs_odd
      refine ⟨d1 + d2, by omega, ?_⟩
      rw [iterCollatz_add, hid1]
      exact hid2

private theorem iterSyracuse_one_24e (t : Nat) : iterSyracuse t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t iht =>
    have heq : t + 1 = 1 + t := by omega
    rw [heq, iterSyracuse_add]
    change iterSyracuse t (syracuseStep 1) = 1
    rw [syracuseStep_one_24e, iht]

private theorem sumSyracuseVal_one_24e (o : Nat) : sumSyracuseVal o 1 = 2 * o := by
  induction o with
  | zero => simp [sumSyracuseVal, sumBelow]
  | succ o ih =>
    simp only [sumSyracuseVal, sumBelow] at ih ⊢
    rw [iterSyracuse_one_24e o, syracuseVal_one_24e]
    omega

private theorem pow_le_pow_left_24e {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_base_24e {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => rw [Nat.pow_one, Nat.pow_one]; exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

set_option exponentiation.threshold 262144 in
private theorem conv_111202_176251_24e : 2 ^ 176251 < 3 ^ 111202 := by decide

/-- Sharpened `(111202, 176251)` Kummer Cycle Carry-Runs Law & `3 * o` Carry Floor:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd cycle vertex `x ≥ 16,777,217`
    whose `oddSteps p n`-step Syracuse orbit obeys:
    * **`65,049 * oddSteps p n + 1 ≤ 111,202 * sumOnesRuns (oddSteps p n) x`**
    * **`3 * oddSteps p n ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem nontrivial_cycle_carry_and_runs_111202 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      65049 * oddSteps p n + 1 ≤ 111202 * sumOnesRuns (oddSteps p n) x ∧
      3 * oddSteps p n ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨x, hxodd, hxpos, hsy_eq, hval_eq, _, he_le, _⟩ :=
    nontrivial_cycle_carry_and_runs_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hx16m : 16777217 ≤ x := by
    rcases Nat.lt_or_ge x 16777217 with hlt | hge
    · exfalso
      obtain ⟨d, hd2, hcol_d⟩ := iterSyracuse_embeds_collatz_pos_24e (oddSteps p n) x hodd_pos hxpos hxodd
      rw [hsy_eq] at hcol_d
      have htriv := no_nontrivial_cycle_up_to_16777216 x d hxpos (by omega) (by omega) hcol_d
      have hx1 : x = 1 := by omega
      rw [hx1, sumSyracuseVal_one_24e] at hval_eq
      have hev : evenSteps p n = 2 * oddSteps p n := hval_eq.symm
      have hge_all := nontrivial_cycle_all_ge_16777217 n p hn hp hcyc hnontriv
      have ⟨_, hsand⟩ := eliahou_cycle_sandwich 16777217 n p hn hp hcyc (fun j _ _ => hge_all j)
      rw [hev, Nat.pow_mul, ← Nat.mul_pow] at hsand
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [h22] at hsand
      have hstrict : (3 * 16777217 + 1) ^ oddSteps p n < (4 * 16777217) ^ oddSteps p n :=
        pow_lt_pow_base_24e (by decide) hodd_pos
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hsand hstrict)
    · exact hge
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hspop := sumPopcount_ge_two_mul_24e (oddSteps p n) x hxodd (by omega) hsy_eq
  have h3o : 3 * oddSteps p n ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    omega
  have hratio : 3 ^ oddSteps p n < 2 ^ evenSteps p n :=
    cycle_ratio_bound n p hn hp hcyc
  have hgap : 176251 * oddSteps p n + 1 ≤ 111202 * evenSteps p n :=
    stern_brocot_lower_conv_step 111202 176251 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_111202_176251_24e hratio
  have hruns_111 : 65049 * oddSteps p n + 1 ≤ 111202 * sumOnesRuns (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx16m, hsy_eq, hval_eq, hruns_111, h3o⟩

/-- Global `2^24` Upgraded Run & `36,828` Carry Floor:
    upgrades the global combined `×3`/halving carry floor from `24,552` (`2 * 12,276`)
    to **`36,828` (`3 * 12,276`)** alongside **`7,181`** contiguous binary `1`-runs. -/
theorem syracuse_cycle_runs_and_carries_36k_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      7181 ≤ sumOnesRuns (oddSteps p n) x ∧
      36828 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hodd, _, _⟩ := nontrivial_cycle_min_period_31733 n p hn hp hcyc hnontriv
  obtain ⟨x, hx_odd, hx16m, hscyc, _, hruns, h3o⟩ :=
    nontrivial_cycle_carry_and_runs_111202 n p hn hp hcyc hnontriv
  exact ⟨x, hx_odd, hx16m, hscyc, by omega, by omega⟩

/-- Centillion `m ≤ 18` Upgraded `1.5×` (`5.736 × 10³⁰³`) Carry Floor:
    using `nontrivial_cycle_carry_and_runs_111202` and `simons_de_weger_18_circuits_centillion_bound`,
    upgrades the `m ≤ 18` carry floor by `1.5×` from `3.824 × 10³⁰³` to **`> 5.736 × 10³⁰³`**
    combined carries alongside **`> 1.118494650 × 10³⁰³`** contiguous `1`-runs. -/
theorem m_le_18_cycle_runs_and_carries_centillion_3x_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      1118494650132434186465913301178707956884559300127273640302591504508881988561880514281802840006586537910666166766022150516646561953004984570329805205927051106112332761448853921487401329275358880795365348842477964135227583610483790910924546319741502387039835497441394630401271110459744429070576778907643714 ≤
        sumOnesRuns (oddSteps p n) x ∧
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925897 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hx_odd, hx16m, hscyc, _, hruns, h3o⟩ :=
    nontrivial_cycle_carry_and_runs_111202 n p hn hp hcyc hnontriv
  have h111_runs :
      111202 * 1118494650132434186465913301178707956884559300127273640302591504508881988561880514281802840006586537910666166766022150516646561953004984570329805205927051106112332761448853921487401329275358880795365348842477964135227583610483790910924546319741502387039835497441394630401271110459744429070576778907643713 <
        111202 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        111202 * 1118494650132434186465913301178707956884559300127273640302591504508881988561880514281802840006586537910666166766022150516646561953004984570329805205927051106112332761448853921487401329275358880795365348842477964135227583610483790910924546319741502387039835497441394630401271110459744429070576778907643713 <
          65049 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm :
        65049 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 ≤
          65049 * oddSteps p n + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 65049 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650132434186465913301178707956884559300127273640302591504508881988561880514281802840006586537910666166766022150516646561953004984570329805205927051106112332761448853921487401329275358880795365348842477964135227583610483790910924546319741502387039835497441394630401271110459744429070576778907643714 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h111_runs
  have h3A :
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925897 =
        3 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 := by
    decide
  have hcar_lo :
      5736237701610798616583613472198251266959219817034224200937544642549310284188453486563899802352646598198676339838361628084311718041694428547240464811580497952400665394024602397142554195364039028833935226766648275965760169379376401645373398507950677878688548032397637120780433981706613476064487338840925897 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    rw [h3A]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 hA_c) h3o
  exact ⟨x, hx_odd, hx16m, hscyc, hruns_lo, hcar_lo⟩

/-- Master Phase 24 Unconditional Cycle Obstruction Synthesis:
    extends `master_phase23_cycle_obstructions` across all Phase 24 tracks:
    1. Every iterate obeys **`16,777,217 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting (`val2 (collatzDrift p (T^j(n))) = val2 (T^j(n))`,
       `val3 (collatzDrift p (T^j(n))) = 0`, `coprime6Part = oddPart`);
    2. Global period **`31,733 ≤ p`** (`12,276 ≤ oddSteps ∧ 19,457 ≤ evenSteps`),
       Hamming weight **`10 ≤ popcount`**, and **`36,828`** upgraded global carry floor;
    3. Any valid `2`-circuit cycle obeys exact `v_2` locking (`val2 (x₁ + 1) = a₁`,
       `val2 (x₂ + 1) = a₂`), `det P(w) ≥ 5` Borel eigenbasis non-unimodularity (`o(w) ≥ 2`),
       and Phase 23/24 `m ≤ 1,037 / 305 / 183 / 61 / 18` Centillion & `864M` bounds. -/
theorem master_phase24_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 16777217 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (12276 ≤ oddSteps p n ∧ 19457 ≤ evenSteps p n ∧ 31733 ≤ p) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 16777217 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      7181 ≤ sumOnesRuns (oddSteps p n) x ∧
      36828 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
      4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
        totalCollatzPeriodCircuits cs) ∧
    (∀ a1 b1 a2 b2, ValidCircuits [(a1, b1), (a2, b2)] n →
      iterShortcut (totalStepsCircuits [(a1, b1), (a2, b2)]) n = n →
      val2 (n + 1) = a1 ∧ val2 (iterShortcut (a1 + b1) n + 1) = a2) := by
  have hm23 := master_phase23_cycle_obstructions n p hn hp hcyc hnontriv
  have hsplit := cycle_collatzDrift_adelic_splitting n p hn hp hcyc hnontriv
  have h36k := syracuse_cycle_runs_and_carries_36k_floor n p hn hp hcyc hnontriv
  refine ⟨?_, hm23.2.1, hm23.2.2.1, h36k, hm23.2.2.2.1, hm23.2.2.2.2.1,
    hm23.2.2.2.2.2.1, hm23.2.2.2.2.2.2.1, hm23.2.2.2.2.2.2.2.1, ?_⟩
  · intro j
    have hj1 := (hm23.1 j).1
    have hj2 := (hm23.1 j).2.1
    have hsp := hsplit j
    exact ⟨hj1, hj2, hsp.1, hsp.2.1, hsp.2.2⟩
  · intro a1 b1 a2 b2 hv2 hsc2
    exact two_circuit_exact_val2 a1 b1 a2 b2 n hv2 hn hsc2

end CollatzLean
