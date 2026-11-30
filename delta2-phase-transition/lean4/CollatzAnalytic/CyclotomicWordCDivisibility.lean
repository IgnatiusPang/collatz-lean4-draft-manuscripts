import CollatzAnalytic.TwoSwapCutRotation
import Mathlib.Tactic

/-!
# Phase 67 Track 3: Cyclotomic Factors of `2^S - 3^A` Against the Cycle Numerator `wordC`

When `gcd(S, A) = d > 1`, `S = d * S'`, `A = d * A'`, the cycle denominator factors algebraically:
`2^S - 3^A = ∏_{k ∣ d} Φ_k(2^S', 3^A')`. For `d = 2` the factors are `Φ_1 = 2^S' - 3^A'` and
`Φ_2 = 2^S' + 3^A'`. This file tests whether one algebraic factor alone can constrain words.

1. **Append identity (`wordC_append`, `onesTotal_append`), all words, all cut points:**
   `wordC (S₁ + S₂) w = 3 ^ a₂ * wordC S₁ w + 2 ^ S₁ * wordC S₂ (shifted w)`,
   `a₂` the number of ones in the second block.
2. **`d = 2` equivalences (`phi2_dvd_wordC_iff`, `phi1_dvd_wordC_iff`), all `S'`, all words:**
   with `A'` ones in the second half, `Φ_2 ∣ wordC ↔ c(u) ≡ c(v) [MOD Φ_2]` and
   `Φ_1 ∣ wordC ↔ Φ_1 ∣ c(u) + c(v)`.
3. **Factorisations** `two_pow_sub_three_pow_factor_two`, `two_pow_sub_three_pow_factor_three`.
4. **Barrier, `d = 2` only (`cyclotomic_phi2_wordC_barrier_family`), all `n ≥ 1`:**
   the word `familyWord n = (P Q^(n-1)) (R^n)` on blocks of length `7` and weight `3`
   (`c(P) = 178 = c(R) + 2^7 + 3^3`, `c(Q) = 124 = c(R) + 2^7 - 3^3`, `c(R) = 23`) has length
   `14 n`, weight `6 n`, positive sign `3^(6n) < 2^(14n)`, differing halves, and
   `(2^(7n) + 3^(3n)) ∣ wordC`, while neither `2^(7n) - 3^(3n)` nor `2^(14n) - 3^(6n)` divides it.
   So the growing algebraic factor `Φ_2` is as blind as a single prime in barrier `B-24`.
5. **Witnesses, `d = 5` (`phi5_primitive_witness_55_a`, `phi5_primitive_witness_55_b`,
   `cyclotomic_phi5_wordC_barrier_witnesses`), two explicit words, no family:** the two primitive
   words of length `55` (weights `25` and `30`) with `Φ_5(2^11, 3^A') ∣ wordC`, `Φ_5 > 2^27`, while
   neither `2^11 - 3^A'` nor `2^55 - 3^(5 A')` divides `wordC`. So `Φ_5 ∣ wordC` is not empty on
   primitive words. These are finite existence witnesses checked by the kernel, not a `∀ n` family.
   The lab `simulations/discovery/phi5_deficit_distribution_lab.py` finds no congruence
   obstruction for `d = 5` (`wordC mod p` is uniform for the primes `p ∣ Φ_5` it tabulates), so no
   obstruction lemma is formalised here; the shortfall of primitive hits against the counting
   heuristic is a lab measurement only.

Lab-only observations (`simulations/discovery/cyclotomic_wordC_divisibility_lab.py`), not theorems:
* `d = 3`: no primitive word with `Φ_3 ∣ wordC` for `S ≤ 21`; one or two rotation orbits per shape
  for `S = 24, 27, 30`. Thin data, nothing formalised.
* `d = 4`: primitive witnesses from `S = 12`. Nothing formalised.
* `d = 5`: no primitive word with `Φ_5 ∣ wordC` for any shape with `S ≤ 50`; exactly two rotation
  orbits for `S ≤ 60`, both at `S = 55`, recorded in item 5 below.
* No primitive word in the scanned range has the full `2^S - 3^A` dividing `wordC`.
-/

namespace CollatzAnalytic.CyclotomicWordCDivisibility

open CollatzAnalytic.TwoSwapCutRotation

/-! ### 1. Congruence and append lemmas -/

lemma onesTotal_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    onesTotal S u = onesTotal S v := by
  induction S with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, onesTotal_succ, ih (fun k hk => h k (by omega)), h t (by omega)]

lemma wordC_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    wordC S u = wordC S v := by
  induction S with
  | zero => simp [wordC]
  | succ t ih =>
    rw [wordC_succ, wordC_succ, ih (fun k hk => h k (by omega)), h t (by omega)]

/-- Ones count of a concatenation. -/
theorem onesTotal_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    onesTotal (S₁ + S₂) w = onesTotal S₁ w + onesTotal S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [← Nat.add_assoc, onesTotal_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    ring

/-- **Append identity:** `wordC` of a concatenation, for every word and every cut point. -/
theorem wordC_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    wordC (S₁ + S₂) w =
      3 ^ onesTotal S₂ (fun k => w (k + S₁)) * wordC S₁ w +
        2 ^ S₁ * wordC S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    rw [← Nat.add_assoc, wordC_succ, wordC_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    cases h : w (t + S₁) with
    | false => simp
    | true =>
      simp [pow_succ, pow_add]
      ring

/-! ### 2. Factorisations and the `d = 2` equivalences -/

theorem two_pow_sub_three_pow_factor_two (S' A' : ℕ) :
    2 ^ (2 * S') - 3 ^ (2 * A') = (2 ^ S' - 3 ^ A') * (2 ^ S' + 3 ^ A') := by
  rw [pow_mul', pow_mul', Nat.sq_sub_sq, Nat.mul_comm]

theorem two_pow_sub_three_pow_factor_three (S' A' : ℕ) :
    2 ^ (3 * S') - 3 ^ (3 * A') =
      (2 ^ S' - 3 ^ A') * (4 ^ S' + 2 ^ S' * 3 ^ A' + 9 ^ A') := by
  have h4 : (4 : ℕ) ^ S' = (2 ^ S') ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h9 : (9 : ℕ) ^ A' = (3 ^ A') ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_mul', pow_mul', h4, h9]
  generalize 2 ^ S' = a
  generalize 3 ^ A' = b
  rcases le_total b a with h | h
  · zify [h, Nat.pow_le_pow_left h 3]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 3), zero_mul]

private lemma coprime_aux (S' A' : ℕ) : IsCoprime ((2 : ℤ) ^ S') ((3 : ℤ) ^ A') :=
  IsCoprime.pow ⟨-1, 1, by norm_num⟩

/-- **`Φ_2` criterion (`d = 2`), all `S'`, all words:** with `A'` ones in the second half,
`2^S' + 3^A'` divides `wordC` iff the two half numerators are congruent modulo it. -/
theorem phi2_dvd_wordC_iff (S' A' : ℕ) (w : ℕ → Bool)
    (hv : onesTotal S' (fun k => w (k + S')) = A') :
    (2 ^ S' + 3 ^ A') ∣ wordC (2 * S') w ↔
      wordC S' w ≡ wordC S' (fun k => w (k + S')) [MOD 2 ^ S' + 3 ^ A'] := by
  rw [two_mul, wordC_append, hv, Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  generalize (wordC S' w : ℤ) = cu
  generalize (wordC S' (fun k => w (k + S')) : ℤ) = cv
  have hcop : IsCoprime ((2 : ℤ) ^ S' + 3 ^ A') (3 ^ A') := by
    simpa using (coprime_aux S' A').add_mul_left_left 1
  have key : (3 : ℤ) ^ A' * cu + 2 ^ S' * cv = (2 ^ S' + 3 ^ A') * cv - 3 ^ A' * (cv - cu) := by
    ring
  rw [key]
  constructor
  · intro h
    have h2 : ((2 : ℤ) ^ S' + 3 ^ A') ∣ 3 ^ A' * (cv - cu) := by
      have := dvd_sub (dvd_mul_right ((2 : ℤ) ^ S' + 3 ^ A') cv) h
      simpa using this
    exact hcop.dvd_of_dvd_mul_left h2
  · intro h
    exact dvd_sub (dvd_mul_right _ _) (Dvd.dvd.mul_left h _)

/-- **`Φ_1` criterion (`d = 2`), all `S'`, all words:** with `A'` ones in the second half,
`2^S' - 3^A'` divides `wordC` iff it divides the sum of the two half numerators. -/
theorem phi1_dvd_wordC_iff (S' A' : ℕ) (w : ℕ → Bool)
    (hv : onesTotal S' (fun k => w (k + S')) = A') (hsign : 3 ^ A' ≤ 2 ^ S') :
    (2 ^ S' - 3 ^ A') ∣ wordC (2 * S') w ↔
      (2 ^ S' - 3 ^ A') ∣ wordC S' w + wordC S' (fun k => w (k + S')) := by
  rw [two_mul, wordC_append, hv, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
  push_cast [hsign]
  generalize (wordC S' w : ℤ) = cu
  generalize (wordC S' (fun k => w (k + S')) : ℤ) = cv
  have hcop : IsCoprime ((2 : ℤ) ^ S' - 3 ^ A') (3 ^ A') := by
    simpa [sub_eq_add_neg] using (coprime_aux S' A').add_mul_left_left (-1)
  have key : (3 : ℤ) ^ A' * cu + 2 ^ S' * cv = (2 ^ S' - 3 ^ A') * cv + 3 ^ A' * (cu + cv) := by
    ring
  rw [key]
  constructor
  · intro h
    have h2 : ((2 : ℤ) ^ S' - 3 ^ A') ∣ 3 ^ A' * (cu + cv) := by
      have := dvd_sub h (dvd_mul_right ((2 : ℤ) ^ S' - 3 ^ A') cv)
      simpa using this
    exact hcop.dvd_of_dvd_mul_left h2
  · intro h
    exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_left h _)

/-! ### 3. The uniform `Φ_2` family -/

/-- Block `P`: ones at `1, 5, 6` (`wordC 7 = 178`). -/
def blkP (k : ℕ) : Bool := k == 1 || k == 5 || k == 6

/-- Block `Q`: ones at `2, 3, 6` (`wordC 7 = 124`). -/
def blkQ (k : ℕ) : Bool := k == 2 || k == 3 || k == 6

/-- Block `R`: ones at `0, 1, 3` (`wordC 7 = 23`). -/
def blkR (k : ℕ) : Bool := k == 0 || k == 1 || k == 3

/-- First-half word `P Q Q Q …`. -/
def uW (k : ℕ) : Bool := if k < 7 then blkP k else blkQ (k % 7)

/-- Second-half word `R R R …`. -/
def vW (k : ℕ) : Bool := blkR (k % 7)

/-- The family word `(P Q^(n-1)) (R^n)` of length `14 * n`. -/
def familyWord (n k : ℕ) : Bool := if k < 7 * n then uW k else vW k

private lemma blk_values :
    (wordC 7 blkP = 178 ∧ onesTotal 7 blkP = 3) ∧
    (wordC 7 blkQ = 124 ∧ onesTotal 7 blkQ = 3) ∧
    (wordC 7 blkR = 23 ∧ onesTotal 7 blkR = 3) := by
  decide

private lemma block_step (w B : ℕ → Bool) (m c : ℕ) (hB : ∀ k < 7, w (k + 7 * m) = B k)
    (hc : wordC 7 B = c) (ho : onesTotal 7 B = 3) :
    wordC (7 * (m + 1)) w = 27 * wordC (7 * m) w + 128 ^ m * c ∧
      onesTotal (7 * (m + 1)) w = onesTotal (7 * m) w + 3 := by
  have h1 : wordC 7 (fun k => w (k + 7 * m)) = c := by rw [← hc]; exact wordC_congr hB
  have h2 : onesTotal 7 (fun k => w (k + 7 * m)) = 3 := by rw [← ho]; exact onesTotal_congr hB
  have e : 7 * (m + 1) = 7 * m + 7 := by ring
  rw [e, wordC_append, onesTotal_append, h1, h2]
  refine ⟨?_, rfl⟩
  rw [pow_mul]
  norm_num

private lemma vW_shift (m k : ℕ) : vW (k + 7 * m) = vW k := by
  simp [vW, Nat.add_mul_mod_self_left]

private lemma vW_block (m : ℕ) : ∀ k < 7, vW (k + 7 * m) = blkR k := by
  intro k hk
  rw [vW_shift, vW, Nat.mod_eq_of_lt hk]

private lemma uW_block (m : ℕ) : ∀ k < 7, uW (k + 7 * (m + 1)) = blkQ k := by
  intro k hk
  have h7 : ¬ k + 7 * (m + 1) < 7 := by omega
  simp [uW, h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

/-- `R^n`: weight `3 n` and `(2^7 - 3^3) * c(R^n) = c(R) * (2^(7n) - 3^(3n))`. -/
private lemma vW_facts (n : ℕ) :
    onesTotal (7 * n) vW = 3 * n ∧ 101 * wordC (7 * n) vW + 23 * 27 ^ n = 23 * 128 ^ n := by
  induction n with
  | zero => simp [onesTotal, wordC]
  | succ m ih =>
    obtain ⟨hw, ho⟩ := block_step vW blkR m 23 (vW_block m) blk_values.2.2.1 blk_values.2.2.2
    rw [hw, ho, pow_succ, pow_succ]
    omega

/-- `P Q^n`: weight `3 (n + 1)` and `c(u) = c(v) + 2^(7(n+1)) + 3^(3(n+1))`. -/
private lemma uW_facts (n : ℕ) :
    onesTotal (7 * (n + 1)) uW = 3 * (n + 1) ∧
      wordC (7 * (n + 1)) uW = wordC (7 * (n + 1)) vW + 128 ^ (n + 1) + 27 ^ (n + 1) := by
  induction n with
  | zero =>
    have hu : ∀ k < 7, uW k = blkP k := fun k hk => by simp [uW, hk]
    have hv : ∀ k < 7, vW k = blkR k := fun k hk => by simp [vW, Nat.mod_eq_of_lt hk]
    have h1 : wordC 7 uW = 178 := (wordC_congr hu).trans blk_values.1.1
    have h2 : onesTotal 7 uW = 3 := (onesTotal_congr hu).trans blk_values.1.2
    have h3 : wordC 7 vW = 23 := (wordC_congr hv).trans blk_values.2.2.1
    simp [h1, h2, h3]
  | succ m ih =>
    obtain ⟨hw, ho⟩ :=
      block_step uW blkQ (m + 1) 124 (uW_block m) blk_values.2.1.1 blk_values.2.1.2
    obtain ⟨hw', -⟩ :=
      block_step vW blkR (m + 1) 23 (vW_block (m + 1)) blk_values.2.2.1 blk_values.2.2.2
    rw [hw, ho, hw', ih.1, ih.2, pow_succ 128 (m + 1), pow_succ 27 (m + 1)]
    constructor <;> omega

private lemma pow_gap : ∀ n : ℕ, 2 ≤ n → 27 ^ n + 203 ≤ 128 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- **Barrier (`d = 2`): a uniform infinite family for the growing cyclotomic factor `Φ_2`.**
For every `n ≥ 1` the word `familyWord n` of length `14 n` and weight `6 n` has positive sign,
differing halves, and `2^(7n) + 3^(3n)` divides its `wordC`, yet neither `2^(7n) - 3^(3n)` nor the
full denominator `2^(14n) - 3^(6n)` does. -/
theorem cyclotomic_phi2_wordC_barrier_family :
    ∀ n : ℕ, 1 ≤ n → ∃ w : ℕ → Bool,
      onesTotal (14 * n) w = 6 * n ∧
      3 ^ (6 * n) < 2 ^ (14 * n) ∧
      (¬ ∀ k < 7 * n, w k = w (k + 7 * n)) ∧
      (2 ^ (7 * n) + 3 ^ (3 * n)) ∣ wordC (14 * n) w ∧
      ¬ (2 ^ (7 * n) - 3 ^ (3 * n)) ∣ wordC (14 * n) w ∧
      ¬ (2 ^ (14 * n) - 3 ^ (6 * n)) ∣ wordC (14 * n) w := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  generalize hN : m + 1 = N at *
  have hu1 : ∀ k < 7 * N, familyWord N k = uW k := fun k hk => by simp [familyWord, hk]
  have hv1 : (fun k => familyWord N (k + 7 * N)) = vW := by
    funext k
    have : ¬ k + 7 * N < 7 * N := by omega
    simp [familyWord, this, vW_shift]
  have hcu : wordC (7 * N) (familyWord N) = wordC (7 * N) uW := wordC_congr hu1
  have hou : onesTotal (7 * N) (familyWord N) = onesTotal (7 * N) uW := onesTotal_congr hu1
  obtain ⟨hvo, hvc⟩ := vW_facts N
  obtain ⟨huo, huc⟩ := uW_facts m
  rw [hN] at huo huc
  have h14 : 14 * N = 2 * (7 * N) := by ring
  have h6 : 6 * N = 2 * (3 * N) := by ring
  have hX : 2 ^ (7 * N) = 128 ^ N := by rw [pow_mul]; norm_num
  have hY : 3 ^ (3 * N) = 27 ^ N := by rw [pow_mul]; norm_num
  have hlt : 27 ^ N < 128 ^ N := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hones : onesTotal (7 * N) (fun k => familyWord N (k + 7 * N)) = 3 * N := by
    rw [hv1, hvo]
  have hphi1 : ¬ (2 ^ (7 * N) - 3 ^ (3 * N)) ∣ wordC (14 * N) (familyWord N) := by
    rw [h14, phi1_dvd_wordC_iff (7 * N) (3 * N) _ hones (by rw [hX, hY]; exact hlt.le),
      hv1, hcu, huc, hX, hY]
    intro hdvd
    -- `E ∣ 2 c_v + 128^N + 27^N` with `E = 128^N - 27^N`
    have hE : ((128 : ℤ) ^ N - 27 ^ N) ∣ 2 * (wordC (7 * N) vW : ℤ) + 128 ^ N + 27 ^ N := by
      have := Int.natCast_dvd_natCast.mpr hdvd
      push_cast [hlt.le] at this
      convert this using 1
      ring
    have hvcZ : (101 : ℤ) * (wordC (7 * N) vW : ℤ) + 23 * 27 ^ N = 23 * 128 ^ N := by
      exact_mod_cast hvc
    have h202 : ((128 : ℤ) ^ N - 27 ^ N) ∣ 27 ^ N * 202 := by
      have h1 := Dvd.dvd.mul_left hE 101
      have h2 := dvd_sub h1 (dvd_mul_left ((128 : ℤ) ^ N - 27 ^ N) 147)
      convert h2 using 1
      linear_combination (-2 : ℤ) * hvcZ
    have hcop : IsCoprime ((128 : ℤ) ^ N - 27 ^ N) (27 ^ N) := by
      have h := (coprime_aux (7 * N) (3 * N)).add_mul_left_left (-1)
      rw [pow_mul, pow_mul] at h
      norm_num at h
      simpa [sub_eq_add_neg] using h
    have h3 : ((128 : ℤ) ^ N - 27 ^ N) ∣ 202 := hcop.dvd_of_dvd_mul_left h202
    have h4 : (128 ^ N - 27 ^ N : ℕ) ∣ 202 := by
      have : ((128 ^ N - 27 ^ N : ℕ) : ℤ) ∣ ((202 : ℕ) : ℤ) := by
        push_cast [hlt.le]
        exact h3
      exact Int.natCast_dvd_natCast.mp this
    have hle := Nat.le_of_dvd (by norm_num) h4
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      simp only [pow_one] at hdvd hvc
      generalize wordC (7 * 1) vW = c at hdvd hvc
      obtain rfl : c = 23 := by omega
      exact absurd hdvd (by decide)
    · have := pow_gap N h2
      omega
  refine ⟨familyWord N, ?_, ?_, ?_, ?_, hphi1, ?_⟩
  · rw [h14, two_mul, onesTotal_append, hones, hou, huo]
    ring
  · rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  · intro h
    have h0 := h 0 (by omega)
    have h1 : familyWord N 0 = false := by
      rw [hu1 0 (by omega)]
      simp [uW, blkP]
    have h2 : familyWord N (0 + 7 * N) = true := by
      have h7 : familyWord N (0 + 7 * N) = vW 0 := congrFun hv1 0
      rw [h7]
      simp [vW, blkR]
    rw [h1, h2] at h0
    exact Bool.false_ne_true h0
  · rw [h14, phi2_dvd_wordC_iff (7 * N) (3 * N) _ hones, hv1, hcu, huc, hX, hY, Nat.add_assoc]
    exact Nat.add_modEq_right
  · intro hD
    apply hphi1
    rw [h14, h6, two_pow_sub_three_pow_factor_two] at hD
    rw [h14]
    exact dvd_trans (dvd_mul_right _ _) hD

/-! ### 4. Non-vacuity -/

/-- Smallest family member: `S = 14`, `A = 6`, `Φ_2 = 155`, `Φ_1 = 101`, `D = 15655`. -/
example : ∃ w : ℕ → Bool, onesTotal 14 w = 6 ∧ (3 : ℕ) ^ 6 < 2 ^ 14 ∧
    155 ∣ wordC 14 w ∧ ¬ 101 ∣ wordC 14 w ∧ ¬ 15655 ∣ wordC 14 w := by
  obtain ⟨w, h1, h2, -, h4, h5, h6⟩ := cyclotomic_phi2_wordC_barrier_family 1 le_rfl
  exact ⟨w, by simpa using h1, by norm_num, by simpa using h4, by simpa using h5,
    by simpa using h6⟩

/-- A family member whose cyclotomic factor exceeds `2^27`: `n = 4`, `S = 56`, `A = 24`,
`Φ_2 = 2^28 + 3^12 = 268966897`. -/
example : (2 : ℕ) ^ 27 < 2 ^ (7 * 4) + 3 ^ (3 * 4) ∧ ∃ w : ℕ → Bool,
    onesTotal (14 * 4) w = 6 * 4 ∧ 3 ^ (6 * 4) < 2 ^ (14 * 4) ∧
    (¬ ∀ k < 7 * 4, w k = w (k + 7 * 4)) ∧
    (2 ^ (7 * 4) + 3 ^ (3 * 4)) ∣ wordC (14 * 4) w ∧
    ¬ (2 ^ (14 * 4) - 3 ^ (6 * 4)) ∣ wordC (14 * 4) w := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨w, h1, h2, h3, h4, -, h6⟩ := cyclotomic_phi2_wordC_barrier_family 4 (by norm_num)
  exact ⟨w, h1, h2, h3, h4, h6⟩

/-! ### 5. `d = 5`: the two primitive `Φ_5` witnesses at `S = 55` -/

/-- `Φ_5(X, Y) = X^4 + X^3 Y + X^2 Y^2 + X Y^3 + Y^4`. -/
def phi5 (X Y : ℕ) : ℕ := X ^ 4 + X ^ 3 * Y + X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4

theorem two_pow_sub_three_pow_factor_five (S' A' : ℕ) :
    2 ^ (5 * S') - 3 ^ (5 * A') = (2 ^ S' - 3 ^ A') * phi5 (2 ^ S') (3 ^ A') := by
  rw [pow_mul', pow_mul', phi5]
  generalize 2 ^ S' = a
  generalize 3 ^ A' = b
  rcases le_total b a with h | h
  · zify [h, Nat.pow_le_pow_left h 5]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 5), zero_mul]

/-- Witness word `a`: length `55`, the `25` ones are the set bits of `0x5ae08de96e39`
(positions `0, 3, 4, 5, 9, 10, 11, 13, 14, 16, 19, 21, 22, 23, 24, 26, 27, 31, 37, 38, 39, 41,
43, 44, 46`). -/
def phi5WordA (k : ℕ) : Bool := Nat.testBit 0x5ae08de96e39 k

/-- Witness word `b`: length `55`, the `30` ones are the set bits of `0x8a473dcf4f793`
(positions `0, 1, 4, 7, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33,
36, 37, 38, 42, 45, 47, 51`). -/
def phi5WordB (k : ℕ) : Bool := Nat.testBit 0x8a473dcf4f793 k

/-- **Primitive `Φ_5` witness `a`, `(S, A) = (55, 25)`, `S' = 11`, `A' = 5`.** The word has weight
`25`, positive sign, and `wordC = 25 * Φ_5(2^11, 3^5)`, so `Φ_5 ∣ wordC` with
`Φ_5 = 19960082953105 > 2^27`; neither `Φ_1 = 2^11 - 3^5` nor `D = 2^55 - 3^25` divides `wordC`.
Primitivity is stated twice: the word is not a `5`-fold repeat of a length-`11` block (third
conjunct, the `d = 5` analogue of the differing-halves clause of the `d = 2` family), and no
nontrivial cyclic rotation of the length-`55` word fixes it (fourth conjunct). -/
theorem phi5_primitive_witness_55_a :
    onesTotal 55 phi5WordA = 25 ∧
    (3 : ℕ) ^ 25 < 2 ^ 55 ∧
    (¬ ∀ k < 44, phi5WordA k = phi5WordA (k + 11)) ∧
    (∀ p < 55, 0 < p → ¬ ∀ k < 55, phi5WordA ((k + p) % 55) = phi5WordA k) ∧
    wordC 55 phi5WordA = 25 * phi5 (2 ^ 11) (3 ^ 5) ∧
    phi5 (2 ^ 11) (3 ^ 5) ∣ wordC 55 phi5WordA ∧
    ¬ (2 ^ 11 - 3 ^ 5) ∣ wordC 55 phi5WordA ∧
    ¬ (2 ^ 55 - 3 ^ 25) ∣ wordC 55 phi5WordA ∧
    2 ^ 27 < phi5 (2 ^ 11) (3 ^ 5) := by
  decide +kernel

/-- **Primitive `Φ_5` witness `b`, `(S, A) = (55, 30)`, `S' = 11`, `A' = 6`.** The word has weight
`30`, positive sign, and `wordC = 197 * Φ_5(2^11, 3^6)`, so `Φ_5 ∣ wordC` with
`Φ_5 = 27159140172001 > 2^27`; neither `Φ_1 = 2^11 - 3^6` nor `D = 2^55 - 3^30` divides `wordC`.
Primitivity is stated in the same two forms as for witness `a`. -/
theorem phi5_primitive_witness_55_b :
    onesTotal 55 phi5WordB = 30 ∧
    (3 : ℕ) ^ 30 < 2 ^ 55 ∧
    (¬ ∀ k < 44, phi5WordB k = phi5WordB (k + 11)) ∧
    (∀ p < 55, 0 < p → ¬ ∀ k < 55, phi5WordB ((k + p) % 55) = phi5WordB k) ∧
    wordC 55 phi5WordB = 197 * phi5 (2 ^ 11) (3 ^ 6) ∧
    phi5 (2 ^ 11) (3 ^ 6) ∣ wordC 55 phi5WordB ∧
    ¬ (2 ^ 11 - 3 ^ 6) ∣ wordC 55 phi5WordB ∧
    ¬ (2 ^ 55 - 3 ^ 30) ∣ wordC 55 phi5WordB ∧
    2 ^ 27 < phi5 (2 ^ 11) (3 ^ 6) := by
  decide +kernel

/-- **`d = 5` companion of `cyclotomic_phi2_wordC_barrier_family` (finite witnesses, no family).**
For `S' = 11` and each `A' ∈ {5, 6}` there is a word of length `5 * 11` and weight `5 * A'` with
positive sign that is not a `5`-fold block repeat, whose `wordC` is divisible by
`Φ_5(2^11, 3^A') > 2^27` but neither by `2^11 - 3^A'` nor by the full denominator
`2^(5 * 11) - 3^(5 * A')`. Unlike the `d = 2` statement this is an existence statement at two
shapes only: no uniform `∀ n` family is known for `d = 5`. -/
theorem cyclotomic_phi5_wordC_barrier_witnesses :
    ∀ A' : ℕ, A' = 5 ∨ A' = 6 → ∃ w : ℕ → Bool,
      onesTotal (5 * 11) w = 5 * A' ∧
      3 ^ (5 * A') < 2 ^ (5 * 11) ∧
      (¬ ∀ k < 4 * 11, w k = w (k + 11)) ∧
      phi5 (2 ^ 11) (3 ^ A') ∣ wordC (5 * 11) w ∧
      ¬ (2 ^ 11 - 3 ^ A') ∣ wordC (5 * 11) w ∧
      ¬ (2 ^ (5 * 11) - 3 ^ (5 * A')) ∣ wordC (5 * 11) w ∧
      2 ^ 27 < phi5 (2 ^ 11) (3 ^ A') := by
  rintro A' (rfl | rfl)
  · obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := phi5_primitive_witness_55_a
    exact ⟨phi5WordA, h1, h2, h3, h6, h7, h8, h9⟩
  · obtain ⟨h1, h2, h3, -, -, h6, h7, h8, h9⟩ := phi5_primitive_witness_55_b
    exact ⟨phi5WordB, h1, h2, h3, h6, h7, h8, h9⟩

end CollatzAnalytic.CyclotomicWordCDivisibility

#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.wordC_append
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.onesTotal_append
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.two_pow_sub_three_pow_factor_two
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.two_pow_sub_three_pow_factor_three
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.phi2_dvd_wordC_iff
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.phi1_dvd_wordC_iff
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.cyclotomic_phi2_wordC_barrier_family
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.two_pow_sub_three_pow_factor_five
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.phi5_primitive_witness_55_a
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.phi5_primitive_witness_55_b
#print axioms CollatzAnalytic.CyclotomicWordCDivisibility.cyclotomic_phi5_wordC_barrier_witnesses
