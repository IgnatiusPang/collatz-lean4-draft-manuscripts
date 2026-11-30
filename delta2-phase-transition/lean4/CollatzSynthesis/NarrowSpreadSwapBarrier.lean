import Mathlib.Tactic
import CollatzLean.ChristoffelCycles
import CollatzLean.TwoSwapCycles
import CollatzLean.GenAffineStepOddD
import CollatzAnalytic.SturmianDiscrepancyCycles
import CollatzAnalytic.PostThreeSpreadCycles

/-!
# Barrier B-47: Narrow-Spread (`SpreadLe 61 20 < 3.05`) Words with Unbounded Swap Distance

Proves that narrowing rational-cycle spread into `[3, 3.05]` (`61 / 20 = 3.05`) does **not**
force bounded Hamming / swap distance to a balanced (mechanical) word:

For every `K_max : ℕ`, the `81`-block periodic slip family
  `wSlipFamily (2 * K_max) := block81Slip^(2 * K_max + 1) ++ block81Base`
(where `block81Base := c27 ++ c27 ++ c27` and `block81Slip := c27 ++ c27' ++ c27`) satisfies:
1. `3 ^ shortcutOnes w < 2 ^ w.length` and `2 ^ 27 < cycleDen w`;
2. `CycleSteps w` (all numerators satisfy the exact shortcut cycle recursion);
3. `SpreadLe 61 20 w` (`x_max / x_min ≤ 61 / 20 = 3.05`) uniformly for all `K_max`;
4. `∀ A ρ : ℕ, 2 * K_max < hammingDist w (mechanicalWord A w.length ρ)`.

Hence bounded-`k`-swap exclusions (even at narrow spread `≤ 3.05`) cannot discharge arbitrary
cycles without an extra structural hypothesis capping swap/discrepancy distance.

**Ledger ID:** `B-47` (`narrow_spread_unbounded_swap_barrier`).
-/

namespace CollatzSynthesis.NarrowSpreadSwapBarrier

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.PostThreeSpreadCycles

/-! ## 1. `CycleSteps` symbolically for every admissible word -/

private theorem shortcutWordDrift_rotateWordLeft1_false (bs : List Bool) :
    2 * shortcutWordDrift (rotateWordLeft1 (false :: bs)) =
      shortcutWordDrift (false :: bs) := by
  change 2 * shortcutWordDrift (bs ++ [false]) = 2 * shortcutWordDrift bs
  rw [shortcutWordDrift_append]
  have h1 : shortcutOnes [false] = 0 := rfl
  have h2 : shortcutWordDrift [false] = 0 := rfl
  rw [h1, h2]
  ring

private theorem shortcutWordDrift_rotateWordLeft1_true (bs : List Bool)
    (hle : 3 ^ (1 + shortcutOnes bs) ≤ 2 ^ (bs.length + 1)) :
    2 * shortcutWordDrift (rotateWordLeft1 (true :: bs)) =
      3 * shortcutWordDrift (true :: bs) +
        (2 ^ (bs.length + 1) - 3 ^ (1 + shortcutOnes bs)) := by
  change 2 * shortcutWordDrift (bs ++ [true]) =
    3 * (3 ^ shortcutOnes bs + 2 * shortcutWordDrift bs) +
      (2 ^ (bs.length + 1) - 3 ^ (1 + shortcutOnes bs))
  rw [shortcutWordDrift_append]
  have h1 : shortcutOnes [true] = 1 := rfl
  have h2 : shortcutWordDrift [true] = 1 := rfl
  rw [h1, h2]
  have hp : 3 ^ (1 + shortcutOnes bs) = 3 * 3 ^ shortcutOnes bs := by
    rw [Nat.add_comm, pow_succ]; ring
  omega

private theorem shortcutWordDrift_rotateWordLeft1_step (w : List Bool)
    (hw : 1 ≤ w.length) (hle : 3 ^ shortcutOnes w ≤ 2 ^ w.length) :
    2 * shortcutWordDrift (rotateWordLeft1 w) =
      if w.headD false then 3 * shortcutWordDrift w + (2 ^ w.length - 3 ^ shortcutOnes w)
      else shortcutWordDrift w := by
  cases w with
  | nil => simp at hw
  | cons b bs =>
    cases b
    · simpa [List.headD] using shortcutWordDrift_rotateWordLeft1_false bs
    · simpa [List.headD, shortcutOnes, List.length_cons] using
        shortcutWordDrift_rotateWordLeft1_true bs (by simpa [shortcutOnes, List.length_cons] using hle)

private theorem shortcutOnes_rotateWordLeft (r : ℕ) (w : List Bool) :
    shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft, ih, shortcutOnes_rotateWordLeft1]

/-- Every admissible parity word (`1 ≤ w.length`, `3 ^ A < 2 ^ S`) satisfies `CycleSteps w`. -/
theorem cycleSteps_of_admissible (w : List Bool) (hw : 1 ≤ w.length)
    (hlt : 3 ^ shortcutOnes w < 2 ^ w.length) : CycleSteps w := by
  intro r _
  have hrot_succ : rotateWordLeft (r + 1) w = rotateWordLeft1 (rotateWordLeft r w) := by
    have h1 := rotateWordLeft_add 1 r w
    rw [Nat.add_comm 1 r] at h1
    rw [h1]
    rfl
  unfold rotC bitAt cycleDen
  rw [hrot_succ]
  have hlen : (rotateWordLeft r w).length = w.length := rotateWordLeft_length r w
  have hones : shortcutOnes (rotateWordLeft r w) = shortcutOnes w :=
    shortcutOnes_rotateWordLeft r w
  have hstep := shortcutWordDrift_rotateWordLeft1_step (rotateWordLeft r w)
    (by rw [hlen]; exact hw) (by rw [hlen, hones]; exact Nat.le_of_lt hlt)
  rw [hlen, hones] at hstep
  exact hstep

/-! ## 2. The `81`-bit blocks and `wSlipFamily` -/

/-- Base `81`-bit Christoffel block `c27^3` (`51` ones). -/
def block81Base : List Bool := c27 ++ c27 ++ c27

/-- Slipped `81`-bit block `c27 ++ c27' ++ c27` (`51` ones). -/
def block81Slip : List Bool := c27 ++ c27' ++ c27

/-- Narrow-spread barrier word family `(block81Slip)^(K + 1) ++ block81Base`. -/
def wSlipFamily (K : ℕ) : List Bool :=
  (List.replicate (K + 1) block81Slip).flatten ++ block81Base

def d81 : ℕ := 2 ^ 81 - 3 ^ 51
def cMin81 : ℕ := min (shortcutWordDrift block81Base) (shortcutWordDrift block81Slip)
def cMax81 : ℕ := max (shortcutWordDrift block81Base) (shortcutWordDrift block81Slip)

theorem block81_specs :
    block81Base.length = 81 ∧ shortcutOnes block81Base = 51 ∧
    block81Slip.length = 81 ∧ shortcutOnes block81Slip = 51 ∧
    3 ^ 51 < 2 ^ 81 ∧ 2 ^ 27 < d81 ∧
    cMin81 ≤ shortcutWordDrift block81Base ∧ shortcutWordDrift block81Base ≤ cMax81 ∧
    cMin81 ≤ shortcutWordDrift block81Slip ∧ shortcutWordDrift block81Slip ≤ cMax81 := by
  decide

/-- Concatenation of `81`-bit `51`-ones blocks (`false` = `block81Base`, `true` = `block81Slip`). -/
def blocksWord : List Bool → List Bool
  | [] => []
  | b :: bs => (if b then block81Slip else block81Base) ++ blocksWord bs

theorem blocksWord_length (ts : List Bool) : (blocksWord ts).length = 81 * ts.length := by
  induction ts with
  | nil => simp [blocksWord]
  | cons b bs ih =>
    cases b <;>
      simp only [blocksWord, ↓reduceIte, Bool.false_eq_true, List.length_append,
        block81_specs.1, block81_specs.2.2.1, ih, List.length_cons] <;> ring

theorem blocksWord_shortcutOnes (ts : List Bool) :
    shortcutOnes (blocksWord ts) = 51 * ts.length := by
  induction ts with
  | nil => simp [blocksWord, shortcutOnes]
  | cons b bs ih =>
    cases b <;>
      simp only [blocksWord, ↓reduceIte, Bool.false_eq_true, shortcutOnes_append,
        block81_specs.2.1, block81_specs.2.2.2.1, ih, List.length_cons] <;> ring

/-- Geometric telescoping sum `G_N = ∑_{t=0}^{N-1} 2^(81*(N-1-t)) * 3^(51*t)`. -/
def geom8151 : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 ^ (51 * n) + 2 ^ 81 * geom8151 n

theorem d81_mul_geom8151 (n : ℕ) :
    d81 * geom8151 n = 2 ^ (81 * n) - 3 ^ (51 * n) := by
  induction n with
  | zero => simp [geom8151]
  | succ n ih =>
    have hlt81 : 3 ^ 51 < 2 ^ 81 := block81_specs.2.2.2.2.1
    have hle81 : 3 ^ 51 ≤ 2 ^ 81 := Nat.le_of_lt hlt81
    have hlt_n : 3 ^ (51 * n) ≤ 2 ^ (81 * n) := by
      have h51 : (3 ^ 51) ^ n ≤ (2 ^ 81) ^ n := Nat.pow_le_pow_left hle81 n
      simpa [Nat.pow_mul] using h51
    have hpow2 : 2 ^ (81 * (n + 1)) = 2 ^ 81 * 2 ^ (81 * n) := by
      rw [Nat.mul_succ, Nat.add_comm (81 * n) 81, Nat.pow_add]
    have hpow3 : 3 ^ (51 * (n + 1)) = 3 ^ 51 * 3 ^ (51 * n) := by
      rw [Nat.mul_succ, Nat.add_comm (51 * n) 51, Nat.pow_add]
    have h1 : d81 * 3 ^ (51 * n) + 3 ^ (51 * (n + 1)) = 2 ^ 81 * 3 ^ (51 * n) := by
      unfold d81
      rw [Nat.sub_mul, hpow3]
      have h3le : 3 ^ 51 * 3 ^ (51 * n) ≤ 2 ^ 81 * 3 ^ (51 * n) := Nat.mul_le_mul_right _ hle81
      omega
    have h2 : 2 ^ 81 * (d81 * geom8151 n) + 2 ^ 81 * 3 ^ (51 * n) = 2 ^ (81 * (n + 1)) := by
      rw [ih, Nat.mul_sub, ← hpow2]
      have h2le : 2 ^ 81 * 3 ^ (51 * n) ≤ 2 ^ (81 * (n + 1)) := by
        rw [hpow2]; exact Nat.mul_le_mul_left _ hlt_n
      omega
    have h3le_s : 3 ^ (51 * (n + 1)) ≤ 2 ^ (81 * (n + 1)) := by
      have h51 : (3 ^ 51) ^ (n + 1) ≤ (2 ^ 81) ^ (n + 1) := Nat.pow_le_pow_left hle81 (n + 1)
      simpa [Nat.pow_mul] using h51
    rw [geom8151, Nat.mul_add, Nat.mul_left_comm d81 (2 ^ 81) (geom8151 n)]
    omega

theorem shortcutWordDrift_blocksWord_bounds (ts : List Bool) :
    cMin81 * geom8151 ts.length ≤ shortcutWordDrift (blocksWord ts) ∧
    shortcutWordDrift (blocksWord ts) ≤ cMax81 * geom8151 ts.length := by
  induction ts with
  | nil => simp [blocksWord, shortcutWordDrift, geom8151]
  | cons b bs ih =>
    let blk := if b then block81Slip else block81Base
    have hblk_len : blk.length = 81 := by
      cases b <;> [exact block81_specs.1; exact block81_specs.2.2.1]
    have hblk_bounds : cMin81 ≤ shortcutWordDrift blk ∧ shortcutWordDrift blk ≤ cMax81 := by
      cases b
      · exact ⟨block81_specs.2.2.2.2.2.2.1, block81_specs.2.2.2.2.2.2.2.1⟩
      · exact ⟨block81_specs.2.2.2.2.2.2.2.2.1, block81_specs.2.2.2.2.2.2.2.2.2⟩
    simp only [blocksWord]
    change cMin81 * geom8151 (bs.length + 1) ≤ shortcutWordDrift (blk ++ blocksWord bs) ∧
      shortcutWordDrift (blk ++ blocksWord bs) ≤ cMax81 * geom8151 (bs.length + 1)
    rw [shortcutWordDrift_append, blocksWord_shortcutOnes, hblk_len]
    simp only [geom8151, Nat.mul_add]
    have hlo : cMin81 * 3 ^ (51 * bs.length) ≤ 3 ^ (51 * bs.length) * shortcutWordDrift blk := by
      rw [Nat.mul_comm cMin81]
      exact Nat.mul_le_mul_left _ hblk_bounds.1
    have hhi : 3 ^ (51 * bs.length) * shortcutWordDrift blk ≤ cMax81 * 3 ^ (51 * bs.length) := by
      rw [Nat.mul_comm cMax81]
      exact Nat.mul_le_mul_left _ hblk_bounds.2
    have hlo2 : cMin81 * (2 ^ 81 * geom8151 bs.length) ≤ 2 ^ 81 * shortcutWordDrift (blocksWord bs) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ih.1
    have hhi2 : 2 ^ 81 * shortcutWordDrift (blocksWord bs) ≤ cMax81 * (2 ^ 81 * geom8151 bs.length) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ih.2
    exact ⟨Nat.add_le_add hlo hlo2, Nat.add_le_add hhi hhi2⟩

theorem blocksWord_append (u v : List Bool) :
    blocksWord (u ++ v) = blocksWord u ++ blocksWord v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, blocksWord, ih, List.append_assoc]

theorem wSlipFamily_eq_blocksWord (K : ℕ) :
    wSlipFamily K = blocksWord (List.replicate (K + 1) true ++ [false]) := by
  unfold wSlipFamily
  have hrep : ∀ n, (List.replicate n block81Slip).flatten = blocksWord (List.replicate n true) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, blocksWord, ↓reduceIte, ih]
  rw [blocksWord_append, hrep]
  simp [blocksWord]

private theorem rotateWordLeft_nil : ∀ r : ℕ, rotateWordLeft r [] = []
  | 0 => rfl
  | r + 1 => by simp [rotateWordLeft, rotateWordLeft1, rotateWordLeft_nil r]

theorem rotateWordLeft_81_mul (ts : List Bool) (q : ℕ) :
    ∃ ts' : List Bool, ts'.length = ts.length ∧
      rotateWordLeft (81 * q) (blocksWord ts) = blocksWord ts' := by
  induction q generalizing ts with
  | zero => exact ⟨ts, rfl, by simp [rotateWordLeft]⟩
  | succ q ih =>
    have hstep81 : ∀ us : List Bool, ∃ vs : List Bool,
        vs.length = us.length ∧ rotateWordLeft 81 (blocksWord us) = blocksWord vs := by
      intro us
      cases us with
      | nil => exact ⟨[], rfl, by simp [blocksWord, rotateWordLeft_nil]⟩
      | cons b bs =>
        let blk := if b then block81Slip else block81Base
        have hblk_len : blk.length = 81 := by
          cases b <;> [exact block81_specs.1; exact block81_specs.2.2.1]
        have hrot_app : ∀ (u v : List Bool), rotateWordLeft u.length (u ++ v) = v ++ u := by
          intro u
          induction u with
          | nil => intro v; simp [rotateWordLeft]
          | cons x xs ihu =>
            intro v
            simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
              List.append_assoc]
            simpa [List.append_assoc] using ihu (v ++ [x])
        refine ⟨bs ++ [b], by simp, ?_⟩
        simp only [blocksWord]
        change rotateWordLeft 81 (blk ++ blocksWord bs) = blocksWord (bs ++ [b])
        rw [← hblk_len, hrot_app blk (blocksWord bs), blocksWord_append]
        simp [blocksWord, blk]
    obtain ⟨vs, hvlen, hvrot⟩ := hstep81 ts
    obtain ⟨ts', htlen, htrot⟩ := ih vs
    refine ⟨ts', by rw [htlen, hvlen], ?_⟩
    rw [show 81 * (q + 1) = 81 * q + 81 by ring, rotateWordLeft_add, hvrot, htrot]

private theorem blocksWord_block_slice_bit (ts : List Bool) (q t : ℕ)
    (hq : q < ts.length) (ht : t < 81) :
    bitAt (blocksWord ts) (81 * q + t) =
      (if ts[q]! then block81Slip else block81Base)[t]! := by
  have hmod : 81 * q + t < (blocksWord ts).length := by
    rw [blocksWord_length]; nlinarith
  unfold bitAt
  have hhead : ∀ w : List Bool, w.headD false = wordAt w 0 := by
    intro w; cases w <;> rfl
  rw [hhead, @wordAt_rotateWordLeft (81 * q + t) (blocksWord ts) 0
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hmod), Nat.zero_add, Nat.mod_eq_of_lt hmod]
  clear hmod
  induction ts generalizing q with
  | nil => simp at hq
  | cons b bs ih =>
    let blk := if b then block81Slip else block81Base
    have hblk_len : blk.length = 81 := by
      cases b <;> [exact block81_specs.1; exact block81_specs.2.2.1]
    simp only [blocksWord]
    cases q with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem!_cons_zero]
      rw [wordAt_append_lt (by rw [hblk_len]; exact ht)]
      have hget : ∀ (u : List Bool) (i : ℕ), i < u.length → wordAt u i = u[i]! := by
        intro u
        induction u with
        | nil => intro i hi; simp at hi
        | cons x xs ihu =>
          intro i hi
          cases i with
          | zero => rfl
          | succ i =>
            simp only [wordAt, List.getElem!_cons_succ]
            exact ihu i (by simp at hi; omega)
      exact hget blk t (by rw [hblk_len]; exact ht)
    | succ q =>
      have hge : blk.length ≤ 81 * (q + 1) + t := by rw [hblk_len]; omega
      rw [wordAt_append_ge hge, hblk_len]
      have hsub : 81 * (q + 1) + t - 81 = 81 * q + t := by omega
      rw [hsub, List.getElem!_cons_succ]
      exact ih q (by simp at hq; omega)

/-! ## 3. Exact `81`-step scaled envelope verification (`SpreadLe 61 20`) -/

/-- Exact interval recurrence at step `r` (`2^r * d81 * rotC` scale), normalized to `2^80 * d81`
via multiplication by `2^(80 - r)`. -/
def stepLoHi81 (r : ℕ) (b : Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if b then (3 * lo + 2 ^ r * d81, 3 * hi + 2 ^ r * d81) else (lo, hi)

/-- Check along an `81`-bit block that every state `r < 81` satisfies the universal `[L, U]`
scaled bounds at denominator `2^80 * d81`, carrying `p2 = 2^r` and `p2Inv = 2^(80 - r)` in `O(81)`. -/
def checkBlockEnvFast (d p2 p2Inv lo hi univLo univHi : ℕ) : List Bool → Bool
  | [] => true
  | b :: bs =>
    let scaledLo := p2Inv * lo
    let scaledHi := p2Inv * hi
    if univLo ≤ scaledLo && scaledHi ≤ univHi then
      let nxt := if b then (3 * lo + p2 * d, 3 * hi + p2 * d) else (lo, hi)
      checkBlockEnvFast d (2 * p2) (p2Inv / 2) nxt.1 nxt.2 univLo univHi bs
    else false

def d81Val : ℕ := 264157676153700583101605
def cMin81Val : ℕ := 81265689955051119007449850
def cMax81Val : ℕ := 82369812832875991842636538
def univLo81 : ℕ := 34024720604578715910196039157401862548913074995200
def univHi81 : ℕ := 103640047181878217502593037036082207760418221326336

theorem val_consts_eq :
    d81 = d81Val ∧ cMin81 = cMin81Val ∧ cMax81 = cMax81Val := by decide

theorem envelope81_ratio_ok : 20 * univHi81 ≤ 61 * univLo81 := by decide

theorem checkBlockEnvFast_base_ok :
    checkBlockEnvFast d81Val 1 (2 ^ 80) cMin81Val cMax81Val univLo81 univHi81 block81Base = true := by
  decide

theorem checkBlockEnvFast_slip_ok :
    checkBlockEnvFast d81Val 1 (2 ^ 80) cMin81Val cMax81Val univLo81 univHi81 block81Slip = true := by
  decide

theorem envelope81_cert :
    20 * univHi81 ≤ 61 * univLo81 ∧
    checkBlockEnvFast d81 1 (2 ^ 80) cMin81 cMax81 univLo81 univHi81 block81Base = true ∧
    checkBlockEnvFast d81 1 (2 ^ 80) cMin81 cMax81 univLo81 univHi81 block81Slip = true := by
  refine ⟨envelope81_ratio_ok, ?_, ?_⟩
  · simpa only [← val_consts_eq.1, ← val_consts_eq.2.1, ← val_consts_eq.2.2] using
      checkBlockEnvFast_base_ok
  · simpa only [← val_consts_eq.1, ← val_consts_eq.2.1, ← val_consts_eq.2.2] using
      checkBlockEnvFast_slip_ok

private theorem checkBlockEnvFast_sound :
    ∀ (bs : List Bool) (w : List Bool) (q r lo hi univLo univHi : ℕ),
      checkBlockEnvFast d81 (2 ^ r) (2 ^ (80 - r)) lo hi univLo univHi bs = true →
      r + bs.length ≤ 81 →
      q + bs.length ≤ w.length →
      CycleSteps w →
      (∀ t, t < bs.length → bitAt w (q + t) = bs[t]!) →
      lo * cycleDen w ≤ 2 ^ r * d81 * rotC w q →
      2 ^ r * d81 * rotC w q ≤ hi * cycleDen w →
      ∀ t, t < bs.length →
        univLo * cycleDen w ≤ 2 ^ 80 * d81 * rotC w (q + t) ∧
        2 ^ 80 * d81 * rotC w (q + t) ≤ univHi * cycleDen w
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, t, ht => by simp at ht
  | b :: bs, w, q, r, lo, hi, univLo, univHi, hchk, hrlen, hqub, hcyc, hbit, hlo, hhi, t, ht => by
    simp only [checkBlockEnvFast] at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hUL, hUH⟩ := hcond
      cases t with
      | zero =>
        simp only [Nat.add_zero]
        have hexp : 2 ^ 80 = 2 ^ (80 - r) * 2 ^ r := by
          rw [← Nat.pow_add]; congr 1; simp only [List.length_cons] at hrlen; omega
        have hmul_lo := Nat.mul_le_mul_left (2 ^ (80 - r)) hlo
        have hmul_hi := Nat.mul_le_mul_left (2 ^ (80 - r)) hhi
        have hscaled_lo : univLo * cycleDen w ≤ 2 ^ (80 - r) * (lo * cycleDen w) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hUL
        have hscaled_hi : 2 ^ (80 - r) * (hi * cycleDen w) ≤ univHi * cycleDen w := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hUH
        have hlhs : 2 ^ (80 - r) * (2 ^ r * d81 * rotC w q) = 2 ^ 80 * d81 * rotC w q := by
          rw [hexp]; ring
        rw [hlhs] at hmul_lo hmul_hi
        exact ⟨le_trans hscaled_lo hmul_lo, le_trans hmul_hi hscaled_hi⟩
      | succ t =>
        have hbs_pos : 1 ≤ bs.length := by simp only [List.length_cons] at ht; omega
        have hq_lt : q < w.length := by simp only [List.length_cons] at hqub; omega
        have hstep := hcyc q hq_lt
        have hb0 : bitAt w q = b := by simpa using hbit 0 (by simp)
        rw [hb0] at hstep
        have hpow_succ : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
        have hpow_inv : 2 ^ (80 - r) / 2 = 2 ^ (80 - (r + 1)) := by
          simp only [List.length_cons] at hrlen
          have hpos : 1 ≤ 80 - r := by omega
          rw [show 80 - r = (80 - (r + 1)) + 1 by omega, pow_succ, Nat.mul_div_left _ (by decide)]
        rw [hpow_succ, hpow_inv] at hchk
        have hlo_nxt : (stepLoHi81 r b lo hi).1 * cycleDen w ≤ 2 ^ (r + 1) * d81 * rotC w (q + 1) := by
          cases b
          · simp only [stepLoHi81, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            calc lo * cycleDen w ≤ 2 ^ r * d81 * rotC w q := hlo
              _ = 2 ^ r * d81 * (2 * rotC w (q + 1)) := by rw [hstep]
              _ = 2 ^ (r + 1) * d81 * rotC w (q + 1) := by rw [pow_succ]; ring
          · simp only [stepLoHi81, ↓reduceIte] at hstep ⊢
            calc (3 * lo + 2 ^ r * d81) * cycleDen w
                = 3 * (lo * cycleDen w) + 2 ^ r * d81 * cycleDen w := by ring
              _ ≤ 3 * (2 ^ r * d81 * rotC w q) + 2 ^ r * d81 * cycleDen w := by
                  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlo) _
              _ = 2 ^ r * d81 * (3 * rotC w q + cycleDen w) := by ring
              _ = 2 ^ r * d81 * (2 * rotC w (q + 1)) := by rw [hstep]
              _ = 2 ^ (r + 1) * d81 * rotC w (q + 1) := by rw [pow_succ]; ring
        have hhi_nxt : 2 ^ (r + 1) * d81 * rotC w (q + 1) ≤ (stepLoHi81 r b lo hi).2 * cycleDen w := by
          cases b
          · simp only [stepLoHi81, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            calc 2 ^ (r + 1) * d81 * rotC w (q + 1)
                = 2 ^ r * d81 * (2 * rotC w (q + 1)) := by rw [pow_succ]; ring
              _ = 2 ^ r * d81 * rotC w q := by rw [hstep]
              _ ≤ hi * cycleDen w := hhi
          · simp only [stepLoHi81, ↓reduceIte] at hstep ⊢
            calc 2 ^ (r + 1) * d81 * rotC w (q + 1)
                = 2 ^ r * d81 * (2 * rotC w (q + 1)) := by rw [pow_succ]; ring
              _ = 2 ^ r * d81 * (3 * rotC w q + cycleDen w) := by rw [hstep]
              _ = 3 * (2 ^ r * d81 * rotC w q) + 2 ^ r * d81 * cycleDen w := by ring
              _ ≤ 3 * (hi * cycleDen w) + 2 ^ r * d81 * cycleDen w := by
                  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hhi) _
              _ = (3 * hi + 2 ^ r * d81) * cycleDen w := by ring
        have ih := checkBlockEnvFast_sound bs w (q + 1) (r + 1) (stepLoHi81 r b lo hi).1
          (stepLoHi81 r b lo hi).2 univLo univHi
          (by simpa [stepLoHi81] using hchk)
          (by simp only [List.length_cons] at hrlen; omega)
          (by simp only [List.length_cons] at hqub; omega)
          hcyc
          (fun s hs => by
            have hs' := hbit (s + 1) (by simp only [List.length_cons]; omega)
            rw [show q + (s + 1) = (q + 1) + s by omega] at hs'
            exact hs')
          hlo_nxt hhi_nxt t (by simp only [List.length_cons] at ht; omega)
        rw [show q + (t + 1) = (q + 1) + t by omega]
        exact ih
    · contradiction

theorem blocksWord_admissible (ts : List Bool) (hts : 1 ≤ ts.length) :
    1 ≤ (blocksWord ts).length ∧
    3 ^ shortcutOnes (blocksWord ts) < 2 ^ (blocksWord ts).length ∧
    cycleDen (blocksWord ts) = 2 ^ (81 * ts.length) - 3 ^ (51 * ts.length) ∧
    2 ^ 27 < cycleDen (blocksWord ts) := by
  have hlen := blocksWord_length ts
  have hones := blocksWord_shortcutOnes ts
  have hden : cycleDen (blocksWord ts) = 2 ^ (81 * ts.length) - 3 ^ (51 * ts.length) := by
    unfold cycleDen; rw [hlen, hones]
  have hlt81 : 3 ^ 51 < 2 ^ 81 := block81_specs.2.2.2.2.1
  have hlt_pow : 3 ^ (51 * ts.length) < 2 ^ (81 * ts.length) := by
    have hpow : (3 ^ 51) ^ ts.length < (2 ^ 81) ^ ts.length :=
      Nat.pow_lt_pow_left hlt81 (by omega)
    simpa [Nat.pow_mul] using hpow
  have hgeom : 1 ≤ geom8151 ts.length := by
    obtain ⟨m, hm⟩ : ∃ m, ts.length = m + 1 := ⟨ts.length - 1, by omega⟩
    rw [hm]
    simp only [geom8151]
    have h3 : 1 ≤ 3 ^ (51 * m) := Nat.one_le_pow _ 3 (by decide)
    omega
  have hgt27 : 2 ^ 27 < cycleDen (blocksWord ts) := by
    rw [hden, ← d81_mul_geom8151]
    have hd81 : 2 ^ 27 < d81 := block81_specs.2.2.2.2.2.1
    nlinarith
  refine ⟨by rw [hlen]; omega, by rw [hlen, hones]; exact hlt_pow, hden, hgt27⟩

theorem blocksWord_spreadLe (ts : List Bool) (hts : 1 ≤ ts.length) :
    SpreadLe 61 20 (blocksWord ts) := by
  have hadm := blocksWord_admissible ts hts
  have hcyc : CycleSteps (blocksWord ts) := cycleSteps_of_admissible _ hadm.1 hadm.2.1
  have hbounds : ∀ i, i < (blocksWord ts).length →
      univLo81 * cycleDen (blocksWord ts) ≤ 2 ^ 80 * d81 * rotC (blocksWord ts) i ∧
      2 ^ 80 * d81 * rotC (blocksWord ts) i ≤ univHi81 * cycleDen (blocksWord ts) := by
    intro i hi
    rw [blocksWord_length] at hi
    set q := i / 81
    set t := i % 81
    have hq_lt : q < ts.length := Nat.div_lt_of_lt_mul hi
    have ht_lt : t < 81 := Nat.mod_lt i (by decide)
    have hi_eq : i = 81 * q + t := by omega
    obtain ⟨ts', hts'len, hts'rot⟩ := rotateWordLeft_81_mul ts q
    have hq_drift := shortcutWordDrift_blocksWord_bounds ts'
    have hrot_eq : rotC (blocksWord ts) (81 * q) = shortcutWordDrift (blocksWord ts') := by
      unfold rotC; rw [hts'rot]
    have hgeom : geom8151 ts'.length * d81 = cycleDen (blocksWord ts) := by
      rw [Nat.mul_comm, d81_mul_geom8151, hts'len, hadm.2.2.1]
    have hq_lo : cMin81 * cycleDen (blocksWord ts) ≤ 2 ^ 0 * d81 * rotC (blocksWord ts) (81 * q) := by
      rw [Nat.pow_zero, Nat.one_mul, hrot_eq, ← hgeom]
      calc cMin81 * (geom8151 ts'.length * d81)
          = d81 * (cMin81 * geom8151 ts'.length) := by ring
        _ ≤ d81 * shortcutWordDrift (blocksWord ts') := Nat.mul_le_mul_left _ hq_drift.1
    have hq_hi : 2 ^ 0 * d81 * rotC (blocksWord ts) (81 * q) ≤ cMax81 * cycleDen (blocksWord ts) := by
      rw [Nat.pow_zero, Nat.one_mul, hrot_eq, ← hgeom]
      calc d81 * shortcutWordDrift (blocksWord ts')
          ≤ d81 * (cMax81 * geom8151 ts'.length) := Nat.mul_le_mul_left _ hq_drift.2
        _ = cMax81 * (geom8151 ts'.length * d81) := by ring
    let blk := if ts[q]! then block81Slip else block81Base
    have hchk_blk : checkBlockEnvFast d81 (2 ^ 0) (2 ^ (80 - 0)) cMin81 cMax81 univLo81 univHi81 blk = true := by
      dsimp [blk]
      cases hqcase : ts[q]!
      · simpa using envelope81_cert.2.1
      · simpa using envelope81_cert.2.2
    have hblk_len : blk.length = 81 := by
      dsimp [blk]
      cases hqcase : ts[q]! <;> simp [block81_specs.1, block81_specs.2.2.1]
    have hqub : 81 * q + blk.length ≤ (blocksWord ts).length := by
      rw [hblk_len, blocksWord_length]; nlinarith
    have hbit : ∀ s, s < blk.length → bitAt (blocksWord ts) (81 * q + s) = blk[s]! := by
      intro s hs
      rw [hblk_len] at hs
      exact blocksWord_block_slice_bit ts q s hq_lt hs
    rw [hi_eq]
    exact checkBlockEnvFast_sound blk (blocksWord ts) (81 * q) 0 cMin81 cMax81 univLo81 univHi81
      hchk_blk (by omega) hqub hcyc hbit hq_lo hq_hi t (by omega)
  intro i hi j hj
  have hbi := hbounds i hi
  have hbj := hbounds j hj
  have hratio : 20 * univHi81 ≤ 61 * univLo81 := envelope81_cert.1
  have hd81_pos : 0 < 2 ^ 80 * d81 := by
    have : 2 ^ 27 < d81 := block81_specs.2.2.2.2.2.1
    positivity
  have hineq : (2 ^ 80 * d81) * (20 * rotC (blocksWord ts) i) ≤
      (2 ^ 80 * d81) * (61 * rotC (blocksWord ts) j) := by
    calc (2 ^ 80 * d81) * (20 * rotC (blocksWord ts) i)
        = 20 * (2 ^ 80 * d81 * rotC (blocksWord ts) i) := by ring
      _ ≤ 20 * (univHi81 * cycleDen (blocksWord ts)) := Nat.mul_le_mul_left 20 hbi.2
      _ = (20 * univHi81) * cycleDen (blocksWord ts) := by ring
      _ ≤ (61 * univLo81) * cycleDen (blocksWord ts) := Nat.mul_le_mul_right _ hratio
      _ = 61 * (univLo81 * cycleDen (blocksWord ts)) := by ring
      _ ≤ 61 * (2 ^ 80 * d81 * rotC (blocksWord ts) j) := Nat.mul_le_mul_left 61 hbj.1
      _ = (2 ^ 80 * d81) * (61 * rotC (blocksWord ts) j) := by ring
  exact Nat.le_of_mul_le_mul_left hineq hd81_pos

/-! ## 4. Mechanical balance vs `block81Slip` Hamming distance lower bound -/

/-- Hamming distance between two Boolean words of equal length. -/
def hammingDist : List Bool → List Bool → ℕ
  | [], [] => 0
  | a :: as, b :: bs => (if a != b then 1 else 0) + hammingDist as bs
  | _, _ => 0

theorem hammingDist_append {u₁ u₂ v₁ v₂ : List Bool} (hlen : u₁.length = v₁.length) :
    hammingDist (u₁ ++ u₂) (v₁ ++ v₂) = hammingDist u₁ v₁ + hammingDist u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [hammingDist]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v₁ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      rw [List.cons_append, List.cons_append, hammingDist, hammingDist,
        @ih bs (by omega), Nat.add_assoc]

theorem hammingDist_eq_zero_iff {u v : List Bool} (hlen : u.length = v.length) :
    hammingDist u v = 0 → u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => intro _; rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      intro h0
      simp only [List.length_cons] at hlen
      simp only [hammingDist] at h0
      have h1 : (if a != b then 1 else 0) = 0 := by omega
      have h2 : hammingDist as bs = 0 := by omega
      have hab : a = b := by
        cases a <;> cases b <;> simp_all
      rw [hab, @ih bs (by omega) h2]

private theorem drop_take_mechanicalWord (A S rho p L : ℕ) (hp : p + L ≤ S) :
    ((mechanicalWord A S rho).drop p).take L = mechFrom A S rho p L := by
  rw [mechanicalWord_eq_mechFrom]
  have hdrop : ∀ (k len i : ℕ), i ≤ len →
      (mechFrom A S rho k len).drop i = mechFrom A S rho (k + i) (len - i) := by
    intro k len i
    induction i generalizing k len with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      cases len with
      | zero => omega
      | succ len =>
        simp only [mechFrom, List.drop_succ_cons, ih (k + 1) len (by omega),
          Nat.add_assoc, Nat.add_comm 1 i, Nat.succ_sub_succ_eq_sub]
  have htake : ∀ (k len m : ℕ), m ≤ len →
      (mechFrom A S rho k len).take m = mechFrom A S rho k m := by
    intro k len m
    induction m generalizing k len with
    | zero => intro _; simp [mechFrom]
    | succ m ih =>
      intro hm
      cases len with
      | zero => omega
      | succ len =>
        simp only [mechFrom, List.take_succ_cons, ih (k + 1) len (by omega)]
  rw [hdrop 0 S p (by omega), Nat.zero_add]
  exact htake p (S - p) L (by omega)

private theorem mechFrom_shortcutOnes_gt {A S rho : ℕ} (hS : 0 < S) (hA : S < A) :
    ∀ k L, shortcutOnes (mechFrom A S rho k L) = L := by
  intro k L
  induction L generalizing k with
  | zero => rfl
  | succ L ih =>
    have hbit : mechanicalBit A S rho k = true := by
      unfold mechanicalBit
      rw [decide_eq_true_eq]
      have h1 : (k * A + rho) + S ≤ (k + 1) * A + rho := by nlinarith
      have hdiv : (k * A + rho) / S + 1 ≤ ((k + 1) * A + rho) / S := by
        calc (k * A + rho) / S + 1 = ((k * A + rho) + S) / S := (Nat.add_div_right _ hS).symm
          _ ≤ ((k + 1) * A + rho) / S := Nat.div_le_div_right h1
      omega
    simp only [mechFrom, shortcutOnes, hbit, ↓reduceIte, ih (k + 1)]
    omega

private theorem mechFrom_shortcutOnes_le {A S rho : ℕ} (hS : 0 < S) (hA : A ≤ S) :
    ∀ k L, shortcutOnes (mechFrom A S rho k L) =
      ((k + L) * A + rho) / S - (k * A + rho) / S := by
  intro k L
  induction L generalizing k with
  | zero => simp [mechFrom, shortcutOnes]
  | succ L ih =>
    have hstep_le1 : (k * A + rho) / S ≤ ((k + 1) * A + rho) / S :=
      Nat.div_le_div_right (by nlinarith)
    have hstep_le2 : ((k + 1) * A + rho) / S ≤ (k * A + rho) / S + 1 := by
      have hsum : (k + 1) * A + rho ≤ (k * A + rho) + S := by nlinarith
      calc ((k + 1) * A + rho) / S ≤ ((k * A + rho) + S) / S := Nat.div_le_div_right hsum
        _ = (k * A + rho) / S + 1 := Nat.add_div_right _ hS
    have hbit : (if mechanicalBit A S rho k then 1 else 0) =
        ((k + 1) * A + rho) / S - (k * A + rho) / S := by
      unfold mechanicalBit
      rcases Nat.lt_or_ge ((k * A + rho) / S) (((k + 1) * A + rho) / S) with hlt | hge
      · have htrue : decide ((k * A + rho) / S < ((k + 1) * A + rho) / S) = true :=
          decide_eq_true hlt
        rw [htrue]
        simp only [↓reduceIte]
        omega
      · have hfalse : decide ((k * A + rho) / S < ((k + 1) * A + rho) / S) = false :=
          decide_eq_false (by omega)
        rw [hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    have hstep_le3 : ((k + 1) * A + rho) / S ≤ ((k + 1 + L) * A + rho) / S :=
      Nat.div_le_div_right (by nlinarith)
    simp only [mechFrom, shortcutOnes, ih (k + 1), hbit]
    rw [show k + 1 + L = k + (L + 1) by omega] at hstep_le3 ⊢
    omega

private theorem div_sub_div_bounds (X Y S : ℕ) (hS : 0 < S) :
    Y / S ≤ (X + Y) / S - X / S ∧ (X + Y) / S - X / S ≤ Y / S + 1 := by
  have hXm := Nat.mod_lt X hS
  have hYm := Nat.mod_lt Y hS
  have hsum : X + Y = S * (X / S + Y / S) + (X % S + Y % S) := by
    calc X + Y = (S * (X / S) + X % S) + (S * (Y / S) + Y % S) := by
          rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = S * (X / S + Y / S) + (X % S + Y % S) := by ring
  have hlo : X / S + Y / S ≤ (X + Y) / S := by
    rw [Nat.le_div_iff_mul_le hS, Nat.mul_comm _ S]
    omega
  have hhi : (X + Y) / S < X / S + Y / S + 2 := by
    rw [Nat.div_lt_iff_lt_mul hS, Nat.mul_comm _ S, Nat.mul_add]
    omega
  have hle_sum : (X + Y) / S ≤ Y / S + 1 + X / S := by
    have := Nat.lt_succ_iff.mp hhi
    omega
  exact ⟨Nat.le_sub_of_add_le' hlo, Nat.sub_le_iff_le_add.mpr hle_sum⟩

theorem mechanicalWord_windows_balanced (A S rho L p₁ p₂ : ℕ) (hS : 0 < S)
    (hp₁ : p₁ + L ≤ S) (hp₂ : p₂ + L ≤ S) :
    shortcutOnes (((mechanicalWord A S rho).drop p₁).take L) ≤
      shortcutOnes (((mechanicalWord A S rho).drop p₂).take L) + 1 := by
  rw [drop_take_mechanicalWord A S rho p₁ L hp₁, drop_take_mechanicalWord A S rho p₂ L hp₂]
  rcases le_or_gt A S with hAS | hSA
  · rw [mechFrom_shortcutOnes_le hS hAS p₁ L, mechFrom_shortcutOnes_le hS hAS p₂ L]
    have h1 := div_sub_div_bounds (p₁ * A + rho) (L * A) S hS
    have h2 := div_sub_div_bounds (p₂ * A + rho) (L * A) S hS
    rw [show (p₁ + L) * A + rho = (p₁ * A + rho) + L * A by ring]
    rw [show (p₂ + L) * A + rho = (p₂ * A + rho) + L * A by ring]
    omega
  · rw [mechFrom_shortcutOnes_gt hS hSA p₁ L, mechFrom_shortcutOnes_gt hS hSA p₂ L]
    omega

theorem block81Slip_unbalanced_27 :
    shortcutOnes ((block81Slip.drop 19).take 27) = 18 ∧
    shortcutOnes ((block81Slip.drop 46).take 27) = 16 := by
  decide

private theorem slice81_subslice (u : List Bool) {p a L : ℕ}
    (hp : p + 81 ≤ u.length) (haL : a + L ≤ 81) :
    (((u.drop p).take 81).drop a).take L = (u.drop (p + a)).take L := by
  have hLlen : ((((u.drop p).take 81).drop a).take L).length = L := by
    rw [List.length_take, List.length_drop, List.length_take, List.length_drop]; omega
  have hRlen : ((u.drop (p + a)).take L).length = L := by
    rw [List.length_take, List.length_drop]; omega
  apply list_eq_of_wordAt_eq _ _ (by rw [hLlen, hRlen])
  intro i hi
  rw [hLlen] at hi
  rw [wordAt_take hi, wordAt_drop, wordAt_take (by omega), wordAt_drop, wordAt_take hi, wordAt_drop]
  rw [show p + (a + i) = p + a + i by omega]

theorem hammingDist_block81Slip_ge_one (A S rho p : ℕ) (hp : p + 81 ≤ S) :
    1 ≤ hammingDist block81Slip (((mechanicalWord A S rho).drop p).take 81) := by
  have hS : 0 < S := by omega
  have hm_len : (((mechanicalWord A S rho).drop p).take 81).length = 81 := by
    rw [List.length_take, List.length_drop, mechanicalWord_length]; omega
  by_contra h0
  have hzero : hammingDist block81Slip (((mechanicalWord A S rho).drop p).take 81) = 0 := by omega
  have heq : block81Slip = ((mechanicalWord A S rho).drop p).take 81 :=
    hammingDist_eq_zero_iff (by rw [block81_specs.2.2.1, hm_len]) hzero
  have hs1 : (block81Slip.drop 19).take 27 =
      ((mechanicalWord A S rho).drop (p + 19)).take 27 := by
    rw [heq]
    exact slice81_subslice (mechanicalWord A S rho)
      (by rw [mechanicalWord_length]; exact hp) (by omega)
  have hs2 : (block81Slip.drop 46).take 27 =
      ((mechanicalWord A S rho).drop (p + 46)).take 27 := by
    rw [heq]
    exact slice81_subslice (mechanicalWord A S rho)
      (by rw [mechanicalWord_length]; exact hp) (by omega)
  have hbal := mechanicalWord_windows_balanced A S rho 27 (p + 19) (p + 46) hS
    (by omega) (by omega)
  rw [← hs1, ← hs2, block81Slip_unbalanced_27.1, block81Slip_unbalanced_27.2] at hbal
  omega

theorem hammingDist_rep_block81Slip_ge (A S rho : ℕ) :
    ∀ (n p : ℕ) (tail : List Bool),
      p + (n * 81 + tail.length) = S →
      n ≤ hammingDist ((List.replicate n block81Slip).flatten ++ tail)
        ((mechanicalWord A S rho).drop p) := by
  intro n
  induction n with
  | zero => intro p tail _; exact Nat.zero_le _
  | succ n ih =>
    intro p tail hp
    have hsplit_w :
        (List.replicate (n + 1) block81Slip).flatten ++ tail =
          block81Slip ++ ((List.replicate n block81Slip).flatten ++ tail) := by
      simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
    have htake_drop :
        ((mechanicalWord A S rho).drop p) =
          (((mechanicalWord A S rho).drop p).take 81) ++
            ((mechanicalWord A S rho).drop (p + 81)) := by
      have hm := List.take_append_drop 81 ((mechanicalWord A S rho).drop p)
      rw [List.drop_drop] at hm
      exact hm.symm
    have htake_len : block81Slip.length =
        (((mechanicalWord A S rho).drop p).take 81).length := by
      rw [block81_specs.2.2.1, List.length_take, List.length_drop, mechanicalWord_length]
      omega
    rw [hsplit_w, htake_drop, hammingDist_append htake_len]
    have h1 := hammingDist_block81Slip_ge_one A S rho p (by omega)
    have h2 := ih (p + 81) tail (by omega)
    omega

/-! ## 5. Barrier `B-47`, Non-Vacuity (`> 2^27`), Foils, and Axiom Audit -/

/-- **Barrier `B-47` (`narrow_spread_unbounded_swap_barrier`):**
Narrowing spread into `SpreadLe 61 20` (`x_max / x_min ≤ 3.05`) does NOT bound Hamming/swap
distance from balanced mechanical words: for every `K_max : ℕ`, `wSlipFamily (2 * K_max)`
satisfies `3 ^ A < 2 ^ S`, `2 ^ 27 < cycleDen w`, `CycleSteps w`, `SpreadLe 61 20 w`, and
`2 * K_max < hammingDist w (mechanicalWord A w.length ρ)` for every `A, ρ : ℕ`. -/
theorem narrow_spread_unbounded_swap_barrier :
    ∀ K_max : ℕ, ∃ w : List Bool,
      3 ^ shortcutOnes w < 2 ^ w.length ∧
      2 ^ 27 < cycleDen w ∧
      CycleSteps w ∧
      SpreadLe 61 20 w ∧
      ∀ A ρ : ℕ, 2 * K_max < hammingDist w (mechanicalWord A w.length ρ) := by
  intro K_max
  let K := 2 * K_max
  let ts := List.replicate (K + 1) true ++ [false]
  have hw_eq : wSlipFamily K = blocksWord ts := wSlipFamily_eq_blocksWord K
  have hts_pos : 1 ≤ ts.length := by simp [ts]
  have hadm := blocksWord_admissible ts hts_pos
  rw [← hw_eq] at hadm
  have hcyc := cycleSteps_of_admissible (wSlipFamily K) hadm.1 hadm.2.1
  have hspread : SpreadLe 61 20 (wSlipFamily K) := by
    rw [hw_eq]; exact blocksWord_spreadLe ts hts_pos
  have hdist : ∀ A ρ : ℕ,
      2 * K_max < hammingDist (wSlipFamily K) (mechanicalWord A (wSlipFamily K).length ρ) := by
    intro A ρ
    have hw_len : (K + 1) * 81 + block81Base.length = (wSlipFamily K).length := by
      unfold wSlipFamily
      rw [List.length_append, replicate_flatten_length, block81_specs.2.2.1]
    have hge := hammingDist_rep_block81Slip_ge A (wSlipFamily K).length ρ (K + 1) 0 block81Base
      (by simpa [Nat.zero_add] using hw_len)
    simp only [List.drop_zero] at hge
    have hlt : 2 * K_max < K + 1 := by omega
    exact lt_of_lt_of_le hlt hge
  exact ⟨wSlipFamily K, hadm.2.1, hadm.2.2.2, hcyc, hspread, hdist⟩

/-- Concrete non-vacuity above `2 ^ 27` (`wSlipFamily 2`, length `324`). -/
example :
    3 ^ shortcutOnes (wSlipFamily 2) < 2 ^ (wSlipFamily 2).length ∧
    2 ^ 27 < cycleDen (wSlipFamily 2) ∧
    CycleSteps (wSlipFamily 2) ∧
    SpreadLe 61 20 (wSlipFamily 2) ∧
    ∀ A ρ : ℕ, 2 < hammingDist (wSlipFamily 2) (mechanicalWord A (wSlipFamily 2).length ρ) := by
  have hw := wSlipFamily_eq_blocksWord 2
  have hadm := blocksWord_admissible (List.replicate 3 true ++ [false]) (by decide)
  rw [← hw] at hadm
  refine ⟨hadm.2.1, hadm.2.2.2, cycleSteps_of_admissible _ hadm.1 hadm.2.1,
    by rw [hw]; exact blocksWord_spreadLe _ (by decide), ?_⟩
  intro A ρ
  have hw_len : 3 * 81 + block81Base.length = (wSlipFamily 2).length := by
    unfold wSlipFamily
    rw [List.length_append, replicate_flatten_length, block81_specs.2.2.1]
  have hge := hammingDist_rep_block81Slip_ge A (wSlipFamily 2).length ρ 3 0 block81Base hw_len
  simp only [List.drop_zero] at hge
  exact Nat.lt_of_lt_of_le (by omega) hge

/-- Foil (`3n - 1` carry foil): `{5, 7}` and `17` are genuine `3n - 1` cycles with `2^S < 3^A`,
showing `3^A < 2^S` and `+1` carry sign are load-bearing for our cycle/barrier separation. -/
example : CollatzLean.iterGenSyrD 3 1 true 2 5 = 5 ∧
    CollatzLean.iterGenSyrD 3 1 true 7 17 = 17 :=
  CollatzLean.minus1_cycles_5_17

/-- Foil (`5n + 1` slope foil): `{13, 33, 83}` on `5n + 1`. -/
example : CollatzLean.genSyrStepD 5 1 false 13 = 33 ∧
    CollatzLean.genSyrStepD 5 1 false 33 = 83 ∧
    CollatzLean.genSyrStepD 5 1 false 83 = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 13 1 33 (by unfold CollatzLean.genNumD; decide) (by decide)).1
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 33 1 83 (by unfold CollatzLean.genNumD; decide) (by decide)).1
  · exact (CollatzLean.genSyrD_of_factor 5 1 false 83 5 13 (by unfold CollatzLean.genNumD; decide) (by decide)).1

#print axioms cycleSteps_of_admissible
#print axioms envelope81_cert
#print axioms blocksWord_spreadLe
#print axioms hammingDist_block81Slip_ge_one
#print axioms narrow_spread_unbounded_swap_barrier

end CollatzSynthesis.NarrowSpreadSwapBarrier
