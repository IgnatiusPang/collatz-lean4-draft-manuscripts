import CollatzLean.Convergent33M2075
import CollatzLean.HalfIntegerCarrySynthesis

namespace CollatzLean

/-!
# Phase 27A: `128`-Bit Continued-Fraction Cascade `c[16]..c[21]` & `c[20]` Kummer Runs Law

Extends Phase 26B (`Convergent33M2075.lean`, which reached `c[14] / c[15]`) up through **`c[21]`**
of `log₂(3)` via verified `128`-bit binary-squaring interval propagation (`D = 2^128`), and derives
the corresponding `c[20]` Kummer runs & carry-deficit cycle law above `2^25 = 33,554,432`:

1. **Full `c[16]..c[21]` Convergent Tower:**
   * `conv_53715833_85137581` (`c[16]` lower): `2^85,137,581 < 3^53,715,833`
   * `conv_171928773_272500658` (`c[17]` upper): `3^171,928,773 < 2^272,500,658`
   * `conv_225644606_357638239` (`c[18]` lower): `2^357,638,239 < 3^225,644,606`
   * `conv_397573379_630138897` (`c[19]` upper): `3^397,573,379 < 2^630,138,897`
   * `conv_6189245291_9809721694` (`c[20]` lower): `2^9,809,721,694 < 3^6,189,245,291`
   * `conv_6586818670_10439860591` (`c[21]` upper): `3^6,586,818,670 < 2^10,439,860,591`
   * `convergent_c20_c21_bracket`: consecutive bracket around `log₂(3)` at `10¹⁰`-scale!
2. **Global `c[20]` Even/Odd Slope (`cycle_c20_even_odd_slope`):**
   Every nontrivial cycle satisfies `9,809,721,694 * oddSteps p n + 1 ≤ 6,189,245,291 * evenSteps p n`.
3. **`c[20]` Kummer Runs & Carry-Deficit Law (`nontrivial_cycle_runs_c20_bound`):**
   Every nontrivial cycle rotates to an odd vertex `x ≥ 33,554,433` satisfying
   `3,620,476,403 * o + 1 ≤ 6,189,245,291 * sumOnesRuns o x` and
   `3,620,476,403 * o + 1 ≤ 6,189,245,291 * (sumPopcountSyracuse o x - sumMul3Carries o x)`.
-/

private def ScaledBounds27a (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds27a (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds27a (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_27a {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds27a B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds27a B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds27a ScaledBounds27a at hP ⊢
  obtain ⟨h1, h2⟩ := hP
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul h1 h1
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hlo
    have hL : (B2 ^ p * B2 ^ p) * (P2lo * D) = ((B2 ^ p * B2 ^ p) * P2lo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM1 : (B2 ^ p * B2 ^ p) * (Plo * Plo) = (B2 ^ p * Plo) * (B2 ^ p * Plo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    rw [hL] at hm2
    rw [← hM1, hR1] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul h2 h2
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p) hhi
    have hL1 : (B1 ^ q * D) * (B1 ^ q * D) = ((B1 ^ q * B1 ^ q) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q) D, ← Nat.mul_assoc]
    have hM1 : (B2 ^ p * Phi) * (B2 ^ p * Phi) = (B2 ^ p * B2 ^ p) * (Phi * Phi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR1 : (B2 ^ p * B2 ^ p) * (P2hi * D) = ((B2 ^ p * B2 ^ p) * P2hi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL1, hM1] at hm
    rw [hR1] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem scaled_pow_succ_27a {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds27a B2 B1 p q D Plo Phi)
    (h1 : PowBounds27a B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds27a B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds27a ScaledBounds27a at hP h1 ⊢
  obtain ⟨hP_lo, hP_hi⟩ := hP
  obtain ⟨h1_lo, h1_hi⟩ := h1
  rw [Nat.pow_add, Nat.pow_add]
  refine ⟨?_, ?_⟩
  · have hm := Nat.mul_le_mul hP_lo h1_lo
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hlo
    have hL : (B2 ^ p * B2 ^ p1) * (Pnlo * D) = ((B2 ^ p * B2 ^ p1) * Pnlo) * D :=
      (Nat.mul_assoc _ _ _).symm
    have hM : (B2 ^ p * B2 ^ p1) * (Plo * R1lo) = (B2 ^ p * Plo) * (B2 ^ p1 * R1lo) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    rw [hL, hM] at hm2
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm2 hm) hD
  · have hm := Nat.mul_le_mul hP_hi h1_hi
    have hm2 := Nat.mul_le_mul_left (B2 ^ p * B2 ^ p1) hhi
    have hL : (B1 ^ q * D) * (B1 ^ q1 * D) = ((B1 ^ q * B1 ^ q1) * D) * D := by
      rw [Nat.mul_mul_mul_comm (B1 ^ q) D (B1 ^ q1) D, ← Nat.mul_assoc]
    have hM : (B2 ^ p * Phi) * (B2 ^ p1 * R1hi) = (B2 ^ p * B2 ^ p1) * (Phi * R1hi) :=
      Nat.mul_mul_mul_comm _ _ _ _
    have hR : (B2 ^ p * B2 ^ p1) * (Pnhi * D) = ((B2 ^ p * B2 ^ p1) * Pnhi) * D :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hM] at hm
    rw [hR] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hm2) hD

private theorem cf_propagate_from_pow_27a
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds27a B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds27a B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds27a B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds27a ScaledBounds27a at h0 ha ⊢
  obtain ⟨h0_lo, h0_hi⟩ := h0
  obtain ⟨ha_lo, ha_hi⟩ := ha
  refine ⟨?_, ?_⟩
  · have hprod := Nat.mul_le_mul h0_lo ha_hi
    have hL : (B1 ^ q0 * R0lo) * (B1 ^ qa * D) = B1 ^ q2 * (R0lo * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    have hR : (B2 ^ p0 * D) * (B2 ^ pa * Pahi) = (B2 ^ p2 * D) * Pahi := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left (B1 ^ q2) hr_lo
    rw [← Nat.mul_assoc] at hs1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hs1 hprod) hPahi
  · have hprod := Nat.mul_le_mul h0_hi ha_lo
    have hL : (B2 ^ p0 * D) * (B2 ^ pa * Palo) = (B2 ^ p2 * D) * Palo := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp, Nat.mul_assoc]
    have hR : (B1 ^ q0 * R0hi) * (B1 ^ qa * D) = B1 ^ q2 * (R0hi * D) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hR2 : B1 ^ q2 * (R2hi * Palo) = (B1 ^ q2 * R2hi) * Palo := (Nat.mul_assoc _ _ _).symm
    rw [hR2] at hs2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprod hs2) hPalo

private theorem conv_strict_of_hi_27a {B1 B2 p q D lo hi : Nat}
    (hconv : PowBounds27a B1 B2 p q D lo hi) (hB1 : 1 ≤ B1) (hhi : hi < D) :
    B2 ^ q < B1 ^ p :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hconv.2 (Nat.mul_lt_mul_of_pos_left hhi (one_le_pow_pos B1 p hB1)))

private abbrev D128_27a : Nat := 340282366920938463463374607431768211456

set_option exponentiation.threshold 524288 in
private theorem c12_128_27a :
    PowBounds27a 3 2 111202 176251 D128_27a
      340281141834084014734791975606643112866 340281141834084014734791975606643112867 := by
  exact ⟨by decide, by decide⟩

set_option exponentiation.threshold 524288 in
private theorem c13_128_27a :
    PowBounds27a 2 3 301994 190537 D128_27a
      340282344970173444125912616851586510561 340282344970173444125912616851586510562 := by
  exact ⟨by decide, by decide⟩

private theorem p13_2_27a :
    PowBounds27a 2 3 603988 381074 D128_27a
      340282323019409840777440282380836182020 340282323019409840777440282380836182023 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) c13_128_27a (by decide) (by decide)

private theorem p13_3_27a :
    PowBounds27a 2 3 905982 571611 D128_27a
      340282301068647653417866262108788328282 340282301068647653417866262108788328287 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p13_2_27a c13_128_27a (by decide) (by decide)

private theorem p13_6_27a :
    PowBounds27a 2 3 1811964 1143222 D128_27a
      340282235216369587271620667465954213636 340282235216369587271620667465954213647 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p13_3_27a (by decide) (by decide)

private theorem p13_12_27a :
    PowBounds27a 2 3 3623928 2286444 D128_27a
      340282103511851686667052806248358606687 340282103511851686667052806248358606710 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p13_6_27a (by decide) (by decide)

private theorem p13_13_27a :
    PowBounds27a 2 3 3925922 2476981 D128_27a
      340282081561103659191438124169538388802 340282081561103659191438124169538388827 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p13_12_27a c13_128_27a (by decide) (by decide)

private theorem p13_26_27a :
    PowBounds27a 2 3 7851844 4953962 D128_27a
      340281796201508156873512208106044991309 340281796201508156873512208106044991360 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p13_13_27a (by decide) (by decide)

private theorem p13_27_27a :
    PowBounds27a 2 3 8153838 5144499 D128_27a
      340281774250779953220095170704001345724 340281774250779953220095170704001345777 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p13_26_27a c13_128_27a (by decide) (by decide)

private theorem p13_54_27a :
    PowBounds27a 2 3 16307676 10288998 D128_27a
      340281181581653697218982118403749877978 340281181581653697218982118403749878085 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p13_27_27a (by decide) (by decide)

private theorem p13_55_27a :
    PowBounds27a 2 3 16609670 10479535 D128_27a
      340281159630965141156251429630770200017 340281159630965141156251429630770200126 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p13_54_27a c13_128_27a (by decide) (by decide)

private theorem c14_128_27a :
    PowBounds27a 3 2 10590737 16785921 D128_27a
      340282349123994195150181743323958472381 340282349123994195150181743323958472492 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c12_128_27a p13_55_27a (by decide) (by decide)

private theorem c15_128_27a :
    PowBounds27a 2 3 17087915 10781274 D128_27a
      340282362767117495192114572229061868476 340282362767117495192114572229061868589 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c13_128_27a c14_128_27a (by decide) (by decide)

private theorem p15_2_27a :
    PowBounds27a 2 3 34175830 21562548 D128_27a
      340282358613296577626475261884110360717 340282358613296577626475261884110360944 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) c15_128_27a (by decide) (by decide)

private theorem p15_4_27a :
    PowBounds27a 2 3 68351660 43125096 D128_27a
      340282350305654894612056339916938199264 340282350305654894612056339916938199719 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p15_2_27a (by decide) (by decide)

private theorem c16_128_27a :
    PowBounds27a 3 2 53715833 85137581 D128_27a
      340282365739277706303451357740707474861 340282365739277706303451357740707475428 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c14_128_27a p15_4_27a (by decide) (by decide)

private theorem p16_2_27a :
    PowBounds27a 3 2 107431666 170275162 D128_27a
      340282364557616953246950091523112916079 340282364557616953246950091523112917214 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) c16_128_27a (by decide) (by decide)

private theorem p16_3_27a :
    PowBounds27a 3 2 161147499 255412743 D128_27a
      340282363375956204293870794529487060960 340282363375956204293870794529487062663 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p16_2_27a c16_128_27a (by decide) (by decide)

private theorem c17_128_27a :
    PowBounds27a 2 3 272500658 171928773 D128_27a
      340282366312099748018878781913071577256 340282366312099748018878781913071579073 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c15_128_27a p16_3_27a (by decide) (by decide)

private theorem c18_128_27a :
    PowBounds27a 3 2 225644606 357638239 D128_27a
      340282366348116420723044718180028134463 340282366348116420723044718180028136848 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c16_128_27a c17_128_27a (by decide) (by decide)

private theorem c19_128_27a :
    PowBounds27a 2 3 630138897 397573379 D128_27a
      340282366884921790698579187913822107098 340282366884921790698579187913822111301 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c17_128_27a c18_128_27a (by decide) (by decide)

private theorem p19_2_27a :
    PowBounds27a 2 3 1260277794 795146758 D128_27a
      340282366848905117937595898682802533395 340282366848905117937595898682802541802 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) c19_128_27a (by decide) (by decide)

private theorem p19_3_27a :
    PowBounds27a 2 3 1890416691 1192720137 D128_27a
      340282366812888445180424739738306001180 340282366812888445180424739738306013791 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p19_2_27a c19_128_27a (by decide) (by decide)

private theorem p19_6_27a :
    PowBounds27a 2 3 3780833382 2385440274 D128_27a
      340282366704838426931784044619919761784 340282366704838426931784044619919787007 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p19_3_27a (by decide) (by decide)

private theorem p19_7_27a :
    PowBounds27a 2 3 4410972279 2783013653 D128_27a
      340282366668821754189861406817480503842 340282366668821754189861406817480533269 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p19_6_27a c19_128_27a (by decide) (by decide)

private theorem p19_14_27a :
    PowBounds27a 2 3 8821944558 5566027306 D128_27a
      340282366416705045103142590143966983035 340282366416705045103142590143967041890 :=
  scaled_pow_double_27a (by decide) (by decide) (by decide) p19_7_27a (by decide) (by decide)

private theorem p19_15_27a :
    PowBounds27a 2 3 9452083455 5963600685 D128_27a
      340282366380688372391716994606274793593 340282366380688372391716994606274856652 :=
  scaled_pow_succ_27a (by decide) (by decide) (by decide) p19_14_27a c19_128_27a (by decide) (by decide)

private theorem c20_128_27a :
    PowBounds27a 3 2 6189245291 9809721694 D128_27a
      340282366888366511742989396119864456786 340282366888366511742989396119864522231 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c18_128_27a p19_15_27a (by decide) (by decide)

private theorem c21_128_27a :
    PowBounds27a 2 3 10439860591 6586818670 D128_27a
      340282366917493742418634669276522953474 340282366917493742418634669276523023123 :=
  cf_propagate_from_pow_27a (by decide) (by decide) (by decide) (by decide) (by decide)
    c19_128_27a c20_128_27a (by decide) (by decide)

/-- Strict Convergent `c[16]` (`53,715,833, 85,137,581`): `2 ^ 85,137,581 < 3 ^ 53,715,833`. -/
theorem conv_53715833_85137581 : 2 ^ 85137581 < 3 ^ 53715833 := by
  have h := conv_strict_of_hi_27a c16_128_27a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[17]` (`171,928,773, 272,500,658`): `3 ^ 171,928,773 < 2 ^ 272,500,658`. -/
theorem conv_171928773_272500658 : 3 ^ 171928773 < 2 ^ 272500658 := by
  have h := conv_strict_of_hi_27a c17_128_27a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[18]` (`225,644,606, 357,638,239`): `2 ^ 357,638,239 < 3 ^ 225,644,606`. -/
theorem conv_225644606_357638239 : 2 ^ 357638239 < 3 ^ 225644606 := by
  have h := conv_strict_of_hi_27a c18_128_27a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[19]` (`397,573,379, 630,138,897`): `3 ^ 397,573,379 < 2 ^ 630,138,897`. -/
theorem conv_397573379_630138897 : 3 ^ 397573379 < 2 ^ 630138897 := by
  have h := conv_strict_of_hi_27a c19_128_27a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[20]` (`6,189,245,291, 9,809,721,694`): `2 ^ 9,809,721,694 < 3 ^ 6,189,245,291`. -/
theorem conv_6189245291_9809721694 : 2 ^ 9809721694 < 3 ^ 6189245291 := by
  have h := conv_strict_of_hi_27a c20_128_27a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[21]` (`6,586,818,670, 10,439,860,591`): `3 ^ 6,586,818,670 < 2 ^ 10,439,860,591`. -/
theorem conv_6586818670_10439860591 : 3 ^ 6586818670 < 2 ^ 10439860591 := by
  have h := conv_strict_of_hi_27a c21_128_27a (by decide) (by decide)
  exact h

/-- Exact Consecutive Convergent Bracket `(c[20], c[21])` at `10¹⁰`-scale. -/
theorem convergent_c20_c21_bracket :
    2 ^ 9809721694 < 3 ^ 6189245291 ∧ 3 ^ 6586818670 < 2 ^ 10439860591 :=
  ⟨conv_6189245291_9809721694, conv_6586818670_10439860591⟩

private theorem pow_le_pow_exp_27a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_27a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_27a (p q A S : Nat) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_27a (by decide) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_27a hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := pow_lt_pow_base_27a hratio hp
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow2 hpow3)

/-- Global `c[20]` Convergent Cycle Slope:
    every Collatz cycle `(n, p)` obeys `9,809,721,694 * oddSteps p n + 1 ≤ 6,189,245,291 * evenSteps p n`. -/
theorem cycle_c20_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    9809721694 * oddSteps p n + 1 ≤ 6189245291 * evenSteps p n := by
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hratio := cycle_ratio_bound n p hn hp hcyc
  exact stern_brocot_pos_gap_27a 6189245291 9809721694 (oddSteps p n) (evenSteps p n)
    (by decide) hodd_pos conv_6189245291_9809721694 hratio

private theorem sumPopcountMul3_le_27a (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

/-- Sharpened `c[20]` Kummer Runs & Carry-Deficit Law Above `2^25`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
    * **`3,620,476,403 * oddSteps p n + 1 ≤ 6,189,245,291 * sumOnesRuns (oddSteps p n) x`**
    * **`3,620,476,403 * oddSteps p n + 1 ≤ 6,189,245,291 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_runs_c20_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      3620476403 * oddSteps p n + 1 ≤ 6189245291 * sumOnesRuns (oddSteps p n) x ∧
      3620476403 * oddSteps p n + 1 ≤
        6189245291 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, _, _, _⟩ :=
    nontrivial_cycle_half_int_carry_and_runs_33m n p hn hp hcyc hnontriv
  have hslope := cycle_c20_even_odd_slope n p hn hp hcyc
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hmul := sumPopcountMul3_le_27a (oddSteps p n) x
  have hruns : 3620476403 * oddSteps p n + 1 ≤ 6189245291 * sumOnesRuns (oddSteps p n) x := by
    omega
  have hdef : 3620476403 * oddSteps p n + 1 ≤
      6189245291 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hruns, hdef⟩

end CollatzLean
