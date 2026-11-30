import CollatzLean.HigherConvergentC22C27

namespace CollatzLean

/-!
# Phase 29A: `128`-Bit Continued-Fraction Cascade `c[28]..c[33]` (`206Q`-Scale) & `c[32]` Runs Law

Extends Phase 28A (`HigherConvergentC22C27.lean`, which reached `c[26] / c[27]`) up through
**`c[33]`** (`p = 130,441,933,147,714,940`, `q = 206,745,572,560,704,147` at `200`-quadrillion scale!)
of `log₂(3)` via verified `128`-bit binary-squaring interval propagation (`D = 2^128`), and upgrades
the global Kummer runs & carry-deficit cycle law above `2^25 = 33,554,432`:

1. **Full `c[28]..c[33]` Convergent Tower:**
   * `conv_52449289519716_83130157078217` (`c[28]` lower): `2^83,130,157,078,217 < 3^52,449,289,519,716`
   * `conv_431166034846567_683381996816440` (`c[29]` upper): `3^431,166,034,846,567 < 2^683,381,996,816,440`
   * `conv_483615324366283_766512153894657` (`c[30]` lower): `2^766,512,153,894,657 < 3^483,615,324,366,283`
   * `conv_5750934602875680_9115015689657667` (`c[31]` upper): `3^5,750,934,602,875,680 < 2^9,115,015,689,657,667`
   * `conv_6234549927241963_9881527843552324` (`c[32]` lower): `2^9,881,527,843,552,324 < 3^6,234,549,927,241,963`
   * `conv_130441933147714940_206745572560704147` (`c[33]` upper): `3^130,441,933,147,714,940 < 2^206,745,572,560,704,147`
   * `convergent_c32_c33_bracket`: exact consecutive bracket around `log₂(3)` at `2.067 × 10¹⁷`-scale!
2. **Global `c[32]` Even/Odd Slope (`cycle_c32_even_odd_slope`):**
   Every nontrivial cycle satisfies `9,881,527,843,552,324 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * evenSteps p n`.
3. **`c[32]` Kummer Runs & Carry-Deficit Law (`nontrivial_cycle_runs_c32_bound`):**
   Every nontrivial cycle rotates to an odd vertex `x ≥ 33,554,433` satisfying
   `3,646,977,916,310,361 * o + 1 ≤ 6,234,549,927,241,963 * sumOnesRuns o x` and
   `3,646,977,916,310,361 * o + 1 ≤ 6,234,549,927,241,963 * (sumPopcountSyracuse o x - sumMul3Carries o x)`.
-/

private def ScaledBounds29a (X Y D lo hi : Nat) : Prop :=
  X * lo ≤ Y * D ∧ Y * D ≤ X * hi

private def PowBounds29a (B1 B2 p q D lo hi : Nat) : Prop :=
  ScaledBounds29a (B1 ^ p) (B2 ^ q) D lo hi

private theorem scaled_pow_double_29a {B1 B2 p q p2 q2 D Plo Phi P2lo P2hi : Nat}
    (hD : 1 ≤ D) (hp : p + p = p2) (hq : q + q = q2)
    (hP : PowBounds29a B2 B1 p q D Plo Phi)
    (hlo : P2lo * D ≤ Plo * Plo) (hhi : Phi * Phi ≤ P2hi * D) :
    PowBounds29a B2 B1 p2 q2 D P2lo P2hi := by
  subst hp
  subst hq
  unfold PowBounds29a ScaledBounds29a at hP ⊢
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

private theorem scaled_pow_succ_29a {B1 B2 p q p1 q1 p2 q2 D Plo Phi R1lo R1hi Pnlo Pnhi : Nat}
    (hD : 1 ≤ D) (hp : p + p1 = p2) (hq : q + q1 = q2)
    (hP : PowBounds29a B2 B1 p q D Plo Phi)
    (h1 : PowBounds29a B2 B1 p1 q1 D R1lo R1hi)
    (hlo : Pnlo * D ≤ Plo * R1lo) (hhi : Phi * R1hi ≤ Pnhi * D) :
    PowBounds29a B2 B1 p2 q2 D Pnlo Pnhi := by
  subst hp
  subst hq
  unfold PowBounds29a ScaledBounds29a at hP h1 ⊢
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

private theorem cf_propagate_from_pow_29a
    {B1 B2 p0 q0 pa qa p2 q2 D R0lo R0hi Palo Pahi R2lo R2hi : Nat}
    (_hD : 1 ≤ D) (hPalo : 1 ≤ Palo) (hPahi : 1 ≤ Pahi)
    (hp : p0 + pa = p2) (hq : q0 + qa = q2)
    (h0 : PowBounds29a B1 B2 q0 p0 D R0lo R0hi)
    (ha : PowBounds29a B2 B1 pa qa D Palo Pahi)
    (hr_lo : R2lo * Pahi ≤ R0lo * D) (hr_hi : R0hi * D ≤ R2hi * Palo) :
    PowBounds29a B1 B2 q2 p2 D R2lo R2hi := by
  unfold PowBounds29a ScaledBounds29a at h0 ha ⊢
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

private theorem conv_strict_of_hi_29a {B1 B2 p q D lo hi : Nat}
    (hconv : PowBounds29a B1 B2 p q D lo hi) (hB1 : 1 ≤ B1) (hhi : hi < D) :
    B2 ^ q < B1 ^ p :=
  Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt hconv.2 (Nat.mul_lt_mul_of_pos_left hhi (one_le_pow_pos B1 p hB1)))

private abbrev D128_29a : Nat := 340282366920938463463374607431768211456

set_option exponentiation.threshold 524288 in
private theorem c12_128_29a :
    PowBounds29a 3 2 111202 176251 D128_29a
      340281141834084014734791975606643112866 340281141834084014734791975606643112867 := by
  exact ⟨by decide, by decide⟩

set_option exponentiation.threshold 524288 in
private theorem c13_128_29a :
    PowBounds29a 2 3 301994 190537 D128_29a
      340282344970173444125912616851586510561 340282344970173444125912616851586510562 := by
  exact ⟨by decide, by decide⟩

private theorem p13_2_29a :
    PowBounds29a 2 3 603988 381074 D128_29a
      340282323019409840777440282380836182020 340282323019409840777440282380836182023 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c13_128_29a (by decide) (by decide)

private theorem p13_3_29a :
    PowBounds29a 2 3 905982 571611 D128_29a
      340282301068647653417866262108788328282 340282301068647653417866262108788328287 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p13_2_29a c13_128_29a (by decide) (by decide)

private theorem p13_6_29a :
    PowBounds29a 2 3 1811964 1143222 D128_29a
      340282235216369587271620667465954213636 340282235216369587271620667465954213647 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p13_3_29a (by decide) (by decide)

private theorem p13_12_29a :
    PowBounds29a 2 3 3623928 2286444 D128_29a
      340282103511851686667052806248358606687 340282103511851686667052806248358606710 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p13_6_29a (by decide) (by decide)

private theorem p13_13_29a :
    PowBounds29a 2 3 3925922 2476981 D128_29a
      340282081561103659191438124169538388802 340282081561103659191438124169538388827 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p13_12_29a c13_128_29a (by decide) (by decide)

private theorem p13_26_29a :
    PowBounds29a 2 3 7851844 4953962 D128_29a
      340281796201508156873512208106044991309 340281796201508156873512208106044991360 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p13_13_29a (by decide) (by decide)

private theorem p13_27_29a :
    PowBounds29a 2 3 8153838 5144499 D128_29a
      340281774250779953220095170704001345724 340281774250779953220095170704001345777 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p13_26_29a c13_128_29a (by decide) (by decide)

private theorem p13_54_29a :
    PowBounds29a 2 3 16307676 10288998 D128_29a
      340281181581653697218982118403749877978 340281181581653697218982118403749878085 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p13_27_29a (by decide) (by decide)

private theorem p13_55_29a :
    PowBounds29a 2 3 16609670 10479535 D128_29a
      340281159630965141156251429630770200017 340281159630965141156251429630770200126 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p13_54_29a c13_128_29a (by decide) (by decide)

private theorem c14_128_29a :
    PowBounds29a 3 2 10590737 16785921 D128_29a
      340282349123994195150181743323958472381 340282349123994195150181743323958472492 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c12_128_29a p13_55_29a (by decide) (by decide)

private theorem c15_128_29a :
    PowBounds29a 2 3 17087915 10781274 D128_29a
      340282362767117495192114572229061868476 340282362767117495192114572229061868589 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c13_128_29a c14_128_29a (by decide) (by decide)

private theorem p15_2_29a :
    PowBounds29a 2 3 34175830 21562548 D128_29a
      340282358613296577626475261884110360717 340282358613296577626475261884110360944 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c15_128_29a (by decide) (by decide)

private theorem p15_4_29a :
    PowBounds29a 2 3 68351660 43125096 D128_29a
      340282350305654894612056339916938199264 340282350305654894612056339916938199719 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p15_2_29a (by decide) (by decide)

private theorem c16_128_29a :
    PowBounds29a 3 2 53715833 85137581 D128_29a
      340282365739277706303451357740707474861 340282365739277706303451357740707475428 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c14_128_29a p15_4_29a (by decide) (by decide)

private theorem p16_2_29a :
    PowBounds29a 3 2 107431666 170275162 D128_29a
      340282364557616953246950091523112916079 340282364557616953246950091523112917214 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c16_128_29a (by decide) (by decide)

private theorem p16_3_29a :
    PowBounds29a 3 2 161147499 255412743 D128_29a
      340282363375956204293870794529487060960 340282363375956204293870794529487062663 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p16_2_29a c16_128_29a (by decide) (by decide)

private theorem c17_128_29a :
    PowBounds29a 2 3 272500658 171928773 D128_29a
      340282366312099748018878781913071577256 340282366312099748018878781913071579073 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c15_128_29a p16_3_29a (by decide) (by decide)

private theorem c18_128_29a :
    PowBounds29a 3 2 225644606 357638239 D128_29a
      340282366348116420723044718180028134463 340282366348116420723044718180028136848 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c16_128_29a c17_128_29a (by decide) (by decide)

private theorem c19_128_29a :
    PowBounds29a 2 3 630138897 397573379 D128_29a
      340282366884921790698579187913822107098 340282366884921790698579187913822111301 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c17_128_29a c18_128_29a (by decide) (by decide)

private theorem p19_2_29a :
    PowBounds29a 2 3 1260277794 795146758 D128_29a
      340282366848905117937595898682802533395 340282366848905117937595898682802541802 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c19_128_29a (by decide) (by decide)

private theorem p19_3_29a :
    PowBounds29a 2 3 1890416691 1192720137 D128_29a
      340282366812888445180424739738306001180 340282366812888445180424739738306013791 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p19_2_29a c19_128_29a (by decide) (by decide)

private theorem p19_6_29a :
    PowBounds29a 2 3 3780833382 2385440274 D128_29a
      340282366704838426931784044619919761784 340282366704838426931784044619919787007 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p19_3_29a (by decide) (by decide)

private theorem p19_7_29a :
    PowBounds29a 2 3 4410972279 2783013653 D128_29a
      340282366668821754189861406817480503842 340282366668821754189861406817480533269 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p19_6_29a c19_128_29a (by decide) (by decide)

private theorem p19_14_29a :
    PowBounds29a 2 3 8821944558 5566027306 D128_29a
      340282366416705045103142590143966983035 340282366416705045103142590143967041890 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p19_7_29a (by decide) (by decide)

private theorem p19_15_29a :
    PowBounds29a 2 3 9452083455 5963600685 D128_29a
      340282366380688372391716994606274793593 340282366380688372391716994606274856652 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p19_14_29a c19_128_29a (by decide) (by decide)

private theorem c20_128_29a :
    PowBounds29a 3 2 6189245291 9809721694 D128_29a
      340282366888366511742989396119864456786 340282366888366511742989396119864522231 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c18_128_29a p19_15_29a (by decide) (by decide)

private theorem c21_128_29a :
    PowBounds29a 2 3 10439860591 6586818670 D128_29a
      340282366917493742418634669276522953474 340282366917493742418634669276523023123 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c19_128_29a c20_128_29a (by decide) (by decide)

private theorem p21_2_29a :
    PowBounds29a 2 3 20879721182 13173637340 D128_29a
      340282366914049021373929602464108196000 340282366914049021373929602464108335299 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c21_128_29a (by decide) (by decide)

private theorem p21_4_29a :
    PowBounds29a 2 3 41759442364 26347274680 D128_29a
      340282366907159579284624082867768770551 340282366907159579284624082867769049150 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p21_2_29a (by decide) (by decide)

private theorem p21_8_29a :
    PowBounds29a 2 3 83518884728 52694549360 D128_29a
      340282366893380695106431499789040393453 340282366893380695106431499789040950652 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p21_4_29a (by decide) (by decide)

private theorem p21_9_29a :
    PowBounds29a 2 3 93958745319 59281368030 D128_29a
      340282366889935974061970532376429255346 340282366889935974061970532376429882195 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p21_8_29a c21_128_29a (by decide) (by decide)

private theorem c22_128_29a :
    PowBounds29a 3 2 65470613321 103768467013 D128_29a
      340282366919369001144250480401526129804 340282366919369001144250480401526822099 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c20_128_29a p21_9_29a (by decide) (by decide)

private theorem p22_2_29a :
    PowBounds29a 3 2 130941226642 207536934026 D128_29a
      340282366917799538825133592100676461212 340282366917799538825133592100677845803 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c22_128_29a (by decide) (by decide)

private theorem c23_128_29a :
    PowBounds29a 2 3 217976794617 137528045312 D128_29a
      340282366920632667056872863797697897016 340282366920632667056872863797699351257 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c21_128_29a p22_2_29a (by decide) (by decide)

private theorem p23_2_29a :
    PowBounds29a 2 3 435953589234 275056090624 D128_29a
      340282366920326870650371394969057777277 340282366920326870650371394969060685760 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c23_128_29a (by decide) (by decide)

private theorem p23_4_29a :
    PowBounds29a 2 3 871907178468 550112181248 D128_29a
      340282366919715277837369281728068120914 340282366919715277837369281728073937881 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p23_2_29a (by decide) (by decide)

private theorem p23_5_29a :
    PowBounds29a 2 3 1089883973085 687640226560 D128_29a
      340282366919409481430868637315718583796 340282366919409481430868637315725855005 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p23_4_29a c23_128_29a (by decide) (by decide)

private theorem c24_128_29a :
    PowBounds29a 3 2 753110839881 1193652440098 D128_29a
      340282366920897983176756268628534769405 340282366920897983176756268628542732910 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c22_128_29a p23_5_29a (by decide) (by decide)

private theorem p24_2_29a :
    PowBounds29a 3 2 1506221679762 2387304880196 D128_29a
      340282366920857502890137934640871465560 340282366920857502890137934640887392571 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c24_128_29a (by decide) (by decide)

private theorem p24_3_29a :
    PowBounds29a 3 2 2259332519643 3580957320294 D128_29a
      340282366920817022603519605468778299922 340282366920817022603519605468802190439 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p24_2_29a c24_128_29a (by decide) (by decide)

private theorem p24_6_29a :
    PowBounds29a 3 2 4518665039286 7161914640588 D128_29a
      340282366920695581743664646845919632240 340282366920695581743664646845967413275 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p24_3_29a (by decide) (by decide)

private theorem p24_7_29a :
    PowBounds29a 3 2 5271775879167 8355567080686 D128_29a
      340282366920655101457046336936107019422 340282366920655101457046336936162763963 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p24_6_29a c24_128_29a (by decide) (by decide)

private theorem c25_128_29a :
    PowBounds29a 2 3 8573543875303 5409303924479 D128_29a
      340282366920916029063201115611592912510 340282366920916029063201115611650111293 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c23_128_29a p24_7_29a (by decide) (by decide)

private theorem c26_128_29a :
    PowBounds29a 3 2 6162414764360 9767196315401 D128_29a
      340282366920920417576929759258909652332 340282366920920417576929759258974814621 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c24_128_29a c25_128_29a (by decide) (by decide)

private theorem c27_128_29a :
    PowBounds29a 2 3 18340740190704 11571718688839 D128_29a
      340282366920934074949645963551654237079 340282366920934074949645963551776598152 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c25_128_29a c26_128_29a (by decide) (by decide)

private theorem p27_2_29a :
    PowBounds29a 2 3 36681480381408 23143437377678 D128_29a
      340282366920929686435917319728137531966 340282366920929686435917319728382254113 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c27_128_29a (by decide) (by decide)

private theorem p27_4_29a :
    PowBounds29a 2 3 73362960762816 46286874755356 D128_29a
      340282366920920909408460032250895929532 340282366920920909408460032251385373827 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p27_2_29a (by decide) (by decide)

private theorem c28_128_29a :
    PowBounds29a 3 2 52449289519716 83130157078217 D128_29a
      340282366920937971631844334413920509128 340282366920937971631844334414475115713 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c26_128_29a p27_4_29a (by decide) (by decide)

private theorem p28_2_29a :
    PowBounds29a 3 2 104898579039432 166260314156434 D128_29a
      340282366920937479800314061396783681878 340282366920937479800314061397892895049 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c28_128_29a (by decide) (by decide)

private theorem p28_4_29a :
    PowBounds29a 3 2 209797158078864 332520628312868 D128_29a
      340282366920936496137253515364642652612 340282366920936496137253515366861078955 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p28_2_29a (by decide) (by decide)

private theorem p28_8_29a :
    PowBounds29a 3 2 419594316157728 665041256625736 D128_29a
      340282366920934528811132423308891095018 340282366920934528811132423313327947705 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p28_4_29a (by decide) (by decide)

private theorem c29_128_29a :
    PowBounds29a 2 3 683381996816440 431166034846567 D128_29a
      340282366920938009601888147664846544165 340282366920938009601888147669405757926 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c27_128_29a p28_8_29a (by decide) (by decide)

private theorem c30_128_29a :
    PowBounds29a 3 2 483615324366283 766512153894657 D128_29a
      340282366920938425493330794176232319009 340282366920938425493330794181346139356 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c28_128_29a c29_128_29a (by decide) (by decide)

private theorem p30_2_29a :
    PowBounds29a 3 2 967230648732566 1533024307789314 D128_29a
      340282366920938387523286980920700663408 340282366920938387523286980930928304103 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c30_128_29a (by decide) (by decide)

private theorem p30_4_29a :
    PowBounds29a 3 2 1934461297465132 3066048615578628 D128_29a
      340282366920938311583199354409650062746 340282366920938311583199354430105344137 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p30_2_29a (by decide) (by decide)

private theorem p30_5_29a :
    PowBounds29a 3 2 2418076621831415 3832560769473285 D128_29a
      340282366920938273613155541154131117685 340282366920938273613155541179700219424 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p30_4_29a c30_128_29a (by decide) (by decide)

private theorem p30_10_29a :
    PowBounds29a 3 2 4836153243662830 7665121538946570 D128_29a
      340282366920938083762936474876599945081 340282366920938083762936474927738148560 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p30_5_29a (by decide) (by decide)

private theorem p30_11_29a :
    PowBounds29a 3 2 5319768568029113 8431633692841227 D128_29a
      340282366920938045792892661621106421101 340282366920938045792892661677358444928 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p30_10_29a c30_128_29a (by decide) (by decide)

private theorem c31_128_29a :
    PowBounds29a 2 3 9115015689657667 5750934602875680 D128_29a
      340282366920938427272370093419211889013 340282366920938427272370093480023126602 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c29_128_29a p30_11_29a (by decide) (by decide)

private theorem c32_128_29a :
    PowBounds29a 3 2 6234549927241963 9881527843552324 D128_29a
      340282366920938461684335308127977214651 340282366920938461684335308193902272588 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c30_128_29a c31_128_29a (by decide) (by decide)

private theorem p32_2_29a :
    PowBounds29a 3 2 12469099854483926 19763055687104648 D128_29a
      340282366920938459905296008824186227147 340282366920938459905296008956036343022 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) c32_128_29a (by decide) (by decide)

private theorem p32_4_29a :
    PowBounds29a 3 2 24938199708967852 39526111374209296 D128_29a
      340282366920938456347217410216604280042 340282366920938456347217410480304511793 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p32_2_29a (by decide) (by decide)

private theorem p32_5_29a :
    PowBounds29a 3 2 31172749636209815 49407639217761620 D128_29a
      340282366920938454568178110912813320441 340282366920938454568178111242438610130 :=
  scaled_pow_succ_29a (by decide) (by decide) (by decide) p32_4_29a c32_128_29a (by decide) (by decide)

private theorem p32_10_29a :
    PowBounds29a 3 2 62345499272419630 98815278435523240 D128_29a
      340282366920938445672981614393858661952 340282366920938445672981615053109241331 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p32_5_29a (by decide) (by decide)

private theorem p32_20_29a :
    PowBounds29a 3 2 124690998544839260 197630556871046480 D128_29a
      340282366920938427882588621355950042552 340282366920938427882588622674451201311 :=
  scaled_pow_double_29a (by decide) (by decide) (by decide) p32_10_29a (by decide) (by decide)

private theorem c33_128_29a :
    PowBounds29a 2 3 206745572560704147 130441933147714940 D128_29a
      340282366920938462853156078176528835352 340282366920938462853156079555841231701 :=
  cf_propagate_from_pow_29a (by decide) (by decide) (by decide) (by decide) (by decide)
    c31_128_29a p32_20_29a (by decide) (by decide)

/-- Strict Convergent `c[28]` (`52,449,289,519,716, 83,130,157,078,217`):
    `2 ^ 83,130,157,078,217 < 3 ^ 52,449,289,519,716`. -/
theorem conv_52449289519716_83130157078217 : 2 ^ 83130157078217 < 3 ^ 52449289519716 := by
  have h := conv_strict_of_hi_29a c28_128_29a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[29]` (`431,166,034,846,567, 683,381,996,816,440`):
    `3 ^ 431,166,034,846,567 < 2 ^ 683,381,996,816,440`. -/
theorem conv_431166034846567_683381996816440 : 3 ^ 431166034846567 < 2 ^ 683381996816440 := by
  have h := conv_strict_of_hi_29a c29_128_29a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[30]` (`483,615,324,366,283, 766,512,153,894,657`):
    `2 ^ 766,512,153,894,657 < 3 ^ 483,615,324,366,283`. -/
theorem conv_483615324366283_766512153894657 : 2 ^ 766512153894657 < 3 ^ 483615324366283 := by
  have h := conv_strict_of_hi_29a c30_128_29a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[31]` (`5,750,934,602,875,680, 9,115,015,689,657,667`):
    `3 ^ 5,750,934,602,875,680 < 2 ^ 9,115,015,689,657,667`. -/
theorem conv_5750934602875680_9115015689657667 : 3 ^ 5750934602875680 < 2 ^ 9115015689657667 := by
  have h := conv_strict_of_hi_29a c31_128_29a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[32]` (`6,234,549,927,241,963, 9,881,527,843,552,324`):
    `2 ^ 9,881,527,843,552,324 < 3 ^ 6,234,549,927,241,963`. -/
theorem conv_6234549927241963_9881527843552324 : 2 ^ 9881527843552324 < 3 ^ 6234549927241963 := by
  have h := conv_strict_of_hi_29a c32_128_29a (by decide) (by decide)
  exact h

/-- Strict Convergent `c[33]` (`130,441,933,147,714,940, 206,745,572,560,704,147`):
    `3 ^ 130,441,933,147,714,940 < 2 ^ 206,745,572,560,704,147`. -/
theorem conv_130441933147714940_206745572560704147 : 3 ^ 130441933147714940 < 2 ^ 206745572560704147 := by
  have h := conv_strict_of_hi_29a c33_128_29a (by decide) (by decide)
  exact h

/-- Exact Consecutive Convergent Bracket `(c[32], c[33])` at `2.067 × 10¹⁷`-scale. -/
theorem convergent_c32_c33_bracket :
    2 ^ 9881527843552324 < 3 ^ 6234549927241963 ∧
    3 ^ 130441933147714940 < 2 ^ 206745572560704147 :=
  ⟨conv_6234549927241963_9881527843552324, conv_130441933147714940_206745572560704147⟩

private theorem pow_le_pow_exp_29a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_29a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem stern_brocot_pos_gap_29a (p q A S : Nat) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_29a (by decide) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_29a hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := pow_lt_pow_base_29a hratio hp
    exact Nat.lt_irrefl _ (Nat.lt_trans hpow2 hpow3)

/-- Global `c[32]` Convergent Cycle Slope:
    every Collatz cycle `(n, p)` obeys
    `9,881,527,843,552,324 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * evenSteps p n`. -/
theorem cycle_c32_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    9881527843552324 * oddSteps p n + 1 ≤ 6234549927241963 * evenSteps p n := by
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hratio := cycle_ratio_bound n p hn hp hcyc
  exact stern_brocot_pos_gap_29a 6234549927241963 9881527843552324 (oddSteps p n) (evenSteps p n)
    (by decide) hodd_pos conv_6234549927241963_9881527843552324 hratio

private theorem sumPopcountMul3_le_29a (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

/-- Sharpened `c[32]` Kummer Runs & Carry-Deficit Law Above `2^25`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
    * **`3,646,977,916,310,361 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * sumOnesRuns (oddSteps p n) x`**
    * **`3,646,977,916,310,361 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_runs_c32_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      3646977916310361 * oddSteps p n + 1 ≤ 6234549927241963 * sumOnesRuns (oddSteps p n) x ∧
      3646977916310361 * oddSteps p n + 1 ≤
        6234549927241963 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, _, _⟩ :=
    nontrivial_cycle_runs_c26_bound n p hn hp hcyc hnontriv
  have hslope := cycle_c32_even_odd_slope n p hn hp hcyc
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hmul := sumPopcountMul3_le_29a (oddSteps p n) x
  have hruns : 3646977916310361 * oddSteps p n + 1 ≤ 6234549927241963 * sumOnesRuns (oddSteps p n) x := by
    omega
  have hdef : 3646977916310361 * oddSteps p n + 1 ≤
      6234549927241963 * (sumPopcountSyracuse (oddSteps p n) x - sumMul3Carries (oddSteps p n) x) := by
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hruns, hdef⟩

end CollatzLean
