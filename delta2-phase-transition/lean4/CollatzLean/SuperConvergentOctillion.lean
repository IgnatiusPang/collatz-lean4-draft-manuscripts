import CollatzLean.AffineTelescoping485
import CollatzLean.SuperConvergent29T

namespace CollatzLean

/-!
# Phase 20C: `256`-Bit `2.24`-Octillion Super-Convergent CF Cascade (`m ≤ 18`)

Extends `SuperConvergent29T.lean` (`29.9T`, `m ≤ 17`, `128`-bit CF cascade) across the full
**`256`-bit rational continued-fraction cascade** `c[12]..c[51]` of `log₂(3)` up to
**`c[50] = (175,413,657,020,157,229,319,631,761, 278,024,068,491,311,595,647,009,290)`** and
**`c[51] = (347,354,084,702,895,683,704,606,156, 550,543,198,726,409,845,420,360,681)`**:

1. **`m_circuit_bootstrap_18_two_pow_145`:**
   For every nontrivial `m ≤ 18`-circuit cycle, combines `Convergent8M.lean` (`190,537 ≤ A`),
   `x_min_floor_525m_at_18_circuits` (`AffineTelescoping485.lean`, `525,000,000 ≤ x_min + 1`),
   and unimodular stage `k = 13` at `256`-bit precision to escalate to `10,781,274 ≤ A` and
   **`2 ^ 145 ≤ x_min + 1`**.
2. **`simons_de_weger_18_circuits_octillion_bound`:**
   Escalates across `c[12]..c[51]` (`a_{52} = 1`) from `2 ^ 145 ≤ x_min + 1` to prove unconditionally
   that every nontrivial Collatz cycle with `cs.length ≤ 18` satisfies:
   * **`870,121,826,425,948,596,728,844,073 ≤ totalOddCircuits cs`**
   * **`1,379,110,465,944,131,286,487,730,652 ≤ totalStepsCircuits cs`**
   * **`2,249,232,292,370,079,883,216,574,725 ≤ totalCollatzPeriodCircuits cs`** (`> 2.24` octillion!).
3. **`steiner_one_circuit_octillion_bound`:**
   Specializes to `1`-circuit cycles (`a ≥ 8.70 × 10²⁶`, `p ≥ 2.24 × 10²⁷`, and
   `∀ k ≤ 870121826425948596728844073, 2 ^ k ≤ n + 1`).
4. **`baker_implies_no_nontrivial_le_eighteen_circuits` &
   `laurent_implies_no_nontrivial_le_eighteen_circuits`:**
   Eliminates all **`1 ≤ m ≤ 18`**-circuit cycles under **both** `EffectiveBaker23` and
   `EffectiveLaurent23`.
-/

private abbrev D256 : Nat :=
  115792089237316195423570985008687907853269984665640564039457584007913129639936

private abbrev R12_256_lo : Nat := 115792506114271554168452947514808203379893143387895118654858681281235674025213
private abbrev R12_256_hi : Nat := 115792506114271554168452947514808203379893143387895118654858681281235674025214
private abbrev R13_256_lo : Nat := 115792096706774953765178128565371509855122320471846021768426890350899549707824
private abbrev R13_256_hi : Nat := 115792096706774953765178128565371509855122320471846021768426890350899549707825
private abbrev R14_256_lo : Nat := 115792095293302831736455445279294292480815848750114338463026935176811118289584
private abbrev R14_256_hi : Nat := 115792095293302831736455445279294292480815848750114338463026935176811118289641
private abbrev R15_256_lo : Nat := 115792090650788243526968626682450671496888100088015603549097455243590332164414
private abbrev R15_256_hi : Nat := 115792090650788243526968626682450671496888100088015603549097455243590332164473
private abbrev R16_256_lo : Nat := 115792089639414516163860100686414226902377102649267952229576021282972390105676
private abbrev R16_256_hi : Nat := 115792089639414516163860100686414226902377102649267952229576021282972390105970
private abbrev R17_256_lo : Nat := 115792089444493274958812339379120533780583197117503033911441612931899825552971
private abbrev R17_256_hi : Nat := 115792089444493274958812339379120533780583197117503033911441612931899825553913
private abbrev R18_256_lo : Nat := 115792089432237436279862508424580038657398560293326411372626097089790160727840
private abbrev R18_256_hi : Nat := 115792089432237436279862508424580038657398560293326411372626097089790160729077
private abbrev R19_256_lo : Nat := 115792089249572034081889671860474708930118506102186432635670506842263485002101
private abbrev R19_256_hi : Nat := 115792089249572034081889671860474708930118506102186432635670506842263485004281
private abbrev R20_256_lo : Nat := 115792089248399856251279130353663908992111650652713454100146035162501153175644
private abbrev R20_256_hi : Nat := 115792089248399856251279130353663908992111650652713454100146035162501153209582
private abbrev R21_256_lo : Nat := 115792089238488373254069325227927367844533172116752049968947172050259838671564
private abbrev R21_256_hi : Nat := 115792089238488373254069325227927367844533172116752049968947172050259838707683
private abbrev R22_256_lo : Nat := 115792089237850255776318231430832152137957149457541409261208883609468014396032
private abbrev R22_256_hi : Nat := 115792089237850255776318231430832152137957149457541409261208883609468014755042
private abbrev R23_256_lo : Nat := 115792089237420252548571409299793042465169941111550219973954037611925840233845
private abbrev R23_256_hi : Nat := 115792089237420252548571409299793042465169941111550219973954037611925840987985
private abbrev R24_256_lo : Nat := 115792089237329970151315112967253272343703692170291123487174625044474878698067
private abbrev R24_256_hi : Nat := 115792089237329970151315112967253272343703692170291123487174625044474882827778
private abbrev R25_256_lo : Nat := 115792089237323829454362472821053148319418084032622500004882070531335425292740
private abbrev R25_256_hi : Nat := 115792089237323829454362472821053148319418084032622500004882070531335454954858
private abbrev R26_256_lo : Nat := 115792089237322336120523624750039393888391897672033466617322243395330606593676
private abbrev R26_256_hi : Nat := 115792089237322336120523624750039393888391897672033466617322243395330640385506
private abbrev R27_256_lo : Nat := 115792089237317688757409833000507041875526242452451974678965046895360610499391
private abbrev R27_256_hi : Nat := 115792089237317688757409833000507041875526242452451974678965046895360673953340
private abbrev R28_256_lo : Nat := 115792089237316362785168232658574903629255473061576231775574336867127973797808
private abbrev R28_256_hi : Nat := 115792089237316362785168232658574903629255473061576231775574336867128261405435
private abbrev R29_256_lo : Nat := 115792089237316349864631851792852137435522792752771131392754308789409565243329
private abbrev R29_256_hi : Nat := 115792089237316349864631851792852137435522792752771131392754308789411929558295
private abbrev R30_256_lo : Nat := 115792089237316208344107365874393440906476639260688803060873716300533412297152
private abbrev R30_256_hi : Nat := 115792089237316208344107365874393440906476639260688803060873716300536064219746
private abbrev R31_256_lo : Nat := 115792089237316207738731662269996863103457216212879294098568685894957662777446
private abbrev R31_256_hi : Nat := 115792089237316207738731662269996863103457216212879294098568685894989198240947
private abbrev R32_256_lo : Nat := 115792089237316196028946688613084421271070096931295424643596336236556835044930
private abbrev R32_256_hi : Nat := 115792089237316196028946688613084421271070096931295424643596336236591022431026
private abbrev R33_256_lo : Nat := 115792089237316195631217590182065971689042715684679336605548364180822355888697
private abbrev R33_256_hi : Nat := 115792089237316195631217590182065971689042715684679336605548364181537639074119
private abbrev R34_256_lo : Nat := 115792089237316195613653478266328292545419105753368388507123604890865035348429
private abbrev R34_256_hi : Nat := 115792089237316195613653478266328292545419105753368388507123604892329789105370
private abbrev R35_256_lo : Nat := 115792089237316195441135096924425586968060621577895632842991663814374175898978
private abbrev R35_256_hi : Nat := 115792089237316195441135096924425586968060621577895632842991663816554212841342
private abbrev R36_256_lo : Nat := 115792089237316195438012359108951501255716259429554175792487791463231252794890
private abbrev R36_256_hi : Nat := 115792089237316195438012359108951501255716259429554175792487791486496375975472
private abbrev R37_256_lo : Nat := 115792089237316195426693722824161993565224884759127172408653571618312061458502
private abbrev R37_256_hi : Nat := 115792089237316195426693722824161993565224884759127172408653571643757221581449
private abbrev R38_256_lo : Nat := 115792089237316195425521407847055158407180966075671604278883997477338112775672
private abbrev R38_256_hi : Nat := 115792089237316195425521407847055158407180966075671604278883997602383876448043
private abbrev R39_256_lo : Nat := 115792089237316195424743299985794743011294156664152716530186281956981213623831
private abbrev R39_256_hi : Nat := 115792089237316195424743299985794743011294156664152716530186282107472137419150
private abbrev R40_256_lo : Nat := 115792089237316195424349092869948323249148916272159400172960354334203088579324
private abbrev R40_256_hi : Nat := 115792089237316195424349092869948323249148916272159400172960354609739776047015
private abbrev R41_256_lo : Nat := 115792089237316195423965192124534327615412576036808491894159117563209183208671
private abbrev R41_256_hi : Nat := 115792089237316195423965192124534327615412576036808491894159117989236794471682
private abbrev R42_256_lo : Nat := 115792089237316195423954885754101903487005017934284007721860907602909956760617
private abbrev R42_256_hi : Nat := 115792089237316195423954885754101903487005017934284007721860908304474255491320
private abbrev R43_256_lo : Nat := 115792089237316195423581291379120331981677508598099393629106094422799744501165
private abbrev R43_256_hi : Nat := 115792089237316195423581291379120331981677508598099393629106095550391654494880
private abbrev R44_256_lo : Nat := 115792089237316195423573550048102210735926013034275816483269134847400638600343
private abbrev R44_256_hi : Nat := 115792089237316195423573550048102210735926013034275816483269177269865607098502
private abbrev R45_256_lo : Nat := 115792089237316195423571031221463120451053394778537287817298119155858981163347
private abbrev R45_256_hi : Nat := 115792089237316195423571031221463120451053394778537287817298289973310765149699
private abbrev R46_256_lo : Nat := 115792089237316195423571008345465517857838456797055037652580646918226207495297
private abbrev R46_256_hi : Nat := 115792089237316195423571008345465517857838456797055037652590084300539295242817
private abbrev R47_256_lo : Nat := 115792089237316195423571007884685510446484922647118203767717196343733419222174
private abbrev R47_256_hi : Nat := 115792089237316195423571007884685510446484922647118203767726804543498290956047
private abbrev R48_256_lo : Nat := 115792089237316195423570985469467915264623518815577306892165670193677513402169
private abbrev R48_256_hi : Nat := 115792089237316195423570985469467915264623518815577306892184715775755472883563
private abbrev R49_256_lo : Nat := 115792089237316195423570985306465147290161749300215589588415889332488093260568
private abbrev R49_256_hi : Nat := 115792089237316195423570985306465147290161749300215589589358731054072979582748
private abbrev R50_256_lo : Nat := 115792089237316195423570985171690675827731754181002280923077732515148980195245
private abbrev R50_256_hi : Nat := 115792089237316195423570985171690675827731754181002280924039619818811825998820
private abbrev R51_256_lo : Nat := 115792089237316195423570985143462379315699979784853872514109218225939215925009
private abbrev R51_256_hi : Nat := 115792089237316195423570985143462379315699979784853872516013947251186948050765

private theorem pow_le_pow_left_20c {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_20c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_20c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem pow_le_cancel_left_20c {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · have hstrict := pow_lt_pow_base_20c hlt he
    omega
  · exact hle

private theorem two_pow_lt_cancel_20c {e1 e2 : Nat} (h : 2 ^ e1 < 2 ^ e2) : e1 < e2 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  · exact hlt
  · exfalso
    have hle := pow_le_pow_exp_20c (b := 2) (by decide) hge
    omega

private theorem le_div_of_mul_le_20c {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) :
    c ≤ a / b := by
  rcases Nat.lt_or_ge (a / b) c with hlt | hle
  · exfalso
    have hc1 : a / b + 1 ≤ c := hlt
    have hm1 : (a / b + 1) * b ≤ c * b := Nat.mul_le_mul_right b hc1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b] at hm1
    have hdm := Nat.div_add_mod a b
    have hmod := Nat.mod_lt a hb
    omega
  · exact hle

private theorem div_mul_add_rem_20c {a b r : Nat} (hb : 0 < b) (hr : b = r + 1) :
    a ≤ b * (a / b) + r := by
  have hdm := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb
  omega

private theorem mul_sub_ge_base_20c (M a b : Nat) (hab : a + b ≤ M) :
    M * (M - (a + b)) ≤ (M - a) * (M - b) := by
  let r := M - (a + b)
  have hM : M = r + a + b := by dsimp [r]; omega
  have hMa : M - a = r + b := by omega
  have hMb : M - b = r + a := by omega
  have hMr : M - (a + b) = r := rfl
  rw [hMa, hMb, hMr]
  calc
    M * r = (r + a + b) * r := by rw [hM]
    _ = r * r + a * r + b * r := by rw [Nat.add_mul, Nat.add_mul]
    _ ≤ r * r + a * r + b * r + a * b := Nat.le_add_right _ _
    _ = (r + b) * (r + a) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r a, Nat.mul_comm b a, ← Nat.add_assoc]

private theorem gen_bernoulli_sub_20c (M m E : Nat) (hMm : E * m ≤ M) :
    M ^ E * (M - E * m) ≤ M * (M - m) ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    have hadd : (E + 1) * m = E * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have hEm : E * m ≤ M := by omega
    have ih' := ih hEm
    have hmul := Nat.mul_le_mul_right (M - m) ih'
    have hR : M * (M - m) ^ E * (M - m) = M * (M - m) ^ (E + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hbase := mul_sub_ge_base_20c M (E * m) m (by omega)
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem stern_brocot_pos_gap_20c (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_20c (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_20c hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_20c hratio hp
    omega

private theorem cf_propagate_step
    (B1 B2 p0 q0 p1 q1 p2 q2 a D R0_lo R0_hi R1_lo R1_hi R2_lo R2_hi : Nat)
    (hD : 1 ≤ D) (hR1_lo : 1 ≤ R1_lo) (hR1_hi : 1 ≤ R1_hi)
    (hp : p0 + p1 * a = p2) (hq : q0 + q1 * a = q2)
    (h0_lo : B1 ^ q0 * R0_lo ≤ B2 ^ p0 * D)
    (h0_hi : B2 ^ p0 * D ≤ B1 ^ q0 * R0_hi)
    (h1_lo : B2 ^ p1 * R1_lo ≤ B1 ^ q1 * D)
    (h1_hi : B1 ^ q1 * D ≤ B2 ^ p1 * R1_hi)
    (hr_lo : R2_lo * (D * R1_hi ^ a) ≤ D * (R0_lo * D ^ a))
    (hr_hi : D * (R0_hi * D ^ a) ≤ R2_hi * (D * R1_lo ^ a)) :
    B1 ^ q2 * R2_lo ≤ B2 ^ p2 * D ∧ B2 ^ p2 * D ≤ B1 ^ q2 * R2_hi := by
  refine ⟨?_, ?_⟩
  · have h1a := pow_le_pow_left_20c (e := a) h1_hi
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h0_lo h1a
    have hL :
        (B1 ^ q0 * R0_lo) * (B1 ^ (q1 * a) * D ^ a) =
          B1 ^ q2 * (R0_lo * D ^ a) := by
      calc
        (B1 ^ q0 * R0_lo) * (B1 ^ (q1 * a) * D ^ a)
            = (B1 ^ q0 * B1 ^ (q1 * a)) * (R0_lo * D ^ a) := by
                rw [Nat.mul_assoc (B1 ^ q0), Nat.mul_left_comm R0_lo, ← Nat.mul_assoc]
        _ = B1 ^ q2 * (R0_lo * D ^ a) := by rw [← Nat.pow_add, hq]
    have hR :
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_hi ^ a) =
          B2 ^ p2 * (D * R1_hi ^ a) := by
      calc
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_hi ^ a)
            = (B2 ^ p0 * B2 ^ (p1 * a)) * (D * R1_hi ^ a) := by
                rw [Nat.mul_assoc (B2 ^ p0), Nat.mul_left_comm D, ← Nat.mul_assoc]
        _ = B2 ^ p2 * (D * R1_hi ^ a) := by rw [← Nat.pow_add, hp]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left (B1 ^ q2) hr_lo
    have hs2 := Nat.mul_le_mul_left D hprod
    have hL_tot :
        B1 ^ q2 * (R2_lo * (D * R1_hi ^ a)) =
          (B1 ^ q2 * R2_lo) * (D * R1_hi ^ a) := (Nat.mul_assoc _ _ _).symm
    have hmid :
        B1 ^ q2 * (D * (R0_lo * D ^ a)) =
          D * (B1 ^ q2 * (R0_lo * D ^ a)) := Nat.mul_left_comm _ _ _
    have hR_tot :
        D * (B2 ^ p2 * (D * R1_hi ^ a)) =
          (B2 ^ p2 * D) * (D * R1_hi ^ a) := by
      rw [Nat.mul_left_comm D (B2 ^ p2), ← Nat.mul_assoc]
    have htot := Nat.le_trans hs1 (by rw [hmid]; exact hs2)
    rw [hL_tot, hR_tot] at htot
    have hpos : 0 < D * R1_hi ^ a := Nat.mul_pos hD (one_le_pow_pos R1_hi a hR1_hi)
    exact Nat.le_of_mul_le_mul_right htot hpos
  · have h1a := pow_le_pow_left_20c (e := a) h1_lo
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h1a h0_hi
    have hL :
        (B2 ^ (p1 * a) * R1_lo ^ a) * (B2 ^ p0 * D) =
          B2 ^ p2 * (D * R1_lo ^ a) := by
      calc
        (B2 ^ (p1 * a) * R1_lo ^ a) * (B2 ^ p0 * D)
            = (B2 ^ p0 * B2 ^ (p1 * a)) * (D * R1_lo ^ a) := by
                rw [Nat.mul_comm (B2 ^ (p1 * a) * R1_lo ^ a),
                    Nat.mul_assoc (B2 ^ p0), Nat.mul_left_comm D, ← Nat.mul_assoc]
        _ = B2 ^ p2 * (D * R1_lo ^ a) := by rw [← Nat.pow_add, hp]
    have hR :
        (B1 ^ (q1 * a) * D ^ a) * (B1 ^ q0 * R0_hi) =
          B1 ^ q2 * (R0_hi * D ^ a) := by
      calc
        (B1 ^ (q1 * a) * D ^ a) * (B1 ^ q0 * R0_hi)
            = (B1 ^ q0 * B1 ^ (q1 * a)) * (R0_hi * D ^ a) := by
                rw [Nat.mul_comm (B1 ^ (q1 * a) * D ^ a),
                    Nat.mul_assoc (B1 ^ q0), Nat.mul_left_comm R0_hi, ← Nat.mul_assoc]
        _ = B1 ^ q2 * (R0_hi * D ^ a) := by rw [← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left D hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hL_tot :
        D * (B2 ^ p2 * (D * R1_lo ^ a)) =
          (B2 ^ p2 * D) * (D * R1_lo ^ a) := by
      rw [Nat.mul_left_comm D (B2 ^ p2), ← Nat.mul_assoc]
    have hmid :
        D * (B1 ^ q2 * (R0_hi * D ^ a)) =
          B1 ^ q2 * (D * (R0_hi * D ^ a)) := Nat.mul_left_comm _ _ _
    have hR_tot :
        B1 ^ q2 * (R2_hi * (D * R1_lo ^ a)) =
          (B1 ^ q2 * R2_hi) * (D * R1_lo ^ a) := (Nat.mul_assoc _ _ _).symm
    have htot := Nat.le_trans (by rw [← hmid]; exact hs1) hs2
    rw [hL_tot, hR_tot] at htot
    have hpos : 0 < D * R1_lo ^ a := Nat.mul_pos hD (one_le_pow_pos R1_lo a hR1_lo)
    exact Nat.le_of_mul_le_mul_right htot hpos

set_option exponentiation.threshold 524288 in
private theorem c12_256_lo : 2 ^ 176251 * R12_256_lo ≤ 3 ^ 111202 * D256 := by decide

set_option exponentiation.threshold 524288 in
private theorem c12_256_hi : 3 ^ 111202 * D256 ≤ 2 ^ 176251 * R12_256_hi := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_256_lo : 3 ^ 190537 * R13_256_lo ≤ 2 ^ 301994 * D256 := by decide

set_option exponentiation.threshold 524288 in
private theorem c13_256_hi : 2 ^ 301994 * D256 ≤ 3 ^ 190537 * R13_256_hi := by decide

private theorem c14_256_bounds :
    2 ^ 16785921 * R14_256_lo ≤ 3 ^ 10590737 * D256 ∧ 3 ^ 10590737 * D256 ≤ 2 ^ 16785921 * R14_256_hi :=
  cf_propagate_step 2 3 111202 176251 190537 301994 10590737 16785921 55 D256
    R12_256_lo R12_256_hi R13_256_lo R13_256_hi R14_256_lo R14_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c12_256_lo c12_256_hi c13_256_lo c13_256_hi (by decide) (by decide)
private theorem c15_256_bounds :
    3 ^ 10781274 * R15_256_lo ≤ 2 ^ 17087915 * D256 ∧ 2 ^ 17087915 * D256 ≤ 3 ^ 10781274 * R15_256_hi :=
  cf_propagate_step 3 2 301994 190537 16785921 10590737 17087915 10781274 1 D256
    R13_256_lo R13_256_hi R14_256_lo R14_256_hi R15_256_lo R15_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c13_256_lo c13_256_hi c14_256_bounds.1 c14_256_bounds.2 (by decide) (by decide)
private theorem c16_256_bounds :
    2 ^ 85137581 * R16_256_lo ≤ 3 ^ 53715833 * D256 ∧ 3 ^ 53715833 * D256 ≤ 2 ^ 85137581 * R16_256_hi :=
  cf_propagate_step 2 3 10590737 16785921 10781274 17087915 53715833 85137581 4 D256
    R14_256_lo R14_256_hi R15_256_lo R15_256_hi R16_256_lo R16_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c14_256_bounds.1 c14_256_bounds.2 c15_256_bounds.1 c15_256_bounds.2 (by decide) (by decide)
private theorem c17_256_bounds :
    3 ^ 171928773 * R17_256_lo ≤ 2 ^ 272500658 * D256 ∧ 2 ^ 272500658 * D256 ≤ 3 ^ 171928773 * R17_256_hi :=
  cf_propagate_step 3 2 17087915 10781274 85137581 53715833 272500658 171928773 3 D256
    R15_256_lo R15_256_hi R16_256_lo R16_256_hi R17_256_lo R17_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c15_256_bounds.1 c15_256_bounds.2 c16_256_bounds.1 c16_256_bounds.2 (by decide) (by decide)
private theorem c18_256_bounds :
    2 ^ 357638239 * R18_256_lo ≤ 3 ^ 225644606 * D256 ∧ 3 ^ 225644606 * D256 ≤ 2 ^ 357638239 * R18_256_hi :=
  cf_propagate_step 2 3 53715833 85137581 171928773 272500658 225644606 357638239 1 D256
    R16_256_lo R16_256_hi R17_256_lo R17_256_hi R18_256_lo R18_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c16_256_bounds.1 c16_256_bounds.2 c17_256_bounds.1 c17_256_bounds.2 (by decide) (by decide)
private theorem c19_256_bounds :
    3 ^ 397573379 * R19_256_lo ≤ 2 ^ 630138897 * D256 ∧ 2 ^ 630138897 * D256 ≤ 3 ^ 397573379 * R19_256_hi :=
  cf_propagate_step 3 2 272500658 171928773 357638239 225644606 630138897 397573379 1 D256
    R17_256_lo R17_256_hi R18_256_lo R18_256_hi R19_256_lo R19_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c17_256_bounds.1 c17_256_bounds.2 c18_256_bounds.1 c18_256_bounds.2 (by decide) (by decide)
private theorem c20_256_bounds :
    2 ^ 9809721694 * R20_256_lo ≤ 3 ^ 6189245291 * D256 ∧ 3 ^ 6189245291 * D256 ≤ 2 ^ 9809721694 * R20_256_hi :=
  cf_propagate_step 2 3 225644606 357638239 397573379 630138897 6189245291 9809721694 15 D256
    R18_256_lo R18_256_hi R19_256_lo R19_256_hi R20_256_lo R20_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c18_256_bounds.1 c18_256_bounds.2 c19_256_bounds.1 c19_256_bounds.2 (by decide) (by decide)
private theorem c21_256_bounds :
    3 ^ 6586818670 * R21_256_lo ≤ 2 ^ 10439860591 * D256 ∧ 2 ^ 10439860591 * D256 ≤ 3 ^ 6586818670 * R21_256_hi :=
  cf_propagate_step 3 2 630138897 397573379 9809721694 6189245291 10439860591 6586818670 1 D256
    R19_256_lo R19_256_hi R20_256_lo R20_256_hi R21_256_lo R21_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c19_256_bounds.1 c19_256_bounds.2 c20_256_bounds.1 c20_256_bounds.2 (by decide) (by decide)
private theorem c22_256_bounds :
    2 ^ 103768467013 * R22_256_lo ≤ 3 ^ 65470613321 * D256 ∧ 3 ^ 65470613321 * D256 ≤ 2 ^ 103768467013 * R22_256_hi :=
  cf_propagate_step 2 3 6189245291 9809721694 6586818670 10439860591 65470613321 103768467013 9 D256
    R20_256_lo R20_256_hi R21_256_lo R21_256_hi R22_256_lo R22_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c20_256_bounds.1 c20_256_bounds.2 c21_256_bounds.1 c21_256_bounds.2 (by decide) (by decide)
private theorem c23_256_bounds :
    3 ^ 137528045312 * R23_256_lo ≤ 2 ^ 217976794617 * D256 ∧ 2 ^ 217976794617 * D256 ≤ 3 ^ 137528045312 * R23_256_hi :=
  cf_propagate_step 3 2 10439860591 6586818670 103768467013 65470613321 217976794617 137528045312 2 D256
    R21_256_lo R21_256_hi R22_256_lo R22_256_hi R23_256_lo R23_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c21_256_bounds.1 c21_256_bounds.2 c22_256_bounds.1 c22_256_bounds.2 (by decide) (by decide)
private theorem c24_256_bounds :
    2 ^ 1193652440098 * R24_256_lo ≤ 3 ^ 753110839881 * D256 ∧ 3 ^ 753110839881 * D256 ≤ 2 ^ 1193652440098 * R24_256_hi :=
  cf_propagate_step 2 3 65470613321 103768467013 137528045312 217976794617 753110839881 1193652440098 5 D256
    R22_256_lo R22_256_hi R23_256_lo R23_256_hi R24_256_lo R24_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c22_256_bounds.1 c22_256_bounds.2 c23_256_bounds.1 c23_256_bounds.2 (by decide) (by decide)
private theorem c25_256_bounds :
    3 ^ 5409303924479 * R25_256_lo ≤ 2 ^ 8573543875303 * D256 ∧ 2 ^ 8573543875303 * D256 ≤ 3 ^ 5409303924479 * R25_256_hi :=
  cf_propagate_step 3 2 217976794617 137528045312 1193652440098 753110839881 8573543875303 5409303924479 7 D256
    R23_256_lo R23_256_hi R24_256_lo R24_256_hi R25_256_lo R25_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c23_256_bounds.1 c23_256_bounds.2 c24_256_bounds.1 c24_256_bounds.2 (by decide) (by decide)
private theorem c26_256_bounds :
    2 ^ 9767196315401 * R26_256_lo ≤ 3 ^ 6162414764360 * D256 ∧ 3 ^ 6162414764360 * D256 ≤ 2 ^ 9767196315401 * R26_256_hi :=
  cf_propagate_step 2 3 753110839881 1193652440098 5409303924479 8573543875303 6162414764360 9767196315401 1 D256
    R24_256_lo R24_256_hi R25_256_lo R25_256_hi R26_256_lo R26_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c24_256_bounds.1 c24_256_bounds.2 c25_256_bounds.1 c25_256_bounds.2 (by decide) (by decide)
private theorem c27_256_bounds :
    3 ^ 11571718688839 * R27_256_lo ≤ 2 ^ 18340740190704 * D256 ∧ 2 ^ 18340740190704 * D256 ≤ 3 ^ 11571718688839 * R27_256_hi :=
  cf_propagate_step 3 2 8573543875303 5409303924479 9767196315401 6162414764360 18340740190704 11571718688839 1 D256
    R25_256_lo R25_256_hi R26_256_lo R26_256_hi R27_256_lo R27_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c25_256_bounds.1 c25_256_bounds.2 c26_256_bounds.1 c26_256_bounds.2 (by decide) (by decide)
private theorem c28_256_bounds :
    2 ^ 83130157078217 * R28_256_lo ≤ 3 ^ 52449289519716 * D256 ∧ 3 ^ 52449289519716 * D256 ≤ 2 ^ 83130157078217 * R28_256_hi :=
  cf_propagate_step 2 3 6162414764360 9767196315401 11571718688839 18340740190704 52449289519716 83130157078217 4 D256
    R26_256_lo R26_256_hi R27_256_lo R27_256_hi R28_256_lo R28_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c26_256_bounds.1 c26_256_bounds.2 c27_256_bounds.1 c27_256_bounds.2 (by decide) (by decide)
private theorem c29_256_bounds :
    3 ^ 431166034846567 * R29_256_lo ≤ 2 ^ 683381996816440 * D256 ∧ 2 ^ 683381996816440 * D256 ≤ 3 ^ 431166034846567 * R29_256_hi :=
  cf_propagate_step 3 2 18340740190704 11571718688839 83130157078217 52449289519716 683381996816440 431166034846567 8 D256
    R27_256_lo R27_256_hi R28_256_lo R28_256_hi R29_256_lo R29_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c27_256_bounds.1 c27_256_bounds.2 c28_256_bounds.1 c28_256_bounds.2 (by decide) (by decide)
private theorem c30_256_bounds :
    2 ^ 766512153894657 * R30_256_lo ≤ 3 ^ 483615324366283 * D256 ∧ 3 ^ 483615324366283 * D256 ≤ 2 ^ 766512153894657 * R30_256_hi :=
  cf_propagate_step 2 3 52449289519716 83130157078217 431166034846567 683381996816440 483615324366283 766512153894657 1 D256
    R28_256_lo R28_256_hi R29_256_lo R29_256_hi R30_256_lo R30_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c28_256_bounds.1 c28_256_bounds.2 c29_256_bounds.1 c29_256_bounds.2 (by decide) (by decide)
private theorem c31_256_bounds :
    3 ^ 5750934602875680 * R31_256_lo ≤ 2 ^ 9115015689657667 * D256 ∧ 2 ^ 9115015689657667 * D256 ≤ 3 ^ 5750934602875680 * R31_256_hi :=
  cf_propagate_step 3 2 683381996816440 431166034846567 766512153894657 483615324366283 9115015689657667 5750934602875680 11 D256
    R29_256_lo R29_256_hi R30_256_lo R30_256_hi R31_256_lo R31_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c29_256_bounds.1 c29_256_bounds.2 c30_256_bounds.1 c30_256_bounds.2 (by decide) (by decide)
private theorem c32_256_bounds :
    2 ^ 9881527843552324 * R32_256_lo ≤ 3 ^ 6234549927241963 * D256 ∧ 3 ^ 6234549927241963 * D256 ≤ 2 ^ 9881527843552324 * R32_256_hi :=
  cf_propagate_step 2 3 483615324366283 766512153894657 5750934602875680 9115015689657667 6234549927241963 9881527843552324 1 D256
    R30_256_lo R30_256_hi R31_256_lo R31_256_hi R32_256_lo R32_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c30_256_bounds.1 c30_256_bounds.2 c31_256_bounds.1 c31_256_bounds.2 (by decide) (by decide)
private theorem c33_256_bounds :
    3 ^ 130441933147714940 * R33_256_lo ≤ 2 ^ 206745572560704147 * D256 ∧ 2 ^ 206745572560704147 * D256 ≤ 3 ^ 130441933147714940 * R33_256_hi :=
  cf_propagate_step 3 2 9115015689657667 5750934602875680 9881527843552324 6234549927241963 206745572560704147 130441933147714940 20 D256
    R31_256_lo R31_256_hi R32_256_lo R32_256_hi R33_256_lo R33_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c31_256_bounds.1 c31_256_bounds.2 c32_256_bounds.1 c32_256_bounds.2 (by decide) (by decide)
private theorem c34_256_bounds :
    2 ^ 423372672964960618 * R34_256_lo ≤ 3 ^ 267118416222671843 * D256 ∧ 3 ^ 267118416222671843 * D256 ≤ 2 ^ 423372672964960618 * R34_256_hi :=
  cf_propagate_step 2 3 6234549927241963 9881527843552324 130441933147714940 206745572560704147 267118416222671843 423372672964960618 2 D256
    R32_256_lo R32_256_hi R33_256_lo R33_256_hi R34_256_lo R34_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c32_256_bounds.1 c32_256_bounds.2 c33_256_bounds.1 c33_256_bounds.2 (by decide) (by decide)
private theorem c35_256_bounds :
    3 ^ 397560349370386783 * R35_256_lo ≤ 2 ^ 630118245525664765 * D256 ∧ 2 ^ 630118245525664765 * D256 ≤ 3 ^ 397560349370386783 * R35_256_hi :=
  cf_propagate_step 3 2 206745572560704147 130441933147714940 423372672964960618 267118416222671843 630118245525664765 397560349370386783 1 D256
    R33_256_lo R33_256_hi R34_256_lo R34_256_hi R35_256_lo R35_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c33_256_bounds.1 c33_256_bounds.2 c34_256_bounds.1 c34_256_bounds.2 (by decide) (by decide)
private theorem c36_256_bounds :
    2 ^ 6724555128221608268 * R36_256_lo ≤ 3 ^ 4242721909926539673 * D256 ∧ 3 ^ 4242721909926539673 * D256 ≤ 2 ^ 6724555128221608268 * R36_256_hi :=
  cf_propagate_step 2 3 267118416222671843 423372672964960618 397560349370386783 630118245525664765 4242721909926539673 6724555128221608268 10 D256
    R34_256_lo R34_256_hi R35_256_lo R35_256_hi R36_256_lo R36_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c34_256_bounds.1 c34_256_bounds.2 c35_256_bounds.1 c35_256_bounds.2 (by decide) (by decide)
private theorem c37_256_bounds :
    3 ^ 4640282259296926456 * R37_256_lo ≤ 2 ^ 7354673373747273033 * D256 ∧ 2 ^ 7354673373747273033 * D256 ≤ 3 ^ 4640282259296926456 * R37_256_hi :=
  cf_propagate_step 3 2 630118245525664765 397560349370386783 6724555128221608268 4242721909926539673 7354673373747273033 4640282259296926456 1 D256
    R35_256_lo R35_256_hi R36_256_lo R36_256_hi R37_256_lo R37_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c35_256_bounds.1 c35_256_bounds.2 c36_256_bounds.1 c36_256_bounds.2 (by decide) (by decide)
private theorem c38_256_bounds :
    2 ^ 36143248623210700400 * R38_256_lo ≤ 3 ^ 22803850947114245497 * D256 ∧ 3 ^ 22803850947114245497 * D256 ≤ 2 ^ 36143248623210700400 * R38_256_hi :=
  cf_propagate_step 2 3 4242721909926539673 6724555128221608268 4640282259296926456 7354673373747273033 22803850947114245497 36143248623210700400 4 D256
    R36_256_lo R36_256_hi R37_256_lo R37_256_hi R38_256_lo R38_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c36_256_bounds.1 c36_256_bounds.2 c37_256_bounds.1 c37_256_bounds.2 (by decide) (by decide)
private theorem c39_256_bounds :
    3 ^ 27444133206411171953 * R39_256_lo ≤ 2 ^ 43497921996957973433 * D256 ∧ 2 ^ 43497921996957973433 * D256 ≤ 3 ^ 27444133206411171953 * R39_256_hi :=
  cf_propagate_step 3 2 7354673373747273033 4640282259296926456 36143248623210700400 22803850947114245497 43497921996957973433 27444133206411171953 1 D256
    R37_256_lo R37_256_hi R38_256_lo R38_256_hi R39_256_lo R39_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c37_256_bounds.1 c37_256_bounds.2 c38_256_bounds.1 c38_256_bounds.2 (by decide) (by decide)
private theorem c40_256_bounds :
    2 ^ 79641170620168673833 * R40_256_lo ≤ 3 ^ 50247984153525417450 * D256 ∧ 3 ^ 50247984153525417450 * D256 ≤ 2 ^ 79641170620168673833 * R40_256_hi :=
  cf_propagate_step 2 3 22803850947114245497 36143248623210700400 27444133206411171953 43497921996957973433 50247984153525417450 79641170620168673833 1 D256
    R38_256_lo R38_256_hi R39_256_lo R39_256_hi R40_256_lo R40_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c38_256_bounds.1 c38_256_bounds.2 c39_256_bounds.1 c39_256_bounds.2 (by decide) (by decide)
private theorem c41_256_bounds :
    3 ^ 77692117359936589403 * R41_256_lo ≤ 2 ^ 123139092617126647266 * D256 ∧ 2 ^ 123139092617126647266 * D256 ≤ 3 ^ 77692117359936589403 * R41_256_hi :=
  cf_propagate_step 3 2 43497921996957973433 27444133206411171953 79641170620168673833 50247984153525417450 123139092617126647266 77692117359936589403 1 D256
    R39_256_lo R39_256_hi R40_256_lo R40_256_hi R41_256_lo R41_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c39_256_bounds.1 c39_256_bounds.2 c40_256_bounds.1 c40_256_bounds.2 (by decide) (by decide)
private theorem c42_256_bounds :
    2 ^ 202780263237295321099 * R42_256_lo ≤ 3 ^ 127940101513462006853 * D256 ∧ 3 ^ 127940101513462006853 * D256 ≤ 2 ^ 202780263237295321099 * R42_256_hi :=
  cf_propagate_step 2 3 50247984153525417450 79641170620168673833 77692117359936589403 123139092617126647266 127940101513462006853 202780263237295321099 1 D256
    R40_256_lo R40_256_hi R41_256_lo R41_256_hi R42_256_lo R42_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c40_256_bounds.1 c40_256_bounds.2 c41_256_bounds.1 c41_256_bounds.2 (by decide) (by decide)
private theorem c43_256_bounds :
    3 ^ 205632218873398596256 * R43_256_lo ≤ 2 ^ 325919355854421968365 * D256 ∧ 2 ^ 325919355854421968365 * D256 ≤ 3 ^ 205632218873398596256 * R43_256_hi :=
  cf_propagate_step 3 2 123139092617126647266 77692117359936589403 202780263237295321099 127940101513462006853 325919355854421968365 205632218873398596256 1 D256
    R41_256_lo R41_256_hi R42_256_lo R42_256_hi R43_256_lo R43_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c41_256_bounds.1 c41_256_bounds.2 c42_256_bounds.1 c42_256_bounds.2 (by decide) (by decide)
private theorem c44_256_bounds :
    2 ^ 12261796429850908150604 * R44_256_lo ≤ 3 ^ 7736332199829210068325 * D256 ∧ 3 ^ 7736332199829210068325 * D256 ≤ 2 ^ 12261796429850908150604 * R44_256_hi :=
  cf_propagate_step 2 3 127940101513462006853 202780263237295321099 205632218873398596256 325919355854421968365 7736332199829210068325 12261796429850908150604 37 D256
    R42_256_lo R42_256_hi R43_256_lo R43_256_hi R44_256_lo R44_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c42_256_bounds.1 c42_256_bounds.2 c43_256_bounds.1 c43_256_bounds.2 (by decide) (by decide)
private theorem c45_256_bounds :
    3 ^ 31150961018190238869556 * R45_256_lo ≤ 2 ^ 49373105075258054570781 * D256 ∧ 2 ^ 49373105075258054570781 * D256 ≤ 3 ^ 31150961018190238869556 * R45_256_hi :=
  cf_propagate_step 3 2 325919355854421968365 205632218873398596256 12261796429850908150604 7736332199829210068325 49373105075258054570781 31150961018190238869556 4 D256
    R43_256_lo R43_256_hi R44_256_lo R44_256_hi R45_256_lo R45_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c43_256_bounds.1 c43_256_bounds.2 c44_256_bounds.1 c44_256_bounds.2 (by decide) (by decide)
private theorem c46_256_bounds :
    2 ^ 2727782575569043909543559 * R46_256_lo ≤ 3 ^ 1721039188200292347893905 * D256 ∧ 3 ^ 1721039188200292347893905 * D256 ≤ 2 ^ 2727782575569043909543559 * R46_256_hi :=
  cf_propagate_step 2 3 7736332199829210068325 12261796429850908150604 31150961018190238869556 49373105075258054570781 1721039188200292347893905 2727782575569043909543559 55 D256
    R44_256_lo R44_256_hi R45_256_lo R45_256_hi R46_256_lo R46_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c44_256_bounds.1 c44_256_bounds.2 c45_256_bounds.1 c45_256_bounds.2 (by decide) (by decide)
private theorem c47_256_bounds :
    3 ^ 1752190149218482586763461 * R47_256_lo ≤ 2 ^ 2777155680644301964114340 * D256 ∧ 2 ^ 2777155680644301964114340 * D256 ≤ 3 ^ 1752190149218482586763461 * R47_256_hi :=
  cf_propagate_step 3 2 49373105075258054570781 31150961018190238869556 2727782575569043909543559 1721039188200292347893905 2777155680644301964114340 1752190149218482586763461 1 D256
    R45_256_lo R45_256_hi R46_256_lo R46_256_hi R47_256_lo R47_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c45_256_bounds.1 c45_256_bounds.2 c46_256_bounds.1 c46_256_bounds.2 (by decide) (by decide)
private theorem c48_256_bounds :
    2 ^ 5504938256213345873657899 * R48_256_lo ≤ 3 ^ 3473229337418774934657366 * D256 ∧ 3 ^ 3473229337418774934657366 * D256 ≤ 2 ^ 5504938256213345873657899 * R48_256_hi :=
  cf_propagate_step 2 3 1721039188200292347893905 2727782575569043909543559 1752190149218482586763461 2777155680644301964114340 3473229337418774934657366 5504938256213345873657899 1 D256
    R46_256_lo R46_256_hi R47_256_lo R47_256_hi R48_256_lo R48_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c46_256_bounds.1 c46_256_bounds.2 c47_256_bounds.1 c47_256_bounds.2 (by decide) (by decide)
private theorem c49_256_bounds :
    3 ^ 171940427682738454384974395 * R49_256_lo ≤ 2 ^ 272519130235098249773351391 * D256 ∧ 2 ^ 272519130235098249773351391 * D256 ≤ 3 ^ 171940427682738454384974395 * R49_256_hi :=
  cf_propagate_step 3 2 2777155680644301964114340 1752190149218482586763461 5504938256213345873657899 3473229337418774934657366 272519130235098249773351391 171940427682738454384974395 49 D256
    R47_256_lo R47_256_hi R48_256_lo R48_256_hi R49_256_lo R49_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c47_256_bounds.1 c47_256_bounds.2 c48_256_bounds.1 c48_256_bounds.2 (by decide) (by decide)
private theorem c50_256_bounds :
    2 ^ 278024068491311595647009290 * R50_256_lo ≤ 3 ^ 175413657020157229319631761 * D256 ∧ 3 ^ 175413657020157229319631761 * D256 ≤ 2 ^ 278024068491311595647009290 * R50_256_hi :=
  cf_propagate_step 2 3 3473229337418774934657366 5504938256213345873657899 171940427682738454384974395 272519130235098249773351391 175413657020157229319631761 278024068491311595647009290 1 D256
    R48_256_lo R48_256_hi R49_256_lo R49_256_hi R50_256_lo R50_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c48_256_bounds.1 c48_256_bounds.2 c49_256_bounds.1 c49_256_bounds.2 (by decide) (by decide)
private theorem c51_256_bounds :
    3 ^ 347354084702895683704606156 * R51_256_lo ≤ 2 ^ 550543198726409845420360681 * D256 ∧ 2 ^ 550543198726409845420360681 * D256 ≤ 3 ^ 347354084702895683704606156 * R51_256_hi :=
  cf_propagate_step 3 2 272519130235098249773351391 171940427682738454384974395 278024068491311595647009290 175413657020157229319631761 550543198726409845420360681 347354084702895683704606156 1 D256
    R49_256_lo R49_256_hi R50_256_lo R50_256_hi R51_256_lo R51_256_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c49_256_bounds.1 c49_256_bounds.2 c50_256_bounds.1 c50_256_bounds.2 (by decide) (by decide)

private theorem conv_strict_of_scaled {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident (pL qL pU qU A S u v : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hv : v = qU * A - pU * S)
    (hgap_lo : qL * A ≤ pL * S) (hgap_hi : pU * S ≤ qU * A) :
    A = pU * u + pL * v ∧ S = qU * u + qL * v := by
  have hu_mul : pU * u = pU * (pL * S) - pU * (qL * A) := by rw [hu, Nat.mul_sub]
  have hv_mul : pL * v = pL * (qU * A) - pL * (pU * S) := by rw [hv, Nat.mul_sub]
  have hAS1 : pU * (qL * A) ≤ pU * (pL * S) := Nat.mul_le_mul_left pU hgap_lo
  have hAS2 : pL * (pU * S) ≤ pL * (qU * A) := Nat.mul_le_mul_left pL hgap_hi
  have hS_eq_t : pU * (pL * S) = pL * (pU * S) := Nat.mul_left_comm _ _ _
  have hA_big : pL * (qU * A) = pU * (qL * A) + A := by
    rw [← Nat.mul_assoc, hdet, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have huS : qU * u = qU * (pL * S) - qU * (qL * A) := by rw [hu, Nat.mul_sub]
  have hvS : qL * v = qL * (qU * A) - qL * (pU * S) := by rw [hv, Nat.mul_sub]
  have hSA1 : qU * (qL * A) ≤ qU * (pL * S) := Nat.mul_le_mul_left qU hgap_lo
  have hSA2 : qL * (pU * S) ≤ qL * (qU * A) := Nat.mul_le_mul_left qL hgap_hi
  have hA_eq_t : qU * (qL * A) = qL * (qU * A) := Nat.mul_left_comm _ _ _
  have hS_big : qU * (pL * S) = qL * (pU * S) + S := by
    rw [← Nat.mul_assoc, Nat.mul_comm qU pL, hdet]
    rw [Nat.mul_comm pU qL, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · clear hu hv hdet hgap_lo hgap_hi huS hvS hSA1 hSA2 hA_eq_t hS_big
    omega
  · clear hu hv hdet hgap_lo hgap_hi hu_mul hv_mul hAS1 hAS2 hS_eq_t hA_big
    omega

private theorem unimodular_ray_ident (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance
    (pL qL pU qU a_next D L_lo U_lo U_hi M m A S : Nat)
    (hA : 1 ≤ A) (hpU : 1 ≤ pU) (hD : 1 ≤ D)
    (hL_gt : D < L_lo) (hU_gt : D < U_lo)
    (hdet : pL * qU = pU * qL + 1)
    (hratio : 3 ^ A < 2 ^ S)
    (hlin : 2 ^ S * (M - m) ≤ 3 ^ A * M)
    (hL_lo : 2 ^ qL * L_lo ≤ 3 ^ pL * D)
    (hU_lo : 3 ^ pU * U_lo ≤ 2 ^ qU * D)
    (hU_hi : 2 ^ qU * D ≤ 3 ^ pU * U_hi)
    (hOv : 2 * pU * m < M)
    (hRay : U_lo * m < (U_lo - D) * M)
    (hMult : U_hi ^ a_next * D < D ^ a_next * L_lo) :
    (a_next + 1) * pU + pL ≤ A ∧ (a_next + 1) * qU + qL ≤ S := by
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_20c pL qL A S hA hL_strict hratio
  have hU_hi_gt : D ≤ U_hi := by
    have hprod_le : 3 ^ pU * U_lo ≤ 3 ^ pU * U_hi := Nat.le_trans hU_lo hU_hi
    have hlo_hi : U_lo ≤ U_hi := Nat.le_of_mul_le_mul_left hprod_le (one_le_pow_pos 3 pU (by decide))
    omega
  have hm_lt_M : pU * m ≤ M := by
    have : pU * m ≤ 2 * pU * m := by
      rw [Nat.mul_assoc 2 pU m]
      exact Nat.le_mul_of_pos_left (pU * m) (by decide)
    omega
  rcases Nat.lt_or_ge (qU * A) (pU * S) with hOv_case | hNonOv
  · exfalso
    have hexp_ov : qU * A + 1 ≤ pU * S := hOv_case
    have h2pow_gt : 2 * 3 ^ (pU * A) < 2 ^ (pU * S) := by
      have hU_A := pow_lt_pow_base_20c hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_20c (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_20c (e := pU) hlin
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S pU,
        ← Nat.pow_mul, Nat.mul_comm A pU] at hpowM
    have h2M_pos : 0 < M - pU * m := by
      have h2pm : pU * m ≤ 2 * pU * m := by
        rw [Nat.mul_assoc 2 pU m]
        exact Nat.le_mul_of_pos_left (pU * m) (by decide)
      omega
    have hlt_powM : 2 * 3 ^ (pU * A) * (M - m) ^ pU < 2 ^ (pU * S) * (M - m) ^ pU := by
      have hpos_m : 0 < (M - m) ^ pU := by
        have hm1 : 1 ≤ M - m := by
          have h1 : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
          omega
        exact one_le_pow_pos (M - m) pU hm1
      exact Nat.mul_lt_mul_of_pos_right h2pow_gt hpos_m
    have hcomb := Nat.lt_of_lt_of_le hlt_powM hpowM
    have hbern := gen_bernoulli_sub_20c M m pU hm_lt_M
    have hL_b : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) ≤
        M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
      have hm := Nat.mul_le_mul_left (2 * 3 ^ (pU * A)) hbern
      have hL1 : (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU) =
          (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
        calc
          (2 * (M - pU * m)) * (3 ^ (pU * A) * M ^ pU)
              = 2 * ((M - pU * m) * (3 ^ (pU * A) * M ^ pU)) := Nat.mul_assoc _ _ _
          _ = 2 * (3 ^ (pU * A) * ((M - pU * m) * M ^ pU)) := by
                rw [Nat.mul_left_comm (M - pU * m)]
          _ = (2 * 3 ^ (pU * A)) * (M ^ pU * (M - pU * m)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (M - pU * m) (M ^ pU)]
      have hR1 : (2 * 3 ^ (pU * A)) * (M * (M - m) ^ pU) =
          M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) := by
        rw [Nat.mul_left_comm (2 * 3 ^ (pU * A)) M ((M - m) ^ pU)]
      rw [← hL1, hR1] at hm
      exact hm
    have hR_b : M * (2 * 3 ^ (pU * A) * (M - m) ^ pU) < M * (3 ^ (pU * A) * M ^ pU) :=
      Nat.mul_lt_mul_of_pos_left hcomb (by omega)
    have htot := Nat.lt_of_le_of_lt hL_b hR_b
    have hpos_AM : 0 < 3 ^ (pU * A) * M ^ pU :=
      Nat.mul_pos (one_le_pow_pos 3 _ (by decide)) (one_le_pow_pos M pU (by omega))
    have hfin := Nat.lt_of_mul_lt_mul_right htot
    have hOv' : 2 * (pU * m) < M := by rwa [← Nat.mul_assoc]
    omega
  · rcases Nat.eq_or_lt_of_le hNonOv with hRay_eq | hInt
    · exfalso
      let u := pL * S - qL * A
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      obtain ⟨hA_u, hS_u⟩ := unimodular_ray_ident pL qL pU qU A S u hdet rfl (by omega) hRay_eq
      rw [hA_u, hS_u] at hlin
      have hU_u := pow_le_pow_left_20c (e := u) hU_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
      have hm1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) ≤ U_lo ^ u * (3 ^ (pU * u) * M) :=
        Nat.mul_le_mul_left (U_lo ^ u) hlin
      have hm2 : (3 ^ (pU * u) * U_lo ^ u) * M ≤ (2 ^ (qU * u) * D ^ u) * M :=
        Nat.mul_le_mul_right M hU_u
      have hL1 : U_lo ^ u * (2 ^ (qU * u) * (M - m)) = 2 ^ (qU * u) * (U_lo ^ u * (M - m)) :=
        Nat.mul_left_comm _ _ _
      have hM1 : U_lo ^ u * (3 ^ (pU * u) * M) = (3 ^ (pU * u) * U_lo ^ u) * M := by
        rw [Nat.mul_left_comm (U_lo ^ u), ← Nat.mul_assoc]
      have hR1 : (2 ^ (qU * u) * D ^ u) * M = 2 ^ (qU * u) * (D ^ u * M) := Nat.mul_assoc _ _ _
      rw [hL1, hM1] at hm1
      rw [hR1] at hm2
      have h2_le := Nat.le_trans hm1 hm2
      have hcancel2 := Nat.le_of_mul_le_mul_left h2_le (one_le_pow_pos 2 _ (by decide))
      have hu_split : u = (u - 1) + 1 := by omega
      have hpowD : D ^ (u - 1) ≤ U_lo ^ (u - 1) := pow_le_pow_left_20c (by omega)
      have hU_exp : U_lo ^ u = U_lo * U_lo ^ (u - 1) := by
        calc
          U_lo ^ u = U_lo ^ ((u - 1) + 1) := by rw [← hu_split]
          _ = U_lo * U_lo ^ (u - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hD_exp : D ^ u = D * D ^ (u - 1) := by
        calc
          D ^ u = D ^ ((u - 1) + 1) := by rw [← hu_split]
          _ = D * D ^ (u - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hU_exp, hD_exp] at hcancel2
      have hl_sub : (U_lo * (M - m)) * D ^ (u - 1) ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) := by
        calc
          (U_lo * (M - m)) * D ^ (u - 1)
              = (U_lo * D ^ (u - 1)) * (M - m) := Nat.mul_right_comm U_lo (M - m) (D ^ (u - 1))
          _ ≤ (U_lo * U_lo ^ (u - 1)) * (M - m) :=
                Nat.mul_le_mul_right (M - m) (Nat.mul_le_mul_left U_lo hpowD)
      have hr_sub : (D * D ^ (u - 1)) * M = (D * M) * D ^ (u - 1) := Nat.mul_right_comm D _ M
      rw [hr_sub] at hcancel2
      have hfin_u := Nat.le_of_mul_le_mul_right (Nat.le_trans hl_sub hcancel2) (one_le_pow_pos D (u - 1) hD)
      have hm_le_M : m ≤ M := by
        have : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
        omega
      have hsub1 : (U_lo - D) * M = U_lo * M - D * M := Nat.sub_mul U_lo D M
      have hsub2 : U_lo * (M - m) = U_lo * M - U_lo * m := Nat.mul_sub U_lo M m
      rw [hsub1] at hRay
      rw [hsub2] at hfin_u
      omega
    · let u := pL * S - qL * A
      let v := qU * A - pU * S
      have hu_pos : 1 ≤ u := by dsimp [u]; omega
      have hv_pos : 1 ≤ v := by dsimp [v]; omega
      obtain ⟨hA_uv, hS_uv⟩ :=
        stage_unimodular_ident pL qL pU qU A S u v hdet rfl rfl (by omega) (by omega)
      have huv : a_next * v + 1 ≤ u := by
        rcases Nat.lt_or_ge (a_next * v) u with hgt | hle
        · exact hgt
        · exfalso
          have hL_v := pow_le_pow_left_20c (e := v) hL_lo
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
          have hU_u := pow_le_pow_left_20c (e := u) hU_hi
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
          have hprod := Nat.mul_le_mul hU_u hL_v
          have hL_id :
              (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v) =
                2 ^ S * (D ^ u * L_lo ^ v) := by
            calc
              (2 ^ (qU * u) * D ^ u) * (2 ^ (qL * v) * L_lo ^ v)
                  = (2 ^ (qU * u) * 2 ^ (qL * v)) * (D ^ u * L_lo ^ v) := by
                      rw [Nat.mul_assoc (2 ^ (qU * u)), Nat.mul_left_comm (D ^ u), ← Nat.mul_assoc]
              _ = 2 ^ S * (D ^ u * L_lo ^ v) := by rw [← Nat.pow_add, ← hS_uv]
          have hR_id :
              (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v) =
                3 ^ A * (U_hi ^ u * D ^ v) := by
            calc
              (3 ^ (pU * u) * U_hi ^ u) * (3 ^ (pL * v) * D ^ v)
                  = (3 ^ (pU * u) * 3 ^ (pL * v)) * (U_hi ^ u * D ^ v) := by
                      rw [Nat.mul_assoc (3 ^ (pU * u)), Nat.mul_left_comm (U_hi ^ u), ← Nat.mul_assoc]
              _ = 3 ^ A * (U_hi ^ u * D ^ v) := by rw [← Nat.pow_add, ← hA_uv]
          rw [hL_id, hR_id] at hprod
          have hL_pos : 0 < D ^ u * L_lo ^ v :=
            Nat.mul_pos (one_le_pow_pos D u hD) (one_le_pow_pos L_lo v (by omega))
          have hlt3 := Nat.mul_lt_mul_of_pos_right hratio hL_pos
          have hltA := Nat.lt_of_lt_of_le hlt3 hprod
          have hcancelA := Nat.lt_of_mul_lt_mul_left hltA
          have hMult_v := pow_lt_pow_base_20c hMult hv_pos
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
          have hsp : a_next * v = u + (a_next * v - u) := by omega
          have hpow_hi := pow_le_pow_left_20c (e := a_next * v - u) hU_hi_gt
          have hmul_c :
              (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) <
                (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) :=
            Nat.mul_lt_mul_of_pos_right hcancelA (one_le_pow_pos D _ hD)
          have hL_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) = D ^ (a_next * v) * L_lo ^ v := by
            calc
              (D ^ u * L_lo ^ v) * D ^ (a_next * v - u)
                  = (D ^ u * D ^ (a_next * v - u)) * L_lo ^ v := by
                      rw [Nat.mul_right_comm (D ^ u) (L_lo ^ v)]
              _ = D ^ (a_next * v) * L_lo ^ v := by rw [← Nat.pow_add, ← hsp]
          have hR_c : (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) ≤ U_hi ^ (a_next * v) * D ^ v := by
            calc
              (U_hi ^ u * D ^ v) * D ^ (a_next * v - u)
                  = (U_hi ^ u * D ^ (a_next * v - u)) * D ^ v := by
                      rw [Nat.mul_right_comm (U_hi ^ u) (D ^ v)]
              _ ≤ (U_hi ^ u * U_hi ^ (a_next * v - u)) * D ^ v :=
                    Nat.mul_le_mul_right (D ^ v) (Nat.mul_le_mul_left (U_hi ^ u) hpow_hi)
              _ = U_hi ^ (a_next * v) * D ^ v := by rw [← Nat.pow_add, ← hsp]
          rw [hL_c] at hmul_c
          have hcontra := Nat.lt_of_lt_of_le hmul_c hR_c
          exact Nat.lt_irrefl _ (Nat.lt_trans hcontra hMult_v)
      have hu_ge : a_next + 1 ≤ u := by
        have h1 : a_next ≤ a_next * v := Nat.le_mul_of_pos_right a_next hv_pos
        omega
      have hmA1 : (a_next + 1) * pU ≤ pU * u := by
        rw [Nat.mul_comm pU u]
        exact Nat.mul_le_mul_right pU hu_ge
      have hmA2 : pL ≤ pL * v := Nat.le_mul_of_pos_right pL hv_pos
      have hmS1 : (a_next + 1) * qU ≤ qU * u := by
        rw [Nat.mul_comm qU u]
        exact Nat.mul_le_mul_right qU hu_ge
      have hmS2 : qL ≤ qL * v := Nat.le_mul_of_pos_right qL hv_pos
      refine ⟨?_, ?_⟩
      · clear hu_pos hv_pos huv hu_ge hmS1 hmS2 hS_uv hdet hratio hlin hL_lo hU_lo hU_hi hOv hRay hMult
        omega
      · clear hu_pos hv_pos huv hu_ge hmA1 hmA2 hA_uv hdet hratio hlin hL_lo hU_lo hU_hi hOv hRay hMult
        omega

private theorem allOddSteps_collatz_eq_20c (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨hxodd, hr'⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
      unfold collatzStep
      have hev : (3 * x + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
    have hs : shortcutStep x = (3 * x + 1) / 2 := by
      unfold shortcutStep
      split <;> omega
    have h2s : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hs]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2s]
    exact iha (shortcutStep x) hr'

private theorem allEvenSteps_collatz_eq_20c (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => rfl
  | succ b ihb =>
    obtain ⟨hyev, hf'⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hs : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have h1s : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hs]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, iterShortcut_add, h1s]
    exact ihb (shortcutStep y) hf'

private theorem totalCollatzPeriod_eq_odd_add_steps_20c (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_20c :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  intro cs
  induction cs with
  | nil => intro x _; rfl
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := allOddSteps_collatz_eq_20c a x hodd
    have hf := allEvenSteps_collatz_eq_20c b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_20c (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem linear_squeeze_lift_M_20c (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
    (hM0 : M0 ≤ M_x) (_hm : m ≤ M0)
    (hlin : 2 ^ S * (M_x - m) ≤ 3 ^ A * M_x) :
    2 ^ S * (M0 - m) ≤ 3 ^ A * M0 := by
  have hM_mul : (M0 - m) * M_x ≤ M0 * (M_x - m) := by
    have hm_le : m * M0 ≤ m * M_x := Nat.mul_le_mul_left m hM0
    have hL : (M0 - m) * M_x = M0 * M_x - m * M_x := Nat.sub_mul M0 m M_x
    have hR : M0 * (M_x - m) = M0 * M_x - M0 * m := Nat.mul_sub M0 M_x m
    rw [Nat.mul_comm M0 m] at hR
    rw [hL, hR]
    omega
  have h1 : (2 ^ S * (M0 - m)) * M_x ≤ (2 ^ S * (M_x - m)) * M0 := by
    calc
      (2 ^ S * (M0 - m)) * M_x = 2 ^ S * ((M0 - m) * M_x) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ S * (M0 * (M_x - m)) := Nat.mul_le_mul_left _ hM_mul
      _ = (2 ^ S * (M_x - m)) * M0 := by
            rw [← Nat.mul_assoc, Nat.mul_right_comm (2 ^ S) M0 (M_x - m)]
  have h2 : (2 ^ S * (M_x - m)) * M0 ≤ (3 ^ A * M0) * M_x := by
    calc
      (2 ^ S * (M_x - m)) * M0 ≤ (3 ^ A * M_x) * M0 := Nat.mul_le_mul_right M0 hlin
      _ = (3 ^ A * M0) * M_x := by rw [Nat.mul_assoc, Nat.mul_comm M_x M0, ← Nat.mul_assoc]
  have hcomb := Nat.le_trans h1 h2
  have hpos : 0 < M_x := Nat.lt_of_lt_of_le hM0_pos hM0
  exact Nat.le_of_mul_le_mul_right hcomb hpos

private theorem stage13_ov_ok_20c : 2 * 190537 * 18 < 525000000 := by decide
private theorem stage13_ray_ok_20c : R13_256_lo * 18 < (R13_256_lo - D256) * 525000000 := by decide
private theorem stage13_mult_ok_20c : R13_256_hi ^ 55 * D256 < D256 ^ 55 * R12_256_lo := by decide

private theorem stage51_ov_ok_20c :
    2 * 347354084702895683704606156 * 18 < 2 ^ 145 := by decide
private theorem stage51_ray_ok_20c :
    R51_256_lo * 18 < (R51_256_lo - D256) * 2 ^ 145 := by decide
private theorem stage51_mult_ok_20c :
    R51_256_hi ^ 1 * D256 < D256 ^ 1 * R50_256_lo := by decide

/-- Telescoping `2^145` Bootstrap for `m ≤ 18`-Circuit Cycles:
    combining `Convergent8M.lean` (`190,537 ≤ A`), `x_min_floor_525m_at_18_circuits`
    (`525,000,000 ≤ x_min + 1` via `(485/306)` telescoping), and unimodular stage `k = 13`
    at `256`-bit precision forces **`10,781,274 ≤ totalOddCircuits cs`** and
    **`2 ^ 145 ≤ x_min + 1`**. -/
theorem m_circuit_bootstrap_18_two_pow_145 (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    10781274 ≤ totalOddCircuits cs ∧
    2 ^ 145 ≤ x_min + 1 ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 145 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 145 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_20c cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_20c cs x_min hne hv
  have hx_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  obtain ⟨hA_190k, _, _⟩ :=
    simons_de_weger_30_circuits_492k_bound cs x_min hne
      (Nat.le_trans hm18 (by decide : 18 ≤ 30)) hx_pos hv hcyc hnontriv
  have hx_525m : 525000000 ≤ x_min + 1 :=
    x_min_floor_525m_at_18_circuits cs x_min hne hm18 hv hA_190k
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos
      (Nat.le_trans hm18 (Nat.le_trans (by decide : 18 ≤ 8388609) hx_8m)) hx_pos
      hge hv hcyc hnontriv
  let A := totalOddCircuits cs
  let S := totalStepsCircuits cs
  have hA_pos : 1 ≤ A := Nat.le_trans (by decide : 1 ≤ 190537) hA_190k
  have hm_525m : cs.length ≤ 525000000 := Nat.le_trans hm18 (by decide : 18 ≤ 525000000)
  have hlin_525m : 2 ^ S * (525000000 - cs.length) ≤ 3 ^ A * 525000000 :=
    linear_squeeze_lift_M_20c A S (x_min + 1) 525000000 cs.length (by decide) hx_525m hm_525m hlin_x
  have hlin_525m_18 : 2 ^ S * (525000000 - 18) ≤ 3 ^ A * 525000000 := by
    have hm : 525000000 - 18 ≤ 525000000 - cs.length := Nat.sub_le_sub_left hm18 525000000
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ S) hm) hlin_525m
  obtain ⟨hA_10m, _⟩ :=
    cf_unimodular_advance 111202 176251 190537 301994 55 D256
      R12_256_lo R13_256_lo R13_256_hi 525000000 18 A S
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin_525m_18 c12_256_lo c13_256_lo c13_256_hi
      stage13_ov_ok_20c stage13_ray_ok_20c stage13_mult_ok_20c
  have hA_10m' : 10781274 ≤ A :=
    Nat.le_trans (by decide : 10781274 ≤ (55 + 1) * 190537 + 111202) hA_10m
  have hx_145 : 2 ^ 145 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_18 cs x_min hne hm_pos hm18 hv).2
    have hdiv : 145 ≤ A / 6810 :=
      le_div_of_mul_le_20c (by decide) (Nat.le_trans (by decide : 145 * 6810 ≤ 10781274) hA_10m')
    exact Nat.le_trans (pow_le_pow_exp_20c (by decide) hdiv) hfl
  have hm_145 : cs.length ≤ 2 ^ 145 := Nat.le_trans hm18 (by decide : 18 ≤ 2 ^ 145)
  have hlin_145 : 2 ^ S * (2 ^ 145 - cs.length) ≤ 3 ^ A * 2 ^ 145 :=
    linear_squeeze_lift_M_20c A S (x_min + 1) (2 ^ 145) cs.length (by decide) hx_145 hm_145 hlin_x
  exact ⟨hA_10m', hx_145, hratio, hlin_145⟩

/-- Super-Astronomical `2.249`-Octillion Period Theorem (`m ≤ 18` Circuits):
    combining `m_circuit_bootstrap_18_two_pow_145` (`2^145 ≤ x_min + 1`) with the `256`-bit CF
    cascade `c50 = (175413657020157229319631761, 278024068491311595647009290)` &
    `c51 = (347354084702895683704606156, 550543198726409845420360681)` and unimodular advance
    `a_52 = 1`, every nontrivial cycle with `cs.length ≤ 18` satisfies:
    * **`870,121,826,425,948,596,728,844,073 ≤ totalOddCircuits cs`**
    * **`1,379,110,465,944,131,286,487,730,652 ≤ totalStepsCircuits cs`**
    * **`2,249,232,292,370,079,883,216,574,725 ≤ totalCollatzPeriodCircuits cs`** (`> 2.249` octillion!). -/
theorem simons_de_weger_18_circuits_octillion_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    870121826425948596728844073 ≤ totalOddCircuits cs ∧
    1379110465944131286487730652 ≤ totalStepsCircuits cs ∧
    2249232292370079883216574725 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm18' : cs'.length ≤ 18 := by omega
  obtain ⟨hA_10m, _, hratio, hlin145⟩ :=
    m_circuit_bootstrap_18_two_pow_145 cs' x_min hne' hm18' hx_min_pos hge' hv' hcyc' hx_min_nontriv
  rw [hodd'] at hA_10m
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin145
  have hA_pos : 1 ≤ totalOddCircuits cs := Nat.le_trans (by decide : 1 ≤ 10781274) hA_10m
  have hlin145_18 :
      2 ^ totalStepsCircuits cs * (2 ^ 145 - 18) ≤ 3 ^ totalOddCircuits cs * 2 ^ 145 := by
    have hm : 2 ^ 145 - 18 ≤ 2 ^ 145 - cs.length := Nat.sub_le_sub_left hm18 (2 ^ 145)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm) hlin145
  obtain ⟨hA_oct, hS_oct⟩ :=
    cf_unimodular_advance
      175413657020157229319631761 278024068491311595647009290
      347354084702895683704606156 550543198726409845420360681 1 D256
      R50_256_lo R51_256_lo R51_256_hi (2 ^ 145) 18 (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin145_18 c50_256_bounds.1 c51_256_bounds.1 c51_256_bounds.2
      stage51_ov_ok_20c stage51_ray_ok_20c stage51_mult_ok_20c
  have hA_lo : 870121826425948596728844073 ≤ totalOddCircuits cs :=
    Nat.le_trans
      (by decide : 870121826425948596728844073 ≤ (1 + 1) * 347354084702895683704606156 + 175413657020157229319631761)
      hA_oct
  have hS_lo : 1379110465944131286487730652 ≤ totalStepsCircuits cs :=
    Nat.le_trans
      (by decide : 1379110465944131286487730652 ≤ (1 + 1) * 550543198726409845420360681 + 278024068491311595647009290)
      hS_oct
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_20c cs
  have hP_lo : 2249232292370079883216574725 ≤ totalCollatzPeriodCircuits cs := by
    rw [hp_eq]
    exact Nat.le_trans
      (by decide : 2249232292370079883216574725 ≤ 870121826425948596728844073 + 1379110465944131286487730652)
      (Nat.add_le_add hA_lo hS_lo)
  exact ⟨hA_lo, hS_lo, hP_lo⟩

/-- Super-Astronomical `1`-Circuit Lower Bound (`p ≥ 2.249` Octillion):
    every nontrivial `1`-circuit cycle `(a, b)` at minimum element `n` satisfies
    **`870,121,826,425,948,596,728,844,073 ≤ a`**, **`1,379,110,465,944,131,286,487,730,652 ≤ a + b`**,
    **`2,249,232,292,370,079,883,216,574,725 ≤ 2 * a + b`**, **`2 ^ a ≤ n + 1`**, and
    **`∀ k ≤ 870,121,826,425,948,596,728,844,073, 2 ^ k ≤ n + 1`**. -/
theorem steiner_one_circuit_octillion_bound (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    870121826425948596728844073 ≤ a ∧ 1379110465944131286487730652 ≤ a + b ∧
    2249232292370079883216574725 ≤ 2 * a + b ∧ 2 ^ a ≤ n + 1 ∧
    (∀ k, k ≤ 870121826425948596728844073 → 2 ^ k ≤ n + 1) := by
  have hv : ValidCircuits [(a, b)] n := ⟨ha, hb, hodd, heven, trivial⟩
  have hsc : iterShortcut (totalStepsCircuits [(a, b)]) n = n := by
    simp only [totalStepsCircuits, Nat.add_zero]
    exact hcyc
  have hsdw := simons_de_weger_18_circuits_octillion_bound [(a, b)] n
    (List.cons_ne_nil (a, b) []) (by simp) hn hv hsc hnontriv
  change 870121826425948596728844073 ≤ a + 0 ∧
      1379110465944131286487730652 ≤ (a + b) + 0 ∧
      2249232292370079883216574725 ≤ (2 * a + b) + 0 at hsdw
  have hmin : 2 ^ a ≤ n + 1 := by
    have hdiv := circuit_local_min_divisibility a n hodd
    have hpos := one_le_pow_pos 2 a (by omega)
    omega
  have ha_lo : 870121826425948596728844073 ≤ a := by omega
  have hab_lo : 1379110465944131286487730652 ≤ a + b := by omega
  have hp_lo : 2249232292370079883216574725 ≤ 2 * a + b := by omega
  refine ⟨ha_lo, hab_lo, hp_lo, hmin, ?_⟩
  intro k hk
  have hk_a : k ≤ a := Nat.le_trans hk ha_lo
  exact Nat.le_trans (pow_le_pow_exp_20c (by decide : 1 ≤ 2) hk_a) hmin

set_option exponentiation.threshold 2048 in
private theorem baker18_base_250 : 19 * (6810 * 250 + 6809) ^ 10 < 2 ^ 250 := by decide

private theorem baker18_step_ratio : 251 ^ 10 < 2 * 250 ^ 10 := by decide

private theorem laurent18_base_29 : 6810 * (5 + 30 * 29 ^ 2) < 2 ^ 28 := by decide

set_option exponentiation.threshold 2048 in
private theorem baker18_poly_lt_pow2 (k : Nat) (hk : 250 ≤ k) :
    19 * (6810 * k + 6809) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 19 * (6810 * (250 + d) + 6809) ^ 10 < 2 ^ (250 + d) := by
    intro d
    induction d with
    | zero => exact baker18_base_250
    | succ d ih =>
      let m := 250 + d
      have hm : 250 ≤ m := by omega
      have hlin : 250 * (6810 * (m + 1) + 6809) ≤ 251 * (6810 * m + 6809) := by omega
      have hpow : (250 * (6810 * (m + 1) + 6809)) ^ 10 ≤ (251 * (6810 * m + 6809)) ^ 10 :=
        pow_le_pow_left_20c hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (6810 * m + 6809) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          250 ^ 10 * (6810 * (m + 1) + 6809) ^ 10 < 250 ^ 10 * (2 * (6810 * m + 6809) ^ 10) := by
        calc
          250 ^ 10 * (6810 * (m + 1) + 6809) ^ 10
              ≤ 251 ^ 10 * (6810 * m + 6809) ^ 10 := hpow
          _ < (2 * 250 ^ 10) * (6810 * m + 6809) ^ 10 := Nat.mul_lt_mul_of_pos_right baker18_step_ratio hm_pos
          _ = 250 ^ 10 * (2 * (6810 * m + 6809) ^ 10) := by rw [Nat.mul_comm 2 (250 ^ 10), Nat.mul_assoc]
      have hstep : (6810 * (m + 1) + 6809) ^ 10 < 2 * (6810 * m + 6809) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 250 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        19 * (6810 * (m + 1) + 6809) ^ 10 < 19 * (2 * (6810 * m + 6809) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (19 * (6810 * m + 6809) ^ 10) := Nat.mul_left_comm 19 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 250)
  have hsplit : 250 + (k - 250) = k := by omega
  rw [hsplit] at h
  exact h

set_option exponentiation.threshold 8192 in
private theorem pow2_gt_baker18 (A : Nat) (hA : 870121826425948596728844073 ≤ A) :
    (19 * A ^ 10) ^ 6810 < 2 ^ A := by
  have hk : 250 ≤ A / 6810 :=
    le_div_of_mul_le_20c (by decide)
      (Nat.le_trans (by decide : 250 * 6810 ≤ 870121826425948596728844073) hA)
  have hdm : A ≤ 6810 * (A / 6810) + 6809 := div_mul_add_rem_20c (by decide) rfl
  have hstep2 : 19 * A ^ 10 ≤ 19 * (6810 * (A / 6810) + 6809) ^ 10 :=
    Nat.mul_le_mul_left 19 (pow_le_pow_left_20c hdm)
  have hbase : 19 * A ^ 10 < 2 ^ (A / 6810) :=
    Nat.lt_of_le_of_lt hstep2 (baker18_poly_lt_pow2 (A / 6810) hk)
  have hlt6810 : (19 * A ^ 10) ^ 6810 < (2 ^ (A / 6810)) ^ 6810 :=
    pow_lt_pow_base_20c hbase (by decide)
  have hpow_le : (2 ^ (A / 6810)) ^ 6810 ≤ 2 ^ A := by
    rw [← Nat.pow_mul, Nat.mul_comm (A / 6810) 6810]
    exact pow_le_pow_exp_20c (by decide) (Nat.mul_div_le A 6810)
  exact Nat.lt_of_lt_of_le hlt6810 hpow_le

set_option exponentiation.threshold 8192 in
/-- Conditional `EffectiveBaker23` Closure for All `1 ≤ m ≤ 18`-Circuit Cycles:
    combining affine `(485/306)` telescoping (`x_min_pow2_floor_18`) with the `2.249`-octillion
    super-convergent floor (`simons_de_weger_18_circuits_octillion_bound`), `EffectiveBaker23`
    eliminates all nontrivial Collatz cycles with **`1 ≤ m ≤ 18`** circuits. -/
theorem baker_implies_no_nontrivial_le_eighteen_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm18 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm18' : cs'.length ≤ 18 := by omega
    have hm_pos' : 1 ≤ cs'.length := by
      cases cs' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_18_circuits_octillion_bound cs' x_min hne' hm18' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_20c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_20c cs' x_min hne' hv'
    have hx_min_8m : 8388609 ≤ x_min :=
      nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hbak := hbaker (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hbak_m := Nat.mul_le_mul_right cs'.length hbak
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hbak_m
    have hcomb := Nat.le_trans hdiff hbak_m
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxmin_bd : x_min + 1 ≤ 19 * totalOddCircuits cs' ^ 10 := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          18 * totalOddCircuits cs' ^ 10 + 18 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm18'
        omega
      have ha10 : 18 ≤ totalOddCircuits cs' ^ 10 :=
        Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (totalOddCircuits cs'))
      omega
    have h2_le := (x_min_pow2_floor_18 cs' x_min hne' hm_pos' hm18' hv').1
    have hx_pow := pow_le_pow_left_20c (e := 6810) hxmin_bd
    have hgt := pow2_gt_baker18 (totalOddCircuits cs') hA_ge
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_trans h2_le hx_pow)))

private theorem laurent18_step_ratio (b : Nat) (hb : 29 ≤ b) :
    6810 * (5 + 30 * (b + 1) ^ 2) < 2 * (6810 * (5 + 30 * b ^ 2)) := by
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  rw [hsq, Nat.pow_two]
  omega

private theorem laurent18_exp_lt_pow2 (b : Nat) (hb : 29 ≤ b) :
    6810 * (5 + 30 * b ^ 2) < 2 ^ (b - 1) := by
  have aux : ∀ d, 6810 * (5 + 30 * (29 + d) ^ 2) < 2 ^ (28 + d) := by
    intro d
    induction d with
    | zero => exact laurent18_base_29
    | succ d ih =>
      let m := 29 + d
      have hm : 29 ≤ m := by omega
      have hstep := laurent18_step_ratio m hm
      have h1 : 29 + (d + 1) = m + 1 := by omega
      have h2 : 28 + (d + 1) = (28 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (28 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have h := aux (b - 29)
  have h1 : 29 + (b - 29) = b := by omega
  have h2 : 28 + (b - 29) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent18_bound_contradiction (A : Nat) (hA : 870121826425948596728844073 ≤ A)
    (hbad : A < 6810 * (5 + 30 * (bitLen A) ^ 2)) : False := by
  rcases Nat.lt_or_ge (bitLen A) 29 with hlt29 | hge29
  · have hlt2 := lt_two_pow_bitLen A
    have h228 : 2 ^ bitLen A ≤ 2 ^ 28 := two_pow_mono_le (by omega)
    have hval : (2 : Nat) ^ 28 = 268435456 := rfl
    omega
  · have hlt := laurent18_exp_lt_pow2 (bitLen A) hge29
    have hle := two_pow_bitLen_sub_one_le A (by omega)
    omega

set_option exponentiation.threshold 8192 in
/-- Conditional `EffectiveLaurent23` Closure for All `1 ≤ m ≤ 18`-Circuit Cycles:
    boosting Phase 19's `1 ≤ m ≤ 17` ceiling via the `870,121,826,425,948,596,728,844,073 ≤ A`
    super-convergent floor (`simons_de_weger_18_circuits_octillion_bound`), `EffectiveLaurent23`
    eliminates all nontrivial Collatz cycles decomposing into **`1 ≤ m ≤ 18`** canonical circuits. -/
theorem laurent_implies_no_nontrivial_le_eighteen_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro cs n hne hm18 hn hv hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', _, hx_min_pos, hx_min_nontriv, hv', hcyc', _, _, hge'⟩ :=
      rotate_circuits_to_min_vertex cs n hne hn hv hcyc htriv
    have hm18' : cs'.length ≤ 18 := by omega
    have hm_pos' : 1 ≤ cs'.length := by
      cases cs' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_18_circuits_octillion_bound cs' x_min hne' hm18' hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_20c cs' x_min hv', hcyc']
    have hp_pos' := totalCollatzPeriod_pos_20c cs' x_min hne' hv'
    have hx_min_8m : 8388609 ≤ x_min :=
      nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
        hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hl := hlaurent (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hmul := Nat.mul_le_mul_right cs'.length hl
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hmul
    have hcomb := Nat.le_trans hdiff hmul
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxm_lt : x_min + 1 < 2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
      have hpow_pos : 1 ≤ 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        one_le_pow_pos 2 _ (by omega)
      have hm_le : cs'.length * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) ≤
          18 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        Nat.mul_le_mul_right _ hm18'
      have h18 : 18 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 19 ≤
          32 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) := by omega
      have h32 : (32 : Nat) * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) =
          2 ^ (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) := by
        have h25 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h25, ← Nat.pow_add]
      omega
    have h2_le := (x_min_pow2_floor_18 cs' x_min hne' hm_pos' hm18' hv').1
    have hx_lt_pow : (x_min + 1) ^ 6810 < 2 ^ (6810 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2)) := by
      have h6810 := pow_lt_pow_base_20c hxm_lt (by decide : 1 ≤ 6810)
      rw [← Nat.pow_mul, Nat.mul_comm _ 6810] at h6810
      exact h6810
    have hexp_lt : totalOddCircuits cs' < 6810 * (5 + 30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      two_pow_lt_cancel_20c (Nat.lt_of_le_of_lt h2_le hx_lt_pow)
    exact laurent18_bound_contradiction (totalOddCircuits cs') hA_ge hexp_lt

end CollatzLean
