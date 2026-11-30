import CollatzLean.SuperConvergentEddington
import CollatzLean.UnimodularConvergent518

namespace CollatzLean

/-!
# Phase 22D: `768`-Bit `1.65 × 10¹⁰²` Googol-Scale Super-Convergent CF Cascade (`m ≤ 18`)

Extends Phase 21C (`SuperConvergentEddington.lean`: `2^300` bootstrap & `2.469 × 10⁸²`
bound) using a **`2 ^ 400 ≤ x_min + 1`** bootstrap across the **`768`-bit rational
continued-fraction cascade** `c[12]..c[207]` of `log₂(3)` (`196` unimodular steps to
`102`-digit convergents!):

1. **`m_circuit_bootstrap_18_two_pow_400`:** pushes `x_min + 1` past **`2^400`** at `m ≤ 18`.
2. **`simons_de_weger_18_circuits_googol_bound`:** proves unconditionally for `cs.length ≤ 18`:
   * **`638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ totalOddCircuits cs`** (`> 6.38 × 10¹⁰¹`)
   * **`1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ totalStepsCircuits cs`** (`> 1.01 × 10¹⁰²`)
   * **`1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ totalCollatzPeriodCircuits cs`** (`> 165` Googols!).
3. **`steiner_one_circuit_googol_bound` & `x_min_exp_tower_18_circuits`:**
   `1`-circuit specialization and universal exponential lower bound `2^E ≤ x_min + 1` for
   every `E ≤ 9376923427269434415884014638883367513736057725441836183794433070233075315820851923`.
-/
private theorem pow_le_pow_left_22d {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_22d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_22d {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem le_div_of_mul_le_22d {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  rcases Nat.lt_or_ge (c / b) a with hgt | hle
  · exfalso
    have h1 : c / b + 1 ≤ a := hgt
    have h2 : (c / b + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    have hmod : c = b * (c / b) + c % b := (Nat.div_add_mod c b).symm
    have hlt : c % b < b := Nat.mod_lt c hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / b) b] at h2
    omega
  · exact hle

private theorem stern_brocot_pos_gap_22d (p q A S : Nat) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p)
    (hratio : 3 ^ A < 2 ^ S) : q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (q * A) (p * S) with hlt | hle
  · exact hlt
  · exfalso
    have hpow2 : (2 ^ S) ^ p < (3 ^ A) ^ p := by
      calc
        (2 ^ S) ^ p = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_22d (by omega) hle
        _ = (2 ^ q) ^ A := by rw [← Nat.pow_mul]
        _ < (3 ^ p) ^ A := pow_lt_pow_base_22d hconv hA
        _ = (3 ^ A) ^ p := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p A]
    have hpow3 : (3 ^ A) ^ p < (2 ^ S) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have h30 : (3 : Nat) ^ 0 = 1 := rfl
        rw [h30] at hconv
        have h2p : 1 ≤ 2 ^ q := one_le_pow_pos 2 q (by omega)
        omega
      · exact pow_lt_pow_base_22d hratio hp
    omega

private theorem gen_bernoulli_sub_22d (M m E : Nat) (hMm : E * m ≤ M) :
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
    have hbase : M * (M - (E * m + m)) ≤ (M - E * m) * (M - m) := by
      let r := M - (E * m + m)
      have hM : M = r + E * m + m := by dsimp [r]; omega
      have hMa : M - E * m = r + m := by omega
      have hMb : M - m = r + E * m := by omega
      have hMr : M - (E * m + m) = r := rfl
      rw [hMa, hMb, hMr]
      calc
        M * r = (r + E * m + m) * r := by rw [hM]
        _ = r * r + E * m * r + m * r := by rw [Nat.add_mul, Nat.add_mul]
        _ ≤ r * r + E * m * r + m * r + E * m * m := Nat.le_add_right _ _
        _ = (r + m) * (r + E * m) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r (E * m),
                  Nat.mul_comm m (E * m), ← Nat.add_assoc]
    have hL1 : M ^ (E + 1) * (M - (E + 1) * m) ≤ M ^ E * (M - E * m) * (M - m) := by
      rw [hadd]
      calc
        M ^ (E + 1) * (M - (E * m + m))
            = M ^ E * (M * (M - (E * m + m))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ M ^ E * ((M - E * m) * (M - m)) := Nat.mul_le_mul_left _ hbase
        _ = M ^ E * (M - E * m) * (M - m) := (Nat.mul_assoc _ _ _).symm
    rw [hR] at hmul
    exact Nat.le_trans hL1 hmul

private theorem cf_propagate_step_22d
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
  · have h1a := pow_le_pow_left_22d (e := a) h1_hi
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h0_lo h1a
    have hL :
        (B1 ^ q0 * R0_lo) * (B1 ^ (q1 * a) * D ^ a) =
          B1 ^ q2 * (R0_lo * D ^ a) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    have hR :
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_hi ^ a) =
          B2 ^ p2 * (D * R1_hi ^ a) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp]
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
      rw [← Nat.mul_assoc, Nat.mul_comm D (B2 ^ p2)]
    rw [hL_tot, hmid] at hs1
    rw [hR_tot] at hs2
    have hcomb := Nat.le_trans hs1 hs2
    have hden_pos : 0 < D * R1_hi ^ a := Nat.mul_pos hD (one_le_pow_pos R1_hi a hR1_hi)
    exact Nat.le_of_mul_le_mul_right hcomb hden_pos
  · have h1a := pow_le_pow_left_22d (e := a) h1_lo
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1a
    have hprod := Nat.mul_le_mul h0_hi h1a
    have hL :
        (B2 ^ p0 * D) * (B2 ^ (p1 * a) * R1_lo ^ a) =
          B2 ^ p2 * (D * R1_lo ^ a) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hp]
    have hR :
        (B1 ^ q0 * R0_hi) * (B1 ^ (q1 * a) * D ^ a) =
          B1 ^ q2 * (R0_hi * D ^ a) := by
      rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, hq]
    rw [hL, hR] at hprod
    have hs1 := Nat.mul_le_mul_left D hprod
    have hs2 := Nat.mul_le_mul_left (B1 ^ q2) hr_hi
    have hL_tot :
        D * (B2 ^ p2 * (D * R1_lo ^ a)) =
          (B2 ^ p2 * D) * (D * R1_lo ^ a) := by
      rw [← Nat.mul_assoc, Nat.mul_comm D (B2 ^ p2)]
    have hmid :
        D * (B1 ^ q2 * (R0_hi * D ^ a)) =
          B1 ^ q2 * (D * (R0_hi * D ^ a)) := Nat.mul_left_comm D (B1 ^ q2) _
    have hR_tot :
        B1 ^ q2 * (R2_hi * (D * R1_lo ^ a)) =
          (B1 ^ q2 * R2_hi) * (D * R1_lo ^ a) := (Nat.mul_assoc _ _ _).symm
    rw [hL_tot, hmid] at hs1
    rw [hR_tot] at hs2
    have hcomb := Nat.le_trans hs1 hs2
    have hden_pos : 0 < D * R1_lo ^ a := Nat.mul_pos hD (one_le_pow_pos R1_lo a hR1_lo)
    exact Nat.le_of_mul_le_mul_right hcomb hden_pos

private theorem conv_strict_of_scaled_22d {B1 B2 p q D R_lo : Nat} (hB2 : 1 ≤ B2)
    (hR : D < R_lo) (hconv : B1 ^ p * R_lo ≤ B2 ^ q * D) :
    B1 ^ p < B2 ^ q := by
  rcases Nat.lt_or_ge (B1 ^ p) (B2 ^ q) with hlt | hle
  · exact hlt
  · exfalso
    have hpos : 0 < B2 ^ q := one_le_pow_pos B2 q hB2
    have hm1 : B2 ^ q * D < B2 ^ q * R_lo := Nat.mul_lt_mul_of_pos_left hR hpos
    have hm2 : B2 ^ q * R_lo ≤ B1 ^ p * R_lo := Nat.mul_le_mul_right R_lo hle
    omega

private theorem stage_unimodular_ident_22d (pL qL pU qU A S u v : Nat)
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

private theorem unimodular_ray_ident_22d (pL qL pU qU A S u : Nat)
    (hdet : pL * qU = pU * qL + 1)
    (hu : u = pL * S - qL * A) (hgap_lo : qL * A ≤ pL * S) (hray : pU * S = qU * A) :
    A = pU * u ∧ S = qU * u := by
  have hres := stage_unimodular_ident_22d pL qL pU qU A S u (qU * A - pU * S) hdet hu rfl hgap_lo (by omega)
  have hv0 : qU * A - pU * S = 0 := by omega
  simp only [hv0, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

private theorem cf_unimodular_advance_22d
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
  have hL_strict : 2 ^ qL < 3 ^ pL := conv_strict_of_scaled_22d (by decide) hL_gt hL_lo
  have hU_strict : 3 ^ pU < 2 ^ qU := conv_strict_of_scaled_22d (by decide) hU_gt hU_lo
  have hgap_lo : qL * A + 1 ≤ pL * S :=
    stern_brocot_pos_gap_22d pL qL A S hA hL_strict hratio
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
      have hU_A := pow_lt_pow_base_22d hU_strict hA
      rw [← Nat.pow_mul, ← Nat.pow_mul] at hU_A
      have h2m : 2 * 3 ^ (pU * A) < 2 * 2 ^ (qU * A) := Nat.mul_lt_mul_of_pos_left hU_A (by decide)
      have h2eq : 2 * 2 ^ (qU * A) = 2 ^ (qU * A + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmono := pow_le_pow_exp_22d (b := 2) (by decide) hexp_ov
      rw [h2eq] at h2m
      exact Nat.lt_of_lt_of_le h2m hmono
    have hpowM := pow_le_pow_left_22d (e := pU) hlin
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm S pU,
        ← Nat.pow_mul, Nat.mul_comm A pU] at hpowM
    have h2M_pos : 0 < M - pU * m := by
      have h2pm : pU * m ≤ 2 * pU * m := by
        rw [Nat.mul_assoc 2 pU m]
        exact Nat.le_mul_of_pos_left (pU * m) (by decide)
      omega
    have hlt_powM : 2 * 3 ^ (pU * A) * (M - m) ^ pU < 2 ^ (pU * S) * (M - m) ^ pU := by
      have hpos_m : 0 < (M - m) ^ pU := by
        have hlt_m : m < M := by
          have : m ≤ pU * m := Nat.le_mul_of_pos_left m hpU
          omega
        exact one_le_pow_pos (M - m) pU (by omega)
      exact Nat.mul_lt_mul_of_pos_right h2pow_gt hpos_m
    have hchain := Nat.lt_of_lt_of_le hlt_powM hpowM
    rw [Nat.mul_assoc 2 (3 ^ (pU * A))] at hchain
    have hbern := gen_bernoulli_sub_22d M m pU hm_lt_M
    have hOv' : 2 * (pU * m) < M := by rw [← Nat.mul_assoc]; exact hOv
    have hM_lt_2 : M < 2 * (M - pU * m) := by omega
    have h1 : 3 ^ (pU * A) * (M ^ pU * M) < 3 ^ (pU * A) * (M ^ pU * (2 * (M - pU * m))) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left hM_lt_2 (one_le_pow_pos M pU (by omega)))
        (one_le_pow_pos 3 (pU * A) (by decide))
    have h2 : 3 ^ (pU * A) * (M ^ pU * (2 * (M - pU * m))) ≤
        2 * (3 ^ (pU * A) * (M - m) ^ pU) * M := by
      calc
        3 ^ (pU * A) * (M ^ pU * (2 * (M - pU * m)))
            = 3 ^ (pU * A) * (2 * (M ^ pU * (M - pU * m))) := by rw [Nat.mul_left_comm (M ^ pU) 2]
        _ ≤ 3 ^ (pU * A) * (2 * (M * (M - m) ^ pU)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hbern)
        _ = 2 * (3 ^ (pU * A) * (M - m) ^ pU) * M := by
              rw [Nat.mul_left_comm (3 ^ (pU * A)) 2, Nat.mul_comm M ((M - m) ^ pU),
                  ← Nat.mul_assoc (3 ^ (pU * A)), ← Nat.mul_assoc 2]
    have h3 : (2 * (3 ^ (pU * A) * (M - m) ^ pU)) * M < (3 ^ (pU * A) * M ^ pU) * M :=
      Nat.mul_lt_mul_of_pos_right hchain (by omega)
    have h1' : (3 ^ (pU * A) * M ^ pU) * M < (3 ^ (pU * A) * M ^ pU) * M :=
      Nat.lt_trans (by rw [Nat.mul_assoc]; exact Nat.lt_of_lt_of_le h1 h2) h3
    exact Nat.lt_irrefl _ h1'
  · rcases Nat.eq_or_lt_of_le hNonOv with heq_ray | hgt_ray
    · exfalso
      obtain ⟨hAu, hSu⟩ := unimodular_ray_ident_22d pL qL pU qU A S (pL * S - qL * A)
        hdet rfl (by omega) heq_ray
      let u := pL * S - qL * A
      change A = pU * u at hAu
      change S = qU * u at hSu
      have hu_pos : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with h0 | hp
        · rw [h0, Nat.mul_zero] at hAu
          omega
        · exact hp
      have hM_mul : (M - m) ^ u ≤ M ^ u := pow_le_pow_left_22d (Nat.sub_le M m)
      have hlin_u : 2 ^ (u * qU) * (M - m) ≤ 3 ^ (u * pU) * M := by
        rw [Nat.mul_comm u qU, Nat.mul_comm u pU, ← hAu, ← hSu]
        exact hlin
      have hpow_u := pow_le_pow_left_22d (e := u) (Nat.le_refl M)
      have hpow_U := pow_le_pow_left_22d (e := u) hU_lo
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm pU u, Nat.mul_comm qU u] at hpow_U
      have hm1 : 3 ^ (u * pU) * U_lo ^ u ≤ 2 ^ (u * qU) * D ^ u := hpow_U
      have hprod := Nat.mul_le_mul hlin_u hm1
      have hswap1 : (2 ^ (u * qU) * (M - m)) * (3 ^ (u * pU) * U_lo ^ u) =
          (2 ^ (u * qU) * 3 ^ (u * pU)) * ((M - m) * U_lo ^ u) := by
        rw [Nat.mul_assoc (2 ^ (u * qU)) (M - m), Nat.mul_left_comm (M - m) (3 ^ (u * pU)),
            ← Nat.mul_assoc (2 ^ (u * qU))]
      have hswap2 : (3 ^ (u * pU) * M) * (2 ^ (u * qU) * D ^ u) =
          (2 ^ (u * qU) * 3 ^ (u * pU)) * (M * D ^ u) := by
        rw [Nat.mul_mul_mul_comm (3 ^ (u * pU)) M (2 ^ (u * qU)) (D ^ u),
            Nat.mul_comm (3 ^ (u * pU)) (2 ^ (u * qU))]
      rw [hswap1, hswap2] at hprod
      have hdiv := Nat.le_of_mul_le_mul_left hprod
        (Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) (one_le_pow_pos 3 _ (by decide)))
      have hstep_ray : U_lo * (M - m) ≤ D * M := by
        have hmD : U_lo * D ^ (u - 1) ≤ U_lo ^ u := by
          have hpow1 := pow_le_pow_left_22d (e := u - 1) (Nat.le_of_lt hU_gt)
          have hmul1 := Nat.mul_le_mul_left U_lo hpow1
          have hru : U_lo * U_lo ^ (u - 1) = U_lo ^ u := by
            calc
              U_lo * U_lo ^ (u - 1) = U_lo ^ (u - 1) * U_lo := Nat.mul_comm _ _
              _ = U_lo ^ ((u - 1) + 1) := (Nat.pow_succ U_lo (u - 1)).symm
              _ = U_lo ^ u := by rw [Nat.sub_add_cancel hu_pos]
          rw [hru] at hmul1
          exact hmul1
        have hstep1 : (M - m) * (U_lo * D ^ (u - 1)) ≤ (M - m) * U_lo ^ u :=
          Nat.mul_le_mul_left _ hmD
        have hcmb := Nat.le_trans hstep1 hdiv
        have hpow_d : M * D ^ u = (D * M) * D ^ (u - 1) := by
          calc
            M * D ^ u = M * D ^ ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu_pos]
            _ = M * (D ^ (u - 1) * D) := by rw [Nat.pow_succ]
            _ = (D * M) * D ^ (u - 1) := by
                  rw [Nat.mul_comm (D ^ (u - 1)) D, ← Nat.mul_assoc, Nat.mul_comm M D]
        have hL_d : (M - m) * (U_lo * D ^ (u - 1)) = (U_lo * (M - m)) * D ^ (u - 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (M - m) U_lo]
        rw [hpow_d, hL_d] at hcmb
        exact Nat.le_of_mul_le_mul_right hcmb (one_le_pow_pos D (u - 1) hD)
      have : (U_lo - D) * M ≤ U_lo * m := by
        have hLsub : U_lo * (M - m) = U_lo * M - U_lo * m := Nat.mul_sub U_lo M m
        have hRsub : (U_lo - D) * M = U_lo * M - D * M := Nat.sub_mul U_lo D M
        omega
      omega
    · let u := pL * S - qL * A
      let v := qU * A - pU * S
      obtain ⟨hA_uv, hS_uv⟩ := stage_unimodular_ident_22d pL qL pU qU A S u v
        hdet rfl rfl (by omega) (by omega)
      have hu_pos : 1 ≤ u := by
        have : 1 ≤ pL * S - qL * A := by omega
        exact this
      have hv_pos : 1 ≤ v := by
        have : 1 ≤ qU * A - pU * S := by omega
        exact this
      have huv : u ≤ a_next * v → False := by
        intro huv_le
        have hU_u := pow_le_pow_left_22d (e := u) hU_hi
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hU_u
        have hL_v := pow_le_pow_left_22d (e := v) hL_lo
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hL_v
        have hpow1 := Nat.mul_le_mul hU_u hL_v
        rw [Nat.mul_mul_mul_comm (2 ^ (qU * u)), Nat.mul_mul_mul_comm (3 ^ (pU * u)),
            ← Nat.pow_add, ← Nat.pow_add, ← hS_uv, ← hA_uv] at hpow1
        have hpow2 : 3 ^ A * (U_hi ^ u * D ^ v) < 2 ^ S * (U_hi ^ u * D ^ v) :=
          Nat.mul_lt_mul_of_pos_right hratio
            (Nat.mul_pos (one_le_pow_pos U_hi u (by omega)) (one_le_pow_pos D v hD))
        have hltA := Nat.lt_of_le_of_lt hpow1 hpow2
        have hcancelA := Nat.lt_of_mul_lt_mul_left hltA
        have hMult_v := pow_lt_pow_base_22d hMult hv_pos
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hMult_v
        have hsp : a_next * v = u + (a_next * v - u) := by omega
        have hpow_hi := pow_le_pow_left_22d (e := a_next * v - u) hU_hi_gt
        have hmul_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) <
            (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) :=
          Nat.mul_lt_mul_of_pos_right hcancelA (one_le_pow_pos D _ hD)
        have hL_c : (D ^ u * L_lo ^ v) * D ^ (a_next * v - u) = D ^ (a_next * v) * L_lo ^ v := by
          rw [Nat.mul_right_comm (D ^ u) (L_lo ^ v), ← Nat.pow_add, ← hsp]
        have hR_c : (U_hi ^ u * D ^ v) * D ^ (a_next * v - u) ≤ U_hi ^ (a_next * v) * D ^ v := by
          calc
            (U_hi ^ u * D ^ v) * D ^ (a_next * v - u)
                = (U_hi ^ u * D ^ (a_next * v - u)) * D ^ v :=
                    Nat.mul_right_comm (U_hi ^ u) (D ^ v) _
            _ ≤ (U_hi ^ u * U_hi ^ (a_next * v - u)) * D ^ v :=
                  Nat.mul_le_mul_right (D ^ v) (Nat.mul_le_mul_left (U_hi ^ u) hpow_hi)
            _ = U_hi ^ (a_next * v) * D ^ v := by rw [← Nat.pow_add, ← hsp]
        rw [hL_c] at hmul_c
        have hcontra := Nat.lt_of_lt_of_le hmul_c hR_c
        exact Nat.lt_irrefl _ (Nat.lt_trans hcontra hMult_v)
      have huv_gt : a_next * v < u := Nat.not_le.mp huv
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

private theorem allOddSteps_collatz_eq_22d (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => rfl
  | succ a iha =>
    obtain ⟨hxodd, hr'⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have h2s : iterCollatz 2 x = shortcutStep x := by
      simp only [iterCollatz, h1, h2]
      unfold shortcutStep
      split <;> omega
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, h2s]
    exact iha (shortcutStep x) hr'

private theorem allEvenSteps_collatz_eq_22d (b y : Nat) (heven : AllEvenSteps b y) :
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

private theorem totalCollatzPeriod_eq_odd_add_steps_22d (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits]
    rw [ih]
    omega

private theorem circuits_embed_it_22d :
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
    have hr := allOddSteps_collatz_eq_22d a x hodd
    have hf := allEvenSteps_collatz_eq_22d b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, iterShortcut_add, hstep]
    exact ih (iterShortcut (a + b) x) hrest

private theorem totalCollatzPeriod_pos_22d (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) : 1 ≤ totalCollatzPeriodCircuits cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons ab _ =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, _⟩ := hv
    simp only [totalCollatzPeriodCircuits]
    omega

private theorem linear_squeeze_lift_M_22d (A S M_x M0 m : Nat) (hM0_pos : 0 < M0)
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

private abbrev D768 : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477950487730697131073206171580044114814391444287275041181139204454976020849905550265285631598444825262999193716468750892846853816057856
private abbrev R12_768_lo : Nat := 1552523681706856804454656353924366535464390042560289506230359642586340425787054364960360262792779464707386782560124500021341371636002652042301146079804128773955818791823364522007833868414953392376953186637946399708228119340808197544
private abbrev R12_768_hi : Nat := 1552523681706856804454656353924366535464390042560289506230359642586340425787054364960360262792779464707386782560124500021341371636002652042301146079804128773955818791823364522007833868414953392376953186637946399708228119340808197545
private abbrev R13_768_lo : Nat := 1552518192449777307620764799445443209991491226802488377093790786866142321781818444985521285009347119512086581233897230557755757937105328124532353471895884114654374098277096854708118296098133455773219962322681314362417258180218550215
private abbrev R13_768_hi : Nat := 1552518192449777307620764799445443209991491226802488377093790786866142321781818444985521285009347119512086581233897230557755757937105328124532353471895884114654374098277096854708118296098133455773219962322681314362417258180218550216
private abbrev R14_768_lo : Nat := 1552518173498214581131266518187204991321505125353327075775913816213090213788920029474194348419985597544178966722165164992223728402425190358154981300231956069955582506513974944387681474781569844707418693456464993024827804952537141847
private abbrev R14_768_hi : Nat := 1552518173498214581131266518187204991321505125353327075775913816213090213788920029474194348419985597544178966722165164992223728402425190358154981300231956069955582506513974944387681474781569844707418693456464993024827804952537141904
private abbrev R15_768_lo : Nat := 1552518111252270670461918453207099127864438683206949630705044007457869009667557594030466563942881611491387434782085022069946970024448347128425226180617437952251051341157419913201878001203427446773969873106948891064036652293115937480
private abbrev R15_768_hi : Nat := 1552518111252270670461918453207099127864438683206949630705044007457869009667557594030466563942881611491387434782085022069946970024448347128425226180617437952251051341157419913201878001203427446773969873106948891064036652293115937539
private abbrev R16_768_lo : Nat := 1552518097691965988587229754272102245196106621576224304387418985995434640463147692290124252039438533885402727302164150055202743267839667653016258077474408263578707012060244999159540768468176858438887473480379267035870961304692985722
private abbrev R16_768_hi : Nat := 1552518097691965988587229754272102245196106621576224304387418985995434640463147692290124252039438533885402727302164150055202743267839667653016258077474408263578707012060244999159540768468176858438887473480379267035870961304692986016
private abbrev R17_768_lo : Nat := 1552518095078499425043936668787223511928317208166096267331454672195860879831313002064828064489660208280040711653708571283776690434592519391074190583222491012171154188856039271212441725032260093029967128696382554367967230932332553579
private abbrev R17_768_hi : Nat := 1552518095078499425043936668787223511928317208166096267331454672195860879831313002064828064489660208280040711653708571283776690434592519391074190583222491012171154188856039271212441725032260093029967128696382554367967230932332554521
private abbrev R18_768_lo : Nat := 1552518094914175494016215921930100562064110814955923987348561706132450777402170622870313157097570033778480393150546765689526579741973264604335580269318251004162329872655706449389682834789137334153158667084324414682403800033329954998
private abbrev R18_768_hi : Nat := 1552518094914175494016215921930100562064110814955923987348561706132450777402170622870313157097570033778480393150546765689526579741973264604335580269318251004162329872655706449389682834789137334153158667084324414682403800033329956235
private abbrev R19_768_lo : Nat := 1552518092465032865900081817814936078760437566657356623804298633694915607916705422895939085418114418341976168061020042666641051166308477676152578083186077303057327309143139590852255062601128847167645210305519381075344126745928400587
private abbrev R19_768_hi : Nat := 1552518092465032865900081817814936078760437566657356623804298633694915607916705422895939085418114418341976168061020042666641051166308477676152578083186077303057327309143139590852255062601128847167645210305519381075344126745928402767
private abbrev R20_768_lo : Nat := 1552518092449316530687518889065616158648544444247746991112667877160182614209290845868652353854834875000504915122376215258676341088513824850152356841897373053178611860710109414586705966853962535138433580973415772966865789247894808901
private abbrev R20_768_hi : Nat := 1552518092449316530687518889065616158648544444247746991112667877160182614209290845868652353854834875000504915122376215258676341088513824850152356841897373053178611860710109414586705966853962535138433580973415772966865789247894842839
private abbrev R21_768_lo : Nat := 1552518092316425270360038043898573693869441733874091236269007115636894118664934229235647116344474934762721850586032652978982734801725578905159710142926676243465467529406108369053078898192546284228279881050783338301634519512006035648
private abbrev R21_768_hi : Nat := 1552518092316425270360038043898573693869441733874091236269007115636894118664934229235647116344474934762721850586032652978982734801725578905159710142926676243465467529406108369053078898192546284228279881050783338301634519512006071767
private abbrev R22_768_lo : Nat := 1552518092307869513781611959713742070109606364197797992086814159263310577179968111153027817949725183406058830423238015163778424652209198922083781998324823876193269803324705060130367614936167222219316721734119805148146260007957712183
private abbrev R22_768_hi : Nat := 1552518092307869513781611959713742070109606364197797992086814159263310577179968111153027817949725183406058830423238015163778424652209198922083781998324823876193269803324705060130367614936167222219316721734119805148146260007958071193
private abbrev R23_768_lo : Nat := 1552518092302104113094727205345361594980487096356018895375576914807403064323533528575694724284150288189168361710022354689278344640827815373751217139168323996179490330864715899687516336610597044585975471319462683855822076734974119811
private abbrev R23_768_hi : Nat := 1552518092302104113094727205345361594980487096356018895375576914807403064323533528575694724284150288189168361710022354689278344640827815373751217139168323996179490330864715899687516336610597044585975471319462683855822076734974873951
private abbrev R24_768_lo : Nat := 1552518092300893624052860007606964869602595239087268051177558665561354006895231297191088254799470838134301621311989349333418316758300210995594107935695479820307931594555524639598619804857082117026699434765660688808067885698138443821
private abbrev R24_768_hi : Nat := 1552518092300893624052860007606964869602595239087268051177558665561354006895231297191088254799470838134301621311989349333418316758300210995594107935695479820307931594555524639598619804857082117026699434765660688808067885698142573532
private abbrev R25_768_lo : Nat := 1552518092300811290767563024714122205833238879055010966681749705931655721405533195286415086135579323538910254349285255078551873050733241058058944018787693455533052741942446328100656907117534959791462291201237531659400370177946698705
private abbrev R25_768_hi : Nat := 1552518092300811290767563024714122205833238879055010966681749705931655721405533195286415086135579323538910254349285255078551873050733241058058944018787693455533052741942446328100656907117534959791462291201237531659400370177976360823
private abbrev R26_768_lo : Nat := 1552518092300791268434276465927212440168673617553816257845051757021898508355959652142062366124964401813037581132958647235723414242889274275039264482738141811959036781416838846666028306032927222929624124944694182699569776606991863465
private abbrev R26_768_hi : Nat := 1552518092300791268434276465927212440168673617553816257845051757021898508355959652142062366124964401813037581132958647235723414242889274275039264482738141811959036781416838846666028306032927222929624124944694182699569776607025655295
private abbrev R27_768_lo : Nat := 1552518092300728957482266046187586061395951989650459627541505910223008367692372306589999526725208819369416820535228642543878126406589141360883361159624518480659714243405253031192612602267327054877308163399506977258082878354856009563
private abbrev R27_768_hi : Nat := 1552518092300728957482266046187586061395951989650459627541505910223008367692372306589999526725208819369416820535228642543878126406589141360883361159624518480659714243405253031192612602267327054877308163399506977258082878354919463512
private abbrev R28_768_lo : Nat := 1552518092300711179101130233361790178887042365926698093253929409246249342127983568888112645822434056131839699825969224319935164125271139527560317379978028615153514866127695208345730788811628187088782550813104597014325890448122464750
private abbrev R28_768_hi : Nat := 1552518092300711179101130233361790178887042365926698093253929409246249342127983568888112645822434056131839699825969224319935164125271139527560317379978028615153514866127695208345730788811628187088782550813104597014325890448410072377
private abbrev R29_768_lo : Nat := 1552518092300711005865060086878528472454199923978395075294558657017508087523718024493643406385817293692778273232875834145771866188605688889516719173875325896162493324560416335055238313517443424256900317143109950894232650304231479441
private abbrev R29_768_hi : Nat := 1552518092300711005865060086878528472454199923978395075294558657017508087523718024493643406385817293692778273232875834145771866188605688889516719173875325896162493324560416335055238313517443424256900317143109950894232650306595794407
private abbrev R30_768_lo : Nat := 1552518092300709108385049634945533203051525796360956115533591746860762251359009058893788927232501031731150631808553426400005345758067220690140519787823329733728133829988163639094790284620007822968302927237097034315495564830664380844
private abbrev R30_768_hi : Nat := 1552518092300709108385049634945533203051525796360956115533591746860762251359009058893788927232501031731150631808553426400005345758067220690140519787823329733728133829988163639094790284620007822968302927237097034315495564833316303438
private abbrev R31_768_lo : Nat := 1552518092300709100268288475563925505553647730821499950960036351273240122411727085540614517402120655239662615487375360554631886960363095589702156205076095374510747948347312891331009445578983423950597141423631684620014805311684785348
private abbrev R31_768_hi : Nat := 1552518092300709100268288475563925505553647730821499950960036351273240122411727085540614517402120655239662615487375360554631886960363095589702156205076095374510747948347312891331009445578983423950597141423631684620014805343220248849
private abbrev R32_768_lo : Nat := 1552518092300708943265740647844109389490110036457943511971014985306398367832969411746967762691020198567979389940364182012707036598829527933771016066943716443302549058532059632457648527600070895131162455433501359661664591888024668830
private abbrev R32_768_hi : Nat := 1552518092300708943265740647844109389490110036457943511971014985306398367832969411746967762691020198567979389940364182012707036598829527933771016066943716443302549058532059632457648527600070895131162455433501359661664591922212054926
private abbrev R33_768_lo : Nat := 1552518092300708937933065287931780467041646691079683486896714975238236061132497274676966962667019338068557797846471476060956015987229237069418490055286001042461109134596261879482303817425314740887852316119500486332225572533309584151
private abbrev R33_768_hi : Nat := 1552518092300708937933065287931780467041646691079683486896714975238236061132497274676966962667019338068557797846471476060956015987229237069418490055286001042461109134596261879482303817425314740887852316119500486332225573248592769573
private abbrev R34_768_lo : Nat := 1552518092300708937697569048905553551787344215934358390689574755353866146243944924227959289336875091803724164967176447314393590570908035439924641227212000601206082116377256307705640658676078496451592505619362326230611506706459858174
private abbrev R34_768_hi : Nat := 1552518092300708937697569048905553551787344215934358390689574755353866146243944924227959289336875091803724164967176447314393590570908035439924641227212000601206082116377256307705640658676078496451592505619362326230611508171213615115
private abbrev R35_768_lo : Nat := 1552518092300708935384475727488729470124601527973303344102231885535250152745768226991202287494023336318264575666925148115521524634135011629053366743694498975759226141714549412347235334480382645080335888932175230428969927488301970363
private abbrev R35_768_hi : Nat := 1552518092300708935384475727488729470124601527973303344102231885535250152745768226991202287494023336318264575666925148115521524634135011629053366743694498975759226141714549412347235334480382645080335888932175230428969929668338912727
private abbrev R36_768_lo : Nat := 1552518092300708935342606658643284401209009175911265297904512031371379445950643817431477372841252686114436172923836890811470819246297833219081630872726702986427623232375099975645781228286478645039246409568164957563711961499816955743
private abbrev R36_768_hi : Nat := 1552518092300708935342606658643284401209009175911265297904512031371379445950643817431477372841252686114436172923836890811470819246297833219081630872726702986427623232375099975645781228286478645039246409568164957563711984764940136325
private abbrev R37_768_lo : Nat := 1552518092300708935190848557307947624167256536751240078440136521196266479493262069133380522323625199464697713505993503841351247266382498266824573293829443350417304605226974080982301042352641340719565409103322182413658113825658462289
private abbrev R37_768_hi : Nat := 1552518092300708935190848557307947624167256536751240078440136521196266479493262069133380522323625199464697713505993503841351247266382498266824573293829443350417304605226974080982301042352641340719565409103322182413658139270818585236
private abbrev R38_768_lo : Nat := 1552518092300708935175130383261504125557931223361299429089389213257108586071980691958508412859597487450560111689442484552430092505464442205119454406327731466478131039579380781797629330750439823875662043667813527992100649573986554320
private abbrev R38_768_hi : Nat := 1552518092300708935175130383261504125557931223361299429089389213257108586071980691958508412859597487450560111689442484552430092505464442205119454406327731466478131039579380781797629330750439823875662043667813527992100774619750226691
private abbrev R39_768_lo : Nat := 1552518092300708935164697662508946053865946570747662854200370620229555272935982864404183815628792320786651368129064189689992077742348896635537958084349035201257646617632695842944775221640779919016946648957326173166027216880598046746
private abbrev R39_768_hi : Nat := 1552518092300708935164697662508946053865946570747662854200370620229555272935982864404183815628792320786651368129064189689992077742348896635537958084349035201257646617632695842944775221640779919016946648957326173166027367371521842065
private abbrev R40_768_lo : Nat := 1552518092300708935159412209215060626948765045633982952540306531613292462238899779559497107374175342341977177399761034719654285897736035627166146313799359925969784772781242523564283968319243921760144142430181324958415697472334812215
private abbrev R40_768_hi : Nat := 1552518092300708935159412209215060626948765045633982952540306531613292462238899779559497107374175342341977177399761034719654285897736035627166146313799359925969784772781242523564283968319243921760144142430181324958415973009022279906
private abbrev R41_768_lo : Nat := 1552518092300708935154264941756387982174032024667947285751117400650548078695752413533977105989607923263420033270967360144245654124665973273223457630009319739058479221805029018117921533943244634382393815616251579395108391412853770861
private abbrev R41_768_hi : Nat := 1552518092300708935154264941756387982174032024667947285751117400650548078695752413533977105989607923263420033270967360144245654124665973273223457630009319739058479221805029018117921533943244634382393815616251579395108817440465033872
private abbrev R42_768_lo : Nat := 1552518092300708935154126755921175200031601514524147763146142753638932736380511381318938180444565815558016441672786471180817088351527258724366858937726295935260146020181365263479401918112784069796852874690096243727190391814449137705
private abbrev R42_768_hi : Nat := 1552518092300708935154126755921175200031601514524147763146142753638932736380511381318938180444565815558016441672786471180817088351527258724366858937726295935260146020181365263479401918112784069796852874690096243727191093378747868408
private abbrev R43_768_lo : Nat := 1552518092300708935149117674297715337399316069114818883571596088786041215087159181139709511737092114778783016931728506448419101833121258278842660102671919124102738211391060466856449631111386886477092829004890478024731901340814791105
private abbrev R43_768_hi : Nat := 1552518092300708935149117674297715337399316069114818883571596088786041215087159181139709511737092114778783016931728506448419101833121258278842660102671919124102738211391060466856449631111386886477092829004890478024733028932724784820
private abbrev R44_768_lo : Nat := 1552518092300708935149013880018302260761681285810377386656060993631443678870167151934667710625207595298727061433613246927235955787199809258832351972243790115802017748311411331197453891294149378075011113110734716642155203558503553066
private abbrev R44_768_hi : Nat := 1552518092300708935149013880018302260761681285810377386656060993631443678870167151934667710625207595298727061433613246927235955787199809258832351972243790115802017748311411331197453891294149378075011113110734716642197626023472051225
private abbrev R45_768_lo : Nat := 1552518092300708935148980108074516515380134989714119194067063257817949559038601664430994781536386240312865007545903678677887664041813941120792733859968384582506682919238335021870424526310996031496058748676108507519492318376327966060
private abbrev R45_768_hi : Nat := 1552518092300708935148980108074516515380134989714119194067063257817949559038601664430994781536386240312865007545903678677887664041813941120792733859968384582506682919238335021870424526310996031496058748676108507519663135828111952412
private abbrev R46_768_lo : Nat := 1552518092300708935148979801357534453982987792578044464725533930504585448353321577924191712651498640797096522571025818381057597427307502981308777179688844196770085583004553723789659567457644500744156300472028655446437256742381872515
private abbrev R46_768_hi : Nat := 1552518092300708935148979801357534453982987792578044464725533930504585448353321577924191712651498640797096522571025818381057597427307502981308777179688844196770085583004553723789659567457644500744156300472028655455874639055469620035
private abbrev R47_768_lo : Nat := 1552518092300708935148979795179484616654033214252709524634207709498904846600620642846959254971197412425336984242557953512193308995183665351883439081728208449742060406070909764888442614194426069221594438994885299169615768977436208269
private abbrev R47_768_hi : Nat := 1552518092300708935148979795179484616654033214252709524634207709498904846600620642846959254971197412425336984242557953512193308995183665351883439081728208449742060406070909764888442614194426069221594438994885299179223968742307942142
private abbrev R48_768_lo : Nat := 1552518092300708935148979494640552392585840595442030330688852509511008919595933398038583199191552096777751132025580894077397106540032208036334413610035357047397482220014416681309581733224006767952881521365380455307515985203827305469
private abbrev R48_768_hi : Nat := 1552518092300708935148979494640552392585840595442030330688852509511008919595933398038583199191552096777751132025580894077397106540032208036334413610035357047397482220014416681309581733224006767952881521365380455326561567281786786863
private abbrev R49_768_lo : Nat := 1552518092300708935148979492455042587535258876311327576502135540552501990219197435664905873878326512308142494788521467329831085774935452136389456133831590902502336453814140638281740914253784265228927304389910568030181161081350195673
private abbrev R49_768_hi : Nat := 1552518092300708935148979492455042587535258876311327576502135540552501990219197435664905873878326512308142494788521467329831085774935452136389456133831590902502336453814140638281740914253784265228927304389910568973022882666236517853
private abbrev R50_768_lo : Nat := 1552518092300708935148979490648012360307467736247399359705393031416697873513451465002318801714465123704234091659703986574157958130589126369739471330982340203453423271051490622600951251583535731825342395824168545206900590881733539431
private abbrev R50_768_hi : Nat := 1552518092300708935148979490648012360307467736247399359705393031416697873513451465002318801714465123704234091659703986574157958130589126369739471330982340203453423271051490622600951251583535731825342395824168546168787894544579343006
private abbrev R51_768_lo : Nat := 1552518092300708935148979490269532782484677157180624825392003077539369422735366038866849181977970194644657215152250375243814553427604608963122000181237800498334650714049999385756243663186845847380641237991736915536536358542943760297
private abbrev R51_768_hi : Nat := 1552518092300708935148979490269532782484677157180624825392003077539369422735366038866849181977970194644657215152250375243814553427604608963122000181237800498334650714049999385756243663186845847380641237991736917441265383790675886053
private abbrev R52_768_lo : Nat := 1552518092300708935148979488840982133079676596183471145011916344630132862714771754410198145961331557335902008862977607830364340343882875417662764773105950877673978057449182174869588965575566525917495003665964768072052509329536428917
private abbrev R52_768_hi : Nat := 1552518092300708935148979488840982133079676596183471145011916344630132862714771754410198145961331557335902008862977607830364340343882875417662764773105950877673978057449182174869588965575566525917495003665964770938668838240114358249
private abbrev R53_768_lo : Nat := 1552518092300708935148979488755614471193514840913526689061117152526477364487596185792837964098485995548757598600996593318988354947888410884475132455517505657278933057609158299917631622868644366242133756749462701137951992228023366456
private abbrev R53_768_hi : Nat := 1552518092300708935148979488755614471193514840913526689061117152526477364487596185792837964098485995548757598600996593318988354947888410884475132455517505657278933057609158299917631622868644366242133756749462714509146333118067209541
private abbrev R54_768_lo : Nat := 1552518092300708935148979488547870217143047772386641067073734008012570179802547393578934073175465640692322465814064545441494354999515959500174657746284530503405166119986435895810605695008809547336847773821428007874192628086873916737
private abbrev R54_768_hi : Nat := 1552518092300708935148979488547870217143047772386641067073734008012570179802547393578934073175465640692322465814064545441494354999515959500174657746284530503405166119986435895810605695008809547336847773821428024112003297887495689155
private abbrev R55_768_lo : Nat := 1552518092300708935148979488499511485535029575103693321236884031362479233235611317121117442422011194270655711308812494972698387568908189497708446362525698875964518169282358391305347469986073353030342755317804635274205312091733428900
private abbrev R55_768_hi : Nat := 1552518092300708935148979488499511485535029575103693321236884031362479233235611317121117442422011194270655711308812494972698387568908189497708446362525698875964518169282358391305347469986073353030342755317804697358831662383642589240
private abbrev R56_768_lo : Nat := 1552518092300708935148979488473852356586760656412647646876646689177938910425027677513617161434033406741421976780322087301442242565005144002657190808457217845015349847776657125410412196780218749507669537030097441413929487637852164176
private abbrev R56_768_hi : Nat := 1552518092300708935148979488473852356586760656412647646876646689177938910425027677513617161434033406741421976780322087301442242565005144002657190808457217845015349847776657125410412196780218749507669537030097581820992858022292257275
private abbrev R57_768_lo : Nat := 1552518092300708935148979488465462081545405657215840214023786249630472014885053236445826804685799332703382032350546416956444515506967238267664210634715904410182493074016711096086532750955453325725730439256674884856815095630839933786
private abbrev R57_768_hi : Nat := 1552518092300708935148979488465462081545405657215840214023786249630472014885053236445826804685799332703382032350546416956444515506967238267664210634715904410182493074016711096086532750955453325725730439256675368162631557076069373424
private abbrev R58_768_lo : Nat := 1552518092300708935148979488464973777721201736115216838222412996864386223037804649006369613220344274291657531139632843532801248934996469882757049866664601362619047703156769482451907710639416607802567665977469903114035433294531468709
private abbrev R58_768_hi : Nat := 1552518092300708935148979488464973777721201736115216838222412996864386223037804649006369613220344274291657531139632843532801248934996469882757049866664601362619047703156769482451907710639416607802567665977471493438548188014659880723
private abbrev R59_768_lo : Nat := 1552518092300708935148979488462990859081089938217319986940424513533961288582122901424251434831456973631792563874791741431201072729425863063157041209550118712893933027404499326184221783854676156575675479042546342208932897856900305953
private abbrev R59_768_hi : Nat := 1552518092300708935148979488462990859081089938217319986940424513533961288582122901424251434831456973631792563874791741431201072729425863063157041209550118712893933027404499326184221783854676156575675479042548415839262114022258157606
private abbrev R60_768_lo : Nat := 1552518092300708935148979488462532258600182130612099959215549036781262187221957232971073723911115113043943419448235425222471599440366716995905039690219469673744789307978990280579544646656059146782373588288948223718387784526423175940
private abbrev R60_768_hi : Nat := 1552518092300708935148979488462532258600182130612099959215549036781262187221957232971073723911115113043943419448235425222471599440366716995905039690219469673744789307978990280579544646656059146782373588288960182194546620073340846220
private abbrev R61_768_lo : Nat := 1552518092300708935148979488462515605588352122290866417716472461260216397931804433696604352408079661836591313973631332663766340219249861343497236234780705543533119517110534116698656093163748178490886208983499408249760900583241434347
private abbrev R61_768_hi : Nat := 1552518092300708935148979488462515605588352122290866417716472461260216397931804433696604352408079661836591313973631332663766340219249861343497236234780705543533119517110534116698656093163748178490886208983692817498631485499282010481
private abbrev R62_768_lo : Nat := 1552518092300708935148979488462506157937249920263760346060708190142663717553195333193785876624643791549779230211253778779254011786596601908793090610392168212844470551305664188920734910359804525970401448221173687276491697399603889758
private abbrev R62_768_hi : Nat := 1552518092300708935148979488462506157937249920263760346060708190142663717553195333193785876624643791549779230211253778779254011786596601908793090610392168212844470551305664188920734910359804525970401448221572464250391702778602712307
private abbrev R63_768_lo : Nat := 1552518092300708935148979488462504797547260412849675212951504004869687637801406927783494972386319518547435137931594894995022640360220200745134490324911563960835481825895568069641873785592777923772058769201419362891218680584679199157
private abbrev R63_768_hi : Nat := 1552518092300708935148979488462504797547260412849675212951504004869687637801406927783494972386319518547435137931594894995022640360220200745134490324911563960835481825895568069641873785592777923772058769202809103061789281637716242939
private abbrev R64_768_lo : Nat := 1552518092300708935148979488462503915646875524530781744248256223297062231258697971551720101904206358172424011429014705096454491516626156176162391208122662103406975424088177057843967299482171721077320156691981622015130505426156616509
private abbrev R64_768_hi : Nat := 1552518092300708935148979488462503915646875524530781744248256223297062231258697971551720101904206358172424011429014705096454491516626156176162391208122662103406975424088177057843967299482171721077320156693770139159601111858192482841
private abbrev R65_768_lo : Nat := 1552518092300708935148979488462503437157270905435590079842299819597903596282686356829667278570329391953369626690732138023482718078703057344698083775005174315007646493397423807345472498630033185361791478084789200790480953150411170966
private abbrev R65_768_hi : Nat := 1552518092300708935148979488462503437157270905435590079842299819597903596282686356829667278570329391953369626690732138023482718078703057344698083775005174315007646493397423807345472498630033185361791478087967458105522160635484081081
private abbrev R66_768_lo : Nat := 1552518092300708935148979488462503033746490636211888275545008441724937783959377672772502427002546247041023363485783646834566911443759293323886703714661414969693300986217480668776689689716988542069432271442906738070593922261252829014
private abbrev R66_768_hi : Nat := 1552518092300708935148979488462503033746490636211888275545008441724937783959377672772502427002546247041023363485783646834566911443759293323886703714661414969693300986217480668776689689716988542069432271447873512530105736178361605462
private abbrev R67_768_lo : Nat := 1552518092300708935148979488462502958667666286340398415436343415898892432890332262550662859758379127681195920525247409731473180424393877904033141514545562924416805361881219797676547562339423018939866091094396993995678151884352037650
private abbrev R67_768_hi : Nat := 1552518092300708935148979488462502958667666286340398415436343415898892432890332262550662859758379127681195920525247409731473180424393877904033141514545562924416805361881219797676547562339423018939866091102542025770231173286533724214
private abbrev R68_768_lo : Nat := 1552518092300708935148979488462502630335710366988186471247717063852076795057093510050085565217188458809870097603042527903956784661713652570394200292485389135976263282309765673320013623565402188345565753808794332604504816124088415825
private abbrev R68_768_hi : Nat := 1552518092300708935148979488462502630335710366988186471247717063852076795057093510050085565217188458809870097603042527903956784661713652570394200292485389135976263282309765673320013623565402188345565753821906138838569651443378878838
private abbrev R69_768_lo : Nat := 1552518092300708935148979488462502583273544536982949114893018286768720139034736602986998918961309554182895282182894161500339266926142820267551173557117881794449651495108528421222800616515470368801931906288655218048021229434073289478
private abbrev R69_768_hi : Nat := 1552518092300708935148979488462502583273544536982949114893018286768720139034736602986998918961309554182895282182894161500339266926142820267551173557117881794449651495108528421222800616515470368801931906362359280992898427432707291108
private abbrev R70_768_lo : Nat := 1552518092300708935148979488462502574302393327255681463739784566366737229384837691415876774320474743018095771157850359619713604378529265039827752222106343790711715738795166161753891374516086639578047878290415339495395910845318372727
private abbrev R70_768_hi : Nat := 1552518092300708935148979488462502574302393327255681463739784566366737229384837691415876774320474743018095771157850359619713604378529265039827752222106343790711715738795166161753891374516086639578047878450935271619215142161876839001
private abbrev R71_768_lo : Nat := 1552518092300708935148979488462502564228037226843964262292285758428033752282726797373646159520587433280059238874388316759016222459891119511518268723418021974858134416951872827017882594980026352543081423596007212928303945476172016686
private abbrev R71_768_hi : Nat := 1552518092300708935148979488462502564228037226843964262292285758428033752282726797373646159520587433280059238874388316759016222459891119511518268723418021974858134416951872827017882594980026352543081423830231207997000374791364484591
private abbrev R72_768_lo : Nat := 1552518092300708935148979488462502556360090907801146161433317125562771565603138678685029328441070255404136403518812353621695030053538052916990546681479835099028735152274519499614100658256004153410804564381481356078193405103897080841
private abbrev R72_768_hi : Nat := 1552518092300708935148979488462502556360090907801146161433317125562771565603138678685029328441070255404136403518812353621695030053538052916990546681479835099028735152274519499614100658256004153410804565010449278339405495050840482926
private abbrev R73_768_lo : Nat := 1552518092300708935148979488462502555402398101368367859938165058134268826171476957028750868264156785833479862098244597181934006222227223123631982843687424498280629294865173697759933373750300818591372582311056534314179378789106483577
private abbrev R73_768_hi : Nat := 1552518092300708935148979488462502555402398101368367859938165058134268826171476957028750868264156785833479862098244597181934006222227223123631982843687424498280629294865173697759933373750300818591372587577023907472572527679846168163
private abbrev R74_768_lo : Nat := 1552518092300708935148979488462502555341506318039447419839525984805246450865514932108329482640439324732478664296751968602499735134362859924958784408867785166214857717767307348592361291485449645758178009829558246300260754305760063352
private abbrev R74_768_hi : Nat := 1552518092300708935148979488462502555341506318039447419839525984805246450865514932108329482640439324732478664296751968602499735134362859924958784408867785166214857717767307348592361291485449645758178047320297780670224886487881257540
private abbrev R75_768_lo : Nat := 1552518092300708935148979488462502555317777800445617051237691111355073327989019992744282383039703380473850782671735390785257816882498648269153504493181632431216278363341767008463213773780721713176034454669004781591942288065217094030
private abbrev R75_768_hi : Nat := 1552518092300708935148979488462502555317777800445617051237691111355073327989019992744282383039703380473850782671735390785257816882498648269153504493181632431216278363341767008463213773780721713176034497425711689120299569138077972805
private abbrev R76_768_lo : Nat := 1552518092300708935148979488462502555280614534710526979740886911476224075561941162304137701367654482229426852539016028140242724540789808364030401740044996848826764826144817234266688468983768451425255399918272173271464382820737559608
private abbrev R76_768_hi : Nat := 1552518092300708935148979488462502555280614534710526979740886911476224075561941162304137701367654482229426852539016028140242724540789808364030401740044996848826764826144817234266688468983768451425255480165718615169785796075719632572
private abbrev R77_768_lo : Nat := 1552518092300708935148979488462502555270320765257956314034021364454727082237118106259228004753863112137775720474032351875985144591121066364589897552895903322355388822663520941220488698792436050038838458024789366855042447086945841802
private abbrev R77_768_hi : Nat := 1552518092300708935148979488462502555270320765257956314034021364454727082237118106259228004753863112137775720474032351875985144591121066364589897552895903322355388822663520941220488698792436050038838661276389158180042554669770866506
private abbrev R78_768_lo : Nat := 1552518092300708935148979488462502555267179786569267276845917585047547946011110865024158316315994007104005851994795259449790843332310681191834506569836874835333159400736496838679112837234912076542598942200557538826166209430881907851
private abbrev R78_768_hi : Nat := 1552518092300708935148979488462502555267179786569267276845917585047547946011110865024158316315994007104005851994795259449790843332310681191834506569836874835333159400736496838679112837234912076542599225699603772049487730268689005520
private abbrev R79_768_lo : Nat := 1552518092300708935148979488462502555260026995805385648327155817433230088912363301714940532867531581309483518910917184212227781825788409326533063628457755358921922220950922399281589040347241777344458864421116368624369005084186311966
private abbrev R79_768_hi : Nat := 1552518092300708935148979488462502555260026995805385648327155817433230088912363301714940532867531581309483518910917184212227781825788409326533063628457755358921922220950922399281589040347241777344459351171762393172690633504818434340
private abbrev R80_768_lo : Nat := 1552518092300708935148979488462502555257756850503200165281606246826010537333127269365913953798997749849865390246018734774810026825701091281151122699088175751941661493875152914794207932917043140943554692630588682259799049347128171479
private abbrev R80_768_hi : Nat := 1552518092300708935148979488462502555257756850503200165281606246826010537333127269365913953798997749849865390246018734774810026825701091281151122699088175751941661493875152914794207932917043140943556436381572989128085455446831636271
private abbrev R81_768_lo : Nat := 1552518092300708935148979488462502555257414495645874985899493191033351334972109797917401614125276843270591001656689732141219550686796259693918566360148118070310494385909570732026418579851450407368040245608152420680694778487735720416
private abbrev R81_768_hi : Nat := 1552518092300708935148979488462502555257414495645874985899493191033351334972109797917401614125276843270591001656689732141219550686796259693918566360148118070310494385909570732026418579851450407368045963611751365833875625207478237167
private abbrev R82_768_lo : Nat := 1552518092300708935148979488462502555257228371974021790521165093818710155047394241241495084972055576738248390931836621240586091495878190861187149079045040525322914667415279396310326230216944402311137925637667336173200396145904236693
private abbrev R82_768_hi : Nat := 1552518092300708935148979488462502555257228371974021790521165093818710155047394241241495084972055576738248390931836621240586091495878190861187149079045040525322914667415279396310326230216944402311145387392250588194667648965350218237
private abbrev R83_768_lo : Nat := 1552518092300708935148979488462502555257072140788549806517380135240692132611092401963563968034455320090486034062011247085599366787271843145184868946651206299947087106080898804816998694650208367725038124417986669435725321484943605008
private abbrev R83_768_hi : Nat := 1552518092300708935148979488462502555257072140788549806517380135240692132611092401963563968034455320090486034062011247085599366787271843145184868946651206299947087106080898804816998694650208367725051304176168866610373421024132103304
private abbrev R84_768_lo : Nat := 1552518092300708935148979488462502555257042248302168595142836996604068975122678706879029794226059495025319031231054089033212006337294527040871735664165510867809458407112581373757384993097420025249878066800617328018126654155983739258
private abbrev R84_768_hi : Nat := 1552518092300708935148979488462502555257042248302168595142836996604068975122678706879029794226059495025319031231054089033212006337294527040871735664165510867809458407112581373757384993097420025249898708313382777214242006514618219099
private abbrev R85_768_lo : Nat := 1552518092300708935148979488462502555256915909603077822513595176662674110174790578407306843192154782876617734490961095144667983875999078052026770211595153107532376662196309839678721766939166121348446617745601106577918370478498870890
private abbrev R85_768_hi : Nat := 1552518092300708935148979488462502555256915909603077822513595176662674110174790578407306843192154782876617734490961095144667983875999078052026770211595153107532376662196309839678721766939166121348480439016548752948681822376321849028
private abbrev R86_768_lo : Nat := 1552518092300708935148979488462502555256892785870262538270121303420953187680610240089695436516336746311161951841884562503128419390092063505557718484334435113095696146785794761646666253506426367201877150846196882322848616280442643524
private abbrev R86_768_hi : Nat := 1552518092300708935148979488462502555256892785870262538270121303420953187680610240089695436516336746311161951841884562503128419390092063505557718484334435113095696146785794761646666253506426367202066898713700563372781228128192014056
private abbrev R87_768_lo : Nat := 1552518092300708935148979488462502555256888834588814113989318115083065170197857163145838955106703588323216348819569951414346768279687382644066260294139761952922840002770423301316751456635520429348366245630599371687905408576263628674
private abbrev R87_768_hi : Nat := 1552518092300708935148979488462502555256888834588814113989318115083065170197857163145838955106703588323216348819569951414346768279687382644066260294139761952922840002770423301316751456635520429349159058371561742258399307865084088941
private abbrev R88_768_lo : Nat := 1552518092300708935148979488462502555256887150926027532569589149306924752657649686450546044749521702101575421617899640663152459061943051017521954643279121755001342453101498730990929791184853172924946880188238018025242459638778675056
private abbrev R88_768_hi : Nat := 1552518092300708935148979488462502555256887150926027532569589149306924752657649686450546044749521702101575421617899640663152459061943051017521954643279121755001342453101498730990929791184853172926722253537666440216162870064168966123
private abbrev R89_768_lo : Nat := 1552518092300708935148979488462502555256886566970152271128243892521317570255311562904872538630454813123995980474061350472232478684529507594517393397724047248776427164734851135342057638622893915695919556709132432762196470048055453487
private abbrev R89_768_hi : Nat := 1552518092300708935148979488462502555256886566970152271128243892521317570255311562904872538630454813123995980474061350472232478684529507594517393397724047248776427164734851135342057638622893915700263116148951647714531190187656495889
private abbrev R90_768_lo : Nat := 1552518092300708935148979488462502555256886051219116212591205440316391517519780333302338888186884049044731853787772587555904423030809238583576524696352079671048619994986016827204317958595880969587013140546488215233706560175439727372
private abbrev R90_768_hi : Nat := 1552518092300708935148979488462502555256886051219116212591205440316391517519780333302338888186884049044731853787772587555904423030809238583576524696352079671048619994986016827204317958595880969597475632775555067329296410880032103244
private abbrev R91_768_lo : Nat := 1552518092300708935148979488462502555256886021331438647893789455875868532920856411361413496869015174497575452413113737006488637600627190605844097446144240763643297036214464174357234948216342252405990931212157496172102532237998771475
private abbrev R91_768_hi : Nat := 1552518092300708935148979488462502555256886021331438647893789455875868532920856411361413496869015174497575452413113737006488637600627190605844097446144240763643297036214464174357234948216342252577734366317046344653874863651077827830
private abbrev R92_768_lo : Nat := 1552518092300708935148979488462502555256886017501179918553306097517850875643944133058057855135143221131184054411250336511497153965538200484239925194018451923741907774673361132591592054821305881508090407733844408890249294225579672568
private abbrev R92_768_hi : Nat := 1552518092300708935148979488462502555256886017501179918553306097517850875643944133058057855135143221131184054411250336511497153965538200484239925194018451923741907774673361132591592054821305882892500380802022048840017796234804499281
private abbrev R93_768_lo : Nat := 1552518092300708935148979488462502555256886017486605573751248860957869303345183944089619028603160313728948248927553095824560860506329913503962463384101899208953945881022254216172802331512907787149946805240330666898680272500663467837
private abbrev R93_768_hi : Nat := 1552518092300708935148979488462502555256886017486605573751248860957869303345183944089619028603160313728948248927553095824560860506329913503962463384101899208953945881022254216172802331512907801165789971026995914878137624005990791323
private abbrev R94_768_lo : Nat := 1552518092300708935148979488462502555256886017131270955941109274586032524985137075299317235357156845616653760513230183998056536567495505024968460406205307905111865964095127747745662990193414771568730138038562870874891424138147197446
private abbrev R94_768_hi : Nat := 1552518092300708935148979488462502555256886017131270955941109274586032524985137075299317235357156845616653760513230183998056536567495505024968460406205307905111865964095127747745662990193414786968983276893405758804117277652699347646
private abbrev R95_768_lo : Nat := 1552518092300708935148979488462502555256886017122246953699817946958329995876179219878648365348053291537377358689032662499789043737951021013485769226235808395841775279040391837562961111461027724359386798581266308065305092050281811131
private abbrev R95_768_hi : Nat := 1552518092300708935148979488462502555256886017122246953699817946958329995876179219878648365348053291537377358689032662499789043737951021013485769226235808395841775279040391837562961111461028123381558435739003754275408781419412889618
private abbrev R96_768_lo : Nat := 1552518092300708935148979488462502555256886017120170270819577456721474438605532408203777322318298538573944972393109654611279639130872851148157604588658800799022642762276187392254194501568948822671625846610955409506114391355663066785
private abbrev R96_768_hi : Nat := 1552518092300708935148979488462502555256886017120170270819577456721474438605532408203777322318298538573944972393109654611279639130872851148157604588658800799022642762276187392254194501568949636116222259781273189855547623608477373960
private abbrev R97_768_lo : Nat := 1552518092300708935148979488462502555256886017118773294019292528262906509957023698005749451858396584469137216801134096308436549194411169205730110250248990563186701689252374602937533211025175591866076988322104425067626557243075144938
private abbrev R97_768_hi : Nat := 1552518092300708935148979488462502555256886017118773294019292528262906509957023698005749451858396584469137216801134096308436549194411169205730110250248990563186701689252374602937533211025176804332845038650159651627163478865020530601
private abbrev R98_768_lo : Nat := 1552518092300708935148979488462502555256886017118093587939336966484618881334885596528906279288546563427921910447785088428293972129903431021597731993359822939774855946577643827951131944924995742256616567787611139848153830809405677941
private abbrev R98_768_hi : Nat := 1552518092300708935148979488462502555256886017118093587939336966484618881334885596528906279288546563427921910447785088428293972129903431021597731993359822939774855946577643827951131944924997768167981031285984146757123984684165370780
private abbrev R99_768_lo : Nat := 1552518092300708935148979488462502555256886017117376317219007599804338581308514987807721581398495887382969187515263333454975156155732683796582931754384756507781042859071714448604193779757677717308872871962224986344574203108140978718
private abbrev R99_768_hi : Nat := 1552518092300708935148979488462502555256886017117376317219007599804338581308514987807721581398495887382969187515263333454975156155732683796582931754384756507781042859071714448604193779757680955687005385788653219813081278604846057221
private abbrev R100_768_lo : Nat := 1552518092300708935148979488462502555256886017116734175779425842928043624090609393575219934148847414089396994663267525648400934408525401595834490939512784794164203396072131983605601104997895258617028184392144913946170955943179446846
private abbrev R100_768_hi : Nat := 1552518092300708935148979488462502555256886017116734175779425842928043624090609393575219934148847414089396994663267525648400934408525401595834490939512784794164203396072131983605601104997903761284657675543374387792155260811349296692
private abbrev R101_768_lo : Nat := 1552518092300708935148979488462502555256886017116700153692279111568470496032329857409574125634878896276200522069879089433246216021568104655255711500860814415892815060088912920094992441070125613771295192616024513377431720143519858921
private abbrev R101_768_hi : Nat := 1552518092300708935148979488462502555256886017116700153692279111568470496032329857409574125634878896276200522069879089433246216021568104655255711500860814415892815060088912920094992441070281900166758547164583276073656283267282234653
private abbrev R102_768_lo : Nat := 1552518092300708935148979488462502555256886017116698750247155107503848190631079682788262766086523230419703972798528997513708581981231897957935488360166679608869136428636704981008614478155754541904370284235783606530950864461684856571
private abbrev R102_768_hi : Nat := 1552518092300708935148979488462502555256886017116698750247155107503848190631079682788262766086523230419703972798528997513708581981231897957935488360166679608869136428636704981008614478157325908526633320872600707339180800567478463738
private abbrev R103_768_lo : Nat := 1552518092300708935148979488462502555256886017116698014584176042090673258087627060952189768377002143805050569274957756813161423062864277744042873920509117327913170020647000328775497515255281576785138285979614019477757250905159295163
private abbrev R103_768_hi : Nat := 1552518092300708935148979488462502555256886017116698014584176042090673258087627060952189768377002143805050569274957756813161423062864277744042873920509117327913170020647000328775497515257009229802864677164989882982211750134715278063
private abbrev R104_768_lo : Nat := 1552518092300708935148979488462502555256886017116697346802031103439225885229829508166951406538167564564476109686688909591371612401229353068396192915983653263368952896611267734303890632058316351408049334483118114855933249291374931974
private abbrev R104_768_hi : Nat := 1552518092300708935148979488462502555256886017116697346802031103439225885229829508166951406538167564564476109686688909591371612401229353068396192915983653263368952896611267734303890632061615371048038762305311079168617684626724522042
private abbrev R105_768_lo : Nat := 1552518092300708935148979488462502555256886017116697278921196976677498325544174439116116770667481057190745760734885473570812746375821768742623902631556209163775230071186596567785826234653612860299710992119422317883354009452008013334
private abbrev R105_768_hi : Nat := 1552518092300708935148979488462502555256886017116697278921196976677498325544174439116116770667481057190745760734885473570812746375821768742623902631556209163775230071186596567785826234658639532957426811126991145700492944016913586303
private abbrev R106_768_lo : Nat := 1552518092300708935148979488462502555256886017116696679019886164787778512372031955381713044699332985324188882173402215194286695308747038339122665161243770452821894596256346538940114097391090419901256866164111371945350686485577856828
private abbrev R106_768_hi : Nat := 1552518092300708935148979488462502555256886017116696679019886164787778512372031955381713044699332985324188882173402215194286695308747038339122665161243770452821894596256346538940114097399416112198962112993873164075174056385833019866
private abbrev R107_768_lo : Nat := 1552518092300708935148979488462502555256886017116696667993689835821950288373278817658605047831302490827306178254004294973056873475133632756743219772830552965179197513050383060660610932586861131155926477835347049223248594514390576017
private abbrev R107_768_hi : Nat := 1552518092300708935148979488462502555256886017116696667993689835821950288373278817658605047831302490827306178254004294973056873475133632756743219772830552965179197513050383060660610932666819034492989518310772006208797858181592616329
private abbrev R108_768_lo : Nat := 1552518092300708935148979488462502555256886017116696622165248366991879176685130024053986405696676972447370030827097050810222873648109228628552409749210420254360846237884542319077857646144170160001039523241805710957684093718649706960
private abbrev R108_768_hi : Nat := 1552518092300708935148979488462502555256886017116696622165248366991879176685130024053986405696676972447370030827097050810222873648109228628552409749210420254360846237884542319077857646232453755635807810546992460073056727286106910311
private abbrev R109_768_lo : Nat := 1552518092300708935148979488462502555256886017116696612862708190992809168379513129043065063491150018342893833300383629413486650544418405481267228814136437106864100146469688156099148132325011774575775939100660956267585188616821425981
private abbrev R109_768_hi : Nat := 1552518092300708935148979488462502555256886017116696612862708190992809168379513129043065063491150018342893833300383629413486650544418405481267228814136437106864100146469688156099148132846387656086680416102019658829997620121309483049
private abbrev R110_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611823311449191329882526312567780866477721655730092933381944571171733208347407369408374375416841591278231867860541693726304375406390758190024031198101220793851640212532966453975516
private abbrev R110_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611823311449191329882526312567780866477721655730092933381944571171733208347407369408374375416841591278231867860541693726304375406393974728908731393250534132816130059755560839521276
private abbrev R111_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611494189368662251308699641766143088925705131514058002530190874161378073343141125894108740060091564361144133571385997630288037011044459894058755283199148641242015277610946408068387
private abbrev R111_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611494189368662251308699641766143088925705131514058002530190874161378073343141125894108740060091564361144133571385997630288037011051414347709666577974776677873557384487639667216976
private abbrev R112_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611468174118555129526513047687968655960845170693985418582375541658422571237360987315071800954541561787112474948184049893776033828721413679663209373169289095774803433057114434154005
private abbrev R112_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611468174118555129526513047687968655960845170693985418582375541658422571237360987315071800954541561787112474948184049893776033828731584672198820863094230471370835387156402078848355
private abbrev R113_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611165067288133172734872970964505311373688607298023071678506948540115908987209489175008040742280058575907930837727010542882830954091070230576258864613680007814069053866084599788449
private abbrev R113_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611165067288133172734872970964505311373688607298023071678506948540115908987209489175008040742280058575907930837727010542882830954108195676762781649314249420041643114842065503631389
private abbrev R114_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611155991117269668140273918749875460382525640853114411208625554365234663564158780591606034096359257791464122063068096220753296999849767993923665702535790322156508810273705114375850
private abbrev R114_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611155991117269668140273918749875460382525640853114411208625554365234663564158780591606034096359257791464122063068096220753297000065444340697550608867564644483429496084763605185481
private abbrev R115_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611148128208889555547285429100960729399991612922859148200578426220592505378379237182404825525345187401324339960462101664764946690012822121500166912716255339065707331129182745389802
private abbrev R115_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611148128208889555547285429100960729399991612922859148200578426220592505378379237182404825525345187401324339960462101664764946690245623914460574603748599073620202077916222140042374
private abbrev R116_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611146914946406163545674866535245609391362674408205750738744213250525761417137630945224643126779105078953966211003072540799383452068218134524500833755769029478851551834190686949143
private abbrev R116_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611146914946406163545674866535245609391362674408205750738744213250525761417137630945224643126779105078953966211003072540799383452516696274258793431119887086360266984432288572411347
private abbrev R117_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611140265300509442954296939452045998417457584992603885192531337898564009893688111170943698687138982432261807737489165093135512769167701883609943101773914412385372008988344754249027
private abbrev R117_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611140265300509442954296939452045998417457584992603885192531337898564009893688111170943698687138982432261807737489165093135512769848981816304643390170376203821282188373482034363804
private abbrev R118_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139635371505811536011491140954889339589043320285365967738955341083552524352350860661785604081121820309828004699212181076703572320435223160135466398028625413608717545680617517209
private abbrev R118_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139635371505811536011491140954889339589043320285365967738955341083552524352350860661785604081121820309828004699212181076703576856592959062629794140917430910485226454602183668076
private abbrev R119_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139098633549921787646710942797976555936791307934128718447689108616135069138329170723350836689117713040485621285841238001855956179683058371943551332354938288776875628006298963553
private abbrev R119_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139098633549921787646710942797976555936791307934128718447689108616135069138329170723350836689117713040485621285841238001855965933278462871632495214594340718440072830986711380065
private abbrev R120_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139076225219361516487482463349711574291305360481674114732258815154148738665046362495250330198655602813515386439901074710411204742025206842434140745724874387675815082662087664910
private abbrev R120_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139076225219361516487482463349711574291305360481674114732258815154148738665046362495250330198655602813515386439901074710411326321327796741195795075486509040510690427348602813922
private abbrev R121_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139074446356611223845605365779143390474132425402942334412561366319051110592702483052426537031842202206820240513596267978395172985199165592363608198163667279123619259087765901528
private abbrev R121_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139074446356611223845605365779143390474132425402942334412561366319051110592702483052426537031842202206820240513596267978395304318097159990814206410164704361621691806754693467053
private abbrev R122_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139053816888801245328253983901446592645819413029219511016828522015593923089126578629245490737030717872885005522809437840860888216778684038540185309835867251413996310682292414734
private abbrev R122_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139053816888801245328253983901446592645819413029219511016828522015593923089126578629245490737030717872885005522809437840861141128979268335752437851598538986746944203035735129272
private abbrev R123_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139053100003607712143080194932325184668057204458160970576191980456859691641122574131868684191349185237160566576163787875514283559921591315577013232900418291120516533948818764158
private abbrev R123_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139053100003607712143080194932325184668057204458160970576191980456859691641122574131868684191349185237160566576163787875517449839226597280574641946053516197613963789857058904140
private abbrev R124_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052754911244485871550675299999816806408686521546271137767614764415436539272251912007348551498922857268017720059957737778819680565649692040341227455987370027806911234012809910
private abbrev R124_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052754911244485871550675299999816806408686521546271137767614764415436539272251912007348551498922857268017720059957737782238872071239954250222482371757011854202059495695664431
private abbrev R125_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052383118414178957906405963203776690294995887102430135555438898456486532364328184876820198497962862541002243766243760566019003999251126693658819164900585734881770513990294397
private abbrev R125_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052383118414178957906405963203776690294995887102430135555438898456486532364328184876820198497962862541002243766243760572604474809847353901168787233768134054724174683913288901
private abbrev R126_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052064726518033328491636035349081083111650648316872260918883379757046821279982381032336547315514405194023929582453429588775181308266874036907668982121734325609981800632746447
private abbrev R126_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052064726518033328491636035349081083111650648316872260918883379757046821279982381032336547315514405194023929582453429605365314435049590661808860035626472791689938402161589977
private abbrev R127_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052062712809211252529409509555709636712923513152731370101716815395483260227538856651506798399457776345519318023370539084961195664098471770229581871135380617262606860028678368
private abbrev R127_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052062712809211252529409509555709636712923513152731370101716815395483260227538856651506798399457776345519318023370539290628263996087298476553842582059790530064490248297795233
private abbrev R128_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052040039759774762339112856671780275045205085651871587948239770533111584965277491806529317467861630566750954944390614779622097078383855869197790481681513292149000995036729490
private abbrev R128_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052040039759774762339112856671780275045205085651871587948239770533111584965277491806529317467861630566750954944390615001879298537155399200423242246110661671030840984834689886
private abbrev R129_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038548303346340982691200035252279928197891183040680295718043056924255859250606006650530552306090461389316684803355751810002814744951937748446377430561960389121752200885028
private abbrev R129_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038548303346340982691200035252279928197891183040680295718043056924255859250606006650530552306090461389316684803358624563488651992298618778128261504752419773085018045526646
private abbrev R130_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038473002593798521698249201249921200045263565941638454305259877077971638773786151351404697679586262114380182096900643788679820972655577531526945327420461799521202830156100
private abbrev R130_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038473002593798521698249201249921200045263565941638454305259877077971638773786151351404697679586262114380182096909484306338791486238951846024361979140218833250990162041351
private abbrev R131_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038101351705228837879281712411187374630578104829738972485989351426306657093003665672521790405101566175063908885378075050932797244999071222679730978425626890225509517172422
private abbrev R131_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038101351705228837879281712411187374630578104829738972485989351426306657093003665672521790405101566175063908885389788322077605005929126566859031704335843307918562693699292
private abbrev R132_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038096498831086216733495031238127559282125480446429247241343977846605320324523906156987326399417046613997884004934013073506355131073705863376556317592362131950125620697340
private abbrev R132_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038096498831086216733495031238127559282125480446429247241343977846605320324523906156987326399417046613997884005001419946889364449307356898770476598863201254145178835216942
private abbrev R133_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038030903826828998032117559581888461826403112114006856317851545159745231376298936119728467432541012605483581114638677429698732485071037084495442338223200929780975929877919
private abbrev R133_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038030903826828998032117559581888461826403112114006856317851545159745231376298936119728467432541012605483581114717797574226549564234743464068663345404256469669082320924392
private abbrev R134_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038028558593089520692481494815290144403788739080093093816308747730788198327072919909589676652030928111939259077317213213122905933022261407979388847178668327707836704086618
private abbrev R134_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038028558593089520692481494815290144403788739080093093816308747730788198327072919909589676652030928111939259078492302109895354359547801757398403228984285008336379393256843
private abbrev R135_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038028396186425854225966943175426963900564860764610893574748969009001144075576014091960863449320167934246394071806846300467111745133326952236899908745711754410461973084105
private abbrev R135_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038028396186425854225966943175426963900564860764610893574748969009001144075576014091960863449320167934246394073061055341767377250822573681229135297732383974927111053300804
private abbrev R136_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026213359350043352845430048691826981174366046179331314765950301831168820556853463786143366651461958257626952708600716283325135327319234041882218201528486354981164326788
private abbrev R136_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026213359350043352845430048691826981174366046179331314765950301831168820556853463786143366651461958257626955137898654356039067542106312453131988993817387500172933713713
private abbrev R137_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026122493134523694763220217342436855430564347860090192912066903982386338477489324995549765335854804353505394041219046888613082666948961092960893118873149248620790181578
private abbrev R137_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026122493134523694763220217342436855430564347860090192912066903982386338477489324995549765335854804353505429305599221206873639363214787842693073197589985797954641815228
private abbrev R138_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026070278453749735980746431664246226214212811853413075354159653954625767307087400277768641181251845524827646857604173171674967537276611320721201539652312950695671570466
private abbrev R138_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026070278453749735980746431664246226214212811853413075354159653954625767307087400277768641181251845524827719815662459880910013144595343231435332489374887194555144224692
private abbrev R139_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026064515832405145813616148835637610639389104391244186468102682250853478502354995615142313217749802639980786929176818909674635061999130443650090783398631337491323965332
private abbrev R139_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026064515832405145813616148835637610639389104391244186468102682250853478502354995615142313217749802639981041067731853355640328580221152925524663711283190618403593561661
private abbrev R140_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026056715307721476498008691657255093525311438159299962092228551747887103145833140265161338044863517119125359890119542015209164509695820067310253530423744958415098798979
private abbrev R140_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026056715307721476498008691657255093525311438159299962092228551747887103145833140265161338044863517119125686986732863170409903635236574459898957408030878483186841049535
private abbrev R141_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026052990589715965479355583178420379489741689466906408695988738843308900957059109523334584284117849096216887069675505291043005043142115437588726697254215203105525790965
private abbrev R141_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026052990589715965479355583178420379489741689466906408695988738843308900957059109523334584284117849096217795401457182047410176812445646704640707380353041533561279888407
private abbrev R142_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026052639501043318201054342957707290446803520619749291112594234149498930007500080641640050315554972615382863772823747053970204062475324167681613183118491864490249048218
private abbrev R142_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026052639501043318201054342957707290446803520619749291112594234149498930007500080641640050315554972615385007533000421721905286726623141094374278426923278050173499493659
private abbrev R143_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051303775049533609179649049359566993425899544288190789566084737924785340621857463805508164332970414343389299428351216787762591535289607367821597967237363700549541759
private abbrev R143_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051303775049533609179649049359566993425899544288190789566084737924785340621857463805508164332970414346441391386702641090017024986637801112467524870849879839554084643
private abbrev R144_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051235146352729087849382074854934275050845231120820779016215374259046210057922084977227901424552878018203205397725029219955524320214589501293672021791809972086471301
private abbrev R144_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051235146352729087849382074854934275050845231120820779016215374259046210057922084977227901424552878032555333407805394364055922273424291172542623441028060211355088279
private abbrev R145_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051021315073690852208675803151110668862785010298443216721449407780553521995736577128933271356529993269000467141001294525476771449399669873912471785947834163509501502
private abbrev R145_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026051021315073690852208675803151110668862785010298443216721449407780553521995736577128933271356529993286404687109433083971831602853957565289807350108796600541782661365
private abbrev R146_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050960631565511002528314176836403401550627978451340736816737919596089687832517723533323408489278046860344724712329811674096705818660785782622630221125780758300489735
private abbrev R146_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050960631565511002528314176836403401550627978451340736816737919596089687832517723533323408489278046944313732596137334603616429390102069117451094931757096510661746166
private abbrev R147_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050957753564693479009433017631707060359606759736302971560186403930351150888547042411758612728020649995426289265269292454162600649548855623899916087221755702485545587
private abbrev R147_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050957753564693479009433017631707060359606759736302971560186403930351150888547042411758612728020650684582572304161265336675220625637017718422512095121048099648756899
private abbrev R148_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050955564377703854397289987851174291678751915846110971428131559780552928388248562796753074858717958439748662146370412816044590900351133385574707046619490637273815063
private abbrev R148_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050955564377703854397289987851174291678751915846110971428131559780552928388248562796753074858717959212873953069069908628076934447880578814925767765150098786798282807
private abbrev R149_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050954875563875955490551858427010719168585541021265206303634888264612613944581696422033338049272038718855258866752650134014328192848472967646194767488619567961239279
private abbrev R149_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050954875563875955490551858427010719168585541021265206303634888264612613944581696422033338049272040181136832828344118828559291716466080491519851493918520114648918336
private abbrev R150_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050953375190714229785146958070641522997897071955918971296076715630754705887953170127850973057714010370775114058772388187774200744862879467171889484609068434252519632
private abbrev R150_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050953375190714229785146958070641522997897071955918971296076715630754705887953170127850973057714012606181978943063352694351507816009932420396606929569577130464666434
private abbrev R151_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952809122392258770337470154520001638086416546727910930144873716791670613582930955691802231951919311296031718522009097783890540661286515729078176496313919401872307
private abbrev R151_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952809122392258770337470154520001638086416546727910930144873716791670613582930955691802231951927479798200332986371312060775277720052899276887237807740554725991771
private abbrev R152_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952761463184590325503750530431267246118474877645447503252567620868310041474763827550283382397496251131480761764553345394059745178945447138361593602364806523520460
private abbrev R152_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952761463184590325503750530431267246118474877645447503252567620868310041474763827550283382397539329049188718377328923355790501619830318102124345120006679356264583
private abbrev R153_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952734036093999323242548270566684879698638800155669598472350210737752016395439864323122429504053160937045946566717791884944867161372512895518451747604779645736323
private abbrev R153_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952734036093999323242548270566684879698638800155669598472350210737752016395439864323122429504104407356922517643855584123560360661023767407090264576673287802599911
private abbrev R154_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952713803976921880670030906342532854150533208562984076360261524944949469366598162451344743883122321782387913497148996889201428365895995297991254291358924400544277
private abbrev R154_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952713803976921880670030906342532854150533208562984076360261524944949469366598162451344743883216646119972441187062367089547678306432120773325818638069305390151989
private abbrev R155_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952706609003408320981346010702102513278802722665891693692132800607193991316116385628349226293259459672013160542495577286750897580874519628078211856459888112500481
private abbrev R155_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952706609003408320981346010702102513278802722665891693692132800607193991316116385628349226293405030429474259309546739725712641021061899614984589032238777258971782
private abbrev R156_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952693571859844438097513542118380828602427616970298554248172839152146922337756724240624192054398916688438256313576152729865813846736279126715551127312498727808154
private abbrev R156_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952693571859844438097513542118380828602427616970298554248172839152146922337756724240624192054638811783483882770540685369173807227459784588956492649801768863887168
private abbrev R157_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952692219056381201603976219421241831535341750871706928355875351931683035215152932015286858842880072789384026887257102881635584869152523705050847225281226991728407
private abbrev R157_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952692219056381201603976219421241831535341750871706928355875351931683035215152932015286858843505433736936378568237330599213315070786914616439107446038656410357737
private abbrev R158_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952687729689794114902365969175089484797782997171797797472341602034855331409878828315838356965726178736666489544989727044738145488217975535704874436196466756047406
private abbrev R158_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952687729689794114902365969175089484797782997171797797472341602034855331409878828315838356966591434779264467682934487401623869070575871909334076179443166310755751
private abbrev R159_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686807842528255629826928632685843266998286477340424786685403049827486724737774901737096386817771154660013643609197771995409711579614206104903221813474719048211
private abbrev R159_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686807842528255629826928632685843266998286477340424786685403049827486724737774901737096390904156272604277876368466917116034242645590612009970415557702356510922
private abbrev R160_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686436821201983239371122710883418188879530959395037852417737328547204097490626745252250495903339701559223597305183748282452943731055222578449527984850523608386
private abbrev R160_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686436821201983239371122710883418188879530959395037852417737328547204097490626745252250509027751097989994433527751540530050119286880813922852852464232990704865
private abbrev R161_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686388298430521816029595002155330059721487274018360880070045450737168053228675901272403045891262545030959100790613936787876278958312380512801762793633431323339
private abbrev R161_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686388298430521816029595002155330059721487274018360880070045450737168053228675901272403141848527437990619187107857627641681038915067925828692227893538338461404
private abbrev R162_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686379760703766203366380089859206543757749955334091352288084146818585267722453143641744183383879607515007683298512582307628184941788049428762656435249460835907
private abbrev R162_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686379760703766203366380089859206543757749955334091352288084146818585267722453143641744676294615468744078951107298828824249160281391367352618306414156463622712
private abbrev R163_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686379675311858432416394166429173620539630627634601563338137453455745111886440013733326534382322318721353248220922428337801885077631497738045734570054328505796
private abbrev R163_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686379675311858432416394166429173620539630627634601563338137453455745111886440013733328109071794795368227137964524858741469571053196996825503149606680244004277
private abbrev R164_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376971722786179778632401380520653915250400905661368994061507754284443111054311047467129203557739673613253009504117435910193882673287839144701529928354386330
private abbrev R164_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376971722786179778632401380520653915250400905661368994061507754284443111054311047469196803766077549558410561892794356198855197842104850457766545461272671617
private abbrev R165_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376942770809762016844616668120077559812141250928316939843265844860125134019856666425873299216484239206918247198429962082469849184410556263849396458964913947
private abbrev R165_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376942770809762016844616668120077559812141250928316939843265844860125134019856666493611195355772916325849667238521814987317910152054005739344930138265541613
private abbrev R166_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376915282854826590434262662888307052569332860904632098333056300868605252075635520176920469878757670452722729850344497798905282496890423159179035586556277197
private abbrev R166_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376915282854826590434262662888307052569332860904632098333056300868605252075635520246725966226384223516811702279113270992414658633350883947739584798775190151
private abbrev R167_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376913818833344255056831955719501204373881596195264885625023935435807156985402285383089702667094948070182573737062499355254761938971430490939555759190037087
private abbrev R167_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376913818833344255056831955719501204373881596195264885625023935435807156985402285520633095154010178253202966205923125453612199043075340754995638650709577708
private abbrev R168_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376887794899891164023908657656536545326524470880947256822846756877085370131414373860716429658602982019123113892800759553318108749541757326603492710136147922
private abbrev R168_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376887794899891164023908657656536545326524470880947256822846756877085370131414374068065318493144765266232478790430158845184921990106128379220124813874601498
private abbrev R169_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376887466446662218263079226680995936855758831426655056880441357645441445361204057837873035959529773708690045123364173115951631586914815085157747107237368827
private abbrev R169_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376887466446662218263079226680995936855758831426655056880441357645441445361204061707696427468197102339679005749553986467911707021177404296313207866049073817
private abbrev R170_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886659331637774407307381463271305601838845625872244057219790675931199811391451357474737968606527990408676312804791474839840897820460508519121551867892274
private abbrev R170_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886659331637774407307381463271305601838845625872244057219790675931199811391455434647018311815639868507001836624004118666729572647420772291214414418050841
private abbrev R171_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886481086975380980590933754374111443461913063778457053225159950509671050573109147296605287250617001508017146086353762896563608355642473895856007674634089
private abbrev R171_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886481086975380980590933754374111443461913063778457053225159950509671050573125248636837825545281266791954343733805046337305067099112476367595354136814781
private abbrev R172_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886358914504669739081414929984476977061431841475418180398253663486407792607479269110994401228069104479397102859384509953263800741608372345934260626543431
private abbrev R172_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886358914504669739081414929984476977061431841475418180398253663486407792607515548963739821026509513145597021973499720661635393055508641061505816101063383
private abbrev R173_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886340906496175517573611543105212213520784714301586725305848854514007293441227424752780318019250163016183670128850502664961688076261863120758642345300613
private abbrev R173_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886340906496175517573611543105212213520784714301586725305848854514007293441424925356739955306116471631120463346877839647561108389233209170355766180081066
private abbrev R174_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886338858329975996890092819235446812166274756032332959415338843032943288086907827307466364453366169859510713609342690814273403765258020278022622814885982
private abbrev R174_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886338858329975996890092819235446812166274756032332959415338843032943288087339108368131058825539195755584219159512575487843836705100981092788425958966841
private abbrev R175_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886332926575028167161469211600462532427716129849297880704901455768339046535027520839625269516071073837941895184878167394606304350364875670972237586417879
private abbrev R175_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886332926575028167161469211600462532427716129849297880704901455768339046535656302504249601175110408348952193953075389050776157603179182535335164565279192
private abbrev R176_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886332713831377434839536647626150608102744881224571661743808808589751272023356533159645608107427900369871538719358522340625231020975305893541165878521161
private abbrev R176_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886332713831377434839536647626150608102744881224571661743808808589751272025674159214183297456718929798975940574120071982705223719261187301395749959185960
private abbrev R177_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886331091152479378799883051705009055398177420204770333775484091465862815690492566080417992657747263860889077785598016025462009606612153475688177369863056
private abbrev R177_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886331091152479378799883051705009055398177420204770333775484091465862815693438973799580013666077627801003778408556787323711855557712341747905688429389169
private abbrev R178_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886331011882171576264076135831655213502974892226761910055067631161049075924958378402813664615459627614783031558192632270412208210671198462740651387330492
private abbrev R178_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886331011882171576264076135831655213502974892226761910055067631161049075950847266210647522031393568564805038396624352298490968517758586048335323944204196
private abbrev R179_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330957679136449013757403604050972968408699558052538534807904592088780920784504324746491469444205511306139001262238554473519336134316669655549962146481
private abbrev R179_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330957679136449013757403604050972968408699558052538534807904592088780949619799851742369893708510401442846462652729880802125594321892527467733578546299
private abbrev R180_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330932611863773728269219958301371607772364248753486334651170856235336156477783006047315568889104704525427975209583034926178115313494166184161742993258
private abbrev R180_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330932611863773728269219958301371607772364248753486334651170856235336211201966340877051409087350544684142275031794389333544680588457609591017916266781
private abbrev R181_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330903476101321763438671376446732433842506889343167014548178023128485890721742438845460909387232009707465403179818724330163551294899180564465611887650
private abbrev R181_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330903476101321763438671376446732433842506889343167014548178023128485974281221300671075173849782740002887164392521405066136374757438481783505401560992
private abbrev R182_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330882477318423157292852666802168886499693630155381934337703384528446570193749314657206920464517149678365881654820832138825797674194106595069869355420
private abbrev R182_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330882477318423157292852666802168886499693630155381934337703384528446792036890373138171289587864450427923703902437548018138009874236152440005621975628
private abbrev R183_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330879065162661687384481759816505554081374588675564294870623439608052225335626929872558271123100338352587781326161509627389750649801008442872058649980
private abbrev R183_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330879065162661687384481759816505554081374588675564294870623439608053639953952142583958750325734873145356476024564485639235847312592584731526364044571
private abbrev R184_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878539314331900688888492085922001248475578366685051462628470530371817305263189009579517938916499642657462721242906140188346693113226874416168459620
private abbrev R184_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878539314331900688888492085922001248475578366685051462628470530380526858355523758946762278071009148827453159277478090577138869904730451277753447375
private abbrev R185_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878412734234573692477952872550913869854597062713109514702523331355496739871585957928709260385307446387628727763934264204645790434227085127999329068
private abbrev R185_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878412734234573692477952872550913869854597062713109514702523331400459123658472416165410158792389770006275616339770027994703337183321258090229662435
private abbrev R186_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878410429924741203211160297067259346936016752941312395106680670515643818280613484809029581921071082422288547998656129168503392924340939116854464355
private abbrev R186_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878410429924741203211160297067259346936016752941312395106680672008112036340201355987403568509297268007626309035808284629194612435952223732040453222
private abbrev R187_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878409531678047187031093672678541588325723645060113507377736537421634945600093197995601934467240379842144217336017231563930398373696646244860142239
private abbrev R187_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878409531678047187031093672678541588325723645060113507377736540451533765506155398589050806050775074631466627986157306275370384146013388437462453341
private abbrev R188_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878409023861602730124434345972322582627729551050714163239782139694938565677212639672627780920051009266855007765835169428327932079817902208426436085
private abbrev R188_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878409023861602730124434345972322582627729551050714163239782147247204423548924912037899510675346584430837590103267474311899123136062671208817047157
private abbrev R189_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408946032672848120982726154793458957275124252414191991251920803565092566683389944453119091996365524050980965207365171166271585647707971955353346
private abbrev R189_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408946032672848120982726154793458957275124252414191991251946490261486087882407633717179941417785805321138627644354533319830526698757165729497665
private abbrev R190_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408906475407832491182316948602329842034470913114362692817468245858218793785208059760506528898503208471789161324994640061165154766372926768423554
private abbrev R190_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408906475407832491182316948602329842034470913114362692817501484820470186696498114296297133615498653724529161194288885785915152062191120933178946
private abbrev R191_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408868203742966117531106337264335286820697454114220742721694359925761584441867851006727508646150518888679213676903539325475110443696391773262167
private abbrev R191_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408868203742966117531106337264335286820697454114220742721753285584406498552175594806578962784566245411576875983187147203784048790563779712161879
private abbrev R192_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408866918142816861381907742411200726793817573814533394382990001454951499688008485803833116379221619518723336952330603962636570169708990024783065
private abbrev R192_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408866918142816861381907742411200726793817573814533394383082166075847806709606284139475175234632791294360999127908457565695505812394572128438170
private abbrev R193_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408829932078099743879895725926340731606923995114078792625887235031052982187237587717157883676803327500985463437517679374526783302538995380441466
private abbrev R193_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408829932078099743879895725926340731606923995114078792626038325310594203319143129852651396670630225799520787919379140855894657292091965422996284
private abbrev R194_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408829635738488433055148491670298486014301045123600292558854761700756532627162324724203570624227931714917690145773474502198550761091870004493199
private abbrev R194_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408829635738488433055148491670298486014301045123600292563328544428348252474020844989157506300619154148079762295333711064925832100813583342238027
private abbrev R195_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828942817561798555444365329248417172667064804869944349833731783843934168192763577905927641469804762523687765628727599666376689282153702766080
private abbrev R195_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828942817561798555444365329248417172667064804869944354458604790976875146956825978353376311687925494221084397050425643761532018556837083065727
private abbrev R196_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828746719654500580906788902171749236432195152164792357304070871243520551219909338860092485021049800494452294542412768707960136143234459589269
private abbrev R196_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828746719654500580906788902171749236432195152164792375652472620234063334370616805156374172066634428748714338367743463720707463688997938233039
private abbrev R197_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828742334153772855025049671317261859890904129323248173078868905654216409403571667404279827907799083065258093635554998270433095804042940937091
private abbrev R197_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828742334153772855025049671317261859890904129323248214400545410768242954469049000444291872217089071271178812707914432391083080170253278524279
private abbrev R198_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828650863451215456578870304060658956585405837232988430178566641614482051726881188321350878089592327397327375824402964330060951976511617740603
private abbrev R198_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828650863451215456578870304060658956585405837232988489848644895719051379943065987657644609444466943857510138722093093463458263888485433971562
private abbrev R199_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828650238638490611508525823373026952523792649650819919033190899477430985095623774610298600572256826574308302859521260150133547089535743341737
private abbrev R199_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828650238638490611508525823373026952523792649650821213426510740787413422700981893712479003333913760444067042783373406072127081607196221779065
private abbrev R200_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828647102763212575767475553893803584105728001973611504027097081966273084001920144514422140041310165396572102748244939079194583290155423361420
private abbrev R200_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828647102763212575767475553893803584105728001973612858090495177380824849823463062952896274157841715726513605569787214134585429719789718029708
private abbrev R201_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646489762141541086458939247234928154113524157808494140466922027708616010970496326222547338996122880377876557322426776908887878852561957364
private abbrev R201_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646489762141541086458939247234928154113524157817912914175335825001648545586126059247754799842358729785633410428223031247500974318808404421
private abbrev R202_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646488557214435522426519758509482385795094122182970792121038304819018384525784522152685302350630578509485748499920802862881704374184265377
private abbrev R202_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646488557214435522426519758509482385795094122674101088356651178608476006081449077937607382886445077654344931543601083861609098253294180630
private abbrev R203_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646479155414836261163492694897025812433244426578680327151451988304594980909897153835205241741276247548786392970241296866380980574341825484
private abbrev R203_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646479155414836261163492694897025812433244427079229397095478659387085137081191442645334783123326596101402429119717832203721469919698187795
private abbrev R204_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646478917797591010167163848705916239247653837103433815686658143357977096043052225392129322416805368300338118752588602466551809505122460245
private abbrev R204_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646478917797591010167163848705916239247653841598956671474484385807355966969071091658087734009022655866125590992081166164003118147083273987
private abbrev R205_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646478188104975948127402052362689617300404976424010930718148741701693989961675967727382793363852036507923653122391410465280353025636403289
private abbrev R205_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646478188104975948127402052362689617300404981420082856450001655233563017058989122803470746338119672626327161511360509500072151012953579343
private abbrev R206_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477967328610006181848463941477946505291477200251490051376079241544931890495356379307479590720457096081240963925211021623798224845666411
private abbrev R206_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477967328610006181848463941477946505291501680062048766613975818399911205766842949617703080008289135482746759294170858242298816075184370
private abbrev R207_768_lo : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477952332665621416548443584118983833725433123164098562089029106464897372838844136448949086114216164847170300172578087530889763616606347
private abbrev R207_768_hi : Nat := 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477952332665621416548443584118983833725780836583846307272494714303634883952811196880030910411500834871759824307114834981696028147033828

set_option exponentiation.threshold 524288 in
private theorem c12_768_lo : 2 ^ 176251 * R12_768_lo ≤ 3 ^ 111202 * D768 := by decide
set_option exponentiation.threshold 524288 in
private theorem c12_768_hi : 3 ^ 111202 * D768 ≤ 2 ^ 176251 * R12_768_hi := by decide
set_option exponentiation.threshold 524288 in
private theorem c13_768_lo : 3 ^ 190537 * R13_768_lo ≤ 2 ^ 301994 * D768 := by decide
set_option exponentiation.threshold 524288 in
private theorem c13_768_hi : 2 ^ 301994 * D768 ≤ 3 ^ 190537 * R13_768_hi := by decide
private theorem c14_768_bounds :
    2 ^ 16785921 * R14_768_lo ≤ 3 ^ 10590737 * D768 ∧ 3 ^ 10590737 * D768 ≤ 2 ^ 16785921 * R14_768_hi := by
  exact cf_propagate_step_22d 2 3 111202 176251 190537 301994 10590737 16785921 55 D768
    R12_768_lo R12_768_hi R13_768_lo R13_768_hi R14_768_lo R14_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c12_768_lo c12_768_hi c13_768_lo c13_768_hi (by decide) (by decide)
private theorem c15_768_bounds :
    3 ^ 10781274 * R15_768_lo ≤ 2 ^ 17087915 * D768 ∧ 2 ^ 17087915 * D768 ≤ 3 ^ 10781274 * R15_768_hi := by
  exact cf_propagate_step_22d 3 2 301994 190537 16785921 10590737 17087915 10781274 1 D768
    R13_768_lo R13_768_hi R14_768_lo R14_768_hi R15_768_lo R15_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c13_768_lo c13_768_hi c14_768_bounds.1 c14_768_bounds.2 (by decide) (by decide)
private theorem c16_768_bounds :
    2 ^ 85137581 * R16_768_lo ≤ 3 ^ 53715833 * D768 ∧ 3 ^ 53715833 * D768 ≤ 2 ^ 85137581 * R16_768_hi := by
  exact cf_propagate_step_22d 2 3 10590737 16785921 10781274 17087915 53715833 85137581 4 D768
    R14_768_lo R14_768_hi R15_768_lo R15_768_hi R16_768_lo R16_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c14_768_bounds.1 c14_768_bounds.2 c15_768_bounds.1 c15_768_bounds.2 (by decide) (by decide)
private theorem c17_768_bounds :
    3 ^ 171928773 * R17_768_lo ≤ 2 ^ 272500658 * D768 ∧ 2 ^ 272500658 * D768 ≤ 3 ^ 171928773 * R17_768_hi := by
  exact cf_propagate_step_22d 3 2 17087915 10781274 85137581 53715833 272500658 171928773 3 D768
    R15_768_lo R15_768_hi R16_768_lo R16_768_hi R17_768_lo R17_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c15_768_bounds.1 c15_768_bounds.2 c16_768_bounds.1 c16_768_bounds.2 (by decide) (by decide)
private theorem c18_768_bounds :
    2 ^ 357638239 * R18_768_lo ≤ 3 ^ 225644606 * D768 ∧ 3 ^ 225644606 * D768 ≤ 2 ^ 357638239 * R18_768_hi := by
  exact cf_propagate_step_22d 2 3 53715833 85137581 171928773 272500658 225644606 357638239 1 D768
    R16_768_lo R16_768_hi R17_768_lo R17_768_hi R18_768_lo R18_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c16_768_bounds.1 c16_768_bounds.2 c17_768_bounds.1 c17_768_bounds.2 (by decide) (by decide)
private theorem c19_768_bounds :
    3 ^ 397573379 * R19_768_lo ≤ 2 ^ 630138897 * D768 ∧ 2 ^ 630138897 * D768 ≤ 3 ^ 397573379 * R19_768_hi := by
  exact cf_propagate_step_22d 3 2 272500658 171928773 357638239 225644606 630138897 397573379 1 D768
    R17_768_lo R17_768_hi R18_768_lo R18_768_hi R19_768_lo R19_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c17_768_bounds.1 c17_768_bounds.2 c18_768_bounds.1 c18_768_bounds.2 (by decide) (by decide)
private theorem c20_768_bounds :
    2 ^ 9809721694 * R20_768_lo ≤ 3 ^ 6189245291 * D768 ∧ 3 ^ 6189245291 * D768 ≤ 2 ^ 9809721694 * R20_768_hi := by
  exact cf_propagate_step_22d 2 3 225644606 357638239 397573379 630138897 6189245291 9809721694 15 D768
    R18_768_lo R18_768_hi R19_768_lo R19_768_hi R20_768_lo R20_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c18_768_bounds.1 c18_768_bounds.2 c19_768_bounds.1 c19_768_bounds.2 (by decide) (by decide)
private theorem c21_768_bounds :
    3 ^ 6586818670 * R21_768_lo ≤ 2 ^ 10439860591 * D768 ∧ 2 ^ 10439860591 * D768 ≤ 3 ^ 6586818670 * R21_768_hi := by
  exact cf_propagate_step_22d 3 2 630138897 397573379 9809721694 6189245291 10439860591 6586818670 1 D768
    R19_768_lo R19_768_hi R20_768_lo R20_768_hi R21_768_lo R21_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c19_768_bounds.1 c19_768_bounds.2 c20_768_bounds.1 c20_768_bounds.2 (by decide) (by decide)
private theorem c22_768_bounds :
    2 ^ 103768467013 * R22_768_lo ≤ 3 ^ 65470613321 * D768 ∧ 3 ^ 65470613321 * D768 ≤ 2 ^ 103768467013 * R22_768_hi := by
  exact cf_propagate_step_22d 2 3 6189245291 9809721694 6586818670 10439860591 65470613321 103768467013 9 D768
    R20_768_lo R20_768_hi R21_768_lo R21_768_hi R22_768_lo R22_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c20_768_bounds.1 c20_768_bounds.2 c21_768_bounds.1 c21_768_bounds.2 (by decide) (by decide)
private theorem c23_768_bounds :
    3 ^ 137528045312 * R23_768_lo ≤ 2 ^ 217976794617 * D768 ∧ 2 ^ 217976794617 * D768 ≤ 3 ^ 137528045312 * R23_768_hi := by
  exact cf_propagate_step_22d 3 2 10439860591 6586818670 103768467013 65470613321 217976794617 137528045312 2 D768
    R21_768_lo R21_768_hi R22_768_lo R22_768_hi R23_768_lo R23_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c21_768_bounds.1 c21_768_bounds.2 c22_768_bounds.1 c22_768_bounds.2 (by decide) (by decide)
private theorem c24_768_bounds :
    2 ^ 1193652440098 * R24_768_lo ≤ 3 ^ 753110839881 * D768 ∧ 3 ^ 753110839881 * D768 ≤ 2 ^ 1193652440098 * R24_768_hi := by
  exact cf_propagate_step_22d 2 3 65470613321 103768467013 137528045312 217976794617 753110839881 1193652440098 5 D768
    R22_768_lo R22_768_hi R23_768_lo R23_768_hi R24_768_lo R24_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c22_768_bounds.1 c22_768_bounds.2 c23_768_bounds.1 c23_768_bounds.2 (by decide) (by decide)
private theorem c25_768_bounds :
    3 ^ 5409303924479 * R25_768_lo ≤ 2 ^ 8573543875303 * D768 ∧ 2 ^ 8573543875303 * D768 ≤ 3 ^ 5409303924479 * R25_768_hi := by
  exact cf_propagate_step_22d 3 2 217976794617 137528045312 1193652440098 753110839881 8573543875303 5409303924479 7 D768
    R23_768_lo R23_768_hi R24_768_lo R24_768_hi R25_768_lo R25_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c23_768_bounds.1 c23_768_bounds.2 c24_768_bounds.1 c24_768_bounds.2 (by decide) (by decide)
private theorem c26_768_bounds :
    2 ^ 9767196315401 * R26_768_lo ≤ 3 ^ 6162414764360 * D768 ∧ 3 ^ 6162414764360 * D768 ≤ 2 ^ 9767196315401 * R26_768_hi := by
  exact cf_propagate_step_22d 2 3 753110839881 1193652440098 5409303924479 8573543875303 6162414764360 9767196315401 1 D768
    R24_768_lo R24_768_hi R25_768_lo R25_768_hi R26_768_lo R26_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c24_768_bounds.1 c24_768_bounds.2 c25_768_bounds.1 c25_768_bounds.2 (by decide) (by decide)
private theorem c27_768_bounds :
    3 ^ 11571718688839 * R27_768_lo ≤ 2 ^ 18340740190704 * D768 ∧ 2 ^ 18340740190704 * D768 ≤ 3 ^ 11571718688839 * R27_768_hi := by
  exact cf_propagate_step_22d 3 2 8573543875303 5409303924479 9767196315401 6162414764360 18340740190704 11571718688839 1 D768
    R25_768_lo R25_768_hi R26_768_lo R26_768_hi R27_768_lo R27_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c25_768_bounds.1 c25_768_bounds.2 c26_768_bounds.1 c26_768_bounds.2 (by decide) (by decide)
private theorem c28_768_bounds :
    2 ^ 83130157078217 * R28_768_lo ≤ 3 ^ 52449289519716 * D768 ∧ 3 ^ 52449289519716 * D768 ≤ 2 ^ 83130157078217 * R28_768_hi := by
  exact cf_propagate_step_22d 2 3 6162414764360 9767196315401 11571718688839 18340740190704 52449289519716 83130157078217 4 D768
    R26_768_lo R26_768_hi R27_768_lo R27_768_hi R28_768_lo R28_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c26_768_bounds.1 c26_768_bounds.2 c27_768_bounds.1 c27_768_bounds.2 (by decide) (by decide)
private theorem c29_768_bounds :
    3 ^ 431166034846567 * R29_768_lo ≤ 2 ^ 683381996816440 * D768 ∧ 2 ^ 683381996816440 * D768 ≤ 3 ^ 431166034846567 * R29_768_hi := by
  exact cf_propagate_step_22d 3 2 18340740190704 11571718688839 83130157078217 52449289519716 683381996816440 431166034846567 8 D768
    R27_768_lo R27_768_hi R28_768_lo R28_768_hi R29_768_lo R29_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c27_768_bounds.1 c27_768_bounds.2 c28_768_bounds.1 c28_768_bounds.2 (by decide) (by decide)
private theorem c30_768_bounds :
    2 ^ 766512153894657 * R30_768_lo ≤ 3 ^ 483615324366283 * D768 ∧ 3 ^ 483615324366283 * D768 ≤ 2 ^ 766512153894657 * R30_768_hi := by
  exact cf_propagate_step_22d 2 3 52449289519716 83130157078217 431166034846567 683381996816440 483615324366283 766512153894657 1 D768
    R28_768_lo R28_768_hi R29_768_lo R29_768_hi R30_768_lo R30_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c28_768_bounds.1 c28_768_bounds.2 c29_768_bounds.1 c29_768_bounds.2 (by decide) (by decide)
private theorem c31_768_bounds :
    3 ^ 5750934602875680 * R31_768_lo ≤ 2 ^ 9115015689657667 * D768 ∧ 2 ^ 9115015689657667 * D768 ≤ 3 ^ 5750934602875680 * R31_768_hi := by
  exact cf_propagate_step_22d 3 2 683381996816440 431166034846567 766512153894657 483615324366283 9115015689657667 5750934602875680 11 D768
    R29_768_lo R29_768_hi R30_768_lo R30_768_hi R31_768_lo R31_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c29_768_bounds.1 c29_768_bounds.2 c30_768_bounds.1 c30_768_bounds.2 (by decide) (by decide)
private theorem c32_768_bounds :
    2 ^ 9881527843552324 * R32_768_lo ≤ 3 ^ 6234549927241963 * D768 ∧ 3 ^ 6234549927241963 * D768 ≤ 2 ^ 9881527843552324 * R32_768_hi := by
  exact cf_propagate_step_22d 2 3 483615324366283 766512153894657 5750934602875680 9115015689657667 6234549927241963 9881527843552324 1 D768
    R30_768_lo R30_768_hi R31_768_lo R31_768_hi R32_768_lo R32_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c30_768_bounds.1 c30_768_bounds.2 c31_768_bounds.1 c31_768_bounds.2 (by decide) (by decide)
private theorem c33_768_bounds :
    3 ^ 130441933147714940 * R33_768_lo ≤ 2 ^ 206745572560704147 * D768 ∧ 2 ^ 206745572560704147 * D768 ≤ 3 ^ 130441933147714940 * R33_768_hi := by
  exact cf_propagate_step_22d 3 2 9115015689657667 5750934602875680 9881527843552324 6234549927241963 206745572560704147 130441933147714940 20 D768
    R31_768_lo R31_768_hi R32_768_lo R32_768_hi R33_768_lo R33_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c31_768_bounds.1 c31_768_bounds.2 c32_768_bounds.1 c32_768_bounds.2 (by decide) (by decide)
private theorem c34_768_bounds :
    2 ^ 423372672964960618 * R34_768_lo ≤ 3 ^ 267118416222671843 * D768 ∧ 3 ^ 267118416222671843 * D768 ≤ 2 ^ 423372672964960618 * R34_768_hi := by
  exact cf_propagate_step_22d 2 3 6234549927241963 9881527843552324 130441933147714940 206745572560704147 267118416222671843 423372672964960618 2 D768
    R32_768_lo R32_768_hi R33_768_lo R33_768_hi R34_768_lo R34_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c32_768_bounds.1 c32_768_bounds.2 c33_768_bounds.1 c33_768_bounds.2 (by decide) (by decide)
private theorem c35_768_bounds :
    3 ^ 397560349370386783 * R35_768_lo ≤ 2 ^ 630118245525664765 * D768 ∧ 2 ^ 630118245525664765 * D768 ≤ 3 ^ 397560349370386783 * R35_768_hi := by
  exact cf_propagate_step_22d 3 2 206745572560704147 130441933147714940 423372672964960618 267118416222671843 630118245525664765 397560349370386783 1 D768
    R33_768_lo R33_768_hi R34_768_lo R34_768_hi R35_768_lo R35_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c33_768_bounds.1 c33_768_bounds.2 c34_768_bounds.1 c34_768_bounds.2 (by decide) (by decide)
private theorem c36_768_bounds :
    2 ^ 6724555128221608268 * R36_768_lo ≤ 3 ^ 4242721909926539673 * D768 ∧ 3 ^ 4242721909926539673 * D768 ≤ 2 ^ 6724555128221608268 * R36_768_hi := by
  exact cf_propagate_step_22d 2 3 267118416222671843 423372672964960618 397560349370386783 630118245525664765 4242721909926539673 6724555128221608268 10 D768
    R34_768_lo R34_768_hi R35_768_lo R35_768_hi R36_768_lo R36_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c34_768_bounds.1 c34_768_bounds.2 c35_768_bounds.1 c35_768_bounds.2 (by decide) (by decide)
private theorem c37_768_bounds :
    3 ^ 4640282259296926456 * R37_768_lo ≤ 2 ^ 7354673373747273033 * D768 ∧ 2 ^ 7354673373747273033 * D768 ≤ 3 ^ 4640282259296926456 * R37_768_hi := by
  exact cf_propagate_step_22d 3 2 630118245525664765 397560349370386783 6724555128221608268 4242721909926539673 7354673373747273033 4640282259296926456 1 D768
    R35_768_lo R35_768_hi R36_768_lo R36_768_hi R37_768_lo R37_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c35_768_bounds.1 c35_768_bounds.2 c36_768_bounds.1 c36_768_bounds.2 (by decide) (by decide)
private theorem c38_768_bounds :
    2 ^ 36143248623210700400 * R38_768_lo ≤ 3 ^ 22803850947114245497 * D768 ∧ 3 ^ 22803850947114245497 * D768 ≤ 2 ^ 36143248623210700400 * R38_768_hi := by
  exact cf_propagate_step_22d 2 3 4242721909926539673 6724555128221608268 4640282259296926456 7354673373747273033 22803850947114245497 36143248623210700400 4 D768
    R36_768_lo R36_768_hi R37_768_lo R37_768_hi R38_768_lo R38_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c36_768_bounds.1 c36_768_bounds.2 c37_768_bounds.1 c37_768_bounds.2 (by decide) (by decide)
private theorem c39_768_bounds :
    3 ^ 27444133206411171953 * R39_768_lo ≤ 2 ^ 43497921996957973433 * D768 ∧ 2 ^ 43497921996957973433 * D768 ≤ 3 ^ 27444133206411171953 * R39_768_hi := by
  exact cf_propagate_step_22d 3 2 7354673373747273033 4640282259296926456 36143248623210700400 22803850947114245497 43497921996957973433 27444133206411171953 1 D768
    R37_768_lo R37_768_hi R38_768_lo R38_768_hi R39_768_lo R39_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c37_768_bounds.1 c37_768_bounds.2 c38_768_bounds.1 c38_768_bounds.2 (by decide) (by decide)
private theorem c40_768_bounds :
    2 ^ 79641170620168673833 * R40_768_lo ≤ 3 ^ 50247984153525417450 * D768 ∧ 3 ^ 50247984153525417450 * D768 ≤ 2 ^ 79641170620168673833 * R40_768_hi := by
  exact cf_propagate_step_22d 2 3 22803850947114245497 36143248623210700400 27444133206411171953 43497921996957973433 50247984153525417450 79641170620168673833 1 D768
    R38_768_lo R38_768_hi R39_768_lo R39_768_hi R40_768_lo R40_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c38_768_bounds.1 c38_768_bounds.2 c39_768_bounds.1 c39_768_bounds.2 (by decide) (by decide)
private theorem c41_768_bounds :
    3 ^ 77692117359936589403 * R41_768_lo ≤ 2 ^ 123139092617126647266 * D768 ∧ 2 ^ 123139092617126647266 * D768 ≤ 3 ^ 77692117359936589403 * R41_768_hi := by
  exact cf_propagate_step_22d 3 2 43497921996957973433 27444133206411171953 79641170620168673833 50247984153525417450 123139092617126647266 77692117359936589403 1 D768
    R39_768_lo R39_768_hi R40_768_lo R40_768_hi R41_768_lo R41_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c39_768_bounds.1 c39_768_bounds.2 c40_768_bounds.1 c40_768_bounds.2 (by decide) (by decide)
private theorem c42_768_bounds :
    2 ^ 202780263237295321099 * R42_768_lo ≤ 3 ^ 127940101513462006853 * D768 ∧ 3 ^ 127940101513462006853 * D768 ≤ 2 ^ 202780263237295321099 * R42_768_hi := by
  exact cf_propagate_step_22d 2 3 50247984153525417450 79641170620168673833 77692117359936589403 123139092617126647266 127940101513462006853 202780263237295321099 1 D768
    R40_768_lo R40_768_hi R41_768_lo R41_768_hi R42_768_lo R42_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c40_768_bounds.1 c40_768_bounds.2 c41_768_bounds.1 c41_768_bounds.2 (by decide) (by decide)
private theorem c43_768_bounds :
    3 ^ 205632218873398596256 * R43_768_lo ≤ 2 ^ 325919355854421968365 * D768 ∧ 2 ^ 325919355854421968365 * D768 ≤ 3 ^ 205632218873398596256 * R43_768_hi := by
  exact cf_propagate_step_22d 3 2 123139092617126647266 77692117359936589403 202780263237295321099 127940101513462006853 325919355854421968365 205632218873398596256 1 D768
    R41_768_lo R41_768_hi R42_768_lo R42_768_hi R43_768_lo R43_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c41_768_bounds.1 c41_768_bounds.2 c42_768_bounds.1 c42_768_bounds.2 (by decide) (by decide)
private theorem c44_768_bounds :
    2 ^ 12261796429850908150604 * R44_768_lo ≤ 3 ^ 7736332199829210068325 * D768 ∧ 3 ^ 7736332199829210068325 * D768 ≤ 2 ^ 12261796429850908150604 * R44_768_hi := by
  exact cf_propagate_step_22d 2 3 127940101513462006853 202780263237295321099 205632218873398596256 325919355854421968365 7736332199829210068325 12261796429850908150604 37 D768
    R42_768_lo R42_768_hi R43_768_lo R43_768_hi R44_768_lo R44_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c42_768_bounds.1 c42_768_bounds.2 c43_768_bounds.1 c43_768_bounds.2 (by decide) (by decide)
private theorem c45_768_bounds :
    3 ^ 31150961018190238869556 * R45_768_lo ≤ 2 ^ 49373105075258054570781 * D768 ∧ 2 ^ 49373105075258054570781 * D768 ≤ 3 ^ 31150961018190238869556 * R45_768_hi := by
  exact cf_propagate_step_22d 3 2 325919355854421968365 205632218873398596256 12261796429850908150604 7736332199829210068325 49373105075258054570781 31150961018190238869556 4 D768
    R43_768_lo R43_768_hi R44_768_lo R44_768_hi R45_768_lo R45_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c43_768_bounds.1 c43_768_bounds.2 c44_768_bounds.1 c44_768_bounds.2 (by decide) (by decide)
private theorem c46_768_bounds :
    2 ^ 2727782575569043909543559 * R46_768_lo ≤ 3 ^ 1721039188200292347893905 * D768 ∧ 3 ^ 1721039188200292347893905 * D768 ≤ 2 ^ 2727782575569043909543559 * R46_768_hi := by
  exact cf_propagate_step_22d 2 3 7736332199829210068325 12261796429850908150604 31150961018190238869556 49373105075258054570781 1721039188200292347893905 2727782575569043909543559 55 D768
    R44_768_lo R44_768_hi R45_768_lo R45_768_hi R46_768_lo R46_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c44_768_bounds.1 c44_768_bounds.2 c45_768_bounds.1 c45_768_bounds.2 (by decide) (by decide)
private theorem c47_768_bounds :
    3 ^ 1752190149218482586763461 * R47_768_lo ≤ 2 ^ 2777155680644301964114340 * D768 ∧ 2 ^ 2777155680644301964114340 * D768 ≤ 3 ^ 1752190149218482586763461 * R47_768_hi := by
  exact cf_propagate_step_22d 3 2 49373105075258054570781 31150961018190238869556 2727782575569043909543559 1721039188200292347893905 2777155680644301964114340 1752190149218482586763461 1 D768
    R45_768_lo R45_768_hi R46_768_lo R46_768_hi R47_768_lo R47_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c45_768_bounds.1 c45_768_bounds.2 c46_768_bounds.1 c46_768_bounds.2 (by decide) (by decide)
private theorem c48_768_bounds :
    2 ^ 5504938256213345873657899 * R48_768_lo ≤ 3 ^ 3473229337418774934657366 * D768 ∧ 3 ^ 3473229337418774934657366 * D768 ≤ 2 ^ 5504938256213345873657899 * R48_768_hi := by
  exact cf_propagate_step_22d 2 3 1721039188200292347893905 2727782575569043909543559 1752190149218482586763461 2777155680644301964114340 3473229337418774934657366 5504938256213345873657899 1 D768
    R46_768_lo R46_768_hi R47_768_lo R47_768_hi R48_768_lo R48_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c46_768_bounds.1 c46_768_bounds.2 c47_768_bounds.1 c47_768_bounds.2 (by decide) (by decide)
private theorem c49_768_bounds :
    3 ^ 171940427682738454384974395 * R49_768_lo ≤ 2 ^ 272519130235098249773351391 * D768 ∧ 2 ^ 272519130235098249773351391 * D768 ≤ 3 ^ 171940427682738454384974395 * R49_768_hi := by
  exact cf_propagate_step_22d 3 2 2777155680644301964114340 1752190149218482586763461 5504938256213345873657899 3473229337418774934657366 272519130235098249773351391 171940427682738454384974395 49 D768
    R47_768_lo R47_768_hi R48_768_lo R48_768_hi R49_768_lo R49_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c47_768_bounds.1 c47_768_bounds.2 c48_768_bounds.1 c48_768_bounds.2 (by decide) (by decide)
private theorem c50_768_bounds :
    2 ^ 278024068491311595647009290 * R50_768_lo ≤ 3 ^ 175413657020157229319631761 * D768 ∧ 3 ^ 175413657020157229319631761 * D768 ≤ 2 ^ 278024068491311595647009290 * R50_768_hi := by
  exact cf_propagate_step_22d 2 3 3473229337418774934657366 5504938256213345873657899 171940427682738454384974395 272519130235098249773351391 175413657020157229319631761 278024068491311595647009290 1 D768
    R48_768_lo R48_768_hi R49_768_lo R49_768_hi R50_768_lo R50_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c48_768_bounds.1 c48_768_bounds.2 c49_768_bounds.1 c49_768_bounds.2 (by decide) (by decide)
private theorem c51_768_bounds :
    3 ^ 347354084702895683704606156 * R51_768_lo ≤ 2 ^ 550543198726409845420360681 * D768 ∧ 2 ^ 550543198726409845420360681 * D768 ≤ 3 ^ 347354084702895683704606156 * R51_768_hi := by
  exact cf_propagate_step_22d 3 2 272519130235098249773351391 171940427682738454384974395 278024068491311595647009290 175413657020157229319631761 550543198726409845420360681 347354084702895683704606156 1 D768
    R49_768_lo R49_768_hi R50_768_lo R50_768_hi R51_768_lo R51_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c49_768_bounds.1 c49_768_bounds.2 c50_768_bounds.1 c50_768_bounds.2 (by decide) (by decide)
private theorem c52_768_bounds :
    2 ^ 828567267217721441067369971 * R52_768_lo ≤ 3 ^ 522767741723052913024237917 * D768 ∧ 3 ^ 522767741723052913024237917 * D768 ≤ 2 ^ 828567267217721441067369971 * R52_768_hi := by
  exact cf_propagate_step_22d 2 3 175413657020157229319631761 278024068491311595647009290 347354084702895683704606156 550543198726409845420360681 522767741723052913024237917 828567267217721441067369971 1 D768
    R50_768_lo R50_768_hi R51_768_lo R51_768_hi R52_768_lo R52_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c50_768_bounds.1 c50_768_bounds.2 c51_768_bounds.1 c51_768_bounds.2 (by decide) (by decide)
private theorem c53_768_bounds :
    3 ^ 2438425051595107335801557824 * R53_768_lo ≤ 2 ^ 3864812267597295609689840565 * D768 ∧ 2 ^ 3864812267597295609689840565 * D768 ≤ 3 ^ 2438425051595107335801557824 * R53_768_hi := by
  exact cf_propagate_step_22d 3 2 550543198726409845420360681 347354084702895683704606156 828567267217721441067369971 522767741723052913024237917 3864812267597295609689840565 2438425051595107335801557824 4 D768
    R51_768_lo R51_768_hi R52_768_lo R52_768_hi R53_768_lo R53_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c51_768_bounds.1 c51_768_bounds.2 c52_768_bounds.1 c52_768_bounds.2 (by decide) (by decide)
private theorem c54_768_bounds :
    2 ^ 4693379534815017050757210536 * R54_768_lo ≤ 3 ^ 2961192793318160248825795741 * D768 ∧ 3 ^ 2961192793318160248825795741 * D768 ≤ 2 ^ 4693379534815017050757210536 * R54_768_hi := by
  exact cf_propagate_step_22d 2 3 522767741723052913024237917 828567267217721441067369971 2438425051595107335801557824 3864812267597295609689840565 2961192793318160248825795741 4693379534815017050757210536 1 D768
    R52_768_lo R52_768_hi R53_768_lo R53_768_hi R54_768_lo R54_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c52_768_bounds.1 c52_768_bounds.2 c53_768_bounds.1 c53_768_bounds.2 (by decide) (by decide)
private theorem c55_768_bounds :
    3 ^ 11322003431549588082278945047 * R55_768_lo ≤ 2 ^ 17944950872042346761961472173 * D768 ∧ 2 ^ 17944950872042346761961472173 * D768 ≤ 3 ^ 11322003431549588082278945047 * R55_768_hi := by
  exact cf_propagate_step_22d 3 2 3864812267597295609689840565 2438425051595107335801557824 4693379534815017050757210536 2961192793318160248825795741 17944950872042346761961472173 11322003431549588082278945047 3 D768
    R53_768_lo R53_768_hi R54_768_lo R54_768_hi R55_768_lo R55_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c53_768_bounds.1 c53_768_bounds.2 c54_768_bounds.1 c54_768_bounds.2 (by decide) (by decide)
private theorem c56_768_bounds :
    2 ^ 40583281278899710574680154882 * R56_768_lo ≤ 3 ^ 25605199656417336413383685835 * D768 ∧ 3 ^ 25605199656417336413383685835 * D768 ≤ 2 ^ 40583281278899710574680154882 * R56_768_hi := by
  exact cf_propagate_step_22d 2 3 2961192793318160248825795741 4693379534815017050757210536 11322003431549588082278945047 17944950872042346761961472173 25605199656417336413383685835 40583281278899710574680154882 2 D768
    R54_768_lo R54_768_hi R55_768_lo R55_768_hi R56_768_lo R56_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c54_768_bounds.1 c54_768_bounds.2 c55_768_bounds.1 c55_768_bounds.2 (by decide) (by decide)
private theorem c57_768_bounds :
    3 ^ 88137602400801597322430002552 * R57_768_lo ≤ 2 ^ 139694794708741478486001936819 * D768 ∧ 2 ^ 139694794708741478486001936819 * D768 ≤ 3 ^ 88137602400801597322430002552 * R57_768_hi := by
  exact cf_propagate_step_22d 3 2 17944950872042346761961472173 11322003431549588082278945047 40583281278899710574680154882 25605199656417336413383685835 139694794708741478486001936819 88137602400801597322430002552 3 D768
    R55_768_lo R55_768_hi R56_768_lo R56_768_hi R57_768_lo R57_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c55_768_bounds.1 c55_768_bounds.2 c56_768_bounds.1 c56_768_bounds.2 (by decide) (by decide)
private theorem c58_768_bounds :
    2 ^ 459667665405124146032685965339 * R58_768_lo ≤ 3 ^ 290018006858822128380673693491 * D768 ∧ 3 ^ 290018006858822128380673693491 * D768 ≤ 2 ^ 459667665405124146032685965339 * R58_768_hi := by
  exact cf_propagate_step_22d 2 3 25605199656417336413383685835 40583281278899710574680154882 88137602400801597322430002552 139694794708741478486001936819 290018006858822128380673693491 459667665405124146032685965339 3 D768
    R56_768_lo R56_768_hi R57_768_lo R57_768_hi R58_768_lo R58_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c56_768_bounds.1 c56_768_bounds.2 c57_768_bounds.1 c57_768_bounds.2 (by decide) (by decide)
private theorem c59_768_bounds :
    3 ^ 378155609259623725703103696043 * R59_768_lo ≤ 2 ^ 599362460113865624518687902158 * D768 ∧ 2 ^ 599362460113865624518687902158 * D768 ≤ 3 ^ 378155609259623725703103696043 * R59_768_hi := by
  exact cf_propagate_step_22d 3 2 139694794708741478486001936819 88137602400801597322430002552 459667665405124146032685965339 290018006858822128380673693491 599362460113865624518687902158 378155609259623725703103696043 1 D768
    R57_768_lo R57_768_hi R58_768_lo R58_768_hi R59_768_lo R59_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c57_768_bounds.1 c57_768_bounds.2 c58_768_bounds.1 c58_768_bounds.2 (by decide) (by decide)
private theorem c60_768_bounds :
    2 ^ 3456479965974452268626125476129 * R60_768_lo ≤ 3 ^ 2180796053156940756896192173706 * D768 ∧ 3 ^ 2180796053156940756896192173706 * D768 ≤ 2 ^ 3456479965974452268626125476129 * R60_768_hi := by
  exact cf_propagate_step_22d 2 3 290018006858822128380673693491 459667665405124146032685965339 378155609259623725703103696043 599362460113865624518687902158 2180796053156940756896192173706 3456479965974452268626125476129 5 D768
    R58_768_lo R58_768_hi R59_768_lo R59_768_hi R60_768_lo R60_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c58_768_bounds.1 c58_768_bounds.2 c59_768_bounds.1 c59_768_bounds.2 (by decide) (by decide)
private theorem c61_768_bounds :
    3 ^ 35270892459770675836042178475339 * R61_768_lo ≤ 2 ^ 55903041915705101922536695520222 * D768 ∧ 2 ^ 55903041915705101922536695520222 * D768 ≤ 3 ^ 35270892459770675836042178475339 * R61_768_hi := by
  exact cf_propagate_step_22d 3 2 599362460113865624518687902158 378155609259623725703103696043 3456479965974452268626125476129 2180796053156940756896192173706 55903041915705101922536695520222 35270892459770675836042178475339 16 D768
    R59_768_lo R59_768_hi R60_768_lo R60_768_hi R61_768_lo R61_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c59_768_bounds.1 c59_768_bounds.2 c60_768_bounds.1 c60_768_bounds.2 (by decide) (by decide)
private theorem c62_768_bounds :
    2 ^ 115262563797384656113699516516573 * R62_768_lo ≤ 3 ^ 72722580972698292428980549124384 * D768 ∧ 3 ^ 72722580972698292428980549124384 * D768 ≤ 2 ^ 115262563797384656113699516516573 * R62_768_hi := by
  exact cf_propagate_step_22d 2 3 2180796053156940756896192173706 3456479965974452268626125476129 35270892459770675836042178475339 55903041915705101922536695520222 72722580972698292428980549124384 115262563797384656113699516516573 2 D768
    R60_768_lo R60_768_hi R61_768_lo R61_768_hi R62_768_lo R62_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c60_768_bounds.1 c60_768_bounds.2 c61_768_bounds.1 c61_768_bounds.2 (by decide) (by decide)
private theorem c63_768_bounds :
    3 ^ 253438635377865553122983825848491 * R63_768_lo ≤ 2 ^ 401690733307859070263635245069941 * D768 ∧ 2 ^ 401690733307859070263635245069941 * D768 ≤ 3 ^ 253438635377865553122983825848491 * R63_768_hi := by
  exact cf_propagate_step_22d 3 2 55903041915705101922536695520222 35270892459770675836042178475339 115262563797384656113699516516573 72722580972698292428980549124384 401690733307859070263635245069941 253438635377865553122983825848491 3 D768
    R61_768_lo R61_768_hi R62_768_lo R62_768_hi R63_768_lo R63_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c61_768_bounds.1 c61_768_bounds.2 c62_768_bounds.1 c62_768_bounds.2 (by decide) (by decide)
private theorem c64_768_bounds :
    2 ^ 516953297105243726377334761586514 * R64_768_lo ≤ 3 ^ 326161216350563845551964374972875 * D768 ∧ 3 ^ 326161216350563845551964374972875 * D768 ≤ 2 ^ 516953297105243726377334761586514 * R64_768_hi := by
  exact cf_propagate_step_22d 2 3 72722580972698292428980549124384 115262563797384656113699516516573 253438635377865553122983825848491 401690733307859070263635245069941 326161216350563845551964374972875 516953297105243726377334761586514 1 D768
    R62_768_lo R62_768_hi R63_768_lo R63_768_hi R64_768_lo R64_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c62_768_bounds.1 c62_768_bounds.2 c63_768_bounds.1 c63_768_bounds.2 (by decide) (by decide)
private theorem c65_768_bounds :
    3 ^ 579599851728429398674948200821366 * R65_768_lo ≤ 2 ^ 918644030413102796640970006656455 * D768 ∧ 2 ^ 918644030413102796640970006656455 * D768 ≤ 3 ^ 579599851728429398674948200821366 * R65_768_hi := by
  exact cf_propagate_step_22d 3 2 401690733307859070263635245069941 253438635377865553122983825848491 516953297105243726377334761586514 326161216350563845551964374972875 918644030413102796640970006656455 579599851728429398674948200821366 1 D768
    R63_768_lo R63_768_hi R64_768_lo R64_768_hi R65_768_lo R65_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c63_768_bounds.1 c63_768_bounds.2 c64_768_bounds.1 c64_768_bounds.2 (by decide) (by decide)
private theorem c66_768_bounds :
    2 ^ 1435597327518346523018304768242969 * R66_768_lo ≤ 3 ^ 905761068078993244226912575794241 * D768 ∧ 3 ^ 905761068078993244226912575794241 * D768 ≤ 2 ^ 1435597327518346523018304768242969 * R66_768_hi := by
  exact cf_propagate_step_22d 2 3 326161216350563845551964374972875 516953297105243726377334761586514 579599851728429398674948200821366 918644030413102796640970006656455 905761068078993244226912575794241 1435597327518346523018304768242969 1 D768
    R64_768_lo R64_768_hi R65_768_lo R65_768_hi R66_768_lo R66_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c64_768_bounds.1 c64_768_bounds.2 c65_768_bounds.1 c65_768_bounds.2 (by decide) (by decide)
private theorem c67_768_bounds :
    3 ^ 1485360919807422642901860776615607 * R67_768_lo ≤ 2 ^ 2354241357931449319659274774899424 * D768 ∧ 2 ^ 2354241357931449319659274774899424 * D768 ≤ 3 ^ 1485360919807422642901860776615607 * R67_768_hi := by
  exact cf_propagate_step_22d 3 2 918644030413102796640970006656455 579599851728429398674948200821366 1435597327518346523018304768242969 905761068078993244226912575794241 2354241357931449319659274774899424 1485360919807422642901860776615607 1 D768
    R65_768_lo R65_768_hi R66_768_lo R66_768_hi R67_768_lo R67_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c65_768_bounds.1 c65_768_bounds.2 c66_768_bounds.1 c66_768_bounds.2 (by decide) (by decide)
private theorem c68_768_bounds :
    2 ^ 3789838685449795842677579543142393 * R68_768_lo ≤ 3 ^ 2391121987886415887128773352409848 * D768 ∧ 3 ^ 2391121987886415887128773352409848 * D768 ≤ 2 ^ 3789838685449795842677579543142393 * R68_768_hi := by
  exact cf_propagate_step_22d 2 3 905761068078993244226912575794241 1435597327518346523018304768242969 1485360919807422642901860776615607 2354241357931449319659274774899424 2391121987886415887128773352409848 3789838685449795842677579543142393 1 D768
    R66_768_lo R66_768_hi R67_768_lo R67_768_hi R68_768_lo R68_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c66_768_bounds.1 c66_768_bounds.2 c67_768_bounds.1 c67_768_bounds.2 (by decide) (by decide)
private theorem c69_768_bounds :
    3 ^ 13440970859239502078545727538664847 * R69_768_lo ≤ 2 ^ 21303434785180428533047172490611389 * D768 ∧ 2 ^ 21303434785180428533047172490611389 * D768 ≤ 3 ^ 13440970859239502078545727538664847 * R69_768_hi := by
  exact cf_propagate_step_22d 3 2 2354241357931449319659274774899424 1485360919807422642901860776615607 3789838685449795842677579543142393 2391121987886415887128773352409848 21303434785180428533047172490611389 13440970859239502078545727538664847 5 D768
    R67_768_lo R67_768_hi R68_768_lo R68_768_hi R69_768_lo R69_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c67_768_bounds.1 c67_768_bounds.2 c68_768_bounds.1 c68_768_bounds.2 (by decide) (by decide)
private theorem c70_768_bounds :
    2 ^ 46396708255810652908771924524365171 * R70_768_lo ≤ 3 ^ 29273063706365420044220228429739542 * D768 ∧ 3 ^ 29273063706365420044220228429739542 * D768 ≤ 2 ^ 46396708255810652908771924524365171 * R70_768_hi := by
  exact cf_propagate_step_22d 2 3 2391121987886415887128773352409848 3789838685449795842677579543142393 13440970859239502078545727538664847 21303434785180428533047172490611389 29273063706365420044220228429739542 46396708255810652908771924524365171 2 D768
    R68_768_lo R68_768_hi R69_768_lo R69_768_hi R70_768_lo R70_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c68_768_bounds.1 c68_768_bounds.2 c69_768_bounds.1 c69_768_bounds.2 (by decide) (by decide)
private theorem c71_768_bounds :
    3 ^ 42714034565604922122765955968404389 * R71_768_lo ≤ 2 ^ 67700143040991081441819097014976560 * D768 ∧ 2 ^ 67700143040991081441819097014976560 * D768 ≤ 3 ^ 42714034565604922122765955968404389 * R71_768_hi := by
  exact cf_propagate_step_22d 3 2 21303434785180428533047172490611389 13440970859239502078545727538664847 46396708255810652908771924524365171 29273063706365420044220228429739542 67700143040991081441819097014976560 42714034565604922122765955968404389 1 D768
    R69_768_lo R69_768_hi R70_768_lo R70_768_hi R71_768_lo R71_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c69_768_bounds.1 c69_768_bounds.2 c70_768_bounds.1 c70_768_bounds.2 (by decide) (by decide)
private theorem c72_768_bounds :
    2 ^ 181796994337792815792410118554318291 * R72_768_lo ≤ 3 ^ 114701132837575264289752140366548320 * D768 ∧ 3 ^ 114701132837575264289752140366548320 * D768 ≤ 2 ^ 181796994337792815792410118554318291 * R72_768_hi := by
  exact cf_propagate_step_22d 2 3 29273063706365420044220228429739542 46396708255810652908771924524365171 42714034565604922122765955968404389 67700143040991081441819097014976560 114701132837575264289752140366548320 181796994337792815792410118554318291 2 D768
    R70_768_lo R70_768_hi R71_768_lo R71_768_hi R72_768_lo R72_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c70_768_bounds.1 c70_768_bounds.2 c71_768_bounds.1 c71_768_bounds.2 (by decide) (by decide)
private theorem c73_768_bounds :
    3 ^ 960323097266207036440783078900790949 * R73_768_lo ≤ 2 ^ 1522076097743333607781100045449522888 * D768 ∧ 2 ^ 1522076097743333607781100045449522888 * D768 ≤ 3 ^ 960323097266207036440783078900790949 * R73_768_hi := by
  exact cf_propagate_step_22d 3 2 67700143040991081441819097014976560 42714034565604922122765955968404389 181796994337792815792410118554318291 114701132837575264289752140366548320 1522076097743333607781100045449522888 960323097266207036440783078900790949 8 D768
    R71_768_lo R71_768_hi R72_768_lo R72_768_hi R73_768_lo R73_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c71_768_bounds.1 c71_768_bounds.2 c72_768_bounds.1 c72_768_bounds.2 (by decide) (by decide)
private theorem c74_768_bounds :
    2 ^ 10836329678541128070260110436700978507 * R74_768_lo ≤ 3 ^ 6836962813701024519375233692672084963 * D768 ∧ 3 ^ 6836962813701024519375233692672084963 * D768 ≤ 2 ^ 10836329678541128070260110436700978507 * R74_768_hi := by
  exact cf_propagate_step_22d 2 3 114701132837575264289752140366548320 181796994337792815792410118554318291 960323097266207036440783078900790949 1522076097743333607781100045449522888 6836962813701024519375233692672084963 10836329678541128070260110436700978507 7 D768
    R72_768_lo R72_768_hi R73_768_lo R73_768_hi R74_768_lo R74_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c72_768_bounds.1 c72_768_bounds.2 c73_768_bounds.1 c73_768_bounds.2 (by decide) (by decide)
private theorem c75_768_bounds :
    3 ^ 7797285910967231555816016771572875912 * R75_768_lo ≤ 2 ^ 12358405776284461678041210482150501395 * D768 ∧ 2 ^ 12358405776284461678041210482150501395 * D768 ≤ 3 ^ 7797285910967231555816016771572875912 * R75_768_hi := by
  exact cf_propagate_step_22d 3 2 1522076097743333607781100045449522888 960323097266207036440783078900790949 10836329678541128070260110436700978507 6836962813701024519375233692672084963 12358405776284461678041210482150501395 7797285910967231555816016771572875912 1 D768
    R73_768_lo R73_768_hi R74_768_lo R74_768_hi R75_768_lo R75_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c73_768_bounds.1 c73_768_bounds.2 c74_768_bounds.1 c74_768_bounds.2 (by decide) (by decide)
private theorem c76_768_bounds :
    2 ^ 23194735454825589748301320918851479902 * R76_768_lo ≤ 3 ^ 14634248724668256075191250464244960875 * D768 ∧ 3 ^ 14634248724668256075191250464244960875 * D768 ≤ 2 ^ 23194735454825589748301320918851479902 * R76_768_hi := by
  exact cf_propagate_step_22d 2 3 6836962813701024519375233692672084963 10836329678541128070260110436700978507 7797285910967231555816016771572875912 12358405776284461678041210482150501395 14634248724668256075191250464244960875 23194735454825589748301320918851479902 1 D768
    R74_768_lo R74_768_hi R75_768_lo R75_768_hi R76_768_lo R76_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c74_768_bounds.1 c74_768_bounds.2 c75_768_bounds.1 c75_768_bounds.2 (by decide) (by decide)
private theorem c77_768_bounds :
    3 ^ 37065783360303743706198517700062797662 * R77_768_lo ≤ 2 ^ 58747876685935641174643852319853461199 * D768 ∧ 2 ^ 58747876685935641174643852319853461199 * D768 ≤ 3 ^ 37065783360303743706198517700062797662 * R77_768_hi := by
  exact cf_propagate_step_22d 3 2 12358405776284461678041210482150501395 7797285910967231555816016771572875912 23194735454825589748301320918851479902 14634248724668256075191250464244960875 58747876685935641174643852319853461199 37065783360303743706198517700062797662 2 D768
    R75_768_lo R75_768_hi R76_768_lo R76_768_hi R77_768_lo R77_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c75_768_bounds.1 c75_768_bounds.2 c76_768_bounds.1 c76_768_bounds.2 (by decide) (by decide)
private theorem c78_768_bounds :
    2 ^ 81942612140761230922945173238704941101 * R78_768_lo ≤ 3 ^ 51700032084971999781389768164307758537 * D768 ∧ 3 ^ 51700032084971999781389768164307758537 * D768 ≤ 2 ^ 81942612140761230922945173238704941101 * R78_768_hi := by
  exact cf_propagate_step_22d 2 3 14634248724668256075191250464244960875 23194735454825589748301320918851479902 37065783360303743706198517700062797662 58747876685935641174643852319853461199 51700032084971999781389768164307758537 81942612140761230922945173238704941101 1 D768
    R76_768_lo R76_768_hi R77_768_lo R77_768_hi R78_768_lo R78_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c76_768_bounds.1 c76_768_bounds.2 c77_768_bounds.1 c77_768_bounds.2 (by decide) (by decide)
private theorem c79_768_bounds :
    3 ^ 88765815445275743487588285864370556199 * R79_768_lo ≤ 2 ^ 140690488826696872097589025558558402300 * D768 ∧ 2 ^ 140690488826696872097589025558558402300 * D768 ≤ 3 ^ 88765815445275743487588285864370556199 * R79_768_hi := by
  exact cf_propagate_step_22d 3 2 58747876685935641174643852319853461199 37065783360303743706198517700062797662 81942612140761230922945173238704941101 51700032084971999781389768164307758537 140690488826696872097589025558558402300 88765815445275743487588285864370556199 1 D768
    R77_768_lo R77_768_hi R78_768_lo R78_768_hi R79_768_lo R79_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c77_768_bounds.1 c77_768_bounds.2 c78_768_bounds.1 c78_768_bounds.2 (by decide) (by decide)
private theorem c80_768_bounds :
    2 ^ 504014078620851847215712249914380148001 * R80_768_lo ≤ 3 ^ 317997478420799230244154625757419427134 * D768 ∧ 3 ^ 317997478420799230244154625757419427134 * D768 ≤ 2 ^ 504014078620851847215712249914380148001 * R80_768_hi := by
  exact cf_propagate_step_22d 2 3 51700032084971999781389768164307758537 81942612140761230922945173238704941101 88765815445275743487588285864370556199 140690488826696872097589025558558402300 317997478420799230244154625757419427134 504014078620851847215712249914380148001 3 D768
    R78_768_lo R78_768_hi R79_768_lo R79_768_hi R80_768_lo R80_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c78_768_bounds.1 c78_768_bounds.2 c79_768_bounds.1 c79_768_bounds.2 (by decide) (by decide)
private theorem c81_768_bounds :
    3 ^ 1042758250707673434220052163136628837601 * R81_768_lo ≤ 2 ^ 1652732724689252413744725775301698846303 * D768 ∧ 2 ^ 1652732724689252413744725775301698846303 * D768 ≤ 3 ^ 1042758250707673434220052163136628837601 * R81_768_hi := by
  exact cf_propagate_step_22d 3 2 140690488826696872097589025558558402300 88765815445275743487588285864370556199 504014078620851847215712249914380148001 317997478420799230244154625757419427134 1652732724689252413744725775301698846303 1042758250707673434220052163136628837601 3 D768
    R79_768_lo R79_768_hi R80_768_lo R80_768_hi R81_768_lo R81_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c79_768_bounds.1 c79_768_bounds.2 c80_768_bounds.1 c80_768_bounds.2 (by decide) (by decide)
private theorem c82_768_bounds :
    2 ^ 2156746803310104260960438025216078994304 * R82_768_lo ≤ 3 ^ 1360755729128472664464206788894048264735 * D768 ∧ 3 ^ 1360755729128472664464206788894048264735 * D768 ≤ 2 ^ 2156746803310104260960438025216078994304 * R82_768_hi := by
  exact cf_propagate_step_22d 2 3 317997478420799230244154625757419427134 504014078620851847215712249914380148001 1042758250707673434220052163136628837601 1652732724689252413744725775301698846303 1360755729128472664464206788894048264735 2156746803310104260960438025216078994304 1 D768
    R80_768_lo R80_768_hi R81_768_lo R81_768_hi R82_768_lo R82_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c80_768_bounds.1 c80_768_bounds.2 c81_768_bounds.1 c81_768_bounds.2 (by decide) (by decide)
private theorem c83_768_bounds :
    3 ^ 2403513979836146098684258952030677102336 * R83_768_lo ≤ 2 ^ 3809479527999356674705163800517777840607 * D768 ∧ 2 ^ 3809479527999356674705163800517777840607 * D768 ≤ 3 ^ 2403513979836146098684258952030677102336 * R83_768_hi := by
  exact cf_propagate_step_22d 3 2 1652732724689252413744725775301698846303 1042758250707673434220052163136628837601 2156746803310104260960438025216078994304 1360755729128472664464206788894048264735 3809479527999356674705163800517777840607 2403513979836146098684258952030677102336 1 D768
    R81_768_lo R81_768_hi R82_768_lo R82_768_hi R83_768_lo R83_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c81_768_bounds.1 c81_768_bounds.2 c82_768_bounds.1 c82_768_bounds.2 (by decide) (by decide)
private theorem c84_768_bounds :
    2 ^ 5966226331309460935665601825733856834911 * R84_768_lo ≤ 3 ^ 3764269708964618763148465740924725367071 * D768 ∧ 3 ^ 3764269708964618763148465740924725367071 * D768 ≤ 2 ^ 5966226331309460935665601825733856834911 * R84_768_hi := by
  exact cf_propagate_step_22d 2 3 1360755729128472664464206788894048264735 2156746803310104260960438025216078994304 2403513979836146098684258952030677102336 3809479527999356674705163800517777840607 3764269708964618763148465740924725367071 5966226331309460935665601825733856834911 1 D768
    R82_768_lo R82_768_hi R83_768_lo R83_768_hi R84_768_lo R84_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c82_768_bounds.1 c82_768_bounds.2 c83_768_bounds.1 c83_768_bounds.2 (by decide) (by decide)
private theorem c85_768_bounds :
    3 ^ 6167783688800764861832724692955402469407 * R85_768_lo ≤ 2 ^ 9775705859308817610370765626251634675518 * D768 ∧ 2 ^ 9775705859308817610370765626251634675518 * D768 ≤ 3 ^ 6167783688800764861832724692955402469407 * R85_768_hi := by
  exact cf_propagate_step_22d 3 2 3809479527999356674705163800517777840607 2403513979836146098684258952030677102336 5966226331309460935665601825733856834911 3764269708964618763148465740924725367071 9775705859308817610370765626251634675518 6167783688800764861832724692955402469407 1 D768
    R83_768_lo R83_768_hi R84_768_lo R84_768_hi R85_768_lo R85_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c83_768_bounds.1 c83_768_bounds.2 c84_768_bounds.1 c84_768_bounds.2 (by decide) (by decide)
private theorem c86_768_bounds :
    2 ^ 54844755627853548987519429956992030212501 * R86_768_lo ≤ 3 ^ 34603188152968443072312089205701737714106 * D768 ∧ 3 ^ 34603188152968443072312089205701737714106 * D768 ≤ 2 ^ 54844755627853548987519429956992030212501 * R86_768_hi := by
  exact cf_propagate_step_22d 2 3 3764269708964618763148465740924725367071 5966226331309460935665601825733856834911 6167783688800764861832724692955402469407 9775705859308817610370765626251634675518 34603188152968443072312089205701737714106 54844755627853548987519429956992030212501 5 D768
    R84_768_lo R84_768_hi R85_768_lo R85_768_hi R86_768_lo R86_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c84_768_bounds.1 c84_768_bounds.2 c85_768_bounds.1 c85_768_bounds.2 (by decide) (by decide)
private theorem c87_768_bounds :
    3 ^ 144580536300674537151081081515762353325831 * R87_768_lo ≤ 2 ^ 229154728370723013560448485454219755525522 * D768 ∧ 2 ^ 229154728370723013560448485454219755525522 * D768 ≤ 3 ^ 144580536300674537151081081515762353325831 * R87_768_hi := by
  exact cf_propagate_step_22d 3 2 9775705859308817610370765626251634675518 6167783688800764861832724692955402469407 54844755627853548987519429956992030212501 34603188152968443072312089205701737714106 229154728370723013560448485454219755525522 144580536300674537151081081515762353325831 4 D768
    R85_768_lo R85_768_hi R86_768_lo R86_768_hi R87_768_lo R87_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c85_768_bounds.1 c85_768_bounds.2 c86_768_bounds.1 c86_768_bounds.2 (by decide) (by decide)
private theorem c88_768_bounds :
    2 ^ 513154212369299576108416400865431541263545 * R88_768_lo ≤ 3 ^ 323764260754317517374474252237226444365768 * D768 ∧ 3 ^ 323764260754317517374474252237226444365768 * D768 ≤ 2 ^ 513154212369299576108416400865431541263545 * R88_768_hi := by
  exact cf_propagate_step_22d 2 3 34603188152968443072312089205701737714106 54844755627853548987519429956992030212501 144580536300674537151081081515762353325831 229154728370723013560448485454219755525522 323764260754317517374474252237226444365768 513154212369299576108416400865431541263545 2 D768
    R86_768_lo R86_768_hi R87_768_lo R87_768_hi R88_768_lo R88_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c86_768_bounds.1 c86_768_bounds.2 c87_768_bounds.1 c87_768_bounds.2 (by decide) (by decide)
private theorem c89_768_bounds :
    3 ^ 792109057809309571900029585990215242057367 * R89_768_lo ≤ 2 ^ 1255463153109322165777281287185082838052612 * D768 ∧ 2 ^ 1255463153109322165777281287185082838052612 * D768 ≤ 3 ^ 792109057809309571900029585990215242057367 * R89_768_hi := by
  exact cf_propagate_step_22d 3 2 229154728370723013560448485454219755525522 144580536300674537151081081515762353325831 513154212369299576108416400865431541263545 323764260754317517374474252237226444365768 1255463153109322165777281287185082838052612 792109057809309571900029585990215242057367 2 D768
    R87_768_lo R87_768_hi R88_768_lo R88_768_hi R89_768_lo R89_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c87_768_bounds.1 c87_768_bounds.2 c88_768_bounds.1 c88_768_bounds.2 (by decide) (by decide)
private theorem c90_768_bounds :
    2 ^ 3024080518587943907662978975235597217368769 * R90_768_lo ≤ 3 ^ 1907982376372936661174533424217656928480502 * D768 ∧ 3 ^ 1907982376372936661174533424217656928480502 * D768 ≤ 2 ^ 3024080518587943907662978975235597217368769 * R90_768_hi := by
  exact cf_propagate_step_22d 2 3 323764260754317517374474252237226444365768 513154212369299576108416400865431541263545 792109057809309571900029585990215242057367 1255463153109322165777281287185082838052612 1907982376372936661174533424217656928480502 3024080518587943907662978975235597217368769 2 D768
    R88_768_lo R88_768_hi R89_768_lo R89_768_hi R90_768_lo R90_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c88_768_bounds.1 c88_768_bounds.2 c89_768_bounds.1 c89_768_bounds.2 (by decide) (by decide)
private theorem c91_768_bounds :
    3 ^ 31319827079776296150692564373472726097745399 * R91_768_lo ≤ 2 ^ 49640751450516424688384944890954638315952916 * D768 ∧ 2 ^ 49640751450516424688384944890954638315952916 * D768 ≤ 3 ^ 31319827079776296150692564373472726097745399 * R91_768_hi := by
  exact cf_propagate_step_22d 3 2 1255463153109322165777281287185082838052612 792109057809309571900029585990215242057367 3024080518587943907662978975235597217368769 1907982376372936661174533424217656928480502 49640751450516424688384944890954638315952916 31319827079776296150692564373472726097745399 16 D768
    R89_768_lo R89_768_hi R90_768_lo R90_768_hi R91_768_lo R91_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c89_768_bounds.1 c89_768_bounds.2 c90_768_bounds.1 c90_768_bounds.2 (by decide) (by decide)
private theorem c92_768_bounds :
    2 ^ 400150092122719341414742538102872703744992097 * R92_768_lo ≤ 3 ^ 252466599014583305866715048411999465710443694 * D768 ∧ 3 ^ 252466599014583305866715048411999465710443694 * D768 ≤ 2 ^ 400150092122719341414742538102872703744992097 * R92_768_hi := by
  exact cf_propagate_step_22d 2 3 1907982376372936661174533424217656928480502 3024080518587943907662978975235597217368769 31319827079776296150692564373472726097745399 49640751450516424688384944890954638315952916 252466599014583305866715048411999465710443694 400150092122719341414742538102872703744992097 8 D768
    R90_768_lo R90_768_hi R91_768_lo R91_768_hi R92_768_lo R92_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c90_768_bounds.1 c90_768_bounds.2 c91_768_bounds.1 c91_768_bounds.2 (by decide) (by decide)
private theorem c93_768_bounds :
    3 ^ 2555985817225609354817843048493467383202182339 * R93_768_lo ≤ 2 ^ 4051141672677709838835810325919681675765873886 * D768 ∧ 2 ^ 4051141672677709838835810325919681675765873886 * D768 ≤ 3 ^ 2555985817225609354817843048493467383202182339 * R93_768_hi := by
  exact cf_propagate_step_22d 3 2 49640751450516424688384944890954638315952916 31319827079776296150692564373472726097745399 400150092122719341414742538102872703744992097 252466599014583305866715048411999465710443694 4051141672677709838835810325919681675765873886 2555985817225609354817843048493467383202182339 10 D768
    R91_768_lo R91_768_hi R92_768_lo R92_768_hi R93_768_lo R93_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c91_768_bounds.1 c91_768_bounds.2 c92_768_bounds.1 c92_768_bounds.2 (by decide) (by decide)
private theorem c94_768_bounds :
    2 ^ 4451291764800429180250552864022554379510865983 * R94_768_lo ≤ 3 ^ 2808452416240192660684558096905466848912626033 * D768 ∧ 3 ^ 2808452416240192660684558096905466848912626033 * D768 ≤ 2 ^ 4451291764800429180250552864022554379510865983 * R94_768_hi := by
  exact cf_propagate_step_22d 2 3 252466599014583305866715048411999465710443694 400150092122719341414742538102872703744992097 2555985817225609354817843048493467383202182339 4051141672677709838835810325919681675765873886 2808452416240192660684558096905466848912626033 4451291764800429180250552864022554379510865983 1 D768
    R92_768_lo R92_768_hi R93_768_lo R93_768_hi R94_768_lo R94_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c92_768_bounds.1 c92_768_bounds.2 c93_768_bounds.1 c93_768_bounds.2 (by decide) (by decide)
private theorem c95_768_bounds :
    3 ^ 72767296223230425871931795471130138606017833164 * R95_768_lo ≤ 2 ^ 115333435792688439345099631926483541163537523461 * D768 ∧ 2 ^ 115333435792688439345099631926483541163537523461 * D768 ≤ 3 ^ 72767296223230425871931795471130138606017833164 * R95_768_hi := by
  exact cf_propagate_step_22d 3 2 4051141672677709838835810325919681675765873886 2555985817225609354817843048493467383202182339 4451291764800429180250552864022554379510865983 2808452416240192660684558096905466848912626033 115333435792688439345099631926483541163537523461 72767296223230425871931795471130138606017833164 25 D768
    R93_768_lo R93_768_hi R94_768_lo R94_768_hi R95_768_lo R95_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c93_768_bounds.1 c93_768_bounds.2 c94_768_bounds.1 c94_768_bounds.2 (by decide) (by decide)
private theorem c96_768_bounds :
    2 ^ 235118163350177307870449816716989636706585912905 * R96_768_lo ≤ 3 ^ 148343044862701044404548149039165744060948292361 * D768 ∧ 3 ^ 148343044862701044404548149039165744060948292361 * D768 ≤ 2 ^ 235118163350177307870449816716989636706585912905 * R96_768_hi := by
  exact cf_propagate_step_22d 2 3 2808452416240192660684558096905466848912626033 4451291764800429180250552864022554379510865983 72767296223230425871931795471130138606017833164 115333435792688439345099631926483541163537523461 148343044862701044404548149039165744060948292361 235118163350177307870449816716989636706585912905 2 D768
    R94_768_lo R94_768_hi R95_768_lo R95_768_hi R96_768_lo R96_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c94_768_bounds.1 c94_768_bounds.2 c95_768_bounds.1 c95_768_bounds.2 (by decide) (by decide)
private theorem c97_768_bounds :
    3 ^ 221110341085931470276479944510295882666966125525 * R97_768_lo ≤ 2 ^ 350451599142865747215549448643473177870123436366 * D768 ∧ 2 ^ 350451599142865747215549448643473177870123436366 * D768 ≤ 3 ^ 221110341085931470276479944510295882666966125525 * R97_768_hi := by
  exact cf_propagate_step_22d 3 2 115333435792688439345099631926483541163537523461 72767296223230425871931795471130138606017833164 235118163350177307870449816716989636706585912905 148343044862701044404548149039165744060948292361 350451599142865747215549448643473177870123436366 221110341085931470276479944510295882666966125525 1 D768
    R95_768_lo R95_768_hi R96_768_lo R96_768_hi R97_768_lo R97_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c95_768_bounds.1 c95_768_bounds.2 c96_768_bounds.1 c96_768_bounds.2 (by decide) (by decide)
private theorem c98_768_bounds :
    2 ^ 585569762493043055085999265360462814576709349271 * R98_768_lo ≤ 3 ^ 369453385948632514681028093549461626727914417886 * D768 ∧ 3 ^ 369453385948632514681028093549461626727914417886 * D768 ≤ 2 ^ 585569762493043055085999265360462814576709349271 * R98_768_hi := by
  exact cf_propagate_step_22d 2 3 148343044862701044404548149039165744060948292361 235118163350177307870449816716989636706585912905 221110341085931470276479944510295882666966125525 350451599142865747215549448643473177870123436366 369453385948632514681028093549461626727914417886 585569762493043055085999265360462814576709349271 1 D768
    R96_768_lo R96_768_hi R97_768_lo R97_768_hi R98_768_lo R98_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c96_768_bounds.1 c96_768_bounds.2 c97_768_bounds.1 c97_768_bounds.2 (by decide) (by decide)
private theorem c99_768_bounds :
    3 ^ 590563727034563984957508038059757509394880543411 * R99_768_lo ≤ 2 ^ 936021361635908802301548714003935992446832785637 * D768 ∧ 2 ^ 936021361635908802301548714003935992446832785637 * D768 ≤ 3 ^ 590563727034563984957508038059757509394880543411 * R99_768_hi := by
  exact cf_propagate_step_22d 3 2 350451599142865747215549448643473177870123436366 221110341085931470276479944510295882666966125525 585569762493043055085999265360462814576709349271 369453385948632514681028093549461626727914417886 936021361635908802301548714003935992446832785637 590563727034563984957508038059757509394880543411 1 D768
    R97_768_lo R97_768_hi R98_768_lo R98_768_hi R99_768_lo R99_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c97_768_bounds.1 c97_768_bounds.2 c98_768_bounds.1 c98_768_bounds.2 (by decide) (by decide)
private theorem c100_768_bounds :
    2 ^ 2457612485764860659689096693368334799470374920545 * R100_768_lo ≤ 3 ^ 1550580840017760484596044169668976645517675504708 * D768 ∧ 3 ^ 1550580840017760484596044169668976645517675504708 * D768 ≤ 2 ^ 2457612485764860659689096693368334799470374920545 * R100_768_hi := by
  exact cf_propagate_step_22d 2 3 369453385948632514681028093549461626727914417886 585569762493043055085999265360462814576709349271 590563727034563984957508038059757509394880543411 936021361635908802301548714003935992446832785637 1550580840017760484596044169668976645517675504708 2457612485764860659689096693368334799470374920545 2 D768
    R98_768_lo R98_768_hi R99_768_lo R99_768_hi R100_768_lo R100_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c98_768_bounds.1 c98_768_bounds.2 c99_768_bounds.1 c99_768_bounds.2 (by decide) (by decide)
private theorem c101_768_bounds :
    3 ^ 28501018847354252707686303092101337128713039628155 * R101_768_lo ≤ 2 ^ 45173046105403400676705289194633962382913581355447 * D768 ∧ 2 ^ 45173046105403400676705289194633962382913581355447 * D768 ≤ 3 ^ 28501018847354252707686303092101337128713039628155 * R101_768_hi := by
  exact cf_propagate_step_22d 3 2 936021361635908802301548714003935992446832785637 590563727034563984957508038059757509394880543411 2457612485764860659689096693368334799470374920545 1550580840017760484596044169668976645517675504708 45173046105403400676705289194633962382913581355447 28501018847354252707686303092101337128713039628155 18 D768
    R99_768_lo R99_768_hi R100_768_lo R100_768_hi R101_768_lo R101_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c99_768_bounds.1 c99_768_bounds.2 c100_768_bounds.1 c100_768_bounds.2 (by decide) (by decide)
private theorem c102_768_bounds :
    2 ^ 454188073539798867426741988639707958628606188475015 * R102_768_lo ≤ 3 ^ 286560769313560287561459075090682347932648071786258 * D768 ∧ 3 ^ 286560769313560287561459075090682347932648071786258 * D768 ≤ 2 ^ 454188073539798867426741988639707958628606188475015 * R102_768_hi := by
  exact cf_propagate_step_22d 2 3 1550580840017760484596044169668976645517675504708 2457612485764860659689096693368334799470374920545 28501018847354252707686303092101337128713039628155 45173046105403400676705289194633962382913581355447 286560769313560287561459075090682347932648071786258 454188073539798867426741988639707958628606188475015 10 D768
    R100_768_lo R100_768_hi R101_768_lo R101_768_hi R102_768_lo R102_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c100_768_bounds.1 c100_768_bounds.2 c101_768_bounds.1 c101_768_bounds.2 (by decide) (by decide)
private theorem c103_768_bounds :
    3 ^ 315061788160914540269145378182783685061361111414413 * R103_768_lo ≤ 2 ^ 499361119645202268103447277834341921011519769830462 * D768 ∧ 2 ^ 499361119645202268103447277834341921011519769830462 * D768 ≤ 3 ^ 315061788160914540269145378182783685061361111414413 * R103_768_hi := by
  exact cf_propagate_step_22d 3 2 45173046105403400676705289194633962382913581355447 28501018847354252707686303092101337128713039628155 454188073539798867426741988639707958628606188475015 286560769313560287561459075090682347932648071786258 499361119645202268103447277834341921011519769830462 315061788160914540269145378182783685061361111414413 1 D768
    R101_768_lo R101_768_hi R102_768_lo R102_768_hi R103_768_lo R103_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c101_768_bounds.1 c101_768_bounds.2 c102_768_bounds.1 c102_768_bounds.2 (by decide) (by decide)
private theorem c104_768_bounds :
    2 ^ 953549193185001135530189266474049879640125958305477 * R104_768_lo ≤ 3 ^ 601622557474474827830604453273466032994009183200671 * D768 ∧ 3 ^ 601622557474474827830604453273466032994009183200671 * D768 ≤ 2 ^ 953549193185001135530189266474049879640125958305477 * R104_768_hi := by
  exact cf_propagate_step_22d 2 3 286560769313560287561459075090682347932648071786258 454188073539798867426741988639707958628606188475015 315061788160914540269145378182783685061361111414413 499361119645202268103447277834341921011519769830462 601622557474474827830604453273466032994009183200671 953549193185001135530189266474049879640125958305477 1 D768
    R102_768_lo R102_768_hi R103_768_lo R103_768_hi R104_768_lo R104_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c102_768_bounds.1 c102_768_bounds.2 c103_768_bounds.1 c103_768_bounds.2 (by decide) (by decide)
private theorem c105_768_bounds :
    3 ^ 916684345635389368099749831456249718055370294615084 * R105_768_lo ≤ 2 ^ 1452910312830203403633636544308391800651645728135939 * D768 ∧ 2 ^ 1452910312830203403633636544308391800651645728135939 * D768 ≤ 3 ^ 916684345635389368099749831456249718055370294615084 * R105_768_hi := by
  exact cf_propagate_step_22d 3 2 499361119645202268103447277834341921011519769830462 315061788160914540269145378182783685061361111414413 953549193185001135530189266474049879640125958305477 601622557474474827830604453273466032994009183200671 1452910312830203403633636544308391800651645728135939 916684345635389368099749831456249718055370294615084 1 D768
    R103_768_lo R103_768_hi R104_768_lo R104_768_hi R105_768_lo R105_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c103_768_bounds.1 c103_768_bounds.2 c104_768_bounds.1 c104_768_bounds.2 (by decide) (by decide)
private theorem c106_768_bounds :
    2 ^ 2406459506015204539163825810782441680291771686441416 * R106_768_lo ≤ 3 ^ 1518306903109864195930354284729715751049379477815755 * D768 ∧ 3 ^ 1518306903109864195930354284729715751049379477815755 * D768 ≤ 2 ^ 2406459506015204539163825810782441680291771686441416 * R106_768_hi := by
  exact cf_propagate_step_22d 2 3 601622557474474827830604453273466032994009183200671 953549193185001135530189266474049879640125958305477 916684345635389368099749831456249718055370294615084 1452910312830203403633636544308391800651645728135939 1518306903109864195930354284729715751049379477815755 2406459506015204539163825810782441680291771686441416 1 D768
    R104_768_lo R104_768_hi R105_768_lo R105_768_hi R106_768_lo R106_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c104_768_bounds.1 c104_768_bounds.2 c105_768_bounds.1 c105_768_bounds.2 (by decide) (by decide)
private theorem c107_768_bounds :
    3 ^ 14581446473624167131472938394023691477499785594956879 * R107_768_lo ≤ 2 ^ 23111045866967044256108068841350366923277590906108683 * D768 ∧ 2 ^ 23111045866967044256108068841350366923277590906108683 * D768 ≤ 3 ^ 14581446473624167131472938394023691477499785594956879 * R107_768_hi := by
  exact cf_propagate_step_22d 3 2 1452910312830203403633636544308391800651645728135939 916684345635389368099749831456249718055370294615084 2406459506015204539163825810782441680291771686441416 1518306903109864195930354284729715751049379477815755 23111045866967044256108068841350366923277590906108683 14581446473624167131472938394023691477499785594956879 9 D768
    R105_768_lo R105_768_hi R106_768_lo R106_768_hi R107_768_lo R107_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c105_768_bounds.1 c105_768_bounds.2 c106_768_bounds.1 c106_768_bounds.2 (by decide) (by decide)
private theorem c108_768_bounds :
    2 ^ 25517505372982248795271894652132808603569362592550099 * R108_768_lo ≤ 3 ^ 16099753376734031327403292678753407228549165072772634 * D768 ∧ 3 ^ 16099753376734031327403292678753407228549165072772634 * D768 ≤ 2 ^ 25517505372982248795271894652132808603569362592550099 * R108_768_hi := by
  exact cf_propagate_step_22d 2 3 1518306903109864195930354284729715751049379477815755 2406459506015204539163825810782441680291771686441416 14581446473624167131472938394023691477499785594956879 23111045866967044256108068841350366923277590906108683 16099753376734031327403292678753407228549165072772634 25517505372982248795271894652132808603569362592550099 1 D768
    R106_768_lo R106_768_hi R107_768_lo R107_768_hi R108_768_lo R108_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c106_768_bounds.1 c106_768_bounds.2 c107_768_bounds.1 c107_768_bounds.2 (by decide) (by decide)
private theorem c109_768_bounds :
    3 ^ 95080213357294323768489401787790727620245610958820049 * R109_768_lo ≤ 2 ^ 150698572731878288232467542102014409941124403868859178 * D768 ∧ 2 ^ 150698572731878288232467542102014409941124403868859178 * D768 ≤ 3 ^ 95080213357294323768489401787790727620245610958820049 * R109_768_hi := by
  exact cf_propagate_step_22d 3 2 23111045866967044256108068841350366923277590906108683 14581446473624167131472938394023691477499785594956879 25517505372982248795271894652132808603569362592550099 16099753376734031327403292678753407228549165072772634 150698572731878288232467542102014409941124403868859178 95080213357294323768489401787790727620245610958820049 5 D768
    R107_768_lo R107_768_hi R108_768_lo R108_768_hi R109_768_lo R109_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c107_768_bounds.1 c107_768_bounds.2 c108_768_bounds.1 c108_768_bounds.2 (by decide) (by decide)
private theorem c110_768_bounds :
    2 ^ 929708941764251978190077147264219268250315785805705167 * R110_768_lo ≤ 3 ^ 586581033520499973938339703405497772950022830825692928 * D768 ∧ 3 ^ 586581033520499973938339703405497772950022830825692928 * D768 ≤ 2 ^ 929708941764251978190077147264219268250315785805705167 * R110_768_hi := by
  exact cf_propagate_step_22d 2 3 16099753376734031327403292678753407228549165072772634 25517505372982248795271894652132808603569362592550099 95080213357294323768489401787790727620245610958820049 150698572731878288232467542102014409941124403868859178 586581033520499973938339703405497772950022830825692928 929708941764251978190077147264219268250315785805705167 6 D768
    R108_768_lo R108_768_hi R109_768_lo R109_768_hi R110_768_lo R110_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c108_768_bounds.1 c108_768_bounds.2 c109_768_bounds.1 c109_768_bounds.2 (by decide) (by decide)
private theorem c111_768_bounds :
    3 ^ 1268242280398294271645168808598786273520291272610205905 * R111_768_lo ≤ 2 ^ 2010116456260382244612621836630452946441755975480269512 * D768 ∧ 2 ^ 2010116456260382244612621836630452946441755975480269512 * D768 ≤ 3 ^ 1268242280398294271645168808598786273520291272610205905 * R111_768_hi := by
  exact cf_propagate_step_22d 3 2 150698572731878288232467542102014409941124403868859178 95080213357294323768489401787790727620245610958820049 929708941764251978190077147264219268250315785805705167 586581033520499973938339703405497772950022830825692928 2010116456260382244612621836630452946441755975480269512 1268242280398294271645168808598786273520291272610205905 2 D768
    R109_768_lo R109_768_hi R110_768_lo R110_768_hi R111_768_lo R111_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c109_768_bounds.1 c109_768_bounds.2 c110_768_bounds.1 c110_768_bounds.2 (by decide) (by decide)
private theorem c112_768_bounds :
    2 ^ 2939825398024634222802698983894672214692071761285974679 * R112_768_lo ≤ 3 ^ 1854823313918794245583508512004284046470314103435898833 * D768 ∧ 3 ^ 1854823313918794245583508512004284046470314103435898833 * D768 ≤ 2 ^ 2939825398024634222802698983894672214692071761285974679 * R112_768_hi := by
  exact cf_propagate_step_22d 2 3 586581033520499973938339703405497772950022830825692928 929708941764251978190077147264219268250315785805705167 1268242280398294271645168808598786273520291272610205905 2010116456260382244612621836630452946441755975480269512 1854823313918794245583508512004284046470314103435898833 2939825398024634222802698983894672214692071761285974679 1 D768
    R110_768_lo R110_768_hi R111_768_lo R111_768_hi R112_768_lo R112_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c110_768_bounds.1 c110_768_bounds.2 c111_768_bounds.1 c111_768_bounds.2 (by decide) (by decide)
private theorem c113_768_bounds :
    3 ^ 3123065594317088517228677320603070319990605376046104738 * R113_768_lo ≤ 2 ^ 4949941854285016467415320820525125161133827736766244191 * D768 ∧ 2 ^ 4949941854285016467415320820525125161133827736766244191 * D768 ≤ 3 ^ 3123065594317088517228677320603070319990605376046104738 * R113_768_hi := by
  exact cf_propagate_step_22d 3 2 2010116456260382244612621836630452946441755975480269512 1268242280398294271645168808598786273520291272610205905 2939825398024634222802698983894672214692071761285974679 1854823313918794245583508512004284046470314103435898833 4949941854285016467415320820525125161133827736766244191 3123065594317088517228677320603070319990605376046104738 1 D768
    R111_768_lo R111_768_hi R112_768_lo R112_768_hi R113_768_lo R113_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c111_768_bounds.1 c111_768_bounds.2 c112_768_bounds.1 c112_768_bounds.2 (by decide) (by decide)
private theorem c114_768_bounds :
    2 ^ 62339127649444831831786548830196174148298004602480904971 * R114_768_lo ≤ 3 ^ 39331610445723856452327636359241127886357578615989155689 * D768 ∧ 3 ^ 39331610445723856452327636359241127886357578615989155689 * D768 ≤ 2 ^ 62339127649444831831786548830196174148298004602480904971 * R114_768_hi := by
  exact cf_propagate_step_22d 2 3 1854823313918794245583508512004284046470314103435898833 2939825398024634222802698983894672214692071761285974679 3123065594317088517228677320603070319990605376046104738 4949941854285016467415320820525125161133827736766244191 39331610445723856452327636359241127886357578615989155689 62339127649444831831786548830196174148298004602480904971 12 D768
    R112_768_lo R112_768_hi R113_768_lo R113_768_hi R114_768_lo R114_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c112_768_bounds.1 c112_768_bounds.2 c113_768_bounds.1 c113_768_bounds.2 (by decide) (by decide)
private theorem c115_768_bounds :
    3 ^ 42454676040040944969556313679844198206348183992035260427 * R115_768_lo ≤ 2 ^ 67289069503729848299201869650721299309431832339247149162 * D768 ∧ 2 ^ 67289069503729848299201869650721299309431832339247149162 * D768 ≤ 3 ^ 42454676040040944969556313679844198206348183992035260427 * R115_768_hi := by
  exact cf_propagate_step_22d 3 2 4949941854285016467415320820525125161133827736766244191 3123065594317088517228677320603070319990605376046104738 62339127649444831831786548830196174148298004602480904971 39331610445723856452327636359241127886357578615989155689 67289069503729848299201869650721299309431832339247149162 42454676040040944969556313679844198206348183992035260427 1 D768
    R113_768_lo R113_768_hi R114_768_lo R114_768_hi R115_768_lo R115_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c113_768_bounds.1 c113_768_bounds.2 c114_768_bounds.1 c114_768_bounds.2 (by decide) (by decide)
private theorem c116_768_bounds :
    2 ^ 129628197153174680130988418480917473457729836941728054133 * R116_768_lo ≤ 3 ^ 81786286485764801421883950039085326092705762608024416116 * D768 ∧ 3 ^ 81786286485764801421883950039085326092705762608024416116 * D768 ≤ 2 ^ 129628197153174680130988418480917473457729836941728054133 * R116_768_hi := by
  exact cf_propagate_step_22d 2 3 39331610445723856452327636359241127886357578615989155689 62339127649444831831786548830196174148298004602480904971 42454676040040944969556313679844198206348183992035260427 67289069503729848299201869650721299309431832339247149162 81786286485764801421883950039085326092705762608024416116 129628197153174680130988418480917473457729836941728054133 1 D768
    R114_768_lo R114_768_hi R115_768_lo R115_768_hi R116_768_lo R116_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c114_768_bounds.1 c114_768_bounds.2 c115_768_bounds.1 c115_768_bounds.2 (by decide) (by decide)
private theorem c117_768_bounds :
    3 ^ 124240962525805746391440263718929524299053946600059676543 * R117_768_lo ≤ 2 ^ 196917266656904528430190288131638772767161669280975203295 * D768 ∧ 2 ^ 196917266656904528430190288131638772767161669280975203295 * D768 ≤ 3 ^ 124240962525805746391440263718929524299053946600059676543 * R117_768_hi := by
  exact cf_propagate_step_22d 3 2 67289069503729848299201869650721299309431832339247149162 42454676040040944969556313679844198206348183992035260427 129628197153174680130988418480917473457729836941728054133 81786286485764801421883950039085326092705762608024416116 196917266656904528430190288131638772767161669280975203295 124240962525805746391440263718929524299053946600059676543 1 D768
    R115_768_lo R115_768_hi R116_768_lo R116_768_hi R117_768_lo R117_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c115_768_bounds.1 c115_768_bounds.2 c116_768_bounds.1 c116_768_bounds.2 (by decide) (by decide)
private theorem c118_768_bounds :
    2 ^ 1311131797094601850712130147270750110060699852627579273903 * R118_768_lo ≤ 3 ^ 827232061640599279770525532352662471887029442208382475374 * D768 ∧ 3 ^ 827232061640599279770525532352662471887029442208382475374 * D768 ≤ 2 ^ 1311131797094601850712130147270750110060699852627579273903 * R118_768_hi := by
  exact cf_propagate_step_22d 2 3 81786286485764801421883950039085326092705762608024416116 129628197153174680130988418480917473457729836941728054133 124240962525805746391440263718929524299053946600059676543 196917266656904528430190288131638772767161669280975203295 827232061640599279770525532352662471887029442208382475374 1311131797094601850712130147270750110060699852627579273903 6 D768
    R116_768_lo R116_768_hi R117_768_lo R117_768_hi R118_768_lo R118_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c116_768_bounds.1 c116_768_bounds.2 c117_768_bounds.1 c117_768_bounds.2 (by decide) (by decide)
private theorem c119_768_bounds :
    3 ^ 1778705085807004305932491328424254468073112831016824627291 * R119_768_lo ≤ 2 ^ 2819180860846108229854450582673138992888561374536133751101 * D768 ∧ 2 ^ 2819180860846108229854450582673138992888561374536133751101 * D768 ≤ 3 ^ 1778705085807004305932491328424254468073112831016824627291 * R119_768_hi := by
  exact cf_propagate_step_22d 3 2 196917266656904528430190288131638772767161669280975203295 124240962525805746391440263718929524299053946600059676543 1311131797094601850712130147270750110060699852627579273903 827232061640599279770525532352662471887029442208382475374 2819180860846108229854450582673138992888561374536133751101 1778705085807004305932491328424254468073112831016824627291 2 D768
    R117_768_lo R117_768_hi R118_768_lo R118_768_hi R119_768_lo R119_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c117_768_bounds.1 c117_768_bounds.2 c118_768_bounds.1 c118_768_bounds.2 (by decide) (by decide)
private theorem c120_768_bounds :
    2 ^ 35141302127247900608965537139348418024723436347061184287115 * R120_768_lo ≤ 3 ^ 22171693091324650950960421473443716088764383414410278002866 * D768 ∧ 3 ^ 22171693091324650950960421473443716088764383414410278002866 * D768 ≤ 2 ^ 35141302127247900608965537139348418024723436347061184287115 * R120_768_hi := by
  exact cf_propagate_step_22d 2 3 827232061640599279770525532352662471887029442208382475374 1311131797094601850712130147270750110060699852627579273903 1778705085807004305932491328424254468073112831016824627291 2819180860846108229854450582673138992888561374536133751101 22171693091324650950960421473443716088764383414410278002866 35141302127247900608965537139348418024723436347061184287115 12 D768
    R118_768_lo R118_768_hi R119_768_lo R119_768_hi R120_768_lo R120_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c118_768_bounds.1 c118_768_bounds.2 c119_768_bounds.1 c119_768_bounds.2 (by decide) (by decide)
private theorem c121_768_bounds :
    3 ^ 23950398177131655256892912801867970556837496245427102630157 * R121_768_lo ≤ 2 ^ 37960482988094008838819987722021557017611997721597318038216 * D768 ∧ 2 ^ 37960482988094008838819987722021557017611997721597318038216 * D768 ≤ 3 ^ 23950398177131655256892912801867970556837496245427102630157 * R121_768_hi := by
  exact cf_propagate_step_22d 3 2 2819180860846108229854450582673138992888561374536133751101 1778705085807004305932491328424254468073112831016824627291 35141302127247900608965537139348418024723436347061184287115 22171693091324650950960421473443716088764383414410278002866 37960482988094008838819987722021557017611997721597318038216 23950398177131655256892912801867970556837496245427102630157 1 D768
    R119_768_lo R119_768_hi R120_768_lo R120_768_hi R121_768_lo R121_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c119_768_bounds.1 c119_768_bounds.2 c120_768_bounds.1 c120_768_bounds.2 (by decide) (by decide)
private theorem c122_768_bounds :
    2 ^ 73101785115341909447785524861369975042335434068658502325331 * R122_768_lo ≤ 3 ^ 46122091268456306207853334275311686645601879659837380633023 * D768 ∧ 3 ^ 46122091268456306207853334275311686645601879659837380633023 * D768 ≤ 2 ^ 73101785115341909447785524861369975042335434068658502325331 * R122_768_hi := by
  exact cf_propagate_step_22d 2 3 22171693091324650950960421473443716088764383414410278002866 35141302127247900608965537139348418024723436347061184287115 23950398177131655256892912801867970556837496245427102630157 37960482988094008838819987722021557017611997721597318038216 46122091268456306207853334275311686645601879659837380633023 73101785115341909447785524861369975042335434068658502325331 1 D768
    R120_768_lo R120_768_hi R121_768_lo R121_768_hi R122_768_lo R122_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c120_768_bounds.1 c120_768_bounds.2 c121_768_bounds.1 c121_768_bounds.2 (by decide) (by decide)
private theorem c123_768_bounds :
    3 ^ 577415493398607329751132924105608210304060052163475670226433 * R123_768_lo ≤ 2 ^ 915181904372196922212246286058461257525637206545499345942188 * D768 ∧ 2 ^ 915181904372196922212246286058461257525637206545499345942188 * D768 ≤ 3 ^ 577415493398607329751132924105608210304060052163475670226433 * R123_768_hi := by
  exact cf_propagate_step_22d 3 2 37960482988094008838819987722021557017611997721597318038216 23950398177131655256892912801867970556837496245427102630157 73101785115341909447785524861369975042335434068658502325331 46122091268456306207853334275311686645601879659837380633023 915181904372196922212246286058461257525637206545499345942188 577415493398607329751132924105608210304060052163475670226433 12 D768
    R121_768_lo R121_768_hi R122_768_lo R122_768_hi R123_768_lo R123_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c121_768_bounds.1 c121_768_bounds.2 c122_768_bounds.1 c122_768_bounds.2 (by decide) (by decide)
private theorem c124_768_bounds :
    2 ^ 988283689487538831660031810919831232567972640614157848267519 * R124_768_lo ≤ 3 ^ 623537584667063635958986258380919896949661931823313050859456 * D768 ∧ 3 ^ 623537584667063635958986258380919896949661931823313050859456 * D768 ≤ 2 ^ 988283689487538831660031810919831232567972640614157848267519 * R124_768_hi := by
  exact cf_propagate_step_22d 2 3 46122091268456306207853334275311686645601879659837380633023 73101785115341909447785524861369975042335434068658502325331 577415493398607329751132924105608210304060052163475670226433 915181904372196922212246286058461257525637206545499345942188 623537584667063635958986258380919896949661931823313050859456 988283689487538831660031810919831232567972640614157848267519 1 D768
    R122_768_lo R122_768_hi R123_768_lo R123_768_hi R124_768_lo R124_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c122_768_bounds.1 c122_768_bounds.2 c123_768_bounds.1 c123_768_bounds.2 (by decide) (by decide)
private theorem c125_768_bounds :
    3 ^ 1200953078065670965710119182486528107253721983986788721085889 * R125_768_lo ≤ 2 ^ 1903465593859735753872278096978292490093609847159657194209707 * D768 ∧ 2 ^ 1903465593859735753872278096978292490093609847159657194209707 * D768 ≤ 3 ^ 1200953078065670965710119182486528107253721983986788721085889 * R125_768_hi := by
  exact cf_propagate_step_22d 3 2 915181904372196922212246286058461257525637206545499345942188 577415493398607329751132924105608210304060052163475670226433 988283689487538831660031810919831232567972640614157848267519 623537584667063635958986258380919896949661931823313050859456 1903465593859735753872278096978292490093609847159657194209707 1200953078065670965710119182486528107253721983986788721085889 1 D768
    R123_768_lo R123_768_hi R124_768_lo R124_768_hi R125_768_lo R125_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c123_768_bounds.1 c123_768_bounds.2 c124_768_bounds.1 c124_768_bounds.2 (by decide) (by decide)
private theorem c126_768_bounds :
    2 ^ 4795214877207010339404588004876416212755192334933472236686933 * R126_768_lo ≤ 3 ^ 3025443740798405567379224623353976111457105899796890493031234 * D768 ∧ 3 ^ 3025443740798405567379224623353976111457105899796890493031234 * D768 ≤ 2 ^ 4795214877207010339404588004876416212755192334933472236686933 * R126_768_hi := by
  exact cf_propagate_step_22d 2 3 623537584667063635958986258380919896949661931823313050859456 988283689487538831660031810919831232567972640614157848267519 1200953078065670965710119182486528107253721983986788721085889 1903465593859735753872278096978292490093609847159657194209707 3025443740798405567379224623353976111457105899796890493031234 4795214877207010339404588004876416212755192334933472236686933 2 D768
    R124_768_lo R124_768_hi R125_768_lo R125_768_hi R126_768_lo R126_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c124_768_bounds.1 c124_768_bounds.2 c125_768_bounds.1 c125_768_bounds.2 (by decide) (by decide)
private theorem c127_768_bounds :
    3 ^ 37506277967646537774260814662734241444738992781549474637460697 * R127_768_lo ≤ 2 ^ 59446044120343859826727334155495287043155917866361324034452903 * D768 ∧ 2 ^ 59446044120343859826727334155495287043155917866361324034452903 * D768 ≤ 3 ^ 37506277967646537774260814662734241444738992781549474637460697 * R127_768_hi := by
  exact cf_propagate_step_22d 3 2 1903465593859735753872278096978292490093609847159657194209707 1200953078065670965710119182486528107253721983986788721085889 4795214877207010339404588004876416212755192334933472236686933 3025443740798405567379224623353976111457105899796890493031234 59446044120343859826727334155495287043155917866361324034452903 37506277967646537774260814662734241444738992781549474637460697 12 D768
    R125_768_lo R125_768_hi R126_768_lo R126_768_hi R127_768_lo R127_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c125_768_bounds.1 c125_768_bounds.2 c126_768_bounds.1 c126_768_bounds.2 (by decide) (by decide)
private theorem c128_768_bounds :
    2 ^ 64241258997550870166131922160371703255911110201294796271139836 * R128_768_lo ≤ 3 ^ 40531721708444943341640039286088217556196098681346365130491931 * D768 ∧ 3 ^ 40531721708444943341640039286088217556196098681346365130491931 * D768 ≤ 2 ^ 64241258997550870166131922160371703255911110201294796271139836 * R128_768_hi := by
  exact cf_propagate_step_22d 2 3 3025443740798405567379224623353976111457105899796890493031234 4795214877207010339404588004876416212755192334933472236686933 37506277967646537774260814662734241444738992781549474637460697 59446044120343859826727334155495287043155917866361324034452903 40531721708444943341640039286088217556196098681346365130491931 64241258997550870166131922160371703255911110201294796271139836 1 D768
    R126_768_lo R126_768_hi R127_768_lo R127_768_hi R128_768_lo R128_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c126_768_bounds.1 c126_768_bounds.2 c127_768_bounds.1 c127_768_bounds.2 (by decide) (by decide)
private theorem c129_768_bounds :
    3 ^ 523886938468985857873941286095792852119092176957705856203363869 * R129_768_lo ≤ 2 ^ 830341152090954301820310400079955726114089240281898879288130935 * D768 ∧ 2 ^ 830341152090954301820310400079955726114089240281898879288130935 * D768 ≤ 3 ^ 523886938468985857873941286095792852119092176957705856203363869 * R129_768_hi := by
  exact cf_propagate_step_22d 3 2 59446044120343859826727334155495287043155917866361324034452903 37506277967646537774260814662734241444738992781549474637460697 64241258997550870166131922160371703255911110201294796271139836 40531721708444943341640039286088217556196098681346365130491931 830341152090954301820310400079955726114089240281898879288130935 523886938468985857873941286095792852119092176957705856203363869 12 D768
    R127_768_lo R127_768_hi R128_768_lo R128_768_hi R129_768_lo R129_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c127_768_bounds.1 c127_768_bounds.2 c128_768_bounds.1 c128_768_bounds.2 (by decide) (by decide)
private theorem c130_768_bounds :
    2 ^ 2555264715270413775627063122400238881598178831046991434135532641 * R130_768_lo ≤ 3 ^ 1612192537115402516963463897573466773913472629554463933740583538 * D768 ∧ 3 ^ 1612192537115402516963463897573466773913472629554463933740583538 * D768 ≤ 2 ^ 2555264715270413775627063122400238881598178831046991434135532641 * R130_768_hi := by
  exact cf_propagate_step_22d 2 3 40531721708444943341640039286088217556196098681346365130491931 64241258997550870166131922160371703255911110201294796271139836 523886938468985857873941286095792852119092176957705856203363869 830341152090954301820310400079955726114089240281898879288130935 1612192537115402516963463897573466773913472629554463933740583538 2555264715270413775627063122400238881598178831046991434135532641 3 D768
    R128_768_lo R128_768_hi R129_768_lo R129_768_hi R130_768_lo R130_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c128_768_bounds.1 c128_768_bounds.2 c129_768_bounds.1 c129_768_bounds.2 (by decide) (by decide)
private theorem c131_768_bounds :
    3 ^ 2136079475584388374837405183669259626032564806512169789943947407 * R131_768_lo ≤ 2 ^ 3385605867361368077447373522480194607712268071328890313423663576 * D768 ∧ 2 ^ 3385605867361368077447373522480194607712268071328890313423663576 * D768 ≤ 3 ^ 2136079475584388374837405183669259626032564806512169789943947407 * R131_768_hi := by
  exact cf_propagate_step_22d 3 2 830341152090954301820310400079955726114089240281898879288130935 523886938468985857873941286095792852119092176957705856203363869 2555264715270413775627063122400238881598178831046991434135532641 1612192537115402516963463897573466773913472629554463933740583538 3385605867361368077447373522480194607712268071328890313423663576 2136079475584388374837405183669259626032564806512169789943947407 1 D768
    R129_768_lo R129_768_hi R130_768_lo R130_768_hi R131_768_lo R131_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c129_768_bounds.1 c129_768_bounds.2 c130_768_bounds.1 c130_768_bounds.2 (by decide) (by decide)
private theorem c132_768_bounds :
    2 ^ 19483294052077254162863930734801211920159519187691443001253850521 * R132_768_lo ≤ 3 ^ 12292589915037344391150489815919764904076296662115312883460320573 * D768 ∧ 3 ^ 12292589915037344391150489815919764904076296662115312883460320573 * D768 ≤ 2 ^ 19483294052077254162863930734801211920159519187691443001253850521 * R132_768_hi := by
  exact cf_propagate_step_22d 2 3 1612192537115402516963463897573466773913472629554463933740583538 2555264715270413775627063122400238881598178831046991434135532641 2136079475584388374837405183669259626032564806512169789943947407 3385605867361368077447373522480194607712268071328890313423663576 12292589915037344391150489815919764904076296662115312883460320573 19483294052077254162863930734801211920159519187691443001253850521 5 D768
    R130_768_lo R130_768_hi R131_768_lo R131_768_hi R132_768_lo R132_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c130_768_bounds.1 c130_768_bounds.2 c131_768_bounds.1 c131_768_bounds.2 (by decide) (by decide)
private theorem c133_768_bounds :
    3 ^ 14428669390621732765987894999589024530108861468627482673404267980 * R133_768_lo ≤ 2 ^ 22868899919438622240311304257281406527871787259020333314677514097 * D768 ∧ 2 ^ 22868899919438622240311304257281406527871787259020333314677514097 * D768 ≤ 3 ^ 14428669390621732765987894999589024530108861468627482673404267980 * R133_768_hi := by
  exact cf_propagate_step_22d 3 2 3385605867361368077447373522480194607712268071328890313423663576 2136079475584388374837405183669259626032564806512169789943947407 19483294052077254162863930734801211920159519187691443001253850521 12292589915037344391150489815919764904076296662115312883460320573 22868899919438622240311304257281406527871787259020333314677514097 14428669390621732765987894999589024530108861468627482673404267980 1 D768
    R131_768_lo R131_768_hi R132_768_lo R132_768_hi R133_768_lo R133_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c131_768_bounds.1 c131_768_bounds.2 c132_768_bounds.1 c132_768_bounds.2 (by decide) (by decide)
private theorem c134_768_bounds :
    2 ^ 339647892924217965527222190336740903310364540813976109406739047879 * R134_768_lo ≤ 3 ^ 214293961383741603114981019810166108325600357222900070311120072293 * D768 ∧ 3 ^ 214293961383741603114981019810166108325600357222900070311120072293 * D768 ≤ 2 ^ 339647892924217965527222190336740903310364540813976109406739047879 * R134_768_hi := by
  exact cf_propagate_step_22d 2 3 12292589915037344391150489815919764904076296662115312883460320573 19483294052077254162863930734801211920159519187691443001253850521 14428669390621732765987894999589024530108861468627482673404267980 22868899919438622240311304257281406527871787259020333314677514097 214293961383741603114981019810166108325600357222900070311120072293 339647892924217965527222190336740903310364540813976109406739047879 14 D768
    R132_768_lo R132_768_hi R133_768_lo R133_768_hi R134_768_lo R134_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c132_768_bounds.1 c132_768_bounds.2 c133_768_bounds.1 c133_768_bounds.2 (by decide) (by decide)
private theorem c135_768_bounds :
    3 ^ 228722630774363335880968914809755132855709218691527552984524340273 * R135_768_lo ≤ 2 ^ 362516792843656587767533494594022309838236328072996442721416561976 * D768 ∧ 2 ^ 362516792843656587767533494594022309838236328072996442721416561976 * D768 ≤ 3 ^ 228722630774363335880968914809755132855709218691527552984524340273 * R135_768_hi := by
  exact cf_propagate_step_22d 3 2 22868899919438622240311304257281406527871787259020333314677514097 14428669390621732765987894999589024530108861468627482673404267980 339647892924217965527222190336740903310364540813976109406739047879 214293961383741603114981019810166108325600357222900070311120072293 362516792843656587767533494594022309838236328072996442721416561976 228722630774363335880968914809755132855709218691527552984524340273 1 D768
    R133_768_lo R133_768_hi R134_768_lo R134_768_hi R135_768_lo R135_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c133_768_bounds.1 c133_768_bounds.2 c134_768_bounds.1 c134_768_bounds.2 (by decide) (by decide)
private theorem c136_768_bounds :
    2 ^ 702164685767874553294755684930763213148600868886972552128155609855 * R136_768_lo ≤ 3 ^ 443016592158104938995949934619921241181309575914427623295644412566 * D768 ∧ 3 ^ 443016592158104938995949934619921241181309575914427623295644412566 * D768 ≤ 2 ^ 702164685767874553294755684930763213148600868886972552128155609855 * R136_768_hi := by
  exact cf_propagate_step_22d 2 3 214293961383741603114981019810166108325600357222900070311120072293 339647892924217965527222190336740903310364540813976109406739047879 228722630774363335880968914809755132855709218691527552984524340273 362516792843656587767533494594022309838236328072996442721416561976 443016592158104938995949934619921241181309575914427623295644412566 702164685767874553294755684930763213148600868886972552128155609855 1 D768
    R134_768_lo R134_768_hi R135_768_lo R135_768_hi R136_768_lo R136_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c134_768_bounds.1 c134_768_bounds.2 c135_768_bounds.1 c135_768_bounds.2 (by decide) (by decide)
private theorem c137_768_bounds :
    3 ^ 6430954920987832481824267999488652509394043281493514279123546116197 * R137_768_lo ≤ 2 ^ 10192822393593900333894113083624707293918648492490612172515595099946 * D768 ∧ 2 ^ 10192822393593900333894113083624707293918648492490612172515595099946 * D768 ≤ 3 ^ 6430954920987832481824267999488652509394043281493514279123546116197 * R137_768_hi := by
  exact cf_propagate_step_22d 3 2 362516792843656587767533494594022309838236328072996442721416561976 228722630774363335880968914809755132855709218691527552984524340273 702164685767874553294755684930763213148600868886972552128155609855 443016592158104938995949934619921241181309575914427623295644412566 10192822393593900333894113083624707293918648492490612172515595099946 6430954920987832481824267999488652509394043281493514279123546116197 14 D768
    R135_768_lo R135_768_hi R136_768_lo R136_768_hi R137_768_lo R137_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c135_768_bounds.1 c135_768_bounds.2 c136_768_bounds.1 c136_768_bounds.2 (by decide) (by decide)
private theorem c138_768_bounds :
    2 ^ 21087809472955675221082981852180177800985897853868196897159345809747 * R138_768_lo ≤ 3 ^ 13304926434133769902644485933597226259969396138901456181542736644960 * D768 ∧ 3 ^ 13304926434133769902644485933597226259969396138901456181542736644960 * D768 ≤ 2 ^ 21087809472955675221082981852180177800985897853868196897159345809747 * R138_768_hi := by
  exact cf_propagate_step_22d 2 3 443016592158104938995949934619921241181309575914427623295644412566 702164685767874553294755684930763213148600868886972552128155609855 6430954920987832481824267999488652509394043281493514279123546116197 10192822393593900333894113083624707293918648492490612172515595099946 13304926434133769902644485933597226259969396138901456181542736644960 21087809472955675221082981852180177800985897853868196897159345809747 2 D768
    R136_768_lo R136_768_hi R137_768_lo R137_768_hi R138_768_lo R138_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c136_768_bounds.1 c136_768_bounds.2 c137_768_bounds.1 c137_768_bounds.2 (by decide) (by decide)
private theorem c139_768_bounds :
    3 ^ 46345734223389142189757725800280331289302231698197882823751756051077 * R139_768_lo ≤ 2 ^ 73456250812460925997143058640165240696876342054095202863993632529187 * D768 ∧ 2 ^ 73456250812460925997143058640165240696876342054095202863993632529187 * D768 ≤ 3 ^ 46345734223389142189757725800280331289302231698197882823751756051077 * R139_768_hi := by
  exact cf_propagate_step_22d 3 2 10192822393593900333894113083624707293918648492490612172515595099946 6430954920987832481824267999488652509394043281493514279123546116197 21087809472955675221082981852180177800985897853868196897159345809747 13304926434133769902644485933597226259969396138901456181542736644960 73456250812460925997143058640165240696876342054095202863993632529187 46345734223389142189757725800280331289302231698197882823751756051077 3 D768
    R137_768_lo R137_768_hi R138_768_lo R138_768_hi R139_768_lo R139_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c137_768_bounds.1 c137_768_bounds.2 c138_768_bounds.1 c138_768_bounds.2 (by decide) (by decide)
private theorem c140_768_bounds :
    2 ^ 94544060285416601218226040492345418497862239907963399761152978338934 * R140_768_lo ≤ 3 ^ 59650660657522912092402211733877557549271627837099339005294492696037 * D768 ∧ 3 ^ 59650660657522912092402211733877557549271627837099339005294492696037 * D768 ≤ 2 ^ 94544060285416601218226040492345418497862239907963399761152978338934 * R140_768_hi := by
  exact cf_propagate_step_22d 2 3 13304926434133769902644485933597226259969396138901456181542736644960 21087809472955675221082981852180177800985897853868196897159345809747 46345734223389142189757725800280331289302231698197882823751756051077 73456250812460925997143058640165240696876342054095202863993632529187 59650660657522912092402211733877557549271627837099339005294492696037 94544060285416601218226040492345418497862239907963399761152978338934 1 D768
    R138_768_lo R138_768_hi R139_768_lo R139_768_hi R140_768_lo R140_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c138_768_bounds.1 c138_768_bounds.2 c139_768_bounds.1 c139_768_bounds.2 (by decide) (by decide)
private theorem c141_768_bounds :
    3 ^ 165647055538434966374562149268035446387845487372396560834340741443151 * R141_768_lo ≤ 2 ^ 262544371383294128433595139624856077692600821870022002386299589207055 * D768 ∧ 2 ^ 262544371383294128433595139624856077692600821870022002386299589207055 * D768 ≤ 3 ^ 165647055538434966374562149268035446387845487372396560834340741443151 * R141_768_hi := by
  exact cf_propagate_step_22d 3 2 73456250812460925997143058640165240696876342054095202863993632529187 46345734223389142189757725800280331289302231698197882823751756051077 94544060285416601218226040492345418497862239907963399761152978338934 59650660657522912092402211733877557549271627837099339005294492696037 262544371383294128433595139624856077692600821870022002386299589207055 165647055538434966374562149268035446387845487372396560834340741443151 2 D768
    R139_768_lo R139_768_hi R140_768_lo R140_768_hi R141_768_lo R141_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c139_768_bounds.1 c139_768_bounds.2 c140_768_bounds.1 c140_768_bounds.2 (by decide) (by decide)
private theorem c142_768_bounds :
    2 ^ 619632803052004858085416319742057573883063883648007404533752156753044 * R142_768_lo ≤ 3 ^ 390944771734392844841526510269948450324962602581892460673975975582339 * D768 ∧ 3 ^ 390944771734392844841526510269948450324962602581892460673975975582339 * D768 ≤ 2 ^ 619632803052004858085416319742057573883063883648007404533752156753044 * R142_768_hi := by
  exact cf_propagate_step_22d 2 3 59650660657522912092402211733877557549271627837099339005294492696037 94544060285416601218226040492345418497862239907963399761152978338934 165647055538434966374562149268035446387845487372396560834340741443151 262544371383294128433595139624856077692600821870022002386299589207055 390944771734392844841526510269948450324962602581892460673975975582339 619632803052004858085416319742057573883063883648007404533752156753044 2 D768
    R140_768_lo R140_768_hi R141_768_lo R141_768_hi R142_768_lo R142_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c140_768_bounds.1 c140_768_bounds.2 c141_768_bounds.1 c141_768_bounds.2 (by decide) (by decide)
private theorem c143_768_bounds :
    3 ^ 556591827272827811216088659537983896712808089954289021508316717025490 * R143_768_lo ≤ 2 ^ 882177174435298986519011459366913651575664705518029406920051745960099 * D768 ∧ 2 ^ 882177174435298986519011459366913651575664705518029406920051745960099 * D768 ≤ 3 ^ 556591827272827811216088659537983896712808089954289021508316717025490 * R143_768_hi := by
  exact cf_propagate_step_22d 3 2 262544371383294128433595139624856077692600821870022002386299589207055 165647055538434966374562149268035446387845487372396560834340741443151 619632803052004858085416319742057573883063883648007404533752156753044 390944771734392844841526510269948450324962602581892460673975975582339 882177174435298986519011459366913651575664705518029406920051745960099 556591827272827811216088659537983896712808089954289021508316717025490 1 D768
    R141_768_lo R141_768_hi R142_768_lo R142_768_hi R143_768_lo R143_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c141_768_bounds.1 c141_768_bounds.2 c142_768_bounds.1 c142_768_bounds.2 (by decide) (by decide)
private theorem c144_768_bounds :
    2 ^ 4148341500793200804161462157209712180185722705720125032213959140593440 * R144_768_lo ≤ 3 ^ 2617312080825704089705881148421884037176194962399048546707242843684299 * D768 ∧ 3 ^ 2617312080825704089705881148421884037176194962399048546707242843684299 * D768 ≤ 2 ^ 4148341500793200804161462157209712180185722705720125032213959140593440 * R144_768_hi := by
  exact cf_propagate_step_22d 2 3 390944771734392844841526510269948450324962602581892460673975975582339 619632803052004858085416319742057573883063883648007404533752156753044 556591827272827811216088659537983896712808089954289021508316717025490 882177174435298986519011459366913651575664705518029406920051745960099 2617312080825704089705881148421884037176194962399048546707242843684299 4148341500793200804161462157209712180185722705720125032213959140593440 4 D768
    R142_768_lo R142_768_hi R143_768_lo R143_768_hi R144_768_lo R144_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c142_768_bounds.1 c142_768_bounds.2 c143_768_bounds.1 c143_768_bounds.2 (by decide) (by decide)
private theorem c145_768_bounds :
    3 ^ 3173903908098531900921969807959867933889003052353337568215559560709789 * R145_768_lo ≤ 2 ^ 5030518675228499790680473616576625831761387411238154439134010886553539 * D768 ∧ 2 ^ 5030518675228499790680473616576625831761387411238154439134010886553539 * D768 ≤ 3 ^ 3173903908098531900921969807959867933889003052353337568215559560709789 * R145_768_hi := by
  exact cf_propagate_step_22d 3 2 882177174435298986519011459366913651575664705518029406920051745960099 556591827272827811216088659537983896712808089954289021508316717025490 4148341500793200804161462157209712180185722705720125032213959140593440 2617312080825704089705881148421884037176194962399048546707242843684299 5030518675228499790680473616576625831761387411238154439134010886553539 3173903908098531900921969807959867933889003052353337568215559560709789 1 D768
    R143_768_lo R143_768_hi R144_768_lo R144_768_hi R145_768_lo R145_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c143_768_bounds.1 c143_768_bounds.2 c144_768_bounds.1 c144_768_bounds.2 (by decide) (by decide)
private theorem c146_768_bounds :
    2 ^ 24270416201707199966883356623516215507231272350672742788750002686807596 * R146_768_lo ≤ 3 ^ 15312927713219831693393760380261355772732207171812398819569481086523455 * D768 ∧ 3 ^ 15312927713219831693393760380261355772732207171812398819569481086523455 * D768 ≤ 2 ^ 24270416201707199966883356623516215507231272350672742788750002686807596 * R146_768_hi := by
  exact cf_propagate_step_22d 2 3 2617312080825704089705881148421884037176194962399048546707242843684299 4148341500793200804161462157209712180185722705720125032213959140593440 3173903908098531900921969807959867933889003052353337568215559560709789 5030518675228499790680473616576625831761387411238154439134010886553539 15312927713219831693393760380261355772732207171812398819569481086523455 24270416201707199966883356623516215507231272350672742788750002686807596 4 D768
    R144_768_lo R144_768_hi R145_768_lo R145_768_hi R146_768_lo R146_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c144_768_bounds.1 c144_768_bounds.2 c145_768_bounds.1 c145_768_bounds.2 (by decide) (by decide)
private theorem c147_768_bounds :
    3 ^ 125677325613857185448072052850050714115746660426852528124771408252897429 * R147_768_lo ≤ 2 ^ 199193848288886099525747326604706349889611566216620096749134032381014307 * D768 ∧ 2 ^ 199193848288886099525747326604706349889611566216620096749134032381014307 * D768 ≤ 3 ^ 125677325613857185448072052850050714115746660426852528124771408252897429 * R147_768_hi := by
  exact cf_propagate_step_22d 3 2 5030518675228499790680473616576625831761387411238154439134010886553539 3173903908098531900921969807959867933889003052353337568215559560709789 24270416201707199966883356623516215507231272350672742788750002686807596 15312927713219831693393760380261355772732207171812398819569481086523455 199193848288886099525747326604706349889611566216620096749134032381014307 125677325613857185448072052850050714115746660426852528124771408252897429 8 D768
    R145_768_lo R145_768_hi R146_768_lo R146_768_hi R147_768_lo R147_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c145_768_bounds.1 c145_768_bounds.2 c146_768_bounds.1 c146_768_bounds.2 (by decide) (by decide)
private theorem c148_768_bounds :
    2 ^ 223464264490593299492630683228222565396842838567292839537884035067821903 * R148_768_lo ≤ 3 ^ 140990253327077017141465813230312069888478867598664926944340889339420884 * D768 ∧ 3 ^ 140990253327077017141465813230312069888478867598664926944340889339420884 * D768 ≤ 2 ^ 223464264490593299492630683228222565396842838567292839537884035067821903 * R148_768_hi := by
  exact cf_propagate_step_22d 2 3 15312927713219831693393760380261355772732207171812398819569481086523455 24270416201707199966883356623516215507231272350672742788750002686807596 125677325613857185448072052850050714115746660426852528124771408252897429 199193848288886099525747326604706349889611566216620096749134032381014307 140990253327077017141465813230312069888478867598664926944340889339420884 223464264490593299492630683228222565396842838567292839537884035067821903 1 D768
    R146_768_lo R146_768_hi R147_768_lo R147_768_hi R148_768_lo R148_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c146_768_bounds.1 c146_768_bounds.2 c147_768_bounds.1 c147_768_bounds.2 (by decide) (by decide)
private theorem c149_768_bounds :
    3 ^ 266667578940934202589537866080362784004225528025517455069112297592318313 * R149_768_lo ≤ 2 ^ 422658112779479399018378009832928915286454404783912936287018067448836210 * D768 ∧ 2 ^ 422658112779479399018378009832928915286454404783912936287018067448836210 * D768 ≤ 3 ^ 266667578940934202589537866080362784004225528025517455069112297592318313 * R149_768_hi := by
  exact cf_propagate_step_22d 3 2 199193848288886099525747326604706349889611566216620096749134032381014307 125677325613857185448072052850050714115746660426852528124771408252897429 223464264490593299492630683228222565396842838567292839537884035067821903 140990253327077017141465813230312069888478867598664926944340889339420884 422658112779479399018378009832928915286454404783912936287018067448836210 266667578940934202589537866080362784004225528025517455069112297592318313 1 D768
    R147_768_lo R147_768_hi R148_768_lo R148_768_hi R149_768_lo R149_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c147_768_bounds.1 c147_768_bounds.2 c148_768_bounds.1 c148_768_bounds.2 (by decide) (by decide)
private theorem c150_768_bounds :
    2 ^ 646122377270072698511008693061151480683297243351205775824902102516658113 * R150_768_lo ≤ 3 ^ 407657832268011219731003679310674853892704395624182382013453186931739197 * D768 ∧ 3 ^ 407657832268011219731003679310674853892704395624182382013453186931739197 * D768 ≤ 2 ^ 646122377270072698511008693061151480683297243351205775824902102516658113 * R150_768_hi := by
  exact cf_propagate_step_22d 2 3 140990253327077017141465813230312069888478867598664926944340889339420884 223464264490593299492630683228222565396842838567292839537884035067821903 266667578940934202589537866080362784004225528025517455069112297592318313 422658112779479399018378009832928915286454404783912936287018067448836210 407657832268011219731003679310674853892704395624182382013453186931739197 646122377270072698511008693061151480683297243351205775824902102516658113 1 D768
    R148_768_lo R148_768_hi R149_768_lo R149_768_hi R150_768_lo R150_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c148_768_bounds.1 c148_768_bounds.2 c149_768_bounds.1 c149_768_bounds.2 (by decide) (by decide)
private theorem c151_768_bounds :
    3 ^ 1489641075744967861782548904012387345682338714898064601109471858387535904 * R151_768_lo ≤ 2 ^ 2361025244589697494551404089016383357336346134837530263761724374998810549 * D768 ∧ 2 ^ 2361025244589697494551404089016383357336346134837530263761724374998810549 * D768 ≤ 3 ^ 1489641075744967861782548904012387345682338714898064601109471858387535904 * R151_768_hi := by
  exact cf_propagate_step_22d 3 2 422658112779479399018378009832928915286454404783912936287018067448836210 266667578940934202589537866080362784004225528025517455069112297592318313 646122377270072698511008693061151480683297243351205775824902102516658113 407657832268011219731003679310674853892704395624182382013453186931739197 2361025244589697494551404089016383357336346134837530263761724374998810549 1489641075744967861782548904012387345682338714898064601109471858387535904 3 D768
    R149_768_lo R149_768_hi R150_768_lo R150_768_hi R151_768_lo R151_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c149_768_bounds.1 c149_768_bounds.2 c150_768_bounds.1 c150_768_bounds.2 (by decide) (by decide)
private theorem c152_768_bounds :
    2 ^ 12451248600218560171268029138143068267365027917538857094633523977510710858 * R152_768_lo ≤ 3 ^ 7855863210992850528643748199372611582304397970114505387560812478869418717 * D768 ∧ 3 ^ 7855863210992850528643748199372611582304397970114505387560812478869418717 * D768 ≤ 2 ^ 12451248600218560171268029138143068267365027917538857094633523977510710858 * R152_768_hi := by
  exact cf_propagate_step_22d 2 3 407657832268011219731003679310674853892704395624182382013453186931739197 646122377270072698511008693061151480683297243351205775824902102516658113 1489641075744967861782548904012387345682338714898064601109471858387535904 2361025244589697494551404089016383357336346134837530263761724374998810549 7855863210992850528643748199372611582304397970114505387560812478869418717 12451248600218560171268029138143068267365027917538857094633523977510710858 5 D768
    R150_768_lo R150_768_hi R151_768_lo R151_768_hi R152_768_lo R152_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c150_768_bounds.1 c150_768_bounds.2 c151_768_bounds.1 c151_768_bounds.2 (by decide) (by decide)
private theorem c153_768_bounds :
    3 ^ 9345504286737818390426297103384998927986736685012569988670284337256954621 * R153_768_lo ≤ 2 ^ 14812273844808257665819433227159451624701374052376387358395248352509521407 * D768 ∧ 2 ^ 14812273844808257665819433227159451624701374052376387358395248352509521407 * D768 ≤ 3 ^ 9345504286737818390426297103384998927986736685012569988670284337256954621 * R153_768_hi := by
  exact cf_propagate_step_22d 3 2 2361025244589697494551404089016383357336346134837530263761724374998810549 1489641075744967861782548904012387345682338714898064601109471858387535904 12451248600218560171268029138143068267365027917538857094633523977510710858 7855863210992850528643748199372611582304397970114505387560812478869418717 14812273844808257665819433227159451624701374052376387358395248352509521407 9345504286737818390426297103384998927986736685012569988670284337256954621 1 D768
    R151_768_lo R151_768_hi R152_768_lo R152_768_hi R153_768_lo R153_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c151_768_bounds.1 c151_768_bounds.2 c152_768_bounds.1 c152_768_bounds.2 (by decide) (by decide)
private theorem c154_768_bounds :
    2 ^ 27263522445026817837087462365302519892066401969915244453028772330020232265 * R154_768_lo ≤ 3 ^ 17201367497730668919070045302757610510291134655127075376231096816126373338 * D768 ∧ 3 ^ 17201367497730668919070045302757610510291134655127075376231096816126373338 * D768 ≤ 2 ^ 27263522445026817837087462365302519892066401969915244453028772330020232265 * R154_768_hi := by
  exact cf_propagate_step_22d 2 3 7855863210992850528643748199372611582304397970114505387560812478869418717 12451248600218560171268029138143068267365027917538857094633523977510710858 9345504286737818390426297103384998927986736685012569988670284337256954621 14812273844808257665819433227159451624701374052376387358395248352509521407 17201367497730668919070045302757610510291134655127075376231096816126373338 27263522445026817837087462365302519892066401969915244453028772330020232265 1 D768
    R152_768_lo R152_768_hi R153_768_lo R153_768_hi R154_768_lo R154_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c152_768_bounds.1 c152_768_bounds.2 c153_768_bounds.1 c153_768_bounds.2 (by decide) (by decide)
private theorem c155_768_bounds :
    3 ^ 26546871784468487309496342406142609438277871340139645364901381153383327959 * R155_768_lo ≤ 2 ^ 42075796289835075502906895592461971516767776022291631811424020682529753672 * D768 ∧ 2 ^ 42075796289835075502906895592461971516767776022291631811424020682529753672 * D768 ≤ 3 ^ 26546871784468487309496342406142609438277871340139645364901381153383327959 * R155_768_hi := by
  exact cf_propagate_step_22d 3 2 14812273844808257665819433227159451624701374052376387358395248352509521407 9345504286737818390426297103384998927986736685012569988670284337256954621 27263522445026817837087462365302519892066401969915244453028772330020232265 17201367497730668919070045302757610510291134655127075376231096816126373338 42075796289835075502906895592461971516767776022291631811424020682529753672 26546871784468487309496342406142609438277871340139645364901381153383327959 1 D768
    R153_768_lo R153_768_hi R154_768_lo R154_768_hi R155_768_lo R155_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c153_768_bounds.1 c153_768_bounds.2 c154_768_bounds.1 c154_768_bounds.2 (by decide) (by decide)
private theorem c156_768_bounds :
    2 ^ 69339318734861893339994357957764491408834177992206876264452793012549985937 * R156_768_lo ≤ 3 ^ 43748239282199156228566387708900219948569005995266720741132477969509701297 * D768 ∧ 3 ^ 43748239282199156228566387708900219948569005995266720741132477969509701297 * D768 ≤ 2 ^ 69339318734861893339994357957764491408834177992206876264452793012549985937 * R156_768_hi := by
  exact cf_propagate_step_22d 2 3 17201367497730668919070045302757610510291134655127075376231096816126373338 27263522445026817837087462365302519892066401969915244453028772330020232265 26546871784468487309496342406142609438277871340139645364901381153383327959 42075796289835075502906895592461971516767776022291631811424020682529753672 43748239282199156228566387708900219948569005995266720741132477969509701297 69339318734861893339994357957764491408834177992206876264452793012549985937 1 D768
    R154_768_lo R154_768_hi R155_768_lo R155_768_hi R156_768_lo R156_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c154_768_bounds.1 c154_768_bounds.2 c155_768_bounds.1 c155_768_bounds.2 (by decide) (by decide)
private theorem c157_768_bounds :
    3 ^ 114043350348866799766629117823943049335415883330673086847166337092402730553 * R157_768_lo ≤ 2 ^ 180754433759558862182895611507990954334436132006705384340329606707629725546 * D768 ∧ 2 ^ 180754433759558862182895611507990954334436132006705384340329606707629725546 * D768 ≤ 3 ^ 114043350348866799766629117823943049335415883330673086847166337092402730553 * R157_768_hi := by
  exact cf_propagate_step_22d 3 2 42075796289835075502906895592461971516767776022291631811424020682529753672 26546871784468487309496342406142609438277871340139645364901381153383327959 69339318734861893339994357957764491408834177992206876264452793012549985937 43748239282199156228566387708900219948569005995266720741132477969509701297 180754433759558862182895611507990954334436132006705384340329606707629725546 114043350348866799766629117823943049335415883330673086847166337092402730553 2 D768
    R155_768_lo R155_768_hi R156_768_lo R156_768_hi R157_768_lo R157_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c155_768_bounds.1 c155_768_bounds.2 c156_768_bounds.1 c156_768_bounds.2 (by decide) (by decide)
private theorem c158_768_bounds :
    2 ^ 250093752494420755522889969465755445743270309998912260604782399720179711483 * R158_768_lo ≤ 3 ^ 157791589631065955995195505532843269283984889325939807588298815061912431850 * D768 ∧ 3 ^ 157791589631065955995195505532843269283984889325939807588298815061912431850 * D768 ≤ 2 ^ 250093752494420755522889969465755445743270309998912260604782399720179711483 * R158_768_hi := by
  exact cf_propagate_step_22d 2 3 43748239282199156228566387708900219948569005995266720741132477969509701297 69339318734861893339994357957764491408834177992206876264452793012549985937 114043350348866799766629117823943049335415883330673086847166337092402730553 180754433759558862182895611507990954334436132006705384340329606707629725546 157791589631065955995195505532843269283984889325939807588298815061912431850 250093752494420755522889969465755445743270309998912260604782399720179711483 1 D768
    R156_768_lo R156_768_hi R157_768_lo R157_768_hi R158_768_lo R158_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c156_768_bounds.1 c156_768_bounds.2 c157_768_bounds.1 c157_768_bounds.2 (by decide) (by decide)
private theorem c159_768_bounds :
    3 ^ 745209708873130623747411139955316126471355440634432317200361597340052457953 * R159_768_lo ≤ 2 ^ 1181129443737241884274455489371012737307517372002354426759459205588348571478 * D768 ∧ 2 ^ 1181129443737241884274455489371012737307517372002354426759459205588348571478 * D768 ≤ 3 ^ 745209708873130623747411139955316126471355440634432317200361597340052457953 * R159_768_hi := by
  exact cf_propagate_step_22d 3 2 180754433759558862182895611507990954334436132006705384340329606707629725546 114043350348866799766629117823943049335415883330673086847166337092402730553 250093752494420755522889969465755445743270309998912260604782399720179711483 157791589631065955995195505532843269283984889325939807588298815061912431850 1181129443737241884274455489371012737307517372002354426759459205588348571478 745209708873130623747411139955316126471355440634432317200361597340052457953 4 D768
    R157_768_lo R157_768_hi R158_768_lo R158_768_hi R159_768_lo R159_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c157_768_bounds.1 c157_768_bounds.2 c158_768_bounds.1 c158_768_bounds.2 (by decide) (by decide)
private theorem c160_768_bounds :
    2 ^ 3793482083706146408346256437578793657665822426005975540883160016485225425917 * R160_768_lo ≤ 3 ^ 2393420716250457827237428925398791648698051211229236759189383607082069805709 * D768 ∧ 3 ^ 2393420716250457827237428925398791648698051211229236759189383607082069805709 * D768 ≤ 2 ^ 3793482083706146408346256437578793657665822426005975540883160016485225425917 * R160_768_hi := by
  exact cf_propagate_step_22d 2 3 157791589631065955995195505532843269283984889325939807588298815061912431850 250093752494420755522889969465755445743270309998912260604782399720179711483 745209708873130623747411139955316126471355440634432317200361597340052457953 1181129443737241884274455489371012737307517372002354426759459205588348571478 2393420716250457827237428925398791648698051211229236759189383607082069805709 3793482083706146408346256437578793657665822426005975540883160016485225425917 3 D768
    R158_768_lo R158_768_hi R159_768_lo R159_768_hi R160_768_lo R160_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c158_768_bounds.1 c158_768_bounds.2 c159_768_bounds.1 c159_768_bounds.2 (by decide) (by decide)
private theorem c161_768_bounds :
    3 ^ 17499154722626335414409413617746857667357713919239089631526046846914541097916 * R161_768_lo ≤ 2 ^ 27735504029680266742698250552422568340968274354044183212941579320984926552897 * D768 ∧ 2 ^ 27735504029680266742698250552422568340968274354044183212941579320984926552897 * D768 ≤ 3 ^ 17499154722626335414409413617746857667357713919239089631526046846914541097916 * R161_768_hi := by
  exact cf_propagate_step_22d 3 2 1181129443737241884274455489371012737307517372002354426759459205588348571478 745209708873130623747411139955316126471355440634432317200361597340052457953 3793482083706146408346256437578793657665822426005975540883160016485225425917 2393420716250457827237428925398791648698051211229236759189383607082069805709 27735504029680266742698250552422568340968274354044183212941579320984926552897 17499154722626335414409413617746857667357713919239089631526046846914541097916 7 D768
    R159_768_lo R159_768_hi R160_768_lo R160_768_hi R161_768_lo R161_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c159_768_bounds.1 c159_768_bounds.2 c160_768_bounds.1 c160_768_bounds.2 (by decide) (by decide)
private theorem c162_768_bounds :
    2 ^ 142471002232107480121837509199691635362507194196226891605591056621409858190402 * R162_768_lo ≤ 3 ^ 89889194329382134899284497014133079985486620807424684916819617841654775295289 * D768 ∧ 3 ^ 89889194329382134899284497014133079985486620807424684916819617841654775295289 * D768 ≤ 2 ^ 142471002232107480121837509199691635362507194196226891605591056621409858190402 * R162_768_hi := by
  exact cf_propagate_step_22d 2 3 2393420716250457827237428925398791648698051211229236759189383607082069805709 3793482083706146408346256437578793657665822426005975540883160016485225425917 17499154722626335414409413617746857667357713919239089631526046846914541097916 27735504029680266742698250552422568340968274354044183212941579320984926552897 89889194329382134899284497014133079985486620807424684916819617841654775295289 142471002232107480121837509199691635362507194196226891605591056621409858190402 5 D768
    R160_768_lo R160_768_hi R161_768_lo R161_768_hi R162_768_lo R162_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c160_768_bounds.1 c160_768_bounds.2 c161_768_bounds.1 c161_768_bounds.2 (by decide) (by decide)
private theorem c163_768_bounds :
    3 ^ 287166737710772740112262904660146097623817576341513144381984900371878866983783 * R163_768_lo ≤ 2 ^ 455148510726002707108210778151497474428489856942724858029714749185214501124103 * D768 ∧ 2 ^ 455148510726002707108210778151497474428489856942724858029714749185214501124103 * D768 ≤ 3 ^ 287166737710772740112262904660146097623817576341513144381984900371878866983783 * R163_768_hi := by
  exact cf_propagate_step_22d 3 2 27735504029680266742698250552422568340968274354044183212941579320984926552897 17499154722626335414409413617746857667357713919239089631526046846914541097916 142471002232107480121837509199691635362507194196226891605591056621409858190402 89889194329382134899284497014133079985486620807424684916819617841654775295289 455148510726002707108210778151497474428489856942724858029714749185214501124103 287166737710772740112262904660146097623817576341513144381984900371878866983783 3 D768
    R161_768_lo R161_768_hi R162_768_lo R162_768_hi R163_768_lo R163_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c161_768_bounds.1 c161_768_bounds.2 c162_768_bounds.1 c162_768_bounds.2 (by decide) (by decide)
private theorem c164_768_bounds :
    2 ^ 597619512958110187230048287351189109790997051138951749635305805806624359314505 * R164_768_lo ≤ 3 ^ 377055932040154875011547401674279177609304197148937829298804518213533642279072 * D768 ∧ 3 ^ 377055932040154875011547401674279177609304197148937829298804518213533642279072 * D768 ≤ 2 ^ 597619512958110187230048287351189109790997051138951749635305805806624359314505 * R164_768_hi := by
  exact cf_propagate_step_22d 2 3 89889194329382134899284497014133079985486620807424684916819617841654775295289 142471002232107480121837509199691635362507194196226891605591056621409858190402 287166737710772740112262904660146097623817576341513144381984900371878866983783 455148510726002707108210778151497474428489856942724858029714749185214501124103 377055932040154875011547401674279177609304197148937829298804518213533642279072 597619512958110187230048287351189109790997051138951749635305805806624359314505 1 D768
    R162_768_lo R162_768_hi R163_768_lo R163_768_hi R164_768_lo R164_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c162_768_bounds.1 c162_768_bounds.2 c163_768_bounds.1 c163_768_bounds.2 (by decide) (by decide)
private theorem c165_768_bounds :
    3 ^ 12352956562995728740481779758237079781121551885107523681943729483204955419914087 * R165_768_lo ≤ 2 ^ 19578972925385528698469755973389548987740395493389180846359500534997193999188263 * D768 ∧ 2 ^ 19578972925385528698469755973389548987740395493389180846359500534997193999188263 * D768 ≤ 3 ^ 12352956562995728740481779758237079781121551885107523681943729483204955419914087 * R165_768_hi := by
  exact cf_propagate_step_22d 3 2 455148510726002707108210778151497474428489856942724858029714749185214501124103 287166737710772740112262904660146097623817576341513144381984900371878866983783 597619512958110187230048287351189109790997051138951749635305805806624359314505 377055932040154875011547401674279177609304197148937829298804518213533642279072 19578972925385528698469755973389548987740395493389180846359500534997193999188263 12352956562995728740481779758237079781121551885107523681943729483204955419914087 32 D768
    R163_768_lo R163_768_hi R164_768_lo R164_768_hi R165_768_lo R165_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c163_768_bounds.1 c163_768_bounds.2 c164_768_bounds.1 c164_768_bounds.2 (by decide) (by decide)
private theorem c166_768_bounds :
    2 ^ 20176592438343638885699804260740738097531392544528132595994806340803818358502768 * R166_768_lo ≤ 3 ^ 12730012495035883615493327159911358958730856082256461511242534001418489062193159 * D768 ∧ 3 ^ 12730012495035883615493327159911358958730856082256461511242534001418489062193159 * D768 ≤ 2 ^ 20176592438343638885699804260740738097531392544528132595994806340803818358502768 * R166_768_hi := by
  exact cf_propagate_step_22d 2 3 377055932040154875011547401674279177609304197148937829298804518213533642279072 597619512958110187230048287351189109790997051138951749635305805806624359314505 12352956562995728740481779758237079781121551885107523681943729483204955419914087 19578972925385528698469755973389548987740395493389180846359500534997193999188263 12730012495035883615493327159911358958730856082256461511242534001418489062193159 20176592438343638885699804260740738097531392544528132595994806340803818358502768 1 D768
    R164_768_lo R164_768_hi R165_768_lo R165_768_hi R166_768_lo R166_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c164_768_bounds.1 c164_768_bounds.2 c165_768_bounds.1 c165_768_bounds.2 (by decide) (by decide)
private theorem c167_768_bounds :
    3 ^ 25082969058031612355975106918148438739852407967363985193186263484623444482107246 * R167_768_lo ≤ 2 ^ 39755565363729167584169560234130287085271788037917313442354306875801012357691031 * D768 ∧ 2 ^ 39755565363729167584169560234130287085271788037917313442354306875801012357691031 * D768 ≤ 3 ^ 25082969058031612355975106918148438739852407967363985193186263484623444482107246 * R167_768_hi := by
  exact cf_propagate_step_22d 3 2 19578972925385528698469755973389548987740395493389180846359500534997193999188263 12352956562995728740481779758237079781121551885107523681943729483204955419914087 20176592438343638885699804260740738097531392544528132595994806340803818358502768 12730012495035883615493327159911358958730856082256461511242534001418489062193159 39755565363729167584169560234130287085271788037917313442354306875801012357691031 25082969058031612355975106918148438739852407967363985193186263484623444482107246 1 D768
    R165_768_lo R165_768_hi R166_768_lo R166_768_hi R167_768_lo R167_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c165_768_bounds.1 c165_768_bounds.2 c166_768_bounds.1 c166_768_bounds.2 (by decide) (by decide)
private theorem c168_768_bounds :
    2 ^ 59932157802072806469869364494871025182803180582445446038349113216604830716193799 * R168_768_lo ≤ 3 ^ 37812981553067495971468434078059797698583264049620446704428797486041933544300405 * D768 ∧ 3 ^ 37812981553067495971468434078059797698583264049620446704428797486041933544300405 * D768 ≤ 2 ^ 59932157802072806469869364494871025182803180582445446038349113216604830716193799 * R168_768_hi := by
  exact cf_propagate_step_22d 2 3 12730012495035883615493327159911358958730856082256461511242534001418489062193159 20176592438343638885699804260740738097531392544528132595994806340803818358502768 25082969058031612355975106918148438739852407967363985193186263484623444482107246 39755565363729167584169560234130287085271788037917313442354306875801012357691031 37812981553067495971468434078059797698583264049620446704428797486041933544300405 59932157802072806469869364494871025182803180582445446038349113216604830716193799 1 D768
    R166_768_lo R166_768_hi R167_768_lo R167_768_hi R168_768_lo R168_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c166_768_bounds.1 c166_768_bounds.2 c167_768_bounds.1 c167_768_bounds.2 (by decide) (by decide)
private theorem c169_768_bounds :
    3 ^ 705716637013246539842406920323224797314351160860532025872904618233378248279514536 * R169_768_lo ≤ 2 ^ 1118534405801039684041818121141808740375729038521935342132638344774687965249179413 * D768 ∧ 2 ^ 1118534405801039684041818121141808740375729038521935342132638344774687965249179413 * D768 ≤ 3 ^ 705716637013246539842406920323224797314351160860532025872904618233378248279514536 * R169_768_hi := by
  exact cf_propagate_step_22d 3 2 39755565363729167584169560234130287085271788037917313442354306875801012357691031 25082969058031612355975106918148438739852407967363985193186263484623444482107246 59932157802072806469869364494871025182803180582445446038349113216604830716193799 37812981553067495971468434078059797698583264049620446704428797486041933544300405 1118534405801039684041818121141808740375729038521935342132638344774687965249179413 705716637013246539842406920323224797314351160860532025872904618233378248279514536 18 D768
    R167_768_lo R167_768_hi R168_768_lo R168_768_hi R169_768_lo R169_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c167_768_bounds.1 c167_768_bounds.2 c168_768_bounds.1 c168_768_bounds.2 (by decide) (by decide)
private theorem c170_768_bounds :
    2 ^ 1178466563603112490511687485636679765558532219104380788170987457991292795965373212 * R170_768_lo ≤ 3 ^ 743529618566314035813875354401284595012934424910152472577333415719420181823814941 * D768 ∧ 3 ^ 743529618566314035813875354401284595012934424910152472577333415719420181823814941 * D768 ≤ 2 ^ 1178466563603112490511687485636679765558532219104380788170987457991292795965373212 * R170_768_hi := by
  exact cf_propagate_step_22d 2 3 37812981553067495971468434078059797698583264049620446704428797486041933544300405 59932157802072806469869364494871025182803180582445446038349113216604830716193799 705716637013246539842406920323224797314351160860532025872904618233378248279514536 1118534405801039684041818121141808740375729038521935342132638344774687965249179413 743529618566314035813875354401284595012934424910152472577333415719420181823814941 1178466563603112490511687485636679765558532219104380788170987457991292795965373212 1 D768
    R168_768_lo R168_768_hi R169_768_lo R169_768_hi R170_768_lo R170_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c168_768_bounds.1 c168_768_bounds.2 c169_768_bounds.1 c169_768_bounds.2 (by decide) (by decide)
private theorem c171_768_bounds :
    3 ^ 2936305492712188647284032983527078582353154435590989443604904865391638793750959359 * R171_768_lo ≤ 2 ^ 4653934096610377155576880578051848037051325695835077706645600718748566353145299049 * D768 ∧ 2 ^ 4653934096610377155576880578051848037051325695835077706645600718748566353145299049 * D768 ≤ 3 ^ 2936305492712188647284032983527078582353154435590989443604904865391638793750959359 * R171_768_hi := by
  exact cf_propagate_step_22d 3 2 1118534405801039684041818121141808740375729038521935342132638344774687965249179413 705716637013246539842406920323224797314351160860532025872904618233378248279514536 1178466563603112490511687485636679765558532219104380788170987457991292795965373212 743529618566314035813875354401284595012934424910152472577333415719420181823814941 4653934096610377155576880578051848037051325695835077706645600718748566353145299049 2936305492712188647284032983527078582353154435590989443604904865391638793750959359 3 D768
    R169_768_lo R169_768_hi R170_768_lo R170_768_hi R171_768_lo R171_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c169_768_bounds.1 c169_768_bounds.2 c170_768_bounds.1 c170_768_bounds.2 (by decide) (by decide)
private theorem c172_768_bounds :
    2 ^ 10486334756823866801665448641740375839661183610774536201462188895488425502255971310 * R172_768_lo ≤ 3 ^ 6616140603990691330381941321455441759719243296092131359787143146502697769325733659 * D768 ∧ 3 ^ 6616140603990691330381941321455441759719243296092131359787143146502697769325733659 * D768 ≤ 2 ^ 10486334756823866801665448641740375839661183610774536201462188895488425502255971310 * R172_768_hi := by
  exact cf_propagate_step_22d 2 3 743529618566314035813875354401284595012934424910152472577333415719420181823814941 1178466563603112490511687485636679765558532219104380788170987457991292795965373212 2936305492712188647284032983527078582353154435590989443604904865391638793750959359 4653934096610377155576880578051848037051325695835077706645600718748566353145299049 6616140603990691330381941321455441759719243296092131359787143146502697769325733659 10486334756823866801665448641740375839661183610774536201462188895488425502255971310 2 D768
    R170_768_lo R170_768_hi R171_768_lo R171_768_hi R172_768_lo R172_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c170_768_bounds.1 c170_768_bounds.2 c171_768_bounds.1 c171_768_bounds.2 (by decide) (by decide)
private theorem c173_768_bounds :
    3 ^ 36017008512665645299193739590804287380949370916051646242540620597905127640379627654 * R173_768_lo ≤ 2 ^ 57085607880729711163904123786753727235357243749707758713956545196190693864425155599 * D768 ∧ 2 ^ 57085607880729711163904123786753727235357243749707758713956545196190693864425155599 * D768 ≤ 3 ^ 36017008512665645299193739590804287380949370916051646242540620597905127640379627654 * R173_768_hi := by
  exact cf_propagate_step_22d 3 2 4653934096610377155576880578051848037051325695835077706645600718748566353145299049 2936305492712188647284032983527078582353154435590989443604904865391638793750959359 10486334756823866801665448641740375839661183610774536201462188895488425502255971310 6616140603990691330381941321455441759719243296092131359787143146502697769325733659 57085607880729711163904123786753727235357243749707758713956545196190693864425155599 36017008512665645299193739590804287380949370916051646242540620597905127640379627654 5 D768
    R171_768_lo R171_768_hi R172_768_lo R172_768_hi R173_768_lo R173_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c171_768_bounds.1 c171_768_bounds.2 c172_768_bounds.1 c172_768_bounds.2 (by decide) (by decide)
private theorem c174_768_bounds :
    2 ^ 124657550518283289129473696215247830310375671110190053629375279287869813231106282508 * R174_768_lo ≤ 3 ^ 78650157629321981928769420503064016521617985128195423844868384342312953050084988967 * D768 ∧ 3 ^ 78650157629321981928769420503064016521617985128195423844868384342312953050084988967 * D768 ≤ 2 ^ 124657550518283289129473696215247830310375671110190053629375279287869813231106282508 * R174_768_hi := by
  exact cf_propagate_step_22d 2 3 6616140603990691330381941321455441759719243296092131359787143146502697769325733659 10486334756823866801665448641740375839661183610774536201462188895488425502255971310 36017008512665645299193739590804287380949370916051646242540620597905127640379627654 57085607880729711163904123786753727235357243749707758713956545196190693864425155599 78650157629321981928769420503064016521617985128195423844868384342312953050084988967 124657550518283289129473696215247830310375671110190053629375279287869813231106282508 2 D768
    R172_768_lo R172_768_hi R173_768_lo R173_768_hi R174_768_lo R174_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c172_768_bounds.1 c172_768_bounds.2 c173_768_bounds.1 c173_768_bounds.2 (by decide) (by decide)
private theorem c175_768_bounds :
    3 ^ 114667166141987627227963160093868303902567356044247070087409004940218080690464616621 * R175_768_lo ≤ 2 ^ 181743158399013000293377820002001557545732914859897812343331824484060507095531438107 * D768 ∧ 2 ^ 181743158399013000293377820002001557545732914859897812343331824484060507095531438107 * D768 ≤ 3 ^ 114667166141987627227963160093868303902567356044247070087409004940218080690464616621 * R175_768_hi := by
  exact cf_propagate_step_22d 3 2 57085607880729711163904123786753727235357243749707758713956545196190693864425155599 36017008512665645299193739590804287380949370916051646242540620597905127640379627654 124657550518283289129473696215247830310375671110190053629375279287869813231106282508 78650157629321981928769420503064016521617985128195423844868384342312953050084988967 181743158399013000293377820002001557545732914859897812343331824484060507095531438107 114667166141987627227963160093868303902567356044247070087409004940218080690464616621 1 D768
    R173_768_lo R173_768_hi R174_768_lo R174_768_hi R175_768_lo R175_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c173_768_bounds.1 c173_768_bounds.2 c174_768_bounds.1 c174_768_bounds.2 (by decide) (by decide)
private theorem c176_768_bounds :
    2 ^ 669887025715322290009607156221252502947574415689883490659370752740051334517700596829 * R176_768_lo ≤ 3 ^ 422651656055284863612658900784668928229320053260936634107095399162967195121478838830 * D768 ∧ 3 ^ 422651656055284863612658900784668928229320053260936634107095399162967195121478838830 * D768 ≤ 2 ^ 669887025715322290009607156221252502947574415689883490659370752740051334517700596829 * R176_768_hi := by
  exact cf_propagate_step_22d 2 3 78650157629321981928769420503064016521617985128195423844868384342312953050084988967 124657550518283289129473696215247830310375671110190053629375279287869813231106282508 114667166141987627227963160093868303902567356044247070087409004940218080690464616621 181743158399013000293377820002001557545732914859897812343331824484060507095531438107 422651656055284863612658900784668928229320053260936634107095399162967195121478838830 669887025715322290009607156221252502947574415689883490659370752740051334517700596829 3 D768
    R174_768_lo R174_768_hi R175_768_lo R175_768_hi R176_768_lo R176_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c174_768_bounds.1 c174_768_bounds.2 c175_768_bounds.1 c175_768_bounds.2 (by decide) (by decide)
private theorem c177_768_bounds :
    3 ^ 537318822197272490840622060878537232131887409305183704194504404103185275811943455451 * R177_768_lo ≤ 2 ^ 851630184114335290302984976223254060493307330549781303002702577224111841613232034936 * D768 ∧ 2 ^ 851630184114335290302984976223254060493307330549781303002702577224111841613232034936 * D768 ≤ 3 ^ 537318822197272490840622060878537232131887409305183704194504404103185275811943455451 * R177_768_hi := by
  exact cf_propagate_step_22d 3 2 181743158399013000293377820002001557545732914859897812343331824484060507095531438107 114667166141987627227963160093868303902567356044247070087409004940218080690464616621 669887025715322290009607156221252502947574415689883490659370752740051334517700596829 422651656055284863612658900784668928229320053260936634107095399162967195121478838830 851630184114335290302984976223254060493307330549781303002702577224111841613232034936 537318822197272490840622060878537232131887409305183704194504404103185275811943455451 1 D768
    R175_768_lo R175_768_hi R176_768_lo R176_768_hi R177_768_lo R177_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c175_768_bounds.1 c175_768_bounds.2 c176_768_bounds.1 c176_768_bounds.2 (by decide) (by decide)
private theorem c178_768_bounds :
    2 ^ 7482928498630004612433486966007284986894033060088133914680991370532946067423556876317 * R178_768_lo ≤ 3 ^ 4721202233633464790337635387812966785284419327702406267663130631988449401617026482438 * D768 ∧ 3 ^ 4721202233633464790337635387812966785284419327702406267663130631988449401617026482438 * D768 ≤ 2 ^ 7482928498630004612433486966007284986894033060088133914680991370532946067423556876317 * R178_768_hi := by
  exact cf_propagate_step_22d 2 3 422651656055284863612658900784668928229320053260936634107095399162967195121478838830 669887025715322290009607156221252502947574415689883490659370752740051334517700596829 537318822197272490840622060878537232131887409305183704194504404103185275811943455451 851630184114335290302984976223254060493307330549781303002702577224111841613232034936 4721202233633464790337635387812966785284419327702406267663130631988449401617026482438 7482928498630004612433486966007284986894033060088133914680991370532946067423556876317 8 D768
    R176_768_lo R176_768_hi R177_768_lo R177_768_hi R178_768_lo R178_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c176_768_bounds.1 c176_768_bounds.2 c177_768_bounds.1 c177_768_bounds.2 (by decide) (by decide)
private theorem c179_768_bounds :
    3 ^ 5258521055830737281178257448691504017416306737007589971857635036091634677428969937889 * R179_768_lo ≤ 2 ^ 8334558682744339902736471942230539047387340390637915217683693947757057909036788911253 * D768 ∧ 2 ^ 8334558682744339902736471942230539047387340390637915217683693947757057909036788911253 * D768 ≤ 3 ^ 5258521055830737281178257448691504017416306737007589971857635036091634677428969937889 * R179_768_hi := by
  exact cf_propagate_step_22d 3 2 851630184114335290302984976223254060493307330549781303002702577224111841613232034936 537318822197272490840622060878537232131887409305183704194504404103185275811943455451 7482928498630004612433486966007284986894033060088133914680991370532946067423556876317 4721202233633464790337635387812966785284419327702406267663130631988449401617026482438 8334558682744339902736471942230539047387340390637915217683693947757057909036788911253 5258521055830737281178257448691504017416306737007589971857635036091634677428969937889 1 D768
    R177_768_lo R177_768_hi R178_768_lo R178_768_hi R179_768_lo R179_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c177_768_bounds.1 c177_768_bounds.2 c178_768_bounds.1 c178_768_bounds.2 (by decide) (by decide)
private theorem c180_768_bounds :
    2 ^ 15817487181374344515169958908237824034281373450726049132364685318290003976460345787570 * R180_768_lo ≤ 3 ^ 9979723289464202071515892836504470802700726064709996239520765668080084079045996420327 * D768 ∧ 3 ^ 9979723289464202071515892836504470802700726064709996239520765668080084079045996420327 * D768 ≤ 2 ^ 15817487181374344515169958908237824034281373450726049132364685318290003976460345787570 * R180_768_hi := by
  exact cf_propagate_step_22d 2 3 4721202233633464790337635387812966785284419327702406267663130631988449401617026482438 7482928498630004612433486966007284986894033060088133914680991370532946067423556876317 5258521055830737281178257448691504017416306737007589971857635036091634677428969937889 8334558682744339902736471942230539047387340390637915217683693947757057909036788911253 9979723289464202071515892836504470802700726064709996239520765668080084079045996420327 15817487181374344515169958908237824034281373450726049132364685318290003976460345787570 1 D768
    R178_768_lo R178_768_hi R179_768_lo R179_768_hi R180_768_lo R180_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c178_768_bounds.1 c178_768_bounds.2 c179_768_bounds.1 c179_768_bounds.2 (by decide) (by decide)
private theorem c181_768_bounds :
    3 ^ 15238244345294939352694150285195974820117032801717586211378400704171718756474966358216 * R181_768_lo ≤ 2 ^ 24152045864118684417906430850468363081668713841363964350048379266047061885497134698823 * D768 ∧ 2 ^ 24152045864118684417906430850468363081668713841363964350048379266047061885497134698823 * D768 ≤ 3 ^ 15238244345294939352694150285195974820117032801717586211378400704171718756474966358216 * R181_768_hi := by
  exact cf_propagate_step_22d 3 2 8334558682744339902736471942230539047387340390637915217683693947757057909036788911253 5258521055830737281178257448691504017416306737007589971857635036091634677428969937889 15817487181374344515169958908237824034281373450726049132364685318290003976460345787570 9979723289464202071515892836504470802700726064709996239520765668080084079045996420327 24152045864118684417906430850468363081668713841363964350048379266047061885497134698823 15238244345294939352694150285195974820117032801717586211378400704171718756474966358216 1 D768
    R179_768_lo R179_768_hi R180_768_lo R180_768_hi R181_768_lo R181_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c179_768_bounds.1 c179_768_bounds.2 c180_768_bounds.1 c180_768_bounds.2 (by decide) (by decide)
private theorem c182_768_bounds :
    2 ^ 64121578909611713350982820609174550197618801133453977832461443850384127747454615185216 * R182_768_lo ≤ 3 ^ 40456211980054080776904193406896420442934791668145168662277567076423521591995929136759 * D768 ∧ 3 ^ 40456211980054080776904193406896420442934791668145168662277567076423521591995929136759 * D768 ≤ 2 ^ 64121578909611713350982820609174550197618801133453977832461443850384127747454615185216 * R182_768_hi := by
  exact cf_propagate_step_22d 2 3 9979723289464202071515892836504470802700726064709996239520765668080084079045996420327 15817487181374344515169958908237824034281373450726049132364685318290003976460345787570 15238244345294939352694150285195974820117032801717586211378400704171718756474966358216 24152045864118684417906430850468363081668713841363964350048379266047061885497134698823 40456211980054080776904193406896420442934791668145168662277567076423521591995929136759 64121578909611713350982820609174550197618801133453977832461443850384127747454615185216 2 D768
    R180_768_lo R180_768_hi R181_768_lo R181_768_hi R182_768_lo R182_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c180_768_bounds.1 c180_768_bounds.2 c181_768_bounds.1 c181_768_bounds.2 (by decide) (by decide)
private theorem c183_768_bounds :
    3 ^ 257975516225619424014119310726574497477725782810588598185043803162712848308450541178770 * R183_768_lo ≤ 2 ^ 408881519321788964523803354505515664267381520642087831344817042368351828370224825810119 * D768 ∧ 2 ^ 408881519321788964523803354505515664267381520642087831344817042368351828370224825810119 * D768 ≤ 3 ^ 257975516225619424014119310726574497477725782810588598185043803162712848308450541178770 * R183_768_hi := by
  exact cf_propagate_step_22d 3 2 24152045864118684417906430850468363081668713841363964350048379266047061885497134698823 15238244345294939352694150285195974820117032801717586211378400704171718756474966358216 64121578909611713350982820609174550197618801133453977832461443850384127747454615185216 40456211980054080776904193406896420442934791668145168662277567076423521591995929136759 408881519321788964523803354505515664267381520642087831344817042368351828370224825810119 257975516225619424014119310726574497477725782810588598185043803162712848308450541178770 6 D768
    R181_768_lo R181_768_hi R182_768_lo R182_768_hi R183_768_lo R183_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c181_768_bounds.1 c181_768_bounds.2 c182_768_bounds.1 c182_768_bounds.2 (by decide) (by decide)
private theorem c184_768_bounds :
    2 ^ 2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930 * R184_768_lo ≤ 3 ^ 1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379 * D768 ∧ 3 ^ 1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379 * D768 ≤ 2 ^ 2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930 * R184_768_hi := by
  exact cf_propagate_step_22d 2 3 40456211980054080776904193406896420442934791668145168662277567076423521591995929136759 64121578909611713350982820609174550197618801133453977832461443850384127747454615185216 257975516225619424014119310726574497477725782810588598185043803162712848308450541178770 408881519321788964523803354505515664267381520642087831344817042368351828370224825810119 1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379 2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930 6 D768
    R182_768_lo R182_768_hi R183_768_lo R183_768_hi R184_768_lo R184_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c182_768_bounds.1 c182_768_bounds.2 c183_768_bounds.1 c183_768_bounds.2 (by decide) (by decide)
private theorem c185_768_bounds :
    3 ^ 8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665 * R185_768_lo ≤ 2 ^ 12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769 * D768 ∧ 2 ^ 12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769 * D768 ≤ 3 ^ 8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665 * R185_768_hi := by
  exact cf_propagate_step_22d 3 2 408881519321788964523803354505515664267381520642087831344817042368351828370224825810119 257975516225619424014119310726574497477725782810588598185043803162712848308450541178770 2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930 1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379 12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769 8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665 5 D768
    R183_768_lo R183_768_hi R184_768_lo R184_768_hi R185_768_lo R185_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c183_768_bounds.1 c183_768_bounds.2 c184_768_bounds.1 c184_768_bounds.2 (by decide) (by decide)
private theorem c186_768_bounds :
    2 ^ 431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307 * R186_768_lo ≤ 3 ^ 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324 * D768 ∧ 3 ^ 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324 * D768 ≤ 2 ^ 431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307 * R186_768_hi := by
  exact cf_propagate_step_22d 2 3 1588309309333770624861620057766343405309289488531676757772540386052700611442699176209379 2517410694840345500493802947642268535801907924985980965901363698060495097968803570045930 8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665 12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324 431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307 33 D768
    R184_768_lo R184_768_hi R185_768_lo R185_768_hi R186_768_lo R186_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c184_768_bounds.1 c184_768_bounds.2 c185_768_bounds.1 c185_768_bounds.2 (by decide) (by decide)
private theorem c187_768_bounds :
    3 ^ 552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313 * R187_768_lo ≤ 2 ^ 875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383 * D768 ∧ 2 ^ 875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383 * D768 ≤ 3 ^ 552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313 * R187_768_hi := by
  exact cf_propagate_step_22d 3 2 12995934993523516466992818092716858343276921145571992660851635532670827318214242676039769 8199522062894472548322219599558291524024173225468972387047745733426215905521946422225665 431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324 875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383 552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313 2 D768
    R185_768_lo R185_768_hi R186_768_lo R186_768_hi R187_768_lo R187_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c185_768_bounds.1 c185_768_bounds.2 c186_768_bounds.1 c186_768_bounds.2 (by decide) (by decide)
private theorem c188_768_bounds :
    2 ^ 2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073 * R188_768_lo ≤ 3 ^ 1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950 * D768 ∧ 3 ^ 1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950 * D768 ≤ 2 ^ 2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073 * R188_768_hi := by
  exact cf_propagate_step_22d 2 3 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324 431383265481116388911256800007298593863940305728861738774005336276197796599038811879358307 552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313 875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383 1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950 2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073 2 D768
    R186_768_lo R186_768_hi R187_768_lo R187_768_hi R188_768_lo R188_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c186_768_bounds.1 c186_768_bounds.2 c187_768_bounds.1 c187_768_bounds.2 (by decide) (by decide)
private theorem c189_768_bounds :
    3 ^ 4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163 * R189_768_lo ≤ 2 ^ 7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602 * D768 ∧ 2 ^ 7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602 * D768 ≤ 3 ^ 4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163 * R189_768_hi := by
  exact cf_propagate_step_22d 3 2 875762465955756294289506418107314046071157532603295470208862308085066420516291866434756383 552544596832597201987311953285938218920238185083484503447744044911661866892855808641538313 2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073 1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950 7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602 4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163 3 D768
    R187_768_lo R187_768_hi R188_768_lo R188_768_hi R189_768_lo R189_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c187_768_bounds.1 c187_768_bounds.2 c188_768_bounds.1 c188_768_bounds.2 (by decide) (by decide)
private theorem c190_768_bounds :
    2 ^ 9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675 * R190_768_lo ≤ 3 ^ 6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113 * D768 ∧ 3 ^ 6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113 * D768 ≤ 2 ^ 9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675 * R190_768_hi := by
  exact cf_propagate_step_22d 2 3 1377261731050045768694118773415066401538583376095976772425836239412441559279378548392732950 2182908197392628977490269636221926686006255370935452679191729952446330637631622544748871073 4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163 7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602 6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113 9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675 1 D768
    R188_768_lo R188_768_hi R189_768_lo R189_768_hi R190_768_lo R190_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c188_768_bounds.1 c188_768_bounds.2 c189_768_bounds.1 c189_768_bounds.2 (by decide) (by decide)
private theorem c191_768_bounds :
    3 ^ 10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276 * R191_768_lo ≤ 2 ^ 17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277 * D768 ∧ 2 ^ 17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277 * D768 ≤ 3 ^ 10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276 * R191_768_hi := by
  exact cf_propagate_step_22d 3 2 7424487058133643226760315326773094104089923645409653507784052165424058333411159500681369602 4684329789982734508069668273531137423535988313371414820725252763148986544730991453819737163 9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675 6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113 17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277 10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276 1 D768
    R189_768_lo R189_768_hi R190_768_lo R190_768_hi R191_768_lo R191_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c189_768_bounds.1 c189_768_bounds.2 c190_768_bounds.1 c190_768_bounds.2 (by decide) (by decide)
private theorem c192_768_bounds :
    2 ^ 26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952 * R192_768_lo ≤ 3 ^ 16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389 * D768 ∧ 3 ^ 16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389 * D768 ≤ 2 ^ 26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952 * R192_768_hi := by
  exact cf_propagate_step_22d 2 3 6061591521032780276763787046946203825074571689467391593151089002561428104010370002212470113 9607395255526272204250584962995020790096179016345106186975782117870388971042782045430240675 10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276 17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277 16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389 26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952 1 D768
    R190_768_lo R190_768_hi R191_768_lo R191_768_hi R192_768_lo R192_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c190_768_bounds.1 c190_768_bounds.2 c191_768_bounds.1 c191_768_bounds.2 (by decide) (by decide)
private theorem c193_768_bounds :
    3 ^ 27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665 * R193_768_lo ≤ 2 ^ 43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229 * D768 ∧ 2 ^ 43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229 * D768 ≤ 3 ^ 27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665 * R193_768_hi := by
  exact cf_propagate_step_22d 3 2 17031882313659915431010900289768114894186102661754759694759834283294447304453941546111610277 10745921311015514784833455320477341248610560002838806413876341765710414648741361456032207276 26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952 16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389 43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229 27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665 1 D768
    R191_768_lo R191_768_hi R192_768_lo R192_768_hi R193_768_lo R193_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c191_768_bounds.1 c191_768_bounds.2 c192_768_bounds.1 c192_768_bounds.2 (by decide) (by decide)
private theorem c194_768_bounds :
    2 ^ 1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593 * R194_768_lo ≤ 3 ^ 815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674 * D768 ∧ 3 ^ 815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674 * D768 ≤ 2 ^ 1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593 * R194_768_hi := by
  exact cf_propagate_step_22d 2 3 16807512832048295061597242367423545073685131692306198007027430768271842752751731458244677389 26639277569186187635261485252763135684282281678099865881735616401164836275496723591541850952 27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665 43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229 815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674 1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593 29 D768
    R192_768_lo R192_768_hi R193_768_lo R193_768_hi R194_768_lo R194_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c192_768_bounds.1 c192_768_bounds.2 c193_768_bounds.1 c193_768_bounds.2 (by decide) (by decide)
private theorem c195_768_bounds :
    3 ^ 843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339 * R195_768_lo ≤ 2 ^ 1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822 * D768 ∧ 2 ^ 1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822 * D768 ≤ 3 ^ 843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339 * R195_768_hi := by
  exact cf_propagate_step_22d 3 2 43671159882846103066272385542531250578468384339854625576495450684459283579950665137653461229 27553434143063809846430697687900886322295691695145004420903772533982257401493092914276884665 1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593 815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674 1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822 843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339 1 D768
    R193_768_lo R193_768_hi R194_768_lo R194_768_hi R195_768_lo R195_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c193_768_bounds.1 c193_768_bounds.2 c194_768_bounds.1 c194_768_bounds.2 (by decide) (by decide)
private theorem c196_768_bounds :
    2 ^ 5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059 * R196_768_lo ≤ 3 ^ 3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691 * D768 ∧ 3 ^ 3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691 * D768 ≤ 2 ^ 5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059 * R196_768_hi := by
  exact cf_propagate_step_22d 2 3 815857102980898780608087475316549248420260190851511326213236834253757307396051425972274332674 1293102914171723176557160665986169402459865427533884007600103686250484060094066012583492226593 843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339 1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822 3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691 5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059 3 D768
    R194_768_lo R194_768_hi R195_768_lo R195_768_hi R196_768_lo R196_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c194_768_bounds.1 c194_768_bounds.2 c195_768_bounds.1 c195_768_bounds.2 (by decide) (by decide)
private theorem c197_768_bounds :
    3 ^ 7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721 * R197_768_lo ≤ 2 ^ 11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940 * D768 ∧ 2 ^ 11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940 * D768 ≤ 3 ^ 7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721 * R197_768_hi := by
  exact cf_propagate_step_22d 3 2 1336774074054569279623433051528700653038333811873738633176599136934943343674016677721145687822 843410537123962590454518173004450134742555882546656330634140606787739564797544518886551217339 5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059 3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691 11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940 7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721 2 D768
    R195_768_lo R195_768_hi R196_768_lo R196_768_hi R197_768_lo R197_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c195_768_bounds.1 c195_768_bounds.2 c196_768_bounds.1 c196_768_bounds.2 (by decide) (by decide)
private theorem c198_768_bounds :
    2 ^ 17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999 * R198_768_lo ≤ 3 ^ 10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412 * D768 ∧ 3 ^ 10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412 * D768 ≤ 2 ^ 17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999 * R198_768_hi := by
  exact cf_propagate_step_22d 2 3 3346088714352786551971641994329899652647927838491480318115658654616976001788684982631927984691 5303425136335431015427459820572271361574866863155099907129901097055314091116116045746929290059 7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721 11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940 10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412 17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999 1 D768
    R196_768_lo R196_768_hi R197_768_lo R197_768_hi R198_768_lo R198_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c196_768_bounds.1 c196_768_bounds.2 c197_768_bounds.1 c197_768_bounds.2 (by decide) (by decide)
private theorem c199_768_bounds :
    3 ^ 236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373 * R199_768_lo ≤ 2 ^ 374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919 * D768 ∧ 2 ^ 374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919 * D768 ≤ 3 ^ 236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373 * R199_768_hi := by
  exact cf_propagate_step_22d 3 2 11943624346725431310478352692673243376188067538183938447436401331045571525906248769215004267940 7535587965829535694397802161664249440038411559529616966865457916021691568374914484150407186721 17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999 10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412 374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919 236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373 21 D768
    R197_768_lo R197_768_hi R198_768_lo R198_768_hi R199_768_lo R199_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c197_768_bounds.1 c197_768_bounds.2 c198_768_bounds.1 c198_768_bounds.2 (by decide) (by decide)
private theorem c200_768_bounds :
    2 ^ 391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918 * R200_768_lo ≤ 3 ^ 246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785 * D768 ∧ 3 ^ 246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785 * D768 ≤ 2 ^ 391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918 * R200_768_hi := by
  exact cf_propagate_step_22d 2 3 10881676680182322246369444155994149092686339398021097284981116570638667570163599466782335171412 17247049483060862325905812513245514737762934401339038354566302428100885617022364814961933557999 236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373 374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919 246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785 391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918 1 D768
    R198_768_lo R198_768_hi R199_768_lo R199_768_hi R200_768_lo R200_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c198_768_bounds.1 c198_768_bounds.2 c199_768_bounds.1 c199_768_bounds.2 (by decide) (by decide)
private theorem c201_768_bounds :
    3 ^ 1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083 * R201_768_lo ≤ 2 ^ 2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427 * D768 ∧ 2 ^ 2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427 * D768 ≤ 3 ^ 1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083 * R201_768_hi := by
  exact cf_propagate_step_22d 3 2 374131663491003540154500415470829052869209689966303743893328752321164169483375909883415608985919 236050798249658302868156129437541380386451538917972659951468905899433710541810503286579445786373 391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918 246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785 2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427 1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083 6 D768
    R199_768_lo R199_768_hi R200_768_lo R200_768_hi R201_768_lo R201_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c199_768_bounds.1 c199_768_bounds.2 c200_768_bounds.1 c200_768_bounds.2 (by decide) (by decide)
private theorem c202_768_bounds :
    2 ^ 141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122 * R202_768_lo ≤ 3 ^ 89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101 * D768 ∧ 3 ^ 89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101 * D768 ≤ 2 ^ 141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122 * R202_768_hi := by
  exact cf_propagate_step_22d 2 3 246932474929840625114525573593535529479137878315993757236450022470072378111974102753361780957785 391378712974064402480406227984074567606972624367642782247895054749265055100398274698377542543918 1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083 2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427 89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101 141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122 52 D768
    R200_768_lo R200_768_hi R201_768_lo R201_768_hi R202_768_lo R202_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c200_768_bounds.1 c200_768_bounds.2 c201_768_bounds.1 c201_768_bounds.2 (by decide) (by decide)
private theorem c203_768_bounds :
    3 ^ 91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184 * R203_768_lo ≤ 2 ^ 144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549 * D768 ∧ 2 ^ 144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549 * D768 ≤ 3 ^ 91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184 * R203_768_hi := by
  exact cf_propagate_step_22d 3 2 2722403941335389955036937783375276458511045436172160437380699080816754500085765558073680864249427 1717645647828702053555309570998754557261278808813935203370169040719867979213655119806750131533083 141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122 89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101 144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549 91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184 1 D768
    R201_768_lo R201_768_hi R202_768_lo R202_768_hi R203_768_lo R203_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c201_768_bounds.1 c201_768_bounds.2 c202_768_bounds.1 c202_768_bounds.2 (by decide) (by decide)
private theorem c204_768_bounds :
    2 ^ 1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514 * R204_768_lo ≤ 3 ^ 819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573 * D768 ∧ 3 ^ 819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573 * D768 ≤ 2 ^ 1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514 * R204_768_hi := by
  exact cf_propagate_step_22d 2 3 89564506162022347409990623265528772507065635936640624332485240139903207297222040332704368620678101 141956383662414342064401170963498450410181335305319985526044247257220499059560207294529782483514122 91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184 144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549 819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573 1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514 8 D768
    R202_768_lo R202_768_hi R203_768_lo R203_768_hi R204_768_lo R204_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c202_768_bounds.1 c202_768_bounds.2 c203_768_bounds.1 c203_768_bounds.2 (by decide) (by decide)
private theorem c205_768_bounds :
    3 ^ 911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757 * R205_768_lo ≤ 2 ^ 1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063 * D768 ∧ 2 ^ 1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063 * D768 ≤ 3 ^ 911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757 * R205_768_hi := by
  exact cf_propagate_step_22d 3 2 144678787603749732019438108746873726868692380741492145963424946338037253559645972852603463347763549 91282151809851049463545932836527527064326914745454559535855409180623075276435695452511118752211184 1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514 819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573 1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063 911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757 1 D768
    R203_768_lo R203_768_hi R204_768_lo R204_768_hi R205_768_lo R205_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c203_768_bounds.1 c203_768_bounds.2 c204_768_bounds.1 c204_768_bounds.2 (by decide) (by decide)
private theorem c206_768_bounds :
    2 ^ 7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766 * R206_768_lo ≤ 3 ^ 4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601 * D768 ∧ 3 ^ 4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601 * D768 ≤ 2 ^ 7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766 * R206_768_hi := by
  exact cf_propagate_step_22d 2 3 819821720640830743118358085957748989021680953900277100619328513584887809508707603952793318638367573 1299386684492412198219906040938488265359720381237257153233443817961518527536727990115357489265622514 911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757 1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063 4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601 7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766 4 D768
    R204_768_lo R204_768_hi R205_768_lo R205_768_hi R206_768_lo R206_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c204_768_bounds.1 c204_768_bounds.2 c205_768_bounds.1 c205_768_bounds.2 (by decide) (by decide)
private theorem c207_768_bounds :
    3 ^ 63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171 * R207_768_lo ≤ 2 ^ 100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787 * D768 ∧ 2 ^ 100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787 * D768 ≤ 3 ^ 63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171 * R207_768_hi := by
  exact cf_propagate_step_22d 3 2 1444065472096161930239344149685361992228412761978749299196868764299555781096373962967960952613386063 911103872450681792581904018794276516086007868645731660155183922765510884785143299405304437390578757 7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766 4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601 100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787 63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171 14 D768
    R205_768_lo R205_768_hi R206_768_lo R206_768_hi R207_768_lo R207_768_hi
    (by decide) (by decide) (by decide) (by decide) (by decide) c205_768_bounds.1 c205_768_bounds.2 c206_768_bounds.1 c206_768_bounds.2 (by decide) (by decide)

set_option exponentiation.threshold 2048 in
/-- `2^400` Vertex Bootstrap for `m ≤ 18`-Circuit Cycles:
    combines `simons_de_weger_18_circuits_eddington_bound` (`> 9.55 × 10⁸¹ ≤ A`) with
    `x_min_pow2_floor_18` (`400 * 6810 ≤ A`) to prove **`2 ^ 400 ≤ x_min + 1`** and the
    lifted `2^400` linear-form squeeze, unlocking the `768`-bit `c[207]` Googol cascade. -/
theorem m_circuit_bootstrap_18_two_pow_400 (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hx_pos : 1 ≤ x_min)
    (hge : AllStartsGe x_min cs x_min) (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    9552446096702879977665974304982520342072397731683120803392048011894336563076693018 ≤ totalOddCircuits cs ∧
    2 ^ 400 ≤ x_min + 1 ∧
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * (2 ^ 400 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 400 := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) x_min = x_min := by
    rw [circuits_embed_it_22d cs x_min hv, hcyc]
  have hp_pos := totalCollatzPeriod_pos_22d cs x_min hne hv
  have hx_8m : 8388609 ≤ x_min :=
    nontrivial_cycle_all_ge_8388609 x_min (totalCollatzPeriodCircuits cs) hx_pos hp_pos
      hcol hnontriv 0
  obtain ⟨hA_edd, _, _⟩ :=
    simons_de_weger_18_circuits_eddington_bound cs x_min hne hm18 hx_pos hv hcyc hnontriv
  have hx_400 : 2 ^ 400 ≤ x_min + 1 := by
    have hfl := (x_min_pow2_floor_18 cs x_min hne hm_pos hm18 hv).2
    have hdiv : 400 ≤ totalOddCircuits cs / 6810 :=
      le_div_of_mul_le_22d (by decide)
        (Nat.le_trans
          (by decide : 400 * 6810 ≤ 9552446096702879977665974304982520342072397731683120803392048011894336563076693018)
          hA_edd)
    exact Nat.le_trans (pow_le_pow_exp_22d (by decide) hdiv) hfl
  obtain ⟨hratio, _, hlin_x, _⟩ :=
    m_circuit_vertex_squeeze x_min cs x_min hne hx_pos
      (Nat.le_trans hm18 (Nat.le_trans (by decide : 18 ≤ 8388609) hx_8m)) hx_pos
      hge hv hcyc hnontriv
  have hm_400 : cs.length ≤ 2 ^ 400 := Nat.le_trans hm18 (by decide : 18 ≤ 2 ^ 400)
  have hlin_400 :
      2 ^ totalStepsCircuits cs * (2 ^ 400 - cs.length) ≤ 3 ^ totalOddCircuits cs * 2 ^ 400 :=
    linear_squeeze_lift_M_22d (totalOddCircuits cs) (totalStepsCircuits cs)
      (x_min + 1) (2 ^ 400) cs.length (by decide) hx_400 hm_400 hlin_x
  exact ⟨hA_edd, hx_400, hratio, hlin_400⟩

set_option exponentiation.threshold 512 in
private theorem stage207_ov_ok_22d :
    2 * 63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171 * 18 < 2 ^ 400 := by
  decide

set_option exponentiation.threshold 512 in
private theorem stage207_ray_ok_22d :
    R207_768_lo * 18 < (R207_768_lo - D768) * 2 ^ 400 := by
  decide

private theorem stage207_mult_ok_22d :
    R207_768_hi ^ 9 * D768 < D768 ^ 9 * R206_768_lo := by
  decide

set_option exponentiation.threshold 512 in
/-- Googol-Scale `1.65 × 10¹⁰²` Period Theorem (`m ≤ 18` Circuits):
    combining `m_circuit_bootstrap_18_two_pow_400` (`2^400 ≤ x_min + 1`) with the `768`-bit CF
    cascade `c[12]..c[207]` and unimodular advance `a₂₀₈ = 9`, every nontrivial Collatz cycle
    decomposing into `≤ 18` canonical circuits satisfies:
    * **`638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ totalOddCircuits cs`**
    * **`1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ totalStepsCircuits cs`**
    * **`1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ totalCollatzPeriodCircuits cs`** (`> 165` Googols!). -/
theorem simons_de_weger_18_circuits_googol_bound (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ totalOddCircuits cs ∧
    1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ totalStepsCircuits cs ∧
    1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ totalCollatzPeriodCircuits cs := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs n hne hn hv hcyc hnontriv
  have hm18' : cs'.length ≤ 18 := by omega
  obtain ⟨hA_edd, _, hratio, hlin400⟩ :=
    m_circuit_bootstrap_18_two_pow_400 cs' x_min hne' hm18' hx_min_pos hge' hv' hcyc' hx_min_nontriv
  rw [hodd'] at hA_edd
  rw [hodd', hsteps'] at hratio
  rw [hodd', hsteps', hlen'] at hlin400
  have hA_pos : 1 ≤ totalOddCircuits cs :=
    Nat.le_trans (by decide : 1 ≤ 9552446096702879977665974304982520342072397731683120803392048011894336563076693018) hA_edd
  have hlin400_18 :
      2 ^ totalStepsCircuits cs * (2 ^ 400 - 18) ≤ 3 ^ totalOddCircuits cs * 2 ^ 400 := by
    have hm : 2 ^ 400 - 18 ≤ 2 ^ 400 - cs.length := Nat.sub_le_sub_left hm18 (2 ^ 400)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hm) hlin400
  obtain ⟨hA_g, hS_g⟩ :=
    cf_unimodular_advance_22d
      4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601
      7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766
      63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171
      100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787
      9 D768 R206_768_lo R207_768_lo R207_768_hi (2 ^ 400) 18
      (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos (by decide) (by decide) (by decide) (by decide) (by decide)
      hratio hlin400_18 c206_768_bounds.1 c207_768_bounds.1 c207_768_bounds.2
      stage207_ov_ok_22d stage207_ray_ok_22d stage207_mult_ok_22d
  have hA_lo : 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ totalOddCircuits cs := hA_g
  have hS_lo : 1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ totalStepsCircuits cs := hS_g
  have hp_eq := totalCollatzPeriod_eq_odd_add_steps_22d cs
  have hP_lo : 1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ totalCollatzPeriodCircuits cs := by
    rw [hp_eq]
    exact Nat.le_trans
      (by decide : 1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 + 1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636)
      (Nat.add_le_add hA_lo hS_lo)
  exact ⟨hA_lo, hS_lo, hP_lo⟩

/-- Googol-Scale `1`-Circuit Lower Bound (`p ≥ 1.65 × 10¹⁰²`):
    every nontrivial `1`-circuit cycle `(a, b)` at minimum element `n` satisfies
    `> 6.38 × 10¹⁰¹ ≤ a`, `> 1.01 × 10¹⁰² ≤ a + b`, `> 1.65 × 10¹⁰² ≤ 2 * a + b`,
    `2 ^ a ≤ n + 1`, and `∀ k ≤ A₂₀₇, 2 ^ k ≤ n + 1`. -/
theorem steiner_one_circuit_googol_bound (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ a ∧
    1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ a + b ∧
    1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ 2 * a + b ∧
    2 ^ a ≤ n + 1 ∧
    (∀ k, k ≤ 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 → 2 ^ k ≤ n + 1) := by
  have hv : ValidCircuits [(a, b)] n := ⟨ha, hb, hodd, heven, trivial⟩
  have hsc : iterShortcut (totalStepsCircuits [(a, b)]) n = n := by
    simp only [totalStepsCircuits, Nat.add_zero]
    exact hcyc
  have hsdw := simons_de_weger_18_circuits_googol_bound [(a, b)] n
    (List.cons_ne_nil (a, b) []) (by simp) hn hv hsc hnontriv
  change
    638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ a + 0 ∧
      1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ (a + b) + 0 ∧
      1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ (2 * a + b) + 0
    at hsdw
  have hmin : 2 ^ a ≤ n + 1 := by
    have hdiv := circuit_local_min_divisibility a n hodd
    have hpos := one_le_pow_pos 2 a (by omega)
    omega
  have ha_lo : 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 ≤ a := by omega
  have hab_lo : 1012107103496627067906390293691724628954829499130255356344918249040519130731997301349874992786536374636 ≤ a + b := by omega
  have hp_lo : 1650675588893675551628091690599681956640255030232844400461319141123391559739397327365863597776738408947 ≤ 2 * a + b := by omega
  refine ⟨ha_lo, hab_lo, hp_lo, hmin, ?_⟩
  intro k hk
  have hk_a : k ≤ a := Nat.le_trans hk ha_lo
  exact Nat.le_trans (pow_le_pow_exp_22d (by decide : 1 ≤ 2) hk_a) hmin

/-- Universal Parametric `m ≤ 18` Vertex Exponential Tower:
    for EVERY exponent `E ≤ 93769234272694344158840146388833675137360577254418361837944330702330753158208520707193627751865203` (`> 9.37 × 10⁹⁷`),
    every `m ≤ 18`-circuit cycle minimum element satisfies `2 ^ E ≤ x_min + 1`. -/
theorem x_min_exp_tower_18_circuits (cs : List (Nat × Nat)) (x_min : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hx_pos : 1 ≤ x_min)
    (hv : ValidCircuits cs x_min)
    (hcyc : iterShortcut (totalStepsCircuits cs) x_min = x_min)
    (hnontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4)) :
    ∀ E, E ≤ 93769234272694344158840146388833675137360577254418361837944330702330753158208520707193627751865203 → 2 ^ E ≤ x_min + 1 := by
  intro E hE
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨hA_lo, _, _⟩ :=
    simons_de_weger_18_circuits_googol_bound cs x_min hne hm18 hx_pos hv hcyc hnontriv
  have hdiv : E ≤ totalOddCircuits cs / 6810 := by
    have hm1 : 6810 * E ≤ 6810 * 93769234272694344158840146388833675137360577254418361837944330702330753158208520707193627751865203 := Nat.mul_le_mul_left 6810 hE
    have hm2 : 6810 * 93769234272694344158840146388833675137360577254418361837944330702330753158208520707193627751865203 ≤ 638568485397048483721701396907957327685425531102589044116400892082872429007400026015988604990202034311 := by decide
    have hmA : E * 6810 ≤ totalOddCircuits cs :=
      Nat.le_trans (by rw [Nat.mul_comm]; exact hm1) (Nat.le_trans hm2 hA_lo)
    exact le_div_of_mul_le_22d (by decide : 0 < 6810) hmA
  exact Nat.le_trans (pow_le_pow_exp_22d (by decide : 1 ≤ 2) hdiv)
    (x_min_pow2_floor_18 cs x_min hne hm_pos hm18 hv).2

end CollatzLean
