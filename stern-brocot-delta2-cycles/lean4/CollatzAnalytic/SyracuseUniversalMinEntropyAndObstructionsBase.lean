/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.SyracuseMinEntropyTransitionBase
import CollatzAnalytic.SyracuseMinEntropy5TransitionBase
import Mathlib.Tactic

/-!
# Universal Odd-Prime Syracuse Min-Entropy Transition and Obstructions Base (`SB #758` File 4)

Unconditional zero-axiom formalisation of the universal all-odd-prime-`p` Syracuse min-entropy
critical transition at `α_crit^(p) = log_2(p / (p - 1))` (`z = (p - 1) / p`, `γ = p`,
`H_∞ = log p`), together with:
1. Canonical fixed-point sequence `r_k = -(p - 2)⁻¹ mod p^k` (`r_k ≡ (p + 1) / 2 mod p`),
   recovering `3^k - 1` at `p = 3` and `syracuseNegThird5 k` at `p = 5`.
2. Critical identities, strict antitonicity `α_crit^(p₂) < α_crit^(p₁)` for `3 ≤ p₁ < p₂`,
   subcritical strict contraction and one-defect exponential decay, critical non-contraction,
   and supercritical exponential blow-up for every odd prime `p`.
3. Artin-primitive order certifications `orderOf (2 : ZMod (p^2)) = p * (p - 1)` for all seven
   primes `p ∈ {3, 5, 11, 13, 19, 29, 37}`.
4. Explicit non-primitive-root obstructions at `p = 7` and `p = 17` and the Wieferich prime
   obstruction at `p = 1093`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. Zero unfinished proofs, kernel-only reduction, default
heartbeat limits, pure `Finset` sums.
-/

namespace CollatzAnalytic

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Universal Definitions -/
/-- Universal critical exponent `α_crit^(p) = log (p / (p - 1)) / log 2`. -/
noncomputable def syracuseAlphaCritP (p : ℕ) : ℝ :=
  Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2
/-- Canonical representative in `[0, p^k)` of `-(p - 2)⁻¹ mod p^k`. -/
def syracuseNegInvPMinus2 (p k : ℕ) : ℕ :=
  (-((p - 2 : ℕ) : ZMod (p ^ k))⁻¹).val
/-! ## Section 2: Arithmetic Properties of `syracuseNegInvPMinus2` -/

private lemma univME_coprime_p_sub_two_pow {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    Nat.Coprime (p - 2) (p ^ k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm.pow_right k
  have := Nat.le_of_dvd (by omega) hd; omega

private lemma univME_isUnit_p_sub_two {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    IsUnit ((p - 2 : ℕ) : ZMod (p ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact univME_coprime_p_sub_two_pow hp hp_odd

lemma syracuseNegInvPMinus2_lt {p k : ℕ} (hp : 0 < p) :
    syracuseNegInvPMinus2 p k < p ^ k := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp k).ne'⟩
  exact ZMod.val_lt _

lemma syracuseNegInvPMinus2_mul_eq_neg_one {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ((p - 2 : ℕ) : ZMod (p ^ k)) * (syracuseNegInvPMinus2 p k : ZMod (p ^ k)) = -1 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  unfold syracuseNegInvPMinus2
  rw [ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _ (univME_isUnit_p_sub_two hp hp_odd)]

lemma syracuseNegInvPMinus2_mod_p {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    syracuseNegInvPMinus2 p k % p = (p + 1) / 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmul := syracuseNegInvPMinus2_mul_eq_neg_one (k := k) hp hp_odd
  have hZ : ((p - 2 : ℕ) : ZMod p) * (syracuseNegInvPMinus2 p k : ZMod p) = -1 := by
    simpa [map_mul, map_neg, map_one, map_natCast] using
      congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hmul
  have h2half : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have h := congrArg (Nat.cast (R := ZMod p)) (show 2 * ((p + 1) / 2) = p + 1 by omega)
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using h
  have hp2_eq : ((p - 2 : ℕ) : ZMod p) = -(2 : ZMod p) := by
    have hc := congrArg (Nat.cast (R := ZMod p)) (show (p - 2) + 2 = p by omega)
    rw [Nat.cast_add, ZMod.natCast_self] at hc
    exact eq_neg_of_add_eq_zero_left hc
  rw [hp2_eq, neg_mul] at hZ
  have h2r : (2 : ZMod p) * (syracuseNegInvPMinus2 p k : ZMod p) = 1 :=
    neg_injective (by simpa using hZ)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hval := congrArg ZMod.val (mul_left_cancel₀ h2ne (h2r.trans h2half.symm))
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (p + 1) / 2 < p)] at hval
  exact hval

lemma syracuseNegInvPMinus2_mem_coprimeModP {p k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    syracuseNegInvPMinus2 p k ∈ coprimeModP p k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt := syracuseNegInvPMinus2_lt (k := k) hp.pos
  have hmod := syracuseNegInvPMinus2_mod_p hp hp_odd hk
  exact coprimeModP_mem_iff.mpr ⟨hlt, by omega⟩

lemma syracuseNegInvPMinus2_three_eq (k : ℕ) :
    syracuseNegInvPMinus2 3 k = 3 ^ k - 1 := by
  have : NeZero (3 ^ k) := ⟨(pow_pos (by decide : 0 < 3) k).ne'⟩
  unfold syracuseNegInvPMinus2
  have h1 : (((3 - 2 : ℕ) : ZMod (3 ^ k))⁻¹) = 1 := by simp
  have hpos : 0 < 3 ^ k := pow_pos (by decide) k
  rw [h1, show (-1 : ZMod (3 ^ k)) = ((3 ^ k - 1 : ℕ) : ZMod (3 ^ k)) by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), ZMod.natCast_self, zero_sub, Nat.cast_one],
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma univME_five_pow_mod_three (k : ℕ) :
    5 ^ k % 3 = if k % 2 = 1 then 2 else 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hm : m % 2 = 1
      · simp [hm, show (m + 1) % 2 = 0 by omega]
      · simp [hm, show (m + 1) % 2 = 1 by omega]

lemma syracuseNegInvPMinus2_five_eq (k : ℕ) (hk : 1 ≤ k) :
    syracuseNegInvPMinus2 5 k = syracuseNegThird5 k := by
  have : NeZero (5 ^ k) := ⟨(pow_pos (by decide : 0 < 5) k).ne'⟩
  have hmul1 := syracuseNegInvPMinus2_mul_eq_neg_one (p := 5) (k := k) (by decide) (by decide)
  have hmod := univME_five_pow_mod_three k
  have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by decide)
  have hnat : 3 * syracuseNegThird5 k + 1 = if k % 2 = 1 then 2 * 5 ^ k else 5 ^ k := by
    unfold syracuseNegThird5
    by_cases hk' : k % 2 = 1 <;> simp only [hk', ↓reduceIte] at hmod ⊢ <;> omega
  have hR : ((if k % 2 = 1 then 2 * 5 ^ k else 5 ^ k : ℕ) : ZMod (5 ^ k)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_refl _
  have hc := congrArg (Nat.cast (R := ZMod (5 ^ k))) hnat
  rw [hR, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hc
  have hmul2 : ((5 - 2 : ℕ) : ZMod (5 ^ k)) * (syracuseNegThird5 k : ZMod (5 ^ k)) = -1 :=
    eq_neg_of_add_eq_zero_left hc
  have hval := congrArg ZMod.val
    ((univME_isUnit_p_sub_two (p := 5) (k := k) (by decide) (by decide)).mul_left_cancel
      (hmul1.trans hmul2.symm))
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (syracuseNegInvPMinus2_lt (p := 5) (k := k) (by decide)),
    Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (syracuseNegThird5_mem_coprimeModP k hk)).1] at hval
  exact hval

/-! ## Section 3: Critical-Point Identities, Antitonicity, and Word Contraction -/

lemma syracuseAlphaCritP_three_eq : syracuseAlphaCritP 3 = syracuseAlphaCrit := by
  unfold syracuseAlphaCritP syracuseAlphaCrit; norm_num
lemma syracuseAlphaCritP_five_eq : syracuseAlphaCritP 5 = syracuseAlphaCrit5 := by
  unfold syracuseAlphaCritP syracuseAlphaCrit5; norm_num

private lemma univME_two_rpow_neg_crit {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℝ) ^ (-syracuseAlphaCritP p) = ((p : ℝ) - 1) / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold syracuseAlphaCritP
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.log 2 * -(Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2) =
      -Real.log ((p : ℝ) / ((p : ℝ) - 1)) by field_simp [hlog2_ne],
    Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]

/-- Fundamental identities at the universal critical exponent `α_crit^(p) = log_2(p / (p - 1))`. -/
theorem critical_point_identitiesP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    0 < syracuseAlphaCritP p ∧ syracuseAlphaCritP p < 1 ∧
      (2 : ℝ) ^ (-syracuseAlphaCritP p) = ((p : ℝ) - 1) / (p : ℝ) ∧
      syracuseGamma (syracuseAlphaCritP p) = (p : ℝ) ∧
      syracuseMinEntropy (syracuseAlphaCritP p) = Real.log (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hgt1 : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlt2 : (p : ℝ) / ((p : ℝ) - 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hpow := univME_two_rpow_neg_crit hp hp_odd
  have hgamma : syracuseGamma (syracuseAlphaCritP p) = (p : ℝ) := by
    unfold syracuseGamma; rw [hpow]; field_simp [(by linarith : (p : ℝ) ≠ 0)]; norm_num
  exact ⟨div_pos (Real.log_pos hgt1) hlog2_pos,
    (div_lt_one hlog2_pos).mpr (Real.log_lt_log (by linarith) hlt2),
    hpow, hgamma, by unfold syracuseMinEntropy; rw [hgamma]⟩

/-- Strict antitonicity of the critical exponent: `α_crit^(p₂) < α_crit^(p₁)` for `3 ≤ p₁ < p₂`. -/
theorem syracuseAlphaCritP_strictAnti {p₁ p₂ : ℕ} (hp₁ : 3 ≤ p₁) (hlt : p₁ < p₂) :
    syracuseAlphaCritP p₂ < syracuseAlphaCritP p₁ := by
  have hp1R : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
  have hltR : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast hlt
  have hfrac : (p₂ : ℝ) / ((p₂ : ℝ) - 1) < (p₁ : ℝ) / ((p₁ : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  unfold syracuseAlphaCritP
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos (by linarith) (by linarith)) hfrac)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))

private lemma univME_p_div_syracuseGamma (p : ℕ) (α : ℝ) :
    (p : ℝ) / syracuseGamma α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by unfold syracuseGamma; rw [div_inv_eq_mul]
private lemma univME_two_rpow_neg_gt_iff {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} :
    (((p : ℝ) - 1) / (p : ℝ)) < (2 : ℝ) ^ (-α) ↔ α < syracuseAlphaCritP p := by
  rw [← univME_two_rpow_neg_crit hp hp_odd, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith
private lemma univME_two_rpow_neg_lt_iff {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} :
    (2 : ℝ) ^ (-α) < ((p : ℝ) - 1) / (p : ℝ) ↔ syracuseAlphaCritP p < α := by
  rw [← univME_two_rpow_neg_crit hp hp_odd, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Universal subcritical strict contraction for every odd prime `p` and `0 < α < α_crit^(p)`. -/
theorem subcritical_strict_contractionP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {α : ℝ} (hα : 0 < α) (hcrit : α < syracuseAlphaCritP p) :
    (p : ℝ) < syracuseGamma α ∧ Real.log (p : ℝ) < syracuseMinEntropy α ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a : Fin L → ℕ, (∀ i, 1 ≤ a i) →
        (p : ℝ) ^ L * syracuseWordWeight α a ≤ ((p : ℝ) / syracuseGamma α) ^ L ∧
          ((p : ℝ) / syracuseGamma α) ^ L < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hz_gt := (univME_two_rpow_neg_gt_iff hp hp_odd).mpr hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [hz_b.2]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hgamma : (p : ℝ) < syracuseGamma α := by
    unfold syracuseGamma; rw [lt_inv_comm₀ hp_pos hden_pos]
    rw [show (p : ℝ)⁻¹ = 1 - ((p : ℝ) - 1) / (p : ℝ) by field_simp [hp_pos.ne']; ring]
    linarith
  have hent : Real.log (p : ℝ) < syracuseMinEntropy α := by
    unfold syracuseMinEntropy; exact Real.log_lt_log hp_pos hgamma
  have hr_pos : 0 < (p : ℝ) / syracuseGamma α := div_pos hp_pos (by linarith)
  have hr_lt : (p : ℝ) / syracuseGamma α < 1 := (div_lt_one (by linarith)).mpr hgamma
  refine ⟨hgamma, hent, fun L hL a _ha => ⟨?_, pow_lt_one₀ hr_pos.le hr_lt (by omega)⟩⟩
  unfold syracuseWordWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_pow, ← univME_p_div_syracuseGamma]
  have hprod_le : ∏ i : Fin L, ((2 : ℝ) ^ (-α)) ^ (a i - 1) ≤ 1 := by
    rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_one₀ hz_b.1.le hz_b.2.le
  exact (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hr_pos.le L)).trans_eq (mul_one _)

/-- Universal closed form for the sum over all single-defect (`a_t = 2`, others `1`) words. -/
theorem one_defect_word_sum_eqP (p : ℕ) (α : ℝ) (L : ℕ) :
    ∑ t : Fin L, (p : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
      (L : ℝ) * (2 : ℝ) ^ (-α) * ((p : ℝ) / syracuseGamma α) ^ L := by
  have hterm : ∀ t : Fin L,
      (p : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
        (2 : ℝ) ^ (-α) * ((p : ℝ) / syracuseGamma α) ^ L := by
    intro t; unfold syracuseWordWeight
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin L => (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ ((if i = t then 2 else 1) - 1))
      (Finset.mem_univ t)]
    have hrest : ∏ i ∈ Finset.univ.erase t,
        (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ ((if i = t then 2 else 1) - 1) =
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - (2 : ℝ) ^ (-α)) fun i hi => by
            simp [Finset.ne_of_mem_erase hi],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin]
    have hpowL : (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-α)) ^ (L - 1) =
        (1 - (2 : ℝ) ^ (-α)) ^ L := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (Fin.pos t))]
    rw [hrest, univME_p_div_syracuseGamma]; simp only [↓reduceIte, Nat.reduceSub, pow_one]
    rw [show (p : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1)) =
      (2 : ℝ) ^ (-α) * ((p : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1))) by ring, hpowL, mul_pow]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Universal subcritical exponential decay of the single-defect word sum to `0`. -/
theorem subcritical_one_defect_tendsto_zeroP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {α : ℝ} (hα : 0 < α) (hcrit : α < syracuseAlphaCritP p) :
    Tendsto
      (fun L : ℕ =>
        ∑ t : Fin L, (p : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1))
      atTop (nhds 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsc := subcritical_strict_contractionP hp hp_odd hα hcrit
  have hr_pos : 0 < (p : ℝ) / syracuseGamma α := div_pos hp_pos (by linarith [hsc.1])
  have hr_lt : (p : ℝ) / syracuseGamma α < 1 := (div_lt_one (by linarith [hsc.1])).mpr hsc.1
  rw [show (fun L : ℕ =>
      ∑ t : Fin L, (p : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1)) =
      fun L : ℕ => (2 : ℝ) ^ (-α) * ((L : ℝ) ^ 1 * ((p : ℝ) / syracuseGamma α) ^ L) by
    ext L; rw [one_defect_word_sum_eqP, pow_one]; ring]
  simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt).const_mul
    ((2 : ℝ) ^ (-α))

/-- At `α = α_crit^(p)`, every all-one word has scaled weight identically `1`. -/
theorem critical_all_one_word_eq_oneP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (L : ℕ) :
    (p : ℝ) ^ L * syracuseWordWeight (syracuseAlphaCritP p) (L := L) (fun _ => 1) = 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  unfold syracuseWordWeight
  simp only [Nat.sub_self, pow_zero, mul_one, univME_two_rpow_neg_crit hp hp_odd,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow, show (p : ℝ) * (1 - ((p : ℝ) - 1) / (p : ℝ)) = 1 by field_simp [hp_ne]; ring,
    one_pow]

/-- At `α = α_crit^(p)`, the single-defect word sum equals `((p - 1) / p) * L`. -/
theorem critical_one_defect_word_sum_eqP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (L : ℕ) :
    ∑ t : Fin L,
        (p : ℝ) ^ L * syracuseWordWeight (syracuseAlphaCritP p) (fun i => if i = t then 2 else 1) =
      (((p : ℝ) - 1) / (p : ℝ)) * (L : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hci := critical_point_identitiesP hp hp_odd
  rw [one_defect_word_sum_eqP, hci.2.2.1, hci.2.2.2.1, div_self hp_ne, one_pow, mul_one, mul_comm]

/-! ## Section 4: Universal Fixed-Point Recurrence, Non-Contraction, and Blow-Up -/

private lemma univME_oddChildModP_eq_of_two_mul {p M r s : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs : s < p ^ (2 + M))
    (hdiv : ((p ^ (2 + M) : ℕ) : ℤ) ∣ 2 * (s : ℤ) - ((p : ℤ) * (r : ℤ) + 1)) :
    oddChildModP p 1 (2 + M) r = s := by
  set P : ℤ := ((p ^ (2 + M) : ℕ) : ℤ) with hP_def
  set inv2 : ℤ := (((p ^ (2 + M) + 1) / 2 : ℕ) : ℤ) with hinv_def
  have h2invZ : 2 * inv2 = P + 1 := by
    rw [hP_def, hinv_def]; exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2 + M)
  rcases hdiv with ⟨q, hq⟩
  have hZ : (((p : ℕ) : ℤ) * (r : ℤ) + 1) * inv2 ≡ (s : ℤ) [ZMOD P] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨q * inv2 - (s : ℤ), by linear_combination -(s : ℤ) * h2invZ + inv2 * hq⟩
  have hcast := oddChildModP_cast_eq 1 hp r (k := 2 + M)
  have hmod : (oddChildModP p 1 (2 + M) r : ℤ) = (s : ℤ) := by
    rw [hcast, show ((((p : ℕ) : ℤ) * (r : ℤ) + 1) * inv2) % P = (s : ℤ) % P from hZ,
      Int.emod_eq_of_lt (by positivity) (by rw [hP_def]; exact_mod_cast hs)]
  exact_mod_cast hmod

/-- Universal fixed-point transition: `r_k = -(p - 2)⁻¹ mod p^k` maps to `r_{k+1}` with `j = 0`. -/
theorem oddChildModP_negInvPMinus2 {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) :
    oddChildModP p 1 (2 + M) (syracuseNegInvPMinus2 p (1 + M)) =
      syracuseNegInvPMinus2 p (2 + M) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set r₁ := syracuseNegInvPMinus2 p (1 + M)
  set r₂ := syracuseNegInvPMinus2 p (2 + M)
  have h1Z := syracuseNegInvPMinus2_mul_eq_neg_one (p := p) (k := 1 + M) hp hp_odd
  have h2Z := syracuseNegInvPMinus2_mul_eq_neg_one (p := p) (k := 2 + M) hp hp_odd
  have h1_dvd : (p ^ (1 + M) : ℤ) ∣ (((p - 2 : ℕ) : ℤ) * (r₁ : ℤ) + 1) := by
    have h0 : (((p - 2) * r₁ + 1 : ℕ) : ZMod (p ^ (1 + M))) = 0 := by
      push_cast; rw [h1Z]; ring
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hp1_mul : (p : ℤ) * ((p ^ (1 + M) : ℕ) : ℤ) = ((p ^ (2 + M) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [show 2 + M = (1 + M) + 1 by omega, pow_succ'] :
      p * p ^ (1 + M) = p ^ (2 + M))
  have h1_zmod : ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) *
      ((p : ZMod (p ^ (2 + M))) * (r₁ : ZMod (p ^ (2 + M)))) + (p : ZMod (p ^ (2 + M))) = 0 := by
    rcases h1_dvd with ⟨t, ht⟩
    have hlift : ((p ^ (2 + M) : ℕ) : ℤ) ∣
        ((p - 2 : ℕ) : ℤ) * ((p : ℤ) * (r₁ : ℤ)) + (p : ℤ) :=
      ⟨t, by push_cast at hp1_mul ht ⊢; linear_combination (p : ℤ) * ht - t * hp1_mul⟩
    have h0 : ((((p - 2 : ℕ) : ℤ) * ((p : ℤ) * (r₁ : ℤ)) + (p : ℤ) : ℤ) :
        ZMod (p ^ (2 + M))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlift
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h0
  have heq_mul : ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) * (2 * (r₂ : ZMod (p ^ (2 + M)))) =
      ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) *
        ((p : ZMod (p ^ (2 + M))) * (r₁ : ZMod (p ^ (2 + M))) + 1) := by
    have hpm2 : ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) = (p : ZMod (p ^ (2 + M))) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    rw [show ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) * (2 * (r₂ : ZMod (p ^ (2 + M)))) = -2 by
        linear_combination 2 * h2Z,
      show ((p - 2 : ℕ) : ZMod (p ^ (2 + M))) *
        ((p : ZMod (p ^ (2 + M))) * (r₁ : ZMod (p ^ (2 + M))) + 1) = -2 by
        linear_combination h1_zmod + hpm2]
  have heqZ := (univME_isUnit_p_sub_two (k := 2 + M) hp hp_odd).mul_left_cancel heq_mul
  have hdvd : ((p ^ (2 + M) : ℕ) : ℤ) ∣ 2 * (r₂ : ℤ) - ((p : ℤ) * (r₁ : ℤ) + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [heqZ, sub_self]
  exact univME_oddChildModP_eq_of_two_mul hp hp_odd (syracuseNegInvPMinus2_lt hp.pos) hdvd

private lemma univME_kirchhoffLamP_eq {p : ℕ} (hp : p.Prime) {α : ℝ} (hα : 0 < α) :
    ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2p : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hpp : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos _
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  unfold kirchhoffLamP
  rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_sub hp_pos, Real.rpow_one,
    Real.rpow_neg (by norm_num) α]
  field_simp [h2p.ne', hpp.ne', (by linarith : (2 : ℝ) ^ α - 1 ≠ 0)]

private lemma univME_rpow_neg_nat_mul (n : ℕ) (α : ℝ) :
    (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private lemma univME_klLiftIter_nonneg {p : ℕ} (hp : p.Prime) {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∀ u ∈ coprimeModP p (1 + M), 0 ≤ klLiftIter p 1 α 1 (fun _ => 1) M u :=
  fun u hu => klLiftIter_nonneg_on hp hα (k₀ := 1) (f := fun _ => 1)
    (fun _ _ => by norm_num) M u hu

/-- Universal one-step `j = 0` recurrence for `r_k = -(p - 2)⁻¹ mod p^k`. -/
theorem syracuse_neg_inv_p_minus_2_recurrenceP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) /
        (1 - ((2 : ℝ) ^ (-α)) ^ (Nat.totient (p ^ (2 + M))))) *
        normalizedSyracuseDensity p 1 α M (syracuseNegInvPMinus2 p (1 + M)) ≤
      normalizedSyracuseDensity p 1 α (M + 1) (syracuseNegInvPMinus2 p (2 + M)) := by
  have hz_b := two_rpow_neg_bounds hα
  have hlam_pos := kirchhoffLamP_pos hp hα
  set D := Nat.totient (p ^ (2 + M))
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos (2 + M))
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ D := by
    linarith [pow_lt_one₀ hz_b.1.le hz_b.2 hD_pos.ne']
  set r₁ := syracuseNegInvPMinus2 p (1 + M)
  set r₂ := syracuseNegInvPMinus2 p (2 + M)
  have hdual0 : klLiftIter p 1 α 1 (fun _ => 1) M r₁ ≤
      dualCP p 1 (2 + M) (klLiftIter p 1 α 1 (fun _ => 1) M) r₂ := by
    unfold dualCP
    have heq := oddChildModP_negInvPMinus2 hp hp_odd M
    have hr₁_mem : r₁ ∈ coprimeModP p (2 + M - 1) := by
      rw [show 2 + M - 1 = 1 + M by omega]
      exact syracuseNegInvPMinus2_mem_coprimeModP hp hp_odd (by omega)
    have hle := Finset.single_le_sum
      (f := fun u => if oddChildModP p 1 (2 + M) u = r₂ then
        klLiftIter p 1 α 1 (fun _ => 1) M u else 0)
      (fun u hu => by
        split_ifs
        · exact univME_klLiftIter_nonneg hp hα M u
            (by simpa [show 2 + M - 1 = 1 + M by omega] using hu)
        · rfl) hr₁_mem
    rwa [ite_eq_left heq] at hle
  have hterm0 : ((p : ℝ) / 2) ^ α * klLiftIter p 1 α 1 (fun _ => 1) M r₁ ≤
      ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p 1 (2 + M) (klLiftIter p 1 α 1 (fun _ => 1) M) (mul2PowP p (2 + M) j r₂) := by
    have hle := Finset.single_le_sum
      (s := Finset.range D)
      (f := fun j => (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p 1 (2 + M) (klLiftIter p 1 α 1 (fun _ => 1) M) (mul2PowP p (2 + M) j r₂))
      (fun j _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg (by rw [show 2 + M - 1 = 1 + M by omega]; exact univME_klLiftIter_nonneg hp hα M) _))
      (Finset.mem_range.mpr hD_pos)
    have hm0 : mul2PowP p (2 + M) 0 r₂ = r₂ := by
      unfold mul2PowP; simp only [pow_zero, one_mul]
      exact Nat.mod_eq_of_lt (syracuseNegInvPMinus2_lt (k := 2 + M) hp.pos)
    rw [show (2 : ℝ) ^ (-((0 : ℕ) : ℝ) * α) = 1 by simp, one_mul, hm0] at hle
    exact (mul_le_mul_of_nonneg_left hdual0 (Real.rpow_nonneg (by positivity) _)).trans hle
  unfold normalizedSyracuseDensity
  change _ ≤ klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r₂ /
      (kirchhoffLamP p α) ^ (M + 1)
  rw [show 1 + M + 1 = 2 + M by omega]; unfold klCycleSum; dsimp only
  rw [univME_rpow_neg_nat_mul]
  have hstep := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterm0 (div_nonneg (inv_nonneg.mpr hden_pos.le) hlam_pos.le))
    (pow_nonneg hlam_pos.le M)
  have hgoal_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ D)⁻¹ *
        (∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p 1 (2 + M) (klLiftIter p 1 α 1 (fun _ => 1) M) (mul2PowP p (2 + M) j r₂)) /
        (kirchhoffLamP p α) ^ (M + 1) =
      (1 - ((2 : ℝ) ^ (-α)) ^ D)⁻¹ / kirchhoffLamP p α *
        (∑ j ∈ Finset.range D,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p 1 (2 + M) (klLiftIter p 1 α 1 (fun _ => 1) M) (mul2PowP p (2 + M) j r₂)) /
        (kirchhoffLamP p α) ^ M := by
    rw [pow_succ (kirchhoffLamP p α) M, mul_comm ((kirchhoffLamP p α) ^ M) (kirchhoffLamP p α),
      ← div_div, mul_div_right_comm]
  rw [hgoal_eq]
  have hlhs_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ D)⁻¹ / kirchhoffLamP p α *
        (((p : ℝ) / 2) ^ α * klLiftIter p 1 α 1 (fun _ => 1) M r₁) /
          (kirchhoffLamP p α) ^ M =
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ D)) *
        (klLiftIter p 1 α 1 (fun _ => 1) M r₁ / (kirchhoffLamP p α) ^ M) := by
    rw [← univME_kirchhoffLamP_eq hp hα]; field_simp [hlam_pos.ne', hden_pos.ne']
  rwa [hlhs_eq] at hstep

/-- Universal critical non-contraction: at `α = α_crit^(p)`, `h_M(r_{1+M}) ≥ 1` for all `M` and
strictly `> 1` for all `M ≥ 1`. -/
theorem critical_non_contractionP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (∀ M : ℕ, 1 ≤ normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) M
        (syracuseNegInvPMinus2 p (1 + M))) ∧
    (∀ M : ℕ, 1 ≤ M → 1 < normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) M
        (syracuseNegInvPMinus2 p (1 + M))) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hci := critical_point_identitiesP hp hp_odd
  have hα : 0 < syracuseAlphaCritP p := hci.1
  have hz : (2 : ℝ) ^ (-syracuseAlphaCritP p) = ((p : ℝ) - 1) / (p : ℝ) := hci.2.2.1
  have hz_pos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) (by linarith)
  have hz_lt1 : ((p : ℝ) - 1) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp_one_sub : (p : ℝ) * (1 - ((p : ℝ) - 1) / (p : ℝ)) = 1 := by
    field_simp [(by linarith : (p : ℝ) ≠ 0)]; ring
  have hstep_gt : ∀ M : ℕ,
      1 < (1 : ℝ) / (1 - (((p : ℝ) - 1) / (p : ℝ)) ^ (Nat.totient (p ^ (2 + M)))) := by
    intro M
    have hD_pos : 0 < Nat.totient (p ^ (2 + M)) := Nat.totient_pos.mpr (pow_pos hp.pos (2 + M))
    have hden_pos : 0 < 1 - (((p : ℝ) - 1) / (p : ℝ)) ^ (Nat.totient (p ^ (2 + M))) := by
      linarith [pow_lt_one₀ hz_pos.le hz_lt1 hD_pos.ne']
    rw [one_lt_div hden_pos]; linarith [pow_pos hz_pos (Nat.totient (p ^ (2 + M)))]
  have hstep_ge : ∀ M : ℕ,
      normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) M (syracuseNegInvPMinus2 p (1 + M)) ≤
        normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) (M + 1) (syracuseNegInvPMinus2 p (2 + M)) := by
    intro M
    have hrec := syracuse_neg_inv_p_minus_2_recurrenceP hp hp_odd hα M
    rw [hz, hp_one_sub] at hrec
    have hnn : 0 ≤ normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) M (syracuseNegInvPMinus2 p (1 + M)) :=
      div_nonneg (univME_klLiftIter_nonneg hp hα M _ (syracuseNegInvPMinus2_mem_coprimeModP hp hp_odd (by omega)))
        (pow_nonneg (kirchhoffLamP_pos hp hα).le M)
    exact (le_mul_of_one_le_left hnn (hstep_gt M).le).trans hrec
  refine ⟨fun M => ?_, fun M hM => ?_⟩
  · induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih => rw [show 1 + (M + 1) = 2 + M by omega]; exact ih.trans (hstep_ge M)
  · induction M with
    | zero => omega
    | succ M ih =>
        cases M with
        | zero =>
            have hrec := syracuse_neg_inv_p_minus_2_recurrenceP hp hp_odd hα 0
            rw [hz, hp_one_sub, show normalizedSyracuseDensity p 1 (syracuseAlphaCritP p) 0
                (syracuseNegInvPMinus2 p 1) = 1 by simp [normalizedSyracuseDensity, klLiftIter],
              mul_one] at hrec
            exact (hstep_gt 0).trans_le hrec
        | succ M' =>
            rw [show 1 + (M' + 1 + 1) = 2 + (M' + 1) by omega]
            exact (ih (by omega)).trans_le (hstep_ge (M' + 1))

/-- Universal supercritical exponential blow-up for every odd prime `p` and `α > α_crit^(p)`. -/
theorem supercritical_exponential_blowupP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {α : ℝ} (hcrit : syracuseAlphaCritP p < α) :
    1 < (p : ℝ) / syracuseGamma α ∧
      (∀ M : ℕ, ((p : ℝ) / syracuseGamma α) ^ M ≤
        normalizedSyracuseDensity p 1 α M (syracuseNegInvPMinus2 p (1 + M))) ∧
      Tendsto (fun M : ℕ => normalizedSyracuseDensity p 1 α M (syracuseNegInvPMinus2 p (1 + M)))
        atTop atTop := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hα : 0 < α := (critical_point_identitiesP hp hp_odd).1.trans hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hz_lt := (univME_two_rpow_neg_lt_iff hp hp_odd).mpr hcrit
  have hratio_gt : 1 < (p : ℝ) / syracuseGamma α := by
    rw [univME_p_div_syracuseGamma]
    have h1 : 1 / (p : ℝ) < 1 - (2 : ℝ) ^ (-α) := by
      rw [show (1 : ℝ) / (p : ℝ) = 1 - ((p : ℝ) - 1) / (p : ℝ) by field_simp [hp_pos.ne']; ring]
      linarith
    have hm := mul_lt_mul_of_pos_left h1 hp_pos
    field_simp [hp_pos.ne'] at hm; linarith
  have hlb : ∀ M : ℕ, ((p : ℝ) / syracuseGamma α) ^ M ≤
      normalizedSyracuseDensity p 1 α M (syracuseNegInvPMinus2 p (1 + M)) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih =>
        have hrec := syracuse_neg_inv_p_minus_2_recurrenceP hp hp_odd hα M
        have hD_pos : 0 < Nat.totient (p ^ (2 + M)) := Nat.totient_pos.mpr (pow_pos hp.pos (2 + M))
        have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (Nat.totient (p ^ (2 + M))) := by
          linarith [pow_lt_one₀ hz_b.1.le hz_b.2 hD_pos.ne']
        have hfac_ge : (p : ℝ) / syracuseGamma α ≤
            (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) /
              (1 - ((2 : ℝ) ^ (-α)) ^ (Nat.totient (p ^ (2 + M)))) := by
          rw [univME_p_div_syracuseGamma, le_div_iff₀ hden_pos]
          have hnn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by nlinarith [hz_b.2]
          nlinarith [pow_nonneg hz_b.1.le (Nat.totient (p ^ (2 + M)))]
        rw [show 1 + (M + 1) = 2 + M by omega, pow_succ']
        exact (mul_le_mul hfac_ge ih (pow_nonneg (by linarith) M) (by linarith)).trans hrec
  exact ⟨hratio_gt, hlb, tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hratio_gt)⟩

/-! ## Section 5: Artin-Primitive Witnesses and Non-Primitive / Wieferich Obstructions -/

private def univME_modPow (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let r := univME_modPow b (e / 2) m fuel
      let sq := (r * r) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma univME_modPow_eq (b e m fuel : ℕ) (hfuel : e < 2 ^ fuel) :
    univME_modPow b e m fuel = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
      have : e = 0 := by omega
      subst this; simp [univME_modPow]
  | succ fuel ih =>
      unfold univME_modPow
      split_ifs with he0 heven
      · subst he0; simp
      · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
        dsimp only; rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
      · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
        dsimp only; rw [ih (e / 2) hlt]
        calc (b ^ (e / 2) % m * (b ^ (e / 2) % m) % m * b) % m
            = (b ^ (e / 2) * b ^ (e / 2) * b) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; simp [Nat.mul_mod]
          _ = b ^ e % m := by
              rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private lemma univME_zmod_pow_eq_one_iff {n e : ℕ} (hn : 1 < n) :
    ((2 : ZMod n) ^ e = 1) ↔ (2 ^ e % n = 1) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  rw [show (2 : ZMod n) ^ e = ((2 ^ e : ℕ) : ZMod n) by norm_cast]
  refine ⟨fun h => by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_one] at hv,
    fun h => ZMod.val_injective n (by rw [ZMod.val_natCast, ZMod.val_one, h])⟩

private lemma univME_orderOf_two_eq {n m fuel : ℕ} (hn : 1 < n) (hfuel : m < 2 ^ fuel)
    (h1 : univME_modPow 2 m n fuel = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ m → univME_modPow 2 (m / q) n fuel ≠ 1) :
    orderOf (2 : ZMod n) = m :=
  orderOf_eq_of_pow_and_pow_div_prime
    ((univME_zmod_pow_eq_one_iff hn).mpr (by rwa [← univME_modPow_eq 2 m n fuel hfuel]))
    fun q hq hqm h => hdiv q hq hqm (by
      rw [univME_modPow_eq 2 (m / q) n fuel (lt_of_le_of_lt (Nat.div_le_self m q) hfuel)]
      exact (univME_zmod_pow_eq_one_iff hn).mp h)

private lemma univME_dvd_pair {q a b : ℕ} (hq : q.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : q ∣ a * b) : q = a ∨ q = b :=
  (hq.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hq ha).mp (Nat.prime_dvd_prime_iff_eq hq hb).mp
private lemma univME_dvd_triple {q a b c : ℕ} (hq : q.Prime) (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (h : q ∣ a * (b * c)) : q = a ∨ q = b ∨ q = c :=
  (hq.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hq ha).mp (univME_dvd_pair hq hb hc)

/-- Artin-primitive order certification `orderOf (2 : ZMod (p^2)) = p * (p - 1)` for all seven
primes `p ∈ {3, 5, 11, 13, 19, 29, 37}`. -/
theorem artin_primitive_prime_witness_family :
    orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
    orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
    orderOf (2 : ZMod (11 ^ 2)) = 11 * (11 - 1) ∧
    orderOf (2 : ZMod (13 ^ 2)) = 13 * (13 - 1) ∧
    orderOf (2 : ZMod (19 ^ 2)) = 19 * (19 - 1) ∧
    orderOf (2 : ZMod (29 ^ 2)) = 29 * (29 - 1) ∧
    orderOf (2 : ZMod (37 ^ 2)) = 37 * (37 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    rcases univME_dvd_pair hq (by decide) (by decide) (show q ∣ 2 * 3 by omega) with rfl | rfl <;>
      norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    have h2 : q ∣ 2 * 5 := by
      rw [show 5 * (5 - 1) = 2 ^ 2 * 5 by norm_num] at hd
      exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _)
        (dvd_mul_of_dvd_right · _)
    rcases univME_dvd_pair hq (by decide) (by decide) h2 with rfl | rfl <;> norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    rcases univME_dvd_triple hq (by decide) (by decide) (by decide)
        (show q ∣ 2 * (5 * 11) by omega) with rfl | rfl | rfl <;> norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    have h2 : q ∣ 2 * (3 * 13) := by
      rw [show 13 * (13 - 1) = 2 ^ 2 * (3 * 13) by norm_num] at hd
      exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _)
        (dvd_mul_of_dvd_right · _)
    rcases univME_dvd_triple hq (by decide) (by decide) (by decide) h2 with rfl | rfl | rfl <;>
      norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    have h2 : q ∣ 2 * (3 * 19) := by
      rw [show 19 * (19 - 1) = 2 * (3 ^ 2 * 19) by norm_num] at hd
      exact (hq.dvd_mul.mp hd).elim (dvd_mul_of_dvd_left · _) fun h =>
        dvd_mul_of_dvd_right ((hq.dvd_mul.mp h).elim
          (fun h3 => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h3) _) (dvd_mul_of_dvd_right · _)) _
    rcases univME_dvd_triple hq (by decide) (by decide) (by decide) h2 with rfl | rfl | rfl <;>
      norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    have h2 : q ∣ 2 * (7 * 29) := by
      rw [show 29 * (29 - 1) = 2 ^ 2 * (7 * 29) by norm_num] at hd
      exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _)
        (dvd_mul_of_dvd_right · _)
    rcases univME_dvd_triple hq (by decide) (by decide) (by decide) h2 with rfl | rfl | rfl <;>
      norm_num [univME_modPow]
  · refine univME_orderOf_two_eq (fuel := 12) (by norm_num) (by norm_num)
      (by norm_num [univME_modPow]) fun q hq hd => ?_
    have h2 : q ∣ 2 * (3 * 37) := by
      rw [show 37 * (37 - 1) = 2 ^ 2 * (3 ^ 2 * 37) by norm_num] at hd
      exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _) fun h =>
        dvd_mul_of_dvd_right ((hq.dvd_mul.mp h).elim
          (fun h3 => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h3) _) (dvd_mul_of_dvd_right · _)) _
    rcases univME_dvd_triple hq (by decide) (by decide) (by decide) h2 with rfl | rfl | rfl <;>
      norm_num [univME_modPow]

/-- Non-primitive-root obstructions at `p = 7` (with dead coset `{3, 5, 6}`) and `p = 17`. -/
theorem non_primitive_root_obstructions_p7_p17 :
    (orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 7) < 6 ∧
      orderOf (2 : ZMod 49) = 21 ∧ orderOf (2 : ZMod 49) < 42 ∧
      ∀ j : ℕ, (2 ^ j * 3) % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∧
    (orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 17) < 16 ∧
      orderOf (2 : ZMod 289) = 136 ∧ orderOf (2 : ZMod 289) < 272) := by
  have h7 : orderOf (2 : ZMod 7) = 3 :=
    univME_orderOf_two_eq (fuel := 6) (by norm_num) (by norm_num) (by norm_num [univME_modPow])
      fun q hq hd => by
        rcases (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hd with rfl
        norm_num [univME_modPow]
  have h49 : orderOf (2 : ZMod 49) = 21 :=
    univME_orderOf_two_eq (fuel := 6) (by norm_num) (by norm_num) (by norm_num [univME_modPow])
      fun q hq hd => by
        rcases univME_dvd_pair hq (by decide) (by decide) (show q ∣ 3 * 7 by omega) with rfl | rfl <;>
          norm_num [univME_modPow]
  have hdead : ∀ j : ℕ, (2 ^ j * 3) % 7 ∈ ({3, 5, 6} : Finset ℕ) := by
    intro j; induction j with
    | zero => decide
    | succ j ih =>
        rw [pow_succ', mul_assoc, Nat.mul_mod]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
        rcases ih with h | h | h <;> simp [h]
  have h17 : orderOf (2 : ZMod 17) = 8 :=
    univME_orderOf_two_eq (fuel := 6) (by norm_num) (by norm_num) (by norm_num [univME_modPow])
      fun q hq hd => by
        have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp
          (hq.dvd_of_dvd_pow (by rwa [show (8 : ℕ) = 2 ^ 3 by norm_num] at hd))
        subst this; norm_num [univME_modPow]
  have h289 : orderOf (2 : ZMod 289) = 136 :=
    univME_orderOf_two_eq (fuel := 9) (by norm_num) (by norm_num) (by norm_num [univME_modPow])
      fun q hq hd => by
        have h2 : q ∣ 2 * 17 := by
          rw [show 136 = 2 ^ 3 * 17 by norm_num] at hd
          exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _)
            (dvd_mul_of_dvd_right · _)
        rcases univME_dvd_pair hq (by decide) (by decide) h2 with rfl | rfl <;>
          norm_num [univME_modPow]
  exact ⟨⟨h7, by omega, h49, by omega, hdead⟩, ⟨h17, by omega, h289, by omega⟩⟩

/-- Wieferich prime obstruction at `p = 1093`: `2^1092 ≡ 2^364 ≡ 1 (mod 1093^2)` and
`orderOf (2 : ZMod (1093^2)) = orderOf (2 : ZMod 1093) = 364 < 1092 < 1093 * 1092`. -/
theorem wieferich_prime_1093_obstruction :
    Nat.Prime 1093 ∧
    2 ^ 1092 % (1093 ^ 2) = 1 ∧
    2 ^ 364 % (1093 ^ 2) = 1 ∧
    orderOf (2 : ZMod 1093) = 364 ∧
    orderOf (2 : ZMod 1093) < 1092 ∧
    orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧
    orderOf (2 : ZMod (1093 ^ 2)) < 1093 * 1092 := by
  have hp : Nat.Prime 1093 := by norm_num
  have h1092 : 2 ^ 1092 % (1093 ^ 2) = 1 := by
    rw [← univME_modPow_eq 2 1092 (1093 ^ 2) 11 (by norm_num)]; norm_num [univME_modPow]
  have h364_sq : 2 ^ 364 % (1093 ^ 2) = 1 := by
    rw [← univME_modPow_eq 2 364 (1093 ^ 2) 10 (by norm_num)]; norm_num [univME_modPow]
  have hord1 : orderOf (2 : ZMod 1093) = 364 :=
    univME_orderOf_two_eq (fuel := 10) (by norm_num) (by norm_num) (by norm_num [univME_modPow])
      fun q hq hd => by
        have h2 : q ∣ 2 * (7 * 13) := by
          rw [show 364 = 2 ^ 2 * (7 * 13) by norm_num] at hd
          exact (hq.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _)
            (dvd_mul_of_dvd_right · _)
        rcases univME_dvd_triple hq (by decide) (by decide) (by decide) h2 with rfl | rfl | rfl <;>
          norm_num [univME_modPow]
  have hdvd_up : orderOf (2 : ZMod (1093 ^ 2)) ∣ 364 :=
    orderOf_dvd_of_pow_eq_one ((univME_zmod_pow_eq_one_iff (by norm_num)).mpr h364_sq)
  have hdvd_dn : 364 ∣ orderOf (2 : ZMod (1093 ^ 2)) := by
    rw [← hord1]
    have hpow := congrArg (ZMod.castHom (dvd_pow_self 1093 (by decide : 2 ≠ 0)) (ZMod 1093))
      (pow_orderOf_eq_one (2 : ZMod (1093 ^ 2)))
    rw [map_pow, map_one, map_ofNat] at hpow
    exact orderOf_dvd_of_pow_eq_one hpow
  have hord2 : orderOf (2 : ZMod (1093 ^ 2)) = 364 := Nat.dvd_antisymm hdvd_up hdvd_dn
  exact ⟨hp, h1092, h364_sq, hord1, by omega, hord2, by omega⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracuseUniversalMinEntropyAndObstructionsBase.lean | Approved | 2026-12-31 -/
