/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
import CollatzAnalytic.TentCutoffAndFourierInversionBase
import CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
import CollatzAnalytic.SubexpOddRationalRayVanishingBase

/-!
# Unconditional Odd-Profinite `ℝ/ℤ × ℤ/qℤ` Equidistribution on Actual `C_L` (`#613` Base 2)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`unconditional_actual_ballot_joint_real_odd_profinite_vanishing`:**
   For every odd `q ≥ 3`, every `a : ℕ` with `¬ (q ∣ a)`, and every fixed `s : ℤ`,
   `‖(ballotCount 0 0 L)⁻¹ * ∑_{w ∈ C_L} e((s / 2^L + a / q) * z_L(w))‖ → 0`.
2. **`unconditional_actual_ballot_odd_modulus_equidist`:**
   For every odd `q ≥ 1` and every `c < q`, the fraction of `w ∈ C_L` with `z_L(w) % q = c`
   converges to `(q : ℝ)⁻¹`.

Reuses `TentCutoffAndFourierInversionBase` and `UnconditionalCrossAdelicThreeAdicEquidistBase`
helpers directly with zero private-helper duplication.
-/

namespace CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.SubexpOddRationalRayVanishingBase

def signedNumQ (L q a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) : ℤ :=
  (q : ℤ) * s + (a : ℤ) * ((2 ^ L : ℕ) : ℤ) - (q : ℤ) * (r.val : ℤ)

def signedDistQ (L q a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) : ℤ :=
  let Q : ℤ := ((q * 2 ^ L : ℕ) : ℤ)
  let num : ℤ := signedNumQ L q a s r
  num - Q * ((num + Q / 2) / Q)

lemma signedDistQ_dvd_sub (L q a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) :
    ((q * 2 ^ L : ℕ) : ℤ) ∣ (signedNumQ L q a s r - signedDistQ L q a s r) :=
  ⟨(signedNumQ L q a s r + ((q * 2 ^ L : ℕ) : ℤ) / 2) / ((q * 2 ^ L : ℕ) : ℤ), by
    dsimp only [signedDistQ]; ring⟩

lemma signedDistQ_cong_mod (L q a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) :
    (q : ZMod (2 ^ L)) * r = (((q : ℤ) * s - signedDistQ L q a s r : ℤ) : ZMod (2 ^ L)) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hQ := signedDistQ_dvd_sub L q a s r
  have hNdvd : ((2 ^ L : ℕ) : ℤ) ∣ (signedNumQ L q a s r - signedDistQ L q a s r) :=
    (dvd_mul_left ((2 ^ L : ℕ) : ℤ) (q : ℤ)).trans (by rwa [← Nat.cast_mul])
  have h0 : ((signedNumQ L q a s r - signedDistQ L q a s r : ℤ) : ZMod (2 ^ L)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hNdvd
  have h2L0 : ((2 : ZMod (2 ^ L)) ^ L) = 0 := by
    rw [show (2 : ZMod (2 ^ L)) ^ L = ((2 ^ L : ℕ) : ZMod (2 ^ L)) by push_cast; rfl]
    exact ZMod.natCast_self (2 ^ L)
  have hnum_c : (signedNumQ L q a s r : ZMod (2 ^ L)) =
      (q : ZMod (2 ^ L)) * (s : ZMod (2 ^ L)) - (q : ZMod (2 ^ L)) * r := by
    dsimp only [signedNumQ]
    push_cast
    rw [h2L0, mul_zero, add_zero, ZMod.natCast_zmod_val]
  rw [Int.cast_sub, hnum_c] at h0
  push_cast
  linear_combination -h0

lemma signedDistQ_ne_zero_and_chord {L q a : ℕ} {s : ℤ}
    (hq_odd : Odd q) (ha : ¬ (q ∣ a)) (r : ZMod (2 ^ L)) :
    signedDistQ L q a s r ≠ 0 ∧
    (signedDistQ L q a s r).natAbs ≤ q * 2 ^ L ∧
    4 * (|signedDistQ L q a s r| : ℝ) / ((q * 2 ^ L : ℕ) : ℝ) ≤
      ‖eReal ((signedNumQ L q a s r : ℝ) / ((q * 2 ^ L : ℕ) : ℝ)) - 1‖ := by
  have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨u, rfl⟩; omega
  have ⟨hchord, hdvd_qN, hd_abs⟩ :=
    norm_eReal_sub_one_ge_signed (q := q) (N := 2 ^ L) (num := signedNumQ L q a s r)
      hq_pos (Nat.one_le_pow L 2 (by decide))
  change 4 * (|signedDistQ L q a s r| : ℝ) / ((q * 2 ^ L : ℕ) : ℝ) ≤
    ‖eReal ((signedNumQ L q a s r : ℝ) / ((q * 2 ^ L : ℕ) : ℝ)) - 1‖ at hchord
  change ((q * 2 ^ L : ℕ) : ℤ) ∣ (signedNumQ L q a s r - signedDistQ L q a s r) at hdvd_qN
  change |signedDistQ L q a s r| ≤ ((q * 2 ^ L : ℕ) : ℤ) / 2 at hd_abs
  have hnz : signedDistQ L q a s r ≠ 0 := by
    intro hd0
    rw [hd0, sub_zero] at hdvd_qN
    have hqdvd : (q : ℤ) ∣ signedNumQ L q a s r :=
      (dvd_mul_right (q : ℤ) ((2 ^ L : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
    have h1 : signedNumQ L q a s r =
        (a : ℤ) * ((2 ^ L : ℕ) : ℤ) + (q : ℤ) * (s - (r.val : ℤ)) := by
      dsimp only [signedNumQ]; ring
    rw [h1] at hqdvd
    have hqaN : q ∣ a * 2 ^ L := by
      have hz : (q : ℤ) ∣ ((a * 2 ^ L : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; exact (dvd_add_left (dvd_mul_right (q : ℤ) _)).mp hqdvd
      exact Int.natCast_dvd_natCast.mp hz
    have hcop : Nat.Coprime q (2 ^ L) :=
      Nat.Coprime.pow_right L ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rcases hq_odd with ⟨u, rfl⟩; omega)).symm)
    exact ha (hcop.dvd_of_dvd_mul_right hqaN)
  have hd_le : (signedDistQ L q a s r).natAbs ≤ q * 2 ^ L := by
    have h1 : (signedDistQ L q a s r).natAbs ≤ (q * 2 ^ L) / 2 := by
      have : ((signedDistQ L q a s r).natAbs : ℤ) ≤ ((q * 2 ^ L : ℕ) : ℤ) / 2 := by
        rw [Int.natCast_natAbs]; exact hd_abs
      omega
    exact h1.trans (Nat.div_le_self _ _)
  exact ⟨hnz, hd_le, hchord⟩

private lemma tent_char_term_q_eq_pow {L q a : ℕ} {s : ℤ} (hq_pos : 1 ≤ q) (r z : ZMod (2 ^ L)) :
    eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
        (a : ℝ) * (z.val : ℝ) / (q : ℝ)) * addCharB L (-(r * z)) =
      (eReal ((signedNumQ L q a s r : ℝ) / ((q * 2 ^ L : ℕ) : ℝ))) ^ z.val := by
  rw [addCharB_neg_mul_eq_eReal, ← eReal_add]
  unfold eReal
  rw [← Complex.exp_nat_mul]
  congr 1
  dsimp only [signedNumQ]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  push_cast
  field_simp [hqC, h2L]
  ring

lemma norm_cHatQ_le_of_signedDist {L q a m : ℕ} {s : ℤ} {ε : ℝ}
    (hq_odd : Odd q) (ha : ¬ (q ∣ a)) (hm_ge1 : 1 ≤ m) (h2m_le : 2 * m ≤ 2 ^ L)
    (hε_pos : 0 < ε) (hm_ge_half : ε * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ))
    (r : ZMod (2 ^ L)) :
    let g : ZMod (2 ^ L) → ℂ := fun z =>
      eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
        (a : ℝ) * (z.val : ℝ) / (q : ℝ))
    let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
    let cHat : ℂ := (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
    ‖cHat‖ ≤ ((q : ℝ) ^ 2 / (2 * ε)) / (((signedDistQ L q a s r).natAbs : ℝ) ^ 2) := by
  dsimp only
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨u, rfl⟩; omega
  obtain ⟨hnz, _, hchord⟩ := signedDistQ_ne_zero_and_chord (s := s) hq_odd ha r
  set ζ : ℂ := eReal ((signedNumQ L q a s r : ℝ) / ((q * 2 ^ L : ℕ) : ℝ))
  have hsum_eq :
      ∑ z : ZMod (2 ^ L),
          ((tentCutoff (2 ^ L) m z.val : ℂ) *
            eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
              (a : ℝ) * (z.val : ℝ) / (q : ℝ))) * addCharB L (-(r * z)) =
        ∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z := by
    refine Finset.sum_bij (fun z _ => z.val)
      (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
      (fun _ _ _ _ h => ZMod.val_injective _ h)
      (fun j hj => ⟨(j : ZMod (2 ^ L)), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩) ?_
    intro z _
    rw [mul_assoc, tent_char_term_q_eq_pow hq_pos]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hd_pos : (0 : ℝ) < (|signedDistQ L q a s r| : ℝ) := by exact_mod_cast abs_pos.mpr hnz
    have hpos : 0 < 4 * (|signedDistQ L q a s r| : ℝ) / ((q * 2 ^ L : ℕ) : ℝ) := by positivity
    rw [h1, sub_self, norm_zero] at hchord; linarith
  have htent := norm_sum_tentCutoff_mul_pow_le hm_ge1 h2m_le (norm_eReal _) hζ_ne
  rw [hsum_eq, norm_div, Complex.norm_natCast]
  have hda : (|signedDistQ L q a s r| : ℝ) = ((signedDistQ L q a s r).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hch' : 4 * ((signedDistQ L q a s r).natAbs : ℝ) / ((q : ℝ) * ((2 ^ L : ℕ) : ℝ)) ≤
      ‖ζ - 1‖ := by
    rw [← hda]; simpa [Nat.cast_mul] using hchord
  have hch_sq : (4 * ((signedDistQ L q a s r).natAbs : ℝ) /
      ((q : ℝ) * ((2 ^ L : ℕ) : ℝ))) ^ 2 ≤ ‖ζ - 1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hch' 2
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hNR_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdR_pos : (0 : ℝ) < ((signedDistQ L q a s r).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hnz
  have hch_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
  have hsum_norm_le :
      ‖∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z‖ ≤
        4 / ((m : ℝ) * ‖ζ - 1‖ ^ 2) := htent
  generalize (q : ℝ) = qR at hch_sq hqR_pos ⊢
  generalize ((2 ^ L : ℕ) : ℝ) = NR at hch_sq hNR_pos hm_ge_half ⊢
  generalize (m : ℝ) = mR at hsum_norm_le hmR_pos hm_ge_half ⊢
  generalize ((signedDistQ L q a s r).natAbs : ℝ) = dR at hch_sq hdR_pos ⊢
  generalize ‖ζ - 1‖ = ch at hsum_norm_le hch_sq hch_pos ⊢
  generalize ‖∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z‖ = S_norm at hsum_norm_le ⊢
  have h1 : S_norm / NR ≤ 4 / (NR * mR * ch ^ 2) := by
    refine (div_le_div_of_nonneg_right hsum_norm_le hNR_pos.le).trans_eq ?_
    field_simp [hNR_pos.ne', hmR_pos.ne', hch_pos.ne']
  have h2 : 4 / (NR * mR * ch ^ 2) ≤ qR ^ 2 * NR / (4 * mR * dR ^ 2) := by
    have hden : NR * mR * (4 * dR / (qR * NR)) ^ 2 ≤ NR * mR * ch ^ 2 :=
      mul_le_mul_of_nonneg_left hch_sq (by positivity)
    refine (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hden).trans_eq ?_
    field_simp [hNR_pos.ne', hmR_pos.ne', hqR_pos.ne', hdR_pos.ne']
  have h3 : qR ^ 2 * NR / (4 * mR * dR ^ 2) ≤ (qR ^ 2 / (2 * ε)) / dR ^ 2 := by
    have h4m : 2 * ε * NR ≤ 4 * mR := by linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h4m (mul_nonneg (sq_nonneg qR) (sq_nonneg dR))
    linarith
  exact (h1.trans h2).trans h3

lemma signedDistQ_injective {L q a : ℕ} {s : ℤ} (hq_odd : Odd q) :
    Function.Injective (signedDistQ L q a s) := fun r₁ r₂ heq => by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hqr : (q : ZMod (2 ^ L)) * r₁ = (q : ZMod (2 ^ L)) * r₂ := by
    rw [signedDistQ_cong_mod L q a s r₁, signedDistQ_cong_mod L q a s r₂, heq]
  have hd_q : ((2 ^ L : ℕ) : ℤ) ∣ (q : ℤ) * ((r₁.val : ℤ) - (r₂.val : ℤ)) := by
    have hz : (q : ZMod (2 ^ L)) * (r₁ - r₂) = 0 := by rw [mul_sub, hqr, sub_self]
    have hcast : (((q : ℤ) * ((r₁.val : ℤ) - (r₂.val : ℤ)) : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hcop : Nat.Coprime (2 ^ L) q :=
    Nat.Coprime.pow_left L (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rcases hq_odd with ⟨u, rfl⟩; omega))
  have hd_nat : 2 ^ L ∣ q * ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs := by
    have h := Int.natCast_dvd.mp hd_q
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hd_r : ((2 ^ L : ℕ) : ℤ) ∣ ((r₁.val : ℤ) - (r₂.val : ℤ)) :=
    Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hd_nat)
  have h1z : (r₁.val : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt r₁
  have h2z : (r₂.val : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt r₂
  exact ZMod.val_injective _ (by
    rcases hd_r with ⟨t, ht⟩
    have h2L_pos : (0 : ℤ) < ((2 ^ L : ℕ) : ℤ) := by positivity
    have : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ht1 : t ≤ -1 := by omega
        nlinarith
      · have ht1 : 1 ≤ t := by omega
        nlinarith
    rw [this, mul_zero] at ht; omega)

lemma signedDistQ_ne_qs {L q a : ℕ} {s : ℤ} (hq_odd : Odd q) (ha : ¬ (q ∣ a))
    (r : ZMod (2 ^ L)) :
    (q : ℤ) * s - signedDistQ L q a s r ≠ 0 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hN_pos : 0 < 2 ^ L := by positivity
  intro h0
  have hd_eq : signedDistQ L q a s r = (q : ℤ) * s := by linarith
  have hQ := signedDistQ_dvd_sub L q a s r
  have hnum_sub : signedNumQ L q a s r - signedDistQ L q a s r =
      (a : ℤ) * ((2 ^ L : ℕ) : ℤ) - (q : ℤ) * (r.val : ℤ) := by
    dsimp only [signedNumQ]; rw [hd_eq]; ring
  rw [hnum_sub] at hQ
  have hNd : ((2 ^ L : ℕ) : ℤ) ∣ (q : ℤ) * (r.val : ℤ) := by
    have h1 : ((2 ^ L : ℕ) : ℤ) ∣ ((a : ℤ) * ((2 ^ L : ℕ) : ℤ) - (q : ℤ) * (r.val : ℤ)) :=
      (dvd_mul_left ((2 ^ L : ℕ) : ℤ) (q : ℤ)).trans (by rwa [← Nat.cast_mul])
    have h2 : ((2 ^ L : ℕ) : ℤ) ∣ (a : ℤ) * ((2 ^ L : ℕ) : ℤ) := dvd_mul_left _ _
    have := dvd_sub h2 h1; simpa using this
  have hcop : Nat.Coprime (2 ^ L) q :=
    Nat.Coprime.pow_left L (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rcases hq_odd with ⟨u, rfl⟩; omega))
  have hr_dvd : 2 ^ L ∣ q * r.val := by
    exact_mod_cast (by simpa [Nat.cast_mul] using hNd : ((2 ^ L : ℕ) : ℤ) ∣ ((q * r.val : ℕ) : ℤ))
  have hr0 : r.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hr_dvd) (ZMod.val_lt r)
  rw [hr0, Nat.cast_zero, mul_zero, sub_zero] at hQ
  have hQ_nat : q * 2 ^ L ∣ a * 2 ^ L :=
    Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_mul])
  exact ha (Nat.dvd_of_mul_dvd_mul_right hN_pos hQ_nat)

/-! ## 2. Joint `ℝ/ℤ × ℤ/qℤ` Exponential-Sum Vanishing & Exact `1/q` Equidistribution -/

/-- **Theorem 2A (`0` Axioms):** Unconditional joint `ℝ/ℤ × ℤ/qℤ` exponential-sum vanishing
for every odd modulus `q ≥ 3`, `¬ (q ∣ a)`, and `s : ℤ` directly on actual unweighted `C_L`. -/
theorem unconditional_actual_ballot_joint_real_odd_profinite_vanishing
    {q a : ℕ} (hq_odd : Odd q) (_hq3 : 3 ≤ q) (ha : ¬ (q ∣ a)) (s : ℤ) :
    Filter.Tendsto
      (fun L : ℕ =>
        ‖(∑ w ∈ ballotFinset 0 0 L,
            eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                   (a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖)
      Filter.atTop (nhds 0) := by
  have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨u, rfl⟩; omega
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := min (1 / 8) (η / 8)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_η : 2 * ε ≤ η / 4 := by linarith [min_le_right (1 / 8 : ℝ) (η / 8)]
  set C_f : ℝ := (q : ℝ) ^ 2 / (2 * ε)
  have hCf_pos : 0 < C_f := by positivity
  set M : ℕ := max 1 (Nat.ceil (6 * C_f / η) + 1)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have htail_lt : 2 * C_f / (M : ℝ) < η / 3 := by
    have hM_gt : 6 * C_f / η < (M : ℝ) := by
      have hc : 6 * C_f / η ≤ (Nat.ceil (6 * C_f / η) : ℝ) := Nat.le_ceil _
      have hr : (Nat.ceil (6 * C_f / η) : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (6 * C_f / η) + 1)
      linarith
    have hM_p : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    rw [div_lt_div_iff₀ hM_p (by norm_num : (0 : ℝ) < 3)]
    have := (div_lt_iff₀ hη).mp hM_gt; nlinarith only [this]
  set δ_pk : ℝ := η / (6 * C_f * ((2 * M + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ_pk := by positivity
  let B_set : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hpeak_ev : ∀ᶠ L : ℕ in Filter.atTop,
      ∀ d ∈ B_set, (q : ℤ) * s - d ≠ 0 →
        ∀ r : ZMod (2 ^ L),
          (q : ZMod (2 ^ L)) * r = (((q : ℤ) * s - d : ℤ) : ZMod (2 ^ L)) →
            ‖ballotNu 0 0 L r‖ < δ_pk := by
    have hsingle : ∀ d ∈ B_set, ∀ᶠ L : ℕ in Filter.atTop,
        (q : ℤ) * s - d ≠ 0 →
          ∀ r : ZMod (2 ^ L),
            (q : ZMod (2 ^ L)) * r = (((q : ℤ) * s - d : ℤ) : ZMod (2 ^ L)) →
              ‖ballotNu 0 0 L r‖ < δ_pk := fun d _ => by
      by_cases h0 : (q : ℤ) * s - d = 0
      · exact Filter.Eventually.of_forall fun _ hne => absurd h0 hne
      · have hvan := unconditional_odd_rational_freq_ballot_vanishing
          q hq_odd ((q : ℤ) * s - d) h0 δ_pk hδ_pos
        filter_upwards [hvan] with L hL _ r hreq
        exact hL r hreq
    exact (Filter.eventually_all_finset B_set).mpr hsingle
  obtain ⟨c_disc, L_d, hc_d_pos, hdisc⟩ := unconditional_actual_ballot_tree_discrepancy (c := 1) (by decide)
  have hdisc_ev : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) < η / 12 := by
    have hneg : -c_disc < 0 := by linarith
    have hbot0 : Filter.Tendsto
        (fun L : ℕ => (-c_disc) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_log_div_log_log_atTop
    have hbot : Filter.Tendsto
        (fun L : ℕ => -c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
        Filter.atTop Filter.atBot :=
      hbot0.congr (fun L => by ring)
    exact (Real.tendsto_exp_atBot.comp hbot).eventually (gt_mem_nhds (by linarith))
  have hL_big : ∀ᶠ L : ℕ in Filter.atTop, L_d ≤ L ∧ (16 : ℝ) ≤ ε * (2 : ℝ) ^ L := by
    have h2top : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ L) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop L_d, h2top.eventually_ge_atTop (16 / ε)] with L h1 h2
    exact ⟨h1, by have := (div_le_iff₀ hε_pos).mp h2; linarith⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hL_big.and (hdisc_ev.and hpeak_ev))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨hLLd, hε2L⟩, hdisc_lt, hpeak_L⟩ := hL₀ L hL
  rw [dist_zero_right, norm_norm]
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have h2L_r : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
  have hε2L' : (16 : ℝ) ≤ ε * ((2 ^ L : ℕ) : ℝ) := by rw [h2L_r]; exact hε2L
  set m : ℕ := Nat.floor (ε * ((2 ^ L : ℕ) : ℝ))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hm_le_εN : (m : ℝ) ≤ ε * ((2 ^ L : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hm_ge_half : ε * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
    have hlt : ε * ((2 ^ L : ℕ) : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have h2m_le : 2 * m ≤ 2 ^ L := by
    have : 2 * (m : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by nlinarith only [hm_le_εN, hε_le]
    exact_mod_cast this
  let g : ZMod (2 ^ L) → ℂ := fun z =>
    eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
      (a : ℝ) * (z.val : ℝ) / (q : ℝ))
  let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
  let cHat : ZMod (2 ^ L) → ℂ := fun r =>
    (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
  let dOf : ZMod (2 ^ L) → ℤ := signedDistQ L q a s
  have hbd_raw := boundary_tent_error_le hm_ge1 h2m_le g (fun _ => norm_eReal _)
  have hbd_err :
      ‖(∑ w ∈ ballotFinset 0 0 L, (g (zPreimage L w) - f (zPreimage L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤ 2 * ε + η / 12 := by
    have hd := hdisc L hLLd (-((m - 1 : ℕ) : ZMod (2 ^ L))) (2 * m) h2m_le
    simp only [Int.cast_one, one_mul] at hd
    have hm_le_εN' : (m : ℝ) ≤ ε * (2 : ℝ) ^ L := by rw [← h2L_r]; exact hm_le_εN
    have h2m_r : ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 2 * ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
      push_cast; linarith
    exact hbd_raw.trans (by linarith [(abs_le.mp hd).2])
  have hf_eq :
      (∑ w ∈ ballotFinset 0 0 L, f (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) =
      ∑ r : ZMod (2 ^ L), cHat r * ballotNu 0 0 L r := by
    have hinv : ∀ w : Fin L → Bool,
        f (zPreimage L w) = ∑ r : ZMod (2 ^ L), cHat r * addCharB L (r * zPreimage L w) :=
      fun w => zmod_fourier_inversion L f (zPreimage L w)
    simp_rw [hinv]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ballotNu ballotFourierSum; rw [← Finset.mul_sum, mul_div_assoc]
  have hpk_sum : ‖∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M),
      cHat r * ballotNu 0 0 L r‖ ≤ η / 6 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), ‖cHat r * ballotNu 0 0 L r‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r => (dOf r).natAbs ≤ M), C_f * δ_pk := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hnz := (signedDistQ_ne_zero_and_chord (s := s) hq_odd ha r).1
          have hqr := signedDistQ_cong_mod L q a s r
          have hcb := norm_cHatQ_le_of_signedDist (s := s) hq_odd ha hm_ge1 h2m_le hε_pos hm_ge_half r
          have hd_le : (dOf r).natAbs ≤ M := (Finset.mem_filter.mp hr).2
          have hd_abs_le : |dOf r| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hd_le
          have hd_mem : dOf r ∈ B_set := Finset.mem_Icc.mpr (abs_le.mp hd_abs_le)
          have hnu_lt := hpeak_L (dOf r) hd_mem (signedDistQ_ne_qs hq_odd ha r) r hqr
          have hcb' : ‖cHat r‖ ≤ C_f := hcb.trans (div_le_self hCf_pos.le (by
            have : (1 : ℝ) ≤ ((dOf r).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hnz
            nlinarith))
          rw [norm_mul]
          exact mul_le_mul hcb' hnu_lt.le (norm_nonneg _) hCf_pos.le
      _ ≤ ((B_set.card : ℕ) : ℝ) * (C_f * δ_pk) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card_of_injOn dOf
            (fun r hr => by
              have hle : (dOf r).natAbs ≤ M := (Finset.mem_filter.mp hr).2
              have hle' : |dOf r| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
              exact Finset.mem_Icc.mpr (abs_le.mp hle'))
            (fun _ _ _ _ h => signedDistQ_injective hq_odd h)
      _ = η / 6 := by
          have hBcard : B_set.card = 2 * M + 1 := by dsimp only [B_set]; rw [Int.card_Icc]; omega
          rw [hBcard]; dsimp only [δ_pk]
          field_simp [hCf_pos.ne', show ((2 * M + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have htl_sum : ‖∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs),
      cHat r * ballotNu 0 0 L r‖ ≤ 2 * C_f / (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), ‖cHat r * ballotNu 0 0 L r‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs),
            C_f / (((dOf r).natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hcb := norm_cHatQ_le_of_signedDist (s := s) hq_odd ha hm_ge1 h2m_le hε_pos hm_ge_half r
          rw [norm_mul]
          have hnu_le : ‖ballotNu 0 0 L r‖ ≤ 1 :=
            norm_ballotNu_le_one (t := 0) (m := 0) (n := L) (by decide) r
          exact (mul_le_of_le_one_right (norm_nonneg _) hnu_le).trans hcb
      _ ≤ 2 * C_f * ∑ j ∈ Finset.Ioc M (q * 2 ^ L), (1 : ℝ) / ((j : ℝ) ^ 2) := by
          have hd_le_all : ∀ r : ZMod (2 ^ L), (dOf r).natAbs ≤ q * 2 ^ L := fun r =>
            (signedDistQ_ne_zero_and_chord (s := s) hq_odd ha r).2.1
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun r => M < (dOf r).natAbs))
            (fun r => 0 ≤ dOf r)
            (fun r => C_f / (((dOf r).natAbs : ℝ) ^ 2))).symm
          rw [hsp]
          have hp := sum_tail_half_le (q := q) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := a) (s := s) hq_odd (by
              have s1 : 0 ≤ dOf r₁ := (Finset.mem_filter.mp h1).2.2
              have s2 : 0 ≤ dOf r₂ := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq
              dsimp only [dOf] at s1 s2 heq
              omega))
          have hn := sum_tail_half_le (q := q) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDistQ_injective (a := a) (s := s) hq_odd (by
              have s1 : ¬ 0 ≤ dOf r₁ := (Finset.mem_filter.mp h1).2.2
              have s2 : ¬ 0 ≤ dOf r₂ := (Finset.mem_filter.mp h2).2.2
              change (dOf r₁).natAbs = (dOf r₂).natAbs at heq
              dsimp only [dOf] at s1 s2 heq
              omega))
          have heq1 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r) := by
            ext r; simp [Finset.mem_filter]
          have heq2 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => ¬ 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r) := by
            ext r; simp [Finset.mem_filter]
          rw [heq1, heq2]; linarith
      _ ≤ 2 * C_f * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (q * 2 ^ L) hM_pos) (by positivity)
      _ = 2 * C_f / (M : ℝ) := by ring
  have hf_norm : ‖(∑ w ∈ ballotFinset 0 0 L, f (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤
      η / 6 + 2 * C_f / (M : ℝ) := by
    rw [hf_eq]
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (2 ^ L)))
      (fun r => (dOf r).natAbs ≤ M) (fun r => cHat r * ballotNu 0 0 L r)).symm
    rw [show (Finset.univ.filter (fun r => ¬ (dOf r).natAbs ≤ M)) =
        Finset.univ.filter (fun r => M < (dOf r).natAbs) by ext r; simp [not_le]] at hsp
    rw [hsp]; exact (norm_add_le _ _).trans (add_le_add hpk_sum htl_sum)
  have htot :
      (∑ w ∈ ballotFinset 0 0 L, g (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) =
      (∑ w ∈ ballotFinset 0 0 L, (g (zPreimage L w) - f (zPreimage L w))) /
        ((ballotCount 0 0 L : ℝ) : ℂ) +
      (∑ w ∈ ballotFinset 0 0 L, f (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun _ _ => by ring)
  calc ‖(∑ w ∈ ballotFinset 0 0 L,
          eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                 (a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖
      = ‖(∑ w ∈ ballotFinset 0 0 L, g (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
          simp_rw [g, h2L_r]
    _ ≤ ‖(∑ w ∈ ballotFinset 0 0 L, (g (zPreimage L w) - f (zPreimage L w))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖ +
        ‖(∑ w ∈ ballotFinset 0 0 L, f (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
          rw [htot]; exact norm_add_le _ _
    _ ≤ (2 * ε + η / 12) + (η / 6 + 2 * C_f / (M : ℝ)) := add_le_add hbd_err hf_norm
    _ < η := by linarith

/-- **Theorem 2B (`0` Axioms):** Unconditional `ℤ/qℤ` residue equidistribution directly on
the actual unweighted Collatz strict-ballot tree `C_L` for every odd modulus `q ≥ 1`. -/
theorem unconditional_actual_ballot_odd_modulus_equidist
    {q c : ℕ} (hq_odd : Odd q) (hc : c < q) :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((q : ℝ)⁻¹)) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hc0 : c = 0 := by omega
    subst hc0
    have heq : ∀ L : ℕ,
        (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 1 = 0)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) = 1 := fun L => by
      have hpos_nat : 0 < ballotCount 0 0 L :=
        ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
      have hpos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := Nat.cast_pos.mpr hpos_nat
      have hf : (ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 1 = 0) =
          ballotFinset 0 0 L := Finset.filter_true_of_mem (fun _ _ => Nat.mod_one _)
      rw [hf]
      have hcard : (ballotFinset 0 0 L).card = ballotCount 0 0 L := rfl
      rw [hcard]
      exact div_self hpos.ne'
    simp [heq]
  have hq3 : 3 ≤ q := by rcases hq_odd with ⟨u, rfl⟩; omega
  have hchar_any : ∀ a : ℕ, 1 ≤ a → a < q →
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0) := by
    intro a ha1 halt
    set g : ℕ := Nat.gcd q a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (by omega)
    have hq'_dvd : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q a)).symm
    have ha'_dvd : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q a)).symm
    have hq'_odd : Odd (q / g) := by
      rcases hq_odd with ⟨u, hu⟩
      have : ¬ (2 ∣ q / g) := fun h2 => by
        have : 2 ∣ q := by rw [hq'_dvd]; exact dvd_mul_of_dvd_right h2 g
        omega
      exact Nat.odd_iff.mpr (by omega)
    have hq'_ge3 : 3 ≤ q / g := by
      have hq'_ne0 : q / g ≠ 0 := by intro h0; rw [h0, mul_zero] at hq'_dvd; omega
      have hq'_ne1 : q / g ≠ 1 := by
        intro h1; have : g = q := by rw [hq'_dvd, h1, mul_one]
        have : q ∣ a := by rw [← this]; exact Nat.gcd_dvd_right q a
        have := Nat.le_of_dvd ha1 this; omega
      rcases hq'_odd with ⟨u, hu⟩; omega
    have hnot_dvd : ¬ (q / g ∣ a / g) := fun hd => by
      have hqa : q ∣ a := by
        rcases hd with ⟨t, ht⟩
        exact ⟨t, by rw [ha'_dvd, ht, hq'_dvd, Nat.mul_div_cancel_left _ hg_pos, mul_assoc]⟩
      have := Nat.le_of_dvd ha1 hqa; omega
    have hvan := unconditional_actual_ballot_joint_real_odd_profinite_vanishing
      hq'_odd hq'_ge3 hnot_dvd 0
    refine hvan.congr fun L => ?_
    refine congrArg norm (congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun w _ => ?_))
    congr 1
    have hq_r : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast hq'_dvd
    have ha_r : (a : ℝ) = (g : ℝ) * ((a / g : ℕ) : ℝ) := by exact_mod_cast ha'_dvd
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hq'_ne : ((q / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q / g ≠ 0)
    rw [hq_r, ha_r]; simp only [Int.cast_zero, zero_mul, zero_div, zero_add]
    field_simp [hg_ne, hq'_ne]
  have hid : ∀ L : ℕ,
      (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹ =
      ((∑ a ∈ Finset.Ico (1 : ℕ) q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) / (q : ℂ)).re := by
    intro L
    have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
    have hsum_all :
        ∑ a ∈ Finset.range q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
        (q : ℂ) * (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℂ) := by
      have : ∀ a ∈ Finset.range q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
          ∑ w ∈ ballotFinset 0 0 L,
            eReal ((a : ℝ) * (((zPreimage L w).val : ℝ) - (c : ℝ)) / (q : ℝ)) := fun a _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [← eReal_add]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      have hch : ∀ w ∈ ballotFinset 0 0 L,
          ∑ a ∈ Finset.range q,
            eReal ((a : ℝ) * (((zPreimage L w).val : ℝ) - (c : ℝ)) / (q : ℝ)) =
          if (zPreimage L w).val % q = c then (q : ℂ) else 0 :=
        fun w _ => char_orth_nat q c (zPreimage L w).val (by omega) hc
      rw [Finset.sum_congr rfl hch, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit0 :
        ∑ a ∈ Finset.range q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
        ((ballotCount 0 0 L : ℝ) : ℂ) +
        ∑ a ∈ Finset.Ico (1 : ℕ) q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) := by
      have hrange : Finset.range q = insert 0 (Finset.Ico (1 : ℕ) q) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp [eReal_zero, ballotCount]
    have hdiv_c :
        (∑ a ∈ Finset.Ico (1 : ℕ) q,
          eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) / (q : ℂ) =
        (((((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) - (q : ℝ)⁻¹ : ℝ) : ℂ) := by
      have h1 :
          ∑ a ∈ Finset.Ico (1 : ℕ) q,
            eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
            ((∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)) =
          (∑ a ∈ Finset.Ico (1 : ℕ) q,
            eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ)))) /
            ((ballotCount 0 0 L : ℝ) : ℂ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
      rw [h1]
      have h2 : ∑ a ∈ Finset.Ico (1 : ℕ) q,
            eReal (-((a : ℝ) * (c : ℝ) / (q : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) =
          (q : ℂ) * (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℂ) -
          ((ballotCount 0 0 L : ℝ) : ℂ) := by linear_combination hsum_all - hsplit0
      rw [h2]; push_cast
      have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hbc_ne : ((ballotCount 0 0 L : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hcnt_pos.ne'
      field_simp [hq_ne, hbc_ne]
    rw [hdiv_c, Complex.ofReal_re]
  have hnorm_zero : Filter.Tendsto
      (fun L : ℕ =>
        (∑ a ∈ Finset.Ico (1 : ℕ) q,
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖) / (q : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum_t : ∀ S : Finset ℕ,
        (∀ a ∈ S, Filter.Tendsto
          (fun L : ℕ =>
            ‖(∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)‖)
          Filter.atTop (nhds 0)) →
        Filter.Tendsto
          (fun L : ℕ =>
            ∑ a ∈ S,
              ‖(∑ w ∈ ballotFinset 0 0 L,
                  eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
                ((ballotCount 0 0 L : ℝ) : ℂ)‖)
          Filter.atTop (nhds 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s hna ih =>
          intro hS
          have ha0 := hS a (Finset.mem_insert_self a s)
          have hs0 := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
          simpa [Finset.sum_insert hna] using ha0.add hs0
    have hs := hsum_t (Finset.Ico (1 : ℕ) q)
      (fun a ha => hchar_any a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2)
    simpa only [zero_div] using hs.div_const (q : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hnorm_zero
  rw [Real.norm_eq_abs, hid L]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [norm_mul, norm_eReal, one_mul]

end

end CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase

/- APAF Bioinformatics | UnconditionalOddProfiniteBallotEquidistBase.lean | Approved | 2026-12-20 -/
