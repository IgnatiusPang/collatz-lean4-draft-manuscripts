/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
import CollatzAnalytic.RationalThreeAdicFreqVanishingBase
import CollatzAnalytic.TentCutoffAndFourierInversionBase

/-!
# Unconditional Joint `ℝ/ℤ × ℤ/3^k ℤ` Equidistribution on Actual `C_L` (`#612` Base 3B-ii)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Theorem 3B-1 (`unconditional_actual_ballot_joint_real_three_adic_vanishing`):**
   For every `k ≥ 1`, every `a : ℕ` with `¬ (3 ∣ a)`, and every fixed `s : ℤ`,
   `‖(ballotCount 0 0 L)⁻¹ * ∑_{w ∈ C_L} e((s / 2^L + a / 3^k) * z_L(w))‖ → 0`.
2. **Theorem 3B-2 (`unconditional_actual_ballot_three_adic_residue_equidist`):**
   For every `k ≥ 1` and every `c < 3^k`, the fraction of `w ∈ C_L` with `z_L(w) % 3^k = c`
   converges to `3^{-k}`.
3. **Corollary 3B-3 (`unconditional_unwrapped_mod3_density_one_third`):**
   Unconditional `1/3` asymptotic density of the unwrapped residue `z_L(w) ≡ 2 (mod 3)`.
-/

namespace CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.RationalThreeAdicFreqVanishingBase
open CollatzAnalytic.TentCutoffAndFourierInversionBase

lemma addCharB_neg_mul_eq_eReal (L : ℕ) (r z : ZMod (2 ^ L)) :
    addCharB L (-(r * z)) = eReal (-((r.val : ℝ) * (z.val : ℝ)) / (2 : ℝ) ^ L) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  set n_i : ℤ := -((r.val : ℤ) * (z.val : ℤ))
  have hneg : -(r * z) = (n_i : ZMod (2 ^ L)) := by
    dsimp only [n_i]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hneg, addCharB_eq_eReal]
  have hmod : (((n_i : ZMod (2 ^ L)).val : ℕ) : ℤ) = n_i % ((2 ^ L : ℕ) : ℤ) := by
    exact_mod_cast ZMod.val_intCast n_i
  have hdiv : n_i = ((2 ^ L : ℕ) : ℤ) * (n_i / ((2 ^ L : ℕ) : ℤ)) + n_i % ((2 ^ L : ℕ) : ℤ) :=
    (Int.mul_ediv_add_emod n_i ((2 ^ L : ℕ) : ℤ)).symm
  have hr : -((r.val : ℝ) * (z.val : ℝ)) / (2 : ℝ) ^ L =
      (((n_i : ZMod (2 ^ L)).val : ℕ) : ℝ) / (2 : ℝ) ^ L +
        ((n_i / ((2 ^ L : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hni : (n_i : ℝ) = -((r.val : ℝ) * (z.val : ℝ)) := by dsimp only [n_i]; push_cast; ring
    have hdi : (n_i : ℝ) = (2 : ℝ) ^ L * ((n_i / ((2 ^ L : ℕ) : ℤ) : ℤ) : ℝ) +
        (((n_i : ZMod (2 ^ L)).val : ℕ) : ℝ) := by
      have : n_i = ((2 ^ L : ℕ) : ℤ) * (n_i / ((2 ^ L : ℕ) : ℤ)) +
          (((n_i : ZMod (2 ^ L)).val : ℕ) : ℤ) := by rw [hmod]; exact hdiv
      exact_mod_cast this
    rw [← hni, hdi]; field_simp [h2L_pos.ne']; ring
  rw [hr, eReal_add_int]

lemma sum_tail_half_le {q N M : ℕ} {C_f : ℝ} (hCf : 0 ≤ C_f)
    (dOf : ZMod N → ℤ) (hd_le : ∀ r : ZMod N, (dOf r).natAbs ≤ q * N)
    (S : Finset (ZMod N))
    (hSM : ∀ r ∈ S, M < (dOf r).natAbs)
    (hSinj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, (dOf r₁).natAbs = (dOf r₂).natAbs → r₁ = r₂) :
    ∑ r ∈ S, C_f / (((dOf r).natAbs : ℝ) ^ 2) ≤
      C_f * ∑ j ∈ Finset.Ioc M (q * N), (1 : ℝ) / ((j : ℝ) ^ 2) := by
  rw [Finset.mul_sum]
  have hle_img : ∑ r ∈ S, C_f / (((dOf r).natAbs : ℝ) ^ 2) =
      ∑ j ∈ S.image (fun r => (dOf r).natAbs), C_f * ((1 : ℝ) / ((j : ℝ) ^ 2)) := by
    rw [Finset.sum_image (fun r₁ h1 r₂ h2 h => hSinj r₁ h1 r₂ h2 h)]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hle_img]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
  exact Finset.mem_Ioc.mpr ⟨hSM r hr, hd_le r⟩

lemma boundary_tent_error_le {L m : ℕ}
    (hm_ge1 : 1 ≤ m) (h2m_le : 2 * m ≤ 2 ^ L)
    (g : ZMod (2 ^ L) → ℂ) (hg_norm : ∀ z, ‖g z‖ = 1) :
    let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
    ‖(∑ w ∈ ballotFinset 0 0 L, (g (zPreimage L w) - f (zPreimage L w))) /
      ((ballotCount 0 0 L : ℝ) : ℂ)‖ ≤
      (((ballotFinset 0 0 L).filter
          (fun w => (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) := by
  dsimp only
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le]
  refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
  refine (norm_sum_le _ _).trans ?_
  have hcard_eq :
      (((ballotFinset 0 0 L).filter
          (fun w => (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m)).card : ℝ) =
        ∑ w ∈ ballotFinset 0 0 L,
          if (zPreimage L w - (-((m - 1 : ℕ) : ZMod (2 ^ L)))).val < 2 * m then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard_eq]
  refine Finset.sum_le_sum fun w _ => ?_
  have hfg :
      g (zPreimage L w) - (tentCutoff (2 ^ L) m (zPreimage L w).val : ℂ) * g (zPreimage L w) =
      ((1 - tentCutoff (2 ^ L) m (zPreimage L w).val : ℝ) : ℂ) * g (zPreimage L w) := by
    push_cast; ring
  rw [hfg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (tentCutoff_le_one (2 ^ L) m _ hm_ge1)), hg_norm _, mul_one]
  split_ifs with hin
  · linarith [tentCutoff_nonneg (2 ^ L) m (zPreimage L w).val]
  · have hz_lt : (zPreimage L w).val < 2 ^ L := ZMod.val_lt _
    have hval_ge : 2 * m ≤ (zPreimage L w + ((m - 1 : ℕ) : ZMod (2 ^ L))).val := by
      simpa [sub_neg_eq_add] using not_lt.mp hin
    have hlo : m ≤ (zPreimage L w).val := by
      by_contra hlt; push Not at hlt
      have hadd : (zPreimage L w + ((m - 1 : ℕ) : ZMod (2 ^ L))).val =
          (zPreimage L w).val + (m - 1) := by
        conv_lhs => arg 1; arg 1; rw [← ZMod.natCast_zmod_val (zPreimage L w)]
        rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have hhi : (zPreimage L w).val + m ≤ 2 ^ L := by
      by_contra hgt; push Not at hgt
      have hadd : (zPreimage L w + ((m - 1 : ℕ) : ZMod (2 ^ L))).val =
          (zPreimage L w).val + (m - 1) - 2 ^ L := by
        conv_lhs => arg 1; arg 1; rw [← ZMod.natCast_zmod_val (zPreimage L w)]
        rw [← Nat.cast_add, ZMod.val_natCast]
        have h1 : 2 ^ L ≤ (zPreimage L w).val + (m - 1) := by omega
        have h2 : (zPreimage L w).val + (m - 1) < 2 * 2 ^ L := by omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [tentCutoff_eq_one hm_ge1 hlo hhi, sub_self]

/-- Signed distance `signedDist` for `num = a * 2^L + 3^k * s - 3^k * r.val`. -/
private def signedNum (L k a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) : ℤ :=
  (a : ℤ) * ((2 ^ L : ℕ) : ℤ) + ((3 ^ k : ℕ) : ℤ) * s - ((3 ^ k : ℕ) : ℤ) * (r.val : ℤ)

private def signedDist (L k a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) : ℤ :=
  let Q : ℤ := ((3 ^ k * 2 ^ L : ℕ) : ℤ)
  let num : ℤ := signedNum L k a s r
  num - Q * ((num + Q / 2) / Q)

private lemma signedDist_dvd_sub (L k a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) :
    ((3 ^ k * 2 ^ L : ℕ) : ℤ) ∣ (signedNum L k a s r - signedDist L k a s r) :=
  ⟨(signedNum L k a s r + ((3 ^ k * 2 ^ L : ℕ) : ℤ) / 2) / ((3 ^ k * 2 ^ L : ℕ) : ℤ), by
    dsimp only [signedDist]; ring⟩

private lemma signedDist_cong_mod (L k a : ℕ) (s : ℤ) (r : ZMod (2 ^ L)) :
    ((3 ^ k : ℕ) : ZMod (2 ^ L)) * r =
      ((((3 ^ k : ℕ) : ℤ) * s - signedDist L k a s r : ℤ) : ZMod (2 ^ L)) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hQ := signedDist_dvd_sub L k a s r
  have hNdvd : ((2 ^ L : ℕ) : ℤ) ∣ (signedNum L k a s r - signedDist L k a s r) :=
    (dvd_mul_left ((2 ^ L : ℕ) : ℤ) ((3 ^ k : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
  have h0 : ((signedNum L k a s r - signedDist L k a s r : ℤ) : ZMod (2 ^ L)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hNdvd
  have h2L0 : (2 : ZMod (2 ^ L)) ^ L = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ L)
  have hnum_c : (signedNum L k a s r : ZMod (2 ^ L)) =
      (3 : ZMod (2 ^ L)) ^ k * (s : ZMod (2 ^ L)) - (3 : ZMod (2 ^ L)) ^ k * r := by
    dsimp only [signedNum]
    push_cast
    rw [h2L0, mul_zero, zero_add, ZMod.natCast_zmod_val]
  rw [Int.cast_sub, hnum_c] at h0
  push_cast
  linear_combination -h0

private lemma signedDist_ne_zero_and_chord {L k a : ℕ} {s : ℤ}
    (hk : 1 ≤ k) (ha : ¬ (3 ∣ a)) (r : ZMod (2 ^ L)) :
    signedDist L k a s r ≠ 0 ∧
    (signedDist L k a s r).natAbs ≤ 3 ^ k * 2 ^ L ∧
    4 * (|signedDist L k a s r| : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ) ≤
      ‖eReal ((signedNum L k a s r : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ)) - 1‖ := by
  have ⟨hchord, hdvd_qN, hd_abs⟩ :=
    norm_eReal_sub_one_ge_signed (q := 3 ^ k) (N := 2 ^ L) (num := signedNum L k a s r)
      (Nat.one_le_pow k 3 (by decide)) (Nat.one_le_pow L 2 (by decide))
  have hchord' :
      4 * (|signedDist L k a s r| : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ) ≤
        ‖eReal ((signedNum L k a s r : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ)) - 1‖ := hchord
  have hdvd_qN' : ((3 ^ k * 2 ^ L : ℕ) : ℤ) ∣ (signedNum L k a s r - signedDist L k a s r) :=
    hdvd_qN
  have hd_abs' : |signedDist L k a s r| ≤ ((3 ^ k * 2 ^ L : ℕ) : ℤ) / 2 := hd_abs
  have hnz : signedDist L k a s r ≠ 0 := by
    intro hd0
    rw [hd0, sub_zero] at hdvd_qN'
    have hqdvd : ((3 ^ k : ℕ) : ℤ) ∣ signedNum L k a s r :=
      (dvd_mul_right ((3 ^ k : ℕ) : ℤ) ((2 ^ L : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
    have h1 : signedNum L k a s r =
        (a : ℤ) * ((2 ^ L : ℕ) : ℤ) + ((3 ^ k : ℕ) : ℤ) * (s - (r.val : ℤ)) := by
      dsimp only [signedNum]; ring
    rw [h1] at hqdvd
    have hqaN : ((3 ^ k : ℕ) : ℤ) ∣ ((a * 2 ^ L : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact (dvd_add_left (dvd_mul_right ((3 ^ k : ℕ) : ℤ) _)).mp hqdvd
    have h3dvd : 3 ∣ a * 2 ^ L :=
      (dvd_pow_self 3 (by omega : k ≠ 0)).trans (Int.natCast_dvd_natCast.mp hqaN)
    have h3N : ¬ (3 ∣ 2 ^ L) := fun h =>
      (by decide : ¬ (3 ∣ 2)) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h)
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3dvd with h3a | h3n
    · exact ha h3a
    · exact h3N h3n
  have hd_le : (signedDist L k a s r).natAbs ≤ 3 ^ k * 2 ^ L :=
    Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; omega)
  exact ⟨hnz, hd_le, hchord'⟩

private lemma tent_char_term_eq_pow {L k a : ℕ} {s : ℤ} (r z : ZMod (2 ^ L)) :
    eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
        (a : ℝ) * (z.val : ℝ) / ((3 ^ k : ℕ) : ℝ)) * addCharB L (-(r * z)) =
      (eReal ((signedNum L k a s r : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ))) ^ z.val := by
  rw [addCharB_neg_mul_eq_eReal, ← eReal_add]
  unfold eReal
  rw [← Complex.exp_nat_mul]
  congr 1
  dsimp only [signedNum]
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
  push_cast
  field_simp [h3k, h2L]
  ring

private lemma norm_cHat_le_of_signedDist {L k a m : ℕ} {s : ℤ} {ε : ℝ}
    (hk : 1 ≤ k) (ha : ¬ (3 ∣ a)) (hm_ge1 : 1 ≤ m) (h2m_le : 2 * m ≤ 2 ^ L)
    (hε_pos : 0 < ε) (hm_ge_half : ε * ((2 ^ L : ℕ) : ℝ) / 2 ≤ (m : ℝ))
    (r : ZMod (2 ^ L)) :
    let g : ZMod (2 ^ L) → ℂ := fun z =>
      eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
        (a : ℝ) * (z.val : ℝ) / ((3 ^ k : ℕ) : ℝ))
    let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
    let cHat : ℂ := (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
    ‖cHat‖ ≤ (((3 ^ k : ℕ) : ℝ) ^ 2 / (2 * ε)) / (((signedDist L k a s r).natAbs : ℝ) ^ 2) := by
  dsimp only
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  obtain ⟨hnz, _, hchord⟩ := signedDist_ne_zero_and_chord (s := s) hk ha r
  set ζ : ℂ := eReal ((signedNum L k a s r : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ))
  have hsum_eq :
      ∑ z : ZMod (2 ^ L),
          ((tentCutoff (2 ^ L) m z.val : ℂ) *
            eReal ((s : ℝ) * (z.val : ℝ) / ((2 ^ L : ℕ) : ℝ) +
              (a : ℝ) * (z.val : ℝ) / ((3 ^ k : ℕ) : ℝ))) * addCharB L (-(r * z)) =
        ∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z := by
    refine Finset.sum_bij (fun z _ => z.val)
      (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
      (fun _ _ _ _ h => ZMod.val_injective _ h)
      (fun j hj => ⟨(j : ZMod (2 ^ L)), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩) ?_
    intro z _
    rw [mul_assoc, tent_char_term_eq_pow]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hd_pos : (0 : ℝ) < (|signedDist L k a s r| : ℝ) := by exact_mod_cast abs_pos.mpr hnz
    have hpos : 0 < 4 * (|signedDist L k a s r| : ℝ) / ((3 ^ k * 2 ^ L : ℕ) : ℝ) := by positivity
    rw [h1, sub_self, norm_zero] at hchord; linarith
  have htent := norm_sum_tentCutoff_mul_pow_le hm_ge1 h2m_le (norm_eReal _) hζ_ne
  rw [hsum_eq, norm_div, Complex.norm_natCast]
  have hda : (|signedDist L k a s r| : ℝ) = ((signedDist L k a s r).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hch' : 4 * ((signedDist L k a s r).natAbs : ℝ) / (((3 ^ k : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ)) ≤
      ‖ζ - 1‖ := by
    rw [← hda]; simpa [Nat.cast_mul] using hchord
  have hch_sq : (4 * ((signedDist L k a s r).natAbs : ℝ) /
      (((3 ^ k : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ))) ^ 2 ≤ ‖ζ - 1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hch' 2
  have hqR_pos : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  have hNR_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdR_pos : (0 : ℝ) < ((signedDist L k a s r).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hnz
  have hch_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
  have hsum_norm_le :
      ‖∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z‖ ≤
        4 / ((m : ℝ) * ‖ζ - 1‖ ^ 2) := htent
  generalize ((3 ^ k : ℕ) : ℝ) = qR at hch_sq hqR_pos ⊢
  generalize ((2 ^ L : ℕ) : ℝ) = NR at hch_sq hNR_pos hm_ge_half ⊢
  generalize (m : ℝ) = mR at hsum_norm_le hmR_pos hm_ge_half ⊢
  generalize ((signedDist L k a s r).natAbs : ℝ) = dR at hch_sq hdR_pos ⊢
  generalize ‖ζ - 1‖ = ch at hsum_norm_le hch_sq hch_pos ⊢
  generalize ‖∑ z ∈ Finset.range (2 ^ L), (tentCutoff (2 ^ L) m z : ℂ) * ζ ^ z‖ = S_norm at hsum_norm_le ⊢
  have h1 : S_norm / NR ≤ 4 / (NR * mR * ch ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hsum_norm_le hNR_pos.le
    refine hdiv.trans_eq ?_
    field_simp [hNR_pos.ne', hmR_pos.ne', hch_pos.ne']
  have h2 : 4 / (NR * mR * ch ^ 2) ≤ qR ^ 2 * NR / (4 * mR * dR ^ 2) := by
    have hden : NR * mR * (4 * dR / (qR * NR)) ^ 2 ≤ NR * mR * ch ^ 2 :=
      mul_le_mul_of_nonneg_left hch_sq (by positivity)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hden
    refine h3.trans_eq ?_
    field_simp [hNR_pos.ne', hmR_pos.ne', hqR_pos.ne', hdR_pos.ne']
  have h3 : qR ^ 2 * NR / (4 * mR * dR ^ 2) ≤ (qR ^ 2 / (2 * ε)) / dR ^ 2 := by
    have h4m : 2 * ε * NR ≤ 4 * mR := by linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h4m (mul_nonneg (sq_nonneg qR) (sq_nonneg dR))
    linarith
  exact (h1.trans h2).trans h3

private lemma signedDist_injective {L k a : ℕ} {s : ℤ} :
    Function.Injective (signedDist L k a s) := fun r₁ r₂ heq => by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hqr : ((3 ^ k : ℕ) : ZMod (2 ^ L)) * r₁ = ((3 ^ k : ℕ) : ZMod (2 ^ L)) * r₂ := by
    rw [signedDist_cong_mod L k a s r₁, signedDist_cong_mod L k a s r₂, heq]
  have hd_q : ((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) * ((r₁.val : ℤ) - (r₂.val : ℤ)) := by
    have hz : ((3 ^ k : ℕ) : ZMod (2 ^ L)) * (r₁ - r₂) = 0 := by rw [mul_sub, hqr, sub_self]
    have hcast : ((((3 ^ k : ℕ) : ℤ) * ((r₁.val : ℤ) - (r₂.val : ℤ)) : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simpa [Nat.cast_pow] using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hcop : Nat.Coprime (2 ^ L) (3 ^ k) :=
    Nat.Coprime.pow_right k (Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3))
  have hd_nat : 2 ^ L ∣ 3 ^ k * ((r₁.val : ℤ) - (r₂.val : ℤ)).natAbs := by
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
      · have : t ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ t := by omega
        nlinarith
    rw [this, mul_zero] at ht; omega)

private lemma signedDist_ne_qs {L k a : ℕ} {s : ℤ} (hk : 1 ≤ k) (ha : ¬ (3 ∣ a))
    (r : ZMod (2 ^ L)) :
    ((3 ^ k : ℕ) : ℤ) * s - signedDist L k a s r ≠ 0 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hN_pos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  intro h0
  have hd_eq : signedDist L k a s r = ((3 ^ k : ℕ) : ℤ) * s := by linarith
  have hQ := signedDist_dvd_sub L k a s r
  have hnum_sub : signedNum L k a s r - signedDist L k a s r =
      (a : ℤ) * ((2 ^ L : ℕ) : ℤ) - ((3 ^ k : ℕ) : ℤ) * (r.val : ℤ) := by
    dsimp only [signedNum]; rw [hd_eq]; ring
  rw [hnum_sub] at hQ
  have hNd : ((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) * (r.val : ℤ) := by
    have h1 : ((2 ^ L : ℕ) : ℤ) ∣
        ((a : ℤ) * ((2 ^ L : ℕ) : ℤ) - ((3 ^ k : ℕ) : ℤ) * (r.val : ℤ)) :=
      (dvd_mul_left ((2 ^ L : ℕ) : ℤ) ((3 ^ k : ℕ) : ℤ)).trans (by rwa [← Nat.cast_mul])
    have h2 : ((2 ^ L : ℕ) : ℤ) ∣ (a : ℤ) * ((2 ^ L : ℕ) : ℤ) := dvd_mul_left _ _
    have := dvd_sub h2 h1
    simpa using this
  have hcop : Nat.Coprime (2 ^ L) (3 ^ k) :=
    Nat.Coprime.pow_right k (Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3))
  have hr_dvd : 2 ^ L ∣ 3 ^ k * r.val := by
    exact_mod_cast (by simpa [Nat.cast_mul] using hNd : ((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ k * r.val : ℕ) : ℤ))
  have hr0 : r.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hr_dvd) (ZMod.val_lt r)
  rw [hr0, Nat.cast_zero, mul_zero, sub_zero] at hQ
  have hQ_nat : 3 ^ k * 2 ^ L ∣ a * 2 ^ L := by
    exact Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_mul])
  have hqa : 3 ^ k ∣ a := Nat.dvd_of_mul_dvd_mul_right hN_pos hQ_nat
  exact ha ((dvd_pow_self 3 (by omega : k ≠ 0)).trans hqa)

/-- **Theorem 3B-1 (`0` Axioms):** Unconditional joint `ℝ/ℤ × ℤ/3^k ℤ` exponential-sum
vanishing directly on the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_actual_ballot_joint_real_three_adic_vanishing
    {k a : ℕ} (hk : 1 ≤ k) (ha : ¬ (3 ∣ a)) (s : ℤ) :
    Filter.Tendsto
      (fun L : ℕ =>
        ‖(∑ w ∈ ballotFinset 0 0 L,
            eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                   (a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖)
      Filter.atTop (nhds 0) := by
  have hq_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := min (1 / 8) (η / 8)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_η : 2 * ε ≤ η / 4 := by linarith [min_le_right (1 / 8 : ℝ) (η / 8)]
  set C_f : ℝ := ((3 ^ k : ℕ) : ℝ) ^ 2 / (2 * ε)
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
      ∀ d ∈ B_set, ((3 ^ k : ℕ) : ℤ) * s - d ≠ 0 →
        ∀ r : ZMod (2 ^ L),
          ((3 ^ k : ℕ) : ZMod (2 ^ L)) * r = ((((3 ^ k : ℕ) : ℤ) * s - d : ℤ) : ZMod (2 ^ L)) →
            ‖ballotNu 0 0 L r‖ < δ_pk := by
    have hsingle : ∀ d ∈ B_set, ∀ᶠ L : ℕ in Filter.atTop,
        ((3 ^ k : ℕ) : ℤ) * s - d ≠ 0 →
          ∀ r : ZMod (2 ^ L),
            ((3 ^ k : ℕ) : ZMod (2 ^ L)) * r = ((((3 ^ k : ℕ) : ℤ) * s - d : ℤ) : ZMod (2 ^ L)) →
              ‖ballotNu 0 0 L r‖ < δ_pk := fun d _ => by
      by_cases h0 : ((3 ^ k : ℕ) : ℤ) * s - d = 0
      · exact Filter.Eventually.of_forall fun _ hne => absurd h0 hne
      · have hvan := unconditional_three_adic_rational_freq_ballot_vanishing
          k (((3 ^ k : ℕ) : ℤ) * s - d) h0 δ_pk hδ_pos
        filter_upwards [hvan] with L hL _ r hreq
        exact hL r (by simpa [Nat.cast_pow] using hreq)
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
  have hL_big : ∀ᶠ L : ℕ in Filter.atTop,
      L_d ≤ L ∧ (16 : ℝ) ≤ ε * (2 : ℝ) ^ L := by
    have h2top : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ L) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop L_d,
      h2top.eventually_ge_atTop (16 / ε)] with L h1 h2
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
      (a : ℝ) * (z.val : ℝ) / ((3 ^ k : ℕ) : ℝ))
  let f : ZMod (2 ^ L) → ℂ := fun z => (tentCutoff (2 ^ L) m z.val : ℂ) * g z
  let cHat : ZMod (2 ^ L) → ℂ := fun r =>
    (∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)
  let dOf : ZMod (2 ^ L) → ℤ := signedDist L k a s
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
          have hnz := (signedDist_ne_zero_and_chord (s := s) hk ha r).1
          have hqr := signedDist_cong_mod L k a s r
          have hcb := norm_cHat_le_of_signedDist (s := s) hk ha hm_ge1 h2m_le hε_pos hm_ge_half r
          have hd_le : (dOf r).natAbs ≤ M := (Finset.mem_filter.mp hr).2
          have hd_abs_le : |dOf r| ≤ (M : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hd_le
          have hd_mem : dOf r ∈ B_set := Finset.mem_Icc.mpr (abs_le.mp hd_abs_le)
          have hnu_lt := hpeak_L (dOf r) hd_mem (signedDist_ne_qs hk ha r) r hqr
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
            (fun _ _ _ _ h => signedDist_injective h)
      _ = η / 6 := by
          have hBcard : B_set.card = 2 * M + 1 := by
            dsimp only [B_set]; rw [Int.card_Icc]; omega
          rw [hBcard]; dsimp only [δ_pk]
          field_simp [hCf_pos.ne', show ((2 * M + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have htl_sum : ‖∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs),
      cHat r * ballotNu 0 0 L r‖ ≤ 2 * C_f / (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs), ‖cHat r * ballotNu 0 0 L r‖
        ≤ ∑ r ∈ Finset.univ.filter (fun r => M < (dOf r).natAbs),
            C_f / (((dOf r).natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hcb := norm_cHat_le_of_signedDist (s := s) hk ha hm_ge1 h2m_le hε_pos hm_ge_half r
          rw [norm_mul]
          have hnu_le : ‖ballotNu 0 0 L r‖ ≤ 1 :=
            norm_ballotNu_le_one (t := 0) (m := 0) (n := L) (by decide) r
          exact (mul_le_of_le_one_right (norm_nonneg _) hnu_le).trans hcb
      _ ≤ 2 * C_f * ∑ j ∈ Finset.Ioc M (3 ^ k * 2 ^ L), (1 : ℝ) / ((j : ℝ) ^ 2) := by
          have hd_le_all : ∀ r : ZMod (2 ^ L), (dOf r).natAbs ≤ 3 ^ k * 2 ^ L := fun r =>
            (signedDist_ne_zero_and_chord (s := s) hk ha r).2.1
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun r => M < (dOf r).natAbs))
            (fun r => 0 ≤ dOf r)
            (fun r => C_f / (((dOf r).natAbs : ℝ) ^ 2))).symm
          rw [hsp]
          have hp := sum_tail_half_le (q := 3 ^ k) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDist_injective (L := L) (k := k) (a := a) (s := s) (by
              dsimp only [dOf] at heq
              have s1 : 0 ≤ signedDist L k a s r₁ := (Finset.mem_filter.mp h1).2.2
              have s2 : 0 ≤ signedDist L k a s r₂ := (Finset.mem_filter.mp h2).2.2
              omega))
          have hn := sum_tail_half_le (q := 3 ^ k) (N := 2 ^ L) hCf_pos.le dOf hd_le_all
            (Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r))
            (fun r hr => (Finset.mem_filter.mp hr).2.1)
            (fun r₁ h1 r₂ h2 heq => signedDist_injective (L := L) (k := k) (a := a) (s := s) (by
              dsimp only [dOf] at heq
              have s1 : ¬ 0 ≤ signedDist L k a s r₁ := (Finset.mem_filter.mp h1).2.2
              have s2 : ¬ 0 ≤ signedDist L k a s r₂ := (Finset.mem_filter.mp h2).2.2
              omega))
          have heq1 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ 0 ≤ dOf r) := by
            ext r; simp [Finset.mem_filter]
          have heq2 : (Finset.univ.filter (fun r => M < (dOf r).natAbs)).filter (fun r => ¬ 0 ≤ dOf r) =
              Finset.univ.filter (fun r => M < (dOf r).natAbs ∧ ¬ 0 ≤ dOf r) := by
            ext r; simp [Finset.mem_filter]
          rw [heq1, heq2]; linarith
      _ ≤ 2 * C_f * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (3 ^ k * 2 ^ L) hM_pos) (by positivity)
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
                 (a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
        ((ballotCount 0 0 L : ℝ) : ℂ)‖
      = ‖(∑ w ∈ ballotFinset 0 0 L, g (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
          simp_rw [g, h2L_r]
    _ ≤ ‖(∑ w ∈ ballotFinset 0 0 L, (g (zPreimage L w) - f (zPreimage L w))) /
          ((ballotCount 0 0 L : ℝ) : ℂ)‖ +
        ‖(∑ w ∈ ballotFinset 0 0 L, f (zPreimage L w)) / ((ballotCount 0 0 L : ℝ) : ℂ)‖ := by
          rw [htot]; exact norm_add_le _ _
    _ ≤ (2 * ε + η / 12) + (η / 6 + 2 * C_f / (M : ℝ)) := add_le_add hbd_err hf_norm
    _ < η := by linarith

/-! ## 2. Theorem 3B-2: Unconditional `ℤ/3^k ℤ` Equidistribution & `1/3` Unwrapped Density -/

/-- **Theorem 3B-2 (`0` Axioms):** Unconditional `ℤ/3^k ℤ` residue equidistribution directly on
the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_actual_ballot_three_adic_residue_equidist
    {k c : ℕ} (hk : 1 ≤ k) (hc : c < 3 ^ k) :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((3 : ℝ) ^ (-(k : ℤ)))) := by
  have hchar_any : ∀ a : ℕ, 1 ≤ a → a < 3 ^ k →
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0) := by
    intro a ha1 halt
    obtain ⟨j, a', ha'_not3, hfac⟩ : ∃ j a', ¬ (3 ∣ a') ∧ a = 3 ^ j * a' := by
      have : ∀ n : ℕ, n ≠ 0 → ∃ j a', ¬ (3 ∣ a') ∧ n = 3 ^ j * a' := fun n hn => by
        induction n using Nat.strong_induction_on with
        | _ n ih =>
            by_cases h3 : 3 ∣ n
            · rcases h3 with ⟨m, hm⟩
              obtain ⟨j, a', hna', hfa⟩ := ih m (by omega) (by omega)
              exact ⟨j + 1, a', hna', by rw [hm, hfa, pow_succ']; ring⟩
            · exact ⟨0, n, h3, by simp⟩
      exact this a (by omega)
    have hj_lt : j < k := by
      by_contra hge; push Not at hge
      have ha'1 : 1 ≤ a' := by
        by_contra h0; have : a' = 0 := by omega
        rw [this, mul_zero] at hfac; omega
      have hge_pow : 3 ^ k ≤ a := by
        rw [hfac]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ ha'1)
      omega
    have hvan := unconditional_actual_ballot_joint_real_three_adic_vanishing
      (k := k - j) (a := a') (by omega) ha'_not3 0
    refine hvan.congr fun L => ?_
    refine congrArg norm (congrArg (· / ((ballotCount 0 0 L : ℝ) : ℂ)) (Finset.sum_congr rfl fun w _ => ?_))
    congr 1
    have hq_eq : ((3 ^ k : ℕ) : ℝ) = ((3 ^ j : ℕ) : ℝ) * ((3 ^ (k - j) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← pow_add, show j + (k - j) = k by omega] : 3 ^ k = 3 ^ j * 3 ^ (k - j))
    rw [hfac, hq_eq]; simp only [Int.cast_zero, zero_mul, zero_div, zero_add]; push_cast
    field_simp [show (3 : ℝ) ^ j ≠ 0 by positivity, show (3 : ℝ) ^ (k - j) ≠ 0 by positivity]
  have hid : ∀ L : ℕ,
      (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℝ) /
        (ballotCount 0 0 L : ℝ) - (3 : ℝ) ^ (-(k : ℤ)) =
      ((∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) / ((3 ^ k : ℕ) : ℂ)).re := by
    intro L
    have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (t := 0) (m := 0) (n := L) (by decide)
    have hsum_all :
        ∑ a ∈ Finset.range (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) =
        ((3 ^ k : ℕ) : ℂ) *
          (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℂ) := by
      have : ∀ a ∈ Finset.range (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) =
          ∑ w ∈ ballotFinset 0 0 L,
            eReal ((a : ℝ) * (((zPreimage L w).val : ℝ) - (c : ℝ)) / ((3 ^ k : ℕ) : ℝ)) := fun a _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [← eReal_add]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      have hch : ∀ w ∈ ballotFinset 0 0 L,
          ∑ a ∈ Finset.range (3 ^ k),
            eReal ((a : ℝ) * (((zPreimage L w).val : ℝ) - (c : ℝ)) / ((3 ^ k : ℕ) : ℝ)) =
          if (zPreimage L w).val % 3 ^ k = c then ((3 ^ k : ℕ) : ℂ) else 0 :=
        fun w _ => char_orth_three_pow k c (zPreimage L w).val hc
      rw [Finset.sum_congr rfl hch, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit0 :
        ∑ a ∈ Finset.range (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) =
        ((ballotCount 0 0 L : ℝ) : ℂ) +
        ∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          (∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) := by
      have hrange : Finset.range (3 ^ k) = insert 0 (Finset.Ico (1 : ℕ) (3 ^ k)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ Finset.Ico (1 : ℕ) (3 ^ k) := by simp
      rw [hrange, Finset.sum_insert h0_not]
      simp [eReal_zero, ballotCount]
    have hdiv_c :
        (∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
          eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
          ((∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ))) / ((3 ^ k : ℕ) : ℂ) =
        (((((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) - (3 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) := by
      have h1 :
          ∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
            eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
            ((∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)) =
          (∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
            eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ)))) /
            ((ballotCount 0 0 L : ℝ) : ℂ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
      rw [h1]
      have h2 : ∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
            eReal (-((a : ℝ) * (c : ℝ) / ((3 ^ k : ℕ) : ℝ))) *
            (∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) =
          ((3 ^ k : ℕ) : ℂ) *
            (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 ^ k = c)).card : ℂ) -
          ((ballotCount 0 0 L : ℝ) : ℂ) := by linear_combination hsum_all - hsplit0
      rw [h2]; push_cast
      have h3k_ne : (3 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hbc_ne : ((ballotCount 0 0 L : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hcnt_pos.ne'
      rw [zpow_neg, zpow_natCast]; push_cast
      field_simp [h3k_ne, hbc_ne]
    rw [hdiv_c, Complex.ofReal_re]
  have hnorm_zero : Filter.Tendsto
      (fun L : ℕ =>
        (∑ a ∈ Finset.Ico (1 : ℕ) (3 ^ k),
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖) / ((3 ^ k : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum_t : ∀ S : Finset ℕ,
        (∀ a ∈ S, Filter.Tendsto
          (fun L : ℕ =>
            ‖(∑ w ∈ ballotFinset 0 0 L,
                eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
              ((ballotCount 0 0 L : ℝ) : ℂ)‖)
          Filter.atTop (nhds 0)) →
        Filter.Tendsto
          (fun L : ℕ =>
            ∑ a ∈ S,
              ‖(∑ w ∈ ballotFinset 0 0 L,
                  eReal ((a : ℝ) * ((zPreimage L w).val : ℝ) / ((3 ^ k : ℕ) : ℝ))) /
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
    have hs := hsum_t (Finset.Ico (1 : ℕ) (3 ^ k))
      (fun a ha => hchar_any a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2)
    simpa only [zero_div] using hs.div_const ((3 ^ k : ℕ) : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hnorm_zero
  rw [Real.norm_eq_abs, hid L]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [norm_mul, norm_eReal, one_mul]

/-- **Corollary 3B-3 (`0` Axioms):** Unconditional `1/3` asymptotic density of the unwrapped
residue `z_L(w) ≡ 2 (mod 3)` on the actual unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_unwrapped_mod3_density_one_third :
    Filter.Tendsto
      (fun L : ℕ =>
        (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % 3 = 2)).card : ℝ) /
          (ballotCount 0 0 L : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 3)) := by
  have h := unconditional_actual_ballot_three_adic_residue_equidist (k := 1) (c := 2) (by decide) (by decide)
  simpa [one_div] using h

end

end CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase

/- APAF Bioinformatics | UnconditionalCrossAdelicThreeAdelicEquidistBase.lean | Approved | 2026-12-20 -/
