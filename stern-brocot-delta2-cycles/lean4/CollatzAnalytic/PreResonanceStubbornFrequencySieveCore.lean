/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
import CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase

  /-!
  # Pre-Resonance `R / 3^W` Sieve, `DE-0121`, & High-Band `cellTV` Closure (`Track 52A` Part 2)

  Unconditional `5 * R / 3 ^ W` frequency sieve, `DE-0121` terminal-suffix refutation, and
  `HighBandExceptionalCellTVBudget` exponential `cellTV`/`w1Dist` closure (`≤ C_E · 3 ^ (a / 2)`
  resonant modes in `circDist ≥ 3 ^ (2 * a)`), vs macroscopic `d = 1` falsifier blowup.
  -/

namespace CollatzAnalytic.PreResonanceStubbornFrequencySieveCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy CollatzAnalytic.ValuationShellCore
  CollatzAnalytic.SwapGridConstantZCore CollatzAnalytic.Swap3DualValuationTrigBound
  CollatzAnalytic.LowPassFourierCore CollatzAnalytic.WassersteinIntervalCore
  CollatzAnalytic.PrependingCellTransportCore CollatzAnalytic.FejerShortIntervalCore
  CollatzAnalytic.FejerCellLowPassCore CollatzAnalytic.ThreeBlockSwapFourierCore
  CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.DeterministicCrossingCore
  CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
  CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
  CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
  CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore
  CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase

private instance instNeZeroTwoPowPRSF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. `srem` Window Injectivity & Linear `q`-Witness Extraction -/

private lemma abs_srem_eq_circDist (L : ℕ) (ξ : ZMod (2 ^ L)) : |srem L ξ| = (circDist L ξ : ℤ) := by
  have hlt : ξ.val < 2 ^ L := ZMod.val_lt ξ
  have hltZ : (ξ.val : ℤ) < (2 : ℤ) ^ L := by exact_mod_cast hlt
  unfold srem circDist; split_ifs with hle
  · rw [abs_of_nonneg (Int.natCast_nonneg _), min_eq_left (by omega)]
  · rw [abs_of_neg (by omega), min_eq_right (by omega), Nat.cast_sub hlt.le]; push_cast; ring

lemma srem_abs_eq_circDist_and_inj {L R : ℕ} (_hRL : 2 * R ≤ 2 ^ L) :
    (∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R →
      |srem L ξ| = (circDist L ξ : ℤ) ∧ srem L ξ ≠ 0 ∧ -(R : ℤ) < srem L ξ ∧ srem L ξ < (R : ℤ)) ∧
    Set.InjOn (fun ξ : ZMod (2 ^ L) => srem L ξ)
      (((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R) : Finset (ZMod (2 ^ L))) :
        Set (ZMod (2 ^ L))) := by
  refine ⟨fun ξ hξ hdist => ?_, fun _ _ _ _ heq => by
    simpa [srem_cast_zmod] using congrArg (fun z : ℤ => (z : ZMod (2 ^ L))) heq⟩
  have habs := abs_srem_eq_circDist L ξ
  have hcd_pos : 0 < circDist L ξ := by
    by_contra h0
    have hz : min ξ.val (2 ^ L - ξ.val) = 0 := by simpa [circDist] using (show circDist L ξ = 0 by omega)
    rcases min_cases ξ.val (2 ^ L - ξ.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact hξ (by rw [← ZMod.natCast_zmod_val ξ, hmin.symm.trans hz, Nat.cast_zero])
    · have := ξ.val_lt; omega
  have hnz : srem L ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at habs; omega
  have hbounds := abs_lt.mp (by rw [habs]; exact_mod_cast hdist : |srem L ξ| < (R : ℤ))
  exact ⟨habs, hnz, hbounds.1, hbounds.2⟩

lemma stubborn_srem_linear_q_witness {L r a W R : ℕ}
    (_hrL : 3 * r ≤ L) (hR_sub : R ≤ 2 ^ (L - 3 * r))
    {ξ : ZMod (2 ^ L)} (_hξ : ξ ≠ 0) (hdist : circDist L ξ < R)
    (hbox : 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hdvdW : (3 : ℤ) ^ W ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) :
    ∃ q : ℤ, |q| ≤ ((3 ^ (a + 1) / 160 + 1 : ℕ) : ℤ) ∧
      ((3 ^ (a + 1 + W) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (L - 3 * r) * q + srem L ξ := by
  let M := L - 3 * r
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  let s₀ := srem M (proj3Residue L ξ r a)
  have hinv_inv3 : f (inv3ZMod L) = inv3ZMod M := by
    have hz : f (3 : ZMod (2 ^ L)) = (3 : ZMod (2 ^ M)) := map_natCast f 3
    have h1 : (3 : ZMod (2 ^ M)) * f (inv3ZMod L) = 1 := calc
      _ = f (3 : ZMod (2 ^ L)) * f (inv3ZMod L) := by rw [hz]
      _ = f ((3 : ZMod (2 ^ L)) * inv3ZMod L) := (map_mul f _ _).symm
      _ = 1 := by rw [three_inv3_cancel L, map_one f]
    calc f (inv3ZMod L) = (inv3ZMod M * (3 : ZMod (2 ^ M))) * f (inv3ZMod L) := by
          rw [mul_comm (inv3ZMod M) 3, three_inv3_cancel M, one_mul]
      _ = inv3ZMod M * ((3 : ZMod (2 ^ M)) * f (inv3ZMod L)) := by ring
      _ = inv3ZMod M := by rw [h1, mul_one]
  have hf_proj : f (ξ * (inv3ZMod L) ^ (a + 1)) = ((s₀ : ℤ) : ZMod (2 ^ M)) := by dsimp [s₀]; rw [srem_cast_zmod]; rfl
  have hz_mod : (((3 : ℤ) ^ (a + 1) * s₀ - srem L ξ : ℤ) : ZMod (2 ^ M)) = 0 := by
    have hξ_eq : ((srem L ξ : ℤ) : ZMod (2 ^ M)) = f ξ := by
      calc _ = f ((srem L ξ : ℤ) : ZMod (2 ^ L)) := (map_intCast f _).symm
        _ = f ξ := by rw [srem_cast_zmod L ξ]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← hf_proj, hξ_eq, map_mul, map_pow, hinv_inv3]
    calc _ = f ξ * ((3 : ZMod (2 ^ M)) ^ (a + 1) * (inv3ZMod M) ^ (a + 1)) - f ξ := by ring
      _ = 0 := by rw [inv3_pow_cancel, mul_one, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp hz_mod with ⟨q, hq_eq⟩
  have hsrem_lt : |srem L ξ| < (2 : ℤ) ^ M := by rw [abs_srem_eq_circDist]; exact_mod_cast lt_of_lt_of_le hdist hR_sub
  have hq_id : (2 : ℤ) ^ M * q + srem L ξ = (3 : ℤ) ^ (a + 1) * s₀ := by push_cast at hq_eq; linarith
  have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
  have htri : (2 : ℤ) ^ M * |q| ≤ (3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ| := by
    have hqe : (2 : ℤ) ^ M * q = (3 : ℤ) ^ (a + 1) * s₀ - srem L ξ := by linarith
    calc _ = |(2 : ℤ) ^ M * q| := by rw [abs_mul, abs_of_pos h2M_pos]
      _ = |(3 : ℤ) ^ (a + 1) * s₀ - srem L ξ| := by rw [hqe]
      _ ≤ |(3 : ℤ) ^ (a + 1) * s₀| + |srem L ξ| := abs_sub _ _
      _ = (3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ| := by rw [abs_mul, abs_of_nonneg (by positivity)]
  have h160_lt : (2 : ℤ) ^ M * (160 * |q|) < (2 : ℤ) ^ M * ((3 : ℤ) ^ (a + 1) + 160) := by
    have hmul160 := mul_le_mul_of_nonneg_left htri (by norm_num : (0 : ℤ) ≤ 160)
    have hbox' := mul_le_mul_of_nonneg_left hbox (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a + 1))
    have hstep : (2 : ℤ) ^ M * (160 * |q|) ≤ (3 : ℤ) ^ (a + 1) * (2 : ℤ) ^ M + 160 * ((2 : ℤ) ^ M - 1) := by
      calc _ = 160 * ((2 : ℤ) ^ M * |q|) := by ring
        _ ≤ 160 * ((3 : ℤ) ^ (a + 1) * |s₀| + |srem L ξ|) := hmul160
        _ = (3 : ℤ) ^ (a + 1) * (160 * |s₀|) + 160 * |srem L ξ| := by ring
        _ ≤ _ := add_le_add hbox' (by linarith)
    linarith
  have hq_lt_band : 160 * |q| ≤ ((3 ^ (a + 1) : ℕ) : ℤ) + 159 := by
    have h0 := lt_of_mul_lt_mul_left h160_lt h2M_pos.le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (by omega : 160 * |q| ≤ (3 : ℤ) ^ (a + 1) + 159)
  have hq_le : |q| ≤ ((3 ^ (a + 1) / 160 + 1 : ℕ) : ℤ) := by
    have hrem := Nat.mod_lt (3 ^ (a + 1)) (by decide : 0 < 160)
    have hZ : (((3 ^ (a + 1) : ℕ) : ℤ)) = 160 * ((3 ^ (a + 1) / 160 : ℕ) : ℤ) + ((3 ^ (a + 1) % 160 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (3 ^ (a + 1)) 160).symm
    have hremZ : ((3 ^ (a + 1) % 160 : ℕ) : ℤ) ≤ 159 := by exact_mod_cast (by omega : 3 ^ (a + 1) % 160 ≤ 159)
    have hq_cast : (((3 ^ (a + 1) / 160 + 1 : ℕ) : ℤ)) = ((3 ^ (a + 1) / 160 : ℕ) : ℤ) + 1 := by push_cast; rfl
    omega
  refine ⟨q, hq_le, ?_⟩
  dsimp [s₀] at hq_id; rw [hq_id]; rcases hdvdW with ⟨m, hm⟩
  exact ⟨m, by push_cast [pow_add]; rw [hm]; ring⟩

/-! ## 2. Unconditional `C₀ * R / 3 ^ W` Pigeonhole Sieve Bound -/

lemma int_Ioo_mod_card_le {R N : ℕ} (_hR : 1 ≤ R) (hN : 1 ≤ N) (c : ℤ) :
    ((Finset.Ioo (-(R : ℤ)) (R : ℤ)).filter (fun z => (N : ℤ) ∣ c + z)).card ≤ (2 * R) / N + 1 := by
  let S := (Finset.Ioo (-(R : ℤ)) (R : ℤ)).filter (fun z => (N : ℤ) ∣ c + z)
  by_cases hS0 : S.card = 0
  · rw [hS0]; exact Nat.zero_le _
  · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    let f := S.orderEmbOfFin (rfl : S.card = S.card)
    have hstep : ∀ i : ℕ, (hi : i < S.card) → (i : ℤ) * (N : ℤ) + f ⟨0, hS1⟩ ≤ f ⟨i, hi⟩ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ j ih =>
          intro hj; have hj_lt : j < S.card := by omega
          have hlt : f ⟨j, hj_lt⟩ < f ⟨j + 1, hj⟩ := f.strictMono (by simp [Fin.lt_def])
          have hdvd1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨j, hj_lt⟩)).2
          have hdvd2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨j + 1, hj⟩)).2
          have hsub_eq : f ⟨j + 1, hj⟩ - f ⟨j, hj_lt⟩ = (c + f ⟨j + 1, hj⟩) - (c + f ⟨j, hj_lt⟩) := by ring
          rcases (by rw [hsub_eq]; exact dvd_sub hdvd2 hdvd1 : (N : ℤ) ∣ f ⟨j + 1, hj⟩ - f ⟨j, hj_lt⟩) with ⟨m, hm⟩
          have hm_pos : 1 ≤ m := by
            by_contra hm0; have := mul_le_mul_of_nonneg_left (by omega : m ≤ 0) (by positivity : (0 : ℤ) ≤ N); omega
          have hN_ge : (N : ℤ) ≤ f ⟨j + 1, hj⟩ - f ⟨j, hj_lt⟩ := by
            have := mul_le_mul_of_nonneg_left hm_pos (by positivity : (0 : ℤ) ≤ N); linarith
          have ihj := ih hj_lt; push_cast; linarith
    have hlast := hstep (S.card - 1) (by omega)
    have hmin_mem := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨0, hS1⟩)).1
    have hmax_mem := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨S.card - 1, by omega⟩)).1
    have hprod_lt : ((S.card - 1 : ℕ) : ℤ) * (N : ℤ) < 2 * (R : ℤ) := by
      have hcast : ((S.card - 1 : ℕ) : ℤ) = (S.card : ℤ) - 1 := by omega
      linarith
    have hdiv : S.card - 1 ≤ (2 * R) / N := (Nat.le_div_iff_mul_le hN).mpr (by exact_mod_cast hprod_lt |>.le)
    change S.card ≤ (2 * R) / N + 1; omega

theorem pre_resonance_stubborn_freq_card_le {L r a W R : ℕ}
    (hrL : 3 * r ≤ L) (hR : 1 ≤ R) (hRL : 2 * R ≤ 2 ^ L) (hR_sub : R ≤ 2 ^ (L - 3 * r)) :
    let Q_max := 3 ^ (a + 1) / 160 + 1
    ((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ =>
      circDist L ξ < R ∧
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) ∧
      (3 : ℤ) ^ W ∣ srem (L - 3 * r) (proj3Residue L ξ r a))).card ≤
      (2 * Q_max + 1) * ((2 * R) / 3 ^ (a + 1 + W) + 1) := by
  intro Q_max
  let S_res := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ =>
    circDist L ξ < R ∧ 160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) ∧
    (3 : ℤ) ^ W ∣ srem (L - 3 * r) (proj3Residue L ξ r a))
  have hinj_res : Set.InjOn (fun ξ : ZMod (2 ^ L) => srem L ξ) (S_res : Set (ZMod (2 ^ L))) :=
    (srem_abs_eq_circDist_and_inj hRL).2.mono fun ξ hξ => by
      rw [Finset.mem_coe, Finset.mem_filter] at hξ ⊢; exact ⟨hξ.1, hξ.2.1⟩
  let N := 3 ^ (a + 1 + W)
  let T_int : Finset ℤ := (Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ)).biUnion fun q =>
    (Finset.Ioo (-(R : ℤ)) (R : ℤ)).filter (fun z => (N : ℤ) ∣ (2 : ℤ) ^ (L - 3 * r) * q + z)
  have hmaps : S_res.image (fun ξ => srem L ξ) ⊆ T_int := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨ξ, hξ, rfl⟩
    have hm := Finset.mem_filter.mp hξ; have hne := (Finset.mem_erase.mp hm.1).1
    have hbounds := (srem_abs_eq_circDist_and_inj hRL).1 ξ hne hm.2.1
    obtain ⟨q, hq_le, hdvd⟩ := stubborn_srem_linear_q_witness hrL hR_sub hne hm.2.1 hm.2.2.1 hm.2.2.2
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr (abs_le.mp hq_le),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hbounds.2.2.1, hbounds.2.2.2⟩, hdvd⟩⟩
  have hq_card : (Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ)).card = 2 * Q_max + 1 := by rw [Int.card_Icc]; omega
  calc S_res.card = (S_res.image (fun ξ => srem L ξ)).card := (Finset.card_image_of_injOn hinj_res).symm
    _ ≤ T_int.card := Finset.card_le_card hmaps
    _ ≤ ∑ q ∈ Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ),
          ((Finset.Ioo (-(R : ℤ)) (R : ℤ)).filter (fun z => (N : ℤ) ∣ (2 : ℤ) ^ (L - 3 * r) * q + z)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ), ((2 * R) / N + 1) :=
        Finset.sum_le_sum fun q _ => int_Ioo_mod_card_le hR (pow_pos (by decide : 0 < 3) _) ((2 : ℤ) ^ (L - 3 * r) * q)
    _ = (Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ)).card * ((2 * R) / N + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * Q_max + 1) * ((2 * R) / N + 1) := by rw [hq_card]

theorem pre_resonance_stubborn_freq_le_const_div_three_pow {L r a W R : ℕ}
    (hrL : 3 * r ≤ L) (hR : 1 ≤ R) (hRL : 2 * R ≤ 2 ^ L) (hR_sub : R ≤ 2 ^ (L - 3 * r))
    (hpre : 3 ^ (a + 1 + W) ≤ 2 * R) :
    (((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ =>
      circDist L ξ < R ∧
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) ∧
      (3 : ℤ) ^ W ∣ srem (L - 3 * r) (proj3Residue L ξ r a))).card : ℝ) ≤
      5 * (R : ℝ) / (3 : ℝ) ^ W := by
  have hnat := pre_resonance_stubborn_freq_card_le hrL hR hRL hR_sub (a := a) (W := W); dsimp only at hnat
  set Q_max := 3 ^ (a + 1) / 160 + 1
  have hQ_ub : (2 * Q_max + 1 : ℝ) ≤ (81 / 80 : ℝ) * (3 ^ (a + 1) : ℝ) := by
    have h1R : (160 : ℝ) * ((3 ^ (a + 1) / 160 : ℕ) : ℝ) ≤ (3 ^ (a + 1) : ℝ) := by
      exact_mod_cast (by have := Nat.div_mul_le_self (3 ^ (a + 1)) 160; omega : 160 * (3 ^ (a + 1) / 160) ≤ 3 ^ (a + 1))
    have h3R : (3 : ℝ) ≤ (3 ^ (a + 1) : ℝ) := by
      exact_mod_cast (le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)) : 3 ≤ 3 ^ (a + 1))
    have hQ_eq : (2 * Q_max + 1 : ℝ) = 2 * ((3 ^ (a + 1) / 160 : ℕ) : ℝ) + 3 := by dsimp [Q_max]; push_cast; ring
    linarith
  have hR_ub : (((2 * R) / 3 ^ (a + 1 + W) + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) / (3 ^ (a + 1 + W) : ℝ) := by
    have h1 : 1 ≤ (2 * R) / 3 ^ (a + 1 + W) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h3 : (((2 * R) / 3 ^ (a + 1 + W) : ℕ) : ℝ) ≤ 2 * (R : ℝ) / (3 ^ (a + 1 + W) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (2 * R) (3 ^ (a + 1 + W)) :
        ((2 * R) / 3 ^ (a + 1 + W)) * 3 ^ (a + 1 + W) ≤ 2 * R)
    have h2R : (((2 * R) / 3 ^ (a + 1 + W) + 1 : ℕ) : ℝ) ≤ 2 * (((2 * R) / 3 ^ (a + 1 + W) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (2 * R) / 3 ^ (a + 1 + W) + 1 ≤ 2 * ((2 * R) / 3 ^ (a + 1 + W)))
    have h4 : 2 * (2 * (R : ℝ) / (3 ^ (a + 1 + W) : ℝ)) = 4 * (R : ℝ) / (3 ^ (a + 1 + W) : ℝ) := by ring
    linarith
  have h3_split : (3 ^ (a + 1 + W) : ℝ) = (3 ^ (a + 1) : ℝ) * (3 : ℝ) ^ W := by norm_cast; rw [pow_add]
  calc (_ : ℝ) ≤ (2 * Q_max + 1 : ℝ) * (((2 * R) / 3 ^ (a + 1 + W) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((81 / 80 : ℝ) * (3 ^ (a + 1) : ℝ)) * (4 * (R : ℝ) / (3 ^ (a + 1 + W) : ℝ)) :=
        mul_le_mul hQ_ub hR_ub (by positivity) (by positivity)
    _ = (81 / 20 : ℝ) * (R : ℝ) / (3 : ℝ) ^ W := by
        rw [h3_split]; field_simp [(by positivity : (3 ^ (a + 1) : ℝ) ≠ 0), (by positivity : (3 : ℝ) ^ W ≠ 0)]; ring
    _ ≤ 5 * (R : ℝ) / (3 : ℝ) ^ W := div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]) (by positivity)

theorem pre_resonance_isStubbornState_freq_le {L r a R : ℕ}
    (hrL : 3 * r ≤ L) (hR : 1 ≤ R) (hRL : 2 * R ≤ 2 ^ L) (hR_sub : R ≤ 2 ^ (L - 3 * r))
    (hpre : 3 ^ (a + 5) ≤ 2 * R) :
    (((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ =>
      circDist L ξ < R ∧ IsStubbornState L ξ r a)).card : ℝ) ≤ 5 * (R : ℝ) / (3 : ℝ) ^ 4 := by
  have hsub : ((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R ∧ IsStubbornState L ξ r a)).card ≤
      ((Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R ∧
        160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) ∧
        (3 : ℤ) ^ 4 ∣ srem (L - 3 * r) (proj3Residue L ξ r a))).card :=
    Finset.card_le_card fun ξ hξ => by
      rw [Finset.mem_filter] at hξ ⊢; rcases hξ with ⟨h1, h2, hst⟩
      exact ⟨h1, h2, hst.2.1, by simpa only [show (3 : ℤ) ^ 4 = 81 by norm_num] using hst.2.2.1⟩
  have hpre' : 3 ^ (a + 1 + 4) ≤ 2 * R := by simpa only [show a + 1 + 4 = a + 5 by omega] using hpre
  exact (by exact_mod_cast hsub : (_ : ℝ) ≤ _).trans
    (pre_resonance_stubborn_freq_le_const_div_three_pow hrL hR hRL hR_sub hpre')

/-! ## 3. `DE-0121`: Terminal-Suffix `2 ^ M_r < R` Zero-Sum Frequency Clustering Foil -/

theorem de0121_terminal_suffix_zero_sum_clustering {N R Q_max : ℕ}
    (hR : 2 ≤ R) (hQ : (R - 1) / 2 ≤ Q_max) :
    2 * ((R - 1) / 2) ≤
      (((Finset.Ioo (-(R : ℤ)) (R : ℤ)).erase 0).filter (fun ξ_z =>
        ∃ q ∈ Finset.Icc (-(Q_max : ℤ)) (Q_max : ℤ), (N : ℤ) ∣ (2 : ℤ) ^ 1 * q + ξ_z)).card ∧
    98 ≤ (((Finset.Ioo (-(100 : ℤ)) (100 : ℤ)).erase 0).filter (fun ξ_z =>
        ∃ q ∈ Finset.Icc (-((3 ^ 9 / 160 + 1 : ℕ) : ℤ)) ((3 ^ 9 / 160 + 1 : ℕ) : ℤ),
          ((3 ^ 11 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1 * q + ξ_z)).card := by
  have hgen : ∀ (N_z : ℤ) (R' Q' : ℕ), 2 ≤ R' → (R' - 1) / 2 ≤ Q' →
      2 * ((R' - 1) / 2) ≤
        (((Finset.Ioo (-(R' : ℤ)) (R' : ℤ)).erase 0).filter (fun ξ_z =>
          ∃ q ∈ Finset.Icc (-(Q' : ℤ)) (Q' : ℤ), N_z ∣ (2 : ℤ) ^ 1 * q + ξ_z)).card := by
    intro N_z R' Q' _hR' hQ'; set K := (R' - 1) / 2; set idx : Finset ℤ := ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0)
    have hK_card : idx.card = 2 * K := by rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]; omega
    have hinj : Set.InjOn (fun m : ℤ => 2 * m) (idx : Set ℤ) := fun _ _ _ _ h => by dsimp at h; omega
    have hsub : idx.image (fun m => 2 * m) ⊆
        ((Finset.Ioo (-(R' : ℤ)) (R' : ℤ)).erase 0).filter (fun ξ_z =>
          ∃ q ∈ Finset.Icc (-(Q' : ℤ)) (Q' : ℤ), N_z ∣ (2 : ℤ) ^ 1 * q + ξ_z) := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      have hm_er := Finset.mem_erase.mp hm; have hm_icc := Finset.mem_Icc.mp hm_er.2
      have h2K_lt : 2 * (K : ℤ) < (R' : ℤ) := by
        have := Nat.div_mul_le_self (R' - 1) 2; exact_mod_cast (by omega : 2 * ((R' - 1) / 2) < R')
      have hKQ' : (K : ℤ) ≤ (Q' : ℤ) := by exact_mod_cast hQ'
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩,
        -m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨0, by ring⟩⟩
    calc 2 * K = idx.card := hK_card.symm
      _ = (idx.image (fun m => 2 * m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  refine ⟨hgen (N : ℤ) R Q_max hR hQ, ?_⟩
  have h124 : 3 ^ 9 / 160 + 1 = 124 := by norm_num
  rw [h124]
  have h100 := hgen (((3 ^ 11 : ℕ) : ℤ)) 100 124 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at h100 ⊢; exact le_trans (by omega : 98 ≤ 2 * ((100 - 1) / 2)) h100
/-! ## 4. `smoothBox` High-Band `cellTV` Closure & Macroscopic `d = 1` Boundary -/
private lemma ceil_div_bounds {N q : ℕ} (hq : 0 < q) : N ≤ q * ((N + q - 1) / q) ∧ q * ((N + q - 1) / q) ≤ N + q - 1 := by
  have hdm := (Nat.div_add_mod (N + q - 1) q).symm; have hrm := Nat.mod_lt (N + q - 1) hq; omega

theorem cellTV_high_band_split_le {a L H R : ℕ}
    (_ha : 1 ≤ a) (hH1 : 1 ≤ H) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L)
    (w : ZMod (2 ^ L) → ℝ) (hw : IsProbWeight L w)
    (E : Finset (ZMod (2 ^ L))) (ε D_E : ℝ) (hε_nn : 0 ≤ ε) (hDE_pos : 0 < D_E)
    (hE_dist : ∀ ξ ∈ E, D_E ≤ (circDist L ξ : ℝ))
    (hlow : ∀ ξ : ZMod (2 ^ L), ξ ∉ E → ξ ≠ 0 → circDist L ξ < R → ‖dftZMod L w ξ‖ ≤ ε) :
    cellTV a L w ≤
      ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) +
          (E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
      (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε := by
  let q := 3 ^ a; let n2 := 2 ^ L
  have hq : 0 < q := pow_pos (by decide : 0 < 3) a; have hn2 : 0 < n2 := pow_pos (by decide : 0 < 2) L
  have hper_r : ∀ r ∈ Finset.range q, |cellMass a L w r - 1 / (q : ℝ)| ≤
      1 / (n2 : ℝ) + (2 * (H : ℝ) / (n2 : ℝ) + (E.card : ℝ) * ((n2 : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) +
        (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) +
      2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε := by
    intro r hr; have hrq := Finset.mem_range.mp hr
    let lo := (r * n2 + q - 1) / q; let hi := ((r + 1) * n2 + q - 1) / q; let Q := hi - lo
    have hlo_b : r * n2 ≤ q * lo ∧ q * lo ≤ r * n2 + q - 1 := ceil_div_bounds hq
    have hhi_b : (r + 1) * n2 ≤ q * hi ∧ q * hi ≤ (r + 1) * n2 + q - 1 := ceil_div_bounds hq
    have hlo_le_hi : lo ≤ hi := Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hhi_le_n2 : hi ≤ n2 := by
      have hnum : (r + 1) * n2 + q - 1 ≤ q * n2 + (q - 1) := by
        have hmul : (r + 1) * n2 ≤ q * n2 := Nat.mul_le_mul_right n2 (by omega : r + 1 ≤ q)
        omega
      have hlt_q : q * n2 + (q - 1) < (n2 + 1) * q := calc
        q * n2 + (q - 1) < q * n2 + q := by omega
        _ = (n2 + 1) * q := by ring
      have hdiv_ub : (q * n2 + (q - 1)) / q = n2 := Nat.div_eq_of_lt_le (by nlinarith) hlt_q
      exact (Nat.div_le_div_right hnum).trans_eq hdiv_ub
    have hqQ_eq : q * Q + q * lo = q * hi := by dsimp [Q]; zify [hlo_le_hi]; ring
    have hr1_eq : (r + 1) * n2 = r * n2 + n2 := by ring
    have hQ_ub : Q ≤ (n2 + q - 1) / q := by
      have hlo1 := hlo_b.1; have hhi2 := hhi_b.2; rw [hr1_eq] at hhi2
      have hqQ : q * Q ≤ n2 + q - 1 := by omega
      have hbd1 := (ceil_div_bounds hq (N := n2)).1
      by_contra hbad
      have h2 := Nat.mul_le_mul_left q (by omega : (n2 + q - 1) / q + 1 ≤ Q)
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hQH_le : Q + H ≤ n2 := by change hi - lo + H ≤ 2 ^ L; have : H + (n2 + q - 1) / q + 1 ≤ n2 := hHL; omega
    have hQ_card_diff : |((Q : ℝ) / (n2 : ℝ)) - 1 / (q : ℝ)| ≤ 1 / (n2 : ℝ) := by
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hn2R : (0 : ℝ) < n2 := Nat.cast_pos.mpr hn2
      have hqQ_lo : (n2 : ℝ) - (q : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by exact_mod_cast (by omega : (n2 : ℤ) - q ≤ q * Q)
      have hqQ_hi : (q : ℝ) * (Q : ℝ) ≤ (n2 : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : (q : ℤ) * Q ≤ n2 + q)
      have hnum : |(Q : ℝ) * (q : ℝ) - (n2 : ℝ)| ≤ (q : ℝ) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc _ = |(Q : ℝ) * (q : ℝ) - (n2 : ℝ)| / ((n2 : ℝ) * (q : ℝ)) := by
            rw [div_sub_div _ _ hn2R.ne' hqR.ne', abs_div, abs_of_pos (mul_pos hn2R hqR)]; congr 1; ring
        _ ≤ (q : ℝ) / ((n2 : ℝ) * (q : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / (n2 : ℝ) := by field_simp [hqR.ne', hn2R.ne']
    have hcell_eq : cellMass a L w r =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), w x := by
      unfold cellMass; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold realCell
      constructor
      · intro hrx; change q * x.val / n2 = r at hrx
        have hdiv := (Nat.div_add_mod (q * x.val) n2).symm; have hmod := Nat.mod_lt (q * x.val) hn2
        rw [hrx, mul_comm n2 r] at hdiv; constructor <;> by_contra hbad
        · have := Nat.mul_le_mul_left q (by omega : x.val + 1 ≤ lo); rw [Nat.mul_add, Nat.mul_one] at this; omega
        · have := le_trans hhi_b.1 (Nat.mul_le_mul_left q (by omega : hi ≤ x.val)); omega
      · intro hx; have h1 := le_trans hlo_b.1 (Nat.mul_le_mul_left q hx.1)
        have h2 : q * x.val < (r + 1) * n2 := by have := Nat.mul_le_mul_left q hx.2; rw [Nat.mul_add_one] at this; omega
        exact Nat.div_eq_of_lt_le h1 h2
    let shPlus : ZMod (2 ^ L) := (lo : ZMod (2 ^ L)) - (H : ZMod (2 ^ L))
    have hupper_dom : cellMass a L w r ≤ ∑ x : ZMod (2 ^ L), smoothBox L (Q + H) H (x - shPlus) * w x := by
      rw [hcell_eq]
      calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi),
              smoothBox L (Q + H) H (x - shPlus) * w x := Finset.sum_le_sum fun x hx => by
            have hmem := (Finset.mem_filter.mp hx).2
            have hdiff_eq : x - shPlus = (((x.val - lo + H : ℕ) : ZMod (2 ^ L))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val x]
              dsimp [shPlus]; rw [show (x.val - lo + H : ℕ) = x.val + H - lo by omega, Nat.cast_sub (by omega), Nat.cast_add]; ring
            have hval_eq : (x - shPlus).val = x.val - lo + H := by rw [hdiff_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rw [smoothBox_eq_one_on_interior hH1 (by omega) (x - shPlus) (by omega) (by omega), one_mul]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (smoothBox_nonneg _ _ _ _) (hw.1 x)
    have hn2_eqR : (n2 : ℝ) = (2 : ℝ) ^ L := by dsimp [n2]; push_cast; rfl
    have hupper_bnd := (abs_le.mp (split_shift_smoothBox_sub_le hH1 hQH_le (by omega) hR hRL w hw E ε D_E hε_nn hDE_pos hE_dist hlow shPlus)).2
    have hcell_ub : cellMass a L w r - (Q : ℝ) / (n2 : ℝ) ≤
        (H : ℝ) / (n2 : ℝ) + (2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε +
          (E.card : ℝ) * ((n2 : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) := by
      rw [← hn2_eqR] at hupper_bnd; change _ - ((Q + H : ℕ) : ℝ) / (n2 : ℝ) ≤ _ at hupper_bnd
      rw [show ((Q + H : ℕ) : ℝ) = (Q : ℝ) + (H : ℝ) by push_cast; ring] at hupper_bnd
      linarith [hupper_dom, hupper_bnd, show ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) - (Q : ℝ) / (n2 : ℝ) = (H : ℝ) / (n2 : ℝ) by ring]
    have hcell_lb : -((H : ℝ) / (n2 : ℝ) + (2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε +
          (E.card : ℝ) * ((n2 : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ)))) ≤
        cellMass a L w r - (Q : ℝ) / (n2 : ℝ) := by
      rcases le_or_gt Q H with hQH | hHQ
      · have hcm_nn : 0 ≤ cellMass a L w r := Finset.sum_nonneg fun x _ => hw.1 x
        have hQR_le : (Q : ℝ) / (n2 : ℝ) ≤ (H : ℝ) / (n2 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hQH) (Nat.cast_nonneg _)
        have : 0 ≤ 2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε +
            (E.card : ℝ) * ((n2 : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ)) := by positivity
        linarith
      · let shMinus : ZMod (2 ^ L) := (lo : ZMod (2 ^ L))
        have hlower_dom : ∑ x : ZMod (2 ^ L), smoothBox L (Q - H) H (x - shMinus) * w x ≤ cellMass a L w r := by
          rw [hcell_eq]
          calc _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi),
                  smoothBox L (Q - H) H (x - shMinus) * w x := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxnot => ?_).symm
                have hnot : ¬ (lo ≤ x.val ∧ x.val < hi) := fun h => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hz_ge : Q ≤ (x - shMinus).val := by
                  have hshv : shMinus.val = lo := by dsimp [shMinus]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                  rcases lt_or_ge x.val lo with hlt | hge
                  · have hadd : ((x - shMinus) + shMinus).val = x.val := by rw [sub_add_cancel]
                    rw [ZMod.val_add, hshv] at hadd; have hlt2 := (x - shMinus).val_lt
                    by_cases hsum : (x - shMinus).val + lo < 2 ^ L
                    · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
                    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
                  · have hpos : (x - shMinus).val = x.val - lo := by
                      have h1 := @ZMod.val_sub (2 ^ L) _ x shMinus (by rw [hshv]; exact hge); rwa [hshv] at h1
                    omega
                rw [smoothBox_eq_zero_of_ge hHQ.le (x - shMinus) hz_ge, zero_mul]
            _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => lo ≤ x.val ∧ x.val < hi), 1 * w x :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (smoothBox_le_one hH1 (by omega) _) (hw.1 x)
            _ = _ := by simp only [one_mul]
        have h1 := (abs_le.mp (split_shift_smoothBox_sub_le hH1 (by omega : Q - H ≤ 2 ^ L) (by omega) hR hRL w hw E ε D_E hε_nn hDE_pos hE_dist hlow shMinus)).1
        rw [← hn2_eqR] at h1; change _ ≤ _ - ((Q - H : ℕ) : ℝ) / (n2 : ℝ) at h1
        rw [Nat.cast_sub hHQ.le] at h1
        have hterm_le : 2 * ((Q : ℝ) - (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε ≤ 2 * ((Q : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg R)) hε_nn
        linarith [hlower_dom, h1, hterm_le, show ((Q : ℝ) - (H : ℝ)) / (n2 : ℝ) - (Q : ℝ) / (n2 : ℝ) = -((H : ℝ) / (n2 : ℝ)) by ring]
    have htri := abs_sub_le (cellMass a L w r) ((Q : ℝ) / (n2 : ℝ)) (1 / (q : ℝ))
    have h1_le : (H : ℝ) / (n2 : ℝ) ≤ 2 * (H : ℝ) / (n2 : ℝ) := by rw [mul_div_assoc]; linarith [show 0 ≤ (H : ℝ) / (n2 : ℝ) by positivity]
    linarith [htri, abs_le.mpr ⟨hcell_lb, hcell_ub⟩, hQ_card_diff, h1_le]
  have hsum_Q : (∑ r ∈ Finset.range q, ((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ)) = (n2 : ℝ) := by
    have hsplit : ∀ r ∈ Finset.range q, ((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) =
        ((((r + 1) * n2 + q - 1) / q : ℕ) : ℝ) - (((r * n2 + q - 1) / q : ℕ) : ℝ) := fun r _ =>
      Nat.cast_sub (Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_range_sub (fun r => (((r * n2 + q - 1) / q : ℕ) : ℝ))]
    have h0 : (0 * n2 + q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    have hq_end_lt : q * n2 + q - 1 < (n2 + 1) * q := calc
      q * n2 + q - 1 < q * n2 + q := by omega
      _ = (n2 + 1) * q := by ring
    have hq_end : (q * n2 + q - 1) / q = n2 := Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) hq_end_lt
    rw [h0, hq_end, Nat.cast_zero, sub_zero]
  have hn2_eqR : (n2 : ℝ) = (2 : ℝ) ^ L := by dsimp [n2]; push_cast; rfl
  have hq_eqR : (q : ℝ) = (3 : ℝ) ^ a := by dsimp [q]; push_cast; rfl
  unfold cellTV; rw [← hq_eqR]
  calc (1 / 2 : ℝ) * ∑ r ∈ Finset.range q, |cellMass a L w r - 1 / (q : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range q, _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by norm_num)
    _ = ((q : ℝ) / 2) * (2 * (H : ℝ) / (n2 : ℝ) + 1 / (n2 : ℝ) +
          (E.card : ℝ) * ((n2 : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) + (n2 : ℝ) / ((H : ℝ) * (R : ℝ))) +
          ((n2 : ℝ) + (q : ℝ) * (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hfac : ∀ r ∈ Finset.range q, 2 * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) / (n2 : ℝ) * (R : ℝ) * ε =
            (2 * (R : ℝ) * ε / (n2 : ℝ)) * (((((r + 1) * n2 + q - 1) / q - (r * n2 + q - 1) / q : ℕ) : ℝ) + (H : ℝ)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_Q, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
        rw [← hn2_eqR]; have hn2_ne : (n2 : ℝ) ≠ 0 := by positivity
        rw [show ((n2 : ℝ) + (q : ℝ) * (H : ℝ)) / (n2 : ℝ) = 1 + (q : ℝ) * (H : ℝ) / (n2 : ℝ) by field_simp [hn2_ne]]
        have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 1 + (q : ℝ) * (H : ℝ) / (n2 : ℝ) ≤
            1 + (q : ℝ) * ((H : ℝ) + 1) / (n2 : ℝ) by
          linarith [div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity] : (q : ℝ) * (H : ℝ) ≤ (q : ℝ) * ((H : ℝ) + 1)) (by positivity : (0 : ℝ) ≤ (n2 : ℝ))]) (Nat.cast_nonneg R)) hε_nn
        linarith

/-- Weakened Fejér `cellTV` high-band budget permitting `≤ C_E · 3^(a / 2)` resonant modes
inside `3 ^ (2 * a) ≤ circDist L ξ < 2 ^ (L / (4 * K_band))`. -/
def HighBandExceptionalCellTVBudget (η C_E C_nr : ℝ) (K_band : ℕ) : Prop :=
  0 < η ∧ η ≤ 1 ∧ 0 < C_E ∧ 0 < C_nr ∧ 1 ≤ K_band ∧
  ∀ L a : ℕ, 64 * K_band ≤ L → 1 ≤ a → 32 * K_band * a ≤ L →
    ∃ E : Finset (ZMod (2 ^ L)),
      (E.card : ℝ) ≤ C_E * (3 : ℝ) ^ ((a : ℝ) / 2) ∧
      (∀ ξ ∈ E, 3 ^ (2 * a) ≤ circDist L ξ) ∧
      ∀ ξ : ZMod (2 ^ L), ξ ∉ E → ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K_band)) →
        swap3Avg L ξ ≤ C_nr * (2 : ℝ) ^ (-η * (L : ℝ))

theorem macroscopic_free_implies_high_band_exceptional_budget {η C_nr : ℝ} {K_band : ℕ}
    (hbud : ExceptionalMacroFreeFreqBudget η C_nr K_band) :
    HighBandExceptionalCellTVBudget η 1 C_nr K_band := by
  rcases hbud with ⟨hη0, hη1, hCnr, hKb, havg⟩
  refine ⟨hη0, hη1, zero_lt_one, hCnr, hKb, fun L a hL _ _ =>
    ⟨∅, by simp; positivity, fun _ h => absurd h (Finset.notMem_empty _),
      fun ξ _ hne hdist => havg L hL ξ hne hdist⟩⟩

private lemma high_band_tail_bound_helper {C_E C_nr : ℝ} (hCE_pos : 0 < C_E) (hCnr_pos : 0 < C_nr)
    (K_eff L a eR H : ℕ) (hKeff : 1 ≤ K_eff) (hL : 64 * K_eff ≤ L)
    (ha_def : a = L / (32 * K_eff)) (heR_def : eR = L / (4 * K_eff)) (hH_def : H = 2 ^ L / 3 ^ (2 * a))
    (E : Finset (ZMod (2 ^ L))) (hE_card : (E.card : ℝ) ≤ C_E * (3 : ℝ) ^ ((a : ℝ) / 2))
    (hE_dist : ∀ ξ ∈ E, 3 ^ (2 * a) ≤ circDist L ξ)
    (hlow_eps : ∀ ξ : ZMod (2 ^ L), ξ ∉ E → ξ ≠ 0 → circDist L ξ < 2 ^ eR →
      ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ))) :
    let γ_tv : ℝ := 1 / (64 * (K_eff : ℝ))
    2 / (3 ^ a : ℝ) + cellTV a L (ballotProbH 1 1 L) + (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤
      (10 + 4 * C_nr + C_E / 2) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
  intro γ_tv
  have ha2 : 2 ≤ a := by rw [ha_def]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have heR16 : 16 ≤ eR := by rw [heR_def]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hR2 : 2 ≤ 2 ^ eR := le_trans (by decide : 2 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) heR16)
  have hRL : 2 ^ eR ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by rw [heR_def]; exact Nat.div_le_self _ _)
  have h2a_div : 2 * a ≤ L / (16 * K_eff) := (Nat.le_div_iff_mul_le (by omega)).mpr
    (calc 2 * a * (16 * K_eff) = a * (32 * K_eff) := by ring
      _ ≤ L := by rw [ha_def]; exact Nat.div_mul_le_self _ _)
  have h3a_le_L16 : 3 ^ a ≤ 2 ^ (L / (16 * K_eff)) :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) a).trans
      (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) h2a_div)
  have h3_2a_le_2L : 3 ^ (2 * a) ≤ 2 ^ L := by
    have h4a_le_L : 4 * a ≤ L := by
      have hdm := Nat.div_mul_le_self L (32 * K_eff)
      rw [ha_def]; nlinarith
    calc 3 ^ (2 * a) = (3 ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ (2 * a)) ^ 2 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) a).trans_eq
          (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul])) 2
      _ = 2 ^ (4 * a) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h4a_le_L
  have hH1 : 1 ≤ H := by rw [hH_def]; exact Nat.div_pos h3_2a_le_2L (by positivity)
  have hH_mul : H * 3 ^ (2 * a) ≤ 2 ^ L := by rw [hH_def]; exact Nat.div_mul_le_self _ _
  have h2L_lt_H : 2 ^ L < (H + 1) * 3 ^ (2 * a) := by
    have hdm := Nat.div_add_mod (2 ^ L) (3 ^ (2 * a)); have hrm := Nat.mod_lt (2 ^ L) (by positivity : 0 < 3 ^ (2 * a))
    rw [hH_def]; nlinarith
  have hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by
    have h3a9 : 9 ≤ 3 ^ a := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
    have h3_2a_81 : 81 ≤ 3 ^ (2 * a) := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    have hH_bd : H ≤ 2 ^ L / 81 := by rw [hH_def]; exact Nat.div_le_div_left h3_2a_81 (by decide)
    have hdiv3 := le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a) (by positivity)) (Nat.add_le_add_right (Nat.div_le_div_left h3a9 (by decide)) 1)
    have h2L36 : 36 ≤ 2 ^ L := le_trans (by decide : 36 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hcell := cellTV_high_band_split_le (by omega : 1 ≤ a) hH1 hR2 hRL hHL
    (ballotProbH 1 1 L) (ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L))
    E (C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ))) ((3 ^ (2 * a) : ℕ) : ℝ)
    (by positivity) (by positivity) (fun ξ hξ => by exact_mod_cast hE_dist ξ hξ) hlow_eps
  let r : ℝ := (L : ℝ) / (K_eff : ℝ)
  have hr64 : 64 ≤ r := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hL
  have hr_le_L : r ≤ (L : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hKeff)
  have hγ_r : γ_tv * (L : ℝ) = r / 64 := by dsimp [γ_tv, r]; ring
  have hdiv_ub_r : ∀ d : ℕ, 0 < d → ((L / (d * K_eff) : ℕ) : ℝ) ≤ r / d := fun d _ => by
    have h1 : ((L / (d * K_eff) : ℕ) : ℝ) ≤ (L : ℝ) / ((d * K_eff : ℕ) : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self L (d * K_eff))
    have h2 : (L : ℝ) / ((d * K_eff : ℕ) : ℝ) = r / (d : ℝ) := by push_cast; dsimp [r]; ring
    linarith
  have hdiv_lb_r : ∀ d : ℕ, 0 < d → r / d - 1 ≤ ((L / (d * K_eff) : ℕ) : ℝ) := fun d _ => by
    have hdm := Nat.div_add_mod L (d * K_eff); have hrm := Nat.mod_lt L (by positivity : 0 < d * K_eff)
    have hlt : (L : ℝ) < ((L / (d * K_eff) : ℕ) : ℝ) * ((d * K_eff : ℕ) : ℝ) + ((d * K_eff : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : L < (L / (d * K_eff)) * (d * K_eff) + d * K_eff)
    have h1 : (L : ℝ) / ((d * K_eff : ℕ) : ℝ) - 1 ≤ ((L / (d * K_eff) : ℕ) : ℝ) := by rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (L : ℝ) / ((d * K_eff : ℕ) : ℝ) = r / (d : ℝ) := by push_cast; dsimp [r]; ring
    linarith
  have ha_lb : r / 32 - 1 ≤ (a : ℝ) := by rw [ha_def]; exact hdiv_lb_r 32 (by decide)
  have heR_lb : r / 4 - 1 ≤ (eR : ℝ) := by rw [heR_def]; exact hdiv_lb_r 4 (by decide)
  have h16_ub : ((L / (16 * K_eff) : ℕ) : ℝ) ≤ r / 16 := hdiv_ub_r 16 (by decide)
  have heR_ub : (eR : ℝ) ≤ r / 4 := by rw [heR_def]; exact hdiv_ub_r 4 (by decide)
  have h2γ_le_3a : (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ (3 ^ a : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, hr64, ha_lb])).trans
      ((Real.rpow_natCast 2 a).le.trans (by exact_mod_cast Nat.pow_le_pow_left (by decide) a))
  have ht1 : 2 / (3 ^ a : ℝ) ≤ 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2γ_le_3a).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_mul])
  have h3aR : (3 ^ a : ℝ) ≤ (2 : ℝ) ^ ((L / (16 * K_eff) : ℕ) : ℝ) := by
    have : ((3 ^ a : ℕ) : ℝ) ≤ ((2 ^ (L / (16 * K_eff)) : ℕ) : ℝ) := by exact_mod_cast h3a_le_L16
    simpa [Real.rpow_natCast] using this
  have ht2 : (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := calc
    _ ≤ (2 : ℝ) ^ ((L / (16 * K_eff) : ℕ) : ℝ) / (2 ^ L : ℝ) := div_le_div_of_nonneg_right h3aR (by positivity)
    _ = (2 : ℝ) ^ (((L / (16 * K_eff) : ℕ) : ℝ) - (L : ℝ)) := by
        rw [← Real.rpow_natCast 2 L, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, h16_ub, hr_le_L, hr64])
  have hH_le_2L : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (3 ^ (2 * a) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast hH_mul
  have h2L_le_2H : (2 ^ L : ℝ) / (H : ℝ) ≤ 2 * (3 ^ (2 * a) : ℝ) := by
    have hnat : 2 ^ L ≤ 2 * H * 3 ^ (2 * a) := h2L_lt_H.le.trans (Nat.mul_le_mul_right _ (by omega))
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith : 2 ^ L ≤ 2 * 3 ^ (2 * a) * H)
  have h3a_32a : (3 ^ a : ℝ) / (3 ^ (2 * a) : ℝ) = 1 / (3 ^ a : ℝ) := by rw [two_mul, pow_add]; field_simp
  have ht3a : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := calc
    _ = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
    _ ≤ (3 ^ a : ℝ) * (1 / (3 ^ (2 * a) : ℝ)) := mul_le_mul_of_nonneg_left hH_le_2L (by positivity)
    _ = 1 / (3 ^ a : ℝ) := by rw [← mul_div_assoc, mul_one, h3a_32a]
    _ ≤ 2 / (3 ^ a : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := ht1
  have ht3b : ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := calc
    ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) = (1 / 2 : ℝ) * ((3 ^ a : ℝ) / (2 ^ L : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
    _ ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) by positivity]
  have h21_eq : (2 : ℝ) ^ (1 - γ_tv * (L : ℝ)) = 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    rw [show (1 : ℝ) - γ_tv * (L : ℝ) = (1 : ℝ) + (-γ_tv * (L : ℝ)) by ring, Real.rpow_add (by norm_num)]; norm_num
  have ht3_bad : ((3 ^ a : ℝ) / 2) * ((E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * ((3 ^ (2 * a) : ℕ) : ℝ) ^ 2))) ≤
      (C_E / 2) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    have hfrac_bad : (2 ^ L : ℝ) / (4 * (H : ℝ) * ((3 ^ (2 * a) : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * (3 ^ (2 * a) : ℝ)) := by
      rw [show (2 ^ L : ℝ) / (4 * (H : ℝ) * ((3 ^ (2 * a) : ℕ) : ℝ) ^ 2) = ((2 ^ L : ℝ) / (H : ℝ)) / (4 * (3 ^ (2 * a) : ℝ) ^ 2) by push_cast; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right h2L_le_2H (by positivity)).trans_eq (by ring)
    have h3half : (3 : ℝ) ^ ((a : ℝ) / 2) / (3 ^ a : ℝ) = (3 : ℝ) ^ (-(a : ℝ) / 2) := by
      rw [← Real.rpow_natCast 3 a, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h3_neg : (3 : ℝ) ^ (-(a : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
      have h1 : (3 : ℝ) ^ (-(a : ℝ) / 2) ≤ (2 : ℝ) ^ (-(a : ℝ) / 2) := by
        have h0_pos : (0 : ℝ) ≤ (a : ℝ) / 2 := by positivity
        rw [show -(a : ℝ) / 2 = -((a : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
        simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
          (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) h0_pos)
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, ha_lb, hr64])).trans_eq h21_eq)
    have hmid : (E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * ((3 ^ (2 * a) : ℕ) : ℝ) ^ 2)) ≤
        (C_E * (3 : ℝ) ^ ((a : ℝ) / 2)) * (1 / (2 * (3 ^ (2 * a) : ℝ))) :=
      mul_le_mul hE_card hfrac_bad (by positivity) (mul_nonneg hCE_pos.le (by positivity))
    calc ((3 ^ a : ℝ) / 2) * ((E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * ((3 ^ (2 * a) : ℕ) : ℝ) ^ 2)))
        ≤ ((3 ^ a : ℝ) / 2) * ((C_E * (3 : ℝ) ^ ((a : ℝ) / 2)) * (1 / (2 * (3 ^ (2 * a) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (C_E / 4) * ((3 : ℝ) ^ ((a : ℝ) / 2) * ((3 ^ a : ℝ) / (3 ^ (2 * a) : ℝ))) := by ring
      _ = (C_E / 4) * (3 : ℝ) ^ (-(a : ℝ) / 2) := by rw [h3a_32a, mul_one_div, h3half]
      _ ≤ (C_E / 4) * (2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) := mul_le_mul_of_nonneg_left h3_neg (by positivity)
      _ = (C_E / 2) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by ring
  have ht3c : ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * ((2 ^ eR : ℕ) : ℝ))) ≤ 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    have h3_3a_R : (3 ^ a : ℝ) * (3 ^ (2 * a) : ℝ) = (3 ^ (3 * a) : ℝ) := by norm_cast; rw [← pow_add, show a + 2 * a = 3 * a by omega]
    have h3_3a_2 : (3 ^ (3 * a) : ℝ) ≤ (2 : ℝ) ^ ((L / (16 * K_eff) : ℕ) * 3 : ℝ) := by
      have hnat : 3 ^ (3 * a) ≤ 2 ^ (3 * (L / (16 * K_eff))) := by rw [show 3 * a = a * 3 by ring, pow_mul, mul_comm 3, pow_mul]; exact Nat.pow_le_pow_left h3a_le_L16 3
      calc (3 ^ (3 * a) : ℝ) ≤ ((2 ^ (3 * (L / (16 * K_eff))) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (2 : ℝ) ^ ((3 * (L / (16 * K_eff)) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ = (2 : ℝ) ^ ((L / (16 * K_eff) : ℕ) * 3 : ℝ) := by congr 1; push_cast; ring
    have hR_eq : ((2 ^ eR : ℕ) : ℝ) = (2 : ℝ) ^ (eR : ℝ) := by push_cast; rw [Real.rpow_natCast]
    calc _ ≤ ((3 ^ a : ℝ) / 2) * ((2 * (3 ^ (2 * a) : ℝ)) / ((2 ^ eR : ℕ) : ℝ)) := by
          rw [show (2 ^ L : ℝ) / ((H : ℝ) * ((2 ^ eR : ℕ) : ℝ)) = ((2 ^ L : ℝ) / (H : ℝ)) / ((2 ^ eR : ℕ) : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2L_le_2H (by positivity)) (by positivity)
      _ = (3 ^ (3 * a) : ℝ) / ((2 ^ eR : ℕ) : ℝ) := by rw [← h3_3a_R]; ring
      _ ≤ (2 : ℝ) ^ ((L / (16 * K_eff) : ℕ) * 3 : ℝ) / (2 : ℝ) ^ (eR : ℝ) := by rw [hR_eq]; exact div_le_div_of_nonneg_right h3_3a_2 (by positivity)
      _ = (2 : ℝ) ^ ((((L / (16 * K_eff) : ℕ) : ℝ) * 3) - (eR : ℝ)) := by rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; rfl
      _ ≤ (2 : ℝ) ^ (1 - γ_tv * (L : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h16_ub, heR_lb, hγ_r, hr64])
      _ = 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := h21_eq
  have ht4_fac : 1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 4 := by
    have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
    have hfrac : (3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ) ≤ 1 := by
      calc _ = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (3 ^ a : ℝ) * (1 / (3 ^ (2 * a) : ℝ)) := mul_le_mul_of_nonneg_left hH_le_2L (by positivity)
        _ = 1 / (3 ^ a : ℝ) := by rw [← mul_div_assoc, mul_one, h3a_32a]
        _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow a 3 (by decide)) (by positivity)
    have hdiv2 : (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 * ((3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ)) := by
      calc (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)
          ≤ (3 ^ a : ℝ) * (2 * (H : ℝ)) / (2 ^ L : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 (by positivity)) (by positivity)
        _ = 2 * ((3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ)) := by ring
    linarith
  have ht4 : (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * ((2 ^ eR : ℕ) : ℝ) *
      (C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ))) ≤ 4 * C_nr * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    have hb : (1 / (2 * (K_eff : ℝ))) * (L : ℝ) = r / 2 := by dsimp [r]; ring
    have hexp_re : (eR : ℝ) - (1 / (2 * (K_eff : ℝ))) * (L : ℝ) ≤ -γ_tv * (L : ℝ) := by
      linarith [heR_ub, hb, hγ_r, hr64]
    have hRe_le : ((2 ^ eR : ℕ) : ℝ) * (C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ))) ≤ C_nr * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := calc
      _ = C_nr * ((2 : ℝ) ^ (eR : ℝ) * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ))) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 eR]; ring
      _ = C_nr * (2 : ℝ) ^ ((eR : ℝ) - (1 / (2 * (K_eff : ℝ))) * (L : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ C_nr * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_re) hCnr_pos.le
    calc _ ≤ 4 * (((2 ^ eR : ℕ) : ℝ) * (C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ)))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRe_le (by norm_num)).trans_eq (by ring)
  rw [mul_add, mul_add, mul_add] at hcell
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by positivity
  linarith only [ht1, ht2, ht3a, ht3b, ht3_bad, ht3c, ht4, hcell, hpow_nn]

theorem high_band_exceptional_budget_closes_exp_cellTV_and_w1
    {η C_E C_nr : ℝ} {K_band : ℕ} (hbud : HighBandExceptionalCellTVBudget η C_E C_nr K_band) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      ∃ a_hb : ℕ → ℕ,
        (∀ L : ℕ, 1 ≤ L → cellTV (a_hb L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) := by
  rcases hbud with ⟨hη_pos, _hη_le_1, hCE_pos, hCnr_pos, hKb1, havg⟩
  let K_eff : ℕ := max K_band (Nat.ceil (1 / (2 * η)))
  have hKb_le : K_band ≤ K_eff := le_max_left _ _; have hKeff_pos : 0 < K_eff := lt_of_lt_of_le (by omega) hKb_le
  have h12η_le : 1 / (2 * (K_eff : ℝ)) ≤ η := by
    have hc : 1 / (2 * η) ≤ (K_eff : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right K_band _)
    rw [div_le_iff₀ (by positivity)]
    have hcalc : 2 * η * (1 / (2 * η)) = 1 := by field_simp [hη_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * η)]
  let L_cut : ℕ := 64 * K_eff; let a_hb : ℕ → ℕ := fun L => if L < L_cut then 0 else L / (32 * K_eff)
  let γ_tv : ℝ := 1 / (64 * (K_eff : ℝ)); have hγ_pos : 0 < γ_tv := by positivity
  let term : ℕ → ℝ := fun L => 2 / (3 ^ a_hb L : ℝ) + cellTV (a_hb L) L (ballotProbH 1 1 L) + (3 ^ a_hb L : ℝ) / (2 ^ L : ℝ)
  let C_tail : ℝ := 10 + 4 * C_nr + C_E / 2
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 1 L_cut, term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))
  let C_exp : ℝ := max C_tail C_pref; have hCexp_pos : 0 < C_exp := lt_of_lt_of_le (by positivity : 0 < C_tail) (le_max_left _ _)
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := fun L hL => by
    have ha_eq : a_hb L = L / (32 * K_eff) := by dsimp [a_hb]; split_ifs with hlt; exact absurd hlt (not_lt.mpr hL); rfl
    have ha2 : 2 ≤ L / (32 * K_eff) := (Nat.le_div_iff_mul_le (by omega : 0 < 32 * K_eff)).mpr (by omega)
    have hdiv_32a : 32 * K_band * (L / (32 * K_eff)) ≤ L :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hKb_le)).trans ((mul_comm (32 * K_eff) _).le.trans (Nat.div_mul_le_self L _))
    rcases havg L (L / (32 * K_eff)) (le_trans (by omega) hL) (by omega) hdiv_32a with ⟨E, hE_card, hE_dist, hE_nr⟩
    have hlow_eps : ∀ ξ : ZMod (2 ^ L), ξ ∉ E → ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K_eff)) →
        ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ)) := fun ξ hnE hne hdist => by
      have h0 := hE_nr ξ hnE hne (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega) (by omega))))
      have hpow_le : (2 : ℝ) ^ (-η * (L : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      exact (norm_dftZMod_ballotProbH_le_swap3Avg (sum_ballotLiftIndH_one_pos L) ξ).trans (h0.trans (mul_le_mul_of_nonneg_left hpow_le hCnr_pos.le))
    dsimp [term]; rw [ha_eq]
    exact high_band_tail_bound_helper hCE_pos hCnr_pos K_eff L (L / (32 * K_eff)) (L / (4 * K_eff))
      (2 ^ L / 3 ^ (2 * (L / (32 * K_eff)))) hKeff_pos hL rfl rfl rfl E hE_card hE_dist hlow_eps
  have hterm_all : ∀ L : ℕ, 1 ≤ L → term L ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := fun L hL => by
    have hcancel : (2 : ℝ) ^ (γ_tv * (L : ℝ)) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    by_cases hcut : L_cut ≤ L
    · exact (htail_bound L hcut).trans (mul_le_mul_of_nonneg_right (le_max_left C_tail C_pref) (by positivity))
    · have hsingle := Finset.single_le_sum (f := fun j : ℕ => term j * (2 : ℝ) ^ (γ_tv * (j : ℝ)))
        (fun j _ => mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity))
        (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      have ht : term L ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := calc
        _ = (term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right hsingle (by positivity)
      exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right C_tail C_pref) (by positivity))
  refine ⟨γ_tv, C_exp, hγ_pos, hCexp_pos, a_hb,
    fun L hL => (show cellTV (a_hb L) L (ballotProbH 1 1 L) ≤ term L by
      dsimp [term]; linarith [show 0 ≤ 2 / (3 ^ a_hb L : ℝ) by positivity, show 0 ≤ (3 ^ a_hb L : ℝ) / (2 ^ L : ℝ) by positivity]).trans (hterm_all L hL),
    fun L hL => by
      have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
      exact (w1Dist_le_cell_mesh_add_w1CellDist (a_hb L) L hwL).trans
        ((add_le_add (add_le_add le_rfl (w1CellDist_le_cellTV (a := a_hb L) hwL)) le_rfl).trans (hterm_all L hL))⟩

/-- Certifies the macroscopic `circDist = 1` falsifier boundary for `smoothBox`. -/
lemma smoothBox_macroscopic_d1_boundary_blowup {a L H : ℕ} (ha : 1 ≤ a) (_hH1 : 1 ≤ H)
    (hH_ub : H * 3 ^ (2 * a) ≤ 2 ^ L) :
    (1 : ℝ) < (3 : ℝ) ^ (3 * a) / 4 ∧
      (3 : ℝ) ^ (3 * a) / 4 ≤ (3 ^ a : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * (1 : ℝ) ^ 2)) := by
  have h3a : (27 : ℕ) ≤ 3 ^ (3 * a) := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : (4 : ℝ) < (3 : ℝ) ^ (3 * a) := by exact_mod_cast (by omega : 4 < 3 ^ (3 * a))
  have h3_prod : (3 : ℝ) ^ (3 * a) = (3 ^ a : ℝ) * (3 ^ (2 * a) : ℝ) := by norm_cast; rw [← pow_add, show a + 2 * a = 3 * a by omega]
  have hdiv_le : (3 ^ (2 * a) : ℝ) ≤ (2 ^ L : ℝ) / (H : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by linarith [hH_ub] : 3 ^ (2 * a) * H ≤ 2 ^ L)
  exact ⟨by linarith, calc _ = (3 ^ a : ℝ) * ((3 ^ (2 * a) : ℝ) / 4) := by rw [h3_prod]; ring
    _ ≤ (3 ^ a : ℝ) * (((2 ^ L : ℝ) / (H : ℝ)) / 4) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv_le (by norm_num)) (by positivity)
    _ = _ := by ring⟩

end CollatzAnalytic.PreResonanceStubbornFrequencySieveCore

-- APAF Bioinformatics | PreResonanceStubbornFrequencySieveCore.lean | Approved | 2026-12-14
