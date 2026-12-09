import Mathlib
import PostTaoBridge.SuperOrliczStepDecay

/-!
# Stationary Syracuse Super-Orlicz Uniform Bounds

Proves `stationary_super_orlicz_uniform_bound` from `twisted_liftDiffC_l1_inv_pow_decay`:
for every `r : ℕ` with `1 ≤ r`, `∑ w : ZMod (3^s), π_s(w) * (log (1 + 3^s π_s(w)))^r ≤ C_stat_r`
uniformly in `s ≥ 1` under `AllLevelTwistedFourierDecay` alone.
-/

namespace PostTaoBridge.SuperOrliczStationaryBound

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SuperOrliczStepDecay

noncomputable section

/-! ## 2. Stationary Syracuse Super-Orlicz Uniform Boundedness -/

private lemma stepPow_nat_pow_diff_le {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M)
    (r : ℕ) :
    b ^ r - a ^ r ≤ (r : ℝ) * M ^ (r - 1) * (b - a) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hM_nn : 0 ≤ M := le_trans (le_trans ha hab) hbM
      have hb_pow : b ^ k ≤ M ^ k := pow_le_pow_left₀ (le_trans ha hab) hbM k
      have h1 : (b - a) * b ^ k ≤ (b - a) * M ^ k :=
        mul_le_mul_of_nonneg_left hb_pow (sub_nonneg.mpr hab)
      have h2 : a * (b ^ k - a ^ k) ≤ M * ((k : ℝ) * M ^ (k - 1) * (b - a)) :=
        mul_le_mul (hab.trans hbM) ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k)) hM_nn
      have hM_eq : M * ((k : ℝ) * M ^ (k - 1) * (b - a)) = (k : ℝ) * M ^ k * (b - a) := by
        have hk_eq : M * M ^ (k - 1) = M ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        calc M * ((k : ℝ) * M ^ (k - 1) * (b - a))
            = (k : ℝ) * (M * M ^ (k - 1)) * (b - a) := by ring
          _ = (k : ℝ) * M ^ k * (b - a) := by rw [hk_eq]
      have h2' : a * (b ^ k - a ^ k) ≤ (k : ℝ) * M ^ k * (b - a) := h2.trans_eq hM_eq
      have hdiff_id : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by ring
      rw [hdiff_id]
      calc (b - a) * b ^ k + a * (b ^ k - a ^ k)
          ≤ (b - a) * M ^ k + (k : ℝ) * M ^ k * (b - a) := add_le_add h1 h2'
        _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * (b - a) := by
              rw [Nat.add_sub_cancel]; push_cast; ring

private lemma stepPow_one_add_three_pow_le (k : ℕ) : 1 + (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ']
  linarith

theorem stepPow_sum_inv_sq_ico_le_two (s : ℕ) :
    ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction s with
  | zero => simp
  | succ s _ =>
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      suffices hsharp : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
        have hm := hsharp s hs1
        have : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        linarith
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction d with
      | zero => simp; norm_num
      | succ d ihd =>
        have hsplit : Finset.Ico 1 (d + 1 + 1 + 1) =
            insert (d + 2) (Finset.Ico 1 (d + 2)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : d + 2 ∉ Finset.Ico 1 (d + 2) := by simp
        rw [show d + 1 + 1 = d + 2 by omega] at hsplit ⊢
        rw [hsplit, Finset.sum_insert hnot]
        have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
        have hd2_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((d + 2 : ℕ) : ℝ) ^ 2) ≤
            1 / ((d + 1 : ℕ) : ℝ) - 1 / ((d + 2 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne', one_mul, mul_one]
          have hsub : ((d + 2 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hd2_pos) (mul_pos hd1_pos hd2_pos)]
          push_cast; nlinarith
        linarith [ihd (by omega), hstep]

private lemma stationary_marginal3_succ (k : ℕ) (hk : 1 ≤ k) (u : ZMod (3 ^ k)) :
    marginal3 (k + 1) k (Nat.le_succ k) (stationarySyracuseMeasure (k + 1)) u =
      stationarySyracuseMeasure k u := by
  have := neZero_three_pow (k + 1)
  have := neZero_three_pow k
  have hm := congrArg Complex.re (marginal3C_syrTwistedDist k 0 u)
  rw [twistedStepChar_zero, one_mul, syrTwistedDist_zero_eq_stationarySyracuseMeasure k hk u] at hm
  simp only [Complex.ofReal_re] at hm
  rw [← hm]
  unfold marginal3 marginal3C projMod3Pow
  dsimp only
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hcond : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x = u
  · simp only [hcond, ↓reduceIte]
    rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (k + 1) (by omega) x, Complex.ofReal_re]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond),
      ite_eq_right_iff.mpr (fun hc => absurd hc hcond), Complex.zero_re]

/-- **Principal Declaration 6 (`stationary_super_orlicz_uniform_bound`):**
    Assuming `AllLevelTwistedFourierDecay`, for every `r : ℕ` (`1 ≤ r`) there exists
    `C_stat_r > 0` independent of `s` such that for all `s ≥ 1`,
    `∑ w : ZMod (3^s), π_s(w) * (log(1 + 3^s * π_s(w)))^r ≤ C_stat_r`. -/
theorem stationary_super_orlicz_uniform_bound (hdec_all : AllLevelTwistedFourierDecay)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_stat_r : ℝ, 0 < C_stat_r ∧ ∀ s : ℕ, 1 ≤ s →
      ∑ w : ZMod (3 ^ s),
        stationarySyracuseMeasure s w *
          (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasure s w)) ^ r ≤ C_stat_r := by
  obtain ⟨C_step, hCs_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all (r + 1)
  let C_stat_r : ℝ :=
    (Real.log 4) ^ r + 6 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step
  refine ⟨C_stat_r, by positivity, fun s hs => ?_⟩
  let Φ : ℕ → ℝ := fun k =>
    ∑ w : ZMod (3 ^ k),
      stationarySyracuseMeasure k w *
        (Real.log (1 + (3 : ℝ) ^ k * stationarySyracuseMeasure k w)) ^ r
  have hbase : Φ 1 ≤ (Real.log 4) ^ r := by
    have := neZero_three_pow 1
    rcases stationarySyracuseMeasure_prob 1 with ⟨hnn, hsum⟩
    have hpt : ∀ w : ZMod (3 ^ 1),
        stationarySyracuseMeasure 1 w *
          (Real.log (1 + (3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w)) ^ r ≤
          stationarySyracuseMeasure 1 w * (Real.log 4) ^ r := by
      intro w
      have hw1 : stationarySyracuseMeasure 1 w ≤ 1 := by
        rw [← hsum]; exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ w)
      have hlog_le : Real.log (1 + (3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ≤ Real.log 4 :=
        Real.log_le_log (by linarith [hnn w]) (by linarith)
      have hlog_nn : 0 ≤ Real.log (1 + (3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) :=
        Real.log_nonneg (by linarith [hnn w])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le r) (hnn w)
    calc Φ 1 ≤ ∑ w : ZMod (3 ^ 1), stationarySyracuseMeasure 1 w * (Real.log 4) ^ r :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ w : ZMod (3 ^ 1), stationarySyracuseMeasure 1 w) * (Real.log 4) ^ r :=
          (Finset.sum_mul _ _ _).symm
      _ = (Real.log 4) ^ r := by rw [hsum, one_mul]
  have htv_step : ∀ k : ℕ, 1 ≤ k →
      ∑ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        C_step / (((k + 1 : ℕ) : ℝ) ^ (r + 1)) := by
    intro k _
    have := neZero_three_pow (k + 1)
    have h0 := hstep 0 k
    rw [twistedStepChar_zero, mul_one] at h0
    have hpt : ∀ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        ‖syrTwistedDist (k + 1) 0 w -
          (1 / 3 : ℂ) * syrTwistedDist k 0 (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ := by
      intro w
      rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (k + 1) (by omega) w,
        syrTwistedDist_zero_eq_stationarySyracuseMeasure k (by omega) _]
      have hc : (stationarySyracuseMeasure (k + 1) w : ℂ) -
          (1 / 3 : ℂ) * (stationarySyracuseMeasure k (projMod3Pow (k + 1) k (Nat.le_succ k) w) : ℂ) =
          (((stationarySyracuseMeasure (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure k
              (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hc, Complex.norm_real]
      exact le_rfl
    exact (Finset.sum_le_sum fun w _ => hpt w).trans h0
  have hdiff_k : ∀ k : ℕ, 1 ≤ k →
      Φ (k + 1) - Φ k ≤ 3 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step * (1 / ((k : ℝ) ^ 2)) := by
    intro k hk
    have := neZero_three_pow (k + 1)
    have := neZero_three_pow k
    rcases stationarySyracuseMeasure_prob (k + 1) with ⟨hk1_nn, _⟩
    rcases stationarySyracuseMeasure_prob k with ⟨hk_nn, hk_sum⟩
    let p := stationarySyracuseMeasure (k + 1)
    let p₀ := stationarySyracuseMeasure k
    let φ := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
    have hmarg : ∀ u : ZMod (3 ^ k), marginal3 (k + 1) k (Nat.le_succ k) p u = p₀ u :=
      fun u => stationary_marginal3_succ k hk u
    have hsplit_Φ : Φ (k + 1) - Φ k =
        ∑ w : ZMod (3 ^ (k + 1)),
          p w * ((Real.log (1 + (3 : ℝ) ^ (k + 1) * p w)) ^ r -
            (Real.log (1 + (3 : ℝ) ^ k * p₀ (φ w))) ^ r) := by
      have hsum_base :
          ∑ w : ZMod (3 ^ (k + 1)), p w * (Real.log (1 + (3 : ℝ) ^ k * p₀ (φ w))) ^ r =
            ∑ u : ZMod (3 ^ k), p₀ u * (Real.log (1 + (3 : ℝ) ^ k * p₀ u)) ^ r := by
        calc ∑ w : ZMod (3 ^ (k + 1)), p w * (Real.log (1 + (3 : ℝ) ^ k * p₀ (φ w))) ^ r
            = ∑ u : ZMod (3 ^ k), ∑ w ∈ Finset.univ.filter (fun x => φ x = u),
                p w * (Real.log (1 + (3 : ℝ) ^ k * p₀ (φ w))) ^ r := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := φ) (fun _ _ => Finset.mem_univ _)]
          _ = ∑ u : ZMod (3 ^ k), ∑ w ∈ Finset.univ.filter (fun x => φ x = u),
                p w * (Real.log (1 + (3 : ℝ) ^ k * p₀ u)) ^ r := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
              rw [(Finset.mem_filter.mp hw).2]
          _ = ∑ u : ZMod (3 ^ k), (∑ w ∈ Finset.univ.filter (fun x => φ x = u), p w) *
                (Real.log (1 + (3 : ℝ) ^ k * p₀ u)) ^ r := by
              refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ u : ZMod (3 ^ k), p₀ u * (Real.log (1 + (3 : ℝ) ^ k * p₀ u)) ^ r := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hm : (∑ w ∈ Finset.univ.filter (fun x => φ x = u), p w) =
                  marginal3 (k + 1) k (Nat.le_succ k) p u := by
                unfold marginal3; simp_rw [← Finset.sum_filter]; rfl
              rw [hm, hmarg u]
      dsimp [Φ, p, p₀]
      rw [← hsum_base, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    have ha_le_b_all : ∀ w : ZMod (3 ^ (k + 1)), p w ≤ p₀ (φ w) := by
      intro w
      rw [← hmarg (φ w)]
      unfold marginal3
      have hm : (∑ x : ZMod (3 ^ (k + 1)), if φ x = φ w then p x else 0) =
          ∑ x ∈ Finset.univ.filter (fun x => φ x = φ w), p x := by
        simp_rw [← Finset.sum_filter]
      rw [hm]
      exact Finset.single_le_sum (fun x _ => hk1_nn x) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩)
    have hpt_diff : ∀ w : ZMod (3 ^ (k + 1)),
        p w * ((Real.log (1 + (3 : ℝ) ^ (k + 1) * p w)) ^ r -
          (Real.log (1 + (3 : ℝ) ^ k * p₀ (φ w))) ^ r) ≤
          3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) *
            |p w - (1 / 3 : ℝ) * p₀ (φ w)| := by
      intro w
      set a := p w
      set b := p₀ (φ w)
      have ha_nn : 0 ≤ a := hk1_nn w
      have hb_nn : 0 ≤ b := hk_nn (φ w)
      set L_a : ℝ := Real.log (1 + (3 : ℝ) ^ (k + 1) * a)
      set L_b : ℝ := Real.log (1 + (3 : ℝ) ^ k * b)
      have hLb_nn : 0 ≤ L_b := Real.log_nonneg (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k) hb_nn])
      by_cases hab : 3 * a ≤ b
      · have hle : 1 + (3 : ℝ) ^ (k + 1) * a ≤ 1 + (3 : ℝ) ^ k * b := by
          rw [pow_succ']
          nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k from by positivity]
        have hL_le : L_a ≤ L_b :=
          Real.log_le_log (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (k + 1)) ha_nn]) hle
        have hLa_nn : 0 ≤ L_a := Real.log_nonneg (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (k + 1)) ha_nn])
        have hpow_le : L_a ^ r ≤ L_b ^ r := pow_le_pow_left₀ hLa_nn hL_le r
        have hlhs_np : a * (L_a ^ r - L_b ^ r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_nn (sub_nonpos.mpr hpow_le)
        have hrhs_nn : 0 ≤ 3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) * |a - (1 / 3 : ℝ) * b| := by
          have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          positivity
        exact hlhs_np.trans hrhs_nn
      · have hba : b < 3 * a := by linarith
        have ha_le_b : a ≤ b := ha_le_b_all w
        have hb_pos : 0 < b := by linarith
        have hb1 : b ≤ 1 := by rw [← hk_sum]; exact Finset.single_le_sum (fun x _ => hk_nn x) (Finset.mem_univ (φ w))
        have ha1 : a ≤ 1 := ha_le_b.trans hb1
        have hLa_le_M : L_a ≤ ((k + 2 : ℕ) : ℝ) * Real.log 3 := by
          have h13 : 1 + (3 : ℝ) ^ (k + 1) * a ≤ (3 : ℝ) ^ (k + 2) :=
            (add_le_add le_rfl (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (k + 1)) ha1)).trans
              (stepPow_one_add_three_pow_le (k + 1))
          calc L_a ≤ Real.log ((3 : ℝ) ^ (k + 2)) :=
                Real.log_le_log (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (k + 1)) ha_nn]) h13
            _ = ((k + 2 : ℕ) : ℝ) * Real.log 3 := by rw [Real.log_pow]
        have hLb_le_La : L_b ≤ L_a := by
          refine Real.log_le_log (by positivity) ?_
          rw [pow_succ']
          nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k from by positivity]
        have hstep_pow := stepPow_nat_pow_diff_le hLb_nn hLb_le_La hLa_le_M r
        have hratio_ge1 : 1 ≤ 3 * a / b := (one_le_div hb_pos).mpr (by linarith)
        have h13_le : (1 + (3 : ℝ) ^ (k + 1) * a) ≤ (3 * a / b) * (1 + (3 : ℝ) ^ k * b) := by
          have hb_ne : b ≠ 0 := hb_pos.ne'
          calc 1 + (3 : ℝ) ^ (k + 1) * a
              = 1 + (3 * a / b) * ((3 : ℝ) ^ k * b) := by rw [pow_succ']; field_simp
            _ ≤ 3 * a / b + (3 * a / b) * ((3 : ℝ) ^ k * b) := add_le_add hratio_ge1 le_rfl
            _ = (3 * a / b) * (1 + (3 : ℝ) ^ k * b) := by ring
        have hlog_sub : L_a - L_b ≤ Real.log (3 * a / b) := by
          have h1x_pos : (0 : ℝ) < 1 + (3 : ℝ) ^ k * b := by positivity
          rw [← Real.log_div (by positivity) h1x_pos.ne']
          exact Real.log_le_log (by positivity) ((div_le_iff₀ h1x_pos).mpr h13_le)
        have hlog_lin : Real.log (3 * a / b) ≤ (3 / b) * |a - (1 / 3 : ℝ) * b| := by
          have hlin := Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * a / b)
          have hsub_eq : 3 * a / b - 1 = (3 / b) * (a - (1 / 3 : ℝ) * b) := by field_simp [hb_pos.ne']
          rw [hsub_eq] at hlin
          have hnonneg : 0 ≤ a - (1 / 3 : ℝ) * b := by linarith
          rwa [← abs_of_nonneg hnonneg] at hlin
        have hL_diff : L_a - L_b ≤ (3 / b) * |a - (1 / 3 : ℝ) * b| := hlog_sub.trans hlog_lin
        calc a * (L_a ^ r - L_b ^ r)
            ≤ a * ((r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) * (L_a - L_b)) :=
              mul_le_mul_of_nonneg_left hstep_pow ha_nn
          _ ≤ b * ((r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) *
                ((3 / b) * |a - (1 / 3 : ℝ) * b|)) := by
              have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
              refine mul_le_mul ha_le_b
                (mul_le_mul_of_nonneg_left hL_diff (by positivity))
                (by positivity) hb_nn
          _ = 3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) * |a - (1 / 3 : ℝ) * b| := by
              field_simp [hb_pos.ne']
    have hsum_l1 : (∑ w : ZMod (3 ^ (k + 1)), |p w - (1 / 3 : ℝ) * p₀ (φ w)|) ≤
        C_step / (((k + 1 : ℕ) : ℝ) ^ (r + 1)) := htv_step k hk
    have hk_ratio : (((k + 2 : ℕ) : ℝ) ^ (r - 1)) / (((k + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
        (2 : ℝ) ^ (r - 1) / ((k : ℝ) ^ 2) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ 2 * (k + 1))
      have hnum : ((k + 2 : ℕ) : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ (r - 1) := by
        calc ((k + 2 : ℕ) : ℝ) ^ (r - 1) ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ (r - 1) :=
              pow_le_pow_left₀ (by positivity) hk2_le _
          _ = (2 : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ (r - 1) := mul_pow _ _ _
      have hk1_ge : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hk1_sq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hk_pos.le hk1_ge 2
      have hk1_pow : ((k + 1 : ℕ) : ℝ) ^ (r + 1) = ((k + 1 : ℕ) : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hk1_pow]
      calc (((k + 2 : ℕ) : ℝ) ^ (r - 1)) / (((k + 1 : ℕ) : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((2 : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ (r - 1)) /
              (((k + 1 : ℕ) : ℝ) ^ (r - 1) * ((k + 1 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 : ℝ) ^ (r - 1) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (r - 1) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hk_pos) hk1_sq
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    calc Φ (k + 1) - Φ k
        ≤ ∑ w : ZMod (3 ^ (k + 1)),
            3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) *
              |p w - (1 / 3 : ℝ) * p₀ (φ w)| := by
          rw [hsplit_Φ]; exact Finset.sum_le_sum fun w _ => hpt_diff w
      _ = 3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) *
            ∑ w : ZMod (3 ^ (k + 1)), |p w - (1 / 3 : ℝ) * p₀ (φ w)| := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * (r : ℝ) * (((k + 2 : ℕ) : ℝ) * Real.log 3) ^ (r - 1) *
            (C_step / (((k + 1 : ℕ) : ℝ) ^ (r + 1))) :=
          mul_le_mul_of_nonneg_left hsum_l1 (by positivity)
      _ = 3 * (r : ℝ) * (Real.log 3) ^ (r - 1) * C_step *
            ((((k + 2 : ℕ) : ℝ) ^ (r - 1)) / (((k + 1 : ℕ) : ℝ) ^ (r + 1))) := by
          rw [mul_pow]; ring
      _ ≤ 3 * (r : ℝ) * (Real.log 3) ^ (r - 1) * C_step * ((2 : ℝ) ^ (r - 1) / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hk_ratio (by positivity)
      _ = 3 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step * (1 / ((k : ℝ) ^ 2)) := by
          rw [mul_pow]; ring
  have htel : Φ s - Φ 1 = ∑ k ∈ Finset.Ico 1 s, (Φ (k + 1) - Φ k) := by
    have hsplit_sum : ∀ n : ℕ, 1 ≤ n → Φ n - Φ 1 = ∑ k ∈ Finset.Ico 1 n, (Φ (k + 1) - Φ k) := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction d with
      | zero => simp
      | succ d ih =>
        have hIco : Finset.Ico 1 (d + 1 + 1) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : d + 1 ∉ Finset.Ico 1 (d + 1) := by simp
        rw [hIco, Finset.sum_insert hnot, ← ih (by omega)]
        ring
    exact hsplit_sum s hs
  have hdiff_sum : Φ s - Φ 1 ≤
      (3 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step) *
        ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    rw [htel, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hdiff_k k (Finset.mem_Ico.mp hk).1
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hbound_sum : (3 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step) *
        ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      6 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step := by
    calc _ ≤ (3 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step) * 2 :=
          mul_le_mul_of_nonneg_left (stepPow_sum_inv_sq_ico_le_two s) (by positivity)
      _ = 6 * (r : ℝ) * (2 * Real.log 3) ^ (r - 1) * C_step := by ring
  change Φ s ≤ C_stat_r
  dsimp [C_stat_r]
  linarith

/-! ## 3. Super-Orlicz Young Function Convexity & Sub-Probability Jensen -/

/-- Super-Orlicz Young weight `Ψ_r(x) = x * (log (1 + x))^r`. -/
def superOrliczPsi (r : ℕ) (x : ℝ) : ℝ :=
  x * (Real.log (1 + x)) ^ r

private lemma superOrlicz_one_add_pow_ge {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : 1 ≤ n) :
    1 + u ^ n ≤ (1 + u) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have huk : 0 ≤ u ^ k := pow_nonneg hu k
    have hp1 : (1 + u ^ k) * (1 + u) ≤ (1 + u) ^ k * (1 + u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hp2 : 1 + u ^ (k + 1) ≤ (1 + u ^ k) * (1 + u) := by
      rw [pow_succ]; nlinarith
    have hp3 : (1 + u) ^ k * (1 + u) = (1 + u) ^ (k + 1) := (pow_succ (1 + u) k).symm
    exact hp2.trans (hp1.trans_eq hp3)

theorem superOrlicz_rpow_log_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r : ℕ) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_pow r).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul : (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r ≤
      (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) :=
    mul_le_mul_of_nonneg_left hconv (by positivity)
  have hlhs : (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r = (a + b) ^ r := by
    rw [← mul_pow]; congr 1; ring
  have hrhs : (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) =
      (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
    conv_lhs => arg 1; rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  linarith

theorem superOrlicz_log_rpow_le_third {B : ℝ} (hB : 0 ≤ B) (r : ℕ) (hr : 1 ≤ r) :
    (Real.log (1 + B)) ^ r ≤ (((3 * r : ℕ) : ℝ) ^ r) * B ^ ((1 / 3 : ℝ)) := by
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : (0 : ℝ) ^ r = 0 := zero_pow (by omega)
    simp [h0]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have h3r_pos : (0 : ℝ) < ((3 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * r)
    set u : ℝ := B ^ ((1 / ((3 * r : ℕ) : ℝ)))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hB_pos _
    have hu_pow3r : u ^ (3 * r) = B := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
        one_div_mul_cancel h3r_pos.ne', Real.rpow_one]
    have h1B_le : 1 + B ≤ (1 + u) ^ (3 * r) := by
      rw [← hu_pow3r]
      exact superOrlicz_one_add_pow_ge hu_pos.le (3 * r) (by omega)
    have hlog_le : Real.log (1 + B) ≤ ((3 * r : ℕ) : ℝ) * u := by
      have h1 : Real.log (1 + B) ≤ Real.log ((1 + u) ^ (3 * r)) :=
        Real.log_le_log (by linarith) h1B_le
      have h2 : Real.log ((1 + u) ^ (3 * r)) = ((3 * r : ℕ) : ℝ) * Real.log (1 + u) :=
        Real.log_pow _ _
      have h3 : Real.log (1 + u) ≤ u := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
      calc Real.log (1 + B) ≤ ((3 * r : ℕ) : ℝ) * Real.log (1 + u) := h1.trans_eq h2
        _ ≤ ((3 * r : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_left h3 h3r_pos.le
    have hlog_nn : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
    have hu_r : u ^ r = B ^ ((1 / 3 : ℝ)) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
      congr 1; push_cast; field_simp [show (r : ℝ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0)]
    calc (Real.log (1 + B)) ^ r ≤ (((3 * r : ℕ) : ℝ) * u) ^ r := pow_le_pow_left₀ hlog_nn hlog_le r
      _ = (((3 * r : ℕ) : ℝ) ^ r) * u ^ r := mul_pow _ _ _
      _ = (((3 * r : ℕ) : ℝ) ^ r) * B ^ ((1 / 3 : ℝ)) := by rw [hu_r]

theorem superOrliczPsi_convexOn (r : ℕ) :
    ConvexOn ℝ (Set.Ici 0) (superOrliczPsi r) := by
  let g : ℝ → ℝ := fun x =>
    (Real.log (1 + x)) ^ r + (r : ℝ) * (x / (1 + x)) * (Real.log (1 + x)) ^ (r - 1)
  have hcont : ContinuousOn (superOrliczPsi r) (Set.Ici 0) := by
    unfold superOrliczPsi
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.pow ?_ r)
    exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
      linarith [Set.mem_Ici.mp hx]
  have hhasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (superOrliczPsi r) (g x) x := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hlog_d : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      simpa using h1.log (by linarith)
    have hpow_d : HasDerivAt (fun t : ℝ => (Real.log (1 + t)) ^ r)
        ((r : ℝ) * (Real.log (1 + x)) ^ (r - 1) * (1 / (1 + x))) x :=
      hlog_d.pow r
    have hmul_d : HasDerivAt (superOrliczPsi r)
        (1 * (Real.log (1 + x)) ^ r + x * ((r : ℝ) * (Real.log (1 + x)) ^ (r - 1) * (1 / (1 + x)))) x :=
      (hasDerivAt_id x).mul hpow_d
    have hg_eq : 1 * (Real.log (1 + x)) ^ r +
        x * ((r : ℝ) * (Real.log (1 + x)) ^ (r - 1) * (1 / (1 + x))) = g x := by
      dsimp [g]; ring
    exact hg_eq ▸ hmul_d
  have hdiff : DifferentiableOn ℝ (superOrliczPsi r) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun x hx => (hhasDeriv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (superOrliczPsi r)) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hhasDeriv x hx).deriv, (hhasDeriv y hy).deriv]
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    have hlog_x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + x) ≤ Real.log (1 + y) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpow_r : (Real.log (1 + x)) ^ r ≤ (Real.log (1 + y)) ^ r :=
      pow_le_pow_left₀ hlog_x_nn hlog_le r
    have hpow_r1 : (Real.log (1 + x)) ^ (r - 1) ≤ (Real.log (1 + y)) ^ (r - 1) :=
      pow_le_pow_left₀ hlog_x_nn hlog_le (r - 1)
    have hfrac_le : x / (1 + x) ≤ y / (1 + y) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hterm2 : (r : ℝ) * (x / (1 + x)) * (Real.log (1 + x)) ^ (r - 1) ≤
        (r : ℝ) * (y / (1 + y)) * (Real.log (1 + y)) ^ (r - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg r))
        hpow_r1 (pow_nonneg hlog_x_nn _) (mul_nonneg (Nat.cast_nonneg r) (div_nonneg hy_pos.le (by linarith)))
    dsimp [g]
    exact add_le_add hpow_r hterm2
  exact hmono.convexOn_of_deriv (convex_Ici 0) hcont hdiff

theorem superOrliczPsi_subprob_jensen {ι : Type*} [DecidableEq ι] (r : ℕ) (hr : 1 ≤ r)
    (I : Finset ι) (ω f : ι → ℝ) (Ω : ℝ) (hΩ : 1 ≤ Ω)
    (hω_nn : ∀ i ∈ I, 0 ≤ ω i) (hf_nn : ∀ i ∈ I, 0 ≤ f i)
    (hω_sum : ∑ i ∈ I, ω i ≤ Ω) :
    superOrliczPsi r (∑ i ∈ I, ω i * f i) ≤
      (2 : ℝ) ^ (r - 1) * ∑ i ∈ I, ω i * ((Real.log Ω) ^ r * f i + superOrliczPsi r (f i)) := by
  have hΩ_pos : 0 < Ω := by linarith
  let T : Finset (Option ι) := insert none (I.image Option.some)
  let wt : Option ι → ℝ := fun o => match o with
    | none => (Ω - ∑ i ∈ I, ω i) / Ω
    | some i => ω i / Ω
  let pts : Option ι → ℝ := fun o => match o with
    | none => 0
    | some i => Ω * f i
  have hnot_in : (none : Option ι) ∉ I.image Option.some := by simp
  have hinj_some : Set.InjOn Option.some (I : Set ι) := fun _ _ _ _ h => Option.some.inj h
  have hwt_nn : ∀ o ∈ T, 0 ≤ wt o := by
    intro o ho
    cases o with
    | none => exact div_nonneg (by linarith) hΩ_pos.le
    | some i =>
      rcases Finset.mem_insert.mp ho with h0 | hi_img
      · cases h0
      · rcases Finset.mem_image.mp hi_img with ⟨j, hj, heq⟩
        have hji : j = i := Option.some.inj heq
        subst hji
        exact div_nonneg (hω_nn j hj) hΩ_pos.le
  have hwt_sum : ∑ o ∈ T, wt o = 1 := by
    dsimp [T]; rw [Finset.sum_insert hnot_in]
    have hs : (∑ o ∈ I.image Option.some, wt o) = ∑ i ∈ I, (ω i / Ω) :=
      Finset.sum_image (fun a ha b hb h => hinj_some ha hb h)
    rw [hs]; dsimp [wt]; rw [← Finset.sum_div]; field_simp [hΩ_pos.ne']; ring
  have hpts_ici : ∀ o ∈ T, pts o ∈ Set.Ici (0 : ℝ) := by
    intro o ho; rw [Set.mem_Ici]
    cases o with
    | none => exact le_rfl
    | some i =>
      rcases Finset.mem_insert.mp ho with h0 | hi_img
      · cases h0
      · rcases Finset.mem_image.mp hi_img with ⟨j, hj, heq⟩
        have hji : j = i := Option.some.inj heq
        subst hji
        exact mul_nonneg hΩ_pos.le (hf_nn j hj)
  have hw_comb : ∑ o ∈ T, wt o • pts o = ∑ i ∈ I, ω i * f i := by
    simp only [smul_eq_mul]
    dsimp [T]; rw [Finset.sum_insert hnot_in]
    have h0 : wt none * pts none = 0 := by simp [wt, pts]
    rw [h0, zero_add, Finset.sum_image (fun a ha b hb h => hinj_some ha hb h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [wt, pts]; field_simp [hΩ_pos.ne']
  have hjensen := (superOrliczPsi_convexOn r).map_sum_le
    (fun o ho => hwt_nn o ho) hwt_sum (fun o ho => hpts_ici o ho)
  rw [hw_comb] at hjensen
  have hrhs_eq : (∑ o ∈ T, wt o • superOrliczPsi r (pts o)) =
      ∑ i ∈ I, (ω i / Ω) * superOrliczPsi r (Ω * f i) := by
    simp only [smul_eq_mul]
    dsimp [T]; rw [Finset.sum_insert hnot_in]
    have hpsi0 : superOrliczPsi r 0 = 0 := by
      unfold superOrliczPsi; simp
    have h0 : wt none * superOrliczPsi r (pts none) = 0 := by
      dsimp [pts]; rw [hpsi0, mul_zero]
    rw [h0, zero_add, Finset.sum_image (fun a ha b hb h => hinj_some ha hb h)]
  rw [hrhs_eq] at hjensen
  refine hjensen.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold superOrliczPsi
  have hfac : (ω i / Ω) * ((Ω * f i) * (Real.log (1 + Ω * f i)) ^ r) =
      ω i * f i * (Real.log (1 + Ω * f i)) ^ r := by field_simp [hΩ_pos.ne']
  rw [hfac]
  have hf_i := hf_nn i hi
  have hlog_bd : Real.log (1 + Ω * f i) ≤ Real.log Ω + Real.log (1 + f i) := by
    rw [← Real.log_mul hΩ_pos.ne' (by linarith)]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have hpow_bd : (Real.log (1 + Ω * f i)) ^ r ≤
      (2 : ℝ) ^ (r - 1) * ((Real.log Ω) ^ r + (Real.log (1 + f i)) ^ r) := by
    have hlog_nn : 0 ≤ Real.log (1 + Ω * f i) := Real.log_nonneg (by nlinarith)
    have h1 := pow_le_pow_left₀ hlog_nn hlog_bd r
    exact h1.trans (superOrlicz_rpow_log_add_le (Real.log_nonneg hΩ) (Real.log_nonneg (by linarith)) r hr)
  calc ω i * f i * (Real.log (1 + Ω * f i)) ^ r
      ≤ ω i * f i * ((2 : ℝ) ^ (r - 1) * ((Real.log Ω) ^ r + (Real.log (1 + f i)) ^ r)) :=
        mul_le_mul_of_nonneg_left hpow_bd (mul_nonneg (hω_nn i hi) hf_i)
    _ = (2 : ℝ) ^ (r - 1) * (ω i * ((Real.log Ω) ^ r * f i + f i * (Real.log (1 + f i)) ^ r)) := by ring

end
end PostTaoBridge.SuperOrliczStationaryBound

/- APAF Bioinformatics | SuperOrliczStationaryBound.lean | Approved | 2026-12-09 -/
