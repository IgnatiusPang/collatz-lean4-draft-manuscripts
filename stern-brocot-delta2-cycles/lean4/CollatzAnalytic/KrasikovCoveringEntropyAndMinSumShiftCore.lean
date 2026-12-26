/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase
import CollatzAnalytic.KrasikovHalvingChainEntryBandCore

/-!
# Binomial Covering Entropy Floor, `S_min_X` Shift & `SB #680` Integration (`SB #681` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
theorem suite completing `SB #681` atop `KrasikovCoveringEntropyAndMinSumShiftBase` and
`KrasikovHalvingChainEntryBandCore` (`SB #680`):

1. **Exact and cumulative binomial covering pigeonhole bounds:**
   `exact_covering_imp_card_le_choose` (`Nat.choose (S - 1) (M - 1)`) and
   `cum_covering_imp_card_le_choose` (`Nat.choose S M`), with `(coprimeModP p M).card = (p - 1) * p^(M - 1)`.
2. **Binomial generating-function bounds & exact entropy root `gammaBinom p`:**
   - Upper bound `x^k (1 - x)^(n - k) * choose n k ≤ 1` (`k ≤ n`, `x ∈ (0, 1)`).
   - Modal lower bound `1 ≤ (n + 1) * (k/n)^k * ((n-k)/n)^(n-k) * choose n k` (`0 < k < n`).
   - Unique root `gammaBinom p > 1` of `binomEntropy s := s * log s - (s - 1) * log (s - 1) = log p`.
   - Exact non-asymptotic exact-slice floor `gammaBinom p * (M - 1) + 1 < S` and cumulative floor
     `gammaBinom p * M - log (p * gammaBinom p / (p - 1)) / log (gammaBinom p / (gammaBinom p - 1)) ≤ S`.
   - Certified rational brackets (exact roots `1.6417941208...` and `2.3621343278...`, superseding
     the approximate `1.78`/`2.65` estimates): `41/25 = 1.64 < gammaBinom 3 < 17/10 = 1.70` and
     `59/25 = 2.36 < gammaBinom 5 < 12/5 = 2.40`, pure-`Nat` power certificates, and eventual
     sharpness witnesses (`S/M < 1.70 < 1.78` for `p = 3`, `S/M < 2.40 < 2.45 < 2.65` for `p = 5`).
3. **Certified `p = 3` (`7 mod 9`), `p = 5` (`11 mod 25`) non-Wieferich `x_last` witnesses,
   `p = 3, M = 2` non-vacuity witness, and principal declaration `krasikov_covering_entropy_and_min_sum_shift_core`.**
-/

namespace CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore
open CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase

/-! ## 1. Exact & Cumulative Binomial Covering Pigeonhole Lower Bounds -/

lemma coprimeModP_card_eq {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (coprimeModP p M).card = (p - 1) * p ^ (M - 1) := by
  have heq : coprimeModP p M = (Finset.range (p ^ M)).filter (fun r => Nat.Coprime (p ^ M) r) := by
    ext r; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hlt, hnz⟩ => ⟨hlt, (hp.coprime_iff_not_dvd.mpr fun hd =>
      hnz (Nat.mod_eq_zero_of_dvd hd)).pow_left M⟩, fun ⟨hlt, hcop⟩ => ⟨hlt, fun hz => ?_⟩⟩
    have hpg : p ∣ Nat.gcd (p ^ M) r := Nat.dvd_gcd (dvd_pow_self p (by omega)) (Nat.dvd_of_mod_eq_zero hz)
    rw [hcop] at hpg; exact hp.not_dvd_one hpg
  rw [heq, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow hp (by omega), mul_comm]

theorem exact_covering_imp_card_le_choose {p M S : ℕ} (hM : 1 ≤ M)
    (hcov : coprimeModP p M ⊆ xSlice p M S) :
    (coprimeModP p M).card ≤ Nat.choose (S - 1) (M - 1) :=
  (Finset.card_le_card hcov).trans (xSlice_card_le_choose hM)

theorem cum_covering_imp_card_le_choose {p M S : ℕ} (hM : 1 ≤ M)
    (hcov : coprimeModP p M ⊆ cumXSlice p M S) :
    (coprimeModP p M).card ≤ Nat.choose S M :=
  (Finset.card_le_card hcov).trans (cumXSlice_card_le_choose hM)

/-! ## 2. Binomial Generating-Function Bounds & Exact Entropy Root `gammaBinom p` -/

theorem binom_genfun_upper_bound {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ k * (1 - x) ^ (n - k) * (Nat.choose n k : ℝ) ≤ 1 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsum : ∑ j ∈ Finset.range (n + 1), x ^ j * (1 - x) ^ (n - j) * (Nat.choose n j : ℝ) = 1 := by
    have hb := add_pow x (1 - x) n; rw [add_sub_cancel, one_pow] at hb; exact hb.symm
  exact (Finset.single_le_sum
    (f := fun j => x ^ j * (1 - x) ^ (n - j) * (Nat.choose n j : ℝ))
    (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hx0.le j) (pow_nonneg h1x.le (n - j)))
      (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq hsum

theorem binom_genfun_lower_bound {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    1 ≤ ((n + 1 : ℕ) : ℝ) *
      (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) *
        (Nat.choose n k : ℝ)) := by
  set x : ℝ := (k : ℝ) / (n : ℝ)
  set y : ℝ := ((n - k : ℕ) : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx_pos : 0 < x := div_pos (by exact_mod_cast hk0) hn_pos
  have hy_pos : 0 < y := div_pos (by exact_mod_cast (show 0 < n - k by omega)) hn_pos
  have hxy : x + y = 1 := by
    dsimp [x, y]; rw [← add_div, Nat.cast_sub hkn.le, add_sub_cancel, div_self hn_pos.ne']
  let term : ℕ → ℝ := fun j => x ^ j * y ^ (n - j) * (Nat.choose n j : ℝ)
  have hratio_id : ∀ j : ℕ, j < n →
      term (j + 1) * (((j + 1 : ℕ) : ℝ) * y) =
        x ^ j * y ^ (n - j) * (Nat.choose n j : ℝ) * (((n - j : ℕ) : ℝ) * x) := fun j hj => by
    have hch : (Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpow : x ^ (j + 1) * y ^ (n - (j + 1)) * y = x ^ j * y ^ (n - j) * x := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ, pow_succ]; ring
    calc term (j + 1) * (((j + 1 : ℕ) : ℝ) * y)
        = (x ^ (j + 1) * y ^ (n - (j + 1)) * y) *
            ((Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by dsimp [term]; ring
      _ = (x ^ j * y ^ (n - j) * x) * ((Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ)) := by
            rw [hpow, hch]
      _ = _ := by ring
  have hstep_le : ∀ j : ℕ, j < k → term j ≤ term (j + 1) := fun j hj => by
    have hcmp : ((j + 1 : ℕ) : ℝ) * y ≤ ((n - j : ℕ) : ℝ) * x := by
      dsimp [x, y]; rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
      exact_mod_cast (by
        have h12 := Nat.mul_le_mul (show j + 1 ≤ k from hj) (show n - k ≤ n - j by omega)
        rwa [mul_comm k (n - j)] at h12 : (j + 1) * (n - k) ≤ (n - j) * k)
    exact le_of_mul_le_mul_right (by
      rw [hratio_id j (by omega)]
      exact mul_le_mul_of_nonneg_left hcmp (by positivity)) (mul_pos (by positivity) hy_pos)
  have hstep_ge : ∀ j : ℕ, k ≤ j → j < n → term (j + 1) ≤ term j := fun j hj1 hjn => by
    have hcmp : ((n - j : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) * y := by
      dsimp [x, y]; rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
      exact_mod_cast (by
        have h12 := Nat.mul_le_mul (show n - j ≤ n - k by omega) (show k ≤ j + 1 by omega)
        rwa [mul_comm (n - k) (j + 1)] at h12 : (n - j) * k ≤ (j + 1) * (n - k))
    exact le_of_mul_le_mul_right (by
      rw [hratio_id j hjn]
      exact mul_le_mul_of_nonneg_left hcmp (by positivity)) (mul_pos (by positivity) hy_pos)
  have hmax : ∀ j ∈ Finset.range (n + 1), term j ≤ term k := fun j hj => by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle : j ≤ k
    · have hdown : ∀ t : ℕ, j + t ≤ k → term j ≤ term (j + t) := fun t => by
        induction t with
        | zero => intro _; simp
        | succ t ih => intro h; exact (ih (by omega)).trans (hstep_le (j + t) (by omega))
      simpa [Nat.add_sub_of_le hle] using hdown (k - j) (by omega)
    · have hup : ∀ t : ℕ, k + t ≤ n → term (k + t) ≤ term k := fun t => by
        induction t with
        | zero => intro _; simp
        | succ t ih => intro h; exact (hstep_ge (k + t) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le (show k ≤ j by omega)] using hup (j - k) (by omega)
  have hsum : ∑ j ∈ Finset.range (n + 1), term j = 1 := by
    have hb := add_pow x y n; rw [hxy, one_pow] at hb; exact hb.symm
  have hbd := Finset.sum_le_sum hmax
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbd
  rwa [hsum] at hbd

/-- Binary-entropy covering function `H_binom(s) = s log s - (s - 1) log (s - 1)` on `s > 1`. -/
def binomEntropy (s : ℝ) : ℝ := s * Real.log s - (s - 1) * Real.log (s - 1)

private lemma binomEntropy_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt binomEntropy (Real.log (s / (s - 1))) s := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log s + s * s⁻¹) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_log hs_pos.ne')
  have hsub_d : HasDerivAt (fun t : ℝ => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hlog_sub : HasDerivAt (fun t : ℝ => Real.log (t - 1)) ((s - 1)⁻¹ * 1) s :=
    HasDerivAt.comp s (Real.hasDerivAt_log hs1_pos.ne') hsub_d
  have h2 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (t - 1))
      (1 * Real.log (s - 1) + (s - 1) * ((s - 1)⁻¹ * 1)) s := hsub_d.mul hlog_sub
  have hval : 1 * Real.log s + s * s⁻¹ - (1 * Real.log (s - 1) + (s - 1) * ((s - 1)⁻¹ * 1)) =
      Real.log (s / (s - 1)) := by
    rw [mul_inv_cancel₀ hs_pos.ne', mul_one, mul_inv_cancel₀ hs1_pos.ne',
        Real.log_div hs_pos.ne' hs1_pos.ne']; ring
  exact hval ▸ h1.sub h2

lemma binomEntropy_strictMonoOn : StrictMonoOn binomEntropy (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun s hs => (binomEntropy_hasDerivAt hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ioi] at hs; rw [(binomEntropy_hasDerivAt hs).deriv]
  exact Real.log_pos (by rw [one_lt_div (by linarith [Set.mem_Ioi.mp hs])]; linarith [Set.mem_Ioi.mp hs])

lemma binomEntropy_continuousOn : ContinuousOn binomEntropy (Set.Ioi 1) :=
  fun _ hs => (binomEntropy_hasDerivAt hs).continuousAt.continuousWithinAt

lemma binomEntropy_existsUnique_root {p : ℕ} (hp : 2 ≤ p) :
    ∃! s : ℝ, 1 < s ∧ binomEntropy s = Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlim_low : Tendsto binomEntropy (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => s * Real.log s) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have hc := (Real.continuous_mul_log.tendsto 1).mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Ioi 1))
      simpa [Real.log_one] using hc
    have h2 : Tendsto (fun s : ℝ => (s - 1) * Real.log (s - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have hsub : Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((by simpa using (continuous_sub_right (1 : ℝ)).tendsto (1 : ℝ) :
            Tendsto (fun s : ℝ => s - 1) (nhds 1) (nhds 0)).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with s hs
              exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs)))
      have hml : Tendsto (fun u : ℝ => u * Real.log u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      exact hml.comp hsub
    change Tendsto (fun s : ℝ => s * Real.log s - (s - 1) * Real.log (s - 1)) _ _
    simpa using h1.sub h2
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot (le_refl (1 : ℝ))
  have ha_ev : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      s ∈ Set.Ioi (1 : ℝ) ∧ binomEntropy s < Real.log (p : ℝ) :=
    Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, hlim_low.eventually (gt_mem_nhds hlog_pos)⟩
  obtain ⟨a, ha_gt, ha_lt⟩ := ha_ev.exists
  set b : ℝ := (p : ℝ) + 1
  have hb_gt1 : 1 < b := by dsimp [b]; linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
  have hb_ge : Real.log (p : ℝ) ≤ binomEntropy b := by
    have h1 : Real.log (b - 1) < Real.log b := Real.log_lt_log (by linarith) (by linarith)
    have hpb : Real.log (p : ℝ) < Real.log b := Real.log_lt_log hp_pos (by dsimp [b]; linarith)
    dsimp [binomEntropy]; nlinarith
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt
    linarith [binomEntropy_strictMonoOn (Set.mem_Ioi.mpr hb_gt1) ha_gt hlt]
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hab
    (binomEntropy_continuousOn.mono fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le (Set.mem_Ioi.mp ha_gt) ht.1))
    ⟨ha_lt.le, hb_ge⟩
  have hs_gt : 1 < s := lt_of_lt_of_le (Set.mem_Ioi.mp ha_gt) hs_mem.1
  exact ⟨s, ⟨hs_gt, hs_eq⟩, fun _ ⟨ht_gt, ht_eq⟩ =>
    binomEntropy_strictMonoOn.injOn ht_gt hs_gt (ht_eq.trans hs_eq.symm)⟩

/-- Unique root `gammaBinom p > 1` solving `s log s - (s - 1) log (s - 1) = log p`
(`1.6417941208...` for `p = 3`, `2.3621343278...` for `p = 5`). -/
def gammaBinom (p : ℕ) : ℝ :=
  if h : 2 ≤ p then (binomEntropy_existsUnique_root h).choose else 1

lemma gammaBinom_spec {p : ℕ} (hp : 2 ≤ p) :
    1 < gammaBinom p ∧ binomEntropy (gammaBinom p) = Real.log (p : ℝ) := by
  have heq : gammaBinom p = (binomEntropy_existsUnique_root hp).choose := by
    unfold gammaBinom; exact dite_eq_left hp
  rw [heq]; exact (binomEntropy_existsUnique_root hp).choose_spec.1

lemma lt_gammaBinom_iff {p : ℕ} {s : ℝ} (hp : 2 ≤ p) (hs : 1 < s) :
    s < gammaBinom p ↔ binomEntropy s < Real.log (p : ℝ) := by
  have ⟨hg_gt, hg_eq⟩ := gammaBinom_spec hp
  conv_rhs => rw [← hg_eq]
  exact (binomEntropy_strictMonoOn.lt_iff_lt hs hg_gt).symm

lemma gammaBinom_lt_iff {p : ℕ} {s : ℝ} (hp : 2 ≤ p) (hs : 1 < s) :
    gammaBinom p < s ↔ Real.log (p : ℝ) < binomEntropy s := by
  have ⟨hg_gt, hg_eq⟩ := gammaBinom_spec hp
  conv_rhs => rw [← hg_eq]
  exact (binomEntropy_strictMonoOn.lt_iff_lt hg_gt hs).symm

/-- Exact non-asymptotic exact-slice covering floor (all `p ≥ 3`, `M ≥ 1`, `S ≥ M`):
`(p - 1) * p^(M - 1) ≤ Nat.choose (S - 1) (M - 1) → gammaBinom p * (M - 1) + 1 < S`. -/
theorem exact_choose_ge_imp_gammaBinom_bound {p M S : ℕ}
    (hp : 3 ≤ p) (hM : 1 ≤ M) (hMS : M ≤ S)
    (hch : (p - 1) * p ^ (M - 1) ≤ Nat.choose (S - 1) (M - 1)) :
    gammaBinom p * ((M - 1 : ℕ) : ℝ) + 1 < (S : ℝ) := by
  set γ := gammaBinom p
  have ⟨hγ_gt, hγ_eq⟩ := gammaBinom_spec (by omega : 2 ≤ p)
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  set x : ℝ := γ⁻¹
  have hx0 : 0 < x := inv_pos.mpr hγ_pos
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hγ_gt
  have h1x : 1 - x = (γ - 1) / γ := by dsimp [x]; field_simp [hγ_pos.ne']
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hgen := binom_genfun_upper_bound (n := S - 1) (k := M - 1) (by omega) hx0 hx1
  rw [show S - 1 - (M - 1) = S - M by omega] at hgen
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hprod_le : x ^ (M - 1) * (1 - x) ^ (S - M) * (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hch) (by positivity)).trans hgen
  have hl := Real.log_le_log (by positivity) hprod_le
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have hlog_px : Real.log (p : ℝ) + Real.log x = -((γ - 1) * Real.log (1 - x)) := by
    dsimp [binomEntropy] at hγ_eq
    rw [show Real.log x = -Real.log γ by dsimp [x]; exact Real.log_inv γ,
        h1x, Real.log_div hγ1_pos.ne' hγ_pos.ne', ← hγ_eq]; ring
  have hneg_log : Real.log (1 - x) < 0 := Real.log_neg h1x_pos (by linarith)
  have hlog_p1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p - 1 by omega))
  have hdiff_pos : 0 < ((S - M : ℕ) : ℝ) - (γ - 1) * ((M - 1 : ℕ) : ℝ) := by
    nlinarith [show ((M - 1 : ℕ) : ℝ) * (Real.log (p : ℝ) + Real.log x) =
      -((M - 1 : ℕ) : ℝ) * (γ - 1) * Real.log (1 - x) by rw [hlog_px]; ring]
  rw [Nat.cast_sub hMS] at hdiff_pos
  rw [Nat.cast_sub hM, Nat.cast_one] at hdiff_pos ⊢; linarith

/-- Cumulative covering entropy floor (all `p ≥ 3`, `M ≥ 1`, `S ≥ M`). -/
theorem cum_choose_ge_imp_gammaBinom_bound {p M S : ℕ}
    (hp : 3 ≤ p) (hM : 1 ≤ M) (hMS : M ≤ S)
    (hch : (p - 1) * p ^ (M - 1) ≤ Nat.choose S M) :
    gammaBinom p * (M : ℝ) -
      Real.log ((p : ℝ) * gammaBinom p / ((p - 1 : ℕ) : ℝ)) /
        Real.log (gammaBinom p / (gammaBinom p - 1)) ≤ (S : ℝ) := by
  set γ := gammaBinom p
  have ⟨hγ_gt, hγ_eq⟩ := gammaBinom_spec (by omega : 2 ≤ p)
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  set x : ℝ := γ⁻¹
  have hx0 : 0 < x := inv_pos.mpr hγ_pos
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hγ_gt
  have h1x : 1 - x = (γ - 1) / γ := by dsimp [x]; field_simp [hγ_pos.ne']
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hprod_le : x ^ M * (1 - x) ^ (S - M) * (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hch) (by positivity)).trans
      (binom_genfun_upper_bound hMS hx0 hx1)
  have hl := Real.log_le_log (by positivity) hprod_le
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hM, Nat.cast_one, Nat.cast_sub hMS] at hl
  have hlog_px : Real.log (p : ℝ) + Real.log x = (γ - 1) * Real.log (γ / (γ - 1)) := by
    dsimp [binomEntropy] at hγ_eq
    rw [show Real.log x = -Real.log γ by dsimp [x]; exact Real.log_inv γ,
        Real.log_div hγ_pos.ne' hγ1_pos.ne', ← hγ_eq]; ring
  have hlog_1x : Real.log (1 - x) = -Real.log (γ / (γ - 1)) := by
    rw [h1x, Real.log_div hγ1_pos.ne' hγ_pos.ne', Real.log_div hγ_pos.ne' hγ1_pos.ne']; ring
  have hlog_c : Real.log ((p : ℝ) * γ / ((p - 1 : ℕ) : ℝ)) =
      Real.log (p : ℝ) + Real.log γ - Real.log ((p - 1 : ℕ) : ℝ) := by
    rw [Real.log_div (by positivity) hp1_pos.ne', Real.log_mul hp_pos.ne' hγ_pos.ne']
  have hlog_γ_pos : 0 < Real.log γ := Real.log_pos hγ_gt
  have hden_pos : 0 < Real.log (γ / (γ - 1)) :=
    Real.log_pos (by rw [one_lt_div hγ1_pos]; linarith)
  rw [hlog_1x] at hl
  have hstep : (γ * (M : ℝ) - (S : ℝ)) * Real.log (γ / (γ - 1)) ≤
      Real.log ((p : ℝ) * γ / ((p - 1 : ℕ) : ℝ)) := by
    have hmid : (M : ℝ) * (Real.log (p : ℝ) + Real.log x) =
        (M : ℝ) * (γ - 1) * Real.log (γ / (γ - 1)) := by rw [hlog_px]; ring
    rw [hlog_c]; linarith
  have hdiv : γ * (M : ℝ) - (S : ℝ) ≤
      Real.log ((p : ℝ) * γ / ((p - 1 : ℕ) : ℝ)) / Real.log (γ / (γ - 1)) :=
    (le_div_iff₀ hden_pos).mpr hstep
  linarith

/-! ## 3. Certified Rational Brackets (`p = 3`: `(1.64, 1.70)`, `p = 5`: `(2.36, 2.40)`) & Sharpness -/

private lemma rat_entropy_log_cmp {num den : ℕ} (hden : 0 < den) (hgt : den < num) :
    ((den : ℝ) * binomEntropy ((num : ℝ) / (den : ℝ)) =
      Real.log ((num : ℝ) ^ num) - Real.log (((num - den : ℕ) : ℝ) ^ (num - den) * (den : ℝ) ^ den)) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnum_r : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (show 0 < num by omega)
  have hdiff_r : (0 : ℝ) < ((num - den : ℕ) : ℝ) := by exact_mod_cast (show 0 < num - den by omega)
  have hsub : (num : ℝ) / (den : ℝ) - 1 = ((num - den : ℕ) : ℝ) / (den : ℝ) := by
    rw [Nat.cast_sub hgt.le]; field_simp [hden_r.ne']
  dsimp [binomEntropy]
  rw [hsub, Real.log_div hnum_r.ne' hden_r.ne', Real.log_div hdiff_r.ne' hden_r.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  field_simp [hden_r.ne']; rw [Nat.cast_sub hgt.le]; ring

/-- **Certified rational brackets for `p = 3` and `p = 5`**
(exact roots `1.6417941208...` and `2.3621343278...`, strictly below the superseded `1.78`/`2.65` estimates). -/
theorem gammaBinom_p3_p5_certified_brackets :
    (41 / 25 : ℝ) < gammaBinom 3 ∧ gammaBinom 3 < (17 / 10 : ℝ) ∧
    (59 / 25 : ℝ) < gammaBinom 5 ∧ gammaBinom 5 < (12 / 5 : ℝ) := by
  have mk_lo : ∀ {p num den : ℕ}, 2 ≤ p → 0 < den → den < num →
      num ^ num < p ^ den * (num - den) ^ (num - den) * den ^ den →
      ((num : ℝ) / (den : ℝ)) < gammaBinom p := fun {p num den} hp hd hg hpow => by
    have hdr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
    have hdiff : (0 : ℝ) < ((num - den : ℕ) : ℝ) := by exact_mod_cast (show 0 < num - den by omega)
    have hnum : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (show 0 < num by omega)
    refine (lt_gammaBinom_iff hp ((one_lt_div hdr).mpr (by exact_mod_cast hg))).mpr ?_
    have hmul_lt : (num : ℝ) ^ num <
        (p : ℝ) ^ den * (((num - den : ℕ) : ℝ) ^ (num - den) * (den : ℝ) ^ den) := by
      have : num ^ num < p ^ den * ((num - den) ^ (num - den) * den ^ den) := by
        rwa [← mul_assoc]
      exact_mod_cast this
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (num : ℝ) ^ num) hmul_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (p : ℝ) den] at hl
    exact lt_of_mul_lt_mul_left (by rw [rat_entropy_log_cmp hd hg]; linarith) hdr.le
  have mk_hi : ∀ {p num den : ℕ}, 2 ≤ p → 0 < den → den < num →
      p ^ den * (num - den) ^ (num - den) * den ^ den < num ^ num →
      gammaBinom p < ((num : ℝ) / (den : ℝ)) := fun {p num den} hp hd hg hpow => by
    have hdr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
    have hdiff : (0 : ℝ) < ((num - den : ℕ) : ℝ) := by exact_mod_cast (show 0 < num - den by omega)
    have hnum : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (show 0 < num by omega)
    refine (gammaBinom_lt_iff hp ((one_lt_div hdr).mpr (by exact_mod_cast hg))).mpr ?_
    have hmul_lt : (p : ℝ) ^ den * (((num - den : ℕ) : ℝ) ^ (num - den) * (den : ℝ) ^ den) <
        (num : ℝ) ^ num := by
      have : p ^ den * ((num - den) ^ (num - den) * den ^ den) < num ^ num := by
        rwa [← mul_assoc]
      exact_mod_cast this
    have hl := Real.log_lt_log (by positivity :
        (0 : ℝ) < (p : ℝ) ^ den * (((num - den : ℕ) : ℝ) ^ (num - den) * (den : ℝ) ^ den)) hmul_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (p : ℝ) den] at hl
    exact lt_of_mul_lt_mul_left (by rw [rat_entropy_log_cmp hd hg]; linarith) hdr.le
  exact ⟨by simpa using mk_lo (p := 3) (num := 41) (den := 25) (by decide) (by decide) (by decide) (by norm_num),
         by simpa using mk_hi (p := 3) (num := 17) (den := 10) (by decide) (by decide) (by decide) (by norm_num),
         by simpa using mk_lo (p := 5) (num := 59) (den := 25) (by decide) (by decide) (by decide) (by norm_num),
         by simpa using mk_hi (p := 5) (num := 12) (den := 5) (by decide) (by decide) (by decide) (by norm_num)⟩

/-- Direct pure-`Nat` power-certificate covering lower bounds (`> 41/25 = 1.64` for `p = 3` and
`> 59/25 = 2.36` for `p = 5`), requiring zero `Real.log` calls. -/
theorem p3_p5_pure_nat_covering_lower_bounds {M S : ℕ} (hM : 1 ≤ M) (hMS : M ≤ S) :
    (2 * 3 ^ (M - 1) ≤ Nat.choose (S - 1) (M - 1) → 16 * (M - 1) < 25 * (S - M)) ∧
    (4 * 5 ^ (M - 1) ≤ Nat.choose (S - 1) (M - 1) → 34 * (M - 1) < 25 * (S - M)) := by
  have helper : ∀ (p a b q r : ℕ), 3 ≤ p → 0 < a → a < b → 0 < q →
      b ^ (q + r) < p ^ q * a ^ q * (b - a) ^ r →
      (p - 1) * p ^ (M - 1) ≤ Nat.choose (S - 1) (M - 1) → r * (M - 1) < q * (S - M) := by
    intro p a b q r hp ha hab hq hcert hch
    have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hba_r : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
    have hgen := binom_genfun_upper_bound (n := S - 1) (k := M - 1) (by omega)
      (div_pos ha_r hb_r) ((div_lt_one hb_r).mpr (by exact_mod_cast hab))
    rw [show S - 1 - (M - 1) = S - M by omega,
        show 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) by
          rw [Nat.cast_sub hab.le]; field_simp [hb_r.ne']] at hgen
    have hp1_gt : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < p - 1 by omega)
    have hch_r : ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1) ≤ (Nat.choose (S - 1) (M - 1) : ℝ) := by
      exact_mod_cast hch
    have hmul_le : ((a : ℝ) / (b : ℝ)) ^ (M - 1) * (((b - a : ℕ) : ℝ) / (b : ℝ)) ^ (S - M) *
        ((p : ℝ) ^ (M - 1)) < 1 := by
      have hpos_p : (0 : ℝ) < (p : ℝ) ^ (M - 1) := by positivity
      have hpos_xy : 0 < ((a : ℝ) / (b : ℝ)) ^ (M - 1) * (((b - a : ℕ) : ℝ) / (b : ℝ)) ^ (S - M) := by
        positivity
      have h1 : ((a : ℝ) / (b : ℝ)) ^ (M - 1) * (((b - a : ℕ) : ℝ) / (b : ℝ)) ^ (S - M) *
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (M - 1)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hch_r hpos_xy.le).trans hgen
      nlinarith
    have hnat_lt : p ^ (M - 1) * a ^ (M - 1) * (b - a) ^ (S - M) < b ^ ((M - 1) + (S - M)) := by
      have hrew : ((a : ℝ) / (b : ℝ)) ^ (M - 1) * (((b - a : ℕ) : ℝ) / (b : ℝ)) ^ (S - M) *
          ((p : ℝ) ^ (M - 1)) =
          ((p : ℝ) ^ (M - 1) * (a : ℝ) ^ (M - 1) * ((b - a : ℕ) : ℝ) ^ (S - M)) /
            ((b : ℝ) ^ ((M - 1) + (S - M))) := by rw [div_pow, div_pow, pow_add]; ring
      rw [hrew, div_lt_one (by positivity : (0 : ℝ) < (b : ℝ) ^ ((M - 1) + (S - M)))] at hmul_le
      exact_mod_cast hmul_le
    by_contra hge; push Not at hge
    have hM1_ne : M - 1 ≠ 0 := by
      intro h0; rw [h0] at hge hnat_lt; simp only [mul_zero, Nat.le_zero] at hge
      have hsm0 : S - M = 0 := (Nat.mul_eq_zero.mp hge).resolve_left hq.ne'
      simp [hsm0] at hnat_lt
    set Δ : ℕ := r * (M - 1) - q * (S - M)
    have h1 : b ^ ((q + r) * (M - 1)) < (p ^ q * a ^ q * (b - a) ^ r) ^ (M - 1) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hcert hM1_ne
    have h2 : (p ^ q * a ^ q * (b - a) ^ r) ^ (M - 1) =
        (p ^ (M - 1) * a ^ (M - 1) * (b - a) ^ (S - M)) ^ q * (b - a) ^ Δ := by
      simp only [mul_pow, ← pow_mul, mul_assoc]
      rw [show q * (M - 1) = (M - 1) * q by ring,
          show r * (M - 1) = (S - M) * q + Δ by rw [mul_comm (S - M) q]; omega, pow_add]
    have h3 : (p ^ (M - 1) * a ^ (M - 1) * (b - a) ^ (S - M)) ^ q * (b - a) ^ Δ ≤
        b ^ (((M - 1) + (S - M)) * q) * b ^ Δ := by
      rw [pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hnat_lt.le q) (Nat.pow_le_pow_left (by omega) Δ)
    have h4 : b ^ (((M - 1) + (S - M)) * q) * b ^ Δ = b ^ ((q + r) * (M - 1)) := by
      rw [← pow_add]; congr 1
      have : ((M - 1) + (S - M)) * q + Δ = q * (M - 1) + r * (M - 1) := by
        have hqsm : (S - M) * q + Δ = r * (M - 1) := by rw [mul_comm (S - M) q]; omega
        linarith
      linarith
    omega
  exact ⟨helper 3 3 5 25 16 (by decide) (by decide) (by decide) (by decide) (by norm_num),
         helper 5 3 7 25 34 (by decide) (by decide) (by decide) (by decide) (by norm_num)⟩

private lemma eventual_binom_sharpness_ray {p k_step s_step : ℕ}
    (hp_prime : p.Prime) (hp : 3 ≤ p) (hk : 0 < k_step) (hks : k_step < s_step)
    (hpow : p ^ k_step * k_step ^ k_step * (s_step - k_step) ^ (s_step - k_step) < s_step ^ s_step) :
    ∀ᶠ t : ℕ in atTop,
      (coprimeModP p (k_step * t + 1)).card ≤ Nat.choose (s_step * t) (k_step * t) := by
  set num : ℝ := (s_step : ℝ) ^ s_step
  set den : ℝ := (p : ℝ) ^ k_step * (k_step : ℝ) ^ k_step * ((s_step - k_step : ℕ) : ℝ) ^ (s_step - k_step)
  have hden_pos : 0 < den := by
    have : (0 : ℝ) < ((s_step - k_step : ℕ) : ℝ) := by exact_mod_cast (show 0 < s_step - k_step by omega)
    positivity
  have hr_gt1 : 1 < num / den := by rw [one_lt_div hden_pos]; dsimp [den, num]; exact_mod_cast hpow
  set eps : ℝ := num / den - 1
  have heps_pos : 0 < eps := sub_pos.mpr hr_gt1
  have hbern : ∀ t : ℕ, 1 + (t : ℝ) * eps + ((t : ℝ) * ((t : ℝ) - 1) / 2) * eps ^ 2 ≤
      (num / den) ^ t := fun t => by
    rw [show num / den = 1 + eps by dsimp [eps]; ring]
    induction t with
    | zero => norm_num
    | succ t ih =>
        have hnn : 0 ≤ (t : ℝ) * ((t : ℝ) - 1) / 2 * eps ^ 3 := by
          by_cases ht0 : t = 0
          · subst ht0; simp
          · have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
            positivity
        have hstep : 1 + ((t + 1 : ℕ) : ℝ) * eps +
            (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1) / 2) * eps ^ 2 ≤
            (1 + (t : ℝ) * eps + ((t : ℝ) * ((t : ℝ) - 1) / 2) * eps ^ 2) * (1 + eps) := by
          push_cast; nlinarith
        exact hstep.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith))
  obtain ⟨T, hT2⟩ := exists_nat_ge (((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) + 1) * 4 / eps ^ 2)
  filter_upwards [eventually_ge_atTop (max T 2)] with t ht
  have ht1 : 1 ≤ t := le_trans (by decide : 1 ≤ 2) ((le_max_right T 2).trans ht)
  have htT : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_max_left T 2).trans ht
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_max_right T 2).trans ht
  have hdom : ((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) * (t : ℝ) + 1) ≤ (num / den) ^ t := by
    have h1 : (s_step : ℝ) * (t : ℝ) + 1 ≤ ((s_step : ℝ) + 1) * (t : ℝ) := by nlinarith
    have h3 : ((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) + 1) * 4 ≤ (t : ℝ) * eps ^ 2 :=
      (div_le_iff₀ (pow_pos heps_pos 2)).mp (hT2.trans htT)
    have h4 : ((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) + 1) * (t : ℝ) ≤
        ((t : ℝ) * ((t : ℝ) / 2) / 2) * eps ^ 2 := by nlinarith
    have h5 : ((t : ℝ) * ((t : ℝ) / 2) / 2) * eps ^ 2 ≤
        ((t : ℝ) * ((t : ℝ) - 1) / 2) * eps ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg eps)
    have h0 : ((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) * (t : ℝ) + 1) ≤
        ((p - 1 : ℕ) : ℝ) * ((s_step : ℝ) + 1) * (t : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith [hbern t, h0.trans (h4.trans h5), mul_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ)) heps_pos.le]
  rw [coprimeModP_card_eq hp_prime (by omega)]
  have hlb := binom_genfun_lower_bound (Nat.mul_pos hk ht1) (Nat.mul_lt_mul_of_pos_right hks ht1)
  rw [(Nat.sub_mul s_step k_step t).symm] at hlb
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hratio : ((k_step * t : ℕ) : ℝ) / ((s_step * t : ℕ) : ℝ) = (k_step : ℝ) / (s_step : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ ht_ne]
  have hratio2 : (((s_step - k_step) * t : ℕ) : ℝ) / ((s_step * t : ℕ) : ℝ) =
      ((s_step - k_step : ℕ) : ℝ) / (s_step : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ ht_ne]
  rw [hratio, hratio2, div_pow, div_pow, pow_mul, pow_mul] at hlb
  have hs_pos : (0 : ℝ) < (s_step : ℝ) := by exact_mod_cast (show 0 < s_step by omega)
  have hsk_pos : (0 : ℝ) < ((s_step - k_step : ℕ) : ℝ) := by exact_mod_cast (show 0 < s_step - k_step by omega)
  set D : ℝ := ((k_step : ℝ) ^ k_step) ^ t * (((s_step - k_step : ℕ) : ℝ) ^ (s_step - k_step)) ^ t
  set N : ℝ := (s_step : ℝ) ^ (s_step * t)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hlb' : 1 ≤ ((s_step * t + 1 : ℕ) : ℝ) * (D / N * (Nat.choose (s_step * t) (k_step * t) : ℝ)) := by
    have hcomb : (((k_step : ℝ) ^ k_step) ^ t / ((s_step : ℝ) ^ k_step) ^ t) *
        ((((s_step - k_step : ℕ) : ℝ) ^ (s_step - k_step)) ^ t / ((s_step : ℝ) ^ (s_step - k_step)) ^ t) =
        D / N := by
      dsimp [D, N]
      rw [div_mul_div_comm, ← mul_pow ((s_step : ℝ) ^ k_step),
          ← pow_add, show k_step + (s_step - k_step) = s_step by omega, pow_mul]
    calc 1 ≤ _ := hlb
      _ = _ := by rw [← hcomb]; ring
  have hmul_pow : (num / den) ^ t * (p : ℝ) ^ (k_step * t) = N / D := by
    dsimp [num, den, N, D]
    have hdp : ((p : ℝ) ^ k_step) ^ t ≠ 0 := by positivity
    have hdk : ((k_step : ℝ) ^ k_step) ^ t ≠ 0 := by positivity
    have hds : (((s_step - k_step : ℕ) : ℝ) ^ (s_step - k_step)) ^ t ≠ 0 := by positivity
    rw [pow_mul (p : ℝ), div_pow, mul_pow, mul_pow, ← pow_mul]; field_simp [hdp, hdk, hds]
  have hr_eq : ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (k_step * t) ≤ (Nat.choose (s_step * t) (k_step * t) : ℝ) := by
    have h1 : ((p - 1 : ℕ) : ℝ) * ((s_step * t + 1 : ℕ) : ℝ) * (p : ℝ) ^ (k_step * t) ≤ N / D := by
      have h := mul_le_mul_of_nonneg_right hdom (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (k_step * t))
      rw [hmul_pow] at h; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
    have h1' : ((s_step * t + 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (k_step * t)) ≤ N / D := by
      linarith [h1]
    have h2 : N / D ≤ ((s_step * t + 1 : ℕ) : ℝ) * (Nat.choose (s_step * t) (k_step * t) : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hlb' (div_nonneg hN_pos.le hD_pos.le)
      have hc : D / N * (N / D) = 1 := by field_simp [hN_pos.ne', hD_pos.ne']
      calc N / D = 1 * (N / D) := (one_mul _).symm
        _ ≤ _ := h
        _ = ((s_step * t + 1 : ℕ) : ℝ) * (D / N * (N / D)) * (Nat.choose (s_step * t) (k_step * t) : ℝ) := by ring
        _ = _ := by rw [hc]; ring
    exact le_of_mul_le_mul_left (h1'.trans h2) (by positivity)
  simp only [Nat.add_sub_cancel]; exact_mod_cast hr_eq

/-- Eventual finite-`M` sharpness witnesses refuting the superseded `1.78` and `2.65` bounds
(`S / M < 1.70 < 1.78` for `p = 3`; `S / M < 2.40 < 2.45 < 2.65` for `p = 5`). -/
theorem p3_p5_eventual_binom_sharpness :
    (∀ᶠ t : ℕ in atTop,
      (coprimeModP 3 (10 * t + 1)).card ≤ Nat.choose (17 * t) (10 * t) ∧
      ((17 * t + 1 : ℕ) : ℝ) / ((10 * t + 1 : ℕ) : ℝ) < (17 / 10 : ℝ)) ∧
    (∀ᶠ t : ℕ in atTop,
      (coprimeModP 5 (5 * t + 1)).card ≤ Nat.choose (12 * t) (5 * t) ∧
      ((12 * t + 1 : ℕ) : ℝ) / ((5 * t + 1 : ℕ) : ℝ) < (12 / 5 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventual_binom_sharpness_ray (p := 3) (k_step := 10) (s_step := 17)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)] with t ht
    exact ⟨ht, by rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]; push_cast; linarith⟩
  · filter_upwards [eventual_binom_sharpness_ray (p := 5) (k_step := 5) (s_step := 12)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)] with t ht
    exact ⟨ht, by rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]; push_cast; linarith⟩

/-! ## 4. Certified `p = 3, 5` Non-Wieferich `x_last` Witnesses & `SB #680` Integration -/

/-- Certified `p = 3` (`x ≡ 7 mod 9`) and `p = 5` (`x ≡ 11 mod 25`) `x_last` witness theorem,
plugging directly into `SB #680`. -/
theorem p3_p5_xLast_mod_p_sq_witnesses {M : ℕ} {α : ℝ} (hα : 0 < α) :
    (∀ x ∈ coprimeModP 3 (1 + M + 1), x % 9 = 7 →
      x ∈ entryBand 3 1 (1 + M + 1) ∧
      mul2PowP 3 (1 + M + 1) 1 x ∈ exitBand 3 1 (1 + M + 1) ∧
      mul2PowP 3 (1 + M + 1) 1 x ∉ oddChildLevel2Shell 3 1 (1 + M) ∧
      mul2PowP 3 (1 + M + 1) 3 x ∈ oddChildLevel2Shell 3 1 (1 + M) ∧
      statSyracuseDensity 3 1 α (M + 1) x =
        (2 : ℝ) ^ (-(3 : ℝ) * α) *
          statSyracuseDensity 3 1 α (M + 1) (mul2PowP 3 (1 + M + 1) 3 x)) ∧
    (∀ x ∈ coprimeModP 5 (1 + M + 1), x % 25 = 11 →
      x ∈ entryBand 5 1 (1 + M + 1) ∧
      mul2PowP 5 (1 + M + 1) 3 x ∈ exitBand 5 1 (1 + M + 1) ∧
      mul2PowP 5 (1 + M + 1) 3 x ∉ oddChildLevel2Shell 5 1 (1 + M) ∧
      mul2PowP 5 (1 + M + 1) 7 x ∈ oddChildLevel2Shell 5 1 (1 + M) ∧
      statSyracuseDensity 5 1 α (M + 1) x =
        (2 : ℝ) ^ (-(7 : ℝ) * α) *
          statSyracuseDensity 5 1 α (M + 1) (mul2PowP 5 (1 + M + 1) 7 x)) := by
  refine ⟨fun x hx hmod => ?_, fun x hx hmod => ?_⟩
  · have hx9 : (x : ℤ) ≡ 7 [ZMOD 9] := by
      have hm := (Int.mod_modEq (x : ℤ) 9).symm
      have hc : (x : ℤ) % 9 = 7 := by exact_mod_cast hmod
      rwa [hc] at hm
    have hsq : (2 : ℤ) ^ orderOf (2 : ZMod 3) * (x : ℤ) ≡ 1 [ZMOD ((3 ^ 2 : ℕ) : ℤ)] := by
      rw [orderOf_two_mod_three]; exact (hx9.mul_left 4).trans (by norm_num [Int.ModEq])
    have ha := nonWieferich_xLast_mod_p_sq_anatomy (p := 3) (M := M) (x := x) (α := α)
      (by decide) (by decide) hα (by rw [orderOf_two_mod_three]; norm_num [Int.ModEq]) hx hsq
    rw [orderOf_two_mod_three] at ha; norm_num at ha
    exact ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, by simpa [neg_mul] using ha.2.2.2.2.2.2⟩
  · have hx25 : (x : ℤ) ≡ 11 [ZMOD 25] := by
      have hm := (Int.mod_modEq (x : ℤ) 25).symm
      have hc : (x : ℤ) % 25 = 11 := by exact_mod_cast hmod
      rwa [hc] at hm
    have hsq : (2 : ℤ) ^ orderOf (2 : ZMod 5) * (x : ℤ) ≡ 1 [ZMOD ((5 ^ 2 : ℕ) : ℤ)] := by
      rw [orderOf_two_mod_five]; exact (hx25.mul_left 16).trans (by norm_num [Int.ModEq])
    have ha := nonWieferich_xLast_mod_p_sq_anatomy (p := 5) (M := M) (x := x) (α := α)
      (by decide) (by decide) hα (by rw [orderOf_two_mod_five]; norm_num [Int.ModEq]) hx hsq
    rw [orderOf_two_mod_five] at ha; norm_num at ha
    exact ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, by simpa [neg_mul] using ha.2.2.2.2.2.2⟩

/-- Non-vacuity `p = 3, M = 2` exact covering & `S_min_X` witness. -/
theorem p3_m2_xSlice_nonvacuity_witness :
    (coprimeModP 3 2).card = 6 ∧
    Nat.choose (7 - 1) (2 - 1) = 6 ∧
    4 ∈ coprimeModP 3 2 ∧
    (∃ h5 : ∃ S, 5 ∈ xSlice 3 2 S,
      ∃ h7 : ∃ S, 7 ∈ xSlice 3 2 S,
        sMinX 3 2 7 h7 = sMinX 3 2 5 h5 + 1) := by
  have h5_reach : ∃ S, 5 ∈ xSlice 3 2 S :=
    exists_xSlice_of_nonWieferich_primRoot (p := 3) (by decide) (by decide)
      orderOf_two_mod_three (by rw [orderOf_two_mod_three]; norm_num [Int.ModEq]) (by decide) 5 (by decide)
  have h7_mem : 7 ∈ coprimeModP 3 2 := by decide
  have h7_off : ¬ ((2 : ℤ) * (7 : ℤ) ≡ 1 [ZMOD (3 : ℤ)]) := by norm_num [Int.ModEq]
  have hmul : mul2PowP 3 2 1 7 = 5 := by decide
  have h5_reach' : ∃ S, mul2PowP 3 2 1 7 ∈ xSlice 3 2 S := by rwa [hmul]
  have hsh := sMinX_off_shell_shift (p := 3) (M := 2) (y := 7)
    (by decide) (by decide) (by decide) h7_mem h7_off h5_reach'
  refine ⟨by rw [coprimeModP_card_eq (by decide) (by decide)]; norm_num, by decide, by decide,
    h5_reach, (exists_xSlice_iff_mul2 (by decide) (by decide) (by decide) h7_mem h7_off).mpr h5_reach', ?_⟩
  rw [hsh]; congr 2

/-! ## 5. Principal Declaration (`SB #681`) -/

/-- **Principal Declaration (`SB #681`: `krasikov_covering_entropy_and_min_sum_shift_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) exact `S_min_X` halving-shift
identity, entry-band global-maximum confinement, non-Wieferich `mod p^2` `x_last` witness anatomy
(`p = 3` at `7 mod 9`, `p = 5` at `11 mod 25`) plugged into `SB #680`, exact and cumulative binomial
covering pigeonhole lower bounds, exact binary-entropy root `gammaBinom p`, certified rational
brackets `(1.64, 1.70)` (`p = 3`) and `(2.36, 2.40)` (`p = 5`) with pure-`Nat` power certificates
and eventual sharpness witnesses. -/
theorem krasikov_covering_entropy_and_min_sum_shift_core :
    (∀ {p M S y : ℕ}, p.Prime → p % 2 = 1 → 1 ≤ M → y ∈ coprimeModP p M →
      ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)]) →
      (y ∈ xSlice p M (S + 1) ↔ mul2PowP p M 1 y ∈ xSlice p M S)) ∧
    (∀ {p M y : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (hM : 1 ≤ M)
      (hy : y ∈ coprimeModP p M) (hoff : ¬ ((2 : ℤ) * (y : ℤ) ≡ 1 [ZMOD (p : ℤ)]))
      (hreach : ∃ S, mul2PowP p M 1 y ∈ xSlice p M S),
      sMinX p M y ((exists_xSlice_iff_mul2 hp ho hM hy hoff).mpr hreach) =
        sMinX p M (mul2PowP p M 1 y) hreach + 1) ∧
    (∀ {p M S : ℕ}, 1 ≤ M → coprimeModP p M ⊆ xSlice p M S →
      (coprimeModP p M).card ≤ Nat.choose (S - 1) (M - 1)) ∧
    (∀ {p M S : ℕ}, 1 ≤ M → coprimeModP p M ⊆ cumXSlice p M S →
      (coprimeModP p M).card ≤ Nat.choose S M) ∧
    (∀ {p M S : ℕ}, 3 ≤ p → 1 ≤ M → M ≤ S →
      (p - 1) * p ^ (M - 1) ≤ Nat.choose (S - 1) (M - 1) →
      gammaBinom p * ((M - 1 : ℕ) : ℝ) + 1 < (S : ℝ)) ∧
    ((41 / 25 : ℝ) < gammaBinom 3 ∧ gammaBinom 3 < (17 / 10 : ℝ) ∧
     (59 / 25 : ℝ) < gammaBinom 5 ∧ gammaBinom 5 < (12 / 5 : ℝ)) ∧
    (∀ {M : ℕ} {α : ℝ}, 0 < α →
      (∀ x ∈ coprimeModP 3 (1 + M + 1), x % 9 = 7 →
        x ∈ entryBand 3 1 (1 + M + 1) ∧
        mul2PowP 3 (1 + M + 1) 1 x ∉ oddChildLevel2Shell 3 1 (1 + M) ∧
        statSyracuseDensity 3 1 α (M + 1) x =
          (2 : ℝ) ^ (-(3 : ℝ) * α) *
            statSyracuseDensity 3 1 α (M + 1) (mul2PowP 3 (1 + M + 1) 3 x)) ∧
      (∀ x ∈ coprimeModP 5 (1 + M + 1), x % 25 = 11 →
        x ∈ entryBand 5 1 (1 + M + 1) ∧
        mul2PowP 5 (1 + M + 1) 3 x ∉ oddChildLevel2Shell 5 1 (1 + M) ∧
        statSyracuseDensity 5 1 α (M + 1) x =
          (2 : ℝ) ^ (-(7 : ℝ) * α) *
            statSyracuseDensity 5 1 α (M + 1) (mul2PowP 5 (1 + M + 1) 7 x))) ∧
    ((∀ᶠ t : ℕ in atTop,
        (coprimeModP 3 (10 * t + 1)).card ≤ Nat.choose (17 * t) (10 * t) ∧
        ((17 * t + 1 : ℕ) : ℝ) / ((10 * t + 1 : ℕ) : ℝ) < (17 / 10 : ℝ)) ∧
     (∀ᶠ t : ℕ in atTop,
        (coprimeModP 5 (5 * t + 1)).card ≤ Nat.choose (12 * t) (5 * t) ∧
        ((12 * t + 1 : ℕ) : ℝ) / ((5 * t + 1 : ℕ) : ℝ) < (12 / 5 : ℝ))) :=
  ⟨fun hp ho hM hy hoff => mem_xSlice_succ_iff_mul2 hp ho hM hy hoff,
   fun hp ho hM hy hoff hreach => sMinX_off_shell_shift hp ho hM hy hoff hreach,
   fun hM hcov => exact_covering_imp_card_le_choose hM hcov,
   fun hM hcov => cum_covering_imp_card_le_choose hM hcov,
   fun hp hM hMS hch => exact_choose_ge_imp_gammaBinom_bound hp hM hMS hch,
   gammaBinom_p3_p5_certified_brackets,
   fun hα =>
     let h := p3_p5_xLast_mod_p_sq_witnesses hα
     ⟨fun x hx hm => let r := h.1 x hx hm; ⟨r.1, r.2.2.1, r.2.2.2.2⟩,
      fun x hx hm => let r := h.2 x hx hm; ⟨r.1, r.2.2.1, r.2.2.2.2⟩⟩,
   p3_p5_eventual_binom_sharpness⟩

end

end CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore

-- APAF Bioinformatics | KrasikovCoveringEntropyAndMinSumShiftCore.lean | Approved | 2026-12-26
