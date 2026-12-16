/-
OpenAI Family 148 Multiscale Dyadic Distance-Band Pair Partition, Real-Dyadic Haar
& 2-Adic Bohr Rényi-2 Wavelet Martingales, Linear-Imbalance Discharge, and Automatic
Sub-Half M = (58 * K) / 100 AP Short-Window Disjointness (#449)
-/

import CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
import CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
import CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore

namespace CollatzAnalytic.OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

/-- Multiscale dyadic distance-band pair energy `B_ℓ^{dist}(U)` for distances
`2^{K + ℓ} ≤ |z(u) - z(v)| < 2^{K + ℓ + 1}`. -/
noncomputable def dyadicBandPairEnergy (K M A : ℕ) (U : Finset (Fin K → Bool)) (ℓ : ℕ) : ℕ :=
  {p ∈ U ×ˢ U |
    2 ^ (K + ℓ) ≤
        ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
          (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs ∧
      ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
          (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs < 2 ^ (K + ℓ + 1)}.card

/-- Real-dyadic Haar cell count at scale `0 ≤ m ≤ M` (`q ∈ range (2 ^ m)`). -/
noncomputable def haarCellCount (K M A : ℕ) (U : Finset (Fin K → Bool)) (m q : ℕ) : ℝ :=
  ({u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - m) = q}.card : ℝ)

/-- Real-dyadic Haar child-imbalance square sum at scale `m` (`< M`). -/
noncomputable def haarWaveletImbalance (K M A : ℕ) (U : Finset (Fin K → Bool)) (m : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (2 ^ m),
    (haarCellCount K M A U (m + 1) (2 * q) - haarCellCount K M A U (m + 1) (2 * q + 1)) ^ 2

/-- `2`-adic Bohr residue cell count modulo `2 ^ m` (`r ∈ range (2 ^ m)`). -/
noncomputable def bohrCellCount (K : ℕ) (U : Finset (Fin K → Bool)) (m r : ℕ) : ℝ :=
  ({u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ m = r}.card : ℝ)

/-- `2`-adic Bohr sibling-imbalance square sum at scale `m` (`< M`). -/
noncomputable def bohrWaveletImbalance (K : ℕ) (U : Finset (Fin K → Bool)) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ m),
    (bohrCellCount K U (m + 1) r - bohrCellCount K U (m + 1) (r + 2 ^ m)) ^ 2

/-- Tube-uniform linear real-dyadic Haar wavelet imbalance hypothesis. -/
def TubeLinearHaarWaveletImbalanceBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_haar : ℝ, 1 ≤ C_haar ∧ ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
        let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
          (fun u => onesTotal K (extendWord K u) = A)
        ∀ m ∈ Finset.range M, haarWaveletImbalance K M A U m ≤ C_haar * (U.card : ℝ)

/-- Tube-uniform linear `2`-adic Bohr wavelet imbalance hypothesis. -/
def TubeLinearBohrWaveletImbalanceBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_bohr : ℝ, 1 ≤ C_bohr ∧ ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
        let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
          (fun u => onesTotal K (extendWord K u) = A)
        ∀ m ∈ Finset.range M, bohrWaveletImbalance K U m ≤ C_bohr * (U.card : ℝ)

private lemma zeroPadLiftVal_lt_two_pow (K M A : ℕ) (w : ℕ → Bool) :
    zeroPadLiftVal K M A w < 2 ^ (K + M) := by
  have : NeZero (2 ^ (K + M)) := ⟨by positivity⟩
  exact ZMod.val_lt _

/-- **OpenAI Family 148 Multiscale Dyadic Distance-Band Pair Partition (`0` Premises):**
`|U|^2 = frostmanClosePairEnergy K M A U + ∑_{ℓ=0}^{M-1} dyadicBandPairEnergy K M A U ℓ`. -/
theorem openai148_multiscale_dyadic_pair_band_partition (K M A : ℕ)
    (U : Finset (Fin K → Bool)) :
    U.card ^ 2 = frostmanClosePairEnergy K M A U +
      ∑ ℓ ∈ Finset.range M, dyadicBandPairEnergy K M A U ℓ := by
  let dist : (Fin K → Bool) × (Fin K → Bool) → ℕ := fun p =>
    ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
      (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs
  let near : Finset ((Fin K → Bool) × (Fin K → Bool)) :=
    {p ∈ U ×ˢ U | dist p < 2 ^ K}
  let band : ℕ → Finset ((Fin K → Bool) × (Fin K → Bool)) := fun ℓ =>
    {p ∈ U ×ˢ U | 2 ^ (K + ℓ) ≤ dist p ∧ dist p < 2 ^ (K + ℓ + 1)}
  have hdist_lt : ∀ p, dist p < 2 ^ (K + M) := by
    intro p
    have h1 := zeroPadLiftVal_lt_two_pow K M A (extendWord K p.1)
    have h2 := zeroPadLiftVal_lt_two_pow K M A (extendWord K p.2)
    dsimp [dist]; omega
  have hdisj_band : Set.PairwiseDisjoint (Finset.range M : Set ℕ) band := by
    intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [band, Finset.mem_filter] at hp1 hp2
    rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
    · have hpow : 2 ^ (K + ℓ₁ + 1) ≤ 2 ^ (K + ℓ₂) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    · exact hne heq
    · have hpow : 2 ^ (K + ℓ₂ + 1) ≤ 2 ^ (K + ℓ₁) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  have hdisj_nb : Disjoint near ((Finset.range M).biUnion band) := by
    rw [Finset.disjoint_left]
    intro p hpn hpb
    simp only [near, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, band] at hpn hpb
    rcases hpb with ⟨ℓ, _, _, hge, _⟩
    have hpow : 2 ^ K ≤ 2 ^ (K + ℓ) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  have hunion : U ×ˢ U = near ∪ (Finset.range M).biUnion band := by
    ext p
    simp only [Finset.mem_union, near, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, band]
    constructor
    · intro hp
      by_cases hlt : dist p < 2 ^ K
      · exact Or.inl ⟨hp, hlt⟩
      · refine Or.inr ⟨Nat.log 2 (dist p) - K, ?_, hp, ?_, ?_⟩
        · have hgeK : 2 ^ K ≤ dist p := by omega
          have hd_pos : 0 < dist p := lt_of_lt_of_le (by positivity) hgeK
          have hlog_ge : K ≤ Nat.log 2 (dist p) :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hd_pos)).mpr hgeK
          have hlog_lt : Nat.log 2 (dist p) < K + M :=
            (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (hdist_lt p)
          omega
        · have hgeK : 2 ^ K ≤ dist p := by omega
          have hd_pos : 0 < dist p := lt_of_lt_of_le (by positivity) hgeK
          have hlog_ge : K ≤ Nat.log 2 (dist p) :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hd_pos)).mpr hgeK
          rw [Nat.add_sub_cancel' hlog_ge]
          exact Nat.pow_log_le_self 2 (by omega)
        · have hgeK : 2 ^ K ≤ dist p := by omega
          have hd_pos : 0 < dist p := lt_of_lt_of_le (by positivity) hgeK
          have hlog_ge : K ≤ Nat.log 2 (dist p) :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hd_pos)).mpr hgeK
          rw [Nat.add_sub_cancel' hlog_ge]
          exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (dist p)
    · rintro (⟨hp, _⟩ | ⟨_, _, hp, _⟩) <;> exact hp
  have hcard : (U ×ˢ U).card = near.card + ∑ ℓ ∈ Finset.range M, (band ℓ).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj_nb, Finset.card_biUnion hdisj_band]
  rw [Finset.card_product, ← sq] at hcard
  exact hcard

private lemma binary_split_renyi2_martingale_telescoping
    (M : ℕ) (c : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    (hstep' : ∀ m < M,
      (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ (m + 1)), c (m + 1) r ^ 2 -
        (1 / (2 : ℝ) ^ (M - m)) * ∑ r ∈ Finset.range (2 ^ m), c m r ^ 2 =
      W m / (2 : ℝ) ^ (M - m)) :
    (∑ r ∈ Finset.range (2 ^ M), c M r ^ 2) =
      (∑ r ∈ Finset.range (2 ^ 0), c 0 r ^ 2) / (2 : ℝ) ^ M +
        ∑ m ∈ Finset.range M, W m / (2 : ℝ) ^ (M - m) := by
  let S : ℕ → ℝ := fun m => (1 / (2 : ℝ) ^ (M - m)) * ∑ r ∈ Finset.range (2 ^ m), c m r ^ 2
  have htel : S M - S 0 = ∑ m ∈ Finset.range M, (S (m + 1) - S m) := by
    symm
    exact Finset.sum_range_sub (fun m => S m) M
  have hsum_eq : ∑ m ∈ Finset.range M, (S (m + 1) - S m) =
      ∑ m ∈ Finset.range M, W m / (2 : ℝ) ^ (M - m) :=
    Finset.sum_congr rfl (fun m hm => hstep' m (Finset.mem_range.mp hm))
  have hSM : S M = ∑ r ∈ Finset.range (2 ^ M), c M r ^ 2 := by simp [S]
  have hS0 : S 0 = (∑ r ∈ Finset.range (2 ^ 0), c 0 r ^ 2) / (2 : ℝ) ^ M := by
    simp [S, div_eq_inv_mul]
  linarith

private lemma two_child_partition_step_identity (M m : ℕ) (hm : m < M)
    (c_par c_even c_odd : ℕ → ℝ) (W_m : ℝ)
    (hsplit : ∀ r ∈ Finset.range (2 ^ m), c_par r = c_even r + c_odd r)
    (hchildren : ∑ q ∈ Finset.range (2 ^ (m + 1)),
      (if q % 2 = 0 then c_even (q / 2) else c_odd (q / 2)) ^ 2 =
      ∑ r ∈ Finset.range (2 ^ m), (c_even r ^ 2 + c_odd r ^ 2))
    (hW : W_m = ∑ r ∈ Finset.range (2 ^ m), (c_even r - c_odd r) ^ 2)
    (c_next : ℕ → ℝ)
    (hnext : ∑ q ∈ Finset.range (2 ^ (m + 1)), c_next q ^ 2 =
      ∑ q ∈ Finset.range (2 ^ (m + 1)),
        (if q % 2 = 0 then c_even (q / 2) else c_odd (q / 2)) ^ 2) :
    (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ q ∈ Finset.range (2 ^ (m + 1)), c_next q ^ 2 -
      (1 / (2 : ℝ) ^ (M - m)) * ∑ r ∈ Finset.range (2 ^ m), c_par r ^ 2 =
    W_m / (2 : ℝ) ^ (M - m) := by
  have hpow : (2 : ℝ) ^ (M - m) = 2 * (2 : ℝ) ^ (M - (m + 1)) := by
    have heq : M - m = (M - (m + 1)) + 1 := by omega
    rw [heq, pow_succ']
  have hsum_pol :
      2 * ∑ r ∈ Finset.range (2 ^ m), (c_even r ^ 2 + c_odd r ^ 2) -
        ∑ r ∈ Finset.range (2 ^ m), c_par r ^ 2 = W_m := by
    rw [hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [hsplit r hr]
    ring
  rw [hnext, hchildren, hpow]
  have hden : (2 : ℝ) ^ (M - (m + 1)) ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ m), (c_even r ^ 2 + c_odd r ^ 2) -
        (1 / (2 * (2 : ℝ) ^ (M - (m + 1)))) * ∑ r ∈ Finset.range (2 ^ m), c_par r ^ 2
      = (2 * ∑ r ∈ Finset.range (2 ^ m), (c_even r ^ 2 + c_odd r ^ 2) -
          ∑ r ∈ Finset.range (2 ^ m), c_par r ^ 2) / (2 * (2 : ℝ) ^ (M - (m + 1))) := by
        field_simp [hden]
    _ = W_m / (2 * (2 : ℝ) ^ (M - (m + 1))) := by rw [hsum_pol]

/-- **Exact Real-Dyadic Haar & `2`-Adic Bohr Rényi-`2` Wavelet Martingales (`0` Premises):**
For every `(K, M, A)` and fixed-`onesTotal` subset `U`:
`E_{mod 2^M}(U) = |U|^2 / 2^M + ∑_{m=0}^{M-1} D_m^{Haar}(U) / 2^{M - m} = |U|^2 / 2^M + ∑_{m=0}^{M-1} B_m^{Bohr}(U) / 2^{M - m}`. -/
theorem openai148_haar_and_bohr_renyi2_wavelet_martingales (K M A : ℕ)
    (U : Finset (Fin K → Bool))
    (hA : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    let E_mod := ∑ x : ZMod (2 ^ M),
      ({u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}.card : ℝ) ^ 2
    E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
        ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) ∧
    E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
        ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) := by
  intro E_mod
  have hE_haar : E_mod = ∑ q ∈ Finset.range (2 ^ M), haarCellCount K M A U M q ^ 2 := by
    have hcell := renyi2_wordShortcutOut_eq_dyadic_cell_sum K M A U hA
    dsimp only [E_mod]
    simpa [haarCellCount, Nat.add_sub_cancel] using hcell
  have hhaar : E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
      ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) := by
    have h0 : ∑ q ∈ Finset.range (2 ^ 0), haarCellCount K M A U 0 q ^ 2 = (U.card : ℝ) ^ 2 := by
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, haarCellCount, Nat.sub_zero]
      congr 1
      have hfilt : {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M) = 0} = U := by
        ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _; exact Nat.div_eq_of_lt (zeroPadLiftVal_lt_two_pow K M A _)
      rw [hfilt]
    have hstep : ∀ m < M,
        (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ q ∈ Finset.range (2 ^ (m + 1)),
          haarCellCount K M A U (m + 1) q ^ 2 -
        (1 / (2 : ℝ) ^ (M - m)) * ∑ q ∈ Finset.range (2 ^ m),
          haarCellCount K M A U m q ^ 2 =
        haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) := by
      intro m hm
      let ce : ℕ → ℝ := fun r => haarCellCount K M A U (m + 1) (2 * r)
      let co : ℕ → ℝ := fun r => haarCellCount K M A U (m + 1) (2 * r + 1)
      have hexp : K + M - m = (K + M - (m + 1)) + 1 := by omega
      have hpow_exp : 2 ^ (K + M - m) = 2 * 2 ^ (K + M - (m + 1)) := by rw [hexp, pow_succ']
      have hsplit_r : ∀ r ∈ Finset.range (2 ^ m),
          haarCellCount K M A U m r = ce r + co r := by
        intro r _
        dsimp only [haarCellCount, ce, co]
        norm_cast
        have hU_eq :
            {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - m) = r} =
              {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1)) = 2 * r} ∪
              {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1)) = 2 * r + 1} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union]
          have hdiv_eq : zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - m) =
              (zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1))) / 2 := by
            rw [hpow_exp, Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [hdiv_eq]
          constructor
          · rintro ⟨hu, hq⟩
            rcases Nat.mod_two_eq_zero_or_one
                (zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1))) with h0' | h1'
            · exact Or.inl ⟨hu, by omega⟩
            · exact Or.inr ⟨hu, by omega⟩
          · rintro (⟨hu, h⟩ | ⟨hu, h⟩) <;> exact ⟨hu, by omega⟩
        have hdisj_eo : Disjoint
            {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1)) = 2 * r}
            {u ∈ U | zeroPadLiftVal K M A (extendWord K u) / 2 ^ (K + M - (m + 1)) = 2 * r + 1} := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          omega
        rw [hU_eq, Finset.card_union_of_disjoint hdisj_eo]
      have hpair_sum :
          ∑ q ∈ Finset.range (2 ^ (m + 1)),
              (if q % 2 = 0 then ce (q / 2) else co (q / 2)) ^ 2 =
            ∑ r ∈ Finset.range (2 ^ m), (ce r ^ 2 + co r ^ 2) := by
        have hbi : ∑ q ∈ Finset.range (2 ^ (m + 1)),
              (if q % 2 = 0 then ce (q / 2) else co (q / 2)) ^ 2 =
            ∑ r ∈ Finset.range (2 ^ m),
              ((if (2 * r) % 2 = 0 then ce ((2 * r) / 2) else co ((2 * r) / 2)) ^ 2 +
               (if (2 * r + 1) % 2 = 0 then ce ((2 * r + 1) / 2) else co ((2 * r + 1) / 2)) ^ 2) := by
          rw [show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ']]
          have hind : ∀ n : ℕ, ∀ f : ℕ → ℝ,
              ∑ q ∈ Finset.range (2 * n), f q = ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
            intro n f; induction n with
            | zero => simp
            | succ n ih =>
                rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
                ring
          exact hind (2 ^ m) _
        rw [hbi]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have h2e : (2 * r) % 2 = 0 := by omega
        have h2o : (2 * r + 1) % 2 = 1 := by omega
        have h2ed : (2 * r) / 2 = r := by omega
        have h2od : (2 * r + 1) / 2 = r := by omega
        simp [h2e, h2o, h2ed, h2od]
      have hnext_eq :
          ∑ q ∈ Finset.range (2 ^ (m + 1)), haarCellCount K M A U (m + 1) q ^ 2 =
            ∑ q ∈ Finset.range (2 ^ (m + 1)),
              (if q % 2 = 0 then ce (q / 2) else co (q / 2)) ^ 2 := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rcases Nat.mod_two_eq_zero_or_one q with h0' | h1'
        · simp [h0', ce, show 2 * (q / 2) = q by omega]
        · simp [h1', co, show 2 * (q / 2) + 1 = q by omega]
      exact two_child_partition_step_identity M m hm (fun r => haarCellCount K M A U m r) ce co
        (haarWaveletImbalance K M A U m) hsplit_r hpair_sum rfl
        (fun q => haarCellCount K M A U (m + 1) q) hnext_eq
    have htel := binary_split_renyi2_martingale_telescoping M (haarCellCount K M A U)
      (haarWaveletImbalance K M A U) hstep
    rw [hE_haar, htel, h0]
  have hE_bohr : E_mod = ∑ r ∈ Finset.range (2 ^ M), bohrCellCount K U M r ^ 2 := by
    have : NeZero (2 ^ M) := ⟨by positivity⟩
    dsimp only [E_mod]
    refine Finset.sum_bij (fun x _ => x.val)
      (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
      (fun x₁ _ x₂ _ h => ZMod.val_injective (2 ^ M) h)
      (fun r hr => ⟨(r : ZMod (2 ^ M)), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
      (fun x _ => ?_)
    have hval_eq : ∀ u : Fin K → Bool,
        ((wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x) ↔
          (wordShortcutOut K (extendWord K u) % 2 ^ M = x.val) := by
      intro u
      constructor
      · intro h; subst h; simp [ZMod.val_natCast]
      · intro h
        apply ZMod.val_injective (2 ^ M)
        rw [ZMod.val_natCast, h]
    have hset :
        {u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x} =
          {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ M = x.val} := by
      ext u
      simp only [Finset.mem_filter, hval_eq u]
    dsimp [bohrCellCount]
    rw [hset]
  have hbohr : E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
      ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) := by
    have h0 : ∑ r ∈ Finset.range (2 ^ 0), bohrCellCount K U 0 r ^ 2 = (U.card : ℝ) ^ 2 := by
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, bohrCellCount, Nat.mod_one,
        Finset.filter_true]
    have hstep : ∀ m < M,
        (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ (m + 1)),
          bohrCellCount K U (m + 1) r ^ 2 -
        (1 / (2 : ℝ) ^ (M - m)) * ∑ r ∈ Finset.range (2 ^ m),
          bohrCellCount K U m r ^ 2 =
        bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) := by
      intro m hm
      let ce : ℕ → ℝ := fun r => bohrCellCount K U (m + 1) r
      let co : ℕ → ℝ := fun r => bohrCellCount K U (m + 1) (r + 2 ^ m)
      have hsplit_r : ∀ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r = ce r + co r := by
        intro r hr
        have hr_lt : r < 2 ^ m := Finset.mem_range.mp hr
        dsimp only [bohrCellCount, ce, co]
        norm_cast
        have hU_eq :
            {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ m = r} =
              {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r} ∪
              {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r + 2 ^ m} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union]
          set v := wordShortcutOut K (extendWord K u)
          have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
          have hmod_step : v % 2 ^ m = (v % 2 ^ (m + 1)) % 2 ^ m := by
            rw [Nat.mod_mod_of_dvd _ ⟨2, hpow⟩]
          have hmod_lt : v % 2 ^ (m + 1) < 2 ^ m + 2 ^ m := by
            have := Nat.mod_lt v (by positivity : 0 < 2 ^ (m + 1))
            omega
          constructor
          · rintro ⟨hu, hrm⟩
            by_cases hlt : v % 2 ^ (m + 1) < 2 ^ m
            · have hmeq : (v % 2 ^ (m + 1)) % 2 ^ m = v % 2 ^ (m + 1) := Nat.mod_eq_of_lt hlt
              exact Or.inl ⟨hu, by rw [← hmeq, ← hmod_step, hrm]⟩
            · have hge : 2 ^ m ≤ v % 2 ^ (m + 1) := by omega
              have hsub_lt : v % 2 ^ (m + 1) - 2 ^ m < 2 ^ m := by omega
              have hdecomp : v % 2 ^ (m + 1) = (v % 2 ^ (m + 1) - 2 ^ m) + 2 ^ m := by omega
              have hmeq : (v % 2 ^ (m + 1)) % 2 ^ m = v % 2 ^ (m + 1) - 2 ^ m := by
                conv_lhs => rw [hdecomp]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
              exact Or.inr ⟨hu, by omega⟩
          · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
            · refine ⟨hu, ?_⟩; rw [hmod_step, h, Nat.mod_eq_of_lt hr_lt]
            · refine ⟨hu, ?_⟩; rw [hmod_step, h, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
        have hdisj_eo : Disjoint
            {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r}
            {u ∈ U | wordShortcutOut K (extendWord K u) % 2 ^ (m + 1) = r + 2 ^ m} := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          omega
        rw [hU_eq, Finset.card_union_of_disjoint hdisj_eo]
      have hhalf_eq :
          (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ (m + 1)),
              bohrCellCount K U (m + 1) r ^ 2 =
            (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ m), (ce r ^ 2 + co r ^ 2) := by
        congr 1
        rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ']; ring, Finset.sum_range_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp only [ce, co]
        rw [Nat.add_comm (2 ^ m) r]
      have hpow : (2 : ℝ) ^ (M - m) = 2 * (2 : ℝ) ^ (M - (m + 1)) := by
        have heq : M - m = (M - (m + 1)) + 1 := by omega
        rw [heq, pow_succ']
      have hsum_pol :
          2 * ∑ r ∈ Finset.range (2 ^ m), (ce r ^ 2 + co r ^ 2) -
            ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2 =
          bohrWaveletImbalance K U m := by
        unfold bohrWaveletImbalance
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        rw [hsplit_r r hr]
        dsimp [ce, co]
        ring
      rw [hhalf_eq, hpow]
      have hden : (2 : ℝ) ^ (M - (m + 1)) ≠ 0 := by positivity
      calc (1 / (2 : ℝ) ^ (M - (m + 1))) * ∑ r ∈ Finset.range (2 ^ m), (ce r ^ 2 + co r ^ 2) -
            (1 / (2 * (2 : ℝ) ^ (M - (m + 1)))) * ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2
          = (2 * ∑ r ∈ Finset.range (2 ^ m), (ce r ^ 2 + co r ^ 2) -
              ∑ r ∈ Finset.range (2 ^ m), bohrCellCount K U m r ^ 2) / (2 * (2 : ℝ) ^ (M - (m + 1))) := by
            field_simp [hden]
        _ = bohrWaveletImbalance K U m / (2 * (2 : ℝ) ^ (M - (m + 1))) := by rw [hsum_pol]
    have htel := binary_split_renyi2_martingale_telescoping M (bohrCellCount K U)
      (bohrWaveletImbalance K U) hstep
    rw [hE_bohr, htel, h0]
  exact ⟨hhaar, hbohr⟩

private lemma dyadic_tail_weight_sum_le_one (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) ≤ 1 := by
  have hre : ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) =
      ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by
    refine Finset.sum_bij (fun m _ => M - 1 - m)
      (fun m hm => by simp only [Finset.mem_range] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h => by simp only [Finset.mem_range] at hm₁ hm₂; omega)
      (fun j hj => ⟨M - 1 - j, by simp only [Finset.mem_range] at hj ⊢; omega, by
        simp only [Finset.mem_range] at hj; omega⟩)
      (fun m hm => by
        have hm_lt : m < M := Finset.mem_range.mp hm
        have heq : M - m = (M - 1 - m) + 1 := by omega
        rw [heq, pow_succ, one_div, mul_inv, ← inv_pow]
        simp [one_div])
  rw [hre, ← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
  have hsimp : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) * (1 / 2) = 1 - (1 / 2) ^ M := by ring
  rw [hsimp]
  linarith

/-- **Linear Haar/Bohr Wavelet Imbalance Discharges `TubeOutputModTwoPowL2Bound` &
`TubeFrostmanClosePairQuasiUniformBound`:**
Linear child imbalance `D_m ≤ C_0 |U|` (either real-dyadic Haar or `2`-adic Bohr)
discharges both `TubeOutputModTwoPowL2Bound` (`#431`) and `TubeFrostmanClosePairQuasiUniformBound` (`#442`). -/
theorem linear_wavelet_imbalance_discharges_tube_output_and_frostman_l2 :
    (TubeLinearHaarWaveletImbalanceBound ∨ TubeLinearBohrWaveletImbalanceBound) →
      TubeOutputModTwoPowL2Bound ∧ TubeFrostmanClosePairQuasiUniformBound := by
  rintro (hhaar_bd | hbohr_bd)
  · refine ⟨?_, ?_⟩
    · intro W_strip hW hfit
      obtain ⟨C_haar, hCh, hbd⟩ := hhaar_bd W_strip hW hfit
      refine ⟨C_haar, hCh, fun a_base K M A hK1 hM1 hAK => ?_⟩
      intro U
      have hA : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
      have hmart := (openai148_haar_and_bohr_renyi2_wavelet_martingales K M A U hA).1
      have hsum_imb : ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) ≤
          C_haar * (U.card : ℝ) := by
        calc ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m)
            ≤ ∑ m ∈ Finset.range M, (C_haar * (U.card : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hbd a_base K M A hK1 hM1 hAK m hm) (by positivity)
          _ = (C_haar * (U.card : ℝ)) * ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) := by
              rw [← Finset.mul_sum]
          _ ≤ (C_haar * (U.card : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (dyadic_tail_weight_sum_le_one M) (by positivity)
          _ = C_haar * (U.card : ℝ) := mul_one _
      have hle_div : (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤ C_haar * ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) :=
        le_mul_of_one_le_left (by positivity) hCh
      dsimp only [U] at hmart hsum_imb hle_div ⊢
      rw [hmart]
      linarith
    · intro W_strip hW hfit
      obtain ⟨C_haar, hCh, hbd⟩ := hhaar_bd W_strip hW hfit
      refine ⟨3 * C_haar, by linarith, fun a_base K M A hK1 hM1 hAK => ?_⟩
      let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
        onesTotal K (extendWord K u) = A}
      have hA : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
      have hmart := (openai148_haar_and_bohr_renyi2_wavelet_martingales K M A U hA).1
      have hfr := (frostman_close_pair_energy_one_to_three_sandwich K M A U hA).2
      have hsum_imb : ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) ≤
          C_haar * (U.card : ℝ) := by
        calc ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m)
            ≤ ∑ m ∈ Finset.range M, (C_haar * (U.card : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hbd a_base K M A hK1 hM1 hAK m hm) (by positivity)
          _ = (C_haar * (U.card : ℝ)) * ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) := by
              rw [← Finset.mul_sum]
          _ ≤ (C_haar * (U.card : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (dyadic_tail_weight_sum_le_one M) (by positivity)
          _ = C_haar * (U.card : ℝ) := mul_one _
      have hle_div : (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤ C_haar * ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) :=
        le_mul_of_one_le_left (by positivity) hCh
      linarith
  · refine ⟨?_, ?_⟩
    · intro W_strip hW hfit
      obtain ⟨C_bohr, hCb, hbd⟩ := hbohr_bd W_strip hW hfit
      refine ⟨C_bohr, hCb, fun a_base K M A hK1 hM1 hAK => ?_⟩
      intro U
      have hA : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
      have hmart := (openai148_haar_and_bohr_renyi2_wavelet_martingales K M A U hA).2
      have hsum_imb : ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) ≤
          C_bohr * (U.card : ℝ) := by
        calc ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m)
            ≤ ∑ m ∈ Finset.range M, (C_bohr * (U.card : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hbd a_base K M A hK1 hM1 hAK m hm) (by positivity)
          _ = (C_bohr * (U.card : ℝ)) * ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) := by
              rw [← Finset.mul_sum]
          _ ≤ (C_bohr * (U.card : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (dyadic_tail_weight_sum_le_one M) (by positivity)
          _ = C_bohr * (U.card : ℝ) := mul_one _
      have hle_div : (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤ C_bohr * ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) :=
        le_mul_of_one_le_left (by positivity) hCb
      dsimp only [U] at hmart hsum_imb hle_div ⊢
      rw [hmart]
      linarith
    · intro W_strip hW hfit
      obtain ⟨C_bohr, hCb, hbd⟩ := hbohr_bd W_strip hW hfit
      refine ⟨3 * C_bohr, by linarith, fun a_base K M A hK1 hM1 hAK => ?_⟩
      let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
        onesTotal K (extendWord K u) = A}
      have hA : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
      have hmart := (openai148_haar_and_bohr_renyi2_wavelet_martingales K M A U hA).2
      have hfr := (frostman_close_pair_energy_one_to_three_sandwich K M A U hA).2
      have hsum_imb : ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m) ≤
          C_bohr * (U.card : ℝ) := by
        calc ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m)
            ≤ ∑ m ∈ Finset.range M, (C_bohr * (U.card : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (M - m)) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hbd a_base K M A hK1 hM1 hAK m hm) (by positivity)
          _ = (C_bohr * (U.card : ℝ)) * ∑ m ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (M - m) := by
              rw [← Finset.mul_sum]
          _ ≤ (C_bohr * (U.card : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (dyadic_tail_weight_sum_le_one M) (by positivity)
          _ = C_bohr * (U.card : ℝ) := mul_one _
      have hle_div : (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M ≤ C_bohr * ((U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) :=
        le_mul_of_one_le_left (by positivity) hCb
      linarith

private lemma two_four_three_lt_subhalf_pow (K : ℕ) (hK : 24 ≤ K) :
    243 * K + 18 < 2 ^ ((58 * K) / 100) := by
  have hstep_pow : ∀ j : ℕ, 243 * (25 + 2 * j) + 18 < 2 ^ (13 + j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
        have h1 : 243 * (25 + 2 * (j + 1)) + 18 ≤ 2 * (243 * (25 + 2 * j) + 18) := by omega
        have h2 : 2 * (243 * (25 + 2 * j) + 18) < 2 * 2 ^ (13 + j) := by omega
        rw [show 13 + (j + 1) = (13 + j) + 1 by omega, pow_succ']
        omega
  have hj := hstep_pow ((K - 24) / 2)
  have hlin : K ≤ 25 + 2 * ((K - 24) / 2) := by omega
  have hexp : 13 + (K - 24) / 2 ≤ (58 * K) / 100 := by omega
  have hpow_le : 2 ^ (13 + (K - 24) / 2) ≤ 2 ^ ((58 * K) / 100) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  omega

/-- **Automatic Sub-Half `M = (58 * K) / 100` AP Short-Window Disjointness (`0` Premises):**
For `#431`'s admissible strip regime (`W_strip ≥ 0`, `65 * W_strip < 114`, `-1 ≤ a_base ≤ 0`)
and **all** `K ≥ 24` (in particular `K ≥ 128`), `M = (58 * K) / 100` automatically satisfies
`ap_short_windows_pairwise_disjoint_on_tube`, making `apShortWindow`s pairwise disjoint across
distinct quotient carries `r₁ ≠ r₂`. -/
theorem subhalf_minimax_ap_short_windows_automatically_disjoint
    (a_base W_strip : ℝ) (ha_lo : -1 ≤ a_base) (ha_hi : a_base ≤ 0)
    (hW_nn : 0 ≤ W_strip)
    (hfit : (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114)
    (K A : ℕ) (hK24 : 24 ≤ K) :
    let M : ℕ := (58 * K) / 100
    let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
      onesTotal K (extendWord K u) = A}
    (∀ u ∈ U, ∀ x : ZMod (2 ^ M),
      (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x →
      let r := wordShortcutOut K (extendWord K u) / 2 ^ M
      (wordLift K (extendWord K u)).val ∈ apShortWindow a_base W_strip K M A r x.val) ∧
    (U.Nonempty → ∀ (x : ZMod (2 ^ M)) (r₁ r₂ : ℕ), r₁ ≠ r₂ →
      Disjoint (apShortWindow a_base W_strip K M A r₁ x.val)
        (apShortWindow a_base W_strip K M A r₂ x.val)) := by
  have habs_nn : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
  have hW_lt2 : W_strip < 2 := by nlinarith
  have hsum_le2 : a_base + W_strip ≤ 2 := by linarith
  have hdiff_le3 : W_strip - a_base ≤ 3 := by linarith
  have hp1 : (3 : ℝ) ^ (a_base + W_strip) ≤ 9 := by
    calc (3 : ℝ) ^ (a_base + W_strip) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_le2
      _ = 9 := by norm_num
  have hp2 : (3 : ℝ) ^ (W_strip - a_base) ≤ 27 := by
    calc (3 : ℝ) ^ (W_strip - a_base) ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiff_le3
      _ = 27 := by norm_num
  have hmain_nat : (243 * K + 18 : ℝ) < (2 : ℝ) ^ ((58 * K) / 100) := by
    exact_mod_cast two_four_three_lt_subhalf_pow K hK24
  have hcond : (3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2) <
      (2 : ℝ) ^ ((58 * K) / 100) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have h1 : (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2 ≤ 27 * (K : ℝ) + 2 := by nlinarith
    have h2 : (3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2) ≤
        9 * (27 * (K : ℝ) + 2) := by
      have hp1_nn : 0 ≤ (3 : ℝ) ^ (a_base + W_strip) := by positivity
      have h27_nn : 0 ≤ 27 * (K : ℝ) + 2 := by positivity
      calc (3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2)
          ≤ (3 : ℝ) ^ (a_base + W_strip) * (27 * (K : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h1 hp1_nn
        _ ≤ 9 * (27 * (K : ℝ) + 2) := mul_le_mul_of_nonneg_right hp1 h27_nn
    linarith
  exact ap_short_windows_pairwise_disjoint_on_tube a_base W_strip hW_nn K ((58 * K) / 100) A hcond

/-- **Principal Declaration `#449`:**
OpenAI Family 148 multiscale dyadic distance-band pair-energy partition, exact real-dyadic Haar
& `2`-adic Bohr Rényi-`2` wavelet martingales, linear-imbalance discharge of `#431` & `#442`, and
automatic sub-half `M = (58 * K) / 100` AP short-window disjointness (`K ≥ 24`). -/
theorem openai_family148_wavelet_martingales_and_subhalf_ap_disjointness :
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)),
      U.card ^ 2 = frostmanClosePairEnergy K M A U +
        ∑ ℓ ∈ Finset.range M, dyadicBandPairEnergy K M A U ℓ) ∧
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)),
      (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      let E_mod := ∑ x : ZMod (2 ^ M),
        ({u ∈ U | (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x}.card : ℝ) ^ 2
      E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
          ∑ m ∈ Finset.range M, haarWaveletImbalance K M A U m / (2 : ℝ) ^ (M - m) ∧
      E_mod = (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M +
          ∑ m ∈ Finset.range M, bohrWaveletImbalance K U m / (2 : ℝ) ^ (M - m)) ∧
    ((TubeLinearHaarWaveletImbalanceBound ∨ TubeLinearBohrWaveletImbalanceBound) →
      TubeOutputModTwoPowL2Bound ∧ TubeFrostmanClosePairQuasiUniformBound) ∧
    (∀ (a_base W_strip : ℝ), -1 ≤ a_base → a_base ≤ 0 → 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∀ (K A : ℕ), 24 ≤ K →
      let M : ℕ := (58 * K) / 100
      let U := {u ∈ Finset.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K) Finset.univ |
        onesTotal K (extendWord K u) = A}
      U.Nonempty → ∀ (x : ZMod (2 ^ M)) (r₁ r₂ : ℕ), r₁ ≠ r₂ →
        Disjoint (apShortWindow a_base W_strip K M A r₁ x.val)
          (apShortWindow a_base W_strip K M A r₂ x.val)) :=
  ⟨openai148_multiscale_dyadic_pair_band_partition,
   openai148_haar_and_bohr_renyi2_wavelet_martingales,
   linear_wavelet_imbalance_discharges_tube_output_and_frostman_l2,
   fun a_base W_strip ha_lo ha_hi hW_nn hfit K A hK24 =>
     (subhalf_minimax_ap_short_windows_automatically_disjoint a_base W_strip ha_lo ha_hi hW_nn
       hfit K A hK24).2⟩

end CollatzAnalytic.OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore

-- APAF Bioinformatics | OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore.lean | Approved | 2026-12-16
