/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
import CollatzAnalytic.SubexponentialAndLinearDeltaBallotTreeGapCore

/-!
# Actual Ballot-Tree Half-Bandwidth (`0 < δ < 1/2`) Uniform `L^∞` Vanishing (`#604` Core)

Upgrades `#603`'s constant spectral gap `c(δ) < 1` on `0 < δ < 1/6` all the way to full
uniform `L^∞` vanishing directly on the **actual unweighted Collatz strict-ballot tree** `C_L`
across the entire sharp Dirichlet/Parseval half-bandwidth `0 < δ < 1/2`:
1. **`MultiVariableRSchlickeweiProp`:** Textbook `(M + 1)`-variable (`S = {∞, 2, 3}`)
   Schlickewei (1977) Subspace Theorem interface on `(3^{e_0} b_0, ..., 3^{e_{M-1}} b_{M-1}, r) ∈ ℤ^{M+1}`
   (odd-invariant under primitive-vector scaling `g = 3^a g_0`, `gcd(g_0, 6) = 1`, where
   `g^{-(M+1)} 3^{a M} ≤ 1`).
2. **`multiStreak_schlickewei_total_span_le`:** Uniform strong-induction total-span cap across
   `1 ≤ l.length ≤ M`, eliminating `#603`'s bottom `K`-bit cutoff via `gcd(2^{b_{s-1}}, r_odd) = 1`
   and absorbing diagonal collisions via `peel_disjoint_streaks_step`.
3. **`multiStreak_uniform_half_bandwidth_ballot_fourier_vanishing_all`:**
   For every `0 < δ < 1/2`, `sup_{1 ≤ |r| < 2^{⌊δ L⌋}} ‖ballotNu 0 0 L r‖ → 0` (odd and even `r`,
   zero even-`r` bandwidth loss via `L_eff - 2 * K_eff = L - 2 * K + v ≥ L - 2 * K`).
4. **`multiStreak_uniform_half_bandwidth_shifted_ballot_vanishing`:**
   Extends Theorem 1 to every fixed odd shift `c ≠ 0` (`ballotNu 0 0 L (c * r) → 0`).
5. **Principal Declaration `#604`:**
   `actual_ballot_tree_half_bandwidth_uniform_vanishing_and_interval_peeling_core`.

Scientific scope: `Side A` conditional (arbitrary-`M` textbook `S`-adic Schlickewei) uniform
`L^∞` breakthrough paired with `0`-axiom `minLoud` and `2`-adic interval-merging peeling directly
on actual `C_L`. Explicitly **NOT** a crossing of `#595`'s linear `δ = 0.06` `L^2` window-sum
ceiling (`96.693%`, since `MultiVariableRSchlickeweiProp` is ineffective and yields `o(1)` rather
than `o(2^{-0.06 L})`) and **NOT** a closure of the open aperiodic Collatz core
(`3 z_L^{+1}(w) > C₉ (L + 1)^{10}` on `C_L^{aper}`, `#594` / `#596` / `#599`).
-/

namespace CollatzAnalytic.HalfBandwidthLinearDeltaBallotVanishingCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase

/-! ## 1. Textbook `(M + 1)`-Variable (`S = {∞, 2, 3}`) Schlickewei Interface -/

/-- Textbook `(M + 1)`-variable (`S = {∞, 2, 3}`) Schlickewei (1977) Subspace Theorem interface
for tuples `(3^{e_0} b_0, ..., 3^{e_{M-1}} b_{M-1}, r) ∈ ℤ^{M+1}` with `b_i ≠ 0` and odd `r ≥ 1`.
Primitive-vector soundness: any common factor `g = gcd(u_0, ..., u_{M-1}, r)` is odd and has the
form `g = 3^a g_0` (`gcd(g_0, 6) = 1`); dividing every coordinate by `g` multiplies the left-hand
product by `g^{-(M+1)} 3^{a M} = 3^{-a} g_0^{-(M+1)} ≤ 1`, preserves all `2`-adic congruences
`2^{T_i} ∣ (u'_i - r')`, and keeps the homogeneous linear relation unchanged. -/
def MultiVariableRSchlickeweiProp : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ (ε : ℝ), 0 < ε →
    ∃ H : Finset (Fin (M + 1) → ℤ),
      (∀ α ∈ H, ∃ i, α i ≠ 0) ∧
      ∀ (T e : Fin M → ℕ) (b : Fin M → ℤ) (r : ℤ),
        (∀ i, 1 ≤ T i) → (∀ i, b i ≠ 0) → 1 ≤ r → r % 2 = 1 →
        (∀ i, (2 : ℤ) ^ (T i) ∣ ((3 : ℤ) ^ (e i) * b i - r)) →
        ((r : ℝ) * ∏ i : Fin M, |(b i : ℝ)|) <
          (∏ i : Fin M, (2 : ℝ) ^ (T i)) *
            (Finset.univ.sup' ⟨Fin.last M, Finset.mem_univ _⟩ (fun j : Fin (M + 1) =>
              if h : j.val < M then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
              else (r : ℝ))) ^ (-ε) →
        ∃ α ∈ H, (∑ i : Fin M, α i.castSucc * ((3 : ℤ) ^ (e i) * b i)) +
          α (Fin.last M) * r = 0

/-! ## 2. Uniform Constant Extraction & Strong-Induction Total-Span Cap -/

private lemma exists_uniform_Ctot (hMulti : MultiVariableRSchlickeweiProp)
    (M : ℕ) (_hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_tot : ℕ)
      (H_fam : ∀ m : ℕ, 1 ≤ m → m ≤ M → Finset (Fin (m + 1) → ℤ)),
      14 ≤ C_tot ∧
      (∀ m (hm1 : 1 ≤ m) (hmM : m ≤ M),
        ∀ α ∈ H_fam m hm1 hmM,
          (∀ j : Fin (m + 1), (α j).natAbs < 2 ^ C_tot) ∧
          ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs < 2 ^ C_tot) ∧
      (∀ m (hm1 : 1 ≤ m) (hmM : m ≤ M),
        (∀ α ∈ H_fam m hm1 hmM, ∃ j, α j ≠ 0) ∧
        ∀ (T e : Fin m → ℕ) (b : Fin m → ℤ) (r : ℤ),
          (∀ i, 1 ≤ T i) → (∀ i, b i ≠ 0) → 1 ≤ r → r % 2 = 1 →
          (∀ i, (2 : ℤ) ^ (T i) ∣ ((3 : ℤ) ^ (e i) * b i - r)) →
          ((r : ℝ) * ∏ i : Fin m, |(b i : ℝ)|) <
            (∏ i : Fin m, (2 : ℝ) ^ (T i)) *
              (Finset.univ.sup' ⟨Fin.last m, Finset.mem_univ _⟩ (fun j : Fin (m + 1) =>
                if h : j.val < m then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
                else (r : ℝ))) ^ (-ε) →
          ∃ α ∈ H_fam m hm1 hmM,
            (∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i)) + α (Fin.last m) * r = 0) := by
  classical
  have hEx : ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∃ H : Finset (Fin (m + 1) → ℤ),
        (∀ α ∈ H, ∃ j, α j ≠ 0) ∧
        ∀ (T e : Fin m → ℕ) (b : Fin m → ℤ) (r : ℤ),
          (∀ i, 1 ≤ T i) → (∀ i, b i ≠ 0) → 1 ≤ r → r % 2 = 1 →
          (∀ i, (2 : ℤ) ^ (T i) ∣ ((3 : ℤ) ^ (e i) * b i - r)) →
          ((r : ℝ) * ∏ i : Fin m, |(b i : ℝ)|) <
            (∏ i : Fin m, (2 : ℝ) ^ (T i)) *
              (Finset.univ.sup' ⟨Fin.last m, Finset.mem_univ _⟩ (fun j : Fin (m + 1) =>
                if h : j.val < m then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
                else (r : ℝ))) ^ (-ε) →
          ∃ α ∈ H, (∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i)) + α (Fin.last m) * r = 0 :=
    fun m hm1 _ => hMulti m hm1 ε hε
  let H_fam : ∀ m : ℕ, 1 ≤ m → m ≤ M → Finset (Fin (m + 1) → ℤ) :=
    fun m hm1 hmM => Classical.choose (hEx m hm1 hmM)
  let bnd_m : ℕ → ℕ := fun m =>
    if hm : 1 ≤ m ∧ m ≤ M then
      (H_fam m hm.1 hm.2).sup (fun α =>
        max (Finset.univ.sup (fun j : Fin (m + 1) => (α j).natAbs))
          ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs)
    else 0
  let B_max : ℕ := (Finset.Icc 1 M).sup bnd_m
  let C_tot : ℕ := max 14 (Nat.clog 2 (B_max + 2) + 1)
  have hB_lt : B_max < 2 ^ C_tot := by
    have h1 : B_max + 2 ≤ 2 ^ Nat.clog 2 (B_max + 2) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (B_max + 2) ≤ 2 ^ C_tot :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨C_tot, H_fam, le_max_left _ _, ?_, fun m hm1 hmM => Classical.choose_spec (hEx m hm1 hmM)⟩
  intro m hm1 hmM α hα
  have hsup_m : bnd_m m ≤ B_max :=
    Finset.le_sup (f := bnd_m) (Finset.mem_Icc.mpr ⟨hm1, hmM⟩)
  have hα_sup : max (Finset.univ.sup (fun j : Fin (m + 1) => (α j).natAbs))
      ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs ≤ bnd_m m := by
    dsimp only [bnd_m]; simp only [hm1, hmM, and_self, ↓reduceDIte]
    exact Finset.le_sup (f := fun β : Fin (m + 1) → ℤ =>
      max (Finset.univ.sup (fun j : Fin (m + 1) => (β j).natAbs))
        ((∑ i : Fin m, β i.castSucc) + β (Fin.last m)).natAbs) hα
  refine ⟨fun j => ?_, ?_⟩
  · have hj := Finset.le_sup (f := fun k : Fin (m + 1) => (α k).natAbs) (Finset.mem_univ j)
    have h1 := hj.trans (le_max_left (Finset.univ.sup (fun k : Fin (m + 1) => (α k).natAbs))
      ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs)
    omega
  · have h2 := le_max_right (Finset.univ.sup (fun j : Fin (m + 1) => (α j).natAbs))
      ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs
    omega

/-- **Strong-Induction Total-Span Cap (`0`-bit Bottom Cutoff via Odd Coprimality):**
For any `1 ≤ l.length ≤ M` valid disjoint quiet streaks,
`spanSum l ≤ K_eff + (l.length - 1) * C_tot + 3 * ε * L_eff`. -/
theorem multiStreak_schlickewei_total_span_le
    {M C_tot L_eff K_eff r : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff) (hKL : K_eff ≤ L_eff)
    (H_fam : ∀ m : ℕ, 1 ≤ m → m ≤ M → Finset (Fin (m + 1) → ℤ))
    (hH_bd : ∀ m (hm1 : 1 ≤ m) (hmM : m ≤ M),
      ∀ α ∈ H_fam m hm1 hmM,
        (∀ j : Fin (m + 1), (α j).natAbs < 2 ^ C_tot) ∧
        ((∑ i : Fin m, α i.castSucc) + α (Fin.last m)).natAbs < 2 ^ C_tot)
    (hH_spec : ∀ m (hm1 : 1 ≤ m) (hmM : m ≤ M),
      (∀ α ∈ H_fam m hm1 hmM, ∃ j, α j ≠ 0) ∧
      ∀ (T e : Fin m → ℕ) (b : Fin m → ℤ) (r : ℤ),
        (∀ i, 1 ≤ T i) → (∀ i, b i ≠ 0) → 1 ≤ r → r % 2 = 1 →
        (∀ i, (2 : ℤ) ^ (T i) ∣ ((3 : ℤ) ^ (e i) * b i - r)) →
        ((r : ℝ) * ∏ i : Fin m, |(b i : ℝ)|) <
          (∏ i : Fin m, (2 : ℝ) ^ (T i)) *
            (Finset.univ.sup' ⟨Fin.last m, Finset.mem_univ _⟩ (fun j : Fin (m + 1) =>
              if h : j.val < m then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
              else (r : ℝ))) ^ (-ε) →
        ∃ α ∈ H_fam m hm1 hmM,
          (∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i)) + α (Fin.last m) * r = 0) :
    ∀ (n : ℕ) (l : List QuietStreakRec),
      l.length ≤ n → 1 ≤ l.length → l.length ≤ M →
      IsValidDisjointStreaks L_eff C_tot K_eff r l →
      (spanSum l : ℝ) ≤ (K_eff : ℝ) + ((l.length - 1 : ℕ) : ℝ) * (C_tot : ℝ) +
        3 * ε * (L_eff : ℝ) := by
  have hr_pos : 1 ≤ r := by rcases hr_odd with ⟨k, rfl⟩; omega
  have hr_mod2 : (r : ℤ) % 2 = 1 := by rcases hr_odd with ⟨k, rfl⟩; push_cast; omega
  intro n
  induction n with
  | zero => intro l hl h1; omega
  | succ n ih =>
      intro l hl hlen1 hlenM hval
      by_contra hgt
      push Not at hgt
      set m : ℕ := l.length
      let T : Fin m → ℕ := fun i => l[i].b_top
      let e : Fin m → ℕ := fun i => 1 + l[i].m_bot
      let b : Fin m → ℤ := fun i => l[i].b_val
      have hmem := hval.1
      have hpw := hval.2
      have hTi_pos : ∀ i : Fin m, 1 ≤ T i := fun i => by
        have hv := hmem l[i] (List.getElem_mem i.isLt); dsimp only [T]; omega
      have hbi_ne : ∀ i : Fin m, b i ≠ 0 := fun i =>
        (hmem l[i] (List.getElem_mem i.isLt)).2.2.2.2.2.2.1
      have hdi : ∀ i : Fin m, (2 : ℤ) ^ (T i) ∣ ((3 : ℤ) ^ (e i) * b i - (r : ℤ)) := fun i =>
        (hmem l[i] (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.2
      set sup_val : ℝ := Finset.univ.sup' ⟨Fin.last m, Finset.mem_univ _⟩ (fun j : Fin (m + 1) =>
        if h : j.val < m then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
        else (r : ℝ))
      have hsup_pos : 0 < sup_val :=
        lt_of_lt_of_le (by exact_mod_cast hr_pos : (0 : ℝ) < (r : ℝ))
          (by
            have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (m + 1))))
              (f := fun j : Fin (m + 1) =>
                if h : j.val < m then (3 : ℝ) ^ (e ⟨j.val, h⟩) * |(b ⟨j.val, h⟩ : ℝ)|
                else (r : ℝ)) (Finset.mem_univ (Fin.last m))
            simpa only [Fin.val_last, lt_irrefl, ↓reduceDIte] using h)
      have hsup_le : sup_val ≤ (2 : ℝ) ^ (3 * L_eff) := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        split_ifs with hj
        · have hv := hmem l[j.val] (List.getElem_mem hj)
          have h3_le : (3 : ℝ) ^ (1 + l[j.val].m_bot) ≤
              (2 : ℝ) ^ (2 * (1 + l[j.val].m_bot)) := by
            calc (3 : ℝ) ^ (1 + l[j.val].m_bot)
                ≤ (4 : ℝ) ^ (1 + l[j.val].m_bot) :=
                  pow_le_pow_left₀ (by norm_num) (by norm_num) _
              _ = (2 : ℝ) ^ (2 * (1 + l[j.val].m_bot)) := by
                  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          have hb_le : |(l[j.val].b_val : ℝ)| ≤ (2 : ℝ) ^ (l[j.val].a_bot - 7) := by
            exact_mod_cast hv.2.2.2.2.2.2.2.1.le
          have hm_le : 1 + l[j.val].m_bot ≤ L_eff := hv.2.2.2.2.1
          have ha_le : l[j.val].a_bot ≤ L_eff := hv.2.1.trans hv.2.2.2.1
          dsimp only [e, b]
          show (3 : ℝ) ^ (1 + l[j.val].m_bot) * |(l[j.val].b_val : ℝ)| ≤ (2 : ℝ) ^ (3 * L_eff)
          calc (3 : ℝ) ^ (1 + l[j.val].m_bot) * |(l[j.val].b_val : ℝ)|
              ≤ (2 : ℝ) ^ (2 * (1 + l[j.val].m_bot)) * (2 : ℝ) ^ (l[j.val].a_bot - 7) :=
                mul_le_mul h3_le hb_le (abs_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ (2 * (1 + l[j.val].m_bot) + (l[j.val].a_bot - 7)) := by
                rw [← pow_add]
            _ ≤ (2 : ℝ) ^ (3 * L_eff) := pow_le_pow_right₀ (by norm_num) (by omega)
        · have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ K_eff := by exact_mod_cast hr_lt.le
          exact hr_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hprod_b : (∏ i : Fin m, |(b i : ℝ)|) ≤
          ∏ i : Fin m, (2 : ℝ) ^ (l[i].a_bot - 7) := by
        gcongr with i _
        exact_mod_cast (hmem l[i] (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.1.le
      have hprod_b_lt : (∏ i : Fin m, |(b i : ℝ)|) ≤
          ∏ i : Fin m, (2 : ℝ) ^ l[i].a_bot := by
        refine hprod_b.trans ?_
        gcongr with i _
        · norm_num
        · exact Nat.sub_le _ _
      have hspan_fin : (∑ i : Fin m, l[i].b_top) = (∑ i : Fin m, l[i].a_bot) + spanSum l := by
        have hsum_sp : spanSum l = ∑ i : Fin m, (l[i].b_top - l[i].a_bot) := by
          unfold spanSum
          rw [← List.sum_ofFn]
          congr 1; exact List.ext_getElem (by simp [m]) (fun i h1 h2 => by simp)
        rw [hsum_sp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hv := hmem l[i] (List.getElem_mem i.isLt)
        omega
      have hsmall : ((r : ℝ) * ∏ i : Fin m, |(b i : ℝ)|) <
          (∏ i : Fin m, (2 : ℝ) ^ (T i)) * sup_val ^ (-ε) := by
        have hr_r : (r : ℝ) < (2 : ℝ) ^ K_eff := by exact_mod_cast hr_lt
        have hLHS_le : (r : ℝ) * ∏ i : Fin m, |(b i : ℝ)| <
            (2 : ℝ) ^ (K_eff + ∑ i : Fin m, l[i].a_bot) := by
          have hp_pos : (0 : ℝ) < ∏ i : Fin m, (2 : ℝ) ^ l[i].a_bot := by positivity
          calc (r : ℝ) * ∏ i : Fin m, |(b i : ℝ)|
              ≤ (r : ℝ) * ∏ i : Fin m, (2 : ℝ) ^ l[i].a_bot :=
                mul_le_mul_of_nonneg_left hprod_b_lt (by positivity)
            _ < (2 : ℝ) ^ K_eff * ∏ i : Fin m, (2 : ℝ) ^ l[i].a_bot :=
                mul_lt_mul_of_pos_right hr_r hp_pos
            _ = (2 : ℝ) ^ (K_eff + ∑ i : Fin m, l[i].a_bot) := by
                rw [pow_add, Finset.prod_pow_eq_pow_sum]
        have hRHS_ge : (2 : ℝ) ^ ((∑ i : Fin m, l[i].b_top : ℕ) - 3 * ε * (L_eff : ℝ)) ≤
            (∏ i : Fin m, (2 : ℝ) ^ (T i)) * sup_val ^ (-ε) := by
          have hrp : ((2 : ℝ) ^ (3 * L_eff)) ^ (-ε) ≤ sup_val ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hsup_pos hsup_le (by linarith)
          calc (2 : ℝ) ^ (((∑ i : Fin m, l[i].b_top : ℕ) : ℝ) - 3 * ε * (L_eff : ℝ))
              = (2 : ℝ) ^ (∑ i : Fin m, l[i].b_top) * ((2 : ℝ) ^ (3 * L_eff)) ^ (-ε) := by
                  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) (3 * L_eff),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 2; push_cast; ring
            _ ≤ (∏ i : Fin m, (2 : ℝ) ^ (T i)) * sup_val ^ (-ε) := by
                  rw [Finset.prod_pow_eq_pow_sum]
                  exact mul_le_mul_of_nonneg_left hrp (by positivity)
        have hmid_lt : (2 : ℝ) ^ (K_eff + ∑ i : Fin m, l[i].a_bot) <
            (2 : ℝ) ^ (((∑ i : Fin m, l[i].b_top : ℕ) : ℝ) - 3 * ε * (L_eff : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (K_eff + ∑ i : Fin m, l[i].a_bot)]
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_
          have hsf : ((∑ i : Fin m, l[i].b_top : ℕ) : ℝ) =
              ((∑ i : Fin m, l[i].a_bot : ℕ) : ℝ) + (spanSum l : ℝ) := by exact_mod_cast hspan_fin
          push_cast at hsf ⊢
          linarith [show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (C_tot : ℝ) by positivity]
        exact (lt_trans hLHS_le hmid_lt).trans_le hRHS_ge
      obtain ⟨α, hα_mem, hα_eq⟩ :=
        (hH_spec m hlen1 hlenM).2 T e b (r : ℤ) hTi_pos hbi_ne (by exact_mod_cast hr_pos)
          hr_mod2 hdi hsmall
      have hα_nz : ∃ j, α j ≠ 0 := (hH_spec m hlen1 hlenM).1 α hα_mem
      have hα_bd := hH_bd m hlen1 hlenM α hα_mem
      let S_sum : ℤ := (∑ i : Fin m, α i.castSucc) + α (Fin.last m)
      have hrewrite :
          ∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i - (r : ℤ)) = -S_sum * (r : ℤ) := by
        have h1 : ∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i - (r : ℤ)) =
            (∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i)) -
              (∑ i : Fin m, α i.castSucc) * (r : ℤ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp only [S_sum]; linarith
      by_cases hS0 : S_sum = 0
      · -- Case 2: Sum of coefficients is 0 -> exact interval-merging peeling!
        rw [hS0, neg_zero, zero_mul] at hrewrite
        have hact : ∃ i : Fin m, α i.castSucc ≠ 0 := by
          obtain ⟨j, hj⟩ := hα_nz
          by_cases hlast : j = Fin.last m
          · rw [hlast] at hj
            have hsum_ne : (∑ i : Fin m, α i.castSucc) ≠ 0 := by
              intro hz; dsimp only [S_sum] at hS0; omega
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            exact ⟨i, hi⟩
          · exact ⟨⟨j.val, Fin.lt_last_iff_ne_last.mpr hlast⟩, by simpa using hj⟩
        obtain ⟨l', hl'1, hl'_lt, hval', hspan_peel⟩ :=
          peel_disjoint_streaks_step hval hr_pos hr_lt (fun i => α i.castSucc) hrewrite
            (fun i => hα_bd.1 i.castSucc) hact
        have hih := ih l' (by omega) hl'1 (by omega) hval'
        have hspan_r : (spanSum l : ℝ) ≤ (spanSum l' : ℝ) + (C_tot : ℝ) := by
          exact_mod_cast hspan_peel
        have hsub_len : ((l'.length - 1 : ℕ) : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (l'.length - 1) + 1 ≤ m - 1)
        have hC_nn : (0 : ℝ) ≤ (C_tot : ℝ) := Nat.cast_nonneg _
        nlinarith
      · -- Case 1: Sum of coefficients != 0 -> odd-coprimality 0-bit bottom cutoff!
        have hdvd_all : (2 : ℤ) ^ C_tot ∣ S_sum * (r : ℤ) := by
          have hd : (2 : ℤ) ^ C_tot ∣
              ∑ i : Fin m, α i.castSucc * ((3 : ℤ) ^ (e i) * b i - (r : ℤ)) :=
            Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
              ((pow_dvd_pow (2 : ℤ) (hmem l[i] (List.getElem_mem i.isLt)).2.2.1).trans (hdi i)) _
          rw [hrewrite, neg_mul] at hd; exact dvd_neg.mp hd
        have hd_nat : 2 ^ C_tot ∣ S_sum.natAbs * r := by
          have h1 : ((2 ^ C_tot : ℕ) : ℤ) ∣ S_sum * (r : ℤ) := by simpa using hdvd_all
          have h2 := Int.natAbs_dvd_natAbs.mpr h1
          simpa [Int.natAbs_mul, Int.natAbs_natCast] using h2
        have hcop : Nat.Coprime (2 ^ C_tot) r :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
            (by rcases hr_odd with ⟨k, rfl⟩; omega))
        have hd_S : 2 ^ C_tot ∣ S_sum.natAbs := hcop.dvd_of_dvd_mul_right hd_nat
        have hle_S : 2 ^ C_tot ≤ S_sum.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hS0) hd_S
        have hlt_S : S_sum.natAbs < 2 ^ C_tot := hα_bd.2
        omega

/-! ## 3. Sharp Half-Bandwidth (`0 < δ < 1/2`) Uniform `L^∞` Vanishing -/

/-- **Theorem 1 (`multiStreak_uniform_half_bandwidth_ballot_fourier_vanishing_all`):**
For every `0 < δ < 1/2`, `sup_{1 ≤ |r| < 2^{⌊δ L⌋}} ‖ballotNu 0 0 L r‖ → 0` uniformly over
all non-zero odd and even integers `r` directly on the actual unweighted strict-ballot tree `C_L`. -/
theorem multiStreak_uniform_half_bandwidth_ballot_fourier_vanishing_all
    (hMulti : MultiVariableRSchlickeweiProp) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η := by
  intro η hη
  have hpow_lim : Filter.Tendsto (fun n : ℕ => lamBal ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one lamBal_pos.le lamBal_lt_one
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hpow_lim) η hη
  set M : ℕ := max 1 M₁
  have hlamM_lt : lamBal ^ M < η := by
    have := hM₁ M (le_max_right 1 M₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg lamBal_pos.le _)] at this
    exact this
  set margin : ℝ := 1 - 2 * δ
  have hmarg_pos : 0 < margin := by linarith
  set ε : ℝ := min (1 / 4 : ℝ) (margin / 12)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C_tot, H_fam, hC_ge14, hH_bd, hH_spec⟩ :=
    exists_uniform_Ctot hMulti M (le_max_left 1 M₁) hε_pos
  set Const : ℝ := 8 * (M : ℝ) + 27 + (M : ℝ) * (C_tot : ℝ) + (C_tot : ℝ)
  set L₀ : ℕ := max 64 (Nat.ceil (2 * Const / margin) + 1)
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  set K : ℕ := Nat.floor (δ * (L : ℝ))
  have hK_le : (K : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
  have hL_ge : 2 * Const / margin ≤ (L : ℝ) := by
    have h1 : Nat.ceil (2 * Const / margin) ≤ L := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hConst_le : Const ≤ (margin / 2) * (L : ℝ) := by
    have := (div_le_iff₀ hmarg_pos).mp hL_ge; linarith
  have hgap_r : Const + 3 * ε * (L : ℝ) < (L : ℝ) - 2 * (K : ℝ) := by
    have hε_le : ε ≤ margin / 12 := min_le_right _ _
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    nlinarith
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  have hv_lt : v < K := by
    have hr_o1 : 1 ≤ r_odd := by rcases hr_odd with ⟨k, rfl⟩; omega
    have h2v_lt : 2 ^ v < 2 ^ K := by
      have : 2 ^ v ≤ r.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_right _ hr_o1
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2v_lt
  set K_eff : ℕ := K - v
  set L_eff : ℕ := L - v
  have hro_lt : r_odd < 2 ^ K_eff := by
    by_contra hge; push Not at hge
    have : 2 ^ K ≤ 2 ^ v * r_odd := by
      rw [show K = v + K_eff by omega, pow_add]; exact Nat.mul_le_mul_left _ hge
    rw [← hfac] at this; omega
  have hv_le_L : v ≤ L := by
    have hK_le_L : K ≤ L := by
      have : (K : ℝ) ≤ (L : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
      exact_mod_cast this
    omega
  have hgap_nat : 2 * K_eff + C_tot + 20 ≤ L_eff := by
    have hr_cast : (2 * K_eff + C_tot + 20 : ℝ) ≤ (L_eff : ℝ) := by
      have h1 : (L_eff : ℝ) = (L : ℝ) - (v : ℝ) := Nat.cast_sub hv_le_L
      have h2 : (K_eff : ℝ) = (K : ℝ) - (v : ℝ) := by exact_mod_cast (Nat.cast_sub hv_lt.le)
      have hC_sub : (C_tot : ℝ) + 20 ≤ Const := by
        dsimp only [Const]
        have : (0 : ℝ) ≤ (M : ℝ) * (C_tot : ℝ) := by positivity
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 M₁
        linarith
      have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      have hε_nn : (0 : ℝ) ≤ 3 * ε * (L : ℝ) := by positivity
      linarith
    exact_mod_cast hr_cast
  set t_stop : ℕ := L_eff - C_tot
  have hminL_ge : ∀ t m : ℕ, K_eff ≤ t → t ≤ K_eff + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      M ≤ minLoud L_eff t_stop r_odd t m := by
    intro t m ht_lo ht_hi hle hmt
    by_contra hlt; push Not at hlt
    obtain ⟨streaks, hval, hlen_le, hcov⟩ :=
      exists_quiet_streak_decomp_of_minLoud L_eff t_stop C_tot K_eff r_odd (by omega) hC_ge14
        hr_odd t m ht_lo hle hmt
    have hlenM : streaks.length ≤ M := by omega
    have hspan_bd : (spanSum streaks : ℝ) ≤ (K_eff : ℝ) + (M : ℝ) * (C_tot : ℝ) +
        3 * ε * (L_eff : ℝ) := by
      by_cases hemp : streaks = []
      · subst hemp; simp only [spanSum, List.map_nil, List.sum_nil, Nat.cast_zero]; positivity
      · have hlen1 : 1 ≤ streaks.length := List.length_pos_iff.mpr hemp
        have hbd := multiStreak_schlickewei_total_span_le hε_pos hr_odd hro_lt (by omega)
          H_fam hH_bd hH_spec streaks.length streaks le_rfl hlen1 hlenM hval
        have hsub : ((streaks.length - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : streaks.length - 1 ≤ M)
        nlinarith [Nat.cast_nonneg (α := ℝ) C_tot]
    have hcov_r : (t_stop : ℝ) - (t : ℝ) ≤
        8 * (M : ℝ) + 23 + (spanSum streaks : ℝ) := by
      have hc : ((t_stop - t : ℕ) : ℝ) ≤ ((8 * minLoud L_eff t_stop r_odd t m + 23 + spanSum streaks : ℕ) : ℝ) := by
        exact_mod_cast hcov
      have hml_r : (minLoud L_eff t_stop r_odd t m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
      rw [Nat.cast_sub (by omega : t ≤ t_stop)] at hc
      push_cast at hc; linarith
    have hts_eq : (t_stop : ℝ) = (L_eff : ℝ) - (C_tot : ℝ) := by
      exact_mod_cast (Nat.cast_sub (by omega : C_tot ≤ L_eff))
    have ht_ub : (t : ℝ) ≤ (K_eff : ℝ) + 4 := by exact_mod_cast ht_hi
    have hLeff_eq : (L_eff : ℝ) = (L : ℝ) - (v : ℝ) := Nat.cast_sub hv_le_L
    have hKeff_eq : (K_eff : ℝ) = (K : ℝ) - (v : ℝ) := by
      exact_mod_cast (Nat.cast_sub hv_lt.le)
    have hLeff_le_L : (L_eff : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L_eff ≤ L)
    dsimp only [Const] at hgap_r
    nlinarith [Nat.cast_nonneg (α := ℝ) v]
  have hnu_le := norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop r hr1 v r_odd hfac (by omega)
  have hdep_bd : ∀ t m : ℕ, K_eff ≤ t → t ≤ K_eff + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2Stop L L_eff t_stop t m r_odd ≤ lamBal ^ M := fun t m ht_lo ht_hi hle hmt =>
    (ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd (by omega) (by omega) t m hle).trans
      (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le (hminL_ge t m ht_lo ht_hi hle hmt))
  have hroot := ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K_eff (lamBal ^ M)
    (by omega) (by omega) (by omega) hdep_bd K_eff 0 0 le_rfl (by omega) (by norm_num) le_rfl
  exact (hnu_le.trans hroot).trans_lt hlamM_lt

/-- **Theorem 2 (`multiStreak_uniform_half_bandwidth_shifted_ballot_vanishing`):**
For every fixed odd shift `c ≠ 0` and every `0 < δ < 1/2`,
`sup_{1 ≤ |r| < 2^{⌊δ L⌋}} ‖ballotNu 0 0 L (c * r)‖ → 0` uniformly on actual `C_L`. -/
theorem multiStreak_uniform_half_bandwidth_shifted_ballot_vanishing
    (hMulti : MultiVariableRSchlickeweiProp) (c : ℤ) (hc_odd : c % 2 ≠ 0)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L ((c * r : ℤ) : ZMod (2 ^ L))‖ < η := by
  intro η hη
  have hc_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr (by omega)
  set δ' : ℝ := (δ + 1 / 2) / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'_lt : δ' < 1 / 2 := by dsimp only [δ']; linarith
  have hgap_pos : 0 < δ' - δ := by dsimp only [δ']; linarith
  obtain ⟨L₁, hL₁⟩ :=
    multiStreak_uniform_half_bandwidth_ballot_fourier_vanishing_all hMulti hδ'_pos hδ'_lt η hη
  set c_bits : ℕ := Nat.clog 2 (c.natAbs + 1) + 2
  set L₀ : ℕ := max L₁ (Nat.ceil ((c_bits : ℝ) / (δ' - δ)) + 1)
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  have hL_ge : (c_bits : ℝ) / (δ' - δ) ≤ (L : ℝ) := by
    have h1 : Nat.ceil ((c_bits : ℝ) / (δ' - δ)) ≤ L := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hcb_le : (c_bits : ℝ) ≤ (δ' - δ) * (L : ℝ) :=
    ((div_le_iff₀ hgap_pos).mp hL_ge).trans_eq (mul_comm _ _)
  have hfloor_le : Nat.floor (δ * (L : ℝ)) + c_bits - 1 ≤ Nat.floor (δ' * (L : ℝ)) := by
    refine Nat.le_floor ?_
    have hf : (Nat.floor (δ * (L : ℝ)) : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
    have hcb1 : 1 ≤ c_bits := by omega
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (δ * (L : ℝ)) + c_bits)]
    push_cast; linarith
  have hc_lt : c.natAbs < 2 ^ (c_bits - 1) := by
    have h1 : c.natAbs + 1 ≤ 2 ^ Nat.clog 2 (c.natAbs + 1) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (c.natAbs + 1) ≤ 2 ^ (c_bits - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcr_pos : 1 ≤ (c * r).natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_pos hc_pos hr1
  have hcr_lt : (c * r).natAbs < 2 ^ Nat.floor (δ' * (L : ℝ)) := by
    rw [Int.natAbs_mul]
    calc c.natAbs * r.natAbs
        < 2 ^ (c_bits - 1) * 2 ^ Nat.floor (δ * (L : ℝ)) :=
          Nat.mul_lt_mul'' hc_lt hr_lt
      _ = 2 ^ (Nat.floor (δ * (L : ℝ)) + c_bits - 1) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ Nat.floor (δ' * (L : ℝ)) := Nat.pow_le_pow_right (by decide) hfloor_le
  exact hL₁ L (le_trans (le_max_left _ _) hL) (c * r) hcr_pos hcr_lt

/-! ## 4. Principal Declaration (`#604`) -/

/-- **Principal Declaration (`#604`):**
Bundles the three unconditional `0`-axiom building blocks on actual `C_L`
(`ballotAdaptU2Stop_le_lamBal_pow_minLoud`, `exists_quiet_streak_decomp_of_minLoud`,
`peel_disjoint_streaks_step`) together with (under textbook `(M + 1)`-variable `S = {∞, 2, 3}`
Schlickewei `MultiVariableRSchlickeweiProp`):
- full uniform `L^∞` vanishing across the entire sharp half-bandwidth `0 < δ < 1/2` for all
  non-zero odd and even `r`, and
- full uniform `L^∞` vanishing across `0 < δ < 1/2` for all fixed odd shifts `c ≠ 0`. -/
theorem actual_ballot_tree_half_bandwidth_uniform_vanishing_and_interval_peeling_core :
    (∀ (L L_eff t_stop r : ℕ), t_stop ≤ L_eff → L_eff ≤ L →
      ∀ t m : ℕ, 2 ^ t ≤ 3 ^ m →
      ballotAdaptU2Stop L L_eff t_stop t m r ≤ lamBal ^ (minLoud L_eff t_stop r t m)) ∧
    (∀ (L_eff t_stop C_lo K_eff r : ℕ), t_stop + C_lo ≤ L_eff → 14 ≤ C_lo → Odd r →
      ∀ t m : ℕ, K_eff ≤ t → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ∃ streaks : List QuietStreakRec,
        IsValidDisjointStreaks L_eff C_lo K_eff r streaks ∧
        streaks.length ≤ minLoud L_eff t_stop r t m + 1 ∧
        t_stop - t ≤ 8 * minLoud L_eff t_stop r t m + 23 + spanSum streaks) ∧
    (∀ (L_eff C_lo K_eff r C_tot : ℕ) (l : List QuietStreakRec),
      IsValidDisjointStreaks L_eff C_lo K_eff r l →
      1 ≤ r → r < 2 ^ K_eff →
      ∀ α : Fin l.length → ℤ,
      (∑ i : Fin l.length, α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ)) = 0) →
      (∀ i : Fin l.length, (α i).natAbs < 2 ^ C_tot) →
      (∃ i : Fin l.length, α i ≠ 0) →
      ∃ l' : List QuietStreakRec,
        1 ≤ l'.length ∧ l'.length < l.length ∧
        IsValidDisjointStreaks L_eff C_lo K_eff r l' ∧
        spanSum l ≤ spanSum l' + C_tot) ∧
    (MultiVariableRSchlickeweiProp →
      (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
            ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) ∧
      (∀ c : ℤ, c % 2 ≠ 0 → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          ∀ r : ℤ, 1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
            ‖ballotNu 0 0 L ((c * r : ℤ) : ZMod (2 ^ L))‖ < η)) :=
  ⟨ballotAdaptU2Stop_le_lamBal_pow_minLoud,
   exists_quiet_streak_decomp_of_minLoud,
   fun _ _ _ _ _ _ hval hr1 hrlt α hsum hbd hact =>
     peel_disjoint_streaks_step hval hr1 hrlt α hsum hbd hact,
   fun hMulti =>
     ⟨fun _ hδ0 hδ2 => multiStreak_uniform_half_bandwidth_ballot_fourier_vanishing_all hMulti hδ0 hδ2,
      fun c hc _ hδ0 hδ2 =>
        multiStreak_uniform_half_bandwidth_shifted_ballot_vanishing hMulti c hc hδ0 hδ2⟩⟩

end

end CollatzAnalytic.HalfBandwidthLinearDeltaBallotVanishingCore

/- APAF Bioinformatics | HalfBandwidthLinearDeltaBallotVanishingCore.lean | Approved | 2026-12-20 -/
