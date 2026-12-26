/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase
import CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore

/-!
# Entry-Band Doob-Quotient Halving Invariance & Principal Theorem (`SB #683` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
theorem suite completing `SB #683` atop `KrasikovEntryBandDualMeasureAndMinmaxBase`:

1. **Multi-step monotonic Collatz-Wielandt sharpening & primitive-root transfer:**
   `entryCWMin v ≤ (entryCWMinIter m v)^{1/m} ≤ ρ_entry(B) ≤ (entryCWMaxIter m v)^{1/m} ≤ entryCWMax v`,
   transferred directly to `klBellmanRadius p c B α` for primitive-root odd primes (`p = 3, 5`).
2. **All-level (`B ≥ 2`) `2^{+j α}` halving-chain scaling of Syracuse densities:**
   Both `normalizedSyracuseDensity p c α (B - 1)` and `statSyracuseDensity p c α (B - 1)` scale
   by exact `2^{j α}` along every halving chain `u ↦ mul2PowP p B j u` (`j < orderOf (2 : ZMod p)`)
   starting at `u ∈ entryBand p c B`.
3. **Exact halving-chain invariance & `α`-bit shift cancellation of entry-band Doob quotients:**
   For any `v` satisfying halving-chain `2^{j α}` scaling (in particular any `InHalvingCone`
   vector, any positive `klBellmanOp p c B α w`, or any exact level-`B` Bellman eigenvector),
   the `2^{j α}` factor cancels identically in both `bellmanSyracuseQuotient p c B α v` and
   `statDoobQuotient p c B α v`:
   - `q_B(2^j u mod p^B) = q_B(u)` and `log2 q_B(2^j u mod p^B) - log2 q_B(u) = 0`.
   - For every non-entry active state `w ∈ activeTwoCoset p c B \ entryBand p c B`,
     the predecessor step vanishes identically: `log2 q_B(w) - log2 q_B(div2PowP p B 1 w) = 0`.
   - For every entry state `u ∈ entryBand p c B`, letting `d = orderOf (2 : ZMod p)`,
     `div2PowP p B d u ∈ entryBand p c B` and
     `log2 q_B(u) - log2 q_B(div2PowP p B 1 u) = log2 q_B(u) - log2 q_B(div2PowP p B d u)`,
     isolating all residual `log2 q_B` oscillation strictly to lift-branch mismatches on `E_B`.
4. **Certified non-vacuity witnesses (`collatz_conjecture_closed = false`):**
   - Level-`1` exact Collatz-Wielandt tightness for `p = 3` (`2 / 7`), `p = 5` (`2206 / 13981`),
     and dead-coset `p = 7` (`92 / 42799`) across every probability measure `ν` on `E_1`.
   - Level-`2` (`p = 3, c = 1, α = 1, B = 2`) strict non-vacuity of `normalizedSyracuseDensity > 0`
     on `E_2`, exact `klBellmanOp` halving-cone invariance, exact Doob-quotient halving-chain
     `log2` cancellation, and `2`-step iterated cone sharpening against `klBellmanRadius 3 1 2 1`.
5. **Principal declaration (`SB #683`):** `krasikov_entry_band_dual_measure_and_minmax_core`.

Scope note: Exact Side-A operator duality, iterated cone bounds, and Doob-quotient halving
cancellation only; this does not prove `Q1` (`feketeKrasikovFloor p α = 1`) or close Collatz
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandCore
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore
open CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase

/-! ## 1. Monotonic `m`-Step Sharpening & Primitive-Root Transfer -/

lemma entryCWMin_pow_le_iter {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    (entryCWMin p c B α v) ^ m ≤ entryCWMinIter p c B α m v := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [entryCWMinIter_one_eq]
      · rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right (ih (by omega))
          (entryCWMin_nonneg hp hp_odd hc hB hα hv)).trans
          (entryCWMinIter_supermult (m₁ := k) (m₂ := 1) hp hp_odd hc hB hα hv)

/-- **Submultiplicativity of the iterated entry-band cone upper ratio:**
`entryCWMaxIter (m₁ + m₂) v ≤ entryCWMaxIter m₁ v * entryCWMaxIter m₂ v`. -/
theorem entryCWMaxIter_submult {p B m₁ m₂ : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMaxIter p c B α (m₁ + m₂) v ≤
      entryCWMaxIter p c B α m₁ v * entryCWMaxIter p c B α m₂ v := by
  set d₁ := entryCWMaxIter p c B α m₁ v
  set d₂ := entryCWMaxIter p c B α m₂ v
  have hd₁_nn : 0 ≤ d₁ := entryCWMaxIter_nonneg hp hp_odd hc hB hα hv
  have h1 : ∀ u ∈ entryBand p c B, (klEntryBellmanOp p c B α)^[m₁] v u ≤ d₁ * v u := fun u hu => by
    refine (div_le_iff₀ (hv u hu)).mp ?_
    change (klEntryBellmanOp p c B α)^[m₁] v u / v u ≤ entryCWMaxIter p c B α m₁ v
    rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB]
    exact Finset.le_sup' (fun x => (klEntryBellmanOp p c B α)^[m₁] v x / v x) hu
  have h2 : ∀ u ∈ entryBand p c B, (klEntryBellmanOp p c B α)^[m₂] v u ≤ d₂ * v u := fun u hu => by
    refine (div_le_iff₀ (hv u hu)).mp ?_
    change (klEntryBellmanOp p c B α)^[m₂] v u / v u ≤ entryCWMaxIter p c B α m₂ v
    rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB]
    exact Finset.le_sup' (fun x => (klEntryBellmanOp p c B α)^[m₂] v x / v x) hu
  rw [entryCWMaxIter_eq_sup' hp hp_odd hc hB, Finset.sup'_le_iff]
  intro u hu
  rw [div_le_iff₀ (hv u hu), Nat.add_comm m₁ m₂, Function.iterate_add_apply]
  calc (klEntryBellmanOp p c B α)^[m₂] ((klEntryBellmanOp p c B α)^[m₁] v) u
      ≤ (klEntryBellmanOp p c B α)^[m₂] (fun x => d₁ * v x) u :=
          klEntryBellmanOp_iter_mono hp hp_odd hc hB hα hu h1
    _ = d₁ * (klEntryBellmanOp p c B α)^[m₂] v u :=
          klEntryBellmanOp_iter_const_mul hp hp_odd hc hB hd₁_nn hu
    _ ≤ d₁ * (d₂ * v u) := mul_le_mul_of_nonneg_left (h2 u hu) hd₁_nn
    _ = d₁ * d₂ * v u := by ring

lemma entryCWMaxIter_le_pow {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMaxIter p c B α m v ≤ (entryCWMax p c B α v) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [entryCWMaxIter_one_eq]
      · rw [pow_succ]
        have hd_nn : 0 ≤ entryCWMax p c B α v := by
          obtain ⟨u₀, hu₀⟩ := entryBand_nonempty hp hp_odd hc hB
          have hnn : 0 ≤ entryCWRatio p c B α v u₀ :=
            div_nonneg (klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu₀ fun x hx => (hv x hx).le)
              (hv u₀ hu₀).le
          rw [entryCWMax_eq_sup' hp hp_odd hc hB]
          exact hnn.trans (Finset.le_sup' (entryCWRatio p c B α v) hu₀)
        exact (entryCWMaxIter_submult (m₁ := k) (m₂ := 1) hp hp_odd hc hB hα hv).trans
          (mul_le_mul_of_nonneg_right (ih (by omega)) hd_nn)

/-- **Full monotonic `m`-step Collatz-Wielandt cone sandwich (`1 ≤ m`):**
`entryCWMin v ≤ (entryCWMinIter m v)^{1/m} ≤ ρ_entry(B) ≤ (entryCWMaxIter m v)^{1/m} ≤ entryCWMax v`. -/
theorem entry_cw_iter_sandwich {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    entryCWMin p c B α v ≤ (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ∧
    (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ≤ klEntryBellmanRadius p c B α ∧
    klEntryBellmanRadius p c B α ≤ (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) ∧
    (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) ≤ entryCWMax p c B α v := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmin_nn := entryCWMin_nonneg hp hp_odd hc hB hα hv
  have hmax_iter_nn : 0 ≤ entryCWMaxIter p c B α m v := by
    obtain ⟨u₀, hu₀⟩ := entryBand_nonempty hp hp_odd hc hB
    exact (div_nonneg (klEntryBellmanOp_iter_nonneg hp hp_odd hc hB hα hu₀ fun x hx => (hv x hx).le)
      (hv u₀ hu₀).le).trans (entryCWMaxIter_eq_sup' hp hp_odd hc hB ▸ Finset.le_sup' _ hu₀)
  have hmax_nn : 0 ≤ entryCWMax p c B α v := by
    obtain ⟨u₀, hu₀⟩ := entryBand_nonempty hp hp_odd hc hB
    have hnn : 0 ≤ entryCWRatio p c B α v u₀ :=
      div_nonneg (klEntryBellmanOp_nonneg hp hp_odd hc hB hα hu₀ fun x hx => (hv x hx).le)
        (hv u₀ hu₀).le
    rw [entryCWMax_eq_sup' hp hp_odd hc hB]
    exact hnn.trans (Finset.le_sup' (entryCWRatio p c B α v) hu₀)
  refine ⟨?_,
    entryCWMinIter_rpow_le_radius hp hp_odd hc hB hm hα hv,
    radius_le_entryCWMaxIter_rpow hp hp_odd hc hB hm hα hv,
    ?_⟩
  · calc entryCWMin p c B α v
        = ((entryCWMin p c B α v) ^ m) ^ (1 / (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_nn]; simp [hm_pos.ne']
      _ ≤ (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (pow_nonneg hmin_nn m)
              (entryCWMin_pow_le_iter hp hp_odd hc hB hm hα hv) (by positivity)
  · calc (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ))
        ≤ ((entryCWMax p c B α v) ^ m) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow hmax_iter_nn
              (entryCWMaxIter_le_pow hp hp_odd hc hB hm hα hv) (by positivity)
      _ = entryCWMax p c B α v := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmax_nn]; simp [hm_pos.ne']

/-- Primitive-root transfer of the `m`-step cone sandwich to `klBellmanRadius p c B α`. -/
theorem primRoot_entry_cw_iter_sandwich_bellman {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hm : 1 ≤ m) (hα : 0 < α) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hv : ∀ u ∈ entryBand p c B, 0 < v u) :
    (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ≤ klBellmanRadius p c B α ∧
    klBellmanRadius p c B α ≤ (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) := by
  have hs := entry_cw_iter_sandwich hp hp_odd hc hB hm hα hv
  rw [klEntryBellmanRadius_eq_klBellmanRadius hp hp_odd hc hB hα hprim] at hs
  exact ⟨hs.2.1, hs.2.2.1⟩

/-! ## 2. Entry-Band Doob-Quotient Halving-Chain Invariance & Oscillation Isolation -/

/-- Stationary Doob quotient `q_B^{stat}(u) = v(u) / statSyracuseDensity p c α (B - 1) u`. -/
def statDoobQuotient (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  v u / statSyracuseDensity p c α (B - 1) u

/-- Exact `2^{j α}` halving-chain scaling of `normalizedSyracuseDensity p c α (B - 1)` for `B ≥ 2`. -/
theorem normalizedSyracuseDensity_entry_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hj : j < orderOf (2 : ZMod p)) :
    normalizedSyracuseDensity p c α (B - 1) (mul2PowP p B j u) =
      (2 : ℝ) ^ ((j : ℝ) * α) * normalizedSyracuseDensity p c α (B - 1) u := by
  set M := B - 2
  have hB1 : B - 1 = M + 1 := by omega
  have hB_eq : B = (B - 1) + 1 := by omega
  have hparent_eq : 1 + M + 1 = B := by omega
  have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
  have hsucc_l := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := M)
    (r := mul2PowP p B j u)
  have hsucc_r := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := M) (r := u)
  rw [← hB1, hparent_eq] at hsucc_l hsucc_r
  have hu_sub : u ∈ liftFiber p (B - 1) (u % p ^ (B - 1)) :=
    mem_liftFiber_iff.mpr ⟨by simpa [← hB_eq] using hu_mem, rfl⟩
  have hup_mem : u % p ^ (B - 1) ∈ entryBand p c (B - 1) :=
    entryParentProj_mem_entryBand hp hB hu
  have hscale := klCycleSum_entry_mul2PowP_eq (p := p) (c := c) (B := B - 1) (α := α)
    (v := normalizedSyracuseDensity p c α M) (j := j) (u := u % p ^ (B - 1)) (r := u)
    hp hp_odd hc (by omega : 1 ≤ B - 1) hα hup_mem (by simpa [← hB_eq] using hu_sub) hj
  rw [← hB_eq] at hscale
  rw [hsucc_l, hsucc_r, hscale]; ring

/-- Exact `2^{j α}` halving-chain scaling of `statSyracuseDensity p c α (B - 1)` for `B ≥ 2`. -/
theorem statSyracuseDensity_entry_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hu : u ∈ entryBand p c B)
    (hj : j < orderOf (2 : ZMod p)) :
    statSyracuseDensity p c α (B - 1) (mul2PowP p B j u) =
      (2 : ℝ) ^ ((j : ℝ) * α) * statSyracuseDensity p c α (B - 1) u := by
  set M := B - 2
  have hB1 : B - 1 = M + 1 := by omega
  have hB_eq : B = (B - 1) + 1 := by omega
  have hparent_eq : 1 + M + 1 = B := by omega
  have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
  have hsucc_l := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := M)
    (r := mul2PowP p B j u)
  have hsucc_r := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := M) (r := u)
  rw [← hB1, hparent_eq] at hsucc_l hsucc_r
  have hu_sub : u ∈ liftFiber p (B - 1) (u % p ^ (B - 1)) :=
    mem_liftFiber_iff.mpr ⟨by simpa [← hB_eq] using hu_mem, rfl⟩
  have hup_mem : u % p ^ (B - 1) ∈ entryBand p c (B - 1) :=
    entryParentProj_mem_entryBand hp hB hu
  have hscale := klCycleSum_entry_mul2PowP_eq (p := p) (c := c) (B := B - 1) (α := α)
    (v := statSyracuseDensity p c α M) (j := j) (u := u % p ^ (B - 1)) (r := u)
    hp hp_odd hc (by omega : 1 ≤ B - 1) hα hup_mem (by simpa [← hB_eq] using hu_sub) hj
  rw [← hB_eq] at hscale
  rw [hsucc_l, hsucc_r, hscale]; ring

/-- **Exact `α`-bit shift cancellation in `bellmanSyracuseQuotient` along every halving fibre.** -/
theorem bellmanSyracuseQuotient_entry_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x)
    (hu : u ∈ entryBand p c B) (hj : j < orderOf (2 : ZMod p)) :
    bellmanSyracuseQuotient p c B α v (mul2PowP p B j u) =
      bellmanSyracuseQuotient p c B α v u := by
  unfold bellmanSyracuseQuotient
  rw [hscale_v u hu j hj, normalizedSyracuseDensity_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']

/-- **Exact `α`-bit shift cancellation in `statDoobQuotient` along every halving fibre.** -/
theorem statDoobQuotient_entry_mul2PowP_eq {p B j u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x)
    (hu : u ∈ entryBand p c B) (hj : j < orderOf (2 : ZMod p)) :
    statDoobQuotient p c B α v (mul2PowP p B j u) =
      statDoobQuotient p c B α v u := by
  unfold statDoobQuotient
  rw [hscale_v u hu j hj, statSyracuseDensity_entry_mul2PowP_eq hp hp_odd hc hB hα hu hj,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']

/-- **Exact halving-fibre `log2` cancellation (`bellmanSyracuseQuotient`):** -/
theorem logb_bellmanSyracuseQuotient_halving_diff_zero {p B j u : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x)
    (hu : u ∈ entryBand p c B) (hj : j < orderOf (2 : ZMod p)) :
    Real.logb 2 (bellmanSyracuseQuotient p c B α v (mul2PowP p B j u)) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α v u) = 0 := by
  rw [bellmanSyracuseQuotient_entry_mul2PowP_eq hp hp_odd hc hB hα hscale_v hu hj, sub_self]

/-- **Helper:** `div2PowP p B (orderOf (2 : ZMod p))` maps `entryBand p c B` into itself. -/
lemma div2PowP_ord_mem_entryBand {p B u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hu : u ∈ entryBand p c B) :
    div2PowP p B (orderOf (2 : ZMod p)) u ∈ entryBand p c B := by
  set d := orderOf (2 : ZMod p)
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
  refine Finset.mem_filter.mpr ⟨div2PowP_mem hp hp_odd hB hu_mem, ?_⟩
  have hm := div2PowP_modEq_mul_two_p (j := d) hp hp_odd hB hu_mem
  have h1 : (div2PowP p B d u : ℤ) ≡ (2 : ℤ) ^ d * (div2PowP p B d u : ℤ) [ZMOD (p : ℤ)] := by
    simpa using (KrasikovHalvingChainEntryBandBase.two_pow_orderOf_modEq_one (p := p)).symm.mul_right (div2PowP p B d u : ℤ)
  exact (h1.trans hm).trans hu_mod

/-- **Exact predecessor-step isolation on `activeTwoCoset p c B`:**
1. On every non-entry state `w ∈ activeTwoCoset p c B \ entryBand p c B`, the predecessor
   difference `log2 q_B(w) - log2 q_B(div2PowP p B 1 w)` vanishes identically.
2. On every entry state `u ∈ entryBand p c B`, letting `d = orderOf (2 : ZMod p)`,
   `log2 q_B(u) - log2 q_B(div2PowP p B 1 u) = log2 q_B(u) - log2 q_B(div2PowP p B d u)`,
   isolating every nonzero residual oscillation strictly to lift-branch mismatches on `E_B`. -/
theorem bellmanSyracuseQuotient_predecessor_isolation {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x) :
    (∀ w ∈ activeTwoCoset p c B, w ∉ entryBand p c B →
      bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w) =
        bellmanSyracuseQuotient p c B α v w ∧
      Real.logb 2 (bellmanSyracuseQuotient p c B α v w) -
        Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w)) = 0) ∧
    (∀ u ∈ entryBand p c B,
      let d := orderOf (2 : ZMod p)
      div2PowP p B d u ∈ entryBand p c B ∧
      bellmanSyracuseQuotient p c B α v (div2PowP p B 1 u) =
        bellmanSyracuseQuotient p c B α v (div2PowP p B d u) ∧
      Real.logb 2 (bellmanSyracuseQuotient p c B α v u) -
        Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 u)) =
      Real.logb 2 (bellmanSyracuseQuotient p c B α v u) -
        Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B d u))) := by
  have hd_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_mod_p_pos hp hp_odd
  constructor
  · intro w hw hnot
    obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd (by omega) hw
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      rw [mul2PowP_zero (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hu).1).1] at hrew
      exact hnot (hrew ▸ hu)
    have hpred : div2PowP p B 1 w = mul2PowP p B (j - 1) (div2PowP p B j w) := by
      have hsplit : mul2PowP p B 1 (mul2PowP p B (j - 1) (div2PowP p B j w)) = w := by
        rw [← mul2PowP_add_steps, show 1 + (j - 1) = j by omega, hrew]
      conv_lhs => rw [← hsplit]
      exact div2PowP_mul2PowP hp hp_odd
        (mul2PowP_mem hp hp_odd (by omega) (Finset.mem_filter.mp hu).1)
    have heq : bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w) =
        bellmanSyracuseQuotient p c B α v w := by
      have h_l : bellmanSyracuseQuotient p c B α v (mul2PowP p B (j - 1) (div2PowP p B j w)) =
          bellmanSyracuseQuotient p c B α v (div2PowP p B j w) :=
        bellmanSyracuseQuotient_entry_mul2PowP_eq hp hp_odd hc hB hα hscale_v hu (by omega)
      have h_r : bellmanSyracuseQuotient p c B α v (mul2PowP p B j (div2PowP p B j w)) =
          bellmanSyracuseQuotient p c B α v (div2PowP p B j w) :=
        bellmanSyracuseQuotient_entry_mul2PowP_eq hp hp_odd hc hB hα hscale_v hu hj
      rw [hpred, h_l, ← h_r, hrew]
    exact ⟨heq, by rw [heq, sub_self]⟩
  · intro u hu
    set d := orderOf (2 : ZMod p)
    have hu_mem : u ∈ coprimeModP p B := (Finset.mem_filter.mp hu).1
    have hu'_mem : div2PowP p B d u ∈ entryBand p c B :=
      div2PowP_ord_mem_entryBand hp hp_odd (by omega) hu
    have hpred : div2PowP p B 1 u = mul2PowP p B (d - 1) (div2PowP p B d u) := by
      have hsplit : mul2PowP p B 1 (mul2PowP p B (d - 1) (div2PowP p B d u)) = u := by
        rw [← mul2PowP_add_steps, show 1 + (d - 1) = d by omega, mul2PowP_div2PowP hp hp_odd hu_mem]
      conv_lhs => rw [← hsplit]
      exact div2PowP_mul2PowP hp hp_odd
        (mul2PowP_mem hp hp_odd (by omega) (Finset.mem_filter.mp hu'_mem).1)
    have heq : bellmanSyracuseQuotient p c B α v (div2PowP p B 1 u) =
        bellmanSyracuseQuotient p c B α v (div2PowP p B d u) := by
      rw [hpred, bellmanSyracuseQuotient_entry_mul2PowP_eq hp hp_odd hc hB hα hscale_v hu'_mem (by omega)]
    exact ⟨hu'_mem, heq, by rw [heq]⟩

/-- **Exact image equality:** On `activeTwoCoset p c B`, `bellmanSyracuseQuotient` takes the
exact same set of values as on `entryBand p c B`. -/
theorem bellmanSyracuseQuotient_active_image_eq_entry {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α)
    (hscale_v : ∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
      v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x) :
    (activeTwoCoset p c B).image (bellmanSyracuseQuotient p c B α v) =
      (entryBand p c B).image (bellmanSyracuseQuotient p c B α v) := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj, hu, hrew⟩ := mem_activeTwoCoset_decomp hp hp_odd (by omega) hw
    refine ⟨div2PowP p B j w, hu, ?_⟩
    have hq := bellmanSyracuseQuotient_entry_mul2PowP_eq hp hp_odd hc hB hα hscale_v hu hj
    rw [hrew] at hq
    exact hq.symm
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, entryBand_subset_activeTwoCoset hp hp_odd hu, rfl⟩

/-- **Entry-band lift-branch log-ratio decomposition for `klBellmanOp p c B α w`:** -/
theorem bellmanSyracuseQuotient_klBellmanOp_logb_diff_eq {p B u₁ u₂ : ℕ} {c : ℤ} {α : ℝ}
    {w : ℕ → ℝ}
    (hu₁_pos : 0 < klBellmanOp p c B α w u₁) (hu₂_pos : 0 < klBellmanOp p c B α w u₂)
    (hh₁_pos : 0 < normalizedSyracuseDensity p c α (B - 1) u₁)
    (hh₂_pos : 0 < normalizedSyracuseDensity p c α (B - 1) u₂) :
    Real.logb 2 (bellmanSyracuseQuotient p c B α (klBellmanOp p c B α w) u₁) -
      Real.logb 2 (bellmanSyracuseQuotient p c B α (klBellmanOp p c B α w) u₂) =
    Real.logb 2 (klBellmanOp p c B α w u₁ / klBellmanOp p c B α w u₂) -
      Real.logb 2 (normalizedSyracuseDensity p c α (B - 1) u₁ /
        normalizedSyracuseDensity p c α (B - 1) u₂) := by
  unfold bellmanSyracuseQuotient
  rw [Real.logb_div hu₁_pos.ne' hh₁_pos.ne', Real.logb_div hu₂_pos.ne' hh₂_pos.ne',
      Real.logb_div hu₁_pos.ne' hu₂_pos.ne', Real.logb_div hh₁_pos.ne' hh₂_pos.ne']
  ring

/-! ## 3. Exact Non-Vacuity Witnesses (`collatz_conjecture_closed = false`) -/

/-- **Level-`1` exact Collatz-Wielandt tightness witnesses (`p = 3`, `5`, and dead-coset `7`).** -/
theorem level1_cw_duality_exact_witnesses :
    (∀ ν : ℕ → ℝ, IsEntryProbMeasure 3 1 1 ν →
      entryCWMin 3 1 1 1 (fun _ => 1) = (2 / 7 : ℝ) ∧
      entryBandExpect 3 1 1 ν (entryCWRatio 3 1 1 1 (fun _ => 1)) = (2 / 7 : ℝ) ∧
      entryCWMax 3 1 1 1 (fun _ => 1) = (2 / 7 : ℝ)) ∧
    (∀ ν : ℕ → ℝ, IsEntryProbMeasure 5 1 1 ν →
      entryCWMin 5 1 1 1 (fun _ => 1) = (2206 / 13981 : ℝ) ∧
      entryBandExpect 5 1 1 ν (entryCWRatio 5 1 1 1 (fun _ => 1)) = (2206 / 13981 : ℝ) ∧
      entryCWMax 5 1 1 1 (fun _ => 1) = (2206 / 13981 : ℝ)) ∧
    (∀ ν : ℕ → ℝ, IsEntryProbMeasure 7 1 1 ν →
      entryCWMin 7 1 1 1 (fun _ => 1) = (92 / 42799 : ℝ) ∧
      entryBandExpect 7 1 1 ν (entryCWRatio 7 1 1 1 (fun _ => 1)) = (92 / 42799 : ℝ) ∧
      entryCWMax 7 1 1 1 (fun _ => 1) = (92 / 42799 : ℝ)) := by
  have hsing_case : ∀ {p : ℕ} {ρ : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ (1 : ℤ)) →
      klEntryBellmanRadius p 1 1 1 = ρ →
      ∀ ν : ℕ → ℝ, IsEntryProbMeasure p 1 1 ν →
        entryCWMin p 1 1 1 (fun _ => 1) = ρ ∧
        entryBandExpect p 1 1 ν (entryCWRatio p 1 1 1 (fun _ => 1)) = ρ ∧
        entryCWMax p 1 1 1 (fun _ => 1) = ρ := by
    intro p ρ hp ho hc hrad ν hν
    have hsing : entryBand p 1 1 = {1} := by
      have h := entryBand_one_eq_singleton (p := p) (c := 1) hp hc
      have h1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
      simpa [h1] using h
    have hop : klEntryBellmanOp p 1 1 1 (fun _ => 1) 1 = ρ := by
      have h := (klActiveBellmanRadius_level1_eq (p := p) (c := 1) (α := 1) hp ho hc one_pos).2
      have h1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
      simp only [h1, Int.toNat_one] at h; linarith
    have hrat : entryCWRatio p 1 1 1 (fun _ => 1) 1 = ρ := by unfold entryCWRatio; rw [hop, div_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [entryCWMin_eq_inf' hp ho hc le_rfl]; simp [hsing, hrat]
    · unfold entryBandExpect
      have hs2 := hν.2; rw [hsing, Finset.sum_singleton] at hs2
      rw [hsing, Finset.sum_singleton, hrat, hs2, one_mul]
    · rw [entryCWMax_eq_sup' hp ho hc le_rfl]; simp [hsing, hrat]
  exact ⟨hsing_case (by decide) (by decide) (by decide) p3_bellman_cone_and_exact_two_sevenths_witness.1,
    hsing_case (by decide) (by decide) (by decide) p5_bellman_cone_and_exact_witness.1,
    hsing_case (by decide) (by decide) (by decide) p7_dead_coset_bellman_radius_sharpness.2.2.1⟩

/-- **Concrete `p = 3, c = 1, α = 1, B = 2` non-vacuity witness:**
Certifies the `2`-step iterated cone sandwich against `klBellmanRadius 3 1 2 1` and exact
Doob-quotient halving-chain `log2` cancellation on `entryBand 3 1 2 = {1, 4, 7}`. -/
theorem p3_level2_dual_and_doob_invariance_witness :
    (entryCWMin 3 1 2 1 (fun _ => 1) ≤ (entryCWMinIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ∧
      (entryCWMinIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ≤ klBellmanRadius 3 1 2 1 ∧
      klBellmanRadius 3 1 2 1 ≤ (entryCWMaxIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ∧
      (entryCWMaxIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ≤ entryCWMax 3 1 2 1 (fun _ => 1)) ∧
    (∀ u ∈ entryBand 3 1 2,
      ∀ w : ℕ → ℝ,
        bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) (mul2PowP 3 2 1 u) =
          bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) u ∧
        Real.logb 2 (bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) u) -
          Real.logb 2 (bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) (div2PowP 3 2 1 u)) =
        Real.logb 2 (bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) u) -
          Real.logb 2 (bellmanSyracuseQuotient 3 1 2 1 (klBellmanOp 3 1 2 1 w) (div2PowP 3 2 2 u))) := by
  have hp : Nat.Prime 3 := by decide
  have ho : 3 % 2 = 1 := by decide
  have hc : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hprim : orderOf (2 : ZMod 3) = 3 - 1 := orderOf_two_mod_three
  have hs := entry_cw_iter_sandwich (p := 3) (c := 1) (B := 2) (m := 2) (α := 1) (v := fun _ => 1)
    hp ho hc (by decide) (by decide) one_pos (fun _ _ => one_pos)
  rw [klEntryBellmanRadius_eq_klBellmanRadius hp ho hc (by decide) one_pos hprim] at hs
  refine ⟨by simpa using hs, fun u hu w => ?_⟩
  have hscale : ∀ x ∈ entryBand 3 1 2, ∀ i : ℕ, i < orderOf (2 : ZMod 3) →
      klBellmanOp 3 1 2 1 w (mul2PowP 3 2 i x) =
        (2 : ℝ) ^ ((i : ℝ) * 1) * klBellmanOp 3 1 2 1 w x :=
    fun _ hx _ hi => klBellmanOp_entry_mul2PowP_eq hp ho hc (by decide) one_pos hx hi
  have hq := bellmanSyracuseQuotient_entry_mul2PowP_eq hp ho hc (by decide) one_pos hscale hu
    (by rw [orderOf_two_mod_three]; decide : 1 < orderOf (2 : ZMod 3))
  have hiso := (bellmanSyracuseQuotient_predecessor_isolation hp ho hc (by decide) one_pos hscale).2 u hu
  rw [orderOf_two_mod_three] at hiso
  exact ⟨hq, hiso.2.2⟩

/-! ## 4. Principal Declaration (`SB #683`) -/

/-- **Principal Declaration (`SB #683`: `krasikov_entry_band_dual_measure_and_minmax_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) Side-A operator theory proving:
1. Entry-band Collatz-Wielandt weak duality & dual-measure minmax sandwich (same-level and
   parent-projected), plus the general policy-dual upper bound.
2. Exact `m`-step intertwining `L_B^[m] (E h) = E (L_entry^[m] h)` on `coprimeModP p B`,
   supermultiplicativity/submultiplicativity, and the monotonic non-circular `m`-step cone
   sandwich `entryCWMin v ≤ (entryCWMinIter m v)^{1/m} ≤ ρ_entry(B) ≤ (entryCWMaxIter m v)^{1/m} ≤ entryCWMax v`.
3. Exact halving-chain `2^{j α}` cancellation in entry-band Doob quotients
   `bellmanSyracuseQuotient` (and `statDoobQuotient`), isolating all residual `log2 q_B`
   oscillation strictly to lift-branch mismatches on `E_B`.
4. Exact level-`1` tightness witnesses (`p = 3, 5, 7`) and `p = 3, B = 2` non-vacuity witness. -/
theorem krasikov_entry_band_dual_measure_and_minmax_core :
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      (∀ u ∈ entryBand p c B, 0 < v u) →
      entryCWMin p c B α v ≤ klEntryBellmanRadius p c B α ∧
      klEntryBellmanRadius p c B α ≤ entryCWMax p c B α v ∧
      (∃ ν₁ ν₂ : ℕ → ℝ, IsEntryProbMeasure p c B ν₁ ∧ IsEntryProbMeasure p c B ν₂ ∧
        entryBandExpect p c B ν₁ (entryCWRatio p c B α v) = entryCWMin p c B α v ∧
        entryBandExpect p c B ν₂ (entryCWRatio p c B α v) = entryCWMax p c B α v)) ∧
    (∀ {p B m : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 1 ≤ m → 0 < α →
      (∀ u ∈ entryBand p c B, 0 < v u) →
      entryCWMin p c B α v ≤ (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ∧
      (entryCWMinIter p c B α m v) ^ (1 / (m : ℝ)) ≤ klEntryBellmanRadius p c B α ∧
      klEntryBellmanRadius p c B α ≤ (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) ∧
      (entryCWMaxIter p c B α m v) ^ (1 / (m : ℝ)) ≤ entryCWMax p c B α v) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      (∀ x ∈ entryBand p c B, ∀ i : ℕ, i < orderOf (2 : ZMod p) →
        v (mul2PowP p B i x) = (2 : ℝ) ^ ((i : ℝ) * α) * v x) →
      (∀ u ∈ entryBand p c B, ∀ j : ℕ, j < orderOf (2 : ZMod p) →
        bellmanSyracuseQuotient p c B α v (mul2PowP p B j u) =
          bellmanSyracuseQuotient p c B α v u) ∧
      (∀ w ∈ activeTwoCoset p c B, w ∉ entryBand p c B →
        Real.logb 2 (bellmanSyracuseQuotient p c B α v w) -
          Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 w)) = 0) ∧
      (∀ u ∈ entryBand p c B,
        Real.logb 2 (bellmanSyracuseQuotient p c B α v u) -
          Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B 1 u)) =
        Real.logb 2 (bellmanSyracuseQuotient p c B α v u) -
          Real.logb 2 (bellmanSyracuseQuotient p c B α v (div2PowP p B (orderOf (2 : ZMod p)) u)))) ∧
    (∀ ν : ℕ → ℝ, IsEntryProbMeasure 3 1 1 ν →
      entryBandExpect 3 1 1 ν (entryCWRatio 3 1 1 1 (fun _ => 1)) = (2 / 7 : ℝ)) ∧
    (entryCWMin 3 1 2 1 (fun _ => 1) ≤ (entryCWMinIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ∧
      (entryCWMinIter 3 1 2 1 2 (fun _ => 1)) ^ (1 / (2 : ℝ)) ≤ klBellmanRadius 3 1 2 1) :=
  ⟨fun hp ho hc hB hα hv =>
      let h := entry_cw_weak_duality_and_minmax hp ho hc hB hα hv
      ⟨h.1, h.2.1, h.2.2.2⟩,
   fun hp ho hc hB hm hα hv => entry_cw_iter_sandwich hp ho hc hB hm hα hv,
   fun hp ho hc hB hα hscale =>
      let h := bellmanSyracuseQuotient_predecessor_isolation hp ho hc hB hα hscale
      ⟨fun _ hu _ hj => bellmanSyracuseQuotient_entry_mul2PowP_eq hp ho hc hB hα hscale hu hj,
       fun w hw hnot => (h.1 w hw hnot).2,
       fun u hu => (h.2 u hu).2.2⟩,
   fun ν hν => (level1_cw_duality_exact_witnesses.1 ν hν).2.1,
   ⟨p3_level2_dual_and_doob_invariance_witness.1.1,
    p3_level2_dual_and_doob_invariance_witness.1.2.1⟩⟩

end

end CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore

-- APAF Bioinformatics | KrasikovEntryBandDualMeasureAndMinmaxCore.lean | Approved | 2026-12-27
