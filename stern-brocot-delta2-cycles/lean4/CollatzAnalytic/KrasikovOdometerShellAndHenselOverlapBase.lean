/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase

/-!
# Hensel `d`-Shift Overlap, `F_{p, M}` Bijection & Dead-`p^2` Shell (`SB #685` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
arithmetic foundations for `SB #685` across odd primes `p ≥ 3`, `p ∤ c`, and levels `M`:

1. **Shared modular helpers:** `mul2PowP_modEq_p_sq`, `div2PowP_modEq_mul_two_pow`, and
   `orderOf_le_of_two_pow_modEq_one`.
2. **Exact typical-slice congruence `2^S X_M(v) ≡ F_{p, M}(a) (mod p^M)`:**
   Maps `v : Fin M → ℕ` to strictly decreasing `a = compToA M v` (`a_{M-1} = 0`), proves
   `(2 : ℤ) ^ S * compToX p M v ≡ henselSliceSum p M (compToA M v) (mod p^M)`, and proves
   exact injectivity and surjectivity of `compToA M` on `posComp M S`.
3. **Exact Hensel `d`-shift overlap identity (`γ₁ = (2^d - 1) / p`):**
   `F_{p, M}(a + d e_j) = F_{p, M}(a) + γ₁ * 2^{a_j} * p^{j + 1}`, non-zero modulo `p^{j + 2}`
   for non-Wieferich primes (contrasting with `SB #677`'s zero cross-branch overlap).
4. **Non-Wieferich `orderOf (2 : ZMod (p^2)) = p * d` & last-digit anti-collision (`2 ≤ M`).**
5. **Dead-`p^2` shell `deadP2Shell p c k`**, non-Wieferich anti-adjacency, and non-emptiness
   of `entryBand \ deadP2Shell`.
-/

namespace CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase

/-! ## 0. Shared Modular Helpers -/

lemma mul2PowP_modEq_p_sq {p k j r : ℕ} (hk : 2 ≤ k) :
    (mul2PowP p k j r : ℤ) ≡ (2 : ℤ) ^ j * (r : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hk
  unfold mul2PowP
  exact_mod_cast (Int.mod_modEq ((2 ^ j * r : ℕ) : ℤ) ((p ^ k : ℕ) : ℤ)).of_dvd hdvd

lemma div2PowP_modEq_mul_two_pow {p k j r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hr : r ∈ coprimeModP p k) :
    (2 : ℤ) ^ j * (div2PowP p k j r : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have hm : (mul2PowP p k j (div2PowP p k j r) : ℤ) ≡
      (2 : ℤ) ^ j * (div2PowP p k j r : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    unfold mul2PowP
    exact_mod_cast Int.mod_modEq ((2 ^ j * div2PowP p k j r : ℕ) : ℤ) ((p ^ k : ℕ) : ℤ)
  rw [mul2PowP_div2PowP hp hp_odd hr] at hm
  exact hm.symm

lemma orderOf_le_of_two_pow_modEq_one {p k : ℕ} (hk : 0 < k)
    (hmod : (2 : ℤ) ^ k ≡ 1 [ZMOD (p : ℤ)]) :
    orderOf (2 : ZMod p) ≤ k := by
  have h0 : (((2 : ℤ) ^ k - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.modEq_iff_dvd.mp hmod.symm)
  push_cast at h0
  exact Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp h0))

lemma coprime_p_pow_two_pow {p a b : ℕ} (hp_odd : p % 2 = 1) :
    IsCoprime ((p ^ a : ℕ) : ℤ) ((2 : ℤ) ^ b) := by
  have hp2 : Nat.Coprime p 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h; omega).symm
  exact Int.isCoprime_iff_nat_coprime.mpr ((hp2.pow_left a).pow_right b)

/-! ## 1. `compToA`, `henselSliceSum` & Exact `2^S X_M ≡ F_{p, M}(a) (mod p^M)` Bijection -/

/-- Reverse partial-sum tuple `a_j = ∑_{i < M - 1 - j} v_i` (0-indexed; `a_{M-1} = 0`). -/
def compToA (M : ℕ) (v : Fin M → ℕ) (j : Fin M) : ℕ :=
  ∑ i : Fin M, if i.val < M - 1 - j.val then v i else 0

/-- Hensel typical-slice sum `F_{p, M}(a) := ∑_{j=0}^{M-1} p^j * 2^{a_j}`. -/
def henselSliceSum (p M : ℕ) (a : Fin M → ℕ) : ℕ :=
  ∑ j : Fin M, p ^ j.val * 2 ^ (a j)

lemma compToA_succ_zero {M : ℕ} (v : Fin (M + 1) → ℕ) :
    compToA (M + 1) v 0 = ∑ i : Fin M, v i.castSucc := by
  unfold compToA; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_last, lt_self_iff_false,
    ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt

lemma compToA_succ_succ {M : ℕ} (v : Fin (M + 1) → ℕ) (j : Fin M) :
    compToA (M + 1) v j.succ = compToA M (Fin.init v) j := by
  unfold compToA; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_succ, show ¬ (M < M + 1 - 1 - (j.val + 1)) by omega,
    ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_castSucc, Fin.init, show M + 1 - 1 - (j.val + 1) = M - 1 - j.val by omega]

lemma compToA_strictAnti {M S : ℕ} {v : Fin M → ℕ} (hv : v ∈ posComp M S) :
    StrictAnti (compToA M v) := by
  intro j₁ j₂ hlt
  rcases mem_posComp_iff.mp hv with ⟨hv1, _⟩
  unfold compToA
  have hsub : M - 1 - j₂.val < M - 1 - j₁.val := by
    have := j₁.isLt; have := j₂.isLt; have : j₁.val < j₂.val := hlt; omega
  let k : Fin M := ⟨M - 1 - j₂.val, by have := j₂.isLt; omega⟩
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · split_ifs with h2 h1
    · exact le_rfl
    · exact absurd (lt_trans h2 hsub) h1
    · exact Nat.zero_le _
    · exact le_rfl
  · simp only [k, lt_self_iff_false, ↓reduceIte, ite_eq_left hsub]
    have hk := hv1 k; dsimp [k] at hk; omega

lemma compToA_step_add {M : ℕ} (v : Fin M → ℕ) (j : Fin M) (hj : j.val + 1 < M) :
    compToA M v j = compToA M v ⟨j.val + 1, hj⟩ + v ⟨M - 2 - j.val, by omega⟩ := by
  unfold compToA
  let idx : Fin M := ⟨M - 2 - j.val, by omega⟩
  have hrw : ∀ k : Fin M,
      (if k.val < M - 1 - j.val then v k else 0) =
        (if k.val < M - 1 - (j.val + 1) then v k else 0) + (if k = idx then v k else 0) := fun k => by
    have h1 : M - 1 - (j.val + 1) = M - 2 - j.val := by omega
    rw [h1]
    by_cases hlt : k.val < M - 2 - j.val
    · simp [hlt, show k.val < M - 1 - j.val by omega,
        show k ≠ idx from fun heq => by subst heq; dsimp [idx] at hlt; omega]
    · by_cases heq : k = idx
      · subst heq; dsimp [idx]; simp [show M - 2 - j.val < M - 1 - j.val by omega]
      · have : k.val ≠ M - 2 - j.val := fun h => heq (Fin.ext h)
        simp [hlt, heq, show ¬ (k.val < M - 1 - j.val) by omega]
  rw [Finset.sum_congr rfl fun k _ => hrw k, Finset.sum_add_distrib]
  congr 1; simp [idx]

/-- Injectivity of `v ↦ compToA M v` on `posComp M S` (for all `1 ≤ M`). -/
theorem compToA_injOn_posComp {M S : ℕ} (hM : 1 ≤ M) :
    Set.InjOn (compToA M) (posComp M S : Set (Fin M → ℕ)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  rcases mem_posComp_iff.mp (Finset.mem_coe.mp hv₁) with ⟨_, hs₁⟩
  rcases mem_posComp_iff.mp (Finset.mem_coe.mp hv₂) with ⟨_, hs₂⟩
  have hinit : ∀ i : Fin M, i.val + 1 < M → v₁ i = v₂ i := fun i hi => by
    let j : Fin M := ⟨M - 2 - i.val, by omega⟩
    have hj : j.val + 1 < M := by dsimp [j]; omega
    have h1 := compToA_step_add v₁ j hj
    have h2 := compToA_step_add v₂ j hj
    have hidx : (⟨M - 2 - j.val, by omega⟩ : Fin M) = i := Fin.ext (by dsimp [j]; omega)
    rw [hidx] at h1 h2; rw [heq] at h1; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  funext i; cases i using Fin.lastCases with
  | last =>
      rw [Fin.sum_univ_castSucc] at hs₁ hs₂
      have : ∑ j : Fin m, v₁ j.castSucc = ∑ j : Fin m, v₂ j.castSucc :=
        Finset.sum_congr rfl fun j _ => hinit j.castSucc (by simp [j.isLt])
      omega
  | cast j => exact hinit j.castSucc (by simp [j.isLt])

/-- Surjectivity of `v ↦ compToA M v` from `posComp M S` onto strictly decreasing `a : Fin M → ℕ`
with `a_{M-1} = 0` and `a_0 < S`. -/
theorem compToA_surj_strictAnti {M S : ℕ} (hM : 1 ≤ M) {a : Fin M → ℕ}
    (hanti : StrictAnti a) (hlast : a ⟨M - 1, by omega⟩ = 0) (hhead : a ⟨0, by omega⟩ < S) :
    ∃ v ∈ posComp M S, compToA M v = a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  let v : Fin (m + 1) → ℕ := fun i =>
    if h : i.val < m then a ⟨m - 1 - i.val, by omega⟩ - a ⟨m - i.val, by omega⟩
    else S - a ⟨0, by omega⟩
  have ha_eq : ∀ j : Fin (m + 1), compToA (m + 1) v j = a j := fun j => by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = m - j.val := ⟨m - j.val, rfl⟩
    induction t generalizing j with
    | zero =>
        have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by change j.val = m; have := j.isLt; omega)
        rw [hj_eq]; simpa [compToA] using hlast.symm
    | succ t ih =>
        have hstep := compToA_step_add v j (by omega)
        have hlt_a : a ⟨j.val + 1, by omega⟩ < a j :=
          hanti (show j < ⟨j.val + 1, by omega⟩ by change j.val < j.val + 1; omega)
        have hv_val : v ⟨m + 1 - 2 - j.val, by omega⟩ = a j - a ⟨j.val + 1, by omega⟩ := by
          dsimp [v]; rw [dite_eq_left (by omega : m + 1 - 2 - j.val < m)]
          congr 1 <;> exact congrArg a (Fin.ext (by dsimp; omega))
        have hih := ih ⟨j.val + 1, by omega⟩ (by dsimp; omega)
        rw [hstep, hih, hv_val]; omega
  refine ⟨v, mem_posComp_iff.mpr ⟨fun i => ?_, ?_⟩, funext ha_eq⟩
  · dsimp [v]; split_ifs with hi
    · have := hanti (show (⟨m - 1 - i.val, by omega⟩ : Fin (m + 1)) < ⟨m - i.val, by omega⟩ by
        change m - 1 - i.val < m - i.val; omega); omega
    · exact Nat.sub_pos_of_lt hhead
  · rw [Fin.sum_univ_castSucc, ← compToA_succ_zero v]
    have ha0 : compToA (m + 1) v 0 = a ⟨0, by omega⟩ := ha_eq ⟨0, by omega⟩
    have hvl : v (Fin.last m) = S - a ⟨0, by omega⟩ := by simp [v]
    rw [ha0, hvl]; omega

/-- **Exact typical-slice congruence:** for every odd prime `p`, `M : ℕ`, and `v : Fin M → ℕ`,
`2^(∑ v) * compToX p M v ≡ henselSliceSum p M (compToA M v) (mod p^M)`. -/
theorem two_pow_sum_mul_compToX_modEq_henselSliceSum {p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ (M : ℕ) (v : Fin M → ℕ),
      (2 : ℤ) ^ (∑ i : Fin M, v i) * (compToX p M v : ℤ) ≡
        (henselSliceSum p M (compToA M v) : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)]
  | 0, _ => by simp [compToX, henselSliceSum, Int.ModEq]
  | M + 1, v => by
      set S0 : ℕ := ∑ i : Fin M, v i.castSucc
      set vm : ℕ := v (Fin.last M)
      have hdiv : (2 : ℤ) ^ vm * (compToX p (M + 1) v : ℤ) ≡
          ((1 + p * compToX p M (Fin.init v) : ℕ) : ℤ) [ZMOD ((p ^ (M + 1) : ℕ) : ℤ)] := by
        simpa [compToX, vm] using div2PowP_modEq_mul_two_pow hp hp_odd
          (j := vm) (one_add_mul_compToX_mem hp hp_odd (Fin.init v))
      have ih_mul : (p : ℤ) * ((2 : ℤ) ^ S0 * (compToX p M (Fin.init v) : ℤ)) ≡
          (p : ℤ) * (henselSliceSum p M (compToA M (Fin.init v)) : ℤ)
          [ZMOD ((p ^ (M + 1) : ℕ) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp
          (two_pow_sum_mul_compToX_modEq_henselSliceSum hp hp_odd M (Fin.init v)) with ⟨q, hq⟩
        have hS0 : (∑ i : Fin M, Fin.init v i) = S0 := rfl
        rw [hS0] at hq
        exact Int.modEq_iff_dvd.mpr ⟨q, by
          have : ((p ^ (M + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ M : ℕ) : ℤ) := by push_cast; ring
          rw [this]; linear_combination (p : ℤ) * hq⟩
      have hstep1 : (2 : ℤ) ^ (S0 + vm) * (compToX p (M + 1) v : ℤ) ≡
          (2 : ℤ) ^ S0 + (p : ℤ) * ((2 : ℤ) ^ S0 * (compToX p M (Fin.init v) : ℤ))
          [ZMOD ((p ^ (M + 1) : ℕ) : ℤ)] := by
        have h := hdiv.mul_left ((2 : ℤ) ^ S0)
        rw [show (2 : ℤ) ^ S0 * ((2 : ℤ) ^ vm * (compToX p (M + 1) v : ℤ)) =
            (2 : ℤ) ^ (S0 + vm) * (compToX p (M + 1) v : ℤ) by rw [pow_add]; ring] at h
        exact h.trans (by push_cast; ring_nf; rfl)
      have hrhs : (henselSliceSum p (M + 1) (compToA (M + 1) v) : ℤ) =
          (2 : ℤ) ^ S0 + (p : ℤ) * (henselSliceSum p M (compToA M (Fin.init v)) : ℤ) := by
        unfold henselSliceSum; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, compToA_succ_zero,
          compToA_succ_succ]
        push_cast; rw [Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Fin.sum_univ_castSucc, hrhs]
      exact hstep1.trans (ih_mul.add_left ((2 : ℤ) ^ S0))

/-! ## 2. Exact Hensel `d`-Shift Overlap Identity -/

/-- Coordinate shift `a + d * e_j` on `Fin M → ℕ`. -/
def shiftCoord {M : ℕ} (a : Fin M → ℕ) (j : Fin M) (d : ℕ) : Fin M → ℕ :=
  Function.update a j (a j + d)

/-- Hensel quotient `γ₁(p) = (2^{ord_p(2)} - 1) / p`. -/
def henselGamma1 (p : ℕ) : ℕ := (2 ^ orderOf (2 : ZMod p) - 1) / p

lemma two_pow_orderOf_eq_one_add_p_mul_gamma1 {p : ℕ} :
    2 ^ orderOf (2 : ZMod p) = 1 + p * henselGamma1 p := by
  have hge1 : 1 ≤ 2 ^ orderOf (2 : ZMod p) := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (p : ℤ) ∣ ((2 : ℤ) ^ orderOf (2 : ZMod p) - 1) :=
    Int.modEq_iff_dvd.mp (two_pow_orderOf_modEq_one (p := p)).symm
  have hdvd : p ∣ (2 ^ orderOf (2 : ZMod p) - 1) := by
    have : (p : ℤ) ∣ ((2 ^ orderOf (2 : ZMod p) - 1 : ℕ) : ℤ) := by
      rwa [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact_mod_cast this
  have hmul : p * henselGamma1 p = 2 ^ orderOf (2 : ZMod p) - 1 := Nat.mul_div_cancel' hdvd
  omega

lemma not_dvd_henselGamma1_iff_nonWieferich {p : ℕ} (hp : p.Prime) :
    ¬ (p ∣ henselGamma1 p) ↔
      ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]) := by
  have heq : (2 : ℤ) ^ orderOf (2 : ZMod p) - 1 = (p : ℤ) * (henselGamma1 p : ℤ) := by
    have hc : ((2 ^ orderOf (2 : ZMod p) : ℕ) : ℤ) = 1 + (p : ℤ) * (henselGamma1 p : ℤ) := by
      exact_mod_cast two_pow_orderOf_eq_one_add_p_mul_gamma1 (p := p)
    push_cast at hc; linarith
  refine not_congr ⟨fun ⟨t, ht⟩ => Int.modEq_iff_dvd.mpr ⟨-(t : ℤ), by
      have : (henselGamma1 p : ℤ) = (p : ℤ) * (t : ℤ) := by exact_mod_cast ht
      push_cast; rw [this] at heq; linarith⟩,
    fun hm => ?_⟩
  rcases Int.modEq_iff_dvd.mp hm.symm with ⟨q, hq⟩
  have hd_z : (p : ℤ) ∣ (henselGamma1 p : ℤ) :=
    ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
  exact_mod_cast hd_z

/-- **Exact Hensel `d`-shift identity** (contrasting with `SB #677`'s zero cross-branch overlap):
`F_{p, M}(a + d e_j) = F_{p, M}(a) + γ₁ * 2^{a_j} * p^{j + 1}`. -/
theorem henselSliceSum_shiftCoord_eq {p M : ℕ}
    (a : Fin M → ℕ) (j : Fin M) :
    henselSliceSum p M (shiftCoord a j (orderOf (2 : ZMod p))) =
      henselSliceSum p M a + henselGamma1 p * 2 ^ (a j) * p ^ (j.val + 1) := by
  unfold henselSliceSum shiftCoord
  have hsplit : ∀ f : Fin M → ℕ, ∑ i : Fin M, p ^ i.val * 2 ^ (f i) =
      p ^ j.val * 2 ^ (f j) + ∑ i ∈ Finset.univ.erase j, p ^ i.val * 2 ^ (f i) :=
    fun f => (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hsplit, hsplit, Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
    Function.update_self, pow_add, two_pow_orderOf_eq_one_add_p_mul_gamma1 (p := p)]
  ring

theorem henselSliceSum_shiftCoord_modEq {p M : ℕ}
    (a : Fin M → ℕ) (j : Fin M) :
    (henselSliceSum p M (shiftCoord a j (orderOf (2 : ZMod p))) : ℤ) ≡
      (henselSliceSum p M a : ℤ) +
        (henselGamma1 p : ℤ) * (2 : ℤ) ^ (a j) * (p : ℤ) ^ (j.val + 1)
      [ZMOD ((p ^ M : ℕ) : ℤ)] := by
  rw [henselSliceSum_shiftCoord_eq a j]; push_cast; rfl

theorem henselSliceSum_shiftCoord_not_modEq_next_digit {p M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (a : Fin M → ℕ) (j : Fin M) :
    ¬ ((henselSliceSum p M (shiftCoord a j (orderOf (2 : ZMod p))) : ℤ) ≡
      (henselSliceSum p M a : ℤ) [ZMOD ((p ^ (j.val + 2) : ℕ) : ℤ)]) := by
  intro hm
  rw [henselSliceSum_shiftCoord_eq a j] at hm
  rcases Int.modEq_iff_dvd.mp hm.symm with ⟨q, hq⟩
  have hdvd_z : ((p ^ (j.val + 2) : ℕ) : ℤ) ∣
      ((henselGamma1 p : ℤ) * (2 : ℤ) ^ (a j) * (p : ℤ) ^ (j.val + 1)) :=
    ⟨q, by push_cast at hq ⊢; linarith⟩
  rw [show ((p ^ (j.val + 2) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (j.val + 1) by
    push_cast; rw [pow_succ]; ring] at hdvd_z
  have hdvd_p : (p : ℤ) ∣ ((henselGamma1 p : ℤ) * (2 : ℤ) ^ (a j)) :=
    (mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hdvd_z
  have hd_g : p ∣ henselGamma1 p := by
    have hcop := coprime_p_pow_two_pow (p := p) (a := 1) (b := a j) hp_odd
    rw [pow_one] at hcop
    exact_mod_cast hcop.dvd_of_dvd_mul_right hdvd_p
  exact (not_dvd_henselGamma1_iff_nonWieferich hp).mpr hnw hd_g

/-! ## 3. Non-Wieferich `orderOf (2 : ZMod (p^2)) = p * d` & Last-Digit Anti-Collision -/

private lemma one_add_p_mul_pow_modEq_p_sq (p g : ℕ) :
    ∀ t : ℕ, ((1 + p * g : ℕ) : ℤ) ^ t ≡ 1 + (t : ℤ) * (p : ℤ) * (g : ℤ)
      [ZMOD ((p ^ 2 : ℕ) : ℤ)]
  | 0 => by simp [Int.ModEq]
  | t + 1 => by
      have hmul := (one_add_p_mul_pow_modEq_p_sq p g t).mul_right (1 + (p : ℤ) * (g : ℤ))
      have hlhs : ((1 + p * g : ℕ) : ℤ) ^ (t + 1) = ((1 + p * g : ℕ) : ℤ) ^ t * (1 + (p : ℤ) * (g : ℤ)) := by
        rw [pow_succ]; push_cast; rfl
      rw [hlhs]
      exact hmul.trans (Int.modEq_iff_dvd.mpr ⟨-(t : ℤ) * (g : ℤ) ^ 2, by push_cast; ring⟩)

/-- **Exact non-Wieferich order lifting:** `orderOf (2 : ZMod (p^2)) = p * orderOf (2 : ZMod p)`. -/
theorem orderOf_two_mod_p_sq_eq_mul {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)])) :
    orderOf (2 : ZMod (p ^ 2)) = p * orderOf (2 : ZMod p) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hpow_pd_z : (2 : ℤ) ^ (p * d) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    rw [mul_comm p d, pow_mul, show (2 : ℤ) ^ d = ((1 + p * henselGamma1 p : ℕ) : ℤ) by
      exact_mod_cast two_pow_orderOf_eq_one_add_p_mul_gamma1 (p := p)]
    exact (one_add_p_mul_pow_modEq_p_sq p (henselGamma1 p) p).trans
      (Int.modEq_iff_dvd.mpr ⟨-(henselGamma1 p : ℤ), by push_cast; ring⟩)
  have hpow_pd : (2 : ZMod (p ^ 2)) ^ (p * d) = 1 := by
    have h0 : (((2 : ℤ) ^ (p * d) - 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (Int.modEq_iff_dvd.mp hpow_pd_z.symm)
    push_cast at h0; exact sub_eq_zero.mp h0
  have hdvd_pd : orderOf (2 : ZMod (p ^ 2)) ∣ p * d := orderOf_dvd_of_pow_eq_one hpow_pd
  have hd_dvd : d ∣ orderOf (2 : ZMod (p ^ 2)) := orderOf_dvd_of_pow_eq_one (by
    have h := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
      (pow_orderOf_eq_one (2 : ZMod (p ^ 2)))
    simpa only [map_pow, map_ofNat, map_one] using h)
  rcases hd_dvd with ⟨t, ht⟩
  have ht_dvd_p : t ∣ p := by
    rw [ht, mul_comm p d] at hdvd_pd
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_pd
  rcases hp.eq_one_or_self_of_dvd t ht_dvd_p with rfl | rfl
  · exfalso; rw [mul_one] at ht
    have hz := pow_orderOf_eq_one (2 : ZMod (p ^ 2)); rw [ht] at hz
    have h0 : (((2 : ℤ) ^ d - 1 : ℤ) : ZMod (p ^ 2)) = 0 := by push_cast; exact sub_eq_zero.mpr hz
    exact hnw (Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp h0)).symm
  · rw [ht, mul_comm]

/-- **Exact non-Wieferich last-digit anti-collision theorem (`2 ≤ M`).** -/
theorem henselSliceSum_last_digit_anti_collision {p M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (a a' : Fin M → ℕ)
    (hagree_init : ∀ j : Fin M, j.val + 2 < M → a j = a' j)
    (hagree_last : a ⟨M - 1, by omega⟩ = a' ⟨M - 1, by omega⟩)
    (hdiff_pos : 0 < Int.natAbs ((a ⟨M - 2, by omega⟩ : ℤ) - (a' ⟨M - 2, by omega⟩ : ℤ)))
    (hdiff_lt : Int.natAbs ((a ⟨M - 2, by omega⟩ : ℤ) - (a' ⟨M - 2, by omega⟩ : ℤ)) <
      p * orderOf (2 : ZMod p)) :
    ¬ ((henselSliceSum p M a : ℤ) ≡ (henselSliceSum p M a' : ℤ) [ZMOD ((p ^ M : ℕ) : ℤ)]) := by
  intro hm
  let idx : Fin M := ⟨M - 2, by omega⟩
  have hsplit : ∀ f : Fin M → ℕ, (henselSliceSum p M f : ℤ) =
      (p : ℤ) ^ (M - 2) * (2 : ℤ) ^ (f idx) +
        ∑ j ∈ Finset.univ.erase idx, ((p ^ j.val * 2 ^ (f j) : ℕ) : ℤ) := fun f => by
    unfold henselSliceSum
    rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)).symm]; push_cast; rfl
  have hsum_eq : ∑ j ∈ Finset.univ.erase idx, ((p ^ j.val * 2 ^ (a j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.univ.erase idx, ((p ^ j.val * 2 ^ (a' j) : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun j hj => by
      have hne : j.val ≠ M - 2 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      have := j.isLt
      by_cases hlast : j.val = M - 1
      · rw [show j = ⟨M - 1, by omega⟩ from Fin.ext hlast, hagree_last]
      · rw [hagree_init j (by omega)]
  rw [hsplit a, hsplit a', hsum_eq] at hm
  rcases Int.modEq_iff_dvd.mp hm.symm with ⟨q, hq⟩
  have hdvd_diff : ((p ^ M : ℕ) : ℤ) ∣
      ((p : ℤ) ^ (M - 2) * ((2 : ℤ) ^ (a idx) - (2 : ℤ) ^ (a' idx))) := ⟨q, by linarith⟩
  rw [show ((p ^ M : ℕ) : ℤ) = (p : ℤ) ^ (M - 2) * ((p ^ 2 : ℕ) : ℤ) by
    push_cast; rw [← pow_add, show M - 2 + 2 = M by omega]] at hdvd_diff
  have hdvd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ (a idx) - (2 : ℤ) ^ (a' idx)) :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hdvd_diff
  have hcontra : ∀ u v : ℕ, v < u → u - v < p * orderOf (2 : ZMod p) →
      ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ u - (2 : ℤ) ^ v) → False := fun u v hlt hbd hd => by
    rw [show (2 : ℤ) ^ u - (2 : ℤ) ^ v = (2 : ℤ) ^ v * ((2 : ℤ) ^ (u - v) - 1) by
      rw [mul_sub, mul_one, ← pow_add, show v + (u - v) = u by omega]] at hd
    have hd1 := (coprime_p_pow_two_pow (p := p) (a := 2) (b := v) hp_odd).dvd_of_dvd_mul_left hd
    have hz : (2 : ZMod (p ^ 2)) ^ (u - v) = 1 := by
      have h0 : (((2 : ℤ) ^ (u - v) - 1 : ℤ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hd1
      push_cast at h0; exact sub_eq_zero.mp h0
    have hord := orderOf_dvd_of_pow_eq_one hz
    rw [orderOf_two_mod_p_sq_eq_mul hp hp_odd hnw] at hord
    have := Nat.le_of_dvd (by omega : 0 < u - v) hord; omega
  by_cases hlt : a' idx < a idx
  · exact hcontra (a idx) (a' idx) hlt (by rwa [show Int.natAbs ((a idx : ℤ) - (a' idx : ℤ)) = a idx - a' idx by omega] at hdiff_lt) hdvd_p2
  · have hgt : a idx < a' idx := by
      have hne : a idx ≠ a' idx := fun heq => by simp [idx, heq] at hdiff_pos
      omega
    exact hcontra (a' idx) (a idx) hgt (by rwa [show Int.natAbs ((a idx : ℤ) - (a' idx : ℤ)) = a' idx - a idx by omega] at hdiff_lt)
      (by rcases hdvd_p2 with ⟨t, ht⟩; exact ⟨-t, by linarith⟩)

/-! ## 4. Dead-`p^2` Shell `deadP2Shell p c k` & Non-Wieferich Anti-Adjacency -/

/-- Dead-`p^2` shell inside `entryBand`: `{r ∈ entryBand p c k | 2^{ord_p(2)} * r ≡ c (mod p^2)}`. -/
def deadP2Shell (p : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  (entryBand p c k).filter (fun r =>
    (2 : ℤ) ^ orderOf (2 : ZMod p) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)])

lemma mem_deadP2Shell_iff {p k r : ℕ} {c : ℤ} :
    r ∈ deadP2Shell p c k ↔
      r ∈ entryBand p c k ∧
      (2 : ℤ) ^ orderOf (2 : ZMod p) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  simp [deadP2Shell]

lemma deadP2Shell_subset_entryBand (p : ℕ) (c : ℤ) (k : ℕ) :
    deadP2Shell p c k ⊆ entryBand p c k :=
  Finset.filter_subset _ _

lemma deadP2Shell_iff_exit_not_mem_shell {p M r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hr : r ∈ entryBand p c (1 + M + 1)) :
    r ∈ deadP2Shell p c (1 + M + 1) ↔
      mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p) - 1) r ∉ oddChildLevel2Shell p c (1 + M) := by
  set d := orderOf (2 : ZMod p)
  have hd_pos : 1 ≤ d := orderOf_two_mod_p_pos hp hp_odd
  have hbij := (entryBand_image_mul2PowP_eq_exitBand (p := p) (k := 1 + M + 1) (c := c)
    hp hp_odd (by omega)).1
  have hs_exit : mul2PowP p (1 + M + 1) (d - 1) r ∈ exitBand p c (1 + M + 1) := by
    rw [← hbij]; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  rcases Finset.mem_filter.mp hs_exit with ⟨hs_mem, hs_mod⟩
  rw [mem_deadP2Shell_iff, and_iff_right hr, two_mul_modEq_p_sq_iff_not_mem_shell hp hp_odd hs_mem]
  have h2m : (2 : ℤ) * (mul2PowP p (1 + M + 1) (d - 1) r : ℤ) ≡ (2 : ℤ) ^ d * (r : ℤ)
      [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    have h1 := (mul2PowP_modEq_p_sq (p := p) (k := 1 + M + 1) (j := d - 1) (r := r) (by omega)).mul_left 2
    rwa [show (2 : ℤ) * ((2 : ℤ) ^ (d - 1) * (r : ℤ)) = (2 : ℤ) ^ d * (r : ℤ) by
      rw [← mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]] at h1
  exact ⟨fun h ⟨_, hnot2⟩ => hnot2 (h2m.trans h),
    fun hnot => by by_contra h2; exact hnot ⟨hs_mod, fun h => h2 (h2m.symm.trans h)⟩⟩

/-- **Non-Wieferich dead-`p^2`-shell anti-adjacency.** -/
theorem deadP2Shell_anti_adjacent {p M r : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hnw : ¬ ((2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)]))
    (hr : r ∈ deadP2Shell p c (1 + M + 1)) :
    mul2PowP p (1 + M + 1) (orderOf (2 : ZMod p)) r ∈
      entryBand p c (1 + M + 1) \ deadP2Shell p c (1 + M + 1) := by
  set d := orderOf (2 : ZMod p)
  rcases mem_deadP2Shell_iff.mp hr with ⟨hr_entry, hr_sq⟩
  have hr'_mem := mul2PowP_mem (j := d) hp hp_odd (by omega) (Finset.mem_filter.mp hr_entry).1
  have hr'_sq : (mul2PowP p (1 + M + 1) d r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    (mul2PowP_modEq_p_sq (by omega)).trans hr_sq
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hr'_mem,
    hr'_sq.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))⟩, fun hdead => ?_⟩
  have h2dc : (2 : ℤ) ^ d * c ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    (hr'_sq.symm.mul_left ((2 : ℤ) ^ d)).trans (mem_deadP2Shell_iff.mp hdead).2
  have hcop_c : IsCoprime ((p ^ 2 : ℕ) : ℤ) c :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hc).pow_left
  rcases Int.modEq_iff_dvd.mp h2dc.symm with ⟨q, hq⟩
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ d - 1) :=
    hcop_c.dvd_of_dvd_mul_left ⟨q, by linarith⟩
  rcases hdvd with ⟨t, ht⟩
  exact hnw (Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩)

/-- Explicit non-emptiness of `entryBand p c (1 + M + 1) \ deadP2Shell p c (1 + M + 1)`. -/
theorem entryBand_sdiff_deadP2Shell_nonempty {p M : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) :
    (entryBand p c (1 + M + 1) \ deadP2Shell p c (1 + M + 1)).Nonempty := by
  obtain ⟨u, hu_entry⟩ := entryBand_nonempty (k := 1 + M + 1) hp hc (by omega)
  by_cases hdead : u ∈ deadP2Shell p c (1 + M + 1)
  · set v : ℕ := (u + p) % p ^ (1 + M + 1)
    have hv_mod_p2 : (v : ℤ) ≡ (u : ℤ) + (p : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      have hm : (v : ℤ) ≡ ((u + p : ℕ) : ℤ) [ZMOD ((p ^ (1 + M + 1) : ℕ) : ℤ)] := by
        unfold v; exact_mod_cast Int.mod_modEq ((u + p : ℕ) : ℤ) ((p ^ (1 + M + 1) : ℕ) : ℤ)
      simpa using hm.of_dvd (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ 1 + M + 1))
    have hv_mod_p : (v : ℤ) ≡ c [ZMOD (p : ℤ)] :=
      (hv_mod_p2.of_dvd (by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))).trans
        ((Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩).trans (Finset.mem_filter.mp hu_entry).2)
    have hv_nz : v % p ≠ 0 := fun hz => by
      rcases Int.modEq_iff_dvd.mp hv_mod_p with ⟨q, hq⟩
      rcases (show (p : ℤ) ∣ (v : ℤ) by exact_mod_cast Nat.dvd_of_mod_eq_zero hz) with ⟨t, ht⟩
      exact hc ⟨t + q, by linarith⟩
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), hv_nz⟩, hv_mod_p⟩, fun hv_dead => ?_⟩⟩
    have hsub := ((hv_mod_p2.mul_left ((2 : ℤ) ^ orderOf (2 : ZMod p))).symm.trans
      (mem_deadP2Shell_iff.mp hv_dead).2).trans (mem_deadP2Shell_iff.mp hdead).2.symm
    rcases Int.modEq_iff_dvd.mp hsub with ⟨q, hq⟩
    have hd_z : (p : ℤ) ∣ ((2 : ℤ) ^ orderOf (2 : ZMod p)) :=
      ⟨-q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by push_cast at hq; linarith)⟩
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (by exact_mod_cast hd_z : p ∣ 2 ^ orderOf (2 : ZMod p)))
    have := hp.two_le; omega
  · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu_entry, hdead⟩⟩

end

end CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

-- APAF Bioinformatics | KrasikovOdometerShellAndHenselOverlapBase.lean | Approved | 2026-12-27
