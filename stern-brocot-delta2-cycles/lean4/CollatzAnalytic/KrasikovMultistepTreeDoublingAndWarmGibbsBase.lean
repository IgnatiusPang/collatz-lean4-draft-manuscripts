/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Multi-Step Tree-Doubling & Mod-27 Bernstein Certificates (`SB #725` Base)

Unconditional, non-closing Category `L-B` base module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

1. **Odd-`c` Conjugacy (`statSyracuseDensity_mulModP_eq`):** universal invariance under
   multiplication by `c mod p ^ (1 + M)` for every odd prime `p`, `p ∤ c`, `α > 0`, and `M : ℕ`.
2. **Theorem 1 (`statSyracuseDensity_multistep_ratio_mono`):** universal all-odd-prime, all
   `p ∤ c`, all `α > 0`, all `B ≥ 1, k ≥ 1` multi-step Tree-Doubling ratio monotonicity.
3. **Theorem 2 (`feketeKrasikovFloor_ge_multistep_rmin_rpow`):** universal multi-step Fekete
   spectral floor lower bound `c_lo ^ (1 / k) ≤ feketeKrasikovFloor p α`.
4. **Theorem 3 (`p3_unit_alpha_mod27_alpha_max_lt_two`):** exact homogeneous Bernstein
   positive-integer certificates on `[1, 2]` (`u = t - 1 ≥ 0`, `v = 2 - t ≥ 0`, zero
   `native_decide`) proving for all `α ∈ (0, 1]` and all `3 ∤ c` on `mod 27`:
   `(B = 2, k = 1)` has `r ≥ 5240 / 15257`, `(B = 1, k = 2)` has `r ≥ 1598 / 9709`, and
   `1 - log (feketeKrasikovFloor 3 α) / log 3 ≤ 1 - log (1598 / 9709) / (2 * log 3) < 2`,
   strictly improving `SB #722`'s `log_3(21 / 2) ≈ 2.140314 > 2`.
-/

namespace CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-! ## 1. Universal Odd-`c` Conjugacy, Multi-Step Monotonicity, & Fekete Lower Bound -/

/-- Multiplication by `c` modulo `p ^ k` as a natural number in `[0, p ^ k)`. -/
def mulModP (p : ℕ) (c : ℤ) (k y : ℕ) : ℕ :=
  ((c * (y : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat

lemma mulModP_mod_dvd {p m k y : ℕ} {c : ℤ} (hp : p.Prime) (hmk : m ≤ k) :
    mulModP p c k y % p ^ m = mulModP p c m (y % p ^ m) := by
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hmk
  have hposk : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hposm : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have heq : (mulModP p c k y % p ^ m : ℤ) = (mulModP p c m (y % p ^ m) : ℤ) := by
    unfold mulModP
    have hd : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := hdvd
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hposm.ne'), ← Nat.cast_pow p m,
      Int.emod_emod_of_dvd (c * (y : ℤ)) hd]
    rw [Int.mul_emod c (y : ℤ), Int.mul_emod c ((y : ℤ) % _), Int.emod_emod]
  exact_mod_cast heq

lemma mulModP_mem_and_bij {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (∀ y ∈ coprimeModP p k, mulModP p c k y ∈ coprimeModP p k) ∧
    (Set.InjOn (mulModP p c k) (coprimeModP p k : Set ℕ)) ∧
    (∀ r ∈ coprimeModP p k, ∃ y ∈ coprimeModP p k, mulModP p c k y = r) := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcop : Nat.Coprime c.natAbs (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr fun hd => hc (Int.natCast_dvd.mpr hd)).symm.pow_right k
  have hbez := Nat.gcd_eq_gcd_ab c.natAbs (p ^ k); rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let cinv : ℤ := if 0 ≤ c then Nat.gcdA c.natAbs (p ^ k) else -Nat.gcdA c.natAbs (p ^ k)
  have hc_cinv : c * cinv ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨Nat.gcdB c.natAbs (p ^ k), by
      by_cases h0 : 0 ≤ c
      · simp only [cinv, ite_eq_left h0]; push_cast at hbez; rw [abs_of_nonneg h0] at hbez; push_cast; linarith
      · simp only [cinv, ite_eq_right h0]; push_cast at hbez
        rw [abs_of_neg (lt_of_not_ge h0)] at hbez; push_cast; linarith⟩
  have hmem : ∀ y ∈ coprimeModP p k, mulModP p c k y ∈ coprimeModP p k := fun y hy => by
    have hval : (mulModP p c k y : ℤ) = (c * (y : ℤ)) % ((p ^ k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    refine coprimeModP_mem_iff.mpr ⟨by exact_mod_cast (hval.symm ▸ Int.emod_lt_of_pos _ hpos), fun hp0 => ?_⟩
    have hz : ((p : ℤ)) ∣ c * (y : ℤ) := Int.dvd_of_emod_eq_zero (by
      have hd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
      rw [← Int.emod_emod_of_dvd (c * (y : ℤ)) hd, ← hval]
      exact_mod_cast hp0)
    have hpy : ((p : ℤ)) ∣ (y : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hz |>.resolve_left hc
    exact (coprimeModP_mem_iff.mp hy).2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hpy))
  have hsurj : ∀ r ∈ coprimeModP p k, ∃ y ∈ coprimeModP p k, mulModP p c k y = r := fun r hr => by
    let y : ℕ := ((cinv * (r : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
    have hyz : (y : ℤ) = (cinv * (r : ℤ)) % ((p ^ k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    have h1 : (c * (y : ℤ)) % ((p ^ k : ℕ) : ℤ) = (r : ℤ) := by
      have hm1 : c * (y : ℤ) ≡ c * (cinv * (r : ℤ)) [ZMOD ((p ^ k : ℕ) : ℤ)] :=
        (by rw [hyz]; exact Int.mod_modEq _ _ : (y : ℤ) ≡ _ [ZMOD _]).mul_left c
      have heq := hm1.trans (by simpa [mul_assoc, one_mul] using hc_cinv.mul_right (r : ℤ))
      change (c * (y : ℤ)) % _ = (r : ℤ) % _ at heq
      rwa [Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast (coprimeModP_mem_iff.mp hr).1)] at heq
    have hyp : y % p ≠ 0 := fun h0 => (coprimeModP_mem_iff.mp hr).2 (by
      exact_mod_cast (show (r : ℤ) % (p : ℤ) = 0 by
        rw [← h1, Int.emod_emod_of_dvd _ (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0))]
        obtain ⟨t, ht⟩ : (p : ℤ) ∣ (y : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
        rw [ht, show c * ((p : ℤ) * t) = (p : ℤ) * (c * t) by ring, Int.mul_emod_right]))
    exact ⟨y, coprimeModP_mem_iff.mpr ⟨by exact_mod_cast (hyz.symm ▸ Int.emod_lt_of_pos _ hpos), hyp⟩,
      by unfold mulModP; rw [h1, Int.toNat_natCast]⟩
  have hinj : Set.InjOn (mulModP p c k) (coprimeModP p k : Set ℕ) :=
    Finset.injOn_of_card_image_eq (congrArg Finset.card (Finset.eq_of_subset_of_card_le
      (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact hmem y hy)
      (Finset.card_le_card fun r hr => by
        obtain ⟨y, hy, hmy⟩ := hsurj r hr; exact Finset.mem_image.mpr ⟨y, hy, hmy⟩)))
  exact ⟨hmem, hinj, hsurj⟩

private lemma mulModP_comm_oddChild {p k u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) :
    mulModP p c k (oddChildModP p 1 k u) = oddChildModP p c k (mulModP p c (k - 1) u) := by
  have hposk : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hposm : (0 : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k - 1)
  have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast (show p ^ k = p * p ^ (k - 1) by rw [← pow_succ']; congr 1; omega)
  have hinv2 : (((p ^ k + 1) / 2 : ℕ) : ℤ) * 2 ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have hodd : ∀ n : ℕ, p ^ n % 2 = 1 := fun n => by
      induction n with | zero => rfl | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    have hnat : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by have := hodd k; omega
    exact Int.modEq_iff_dvd.mpr ⟨-1, by
      have hz : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast hnat
      linarith⟩
  have hL : (2 : ℤ) * (mulModP p c k (oddChildModP p 1 k u) : ℤ) ≡
      c * ((p : ℤ) * (u : ℤ) + 1) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    unfold mulModP; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')]
    have h1 : (2 : ℤ) * ((c * (oddChildModP p 1 k u : ℤ)) % ((p ^ k : ℕ) : ℤ)) ≡
        c * ((2 : ℤ) * (oddChildModP p 1 k u : ℤ)) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      simpa [mul_left_comm, mul_assoc] using (Int.mod_modEq (c * (oddChildModP p 1 k u : ℤ)) _).mul_left 2
    exact h1.trans ((two_mul_oddChildModP_modEq_bm (p := p) (c := 1) (k := k) hp hp_odd).mul_left c)
  have hR : (2 : ℤ) * (oddChildModP p c k (mulModP p c (k - 1) u) : ℤ) ≡
      c * ((p : ℤ) * (u : ℤ) + 1) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have h1 := two_mul_oddChildModP_modEq_bm (p := p) (c := c) (k := k) (u := mulModP p c (k - 1) u) hp hp_odd
    have hcu : (mulModP p c (k - 1) u : ℤ) ≡ c * (u : ℤ) [ZMOD ((p ^ (k - 1) : ℕ) : ℤ)] := by
      unfold mulModP; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposm.ne')]; exact Int.mod_modEq _ _
    rcases Int.modEq_iff_dvd.mp hcu with ⟨t, ht⟩
    exact h1.trans (Int.modEq_iff_dvd.mpr ⟨t, by rw [hpk]; linear_combination (p : ℤ) * ht⟩)
  have hcancel : (mulModP p c k (oddChildModP p 1 k u) : ℤ) ≡
      (oddChildModP p c k (mulModP p c (k - 1) u) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have hm := (hL.trans hR.symm).mul_left (((p ^ k + 1) / 2 : ℕ) : ℤ)
    set lhs : ℤ := (mulModP p c k (oddChildModP p 1 k u) : ℤ)
    set rhs : ℤ := (oddChildModP p c k (mulModP p c (k - 1) u) : ℤ)
    have h1 : lhs ≡ (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * lhs) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      simpa [mul_assoc] using (hinv2.mul_right lhs).symm
    have h2 : (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * rhs) ≡ rhs [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      simpa [mul_assoc] using hinv2.mul_right rhs
    exact (h1.trans hm).trans h2
  change (mulModP p c k (oddChildModP p 1 k u) : ℤ) % _ = (oddChildModP p c k (mulModP p c (k - 1) u) : ℤ) % _ at hcancel
  have hl1 : mulModP p c k (oddChildModP p 1 k u) < p ^ k := by
    unfold mulModP; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')).symm ▸ Int.emod_lt_of_pos _ hposk
  have hr1 : oddChildModP p c k (mulModP p c (k - 1) u) < p ^ k := by
    unfold oddChildModP; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne')).symm ▸ Int.emod_lt_of_pos _ hposk
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hl1),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr1)] at hcancel
  exact_mod_cast hcancel

private lemma mulModP_comm_mul2PowP {p k j y : ℕ} {c : ℤ} (hp : p.Prime) :
    mulModP p c k (mul2PowP p k j y) = mul2PowP p k j (mulModP p c k y) := by
  have hposk : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have heq : (mulModP p c k (mul2PowP p k j y) : ℤ) = (mul2PowP p k j (mulModP p c k y) : ℤ) := by
    unfold mulModP mul2PowP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'), Int.natCast_emod, Int.natCast_emod,
      Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'),
      Int.mul_emod c (((2 ^ j : ℕ) : ℤ) * (y : ℤ) % _), Int.emod_emod,
      Int.mul_emod ((2 ^ j : ℕ) : ℤ) (c * (y : ℤ) % _), Int.emod_emod, ← Int.mul_emod, ← Int.mul_emod]
    congr 1; ring
  exact_mod_cast heq

private lemma klCycleSum_mulModP_eq {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k)
    {f g : ℕ → ℝ} (hfg : ∀ u ∈ coprimeModP p (k - 1), f (mulModP p c (k - 1) u) = g u) (y : ℕ) :
    klCycleSum p c k α f (mulModP p c k y) = klCycleSum p 1 k α g y := by
  have ⟨hmem, hinj, hsurj⟩ := mulModP_mem_and_bij hp hc (by omega : 1 ≤ k - 1)
  have himg : (coprimeModP p (k - 1)).image (mulModP p c (k - 1)) = coprimeModP p (k - 1) :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hmem u hu)
      (Finset.card_le_card fun r hr => by obtain ⟨u, hu, hmu⟩ := hsurj r hr; exact Finset.mem_image.mpr ⟨u, hu, hmu⟩)
  unfold klCycleSum; dsimp only; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
  rw [← mulModP_comm_mul2PowP hp]
  have hs_lt : mul2PowP p k j y < p ^ k := Nat.mod_lt _ (pow_pos hp.pos _)
  set s := mul2PowP p k j y
  unfold dualCP; conv_lhs => rw [← himg]
  rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun u hu => ?_
  rw [← mulModP_comm_oddChild hp hp_odd hk, hfg u hu]
  by_cases hcs : oddChildModP p 1 k u = s
  · simp [hcs]
  · by_cases hsm : s ∈ coprimeModP p k
    · have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.not_dvd_one (by exact_mod_cast hd)
      have hne' : mulModP p c k (oddChildModP p 1 k u) ≠ mulModP p c k s :=
        fun heq => hcs ((mulModP_mem_and_bij hp hc (by omega : 1 ≤ k)).2.1
          (oddChildModP_mem hp hp_odd hc1 (by omega)) hsm heq)
      simp only [hne', hcs, ↓reduceIte]
    · have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.not_dvd_one (by exact_mod_cast hd)
      have hposk : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos _
      have hsp : s % p = 0 := by by_contra hnz; exact hsm (coprimeModP_mem_iff.mpr ⟨hs_lt, hnz⟩)
      have hne' : mulModP p c k (oddChildModP p 1 k u) ≠ mulModP p c k s := fun heq => by
        have hm_eq := (mulModP_mem_and_bij hp hc (by omega : 1 ≤ k)).1 (oddChildModP p 1 k u)
          (oddChildModP_mem (r₀ := u) hp hp_odd hc1 (by omega))
        rw [heq] at hm_eq
        have hzero : (mulModP p c k s : ℤ) % (p : ℤ) = 0 := by
          unfold mulModP
          have hdp : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hposk.ne'),
            Int.emod_emod_of_dvd _ hdp, Int.mul_emod,
            show (s : ℤ) % (p : ℤ) = 0 by exact_mod_cast hsp, mul_zero, Int.zero_emod]
        exact (coprimeModP_mem_iff.mp hm_eq).2 (by exact_mod_cast hzero)
      simp only [hne', hcs, ↓reduceIte]

private lemma normalizedSyracuseDensity_mulModP_eq {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M y : ℕ, normalizedSyracuseDensity p c α M (mulModP p c (1 + M) y) = normalizedSyracuseDensity p 1 α M y := by
  intro M; induction M with
  | zero => intro y; simp [normalizedSyracuseDensity, klLiftIter]
  | succ M ih =>
      intro y; unfold normalizedSyracuseDensity
      have hpow : (kirchhoffLamP p α) ^ M ≠ 0 := pow_ne_zero M (kirchhoffLamP_pos hp hα).ne'
      have hstep := klCycleSum_mulModP_eq (p := p) (k := 1 + M + 1) (c := c) (α := α) hp hp_odd hc (by omega)
        (f := klLiftIter p c α 1 (fun _ => 1) M) (g := klLiftIter p 1 α 1 (fun _ => 1) M)
        (fun u _ => by
          have h := ih u; unfold normalizedSyracuseDensity at h
          rw [show 1 + M + 1 - 1 = 1 + M by omega]; rw [div_eq_div_iff hpow hpow] at h; exact mul_right_cancel₀ hpow h) y
      change klCycleSum p c (1 + M + 1) α _ (mulModP p c (1 + M + 1) y) / _ =
        klCycleSum p 1 (1 + M + 1) α _ y / _
      rw [hstep]

/-- Universal odd-`c` invariance of `statSyracuseDensity` under multiplication by `c mod p^{1+M}`. -/
theorem statSyracuseDensity_mulModP_eq {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ, ∀ y ∈ coprimeModP p (1 + M),
      statSyracuseDensity p c α M (mulModP p c (1 + M) y) = statSyracuseDensity p 1 α M y := by
  intro M; induction M with
  | zero =>
      intro y hy
      rw [add_zero, statSyracuseDensity_zero, statSyracuseDensity_zero]; unfold statSeedModP; congr 1
      have hpos2 : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
      have hpos1 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hy_lt : y < p := by simpa using (coprimeModP_mem_iff.mp hy).1
      have hm1_lt : mulModP p c 1 y < p := by
        unfold mulModP; rw [pow_one]
        exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hpos1.ne')).symm ▸ Int.emod_lt_of_pos _ hpos1
      let φ : ℕ → ℕ := fun j => mulModP p c 2 (y + j * p) / p
      have hdecomp : ∀ j : ℕ, mulModP p c 2 (y + j * p) = mulModP p c 1 y + φ j * p ∧ φ j < p := fun j => by
        have hm1 : mulModP p c 2 (y + j * p) % p = mulModP p c 1 y := by
          have h := mulModP_mod_dvd (p := p) (m := 1) (k := 2) (y := y + j * p) (c := c) hp (by decide)
          simp only [pow_one] at h; rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt] at h
        have hlt2 : mulModP p c 2 (y + j * p) < p ^ 2 := by
          unfold mulModP; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hpos2.ne')).symm ▸ Int.emod_lt_of_pos _ hpos2
        exact ⟨by have hd := Nat.mod_add_div (mulModP p c 2 (y + j * p)) p; rw [hm1, mul_comm p] at hd; exact hd.symm,
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [← sq]; exact hlt2)⟩
      have hmem2 : ∀ j ∈ Finset.range p, y + j * p ∈ coprimeModP p 2 := fun j hj =>
        coprimeModP_mem_iff.mpr ⟨by
          calc y + j * p < p + j * p := Nat.add_lt_add_right hy_lt _
            _ = (j + 1) * p := by ring
            _ ≤ p * p := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)
            _ = p ^ 2 := by ring, by rw [Nat.add_mul_mod_self_right]; exact (coprimeModP_mem_iff.mp hy).2⟩
      have hφ_inj : Set.InjOn φ (Finset.range p : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq => by
        have hm := (mulModP_mem_and_bij hp hc (by decide : 1 ≤ 2)).2.1 (hmem2 j₁ hj₁) (hmem2 j₂ hj₂)
          (by rw [(hdecomp j₁).1, (hdecomp j₂).1, heq])
        exact Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel hm)
      have himg : (Finset.range p).image φ = Finset.range p :=
        Finset.eq_of_subset_of_card_le
          (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact Finset.mem_range.mpr (hdecomp j).2)
          (by rw [Finset.card_image_of_injOn hφ_inj])
      conv_lhs => rw [← himg]
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hdecomp j).1]; exact normalizedSyracuseDensity_mulModP_eq hp hp_odd hc hα 1 (y + j * p)
  | succ M ih =>
      intro y _
      rw [statSyracuseDensity_succ, statSyracuseDensity_succ]; congr 1
      exact klCycleSum_mulModP_eq hp hp_odd hc (by omega)
        (fun u hu => ih u (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) y

/-- **Theorem 1:** Universal all-odd-prime, all-`p ∤ c`, all-`α > 0`, all-`(B, k)` multi-step
Tree-Doubling monotonicity. -/
theorem statSyracuseDensity_multistep_ratio_mono {p B k : ℕ} {c : ℤ} {α c_lo c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hbase : ∀ w ∈ coprimeModP p (B + k),
      c_lo * statSyracuseDensity p c α (B - 1) (w % p ^ B) ≤ statSyracuseDensity p c α (B + k - 1) w ∧
      statSyracuseDensity p c α (B + k - 1) w ≤ c_hi * statSyracuseDensity p c α (B - 1) (w % p ^ B)) :
    ∀ M : ℕ, B ≤ M → ∀ r ∈ coprimeModP p (M + k),
      c_lo * statSyracuseDensity p c α (M - 1) (r % p ^ M) ≤ statSyracuseDensity p c α (M + k - 1) r ∧
      statSyracuseDensity p c α (M + k - 1) r ≤ c_hi * statSyracuseDensity p c α (M - 1) (r % p ^ M) := by
  intro M hBM
  have hd : ∀ d : ℕ, ∀ r ∈ coprimeModP p (B + d + k),
      c_lo * statSyracuseDensity p c α (B + d - 1) (r % p ^ (B + d)) ≤ statSyracuseDensity p c α (B + d + k - 1) r ∧
      statSyracuseDensity p c α (B + d + k - 1) r ≤ c_hi * statSyracuseDensity p c α (B + d - 1) (r % p ^ (B + d)) := by
    intro d; induction d with
    | zero => simpa using hbase
    | succ d ih =>
        intro r hr
        have hlo := statSyracuseDensity_step_ratio_lower_one_step (p := p) (B := B + d) (k := k)
          (c := c) (α := α) (c_lo := c_lo) hp hp_odd hc (by omega) hk hα
          (fun w hw => (ih w hw).1) r (by simpa [show B + d + 1 + k = B + (d + 1) + k by omega] using hr)
        have hhi := statSyracuseDensity_step_ratio_upper_one_step (p := p) (B := B + d) (k := k)
          (c := c) (α := α) (c_hi := c_hi) hp hp_odd hc (by omega) hk hα
          (fun w hw => (ih w hw).2) r (by simpa [show B + d + 1 + k = B + (d + 1) + k by omega] using hr)
        exact ⟨by simpa [show B + d + 1 = B + (d + 1) by omega, show B + d + k = B + (d + 1) + k - 1 by omega] using hlo,
          by simpa [show B + d + 1 = B + (d + 1) by omega, show B + d + k = B + (d + 1) + k - 1 by omega] using hhi⟩
  simpa [Nat.add_sub_cancel' hBM] using hd (M - B)

/-- **Theorem 2:** Universal Fekete spectral floor lower bound `c_lo ^ (1 / k) ≤ ρ_*(p, α)`. -/
theorem feketeKrasikovFloor_ge_multistep_rmin_rpow {p B k : ℕ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hc_lo : 0 < c_lo)
    (hpos : ∀ r ∈ coprimeModP p B, 0 < statSyracuseDensity p 1 α (B - 1) r)
    (hlo : ∀ w ∈ coprimeModP p (B + k),
      c_lo * statSyracuseDensity p 1 α (B - 1) (w % p ^ B) ≤ statSyracuseDensity p 1 α (B + k - 1) w) :
    c_lo ^ ((1 : ℝ) / (k : ℝ)) ≤ feketeKrasikovFloor p α := by
  have hc1 : ¬ ((p : ℤ) ∣ 1) := fun hd => hp.not_dvd_one (by exact_mod_cast hd)
  have hneB := coprimeModP_nonempty hp hB
  let m₀ : ℝ := (coprimeModP p B).inf' hneB (statSyracuseDensity p 1 α (B - 1))
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hneB).mpr hpos
  have hmono_lo : ∀ M : ℕ, B ≤ M → ∀ r ∈ coprimeModP p (M + k),
      c_lo * statSyracuseDensity p 1 α (M - 1) (r % p ^ M) ≤ statSyracuseDensity p 1 α (M + k - 1) r := by
    have hhi_triv : ∀ w ∈ coprimeModP p (B + k),
        statSyracuseDensity p 1 α (B + k - 1) w ≤
          (((coprimeModP p (B + k)).card : ℝ) / m₀) * statSyracuseDensity p 1 α (B - 1) (w % p ^ B) := fun w hw => by
      have hm_le := Finset.inf'_le (statSyracuseDensity p 1 α (B - 1)) (mod_pow_mem_coprimeModP hp hB hw)
      have hw_le : statSyracuseDensity p 1 α (B + k - 1) w ≤ ((coprimeModP p (B + k)).card : ℝ) := by
        have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc1 hα (B + k - 1)
        rw [show 1 + (B + k - 1) = B + k by omega] at havg
        calc statSyracuseDensity p 1 α (B + k - 1) w
            ≤ ∑ v ∈ coprimeModP p (B + k), statSyracuseDensity p 1 α (B + k - 1) v :=
              Finset.single_le_sum (fun v hv => statSyracuseDensity_nonneg_on hp hα
                (by rw [show 1 + (B + k - 1) = B + k by omega]; exact hv)) hw
          _ = ((coprimeModP p (B + k)).card : ℝ) := havg
      have hmul : ((coprimeModP p (B + k)).card : ℝ) = (((coprimeModP p (B + k)).card : ℝ) / m₀) * m₀ := by
        field_simp [hm₀_pos.ne']
      exact hw_le.trans (hmul.le.trans (mul_le_mul_of_nonneg_left hm_le (div_nonneg (Nat.cast_nonneg _) hm₀_pos.le)))
    intro M hBM r hr
    exact (statSyracuseDensity_multistep_ratio_mono hp hp_odd hc1 hB hk hα (fun w hw => ⟨hlo w hw, hhi_triv w hw⟩) M hBM r hr).1
  have hiter : ∀ q : ℕ, ∀ r ∈ coprimeModP p (B + q * k),
      c_lo ^ q * m₀ ≤ statSyracuseDensity p 1 α (B + q * k - 1) r := by
    intro q; induction q with
    | zero =>
        intro r hr; simp only [zero_mul, add_zero, pow_zero, one_mul] at hr ⊢
        exact Finset.inf'_le (statSyracuseDensity p 1 α (B - 1)) hr
    | succ q ih =>
        intro r hr
        have hstep := hmono_lo (B + q * k) (Nat.le_add_right _ _) r
          (by rw [show B + q * k + k = B + (q + 1) * k by ring]; exact hr)
        calc c_lo ^ (q + 1) * m₀ = c_lo * (c_lo ^ q * m₀) := by rw [pow_succ']; ring
          _ ≤ c_lo * statSyracuseDensity p 1 α (B + q * k - 1) (r % p ^ (B + q * k)) :=
              mul_le_mul_of_nonneg_left (ih _ (mod_pow_mem_coprimeModP hp (by omega : 1 ≤ B + q * k) hr)) hc_lo.le
          _ ≤ statSyracuseDensity p 1 α (B + (q + 1) * k - 1) r := by
              rw [show B + (q + 1) * k - 1 = B + q * k + k - 1 by rw [show (q + 1) * k = q * k + k by ring, add_assoc]]; exact hstep
  have hcard1_pos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
  have hconst_pos : 0 < m₀ / ((coprimeModP p 1).card : ℝ) := div_pos hm₀_pos hcard1_pos
  have hmin_ge : ∀ q : ℕ, (m₀ / ((coprimeModP p 1).card : ℝ)) * c_lo ^ q ≤
      minSyracuseDensity p 1 α (B + q * k - 1) := fun q => by
    have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + (B + q * k - 1))
    unfold minSyracuseDensity; rw [dite_eq_left hne]
    refine Finset.le_inf' hne _ fun r hr => ?_
    have h1 := hiter q r (by simpa [show 1 + (B + q * k - 1) = B + q * k by omega] using hr)
    have h2 := statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hr
    rw [show (m₀ / ((coprimeModP p 1).card : ℝ)) * c_lo ^ q = (c_lo ^ q * m₀) / ((coprimeModP p 1).card : ℝ) by ring,
      div_le_iff₀ hcard1_pos]; linarith
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hlim_q : Tendsto (fun q : ℕ => (q : ℝ) / ((B + q * k - 1 : ℕ) : ℝ)) atTop (𝓝 ((1 : ℝ) / (k : ℝ))) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have heq_ev : ∀ᶠ q : ℕ in atTop, (q : ℝ) / ((B + q * k - 1 : ℕ) : ℝ) =
        1 / ((k : ℝ) + ((B - 1 : ℕ) : ℝ) / (q : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with q hq
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [show B + q * k - 1 = q * k + (B - 1) by omega]; push_cast; field_simp [hq_ne, hk_pos.ne']
    have hden : Tendsto (fun q : ℕ => (k : ℝ) + ((B - 1 : ℕ) : ℝ) / (q : ℝ)) atTop (𝓝 ((k : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at hden
    exact (tendsto_const_nhds.div hden hk_pos.ne').congr' (heq_ev.mono fun _ h => h.symm)
  have hlim_c : Tendsto (fun q : ℕ => ((m₀ / ((coprimeModP p 1).card : ℝ)) ^ ((1 : ℝ) / ((B + q * k - 1 : ℕ) : ℝ))) *
      c_lo ^ ((q : ℝ) / ((B + q * k - 1 : ℕ) : ℝ))) atTop (𝓝 (1 * c_lo ^ ((1 : ℝ) / (k : ℝ)))) := by
    refine Tendsto.mul ?_ ((Real.continuousAt_const_rpow hc_lo.ne').tendsto.comp hlim_q)
    have hinv0 : Tendsto (fun q : ℕ => (1 : ℝ) / ((B + q * k - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun n =>
        ⟨n + 1, fun q hq => by
          have : q ≤ q * k := Nat.le_mul_of_pos_right q hk
          omega⟩))
    have hc1' := (Real.continuousAt_const_rpow hconst_pos.ne').tendsto.comp hinv0
    rw [Real.rpow_zero] at hc1'; exact hc1'
  rw [one_mul] at hlim_c
  refine le_of_tendsto hlim_c ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hN1 : 1 ≤ B + q * k - 1 := by
    have : 1 ≤ q * k := Nat.mul_pos hq hk
    omega
  have hN_pos : (0 : ℝ) < ((B + q * k - 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  calc (m₀ / ((coprimeModP p 1).card : ℝ)) ^ ((1 : ℝ) / ((B + q * k - 1 : ℕ) : ℝ)) *
        c_lo ^ ((q : ℝ) / ((B + q * k - 1 : ℕ) : ℝ))
      = ((m₀ / ((coprimeModP p 1).card : ℝ)) * c_lo ^ q) ^ ((1 : ℝ) / ((B + q * k - 1 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow hconst_pos.le (pow_nonneg hc_lo.le q), ← Real.rpow_natCast c_lo q,
            ← Real.rpow_mul hc_lo.le, mul_one_div]
    _ ≤ (minSyracuseDensity p 1 α (B + q * k - 1)) ^ ((1 : ℝ) / ((B + q * k - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (hmin_ge q) (by positivity)
    _ ≤ feketeKrasikovFloor p α := le_ciSup hbdd ⟨B + q * k - 1, hN1⟩

/-! ## 2. Exact Mod-27 Bernstein Certificates (`p = 3`, All `3 ∤ c`, All `α ∈ (0, 1]`) -/

/-- Homogeneous Bernstein polynomial `∑_{k=0}^{n} c_k u^k v^{n - k}` (non-negative for `u, v ≥ 0`). -/
private def bernEval : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [c], _, _ => (c : ℝ)
  | c :: cs, u, v => (c : ℝ) * v ^ cs.length + u * bernEval cs u v

private lemma bernEval_nonneg (cs : List ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ bernEval cs u v := by
  induction cs with
  | nil => simp [bernEval]
  | cons c cs ih =>
      cases cs with
      | nil => simp [bernEval]
      | cons d ds =>
          simp only [bernEval]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)) (mul_nonneg hu ih)

/-- Degree-12 cyclotomic factor `t^12 + t^6 + 1`. -/
def denomD12 (t : ℝ) : ℝ := t ^ 12 + t ^ 6 + 1

/-- Degree-4 cyclotomic factor `t^4 - t^3 + t^2 - t + 1`. -/
def denomE4 (t : ℝ) : ℝ := t ^ 4 - t ^ 3 + t ^ 2 - t + 1

private lemma denomD12_pos (t : ℝ) : 0 < denomD12 t := by unfold denomD12; positivity

private lemma denomE4_pos {t : ℝ} (ht : 1 ≤ t) : 0 < denomE4 t := by
  unfold denomE4
  have h : t ^ 4 - t ^ 3 + t ^ 2 - t + 1 = t ^ 3 * (t - 1) + t * (t - 1) + 1 := by ring
  rw [h]; nlinarith [pow_nonneg (by linarith : 0 ≤ t) 3]

private lemma b21_cert_0 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * t ^ 3 * (t ^ 10 - t ^ 9 + t ^ 8 - t ^ 7 + t ^ 4 - t + 1) / (denomD12 t * denomE4 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (denomD12_pos t) (denomE4_pos ht1))]
  have hb := bernEval_nonneg [30051, 721224, 8367120, 62254053, 331293183, 1329431136, 4132760161, 10078878180,
    19346777383, 29111510952, 33950001740, 30062944434, 19533250152, 8781293829, 2440506894, 315958116, 0]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * t ^ 3 * (t ^ 10 - t ^ 9 + t ^ 8 - t ^ 7 + t ^ 4 - t + 1)) - 5240 * (denomD12 t * denomE4 t) =
    bernEval [30051, 721224, 8367120, 62254053, 331293183, 1329431136, 4132760161, 10078878180,
      19346777383, 29111510952, 33950001740, 30062944434, 19533250152, 8781293829, 2440506894, 315958116, 0]
      (t - 1) (2 - t) := by unfold denomD12 denomE4; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b21_cert_1 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * (t ^ 10 - t ^ 8 + t ^ 5 - t + 1) / denomD12 t := by
  rw [div_le_div_iff₀ (by norm_num) (denomD12_pos t)]
  have hb := bernEval_nonneg [30051, 540918, 4778109, 26771274, 104267181, 293877483, 608665753, 925305003,
    1016373408, 780259617, 393766227, 115899063, 14767389] (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * (t ^ 10 - t ^ 8 + t ^ 5 - t + 1)) - 5240 * denomD12 t =
    bernEval [30051, 540918, 4778109, 26771274, 104267181, 293877483, 608665753, 925305003,
      1016373408, 780259617, 393766227, 115899063, 14767389] (t - 1) (2 - t) := by
    unfold denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b21_cert_2 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * t ^ 2 * (t ^ 9 - t ^ 8 + t ^ 6 - t ^ 5 + t ^ 4 - t ^ 2 + 1) / denomD12 t := by
  rw [div_le_div_iff₀ (by norm_num) (denomD12_pos t)]
  have hb := bernEval_nonneg [30051, 540918, 4778109, 27137442, 108661197, 318319197, 691694347, 1114934256,
    1316631168, 1107018786, 627198327, 214352484, 33304644] (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * t ^ 2 * (t ^ 9 - t ^ 8 + t ^ 6 - t ^ 5 + t ^ 4 - t ^ 2 + 1)) - 5240 * denomD12 t =
    bernEval [30051, 540918, 4778109, 27137442, 108661197, 318319197, 691694347, 1114934256,
      1316631168, 1107018786, 627198327, 214352484, 33304644] (t - 1) (2 - t) := by
    unfold denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b21_cert_3 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * t * (t ^ 14 - t ^ 13 + t ^ 9 - t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 - t + 1) / (denomD12 t * denomE4 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (denomD12_pos t) (denomE4_pos ht1))]
  have hb := bernEval_nonneg [30051, 721224, 8641746, 67792344, 385394505, 1668914643, 5657575255, 15238322613,
    32820157798, 56507056437, 77258247314, 82750308702, 67883171376, 41129581911, 17319468948, 4519520985, 549526626]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * t * (t ^ 14 - t ^ 13 + t ^ 9 - t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 - t + 1)) - 5240 * (denomD12 t * denomE4 t) =
    bernEval [30051, 721224, 8641746, 67792344, 385394505, 1668914643, 5657575255, 15238322613,
      32820157798, 56507056437, 77258247314, 82750308702, 67883171376, 41129581911, 17319468948, 4519520985, 549526626]
      (t - 1) (2 - t) := by unfold denomD12 denomE4; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b21_cert_4 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * (t ^ 16 - 2 * t ^ 15 + 2 * t ^ 14 - 2 * t ^ 13 + 2 * t ^ 12 - t ^ 11 + t ^ 10 - t ^ 9 + 2 * t ^ 8 - 3 * t ^ 7 + 2 * t ^ 6 - t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - 2 * t + 1) / (denomD12 t * denomE4 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos (denomD12_pos t) (denomE4_pos ht1))]
  have hb := bernEval_nonneg [30051, 721224, 8504433, 64954542, 358206531, 1508853456, 5013989224, 13389448839,
    28987202716, 50921667078, 72118026701, 81180226089, 70927766754, 46326009312, 21260901300, 6108644334, 825937695]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * (t ^ 16 - 2 * t ^ 15 + 2 * t ^ 14 - 2 * t ^ 13 + 2 * t ^ 12 - t ^ 11 + t ^ 10 - t ^ 9 + 2 * t ^ 8 - 3 * t ^ 7 + 2 * t ^ 6 - t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - 2 * t + 1)) - 5240 * (denomD12 t * denomE4 t) =
    bernEval [30051, 721224, 8504433, 64954542, 358206531, 1508853456, 5013989224, 13389448839,
      28987202716, 50921667078, 72118026701, 81180226089, 70927766754, 46326009312, 21260901300, 6108644334, 825937695]
      (t - 1) (2 - t) := by unfold denomD12 denomE4; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b21_cert_5 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (5240 / 15257 : ℝ) ≤ 3 * t * (t ^ 4 - t ^ 2 + 1) * (t ^ 7 - t ^ 6 + t ^ 5 - t ^ 4 + t ^ 2 - t + 1) / denomD12 t := by
  rw [div_le_div_iff₀ (by norm_num) (denomD12_pos t)]
  have hb := bernEval_nonneg [30051, 540918, 4778109, 27228984, 110720892, 336032574, 774631399, 1355643945,
    1773013809, 1677371217, 1082665548, 425951817, 76970178] (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 15257 * (3 * t * (t ^ 4 - t ^ 2 + 1) * (t ^ 7 - t ^ 6 + t ^ 5 - t ^ 4 + t ^ 2 - t + 1)) - 5240 * denomD12 t =
    bernEval [30051, 540918, 4778109, 27228984, 110720892, 336032574, 774631399, 1355643945,
      1773013809, 1677371217, 1082665548, 425951817, 76970178] (t - 1) (2 - t) := by
    unfold denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_0 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * t * (t ^ 10 - t ^ 8 + t ^ 5 - t + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1664595, 18498162, 131749002, 667301292, 2529149427, 7370178975, 16741904382,
    29785160125, 41388227607, 44460621225, 36205594227, 21613083894, 8923644117, 2278104870, 271089783, 0]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * t * (t ^ 10 - t ^ 8 + t ^ 5 - t + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1664595, 18498162, 131749002, 667301292, 2529149427, 7370178975, 16741904382,
      29785160125, 41388227607, 44460621225, 36205594227, 21613083894, 8923644117, 2278104870, 271089783, 0]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_1 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * t ^ 3 * (t ^ 9 - t ^ 8 + t ^ 6 - t ^ 5 + t ^ 4 - t ^ 2 + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1664595, 18498162, 132448050, 679185108, 2624045193, 7842385899, 18376540749,
    33938466436, 49339199559, 56035458009, 48972657375, 32112173187, 15159327039, 4803590532, 894727980, 70778610]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * t ^ 3 * (t ^ 9 - t ^ 8 + t ^ 6 - t ^ 5 + t ^ 4 - t ^ 2 + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1664595, 18498162, 132448050, 679185108, 2624045193, 7842385899, 18376540749,
      33938466436, 49339199559, 56035458009, 48972657375, 32112173187, 15159327039, 4803590532, 894727980, 70778610]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_2 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * t ^ 2 * (t ^ 4 - t ^ 2 + 1) * (t ^ 7 - t ^ 6 + t ^ 5 - t ^ 4 + t ^ 2 - t + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1664595, 18498162, 132622812, 683991063, 2679095223, 8206415145, 19959971850,
    38777014549, 60096237564, 73724168601, 70541958177, 51405635844, 27476203275, 10120637001, 2286183024, 237501558]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * t ^ 2 * (t ^ 4 - t ^ 2 + 1) * (t ^ 7 - t ^ 6 + t ^ 5 - t ^ 4 + t ^ 2 - t + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1664595, 18498162, 132622812, 683991063, 2679095223, 8206415145, 19959971850,
      38777014549, 60096237564, 73724168601, 70541958177, 51405635844, 27476203275, 10120637001, 2286183024, 237501558]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_3 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * t ^ 3 * (t ^ 10 - t ^ 9 + t ^ 8 - t ^ 7 + t ^ 4 - t + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1751976, 20420544, 153157347, 823975425, 3353414400, 10616208363, 26513721612,
    52518201085, 82410199248, 101719555524, 97413450678, 70764022584, 37601564031, 13749307788, 3082748220, 318241602]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * t ^ 3 * (t ^ 10 - t ^ 9 + t ^ 8 - t ^ 7 + t ^ 4 - t + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1751976, 20420544, 153157347, 823975425, 3353414400, 10616208363, 26513721612,
      52518201085, 82410199248, 101719555524, 97413450678, 70764022584, 37601564031, 13749307788, 3082748220, 318241602]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_6 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * t * (t ^ 14 - t ^ 13 + t ^ 9 - t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 - t + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1751976, 20944830, 163730448, 927259767, 4001519277, 13527218997, 36363570075,
    78240109150, 134710786083, 184398933438, 197998418826, 163068417648, 99357386733, 42154598982, 11107731879, 1367337888]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * t * (t ^ 14 - t ^ 13 + t ^ 9 - t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 - t + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1751976, 20944830, 163730448, 927259767, 4001519277, 13527218997, 36363570075,
      78240109150, 134710786083, 184398933438, 197998418826, 163068417648, 99357386733, 42154598982, 11107731879, 1367337888]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma b12_cert_8 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (1598 / 9709 : ℝ) ≤ 9 * (t ^ 16 - 2 * t ^ 15 + 2 * t ^ 14 - 2 * t ^ 13 + 2 * t ^ 12 - t ^ 11 + t ^ 10 - t ^ 9 + 2 * t ^ 8 - 3 * t ^ 7 + 2 * t ^ 6 - t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - 2 * t + 1) / (denomD3 t * denomD12 t) := by
  rw [div_le_div_iff₀ (by norm_num) (mul_pos denomD3_pos (denomD12_pos t))]
  have hb := bernEval_nonneg [72999, 1751976, 20682687, 158312826, 875355453, 3695947920, 12298554756, 32833901961,
    70922649448, 124047770034, 174585784995, 195000988383, 168880827006, 109277839044, 49679151654, 14141512818, 1895031747]
    (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)
  have heq : 9709 * (9 * (t ^ 16 - 2 * t ^ 15 + 2 * t ^ 14 - 2 * t ^ 13 + 2 * t ^ 12 - t ^ 11 + t ^ 10 - t ^ 9 + 2 * t ^ 8 - 3 * t ^ 7 + 2 * t ^ 6 - t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 - 2 * t + 1)) - 1598 * (denomD3 t * denomD12 t) =
    bernEval [72999, 1751976, 20682687, 158312826, 875355453, 3695947920, 12298554756, 32833901961,
      70922649448, 124047770034, 174585784995, 195000988383, 168880827006, 109277839044, 49679151654, 14141512818, 1895031747]
      (t - 1) (2 - t) := by unfold denomD3 denomD12; simp only [bernEval, List.length_cons, List.length_nil]; norm_num; ring
  linarith

private lemma p3_c1_level0_eq {α : ℝ} (hα : 0 < α) {u : ℕ} (hu : u ∈ coprimeModP 3 1) :
    statSyracuseDensity 3 1 α 0 u = if u = 1 then 2 / ((2 : ℝ) ^ α + 1) else 2 * (2 : ℝ) ^ α / ((2 : ℝ) ^ α + 1) := by
  rw [statSyracuseDensity_zero, statSeedModP_three_eq_p3StatSeed (by decide) hα hu]
  rcases (by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hu : u = 1 ∨ u = 2) with rfl | rfl <;>
    unfold p3StatSeed <;> simp

private lemma p3_c1_kl_fac {α : ℝ} (hα : 0 < α) {D : ℕ} (hD1 : 1 ≤ D) {P : ℝ} (hP : P ≠ 0)
    (hfacD : ((2 : ℝ) ^ α) ^ D - 1 = ((2 : ℝ) ^ α - 1) * P) {j : ℕ} (hj : j ∈ Finset.range D) :
    (kirchhoffLamP 3 α)⁻¹ * (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α) =
    3 / P * ((2 : ℝ) ^ α) ^ (D - 1 - j) := by
  set t : ℝ := (2 : ℝ) ^ α
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
  have ht_pos : 0 < t := by linarith
  have hjD : j ≤ D - 1 := by have := Finset.mem_range.mp hj; omega
  have htp : ∀ m : ℕ, (2 : ℝ) ^ (-((m : ℕ) : ℝ) * α) = (t ^ m)⁻¹ := fun m => by
    rw [show -((m : ℕ) : ℝ) * α = -(α * (m : ℝ)) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hlam : kirchhoffLamP 3 α = (3 : ℝ) ^ α / (3 * (t - 1)) := by
    unfold kirchhoffLamP; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    change (3 : ℝ) ^ α / 3 / (t - 1) = (3 : ℝ) ^ α / (3 * (t - 1)); field_simp [(by linarith : t - 1 ≠ 0)]
  have htj : t ^ j * t ^ (D - 1 - j) = t ^ (D - 1) := by rw [← pow_add, show j + (D - 1 - j) = D - 1 by omega]
  have hsubD : 1 - (t ^ D)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht1 (by omega : D ≠ 0))]
  rw [htp D, htp j, Real.div_rpow (by norm_num) (by norm_num) α, hlam]
  have hL : ((3 : ℝ) ^ α / (3 * (t - 1)))⁻¹ * (1 - (t ^ D)⁻¹)⁻¹ * ((t ^ j)⁻¹ * ((3 : ℝ) ^ α / t)) =
      3 * (t - 1) * t ^ (D - 1) / ((t ^ D - 1) * t ^ j) := by
    have hDpow : t ^ D = t * t ^ (D - 1) := by rw [← pow_succ', show D - 1 + 1 = D by omega]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne', (by linarith : t - 1 ≠ 0),
      ht_pos.ne', (pow_pos ht_pos j).ne', (pow_pos ht_pos D).ne',
      hsubD, (by linarith [one_lt_pow₀ ht1 (by omega : D ≠ 0)] : t ^ D - 1 ≠ 0)]
    rw [hDpow]
  rw [hL, hfacD]; field_simp [hP, (by linarith : t - 1 ≠ 0), (pow_pos ht_pos j).ne']; rw [← htj]

private lemma p3_c1_level1_eq {α : ℝ} (hα : 0 < α) {u : ℕ} (hu : u ∈ coprimeModP 3 2) :
    let t := (2 : ℝ) ^ α
    let d := (t + 1) * denomD3 t
    statSyracuseDensity 3 1 α 1 u =
      if u = 1 then 6 * t ^ 3 / d else if u = 2 then 6 * t ^ 4 / d
      else if u = 4 then 6 * denomE4 t / d else if u = 5 then 6 * t ^ 2 / d
      else if u = 7 then 6 * t / d else 6 * t * denomE4 t / d := by
  intro t d
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
  have htp1 : t + 1 ≠ 0 := by linarith
  have hd3 : denomD3 t ≠ 0 := denomD3_pos.ne'
  have hdirect : statSyracuseDensity 3 1 α 1 u =
      3 / ((t + 1) * denomD3 t) * ∑ j ∈ Finset.range 6, t ^ (5 - j) *
        ((if (2 : ℕ) = (2 ^ j * u) % 9 then 2 / (t + 1) else 0) +
         (if (8 : ℕ) = (2 ^ j * u) % 9 then 2 * t / (t + 1) else 0)) := by
    rw [statSyracuseDensity_succ (p := 3) (c := 1) (α := α) (M := 0) (r := u)]; unfold klCycleSum
    rw [show (1 : ℕ) + 0 + 1 = 2 by rfl, show Nat.totient (3 ^ 2) = 6 by decide,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hf := p3_c1_kl_fac hα (D := 6) (by decide) (P := (t + 1) * denomD3 t) (mul_ne_zero htp1 hd3)
      (by change t ^ 6 - 1 = (t - 1) * ((t + 1) * denomD3 t); unfold denomD3; ring) hj
    have hd_eq : dualCP 3 1 2 (statSyracuseDensity 3 1 α 0) (mul2PowP 3 2 j u) =
        (if (2 : ℕ) = (2 ^ j * u) % 9 then 2 / (t + 1) else 0) +
        (if (8 : ℕ) = (2 ^ j * u) % 9 then 2 * t / (t + 1) else 0) := by
      unfold dualCP; rw [show 2 - 1 = 1 by rfl, show coprimeModP 3 1 = {1, 2} by decide,
        Finset.sum_pair (by decide), p3_c1_level0_eq hα (by decide), p3_c1_level0_eq hα (by decide),
        show oddChildModP 3 1 2 1 = 2 by decide, show oddChildModP 3 1 2 2 = 8 by decide]; rfl
    rw [show (kirchhoffLamP 3 α)⁻¹ * ((1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * α))⁻¹ *
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
          dualCP 3 1 2 (statSyracuseDensity 3 1 α 0) (mul2PowP 3 2 j u))) =
      ((kirchhoffLamP 3 α)⁻¹ * (1 - (2 : ℝ) ^ (-((6 : ℕ) : ℝ) * α))⁻¹ *
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α)) *
        dualCP 3 1 2 (statSyracuseDensity 3 1 α 0) (mul2PowP 3 2 j u) by ring, hf, hd_eq]; ring
  rw [hdirect]
  have hu_mem : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8 := by
    simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hu
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num;
     dsimp only [d]; field_simp [htp1, hd3]; try simp only [denomE4]
     ring)

private lemma p3_c1_level2_eq_sum6 {α : ℝ} (hα : 0 < α) {r : ℕ} :
    let t := (2 : ℝ) ^ α
    statSyracuseDensity 3 1 α 2 r =
      3 / (denomD12 t * denomD3 t * (t + 1)) *
        ∑ j ∈ Finset.range 18, t ^ (17 - j) *
          (∑ u ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
            if oddChildModP 3 1 3 u = (2 ^ j * r) % 27 then statSyracuseDensity 3 1 α 1 u else 0) := by
  intro t
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hα
  rw [statSyracuseDensity_succ (p := 3) (c := 1) (α := α) (M := 1) (r := r)]; unfold klCycleSum
  rw [show (1 : ℕ) + 1 + 1 = 3 by rfl, show Nat.totient (3 ^ 3) = 18 by decide,
    show ((3 : ℕ) : ℝ) = 3 by norm_num, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hP_ne : denomD12 t * denomD3 t * (t + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (denomD12_pos t).ne' denomD3_pos.ne') (by linarith)
  have hf := p3_c1_kl_fac hα (D := 18) (by decide) (P := denomD12 t * denomD3 t * (t + 1)) hP_ne
    (by change t ^ 18 - 1 = (t - 1) * (denomD12 t * denomD3 t * (t + 1)); unfold denomD3 denomD12; ring) hj
  have hdual_eq : ∀ s : ℕ, dualCP 3 1 3 (statSyracuseDensity 3 1 α 1) s =
      ∑ u ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
        if oddChildModP 3 1 3 u = s then statSyracuseDensity 3 1 α 1 u else 0 := fun s => by
    unfold dualCP; rw [show 3 - 1 = 2 by rfl, show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide]
  rw [show (kirchhoffLamP 3 α)⁻¹ * ((1 - (2 : ℝ) ^ (-((18 : ℕ) : ℝ) * α))⁻¹ *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
        dualCP 3 1 3 (statSyracuseDensity 3 1 α 1) (mul2PowP 3 3 j r))) =
    ((kirchhoffLamP 3 α)⁻¹ * (1 - (2 : ℝ) ^ (-((18 : ℕ) : ℝ) * α))⁻¹ *
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α)) *
      dualCP 3 1 3 (statSyracuseDensity 3 1 α 1) (mul2PowP 3 3 j r) by ring, hf, hdual_eq, mul_assoc]
  rfl

private lemma p3_c1_mod27_branch_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {r : ℕ} (hr : r ∈ coprimeModP 3 3) :
    (5240 / 15257 : ℝ) ≤ statSyracuseDensity 3 1 α 2 r / statSyracuseDensity 3 1 α 1 (r % 9) ∧
    (1598 / 9709 : ℝ) ≤ statSyracuseDensity 3 1 α 2 r / statSyracuseDensity 3 1 α 0 (r % 3) := by
  set t : ℝ := (2 : ℝ) ^ α
  have ht1 : 1 ≤ t := (Real.one_lt_rpow (by norm_num) hα0).le
  have ht2 : t ≤ 2 := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  have ht_pos : 0 < t := by linarith
  have htp1 : t + 1 ≠ 0 := by linarith
  have hd3 : denomD3 t ≠ 0 := denomD3_pos.ne'
  have hd12 : denomD12 t ≠ 0 := (denomD12_pos t).ne'
  have he4 : denomE4 t ≠ 0 := (denomE4_pos ht1).ne'
  have h2 := p3_c1_level2_eq_sum6 hα0 (r := r)
  have hsum_eval : ∀ (j1 j2 j4 j5 j7 j8 : ℕ), j1 < 18 → j2 < 18 → j4 < 18 → j5 < 18 → j7 < 18 → j8 < 18 →
      (∀ j < 18, (2 ^ j * r) % 27 = 2 ↔ j = j1) → (∀ j < 18, (2 ^ j * r) % 27 = 17 ↔ j = j2) →
      (∀ j < 18, (2 ^ j * r) % 27 = 20 ↔ j = j4) → (∀ j < 18, (2 ^ j * r) % 27 = 8 ↔ j = j5) →
      (∀ j < 18, (2 ^ j * r) % 27 = 11 ↔ j = j7) → (∀ j < 18, (2 ^ j * r) % 27 = 26 ↔ j = j8) →
      ∑ j ∈ Finset.range 18, t ^ (17 - j) * (∑ u ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
        if oddChildModP 3 1 3 u = (2 ^ j * r) % 27 then statSyracuseDensity 3 1 α 1 u else 0) =
      t ^ (17 - j1) * statSyracuseDensity 3 1 α 1 1 + t ^ (17 - j2) * statSyracuseDensity 3 1 α 1 2 +
      t ^ (17 - j4) * statSyracuseDensity 3 1 α 1 4 + t ^ (17 - j5) * statSyracuseDensity 3 1 α 1 5 +
      t ^ (17 - j7) * statSyracuseDensity 3 1 α 1 7 + t ^ (17 - j8) * statSyracuseDensity 3 1 α 1 8 := by
    intro j1 j2 j4 j5 j7 j8 h1 h2' h4 h5 h7 h8 e1 e2 e4 e5 e7 e8
    have hswap : ∀ x : ℕ, ∑ u ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
        (if oddChildModP 3 1 3 u = x then statSyracuseDensity 3 1 α 1 u else 0) =
        (if (2 : ℕ) = x then statSyracuseDensity 3 1 α 1 1 else 0) + (if (17 : ℕ) = x then statSyracuseDensity 3 1 α 1 2 else 0) +
        (if (20 : ℕ) = x then statSyracuseDensity 3 1 α 1 4 else 0) + (if (8 : ℕ) = x then statSyracuseDensity 3 1 α 1 5 else 0) +
        (if (11 : ℕ) = x then statSyracuseDensity 3 1 α 1 7 else 0) + (if (26 : ℕ) = x then statSyracuseDensity 3 1 α 1 8 else 0) := fun x => by
      rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
        Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)),
        Finset.sum_singleton,
        show oddChildModP 3 1 3 1 = 2 by decide, show oddChildModP 3 1 3 2 = 17 by decide,
        show oddChildModP 3 1 3 4 = 20 by decide, show oddChildModP 3 1 3 5 = 8 by decide,
        show oddChildModP 3 1 3 7 = 11 by decide, show oddChildModP 3 1 3 8 = 26 by decide]
      ring
    have hpick : ∀ (a ja : ℕ) (v : ℝ), ja < 18 → (∀ j < 18, (2 ^ j * r) % 27 = a ↔ j = ja) →
        ∑ j ∈ Finset.range 18, (if a = (2 ^ j * r) % 27 then t ^ (17 - j) * v else 0) = t ^ (17 - ja) * v := by
      intro a ja v hja ea; rw [Finset.sum_eq_single ja]
      · simp [(ea ja hja).mpr rfl]
      · intro j hj hne; simp [show a ≠ (2 ^ j * r) % 27 from fun he => hne ((ea j (Finset.mem_range.mp hj)).mp he.symm)]
      · intro hn; exact absurd (Finset.mem_range.mpr hja) hn
    simp_rw [hswap, mul_add, Finset.sum_add_distrib]
    simp_rw [show ∀ (a : ℕ) (v : ℝ), (∑ j ∈ Finset.range 18, t ^ (17 - j) * (if a = (2 ^ j * r) % 27 then v else 0)) =
      ∑ j ∈ Finset.range 18, if a = (2 ^ j * r) % 27 then t ^ (17 - j) * v else 0 from
      fun a v => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring]
    rw [hpick 2 j1 _ h1 e1, hpick 17 j2 _ h2' e2, hpick 20 j4 _ h4 e4, hpick 8 j5 _ h5 e5, hpick 11 j7 _ h7 e7, hpick 26 j8 _ h8 e8]
  have ht2_lift : ∀ x : ℝ, (1598 / 9709 : ℝ) ≤ x → (1598 / 9709 : ℝ) ≤ t ^ 2 * x := fun x hx =>
    hx.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ ht1))
  have h0_1 : statSyracuseDensity 3 1 α 0 1 = 2 / (t + 1) := by simpa using p3_c1_level0_eq hα0 (u := 1) (by decide)
  have h0_2 : statSyracuseDensity 3 1 α 0 2 = 2 * t / (t + 1) := by simpa using p3_c1_level0_eq hα0 (u := 2) (by decide)
  have h1_1 : statSyracuseDensity 3 1 α 1 1 = 6 * t ^ 3 / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 1) (by decide)
  have h1_2 : statSyracuseDensity 3 1 α 1 2 = 6 * t ^ 4 / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 2) (by decide)
  have h1_4 : statSyracuseDensity 3 1 α 1 4 = 6 * denomE4 t / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 4) (by decide)
  have h1_5 : statSyracuseDensity 3 1 α 1 5 = 6 * t ^ 2 / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 5) (by decide)
  have h1_7 : statSyracuseDensity 3 1 α 1 7 = 6 * t / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 7) (by decide)
  have h1_8 : statSyracuseDensity 3 1 α 1 8 = 6 * t * denomE4 t / ((t + 1) * denomD3 t) := by simpa using p3_c1_level1_eq hα0 (u := 8) (by decide)
  have hr_cases : r ∈ ({1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26} : Finset ℕ) := by
    simpa [show coprimeModP 3 3 = {1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26} by decide] using hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_cases
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h2, hsum_eval 1 15 7 3 13 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_1 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 0 14 6 2 12 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_1 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 17 13 5 1 11 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_0 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_3 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 14 10 2 16 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_5 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 3 17 9 5 15 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 16 12 4 0 10 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_0 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_3 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 13 9 1 15 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_5 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_2 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 6 2 12 8 0 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_0 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 11 7 17 13 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_4 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_8 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 2 16 8 4 14 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 15 11 3 17 9 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_5 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_2 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 4 0 10 6 16 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_3 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_6 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 7 3 13 9 1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_0 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 12 8 0 14 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_5 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      (ht2_lift _ (b12_cert_2 ht1 ht2)).trans_eq (by unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring)⟩
  · rw [h2, hsum_eval 5 1 11 7 17 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_3 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_6 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 8 4 14 10 2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_0 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 9 5 15 11 3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_1]
    exact ⟨by convert b21_cert_1 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring,
      by convert b12_cert_0 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩
  · rw [h2, hsum_eval 10 6 16 12 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1_1, h1_2, h1_4, h1_5, h1_7, h1_8, h0_2]
    exact ⟨by convert b21_cert_4 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, he4, ht_pos.ne']; ring,
      by convert b12_cert_8 ht1 ht2 using 1; unfold denomD3 denomD12 denomE4; field_simp [htp1, hd3, hd12, ht_pos.ne']; ring⟩

/-- **Theorem 3:** Mod-`27` Bernstein-certified all-`α ∈ (0, 1]`, all-`3 ∤ c` bound
`α_max(ν_{3, α}) ≤ 1 - log(1598 / 9709) / (2 log 3) < 2`. -/
theorem p3_unit_alpha_mod27_alpha_max_lt_two {c : ℤ} {α : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (5240 / 15257 : ℝ) ≤ (coprimeModP 3 3).inf' (by decide)
      (fun r => statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 1 (r % 9)) ∧
    (1598 / 9709 : ℝ) ≤ (coprimeModP 3 3).inf' (by decide)
      (fun r => statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 0 (r % 3)) ∧
    1 - Real.log (feketeKrasikovFloor 3 α) / Real.log 3 ≤
      1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) ∧
    1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) < 2 := by
  have hp : Nat.Prime 3 := by decide
  have hinv : ∀ r ∈ coprimeModP 3 3,
      (5240 / 15257 : ℝ) ≤ statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 1 (r % 9) ∧
      (1598 / 9709 : ℝ) ≤ statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 0 (r % 3) := fun r hr => by
    obtain ⟨y, hy, hmy⟩ := (mulModP_mem_and_bij hp hc (by decide : 1 ≤ 3)).2.2 r hr
    rw [show statSyracuseDensity 3 c α 2 r = statSyracuseDensity 3 1 α 2 y by
          rw [← hmy]; exact statSyracuseDensity_mulModP_eq hp (by decide) hc hα0 2 y hy,
        show statSyracuseDensity 3 c α 1 (r % 9) = statSyracuseDensity 3 1 α 1 (y % 9) by
          rw [← hmy, show (9 : ℕ) = 3 ^ 2 by norm_num, mulModP_mod_dvd hp (by decide : 2 ≤ 3)]
          exact statSyracuseDensity_mulModP_eq hp (by decide) hc hα0 1 (y % 9) (mod_pow_mem_coprimeModP hp (by decide) hy),
        show statSyracuseDensity 3 c α 0 (r % 3) = statSyracuseDensity 3 1 α 0 (y % 3) by
          have h3 : mulModP 3 c 3 y % 3 = mulModP 3 c 1 (y % 3) := by
            simpa using mulModP_mod_dvd (p := 3) (m := 1) (k := 3) (y := y) (c := c) hp (by decide)
          rw [← hmy, h3]
          exact statSyracuseDensity_mulModP_eq hp (by decide) hc hα0 0 (y % 3) (mod_pow_mem_coprimeModP hp (by decide) hy)]
    exact p3_c1_mod27_branch_bounds hα0 hα1 hy
  have hpos0 : ∀ r ∈ coprimeModP 3 1, 0 < statSyracuseDensity 3 1 α 0 r := fun r hr => by
    have ht1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
    exact lt_of_lt_of_le (div_pos (by norm_num) (by linarith))
      (statSyracuseDensity_three_alpha_seed_bounds (c := 1) (by decide) hα0 hr).1
  have hρ := feketeKrasikovFloor_ge_multistep_rmin_rpow (p := 3) (B := 1) (k := 2) (α := α)
    (c_lo := 1598 / 9709) hp (by decide) le_rfl (by decide) hα0 (by norm_num) hpos0
    (fun w hw => (le_div_iff₀ (hpos0 (w % 3) (mod_pow_mem_coprimeModP hp le_rfl hw))).mp
      (p3_c1_mod27_branch_bounds hα0 hα1 hw).2)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ρ := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1598 / 9709) _) hρ
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1598 / 9709)] at hlog_ρ
  have hamax : 1 - Real.log (feketeKrasikovFloor 3 α) / Real.log 3 ≤
      1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) := by
    have h := div_le_div_of_nonneg_right hlog_ρ hlog3.le
    rw [show (1 / ((2 : ℕ) : ℝ) * Real.log (1598 / 9709 : ℝ)) / Real.log 3 =
      Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) by push_cast; ring] at h
    linarith
  have hlt2 : 1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) < 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 9709 / 1598) (by norm_num : (9709 / 1598 : ℝ) < 9)
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
      show Real.log (9709 / 1598 : ℝ) = -Real.log (1598 / 9709 : ℝ) by rw [← Real.log_inv]; norm_num] at h
    push_cast at h
    have hd : -Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) < 1 :=
      (div_lt_one (by positivity : 0 < 2 * Real.log 3)).mpr h
    rw [neg_div] at hd; linarith
  exact ⟨Finset.le_inf' _ _ fun r hr => (hinv r hr).1, Finset.le_inf' _ _ fun r hr => (hinv r hr).2, hamax, hlt2⟩

end

end CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase

-- APAF Bioinformatics | KrasikovMultistepTreeDoublingAndWarmGibbsBase.lean | Approved | 2026-12-28
