/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase

/-!
# Policy-Independent `mod p^2` Entry-Band Row Sums & Doob DV-KS Bundle (`SB #698` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports), building on `KrasikovDoobDVKSAndModP2RowSumBase` (Part A + Part C) and reusing
`entryBand` / `mul2PowP` / `entryBand_card_eq_pow` from `SB #682`
`KrasikovEntryBandBellmanConeInvarianceBase`:

1. **Order of `2^(p-1)` mod `p^k` (`k ≥ 2`)** for non-Wieferich odd primes.
2. **Exact `mod p^2` destination & lift invariance (`B ≥ 3`):**
   `entryBand_dst_mod_p2_depends_only_on_j`.
3. **Uniform Haar left eigenvector (`L_unif^T 1 = 1`):**
   `entryBand_liftAvg_col_stochastic` for all `p, d, n_l ≥ 1`, `0 < w_e < 1`.
4. **Universal `B ≥ 3` policy-independent `mod p^2` row-sum law:**
   `entryBand_rowSum_policy_indep_mod_p2`, universal mean `1` (`entryBand_rowSum_mean_eq_one`),
   exact rational evaluations at `(3, 1/2)`, `(3, 1/4)`, `(5, 1/2)`, Doob DV row-sum ceiling
   `entryBand_doob_log_rho_le_mod_p2_avg`, and uniform-Doob KL bound
   `entryBand_kl_vs_unif_doob_le`.
5. **Principal bundle:** `krasikov_doob_dv_ks_and_mod_p2_rowsum_core`.
-/

namespace CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

/-! ## 1. Discrete-Log Order & Exact `mod p^2` Reduction (`B ≥ 3`) -/

/-- Exact `p`-term geometric row-sum summand `a_{p, w_e}(m)` indexed by `g^m ≡ 1 + p c (mod p^2)`. -/
def modP2RowSumA (p : ℕ) (w_e : ℝ) (m : Fin p) : ℝ :=
  let d := p - 1
  let c := ((2 ^ (d * m.val)) % (p ^ 2)) / p
  if c = 0 then 0
  else if h : ∃ j : Fin d, (2 ^ j.val) % p = c then
    (p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - h.choose.val)
  else 0

/-- Closed-form `p`-term geometric sum `S_{p, w_e}(k)`. -/
def modP2RowSum (p : ℕ) (w_e : ℝ) (k : Fin p) : ℝ :=
  let d := p - 1
  (1 - w_e ^ (d * p))⁻¹ *
    ∑ s : Fin p, w_e ^ (d * s.val) *
      modP2RowSumA p w_e ⟨(k.val + 1 + s.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
        absurd h0 (Fin.pos k).ne')⟩

private lemma mod_p_add_sub_cancel_right {p m k : ℕ} (hp : 0 < p) (hm : m < p) (hk : k < p) :
    (k + 1 + (m + p - 1 - k) % p) % p = m := by
  have : NeZero p := ⟨hp.ne'⟩
  have hsub_le : k ≤ m + p - 1 := by omega
  have h1 : (((k + 1 + (m + p - 1 - k) % p) % p : ℕ) : ZMod p) = (m : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_mod,
        Nat.cast_sub hsub_le, Nat.cast_sub (by omega : 1 ≤ m + p)]
    push_cast; rw [ZMod.natCast_self]; ring
  have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  change _ % p = m % p at hnat
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt hm] at hnat

private lemma mod_p_sub_add_cancel_right {p s k : ℕ} (hp : 0 < p) (hs : s < p) (hk : k < p) :
    ((k + 1 + s) % p + p - 1 - k) % p = s := by
  have : NeZero p := ⟨hp.ne'⟩
  have hsub_le : k ≤ (k + 1 + s) % p + p - 1 := by omega
  have h1 : ((((k + 1 + s) % p + p - 1 - k) % p : ℕ) : ZMod p) = (s : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_sub hsub_le,
        Nat.cast_sub (by omega : 1 ≤ (k + 1 + s) % p + p), Nat.cast_add, ZMod.natCast_mod]
    push_cast; rw [ZMod.natCast_self]; ring
  have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  change _ % p = s % p at hnat
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt hs] at hnat

/-- Lifting the exponent for `2^(p-1)`: non-Wieferich forces
`g^(p^(k-2)) ≡ 1 + c * p^(k-1) (mod p^k)` with `p ∤ c` for every `k ≥ 2`. -/
lemma nonWieferich_lte_zmod {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    ∀ k : ℕ, 2 ≤ k →
      ∃ c : ℕ, ¬ p ∣ c ∧
        ((2 : ℤ) ^ (p - 1)) ^ p ^ (k - 2) ≡ 1 + (c : ℤ) * (p : ℤ) ^ (k - 1) [ZMOD ((p ^ k : ℕ) : ℤ)]
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, _ => by
      have : Fact p.Prime := ⟨hp⟩
      have hferm : 2 ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact ZMod.pow_card_sub_one_eq_one fun h0 => by
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
          have := hp.two_le; omega
      have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
      rcases (Nat.modEq_iff_dvd' hge1).mp hferm.symm with ⟨c, hc⟩
      have hndvd : ¬ p ∣ c := fun hd => by
        rcases hd with ⟨t, rfl⟩
        have heq : 2 ^ (p - 1) = 1 + t * p ^ 2 := by
          have : p * (p * t) = t * p ^ 2 := by ring
          omega
        exact hnw (by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith [hp.two_le])])
      refine ⟨c, hndvd, ?_⟩
      have hnat : 2 ^ (p - 1) = 1 + c * p := by rw [mul_comm]; omega
      have hz : ((2 : ℤ) ^ (p - 1)) = 1 + (c : ℤ) * (p : ℤ) := by exact_mod_cast hnat
      simp only [Nat.sub_self, pow_zero, pow_one, show 2 - 1 = 1 by decide, hz, Int.ModEq.refl]
  | k + 3, _ => by
      obtain ⟨c, hndvd, ih⟩ := nonWieferich_lte_zmod hp hp_odd hnw (k + 2) (by omega)
      refine ⟨c, hndvd, ?_⟩
      rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
      rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at ih
      rcases Int.modEq_iff_dvd.mp ih.symm with ⟨t, ht⟩
      set y : ℤ := (c : ℤ) + (p : ℤ) * t
      have hx : ((2 : ℤ) ^ (p - 1)) ^ p ^ k = 1 + y * (p : ℤ) ^ (k + 1) := by
        have hpk : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (k + 1) := by
          push_cast; rw [pow_succ']
        rw [hpk] at ht; simp only [y]; linarith
      rw [show p ^ (k + 1) = p ^ k * p from pow_succ p k, pow_mul, hx]
      refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
      have hp0 : (p : ZMod (p ^ (k + 3))) ^ (k + 3) = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      push_cast
      rw [add_comm (1 : ZMod (p ^ (k + 3))), add_pow]
      have hterm0 : ((y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 1)) ^ 0 *
          (1 : ZMod (p ^ (k + 3))) ^ (p - 0) * (Nat.choose p 0 : ZMod (p ^ (k + 3))) = 1 := by simp
      have hterm1 : ((y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 1)) ^ 1 *
          (1 : ZMod (p ^ (k + 3))) ^ (p - 1) * (Nat.choose p 1 : ZMod (p ^ (k + 3))) =
          (c : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 2) := by
        simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
        have hstep : (y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 1) *
            (p : ZMod (p ^ (k + 3))) = (y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
        rw [hstep]; simp only [y]; push_cast
        calc ((c : ZMod (p ^ (k + 3))) + (p : ZMod (p ^ (k + 3))) * (t : ZMod (p ^ (k + 3)))) *
              (p : ZMod (p ^ (k + 3))) ^ (k + 2)
            = (c : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 2) +
              (t : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 3) := by
                rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
          _ = _ := by rw [hp0, mul_zero, add_zero]
      have hterm_ge : ∀ i ∈ Finset.range (p + 1), i ≠ 0 → i ≠ 1 →
          ((y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 1)) ^ i *
            (1 : ZMod (p ^ (k + 3))) ^ (p - i) * (Nat.choose p i : ZMod (p ^ (k + 3))) = 0 := by
        intro i _ hne0 hne1
        have hp_ge_zero : ∀ e : ℕ, k + 3 ≤ e → (p : ZMod (p ^ (k + 3))) ^ e = 0 := fun e he => by
          rw [show e = (k + 3) + (e - (k + 3)) by omega,
              pow_add (p : ZMod (p ^ (k + 3))) (k + 3) (e - (k + 3)), hp0, zero_mul]
        by_cases h2 : i = 2
        · subst h2
          have hch2 : p ∣ Nat.choose p 2 := by
            refine ⟨(p - 1) / 2, ?_⟩
            rw [Nat.choose_two_right]
            have hpm : p - 1 = 2 * ((p - 1) / 2) := by omega
            calc p * (p - 1) / 2 = 2 * (p * ((p - 1) / 2)) / 2 := by
                  conv_lhs => rw [hpm]
                  congr 1; ring
              _ = p * ((p - 1) / 2) := Nat.mul_div_right _ (by decide)
          rcases hch2 with ⟨m, hm⟩
          rw [hm, one_pow, mul_one]; push_cast
          calc ((y : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) ^ (k + 1)) ^ 2 *
                ((p : ZMod (p ^ (k + 3))) * (m : ZMod (p ^ (k + 3))))
              = (y : ZMod (p ^ (k + 3))) ^ 2 * (m : ZMod (p ^ (k + 3))) *
                (p : ZMod (p ^ (k + 3))) ^ (1 + 2 * (k + 1)) := by ring
            _ = 0 := by rw [hp_ge_zero (1 + 2 * (k + 1)) (by omega), mul_zero]
        · have hi3 : 3 ≤ i := by omega
          rw [mul_pow, ← pow_mul, hp_ge_zero ((k + 1) * i) (by nlinarith), mul_zero, zero_mul, zero_mul]
      rw [Finset.sum_eq_add 0 1 (by decide) (fun i hi h0 => hterm_ge i hi h0.1 h0.2)
            (fun h => absurd (Finset.mem_range.mpr (by have := hp.two_le; omega)) h)
            (fun h => absurd (Finset.mem_range.mpr (by have := hp.two_le; omega)) h),
          hterm0, hterm1]

/-- For every non-Wieferich odd prime `p` and `k ≥ 2`, `orderOf ((2 : ZMod (p^k))^(p - 1)) = p^(k - 1)`. -/
theorem orderOf_two_pow_pred_mod_pow {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (p ^ k)) ^ (p - 1)) = p ^ (k - 1) := by
  set g : ZMod (p ^ k) := (2 : ZMod (p ^ k)) ^ (p - 1)
  obtain ⟨c, hndvd, hcong⟩ := nonWieferich_lte_zmod hp hp_odd hnw k hk
  have h1 : g ^ p ^ (k - 1) = 1 := by
    have hpow : g ^ p ^ (k - 1) = (g ^ p ^ (k - 2)) ^ p := by
      calc g ^ p ^ (k - 1) = g ^ (p ^ (k - 2) * p) := by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
        _ = (g ^ p ^ (k - 2)) ^ p := pow_mul g _ _
    have hx : g ^ p ^ (k - 2) = 1 + (c : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1) := by
      have hz := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcong
      push_cast at hz; simpa [g, ← pow_mul] using hz
    rw [hpow, hx]
    have hp0 : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    rw [add_comm 1, add_pow, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      by_cases hi1 : i = 1
      · subst hi1
        rw [pow_one, one_pow, mul_one, Nat.choose_one_right, mul_assoc, ← pow_succ,
            show k - 1 + 1 = k by omega, hp0, mul_zero]
      · have he : k ≤ (k - 1) * i :=
          calc k ≤ (k - 1) * 2 := by omega
            _ ≤ (k - 1) * i := Nat.mul_le_mul_left _ (by omega)
        have h0 : (p : ZMod (p ^ k)) ^ ((k - 1) * i) = 0 := by
          rw [show (k - 1) * i = k + ((k - 1) * i - k) by omega, pow_add, hp0, zero_mul]
        rw [mul_pow, ← pow_mul, h0, mul_zero, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by have := hp.two_le; omega)) h
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases hr : r = k - 1
  · rw [hr_eq, hr]
  · exfalso
    have hpow_le : orderOf g ∣ p ^ (k - 2) := by rw [hr_eq]; exact Nat.pow_dvd_pow p (by omega)
    have hx1 : g ^ p ^ (k - 2) = 1 := by
      rcases hpow_le with ⟨m, hm⟩; rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hz : ((1 + (c : ℤ) * (p : ℤ) ^ (k - 1) : ℤ) : ZMod (p ^ k)) = 1 := by
      rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcong]
      push_cast; simpa [g, ← pow_mul] using hx1
    have hd_cp : ((p ^ k : ℕ) : ℤ) ∣ ((c : ℤ) * (p : ℤ) ^ (k - 1)) := by
      have h0 : (((c : ℤ) * (p : ℤ) ^ (k - 1) : ℤ) : ZMod (p ^ k)) = 0 := by
        rw [Int.cast_add, Int.cast_one] at hz; linear_combination hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rcases hd_cp with ⟨q, hq⟩
    have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ (k - 1) * (p : ℤ) := by
      rw [show ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k by push_cast; rfl, ← pow_succ,
          show k - 1 + 1 = k by omega]
    rw [hpk] at hq
    have hne : (p : ℤ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    exact hndvd (Int.natCast_dvd_natCast.mp (⟨q, mul_left_cancel₀ hne (by linarith)⟩ : (p : ℤ) ∣ (c : ℤ)))

/-- **Exact `mod p^2` destination invariance (`B ≥ 3`):**
`(p * mul2PowP p (B - 1) j u' + 1) % p^B % p^2 = (1 + p * 2^j) % p^2`,
and `(u + t * p^(B - 1)) % p^2 = u % p^2`. -/
theorem entryBand_dst_mod_p2_depends_only_on_j {p B j u u' t : ℕ}
    (hB : 3 ≤ B) (hu' : u' ∈ entryBand p 1 (B - 1)) :
    (p * mul2PowP p (B - 1) j u' + 1) % p ^ B % p ^ 2 = (1 + p * 2 ^ j) % p ^ 2 ∧
    (u + t * p ^ (B - 1)) % p ^ 2 = u % p ^ 2 := by
  have hd2B : p ^ 2 ∣ p ^ B := Nat.pow_dvd_pow p (by omega)
  have hd2B1 : p ^ 2 ∣ p ^ (B - 1) := Nat.pow_dvd_pow p (by omega)
  have hd1B1 : p ∣ p ^ (B - 1) := dvd_pow_self p (by omega)
  have hu'_mod : (u' : ℤ) ≡ 1 [ZMOD (p : ℤ)] := (Finset.mem_filter.mp hu').2
  have hm_mod : (mul2PowP p (B - 1) j u' : ℤ) ≡ (2 : ℤ) ^ j [ZMOD (p : ℤ)] := by
    have h1 : (mul2PowP p (B - 1) j u' : ℤ) ≡ (2 : ℤ) ^ j * (u' : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast (Nat.mod_modEq (2 ^ j * u') (p ^ (B - 1))).of_dvd hd1B1
    exact h1.trans (by simpa using hu'_mod.mul_left ((2 : ℤ) ^ j))
  have hdst_z : ((p * mul2PowP p (B - 1) j u' + 1 : ℕ) : ℤ) ≡
      ((1 + p * 2 ^ j : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    rcases Int.modEq_iff_dvd.mp hm_mod with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨q, by
      push_cast; rw [show (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) by ring]
      linear_combination (p : ℤ) * hq⟩
  refine ⟨by rw [Nat.mod_mod_of_dvd _ hd2B]; exact_mod_cast hdst_z, ?_⟩
  rcases hd2B1 with ⟨q, hq⟩
  rw [hq, show t * (p ^ 2 * q) = p ^ 2 * (t * q) by ring, Nat.add_mul_mod_self_left]

/-! ## 2. `L_unif^T 1 = 1` & Universal `B ≥ 3` Policy-Independent `mod p^2` Row Sums -/

/-- Exact discrete-log kernel entry `L_geo(k_i, dst_k, j)` at level `B ≥ 3`. -/
def entryGeoWeight (p d n_l : ℕ) (w_e : ℝ) (k_i dst_k j : ℕ) : ℝ :=
  (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * n_l))⁻¹ *
    w_e ^ (d * ((dst_k + n_l - k_i % n_l) % n_l) + (d - 1 - j))

/-- **Exact Uniform Haar Left Eigenvector (`L_unif^T 1 = 1`).** -/
theorem entryBand_liftAvg_col_stochastic {p d n_l dst_k : ℕ} {w_e : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hnl : 0 < n_l) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    ((p : ℝ)⁻¹) * ∑ k_i ∈ Finset.range n_l, ∑ j ∈ Finset.range d,
      entryGeoWeight p d n_l w_e k_i dst_k j = 1 := by
  have hinv : ∀ a : ℕ, a < n_l →
      (dst_k + n_l - ((dst_k + n_l - a % n_l) % n_l) % n_l) % n_l = a := fun a ha => by
    have : NeZero n_l := ⟨hnl.ne'⟩
    have hc : ∀ x : ℕ, (((dst_k + n_l - x % n_l) % n_l : ℕ) : ZMod n_l) =
        (dst_k : ZMod n_l) - (x : ZMod n_l) := fun x => by
      rw [ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt x hnl; omega)]
      push_cast; rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
    have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      rw [hc, hc]; ring : (((dst_k + n_l - ((dst_k + n_l - a % n_l) % n_l) % n_l) % n_l : ℕ) : ZMod n_l) = (a : ZMod n_l))
    change _ % n_l = a % n_l at hnat
    rw [Nat.mod_mod, Nat.mod_eq_of_lt ha] at hnat
    rwa [Nat.mod_eq_of_lt ha]
  have hbij : ∑ k_i ∈ Finset.range n_l, ∑ j ∈ Finset.range d,
      w_e ^ (d * ((dst_k + n_l - k_i % n_l) % n_l) + (d - 1 - j)) =
      ∑ r ∈ Finset.range n_l, ∑ j ∈ Finset.range d, w_e ^ (d * r + j) := by
    have hrot : ∑ k_i ∈ Finset.range n_l, (fun r => ∑ j ∈ Finset.range d,
          w_e ^ (d * r + (d - 1 - j))) ((dst_k + n_l - k_i % n_l) % n_l) =
        ∑ r ∈ Finset.range n_l, ∑ j ∈ Finset.range d, w_e ^ (d * r + (d - 1 - j)) :=
      Finset.sum_nbij' (fun k_i => (dst_k + n_l - k_i % n_l) % n_l) (fun r => (dst_k + n_l - r % n_l) % n_l)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hnl)) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hnl))
        (fun k_i hk => hinv k_i (Finset.mem_range.mp hk)) (fun r hr => hinv r (Finset.mem_range.mp hr)) (fun _ _ => rfl)
    rw [hrot]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_nbij' (fun j => d - 1 - j) (fun j => d - 1 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj => by have := Finset.mem_range.mp hj; omega)
      (fun j hj => by have := Finset.mem_range.mp hj; omega) (fun _ _ => rfl)
  have hgeom_sum : ∑ r ∈ Finset.range n_l, ∑ j ∈ Finset.range d, w_e ^ (d * r + j) =
      (1 - w_e ^ (d * n_l)) / (1 - w_e) := by
    have hsplit : ∀ r : ℕ, ∑ j ∈ Finset.range d, w_e ^ (d * r + j) =
        (w_e ^ d) ^ r * ∑ j ∈ Finset.range d, w_e ^ j := fun r => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_mul]
    simp_rw [hsplit, ← Finset.sum_mul]
    rw [geom_sum_eq (pow_lt_one₀ hw0.le hw1 hd.ne').ne, geom_sum_eq hw1.ne, ← pow_mul]
    have h1 : w_e - 1 ≠ 0 := by linarith
    have h2 : w_e ^ d - 1 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hw0.le hw1 hd.ne').ne
    field_simp [h1, h2]; ring
  unfold entryGeoWeight
  simp_rw [← Finset.mul_sum]
  rw [hbij, hgeom_sum]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1w : 1 - w_e ≠ 0 := (sub_pos.mpr hw1).ne'
  have h1wn : 1 - w_e ^ (d * n_l) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hnl).ne')).ne'
  field_simp [hp_ne, h1w, h1wn]

/-- Exact bijective `dlog` index `m` of `1 + c * p mod p^2` over `1 ≤ c < p`. -/
lemma dlog_mod_p2_bij {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    ∀ c : ℕ, 1 ≤ c → c < p →
      ∃! m : Fin p, m.val ≠ 0 ∧ (2 ^ ((p - 1) * m.val)) % (p ^ 2) = 1 + c * p := by
  set d := p - 1
  set g : ZMod (p ^ 2) := (2 : ZMod (p ^ 2)) ^ d
  have hord : orderOf g = p := by
    simpa [g, d] using orderOf_two_pow_pred_mod_pow (k := 2) hp hp_odd hnw (by decide)
  have hsub_inj : Function.Injective (fun m : Fin p => (g ^ m.val).val) := fun m₁ m₂ h => by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hz : g ^ m₁.val = g ^ m₂.val := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) h
      simpa [ZMod.natCast_zmod_val] using this
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hord]; exact m₁.isLt) (by rw [hord]; exact m₂.isLt) hz)
  have hmem_eb : ∀ m : Fin p, (g ^ m.val).val ∈ entryBand p 1 2 := fun m => by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hgm_p : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (g ^ m.val) = 1 := by
      simp only [g, map_pow, map_ofNat]
      have : (2 : ZMod p) ^ d = 1 := by simpa [d, hprim] using pow_orderOf_eq_one (2 : ZMod p)
      rw [this, one_pow]
    have hmod_p : ((g ^ m.val).val : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp <| by
        push_cast
        have := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
          (ZMod.natCast_zmod_val (g ^ m.val))
        rw [hgm_p] at this; simpa using this
    have hne : (g ^ m.val).val % p ≠ 0 := fun h0 => by
      have hdv : (p : ℤ) ∣ ((g ^ m.val).val : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
      rcases Int.modEq_iff_dvd.mp hmod_p with ⟨q, hq⟩; rcases hdv with ⟨t, ht⟩
      have : p ≤ 1 := Nat.le_of_dvd (by decide)
        (Int.natCast_dvd_natCast.mp (⟨t + q, by push_cast; linarith⟩ : (p : ℤ) ∣ (1 : ℕ)))
      have := hp.two_le; omega
    exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨ZMod.val_lt _, hne⟩, hmod_p⟩
  have hcard : (entryBand p 1 2).card = p := by
    simpa using entryBand_card_eq_pow (p := p) (B := 2) (c := 1) hp hp_odd
      (fun hd => by
        have := Nat.le_of_dvd (by decide) (by exact_mod_cast hd : p ∣ 1)
        have := hp.two_le; omega)
      (by decide) hprim
  have hsurj : (Finset.univ.image fun m : Fin p => (g ^ m.val).val) = entryBand p 1 2 :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hmem_eb m)
      (by rw [Finset.card_image_of_injective _ hsub_inj, Finset.card_univ, Fintype.card_fin, hcard])
  have hval_eq : ∀ m : Fin p, (g ^ m.val).val = 2 ^ (d * m.val) % p ^ 2 := fun m => by
    have : g ^ m.val = ((2 ^ (d * m.val) : ℕ) : ZMod (p ^ 2)) := by
      simp only [g, ← pow_mul]; push_cast; rfl
    rw [this, ZMod.val_natCast]
  intro c hc1 hcp
  have htarget_mem : 1 + c * p ∈ entryBand p 1 2 :=
    Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
      ⟨by nlinarith [hp.two_le], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.one_lt]; norm_num⟩,
      Int.modEq_iff_dvd.mpr ⟨-(c : ℤ), by push_cast; ring⟩⟩
  rw [← hsurj] at htarget_mem
  rcases Finset.mem_image.mp htarget_mem with ⟨m, _, hm⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith [hp.two_le]⟩
  refine ⟨m, ⟨fun h0 => by
    rw [h0, pow_zero, ZMod.val_one] at hm; nlinarith [hm],
    by rwa [← hval_eq m]⟩, fun m' ⟨_, hm'⟩ => hsub_inj (by dsimp only; rw [hm, hval_eq m', hm'])⟩

/-- Helper: `2^(d * m) % p^2 % p = 1` whenever `orderOf (2 : ZMod p) = d`. -/
private lemma two_pow_dm_mod_p2_mod_p {p d m : ℕ} (hp : p.Prime)
    (hprim : orderOf (2 : ZMod p) = d) :
    (2 ^ (d * m)) % (p ^ 2) % p = 1 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0))]
  have h2d : (2 : ZMod p) ^ d = 1 := by rw [← hprim]; exact pow_orderOf_eq_one _
  have hz : ((2 ^ (d * m) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; rw [pow_mul, h2d, one_pow]
  have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  change _ % p = 1 % p at hnat; rwa [Nat.mod_eq_of_lt hp.one_lt] at hnat

/-- Exact sum of `modP2RowSumA p w_e m` over `m : Fin p` equals `p * (1 - w_e^(p - 1))`. -/
lemma sum_modP2RowSumA {p : ℕ} {w_e : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    ∑ m : Fin p, modP2RowSumA p w_e m = (p : ℝ) * (1 - w_e ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set d := p - 1
  have hdp : 0 < d := by have := hp.two_le; omega
  have hc_bij : ∀ j : Fin d, ∃! m : Fin p, m.val ≠ 0 ∧
      (2 ^ (d * m.val)) % (p ^ 2) / p = (2 ^ j.val) % p := fun j => by
    have hlt : (2 ^ j.val) % p < p := Nat.mod_lt _ hp.pos
    have hpos : 1 ≤ (2 ^ j.val) % p := by
      have hne0 : (2 ^ j.val) % p ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
        have := hp.two_le; omega
      omega
    obtain ⟨m, ⟨hm0, hmeq⟩, huniq⟩ := dlog_mod_p2_bij hp hp_odd hprim hnw _ hpos hlt
    refine ⟨m, ⟨hm0, by rw [hmeq, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hp.one_lt, zero_add]⟩,
      fun m' ⟨hm0', hm'⟩ => huniq m' ⟨hm0', by
        have hdiv := Nat.div_add_mod ((2 ^ (d * m'.val)) % (p ^ 2)) p
        rw [hm', two_pow_dm_mod_p2_mod_p hp hprim] at hdiv; linarith⟩⟩
  have h2_inj : ∀ j₁ j₂ : Fin d, (2 ^ j₁.val) % p = (2 ^ j₂.val) % p → j₁ = j₂ := fun j₁ j₂ h => by
    have hz : (2 : ZMod p) ^ j₁.val = (2 : ZMod p) ^ j₂.val := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h; push_cast at this; exact this
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hprim]; exact j₁.isLt) (by rw [hprim]; exact j₂.isLt) hz)
  have hterm : ∀ j : Fin d, modP2RowSumA p w_e (hc_bij j).choose =
      (p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - j.val) := fun j => by
    set m := (hc_bij j).choose
    have hmc : (2 ^ (d * m.val)) % (p ^ 2) / p = (2 ^ j.val) % p := (hc_bij j).choose_spec.1.2
    have hpos : (2 ^ j.val) % p ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
      have := hp.two_le; omega
    have hex : ∃ j' : Fin d, (2 ^ j'.val) % p = (2 ^ (d * m.val)) % (p ^ 2) / p := ⟨j, hmc.symm⟩
    have hch : hex.choose = j := h2_inj _ _ (hex.choose_spec.trans hmc)
    unfold modP2RowSumA; dsimp only
    rw [ite_eq_right (by rw [hmc]; exact hpos), dite_eq_left hex, hch]
  have hzero : modP2RowSumA p w_e ⟨0, hp.pos⟩ = 0 := by
    unfold modP2RowSumA; dsimp only
    rw [mul_zero, pow_zero, Nat.mod_eq_of_lt (by nlinarith [hp.two_le]),
        Nat.div_eq_of_lt hp.one_lt, ite_eq_left rfl]
  have hsum_eq : ∑ m : Fin p, modP2RowSumA p w_e m = ∑ j : Fin d, (p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - j.val) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun m : Fin p => modP2RowSumA p w_e m) (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p))
    rw [hzero, zero_add] at hsplit; rw [← hsplit]
    refine (Finset.sum_nbij (fun j : Fin d => (hc_bij j).choose) ?_ ?_ ?_ ?_).symm
    · intro j _; exact Finset.mem_erase.mpr ⟨fun heq => (hc_bij j).choose_spec.1.1 (by rw [heq]), Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq
      have h1 := (hc_bij j₁).choose_spec.1.2; have h2 := (hc_bij j₂).choose_spec.1.2
      rw [heq] at h1; exact h2_inj j₁ j₂ (h1.symm.trans h2)
    · intro m hm
      have hm0 : m.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hm).1 (Fin.ext h0)
      set cm := (2 ^ (d * m.val)) % (p ^ 2) / p
      have hcm_lt : cm < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using Nat.mod_lt (2 ^ (d * m.val)) (pow_pos hp.pos 2))
      have hcm_ne : cm ≠ 0 := fun h0 => by
        have hdiv := Nat.div_add_mod ((2 ^ (d * m.val)) % (p ^ 2)) p
        rw [show (2 ^ (d * m.val)) % (p ^ 2) / p = 0 from h0, two_pow_dm_mod_p2_mod_p hp hprim] at hdiv
        have heq1 : (2 ^ (d * m.val)) % (p ^ 2) = 1 := by linarith
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
        have hord : orderOf ((2 : ZMod (p ^ 2)) ^ d) = p := by simpa [d] using orderOf_two_pow_pred_mod_pow (k := 2) hp hp_odd hnw (by decide)
        have hgp : ((2 : ZMod (p ^ 2)) ^ d) ^ m.val = 1 := by
          rw [← pow_mul]
          have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show 2 ^ (d * m.val) ≡ 1 [MOD p ^ 2] by
            change _ % p ^ 2 = 1 % p ^ 2; rw [heq1, Nat.mod_eq_of_lt (by nlinarith [hp.two_le])])
          push_cast at hz; exact hz
        have hle := Nat.le_of_dvd (by omega : 0 < m.val) (hord ▸ orderOf_dvd_of_pow_eq_one hgp); omega
      have hsub_s : (Finset.univ.image fun j : Fin d => (2 ^ j.val) % p) ⊆ (Finset.range p).erase 0 := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h0 => by
          have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
          have := hp.two_le; omega, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
      have heq_s := Finset.eq_of_subset_of_card_le hsub_s
        (by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range,
                Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fin])
      have hmem_c : cm ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨hcm_ne, Finset.mem_range.mpr hcm_lt⟩
      rw [← heq_s] at hmem_c; rcases Finset.mem_image.mp hmem_c with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_univ j, ((hc_bij j).choose_spec.2 m ⟨hm0, hj.symm⟩).symm⟩
    · intro j _; exact (hterm j).symm
  rw [hsum_eq, ← Finset.mul_sum]
  have hflip : ∑ j : Fin d, w_e ^ (d - 1 - j.val) = ∑ j ∈ Finset.range d, w_e ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => w_e ^ (d - 1 - j))]
    exact Finset.sum_nbij' (fun j => d - 1 - j) (fun j => d - 1 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj => by have := Finset.mem_range.mp hj; omega)
      (fun j hj => by have := Finset.mem_range.mp hj; omega) (fun _ _ => rfl)
  rw [hflip]
  by_cases hw : w_e = 1
  · subst hw; simp [d]
  · rw [geom_sum_eq hw]; have h1w : w_e - 1 ≠ 0 := sub_ne_zero.mpr hw; field_simp [h1w]; ring

/-- **Universal Mean Row Sum = 1:** `(1 / p) * ∑ k : Fin p, modP2RowSum p w_e k = 1`. -/
theorem entryBand_rowSum_mean_eq_one {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    (p : ℝ)⁻¹ * ∑ k : Fin p, modP2RowSum p w_e k = 1 := by
  set d := p - 1
  have hdp : 0 < d := by have := hp.two_le; omega
  have hdn : 0 < d * p := Nat.mul_pos hdp hp.pos
  have hswap : ∑ k : Fin p, modP2RowSum p w_e k =
      (1 - w_e ^ (d * p))⁻¹ * (∑ s : Fin p, w_e ^ (d * s.val)) * ∑ m : Fin p, modP2RowSumA p w_e m := by
    unfold modP2RowSum; simp only [d, ← Finset.mul_sum]; rw [Finset.sum_comm, mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_nbij' (fun k : Fin p => (⟨(k.val + 1 + s.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (fun m : Fin p => (⟨(m.val + p - 1 - s.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (by dsimp only; simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using mod_p_sub_add_cancel_right hp.pos k.isLt s.isLt))
      (fun m _ => Fin.ext (by dsimp only; simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using mod_p_add_sub_cancel_right hp.pos m.isLt s.isLt))
      (fun _ _ => rfl)
  rw [hswap, sum_modP2RowSumA hp hp_odd hprim hnw]
  have hgs : ∑ s : Fin p, w_e ^ (d * s.val) = (1 - w_e ^ (d * p)) / (1 - w_e ^ d) := by
    have hrew : ∀ s : Fin p, w_e ^ (d * s.val) = (w_e ^ d) ^ s.val := fun s => pow_mul w_e d s.val
    simp_rw [hrew]; rw [Fin.sum_univ_eq_sum_range (fun s => (w_e ^ d) ^ s), geom_sum_eq (pow_lt_one₀ hw0.le hw1 hdp.ne').ne, ← pow_mul]
    have h1 : w_e ^ d - 1 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hw0.le hw1 hdp.ne').ne
    have h2 : 1 - w_e ^ d ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 hdp.ne')).ne'
    field_simp [h1, h2]; ring
  rw [hgs]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1wd : 1 - w_e ^ d ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 hdp.ne')).ne'
  have h1wdp : 1 - w_e ^ (d * p) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 hdn.ne')).ne'
  change (p : ℝ)⁻¹ * ((1 - w_e ^ (d * p))⁻¹ * ((1 - w_e ^ (d * p)) / (1 - w_e ^ d)) * ((p : ℝ) * (1 - w_e ^ d))) = 1
  field_simp [hp_ne, h1wd, h1wdp]

/-- **Universal `B ≥ 3` Policy-Independent `mod p^2` Row-Sum Identity.**
For every `p ≥ 2`, `B ≥ 3`, `k_i`, and `0 < w_e < 1`, summing over all `p^(B - 2)` lifts `q` and
all `m : Fin p` collapses to `modP2RowSum p w_e (k_i % p)` independently of `k_i / p`. -/
theorem entryBand_rowSum_policy_indep_mod_p2 {p B k_i : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    let d := p - 1
    let n_e := p ^ (B - 2)
    let n_l := p ^ (B - 1)
    ∑ m : Fin p, ∑ q ∈ Finset.range n_e,
      (1 - w_e ^ (d * n_l))⁻¹ *
        w_e ^ (d * (((m.val + p - 1 - k_i % p) % p) + p * q)) * modP2RowSumA p w_e m =
      modP2RowSum p w_e ⟨k_i % p, Nat.mod_lt _ hp.pos⟩ := by
  intro d n_e n_l
  have hdp : 0 < d := by have := hp.two_le; omega
  have hnl_eq : p * n_e = n_l := by
    simp only [n_e, n_l]
    conv_rhs => rw [show B - 1 = (B - 2) + 1 by omega, pow_succ, mul_comm]
  have h1wdp : 1 - w_e ^ (d * p) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hdp hp.pos).ne')).ne'
  have h1wnl : 1 - w_e ^ (d * n_l) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hdp (pow_pos hp.pos _)).ne')).ne'
  have hq_sum : ∑ q ∈ Finset.range n_e, w_e ^ (d * p * q) = (1 - w_e ^ (d * n_l)) / (1 - w_e ^ (d * p)) := by
    have hrew : ∀ q : ℕ, w_e ^ (d * p * q) = (w_e ^ (d * p)) ^ q := fun q => pow_mul w_e (d * p) q
    simp_rw [hrew]
    rw [geom_sum_eq (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hdp hp.pos).ne').ne, ← pow_mul,
        show d * p * n_e = d * n_l by rw [mul_assoc, hnl_eq]]
    have h1 : w_e ^ (d * p) - 1 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hdp hp.pos).ne').ne
    field_simp [h1]; ring
  have hinner : ∀ m : Fin p,
      ∑ q ∈ Finset.range n_e, (1 - w_e ^ (d * n_l))⁻¹ *
          w_e ^ (d * (((m.val + p - 1 - k_i % p) % p) + p * q)) * modP2RowSumA p w_e m =
        (1 - w_e ^ (d * p))⁻¹ *
          w_e ^ (d * ((m.val + p - 1 - k_i % p) % p)) * modP2RowSumA p w_e m := fun m => by
    have hr : ∀ q ∈ Finset.range n_e,
        (1 - w_e ^ (d * n_l))⁻¹ *
          w_e ^ (d * (((m.val + p - 1 - k_i % p) % p) + p * q)) * modP2RowSumA p w_e m =
        ((1 - w_e ^ (d * n_l))⁻¹ * w_e ^ (d * ((m.val + p - 1 - k_i % p) % p)) *
          modP2RowSumA p w_e m) * w_e ^ (d * p * q) := fun q _ => by
      rw [show d * (((m.val + p - 1 - k_i % p) % p) + p * q) =
          d * ((m.val + p - 1 - k_i % p) % p) + d * p * q by ring, pow_add]; ring
    rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, hq_sum]
    field_simp [h1wdp, h1wnl]
  simp_rw [hinner]; unfold modP2RowSum; rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun m : Fin p => (⟨(m.val + p - 1 - k_i % p) % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
    (fun s : Fin p => (⟨(k_i % p + 1 + s.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun m _ => Fin.ext (mod_p_add_sub_cancel_right hp.pos m.isLt (Nat.mod_lt _ hp.pos)))
    (fun s _ => Fin.ext (mod_p_sub_add_cancel_right hp.pos s.isLt (Nat.mod_lt _ hp.pos)))
    (fun m _ => by
      have hm_eq := mod_p_add_sub_cancel_right hp.pos m.isLt (Nat.mod_lt k_i hp.pos)
      simp only [d, hm_eq, mul_assoc])

/-! ## 3. Exact Rational Evaluations: `(3, 1/2)`, `(3, 1/4)`, `(5, 1/2)` -/

private lemma eval_modP2RowSumA {p : ℕ} {w_e val : ℝ} (m : Fin p) (c : ℕ) (j₀ : Fin (p - 1))
    (hcm : (2 ^ ((p - 1) * m.val)) % (p ^ 2) / p = c) (hne : c ≠ 0)
    (hje : (2 ^ j₀.val) % p = c)
    (hinj : ∀ j : Fin (p - 1), (2 ^ j.val) % p = c → j = j₀)
    (hval : (p : ℝ) * (1 - w_e) * w_e ^ (p - 1 - 1 - j₀.val) = val) :
    modP2RowSumA p w_e m = val := by
  have hex : ∃ j : Fin (p - 1), (2 ^ j.val) % p = c := ⟨j₀, hje⟩
  have hch : hex.choose = j₀ := hinj hex.choose hex.choose_spec
  unfold modP2RowSumA; dsimp only
  rw [hcm, ite_eq_right hne, dite_eq_left hex, hch, hval]

theorem entryBand_rowSum_p3_alpha1_exact :
    modP2RowSum 3 (1 / 2) 0 = 8 / 7 ∧ modP2RowSum 3 (1 / 2) 1 = 11 / 7 ∧ modP2RowSum 3 (1 / 2) 2 = 2 / 7 := by
  have ha : ∀ m : Fin 3, modP2RowSumA 3 (1 / 2) m = ![0, 3 / 4, 3 / 2] m := fun m => by
    fin_cases m
    · norm_num [modP2RowSumA]
    · exact eval_modP2RowSumA 1 1 0 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · exact eval_modP2RowSumA 2 2 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> (unfold modP2RowSum; dsimp only; rw [Fin.sum_univ_three]; simp only [ha]; norm_num)

theorem entryBand_rowSum_p3_alpha2_exact :
    modP2RowSum 3 (1 / 4) 0 = 64 / 91 ∧ modP2RowSum 3 (1 / 4) 1 = 205 / 91 ∧ modP2RowSum 3 (1 / 4) 2 = 4 / 91 := by
  have ha : ∀ m : Fin 3, modP2RowSumA 3 (1 / 4) m = ![0, 9 / 16, 9 / 4] m := fun m => by
    fin_cases m
    · norm_num [modP2RowSumA]
    · exact eval_modP2RowSumA 1 1 0 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · exact eval_modP2RowSumA 2 2 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> (unfold modP2RowSum; dsimp only; rw [Fin.sum_univ_three]; simp only [ha]; norm_num)

theorem entryBand_rowSum_p5_alpha1_exact :
    modP2RowSum 5 (1 / 2) 0 = 35296 / 13981 ∧ modP2RowSum 5 (1 / 2) 2 = 18031 / 13981 ∧
    modP2RowSum 5 (1 / 2) 4 = 2206 / 13981 ∧ modP2RowSum 5 (1 / 2) 1 = 5496 / 13981 ∧
    modP2RowSum 5 (1 / 2) 3 = 8876 / 13981 := by
  have ha : ∀ m : Fin 5, modP2RowSumA 5 (1 / 2) m = ![0, 5 / 2, 5 / 16, 5 / 4, 5 / 8] m := fun m => by
    fin_cases m
    · norm_num [modP2RowSumA]
    · exact eval_modP2RowSumA 1 3 3 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · exact eval_modP2RowSumA 2 1 0 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · exact eval_modP2RowSumA 3 4 2 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · exact eval_modP2RowSumA 4 2 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold modP2RowSum; dsimp only; rw [Fin.sum_univ_five]; simp only [ha]; norm_num)

/-! ## 4. Doob Row-Sum Ceiling & Uniform-Doob KL Bound -/

/-- **Doob `mod p^2` Log-Row-Sum Ceiling.** -/
theorem entryBand_doob_log_rho_le_mod_p2_avg {n p : ℕ}
    {L : Fin n → Fin n → ℝ} {ρ_B w_e : ℝ} {v ν : Fin n → ℝ} (cls : Fin n → Fin p)
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ_B) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ_B * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ_B * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1)
    (hrow_eq : ∀ i : Fin n, ∑ j : Fin n, L i j = modP2RowSum p w_e (cls i)) :
    Real.log ρ_B ≤
      ∑ r : Fin p,
        (∑ i : Fin n, if cls i = r then biorthProb v ν i else 0) *
          Real.log (modP2RowSum p w_e r) := by
  have hle := doob_log_rho_le_expected_log_rowsum hL hρ hv hν hRv hLν hNorm
  have heq : ∑ i : Fin n, biorthProb v ν i * Real.log (∑ j : Fin n, L i j) =
      ∑ r : Fin p,
        (∑ i : Fin n, if cls i = r then biorthProb v ν i else 0) *
          Real.log (modP2RowSum p w_e r) := by
    simp_rw [hrow_eq, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by simp
  rwa [heq] at hle

/-- **Uniform-Doob KL Upper Bound:** `edgeKL pi_Doob P_Doob P_unif_Doob ≤ log p - log ρ_B`. -/
theorem entryBand_kl_vs_unif_doob_le {n p : ℕ}
    {L_σ L_unif : Fin n → Fin n → ℝ} {ρ_B : ℝ} {v ν v_unif : Fin n → ℝ}
    (hLσ : ∀ i j, 0 < L_σ i j) (hLunif : ∀ i j, 0 < L_unif i j)
    (hρ : 0 < ρ_B) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i) (hvunif : ∀ i, 0 < v_unif i)
    (hRv : ∀ i, ∑ j : Fin n, L_σ i j * v j = ρ_B * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L_σ i j = ρ_B * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1)
    (hdom : ∀ i j, L_σ i j ≤ (p : ℝ) * L_unif i j) :
    edgeKL (biorthProb v ν) (doobKernel L_σ ρ_B v) (doobKernel L_unif 1 v_unif) ≤
      Real.log (p : ℝ) - Real.log ρ_B :=
  doob_edgeKL_le_of_pointwise_dom hLσ hLunif hρ hv hν hvunif hRv hLν hNorm hdom

/-! ## 5. Principal Bundled Theorem (`SB #698`) -/

/-- **Principal Declaration (`SB #698`, `collatz_conjecture_closed = false`).** -/
theorem krasikov_doob_dv_ks_and_mod_p2_rowsum_core :
    (∀ {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ},
      (∀ i j, 0 < L i j) → 0 < ρ → (∀ i, 0 < v i) → (∀ i, 0 < ν i) →
      (∀ i, ∑ j : Fin n, L i j * v j = ρ * v i) →
      (∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j) →
      (∑ i : Fin n, ν i * v i = 1) →
      Real.log ρ =
        ksEntropy (biorthProb v ν) (doobKernel L ρ v) +
          ∑ i : Fin n, ∑ j : Fin n,
            edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j) ∧
      Real.log ρ ≤ ∑ i : Fin n, biorthProb v ν i * Real.log (∑ j : Fin n, L i j) ∧
      entropyProd (biorthProb v ν) (doobKernel L ρ v) =
        ∑ i : Fin n, ∑ j : Fin n,
          edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j / L j i) ∧
      0 ≤ entropyProd (biorthProb v ν) (doobKernel L ρ v)) ∧
    (∀ {p d n_l dst_k : ℕ} {w_e : ℝ}, 0 < p → 0 < d → 0 < n_l → 0 < w_e → w_e < 1 →
      ((p : ℝ)⁻¹) * ∑ k_i ∈ Finset.range n_l, ∑ j ∈ Finset.range d,
        entryGeoWeight p d n_l w_e k_i dst_k j = 1) ∧
    (∀ {p B k_i : ℕ} {w_e : ℝ} (hp : p.Prime), p % 2 = 1 → 3 ≤ B →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 0 < w_e → w_e < 1 →
      (∑ m : Fin p, ∑ q ∈ Finset.range (p ^ (B - 2)),
        (1 - w_e ^ ((p - 1) * p ^ (B - 1)))⁻¹ *
          w_e ^ ((p - 1) * (((m.val + p - 1 - k_i % p) % p) + p * q)) * modP2RowSumA p w_e m =
        modP2RowSum p w_e ⟨k_i % p, Nat.mod_lt _ hp.pos⟩) ∧
      (p : ℝ)⁻¹ * ∑ k : Fin p, modP2RowSum p w_e k = 1) ∧
    (modP2RowSum 3 (1 / 2) 0 = 8 / 7 ∧ modP2RowSum 3 (1 / 2) 1 = 11 / 7 ∧
      modP2RowSum 3 (1 / 2) 2 = 2 / 7 ∧
      modP2RowSum 3 (1 / 4) 0 = 64 / 91 ∧ modP2RowSum 3 (1 / 4) 1 = 205 / 91 ∧
      modP2RowSum 3 (1 / 4) 2 = 4 / 91 ∧
      modP2RowSum 5 (1 / 2) 0 = 35296 / 13981 ∧ modP2RowSum 5 (1 / 2) 2 = 18031 / 13981 ∧
      modP2RowSum 5 (1 / 2) 4 = 2206 / 13981 ∧ modP2RowSum 5 (1 / 2) 1 = 5496 / 13981 ∧
      modP2RowSum 5 (1 / 2) 3 = 8876 / 13981) ∧
    (entropyProd (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) =
      Real.log 3 / 3 ∧
      0 < entropyProd (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n L ρ v ν hL hρ hv hν hRv hLν hNorm
    have hep := doob_entropy_production_coboundary_free hL hρ hv hν hRv hLν
    exact ⟨doob_gibbs_ks_identity hL hρ hv hRv hLν hNorm,
      doob_log_rho_le_expected_log_rowsum hL hρ hv hν hRv hLν hNorm, hep.1, hep.2⟩
  · intro p d n_l dst_k w_e hp hd hnl hw0 hw1
    exact entryBand_liftAvg_col_stochastic hp hd hnl hw0 hw1
  · intro p B k_i w_e hp hp_odd hB hprim hnw hw0 hw1
    exact ⟨entryBand_rowSum_policy_indep_mod_p2 hp hB hw0 hw1,
      entryBand_rowSum_mean_eq_one hp hp_odd hprim hnw hw0 hw1⟩
  · have h31 := entryBand_rowSum_p3_alpha1_exact
    have h32 := entryBand_rowSum_p3_alpha2_exact
    have h51 := entryBand_rowSum_p5_alpha1_exact
    exact ⟨h31.1, h31.2.1, h31.2.2, h32.1, h32.2.1, h32.2.2,
      h51.1, h51.2.1, h51.2.2.1, h51.2.2.2.1, h51.2.2.2.2⟩
  · have hw := twisted_witness_doob_and_ep
    exact ⟨hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2⟩

end

end CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore

-- APAF Bioinformatics | KrasikovDoobDVKSAndModP2RowSumCore.lean | Approved | 2026-12-27
