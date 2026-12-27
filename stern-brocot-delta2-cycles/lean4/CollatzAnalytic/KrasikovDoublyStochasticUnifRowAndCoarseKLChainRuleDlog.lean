/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore

/-!
# General `mod p^k` Discrete-Log Coordinates & Lift Sums (`SB #699` Dlog Helper)

Modular discrete-log bijection and geometric lift-sum helpers supporting
`KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore` (`collatz_conjecture_closed = false`;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; reuses `SB #682` `entryBand`/`mul2PowP`/`entryBand_card_eq_pow`
and `SB #698` `orderOf_two_pow_pred_mod_pow`/`entryGeoWeight`/`modP2RowSum`/`modP2RowSumA`).
-/

namespace CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore

/-! ## 1. Canonical Generator Powers & Geometric Lift Collapse -/

/-- Canonical generator power `g^m mod p^k` where `g = 2^(p - 1)`. -/
def gPowMod (p k m : ℕ) : ℕ :=
  (2 ^ ((p - 1) * m)) % (p ^ k)

/-- Geometric series collapse across `p^e` lifts of a residue mod `p^s`. -/
lemma geom_mod_lift_sum {p d s e r₀ : ℕ} {w_e : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    ∑ q ∈ Finset.range (p ^ e),
      (1 - w_e ^ (d * p ^ (s + e)))⁻¹ * w_e ^ (d * (r₀ + p ^ s * q)) =
      (1 - w_e ^ (d * p ^ s))⁻¹ * w_e ^ (d * r₀) := by
  have hps : 0 < p ^ s := pow_pos hp s
  have h1s : 1 - w_e ^ (d * p ^ s) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hps).ne')).ne'
  have h1se : 1 - w_e ^ (d * p ^ (s + e)) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd (pow_pos hp (s + e))).ne')).ne'
  have hr : ∀ q ∈ Finset.range (p ^ e),
      (1 - w_e ^ (d * p ^ (s + e)))⁻¹ * w_e ^ (d * (r₀ + p ^ s * q)) =
      ((1 - w_e ^ (d * p ^ (s + e)))⁻¹ * w_e ^ (d * r₀)) * (w_e ^ (d * p ^ s)) ^ q := fun q _ => by
    rw [← pow_mul, show d * (r₀ + p ^ s * q) = d * r₀ + d * p ^ s * q by ring, pow_add]; ring
  rw [Finset.sum_congr rfl hr, ← Finset.mul_sum,
      geom_sum_eq (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hps).ne').ne, ← pow_mul,
      show d * p ^ s * p ^ e = d * p ^ (s + e) by rw [mul_assoc, ← pow_add]]
  have h1s' : w_e ^ (d * p ^ s) - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hps).ne').ne
  field_simp [h1s, h1s', h1se]; ring

/-- Modular subtraction congruence helper: `((a + N - b % N) % N : ZMod N) = a - b`. -/
lemma mod_sub_zmod_eq {N a b : ℕ} (hN : 0 < N) :
    (((a + N - b % N) % N : ℕ) : ZMod N) = (a : ZMod N) - (b : ZMod N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hle : b % N ≤ a + N := by have := Nat.mod_lt b hN; omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]; ring

/-- Quotient of `(1 + p * 2^j) % p^2` by `p` equals `2^j % p`. -/
lemma dst_mod_p2_div_p {p j : ℕ} (hp : p.Prime) :
    ((1 + p * 2 ^ j) % p ^ 2) / p = (2 ^ j) % p := by
  have hq : (1 + p * 2 ^ j) % p ^ 2 = 1 + p * ((2 ^ j) % p) := by
    have hdm := Nat.div_add_mod (2 ^ j) p
    rw [show 1 + p * 2 ^ j = (1 + p * (2 ^ j % p)) + p ^ 2 * (2 ^ j / p) by
      rw [pow_two]; nlinarith [hdm], Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt (2 ^ j) hp.pos; rw [pow_two]; nlinarith [hp.two_le])]
  rw [hq, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hp.one_lt, zero_add]

/-- Zero-shift cancellation helper: `(r + 1 + (p - 1 - r) % p) % p = 0` for `r < p`. -/
lemma mod_p_add_one_s_zero {p r : ℕ} (hp : p.Prime) (hr : r < p) :
    (r + 1 + (p - 1 - r) % p) % p = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : (((r + 1 + (p - 1 - r) % p) % p : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_mod,
        Nat.cast_sub (by omega : r ≤ p - 1), Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p),
        Nat.cast_one, Nat.cast_zero, ZMod.natCast_self]; ring
  have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  change _ % p = 0 % p at hn; simpa [Nat.mod_mod] using hn

/-- As `q` runs over `Fin (p^e)`, `((a + p^(s+e) - (r + p^s * q)) % p^(s+e)) / p^s` is injective
into `Fin (p^e)` with fixed remainder `(a + p^s - r % p^s) % p^s` mod `p^s`. -/
lemma mod_sub_lift_quot_bij {p s e a r : ℕ} (hp : 0 < p) :
    let ps := p ^ s
    let N := p ^ (s + e)
    let r₀ := (a + ps - r % ps) % ps
    (∀ q : ℕ, ((a + N - (r + ps * q) % N) % N) % ps = r₀) ∧
    (∀ q₁ ∈ Finset.range (p ^ e), ∀ q₂ ∈ Finset.range (p ^ e),
      ((a + N - (r + ps * q₁) % N) % N) / ps = ((a + N - (r + ps * q₂) % N) % N) / ps →
        q₁ = q₂) ∧
    (∀ q ∈ Finset.range (p ^ e), ((a + N - (r + ps * q) % N) % N) / ps ∈ Finset.range (p ^ e)) := by
  intro ps N r₀
  have hps : 0 < ps := pow_pos hp s
  have hN : 0 < N := pow_pos hp (s + e)
  have hdvd : ps ∣ N := Nat.pow_dvd_pow p (by omega)
  have hmod_eq : ∀ q : ℕ, ((a + N - (r + ps * q) % N) % N) % ps = r₀ := fun q => by
    have : NeZero ps := ⟨hps.ne'⟩
    have h1 : ((((a + N - (r + ps * q) % N) % N) % ps : ℕ) : ZMod ps) = (r₀ : ZMod ps) := by
      have hcast := congrArg (ZMod.castHom hdvd (ZMod ps))
        (mod_sub_zmod_eq (N := N) (a := a) (b := r + ps * q) hN)
      simp only [map_natCast, map_sub] at hcast
      rw [ZMod.natCast_mod, hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
          add_zero, show (r₀ : ZMod ps) = (a : ZMod ps) - (r : ZMod ps) from mod_sub_zmod_eq hps]
    have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    change _ % ps = r₀ % ps at hnat
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hps)] at hnat
  have hlt : ∀ q : ℕ, ((a + N - (r + ps * q) % N) % N) / ps < p ^ e := fun q =>
    (Nat.div_lt_iff_lt_mul hps).mpr (by
      have hmul : p ^ e * ps = N := by simp only [ps, N, ← pow_add, add_comm]
      rw [hmul]; exact Nat.mod_lt _ hN)
  have hinj : ∀ q₁ ∈ Finset.range (p ^ e), ∀ q₂ ∈ Finset.range (p ^ e),
      ((a + N - (r + ps * q₁) % N) % N) / ps = ((a + N - (r + ps * q₂) % N) % N) / ps →
        q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ hdiv => by
    have heq_sub : (a + N - (r + ps * q₁) % N) % N = (a + N - (r + ps * q₂) % N) % N := by
      have hd1 := Nat.div_add_mod ((a + N - (r + ps * q₁) % N) % N) ps
      have hd2 := Nat.div_add_mod ((a + N - (r + ps * q₂) % N) % N) ps
      rw [hdiv, hmod_eq q₁] at hd1; rw [hmod_eq q₂] at hd2; linarith
    have : NeZero N := ⟨hN.ne'⟩
    have hz : ((ps * q₁ : ℕ) : ZMod N) = ((ps * q₂ : ℕ) : ZMod N) := by
      have h1 := mod_sub_zmod_eq (N := N) (a := a) (b := r + ps * q₁) hN
      have h2 := mod_sub_zmod_eq (N := N) (a := a) (b := r + ps * q₂) hN
      rw [heq_sub] at h1; rw [h2] at h1
      push_cast at h1 ⊢
      have : (ps : ZMod N) * (q₁ : ZMod N) = (ps : ZMod N) * (q₂ : ZMod N) := by
        linear_combination h1
      exact this
    have hnat : (ps * q₁) % N = (ps * q₂) % N := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have hmul : ps * p ^ e = N := by simp only [ps, N, ← pow_add]
    rw [Nat.mod_eq_of_lt (by rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hq₁) hps),
        Nat.mod_eq_of_lt (by rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hq₂) hps)] at hnat
    exact Nat.eq_of_mul_eq_mul_left hps hnat
  exact ⟨hmod_eq, hinj, fun q _ => Finset.mem_range.mpr (hlt q)⟩

/-! ## 2. Discrete-Log Bijection & `mod p^2` Positivity -/

/-- Exact congruence reduction of generator powers (`2 ≤ k ≤ B`). -/
theorem gPowMod_mod_pk_iff {p k B m₁ m₂ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 2 ≤ k) (hkB : k ≤ B) :
    gPowMod p B m₁ % p ^ k = gPowMod p B m₂ % p ^ k ↔ m₁ % p ^ (k - 1) = m₂ % p ^ (k - 1) := by
  have hdvd : p ^ k ∣ p ^ B := Nat.pow_dvd_pow p hkB
  have hord : orderOf ((2 : ZMod (p ^ k)) ^ (p - 1)) = p ^ (k - 1) :=
    orderOf_two_pow_pred_mod_pow hp hp_odd hnw hk
  set g : ZMod (p ^ k) := (2 : ZMod (p ^ k)) ^ (p - 1)
  have hmod : ∀ m, gPowMod p B m % p ^ k = (2 ^ ((p - 1) * m)) % p ^ k := fun m =>
    Nat.mod_mod_of_dvd _ hdvd
  rw [hmod m₁, hmod m₂]
  change 2 ^ ((p - 1) * m₁) ≡ 2 ^ ((p - 1) * m₂) [MOD p ^ k] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff]
  have hcast : ∀ m, ((2 ^ ((p - 1) * m) : ℕ) : ZMod (p ^ k)) = g ^ m := fun m => by
    simp only [g, ← pow_mul]; push_cast; rfl
  rw [hcast m₁, hcast m₂]
  have hpow_mod : ∀ m, g ^ m = g ^ (m % p ^ (k - 1)) := fun m => by
    rw [← hord]; exact (pow_mod_orderOf g m).symm
  rw [hpow_mod m₁, hpow_mod m₂]
  constructor
  · intro heq
    exact pow_injOn_Iio_orderOf (by rw [hord]; exact Nat.mod_lt _ (pow_pos hp.pos _))
      (by rw [hord]; exact Nat.mod_lt _ (pow_pos hp.pos _)) heq
  · intro heq; rw [heq]

/-- General `mod p^k` discrete-log bijection onto `entryBand p 1 k` (`k ≥ 2`). -/
theorem dlog_mod_pk_bij {p k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (hk : 2 ≤ k) :
    (∀ m : Fin (p ^ (k - 1)), gPowMod p k m.val ∈ entryBand p 1 k) ∧
    (∀ m₁ m₂ : Fin (p ^ (k - 1)), gPowMod p k m₁.val = gPowMod p k m₂.val → m₁ = m₂) ∧
    (Finset.univ.image fun m : Fin (p ^ (k - 1)) => gPowMod p k m.val) = entryBand p 1 k := by
  have hmem : ∀ m : Fin (p ^ (k - 1)), gPowMod p k m.val ∈ entryBand p 1 k := fun m => by
    have : Fact p.Prime := ⟨hp⟩
    have h2d : (2 : ZMod p) ^ (p - 1) = 1 := by rw [← hprim]; exact pow_orderOf_eq_one _
    have hz : ((gPowMod p k m.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      unfold gPowMod
      have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p))
        (ZMod.natCast_mod (2 ^ ((p - 1) * m.val)) (p ^ k))
      simp only [map_natCast] at hcast
      rw [hcast, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h2d, one_pow, Nat.cast_one]
    have hnat : gPowMod p k m.val % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      change _ % p = 1 % p at h; rwa [Nat.mod_eq_of_lt hp.one_lt] at h
    exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
      ⟨Nat.mod_lt _ (pow_pos hp.pos k), by rw [hnat]; norm_num⟩,
      by exact_mod_cast (show gPowMod p k m.val % p = 1 % p by rw [hnat, Nat.mod_eq_of_lt hp.one_lt])⟩
  have hinj : ∀ m₁ m₂ : Fin (p ^ (k - 1)), gPowMod p k m₁.val = gPowMod p k m₂.val → m₁ = m₂ := by
    intro m₁ m₂ heq
    have hm_lt : ∀ m, gPowMod p k m < p ^ k := fun m => Nat.mod_lt _ (pow_pos hp.pos k)
    have h := (gPowMod_mod_pk_iff (p := p) (k := k) (B := k) (m₁ := m₁.val) (m₂ := m₂.val)
      hp hp_odd hnw hk le_rfl).mp
      (by rw [Nat.mod_eq_of_lt (hm_lt m₁.val), Nat.mod_eq_of_lt (hm_lt m₂.val)]; exact heq)
    rw [Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at h
    exact Fin.ext h
  have hcard : (entryBand p 1 k).card = p ^ (k - 1) :=
    entryBand_card_eq_pow (p := p) (B := k) (c := 1) hp hp_odd
      (fun hd => by
        have := Nat.le_of_dvd (by decide) (by exact_mod_cast hd : p ∣ 1)
        have := hp.two_le; omega)
      (by omega) hprim
  have hsurj : (Finset.univ.image fun m : Fin (p ^ (k - 1)) => gPowMod p k m.val) = entryBand p 1 k :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hmem m)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard])
  exact ⟨hmem, hinj, hsurj⟩

/-- Discrete logarithm of `w ∈ entryBand p 1 k` in base `g = 2^(p - 1) mod p^k`. -/
def dlogOfEntry (p k w : ℕ) : ℕ :=
  if h : ∃ m : Fin (p ^ (k - 1)), gPowMod p k m.val = w then h.choose.val else 0

lemma gPowMod_dlogOfEntry {p k w : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (hk : 2 ≤ k)
    (hw : w ∈ entryBand p 1 k) :
    gPowMod p k (dlogOfEntry p k w) = w ∧ dlogOfEntry p k w < p ^ (k - 1) := by
  have hbij := dlog_mod_pk_bij hp hp_odd hprim hnw hk
  rw [← hbij.2.2] at hw
  rcases Finset.mem_image.mp hw with ⟨m, _, hm⟩
  have hex : ∃ m' : Fin (p ^ (k - 1)), gPowMod p k m'.val = w := ⟨m, hm⟩
  unfold dlogOfEntry; rw [dite_eq_left hex]
  exact ⟨hex.choose_spec, hex.choose.isLt⟩

lemma dst_mod_p2_mem_entryBand {p j : ℕ} (hp : p.Prime) :
    (1 + p * 2 ^ j) % p ^ 2 ∈ entryBand p 1 2 := by
  have hm : (1 + p * 2 ^ j) % p ^ 2 % p = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide)), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hp.one_lt]
  refine Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos 2), by rw [hm]; norm_num⟩,
    by exact_mod_cast (show (1 + p * 2 ^ j) % p ^ 2 % p = 1 % p by rw [hm, Nat.mod_eq_of_lt hp.one_lt])⟩

lemma modP2RowSumA_at_dst_dlog {p : ℕ} {w_e : ℝ} (j : Fin (p - 1))
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    modP2RowSumA p w_e ⟨dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2),
      by simpa using (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
        (dst_mod_p2_mem_entryBand (j := j.val) hp)).2⟩ =
    (p : ℝ) * (1 - w_e) * w_e ^ (p - 1 - 1 - j.val) := by
  have hdlog := gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
    (dst_mod_p2_mem_entryBand (j := j.val) hp)
  have hmod_eq : (2 ^ ((p - 1) * dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2))) % p ^ 2 =
      (1 + p * 2 ^ j.val) % p ^ 2 := hdlog.1
  have hdiv : ((1 + p * 2 ^ j.val) % p ^ 2) / p = (2 ^ j.val) % p := dst_mod_p2_div_p hp
  have hne0 : (2 ^ j.val) % p ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
    have := hp.two_le; omega
  have h2_inj : ∀ j' : Fin (p - 1), (2 ^ j'.val) % p = (2 ^ j.val) % p → j' = j := fun j' h => by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hz : (2 : ZMod p) ^ j'.val = (2 : ZMod p) ^ j.val := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h; push_cast at this; exact this
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hprim]; exact j'.isLt) (by rw [hprim]; exact j.isLt) hz)
  have hex : ∃ j' : Fin (p - 1), (2 ^ j'.val) % p = (2 ^ j.val) % p := ⟨j, rfl⟩
  have hch : hex.choose = j := h2_inj hex.choose hex.choose_spec
  unfold modP2RowSumA; dsimp only
  rw [hmod_eq, hdiv, ite_eq_right hne0, dite_eq_left hex, hch]

/-- Strict positivity of `modP2RowSum p w_e r` for all `r : Fin p` and `0 < w_e < 1`. -/
theorem modP2RowSum_pos {p : ℕ} {w_e : ℝ} (r : Fin p)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    0 < modP2RowSum p w_e r := by
  have hd : 0 < p - 1 := by have := hp.two_le; omega
  have hinv_pos : 0 < (1 - w_e ^ ((p - 1) * p))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hp.pos).ne'))
  have hnn : ∀ m : Fin p, 0 ≤ modP2RowSumA p w_e m := fun m => by
    unfold modP2RowSumA; dsimp only; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast hp.pos.le) (sub_pos.mpr hw1).le) (pow_nonneg hw0.le _)
    · exact le_rfl
  let j0 : Fin (p - 1) := ⟨0, hd⟩
  let m0 : Fin p := ⟨dlogOfEntry p 2 ((1 + p * 2 ^ j0.val) % p ^ 2),
    by simpa using (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
      (dst_mod_p2_mem_entryBand (j := j0.val) hp)).2⟩
  let s0 : Fin p := ⟨(m0.val + p - 1 - r.val) % p, Nat.mod_lt _ hp.pos⟩
  have hm0_eq : (r.val + 1 + s0.val) % p = m0.val := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have h1 : (((r.val + 1 + s0.val) % p : ℕ) : ZMod p) = (m0.val : ZMod p) := by
      simp only [s0, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omega : r.val ≤ m0.val + p - 1),
        Nat.cast_sub (by omega : 1 ≤ m0.val + p)]; push_cast; rw [ZMod.natCast_self]; ring
    have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    change _ % p = m0.val % p at hn; rwa [Nat.mod_mod, Nat.mod_eq_of_lt m0.isLt] at hn
  have hs0_pos : 0 < w_e ^ ((p - 1) * s0.val) *
      modP2RowSumA p w_e ⟨(r.val + 1 + s0.val) % p, Nat.mod_lt _ hp.pos⟩ := by
    rw [show (⟨(r.val + 1 + s0.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = m0 from Fin.ext hm0_eq,
        modP2RowSumA_at_dst_dlog j0 hp hp_odd hprim hnw]
    exact mul_pos (pow_pos hw0 _) (mul_pos (mul_pos (by exact_mod_cast hp.pos) (sub_pos.mpr hw1))
      (pow_pos hw0 _))
  unfold modP2RowSum; dsimp only
  exact mul_pos hinv_pos (lt_of_lt_of_le hs0_pos (Finset.single_le_sum (fun _ _ =>
    mul_nonneg (pow_nonneg hw0.le _) (hnn _)) (Finset.mem_univ s0)))

/-! ## 3. Destination Index, Lift Sum & Row-Sum Identification -/

/-- Exact `dst_k` index for step `(j, u')` at level `B ≥ 2`. -/
def dstIdxLevel (p B j u' : ℕ) : ℕ :=
  (dlogOfEntry p B ((p * mul2PowP p (B - 1) j u' + 1) % p ^ B) + p ^ (B - 1) - 1) % p ^ (B - 1)

lemma dstLevel_mem_entryBand {p B j u' : ℕ} (hp : p.Prime) (hB : 2 ≤ B) :
    (p * mul2PowP p (B - 1) j u' + 1) % p ^ B ∈ entryBand p 1 B := by
  have hm : (p * mul2PowP p (B - 1) j u' + 1) % p ^ B % p = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.add_comm,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
  refine Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
    ⟨Nat.mod_lt _ (pow_pos hp.pos B), by rw [hm]; norm_num⟩,
    by exact_mod_cast (show (p * mul2PowP p (B - 1) j u' + 1) % p ^ B % p = 1 % p by
      rw [hm, Nat.mod_eq_of_lt hp.one_lt])⟩

lemma dstIdxLevel_mod_pk_eq {p B k j u' : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 1 ≤ k) (hkB : k ≤ B - 1) :
    dstIdxLevel p B j u' % p ^ k = dstIdxLevel p (k + 1) j (u' % p ^ k) := by
  have hB2 : 2 ≤ B := by omega
  have hd2 : p ^ k ∣ p ^ (B - 1) := Nat.pow_dvd_pow p hkB
  have hdst_congr : (p * mul2PowP p (B - 1) j u' + 1) % p ^ B % p ^ (k + 1) =
      (p * mul2PowP p k j (u' % p ^ k) + 1) % p ^ (k + 1) := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]
    have hmul_congr : mul2PowP p (B - 1) j u' % p ^ k = mul2PowP p k j (u' % p ^ k) := by
      unfold mul2PowP
      rw [Nat.mod_mod_of_dvd _ hd2, Nat.mul_mod, Nat.mul_mod (2 ^ j) (u' % p ^ k), Nat.mod_mod]
    have hdm := Nat.div_add_mod (mul2PowP p (B - 1) j u') (p ^ k)
    rw [show p * mul2PowP p (B - 1) j u' + 1 =
        (p * mul2PowP p k j (u' % p ^ k) + 1) + p ^ (k + 1) * (mul2PowP p (B - 1) j u' / p ^ k) by
      rw [pow_succ', ← hmul_congr]; nlinarith [hdm], Nat.add_mul_mod_self_left]
  set wB := (p * mul2PowP p (B - 1) j u' + 1) % p ^ B
  set wk := (p * mul2PowP p k j (u' % p ^ k) + 1) % p ^ (k + 1)
  have hgk_pair := gPowMod_dlogOfEntry (p := p) (k := k + 1) (w := wk) hp hp_odd hprim hnw (by omega)
    (dstLevel_mem_entryBand (j := j) (u' := u' % p ^ k) hp (by omega))
  have hgB := (gPowMod_dlogOfEntry (p := p) (k := B) (w := wB) hp hp_odd hprim hnw hB2
    (dstLevel_mem_entryBand (j := j) (u' := u') hp hB2)).1
  have hdlog_mod : dlogOfEntry p B wB % p ^ k = dlogOfEntry p (k + 1) wk := by
    have h_eq : gPowMod p B (dlogOfEntry p B wB) % p ^ (k + 1) =
        gPowMod p B (dlogOfEntry p (k + 1) wk) % p ^ (k + 1) := by
      have hgk_mod : gPowMod p B (dlogOfEntry p (k + 1) wk) % p ^ (k + 1) =
          gPowMod p (k + 1) (dlogOfEntry p (k + 1) wk) := by
        unfold gPowMod; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))
      rw [hgB, hdst_congr, hgk_mod, hgk_pair.1]
    have h := (gPowMod_mod_pk_iff (k := k + 1) (B := B) hp hp_odd hnw (by omega) (by omega)).mp h_eq
    simpa [Nat.mod_eq_of_lt (by simpa using hgk_pair.2)] using h
  unfold dstIdxLevel
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have hrew : ∀ (N x : ℕ), 0 < N → (x + N - 1) % N = (x + N - 1 % N) % N := fun N x hN => by
    by_cases h1 : N = 1
    · subst h1; simp
    · rw [Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hcast : (((dlogOfEntry p B wB + p ^ (B - 1) - 1) % p ^ (B - 1) % p ^ k : ℕ) : ZMod (p ^ k)) =
      (((dlogOfEntry p (k + 1) wk + p ^ k - 1) % p ^ k : ℕ) : ZMod (p ^ k)) := by
    rw [hrew _ _ (pow_pos hp.pos _), hrew _ _ hpk_pos]
    have hc1 := congrArg (ZMod.castHom hd2 (ZMod (p ^ k)))
      (mod_sub_zmod_eq (N := p ^ (B - 1)) (a := dlogOfEntry p B wB) (b := 1) (pow_pos hp.pos _))
    simp only [map_natCast, map_sub] at hc1
    rw [ZMod.natCast_mod, hc1, mod_sub_zmod_eq (N := p ^ k) hpk_pos]
    have hm := congrArg (fun x : ℕ => (x : ZMod (p ^ k))) hdlog_mod
    simpa [ZMod.natCast_mod] using hm
  have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  change _ % p ^ k = _ % p ^ k at hnat
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hpk_pos)] at hnat

/-- Infinite-horizon entry-band kernel `L_∞(ku, u')` in `dlog` coordinates at level `B ≥ 3`. -/
def entryKernelInf (p B : ℕ) (w_e : ℝ) (ku u' : ℕ) : ℝ :=
  ∑ j : Fin (p - 1), entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e ku (dstIdxLevel p B j.val u') j.val

/-- Lift-fibre geometric sum over `{u' ∈ entryBand p 1 (B - 1) : u' % p^k = b_k}` (`1 ≤ k ≤ B - 1`). -/
lemma dstIdxLevel_lift_sum_eq {p B k j b_k ku : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 1 ≤ k) (hkB : k ≤ B - 1) (hb : b_k ∈ entryBand p 1 k)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    let d := p - 1
    let n_l := p ^ (B - 1)
    let r0 := (dstIdxLevel p (k + 1) j b_k + p ^ k - ku % p ^ k) % p ^ k
    ∑ u' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      entryGeoWeight p d n_l w_e ku (dstIdxLevel p B j u') j =
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * p ^ k))⁻¹ * w_e ^ (d * r0 + (d - 1 - j)) := by
  intro d n_l r0
  set e := B - 1 - k
  have hd : 0 < d := by have := hp.two_le; omega
  have hB2 : 2 ≤ B := by omega
  have hke : k + e = B - 1 := by omega
  have hnl_eq : p ^ (k + e) = n_l := by rw [hke]
  have hps_pos : 0 < p ^ k := pow_pos hp.pos k
  have hnl_pos : 0 < n_l := pow_pos hp.pos _
  have hcard_filt : ((entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k)).card = p ^ e := by
    have hb_lt : b_k < p ^ k := (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hb).1).1
    have heq : (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k) =
        (Finset.range (p ^ e)).image (fun q => b_k + p ^ k * q) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxm⟩
        refine ⟨x / p ^ k, (Nat.div_lt_iff_lt_mul hps_pos).mpr ?_, by
          have := Nat.div_add_mod x (p ^ k); linarith⟩
        rw [show p ^ e * p ^ k = p ^ (B - 1) by rw [← pow_add, add_comm, hke]]
        exact (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hx).1).1
      · rintro ⟨q, hq, rfl⟩
        rcases dvd_pow_self p (by omega : k ≠ 0) with ⟨t, ht⟩
        have hlt : b_k + p ^ k * q < p ^ (B - 1) := by
          have : p ^ k * (q + 1) ≤ p ^ k * p ^ e := Nat.mul_le_mul_left _ (by omega)
          rw [← pow_add, hke] at this; linarith
        have hb_nat : b_k % p = 1 % p := by exact_mod_cast (Finset.mem_filter.mp hb).2
        have hxm_p : (b_k + p ^ k * q) % p = 1 % p := by
          rw [ht, show p * t * q = p * (t * q) by ring, Nat.add_mul_mod_self_left, hb_nat]
        exact ⟨Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr
          ⟨hlt, by rw [hxm_p, Nat.mod_eq_of_lt hp.one_lt]; norm_num⟩, by exact_mod_cast hxm_p⟩,
          by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]⟩
    rw [heq, Finset.card_image_of_injOn (fun q₁ _ q₂ _ h =>
      Nat.eq_of_mul_eq_mul_left hps_pos (Nat.add_left_cancel h)), Finset.card_range]
  have hrem_eq : ∀ u' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) % p ^ k = r0 := fun u' hu' => by
    have hdm : dstIdxLevel p B j u' % p ^ k = dstIdxLevel p (k + 1) j b_k := by
      rw [dstIdxLevel_mod_pk_eq hp hp_odd hprim hnw hk hkB, (Finset.mem_filter.mp hu').2]
    have : NeZero (p ^ k) := ⟨hps_pos.ne'⟩
    have hc := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hkB) (ZMod (p ^ k)))
      (mod_sub_zmod_eq (N := n_l) (a := dstIdxLevel p B j u') (b := ku) hnl_pos)
    simp only [map_natCast, map_sub] at hc
    have h1 : ((((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) % p ^ k : ℕ) : ZMod (p ^ k)) =
        (r0 : ZMod (p ^ k)) := by
      rw [ZMod.natCast_mod, hc, show (r0 : ZMod (p ^ k)) =
        (dstIdxLevel p (k + 1) j b_k : ZMod (p ^ k)) - (ku : ZMod (p ^ k)) from mod_sub_zmod_eq hps_pos]
      have hm := congrArg (fun x : ℕ => (x : ZMod (p ^ k))) hdm
      simpa [ZMod.natCast_mod] using hm
    have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    change _ % p ^ k = r0 % p ^ k at hn; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hps_pos)] at hn
  have hdst_inj : ∀ u₁' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      ∀ u₂' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      ((dstIdxLevel p B j u₁' + n_l - ku % n_l) % n_l) / p ^ k =
        ((dstIdxLevel p B j u₂' + n_l - ku % n_l) % n_l) / p ^ k → u₁' = u₂' := by
    intro u₁' h₁ u₂' h₂ hdiv
    have hs_eq : (dstIdxLevel p B j u₁' + n_l - ku % n_l) % n_l =
        (dstIdxLevel p B j u₂' + n_l - ku % n_l) % n_l := by
      have hd1 := Nat.div_add_mod ((dstIdxLevel p B j u₁' + n_l - ku % n_l) % n_l) (p ^ k)
      have hd2 := Nat.div_add_mod ((dstIdxLevel p B j u₂' + n_l - ku % n_l) % n_l) (p ^ k)
      rw [hdiv, hrem_eq u₁' h₁] at hd1; rw [hrem_eq u₂' h₂] at hd2; linarith
    have : NeZero n_l := ⟨hnl_pos.ne'⟩
    have hidx_eq : dstIdxLevel p B j u₁' = dstIdxLevel p B j u₂' := by
      have hz1 := mod_sub_zmod_eq (N := n_l) (a := dstIdxLevel p B j u₁') (b := ku) hnl_pos
      have hz2 := mod_sub_zmod_eq (N := n_l) (a := dstIdxLevel p B j u₂') (b := ku) hnl_pos
      rw [hs_eq] at hz1
      have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (show (dstIdxLevel p B j u₁' : ZMod n_l) = (dstIdxLevel p B j u₂' : ZMod n_l) by
          linear_combination hz2 - hz1)
      have hlt1 : dstIdxLevel p B j u₁' < n_l := Nat.mod_lt _ hnl_pos
      have hlt2 : dstIdxLevel p B j u₂' < n_l := Nat.mod_lt _ hnl_pos
      change _ % n_l = _ % n_l at hn
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hn
    have hp1 := gPowMod_dlogOfEntry hp hp_odd hprim hnw hB2 (dstLevel_mem_entryBand (j := j) (u' := u₁') hp hB2)
    have hp2 := gPowMod_dlogOfEntry hp hp_odd hprim hnw hB2 (dstLevel_mem_entryBand (j := j) (u' := u₂') hp hB2)
    have hdlog_eq : dlogOfEntry p B ((p * mul2PowP p (B - 1) j u₁' + 1) % p ^ B) =
        dlogOfEntry p B ((p * mul2PowP p (B - 1) j u₂' + 1) % p ^ B) := by
      have hrew : ∀ x, (x + n_l - 1) % n_l = (x + n_l - 1 % n_l) % n_l := fun x => by
        rw [Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))]
      unfold dstIdxLevel at hidx_eq; rw [hrew, hrew] at hidx_eq
      have hz := congrArg (fun x : ℕ => (x : ZMod n_l)) hidx_eq
      rw [mod_sub_zmod_eq hnl_pos, mod_sub_zmod_eq hnl_pos] at hz
      have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (show (dlogOfEntry p B ((p * mul2PowP p (B - 1) j u₁' + 1) % p ^ B) : ZMod n_l) =
          (dlogOfEntry p B ((p * mul2PowP p (B - 1) j u₂' + 1) % p ^ B) : ZMod n_l) by
          linear_combination hz)
      change _ % n_l = _ % n_l at hn; rwa [Nat.mod_eq_of_lt hp1.2, Nat.mod_eq_of_lt hp2.2] at hn
    have hdst_eq : (p * mul2PowP p (B - 1) j u₁' + 1) % p ^ B =
        (p * mul2PowP p (B - 1) j u₂' + 1) % p ^ B := by rw [← hp1.1, ← hp2.1, hdlog_eq]
    have hmul_eq : mul2PowP p (B - 1) j u₁' = mul2PowP p (B - 1) j u₂' := by
      have hpB : p ^ B = p * n_l := by rw [show B = (B - 1) + 1 by omega, pow_succ']
      have hlt1 : p * mul2PowP p (B - 1) j u₁' + 1 < p ^ B := by
        rw [hpB]
        have hm1 : mul2PowP p (B - 1) j u₁' + 1 ≤ n_l := Nat.succ_le_of_lt (Nat.mod_lt _ hnl_pos)
        nlinarith [hp.two_le]
      have hlt2 : p * mul2PowP p (B - 1) j u₂' + 1 < p ^ B := by
        rw [hpB]
        have hm2 : mul2PowP p (B - 1) j u₂' + 1 ≤ n_l := Nat.succ_le_of_lt (Nat.mod_lt _ hnl_pos)
        nlinarith [hp.two_le]
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hdst_eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
    have hcop : Nat.Coprime (2 ^ j) n_l :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd2 => by
        have := Nat.mod_eq_zero_of_dvd hd2; omega).pow_left j).pow_right (B - 1)
    have hz : ((2 ^ j * u₁' : ℕ) : ZMod n_l) = ((2 ^ j * u₂' : ℕ) : ZMod n_l) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmul_eq
    have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (((ZMod.isUnit_iff_coprime _ _).mpr hcop).mul_left_cancel (by push_cast at hz ⊢; exact hz))
    change _ % n_l = _ % n_l at hn
    rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).1,
         Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).1] at hn
  have hbij_q : ∀ u' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) / p ^ k ∈ Finset.range (p ^ e) := fun _ _ =>
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hps_pos).mpr (by
      rw [show p ^ e * p ^ k = n_l by rw [← pow_add, add_comm, hke]]; exact Nat.mod_lt _ hnl_pos))
  have hsum_q : ∑ u' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      w_e ^ (d * ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l)) =
      ∑ q ∈ Finset.range (p ^ e), w_e ^ (d * (r0 + p ^ k * q)) := by
    refine Finset.sum_nbij (fun u' => ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) / p ^ k)
      hbij_q hdst_inj ?_ ?_
    · have himg : (((entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k)).image
          (fun u' => ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) / p ^ k)) = Finset.range (p ^ e) :=
        Finset.eq_of_subset_of_card_le
          (fun q hq => by rcases Finset.mem_image.mp hq with ⟨u', hu', rfl⟩; exact hbij_q u' hu')
          (by rw [Finset.card_image_of_injOn hdst_inj, hcard_filt, Finset.card_range])
      intro q hq; rw [← himg] at hq; exact Finset.mem_image.mp hq
    · intro u' hu'; congr 2
      have hdm := Nat.div_add_mod ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) (p ^ k)
      rw [hrem_eq u' hu'] at hdm; linarith
  unfold entryGeoWeight
  have hfac : ∀ u' ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = b_k),
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * n_l))⁻¹ *
        w_e ^ (d * ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l) + (d - 1 - j)) =
      ((p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - j)) *
        ((1 - w_e ^ (d * n_l))⁻¹ * w_e ^ (d * ((dstIdxLevel p B j u' + n_l - ku % n_l) % n_l))) := by
    intro _ _; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← Finset.mul_sum, hsum_q]
  have hgl := geom_mod_lift_sum (p := p) (d := d) (s := k) (e := e) (r₀ := r0) hp.pos hd hw0 hw1
  rw [hnl_eq] at hgl; rw [Finset.mul_sum, hgl, pow_add]; ring

/-- Exact row-sum reduction of `entryKernelInf` to `modP2RowSum`. -/
theorem entryKernelInf_rowSum_eq {p B ku : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    ∑ u' : Fin (p ^ (B - 2)), entryKernelInf p B w_e ku (gPowMod p (B - 1) u'.val) =
      modP2RowSum p w_e ⟨ku % p, Nat.mod_lt _ hp.pos⟩ := by
  have hbij := dlog_mod_pk_bij (p := p) (k := B - 1) hp hp_odd hprim hnw (by omega)
  have hb1 : 1 ∈ entryBand p 1 1 := Finset.mem_filter.mpr
    ⟨coprimeModP_mem_iff.mpr ⟨by rw [pow_one]; exact hp.one_lt,
      by rw [Nat.mod_eq_of_lt hp.one_lt]; norm_num⟩, Int.ModEq.refl 1⟩
  have hfilt_all : (entryBand p 1 (B - 1)).filter (fun x => x % p ^ 1 = 1) = entryBand p 1 (B - 1) :=
    Finset.filter_true_of_mem fun x hx => by
      have h1 : x % p = 1 % p := by exact_mod_cast (Finset.mem_filter.mp hx).2
      rw [pow_one, h1, Nat.mod_eq_of_lt hp.one_lt]
  have hsum_j : ∀ j : Fin (p - 1),
      ∑ u' : Fin (p ^ (B - 2)), entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e ku
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ ((p - 1) * p))⁻¹ *
        w_e ^ ((p - 1) * ((dstIdxLevel p 2 j.val 1 + p - ku % p) % p) + (p - 1 - 1 - j.val)) := fun j => by
    have hre : ∑ u' : Fin (p ^ (B - 2)), entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e ku
          (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
        ∑ x ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ 1 = 1),
          entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e ku (dstIdxLevel p B j.val x) j.val := by
      have hpeq : p ^ (B - 1 - 1) = p ^ (B - 2) := by rw [Nat.sub_sub]
      rw [hfilt_all, ← hbij.2.2]
      exact Finset.sum_nbij (fun u' : Fin (p ^ (B - 2)) => gPowMod p (B - 1) u'.val)
        (fun u' _ => Finset.mem_image.mpr ⟨⟨u'.val, lt_of_lt_of_eq u'.isLt hpeq.symm⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ b _ h => Fin.ext (congrArg Fin.val
          (hbij.2.1 ⟨a.val, lt_of_lt_of_eq a.isLt hpeq.symm⟩ ⟨b.val, lt_of_lt_of_eq b.isLt hpeq.symm⟩ h)))
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
          exact ⟨⟨m.val, lt_of_lt_of_eq m.isLt hpeq⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hre]
    simpa [pow_one] using dstIdxLevel_lift_sum_eq (p := p) (B := B) (k := 1) (j := j.val)
      (b_k := 1) (ku := ku) hp hp_odd hprim hnw le_rfl (by omega) hb1 hw0 hw1
  have hL_rew : ∑ u' : Fin (p ^ (B - 2)), entryKernelInf p B w_e ku (gPowMod p (B - 1) u'.val) =
      ∑ j : Fin (p - 1),
        (p : ℝ) * (1 - w_e) * (1 - w_e ^ ((p - 1) * p))⁻¹ *
          w_e ^ ((p - 1) * ((dstIdxLevel p 2 j.val 1 + p - ku % p) % p) + (p - 1 - 1 - j.val)) := by
    unfold entryKernelInf
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsum_j j
  rw [hL_rew]
  have hdst_m : ∀ j : Fin (p - 1), dstIdxLevel p 2 j.val 1 =
      (dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2) + p - 1) % p := fun j => by
    unfold dstIdxLevel mul2PowP
    have hmod_eq : (p * (2 ^ j.val * 1 % p ^ 1) + 1) % p ^ 2 = (1 + p * 2 ^ j.val) % p ^ 2 := by
      rw [mul_one, pow_one]
      have hdm := Nat.div_add_mod (2 ^ j.val) p
      rw [show 1 + p * 2 ^ j.val = (p * (2 ^ j.val % p) + 1) + p ^ 2 * (2 ^ j.val / p) by
        rw [pow_two]; nlinarith [hdm], Nat.add_mul_mod_self_left]
    rw [hmod_eq, show 2 - 1 = 1 by decide, pow_one]
  set d := p - 1
  have h2_inj : ∀ j₁ j₂ : Fin d, (2 ^ j₁.val) % p = (2 ^ j₂.val) % p → j₁ = j₂ := fun j₁ j₂ h => by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hz : (2 : ZMod p) ^ j₁.val = (2 : ZMod p) ^ j₂.val := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h; push_cast at this; exact this
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hprim]; exact j₁.isLt) (by rw [hprim]; exact j₂.isLt) hz)
  have hA_zero : modP2RowSumA p w_e ⟨0, hp.pos⟩ = 0 := by
    unfold modP2RowSumA; dsimp only
    rw [mul_zero, pow_zero, Nat.mod_eq_of_lt (by nlinarith [hp.two_le]),
        Nat.div_eq_of_lt hp.one_lt, ite_eq_left rfl]
  let φ : Fin d → Fin p := fun j => ⟨(dstIdxLevel p 2 j.val 1 + p - ku % p) % p, Nat.mod_lt _ hp.pos⟩
  have hφ_m : ∀ j : Fin d, (ku % p + 1 + (φ j).val) % p =
      dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2) := fun j => by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hdlog := gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
      (dst_mod_p2_mem_entryBand (j := j.val) hp)
    have hrew_d : dstIdxLevel p 2 j.val 1 =
        (dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2) + p - 1 % p) % p := by
      rw [hdst_m j, Nat.mod_eq_of_lt hp.one_lt]
    have h1 : (((ku % p + 1 + (φ j).val) % p : ℕ) : ZMod p) =
        (dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2) : ZMod p) := by
      dsimp only [φ]
      rw [show (dstIdxLevel p 2 j.val 1 + p - ku % p) % p =
            (dstIdxLevel p 2 j.val 1 + p - ku % p % p) % p by rw [Nat.mod_mod],
          hrew_d, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
          mod_sub_zmod_eq hp.pos, mod_sub_zmod_eq hp.pos, ZMod.natCast_mod]; ring
    have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    change _ % p = _ % p at hn; rw [Nat.mod_mod] at hn
    exact hn.trans (Nat.mod_eq_of_lt (by simpa using hdlog.2))
  have hφ_inj : ∀ j₁ j₂ : Fin d, φ j₁ = φ j₂ → j₁ = j₂ := fun j₁ j₂ h => by
    have hm1 := hφ_m j₁; have hm2 := hφ_m j₂; rw [h] at hm1
    have hd1 := (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
      (dst_mod_p2_mem_entryBand (j := j₁.val) hp)).1
    have hd2 := (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
      (dst_mod_p2_mem_entryBand (j := j₂.val) hp)).1
    rw [← hm1, hm2] at hd1; rw [hd2] at hd1
    exact h2_inj j₁ j₂ (by rw [← dst_mod_p2_div_p (j := j₁.val) hp, ← dst_mod_p2_div_p (j := j₂.val) hp, hd1])
  let s_zero : Fin p := ⟨(p - 1 - ku % p) % p, Nat.mod_lt _ hp.pos⟩
  have hs0 : (ku % p + 1 + s_zero.val) % p = 0 :=
    mod_p_add_one_s_zero hp (Nat.mod_lt _ hp.pos)
  have hφ_ne : ∀ j : Fin d, φ j ≠ s_zero := fun j heq => by
    have hm := hφ_m j; rw [heq, hs0] at hm
    have hd1 := (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
      (dst_mod_p2_mem_entryBand (j := j.val) hp)).1
    rw [← hm] at hd1; unfold gPowMod at hd1
    rw [mul_zero, pow_zero, Nat.mod_eq_of_lt (by nlinarith [hp.two_le])] at hd1
    have hq := dst_mod_p2_div_p (p := p) (j := j.val) hp
    rw [← hd1, Nat.div_eq_of_lt hp.one_lt] at hq
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hq.symm))
    have := hp.two_le; omega
  have hRHS_eq : modP2RowSum p w_e ⟨ku % p, Nat.mod_lt _ hp.pos⟩ =
      (1 - w_e ^ (d * p))⁻¹ * ∑ s ∈ Finset.univ.erase s_zero,
        w_e ^ (d * s.val) * modP2RowSumA p w_e ⟨(ku % p + 1 + s.val) % p, Nat.mod_lt _ hp.pos⟩ := by
    unfold modP2RowSum; dsimp only; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s_zero),
        show (⟨(ku % p + 1 + s_zero.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨0, hp.pos⟩ from Fin.ext hs0,
        hA_zero, mul_zero, zero_add]
  rw [hRHS_eq, Finset.mul_sum]
  have himg_eq : Finset.univ.image φ = Finset.univ.erase s_zero :=
    Finset.eq_of_subset_of_card_le
      (fun s hs => by rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩; exact Finset.mem_erase.mpr ⟨hφ_ne j, Finset.mem_univ _⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ s_zero), Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin])
  refine Finset.sum_nbij φ (fun j _ => Finset.mem_erase.mpr ⟨hφ_ne j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h => hφ_inj j₁ j₂ h)
    (fun s hs => by rw [← himg_eq] at hs; exact Finset.mem_image.mp hs) ?_
  intro j _
  rw [show (⟨(ku % p + 1 + (φ j).val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
      ⟨dlogOfEntry p 2 ((1 + p * 2 ^ j.val) % p ^ 2),
        by simpa using (gPowMod_dlogOfEntry (k := 2) hp hp_odd hprim hnw (by decide)
          (dst_mod_p2_mem_entryBand (j := j.val) hp)).2⟩ from Fin.ext (hφ_m j),
      modP2RowSumA_at_dst_dlog j hp hp_odd hprim hnw, pow_add]; ring

end

end CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog

-- APAF Bioinformatics | KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog.lean | Approved | 2026-12-27