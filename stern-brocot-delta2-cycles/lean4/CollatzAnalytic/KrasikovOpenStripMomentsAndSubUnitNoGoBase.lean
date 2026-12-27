/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovRank1OdometerPullbackBase

/-!
# Rank-1 Odometer Path Congruence, `2`-Adic Injectivity & Bounded-Shift Disjointness (`SB #689` Base)

Pure `ℕ`/`ℤ` mechanics for `fixed_k_odometer_col_qsum_liminf_ge_exp_kf` (`DE-0519`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#689` imports):
1. `odoGMap_exists_preimage`: exact preimage existence for every `(r₀, w)` under `orderOf (2 : ZMod (p^2)) = p * (p - 1)`.
2. `odoPathCE`, `odoPathTotE`, `odoPathNumA`: exact `ℕ` `2`-adic affine recurrence for `k`-step
   bounded-shift paths (`odoPathNumA_odd`, `odoPath_last_snd_eq_of_numA_totE_eq`).
3. `odoFollow`, `odoFollow_congr`: exact mod-`p^{m_in + k + 1}` linear congruence in `b^w`.
4. `exists_disjoint_odoFollow_w`: for any fixed `(k, Δ)` and sufficiently large `m_in`, there exists
   `w < p^{m_in}` such that all bounded-shift `k`-step paths from `w` land at distinct endpoints.
-/

namespace CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovRank1OdometerPullbackBase

/-! ## 1. Modular Cancellation & Preimage Existence -/

private lemma cancel_mul_p_modEq' {p k a b : ℕ} (hp : p.Prime)
    (h : p * a + 1 ≡ p * b + 1 [MOD p ^ (k + 1)]) : a ≡ b [MOD p ^ k] := by
  have hz : ((p * a + 1 : ℕ) : ℤ) ≡ ((p * b + 1 : ℕ) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by exact_mod_cast h
  rcases Int.modEq_iff_dvd.mp hz with ⟨q, hq⟩
  refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, ?_⟩)
  exact mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by
    push_cast at hq ⊢; rw [show (p : ℤ) * ((p : ℤ) ^ k * q) = (p : ℤ) ^ (k + 1) * q by rw [pow_succ']; ring]; linarith)

private lemma cancel_mul_pow_modEq' {p k m a b : ℕ} (hp : p.Prime)
    (h : a * p ^ k ≡ b * p ^ k [MOD p ^ (k + m)]) : a ≡ b [MOD p ^ m] := by
  have hz : ((a * p ^ k : ℕ) : ℤ) ≡ ((b * p ^ k : ℕ) : ℤ) [ZMOD ((p ^ (k + m) : ℕ) : ℤ)] := by exact_mod_cast h
  rcases Int.modEq_iff_dvd.mp hz with ⟨q, hq⟩
  refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, ?_⟩)
  exact mul_right_cancel₀ (by exact_mod_cast (pow_pos hp.pos k).ne' : ((p ^ k : ℕ) : ℤ) ≠ 0) (by
    push_cast at hq ⊢; rw [show (p : ℤ) ^ m * q * (p : ℤ) ^ k = (p : ℤ) ^ (k + m) * q by rw [pow_add]; ring]; linarith)

lemma odoStep_shift_back_add {N v m : ℕ} (hv : v < N) :
    ((v + N - m % N) % N + m) % N = v := by
  have hm_lt : m % N < N := Nat.mod_lt m (by omega)
  have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
  rw [Nat.mod_add_mod,
      show v + N - m % N + m = v + N + (m / N) * N by rw [mul_comm (m / N) N]; omega,
      Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

lemma odoGMap_exists_preimage {p M r₀ w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 1 ≤ M)
    (hr₀ : r₀ ∈ Finset.Icc 1 (p - 1)) (hw : w < p ^ (M - 1)) :
    ∃ v < p ^ M, v % p ≠ 0 ∧ odoR0 p v = r₀ ∧ odoGMap p M v = w := by
  set x := rank1Coord p (M - 1) r₀ w
  have hx_mem : x ∈ coprimeModP p M := by
    simpa [show M - 1 + 1 = M by omega] using rank1Coord_mem (p := p) (M := M - 1) (r₀ := r₀) (u := w) hp hp_odd
  have hlt_t : p * x + 1 < p ^ (M + 1) := by
    have := (coprimeModP_mem_iff.mp hx_mem).1; rw [pow_succ']; nlinarith [hp.two_le]
  have htarget_mem : p * x + 1 ∈ coprimeModP p (M + 1) := by
    rw [coprimeModP_mem_iff]; refine ⟨hlt_t, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hp.one_lt]
    exact one_ne_zero
  rw [← rank1Coord_image_eq (M := M) hp hp_odd hord2] at htarget_mem
  rcases Finset.mem_image.mp htarget_mem with ⟨⟨r', v⟩, hrv, heq⟩
  rcases Finset.mem_product.mp hrv with ⟨hr', _⟩
  dsimp only at heq hr'
  have hr_eq : r' = p - 1 := by
    have hm := congrArg (· % p) heq
    unfold rank1Coord at hm
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.add_mod, Nat.mul_mod_right, zero_add,
        Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hp.one_lt, Nat.mul_mod,
        Nat.pow_mod (odoBase p), odoBase_mod_p_eq_one hp hp_odd, one_pow,
        Nat.mod_eq_of_lt hp.one_lt, mul_one, Nat.mod_mod] at hm
    have hpow : (2 ^ ((p - 1) * p ^ M - r') * 2 ^ r') % p = 2 ^ r' % p := by
      rw [Nat.mul_mod, hm, one_mul, Nat.mod_mod]
    rw [← pow_add, Nat.sub_add_cancel ((Finset.mem_Icc.mp hr').2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))),
        ← Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero M)), two_pow_totient_mod (M := M) hp hp_odd,
        Nat.mod_eq_of_lt hp.one_lt] at hpow
    have hord_p : orderOf (2 : ZMod p) = p - 1 := by
      have h := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 1 le_rfl
      rwa [pow_one, Nat.totient_prime hp] at h
    have hd : p - 1 ∣ r' := hord_p ▸ orderOf_dvd_of_pow_eq_one (by
      have h1 : (2 ^ r') % p = 1 := by
        calc (2 ^ r') % p = (2 ^ r' % p) := rfl
          _ = 1 := hpow.symm
      have hc : ((2 ^ r' : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [← ZMod.natCast_mod, h1]
      simpa [Nat.cast_pow, Nat.cast_one] using hc)
    exact le_antisymm (Finset.mem_Icc.mp hr').2 (Nat.le_of_dvd (Finset.mem_Icc.mp hr').1 hd)
  subst hr_eq
  have hpM_pos : 1 ≤ p ^ M := pow_pos hp.pos M
  set v' : ℕ := (v + p ^ M - 1) % p ^ M
  have hbv : (odoBase p) ^ v' % p ^ (M + 1) = p * x + 1 := by
    rw [odoBase_pow_mod_of_mod hp hp_odd, ← heq]; unfold rank1Coord
    congr 2
    rw [show (p - 1) * p ^ M - (p - 1) = (p - 1) * (p ^ M - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
        pow_mul, show 2 ^ (p - 1) = odoBase p from rfl, ← pow_add, show p ^ M - 1 + v = v + p ^ M - 1 by omega]
  have hgam_eq : odoGamma p M v' = x := by
    have hm := cancel_mul_p_modEq' hp (by
      change _ % _ = _ % _; rw [odoGamma_mul_p_add_one hp hp_odd, hbv, Nat.mod_eq_of_lt hlt_t] :
      p * odoGamma p M v' + 1 ≡ p * x + 1 [MOD p ^ (M + 1)])
    change odoGamma p M v' % p ^ M = x % p ^ M at hm
    unfold odoGamma at hm ⊢
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos M)),
         Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx_mem).1] at hm
  have hv'_p : v' % p ≠ 0 := fun hz => by
    have hgm := odoGamma_mod_p hp hp_odd hM (v := v')
    rw [hgam_eq, Nat.mul_mod, hz, zero_mul, Nat.zero_mod] at hgm
    exact (coprimeModP_mem_iff.mp hx_mem).2 hgm
  have h2rx : (2 ^ r₀ * x) % p ^ M = (odoBase p ^ w) % p ^ M := by
    dsimp only [x]; unfold rank1Coord
    rw [show M - 1 + 1 = M by omega, Nat.mul_mod_mod, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le ((Finset.mem_Icc.mp hr₀).2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))),
        Nat.mul_mod, show 2 ^ ((p - 1) * p ^ (M - 1)) % p ^ M = 1 by
          have := two_pow_totient_mod (M := M - 1) hp hp_odd; rwa [show M - 1 + 1 = M by omega] at this,
        one_mul, Nat.mod_mod]
  have hr0_eq : odoR0 p v' = r₀ := ((odoR0_spec hp hp_odd hord2 hM hv'_p).2.2 r₀ hr₀ (by
    rw [hgam_eq]; have hm := congrArg (· % p) h2rx
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)),
         Nat.pow_mod, odoBase_mod_p_eq_one hp hp_odd, one_pow, Nat.mod_eq_of_lt hp.one_lt] at hm)).symm
  exact ⟨v', Nat.mod_lt _ (pow_pos hp.pos M), hv'_p, hr0_eq,
    (odoGMap_unique hp hp_odd hord2 hM hv'_p hw (by rw [hr0_eq, hgam_eq, h2rx])).symm⟩

/-! ## 2. Exact `2`-Adic Path Recurrence & Injectivity -/

def odoPathE (p : ℕ) (step : ℕ × ℕ) : ℕ := (p - 1) * step.2 + step.1

def odoPathCE (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | s :: rest => odoPathE p s + odoPathCE p rest

def odoPathTotE (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [s] => (p - 1) * s.2
  | s :: t :: rest => (p - 1) * s.2 + t.1 + odoPathTotE p (t :: rest)

def odoPathNumA (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 1
  | s :: t :: rest => p ^ (t :: rest).length + 2 ^ ((p - 1) * s.2 + t.1) * odoPathNumA p (t :: rest)

private lemma two_pow_mul_odd_eq {e₁ e₂ a₁ a₂ : ℕ} (h1 : a₁ % 2 = 1) (h2 : a₂ % 2 = 1)
    (heq : 2 ^ e₁ * a₁ = 2 ^ e₂ * a₂) : e₁ = e₂ ∧ a₁ = a₂ := by
  have he : e₁ = e₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h : a₁ = 2 ^ (e₂ - e₁) * a₂ := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e₁)
        (by rw [← mul_assoc, ← pow_add, show e₁ + (e₂ - e₁) = e₂ by omega, heq])
      have h0 : a₁ % 2 = 0 := by rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      rw [h1] at h0; exact one_ne_zero h0
    · have h : a₂ = 2 ^ (e₁ - e₂) * a₁ := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e₂)
        (by rw [← mul_assoc, ← pow_add, show e₂ + (e₁ - e₂) = e₁ by omega, heq])
      have h0 : a₂ % 2 = 0 := by rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      rw [h2] at h0; exact one_ne_zero h0
  exact ⟨he, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) (by rwa [he] at heq)⟩

private lemma odoPathNumA_odd {p : ℕ} (hp_odd : p % 2 = 1) :
    ∀ π : List (ℕ × ℕ), π ≠ [] → (∀ s ∈ π, 1 ≤ s.1) → odoPathNumA p π % 2 = 1
  | [], h, _ => (h rfl).elim
  | [_], _, _ => by simp [odoPathNumA]
  | s :: t :: rest, _, hge => by
      simp only [odoPathNumA]
      have ht1 : 1 ≤ t.1 := hge t (by simp)
      have hev : 2 ^ ((p - 1) * s.2 + t.1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      rw [Nat.add_mod, Nat.mul_mod, hev, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, Nat.pow_mod, hp_odd, one_pow]; rfl

private lemma odoPathCE_eq_head_add_totE (p : ℕ) :
    ∀ π : List (ℕ × ℕ), π ≠ [] → odoPathCE p π = π.head!.1 + odoPathTotE p π
  | [], h => (h rfl).elim
  | [s], _ => by simp [odoPathCE, odoPathTotE, odoPathE]; omega
  | s :: t :: rest, _ => by
      have ih := odoPathCE_eq_head_add_totE p (t :: rest) (by simp)
      simp only [odoPathCE, odoPathTotE, odoPathE, List.head!_cons] at ih ⊢; omega

private lemma odoPathNumA_totE_snoc_eq {p : ℕ} :
    ∀ (π : List (ℕ × ℕ)) (s : ℕ × ℕ), π ≠ [] →
      odoPathTotE p (π ++ [s]) = odoPathTotE p π + odoPathE p s ∧
      odoPathNumA p (π ++ [s]) = p * odoPathNumA p π + 2 ^ (odoPathTotE p π + s.1)
  | [], _, h => (h rfl).elim
  | [a], s, _ => by simp [odoPathTotE, odoPathNumA, odoPathE]; omega
  | a :: b :: rest, s, _ => by
      obtain ⟨hE, hA⟩ := odoPathNumA_totE_snoc_eq (p := p) (b :: rest) s (by simp)
      have hlen : (b :: (rest ++ [s])).length = (b :: rest).length + 1 := by simp
      simp only [List.cons_append, odoPathTotE, odoPathNumA] at hE hA ⊢
      refine ⟨by omega, ?_⟩
      rw [hA, hlen, mul_add, ← pow_add, pow_succ' p (b :: rest).length,
          show (p - 1) * a.2 + b.1 + (odoPathTotE p (b :: rest) + s.1) = (p - 1) * a.2 + b.1 + odoPathTotE p (b :: rest) + s.1 by omega]
      ring

private lemma odoPath_last_snd_eq {p : ℕ} (hp_odd : p % 2 = 1) (hp : 2 ≤ p) :
    ∀ {π₁ π₂ : List (ℕ × ℕ)}, π₁ ≠ [] → π₂ ≠ [] → π₁.length = π₂.length →
      (∀ s ∈ π₁, 1 ≤ s.1) → (∀ s ∈ π₂, 1 ≤ s.1) →
      odoPathNumA p π₁ = odoPathNumA p π₂ → odoPathTotE p π₁ = odoPathTotE p π₂ →
      π₁.getLast!.2 = π₂.getLast!.2
  | [], _, h, _, _, _, _, _, _ => (h rfl).elim
  | _, [], _, h, _, _, _, _, _ => (h rfl).elim
  | [a], [b], _, _, _, _, _, _, hE => by
      simp only [odoPathTotE] at hE
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hE
  | a₁ :: b₁ :: r₁, a₂ :: b₂ :: r₂, _, _, hlen, h1, h2, hA, hE => by
      simp only [odoPathNumA, odoPathTotE] at hA hE
      have hl : (b₁ :: r₁).length = (b₂ :: r₂).length := Nat.succ.inj hlen
      rw [hl] at hA
      have hA_mul : 2 ^ ((p - 1) * a₁.2 + b₁.1) * odoPathNumA p (b₁ :: r₁) =
          2 ^ ((p - 1) * a₂.2 + b₂.1) * odoPathNumA p (b₂ :: r₂) := Nat.add_left_cancel hA
      obtain ⟨hexp, hAr⟩ := two_pow_mul_odd_eq
        (odoPathNumA_odd hp_odd (b₁ :: r₁) (by simp) fun s hs => h1 s (by simp [hs]))
        (odoPathNumA_odd hp_odd (b₂ :: r₂) (by simp) fun s hs => h2 s (by simp [hs])) hA_mul
      have hEr : odoPathTotE p (b₁ :: r₁) = odoPathTotE p (b₂ :: r₂) :=
        Nat.add_left_cancel (n := (p - 1) * a₁.2 + b₁.1) (by rw [← hexp] at hE; exact hE)
      have ih := odoPath_last_snd_eq hp_odd hp (by simp) (by simp) hl
        (fun s hs => h1 s (by simp [hs])) (fun s hs => h2 s (by simp [hs])) hAr hEr
      simpa [List.getLast!] using ih
  | [_], _ :: _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, _, hlen, _, _, _, _ => by simp at hlen

/-! ## 3. Canonical Path Endpoint & Bounded-Shift Collision Bound -/

/-- Canonical endpoint after following reversed path `π = [last, ..., first]` from `w < p^{m_in}`. -/
noncomputable def odoFollow (p m_in w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => w
  | s :: rest =>
      let t := rest.length + 1
      let v := if h : ∃ v < p ^ (m_in + t), v % p ≠ 0 ∧ odoR0 p v = s.1 ∧ odoGMap p (m_in + t) v = odoFollow p m_in w rest
               then Classical.choose h else 0
      (v + p ^ (m_in + t) - s.2 % p ^ (m_in + t)) % p ^ (m_in + t)

lemma odoFollow_lt_pow {p m_in w : ℕ} (hp : p.Prime) (hw : w < p ^ m_in) :
    ∀ π : List (ℕ × ℕ), odoFollow p m_in w π < p ^ (m_in + π.length)
  | [] => by simpa [odoFollow] using hw
  | _ :: _ => by unfold odoFollow; exact Nat.mod_lt _ (pow_pos hp.pos _)

private lemma odoStep_fwd_congr {p m_in t v u r m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (ht : 1 ≤ t)
    (hv_p : v % p ≠ 0) (hr : odoR0 p v = r) (hu : (u + m) % p ^ (m_in + t) = v) :
    2 ^ odoPathE p (r, m) * (odoBase p) ^ u ≡ 2 ^ r + p * (odoBase p) ^ (odoGMap p (m_in + t) v) [MOD p ^ (m_in + t + 1)] := by
  have hsp := odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ m_in + t) hv_p
  have ha : p * odoGamma p (m_in + t) v + 1 ≡ (odoBase p) ^ v [MOD p ^ (m_in + t + 1)] := odoGamma_mul_p_add_one hp hp_odd
  have hb : 2 ^ r * odoGamma p (m_in + t) v ≡ (odoBase p) ^ (odoGMap p (m_in + t) v) [MOD p ^ (m_in + t)] := by rw [← hr]; exact hsp.2.1
  rcases Int.modEq_iff_dvd.mp (show ((2 ^ r * odoGamma p (m_in + t) v : ℕ) : ℤ) ≡
      (((odoBase p) ^ (odoGMap p (m_in + t) v) : ℕ) : ℤ) [ZMOD ((p ^ (m_in + t) : ℕ) : ℤ)] by exact_mod_cast hb) with ⟨q, hq⟩
  have hc : p * (2 ^ r * odoGamma p (m_in + t) v) ≡ p * (odoBase p) ^ (odoGMap p (m_in + t) v) [MOD p ^ (m_in + t + 1)] :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, by push_cast at hq ⊢; rw [pow_succ']; linear_combination (p : ℤ) * hq⟩)
  have h1 : 2 ^ r * (odoBase p) ^ v ≡ 2 ^ r + p * (odoBase p) ^ (odoGMap p (m_in + t) v) [MOD p ^ (m_in + t + 1)] := by
    calc 2 ^ r * (odoBase p) ^ v ≡ 2 ^ r * (p * odoGamma p (m_in + t) v + 1) [MOD p ^ (m_in + t + 1)] := (Nat.ModEq.refl _).mul ha.symm
      _ = 2 ^ r + p * (2 ^ r * odoGamma p (m_in + t) v) := by ring
      _ ≡ _ [MOD p ^ (m_in + t + 1)] := Nat.ModEq.add_left _ hc
  have hbu : (odoBase p) ^ (u + m) ≡ (odoBase p) ^ v [MOD p ^ (m_in + t + 1)] := by
    rw [← hu]; exact (odoBase_pow_mod_of_mod hp hp_odd).symm
  show 2 ^ ((p - 1) * m + r) * (odoBase p) ^ u ≡ _ [MOD p ^ (m_in + t + 1)]
  calc 2 ^ ((p - 1) * m + r) * (odoBase p) ^ u
      = 2 ^ r * ((2 ^ (p - 1)) ^ m * (odoBase p) ^ u) := by rw [pow_add, pow_mul]; ring
    _ = 2 ^ r * (odoBase p) ^ (u + m) := by rw [show 2 ^ (p - 1) = odoBase p from rfl, pow_add]; ring
    _ ≡ 2 ^ r * (odoBase p) ^ v [MOD p ^ (m_in + t + 1)] := (Nat.ModEq.refl _).mul hbu
    _ ≡ _ [MOD p ^ (m_in + t + 1)] := h1

private lemma odoFollow_congr {p m_in w : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∀ (π : List (ℕ × ℕ)), π ≠ [] → (∀ s ∈ π, s.1 ∈ Finset.Icc 1 (p - 1)) → w < p ^ m_in →
      2 ^ odoPathCE p π.reverse * (odoBase p) ^ (odoFollow p m_in w π) ≡
        2 ^ (π.reverse.head!.1) * odoPathNumA p π.reverse + p ^ π.length * (odoBase p) ^ w
          [MOD p ^ (m_in + π.length + 1)]
  | [], h, _, _ => (h rfl).elim
  | [s], _, hs, hw => by
      have hex := odoGMap_exists_preimage (M := m_in + 1) hp hp_odd hord2 (by omega) (hs s (by simp)) (by simpa using hw)
      have hv_sp := Classical.choose_spec hex
      have hu_add : (odoFollow p m_in w [s] + s.2) % p ^ (m_in + 1) = Classical.choose hex := by
        simp only [odoFollow, List.length_nil, Nat.zero_add, dite_eq_left hex]; exact odoStep_shift_back_add hv_sp.1
      have hst := odoStep_fwd_congr (m_in := m_in) (t := 1) hp hp_odd hord2 le_rfl hv_sp.2.1 hv_sp.2.2.1 hu_add
      rw [hv_sp.2.2.2] at hst
      simpa [odoPathCE, odoPathNumA, List.reverse_singleton, pow_one] using hst
  | s :: t :: rest, _, hs, hw => by
      have ih := odoFollow_congr (m_in := m_in) (w := w) hp hp_odd hord2 (t :: rest) (by simp) (fun x hx => hs x (by simp [hx])) hw
      have hlen : (s :: t :: rest).length = (t :: rest).length + 1 := rfl
      have hex := odoGMap_exists_preimage (M := m_in + (s :: t :: rest).length) hp hp_odd hord2 (by omega)
        (hs s (by simp)) (by simpa [hlen] using odoFollow_lt_pow hp hw (t :: rest))
      have hv_sp := Classical.choose_spec hex
      have hu_add : (odoFollow p m_in w (s :: t :: rest) + s.2) % p ^ (m_in + (s :: t :: rest).length) = Classical.choose hex := by
        unfold odoFollow
        change (((if h : ∃ v < p ^ (m_in + (s :: t :: rest).length), v % p ≠ 0 ∧ odoR0 p v = s.1 ∧
            odoGMap p (m_in + (s :: t :: rest).length) v = odoFollow p m_in w (t :: rest)
          then Classical.choose h else 0) + p ^ (m_in + (s :: t :: rest).length) -
            s.2 % p ^ (m_in + (s :: t :: rest).length)) % p ^ (m_in + (s :: t :: rest).length) + s.2) %
            p ^ (m_in + (s :: t :: rest).length) = Classical.choose hex
        rw [dite_eq_left hex]; exact odoStep_shift_back_add hv_sp.1
      have hst := odoStep_fwd_congr (m_in := m_in) (t := (s :: t :: rest).length) hp hp_odd hord2 (by omega) hv_sp.2.1 hv_sp.2.2.1 hu_add
      rw [hv_sp.2.2.2] at hst
      obtain ⟨_, hA_snoc⟩ := odoPathNumA_totE_snoc_eq (t :: rest).reverse s (by simp)
      have hce_snoc : ∀ (l : List (ℕ × ℕ)), odoPathCE p (l ++ [s]) = odoPathCE p l + odoPathE p s := fun l => by
        induction l with | nil => simp [odoPathCE] | cons _ _ ihl => simp [odoPathCE, ihl]; omega
      have hhead : ((t :: rest).reverse ++ [s]).head!.1 = (t :: rest).reverse.head!.1 := by
        cases h : (t :: rest).reverse with | nil => exact absurd (congrArg List.length h) (by simp) | cons _ _ => simp
      rcases Int.modEq_iff_dvd.mp (show ((2 ^ odoPathCE p (t :: rest).reverse * (odoBase p) ^ (odoFollow p m_in w (t :: rest)) : ℕ) : ℤ) ≡
          ((2 ^ (t :: rest).reverse.head!.1 * odoPathNumA p (t :: rest).reverse + p ^ (t :: rest).length * (odoBase p) ^ w : ℕ) : ℤ)
          [ZMOD ((p ^ (m_in + (t :: rest).length + 1) : ℕ) : ℤ)] by exact_mod_cast ih) with ⟨q, hq⟩
      have hih_p : p * (2 ^ odoPathCE p (t :: rest).reverse * (odoBase p) ^ (odoFollow p m_in w (t :: rest))) ≡
          p * (2 ^ (t :: rest).reverse.head!.1 * odoPathNumA p (t :: rest).reverse + p ^ (t :: rest).length * (odoBase p) ^ w)
          [MOD p ^ (m_in + (s :: t :: rest).length + 1)] :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨q, by push_cast at hq ⊢; rw [hlen, pow_succ']; linear_combination (p : ℤ) * hq⟩)
      rw [show (s :: t :: rest).reverse = (t :: rest).reverse ++ [s] by simp, hce_snoc, hhead, hA_snoc]
      calc 2 ^ (odoPathCE p (t :: rest).reverse + odoPathE p s) * (odoBase p) ^ odoFollow p m_in w (s :: t :: rest)
          = 2 ^ odoPathCE p (t :: rest).reverse * (2 ^ odoPathE p s * (odoBase p) ^ odoFollow p m_in w (s :: t :: rest)) := by rw [pow_add, mul_assoc]
        _ ≡ 2 ^ odoPathCE p (t :: rest).reverse * (2 ^ s.1 + p * (odoBase p) ^ odoFollow p m_in w (t :: rest))
              [MOD p ^ (m_in + (s :: t :: rest).length + 1)] := (Nat.ModEq.refl _).mul hst
        _ = 2 ^ (odoPathCE p (t :: rest).reverse + s.1) + p * (2 ^ odoPathCE p (t :: rest).reverse * (odoBase p) ^ odoFollow p m_in w (t :: rest)) := by rw [pow_add]; ring
        _ ≡ 2 ^ (odoPathCE p (t :: rest).reverse + s.1) + p * (2 ^ (t :: rest).reverse.head!.1 * odoPathNumA p (t :: rest).reverse + p ^ (t :: rest).length * (odoBase p) ^ w)
              [MOD p ^ (m_in + (s :: t :: rest).length + 1)] := Nat.ModEq.add_left _ hih_p
        _ = 2 ^ (t :: rest).reverse.head!.1 * (p * odoPathNumA p (t :: rest).reverse + 2 ^ (odoPathTotE p (t :: rest).reverse + s.1)) +
              p ^ (s :: t :: rest).length * (odoBase p) ^ w := by
              rw [odoPathCE_eq_head_add_totE p (t :: rest).reverse (by simp), hlen, pow_succ' p (t :: rest).length,
                  show (t :: rest).reverse.head!.1 + odoPathTotE p (t :: rest).reverse + s.1 =
                    (t :: rest).reverse.head!.1 + (odoPathTotE p (t :: rest).reverse + s.1) by omega, pow_add]; ring

private lemma odoBase_pow_eq_imp_dvd {p t w₁ w₂ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (ht : 2 ≤ t)
    (hmod : (odoBase p) ^ w₁ ≡ (odoBase p) ^ w₂ [MOD p ^ t]) :
    p ^ (t - 1) ∣ (max w₁ w₂ - min w₁ w₂) := by
  set d := max w₁ w₂ - min w₁ w₂
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hcop2 : Nat.Coprime (p ^ t) ((odoBase p) ^ (min w₁ w₂)) := by
      have h1 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
      simpa [odoBase, ← pow_mul] using h1.pow t ((p - 1) * min w₁ w₂)
    have hcop : IsCoprime ((p ^ t : ℕ) : ℤ) (((odoBase p) ^ (min w₁ w₂) : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop2)
    have hm_ord : (odoBase p) ^ (max w₁ w₂) ≡ (odoBase p) ^ (min w₁ w₂) [MOD p ^ t] := by
      rcases le_total w₁ w₂ with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; exact hmod.symm
      · rw [max_eq_left hle, min_eq_right hle]; exact hmod
    have hm' : (odoBase p) ^ (min w₁ w₂) * (odoBase p) ^ d ≡ (odoBase p) ^ (min w₁ w₂) * 1 [MOD p ^ t] := by
      rw [← pow_add, show min w₁ w₂ + d = max w₁ w₂ by omega, mul_one]; exact hm_ord
    have h1 : (odoBase p) ^ d ≡ 1 [MOD p ^ t] := by
      rcases Int.modEq_iff_dvd.mp (show (((odoBase p) ^ (min w₁ w₂) * (odoBase p) ^ d : ℕ) : ℤ) ≡
          (((odoBase p) ^ (min w₁ w₂) * 1 : ℕ) : ℤ) [ZMOD ((p ^ t : ℕ) : ℤ)] by exact_mod_cast hm') with ⟨q, hq⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by push_cast at hq ⊢; linarith⟩))
    have : Fact p.Prime := ⟨hp⟩
    set j := multiplicity p d
    rcases pow_multiplicity_dvd p d with ⟨s, hs⟩
    have hs_nd : ¬ (p ∣ s) := fun ⟨u, hu⟩ => by
      have hd_next : p ^ (j + 1) ∣ d := ⟨u, by rw [hs, hu, pow_succ]; ring⟩
      have hle : j + 1 ≤ j := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hd0).mp hd_next
      omega
    by_contra hnot
    have hjt : j + 2 ≤ t := by
      by_contra hgt; push Not at hgt
      exact hnot (dvd_trans (Nat.pow_dvd_pow p (by omega)) ⟨s, hs⟩)
    have hbm := odoBase_pow_mul_prime_pow_mod (j := j) hp hp_odd s
    rw [mul_comm s, ← hs] at hbm
    have hsp : s * odoKap p ≡ 0 [MOD p] := by
      simpa [pow_one] using cancel_mul_pow_modEq' hp (Nat.ModEq.add_left_cancel' 1
        (by simpa using hbm.symm.trans (h1.of_dvd (Nat.pow_dvd_pow p hjt)) : 1 + s * odoKap p * p ^ (j + 1) ≡ 1 + 0 * p ^ (j + 1) [MOD p ^ ((j + 1) + 1)]))
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hsp) with h1s | h2k
    · exact hs_nd h1s
    · exact odoKap_ne_zero hp hp_odd hord2 (by have h := Nat.mod_eq_zero_of_dvd h2k; unfold odoKap at h ⊢; rwa [Nat.mod_mod] at h)

private lemma pair_collision_card_le {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {π₁ π₂ : List (ℕ × ℕ)} (h1_ne : π₁ ≠ []) (h2_ne : π₂ ≠ []) (hlen : π₁.length = π₂.length)
    (h1_r : ∀ s ∈ π₁, s.1 ∈ Finset.Icc 1 (p - 1)) (h2_r : ∀ s ∈ π₂, s.1 ∈ Finset.Icc 1 (p - 1))
    (hm_ne : π₁.head!.2 ≠ π₂.head!.2) :
    ∃ M₀ B : ℕ, ∀ m_in : ℕ, M₀ ≤ m_in →
      ((Finset.range (p ^ m_in)).filter (fun w => odoFollow p m_in w π₁ = odoFollow p m_in w π₂)).card ≤ B := by
  set j := π₁.length
  set ce₁ := odoPathCE p π₁.reverse; set ce₂ := odoPathCE p π₂.reverse
  set r₁ := π₁.reverse.head!.1; set r₂ := π₂.reverse.head!.1
  set A₁ := odoPathNumA p π₁.reverse; set A₂ := odoPathNumA p π₂.reverse
  set DA : ℤ := (2 ^ (ce₂ + r₁) * A₁ : ℕ) - (2 ^ (ce₁ + r₂) * A₂ : ℕ)
  set DC : ℤ := (p : ℤ) ^ j * ((2 ^ ce₁ : ℤ) - (2 ^ ce₂ : ℤ))
  have hDA_ne : DA ≠ 0 := fun hz => by
    obtain ⟨hexp, hA_eq⟩ := two_pow_mul_odd_eq
      (odoPathNumA_odd hp_odd π₁.reverse (by simp [h1_ne]) fun s hs => (Finset.mem_Icc.mp (h1_r s (List.mem_reverse.mp hs))).1)
      (odoPathNumA_odd hp_odd π₂.reverse (by simp [h2_ne]) fun s hs => (Finset.mem_Icc.mp (h2_r s (List.mem_reverse.mp hs))).1)
      (by exact_mod_cast sub_eq_zero.mp hz)
    have hE1 := odoPathCE_eq_head_add_totE p π₁.reverse (by simp [h1_ne])
    have hE2 := odoPathCE_eq_head_add_totE p π₂.reverse (by simp [h2_ne])
    have hlast := odoPath_last_snd_eq hp_odd hp.two_le (by simp [h1_ne]) (by simp [h2_ne]) (by simp; exact hlen)
      (fun s hs => (Finset.mem_Icc.mp (h1_r s (List.mem_reverse.mp hs))).1)
      (fun s hs => (Finset.mem_Icc.mp (h2_r s (List.mem_reverse.mp hs))).1) hA_eq (by omega)
    have hl1 : π₁.reverse.getLast! = π₁.head! := by cases π₁ with | nil => contradiction | cons _ _ => simp
    have hl2 : π₂.reverse.getLast! = π₂.head! := by cases π₂ with | nil => contradiction | cons _ _ => simp
    rw [hl1, hl2] at hlast; exact hm_ne hlast
  refine ⟨DA.natAbs + DC.natAbs + 3, p * (DC.natAbs + 1), fun m_in hm => ?_⟩
  set bad := (Finset.range (p ^ m_in)).filter (fun w => odoFollow p m_in w π₁ = odoFollow p m_in w π₂)
  have hcongr_w : ∀ w ∈ bad, DA ≡ DC * (odoBase p) ^ w [ZMOD (p : ℤ) ^ (m_in + j + 1)] := fun w hw => by
    have hwm := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    have h1 : (2 ^ ce₁ * (odoBase p) ^ odoFollow p m_in w π₁ : ℤ) ≡ (2 ^ r₁ * A₁ : ℤ) + (p : ℤ) ^ j * (odoBase p) ^ w [ZMOD (p : ℤ) ^ (m_in + j + 1)] := by
      exact_mod_cast odoFollow_congr (m_in := m_in) (w := w) hp hp_odd hord2 π₁ h1_ne h1_r hwm
    have h2 : (2 ^ ce₂ * (odoBase p) ^ odoFollow p m_in w π₁ : ℤ) ≡ (2 ^ r₂ * A₂ : ℤ) + (p : ℤ) ^ j * (odoBase p) ^ w [ZMOD (p : ℤ) ^ (m_in + j + 1)] := by
      rw [(Finset.mem_filter.mp hw).2]; exact_mod_cast by simpa [hlen] using odoFollow_congr (m_in := m_in) (w := w) hp hp_odd hord2 π₂ h2_ne h2_r hwm
    rcases Int.modEq_iff_dvd.mp ((h1.mul_left ((2 : ℤ) ^ ce₂)).sub (h2.mul_left ((2 : ℤ) ^ ce₁))) with ⟨q, hq⟩
    refine Int.modEq_iff_dvd.mpr ⟨-q, ?_⟩
    dsimp only [DA, DC]; push_cast
    rw [pow_add (2 : ℤ) ce₂ r₁, pow_add (2 : ℤ) ce₁ r₂]; linarith
  by_cases hDC0 : DC = 0
  · have hbe : bad = ∅ := Finset.filter_eq_empty_iff.mpr fun w hw heq => by
      have hc := hcongr_w w (Finset.mem_filter.mpr ⟨hw, heq⟩); rw [hDC0, zero_mul] at hc
      rcases Int.modEq_iff_dvd.mp hc with ⟨q, hq⟩
      have hd_z : (p : ℤ) ^ (m_in + j + 1) ∣ DA := ⟨-q, by linarith⟩
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hDA_ne) (by simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd_z)
      have := Nat.lt_pow_self hp.one_lt (n := m_in + j + 1); omega
    rw [hbe, Finset.card_empty]; exact Nat.zero_le _
  · set v := multiplicity p DC.natAbs
    have hpv_le : p ^ v ≤ DC.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hDC0) (pow_multiplicity_dvd p DC.natAbs)
    have hv_lt : v + 2 ≤ m_in := by have := Nat.lt_pow_self hp.one_lt (n := v); omega
    by_cases hne : bad.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      set modN := p ^ (m_in - v - 1)
      have hsub_mod : ∀ w ∈ bad, w % modN = w₀ % modN := fun w hw => by
        rcases Int.modEq_iff_dvd.mp ((hcongr_w w hw).symm.trans (hcongr_w w₀ hw₀)) with ⟨q, hq⟩
        have : Fact p.Prime := ⟨hp⟩
        rcases pow_multiplicity_dvd p DC.natAbs with ⟨s, hs⟩
        have hs_nd : ¬ (p ∣ s) := fun ⟨u, hu⟩ => by
          have hd_next : p ^ (v + 1) ∣ DC.natAbs := ⟨u, by rw [hs, hu, pow_succ]; ring⟩
          have hle : v + 1 ≤ v := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Int.natAbs_pos.mpr hDC0).ne').mp hd_next
          omega
        have hd_nat : p ^ (m_in + j + 1) ∣ p ^ v * s * (max ((odoBase p) ^ w₀) ((odoBase p) ^ w) - min ((odoBase p) ^ w₀) ((odoBase p) ^ w)) := by
          have h := Int.natAbs_dvd_natAbs.mpr (⟨q, by linarith⟩ : (p : ℤ) ^ (m_in + j + 1) ∣ DC * ((odoBase p) ^ w₀ - (odoBase p) ^ w))
          rw [Int.natAbs_mul, hs, Int.natAbs_pow, Int.natAbs_natCast] at h
          have heq_sub : ((odoBase p : ℤ) ^ w₀ - (odoBase p : ℤ) ^ w).natAbs = max ((odoBase p) ^ w₀) ((odoBase p) ^ w) - min ((odoBase p) ^ w₀) ((odoBase p) ^ w) := by
            rcases le_total ((odoBase p) ^ w₀) ((odoBase p) ^ w) with h' | h'
            · rw [max_eq_right h', min_eq_left h',
                  show ((odoBase p : ℤ) ^ w₀ - (odoBase p : ℤ) ^ w) = -(((odoBase p) ^ w - (odoBase p) ^ w₀ : ℕ) : ℤ) by
                    rw [Nat.cast_sub h']; push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
            · rw [max_eq_left h', min_eq_right h',
                  show ((odoBase p : ℤ) ^ w₀ - (odoBase p : ℤ) ^ w) = (((odoBase p) ^ w₀ - (odoBase p) ^ w : ℕ) : ℤ) by
                    rw [Nat.cast_sub h']; push_cast; rfl, Int.natAbs_natCast]
          rwa [heq_sub] at h
        have hcancel : p ^ (m_in - v) ∣ s * (max ((odoBase p) ^ w₀) ((odoBase p) ^ w) - min ((odoBase p) ^ w₀) ((odoBase p) ^ w)) := by
          rcases dvd_trans (Nat.pow_dvd_pow p (by omega : m_in - v + v ≤ m_in + j + 1)) hd_nat with ⟨q', hq'⟩
          exact ⟨q', Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos v) (by rw [pow_add] at hq'; linarith)⟩
        have hd1 := ((hp.coprime_iff_not_dvd.mpr hs_nd).pow_left (m_in - v)).dvd_of_dvd_mul_left hcancel
        have hbw_mod : (odoBase p) ^ w₀ ≡ (odoBase p) ^ w [MOD p ^ (m_in - v)] := by
          rcases le_total ((odoBase p) ^ w₀) ((odoBase p) ^ w) with hle | hle
          · rw [max_eq_right hle, min_eq_left hle] at hd1; rcases hd1 with ⟨q', hq'⟩
            have hz : ((odoBase p) ^ w : ℤ) = ((odoBase p) ^ w₀ : ℤ) + ((p ^ (m_in - v) * q' : ℕ) : ℤ) := by exact_mod_cast (by omega : (odoBase p) ^ w = (odoBase p) ^ w₀ + p ^ (m_in - v) * q')
            exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨(q' : ℤ), by push_cast at hz ⊢; linarith⟩)
          · rw [max_eq_left hle, min_eq_right hle] at hd1; rcases hd1 with ⟨q', hq'⟩
            have hz : ((odoBase p) ^ w₀ : ℤ) = ((odoBase p) ^ w : ℤ) + ((p ^ (m_in - v) * q' : ℕ) : ℤ) := by exact_mod_cast (by omega : (odoBase p) ^ w₀ = (odoBase p) ^ w + p ^ (m_in - v) * q')
            exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-(q' : ℤ), by push_cast at hz ⊢; linarith⟩)
        rcases odoBase_pow_eq_imp_dvd hp hp_odd hord2 (by omega : 2 ≤ m_in - v) hbw_mod with ⟨q', hq'⟩
        rcases le_total w₀ w with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hq'; rw [show w = w₀ + modN * q' by dsimp [modN]; omega, Nat.add_mul_mod_self_left]
        · rw [max_eq_left hle, min_eq_right hle] at hq'; rw [show w₀ = w + modN * q' by dsimp [modN]; omega, Nat.add_mul_mod_self_left]
      have hinj : Set.InjOn (fun w => w / modN) (bad : Set ℕ) := fun w₁ hw₁ w₂ hw₂ hdq => by
        dsimp only at hdq
        rw [← Nat.mod_add_div w₁ modN, ← Nat.mod_add_div w₂ modN, hsub_mod w₁ hw₁, hsub_mod w₂ hw₂, hdq]
      calc bad.card = (bad.image (fun w => w / modN)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (v + 1))).card := Finset.card_le_card fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
            exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by
              rw [show p ^ (v + 1) * modN = p ^ m_in by dsimp [modN]; rw [← pow_add]; congr 1; omega]
              exact Finset.mem_range.mp (Finset.mem_filter.mp hw).1))
        _ = p * p ^ v := by rw [Finset.card_range, pow_succ']
        _ ≤ p * (DC.natAbs + 1) := Nat.mul_le_mul_left p (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Enumerate bounded-shift paths of length `j` over `stepSet`. -/
def odoPathsOf (stepSet : Finset (ℕ × ℕ)) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | j + 1 => (stepSet ×ˢ odoPathsOf stepSet j).image (fun pr => pr.1 :: pr.2)

lemma mem_odoPathsOf (stepSet : Finset (ℕ × ℕ)) :
    ∀ j π, π ∈ odoPathsOf stepSet j ↔ π.length = j ∧ ∀ s ∈ π, s ∈ stepSet
  | 0, π => by
      simp only [odoPathsOf, Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | j + 1, π => by
      simp only [odoPathsOf, Finset.mem_image, Finset.mem_product]
      exact ⟨fun ⟨⟨s, r⟩, ⟨hs, hr⟩, he⟩ => by
        subst he; rw [mem_odoPathsOf] at hr
        exact ⟨by simp [hr.1], fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [exact hs; exact hr.2 x h]⟩,
      fun ⟨hl, ha⟩ => by
        cases π with
        | nil => simp at hl
        | cons s r => exact ⟨⟨s, r⟩, ⟨ha s (by simp), (mem_odoPathsOf stepSet j r).mpr ⟨by simp at hl; omega, fun x hx => ha x (by simp [hx])⟩⟩, rfl⟩⟩

/-- **Existence of Disjoint-Endpoint `w < p^{m_in}` (`SB #689` Base):**
For every fixed `(k, Δ)` and sufficiently large `m_in`, some `w < p^{m_in}` sends all
`odoPathsOf (Icc 1 (p - 1) ×ˢ range Δ) k` to pairwise distinct endpoints in `range (p^{m_in + k})`. -/
theorem exists_disjoint_odoFollow_w {p k Δ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    ∃ M₀ : ℕ, ∀ m_in : ℕ, M₀ ≤ m_in →
      ∃ w ∈ Finset.range (p ^ m_in),
        Set.InjOn (odoFollow p m_in w) (odoPathsOf (Finset.Icc 1 (p - 1) ×ˢ Finset.range Δ) k : Set (List (ℕ × ℕ))) := by
  let stepSet := Finset.Icc 1 (p - 1) ×ˢ Finset.range Δ
  let badPairs : Finset (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
    (Finset.Icc 1 k).biUnion fun j => (odoPathsOf stepSet j ×ˢ odoPathsOf stepSet j).filter (fun pr => pr.1.head!.2 ≠ pr.2.head!.2)
  have hpair_bd : ∀ pr ∈ badPairs, ∃ M₁ B₁ : ℕ, ∀ m_in : ℕ, M₁ ≤ m_in →
      ((Finset.range (p ^ m_in)).filter (fun w => odoFollow p m_in w pr.1 = odoFollow p m_in w pr.2)).card ≤ B₁ := by
    intro pr hpr
    rcases Finset.mem_biUnion.mp hpr with ⟨j, hj, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hmne⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [mem_odoPathsOf] at hp1 hp2
    exact pair_collision_card_le hp hp_odd hord2
      (by intro h; simp [h] at hp1; omega) (by intro h; simp [h] at hp2; omega) (hp1.1.trans hp2.1.symm)
      (fun s hs => (Finset.mem_product.mp (hp1.2 s hs)).1)
      (fun s hs => (Finset.mem_product.mp (hp2.2 s hs)).1) hmne
  choose fM fB hfB using fun (pr : {x // x ∈ badPairs}) => hpair_bd pr.1 pr.2
  let M_all : ℕ := max Δ (badPairs.attach.sup fM)
  let B_all : ℕ := ∑ pr ∈ badPairs.attach, fB pr
  refine ⟨max M_all (B_all + 1), fun m_in hm => ?_⟩
  have hm_ge_Δ : Δ ≤ m_in := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  let badAll := badPairs.attach.biUnion fun pr =>
    (Finset.range (p ^ m_in)).filter (fun w => odoFollow p m_in w pr.1.1 = odoFollow p m_in w pr.1.2)
  have hbad_lt : badAll.card < p ^ m_in :=
    calc badAll.card ≤ B_all := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun pr _ =>
            hfB pr m_in (le_trans (Finset.le_sup (Finset.mem_attach _ pr)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))))
      _ < p ^ m_in := lt_of_lt_of_le (by omega : B_all < m_in) (Nat.lt_pow_self hp.one_lt).le
  obtain ⟨w, hw_mem⟩ : (Finset.range (p ^ m_in) \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he); rw [Finset.card_range] at hle; omega
  rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_rng, hw_good⟩
  have hw_lt := Finset.mem_range.mp hw_rng
  have hinj : ∀ j ≤ k, Set.InjOn (odoFollow p m_in w) (odoPathsOf stepSet j : Set (List (ℕ × ℕ))) := by
    intro j hj; induction j with
    | zero => intro a ha b hb _; rw [Finset.mem_coe, mem_odoPathsOf] at ha hb; cases a <;> cases b <;> simp_all
    | succ j ih =>
        intro a ha b hb heq; rw [Finset.mem_coe, mem_odoPathsOf] at ha hb
        cases a with | nil => simp at ha | cons s₁ r₁ =>
        cases b with | nil => simp at hb | cons s₂ r₂ =>
        have hr₁ := (mem_odoPathsOf stepSet j r₁).mpr ⟨by simp at ha; omega, fun x hx => ha.2 x (by simp [hx])⟩
        have hr₂ := (mem_odoPathsOf stepSet j r₂).mpr ⟨by simp at hb; omega, fun x hx => hb.2 x (by simp [hx])⟩
        have hm_eq : s₁.2 = s₂.2 := by
          by_contra hne
          have hbp : (s₁ :: r₁, s₂ :: r₂) ∈ badPairs := Finset.mem_biUnion.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_odoPathsOf _ _ _).mpr ha, (mem_odoPathsOf _ _ _).mpr hb⟩, by simpa using hne⟩⟩
          exact hw_good (Finset.mem_biUnion.mpr ⟨⟨(s₁ :: r₁, s₂ :: r₂), hbp⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hw_rng, heq⟩⟩)
        have hlt_m : s₁.2 < p ^ (m_in + (j + 1)) := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp (ha.2 s₁ (by simp))).2)
          (le_trans hm_ge_Δ (le_trans (Nat.le_add_right m_in (j + 1)) (Nat.lt_pow_self hp.one_lt).le))
        have hlt_r₁ : odoFollow p m_in w r₁ < p ^ (m_in + j) := by
          simpa [((mem_odoPathsOf _ _ _).mp hr₁).1] using odoFollow_lt_pow hp hw_lt r₁
        have hlt_r₂ : odoFollow p m_in w r₂ < p ^ (m_in + j) := by
          simpa [((mem_odoPathsOf _ _ _).mp hr₂).1] using odoFollow_lt_pow hp hw_lt r₂
        have hex₁ := odoGMap_exists_preimage (M := m_in + (j + 1)) hp hp_odd hord2 (by omega)
          (Finset.mem_product.mp (ha.2 s₁ (by simp))).1 (by simpa [show m_in + (j + 1) - 1 = m_in + j by omega] using hlt_r₁)
        have hex₂ := odoGMap_exists_preimage (M := m_in + (j + 1)) hp hp_odd hord2 (by omega)
          (Finset.mem_product.mp (hb.2 s₂ (by simp))).1 (by simpa [show m_in + (j + 1) - 1 = m_in + j by omega] using hlt_r₂)
        have hs1 := Classical.choose_spec hex₁; have hs2 := Classical.choose_spec hex₂
        have hv_eq : Classical.choose hex₁ = Classical.choose hex₂ := by
          have hl1 : r₁.length + 1 = j + 1 := by simp [((mem_odoPathsOf _ _ _).mp hr₁).1]
          have hl2 : r₂.length + 1 = j + 1 := by simp [((mem_odoPathsOf _ _ _).mp hr₂).1]
          have hu1 : odoFollow p m_in w (s₁ :: r₁) = (Classical.choose hex₁ + p ^ (m_in + (j + 1)) - s₁.2) % p ^ (m_in + (j + 1)) := by
            simp only [odoFollow, hl1, Nat.mod_eq_of_lt hlt_m, dite_eq_left hex₁]
          have hu2 : odoFollow p m_in w (s₂ :: r₂) = (Classical.choose hex₂ + p ^ (m_in + (j + 1)) - s₁.2) % p ^ (m_in + (j + 1)) := by
            simp only [odoFollow, hl2, ← hm_eq, Nat.mod_eq_of_lt hlt_m, dite_eq_left hex₂]
          rw [hu1, hu2] at heq
          have hadd := congrArg (fun z => (z + s₁.2) % p ^ (m_in + (j + 1))) heq
          rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hs1.1, Nat.mod_eq_of_lt hs2.1] at hadd; exact hadd
        have hr0_eq : s₁.1 = s₂.1 := by rw [← hs1.2.2.1, hv_eq, hs2.2.2.1]
        have hp_eq : odoFollow p m_in w r₁ = odoFollow p m_in w r₂ := by rw [← hs1.2.2.2, hv_eq, hs2.2.2.2]
        exact congrArg₂ List.cons (Prod.ext hr0_eq hm_eq) (ih (by omega) hr₁ hr₂ hp_eq)
  exact ⟨w, hw_rng, hinj k le_rfl⟩

end CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoBase

-- APAF Bioinformatics | KrasikovOpenStripMomentsAndSubUnitNoGoBase.lean | Approved | 2026-12-27
