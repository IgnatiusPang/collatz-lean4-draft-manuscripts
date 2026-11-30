import CollatzLean.MGF
import CollatzLean.Blueprint
import CollatzLean.SternBrocotEliahou

namespace CollatzLean

/-!
# Phase 12D: Projective `ℤ₂` Bernstein–Lagarias Conjugacy & Carry-Lyapunov Completion Bridge

Lifts `Parity.lean` and `MGF.lean` (`terras_parity_periodicity`, `terras_parity_injective`,
`terras_parity_surjective`) to the projective limit `ℤ₂ = lim← ℤ / 2^k ℤ` without Mathlib:

1. `TwoAdicInt`: projective systems modulo `2^k`, embedding `TwoAdicInt.ofNat : ℕ → ℤ₂`,
   shortcut operator `shortcut2Adic`, and binary left-shift `shift2Adic`.
2. `parityMap` & `invParityMap`: explicit constructive mutual inverses on `TwoAdicInt`
   (`parityMap_left_inv`, `parityMap_right_inv`), proving **Bernstein–Lagarias Conjugacy**
   `parityMap (shortcut2Adic x) = shift2Adic (parityMap x)`.
3. `CarryLyapunovAt`: formalizes the minimal Carry-Lyapunov descent hypothesis over `[1, 500000]`
   (or any threshold `M`) and proves unconditionally:
   - `lyapunov_500k_implies_collatz : CarryLyapunovAt 500000 → CollatzConjecture`
   - `lyapunov_implies_no_divergent_orbits : (∃ M, CarryLyapunovAt M) → NoDivergentOrbits`
   - `lyapunov_and_no_cycles_imply_collatz : (∃ M, CarryLyapunovAt M) → NoNontrivialCycles → CollatzConjecture`.
-/

/-- Projective `2`-adic integer `ℤ₂` represented as a coherent system modulo `2^k`. -/
structure TwoAdicInt where
  approx : Nat → Nat
  bounded : ∀ k, approx k < 2 ^ k
  coherent : ∀ k, (approx (k + 1)) % 2 ^ k = approx k

theorem TwoAdicInt.ext {x y : TwoAdicInt} (h : ∀ k, x.approx k = y.approx k) : x = y := by
  cases x
  cases y
  simp only [TwoAdicInt.mk.injEq]
  exact funext h

private theorem mod_pow_succ_mod (z k : Nat) : (z % 2 ^ (k + 1)) % 2 ^ k = z % 2 ^ k :=
  Nat.mod_mod_of_dvd z ⟨2, Nat.pow_succ 2 k⟩

private theorem self_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Canonical embedding `ℕ ↪ ℤ₂`. -/
def TwoAdicInt.ofNat (n : Nat) : TwoAdicInt where
  approx k := n % 2 ^ k
  bounded k := Nat.mod_lt n (Nat.pow_pos (by omega))
  coherent k := mod_pow_succ_mod n k

theorem ofNat_injective (m n : Nat) (h : TwoAdicInt.ofNat m = TwoAdicInt.ofNat n) : m = n := by
  let k := Nat.max m n + 1
  have hk : (TwoAdicInt.ofNat m).approx k = (TwoAdicInt.ofNat n).approx k := by
    rw [h]
  simp only [TwoAdicInt.ofNat] at hk
  have hm_lt : m < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_left m n)
    (Nat.lt_of_lt_of_le (self_lt_two_pow (Nat.max m n))
      (by have h1 : Nat.max m n ≤ k := by omega
          have := two_pow_mono_le h1; exact this))
  have hn_lt : n < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_max_right m n)
    (Nat.lt_of_lt_of_le (self_lt_two_pow (Nat.max m n))
      (by have h1 : Nat.max m n ≤ k := by omega
          have := two_pow_mono_le h1; exact this))
  rw [Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hn_lt] at hk
  exact hk

/-- Continuous shortcut Collatz map lifted to `ℤ₂`. -/
def shortcut2Adic (x : TwoAdicInt) : TwoAdicInt where
  approx k := (shortcutStep (x.approx (k + 1))) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  coherent k := by
    have hmod_eq : (x.approx (k + 2)) % 2 ^ (k + 1) = (x.approx (k + 1)) % 2 ^ (k + 1) := by
      rw [Nat.mod_eq_of_lt (x.bounded (k + 1))]
      exact x.coherent (k + 1)
    have hc := shortcutStep_congr_mod_pow k (x.approx (k + 2)) (x.approx (k + 1)) hmod_eq
    rw [mod_pow_succ_mod]
    exact hc.2

def iterShortcut2Adic : Nat → TwoAdicInt → TwoAdicInt
  | 0, x => x
  | t + 1, x => iterShortcut2Adic t (shortcut2Adic x)

theorem shortcut2Adic_ofNat (n : Nat) :
    shortcut2Adic (TwoAdicInt.ofNat n) = TwoAdicInt.ofNat (shortcutStep n) := by
  apply TwoAdicInt.ext
  intro k
  simp only [shortcut2Adic, TwoAdicInt.ofNat]
  exact (shortcutStep_congr_mod_pow k (n % 2 ^ (k + 1)) n (Nat.mod_mod n (2 ^ (k + 1)))).2

/-- Continuous `2`-adic left shift `y ↦ (y - (y % 2)) / 2` on `ℤ₂`. -/
def shift2Adic (y : TwoAdicInt) : TwoAdicInt where
  approx k := y.approx (k + 1) / 2
  bounded k := by
    have hb := y.bounded (k + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  coherent k := by
    have hb := y.bounded (k + 2)
    have hcoh := y.coherent (k + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdm := Nat.div_add_mod (y.approx (k + 2)) (2 ^ (k + 1))
    have hdiv_step : y.approx (k + 2) / 2 =
        2 ^ k * (y.approx (k + 2) / 2 ^ (k + 1)) + (y.approx (k + 1)) / 2 := by
      have hz : y.approx (k + 2) = 2 * (2 ^ k * (y.approx (k + 2) / 2 ^ (k + 1))) + y.approx (k + 1) := by
        calc
          y.approx (k + 2)
              = 2 ^ (k + 1) * (y.approx (k + 2) / 2 ^ (k + 1)) + y.approx (k + 2) % 2 ^ (k + 1) := hdm.symm
          _ = (2 * 2 ^ k) * (y.approx (k + 2) / 2 ^ (k + 1)) + y.approx (k + 2) % 2 ^ (k + 1) := by
                rw [hpow]
          _ = (2 * 2 ^ k) * (y.approx (k + 2) / 2 ^ (k + 1)) + y.approx (k + 1) := by rw [hcoh]
          _ = 2 * (2 ^ k * (y.approx (k + 2) / 2 ^ (k + 1))) + y.approx (k + 1) := by
                rw [Nat.mul_assoc 2 (2 ^ k)]
      omega
    have hlt : y.approx (k + 1) / 2 < 2 ^ k := by
      have hb1 := y.bounded (k + 1)
      omega
    rw [hdiv_step, Nat.add_comm, Nat.mul_comm (2 ^ k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

def iterShift2Adic : Nat → TwoAdicInt → TwoAdicInt
  | 0, y => y
  | t + 1, y => iterShift2Adic t (shift2Adic y)

/-- Encode a bit-vector (`List Bool`, LSB first) into a natural number `< 2 ^ bs.length`. -/
def encodeBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * encodeBits bs

/-- Decode the lowest `k` bits of `y` into a `List Bool` of length `k`. -/
def decodeBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, y => (y % 2 == 1) :: decodeBits k (y / 2)

theorem encodeBits_lt (bs : List Bool) : encodeBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [encodeBits, List.length_cons]
    rw [Nat.pow_succ, Nat.mul_comm]
    cases b <;> simp <;> omega

theorem encodeBits_snoc (bs : List Bool) (b : Bool) :
    encodeBits (bs ++ [b]) = encodeBits bs + (if b then 1 else 0) * 2 ^ bs.length := by
  induction bs with
  | nil =>
    cases b <;> rfl
  | cons a bs ih =>
    simp only [List.cons_append, encodeBits, List.length_cons, ih]
    rw [Nat.pow_succ]
    cases a <;> cases b <;> simp <;> omega

theorem decodeBits_encodeBits (bs : List Bool) :
    decodeBits bs.length (encodeBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, decodeBits, encodeBits]
    have hdiv : ((if b then 1 else 0) + 2 * encodeBits bs) / 2 = encodeBits bs := by
      cases b <;> simp <;> omega
    have hmod : (((if b then 1 else 0) + 2 * encodeBits bs) % 2 == 1) = b := by
      cases b <;> simp <;> omega
    rw [hdiv, hmod, ih]

/-- Bernstein–Lagarias parity-vector map `Φ : ℤ₂ → ℤ₂`. -/
def parityMap (x : TwoAdicInt) : TwoAdicInt where
  approx k := encodeBits (parityVec k (x.approx k))
  bounded k := by
    have h := encodeBits_lt (parityVec k (x.approx k))
    rw [parityVec_length] at h
    exact h
  coherent k := by
    have hcoh : (x.approx (k + 1)) % 2 ^ k = (x.approx k) % 2 ^ k := by
      rw [x.coherent k, Nat.mod_eq_of_lt (x.bounded k)]
    have hpref : parityVec k (x.approx (k + 1)) = parityVec k (x.approx k) :=
      terras_parity_periodicity k (x.approx (k + 1)) (x.approx k) hcoh
    rw [parityVec_snoc, hpref, encodeBits_snoc, parityVec_length]
    rw [Nat.add_mul_mod_self_right]
    have hlt : encodeBits (parityVec k (x.approx k)) < 2 ^ k := by
      have h := encodeBits_lt (parityVec k (x.approx k))
      rw [parityVec_length] at h
      exact h
    exact Nat.mod_eq_of_lt hlt

private def invParityStep (k n : Nat) (b : Bool) : Nat :=
  if ((iterShortcut k n) % 2 == 1) == b then n else n + 2 ^ k

private def invParityAt (y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => invParityStep k (invParityAt y k) ((y (k + 1) / 2 ^ k) % 2 == 1)

private theorem invParityAt_bounded (y : Nat → Nat) (k : Nat) : invParityAt y k < 2 ^ k := by
  induction k with
  | zero => simp [invParityAt]
  | succ k ih =>
    simp only [invParityAt, invParityStep]
    rw [Nat.pow_succ, Nat.mul_comm]
    split <;> omega

private theorem invParityAt_coherent (y : Nat → Nat) (k : Nat) :
    (invParityAt y (k + 1)) % 2 ^ k = invParityAt y k := by
  simp only [invParityAt, invParityStep]
  split
  · exact Nat.mod_eq_of_lt (invParityAt_bounded y k)
  · have hadd : invParityAt y k + 2 ^ k = invParityAt y k + 1 * 2 ^ k := by omega
    rw [hadd, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (invParityAt_bounded y k)

/-- Explicit constructive inverse `Φ⁻¹ : ℤ₂ → ℤ₂` building the unique `2`-adic residue
    bit by bit via Terras's opposite-parity shift lemma. -/
def invParityMap (y : TwoAdicInt) : TwoAdicInt where
  approx := invParityAt y.approx
  bounded := invParityAt_bounded y.approx
  coherent := invParityAt_coherent y.approx

private theorem bool_flip_eq (a b : Bool) (h : ¬((a == b) = true)) : (!a) = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem parityVec_invParityAt (y : TwoAdicInt) (k : Nat) :
    encodeBits (parityVec k (invParityAt y.approx k)) = y.approx k := by
  induction k with
  | zero =>
    have hb := y.bounded 0
    have hz : 2 ^ 0 = 1 := rfl
    rw [hz] at hb
    simp [parityVec, encodeBits]
    omega
  | succ k ih =>
    let n := invParityAt y.approx k
    let b := ((y.approx (k + 1) / 2 ^ k) % 2 == 1)
    let n' := invParityAt y.approx (k + 1)
    have hn'_coh : n' % 2 ^ k = n % 2 ^ k := by
      rw [invParityAt_coherent y.approx k, Nat.mod_eq_of_lt (invParityAt_bounded y.approx k)]
    have hpref : parityVec k n' = parityVec k n :=
      terras_parity_periodicity k n' n hn'_coh
    have hlast : ((iterShortcut k n') % 2 == 1) = b := by
      change ((iterShortcut k (invParityStep k n b)) % 2 == 1) = b
      unfold invParityStep
      split
      · rename_i hmatch
        exact beq_iff_eq.mp hmatch
      · rename_i hdiff
        have hopp := iterShortcut_shift_pow_mod_two k n
        rw [hopp]
        have hflip : ((1 - iterShortcut k n % 2) % 2 == 1) = !((iterShortcut k n % 2 == 1)) := by
          rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with hm | hm <;> rw [hm] <;> rfl
        have h1eq : (1 - iterShortcut k n % 2) % 2 = 1 - iterShortcut k n % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with hm | hm <;> rw [hm] <;> rfl
        rw [← h1eq, hflip]
        exact bool_flip_eq ((iterShortcut k n) % 2 == 1) b hdiff
    rw [parityVec_snoc, hpref, hlast, encodeBits_snoc, parityVec_length, ih]
    have hq_lt : y.approx (k + 1) / 2 ^ k < 2 := by
      have hb := y.bounded (k + 1)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hpow] at hb
      exact Nat.div_lt_of_lt_mul hb
    have hdm := Nat.div_add_mod (y.approx (k + 1)) (2 ^ k)
    have hcoh := y.coherent k
    rw [hcoh] at hdm
    have hbit : (if b then 1 else 0) = y.approx (k + 1) / 2 ^ k := by
      rcases Nat.lt_or_ge (y.approx (k + 1) / 2 ^ k) 1 with hq0 | hq1
      · have h0 : y.approx (k + 1) / 2 ^ k = 0 := Nat.lt_one_iff.mp hq0
        simp [b, h0]
      · have h1 : y.approx (k + 1) / 2 ^ k = 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ hq_lt) hq1
        simp [b, h1]
    rw [hbit, Nat.mul_comm (y.approx (k + 1) / 2 ^ k) (2 ^ k), Nat.add_comm]
    exact hdm

/-- Right inverse identity: `parityMap (invParityMap y) = y` for every `y ∈ ℤ₂`. -/
theorem parityMap_right_inv (y : TwoAdicInt) : parityMap (invParityMap y) = y := by
  apply TwoAdicInt.ext
  intro k
  exact parityVec_invParityAt y k

/-- Left inverse identity: `invParityMap (parityMap x) = x` for every `x ∈ ℤ₂`. -/
theorem parityMap_left_inv (x : TwoAdicInt) : invParityMap (parityMap x) = x := by
  apply TwoAdicInt.ext
  intro k
  let y := parityMap x
  let z := invParityMap y
  have hyz : parityMap z = y := parityMap_right_inv y
  have heq_approx : (parityMap z).approx k = (parityMap x).approx k := by rw [hyz]
  simp only [parityMap] at heq_approx
  have hdec :
      decodeBits (parityVec k (z.approx k)).length (encodeBits (parityVec k (z.approx k))) =
        decodeBits (parityVec k (x.approx k)).length (encodeBits (parityVec k (x.approx k))) := by
    rw [parityVec_length, parityVec_length, heq_approx]
  rw [decodeBits_encodeBits, decodeBits_encodeBits] at hdec
  exact terras_parity_injective k (z.approx k) (x.approx k) (z.bounded k) (x.bounded k) hdec

/-- Bernstein–Lagarias Shift Conjugacy Theorem over `ℤ₂`:
    the compressed shortcut Collatz map is topologically conjugate via `parityMap`
    to the binary left-shift `shift2Adic`. -/
theorem bernstein_lagarias_conjugacy (x : TwoAdicInt) :
    parityMap (shortcut2Adic x) = shift2Adic (parityMap x) := by
  apply TwoAdicInt.ext
  intro k
  simp only [parityMap, shortcut2Adic, shift2Adic]
  have hper : parityVec k ((shortcutStep (x.approx (k + 1))) % 2 ^ k) =
      parityVec k (shortcutStep (x.approx (k + 1))) :=
    terras_parity_periodicity k _ _ (Nat.mod_mod _ _)
  have hpv : parityVec (k + 1) (x.approx (k + 1)) =
      ((x.approx (k + 1)) % 2 == 1) :: parityVec k (shortcutStep (x.approx (k + 1))) := rfl
  rw [hper, hpv, encodeBits]
  cases ((x.approx (k + 1)) % 2 == 1) <;> simp <;> omega

theorem bernstein_lagarias_iter_conjugacy (t : Nat) (x : TwoAdicInt) :
    parityMap (iterShortcut2Adic t x) = iterShift2Adic t (parityMap x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [iterShortcut2Adic, iterShift2Adic]
    rw [ih (shortcut2Adic x), bernstein_lagarias_conjugacy]

/-- Open Carry-Lyapunov Hypothesis at core radius `M`:
    existence of an integer potential `E : ℕ → ℕ` and adaptive step count `K : ℕ → ℕ`
    strictly decreasing `E` along orbits above `M`. -/
def CarryLyapunovAt (M : Nat) : Prop :=
  ∃ (E K : Nat → Nat), ∀ n, M < n → 1 ≤ K n ∧ E (iterCollatz (K n) n) < E n

private theorem lyapunov_reaches_core_from (M : Nat) (E K : Nat → Nat)
    (hdrop : ∀ n, M < n → 1 ≤ K n ∧ E (iterCollatz (K n) n) < E n) :
    ∀ n, 1 ≤ n → ∃ k, 1 ≤ iterCollatz k n ∧ iterCollatz k n ≤ M := by
  intro n hn
  have aux : ∀ e m, 1 ≤ m → E m ≤ e → ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ M := by
    intro e
    refine Nat.strongRecOn (motive := fun e => ∀ m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ M) e ?_
    intro e ih m hm he
    rcases Nat.lt_or_ge M m with hm_gt | hm_le
    · obtain ⟨hk_pos, hEd⟩ := hdrop m hm_gt
      have hm'_pos : 1 ≤ iterCollatz (K m) m := iterCollatz_pos (K m) m hm
      obtain ⟨k', hk1, hk2⟩ := ih (E (iterCollatz (K m) m)) (by omega)
        (iterCollatz (K m) m) hm'_pos (Nat.le_refl _)
      exact ⟨K m + k', by rw [iterCollatz_add]; exact hk1, by rw [iterCollatz_add]; exact hk2⟩
    · exact ⟨0, hm, hm_le⟩
  exact aux (E n) n hn (Nat.le_refl _)

/-- Conditional Core Completion Theorem at `M = 500,000`:
    any strict Carry-Lyapunov potential reducing all integers above `500,000` implies the
    unconditional global `CollatzConjecture`. -/
theorem lyapunov_500k_implies_collatz (hL : CarryLyapunovAt 500000) : CollatzConjecture := by
  obtain ⟨E, K, hdrop⟩ := hL
  intro n hn
  obtain ⟨k1, hk1_pos, hk1_le⟩ := lyapunov_reaches_core_from 500000 E K hdrop n hn
  obtain ⟨k2, hk2⟩ := collatz_verified_up_to_500000 (iterCollatz k1 n) hk1_pos hk1_le
  exact ⟨k1 + k2, by rw [iterCollatz_add]; exact hk2⟩

private theorem core_return_from (M : Nat) (hLM : CarryLyapunovAt M) (m : Nat) (hm : 1 ≤ m) :
    ∃ r, 1 ≤ r ∧ iterCollatz r m ≤ M := by
  obtain ⟨E, K, hdrop⟩ := hLM
  have hm1 : 1 ≤ collatzStep m := collatzStep_pos m hm
  obtain ⟨k, _, hk_le⟩ := lyapunov_reaches_core_from M E K hdrop (collatzStep m) hm1
  refine ⟨1 + k, by omega, ?_⟩
  rw [iterCollatz_add]
  exact hk_le

private theorem uniform_core_return_bound (M : Nat) (hLM : CarryLyapunovAt M) (u : Nat) :
    ∃ B, ∀ m, 1 ≤ m → m ≤ u → ∃ r, 1 ≤ r ∧ iterCollatz r m ≤ M ∧ prefixMax m r ≤ B := by
  induction u with
  | zero => exact ⟨0, by intro m hm0 hm; omega⟩
  | succ u ih =>
    obtain ⟨B0, hB0⟩ := ih
    obtain ⟨ru, hru_pos, hru_le⟩ := core_return_from M hLM (u + 1) (by omega)
    refine ⟨Nat.max B0 (prefixMax (u + 1) ru), ?_⟩
    intro m hm1 hmu
    rcases Nat.lt_or_ge m (u + 1) with hlt | hge
    · obtain ⟨r, hr1, hr2, hr3⟩ := hB0 m hm1 (by omega)
      exact ⟨r, hr1, hr2, Nat.le_trans hr3 (Nat.le_max_left _ _)⟩
    · have heq : m = u + 1 := by omega
      rw [heq]
      exact ⟨ru, hru_pos, hru_le, Nat.le_max_right _ _⟩

/-- Carry-Lyapunov No-Divergence Bridge:
    any Carry-Lyapunov potential above any radius `M` forces `NoDivergentOrbits`. -/
theorem lyapunov_implies_no_divergent_orbits (hL : ∃ M, CarryLyapunovAt M) :
    NoDivergentOrbits := by
  obtain ⟨M, hLM⟩ := hL
  obtain ⟨Bcore, hcore⟩ := uniform_core_return_bound M hLM M
  have hcore_bound : ∀ k m, 1 ≤ m → m ≤ M → iterCollatz k m ≤ Bcore := by
    intro k
    refine Nat.strongRecOn (motive := fun k => ∀ m, 1 ≤ m → m ≤ M → iterCollatz k m ≤ Bcore) k ?_
    intro k ih m hm1 hmM
    obtain ⟨r, hr_pos, hr_le, hr_B⟩ := hcore m hm1 hmM
    rcases Nat.lt_or_ge r k with hkr | hkr
    · let k' := k - r
      have hsplit : k = r + k' := by omega
      have hk'_lt : k' < k := by omega
      have hm'_pos : 1 ≤ iterCollatz r m := iterCollatz_pos r m hm1
      rw [hsplit, iterCollatz_add]
      exact ih k' hk'_lt (iterCollatz r m) hm'_pos hr_le
    · exact Nat.le_trans (iterCollatz_le_prefixMax m r k hkr) hr_B
  obtain ⟨E, K, hdrop⟩ := hLM
  intro n hn
  obtain ⟨k0, hk0_pos, hk0_le⟩ := lyapunov_reaches_core_from M E K hdrop n hn
  refine ⟨Nat.max (prefixMax n k0) Bcore, ?_⟩
  intro k
  rcases Nat.lt_or_ge k0 k with hkk0 | hkk0
  · have hsplit : k = k0 + (k - k0) := by omega
    rw [hsplit, iterCollatz_add]
    exact Nat.le_trans (hcore_bound (k - k0) (iterCollatz k0 n) hk0_pos hk0_le) (Nat.le_max_right _ _)
  · exact Nat.le_trans (iterCollatz_le_prefixMax n k0 k hkk0) (Nat.le_max_left _ _)

/-- End-to-end Global Dichotomy Bridge:
    `CarryLyapunov` + `NoNontrivialCycles` implies the complete `CollatzConjecture`. -/
theorem lyapunov_and_no_cycles_imply_collatz
    (hL : ∃ M, CarryLyapunovAt M) (hC : NoNontrivialCycles) : CollatzConjecture :=
  collatz_from_two_pillars (lyapunov_implies_no_divergent_orbits hL) hC

end CollatzLean
