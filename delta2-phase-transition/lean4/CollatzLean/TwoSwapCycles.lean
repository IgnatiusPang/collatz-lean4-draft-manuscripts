import CollatzLean.ChristoffelCycles
import CollatzLean.EffectiveMeasureHierarchy
import CollatzLean.StreamSieve134MB

/-!
# Phase 49: Universal Two-Swap Exclusion & Quasi-Balanced `k`-Swap Cycle Bounds

Extends Phase 48 (`CollatzLean/ChristoffelCycles.lean`, single adjacent transposition `k = 1`)
along two orthogonal directions inside pure Mathlib-free core Lean 4:

1. **2-Adic Böhm–Sontacchi Injectivity (`shortcutWordDrift_mod_two_pow_inj`):**
   For any two words `u, v : List Bool` of the same length `S` and weight `shortcutOnes u = shortcutOnes v`,
   `shortcutWordDrift u % 2^S = shortcutWordDrift v % 2^S → u = v`. In particular, distinct cyclic
   shifts of any parity word ALWAYS satisfy `natDist (shortcutWordDrift u') (shortcutWordDrift u) ≥ 1`,
   ruling out zero-sum cancellation for ANY swap count `k ≥ 1`.
2. **Result A — Universal Zero-Balance Two-Swap Exclusion (`scaledRhinForm_implies_no_two_swap_cycles`):**
   If two cyclic shifts `w` and `rotateWordLeft r w` of an `S`-periodic shortcut cycle (`x ≥ 1`)
   differ by **two** disjoint adjacent transpositions `10 <-> 01` (`CircularTwoSwap`), rotating the
   cut into the longer circular arc reduces the cycle divisibility to
   `(2^S - 3^A) ∣ (2^Δb ± 3^Δj)` with `1 ≤ Δj < Δb ≤ S / 2`. Combining the Phase 47 shortcut
   period floor `24,727 ≤ S` (`shortcut_cycle_min_period_24727`) with `ScaledRhinForm23` (`(4/3)^(S/2)`
   dominance over `K * S^κ + 1`), every nontrivial 2-swap cycle is excluded with **zero** balance
   assumption.
3. **Result B — Quasi-Balanced `k`-Swap Exclusion (`scaledRhinForm_implies_no_quasi_balanced_k_swap_cycles`):**
   If `w` has circular factor discrepancy `≤ D₀` (`HasWordDiscrepancy D₀ w`) and admits a cyclic
   shift differing by `k ≥ 1` disjoint adjacent transpositions (`CircularKSwapBlocks k w w'`),
   placing the cut in a longest circular gap (`≥ S / k`) forces `2^((S + k - 1) / k) ≤ k * 3^D₀ * (K * S^κ + 1)`,
   excluding all such cycles whenever `86 * bitLen S + 2 * D₀ + 393 ≤ S / k`.
-/

namespace CollatzLean

/-! ### Part 1: 2-Adic Böhm–Sontacchi `C(w) mod 2^S` Injectivity -/

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  omega

theorem natDist_le_add (a b : Nat) : natDist a b ≤ a + b := by
  unfold natDist
  omega

theorem natDist_dvd_iff_mod_eq {m : Nat} (_hm : 0 < m) (a b : Nat) :
    m ∣ natDist a b ↔ a % m = b % m := by
  constructor
  · intro hd
    rcases hd with ⟨q, hq⟩
    unfold natDist at hq
    rcases Nat.le_total a b with h | h
    · have hb : b = a + m * q := by omega
      rw [hb, Nat.add_mul_mod_self_left]
    · have ha : a = b + m * q := by omega
      rw [ha, Nat.add_mul_mod_self_left]
  · intro hmod
    have ha := Nat.div_add_mod a m
    have hb := Nat.div_add_mod b m
    unfold natDist
    rcases Nat.le_total a b with h | h
    · refine ⟨b / m - a / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    · refine ⟨a / m - b / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega

private theorem three_pow_mod_two_one (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem shortcutWordDrift_mod_two (b : Bool) (bs : List Bool) :
    shortcutWordDrift (b :: bs) % 2 = if b then 1 else 0 := by
  cases b with
  | false =>
    simp only [shortcutWordDrift, Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    simp only [shortcutWordDrift, ↓reduceIte]
    have h3 := three_pow_mod_two_one (shortcutOnes bs)
    omega

private theorem natDist_add_mul_two (c x y : Nat) :
    natDist (c + 2 * x) (c + 2 * y) = 2 * natDist x y := by
  unfold natDist
  omega

private theorem dvd_natDist_of_lt_add {k m a b : Nat} (hd : m ∣ natDist a b) :
    ∀ c, c = k → natDist a b = m * ((natDist a b) / m) := by
  intro _ _; exact (Nat.mul_div_cancel' hd).symm

/-- **2-Adic Böhm–Sontacchi Injectivity:** for fixed length `S` and weight `A = shortcutOnes`,
    `shortcutWordDrift w % 2^S` uniquely determines `w : List Bool`. -/
theorem shortcutWordDrift_mod_two_pow_inj :
    ∀ (S : Nat) (u v : List Bool),
      u.length = S →
      v.length = S →
      shortcutOnes u = shortcutOnes v →
      shortcutWordDrift u % 2 ^ S = shortcutWordDrift v % 2 ^ S →
      u = v := by
  intro S
  induction S with
  | zero =>
    intro u v hu hv _ _
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => simp at hv
    | cons _ _ => simp at hu
  | succ S ih =>
    intro u v hu hv hones hmod
    cases u with
    | nil => simp at hu
    | cons b1 u' =>
      cases v with
      | nil => simp at hv
      | cons b2 v' =>
        have hu' : u'.length = S := by simp at hu; exact hu
        have hv' : v'.length = S := by simp at hv; exact hv
        have hdvd_full : 2 ^ (S + 1) ∣ natDist (shortcutWordDrift (b1 :: u')) (shortcutWordDrift (b2 :: v')) :=
          (natDist_dvd_iff_mod_eq (one_le_pow_pos 2 (S + 1) (by decide)) _ _).mpr hmod
        have h2dvd : 2 ∣ 2 ^ (S + 1) := ⟨2 ^ S, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        have hmod2 : shortcutWordDrift (b1 :: u') % 2 = shortcutWordDrift (b2 :: v') % 2 :=
          (natDist_dvd_iff_mod_eq (by decide : 0 < 2) _ _).mp (Nat.dvd_trans h2dvd hdvd_full)
        rw [shortcutWordDrift_mod_two, shortcutWordDrift_mod_two] at hmod2
        have hb_eq : b1 = b2 := by
          cases b1 <;> cases b2 <;> simp at hmod2 ⊢
        subst hb_eq
        have hones' : shortcutOnes u' = shortcutOnes v' := by
          simp only [shortcutOnes] at hones
          omega
        have hd_step : natDist (shortcutWordDrift (b1 :: u')) (shortcutWordDrift (b1 :: v')) =
            2 * natDist (shortcutWordDrift u') (shortcutWordDrift v') := by
          cases b1 with
          | false =>
            simp only [shortcutWordDrift]
            have := natDist_add_mul_two 0 (shortcutWordDrift u') (shortcutWordDrift v')
            simpa using this
          | true =>
            simp only [shortcutWordDrift]
            rw [hones']
            exact natDist_add_mul_two (3 ^ shortcutOnes v') (shortcutWordDrift u') (shortcutWordDrift v')
        rw [hd_step, Nat.pow_succ, Nat.mul_comm (2 ^ S) 2] at hdvd_full
        have hdvd_tail : 2 ^ S ∣ natDist (shortcutWordDrift u') (shortcutWordDrift v') :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_full
        have hmod_tail : shortcutWordDrift u' % 2 ^ S = shortcutWordDrift v' % 2 ^ S :=
          (natDist_dvd_iff_mod_eq (one_le_pow_pos 2 S (by decide)) _ _).mp hdvd_tail
        have htail_eq : u' = v' := ih u' v' hu' hv' hones' hmod_tail
        rw [htail_eq]

/-- Distinct words of the same length and weight never suffer zero-sum cancellation in `shortcutWordDrift`. -/
theorem shortcutWordDrift_natDist_pos_of_ne {u v : List Bool}
    (hlen : u.length = v.length) (hones : shortcutOnes u = shortcutOnes v) (hne : u ≠ v) :
    1 ≤ natDist (shortcutWordDrift u) (shortcutWordDrift v) := by
  rcases Nat.eq_zero_or_pos (natDist (shortcutWordDrift u) (shortcutWordDrift v)) with h0 | hpos
  · exfalso
    have heq : shortcutWordDrift u = shortcutWordDrift v := (natDist_eq_zero_iff _ _).mp h0
    have hmod : shortcutWordDrift u % 2 ^ u.length = shortcutWordDrift v % 2 ^ u.length := by
      rw [heq]
    exact hne (shortcutWordDrift_mod_two_pow_inj u.length u v rfl hlen.symm hones hmod)
  · exact hpos

/-! ### Part 2: Word Indexing, Disjoint Two-Swap Pillai Formula & Circular Arc Cut Rotation -/

/-- Total 0-indexed bit lookup on `List Bool`, defaulting to `false` out of bounds. -/
def wordAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => wordAt bs i

theorem wordAt_append_lt {u v : List Bool} {i : Nat} (hi : i < u.length) :
    wordAt (u ++ v) i = wordAt u i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, wordAt]
      exact ih (by simp at hi; omega)

theorem wordAt_append_ge {u v : List Bool} {i : Nat} (hi : u.length ≤ i) :
    wordAt (u ++ v) i = wordAt v (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, wordAt, List.length_cons]
      have hsub : i + 1 - (bs.length + 1) = i - bs.length := by omega
      rw [hsub]
      exact ih (by simp at hi; omega)

theorem list_eq_of_wordAt_eq :
    ∀ (u v : List Bool), u.length = v.length →
      (∀ i, i < u.length → wordAt u i = wordAt v i) → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hv _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hv
  | cons b1 u' ih =>
    intro v hv hbit
    cases v with
    | nil => simp at hv
    | cons b2 v' =>
      have h0 : b1 = b2 := hbit 0 (by simp)
      have htail : u' = v' := ih v' (by simp at hv; exact hv) (fun i hi => by
        have := hbit (i + 1) (by simp; omega)
        exact this)
      rw [h0, htail]

theorem wordAt_take {w : List Bool} {n i : Nat} (hi : i < n) :
    wordAt (w.take n) i = wordAt w i := by
  induction w generalizing n i with
  | nil => simp [wordAt]
  | cons b bs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.take_succ_cons, wordAt]
        exact ih (by omega)

theorem wordAt_drop (w : List Bool) (n i : Nat) :
    wordAt (w.drop n) i = wordAt w (n + i) := by
  induction w generalizing n i with
  | nil => simp [wordAt]
  | cons b bs ih =>
    cases n with
    | zero => simp only [List.drop_zero, Nat.zero_add]
    | succ n =>
      simp only [List.drop_succ_cons]
      rw [ih n i, show n + 1 + i = (n + i) + 1 by omega, wordAt]

theorem rotateWordLeft1_length (w : List Bool) : (rotateWordLeft1 w).length = w.length := by
  cases w with
  | nil => rfl
  | cons b bs => simp [rotateWordLeft1]

theorem rotateWordLeft_length (r : Nat) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [rotateWordLeft, ih, rotateWordLeft1_length]

theorem wordAt_rotateWordLeft1 {w : List Bool} {i : Nat} (hi : i < w.length) :
    wordAt (rotateWordLeft1 w) i = wordAt w ((i + 1) % w.length) := by
  cases w with
  | nil => simp at hi
  | cons b bs =>
    simp only [List.length_cons] at hi ⊢
    simp only [rotateWordLeft1]
    rcases Nat.lt_or_ge i bs.length with hlt | hge
    · have hmod : (i + 1) % (bs.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [wordAt_append_lt hlt, hmod, wordAt]
    · have hi_eq : i = bs.length := by omega
      subst hi_eq
      have hmod : (bs.length + 1) % (bs.length + 1) = 0 := Nat.mod_self _
      rw [wordAt_append_ge (Nat.le_refl _), Nat.sub_self, hmod]
      rfl

theorem wordAt_rotateWordLeft (r : Nat) {w : List Bool} {i : Nat} (hi : i < w.length) :
    wordAt (rotateWordLeft r w) i = wordAt w ((i + r) % w.length) := by
  induction r generalizing w i with
  | zero =>
    simp only [rotateWordLeft, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ r ih =>
    have hw_pos : 0 < w.length := by omega
    have hlen1 : (rotateWordLeft1 w).length = w.length := rotateWordLeft1_length w
    rw [rotateWordLeft, ih (by rw [hlen1]; exact hi), hlen1, wordAt_rotateWordLeft1 (Nat.mod_lt _ hw_pos)]
    have hmod_eq : ((i + r) % w.length + 1) % w.length = (i + (r + 1)) % w.length := by
      have h1 : (i + r) % w.length + 1 = i + (r + 1) - w.length * ((i + r) / w.length) := by
        have hdm := Nat.div_add_mod (i + r) w.length
        omega
      have h2 : i + (r + 1) = (i + r) % w.length + 1 + w.length * ((i + r) / w.length) := by
        have hdm := Nat.div_add_mod (i + r) w.length
        omega
      rw [h2, Nat.mul_comm w.length _, Nat.add_mul_mod_self_right]
    rw [hmod_eq]

private theorem rotateWordLeft1_rotateWordLeft (r : Nat) (w : List Bool) :
    rotateWordLeft1 (rotateWordLeft r w) = rotateWordLeft r (rotateWordLeft1 w) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft]
    exact ih (rotateWordLeft1 w)

theorem rotateWordLeft_add (r1 r2 : Nat) (w : List Bool) :
    rotateWordLeft (r1 + r2) w = rotateWordLeft r1 (rotateWordLeft r2 w) := by
  induction r1 generalizing w with
  | zero => simp [rotateWordLeft]
  | succ r1 ih =>
    rw [Nat.add_right_comm, rotateWordLeft, rotateWordLeft, ih, rotateWordLeft1_rotateWordLeft]

theorem shortcutOnes_le_length (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp [shortcutOnes] <;> omega

/-- Two length-2 Boolean blocks differ by a single adjacent transposition `10 <-> 01`. -/
def IsAdjSwapPair (p q : Bool × Bool) : Prop :=
  (p = (true, false) ∧ q = (false, true)) ∨ (p = (false, true) ∧ q = (true, false))

theorem isAdjSwapPair_swapOnes {p q : Bool × Bool} (h : IsAdjSwapPair p q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    ((if p.1 then 1 else 0) + (if p.2 then 1 else 0) = 1) ∧
    ((if q.1 then 1 else 0) + (if q.2 then 1 else 0) = 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Non-wrapping two-swap configuration normalized so the first swap sits at indices `0, 1`
    and the second sits at indices `Δb, Δb + 1` (`Δb = 2 + mid.length`). -/
def NonWrappingTwoSwapAtHead (Δb : Nat) (u u' : List Bool) : Prop :=
  ∃ x0 x1 x0' x1' y0 y1 y0' y1' : Bool, ∃ mid suf : List Bool,
    IsAdjSwapPair (x0, x1) (x0', x1') ∧
    IsAdjSwapPair (y0, y1) (y0', y1') ∧
    Δb = 2 + mid.length ∧
    u = [x0, x1] ++ mid ++ [y0, y1] ++ suf ∧
    u' = [x0', x1'] ++ mid ++ [y0', y1'] ++ suf

private theorem swapBlock_drift_formula (a0 a1 b0 b1 : Bool) (mid suf : List Bool)
    (ha : a0 = true ∧ a1 = false ∨ a0 = false ∧ a1 = true)
    (hb : b0 = true ∧ b1 = false ∨ b0 = false ∧ b1 = true) :
    let r2 := shortcutOnes suf
    let Δj := 1 + shortcutOnes mid
    let Δb := 2 + mid.length
    let K := 4 * (3 ^ (1 + r2) * shortcutWordDrift mid) +
             3 ^ r2 * 2 ^ Δb +
             4 * 2 ^ Δb * shortcutWordDrift suf +
             3 ^ (Δj + r2)
    shortcutWordDrift ([a0, a1] ++ mid ++ [b0, b1] ++ suf) =
      K + 3 ^ r2 * ((if a0 then 0 else 3 ^ Δj) + (if b0 then 0 else 2 ^ Δb)) := by
  intro r2 Δj Δb K
  have hysuf : shortcutOnes ([b0, b1] ++ suf) = 1 + r2 ∧
      shortcutWordDrift ([b0, b1] ++ suf) =
        3 ^ r2 + 4 * shortcutWordDrift suf + (if b0 then 0 else 3 ^ r2) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [shortcutOnes, shortcutWordDrift, r2, Nat.mul_add] <;> omega
  have hmid_len : ([a0, a1] ++ mid).length = Δb := by simp [Δb]; omega
  have ha_dr : shortcutWordDrift [a0, a1] = if a0 then 1 else 2 := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h_assoc : [a0, a1] ++ mid ++ [b0, b1] ++ suf = ([a0, a1] ++ mid) ++ ([b0, b1] ++ suf) := by
    simp [List.append_assoc]
  rw [h_assoc, shortcutWordDrift_append, hysuf.1, hysuf.2, shortcutWordDrift_append,
    ha_dr, hmid_len]
  have hpow3_mid : 3 ^ (1 + r2) * 3 ^ shortcutOnes mid = 3 ^ (Δj + r2) := by
    rw [← Nat.pow_add]
    congr 1
    dsimp [Δj]
    omega
  have hpow3_eq : 3 ^ (1 + r2) * (if a0 then 1 else 2) =
      3 ^ (1 + r2) + (if a0 then 0 else 3 ^ (1 + r2)) := by
    cases a0 <;> simp <;> omega
  have h_reorg1 :
      3 ^ (1 + r2) * (3 ^ shortcutOnes mid * (if a0 then 1 else 2) + 2 ^ ([a0, a1] : List Bool).length * shortcutWordDrift mid) =
      3 ^ (Δj + r2) + 4 * (3 ^ (1 + r2) * shortcutWordDrift mid) +
        (if a0 then 0 else 3 ^ (Δj + r2)) := by
    rw [Nat.mul_add]
    have hlen2 : ([a0, a1] : List Bool).length = 2 := rfl
    rw [hlen2]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    have ht1 : 3 ^ (1 + r2) * (3 ^ shortcutOnes mid * (if a0 then 1 else 2)) =
        3 ^ (Δj + r2) + (if a0 then 0 else 3 ^ (Δj + r2)) := by
      rw [← Nat.mul_assoc, hpow3_mid]
      cases a0 <;> simp <;> omega
    have ht2 : 3 ^ (1 + r2) * (4 * shortcutWordDrift mid) = 4 * (3 ^ (1 + r2) * shortcutWordDrift mid) := by
      rw [Nat.mul_left_comm]
    rw [ht1, ht2]
    omega
  have h_reorg2 :
      2 ^ Δb * (3 ^ r2 + 4 * shortcutWordDrift suf + (if b0 then 0 else 3 ^ r2)) =
      3 ^ r2 * 2 ^ Δb + 4 * 2 ^ Δb * shortcutWordDrift suf +
        (if b0 then 0 else 3 ^ r2 * 2 ^ Δb) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ Δb) (3 ^ r2)]
    have hmul4 : 2 ^ Δb * (4 * shortcutWordDrift suf) = 4 * 2 ^ Δb * shortcutWordDrift suf := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    have hite : 2 ^ Δb * (if b0 then 0 else 3 ^ r2) = if b0 then 0 else 3 ^ r2 * 2 ^ Δb := by
      cases b0 <;> simp [Nat.mul_comm]
    rw [hmul4, hite]
  rw [h_reorg1, h_reorg2]
  have hpow3_r : 3 ^ (Δj + r2) = 3 ^ r2 * 3 ^ Δj := by rw [Nat.add_comm, Nat.pow_add]
  have h_sum_ite :
      (if a0 then 0 else 3 ^ (Δj + r2)) + (if b0 then 0 else 3 ^ r2 * 2 ^ Δb) =
      3 ^ r2 * ((if a0 then 0 else 3 ^ Δj) + (if b0 then 0 else 2 ^ Δb)) := by
    rw [Nat.mul_add, hpow3_r]
    cases a0 <;> cases b0 <;> simp
  dsimp [K]
  omega

private theorem two_pow_ne_three_pow_of_pos {a b : Nat} (hb : 1 ≤ b) : 2 ^ a ≠ 3 ^ b := by
  intro h
  have h3dvd : 3 ∣ 3 ^ b := by
    have hb1 : b = (b - 1) + 1 := by omega
    rw [hb1, Nat.pow_succ]
    exact ⟨3 ^ (b - 1), Nat.mul_comm _ 3⟩
  rw [← h] at h3dvd
  have hcop : Nat.Coprime (2 ^ a) 3 := (by decide : Nat.Coprime 2 3).pow_left a
  have h3gcd : 3 ∣ Nat.gcd (2 ^ a) 3 := Nat.dvd_gcd h3dvd (Nat.dvd_refl 3)
  rw [hcop] at h3gcd
  have : 3 ≤ 1 := Nat.le_of_dvd (by decide) h3gcd
  omega

/-- **Exact Two-Swap Pillai Difference Formula:**
    Any non-wrapping two-swap pair separated by `Δb = 2 + mid.length` satisfies
    `natDist (shortcutWordDrift u') (shortcutWordDrift u) = 3 ^ r₂ * Q` where
    `1 ≤ Δj < Δb`, `Q ∈ {2 ^ Δb + 3 ^ Δj, natDist (2 ^ Δb) (3 ^ Δj)}`, and
    `1 ≤ Q ≤ 2 ^ Δb + 3 ^ Δj`. -/
theorem two_swap_drift_pillai {Δb : Nat} {u u' : List Bool}
    (hswap : NonWrappingTwoSwapAtHead Δb u u') :
    u.length = u'.length ∧
    shortcutOnes u = shortcutOnes u' ∧
    ∃ r2 Δj Q : Nat,
      1 ≤ Δj ∧ Δj < Δb ∧
      (Q = 2 ^ Δb + 3 ^ Δj ∨ Q = natDist (2 ^ Δb) (3 ^ Δj)) ∧
      natDist (shortcutWordDrift u') (shortcutWordDrift u) = 3 ^ r2 * Q ∧
      1 ≤ Q ∧ Q ≤ 2 ^ Δb + 3 ^ Δj := by
  rcases hswap with ⟨x0, x1, x0', x1', y0, y1, y0', y1', mid, suf, hx, hy, hΔb, rfl, rfl⟩
  have hlen : ([x0, x1] ++ mid ++ [y0, y1] ++ suf).length =
      ([x0', x1'] ++ mid ++ [y0', y1'] ++ suf).length := by simp
  have hx_mem : (x0 = true ∧ x1 = false ∨ x0 = false ∧ x1 = true) ∧
      (x0' = true ∧ x1' = false ∨ x0' = false ∧ x1' = true) ∧ x0' = !x0 := by
    cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;> simp [IsAdjSwapPair] at hx ⊢
  have hy_mem : (y0 = true ∧ y1 = false ∨ y0 = false ∧ y1 = true) ∧
      (y0' = true ∧ y1' = false ∨ y0' = false ∧ y1' = true) ∧ y0' = !y0 := by
    cases y0 <;> cases y1 <;> cases y0' <;> cases y1' <;> simp [IsAdjSwapPair] at hy ⊢
  have hones : shortcutOnes ([x0, x1] ++ mid ++ [y0, y1] ++ suf) =
      shortcutOnes ([x0', x1'] ++ mid ++ [y0', y1'] ++ suf) := by
    simp only [shortcutOnes_append, shortcutOnes]
    have hpx : (if x0 then 1 else 0) + (if x1 then 1 else 0) =
        (if x0' then 1 else 0) + (if x1' then 1 else 0) := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;>
        simp at h1 h2 ⊢
    have hpy : (if y0 then 1 else 0) + (if y1 then 1 else 0) =
        (if y0' then 1 else 0) + (if y1' then 1 else 0) := by
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases y0 <;> cases y1 <;> cases y0' <;> cases y1' <;>
        simp at h1 h2 ⊢
    omega
  refine ⟨hlen, hones, ?_⟩
  let r2 := shortcutOnes suf
  let Δj := 1 + shortcutOnes mid
  have hΔj_ge1 : 1 ≤ Δj := by dsimp [Δj]; omega
  have hmid_ones : shortcutOnes mid ≤ mid.length := shortcutOnes_le_length mid
  have hΔj_lt : Δj < Δb := by dsimp [Δj]; omega
  have hdu := swapBlock_drift_formula x0 x1 y0 y1 mid suf hx_mem.1 hy_mem.1
  have hdu' := swapBlock_drift_formula x0' x1' y0' y1' mid suf hx_mem.2.1 hy_mem.2.1
  dsimp only at hdu hdu'
  have hK_dist : natDist (shortcutWordDrift ([x0', x1'] ++ mid ++ [y0', y1'] ++ suf))
      (shortcutWordDrift ([x0, x1] ++ mid ++ [y0, y1] ++ suf)) =
      3 ^ r2 * natDist ((if x0' then 0 else 3 ^ Δj) + (if y0' then 0 else 2 ^ Δb))
        ((if x0 then 0 else 3 ^ Δj) + (if y0 then 0 else 2 ^ Δb)) := by
    rw [hdu', hdu]
    have hsub_add : ∀ K a b : Nat, natDist (K + a) (K + b) = natDist a b := by
      intro K a b; unfold natDist; omega
    rw [hsub_add]
    unfold natDist
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
    dsimp only [r2, Δj]
    rw [← hΔb]
  have h_pos_ne : 1 ≤ natDist (2 ^ Δb) (3 ^ Δj) := by
    rcases Nat.eq_zero_or_pos (natDist (2 ^ Δb) (3 ^ Δj)) with h0 | hp
    · exfalso
      exact two_pow_ne_three_pow_of_pos hΔj_ge1 ((natDist_eq_zero_iff _ _).mp h0)
    · exact hp
  have h_sum_pos : 1 ≤ 2 ^ Δb + 3 ^ Δj :=
    Nat.le_trans (one_le_pow_pos 2 Δb (by decide)) (Nat.le_add_right _ _)
  rw [hx_mem.2.2, hy_mem.2.2] at hK_dist ⊢
  cases hx0 : x0 <;> cases hy0 : y0
  · rw [hx0, hy0] at hK_dist
    refine ⟨r2, Δj, 2 ^ Δb + 3 ^ Δj, hΔj_ge1, hΔj_lt, Or.inl rfl, ?_, h_sum_pos, Nat.le_refl _⟩
    rw [Nat.add_comm (2 ^ Δb) (3 ^ Δj)]
    simpa [natDist, hx0, hy0] using hK_dist
  · rw [hx0, hy0] at hK_dist
    refine ⟨r2, Δj, natDist (2 ^ Δb) (3 ^ Δj), hΔj_ge1, hΔj_lt, Or.inr rfl, ?_, h_pos_ne, natDist_le_add _ _⟩
    simpa [natDist_symm, hx0, hy0] using hK_dist
  · rw [hx0, hy0] at hK_dist
    refine ⟨r2, Δj, natDist (2 ^ Δb) (3 ^ Δj), hΔj_ge1, hΔj_lt, Or.inr rfl, ?_, h_pos_ne, natDist_le_add _ _⟩
    simpa [natDist_symm, hx0, hy0] using hK_dist
  · rw [hx0, hy0] at hK_dist
    refine ⟨r2, Δj, 2 ^ Δb + 3 ^ Δj, hΔj_ge1, hΔj_lt, Or.inl rfl, ?_, h_sum_pos, Nat.le_refl _⟩
    rw [Nat.add_comm (2 ^ Δb) (3 ^ Δj)]
    simpa [natDist, hx0, hy0] using hK_dist

/-- Circular two disjoint adjacent transpositions `10 <-> 01` between two words of length `S ≥ 4`. -/
def CircularTwoSwap (w w' : List Bool) : Prop :=
  let S := w.length
  4 ≤ S ∧ w'.length = S ∧
  ∃ p1 p2 : Nat, p1 < p2 ∧ p2 < S ∧ 2 ≤ p2 - p1 ∧ 2 ≤ p1 + S - p2 ∧
    IsAdjSwapPair (wordAt w p1, wordAt w (p1 + 1)) (wordAt w' p1, wordAt w' (p1 + 1)) ∧
    IsAdjSwapPair (wordAt w p2, wordAt w ((p2 + 1) % S))
      (wordAt w' p2, wordAt w' ((p2 + 1) % S)) ∧
    ∀ i : Nat, i < S → i ≠ p1 → i ≠ p1 + 1 → i ≠ p2 → i ≠ (p2 + 1) % S →
      wordAt w i = wordAt w' i

private theorem slice_two_swap_decomp (u : List Bool) {Δb : Nat}
    (hΔb2 : 2 ≤ Δb) (hΔb_ub : Δb + 2 ≤ u.length) :
    let mid := (u.drop 2).take (Δb - 2)
    let suf := u.drop (Δb + 2)
    mid.length = Δb - 2 ∧
    u = [wordAt u 0, wordAt u 1] ++ mid ++ [wordAt u Δb, wordAt u (Δb + 1)] ++ suf := by
  intro mid suf
  have hmid_len : mid.length = Δb - 2 := by
    dsimp [mid]
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨hmid_len, ?_⟩
  have hrhs_len : u.length = ([wordAt u 0, wordAt u 1] ++ mid ++
      [wordAt u Δb, wordAt u (Δb + 1)] ++ suf).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
    dsimp [suf]
    rw [List.length_drop]
    omega
  apply list_eq_of_wordAt_eq _ _ hrhs_len
  intro i hi
  have h1len : ([wordAt u 0, wordAt u 1] : List Bool).length = 2 := rfl
  have h3len : ([wordAt u Δb, wordAt u (Δb + 1)] : List Bool).length = 2 := rfl
  rw [List.append_assoc, List.append_assoc]
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · rw [wordAt_append_lt (by rw [h1len]; exact hi2)]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => omega
  · rw [wordAt_append_ge (by rw [h1len]; exact hi2), h1len]
    rcases Nat.lt_or_ge (i - 2) (Δb - 2) with hmid | hge_mid
    · rw [wordAt_append_lt (by rw [hmid_len]; exact hmid)]
      dsimp [mid]
      rw [wordAt_take hmid, wordAt_drop, show 2 + (i - 2) = i by omega]
    · rw [wordAt_append_ge (by rw [hmid_len]; exact hge_mid), hmid_len]
      rcases Nat.lt_or_ge (i - 2 - (Δb - 2)) 2 with hpair | hsuf
      · rw [wordAt_append_lt (by rw [h3len]; exact hpair)]
        have hi_cases : i = Δb ∨ i = Δb + 1 := by omega
        rcases hi_cases with rfl | rfl
        · have h0 : i - 2 - (i - 2) = 0 := by omega
          rw [h0]; rfl
        · have h1 : (Δb + 1) - 2 - (Δb - 2) = 1 := by omega
          rw [h1]; rfl
      · rw [wordAt_append_ge (by rw [h3len]; exact hsuf), h3len]
        dsimp [suf]
        rw [wordAt_drop, show Δb + 2 + (i - 2 - (Δb - 2) - 2) = i by omega]

private theorem two_swap_rot_aux (w w' : List Bool) (t Δb : Nat)
    (_hS : 0 < w.length) (hw' : w'.length = w.length)
    (hΔb2 : 2 ≤ Δb) (hΔb_ub : Δb + 2 ≤ w.length)
    (hsw_hd : IsAdjSwapPair (wordAt (rotateWordLeft t w) 0, wordAt (rotateWordLeft t w) 1)
      (wordAt (rotateWordLeft t w') 0, wordAt (rotateWordLeft t w') 1))
    (hsw_Δb : IsAdjSwapPair (wordAt (rotateWordLeft t w) Δb, wordAt (rotateWordLeft t w) (Δb + 1))
      (wordAt (rotateWordLeft t w') Δb, wordAt (rotateWordLeft t w') (Δb + 1)))
    (hrest_rot : ∀ j : Nat, j < w.length → j ≠ 0 → j ≠ 1 → j ≠ Δb → j ≠ Δb + 1 →
      wordAt (rotateWordLeft t w) j = wordAt (rotateWordLeft t w') j) :
    NonWrappingTwoSwapAtHead Δb (rotateWordLeft t w) (rotateWordLeft t w') := by
  let u := rotateWordLeft t w
  let u' := rotateWordLeft t w'
  have hu_len : u.length = w.length := rotateWordLeft_length t w
  have hu'_len : u'.length = w.length := by rw [rotateWordLeft_length, hw']
  have hdu := slice_two_swap_decomp u hΔb2 (by rw [hu_len]; exact hΔb_ub)
  have hdu' := slice_two_swap_decomp u' hΔb2 (by rw [hu'_len]; exact hΔb_ub)
  have h_mid_eq : (u.drop 2).take (Δb - 2) = (u'.drop 2).take (Δb - 2) := by
    apply list_eq_of_wordAt_eq _ _ (by rw [hdu.1, hdu'.1])
    intro i hi
    rw [hdu.1] at hi
    rw [wordAt_take hi, wordAt_take hi, wordAt_drop, wordAt_drop]
    exact hrest_rot (2 + i) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h_suf_eq : u.drop (Δb + 2) = u'.drop (Δb + 2) := by
    apply list_eq_of_wordAt_eq _ _ (by rw [List.length_drop, List.length_drop, hu_len, hu'_len])
    intro i hi
    rw [List.length_drop, hu_len] at hi
    rw [wordAt_drop, wordAt_drop]
    exact hrest_rot (Δb + 2 + i) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨wordAt u 0, wordAt u 1, wordAt u' 0, wordAt u' 1,
    wordAt u Δb, wordAt u (Δb + 1), wordAt u' Δb, wordAt u' (Δb + 1),
    (u.drop 2).take (Δb - 2), u.drop (Δb + 2),
    hsw_hd, hsw_Δb, by rw [hdu.1]; omega, hdu.2, ?_⟩
  rw [h_mid_eq, h_suf_eq]
  exact hdu'.2

private theorem mod_add_cases (a S : Nat) (_hS : 0 < S) (hlt : a < 2 * S) :
    a = a % S ∨ a = S + a % S := by
  have hdm := Nat.div_add_mod a S
  have hq : a / S < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  rcases Nat.eq_zero_or_pos (a / S) with h0 | hp
  · left; rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
  · right; have h1 : a / S = 1 := by omega
    rw [h1, Nat.mul_one] at hdm; exact hdm.symm

/-- **Shorter-Arc Cut Rotation:** every `CircularTwoSwap` rotates into a `NonWrappingTwoSwapAtHead`
    with bit-gap `2 ≤ Δb ≤ S / 2`. -/
theorem circularTwoSwap_rotates_to_short_arc {w w' : List Bool} (hswap : CircularTwoSwap w w') :
    ∃ t Δb : Nat, t < w.length ∧ 2 ≤ Δb ∧ Δb ≤ w.length / 2 ∧
      NonWrappingTwoSwapAtHead Δb (rotateWordLeft t w) (rotateWordLeft t w') := by
  dsimp [CircularTwoSwap] at hswap
  rcases hswap with ⟨hS4, hw'len, p1, p2, hp12, hp2S, hgap1, hgap2, hsw1, hsw2, hrest⟩
  let S := w.length
  have hS_pos : 0 < S := by omega
  by_cases h_short : p2 - p1 ≤ S / 2
  · refine ⟨p1, p2 - p1, by omega, hgap1, h_short, ?_⟩
    apply two_swap_rot_aux w w' p1 (p2 - p1) hS_pos hw'len hgap1 (by omega)
    · rw [wordAt_rotateWordLeft p1 (by omega), wordAt_rotateWordLeft p1 (by omega),
          wordAt_rotateWordLeft p1 (by rw [hw'len]; omega),
          wordAt_rotateWordLeft p1 (by rw [hw'len]; omega), hw'len,
          Nat.zero_add, Nat.mod_eq_of_lt (by omega : p1 < S),
          Nat.add_comm 1 p1, Nat.mod_eq_of_lt (by omega : p1 + 1 < S)]
      exact hsw1
    · rw [wordAt_rotateWordLeft p1 (by omega), wordAt_rotateWordLeft p1 (by omega),
          wordAt_rotateWordLeft p1 (by rw [hw'len]; omega),
          wordAt_rotateWordLeft p1 (by rw [hw'len]; omega), hw'len,
          show p2 - p1 + p1 = p2 by omega, Nat.mod_eq_of_lt hp2S,
          show p2 - p1 + 1 + p1 = p2 + 1 by omega]
      exact hsw2
    · intro j hj hj0 hj1 hjΔ hjΔ1
      rw [wordAt_rotateWordLeft p1 hj, wordAt_rotateWordLeft p1 (by rw [hw'len]; exact hj), hw'len]
      have hidx_lt : (j + p1) % S < S := Nat.mod_lt _ hS_pos
      have hcases := mod_add_cases (j + p1) S hS_pos (by omega)
      dsimp only [S] at hidx_lt hcases ⊢
      rcases Nat.lt_or_ge (p2 + 1) w.length with hlt_p2 | hge_p2
      · have hp2_mod : (p2 + 1) % w.length = p2 + 1 := Nat.mod_eq_of_lt hlt_p2
        refine hrest ((j + p1) % w.length) hidx_lt ?_ ?_ ?_ ?_
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
      · have hp2_eq : p2 + 1 = w.length := by omega
        have hp2_mod : (p2 + 1) % w.length = 0 := by rw [hp2_eq, Nat.mod_self]
        refine hrest ((j + p1) % w.length) hidx_lt ?_ ?_ ?_ ?_
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
  · have hΔb_half : p1 + S - p2 ≤ S / 2 := by omega
    refine ⟨p2, p1 + S - p2, hp2S, hgap2, hΔb_half, ?_⟩
    apply two_swap_rot_aux w w' p2 (p1 + S - p2) hS_pos hw'len hgap2 (by omega)
    · rw [wordAt_rotateWordLeft p2 (by omega), wordAt_rotateWordLeft p2 (by omega),
          wordAt_rotateWordLeft p2 (by rw [hw'len]; omega),
          wordAt_rotateWordLeft p2 (by rw [hw'len]; omega), hw'len,
          Nat.zero_add, Nat.mod_eq_of_lt hp2S, Nat.add_comm 1 p2]
      exact hsw2
    · have hm1 : (p1 + S - p2 + p2) % S = p1 := by
        rw [show p1 + S - p2 + p2 = S + p1 by omega, Nat.add_comm S p1, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : p1 < S)]
      have hm2 : (p1 + S - p2 + 1 + p2) % S = p1 + 1 := by
        rw [show p1 + S - p2 + 1 + p2 = S + (p1 + 1) by omega, Nat.add_comm S (p1 + 1),
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p1 + 1 < S)]
      rw [wordAt_rotateWordLeft p2 (by omega), wordAt_rotateWordLeft p2 (by omega),
          wordAt_rotateWordLeft p2 (by rw [hw'len]; omega),
          wordAt_rotateWordLeft p2 (by rw [hw'len]; omega), hw'len, hm1, hm2]
      exact hsw1
    · intro j hj hj0 hj1 hjΔ hjΔ1
      rw [wordAt_rotateWordLeft p2 hj, wordAt_rotateWordLeft p2 (by rw [hw'len]; exact hj), hw'len]
      have hidx_lt : (j + p2) % S < S := Nat.mod_lt _ hS_pos
      have hcases := mod_add_cases (j + p2) S hS_pos (by omega)
      dsimp only [S] at hidx_lt hcases ⊢
      rcases Nat.lt_or_ge (p2 + 1) w.length with hlt_p2 | hge_p2
      · have hp2_mod : (p2 + 1) % w.length = p2 + 1 := Nat.mod_eq_of_lt hlt_p2
        refine hrest ((j + p2) % w.length) hidx_lt ?_ ?_ ?_ ?_
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
      · have hp2_eq : p2 + 1 = w.length := by omega
        have hp2_mod : (p2 + 1) % w.length = 0 := by rw [hp2_eq, Nat.mod_self]
        refine hrest ((j + p2) % w.length) hidx_lt ?_ ?_ ?_ ?_
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega
        · rcases hcases with hc | hc <;> omega

/-! ### Part 3: Shortcut Period Floor (`24,727`) & Universal Zero-Balance Two-Swap Exclusion -/

private theorem oddSteps_add_local (a b x : Nat) :
    oddSteps (a + b) x = oddSteps a x + oddSteps b (iterCollatz a x) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps, iterCollatz_add]
    split <;> omega

private theorem evenSteps_add_local (a b x : Nat) :
    evenSteps (a + b) x = evenSteps a x + evenSteps b (iterCollatz a x) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps, iterCollatz_add]
    split <;> omega

private theorem one_shortcut_to_collatz (n : Nat) :
    let k := if n % 2 = 0 then 1 else 2
    iterCollatz k n = shortcutStep n ∧
    oddSteps k n = (if n % 2 = 0 then 0 else 1) ∧
    evenSteps k n = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · have h_if : (if n % 2 = 0 then 1 else 2) = 1 := by simp [hpar]
    rw [h_if]
    simp [iterCollatz, collatzStep, shortcutStep, oddSteps, evenSteps, hpar]
  · have h_if : (if n % 2 = 0 then 1 else 2) = 2 := by simp [hpar]
    rw [h_if]
    have hc1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; simp [hpar]
    have hc1_even : (3 * n + 1) % 2 = 0 := by omega
    have hc2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
      unfold collatzStep; simp [hc1_even]
    have hsc : shortcutStep n = (3 * n + 1) / 2 := by unfold shortcutStep; simp [hpar]
    refine ⟨?_, ?_, ?_⟩
    · simp only [iterCollatz, hc1, hc2, hsc]
    · simp [oddSteps, iterCollatz, hc1, hc1_even, hpar]
    · simp [evenSteps, iterCollatz, hc1, hc1_even, hpar]

/-- Exact translation from `S` compressed shortcut steps starting at `x` to standard Collatz
    iterations of length `S + shortcutOnes (parityVec S x)`. -/
theorem iterShortcut_to_iterCollatz_exact (S x : Nat) :
    let A := shortcutOnes (parityVec S x)
    iterCollatz (S + A) x = iterShortcut S x ∧
    oddSteps (S + A) x = A ∧
    evenSteps (S + A) x = S := by
  induction S generalizing x with
  | zero => simp [parityVec, shortcutOnes, iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ S ih =>
    have ih' := ih (shortcutStep x)
    obtain ⟨hit1, hodd1, hev1⟩ := one_shortcut_to_collatz x
    have h_pv : shortcutOnes (parityVec (S + 1) x) =
        (if x % 2 = 0 then 0 else 1) + shortcutOnes (parityVec S (shortcutStep x)) := by
      rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
      · simp [parityVec, shortcutOnes, hpar]
      · simp [parityVec, shortcutOnes, hpar]
    have h_split : S + 1 + shortcutOnes (parityVec (S + 1) x) =
        (if x % 2 = 0 then 1 else 2) + (S + shortcutOnes (parityVec S (shortcutStep x))) := by
      rw [h_pv]
      rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar <;> simp [hpar] <;> omega
    dsimp only
    rw [h_split, iterCollatz_add, oddSteps_add_local, evenSteps_add_local,
      hit1, hodd1, hev1, ih'.1, ih'.2.1, ih'.2.2, h_pv]
    exact ⟨rfl, rfl, by omega⟩

private theorem iterShortcut_four_ne_four {S : Nat} (hS : 1 ≤ S) : iterShortcut S 4 ≠ 4 := by
  have h1 : iterShortcut 1 4 = 2 := rfl
  have h2_orb : ∀ k : Nat, iterShortcut k 2 = 2 ∨ iterShortcut k 2 = 1 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      have hadd : iterShortcut (k + 1) 2 = shortcutStep (iterShortcut k 2) := by
        rw [iterShortcut_add]
        rfl
      rw [hadd]
      rcases ih with h2 | h1'
      · right; rw [h2]; rfl
      · left; rw [h1']; rfl
  have hs : S = 1 + (S - 1) := by omega
  rw [hs, iterShortcut_add, h1]
  rcases h2_orb (S - 1) with h2 | h1' <;> omega

/-- Every nontrivial periodic shortcut cycle (`x ∉ {1, 2}`) satisfies `15,601 ≤ A` and `24,727 ≤ S`
    via the `2^27` sieve (`nontrivial_cycle_min_period_40328`). -/
theorem shortcut_cycle_min_period_24727 {S x : Nat} (hS : 1 ≤ S) (hx : 1 ≤ x)
    (hcyc : iterShortcut S x = x) (hnontriv : ¬ (x = 1 ∨ x = 2)) :
    15601 ≤ shortcutOnes (parityVec S x) ∧ 24727 ≤ S := by
  have h4 : x ≠ 4 := by
    intro rfl
    exact iterShortcut_four_ne_four hS hcyc
  have hnontriv4 : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  obtain ⟨hcol, hodd, heven⟩ := iterShortcut_to_iterCollatz_exact S x
  rw [hcyc] at hcol
  have hp_pos : 1 ≤ S + shortcutOnes (parityVec S x) := by omega
  obtain ⟨ho_ge, he_ge, _⟩ := nontrivial_cycle_min_period_40328 x (S + shortcutOnes (parityVec S x))
    hx hp_pos hcol hnontriv4
  rw [hodd] at ho_ge
  rw [heven] at he_ge
  exact ⟨ho_ge, he_ge⟩

private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 1 ≤ 2 ^ n := one_le_pow_pos 2 n (by decide)
    rw [Nat.pow_succ]
    omega

private theorem two_swap_exp_gap_aux {q : Nat} (hq : 2472 ≤ q) :
    8 + (85 * (q / 100) + 1328) ≤ 2 * q := by
  have hdm : 100 * (q / 100) + q % 100 = q := Nat.div_add_mod q 100
  have hmod : q % 100 < 100 := Nat.mod_lt q (by decide : 0 < 100)
  have h100t : 100 * (q / 100) ≤ q :=
    Nat.le_trans (Nat.le_add_right (100 * (q / 100)) (q % 100)) (Nat.le_of_eq hdm)
  have ht24 : 24 ≤ q / 100 := by
    rcases Nat.lt_or_ge (q / 100) 24 with hlt | hge
    · exfalso
      have hm1 : 100 * (q / 100) ≤ 2300 := by
        have h23 : q / 100 ≤ 23 := Nat.le_pred_of_lt hlt
        exact Nat.le_trans (Nat.mul_le_mul_left 100 h23) (by decide)
      have hq2400 : q ≤ 2400 := by
        rw [← hdm]
        exact Nat.le_trans (Nat.add_le_add hm1 (Nat.le_of_lt hmod)) (by decide)
      exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hq2400 (by decide : 2400 < 2472)) hq
    · exact hge
  have h1336 : 1336 ≤ 115 * (q / 100) :=
    Nat.le_trans (by decide : 1336 ≤ 115 * 24) (Nat.mul_le_mul_left 115 ht24)
  calc 8 + (85 * (q / 100) + 1328) = 85 * (q / 100) + 1336 := by
          rw [Nat.add_comm 8 _, Nat.add_assoc]
    _ ≤ 85 * (q / 100) + 115 * (q / 100) := Nat.add_le_add_left h1336 _
    _ = (85 + 115) * (q / 100) := (Nat.add_mul 85 115 (q / 100)).symm
    _ = 2 * (100 * (q / 100)) := by rw [show 85 + 115 = 2 * 100 by decide, Nat.mul_assoc]
    _ ≤ 2 * q := Nat.mul_le_mul_left 2 h100t

/-- Core exponential vs polynomial inequality for Result A (`2^S` beats `2 * 3^(S/2) * (K * S^κ + 1)`
    for every `S ≥ 24,727`, `K ≤ 11801^28`, `κ ≤ 85`). -/
theorem two_swap_exp_beats_scaledRhin {S K κ : Nat}
    (hS : 24727 ≤ S) (hK : K ≤ 11801 ^ 28) (hκ : κ ≤ 85) :
    2 * 3 ^ (S / 2) * (K * S ^ κ + 1) < 2 ^ S := by
  let m := S / 2
  have hm : 12363 ≤ m := by omega
  let q := m / 5
  have hq : 2472 ≤ q := by omega
  let t := q / 100
  have ht : 24 ≤ t := by omega
  have hexp_le : 8 + (85 * t + 1328) ≤ 2 * q := two_swap_exp_gap_aux hq
  have h_dm_m : m = 5 * q + m % 5 := (Nat.div_add_mod m 5).symm
  have hm_rem : m % 5 ≤ 4 := by have := Nat.mod_lt m (by decide : 0 < 5); omega
  have h3_5 : (3 : Nat) ^ 5 = 243 := by decide
  have h3_m : 3 ^ m ≤ 243 ^ q * 81 := by
    have hpow : 3 ^ m = (3 ^ 5) ^ q * 3 ^ (m % 5) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← h_dm_m]
    rw [hpow, h3_5]
    exact Nat.mul_le_mul_left (243 ^ q) (Nat.pow_le_pow_right (by decide : 0 < 3) hm_rem)
  have h2_3m : 2 * 3 ^ m < 2 ^ 8 * 243 ^ q := by
    have h81 : 2 * 81 < 256 := by decide
    have hq_pos : 0 < 243 ^ q := one_le_pow_pos 243 q (by decide)
    calc 2 * 3 ^ m ≤ 2 * (243 ^ q * 81) := Nat.mul_le_mul_left 2 h3_m
      _ = 243 ^ q * (2 * 81) := by rw [Nat.mul_comm 2 (243 ^ q * 81), Nat.mul_assoc, Nat.mul_comm 81 2]
      _ < 243 ^ q * 256 := Nat.mul_lt_mul_of_pos_left h81 hq_pos
      _ = 2 ^ 8 * 243 ^ q := by rw [Nat.mul_comm]
  have h243_pow : 243 ^ q * 2 ^ (2 * q) ≤ 2 ^ S := by
    have h4 : (243 * 4 : Nat) ≤ 1024 := by decide
    have hp1 : (243 * 4) ^ q ≤ 1024 ^ q := Nat.pow_le_pow_left h4 q
    rw [Nat.mul_pow, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul,
      show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_mul] at hp1
    have h10q : 10 * q ≤ S := by omega
    exact Nat.le_trans hp1 (Nat.pow_le_pow_right (by decide : 0 < 2) h10q)
  have hq_le_t : q ≤ 2 ^ (t + 7) := by
    have hqt : q ≤ 105 * t := by omega
    have h105 : (105 : Nat) ≤ 2 ^ 7 := by decide
    exact Nat.le_trans hqt (Nat.le_trans (Nat.mul_le_mul h105 (nat_le_two_pow t))
      (by rw [← Nat.pow_add, Nat.add_comm]; exact Nat.le_refl _))
  have hS_le : S ≤ 2 ^ (t + 11) := by
    have hSq : S ≤ 16 * q := by omega
    have h16 : (16 : Nat) = 2 ^ 4 := rfl
    calc S ≤ 16 * q := hSq
      _ ≤ 2 ^ 4 * 2 ^ (t + 7) := Nat.mul_le_mul_left 16 hq_le_t
      _ = 2 ^ (t + 11) := by rw [← Nat.pow_add, Nat.add_comm 4 (t + 7), Nat.add_assoc]
  have hS_pow : S ^ κ ≤ 2 ^ (85 * t + 935) := by
    have hS1 : 1 ≤ S := by omega
    have hmul85 : (t + 11) * 85 = 85 * t + 935 := by
      rw [Nat.add_mul, Nat.mul_comm t 85]
    calc S ^ κ ≤ S ^ 85 := Nat.pow_le_pow_right hS1 hκ
      _ ≤ (2 ^ (t + 11)) ^ 85 := Nat.pow_le_pow_left hS_le 85
      _ = 2 ^ ((t + 11) * 85) := by rw [← Nat.pow_mul]
      _ = 2 ^ (85 * t + 935) := by rw [hmul85]
  have hK_le : K ≤ 2 ^ 196 * 2 ^ 196 := by
    have h11801 : (11801 : Nat) ≤ 2 ^ 14 := by decide
    have hmul196 : 14 * 14 = 196 := by decide
    have h14 : 11801 ^ 14 ≤ 2 ^ 196 := by
      calc 11801 ^ 14 ≤ (2 ^ 14) ^ 14 := Nat.pow_le_pow_left h11801 14
        _ = 2 ^ (14 * 14) := (Nat.pow_mul 2 14 14).symm
        _ = 2 ^ 196 := by rw [hmul196]
    calc K ≤ 11801 ^ 28 := hK
      _ = 11801 ^ (14 + 14) := rfl
      _ = 11801 ^ 14 * 11801 ^ 14 := Nat.pow_add 11801 14 14
      _ ≤ 2 ^ 196 * 2 ^ 196 := Nat.mul_le_mul h14 h14
  have hpoly_le : 2 ^ 8 * (K * S ^ κ + 1) ≤ 2 ^ (2 * q) := by
    have hexp_sum : 196 + (196 + (85 * t + 935)) = 85 * t + 1327 := by
      rw [← Nat.add_assoc, show 196 + 196 = 392 by decide, Nat.add_comm 392 (85 * t + 935),
        Nat.add_assoc, show 935 + 392 = 1327 by decide]
    have hKS : K * S ^ κ ≤ 2 ^ (85 * t + 1327) := by
      calc K * S ^ κ ≤ (2 ^ 196 * 2 ^ 196) * 2 ^ (85 * t + 935) := Nat.mul_le_mul hK_le hS_pow
        _ = 2 ^ 196 * (2 ^ 196 * 2 ^ (85 * t + 935)) := Nat.mul_assoc _ _ _
        _ = 2 ^ 196 * 2 ^ (196 + (85 * t + 935)) := by rw [← Nat.pow_add]
        _ = 2 ^ (196 + (196 + (85 * t + 935))) := (Nat.pow_add 2 196 _).symm
        _ = 2 ^ (85 * t + 1327) := by rw [hexp_sum]
    have h1_le : 1 ≤ 2 ^ (85 * t + 1327) := one_le_pow_pos 2 _ (by decide)
    have hKS1 : K * S ^ κ + 1 ≤ 2 ^ (85 * t + 1328) := by
      rw [Nat.pow_succ]
      omega
    calc 2 ^ 8 * (K * S ^ κ + 1) ≤ 2 ^ 8 * 2 ^ (85 * t + 1328) := Nat.mul_le_mul_left _ hKS1
      _ = 2 ^ (8 + (85 * t + 1328)) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
  have hpoly_pos : 0 < K * S ^ κ + 1 := by omega
  calc 2 * 3 ^ (S / 2) * (K * S ^ κ + 1)
      < (2 ^ 8 * 243 ^ q) * (K * S ^ κ + 1) := Nat.mul_lt_mul_of_pos_right h2_3m hpoly_pos
    _ = 243 ^ q * (2 ^ 8 * (K * S ^ κ + 1)) := by
          rw [Nat.mul_comm (2 ^ 8) (243 ^ q), Nat.mul_assoc]
    _ ≤ 243 ^ q * 2 ^ (2 * q) := Nat.mul_le_mul_left (243 ^ q) hpoly_le
    _ ≤ 2 ^ S := h243_pow

/-- **Result A — Universal Zero-Balance Two-Swap Cycle Exclusion:**
    under `ScaledRhinForm23 K κ` (`K ≤ 11801^28`, `κ ≤ 85`), **no** nontrivial periodic shortcut cycle
    (`x ∉ {1, 2}`) of **any** period `S ≥ 1` and **any** balance profile can have a cyclic shift
    differing by two disjoint adjacent transpositions `10 <-> 01`. -/
private theorem cycle_pow3_lt_and_mul_eq {S A x : Nat} {u : List Bool}
    (_hx : 1 ≤ x) (hc : 1 ≤ shortcutWordDrift u)
    (hdio : 2 ^ S * x = 3 ^ A * x + shortcutWordDrift u) :
    3 ^ A < 2 ^ S ∧ (2 ^ S - 3 ^ A) * x = shortcutWordDrift u := by
  have hpow : 3 ^ A < 2 ^ S := by
    rcases Nat.lt_or_ge (3 ^ A) (2 ^ S) with hlt | hge
    · exact hlt
    · exfalso; have hm := Nat.mul_le_mul_right x hge; omega
  have hmul : (2 ^ S - 3 ^ A) * x = shortcutWordDrift u := by
    rw [Nat.sub_mul]
    omega
  exact ⟨hpow, hmul⟩

private theorem shortcutOnes_rotateWordLeft_all (t : Nat) (z : List Bool) :
    shortcutOnes (rotateWordLeft t z) = shortcutOnes z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih => simp only [rotateWordLeft, ih, shortcutOnes_rotateWordLeft1]

theorem scaledRhinForm_implies_no_two_swap_cycles {K κ : Nat}
    (hK : K ≤ 11801 ^ 28) (hκ : κ ≤ 85) (hs : ScaledRhinForm23 K κ)
    (S x r : Nat) (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hswap : CircularTwoSwap (parityVec S x) (rotateWordLeft r (parityVec S x))) :
    x = 1 ∨ x = 2 := by
  apply Classical.byContradiction
  intro hnontriv
  obtain ⟨hA_ge, hS_ge⟩ := shortcut_cycle_min_period_24727 hS hx hcyc hnontriv
  obtain ⟨t, Δb, _, _hΔb2, hΔb_half, hnonwrap⟩ := circularTwoSwap_rotates_to_short_arc hswap
  have hcyc_x : iterShortcut S (iterShortcut t x) = iterShortcut t x := by
    rw [← iterShortcut_add t S x, Nat.add_comm t S, iterShortcut_add S t x, hcyc]
  have hcyc_r : iterShortcut S (iterShortcut r x) = iterShortcut r x := by
    rw [← iterShortcut_add r S x, Nat.add_comm r S, iterShortcut_add S r x, hcyc]
  have hcyc_y : iterShortcut S (iterShortcut t (iterShortcut r x)) = iterShortcut t (iterShortcut r x) := by
    rw [← iterShortcut_add t S (iterShortcut r x), Nat.add_comm t S,
      iterShortcut_add S t (iterShortcut r x), hcyc_r]
  have hpv_u : parityVec S (iterShortcut t x) = rotateWordLeft t (parityVec S x) :=
    parityVec_cycle_rotate t hcyc
  have hpv_r : parityVec S (iterShortcut r x) = rotateWordLeft r (parityVec S x) :=
    parityVec_cycle_rotate r hcyc
  have hpv_u' : parityVec S (iterShortcut t (iterShortcut r x)) =
      rotateWordLeft t (rotateWordLeft r (parityVec S x)) := by
    rw [← hpv_r]
    exact parityVec_cycle_rotate t hcyc_r
  have hnonwrap' : NonWrappingTwoSwapAtHead Δb
      (parityVec S (iterShortcut t x)) (parityVec S (iterShortcut t (iterShortcut r x))) := by
    rw [hpv_u, hpv_u']
    exact hnonwrap
  obtain ⟨_hul, hones_eq, r2, Δj, Q, _hΔj1, _hΔj_lt, _hQ_eq, hdist_eq, hQ1, hQ_le⟩ :=
    two_swap_drift_pillai hnonwrap'
  have hw_len : (parityVec S x).length = S := parityVec_length S x
  have hΔb_le : Δb ≤ S / 2 := by rw [← hw_len]; exact hΔb_half
  have hΔj_le : Δj ≤ S / 2 := by omega
  have hA_eq_u : shortcutOnes (parityVec S (iterShortcut t x)) = shortcutOnes (parityVec S x) := by
    rw [hpv_u]
    exact shortcutOnes_rotateWordLeft_all t (parityVec S x)
  have hA1 : 1 ≤ shortcutOnes (parityVec S x) := by omega
  have hdio_u := parityVec_shortcut_diophantine S (iterShortcut t x)
  rw [hcyc_x, hA_eq_u] at hdio_u
  have hdio_u' := parityVec_shortcut_diophantine S (iterShortcut t (iterShortcut r x))
  rw [hcyc_y, ← hones_eq, hA_eq_u] at hdio_u'
  have hx_rot_pos : 1 ≤ iterShortcut t x := iterShortcut_pos t x hx
  have hC_pos : 1 ≤ shortcutWordDrift (parityVec S (iterShortcut t x)) := by
    have h_pos_all : ∀ (z : List Bool), 1 ≤ shortcutOnes z → 1 ≤ shortcutWordDrift z := by
      intro z hz
      induction z with
      | nil => simp [shortcutOnes] at hz
      | cons b bs ihz =>
        cases b with
        | false =>
          simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
          simp only [shortcutWordDrift]
          have := ihz hz; omega
        | true =>
          simp only [shortcutWordDrift]
          have := one_le_pow_pos 3 (shortcutOnes bs) (by decide)
          omega
    exact h_pos_all _ (by rw [hA_eq_u]; exact hA1)
  obtain ⟨hpow_lt, hDu⟩ := cycle_pow3_lt_and_mul_eq hx_rot_pos hC_pos hdio_u
  have hpow_le_u' : 3 ^ shortcutOnes (parityVec S x) * iterShortcut t (iterShortcut r x) ≤
      2 ^ S * iterShortcut t (iterShortcut r x) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hpow_lt)
  have hDu' : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) * iterShortcut t (iterShortcut r x) =
      shortcutWordDrift (parityVec S (iterShortcut t (iterShortcut r x))) := by
    rw [Nat.sub_mul]
    omega
  have hdvd_dist : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) ∣
      natDist (shortcutWordDrift (parityVec S (iterShortcut t (iterShortcut r x))))
        (shortcutWordDrift (parityVec S (iterShortcut t x))) := by
    refine ⟨natDist (iterShortcut t (iterShortcut r x)) (iterShortcut t x), ?_⟩
    rw [← hDu, ← hDu']
    unfold natDist
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
  rw [hdist_eq] at hdvd_dist
  have hD_dist : natDist (2 ^ S) (3 ^ shortcutOnes (parityVec S x)) =
      2 ^ S - 3 ^ shortcutOnes (parityVec S x) := by
    unfold natDist; omega
  have hcop23 := coprime_23_of_natDist_pow hA1 hS
  rw [hD_dist] at hcop23
  have hcop3 : Nat.Coprime (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) (3 ^ r2) :=
    hcop23.2.pow_right r2
  have hdvd_Q : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) ∣ Q :=
    hcop3.dvd_of_dvd_mul_left hdvd_dist
  have hD_le_Q : 2 ^ S - 3 ^ shortcutOnes (parityVec S x) ≤ Q := Nat.le_of_dvd hQ1 hdvd_Q
  have hQ_lt_exp : Q < 2 * 3 ^ (S / 2) := by
    have h3_le : 3 ^ Δj ≤ 3 ^ (S / 2) := Nat.pow_le_pow_right (by decide : 0 < 3) hΔj_le
    have h2_strict : 2 ^ Δb < 3 ^ (S / 2) := by
      have hm_ge2 : 2 ≤ S / 2 := by omega
      have hstep_pow : ∀ m, 2 ≤ m → 2 ^ m < 3 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          rcases Nat.lt_or_ge m 2 with hm1 | hm2
          · have : m + 1 = 2 := by omega
            rw [this]; decide
          · have h_ind := ihm hm2
            rw [Nat.pow_succ, Nat.pow_succ]
            have h3pos : 0 < 3 ^ m := one_le_pow_pos 3 m (by decide)
            omega
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hΔb_le)
        (hstep_pow (S / 2) hm_ge2)
    omega
  have hD_lt_exp : 2 ^ S - 3 ^ shortcutOnes (parityVec S x) < 2 * 3 ^ (S / 2) :=
    Nat.lt_of_le_of_lt hD_le_Q hQ_lt_exp
  have h_rhin := hs (shortcutOnes (parityVec S x)) S (by omega) hpow_lt
  have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) * (K * S ^ κ + 1) := by
    have h_split : 2 ^ S = (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) +
        3 ^ shortcutOnes (parityVec S x) := by omega
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h_chain : 2 ^ S < 2 * 3 ^ (S / 2) * (K * S ^ κ + 1) :=
    Nat.lt_of_le_of_lt h_pow2_ub
      (Nat.mul_lt_mul_of_pos_right hD_lt_exp (by omega : 0 < K * S ^ κ + 1))
  have h_beats := two_swap_exp_beats_scaledRhin hS_ge hK hκ
  omega

/-! ### Part 4: Quasi-Balanced `k`-Swap Cycles (`k ≥ 1`, Circular Discrepancy `D₀`) -/

/-- Contiguous subword `u[p .. p + L - 1]` of length `L` (when `p + L ≤ u.length`). -/
def subword (u : List Bool) (p L : Nat) : List Bool :=
  (u.drop p).take L

theorem subword_length {u : List Bool} {p L : Nat} (h : p + L ≤ u.length) :
    (subword u p L).length = L := by
  dsimp [subword]
  rw [List.length_take, List.length_drop]
  omega

theorem subword_append_exact (p : List Bool) (mid : List Bool) (suf : List Bool) :
    subword (p ++ mid ++ suf) p.length mid.length = mid := by
  dsimp [subword]
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _)]
  simp

/-- Circular factor discrepancy bound `≤ D₀`: every cyclic factor of length `L` has at most
    `A * L / S + D₀` ones (`shortcutOnes (subword ...) * S ≤ A * L + D₀ * S`). -/
def HasWordDiscrepancy (D₀ : Nat) (w : List Bool) : Prop :=
  ∀ t p L : Nat, p + L ≤ w.length →
    shortcutOnes (subword (rotateWordLeft t w) p L) * w.length ≤
      shortcutOnes w * L + D₀ * w.length

/-- Disjoint adjacent-swap block `(p in w, p' in w', untouched gap)`. -/
structure SwapBlock where
  p : Bool × Bool
  p' : Bool × Bool
  gap : List Bool

def ValidSwapBlock (b : SwapBlock) : Prop :=
  IsAdjSwapPair b.p b.p'

def blockLen (b : SwapBlock) : Nat := 2 + b.gap.length

def blockWordW (b : SwapBlock) : List Bool := [b.p.1, b.p.2] ++ b.gap

def blockWordW' (b : SwapBlock) : List Bool := [b.p'.1, b.p'.2] ++ b.gap

def blocksWordW : List SwapBlock → List Bool
  | [] => []
  | b :: bs => blockWordW b ++ blocksWordW bs

def blocksWordW' : List SwapBlock → List Bool
  | [] => []
  | b :: bs => blockWordW' b ++ blocksWordW' bs

/-- General circular `k`-swap witness: up to an initial rotation `rot`, `w` and `w'` decompose into
    `k` valid disjoint `SwapBlock`s. -/
def CircularKSwapBlocks (k : Nat) (w w' : List Bool) : Prop :=
  ∃ rot : Nat, ∃ bs : List SwapBlock,
    bs.length = k ∧ (∀ b ∈ bs, ValidSwapBlock b) ∧
    rotateWordLeft rot w = blocksWordW bs ∧
    rotateWordLeft rot w' = blocksWordW' bs

theorem blockWordW_length (b : SwapBlock) : (blockWordW b).length = blockLen b := by
  simp [blockWordW, blockLen]; omega

theorem blockWordW'_length (b : SwapBlock) : (blockWordW' b).length = blockLen b := by
  simp [blockWordW', blockLen]; omega

theorem blocksWordW'_length_eq (bs : List SwapBlock) :
    (blocksWordW' bs).length = (blocksWordW bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [blocksWordW, blocksWordW', blockWordW_length, blockWordW'_length, ih]

theorem blocksWordW_append (bs1 bs2 : List SwapBlock) :
    blocksWordW (bs1 ++ bs2) = blocksWordW bs1 ++ blocksWordW bs2 := by
  induction bs1 with
  | nil => rfl
  | cons b bs ih => simp [blocksWordW, ih, List.append_assoc]

theorem blocksWordW'_append (bs1 bs2 : List SwapBlock) :
    blocksWordW' (bs1 ++ bs2) = blocksWordW' bs1 ++ blocksWordW' bs2 := by
  induction bs1 with
  | nil => rfl
  | cons b bs ih => simp [blocksWordW', ih, List.append_assoc]

theorem rotateWordLeft_append (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons a us ih =>
    simp only [List.length_cons]
    rw [rotateWordLeft_add]
    have h1 : rotateWordLeft 1 ((a :: us) ++ v) = us ++ (v ++ [a]) := by
      simp [rotateWordLeft, rotateWordLeft1, List.append_assoc]
    rw [h1, ih (v ++ [a]), List.append_assoc]
    rfl

private theorem blocksWordW_len_le_mul_max (bs : List SwapBlock) (M : Nat)
    (hM : ∀ b ∈ bs, blockLen b ≤ M) :
    (blocksWordW bs).length ≤ bs.length * M := by
  induction bs with
  | nil => simp [blocksWordW]
  | cons b bs ih =>
    simp only [blocksWordW, List.length_append, List.length_cons, blockWordW_length]
    have hb : blockLen b ≤ M := hM b (by simp)
    have hrest : (blocksWordW bs).length ≤ bs.length * M :=
      ih (fun x hx => hM x (by simp [hx]))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem blocksWordW_len_ge_two_mul (bs : List SwapBlock) :
    2 * bs.length ≤ (blocksWordW bs).length := by
  induction bs with
  | nil => simp [blocksWordW]
  | cons b bs ih =>
    simp only [blocksWordW, List.length_append, List.length_cons, blockWordW_length, blockLen]
    omega

private theorem exists_max_swapBlock :
    ∀ (bs : List SwapBlock), bs ≠ [] →
      ∃ bs1 b_max bs2, bs = bs1 ++ b_max :: bs2 ∧
        ∀ b ∈ bs, blockLen b ≤ blockLen b_max := by
  intro bs hne
  induction bs with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    cases bs with
    | nil =>
      refine ⟨[], b, [], rfl, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.le_refl _
    | cons b2 bs2' =>
      obtain ⟨r1, rm, r2, heq, hmax⟩ := ih (by simp)
      rcases Nat.lt_or_ge (blockLen rm) (blockLen b) with hgt | hle
      · refine ⟨[], b, b2 :: bs2', rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x (List.mem_cons.mpr hx)) (Nat.le_of_lt hgt)
      · refine ⟨b :: r1, rm, r2, by rw [heq]; rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hle
        · exact hmax x (List.mem_cons.mpr hx)

/-- Every `CircularTwoSwap` is automatically a `CircularKSwapBlocks 2`. -/
theorem circularTwoSwap_implies_circularKSwapBlocks {w w' : List Bool}
    (h : CircularTwoSwap w w') : CircularKSwapBlocks 2 w w' := by
  obtain ⟨t, _, _, _, _, ⟨x0, x1, x0', x1', y0, y1, y0', y1', mid, suf, hx, hy, _, hu, hu'⟩⟩ :=
    circularTwoSwap_rotates_to_short_arc h
  refine ⟨t, [⟨(x0, x1), (x0', x1'), mid⟩, ⟨(y0, y1), (y0', y1'), suf⟩], rfl, ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> assumption
  · rw [hu]; simp [blocksWordW, blockWordW, List.append_assoc]
  · rw [hu']; simp [blocksWordW', blockWordW', List.append_assoc]

/-- Linearized non-wrapping `k`-swap chain ending with an untouched gap `suf`, spanning `W` bits
    from index `0` to the start of the last swap. -/
inductive KSwapChain : Nat → Nat → List Bool → List Bool → List Bool → Prop
  | single (x0 x1 x0' x1' : Bool) (suf : List Bool) :
      IsAdjSwapPair (x0, x1) (x0', x1') →
      KSwapChain 1 0 suf ([x0, x1] ++ suf) ([x0', x1'] ++ suf)
  | step (k W : Nat) (x0 x1 x0' x1' : Bool) (mid suf u_rest u_rest' : List Bool) :
      IsAdjSwapPair (x0, x1) (x0', x1') →
      KSwapChain k W suf u_rest u_rest' →
      KSwapChain (k + 1) (2 + mid.length + W) suf
        ([x0, x1] ++ mid ++ u_rest) ([x0', x1'] ++ mid ++ u_rest')

private theorem blocks_to_kSwapChain :
    ∀ (mid_bs : List SwapBlock) (b_last : SwapBlock),
      (∀ b ∈ mid_bs, ValidSwapBlock b) → ValidSwapBlock b_last →
      KSwapChain (mid_bs.length + 1) (blocksWordW mid_bs).length b_last.gap
        (blocksWordW (mid_bs ++ [b_last])) (blocksWordW' (mid_bs ++ [b_last])) := by
  intro mid_bs
  induction mid_bs with
  | nil =>
    intro b_last _ hlast
    simp only [List.length_nil, Nat.zero_add, blocksWordW, blocksWordW', List.nil_append,
      blockWordW, blockWordW', List.append_nil]
    exact KSwapChain.single b_last.p.1 b_last.p.2 b_last.p'.1 b_last.p'.2 b_last.gap hlast
  | cons b rest ih =>
    intro b_last hmid hlast
    have hrest : ∀ x ∈ rest, ValidSwapBlock x := fun x hx => hmid x (by simp [hx])
    have ih_rest := ih b_last hrest hlast
    have hb_valid : ValidSwapBlock b := hmid b (by simp)
    simp only [List.length_cons, blocksWordW, blockWordW,
      List.length_append, List.length_cons, List.length_nil]
    change KSwapChain (rest.length + 1 + 1) (2 + b.gap.length + (blocksWordW rest).length) b_last.gap
      (([b.p.1, b.p.2] ++ b.gap) ++ blocksWordW (rest ++ [b_last]))
      (([b.p'.1, b.p'.2] ++ b.gap) ++ blocksWordW' (rest ++ [b_last]))
    rw [List.append_assoc, List.append_assoc]
    exact KSwapChain.step (rest.length + 1) (blocksWordW rest).length
      b.p.1 b.p.2 b.p'.1 b.p'.2 b.gap b_last.gap
      (blocksWordW (rest ++ [b_last])) (blocksWordW' (rest ++ [b_last])) hb_valid ih_rest

/-- **Pigeonhole Longest-Gap Rotation for `k` Swaps:**
    for `1 ≤ k`, every `CircularKSwapBlocks k w w'` rotates into a `KSwapChain k (S - g) suf` with
    `2 ≤ g`, `2 * k ≤ S`, and `S ≤ k * g` (so `(S + k - 1) / k ≤ g`). -/
theorem circularKSwapBlocks_rotates_to_short_span {k : Nat} (hk : 1 ≤ k) {w w' : List Bool}
    (hswap : CircularKSwapBlocks k w w') :
    ∃ t g : Nat, ∃ suf : List Bool,
      2 ≤ g ∧ 2 * k ≤ w.length ∧ w.length ≤ k * g ∧ g ≤ w.length ∧
      KSwapChain k (w.length - g) suf (rotateWordLeft t w) (rotateWordLeft t w') := by
  rcases hswap with ⟨rot, bs, hbs_len, hbs_valid, hrot_w, hrot_w'⟩
  have hne : bs ≠ [] := by
    intro hnil; rw [hnil] at hbs_len; simp at hbs_len; omega
  obtain ⟨bs1, b_max, bs2, hbs_eq, hmax⟩ := exists_max_swapBlock bs hne
  let r_off := (blocksWordW (bs1 ++ [b_max])).length
  let rot' := r_off + rot
  let bs_tail := bs2 ++ bs1 ++ [b_max]
  let g := blockLen b_max
  have hlen_w_bs : (blocksWordW bs).length = w.length := by
    rw [← hrot_w, rotateWordLeft_length]
  have h2k_le : 2 * k ≤ w.length := by
    rw [← hlen_w_bs, ← hbs_len]
    exact blocksWordW_len_ge_two_mul bs
  have hg_ge2 : 2 ≤ g := by dsimp [g, blockLen]; omega
  have h_mul : w.length ≤ k * g := by
    rw [← hlen_w_bs, ← hbs_len]
    exact blocksWordW_len_le_mul_max bs g hmax
  have hrot_eq_w : rotateWordLeft rot' w = blocksWordW bs_tail := by
    dsimp [rot', bs_tail]
    rw [rotateWordLeft_add, hrot_w, hbs_eq]
    have hsplit : bs1 ++ b_max :: bs2 = (bs1 ++ [b_max]) ++ bs2 := by
      simp [List.append_assoc]
    rw [hsplit, blocksWordW_append]
    dsimp [r_off]
    rw [rotateWordLeft_append, ← blocksWordW_append, List.append_assoc]
  have hrot_eq_w' : rotateWordLeft rot' w' = blocksWordW' bs_tail := by
    dsimp [rot', bs_tail]
    rw [rotateWordLeft_add, hrot_w', hbs_eq]
    have hsplit : bs1 ++ b_max :: bs2 = (bs1 ++ [b_max]) ++ bs2 := by
      simp [List.append_assoc]
    rw [hsplit, blocksWordW'_append]
    have hlen_eq : r_off = (blocksWordW' (bs1 ++ [b_max])).length :=
      (blocksWordW'_length_eq (bs1 ++ [b_max])).symm
    rw [hlen_eq, rotateWordLeft_append, ← blocksWordW'_append, List.append_assoc]
  have hmid_valid : ∀ b ∈ (bs2 ++ bs1), ValidSwapBlock b := by
    intro b hb
    apply hbs_valid
    rw [hbs_eq]
    simp only [List.mem_append] at hb
    rcases hb with hb_mem | hb_mem <;> simp [hb_mem]
  have hlast_valid : ValidSwapBlock b_max := by
    apply hbs_valid; rw [hbs_eq]; simp
  have hchain := blocks_to_kSwapChain (bs2 ++ bs1) b_max hmid_valid hlast_valid
  have hlen_tail : (bs2 ++ bs1).length + 1 = k := by
    have hbs_l : bs.length = bs1.length + 1 + bs2.length := by
      rw [hbs_eq, List.length_append, List.length_cons]
      omega
    rw [List.length_append]
    omega
  have hw_tail_eq : (blocksWordW bs_tail).length = (blocksWordW (bs2 ++ bs1)).length + g := by
    dsimp [bs_tail, g]
    rw [blocksWordW_append]
    simp [blocksWordW, blockWordW_length]
  have hlen_tail_w : (blocksWordW bs_tail).length = w.length := by
    rw [← hrot_eq_w, rotateWordLeft_length]
  have hg_le : g ≤ w.length := by omega
  have hW_eq : (blocksWordW (bs2 ++ bs1)).length = w.length - g := by omega
  rw [hlen_tail, hW_eq, ← hrot_eq_w, ← hrot_eq_w'] at hchain
  exact ⟨rot', g, b_max.gap, hg_ge2, h2k_le, h_mul, hg_le, hchain⟩

private theorem pow_le_imp_le :
    ∀ {e : Nat}, 1 ≤ e → ∀ {a b : Nat}, a ^ e ≤ b ^ e → a ≤ b := by
  intro e he a b hpow
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · have hz : 0 ^ e = 0 := Nat.zero_pow (by omega)
    rw [hz] at hpow
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · exact Nat.le_refl 0
    · have : 1 ≤ a ^ e := one_le_pow_pos a e hapos
      omega
  · rcases Nat.lt_or_ge b a with hgt | hle
    · exfalso
      have hb_lt_a : b ^ e < a ^ e := by
        clear hpow
        induction e with
        | zero => omega
        | succ e ih =>
          rcases Nat.eq_zero_or_pos e with rfl | hepos
          · simpa using hgt
          · have ih' := ih hepos
            rw [Nat.pow_succ, Nat.pow_succ]
            have hb_pow_pos : 0 < b ^ e := one_le_pow_pos b e hbpos
            exact Nat.mul_lt_mul_of_le_of_lt' (Nat.le_of_lt ih') hgt hb_pow_pos
      omega
    · exact hle

private theorem discrepancy_monomial_le {S A D₀ W d b : Nat}
    (hS : 1 ≤ S) (h32 : 3 ^ A ≤ 2 ^ S) (hbW : b ≤ W)
    (hdisc : d * S ≤ A * (W - b) + D₀ * S) :
    3 ^ d * 2 ^ b ≤ 3 ^ D₀ * 2 ^ W := by
  have hp_base : 3 ^ (d * S) ≤ 3 ^ (A * (W - b) + D₀ * S) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hdisc
  have h1 : (3 ^ d) ^ S ≤ (3 ^ D₀ * 2 ^ (W - b)) ^ S := by
    calc (3 ^ d) ^ S = 3 ^ (d * S) := (Nat.pow_mul 3 d S).symm
      _ ≤ 3 ^ (A * (W - b) + D₀ * S) := hp_base
      _ = 3 ^ (A * (W - b)) * 3 ^ (D₀ * S) := Nat.pow_add _ _ _
      _ = (3 ^ A) ^ (W - b) * (3 ^ D₀) ^ S := by rw [Nat.pow_mul, Nat.pow_mul]
      _ ≤ (2 ^ S) ^ (W - b) * (3 ^ D₀) ^ S :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h32 (W - b))
      _ = (2 ^ (W - b)) ^ S * (3 ^ D₀) ^ S := by rw [← Nat.pow_mul, Nat.mul_comm S (W - b), Nat.pow_mul]
      _ = (3 ^ D₀ * 2 ^ (W - b)) ^ S := by rw [Nat.mul_comm, Nat.mul_pow]
  have h_root : 3 ^ d ≤ 3 ^ D₀ * 2 ^ (W - b) := pow_le_imp_le hS h1
  have hW : W - b + b = W := by omega
  calc 3 ^ d * 2 ^ b ≤ (3 ^ D₀ * 2 ^ (W - b)) * 2 ^ b := Nat.mul_le_mul_right _ h_root
    _ = 3 ^ D₀ * (2 ^ (W - b) * 2 ^ b) := by rw [Nat.mul_assoc]
    _ = 3 ^ D₀ * 2 ^ W := by rw [← Nat.pow_add, hW]

private theorem adjSwap_ones_eq {x0 x1 x0' x1' : Bool} (hsw : IsAdjSwapPair (x0, x1) (x0', x1')) :
    shortcutOnes [x0, x1] = shortcutOnes [x0', x1'] := by
  cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;> simp [IsAdjSwapPair] at hsw <;> rfl

private theorem kSwapChain_invariants {k W : Nat} {suf u u' : List Bool}
    (hc : KSwapChain k W suf u u') :
    u.length = u'.length ∧ shortcutOnes u = shortcutOnes u' ∧ u ≠ u' ∧
    ∃ pref_u pref_u', pref_u.length = W + 2 ∧ pref_u'.length = W + 2 ∧
      u = pref_u ++ suf ∧ u' = pref_u' ++ suf ∧ shortcutOnes pref_u = shortcutOnes pref_u' := by
  induction hc with
  | single x0 x1 x0' x1' suf hsw =>
    have hones := isAdjSwapPair_swapOnes hsw
    have hne_head : x0 ≠ x0' := hones.1
    have hne : [x0, x1] ++ suf ≠ [x0', x1'] ++ suf := by
      intro heq
      have h0 : wordAt ([x0, x1] ++ suf) 0 = wordAt ([x0', x1'] ++ suf) 0 := by rw [heq]
      exact hne_head h0
    have ho : shortcutOnes [x0, x1] = shortcutOnes [x0', x1'] := adjSwap_ones_eq hsw
    refine ⟨by simp, ?_, hne, [x0, x1], [x0', x1'], rfl, rfl, rfl, rfl, ho⟩
    change shortcutOnes ([x0, x1] ++ suf) = shortcutOnes ([x0', x1'] ++ suf)
    rw [shortcutOnes_append, shortcutOnes_append, ho]
  | step k W x0 x1 x0' x1' mid suf ur ur' hsw _ ih =>
    obtain ⟨ih_len, ih_ones, _ih_ne, pref_r, pref_r', hpr_len, hpr'_len, hur, hur', hpr_ones⟩ := ih
    have hones := isAdjSwapPair_swapOnes hsw
    have hne : [x0, x1] ++ mid ++ ur ≠ [x0', x1'] ++ mid ++ ur' := by
      intro heq
      have h0 : wordAt ([x0, x1] ++ mid ++ ur) 0 = wordAt ([x0', x1'] ++ mid ++ ur') 0 := by rw [heq]
      exact hones.1 h0
    have ho : shortcutOnes [x0, x1] = shortcutOnes [x0', x1'] := adjSwap_ones_eq hsw
    refine ⟨by simp [ih_len], ?_, hne,
      [x0, x1] ++ mid ++ pref_r, [x0', x1'] ++ mid ++ pref_r',
      by simp [hpr_len]; omega, by simp [hpr'_len]; omega,
      by rw [hur]; simp [List.append_assoc], by rw [hur']; simp [List.append_assoc], ?_⟩
    · change shortcutOnes ([x0, x1] ++ (mid ++ ur)) = shortcutOnes ([x0', x1'] ++ (mid ++ ur'))
      rw [shortcutOnes_append, shortcutOnes_append, shortcutOnes_append, shortcutOnes_append, ho, ih_ones]
    · rw [List.append_assoc, List.append_assoc, shortcutOnes_append, shortcutOnes_append,
        shortcutOnes_append, shortcutOnes_append, ho, hpr_ones]

private theorem drift_pair_cons (a0 a1 : Bool) (rest : List Bool)
    (ha01 : a0 = true ∧ a1 = false ∨ a0 = false ∧ a1 = true) :
    shortcutWordDrift ([a0, a1] ++ rest) =
      3 ^ shortcutOnes rest + 4 * shortcutWordDrift rest + (if a0 then 0 else 3 ^ shortcutOnes rest) := by
  rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [shortcutWordDrift, shortcutOnes] <;> omega

private theorem natDist_dvd_mod_split {d K a b p q : Nat} (hd : 0 < d)
    (h1 : d ∣ natDist a b) (h2 : d ∣ natDist p q) :
    d ∣ natDist (K + a + p) (K + b + q) := by
  rw [natDist_dvd_iff_mod_eq hd] at h1 h2 ⊢
  rw [Nat.add_mod (K + a) p d, Nat.add_mod K a d, h1, h2,
    ← Nat.add_mod K b d, ← Nat.add_mod (K + b) q d]

private theorem list_drop_append_exact (a b : List Bool) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem k_swap_chain_bound_aux
    (S A D₀ : Nat) (hS : 1 ≤ S) (h32 : 3 ^ A ≤ 2 ^ S) (u0 : List Bool)
    (hdisc : ∀ p L : Nat, p + L ≤ u0.length →
      shortcutOnes (subword u0 p L) * S ≤ A * L + D₀ * S)
    {k W : Nat} {suf u u' : List Bool} (hc : KSwapChain k W suf u u') :
    ∀ off : Nat, u = u0.drop off → off + u.length = u0.length →
      3 ^ shortcutOnes suf ∣ natDist (shortcutWordDrift u') (shortcutWordDrift u) ∧
      natDist (shortcutWordDrift u') (shortcutWordDrift u) ≤
        3 ^ shortcutOnes suf * (k * 3 ^ D₀ * 2 ^ W) := by
  induction hc with
  | single x0 x1 x0' x1' suf hsw =>
    intro off _ _
    have hx_mem : (x0 = true ∧ x1 = false ∨ x0 = false ∧ x1 = true) ∧
        (x0' = true ∧ x1' = false ∨ x0' = false ∧ x1' = true) ∧ x0' = !x0 := by
      cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;> simp [IsAdjSwapPair] at hsw ⊢
    have hdu := drift_pair_cons x0 x1 suf hx_mem.1
    have hdu' := drift_pair_cons x0' x1' suf hx_mem.2.1
    have hdist1 : natDist (shortcutWordDrift ([x0', x1'] ++ suf))
        (shortcutWordDrift ([x0, x1] ++ suf)) = 3 ^ shortcutOnes suf := by
      rw [hdu', hdu]
      have hsub : ∀ K a b : Nat, natDist (K + a) (K + b) = natDist a b := by
        intro K a b; unfold natDist; omega
      rw [hsub, hx_mem.2.2]
      cases x0 <;> simp [natDist]
    rw [hdist1]
    refine ⟨Nat.dvd_refl _, ?_⟩
    have hD_pos : 1 ≤ 3 ^ D₀ := one_le_pow_pos 3 D₀ (by decide)
    rw [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.le_mul_of_pos_right _ hD_pos
  | @step k W x0 x1 x0' x1' mid suf ur ur' hsw hc_rest ih =>
    intro off hu_drop hoff_sum
    have ih' := ih (off + 2 + mid.length) (by
      have hdrop : u0.drop (off + 2 + mid.length) = (u0.drop off).drop (2 + mid.length) := by
        rw [List.drop_drop, Nat.add_assoc]
      rw [hdrop, ← hu_drop]
      have hlen2m : ([x0, x1] ++ mid).length = 2 + mid.length := by simp; omega
      rw [← hlen2m]
      exact (list_drop_append_exact ([x0, x1] ++ mid) ur).symm)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hoff_sum; omega)
    obtain ⟨ih_dvd, ih_le⟩ := ih'
    obtain ⟨_ur_len, ur_ones, _ur_ne, pref_r, _pref_r', hpr_len, _hpr'_len, hur, _hur', _hpr_ones⟩ :=
      kSwapChain_invariants hc_rest
    have hx_mem : (x0 = true ∧ x1 = false ∨ x0 = false ∧ x1 = true) ∧
        (x0' = true ∧ x1' = false ∨ x0' = false ∧ x1' = true) ∧ x0' = !x0 := by
      cases x0 <;> cases x1 <;> cases x0' <;> cases x1' <;> simp [IsAdjSwapPair] at hsw ⊢
    let L := shortcutOnes ur
    let C := 3 ^ L * (3 ^ shortcutOnes mid + 4 * shortcutWordDrift mid)
    have hdu : shortcutWordDrift ([x0, x1] ++ mid ++ ur) =
        C + (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) +
        2 ^ (2 + mid.length) * shortcutWordDrift ur := by
      have hmid_ones : shortcutOnes (mid ++ ur) = shortcutOnes mid + L := shortcutOnes_append mid ur
      have hd1 := drift_pair_cons x0 x1 (mid ++ ur) hx_mem.1
      rw [List.append_assoc, hd1, hmid_ones, shortcutWordDrift_append, Nat.mul_add]
      have hpow_l : 3 ^ (shortcutOnes mid + L) = 3 ^ L * 3 ^ shortcutOnes mid := by
        rw [Nat.add_comm, Nat.pow_add]
      have h4_mul : 4 * (3 ^ L * shortcutWordDrift mid) + 4 * (2 ^ mid.length * shortcutWordDrift ur) =
          3 ^ L * (4 * shortcutWordDrift mid) + 2 ^ (2 + mid.length) * shortcutWordDrift ur := by
        rw [Nat.mul_left_comm 4 (3 ^ L), ← Nat.mul_assoc 4 (2 ^ mid.length)]
        have h22 : 4 * 2 ^ mid.length = 2 ^ (2 + mid.length) := by rw [Nat.pow_add]
        rw [h22]
      dsimp only [C, L] at hpow_l h4_mul ⊢
      rw [Nat.mul_add, hpow_l, h4_mul]
      omega
    have hdu' : shortcutWordDrift ([x0', x1'] ++ mid ++ ur') =
        C + (if x0' then 0 else 3 ^ (shortcutOnes mid + L)) +
        2 ^ (2 + mid.length) * shortcutWordDrift ur' := by
      have hmid_ones : shortcutOnes (mid ++ ur') = shortcutOnes mid + L := by
        dsimp [L]; rw [shortcutOnes_append, ur_ones]
      have hd1 := drift_pair_cons x0' x1' (mid ++ ur') hx_mem.2.1
      rw [List.append_assoc, hd1, hmid_ones, shortcutWordDrift_append, Nat.mul_add]
      have hpow_l : 3 ^ (shortcutOnes mid + L) = 3 ^ L * 3 ^ shortcutOnes mid := by
        rw [Nat.add_comm, Nat.pow_add]
      have h4_mul : 4 * (3 ^ L * shortcutWordDrift mid) + 4 * (2 ^ mid.length * shortcutWordDrift ur') =
          3 ^ L * (4 * shortcutWordDrift mid) + 2 ^ (2 + mid.length) * shortcutWordDrift ur' := by
        rw [Nat.mul_left_comm 4 (3 ^ L), ← Nat.mul_assoc 4 (2 ^ mid.length)]
        have h22 : 4 * 2 ^ mid.length = 2 ^ (2 + mid.length) := by rw [Nat.pow_add]
        rw [h22]
      dsimp only [C, L] at hpow_l h4_mul ⊢
      rw [← ur_ones, Nat.mul_add, hpow_l, h4_mul]
      omega
    have hones_L : L = shortcutOnes pref_r + shortcutOnes suf := by
      dsimp [L]; rw [hur, shortcutOnes_append]
    have hhead_dist : natDist (if x0' then 0 else 3 ^ (shortcutOnes mid + L))
        (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) =
        3 ^ shortcutOnes suf * 3 ^ (shortcutOnes mid + shortcutOnes pref_r) := by
      rw [hx_mem.2.2]
      have hdist_ite : natDist (if !x0 then 0 else 3 ^ (shortcutOnes mid + L))
          (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) = 3 ^ (shortcutOnes mid + L) := by
        cases x0 <;> simp [natDist]
      rw [hdist_ite]
      have hexp : shortcutOnes mid + L = shortcutOnes suf + (shortcutOnes mid + shortcutOnes pref_r) := by
        omega
      rw [hexp, Nat.pow_add]
    have hd_pos : 0 < 3 ^ shortcutOnes suf := one_le_pow_pos 3 _ (by decide)
    have h_dvd_hd : 3 ^ shortcutOnes suf ∣
        natDist (if x0' then 0 else 3 ^ (shortcutOnes mid + L))
          (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) := by
      rw [hhead_dist]; exact ⟨_, rfl⟩
    have h_mul_2 : ∀ s x y : Nat, natDist (s * x) (s * y) = s * natDist x y := by
      intro s x y; unfold natDist
      rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
    have h_dvd_tl : 3 ^ shortcutOnes suf ∣
        natDist (2 ^ (2 + mid.length) * shortcutWordDrift ur')
          (2 ^ (2 + mid.length) * shortcutWordDrift ur) := by
      rw [h_mul_2]
      obtain ⟨qd, hqd⟩ := ih_dvd
      exact ⟨2 ^ (2 + mid.length) * qd, by rw [hqd, Nat.mul_left_comm]⟩
    refine ⟨?_, ?_⟩
    · rw [hdu', hdu]
      exact natDist_dvd_mod_split hd_pos h_dvd_hd h_dvd_tl
    · have h_tri : ∀ K a b p q : Nat, natDist (K + a + p) (K + b + q) ≤ natDist a b + natDist p q := by
        intro K a b p q; unfold natDist; omega
      have h_sub_drop : u0.drop (off + 2) = mid ++ pref_r ++ suf := by
        have hdrop2 : u0.drop (off + 2) = (u0.drop off).drop 2 := by
          rw [List.drop_drop, Nat.add_comm off 2]
        rw [hdrop2, ← hu_drop, hur]
        have h2len : ([x0, x1] : List Bool).length = 2 := rfl
        rw [show [x0, x1] ++ mid ++ (pref_r ++ suf) = [x0, x1] ++ (mid ++ pref_r ++ suf) by
          simp [List.append_assoc], ← h2len]
        exact list_drop_append_exact [x0, x1] (mid ++ pref_r ++ suf)
      have h_sub_eq : subword u0 (off + 2) (2 + mid.length + W) = mid ++ pref_r := by
        have hWlen : 2 + mid.length + W = (mid ++ pref_r).length := by
          rw [List.length_append, hpr_len]; omega
        rw [hWlen]
        dsimp [subword]
        rw [h_sub_drop, List.take_left]
      have h_len_ub : off + 2 + (2 + mid.length + W) ≤ u0.length := by
        have hlen_u : ([x0, x1] ++ mid ++ ur).length = 2 + mid.length + (W + 2 + suf.length) := by
          rw [hur]; simp [List.length_append, hpr_len]; omega
        omega
      have hdisc_sub := hdisc (off + 2) (2 + mid.length + W) h_len_ub
      rw [h_sub_eq, shortcutOnes_append] at hdisc_sub
      have h_mono_hd : 3 ^ (shortcutOnes mid + shortcutOnes pref_r) ≤
          3 ^ D₀ * 2 ^ (2 + mid.length + W) := by
        have hz : shortcutOnes (mid ++ pref_r) * S ≤
            A * ((2 + mid.length + W) - 0) + D₀ * S := by
          rw [shortcutOnes_append, Nat.sub_zero]; exact hdisc_sub
        simpa [Nat.mul_one, shortcutOnes_append] using
          discrepancy_monomial_le hS h32 (Nat.zero_le _) hz
      have h_pow_add : 2 ^ (2 + mid.length) * 2 ^ W = 2 ^ (2 + mid.length + W) :=
        (Nat.pow_add 2 (2 + mid.length) W).symm
      rw [hdu', hdu]
      calc natDist (C + (if x0' then 0 else 3 ^ (shortcutOnes mid + L)) + 2 ^ (2 + mid.length) * shortcutWordDrift ur')
            (C + (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) + 2 ^ (2 + mid.length) * shortcutWordDrift ur)
          ≤ natDist (if x0' then 0 else 3 ^ (shortcutOnes mid + L))
              (if x0 then 0 else 3 ^ (shortcutOnes mid + L)) +
            natDist (2 ^ (2 + mid.length) * shortcutWordDrift ur')
              (2 ^ (2 + mid.length) * shortcutWordDrift ur) := h_tri _ _ _ _ _
        _ = 3 ^ shortcutOnes suf * 3 ^ (shortcutOnes mid + shortcutOnes pref_r) +
              2 ^ (2 + mid.length) * natDist (shortcutWordDrift ur') (shortcutWordDrift ur) := by
              rw [hhead_dist, h_mul_2]
        _ ≤ 3 ^ shortcutOnes suf * (3 ^ D₀ * 2 ^ (2 + mid.length + W)) +
              2 ^ (2 + mid.length) * (3 ^ shortcutOnes suf * (k * 3 ^ D₀ * 2 ^ W)) := by
              apply Nat.add_le_add
              · exact Nat.mul_le_mul_left _ h_mono_hd
              · exact Nat.mul_le_mul_left _ ih_le
        _ = 3 ^ shortcutOnes suf * (3 ^ D₀ * 2 ^ (2 + mid.length + W)) +
              3 ^ shortcutOnes suf * (k * 3 ^ D₀ * 2 ^ (2 + mid.length + W)) := by
              congr 1
              rw [Nat.mul_left_comm (2 ^ (2 + mid.length)) (3 ^ shortcutOnes suf)]
              congr 1
              rw [Nat.mul_comm (2 ^ (2 + mid.length)) (k * 3 ^ D₀ * 2 ^ W), Nat.mul_assoc (k * 3 ^ D₀),
                Nat.mul_comm (2 ^ W) (2 ^ (2 + mid.length)), h_pow_add]
        _ = 3 ^ shortcutOnes suf * ((k + 1) * 3 ^ D₀ * 2 ^ (2 + mid.length + W)) := by
              rw [← Nat.mul_add]
              congr 1
              rw [Nat.add_mul k 1 (3 ^ D₀), Nat.one_mul,
                Nat.add_mul (k * 3 ^ D₀) (3 ^ D₀) (2 ^ (2 + mid.length + W)), Nat.add_comm]

/-- **Bounded Cofactor Theorem for `KSwapChain` (`k ≥ 1`, Discrepancy `D₀`):** -/
theorem k_swap_drift_discrepancy_bound
    {k W D₀ : Nat} (_hk : 1 ≤ k) {suf u u' : List Bool}
    (hc : KSwapChain k W suf u u')
    (hS1 : 1 ≤ u.length)
    (h32 : 3 ^ shortcutOnes u ≤ 2 ^ u.length)
    (hdisc : ∀ p L : Nat, p + L ≤ u.length →
      shortcutOnes (subword u p L) * u.length ≤ shortcutOnes u * L + D₀ * u.length) :
    u.length = u'.length ∧ shortcutOnes u = shortcutOnes u' ∧
    ∃ M : Nat,
      natDist (shortcutWordDrift u') (shortcutWordDrift u) = 3 ^ shortcutOnes suf * M ∧
      1 ≤ M ∧ M ≤ k * 3 ^ D₀ * 2 ^ W := by
  obtain ⟨hlen, hones, hne, _⟩ := kSwapChain_invariants hc
  obtain ⟨hdvd, hle⟩ := k_swap_chain_bound_aux u.length (shortcutOnes u) D₀ hS1 h32 u hdisc hc 0
    (by simp) (by simp)
  refine ⟨hlen, hones, natDist (shortcutWordDrift u') (shortcutWordDrift u) / 3 ^ shortcutOnes suf, ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' hdvd).symm
  · have hpos := shortcutWordDrift_natDist_pos_of_ne hlen hones hne
    have hm_eq := (Nat.mul_div_cancel' hdvd).symm
    rcases Nat.eq_zero_or_pos (natDist (shortcutWordDrift u') (shortcutWordDrift u) / 3 ^ shortcutOnes suf) with h0 | hposM
    · rw [h0, Nat.mul_zero, natDist_symm] at hm_eq
      omega
    · exact hposM
  · have hd_pos : 0 < 3 ^ shortcutOnes suf := one_le_pow_pos 3 _ (by decide)
    have hmul_le : 3 ^ shortcutOnes suf *
        (natDist (shortcutWordDrift u') (shortcutWordDrift u) / 3 ^ shortcutOnes suf) ≤
        3 ^ shortcutOnes suf * (k * 3 ^ D₀ * 2 ^ W) := by
      rw [Nat.mul_div_cancel' hdvd]
      exact hle
    exact (Nat.mul_le_mul_left_iff hd_pos).mp hmul_le

/-- **Exponential Gap Bound for Quasi-Balanced `k`-Swap Cycles:**
    any nontrivial cycle with circular discrepancy `D₀` and a `k`-swap cyclic shift satisfies
    `2 ^ ((S + k - 1) / k) ≤ k * 3 ^ D₀ * (K * S ^ κ + 1)` and `2 ^ (S / k) ≤ k * 3 ^ D₀ * (K * S ^ κ + 1)`. -/
theorem scaledRhinForm_quasi_balanced_k_swap_bound {K κ : Nat}
    (hs : ScaledRhinForm23 K κ)
    (S x r k D₀ : Nat) (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : iterShortcut S x = x)
    (hnontriv : ¬ (x = 1 ∨ x = 2))
    (hdisc : HasWordDiscrepancy D₀ (parityVec S x))
    (hswap : CircularKSwapBlocks k (parityVec S x) (rotateWordLeft r (parityVec S x))) :
    2 * k ≤ S ∧
    2 ^ ((S + k - 1) / k) ≤ k * 3 ^ D₀ * (K * S ^ κ + 1) ∧
    2 ^ (S / k) ≤ k * 3 ^ D₀ * (K * S ^ κ + 1) := by
  obtain ⟨hA_ge, hS_ge⟩ := shortcut_cycle_min_period_24727 hS hx hcyc hnontriv
  obtain ⟨t, g, suf, hg2, h2k_le, hS_le_kg, hg_le, hchain⟩ :=
    circularKSwapBlocks_rotates_to_short_span hk hswap
  let w := parityVec S x
  have hw_len : w.length = S := parityVec_length S x
  rw [hw_len] at h2k_le hS_le_kg hg_le hchain
  have hcyc_x : iterShortcut S (iterShortcut t x) = iterShortcut t x := by
    rw [← iterShortcut_add t S x, Nat.add_comm t S, iterShortcut_add S t x, hcyc]
  have hcyc_r : iterShortcut S (iterShortcut r x) = iterShortcut r x := by
    rw [← iterShortcut_add r S x, Nat.add_comm r S, iterShortcut_add S r x, hcyc]
  have hcyc_y : iterShortcut S (iterShortcut t (iterShortcut r x)) = iterShortcut t (iterShortcut r x) := by
    rw [← iterShortcut_add t S (iterShortcut r x), Nat.add_comm t S,
      iterShortcut_add S t (iterShortcut r x), hcyc_r]
  have hpv_u : parityVec S (iterShortcut t x) = rotateWordLeft t (parityVec S x) :=
    parityVec_cycle_rotate t hcyc
  have hpv_r : parityVec S (iterShortcut r x) = rotateWordLeft r (parityVec S x) :=
    parityVec_cycle_rotate r hcyc
  have hpv_u' : parityVec S (iterShortcut t (iterShortcut r x)) =
      rotateWordLeft t (rotateWordLeft r (parityVec S x)) := by
    rw [← hpv_r]
    exact parityVec_cycle_rotate t hcyc_r
  have hchain' : KSwapChain k (S - g) suf
      (parityVec S (iterShortcut t x)) (parityVec S (iterShortcut t (iterShortcut r x))) := by
    rw [hpv_u, hpv_u']
    exact hchain
  have hu_len : (parityVec S (iterShortcut t x)).length = S := parityVec_length S _
  have hA_eq_u : shortcutOnes (parityVec S (iterShortcut t x)) = shortcutOnes (parityVec S x) := by
    rw [hpv_u]
    exact shortcutOnes_rotateWordLeft_all t (parityVec S x)
  have hA1 : 1 ≤ shortcutOnes (parityVec S x) := by omega
  have hdio_u := parityVec_shortcut_diophantine S (iterShortcut t x)
  rw [hcyc_x, hA_eq_u] at hdio_u
  have hx_rot_pos : 1 ≤ iterShortcut t x := iterShortcut_pos t x hx
  have hC_pos : 1 ≤ shortcutWordDrift (parityVec S (iterShortcut t x)) := by
    have h_pos_all : ∀ (z : List Bool), 1 ≤ shortcutOnes z → 1 ≤ shortcutWordDrift z := by
      intro z hz
      induction z with
      | nil => simp [shortcutOnes] at hz
      | cons b bs ihz =>
        cases b with
        | false =>
          simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
          simp only [shortcutWordDrift]
          have := ihz hz; omega
        | true =>
          simp only [shortcutWordDrift]
          have := one_le_pow_pos 3 (shortcutOnes bs) (by decide)
          omega
    exact h_pos_all _ (by rw [hA_eq_u]; exact hA1)
  obtain ⟨hpow_lt, hDu⟩ := cycle_pow3_lt_and_mul_eq hx_rot_pos hC_pos hdio_u
  have hdisc_u : ∀ p L : Nat, p + L ≤ (parityVec S (iterShortcut t x)).length →
      shortcutOnes (subword (parityVec S (iterShortcut t x)) p L) *
        (parityVec S (iterShortcut t x)).length ≤
      shortcutOnes (parityVec S (iterShortcut t x)) * L +
        D₀ * (parityVec S (iterShortcut t x)).length := by
    intro p L hpl
    rw [hu_len, hA_eq_u]
    have hdu := hdisc t p L (by rw [hw_len]; rw [hu_len] at hpl; exact hpl)
    rw [hw_len, ← hpv_u] at hdu
    exact hdu
  obtain ⟨_, hones_eq, M, hdist_eq, hM1, hM_le⟩ :=
    k_swap_drift_discrepancy_bound hk hchain' (by rw [hu_len]; exact hS)
      (by rw [hu_len, hA_eq_u]; exact Nat.le_of_lt hpow_lt) hdisc_u
  have hdio_u' := parityVec_shortcut_diophantine S (iterShortcut t (iterShortcut r x))
  rw [hcyc_y, ← hones_eq, hA_eq_u] at hdio_u'
  have hpow_le_u' : 3 ^ shortcutOnes (parityVec S x) * iterShortcut t (iterShortcut r x) ≤
      2 ^ S * iterShortcut t (iterShortcut r x) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hpow_lt)
  have hDu' : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) * iterShortcut t (iterShortcut r x) =
      shortcutWordDrift (parityVec S (iterShortcut t (iterShortcut r x))) := by
    rw [Nat.sub_mul]
    omega
  have hdvd_dist : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) ∣
      natDist (shortcutWordDrift (parityVec S (iterShortcut t (iterShortcut r x))))
        (shortcutWordDrift (parityVec S (iterShortcut t x))) := by
    refine ⟨natDist (iterShortcut t (iterShortcut r x)) (iterShortcut t x), ?_⟩
    rw [← hDu, ← hDu']
    unfold natDist
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]
  rw [hdist_eq] at hdvd_dist
  have hD_dist : natDist (2 ^ S) (3 ^ shortcutOnes (parityVec S x)) =
      2 ^ S - 3 ^ shortcutOnes (parityVec S x) := by
    unfold natDist; omega
  have hcop23 := coprime_23_of_natDist_pow hA1 hS
  rw [hD_dist] at hcop23
  have hcop3 : Nat.Coprime (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) (3 ^ shortcutOnes suf) :=
    hcop23.2.pow_right _
  have hdvd_M : (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) ∣ M :=
    hcop3.dvd_of_dvd_mul_left hdvd_dist
  have hD_le_M : 2 ^ S - 3 ^ shortcutOnes (parityVec S x) ≤ M := Nat.le_of_dvd hM1 hdvd_M
  have h_rhin := hs (shortcutOnes (parityVec S x)) S (by omega) hpow_lt
  have h_pow2_ub : 2 ^ S ≤ (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) * (K * S ^ κ + 1) := by
    have h_split : 2 ^ S = (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) +
        3 ^ shortcutOnes (parityVec S x) := by omega
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h_bound_S : 2 ^ S ≤ k * 3 ^ D₀ * 2 ^ (S - g) * (K * S ^ κ + 1) := by
    calc 2 ^ S ≤ (2 ^ S - 3 ^ shortcutOnes (parityVec S x)) * (K * S ^ κ + 1) := h_pow2_ub
      _ ≤ M * (K * S ^ κ + 1) := Nat.mul_le_mul_right _ hD_le_M
      _ ≤ (k * 3 ^ D₀ * 2 ^ (S - g)) * (K * S ^ κ + 1) := Nat.mul_le_mul_right _ hM_le
  have h_pow_split : 2 ^ S = 2 ^ (S - g) * 2 ^ g := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hg_le]
  rw [h_pow_split, Nat.mul_comm (k * 3 ^ D₀) (2 ^ (S - g)),
    Nat.mul_assoc (2 ^ (S - g)) (k * 3 ^ D₀) (K * S ^ κ + 1)] at h_bound_S
  have h2g : 2 ^ g ≤ k * 3 ^ D₀ * (K * S ^ κ + 1) :=
    (Nat.mul_le_mul_left_iff (one_le_pow_pos 2 (S - g) (by decide))).mp h_bound_S
  have h_ceil_le_g : (S + k - 1) / k ≤ g := by
    have hk_pos : 0 < k := hk
    have hlt_mul : S + k - 1 < (g + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm g k]
      omega
    have hdiv_lt : (S + k - 1) / k < g + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k (g + 1)]; exact hlt_mul)
    omega
  have h_floor_le_ceil : S / k ≤ (S + k - 1) / k :=
    Nat.div_le_div_right (by omega : S ≤ S + k - 1)
  refine ⟨h2k_le, ?_, ?_⟩
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h_ceil_le_g) h2g
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans h_floor_le_ceil h_ceil_le_g)) h2g

/-- **Result B — Unconditional Quasi-Balanced `k`-Swap Cycle Exclusion:**
    under `ScaledRhinForm23 K κ` (`K ≤ 11801^28`, `κ ≤ 85`), no nontrivial cycle of discrepancy `≤ D₀`
    can admit a circular `k`-swap shift whenever `86 * bitLen S + 2 * D₀ + 393 ≤ S / k`
    (satisfied for every fixed `k` and `D₀` as `S → ∞`). -/
theorem scaledRhinForm_implies_no_quasi_balanced_k_swap_cycles {K κ : Nat}
    (hK : K ≤ 11801 ^ 28) (hκ : κ ≤ 85) (hs : ScaledRhinForm23 K κ)
    (S x r k D₀ : Nat) (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : iterShortcut S x = x)
    (hdisc : HasWordDiscrepancy D₀ (parityVec S x))
    (hswap : CircularKSwapBlocks k (parityVec S x) (rotateWordLeft r (parityVec S x)))
    (hgap : 86 * bitLen S + 2 * D₀ + 393 ≤ S / k) :
    x = 1 ∨ x = 2 := by
  apply Classical.byContradiction
  intro hnontriv
  obtain ⟨h2k_le, _, h_exp_le⟩ :=
    scaledRhinForm_quasi_balanced_k_swap_bound hs S x r k D₀ hS hx hk hcyc hnontriv hdisc hswap
  have h_k_le_S : k ≤ S := by omega
  have hS_lt : S < 2 ^ bitLen S := lt_two_pow_bitLen S
  have hk_lt : k < 2 ^ bitLen S := Nat.lt_of_le_of_lt h_k_le_S hS_lt
  have hS_pow : S ^ κ ≤ 2 ^ (85 * bitLen S) := by
    have hmul85 : bitLen S * 85 = 85 * bitLen S := Nat.mul_comm _ _
    calc S ^ κ ≤ S ^ 85 := Nat.pow_le_pow_right hS hκ
      _ ≤ (2 ^ bitLen S) ^ 85 := Nat.pow_le_pow_left (Nat.le_of_lt hS_lt) 85
      _ = 2 ^ (bitLen S * 85) := (Nat.pow_mul 2 (bitLen S) 85).symm
      _ = 2 ^ (85 * bitLen S) := by rw [hmul85]
  have hK_le : K ≤ 2 ^ 196 * 2 ^ 196 := by
    have h11801 : (11801 : Nat) ≤ 2 ^ 14 := by decide
    have hmul196 : 14 * 14 = 196 := by decide
    have h14 : 11801 ^ 14 ≤ 2 ^ 196 := by
      calc 11801 ^ 14 ≤ (2 ^ 14) ^ 14 := Nat.pow_le_pow_left h11801 14
        _ = 2 ^ (14 * 14) := (Nat.pow_mul 2 14 14).symm
        _ = 2 ^ 196 := by rw [hmul196]
    calc K ≤ 11801 ^ 28 := hK
      _ = 11801 ^ (14 + 14) := rfl
      _ = 11801 ^ 14 * 11801 ^ 14 := Nat.pow_add 11801 14 14
      _ ≤ 2 ^ 196 * 2 ^ 196 := Nat.mul_le_mul h14 h14
  have hKS1 : K * S ^ κ + 1 ≤ 2 ^ (85 * bitLen S + 393) := by
    have hKS : K * S ^ κ ≤ 2 ^ (85 * bitLen S + 392) := by
      calc K * S ^ κ ≤ (2 ^ 196 * 2 ^ 196) * 2 ^ (85 * bitLen S) := Nat.mul_le_mul hK_le hS_pow
        _ = 2 ^ 196 * (2 ^ 196 * 2 ^ (85 * bitLen S)) := Nat.mul_assoc _ _ _
        _ = 2 ^ 196 * 2 ^ (196 + 85 * bitLen S) := by rw [← Nat.pow_add]
        _ = 2 ^ (196 + (196 + 85 * bitLen S)) := (Nat.pow_add 2 196 _).symm
        _ = 2 ^ (85 * bitLen S + 392) := by congr 1; omega
    have h1 : 1 ≤ 2 ^ (85 * bitLen S + 392) := one_le_pow_pos 2 _ (by decide)
    rw [Nat.pow_succ]
    omega
  have h3_D0 : 3 ^ D₀ ≤ 2 ^ (2 * D₀) := by
    have h22 : 2 ^ 2 = 4 := rfl
    calc 3 ^ D₀ ≤ 4 ^ D₀ := Nat.pow_le_pow_left (by decide : 3 ≤ 4) D₀
      _ = (2 ^ 2) ^ D₀ := by rw [h22]
      _ = 2 ^ (2 * D₀) := (Nat.pow_mul 2 2 D₀).symm
  have hexp_sum : bitLen S + (2 * D₀ + (85 * bitLen S + 393)) = 86 * bitLen S + 2 * D₀ + 393 := by
    omega
  have h_strict : k * 3 ^ D₀ * (K * S ^ κ + 1) < 2 ^ (86 * bitLen S + 2 * D₀ + 393) := by
    calc k * 3 ^ D₀ * (K * S ^ κ + 1)
        ≤ k * (2 ^ (2 * D₀) * 2 ^ (85 * bitLen S + 393)) := by
            rw [Nat.mul_assoc k (3 ^ D₀)]
            exact Nat.mul_le_mul_left k (Nat.mul_le_mul h3_D0 hKS1)
      _ < 2 ^ bitLen S * (2 ^ (2 * D₀) * 2 ^ (85 * bitLen S + 393)) := by
            exact Nat.mul_lt_mul_of_pos_right hk_lt
              (Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) (one_le_pow_pos 2 _ (by decide)))
      _ = 2 ^ (bitLen S + (2 * D₀ + (85 * bitLen S + 393))) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (86 * bitLen S + 2 * D₀ + 393) := by rw [hexp_sum]
  have h_exp_gap : 2 ^ (86 * bitLen S + 2 * D₀ + 393) ≤ 2 ^ (S / k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hgap
  omega

end CollatzLean

