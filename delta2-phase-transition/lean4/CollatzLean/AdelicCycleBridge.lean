import CollatzLean.TwoAdicConjugacy
import CollatzLean.LanglandsBridge
import CollatzLean.SimonsDeWeger

namespace CollatzLean

/-!
# Phase 13D: `2`-Adic Bohm–Sontacchi Equation & Periodic Shift Conjugacy Bridge

Unifies `TwoAdicConjugacy.lean` (`parityMap`, `invParityMap`, `bernstein_lagarias_conjugacy`),
`SimonsDeWeger.lean` (`shortcutOddSteps`, `collatz_cycle_to_shortcut_cycle`), and `LanglandsBridge.lean`:

1. `add2Adic` & `mulNat2Adic`: continuous projective addition and scalar multiplication on
   `TwoAdicInt = ℤ₂`, compatible with `TwoAdicInt.ofNat : ℕ → ℤ₂`.
2. `shortcut_bohm_sontacchi` & `two_adic_shortcut_bohm_sontacchi`: lifts the exact compressed
   Bohm–Sontacchi Diophantine equation `2^t * T_sc^t(x) = 3^(o_t(x)) * x + D_t(x)` continuously
   from `ℕ` to all profinite `x ∈ ℤ₂` (`mulNat2Adic (2^t) (iterShortcut2Adic t x) = ...`).
3. `bernstein_lagarias_periodic_iff`: proves exact periodic bijection
   `iterShortcut2Adic p x = x ↔ iterShift2Adic p (parityMap x) = parityMap x`.
4. `no_nontrivial_cycles_iff_two_adic_shift`: proves that the open global cycle conjecture
   `NoNontrivialCycles` over `ℤ_{>0}` is equivalent to saying every periodic `2`-adic shift point
   whose inverse `invParityMap y` lies in `ℕ_{≥1}` can only be `1` or `2`.
-/

private theorem mod_pow_succ_ab (z k : Nat) : (z % 2 ^ (k + 1)) % 2 ^ k = z % 2 ^ k :=
  Nat.mod_mod_of_dvd z ⟨2, Nat.pow_succ 2 k⟩

/-- Continuous addition on projective `ℤ₂`. -/
def add2Adic (x y : TwoAdicInt) : TwoAdicInt where
  approx k := (x.approx k + y.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  coherent k := by
    rw [mod_pow_succ_ab]
    calc
      (x.approx (k + 1) + y.approx (k + 1)) % 2 ^ k
          = (x.approx (k + 1) % 2 ^ k + y.approx (k + 1) % 2 ^ k) % 2 ^ k :=
              Nat.add_mod (x.approx (k + 1)) (y.approx (k + 1)) (2 ^ k)
      _ = (x.approx k + y.approx k) % 2 ^ k := by rw [x.coherent k, y.coherent k]

/-- Continuous natural-number scalar multiplication on projective `ℤ₂`. -/
def mulNat2Adic (c : Nat) (x : TwoAdicInt) : TwoAdicInt where
  approx k := (c * x.approx k) % 2 ^ k
  bounded k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  coherent k := by
    rw [mod_pow_succ_ab]
    calc
      (c * x.approx (k + 1)) % 2 ^ k
          = ((c % 2 ^ k) * (x.approx (k + 1) % 2 ^ k)) % 2 ^ k :=
              Nat.mul_mod c (x.approx (k + 1)) (2 ^ k)
      _ = ((c % 2 ^ k) * (x.approx k)) % 2 ^ k := by rw [x.coherent k]
      _ = ((c % 2 ^ k) * (x.approx k % 2 ^ k)) % 2 ^ k := by rw [Nat.mod_eq_of_lt (x.bounded k)]
      _ = (c * x.approx k) % 2 ^ k := (Nat.mul_mod c (x.approx k) (2 ^ k)).symm

theorem add2Adic_ofNat (a b : Nat) :
    add2Adic (TwoAdicInt.ofNat a) (TwoAdicInt.ofNat b) = TwoAdicInt.ofNat (a + b) := by
  apply TwoAdicInt.ext
  intro k
  simp only [add2Adic, TwoAdicInt.ofNat]
  exact (Nat.add_mod a b (2 ^ k)).symm

theorem mulNat2Adic_ofNat (c n : Nat) :
    mulNat2Adic c (TwoAdicInt.ofNat n) = TwoAdicInt.ofNat (c * n) := by
  apply TwoAdicInt.ext
  intro k
  simp only [mulNat2Adic, TwoAdicInt.ofNat]
  have hc : (c * (n % 2 ^ k)) % 2 ^ k = ((c % 2 ^ k) * ((n % 2 ^ k) % 2 ^ k)) % 2 ^ k :=
    Nat.mul_mod c (n % 2 ^ k) (2 ^ k)
  rw [Nat.mod_mod] at hc
  rw [hc]
  exact (Nat.mul_mod c n (2 ^ k)).symm

theorem iterShortcut2Adic_ofNat (k n : Nat) :
    iterShortcut2Adic k (TwoAdicInt.ofNat n) = TwoAdicInt.ofNat (iterShortcut k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterShortcut2Adic, iterShortcut]
    rw [shortcut2Adic_ofNat, ih (shortcutStep n)]

/-- Compressed Bohm–Sontacchi drift term `D_k(n)` satisfying
    `2^k * iterShortcut k n = 3^(shortcutOddSteps k n) * n + shortcutDrift k n`. -/
def shortcutDrift : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if n % 2 = 0 then 2 * shortcutDrift k (shortcutStep n)
    else 3 ^ (shortcutOddSteps k (shortcutStep n)) + 2 * shortcutDrift k (shortcutStep n)

/-- Compressed Bohm–Sontacchi Identity over `ℕ`. -/
theorem shortcut_bohm_sontacchi (k n : Nat) :
    2 ^ k * iterShortcut k n = 3 ^ (shortcutOddSteps k n) * n + shortcutDrift k n := by
  induction k generalizing n with
  | zero => simp [iterShortcut, shortcutOddSteps, shortcutDrift]
  | succ k ih =>
    have ih' := ih (shortcutStep n)
    have hmul2 :
        2 ^ (k + 1) * iterShortcut (k + 1) n =
          2 * (2 ^ k * iterShortcut k (shortcutStep n)) := by
      simp only [iterShortcut]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul2, ih']
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hs : 2 * shortcutStep n = n := by
        unfold shortcutStep
        simp only [hpar, ↓reduceIte]
        omega
      have hod : shortcutOddSteps (k + 1) n = shortcutOddSteps k (shortcutStep n) := by
        simp [shortcutOddSteps, hpar]
      have hdr : shortcutDrift (k + 1) n = 2 * shortcutDrift k (shortcutStep n) := by
        simp [shortcutDrift, hpar]
      rw [hod, hdr, Nat.mul_add, Nat.mul_left_comm 2 (3 ^ _), hs]
    · have hne : n % 2 ≠ 0 := by omega
      have hs : 2 * shortcutStep n = 3 * n + 1 := by
        unfold shortcutStep
        simp only [hne, ↓reduceIte]
        omega
      have hod : shortcutOddSteps (k + 1) n = 1 + shortcutOddSteps k (shortcutStep n) := by
        simp [shortcutOddSteps, hpar]
      have hdr : shortcutDrift (k + 1) n =
          3 ^ shortcutOddSteps k (shortcutStep n) + 2 * shortcutDrift k (shortcutStep n) := by
        simp [shortcutDrift, hne]
      rw [hod, hdr, Nat.pow_add, Nat.pow_one, Nat.mul_add, Nat.mul_left_comm 2 (3 ^ _), hs]
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ _)]
      omega

theorem shortcut_stats_periodic_two_pow :
    ∀ (k m n : Nat), m % 2 ^ k = n % 2 ^ k →
      shortcutOddSteps k m = shortcutOddSteps k n ∧
      shortcutDrift k m = shortcutDrift k n := by
  intro k
  induction k with
  | zero =>
    intro m n _
    simp [shortcutOddSteps, shortcutDrift]
  | succ k ih =>
    intro m n hmod
    obtain ⟨hpar, hstep⟩ := shortcutStep_congr_mod_pow k m n hmod
    obtain ⟨ih_o, ih_d⟩ := ih (shortcutStep m) (shortcutStep n) hstep
    simp only [shortcutOddSteps, shortcutDrift, hpar, ih_o, ih_d]
    trivial

private theorem iterShortcut_congr_mod_pow :
    ∀ (t k m n : Nat), m % 2 ^ (k + t) = n % 2 ^ (k + t) →
      (iterShortcut t m) % 2 ^ k = (iterShortcut t n) % 2 ^ k := by
  intro t
  induction t with
  | zero =>
    intro k m n h
    simpa [iterShortcut] using h
  | succ t ih =>
    intro k m n h
    have hsplit : k + (t + 1) = (k + t) + 1 := by omega
    rw [hsplit] at h
    obtain ⟨_, hstep⟩ := shortcutStep_congr_mod_pow (k + t) m n h
    simp only [iterShortcut]
    exact ih k (shortcutStep m) (shortcutStep n) hstep

private theorem twoAdic_coherent_le (x : TwoAdicInt) :
    ∀ d a, (x.approx (a + d)) % 2 ^ a = x.approx a := by
  intro d
  induction d with
  | zero =>
    intro a
    exact Nat.mod_eq_of_lt (x.bounded a)
  | succ d ih =>
    intro a
    have hdvd : 2 ^ a ∣ 2 ^ (a + d) := by
      rw [Nat.pow_add]
      exact ⟨2 ^ d, rfl⟩
    have hcoh : (x.approx (a + d + 1)) % 2 ^ (a + d) = x.approx (a + d) := x.coherent (a + d)
    rw [← Nat.add_assoc]
    calc
      (x.approx (a + d + 1)) % 2 ^ a
          = ((x.approx (a + d + 1)) % 2 ^ (a + d)) % 2 ^ a :=
              (Nat.mod_mod_of_dvd (x.approx (a + d + 1)) hdvd).symm
      _ = (x.approx (a + d)) % 2 ^ a := by rw [hcoh]
      _ = x.approx a := ih a

private theorem iterShortcut2Adic_approx (t k : Nat) (x : TwoAdicInt) :
    (iterShortcut2Adic t x).approx k = (iterShortcut t (x.approx (k + t))) % 2 ^ k := by
  induction t generalizing k x with
  | zero =>
    simp only [iterShortcut2Adic, iterShortcut, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (x.bounded k)).symm
  | succ t ih =>
    simp only [iterShortcut2Adic]
    rw [ih k (shortcut2Adic x)]
    simp only [shortcut2Adic]
    have hmod :
        ((shortcutStep (x.approx (k + t + 1))) % 2 ^ (k + t)) % 2 ^ (k + t) =
          (shortcutStep (x.approx (k + t + 1))) % 2 ^ (k + t) :=
      Nat.mod_mod (shortcutStep (x.approx (k + t + 1))) (2 ^ (k + t))
    have heq := iterShortcut_congr_mod_pow t k
      ((shortcutStep (x.approx (k + t + 1))) % 2 ^ (k + t))
      (shortcutStep (x.approx (k + t + 1))) hmod
    rw [heq]
    rfl

/-- Continuous `2`-Adic Shortcut Bohm–Sontacchi Equation over `ℤ₂`:
    for every step count `t : Nat` and profinite `x : TwoAdicInt`,
    `2^t * T_sc^t(x) = 3^(o_t(x mod 2^t)) * x + D_t(x mod 2^t)` in `ℤ₂`. -/
theorem two_adic_shortcut_bohm_sontacchi (t : Nat) (x : TwoAdicInt) :
    mulNat2Adic (2 ^ t) (iterShortcut2Adic t x) =
      add2Adic (mulNat2Adic (3 ^ shortcutOddSteps t (x.approx t)) x)
        (TwoAdicInt.ofNat (shortcutDrift t (x.approx t))) := by
  apply TwoAdicInt.ext
  intro k
  simp only [mulNat2Adic, add2Adic, TwoAdicInt.ofNat]
  rw [iterShortcut2Adic_approx t k x]
  have hl_mod :
      (2 ^ t * ((iterShortcut t (x.approx (k + t))) % 2 ^ k)) % 2 ^ k =
        (2 ^ t * iterShortcut t (x.approx (k + t))) % 2 ^ k := by
    have h1 := Nat.mul_mod (2 ^ t) ((iterShortcut t (x.approx (k + t))) % 2 ^ k) (2 ^ k)
    rw [Nat.mod_mod] at h1
    rw [h1]
    exact (Nat.mul_mod (2 ^ t) (iterShortcut t (x.approx (k + t))) (2 ^ k)).symm
  rw [hl_mod, shortcut_bohm_sontacchi t (x.approx (k + t))]
  have hcoh_t : (x.approx (k + t)) % 2 ^ t = (x.approx t) % 2 ^ t := by
    rw [Nat.add_comm k t, twoAdic_coherent_le x k t, Nat.mod_eq_of_lt (x.bounded t)]
  obtain ⟨hod_eq, hdr_eq⟩ :=
    shortcut_stats_periodic_two_pow t (x.approx (k + t)) (x.approx t) hcoh_t
  rw [hod_eq, hdr_eq]
  have hcoh_k : (x.approx (k + t)) % 2 ^ k = x.approx k := twoAdic_coherent_le x t k
  have hr1 :
      (3 ^ shortcutOddSteps t (x.approx t) * x.approx (k + t) +
          shortcutDrift t (x.approx t)) % 2 ^ k =
        (((3 ^ shortcutOddSteps t (x.approx t) * x.approx (k + t)) % 2 ^ k) +
          (shortcutDrift t (x.approx t) % 2 ^ k)) % 2 ^ k :=
    Nat.add_mod _ _ (2 ^ k)
  have hm_k :
      (3 ^ shortcutOddSteps t (x.approx t) * x.approx (k + t)) % 2 ^ k =
        (3 ^ shortcutOddSteps t (x.approx t) * x.approx k) % 2 ^ k := by
    calc
      (3 ^ shortcutOddSteps t (x.approx t) * x.approx (k + t)) % 2 ^ k
          = ((3 ^ shortcutOddSteps t (x.approx t) % 2 ^ k) * (x.approx (k + t) % 2 ^ k)) % 2 ^ k :=
              Nat.mul_mod _ _ (2 ^ k)
      _ = ((3 ^ shortcutOddSteps t (x.approx t) % 2 ^ k) * x.approx k) % 2 ^ k := by rw [hcoh_k]
      _ = ((3 ^ shortcutOddSteps t (x.approx t) % 2 ^ k) * (x.approx k % 2 ^ k)) % 2 ^ k := by
            rw [Nat.mod_eq_of_lt (x.bounded k)]
      _ = (3 ^ shortcutOddSteps t (x.approx t) * x.approx k) % 2 ^ k :=
            (Nat.mul_mod _ _ (2 ^ k)).symm
  rw [hr1, hm_k]

/-- Bernstein–Lagarias Periodic-Point Bijection over `ℤ₂`:
    `x` is `p`-periodic under `shortcut2Adic` iff `parityMap x` is `p`-periodic under `shift2Adic`. -/
theorem bernstein_lagarias_periodic_iff (p : Nat) (x : TwoAdicInt) :
    iterShortcut2Adic p x = x ↔ iterShift2Adic p (parityMap x) = parityMap x := by
  constructor
  · intro hcyc
    rw [← bernstein_lagarias_iter_conjugacy p x, hcyc]
  · intro hshift
    rw [← bernstein_lagarias_iter_conjugacy p x] at hshift
    have hinv := congrArg invParityMap hshift
    rw [parityMap_left_inv, parityMap_left_inv] at hinv
    exact hinv

private theorem iterShortcut_one_or_two (q m : Nat) (hm : m = 1 ∨ m = 2) :
    iterShortcut q m = 1 ∨ iterShortcut q m = 2 := by
  induction q generalizing m with
  | zero => exact hm
  | succ q ih =>
    simp only [iterShortcut]
    apply ih
    rcases hm with rfl | rfl <;> simp [shortcutStep]

private theorem iterShortcut_four_reaches_one_or_two (p : Nat) (hp : 1 ≤ p) :
    iterShortcut p 4 = 1 ∨ iterShortcut p 4 = 2 := by
  have hp_split : p = 1 + (p - 1) := by omega
  rw [hp_split, iterShortcut_add]
  have h1 : iterShortcut 1 4 = 2 := rfl
  rw [h1]
  exact iterShortcut_one_or_two (p - 1) 2 (Or.inr rfl)

private theorem iterShortcut_embeds_pos (m z : Nat) (hm : 1 ≤ m) :
    ∃ k, 1 ≤ k ∧ iterCollatz k z = iterShortcut m z := by
  cases m with
  | zero => omega
  | succ m' =>
    obtain ⟨k', hk'⟩ := iterShortcut_embeds m' (shortcutStep z)
    rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
    · refine ⟨1 + k', by omega, ?_⟩
      rw [iterCollatz_add]
      have h1c : iterCollatz 1 z = shortcutStep z := by
        simp [iterCollatz, collatzStep, shortcutStep, hz0]
      rw [h1c, hk']
      rfl
    · refine ⟨2 + k', by omega, ?_⟩
      rw [iterCollatz_add]
      have hne : z % 2 ≠ 0 := by omega
      have h1c : collatzStep z = 3 * z + 1 := by unfold collatzStep; simp [hne]
      have hev : (3 * z + 1) % 2 = 0 := by omega
      have h2c : collatzStep (3 * z + 1) = (3 * z + 1) / 2 := by unfold collatzStep; simp [hev]
      have h2c_it : iterCollatz 2 z = shortcutStep z := by
        simp only [iterCollatz, h1c, h2c]
        unfold shortcutStep
        simp [hne]
      rw [h2c_it, hk']
      rfl

/-- Exact `2`-Adic Shift Reformulation of Global Cycle Exclusion:
    `NoNontrivialCycles` holds over `ℕ_{≥1}` iff no periodic sequence `y ∈ ℤ₂` (`iterShift2Adic p y = y`)
    has `invParityMap y = TwoAdicInt.ofNat n` with `n ∉ {1, 2}`. -/
theorem no_nontrivial_cycles_iff_two_adic_shift :
    NoNontrivialCycles ↔
      ∀ (p : Nat) (y : TwoAdicInt) (n : Nat),
        1 ≤ p → iterShift2Adic p y = y → 1 ≤ n →
        invParityMap y = TwoAdicInt.ofNat n → n = 1 ∨ n = 2 := by
  constructor
  · intro hNNC p y n hp hshift hn hinv
    have hy : y = parityMap (TwoAdicInt.ofNat n) := by
      have hr := congrArg parityMap hinv
      rw [parityMap_right_inv] at hr
      exact hr
    rw [hy] at hshift
    have hsc2 := (bernstein_lagarias_periodic_iff p (TwoAdicInt.ofNat n)).mpr hshift
    rw [iterShortcut2Adic_ofNat] at hsc2
    have hsc : iterShortcut p n = n := ofNat_injective (iterShortcut p n) n hsc2
    obtain ⟨q, hq_pos, hq⟩ := iterShortcut_embeds_pos p n hp
    have hp_col : iterCollatz q n = n := by rw [hq, hsc]
    rcases hNNC n q hn hq_pos hp_col with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases iterShortcut_four_reaches_one_or_two p hp with h4 | h4 <;> omega
  · intro hshift m q hm hq hcyc
    rcases Nat.eq_zero_or_pos q with rfl | _
    · omega
    · by_cases htriv : m = 1 ∨ m = 2 ∨ m = 4
      · exact htriv
      · exfalso
        obtain ⟨r, x, _, hrx, hx_pos, _, hS_pos, _, _, _, hsc_x, _⟩ :=
          collatz_cycle_to_shortcut_cycle m q hm hq hcyc
        let p := evenSteps q m
        have hsc2 : iterShortcut2Adic p (TwoAdicInt.ofNat x) = TwoAdicInt.ofNat x := by
          rw [iterShortcut2Adic_ofNat, hsc_x]
        have hper := (bernstein_lagarias_periodic_iff p (TwoAdicInt.ofNat x)).mp hsc2
        have hinv : invParityMap (parityMap (TwoAdicInt.ofNat x)) = TwoAdicInt.ofNat x :=
          parityMap_left_inv (TwoAdicInt.ofNat x)
        have hx12 := hshift p (parityMap (TwoAdicInt.ofNat x)) x hS_pos hper hx_pos hinv
        have hreach_x : CollatzReachesOne x := by
          rcases hx12 with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        obtain ⟨w, hw⟩ := hreach_x
        have hreach_m : CollatzReachesOne m := ⟨r + w, by rw [iterCollatz_add, hrx]; exact hw⟩
        exact htriv (periodic_reaches_one_in_trivial_cycle m q hq hcyc hreach_m)

end CollatzLean
