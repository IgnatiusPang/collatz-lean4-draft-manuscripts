import CollatzLean.GenAffineStep
import CollatzLean.Bounded

namespace CollatzLean

/-!
# Wall 7: the odd-shift family `n ↦ oddPart (q n ± d)` and the anti-overfitting harness

`GenAffineStep` parameterises the Object #1 law bundle by `(q, minus)` with shift `±1`. This
Mathlib-free module generalises the shift to `±d` and records the regression facts that any
cycle-exclusion argument must respect.

**Encoding.** The shift is the pair `(dAbs : Nat, minus : Bool)`, numerator
`if minus then q * n - dAbs else q * n + dAbs`. This extends `genNum` literally, so the `±1`
API is recovered by `rfl` (`genNumD_one`, `genSyrStepD_one`, `genSyrValD_one`). A shift `d : Int`
would force `Int.toNat` coercions on every existing lemma. For `minus = true` the subtraction
is truncated: a non-positive numerator is sent to the trap `0` (`oddPart 0 = 0`), and laws that
need `q n - d > 0` carry the explicit side condition `1 ≤ genNumD q dAbs minus r`.

**Contents.**
1. `genNumD`, `genSyrStepD`, `genSyrValD`, `iterGenSyrD`, and `OverflowLawsD`, mirroring
   `OverflowLaws` field by field; `overflowLawsD_one_iff` recovers `OverflowLaws q minus`.
2. Neutral laws for every `q`, `d`, sign: `genSyrD_affine_step`, `genSyrD_window_transfer`.
3. Discriminating fields on `3n + d`, uniformly in `d`: `mod4_drop` holds for
   `d % 4 = 1` and reverses for `d % 4 = 3`; `mersenne_shield` holds for `d % 3 = 1`. Hence
   `OverflowLawsD 3 d false` for every `d % 12 = 1` (in particular `d = 13`), and the bundle is
   uninhabited at `d = 5` and `d = 7`.
4. Scaling: `genSyrStepD q d minus (d * n) = d * genSyrStep q minus n` for odd `d`, so every
   `q n ± 1` cycle gives a `q n ± d` cycle.
5. Cycle equation for `q n + d`: `(2^S - q^k) * n = d * C`; a cycle coprime to `d` forces
   `d ∣ 2^S - q^k`, i.e. it is the rational `q n + 1` cycle `C / (2^S - q^k)` with denominator
   `d` (ghost correspondence).
6. Kernel-checked primitive cycles (`3n + 5`: `1`, `19`, `23`, `187`, `347`; `3n + 7`: `5`;
   `3n + 13`: `131`, `211`; `3n - 1`: `5`, `17`) and the harness `oddShift_regression`.

**Scope (stated honestly):** nothing here excludes a cycle. `OverflowLawsD 3 13 false` is
inhabited although `3n + 13` has primitive cycles, so the Object #1 bundle alone does not
separate `d = 1` from `d = 13`. The cycle equation is proved for the `+d` sign only.
-/

/-- Numerator of the odd-shift step: `q n - dAbs` (truncated) if `minus`, else `q n + dAbs`. -/
def genNumD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat :=
  if minus then q * n - dAbs else q * n + dAbs

/-- Odd-shift odd-to-odd step `n ↦ oddPart (q n ± dAbs)`. -/
def genSyrStepD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat := oddPart (genNumD q dAbs minus n)

/-- Halving exponent of the odd-shift step. -/
def genSyrValD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat := val2 (genNumD q dAbs minus n)

/-- Iterate of the odd-shift step. -/
def iterGenSyrD (q dAbs : Nat) (minus : Bool) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterGenSyrD q dAbs minus k (genSyrStepD q dAbs minus x)

/-! ## The `±1` API is the `dAbs = 1` instance -/

theorem genNumD_one (q : Nat) (minus : Bool) (n : Nat) : genNumD q 1 minus n = genNum q minus n :=
  rfl

theorem genSyrStepD_one (q : Nat) (minus : Bool) (n : Nat) :
    genSyrStepD q 1 minus n = genSyrStep q minus n := rfl

theorem genSyrValD_one (q : Nat) (minus : Bool) (n : Nat) :
    genSyrValD q 1 minus n = genSyrVal q minus n := rfl

theorem iterGenSyrD_one (q : Nat) (minus : Bool) (k n : Nat) :
    iterGenSyrD q 1 minus k n = iterGenSyr q minus k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterGenSyrD, iterGenSyr, genSyrStepD_one, ih]

theorem genSyrStepD_three_one_plus (n : Nat) : genSyrStepD 3 1 false n = syracuseStep n := rfl

theorem iterGenSyrD_add (q dAbs : Nat) (minus : Bool) (a b n : Nat) :
    iterGenSyrD q dAbs minus (a + b) n =
      iterGenSyrD q dAbs minus b (iterGenSyrD q dAbs minus a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, iterGenSyrD]
  | succ a ih => rw [Nat.succ_add]; simp only [iterGenSyrD, ih]

/-! ## Neutral laws -/

private theorem val2_two_pow_mul_odd_w7 (v t : Nat) (ht : t % 2 = 1) : val2 (2 ^ v * t) = v := by
  have hpos : 1 ≤ 2 ^ v * t :=
    Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega)
  have h := two_pow_val2_mul_oddPart (2 ^ v * t) hpos
  rw [oddPart_two_pow_mul_odd_62 v t ht] at h
  have h2 : 2 ^ val2 (2 ^ v * t) = 2 ^ v := Nat.eq_of_mul_eq_mul_right (by omega) h
  exact (Nat.pow_right_inj (by decide)).mp h2

/-- A factorisation `num = 2^v * t` with `t` odd determines the step and its exponent. -/
theorem genSyrD_of_factor (q dAbs : Nat) (minus : Bool) (n v t : Nat)
    (hnum : genNumD q dAbs minus n = 2 ^ v * t) (ht : t % 2 = 1) :
    genSyrStepD q dAbs minus n = t ∧ genSyrValD q dAbs minus n = v := by
  unfold genSyrStepD genSyrValD
  rw [hnum]
  exact ⟨oddPart_two_pow_mul_odd_62 v t ht, val2_two_pow_mul_odd_w7 v t ht⟩

/-- **Neutral law 1 (affine step):** `2^v * T(n) = q n ± d` for every `q`, `d`, sign and `n`. -/
theorem genSyrD_affine_step (q dAbs : Nat) (minus : Bool) (n : Nat) :
    2 ^ genSyrValD q dAbs minus n * genSyrStepD q dAbs minus n = genNumD q dAbs minus n := by
  unfold genSyrValD genSyrStepD
  rcases Nat.eq_zero_or_pos (genNumD q dAbs minus n) with h0 | hpos
  · rw [h0]; rw [oddPart]; simp
  · exact two_pow_val2_mul_oddPart _ hpos

private theorem genNumD_window (q dAbs : Nat) (minus : Bool) (w u r : Nat)
    (hpos : 1 ≤ genNumD q dAbs minus r) :
    genNumD q dAbs minus (2 ^ w * u + r) = 2 ^ w * (q * u) + genNumD q dAbs minus r := by
  unfold genNumD at hpos ⊢
  have hexp : q * (2 ^ w * u + r) = 2 ^ w * (q * u) + q * r := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  cases minus with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true => simp only [↓reduceIte] at hpos ⊢; omega

/-- **Neutral law 2 (window transfer):** for every `q`, `d` and sign, if the numerator at `r` is
    positive and its halving exponent fits in the window, an upper block passes through one step
    untouched except for the factor `q`. -/
theorem genSyrD_window_transfer (q dAbs : Nat) (minus : Bool) (w u r : Nat)
    (hpos : 1 ≤ genNumD q dAbs minus r) (hv : genSyrValD q dAbs minus r < w) :
    genSyrValD q dAbs minus (2 ^ w * u + r) = genSyrValD q dAbs minus r ∧
    genSyrStepD q dAbs minus (2 ^ w * u + r) =
      2 ^ (w - genSyrValD q dAbs minus r) * (q * u) + genSyrStepD q dAbs minus r := by
  let v := genSyrValD q dAbs minus r
  have hfact : 2 ^ v * genSyrStepD q dAbs minus r = genNumD q dAbs minus r :=
    genSyrD_affine_step q dAbs minus r
  have hodd : genSyrStepD q dAbs minus r % 2 = 1 := oddPart_odd _ hpos
  have hw_pow : 2 ^ w = 2 ^ v * 2 ^ (w - v) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsplit : genNumD q dAbs minus (2 ^ w * u + r) =
      2 ^ v * (2 ^ (w - v) * (q * u) + genSyrStepD q dAbs minus r) := by
    rw [genNumD_window q dAbs minus w u r hpos, Nat.mul_add, hfact, hw_pow, Nat.mul_assoc]
  have heven : (2 ^ (w - v) * (q * u)) % 2 = 0 := by
    have hpow : 2 ^ (w - v) = 2 * 2 ^ (w - v - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hpow, Nat.mul_assoc]; omega
  have hpar : (2 ^ (w - v) * (q * u) + genSyrStepD q dAbs minus r) % 2 = 1 := by omega
  have h := genSyrD_of_factor q dAbs minus _ v _ hsplit hpar
  exact ⟨h.2, h.1⟩

/-! ## The law bundle -/

/-- **Object #1 law bundle for `n ↦ oddPart (q n ± dAbs)`**, mirroring `OverflowLaws` field by
    field. Differences from the `±1` bundle: `window_transfer` carries the positivity side
    condition (automatic for `dAbs = 1`, `q ≥ 3`), and `mod4_drop` starts above the scaled
    trivial fixed point `n = dAbs`. -/
structure OverflowLawsD (q dAbs : Nat) (minus : Bool) : Prop where
  /-- `2^v * T(n) = q n ± d`. -/
  affine_step : ∀ n : Nat,
    2 ^ genSyrValD q dAbs minus n * genSyrStepD q dAbs minus n = genNumD q dAbs minus n
  /-- An upper block passes through a non-overflowing step multiplied by `q`. -/
  window_transfer : ∀ w u r : Nat, r % 2 = 1 → 1 ≤ genNumD q dAbs minus r →
    genSyrValD q dAbs minus r < w →
    genSyrStepD q dAbs minus (2 ^ w * u + r) =
      2 ^ (w - genSyrValD q dAbs minus r) * (q * u) + genSyrStepD q dAbs minus r
  /-- The residue class `1 mod 4` drops in one step above `dAbs`. -/
  mod4_drop : ∀ n : Nat, n % 4 = 1 → dAbs < n → genSyrStepD q dAbs minus n < n
  /-- No odd `n` has numerator twice a Mersenne number. -/
  mersenne_shield : ∀ n B : Nat, n % 2 = 1 → genNumD q dAbs minus n ≠ 2 * (2 ^ B - 1)

/-- **Instance lemma:** at `dAbs = 1` the general bundle is the existing `OverflowLaws`. -/
theorem overflowLawsD_one_iff (q : Nat) (minus : Bool) (hq : 3 ≤ q) :
    OverflowLawsD q 1 minus ↔ OverflowLaws q minus := by
  constructor
  · intro h
    refine ⟨h.affine_step, ?_, h.mod4_drop, h.mersenne_shield⟩
    intro w u r hr hv
    refine h.window_transfer w u r hr ?_ hv
    have h3 : 3 ≤ q * r := Nat.le_trans hq (Nat.le_mul_of_pos_right q (by omega))
    unfold genNumD
    cases minus <;> simp <;> omega
  · intro h
    exact ⟨h.affine_step, fun w u r hr _ hv => h.window_transfer w u r hr hv, h.mod4_drop,
      h.mersenne_shield⟩

/-- `OverflowLaws 3 false` recovered from the general bundle (`d = +1`). -/
theorem overflowLawsD_three_plus_one : OverflowLawsD 3 1 false :=
  (overflowLawsD_one_iff 3 false (by decide)).mpr overflowLaws_three_plus

/-- `¬ OverflowLaws 3 true` recovered through the general bundle (`d = -1`). -/
theorem not_overflowLawsD_three_minus_one : ¬ OverflowLawsD 3 1 true := fun h =>
  not_overflowLaws_three_minus ((overflowLawsD_one_iff 3 true (by decide)).mp h)

/-! ## Discriminating fields on `3n + d`, uniformly in `d` -/

/-- `mod4_drop` on `3n + d` for every `d ≡ 1 (mod 4)`. -/
theorem three_plus_d_mod4_drop (d n : Nat) (hd : d % 4 = 1) (hmod : n % 4 = 1) (hn : d < n) :
    genSyrStepD 3 d false n < n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = 4 * j + 1 := ⟨d / 4, by omega⟩
  have hnum : genNumD 3 (4 * j + 1) false (4 * k + 1) = 2 ^ 2 * (3 * k + j + 1) := by
    unfold genNumD; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold genSyrStepD
  rw [hnum, oddPart_two_pow_mul_any_62]
  have := oddPart_le_62 (3 * k + j + 1)
  omega

/-- `mod4_drop` reverses on `3n + d` for every `d ≡ 3 (mod 4)`: the class `1 mod 4` rises. -/
theorem three_plus_d_mod4_rises (d n : Nat) (hd : d % 4 = 3) (hmod : n % 4 = 1) :
    n < genSyrStepD 3 d false n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = 4 * j + 3 := ⟨d / 4, by omega⟩
  have hnum : genNumD 3 (4 * j + 3) false (4 * k + 1) = 2 ^ 1 * (6 * k + 2 * j + 3) := by
    unfold genNumD; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold genSyrStepD
  rw [hnum, oddPart_two_pow_mul_odd_62 1 _ (by omega)]
  omega

/-- `mersenne_shield` on `3n + d` for every `d ≡ 1 (mod 3)`. -/
theorem three_plus_d_mersenne_shield (d n B : Nat) (hd : d % 3 = 1) :
    genNumD 3 d false n ≠ 2 * (2 ^ B - 1) := by
  have hpos : 1 ≤ 2 ^ B := one_le_pow_pos 2 B (by decide)
  have hmod := two_pow_mod_three B
  unfold genNumD; simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **The bundle is inhabited for every `d ≡ 1 (mod 12)`** (so at `d = 1, 13, 25, …`). -/
theorem overflowLawsD_three_plus_of_mod_twelve (d : Nat) (hd : d % 12 = 1) :
    OverflowLawsD 3 d false where
  affine_step := genSyrD_affine_step 3 d false
  window_transfer := fun w u r _ hpos hv => (genSyrD_window_transfer 3 d false w u r hpos hv).2
  mod4_drop := fun n hmod hn => three_plus_d_mod4_drop d n (by omega) hmod hn
  mersenne_shield := fun n B _ => three_plus_d_mersenne_shield d n B (by omega)

/-- `mersenne_shield` breaks at `d = 5`, with a witness above `2^27`:
    `3 * 357913939 + 5 = 2 * (2^29 - 1)`. -/
theorem three_plus_five_shield_breaks :
    2 ^ 27 < 357913939 ∧ 357913939 % 2 = 1 ∧
      genNumD 3 5 false 357913939 = 2 * (2 ^ 29 - 1) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold genNumD; decide

/-- The bundle is not inhabited at `3n + 5` (field `mersenne_shield`). -/
theorem not_overflowLawsD_three_plus_five : ¬ OverflowLawsD 3 5 false := fun h =>
  h.mersenne_shield 357913939 29 three_plus_five_shield_breaks.2.1
    three_plus_five_shield_breaks.2.2

/-- The bundle is not inhabited at `3n + 7` (field `mod4_drop`, at `n = 9`). -/
theorem not_overflowLawsD_three_plus_seven : ¬ OverflowLawsD 3 7 false := fun h =>
  absurd (h.mod4_drop 9 (by decide) (by decide))
    (Nat.not_lt.mpr (Nat.le_of_lt (three_plus_d_mod4_rises 7 9 (by decide) (by decide))))

/-! ## Scaling: `T_{q,d}(d n) = d T_{q,1}(n)` -/

/-- `oddPart` commutes with multiplication by an odd number. -/
theorem oddPart_odd_mul (d m : Nat) (hd : d % 2 = 1) : oddPart (d * m) = d * oddPart m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rw [Nat.mul_zero, oddPart]; simp
  · have hfact := two_pow_val2_mul_oddPart m hpos
    have hodd := oddPart_odd m hpos
    have hdt : (d * oddPart m) % 2 = 1 := by rw [Nat.mul_mod, hd, hodd]
    have hm : d * m = 2 ^ val2 m * (d * oddPart m) := by
      rw [Nat.mul_left_comm, hfact]
    calc oddPart (d * m) = oddPart (2 ^ val2 m * (d * oddPart m)) := congrArg oddPart hm
      _ = d * oddPart m := oddPart_two_pow_mul_odd_62 _ _ hdt

theorem genNumD_scale (q d : Nat) (minus : Bool) (n : Nat) :
    genNumD q d minus (d * n) = d * genNum q minus n := by
  unfold genNumD genNum
  cases minus with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  | true =>
    simp only [↓reduceIte]
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm]

/-- **Scaling theorem:** for every odd `d`, every `q`, both signs and every `n`,
    `T_{q,±d}(d n) = d T_{q,±1}(n)`. -/
theorem genSyrStepD_scale (q d : Nat) (minus : Bool) (n : Nat) (hd : d % 2 = 1) :
    genSyrStepD q d minus (d * n) = d * genSyrStep q minus n := by
  unfold genSyrStepD genSyrStep
  rw [genNumD_scale, oddPart_odd_mul d _ hd]

/-- The `3n + d` instance in Syracuse vocabulary. -/
theorem syracuse_scale (d n : Nat) (hd : d % 2 = 1) :
    genSyrStepD 3 d false (d * n) = d * syracuseStep n :=
  genSyrStepD_scale 3 d false n hd

theorem iterGenSyrD_scale (q d : Nat) (minus : Bool) (k n : Nat) (hd : d % 2 = 1) :
    iterGenSyrD q d minus k (d * n) = d * iterGenSyr q minus k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterGenSyrD, iterGenSyr, genSyrStepD_scale q d minus n hd, ih]

/-- **Every `q n ± 1` cycle gives a `q n ± d` cycle** (odd `d`). -/
theorem genSyr_cycle_scales (q d : Nat) (minus : Bool) (k n : Nat) (hd : d % 2 = 1)
    (hcyc : iterGenSyr q minus k n = n) : iterGenSyrD q d minus k (d * n) = d * n := by
  rw [iterGenSyrD_scale q d minus k n hd, hcyc]

/-- Every Syracuse (`3n + 1`) cycle gives a `3n + d` cycle through `d * n`. -/
theorem syracuse_cycle_scales (d k n : Nat) (hd : d % 2 = 1) (hcyc : iterSyracuse k n = n) :
    iterGenSyrD 3 d false k (d * n) = d * n :=
  genSyr_cycle_scales 3 d false k n hd (by rw [iterGenSyr_three_plus]; exact hcyc)

/-! ## Cycle equation for `q n + d` and the ghost correspondence -/

/-- Total halvings `S` along `k` steps. -/
def genValSumD (q dAbs : Nat) (minus : Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => genSyrValD q dAbs minus n + genValSumD q dAbs minus k (genSyrStepD q dAbs minus n)

/-- Word numerator `C` along `k` steps (`wordC` of the valuation word, read along the orbit). -/
def genDriftD (q dAbs : Nat) (minus : Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    q ^ k + 2 ^ genSyrValD q dAbs minus n * genDriftD q dAbs minus k (genSyrStepD q dAbs minus n)

/-- **Orbit identity for `q n + d`:** `2^S * T^k(n) = q^k * n + d * C`. -/
theorem genSyrD_orbit_identity_plus (q d k n : Nat) :
    2 ^ genValSumD q d false k n * iterGenSyrD q d false k n =
      q ^ k * n + d * genDriftD q d false k n := by
  induction k generalizing n with
  | zero => simp [genValSumD, iterGenSyrD, genDriftD]
  | succ k ih =>
    have hstep : 2 ^ genSyrValD q d false n * genSyrStepD q d false n = q * n + d :=
      genSyrD_affine_step q d false n
    have ih' := ih (genSyrStepD q d false n)
    simp only [genValSumD, iterGenSyrD, genDriftD]
    generalize genSyrValD q d false n = v at hstep ⊢
    generalize genSyrStepD q d false n = t at hstep ih' ⊢
    generalize genValSumD q d false k t = S at ih' ⊢
    generalize iterGenSyrD q d false k t = y at ih' ⊢
    generalize genDriftD q d false k t = C at ih' ⊢
    calc 2 ^ (v + S) * y = 2 ^ v * (2 ^ S * y) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ v * (q ^ k * t + d * C) := by rw [ih']
      _ = q ^ k * (2 ^ v * t) + d * (2 ^ v * C) := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (2 ^ v) d C]
      _ = q ^ k * (q * n + d) + d * (2 ^ v * C) := by rw [hstep]
      _ = q ^ (k + 1) * n + d * (q ^ k + 2 ^ v * C) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (q ^ k) d,
          Nat.add_assoc]

/-- **Cycle equation for `q n + d`:** `(2^S - q^k) * n = d * C`. -/
theorem genSyrD_cycle_equation_plus (q d k n : Nat) (hcyc : iterGenSyrD q d false k n = n) :
    (2 ^ genValSumD q d false k n - q ^ k) * n = d * genDriftD q d false k n := by
  have h := genSyrD_orbit_identity_plus q d k n
  rw [hcyc] at h
  rw [Nat.sub_mul]
  omega

/-- **Ghost correspondence (integrality form):** a cycle of `q n + d` through a point coprime
    to `d` forces `d ∣ 2^S - q^k`; with `D = 2^S - q^k = d * D'` the cycle equation reads
    `D' * n = C`, so `n / d = C / D` is a rational `q n + 1` cycle point with denominator `d`. -/
theorem primitive_cycle_shift_dvd (q d k n : Nat) (hcop : Nat.gcd n d = 1)
    (hcyc : iterGenSyrD q d false k n = n) : d ∣ 2 ^ genValSumD q d false k n - q ^ k := by
  have h := genSyrD_cycle_equation_plus q d k n hcyc
  have hdvd : d ∣ (2 ^ genValSumD q d false k n - q ^ k) * n := ⟨_, h⟩
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hcop) hdvd

/-! ## Reflected chain certificates -/

/-- `chainOK q d minus n L`: the list `L` of `(v, next)` pairs is a valid orbit from `n`. -/
def chainOK (q dAbs : Nat) (minus : Bool) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, (v, t) :: rest =>
    decide (genNumD q dAbs minus n = 2 ^ v * t) && decide (t % 2 = 1) &&
      chainOK q dAbs minus t rest

/-- Endpoint of a chain. -/
def chainEnd : Nat → List (Nat × Nat) → Nat
  | n, [] => n
  | _, (_, t) :: rest => chainEnd t rest

/-- Total halvings of a chain. -/
def chainVal : List (Nat × Nat) → Nat
  | [] => 0
  | (v, _) :: rest => v + chainVal rest

/-- Word numerator of a chain. -/
def chainC (q : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, _) :: rest => q ^ rest.length + 2 ^ v * chainC q rest

theorem chainOK_sound (q dAbs : Nat) (minus : Bool) (L : List (Nat × Nat)) (n : Nat)
    (h : chainOK q dAbs minus n L = true) :
    iterGenSyrD q dAbs minus L.length n = chainEnd n L ∧
    genValSumD q dAbs minus L.length n = chainVal L ∧
    genDriftD q dAbs minus L.length n = chainC q L := by
  induction L generalizing n with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨v, t⟩ := p
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnum, ht⟩, hrest⟩ := h
    obtain ⟨hs, hv⟩ := genSyrD_of_factor q dAbs minus n v t hnum ht
    obtain ⟨h1, h2, h3⟩ := ih t hrest
    simp only [List.length_cons, iterGenSyrD, genValSumD, genDriftD, chainEnd, chainVal, chainC,
      hs, hv, h1, h2, h3]
    exact ⟨trivial, trivial, trivial⟩

/-- Certificate form with the evaluated data named explicitly. -/
theorem chain_cert (q dAbs : Nat) (minus : Bool) (L : List (Nat × Nat)) (n k e S C : Nat)
    (h : chainOK q dAbs minus n L = true) (hk : L.length = k) (he : chainEnd n L = e)
    (hS : chainVal L = S) (hC : chainC q L = C) :
    iterGenSyrD q dAbs minus k n = e ∧ genValSumD q dAbs minus k n = S ∧
      genDriftD q dAbs minus k n = C := by
  subst hk he hS hC
  exact chainOK_sound q dAbs minus L n h

/-! ## Primitive cycles -/

/-- A cycle of `n ↦ oddPart (q n ± d)` through an odd point coprime to the shift: it is not
    `d` times a `q n ± 1` cycle. -/
def IsPrimitiveCycleD (q dAbs : Nat) (minus : Bool) (k n : Nat) : Prop :=
  1 ≤ k ∧ n % 2 = 1 ∧ Nat.gcd n dAbs = 1 ∧ iterGenSyrD q dAbs minus k n = n

/-- `3n + 5`: `19 → 31 → 49 → 19`, `S = 5`, `C = 19`, `D = 2^5 - 3^3 = 5` (ghost `19/5`). -/
theorem plus5_cycle_19 :
    iterGenSyrD 3 5 false 3 19 = 19 ∧ genValSumD 3 5 false 3 19 = 5 ∧
      genDriftD 3 5 false 3 19 = 19 :=
  chain_cert 3 5 false [(1, 31), (1, 49), (3, 19)] 19 3 19 5 19 (by decide) rfl rfl rfl
    (by decide)

/-- `3n + 5`: `23 → 37 → 29 → 23`, `S = 5`, `C = 23`, `D = 5` (ghost `23/5`). -/
theorem plus5_cycle_23 :
    iterGenSyrD 3 5 false 3 23 = 23 ∧ genValSumD 3 5 false 3 23 = 5 ∧
      genDriftD 3 5 false 3 23 = 23 :=
  chain_cert 3 5 false [(1, 37), (2, 29), (2, 23)] 23 3 23 5 23 (by decide) rfl rfl rfl
    (by decide)

/-- `3n + 5`: the fixed point `1 → 1` (`3 + 5 = 2^3`), ghost `1/5`. -/
theorem plus5_cycle_1 : iterGenSyrD 3 5 false 1 1 = 1 :=
  (chain_cert 3 5 false [(3, 1)] 1 1 1 3 1 (by decide) rfl rfl rfl (by decide)).1

/-- `3n + 5`: the 17-odd-step cycle through `187` (`S = 27`, `D = 2^27 - 3^17 = 5 * 1015513`). -/
theorem plus5_cycle_187 :
    iterGenSyrD 3 5 false 17 187 = 187 ∧ genValSumD 3 5 false 17 187 = 27 ∧
      genDriftD 3 5 false 17 187 = 189900931 :=
  chain_cert 3 5 false
    [(1, 283), (1, 427), (1, 643), (1, 967), (1, 1453), (2, 1091), (1, 1639), (1, 2461),
      (2, 1847), (1, 2773), (2, 2081), (3, 781), (2, 587), (1, 883), (1, 1327), (1, 1993),
      (5, 187)] 187 17 187 27 189900931 (by decide) rfl rfl (by decide) (by decide)

/-- `3n + 5`: the 17-odd-step cycle through `347`. -/
theorem plus5_cycle_347 :
    iterGenSyrD 3 5 false 17 347 = 347 ∧ genValSumD 3 5 false 17 347 = 27 ∧
      genDriftD 3 5 false 17 347 = 352383011 :=
  chain_cert 3 5 false
    [(1, 523), (1, 787), (1, 1183), (1, 1777), (3, 667), (1, 1003), (1, 1507), (1, 2263),
      (1, 3397), (2, 2549), (2, 1913), (4, 359), (1, 541), (2, 407), (1, 613), (2, 461),
      (2, 347)] 347 17 347 27 352383011 (by decide) rfl rfl (by decide) (by decide)

/-- `3n + 7`: `5 → 11 → 5`, `S = 4`, `C = 5`, `D = 2^4 - 3^2 = 7` (the `5/7` ghost). -/
theorem plus7_cycle_5 :
    iterGenSyrD 3 7 false 2 5 = 5 ∧ genValSumD 3 7 false 2 5 = 4 ∧
      genDriftD 3 7 false 2 5 = 5 :=
  chain_cert 3 7 false [(1, 11), (3, 5)] 5 2 5 4 5 (by decide) rfl rfl rfl (by decide)

/-- `3n + 13`: `211 → 323 → 491 → 743 → 1121 → 211`, `S = 8`, `D = 2^8 - 3^5 = 13`. -/
theorem plus13_cycle_211 :
    iterGenSyrD 3 13 false 5 211 = 211 ∧ genValSumD 3 13 false 5 211 = 8 ∧
      genDriftD 3 13 false 5 211 = 211 :=
  chain_cert 3 13 false [(1, 323), (1, 491), (1, 743), (1, 1121), (4, 211)] 211 5 211 8 211
    (by decide) rfl rfl rfl (by decide)

/-- `3n + 13`: the 15-odd-step cycle through `131`. -/
theorem plus13_cycle_131 : iterGenSyrD 3 13 false 15 131 = 131 :=
  (chain_cert 3 13 false
    [(1, 203), (1, 311), (1, 473), (3, 179), (1, 275), (1, 419), (1, 635), (1, 959), (1, 1445),
      (2, 1087), (1, 1637), (2, 1231), (1, 1853), (2, 1393), (5, 131)] 131 15 131 24 24469883
    (by decide) rfl rfl (by decide) (by decide)).1

/-- `3n - 1` through the new API: `5 → 7 → 5` and
    `17 → 25 → 37 → 55 → 41 → 61 → 91 → 17`. -/
theorem minus1_cycles_5_17 :
    iterGenSyrD 3 1 true 2 5 = 5 ∧ iterGenSyrD 3 1 true 7 17 = 17 :=
  ⟨(chain_cert 3 1 true [(1, 7), (2, 5)] 5 2 5 3 5 (by decide) rfl rfl rfl (by decide)).1,
   (chain_cert 3 1 true [(1, 25), (1, 37), (1, 55), (2, 41), (1, 61), (1, 91), (4, 17)]
      17 7 17 11 2363 (by decide) rfl rfl (by decide) (by decide)).1⟩

/-- The two short `3n + 5` cycles are distinct: the orbit of `19` never meets `23`. -/
theorem plus5_orbit_19_avoids_23 : ∀ i : Nat, iterGenSyrD 3 5 false i 19 ≠ 23 := by
  have h3 := plus5_cycle_19.1
  have h1 : iterGenSyrD 3 5 false 1 19 = 31 :=
    (chain_cert 3 5 false [(1, 31)] 19 1 31 1 1 (by decide) rfl rfl rfl (by decide)).1
  have h2 : iterGenSyrD 3 5 false 2 19 = 49 :=
    (chain_cert 3 5 false [(1, 31), (1, 49)] 19 2 49 2 5 (by decide) rfl rfl rfl (by decide)).1
  have hper : ∀ m r : Nat, iterGenSyrD 3 5 false (3 * m + r) 19 = iterGenSyrD 3 5 false r 19 := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      have : 3 * (m + 1) + r = 3 + (3 * m + r) := by omega
      rw [this, iterGenSyrD_add, h3, ih]
  intro i
  have hi : i = 3 * (i / 3) + i % 3 := by omega
  rw [hi, hper]
  have hlt : i % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize i % 3 = r at hlt
  rcases r with _ | _ | _ | r
  · show (19 : Nat) ≠ 23; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · omega

/-- **Multi-cycle fact for `d = 5`:** two distinct primitive cycles (plus the fixed point `1`),
    both with `D = 2^5 - 3^3 = 5` and `C = n`. -/
theorem plus5_two_distinct_primitive_cycles :
    IsPrimitiveCycleD 3 5 false 3 19 ∧ IsPrimitiveCycleD 3 5 false 3 23 ∧
      (∀ i : Nat, iterGenSyrD 3 5 false i 19 ≠ 23) :=
  ⟨⟨by decide, by decide, by decide, plus5_cycle_19.1⟩,
   ⟨by decide, by decide, by decide, plus5_cycle_23.1⟩, plus5_orbit_19_avoids_23⟩

/-! ## `d = 1`: what does not exist -/

/-- **Uniform:** the only fixed point of the Syracuse step is `1`. (For `3n + 5` the fixed
    points `1` and `5` both exist.) -/
theorem syracuse_fixed_point_eq_one (n : Nat) (h : genSyrStepD 3 1 false n = n) : n = 1 := by
  have hfact : 2 ^ genSyrValD 3 1 false n * genSyrStepD 3 1 false n = 3 * n + 1 :=
    genSyrD_affine_step 3 1 false n
  rw [h] at hfact
  generalize genSyrValD 3 1 false n = v at hfact
  rcases v with _ | _ | v
  · simp at hfact; omega
  · simp at hfact; omega
  · have hpow : 2 ^ (v + 1 + 1) = 4 * 2 ^ v := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hp : 1 ≤ 2 ^ v := one_le_pow_pos 2 v (by decide)
    have hle : n ≤ 2 ^ v * n := Nat.le_mul_of_pos_left n hp
    rw [hpow, Nat.mul_assoc] at hfact
    generalize 2 ^ v * n = m at hfact hle
    omega

/-! ## The regression harness -/

/-- **Odd-shift regression harness** for `d ∈ {+1, -1, +5, +7}` (and the blind spot `d = 13`).
    Any cycle-exclusion argument phrased over the general laws must fail on the fields
    `minus_one`, `five` and `seven`. -/
structure OddShiftRegression : Prop where
  /-- `d = +1`: the general bundle is inhabited, the only fixed point is `1`, and the full
      Collatz map has no cycle other than `{1, 2, 4}` through any `n ≤ 5000`. -/
  plus_one :
    OverflowLawsD 3 1 false ∧ (∀ n : Nat, genSyrStepD 3 1 false n = n → n = 1) ∧
    ∀ n p : Nat, 1 ≤ n → n ≤ 5000 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4
  /-- `d = -1`: nontrivial cycles through `5` and `17`; the bundle is uninhabited. -/
  minus_one :
    IsPrimitiveCycleD 3 1 true 2 5 ∧ IsPrimitiveCycleD 3 1 true 7 17 ∧ ¬ OverflowLawsD 3 1 true
  /-- `d = +5`: primitive cycles through `19`, `23` (distinct), `187`, `347`; the bundle is
      uninhabited (`mersenne_shield`), although `mod4_drop` holds. -/
  five :
    IsPrimitiveCycleD 3 5 false 3 19 ∧ IsPrimitiveCycleD 3 5 false 3 23 ∧
    (∀ i : Nat, iterGenSyrD 3 5 false i 19 ≠ 23) ∧
    IsPrimitiveCycleD 3 5 false 17 187 ∧ IsPrimitiveCycleD 3 5 false 17 347 ∧
    ¬ OverflowLawsD 3 5 false ∧
    (∀ n : Nat, n % 4 = 1 → 5 < n → genSyrStepD 3 5 false n < n)
  /-- `d = +7`: the primitive cycle through `5` (the `5/7` ghost made integral); the bundle is
      uninhabited (`mod4_drop`). -/
  seven : IsPrimitiveCycleD 3 7 false 2 5 ∧ ¬ OverflowLawsD 3 7 false
  /-- Blind spot: at `d = 13` the whole bundle holds, yet primitive cycles exist. -/
  thirteen_blind_spot :
    OverflowLawsD 3 13 false ∧ IsPrimitiveCycleD 3 13 false 5 211 ∧
      IsPrimitiveCycleD 3 13 false 15 131
  /-- Scaling: every Syracuse cycle reappears, multiplied by `d`, in `3n + d` for odd `d`. -/
  scaling : ∀ d k n : Nat, d % 2 = 1 → iterSyracuse k n = n →
    iterGenSyrD 3 d false k (d * n) = d * n

/-- **The odd-shift family passes the regression harness.** -/
theorem oddShift_regression : OddShiftRegression where
  plus_one :=
    ⟨overflowLawsD_three_plus_one, syracuse_fixed_point_eq_one, no_nontrivial_cycle_up_to_5000⟩
  minus_one :=
    ⟨⟨by decide, by decide, by decide, minus1_cycles_5_17.1⟩,
     ⟨by decide, by decide, by decide, minus1_cycles_5_17.2⟩,
     not_overflowLawsD_three_minus_one⟩
  five :=
    ⟨plus5_two_distinct_primitive_cycles.1, plus5_two_distinct_primitive_cycles.2.1,
     plus5_orbit_19_avoids_23,
     ⟨by decide, by decide, by decide, plus5_cycle_187.1⟩,
     ⟨by decide, by decide, by decide, plus5_cycle_347.1⟩,
     not_overflowLawsD_three_plus_five,
     fun n hmod hn => three_plus_d_mod4_drop 5 n (by decide) hmod hn⟩
  seven :=
    ⟨⟨by decide, by decide, by decide, plus7_cycle_5.1⟩, not_overflowLawsD_three_plus_seven⟩
  thirteen_blind_spot :=
    ⟨overflowLawsD_three_plus_of_mod_twelve 13 (by decide),
     ⟨by decide, by decide, by decide, plus13_cycle_211.1⟩,
     ⟨by decide, by decide, by decide, plus13_cycle_131⟩⟩
  scaling := fun d k n hd hcyc => syracuse_cycle_scales d k n hd hcyc

/-- Concrete ghost correspondence: the primitive `3n + 5` and `3n + 7` cycles have
    `D = 2^S - 3^k` equal to the shift and `C = n`, so `n / d = C / D` is a non-integer rational
    `3n + 1` cycle point (`19/5`, `23/5`, `5/7`). -/
theorem ghost_correspondence_instances :
    ((2 ^ genValSumD 3 5 false 3 19 - 3 ^ 3) * 19 = 5 * genDriftD 3 5 false 3 19 ∧
      2 ^ genValSumD 3 5 false 3 19 - 3 ^ 3 = 5 ∧ ¬ 5 ∣ genDriftD 3 5 false 3 19) ∧
    ((2 ^ genValSumD 3 5 false 3 23 - 3 ^ 3) * 23 = 5 * genDriftD 3 5 false 3 23 ∧
      2 ^ genValSumD 3 5 false 3 23 - 3 ^ 3 = 5 ∧ ¬ 5 ∣ genDriftD 3 5 false 3 23) ∧
    ((2 ^ genValSumD 3 7 false 2 5 - 3 ^ 2) * 5 = 7 * genDriftD 3 7 false 2 5 ∧
      2 ^ genValSumD 3 7 false 2 5 - 3 ^ 2 = 7 ∧ ¬ 7 ∣ genDriftD 3 7 false 2 5) := by
  refine ⟨⟨genSyrD_cycle_equation_plus 3 5 3 19 plus5_cycle_19.1, ?_, ?_⟩,
    ⟨genSyrD_cycle_equation_plus 3 5 3 23 plus5_cycle_23.1, ?_, ?_⟩,
    ⟨genSyrD_cycle_equation_plus 3 7 2 5 plus7_cycle_5.1, ?_, ?_⟩⟩
  · rw [plus5_cycle_19.2.1]
  · rw [plus5_cycle_19.2.2]; decide
  · rw [plus5_cycle_23.2.1]
  · rw [plus5_cycle_23.2.2]; decide
  · rw [plus7_cycle_5.2.1]
  · rw [plus7_cycle_5.2.2]; decide

/-- **Non-vacuity above `2^27`:** the general step at `d = 5`, `n = 2^27 + 1`:
    `3 n + 5 = 2^3 * 50331649`; the `mod4_drop` field applies there for `d = 5` and `d = 13`,
    while `d = 7` rises; and the window law is used with a positive numerator. -/
example :
    2 ^ 27 < 2 ^ 27 + 1 ∧
    genSyrStepD 3 5 false (2 ^ 27 + 1) = 50331649 ∧ genSyrValD 3 5 false (2 ^ 27 + 1) = 3 ∧
    genSyrStepD 3 5 false (2 ^ 27 + 1) < 2 ^ 27 + 1 ∧
    genSyrStepD 3 13 false (2 ^ 27 + 1) < 2 ^ 27 + 1 ∧
    2 ^ 27 + 1 < genSyrStepD 3 7 false (2 ^ 27 + 1) ∧
    genSyrStepD 3 5 false (2 ^ 27 * 1 + 1) = 2 ^ (27 - genSyrValD 3 5 false 1) * (3 * 1) +
      genSyrStepD 3 5 false 1 := by
  have h := genSyrD_of_factor 3 5 false (2 ^ 27 + 1) 3 50331649 (by unfold genNumD; decide)
    (by decide)
  have h1 := genSyrD_of_factor 3 5 false 1 3 1 (by unfold genNumD; decide) (by decide)
  refine ⟨by decide, h.1, h.2, three_plus_d_mod4_drop 5 _ (by decide) (by decide) (by decide),
    three_plus_d_mod4_drop 13 _ (by decide) (by decide) (by decide),
    three_plus_d_mod4_rises 7 _ (by decide) (by decide), ?_⟩
  exact (genSyrD_window_transfer 3 5 false 27 1 1 (by unfold genNumD; decide)
    (by rw [h1.2]; decide)).2

#print axioms overflowLawsD_one_iff
#print axioms genSyrD_window_transfer
#print axioms overflowLawsD_three_plus_of_mod_twelve
#print axioms not_overflowLawsD_three_plus_five
#print axioms not_overflowLawsD_three_plus_seven
#print axioms genSyrStepD_scale
#print axioms syracuse_cycle_scales
#print axioms genSyrD_cycle_equation_plus
#print axioms primitive_cycle_shift_dvd
#print axioms chainOK_sound
#print axioms plus5_cycle_187
#print axioms plus5_cycle_347
#print axioms plus5_two_distinct_primitive_cycles
#print axioms syracuse_fixed_point_eq_one
#print axioms ghost_correspondence_instances
#print axioms oddShift_regression

end CollatzLean
