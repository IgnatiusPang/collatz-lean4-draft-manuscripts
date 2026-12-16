/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core

/-!
# Modular Spectral-Geometric Trace Formula & `DE-0155` `2`-Adic Unit-Trace Blindness (`#467`)

Resolves Track 66E (finite-group Arthur-Selberg convolution trace identity vs `DE-0155`
pure `2`-adic unit-trace blindness):
1. **Exact Finite-Space Operator Trace & Periodic-Orbit Expansion (`0` Premises):**
   For any transition kernel `K : α → α → ℝ` on a finite space `α`, defines `kernelMul`,
   iterated kernel `kernelPow K L`, trace `opTrace K := ∑ x, K x x`, and proves the exact
   periodic-orbit trace identity `opTrace (kernelPow K (L + 1)) = ∑ p : α × (Fin L → α), midChain K p.1 p.2 p.1`.
2. **Exact Finite-Abelian Selberg / Poisson Convolution Trace Formula (`ZMod N`):**
   Specialises to `convOp N f x y := f (x - y)` and convolution powers `convPow N f L`, proving
   `zmodFT N (convPow N f L) ξ = (zmodFT N f ξ) ^ L`, Fourier inversion at `0`, the exact
   trace identity
   `((opTrace (kernelPow (convOp N f) L) : ℝ) : ℂ) = (N : ℂ) * (convPow N f L 0 : ℂ) = ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L`,
   and exponential spectral-gap convergence `|convPow N f L 0 - 1 / N| ≤ ρ^L`.
3. **Sharp `DE-0155` `2`-Adic Unit-Trace Blindness Barrier (`0` Premises):**
   Because `2^L - 3^A` is odd whenever `1 ≤ L`, it is always a unit in `ZMod (2^M)`. Hence
   every length-`L` binary word `w : Fin L → Bool` has **exactly one** fixed point modulo `2^M`,
   forcing the unweighted `2`-adic periodic-point count to equal `2^L` identically across all `M`.
-/

namespace CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core

private instance mstInstNeZeroTwoPow (M : ℕ) : NeZero (2 ^ M) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) M)⟩

/-! ## 1. Finite-Space Operator Trace & Periodic-Orbit Expansion (`0` Premises) -/

/-- Kernel matrix multiplication on a finite type `α`. -/
noncomputable def kernelMul {α : Type*} [Fintype α] (K M : α → α → ℝ) (x z : α) : ℝ :=
  ∑ y : α, K x y * M y z

/-- `L`-step iterated kernel `K^L` on `α`. -/
noncomputable def kernelPow {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, z => if x = z then 1 else 0
  | L + 1, x, z => kernelMul K (kernelPow K L) x z

/-- Operator trace `Tr(K) = ∑_{x : α} K x x`. -/
noncomputable def opTrace {α : Type*} [Fintype α] (K : α → α → ℝ) : ℝ :=
  ∑ x : α, K x x

/-- Product weight along a length-`(L + 1)` path `x → w 0 → ... → w (L-1) → z`. -/
noncomputable def midChain {α : Type*} (K : α → α → ℝ) :
    ∀ {L : ℕ}, α → (Fin L → α) → α → ℝ
  | 0, x, _, z => K x z
  | L + 1, x, w, z => K x (w 0) * midChain K (w 0) (fun i : Fin L => w i.succ) z

/-- Exact `(L + 1)`-step kernel entry as a sum over intermediate vertices `Fin L → α`. -/
theorem mst_kernelPow_succ_eq_sum_midChain {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → α → ℝ) (L : ℕ) (x z : α) :
    kernelPow K (L + 1) x z = ∑ w : Fin L → α, midChain K x w z := by
  induction L generalizing x with
  | zero =>
      have h1 : kernelPow K 1 x z = K x z := by
        simp only [kernelPow, kernelMul]
        have hsing : ∀ y : α, K x y * (if y = z then (1 : ℝ) else 0) = if y = z then K x z else 0 := by
          intro y
          split_ifs with hy
          · subst hy; ring
          · ring
        simp_rw [hsing]
        rw [Finset.sum_ite_eq' Finset.univ z (fun _ => K x z)]
        simp [Finset.mem_univ]
      have hsub : (∑ w : Fin 0 → α, midChain K x w z) = K x z := by
        let e0 : Unit ≃ (Fin 0 → α) :=
          { toFun := fun _ i => Fin.elim0 i
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun _ => funext fun i => Fin.elim0 i }
        rw [← Fintype.sum_equiv e0 (fun _ => K x z) (fun w => midChain K x w z) (fun _ => rfl),
          Fintype.sum_unique]
      rw [h1, hsub]
  | succ L ih =>
      unfold kernelPow kernelMul
      have hstep : ∑ y : α, K x y * kernelPow K (L + 1) y z =
          ∑ y : α, ∑ w' : Fin L → α, K x y * midChain K y w' z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ih y, Finset.mul_sum]
      rw [hstep, ← Fintype.sum_prod_type']
      let e : α × (Fin L → α) ≃ (Fin (L + 1) → α) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun w => (w 0, fun i => w i.succ)
          left_inv := fun p => by
            ext
            · rfl
            · simp
          right_inv := fun w => by
            ext i
            refine Fin.cases rfl (fun j => rfl) i }
      exact Fintype.sum_equiv e (fun p => K x p.1 * midChain K p.1 p.2 z)
        (fun w => midChain K x w z) (fun _ => rfl)

/-- **Exact `0`-Premise Periodic-Orbit Trace Formula:**
`opTrace (kernelPow K (L + 1)) = ∑ p : α × (Fin L → α), midChain K p.1 p.2 p.1`. -/
theorem mst_opTrace_eq_periodic_orbit_sum {α : Type*} [Fintype α] [DecidableEq α]
    (K : α → α → ℝ) (L : ℕ) :
    opTrace (kernelPow K (L + 1)) = ∑ p : α × (Fin L → α), midChain K p.1 p.2 p.1 := by
  unfold opTrace
  calc ∑ x : α, kernelPow K (L + 1) x x
      = ∑ x : α, ∑ w : Fin L → α, midChain K x w x :=
          Finset.sum_congr rfl fun x _ => mst_kernelPow_succ_eq_sum_midChain K L x x
    _ = ∑ p : α × (Fin L → α), midChain K p.1 p.2 p.1 :=
          (Fintype.sum_prod_type' (fun x w => midChain K x w x)).symm

/-! ## 2. Exact Finite-Abelian Selberg / Poisson Convolution Trace Formula (`ZMod N`) -/

/-- Translation-invariant Markov/convolution kernel `convOp N f x y := f (x - y)` on `ZMod N`. -/
def convOp (N : ℕ) (f : ZMod N → ℝ) (x y : ZMod N) : ℝ :=
  f (x - y)

/-- `L`-fold additive convolution power on `ZMod N` (`L ≥ 1` via `addGroupConv`). -/
def convPow (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℕ → ZMod N → ℝ
  | 0, x => if x = 0 then 1 else 0
  | 1, x => f x
  | L + 2, x => addGroupConv f (convPow N f (L + 1)) x

private lemma mst_kernelMul_convOp {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (x z : ZMod N) :
    kernelMul (convOp N f) (convOp N g) x z = convOp N (addGroupConv f g) x z := by
  unfold kernelMul convOp addGroupConv
  refine Fintype.sum_equiv (Equiv.subLeft x) (fun y => f (x - y) * g (y - z))
    (fun u => f u * g ((x - z) - u)) fun y => ?_
  have hy : y - z = (x - z) - (x - y) := by ring
  rw [hy]
  rfl

private lemma mst_kernelPow_convOp_eq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∀ (L : ℕ) (x z : ZMod N), kernelPow (convOp N f) L x z = convOp N (convPow N f L) x z
  | 0, x, z => by
      simp [kernelPow, convOp, convPow, sub_eq_zero]
  | 1, x, z => by
      simp only [kernelPow, kernelMul, convOp, convPow]
      have h1 : ∀ y : ZMod N, f (x - y) * (if y = z then (1 : ℝ) else 0) =
          if y = z then f (x - z) else 0 := by
        intro y
        split_ifs with hy
        · subst hy; ring
        · ring
      simp_rw [h1]
      simp
  | L + 2, x, z => by
      have ih := mst_kernelPow_convOp_eq f (L + 1)
      have hk : kernelPow (convOp N f) (L + 2) x z =
          kernelMul (convOp N f) (kernelPow (convOp N f) (L + 1)) x z := rfl
      rw [hk]
      have hmul : kernelMul (convOp N f) (kernelPow (convOp N f) (L + 1)) x z =
          kernelMul (convOp N f) (convOp N (convPow N f (L + 1))) x z := by
        unfold kernelMul
        refine Finset.sum_congr rfl fun y _ => by rw [ih y z]
      rw [hmul, mst_kernelMul_convOp]
      rfl

/-- Exact `zmodFT` power law under `L`-fold convolution (`L ≥ 1`). -/
theorem mst_zmodFT_convPow {N : ℕ} [NeZero N] (hN : 1 ≤ N) (f : ZMod N → ℝ)
    (L : ℕ) (hL : 1 ≤ L) (ξ : ZMod N) :
    zmodFT N (convPow N f L) ξ = (zmodFT N f ξ) ^ L := by
  induction L with
  | zero => omega
  | succ L ih =>
      cases L with
      | zero => simp [convPow]
      | succ L =>
          have ih1 := ih (by omega)
          change zmodFT N (addGroupConv f (convPow N f (L + 1))) ξ =
            (zmodFT N f ξ) ^ (L + 2)
          rw [zmodFT_addGroupConv hN f (convPow N f (L + 1)) ξ, ih1]
          ring

/-- Exact Fourier inversion at `0` on `ZMod N`: `∑ ξ, zmodFT N g ξ = (N : ℂ) * (g 0 : ℂ)`. -/
theorem mst_sum_zmodFT_eq_card_mul_zero {N : ℕ} [NeZero N] (hN : 1 ≤ N) (g : ZMod N → ℝ) :
    ∑ ξ : ZMod N, zmodFT N g ξ = (N : ℂ) * (g 0 : ℂ) := by
  unfold zmodFT
  calc ∑ ξ : ZMod N, ∑ w : ZMod N, (g w : ℂ) * stdChar N (ξ * w)
      = ∑ w : ZMod N, ∑ ξ : ZMod N, (g w : ℂ) * stdChar N (w * ξ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ξ _ => ?_
          rw [mul_comm ξ w]
    _ = ∑ w : ZMod N, (g w : ℂ) * ∑ ξ : ZMod N, stdChar N (w * ξ) := by
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ w : ZMod N, if w = 0 then (g w : ℂ) * (N : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [sum_stdChar_mul N hN w]
          split_ifs <;> ring
    _ = (N : ℂ) * (g 0 : ℂ) := by
          simp [mul_comm]

/-- **Exact Finite-Abelian Selberg / Poisson Trace Formula on `ZMod N` (`0` Premises):**
For any `N ≥ 1`, `L ≥ 1`, and kernel `f : ZMod N → ℝ`:
`((opTrace (kernelPow (convOp N f) L) : ℝ) : ℂ) = (N : ℂ) * (convPow N f L 0 : ℂ) = ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L`. -/
theorem mst_selberg_convolution_trace_identity {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (f : ZMod N → ℝ) (L : ℕ) (hL : 1 ≤ L) :
    ((opTrace (kernelPow (convOp N f) L) : ℝ) : ℂ) = (N : ℂ) * (convPow N f L 0 : ℂ) ∧
    (N : ℂ) * (convPow N f L 0 : ℂ) = ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L := by
  have htr : opTrace (kernelPow (convOp N f) L) = (N : ℝ) * convPow N f L 0 := by
    unfold opTrace
    have hdiag : ∀ x : ZMod N, kernelPow (convOp N f) L x x = convPow N f L 0 := by
      intro x
      rw [mst_kernelPow_convOp_eq f L x x]
      simp [convOp]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hft : ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L = (N : ℂ) * (convPow N f L 0 : ℂ) := by
    have hcongr : ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L = ∑ ξ : ZMod N, zmodFT N (convPow N f L) ξ :=
      Finset.sum_congr rfl fun ξ _ => (mst_zmodFT_convPow hN f L hL ξ).symm
    rw [hcongr, mst_sum_zmodFT_eq_card_mul_zero hN (convPow N f L)]
  exact ⟨by exact_mod_cast htr, hft.symm⟩

/-- **Spectral-Gap Exponential Equidistribution on `ZMod N`:**
If `∑ f = 1` (`zmodFT N f 0 = 1`) and `‖zmodFT N f ξ‖ ≤ ρ` (`0 ≤ ρ`) on all nontrivial
characters `ξ ≠ 0`, then `|convPow N f L 0 - 1 / N| ≤ ρ^L` for all `L ≥ 1`. -/
theorem mst_spectral_gap_equilibrium_rate {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (f : ZMod N → ℝ) (hf_sum : ∑ w : ZMod N, f w = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hgap : ∀ ξ : ZMod N, ξ ≠ 0 → ‖zmodFT N f ξ‖ ≤ ρ)
    (L : ℕ) (hL : 1 ≤ L) :
    |convPow N f L 0 - (1 : ℝ) / (N : ℝ)| ≤ ρ ^ L := by
  have h0 : zmodFT N f 0 = 1 := by
    unfold zmodFT
    simp only [zero_mul, stdChar_zero, mul_one]
    exact_mod_cast hf_sum
  have htr := (mst_selberg_convolution_trace_identity hN f L hL).2
  have hsplit : ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L =
      1 + ∑ ξ ∈ (Finset.univ : Finset (ZMod N)).erase 0, (zmodFT N f ξ) ^ L := by
    have hmem : (0 : ZMod N) ∈ (Finset.univ : Finset (ZMod N)) := Finset.mem_univ 0
    rw [← Finset.add_sum_erase Finset.univ (fun ξ => (zmodFT N f ξ) ^ L) hmem, h0, one_pow]
  have hdiff : ((N : ℂ) * (convPow N f L 0 : ℂ)) - 1 =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod N)).erase 0, (zmodFT N f ξ) ^ L := by
    rw [htr, hsplit]
    ring
  have hnorm_sum : ‖((N : ℂ) * (convPow N f L 0 : ℂ)) - 1‖ ≤ ((N - 1 : ℕ) : ℝ) * ρ ^ L := by
    rw [hdiff]
    calc ‖∑ ξ ∈ (Finset.univ : Finset (ZMod N)).erase 0, (zmodFT N f ξ) ^ L‖
        ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod N)).erase 0, ‖(zmodFT N f ξ) ^ L‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ξ ∈ (Finset.univ : Finset (ZMod N)).erase 0, ρ ^ L := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgap ξ hne) L
      _ = ((N - 1 : ℕ) : ℝ) * ρ ^ L := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hLHS : ‖((N : ℂ) * (convPow N f L 0 : ℂ)) - 1‖ =
      (N : ℝ) * |convPow N f L 0 - (1 : ℝ) / (N : ℝ)| := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_pos : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hC_eq : ((N : ℂ) * (convPow N f L 0 : ℂ)) - 1 =
        (((N : ℝ) * (convPow N f L 0 - (1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNC]
    rw [hC_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hN_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sub_le N 1
  rw [hLHS] at hnorm_sum
  have hbound : (N : ℝ) * |convPow N f L 0 - (1 : ℝ) / (N : ℝ)| ≤ (N : ℝ) * ρ ^ L :=
    hnorm_sum.trans (mul_le_mul_of_nonneg_right hN1_le (pow_nonneg hρ L))
  exact le_of_mul_le_mul_left hbound hN_pos

/-! ## 3. Sharp `DE-0155` `2`-Adic Unit-Trace Blindness Barrier (`0` Premises) -/

/-- Exact unit witness `(2^L - 3^A : ZMod (2^M))` for any `1 ≤ L` and `A, M : ℕ`:
because `2^L` is even (`1 ≤ L`) and `3^A` is odd, `2^L - 3^A` is always odd and thus a unit in
`ZMod (2^M)`. -/
theorem mst_two_pow_sub_three_pow_isUnit {L A M : ℕ} (hL : 1 ≤ L) :
    IsUnit (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hsub : Subsingleton (ZMod (2 ^ 0)) :=
      ⟨fun a b => by
        apply ZMod.val_injective
        have ha : a.val < 2 ^ 0 := ZMod.val_lt a
        have hb : b.val < 2 ^ 0 := ZMod.val_lt b
        omega⟩
    exact @isUnit_of_subsingleton _ _ hsub _
  · have h2pow_pos : 0 < 2 ^ M := pow_pos (by decide : 0 < 2) M
    let r : ℕ := 3 ^ A % 2 ^ M
    have hr_lt : r < 2 ^ M := Nat.mod_lt _ h2pow_pos
    let n : ℕ := 2 ^ L + (2 ^ M - r)
    have hcast : (n : ZMod (2 ^ M)) =
        ((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M)) := by
      have hrZ : (r : ZMod (2 ^ M)) = ((3 ^ A : ℕ) : ZMod (2 ^ M)) := by
        dsimp [r]
        exact ZMod.natCast_mod (3 ^ A) (2 ^ M)
      have h2mZ : ((2 ^ M : ℕ) : ZMod (2 ^ M)) = 0 := ZMod.natCast_self (2 ^ M)
      dsimp [n]
      rw [Nat.cast_add, Nat.cast_sub hr_lt.le, h2mZ, hrZ, zero_sub, add_comm]
      ring
    have h3_odd : 3 ^ A % 2 = 1 := by
      have hm : 3 ^ A ≡ 1 ^ A [MOD 2] := Nat.ModEq.pow A rfl
      simpa [Nat.ModEq] using hm
    have hr_odd : r % 2 = 1 := by
      have h2m_dvd : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
      rcases h2m_dvd with ⟨k, hk⟩
      have hdiv := Nat.mod_mod_of_dvd (3 ^ A) (⟨k, hk⟩ : 2 ∣ 2 ^ M)
      simpa [r, h3_odd] using hdiv
    have h2L_even : 2 ^ L % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h2M_even : 2 ^ M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have hn_odd : n % 2 = 1 := by
      dsimp [n]
      omega
    have hcop : Nat.Coprime n (2 ^ M) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right M
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime n (2 ^ M)).mpr hcop

/-- **Sharp `DE-0155` `2`-Adic Unit-Trace Blindness Barrier (`0` Premises):**
For every length `L ≥ 1`, modulus `2 ^ M`, and carry-offset map `c : (Fin L → Bool) → ZMod (2^M)`:
each word `w` has a **unique** fixed point in `ZMod (2^M)`, so the total periodic-point trace
modulo `2^M` equals `2^L` identically, blind to `M` and cycle height. -/
theorem mst_de0155_two_adic_unit_trace_blindness (L M : ℕ) (hL : 1 ≤ L)
    (c : (Fin L → Bool) → ZMod (2 ^ M)) :
    (∀ w : Fin L → Bool,
      let A := (Finset.univ.filter fun i => w i = true).card
      Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) * x = c w} = 1) ∧
    (∑ w : Fin L → Bool,
      let A := (Finset.univ.filter fun i => w i = true).card
      Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) * x = c w}) = 2 ^ L := by
  have huniq : ∀ w : Fin L → Bool,
      Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) -
          ((3 ^ (Finset.univ.filter fun i => w i = true).card : ℕ) : ZMod (2 ^ M))) * x = c w} = 1 := by
    intro w
    let A := (Finset.univ.filter fun i => w i = true).card
    obtain ⟨u, hu⟩ := mst_two_pow_sub_three_pow_isUnit (L := L) (A := A) (M := M) hL
    have heq : (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) = (u : ZMod (2 ^ M)) :=
      hu.symm
    let sol : ZMod (2 ^ M) := ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * c w
    have hsol : (u : ZMod (2 ^ M)) * sol = c w := by
      dsimp [sol]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨sol, by rwa [heq]⟩, fun ⟨x, hx⟩ => by
      ext
      rw [heq] at hx
      have hmul := congrArg (fun z => ((u⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * z) hx
      dsimp [sol]
      simpa [← mul_assoc, ← Units.val_mul] using hmul⟩
  refine ⟨huniq, ?_⟩
  have hsum : (∑ w : Fin L → Bool,
      Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) -
          ((3 ^ (Finset.univ.filter fun i => w i = true).card : ℕ) : ZMod (2 ^ M))) * x = c w}) =
      ∑ _w : Fin L → Bool, 1 := Finset.sum_congr rfl fun w _ => huniq w
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp

/-- **Unified Track 66E Principal Theorem (`#467`):**
Combines (1) exact finite-space periodic-orbit operator trace,
(2) exact finite-abelian Selberg / Poisson convolution trace identity `N * convPow N f L 0 = ∑ f̂(ξ)^L`,
(3) spectral-gap equilibrium convergence `|convPow N f L 0 - 1 / N| ≤ ρ^L`, and
(4) sharp `DE-0155` `2`-adic unit-trace blindness (`2^L` identically across all `M`). -/
theorem modular_spectral_trace_formula_and_de0155_unit_trace_blindness :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (K : α → α → ℝ) (L : ℕ),
      opTrace (kernelPow K (L + 1)) = ∑ p : α × (Fin L → α), midChain K p.1 p.2 p.1) ∧
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (f : ZMod N → ℝ) (L : ℕ), 1 ≤ L →
      ((opTrace (kernelPow (convOp N f) L) : ℝ) : ℂ) = (N : ℂ) * (convPow N f L 0 : ℂ) ∧
      (N : ℂ) * (convPow N f L 0 : ℂ) = ∑ ξ : ZMod N, (zmodFT N f ξ) ^ L) ∧
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (f : ZMod N → ℝ), (∑ w : ZMod N, f w = 1) →
      ∀ {ρ : ℝ}, 0 ≤ ρ → (∀ ξ : ZMod N, ξ ≠ 0 → ‖zmodFT N f ξ‖ ≤ ρ) →
      ∀ L : ℕ, 1 ≤ L → |convPow N f L 0 - (1 : ℝ) / (N : ℝ)| ≤ ρ ^ L) ∧
    (∀ (L M : ℕ), 1 ≤ L → ∀ (c : (Fin L → Bool) → ZMod (2 ^ M)),
      (∑ w : Fin L → Bool,
        Fintype.card {x : ZMod (2 ^ M) //
          (((2 ^ L : ℕ) : ZMod (2 ^ M)) -
            ((3 ^ (Finset.univ.filter fun i => w i = true).card : ℕ) : ZMod (2 ^ M))) * x =
              c w}) = 2 ^ L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ _ K L
    exact mst_opTrace_eq_periodic_orbit_sum K L
  · intro N _ hN f L hL
    exact mst_selberg_convolution_trace_identity hN f L hL
  · intro N _ hN f hf ρ hρ hgap L hL
    exact mst_spectral_gap_equilibrium_rate hN f hf hρ hgap L hL
  · intro L M hL c
    exact (mst_de0155_two_adic_unit_trace_blindness L M hL c).2

end CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore
