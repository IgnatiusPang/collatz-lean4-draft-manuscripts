/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.OrliczTauberianBridge

namespace CollatzSynthesis

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis.Tier3BClosure

/-- **Unconditional Tier 3B Closure (Exceptional Natural Density Zero):**
    For every real-valued threshold `f : ℕ → ℝ` tending to `+∞`, the exceptional set
    `{n : ℕ | ¬ (collatzMin n < f n)}` has asymptotic natural density `0`. -/
theorem unconditional_collatz_exceptional_nat_density_zero (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityZero (fun n => ¬ ((collatzMin n : ℝ) < f n)) := by
  obtain ⟨hg_mono, hsub_fg, hgf_tend⟩ := t22Uncond_monoNatEnvelope_props f
  let g := monoNatEnvelope f
  have hg_tend : Filter.Tendsto g Filter.atTop Filter.atTop := hgf_tend hf
  let P_g : ℕ → Prop := fun n => ¬ ((collatzMin n : ℝ) < g n)
  let P_f : ℕ → Prop := fun n => ¬ ((collatzMin n : ℝ) < f n)
  have hlog0 : Filter.Tendsto (fun N : ℕ => (logWeight P_g N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0) := tao_theorem_1_3_harmonic g hg_tend
  have hrem_tendsto := preExhaustion_shell_remainder_tendsto_zero
  have hUI := unconditional_green_uniform_integrability
  have hdyad_g : Filter.Tendsto (dyadicShellDensityPred P_g) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow2_tail : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
      rw [zero_mul] at h1
      exact h1.congr fun v => by rw [one_div, inv_pow]; ring
    rw [Metric.tendsto_atTop] at hpow2_tail
    obtain ⟨v₀, hv0⟩ := hpow2_tail (ε / 4) (by linarith)
    set v := max 1 v₀
    have hv_tail : (2 : ℝ) / (2 : ℝ) ^ v < ε / 4 := by
      have := hv0 v (le_max_right 1 v₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    obtain ⟨M, hM, K_ui, hK_ui⟩ := hUI (ε / 12) (by linarith)
    rw [Metric.tendsto_atTop] at hrem_tendsto
    obtain ⟨K_rem, hK_rem⟩ := hrem_tendsto (ε / 12) (by linarith)
    rw [Metric.tendsto_atTop] at hlog0
    obtain ⟨N_log, hN_log⟩ := hlog0 (ε / (12 * M)) (by positivity)
    set K₀ := max (max (K_ui + v + 1) (K_rem + v + 1)) (max (N_log + v + 1) (2 * v + 2))
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_ui_v : K_ui + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hK_rem_v : K_rem + v + 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK_log_v : N_log + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_2v : 2 * v + 2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    let fiber : ℕ → Finset ℕ := fun a => (dyadicShellPred P_g K).filter (fun n => val2 n = a)
    have hpart : dyadicShellPred P_g K = (Finset.range (K + 1)).biUnion fiber := by
      ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
      constructor
      · intro hn; have hm := hn
        rw [dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hm
        have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hm.1.1
        have hfac := two_pow_val2_mul_oddPart n hn1
        have hu1 : 1 ≤ oddPart n := by have := oddPart_odd n hn1; omega
        have h2v_le : 2 ^ val2 n ≤ n := by
          calc 2 ^ val2 n = 2 ^ val2 n * 1 := (mul_one _).symm
            _ ≤ 2 ^ val2 n * oddPart n := Nat.mul_le_mul_left _ hu1
            _ = n := hfac
        have hv_lt : val2 n < K + 1 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2v_le hm.1.2)
        exact ⟨val2 n, hv_lt, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hfib_inj : ∀ a : ℕ, Set.InjOn oddPart (fiber a : Set ℕ) := by
      intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hn1 : 1 ≤ n₁ := le_trans (Nat.one_le_pow K 2 (by decide)) hn₁.1.1.1
      have hn2 : 1 ≤ n₂ := le_trans (Nat.one_le_pow K 2 (by decide)) hn₂.1.1.1
      have hf1 := two_pow_val2_mul_oddPart n₁ hn1
      have hf2 := two_pow_val2_mul_oddPart n₂ hn2
      rw [hn₁.2] at hf1; rw [hn₂.2] at hf2
      change oddPart n₁ = oddPart n₂ at heq
      rw [← hf1, ← hf2, heq]
    have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (K - a) := by
      intro a ha
      have hKa_ge1 : 1 ≤ K - a := by omega
      have hmaps : Set.MapsTo oddPart (fiber a : Set ℕ)
          (((oddDyadicShell (K - a + 1)).filter P_g : Finset ℕ) : Set ℕ) := by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_Pg⟩, hvn⟩
        have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hn_lo
        have hfac := two_pow_val2_mul_oddPart n hn1
        rw [hvn] at hfac
        have hu_odd : oddPart n % 2 = 1 := oddPart_odd n hn1
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hu_lo : 2 ^ (K - a) ≤ oddPart n :=
          Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hfac]; exact hn_lo) (Nat.pow_pos (by decide))
        have hu_hi : oddPart n < 2 ^ (K - a + 1) :=
          (Nat.mul_lt_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ a)).mp (by rw [hfac, ← h2Ka1]; exact hn_hi)
        have hu_le_n : oddPart n ≤ n := by
          conv_rhs => rw [← hfac]
          exact Nat.le_mul_of_pos_left (oddPart n) (Nat.pow_pos (by decide) : 0 < 2 ^ a)
        have hu_Pg : P_g (oddPart n) := by
          dsimp [P_g] at hn_Pg ⊢; rw [not_lt] at hn_Pg ⊢
          have hgu : g (oddPart n) ≤ g n := hg_mono hu_le_n
          have hmin : (collatzMin n : ℝ) ≤ (collatzMin (oddPart n) : ℝ) := by
            have hc := t22Uncond_collatzMin_two_pow_mul_le a (oddPart n)
            rw [hfac] at hc; exact_mod_cast hc
          linarith
        rw [Finset.mem_coe, Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico,
          Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_Pg⟩
      have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter P_g).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card_of_injOn oddPart hmaps (hfib_inj a)
      have htaub := t22Uncond_odd_shell_tauberian_bound g hg_mono (K - a) hKa_ge1 M hM
      have hui_le := hK_ui (K - a) (by omega)
      have hrem_le : ((oddDyadicShell (K - a + 1) \ preExhaustionGoodSeeds (K - a)).card : ℝ) /
          (2 : ℝ) ^ (K - a) ≤ ε / 12 := by
        have hd := hK_rem (K - a) (by omega)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))] at hd
        exact hd.le
      have hN_ge_log : N_log ≤ 2 ^ (K - a + 1) - 1 := by
        have : K - a + 1 < 2 ^ (K - a + 1) := Nat.lt_two_pow_self
        omega
      have hlog_le : (logWeight P_g (2 ^ (K - a + 1) - 1) : ℝ) /
          (harmonic (2 ^ (K - a + 1) - 1) : ℝ) ≤ ε / (12 * M) := by
        have hd := hN_log (2 ^ (K - a + 1) - 1) hN_ge_log
        have hnn : 0 ≤ (logWeight P_g (2 ^ (K - a + 1) - 1) : ℝ) /
            (harmonic (2 ^ (K - a + 1) - 1) : ℝ) := by
          refine div_nonneg (by exact_mod_cast logWeight_nonneg P_g _) ?_
          rw [← logWeight_true]; exact_mod_cast logWeight_nonneg (fun _ => True) _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd.le
      have hMlog : M * ((logWeight P_g (2 ^ (K - a + 1) - 1) : ℝ) /
          (harmonic (2 ^ (K - a + 1) - 1) : ℝ)) ≤ ε / 12 := by
        calc M * ((logWeight P_g (2 ^ (K - a + 1) - 1) : ℝ) / (harmonic (2 ^ (K - a + 1) - 1) : ℝ))
            ≤ M * (ε / (12 * M)) := mul_le_mul_of_nonneg_left hlog_le hM.le
          _ = ε / 12 := by field_simp [hM.ne']
      have hfrac_le : (((oddDyadicShell (K - a + 1)).filter P_g).card : ℝ) /
          (2 : ℝ) ^ (K - a) ≤ ε / 4 := by linarith
      have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
      exact (div_le_iff₀ h2Ka_pos).mp
        ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hfrac_le)
    have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
      intro a ha; rw [Finset.mem_Ico] at ha
      have hmaps : Set.MapsTo oddPart (fiber a : Set ℕ)
          ((Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) : Finset ℕ) : Set ℕ) := by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_filter, dyadicShellPred, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
        have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow K 2 (by decide)) hn_lo
        have hfac := two_pow_val2_mul_oddPart n hn1; rw [hvn] at hfac
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        exact Finset.mem_Ico.mpr
          ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hfac]; exact hn_lo) (by positivity),
            (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ a)).mp (by rw [hfac, ← h2Ka1]; exact hn_hi)⟩
      exact_mod_cast (Finset.card_le_card_of_injOn oddPart hmaps (hfib_inj a)).trans_eq
        (by rw [Nat.card_Ico, pow_succ']; omega :
          (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
    have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
      intro w hw
      have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
        intro N; induction N with | zero => decide | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
        have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b :=
          Finset.sum_nbij' (fun a => K - a) (fun b => K - b)
            (fun a ha => by rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr (by omega))
            (fun b hb => by rw [Finset.mem_range] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
            (fun b hb => by rw [Finset.mem_range] at hb; omega)
            (fun _ _ => rfl)
        rw [hsum_eq]; have hg1 := hgeom (K - w); rw [pow_succ'] at hg1; omega
      exact_mod_cast hnat
    have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
      rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
      simpa using hsum_ico 0 (Nat.zero_le K)
    have hsum_tail_two : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
      have hR := hsum_ico v (by omega)
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
        conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
      rw [hpow]
      calc ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - v) := hR
        _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by
            field_simp [show (2 : ℝ) ^ v ≠ 0 by positivity]
    have hsplit_range : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj_range : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hcard_tot : ((dyadicShellPred P_g K).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
      have hR : ((dyadicShellPred P_g K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
        exact_mod_cast (by rw [hpart]; exact Finset.card_biUnion_le : (dyadicShellPred P_g K).card ≤ _)
      rw [hsplit_range, Finset.sum_union hdisj_range] at hR
      have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K := by
        calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
            ≤ ∑ a ∈ Finset.range v, (ε / 4) * (2 : ℝ) ^ (K - a) :=
              Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
          _ = (ε / 4) * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
          _ ≤ (ε / 4) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
                  (fun _ _ _ => by positivity))
                (by positivity)
          _ ≤ (ε / 4) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all_two (by positivity)
          _ = (ε / 2) * (2 : ℝ) ^ K := by ring
      have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v :=
        (Finset.sum_le_sum hfib_tail).trans hsum_tail_two
      linarith
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hdiv_tot : dyadicShellDensityPred P_g K ≤ ε / 2 + 2 / (2 : ℝ) ^ v := by
      unfold dyadicShellDensityPred
      calc ((dyadicShellPred P_g K).card : ℝ) / (2 : ℝ) ^ K
          ≤ ((ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K :=
            div_le_div_of_nonneg_right hcard_tot h2K_pos.le
        _ = ε / 2 + 2 / (2 : ℝ) ^ v := by field_simp [h2K_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (by unfold dyadicShellDensityPred; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))]
    linarith
  have hdyad_f : Filter.Tendsto (dyadicShellDensityPred P_f) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by unfold dyadicShellDensityPred; positivity) (fun k => ?_) hdyad_g
    unfold dyadicShellDensityPred dyadicShellPred
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun n hn => by
      rw [Finset.mem_filter] at hn ⊢
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 (by decide)) (Finset.mem_Ico.mp hn.1).1
      exact ⟨hn.1, hsub_fg n hn1 hn.2⟩
  exact t22Uncond_dyadic_decay_implies_natDensityZero P_f hdyad_f

/-- **Unconditional Tier 3B Closure (Natural Density One for Almost-Bounded Collatz Orbits):**
    For every real-valued function `f : ℕ → ℝ` tending to `+∞`, the set of starting integers
    `n` satisfying `Col_min(n) < f(n)` has unconditional asymptotic natural density `1`. -/
theorem unconditional_collatz_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) := by
  have h0 := unconditional_collatz_exceptional_nat_density_zero f hf
  unfold HasNatDensityOne
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (natCount (fun n => (collatzMin n : ℝ) < f n) N : ℝ) / (N : ℝ) =
        1 - (natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hadd : (natCount (fun n => (collatzMin n : ℝ) < f n) N : ℝ) +
        (natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) = (N : ℝ) := by
      exact_mod_cast natCount_compl_add (fun n => (collatzMin n : ℝ) < f n) N
    field_simp [hN_pos.ne']
    linarith
  have hsub : Filter.Tendsto
      (fun N : ℕ => 1 - (natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at hsub
  exact hsub.congr' (hev.mono fun _ h => h.symm)

/-- Odd-integer Syracuse orbit minimum `Syr_min(n) = inf_{t ≥ 0} iterSyracuse t n`. -/
noncomputable def syrOrbitMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ t : ℕ, iterSyracuse t n = m }

/-- Relative natural density of predicate `P` among odd integers in `[1, N]`. -/
noncomputable def oddRelativeNatDensity (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ P n)).card : ℝ) /
    (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ)

private theorem t22Uncond_collatz_eq_pow2_mul_iterSyracuse (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ r t : ℕ, iterCollatz k n = 2 ^ r * iterSyracuse t n := by
  induction k with
  | zero => exact ⟨0, 0, by simp [iterCollatz, iterSyracuse]⟩
  | succ k ih =>
    obtain ⟨r, t, hrt⟩ := ih
    have hstep_eq : iterCollatz (k + 1) n = collatzStep (iterCollatz k n) := by
      rw [iterCollatz_add k 1 n]
      rfl
    rw [hstep_eq, hrt]
    have hy_odd : iterSyracuse t n % 2 = 1 := iterSyracuse_odd t n hodd
    cases r with
    | zero =>
      rw [pow_zero, one_mul]
      have hne : iterSyracuse t n % 2 ≠ 0 := by omega
      have hcol : collatzStep (iterSyracuse t n) = 3 * iterSyracuse t n + 1 := by
        unfold collatzStep; simp [hne]
      have hfact : 2 ^ syracuseVal (iterSyracuse t n) * syracuseStep (iterSyracuse t n) =
          3 * iterSyracuse t n + 1 :=
        two_pow_val2_mul_oddPart (3 * iterSyracuse t n + 1) (by omega)
      refine ⟨syracuseVal (iterSyracuse t n), t + 1, ?_⟩
      rw [hcol, ← hfact]
      have hsyr : iterSyracuse (t + 1) n = syracuseStep (iterSyracuse t n) := by
        rw [iterSyracuse_add t 1 n]; rfl
      rw [hsyr]
    | succ r' =>
      refine ⟨r', t, ?_⟩
      rw [pow_succ', mul_assoc]
      unfold collatzStep
      have hev : (2 * (2 ^ r' * iterSyracuse t n)) % 2 = 0 := Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For every odd positive integer `n ≥ 1`, `syrOrbitMin n = collatzMin n`. -/
theorem syrOrbitMin_eq_collatzMin (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    syrOrbitMin n = collatzMin n := by
  let S_syr : Set ℕ := {m : ℕ | ∃ t : ℕ, iterSyracuse t n = m}
  let S_col : Set ℕ := {m : ℕ | ∃ k : ℕ, iterCollatz k n = m}
  have hne_syr : S_syr.Nonempty := ⟨n, 0, rfl⟩
  have hne_col : S_col.Nonempty := ⟨n, 0, rfl⟩
  apply le_antisymm
  · obtain ⟨k₀, hk₀⟩ : sInf S_col ∈ S_col := Nat.sInf_mem hne_col
    obtain ⟨r₀, t₀, hrt⟩ := t22Uncond_collatz_eq_pow2_mul_iterSyracuse k₀ hn hodd
    have hle1 : sInf S_syr ≤ iterSyracuse t₀ n := Nat.sInf_le ⟨t₀, rfl⟩
    have hpos_r : 1 ≤ 2 ^ r₀ := Nat.one_le_pow r₀ 2 (by decide)
    have hle2 : iterSyracuse t₀ n ≤ sInf S_col := by
      rw [← hk₀, hrt]
      exact Nat.le_mul_of_pos_left _ hpos_r
    exact le_trans hle1 hle2
  · obtain ⟨t₀, ht₀⟩ : sInf S_syr ∈ S_syr := Nat.sInf_mem hne_syr
    obtain ⟨k₀, hk₀⟩ := iterSyracuse_embeds t₀ n hodd
    exact Nat.sInf_le ⟨k₀, hk₀.trans ht₀⟩

private lemma t22Uncond_odd_ico_card_lower (N : ℕ) :
    (N + 1) / 2 ≤ ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card := by
  have hcard : (Finset.range ((N + 1) / 2)).card = (N + 1) / 2 := Finset.card_range _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun k => 2 * k + 1) (fun k hk => ?_)
    (fun k₁ _ k₂ _ h => by dsimp at h; omega)
  simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
  omega

/-- **Unconditional Odd-Integer Syracuse Natural Density `1` (Theorem 1.6 Upgrade of `tao2019` Remark 1.16):**
    For every diverging `f : ℕ → ℝ`, almost all odd `n ≥ 1` in relative natural density
    satisfy `Syr_min(n) < f(n)`. -/
theorem unconditional_syracuse_odd_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n))
      Filter.atTop (nhds 1) := by
  have h0 := unconditional_collatz_exceptional_nat_density_zero f hf
  have hbad_zero : Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
          (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto
        (fun N : ℕ => 2 * ((natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h0.const_mul (2 : ℝ)
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ h2
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hodd_lo := t22Uncond_odd_ico_card_lower N
    have hodd_pos : (0 : ℝ) < (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_le : (N : ℝ) ≤ 2 * (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by
      exact_mod_cast (show N ≤ 2 * ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card by omega)
    have hnum_le :
        ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card ≤
          natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N := by
      unfold natCount
      have hcount :
          ((Finset.range N).sum (fun i => if ¬ ((collatzMin (i + 1) : ℝ) < f (i + 1)) then 1 else 0)) =
            ((Finset.Ico 1 (N + 1)).filter (fun n => ¬ ((collatzMin n : ℝ) < f n))).card := by
        rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]
      rw [hcount]
      refine Finset.card_le_card fun n hn => ?_
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn.1).1
      rw [← syrOrbitMin_eq_collatzMin n hn1 hn.2.1]
      exact hn.2.2
    have hnum_r :
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) ≤
          (natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) := by
      exact_mod_cast hnum_le
    rw [div_le_iff₀ hodd_pos]
    calc (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ)
        ≤ (natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) := hnum_r
      _ = ((natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ)) * (N : ℝ) := by
            field_simp [hN_pos.ne']
      _ ≤ ((natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ)) *
            (2 * (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_le (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
      _ = 2 * ((natCount (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (N : ℝ)) *
            (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by ring
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n) N =
        1 - (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
              (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    let OddIco := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)
    let OddG := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ (syrOrbitMin n : ℝ) < f n)
    let OddB := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))
    have hunion : OddG ∪ OddB = OddIco := by
      ext n; simp only [OddG, OddB, OddIco, Finset.mem_union, Finset.mem_filter]
      by_cases hlt : (syrOrbitMin n : ℝ) < f n <;> simp [hlt]
    have hdisj : Disjoint OddG OddB := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
    have hcard_add : (OddG.card : ℝ) + (OddB.card : ℝ) = (OddIco.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] : OddG.card + OddB.card = OddIco.card)
    have hodd_lo := t22Uncond_odd_ico_card_lower N
    have hodd_pos : (0 : ℝ) < (OddIco.card : ℝ) := Nat.cast_pos.mpr (by dsimp [OddIco]; omega)
    unfold oddRelativeNatDensity
    change (OddG.card : ℝ) / (OddIco.card : ℝ) = 1 - (OddB.card : ℝ) / (OddIco.card : ℝ)
    field_simp [hodd_pos.ne']
    linarith
  have hsub : Filter.Tendsto
      (fun N : ℕ =>
        (1 : ℝ) -
          (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
            (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ))
      Filter.atTop (nhds ((1 : ℝ) - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  rw [sub_zero] at hsub
  exact hsub.congr' (hev.mono fun _ h => h.symm)

/-- **Unconditional Natural-Density-One Upgrade of `tao2019` Remark 1.16:**
    For every diverging `f : ℕ → ℝ`, both all-`ℕ` Collatz orbits (`Col_min(n) < f(n)`) and
    odd-`ℕ` Syracuse orbits (`Syr_min(n) < f(n)`) hold with unconditional natural density `1`. -/
theorem tao_remark_1_16_unconditional_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) ∧
      Filter.Tendsto (oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n))
        Filter.atTop (nhds 1) :=
  ⟨unconditional_collatz_natural_density_one f hf, unconditional_syracuse_odd_natural_density_one f hf⟩

end CollatzSynthesis


/- APAF Bioinformatics | UnconditionalNaturalDensityOne.lean | Approved | 2026-12-07 -/