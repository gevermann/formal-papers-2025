module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs
public import Papers.arxiv_2507_10495.MainTheorems
public import Papers.arxiv_2507_10495.SharpnessCounterexample

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Blow-Up Examples and Remark 2.1 Cross-Reference Counterexample

This module formalizes Examples 2.1 and 2.2 from Section 2 of A. A. Kon'kov and A. E. Shishkov
(`arXiv:2507.10495`), as well as an explicit counterexample illustrating the cross-reference
typo in Remark 2.1 (`\eqref{R2.1.2}` printed instead of `\eqref{R2.1.1}`):

- **Example 2.1 (`E2.1`)**: `Papers.arxiv_2507_10495.example_2_1_blowup` — blow-up for
  power-law nonlinearities `f₁(ζ) = ζ^{λ₁}`, `f₂(ζ) = ζ^{λ₂}` when `λ₁ λ₂ > 1` and at least
  one of `(n - m₂) λ₁ λ₂ - m₁ λ₂ - n ≤ 0` or `(n - m₁) λ₂ λ₁ - m₂ λ₁ - n ≤ 0` holds.
- **Example 2.2 (`E2.2`, blow-up direction)**: `Papers.arxiv_2507_10495.example_2_2_blowup` —
  blow-up for logarithmic nonlinearities `f_i(ζ) = ζ log^{ν_i}(e + ζ)` (`ν_i ≥ 0`) when
  `ν₁ + ν₂ > m₁ + m₂`.
- **Remark 2.1 (`R2.1`, cross-reference counterexample)**:
  `Papers.arxiv_2507_10495.remark_2_1_literal_typo_counterexample` — explicit non-trivial
  solution in dimension `n = 1` with `m₁ = m₂ = 2` showing that replacing `(2.1)` by `(2.6)`
  (`R2.1.2`) rather than `(2.5)` (`R2.1.1`) in Theorem 2.2 when `m₂ ≥ n` does not force
  triviality.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section Example21

private lemma isConvexNonlinearity_rpow {lam : ℝ} (hlam : 1 ≤ lam) :
    IsConvexNonlinearity (fun ζ : ℝ ↦ ζ ^ lam) := by
  refine ⟨fun ζ hζ ↦ Real.rpow_nonneg hζ _,
    Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hlam),
    convexOn_rpow hlam⟩

private lemma hasAsymptoticBounds_rpow {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 1 ≤ lam₂) :
    HasAsymptoticBounds (fun ζ : ℝ ↦ ζ ^ lam₁) (fun ζ : ℝ ↦ ζ ^ lam₂)
      lam₁ lam₂ lam₁ lam₂ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hlim_top : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun _ : ℝ ↦ (((1 : ℝ) / 1 : ℝ) : EReal)) atTop := by
    intro _ _
    simp only [div_one, EReal.coe_one, Filter.liminf_const]
    exact zero_lt_one
  have hlim_zero : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun _ : ℝ ↦ (((1 : ℝ) / 1 : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
    intro _ _
    simp only [div_one, EReal.coe_one, Filter.liminf_const]
    exact zero_lt_one
  refine ⟨hlam₁, hlam₂, hlam₁, hlam₂,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    monotoneOn_const, monotoneOn_const,
    continuousOn_const, continuousOn_const,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    monotoneOn_const, monotoneOn_const,
    continuousOn_const, continuousOn_const,
    fun ζ _ ↦ by rw [mul_one], fun ζ _ ↦ by rw [mul_one],
    fun ζ _ ↦ by rw [mul_one], fun ζ _ ↦ by rw [mul_one],
    hlim_top, hlim_top, hlim_zero, hlim_zero⟩

private lemma smallScaleIntegralInfinite_const_one {n m₁ m₂ : ℕ} {mu₁ mu₂ : ℝ}
    (hexp : ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - (m₁ : ℝ) * mu₂ - (n : ℝ) ≤ 0) :
    smallScaleIntegralInfinite n m₁ m₂ mu₁ mu₂ (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [smallScaleIntegralInfinite_def]
  let s : ℝ := ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - (m₁ : ℝ) * mu₂ - (n : ℝ) - 1
  have hs_le : s ≤ -1 := by dsimp [s]; linarith
  have heq : (fun r : ℝ ↦ ENNReal.ofReal (r ^ s * (1 : ℝ) ^ mu₂ * 1)) =
      fun r : ℝ ↦ ENNReal.ofReal (r ^ s) := by
    ext r; simp
  change ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ s * (1 : ℝ) ^ mu₂ * 1) = ⊤
  rw [heq]
  have hshell : ∀ k : ℕ,
      (1 / 2 : ENNReal) ≤ ∫⁻ r in Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))),
        ENNReal.ofReal (r ^ s) := by
    intro k
    have ha_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := zpow_pos zero_lt_two _
    have hab : (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have hconst :
        ∫⁻ _ in Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))),
          ENNReal.ofReal ((2 : ℝ) ^ (k : ℤ)) ≤
        ∫⁻ r in Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))),
          ENNReal.ofReal (r ^ s) := by
      refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_trans ha_pos hr.1
      have hr_le_one : r ≤ 1 := hr.2.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))
      apply ENNReal.ofReal_le_ofReal
      calc
        (2 : ℝ) ^ (k : ℤ) = ((2 : ℝ) ^ (-(k : ℤ))) ^ (-1 : ℝ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
          congr 1; push_cast; ring
        _ ≤ r ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hr.2 (by norm_num)
        _ ≤ r ^ s :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hs_le
    refine le_trans ?_ hconst
    rw [setLIntegral_const]
    have hvol : volume (Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(k + 1 : ℤ))) :=
      Real.volume_Ioc
    rw [hvol, ← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)]
    have hprod : (2 : ℝ) ^ (k : ℤ) * ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(k + 1 : ℤ))) = 1 / 2 := by
      rw [mul_sub, ← zpow_add₀ (two_ne_zero), add_neg_cancel, zpow_zero,
        ← zpow_add₀ (two_ne_zero), show (k : ℤ) + -(k + 1 : ℤ) = -1 by ring, zpow_neg_one]
      norm_num
    rw [hprod, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hij.symm)).symm
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro r hri hrj
    have h1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(i + 1 : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hri.1, hrj.2]
  have hunion_sub : (⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))) ⊆
      Set.Ioc (0 : ℝ) 1 := by
    refine Set.iUnion_subset fun k r hr ↦ ?_
    exact ⟨lt_trans (zpow_pos zero_lt_two _) hr.1,
      hr.2.trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))⟩
  have hsum_le :
      (∑' k : ℕ, ∫⁻ r in Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))),
        ENNReal.ofReal (r ^ s)) ≤
      ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ s) := by
    rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
    exact lintegral_mono_set hunion_sub
  have htop : (∑' _ : ℕ, (1 / 2 : ENNReal)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  exact top_unique (htop ▸ (tsum_le_tsum hshell).trans hsum_le)

/-- **Example 2.1 (`E2.1`)**: For power-law nonlinearities `f₁(ζ) = ζ^{λ₁}`, `f₂(ζ) = ζ^{λ₂}`
with `λ₁, λ₂ ≥ 1` and `λ₁ λ₂ > 1`, if at least one of the inequalities
`(n - m₂) λ₁ λ₂ - m₁ λ₂ - n ≤ 0` or `(n - m₁) λ₂ λ₁ - m₂ λ₁ - n ≤ 0` holds, then every
weak solution `(u₁, u₂)` of `(E2.1.1)` is trivial. -/
theorem example_2_1_blowup {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 1 ≤ lam₂) (hlam : 1 < lam₁ * lam₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b (fun ζ : ℝ ↦ ζ ^ lam₁) (fun ζ : ℝ ↦ ζ ^ lam₂) u₁ u₂)
    (hcond :
      ((n : ℝ) - (m₂ : ℝ)) * (lam₁ * lam₂) - (m₁ : ℝ) * lam₂ - (n : ℝ) ≤ 0 ∨
      ((n : ℝ) - (m₁ : ℝ)) * (lam₂ * lam₁) - (m₂ : ℝ) * lam₁ - (n : ℝ) ≤ 0) :
    IsTrivialSolution u₁ u₂ := by
  have hf₁ := isConvexNonlinearity_rpow hlam₁
  have hf₂ := isConvexNonlinearity_rpow hlam₂
  have hb := hasAsymptoticBounds_rpow hlam₁ hlam₂
  rcases hcond with h1 | h2
  · exact corollary_2_1 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hlam
      (smallScaleIntegralInfinite_const_one h1)
  · exact corollary_2_1_symm hn hm₁ hm₂ hab hf₁ hf₂ hb hsol (by linarith)
      (smallScaleIntegralInfinite_const_one h2)

end Example21

section Example22Blowup

private lemma log_exp_one_add_pos {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 < Real.log (Real.exp 1 + ζ) := by
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + ζ) := Real.log_le_log (Real.exp_pos 1) (by linarith)

private lemma log_exp_one_add_rpow_liminf_top {ν κ : ℝ}
    (hν : 0 ≤ ν) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Filter.liminf
      (fun ζ : ℝ ↦ (((Real.log (Real.exp 1 + ζ ^ κ)) ^ ν /
        (Real.log (Real.exp 1 + ζ)) ^ ν : ℝ) : EReal)) atTop := by
  obtain ⟨hκ0, _⟩ := hκ
  let c : ℝ := (κ / 2) ^ ν
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (half_pos hκ0) _
  have hev : ∀ᶠ ζ : ℝ in atTop,
      (c : EReal) ≤ (((Real.log (Real.exp 1 + ζ ^ κ)) ^ ν /
        (Real.log (Real.exp 1 + ζ)) ^ ν : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with ζ hζe
    have hζ_gt_one : 1 < ζ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hζe
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ_gt_one
    have hlogζ_ge_one : 1 ≤ Real.log ζ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hζe
    have hlogζ_pos : 0 < Real.log ζ := zero_lt_one.trans_le hlogζ_ge_one
    have hnum : κ * Real.log ζ ≤ Real.log (Real.exp 1 + ζ ^ κ) := by
      rw [← Real.log_rpow hζ_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hζ_pos _) (by linarith [Real.exp_pos 1])
    have hden_pos : 0 < Real.log (Real.exp 1 + ζ) := log_exp_one_add_pos hζ_pos.le
    have hden : Real.log (Real.exp 1 + ζ) ≤ 2 * Real.log ζ := by
      have hsq : Real.exp 1 + ζ ≤ ζ ^ 2 := by
        have h1 : Real.exp 1 ≤ ζ := hζe
        have h2 : 2 ≤ ζ := le_trans (by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith) hζe
        nlinarith
      calc
        Real.log (Real.exp 1 + ζ) ≤ Real.log (ζ ^ 2) :=
          Real.log_le_log (by linarith [Real.exp_pos 1]) hsq
        _ = 2 * Real.log ζ := by rw [Real.log_pow]; norm_num
    have hquot : κ / 2 ≤ Real.log (Real.exp 1 + ζ ^ κ) / Real.log (Real.exp 1 + ζ) := by
      rw [le_div_iff₀ hden_pos]
      calc
        (κ / 2) * Real.log (Real.exp 1 + ζ) ≤ (κ / 2) * (2 * Real.log ζ) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = κ * Real.log ζ := by ring
        _ ≤ Real.log (Real.exp 1 + ζ ^ κ) := hnum
    have hrpow : c ≤ (Real.log (Real.exp 1 + ζ ^ κ)) ^ ν / (Real.log (Real.exp 1 + ζ)) ^ ν := by
      rw [← Real.div_rpow (log_exp_one_add_pos (Real.rpow_nonneg hζ_pos.le _)).le hden_pos.le]
      exact Real.rpow_le_rpow (by positivity) hquot hν
    exact EReal.coe_le_coe_iff.mpr hrpow
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos)
    (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private lemma log_exp_one_add_rpow_liminf_zero {ν κ : ℝ}
    (hν : 0 ≤ ν) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Filter.liminf
      (fun ζ : ℝ ↦ (((Real.log (Real.exp 1 + ζ)) ^ ν /
        (Real.log (Real.exp 1 + ζ ^ κ)) ^ ν : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
  let c : ℝ := (2 ^ ν)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
  have hev : ∀ᶠ ζ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (c : EReal) ≤ (((Real.log (Real.exp 1 + ζ)) ^ ν /
        (Real.log (Real.exp 1 + ζ ^ κ)) ^ ν : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ζ hζ
    have hζ_pos : 0 < ζ := hζ.1
    have hζ_le_one : ζ ≤ 1 := hζ.2.le
    have hnum_ge : 1 ≤ (Real.log (Real.exp 1 + ζ)) ^ ν := by
      have h1 : 1 ≤ Real.log (Real.exp 1 + ζ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
      exact Real.one_le_rpow h1 hν
    have hden_pos : 0 < Real.log (Real.exp 1 + ζ ^ κ) :=
      log_exp_one_add_pos (Real.rpow_nonneg hζ_pos.le _)
    have hden_le : (Real.log (Real.exp 1 + ζ ^ κ)) ^ ν ≤ 2 ^ ν := by
      have h1 : Real.log (Real.exp 1 + ζ ^ κ) ≤ 2 := by
        have hpow_le : ζ ^ κ ≤ 1 := Real.rpow_le_one hζ_pos.le hζ_le_one hκ.1.le
        have he_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have harg_le : Real.exp 1 + ζ ^ κ ≤ Real.exp 2 := by
          calc
            Real.exp 1 + ζ ^ κ ≤ Real.exp 1 + Real.exp 1 := by linarith
            _ = 2 * Real.exp 1 := by ring
            _ ≤ Real.exp 1 * Real.exp 1 :=
                mul_le_mul_of_nonneg_right he_ge2 (Real.exp_pos 1).le
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        simpa only [Real.log_exp] using
          Real.log_le_log (by linarith [Real.rpow_nonneg hζ_pos.le κ, Real.exp_pos 1]) harg_le
      exact Real.rpow_le_rpow hden_pos.le h1 hν
    have hquot : c ≤ (Real.log (Real.exp 1 + ζ)) ^ ν / (Real.log (Real.exp 1 + ζ ^ κ)) ^ ν := by
      dsimp [c]
      rw [inv_eq_one_div]
      exact div_le_div₀ (by positivity) hnum_ge (Real.rpow_pos_of_pos hden_pos _) hden_le
    exact EReal.coe_le_coe_iff.mpr hquot
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos)
    (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private lemma hasAsymptoticBounds_log_rpow {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) :
    HasAsymptoticBounds
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₁)
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₂)
      1 1 1 1
      (fun ζ : ℝ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν₁)
      (fun ζ : ℝ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν₂)
      (fun r : ℝ ↦ (Real.log (Real.exp 1 + r)) ^ ν₁)
      (fun r : ℝ ↦ (Real.log (Real.exp 1 + r)) ^ ν₂) := by
  have hpos : ∀ {ν : ℝ} {ζ : ℝ}, 0 ≤ ζ → 0 < (Real.log (Real.exp 1 + ζ)) ^ ν :=
    fun hζ ↦ Real.rpow_pos_of_pos (log_exp_one_add_pos hζ) _
  have hmono : ∀ {ν : ℝ}, 0 ≤ ν →
      MonotoneOn (fun ζ : ℝ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν) (Set.Ici 0) := by
    intro ν hν x hx y hy hxy
    exact Real.rpow_le_rpow (log_exp_one_add_pos hx).le
      (Real.log_le_log (by linarith [Real.exp_pos 1, mem_Ici.mp hx]) (by linarith)) hν
  have hcont : ∀ {ν : ℝ},
      ContinuousOn (fun ζ : ℝ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν) (Set.Ici 0) := by
    intro ν x hx
    have harg_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1, mem_Ici.mp hx]
    have hlog_pos : 0 < Real.log (Real.exp 1 + x) := log_exp_one_add_pos hx
    refine ContinuousWithinAt.rpow_const ?_ (Or.inl hlog_pos.ne')
    exact ((continuousAt_const.add continuousAt_id).log harg_pos.ne').continuousWithinAt
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl,
    fun ζ hζ ↦ hpos (zero_le_one.trans hζ),
    fun ζ hζ ↦ hpos (zero_le_one.trans hζ),
    (hmono hν₁).mono (fun _ h ↦ zero_le_one.trans h),
    (hmono hν₂).mono (fun _ h ↦ zero_le_one.trans h),
    hcont.mono (fun _ h ↦ zero_le_one.trans h),
    hcont.mono (fun _ h ↦ zero_le_one.trans h),
    fun r hr ↦ hpos hr.1.le,
    fun r hr ↦ hpos hr.1.le,
    (hmono hν₁).mono (fun _ h ↦ h.1.le),
    (hmono hν₂).mono (fun _ h ↦ h.1.le),
    hcont.mono (fun _ h ↦ h.1.le),
    hcont.mono (fun _ h ↦ h.1.le),
    fun ζ _ ↦ by rw [Real.rpow_one],
    fun ζ _ ↦ by rw [Real.rpow_one],
    fun r _ ↦ by rw [Real.rpow_one],
    fun r _ ↦ by rw [Real.rpow_one],
    fun κ hκ ↦ log_exp_one_add_rpow_liminf_top hν₁ hκ,
    fun κ hκ ↦ log_exp_one_add_rpow_liminf_top hν₂ hκ,
    fun κ hκ ↦ log_exp_one_add_rpow_liminf_zero hν₁ hκ,
    fun κ hκ ↦ log_exp_one_add_rpow_liminf_zero hν₂ hκ⟩

/-- **Example 2.2 (`E2.2`, blow-up direction)**: For logarithmic nonlinearities
`f_i(ζ) = ζ log^{ν_i}(e + ζ)` with `ν₁, ν₂ ≥ 0`, if `ν₁ + ν₂ > m₁ + m₂`, then every weak
solution `(u₁, u₂)` of `(E2.2.1)` is trivial. -/
theorem example_2_2_blowup {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hcrit : (m₁ : ℝ) + (m₂ : ℝ) < ν₁ + ν₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₁)
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₂) u₁ u₂) :
    IsTrivialSolution u₁ u₂ := by
  have hf₁ := isConvexNonlinearity_id_mul_log_rpow ν₁ hν₁
  have hf₂ := isConvexNonlinearity_id_mul_log_rpow ν₂ hν₂
  let g₁ : ℝ → ℝ := fun ζ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν₁
  let g₂ : ℝ → ℝ := fun ζ ↦ (Real.log (Real.exp 1 + ζ)) ^ ν₂
  have hb := hasAsymptoticBounds_log_rpow hν₁ hν₂
  have hint_crit : criticalLargeScaleIntegralFinite m₁ m₂ g₁ g₂ := by
    rw [criticalLargeScaleIntegralFinite_def]
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 (Real.exp 1) ∪ Set.Ioi (Real.exp 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (Real.one_le_exp zero_le_one)).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      intro ζ hζ
      have hζ_pos : 0 < ζ := zero_lt_one.trans_le hζ.1
      have hg₁_pos : 0 < g₁ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
      have hg₂_pos : 0 < g₂ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
      have hden_pos : 0 < (g₁ ζ * g₂ ζ) ^ (1 / ((m₁ : ℝ) + (m₂ : ℝ))) * ζ :=
        mul_pos (Real.rpow_pos_of_pos (mul_pos hg₁_pos hg₂_pos) _) hζ_pos
      refine continuousWithinAt_const.div ?_ hden_pos.ne'
      refine ContinuousWithinAt.mul ?_ continuousWithinAt_id
      refine ContinuousWithinAt.rpow_const ?_ (Or.inl (mul_pos hg₁_pos hg₂_pos).ne')
      refine ContinuousWithinAt.mul ?_ ?_
      · refine ContinuousWithinAt.rpow_const ?_
          (Or.inl (log_exp_one_add_pos hζ_pos.le).ne')
        exact ((continuousAt_const.add continuousAt_id).log
          (show Real.exp 1 + ζ ≠ 0 by linarith [Real.exp_pos 1])).continuousWithinAt
      · refine ContinuousWithinAt.rpow_const ?_
          (Or.inl (log_exp_one_add_pos hζ_pos.le).ne')
        exact ((continuousAt_const.add continuousAt_id).log
          (show Real.exp 1 + ζ ≠ 0 by linarith [Real.exp_pos 1])).continuousWithinAt
    · let M : ℝ := (m₁ : ℝ) + (m₂ : ℝ)
      have hM_pos : 0 < M := by
        dsimp [M]
        have : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
        have : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
        linarith
      let q : ℝ := (ν₁ + ν₂) / M
      have hq_gt_one : 1 < q := (one_lt_div hM_pos).mpr hcrit
      have hdom_y : IntegrableOn (fun y : ℝ ↦ y ^ (-q)) (Set.Ioi (Real.log (Real.exp 1))) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by simp)
      have hdom : IntegrableOn (fun ζ : ℝ ↦ ζ⁻¹ * (Real.log ζ) ^ (-q))
          (Set.Ioi (Real.exp 1)) volume :=
        (integrableOn_comp_log_Ioi (fun y : ℝ ↦ y ^ (-q)) (Real.exp_pos 1)).mpr hdom_y
      have hmeas : AEStronglyMeasurable
          (fun ζ : ℝ ↦ 1 / ((g₁ ζ * g₂ ζ) ^ (1 / M) * ζ))
          (volume.restrict (Set.Ioi (Real.exp 1))) := by
        refine ContinuousOn.aestronglyMeasurable (fun ζ hζ ↦ ?_) measurableSet_Ioi
        have hζ_pos : 0 < ζ := lt_trans (Real.exp_pos 1) (mem_Ioi.mp hζ)
        have hg₁_pos : 0 < g₁ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
        have hg₂_pos : 0 < g₂ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
        have hden_pos : 0 < (g₁ ζ * g₂ ζ) ^ (1 / M) * ζ :=
          mul_pos (Real.rpow_pos_of_pos (mul_pos hg₁_pos hg₂_pos) _) hζ_pos
        refine continuousWithinAt_const.div ?_ hden_pos.ne'
        refine ContinuousWithinAt.mul ?_ continuousWithinAt_id
        refine ContinuousWithinAt.rpow_const ?_ (Or.inl (mul_pos hg₁_pos hg₂_pos).ne')
        refine ContinuousWithinAt.mul ?_ ?_
        · refine ContinuousWithinAt.rpow_const ?_
            (Or.inl (log_exp_one_add_pos hζ_pos.le).ne')
          exact ((continuousAt_const.add continuousAt_id).log
            (show Real.exp 1 + ζ ≠ 0 by linarith [Real.exp_pos 1])).continuousWithinAt
        · refine ContinuousWithinAt.rpow_const ?_
            (Or.inl (log_exp_one_add_pos hζ_pos.le).ne')
          exact ((continuousAt_const.add continuousAt_id).log
            (show Real.exp 1 + ζ ≠ 0 by linarith [Real.exp_pos 1])).continuousWithinAt
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
      have hζ_gt_e : Real.exp 1 < ζ := mem_Ioi.mp hζ
      have hζ_pos : 0 < ζ := lt_trans (Real.exp_pos 1) hζ_gt_e
      have hlog_ge_one : 1 ≤ Real.log ζ := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hζ_gt_e.le
      have hlog_pos : 0 < Real.log ζ := zero_lt_one.trans_le hlog_ge_one
      have hlog_le : Real.log ζ ≤ Real.log (Real.exp 1 + ζ) :=
        Real.log_le_log hζ_pos (by linarith [Real.exp_pos 1])
      have hg₁_ge : (Real.log ζ) ^ ν₁ ≤ g₁ ζ := Real.rpow_le_rpow hlog_pos.le hlog_le hν₁
      have hg₂_ge : (Real.log ζ) ^ ν₂ ≤ g₂ ζ := Real.rpow_le_rpow hlog_pos.le hlog_le hν₂
      have hprod_ge : (Real.log ζ) ^ (ν₁ + ν₂) ≤ g₁ ζ * g₂ ζ := by
        rw [Real.rpow_add hlog_pos]
        exact mul_le_mul hg₁_ge hg₂_ge (Real.rpow_nonneg hlog_pos.le _)
          (Real.rpow_nonneg (log_exp_one_add_pos hζ_pos.le).le _)
      have hrpow_ge : (Real.log ζ) ^ q ≤ (g₁ ζ * g₂ ζ) ^ (1 / M) := by
        calc
          (Real.log ζ) ^ q = ((Real.log ζ) ^ (ν₁ + ν₂)) ^ (1 / M) := by
              rw [← Real.rpow_mul hlog_pos.le]; congr 1; dsimp [q]; ring
          _ ≤ (g₁ ζ * g₂ ζ) ^ (1 / M) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hlog_pos.le _) hprod_ge (by positivity)
      have hg₁_pos : 0 < g₁ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
      have hg₂_pos : 0 < g₂ ζ := Real.rpow_pos_of_pos (log_exp_one_add_pos hζ_pos.le) _
      have hden_pos : 0 < (g₁ ζ * g₂ ζ) ^ (1 / M) * ζ :=
        mul_pos (Real.rpow_pos_of_pos (mul_pos hg₁_pos hg₂_pos) _) hζ_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        1 / ((g₁ ζ * g₂ ζ) ^ (1 / M) * ζ)
          ≤ 1 / ((Real.log ζ) ^ q * ζ) :=
            one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos hlog_pos _) hζ_pos)
              (mul_le_mul_of_nonneg_right hrpow_ge hζ_pos.le)
        _ = ζ⁻¹ * (Real.log ζ) ^ (-q) := by
            rw [Real.rpow_neg hlog_pos.le, one_div, mul_inv, mul_comm]
  exact corollary_2_4 hn hm₁ hm₂ hab hf₁ hf₂ hb hsol rfl rfl rfl rfl hint_crit

end Example22Blowup

section Remark21Counterexample

/-- **Remark 2.1 (`R2.1`, cross-reference counterexample)**: In Remark 2.1 (`konkov-shishkov.tex`,
line 326), the text prints `\eqref{R2.1.2}` instead of `\eqref{R2.1.1}` when stating the swapped
variant of Theorem 2.2 (`m₂ ≥ n`). In dimension `n = 1` with `m₁ = m₂ = 2`, `f₁(ζ) = f₂(ζ) = ζ`,
`λ₁ = λ₂ = μ₁ = μ₂ = 1`, and `g_i = h_i = 1`, both `n ≤ m₂` and `(2.6)` (`R2.1.2`) hold, yet
`u₁(x) = u₂(x) = exp(x₀)` is a non-trivial weak solution of `(1.1)`. -/
theorem remark_2_1_literal_typo_counterexample :
    ∃ (a b : MultiIndex 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ),
      (1 : ℕ) ≤ 2 ∧
      HasLinearCaratheodoryBound 1 2 2 a b 1 ∧
      IsConvexNonlinearity (fun ζ : ℝ ↦ ζ) ∧
      HasAsymptoticBounds (fun ζ : ℝ ↦ ζ) (fun ζ : ℝ ↦ ζ) 1 1 1 1
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      smallScaleIntegralInfinite 1 2 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) ∧
      IsWeakSolution 1 2 2 a b (fun ζ : ℝ ↦ ζ) (fun ζ : ℝ ↦ ζ) u₁ u₂ ∧
      ¬ IsTrivialSolution u₁ u₂ := by
  let a : MultiIndex 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ζ ↦ ζ
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x 0)
  have hcar : HasLinearCaratheodoryBound 1 2 2 a a 1 := by
    refine ⟨zero_lt_one,
      fun _ _ ↦ ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_id⟩,
      fun _ _ ↦ ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_id⟩,
      ae_of_all _ fun _ ζ ↦ ⟨fun _ _ ↦ by simp [a], fun _ _ ↦ by simp [a]⟩⟩
  have hconv : IsConvexNonlinearity (fun ζ : ℝ ↦ ζ) :=
    ⟨fun _ hζ ↦ hζ, monotoneOn_id, convexOn_id (convex_Ici 0)⟩
  have hb : HasAsymptoticBounds (fun ζ : ℝ ↦ ζ) (fun ζ : ℝ ↦ ζ) 1 1 1 1
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
    simpa only [Real.rpow_one] using hasAsymptoticBounds_rpow (le_rfl : (1 : ℝ) ≤ 1) le_rfl
  have hsmall : smallScaleIntegralInfinite 1 2 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    smallScaleIntegralInfinite_const_one (by norm_num)
  have hweak_one : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x, |u x| * φ x ≤
        (-1 : ℝ) ^ (2 : ℕ) *
          ∫ x, ∑ α ∈ multiIndices 1 2, a α x (u x) * partialMultiIndex α φ x := by
    intro φ hφ_diff hφ_supp _
    let α₀ : MultiIndex 1 := fun _ ↦ 2
    have hindices : multiIndices 1 2 = {α₀} := by
      ext α
      simp only [mem_multiIndices, multiIndexOrder_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.mem_singleton]
      constructor
      · intro h; ext j; fin_cases j; exact h
      · intro h; rw [h]
    simp only [hindices, Finset.sum_singleton]
    have hpow1 : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
    rw [hpow1, one_mul]
    have habs_u : ∀ x : EuclideanSpace ℝ (Fin 1), |u x| = u x :=
      fun x ↦ abs_of_pos (Real.exp_pos _)
    simp_rw [habs_u, a]
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let ψ : ℝ → ℝ := fun t ↦ φ (t • e₀)
    let ψ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (t • e₀) e₀
    let ψ₂ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 φ (t • e₀) (multiIndexVec α₀)
    have hvec_eq : ∀ k : Fin (multiIndexOrder α₀), multiIndexVec α₀ k = e₀ := by
      intro k
      obtain ⟨i, hi⟩ := exists_multiIndexVec_eq_single α₀ k
      rw [hi, Subsingleton.elim i 0]
    have hvec2 : multiIndexVec α₀ = fun _ : Fin (multiIndexOrder α₀) ↦ e₀ :=
      funext hvec_eq
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ s • e₀) ((1 : ℝ) • e₀) t :=
        (hasDerivAt_id' t).smul_const e₀
      rwa [one_smul] at h1
    have hiter_line : ∀ (k : ℕ) (t : ℝ),
        iteratedDeriv k ψ t = iteratedFDeriv ℝ k φ (t • e₀) (fun _ : Fin k ↦ e₀) := by
      intro k t
      induction k generalizing t with
      | zero => simp [ψ]
      | succ k ih =>
        have hfn : iteratedDeriv k ψ =
            fun s : ℝ ↦ iteratedFDeriv ℝ k φ (s • e₀) (fun _ : Fin k ↦ e₀) := by
          ext s; exact ih s
        rw [iteratedDeriv_succ, hfn, iteratedFDeriv_succ_apply_left]
        have hfderiv : HasFDerivAt (iteratedFDeriv ℝ k φ)
            (fderiv ℝ (iteratedFDeriv ℝ k φ) (t • e₀)) (t • e₀) :=
          (hφ_diff.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) _).hasFDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k φ (s • e₀))
            (fderiv ℝ (iteratedFDeriv ℝ k φ) (t • e₀) e₀) t :=
          hfderiv.comp_hasDerivAt t (hline_deriv t)
        let ev := ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 1)) ℝ (fun _ : Fin k ↦ e₀)
        exact (ev.hasFDerivAt.comp_hasDerivAt t hcomp).deriv
    have hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
      hφ_diff.comp (contDiff_id.smul contDiff_const)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ₁ t) t := by
      intro t
      have hf : HasFDerivAt φ (fderiv ℝ φ (t • e₀)) (t • e₀) :=
        (hφ_diff.differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hf.comp_hasDerivAt t (hline_deriv t)
    have hψ₁_eq_iter : ψ₁ = iteratedDeriv 1 ψ := by
      ext t
      rw [iteratedDeriv_one]
      exact (hψ_deriv t).deriv.symm
    have hψ₂_eq_iter : ψ₂ = iteratedDeriv 2 ψ := by
      ext t
      rw [hiter_line 2 t]
      dsimp [ψ₂]
      rw [hvec2]
      rfl
    have hψ₁_deriv : ∀ t : ℝ, HasDerivAt ψ₁ (ψ₂ t) t := by
      intro t
      rw [hψ₁_eq_iter, hψ₂_eq_iter, iteratedDeriv_succ (n := 1)]
      exact ((hψ_smooth.differentiable_iteratedDeriv 1
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1)) t).hasDerivAt)
    let emb : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
        ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv).symm
    have hmp : MeasurePreserving emb volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.trans
        (PiLp.volume_preserving_ofLp (Fin 1)).symm
    have hemb_apply : ∀ t : ℝ, emb t = t • e₀ := by
      intro t
      ext j
      fin_cases j
      simp [emb, e₀]
    obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let B : ℝ := max R 0 + 1
    have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_right R 0]
    have hψ_vanish : ∀ t : ℝ, B ≤ |t| → ψ t = 0 ∧ ψ₁ t = 0 ∧ ψ₂ t = 0 := by
      intro t ht
      have hnot_mem : t • e₀ ∉ tsupport φ := by
        intro hmem
        have hdist := hR hmem
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          show ‖e₀‖ = 1 by simp [e₀], mul_one] at hdist
        dsimp [B] at ht
        linarith [le_max_left R 0]
      have hev0 : φ =ᶠ[nhds (t • e₀)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_mem
      refine ⟨image_eq_zero_of_notMem_tsupport (f := φ) hnot_mem, ?_, ?_⟩
      · dsimp [ψ₁]
        rw [hev0.fderiv_eq]
        simp
      · rw [hψ₂_eq_iter]
        have hevψ : ψ =ᶠ[nhds t] 0 :=
          hev0.comp_tendsto ((continuous_id.smul continuous_const).tendsto t)
        rw [(hevψ.iteratedDeriv 2).eq_of_nhds]
        simp
    have hsupp_ψ : Function.support (fun t : ℝ ↦ Real.exp t * ψ t) ⊆ Set.Ioc (-B) B := by
      intro t ht
      rw [Function.mem_support] at ht
      have hlt : |t| < B := by
        by_contra hge
        push Not at hge
        rw [(hψ_vanish t hge).1, mul_zero] at ht
        exact ht rfl
      rw [abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩
    have hsupp_ψ₂ : Function.support (fun t : ℝ ↦ Real.exp t * ψ₂ t) ⊆ Set.Ioc (-B) B := by
      intro t ht
      rw [Function.mem_support] at ht
      have hlt : |t| < B := by
        by_contra hge
        push Not at hge
        rw [(hψ_vanish t hge).2.2, mul_zero] at ht
        exact ht rfl
      rw [abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hψ₁_cont : Continuous ψ₁ := by
      rw [hψ₁_eq_iter]
      exact hψ_smooth.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)
    have hψ₂_cont : Continuous ψ₂ := by
      rw [hψ₂_eq_iter]
      exact hψ_smooth.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr le_top)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ Real.hasDerivAt_exp t) (fun t _ ↦ hψ₁_deriv t)
      (Real.continuous_exp.intervalIntegrable (-B) B) (hψ₂_cont.intervalIntegrable (-B) B)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ Real.hasDerivAt_exp t) (fun t _ ↦ hψ_deriv t)
      (Real.continuous_exp.intervalIntegrable (-B) B) (hψ₁_cont.intervalIntegrable (-B) B)
    have hB_abs : |B| = B := abs_of_pos hB_pos
    have hnegB_abs : |-B| = B := by rw [abs_neg, hB_abs]
    have hψB : ψ B = 0 ∧ ψ₁ B = 0 :=
      ⟨(hψ_vanish B hB_abs.ge).1, (hψ_vanish B hB_abs.ge).2.1⟩
    have hψnegB : ψ (-B) = 0 ∧ ψ₁ (-B) = 0 :=
      ⟨(hψ_vanish (-B) hnegB_abs.ge).1, (hψ_vanish (-B) hnegB_abs.ge).2.1⟩
    have hint_interval_eq :
        (∫ t in (-B)..B, Real.exp t * ψ₂ t) = ∫ t in (-B)..B, Real.exp t * ψ t := by
      rw [hψB.2, hψnegB.2, mul_zero, mul_zero, sub_zero, zero_sub] at hibp1
      rw [hψB.1, hψnegB.1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp2
      linarith
    have hint_line_eq :
        (∫ t : ℝ, Real.exp t * ψ₂ t) = ∫ t : ℝ, Real.exp t * ψ t := by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp_ψ₂,
        ← intervalIntegral.integral_eq_integral_of_support_subset hsupp_ψ, hint_interval_eq]
    have hlhs_mp : ∫ x : EuclideanSpace ℝ (Fin 1), u x * φ x =
        ∫ t : ℝ, Real.exp t * ψ t := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [hemb_apply]
      dsimp [u, ψ, e₀]
      simp
    have hpartial2 : ∀ t : ℝ, partialMultiIndex α₀ φ (t • e₀) = ψ₂ t := by
      intro t
      dsimp [ψ₂]
      rw [partialMultiIndex_def, hvec2]
      rfl
    have hrhs_mp : ∫ x : EuclideanSpace ℝ (Fin 1), u x * partialMultiIndex α₀ φ x =
        ∫ t : ℝ, Real.exp t * ψ₂ t := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [hemb_apply, hpartial2]
      dsimp [u, e₀]
      simp
    rw [hlhs_mp, hrhs_mp, hint_line_eq]
  have hu_loc : LocallyIntegrable u volume :=
    (Real.continuous_exp.comp (EuclideanSpace.proj 0).continuous).locallyIntegrable
  have hweak : IsWeakSolution 1 2 2 a a (fun ζ : ℝ ↦ ζ) (fun ζ : ℝ ↦ ζ) u u := by
    have habs_loc : LocallyIntegrable (fun x ↦ |u x|) volume := by
      have heq : (fun x ↦ |u x|) = u := funext fun x ↦ abs_of_pos (Real.exp_pos _)
      rw [heq]; exact hu_loc
    exact ⟨hu_loc, hu_loc, habs_loc, habs_loc, hweak_one, hweak_one⟩
  have hnontriv : ¬ IsTrivialSolution u u := by
    intro htriv
    have hzero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u x = 0 := by
      rw [setIntegral_congr_ae measurableSet_ball (htriv.1.mono fun x hx _ ↦ hx)]
      simp
    have hpos : 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, u x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.exp_pos (x 0)).le)
        ((hu_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
          Metric.ball_subset_closedBall)]
      have hsupp : Function.support u = Set.univ := by
        ext x; simp [u, (Real.exp_pos _).ne']
      rw [hsupp, Set.univ_inter]
      exact Metric.measure_ball_pos volume 0 zero_lt_one
    linarith
  exact ⟨a, a, u, u, by norm_num, hcar, hconv, hb, hsmall, hweak, hnontriv⟩

end Remark21Counterexample

end Papers.arxiv_2507_10495

end
