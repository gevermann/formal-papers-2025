module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2512_05190.CellSizeRegulation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Population Cell-Size Moments, Narrow Gamma Birth Sizes, and Dimensional Scaling

Sections 1 (`main.tex:91`), 4.2 (Eqs. 45–47), Section 3 (dimensional scaling), and Appendix B
(Eqs. 68–69) of F. Jafarpour, "Exactly Solvable Population Model with Square-Root Growth Noise
and Cell-Size Regulation" (`arXiv:2512.05190v2`).

## Main declarations

- `popSizeMean`, `popSizeVar`, `_eq`, `_isBigO`: population mean/variance shifts and asymptotics.
- `integral_*detGeneralSizeDensity_Ioi`, `popSize*_detGeneralSizeDensity_isBigO`: moments.
- `absorbedMassZero_eq_green`: Appendix B Green's-kernel boundary-flux formula.
- `narrowGammaBirthCDF`, `cdf_gammaMeasure_narrowGamma`, `popSize*_narrowGamma`: Gamma case.
- `dimSizeDensity`, `dimMeanSize`, `dimVarSize`, `dim*_isBigO`: dimensional rescaling.

## Source correspondence

- `main.tex`, Section 1 (`main.tex:91`), Section 3 scaling
  (`main.tex:122`), Sec. 4.2 (`main.tex:337-364`, Eqs. 45–47), and Appendix B
  (`\label{sec:greens}`, `main.tex:495-501`, Eqs. 68–69).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Asymptotics

public section

/-! ### Exact Population Moments and Small-`\sigma` Shifts -/

/-- Population snapshot mean cell size `\langle s \rangle_{\mathrm{pop}} = \int_0^\infty s \,
n(s)\,ds` for `n = \mathrm{expMovingAvg}_\sigma(n_0)`. -/
noncomputable def popSizeMean (σ : ℝ) (n₀ : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s * expMovingAvg σ n₀ s
@[simp] lemma popSizeMean_apply (σ : ℝ) (n₀ : ℝ → ℝ) :
    popSizeMean σ n₀ = ∫ s in Ioi (0 : ℝ), s * expMovingAvg σ n₀ s := by unfold popSizeMean; rfl
lemma popSizeMean_def : popSizeMean = fun σ n₀ ↦ ∫ s in Ioi (0 : ℝ), s * expMovingAvg σ n₀ s := by
  unfold popSizeMean; rfl

/-- Population snapshot cell-size variance
`\mathrm{Var}(s)_{\mathrm{pop}} = \int_0^\infty s^2 n(s)\,ds - \mu_{\mathrm{pop}}^2`. -/
noncomputable def popSizeVar (σ : ℝ) (n₀ : ℝ → ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), s ^ 2 * expMovingAvg σ n₀ s) - (popSizeMean σ n₀) ^ 2
@[simp] lemma popSizeVar_apply (σ : ℝ) (n₀ : ℝ → ℝ) : popSizeVar σ n₀ =
    (∫ s in Ioi (0 : ℝ), s ^ 2 * expMovingAvg σ n₀ s) - (popSizeMean σ n₀) ^ 2 := by
  unfold popSizeVar; rfl
lemma popSizeVar_def : popSizeVar = fun σ n₀ ↦
    (∫ s in Ioi (0 : ℝ), s ^ 2 * expMovingAvg σ n₀ s) - (popSizeMean σ n₀) ^ 2 := by
  unfold popSizeVar; rfl

private lemma integral_Ioc_exp_sub_div_of_deriv {σ s' : ℝ} (hσ : σ ≠ 0) (hs' : 0 < s')
    {P Q : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (Q x) x) (hPc : Continuous P) (hQc : Continuous Q) :
    ∫ s in Ioc (0 : ℝ) s', (σ ^ 2 * Q s + P s) * Real.exp ((s - s') / σ ^ 2) =
      σ ^ 2 * (P s' - P 0 * Real.exp (-s' / σ ^ 2)) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) s',
      HasDerivAt (fun s ↦ P s * σ ^ 2 * Real.exp ((s - s') / σ ^ 2))
        ((σ ^ 2 * Q x + P x) * Real.exp ((x - s') / σ ^ 2)) x := fun x _ ↦
    (((hP x).mul_const (σ ^ 2)).mul
      (((hasDerivAt_id x).sub_const s').div_const (σ ^ 2)).exp).congr_deriv
      (by simp only [id_eq]; generalize Real.exp ((x - s') / σ ^ 2) = E; field_simp)
  rw [← intervalIntegral.integral_of_le hs'.le, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((((continuous_const.mul hQc).add hPc).mul (by fun_prop)).intervalIntegrable 0 s'),
    sub_self, zero_div, Real.exp_zero, zero_sub]; ring

private lemma integral_mul_exp_sub_div_Ioc {σ s' : ℝ} (hσ : σ ≠ 0) (hs' : 0 < s') :
    ∫ s in Ioc (0 : ℝ) s', s * Real.exp ((s - s') / σ ^ 2) =
      σ ^ 2 * (s' - σ ^ 2 + σ ^ 2 * Real.exp (-s' / σ ^ 2)) := by
  have h := integral_Ioc_exp_sub_div_of_deriv hσ hs' (P := fun s ↦ s - σ ^ 2) (Q := fun _ ↦ 1)
    (fun x ↦ (hasDerivAt_id x).sub_const (σ ^ 2)) (by fun_prop) continuous_const
  rw [show (fun s ↦ s * Real.exp ((s - s') / σ ^ 2)) = fun s ↦
    (σ ^ 2 * 1 + (s - σ ^ 2)) * Real.exp ((s - s') / σ ^ 2) by ext s; ring, h]; ring

private lemma integral_sq_mul_exp_sub_div_Ioc {σ s' : ℝ} (hσ : σ ≠ 0) (hs' : 0 < s') :
    ∫ s in Ioc (0 : ℝ) s', s ^ 2 * Real.exp ((s - s') / σ ^ 2) =
      σ ^ 2 * (s' ^ 2 - 2 * σ ^ 2 * s' + 2 * σ ^ 4 - 2 * σ ^ 4 * Real.exp (-s' / σ ^ 2)) := by
  have h := integral_Ioc_exp_sub_div_of_deriv hσ hs'
    (P := fun s ↦ s ^ 2 - 2 * σ ^ 2 * s + 2 * σ ^ 4) (Q := fun s ↦ 2 * s - 2 * σ ^ 2)
    (fun x ↦ (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul (2 * σ ^ 2))).add
      (hasDerivAt_const x (2 * σ ^ 4))).congr_deriv (by simp)) (by fun_prop) (by fun_prop)
  rw [show (fun s ↦ s ^ 2 * Real.exp ((s - s') / σ ^ 2)) = fun s ↦ (σ ^ 2 * (2 * s - 2 * σ ^ 2) +
    (s ^ 2 - 2 * σ ^ 2 * s + 2 * σ ^ 4)) * Real.exp ((s - s') / σ ^ 2) by ext s; ring, h]; ring

private lemma absorbedMassZero_nonneg {σ : ℝ} {n₀ : ℝ → ℝ}
    (hn₀_nn : ∀ s' ∈ Ioi (0 : ℝ), 0 ≤ n₀ s') : 0 ≤ absorbedMassZero σ n₀ :=
  absorbedMassZero_apply σ n₀ ▸ setIntegral_nonneg measurableSet_Ioi fun s' hs' ↦
    mul_nonneg (hn₀_nn s' hs') (Real.exp_pos _).le

/-- Population mean shift `\langle s \rangle_{\mathrm{pop}} = \langle s \rangle_0 -`
`\sigma^2 \int_0^\infty n_0 + \sigma^2 n_{\mathrm{abs}}` (`n = \mathrm{expMovingAvg}_\sigma`). -/
theorem popSizeMean_eq {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ}
    (hint0 : IntegrableOn n₀ (Ioi 0)) (hint1 : IntegrableOn (fun s' ↦ s' * n₀ s') (Ioi 0)) :
    popSizeMean σ n₀ = (∫ s' in Ioi (0 : ℝ), s' * n₀ s') -
      σ ^ 2 * (∫ s' in Ioi (0 : ℝ), n₀ s') + σ ^ 2 * absorbedMassZero σ n₀ := by
  have hfub := fubini_expMovingAvg_pow hσ 1 hint0 (by simpa only [pow_one] using hint1)
  simp only [pow_one] at hfub
  have hcongr : (1 / σ ^ 2) * ∫ s' in Ioi (0 : ℝ), n₀ s' * ∫ s in Ioc (0 : ℝ) s',
      s * Real.exp ((s - s') / σ ^ 2) = ∫ s' in Ioi (0 : ℝ),
        (s' * n₀ s' - σ ^ 2 * n₀ s' + σ ^ 2 * (n₀ s' * Real.exp (-s' / σ ^ 2))) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s' hs' ↦ ?_
    rw [integral_mul_exp_sub_div_Ioc hσ hs']; field_simp
  have hsub : IntegrableOn (fun s' ↦ s' * n₀ s' - σ ^ 2 * n₀ s') (Ioi 0) :=
    hint1.sub (hint0.const_mul (σ ^ 2))
  rw [popSizeMean_apply, hfub, hcongr,
    integral_add hsub ((integrableOn_mul_exp_neg_div (σ := σ) hint0).const_mul (σ ^ 2)),
    integral_sub hint1 (hint0.const_mul (σ ^ 2)), integral_const_mul, integral_const_mul,
    absorbedMassZero_apply]

/-- Exact variance shift `\mathrm{Var}(s)_{\mathrm{pop}} = \mathrm{Var}_0(s) + \sigma^4 -`
`\sigma^2 (2\mu_0 + \sigma^2 n_{\mathrm{abs}}) n_{\mathrm{abs}}` (`\int_0^\infty n_0 = 1`). -/
theorem popSizeVar_eq {σ : ℝ} (hσ : σ ≠ 0) {n₀ : ℝ → ℝ}
    (hint0 : IntegrableOn n₀ (Ioi 0)) (hint1 : IntegrableOn (fun s' ↦ s' * n₀ s') (Ioi 0))
    (hint2 : IntegrableOn (fun s' ↦ s' ^ 2 * n₀ s') (Ioi 0))
    (hnorm : ∫ s' in Ioi (0 : ℝ), n₀ s' = 1) :
    popSizeVar σ n₀ = ((∫ s' in Ioi (0 : ℝ), s' ^ 2 * n₀ s') -
        (∫ s' in Ioi (0 : ℝ), s' * n₀ s') ^ 2) + σ ^ 4 -
      σ ^ 2 * (2 * (∫ s' in Ioi (0 : ℝ), s' * n₀ s') + σ ^ 2 * absorbedMassZero σ n₀) *
        absorbedMassZero σ n₀ := by
  have hfub := fubini_expMovingAvg_pow hσ 2 hint0 hint2
  have hcongr : (1 / σ ^ 2) * ∫ s' in Ioi (0 : ℝ), n₀ s' * ∫ s in Ioc (0 : ℝ) s',
      s ^ 2 * Real.exp ((s - s') / σ ^ 2) = ∫ s' in Ioi (0 : ℝ), (s' ^ 2 * n₀ s' -
        2 * σ ^ 2 * (s' * n₀ s') + 2 * σ ^ 4 * n₀ s' -
        2 * σ ^ 4 * (n₀ s' * Real.exp (-s' / σ ^ 2))) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s' hs' ↦ ?_
    rw [integral_sq_mul_exp_sub_div_Ioc hσ hs']; field_simp
  have h12 : IntegrableOn (fun s' ↦ s' ^ 2 * n₀ s' - 2 * σ ^ 2 * (s' * n₀ s')) (Ioi 0) :=
    hint2.sub (hint1.const_mul (2 * σ ^ 2))
  have h123 : IntegrableOn (fun s' ↦ s' ^ 2 * n₀ s' - 2 * σ ^ 2 * (s' * n₀ s') +
      2 * σ ^ 4 * n₀ s') (Ioi 0) := h12.add (hint0.const_mul (2 * σ ^ 4))
  rw [popSizeVar_apply, hfub, hcongr,
    integral_sub h123 ((integrableOn_mul_exp_neg_div (σ := σ) hint0).const_mul (2 * σ ^ 4)),
    integral_add h12 (hint0.const_mul (2 * σ ^ 4)),
    integral_sub hint2 (hint1.const_mul (2 * σ ^ 2)), integral_const_mul, integral_const_mul,
    integral_const_mul, popSizeMean_eq hσ hint0 hint1, hnorm, absorbedMassZero_apply]; ring

/-- Upper bound `n_{\mathrm{abs}} \le e^{-s_{\min}/\sigma^2}` when `n_0` is nonnegative on
`(0, \infty)`, integrates to `1`, and vanishes on `(0, s_{\min}]`. -/
theorem absorbedMassZero_le_exp_neg_div {σ s_min : ℝ} {n₀ : ℝ → ℝ}
    (hn₀_nn : ∀ s' ∈ Ioi (0 : ℝ), 0 ≤ n₀ s') (hvanish : ∀ s' ∈ Ioc (0 : ℝ) s_min, n₀ s' = 0)
    (hint : IntegrableOn n₀ (Ioi 0)) (hnorm : ∫ s' in Ioi (0 : ℝ), n₀ s' = 1) :
    absorbedMassZero σ n₀ ≤ Real.exp (-s_min / σ ^ 2) := by
  have hle : ∫ s' in Ioi (0 : ℝ), n₀ s' * Real.exp (-s' / σ ^ 2) ≤
      ∫ s' in Ioi (0 : ℝ), n₀ s' * Real.exp (-s_min / σ ^ 2) :=
    setIntegral_mono_on (integrableOn_mul_exp_neg_div hint) (hint.mul_const _)
      measurableSet_Ioi fun s' (hs' : 0 < s') ↦ by
    by_cases hsm : s' ≤ s_min
    · simp [hvanish s' ⟨hs', hsm⟩]
    · push Not at hsm; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ))) (hn₀_nn s' hs')
  rw [integral_mul_const, hnorm, one_mul] at hle; simpa only [absorbedMassZero_apply] using hle

/-- Small-`\sigma` asymptotic shift `\langle s \rangle_{\mathrm{pop}} = \mu_0 - \sigma^2 +
O(e^{-s_{\min}/\sigma^2})` as `\sigma \to 0^+`. -/
theorem popSizeMean_isBigO {s_min μ₀ : ℝ} {n₀ : ℝ → ℝ}
    (hn₀_nn : ∀ s' ∈ Ioi (0 : ℝ), 0 ≤ n₀ s') (hvanish : ∀ s' ∈ Ioc (0 : ℝ) s_min, n₀ s' = 0)
    (hint0 : IntegrableOn n₀ (Ioi 0)) (hint1 : IntegrableOn (fun s' ↦ s' * n₀ s') (Ioi 0))
    (hnorm : ∫ s' in Ioi (0 : ℝ), n₀ s' = 1) (hmean0 : ∫ s' in Ioi (0 : ℝ), s' * n₀ s' = μ₀) :
    (fun σ ↦ popSizeMean σ n₀ - (μ₀ - σ ^ 2)) =O[𝓝[>] 0] fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ (hσ : σ ∈ Ioo 0 1)
  rw [popSizeMean_eq hσ.1.ne' hint0 hint1, hnorm, hmean0, mul_one, one_mul,
    show μ₀ - σ ^ 2 + σ ^ 2 * absorbedMassZero σ n₀ - (μ₀ - σ ^ 2) =
      σ ^ 2 * absorbedMassZero σ n₀ by ring,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg σ) (absorbedMassZero_nonneg hn₀_nn)),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have habs_le := absorbedMassZero_le_exp_neg_div (σ := σ) hn₀_nn hvanish hint0 hnorm
  nlinarith [Real.exp_pos (-s_min / σ ^ 2), show σ ^ 2 ≤ 1 by nlinarith [hσ.1, hσ.2]]

/-- Small-`\sigma` asymptotic variance shift `\mathrm{Var}(s)_{\mathrm{pop}} = \mathrm{Var}_0(s)
+ \sigma^4 + O(e^{-s_{\min}/\sigma^2})` as `\sigma \to 0^+`. -/
theorem popSizeVar_isBigO {s_min μ₀ m₂₀ : ℝ} {n₀ : ℝ → ℝ}
    (hn₀_nn : ∀ s' ∈ Ioi (0 : ℝ), 0 ≤ n₀ s') (hvanish : ∀ s' ∈ Ioc (0 : ℝ) s_min, n₀ s' = 0)
    (hint0 : IntegrableOn n₀ (Ioi 0)) (hint1 : IntegrableOn (fun s' ↦ s' * n₀ s') (Ioi 0))
    (hint2 : IntegrableOn (fun s' ↦ s' ^ 2 * n₀ s') (Ioi 0))
    (hnorm : ∫ s' in Ioi (0 : ℝ), n₀ s' = 1) (hmean0 : ∫ s' in Ioi (0 : ℝ), s' * n₀ s' = μ₀)
    (hmom2 : ∫ s' in Ioi (0 : ℝ), s' ^ 2 * n₀ s' = m₂₀) :
    (fun σ ↦ popSizeVar σ n₀ - ((m₂₀ - μ₀ ^ 2) + σ ^ 4)) =O[𝓝[>] 0]
      fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (2 * μ₀ + 1) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ (hσ : σ ∈ Ioo 0 1)
  rw [popSizeVar_eq hσ.1.ne' hint0 hint1 hint2 hnorm, hmean0, hmom2]
  have habs_nn := absorbedMassZero_nonneg (σ := σ) hn₀_nn
  have habs_le := absorbedMassZero_le_exp_neg_div (σ := σ) hn₀_nn hvanish hint0 hnorm
  have habs_le1 : absorbedMassZero σ n₀ ≤ 1 := absorbedMassZero_apply σ n₀ ▸ hnorm ▸
    setIntegral_mono_on (integrableOn_mul_exp_neg_div hint0) hint0 measurableSet_Ioi
      fun s' (hs' : 0 < s') ↦ mul_le_of_le_one_right (hn₀_nn s' hs') (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg σ)))
  have hμ0_nn : 0 ≤ μ₀ := hmean0 ▸ setIntegral_nonneg measurableSet_Ioi fun s' hs' ↦
    mul_nonneg hs'.le (hn₀_nn s' hs')
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
  have hfac : σ ^ 2 * (2 * μ₀ + σ ^ 2 * absorbedMassZero σ n₀) ≤ 2 * μ₀ + 1 :=
    have : σ ^ 2 * absorbedMassZero σ n₀ ≤ 1 := by nlinarith [sq_nonneg σ]
    by nlinarith [sq_nonneg σ]
  rw [show (m₂₀ - μ₀ ^ 2) + σ ^ 4 - σ ^ 2 * (2 * μ₀ + σ ^ 2 * absorbedMassZero σ n₀) *
      absorbedMassZero σ n₀ - ((m₂₀ - μ₀ ^ 2) + σ ^ 4) = -(σ ^ 2 * (2 * μ₀ +
      σ ^ 2 * absorbedMassZero σ n₀) * absorbedMassZero σ n₀) by ring,
    norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  nlinarith [Real.exp_pos (-s_min / σ ^ 2)]

/-! ### Generalized Inverse-Square Moments and Universal Expansions -/

private lemma integral_Ico_deriv {f F : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hc : ContinuousOn f (Icc u (2 * u))) (hd : ∀ s ∈ Icc u (2 * u), HasDerivAt F (f s) s) :
    IntegrableOn f (Ico u (2 * u)) ∧ ∫ s in Ico u (2 * u), f s = F (2 * u) - F u := by
  have hcc : uIcc u (2 * u) = Icc u (2 * u) := uIcc_of_le (by linarith)
  refine ⟨hc.integrableOn_Icc.mono_set Ico_subset_Icc_self, ?_⟩
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd s (hcc ▸ hs))
      ((hcc ▸ hc).intervalIntegrable)]

private lemma setIntegral_Ioc_sub {F f : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → F s = ∫ u in Ioc 0 s, f u)
    (hf : IntegrableOn f (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioc (s / 2) s, f u = F s - F (s / 2) := by
  rw [hF s hs, hF (s / 2) (half_pos hs), ← Ioc_union_Ioc_eq_Ioc (half_pos hs).le
    (half_le_self hs.le), setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set fun u hu ↦ (half_pos hs).trans hu.1)]; ring

private lemma integral_detGeneralSizeDensity_aux {F_b fLinBirth w u_val : ℝ → ℝ}
    (g : ℝ → ℝ) (invMean res : ℝ)
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hint_f : IntegrableOn fLinBirth (Ioi 0)) (hw_meas : Measurable w)
    (hw_int : ∀ u : ℝ, 0 < u → IntegrableOn w (Ico u (2 * u)))
    (hw_nn : ∀ u : ℝ, 0 < u → ∀ s ∈ Ico u (2 * u), 0 ≤ w s)
    (hval : ∀ u : ℝ, 0 < u → ∫ s in Ico u (2 * u), w s = u_val u)
    (hint_u : IntegrableOn (fun u ↦ fLinBirth u * u_val u) (Ioi 0))
    (hmom_u : ∫ u in Ioi (0 : ℝ), fLinBirth u * u_val u = res)
    (hg_eq : EqOn g (fun s ↦ (2 / invMean) * ((F_b s - F_b (s / 2)) * w s)) (Ioi 0)) :
    IntegrableOn g (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), g s = (2 / invMean) * res := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ :=
    ({p : ℝ × ℝ | p.2 / 2 < p.1 ∧ p.1 ≤ p.2}).indicator fun p ↦ fLinBirth p.1 * w p.2
  have hG_u (u : ℝ) : (fun s ↦ G (u, s)) =
      (Ico u (2 * u)).indicator (fun s ↦ fLinBirth u * w s) := by
    ext s; simp only [G, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico]
    by_cases h : s / 2 < u ∧ u ≤ s
    · simp [h, show s < 2 * u by linarith]
    · simp [h, show ¬(u ≤ s ∧ s < 2 * u) from fun h' ↦ h ⟨by linarith, h'.1⟩]
  have hG_meas : AEStronglyMeasurable G (μ₀.prod μ₀) :=
    ((hint_f.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      (hw_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator
      ((measurableSet_lt (measurable_snd.div_const 2) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))
  have h_res {u : ℝ} (hu : 0 < u) :
      μ₀.restrict (Ico u (2 * u)) = volume.restrict (Ico u (2 * u)) := by
    rw [Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr fun _ (hs : _ ∈ Ico u (2 * u)) ↦ hu.trans_le hs.1]
  have hG_int : Integrable G (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, hint_u.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [hG_u u]; refine (integrable_indicator_iff measurableSet_Ico).mpr ?_
      rw [IntegrableOn, h_res hu]; exact (hw_int u hu).const_mul (fLinBirth u)
    · have hnorm_eq : (fun s ↦ ‖G (u, s)‖) =
          (Ico u (2 * u)).indicator (fun s ↦ ‖fLinBirth u‖ * w s) := by
        ext s; simp only [congrFun (hG_u u) s, Set.indicator_apply]
        split_ifs with hm <;> [rw [norm_mul, Real.norm_of_nonneg (hw_nn u hu s hm)]; simp]
      have hu_nn : 0 ≤ u_val u := hval u hu ▸ setIntegral_nonneg measurableSet_Ico (hw_nn u hu)
      dsimp only; rw [hnorm_eq, integral_indicator measurableSet_Ico, h_res hu,
        integral_const_mul, hval u hu, norm_mul, Real.norm_of_nonneg hu_nn]
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      ∫ u in Ioi (0 : ℝ), G (u, s) = (F_b s - F_b (s / 2)) * w s := fun s (hs : 0 < s) ↦ by
    rw [show (fun u ↦ G (u, s)) = (Ioc (s / 2) s).indicator (fun u ↦ fLinBirth u * w s) from rfl,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr fun _ (hu : _ ∈ Ioc (s / 2) s) ↦ (half_pos hs).trans hu.1,
      integral_mul_const, setIntegral_Ioc_sub hF hint_f hs]
  have hinner_u : ∀ u ∈ Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (u, s) = fLinBirth u * u_val u :=
    fun u (hu : 0 < u) ↦ by
      rw [hG_u u, integral_indicator measurableSet_Ico, h_res hu, integral_const_mul, hval u hu]
  refine ⟨((hG_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun s hs ↦ hinner_s s hs)).const_mul (2 / invMean)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hg_eq hs).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hg_eq, integral_const_mul,
    ← setIntegral_congr_fun measurableSet_Ioi hinner_s,
    (integral_integral_swap (f := fun u s ↦ G (u, s)) hG_int).symm,
    setIntegral_congr_fun measurableSet_Ioi hinner_u, hmom_u]

/-- Normalization `\int_0^\infty n_0 = 1` of `detGeneralSizeDensity F_b invMean` when
`F_b(s) = \int_0^s f_b^{\mathrm{lin}}` and `invMean = \int_0^\infty f_b^{\mathrm{lin}}/u`
is nonzero. -/
theorem integral_detGeneralSizeDensity_Ioi {F_b fLinBirth : ℝ → ℝ} {invMean : ℝ}
    (hinv : invMean ≠ 0) (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ fLinBirth u / u) (Ioi 0))
    (hmom_inv : ∫ u in Ioi (0 : ℝ), fLinBirth u / u = invMean) :
    IntegrableOn (detGeneralSizeDensity F_b invMean) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), detGeneralSizeDensity F_b invMean s = 1 := by
  have hco (u : ℝ) (hu : 0 < u) := integral_Ico_deriv (f := fun s : ℝ ↦ (s ^ 2)⁻¹) hu
    (F := fun x : ℝ ↦ -x⁻¹) (fun s hs ↦ ((continuousAt_id.pow 2).inv₀
      (pow_ne_zero 2 (hu.trans_le hs.1).ne')).continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_inv (hu.trans_le hs.1).ne').neg.congr_deriv (by simp))
  have hres := integral_detGeneralSizeDensity_aux (u_val := fun u ↦ (2 * u)⁻¹)
    (detGeneralSizeDensity F_b invMean) invMean ((1 / 2) * invMean) hF hint_f (by fun_prop)
    (fun u hu ↦ (hco u hu).1) (fun _ _ s _ ↦ inv_nonneg.mpr (sq_nonneg s))
    (fun u hu ↦ by rw [(hco u hu).2]; field_simp [hu.ne']; ring)
    ((hint_inv.const_mul (1 / 2)).congr (ae_of_all _ fun _ ↦ by ring))
    (by rw [← hmom_inv, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring)
    (fun s _ ↦ by simp only [detGeneralSizeDensity_apply, div_eq_mul_inv]; ring)
  exact ⟨hres.1, by rw [hres.2]; field_simp⟩

/-- First moment `\int_0^\infty s \, n_0(s)\,ds = 2 \ln 2 / \langle 1/s_b \rangle_{\mathrm{lin}}`
of the generalized inverse-square law when `F_b(s) = \int_0^s f_b^{\mathrm{lin}}(u)\,du`. -/
theorem integral_mul_detGeneralSizeDensity_Ioi {F_b fLinBirth : ℝ → ℝ} (invMean : ℝ)
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hnorm_f : ∫ u in Ioi (0 : ℝ), fLinBirth u = 1) :
    IntegrableOn (fun s ↦ s * detGeneralSizeDensity F_b invMean s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s * detGeneralSizeDensity F_b invMean s = 2 * Real.log 2 / invMean := by
  have hco (u : ℝ) (hu : 0 < u) := integral_Ico_deriv (f := fun s : ℝ ↦ s⁻¹) hu (F := Real.log)
    (fun s hs ↦ (continuousAt_id.inv₀ (hu.trans_le hs.1).ne').continuousWithinAt)
    (fun s hs ↦ Real.hasDerivAt_log (hu.trans_le hs.1).ne')
  have hres := integral_detGeneralSizeDensity_aux (u_val := fun _ ↦ Real.log 2)
    (fun s ↦ s * detGeneralSizeDensity F_b invMean s) invMean (Real.log 2) hF hint_f (by fun_prop)
    (fun u hu ↦ (hco u hu).1) (fun u hu s hs ↦ inv_nonneg.mpr (hu.trans_le hs.1).le)
    (fun u hu ↦ by rw [(hco u hu).2, Real.log_mul (by norm_num) hu.ne']; ring)
    (hint_f.mul_const (Real.log 2)) (by rw [integral_mul_const, hnorm_f, one_mul])
    (fun s (hs : 0 < s) ↦ by simp only [detGeneralSizeDensity_apply]; field_simp [hs.ne'])
  exact ⟨hres.1, by rw [hres.2]; ring⟩

/-- Second moment `\int_0^\infty s^2 n_0(s)\,ds = 2 \bar{s}_b / \mathrm{invMean}` with
`\bar{s}_b = \int_0^\infty u f_b^{\mathrm{lin}}(u)\,du`. -/
theorem integral_sq_detGeneralSizeDensity_Ioi {F_b fLinBirth : ℝ → ℝ} (invMean : ℝ) {sbar_b : ℝ}
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_mean : IntegrableOn (fun u ↦ u * fLinBirth u) (Ioi 0))
    (hmean_f : ∫ u in Ioi (0 : ℝ), u * fLinBirth u = sbar_b) :
    IntegrableOn (fun s ↦ s ^ 2 * detGeneralSizeDensity F_b invMean s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ 2 * detGeneralSizeDensity F_b invMean s = 2 * sbar_b / invMean := by
  have hres := integral_detGeneralSizeDensity_aux (u_val := fun u ↦ u)
    (fun s ↦ s ^ 2 * detGeneralSizeDensity F_b invMean s) invMean sbar_b hF hint_f
    measurable_const (fun _ _ ↦ continuousOn_const.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (fun _ _ _ _ ↦ zero_le_one) (fun u hu ↦ by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (by linarith)]
      ring)
    (hint_mean.congr (ae_of_all _ fun _ ↦ mul_comm _ _))
    (by rw [← hmean_f]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _)
    (fun s (hs : 0 < s) ↦ by simp only [detGeneralSizeDensity_apply]; field_simp [hs.ne'])
  exact ⟨hres.1, by rw [hres.2]; ring⟩

/-- Nonnegativity of `detGeneralSizeDensity F_b invMean` on `(0, \infty)` when `F_b` is the
cumulative integral of a nonnegative integrable density `fLinBirth` and `0 < invMean`. -/
theorem detGeneralSizeDensity_nonneg_of_nonneg {F_b fLinBirth : ℝ → ℝ} {invMean : ℝ}
    (hinv_pos : 0 < invMean) (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fLinBirth u) (hint_f : IntegrableOn fLinBirth (Ioi 0)) :
    ∀ s ∈ Ioi (0 : ℝ), 0 ≤ detGeneralSizeDensity F_b invMean s := fun s (hs : 0 < s) ↦ by
  have hdiff : 0 ≤ F_b s - F_b (s / 2) := setIntegral_Ioc_sub hF hint_f hs ▸
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hf_nn u ((half_pos hs).trans hu.1)
  simp only [detGeneralSizeDensity_apply]; positivity

/-- Vanishing of `detGeneralSizeDensity F_b invMean` on `(0, s_{\min}]` when `fLinBirth` vanishes
there. -/
theorem detGeneralSizeDensity_eq_zero_of_eqOn {F_b fLinBirth : ℝ → ℝ} {invMean s_min : ℝ}
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hvanish_f : ∀ u ∈ Ioc (0 : ℝ) s_min, fLinBirth u = 0) :
    ∀ s ∈ Ioc (0 : ℝ) s_min, detGeneralSizeDensity F_b invMean s = 0 := fun s hs ↦ by
  have h0 {t : ℝ} (ht0 : 0 < t) (hts : t ≤ s_min) : F_b t = 0 := hF t ht0 ▸
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hvanish_f u ⟨hu.1, hu.2.trans hts⟩
  simp [detGeneralSizeDensity_apply, h0 hs.1 hs.2,
    h0 (half_pos hs.1) ((half_le_self hs.1.le).trans hs.2)]

/-- Universal small-`\sigma` mean `\langle s \rangle_{\mathrm{pop}} =`
`2 \ln 2 / \langle 1/s_b \rangle_{\mathrm{lin}} - \sigma^2 + O(e^{-s_{\min}/\sigma^2})`. -/
theorem popSizeMean_detGeneralSizeDensity_isBigO {F_b fLinBirth : ℝ → ℝ} {invMean s_min : ℝ}
    (hinv_pos : 0 < invMean) (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fLinBirth u)
    (hvanish_f : ∀ u ∈ Ioc (0 : ℝ) s_min, fLinBirth u = 0)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ fLinBirth u / u) (Ioi 0))
    (hnorm_f : ∫ u in Ioi (0 : ℝ), fLinBirth u = 1)
    (hmom_inv : ∫ u in Ioi (0 : ℝ), fLinBirth u / u = invMean) :
    (fun σ ↦ popSizeMean σ (detGeneralSizeDensity F_b invMean) -
        (2 * Real.log 2 / invMean - σ ^ 2)) =O[𝓝[>] 0]
      fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  obtain ⟨hint0, hnorm0⟩ := integral_detGeneralSizeDensity_Ioi hinv_pos.ne' hF hint_f hint_inv
    hmom_inv
  obtain ⟨hint1, hmean0⟩ := integral_mul_detGeneralSizeDensity_Ioi invMean hF hint_f hnorm_f
  exact popSizeMean_isBigO (detGeneralSizeDensity_nonneg_of_nonneg hinv_pos hF hf_nn hint_f)
    (detGeneralSizeDensity_eq_zero_of_eqOn hF hvanish_f) hint0 hint1 hnorm0 hmean0

/-- Small-`\sigma` variance `\mathrm{Var}(s)_{\mathrm{pop}} = 2 \bar{s}_b / \mathrm{invMean} -`
`4(\ln 2)^2 / \mathrm{invMean}^2 + \sigma^4 + O(e^{-s_{\min}/\sigma^2})` as `\sigma \to 0^+`. -/
theorem popSizeVar_detGeneralSizeDensity_isBigO {F_b fLinBirth : ℝ → ℝ}
    {invMean sbar_b s_min : ℝ} (hinv_pos : 0 < invMean)
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fLinBirth u)
    (hvanish_f : ∀ u ∈ Ioc (0 : ℝ) s_min, fLinBirth u = 0)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ fLinBirth u / u) (Ioi 0))
    (hint_mean : IntegrableOn (fun u ↦ u * fLinBirth u) (Ioi 0))
    (hnorm_f : ∫ u in Ioi (0 : ℝ), fLinBirth u = 1)
    (hmean_f : ∫ u in Ioi (0 : ℝ), u * fLinBirth u = sbar_b)
    (hmom_inv : ∫ u in Ioi (0 : ℝ), fLinBirth u / u = invMean) :
    (fun σ ↦ popSizeVar σ (detGeneralSizeDensity F_b invMean) -
        ((2 * sbar_b / invMean - (2 * Real.log 2 / invMean) ^ 2) + σ ^ 4)) =O[𝓝[>] 0]
      fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  obtain ⟨hint0, hnorm0⟩ := integral_detGeneralSizeDensity_Ioi hinv_pos.ne' hF hint_f hint_inv
    hmom_inv
  obtain ⟨hint1, hmean0⟩ := integral_mul_detGeneralSizeDensity_Ioi invMean hF hint_f hnorm_f
  obtain ⟨hint2, hmom2⟩ := integral_sq_detGeneralSizeDensity_Ioi invMean hF hint_f hint_mean
    hmean_f
  exact popSizeVar_isBigO (detGeneralSizeDensity_nonneg_of_nonneg hinv_pos hF hf_nn hint_f)
    (detGeneralSizeDensity_eq_zero_of_eqOn hF hvanish_f) hint0 hint1 hint2 hnorm0 hmean0 hmom2

/-! ### Absorbed-Mass Green's Integral Equivalence -/

private lemma hasDerivAt_greenFluxKernel {σ s : ℝ} (hσ : σ ≠ 0) (hs : 0 < s) :
    HasDerivAt (fun x ↦ σ ^ 2 * Real.exp (-x / σ ^ 2) / x - Real.expIntegralE1 (x / σ ^ 2))
      (-σ ^ 2 * Real.exp (-s / σ ^ 2) / s ^ 2) s := by
  have hnum : HasDerivAt (fun x ↦ σ ^ 2 * Real.exp (-x / σ ^ 2)) (-Real.exp (-s / σ ^ 2)) s :=
    (((hasDerivAt_neg s).div_const (σ ^ 2)).exp.const_mul (σ ^ 2)).congr_deriv (by field_simp)
  have he1 := (Real.hasDerivAt_expIntegralE1 (div_pos hs (sq_pos_of_ne_zero hσ))).comp s
    (by simpa using (hasDerivAt_id s).div_const (σ ^ 2))
  refine ((hnum.div (hasDerivAt_id s) hs.ne').sub he1).congr_deriv ?_
  simp only [id_eq, ← neg_div]; field_simp [hs.ne']; ring

private lemma integral_Ioi_eq_zero_of_hasDerivAt {Φ ψ : ℝ → ℝ}
    (hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt Φ (ψ s) s) (hint : IntegrableOn ψ (Ioi 0))
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (htop : Tendsto Φ atTop (𝓝 0)) :
    ∫ s in Ioi (0 : ℝ), ψ s = 0 := by
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ hd x hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint.mono_set Ioc_subset_Ioi_self)) h0
    ((hd 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hR := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 1 zero_lt_one).continuousAt.continuousWithinAt (fun x hx ↦ hd x (zero_lt_one.trans hx))
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)) htop
  rw [intervalIntegral.integral_of_le zero_le_one] at hL
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi zero_le_one))]; linarith

/-- Green's integral equivalence for the absorbed boundary mass `n_{\mathrm{abs}}` in terms of the
rate difference `\alpha(s) - \beta(s)`. -/
theorem absorbedMassZero_eq_green {σ : ℝ} (hσ : σ ≠ 0) {F_b fLinBirth : ℝ → ℝ} {invMean : ℝ}
    (hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F_b (fLinBirth s) s)
    (hlim0 : Tendsto (fun s ↦ (σ ^ 2 * Real.exp (-s / σ ^ 2) +
        s * Real.cauchyExpIntegral (-s / σ ^ 2)) * (s * detGeneralSizeDensity F_b invMean s))
      (𝓝[>] 0) (𝓝 0))
    (hlimTop : Tendsto (fun s ↦ (σ ^ 2 * Real.exp (-s / σ ^ 2) +
        s * Real.cauchyExpIntegral (-s / σ ^ 2)) * (s * detGeneralSizeDensity F_b invMean s))
      atTop (𝓝 0))
    (hint_n0 : IntegrableOn (detGeneralSizeDensity F_b invMean) (Ioi 0))
    (hint_green : IntegrableOn (fun s ↦ (σ ^ 2 * Real.exp (-s / σ ^ 2) +
        s * Real.cauchyExpIntegral (-s / σ ^ 2)) *
        (symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s)) (Ioi 0)) :
    absorbedMassZero σ (detGeneralSizeDensity F_b invMean) =
      -(1 / σ ^ 2) * ∫ s in Ioi (0 : ℝ),
        (σ ^ 2 * Real.exp (-s / σ ^ 2) + s * Real.cauchyExpIntegral (-s / σ ^ 2)) *
          (symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s) := by
  let n₀ := detGeneralSizeDensity F_b invMean
  let K : ℝ → ℝ := fun s ↦ σ ^ 2 * Real.exp (-s / σ ^ 2) / s - Real.expIntegralE1 (s / σ ^ 2)
  let green s := (σ ^ 2 * Real.exp (-s / σ ^ 2) + s * Real.cauchyExpIntegral (-s / σ ^ 2)) *
    (symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s)
  have hEi {s : ℝ} (hs : 0 < s) :
      Real.cauchyExpIntegral (-s / σ ^ 2) = -Real.expIntegralE1 (s / σ ^ 2) := by
    rw [neg_div]; exact Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity)
  have hΦ_eq : ∀ s ∈ Ioi (0 : ℝ), K s * (s ^ 2 * n₀ s) = (σ ^ 2 * Real.exp (-s / σ ^ 2) +
      s * Real.cauchyExpIntegral (-s / σ ^ 2)) * (s * n₀ s) := fun s (hs : 0 < s) ↦ by
    dsimp only [K]; rw [hEi hs]; field_simp [hs.ne']; ring
  have hΦ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun x ↦ K x * (x ^ 2 * n₀ x))
      (-σ ^ 2 * (n₀ s * Real.exp (-s / σ ^ 2)) - green s) s := fun s (hs : 0 < s) ↦ by
    have hd_half : HasDerivAt (fun x ↦ F_b (x / 2)) (fLinBirth (s / 2) * (1 / 2)) s :=
      (hd (s / 2) (half_pos hs)).comp s ((hasDerivAt_id s).div_const (2 : ℝ))
    have hh_ev : (fun x ↦ x ^ 2 * n₀ x) =ᶠ[𝓝 s] fun x ↦ (2 / invMean) * (F_b x - F_b (x / 2)) :=
      eventually_of_mem (Ioi_mem_nhds hs) fun x (hx : 0 < x) ↦ by
        simp only [n₀, detGeneralSizeDensity_apply]; field_simp [hx.ne']
    have hh_val : (2 / invMean) * (fLinBirth s - fLinBirth (s / 2) * (1 / 2)) =
        -s * (symDivRate fLinBirth invMean s - symBirthRate fLinBirth invMean s) := by
      simp only [symDivRate_eq_div, symBirthRate_apply]
      by_cases hinv : invMean = 0 <;> [simp [hinv]; (field_simp [hs.ne', hinv]; ring)]
    refine ((hasDerivAt_greenFluxKernel hσ hs).mul ((((hd s hs).sub hd_half).const_mul
      (2 / invMean)).congr_of_eventuallyEq hh_ev |>.congr_deriv hh_val)).congr_deriv ?_
    dsimp only [K, green]; rw [hEi hs]; field_simp [hs.ne']; ring
  have hzero := integral_Ioi_eq_zero_of_hasDerivAt hΦ_deriv
    (((integrableOn_mul_exp_neg_div hint_n0).const_mul (-σ ^ 2)).sub hint_green)
    (hlim0.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hΦ_eq s hs).symm))
    (hlimTop.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ (hΦ_eq s hs).symm))
  rw [integral_sub ((integrableOn_mul_exp_neg_div hint_n0).const_mul (-σ ^ 2)) hint_green,
    integral_const_mul, ← absorbedMassZero_apply] at hzero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero 2 hσ) (absorbedMassZero σ n₀),
    show σ ^ 2 * absorbedMassZero σ n₀ = -∫ s in Ioi (0 : ℝ), green s by linarith]; ring

/-! ### Narrow Gamma Birth-Size Distribution -/

/-- Narrow Gamma birth-size CDF
`F_b(s) = \gamma(\sigma_{s_b}^{-2}, \sigma_{s_b}^{-2} s) / \Gamma(\sigma_{s_b}^{-2})`. -/
noncomputable def narrowGammaBirthCDF (σ_sb s : ℝ) : ℝ :=
  TauCeti.regularizedGamma (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2 * s)
@[simp] lemma narrowGammaBirthCDF_apply (σ_sb s : ℝ) : narrowGammaBirthCDF σ_sb s =
    TauCeti.regularizedGamma (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2 * s) := by unfold narrowGammaBirthCDF; rfl
lemma narrowGammaBirthCDF_def : narrowGammaBirthCDF = fun σ_sb s ↦
    TauCeti.regularizedGamma (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2 * s) := by unfold narrowGammaBirthCDF; rfl

/-- Identification of `narrowGammaBirthCDF σ_sb` with the cumulative distribution function of
`ProbabilityTheory.gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2)` for `σ_sb > 0`. -/
theorem cdf_gammaMeasure_narrowGamma {σ_sb : ℝ} (hσ : 0 < σ_sb) (s : ℝ) :
    cdf (gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2)) s = narrowGammaBirthCDF σ_sb s := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hσ)
  rw [TauCeti.Probability.cdf_gammaMeasure_eq hp hp s, narrowGammaBirthCDF_apply]

/-- Integral representation of `narrowGammaBirthCDF` in terms of `gammaPDFReal` for `0 < σ_sb`. -/
theorem narrowGammaBirthCDF_eq_integral {σ_sb s : ℝ} (hσ : 0 < σ_sb) (hs : 0 ≤ s) :
    narrowGammaBirthCDF σ_sb s =
      ∫ u in Ioc (0 : ℝ) s, gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hσ)
  have hint := TauCeti.Probability.integrable_gammaPDFReal hp hp
  have hneg : ∫ u in Iic (0 : ℝ), gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by simp [gammaPDFReal, not_le.mpr hu]
  rw [← cdf_gammaMeasure_narrowGamma hσ, cdf_gammaMeasure_eq_integral hp hp s,
    ← Iic_union_Ioc_eq_Iic hs, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn, hneg, zero_add]

private lemma gammaMeasure_narrowGamma_to_Ioi {σ_sb : ℝ} (hσ : 0 < σ_sb) {g : ℝ → ℝ}
    (hint : Integrable g (gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2))) :
    IntegrableOn (fun u ↦ g u * gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), g u * gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u =
        ∫ x, g x ∂gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hσ)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hp hp] at hint
  refine ⟨hint.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
    simp only [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]; ring), ?_⟩
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hp hp]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    simp only [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]; ring

/-- Normalization of the narrow Gamma birth-size density on `(0, \infty)`. -/
theorem integral_gammaPDFReal_narrowGamma_Ioi {σ_sb : ℝ} (hσ : 0 < σ_sb) :
    IntegrableOn (gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u = 1 := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hσ)
  have : IsProbabilityMeasure (gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2)) :=
    isProbabilityMeasure_gammaMeasure hp hp
  have h := gammaMeasure_narrowGamma_to_Ioi hσ (integrable_const (1 : ℝ))
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ,
    ENNReal.toReal_one] at h
  exact ⟨h.1.congr (ae_of_all _ fun _ ↦ one_mul _), by simpa only [one_mul] using h.2⟩

/-- Unit mean birth size `\int_0^\infty u f_b^{\mathrm{lin}}(u)\,du = 1` for the narrow Gamma
birth-size distribution (`0 < σ_sb`). -/
theorem integral_mul_gammaPDFReal_narrowGamma_Ioi {σ_sb : ℝ} (hσ : 0 < σ_sb) :
    IntegrableOn (fun u ↦ u * gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u * gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u = 1 := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hσ)
  have h := gammaMeasure_narrowGamma_to_Ioi hσ
    (by simpa using TauCeti.Probability.integrable_pow_gammaMeasure hp hp 1)
  rw [TauCeti.Probability.integral_id_gammaMeasure hp hp, div_self hp.ne'] at h; exact h

/-- Inverse mean birth size `\langle 1/s_b \rangle_{\mathrm{lin}} = (1 - \sigma_{s_b}^2)^{-1}`
for a Gamma birth-size law with shape and rate `\sigma_{s_b}^{-2}` (`0 < \sigma_{s_b} < 1`). -/
theorem integral_inv_gammaMeasure_narrowGamma {σ_sb : ℝ} (h0 : 0 < σ_sb) (h1 : σ_sb < 1) :
    ∫ x, x⁻¹ ∂gammaMeasure (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) = (1 - σ_sb ^ 2)⁻¹ := by
  have ha : (1 : ℝ) < σ_sb⁻¹ ^ 2 := by have := (one_lt_inv₀ h0).mpr h1; nlinarith
  have h_inv1 := TauCeti.Probability.integral_inv_pow_gammaMeasure (r := σ_sb⁻¹ ^ 2)
    (a := σ_sb⁻¹ ^ 2) (by positivity) 1 (by exact_mod_cast ha)
  have hGamma : Real.Gamma (σ_sb⁻¹ ^ 2) = (σ_sb⁻¹ ^ 2 - 1) * Real.Gamma (σ_sb⁻¹ ^ 2 - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one (by linarith : σ_sb⁻¹ ^ 2 - 1 ≠ 0)
  have hGamma_ne : Real.Gamma (σ_sb⁻¹ ^ 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hσ_ne : σ_sb ≠ 0 := h0.ne'; have h1m : 1 - σ_sb ^ 2 ≠ 0 := by nlinarith
  simp only [pow_one, Nat.cast_one] at h_inv1; rw [h_inv1, hGamma]; field_simp
  exact div_self (Real.Gamma_pos_of_pos (div_pos (by nlinarith) (sq_pos_of_pos h0))).ne'

/-- Density-integral form `\int_0^\infty f_b^{\mathrm{lin}}(u)/u\,du = (1 - \sigma_{s_b}^2)^{-1}`
for the narrow Gamma birth-size distribution (`0 < \sigma_{s_b} < 1`). -/
theorem integral_inv_gammaPDFReal_narrowGamma_Ioi {σ_sb : ℝ} (h0 : 0 < σ_sb) (h1 : σ_sb < 1) :
    IntegrableOn (fun u ↦ gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u / u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), gammaPDFReal (σ_sb⁻¹ ^ 2) (σ_sb⁻¹ ^ 2) u / u = (1 - σ_sb ^ 2)⁻¹ := by
  have hp : 0 < σ_sb⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr h0)
  have ha : (1 : ℝ) < σ_sb⁻¹ ^ 2 := by have := (one_lt_inv₀ h0).mpr h1; nlinarith
  have h := gammaMeasure_narrowGamma_to_Ioi h0 (by
    simpa using (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hp hp 1).mpr
      (by exact_mod_cast ha))
  rw [integral_inv_gammaMeasure_narrowGamma h0 h1] at h
  refine ⟨h.1.congr (ae_of_all _ fun u ↦ by simp [div_eq_mul_inv, mul_comm]), ?_⟩
  rw [← h.2]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp [div_eq_mul_inv, mul_comm]

private lemma narrowGamma_det_moments {σ_sb : ℝ} (h0 : 0 < σ_sb) (h1 : σ_sb < 1) :
    let n₀ := detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹)
    IntegrableOn n₀ (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), n₀ s = 1 ∧
      IntegrableOn (fun s ↦ s * n₀ s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s * n₀ s = 2 * Real.log 2 * (1 - σ_sb ^ 2) ∧
      IntegrableOn (fun s ↦ s ^ 2 * n₀ s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ 2 * n₀ s = 2 * (1 - σ_sb ^ 2) := by
  have hinv_ne : (1 - σ_sb ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by nlinarith)
  have hF (s : ℝ) (_ : 0 < s) := narrowGammaBirthCDF_eq_integral h0 ‹0 < s›.le
  obtain ⟨hint_f, hnorm_f⟩ := integral_gammaPDFReal_narrowGamma_Ioi h0
  obtain ⟨hint_m, hmean_f⟩ := integral_mul_gammaPDFReal_narrowGamma_Ioi h0
  obtain ⟨hint_inv, hmom_inv⟩ := integral_inv_gammaPDFReal_narrowGamma_Ioi h0 h1
  obtain ⟨h0i, h0v⟩ := integral_detGeneralSizeDensity_Ioi hinv_ne hF hint_f hint_inv hmom_inv
  obtain ⟨h1i, h1v⟩ := integral_mul_detGeneralSizeDensity_Ioi (1 - σ_sb ^ 2)⁻¹ hF hint_f hnorm_f
  obtain ⟨h2i, h2v⟩ := integral_sq_detGeneralSizeDensity_Ioi (1 - σ_sb ^ 2)⁻¹ hF hint_f hint_m
    hmean_f
  rw [div_inv_eq_mul] at h1v h2v; rw [mul_one] at h2v; exact ⟨h0i, h0v, h1i, h1v, h2i, h2v⟩

/-- Exact population mean cell size for the narrow Gamma birth-size distribution
(`0 < \sigma_{s_b} < 1`, `\sigma \ne 0`). -/
theorem popSizeMean_narrowGamma {σ σ_sb : ℝ} (hσ : σ ≠ 0) (h0 : 0 < σ_sb) (h1 : σ_sb < 1) :
    popSizeMean σ (detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹)) =
      2 * Real.log 2 * (1 - σ_sb ^ 2) - σ ^ 2 +
        σ ^ 2 * absorbedMassZero σ
          (detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹)) := by
  obtain ⟨h0i, h0v, h1i, h1v, -, -⟩ := narrowGamma_det_moments h0 h1
  rw [popSizeMean_eq hσ h0i h1i, h0v, h1v, mul_one]

/-- Exact population cell-size variance for the narrow Gamma birth-size distribution
(`0 < \sigma_{s_b} < 1`, `\sigma \ne 0`). -/
theorem popSizeVar_narrowGamma {σ σ_sb : ℝ} (hσ : σ ≠ 0) (h0 : 0 < σ_sb) (h1 : σ_sb < 1) :
    popSizeVar σ (detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹)) =
      2 - 4 * (Real.log 2) ^ 2 + (8 * (Real.log 2) ^ 2 - 2) * σ_sb ^ 2 -
        4 * (Real.log 2) ^ 2 * σ_sb ^ 4 + σ ^ 4 -
        σ ^ 2 * (4 * Real.log 2 * (1 - σ_sb ^ 2) + σ ^ 2 * absorbedMassZero σ
          (detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹))) *
          absorbedMassZero σ
            (detGeneralSizeDensity (narrowGammaBirthCDF σ_sb) ((1 - σ_sb ^ 2)⁻¹)) := by
  obtain ⟨h0i, h0v, h1i, h1v, h2i, h2v⟩ := narrowGamma_det_moments h0 h1
  rw [popSizeVar_eq hσ h0i h1i h2i h0v, h1v, h2v]; ring

/-- Algebraic mean and variance formulas for the narrow Gamma birth-size distribution upon
substituting `\langle 1/s_b \rangle_{\mathrm{lin}} = (1 - \sigma_{s_b}^2)^{-1}`. -/
theorem narrowGamma_det_mean_var (σ σ_sb : ℝ) :
    2 * Real.log 2 / (1 - σ_sb ^ 2)⁻¹ - σ ^ 2 = 2 * Real.log 2 * (1 - σ_sb ^ 2) - σ ^ 2 ∧
    2 / (1 - σ_sb ^ 2)⁻¹ - 4 * (Real.log 2) ^ 2 / ((1 - σ_sb ^ 2)⁻¹) ^ 2 + σ ^ 4 =
      2 - 4 * (Real.log 2) ^ 2 + (8 * (Real.log 2) ^ 2 - 2) * σ_sb ^ 2 -
        4 * (Real.log 2) ^ 2 * σ_sb ^ 4 + σ ^ 4 :=
  ⟨by rw [div_inv_eq_mul], by simp only [div_inv_eq_mul, inv_pow]; ring⟩

/-! ### Dimensional Scaling by Mean Birth Size -/

/-- Dimensionally rescaled cell-size density `\bar{s}_b^{-1} n(s / \bar{s}_b)` in units of
mean birth size `\bar{s}_b`. -/
noncomputable def dimSizeDensity (sbar_b : ℝ) (n : ℝ → ℝ) (s : ℝ) : ℝ :=
  sbar_b⁻¹ * n (s / sbar_b)
@[simp] lemma dimSizeDensity_apply (sbar_b : ℝ) (n : ℝ → ℝ) (s : ℝ) :
    dimSizeDensity sbar_b n s = sbar_b⁻¹ * n (s / sbar_b) := by unfold dimSizeDensity; rfl
lemma dimSizeDensity_def : dimSizeDensity = fun sbar_b n s ↦ sbar_b⁻¹ * n (s / sbar_b) := by
  unfold dimSizeDensity; rfl

/-- Dimensional mean cell size `\int_0^\infty s \, \bar{s}_b^{-1} n(s/\bar{s}_b)\,ds`. -/
noncomputable def dimMeanSize (sbar_b σ : ℝ) (n₀ : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s * dimSizeDensity sbar_b (expMovingAvg σ n₀) s
@[simp] lemma dimMeanSize_apply (sbar_b σ : ℝ) (n₀ : ℝ → ℝ) : dimMeanSize sbar_b σ n₀ =
    ∫ s in Ioi (0 : ℝ), s * dimSizeDensity sbar_b (expMovingAvg σ n₀) s := by
  unfold dimMeanSize; rfl
lemma dimMeanSize_def : dimMeanSize = fun sbar_b σ n₀ ↦
    ∫ s in Ioi (0 : ℝ), s * dimSizeDensity sbar_b (expMovingAvg σ n₀) s := by
  unfold dimMeanSize; rfl

/-- Dimensional population cell-size variance for `dimSizeDensity sbar_b (expMovingAvg σ n₀)`. -/
noncomputable def dimVarSize (sbar_b σ : ℝ) (n₀ : ℝ → ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), s ^ 2 * dimSizeDensity sbar_b (expMovingAvg σ n₀) s) -
    (dimMeanSize sbar_b σ n₀) ^ 2
@[simp] lemma dimVarSize_apply (sbar_b σ : ℝ) (n₀ : ℝ → ℝ) : dimVarSize sbar_b σ n₀ =
    (∫ s in Ioi (0 : ℝ), s ^ 2 * dimSizeDensity sbar_b (expMovingAvg σ n₀) s) -
      (dimMeanSize sbar_b σ n₀) ^ 2 := by unfold dimVarSize; rfl
lemma dimVarSize_def : dimVarSize = fun sbar_b σ n₀ ↦
    (∫ s in Ioi (0 : ℝ), s ^ 2 * dimSizeDensity sbar_b (expMovingAvg σ n₀) s) -
      (dimMeanSize sbar_b σ n₀) ^ 2 := by unfold dimVarSize; rfl

private lemma integral_pow_dimSizeDensity_Ioi (k : ℕ) {sbar_b : ℝ} (hsbar : 0 < sbar_b)
    (n : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), s ^ k * dimSizeDensity sbar_b n s =
      sbar_b ^ k * ∫ u in Ioi (0 : ℝ), u ^ k * n u := by
  have hcomp :=
    MeasureTheory.integral_comp_mul_right_Ioi (fun u ↦ u ^ k * n u) 0 (inv_pos.mpr hsbar)
  rw [zero_mul, inv_inv, smul_eq_mul] at hcomp
  have heq : ∫ s in Ioi (0 : ℝ), s ^ k * dimSizeDensity sbar_b n s =
      (sbar_b ^ k * sbar_b⁻¹) * ∫ s in Ioi (0 : ℝ), (s * sbar_b⁻¹) ^ k * n (s * sbar_b⁻¹) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [dimSizeDensity_apply, div_eq_mul_inv, mul_pow, inv_pow]; field_simp [hsbar.ne']
  rw [heq, hcomp]; field_simp [hsbar.ne']

/-- Total-integral invariance `\int_0^\infty` under dimensional rescaling by `sbar_b > 0`. -/
theorem integral_dimSizeDensity_Ioi {sbar_b : ℝ} (hsbar : 0 < sbar_b) (n : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), dimSizeDensity sbar_b n s = ∫ u in Ioi (0 : ℝ), n u := by
  simpa using integral_pow_dimSizeDensity_Ioi 0 hsbar n

/-- Scaling of the first moment `\int_0^\infty s \, \bar{s}_b^{-1} n(s/\bar{s}_b)\,ds =
\bar{s}_b \int_0^\infty u \, n(u)\,du` for `sbar_b > 0`. -/
theorem integral_mul_dimSizeDensity_Ioi {sbar_b : ℝ} (hsbar : 0 < sbar_b) (n : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), s * dimSizeDensity sbar_b n s = sbar_b * ∫ u in Ioi (0 : ℝ), u * n u := by
  simpa using integral_pow_dimSizeDensity_Ioi 1 hsbar n

/-- Scaling of the second moment `\int_0^\infty s^2 \, \bar{s}_b^{-1} n(s/\bar{s}_b)\,ds =
\bar{s}_b^2 \int_0^\infty u^2 \, n(u)\,du` for `sbar_b > 0`. -/
theorem integral_sq_dimSizeDensity_Ioi {sbar_b : ℝ} (hsbar : 0 < sbar_b) (n : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * dimSizeDensity sbar_b n s =
      sbar_b ^ 2 * ∫ u in Ioi (0 : ℝ), u ^ 2 * n u :=
  integral_pow_dimSizeDensity_Ioi 2 hsbar n

/-- Quadratic scaling of variance under dimensional rescaling by `sbar_b > 0`. -/
theorem var_dimSizeDensity {sbar_b : ℝ} (hsbar : 0 < sbar_b) (n : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), s ^ 2 * dimSizeDensity sbar_b n s) -
        (∫ s in Ioi (0 : ℝ), s * dimSizeDensity sbar_b n s) ^ 2 =
      sbar_b ^ 2 * ((∫ u in Ioi (0 : ℝ), u ^ 2 * n u) - (∫ u in Ioi (0 : ℝ), u * n u) ^ 2) := by
  rw [integral_sq_dimSizeDensity_Ioi hsbar, integral_mul_dimSizeDensity_Ioi hsbar]; ring

/-- Dimensional mean `dimMeanSize sbar_b σ n₀ = sbar_b * popSizeMean σ n₀` for `sbar_b > 0`. -/
theorem dimMeanSize_eq_mul_popSizeMean {sbar_b : ℝ} (hsbar : 0 < sbar_b) (σ : ℝ) (n₀ : ℝ → ℝ) :
    dimMeanSize sbar_b σ n₀ = sbar_b * popSizeMean σ n₀ := by
  rw [dimMeanSize_apply, popSizeMean_apply, integral_mul_dimSizeDensity_Ioi hsbar]

/-- Variance scaling `dimVarSize sbar_b σ n₀ = sbar_b ^ 2 * popSizeVar σ n₀` (`sbar_b > 0`). -/
theorem dimVarSize_eq_sq_mul_popSizeVar {sbar_b : ℝ} (hsbar : 0 < sbar_b) (σ : ℝ) (n₀ : ℝ → ℝ) :
    dimVarSize sbar_b σ n₀ = sbar_b ^ 2 * popSizeVar σ n₀ := by
  rw [dimVarSize_apply, popSizeVar_apply, dimMeanSize_eq_mul_popSizeMean hsbar,
    integral_sq_dimSizeDensity_Ioi hsbar]; ring

/-- Scaling covariance of `detGeneralSizeDensity` under `F_b^{\mathrm{dim}}(s) = F_b(s/\bar{s}_b)`
and `dimInvMean = \bar{s}_b^{-1} \mathrm{invMean}`. -/
theorem dimDetSizeDensity_eq {sbar_b invMean : ℝ} (hsbar : sbar_b ≠ 0) (F_b : ℝ → ℝ) (s : ℝ) :
    detGeneralSizeDensity (fun x ↦ F_b (x / sbar_b)) (sbar_b⁻¹ * invMean) s =
      dimSizeDensity sbar_b (detGeneralSizeDensity F_b invMean) s := by
  simp only [detGeneralSizeDensity_apply, dimSizeDensity_apply]
  rw [show s / 2 / sbar_b = (s / sbar_b) / 2 by ring]; field_simp [hsbar]

/-- Dimensionless ratio `\mathrm{dimMeanSize}/\bar{s}_b` asymptotic expansion in terms of the
dimensional inverse mean birth size `dimInvMean = \bar{s}_b^{-1} \mathrm{invMean}`. -/
theorem dimMeanSize_detGeneralSizeDensity_isBigO {F_b fLinBirth : ℝ → ℝ}
    {sbar_b invMean dimInvMean s_min : ℝ} (hsbar : 0 < sbar_b) (hinv_pos : 0 < invMean)
    (hdim : dimInvMean = sbar_b⁻¹ * invMean)
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fLinBirth u)
    (hvanish_f : ∀ u ∈ Ioc (0 : ℝ) s_min, fLinBirth u = 0)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ fLinBirth u / u) (Ioi 0))
    (hnorm_f : ∫ u in Ioi (0 : ℝ), fLinBirth u = 1)
    (hmom_inv : ∫ u in Ioi (0 : ℝ), fLinBirth u / u = invMean) :
    (fun σ ↦ dimMeanSize sbar_b σ (detGeneralSizeDensity F_b invMean) / sbar_b -
        (2 * Real.log 2 / (sbar_b * dimInvMean) - σ ^ 2)) =O[𝓝[>] 0]
      fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  rw [show sbar_b * dimInvMean = invMean by rw [hdim]; field_simp [hsbar.ne']]
  simpa only [dimMeanSize_eq_mul_popSizeMean hsbar, mul_div_cancel_left₀ _ hsbar.ne'] using
    popSizeMean_detGeneralSizeDensity_isBigO hinv_pos hF hf_nn hvanish_f hint_f hint_inv
      hnorm_f hmom_inv

/-- Dimensionless ratio `\mathrm{dimVarSize}/\bar{s}_b^2` asymptotic expansion in `dimInvMean`
when the nondimensionalized birth-size distribution has mean `1`. -/
theorem dimVarSize_detGeneralSizeDensity_isBigO {F_b fLinBirth : ℝ → ℝ}
    {sbar_b invMean dimInvMean s_min : ℝ} (hsbar : 0 < sbar_b) (hinv_pos : 0 < invMean)
    (hdim : dimInvMean = sbar_b⁻¹ * invMean)
    (hF : ∀ s : ℝ, 0 < s → F_b s = ∫ u in Ioc 0 s, fLinBirth u)
    (hf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ fLinBirth u)
    (hvanish_f : ∀ u ∈ Ioc (0 : ℝ) s_min, fLinBirth u = 0)
    (hint_f : IntegrableOn fLinBirth (Ioi 0))
    (hint_inv : IntegrableOn (fun u ↦ fLinBirth u / u) (Ioi 0))
    (hint_mean : IntegrableOn (fun u ↦ u * fLinBirth u) (Ioi 0))
    (hnorm_f : ∫ u in Ioi (0 : ℝ), fLinBirth u = 1)
    (hmean_f : ∫ u in Ioi (0 : ℝ), u * fLinBirth u = 1)
    (hmom_inv : ∫ u in Ioi (0 : ℝ), fLinBirth u / u = invMean) :
    (fun σ ↦ dimVarSize sbar_b σ (detGeneralSizeDensity F_b invMean) / sbar_b ^ 2 -
        ((2 / (sbar_b * dimInvMean) -
          4 * (Real.log 2) ^ 2 / (sbar_b ^ 2 * dimInvMean ^ 2)) + σ ^ 4)) =O[𝓝[>] 0]
      fun σ ↦ Real.exp (-s_min / σ ^ 2) := by
  have hinv_eq : sbar_b * dimInvMean = invMean := by rw [hdim]; field_simp [hsbar.ne']
  simpa only [dimVarSize_eq_sq_mul_popSizeVar hsbar, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hsbar.ne'), hinv_eq, show sbar_b ^ 2 * dimInvMean ^ 2 = invMean ^ 2 by
      rw [← hinv_eq]; ring, show (2 : ℝ) * 1 / invMean = 2 / invMean by ring,
      show (2 * Real.log 2 / invMean) ^ 2 = 4 * (Real.log 2) ^ 2 / invMean ^ 2 by ring] using
    popSizeVar_detGeneralSizeDensity_isBigO hinv_pos hF hf_nn hvanish_f hint_f hint_inv
      hint_mean hnorm_f hmean_f hmom_inv

end

end Papers.arxiv_2512_05190
