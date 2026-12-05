module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2508_12103.Defs
public import Papers.arxiv_2508_12103.RelatedClasses
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2508_12103.Closure
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Examples of Sub-Poisson Distributions: Bernoulli, Binomial, and Rademacher

This module formalizes Examples 7.1–7.4 of Section 7 of the source paper, computing exact optimal
sub-Poisson and sub-Gaussian variance proxies for Bernoulli, binomial, Rademacher, and scaled
Rademacher distributions, together with the Buldygin–Moskvichova exact formula for the Bernoulli
sub-Gaussian variance proxy and its sparse asymptotic behavior as `p → 0⁺`.

## Main declarations

- `Papers.arxiv_2508_12103.bernoulli_ae_mem_Icc_zero_one`,
  `Papers.arxiv_2508_12103.bernoulli_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.bernoulli_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.bernoulli_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.bernoulli_isSubPoisson`: exact sub-Poisson variance proxies
  `p * (1 - p)` for `Ber(1, 0, p)` random variables.
- `Papers.arxiv_2508_12103.bernoulli_isTwoSidedSubGaussian`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_half`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_of_ne_half`: Buldygin–Moskvichova
  exact optimal sub-Gaussian variance proxy for Bernoulli random variables.
- `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_sparse_ratio_tendsto`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_sparse_counterexample`,
  `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_sparse_witness`: sparse
  asymptotic ratio limit `1 / 2` as `p → 0⁺`, direct refutation of limit `1`, and concrete
  numerical bound at `p = exp (-10)`.
- `Papers.arxiv_2508_12103.binomial_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.binomial_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.binomial_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.binomial_isSubPoisson`: exact sub-Poisson variance proxies
  `p * (1 - p) * n` for `Bin(ℝ, n, p)` random variables.
- `Papers.arxiv_2508_12103.rademacher_optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.rademacher_optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.rademacher_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.rademacher_isSubPoisson`,
  `Papers.arxiv_2508_12103.rademacher_optSubGaussianVarProxy`: exact sub-Poisson and
  sub-Gaussian variance proxies equal to `1` for Rademacher random variables.
- `Papers.arxiv_2508_12103.scaledRademacher_optSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.scaledRademacher_optSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.scaledRademacher_isSubPoisson`: exact sub-Gaussian and sub-Poisson
  variance proxies `a ^ 2` for scaled Rademacher random variables `a * X`.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 7:
    - `\label{exa:Bernoulli}`: `bernoulli_ae_mem_Icc_zero_one`,
      `bernoulli_optUpperSubPoissonVarProxy`, `bernoulli_optLowerSubPoissonVarProxy`,
      `bernoulli_optSubPoissonVarProxy`, `bernoulli_isSubPoisson`,
      `bernoulli_isTwoSidedSubGaussian`, `bernoulli_optSubGaussianVarProxy_half`,
      `bernoulli_optSubGaussianVarProxy_of_ne_half`,
      `bernoulli_optSubGaussianVarProxy_sparse_ratio_tendsto`,
      `bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto`,
      `bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one`,
      `bernoulli_optSubGaussianVarProxy_sparse_counterexample`,
      `bernoulli_optSubGaussianVarProxy_sparse_witness`.
    - `\label{exa:Binomial}`: `binomial_optUpperSubPoissonVarProxy`,
      `binomial_optLowerSubPoissonVarProxy`, `binomial_optSubPoissonVarProxy`,
      `binomial_isSubPoisson`.
    - `\label{exa:Rademacher}`: `rademacher_optUpperSubPoissonVarProxy`,
      `rademacher_optLowerSubPoissonVarProxy`, `rademacher_optSubPoissonVarProxy`,
      `rademacher_isSubPoisson`, `rademacher_optSubGaussianVarProxy`.
    - Scaled Rademacher distribution (Section 7, lines 1010–1019):
      `scaledRademacher_optSubGaussianVarProxy`, `scaledRademacher_optSubPoissonVarProxy`,
      `scaledRademacher_isSubPoisson`.

## Formalization Notes

- `Manuscript-Revision1-arxiv-journal-reference.tex`
  (`arXiv:2508.12103`, Revision 1, lines 984–987): after quoting the
  exact Buldygin–Moskvichova variance proxy
  $\sigma_{\mathrm{SG}}^2(X) = \frac{1/2 - p}{\log(1/p) + \log(1-p)}$ for
  $p \in (0, 1) \setminus \{1/2\}$, the text states
  $\sigma_{\mathrm{SG}}^2(X) \sim \frac{1}{\log(1/p)}$ in sparse regimes $p \to 0$, omitting the
  leading factor $1/2$. The true asymptotic equivalence is
  $\sigma_{\mathrm{SG}}^2(X) \sim \frac{1}{2 \log(1/p)}$ as $p \to 0^+$, proved on the canonical
  Bernoulli family in `bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto` (with the
  direct refutation of limit $1$ in `bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one`),
  alongside the concrete numerical bound at $p = e^{-10}$ in
  `bernoulli_optSubGaussianVarProxy_sparse_counterexample` and
  `bernoulli_optSubGaussianVarProxy_sparse_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_12103

/-! ### Example 7.1: Bernoulli distribution -/

section Bernoulli

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued Bernoulli random variable takes values in `[0, 1]` almost surely. -/
theorem bernoulli_ae_mem_Icc_zero_one {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine (hX.ae_iff measurableSet_Icc.mem).mpr ?_
  rw [ae_iff]
  have hmem : ∀ x : ℝ, (¬ x ∈ Set.Icc (0 : ℝ) 1) ↔ x ∈ (Set.Icc (0 : ℝ) 1)ᶜ := fun _ ↦ Iff.rfl
  simp_rw [hmem]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
    (by simp) (by simp)

private lemma bernoulli_integrable {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) : Integrable X P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact Integrable.of_mem_Icc 0 1 hX.aemeasurable (bernoulli_ae_mem_Icc_zero_one hX)

private lemma bernoulli_centered_abs_le_one {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∀ᵐ ω ∂P, |X ω - P[X]| ≤ 1 := by
  have hmean : P[X] = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  filter_upwards [bernoulli_ae_mem_Icc_zero_one hX] with ω hω
  rw [hmean, abs_le]
  exact ⟨by linarith [hω.1, p.2.2], by linarith [hω.2, p.2.1]⟩

private lemma bernoulli_centered_integral_sq {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    ∫ ω, (X ω - P[X]) ^ 2 ∂P = (p : ℝ) * (1 - p) := by
  rw [← ProbabilityTheory.variance_eq_integral hX.aemeasurable]
  exact TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hX

/-- The optimal upper sub-Poisson variance proxy of a `Ber(1, 0, p)` random variable is
`p * (1 - p)`. -/
theorem bernoulli_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    optUpperSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p)) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := bernoulli_integrable hX
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  have hY_int : Integrable Y P := hX_int.sub (integrable_const _)
  have hY_mean : P[Y] = 0 := by
    dsimp only [Y]
    rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hadd : optUpperSubPoissonVarProxy Y P = optUpperSubPoissonVarProxy X P := by
    simpa only [Y, sub_eq_add_neg] using optUpperSubPoissonVarProxy_add_const hX_int (-P[X])
  rw [← hadd, optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hY_int.aemeasurable
    hY_mean (bernoulli_centered_abs_le_one hX), bernoulli_centered_integral_sq hX]

/-- The optimal lower sub-Poisson variance proxy of a `Ber(1, 0, p)` random variable is
`p * (1 - p)`. -/
theorem bernoulli_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    optLowerSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p)) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := bernoulli_integrable hX
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  have hY_int : Integrable Y P := hX_int.sub (integrable_const _)
  have hY_mean : P[Y] = 0 := by
    dsimp only [Y]
    rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hadd : optLowerSubPoissonVarProxy Y P = optLowerSubPoissonVarProxy X P := by
    simpa only [Y, sub_eq_add_neg] using optLowerSubPoissonVarProxy_add_const hX_int (-P[X])
  rw [← hadd, optLowerSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hY_int.aemeasurable
    hY_mean (bernoulli_centered_abs_le_one hX), bernoulli_centered_integral_sq hX]

/-- The optimal two-sided sub-Poisson variance proxy of a `Ber(1, 0, p)` random variable is
`p * (1 - p)`. -/
theorem bernoulli_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    optSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p)) := by
  rw [optSubPoissonVarProxy_eq_sup, bernoulli_optUpperSubPoissonVarProxy hX,
    bernoulli_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every `Ber(1, 0, p)` random variable is sub-Poisson. -/
theorem bernoulli_isSubPoisson {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    IsSubPoisson X P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact isSubPoisson_of_ae_mem_Icc_zero_one hX.aemeasurable (bernoulli_ae_mem_Icc_zero_one hX)

/-- Every `Ber(1, 0, p)` random variable is two-sided sub-Gaussian. -/
theorem bernoulli_isTwoSidedSubGaussian {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    IsTwoSidedSubGaussian X P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ⟨_, hasTwoSidedSubGaussianMGF_of_ae_mem_Icc hX.aemeasurable
    (bernoulli_ae_mem_Icc_zero_one hX)⟩

/-- At `p = 1 / 2`, the optimal sub-Gaussian variance proxy of a `Ber(1, 0, p)` random variable is
`1 / 4`. -/
theorem bernoulli_optSubGaussianVarProxy_half {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (hp : (p : ℝ) = 1 / 2) :
    optSubGaussianVarProxy X P = ENNReal.ofReal (1 / 4) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · have hle := optSubGaussianVarProxy_le_of_ae_mem_Icc hX.aemeasurable
      (bernoulli_ae_mem_Icc_zero_one hX)
    simpa [sub_zero, one_pow] using hle
  · have hsp := bernoulli_optSubPoissonVarProxy hX
    rw [hp] at hsp
    have heq : ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 1 / 2)) = ENNReal.ofReal (1 / 4) := by
      congr 1
      norm_num
    rw [← heq, ← hsp]
    exact optSubPoissonVarProxy_le_optSubGaussianVarProxy X P

private lemma log_lt_sub_inv_div_two {t : ℝ} (ht : 1 < t) :
    Real.log t < (t - t⁻¹) / 2 := by
  let h : ℝ → ℝ := fun x ↦ (x - x⁻¹) / 2 - Real.log x
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt h ((1 - x⁻¹) ^ 2 / 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - y⁻¹) / 2) ((1 - -(x ^ 2)⁻¹) / 2) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_inv hx.ne')).div_const 2
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    convert h1.sub h2 using 1
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc 1 t) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    exact (hderiv x hx0).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Set.Ioo 1 t) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    exact (hderiv x hx0).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope h ht hcont hdiff
  have hξ0 : 0 < ξ := zero_lt_one.trans hξ.1
  have hξ_der : deriv h ξ = (1 - ξ⁻¹) ^ 2 / 2 := (hderiv ξ hξ0).deriv
  have hξ_inv_lt : ξ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hξ.1
  have hpos_der : 0 < (1 - ξ⁻¹) ^ 2 / 2 := by
    have hsub : 0 < 1 - ξ⁻¹ := sub_pos.mpr hξ_inv_lt
    positivity
  have h1 : h 1 = 0 := by simp [h]
  rw [hξ_der, h1, sub_zero, eq_div_iff (sub_pos.mpr ht).ne'] at hslope
  have hpos_ht : 0 < h t := by
    rw [← hslope]
    exact mul_pos hpos_der (sub_pos.mpr ht)
  dsimp only [h] at hpos_ht
  linarith

private lemma quad_ratio_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ u / (1 + u) ^ 2) (Set.Ici 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hu1_pos : 0 < 1 + u₁ := by linarith [show (1 : ℝ) ≤ u₁ from hu₁]
  have hu2_pos : 0 < 1 + u₂ := by linarith [show (1 : ℝ) ≤ u₂ from hu₂]
  rw [div_le_div_iff₀ (sq_pos_of_pos hu2_pos) (sq_pos_of_pos hu1_pos)]
  have hfac : u₁ * (1 + u₂) ^ 2 - u₂ * (1 + u₁) ^ 2 = (u₂ - u₁) * (u₁ * u₂ - 1) := by ring
  have hprod : 1 ≤ u₁ * u₂ := one_le_mul_of_one_le_of_one_le hu₁ hu₂
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hprod)]

private lemma quad_ratio_monotoneOn :
    MonotoneOn (fun u : ℝ ↦ u / (1 + u) ^ 2) (Set.Ioc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hu1_pos : 0 < 1 + u₁ := by linarith [hu₁.1]
  have hu2_pos : 0 < 1 + u₂ := by linarith [hu₂.1]
  rw [div_le_div_iff₀ (sq_pos_of_pos hu1_pos) (sq_pos_of_pos hu2_pos)]
  have hfac : u₂ * (1 + u₁) ^ 2 - u₁ * (1 + u₂) ^ 2 = (u₂ - u₁) * (1 - u₁ * u₂) := by ring
  have hprod : u₁ * u₂ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu₂.2 hu₁.1.le).trans (by linarith [hu₁.2])
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hprod)]

private lemma bernoulli_centered_integrable_exp_mul {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : ∀ᵐ ω ∂P, X ω - P[X] ∈ Set.Icc (-P[X]) (1 - P[X]) := by
    filter_upwards [bernoulli_ae_mem_Icc_zero_one hX] with ω hω
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  exact integrable_exp_mul_of_mem_Icc (hX.aemeasurable.sub_const _) hmem

private lemma bernoulli_centered_mgf {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (lam : ℝ) :
    mgf (fun ω ↦ X ω - P[X]) P lam =
      Real.exp (-lam * (p : ℝ)) * (1 - (p : ℝ) + (p : ℝ) * Real.exp lam) := by
  have hmean : P[X] = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  have h_sub : mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp (-lam * (p : ℝ)) * mgf X P lam := by
    rw [mgf, mgf, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hmean, ← Real.exp_add]
    congr 1
    ring
  have h_mgf_X : mgf X P lam = 1 - (p : ℝ) + (p : ℝ) * Real.exp lam := by
    have hcomp : mgf X P lam = mgf id Ber((1 : ℝ), 0, p) lam := by
      rw [mgf, mgf, ← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
      rfl
    rw [hcomp, TauCeti.Probability.mgf_id_bernoulliMeasure]
  rw [h_sub, h_mgf_X]

private lemma bernoulli_optSubGaussianVarProxy_of_lt_half {X : Ω → ℝ} {P : Measure Ω}
    {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P)
    (hp0 : 0 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / 2) :
    optSubGaussianVarProxy X P =
      ENNReal.ofReal ((1 / 2 - (p : ℝ)) / (Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ)))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hp1 : (p : ℝ) < 1 := by linarith
  have hu0_gt : 1 < (1 - (p : ℝ)) / (p : ℝ) := (one_lt_div hp0).mpr (by linarith)
  set m : ℝ := Real.log ((1 - (p : ℝ)) / (p : ℝ))
  have hm_pos : 0 < m := Real.log_pos hu0_gt
  have hm_eq : Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ)) = m := by
    rw [← Real.log_mul (one_div_ne_zero hp0.ne') (sub_ne_zero.mpr hp1.ne'), one_div_mul_eq_div]
  have hexp_m : Real.exp m = (1 - (p : ℝ)) / (p : ℝ) :=
    Real.exp_log (div_pos (sub_pos.mpr hp1) hp0)
  have hexp_2m : Real.exp (2 * m) = ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 := by
    rw [two_mul, Real.exp_add, hexp_m, sq]
  set c : ℝ := (1 / 2 - (p : ℝ)) / (Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ)))
  have hc_eq : c = (1 / 2 - (p : ℝ)) / m := by
    dsimp only [c]
    rw [hm_eq]
  have hc_pos : 0 < c := by
    rw [hc_eq]
    exact div_pos (by linarith) hm_pos
  have hX_int : Integrable X P := bernoulli_integrable hX
  have h_lower : ENNReal.ofReal c ≤ optSubGaussianVarProxy X P := by
    have hlam_ne : (2 * m : ℝ) ≠ 0 := by positivity
    have hle_sup : eRatioSubGaussian X P (2 * m) ≤ optSubGaussianVarProxy X P := by
      rw [optSubGaussianVarProxy_def]
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubGaussian X P μ.1)
        ⟨2 * m, hlam_ne⟩
    have hmgf_2m : mgf (fun ω ↦ X ω - P[X]) P (2 * m) =
        Real.exp (m - 2 * m * (p : ℝ)) := by
      rw [bernoulli_centered_mgf hX (2 * m), hexp_2m]
      have hlin : 1 - (p : ℝ) + (p : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 =
          (1 - (p : ℝ)) / (p : ℝ) := by
        field_simp [hp0.ne']
        ring
      rw [hlin, ← hexp_m, ← Real.exp_add]
      congr 1
      ring
    have hr_eq : eRatioSubGaussian X P (2 * m) = ENNReal.ofReal c := by
      have hint_2m := bernoulli_centered_integrable_exp_mul hX (2 * m)
      rw [eRatioSubGaussian_def, eMgf_eq_ofReal_mgf hint_2m, ite_eq_right ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal mgf_nonneg, hmgf_2m, Real.log_exp]
      congr 1
      rw [hc_eq]
      field_simp [hm_pos.ne']
    exact hr_eq ▸ hle_sup
  have h_upper : optSubGaussianVarProxy X P ≤ ENNReal.ofReal c := by
    let v : ℝ≥0 := ⟨c, hc_pos.le⟩
    have hv_coe : (v : ℝ≥0∞) = ENNReal.ofReal c := ENNReal.ofReal_coe_nnreal.symm
    rw [← hv_coe, optSubGaussianVarProxy_le_coe_iff hX_int v,
      hasTwoSidedSubGaussianMGF_iff_forall]
    refine ⟨hX_int, bernoulli_centered_integrable_exp_mul hX, fun lam ↦ ?_⟩
    let f : ℝ → ℝ := fun t ↦ 1 - (p : ℝ) + (p : ℝ) * Real.exp t
    have hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦
      add_pos (sub_pos.mpr hp1) (mul_pos hp0 (Real.exp_pos t))
    let g : ℝ → ℝ := fun t ↦ Real.log (f t) - (p : ℝ) * t - c * t ^ 2 / 2
    let u : ℝ → ℝ := fun t ↦ Real.exp (m - t)
    let g' : ℝ → ℝ := fun t ↦ (1 + u t)⁻¹ - (p : ℝ) - c * t
    let g'' : ℝ → ℝ := fun t ↦ u t / (1 + u t) ^ 2 - c
    have hf_div_u : ∀ t : ℝ, (p : ℝ) * Real.exp t / f t = (1 + u t)⁻¹ := by
      intro t
      have hu1 : 0 < 1 + u t := by positivity
      have heq : (p : ℝ) * Real.exp t * (1 + u t) = f t := by
        dsimp only [u, f]
        have hexp_mul : Real.exp t * Real.exp (m - t) = Real.exp m := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (p : ℝ) * Real.exp t * (1 + Real.exp (m - t))
            = (p : ℝ) * Real.exp t + (p : ℝ) * (Real.exp t * Real.exp (m - t)) := by ring
          _ = (p : ℝ) * Real.exp t + (p : ℝ) * Real.exp m := by rw [hexp_mul]
          _ = (p : ℝ) * Real.exp t + (p : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) := by rw [hexp_m]
          _ = 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
              field_simp [hp0.ne']
              ring
      rw [← heq]
      field_simp [hp0.ne', (Real.exp_pos t).ne', hu1.ne']
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hf_der : HasDerivAt f ((p : ℝ) * Real.exp t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (p : ℝ) * Real.exp s) ((p : ℝ) * Real.exp t) t :=
          (Real.hasDerivAt_exp t).const_mul (p : ℝ)
        convert (hasDerivAt_const t (1 - (p : ℝ))).add h1 using 1
        ring
      have hlog_der : HasDerivAt (fun s : ℝ ↦ Real.log (f s)) ((1 + u t)⁻¹) t := by
        rw [← hf_div_u t]
        exact hf_der.log (hf_pos t).ne'
      have hlin_der : HasDerivAt (fun s : ℝ ↦ (p : ℝ) * s) (p : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (p : ℝ)
      have hsq_der : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 / 2) (c * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul c).div_const 2 using 1
        ring
      exact (hlog_der.sub hlin_der).sub hsq_der
    have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
      intro t
      have hu_der : HasDerivAt u (-u t) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ m - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub m
        convert hlin.exp using 1
        dsimp only [u]
        ring
      have hinv_der : HasDerivAt (fun s : ℝ ↦ (1 + u s)⁻¹) (u t / (1 + u t) ^ 2) t := by
        have h1u : HasDerivAt (fun s : ℝ ↦ 1 + u s) (-u t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).add hu_der using 1
          ring
        have hne : 1 + u t ≠ 0 := by positivity
        convert h1u.inv hne using 1
        ring
      have hclin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      convert (hinv_der.sub (hasDerivAt_const t (p : ℝ))).sub hclin using 1
      ring
    have hg_0 : g 0 = 0 := by simp [g, f]
    have hg'_0 : g' 0 = 0 := by
      dsimp only [g', u]
      rw [sub_zero, hexp_m]
      field_simp [hp0.ne']
      ring
    have hg'_m : g' m = 0 := by
      dsimp only [g', u]
      rw [sub_self, Real.exp_zero, hc_eq]
      field_simp [hm_pos.ne']
      ring
    have hg_2m : g (2 * m) = 0 := by
      dsimp only [g, f]
      rw [hexp_2m]
      have hlin : 1 - (p : ℝ) + (p : ℝ) * ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 =
          (1 - (p : ℝ)) / (p : ℝ) := by
        field_simp [hp0.ne']
        ring
      rw [hlin, ← hexp_m, Real.log_exp, hc_eq]
      field_simp [hm_pos.ne']
      ring
    have hg'_2m : g' (2 * m) = 0 := by
      dsimp only [g', u]
      have hexp_neg_m : Real.exp (m - 2 * m) = (p : ℝ) / (1 - (p : ℝ)) := by
        rw [show m - 2 * m = -m by ring, Real.exp_neg, hexp_m, inv_div]
      rw [hexp_neg_m, hc_eq]
      field_simp [hm_pos.ne', (sub_pos.mpr hp1).ne']
      ring
    have hp_lt_c : (p : ℝ) * (1 - (p : ℝ)) < c := by
      have hlog := log_lt_sub_inv_div_two hu0_gt
      have hsub_inv : (((1 - (p : ℝ)) / (p : ℝ)) - ((1 - (p : ℝ)) / (p : ℝ))⁻¹) / 2 =
          (1 / 2 - (p : ℝ)) / ((p : ℝ) * (1 - (p : ℝ))) := by
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
        ring
      rw [hsub_inv] at hlog
      have hmul : (p : ℝ) * (1 - (p : ℝ)) * m < 1 / 2 - (p : ℝ) := by
        have hp1p : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
        exact (lt_div_iff₀' hp1p).mp hlog
      rw [hc_eq]
      exact (lt_div_iff₀ hm_pos).mpr hmul
    have hu0_ratio : ((1 - (p : ℝ)) / (p : ℝ)) / (1 + (1 - (p : ℝ)) / (p : ℝ)) ^ 2 =
        (p : ℝ) * (1 - (p : ℝ)) := by
      field_simp [hp0.ne']
      ring
    have hu0_inv_ratio : ((p : ℝ) / (1 - (p : ℝ))) / (1 + (p : ℝ) / (1 - (p : ℝ))) ^ 2 =
        (p : ℝ) * (1 - (p : ℝ)) := by
      field_simp [(sub_pos.mpr hp1).ne']
      ring
    have hg_nonpos : g lam ≤ 0 := by
      rcases le_or_gt lam 0 with hlam0 | hlam0
      · have hg''_nonpos : ∀ t ∈ Set.Iic (0 : ℝ), g'' t ≤ 0 := by
          intro t ht
          have hu_ge : (1 - (p : ℝ)) / (p : ℝ) ≤ u t := by
            rw [← hexp_m]
            exact Real.exp_le_exp.mpr (by linarith [show t ≤ 0 from ht])
          have hratio := quad_ratio_antitoneOn hu0_gt.le (hu0_gt.le.trans hu_ge) hu_ge
          dsimp only at hratio
          rw [hu0_ratio] at hratio
          dsimp only [g'']
          linarith
        have hg'_anti : AntitoneOn g' (Set.Iic 0) :=
          antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt)
            fun t ht ↦ by rw [(hg'_deriv t).deriv]; exact hg''_nonpos t (interior_subset ht)
        have hg_mono : MonotoneOn g (Set.Iic 0) :=
          monotoneOn_of_deriv_nonneg (convex_Iic 0)
            (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
            fun t ht ↦ by
              rw [(hg_deriv t).deriv, ← hg'_0]
              exact hg'_anti (interior_subset ht) le_rfl (interior_subset ht)
        calc
          g lam ≤ g 0 := hg_mono hlam0 le_rfl hlam0
          _ = 0 := hg_0
      · rcases le_or_gt lam m with hlam_m | hlam_m
        · have hg''_mono : MonotoneOn g'' (Set.Icc 0 m) := by
            intro t₁ ht₁ t₂ ht₂ ht
            have hu2_ge1 : 1 ≤ u t₂ := Real.one_le_exp (by linarith [ht₂.2])
            have hu1_ge1 : 1 ≤ u t₁ := Real.one_le_exp (by linarith [ht₁.2])
            have hu_le : u t₂ ≤ u t₁ := Real.exp_le_exp.mpr (by linarith)
            have hratio := quad_ratio_antitoneOn hu2_ge1 hu1_ge1 hu_le
            dsimp only [g'']
            linarith
          have hg'_nonpos : ∀ t ∈ Set.Icc 0 m, g' t ≤ 0 := by
            intro t ht
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact hg'_0.le
            rcases eq_or_lt_of_le ht.2 with rfl | htm
            · exact hg'_m.le
            have hcont : ContinuousOn g' (Set.Icc 0 m) :=
              fun s _ ↦ (hg'_deriv s).continuousAt.continuousWithinAt
            have hdiff : DifferentiableOn ℝ g' (Set.Ioo 0 m) :=
              fun s _ ↦ (hg'_deriv s).differentiableAt.differentiableWithinAt
            obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope g' ht0
              (hcont.mono (Set.Icc_subset_Icc_right htm.le))
              (hdiff.mono (Set.Ioo_subset_Ioo_right htm.le))
            obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope g' htm
              (hcont.mono (Set.Icc_subset_Icc_left ht0.le))
              (hdiff.mono (Set.Ioo_subset_Ioo_left ht0.le))
            rw [(hg'_deriv a).deriv, hg'_0, sub_zero, sub_zero] at hda
            rw [(hg'_deriv b).deriv, hg'_m, zero_sub] at hdb
            by_contra hgt
            push Not at hgt
            have hga_pos : 0 < g'' a := by
              rw [hda]
              exact div_pos hgt ht0
            have hgb_neg : g'' b < 0 := by
              rw [hdb]
              exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) (sub_pos.mpr htm)
            have hab : a ≤ b := (ha.2.trans hb.1).le
            have hle := hg''_mono ⟨ha.1.le, ha.2.le.trans htm.le⟩
              ⟨ht0.le.trans hb.1.le, hb.2.le⟩ hab
            linarith
          have hg_anti : AntitoneOn g (Set.Icc 0 m) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 m)
              (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
              fun t ht ↦ by rw [(hg_deriv t).deriv]; exact hg'_nonpos t (interior_subset ht)
          calc
            g lam ≤ g 0 := hg_anti ⟨le_rfl, hm_pos.le⟩ ⟨hlam0.le, hlam_m⟩ hlam0.le
            _ = 0 := hg_0
        · rcases le_or_gt lam (2 * m) with hlam_2m | hlam_2m
          · have hg''_anti : AntitoneOn g'' (Set.Icc m (2 * m)) := by
              intro t₁ ht₁ t₂ ht₂ ht
              have hu1_pos : 0 < u t₁ := Real.exp_pos _
              have hu2_pos : 0 < u t₂ := Real.exp_pos _
              have hu1_le1 : u t₁ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht₁.1])
              have hu2_le1 : u t₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht₂.1])
              have hu_le : u t₂ ≤ u t₁ := Real.exp_le_exp.mpr (by linarith)
              have hratio := quad_ratio_monotoneOn ⟨hu2_pos, hu2_le1⟩ ⟨hu1_pos, hu1_le1⟩ hu_le
              dsimp only [g'']
              linarith
            have hg'_nonneg : ∀ t ∈ Set.Icc m (2 * m), 0 ≤ g' t := by
              intro t ht
              rcases eq_or_lt_of_le ht.1 with rfl | hmt
              · exact hg'_m.ge
              rcases eq_or_lt_of_le ht.2 with rfl | ht2m
              · exact hg'_2m.ge
              have hcont : ContinuousOn g' (Set.Icc m (2 * m)) :=
                fun s _ ↦ (hg'_deriv s).continuousAt.continuousWithinAt
              have hdiff : DifferentiableOn ℝ g' (Set.Ioo m (2 * m)) :=
                fun s _ ↦ (hg'_deriv s).differentiableAt.differentiableWithinAt
              obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope g' hmt
                (hcont.mono (Set.Icc_subset_Icc_right ht2m.le))
                (hdiff.mono (Set.Ioo_subset_Ioo_right ht2m.le))
              obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope g' ht2m
                (hcont.mono (Set.Icc_subset_Icc_left hmt.le))
                (hdiff.mono (Set.Ioo_subset_Ioo_left hmt.le))
              rw [(hg'_deriv a).deriv, hg'_m, sub_zero] at hda
              rw [(hg'_deriv b).deriv, hg'_2m, zero_sub] at hdb
              by_contra hlt
              push Not at hlt
              have hga_neg : g'' a < 0 := by
                rw [hda]
                exact div_neg_of_neg_of_pos hlt (sub_pos.mpr hmt)
              have hgb_pos : 0 < g'' b := by
                rw [hdb]
                exact div_pos (neg_pos.mpr hlt) (sub_pos.mpr ht2m)
              have hab : a ≤ b := (ha.2.trans hb.1).le
              have hle := hg''_anti ⟨ha.1.le, ha.2.le.trans ht2m.le⟩
                ⟨hmt.le.trans hb.1.le, hb.2.le⟩ hab
              linarith
            have hg_mono : MonotoneOn g (Set.Icc m (2 * m)) :=
              monotoneOn_of_deriv_nonneg (convex_Icc m (2 * m))
                (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
                (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
                fun t ht ↦ by rw [(hg_deriv t).deriv]; exact hg'_nonneg t (interior_subset ht)
            calc
              g lam ≤ g (2 * m) := hg_mono ⟨hlam_m.le, hlam_2m⟩ ⟨by linarith, le_rfl⟩ hlam_2m
              _ = 0 := hg_2m
          · have hg''_nonpos : ∀ t ∈ Set.Ici (2 * m), g'' t ≤ 0 := by
              intro t ht
              have hexp_neg_m : Real.exp (m - 2 * m) = (p : ℝ) / (1 - (p : ℝ)) := by
                rw [show m - 2 * m = -m by ring, Real.exp_neg, hexp_m, inv_div]
              have hu_pos : 0 < u t := Real.exp_pos _
              have hu_le : u t ≤ (p : ℝ) / (1 - (p : ℝ)) := by
                rw [← hexp_neg_m]
                exact Real.exp_le_exp.mpr (by linarith [show 2 * m ≤ t from ht])
              have hu0_inv_le1 : (p : ℝ) / (1 - (p : ℝ)) ≤ 1 := by
                rw [div_le_one (sub_pos.mpr hp1)]
                linarith
              have hratio := quad_ratio_monotoneOn ⟨hu_pos, hu_le.trans hu0_inv_le1⟩
                ⟨div_pos hp0 (sub_pos.mpr hp1), hu0_inv_le1⟩ hu_le
              dsimp only at hratio
              rw [hu0_inv_ratio] at hratio
              dsimp only [g'']
              linarith
            have hg'_anti : AntitoneOn g' (Set.Ici (2 * m)) :=
              antitoneOn_of_deriv_nonpos (convex_Ici (2 * m))
                (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
                (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt)
                fun t ht ↦ by
                  rw [(hg'_deriv t).deriv]
                  exact hg''_nonpos t (interior_subset ht)
            have hg_anti : AntitoneOn g (Set.Ici (2 * m)) :=
              antitoneOn_of_deriv_nonpos (convex_Ici (2 * m))
                (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
                (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
                fun t ht ↦ by
                  rw [(hg_deriv t).deriv, ← hg'_2m]
                  exact hg'_anti le_rfl (interior_subset ht) (interior_subset ht)
            calc
              g lam ≤ g (2 * m) := hg_anti le_rfl hlam_2m.le hlam_2m.le
              _ = 0 := hg_2m
    have hlog_le : Real.log (f lam) - (p : ℝ) * lam ≤ c * lam ^ 2 / 2 := by
      dsimp only [g] at hg_nonpos
      linarith
    calc
      mgf (fun ω ↦ X ω - P[X]) P lam
        = Real.exp (-lam * (p : ℝ)) * f lam := bernoulli_centered_mgf hX lam
      _ = Real.exp (-lam * (p : ℝ)) * Real.exp (Real.log (f lam)) := by
          rw [Real.exp_log (hf_pos lam)]
      _ = Real.exp (Real.log (f lam) - (p : ℝ) * lam) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (c * lam ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le
  exact le_antisymm h_upper h_lower

/-- Buldygin–Moskvichova exact formula for the optimal sub-Gaussian variance proxy of a
`Ber(1, 0, p)` random variable with `p ∈ (0, 1) \ {1 / 2}`. -/
theorem bernoulli_optSubGaussianVarProxy_of_ne_half {X : Ω → ℝ} {P : Measure Ω}
    {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hp_half : (p : ℝ) ≠ 1 / 2) :
    optSubGaussianVarProxy X P =
      ENNReal.ofReal ((1 / 2 - (p : ℝ)) / (Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ)))) := by
  rcases lt_or_gt_of_ne hp_half with hp_lt | hp_gt
  · exact bernoulli_optSubGaussianVarProxy_of_lt_half hX hp0 hp_lt
  · have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
    let q : unitInterval := unitInterval.symm p
    have hq_coe : (q : ℝ) = 1 - (p : ℝ) := unitInterval.coe_symm_eq p
    have hq0 : 0 < (q : ℝ) := by rw [hq_coe]; linarith
    have hq_lt : (q : ℝ) < 1 / 2 := by rw [hq_coe]; linarith
    let Y : Ω → ℝ := fun ω ↦ 1 - X ω
    have hY_law : HasLaw Y Ber((1 : ℝ), 0, q) P := by
      refine ⟨(measurable_const.sub measurable_id).aemeasurable.comp_aemeasurable hX.aemeasurable,
        ?_⟩
      have hcomp : P.map Y = (P.map X).map (fun x : ℝ ↦ 1 - x) := by
        change P.map ((fun x : ℝ ↦ 1 - x) ∘ X) = _
        exact (AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable).symm
      rw [hcomp, hX.map_eq, map_bernoulliMeasure' 1 0 (by fun_prop) p, sub_self, sub_zero,
        bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]
    have hX_int : Integrable X P := bernoulli_integrable hX
    have hproxy : optSubGaussianVarProxy Y P = optSubGaussianVarProxy X P := by
      have hY_eq : Y = fun ω ↦ (-X) ω + 1 := by
        ext ω
        dsimp only [Y, Pi.neg_apply]
        ring
      rw [hY_eq, optSubGaussianVarProxy_add_const hX_int.neg 1, optSubGaussianVarProxy_neg]
    have hq_val := bernoulli_optSubGaussianVarProxy_of_lt_half hY_law hq0 hq_lt
    rw [hproxy] at hq_val
    refine hq_val.trans ?_
    congr 1
    have h1q : 1 - (q : ℝ) = (p : ℝ) := by rw [hq_coe]; ring
    rw [h1q, hq_coe]
    simp only [one_div, Real.log_inv]
    rw [show -Real.log (1 - (p : ℝ)) + Real.log (p : ℝ) =
      -(Real.log (1 - (p : ℝ)) - Real.log (p : ℝ)) by ring, div_neg, ← neg_div]
    congr 1 <;> ring

/-- In the sparse regime `p → 0⁺`, the ratio of the exact Bernoulli sub-Gaussian variance proxy
`(1 / 2 - p) / (log (1 / p) + log (1 - p))` to `1 / log (1 / p)` converges to `1 / 2`. -/
theorem bernoulli_optSubGaussianVarProxy_sparse_ratio_tendsto :
    Tendsto
      (fun p : ℝ ↦
        ((1 / 2 - p) / (Real.log (1 / p) + Real.log (1 - p))) / (1 / Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hlog_inv : Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlog_sub : Tendsto (fun p : ℝ ↦ Real.log (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ Real.log (1 - p)) 0 :=
      ((continuousAt_const.sub continuousAt_id).log (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hratio_log :
      Tendsto (fun p : ℝ ↦ Real.log (1 - p) / Real.log (1 / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hlog_sub.div_atTop hlog_inv
  have hnum : Tendsto (fun p : ℝ ↦ (1 / 2 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ (1 / 2 : ℝ) - p) 0 :=
      continuousAt_const.sub continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden :
      Tendsto (fun p : ℝ ↦ 1 + Real.log (1 - p) / Real.log (1 / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.add hratio_log
  have hlim :
      Tendsto (fun p : ℝ ↦ (1 / 2 - p) / (1 + Real.log (1 - p) / Real.log (1 / p)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := by linarith [hp.2]
  have hinv_gt : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hlog1p_ne : Real.log (1 / p) ≠ 0 := (Real.log_pos hinv_gt).ne'
  have hsum_pos : 0 < Real.log (1 / p) + Real.log (1 - p) := by
    rw [← Real.log_mul (one_div_ne_zero hp0.ne') (sub_ne_zero.mpr hp1.ne'), one_div_mul_eq_div]
    exact Real.log_pos ((one_lt_div hp0).mpr (by linarith [hp.2]))
  field_simp [hlog1p_ne, hsum_pos.ne']

/-- Concrete sparse Bernoulli bound at `p = exp (-10)`: the optimal sub-Gaussian variance proxy is
strictly below `(3 / 5) * (1 / log (1 / p))`. -/
theorem bernoulli_optSubGaussianVarProxy_sparse_counterexample
    {X : Ω → ℝ} {P : Measure Ω} {p : unitInterval}
    (hp : (p : ℝ) = Real.exp (-10)) (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    optSubGaussianVarProxy X P <
      ENNReal.ofReal ((3 / 5 : ℝ) * (1 / Real.log (1 / (p : ℝ)))) := by
  have hp0 : 0 < (p : ℝ) := by rw [hp]; exact Real.exp_pos _
  have hexp_10_gt : (2 : ℝ) ^ 10 < Real.exp 10 := by
    have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    have hexp : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rwa [hexp] at hpow
  have hp_lt_half : (p : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 10 := by linarith [show (2 : ℝ) < (2 : ℝ) ^ 10 by norm_num]
    have hinv : (Real.exp 10)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two h2
    simpa [hp, Real.exp_neg, one_div] using hinv
  have hp1 : (p : ℝ) < 1 := by linarith
  rw [bernoulli_optSubGaussianVarProxy_of_ne_half hX hp0 hp1 hp_lt_half.ne]
  have hlog_inv : Real.log (1 / (p : ℝ)) = 10 := by
    rw [hp, one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have hlog_1p_gt : -1 < Real.log (1 - (p : ℝ)) := by
    have hhalf_lt : (1 / 2 : ℝ) < 1 - (p : ℝ) := by linarith
    have hlog_half : Real.log (1 / 2 : ℝ) < Real.log (1 - (p : ℝ)) :=
      Real.log_lt_log (by norm_num) hhalf_lt
    have hlog2 : Real.log 2 < 1 := by
      calc
        Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two Real.exp_one_gt_two
        _ = 1 := Real.log_exp 1
    have hlog_half_eq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hden_gt : 9 < Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ)) := by linarith
  have hnum_lt : 1 / 2 - (p : ℝ) < 1 / 2 := by linarith
  have hbound :
      (1 / 2 - (p : ℝ)) / (Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ))) <
        (3 / 5 : ℝ) * (1 / Real.log (1 / (p : ℝ))) := by
    have h1 : (1 / 2 - (p : ℝ)) / (Real.log (1 / (p : ℝ)) + Real.log (1 - (p : ℝ))) <
        (1 / 2 : ℝ) / 9 := by
      exact (div_lt_div_of_pos_right hnum_lt (by linarith)).trans
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_gt)
    rw [hlog_inv] at h1 ⊢
    linarith
  have hrhs_pos : 0 < (3 / 5 : ℝ) * (1 / Real.log (1 / (p : ℝ))) := by
    rw [hlog_inv]
    norm_num
  exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hbound

/-- Explicit witness of the sparse Bernoulli numerical bound on the canonical Bernoulli measure. -/
theorem bernoulli_optSubGaussianVarProxy_sparse_witness :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      optSubGaussianVarProxy id Ber((1 : ℝ), 0, p) <
        ENNReal.ofReal ((3 / 5 : ℝ) * (1 / Real.log (1 / (p : ℝ)))) := by
  let p : unitInterval := ⟨Real.exp (-10), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (by norm_num)⟩
  refine ⟨p, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  exact bernoulli_optSubGaussianVarProxy_sparse_counterexample rfl
    (HasLaw.id (μ := Ber((1 : ℝ), 0, p)))

/-- In the sparse regime `p → 0⁺`, the optimal sub-Gaussian variance proxy of the canonical
`Ber(1, 0, p)` distribution satisfies `σ_{\mathrm{SG}}^2(X) / (1 / log (1 / p)) → 1 / 2`. -/
theorem bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto :
    Tendsto
      (fun p : ℝ ↦
        (optSubGaussianVarProxy id Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one p)).toReal /
          (1 / Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  refine bernoulli_optSubGaussianVarProxy_sparse_ratio_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hp0 : 0 < p := hp.1
  have hp_lt_half : p < 1 / 2 := hp.2
  have hp1 : p < 1 := by linarith
  have hproj : ((Set.projIcc (0 : ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0.le, hp1.le⟩)
  have hproxy := bernoulli_optSubGaussianVarProxy_of_ne_half
    (HasLaw.id (μ := Ber((1 : ℝ), 0, Set.projIcc (0 : ℝ) 1 zero_le_one p)))
    (by rwa [hproj]) (by rwa [hproj]) (by rw [hproj]; exact hp_lt_half.ne)
  rw [hproxy, hproj]
  have hden_pos : 0 < Real.log (1 / p) + Real.log (1 - p) := by
    rw [← Real.log_mul (one_div_ne_zero hp0.ne') (sub_ne_zero.mpr hp1.ne'), one_div_mul_eq_div]
    exact Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hval_nonneg : 0 ≤ (1 / 2 - p) / (Real.log (1 / p) + Real.log (1 - p)) :=
    div_nonneg (by linarith) hden_pos.le
  rw [ENNReal.toReal_ofReal hval_nonneg]

/-- Direct refutation of the asymptotic claim `σ_{\mathrm{SG}}^2(X) ~ 1 / log (1 / p)` as `p → 0⁺`
for the canonical `Ber(1, 0, p)` family: the ratio does not converge to `1`. -/
theorem bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one :
    ¬ Tendsto
      (fun p : ℝ ↦
        (optSubGaussianVarProxy id Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one p)).toReal /
          (1 / Real.log (1 / p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro h1
  have h_eq : (1 / 2 : ℝ) = 1 :=
    tendsto_nhds_unique bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto h1
  norm_num at h_eq

end Bernoulli

/-! ### Example 7.2: Binomial distribution -/

section Binomial

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProbabilityMeasure_map_cast_binomial (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure Bin(ℝ, n, p) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

private lemma binomial_integrable {X : Ω → ℝ} {P : Measure Ω} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) : Integrable X P :=
  hX.integrable (integrable_map_cast_binomial id)

private lemma binomial_optSubPoissonVarProxy_le {X : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) :
    optSubPoissonVarProxy X P ≤ ENNReal.ofReal ((p : ℝ) * (1 - p) * n) := by
  let μ : Fin n → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  let Q : Measure (Fin n → ℕ) := Measure.pi μ
  let Z : Fin n → (Fin n → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hcoord : ∀ i : Fin n, HasLaw (fun ω : Fin n → ℕ ↦ ω i) (μ i) Q := fun i ↦
    (measurePreserving_eval μ i).hasLaw
  have hsum_nat : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) Q := by
    simpa only [Fintype.card_fin, id_eq] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)) hcoord
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsum_real : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, Z i ω) Bin(ℝ, n, p) Q := by
    simpa only [Z, Function.comp_def, Nat.cast_sum] using hcast.comp hsum_nat
  have hZ_law : ∀ i : Fin n, HasLaw (Z i) Ber((1 : ℝ), 0, p) Q := fun i ↦
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hZ_indep : iIndepFun Z Q := by
    simpa only [Z, Function.comp_def, id_eq] using
      (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hZ_int : ∀ i ∈ Finset.univ, Integrable (Z i) Q := fun i _ ↦
    bernoulli_integrable (hZ_law i)
  have hsum_le : optSubPoissonVarProxy (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, Z i ω) Q ≤
      ∑ i : Fin n, optSubPoissonVarProxy (Z i) Q :=
    optSubPoissonVarProxy_sum_le hZ_indep hZ_int
  have hident : IdentDistrib X (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, Z i ω) P Q :=
    hX.identDistrib hsum_real
  calc
    optSubPoissonVarProxy X P
        = optSubPoissonVarProxy (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, Z i ω) Q :=
          optSubPoissonVarProxy_congr_identDistrib hident
    _ ≤ ∑ i : Fin n, optSubPoissonVarProxy (Z i) Q := hsum_le
    _ = ∑ _i : Fin n, ENNReal.ofReal ((p : ℝ) * (1 - p)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact bernoulli_optSubPoissonVarProxy (hZ_law i)
    _ = (n : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) * (1 - p)) := by simp
    _ = ENNReal.ofReal ((p : ℝ) * (1 - p) * n) := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_comm]

/-- The optimal upper sub-Poisson variance proxy of a `Bin(ℝ, n, p)` random variable is
`p * (1 - p) * n`. -/
theorem binomial_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) :
    optUpperSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p) * n) := by
  have hBinProb : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := binomial_integrable hX
  have hvar : Var[X; P] = (p : ℝ) * (1 - p) * n :=
    TauCeti.Probability.variance_of_hasLaw_binomial hX
  refine le_antisymm ?_ ?_
  · exact (optUpperSubPoissonVarProxy_le_optSubPoissonVarProxy X P).trans
      (binomial_optSubPoissonVarProxy_le hX)
  · rw [← hvar]
    exact ofReal_variance_le_optUpperSubPoissonVarProxy hX_int

/-- The optimal lower sub-Poisson variance proxy of a `Bin(ℝ, n, p)` random variable is
`p * (1 - p) * n`. -/
theorem binomial_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) :
    optLowerSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p) * n) := by
  have hBinProb : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := binomial_integrable hX
  have hvar : Var[X; P] = (p : ℝ) * (1 - p) * n :=
    TauCeti.Probability.variance_of_hasLaw_binomial hX
  refine le_antisymm ?_ ?_
  · exact (optLowerSubPoissonVarProxy_le_optSubPoissonVarProxy X P).trans
      (binomial_optSubPoissonVarProxy_le hX)
  · rw [← hvar]
    exact ofReal_variance_le_optLowerSubPoissonVarProxy hX_int

/-- The optimal two-sided sub-Poisson variance proxy of a `Bin(ℝ, n, p)` random variable is
`p * (1 - p) * n`. -/
theorem binomial_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) :
    optSubPoissonVarProxy X P = ENNReal.ofReal ((p : ℝ) * (1 - p) * n) := by
  rw [optSubPoissonVarProxy_eq_sup, binomial_optUpperSubPoissonVarProxy hX,
    binomial_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every `Bin(ℝ, n, p)` random variable is sub-Poisson. -/
theorem binomial_isSubPoisson {X : Ω → ℝ} {P : Measure Ω} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) :
    IsSubPoisson X P := by
  have hBinProb : IsProbabilityMeasure Bin(ℝ, n, p) := isProbabilityMeasure_map_cast_binomial n p
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine (isSubPoisson_iff_optSubPoissonVarProxy_lt_top (binomial_integrable hX)).mpr ?_
  rw [binomial_optSubPoissonVarProxy hX]
  exact ENNReal.ofReal_lt_top

end Binomial

/-! ### Example 7.3: Rademacher distribution -/

section Rademacher

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma rademacher_integrable {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) : Integrable X P :=
  hX.integrable (TauCeti.Probability.integrable_rademacherMeasure id)

private lemma rademacher_integral_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) : P[X] = 0 := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]

private lemma rademacher_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, |X ω| ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    hX.map_eq] with ω hω
  rcases hω with h | h <;> simp [h]

private lemma rademacher_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [rademacher_ae_abs_le_one hX] with ω hω
  exact abs_le.mp hω

private lemma rademacher_integral_sq {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsq : (fun ω ↦ X ω ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      hX.map_eq] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- The optimal upper sub-Poisson variance proxy of a Rademacher random variable is `1`. -/
theorem rademacher_optUpperSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    optUpperSubPoissonVarProxy X P = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hX.aemeasurable
    (rademacher_integral_eq_zero hX) (rademacher_ae_abs_le_one hX),
    rademacher_integral_sq hX, ENNReal.ofReal_one]

/-- The optimal lower sub-Poisson variance proxy of a Rademacher random variable is `1`. -/
theorem rademacher_optLowerSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    optLowerSubPoissonVarProxy X P = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [optLowerSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hX.aemeasurable
    (rademacher_integral_eq_zero hX) (rademacher_ae_abs_le_one hX),
    rademacher_integral_sq hX, ENNReal.ofReal_one]

/-- The optimal two-sided sub-Poisson variance proxy of a Rademacher random variable is `1`. -/
theorem rademacher_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    optSubPoissonVarProxy X P = 1 := by
  rw [optSubPoissonVarProxy_eq_sup, rademacher_optUpperSubPoissonVarProxy hX,
    rademacher_optLowerSubPoissonVarProxy hX, sup_idem]

/-- Every Rademacher random variable is sub-Poisson. -/
theorem rademacher_isSubPoisson {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    IsSubPoisson X P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact isSubPoisson_of_ae_abs_le_one hX.aemeasurable (rademacher_ae_abs_le_one hX)

/-- The optimal sub-Gaussian variance proxy of a Rademacher random variable is `1`. -/
theorem rademacher_optSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    optSubGaussianVarProxy X P = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · have hle := optSubGaussianVarProxy_le_of_ae_mem_Icc hX.aemeasurable (rademacher_ae_mem_Icc hX)
    have heq : (1 - (-1 : ℝ)) ^ 2 / 4 = 1 := by norm_num
    rwa [heq, ENNReal.ofReal_one] at hle
  · rw [← rademacher_optSubPoissonVarProxy hX]
    exact optSubPoissonVarProxy_le_optSubGaussianVarProxy X P

end Rademacher

/-! ### Example 7.4: Scaled Rademacher distribution -/

section ScaledRademacher

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The optimal sub-Gaussian variance proxy of a scaled Rademacher random variable `a * X` is
`a ^ 2`. -/
theorem scaledRademacher_optSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) (a : ℝ) :
    optSubGaussianVarProxy (fun ω ↦ a * X ω) P = ENNReal.ofReal (a ^ 2) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [optSubGaussianVarProxy_const_mul a X P, rademacher_optSubGaussianVarProxy hX, mul_one]

/-- The optimal two-sided sub-Poisson variance proxy of a scaled Rademacher random variable `a * X`
is `a ^ 2`. -/
theorem scaledRademacher_optSubPoissonVarProxy {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) (a : ℝ) :
    optSubPoissonVarProxy (fun ω ↦ a * X ω) P = ENNReal.ofReal (a ^ 2) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_int : Integrable X P := rademacher_integrable hX
  have haX_int : Integrable (fun ω ↦ a * X ω) P := hX_int.const_mul a
  refine le_antisymm ?_ ?_
  · exact (optSubPoissonVarProxy_le_optSubGaussianVarProxy (fun ω ↦ a * X ω) P).trans_eq
      (scaledRademacher_optSubGaussianVarProxy hX a)
  · have hvar : Var[fun ω ↦ a * X ω; P] = a ^ 2 := by
      rw [ProbabilityTheory.variance_const_mul, hX.variance_eq,
        TauCeti.Probability.variance_id_rademacherMeasure, mul_one]
    simpa only [hvar] using ofReal_variance_le_optSubPoissonVarProxy haX_int

/-- Every scaled Rademacher random variable `a * X` is sub-Poisson. -/
theorem scaledRademacher_isSubPoisson {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) (a : ℝ) :
    IsSubPoisson (fun ω ↦ a * X ω) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have haX_int : Integrable (fun ω ↦ a * X ω) P := (rademacher_integrable hX).const_mul a
  refine (isSubPoisson_iff_optSubPoissonVarProxy_lt_top haX_int).mpr ?_
  rw [scaledRademacher_optSubPoissonVarProxy hX a]
  exact ENNReal.ofReal_lt_top

end ScaledRademacher

end Papers.arxiv_2508_12103
