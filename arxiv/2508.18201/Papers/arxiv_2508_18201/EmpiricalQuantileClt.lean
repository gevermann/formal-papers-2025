module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2508_18201.QuantileConvergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Empirical CDF Central Limit Theorem, Bimodal Counterexample, and Inverse-CDF Delta Method

This module formalizes the empirical CDF asymptotic theory, univariate Delta method, inverse-CDF
asymptotic normality, and almost-sure quantile comparison of Section 3.3 (`Asymptotic Normality of
the TS estimator`, lines 1120–1181), together with the disconnected-support counterexample for
Section 3.2.1 (`Almost sure convergence of empirical quantiles`, lines 928–940 and 1538–1592), of
Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage
Approach: Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean
axioms:

1. **Empirical CDF Strong Law and Central Limit Theorem**: `tendsto_tsEmpiricalCdf_ae`,
   `empiricalCdfAsymptoticNNVar`, and `tendstoInDistribution_tsEmpiricalCdf`.
2. **Bimodal Continuous-PDF Counterexample for Unconnected-Support Sample Quantiles**:
   `bimodalTentPdf`, `bimodalTentMeasure`, `isProbabilityMeasure_bimodalTentMeasure`,
   `continuous_cdf_bimodalTentMeasure`, `populationQuantile_bimodalTentMeasure_one_half`, and
   `not_tendsto_sampleQuantile_ae_bimodalTentMeasure`.
3. **Univariate Delta Method, Inverse-CDF Derivative, and Inverse-CDF Central Limit Theorem**:
   `tendstoInDistribution_pow_mul_sub_of_hasDerivAt`, `hasDerivAt_invCdf_of_hasDerivAt_cdf`,
   `hasDerivAt_populationQuantile`, `invCdfEmpiricalAsymptoticNNVar`,
   `tendstoInDistribution_invCdf_tsEmpiricalCdf`, and
   `tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae`.

## Main declarations

- `Papers.«arxiv-2508.18201».tendsto_tsEmpiricalCdf_ae`,
  `Papers.«arxiv-2508.18201».empiricalCdfAsymptoticNNVar`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_tsEmpiricalCdf`
- `Papers.«arxiv-2508.18201».bimodalTentPdf`, `Papers.«arxiv-2508.18201».bimodalTentMeasure`,
  `Papers.«arxiv-2508.18201».populationQuantile_bimodalTentMeasure_one_half`,
  `Papers.«arxiv-2508.18201».not_tendsto_sampleQuantile_ae_bimodalTentMeasure`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_pow_mul_sub_of_hasDerivAt`,
  `Papers.«arxiv-2508.18201».hasDerivAt_invCdf_of_hasDerivAt_cdf`,
  `Papers.«arxiv-2508.18201».hasDerivAt_populationQuantile`,
  `Papers.«arxiv-2508.18201».tendstoInDistribution_invCdf_tsEmpiricalCdf`,
  `Papers.«arxiv-2508.18201».tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae`

## Source correspondence

- `\label{lemma: quantile convergence}`, `\label{appendix: proof_lemma_1}`: `bimodalTentPdf`,
  `bimodalTentMeasure`, `not_tendsto_sampleQuantile_ae_bimodalTentMeasure`.
- `\label{eq: F_N}`, `\label{eq: Ascov F_N}`, `\label{lemma: Delta method}`,
  `\label{eq: derivative of F theta inv}`, `\label{eq: Ascov of inv cdf}`,
  `\label{Lemma: quantile converge to inv cdf}`:
  `tendsto_tsEmpiricalCdf_ae`, `tendstoInDistribution_tsEmpiricalCdf`,
  `tendstoInDistribution_pow_mul_sub_of_hasDerivAt`, `hasDerivAt_populationQuantile`,
  `tendstoInDistribution_invCdf_tsEmpiricalCdf`,
  `tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae`.

## Formalization notes

1. See `README.md#formalization-notes` (Item 1): Lemma 1 (`main_rough.tex` lines 932–934) omits
   connected support, which is invoked in Appendix A.1 (line 1589);
   `not_tendsto_sampleQuantile_ae_bimodalTentMeasure` refutes almost-sure convergence at
   $\gamma = 1 / 2$ under a bimodal law with continuous PDF and continuous CDF.
2. In Lemma 3 (line 1148), $N^b (g(x_N) - g(x)) \xrightarrow{d} g'(a)(x)$ writes $x$ inside
   $g(\cdot)$ in place of $a$; `tendstoInDistribution_pow_mul_sub_of_hasDerivAt` formalizes
   $N^b (g(X_N) - g(a)) \xrightarrow{d} g'(a) Z$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2508_18201

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Section 3.3: Empirical CDF Strong Law and Central Limit Theorem -/

private theorem integrable_indicator_Iic_comp (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    Integrable (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) P :=
  Integrable.of_mem_Icc 0 1 ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable hY)
    (ae_of_all _ fun ω ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) (Y ω)⟩)

private theorem integral_indicator_Iic_eq_cdf_map (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    (∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω) ∂P) = cdf (P.map Y) x := by
  have h_meas : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]⟩
  rw [← integral_map hY h_meas.aestronglyMeasurable]
  change (∫ u, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) u ∂(P.map Y)) = cdf (P.map Y) x
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]

private theorem inv_sqrt_mul_sub_eq_sqrt_mul {N : ℕ} (S c : ℝ) :
    (√(N : ℝ))⁻¹ * (S - (N : ℝ) * c) = √(N : ℝ) * ((N : ℝ)⁻¹ * S - c) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [hsqrt_ne, hN_pos.ne']; ring_nf; rw [Real.sq_sqrt hN_pos.le]; ring

private theorem tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

/-- Pointwise almost sure convergence of `tsEmpiricalCdf` under pairwise independence. -/
theorem tendsto_tsEmpiricalCdf_ae_of_pairwise_indepFun (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P] Y j))
    (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x)
      atTop (𝓝 (cdf (P.map (Y 0)) x)) := by
  let g : ℝ → ℝ := (Set.Iic x).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
  have h_mean : P[Z 0] = cdf (P.map (Y 0)) x :=
    integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst x
  filter_upwards [strong_law_ae_real Z
    (integrable_indicator_Iic_comp P (h_ident 0).aemeasurable_fst x)
    (fun i j hij ↦ (h_indep hij).comp hg hg) (fun j ↦ (h_ident j).comp hg)] with ω hω
  exact (h_mean ▸ hω).congr fun N ↦ by
    rw [tsEmpiricalCdf_apply, Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N, inv_mul_eq_div]

/-- Pointwise almost sure convergence of `tsEmpiricalCdf` for i.i.d. observations. -/
theorem tendsto_tsEmpiricalCdf_ae (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x)
      atTop (𝓝 (cdf (P.map (Y 0)) x)) :=
  tendsto_tsEmpiricalCdf_ae_of_pairwise_indepFun P (fun _ _ hij ↦ h_indep.indepFun hij) h_ident x

/-- Asymptotic Bernoulli variance $F_\mu(x)(1 - F_\mu(x)) \in \mathbb{R}_{\ge 0}$ of
`tsEmpiricalCdf`. -/
def empiricalCdfAsymptoticNNVar (μ : Measure ℝ) (x : ℝ) : ℝ≥0 :=
  ⟨cdf μ x * (1 - cdf μ x), mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x))⟩
/-- Unfolding of `empiricalCdfAsymptoticNNVar`. -/
theorem empiricalCdfAsymptoticNNVar_def (μ : Measure ℝ) (x : ℝ) :
    empiricalCdfAsymptoticNNVar μ x =
      ⟨cdf μ x * (1 - cdf μ x),
        mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x))⟩ := rfl
/-- Coercion of `empiricalCdfAsymptoticNNVar` to `ℝ`. -/
@[simp, grind =]
theorem coe_empiricalCdfAsymptoticNNVar (μ : Measure ℝ) (x : ℝ) :
    (empiricalCdfAsymptoticNNVar μ x : ℝ) = cdf μ x * (1 - cdf μ x) := rfl

private theorem variance_indicator_Iic_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    Var[fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω); P] =
      cdf (P.map Y) x * (1 - cdf (P.map Y) x) := by
  let g : ℝ → ℝ := (Set.Iic x).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  have hLp : MemLp (fun ω ↦ g (Y ω)) 2 P :=
    MemLp.of_bound (hg.comp_aemeasurable hY).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by by_cases h : Y ω ≤ x <;> simp [g, h])
  have hsq : (fun ω ↦ g (Y ω)) ^ 2 = fun ω ↦ g (Y ω) := by
    ext ω; by_cases h : Y ω ≤ x <;> simp [g, h]
  rw [variance_eq_sub hLp, hsq, integral_indicator_Iic_eq_cdf_map P hY x]; ring

/-- **Empirical CDF Central Limit Theorem**: for i.i.d. observations `Y : ℕ → Ω → ℝ` under `P`,
$\sqrt{N}(F_N(x) - F_{Y_0}(x)) \xrightarrow{d} \mathcal{N}(0, F_{Y_0}(x)(1 - F_{Y_0}(x)))$. -/
theorem tendstoInDistribution_tsEmpiricalCdf (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (x : ℝ) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x - cdf (P.map (Y 0)) x))
      atTop id (fun _ ↦ P) (gaussianReal 0 (empiricalCdfAsymptoticNNVar (P.map (Y 0)) x)) := by
  let g : ℝ → ℝ := (Set.Iic x).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
  have hZ_Lp : MemLp (Z 0) 2 P :=
    MemLp.of_bound (hg.comp_aemeasurable (h_ident 0).aemeasurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by by_cases h : Y 0 ω ≤ x <;> simp [Z, g, h])
  have hZ_mean : ∫ ω, Z 0 ω ∂P = cdf (P.map (Y 0)) x :=
    integral_indicator_Iic_eq_cdf_map P (h_ident 0).aemeasurable_fst x
  have hZ_var : Var[Z 0; P].toNNReal = empiricalCdfAsymptoticNNVar (P.map (Y 0)) x := by
    apply NNReal.coe_injective
    rw [variance_indicator_Iic_eq P (h_ident 0).aemeasurable_fst x,
      Real.coe_toNNReal _ (mul_nonneg (cdf_nonneg _ x) (sub_nonneg.mpr (cdf_le_one _ x))),
      coe_empiricalCdfAsymptoticNNVar]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (empiricalCdfAsymptoticNNVar (P.map (Y 0)) x)) (Y := id)
    (hZ_var ▸ HasLaw.id) hZ_Lp (h_indep.comp (fun _ ↦ g) (fun _ ↦ hg))
    (fun j ↦ (h_ident j).comp hg)
  have h_eq : (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, Z k ω - (N : ℝ) * ∫ ω', Z 0 ω' ∂P)) =
      fun (N : ℕ) ω ↦ √(N : ℝ) *
        (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x - cdf (P.map (Y 0)) x) := by
    ext N ω; rw [hZ_mean, tsEmpiricalCdf_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω) N,
      inv_sqrt_mul_sub_eq_sqrt_mul]
  rwa [← h_eq]

/-! ### Section 3.2.1 Counterexample: Bimodal Continuous-PDF Law with Disconnected Support -/

/-- Symmetric bimodal continuous tent probability density function
$f(x) = \frac{1}{2}\max(0, 1 - |x + 2|) + \frac{1}{2}\max(0, 1 - |x - 2|)$ supported on
$[-3, -1] \cup [1, 3]$. -/
def bimodalTentPdf (x : ℝ) : ℝ := 2⁻¹ * max 0 (1 - |x + 2|) + 2⁻¹ * max 0 (1 - |x - 2|)
/-- Function-level unfolding of `bimodalTentPdf`. -/
theorem bimodalTentPdf_def :
    bimodalTentPdf = fun x : ℝ ↦ 2⁻¹ * max 0 (1 - |x + 2|) + 2⁻¹ * max 0 (1 - |x - 2|) := rfl
/-- Pointwise evaluation of `bimodalTentPdf`. -/
@[simp, grind =]
theorem bimodalTentPdf_apply (x : ℝ) :
    bimodalTentPdf x = 2⁻¹ * max 0 (1 - |x + 2|) + 2⁻¹ * max 0 (1 - |x - 2|) := rfl
/-- `bimodalTentPdf` is continuous on `ℝ`. -/
theorem continuous_bimodalTentPdf : Continuous bimodalTentPdf := by
  rw [bimodalTentPdf_def]; fun_prop
/-- `bimodalTentPdf` is nonnegative everywhere on `ℝ`. -/
theorem bimodalTentPdf_nonneg (x : ℝ) : 0 ≤ bimodalTentPdf x := by
  rw [bimodalTentPdf_apply]; positivity

private theorem tent_eq_zero (u : ℝ) (hu : u ≤ -1 ∨ 1 ≤ u) : max (0 : ℝ) (1 - |u|) = 0 :=
  max_eq_left (by rcases hu with h | h <;> linarith [le_abs_self u, neg_le_abs u])

private theorem integral_unit_tent : ∫ x in (-1 : ℝ)..1, max (0 : ℝ) (1 - |x|) = 1 := by
  have hcont : Continuous (fun x : ℝ ↦ max (0 : ℝ) (1 - |x|)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)
  have hleft : ∫ x in (-1 : ℝ)..0, max (0 : ℝ) (1 - |x|) = 1 / 2 := by
    have heq : EqOn (fun x : ℝ ↦ max (0 : ℝ) (1 - |x|)) (fun x : ℝ ↦ 1 + x)
        (Set.uIcc (-1 : ℝ) 0) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx; dsimp only
      rw [abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_right (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x + x ^ 2 / 2)
      (fun x _ ↦ (hasDerivAt_id x).add (by simpa using (hasDerivAt_pow 2 x).div_const 2))
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x).intervalIntegrable (μ := volume) _ _)]
    norm_num
  have hright : ∫ x in (0 : ℝ)..1, max (0 : ℝ) (1 - |x|) = 1 / 2 := by
    have heq : EqOn (fun x : ℝ ↦ max (0 : ℝ) (1 - |x|)) (fun x : ℝ ↦ 1 - x)
        (Set.uIcc (0 : ℝ) 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx; dsimp only
      rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x - x ^ 2 / 2)
      (fun x _ ↦ (hasDerivAt_id x).sub (by simpa using (hasDerivAt_pow 2 x).div_const 2))
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).intervalIntegrable (μ := volume) _ _)]
    norm_num
  linarith

private theorem bimodalTentPdf_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ioc (-3 : ℝ) 3) :
    bimodalTentPdf x = 0 := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hle | hgt
  · simp [bimodalTentPdf_apply, tent_eq_zero (x + 2) (Or.inl (by linarith)),
      tent_eq_zero (x - 2) (Or.inl (by linarith))]
  · simp [bimodalTentPdf_apply, tent_eq_zero (x + 2) (Or.inr (by linarith)),
      tent_eq_zero (x - 2) (Or.inr (by linarith))]

private theorem integrable_bimodalTentPdf : Integrable bimodalTentPdf volume :=
  (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc (-3 : ℝ) 3)
    fun _ hx ↦ by_contra fun hnot ↦ hx (bimodalTentPdf_eq_zero_of_notMem hnot)).mp
    continuous_bimodalTentPdf.integrableOn_Ioc

private theorem integral_bimodalTentPdf_neg_three_neg_one :
    ∫ x in (-3 : ℝ)..(-1), bimodalTentPdf x = 1 / 2 := by
  have heq : EqOn bimodalTentPdf (fun x : ℝ ↦ 2⁻¹ * max 0 (1 - |x + 2|))
      (Set.uIcc (-3 : ℝ) (-1)) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-3 : ℝ) ≤ -1)] at hx; dsimp only
    rw [bimodalTentPdf_apply, tent_eq_zero (x - 2) (Or.inl (by linarith [hx.2])),
      mul_zero, add_zero]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (f := fun u : ℝ ↦ max (0 : ℝ) (1 - |u|)) 2]
  norm_num [integral_unit_tent]

private theorem integral_bimodalTentPdf_neg_one_one {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x in (-1 : ℝ)..b, bimodalTentPdf x = 0 := by
  have heq : EqOn bimodalTentPdf (fun _ ↦ (0 : ℝ)) (Set.uIcc (-1 : ℝ) b) := fun x hx ↦ by
    rw [Set.uIcc_of_le hb.1] at hx
    simp [bimodalTentPdf_apply, tent_eq_zero (x + 2) (Or.inr (by linarith [hx.1])),
      tent_eq_zero (x - 2) (Or.inl (by linarith [hx.2, hb.2]))]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

private theorem integral_bimodalTentPdf_one_three :
    ∫ x in (1 : ℝ)..3, bimodalTentPdf x = 1 / 2 := by
  have heq : EqOn bimodalTentPdf (fun x : ℝ ↦ 2⁻¹ * max 0 (1 - |x + (-2)|))
      (Set.uIcc (1 : ℝ) 3) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hx; dsimp only
    rw [bimodalTentPdf_apply, tent_eq_zero (x + 2) (Or.inr (by linarith [hx.1])),
      mul_zero, zero_add, sub_eq_add_neg x 2]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (f := fun u : ℝ ↦ max (0 : ℝ) (1 - |u|)) (-2)]
  norm_num [integral_unit_tent]

/-- Bimodal probability measure on `ℝ` with continuous density `bimodalTentPdf` and disconnected
support $[-3, -1] \cup [1, 3]$. -/
def bimodalTentMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (bimodalTentPdf x))
/-- Unfolding of `bimodalTentMeasure`. -/
theorem bimodalTentMeasure_def :
    bimodalTentMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (bimodalTentPdf x)) := rfl

/-- `bimodalTentMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBimodalTentMeasure :
    IsProbabilityMeasure bimodalTentMeasure where
  measure_univ := by
    rw [bimodalTentMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_bimodalTentPdf
        (ae_of_all _ bimodalTentPdf_nonneg),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦
        bimodalTentPdf_eq_zero_of_notMem hx),
      ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (continuous_bimodalTentPdf.intervalIntegrable (μ := volume) (-3) (-1))
      (continuous_bimodalTentPdf.intervalIntegrable (μ := volume) (-1) 3)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (continuous_bimodalTentPdf.intervalIntegrable (μ := volume) (-1) 1)
      (continuous_bimodalTentPdf.intervalIntegrable (μ := volume) 1 3)
    rw [← h1, ← h2, integral_bimodalTentPdf_neg_three_neg_one,
      integral_bimodalTentPdf_neg_one_one ⟨by norm_num, le_rfl⟩, integral_bimodalTentPdf_one_three]
    norm_num

/-- Named theorem witness that `bimodalTentMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bimodalTentMeasure : IsProbabilityMeasure bimodalTentMeasure :=
  inferInstance

/-- The cumulative distribution function of `bimodalTentMeasure` is continuous on `ℝ`. -/
theorem continuous_cdf_bimodalTentMeasure : Continuous (cdf bimodalTentMeasure) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity bimodalTentMeasure_def
      continuous_bimodalTentPdf.aemeasurable (ae_of_all _ bimodalTentPdf_nonneg)
      continuous_bimodalTentPdf.continuousAt).continuousAt

private theorem cdf_bimodalTentMeasure_neg_three : cdf bimodalTentMeasure (-3) = 0 := by
  rw [cdf_eq_real, bimodalTentMeasure_def, Measure.real, withDensity_apply _ measurableSet_Iic]
  have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Iic (-3 : ℝ))),
      ENNReal.ofReal (bimodalTentPdf x) = 0 := by
    rw [ae_restrict_iff' measurableSet_Iic]
    exact ae_of_all _ fun x hx ↦ by
      rw [bimodalTentPdf_eq_zero_of_notMem fun hmem ↦ by linarith [Set.mem_Iic.mp hx, hmem.1],
        ENNReal.ofReal_zero]
  rw [lintegral_congr_ae h_ae, lintegral_zero, ENNReal.toReal_zero]

/-- At $x = -1$, the cumulative distribution function of `bimodalTentMeasure` equals $1 / 2$. -/
theorem cdf_bimodalTentMeasure_neg_one : cdf bimodalTentMeasure (-1) = 1 / 2 := by
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity bimodalTentMeasure_def
    continuous_bimodalTentPdf.aemeasurable (ae_of_all _ bimodalTentPdf_nonneg) (-3) (-1)
  rwa [cdf_bimodalTentMeasure_neg_three, sub_zero,
    integral_bimodalTentPdf_neg_three_neg_one] at hsub

/-- At $x = 0$, the cumulative distribution function of `bimodalTentMeasure` equals $1 / 2$. -/
theorem cdf_bimodalTentMeasure_zero : cdf bimodalTentMeasure 0 = 1 / 2 := by
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity bimodalTentMeasure_def
    continuous_bimodalTentPdf.aemeasurable (ae_of_all _ bimodalTentPdf_nonneg) (-1) 0
  rw [cdf_bimodalTentMeasure_neg_one,
    integral_bimodalTentPdf_neg_one_one ⟨by norm_num, by norm_num⟩] at hsub
  linarith

/-- The population median (`γ = 1 / 2`) of `bimodalTentMeasure` is `-1`, the left endpoint of the
zero-density gap `[-1, 1]`. -/
theorem populationQuantile_bimodalTentMeasure_one_half :
    populationQuantile bimodalTentMeasure (1 / 2) = -1 := by
  let q := populationQuantile bimodalTentMeasure (1 / 2)
  refine le_antisymm ((populationQuantile_le_iff bimodalTentMeasure (by norm_num)
    (by norm_num)).mpr cdf_bimodalTentMeasure_neg_one.symm.le) ?_
  by_contra hlt; push Not at hlt
  have hcdf_q : cdf bimodalTentMeasure q = 1 / 2 :=
    cdf_populationQuantile bimodalTentMeasure continuous_cdf_bimodalTentMeasure
      (by norm_num) (by norm_num)
  let a : ℝ := max (-3) q
  have ha_lo : -3 ≤ a := le_max_left _ _
  have ha_lt : a < -1 := max_lt (by norm_num) hlt
  have hcdf_le : cdf bimodalTentMeasure q ≤ cdf bimodalTentMeasure a :=
    monotone_cdf bimodalTentMeasure (le_max_right _ _)
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity bimodalTentMeasure_def
    continuous_bimodalTentPdf.aemeasurable (ae_of_all _ bimodalTentPdf_nonneg) a (-1)
  have hpos : 0 < ∫ x in a..(-1), bimodalTentPdf x := by
    refine intervalIntegral.integral_pos ha_lt continuous_bimodalTentPdf.continuousOn
      (fun x _ ↦ bimodalTentPdf_nonneg x) ⟨(a - 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [bimodalTentPdf_apply]
    have habs : |(a - 1) / 2 + 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hmax : 0 < max (0 : ℝ) (1 - |(a - 1) / 2 + 2|) := lt_max_of_lt_right (by linarith)
    linarith [show 0 ≤ 2⁻¹ * max (0 : ℝ) (1 - |(a - 1) / 2 - 2|) by positivity]
  linarith [cdf_bimodalTentMeasure_neg_one]

/-- **Counterexample to almost-sure quantile convergence under disconnected support**: on the
canonical i.i.d. product space of `bimodalTentMeasure` (which has continuous PDF and continuous
CDF), the median sample quantile at `quantileLevel 1 0 = 1 / 2` fails to converge almost surely to
`populationQuantile (P.map (Y 0)) (quantileLevel 1 0)`. -/
theorem not_tendsto_sampleQuantile_ae_bimodalTentMeasure :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ bimodalTentMeasure)
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
      P.map (Y 0) = bimodalTentMeasure ∧
      Continuous bimodalTentPdf ∧ Continuous (cdf bimodalTentMeasure) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto
        (fun N : ℕ ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) (quantileLevel 1 0)) atTop
        (𝓝 (populationQuantile (P.map (Y 0)) (quantileLevel 1 0)))) := by
  intro P Y
  have h_indep : iIndepFun Y P := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have h_map (j : ℕ) : P.map (Y j) = bimodalTentMeasure :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bimodalTentMeasure) j
  have h_ident (j : ℕ) : IdentDistrib (Y j) (Y 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (h_map j).trans (h_map 0).symm⟩
  refine ⟨h_indep, h_ident, h_map 0, continuous_bimodalTentPdf,
    continuous_cdf_bimodalTentMeasure, fun h_ae ↦ ?_⟩
  have hγ : quantileLevel 1 0 = 1 / 2 := by rw [quantileLevel_apply]; norm_num
  rw [hγ, h_map 0, populationQuantile_bimodalTentMeasure_one_half] at h_ae
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) (1 / 2)
  have hS_meas (N : ℕ) : Measurable (S N) :=
    (measurable_sampleQuantile (1 / 2)).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hF_lim : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ ({ω' | 0 < S N ω'}).indicator (fun _ ↦ (1 : ℝ)) ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [h_ae] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with N hN
    exact (Set.indicator_of_notMem (not_lt.mpr hN.le) _).symm
  have h_int := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (measurable_const.indicator
      (measurableSet_Ioi.preimage (hS_meas N))).aestronglyMeasurable)
    (integrable_const 1) (fun N ↦ ae_of_all _ fun ω ↦ by by_cases h : 0 < S N ω <;> simp [h]) hF_lim
  simp only [integral_zero] at h_int
  have h_prob_S_zero : Tendsto (fun N ↦ P.real {ω | 0 < S N ω}) atTop (𝓝 0) :=
    h_int.congr fun N ↦ by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_Ioi.preimage (hS_meas N)),
        smul_eq_mul, mul_one]; rfl
  let U : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦
    Real.sqrt (N : ℝ) * (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) 0 - cdf (P.map (Y 0)) 0)
  have hU_prob_zero : Tendsto (fun N ↦ P.real {ω | U N ω ≤ -1}) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_prob_S_zero
    filter_upwards [eventually_ge_atTop 4] with N hN
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, U, h_map 0, cdf_bimodalTentMeasure_zero] at hω ⊢
    have hN_cast : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hN_pos : 0 < (N : ℝ) := by linarith
    have hsqrt_ge : 2 ≤ Real.sqrt (N : ℝ) :=
      (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg (N : ℝ))
    rw [← mul_assoc, Real.mul_self_sqrt hN_pos.le] at hmul
    have hfl : 0 < ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ ∧ ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ ≤ N :=
      ⟨Nat.floor_pos.mpr (by linarith), floor_mul_natCast_le (by norm_num) N⟩
    have hlt_div : tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) 0 <
        (⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * (N : ℝ))]
    exact lt_of_not_ge
      ((sampleQuantile_le_iff_tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) hfl 0).not.mpr hlt_div.not_ge)
  let v₀ : ℝ≥0 := empiricalCdfAsymptoticNNVar (P.map (Y 0)) 0
  have hv₀_ne : v₀ ≠ 0 := fun hv ↦ by
    have hcoe := congrArg NNReal.toReal hv
    simp only [v₀, coe_empiricalCdfAsymptoticNNVar, h_map 0, cdf_bimodalTentMeasure_zero,
      NNReal.coe_zero] at hcoe
    norm_num at hcoe
  have hclt := tendstoInDistribution_tsEmpiricalCdf P h_indep h_ident 0
  have : NullSingletonClass ((gaussianReal 0 v₀).map id) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal hv₀_ne
  have hcdf_lim := hclt.tendsto_cdf (-1)
  rw [Measure.map_id, show (fun N ↦ cdf (P.map (U N)) (-1)) = fun N ↦ P.real {ω | U N ω ≤ -1} from
    funext fun N ↦ Measure.cdf_map P (U N) (hclt.forall_aemeasurable N) (-1)] at hcdf_lim
  exact (TauCeti.Probability.cdf_gaussianReal_pos 0 hv₀_ne (-1)).ne
    (tendsto_nhds_unique hU_prob_zero hcdf_lim)

/-! ### Section 3.3: Univariate Delta Method, Inverse-CDF Derivative, and Inverse-CDF CLT -/

/-- **Univariate Delta Method at rate $N^b$ ($b > 0$)**: if $(N : \mathbb{R})^b * (X_N(\omega) - a)$
converges in distribution to `Z` and `HasDerivAt g g' a`, then
$(N : \mathbb{R})^b * (g(X_N(\omega)) - g(a))$ converges in distribution to `g' * Z`. -/
theorem tendstoInDistribution_pow_mul_sub_of_hasDerivAt {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {g : ℝ → ℝ} {a g' b : ℝ} (hb : 0 < b)
    (hXZ : TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ) ^ b * (X N ω - a)) atTop Z (fun _ ↦ P) P')
    (hgX : ∀ N, AEMeasurable (fun ω ↦ g (X N ω)) P) (hg : HasDerivAt g g' a) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ) ^ b * (g (X N ω) - g a))
      atTop (fun ω' ↦ g' * Z ω') (fun _ ↦ P) P' := by
  have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hdelta := TendstoInDistribution.smul_sub_of_hasFDerivAt
    (r := fun N : ℕ ↦ (N : ℝ) ^ b) (Y := X) (θ := a) hXZ hr hgX hg.hasFDerivAt
  have h_lim : (fun ω' ↦ (ContinuousLinearMap.toSpanSingleton ℝ g') (Z ω')) =
      fun ω' ↦ g' * Z ω' := by ext ω'; simp [mul_comm]
  simpa only [smul_eq_mul, h_lim] using hdelta

/-- **Gaussian Univariate Delta Method at rate $N^b$ ($b > 0$)**: if
$(N : \mathbb{R})^b * (X_N(\omega) - a) \xrightarrow{d} \mathcal{N}(0, v)$ and `HasDerivAt g g' a`,
then $(N : \mathbb{R})^b * (g(X_N(\omega)) - g(a)) \xrightarrow{d} \mathcal{N}(0, (g')^2 v)$. -/
theorem tendstoInDistribution_pow_mul_sub_gaussianReal_of_hasDerivAt
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {g : ℝ → ℝ} {a g' b : ℝ} {v : ℝ≥0} (hb : 0 < b)
    (hXZ : TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ) ^ b * (X N ω - a))
      atTop id (fun _ ↦ P) (gaussianReal 0 v))
    (hgX : ∀ N, AEMeasurable (fun ω ↦ g (X N ω)) P) (hg : HasDerivAt g g' a) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ) ^ b * (g (X N ω) - g a))
      atTop id (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg g') * v)) := by
  have hdelta := tendstoInDistribution_pow_mul_sub_of_hasDerivAt P (gaussianReal 0 v) hb hXZ hgX hg
  have hlaw : HasLaw (fun ω' : ℝ ↦ g' * ω')
      (gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg g') * v)) (gaussianReal 0 v) := by
    simpa only [mul_zero, id_eq] using gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v)) g'
  refine ⟨hdelta.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpm : (⟨(gaussianReal 0 v).map (fun ω' : ℝ ↦ g' * ω'), inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg g') * v)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans Measure.map_id.symm)
  exact hpm ▸ hdelta.tendsto

/-- **Gaussian Univariate Delta Method at rate $\sqrt{N}$ ($b = 1 / 2$)**. -/
theorem tendstoInDistribution_sqrt_mul_sub_gaussianReal_of_hasDerivAt
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {g : ℝ → ℝ} {a g' : ℝ} {v : ℝ≥0}
    (hXZ : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (X N ω - a))
      atTop id (fun _ ↦ P) (gaussianReal 0 v))
    (hgX : ∀ N, AEMeasurable (fun ω ↦ g (X N ω)) P) (hg : HasDerivAt g g' a) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) * (g (X N ω) - g a))
      atTop id (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg g') * v)) := by
  simp_rw [Real.sqrt_eq_rpow] at hXZ ⊢
  exact tendstoInDistribution_pow_mul_sub_gaussianReal_of_hasDerivAt P
    (by positivity : (0 : ℝ) < 1 / 2) hXZ hgX hg

/-- **Inverse-CDF Derivative Formula**: if $F(Q(z)) = z$ locally around $z_0$, `Q` is continuous at
$z_0$, and `HasDerivAt F f_t (Q z₀)` with `f_t ≠ 0`, then `HasDerivAt Q f_t⁻¹ z₀`. -/
theorem hasDerivAt_invCdf_of_hasDerivAt_cdf {F Q : ℝ → ℝ} {z₀ f_t : ℝ}
    (hQ_cont : ContinuousAt Q z₀) (hF_deriv : HasDerivAt F f_t (Q z₀))
    (hf_t : f_t ≠ 0) (hFQ : ∀ᶠ z in 𝓝 z₀, F (Q z) = z) : HasDerivAt Q f_t⁻¹ z₀ :=
  HasDerivAt.of_local_left_inverse hQ_cont hF_deriv hf_t hFQ

/-- If `HasStrictQuantileAt μ γ` holds at $\gamma \in (0, 1)$, then `populationQuantile μ` is
continuous at $\gamma$. -/
theorem continuousAt_populationQuantile_of_hasStrictQuantileAt (μ : Measure ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (h_strict : HasStrictQuantileAt μ γ) :
    ContinuousAt (populationQuantile μ) γ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let q := populationQuantile μ γ
  obtain ⟨h_lo, h_hi⟩ := h_strict (ε / 2) (half_pos hε)
  let δ := min (min γ (1 - γ)) (min (γ - cdf μ (q - ε / 2)) (cdf μ (q + ε / 2) - γ))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hγ.1 (sub_pos.mpr hγ.2)) (lt_min (sub_pos.mpr h_lo) (sub_pos.mpr h_hi))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz ⊢
  have hδ1 : δ ≤ γ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 - γ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ γ - cdf μ (q - ε / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ cdf μ (q + ε / 2) - γ := (min_le_right _ _).trans (min_le_right _ _)
  have hz0 : 0 < z := by linarith
  have hz1 : z < 1 := by linarith
  have h_gt : q - ε / 2 < populationQuantile μ z :=
    (lt_populationQuantile_iff μ hz0 hz1).mpr (by linarith)
  have h_le : populationQuantile μ z ≤ q + ε / 2 :=
    (populationQuantile_le_iff μ hz0 hz1).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- If `HasStrictQuantileAt μ γ` holds at $\gamma \in (0, 1)$ and `cdf μ x = γ`, then
`populationQuantile μ γ = x`. -/
theorem populationQuantile_eq_of_hasStrictQuantileAt (μ : Measure ℝ)
    {γ x : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (h_strict : HasStrictQuantileAt μ γ) (hx : cdf μ x = γ) :
    populationQuantile μ γ = x := by
  let q := populationQuantile μ γ
  refine le_antisymm ((populationQuantile_le_iff μ hγ.1 hγ.2).mpr hx.symm.le) ?_
  by_contra hlt; push Not at hlt; change q < x at hlt
  obtain ⟨_, h_hi⟩ := h_strict ((x - q) / 2) (by linarith)
  linarith [monotone_cdf μ (by linarith : q + (x - q) / 2 ≤ x)]

/-- **Derivative of `populationQuantile μ`**: if `cdf μ (populationQuantile μ z) = z` locally around
$\gamma \in (0, 1)$ and `HasDerivAt (cdf μ) f_q q` with `0 < f_q` and `cdf μ q = γ`, then
`HasDerivAt (populationQuantile μ) f_q⁻¹ γ`. -/
theorem hasDerivAt_populationQuantile (μ : Measure ℝ) {γ q f_q : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) (hderiv : HasDerivAt (cdf μ) f_q q) (hf_q : 0 < f_q)
    (hq : cdf μ q = γ) (h_inv : ∀ᶠ z in 𝓝 γ, cdf μ (populationQuantile μ z) = z) :
    HasDerivAt (populationQuantile μ) f_q⁻¹ γ := by
  have hq_eq : populationQuantile μ γ = q :=
    populationQuantile_eq_of_hasDerivAt_pos μ hγ hderiv hf_q hq
  have h_cont : ContinuousAt (populationQuantile μ) γ :=
    continuousAt_populationQuantile_of_hasStrictQuantileAt μ hγ
      (hasStrictQuantileAt_of_hasDerivAt_pos μ hγ hderiv hf_q hq)
  exact hasDerivAt_invCdf_of_hasDerivAt_cdf h_cont (hq_eq.symm ▸ hderiv) hf_q.ne' h_inv

/-- Asymptotic variance $F_\mu(x)(1 - F_\mu(x)) / f_x^2 \in \mathbb{R}_{\ge 0}$ of
$F_\theta^{-1}(F_N^{(\theta)}(x))$. -/
def invCdfEmpiricalAsymptoticNNVar (μ : Measure ℝ) (x f_x : ℝ) : ℝ≥0 :=
  ⟨cdf μ x * (1 - cdf μ x) / f_x ^ 2,
    div_nonneg (mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x))) (sq_nonneg f_x)⟩
/-- Unfolding of `invCdfEmpiricalAsymptoticNNVar`. -/
theorem invCdfEmpiricalAsymptoticNNVar_def (μ : Measure ℝ) (x f_x : ℝ) :
    invCdfEmpiricalAsymptoticNNVar μ x f_x =
      ⟨cdf μ x * (1 - cdf μ x) / f_x ^ 2,
        div_nonneg (mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x)))
          (sq_nonneg f_x)⟩ := rfl
/-- Coercion of `invCdfEmpiricalAsymptoticNNVar` to `ℝ`. -/
@[simp, grind =]
theorem coe_invCdfEmpiricalAsymptoticNNVar (μ : Measure ℝ) (x f_x : ℝ) :
    (invCdfEmpiricalAsymptoticNNVar μ x f_x : ℝ) = cdf μ x * (1 - cdf μ x) / f_x ^ 2 := rfl

/-- **Asymptotic Gaussian Distribution of $F_\theta^{-1}(F_N^{(\theta)}(x))$**:
$\sqrt{N}(Q(F_N(x)) - Q(F_{Y_0}(x))) \xrightarrow{d}
\mathcal{N}(0, F_{Y_0}(x)(1 - F_{Y_0}(x)) / f_x^2)$. -/
theorem tendstoInDistribution_invCdf_tsEmpiricalCdf (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {Q : ℝ → ℝ} {x f_x : ℝ} (hQ_meas : Measurable Q)
    (hQ_cont : ContinuousAt Q (cdf (P.map (Y 0)) x))
    (hF_deriv : HasDerivAt (cdf (P.map (Y 0))) f_x (Q (cdf (P.map (Y 0)) x))) (hf_x : f_x ≠ 0)
    (hFQ : ∀ᶠ z in 𝓝 (cdf (P.map (Y 0)) x), cdf (P.map (Y 0)) (Q z) = z) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (Q (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x) - Q (cdf (P.map (Y 0)) x)))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (invCdfEmpiricalAsymptoticNNVar (P.map (Y 0)) x f_x)) := by
  have hQ_deriv : HasDerivAt Q f_x⁻¹ (cdf (P.map (Y 0)) x) :=
    hasDerivAt_invCdf_of_hasDerivAt_cdf hQ_cont hF_deriv hf_x hFQ
  have hQ_aem (N : ℕ) :
      AEMeasurable (fun ω ↦ Q (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x)) P :=
    hQ_meas.comp_aemeasurable ((measurable_tsEmpiricalCdf x).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (h_ident j).aemeasurable_fst))
  have hdelta := tendstoInDistribution_sqrt_mul_sub_gaussianReal_of_hasDerivAt P
    (tendstoInDistribution_tsEmpiricalCdf P h_indep h_ident x) hQ_aem hQ_deriv
  have hv_eq : NNReal.mk ((f_x⁻¹) ^ 2) (sq_nonneg f_x⁻¹) *
      empiricalCdfAsymptoticNNVar (P.map (Y 0)) x =
      invCdfEmpiricalAsymptoticNNVar (P.map (Y 0)) x f_x := by
    apply NNReal.coe_injective; simp [div_eq_inv_mul, inv_pow]
  rwa [hv_eq] at hdelta

/-- Specialization of `tendstoInDistribution_invCdf_tsEmpiricalCdf` to
`populationQuantile (P.map (Y 0))`. -/
theorem tendstoInDistribution_populationQuantile_tsEmpiricalCdf
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {x f_x : ℝ} (hx : cdf (P.map (Y 0)) x ∈ Set.Ioo 0 1)
    (hF_deriv : HasDerivAt (cdf (P.map (Y 0))) f_x x) (hf_x : 0 < f_x)
    (h_inv : ∀ᶠ z in 𝓝 (cdf (P.map (Y 0)) x),
      cdf (P.map (Y 0)) (populationQuantile (P.map (Y 0)) z) = z) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (populationQuantile (P.map (Y 0)) (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x) -
        populationQuantile (P.map (Y 0)) (cdf (P.map (Y 0)) x)))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (invCdfEmpiricalAsymptoticNNVar (P.map (Y 0)) x f_x)) := by
  let μ := P.map (Y 0)
  have hq_eq : populationQuantile μ (cdf μ x) = x :=
    populationQuantile_eq_of_hasDerivAt_pos μ hx hF_deriv hf_x rfl
  have h_cont : ContinuousAt (populationQuantile μ) (cdf μ x) :=
    continuousAt_populationQuantile_of_hasStrictQuantileAt μ hx
      (hasStrictQuantileAt_of_hasDerivAt_pos μ hx hF_deriv hf_x rfl)
  exact tendstoInDistribution_invCdf_tsEmpiricalCdf P h_indep h_ident
    μ.measurable_quantile h_cont (hq_eq.symm ▸ hF_deriv) hf_x.ne' h_inv

/-- **Almost sure convergence of $y_{(\lfloor \gamma N \rfloor)} - F_\theta^{-1}(F_N(x))$ to $0$**
at $\gamma = F_{Y_0}(x) \in (0, 1)$. -/
theorem tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {x γ : ℝ} (hγ_eq : γ = cdf (P.map (Y 0)) x) (hγ : γ ∈ Set.Ioo 0 1)
    (h_strict : HasStrictQuantileAt (P.map (Y 0)) γ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) γ -
      populationQuantile (P.map (Y 0)) (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x))
      atTop (𝓝 0) := by
  have h_cont : ContinuousAt (populationQuantile (P.map (Y 0))) γ :=
    continuousAt_populationQuantile_of_hasStrictQuantileAt (P.map (Y 0)) hγ h_strict
  filter_upwards [tendsto_sampleQuantile_ae P h_indep h_ident hγ h_strict,
    tendsto_tsEmpiricalCdf_ae P h_indep h_ident x] with ω hω_q hω_f
  have h_comp : Tendsto (fun N : ℕ ↦ populationQuantile (P.map (Y 0))
      (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) x)) atTop
      (𝓝 (populationQuantile (P.map (Y 0)) γ)) :=
    h_cont.tendsto.comp (hγ_eq ▸ hω_f)
  simpa only [sub_self] using hω_q.sub h_comp

/-- **Almost sure convergence of
$y_{(\lfloor \gamma N \rfloor)} - F_\theta^{-1}(F_N(F_\theta^{-1}(\gamma)))$ to $0$**. -/
theorem tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_at_quantile_ae
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y P) (h_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (h_strict : HasStrictQuantileAt (P.map (Y 0)) γ)
    (h_cdf_q : cdf (P.map (Y 0)) (populationQuantile (P.map (Y 0)) γ) = γ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sampleQuantile (fun j : Fin N ↦ Y j ω) γ -
      populationQuantile (P.map (Y 0))
        (tsEmpiricalCdf (fun j : Fin N ↦ Y j ω) (populationQuantile (P.map (Y 0)) γ)))
      atTop (𝓝 0) :=
  tendsto_sampleQuantile_sub_invCdf_tsEmpiricalCdf_ae P h_indep h_ident h_cdf_q.symm hγ h_strict

end Papers.arxiv_2508_18201

end
