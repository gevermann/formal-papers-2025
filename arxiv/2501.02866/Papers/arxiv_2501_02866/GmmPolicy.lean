module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_02866.DensitySteering

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# GMM Steering Policies, Mixture Law Propagation, and PDF Approximation Error Bounds

Formalization of Section 4 (GMM Steering Policies) and Section 7 (Error Bounds on GMM
Approximations) from Balci and Bakolas, *Constrained Multi-Modal Density Control of Linear Systems
via Covariance Steering Theory* (`arXiv:2501.02866v1`) under standard Lean axioms:

1. **Randomized GMM steering policy class $\Pi_r$**: posterior responsibility weights
   `gmmPosteriorWeight`, row-stochastic transition matrices `IsRowStochastic`, mixture weights
   `gmmPolicyGamma`, and the randomized Markov control policy kernel `gmmPolicyKernel`.
2. **Exact joint mixture law, iterated expectations, and GMM invariance**: exact PDF denominator
   cancellation (`jointPolicyMeasure_gmmPolicyKernel`), finite second joint moment
   (`memLp_two_jointPolicyMeasure_gmmPolicyKernel`), iterated expectation decompositions for stage,
   terminal, and total quadratic costs, intermediate-time `(r * q)`-component GMM invariance
   (`stateLawAt_gmmPolicyKernel_eq_toMeasure`), terminal GMM steering
   (`terminalStateLaw_gmmPolicyKernel`), and unrestricted `(r * s)`-component re-indexing
   (`gmmTerminalMixtureReindexed`).
3. **PDF approximation error propagation and bounds**: exact Lebesgue density propagation
   (`terminalStateLaw_withDensity_eq_withDensity`), terminal PDF error decompositions
   (`terminalPdfError_eq_sum_gaussianPDF`, `terminalPdfError_eq_sum_posterior`), relative PDF
   error preservation (`abs_terminalPdfError_div_le`), and uniform PDF error bound
   (`abs_terminalPdfError_le`).

## Main declarations

- `Papers.arxiv_2501_02866.gmmPosteriorWeight`, `IsRowStochastic`, `gmmPolicyGamma`,
  `gmmPolicyKernel`, `isMarkovKernel_gmmPolicyKernel`.
- `Papers.arxiv_2501_02866.jointPolicyMeasure_gmmPolicyKernel`,
  `memLp_two_jointPolicyMeasure_gmmPolicyKernel`, `expectedTotalCost_gmmPolicyKernel`,
  `expectedStepCost_gmmPolicyKernel`, `expectedTerminalCost_gmmPolicyKernel`.
- `Papers.arxiv_2501_02866.gmmClosedLoopMat`, `gmmStateMixtureAt`,
  `stateLawAt_gmmPolicyKernel_eq_toMeasure`, `gmmTerminalMixtureReindexed`,
  `terminalStateLaw_gmmPolicyKernel_eq_reindexed`, `terminalStateLaw_gmmPolicyKernel`,
  `isHardGmmPolicyFeasible_gmmPolicyKernel`.
- `Papers.arxiv_2501_02866.gmmClosedLoopShift`, `gmmPreimagePoint`, `terminalTruePdf`,
  `initialPdfError`, `terminalPdfError`, `terminalStateLaw_withDensity_eq_withDensity`,
  `terminalPdfError_eq_sum_gaussianPDF`, `terminalPdfError_eq_sum_posterior`,
  `abs_terminalPdfError_div_le`, `abs_terminalPdfError_le`.

## Source correspondence

- `\eqref{eq:gmm-policy-definition}`, `\eqref{eq:gamma-def}`: `gmmPosteriorWeight`,
  `IsRowStochastic`, `gmmPolicyGamma`, `gmmPolicyKernel`, `isMarkovKernel_gmmPolicyKernel`.
- `\label{prop:gmm-steering-proposition}`,
  `\eqref{eq:prop-gmm-steer-eq1}`–`\eqref{eq:prop-gmm-steer-eq3}`:
  `jointPolicyMeasure_gmmPolicyKernel`, `terminalStateLaw_gmmPolicyKernel_of_pos_weight`,
  `terminalStateLaw_gmmPolicyKernel`, `isHardGmmPolicyFeasible_gmmPolicyKernel`.
- Section 4, Remark 3 (lines 594–600): `gmmStateMixtureAt`,
  `stateLawAt_gmmPolicyKernel_eq_toMeasure`, `gmmTerminalMixtureReindexed`,
  `terminalStateLaw_gmmPolicyKernel_eq_reindexed`.
- `\eqref{eq:nlp-hard-GMM-density-steering-objective}`,
  `\eqref{eq:nlp-step-cost-GMM-density-steering-constr}`:
  `integral_jointPolicyMeasure_gmmPolicyKernel`, `expectedTotalCost_gmmPolicyKernel`,
  `expectedStepCost_gmmPolicyKernel`, `expectedTerminalCost_gmmPolicyKernel`.
- `\eqref{eq:H_ij_def}`, `\eqref{eq:h_ij_def}`, `\eqref{eq:pdf-error-eq12}`,
  `\eqref{eq:en-ito-e0-3}`, `\eqref{eq:en-ito-e0-4}`: `gmmClosedLoopMat`, `gmmClosedLoopShift`,
  `gmmPreimagePoint`, `initialPdfError`, `terminalTruePdf`, `terminalPdfError`,
  `terminalStateLaw_withDensity_eq_withDensity`, `terminalPdfError_eq_sum_gaussianPDF`,
  `terminalPdfError_eq_sum_posterior`.
- `\label{prop:error-bound1}`, `\eqref{eq:eps-n-def}`:
  `abs_terminalPdfError_div_le`, `abs_terminalPdfError_le`.

## Formalization notes

None (intermediate proof steps on lines 581–583 and 1169–1180 write $\det(\mathbf{H}_{i,j}^{-1})$
without absolute value bars in Lebesgue change-of-variables formulas; using the exact Jacobian
$|\det(\mathbf{H}_{i,j}^{-1})| = \sqrt{\det(\Sigma_i^0)/\det(\Sigma_j^N)}$ and affine Gaussian
pushforwards establishes all proposition statements unconditionally as stated).
-/

@[expose] public section
noncomputable section

open Convexity MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2501_02866

/-! ### 1. Randomized GMM Steering Policy Class (`\eqref{eq:gmm-policy-definition}`) -/

section PolicyClass
variable {N n m r q : ℕ}

/-- Posterior responsibility weight
$\ell_i(x_0) = p_i \mathcal{N}(x_0; \bar{\mu}_i, \bar{\Sigma}_i) / p_{\mathrm{GMM}}(x_0)$ of the
`i`-th component of reference Gaussian mixture `gBar` at initial state `x₀`. -/
def gmmPosteriorWeight (gBar : GaussianMixture r n) (i : Fin r)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gBar.realWeights i *
    TauCeti.Probability.multivariateGaussianPDFReal (gBar.means i) (gBar.covs i) x₀ /
    gBar.pdfReal x₀
theorem gmmPosteriorWeight_def (gBar : GaussianMixture r n) (i : Fin r)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPosteriorWeight gBar i x₀ = gBar.realWeights i *
      TauCeti.Probability.multivariateGaussianPDFReal (gBar.means i) (gBar.covs i) x₀ /
      gBar.pdfReal x₀ := rfl

/-- Nonnegativity of `gmmPosteriorWeight`. -/
theorem gmmPosteriorWeight_nonneg (gBar : GaussianMixture r n) (i : Fin r)
    (x₀ : EuclideanSpace ℝ (Fin n)) : 0 ≤ gmmPosteriorWeight gBar i x₀ :=
  div_nonneg (mul_nonneg (gBar.isWeightVec_realWeights.nonneg i)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x₀)) (gBar.pdfReal_nonneg x₀)

/-- Multiplying `gmmPosteriorWeight gBar i x₀` by `gBar.pdfReal x₀` cancels the mixture PDF
denominator everywhere when `gBar.IsPosDef`. -/
theorem gmmPosteriorWeight_mul_pdfReal {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    (i : Fin r) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPosteriorWeight gBar i x₀ * gBar.pdfReal x₀ = gBar.realWeights i *
      TauCeti.Probability.multivariateGaussianPDFReal (gBar.means i) (gBar.covs i) x₀ :=
  div_mul_cancel₀ _ (GaussianMixture.pdfReal_pos hgBar x₀).ne'

/-- Posterior responsibility weights sum to `1` at every `x₀` when `gBar.IsPosDef`. -/
theorem sum_gmmPosteriorWeight {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin r, gmmPosteriorWeight gBar i x₀ = 1 := by
  simp only [gmmPosteriorWeight_def, ← Finset.sum_div]
  rw [← GaussianMixture.pdfReal_eq_sum hgBar x₀,
    div_self (GaussianMixture.pdfReal_pos hgBar x₀).ne']

/-- Upper bound `gmmPosteriorWeight gBar i x₀ ≤ 1` when `gBar.IsPosDef`. -/
theorem gmmPosteriorWeight_le_one {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    (i : Fin r) (x₀ : EuclideanSpace ℝ (Fin n)) : gmmPosteriorWeight gBar i x₀ ≤ 1 := by
  rw [← sum_gmmPosteriorWeight hgBar x₀]
  exact Finset.single_le_sum (fun k _ ↦ gmmPosteriorWeight_nonneg gBar k x₀) (Finset.mem_univ i)

/-- Measurability of `gmmPosteriorWeight gBar i`. -/
@[fun_prop]
theorem measurable_gmmPosteriorWeight (gBar : GaussianMixture r n) (i : Fin r) :
    Measurable (gmmPosteriorWeight gBar i) :=
  ((TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).const_mul _).div
    gBar.measurable_pdfReal

/-- Row-stochasticity predicate for a mode-transition matrix `lam : Matrix (Fin r) (Fin q) ℝ`:
nonnegative entries with each row summing to `1`. -/
def IsRowStochastic (lam : Matrix (Fin r) (Fin q) ℝ) : Prop :=
  (∀ i j, 0 ≤ lam i j) ∧ (∀ i, ∑ j, lam i j = 1)
theorem isRowStochastic_def (lam : Matrix (Fin r) (Fin q) ℝ) :
    IsRowStochastic lam = ((∀ i j, 0 ≤ lam i j) ∧ (∀ i, ∑ j, lam i j = 1)) := rfl
@[simp, grind =] theorem isRowStochastic_iff {lam : Matrix (Fin r) (Fin q) ℝ} :
    IsRowStochastic lam ↔ (∀ i j, 0 ≤ lam i j) ∧ (∀ i, ∑ j, lam i j = 1) := Iff.rfl

/-- Pushing a weight vector `g₀.realWeights` through a row-stochastic matrix `lam` produces a valid
weight vector on `Fin q`. -/
theorem isWeightVec_sum_mul_of_isRowStochastic (g₀ : GaussianMixture r n)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam) :
    IsWeightVec (fun j : Fin q ↦ ∑ i : Fin r, g₀.realWeights i * lam i j) := by
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j), ?_⟩
  rw [Finset.sum_comm]
  calc ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j
      = ∑ i : Fin r, g₀.realWeights i * ∑ j : Fin q, lam i j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin r, g₀.realWeights i := Finset.sum_congr rfl fun i _ ↦ by rw [hlam.2 i, mul_one]
    _ = 1 := g₀.isWeightVec_realWeights.sum_eq_one

/-- For row-stochastic `lam`, the joint weight matrix `p_i * \lambda_{i,j}` belongs to
`transportPolytope g₀.realWeights (fun j ↦ ∑ i, g₀.realWeights i * lam i j)`. -/
theorem mem_transportPolytope_of_isRowStochastic (g₀ : GaussianMixture r n)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam) :
    Matrix.of (fun i j ↦ g₀.realWeights i * lam i j) ∈
      transportPolytope g₀.realWeights (fun j ↦ ∑ i, g₀.realWeights i * lam i j) := by
  rw [mem_transportPolytope_iff]
  refine ⟨fun i j ↦ mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j),
    fun i ↦ ?_, fun _ ↦ by simp⟩
  simp only [Matrix.of_apply, ← Finset.mul_sum, hlam.2 i, mul_one]

/-- State-dependent mode selection probability $\gamma_{i,j}(x_0) = \lambda_{i,j} \ell_i(x_0)$. -/
def gmmPolicyGamma (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (i : Fin r) (j : Fin q) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam i j * gmmPosteriorWeight gBar i x₀
theorem gmmPolicyGamma_def (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (i : Fin r) (j : Fin q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPolicyGamma gBar lam i j x₀ = lam i j * gmmPosteriorWeight gBar i x₀ := rfl

/-- Nonnegativity of `gmmPolicyGamma` when `IsRowStochastic lam`. -/
theorem gmmPolicyGamma_nonneg (gBar : GaussianMixture r n) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (i : Fin r) (j : Fin q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gmmPolicyGamma gBar lam i j x₀ :=
  mul_nonneg (hlam.1 i j) (gmmPosteriorWeight_nonneg gBar i x₀)

/-- Exact denominator cancellation identity $\gamma_{i,j}(x_0) p_{\mathrm{GMM}}(x_0) =
p_i \lambda_{i,j} \mathcal{N}(x_0; \bar{\mu}_i, \bar{\Sigma}_i)$ for `gBar.IsPosDef`. -/
theorem gmmPolicyGamma_mul_pdfReal {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    (lam : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) (j : Fin q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPolicyGamma gBar lam i j x₀ * gBar.pdfReal x₀ = gBar.realWeights i * lam i j *
      TauCeti.Probability.multivariateGaussianPDFReal (gBar.means i) (gBar.covs i) x₀ := by
  rw [gmmPolicyGamma_def, mul_assoc, gmmPosteriorWeight_mul_pdfReal hgBar i x₀]; ring

/-- Total probability identity $\sum_{i,j} \gamma_{i,j}(x_0) = 1$ under `gBar.IsPosDef` and
`IsRowStochastic lam`. -/
theorem sum_gmmPolicyGamma {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin r, ∑ j : Fin q, gmmPolicyGamma gBar lam i j x₀ = 1 := by
  calc ∑ i : Fin r, ∑ j : Fin q, gmmPolicyGamma gBar lam i j x₀
      = ∑ i : Fin r, (∑ j : Fin q, lam i j) * gmmPosteriorWeight gBar i x₀ :=
          Finset.sum_congr rfl fun _ _ ↦ by simp only [gmmPolicyGamma_def, Finset.sum_mul]
    _ = ∑ i : Fin r, gmmPosteriorWeight gBar i x₀ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hlam.2 i, one_mul]
    _ = 1 := sum_gmmPosteriorWeight hgBar x₀

/-- Upper bound `gmmPolicyGamma gBar lam i j x₀ ≤ 1` under `gBar.IsPosDef` and
`IsRowStochastic lam`. -/
theorem gmmPolicyGamma_le_one {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (i : Fin r) (j : Fin q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPolicyGamma gBar lam i j x₀ ≤ 1 := by
  rw [← sum_gmmPolicyGamma hgBar hlam x₀]
  exact (Finset.single_le_sum (fun j' _ ↦ gmmPolicyGamma_nonneg gBar hlam i j' x₀)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ gmmPolicyGamma_nonneg gBar hlam i' j' x₀)
      (Finset.mem_univ i))

/-- Measurability of `gmmPolicyGamma gBar lam i j`. -/
@[fun_prop] theorem measurable_gmmPolicyGamma (gBar : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) (j : Fin q) :
    Measurable (gmmPolicyGamma gBar lam i j) :=
  (measurable_gmmPosteriorWeight gBar i).const_mul (lam i j)

private lemma continuous_branchControl (gBar : GaussianMixture r n)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (j : Fin q) :
    Continuous (fun x₀ ↦ uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) :=
  continuous_const.add ((L i j).toEuclideanLin.toContinuousLinearMap.continuous.comp
    (continuous_id.sub continuous_const))

private lemma continuous_branchPair (gBar : GaussianMixture r n)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (j : Fin q) :
    Continuous (fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))) :=
  continuous_id.prodMk (continuous_branchControl gBar uBar L i j)

/-- Randomized GMM steering policy Markov kernel sending initial state `x₀` to the discrete mixture
$\sum_{i,j} \gamma_{i,j}(x_0) \delta_{\bar{U}_{i,j} + L_{i,j}(x_0 - \bar{\mu}_i)}$ over stacked
horizon controls in `EuclideanSpace ℝ (Fin N × Fin m)`. -/
def gmmPolicyKernel (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)) where
  toFun x₀ := ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
    Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hval : (fun x₀ ↦ (∑ i : Fin r, ∑ j : Fin q,
          ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
            Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))) s) =
        fun x₀ ↦ ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) *
          s.indicator 1 (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) := by
      ext x₀; simp [Measure.dirac_apply' _ hs]
    rw [hval]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma gBar lam i j)).mul
        ((measurable_const.indicator hs).comp (continuous_branchControl gBar uBar L i j).measurable)
theorem gmmPolicyKernel_def (gBar : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    (gmmPolicyKernel gBar lam uBar L :
      EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin N × Fin m))) =
      fun x₀ ↦ ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
        Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) := rfl
@[simp, grind =] theorem gmmPolicyKernel_apply (gBar : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gmmPolicyKernel gBar lam uBar L x₀ = ∑ i : Fin r, ∑ j : Fin q,
      ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) •
        Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) := rfl

/-- When `gBar.IsPosDef` and `IsRowStochastic lam`, `gmmPolicyKernel gBar lam uBar L` is a genuine
Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
theorem isMarkovKernel_gmmPolicyKernel {gBar : GaussianMixture r n} (hgBar : gBar.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    ProbabilityTheory.IsMarkovKernel (gmmPolicyKernel gBar lam uBar L) := by
  refine ⟨fun x₀ ↦ ⟨?_⟩⟩
  simp only [gmmPolicyKernel_apply, _root_.sum_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hsum : ∑ i : Fin r, ∑ j : Fin q, ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) =
      ENNReal.ofReal (∑ i : Fin r, ∑ j : Fin q, gmmPolicyGamma gBar lam i j x₀) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ gmmPolicyGamma_nonneg gBar hlam i j x₀]
    exact Finset.sum_congr rfl fun i _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ gmmPolicyGamma_nonneg gBar hlam i j x₀).symm
  rw [hsum, sum_gmmPolicyGamma hgBar hlam x₀, ENNReal.ofReal_one]

end PolicyClass

/-! ### 2. Joint Law, Expectations, and Steering -/

section JointLawAndSteering
variable {N n m r q t s : ℕ}

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (v : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  dsimp only [Matrix.toEuclideanLin]; rw [Matrix.toLpLin_mul 2 2 2 A B]; rfl

/-- General `compProd` decomposition of `jointPolicyMeasure μ₀ (gmmPolicyKernel gBar lam uBar L)`
for any `SFinite` initial state measure `μ₀`, weighting `μ₀` by `gmmPolicyGamma gBar lam i j` and
pushing forward along each `(i, j)` affine control branch. -/
theorem jointPolicyMeasure_eq_sum_withDensity_map
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ₀] {gBar : GaussianMixture r n}
    (hgBar : gBar.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    jointPolicyMeasure μ₀ (gmmPolicyKernel gBar lam uBar L) = ∑ i : Fin r, ∑ j : Fin q,
      (μ₀.withDensity (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀))).map
        (fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))) := by
  have := isMarkovKernel_gmmPolicyKernel hgBar hlam uBar L
  ext A hA; rw [jointPolicyMeasure_def, Measure.compProd_apply hA]; simp only [_root_.sum_apply]
  have hbranch (i : Fin r) (j : Fin q) := (continuous_branchPair gBar uBar L i j).measurable
  have hker (x₀ : EuclideanSpace ℝ (Fin n)) :
      gmmPolicyKernel gBar lam uBar L x₀ (Prod.mk x₀ ⁻¹' A) = ∑ i : Fin r, ∑ j : Fin q,
        ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) *
          A.indicator 1 (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) := by
    simp only [gmmPolicyKernel_apply, _root_.sum_apply, _root_.smul_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left hA), smul_eq_mul]; rfl
  have hmeas_ij (i : Fin r) (j : Fin q) : Measurable (fun x₀ ↦
      ENNReal.ofReal (gmmPolicyGamma gBar lam i j x₀) *
        A.indicator 1 (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i))) :=
    (ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma gBar lam i j)).mul
      ((measurable_const.indicator hA).comp (hbranch i j))
  simp_rw [hker]
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [lintegral_finsetSum _ fun j _ ↦ hmeas_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_apply (hbranch i j) hA, withDensity_apply _ (hbranch i j hA),
    ← lintegral_indicator (hbranch i j hA)]
  refine lintegral_congr fun x₀ ↦ ?_
  have hx_iff : x₀ ∈ (fun x ↦ (x, uBar i j + (L i j).toEuclideanLin (x - gBar.means i))) ⁻¹' A ↔
      (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) ∈ A := Iff.rfl
  by_cases hx : (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - gBar.means i)) ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.mpr hx), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (hx ∘ hx_iff.mp), mul_zero]

/-- **Joint Mixture Decomposition Theorem**: when the policy reference GMM equals a
positive-definite initial GMM `g₀` (`hg₀ : g₀.IsPosDef`) and `IsRowStochastic lam`, the mixture PDF
denominator cancels everywhere and `jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L)`
is the exact `(r × q)` Gaussian mixture of affine graph pushforwards with weights
`g₀.realWeights i * lam i j`. -/
theorem jointPolicyMeasure_gmmPolicyKernel {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) = ∑ i : Fin r, ∑ j : Fin q,
      ENNReal.ofReal (g₀.realWeights i * lam i j) •
        (multivariateGaussian (g₀.means i) (g₀.covs i)).map
          (fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) := by
  rw [jointPolicyMeasure_eq_sum_withDensity_map g₀.toMeasure hg₀ hlam uBar L]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hg_meas : Measurable (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) :=
    ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma g₀ lam i j)
  have hwd : g₀.toMeasure.withDensity (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) =
      ENNReal.ofReal (g₀.realWeights i * lam i j) •
        multivariateGaussian (g₀.means i) (g₀.covs i) := by
    rw [GaussianMixture.toMeasure_eq_withDensity hg₀,
      ← withDensity_mul volume g₀.measurable_pdfENNReal hg_meas,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (hg₀ i) (g₀.means i),
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (.of_forall fun x₀ ↦ ?_)
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g₀.pdfENNReal_eq_ofReal x₀,
      TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (g₀.pdfReal_nonneg x₀), mul_comm (g₀.pdfReal x₀),
      gmmPolicyGamma_mul_pdfReal hg₀ lam i j x₀,
      ENNReal.ofReal_mul (mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j))]
  rw [hwd, Measure.map_smul _ (continuous_branchPair g₀ uBar L i j).measurable.aemeasurable]

/-- Joint simplex weights `p_i * \lambda_{i,j}` on `Fin r × Fin q` induced by `g₀` and
row-stochastic `lam`. -/
def gmmJointSimplex (g₀ : GaussianMixture r n) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) : StdSimplex ℝ≥0 (Fin r × Fin q) where
  weights := Finsupp.equivFunOnFinite.symm fun p ↦
    ⟨g₀.realWeights p.1 * lam p.1 p.2,
      mul_nonneg (g₀.isWeightVec_realWeights.nonneg p.1) (hlam.1 p.1 p.2)⟩
  nonneg _ := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, ← NNReal.coe_inj]; push_cast
    change ∑ p : Fin r × Fin q, g₀.realWeights p.1 * lam p.1 p.2 = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact (isWeightVec_sum_mul_of_isRowStochastic g₀ hlam).sum_eq_one
theorem gmmJointSimplex_def (g₀ : GaussianMixture r n) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) :
    (gmmJointSimplex g₀ hlam).weights = Finsupp.equivFunOnFinite.symm (fun p ↦
      ⟨g₀.realWeights p.1 * lam p.1 p.2,
        mul_nonneg (g₀.isWeightVec_realWeights.nonneg p.1) (hlam.1 p.1 p.2)⟩) := rfl
@[simp, grind =] theorem coe_gmmJointSimplex_weights (g₀ : GaussianMixture r n)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam) (p : Fin r × Fin q) :
    ((gmmJointSimplex g₀ hlam).weights p : ℝ) = g₀.realWeights p.1 * lam p.1 p.2 := rfl

private lemma jointPolicyMeasure_eq_finiteMixtureMeasure {g₀ : GaussianMixture r n}
    (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      TauCeti.Probability.finiteMixtureMeasure (gmmJointSimplex g₀ hlam) (fun p ↦
        (multivariateGaussian (g₀.means p.1) (g₀.covs p.1)).map
          (fun x₀ ↦ (x₀, uBar p.1 p.2 + (L p.1 p.2).toEuclideanLin (x₀ - g₀.means p.1)))) := by
  rw [jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L,
    TauCeti.Probability.finiteMixtureMeasure_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coe_gmmJointSimplex_weights g₀ hlam (i, j), ENNReal.ofReal_coe_nnreal]

private lemma memLp_two_map_branchPair (μi : EuclideanSpace ℝ (Fin n))
    (Si : Matrix (Fin n) (Fin n) ℝ) (uBarij : EuclideanSpace ℝ (Fin N × Fin m))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    MemLp id 2 ((multivariateGaussian μi Si).map
      (fun x₀ ↦ (x₀, uBarij + Lij.toEuclideanLin (x₀ - μi)))) := by
  have hcont : Continuous (fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      (x₀, uBarij + Lij.toEuclideanLin (x₀ - μi))) :=
    continuous_id.prodMk (continuous_const.add
      (Lij.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const)))
  rw [memLp_map_measure_iff aestronglyMeasurable_id hcont.measurable.aemeasurable]
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))
  let inr := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))
  have hx : MemLp id 2 (multivariateGaussian μi Si) := IsGaussian.memLp_two_id
  have hctrl : MemLp (fun x₀ ↦ uBarij + Lij.toEuclideanLin (x₀ - μi)) 2
      (multivariateGaussian μi Si) :=
    (memLp_const uBarij).add
      (Lij.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hx.sub (memLp_const μi)))
  have heq : (id ∘ fun x₀ ↦ (x₀, uBarij + Lij.toEuclideanLin (x₀ - μi))) =
      fun x₀ ↦ inl x₀ + inr (uBarij + Lij.toEuclideanLin (x₀ - μi)) := by
    ext x₀ <;> simp [inl, inr]
  rw [heq]; exact (inl.comp_memLp' hx).add (inr.comp_memLp' hctrl)

/-- Finite second joint moment `MemLp id 2` for `jointPolicyMeasure` under `gmmPolicyKernel`. -/
theorem memLp_two_jointPolicyMeasure_gmmPolicyKernel {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    MemLp id 2 (jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L)) := by
  rw [jointPolicyMeasure_eq_finiteMixtureMeasure hg₀ hlam uBar L]
  exact TauCeti.Probability.memLp_finiteMixtureMeasure fun ⟨i, j⟩ _ ↦
    memLp_two_map_branchPair (g₀.means i) (g₀.covs i) (uBar i j) (L i j)

/-- **Law of Iterated Expectations for `gmmPolicyKernel`**: for any integrable joint function `F`,
its expectation under `jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L)` decomposes
as the `p_i * \lambda_{i,j}`-weighted sum of single-Gaussian affine expectations. -/
theorem integral_jointPolicyMeasure_gmmPolicyKernel {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) → ℝ}
    (hF : Integrable F (jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L))) :
    ∫ p, F p ∂jointPolicyMeasure g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        ∫ x₀, F (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))
          ∂multivariateGaussian (g₀.means i) (g₀.covs i) := by
  rw [jointPolicyMeasure_eq_finiteMixtureMeasure hg₀ hlam uBar L] at hF ⊢
  rw [TauCeti.Probability.integral_finiteMixtureMeasure hF, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hw : 0 < (gmmJointSimplex g₀ hlam).weights (i, j)
  · have hint_ij := (TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mp hF) (i, j) hw
    rw [integral_map (continuous_branchPair g₀ uBar L i j).measurable.aemeasurable
      hint_ij.aestronglyMeasurable, coe_gmmJointSimplex_weights, smul_eq_mul]
  · have hw0 : (gmmJointSimplex g₀ hlam).weights (i, j) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hw)
    have hreal0 : g₀.realWeights i * lam i j = 0 := by
      rw [← coe_gmmJointSimplex_weights g₀ hlam (i, j), hw0, NNReal.coe_zero]
    rw [hw0, NNReal.coe_zero, zero_smul, hreal0, zero_mul]

/-- Expected total quadratic cost under `gmmPolicyKernel` decomposes into the weighted sum of
component Gaussian affine feedback expectations. -/
theorem expectedTotalCost_gmmPolicyKernel (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j * ∫ x₀, totalCost cost
        (stateTraj sys x₀
          (unstackControl (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))))
        (unstackControl (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)))
        ∂multivariateGaussian (g₀.means i) (g₀.covs i) := by
  have := isMarkovKernel_gmmPolicyKernel hg₀ hlam uBar L
  rw [expectedTotalCost_def]
  exact integral_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L
    (integrable_totalCost_of_memLp_two sys cost g₀.toMeasure _
      (memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L))

/-- Expected stage quadratic cost at step `k : Fin N` under `gmmPolicyKernel` decomposes into the
weighted sum of component Gaussian affine feedback stage expectations. -/
theorem expectedStepCost_gmmPolicyKernel (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin N) :
    expectedStepCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j * ∫ x₀, stepCost cost k
        (stateTraj sys x₀
          (unstackControl (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) k.castSucc)
        (unstackControl (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)) k)
        ∂multivariateGaussian (g₀.means i) (g₀.covs i) := by
  have := isMarkovKernel_gmmPolicyKernel hg₀ hlam uBar L; rw [expectedStepCost_def]
  exact integral_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L
    (integrable_stepCost_of_memLp_two sys cost g₀.toMeasure _
      (memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L) k)

/-- Expected terminal quadratic cost under `gmmPolicyKernel` decomposes into the weighted sum of
component Gaussian affine feedback terminal expectations. -/
theorem expectedTerminalCost_gmmPolicyKernel (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    expectedTerminalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j * ∫ x₀, terminalCost cost
        (stateTraj sys x₀
          (unstackControl (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) (Fin.last N))
        ∂multivariateGaussian (g₀.means i) (g₀.covs i) := by
  have := isMarkovKernel_gmmPolicyKernel hg₀ hlam uBar L; rw [expectedTerminalCost_def]
  exact integral_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L
    (integrable_terminalCost_of_memLp_two sys cost g₀.toMeasure _
      (memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L))

private lemma jointPolicyMeasure_eq_map_of_dirac (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [SFinite μ] (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N × Fin m))
    (hg : Continuous g)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] (hπ : ∀ x₀, π x₀ = Measure.dirac (g x₀)) :
    jointPolicyMeasure μ π = μ.map (fun x₀ ↦ (x₀, g x₀)) := by
  have hpair : Measurable (fun x₀ ↦ (x₀, g x₀)) := (continuous_id.prodMk hg).measurable
  ext A hA; rw [jointPolicyMeasure_def, Measure.compProd_apply hA, Measure.map_apply hpair hA]
  have h1 (x₀ : EuclideanSpace ℝ (Fin n)) :
      π x₀ (Prod.mk x₀ ⁻¹' A) = ((fun x ↦ (x, g x)) ⁻¹' A).indicator 1 x₀ := by
    rw [hπ x₀, Measure.dirac_apply' _ (measurable_prodMk_left hA)]; rfl
  simp_rw [h1, lintegral_indicator (hpair hA), Pi.one_apply, lintegral_one,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- Bridge from `expectedTotalCost_gmmPolicyKernel` to any family of deterministic Markov kernels
`π i j` realizing the `(i, j)` affine control branches. -/
theorem expectedTotalCost_gmmPolicyKernel_eq_sum_kernel (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (π : Fin r → Fin q →
      ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [∀ i j, ProbabilityTheory.IsMarkovKernel (π i j)]
    (hπ : ∀ i j x₀,
      π i j x₀ = Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) :
    expectedTotalCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        expectedTotalCost sys cost (multivariateGaussian (g₀.means i) (g₀.covs i)) (π i j) := by
  rw [expectedTotalCost_gmmPolicyKernel sys cost hg₀ hlam uBar L]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hmap := jointPolicyMeasure_eq_map_of_dirac (multivariateGaussian (g₀.means i) (g₀.covs i)) _
    (continuous_branchControl g₀ uBar L i j) (π i j) (hπ i j)
  have hLp : MemLp id 2
      (jointPolicyMeasure (multivariateGaussian (g₀.means i) (g₀.covs i)) (π i j)) := by
    rw [hmap]; exact memLp_two_map_branchPair (g₀.means i) (g₀.covs i) (uBar i j) (L i j)
  have hint := integrable_totalCost_of_memLp_two sys cost _ (π i j) hLp; rw [hmap] at hint
  rw [expectedTotalCost_def, hmap, integral_map
    (continuous_branchPair g₀ uBar L i j).measurable.aemeasurable hint.aestronglyMeasurable]

/-- Bridge from `expectedStepCost_gmmPolicyKernel` to any family of deterministic Markov kernels
`π i j` realizing the `(i, j)` affine control branches. -/
theorem expectedStepCost_gmmPolicyKernel_eq_sum_kernel (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (π : Fin r → Fin q →
      ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [∀ i j, ProbabilityTheory.IsMarkovKernel (π i j)]
    (hπ : ∀ i j x₀,
      π i j x₀ = Measure.dirac (uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) (k : Fin N) :
    expectedStepCost sys cost g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k =
      ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
        expectedStepCost sys cost (multivariateGaussian (g₀.means i) (g₀.covs i)) (π i j) k := by
  rw [expectedStepCost_gmmPolicyKernel sys cost hg₀ hlam uBar L k]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hmap := jointPolicyMeasure_eq_map_of_dirac (multivariateGaussian (g₀.means i) (g₀.covs i)) _
    (continuous_branchControl g₀ uBar L i j) (π i j) (hπ i j)
  have hLp : MemLp id 2
      (jointPolicyMeasure (multivariateGaussian (g₀.means i) (g₀.covs i)) (π i j)) := by
    rw [hmap]; exact memLp_two_map_branchPair (g₀.means i) (g₀.covs i) (uBar i j) (L i j)
  have hint := integrable_stepCost_of_memLp_two sys cost _ (π i j) hLp k; rw [hmap] at hint
  rw [expectedStepCost_def, hmap, integral_map
    (continuous_branchPair g₀ uBar L i j).measurable.aemeasurable hint.aestronglyMeasurable]

/-- Closed-loop terminal state transition matrix
$\mathbf{H}_{i,j} = \Phi_{N,0} + \mathbf{B_N} \mathbf{L}_{i,j} \in \mathbb{R}^{n \times n}$. -/
def gmmClosedLoopMat (sys : LinearDynamics N n m)
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stateTransition sys N 0 + bnMat sys * Lij
theorem gmmClosedLoopMat_def (sys : LinearDynamics N n m)
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmClosedLoopMat sys Lij = stateTransition sys N 0 + bnMat sys * Lij := rfl

/-- Closed-loop state transition matrix
$\Phi_{k,0} + \mathbf{P}_k^x \mathbf{H_u} \mathbf{L}_{i,j}$ at step `k : Fin (N + 1)`. -/
def gmmStepClosedLoopMat (sys : LinearDynamics N n m) (k : Fin (N + 1))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stateTransition sys k.val 0 + projState N n k * huMat sys * Lij
theorem gmmStepClosedLoopMat_def (sys : LinearDynamics N n m) (k : Fin (N + 1))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmStepClosedLoopMat sys k Lij =
      stateTransition sys k.val 0 + projState N n k * huMat sys * Lij := rfl
@[simp, grind =]
theorem gmmStepClosedLoopMat_last (sys : LinearDynamics N n m)
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmStepClosedLoopMat sys (Fin.last N) Lij = gmmClosedLoopMat sys Lij := by
  rw [gmmStepClosedLoopMat_def, Fin.val_last, projState_last_mul_huMat, gmmClosedLoopMat_def]

private lemma stateTraj_unstackControl_affine (sys : LinearDynamics N n m)
    (μi : EuclideanSpace ℝ (Fin n)) (uBarij : EuclideanSpace ℝ (Fin N × Fin m))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin (N + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    stateTraj sys x₀ (unstackControl (uBarij + Lij.toEuclideanLin (x₀ - μi))) k =
      (gmmStepClosedLoopMat sys k Lij).toEuclideanLin x₀ +
        (projState N n k * huMat sys).toEuclideanLin (uBarij - Lij.toEuclideanLin μi) := by
  have h1 := congrArg (projState N n k).toEuclideanLin
    (stackState_stateTraj sys x₀ (unstackControl (uBarij + Lij.toEuclideanLin (x₀ - μi))))
  rw [toEuclideanLin_projState_stackState, stackControl_unstackControl, map_add,
    ← toEuclideanLin_mul_apply, projState_mul_gammaMat, ← toEuclideanLin_mul_apply] at h1
  rw [h1, gmmStepClosedLoopMat_def, (Matrix.toEuclideanLin).map_add, LinearMap.add_apply,
    toEuclideanLin_mul_apply (projState N n k * huMat sys) Lij, map_add, map_sub, map_sub,
    map_sub]; abel

private lemma gmmStepClosedLoopMat_mean_add (sys : LinearDynamics N n m)
    (μi : EuclideanSpace ℝ (Fin n)) (uBarij : EuclideanSpace ℝ (Fin N × Fin m))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin (N + 1)) :
    (gmmStepClosedLoopMat sys k Lij).toEuclideanLin μi +
        (projState N n k * huMat sys).toEuclideanLin (uBarij - Lij.toEuclideanLin μi) =
      stateTraj sys μi (unstackControl uBarij) k := by
  simpa [sub_self, map_zero, add_zero] using
    (stateTraj_unstackControl_affine sys μi uBarij Lij k μi).symm

/-- Exact `(r * q)`-component `GaussianMixture (r * q) n` representing the state distribution at
any time step `k : Fin (N + 1)` under `gmmPolicyKernel g₀ lam uBar L`, indexed via
`finProdFinEquiv : Fin r × Fin q ≃ Fin (r * q)`. -/
def gmmStateMixtureAt (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin (N + 1)) :
    GaussianMixture (r * q) n where
  weights := (gmmJointSimplex g₀ hlam).map finProdFinEquiv
  means idx := stateTraj sys (g₀.means (finProdFinEquiv.symm idx).1)
    (unstackControl (uBar (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) k
  covs idx :=
    let p := finProdFinEquiv.symm idx
    gmmStepClosedLoopMat sys k (L p.1 p.2) * g₀.covs p.1 * (gmmStepClosedLoopMat sys k (L p.1 p.2))ᵀ
  posSemidef idx := by
    let p := finProdFinEquiv.symm idx
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (g₀.posSemidef p.1).mul_mul_conjTranspose_same (gmmStepClosedLoopMat sys k (L p.1 p.2))

theorem gmmStateMixtureAt_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin (N + 1)) :
    (gmmStateMixtureAt sys g₀ lam hlam uBar L k).means =
      fun idx ↦ stateTraj sys (g₀.means (finProdFinEquiv.symm idx).1)
        (unstackControl (uBar (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) k := rfl

/-- **Intermediate-Time GMM Invariance**: at every step `k : Fin (N + 1)`, the state law
`stateLawAt sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k` is the exact `(r * q)`-component
Gaussian mixture `(gmmStateMixtureAt sys g₀ lam hlam uBar L k).toMeasure`. -/
theorem stateLawAt_gmmPolicyKernel_eq_toMeasure (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ) (k : Fin (N + 1)) :
    stateLawAt sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) k =
      (gmmStateMixtureAt sys g₀ lam hlam uBar L k).toMeasure := by
  have hstep_meas : Measurable (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      stateTraj sys p.1 (unstackControl p.2) k) :=
    ((continuous_stateTraj_apply sys k).comp
      (continuous_fst.prodMk (continuous_unstackControl.comp continuous_snd))).measurable
  have hpush (i : Fin r) (j : Fin q) :
      ((multivariateGaussian (g₀.means i) (g₀.covs i)).map
        (fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)))).map
        (fun p ↦ stateTraj sys p.1 (unstackControl p.2) k) =
      multivariateGaussian (stateTraj sys (g₀.means i) (unstackControl (uBar i j)) k)
        (gmmStepClosedLoopMat sys k (L i j) * g₀.covs i *
          (gmmStepClosedLoopMat sys k (L i j))ᵀ) := by
    rw [Measure.map_map hstep_meas (continuous_branchPair g₀ uBar L i j).measurable]
    have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
          stateTraj sys p.1 (unstackControl p.2) k) ∘
        fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) =
        fun x₀ ↦ (gmmStepClosedLoopMat sys k (L i j)).toEuclideanLin x₀ +
          (projState N n k * huMat sys).toEuclideanLin
            (uBar i j - (L i j).toEuclideanLin (g₀.means i)) := by
      ext x₀ i'
      exact congrArg (fun v ↦ v.ofLp i')
        (stateTraj_unstackControl_affine sys (g₀.means i) (uBar i j) (L i j) k x₀)
    rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian (g₀.means i) (g₀.posSemidef i),
      gmmStepClosedLoopMat_mean_add]
  ext A hA
  rw [stateLawAt_def, jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L,
    Measure.map_apply hstep_meas hA]; simp only [_root_.sum_apply, _root_.smul_apply]
  simp_rw [← Measure.map_apply hstep_meas hA, hpush]
  rw [GaussianMixture.toMeasure_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  simp only [_root_.sum_apply, _root_.smul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [gmmStateMixtureAt]
  rw [StdSimplex.weights_map_apply_of_injective finProdFinEquiv.injective,
    finProdFinEquiv.symm_apply_apply, ← coe_gmmJointSimplex_weights g₀ hlam (i, j),
    ENNReal.ofReal_coe_nnreal]

/-- Re-indexed `(r * s)`-component terminal `GaussianMixture (r * s) n` for arbitrary unconstrained
policy parameters `(uBar i ℓ, L i ℓ)` (`i : Fin r`, `ℓ : Fin s`), sending `(i, ℓ)` to index
`finProdFinEquiv (i, ℓ)` (value `i * s + ℓ`). -/
def gmmTerminalMixtureReindexed (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) : GaussianMixture (r * s) n :=
  gmmStateMixtureAt sys g₀ lam hlam uBar L (Fin.last N)
theorem gmmTerminalMixtureReindexed_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L =
      gmmStateMixtureAt sys g₀ lam hlam uBar L (Fin.last N) := rfl
@[simp, grind =] theorem coe_gmmTerminalMixtureReindexed_weights (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (ℓ : Fin s) :
    (((gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).weights.weights
      (finProdFinEquiv (i, ℓ)) : ℝ≥0) : ℝ) = g₀.realWeights i * lam i ℓ := by
  dsimp only [gmmTerminalMixtureReindexed, gmmStateMixtureAt]
  rw [StdSimplex.weights_map_apply_of_injective finProdFinEquiv.injective,
    coe_gmmJointSimplex_weights]
theorem gmmTerminalMixtureReindexed_realWeights (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (ℓ : Fin s) :
    (gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).realWeights (finProdFinEquiv (i, ℓ)) =
      g₀.realWeights i * lam i ℓ := by
  rw [GaussianMixture.realWeights_apply, coe_gmmTerminalMixtureReindexed_weights]
@[simp, grind =] theorem gmmTerminalMixtureReindexed_means (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (ℓ : Fin s) :
    (gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).means (finProdFinEquiv (i, ℓ)) =
      (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i ℓ) := by
  dsimp only [gmmTerminalMixtureReindexed, gmmStateMixtureAt]
  rw [finProdFinEquiv.symm_apply_apply, stateTraj_last, stackControl_unstackControl]
@[simp, grind =] theorem gmmTerminalMixtureReindexed_covs (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin s) ℝ) (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) (i : Fin r) (ℓ : Fin s) :
    (gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).covs (finProdFinEquiv (i, ℓ)) =
      gmmClosedLoopMat sys (L i ℓ) * g₀.covs i * (gmmClosedLoopMat sys (L i ℓ))ᵀ := by
  dsimp only [gmmTerminalMixtureReindexed, gmmStateMixtureAt]
  rw [finProdFinEquiv.symm_apply_apply, gmmStepClosedLoopMat_last]

/-- For arbitrary unconstrained parameters `(uBar i ℓ, L i ℓ)` (`i : Fin r`, `ℓ : Fin s`), the
terminal state distribution equals `(gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).toMeasure`
with `r * s` Gaussian components. -/
theorem terminalStateLaw_gmmPolicyKernel_eq_reindexed (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin s) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin s → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin s → Matrix (Fin N × Fin m) (Fin n) ℝ) :
    terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) =
      (gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).toMeasure := by
  rw [terminalStateLaw_def, gmmTerminalMixtureReindexed_def,
    stateLawAt_gmmPolicyKernel_eq_toMeasure sys hg₀ hlam uBar L (Fin.last N)]

/-- Support-refined terminal GMM steering: when the mean and covariance matching conditions hold
for every active pair `(i, j)` with `0 < g₀.realWeights i * lam i j`, `gmmPolicyKernel` steers
`g₀.toMeasure` to `gf.toMeasure`. -/
theorem terminalStateLaw_gmmPolicyKernel_of_pos_weight (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gf : GaussianMixture t n}
    {lam : Matrix (Fin r) (Fin t) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin t, gf.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin t, 0 < g₀.realWeights i * lam i j →
      gf.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin t, 0 < g₀.realWeights i * lam i j →
      gf.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) :
    terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) = gf.toMeasure := by
  rw [terminalStateLaw_gmmPolicyKernel_eq_reindexed sys hg₀ hlam uBar L,
    GaussianMixture.toMeasure_def, GaussianMixture.toMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (i : Fin r) :
      (((gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).weights.weights
          (finProdFinEquiv (i, j)) : ℝ≥0∞) •
        multivariateGaussian
          ((gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).means (finProdFinEquiv (i, j)))
          ((gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).covs (finProdFinEquiv (i, j)))) =
      ENNReal.ofReal (g₀.realWeights i * lam i j) •
        multivariateGaussian (gf.means j) (gf.covs j) := by
    have hw_nn := mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j)
    have hw_coe : ((gmmTerminalMixtureReindexed sys g₀ lam hlam uBar L).weights.weights
        (finProdFinEquiv (i, j)) : ℝ≥0∞) = ENNReal.ofReal (g₀.realWeights i * lam i j) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal
        (gmmTerminalMixtureReindexed_realWeights sys g₀ lam hlam uBar L i j)
    rw [hw_coe]; rcases hw_nn.eq_or_lt with hw0 | hwpos
    · rw [← hw0, ENNReal.ofReal_zero, zero_smul, zero_smul]
    · rw [gmmTerminalMixtureReindexed_means, gmmTerminalMixtureReindexed_covs,
        ← hmeans i j hwpos, ← hcovs i j hwpos]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j),
    ← hweights j, GaussianMixture.realWeights_apply, ENNReal.ofReal_coe_nnreal]

/-- **Terminal GMM Steering Theorem**: when `g₀.IsPosDef`, `IsRowStochastic lam`, and the terminal
weights, means, and covariances of `gf` satisfy the componentwise affine-feedback steering
equations, `gmmPolicyKernel g₀ lam uBar L` steers `g₀.toMeasure` to `gf.toMeasure`. -/
theorem terminalStateLaw_gmmPolicyKernel (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gf : GaussianMixture t n}
    {lam : Matrix (Fin r) (Fin t) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin t, gf.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin t,
      gf.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin t,
      gf.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) :
    terminalStateLaw sys g₀.toMeasure (gmmPolicyKernel g₀ lam uBar L) = gf.toMeasure :=
  terminalStateLaw_gmmPolicyKernel_of_pos_weight sys hg₀ hlam uBar L hweights
    (fun i j _ ↦ hmeans i j) (fun i j _ ↦ hcovs i j)

/-- Feasibility of `gmmPolicyKernel g₀ lam uBar L` for `IsHardGmmPolicyFeasible` whenever the
componentwise GMM steering equations hold. -/
theorem isHardGmmPolicyFeasible_gmmPolicyKernel (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gd : GaussianMixture t n}
    {lam : Matrix (Fin r) (Fin t) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin t → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin t → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin t, gd.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin t,
      gd.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin t,
      gd.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ) :
    IsHardGmmPolicyFeasible sys g₀ gd (gmmPolicyKernel g₀ lam uBar L) :=
  ⟨isMarkovKernel_gmmPolicyKernel hg₀ hlam uBar L,
    memLp_two_jointPolicyMeasure_gmmPolicyKernel hg₀ hlam uBar L,
    terminalStateLaw_gmmPolicyKernel sys hg₀ hlam uBar L hweights hmeans hcovs⟩

end JointLawAndSteering

/-! ### 3. PDF Error Bounds (`\label{prop:error-bound1}`–`\label{prop:error-bound2}`) -/

section PdfErrorBounds
variable {N n m r q : ℕ}

/-- Closed-loop terminal affine shift vector $h_{i,j} =
\mathbf{B_N}(\mathbf{L}_{i,j} \mu_i^0 - \bar{\mathbf{U}}_{i,j}) \in \mathbb{R}^n$ such that
$x_N = \mathbf{H}_{i,j} x_0 - h_{i,j}$ along branch `(i, j)`. -/
def gmmClosedLoopShift (sys : LinearDynamics N n m) (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (bnMat sys).toEuclideanLin (Lij.toEuclideanLin μi - uBarij)
theorem gmmClosedLoopShift_def (sys : LinearDynamics N n m) (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    gmmClosedLoopShift sys μi uBarij Lij =
      (bnMat sys).toEuclideanLin (Lij.toEuclideanLin μi - uBarij) := rfl

/-- Terminal branch state identity $\Phi_{N,0} x_0 + \mathbf{B_N}(\bar{\mathbf{U}}_{i,j} +
\mathbf{L}_{i,j}(x_0 - \mu_i^0)) = \mathbf{H}_{i,j} x_0 - h_{i,j}$. -/
theorem terminalBranch_eq_sub_shift (sys : LinearDynamics N n m) (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (stateTransition sys N 0).toEuclideanLin x₀ +
        (bnMat sys).toEuclideanLin (uBarij + Lij.toEuclideanLin (x₀ - μi)) =
      (gmmClosedLoopMat sys Lij).toEuclideanLin x₀ - gmmClosedLoopShift sys μi uBarij Lij := by
  rw [gmmClosedLoopMat_def, gmmClosedLoopShift_def, (Matrix.toEuclideanLin).map_add,
    LinearMap.add_apply, toEuclideanLin_mul_apply (bnMat sys) Lij, map_add, map_sub, map_sub,
    map_sub]; abel

/-- Preimage initial state $z_{i,j}(x') = \mathbf{H}_{i,j}^{-1}(x' + h_{i,j}) \in \mathbb{R}^n$
mapping terminal point `x'` back to initial state space along branch `(i, j)`. -/
def gmmPreimagePoint (sys : LinearDynamics N n m) (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (gmmClosedLoopMat sys Lij)⁻¹.toEuclideanLin (x' + gmmClosedLoopShift sys μi uBarij Lij)
theorem gmmPreimagePoint_def (sys : LinearDynamics N n m) (μi : EuclideanSpace ℝ (Fin n))
    (uBarij : EuclideanSpace ℝ (Fin N × Fin m)) (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) :
    gmmPreimagePoint sys μi uBarij Lij x' =
      (gmmClosedLoopMat sys Lij)⁻¹.toEuclideanLin (x' + gmmClosedLoopShift sys μi uBarij Lij) := rfl

/-- Continuity of `gmmPreimagePoint sys μi uBarij Lij`. -/
@[fun_prop] theorem continuous_gmmPreimagePoint (sys : LinearDynamics N n m)
    (μi : EuclideanSpace ℝ (Fin n)) (uBarij : EuclideanSpace ℝ (Fin N × Fin m))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ) :
    Continuous (gmmPreimagePoint sys μi uBarij Lij) :=
  (gmmClosedLoopMat sys Lij)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
    (continuous_id.add continuous_const)

/-- Nonsingularity of `H` whenever `H * S₀ * Hᵀ` is strictly positive definite. -/
theorem det_ne_zero_of_posDef_mul_transpose {S₀ S₁ H : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hcov : S₁ = H * S₀ * Hᵀ) : H.det ≠ 0 := by
  intro h0; have hdet := hS₁.det_pos
  rw [hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
  exact lt_irrefl 0 hdet

/-- Exact Jacobian identity $|\det(\mathbf{H}^{-1})| = \sqrt{\det(\Sigma_0) / \det(\Sigma_N)}$
whenever $\Sigma_N = \mathbf{H} \Sigma_0 \mathbf{H}^\top$ with $\Sigma_0, \Sigma_N \succ 0$
(holding regardless of the sign of $\det(\mathbf{H})$). -/
theorem abs_det_inv_eq_sqrt_det_div {S₀ S₁ H : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hcov : S₁ = H * S₀ * Hᵀ) :
    |H⁻¹.det| = Real.sqrt (S₀.det / S₁.det) := by
  have hH_ne : H.det ≠ 0 := det_ne_zero_of_posDef_mul_transpose hS₁ hcov
  have hmul : H.det * H⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH_ne), Matrix.det_one]
  have hquot : S₀.det / S₁.det = (H.det)⁻¹ ^ 2 := by
    rw [hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    field_simp [hS₀.det_pos.ne', hH_ne]
  rw [eq_inv_of_mul_eq_one_right hmul, hquot, Real.sqrt_sq_eq_abs]

/-- Pointwise Gaussian density pushforward identity
$\mathcal{N}(z_{i,j}(x'); \mu_i^0, \Sigma_i^0) |\det(\mathbf{H}_{i,j}^{-1})| =
\mathcal{N}(x'; \mu_j^N, \Sigma_j^N)$ for positive-definite covariances satisfying
$\Sigma_j^N = \mathbf{H}_{i,j} \Sigma_i^0 \mathbf{H}_{i,j}^\top$. -/
theorem multivariateGaussianPDFReal_gmmPreimagePoint_mul_abs_det (sys : LinearDynamics N n m)
    (μ₀ μN : EuclideanSpace ℝ (Fin n)) {S₀ SN : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hSN : SN.PosDef) (uBarij : EuclideanSpace ℝ (Fin N × Fin m))
    (Lij : Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hmean : μN = (stateTransition sys N 0).toEuclideanLin μ₀ + (bnMat sys).toEuclideanLin uBarij)
    (hcov : SN = gmmClosedLoopMat sys Lij * S₀ * (gmmClosedLoopMat sys Lij)ᵀ)
    (x' : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀
        (gmmPreimagePoint sys μ₀ uBarij Lij x') * |(gmmClosedLoopMat sys Lij)⁻¹.det| =
      TauCeti.Probability.multivariateGaussianPDFReal μN SN x' := by
  set H := gmmClosedLoopMat sys Lij
  have hH_unit : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero_of_posDef_mul_transpose hSN hcov)
  have hS₀_unit : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
  have hSN_unit : IsUnit SN.det := isUnit_iff_ne_zero.mpr hSN.det_pos.ne'
  have hshift : x' + gmmClosedLoopShift sys μ₀ uBarij Lij = (x' - μN) + H.toEuclideanLin μ₀ := by
    have hμ : μN = H.toEuclideanLin μ₀ - gmmClosedLoopShift sys μ₀ uBarij Lij := by
      simpa only [sub_self, map_zero, add_zero, ← hmean] using
        terminalBranch_eq_sub_shift sys μ₀ uBarij Lij μ₀
    rw [hμ]; abel
  have hz : gmmPreimagePoint sys μ₀ uBarij Lij x' - μ₀ = H⁻¹.toEuclideanLin (x' - μN) := by
    rw [gmmPreimagePoint_def, hshift, map_add, ← toEuclideanLin_mul_apply H⁻¹ H,
      Matrix.nonsing_inv_mul H hH_unit, Matrix.toLpLin_one, LinearMap.id_apply,
      add_sub_cancel_right]
  have hmul1 : SN * ((H⁻¹)ᵀ * S₀⁻¹ * H⁻¹) = 1 := by
    calc SN * ((H⁻¹)ᵀ * S₀⁻¹ * H⁻¹)
        = H * S₀ * (Hᵀ * (H⁻¹)ᵀ) * S₀⁻¹ * H⁻¹ := by rw [hcov]; simp only [Matrix.mul_assoc]
      _ = H * (S₀ * S₀⁻¹) * H⁻¹ := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul H hH_unit, Matrix.transpose_one]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv S₀ hS₀_unit, Matrix.mul_one,
              Matrix.mul_nonsing_inv H hH_unit]
  have hinv_eq : (H⁻¹)ᴴ * S₀⁻¹ * H⁻¹ = SN⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (H⁻¹)ᵀ * S₀⁻¹ * H⁻¹
        = SN⁻¹ * (SN * ((H⁻¹)ᵀ * S₀⁻¹ * H⁻¹)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul SN hSN_unit, Matrix.one_mul]
      _ = SN⁻¹ := by rw [hmul1, Matrix.mul_one]
  have hquad : ⟪gmmPreimagePoint sys μ₀ uBarij Lij x' - μ₀,
        S₀⁻¹.toEuclideanLin (gmmPreimagePoint sys μ₀ uBarij Lij x' - μ₀)⟫_ℝ =
      ⟪x' - μN, SN⁻¹.toEuclideanLin (x' - μN)⟫_ℝ := by
    rw [hz, Matrix.inner_toEuclideanLin_toEuclideanLin H⁻¹ S₀⁻¹ (x' - μN), hinv_eq]
  have hrpow0 : S₀.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S₀.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hS₀.det_pos.le]; congr 1; ring
  have hrpowN : SN.det ^ (-(1 : ℝ) / 2) = (Real.sqrt SN.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hSN.det_pos.le]; congr 1; ring
  have hdet_prod : S₀.det ^ (-(1 : ℝ) / 2) * |H⁻¹.det| = SN.det ^ (-(1 : ℝ) / 2) := by
    rw [hrpow0, hrpowN, abs_det_inv_eq_sqrt_det_div hS₀ hSN hcov, Real.sqrt_div hS₀.det_pos.le]
    field_simp [(Real.sqrt_pos.mpr hS₀.det_pos).ne']
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [hquad]
  have hcomm : ∀ a b c d : ℝ, a * b * c * d = a * (b * d) * c := fun _ _ _ _ ↦ by ring
  rw [hcomm, hdet_prod]

/-- Propagated terminal state Lebesgue density $\rho_N(x')$ induced when initial state density
`ρ₀` is steered by `gmmPolicyKernel g₀ lam uBar L`. -/
def terminalTruePdf (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin q, |(gmmClosedLoopMat sys (L i j))⁻¹.det| *
    ρ₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
    gmmPolicyGamma g₀ lam i j (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x')
theorem terminalTruePdf_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (lam : Matrix (Fin r) (Fin q) ℝ) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    terminalTruePdf sys g₀ lam uBar L ρ₀ x' = ∑ i : Fin r, ∑ j : Fin q,
      |(gmmClosedLoopMat sys (L i j))⁻¹.det| *
        ρ₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
        gmmPolicyGamma g₀ lam i j (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') := rfl

/-- Nonnegativity of `terminalTruePdf` for nonnegative `ρ₀` and row-stochastic `lam`. -/
theorem terminalTruePdf_nonneg (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ₀ x) (x' : EuclideanSpace ℝ (Fin n)) :
    0 ≤ terminalTruePdf sys g₀ lam uBar L ρ₀ x' :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (hρ₀ _)) (gmmPolicyGamma_nonneg g₀ hlam i j _)

/-- Measurability of `terminalTruePdf` when `ρ₀` is measurable. -/
@[fun_prop] theorem measurable_terminalTruePdf (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀ : Measurable ρ₀) :
    Measurable (terminalTruePdf sys g₀ lam uBar L ρ₀) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hz := (continuous_gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j)).measurable
  exact ((hρ₀.comp hz).const_mul _).mul ((measurable_gmmPolicyGamma g₀ lam i j).comp hz)

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, withDensity_add_left (hf a (Finset.mem_insert_self a s)), Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Exact Measure-Theoretic Terminal Density Theorem**: when the true initial state distribution
is `volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))` with measurable nonnegative density `ρ₀`
and every closed-loop matrix `gmmClosedLoopMat sys (L i j)` is nonsingular, `terminalStateLaw`
has exact Lebesgue density `terminalTruePdf sys g₀ lam uBar L ρ₀`. -/
theorem terminalStateLaw_withDensity_eq_of_det_ne_zero (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {lam : Matrix (Fin r) (Fin q) ℝ}
    (hlam : IsRowStochastic lam) (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hdet : ∀ i j, (gmmClosedLoopMat sys (L i j)).det ≠ 0)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀_meas : Measurable ρ₀) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) :
    terminalStateLaw sys (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)))
        (gmmPolicyKernel g₀ lam uBar L) =
      volume.withDensity (fun x' ↦ ENNReal.ofReal (terminalTruePdf sys g₀ lam uBar L ρ₀ x')) := by
  let μ₀ := volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (ρ₀ x))
  let termPdf (i : Fin r) (j : Fin q) (x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
    |(gmmClosedLoopMat sys (L i j))⁻¹.det| *
      ρ₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
      gmmPolicyGamma g₀ lam i j (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x')
  have hterm_meas : Measurable (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) :=
    (((stateTransition sys N 0).toEuclideanLin.toContinuousLinearMap.continuous.comp
      continuous_fst).add ((bnMat sys).toEuclideanLin.toContinuousLinearMap.continuous.comp
        continuous_snd)).measurable
  have hρ_enn : Measurable (fun x ↦ ENNReal.ofReal (ρ₀ x)) :=
    ENNReal.measurable_ofReal.comp hρ₀_meas
  have hbranch_map (i : Fin r) (j : Fin q) :
      ((μ₀.withDensity (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀))).map
        (fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i)))).map
        (fun p ↦ (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) =
      volume.withDensity (fun x' ↦ ENNReal.ofReal (termPdf i j x')) := by
    rw [Measure.map_map hterm_meas (continuous_branchPair g₀ uBar L i j).measurable]
    set H := gmmClosedLoopMat sys (L i j)
    set c := -gmmClosedLoopShift sys (g₀.means i) (uBar i j) (L i j)
    have hmul_det : H.det * H⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr (hdet i j)),
        Matrix.det_one]
    have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
          (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) ∘
        fun x₀ ↦ (x₀, uBar i j + (L i j).toEuclideanLin (x₀ - g₀.means i))) =
        fun x₀ ↦ c + H.toEuclideanCLE (hdet i j) x₀ := by
      ext x₀ i'; dsimp only [Function.comp_apply, H, c]
      rw [terminalBranch_eq_sub_shift, Matrix.toEuclideanCLE_apply, sub_eq_neg_add]
    have hg_enn : Measurable (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) :=
      ENNReal.measurable_ofReal.comp (measurable_gmmPolicyGamma g₀ lam i j)
    have hμ_wd : μ₀.withDensity (fun x₀ ↦ ENNReal.ofReal (gmmPolicyGamma g₀ lam i j x₀)) =
        volume.withDensity (fun x₀ ↦ ENNReal.ofReal (ρ₀ x₀ * gmmPolicyGamma g₀ lam i j x₀)) := by
      dsimp only [μ₀]; rw [← withDensity_mul volume hρ_enn hg_enn]
      exact withDensity_congr_ae (.of_forall fun x₀ ↦ by
        simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hρ₀_nn x₀)])
    rw [hcomp, hμ_wd, Measure.map_affine_withDensity volume (H.toEuclideanCLE (hdet i j)) c,
      Matrix.det_toEuclideanCLE]
    refine withDensity_congr_ae (.of_forall fun x' ↦ ?_); dsimp only [termPdf]
    have hsymm : (H.toEuclideanCLE (hdet i j)).symm (x' - c) =
        gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x' := by
      rw [Matrix.toEuclideanCLE_symm_apply]; simp [c, sub_neg_eq_add, gmmPreimagePoint_def, H]
    rw [hsymm, (eq_inv_of_mul_eq_one_right hmul_det).symm,
      ← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  have hsum_map : terminalStateLaw sys μ₀ (gmmPolicyKernel g₀ lam uBar L) =
      ∑ i : Fin r, ∑ j : Fin q, volume.withDensity (fun x' ↦ ENNReal.ofReal (termPdf i j x')) := by
    ext A hA
    rw [stateLawAt_last_eq, jointPolicyMeasure_eq_sum_withDensity_map μ₀ hg₀ hlam uBar L,
      Measure.map_apply hterm_meas hA]; simp only [_root_.sum_apply]
    simp_rw [← Measure.map_apply hterm_meas hA, hbranch_map]
  rw [hsum_map]
  have hf_meas (i : Fin r) (j : Fin q) : Measurable (fun x' ↦ ENNReal.ofReal (termPdf i j x')) := by
    have hz := (continuous_gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j)).measurable
    exact ENNReal.measurable_ofReal.comp
      (((hρ₀_meas.comp hz).const_mul _).mul ((measurable_gmmPolicyGamma g₀ lam i j).comp hz))
  have hinner (i : Fin r) :
      (∑ j : Fin q, volume.withDensity (fun x' ↦ ENNReal.ofReal (termPdf i j x'))) =
        volume.withDensity (fun x' ↦ ∑ j : Fin q, ENNReal.ofReal (termPdf i j x')) :=
    (withDensity_finset_sum volume Finset.univ fun j _ ↦ hf_meas i j).symm
  simp_rw [hinner]
  rw [← withDensity_finset_sum volume Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ hf_meas i j]
  refine withDensity_congr_ae (.of_forall fun x' ↦ ?_); dsimp only [termPdf]
  have hnn (i : Fin r) (j : Fin q) : 0 ≤ termPdf i j x' :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (hρ₀_nn _)) (gmmPolicyGamma_nonneg g₀ hlam i j _)
  rw [terminalTruePdf_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hnn i j]
  exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i j).symm

/-- Specialization of `terminalStateLaw_withDensity_eq_of_det_ne_zero` when `gN` is a
positive-definite terminal GMM satisfying the closed-loop covariance relation (so every
`gmmClosedLoopMat sys (L i j)` is automatically nonsingular). -/
theorem terminalStateLaw_withDensity_eq_withDensity (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀_meas : Measurable ρ₀) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) :
    terminalStateLaw sys (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)))
        (gmmPolicyKernel g₀ lam uBar L) =
      volume.withDensity (fun x' ↦ ENNReal.ofReal (terminalTruePdf sys g₀ lam uBar L ρ₀ x')) :=
  terminalStateLaw_withDensity_eq_of_det_ne_zero sys hg₀ hlam uBar L
    (fun i j ↦ det_ne_zero_of_posDef_mul_transpose (hgN j) (hcovs i j)) hρ₀_meas hρ₀_nn

/-- When `ρ₀ = g₀.pdfReal` and `gN` satisfies the GMM steering equations, `terminalTruePdf` equals
`gN.pdfReal` identically everywhere. -/
theorem terminalTruePdf_pdfReal_eq (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin q,
      gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    (x' : EuclideanSpace ℝ (Fin n)) :
    terminalTruePdf sys g₀ lam uBar L g₀.pdfReal x' = gN.pdfReal x' := by
  rw [terminalTruePdf_def, GaussianMixture.pdfReal_eq_sum hgN x']
  have hterm (i : Fin r) (j : Fin q) :
      |(gmmClosedLoopMat sys (L i j))⁻¹.det| *
          g₀.pdfReal (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
          gmmPolicyGamma g₀ lam i j (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') =
        g₀.realWeights i * lam i j *
          TauCeti.Probability.multivariateGaussianPDFReal (gN.means j) (gN.covs j) x' := by
    let z := gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x'
    calc |(gmmClosedLoopMat sys (L i j))⁻¹.det| * g₀.pdfReal z * gmmPolicyGamma g₀ lam i j z
        = (gmmPolicyGamma g₀ lam i j z * g₀.pdfReal z) *
            |(gmmClosedLoopMat sys (L i j))⁻¹.det| := by ring
      _ = g₀.realWeights i * lam i j *
            (TauCeti.Probability.multivariateGaussianPDFReal (g₀.means i) (g₀.covs i) z *
              |(gmmClosedLoopMat sys (L i j))⁻¹.det|) := by
          rw [gmmPolicyGamma_mul_pdfReal hg₀ lam i j z]; ring
      _ = g₀.realWeights i * lam i j *
            TauCeti.Probability.multivariateGaussianPDFReal (gN.means j) (gN.covs j) x' := by
          rw [multivariateGaussianPDFReal_gmmPreimagePoint_mul_abs_det sys (g₀.means i)
            (gN.means j) (hg₀ i) (hgN j) (uBar i j) (L i j) (hmeans i j) (hcovs i j) x']
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← hweights j]

/-- Initial PDF approximation error $e_0(x) = \rho_0(x) - p_{x_0^a}(x)$. -/
def initialPdfError (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (g₀ : GaussianMixture r n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ρ₀ x - g₀.pdfReal x
theorem initialPdfError_def (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (g₀ : GaussianMixture r n)
    (x : EuclideanSpace ℝ (Fin n)) : initialPdfError ρ₀ g₀ x = ρ₀ x - g₀.pdfReal x := rfl
@[simp, grind =] theorem pdfReal_add_initialPdfError (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g₀ : GaussianMixture r n) (x : EuclideanSpace ℝ (Fin n)) :
    g₀.pdfReal x + initialPdfError ρ₀ g₀ x = ρ₀ x := add_sub_cancel _ _

/-- Terminal PDF approximation error $e_N(x') = \rho_N(x') - p_{x_N^a}(x')$. -/
def terminalPdfError (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gN : GaussianMixture q n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  terminalTruePdf sys g₀ lam uBar L ρ₀ x' - gN.pdfReal x'
theorem terminalPdfError_def (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n)
    (gN : GaussianMixture q n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    terminalPdfError sys g₀ gN lam uBar L ρ₀ x' =
      terminalTruePdf sys g₀ lam uBar L ρ₀ x' - gN.pdfReal x' := rfl
@[simp, grind =] theorem pdfReal_add_terminalPdfError (sys : LinearDynamics N n m)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n) (lam : Matrix (Fin r) (Fin q) ℝ)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    gN.pdfReal x' + terminalPdfError sys g₀ gN lam uBar L ρ₀ x' =
      terminalTruePdf sys g₀ lam uBar L ρ₀ x' := add_sub_cancel _ _

/-- **Posterior-Weighted Terminal PDF Error Decomposition**: expresses `terminalPdfError` in terms
of `gmmPosteriorWeight`, `initialPdfError`, and `|(gmmClosedLoopMat sys (L i j))⁻¹.det|`. -/
theorem terminalPdfError_eq_sum_posterior (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin q,
      gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    terminalPdfError sys g₀ gN lam uBar L ρ₀ x' = ∑ i : Fin r, ∑ j : Fin q,
      lam i j * gmmPosteriorWeight g₀ i (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
        initialPdfError ρ₀ g₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') *
        |(gmmClosedLoopMat sys (L i j))⁻¹.det| := by
  rw [terminalPdfError_def, ← terminalTruePdf_pdfReal_eq sys hg₀ hgN uBar L hweights hmeans hcovs,
    terminalTruePdf_def, terminalTruePdf_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [gmmPolicyGamma_def, initialPdfError_def]; ring

/-- **Terminal Gaussian-Component PDF Error Decomposition**: expresses `terminalPdfError` as the
weighted sum of relative initial PDF errors `e₀(z_{i,j}(x')) / g₀.pdfReal(z_{i,j}(x'))` times
terminal component Gaussian densities $\mathcal{N}(x'; \mu_j^N, \Sigma_j^N)$. -/
theorem terminalPdfError_eq_sum_gaussianPDF (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin q,
      gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x' : EuclideanSpace ℝ (Fin n)) :
    terminalPdfError sys g₀ gN lam uBar L ρ₀ x' = ∑ i : Fin r, ∑ j : Fin q,
      g₀.realWeights i * lam i j *
        (initialPdfError ρ₀ g₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') /
          g₀.pdfReal (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x')) *
        TauCeti.Probability.multivariateGaussianPDFReal (gN.means j) (gN.covs j) x' := by
  rw [terminalPdfError_eq_sum_posterior sys hg₀ hgN uBar L hweights hmeans hcovs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpdf := multivariateGaussianPDFReal_gmmPreimagePoint_mul_abs_det sys
    (g₀.means i) (gN.means j) (hg₀ i) (hgN j) (uBar i j) (L i j) (hmeans i j) (hcovs i j) x'
  rw [gmmPosteriorWeight_def, ← hpdf]; ring

/-- **Relative PDF Error Preservation**: if the initial relative PDF approximation error satisfies
$|e_0(x) / p_{x_0^a}(x)| \le \varepsilon$ for all `x`, then the terminal relative PDF approximation
error also satisfies $|e_N(x') / p_{x_N^a}(x')| \le \varepsilon$ for all `x'`. -/
theorem abs_terminalPdfError_div_le (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin q,
      gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hbound : ∀ x, |initialPdfError ρ₀ g₀ x / g₀.pdfReal x| ≤ ε) (x' : EuclideanSpace ℝ (Fin n)) :
    |terminalPdfError sys g₀ gN lam uBar L ρ₀ x' / gN.pdfReal x'| ≤ ε := by
  have hposN : 0 < gN.pdfReal x' := GaussianMixture.pdfReal_pos hgN x'
  rw [abs_div, abs_of_pos hposN, div_le_iff₀ hposN,
    terminalPdfError_eq_sum_gaussianPDF sys hg₀ hgN uBar L hweights hmeans hcovs]
  have hsum_abs :
      |∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j *
          (initialPdfError ρ₀ g₀ (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x') /
            g₀.pdfReal (gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x')) *
          TauCeti.Probability.multivariateGaussianPDFReal (gN.means j) (gN.covs j) x'| ≤
        ∑ i : Fin r, ∑ j : Fin q, g₀.realWeights i * lam i j * ε *
          TauCeti.Probability.multivariateGaussianPDFReal (gN.means j) (gN.covs j) x' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hw_nn := mul_nonneg (g₀.isWeightVec_realWeights.nonneg i) (hlam.1 i j)
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
      (gN.means j) (gN.covs j) x'
    rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hpdf_nn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound _) hw_nn) hpdf_nn
  refine hsum_abs.trans_eq ?_
  rw [Finset.sum_comm, GaussianMixture.pdfReal_eq_sum hgN x', mul_comm ε, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hweights j, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Uniform Absolute PDF Error Bound**: if $|e_0(x)| \le \varepsilon_0$ for all `x`, then for all
`x'` the terminal PDF approximation error satisfies $|e_N(x')| \le \sum_{i,j} \lambda_{i,j}
\sqrt{\det(\Sigma_i^0) / \det(\Sigma_j^N)} \, \varepsilon_0$. -/
theorem abs_terminalPdfError_le (sys : LinearDynamics N n m)
    {g₀ : GaussianMixture r n} (hg₀ : g₀.IsPosDef) {gN : GaussianMixture q n} (hgN : gN.IsPosDef)
    {lam : Matrix (Fin r) (Fin q) ℝ} (hlam : IsRowStochastic lam)
    (uBar : Fin r → Fin q → EuclideanSpace ℝ (Fin N × Fin m))
    (L : Fin r → Fin q → Matrix (Fin N × Fin m) (Fin n) ℝ)
    (hweights : ∀ j : Fin q, gN.realWeights j = ∑ i : Fin r, g₀.realWeights i * lam i j)
    (hmeans : ∀ i : Fin r, ∀ j : Fin q,
      gN.means j = (stateTransition sys N 0).toEuclideanLin (g₀.means i) +
        (bnMat sys).toEuclideanLin (uBar i j))
    (hcovs : ∀ i : Fin r, ∀ j : Fin q,
      gN.covs j = gmmClosedLoopMat sys (L i j) * g₀.covs i * (gmmClosedLoopMat sys (L i j))ᵀ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ}
    (hbound : ∀ x, |initialPdfError ρ₀ g₀ x| ≤ ε₀) (x' : EuclideanSpace ℝ (Fin n)) :
    |terminalPdfError sys g₀ gN lam uBar L ρ₀ x'| ≤ ∑ i : Fin r, ∑ j : Fin q,
      lam i j * Real.sqrt ((g₀.covs i).det / (gN.covs j).det) * ε₀ := by
  rw [terminalPdfError_eq_sum_posterior sys hg₀ hgN uBar L hweights hmeans hcovs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set z := gmmPreimagePoint sys (g₀.means i) (uBar i j) (L i j) x'
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hlam.1 i j),
    abs_of_nonneg (gmmPosteriorWeight_nonneg g₀ i z), abs_abs,
    abs_det_inv_eq_sqrt_det_div (hg₀ i) (hgN j) (hcovs i j)]
  have hprod_le : gmmPosteriorWeight g₀ i z * |initialPdfError ρ₀ g₀ z| ≤ ε₀ := by
    simpa only [one_mul] using mul_le_mul (gmmPosteriorWeight_le_one hg₀ i z) (hbound z)
      (abs_nonneg _) zero_le_one
  calc lam i j * gmmPosteriorWeight g₀ i z * |initialPdfError ρ₀ g₀ z| *
          Real.sqrt ((g₀.covs i).det / (gN.covs j).det)
      = lam i j * Real.sqrt ((g₀.covs i).det / (gN.covs j).det) *
          (gmmPosteriorWeight g₀ i z * |initialPdfError ρ₀ g₀ z|) := by ring
    _ ≤ lam i j * Real.sqrt ((g₀.covs i).det / (gN.covs j).det) * ε₀ :=
        mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (hlam.1 i j) (Real.sqrt_nonneg _))

/-- Non-vacuity witness on the 2D single integrator (`singleIntegrator2D 1 1`): two distinct
bimodal positive-definite 2D Gaussian mixtures (`g₀` with covariance `I_2` and distinct component
means, steered to `gN` with covariance `4 I_2` and distinct component means) jointly inhabit all
hypotheses of `isHardGmmPolicyFeasible_gmmPolicyKernel`, `abs_terminalPdfError_div_le`, and
`abs_terminalPdfError_le` with nontrivial feedforward and feedback gains. -/
theorem exists_bimodal_gmmPolicy_witness_singleIntegrator2D :
    ∃ (g₀ gN : GaussianMixture 2 2) (lam : Matrix (Fin 2) (Fin 2) ℝ)
      (uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1 × Fin 2))
      (L : Fin 2 → Fin 2 → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ),
      g₀.IsPosDef ∧ gN.IsPosDef ∧ g₀.means 0 ≠ g₀.means 1 ∧ gN.covs 0 ≠ g₀.covs 0 ∧
      IsRowStochastic lam ∧ (∀ j, gN.realWeights j = ∑ i, g₀.realWeights i * lam i j) ∧
      (∀ i j, gN.means j =
        (stateTransition (singleIntegrator2D 1 1) 1 0).toEuclideanLin (g₀.means i) +
          (bnMat (singleIntegrator2D 1 1)).toEuclideanLin (uBar i j)) ∧
      (∀ i j, gN.covs j =
        gmmClosedLoopMat (singleIntegrator2D 1 1) (L i j) * g₀.covs i *
          (gmmClosedLoopMat (singleIntegrator2D 1 1) (L i j))ᵀ) ∧
      IsHardGmmPolicyFeasible (singleIntegrator2D 1 1) g₀ gN (gmmPolicyKernel g₀ lam uBar L) := by
  let wUnif : StdSimplex ℝ≥0 (Fin 2) := StdSimplex.duple 0 1 (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)
    (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let g₀ : GaussianMixture 2 2 := ⟨wUnif, ![0, e0], fun _ ↦ 1, fun _ ↦ Matrix.PosSemidef.one⟩
  let gN : GaussianMixture 2 2 :=
    ⟨wUnif, ![e1, -e1], fun _ ↦ (4 : ℝ) • 1, fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num)⟩
  let lam : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let uBar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1 × Fin 2) :=
    fun i j ↦ stackControl fun _ ↦ gN.means j - g₀.means i
  let L : Fin 2 → Fin 2 → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ Matrix.of fun p j ↦ if p.2 = j then 1 else 0
  have hg₀ : g₀.IsPosDef := fun _ ↦ Matrix.PosDef.one
  have hgN : gN.IsPosDef := fun _ ↦ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hlam : IsRowStochastic lam :=
    ⟨fun _ _ ↦ by norm_num [lam], fun _ ↦ by rw [Fin.sum_univ_two]; norm_num [lam]⟩
  have hw (j : Fin 2) : gN.realWeights j = ∑ i, g₀.realWeights i * lam i j := by
    have htot := g₀.isWeightVec_realWeights.sum_eq_one; rw [Fin.sum_univ_two] at htot ⊢
    have hj : gN.realWeights j = 1 / 2 := by
      fin_cases j <;> simp [gN, wUnif, StdSimplex.duple, GaussianMixture.realWeights_apply]
    rw [hj]; simp only [lam, Matrix.of_apply]; linarith
  have hbn_uBar (i j : Fin 2) :
      (bnMat (singleIntegrator2D 1 1)).toEuclideanLin (uBar i j) = gN.means j - g₀.means i := by
    ext a; fin_cases a <;>
      simp [uBar, bnMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hm (i j : Fin 2) : gN.means j =
      (stateTransition (singleIntegrator2D 1 1) 1 0).toEuclideanLin (g₀.means i) +
        (bnMat (singleIntegrator2D 1 1)).toEuclideanLin (uBar i j) := by
    rw [stateTransition_singleIntegrator2D, Matrix.toLpLin_one, LinearMap.id_apply, hbn_uBar]; abel
  have hH (i j : Fin 2) : gmmClosedLoopMat (singleIntegrator2D 1 1) (L i j) = (2 : ℝ) • 1 := by
    ext a b
    simp only [gmmClosedLoopMat_def, stateTransition_singleIntegrator2D, Matrix.add_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, bnMat_apply, singleIntegrator2D_B, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, L, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> norm_num
  have hc (i j : Fin 2) : gN.covs j =
      gmmClosedLoopMat (singleIntegrator2D 1 1) (L i j) * g₀.covs i *
        (gmmClosedLoopMat (singleIntegrator2D 1 1) (L i j))ᵀ := by
    rw [hH i j]; ext a b
    simp only [g₀, gN, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.smul_apply, Matrix.one_apply]; norm_num
  have hne_means : g₀.means 0 ≠ g₀.means 1 := fun h01 ↦ by
    simpa [g₀, e0] using congrArg (fun v ↦ v.ofLp 0) h01
  have hne_covs : gN.covs 0 ≠ g₀.covs 0 := fun h0 ↦ by
    simpa [g₀, gN] using congrFun (congrFun h0 0) 0
  exact ⟨g₀, gN, lam, uBar, L, hg₀, hgN, hne_means, hne_covs, hlam, hw, hm, hc,
    isHardGmmPolicyFeasible_gmmPolicyKernel _ hg₀ hlam uBar L hw hm hc⟩

end PdfErrorBounds
end Papers.arxiv_2501_02866
end
end
