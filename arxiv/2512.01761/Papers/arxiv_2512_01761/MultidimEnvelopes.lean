module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_01761.TangentBounds
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multidimensional Gaussian Envelopes & Power Diagrams (`arXiv:2512.01761` Section 7)

Formalization of `07_multidimensionnal_case.tex` (`arXiv:2512.01761v2`) under standard Lean axioms.

## Main declarations

- **Assumption 3 & Lemma 6**: `HasMultidimCurvatureBounds`, `multidimGaussMinorant`,
  `multidimGaussMajorant`, `integral_multivariateGaussianPDFReal_eq_one`,
  `integrable_mul_multidimUnnormLogDensity`, `integral_multidimGaussMinorant_eq_scale`.
- **Envelopes & sign-split bounds**: `multidimPiecewiseMinorant`, `multidimPiecewiseMajorant`,
  `not_multidimBracketing_printed_of_neg_part`, `multidimCompoundLowerBound`,
  `multidimCompoundUpperBound`,
  `multidimCompoundLowerBound_le_integral_le_multidimCompoundUpperBound`.
- **Assumption 4 & power diagrams**: `HasHomoscedasticMultidimCurvature`,
  `multidimGaussMinorant_diag_eq_prod`, `log_multidimPiecewiseMinorant_eq`,
  `multidimDominantCell_eq_powerCell`,
  `setIntegral_multidimPiecewiseMinorant_eq_sum_lexLaguerreCell`,
  `setIntegral_multidimPiecewiseMajorant_eq_sum_lexLaguerreCell`.
- **2D Bayesian logistic benchmark**: `bayesianLogistic2DOp`, `bayesianLogistic2DPotential`,
  `hasHomoscedasticMultidimCurvature_bayesianLogistic2DPotential`, `bayesianLogistic2D_witness`.

## Formalization notes

In Section 7.2 (`07_multidimensionnal_case.tex:107, 113`, `\eqref{eq:Id_bounds_multidim}`,
`\eqref{eq:Id_bar_bounds_multidim}` of `arXiv:2512.01761v2`), the printed bounds subtract
`\int f^- \underline{C}` and `\int f^- \overline{C}`, which fail on `\phi(x)=\|x\|^2/2` with
`M=2` and `f=-1` (`not_multidimBracketing_printed_of_neg_part`,
`not_multidimBracketing_upper_printed_of_neg_part`). Cross-pairing `f^-` in
`multidimCompoundLowerBound` and `multidimCompoundUpperBound` restores bracketing.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01761

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

/-! ### Section 7.1: Assumption 3 and Lemma 6 -/

section Assumption3AndLemma7

/-- Multidimensional unnormalized target density `\pi(x) = \exp(-\phi(x))` on `\mathbb{R}^d`. -/
def multidimUnnormLogDensity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-φ x)

/-- Strict positivity of `multidimUnnormLogDensity φ x` everywhere. -/
theorem multidimUnnormLogDensity_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < multidimUnnormLogDensity φ x := Real.exp_pos (-φ x)

/-- Nonnegativity of `multidimUnnormLogDensity φ x` everywhere. -/
theorem multidimUnnormLogDensity_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ multidimUnnormLogDensity φ x :=
  (multidimUnnormLogDensity_pos φ x).le

/-- Continuity of `multidimUnnormLogDensity φ` when `φ` is continuous. -/
theorem continuous_multidimUnnormLogDensity {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) : Continuous (multidimUnnormLogDensity φ) :=
  Real.continuous_exp.comp hφ.neg

/-- Multidimensional unnormalized moment integral `\mathcal{I} = \int f(x)\exp(-\phi(x))\,dx`. -/
def multidimMomentIntegral {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), f x * multidimUnnormLogDensity φ x

/-- Multidimensional normalization constant `\mathcal{Z} = \int \exp(-\phi(x))\,dx`. -/
def multidimNormConst {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), multidimUnnormLogDensity φ x

/-- Assumption 3: `φ` is differentiable on `\mathbb{R}^d` and at every `t` admits symmetric
positive-definite matrices `A t` (quadratic upper bound) and `B t` (quadratic lower bound). -/
def HasMultidimCurvatureBounds {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Differentiable ℝ φ ∧ ∀ t : EuclideanSpace ℝ (Fin d),
    (A t).PosDef ∧ (B t).PosDef ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      φ t + ⟪gradient φ t, x - t⟫ + 1 / 2 * ⟪x - t, (B t).toEuclideanLin (x - t)⟫ ≤ φ x ∧
      φ x ≤ φ t + ⟪gradient φ t, x - t⟫ + 1 / 2 * ⟪x - t, (A t).toEuclideanLin (x - t)⟫

/-- Differentiability extracted from `HasMultidimCurvatureBounds`. -/
theorem HasMultidimCurvatureBounds.differentiable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : HasMultidimCurvatureBounds φ A B) : Differentiable ℝ φ := h.1

/-- Minorant covariance matrix `\underline{\Sigma}(t) = A(t)^{-1}`. -/
def multidimMinorantSigma {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := (A t)⁻¹

/-- Minorant mean `\underline{u}(t) = t - A(t)^{-1} \nabla \phi(t)`. -/
def multidimMinorantMean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  t - (A t)⁻¹.toEuclideanLin (gradient φ t)

/-- Minorant scale `\underline{C}(t)` matching Eq. (40)-(41). -/
def multidimMinorantScale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * (A t)⁻¹.det ^ ((1 : ℝ) / 2) *
    Real.exp (-φ t + 1 / 2 * ⟪gradient φ t, (A t)⁻¹.toEuclideanLin (gradient φ t)⟫)

/-- Multivariate Gaussian tangent minorant `\underline{b}(x; t)`. -/
def multidimGaussMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multidimMinorantScale φ A t * TauCeti.Probability.multivariateGaussianPDFReal
    (multidimMinorantMean φ A t) (multidimMinorantSigma A t) x

/-- Majorant covariance matrix `\overline{\Sigma}(t) = B(t)^{-1}`. -/
def multidimMajorantSigma {d : ℕ} (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := (B t)⁻¹

/-- Majorant mean `\overline{u}(t) = t - B(t)^{-1} \nabla \phi(t)`. -/
def multidimMajorantMean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  t - (B t)⁻¹.toEuclideanLin (gradient φ t)

/-- Majorant scale `\overline{C}(t)` matching Eq. (57)-(58). -/
def multidimMajorantScale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * (B t)⁻¹.det ^ ((1 : ℝ) / 2) *
    Real.exp (-φ t + 1 / 2 * ⟪gradient φ t, (B t)⁻¹.toEuclideanLin (gradient φ t)⟫)

/-- Multivariate Gaussian tangent majorant `\overline{b}(x; t)`. -/
def multidimGaussMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multidimMajorantScale φ B t * TauCeti.Probability.multivariateGaussianPDFReal
    (multidimMajorantMean φ B t) (multidimMajorantSigma B t) x

/-- Strict positivity of `multidimMinorantScale φ A t` when `(A t).PosDef`. -/
theorem multidimMinorantScale_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {t : EuclideanSpace ℝ (Fin d)} (hA : (A t).PosDef) : 0 < multidimMinorantScale φ A t := by
  have hdet := hA.inv.det_pos; have hpi := Real.pi_pos; unfold multidimMinorantScale; positivity

/-- Strict positivity of `multidimMajorantScale φ B t` when `(B t).PosDef`. -/
theorem multidimMajorantScale_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {t : EuclideanSpace ℝ (Fin d)} (hB : (B t).PosDef) : 0 < multidimMajorantScale φ B t :=
  multidimMinorantScale_pos φ hB

/-- Strict positivity of `multidimGaussMinorant φ A t x` when `(A t).PosDef`. -/
theorem multidimGaussMinorant_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hA : (A t).PosDef) (x) :
    0 < multidimGaussMinorant φ A t x :=
  mul_pos (multidimMinorantScale_pos φ hA)
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hA.inv.det_pos _ x)

/-- Strict positivity of `multidimGaussMajorant φ B t x` when `(B t).PosDef`. -/
theorem multidimGaussMajorant_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hB : (B t).PosDef) (x) :
    0 < multidimGaussMajorant φ B t x :=
  multidimGaussMinorant_pos φ hB x

/-- Nonnegativity of `multidimGaussMinorant φ A t x` when `(A t).PosDef`. -/
theorem multidimGaussMinorant_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hA : (A t).PosDef) (x) :
    0 ≤ multidimGaussMinorant φ A t x :=
  (multidimGaussMinorant_pos φ hA x).le

/-- Nonnegativity of `multidimGaussMajorant φ B t x` when `(B t).PosDef`. -/
theorem multidimGaussMajorant_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hB : (B t).PosDef) (x) :
    0 ≤ multidimGaussMajorant φ B t x :=
  (multidimGaussMajorant_pos φ hB x).le

private lemma continuous_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  exact continuous_const.mul (Real.continuous_exp.comp (((continuous_id.sub continuous_const).inner
    (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))).neg.div_const 2))

/-- Continuity of `x ↦ multidimGaussMinorant φ A t x`. -/
theorem continuous_multidimGaussMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (A) (t) :
    Continuous (multidimGaussMinorant φ A t) :=
  continuous_const.mul (continuous_multivariateGaussianPDFReal _ _)

/-- Continuity of `x ↦ multidimGaussMajorant φ B t x`. -/
theorem continuous_multidimGaussMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (B) (t) :
    Continuous (multidimGaussMajorant φ B t) :=
  continuous_const.mul (continuous_multivariateGaussianPDFReal _ _)

/-- Measurability of `x ↦ multidimGaussMinorant φ A t x`. -/
theorem measurable_multidimGaussMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (A) (t) :
    Measurable (multidimGaussMinorant φ A t) :=
  (continuous_multidimGaussMinorant φ A t).measurable

/-- Measurability of `x ↦ multidimGaussMajorant φ B t x`. -/
theorem measurable_multidimGaussMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (B) (t) :
    Measurable (multidimGaussMajorant φ B t) :=
  (continuous_multidimGaussMajorant φ B t).measurable

private lemma matrix_inv_inv_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    M⁻¹⁻¹ = M :=
  let : Invertible M := hM.isUnit.invertible; Matrix.inv_inv_of_invertible M

private lemma toEuclideanLin_inv_cancel_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (g : EuclideanSpace ℝ (Fin d)) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin g) = g := by
  let : Invertible M := hM.isUnit.invertible
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← mul_apply_eq_comp, ← map_mul, Matrix.mul_inv_of_invertible, map_one, one_apply_eq_self]

private lemma unnormMultidimGauss_eq_exp_quadratic {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (t x : EuclideanSpace ℝ (Fin d)) :
    ((2 * Real.pi) ^ ((d : ℝ) / 2) * M⁻¹.det ^ ((1 : ℝ) / 2) *
      Real.exp (-φ t + 1 / 2 * ⟪gradient φ t, M⁻¹.toEuclideanLin (gradient φ t)⟫)) *
      TauCeti.Probability.multivariateGaussianPDFReal
        (t - M⁻¹.toEuclideanLin (gradient φ t)) M⁻¹ x =
      Real.exp (-(φ t + ⟪gradient φ t, x - t⟫ + 1 / 2 * ⟪x - t, M.toEuclideanLin (x - t)⟫)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
    matrix_inv_inv_of_posDef hM]
  set g := gradient φ t; set z := x - t; set v := M⁻¹.toEuclideanLin g
  set q := -⟪x - (t - v), M.toEuclideanLin (x - (t - v))⟫ / 2
  rw [show ((2 * Real.pi) ^ ((d : ℝ) / 2) * M⁻¹.det ^ ((1 : ℝ) / 2) *
        Real.exp (-φ t + 1 / 2 * ⟪g, v⟫)) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * M⁻¹.det ^ (-(1 : ℝ) / 2) * Real.exp q) =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (M⁻¹.det ^ ((1 : ℝ) / 2) * M⁻¹.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-φ t + 1 / 2 * ⟪g, v⟫) * Real.exp q) by ring,
    ← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero,
    ← Real.rpow_add hM.inv.det_pos, neg_div, add_neg_cancel, Real.rpow_zero,
    one_mul, one_mul, ← Real.exp_add]; congr 1
  have hMv : M.toEuclideanLin v = g := toEuclideanLin_inv_cancel_of_posDef hM g
  have hadj := LinearMap.adjoint_inner_right M.toEuclideanLin v z
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq, hMv] at hadj
  dsimp only [q]
  rw [show x - (t - v) = z + v by dsimp only [z]; abel, map_add, hMv, inner_add_left,
    inner_add_right, inner_add_right, hadj, real_inner_comm v g, real_inner_comm z g]; ring

/-- Closed-form exponential identity for `multidimGaussMinorant` when `(A t).PosDef`. -/
theorem multidimGaussMinorant_eq_exp {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hA : (A t).PosDef) (x) :
    multidimGaussMinorant φ A t x =
      Real.exp (-(φ t + ⟪gradient φ t, x - t⟫ + 1 / 2 * ⟪x - t, (A t).toEuclideanLin (x - t)⟫)) :=
  unnormMultidimGauss_eq_exp_quadratic φ hA t x

/-- Closed-form exponential identity for `multidimGaussMajorant` when `(B t).PosDef`. -/
theorem multidimGaussMajorant_eq_exp {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hB : (B t).PosDef) (x) :
    multidimGaussMajorant φ B t x =
      Real.exp (-(φ t + ⟪gradient φ t, x - t⟫ + 1 / 2 * ⟪x - t, (B t).toEuclideanLin (x - t)⟫)) :=
  unnormMultidimGauss_eq_exp_quadratic φ hB t x

/-- Lemma 6 (minorant inequality): `\underline{b}(x; t) \le \pi(x)` under Assumption 3. -/
theorem multidimGaussMinorant_le_unnormLogDensity {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimGaussMinorant φ A t x ≤ multidimUnnormLogDensity φ x := by
  rw [multidimGaussMinorant_eq_exp φ (hcurv.2 t).1 x, multidimUnnormLogDensity]
  exact Real.exp_le_exp.mpr (neg_le_neg ((hcurv.2 t).2.2 x).2)

/-- Lemma 6 (majorant inequality): `\pi(x) \le \overline{b}(x; t)` under Assumption 3. -/
theorem unnormLogDensity_le_multidimGaussMajorant {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimUnnormLogDensity φ x ≤ multidimGaussMajorant φ B t x := by
  rw [multidimGaussMajorant_eq_exp φ (hcurv.2 t).2.1 x, multidimUnnormLogDensity]
  exact Real.exp_le_exp.mpr (neg_le_neg ((hcurv.2 t).2.2 x).1)

/-- Lemma 6 (minorant tangency): `\underline{b}(t; t) = \pi(t)` whenever `(A t).PosDef`. -/
theorem multidimGaussMinorant_self {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hA : (A t).PosDef) :
    multidimGaussMinorant φ A t t = multidimUnnormLogDensity φ t := by
  rw [multidimGaussMinorant_eq_exp φ hA t, multidimUnnormLogDensity]; simp

/-- Lemma 6 (majorant tangency): `\overline{b}(t; t) = \pi(t)` whenever `(B t).PosDef`. -/
theorem multidimGaussMajorant_self {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hB : (B t).PosDef) :
    multidimGaussMajorant φ B t t = multidimUnnormLogDensity φ t := by
  rw [multidimGaussMajorant_eq_exp φ hB t, multidimUnnormLogDensity]; simp

/-- Normalization `\int \mathrm{multivariateGaussianPDFReal}\;m\;S\;x\,dx = 1` when `S.PosDef`. -/
theorem integral_multivariateGaussianPDFReal_eq_one {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have huniv : (∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x) = 1 := by
    have hm : (multivariateGaussian m S) Set.univ = 1 := measure_univ
    rwa [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
    show (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) =
        TauCeti.Probability.multivariateGaussianPDF m S from
      funext fun x ↦ (congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S) x).symm,
    huniv, ENNReal.toReal_one]

/-- Integrability of `x ↦ f x * multivariateGaussianPDFReal m S x` for polynomially bounded
`AEStronglyMeasurable` functions `f` when `S.PosDef`. -/
theorem integrable_mul_multivariateGaussianPDFReal_of_norm_le {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      f x * TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖x‖ ^ k))
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) := by
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
    exact ((integrable_const 1).add (by simpa using (IsGaussian.memLp_id
      (multivariateGaussian m S) k ENNReal.coe_ne_top).integrable_norm_pow')).const_mul C
  rw [integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top m S))] at hsum
  refine hsum.mono' (hf.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
    ).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
    ← TauCeti.Probability.toReal_multivariateGaussianPDF]
  exact mul_le_mul_of_nonneg_right (hbound x) ENNReal.toReal_nonneg

/-- Integrability of `x ↦ f x * multidimGaussMinorant φ A t x` when `(A t).PosDef` and `f`
has polynomial growth. -/
theorem integrable_mul_multidimGaussMinorant_of_norm_le {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {t} (hA : (A t).PosDef) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * multidimGaussMinorant φ A t x) :=
  ((integrable_mul_multivariateGaussianPDFReal_of_norm_le (multidimMinorantMean φ A t) hA.inv
    hf hbound).const_mul (multidimMinorantScale φ A t)).congr
    (ae_of_all _ fun x ↦ by dsimp only [multidimGaussMinorant, multidimMinorantSigma]; ring)

/-- Integrability of `x ↦ f x * multidimGaussMajorant φ B t x` when `(B t).PosDef` and `f`
has polynomial growth. -/
theorem integrable_mul_multidimGaussMajorant_of_norm_le {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {t} (hB : (B t).PosDef) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * multidimGaussMajorant φ B t x) :=
  integrable_mul_multidimGaussMinorant_of_norm_le φ hB hf hbound

/-- Automatic integrability of `f * multidimUnnormLogDensity φ` under Assumption 3 and
polynomial growth of `f`. -/
theorem integrable_mul_multidimUnnormLogDensity {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * multidimUnnormLogDensity φ x) := by
  refine (integrable_mul_multidimGaussMajorant_of_norm_le φ (hcurv.2 0).2.1
    (continuous_abs.comp_aestronglyMeasurable hf)
    fun x ↦ by simpa only [abs_abs] using hbound x).mono'
    (hf.mul (continuous_multidimUnnormLogDensity hcurv.1.continuous).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multidimUnnormLogDensity_nonneg φ x)]
  exact mul_le_mul_of_nonneg_left (unnormLogDensity_le_multidimGaussMajorant hcurv 0 x)
    (abs_nonneg _)

/-- Total mass `\int \underline{b}(x; t)\,dx = \underline{C}(t)` when `(A t).PosDef`. -/
theorem integral_multidimGaussMinorant_eq_scale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hA : (A t).PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d), multidimGaussMinorant φ A t x =
      multidimMinorantScale φ A t := by
  dsimp only [multidimGaussMinorant, multidimMinorantSigma]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hA.inv, mul_one]

/-- Total mass `\int \overline{b}(x; t)\,dx = \overline{C}(t)` when `(B t).PosDef`. -/
theorem integral_multidimGaussMajorant_eq_scale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {t} (hB : (B t).PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d), multidimGaussMajorant φ B t x = multidimMajorantScale φ B t :=
  integral_multidimGaussMinorant_eq_scale φ hB

end Assumption3AndLemma7

/-! ### Section 7.2a: Multidimensional Envelopes and the Sign-Split Discrepancy -/

section MultidimEnvelopes

/-- Piecewise Gaussian minorant `\underline{C}(x; T) = \max_{t \in T} \underline{b}(x; t)`. -/
def multidimPiecewiseMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := T.sup' hT (fun t ↦ multidimGaussMinorant φ A t x)

/-- Piecewise Gaussian majorant `\overline{C}(x; T) = \min_{t \in T} \overline{b}(x; t)`. -/
def multidimPiecewiseMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := T.inf' hT (fun t ↦ multidimGaussMajorant φ B t x)

/-- Pointwise envelope gap `h(x; T) = \overline{C}(x; T) - \underline{C}(x; T)`. -/
def multidimEnvelopeGap {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multidimPiecewiseMajorant φ B T hT x - multidimPiecewiseMinorant φ A T hT x

/-- Each active minorant `\underline{b}(x; t)` (`t ∈ T`) lies below `multidimPiecewiseMinorant`. -/
theorem multidimGaussMinorant_le_piecewiseMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) {t} (ht : t ∈ T) (x) :
    multidimGaussMinorant φ A t x ≤ multidimPiecewiseMinorant φ A T hT x :=
  Finset.le_sup' (fun s ↦ multidimGaussMinorant φ A s x) ht

/-- `multidimPiecewiseMajorant` lies below each active majorant `\overline{b}(x; t)` (`t ∈ T`). -/
theorem multidimPiecewiseMajorant_le_gaussMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) {t} (ht : t ∈ T) (x) :
    multidimPiecewiseMajorant φ B T hT x ≤ multidimGaussMajorant φ B t x :=
  Finset.inf'_le (fun s ↦ multidimGaussMajorant φ B s x) ht

/-- Nonnegativity of `multidimPiecewiseMinorant` when `(A t).PosDef` for `t ∈ T`. -/
theorem multidimPiecewiseMinorant_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hA : ∀ t ∈ T, (A t).PosDef) (x) :
    0 ≤ multidimPiecewiseMinorant φ A T hT x :=
  (multidimGaussMinorant_nonneg φ (hA hT.choose hT.choose_spec) x).trans
    (multidimGaussMinorant_le_piecewiseMinorant φ A hT hT.choose_spec x)

/-- Nonnegativity of `multidimPiecewiseMajorant` when `(B t).PosDef` for `t ∈ T`. -/
theorem multidimPiecewiseMajorant_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hB : ∀ t ∈ T, (B t).PosDef) (x) :
    0 ≤ multidimPiecewiseMajorant φ B T hT x :=
  Finset.le_inf' hT _ fun t ht ↦ multidimGaussMajorant_nonneg φ (hB t ht) x

/-- Strict positivity of `multidimPiecewiseMinorant` when `(A t).PosDef` for `t ∈ T`. -/
theorem multidimPiecewiseMinorant_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hA : ∀ t ∈ T, (A t).PosDef) (x) :
    0 < multidimPiecewiseMinorant φ A T hT x :=
  (multidimGaussMinorant_pos φ (hA hT.choose hT.choose_spec) x).trans_le
    (multidimGaussMinorant_le_piecewiseMinorant φ A hT hT.choose_spec x)

/-- Strict positivity of `multidimPiecewiseMajorant` when `(B t).PosDef` for `t ∈ T`. -/
theorem multidimPiecewiseMajorant_pos {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hB : ∀ t ∈ T, (B t).PosDef) (x) :
    0 < multidimPiecewiseMajorant φ B T hT x :=
  (Finset.lt_inf'_iff hT).mpr fun t ht ↦ multidimGaussMajorant_pos φ (hB t ht) x

/-- Pointwise minorant envelope bound `\underline{C}(x; T) \le \pi(x)`. -/
theorem multidimPiecewiseMinorant_le_unnormLogDensity {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT : T.Nonempty) (x) :
    multidimPiecewiseMinorant φ A T hT x ≤ multidimUnnormLogDensity φ x :=
  Finset.sup'_le hT _ fun t _ ↦ multidimGaussMinorant_le_unnormLogDensity hcurv t x

/-- Pointwise majorant envelope bound `\pi(x) \le \overline{C}(x; T)`. -/
theorem unnormLogDensity_le_multidimPiecewiseMajorant {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT : T.Nonempty) (x) :
    multidimUnnormLogDensity φ x ≤ multidimPiecewiseMajorant φ B T hT x :=
  Finset.le_inf' hT _ fun t _ ↦ unnormLogDensity_le_multidimGaussMajorant hcurv t x

/-- Combined envelope bracketing `\underline{C}(x; T) \le \pi(x) \le \overline{C}(x; T)`. -/
theorem multidimPiecewiseMinorant_le_unnormLogDensity_le_piecewiseMajorant {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (T) (hT : T.Nonempty) (x) :
    multidimPiecewiseMinorant φ A T hT x ≤ multidimUnnormLogDensity φ x ∧
      multidimUnnormLogDensity φ x ≤ multidimPiecewiseMajorant φ B T hT x :=
  ⟨multidimPiecewiseMinorant_le_unnormLogDensity hcurv T hT x,
    unnormLogDensity_le_multidimPiecewiseMajorant hcurv T hT x⟩

/-- Nonnegativity of `multidimEnvelopeGap` under Assumption 3. -/
theorem multidimEnvelopeGap_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) (T) (hT : T.Nonempty) (x) :
    0 ≤ multidimEnvelopeGap φ A B T hT x :=
  sub_nonneg.mpr ((multidimPiecewiseMinorant_le_unnormLogDensity hcurv T hT x).trans
    (unnormLogDensity_le_multidimPiecewiseMajorant hcurv T hT x))

/-- Continuity of `multidimPiecewiseMinorant φ A T hT`. -/
theorem continuous_multidimPiecewiseMinorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) :
    Continuous (multidimPiecewiseMinorant φ A T hT) :=
  (Continuous.finset_sup' hT fun t _ ↦ continuous_multidimGaussMinorant φ A t).congr
    fun x ↦ Finset.sup'_apply hT _ x

/-- Continuity of `multidimPiecewiseMajorant φ B T hT`. -/
theorem continuous_multidimPiecewiseMajorant {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) :
    Continuous (multidimPiecewiseMajorant φ B T hT) :=
  (Continuous.finset_inf' hT fun t _ ↦ continuous_multidimGaussMajorant φ B t).congr
    fun x ↦ Finset.inf'_apply hT _ x

/-- Continuity of `multidimEnvelopeGap φ A B T hT`. -/
theorem continuous_multidimEnvelopeGap {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) :
    Continuous (multidimEnvelopeGap φ A B T hT) :=
  (continuous_multidimPiecewiseMajorant φ B T hT).sub
    (continuous_multidimPiecewiseMinorant φ A T hT)

/-- Tangency interpolation `\underline{C}(t; T) = \pi(t)` for every `t ∈ T`. -/
theorem multidimPiecewiseMinorant_mem_eq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {t} (ht : t ∈ T) :
    multidimPiecewiseMinorant φ A T hT t = multidimUnnormLogDensity φ t :=
  le_antisymm (multidimPiecewiseMinorant_le_unnormLogDensity hcurv T hT t)
    ((multidimGaussMinorant_self φ (hcurv.2 t).1).symm.trans_le
      (multidimGaussMinorant_le_piecewiseMinorant φ A hT ht t))

/-- Tangency interpolation `\overline{C}(t; T) = \pi(t)` for every `t ∈ T`. -/
theorem multidimPiecewiseMajorant_mem_eq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {t} (ht : t ∈ T) :
    multidimPiecewiseMajorant φ B T hT t = multidimUnnormLogDensity φ t :=
  le_antisymm ((multidimPiecewiseMajorant_le_gaussMajorant φ B hT ht t).trans_eq
    (multidimGaussMajorant_self φ (hcurv.2 t).2.1))
    (unnormLogDensity_le_multidimPiecewiseMajorant hcurv T hT t)

/-- Subset monotonicity of `multidimPiecewiseMinorant`. -/
theorem multidimPiecewiseMinorant_mono {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (hsub : T₁ ⊆ T₂) (x) :
    multidimPiecewiseMinorant φ A T₁ hT₁ x ≤ multidimPiecewiseMinorant φ A T₂ hT₂ x :=
  Finset.sup'_le hT₁ _ fun _ ht ↦ multidimGaussMinorant_le_piecewiseMinorant φ A hT₂ (hsub ht) x

/-- Subset antitonicity of `multidimPiecewiseMajorant`. -/
theorem multidimPiecewiseMajorant_anti {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (hsub : T₁ ⊆ T₂) (x) :
    multidimPiecewiseMajorant φ B T₂ hT₂ x ≤ multidimPiecewiseMajorant φ B T₁ hT₁ x :=
  Finset.le_inf' hT₁ _ fun _ ht ↦ multidimPiecewiseMajorant_le_gaussMajorant φ B hT₂ (hsub ht) x

private lemma aestronglyMeasurable_posPart {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable f⁺ volume :=
  ((continuous_id : Continuous fun y : ℝ ↦ y).max continuous_const).comp_aestronglyMeasurable hf

private lemma aestronglyMeasurable_negPart {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable f⁻ volume :=
  (continuous_neg.max continuous_const).comp_aestronglyMeasurable hf

private lemma posPart_abs_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} {k : ℕ}
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) (x) :
    |f⁺ x| ≤ C * (1 + ‖x‖ ^ k) := by
  rw [abs_of_nonneg (posPart_nonneg f x), Pi.posPart_apply]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hb x)

private lemma negPart_abs_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} {k : ℕ}
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) (x) :
    |f⁻ x| ≤ C * (1 + ‖x‖ ^ k) := by
  rw [abs_of_nonneg (negPart_nonneg f x), Pi.negPart_apply]
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hb x)

/-- Integrability of `x ↦ g x * multidimPiecewiseMinorant φ A T hT x` whenever `(A t).PosDef`
for all `t ∈ T` and `g` is `AEStronglyMeasurable` with polynomial growth. -/
theorem integrable_mul_multidimPiecewiseMinorant_of_norm_le {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hA : ∀ t ∈ T, (A t).PosDef)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |g x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      g x * multidimPiecewiseMinorant φ A T hT x) := by
  refine (integrable_finsetSum T fun t ht ↦ integrable_mul_multidimGaussMinorant_of_norm_le φ
      (hA t ht) (continuous_abs.comp_aestronglyMeasurable hg)
      fun x ↦ by simpa only [abs_abs] using hbound x).mono'
    (hg.mul (continuous_multidimPiecewiseMinorant φ A T hT).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multidimPiecewiseMinorant_nonneg φ hT hA x),
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sup'_le hT _ fun t ht ↦
    Finset.single_le_sum (fun s hs ↦ multidimGaussMinorant_nonneg φ (hA s hs) x) ht)
    (abs_nonneg _)

/-- Integrability of `x ↦ g x * multidimPiecewiseMajorant φ B T hT x` whenever `(B t).PosDef`
for all `t ∈ T` and `g` is `AEStronglyMeasurable` with polynomial growth. -/
theorem integrable_mul_multidimPiecewiseMajorant_of_norm_le {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) (hB : ∀ t ∈ T, (B t).PosDef)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |g x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      g x * multidimPiecewiseMajorant φ B T hT x) := by
  refine (integrable_mul_multidimGaussMajorant_of_norm_le φ (hB hT.choose hT.choose_spec)
      (continuous_abs.comp_aestronglyMeasurable hg)
      fun x ↦ by simpa only [abs_abs] using hbound x).mono'
    (hg.mul (continuous_multidimPiecewiseMajorant φ B T hT).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multidimPiecewiseMajorant_nonneg φ hT hB x)]
  exact mul_le_mul_of_nonneg_left
    (multidimPiecewiseMajorant_le_gaussMajorant φ B hT hT.choose_spec x) (abs_nonneg _)

/-- Printed compound lower bound in `07_multidimensionnal_case.tex:107`, which subtracts
`\int f^- \underline{C}` instead of `\int f^- \overline{C}`. -/
def multidimCompoundLowerPrinted {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin d), f⁺ x * multidimPiecewiseMinorant φ A T hT x) -
    ∫ x : EuclideanSpace ℝ (Fin d), f⁻ x * multidimPiecewiseMinorant φ A T hT x

/-- Printed compound upper bound in `07_multidimensionnal_case.tex:113`, which subtracts
`\int f^- \overline{C}` instead of `\int f^- \underline{C}`. -/
def multidimCompoundUpperPrinted {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin d), f⁺ x * multidimPiecewiseMajorant φ B T hT x) -
    ∫ x : EuclideanSpace ℝ (Fin d), f⁻ x * multidimPiecewiseMajorant φ B T hT x

/-- Repaired multidimensional compound lower bound `\underline{\mathcal{I}}(T)`:
`\int f^+ \underline{C} - \int f^- \overline{C}`. -/
def multidimCompoundLowerBound {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin d), f⁺ x * multidimPiecewiseMinorant φ A T hT x) -
    ∫ x : EuclideanSpace ℝ (Fin d), f⁻ x * multidimPiecewiseMajorant φ B T hT x

/-- Repaired multidimensional compound upper bound `\overline{\mathcal{I}}(T)`:
`\int f^+ \overline{C} - \int f^- \underline{C}`. -/
def multidimCompoundUpperBound {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin d), f⁺ x * multidimPiecewiseMajorant φ B T hT x) -
    ∫ x : EuclideanSpace ℝ (Fin d), f⁻ x * multidimPiecewiseMinorant φ A T hT x

/-- Compound enclosure gap `G(T) = \overline{\mathcal{I}}(T) - \underline{\mathcal{I}}(T)`. -/
def multidimCompoundGap {d : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) : ℝ :=
  multidimCompoundUpperBound f φ A B T hT - multidimCompoundLowerBound f φ A B T hT

private lemma inner_diagonal_toEuclideanLin {d : ℕ} (κ : Fin d → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, (Matrix.diagonal κ).toEuclideanLin z⟫ = ∑ i : Fin d, κ i * z i ^ 2 := by
  have hr := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) κ z
  rw [RCLike.re_to_real, real_inner_comm] at hr
  simpa [Real.norm_eq_abs, sq_abs, mul_comm] using hr

private lemma inner_const_diagonal {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, (Matrix.diagonal (fun _ : Fin d ↦ c)).toEuclideanLin z⟫ = c * ‖z‖ ^ 2 := by
  rw [inner_diagonal_toEuclideanLin, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

private lemma integral_pos_of_continuous_nonneg_pos_at {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_i : Integrable g) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < g x₀) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), g x := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | g x₀ / 2 < g x}
  have hUo : IsOpen U := isOpen_lt continuous_const hg_c
  have hUp := hUo.measure_pos volume ⟨x₀, show g x₀ / 2 < g x₀ by linarith⟩
  have hUt : volume U < ⊤ := by
    have hle : ENNReal.ofReal (g x₀ / 2) * volume U ≤ ∫⁻ x in U, ‖g x‖ₑ :=
      (setLIntegral_const U _).symm.trans_le (setLIntegral_mono' hUo.measurableSet fun x hx ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (hg_nn x)]; exact ENNReal.ofReal_le_ofReal hx.le)
    rcases ENNReal.mul_lt_top_iff.mp
        (hle.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hg_i.2)) with ⟨_, hU⟩ | h0 | h0
    · exact hU
    · exact absurd h0 (ENNReal.ofReal_pos.mpr (half_pos hx₀)).ne'
    · exfalso; rw [h0] at hUp; exact lt_irrefl 0 hUp
  refine (mul_pos (ENNReal.toReal_pos hUp.ne' hUt.ne) (half_pos hx₀)).trans_le
    ((le_trans (le_of_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real_def]))
      (setIntegral_mono_on (integrableOn_const hUt.ne) hg_i.integrableOn hUo.measurableSet
        fun _ hx ↦ le_of_lt hx)).trans (setIntegral_le_integral hg_i (ae_of_all _ hg_nn)))

private lemma integral_lt_of_continuous_le {d : ℕ} {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_c : Continuous g) (hh_c : Continuous h) (hg_i : Integrable g) (hh_i : Integrable h)
    (hle : ∀ x, g x ≤ h x) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : g x₀ < h x₀) :
    (∫ x, g x) < ∫ x, h x := by
  have hp := integral_pos_of_continuous_nonneg_pos_at (hh_c.sub hg_c)
    (fun x ↦ sub_nonneg.mpr (hle x)) (hh_i.sub hg_i) (sub_pos.mpr hx₀)
  have hs := integral_sub hh_i hg_i; change 0 < ∫ x, (h x - g x) at hp; linarith

private abbrev halfNormPhi : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2
private abbrev halfNormA : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal (fun _ ↦ 2)
private abbrev halfNormB : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.diagonal (fun _ ↦ 1 / 2)
private abbrev halfNormT : Finset (EuclideanSpace ℝ (Fin 2)) := {0, EuclideanSpace.single 0 1}

private lemma hasMultidimCurvatureBounds_half_norm_sq :
    HasMultidimCurvatureBounds halfNormPhi halfNormA halfNormB ∧
      (∀ t, gradient halfNormPhi t = t) := by
  have hgrad : ∀ t : EuclideanSpace ℝ (Fin 2), HasGradientAt halfNormPhi t t := fun t ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq t).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp))
  refine ⟨⟨fun t ↦ (hgrad t).differentiableAt, fun t ↦
    ⟨Matrix.PosDef.diagonal fun _ ↦ two_pos, Matrix.PosDef.diagonal fun _ ↦ by norm_num,
      fun x ↦ ?_⟩⟩, fun t ↦ (hgrad t).gradient⟩
  have hns := norm_add_sq_real t (x - t); rw [add_sub_cancel] at hns
  rw [(hgrad t).gradient, inner_const_diagonal (1 / 2), inner_const_diagonal 2]
  dsimp only [halfNormPhi]; constructor <;> linarith [sq_nonneg ‖x - t‖]

private lemma half_norm_sq_integral_strict_sandwich :
    let hT : halfNormT.Nonempty := Finset.insert_nonempty 0 {EuclideanSpace.single 0 1}
    HasMultidimCurvatureBounds halfNormPhi halfNormA halfNormB ∧ halfNormT.card = 2 ∧
      (∫ x, multidimPiecewiseMinorant halfNormPhi halfNormA halfNormT hT x) <
        (∫ x, multidimUnnormLogDensity halfNormPhi x) ∧
      (∫ x, multidimUnnormLogDensity halfNormPhi x) <
        ∫ x, multidimPiecewiseMajorant halfNormPhi halfNormB halfNormT hT x := by
  intro hT
  obtain ⟨hcurv, hgrad⟩ := hasMultidimCurvatureBounds_half_norm_sq
  have ht_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  let x₀ : EuclideanSpace ℝ (Fin 2) := -(EuclideanSpace.single 0 1)
  have hx₀_ne : ∀ t ∈ halfNormT, x₀ ≠ t := fun t ht h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rcases Finset.mem_insert.mp ht with rfl | ht1
    · simp [x₀] at h0
    · rw [Finset.mem_singleton.mp ht1] at h0; simp [x₀] at h0; linarith
  have hexp : ∀ t, halfNormPhi t + ⟪gradient halfNormPhi t, x₀ - t⟫ + 1 / 2 * ‖x₀ - t‖ ^ 2 =
      halfNormPhi x₀ := fun t ↦ by
    have hns := norm_add_sq_real t (x₀ - t); rw [add_sub_cancel] at hns
    rw [hgrad t]; dsimp only [halfNormPhi]; linarith
  have hC_lt : multidimPiecewiseMinorant halfNormPhi halfNormA halfNormT hT x₀ <
      multidimUnnormLogDensity halfNormPhi x₀ := by
    rw [multidimPiecewiseMinorant, Finset.sup'_lt_iff]; intro t ht
    rw [multidimGaussMinorant_eq_exp halfNormPhi (hcurv.2 t).1 x₀, multidimUnnormLogDensity,
      Real.exp_lt_exp, inner_const_diagonal 2]
    linarith [hexp t, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx₀_ne t ht)))]
  have hC_gt : multidimUnnormLogDensity halfNormPhi x₀ <
      multidimPiecewiseMajorant halfNormPhi halfNormB halfNormT hT x₀ := by
    rw [multidimPiecewiseMajorant, Finset.lt_inf'_iff]; intro t ht
    rw [multidimGaussMajorant_eq_exp halfNormPhi (hcurv.2 t).2.1 x₀, multidimUnnormLogDensity,
      Real.exp_lt_exp, inner_const_diagonal (1 / 2)]
    linarith [hexp t, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx₀_ne t ht)))]
  have h1m : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) volume :=
    continuous_const.aestronglyMeasurable
  have hpi := (integrable_mul_multidimUnnormLogDensity hcurv h1m (C := 1) (k := 0)
    fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _)
  exact ⟨hcurv, Finset.card_pair ht_ne,
    integral_lt_of_continuous_le (continuous_multidimPiecewiseMinorant _ _ _ hT)
      (continuous_multidimUnnormLogDensity hcurv.1.continuous)
      ((integrable_mul_multidimPiecewiseMinorant_of_norm_le halfNormPhi hT
        (fun t _ ↦ (hcurv.2 t).1) h1m (C := 1) (k := 0)
        fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _))
      hpi (multidimPiecewiseMinorant_le_unnormLogDensity hcurv _ hT) hC_lt,
    integral_lt_of_continuous_le (continuous_multidimUnnormLogDensity hcurv.1.continuous)
      (continuous_multidimPiecewiseMajorant _ _ _ hT) hpi
      ((integrable_mul_multidimPiecewiseMajorant_of_norm_le halfNormPhi hT
        (fun t _ ↦ (hcurv.2 t).2.1) h1m (C := 1) (k := 0)
        fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _))
      (unnormLogDensity_le_multidimPiecewiseMajorant hcurv _ hT) hC_gt⟩

/-- Concrete counterexample to the printed sign-split lower bound in
`07_multidimensionnal_case.tex:107` (`\eqref{eq:Id_bounds_multidim}`): on `d = 2` with
`M = 2` tangency points, `φ(x) = \frac{1}{2}\|x\|^2` satisfying Assumptions 3 and 4, and
`f(x) = -1` (so `f^+ = 0, f^- = 1`), the printed lower bound strictly exceeds `\int f \pi`. -/
theorem not_multidimBracketing_printed_of_neg_part :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal (fun _ ↦ 2)
    let B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal (fun _ ↦ 1 / 2)
    let t₀ : EuclideanSpace ℝ (Fin 2) := 0
    let t₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := {t₀, t₁}
    let hT : T.Nonempty := Finset.insert_nonempty t₀ {t₁}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    HasMultidimCurvatureBounds φ A B ∧ T.card = 2 ∧
      multidimMomentIntegral f φ < multidimCompoundLowerPrinted f φ A T hT := by
  intro φ A B t₀ t₁ T hT f
  obtain ⟨hcurv, hcard, hlt, _⟩ := half_norm_sq_integral_strict_sandwich
  have hI : multidimMomentIntegral f φ = - ∫ x, multidimUnnormLogDensity φ x := by
    simp [multidimMomentIntegral, f, integral_neg]
  simp only [multidimCompoundLowerPrinted, show ∀ x, f⁺ x = 0 from fun _ ↦ by simp [f],
    show ∀ x, f⁻ x = 1 from fun _ ↦ by simp [f], zero_mul, one_mul, integral_zero, zero_sub]
  exact ⟨hcurv, hcard, by linarith⟩

/-- Dual counterexample to the printed sign-split upper bound in
`07_multidimensionnal_case.tex:113` (`\eqref{eq:Id_bar_bounds_multidim}`). -/
theorem not_multidimBracketing_upper_printed_of_neg_part :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal (fun _ ↦ 2)
    let B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal (fun _ ↦ 1 / 2)
    let t₀ : EuclideanSpace ℝ (Fin 2) := 0
    let t₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := {t₀, t₁}
    let hT : T.Nonempty := Finset.insert_nonempty t₀ {t₁}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    HasMultidimCurvatureBounds φ A B ∧ T.card = 2 ∧
      multidimCompoundUpperPrinted f φ B T hT < multidimMomentIntegral f φ := by
  intro φ A B t₀ t₁ T hT f
  obtain ⟨hcurv, hcard, _, hlt⟩ := half_norm_sq_integral_strict_sandwich
  have hI : multidimMomentIntegral f φ = - ∫ x, multidimUnnormLogDensity φ x := by
    simp [multidimMomentIntegral, f, integral_neg]
  simp only [multidimCompoundUpperPrinted, show ∀ x, f⁺ x = 0 from fun _ ↦ by simp [f],
    show ∀ x, f⁻ x = 1 from fun _ ↦ by simp [f], zero_mul, one_mul, integral_zero, zero_sub]
  exact ⟨hcurv, hcard, by linarith⟩

private lemma multidim_pos_neg_integrables {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hb : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x ↦ f⁺ x * multidimPiecewiseMinorant φ A T hT x) ∧
      Integrable (fun x ↦ f⁻ x * multidimPiecewiseMinorant φ A T hT x) ∧
      Integrable (fun x ↦ f⁺ x * multidimPiecewiseMajorant φ B T hT x) ∧
      Integrable (fun x ↦ f⁻ x * multidimPiecewiseMajorant φ B T hT x) :=
  ⟨integrable_mul_multidimPiecewiseMinorant_of_norm_le φ hT (fun t _ ↦ (hcurv.2 t).1)
      (aestronglyMeasurable_posPart hf) (posPart_abs_le hb),
    integrable_mul_multidimPiecewiseMinorant_of_norm_le φ hT (fun t _ ↦ (hcurv.2 t).1)
      (aestronglyMeasurable_negPart hf) (negPart_abs_le hb),
    integrable_mul_multidimPiecewiseMajorant_of_norm_le φ hT (fun t _ ↦ (hcurv.2 t).2.1)
      (aestronglyMeasurable_posPart hf) (posPart_abs_le hb),
    integrable_mul_multidimPiecewiseMajorant_of_norm_le φ hT (fun t _ ↦ (hcurv.2 t).2.1)
      (aestronglyMeasurable_negPart hf) (negPart_abs_le hb)⟩

/-- Repaired multidimensional compound bracketing `\underline{\mathcal{I}}(T) \le \mathcal{I} \le
\overline{\mathcal{I}}(T)` under Assumption 3 for polynomially bounded measurable `f`. -/
theorem multidimCompoundLowerBound_le_integral_le_multidimCompoundUpperBound {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    multidimCompoundLowerBound f φ A B T hT ≤ multidimMomentIntegral f φ ∧
      multidimMomentIntegral f φ ≤ multidimCompoundUpperBound f φ A B T hT := by
  have hp := integrable_mul_multidimUnnormLogDensity hcurv (aestronglyMeasurable_posPart hf)
    (posPart_abs_le hbound)
  have hn := integrable_mul_multidimUnnormLogDensity hcurv (aestronglyMeasurable_negPart hf)
    (negPart_abs_le hbound)
  have hm_eq : multidimMomentIntegral f φ = (∫ x, f⁺ x * multidimUnnormLogDensity φ x) -
      ∫ x, f⁻ x * multidimUnnormLogDensity φ x := by
    rw [multidimMomentIntegral, ← integral_sub hp hn]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← sub_mul, Pi.posPart_apply, Pi.negPart_apply, posPart_sub_negPart])
  obtain ⟨hp_lo, hn_lo, hp_hi, hn_hi⟩ := multidim_pos_neg_integrables hcurv hT hf hbound
  have hmlo := multidimPiecewiseMinorant_le_unnormLogDensity hcurv T hT
  have hmhi := unnormLogDensity_le_multidimPiecewiseMajorant hcurv T hT
  rw [multidimCompoundLowerBound, multidimCompoundUpperBound, hm_eq]
  exact ⟨sub_le_sub (integral_mono hp_lo hp fun x ↦ mul_le_mul_of_nonneg_left (hmlo x)
      (posPart_nonneg f x)) (integral_mono hn hn_hi fun x ↦ mul_le_mul_of_nonneg_left
      (hmhi x) (negPart_nonneg f x)),
    sub_le_sub (integral_mono hp hp_hi fun x ↦ mul_le_mul_of_nonneg_left (hmhi x)
      (posPart_nonneg f x)) (integral_mono hn_lo hn fun x ↦ mul_le_mul_of_nonneg_left
      (hmlo x) (negPart_nonneg f x))⟩

/-- Exact integral identity `G(T) = \int_{\mathbb{R}^d} |f(x)| h(x; T)\,dx`. -/
theorem multidimCompoundGap_eq_integral_abs_mul_envelopeGap {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A B) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    multidimCompoundGap f φ A B T hT =
      ∫ x : EuclideanSpace ℝ (Fin d), |f x| * multidimEnvelopeGap φ A B T hT x := by
  obtain ⟨hp_lo, hn_lo, hp_hi, hn_hi⟩ := multidim_pos_neg_integrables hcurv hT hf hbound
  have hadd := integral_add (hp_hi.sub hp_lo) (hn_hi.sub hn_lo); simp only [Pi.sub_apply] at hadd
  rw [show (∫ x, |f x| * multidimEnvelopeGap φ A B T hT x) =
      ∫ x, (f⁺ x * multidimPiecewiseMajorant φ B T hT x -
        f⁺ x * multidimPiecewiseMinorant φ A T hT x +
        (f⁻ x * multidimPiecewiseMajorant φ B T hT x -
          f⁻ x * multidimPiecewiseMinorant φ A T hT x)) from
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [multidimEnvelopeGap]
        rw [← mul_sub, ← mul_sub, ← add_mul, Pi.posPart_apply, Pi.negPart_apply,
          posPart_add_negPart]),
    hadd, integral_sub hp_hi hp_lo, integral_sub hn_hi hn_lo,
    multidimCompoundGap, multidimCompoundUpperBound, multidimCompoundLowerBound]; ring

end MultidimEnvelopes

/-! ### Section 7.2b: Assumption 4, Factorization, Log-Linearization, and Power Diagrams -/

section Assumption4AndPowerDiagrams

/-- Assumption 4: homoscedastic positive diagonal curvature bounds `(\beta, \eta)`. -/
def HasHomoscedasticMultidimCurvature {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β η : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 < β i ∧ 0 < η i) ∧
    HasMultidimCurvatureBounds φ (fun _ ↦ Matrix.diagonal β) (fun _ ↦ Matrix.diagonal η)

/-- Coordinatewise strict positivity extracted from `HasHomoscedasticMultidimCurvature`. -/
theorem HasHomoscedasticMultidimCurvature.pos {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β η : Fin d → ℝ} (h : HasHomoscedasticMultidimCurvature φ β η) :
    ∀ i : Fin d, 0 < β i ∧ 0 < η i := h.1

/-- Underlying `HasMultidimCurvatureBounds` from `HasHomoscedasticMultidimCurvature`. -/
theorem HasHomoscedasticMultidimCurvature.curvatureBounds {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {β η : Fin d → ℝ}
    (h : HasHomoscedasticMultidimCurvature φ β η) :
    HasMultidimCurvatureBounds φ (fun _ ↦ Matrix.diagonal β) (fun _ ↦ Matrix.diagonal η) := h.2

private lemma inv_diagonal_pos {d : ℕ} {κ : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) :
    (Matrix.diagonal κ)⁻¹ = Matrix.diagonal (fun i ↦ (κ i)⁻¹) :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hκ i).ne'
    · rfl)

private lemma inv_diagonal_inv_pos {d : ℕ} {κ : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) :
    (Matrix.diagonal (fun i ↦ (κ i)⁻¹))⁻¹ = Matrix.diagonal κ := by
  rw [inv_diagonal_pos fun i ↦ inv_pos.mpr (hκ i)]; simp_rw [inv_inv]

/-- Coordinate-wise factorization of `multivariateGaussianPDFReal` for a diagonal precision
covariance `S = \mathrm{Diag}(\beta_i^{-1})`. -/
theorem multivariateGaussianPDFReal_diagonal_inv_eq_prod {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) {β : Fin d → ℝ} (hβ : ∀ i : Fin d, 0 < β i)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal u (Matrix.diagonal (fun i ↦ (β i)⁻¹)) x =
      ∏ i : Fin d, gaussDensity (u i) (1 / Real.sqrt (β i)) (x i) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, inv_diagonal_inv_pos hβ, Matrix.det_diagonal, inner_diagonal_toEuclideanLin]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq : ∀ i : Fin d, (1 / Real.sqrt (β i)) ^ 2 = (β i)⁻¹ := fun i ↦ by
    rw [one_div, inv_pow, Real.sq_sqrt (hβ i).le]
  rw [show (2 * Real.pi) ^ (-(d : ℝ) / 2) = ∏ _i : Fin d, (2 * Real.pi) ^ (-(1 : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul hpi.le]; congr 1; ring,
    ← Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ (inv_pos.mpr (hβ i)).le),
    show Real.exp (-(∑ i : Fin d, β i * (x - u) i ^ 2) / 2) =
        ∏ i : Fin d, Real.exp (-(x i - u i) ^ 2 / (2 * (1 / Real.sqrt (β i)) ^ 2)) by
      rw [← Real.exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.sub_apply, hsq i]; field_simp [(hβ i).ne']),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussDensity_apply, hsq i, Real.sqrt_eq_rpow, ← Real.rpow_neg (by have := hβ i; positivity),
    Real.mul_rpow hpi.le (inv_nonneg.mpr (hβ i).le)]; congr 2 <;> ring

/-- Coordinate-wise factorization of `multidimGaussMinorant` for `A(t) = \mathrm{Diag}(\beta)`. -/
theorem multidimGaussMinorant_diag_eq_prod {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {β : Fin d → ℝ} (hβ : ∀ i : Fin d, 0 < β i) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal β) t x =
      multidimMinorantScale φ (fun _ ↦ Matrix.diagonal β) t * ∏ i : Fin d, gaussDensity
        (multidimMinorantMean φ (fun _ ↦ Matrix.diagonal β) t i) (1 / Real.sqrt (β i)) (x i) := by
  dsimp only [multidimGaussMinorant, multidimMinorantSigma]
  rw [inv_diagonal_pos hβ, multivariateGaussianPDFReal_diagonal_inv_eq_prod _ hβ x]

/-- Coordinate-wise factorization of `multidimGaussMajorant` for `B(t) = \mathrm{Diag}(\eta)`. -/
theorem multidimGaussMajorant_diag_eq_prod {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : Fin d → ℝ} (hη : ∀ i : Fin d, 0 < η i) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) t x =
      multidimMajorantScale φ (fun _ ↦ Matrix.diagonal η) t * ∏ i : Fin d, gaussDensity
        (multidimMajorantMean φ (fun _ ↦ Matrix.diagonal η) t i) (1 / Real.sqrt (η i)) (x i) :=
  multidimGaussMinorant_diag_eq_prod φ hη t x

/-- Log-linearization affine weight `\omega_m = \mathrm{Diag}(\kappa)\underline{u}(t_m)`. -/
def multidimAffineWeight {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (κ : Fin d → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Matrix.diagonal κ).toEuclideanLin (multidimMinorantMean φ (fun _ ↦ Matrix.diagonal κ) t)

/-- Log-linearization affine offset `\alpha_m` from Eq. (369)-(370). -/
def multidimAffineOffset {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (κ : Fin d → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (multidimMinorantScale φ (fun _ ↦ Matrix.diagonal κ) t) -
    1 / 2 * ⟪multidimMinorantMean φ (fun _ ↦ Matrix.diagonal κ) t,
      (Matrix.diagonal κ).toEuclideanLin (multidimMinorantMean φ (fun _ ↦ Matrix.diagonal κ) t)⟫ -
    (d : ℝ) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log (Matrix.diagonal κ).det

/-- Single-component log-linearization identity for diagonal curvature `κ` (`0 < κ i`). -/
theorem log_multidimGaussMinorant_diag_eq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {κ : Fin d → ℝ} (hκ : ∀ i : Fin d, 0 < κ i) (t x : EuclideanSpace ℝ (Fin d)) :
    Real.log (multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal κ) t x) =
      -(1 / 2 : ℝ) * (∑ i : Fin d, κ i * x i ^ 2) +
        (⟪multidimAffineWeight φ κ t, x⟫ + multidimAffineOffset φ κ t) := by
  have hD : (Matrix.diagonal κ).PosDef := Matrix.PosDef.diagonal hκ
  have hpos_C : 0 < multidimMinorantScale φ (fun _ ↦ Matrix.diagonal κ) t :=
    multidimMinorantScale_pos φ hD
  have hdet : ((Matrix.diagonal κ)⁻¹).det = ((Matrix.diagonal κ).det)⁻¹ := by
    rw [inv_diagonal_pos hκ, Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_inv_distrib]
  have hdetp : 0 < ((Matrix.diagonal κ)⁻¹).det := hdet ▸ inv_pos.mpr hD.det_pos
  have hpi : 0 < 2 * Real.pi := by positivity
  dsimp only [multidimGaussMinorant, multidimMinorantSigma]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, matrix_inv_inv_of_posDef hD]
  set u := multidimMinorantMean φ (fun _ ↦ Matrix.diagonal κ) t
  have hpp : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((Matrix.diagonal κ)⁻¹).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪x - u, (Matrix.diagonal κ).toEuclideanLin (x - u)⟫ / 2) := by positivity
  rw [Real.log_mul hpos_C.ne' hpp.ne', Real.log_mul (mul_pos (Real.rpow_pos_of_pos hpi _)
      (Real.rpow_pos_of_pos hdetp _)).ne' (Real.exp_pos _).ne', Real.log_mul
      (Real.rpow_pos_of_pos hpi _).ne' (Real.rpow_pos_of_pos hdetp _).ne',
    Real.log_rpow hpi, Real.log_rpow hdetp, Real.log_exp, hdet, Real.log_inv,
    show ⟪x - u, (Matrix.diagonal κ).toEuclideanLin (x - u)⟫ =
        ⟪x, (Matrix.diagonal κ).toEuclideanLin x⟫ - 2 * ⟪(Matrix.diagonal κ).toEuclideanLin u, x⟫ +
          ⟪u, (Matrix.diagonal κ).toEuclideanLin u⟫ by
      have hadj := LinearMap.adjoint_inner_right (Matrix.diagonal κ).toEuclideanLin u x
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hD.isHermitian.eq] at hadj
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hadj,
        real_inner_comm x ((Matrix.diagonal κ).toEuclideanLin u)]; ring,
    inner_diagonal_toEuclideanLin]
  dsimp only [multidimAffineWeight, multidimAffineOffset]; ring

private lemma log_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) : Real.log (s.sup' hs g) = s.sup' hs (fun i ↦ Real.log (g i)) :=
  let ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs g
  le_antisymm (heq ▸ Finset.le_sup' (fun i ↦ Real.log (g i)) hi₀)
    (Finset.sup'_le hs _ fun i hi ↦ Real.log_le_log (hg i hi) (Finset.le_sup' g hi))

private lemma log_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) : Real.log (s.inf' hs g) = s.inf' hs (fun i ↦ Real.log (g i)) :=
  let ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
  le_antisymm (Finset.le_inf' hs _ fun _ hi ↦ Real.log_le_log ((Finset.lt_inf'_iff hs).mpr hg)
    (Finset.inf'_le g hi)) (heq ▸ Finset.inf'_le (fun i ↦ Real.log (g i)) hi₀)

private lemma finset_sup'_const_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℝ)
    (g : ι → ℝ) : s.sup' hs (fun i ↦ c + g i) = c + s.sup' hs g :=
  let ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs g
  le_antisymm (Finset.sup'_le hs _ fun _ hi ↦ add_le_add_right (Finset.le_sup' g hi) c)
    (heq ▸ Finset.le_sup' (fun i ↦ c + g i) hi₀)

private lemma finset_inf'_const_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℝ)
    (g : ι → ℝ) : s.inf' hs (fun i ↦ c + g i) = c + s.inf' hs g :=
  let ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
  le_antisymm (heq ▸ Finset.inf'_le (fun i ↦ c + g i) hi₀)
    (Finset.le_inf' hs _ fun _ hi ↦ add_le_add_right (Finset.inf'_le g hi) c)

/-- Log-linearization Eq. (362)-(370) for `multidimPiecewiseMinorant` under diagonal curvature. -/
theorem log_multidimPiecewiseMinorant_eq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {β : Fin d → ℝ} (hβ : ∀ i : Fin d, 0 < β i)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (multidimPiecewiseMinorant φ (fun _ ↦ Matrix.diagonal β) T hT x) =
      -(1 / 2 : ℝ) * (∑ i : Fin d, β i * x i ^ 2) +
        T.sup' hT (fun t ↦ ⟪multidimAffineWeight φ β t, x⟫ + multidimAffineOffset φ β t) := by
  rw [multidimPiecewiseMinorant,
    log_finset_sup' hT _ (fun t _ ↦ multidimGaussMinorant_pos φ (Matrix.PosDef.diagonal hβ) x)]
  simp_rw [fun t ↦ log_multidimGaussMinorant_diag_eq φ hβ t x]; exact finset_sup'_const_add hT _ _

/-- Dual log-linearization for `multidimPiecewiseMajorant` under diagonal curvature. -/
theorem log_multidimPiecewiseMajorant_eq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : Fin d → ℝ} (hη : ∀ i : Fin d, 0 < η i)
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (multidimPiecewiseMajorant φ (fun _ ↦ Matrix.diagonal η) T hT x) =
      -(1 / 2 : ℝ) * (∑ i : Fin d, η i * x i ^ 2) +
        T.inf' hT (fun t ↦ ⟪multidimAffineWeight φ η t, x⟫ + multidimAffineOffset φ η t) := by
  rw [multidimPiecewiseMajorant,
    log_finset_inf' hT _ (fun t _ ↦ multidimGaussMajorant_pos φ (Matrix.PosDef.diagonal hη) x)]
  simp_rw [show ∀ t, Real.log (multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) t x) = _
    from fun t ↦ log_multidimGaussMinorant_diag_eq φ hη t x]; exact finset_inf'_const_add hT _ _

/-- Dominant affine cell `\underline{P}_m = \{x \mid \forall k, \langle \omega_k, x \rangle`
`+ \alpha_k \le \langle \omega_m, x \rangle + \alpha_m\}` (Eq. 375). -/
def multidimDominantCell {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d)) (α : ι → ℝ)
    (m : ι) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : ι, ⟪ω k, x⟫ + α k ≤ ⟪ω m, x⟫ + α m}

/-- Power-diagram site `s_m = \frac{1}{2} \omega_m` corresponding to affine weight `\omega_m`. -/
def multidimPowerSite {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d)) (m : ι) :
    EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ω m

/-- Power-diagram weight `w_m = \alpha_m + \|s_m\|^2` corresponding to `(ω_m, α_m)`. -/
def multidimPowerWeight {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d)) (α : ι → ℝ)
    (m : ι) : ℝ := α m + ‖multidimPowerSite ω m‖ ^ 2

/-- Laguerre power identity:
`laguerrePower (s_m) (w_m) x = \|x\|^2 - (\langle \omega_m, x \rangle + \alpha_m)`. -/
theorem laguerrePower_multidimPowerSite_eq {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d))
    (α : ι → ℝ) (m : ι) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.laguerrePower (multidimPowerSite ω m) (multidimPowerWeight ω α m) x =
      ‖x‖ ^ 2 - (⟪ω m, x⟫ + α m) := by
  rw [Metric.laguerrePower_eq_norm_sub_sq, norm_sub_sq_real, multidimPowerWeight,
    multidimPowerSite, inner_smul_right, real_inner_comm x (ω m)]; ring

/-- Equivalence of the dominant affine cell Eq. (375) with `Metric.powerCell`. -/
theorem multidimDominantCell_eq_powerCell {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d))
    (α : ι → ℝ) (m : ι) :
    multidimDominantCell ω α m =
      Metric.powerCell (multidimPowerSite ω) (multidimPowerWeight ω α) m := by
  ext x; simp only [multidimDominantCell, Set.mem_ofPred_eq, Metric.mem_powerCell_iff,
    laguerrePower_multidimPowerSite_eq]
  exact ⟨fun h k ↦ by linarith [h k], fun h k ↦ by linarith [h k]⟩

/-- Convexity of `multidimDominantCell ω α m` via `Metric.convex_powerCell`. -/
theorem convex_multidimDominantCell {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d))
    (α : ι → ℝ) (m : ι) : Convex ℝ (multidimDominantCell ω α m) :=
  (multidimDominantCell_eq_powerCell ω α m).symm ▸ Metric.convex_powerCell _ _ m

/-- Closedness of `multidimDominantCell ω α m` via `Metric.isClosed_powerCell`. -/
theorem isClosed_multidimDominantCell {d : ℕ} {ι : Type*} (ω : ι → EuclideanSpace ℝ (Fin d))
    (α : ι → ℝ) (m : ι) : IsClosed (multidimDominantCell ω α m) :=
  (multidimDominantCell_eq_powerCell ω α m).symm ▸ Metric.isClosed_powerCell _ _ m

/-- On `Metric.lexLaguerreCell` of `(multidimPowerSite ω, multidimPowerWeight ω α)`,
`multidimPiecewiseMinorant` coincides with `multidimGaussMinorant ... (t m)`. -/
theorem multidimPiecewiseMinorant_eq_on_lexLaguerreCell {d M : ℕ} [NeZero M]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {β : Fin d → ℝ} (hβ : ∀ i : Fin d, 0 < β i)
    (t : Fin M → EuclideanSpace ℝ (Fin d)) {m : Fin M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.lexLaguerreCell
      (multidimPowerSite (fun j ↦ multidimAffineWeight φ β (t j)))
      (multidimPowerWeight (fun j ↦ multidimAffineWeight φ β (t j))
        (fun j ↦ multidimAffineOffset φ β (t j))) m) :
    multidimPiecewiseMinorant φ (fun _ ↦ Matrix.diagonal β)
        (Finset.univ.image t) (Finset.univ_nonempty.image t) x =
      multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal β) (t m) x := by
  have hxpow := Metric.lexLaguerreCell_subset_powerCell _ _ m hx
  rw [← multidimDominantCell_eq_powerCell] at hxpow
  refine le_antisymm (Finset.sup'_le _ _ fun s hs ↦ ?_)
    (multidimGaussMinorant_le_piecewiseMinorant φ _ _ (Finset.mem_image_of_mem t (by simp)) x)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
  have hp : ∀ j, 0 < multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal β) (t j) x :=
    fun j ↦ multidimGaussMinorant_pos φ (Matrix.PosDef.diagonal hβ) x
  rw [← Real.log_le_log_iff (hp k) (hp m), log_multidimGaussMinorant_diag_eq φ hβ (t k) x,
    log_multidimGaussMinorant_diag_eq φ hβ (t m) x]; linarith [hxpow k]

/-- On the dual `Metric.lexLaguerreCell` (negated affine terms `(-ω, -α)`),
`multidimPiecewiseMajorant` coincides with `multidimGaussMajorant ... (t m)`. -/
theorem multidimPiecewiseMajorant_eq_on_lexLaguerreCell {d M : ℕ} [NeZero M]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {η : Fin d → ℝ} (hη : ∀ i : Fin d, 0 < η i)
    (t : Fin M → EuclideanSpace ℝ (Fin d)) {m : Fin M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.lexLaguerreCell
      (multidimPowerSite (fun j ↦ -multidimAffineWeight φ η (t j)))
      (multidimPowerWeight (fun j ↦ -multidimAffineWeight φ η (t j))
        (fun j ↦ -multidimAffineOffset φ η (t j))) m) :
    multidimPiecewiseMajorant φ (fun _ ↦ Matrix.diagonal η)
        (Finset.univ.image t) (Finset.univ_nonempty.image t) x =
      multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) (t m) x := by
  have hxpow := Metric.lexLaguerreCell_subset_powerCell _ _ m hx
  rw [← multidimDominantCell_eq_powerCell] at hxpow
  refine le_antisymm (multidimPiecewiseMajorant_le_gaussMajorant φ _ _
    (Finset.mem_image_of_mem t (by simp)) x) (Finset.le_inf' _ _ fun s hs ↦ ?_)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
  have hp : ∀ j, 0 < multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) (t j) x :=
    fun j ↦ multidimGaussMajorant_pos φ (Matrix.PosDef.diagonal hη) x
  have haff := hxpow k; simp only [inner_neg_left] at haff
  rw [← Real.log_le_log_iff (hp m) (hp k)]
  change Real.log (multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal η) (t m) x) ≤
    Real.log (multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal η) (t k) x)
  rw [log_multidimGaussMinorant_diag_eq φ hη (t m) x,
    log_multidimGaussMinorant_diag_eq φ hη (t k) x]; linarith

private lemma setIntegral_eq_sum_lexLaguerreCell_of_eq {d M : ℕ} [NeZero M]
    (s : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin M → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IntegrableOn F K volume)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (heq : ∀ m : Fin M, ∀ x ∈ Metric.lexLaguerreCell s w m, F x = G m x) :
    ∫ x in K, F x = ∑ m : Fin M, ∫ x in K ∩ Metric.lexLaguerreCell s w m, G m x := by
  let C : Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ K ∩ Metric.lexLaguerreCell s w m
  have hC : ∀ m : Fin M, MeasurableSet (C m) :=
    fun m ↦ hK.inter (Metric.measurableSet_lexLaguerreCell s w m)
  rw [show ∫ x in K, F x = ∑ m : Fin M, ∫ x in C m, F x by
    rw [show K = ⋃ m : Fin M, C m by
      rw [← Set.inter_iUnion, Metric.iUnion_lexLaguerreCell, Set.inter_univ]]
    exact integral_iUnion_fintype hC (fun i j hij ↦ (Metric.pairwise_disjoint_lexLaguerreCell
      s w hij).mono Set.inter_subset_right Set.inter_subset_right)
      fun m ↦ hF.mono_set Set.inter_subset_left]
  exact Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun (hC m) fun x hx ↦ heq m x hx.2

/-- Power-diagram integral decomposition Eq. (390) for `multidimPiecewiseMinorant`. -/
theorem setIntegral_multidimPiecewiseMinorant_eq_sum_lexLaguerreCell {d M : ℕ} [NeZero M]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {β : Fin d → ℝ} (hβ : ∀ i : Fin d, 0 < β i)
    (t : Fin M → EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn (fun x ↦ g x * multidimPiecewiseMinorant φ
      (fun _ ↦ Matrix.diagonal β) (Finset.univ.image t) (Finset.univ_nonempty.image t) x)
      K volume) :
    ∫ x in K, g x * multidimPiecewiseMinorant φ (fun _ ↦ Matrix.diagonal β)
        (Finset.univ.image t) (Finset.univ_nonempty.image t) x =
      ∑ m : Fin M, ∫ x in K ∩ Metric.lexLaguerreCell
          (multidimPowerSite (fun j ↦ multidimAffineWeight φ β (t j)))
          (multidimPowerWeight (fun j ↦ multidimAffineWeight φ β (t j))
            (fun j ↦ multidimAffineOffset φ β (t j))) m,
        g x * multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal β) (t m) x :=
  setIntegral_eq_sum_lexLaguerreCell_of_eq _ _ hK hg _ fun m x hx ↦ by
    rw [multidimPiecewiseMinorant_eq_on_lexLaguerreCell φ hβ t hx]

/-- Dual power-diagram integral decomposition for `multidimPiecewiseMajorant`. -/
theorem setIntegral_multidimPiecewiseMajorant_eq_sum_lexLaguerreCell {d M : ℕ} [NeZero M]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {η : Fin d → ℝ} (hη : ∀ i : Fin d, 0 < η i)
    (t : Fin M → EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn (fun x ↦ g x * multidimPiecewiseMajorant φ
      (fun _ ↦ Matrix.diagonal η) (Finset.univ.image t) (Finset.univ_nonempty.image t) x)
      K volume) :
    ∫ x in K, g x * multidimPiecewiseMajorant φ (fun _ ↦ Matrix.diagonal η)
        (Finset.univ.image t) (Finset.univ_nonempty.image t) x =
      ∑ m : Fin M, ∫ x in K ∩ Metric.lexLaguerreCell
          (multidimPowerSite (fun j ↦ -multidimAffineWeight φ η (t j)))
          (multidimPowerWeight (fun j ↦ -multidimAffineWeight φ η (t j))
            (fun j ↦ -multidimAffineOffset φ η (t j))) m,
        g x * multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) (t m) x :=
  setIntegral_eq_sum_lexLaguerreCell_of_eq _ _ hK hg _ fun m x hx ↦ by
    rw [multidimPiecewiseMajorant_eq_on_lexLaguerreCell φ hη t hx]

end Assumption4AndPowerDiagrams

/-! ### Section 7.3: 2D Bayesian Logistic Regression Potential and Witness -/

section BayesianLogistic2D

/-- Bounded linear operator `\mathrm{Diag}(y) W : \mathbb{R}^2 \to \mathbb{R}^J` whose
operator norm enters `\beta` in Eq. (445). -/
def bayesianLogistic2DOp {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
  (Matrix.diagonal y * W).toEuclideanLin.toContinuousLinearMap

/-- Unnormalized 2D Bayesian logistic regression posterior density Eq. (426). -/
def bayesianLogistic2DDensity (A s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A * Real.exp (-(x 0) ^ 2 / (2 * s₁ ^ 2)) * Real.exp (-(x 1) ^ 2 / (2 * s₂ ^ 2)) *
    ∏ j : Fin J, Real.exp (-Real.log (1 + Real.exp (y j * (∑ i : Fin 2, W j i * x i))))

/-- Negative log-density potential `\phi(x)` of the 2D Bayesian logistic posterior Eq. (426). -/
def bayesianLogistic2DPotential (A s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / (2 * s₁ ^ 2) + (x 1) ^ 2 / (2 * s₂ ^ 2) +
    (∑ j : Fin J, Real.log (1 + Real.exp (y j * (∑ i : Fin 2, W j i * x i)))) - Real.log A

/-- Constant diagonal majorant curvature vector `\beta` from Eq. (445). -/
def bayesianLogistic2DBeta (s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ) :
    Fin 2 → ℝ :=
  ![1 / 4 * ‖bayesianLogistic2DOp y W‖ ^ 2 + 1 / s₁ ^ 2,
    1 / 4 * ‖bayesianLogistic2DOp y W‖ ^ 2 + 1 / s₂ ^ 2]

/-- Constant diagonal minorant curvature vector `\eta = (1/s_1^2, 1/s_2^2)` from Eq. (449). -/
def bayesianLogistic2DEta (s₁ s₂ : ℝ) : Fin 2 → ℝ := ![1 / s₁ ^ 2, 1 / s₂ ^ 2]

/-- First coordinate of `bayesianLogistic2DBeta`. -/
theorem bayesianLogistic2DBeta_zero (s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) :
    bayesianLogistic2DBeta s₁ s₂ y W 0 =
      1 / 4 * ‖bayesianLogistic2DOp y W‖ ^ 2 + 1 / s₁ ^ 2 := by
  simp only [bayesianLogistic2DBeta, Matrix.cons_val_zero]

/-- Second coordinate of `bayesianLogistic2DBeta`. -/
theorem bayesianLogistic2DBeta_one (s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) :
    bayesianLogistic2DBeta s₁ s₂ y W 1 =
      1 / 4 * ‖bayesianLogistic2DOp y W‖ ^ 2 + 1 / s₂ ^ 2 := by
  simp only [bayesianLogistic2DBeta, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- First coordinate of `bayesianLogistic2DEta`. -/
theorem bayesianLogistic2DEta_zero (s₁ s₂ : ℝ) : bayesianLogistic2DEta s₁ s₂ 0 = 1 / s₁ ^ 2 := by
  simp only [bayesianLogistic2DEta, Matrix.cons_val_zero]

/-- Second coordinate of `bayesianLogistic2DEta`. -/
theorem bayesianLogistic2DEta_one (s₁ s₂ : ℝ) : bayesianLogistic2DEta s₁ s₂ 1 = 1 / s₂ ^ 2 := by
  simp only [bayesianLogistic2DEta, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Coordinatewise ordering `η_i ≤ β_i` for 2D Bayesian logistic curvature. -/
theorem bayesianLogistic2DEta_le_bayesianLogistic2DBeta (s₁ s₂ : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) (i : Fin 2) :
    bayesianLogistic2DEta s₁ s₂ i ≤ bayesianLogistic2DBeta s₁ s₂ y W i := by
  fin_cases i <;> dsimp [bayesianLogistic2DEta, bayesianLogistic2DBeta] <;>
    linarith [sq_nonneg ‖bayesianLogistic2DOp y W‖]

/-- Identification `\exp(-\phi(x)) = p(x)` for `bayesianLogistic2DPotential` when `0 < A`. -/
theorem unnormLogDensity_bayesianLogistic2DPotential {A : ℝ} (hA : 0 < A) (s₁ s₂ : ℝ)
    {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    multidimUnnormLogDensity (bayesianLogistic2DPotential A s₁ s₂ y W) x =
      bayesianLogistic2DDensity A s₁ s₂ y W x := by
  rw [multidimUnnormLogDensity, bayesianLogistic2DPotential, bayesianLogistic2DDensity]
  rw [show -((x 0) ^ 2 / (2 * s₁ ^ 2) + (x 1) ^ 2 / (2 * s₂ ^ 2) +
        (∑ j : Fin J, Real.log (1 + Real.exp (y j * (∑ i : Fin 2, W j i * x i)))) - Real.log A) =
      Real.log A + (-(x 0) ^ 2 / (2 * s₁ ^ 2)) + (-(x 1) ^ 2 / (2 * s₂ ^ 2)) +
        ∑ j : Fin J, -Real.log (1 + Real.exp (y j * (∑ i : Fin 2, W j i * x i))) by
      rw [Finset.sum_neg_distrib]; ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hA, Real.exp_sum]

private def bayesianRowVec {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ) (j : Fin J) :
    EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ y j * W j i)

private lemma inner_bayesianRowVec {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ)
    (j : Fin J) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪bayesianRowVec y W j, x⟫ = y j * (∑ i : Fin 2, W j i * x i) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [bayesianRowVec, mul_comm, mul_assoc]

private lemma bayesianLogistic2DOp_apply {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin J) :
    bayesianLogistic2DOp y W z j = ⟪bayesianRowVec y W j, z⟫ := by
  rw [inner_bayesianRowVec, bayesianLogistic2DOp, LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply]; ring

private lemma hasGradientAt_coord_sq_div {s : ℝ} (hs : 0 < s) (i : Fin 2)
    (t : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2 / (2 * s ^ 2))
      ((t i / s ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ i) t := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)) t :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (EuclideanSpace.basisFun_inner (Fin 2) ℝ x i).symm)
  have h1d : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * s ^ 2)) (t i / s ^ 2) (t i) :=
    (((hasDerivAt_id (t i)).pow 2).div_const (2 * s ^ 2)).congr_deriv (by
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      field_simp [(sq_pos_of_pos hs).ne'])
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  refine (h1d.comp_hasFDerivAt t hlin).congr_fderiv ?_; ext v; simp

private lemma hasGradientAt_logistic_inner (a t : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + Real.exp ⟪a, x⟫))
      ((deriv logisticPotential ⟪a, t⟫) • a) t := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]; simp_rw [← logisticPotential_apply]
  refine (((differentiable_logisticPotential ⟪a, t⟫).hasDerivAt).comp_hasFDerivAt t
    (innerSL ℝ a).hasFDerivAt).congr_fderiv ?_; ext v; simp

private lemma hasGradientAt_bayesianLogistic2DPotential (A : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (bayesianLogistic2DPotential A s₁ s₂ y W)
      ((t 0 / s₁ ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (t 1 / s₂ ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 +
        ∑ j : Fin J, (deriv logisticPotential ⟪bayesianRowVec y W j, t⟫) •
          bayesianRowVec y W j) t := by
  have hf0 := (hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).mp (hasGradientAt_coord_sq_div hs₁ 0 t)
  have hf1 := (hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).mp (hasGradientAt_coord_sq_div hs₂ 1 t)
  have hfs := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) ↦
    (hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).mp
      (hasGradientAt_logistic_inner (bayesianRowVec y W j) t)
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  exact ((((hf0.add hf1).add hfs).sub_const (Real.log A)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp [bayesianLogistic2DPotential, inner_bayesianRowVec])).congr_fderiv
    (by simp [map_add, map_sum])

private lemma logisticPotential_convex_tangent (u v : ℝ) :
    logisticPotential v + deriv logisticPotential v * (u - v) ≤ logisticPotential u := by
  have hm : Monotone (deriv logisticPotential) := fun x₁ x₂ hx ↦ by
    rw [deriv_logisticPotential, deriv_logisticPotential,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_le_exp.mpr hx]
  rcases lt_trichotomy v u with hvu | rfl | huv
  · obtain ⟨c, hcu, hs⟩ := exists_hasDerivAt_eq_slope logisticPotential (deriv logisticPotential)
      hvu (fun x _ ↦ (differentiable_logisticPotential x).continuousAt.continuousWithinAt)
      fun x _ ↦ (differentiable_logisticPotential x).hasDerivAt
    rw [eq_div_iff (sub_pos.mpr hvu).ne'] at hs; nlinarith [hm hcu.1.le, sub_pos.mpr hvu]
  · linarith
  · obtain ⟨c, hcv, hs⟩ := exists_hasDerivAt_eq_slope logisticPotential (deriv logisticPotential)
      huv (fun x _ ↦ (differentiable_logisticPotential x).continuousAt.continuousWithinAt)
      fun x _ ↦ (differentiable_logisticPotential x).hasDerivAt
    rw [eq_div_iff (sub_pos.mpr huv).ne'] at hs; nlinarith [hm hcv.2.le, sub_pos.mpr huv]

/-- Assumptions 3 and 4 for `bayesianLogistic2DPotential` (`0 < s₁, s₂`). -/
theorem hasHomoscedasticMultidimCurvature_bayesianLogistic2DPotential (A : ℝ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) :
    HasHomoscedasticMultidimCurvature (bayesianLogistic2DPotential A s₁ s₂ y W)
      (bayesianLogistic2DBeta s₁ s₂ y W) (bayesianLogistic2DEta s₁ s₂) := by
  have hβ : ∀ i : Fin 2, 0 < bayesianLogistic2DBeta s₁ s₂ y W i := fun i ↦ by
    fin_cases i <;> dsimp [bayesianLogistic2DBeta] <;> positivity
  have hη : ∀ i : Fin 2, 0 < bayesianLogistic2DEta s₁ s₂ i := fun i ↦ by
    fin_cases i <;> dsimp [bayesianLogistic2DEta] <;> positivity
  refine ⟨fun i ↦ ⟨hβ i, hη i⟩,
    fun t ↦ (hasGradientAt_bayesianLogistic2DPotential A hs₁ hs₂ y W t).differentiableAt,
    fun t ↦ ⟨Matrix.PosDef.diagonal hβ, Matrix.PosDef.diagonal hη, fun x ↦ ?_⟩⟩
  rw [(hasGradientAt_bayesianLogistic2DPotential A hs₁ hs₂ y W t).gradient]
  let r := bayesianRowVec y W
  have hgi : ⟪(t 0 / s₁ ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (t 1 / s₂ ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1 +
      ∑ j : Fin J, (deriv logisticPotential ⟪r j, t⟫) • r j, x - t⟫ =
      (t 0 / s₁ ^ 2) * (x 0 - t 0) + (t 1 / s₂ ^ 2) * (x 1 - t 1) +
        ∑ j : Fin J, deriv logisticPotential ⟪r j, t⟫ * ⟪r j, x - t⟫ := by
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner,
        sum_inner]; simp [inner_smul_left]
  have hquad : (x 0) ^ 2 / (2 * s₁ ^ 2) + (x 1) ^ 2 / (2 * s₂ ^ 2) =
      (t 0) ^ 2 / (2 * s₁ ^ 2) + (t 1) ^ 2 / (2 * s₂ ^ 2) +
        ((t 0 / s₁ ^ 2) * (x 0 - t 0) + (t 1 / s₂ ^ 2) * (x 1 - t 1)) +
        1 / 2 * ((1 / s₁ ^ 2) * (x 0 - t 0) ^ 2 + (1 / s₂ ^ 2) * (x 1 - t 1) ^ 2) := by
    field_simp [(sq_pos_of_pos hs₁).ne', (sq_pos_of_pos hs₂).ne']; ring
  have hlog_lo : (∑ j : Fin J, Real.log (1 + Real.exp ⟪r j, t⟫)) +
      (∑ j : Fin J, deriv logisticPotential ⟪r j, t⟫ * ⟪r j, x - t⟫) ≤
      ∑ j : Fin J, Real.log (1 + Real.exp ⟪r j, x⟫) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc := logisticPotential_convex_tangent ⟪r j, x⟫ ⟪r j, t⟫
    rwa [logisticPotential_apply, logisticPotential_apply, ← inner_sub_right (r j) x t] at hc
  have hsum_u : (∑ j : Fin J, Real.log (1 + Real.exp ⟪r j, x⟫)) ≤
      (∑ j : Fin J, Real.log (1 + Real.exp ⟪r j, t⟫)) +
        (∑ j : Fin J, deriv logisticPotential ⟪r j, t⟫ * ⟪r j, x - t⟫) +
        (∑ j : Fin J, 1 / 8 * ⟪r j, x - t⟫ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hm := hasMajorantCurvature_logisticPotential.2.2 ⟪r j, t⟫ ⟪r j, x⟫
    rw [logisticPotential_apply, logisticPotential_apply, ← inner_sub_right (r j) x t] at hm
    nlinarith [logisticPsi_le ⟪r j, t⟫, sq_nonneg ⟪r j, x - t⟫]
  have hop : (∑ j : Fin J, 1 / 8 * ⟪r j, x - t⟫ ^ 2) ≤
      1 / 2 * (1 / 4 * ‖bayesianLogistic2DOp y W‖ ^ 2 * ((x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2)) := by
    rw [← Finset.mul_sum, show (∑ j : Fin J, ⟪r j, x - t⟫ ^ 2) =
        ‖bayesianLogistic2DOp y W (x - t)‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; dsimp only [r]; simp_rw [bayesianLogistic2DOp_apply],
      show (x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2 = ‖x - t‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp]
    nlinarith [(bayesianLogistic2DOp y W).le_opNorm (x - t),
      norm_nonneg (bayesianLogistic2DOp y W (x - t)),
      mul_nonneg (norm_nonneg (bayesianLogistic2DOp y W)) (norm_nonneg (x - t))]
  have hpot : ∀ z, bayesianLogistic2DPotential A s₁ s₂ y W z = (z 0) ^ 2 / (2 * s₁ ^ 2) +
      (z 1) ^ 2 / (2 * s₂ ^ 2) + (∑ j : Fin J, Real.log (1 + Real.exp ⟪r j, z⟫)) - Real.log A :=
    fun z ↦ by dsimp only [r, bayesianLogistic2DPotential]; simp_rw [inner_bayesianRowVec]
  rw [hpot x, hpot t, hgi, inner_diagonal_toEuclideanLin, inner_diagonal_toEuclideanLin,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [bayesianLogistic2DEta, bayesianLogistic2DBeta, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply]; constructor <;> linarith

/-- Non-degenerate 2D Bayesian logistic witness (`s₁ = s₂ = 6/5, A = 1, J = 2`). -/
theorem bayesianLogistic2D_witness :
    let A : ℝ := 1
    let s₁ : ℝ := 6 / 5
    let s₂ : ℝ := 6 / 5
    let y : Fin 2 → ℝ := ![1, -1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 2], ![-1 / 2, 1]]
    let φ := bayesianLogistic2DPotential A s₁ s₂ y W
    let β := bayesianLogistic2DBeta s₁ s₂ y W
    let η := bayesianLogistic2DEta s₁ s₂
    let A_mat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal β
    let B_mat : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal η
    let t : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let T := Finset.univ.image t
    let hT : T.Nonempty := Finset.univ_nonempty.image t
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}
    let ω := fun j : Fin 2 ↦ multidimAffineWeight φ β (t j)
    let α := fun j : Fin 2 ↦ multidimAffineOffset φ β (t j)
    (∀ j : Fin 2, y j = 1 ∨ y j = -1) ∧ W ≠ 0 ∧ t 0 ≠ t 1 ∧
      HasHomoscedasticMultidimCurvature φ β η ∧
      (∀ x, multidimUnnormLogDensity φ x = bayesianLogistic2DDensity A s₁ s₂ y W x) ∧
      (∀ x, multidimPiecewiseMinorant φ A_mat T hT x ≤ bayesianLogistic2DDensity A s₁ s₂ y W x ∧
        bayesianLogistic2DDensity A s₁ s₂ y W x ≤ multidimPiecewiseMajorant φ B_mat T hT x) ∧
      (∀ m : Fin 2,
        multidimPiecewiseMinorant φ A_mat T hT (t m) =
          bayesianLogistic2DDensity A s₁ s₂ y W (t m) ∧
        multidimPiecewiseMajorant φ B_mat T hT (t m) =
          bayesianLogistic2DDensity A s₁ s₂ y W (t m)) ∧
      0 < multidimMomentIntegral (fun _ ↦ 1) φ ∧
      multidimCompoundLowerBound f φ A_mat B_mat T hT ≤ multidimMomentIntegral f φ ∧
      multidimMomentIntegral f φ ≤ multidimCompoundUpperBound f φ A_mat B_mat T hT ∧
      (∀ m : Fin 2, Convex ℝ (multidimDominantCell ω α m) ∧
        IsClosed (multidimDominantCell ω α m)) ∧
      (∫ x in K, f⁺ x * multidimPiecewiseMinorant φ A_mat T hT x =
        ∑ m : Fin 2, ∫ x in K ∩ Metric.lexLaguerreCell
            (multidimPowerSite ω) (multidimPowerWeight ω α) m,
          f⁺ x * multidimGaussMinorant φ A_mat (t m) x) := by
  intro A s₁ s₂ y W φ β η A_mat B_mat t T hT f K ω α
  have hhom := hasHomoscedasticMultidimCurvature_bayesianLogistic2DPotential
    A (by norm_num : (0 : ℝ) < s₁) (by norm_num : (0 : ℝ) < s₂) y W
  have hcurv : HasMultidimCurvatureBounds φ A_mat B_mat := hhom.2
  have hdens : ∀ x, multidimUnnormLogDensity φ x = bayesianLogistic2DDensity A s₁ s₂ y W x :=
    unnormLogDensity_bayesianLogistic2DPotential one_pos s₁ s₂ y W
  have hfm : AEStronglyMeasurable f volume :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).aestronglyMeasurable
  have hfb : ∀ x : EuclideanSpace ℝ (Fin 2), |f x| ≤ 1 * (1 + ‖x‖ ^ 2) := fun x ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg (x 0)), ← sq_abs (x 0)]
    linarith [sq_le_sq' (by linarith [abs_nonneg (x 0), norm_nonneg x])
      (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0)]
  have hbr := multidimCompoundLowerBound_le_integral_le_multidimCompoundUpperBound hcurv hT hfm hfb
  have hZp : 0 < multidimMomentIntegral (fun _ ↦ 1) φ := by
    have hpi := (integrable_mul_multidimUnnormLogDensity hcurv continuous_const.aestronglyMeasurable
      (C := 1) (k := 0) fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _)
    simpa only [multidimMomentIntegral, one_mul] using integral_pos_of_continuous_nonneg_pos_at
      (continuous_multidimUnnormLogDensity hcurv.1.continuous)
      (multidimUnnormLogDensity_nonneg φ) hpi (multidimUnnormLogDensity_pos φ 0)
  have hKm : MeasurableSet K := by
    rw [show K = ⋂ i : Fin 2, {x | x i ∈ Set.Icc (-1 : ℝ) 1} by ext x; simp [K]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  refine ⟨fun j ↦ by fin_cases j <;> simp [y],
    fun h ↦ by have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [W] at h0,
    fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [t] at h0,
    hhom, hdens, fun x ↦ by simpa only [← hdens x] using
      multidimPiecewiseMinorant_le_unnormLogDensity_le_piecewiseMajorant hcurv T hT x,
    fun m ↦ by
      have hm := Finset.mem_image_of_mem t (Finset.mem_univ m); rw [← hdens (t m)]
      exact ⟨multidimPiecewiseMinorant_mem_eq hcurv hT hm,
        multidimPiecewiseMajorant_mem_eq hcurv hT hm⟩,
    hZp, hbr.1, hbr.2,
    fun m ↦ ⟨convex_multidimDominantCell ω α m, isClosed_multidimDominantCell ω α m⟩,
    setIntegral_multidimPiecewiseMinorant_eq_sum_lexLaguerreCell φ (fun i ↦ (hhom.1 i).1) t hKm
      (integrable_mul_multidimPiecewiseMinorant_of_norm_le φ hT (fun s _ ↦ (hcurv.2 s).1)
        (aestronglyMeasurable_posPart hfm) (posPart_abs_le hfb)).integrableOn⟩

end BayesianLogistic2D

end Papers.arxiv_2512_01761
