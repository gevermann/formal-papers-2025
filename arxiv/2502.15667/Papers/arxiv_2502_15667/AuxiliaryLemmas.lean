module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Invex
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2502_15667.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.Filtering.KalmanRecursion
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Auxiliary Matrix, Gaussian Integral, Invexity, and Excitation Lemmas (`arXiv:2502.15667v1`)

Complete formalization under standard Lean axioms of the nine auxiliary lemmas of Appendix A in
Diyou Liu and Mohammad Khosravi, *"Probabilistic Formulations for System Identification of Linear
Dynamics with Bilinear Observation Models"* (`arXiv:2502.15667v1`), together with the capacitance
invertibility sharpness counterexample for the Sherman–Morrison–Woodbury formula.

## Main declarations

- **Sherman–Morrison–Woodbury inversion & sharpness**: `woodbury_matrix_inversion`,
  `woodbury_matrix_inversion_of_isUnit`, `woodbury_posDef_inv_transpose`,
  `woodbury_posDef_inv_transpose'`, `woodbury_missing_capacitance_counterexample`.
- **Matrix Fréchet chain rule**: `matEntryPartial`, `matGrad`, `matMapEntryPartial`,
  `fderiv_matrix_eq_trace_transpose_matGrad`, `matEntryPartial_comp_eq_trace`.
- **Multidimensional Gaussian integral**: `integral_multivariateGaussianPDFReal_eq_one`,
  `integrable_exp_neg_half_quad`, `gaussian_integral_exp_quad`,
  `gaussian_integral_exp_quad_eq_mul_sqrt`.
- **Scalar & positive-definite matrix invexity**: `tendsto_scalar_log_add_div_nhdsWithin_zero`,
  `tendsto_scalar_log_add_div_atTop`, `deriv_scalar_log_add_div_eq_zero_iff`,
  `isMinOn_scalar_log_add_div`, `scalar_log_add_div_ge`, `isInvexOn_scalar_log_add_div`,
  `tendsto_spdLogDetTraceInv_boundary`, `tendsto_spdLogDetTraceInv_norm_atTop`,
  `spdLogDetTraceInv_unique_minimizer`, `isInvexOn_spdLogDetTraceInv_cone`.
- **Joseph quadratic lower bound**: `posDef_joseph_form`, `posDef_precision_inv`,
  `posSemidef_joseph_sub_precision_inv`, `joseph_posDef_and_lower_bound`.
- **Persistent-excitation Gram matrices**: `posDef_sum_augInput_vecMulVec`,
  `posDef_sum_input_vecMulVec`, `posDef_sum_io_vecMulVec`, `posDef_sum_output_vecMulVec`.
- **Posterior Gram matrices $\Phi$ and $\Psi$**: `phiFromMoments`, `psiStateBlock`,
  `psiFromMoments`, `posteriorPhi`, `posteriorPsi`, `posteriorPhi_eq_phiFromMoments`,
  `posteriorPsi_eq_psiFromMoments`, `posDef_psiFromMoments`, `posDef_phiFromMoments`,
  `posDef_posteriorPhi`, `posDef_posteriorPsi`.

## Source correspondence

- `sec_99_appendix.tex` (`\label{lem:matrix_inversion_lemma}`, `\label{eq:matrix inversion lemma}`):
  `woodbury_matrix_inversion`, `woodbury_posDef_inv_transpose`,
  `woodbury_missing_capacitance_counterexample`.
- `sec_99_appendix.tex` (`\label{lem:chain_rule}`, `\label{eq:chain rule}`): `matEntryPartial`,
  `matGrad`, `matMapEntryPartial`, `matEntryPartial_comp_eq_trace`.
- `sec_99_appendix.tex` (`\label{lem:Gaussian_integration}`, `\label{eq:Gaussian integration}`):
  `gaussian_integral_exp_quad`, `gaussian_integral_exp_quad_eq_mul_sqrt`.
- `sec_99_appendix.tex` (`\label{lem:invex}`, `\label{lem:invexity_logdet_trinv}`):
  `tendsto_scalar_log_add_div_nhdsWithin_zero`, `tendsto_scalar_log_add_div_atTop`,
  `deriv_scalar_log_add_div_eq_zero_iff`, `isMinOn_scalar_log_add_div`, `scalar_log_add_div_ge`,
  `isInvexOn_scalar_log_add_div`, `tendsto_spdLogDetTraceInv_boundary`,
  `tendsto_spdLogDetTraceInv_norm_atTop`, `spdLogDetTraceInv_unique_minimizer`,
  `isInvexOn_spdLogDetTraceInv_cone`.
- `sec_99_appendix.tex` (`\label{lem:PD}`): `posDef_joseph_form`, `posDef_precision_inv`,
  `posSemidef_joseph_sub_precision_inv`, `joseph_posDef_and_lower_bound`.
- `sec_99_appendix.tex` (`\label{lem:PD for summarion u_t}`, `\label{lem:PD for summarion y_t}`):
  `posDef_sum_augInput_vecMulVec`, `posDef_sum_io_vecMulVec`, `posDef_sum_output_vecMulVec`.
- `sec_99_appendix.tex` (`\label{lem:PD_phi_psi}`, Section D): `phiFromMoments`, `psiFromMoments`,
  `posteriorPhi`, `posteriorPsi`, `posteriorPhi_eq_phiFromMoments`,
  `posteriorPsi_eq_psiFromMoments`, `posDef_phiFromMoments`, `posDef_psiFromMoments`,
  `posDef_posteriorPhi`, `posDef_posteriorPsi`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_15667

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix Kronecker Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Matrix Inversion Formula and Capacitance Sharpness -/
section WoodburyLemma
/-- Sharp Sherman–Morrison–Woodbury matrix inversion formula over $\mathbb{R}$ when $A$, $C$, and
the capacitance matrix $C^{-1} + D A^{-1} B$ are invertible. -/
theorem woodbury_matrix_inversion {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix m m ℝ}
    (D : Matrix m n ℝ) (hA : IsUnit A) (hC : IsUnit C) (hCap : IsUnit (C⁻¹ + D * A⁻¹ * B)) :
    IsUnit (A + B * C * D) ∧
      (A + B * C * D)⁻¹ = A⁻¹ - A⁻¹ * B * (C⁻¹ + D * A⁻¹ * B)⁻¹ * D * A⁻¹ :=
  ⟨(Matrix.isUnit_add_mul_mul_iff B D hA hC).mpr hCap,
    Matrix.add_mul_mul_inv_eq_sub A B C D hA hC hCap⟩

/-- Converse Sherman–Morrison–Woodbury formula assuming invertibility of $A$, $C$, and
$A + B C D$. -/
theorem woodbury_matrix_inversion_of_isUnit {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix m m ℝ}
    (D : Matrix m n ℝ) (hA : IsUnit A) (hC : IsUnit C) (hM : IsUnit (A + B * C * D)) :
    IsUnit (C⁻¹ + D * A⁻¹ * B) ∧
      (A + B * C * D)⁻¹ = A⁻¹ - A⁻¹ * B * (C⁻¹ + D * A⁻¹ * B)⁻¹ * D * A⁻¹ :=
  ⟨(Matrix.isUnit_add_mul_mul_iff B D hA hC).mp hM, Matrix.woodbury_inv_eq_sub_of_isUnit hA hC hM⟩

/-- Symmetric positive-definite specialization of Sherman–Morrison–Woodbury for $A + U C U^\top$. -/
theorem woodbury_posDef_inv_transpose {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (U : Matrix n m ℝ) :
    (C⁻¹ + Uᵀ * A⁻¹ * U).PosDef ∧ (A + U * C * Uᵀ).PosDef ∧
      (A + U * C * Uᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + Uᵀ * A⁻¹ * U)⁻¹ * Uᵀ * A⁻¹ :=
  ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC.inv.add_conjTranspose_mul_posSemidef_mul hA.inv.posSemidef U,
   by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.add_mul_posSemidef_mul_conjTranspose hC.posSemidef U,
   by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.woodbury_inv_eq_sub' hC U⟩

/-- Dual symmetric positive-definite specialization of Sherman–Morrison–Woodbury for
$A + U^\top C U$. -/
theorem woodbury_posDef_inv_transpose' {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (U : Matrix m n ℝ) :
    (C⁻¹ + U * A⁻¹ * Uᵀ).PosDef ∧ (A + Uᵀ * C * U).PosDef ∧
      (A + Uᵀ * C * U)⁻¹ = A⁻¹ - A⁻¹ * Uᵀ * (C⁻¹ + U * A⁻¹ * Uᵀ)⁻¹ * U * A⁻¹ := by
  simpa only [Matrix.transpose_transpose] using woodbury_posDef_inv_transpose hA hC Uᵀ

/-- Counterexample on `Fin 1` showing that invertibility of $A$ and $C$ alone does not guarantee
invertibility of $C^{-1} + D A^{-1} B$ or $A + B C D$ ($A = B = C = 1$, $D = -1$). -/
theorem woodbury_missing_capacitance_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := -1
    IsUnit A ∧ IsUnit C ∧ ¬ IsUnit (C⁻¹ + D * A⁻¹ * B) ∧ ¬ IsUnit (A + B * C * D) ∧
      (A + B * C * D) * (A⁻¹ - A⁻¹ * B * (C⁻¹ + D * A⁻¹ * B)⁻¹ * D * A⁻¹) ≠ 1 := by
  have hne : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := fun h ↦
    zero_ne_one (congrFun (congrFun h 0) 0)
  exact ⟨isUnit_one, isUnit_one, by simp, by simp, by simp [hne]⟩

end WoodburyLemma

/-! ### 2. Matrix Fréchet Chain Rule via Trace -/

section MatrixChainRule

/-- Entrywise partial derivative $\partial h(X) / \partial X_{i,j}$ along $E_{i,j}$. -/
def matEntryPartial {n m : Type*} [DecidableEq n] [DecidableEq m]
    (h : Matrix n m ℝ → ℝ) (X : Matrix n m ℝ) (i : n) (j : m) : ℝ :=
  fderiv ℝ h X (Matrix.single i j 1)

/-- Matrix gradient $\partial g(Y) / \partial Y \in \mathbb{R}^{p \times q}$. -/
def matGrad {p q : Type*} [DecidableEq p] [DecidableEq q]
    (g : Matrix p q ℝ → ℝ) (Y : Matrix p q ℝ) : Matrix p q ℝ :=
  Matrix.of fun r s ↦ matEntryPartial g Y r s

/-- Entrywise partial derivative $\partial U(X) / \partial X_{i,j} \in \mathbb{R}^{p \times q}$ of a
matrix-valued map $U : \mathbb{R}^{n \times m} \to \mathbb{R}^{p \times q}$. -/
def matMapEntryPartial {n m p q : Type*} [DecidableEq n] [DecidableEq m]
    (U : Matrix n m ℝ → Matrix p q ℝ) (X : Matrix n m ℝ)
    (i : n) (j : m) : Matrix p q ℝ :=
  fderiv ℝ U X (Matrix.single i j 1)

theorem matEntryPartial_def {n m : Type*} [DecidableEq n] [DecidableEq m]
    (h : Matrix n m ℝ → ℝ) (X : Matrix n m ℝ) (i : n) (j : m) :
    matEntryPartial h X i j = fderiv ℝ h X (Matrix.single i j 1) := rfl
theorem matGrad_def {p q : Type*} [DecidableEq p] [DecidableEq q]
    (g : Matrix p q ℝ → ℝ) (Y : Matrix p q ℝ) :
    matGrad g Y = Matrix.of fun r s ↦ matEntryPartial g Y r s := rfl
@[simp, grind =] theorem matGrad_apply {p q : Type*} [DecidableEq p] [DecidableEq q]
    (g : Matrix p q ℝ → ℝ) (Y : Matrix p q ℝ) (r : p) (s : q) :
    matGrad g Y r s = matEntryPartial g Y r s := rfl
theorem matMapEntryPartial_def {n m p q : Type*} [DecidableEq n] [DecidableEq m]
    (U : Matrix n m ℝ → Matrix p q ℝ) (X : Matrix n m ℝ) (i : n) (j : m) :
    matMapEntryPartial U X i j = fderiv ℝ U X (Matrix.single i j 1) := rfl

private lemma matrix_eq_sum_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ) :
    M = ∑ r : p, ∑ s : q, M r s • Matrix.single r s (1 : ℝ) := by
  ext r₀ s₀; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Frobenius inner-product representation of `fderiv ℝ g Y` via `matGrad g Y`. -/
theorem fderiv_matrix_eq_trace_transpose_matGrad {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (g : Matrix p q ℝ → ℝ) (Y M : Matrix p q ℝ) :
    fderiv ℝ g Y M = ((matGrad g Y)ᵀ * M).trace := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, matGrad_apply, matEntryPartial_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Matrix chain rule $\partial (g \circ U)(X) / \partial X_{i,j} =
\mathrm{tr}((\partial g / \partial U)^\top (\partial U / \partial X_{i,j}))$. -/
theorem matEntryPartial_comp_eq_trace {n m p q : Type*} [Finite n] [DecidableEq n]
    [Finite m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {U : Matrix n m ℝ → Matrix p q ℝ} {g : Matrix p q ℝ → ℝ} {X : Matrix n m ℝ}
    (hU : DifferentiableAt ℝ U X) (hg : DifferentiableAt ℝ g (U X)) (i : n) (j : m) :
    matEntryPartial (g ∘ U) X i j = ((matGrad g (U X))ᵀ * matMapEntryPartial U X i j).trace := by
  let _instN : Fintype n := Fintype.ofFinite n
  let _instM : Fintype m := Fintype.ofFinite m
  have hcomp : fderiv ℝ (g ∘ U) X = (fderiv ℝ g (U X)).comp (fderiv ℝ U X) :=
    (hg.hasFDerivAt.comp X hU.hasFDerivAt).fderiv
  rw [matEntryPartial_def, hcomp, ContinuousLinearMap.comp_apply,
    ← matMapEntryPartial_def, fderiv_matrix_eq_trace_transpose_matGrad]
end MatrixChainRule

/-! ### 3. Multidimensional Gaussian Integral Formula -/

section GaussianIntegration

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ⟪v, A.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have happly : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply]; change ∑ i : n, (A.toEuclideanLin v).ofLp i * v.ofLp i = _
  rw [happly]; exact dotProduct_comm (A *ᵥ v.ofLp) v.ofLp

/-- A positive-definite multivariate Gaussian Lebesgue density integrates to $1$ over
`EuclideanSpace ℝ n`. -/
theorem integral_multivariateGaussianPDFReal_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ n, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hmeas : AEStronglyMeasurable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m S :=
    Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hl : (∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) = 1 := by
    calc (∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x))
        = (∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x) := by
            simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      _ = (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (multivariateGaussian m S) Set.univ := by
            rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
      _ = 1 := measure_univ
  rw [hl, ENNReal.toReal_one]

private lemma exp_neg_half_quad_eq_mul_pdf {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ n) :
    Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ)))) =
      ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal (toEuc μ) S x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < S.det := hS.det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [inner_toEuclideanLin_eq_dotProduct, show (x - toEuc μ).ofLp = x.ofLp - μ from rfl,
    show -(Fintype.card n : ℝ) / 2 = -((Fintype.card n : ℝ) / 2) by ring,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg h2pi.le, Real.rpow_neg hdet.le,
    show -((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))) / 2 =
      -(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))) by ring]
  have hc1 : (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hc2 : S.det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
  field_simp [hc1, hc2]

/-- Integrability of $\exp(-\frac{1}{2}(x - \mu)^\top S^{-1} (x - \mu))$ on $\mathbb{R}^n$ for
positive-definite $S$. -/
theorem integrable_exp_neg_half_quad {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ n ↦
      Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))))) volume := by
  let m : EuclideanSpace ℝ n := toEuc μ
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))]
    calc (∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x))
        = (∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x) := by
            simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      _ = (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (multivariateGaussian m S) Set.univ := by
            rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  exact (hpdf_int.const_mul ((2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) *
    S.det ^ ((1 : ℝ) / 2))).congr
      (Eventually.of_forall fun x ↦ (exp_neg_half_quad_eq_mul_pdf μ hS x).symm)

/-- Multidimensional Gaussian integral formula for $\mu \in \mathbb{R}^n$ and $S \succ 0$. -/
theorem gaussian_integral_exp_quad {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ n,
      Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))))) =
        (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) := by
  simp_rw [exp_neg_half_quad_eq_mul_pdf μ hS]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal_eq_one (toEuc μ) hS, mul_one]

/-- Multidimensional Gaussian integral formula written with `Real.sqrt S.det`. -/
theorem gaussian_integral_exp_quad_eq_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℝ) {S : Matrix n n ℝ} (hS : S.PosDef) :
    (∫ x : EuclideanSpace ℝ n,
      Real.exp (-(1 / 2) * ((x.ofLp - μ) ⬝ᵥ (S⁻¹ *ᵥ (x.ofLp - μ))))) =
        (2 * Real.pi) ^ ((Fintype.card n : ℝ) / 2) * Real.sqrt S.det := by
  rw [gaussian_integral_exp_quad μ hS, ← Real.sqrt_eq_rpow]

end GaussianIntegration

/-! ### 4. Scalar Log-Reciprocal Invexity -/

section ScalarInvexLemma

/-- Right-hand boundary blow-up $\lim_{x \to 0^+} (\log x + a / x) = +\infty$ for $a > 0$. -/
theorem tendsto_scalar_log_add_div_nhdsWithin_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x + a / x) (𝓝[>] 0) atTop := by
  simpa only [one_mul] using Optimization.tendsto_log_add_div_nhdsWithin_zero_atTop zero_lt_one ha

/-- Coercivity $\lim_{x \to +\infty} (\log x + a / x) = +\infty$ for $a > 0$. -/
theorem tendsto_scalar_log_add_div_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x + a / x) atTop atTop := by
  simpa only [one_mul] using Optimization.tendsto_log_add_div_atTop zero_lt_one ha

/-- On $(0, +\infty)$, $x \mapsto \log x + a / x$ has unique stationary point $x = a$. -/
theorem deriv_scalar_log_add_div_eq_zero_iff (a : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun z : ℝ ↦ Real.log z + a / z) x = 0 ↔ x = a := by
  simpa only [one_mul, div_one] using
    Optimization.deriv_log_add_div_eq_zero_iff (a := 1) (x := x) a zero_lt_one hx

/-- Global minimization of $x \mapsto \log x + a / x$ on $(0, +\infty)$ at $x = a$ for $a > 0$. -/
theorem isMinOn_scalar_log_add_div {a : ℝ} (ha : 0 < a) :
    IsMinOn (fun x : ℝ ↦ Real.log x + a / x) (Ioi 0) a := by
  simpa only [one_mul, div_one] using Optimization.isMinOn_log_add_div_Ioi zero_lt_one ha

/-- Sharp global lower bound $\log a + 1 \le \log x + a / x$ for $x, a > 0$, with equality iff
$x = a$. -/
theorem scalar_log_add_div_ge {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log a + 1 ≤ Real.log x + a / x ∧ (Real.log x + a / x = Real.log a + 1 ↔ x = a) := by
  have hle : Real.log a + a / a ≤ Real.log x + a / x := isMinOn_scalar_log_add_div ha hx
  rw [div_self ha.ne'] at hle
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by rw [h, div_self ha.ne']⟩⟩
  by_contra hne
  have hlt := Optimization.strict_min_log_add_div_Ioi (a := 1) (b := a) zero_lt_one ha hx
    (by simpa only [div_one] using hne)
  simp only [one_mul, div_one] at hlt; linarith

/-- Differentiable invexity of $x \mapsto \log x + a / x$ on $(0, +\infty)$ for $a > 0$. -/
theorem isInvexOn_scalar_log_add_div {a : ℝ} (ha : 0 < a) :
    Optimization.IsInvexOn (Ioi (0 : ℝ)) (fun x ↦ Real.log x + a / x) := by
  simpa only [one_mul] using Optimization.isInvexOn_log_add_div_Ioi zero_lt_one ha

end ScalarInvexLemma

/-! ### 5. Positive-Definite Matrix Log-Det Plus Trace-Inverse Invexity -/

section SpdInvexLemma
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Boundary blow-up of $X \mapsto a \log\det X + b \mathrm{tr}(X^{-1} P)$ approaching any
$X_0 \notin \mathbb{S}_{++}$. -/
theorem tendsto_spdLogDetTraceInv_boundary {α : Type*} {l : Filter α}
    {f : α → selfAdjoint (Matrix n n ℝ)} {X₀ : selfAdjoint (Matrix n n ℝ)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P : Matrix n n ℝ} (hP : P.PosDef)
    (hf : Tendsto f l (𝓝 X₀)) (hpd : ∀ᶠ z in l, f z ∈ Optimization.spdCone n)
    (hX₀ : X₀ ∉ Optimization.spdCone n) :
    Tendsto (fun z ↦ Optimization.spdLogDetTraceInv a b P (f z)) l atTop :=
  Optimization.tendsto_spdLogDetTraceInv_atTop_of_not_posDef ha hb hP hf hpd hX₀

/-- Coercivity at infinity of $X \mapsto a \log\det X + b \mathrm{tr}(X^{-1} P)$ on
$\mathbb{S}_{++}$. -/
theorem tendsto_spdLogDetTraceInv_norm_atTop {α : Type*} {l : Filter α}
    {f : α → selfAdjoint (Matrix n n ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) (hnorm : Tendsto (fun z ↦ ‖f z‖) l atTop)
    (hpd : ∀ᶠ z in l, f z ∈ Optimization.spdCone n) :
    Tendsto (fun z ↦ Optimization.spdLogDetTraceInv a b P (f z)) l atTop :=
  Optimization.tendsto_spdLogDetTraceInv_atTop_of_norm_atTop ha hb hP hnorm hpd

/-- Unique stationary, local, and strict global minimizer $(b / a) P$ of
$X \mapsto a \log\det X + b \mathrm{tr}(X^{-1} P)$ on $\mathbb{S}_{++}$. -/
theorem spdLogDetTraceInv_unique_minimizer {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    let X₀ : selfAdjoint (Matrix n n ℝ) :=
      (b / a) • ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
    X₀ ∈ Optimization.spdCone n ∧
      IsMinOn (Optimization.spdLogDetTraceInv a b P) (Optimization.spdCone n) X₀ ∧
      (∀ X ∈ Optimization.spdCone n, (X : Matrix n n ℝ) ≠ (b / a) • P →
        Optimization.spdLogDetTraceInv a b P X₀ < Optimization.spdLogDetTraceInv a b P X) ∧
      (∀ X ∈ Optimization.spdCone n,
        IsLocalMin (Optimization.spdLogDetTraceInv a b P) X ↔ (X : Matrix n n ℝ) = (b / a) • P) ∧
      (∀ X ∈ Optimization.spdCone n,
        fderiv ℝ (Optimization.spdLogDetTraceInv a b P) X = 0 ↔
          (X : Matrix n n ℝ) = (b / a) • P) := by
  intro X₀
  obtain ⟨hmem, hmin⟩ := Optimization.isMinOn_spdLogDetTraceInv ha hb hP
  refine ⟨hmem, hmin, fun X hX hne ↦ ?_,
    fun X hX ↦ Optimization.isLocalMin_spdLogDetTraceInv_iff ha hb hP hX,
    fun X hX ↦ Optimization.fderiv_spdLogDetTraceInv_eq_zero_iff ha hb hP hX⟩
  rw [Optimization.spdLogDetTraceInv_opt_val ha hb hP hmem rfl]
  exact Optimization.strict_min_spdLogDetTraceInv ha hb hP hX hne

/-- Differentiable invexity of $X \mapsto a \log\det X + b \mathrm{tr}(X^{-1} P)$ on
$\mathbb{S}_{++}$. -/
theorem isInvexOn_spdLogDetTraceInv_cone {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    Optimization.IsInvexOn (Optimization.spdCone n) (Optimization.spdLogDetTraceInv a b P) :=
  Optimization.isInvexOn_spdLogDetTraceInv ha hb hP

end SpdInvexLemma

/-! ### 6. Joseph Quadratic Matrix Positivity and Loewner Lower Bound -/

section JosephBoundLemma

/-- Positive definiteness of $(P^{-1} + R^\top Q^{-1} R)^{-1}$ for $P, Q \succ 0$. -/
theorem posDef_precision_inv {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Matrix n n ℝ} {Q : Matrix m m ℝ} (R : Matrix m n ℝ) (hP : P.PosDef) (hQ : Q.PosDef) :
    ((P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹).PosDef :=
  (ProbabilityTheory.posDef_precision_of_posDef R hP hQ).inv

/-- Loewner lower bound
$((I - X R) P (I - X R)^\top + X Q X^\top) - (P^{-1} + R^\top Q^{-1} R)^{-1} \succeq 0$. -/
theorem posSemidef_joseph_sub_precision_inv {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (R : Matrix m n ℝ) (X : Matrix n m ℝ) (hP : P.PosDef) (hQ : Q.PosDef) :
    (((1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ) - (P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹).PosSemidef := by
  rw [ProbabilityTheory.joseph_completion_of_squares R hP.posSemidef hQ X,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision R hP hQ, add_sub_cancel_left,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (ProbabilityTheory.posDef_kalmanInnovCov R
    hP.posSemidef hQ).posSemidef.mul_mul_conjTranspose_same
      (X - ProbabilityTheory.kalmanFilterGain R Q P)

/-- Strict positive definiteness $(I - X R) P (I - X R)^\top + X Q X^\top \succ 0$ for
$P, Q \succ 0$. -/
theorem posDef_joseph_form {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {P : Matrix n n ℝ} {Q : Matrix m m ℝ} (R : Matrix m n ℝ) (X : Matrix n m ℝ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ((1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ).PosDef := by
  classical
  rw [show (1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ = (P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹ +
    (((1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ) - (P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹) from
      (add_sub_cancel _ _).symm]
  exact (posDef_precision_inv R hP hQ).add_posSemidef
    (posSemidef_joseph_sub_precision_inv R X hP hQ)

/-- Combined Joseph positivity and Loewner lower-bound theorem for square matrices $P, Q, R, X$. -/
theorem joseph_posDef_and_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (R X : Matrix n n ℝ) (hP : P.PosDef) (hQ : Q.PosDef) :
    ((1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ).PosDef ∧
      ((P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹).PosDef ∧
      (((1 - X * R) * P * (1 - X * R)ᵀ + X * Q * Xᵀ) - (P⁻¹ + Rᵀ * Q⁻¹ * R)⁻¹).PosSemidef :=
  ⟨posDef_joseph_form R X hP hQ, posDef_precision_inv R hP hQ,
    posSemidef_joseph_sub_precision_inv R X hP hQ⟩

end JosephBoundLemma

/-! ### 7. Input and Output Persistent-Excitation Gram Matrices -/

section ExcitationGramLemmas

private lemma dotProduct_vecMulVec_self {α : Type*} [Fintype α] (v z : α → ℝ) :
    z ⬝ᵥ (Matrix.vecMulVec v v *ᵥ z) = (v ⬝ᵥ z) ^ 2 := by
  have hmv : Matrix.vecMulVec v v *ᵥ z = (v ⬝ᵥ z) • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
    rw [← Finset.mul_sum, mul_comm]
  rw [hmv, dotProduct_smul, dotProduct_comm, smul_eq_mul, sq]

private lemma posDef_sum_vecMulVec_of_trivial_ker {α : Type*} [Fintype α] {nD : ℕ}
    (v : Fin nD → α → ℝ) (hker : ∀ z : α → ℝ, (∀ t : Fin nD, v t ⬝ᵥ z = 0) → z = 0) :
    (∑ t : Fin nD, Matrix.vecMulVec (v t) (v t)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp [Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      mul_comm]) fun z hz ↦ ?_
  rw [show star z ⬝ᵥ ((∑ t : Fin nD, Matrix.vecMulVec (v t) (v t)) *ᵥ z) =
      ∑ t : Fin nD, (v t ⬝ᵥ z) ^ 2 by
    simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum, dotProduct_vecMulVec_self]]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun t _ ↦ sq_nonneg _) fun h0 ↦ hz (hker z fun t ↦ ?_)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp
    h0.symm t (Finset.mem_univ t))

/-- Under `InputExcitation u`, $\sum_{t=0}^{n_D-1} [1; u_t] [1; u_t]^\top$ is positive definite. -/
theorem posDef_sum_augInput_vecMulVec {nu : Type*} [Fintype nu] {nD : ℕ}
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) :
    (∑ t : Fin nD, Matrix.vecMulVec (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (u t))
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (u t))).PosDef := by
  refine posDef_sum_vecMulVec_of_trivial_ker _ fun z hz ↦
    (inputExcitation_iff_transpose_mulVec_eq_zero u).mp hu z ?_
  ext t
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputAugMatrix_apply,
    Pi.zero_apply] using hz t

/-- Under `InputExcitation u`, $\sum_{t=0}^{n_D-1} u_t u_t^\top$ is positive definite. -/
theorem posDef_sum_input_vecMulVec {nu : Type*} [Fintype nu] {nD : ℕ}
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) :
    (∑ t : Fin nD, Matrix.vecMulVec (u t) (u t)).PosDef := by
  rw [show (∑ t : Fin nD, Matrix.vecMulVec (u t) (u t)) =
      (∑ t : Fin nD, Matrix.vecMulVec (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (u t))
        (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (u t))).submatrix Sum.inr Sum.inr by
    ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]]
  exact (posDef_sum_augInput_vecMulVec hu).submatrix Sum.inr_injective

/-- Under `OutputExcitation u y`, $\sum_{t=0}^{n_D-1} [u_t; y_t] [u_t; y_t]^\top$ is positive
definite. -/
theorem posDef_sum_io_vecMulVec {nu ny : Type*} [Fintype nu] [Fintype ny] {nD : ℕ}
    {u : Fin nD → nu → ℝ} {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    (∑ t : Fin nD, Matrix.vecMulVec (Sum.elim (u t) (y t)) (Sum.elim (u t) (y t))).PosDef := by
  refine posDef_sum_vecMulVec_of_trivial_ker _ fun z hz ↦
    (outputExcitation_iff_transpose_mulVec_eq_zero u y).mp hy z ?_
  ext t
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ioDataMatrix_apply,
    Pi.zero_apply] using hz t

/-- Under `OutputExcitation u y`, $\sum_{t=0}^{n_D-1} y_t y_t^\top$ is positive definite. -/
theorem posDef_sum_output_vecMulVec {nu ny : Type*} [Fintype nu] [Fintype ny] {nD : ℕ}
    {u : Fin nD → nu → ℝ} {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    (∑ t : Fin nD, Matrix.vecMulVec (y t) (y t)).PosDef := by
  rw [show (∑ t : Fin nD, Matrix.vecMulVec (y t) (y t)) =
      (∑ t : Fin nD, Matrix.vecMulVec (Sum.elim (u t) (y t)) (Sum.elim (u t) (y t))).submatrix
        Sum.inr Sum.inr by ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]]
  exact (posDef_sum_io_vecMulVec hy).submatrix Sum.inr_injective

end ExcitationGramLemmas

/-! ### 8. Posterior Gram Matrices $\Phi$ and $\Psi$ -/

section PosteriorGramMatrices

/-- Moment-expanded dynamics Gram matrix $\Phi$. -/
def phiFromMoments {nx nu : Type*} {nD : ℕ} (xhat : Fin nD → nx → ℝ)
    (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ :=
  ∑ t : Fin nD, Matrix.fromBlocks
    (Matrix.vecMulVec (xhat t) (xhat t) + P t) (Matrix.vecMulVec (xhat t) (u t))
    (Matrix.vecMulVec (u t) (xhat t)) (Matrix.vecMulVec (u t) (u t))

/-- Upper-left $2 \times 2$ Kronecker state-input block on `nx ⊕ (nu × nx)`. -/
def psiStateBlock {nx nu : Type*} (S : Matrix nx nx ℝ) (ut : nu → ℝ) :
    Matrix (nx ⊕ (nu × nx)) (nx ⊕ (nu × nx)) ℝ :=
  Matrix.fromBlocks S ((Matrix.replicateRow Unit ut ⊗ₖ S).submatrix (fun i ↦ ((), i)) id)
    ((Matrix.replicateCol Unit ut ⊗ₖ S).submatrix id (fun j ↦ ((), j)))
    (Matrix.vecMulVec ut ut ⊗ₖ S)

/-- Moment-expanded bilinear observation Gram matrix $\Psi$ over `((nx ⊕ (nu × nx)) ⊕ nu)`. -/
def psiFromMoments {nx nu : Type*} {nD : ℕ} (xhat : Fin nD → nx → ℝ)
    (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) :
    Matrix ((nx ⊕ (nu × nx)) ⊕ nu) ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
  ∑ t : Fin nD,
    Matrix.fromBlocks (psiStateBlock (Matrix.vecMulVec (xhat t) (xhat t) + P t) (u t))
      (Matrix.fromRows (Matrix.vecMulVec (xhat t) (u t))
        ((Matrix.vecMulVec (u t) (u t) ⊗ₖ Matrix.replicateCol Unit (xhat t)).submatrix
          id (fun d ↦ (d, ()))))
      (Matrix.fromCols (Matrix.vecMulVec (u t) (xhat t))
        ((Matrix.vecMulVec (u t) (u t) ⊗ₖ Matrix.replicateRow Unit (xhat t)).submatrix
          (fun c ↦ (c, ())) id))
      (Matrix.vecMulVec (u t) (u t))

theorem phiFromMoments_def {nx nu : Type*} {nD : ℕ} (xhat : Fin nD → nx → ℝ)
    (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) :
    phiFromMoments xhat P u = ∑ t : Fin nD, Matrix.fromBlocks
      (Matrix.vecMulVec (xhat t) (xhat t) + P t) (Matrix.vecMulVec (xhat t) (u t))
      (Matrix.vecMulVec (u t) (xhat t)) (Matrix.vecMulVec (u t) (u t)) := rfl

theorem psiStateBlock_def {nx nu : Type*} (S : Matrix nx nx ℝ) (ut : nu → ℝ) :
    psiStateBlock S ut = Matrix.fromBlocks S
      ((Matrix.replicateRow Unit ut ⊗ₖ S).submatrix (fun i ↦ ((), i)) id)
      ((Matrix.replicateCol Unit ut ⊗ₖ S).submatrix id (fun j ↦ ((), j)))
      (Matrix.vecMulVec ut ut ⊗ₖ S) := rfl

theorem psiFromMoments_def {nx nu : Type*} {nD : ℕ} (xhat : Fin nD → nx → ℝ)
    (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) :
    psiFromMoments xhat P u = ∑ t : Fin nD,
      Matrix.fromBlocks (psiStateBlock (Matrix.vecMulVec (xhat t) (xhat t) + P t) (u t))
        (Matrix.fromRows (Matrix.vecMulVec (xhat t) (u t))
          ((Matrix.vecMulVec (u t) (u t) ⊗ₖ Matrix.replicateCol Unit (xhat t)).submatrix
            id (fun d ↦ (d, ()))))
        (Matrix.fromCols (Matrix.vecMulVec (u t) (xhat t))
          ((Matrix.vecMulVec (u t) (u t) ⊗ₖ Matrix.replicateRow Unit (xhat t)).submatrix
            (fun c ↦ (c, ())) id))
        (Matrix.vecMulVec (u t) (u t)) := rfl

/-- Decomposition of `psiFromMoments` into outer products at `xhat t` plus `psiStateBlock (P t)`. -/
theorem psiFromMoments_eq_sum_vecMulVec_add {nx nu : Type*} {nD : ℕ}
    (xhat : Fin nD → nx → ℝ) (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) :
    psiFromMoments xhat P u = ∑ t : Fin nD,
      (Matrix.vecMulVec (augObsReg (u t) (xhat t)) (augObsReg (u t) (xhat t)) +
        Matrix.fromBlocks (psiStateBlock (P t) (u t)) 0 0 0) := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ext ((i | ⟨a, i⟩) | c) ((j | ⟨b, j⟩) | d) <;>
    simp [psiStateBlock, augObsReg_def, augObsStateReg_def, Matrix.vecMulVec_apply,
      Matrix.kroneckerMap_apply] <;> ring

/-- `phiFromMoments` as a principal submatrix of `psiFromMoments` along `Sum.map Sum.inl id`. -/
theorem phiFromMoments_eq_submatrix_psiFromMoments {nx nu : Type*} {nD : ℕ}
    (xhat : Fin nD → nx → ℝ) (P : Fin nD → Matrix nx nx ℝ) (u : Fin nD → nu → ℝ) :
    phiFromMoments xhat P u =
      (psiFromMoments xhat P u).submatrix (Sum.map Sum.inl id) (Sum.map Sum.inl id) := by
  ext (i | c) (j | d) <;> simp [phiFromMoments, psiFromMoments, psiStateBlock, Matrix.sum_apply]

private lemma dotProduct_fromBlocks_psiStateBlock {nx nu : Type*} [Fintype nx] [Fintype nu]
    (S : Matrix nx nx ℝ) (ut : nu → ℝ) (q : (nx ⊕ (nu × nx)) ⊕ nu → ℝ) :
    let w : nx → ℝ :=
      fun i ↦ q (Sum.inl (Sum.inl i)) + ∑ a : nu, ut a * q (Sum.inl (Sum.inr (a, i)))
    q ⬝ᵥ (Matrix.fromBlocks (psiStateBlock S ut) 0 0 (0 : Matrix nu nu ℝ) *ᵥ q) =
      w ⬝ᵥ (S *ᵥ w) := by
  intro w
  have hmv : Matrix.fromBlocks (psiStateBlock S ut) 0 0 (0 : Matrix nu nu ℝ) *ᵥ q =
      Sum.elim (Sum.elim (S *ᵥ w) (fun p : nu × nx ↦ ut p.1 * (S *ᵥ w) p.2)) 0 := by
    rw [psiStateBlock_def]; ext ((i | ⟨a, i⟩) | c)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Sum.elim_inl, id_eq, w, mul_add, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset nu)), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (S i j * q (Sum.inl (Sum.inl j)) + ·)
        (Finset.sum_congr rfl fun b _ ↦ by ring)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.replicateCol_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr, id_eq, w, mul_add,
        Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset nu)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦
        congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun b _ ↦ by ring)
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hmv]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, w, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset nu))]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring)

/-- For $P_t \succ 0$ and `InputExcitation u`, `psiFromMoments xhat P u` is positive definite. -/
theorem posDef_psiFromMoments {nx nu : Type*} [Finite nx] [Fintype nu] {nD : ℕ}
    (xhat : Fin nD → nx → ℝ) {P : Fin nD → Matrix nx nx ℝ} {u : Fin nD → nu → ℝ}
    (hP : ∀ t : Fin nD, (P t).PosDef) (hu : InputExcitation u) :
    (psiFromMoments xhat P u).PosDef := by
  cases nonempty_fintype nx
  rw [psiFromMoments_eq_sum_vecMulVec_add]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun q hq ↦ ?_
  · ext r s
    simp only [Matrix.sum_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
      Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hPsym : ∀ i j, P t j i = P t i j := fun i j ↦ by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hP t).isHermitian i) j
    rcases r with ((i | ⟨a, i⟩) | c) <;> rcases s with ((j | ⟨b, j⟩) | d) <;>
      simp [psiStateBlock, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hPsym, mul_comm]
  · let v : Fin nD → nx → ℝ := fun t i ↦
      q (Sum.inl (Sum.inl i)) + ∑ a : nu, u t a * q (Sum.inl (Sum.inr (a, i)))
    rw [show star q ⬝ᵥ ((∑ t : Fin nD,
        (Matrix.vecMulVec (augObsReg (u t) (xhat t)) (augObsReg (u t) (xhat t)) +
          Matrix.fromBlocks (psiStateBlock (P t) (u t)) 0 0 0)) *ᵥ q) =
        ∑ t : Fin nD, ((augObsReg (u t) (xhat t) ⬝ᵥ q) ^ 2 + v t ⬝ᵥ (P t *ᵥ v t)) by
      simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_self,
        dotProduct_fromBlocks_psiStateBlock]]
    have hterm_nn : ∀ t : Fin nD,
        0 ≤ (augObsReg (u t) (xhat t) ⬝ᵥ q) ^ 2 + v t ⬝ᵥ (P t *ᵥ v t) := fun t ↦
      add_nonneg (sq_nonneg _) (by simpa using (hP t).posSemidef.re_dotProduct_nonneg (v t))
    refine lt_of_le_of_ne (Finset.sum_nonneg fun t _ ↦ hterm_nn t) fun h0 ↦ hq ?_
    have hall : ∀ t : Fin nD,
        (augObsReg (u t) (xhat t) ⬝ᵥ q) ^ 2 + v t ⬝ᵥ (P t *ᵥ v t) = 0 := fun t ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hterm_nn s).mp h0.symm t (Finset.mem_univ t)
    have hv0 : ∀ t : Fin nD, v t = 0 := fun t ↦ by
      by_contra hvt
      have hpos : 0 < v t ⬝ᵥ (P t *ᵥ v t) := by simpa using (hP t).dotProduct_mulVec_pos hvt
      linarith [hall t, hpos, sq_nonneg (augObsReg (u t) (xhat t) ⬝ᵥ q)]
    have hq12 : ∀ i : nx, q (Sum.inl (Sum.inl i)) = 0 ∧
        ∀ a : nu, q (Sum.inl (Sum.inr (a, i))) = 0 := fun i ↦ by
      let wi : Unit ⊕ nu → ℝ := Sum.elim (fun _ ↦ q (Sum.inl (Sum.inl i)))
        (fun a ↦ q (Sum.inl (Sum.inr (a, i))))
      have hwi0 : wi = 0 := (inputExcitation_iff_transpose_mulVec_eq_zero u).mp hu wi <| by
        ext t
        simpa only [wi, Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputAugMatrix_apply,
          Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, one_mul,
          Pi.zero_apply] using congrFun (hv0 t) i
      exact ⟨congrFun hwi0 (Sum.inl ()), fun a ↦ congrFun hwi0 (Sum.inr a)⟩
    let w3 : Unit ⊕ nu → ℝ := Sum.elim 0 (fun c ↦ q (Sum.inr c))
    have hw3 : w3 = 0 := (inputExcitation_iff_transpose_mulVec_eq_zero u).mp hu w3 <| by
      ext t
      have hnn_v : 0 ≤ v t ⬝ᵥ (P t *ᵥ v t) := by
        simpa using (hP t).posSemidef.re_dotProduct_nonneg (v t)
      have hxi0 : augObsReg (u t) (xhat t) ⬝ᵥ q = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [hall t, hnn_v]) (sq_nonneg _))
      have hq3_dot : ∑ c : nu, u t c * q (Sum.inr c) = 0 := by
        simpa only [augObsReg_def, augObsStateReg_def, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, (hq12 _).1, (hq12 _).2, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add] using hxi0
      simpa only [w3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputAugMatrix_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, zero_add] using hq3_dot
    ext ((i | ⟨a, i⟩) | c)
    · exact (hq12 i).1
    · exact (hq12 i).2 a
    · exact congrFun hw3 (Sum.inr c)

/-- For $P_t \succ 0$ and `InputExcitation u`, `phiFromMoments xhat P u` is positive definite. -/
theorem posDef_phiFromMoments {nx nu : Type*} [Finite nx] [Fintype nu] {nD : ℕ}
    (xhat : Fin nD → nx → ℝ) {P : Fin nD → Matrix nx nx ℝ} {u : Fin nD → nu → ℝ}
    (hP : ∀ t : Fin nD, (P t).PosDef) (hu : InputExcitation u) :
    (phiFromMoments xhat P u).PosDef := by
  rw [phiFromMoments_eq_submatrix_psiFromMoments]
  exact (posDef_psiFromMoments xhat hP hu).submatrix
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩)

section PosteriorExpectations
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

/-- Posterior dynamics Gram matrix
$\Phi = \mathbb{E}[\sum_{t=0}^{n_D-1} [x_t; u_t][x_t; u_t]^\top]$. -/
def posteriorPhi {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
    (∑ t : Fin nD, Matrix.vecMulVec (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
      (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))) ∂posteriorStateLaw θ u y

/-- Posterior bilinear observation Gram matrix $\Psi$. -/
def posteriorPsi {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : Matrix ((nx ⊕ (nu × nx)) ⊕ nu) ((nx ⊕ (nu × nx)) ⊕ nu) ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
    (∑ t : Fin nD, Matrix.vecMulVec (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
      (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))) ∂posteriorStateLaw θ u y

theorem posteriorPhi_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : posteriorPhi θ u y = ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      (∑ t : Fin nD, Matrix.vecMulVec (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
        (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))) ∂posteriorStateLaw θ u y := rfl
theorem posteriorPsi_def {nD : ℕ} (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : posteriorPsi θ u y = ∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      (∑ t : Fin nD, Matrix.vecMulVec (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
        (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))) ∂posteriorStateLaw θ u y := rfl

private def piToMatrixCLE (α β : Type*) :
    (α → β → ℝ) ≃L[ℝ] Matrix α β ℝ where
  toFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M i j := M i j
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j

private lemma integral_matrix_apply_of_integrable_entries {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {μ : Measure Ω} {F : Ω → Matrix α β ℝ}
    (hF : ∀ r c, Integrable (fun ω ↦ F ω r c) μ) (r : α) (c : β) :
    (∫ ω, F ω ∂μ) r c = ∫ ω, F ω r c ∂μ := by
  let G : Ω → α → β → ℝ := fun ω i j ↦ F ω i j
  have hG : Integrable G μ := integrable_pi_iff.mpr fun i ↦ integrable_pi_iff.mpr fun j ↦ hF i j
  have hM : (∫ ω, F ω ∂μ) = piToMatrixCLE α β (∫ ω, G ω ∂μ) :=
    (piToMatrixCLE α β).integral_comp_comm G
  have hrc : (∫ ω, F ω ∂μ) r c = ((ContinuousLinearMap.proj (R := ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) r)) (∫ ω, G ω ∂μ) := congrFun (congrFun hM r) c
  exact hrc.trans (ContinuousLinearMap.integral_comp_comm _ hG).symm

private lemma memLp_two_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (p : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp p) 2 (multivariateGaussian m S) := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian m S))

private lemma integral_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (p q : ι) :
    (∫ x : EuclideanSpace ℝ ι, x.ofLp p * x.ofLp q ∂multivariateGaussian m S) =
      m.ofLp p * m.ofLp q + S p q := by
  have hcov := ProbabilityTheory.covariance_eq_sub
    (memLp_two_eval_multivariateGaussian m S p) (memLp_two_eval_multivariateGaussian m S q)
  have heval := ProbabilityTheory.covariance_eval_multivariateGaussian (μ := m) hS p q
  have hmp := TauCeti.Probability.integral_eval_multivariateGaussian m S p
  have hmq := TauCeti.Probability.integral_eval_multivariateGaussian m S q
  simp only [Pi.mul_apply] at hcov; change _ = _ at heval; rw [heval, hmp, hmq] at hcov; linarith

/-- Moment expansion of `posteriorPhi` via `posteriorStateMean` and `posteriorStateCov`. -/
theorem posteriorPhi_eq_phiFromMoments {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    posteriorPhi θ u y =
      phiFromMoments (fun t i ↦ (posteriorStateMean θ u y).ofLp (t.castSucc, i))
        (fun t ↦ (posteriorStateCov θ u).submatrix (fun i ↦ (t.castSucc, i))
          (fun j ↦ (t.castSucc, j))) u := by
  classical
  rw [posteriorPhi_def, posteriorStateLaw_def]
  set m := posteriorStateMean θ u y; set S := posteriorStateCov θ u
  have hS : S.PosSemidef := (posteriorStateCov_posDef hθ u).posSemidef
  have hmLp : ∀ (t : Fin nD) (r : nx ⊕ nu),
      MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t) r) 2 (multivariateGaussian m S) := by
    rintro t (i | a) <;> simp only [augDynReg_def, Sum.elim_inl, Sum.elim_inr]
    · exact memLp_two_eval_multivariateGaussian m S (t.castSucc, i)
    · exact memLp_const (u t a)
  have hint_t : ∀ (t : Fin nD) (r c : nx ⊕ nu), Integrable
      (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        Matrix.vecMulVec (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
          (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t)) r c) (multivariateGaussian m S) :=
    fun t r c ↦ (hmLp t r).integrable_mul (hmLp t c)
  have hint_entry : ∀ r c : nx ⊕ nu, Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      (∑ t : Fin nD, Matrix.vecMulVec (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))
        (augDynReg (fun i ↦ x.ofLp (t.castSucc, i)) (u t))) r c) (multivariateGaussian m S) := by
    intro r c; simp only [Matrix.sum_apply]; exact integrable_finsetSum _ fun t _ ↦ hint_t t r c
  ext r c; rw [integral_matrix_apply_of_integrable_entries hint_entry r c]
  simp only [Matrix.sum_apply, phiFromMoments_def]
  rw [integral_finsetSum _ fun t _ ↦ hint_t t r c]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases r with i | a <;> rcases c with j | b <;>
    simp only [augDynReg_def, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.submatrix_apply]
  · exact integral_mul_eval_multivariateGaussian m hS (t.castSucc, i) (t.castSucc, j)
  · rw [integral_mul_const, TauCeti.Probability.integral_eval_multivariateGaussian m S]
  · rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian m S]
  · simp

/-- Moment expansion of `posteriorPsi` via `posteriorStateMean` and `posteriorStateCov`. -/
theorem posteriorPsi_eq_psiFromMoments {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) :
    posteriorPsi θ u y =
      psiFromMoments (fun t i ↦ (posteriorStateMean θ u y).ofLp (t.castSucc, i))
        (fun t ↦ (posteriorStateCov θ u).submatrix (fun i ↦ (t.castSucc, i))
          (fun j ↦ (t.castSucc, j))) u := by
  classical
  rw [posteriorPsi_def, posteriorStateLaw_def]
  set m := posteriorStateMean θ u y; set S := posteriorStateCov θ u
  have hS : S.PosSemidef := (posteriorStateCov_posDef hθ u).posSemidef
  have hmLp : ∀ (t : Fin nD) (r : (nx ⊕ (nu × nx)) ⊕ nu),
      MemLp (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)) r) 2 (multivariateGaussian m S) := by
    rintro t ((i | ⟨a, i⟩) | c₀) <;>
      simp only [augObsReg_def, augObsStateReg_def, Sum.elim_inl, Sum.elim_inr, kroneckerVec_apply]
    · exact memLp_two_eval_multivariateGaussian m S (t.castSucc, i)
    · exact (memLp_two_eval_multivariateGaussian m S (t.castSucc, i)).const_mul (u t a)
    · exact memLp_const (u t c₀)
  have hint_t : ∀ (t : Fin nD) (r c : (nx ⊕ (nu × nx)) ⊕ nu), Integrable
      (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        Matrix.vecMulVec (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
          (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i))) r c) (multivariateGaussian m S) :=
    fun t r c ↦ (hmLp t r).integrable_mul (hmLp t c)
  have hint_entry : ∀ r c, Integrable (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
      (∑ t : Fin nD, Matrix.vecMulVec (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))
        (augObsReg (u t) (fun i ↦ x.ofLp (t.castSucc, i)))) r c) (multivariateGaussian m S) := by
    intro r c; simp only [Matrix.sum_apply]; exact integrable_finsetSum _ fun t _ ↦ hint_t t r c
  ext r c; rw [integral_matrix_apply_of_integrable_entries hint_entry r c]
  simp only [Matrix.sum_apply, psiFromMoments_def]
  rw [integral_finsetSum _ fun t _ ↦ hint_t t r c]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : ∀ i, (∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      x.ofLp (t.castSucc, i) ∂multivariateGaussian m S) = m.ofLp (t.castSucc, i) :=
    fun i ↦ TauCeti.Probability.integral_eval_multivariateGaussian m S (t.castSucc, i)
  have h2 : ∀ i j, (∫ x : EuclideanSpace ℝ (Fin (nD + 1) × nx),
      x.ofLp (t.castSucc, i) * x.ofLp (t.castSucc, j) ∂multivariateGaussian m S) =
        m.ofLp (t.castSucc, i) * m.ofLp (t.castSucc, j) + S (t.castSucc, i) (t.castSucc, j) :=
    fun i j ↦ integral_mul_eval_multivariateGaussian m hS (t.castSucc, i) (t.castSucc, j)
  rcases r with ((i | ⟨a, i⟩) | c₀) <;> rcases c with ((j | ⟨b, j⟩) | d₀) <;>
    simp only [augObsReg_def, augObsStateReg_def, Matrix.vecMulVec_apply, Sum.elim_inl,
      Sum.elim_inr, kroneckerVec_apply, psiStateBlock_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.add_apply, id_eq]
  · exact h2 i j
  · rw [show (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        x.ofLp (t.castSucc, i) * (u t b * x.ofLp (t.castSucc, j))) =
        fun x ↦ u t b * (x.ofLp (t.castSucc, i) * x.ofLp (t.castSucc, j)) from
          funext fun _ ↦ by ring, integral_const_mul, h2 i j]
  · rw [integral_mul_const, h1 i]
  · simp_rw [mul_assoc, integral_const_mul, h2 i j]
  · rw [show (fun x : EuclideanSpace ℝ (Fin (nD + 1) × nx) ↦
        u t a * x.ofLp (t.castSucc, i) * (u t b * x.ofLp (t.castSucc, j))) =
        fun x ↦ (u t a * u t b) * (x.ofLp (t.castSucc, i) * x.ofLp (t.castSucc, j)) from
          funext fun _ ↦ by ring, integral_const_mul, h2 i j]
  · simp_rw [mul_assoc, integral_const_mul, integral_mul_const, h1 i]; ring
  · rw [integral_const_mul, h1 j]
  · simp_rw [← mul_assoc, integral_const_mul, h1 j]
  · simp

/-- Under `θ ∈ FeasibleParams nx nu ny` and `InputExcitation u`, `posteriorPsi θ u y` is positive
definite. -/
theorem posDef_posteriorPsi {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) : (posteriorPsi θ u y).PosDef := by
  rw [posteriorPsi_eq_psiFromMoments hθ u y]
  exact posDef_psiFromMoments _
    (fun t ↦ (posteriorStateCov_posDef hθ u).submatrix fun _ _ h ↦ Prod.ext_iff.mp h |>.2) hu

/-- Under `θ ∈ FeasibleParams nx nu ny` and `InputExcitation u`, `posteriorPhi θ u y` is positive
definite. -/
theorem posDef_posteriorPhi {nD : ℕ} {θ : ParamSpace nx nu ny}
    (hθ : θ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    (y : Fin nD → ny → ℝ) : (posteriorPhi θ u y).PosDef := by
  rw [posteriorPhi_eq_phiFromMoments hθ u y]
  exact posDef_phiFromMoments _
    (fun t ↦ (posteriorStateCov_posDef hθ u).submatrix fun _ _ h ↦ Prod.ext_iff.mp h |>.2) hu

end PosteriorExpectations
end PosteriorGramMatrices
end Papers.arxiv_2502_15667
