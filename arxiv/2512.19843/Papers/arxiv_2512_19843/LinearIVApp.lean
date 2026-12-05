module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2512_19843.TestingDefs
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Quantile

/-!
# Application 1: CLR Test in the Homoskedastic Linear IV Model (`arXiv:2512.19843v1`)

This module formalizes the Section 6.1 algebraic model, orthogonalized statistics, Wishart
invariant bridge, canonical CLR/LM conditional critical-value constructions, and Appendix A.3
adaptive step-size schedules of Ketz, McCloskey, and Scherer (2025), *"Numerical Analysis of
Test Optimality"* (distributional Gaussian/Wishart laws and exact conditional/unconditional size
proofs follow in `Papers.arxiv_2512_19843.LinearIVDist`):

1. **Reduced-form model and orthogonalized statistics**: `ivReducedFormError`,
   `ivStructuralToReducedForm`, `ivSignalMatrix`, `ivReducedFormMatrix_eq`, coefficient vectors
   `ivVecA` ($a = (\beta, 1)'$) and `ivVecB` ($b_0 = (1, -\beta_0)'$), orthogonality
   `ivVecB_dotProduct_ivVecA`, and the canonical transformations `ivStatS` and repaired `ivStatT`
   constructed from $(Z'Z)^{-1/2}$ via `CFC.sqrt` (`TauCeti.Analysis.Matrix.Sqrt`), together with
   `ivStatS_reducedForm_null`, `ivStatT_reducedForm_null`, and
   `ivConcentrationParam_eq_norm_sq_sqrt`.
2. **Maximal invariant matrix $Q$, Wishart Gram bridge, and CLR/LM tests**: `ivMatrixQ`,
   `coe_wishartGram_ivMatrixQ` bridging to `TauCeti.Probability.wishartGram`, symmetry,
   Cauchy–Schwarz determinant nonnegativity, orthogonal rotation invariance
   `ivMatrixQ_mulVec_of_transpose_mul_self`, concentration parameter $\lambda = \pi' Z' Z \pi$,
   Moreira's LR statistic (`clrStat`), Kleibergen's LM statistic (`lmStat`), genuine quantile
   critical values `lmCritVal` ($\chi^2_{1-\alpha}(1)$ via `TauCeti.Probability.chiSquaredMeasure`
   and `Measure.quantile`) and `clrCritVal` ($\mathrm{cv}_{1-\alpha}(q_T)$ via `clrCondLaw`),
   measurable tests `clrTest` and `lmTest` in `testSet`, fixed-$\Sigma$ reduced-form covariance
   `ivReducedFormCov`, and sign-reversal mirror symmetry.
3. **Appendix A.3 adaptive step-size schedules**: `adaptiveOuterStep` ($h_k$) and
   `adaptiveInnerStep` ($\tilde{h}_k$) and their uniform $[10^{-4}, 10^{-2}]$ bounds.

## Main declarations

- `Papers.arxiv_2512_19843.ivReducedFormError`,
  `Papers.arxiv_2512_19843.ivStructuralToReducedForm`,
  `Papers.arxiv_2512_19843.ivSignalMatrix`,
  `Papers.arxiv_2512_19843.ivReducedFormMatrix_eq`.
- `Papers.arxiv_2512_19843.ivVecA`, `Papers.arxiv_2512_19843.ivVecB`,
  `Papers.arxiv_2512_19843.ivStatS`, `Papers.arxiv_2512_19843.ivStatT`,
  `Papers.arxiv_2512_19843.ivStatS_reducedForm_null`,
  `Papers.arxiv_2512_19843.ivStatT_reducedForm_null`.
- `Papers.arxiv_2512_19843.ivMatrixQ`,
  `Papers.arxiv_2512_19843.coe_wishartGram_ivMatrixQ`,
  `Papers.arxiv_2512_19843.ivMatrixQ_det_nonneg`,
  `Papers.arxiv_2512_19843.ivMatrixQ_mulVec_of_transpose_mul_self`,
  `Papers.arxiv_2512_19843.ivConcentrationParam`.
- `Papers.arxiv_2512_19843.clrStat`, `Papers.arxiv_2512_19843.lmStat`,
  `Papers.arxiv_2512_19843.lmCritVal`, `Papers.arxiv_2512_19843.lmTest`,
  `Papers.arxiv_2512_19843.clrStatFromU`, `Papers.arxiv_2512_19843.clrCondLaw`,
  `Papers.arxiv_2512_19843.clrCritVal`, `Papers.arxiv_2512_19843.clrTest`,
  `Papers.arxiv_2512_19843.ivReducedFormCov`,
  `Papers.arxiv_2512_19843.adaptiveOuterStep`,
  `Papers.arxiv_2512_19843.adaptiveInnerStep`.

## Source correspondence

- Section 6.1 (`\label{sec:linearIV:app}`, `\eqref{eq:H0:linearIV}`, lines 733–860):
  `ivReducedFormError`, `ivStructuralToReducedForm`, `ivSignalMatrix`, `ivReducedFormMatrix_eq`,
  `ivVecA`, `ivVecB`, `ivVecB_dotProduct_ivVecA`, `ivStatS`, `ivStatT` (repaired normalization),
  `ivStatS_reducedForm_null`, `ivStatT_reducedForm_null`, `ivQS`, `ivQST`, `ivQT`, `ivMatrixQ`,
  `coe_wishartGram_ivMatrixQ`, `ivMatrixQ_isSymm`, `ivQST_sq_le_ivQS_mul_ivQT`,
  `ivMatrixQ_det_nonneg`, `ivMatrixQ_mulVec_of_transpose_mul_self`, `ivConcentrationParam`,
  `ivConcentrationParam_eq_dotProduct_transpose_mul`, `ivConcentrationParam_eq_norm_sq_sqrt`,
  `clrStat`, `lmStat`, `clrStat_of_qST_eq_zero`, `clrStat_nonneg`, `qS_sub_qT_le_clrStat`,
  `clrStat_quadratic_eq`, `clrStat_le_qS`, `qT_mul_lmStat_le_clrStat`, `lmCritVal`, `lmTest`,
  `lmTest_mem_testSet`, `clrStatFromU`, `clrCondLaw`, `clrCritVal`, `measurable_clrCritVal`,
  `clrTest`, `clrTest_mem_testSet`, `ivReducedFormCov`, `ivReducedFormCov_posDef`,
  `clrTest_neg_qST`, `lmTest_neg_qST`, `clrTest_neg_S`, `lmTest_neg_S`.
- Appendix A.3 (`\label{app:details:applications}`, lines 1416–1435): `adaptiveOuterStep`,
  `adaptiveOuterStep_mem_Icc`, `adaptiveOuterStep_pos`, `adaptiveInnerStep`,
  `adaptiveInnerStep_mem_Icc`, `adaptiveInnerStep_pos`.

## Formalization Notes

- `TestOpt.tex:761` prints $(a_0'\Omega a_0)^{-1/2}$ instead of $(a_0'\Omega^{-1} a_0)^{-1/2}$
  in $T$. Here `ivStatT` uses the mathematically consistent normalization
  $(a_0'\Omega^{-1} a_0)^{-1/2}$ ensuring $\mathrm{Cov}(T) = I_k$; see
  `README.md#formalization-notes` and `Counterexamples.lean`
  (`erratum4_literal_ivStatT_cov_fails`).
-/

public noncomputable section

open Matrix MeasureTheory Set
open scoped MatrixOrder

namespace Papers.arxiv_2512_19843

/-! ### Reduced-Form Model and Orthogonalized Transformations $S$ and $T$ -/

/-- Reduced-form error vector $v_1 = u + \beta v_2 \in \mathbb{R}^n$ obtained by substituting the
first-stage equation $y_2 = Z\pi + v_2$ into the structural equation $y_1 = \beta y_2 + u$. -/
def ivReducedFormError {n : ℕ} (β : ℝ) (u v₂ : Fin n → ℝ) : Fin n → ℝ :=
  u + β • v₂

theorem ivReducedFormError_def {n : ℕ} (β : ℝ) (u v₂ : Fin n → ℝ) :
    ivReducedFormError β u v₂ = u + β • v₂ := by rfl

@[simp, grind =]
theorem ivReducedFormError_apply {n : ℕ} (β : ℝ) (u v₂ : Fin n → ℝ) (i : Fin n) :
    ivReducedFormError β u v₂ i = u i + β * v₂ i := by rfl

/-- Substituting $y_2 = Z\pi + v_2$ into $y_1 = \beta y_2 + u$ yields
$y_1 = \beta (Z\pi) + v_1$ with $v_1 = u + \beta v_2$. -/
theorem ivStructuralToReducedForm {n k : ℕ} {y₁ y₂ u v₂ : Fin n → ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {β : ℝ} {π : Fin k → ℝ}
    (hy₁ : y₁ = β • y₂ + u) (hy₂ : y₂ = Z.mulVec π + v₂) :
    y₁ = β • Z.mulVec π + ivReducedFormError β u v₂ := by
  rw [hy₁, hy₂, ivReducedFormError, smul_add]
  abel

/-- Reduced-form coefficient vector $a(\beta) = (\beta, 1)' \in \mathbb{R}^2$. -/
def ivVecA (β : ℝ) : Fin 2 → ℝ :=
  ![β, 1]

theorem ivVecA_def (β : ℝ) : ivVecA β = ![β, 1] := by rfl

@[simp, grind =]
theorem ivVecA_zero (β : ℝ) : ivVecA β 0 = β := by rfl

@[simp, grind =]
theorem ivVecA_one (β : ℝ) : ivVecA β 1 = 1 := by rfl

/-- Null orthogonalizing vector $b_0(\beta_0) = (1, -\beta_0)' \in \mathbb{R}^2$. -/
def ivVecB (β₀ : ℝ) : Fin 2 → ℝ :=
  ![1, -β₀]

theorem ivVecB_def (β₀ : ℝ) : ivVecB β₀ = ![1, -β₀] := by rfl

@[simp, grind =]
theorem ivVecB_zero (β₀ : ℝ) : ivVecB β₀ 0 = 1 := by rfl

@[simp, grind =]
theorem ivVecB_one (β₀ : ℝ) : ivVecB β₀ 1 = -β₀ := by rfl

/-- Inner product identity $a(\beta)' b_0(\beta_0) = \beta - \beta_0$. -/
theorem ivVecA_dotProduct_ivVecB (β β₀ : ℝ) :
    dotProduct (ivVecA β) (ivVecB β₀) = β - β₀ := by
  simp [ivVecA_def, ivVecB_def, dotProduct, Fin.sum_univ_two]
  ring

/-- The vectors $b_0 = (1, -\beta_0)'$ and $a_0 = (\beta_0, 1)'$ are orthogonal:
$b_0' a_0 = 0$. -/
theorem ivVecB_dotProduct_ivVecA (β₀ : ℝ) :
    dotProduct (ivVecB β₀) (ivVecA β₀) = 0 := by
  rw [dotProduct_comm, ivVecA_dotProduct_ivVecB, sub_self]

/-- Rank-one reduced-form signal matrix $Z \pi a' \in \mathbb{R}^{n \times 2}$. -/
def ivSignalMatrix {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ) (a : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (Z.mulVec π i) * a j

theorem ivSignalMatrix_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ)
    (a : Fin 2 → ℝ) :
    ivSignalMatrix Z π a = Matrix.of fun i j ↦ (Z.mulVec π i) * a j := by rfl

/-- Action of the signal matrix $Z \pi a'$ on a 2-vector $w$:
$(Z \pi a') w = (a' w) \cdot Z\pi$. -/
theorem ivSignalMatrix_mulVec {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ)
    (a w : Fin 2 → ℝ) :
    (ivSignalMatrix Z π a).mulVec w = dotProduct a w • Z.mulVec π := by
  ext i
  simp only [ivSignalMatrix_def, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix reduced-form representation $Y = [y_1, y_2] = Z\pi a(\beta)' + [v_1, v_2]$. -/
theorem ivReducedFormMatrix_eq {n k : ℕ} {y₁ y₂ v₁ v₂ : Fin n → ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {β : ℝ} {π : Fin k → ℝ}
    (hy₁ : y₁ = β • Z.mulVec π + v₁) (hy₂ : y₂ = Z.mulVec π + v₂) :
    Matrix.of (fun i j ↦ if j = 0 then y₁ i else y₂ i) =
      ivSignalMatrix Z π (ivVecA β) + Matrix.of (fun i j ↦ if j = 0 then v₁ i else v₂ i) := by
  ext i j
  fin_cases j
  · simp [ivSignalMatrix_def, ivVecA_zero, hy₁, mul_comm]
  · simp [ivSignalMatrix_def, ivVecA_one, hy₂]

/-- Transformation $S = (Z'Z)^{-1/2} Z' Y b_0 \cdot (b_0'\Omega b_0)^{-1/2}$ from Section 6.1,
using the continuous-functional-calculus matrix square root `CFC.sqrt`. -/
def ivStatS {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin 2) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) : Fin k → ℝ :=
  let b₀ := ivVecB β₀
  (Real.sqrt (dotProduct b₀ (Ω.mulVec b₀)))⁻¹ •
    ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec (Z.transpose.mulVec (Y.mulVec b₀)))

theorem ivStatS_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin 2) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) :
    ivStatS Z Y Ω β₀ =
      (Real.sqrt (dotProduct (ivVecB β₀) (Ω.mulVec (ivVecB β₀))))⁻¹ •
        ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec
          (Z.transpose.mulVec (Y.mulVec (ivVecB β₀)))) := by rfl

/-- Repaired transformation
$T = (Z'Z)^{-1/2} Z' Y \Omega^{-1} a_0 \cdot (a_0'\Omega^{-1} a_0)^{-1/2}$ from Section 6.1
(correcting `TestOpt.tex:761`, which omits the inverse on $\Omega$ inside the scalar normalization
factor). -/
def ivStatT {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin 2) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) : Fin k → ℝ :=
  let a₀ := ivVecA β₀
  (Real.sqrt (dotProduct a₀ (Ω⁻¹.mulVec a₀)))⁻¹ •
    ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec (Z.transpose.mulVec (Y.mulVec (Ω⁻¹.mulVec a₀))))

theorem ivStatT_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin 2) ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) :
    ivStatT Z Y Ω β₀ =
      (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))))⁻¹ •
        ((CFC.sqrt (Z.transpose * Z))⁻¹.mulVec
          (Z.transpose.mulVec (Y.mulVec (Ω⁻¹.mulVec (ivVecA β₀))))) := by rfl

/-- Under the null hypothesis $\beta = \beta_0$ in the reduced form
$Y = Z \pi a(\beta_0)' + V$, the statistic $S$ eliminates the signal $Z\pi a(\beta_0)'$ identically
because $a(\beta_0)' b_0 = 0$. -/
theorem ivStatS_reducedForm_null {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℝ) (β₀ : ℝ) (π : Fin k → ℝ) :
    ivStatS Z (ivSignalMatrix Z π (ivVecA β₀) + V) Ω β₀ = ivStatS Z V Ω β₀ := by
  simp only [ivStatS_def, Matrix.add_mulVec, ivSignalMatrix_mulVec, ivVecA_dotProduct_ivVecB,
    sub_self, zero_smul, zero_add]

theorem isUnit_cfc_sqrt_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) := by
  have hmul := hA.posSemidef.sqrt_mul_transpose_sqrt
  have hsym : (CFC.sqrt A).transpose = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  rw [hsym] at hmul
  have hdet_sq : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
    rw [← Matrix.det_mul, hmul]
  have hdet_ne : (CFC.sqrt A).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact hA.det_pos.ne' hdet_sq.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)

theorem inv_cfc_sqrt_mul_transpose_mul_self {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZZ : (Z.transpose * Z).PosDef) :
    (CFC.sqrt (Z.transpose * Z))⁻¹ * (Z.transpose * Z) = CFC.sqrt (Z.transpose * Z) := by
  have hmul := hZZ.posSemidef.sqrt_mul_transpose_sqrt
  have hsym : (CFC.sqrt (Z.transpose * Z)).transpose = CFC.sqrt (Z.transpose * Z) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  rw [hsym] at hmul
  have hinv : (CFC.sqrt (Z.transpose * Z))⁻¹ * CFC.sqrt (Z.transpose * Z) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hZZ))
  calc
    (CFC.sqrt (Z.transpose * Z))⁻¹ * (Z.transpose * Z)
        = (CFC.sqrt (Z.transpose * Z))⁻¹ *
            (CFC.sqrt (Z.transpose * Z) * CFC.sqrt (Z.transpose * Z)) := by rw [hmul]
    _ = ((CFC.sqrt (Z.transpose * Z))⁻¹ * CFC.sqrt (Z.transpose * Z)) *
          CFC.sqrt (Z.transpose * Z) := by rw [Matrix.mul_assoc]
    _ = CFC.sqrt (Z.transpose * Z) := by rw [hinv, Matrix.one_mul]

/-- Under $Y = Z\pi a(\beta_0)' + V$ with $(Z'Z) \succ 0$ and $\Omega \succ 0$, the repaired
statistic $T$ shifts additively by $\sqrt{a_0' \Omega^{-1} a_0}\, (Z'Z)^{1/2} \pi$. -/
theorem ivStatT_reducedForm_null {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (V : Matrix (Fin n) (Fin 2) ℝ) {Ω : Matrix (Fin 2) (Fin 2) ℝ} (β₀ : ℝ) (π : Fin k → ℝ)
    (hZZ : (Z.transpose * Z).PosDef) (hΩ : Ω.PosDef) :
    ivStatT Z (ivSignalMatrix Z π (ivVecA β₀) + V) Ω β₀ =
      Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) •
          (CFC.sqrt (Z.transpose * Z)).mulVec π +
        ivStatT Z V Ω β₀ := by
  have ha0 : ivVecA β₀ ≠ 0 := by
    intro h0
    have := congr_fun h0 1
    simp [ivVecA_one] at this
  have hpos : 0 < dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀)) := by
    simpa only [star_trivial] using hΩ.inv.dotProduct_mulVec_pos ha0
  have hsqrt_ne : Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  rw [ivStatT_def, ivStatT_def, Matrix.add_mulVec, ivSignalMatrix_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_add, smul_add]
  congr 1
  have hzzπ : Z.transpose.mulVec (Z.mulVec π) = (Z.transpose * Z).mulVec π := by
    rw [Matrix.mulVec_mulVec]
  have hsqrtπ : (CFC.sqrt (Z.transpose * Z))⁻¹.mulVec ((Z.transpose * Z).mulVec π) =
      (CFC.sqrt (Z.transpose * Z)).mulVec π := by
    rw [Matrix.mulVec_mulVec, inv_cfc_sqrt_mul_transpose_mul_self hZZ]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, hzzπ, hsqrtπ]
  congr 1
  calc
    (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))))⁻¹ *
        dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))
      = (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))))⁻¹ *
          (Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) *
            Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀)))) := by
          rw [Real.mul_self_sqrt hpos.le]
    _ = Real.sqrt (dotProduct (ivVecA β₀) (Ω⁻¹.mulVec (ivVecA β₀))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

/-! ### Maximal Rotation-Invariant Matrix $Q$ and Concentration Parameter $\lambda$ -/

/-- The $(1, 1)$ entry $Q_S = S'S$ of the maximal rotation-invariant matrix $Q$. -/
def ivQS {k : ℕ} (S : Fin k → ℝ) : ℝ :=
  dotProduct S S

theorem ivQS_def {k : ℕ} (S : Fin k → ℝ) : ivQS S = dotProduct S S := by rfl

/-- The off-diagonal entry $Q_{ST} = S'T$ of the maximal rotation-invariant matrix $Q$. -/
def ivQST {k : ℕ} (S T : Fin k → ℝ) : ℝ :=
  dotProduct S T

theorem ivQST_def {k : ℕ} (S T : Fin k → ℝ) : ivQST S T = dotProduct S T := by rfl

theorem ivQST_comm {k : ℕ} (S T : Fin k → ℝ) : ivQST S T = ivQST T S :=
  dotProduct_comm S T

/-- The $(2, 2)$ entry $Q_T = T'T$ of the maximal rotation-invariant matrix $Q$. -/
def ivQT {k : ℕ} (T : Fin k → ℝ) : ℝ :=
  dotProduct T T

theorem ivQT_def {k : ℕ} (T : Fin k → ℝ) : ivQT T = dotProduct T T := by rfl

/-- The $2 \times 2$ maximal invariant matrix
$Q = \begin{bmatrix} Q_S & Q_{ST} \\ Q_{ST} & Q_T \end{bmatrix}
= \begin{bmatrix} S'S & S'T \\ T'S & T'T \end{bmatrix}$. -/
def ivMatrixQ {k : ℕ} (S T : Fin k → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![ivQS S, ivQST S T], ![ivQST S T, ivQT T]]

theorem ivMatrixQ_def {k : ℕ} (S T : Fin k → ℝ) :
    ivMatrixQ S T = Matrix.of ![![ivQS S, ivQST S T], ![ivQST S T, ivQT T]] := by rfl

@[simp, grind =]
theorem ivMatrixQ_zero_zero {k : ℕ} (S T : Fin k → ℝ) :
    ivMatrixQ S T 0 0 = ivQS S := by rfl

@[simp, grind =]
theorem ivMatrixQ_zero_one {k : ℕ} (S T : Fin k → ℝ) :
    ivMatrixQ S T 0 1 = ivQST S T := by rfl

@[simp, grind =]
theorem ivMatrixQ_one_zero {k : ℕ} (S T : Fin k → ℝ) :
    ivMatrixQ S T 1 0 = ivQST S T := by rfl

@[simp, grind =]
theorem ivMatrixQ_one_one {k : ℕ} (S T : Fin k → ℝ) :
    ivMatrixQ S T 1 1 = ivQT T := by rfl

/-- Canonical carrier bridge: `ivMatrixQ S T` coincides identically with the underlying
`Matrix (Fin 2) (Fin 2) ℝ` of `TauCeti.Probability.wishartGram`. -/
theorem coe_wishartGram_ivMatrixQ {k : ℕ} (S T : Fin k → ℝ) :
    (TauCeti.Probability.wishartGram (fun r : Fin k ↦ WithLp.toLp 2 ![S r, T r]) :
        Matrix (Fin 2) (Fin 2) ℝ) = ivMatrixQ S T := by
  rw [TauCeti.Probability.coe_wishartGram]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, ivQS_def, ivQST_def, ivQT_def, dotProduct, mul_comm]

/-- Nonnegativity of $Q_S = S'S \ge 0$. -/
theorem ivQS_nonneg {k : ℕ} (S : Fin k → ℝ) : 0 ≤ ivQS S := by
  rw [ivQS_def, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (S i)

/-- Nonnegativity of $Q_T = T'T \ge 0$. -/
theorem ivQT_nonneg {k : ℕ} (T : Fin k → ℝ) : 0 ≤ ivQT T := by
  rw [ivQT_def, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (T i)

/-- The $2 \times 2$ invariant matrix $Q$ is symmetric. -/
theorem ivMatrixQ_isSymm {k : ℕ} (S T : Fin k → ℝ) : (ivMatrixQ S T).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Cauchy–Schwarz inequality $Q_{ST}^2 \le Q_S Q_T$ for the entries of $Q$. -/
theorem ivQST_sq_le_ivQS_mul_ivQT {k : ℕ} (S T : Fin k → ℝ) :
    (ivQST S T) ^ 2 ≤ ivQS S * ivQT T := by
  simpa only [ivQST_def, ivQS_def, ivQT_def, dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S T

/-- The determinant of $Q$ is $\det(Q) = Q_S Q_T - Q_{ST}^2$. -/
theorem ivMatrixQ_det {k : ℕ} (S T : Fin k → ℝ) :
    (ivMatrixQ S T).det = ivQS S * ivQT T - (ivQST S T) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [ivMatrixQ_zero_zero, ivMatrixQ_zero_one, ivMatrixQ_one_zero, ivMatrixQ_one_one, sq]

/-- The determinant of the $2 \times 2$ invariant matrix $Q$ is nonnegative:
$\det(Q) = Q_S Q_T - Q_{ST}^2 \ge 0$. -/
theorem ivMatrixQ_det_nonneg {k : ℕ} (S T : Fin k → ℝ) :
    0 ≤ (ivMatrixQ S T).det := by
  rw [ivMatrixQ_det]
  linarith [ivQST_sq_le_ivQS_mul_ivQT S T]

private lemma dotProduct_mulVec_of_transpose_mul_self {k : ℕ}
    {U : Matrix (Fin k) (Fin k) ℝ} (hU : U.transpose * U = 1) (x y : Fin k → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]

/-- Rotational invariance of $Q$: for any orthogonal matrix $U \in \mathbb{R}^{k \times k}$
satisfying $U'U = I_k$, replacing $(S, T)$ by $(US, UT)$ leaves $Q$ unchanged. -/
theorem ivMatrixQ_mulVec_of_transpose_mul_self {k : ℕ}
    {U : Matrix (Fin k) (Fin k) ℝ} (hU : U.transpose * U = 1) (S T : Fin k → ℝ) :
    ivMatrixQ (U.mulVec S) (U.mulVec T) = ivMatrixQ S T := by
  have hS : ivQS (U.mulVec S) = ivQS S :=
    dotProduct_mulVec_of_transpose_mul_self hU S S
  have hST : ivQST (U.mulVec S) (U.mulVec T) = ivQST S T :=
    dotProduct_mulVec_of_transpose_mul_self hU S T
  have hT : ivQT (U.mulVec T) = ivQT T :=
    dotProduct_mulVec_of_transpose_mul_self hU T T
  simp only [ivMatrixQ_def, hS, hST, hT]

/-- The IV concentration parameter $\lambda = (Z\pi)'(Z\pi) = \pi' Z' Z \pi$. -/
def ivConcentrationParam {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ) : ℝ :=
  dotProduct (Z.mulVec π) (Z.mulVec π)

theorem ivConcentrationParam_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ) :
    ivConcentrationParam Z π = dotProduct (Z.mulVec π) (Z.mulVec π) := by rfl

/-- The concentration parameter satisfies $\lambda = \pi' (Z'Z) \pi$. -/
theorem ivConcentrationParam_eq_dotProduct_transpose_mul {n k : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ) :
    ivConcentrationParam Z π = dotProduct π ((Z.transpose * Z).mulVec π) := by
  rw [ivConcentrationParam_def, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    dotProduct_comm]

/-- The concentration parameter equals the squared Euclidean norm of $(Z'Z)^{1/2}\pi$, connecting
the reduced-form mean of $(S, T)$ under $(Z'Z)^{-1/2}$ to $\lambda = \pi' Z' Z \pi$. -/
theorem ivConcentrationParam_eq_norm_sq_sqrt {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (π : Fin k → ℝ) :
    ivConcentrationParam Z π =
      dotProduct ((CFC.sqrt (Z.transpose * Z)).mulVec π)
        ((CFC.sqrt (Z.transpose * Z)).mulVec π) := by
  have hpsd : (Z.transpose * Z).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  have hsym : (CFC.sqrt (Z.transpose * Z)).transpose = CFC.sqrt (Z.transpose * Z) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hfac := hpsd.sqrt_mul_transpose_sqrt
  rw [hsym] at hfac
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hsym, hfac, dotProduct_comm,
    ivConcentrationParam_eq_dotProduct_transpose_mul]

/-- The concentration parameter $\lambda = \pi' Z' Z \pi$ is always nonnegative. -/
theorem ivConcentrationParam_nonneg {n k : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) (π : Fin k → ℝ) :
    0 ≤ ivConcentrationParam Z π := by
  rw [ivConcentrationParam_def, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (Z.mulVec π i)

/-! ### Moreira's CLR and Kleibergen's LM Statistics and Tests -/

/-- Moreira's (2003) likelihood-ratio statistic
$\mathrm{LR} = \frac{1}{2}\left(Q_S - Q_T + \sqrt{(Q_S - Q_T)^2 + 4 Q_{ST}^2}\right)$. -/
def clrStat (qS qST qT : ℝ) : ℝ :=
  ((qS - qT) + Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2)) / 2

theorem clrStat_def (qS qST qT : ℝ) :
    clrStat qS qST qT = ((qS - qT) + Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2)) / 2 := by rfl

/-- Kleibergen's (2002) Lagrange multiplier statistic $\mathrm{LM} = Q_{ST}^2 / Q_T$. -/
def lmStat (qST qT : ℝ) : ℝ :=
  qST ^ 2 / qT

theorem lmStat_def (qST qT : ℝ) : lmStat qST qT = qST ^ 2 / qT := by rfl

/-- When $Q_{ST} = 0$, Moreira's LR statistic simplifies to $Q_S - Q_T$ when $Q_T \le Q_S$ and
$0$ when $Q_S \le Q_T$. -/
theorem clrStat_of_qST_eq_zero (qS qT : ℝ) :
    (qT ≤ qS → clrStat qS 0 qT = qS - qT) ∧ (qS ≤ qT → clrStat qS 0 qT = 0) := by
  have hsqrt : Real.sqrt ((qS - qT) ^ 2 + 4 * (0 : ℝ) ^ 2) = |qS - qT| := by
    simp [Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    rw [clrStat_def, hsqrt, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · intro h
    rw [clrStat_def, hsqrt, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- Moreira's LR statistic is always nonnegative: $\mathrm{LR} \ge 0$. -/
theorem clrStat_nonneg (qS qST qT : ℝ) : 0 ≤ clrStat qS qST qT := by
  rw [clrStat_def]
  have habs : |qS - qT| ≤ Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg qST]
  have hneg : -(qS - qT) ≤ |qS - qT| := neg_le_abs (qS - qT)
  linarith

/-- Moreira's LR statistic satisfies $Q_S - Q_T \le \mathrm{LR}$. -/
theorem qS_sub_qT_le_clrStat (qS qST qT : ℝ) : qS - qT ≤ clrStat qS qST qT := by
  rw [clrStat_def]
  have habs : |qS - qT| ≤ Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg qST]
  have hle : qS - qT ≤ |qS - qT| := le_abs_self (qS - qT)
  linarith

/-- Quadratic eigenvalue identity for Moreira's LR statistic:
$\mathrm{LR} \cdot (\mathrm{LR} - (Q_S - Q_T)) = Q_{ST}^2$. -/
theorem clrStat_quadratic_eq (qS qST qT : ℝ) :
    clrStat qS qST qT * (clrStat qS qST qT - (qS - qT)) = qST ^ 2 := by
  rw [clrStat_def]
  have hnonneg : 0 ≤ (qS - qT) ^ 2 + 4 * qST ^ 2 := by positivity
  have hsq : Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) ^ 2 = (qS - qT) ^ 2 + 4 * qST ^ 2 :=
    Real.sq_sqrt hnonneg
  calc
    ((qS - qT + Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2)) / 2) *
        ((qS - qT + Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2)) / 2 - (qS - qT))
      = (Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) ^ 2 - (qS - qT) ^ 2) / 4 := by ring
    _ = ((qS - qT) ^ 2 + 4 * qST ^ 2 - (qS - qT) ^ 2) / 4 := by rw [hsq]
    _ = qST ^ 2 := by ring

/-- Under $Q_{ST}^2 \le Q_S Q_T$ with $Q_S, Q_T \ge 0$, Moreira's LR statistic is bounded above by
the Anderson–Rubin statistic $Q_S$: $\mathrm{LR} \le Q_S$. -/
theorem clrStat_le_qS {qS qST qT : ℝ} (hqS : 0 ≤ qS) (hqT : 0 ≤ qT)
    (hcs : qST ^ 2 ≤ qS * qT) : clrStat qS qST qT ≤ qS := by
  rw [clrStat_def]
  have hrad : (qS - qT) ^ 2 + 4 * qST ^ 2 ≤ (qS + qT) ^ 2 := by
    calc
      (qS - qT) ^ 2 + 4 * qST ^ 2 ≤ (qS - qT) ^ 2 + 4 * (qS * qT) := by linarith
      _ = (qS + qT) ^ 2 := by ring
  have hsqrt : Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) ≤ qS + qT := by
    calc
      Real.sqrt ((qS - qT) ^ 2 + 4 * qST ^ 2) ≤ Real.sqrt ((qS + qT) ^ 2) :=
        Real.sqrt_le_sqrt hrad
      _ = qS + qT := Real.sqrt_sq (add_nonneg hqS hqT)
  linarith

/-- For any $S, T \in \mathbb{R}^k$, Moreira's LR statistic evaluated at
$(Q_S, Q_{ST}, Q_T) = (S'S, S'T, T'T)$ satisfies $\mathrm{LR} \le Q_S$. -/
theorem clrStat_iv_le_ivQS {k : ℕ} (S T : Fin k → ℝ) :
    clrStat (ivQS S) (ivQST S T) (ivQT T) ≤ ivQS S :=
  clrStat_le_qS (ivQS_nonneg S) (ivQT_nonneg T) (ivQST_sq_le_ivQS_mul_ivQT S T)

/-- Relationship between Kleibergen's LM statistic and Moreira's LR statistic when $Q_S \ge 0$
and $Q_T > 0$: $Q_T \cdot \mathrm{LM} = Q_{ST}^2 \le (\mathrm{LR} + Q_T) \cdot \mathrm{LR}$. -/
theorem qT_mul_lmStat_le_clrStat {qS qST qT : ℝ} (hqS : 0 ≤ qS) (hqT : 0 < qT) :
    qT * lmStat qST qT ≤ (clrStat qS qST qT + qT) * clrStat qS qST qT := by
  have hlm : qT * lmStat qST qT = qST ^ 2 := by
    rw [lmStat_def, mul_div_cancel₀ _ (ne_of_gt hqT)]
  have hquad := clrStat_quadratic_eq qS qST qT
  have hnonneg : 0 ≤ qS * clrStat qS qST qT := mul_nonneg hqS (clrStat_nonneg qS qST qT)
  linarith

/-- Canonical $\chi^2_{1-\alpha}(1)$ upper critical value for Kleibergen's LM test, defined via
`TauCeti.Probability.chiSquaredMeasure 1` and `Measure.quantile`. -/
def lmCritVal (α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α)

theorem lmCritVal_def (α : ℝ) :
    lmCritVal α = (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α) := by rfl

/-- Conditional distribution of Moreira's LR statistic given $Q_T = q_T$, defined as the pushforward
of $\chi^2(1) \otimes \chi^2(k-1)$ under $(u_1, u_2) \mapsto \frac{1}{2}(u_1 + u_2 - q_T +
\sqrt{(u_1 + u_2 - q_T)^2 + 4 q_T u_1})$. -/
def clrStatFromU (qT u₁ u₂ : ℝ) : ℝ :=
  ((u₁ + u₂ - qT) + Real.sqrt ((u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁)) / 2

theorem clrStatFromU_def (qT u₁ u₂ : ℝ) :
    clrStatFromU qT u₁ u₂ =
      ((u₁ + u₂ - qT) + Real.sqrt ((u₁ + u₂ - qT) ^ 2 + 4 * qT * u₁)) / 2 := by rfl

/-- Moreira's (2003) exact conditional null distribution of $\mathrm{LR}$ given $Q_T = q_T$ for
$k$ instruments: the law of `clrStatFromU qT u₁ u₂` under
$(u_1, u_2) \sim \chi^2(1) \otimes \chi^2(k - 1)$. -/
def clrCondLaw (k : ℕ) (qT : ℝ) : Measure ℝ :=
  ((TauCeti.Probability.chiSquaredMeasure 1).prod
    (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ))).map
      (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2)

theorem clrCondLaw_def (k : ℕ) (qT : ℝ) :
    clrCondLaw k qT =
      ((TauCeti.Probability.chiSquaredMeasure 1).prod
        (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ))).map
          (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) := by rfl

/-- For every $k$ and $q_T$, `clrCondLaw k qT` is a probability measure. -/
theorem isProbabilityMeasure_clrCondLaw (k : ℕ) (qT : ℝ) :
    IsProbabilityMeasure (clrCondLaw k qT) := by
  rw [clrCondLaw_def]
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have h2 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hcont : Continuous (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) := by
    have hfun : (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) =
        fun u ↦ ((u.1 + u.2 - qT) +
          Real.sqrt ((u.1 + u.2 - qT) ^ 2 + 4 * qT * u.1)) / 2 := by rfl
    rw [hfun]
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).mpr
    (Measure.prod.instIsProbabilityMeasure _ _)

/-- The kernel `qT ↦ clrCondLaw k qT` is measurable from `ℝ` to `Measure ℝ`. -/
theorem measurable_clrCondLaw (k : ℕ) : Measurable (clrCondLaw k) := by
  have h1 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have h2 : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let μ : Measure (ℝ × ℝ) := (TauCeti.Probability.chiSquaredMeasure 1).prod
    (TauCeti.Probability.chiSquaredMeasure ((k - 1 : ℕ) : ℝ))
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ clrStatFromU p.1 p.2.1 p.2.2) := by
    have hfun : (fun p : ℝ × (ℝ × ℝ) ↦ clrStatFromU p.1 p.2.1 p.2.2) =
        fun p ↦ ((p.2.1 + p.2.2 - p.1) +
          Real.sqrt ((p.2.1 + p.2.2 - p.1) ^ 2 + 4 * p.1 * p.2.1)) / 2 := by rfl
    rw [hfun]
    fun_prop
  have hS : MeasurableSet {p : ℝ × (ℝ × ℝ) | clrStatFromU p.1 p.2.1 p.2.2 ∈ s} :=
    hs.preimage hcont.measurable
  have hmap : ∀ qT : ℝ, clrCondLaw k qT s =
      μ (Prod.mk qT ⁻¹' {p : ℝ × (ℝ × ℝ) | clrStatFromU p.1 p.2.1 p.2.2 ∈ s}) := fun qT ↦ by
    have hu : Measurable (fun u : ℝ × ℝ ↦ clrStatFromU qT u.1 u.2) :=
      hcont.measurable.comp measurable_prodMk_left
    rw [clrCondLaw_def, Measure.map_apply hu hs]
    rfl
  simpa only [funext hmap] using measurable_measure_prodMk_left (ν := μ) hS

/-- Canonical conditional critical value $\mathrm{cv}_{1-\alpha}(q_T)$ of Moreira's (2003)
CLR test (`TestOpt.tex:780`): the $(1 - \alpha)$-quantile of `clrCondLaw k qT`. -/
def clrCritVal (k : ℕ) (α qT : ℝ) : ℝ :=
  (clrCondLaw k qT).quantile (1 - α)

theorem clrCritVal_def (k : ℕ) (α qT : ℝ) :
    clrCritVal k α qT = (clrCondLaw k qT).quantile (1 - α) := by rfl

/-- For $\alpha \in (0, 1)$, the conditional critical-value map
$q_T \mapsto \mathrm{cv}_{1-\alpha}(q_T)$ is Borel measurable. -/
theorem measurable_clrCritVal (k : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Measurable (clrCritVal k α) := by
  have hm := Measure.measurable_quantile_cdf_family (clrCondLaw k) (measurable_clrCondLaw k)
    (isProbabilityMeasure_clrCondLaw k)
  have hmem : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have harg : Measurable (fun qT : ℝ ↦ (qT, (⟨1 - α, hmem⟩ : Set.Ioo (0 : ℝ) 1))) :=
    measurable_id.prodMk measurable_const
  simpa only [Function.comp_def, funext (clrCritVal_def k α)] using hm.comp harg

/-- Moreira's (2003) conditional likelihood-ratio (CLR) test indicator, rejecting $H_0$ when
$\mathrm{LR} > \mathrm{cv}_{1-\alpha}(Q_T)$. -/
def clrTest (k : ℕ) (α qS qST qT : ℝ) : ℝ :=
  if clrCritVal k α qT < clrStat qS qST qT then 1 else 0

theorem clrTest_def (k : ℕ) (α qS qST qT : ℝ) :
    clrTest k α qS qST qT = if clrCritVal k α qT < clrStat qS qST qT then 1 else 0 := by rfl

@[simp, grind =]
theorem clrTest_of_gt {k : ℕ} {α qS qST qT : ℝ} (h : clrCritVal k α qT < clrStat qS qST qT) :
    clrTest k α qS qST qT = 1 := by
  simp [clrTest_def, h]

@[simp, grind =]
theorem clrTest_of_le {k : ℕ} {α qS qST qT : ℝ} (h : clrStat qS qST qT ≤ clrCritVal k α qT) :
    clrTest k α qS qST qT = 0 := by
  simp [clrTest_def, not_lt.mpr h]

/-- The CLR test evaluated on `(S, T) ∈ ℝ^k × ℝ^k` belongs to `testSet` for every
$\alpha \in (0, 1)$. -/
theorem clrTest_mem_testSet {k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      clrTest k α (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)) ∈
      testSet ((Fin k → ℝ) × (Fin k → ℝ)) := by
  rw [mem_testSet_iff]
  have hqS : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQS p.1) := by
    unfold ivQS dotProduct
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_fst).measurable.mul
        (continuous_apply i |>.comp continuous_fst).measurable
  have hqST : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQST p.1 p.2) := by
    unfold ivQST dotProduct
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_fst).measurable.mul
        (continuous_apply i |>.comp continuous_snd).measurable
  have hqT : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQT p.2) := by
    unfold ivQT dotProduct
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_snd).measurable.mul
        (continuous_apply i |>.comp continuous_snd).measurable
  have hclr : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      clrStat (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)) := by
    have hfun : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        clrStat (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)) =
        fun p ↦ ((ivQS p.1 - ivQT p.2) +
          Real.sqrt ((ivQS p.1 - ivQT p.2) ^ 2 + 4 * (ivQST p.1 p.2) ^ 2)) / 2 := by
      ext p; rfl
    rw [hfun]
    exact (((hqS.sub hqT).add ((((hqS.sub hqT).pow_const 2).add
      ((hqST.pow_const 2).const_mul 4)).sqrt)).div_const 2)
  refine ⟨?_, fun p ↦ ?_⟩
  · have hm : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) |
        clrCritVal k α (ivQT p.2) < clrStat (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)} :=
      measurableSet_lt ((measurable_clrCritVal k hα).comp hqT) hclr
    have hfun : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
        clrTest k α (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2)) =
        fun p ↦ if clrCritVal k α (ivQT p.2) <
          clrStat (ivQS p.1) (ivQST p.1 p.2) (ivQT p.2) then 1 else 0 := by
      ext p; rfl
    rw [hfun]
    exact Measurable.ite hm measurable_const measurable_const
  · rw [clrTest_def]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- Kleibergen's (2002) Lagrange multiplier (LM) test indicator, rejecting $H_0$ when
$Q_{ST}^2 / Q_T > \chi^2_{1-\alpha}(1)$ (`lmCritVal α`). -/
def lmTest (α qST qT : ℝ) : ℝ :=
  if lmCritVal α < lmStat qST qT then 1 else 0

theorem lmTest_def (α qST qT : ℝ) :
    lmTest α qST qT = if lmCritVal α < lmStat qST qT then 1 else 0 := by rfl

@[simp, grind =]
theorem lmTest_of_gt {α qST qT : ℝ} (h : lmCritVal α < lmStat qST qT) :
    lmTest α qST qT = 1 := by
  simp [lmTest_def, h]

@[simp, grind =]
theorem lmTest_of_le {α qST qT : ℝ} (h : lmStat qST qT ≤ lmCritVal α) :
    lmTest α qST qT = 0 := by
  simp [lmTest_def, not_lt.mpr h]

/-- Kleibergen's LM test evaluated on `(S, T) ∈ ℝ^k × ℝ^k` belongs to `testSet`. -/
theorem lmTest_mem_testSet {k : ℕ} (α : ℝ) :
    (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ lmTest α (ivQST p.1 p.2) (ivQT p.2)) ∈
      testSet ((Fin k → ℝ) × (Fin k → ℝ)) := by
  rw [mem_testSet_iff]
  have hqST : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQST p.1 p.2) := by
    unfold ivQST dotProduct
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_fst).measurable.mul
        (continuous_apply i |>.comp continuous_snd).measurable
  have hqT : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ ivQT p.2) := by
    unfold ivQT dotProduct
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_apply i |>.comp continuous_snd).measurable.mul
        (continuous_apply i |>.comp continuous_snd).measurable
  have hlm : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      lmStat (ivQST p.1 p.2) (ivQT p.2)) := by
    have hfun : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ lmStat (ivQST p.1 p.2) (ivQT p.2)) =
        fun p ↦ (ivQST p.1 p.2) ^ 2 / ivQT p.2 := by ext p; rfl
    rw [hfun]
    exact (hqST.pow_const 2).div hqT
  refine ⟨?_, fun p ↦ ?_⟩
  · have hm : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) |
        lmCritVal α < lmStat (ivQST p.1 p.2) (ivQT p.2)} :=
      measurableSet_lt measurable_const hlm
    have hfun : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ lmTest α (ivQST p.1 p.2) (ivQT p.2)) =
        fun p ↦ if lmCritVal α < lmStat (ivQST p.1 p.2) (ivQT p.2) then 1 else 0 := by
      ext p; rfl
    rw [hfun]
    exact Measurable.ite hm measurable_const measurable_const
  · rw [lmTest_def]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- Reduced-form error covariance matrix
$\Omega(\beta, \Sigma) = A(\beta)\Sigma A(\beta)'$ induced by $v_1 = u + \beta v_2$,
$v_2 = v_2$ under a fixed structural error covariance $\Sigma$ (Section 6.1, fixed-$\Sigma$
design). -/
def ivReducedFormCov (β : ℝ) (Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, β], ![0, 1]]
  A * Sigma₀ * A.transpose

theorem ivReducedFormCov_def (β : ℝ) (Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ivReducedFormCov β Sigma₀ =
      Matrix.of ![![1, β], ![0, 1]] * Sigma₀ *
        (Matrix.of ![![1, β], ![0, 1]]).transpose := by rfl

/-- The shear matrix $A(\beta) = \begin{pmatrix} 1 & \beta \\ 0 & 1 \end{pmatrix}$ has
determinant $1$, so `ivReducedFormCov β Sigma₀` preserves positive definiteness of $\Sigma$. -/
theorem ivReducedFormCov_posDef (β : ℝ) {Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : Sigma₀.PosDef) :
    (ivReducedFormCov β Sigma₀).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, β], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := A.transpose
  have hdet : U.det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_fin_two]
    simp [A]
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by rw [hdet]; exact isUnit_one)
  have hstar : star U = A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  rw [ivReducedFormCov_def]
  change (A * Sigma₀ * U).PosDef
  rw [← hstar]
  exact hU.posDef_star_left_conjugate_iff.mpr hSigma

/-- Mirror-image symmetry of Moreira's LR statistic under sign reversal of $Q_{ST}$:
$\mathrm{LR}(Q_S, -Q_{ST}, Q_T) = \mathrm{LR}(Q_S, Q_{ST}, Q_T)$. -/
@[simp, grind =]
theorem clrStat_neg_qST (qS qST qT : ℝ) :
    clrStat qS (-qST) qT = clrStat qS qST qT := by
  simp [clrStat_def]

/-- Mirror-image symmetry of Kleibergen's LM statistic under sign reversal of $Q_{ST}$:
$\mathrm{LM}(-Q_{ST}, Q_T) = \mathrm{LM}(Q_{ST}, Q_T)$. -/
@[simp, grind =]
theorem lmStat_neg_qST (qST qT : ℝ) :
    lmStat (-qST) qT = lmStat qST qT := by
  simp [lmStat_def]

/-- Mirror-image symmetry of Moreira's CLR test under sign reversal of $Q_{ST}$. -/
@[simp, grind =]
theorem clrTest_neg_qST (k : ℕ) (α qS qST qT : ℝ) :
    clrTest k α qS (-qST) qT = clrTest k α qS qST qT := by
  simp [clrTest_def]

/-- Mirror-image symmetry of Kleibergen's LM test under sign reversal of $Q_{ST}$. -/
@[simp, grind =]
theorem lmTest_neg_qST (α qST qT : ℝ) :
    lmTest α (-qST) qT = lmTest α qST qT := by
  simp [lmTest_def]

/-- Mirror symmetry under $(S, T) \mapsto (-S, T)$: Moreira's CLR test remains invariant
(Section 6.1, line 850). -/
theorem clrTest_neg_S {k : ℕ} (α : ℝ) (S T : Fin k → ℝ) :
    clrTest k α (ivQS (-S)) (ivQST (-S) T) (ivQT T) =
      clrTest k α (ivQS S) (ivQST S T) (ivQT T) := by
  have hS : ivQS (-S) = ivQS S := by simp [ivQS_def]
  have hST : ivQST (-S) T = -ivQST S T := by simp [ivQST_def]
  rw [hS, hST, clrTest_neg_qST]

/-- Mirror symmetry under $(S, T) \mapsto (-S, T)$: Kleibergen's LM test remains invariant
(Section 6.1, line 850). -/
theorem lmTest_neg_S {k : ℕ} (α : ℝ) (S T : Fin k → ℝ) :
    lmTest α (ivQST (-S) T) (ivQT T) = lmTest α (ivQST S T) (ivQT T) := by
  have hST : ivQST (-S) T = -ivQST S T := by simp [ivQST_def]
  rw [hST, lmTest_neg_qST]

/-! ### Appendix A.3: Adaptive Step-Size Schedules -/

/-- Adaptive outer-loop subgradient step-size schedule
$h_k \in \{10^{-4}, 10^{-3}, 10^{-2}\}$ as a function of $\min_{i=1,\dots,M_1} \gamma_i$. -/
def adaptiveOuterStep (minGamma : ℝ) : ℝ :=
  if minGamma < -2 / 100 then 1 / 100
  else if minGamma < -2 / 1000 then 1 / 1000
  else 1 / 10000

theorem adaptiveOuterStep_def (minGamma : ℝ) :
    adaptiveOuterStep minGamma =
      if minGamma < -2 / 100 then 1 / 100
      else if minGamma < -2 / 1000 then 1 / 1000
      else 1 / 10000 := by rfl

@[simp, grind =]
theorem adaptiveOuterStep_of_lt {minGamma : ℝ} (h : minGamma < -2 / 100) :
    adaptiveOuterStep minGamma = 1 / 100 := by
  simp [adaptiveOuterStep_def, h]

@[simp, grind =]
theorem adaptiveOuterStep_of_ge_of_lt {minGamma : ℝ} (h1 : -2 / 100 ≤ minGamma)
    (h2 : minGamma < -2 / 1000) :
    adaptiveOuterStep minGamma = 1 / 1000 := by
  simp [adaptiveOuterStep_def, not_lt.mpr h1, h2]

@[simp, grind =]
theorem adaptiveOuterStep_of_ge {minGamma : ℝ} (h : -2 / 1000 ≤ minGamma) :
    adaptiveOuterStep minGamma = 1 / 10000 := by
  have h1 : ¬ minGamma < -2 / 100 := by linarith
  simp [adaptiveOuterStep_def, h1, not_lt.mpr h]

/-- The adaptive outer-loop step size $h_k$ lies in $[10^{-4}, 10^{-2}]$. -/
theorem adaptiveOuterStep_mem_Icc (minGamma : ℝ) :
    adaptiveOuterStep minGamma ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100) := by
  rw [adaptiveOuterStep_def]
  split_ifs <;> constructor <;> norm_num

/-- The adaptive outer-loop step size $h_k$ is strictly positive. -/
theorem adaptiveOuterStep_pos (minGamma : ℝ) : 0 < adaptiveOuterStep minGamma := by
  have h := (adaptiveOuterStep_mem_Icc minGamma).1
  linarith

/-- Adaptive inner-loop subgradient step-size schedule
$\tilde{h}_k \in \{10^{-4}, 10^{-3}, 10^{-2}\}$ as a function of $\max_{i=1,\dots,M_0} \tau_i$. -/
def adaptiveInnerStep (maxTau : ℝ) : ℝ :=
  if 2 / 100 < maxTau then 1 / 100
  else if 2 / 1000 < maxTau then 1 / 1000
  else 1 / 10000

theorem adaptiveInnerStep_def (maxTau : ℝ) :
    adaptiveInnerStep maxTau =
      if 2 / 100 < maxTau then 1 / 100
      else if 2 / 1000 < maxTau then 1 / 1000
      else 1 / 10000 := by rfl

@[simp, grind =]
theorem adaptiveInnerStep_of_gt {maxTau : ℝ} (h : 2 / 100 < maxTau) :
    adaptiveInnerStep maxTau = 1 / 100 := by
  simp [adaptiveInnerStep_def, h]

@[simp, grind =]
theorem adaptiveInnerStep_of_le_of_gt {maxTau : ℝ} (h1 : maxTau ≤ 2 / 100)
    (h2 : 2 / 1000 < maxTau) :
    adaptiveInnerStep maxTau = 1 / 1000 := by
  simp [adaptiveInnerStep_def, not_lt.mpr h1, h2]

@[simp, grind =]
theorem adaptiveInnerStep_of_le {maxTau : ℝ} (h : maxTau ≤ 2 / 1000) :
    adaptiveInnerStep maxTau = 1 / 10000 := by
  have h1 : ¬ 2 / 100 < maxTau := by linarith
  simp [adaptiveInnerStep_def, h1, not_lt.mpr h]

/-- The adaptive inner-loop step size $\tilde{h}_k$ lies in $[10^{-4}, 10^{-2}]$. -/
theorem adaptiveInnerStep_mem_Icc (maxTau : ℝ) :
    adaptiveInnerStep maxTau ∈ Set.Icc (1 / 10000 : ℝ) (1 / 100) := by
  rw [adaptiveInnerStep_def]
  split_ifs <;> constructor <;> norm_num

/-- The adaptive inner-loop step size $\tilde{h}_k$ is strictly positive. -/
theorem adaptiveInnerStep_pos (maxTau : ℝ) : 0 < adaptiveInnerStep maxTau := by
  have h := (adaptiveInnerStep_mem_Icc maxTau).1
  linarith

end Papers.arxiv_2512_19843
