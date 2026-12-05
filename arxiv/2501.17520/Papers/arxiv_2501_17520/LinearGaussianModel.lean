module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.ConditionalSampling
public import PaperLib.Probability.Martingale.StableSubspace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Independence.CondExp

/-!
# Gaussian Linear Marginalization, Total Sobol Index, and Null Equivalence (`arXiv:2501.17520`)

Covariance quadratic form (`MeasureTheory.covMatrixQuadForm`), Schur-complement precision diagonal
identity, Gaussian and product-independence moment lemmas, Gaussian linear model marginalization,
explicit quadratic Total Sobol Index formula, Gaussian linear conditional null-hypothesis
characterization, and concrete bivariate Gaussian witnesses and counterexamples from Angel
Reyero-Lobo, Pierre Neuvial, and Bertrand Thirion, *Conditional Feature Importance revisited:
Double Robustness, Efficiency and Inference* (`aistat_sobol-CPI.tex`,
`arXiv:2501.17520`).

## Main declarations

- **Covariance quadratic form, Schur-complement precision, and Gaussian moments**:
  `covMatrixQuadForm_zero_right`, `covMatrixQuadForm_neg_right`, `covMatrixQuadForm_sub_comm`,
  `integrable_covMatrixQuadForm_sub_of_memLp`, `sum_compl_add_self`, `card_compl_singleton_eq`,
  `measurable_inner_euclideanSpace`, `measurable_inner_pair_euclideanSpace`,
  `hasLaw_dropCoord_multivariateGaussian`, `gaussianCoordCondVar_pos`,
  `inv_diag_mul_gaussianCoordCondVar`, `inv_diag_eq_inv_gaussianCoordCondVar`,
  `integral_gaussianResidual_sq`, `gaussianReal_zero_moments`,
  `integral_inner_eq_zero_of_hasLaw_multivariateGaussian`,
  `integral_inner_mul_inner_of_hasLaw_multivariateGaussian`,
  `covMatrixQuadForm_eq_integral_inner_sq`.
- **Product-measure independence and `L²` helpers**:
  `indepFun_pair_left_of_indepFun`, `unpack_hasLaw_prod`, `integral_comp_of_indepFun`,
  `memLp_two_mul_of_indepFun`, `memLp_two_inner_of_indepFun`.
- **Gaussian linear marginalization, explicit Total Sobol Index, and null characterization**:
  `linearModel_dropCoord_of_mean`, `linearModel_dropCoord`,
  `totalSobolIndex_sq_gaussianLinearModel`, `totalSobolIndex_sq_gaussianLinearModel_zero`,
  `condIndepFun_gaussianLinearModel_iff_eq_zero`.
- **Concrete bivariate Gaussian witnesses and counterexample on `Fin 2`**:
  `gaussianCoordRegSlope_bivariateGaussianCov`, `bivariateGaussian_witness_linearModel_dropCoord`,
  `bivariateGaussian_counterexample_linearModel_dropCoord_unscaled`,
  `bivariateGaussian_witness_totalSobolIndex_eq_three`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Appendix H (`\label{lemma:LMX_without_j}`, lines 1385–1397): `linearModel_dropCoord_of_mean`,
    `linearModel_dropCoord`.
  - Appendix J (`\label{ex:LOCO-LM}`, lines 1681–1689): `totalSobolIndex_sq_gaussianLinearModel`,
    `totalSobolIndex_sq_gaussianLinearModel_zero`.
  - Appendix D.5.2 (lines 1127–1138): `condIndepFun_gaussianLinearModel_iff_eq_zero`.

## Formalization Notes

In Appendix H (`\label{lemma:LMX_without_j}`, lines 1393–1396), expanding
`X^{-j} β_{-j} + (X^j - ν_{-j}(X^{-j}) + ν_{-j}(X^{-j})) β^j + ε` omits `β^j` on `ν_{-j}(X^{-j})`,
writing `β' = β_{-j} + γ_{-j}` (assuming `μ = 0`) instead of `β' = β_{-j} + β^j γ_{-j}` (plus
intercept `β^j (μ_j - μ_{-j}^⊤ γ_{-j})` when `μ ≠ 0`). Theorems `linearModel_dropCoord_of_mean` and
`linearModel_dropCoord` establish the exact marginalized model, and
`bivariateGaussian_counterexample_linearModel_dropCoord_unscaled` disproves the unscaled formula on
`bivariateGaussianMeasure` with `β = ![2, 1]`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. Covariance quadratic form, Schur precision identity, and Gaussian moments -/

section CovarianceFormMoments

/-- `covMatrixQuadForm S` vanishes at `0`. -/
theorem covMatrixQuadForm_zero_right {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) :
    covMatrixQuadForm S 0 = 0 := by simp [covMatrixQuadForm_apply]

/-- Negation invariance `covMatrixQuadForm S (-v) = covMatrixQuadForm S v`. -/
theorem covMatrixQuadForm_neg_right {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (v : κ → ℝ) :
    covMatrixQuadForm S (-v) = covMatrixQuadForm S v := by
  simp [covMatrixQuadForm_apply]

/-- Symmetry `covMatrixQuadForm S (u - w) = covMatrixQuadForm S (w - u)` in differences. -/
theorem covMatrixQuadForm_sub_comm {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) (u w : κ → ℝ) :
    covMatrixQuadForm S (u - w) = covMatrixQuadForm S (w - u) := by
  rw [← covMatrixQuadForm_neg_right S (u - w), neg_sub]

/-- Integrability of `ω ↦ covMatrixQuadForm S (β - b ω)` for coordinatewise `L²` random vectors. -/
theorem integrable_covMatrixQuadForm_sub_of_memLp {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (S : Matrix κ κ ℝ) (β : κ → ℝ) {b : Ω → κ → ℝ}
    (hb : ∀ i, MemLp (fun ω ↦ b ω i) 2 P) :
    Integrable (fun ω ↦ covMatrixQuadForm S (β - b ω)) P := by
  have hd : ∀ i, MemLp (fun ω ↦ β i - b ω i) 2 P := fun i ↦ (memLp_const (β i)).sub (hb i)
  simp_rw [covMatrixQuadForm_apply, Pi.sub_apply]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    (((hd i).integrable_mul (hd k)).const_mul (S i k)).congr
      (.of_forall fun _ ↦ by dsimp; ring)

/-- Partition of a finite sum over `ι` into the complement `{l : ι // l ≠ j}` and `j`. -/
theorem sum_compl_add_self {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (f : ι → ℝ) :
    (∑ l : {l : ι // l ≠ j}, f l.1) + f j = ∑ i : ι, f i := by
  rw [Fintype.sum_equiv (coordSplitEquiv j) f
    (Sum.elim (fun _ : Unit ↦ f j) fun l : {l : ι // l ≠ j} ↦ f l.1)
    (fun i ↦ by by_cases hi : i = j <;> simp [hi]), Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]; ring

/-- Cardinality of the complement subtype `{l : ι // l ≠ j}` in `ℕ` and `ℝ`. -/
theorem card_compl_singleton_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    Fintype.card {l : ι // l ≠ j} + 1 = Fintype.card ι ∧
      (Fintype.card {l : ι // l ≠ j} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
  have h := sum_compl_add_self j (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact ⟨by exact_mod_cast h, by linarith⟩

/-- Measurability of `x ↦ ⟪x, u⟫` on `EuclideanSpace ℝ κ`. -/
theorem measurable_inner_euclideanSpace {κ : Type*} [Fintype κ] (u : EuclideanSpace ℝ κ) :
    Measurable (fun x : EuclideanSpace ℝ κ ↦ ⟪x, u⟫) :=
  (show (fun x : EuclideanSpace ℝ κ ↦ ⟪x, u⟫) = fun x ↦ ∑ i : κ, u i * x i by
    ext x; simp [PiLp.inner_apply]) ▸
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_eval_euclideanSpace i)

/-- Joint measurability of `a ↦ ⟪f a, g a⟫` on `EuclideanSpace ℝ κ`. -/
theorem measurable_inner_pair_euclideanSpace {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ κ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ⟪f a, g a⟫) :=
  (show (fun a ↦ ⟪f a, g a⟫) = fun a ↦ ∑ i : κ, g a i * f a i by ext a; simp [PiLp.inner_apply]) ▸
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_eval_euclideanSpace i).comp hg).mul ((measurable_eval_euclideanSpace i).comp hf)

/-- Dropping coordinate `j` from `X ~ multivariateGaussian μ S` yields a multivariate Gaussian
with mean `dropCoord j μ` and principal submatrix covariance `S_{-j,-j}`. -/
theorem hasLaw_dropCoord_multivariateGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (j : ι) (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ dropCoord j (X ω))
      (multivariateGaussian (dropCoord j μ) (S.submatrix Subtype.val Subtype.val)) P :=
  (HasLaw.mk (measurable_dropCoord j).aemeasurable
    (TauCeti.Probability.map_comp_multivariateGaussian μ hS Subtype.val)).fun_comp hX

/-- Strict positivity of `gaussianCoordCondVar j S` when `S` is positive definite. -/
theorem gaussianCoordCondVar_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < gaussianCoordCondVar j S :=
  (hS.submatrix (coordSplitEquiv j).symm.injective).gaussianCondCov.diag_pos

/-- Schur-complement diagonal identity `S⁻¹ j j * gaussianCoordCondVar j S = 1` for `S.PosDef`. -/
theorem inv_diag_mul_gaussianCoordCondVar {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : S⁻¹ j j * gaussianCoordCondVar j S = 1 := by
  let SMinus : Matrix {l : ι // l ≠ j} {l : ι // l ≠ j} ℝ := S.submatrix Subtype.val Subtype.val
  have hSMinus : SMinus.PosDef := hS.submatrix Subtype.val_injective
  have hSymm : ∀ a b : ι, S a b = S b a := fun a b ↦ by simpa using hS.isHermitian.apply b a
  let w : ι → ℝ := fun i ↦ if h : i = j then 1 else -gaussianCoordRegSlope j S ⟨i, h⟩
  have hSlopeSum : ∀ i : ι, ∑ l : {l : ι // l ≠ j}, S i l.1 * gaussianCoordRegSlope j S l =
      ∑ m : {l : ι // l ≠ j}, S j m.1 * ∑ l : {l : ι // l ≠ j}, SMinus⁻¹ m l * S l.1 i := fun i ↦ by
    simp_rw [gaussianCoordRegSlope_of_posDef j hSMinus, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change S i l.1 * (S j m.1 * SMinus⁻¹ m l) = S j m.1 * (SMinus⁻¹ m l * S l.1 i)
    rw [hSymm i l.1]; ring
  have hw_compl : ∀ k : {l : ι // l ≠ j},
      ∑ l : {l : ι // l ≠ j}, S k.1 l.1 * gaussianCoordRegSlope j S l = S k.1 j := fun k ↦ by
    have heq : (∑ m : {l : ι // l ≠ j}, S j m.1 * ∑ l : {l : ι // l ≠ j},
        SMinus⁻¹ m l * S l.1 k.1) = ∑ m : {l : ι // l ≠ j}, S j m.1 * (SMinus⁻¹ * SMinus) m k := rfl
    rw [hSlopeSum k.1, heq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSMinus.det_pos.ne')]
    simp [Matrix.one_apply, hSymm j k.1]
  have hw_diag : S j j - ∑ l : {l : ι // l ≠ j}, S j l.1 * gaussianCoordRegSlope j S l =
      gaussianCoordCondVar j S := by
    rw [gaussianCoordCondVar_of_posDef j hSMinus, hSlopeSum j]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [SMinus]; simp_rw [Finset.mul_sum, mul_assoc]
  have hSw : S *ᵥ w = fun i ↦ if i = j then gaussianCoordCondVar j S else 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct]
    rw [← sum_compl_add_self j fun m ↦ S i m * w m]
    simp_rw [show w j = 1 by simp [w],
      show ∀ l : {l : ι // l ≠ j}, w l.1 = -gaussianCoordRegSlope j S l from fun l ↦ by
        simp [w, l.2], mul_one, mul_neg, Finset.sum_neg_distrib]
    by_cases hi : i = j
    · subst hi; simp only [↓reduceIte]; linarith
    · simp only [hi, ↓reduceIte]; linarith [hw_compl ⟨i, hi⟩]
  have hInv : (S⁻¹ *ᵥ (S *ᵥ w)) j = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.one_mulVec]; simp [w]
  rw [hSw] at hInv; simpa [Matrix.mulVec, dotProduct] using hInv

/-- Reciprocal formula `S⁻¹ j j = (gaussianCoordCondVar j S)⁻¹` for `S.PosDef`. -/
theorem inv_diag_eq_inv_gaussianCoordCondVar {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : S⁻¹ j j = (gaussianCoordCondVar j S)⁻¹ :=
  eq_inv_of_mul_eq_one_left (inv_diag_mul_gaussianCoordCondVar j hS)

/-- Second moment `E[(X^j - ν_{-j}(X^{-j}))^2] = gaussianCoordCondVar j S` of the Gaussian
conditional regression residual. -/
theorem integral_gaussianResidual_sq {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (j : ι) (hX : HasLaw X (multivariateGaussian μ S) P) (hS : S.PosSemidef) :
    ∫ ω, (X ω j - gaussianCoordRegMean j μ S (dropCoord j (X ω))) ^ 2 ∂P =
      gaussianCoordCondVar j S := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hrLaw := hasLaw_gaussianResidual j hX hS
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hv := variance_eq_sub (hrLaw.memLp (memLp_id_gaussianReal 2))
  rw [hrLaw.variance_eq, variance_id_gaussianReal, hInn.2.2, zero_pow two_ne_zero, sub_zero] at hv
  simpa [Pi.pow_apply] using hv.symm

/-- Mean, `L²` membership, and second moment of `ε ~ gaussianReal 0 v`. -/
theorem gaussianReal_zero_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {v : ℝ≥0} (hε : HasLaw ε (gaussianReal 0 v) P) :
    ∫ ω, ε ω ∂P = 0 ∧ MemLp ε 2 P ∧ ∫ ω, (ε ω) ^ 2 ∂P = (v : ℝ) := by
  let _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hMean : ∫ ω, ε ω ∂P = 0 := hε.integral_eq.trans integral_id_gaussianReal
  have hL2 : MemLp ε 2 P := hε.memLp (memLp_id_gaussianReal 2)
  have hv := variance_eq_sub hL2
  rw [hε.variance_eq, variance_id_gaussianReal, hMean, zero_pow two_ne_zero, sub_zero] at hv
  exact ⟨hMean, hL2, by simpa [Pi.pow_apply] using hv.symm⟩

/-- First-moment centering `E[⟪X, u⟫] = 0` for `X ~ multivariateGaussian 0 S`. -/
theorem integral_inner_eq_zero_of_hasLaw_multivariateGaussian {κ Ω : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ κ}
    {S : Matrix κ κ ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P) (u : EuclideanSpace ℝ κ) :
    ∫ ω, ⟪X ω, u⟫ ∂P = 0 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ u
  rw [show (fun ω ↦ ⟪X ω, u⟫) = L ∘ X by ext ω; simp [L, real_inner_comm],
    hX.integral_comp L.continuous.measurable.aestronglyMeasurable,
    L.integral_comp_id_comm (IsGaussian.integrable_id (μ := multivariateGaussian 0 S)),
    integral_id_multivariateGaussian, map_zero]

/-- Second-moment bilinear identity `E[⟪X, u⟫ * ⟪X, w⟫] = u ⬝ᵥ (S *ᵥ w)` for
`X ~ multivariateGaussian 0 S`. -/
theorem integral_inner_mul_inner_of_hasLaw_multivariateGaussian {κ Ω : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ κ}
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (u w : EuclideanSpace ℝ κ) :
    ∫ ω, ⟪X ω, u⟫ * ⟪X ω, w⟫ ∂P = u.ofLp ⬝ᵥ S.mulVec w.ofLp := by
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ u
  let L₂ : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ w
  have hidL2 := IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)
  have hZero : ∀ w' : EuclideanSpace ℝ κ,
      ∫ x, (innerSL ℝ w') x ∂multivariateGaussian 0 S = 0 := fun w' ↦ by
    rw [(innerSL ℝ w').integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 S)),
      integral_id_multivariateGaussian, map_zero]
  have hcov : cov[L₁, L₂; multivariateGaussian 0 S] = u.ofLp ⬝ᵥ S.mulVec w.ofLp := by
    change cov[fun x ↦ ⟪u, x⟫, fun x ↦ ⟪w, x⟫; multivariateGaussian 0 S] = _
    rw [← covarianceBilin_apply_eq_cov hidL2, covarianceBilin_multivariateGaussian hS]
  have hsub := covariance_eq_sub (L₁.comp_memLp' hidL2) (L₂.comp_memLp' hidL2)
  change cov[L₁, L₂; multivariateGaussian 0 S] =
    (∫ x, L₁ x * L₂ x ∂multivariateGaussian 0 S) -
      (∫ x, L₁ x ∂multivariateGaussian 0 S) * ∫ x, L₂ x ∂multivariateGaussian 0 S at hsub
  rw [hcov, hZero u, hZero w, mul_zero, sub_zero] at hsub
  rw [show (fun ω ↦ ⟪X ω, u⟫ * ⟪X ω, w⟫) = ((⇑L₁ * ⇑L₂) ∘ X) by
      ext ω; change ⟪X ω, u⟫ * ⟪X ω, w⟫ = ⟪u, X ω⟫ * ⟪w, X ω⟫; simp [real_inner_comm],
    hX.integral_comp (L₁.continuous.measurable.mul L₂.continuous.measurable).aestronglyMeasurable]
  exact hsub.symm

/-- For `X ~ multivariateGaussian 0 S` with `S.PosSemidef`,
`E[⟪X, v⟫^2] = covMatrixQuadForm S v`. -/
theorem covMatrixQuadForm_eq_integral_inner_sq {κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P) (v : κ → ℝ) :
    ∫ ω, ⟪X ω, WithLp.toLp 2 v⟫ ^ 2 ∂P = covMatrixQuadForm S v := by
  simp_rw [sq, integral_inner_mul_inner_of_hasLaw_multivariateGaussian hS hX]
  exact (covMatrixBilinearForm_eq_dotProduct_mulVec S v v).symm

end CovarianceFormMoments

/-! ### 2. Product-measure independence and `L²` helpers -/

section ProductIndependenceHelpers

/-- Reassociating independence: if `u ⟂ w` and `(u, w) ⟂ v`, then `(u, v) ⟂ w`. -/
theorem indepFun_pair_left_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → α} {v : Ω → β} {w : Ω → γ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (huw : IndepFun u w P) (huwv : IndepFun (fun ω ↦ (u ω, w ω)) v P) :
    IndepFun (fun ω ↦ (u ω, v ω)) w P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hu.prodMk hv).aemeasurable hw.aemeasurable]
  have h1 : P.map (fun ω ↦ ((u ω, v ω), w ω)) =
      (P.map (fun ω ↦ ((u ω, w ω), v ω))).map (fun p ↦ ((p.1.1, p.2), p.1.2)) := by
    rw [Measure.map_map (by fun_prop) ((hu.prodMk hw).prodMk hv)]; rfl
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hw.aemeasurable).mp huw
  have h3 : P.map (fun ω ↦ ((u ω, w ω), v ω)) = ((P.map u).prod (P.map w)).prod (P.map v) :=
    h2 ▸ (indepFun_iff_map_prod_eq_prod_map_map (hu.prodMk hw).aemeasurable hv.aemeasurable).mp huwv
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp
    (huwv.comp measurable_fst measurable_id)
  rw [h1, h3, h4]; refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let φ : (α × γ) × β → (α × β) × γ := fun p ↦ ((p.1.1, p.2), p.1.2)
  have hφ : Measurable φ := by fun_prop
  rw [Measure.map_apply hφ (hs.prod ht),
    Measure.prod_apply ((hs.prod ht).preimage hφ), Measure.prod_apply hs]
  have hind : ∀ x : α × γ, (P.map v) (Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
      (P.map v) (Prod.mk x.1 ⁻¹' s) * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) x.2 := fun x ↦ by
    by_cases hx : x.2 ∈ t
    · simp only [Set.indicator_of_mem hx, mul_one]; congr 1; ext b; simp [φ, hx]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
      rw [show Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ by ext b; simp [φ, hx], measure_empty]
  rw [lintegral_congr hind, lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr ht).aemeasurable, lintegral_indicator ht,
    lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- Unpacking `HasLaw (u, w) (μ.prod ν) P` into marginal laws and `IndepFun u w P`. -/
theorem unpack_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : Ω → α} {w : Ω → β} (hu : Measurable u) (hw : Measurable w)
    (h : HasLaw (fun ω ↦ (u ω, w ω)) (μ.prod ν) P) :
    HasLaw u μ P ∧ HasLaw w ν P ∧ IndepFun u w P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have huLaw : HasLaw u μ P := ⟨hu.aemeasurable, by
    rw [show u = Prod.fst ∘ fun ω ↦ (u ω, w ω) from rfl,
      ← Measure.map_map measurable_fst (hu.prodMk hw), h.map_eq]; exact Measure.fst_prod⟩
  have hwLaw : HasLaw w ν P := ⟨hw.aemeasurable, by
    rw [show w = Prod.snd ∘ fun ω ↦ (u ω, w ω) from rfl,
      ← Measure.map_map measurable_snd (hu.prodMk hw), h.map_eq]; exact Measure.snd_prod⟩
  exact ⟨huLaw, hwLaw, (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hw.aemeasurable).mpr
    (by rw [h.map_eq, huLaw.map_eq, hwLaw.map_eq])⟩

/-- Iterated expectation `∫ ω, f (u ω, v ω) ∂P = ∫ ω₁, (∫ ω₂, f (u ω₁, v ω₂) ∂P) ∂P` for
independent random variables `u` and `v`. -/
theorem integral_comp_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → α} {v : Ω → β} {f : α × β → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huv : IndepFun u v P) (hf : Measurable f) (hfInt : Integrable (fun ω ↦ f (u ω, v ω)) P) :
    ∫ ω, f (u ω, v ω) ∂P = ∫ ω₁, (∫ ω₂, f (u ω₁, v ω₂) ∂P) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp huv
  have hfProd : Integrable f ((P.map u).prod (P.map v)) :=
    hmap ▸ (integrable_map_measure hf.aestronglyMeasurable (hu.prodMk hv).aemeasurable).mpr hfInt
  calc ∫ ω, f (u ω, v ω) ∂P
      = ∫ z, f z ∂((P.map u).prod (P.map v)) := by
        rw [← hmap, integral_map (hu.prodMk hv).aemeasurable hf.aestronglyMeasurable]
    _ = ∫ x, (∫ y, f (x, y) ∂(P.map v)) ∂(P.map u) := integral_prod f hfProd
    _ = ∫ ω₁, (∫ y, f (u ω₁, y) ∂(P.map v)) ∂P := integral_map hu.aemeasurable
        hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    _ = ∫ ω₁, (∫ ω₂, f (u ω₁, v ω₂) ∂P) ∂P := integral_congr_ae (.of_forall fun _ ↦
        integral_map hv.aemeasurable
          (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

/-- Product `u * v` of independent `L²` real random variables belongs to `L²`. -/
theorem memLp_two_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (huv : IndepFun u v P) (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ u ω * v ω) 2 P :=
  (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)).mpr <|
    ((huv.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
      hu.integrable_sq hv.integrable_sq).congr (.of_forall fun _ ↦ by dsimp; ring)

/-- Euclidean inner product `⟪X ω, b ω⟫` of independent `L²` random vectors belongs to `L²`. -/
theorem memLp_two_inner_of_indepFun {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    {P : Measure Ω} {b X : Ω → EuclideanSpace ℝ κ}
    (hbX : IndepFun b X P) (hbL2 : ∀ l, MemLp (fun ω ↦ b ω l) 2 P)
    (hXL2 : MemLp X 2 P) : MemLp (fun ω ↦ ⟪X ω, b ω⟫) 2 P := by
  rw [show (fun ω ↦ ⟪X ω, b ω⟫) = fun ω ↦ ∑ l : κ, b ω l * X ω l by ext ω; simp [PiLp.inner_apply]]
  classical
  refine memLp_finsetSum Finset.univ fun l _ ↦ memLp_two_mul_of_indepFun
    (hbX.comp (measurable_eval_euclideanSpace l) (measurable_eval_euclideanSpace l)) (hbL2 l) ?_
  simpa [PiLp.inner_apply, PiLp.single_apply] using
    hXL2.inner_const (𝕜 := ℝ) (EuclideanSpace.single l (1 : ℝ))

end ProductIndependenceHelpers

/-! ### 3. Gaussian linear marginalization, Total Sobol Index, and null equivalence -/

section GaussianLinearModel

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma inner_eq_regMean_add_residual (j : ι) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (β : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ⟪x, β⟫ = (gaussianCoordRegMean j μ S (dropCoord j x) * β j +
        ∑ l : {l : ι // l ≠ j}, dropCoord j x l * β l.1) +
      β j * (x j - gaussianCoordRegMean j μ S (dropCoord j x)) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, dropCoord_apply]
  rw [← sum_compl_add_self j fun i ↦ β i * x i]; simp only [mul_comm (β _)]; ring

/-- General-mean Gaussian linear marginalization: for `X ~ multivariateGaussian μ S` and
`Y = ⟪X, β⟫ + ε` with `ε ~ gaussianReal 0 v` independent of `X`, writing
`β' l = β l.1 + β j * gaussianCoordRegSlope j S l`, the marginalized residual
`ε' = Y - (c + ⟪dropCoord j X, β'⟫)` is independent of `dropCoord j X` and distributed as
`gaussianReal 0 (v + (β j)^2 * gaussianCoordCondVar j S)`. -/
theorem linearModel_dropCoord_of_mean {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (hXMeas : Measurable X) (j : ι)
    (β : EuclideanSpace ℝ ι) {ε : Ω → ℝ} {v : ℝ≥0} (hε : HasLaw ε (gaussianReal 0 v) P)
    (hεMeas : Measurable ε) (hIndep : IndepFun X ε P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    let c : ℝ := β j * (μ j - (dropCoord j μ).ofLp ⬝ᵥ gaussianCoordRegSlope j S)
    let ε' : Ω → ℝ := fun ω ↦ (⟪X ω, β⟫ + ε ω) - (c + ⟪dropCoord j (X ω), β'⟫)
    IndepFun ε' (fun ω ↦ dropCoord j (X ω)) P ∧ HasLaw ε' (gaussianReal 0
      (v + ⟨(β j) ^ 2 * gaussianCoordCondVar j S,
        mul_nonneg (sq_nonneg _) (gaussianCoordCondVar_nonneg j hS)⟩)) P := by
  intro β' c ε'; let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let r : Ω → ℝ := fun ω ↦ X ω j - gaussianCoordRegMean j μ S (Z ω)
  have hZ : Measurable Z := (measurable_dropCoord j).comp hXMeas
  have hr : Measurable r := ((measurable_eval_euclideanSpace j).comp hXMeas).sub
    ((measurable_gaussianCoordRegMean j μ S).comp hZ)
  have hε'_eq : ε' = fun ω ↦ β j * r ω + ε ω := by
    ext ω; dsimp [ε', r, Z, β', c]
    rw [inner_eq_regMean_add_residual j μ S β (X ω), gaussianCoordRegMean_eq_add_dotProduct,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, dropCoord_apply,
      dotProduct, Pi.sub_apply]
    have hsum : (∑ l : {l : ι // l ≠ j},
            ((X ω).ofLp l.1 - μ.ofLp l.1) * gaussianCoordRegSlope j S l) * β.ofLp j +
          ∑ l : {l : ι // l ≠ j}, (X ω).ofLp l.1 * β.ofLp l.1 +
          ∑ l : {l : ι // l ≠ j}, β.ofLp j * (μ.ofLp l.1 * gaussianCoordRegSlope j S l) =
        ∑ l : {l : ι // l ≠ j},
          (β.ofLp l.1 + β.ofLp j * gaussianCoordRegSlope j S l) * (X ω).ofLp l.1 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [mul_sub, Finset.mul_sum]; linarith
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hrZε : IndepFun (fun ω ↦ (r ω, Z ω)) ε P :=
    hIndep.comp (((measurable_eval_euclideanSpace j).sub
      ((measurable_gaussianCoordRegMean j μ S).comp (measurable_dropCoord j))).prodMk
      (measurable_dropCoord j)) measurable_id
  rw [hε'_eq]
  refine ⟨(indepFun_pair_left_of_indepFun hr hεMeas hZ hInn.2.1 hrZε).comp
    ((measurable_const.mul measurable_fst).add measurable_snd) measurable_id, ?_⟩
  have hrε : IndepFun (fun ω ↦ β j * r ω) ε P :=
    (hrZε.comp measurable_fst measurable_id).comp (measurable_const.mul measurable_id) measurable_id
  refine ⟨((measurable_const.mul hr).add hεMeas).aemeasurable, ?_⟩
  rw [show (fun ω ↦ β j * r ω + ε ω) = (fun ω ↦ β j * r ω) + ε from rfl,
    gaussianReal_add_gaussianReal_of_indepFun hrε
      (gaussianReal_const_mul (hasLaw_gaussianResidual j hX hS) (β j)) hε]
  congr 1; · simp
  apply NNReal.coe_injective
  change (β j) ^ 2 * gaussianCoordCondVar j S + (v : ℝ) =
    (v : ℝ) + (β j) ^ 2 * gaussianCoordCondVar j S; ring

/-- Centered Gaussian linear marginalization: for `X ~ multivariateGaussian 0 S` and
`Y = ⟪X, β⟫ + ε` with `ε ~ gaussianReal 0 v` independent of `X`, the residual
`ε' = Y - ⟪dropCoord j X, β'⟫` is independent of `dropCoord j X` and distributed as
`gaussianReal 0 (v + (β j)^2 * gaussianCoordCondVar j S)`. -/
theorem linearModel_dropCoord {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P) (hXMeas : Measurable X)
    (j : ι) (β : EuclideanSpace ℝ ι) {ε : Ω → ℝ} {v : ℝ≥0} (hε : HasLaw ε (gaussianReal 0 v) P)
    (hεMeas : Measurable ε) (hIndep : IndepFun X ε P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    let ε' : Ω → ℝ := fun ω ↦ (⟪X ω, β⟫ + ε ω) - ⟪dropCoord j (X ω), β'⟫
    IndepFun ε' (fun ω ↦ dropCoord j (X ω)) P ∧ HasLaw ε' (gaussianReal 0
      (v + ⟨(β j) ^ 2 * gaussianCoordCondVar j S,
        mul_nonneg (sq_nonneg _) (gaussianCoordCondVar_nonneg j hS)⟩)) P := by
  simpa using linearModel_dropCoord_of_mean hS hX hXMeas j β hε hεMeas hIndep

/-- Explicit quadratic-loss Total Sobol Index `(β j)^2 * gaussianCoordCondVar j S` for a linear
model with Gaussian covariates `X ~ multivariateGaussian μ S`. -/
theorem totalSobolIndex_sq_gaussianLinearModel {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (hXMeas : Measurable X) (j : ι)
    (β : EuclideanSpace ℝ ι) {ε : Ω → ℝ} (hεMeas : Measurable ε) (hIndep : IndepFun ε X P)
    (hεMean : ∫ ω, ε ω ∂P = 0) (hεL2 : MemLp ε 2 P) :
    let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω
    let m : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ :=
      fun xMinus ↦ gaussianCoordRegMean j μ S xMinus * β j +
        ∑ l : {l : ι // l ≠ j}, xMinus l * β l.1
    ((fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance]) ∧
      ((fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
        P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) ∧
      totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus =
        (β j) ^ 2 * gaussianCoordCondVar j S := by
  intro Y m mMinus; let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let r : Ω → ℝ := fun ω ↦ X ω j - gaussianCoordRegMean j μ S (Z ω)
  have hmMeas : Measurable m := by fun_prop
  have hmMinusMeas : Measurable mMinus :=
    ((measurable_gaussianCoordRegMean j μ S).mul measurable_const).add
      (Finset.measurable_sum _ fun l _ ↦ (measurable_eval_euclideanSpace l).mul measurable_const)
  have hZMeas : Measurable Z := (measurable_dropCoord j).comp hXMeas
  have hNoise : HasAdditiveNoise P X Y m :=
    ⟨hmMeas, hIndep.congr (.of_forall fun ω ↦ by simp [Y, m]) .rfl, by simp [Y, m, hεMean]⟩
  have hmXL2 : MemLp (fun ω ↦ m (X ω)) 2 P :=
    (hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S))).inner_const β
  have hmXInt : Integrable (fun ω ↦ m (X ω)) P := hmXL2.integrable one_le_two
  have hYL2 : MemLp Y 2 P := hmXL2.add hεL2
  have hmEq := (hNoise.condExp_eq hXMeas ((hmMeas.comp hXMeas).add hεMeas)
    (hYL2.integrable one_le_two) hmXInt).symm
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hm_decomp : (fun ω ↦ m (X ω)) = fun ω ↦ mMinus (Z ω) + β j * r ω :=
    funext fun ω ↦ inner_eq_regMean_add_residual j μ S β (X ω)
  have hrβ_meas : Measurable (fun ω ↦ β j * r ω) := measurable_const.mul
    (((measurable_eval_euclideanSpace j).comp hXMeas).sub
      ((measurable_gaussianCoordRegMean j μ S).comp hZMeas))
  have hrβ_ce : P[fun ω ↦ β j * r ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    refine (condExp_indep_eq hrβ_meas.comap_le hZMeas.comap_le
      (comap_measurable (fun ω ↦ β j * r ω)).stronglyMeasurable
      (hInn.2.1.comp (measurable_const.mul measurable_id) measurable_id)).trans ?_
    filter_upwards with _; change ∫ a, β j * r a ∂P = 0; rw [integral_const_mul, hInn.2.2, mul_zero]
  have hrβ_int : Integrable (fun ω ↦ β j * r ω) P :=
    (((hasLaw_gaussianResidual j hX hS).memLp (memLp_id_gaussianReal 2)).const_mul
      (β j)).integrable one_le_two
  have hmMinusInt : Integrable (fun ω ↦ mMinus (Z ω)) P :=
    (show (fun ω ↦ mMinus (Z ω)) = fun ω ↦ m (X ω) - β j * r ω by
      ext ω; linarith [congrFun hm_decomp ω]) ▸ hmXInt.sub hrβ_int
  have hmMinusEq : (fun ω ↦ mMinus (Z ω)) =ᵐ[P] P[Y | MeasurableSpace.comap Z inferInstance] := by
    have hm_le : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap X inferInstance := by
      change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
    have hmMinus_ce := condExp_of_stronglyMeasurable hZMeas.comap_le
      (hmMinusMeas.stronglyMeasurable.comp_measurable (comap_measurable Z)) hmMinusInt
    have hm_ce_add : P[fun ω ↦ m (X ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
        P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] +
          P[fun ω ↦ β j * r ω | MeasurableSpace.comap Z inferInstance] := by
      rw [show (fun ω ↦ m (X ω)) = (fun ω ↦ mMinus (Z ω)) + fun ω ↦ β j * r ω from hm_decomp]
      exact condExp_add hmMinusInt hrβ_int _
    refine (((condExp_condExp_of_le hm_le hXMeas.comap_le).symm.trans
      (condExp_congr_ae hmEq.symm)).trans (hm_ce_add.trans ?_)).symm
    filter_upwards [hrβ_ce] with ω hω
    have hmω : P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] ω = mMinus (Z ω) :=
      congrFun hmMinus_ce ω
    simp [hmω, hω]
  refine ⟨hmEq, hmMinusEq, ?_⟩
  rw [totalSobolIndex_sq_eq_integral_sq hXMeas hmMeas hmMinusMeas hYL2 hmEq hmMinusEq,
    show (fun ω ↦ (m (X ω) - mMinus (Z ω)) ^ 2) = fun ω ↦ (β j) ^ 2 * (r ω) ^ 2 by
      ext ω; have hω := congrFun hm_decomp ω; dsimp at hω ⊢; rw [hω]; ring,
    integral_const_mul, integral_gaussianResidual_sq j hX hS]

/-- Centered specialization of `totalSobolIndex_sq_gaussianLinearModel` expressing the reduced
predictor directly as `xMinus ↦ ⟪xMinus, β'⟫`. -/
theorem totalSobolIndex_sq_gaussianLinearModel_zero {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hXMeas : Measurable X) (j : ι)
    (β : EuclideanSpace ℝ ι) {ε : Ω → ℝ} (hεMeas : Measurable ε) (hIndep : IndepFun ε X P)
    (hεMean : ∫ ω, ε ω ∂P = 0) (hεL2 : MemLp ε 2 P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    totalSobolIndex P X (fun ω ↦ ⟪X ω, β⟫ + ε ω) j (fun a b ↦ (a - b) ^ 2)
      (fun x ↦ ⟪x, β⟫) (fun xMinus ↦ ⟪xMinus, β'⟫) =
        (β j) ^ 2 * gaussianCoordCondVar j S := by
  intro β'
  have hmMinusEq : (fun xMinus : EuclideanSpace ℝ {l : ι // l ≠ j} ↦ ⟪xMinus, β'⟫) =
      fun xMinus ↦ gaussianCoordRegMean j 0 S xMinus * β j +
        ∑ l : {l : ι // l ≠ j}, xMinus l * β l.1 := by
    ext xMinus; rw [PiLp.inner_apply, gaussianCoordRegMean_zero_eq_dotProduct]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct, β']
    change ∑ l : {l : ι // l ≠ j}, (β.ofLp l.1 + β.ofLp j * gaussianCoordRegSlope j S l) *
        xMinus.ofLp l =
      (∑ l : {l : ι // l ≠ j}, xMinus.ofLp l * gaussianCoordRegSlope j S l) * β.ofLp j +
        ∑ l : {l : ι // l ≠ j}, xMinus.ofLp l * β.ofLp l.1
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmMinusEq]
  exact (totalSobolIndex_sq_gaussianLinearModel hS hX hXMeas j β hεMeas hIndep hεMean hεL2).2.2

/-- In a Gaussian linear model `Y = ⟪X, β⟫ + ε` with `X ~ multivariateGaussian μ S`, centered
integrable noise `ε` independent of `X`, and `0 < gaussianCoordCondVar j S`, conditional
independence `X^j ⟂ Y | X^{-j}` holds if and only if `β j = 0`. -/
theorem condIndepFun_gaussianLinearModel_iff_eq_zero [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (j : ι) (hS : S.PosSemidef) (hCondPos : 0 < gaussianCoordCondVar j S)
    (hX : HasLaw X (multivariateGaussian μ S) P) (hXMeas : Measurable X)
    (β : EuclideanSpace ℝ ι) {ε : Ω → ℝ} (hεMeas : Measurable ε)
    (hIndep : IndepFun ε X P) (hεMean : ∫ ω, ε ω ∂P = 0) (hεInt : Integrable ε P) :
    ((fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
        (measurable_dropCoord j).comp hXMeas; P] (fun ω ↦ ⟪X ω, β⟫ + ε ω)) ↔ β j = 0 := by
  let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω; let m : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, β⟫
  have hmMeas : Measurable m := by fun_prop
  have hmXInt : Integrable (fun ω ↦ m (X ω)) P :=
    ((hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S))).inner_const
      β).integrable one_le_two
  have hNoise : HasAdditiveNoise P X Y m :=
    ⟨hmMeas, hIndep.congr (.of_forall fun ω ↦ by simp [Y, m]) .rfl, by simp [Y, m, hεMean]⟩
  rw [condIndepFun_iff_exists_measurable_dropCoord hNoise hXMeas ((hmMeas.comp hXMeas).add hεMeas)
    (hmXInt.add hεInt) hmXInt]
  constructor
  · rintro ⟨f, hfMeas, hfae⟩
    let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
    let r : Ω → ℝ := fun ω ↦ X ω j - gaussianCoordRegMean j μ S (Z ω)
    let g : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ := fun xMinus ↦
      f xMinus - (gaussianCoordRegMean j μ S xMinus * β j +
        ∑ l : {l : ι // l ≠ j}, xMinus l * β l.1)
    have hgMeas : Measurable g := hfMeas.sub
      (((measurable_gaussianCoordRegMean j μ S).mul measurable_const).add
        (Finset.measurable_sum _ fun l _ ↦ (measurable_eval_euclideanSpace l).mul measurable_const))
    have hU_ae : (fun ω ↦ β j * r ω) =ᵐ[P] fun ω ↦ g (Z ω) := by
      filter_upwards [hfae] with ω hω
      have hs := inner_eq_regMean_add_residual j μ S β (X ω)
      dsimp [m, Z, r, g] at hω hs ⊢; linarith
    have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
    have hIndSelf : IndepFun (fun ω ↦ β j * r ω) (fun ω ↦ β j * r ω) P :=
      (hInn.2.1.comp (measurable_const.mul measurable_id) hgMeas).congr .rfl hU_ae.symm
    have hrLaw := hasLaw_gaussianResidual j hX hS
    have hUL2 : MemLp (fun ω ↦ β j * r ω) 2 P :=
      (hrLaw.memLp (memLp_id_gaussianReal 2)).const_mul (β j)
    have hcov0 := hIndSelf.covariance_eq_zero hUL2 hUL2
    rw [covariance_self hUL2.aemeasurable, (gaussianReal_const_mul hrLaw (β j)).variance_eq,
      variance_id_gaussianReal] at hcov0
    change (((NNReal.mk ((β j) ^ 2) (sq_nonneg _) *
        NNReal.mk (gaussianCoordCondVar j S) (gaussianCoordCondVar_nonneg j hS) : ℝ≥0) : ℝ)) =
      0 at hcov0
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk] at hcov0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hcov0).resolve_right (ne_of_gt hCondPos))
  · intro hβj
    refine ⟨fun xMinus ↦ ∑ l : {l : ι // l ≠ j}, β l.1 * xMinus l,
      Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (measurable_eval_euclideanSpace l),
      .of_forall fun ω ↦ ?_⟩
    dsimp [m]; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [← sum_compl_add_self j fun i ↦ β i * X ω i, hβj, zero_mul, add_zero]

end GaussianLinearModel

/-! ### 4. Concrete bivariate Gaussian witnesses and counterexample on `Fin 2` -/

section BivariateWitness

/-- Regression slope of coordinate `0` on coordinate `1` under `bivariateGaussianCov` is `1 / 2`. -/
theorem gaussianCoordRegSlope_bivariateGaussianCov :
    gaussianCoordRegSlope 0 bivariateGaussianCov ⟨1, by decide⟩ = 1 / 2 := by
  rw [gaussianCoordRegSlope_of_posDef 0
    (bivariateGaussianCov_posDef.submatrix Subtype.val_injective)]
  let M : Matrix {l : Fin 2 // l ≠ 0} {l : Fin 2 // l ≠ 0} ℝ :=
    bivariateGaussianCov.submatrix Subtype.val Subtype.val
  have hM : M = 1 := by
    ext a b
    have ha : a = ⟨1, by decide⟩ := by fin_cases a; rfl
    have hb : b = ⟨1, by decide⟩ := by fin_cases b; rfl
    subst ha hb; simp [M]
  rw [show (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} by
    ext a; fin_cases a; simp]
  change ∑ k ∈ ({⟨1, by decide⟩} : Finset {l : Fin 2 // l ≠ 0}),
      bivariateGaussianCov 0 k.1 * M⁻¹ k ⟨1, by decide⟩ = 1 / 2
  rw [Finset.sum_singleton, hM, inv_one]; simp

/-- Concrete witness: marginalizing coordinate `0` in `Y = ⟪X, ![2, 1]⟫ + ε` over
`bivariateGaussianMeasure` yields an independent residual distributed as `gaussianReal 0 4`. -/
theorem bivariateGaussian_witness_linearModel_dropCoord :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let β' : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β 0 * gaussianCoordRegSlope 0 bivariateGaussianCov l
    let ε' : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun p ↦ (⟪p.1, β⟫ + p.2) - ⟪dropCoord 0 p.1, β'⟫
    IndepFun ε' (fun p ↦ dropCoord 0 p.1) bivariateGaussianMeasure ∧
      HasLaw ε' (gaussianReal 0 4) bivariateGaussianMeasure := by
  intro β β' ε'
  have h := linearModel_dropCoord bivariateGaussianCov_posDef.posSemidef
    hasLaw_fst_bivariateGaussianMeasure measurable_fst 0 β
    hasLaw_snd_bivariateGaussianMeasure measurable_snd indepFun_fst_snd_bivariateGaussianMeasure
  have hvar4 : (1 : ℝ≥0) + ⟨(β 0) ^ 2 * gaussianCoordCondVar 0 bivariateGaussianCov,
      mul_nonneg (sq_nonneg _)
        (gaussianCoordCondVar_nonneg 0 bivariateGaussianCov_posDef.posSemidef)⟩ = 4 := by
    apply NNReal.coe_injective
    change ((1 : ℝ≥0) : ℝ) + (2 : ℝ) ^ 2 * gaussianCoordCondVar 0 bivariateGaussianCov = 4
    rw [gaussianCoordCondVar_bivariateGaussianCov]; norm_num
  simpa only [hvar4] using h

/-- Concrete counterexample on `bivariateGaussianMeasure` with `β = ![2, 1]`: omitting `β 0` in the
marginalized slope (`βUnscaled l = β l.1 + gaussianCoordRegSlope 0 S l`) yields a residual that is
neither independent of `dropCoord 0 X` nor distributed as `gaussianReal 0 4`. -/
theorem bivariateGaussian_counterexample_linearModel_dropCoord_unscaled :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let βUnscaled : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} :=
      WithLp.toLp 2 fun l ↦ β l.1 + gaussianCoordRegSlope 0 bivariateGaussianCov l
    let εUnscaled : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun p ↦ (⟪p.1, β⟫ + p.2) - ⟪dropCoord 0 p.1, βUnscaled⟫
    ¬ IndepFun εUnscaled (fun p ↦ dropCoord 0 p.1) bivariateGaussianMeasure ∧
      ¬ HasLaw εUnscaled (gaussianReal 0 4) bivariateGaussianMeasure := by
  intro β βUnscaled εUnscaled
  let _ : IsProbabilityMeasure bivariateGaussianMeasure :=
    hasLaw_fst_bivariateGaussianMeasure.isProbabilityMeasure
  let β' : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} :=
    WithLp.toLp 2 fun l ↦ β l.1 + β 0 * gaussianCoordRegSlope 0 bivariateGaussianCov l
  let ε' : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ (⟪p.1, β⟫ + p.2) - ⟪dropCoord 0 p.1, β'⟫
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let Z1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪p.1, e1⟫
  have hTrue := bivariateGaussian_witness_linearModel_dropCoord
  have huniv : (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} := by
    ext a; fin_cases a; simp
  have hZ1_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, Z1 p = p.1 1 := fun p ↦ by
    simp [Z1, e1, PiLp.inner_apply, Fin.sum_univ_two]
  have hDecomp : ∀ p, εUnscaled p = ε' p + (1 / 2 : ℝ) * Z1 p := fun p ↦ by
    rw [hZ1_eq]; dsimp [εUnscaled, ε', βUnscaled, β', β]
    rw [PiLp.inner_apply (x := dropCoord 0 p.1), PiLp.inner_apply (x := dropCoord 0 p.1)]
    simp only [huniv, Finset.sum_singleton, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, dropCoord_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (⟪p.1, β⟫ + p.2) -
        ((1 + gaussianCoordRegSlope 0 bivariateGaussianCov ⟨1, by decide⟩) * (p.1).ofLp 1) =
      ((⟪p.1, β⟫ + p.2) -
        ((1 + 2 * gaussianCoordRegSlope 0 bivariateGaussianCov ⟨1, by decide⟩) * (p.1).ofLp 1)) +
      (1 / 2 : ℝ) * (p.1).ofLp 1
    rw [gaussianCoordRegSlope_bivariateGaussianCov]; ring
  obtain ⟨hε'Mean, hε'L2, hε'Sq4⟩ := gaussianReal_zero_moments hTrue.2
  have hZ1L2 : MemLp Z1 2 bivariateGaussianMeasure :=
    (hasLaw_fst_bivariateGaussianMeasure.memLp
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 bivariateGaussianCov))).inner_const e1
  have hUnscaledL2 : MemLp εUnscaled 2 bivariateGaussianMeasure :=
    (hε'L2.add (hZ1L2.const_mul (1 / 2))).ae_eq (.of_forall fun p ↦ (hDecomp p).symm)
  have hZ1Mean : ∫ p, Z1 p ∂bivariateGaussianMeasure = 0 :=
    integral_inner_eq_zero_of_hasLaw_multivariateGaussian hasLaw_fst_bivariateGaussianMeasure e1
  have hZ1Sq : ∫ p, (Z1 p) ^ 2 ∂bivariateGaussianMeasure = 1 := by
    rw [covMatrixQuadForm_eq_integral_inner_sq bivariateGaussianCov_posDef.posSemidef
      hasLaw_fst_bivariateGaussianMeasure ![0, 1], covMatrixQuadForm_apply]
    simp [Fin.sum_univ_two]
  have hIndepε'Z1 : IndepFun ε' Z1 bivariateGaussianMeasure :=
    (hTrue.1.comp measurable_id (measurable_eval_euclideanSpace
      (⟨1, by decide⟩ : {l : Fin 2 // l ≠ 0}))).congr .rfl (.of_forall fun p ↦ by simp [hZ1_eq])
  have hCrossZero : ∫ p, ε' p * Z1 p ∂bivariateGaussianMeasure = 0 := by
    rw [hIndepε'Z1.integral_fun_mul_eq_mul_integral hε'L2.aestronglyMeasurable
      hZ1L2.aestronglyMeasurable, hε'Mean, zero_mul]
  have hIntCross : Integrable (fun p ↦ ε' p * Z1 p) bivariateGaussianMeasure :=
    (hε'L2.integrable_mul hZ1L2).congr (.of_forall fun _ ↦ rfl)
  have hProdHalf : ∫ p, εUnscaled p * Z1 p ∂bivariateGaussianMeasure = 1 / 2 := by
    rw [show (fun p ↦ εUnscaled p * Z1 p) = fun p ↦ ε' p * Z1 p + (1 / 2 : ℝ) * (Z1 p) ^ 2 by
      ext p; rw [hDecomp p]; ring,
      integral_add hIntCross (hZ1L2.integrable_sq.const_mul (1 / 2)),
      hCrossZero, integral_const_mul, hZ1Sq]; norm_num
  refine ⟨fun hInd ↦ ?_, fun hLaw ↦ ?_⟩
  · have hIndZ1 : IndepFun εUnscaled Z1 bivariateGaussianMeasure :=
      (hInd.comp measurable_id (measurable_eval_euclideanSpace
        (⟨1, by decide⟩ : {l : Fin 2 // l ≠ 0}))).congr .rfl (.of_forall fun p ↦ by simp [hZ1_eq])
    have hZero : ∫ p, εUnscaled p * Z1 p ∂bivariateGaussianMeasure = 0 := by
      rw [hIndZ1.integral_fun_mul_eq_mul_integral hUnscaledL2.aestronglyMeasurable
        hZ1L2.aestronglyMeasurable, hZ1Mean, mul_zero]
    linarith
  · have hUnscaledSq4 := (gaussianReal_zero_moments hLaw).2.2
    have hIntSum : Integrable (fun p ↦ (ε' p) ^ 2 + ε' p * Z1 p) bivariateGaussianMeasure :=
      (hε'L2.integrable_sq.add hIntCross).congr (.of_forall fun _ ↦ rfl)
    rw [show (fun p ↦ (εUnscaled p) ^ 2) =
          fun p ↦ ((ε' p) ^ 2 + ε' p * Z1 p) + (1 / 4 : ℝ) * (Z1 p) ^ 2 by
        ext p; rw [hDecomp p]; ring,
      integral_add hIntSum (hZ1L2.integrable_sq.const_mul (1 / 4)),
      integral_add hε'L2.integrable_sq hIntCross, integral_const_mul,
      show ∫ p, (ε' p) ^ 2 ∂bivariateGaussianMeasure = 4 from hε'Sq4, hCrossZero, hZ1Sq]
      at hUnscaledSq4
    norm_num at hUnscaledSq4

/-- Concrete witness: for `X ~ N(0, bivariateGaussianCov)` and `Y = ⟪X, ![2, 1]⟫ + ε`, the
quadratic Total Sobol Index of coordinate `0` equals `3`. -/
theorem bivariateGaussian_witness_totalSobolIndex_eq_three :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let Y : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ ⟪p.1, β⟫ + p.2
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun xMinus ↦ gaussianCoordRegMean 0 0 bivariateGaussianCov xMinus * β 0 +
        ∑ l : {l : Fin 2 // l ≠ 0}, xMinus l * β l.1
    totalSobolIndex bivariateGaussianMeasure Prod.fst Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 3 := by
  intro β Y m mMinus
  obtain ⟨hεMean, hεL2, _⟩ := gaussianReal_zero_moments hasLaw_snd_bivariateGaussianMeasure
  rw [(totalSobolIndex_sq_gaussianLinearModel bivariateGaussianCov_posDef.posSemidef
    hasLaw_fst_bivariateGaussianMeasure measurable_fst 0 β measurable_snd
    indepFun_fst_snd_bivariateGaussianMeasure.symm hεMean hεL2).2.2,
    show β 0 = 2 from rfl, gaussianCoordCondVar_bivariateGaussianCov]; norm_num

end BivariateWitness

end Papers.arxiv_2501_17520

end
