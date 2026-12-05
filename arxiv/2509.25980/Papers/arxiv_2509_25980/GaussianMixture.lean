module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.SingleGaussianBohm
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gaussian Mixture Bohm Potential Decomposition

Formalization under standard Lean axioms of the Gaussian mixture density regularity, posterior
responsibility weights, mixture score, log-Laplacian, and Bohm potential coupling decomposition on
`EuclideanSpace ℝ (Fin d)` stated directly on the canonical TauCeti carriers
`TauCeti.Probability.multivariateGaussianMixturePDFReal` and
`TauCeti.Probability.multivariateGaussianMixtureMeasure`:

1. **Mixture Density Positivity, Smoothness, Normalization, and Posterior Responsibilities**:
   `exists_pos_weight`, `multivariateGaussianMixturePDFReal_pos_of_posDef`,
   `multivariateGaussianMixturePDFReal_pos_of_pos_weight`,
   `contDiff_multivariateGaussianMixturePDFReal`,
   `contDiff_multivariateGaussianMixturePDFReal_of_pos_weight`,
   `differentiable_multivariateGaussianMixturePDFReal`,
   `differentiable_multivariateGaussianMixturePDFReal_of_pos_weight`,
   `differentiableAt_multivariateGaussianMixturePDFReal`,
   `differentiableAt_multivariateGaussianMixturePDFReal_of_pos_weight`,
   `integrable_multivariateGaussianMixturePDFReal`,
   `integrable_multivariateGaussianMixturePDFReal_of_pos_weight`,
   `integral_multivariateGaussianMixturePDFReal_eq_one`,
   `integral_multivariateGaussianMixturePDFReal_eq_one_of_pos_weight`,
   `mixtureResponsibility`, `mixtureResponsibility_mul_pdf`,
   `mixtureResponsibility_mul_pdf_of_pos_weight`, `mixtureResponsibility_nonneg`,
   `mixtureResponsibility_nonneg_of_pos_weight`, `mixtureResponsibility_le_one`,
   `mixtureResponsibility_le_one_of_pos_weight`, `sum_mixtureResponsibility_eq_one`,
   `sum_mixtureResponsibility_eq_one_of_pos_weight`, and
   `differentiableAt_mixtureResponsibility`.
2. **Mixture Score, Responsibility Gradients, Log-Laplacian, and Bohm Potential Decomposition**:
   `eucGrad_multivariateGaussianMixturePDFReal`,
   `eucGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin`,
   `logGrad_multivariateGaussianMixturePDFReal`,
   `logGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin`,
   `norm_sq_logGrad_multivariateGaussianMixturePDFReal`,
   `norm_sq_logGrad_multivariateGaussianMixturePDFReal_eq_double_sum_mul`,
   `eucGrad_mixtureResponsibility`,
   `eucLaplacian_log_multivariateGaussianMixturePDFReal_eq_sum_add_inner_eucGrad`,
   `eucLaplacian_log_multivariateGaussianMixturePDFReal`,
   `bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_logGrad_diff`,
   `bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_score_variance`,
   `bohmPotential_multivariateGaussianMixturePDFReal`, `mixtureResponsibility_unique`, and
   `bohmPotential_multivariateGaussianMixturePDFReal_unique`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2509_25980`:
* `exists_pos_weight`, `multivariateGaussianMixturePDFReal_pos_of_posDef`,
  `multivariateGaussianMixturePDFReal_pos_of_pos_weight`,
  `contDiff_multivariateGaussianMixturePDFReal`,
  `contDiff_multivariateGaussianMixturePDFReal_of_pos_weight`,
  `differentiable_multivariateGaussianMixturePDFReal`,
  `differentiable_multivariateGaussianMixturePDFReal_of_pos_weight`,
  `differentiableAt_multivariateGaussianMixturePDFReal`,
  `differentiableAt_multivariateGaussianMixturePDFReal_of_pos_weight`,
  `integrable_multivariateGaussianMixturePDFReal`,
  `integrable_multivariateGaussianMixturePDFReal_of_pos_weight`,
  `integral_multivariateGaussianMixturePDFReal_eq_one`,
  `integral_multivariateGaussianMixturePDFReal_eq_one_of_pos_weight`.
* `mixtureResponsibility`, `mixtureResponsibility_mul_pdf`,
  `mixtureResponsibility_mul_pdf_of_pos_weight`, `mixtureResponsibility_nonneg`,
  `mixtureResponsibility_nonneg_of_pos_weight`, `mixtureResponsibility_le_one`,
  `mixtureResponsibility_le_one_of_pos_weight`, `sum_mixtureResponsibility_eq_one`,
  `sum_mixtureResponsibility_eq_one_of_pos_weight`, `differentiableAt_mixtureResponsibility`.
* `eucGrad_multivariateGaussianMixturePDFReal`,
  `eucGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin`,
  `logGrad_multivariateGaussianMixturePDFReal`,
  `logGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin`,
  `norm_sq_logGrad_multivariateGaussianMixturePDFReal`,
  `norm_sq_logGrad_multivariateGaussianMixturePDFReal_eq_double_sum_mul`,
  `eucGrad_mixtureResponsibility`,
  `eucLaplacian_log_multivariateGaussianMixturePDFReal_eq_sum_add_inner_eucGrad`,
  `eucLaplacian_log_multivariateGaussianMixturePDFReal`,
  `bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_logGrad_diff`,
  `bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_score_variance`,
  `bohmPotential_multivariateGaussianMixturePDFReal`, `mixtureResponsibility_unique`,
  `bohmPotential_multivariateGaussianMixturePDFReal_unique`.

## Source correspondence

`main_text_arxiv.tex`:
* Section 2.4 (`\subsection{Bohm Potential of a Gaussian Mixture}`, lines 308–331) and Appendix
  C (`\label{app:bohm_gaussian}`, lines 1005–1167).

## Formalization notes

None.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Metric ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2509_25980

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ### 1. Finite-Sum Differential Calculus Helpers -/

private lemma hasFDerivAt_proj (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  rwa [EuclideanSpace.coe_proj] at h

private lemma hasFDerivAt_toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt (x := x)
  have heq : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) M) = fun y ↦ M.toEuclideanLin y :=
    funext fun y ↦ Matrix.toEuclideanCLM_apply M y
  rwa [heq] at h

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  have hct : A.conjTranspose = A := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hct]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isSymm_inv_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv

private lemma piLp_sum_apply {κ : Type*} (s : Finset κ)
    (v : κ → EuclideanSpace ℝ (Fin d)) (i : Fin d) : (∑ k ∈ s, v k) i = ∑ k ∈ s, v k i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eucPartial_finset_sum {κ : Type*} (s : Finset κ)
    {f : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    eucPartial i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, eucPartial i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucPartial_apply]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, f k y) x :=
      DifferentiableAt.fun_sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [eucPartial_add i hfa hfs, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma eucGrad_finset_sum {κ : Type*} (s : Finset κ)
    {f : κ → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    eucGrad (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, eucGrad (f k) x := by
  ext i; rw [eucGrad_coord, eucPartial_finset_sum s i hf, piLp_sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (eucGrad_coord (f k) x i).symm

private lemma eucDiv_finset_sum {κ : Type*} (s : Finset κ)
    {F : κ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ k ∈ s, ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F k y i) x) :
    eucDiv (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, eucDiv (F k) x := by
  simp only [eucDiv_apply]
  have hcoord : ∀ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ (∑ k ∈ s, F k y) i) =
      fun y ↦ ∑ k ∈ s, F k y i := fun i ↦ funext fun y ↦ piLp_sum_apply s (F · y) i
  simp_rw [hcoord]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ eucPartial_finset_sum s i fun k hk ↦ hF k hk i

private lemma eucPartial_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hf : DifferentiableAt ℝ f x) :
    eucPartial i (fun y ↦ c * f y) x = c * eucPartial i f x := by
  simpa using eucPartial_comp_scalar (φ := fun z ↦ c * z) i
    ((hasDerivAt_id (f x)).const_mul c).differentiableAt hf

private lemma eucGrad_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    eucGrad (fun y ↦ c * f y) x = c • eucGrad f x := by
  ext i
  rw [eucGrad_coord, eucPartial_const_mul c i hf, PiLp.smul_apply, smul_eq_mul, eucGrad_coord]

private lemma differentiableAt_inv_real {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) (hv0 : v x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (v y)⁻¹) x :=
  (hasDerivAt_inv hv0).differentiableAt.comp x hv

private lemma differentiableAt_div_real {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hv0 : v x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ u y / v y) x := by
  simp_rw [div_eq_mul_inv]; exact hu.fun_mul (differentiableAt_inv_real hv hv0)

private lemma eucGrad_div {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hv0 : v x ≠ 0) :
    eucGrad (fun y ↦ u y / v y) x = (v x)⁻¹ • eucGrad u x - (u x / v x ^ 2) • eucGrad v x := by
  ext i
  have hinv := hasDerivAt_inv hv0
  have heq : (fun y ↦ u y / v y) = fun y ↦ u y * (v y)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [eucGrad_coord, heq, eucPartial_mul i hu (differentiableAt_inv_real hv hv0),
    eucPartial_comp_scalar (φ := fun z : ℝ ↦ z⁻¹) i hinv.differentiableAt hv, hinv.deriv,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    eucGrad_coord, eucGrad_coord]; ring

/-! ### 2. Mixture Density Positivity, Regularity, Normalization, and Responsibilities -/

omit [Fintype ι] in
/-- Every simplex weight vector `α : StdSimplex ℝ≥0 ι` has at least one strictly positive weight. -/
theorem exists_pos_weight (α : StdSimplex ℝ≥0 ι) : ∃ k : ι, 0 < α.weights k := by
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr α.weights_ne_zero
  exact ⟨k, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)⟩

/-- Strict positivity of `multivariateGaussianMixturePDFReal` whenever all positive-weight
component covariances are positive definite. -/
theorem multivariateGaussianMixturePDFReal_pos_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianMixturePDFReal α μ Sig x := by
  obtain ⟨k, hk⟩ := exists_pos_weight α
  exact multivariateGaussianMixturePDFReal_pos ⟨k, hk, hSig k hk⟩ x

/-- Strict positivity of `multivariateGaussianMixturePDFReal` whenever all component covariances
are positive definite. -/
theorem multivariateGaussianMixturePDFReal_pos_of_posDef (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianMixturePDFReal α μ Sig x :=
  multivariateGaussianMixturePDFReal_pos_of_pos_weight α μ (fun k _ ↦ hSig k) x

/-- Every multivariate Gaussian mixture density whose positive-weight components have
positive-definite covariances is $C^\infty$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_multivariateGaussianMixturePDFReal_of_pos_weight (n : WithTop ℕ∞)
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) :
    ContDiff ℝ n (multivariateGaussianMixturePDFReal α μ Sig) := by
  have heq : multivariateGaussianMixturePDFReal α μ Sig =
      fun x ↦ ∑ k : ι, (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x :=
    funext fun x ↦ multivariateGaussianMixturePDFReal_eq_sum_of_posDef hSig x
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_multivariateGaussianPDFReal n (μ k) (Sig k))

/-- Every nondegenerate multivariate Gaussian mixture density `multivariateGaussianMixturePDFReal`
is $C^\infty$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_multivariateGaussianMixturePDFReal (n : WithTop ℕ∞) (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) :
    ContDiff ℝ n (multivariateGaussianMixturePDFReal α μ Sig) :=
  contDiff_multivariateGaussianMixturePDFReal_of_pos_weight n α μ (fun k _ ↦ hSig k)

/-- Global differentiability of a multivariate Gaussian mixture density whose positive-weight
components have positive-definite covariances. -/
theorem differentiable_multivariateGaussianMixturePDFReal_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) :
    Differentiable ℝ (multivariateGaussianMixturePDFReal α μ Sig) :=
  (contDiff_multivariateGaussianMixturePDFReal_of_pos_weight 1 α μ hSig).differentiable
    one_ne_zero

/-- Global differentiability of a nondegenerate multivariate Gaussian mixture density. -/
theorem differentiable_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) :
    Differentiable ℝ (multivariateGaussianMixturePDFReal α μ Sig) :=
  differentiable_multivariateGaussianMixturePDFReal_of_pos_weight α μ (fun k _ ↦ hSig k)

/-- Pointwise differentiability of a multivariate Gaussian mixture density whose positive-weight
components have positive-definite covariances. -/
theorem differentiableAt_multivariateGaussianMixturePDFReal_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (multivariateGaussianMixturePDFReal α μ Sig) x :=
  (differentiable_multivariateGaussianMixturePDFReal_of_pos_weight α μ hSig).differentiableAt

/-- Pointwise differentiability of a nondegenerate multivariate Gaussian mixture density. -/
theorem differentiableAt_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (multivariateGaussianMixturePDFReal α μ Sig) x :=
  differentiableAt_multivariateGaussianMixturePDFReal_of_pos_weight α μ (fun k _ ↦ hSig k) x

/-- A multivariate Gaussian mixture density whose positive-weight components have
positive-definite covariances is integrable with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_multivariateGaussianMixturePDFReal_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) :
    Integrable (multivariateGaussianMixturePDFReal α μ Sig) volume := by
  refine ⟨(measurable_multivariateGaussianMixturePDFReal α μ Sig).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (multivariateGaussianMixturePDFReal_nonneg α μ Sig))]
  have hpdf : (fun a ↦ ENNReal.ofReal (multivariateGaussianMixturePDFReal α μ Sig a)) =
      multivariateGaussianMixturePDF α μ Sig :=
    funext fun x ↦ (multivariateGaussianMixturePDF_eq_ofReal α μ Sig x).symm
  rw [hpdf, ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussianMixtureMeasure_eq_withDensity hSig]
  exact measure_lt_top (multivariateGaussianMixtureMeasure α μ Sig) Set.univ

/-- A nondegenerate multivariate Gaussian mixture density is integrable with respect to Lebesgue
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) :
    Integrable (multivariateGaussianMixturePDFReal α μ Sig) volume :=
  integrable_multivariateGaussianMixturePDFReal_of_pos_weight α μ (fun k _ ↦ hSig k)

/-- The Lebesgue integral of a multivariate Gaussian mixture density whose positive-weight
components have positive-definite covariances equals `1`. -/
theorem integral_multivariateGaussianMixturePDFReal_eq_one_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, 0 < α.weights k → (Sig k).PosDef) :
    ∫ x, multivariateGaussianMixturePDFReal α μ Sig x = 1 := by
  have h1 : ∫ x, (1 : ℝ) ∂(multivariateGaussianMixtureMeasure α μ Sig) = 1 := by
    simp [integral_const, probReal_univ]
  rw [multivariateGaussianMixtureMeasure_eq_withDensity hSig,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_multivariateGaussianMixturePDF α μ Sig)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [multivariateGaussianMixturePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at h1
  simpa [toReal_multivariateGaussianMixturePDF] using h1

/-- The Lebesgue integral of a nondegenerate multivariate Gaussian mixture density over
`EuclideanSpace ℝ (Fin d)` equals `1`. -/
theorem integral_multivariateGaussianMixturePDFReal_eq_one (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) :
    ∫ x, multivariateGaussianMixturePDFReal α μ Sig x = 1 :=
  integral_multivariateGaussianMixturePDFReal_eq_one_of_pos_weight α μ (fun k _ ↦ hSig k)

/-- Posterior mixture responsibility weight
$w_k(x) = \frac{\alpha_k \mathcal{N}(x; \mu_k, \Sigma_k)}{p(x)}$ of component $k$ at $x$. -/
def mixtureResponsibility (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    (Sig : ι → Matrix (Fin d) (Fin d) ℝ) (k : ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) /
    multivariateGaussianMixturePDFReal α μ Sig x

/-- Definitional unfolding of `mixtureResponsibility`. -/
theorem mixtureResponsibility_def (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    (Sig : ι → Matrix (Fin d) (Fin d) ℝ) (k : ι) :
    mixtureResponsibility α μ Sig k =
      fun x ↦ ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) /
        multivariateGaussianMixturePDFReal α μ Sig x := by
  rfl

/-- Pointwise evaluation of `mixtureResponsibility`. -/
@[simp, grind =]
theorem mixtureResponsibility_apply (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    (Sig : ι → Matrix (Fin d) (Fin d) ℝ) (k : ι) (x : EuclideanSpace ℝ (Fin d)) :
    mixtureResponsibility α μ Sig k x =
      ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) /
        multivariateGaussianMixturePDFReal α μ Sig x := by
  rfl

/-- Clearing the denominator of `mixtureResponsibility` when all positive-weight components have
positive-definite covariances: $w_k(x) p(x) = \alpha_k \mathcal{N}(x; \mu_k, \Sigma_k)$. -/
theorem mixtureResponsibility_mul_pdf_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ j, 0 < α.weights j → (Sig j).PosDef) (k : ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixtureResponsibility α μ Sig k x * multivariateGaussianMixturePDFReal α μ Sig x =
      (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x :=
  div_mul_cancel₀ _ (multivariateGaussianMixturePDFReal_pos_of_pos_weight α μ hSig x).ne'

/-- Clearing the denominator of `mixtureResponsibility`:
$w_k(x) p(x) = \alpha_k \mathcal{N}(x; \mu_k, \Sigma_k)$. -/
theorem mixtureResponsibility_mul_pdf (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ j, (Sig j).PosDef) (k : ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixtureResponsibility α μ Sig k x * multivariateGaussianMixturePDFReal α μ Sig x =
      (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x :=
  mixtureResponsibility_mul_pdf_of_pos_weight α μ (fun j _ ↦ hSig j) k x

/-- Nonnegativity of the posterior responsibility weights $w_k(x) \ge 0$. -/
theorem mixtureResponsibility_nonneg (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    (Sig : ι → Matrix (Fin d) (Fin d) ℝ) (k : ι) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixtureResponsibility α μ Sig k x :=
  div_nonneg
    (mul_nonneg (α.weights k).coe_nonneg (multivariateGaussianPDFReal_nonneg (μ k) (Sig k) x))
    (multivariateGaussianMixturePDFReal_nonneg α μ Sig x)

/-- Nonnegativity of the posterior responsibility weights $w_k(x) \ge 0$ when all positive-weight
components have positive-definite covariances. -/
theorem mixtureResponsibility_nonneg_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (_ : ∀ j, 0 < α.weights j → (Sig j).PosDef) (k : ι) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixtureResponsibility α μ Sig k x :=
  mixtureResponsibility_nonneg α μ Sig k x

/-- Upper bound $w_k(x) \le 1$ on the posterior responsibility weights when all positive-weight
components have positive-definite covariances. -/
theorem mixtureResponsibility_le_one_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ j, 0 < α.weights j → (Sig j).PosDef) (k : ι)
    (x : EuclideanSpace ℝ (Fin d)) : mixtureResponsibility α μ Sig k x ≤ 1 := by
  have hle : (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x ≤
      multivariateGaussianMixturePDFReal α μ Sig x := by
    rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef hSig x]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (α.weights j).coe_nonneg
        (multivariateGaussianPDFReal_nonneg (μ j) (Sig j) x))
      (Finset.mem_univ k)
  exact div_le_one_of_le₀ hle (multivariateGaussianMixturePDFReal_nonneg α μ Sig x)

/-- Upper bound $w_k(x) \le 1$ on the posterior responsibility weights when all component
covariances are positive definite. -/
theorem mixtureResponsibility_le_one (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ j, (Sig j).PosDef) (k : ι)
    (x : EuclideanSpace ℝ (Fin d)) : mixtureResponsibility α μ Sig k x ≤ 1 :=
  mixtureResponsibility_le_one_of_pos_weight α μ (fun j _ ↦ hSig j) k x

/-- Partition of unity $\sum_k w_k(x) = 1$ for posterior responsibility weights whenever all
positive-weight components have positive-definite covariances. -/
theorem sum_mixtureResponsibility_eq_one_of_pos_weight (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ j, 0 < α.weights j → (Sig j).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ k : ι, mixtureResponsibility α μ Sig k x = 1 := by
  simp only [mixtureResponsibility_apply, ← Finset.sum_div]
  rw [← multivariateGaussianMixturePDFReal_eq_sum_of_posDef hSig x]
  exact div_self (multivariateGaussianMixturePDFReal_pos_of_pos_weight α μ hSig x).ne'

/-- Partition of unity $\sum_k w_k(x) = 1$ for posterior responsibility weights of a nondegenerate
Gaussian mixture. -/
theorem sum_mixtureResponsibility_eq_one (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ j, (Sig j).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ k : ι, mixtureResponsibility α μ Sig k x = 1 :=
  sum_mixtureResponsibility_eq_one_of_pos_weight α μ (fun j _ ↦ hSig j) x

/-- Pointwise differentiability of `mixtureResponsibility α μ Sig k` at every $x$. -/
theorem differentiableAt_mixtureResponsibility (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ j, (Sig j).PosDef) (k : ι) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (mixtureResponsibility α μ Sig k) x :=
  differentiableAt_div_real
    ((differentiableAt_const (α.weights k : ℝ)).fun_mul
      (differentiableAt_multivariateGaussianPDFReal (μ k) (Sig k) x))
    (differentiableAt_multivariateGaussianMixturePDFReal α μ hSig x)
    (multivariateGaussianMixturePDFReal_pos_of_posDef α μ hSig x).ne'

/-! ### 3. Mixture Score, Responsibility Gradients, Log-Laplacian, and Bohm Potential -/

/-- Gradient of the Gaussian mixture density expressed as a weighted sum of component scores:
$\nabla p(x) = \sum_k \alpha_k \mathcal{N}_k(x) \nabla \log \mathcal{N}_k(x)$. -/
theorem eucGrad_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) •
        logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x := by
  have heq : multivariateGaussianMixturePDFReal α μ Sig =
      fun y ↦ ∑ k : ι, (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) y :=
    funext fun y ↦ multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hSig k) y
  rw [heq, eucGrad_finset_sum Finset.univ fun k _ ↦
    (differentiableAt_const (α.weights k : ℝ)).fun_mul
      (differentiableAt_multivariateGaussianPDFReal (μ k) (Sig k) x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos := multivariateGaussianPDFReal_pos (hSig k).det_pos (μ k) x
  have hdiff := differentiableAt_multivariateGaussianPDFReal (μ k) (Sig k) x
  rw [eucGrad_const_mul (α.weights k : ℝ) hdiff, ← smul_logGrad_eq_eucGrad hpos hdiff, smul_smul]

/-- Explicit matrix form of the gradient of the Gaussian mixture density:
$\nabla p(x) = \sum_k \alpha_k \mathcal{N}_k(x) \left(-\Sigma_k^{-1}(x - \mu_k)\right)$. -/
theorem eucGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) •
        (-(Sig k)⁻¹.toEuclideanLin (x - μ k)) := by
  rw [eucGrad_multivariateGaussianMixturePDFReal α μ hSig x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [logGrad_multivariateGaussianPDFReal (μ k) (hSig k) x]

/-- Score of a Gaussian mixture density as the responsibility-weighted sum of component scores:
$\nabla \log p(x) = \sum_k w_k(x) \nabla \log \mathcal{N}_k(x)$. -/
theorem logGrad_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    logGrad (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x •
        logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x := by
  have hp : multivariateGaussianMixturePDFReal α μ Sig x ≠ 0 :=
    (multivariateGaussianMixturePDFReal_pos_of_posDef α μ hSig x).ne'
  rw [logGrad_eq_inv_smul_eucGrad hp
      (differentiableAt_multivariateGaussianMixturePDFReal α μ hSig x),
    eucGrad_multivariateGaussianMixturePDFReal α μ hSig x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mixtureResponsibility_apply, div_eq_inv_mul]

/-- Explicit matrix form of the score of a Gaussian mixture density:
$\nabla \log p(x) = \sum_k w_k(x) \left(-\Sigma_k^{-1}(x - \mu_k)\right)$. -/
theorem logGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    logGrad (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x • (-(Sig k)⁻¹.toEuclideanLin (x - μ k)) := by
  rw [logGrad_multivariateGaussianMixturePDFReal α μ hSig x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [logGrad_multivariateGaussianPDFReal (μ k) (hSig k) x]

/-- Expansion of the squared score norm of a Gaussian mixture density in terms of component score
inner products:
$\|\nabla \log p(x)\|^2 = \sum_{j, k} w_j(x) w_k(x)
\langle \Sigma_j^{-1}(x - \mu_j), \Sigma_k^{-1}(x - \mu_k) \rangle$. -/
theorem norm_sq_logGrad_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 =
      ∑ j : ι, ∑ k : ι,
        mixtureResponsibility α μ Sig j x * mixtureResponsibility α μ Sig k x *
          ⟪(Sig j)⁻¹.toEuclideanLin (x - μ j), (Sig k)⁻¹.toEuclideanLin (x - μ k)⟫ := by
  rw [← real_inner_self_eq_norm_sq,
    logGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin α μ hSig x, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_neg_left, inner_neg_right,
    neg_neg, mul_assoc]

/-- Quadratic-form expansion of the squared score norm of a Gaussian mixture density:
$\|\nabla \log p(x)\|^2 = \sum_{j, k} w_j(x) w_k(x)
\langle x - \mu_j, \Sigma_j^{-1} \Sigma_k^{-1} (x - \mu_k) \rangle$. -/
theorem norm_sq_logGrad_multivariateGaussianMixturePDFReal_eq_double_sum_mul
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 =
      ∑ j : ι, ∑ k : ι,
        mixtureResponsibility α μ Sig j x * mixtureResponsibility α μ Sig k x *
          ⟪x - μ j, ((Sig j)⁻¹ * (Sig k)⁻¹).toEuclideanLin (x - μ k)⟫ := by
  rw [norm_sq_logGrad_multivariateGaussianMixturePDFReal α μ hSig x]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← inner_toEuclideanLin_symm (isSymm_inv_of_posDef (hSig j)), toEuclideanLin_mul_apply]

/-- Gradient of the posterior responsibility weight $w_k(x)$ in terms of the component score and
the mixture score: $\nabla w_k(x) = w_k(x) \left(\nabla \log \mathcal{N}_k(x) -
\nabla \log p(x)\right)$. -/
theorem eucGrad_mixtureResponsibility (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ j, (Sig j).PosDef) (k : ι)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (mixtureResponsibility α μ Sig k) x =
      mixtureResponsibility α μ Sig k x •
        (logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x -
          logGrad (multivariateGaussianMixturePDFReal α μ Sig) x) := by
  have hp : multivariateGaussianMixturePDFReal α μ Sig x ≠ 0 :=
    (multivariateGaussianMixturePDFReal_pos_of_posDef α μ hSig x).ne'
  have hdiff_k := differentiableAt_multivariateGaussianPDFReal (μ k) (Sig k) x
  have hnum_diff := (differentiableAt_const (α.weights k : ℝ)).fun_mul hdiff_k
  have hden_diff := differentiableAt_multivariateGaussianMixturePDFReal α μ hSig x
  have hpos_k := multivariateGaussianPDFReal_pos (hSig k).det_pos (μ k) x
  have hgrad_num :
      eucGrad (fun y ↦ (α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) y) x =
        ((α.weights k : ℝ) * multivariateGaussianPDFReal (μ k) (Sig k) x) •
          logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x := by
    rw [eucGrad_const_mul (α.weights k : ℝ) hdiff_k, ← smul_logGrad_eq_eucGrad hpos_k hdiff_k,
      smul_smul]
  have hgrad_den : eucGrad (multivariateGaussianMixturePDFReal α μ Sig) x =
      multivariateGaussianMixturePDFReal α μ Sig x •
        logGrad (multivariateGaussianMixturePDFReal α μ Sig) x := by
    rw [logGrad_eq_inv_smul_eucGrad hp hden_diff, smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hdiv := eucGrad_div hnum_diff hden_diff hp
  change eucGrad (mixtureResponsibility α μ Sig k) x = _ at hdiv
  rw [hdiv, hgrad_num, hgrad_den, smul_sub, smul_smul, smul_smul]; congr 1
  · congr 1; rw [mixtureResponsibility_apply, div_eq_inv_mul]
  · congr 1; rw [mixtureResponsibility_apply]; field_simp [hp]

/-- First log-Laplacian expansion for a Gaussian mixture density:
$\Delta \log p(x) = \sum_k w_k(x) \Delta \log \mathcal{N}_k(x) +
\sum_k \langle \nabla w_k(x), \nabla \log \mathcal{N}_k(x) \rangle$. -/
theorem eucLaplacian_log_multivariateGaussianMixturePDFReal_eq_sum_add_inner_eucGrad
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ Real.log (multivariateGaussianMixturePDFReal α μ Sig y)) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x *
          eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal (μ k) (Sig k) y)) x +
        ∑ k : ι, ⟪eucGrad (mixtureResponsibility α μ Sig k) x,
          logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x⟫ := by
  have hlogGrad_eq : eucGrad (fun y ↦ Real.log (multivariateGaussianMixturePDFReal α μ Sig y)) =
      fun y ↦ ∑ k : ι, mixtureResponsibility α μ Sig k y •
        logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) y := by
    ext y i; rw [← logGrad_apply, logGrad_multivariateGaussianMixturePDFReal α μ hSig y]
  have hscore_diff : ∀ k : ι, ∀ i : Fin d, DifferentiableAt ℝ
      (fun y ↦ logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) y i) x := fun k i ↦ by
    have hfn : (fun y ↦ logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) y i) =
        fun y ↦ (-(Sig k)⁻¹.toEuclideanLin (y - μ k)) i :=
      funext fun y ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
        (logGrad_multivariateGaussianPDFReal (μ k) (hSig k) y)
    have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ k) x :=
      differentiableAt_id.sub (differentiableAt_const (μ k))
    have hL : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ -(Sig k)⁻¹.toEuclideanLin (y - μ k)) x :=
      ((hasFDerivAt_toEuclideanLin (Sig k)⁻¹ (x - μ k)).differentiableAt.comp x hsub).neg
    rw [hfn]; exact (hasFDerivAt_proj i _).differentiableAt.comp x hL
  have hterm_diff : ∀ k ∈ (Finset.univ : Finset ι), ∀ i : Fin d, DifferentiableAt ℝ
      (fun y ↦ (mixtureResponsibility α μ Sig k y •
        logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) y) i) x := fun k _ i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact (differentiableAt_mixtureResponsibility α μ hSig k x).fun_mul (hscore_diff k i)
  rw [eucLaplacian_eq_eucDiv_eucGrad, hlogGrad_eq, eucDiv_finset_sum Finset.univ hterm_diff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eucDiv_smul (differentiableAt_mixtureResponsibility α μ hSig k x) (hscore_diff k),
    logGrad_def, ← eucLaplacian_eq_eucDiv_eucGrad, add_comm]

/-- Second log-Laplacian identity for a Gaussian mixture density:
$\Delta \log p(x) = \sum_k w_k(x) \Delta \log \mathcal{N}_k(x) +
\sum_k w_k(x) \|\nabla \log \mathcal{N}_k(x)\|^2 - \|\nabla \log p(x)\|^2$. -/
theorem eucLaplacian_log_multivariateGaussianMixturePDFReal (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ Real.log (multivariateGaussianMixturePDFReal α μ Sig y)) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x *
          eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal (μ k) (Sig k) y)) x +
        ∑ k : ι, mixtureResponsibility α μ Sig k x *
          ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2 -
        ‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 := by
  rw [eucLaplacian_log_multivariateGaussianMixturePDFReal_eq_sum_add_inner_eucGrad α μ hSig x]
  have hsum_inner : ∑ k : ι, ⟪eucGrad (mixtureResponsibility α μ Sig k) x,
        logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x⟫ =
      ∑ k : ι, mixtureResponsibility α μ Sig k x *
          ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2 -
        ‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 := by
    have hterm : ∀ k : ι, ⟪eucGrad (mixtureResponsibility α μ Sig k) x,
          logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x⟫ =
        mixtureResponsibility α μ Sig k x *
            ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2 -
          ⟪logGrad (multivariateGaussianMixturePDFReal α μ Sig) x,
            mixtureResponsibility α μ Sig k x •
              logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x⟫ := fun k ↦ by
      rw [eucGrad_mixtureResponsibility α μ hSig k x, inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, inner_smul_right, RCLike.conj_to_real]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← inner_sum,
      ← logGrad_multivariateGaussianMixturePDFReal α μ hSig x, real_inner_self_eq_norm_sq]
  rw [hsum_inner, add_sub_assoc]

/-- Decomposition of the Bohm potential of a Gaussian mixture into the responsibility-weighted sum
of single-Gaussian Bohm potentials plus the score-variance coupling term in terms of component
scores: $Q(x) = \sum_k w_k(x) Q_k(x) + \frac{\beta^2}{2}\left(\|\nabla \log p(x)\|^2 -
\sum_k w_k(x) \|\nabla \log \mathcal{N}_k(x)\|^2\right)$. -/
theorem bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_logGrad_diff
    (β : ℝ) (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x * gaussianBohmPotential β (μ k) (Sig k) x +
        (β ^ 2 / 2) * (‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 -
          ∑ k : ι, mixtureResponsibility α μ Sig k x *
            ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2) := by
  have hcomp : ∀ k : ι, gaussianBohmPotential β (μ k) (Sig k) x = -β ^ 2 *
      (eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal (μ k) (Sig k) y)) x +
        (1 / 2) * ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2) := fun k ↦ by
    rw [← bohmPotential_multivariateGaussianPDFReal β (μ k) (hSig k) x, bohmPotential_apply]
  simp_rw [hcomp]
  rw [bohmPotential_apply, eucLaplacian_log_multivariateGaussianMixturePDFReal α μ hSig x]
  have hsum : ∑ k : ι, mixtureResponsibility α μ Sig k x * (-β ^ 2 *
        (eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal (μ k) (Sig k) y)) x +
          1 / 2 * ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2)) =
      -β ^ 2 * ∑ k : ι, mixtureResponsibility α μ Sig k x *
          eucLaplacian (fun y ↦ Real.log (multivariateGaussianPDFReal (μ k) (Sig k) y)) x -
      (β ^ 2 / 2) * ∑ k : ι, mixtureResponsibility α μ Sig k x *
          ‖logGrad (multivariateGaussianPDFReal (μ k) (Sig k)) x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Decomposition of the Bohm potential of a Gaussian mixture into the responsibility-weighted sum
of single-Gaussian Bohm potentials plus the explicit matrix score-variance coupling term:
$Q(x) = \sum_k w_k(x) Q_k(x) + \frac{\beta^2}{2}\left(\|\nabla \log p(x)\|^2 -
\sum_k w_k(x) \|\Sigma_k^{-1}(x - \mu_k)\|^2\right)$. -/
theorem bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_score_variance
    (β : ℝ) (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : ∀ k, (Sig k).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x * gaussianBohmPotential β (μ k) (Sig k) x +
        (β ^ 2 / 2) * (‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 -
          ∑ k : ι, mixtureResponsibility α μ Sig k x *
            ‖(Sig k)⁻¹.toEuclideanLin (x - μ k)‖ ^ 2) := by
  rw [bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_logGrad_diff
    β α μ hSig x]
  congr 3; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logGrad_multivariateGaussianPDFReal (μ k) (hSig k) x, norm_neg]

/-- Coupling-form decomposition of the Bohm potential of a Gaussian mixture:
$Q(x) = \sum_k w_k(x) Q_k(x) + \frac{\beta^2}{2} \sum_k w_k(x)
\left\langle \Sigma_k^{-1}(x - \mu_k), \sum_j w_j(x) \Sigma_j^{-1}(x - \mu_j) -
\Sigma_k^{-1}(x - \mu_k) \right\rangle$. -/
theorem bohmPotential_multivariateGaussianMixturePDFReal (β : ℝ) (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : ∀ k, (Sig k).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β (multivariateGaussianMixturePDFReal α μ Sig) x =
      ∑ k : ι, mixtureResponsibility α μ Sig k x * gaussianBohmPotential β (μ k) (Sig k) x +
        (β ^ 2 / 2) * ∑ k : ι, mixtureResponsibility α μ Sig k x *
          ⟪(Sig k)⁻¹.toEuclideanLin (x - μ k),
            (∑ j : ι, mixtureResponsibility α μ Sig j x •
              (Sig j)⁻¹.toEuclideanLin (x - μ j)) -
            (Sig k)⁻¹.toEuclideanLin (x - μ k)⟫ := by
  rw [bohmPotential_multivariateGaussianMixturePDFReal_eq_weighted_sum_add_score_variance
    β α μ hSig x]
  congr 2
  have hnorm_p : ‖logGrad (multivariateGaussianMixturePDFReal α μ Sig) x‖ ^ 2 =
      ∑ k : ι, mixtureResponsibility α μ Sig k x * ⟪(Sig k)⁻¹.toEuclideanLin (x - μ k),
        ∑ j : ι, mixtureResponsibility α μ Sig j x • (Sig j)⁻¹.toEuclideanLin (x - μ j)⟫ := by
    rw [← real_inner_self_eq_norm_sq,
      logGrad_multivariateGaussianMixturePDFReal_eq_sum_neg_toEuclideanLin α μ hSig x]
    have hneg :
        (∑ k : ι, mixtureResponsibility α μ Sig k x • (-(Sig k)⁻¹.toEuclideanLin (x - μ k))) =
          -∑ k : ι, mixtureResponsibility α μ Sig k x • (Sig k)⁻¹.toEuclideanLin (x - μ k) := by
      simp only [smul_neg, Finset.sum_neg_distrib]
    rw [hneg, inner_neg_left, inner_neg_right, neg_neg, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]
  rw [hnorm_p, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq, mul_sub]

/-- For a single-component index type (`Unique ι`), the responsibility weight is identically `1`
whenever the component covariance is positive definite. -/
theorem mixtureResponsibility_unique [Unique ι] (α : StdSimplex ℝ≥0 ι)
    (μ : ι → EuclideanSpace ℝ (Fin d)) {Sig : ι → Matrix (Fin d) (Fin d) ℝ}
    (hSig : (Sig default).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    mixtureResponsibility α μ Sig default x = 1 := by
  have hSig_all : ∀ k : ι, (Sig k).PosDef := fun k ↦ by rw [Unique.eq_default k]; exact hSig
  have h := sum_mixtureResponsibility_eq_one α μ hSig_all x
  rwa [Fintype.sum_unique] at h

/-- For a single-component mixture (`Unique ι`) with positive-definite covariance, the mixture
Bohm potential reduces to the single-Gaussian Bohm potential (the coupling term vanishes
identically). -/
theorem bohmPotential_multivariateGaussianMixturePDFReal_unique [Unique ι] (β : ℝ)
    (α : StdSimplex ℝ≥0 ι) (μ : ι → EuclideanSpace ℝ (Fin d))
    {Sig : ι → Matrix (Fin d) (Fin d) ℝ} (hSig : (Sig default).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    bohmPotential β (multivariateGaussianMixturePDFReal α μ Sig) x =
      gaussianBohmPotential β (μ default) (Sig default) x := by
  have hSig_all : ∀ k : ι, (Sig k).PosDef := fun k ↦ by rw [Unique.eq_default k]; exact hSig
  rw [bohmPotential_multivariateGaussianMixturePDFReal β α μ hSig_all x,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique,
    mixtureResponsibility_unique α μ hSig x]
  simp

end Papers.arxiv_2509_25980
