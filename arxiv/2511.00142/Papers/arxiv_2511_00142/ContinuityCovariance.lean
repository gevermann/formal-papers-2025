module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Hashemi Sababe, "On Kernels and
   Covariance Structures in Hilbert Space Gaussian Processes", arXiv:2511.00142,
   https://arxiv.org/abs/2511.00142. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2511_00142.Preliminaries

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Strong Continuity, Product Kernels, and Covariance Operators

This module formalizes the first half of Section 3 (lines 132–473) of Saeed Hashemi Sababe,
*"On Kernels and Covariance Structures in Hilbert Space Gaussian Processes"* (`arXiv:2511.00142v1`),
under standard Lean axioms. It covers strong continuity of dilation operators along continuous
paths in topological spaces, product-space and tuple-space operator-valued kernels, structural
identities and norm bounds for diagonal and reproducing-kernel covariance operators, and the
one-dimensional Gaussian kernel example, together with counterexamples and sharp repairs for two
discrepancies in the compiled source text.

## Main declarations

* `Papers.arxiv_2511_00142.continuous_inducedScalarKernel`,
  `Papers.arxiv_2511_00142.continuous_dilationOp_apply`,
  `Papers.arxiv_2511_00142.continuous_dilationOp_comp_path`,
  `Papers.arxiv_2511_00142.tendsto_norm_dilationOp_path_sub_zero`,
  `Papers.arxiv_2511_00142.tendsto_norm_dilationOp_path_sub_zero_of_isOperatorPDKernel`:
  joint continuity of the induced scalar kernel and strong continuity of
  $\{V_{s(t)}\}_{t \in [0,1]}$ along any continuous path $s : [0, 1] \to X$.
* `Papers.arxiv_2511_00142.literalProductScalarKernel`,
  `Papers.arxiv_2511_00142.not_posSemidef_literalProductScalarKernel_id`,
  `Papers.arxiv_2511_00142.not_exists_norm_sq_eq_literal_product_inner`,
  `Papers.arxiv_2511_00142.norm_product_dilationOp_sq`,
  `Papers.arxiv_2511_00142.adjoint_product_dilationOp_inducedSection`,
  `Papers.arxiv_2511_00142.directSumOpKernel`,
  `Papers.arxiv_2511_00142.posSemidef_directSumOpKernel`,
  `Papers.arxiv_2511_00142.norm_dilationOp_directSumOpKernel_sq`,
  `Papers.arxiv_2511_00142.adjoint_dilationOp_directSumOpKernel_inducedSection`:
  counterexamples to the literal asymmetric product pairing and two sharp product-Hilbert repairs on
  `WithLp 2 (H₁ × H₂)`.
* `Papers.arxiv_2511_00142.inducedScalarKernel_piLp`,
  `Papers.arxiv_2511_00142.adjoint_dilationOp_comp_dilationOp_piLp`,
  `Papers.arxiv_2511_00142.isometry_and_projection_piLp_of_diag_eq_one`:
  operator-matrix specialization on the $n$-fold Hilbert direct sum `PiLp 2 (fun _ : Fin n ↦ H)`.
* `Papers.arxiv_2511_00142.inner_covarianceOp_eq_inner_dilationOp`,
  `Papers.arxiv_2511_00142.inner_covarianceOp_self_eq_norm_dilationOp_sq`,
  `Papers.arxiv_2511_00142.re_inner_covarianceOp_self_eq_norm_dilationOp_sq`,
  `Papers.arxiv_2511_00142.covariance_operators_characterization`,
  `Papers.arxiv_2511_00142.covariance_operators_characterization_of_isOperatorPDKernel`:
  five-part characterization of diagonal and RKHS covariance operators.
* `Papers.arxiv_2511_00142.normalized_covariance_projection_corollary`,
  `Papers.arxiv_2511_00142.norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp`,
  `Papers.arxiv_2511_00142.norm_rkhsCovarianceOp_apply_sq_le`,
  `Papers.arxiv_2511_00142.norm_dilationOp_sq_le_opNorm_covarianceOp`,
  `Papers.arxiv_2511_00142.kroneckerIdKernel`,
  `Papers.arxiv_2511_00142.exists_norm_sq_gt_opNorm_rkhsCovarianceOp_mul_adjoint_sq`:
  normalized projection corollary, sharp covariance norm inequalities, and counterexample to the
  conflated lower bound on $\|f\|_{H_{\tilde{K}}}^2$.
* `Papers.arxiv_2511_00142.gaussianScalarKernel`, `Papers.arxiv_2511_00142.gaussianOpKernel`,
  `Papers.arxiv_2511_00142.posSemidef_gaussianScalarKernel`,
  `Papers.arxiv_2511_00142.posSemidef_gaussianOpKernel`,
  `Papers.arxiv_2511_00142.dilationOp_gaussianOpKernel_eval`:
  one-dimensional Gaussian kernel and its RKHS dilation and covariance properties.

## Source correspondence

* `Hashemi-PAFA-R1.tex`, Section 3 (`Main Theorems`, lines 132–473):
  - Theorem 3.1 (lines 138–173): `continuous_inducedScalarKernel`,
    `continuous_dilationOp_apply`, `continuous_dilationOp_comp_path`,
    `tendsto_norm_dilationOp_path_sub_zero`,
    `tendsto_norm_dilationOp_path_sub_zero_of_isOperatorPDKernel`.
  - Theorem 3.2 (lines 195–241): `literalProductScalarKernel`,
    `not_posSemidef_literalProductScalarKernel_id`, `not_exists_norm_sq_eq_literal_product_inner`,
    `norm_product_dilationOp_sq`, `adjoint_product_dilationOp_inducedSection`, `directSumOpKernel`,
    `posSemidef_directSumOpKernel`, `inducedScalarKernel_directSumOpKernel`,
    `norm_dilationOp_directSumOpKernel_sq`, `adjoint_dilationOp_directSumOpKernel_inducedSection`.
  - Matrix-valued specialization on $H^n$ (lines 256–276): `inducedScalarKernel_piLp`,
    `dilationOp_piLp_eval`, `adjoint_dilationOp_comp_dilationOp_piLp`,
    `isometry_and_projection_piLp_of_diag_eq_one`,
    `isometry_and_projection_piLp_of_isOperatorPDKernel`.
  - Theorem 3.3 (lines 287–372):
    `inner_covarianceOp_eq_inner_dilationOp`, `inner_covarianceOp_self_eq_norm_dilationOp_sq`,
    `re_inner_covarianceOp_self_eq_norm_dilationOp_sq`, `covariance_operators_characterization`,
    `covariance_operators_characterization_of_isOperatorPDKernel`.
  - Corollary 3.4 (lines 389–407): `normalized_covariance_projection_corollary`,
    `normalized_covariance_projection_corollary_of_isOperatorPDKernel`.
  - Corollary 3.5 (lines 409–422): `inner_rkhsCovarianceOp_self_eq_norm_adjoint_sq`,
    `norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp`, `norm_rkhsCovarianceOp_apply_sq_le`,
    `norm_dilationOp_sq_le_opNorm_covarianceOp`, `kroneckerIdKernel`,
    `exists_norm_sq_gt_opNorm_rkhsCovarianceOp_mul_adjoint_sq`.
  - Example 3.6 (lines 423–471): `gaussianScalarKernel`, `gaussianOpKernel`,
    `posSemidef_gaussianScalarKernel`, `posSemidef_gaussianOpKernel`,
    `eval_sum_gaussian_scalarSection`, `dilationOp_gaussianOpKernel_eval`,
    `gaussianOpKernel_diag_eq_id_of_sq_eq_one`, `norm_dilationOp_gaussianOpKernel_of_sq_eq_one`,
    `gaussian_example_properties`.
-/

public section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace
open scoped ComplexOrder Topology

namespace Papers.arxiv_2511_00142

universe u

/-! ### 1. Strong Continuity of Dilation Operators Along Continuous Paths -/

section StrongContinuity

variable {𝕜 X H : Type*} [RCLike 𝕜] [TopologicalSpace X] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- If `K : Matrix X X (H →L[𝕜] H)` is jointly continuous in the operator norm topology, then its
induced scalar kernel `inducedScalarKernel K` on `X × H` is jointly continuous. -/
theorem continuous_inducedScalarKernel {K : Matrix X X (H →L[𝕜] H)}
    (hKcont : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry (inducedScalarKernel K)) := by
  have heq : Function.uncurry (inducedScalarKernel K) =
      fun p : (X × H) × (X × H) ↦ ⟪p.1.2, K p.1.1 p.2.1 p.2.2⟫_𝕜 := by
    ext ⟨⟨s, a⟩, ⟨t, b⟩⟩
    exact inducedScalarKernel_apply K s t a b
  rw [heq]
  have hKpair : Continuous fun p : (X × H) × (X × H) ↦ K p.1.1 p.2.1 :=
    hKcont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have happ : Continuous fun p : (X × H) × (X × H) ↦ K p.1.1 p.2.1 p.2.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      (hKpair.prodMk (continuous_snd.comp continuous_snd))
  exact (continuous_snd.comp continuous_fst).inner happ

section Complete

variable [CompleteSpace H] {K : Matrix X X (H →L[𝕜] H)}

/-- Joint continuity of `(x, a) ↦ dilationOp hK x a` on `X × H` when `K` is jointly continuous in
the operator norm. -/
theorem continuous_dilationOp_uncurry (hK : K.PosSemidef)
    (hKcont : Continuous (Function.uncurry K)) :
    Continuous fun p : X × H ↦ dilationOp hK p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, a₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hind := continuous_inducedScalarKernel hKcont
  have hre : Continuous fun q : (X × H) × (X × H) ↦
      RCLike.re (inducedScalarKernel K q.1 q.2) :=
    RCLike.continuous_re.comp hind
  have hdiag_cont : Continuous fun p : X × H ↦ RCLike.re (inducedScalarKernel K p p) :=
    hre.comp (continuous_id.prodMk continuous_id)
  have hoff_cont : Continuous fun p : X × H ↦ RCLike.re (inducedScalarKernel K p (x₀, a₀)) :=
    hre.comp (continuous_id.prodMk continuous_const)
  have hdiag : Tendsto (fun p : X × H ↦ RCLike.re ⟪p.2, K p.1 p.1 p.2⟫_𝕜)
      (nhds (x₀, a₀)) (nhds (RCLike.re ⟪a₀, K x₀ x₀ a₀⟫_𝕜)) := by
    simpa only [inducedScalarKernel_def] using hdiag_cont.tendsto (x₀, a₀)
  have hoff : Tendsto (fun p : X × H ↦ RCLike.re ⟪p.2, K p.1 x₀ a₀⟫_𝕜)
      (nhds (x₀, a₀)) (nhds (RCLike.re ⟪a₀, K x₀ x₀ a₀⟫_𝕜)) := by
    simpa only [inducedScalarKernel_def] using hoff_cont.tendsto (x₀, a₀)
  have hsq : Tendsto (fun p : X × H ↦ ‖dilationOp hK p.1 p.2 - dilationOp hK x₀ a₀‖ ^ 2)
      (nhds (x₀, a₀)) (nhds 0) := by
    simp_rw [norm_dilationOp_sub_sq hK _ x₀ _ a₀]
    convert (hdiag.sub (hoff.const_mul 2)).add_const (RCLike.re ⟪a₀, K x₀ x₀ a₀⟫_𝕜) using 2
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- For a jointly operator-norm continuous positive semidefinite kernel `K` on a topological space
`X`, the dilation map `x ↦ dilationOp hK x a` is continuous for every fixed vector `a : H`. -/
theorem continuous_dilationOp_apply (hK : K.PosSemidef)
    (hKcont : Continuous (Function.uncurry K)) (a : H) :
    Continuous fun x : X ↦ dilationOp hK x a :=
  (continuous_dilationOp_uncurry hK hKcont).comp (continuous_id.prodMk continuous_const)

/-- Along any continuous path `s : Set.Icc (0 : ℝ) 1 → X`, the orbit
`t ↦ dilationOp hK (s t) a` in `InducedRKHS hK` is continuous for every `a : H`. -/
theorem continuous_dilationOp_comp_path {s : Set.Icc (0 : ℝ) 1 → X}
    (hK : K.PosSemidef) (hKcont : Continuous (Function.uncurry K))
    (hs : Continuous s) (a : H) :
    Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ dilationOp hK (s t) a :=
  (continuous_dilationOp_apply hK hKcont a).comp hs

/-- Strong continuity limit along a continuous unit-interval path `s : Set.Icc (0 : ℝ) 1 → X`:
`‖dilationOp hK (s t) a - dilationOp hK (s t₀) a‖ → 0` as `t → t₀`. -/
theorem tendsto_norm_dilationOp_path_sub_zero {s : Set.Icc (0 : ℝ) 1 → X}
    (hK : K.PosSemidef) (hKcont : Continuous (Function.uncurry K))
    (hs : Continuous s) (t₀ : Set.Icc (0 : ℝ) 1) (a : H) :
    Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ ‖dilationOp hK (s t) a - dilationOp hK (s t₀) a‖)
      (nhds t₀) (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_dilationOp_comp_path hK hKcont hs a).tendsto t₀)

end Complete

end StrongContinuity

/-- Complex specialization of strong path continuity from `IsOperatorPDKernel K` and joint
operator-norm continuity `Continuous (Function.uncurry K)`. -/
theorem continuous_dilationOp_comp_path_of_isOperatorPDKernel {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : X → X → (H →L[ℂ] H)} {s : Set.Icc (0 : ℝ) 1 → X}
    (hK : IsOperatorPDKernel K) (hKcont : Continuous (Function.uncurry K))
    (hs : Continuous s) (a : H) :
    Continuous fun t : Set.Icc (0 : ℝ) 1 ↦
      dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) (s t) a :=
  continuous_dilationOp_comp_path (isOperatorPDKernel_iff_posSemidef.mp hK) hKcont hs a

/-- Complex specialization of the strong continuity limit
`lim_{t → t₀} ‖V_{s(t)} a - V_{s(t₀)} a‖ = 0` along a continuous path `s : [0, 1] → X` for an
operator-valued positive definite kernel `IsOperatorPDKernel K`. -/
theorem tendsto_norm_dilationOp_path_sub_zero_of_isOperatorPDKernel {X H : Type*}
    [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : X → X → (H →L[ℂ] H)} {s : Set.Icc (0 : ℝ) 1 → X}
    (hK : IsOperatorPDKernel K) (hKcont : Continuous (Function.uncurry K))
    (hs : Continuous s) (t₀ : Set.Icc (0 : ℝ) 1) (a : H) :
    Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦
        ‖dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) (s t) a -
          dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) (s t₀) a‖)
      (nhds t₀) (nhds 0) :=
  tendsto_norm_dilationOp_path_sub_zero (isOperatorPDKernel_iff_posSemidef.mp hK) hKcont hs t₀ a

/-! ### 2. Product-Space Kernels, Counterexamples, and Direct-Sum Repairs -/

private theorem complex_inner_self_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (w : E) : (0 : ℂ) ≤ ⟪w, w⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  exact pow_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg w)) 2

section ProductKernel

section LiteralKernel

variable {𝕜 S H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Literal asymmetric scalar kernel `((s, a, b), (t, c, d)) ↦ ⟪b, K s t a⟫_𝕜` on `S × H₁ × H₂`
induced by a two-space operator family `K : S → S → (H₁ →L[𝕜] H₂)`. -/
def literalProductScalarKernel (K : S → S → (H₁ →L[𝕜] H₂)) (p q : S × H₁ × H₂) : 𝕜 :=
  ⟪p.2.2, K p.1 q.1 p.2.1⟫_𝕜

/-- Explicit unfolding of `literalProductScalarKernel` on triples `p, q : S × H₁ × H₂`. -/
theorem literalProductScalarKernel_def (K : S → S → (H₁ →L[𝕜] H₂)) (p q : S × H₁ × H₂) :
    literalProductScalarKernel K p q = ⟪p.2.2, K p.1 q.1 p.2.1⟫_𝕜 := by rfl

/-- Evaluation of `literalProductScalarKernel` on explicit triples `(s, a, b)` and `(t, c, d)`. -/
@[simp, grind =]
theorem literalProductScalarKernel_apply (K : S → S → (H₁ →L[𝕜] H₂))
    (s t : S) (a c : H₁) (b d : H₂) :
    literalProductScalarKernel K (s, a, b) (t, c, d) = ⟪b, K s t a⟫_𝕜 := by rfl

end LiteralKernel

/-- The constant identity operator kernel `(s, t) ↦ ContinuousLinearMap.id ℂ H` is operator
positive definite on every complex inner product space `H`. -/
theorem isOperatorPDKernel_const_id {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsOperatorPDKernel (fun _ _ : S ↦ ContinuousLinearMap.id ℂ H) := by
  rw [isOperatorPDKernel_iff]
  intro n _ a
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪a i, ContinuousLinearMap.id ℂ H (a j)⟫_ℂ) =
      ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
  rw [hsum]
  exact complex_inner_self_nonneg _

/-- Counterexample on `S = Unit` and `H₁ = H₂ = ℂ`: although `(s, t) ↦ id` satisfies
`IsOperatorPDKernel`, its `literalProductScalarKernel` is not positive semidefinite because its
diagonal value at `((), 1, -1)` equals `-1`. -/
theorem not_posSemidef_literalProductScalarKernel_id :
    ¬ Matrix.PosSemidef
      (literalProductScalarKernel (fun _ _ : Unit ↦ ContinuousLinearMap.id ℂ ℂ)) := by
  intro hpsd
  have hdiag := hpsd.diag_nonneg (i := ((), (1 : ℂ), (-1 : ℂ)))
  simp only [literalProductScalarKernel_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply',
    map_neg, map_one, mul_one, Complex.nonneg_iff, Complex.neg_re, Complex.one_re] at hdiag
  linarith [hdiag.1]

/-- Even replacing `a` by `c` in `((s, a, b), (t, c, d)) ↦ ⟪b, K s t c⟫_ℂ` fails to be positive
semidefinite for `K _ _ = id` on `Unit` and `ℂ`, since the diagonal value at `((), 1, -1)` is still
`-1`. -/
theorem not_posSemidef_crossProductScalarKernel_id :
    ¬ Matrix.PosSemidef
      (fun p q : Unit × ℂ × ℂ ↦ ⟪p.2.2, ContinuousLinearMap.id ℂ ℂ q.2.1⟫_ℂ) := by
  intro hpsd
  have hdiag := hpsd.diag_nonneg (i := ((), (1 : ℂ), (-1 : ℂ)))
  simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply', map_neg, map_one, mul_one,
    Complex.nonneg_iff, Complex.neg_re, Complex.one_re] at hdiag
  linarith [hdiag.1]

/-- No seminormed group `E` and map `V : ℂ × ℂ → E` can satisfy
`‖V (a, b)‖ ^ 2 = (⟪b, id a⟫_ℂ).re` for all `a, b : ℂ`, since `(a, b) = (1, -1)` forces the
right-hand side to be `-1`. -/
theorem not_exists_norm_sq_eq_literal_product_inner :
    ¬ ∃ (E : Type u) (_ : SeminormedAddCommGroup E) (V : ℂ × ℂ → E),
      ∀ a b : ℂ, ‖V (a, b)‖ ^ 2 = (⟪b, ContinuousLinearMap.id ℂ ℂ a⟫_ℂ).re := by
  rintro ⟨E, hE, V, hV⟩
  let _ := hE
  have h1 := hV 1 (-1)
  have hnonneg : 0 ≤ ‖V (1, -1)‖ ^ 2 := sq_nonneg _
  simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply', map_neg, map_one, mul_one,
    Complex.neg_re, Complex.one_re] at h1
  linarith

section GeneralProductRepair

variable {𝕜 S H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  {K : Matrix S S (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))}

/-- Squared norm of the dilation operator of a positive semidefinite kernel `K` on the Hilbert
direct sum `WithLp 2 (H₁ × H₂)`. -/
theorem norm_product_dilationOp_sq (hK : K.PosSemidef) (s : S) (a : H₁) (b : H₂) :
    ‖dilationOp hK s (WithLp.toLp 2 (a, b))‖ ^ 2 =
      RCLike.re ⟪WithLp.toLp 2 (a, b), K s s (WithLp.toLp 2 (a, b))⟫_𝕜 :=
  norm_dilationOp_sq hK s (WithLp.toLp 2 (a, b))

/-- Coordinate expansion of `‖dilationOp hK s (WithLp.toLp 2 (a, b))‖ ^ 2` on
`WithLp 2 (H₁ × H₂)`. -/
theorem norm_product_dilationOp_sq_coord (hK : K.PosSemidef) (s : S) (a : H₁) (b : H₂) :
    ‖dilationOp hK s (WithLp.toLp 2 (a, b))‖ ^ 2 =
      RCLike.re (⟪a, (K s s (WithLp.toLp 2 (a, b))).fst⟫_𝕜 +
        ⟪b, (K s s (WithLp.toLp 2 (a, b))).snd⟫_𝕜) := by
  rw [norm_product_dilationOp_sq, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  rfl

/-- Adjoint action `(dilationOp hK s).adjoint` on canonical induced sections over the Hilbert
direct sum `WithLp 2 (H₁ × H₂)`. -/
theorem adjoint_product_dilationOp_inducedSection (hK : K.PosSemidef)
    (s t : S) (c : H₁) (d : H₂) :
    (dilationOp hK s).adjoint (inducedSection hK t (WithLp.toLp 2 (c, d))) =
      K s t (WithLp.toLp 2 (c, d)) :=
  adjoint_dilationOp_inducedSection hK s t (WithLp.toLp 2 (c, d))

end GeneralProductRepair

section DirectSumRepair

variable {𝕜 S H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Block direct-sum operator kernel `(s, t) ↦ K₁ s t ⊕ id_{H₂}` on `WithLp 2 (H₁ × H₂)` sending
`WithLp.toLp 2 (c, d)` to `WithLp.toLp 2 (K₁ s t c, d)`. -/
noncomputable def directSumOpKernel (K₁ : Matrix S S (H₁ →L[𝕜] H₁)) :
    Matrix S S (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :=
  Matrix.of fun s t ↦
    (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap ∘L
      ((K₁ s t ∘L WithLp.fstL 2 𝕜 H₁ H₂).prod (WithLp.sndL 2 𝕜 H₁ H₂))

/-- Explicit unfolding of `directSumOpKernel`. -/
theorem directSumOpKernel_def (K₁ : Matrix S S (H₁ →L[𝕜] H₁)) (s t : S) :
    directSumOpKernel (H₂ := H₂) K₁ s t =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap ∘L
        ((K₁ s t ∘L WithLp.fstL 2 𝕜 H₁ H₂).prod (WithLp.sndL 2 𝕜 H₁ H₂)) := by rfl

/-- Evaluation of `directSumOpKernel` on `WithLp.toLp 2 (c, d)` gives
`WithLp.toLp 2 (K₁ s t c, d)`. -/
@[simp, grind =]
theorem directSumOpKernel_apply (K₁ : Matrix S S (H₁ →L[𝕜] H₁)) (s t : S) (c : H₁) (d : H₂) :
    directSumOpKernel (H₂ := H₂) K₁ s t (WithLp.toLp 2 (c, d)) =
      WithLp.toLp 2 (K₁ s t c, d) := by rfl

private theorem directSumOpKernel_apply_elem (K₁ : Matrix S S (H₁ →L[𝕜] H₁))
    (s t : S) (x : WithLp 2 (H₁ × H₂)) :
    directSumOpKernel (H₂ := H₂) K₁ s t x = WithLp.toLp 2 (K₁ s t x.fst, x.snd) := by rfl

/-- Induced scalar kernel of `directSumOpKernel K₁`:
`⟪(a, b), (K₁ s t c, d)⟫ = ⟪a, K₁ s t c⟫_𝕜 + ⟪b, d⟫_𝕜`. -/
theorem inducedScalarKernel_directSumOpKernel (K₁ : Matrix S S (H₁ →L[𝕜] H₁))
    (s t : S) (a c : H₁) (b d : H₂) :
    inducedScalarKernel (directSumOpKernel (H₂ := H₂) K₁)
        (s, WithLp.toLp 2 (a, b)) (t, WithLp.toLp 2 (c, d)) =
      ⟪a, K₁ s t c⟫_𝕜 + ⟪b, d⟫_𝕜 := by
  rw [inducedScalarKernel_apply, directSumOpKernel_apply, WithLp.prod_inner_apply]

section Complete

variable [CompleteSpace H₁] [CompleteSpace H₂] {K₁ : Matrix S S (H₁ →L[𝕜] H₁)}

/-- If `K₁ : Matrix S S (H₁ →L[𝕜] H₁)` is positive semidefinite, then the block direct-sum kernel
`directSumOpKernel K₁` on `WithLp 2 (H₁ × H₂)` is positive semidefinite. -/
theorem posSemidef_directSumOpKernel (hK₁ : K₁.PosSemidef) :
    (directSumOpKernel (H₂ := H₂) K₁).PosSemidef := by
  rw [posSemidef_iff_isHermitian_and_fin_sum]
  obtain ⟨hHerm₁, hfin₁⟩ := posSemidef_iff_isHermitian_and_fin_sum.mp hK₁
  refine ⟨?_, fun n s v ↦ ?_⟩
  · ext s t x
    rw [Matrix.conjTranspose_apply, star_eq_adjoint]
    refine ext_inner_left 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, directSumOpKernel_apply_elem,
      directSumOpKernel_apply_elem, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
    have hadj : (K₁ t s).adjoint = K₁ s t := hHerm₁.apply s t
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  · have hterm (i j : Fin n) :
        ⟪v i, directSumOpKernel (H₂ := H₂) K₁ (s i) (s j) (v j)⟫_𝕜 =
          ⟪(v i).fst, K₁ (s i) (s j) (v j).fst⟫_𝕜 + ⟪(v i).snd, (v j).snd⟫_𝕜 := by
      rw [directSumOpKernel_apply_elem, WithLp.prod_inner_apply]
      rfl
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [map_add]
    have hsnd : (∑ i : Fin n, ∑ j : Fin n, ⟪(v i).snd, (v j).snd⟫_𝕜) =
        ⟪∑ i : Fin n, (v i).snd, ∑ j : Fin n, (v j).snd⟫_𝕜 := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
    rw [hsnd, inner_self_eq_norm_sq (𝕜 := 𝕜)]
    exact add_nonneg (hfin₁ n s fun i ↦ (v i).fst) (sq_nonneg _)

/-- Squared dilation norm for `directSumOpKernel K₁`:
`‖V_s(a, b)‖ ^ 2 = re ⟪a, K₁ s s a⟫_𝕜 + ‖b‖ ^ 2`. -/
theorem norm_dilationOp_directSumOpKernel_sq (hK₁ : K₁.PosSemidef) (s : S) (a : H₁) (b : H₂) :
    ‖dilationOp (posSemidef_directSumOpKernel (H₂ := H₂) hK₁) s (WithLp.toLp 2 (a, b))‖ ^ 2 =
      RCLike.re ⟪a, K₁ s s a⟫_𝕜 + ‖b‖ ^ 2 := by
  rw [norm_dilationOp_sq, directSumOpKernel_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    map_add, inner_self_eq_norm_sq (𝕜 := 𝕜)]

/-- Adjoint formula for `directSumOpKernel K₁`:
`V_s^* \tilde{K}(·, (t, (c, d))) = (K₁ s t c, d)`. -/
theorem adjoint_dilationOp_directSumOpKernel_inducedSection (hK₁ : K₁.PosSemidef)
    (s t : S) (c : H₁) (d : H₂) :
    (dilationOp (posSemidef_directSumOpKernel (H₂ := H₂) hK₁) s).adjoint
        (inducedSection (posSemidef_directSumOpKernel (H₂ := H₂) hK₁) t (WithLp.toLp 2 (c, d))) =
      WithLp.toLp 2 (K₁ s t c, d) := by
  rw [adjoint_dilationOp_inducedSection, directSumOpKernel_apply]

end Complete

end DirectSumRepair

end ProductKernel

/-! ### 3. Operator-Matrix Kernel Specialization on $H^n$ -/

section MatrixValuedSpecialization

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Coordinatewise inner-product expansion of `inducedScalarKernel K` for an operator-valued kernel
`K` acting on the $n$-fold Hilbert direct sum `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem inducedScalarKernel_piLp {n : ℕ}
    (K : Matrix S S (PiLp 2 (fun _ : Fin n ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin n ↦ H)))
    (s t : S) (a b : PiLp 2 (fun _ : Fin n ↦ H)) :
    inducedScalarKernel K (s, a) (t, b) = ∑ i : Fin n, ⟪a i, K s t b i⟫_𝕜 := by
  rw [inducedScalarKernel_apply, PiLp.inner_apply]

section Complete

variable [CompleteSpace H] {n : ℕ}
  {K : Matrix S S (PiLp 2 (fun _ : Fin n ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin n ↦ H))}

/-- Coordinatewise finite-sum characterization of `K.PosSemidef` on `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem posSemidef_piLp_iff_fin_sum :
    K.PosSemidef ↔ K.IsHermitian ∧
      ∀ (m : ℕ) (s : Fin m → S) (a : Fin m → PiLp 2 (fun _ : Fin n ↦ H)),
        0 ≤ RCLike.re
          (∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin n, ⟪a p i, K (s p) (s q) (a q) i⟫_𝕜) := by
  rw [posSemidef_iff_isHermitian_and_fin_sum]
  simp_rw [PiLp.inner_apply]

/-- Pointwise evaluation of the dilation operator on `PiLp 2 (fun _ : Fin n ↦ H)` expanded in
coordinates. -/
theorem dilationOp_piLp_eval (hK : K.PosSemidef)
    (s t : S) (a b : PiLp 2 (fun _ : Fin n ↦ H)) :
    dilationOp hK s a (t, b) = ∑ i : Fin n, ⟪b i, K t s a i⟫_𝕜 := by
  rw [dilationOp_eval, PiLp.inner_apply]

/-- Kolmogorov–Aronszajn operator factorization `(V_s)^* ∘L V_t = K s t` on the $n$-fold Hilbert
direct sum `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem adjoint_dilationOp_comp_dilationOp_piLp (hK : K.PosSemidef) (s t : S) :
    (dilationOp hK s).adjoint ∘L dilationOp hK t = K s t :=
  adjoint_dilationOp_comp_dilationOp hK s t

/-- Under diagonal normalization `∀ s, K s s = 1` on `PiLp 2 (fun _ : Fin n ↦ H)`, each dilation
operator `dilationOp hK s` is norm-preserving and isometric, and each `rkhsCovarianceOp hK s` is a
self-adjoint idempotent projection. -/
theorem isometry_and_projection_piLp_of_diag_eq_one (hK : K.PosSemidef)
    (hI : ∀ s, K s s = 1) (s : S) :
    (∀ a : PiLp 2 (fun _ : Fin n ↦ H), ‖dilationOp hK s a‖ = ‖a‖) ∧
      Isometry (dilationOp hK s) ∧
      IsSelfAdjoint (rkhsCovarianceOp hK s) ∧
      IsIdempotentElem (rkhsCovarianceOp hK s) :=
  ⟨norm_dilationOp_of_diag_eq_one hK hI s,
    isometry_dilationOp_of_diag_eq_one hK hI s,
    isSelfAdjoint_rkhsCovarianceOp hK s,
    isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one hK hI s⟩

end Complete

end MatrixValuedSpecialization

/-- Complex specialization of the normalized $H^n$ operator-matrix dilation and projection
properties from `IsOperatorPDKernel K`. -/
theorem isometry_and_projection_piLp_of_isOperatorPDKernel {S H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {K : S → S → (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H))}
    (hK : IsOperatorPDKernel K) (hI : ∀ s, K s s = 1) (s : S) :
    (∀ a : PiLp 2 (fun _ : Fin n ↦ H),
        ‖dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) s a‖ = ‖a‖) ∧
      Isometry (dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) ∧
      IsSelfAdjoint (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) ∧
      IsIdempotentElem (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) :=
  isometry_and_projection_piLp_of_diag_eq_one (isOperatorPDKernel_iff_posSemidef.mp hK) hI s

/-! ### 4. Characterization of Covariance Operators -/

section CovarianceCharacterization

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

/-- Inner-product intertwining identity `⟪Σ_s a, b⟫_𝕜 = ⟪V_s a, V_s b⟫_𝕜` between `covarianceOp`
and `dilationOp`. -/
theorem inner_covarianceOp_eq_inner_dilationOp (hK : K.PosSemidef) (s : S) (a b : H) :
    ⟪covarianceOp K s a, b⟫_𝕜 = ⟪dilationOp hK s a, dilationOp hK s b⟫_𝕜 := by
  have hadj : (covarianceOp K s).adjoint = covarianceOp K s :=
    star_eq_adjoint (covarianceOp K s) ▸ (isSelfAdjoint_covarianceOp hK s).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj, covarianceOp_apply, inner_dilationOp]

/-- Quadratic form identity `⟪Σ_s a, a⟫_𝕜 = (‖V_s a‖ : 𝕜) ^ 2` in `𝕜`. -/
theorem inner_covarianceOp_self_eq_norm_dilationOp_sq (hK : K.PosSemidef) (s : S) (a : H) :
    ⟪covarianceOp K s a, a⟫_𝕜 = (‖dilationOp hK s a‖ : 𝕜) ^ 2 := by
  rw [inner_covarianceOp_eq_inner_dilationOp hK s a a, inner_self_eq_norm_sq_to_K]

/-- Real-part quadratic form identity `re ⟪Σ_s a, a⟫_𝕜 = ‖V_s a‖ ^ 2`. -/
theorem re_inner_covarianceOp_self_eq_norm_dilationOp_sq (hK : K.PosSemidef) (s : S) (a : H) :
    RCLike.re ⟪covarianceOp K s a, a⟫_𝕜 = ‖dilationOp hK s a‖ ^ 2 := by
  rw [inner_covarianceOp_eq_inner_dilationOp hK s a a, inner_self_eq_norm_sq (𝕜 := 𝕜)]

/-- Pointwise normalization `K s s = 1` makes `dilationOp hK s` norm-preserving. -/
theorem norm_dilationOp_of_apply_eq_one (hK : K.PosSemidef) {s : S} (hs : K s s = 1) (a : H) :
    ‖dilationOp hK s a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_dilationOp_sq, hs, one_apply_eq_self, inner_self_eq_norm_sq (𝕜 := 𝕜)]

/-- Pointwise normalization `K s s = 1` makes `dilationOp hK s` an isometry `H → InducedRKHS hK`. -/
theorem isometry_dilationOp_of_apply_eq_one (hK : K.PosSemidef) {s : S} (hs : K s s = 1) :
    Isometry (dilationOp hK s) :=
  AddMonoidHomClass.isometry_of_norm (dilationOp hK s) (norm_dilationOp_of_apply_eq_one hK hs)

/-- Five-part structural characterization of the diagonal covariance operators `covarianceOp K s`
and reproducing-kernel covariance operators `rkhsCovarianceOp hK s`:
1. `covarianceOp K s` is self-adjoint and positive;
2. `rkhsCovarianceOp hK s` maps `inducedSection hK t b` to `inducedSection hK s (K s t b)`;
3. `⟪covarianceOp K s a, b⟫_𝕜 = ⟪dilationOp hK s a, dilationOp hK s b⟫_𝕜`;
4. `covarianceOp K s = (dilationOp hK s).adjoint ∘L dilationOp hK s`;
5. `dilationOp hK s` is isometric whenever `K s s = 1`, and
   `⟪covarianceOp K s a, a⟫_𝕜 = (‖dilationOp hK s a‖ : 𝕜) ^ 2`. -/
theorem covariance_operators_characterization (hK : K.PosSemidef) :
    (∀ s : S, IsSelfAdjoint (covarianceOp K s) ∧ (covarianceOp K s).IsPositive) ∧
      (∀ s t : S, ∀ b : H,
        rkhsCovarianceOp hK s (inducedSection hK t b) = inducedSection hK s (K s t b)) ∧
      (∀ s : S, ∀ a b : H,
        ⟪covarianceOp K s a, b⟫_𝕜 = ⟪dilationOp hK s a, dilationOp hK s b⟫_𝕜) ∧
      (∀ s : S, covarianceOp K s = (dilationOp hK s).adjoint ∘L dilationOp hK s) ∧
      ((∀ s : S, K s s = 1 → Isometry (dilationOp hK s)) ∧
        ∀ s : S, ∀ a : H, ⟪covarianceOp K s a, a⟫_𝕜 = (‖dilationOp hK s a‖ : 𝕜) ^ 2) :=
  ⟨fun s ↦ ⟨isSelfAdjoint_covarianceOp hK s, isPositive_covarianceOp hK s⟩,
    rkhsCovarianceOp_inducedSection hK, inner_covarianceOp_eq_inner_dilationOp hK,
    covarianceOp_eq_adjoint_dilationOp_comp_dilationOp hK,
    ⟨fun _ hs ↦ isometry_dilationOp_of_apply_eq_one hK hs,
      inner_covarianceOp_self_eq_norm_dilationOp_sq hK⟩⟩

end CovarianceCharacterization

/-- Complex specialization of the five-part covariance operator characterization from
`IsOperatorPDKernel K`. -/
theorem covariance_operators_characterization_of_isOperatorPDKernel {S H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : S → S → (H →L[ℂ] H)} (hK : IsOperatorPDKernel K) :
    let hKp := isOperatorPDKernel_iff_posSemidef.mp hK
    (∀ s : S, IsSelfAdjoint (covarianceOp K s) ∧ (covarianceOp K s).IsPositive) ∧
      (∀ s t : S, ∀ b : H,
        rkhsCovarianceOp hKp s (inducedSection hKp t b) = inducedSection hKp s (K s t b)) ∧
      (∀ s : S, ∀ a b : H,
        ⟪covarianceOp K s a, b⟫_ℂ = ⟪dilationOp hKp s a, dilationOp hKp s b⟫_ℂ) ∧
      (∀ s : S, covarianceOp K s = (dilationOp hKp s).adjoint ∘L dilationOp hKp s) ∧
      ((∀ s : S, K s s = 1 → Isometry (dilationOp hKp s)) ∧
        ∀ s : S, ∀ a : H, ⟪covarianceOp K s a, a⟫_ℂ = (‖dilationOp hKp s a‖ : ℂ) ^ 2) :=
  covariance_operators_characterization (isOperatorPDKernel_iff_posSemidef.mp hK)

/-! ### 5. Normalized Projection Corollary, Sharp Norm Bounds, and Counterexample -/

section ProjectionAndNormBounds

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

/-- Under diagonal normalization `∀ s, K s s = 1`, each `dilationOp hK s` preserves norms and each
`rkhsCovarianceOp hK s = V_s ∘L V_s^*` is idempotent and self-adjoint. -/
theorem normalized_covariance_projection_corollary (hK : K.PosSemidef)
    (hI : ∀ s, K s s = 1) (s : S) :
    (∀ a : H, ‖dilationOp hK s a‖ = ‖a‖) ∧
      rkhsCovarianceOp hK s ∘L rkhsCovarianceOp hK s = rkhsCovarianceOp hK s ∧
      (rkhsCovarianceOp hK s).adjoint = rkhsCovarianceOp hK s :=
  ⟨norm_dilationOp_of_diag_eq_one hK hI s,
    isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one hK hI s,
    by simpa only [star_eq_adjoint] using (isSelfAdjoint_rkhsCovarianceOp hK s).star_eq⟩

/-- Inner-product identity `⟪f, V_s V_s^* f⟫_𝕜 = (‖V_s^* f‖ : 𝕜) ^ 2` on `InducedRKHS hK`. -/
theorem inner_rkhsCovarianceOp_self_eq_norm_adjoint_sq (hK : K.PosSemidef)
    (s : S) (f : InducedRKHS hK) :
    ⟪f, rkhsCovarianceOp hK s f⟫_𝕜 = (‖(dilationOp hK s).adjoint f‖ : 𝕜) ^ 2 := by
  rw [rkhsCovarianceOp_apply, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]

/-- Real-part identity `re ⟪f, V_s V_s^* f⟫_𝕜 = ‖V_s^* f‖ ^ 2` on `InducedRKHS hK`. -/
theorem re_inner_rkhsCovarianceOp_self_eq_norm_adjoint_sq (hK : K.PosSemidef)
    (s : S) (f : InducedRKHS hK) :
    RCLike.re ⟪f, rkhsCovarianceOp hK s f⟫_𝕜 = ‖(dilationOp hK s).adjoint f‖ ^ 2 := by
  rw [rkhsCovarianceOp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq (𝕜 := 𝕜)]

/-- Sharp adjoint norm bound `‖(dilationOp hK s).adjoint f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2`
for every positive semidefinite kernel `K` and `f : InducedRKHS hK`. -/
theorem norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp (hK : K.PosSemidef)
    (s : S) (f : InducedRKHS hK) :
    ‖(dilationOp hK s).adjoint f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2 := by
  rw [← re_inner_rkhsCovarianceOp_self_eq_norm_adjoint_sq hK s f]
  calc RCLike.re ⟪f, rkhsCovarianceOp hK s f⟫_𝕜
      ≤ ‖⟪f, rkhsCovarianceOp hK s f⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖rkhsCovarianceOp hK s f‖ := norm_inner_le_norm f (rkhsCovarianceOp hK s f)
    _ ≤ ‖f‖ * (‖rkhsCovarianceOp hK s‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((rkhsCovarianceOp hK s).le_opNorm f) (norm_nonneg f)
    _ = ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2 := by ring

/-- Squared operator norm bound
`‖rkhsCovarianceOp hK s f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ ^ 2 * ‖f‖ ^ 2` on `InducedRKHS hK`. -/
theorem norm_rkhsCovarianceOp_apply_sq_le (hK : K.PosSemidef) (s : S) (f : InducedRKHS hK) :
    ‖rkhsCovarianceOp hK s f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ ^ 2 * ‖f‖ ^ 2 := by
  calc ‖rkhsCovarianceOp hK s f‖ ^ 2
      ≤ (‖rkhsCovarianceOp hK s‖ * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((rkhsCovarianceOp hK s).le_opNorm f) 2
    _ = ‖rkhsCovarianceOp hK s‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2

/-- Under diagonal normalization `∀ s, K s s = 1`, the projection image satisfies
`‖rkhsCovarianceOp hK s f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2`. -/
theorem norm_rkhsCovarianceOp_apply_sq_le_of_diag_eq_one (hK : K.PosSemidef)
    (hI : ∀ s, K s s = 1) (s : S) (f : InducedRKHS hK) :
    ‖rkhsCovarianceOp hK s f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2 := by
  rw [rkhsCovarianceOp_apply, norm_dilationOp_of_diag_eq_one hK hI s]
  exact norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp hK s f

/-- Sharp dilation norm bound `‖dilationOp hK s a‖ ^ 2 ≤ ‖covarianceOp K s‖ * ‖a‖ ^ 2` in terms of
the diagonal covariance operator norm. -/
theorem norm_dilationOp_sq_le_opNorm_covarianceOp (hK : K.PosSemidef) (s : S) (a : H) :
    ‖dilationOp hK s a‖ ^ 2 ≤ ‖covarianceOp K s‖ * ‖a‖ ^ 2 := by
  rw [norm_dilationOp_sq, ← covarianceOp_apply]
  calc RCLike.re ⟪a, covarianceOp K s a⟫_𝕜
      ≤ ‖⟪a, covarianceOp K s a⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖a‖ * ‖covarianceOp K s a‖ := norm_inner_le_norm a (covarianceOp K s a)
    _ ≤ ‖a‖ * (‖covarianceOp K s‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left ((covarianceOp K s).le_opNorm a) (norm_nonneg a)
    _ = ‖covarianceOp K s‖ * ‖a‖ ^ 2 := by ring

end ProjectionAndNormBounds

/-- Complex specialization of the normalized covariance projection corollary from
`IsOperatorPDKernel K`. -/
theorem normalized_covariance_projection_corollary_of_isOperatorPDKernel {S H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : S → S → (H →L[ℂ] H)} (hK : IsOperatorPDKernel K) (hI : ∀ s, K s s = 1) (s : S) :
    let hKp := isOperatorPDKernel_iff_posSemidef.mp hK
    (∀ a : H, ‖dilationOp hKp s a‖ = ‖a‖) ∧
      rkhsCovarianceOp hKp s ∘L rkhsCovarianceOp hKp s = rkhsCovarianceOp hKp s ∧
      (rkhsCovarianceOp hKp s).adjoint = rkhsCovarianceOp hKp s :=
  normalized_covariance_projection_corollary (isOperatorPDKernel_iff_posSemidef.mp hK) hI s

section KroneckerCounterexample

/-- Normalized Kronecker delta operator kernel on `Fin 2` and `ℂ`:
`kroneckerIdKernel s t = 1` when `s = t` and `0` otherwise. -/
noncomputable def kroneckerIdKernel : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun s t ↦ if s = t then 1 else 0

/-- Explicit unfolding of `kroneckerIdKernel`. -/
theorem kroneckerIdKernel_def (s t : Fin 2) :
    kroneckerIdKernel s t = if s = t then 1 else 0 := by rfl

/-- Evaluation of `kroneckerIdKernel s t` as `if s = t then 1 else 0`. -/
@[simp, grind =]
theorem kroneckerIdKernel_apply (s t : Fin 2) :
    kroneckerIdKernel s t = if s = t then 1 else 0 := by rfl

/-- Diagonal normalization of `kroneckerIdKernel`: `kroneckerIdKernel s s = 1`. -/
theorem kroneckerIdKernel_diag (s : Fin 2) : kroneckerIdKernel s s = 1 := by simp

/-- `kroneckerIdKernel` satisfies `IsOperatorPDKernel` on `Fin 2` and `ℂ`. -/
theorem isOperatorPDKernel_kroneckerIdKernel :
    IsOperatorPDKernel (fun s t ↦ kroneckerIdKernel s t) := by
  rw [isOperatorPDKernel_iff]
  intro n s a
  have hterm (i j : Fin n) :
      ⟪a i, kroneckerIdKernel (s i) (s j) (a j)⟫_ℂ =
        ∑ k : Fin 2, ⟪if s i = k then a i else 0, if s j = k then a j else 0⟫_ℂ := by
    rw [kroneckerIdKernel_apply]
    generalize s i = x
    generalize s j = y
    fin_cases x <;> fin_cases y <;> simp
  simp_rw [hterm]
  refine le_of_le_of_eq
    (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      complex_inner_self_nonneg (∑ i : Fin n, if s i = k then a i else 0)) ?_
  calc (∑ k : Fin 2, ⟪∑ i : Fin n, if s i = k then a i else 0,
          ∑ j : Fin n, if s j = k then a j else 0⟫_ℂ)
      = ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          ⟪if s i = k then a i else 0, if s j = k then a j else 0⟫_ℂ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    _ = ∑ i : Fin n, ∑ k : Fin 2, ∑ j : Fin n,
          ⟪if s i = k then a i else 0, if s j = k then a j else 0⟫_ℂ := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2,
          ⟪if s i = k then a i else 0, if s j = k then a j else 0⟫_ℂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- `kroneckerIdKernel` is positive semidefinite as an operator-valued matrix. -/
theorem posSemidef_kroneckerIdKernel : kroneckerIdKernel.PosSemidef :=
  isOperatorPDKernel_iff_posSemidef.mp isOperatorPDKernel_kroneckerIdKernel

/-- Counterexample to bounding `‖f‖ ^ 2` above by `‖V_s V_s^*‖ * ‖V_s^* f‖ ^ 2` on normalized
positive definite kernels: for `kroneckerIdKernel` on `Fin 2` and `f = V_1(1)`, `‖f‖ ^ 2 = 1`
whereas `(V_0)^* f = 0`, so `‖V_0 V_0^*‖ * ‖(V_0)^* f‖ ^ 2 = 0 < 1`. -/
theorem exists_norm_sq_gt_opNorm_rkhsCovarianceOp_mul_adjoint_sq :
    ∃ f : InducedRKHS posSemidef_kroneckerIdKernel,
      ‖f‖ ^ 2 = 1 ∧
      ‖rkhsCovarianceOp posSemidef_kroneckerIdKernel 0‖ *
        ‖(dilationOp posSemidef_kroneckerIdKernel 0).adjoint f‖ ^ 2 = 0 ∧
      ¬ (‖f‖ ^ 2 ≤
        ‖rkhsCovarianceOp posSemidef_kroneckerIdKernel 0‖ *
          ‖(dilationOp posSemidef_kroneckerIdKernel 0).adjoint f‖ ^ 2) := by
  let hK := posSemidef_kroneckerIdKernel
  have hnorm : ‖dilationOp hK 1 (1 : ℂ)‖ ^ 2 = 1 := by
    rw [norm_dilationOp_sq, kroneckerIdKernel_diag 1, one_apply_eq_self]
    simp
  have hadj : (dilationOp hK 0).adjoint (dilationOp hK 1 1) = 0 := by
    rw [adjoint_dilationOp_dilationOp]
    simp [kroneckerIdKernel_apply]
  refine ⟨dilationOp hK 1 1, hnorm, ?_, ?_⟩
  · rw [hadj, norm_zero, sq, mul_zero, mul_zero]
  · rw [hnorm, hadj, norm_zero]
    norm_num

end KroneckerCounterexample

/-! ### 6. One-Dimensional Gaussian Kernel Example -/

section GaussianExample

/-- One-dimensional Gaussian (squared-exponential) scalar kernel
`K(s, t) = σ ^ 2 * exp (-(s - t) ^ 2 / (2 * ℓ ^ 2))` on `ℝ`. -/
noncomputable def gaussianScalarKernel (σ ℓ : ℝ) (s t : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-(s - t) ^ 2 / (2 * ℓ ^ 2))

/-- Explicit formula for `gaussianScalarKernel`. -/
theorem gaussianScalarKernel_def (σ ℓ s t : ℝ) :
    gaussianScalarKernel σ ℓ s t = σ ^ 2 * Real.exp (-(s - t) ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Diagonal evaluation `gaussianScalarKernel σ ℓ s s = σ ^ 2`. -/
@[simp, grind =]
theorem gaussianScalarKernel_self (σ ℓ s : ℝ) :
    gaussianScalarKernel σ ℓ s s = σ ^ 2 := by simp [gaussianScalarKernel]

/-- Symmetry `gaussianScalarKernel σ ℓ s t = gaussianScalarKernel σ ℓ t s`. -/
theorem gaussianScalarKernel_symm (σ ℓ s t : ℝ) :
    gaussianScalarKernel σ ℓ s t = gaussianScalarKernel σ ℓ t s := by
  rw [gaussianScalarKernel_def, gaussianScalarKernel_def]; congr 2; ring

/-- For positive variance `0 < σ ^ 2`, `gaussianScalarKernel σ ℓ s t` is strictly positive. -/
theorem gaussianScalarKernel_pos {σ : ℝ} (hσ : 0 < σ ^ 2) (ℓ s t : ℝ) :
    0 < gaussianScalarKernel σ ℓ s t :=
  mul_pos hσ (Real.exp_pos _)

/-- One-dimensional Gaussian kernel regarded as an operator-valued kernel `Matrix ℝ ℝ (ℝ →L[ℝ] ℝ)`
acting by scalar multiplication on `H = ℝ`. -/
noncomputable def gaussianOpKernel (σ ℓ : ℝ) : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator (gaussianScalarKernel σ ℓ)

/-- Explicit unfolding of `gaussianOpKernel` via `TauCeti.positiveDefiniteKernelOperator`. -/
theorem gaussianOpKernel_def (σ ℓ : ℝ) :
    gaussianOpKernel σ ℓ = TauCeti.positiveDefiniteKernelOperator (gaussianScalarKernel σ ℓ) := by
  rfl

/-- Action of `gaussianOpKernel σ ℓ s t` on `a : ℝ`. -/
@[simp, grind =]
theorem gaussianOpKernel_apply (σ ℓ s t a : ℝ) :
    gaussianOpKernel σ ℓ s t a = gaussianScalarKernel σ ℓ s t * a := by
  rw [gaussianOpKernel_def, TauCeti.positiveDefiniteKernelOperator_apply]

/-- For variance `0 < σ ^ 2` and length scale `0 < ℓ`, the Gaussian scalar kernel
`gaussianScalarKernel σ ℓ` is positive semidefinite on `ℝ`. -/
theorem posSemidef_gaussianScalarKernel {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ) :
    Matrix.PosSemidef (gaussianScalarKernel σ ℓ) := by
  have hconst : Matrix.PosSemidef (fun _ _ : ℝ ↦ σ ^ 2) :=
    TauCeti.posSemidef_const_of_nonneg hσ.le
  have hdiagFactor : Matrix.PosSemidef
      (fun s t : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2)) * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))) := by
    simpa only [star_trivial] using
      TauCeti.posSemidef_rankOne (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2)))
  have hcross : Matrix.PosSemidef (fun s t : ℝ ↦ Real.exp ((s / ℓ) * (t / ℓ))) := by
    have hlin : Matrix.PosSemidef (fun s t : ℝ ↦ (s / ℓ) * (t / ℓ)) := by
      simpa only [star_trivial] using TauCeti.posSemidef_rankOne (fun s : ℝ ↦ s / ℓ)
    exact hlin.real_exp
  have hprod := (hconst.hadamard hdiagFactor).hadamard hcross
  have heq :
      Matrix.hadamard
        (Matrix.hadamard (fun _ _ : ℝ ↦ σ ^ 2)
          (fun s t : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2)) * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))))
        (fun s t : ℝ ↦ Real.exp ((s / ℓ) * (t / ℓ))) =
      gaussianScalarKernel σ ℓ := by
    funext s t
    change (σ ^ 2 * (Real.exp (-s ^ 2 / (2 * ℓ ^ 2)) * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)))) *
        Real.exp ((s / ℓ) * (t / ℓ)) =
      σ ^ 2 * Real.exp (-(s - t) ^ 2 / (2 * ℓ ^ 2))
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have hℓ0 : ℓ ≠ 0 := hℓ.ne'
    field_simp
    ring
  rwa [heq] at hprod

/-- For variance `0 < σ ^ 2` and length scale `0 < ℓ`, the Gaussian operator kernel
`gaussianOpKernel σ ℓ` on `H = ℝ` is positive semidefinite. -/
theorem posSemidef_gaussianOpKernel {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ) :
    (gaussianOpKernel σ ℓ).PosSemidef := by
  rw [gaussianOpKernel_def]
  exact TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianScalarKernel hσ hℓ)

/-- Pointwise evaluation of a finite linear combination of Gaussian kernel sections in
`ScalarRKHS (posSemidef_gaussianScalarKernel hσ hℓ)`. -/
theorem eval_sum_gaussian_scalarSection {ι : Type*} {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ)
    (I : Finset ι) (α s : ι → ℝ) (x : ℝ) :
    (∑ i ∈ I, α i • scalarSection (posSemidef_gaussianScalarKernel hσ hℓ) (s i)) x =
      ∑ i ∈ I, α i * gaussianScalarKernel σ ℓ x (s i) := by
  rw [reproducing_scalarSection, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, inner_scalarSection]

/-- Pointwise evaluation of `dilationOp (posSemidef_gaussianOpKernel hσ hℓ) s a` at `(x, 1)`
recovers `σ ^ 2 * a * exp (-(x - s) ^ 2 / (2 * ℓ ^ 2))`. -/
theorem dilationOp_gaussianOpKernel_eval {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ) (s a x : ℝ) :
    dilationOp (posSemidef_gaussianOpKernel hσ hℓ) s a (x, 1) =
      σ ^ 2 * a * Real.exp (-(x - s) ^ 2 / (2 * ℓ ^ 2)) := by
  rw [dilationOp_eval, gaussianOpKernel_apply, gaussianScalarKernel_def, RCLike.inner_apply']
  simp only [conj_trivial]
  ring

/-- Self-adjointness of the RKHS covariance operator for `gaussianOpKernel`. -/
theorem adjoint_rkhsCovarianceOp_gaussianOpKernel {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ) (s : ℝ) :
    (rkhsCovarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s).adjoint =
      rkhsCovarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s := by
  simpa only [star_eq_adjoint] using
    (isSelfAdjoint_rkhsCovarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s).star_eq

/-- Positive semidefiniteness `0 ≤ ⟪f, rkhsCovarianceOp ... s f⟫_ℝ` for `gaussianOpKernel`. -/
theorem inner_rkhsCovarianceOp_gaussianOpKernel_nonneg {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ)
    (s : ℝ) (f : InducedRKHS (posSemidef_gaussianOpKernel hσ hℓ)) :
    0 ≤ ⟪f, rkhsCovarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s f⟫_ℝ := by
  have hre := re_inner_rkhsCovarianceOp_self_eq_norm_adjoint_sq
    (posSemidef_gaussianOpKernel hσ hℓ) s f
  rw [RCLike.re_to_real] at hre
  rw [hre]
  exact sq_nonneg _

/-- When `σ ^ 2 = 1`, every diagonal entry `gaussianOpKernel σ ℓ s s` is `id`. -/
theorem gaussianOpKernel_diag_eq_id_of_sq_eq_one {σ : ℝ} (hσ₁ : σ ^ 2 = 1) (ℓ s : ℝ) :
    gaussianOpKernel σ ℓ s s = ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp [hσ₁]

/-- Under `σ ^ 2 = 1` and `0 < ℓ`, the Gaussian dilation operator `dilationOp ... s` preserves
norms (`‖V_s a‖ = ‖a‖`). -/
theorem norm_dilationOp_gaussianOpKernel_of_sq_eq_one {σ ℓ : ℝ} (hσ₁ : σ ^ 2 = 1) (hℓ : 0 < ℓ)
    (s a : ℝ) :
    ‖dilationOp (posSemidef_gaussianOpKernel (hσ₁ ▸ zero_lt_one) hℓ) s a‖ = ‖a‖ :=
  norm_dilationOp_of_diag_eq_one (posSemidef_gaussianOpKernel (hσ₁ ▸ zero_lt_one) hℓ)
    (gaussianOpKernel_diag_eq_id_of_sq_eq_one hσ₁ ℓ) s a

/-- Summary of covariance and norm properties for `gaussianOpKernel σ ℓ` (`0 < σ ^ 2`, `0 < ℓ`):
self-adjointness, quadratic nonnegativity, normalized isometry when `σ ^ 2 = 1`, and sharp adjoint
and dilation norm bounds. -/
theorem gaussian_example_properties {σ ℓ : ℝ} (hσ : 0 < σ ^ 2) (hℓ : 0 < ℓ) (s : ℝ) :
    let hK := posSemidef_gaussianOpKernel hσ hℓ
    ((rkhsCovarianceOp hK s).adjoint = rkhsCovarianceOp hK s) ∧
      (∀ f : InducedRKHS hK, 0 ≤ ⟪f, rkhsCovarianceOp hK s f⟫_ℝ) ∧
      (σ ^ 2 = 1 → ∀ a : ℝ, ‖dilationOp hK s a‖ = ‖a‖) ∧
      (∀ f : InducedRKHS hK,
        ‖(dilationOp hK s).adjoint f‖ ^ 2 ≤ ‖rkhsCovarianceOp hK s‖ * ‖f‖ ^ 2) ∧
      (∀ a : ℝ, ‖dilationOp hK s a‖ ^ 2 ≤ ‖covarianceOp (gaussianOpKernel σ ℓ) s‖ * ‖a‖ ^ 2) :=
  ⟨adjoint_rkhsCovarianceOp_gaussianOpKernel hσ hℓ s,
    inner_rkhsCovarianceOp_gaussianOpKernel_nonneg hσ hℓ s,
    fun hσ₁ a ↦ norm_dilationOp_of_diag_eq_one (posSemidef_gaussianOpKernel hσ hℓ)
      (gaussianOpKernel_diag_eq_id_of_sq_eq_one hσ₁ ℓ) s a,
    norm_adjoint_dilationOp_sq_le_opNorm_rkhsCovarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s,
    norm_dilationOp_sq_le_opNorm_covarianceOp (posSemidef_gaussianOpKernel hσ hℓ) s⟩

end GaussianExample

end Papers.arxiv_2511_00142

end
