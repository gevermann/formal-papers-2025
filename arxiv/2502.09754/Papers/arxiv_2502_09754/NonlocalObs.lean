module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Nonlocal Observation Operators, Gaussian Kernel, and Domain Localization Geometry

This module formalizes the nonlocal convolution observation operators, simplicial centroid
quadrature, normalized $d$-dimensional Gaussian kernel, and nonlocal domain-localization and
anisotropic metric-tensor neighborhood geometry from `arXiv:2502.09754v1` under standard Lean
axioms.

First, we define the global and ball-truncated nonlocal observation operators `nonlocalObsOp` and
`localNonlocalObsOp` together with their simplicial centroid quadratures `simplexCentroidQuad` and
`localSimplexCentroidQuad`, establish linearity, prove the domain-truncation tail bound
`abs_nonlocalObsOp_sub_localNonlocalObsOp_le`, verify that the vertex average of any affine
function equals its evaluation at the simplex barycenter, and prove both exactness for constant
kernels and a global $O(h)$ consistency error bound for Lipschitz kernels on piecewise-affine
functions over conforming simplicial meshes.

Second, we define the normalized $d$-dimensional Gaussian kernel `gaussianKernel` on
`EuclideanSpace ℝ (Fin d)` and establish strict positivity, radial evenness, unique global peak
attainment at $0$, Lebesgue integrability, and unit total mass
$$\int_{\mathbb{R}^d} G_{\delta}(\mathbf{x})\,d\mathbf{x} = 1.$$

Third, we formalize nonlocal domain localization via radius expansion `nonlocalExpandedRadius` and
the exact active-observation support patch `nonlocalExactSupportPatch`, prove support containment
and inclusion in the expanded closed ball along with a concrete $2$-dimensional strict-inclusion
witness, and formalize anisotropic metric-tensor neighborhoods `anisotropicMetricNeighborhood`,
establishing center membership, symmetry, openness, convexity under positive semidefiniteness,
reduction to Euclidean balls at the identity metric, and Loewner antitonicity.

## Main declarations

* `Papers.arxiv_2502_09754.nonlocalObsOp`, `Papers.arxiv_2502_09754.localNonlocalObsOp`,
  `Papers.arxiv_2502_09754.simplexCentroidQuad`, and
  `Papers.arxiv_2502_09754.localSimplexCentroidQuad`: global and ball-truncated nonlocal
  convolution observation operators and simplicial centroid quadrature rules.
* `Papers.arxiv_2502_09754.abs_nonlocalObsOp_sub_localNonlocalObsOp_le`,
  `Papers.arxiv_2502_09754.nonlocalObsOp_eq_simplexCentroidQuad_of_piecewise_affine`, and
  `Papers.arxiv_2502_09754.abs_nonlocalObsOp_sub_simplexCentroidQuad_le_of_piecewise_affine`:
  truncation tail estimate, constant-kernel quadrature exactness, and Lipschitz-kernel $O(h)$
  quadrature error bound on conforming simplicial meshes.
* `Papers.arxiv_2502_09754.gaussianKernel`,
  `Papers.arxiv_2502_09754.integrable_gaussianKernel`, and
  `Papers.arxiv_2502_09754.integral_gaussianKernel_eq_one`: normalized $d$-dimensional Gaussian
  kernel, positivity, peak attainment at $0$, integrability, and unit integral over $\mathbb{R}^d$.
* `Papers.arxiv_2502_09754.nonlocalExpandedRadius`,
  `Papers.arxiv_2502_09754.nonlocalExactSupportPatch`,
  `Papers.arxiv_2502_09754.nonlocalExactSupportPatch_subset_closedBall`, and
  `Papers.arxiv_2502_09754.exists_strictSubset_nonlocalExactSupportPatch`: expanded localization
  radius, exact support patch inclusion, and $2$-dimensional strict-subset witness.
* `Papers.arxiv_2502_09754.anisotropicMetricNeighborhood`,
  `Papers.arxiv_2502_09754.isOpen_anisotropicMetricNeighborhood`,
  `Papers.arxiv_2502_09754.convex_anisotropicMetricNeighborhood`,
  `Papers.arxiv_2502_09754.anisotropicMetricNeighborhood_one_eq_ball`, and
  `Papers.arxiv_2502_09754.anisotropicMetricNeighborhood_anti_loewner`: anisotropic metric-tensor
  localization neighborhoods and their topological, geometric, and order properties.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 4.1 (lines 653–662,
  including Remark 1): domain localization radius expansion, exact support-based localization
  patch, and anisotropic metric-tensor neighborhoods $N(\mathbf{x}_i; r_i, \mathbb{M}_i)$.
* `main.tex` (`arXiv:2502.09754v1`), Section 4.2.1
  (`\label{sec:NonLocObs}`, lines 708–730, 738–745):
  global and ball-truncated nonlocal convolution observation operators, simplicial vertex-average
  centroid quadrature, and normalized $d$-dimensional Gaussian kernel.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_09754

/-! ### 1. Nonlocal Convolution Operators and Simplicial Centroid Quadrature -/

/-- Global nonlocal convolution observation operator
$$(Hu)(\hat{\mathbf{x}}) = \int_{\Omega} u(\mathbf{x})\,G(\hat{\mathbf{x}} - \mathbf{x})\,
d\mathbf{x}.$$ -/
noncomputable def nonlocalObsOp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, u x * G (x_hat - x)

theorem nonlocalObsOp_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    nonlocalObsOp Ω G u x_hat = ∫ x in Ω, u x * G (x_hat - x) := by
  rfl

@[simp, grind =]
theorem nonlocalObsOp_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    nonlocalObsOp Ω G (fun _ ↦ 0) x_hat = 0 := by
  simp [nonlocalObsOp_def]

/-- Ball-truncated nonlocal convolution observation operator
$$(H_r u)(\hat{\mathbf{x}}) = \int_{B_r(\hat{\mathbf{x}})} u(\mathbf{x})\,
G(\hat{\mathbf{x}} - \mathbf{x})\,d\mathbf{x}.$$ -/
noncomputable def localNonlocalObsOp {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Metric.ball x_hat r, u x * G (x_hat - x)

theorem localNonlocalObsOp_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    localNonlocalObsOp G r u x_hat = ∫ x in Metric.ball x_hat r, u x * G (x_hat - x) := by
  rfl

@[simp, grind =]
theorem localNonlocalObsOp_zero {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    localNonlocalObsOp G r (fun _ ↦ 0) x_hat = 0 := by
  simp [localNonlocalObsOp_def]

/-- Additivity of `nonlocalObsOp` in the observed state $u$ under integrability on $\Omega$. -/
theorem nonlocalObsOp_add {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G u v : EuclideanSpace ℝ (Fin d) → ℝ} {x_hat : EuclideanSpace ℝ (Fin d)}
    (hu : IntegrableOn (fun x ↦ u x * G (x_hat - x)) Ω volume)
    (hv : IntegrableOn (fun x ↦ v x * G (x_hat - x)) Ω volume) :
    nonlocalObsOp Ω G (fun x ↦ u x + v x) x_hat =
      nonlocalObsOp Ω G u x_hat + nonlocalObsOp Ω G v x_hat := by
  simp only [nonlocalObsOp_def, add_mul]
  exact integral_add hu hv

/-- Homogeneity of `nonlocalObsOp` under scalar multiplication of the observed state $u$. -/
theorem nonlocalObsOp_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    nonlocalObsOp Ω G (fun x ↦ c * u x) x_hat = c * nonlocalObsOp Ω G u x_hat := by
  simp only [nonlocalObsOp_def, mul_assoc]
  exact integral_const_mul c _

/-- Additivity of `localNonlocalObsOp` in the observed state $u$ under integrability on the
truncation ball $B_r(\hat{\mathbf{x}})$. -/
theorem localNonlocalObsOp_add {d : ℕ} {G u v : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    {x_hat : EuclideanSpace ℝ (Fin d)}
    (hu : IntegrableOn (fun x ↦ u x * G (x_hat - x)) (Metric.ball x_hat r) volume)
    (hv : IntegrableOn (fun x ↦ v x * G (x_hat - x)) (Metric.ball x_hat r) volume) :
    localNonlocalObsOp G r (fun x ↦ u x + v x) x_hat =
      localNonlocalObsOp G r u x_hat + localNonlocalObsOp G r v x_hat := by
  simp only [localNonlocalObsOp_def, add_mul]
  exact integral_add hu hv

/-- Homogeneity of `localNonlocalObsOp` under scalar multiplication of the observed state $u$. -/
theorem localNonlocalObsOp_smul {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℝ) (r c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    localNonlocalObsOp G r (fun x ↦ c * u x) x_hat = c * localNonlocalObsOp G r u x_hat := by
  simp only [localNonlocalObsOp_def, mul_assoc]
  exact integral_const_mul c _

/-- Domain-truncation tail bound comparing the global and ball-truncated nonlocal observation
operators:
$$\left|\int_{\Omega} u(\mathbf{x}) G(\hat{\mathbf{x}} - \mathbf{x})\,d\mathbf{x} -
  \int_{B_r(\hat{\mathbf{x}})} u(\mathbf{x}) G(\hat{\mathbf{x}} - \mathbf{x})\,
  d\mathbf{x}\right|
  \le M \int_{\Omega \setminus B_r(\hat{\mathbf{x}})}
    |G(\hat{\mathbf{x}} - \mathbf{x})|\,d\mathbf{x}.$$ -/
theorem abs_nonlocalObsOp_sub_localNonlocalObsOp_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {G u : EuclideanSpace ℝ (Fin d) → ℝ}
    {r M : ℝ} {x_hat : EuclideanSpace ℝ (Fin d)}
    (hΩ : MeasurableSet Ω)
    (hball : Metric.ball x_hat r ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ u x * G (x_hat - x)) Ω volume)
    (hG : IntegrableOn (fun x ↦ |G (x_hat - x)|) (Ω \ Metric.ball x_hat r) volume)
    (hu : ∀ x ∈ Ω \ Metric.ball x_hat r, |u x| ≤ M) :
    |nonlocalObsOp Ω G u x_hat - localNonlocalObsOp G r u x_hat| ≤
      M * ∫ x in Ω \ Metric.ball x_hat r, |G (x_hat - x)| := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x * G (x_hat - x)
  have hB_meas : MeasurableSet (Metric.ball x_hat r) := Metric.isOpen_ball.measurableSet
  have hdiff_meas : MeasurableSet (Ω \ Metric.ball x_hat r) := hΩ.diff hB_meas
  have hunion : Ω = Metric.ball x_hat r ∪ (Ω \ Metric.ball x_hat r) :=
    (Set.union_sdiff_cancel hball).symm
  have hdisj : Disjoint (Metric.ball x_hat r) (Ω \ Metric.ball x_hat r) :=
    disjoint_sdiff_self_right
  have hint_ball : IntegrableOn f (Metric.ball x_hat r) volume := hint.mono_set hball
  have hint_diff : IntegrableOn f (Ω \ Metric.ball x_hat r) volume :=
    hint.mono_set Set.sdiff_subset
  have hsplit : nonlocalObsOp Ω G u x_hat =
      localNonlocalObsOp G r u x_hat + ∫ x in Ω \ Metric.ball x_hat r, f x := by
    rw [nonlocalObsOp_def, localNonlocalObsOp_def]
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj hdiff_meas hint_ball hint_diff
  rw [hsplit, add_sub_cancel_left]
  calc
    |∫ x in Ω \ Metric.ball x_hat r, f x|
      ≤ ∫ x in Ω \ Metric.ball x_hat r, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ω \ Metric.ball x_hat r, M * |G (x_hat - x)| := by
        refine setIntegral_mono_on hint_diff.abs (hG.const_mul M) hdiff_meas fun x hx ↦ ?_
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hu x hx) (abs_nonneg _)
    _ = M * ∫ x in Ω \ Metric.ball x_hat r, |G (x_hat - x)| := integral_const_mul M _

/-- Simplicial centroid quadrature for the global nonlocal observation operator:
$$\sum_{K \in \mathcal{T}_h} |K|\,G(\hat{\mathbf{x}} - \mathbf{x}_K)\,
  \frac{1}{d + 1}\sum_{j = 0}^d u(\mathbf{x}_j^K).$$ -/
noncomputable def simplexCentroidQuad {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
    G (x_hat - FiniteElement.simplexBarycenter K) *
    (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j))

theorem simplexCentroidQuad_def {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    simplexCentroidQuad mesh G u x_hat =
      ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
        G (x_hat - FiniteElement.simplexBarycenter K) *
        (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j)) := by
  rfl

@[simp, grind =]
theorem simplexCentroidQuad_empty {d : ℕ}
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    simplexCentroidQuad (∅ : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) G u x_hat =
      0 := by
  simp [simplexCentroidQuad_def]

@[simp, grind =]
theorem simplexCentroidQuad_zero {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    simplexCentroidQuad mesh G (fun _ ↦ 0) x_hat = 0 := by
  simp [simplexCentroidQuad_def]

/-- Additivity of `simplexCentroidQuad` in the observed state $u$. -/
theorem simplexCentroidQuad_add {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G u v : EuclideanSpace ℝ (Fin d) → ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    simplexCentroidQuad mesh G (fun x ↦ u x + v x) x_hat =
      simplexCentroidQuad mesh G u x_hat + simplexCentroidQuad mesh G v x_hat := by
  simp only [simplexCentroidQuad_def, Finset.sum_add_distrib, mul_add]

/-- Homogeneity of `simplexCentroidQuad` under scalar multiplication of the observed state $u$. -/
theorem simplexCentroidQuad_smul {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    simplexCentroidQuad mesh G (fun x ↦ c * u x) x_hat =
      c * simplexCentroidQuad mesh G u x_hat := by
  rw [simplexCentroidQuad_def, simplexCentroidQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Ball-truncated simplicial centroid quadrature keeping only elements whose centroids
$\mathbf{x}_K$ lie inside $B_r(\hat{\mathbf{x}})$. -/
noncomputable def localSimplexCentroidQuad {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @simplexCentroidQuad d
    (@Finset.filter _ (fun K ↦ FiniteElement.simplexBarycenter K ∈ Metric.ball x_hat r)
      (Classical.decPred _) mesh) G u x_hat

theorem localSimplexCentroidQuad_def {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    localSimplexCentroidQuad mesh G r u x_hat =
      @simplexCentroidQuad d
        (@Finset.filter _ (fun K ↦ FiniteElement.simplexBarycenter K ∈ Metric.ball x_hat r)
          (Classical.decPred _) mesh) G u x_hat := by
  rfl

@[simp, grind =]
theorem localSimplexCentroidQuad_zero {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (x_hat : EuclideanSpace ℝ (Fin d)) :
    localSimplexCentroidQuad mesh G r (fun _ ↦ 0) x_hat = 0 := by
  simp [localSimplexCentroidQuad_def]

/-- Additivity of `localSimplexCentroidQuad` in the observed state $u$. -/
theorem localSimplexCentroidQuad_add {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    localSimplexCentroidQuad mesh G r (fun x ↦ u x + v x) x_hat =
      localSimplexCentroidQuad mesh G r u x_hat + localSimplexCentroidQuad mesh G r v x_hat := by
  simp only [localSimplexCentroidQuad_def]
  exact simplexCentroidQuad_add _ G u v x_hat

/-- Homogeneity of `localSimplexCentroidQuad` under scalar multiplication of $u$. -/
theorem localSimplexCentroidQuad_smul {d : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (r c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    localSimplexCentroidQuad mesh G r (fun x ↦ c * u x) x_hat =
      c * localSimplexCentroidQuad mesh G r u x_hat := by
  simp only [localSimplexCentroidQuad_def]
  exact simplexCentroidQuad_smul _ G c u x_hat

private lemma sum_inv_succ_real (d : ℕ) : ∑ _j : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- For any affine scalar function $u$, the vertex average over a simplex $K$ equals its value at
the simplex barycenter $\mathbf{x}_K$. -/
theorem vertex_avg_eq_barycenter_of_affine {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j) =
      u (FiniteElement.simplexBarycenter K) := by
  have hw := sum_inv_succ_real d
  have hmap := Finset.univ.map_affineCombination K.points (fun _ ↦ ((d : ℝ) + 1)⁻¹) hw u
  rw [← FiniteElement.simplexBarycenter_eq_affineCombination K] at hmap
  rw [hmap, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, smul_eq_mul, Finset.mul_sum]

private lemma affineMap_ext_on_simplex_vertices {d : ℕ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (h : ∀ i : Fin (d + 1), f (T.points i) = g (T.points i)) : f = g := by
  ext x
  have hx := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun i ↦ (FiniteElement.simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, FiniteElement.simplexAffineBasis_apply]
  congr 1; ext i; rw [h i]

private lemma volume_real_closedInterior_pos {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < (volume T.closedInterior).toReal :=
  ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (FiniteElement.simplexIncenter T)
      (FiniteElement.simplexInradius_pos T)).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans
        (FiniteElement.closedBall_simplexIncenter_subset_closedInterior T)))).ne'
    (FiniteElement.isCompact_closedInterior T).measure_lt_top.ne

private lemma setIntegral_barycentricCoord_closedInterior {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    ∫ x in K.closedInterior, FiniteElement.barycentricCoord K j x =
      ((d : ℝ) + 1)⁻¹ * (volume K.closedInterior).toReal := by
  have heq_all : ∀ m : Fin (d + 1),
      ∫ x in K.closedInterior, FiniteElement.barycentricCoord K m x =
        |LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap| *
          ∫ u in (FiniteElement.refSimplex d).closedInterior,
            FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u := by
    intro m
    let σp : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 m
    let K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := K.reindex σp
    have hK'_cl : K'.closedInterior = K.closedInterior := K.closedInterior_reindex σp
    have hvol_ref : 0 < ∫ _u in (FiniteElement.refSimplex d).closedInterior, (1 : ℝ) := by
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      exact volume_real_closedInterior_pos (FiniteElement.refSimplex d)
    have hdet_eq :
        |LinearMap.det (FiniteElement.simplexChart K').linear.toLinearMap| =
          |LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap| := by
      have h1 := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K'
        (fun _ ↦ (1 : ℝ))
      have h2 := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K
        (fun _ ↦ (1 : ℝ))
      rw [hK'_cl, h2] at h1
      exact mul_right_cancel₀ hvol_ref.ne' h1.symm
    have hbary_comp :
        (FiniteElement.barycentricCoord K m).comp (FiniteElement.simplexChart K').toAffineMap =
          FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 := by
      refine affineMap_ext_on_simplex_vertices (FiniteElement.refSimplex d) fun i ↦ ?_
      simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
        FiniteElement.simplexChart_apply_vertex, K', σp, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_swap, FiniteElement.barycentricCoord_apply_vertex]
      have hiff : (m = Equiv.swap (0 : Fin (d + 1)) m i) ↔ ((0 : Fin (d + 1)) = i) :=
        ⟨fun h ↦ by simpa using congrArg (Equiv.swap (0 : Fin (d + 1)) m) h,
          fun h ↦ by subst h; simp⟩
      exact if_congr hiff rfl rfl
    calc
      ∫ x in K.closedInterior, FiniteElement.barycentricCoord K m x
        = ∫ x in K'.closedInterior, FiniteElement.barycentricCoord K m x := by rw [hK'_cl]
      _ = |LinearMap.det (FiniteElement.simplexChart K').linear.toLinearMap| *
            ∫ u in (FiniteElement.refSimplex d).closedInterior,
              FiniteElement.barycentricCoord K m (FiniteElement.simplexChart K' u) :=
          FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K' _
      _ = |LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap| *
            ∫ u in (FiniteElement.refSimplex d).closedInterior,
              FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u := by
          rw [hdet_eq]
          congr 2
          ext u
          exact DFunLike.congr_fun hbary_comp u
  have hint_b : ∀ m : Fin (d + 1),
      IntegrableOn (fun x ↦ FiniteElement.barycentricCoord K m x) K.closedInterior volume :=
    fun m ↦ by
      have hm := (FiniteElement.barycentricCoord K m).continuous_of_finiteDimensional
      exact hm.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior K)
  have hsum : ∑ m : Fin (d + 1), ∫ x in K.closedInterior, FiniteElement.barycentricCoord K m x =
      (volume K.closedInterior).toReal := by
    rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_b m]
    simp only [FiniteElement.sum_barycentricCoord, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have hconst : ∑ m : Fin (d + 1), ∫ x in K.closedInterior, FiniteElement.barycentricCoord K m x =
      ((d : ℝ) + 1) * ∫ x in K.closedInterior, FiniteElement.barycentricCoord K j x := by
    calc
      ∑ m : Fin (d + 1), ∫ x in K.closedInterior, FiniteElement.barycentricCoord K m x
        = ∑ _m : Fin (d + 1), ∫ x in K.closedInterior, FiniteElement.barycentricCoord K j x :=
          Finset.sum_congr rfl fun m _ ↦ (heq_all m).trans (heq_all j).symm
      _ = ((d : ℝ) + 1) * ∫ x in K.closedInterior, FiniteElement.barycentricCoord K j x := by
          simp [Finset.sum_const, Nat.cast_add]
  have hd_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  exact (eq_inv_mul_iff_mul_eq₀ hd_ne).mpr (hconst.symm.trans hsum)

private lemma setIntegral_affine_closedInterior {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∫ x in K.closedInterior, a x =
      (volume K.closedInterior).toReal * a (FiniteElement.simplexBarycenter K) := by
  have ha_lin : ∀ x : EuclideanSpace ℝ (Fin d),
      a x = a (FiniteElement.simplexBarycenter K) +
        ∑ j : Fin (d + 1),
          (FiniteElement.barycentricCoord K j x - ((d : ℝ) + 1)⁻¹) *
            a.linear (K.points j) := by
    intro x
    have hsub := a.linear_apply_vsub x (FiniteElement.simplexBarycenter K)
    simp only [vsub_eq_sub] at hsub
    have hcoord : x = ∑ j : Fin (d + 1), FiniteElement.barycentricCoord K j x • K.points j := by
      have hx := (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
      have hw := (FiniteElement.simplexAffineBasis K).sum_coord_apply_eq_one x
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hx
      simpa [FiniteElement.barycentricCoord_def] using hx.symm
    have hxbar : x - FiniteElement.simplexBarycenter K =
        ∑ j : Fin (d + 1),
          (FiniteElement.barycentricCoord K j x - ((d : ℝ) + 1)⁻¹) • K.points j := by
      rw [FiniteElement.simplexBarycenter_eq_sum K, Finset.smul_sum]
      conv_lhs => rw [hcoord]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_smul]
    have hmap : a.linear (x - FiniteElement.simplexBarycenter K) =
        ∑ j : Fin (d + 1),
          (FiniteElement.barycentricCoord K j x - ((d : ℝ) + 1)⁻¹) * a.linear (K.points j) := by
      rw [hxbar, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
    linarith
  have hK_comp := FiniteElement.isCompact_closedInterior K
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
      a (FiniteElement.simplexBarycenter K)) K.closedInterior volume :=
    continuousOn_const.integrableOn_compact hK_comp
  have hint_term : ∀ j : Fin (d + 1),
      IntegrableOn (fun x ↦
        (FiniteElement.barycentricCoord K j x - ((d : ℝ) + 1)⁻¹) * a.linear (K.points j))
        K.closedInterior volume := fun j ↦
    (((FiniteElement.barycentricCoord K j).continuous_of_finiteDimensional.sub
      continuous_const).mul continuous_const).continuousOn.integrableOn_compact hK_comp
  have hzero_term : ∀ j : Fin (d + 1),
      ∫ x in K.closedInterior,
        (FiniteElement.barycentricCoord K j x - ((d : ℝ) + 1)⁻¹) * a.linear (K.points j) = 0 := by
    intro j
    have hj_cont := (FiniteElement.barycentricCoord K j).continuous_of_finiteDimensional
    rw [integral_mul_const, integral_sub (hj_cont.continuousOn.integrableOn_compact hK_comp)
      (continuousOn_const.integrableOn_compact hK_comp),
      setIntegral_barycentricCoord_closedInterior K j]
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall ha_lin),
    integral_add hint_const (integrable_finsetSum _ fun j _ ↦ hint_term j),
    integral_finsetSum _ fun j _ ↦ hint_term j]
  simp only [hzero_term, Finset.sum_const_zero, add_zero, setIntegral_const, smul_eq_mul,
    Measure.real_def]

/-- Exactness of `simplexCentroidQuad` for a constant kernel $G \equiv c$ and piecewise-affine
states $u$ on a conforming mesh of $\Omega$: the integral
$\int_{\Omega} u(\mathbf{x})\,c\,d\mathbf{x}$ equals the centroid quadrature sum. -/
theorem nonlocalObsOp_eq_simplexCentroidQuad_of_piecewise_affine {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ) {x_hat : EuclideanSpace ℝ (Fin d)}
    (hu_aff : ∀ K ∈ mesh, ∃ a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      Set.EqOn u a K.closedInterior) :
    nonlocalObsOp Ω (fun _ ↦ c) u x_hat =
      simplexCentroidQuad mesh (fun _ ↦ c) u x_hat := by
  have hpiece : ∀ K ∈ mesh, IntegrableOn (fun x ↦ u x * c) K.closedInterior volume ∧
      ∫ x in K.closedInterior, u x * c =
        (MeasureTheory.volume K.closedInterior).toReal * c *
          (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j)) := by
    intro K hK
    obtain ⟨a, ha⟩ := hu_aff K hK
    have ha_cont : Continuous (fun x ↦ a x * c) :=
      a.continuous_of_finiteDimensional.mul continuous_const
    have hint_a : IntegrableOn (fun x ↦ a x * c) K.closedInterior volume :=
      ha_cont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior K)
    have hK_meas : MeasurableSet K.closedInterior :=
      (FiniteElement.isClosed_closedInterior K).measurableSet
    have hcongr_int : IntegrableOn (fun x ↦ u x * c) K.closedInterior volume :=
      hint_a.congr_fun (fun x hx ↦ by rw [ha hx]) hK_meas
    refine ⟨hcongr_int, ?_⟩
    have hverts : ∑ j : Fin (d + 1), u (K.points j) = ∑ j : Fin (d + 1), a (K.points j) :=
      Finset.sum_congr rfl fun j _ ↦ ha (K.point_mem_closedInterior j)
    rw [setIntegral_congr_fun hK_meas fun x hx ↦ by rw [ha hx], integral_mul_const,
      setIntegral_affine_closedInterior K a, hverts, vertex_avg_eq_barycenter_of_affine K a]
    ring
  have hint_cl : IntegrableOn (fun x ↦ u x * c) (closure Ω) volume := by
    rw [← hmesh.iUnion_closedInterior]
    exact integrableOn_finset_iUnion.mpr fun K hK ↦ (hpiece K hK).1
  rw [nonlocalObsOp_def, simplexCentroidQuad_def,
    hmesh.setIntegral_eq_sum_closedInterior (hint_cl.mono_set subset_closure)]
  exact Finset.sum_congr rfl fun K hK ↦ (hpiece K hK).2

/-- Global $O(h)$ consistency error bound for `simplexCentroidQuad` on a conforming simplicial
mesh: if $u$ is piecewise affine on `mesh` with $|u(\mathbf{x})| \le M_u$ on $\overline{\Omega}$
and $G$ is $L_G$-Lipschitz, then
$$|(Hu)(\hat{\mathbf{x}}) - Q_h(G, u)(\hat{\mathbf{x}})|
  \le L_G M_u h\,|\Omega|.$$ -/
theorem abs_nonlocalObsOp_sub_simplexCentroidQuad_le_of_piecewise_affine {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {G u : EuclideanSpace ℝ (Fin d) → ℝ} {L_G M_u : ℝ} {x_hat : EuclideanSpace ℝ (Fin d)}
    (hL_G : 0 ≤ L_G) (hG_lip : ∀ x y, |G x - G y| ≤ L_G * ‖x - y‖)
    (hM_u : 0 ≤ M_u) (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M_u)
    (hu_aff : ∀ K ∈ mesh, ∃ a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      Set.EqOn u a K.closedInterior) :
    |nonlocalObsOp Ω G u x_hat - simplexCentroidQuad mesh G u x_hat| ≤
      L_G * M_u * FiniteElement.simplexMeshDiam mesh * (volume Ω).toReal := by
  have hG_cont : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_G) fun x y ↦ ?_).continuous
    rw [Real.coe_toNNReal L_G hL_G, Real.dist_eq, dist_eq_norm]
    exact hG_lip x y
  have hpiece : ∀ K ∈ mesh,
      IntegrableOn (fun x ↦ u x * G (x_hat - x)) K.closedInterior volume ∧
      |(∫ x in K.closedInterior, u x * G (x_hat - x)) -
        (volume K.closedInterior).toReal * G (x_hat - FiniteElement.simplexBarycenter K) *
          (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j))| ≤
        L_G * M_u * FiniteElement.simplexMeshDiam mesh * (volume K.closedInterior).toReal := by
    intro K hK
    obtain ⟨a, ha⟩ := hu_aff K hK
    have hK_comp := FiniteElement.isCompact_closedInterior K
    have hK_meas := (FiniteElement.isClosed_closedInterior K).measurableSet
    let xK := FiniteElement.simplexBarycenter K
    have hxK_mem : xK ∈ K.closedInterior :=
      (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K xK).mpr fun i ↦ by
        rw [FiniteElement.barycentricCoord_apply_simplexBarycenter]; positivity
    have haG_cont : Continuous (fun x ↦ a x * G (x_hat - x)) :=
      a.continuous_of_finiteDimensional.mul (hG_cont.comp (continuous_const.sub continuous_id'))
    have hint_uG : IntegrableOn (fun x ↦ u x * G (x_hat - x)) K.closedInterior volume :=
      (haG_cont.continuousOn.integrableOn_compact hK_comp).congr_fun
        (fun x hx ↦ by dsimp only; rw [ha hx]) hK_meas
    have haGK_cont : Continuous (fun x ↦ a x * G (x_hat - xK)) :=
      a.continuous_of_finiteDimensional.mul continuous_const
    have hint_uGK : IntegrableOn (fun x ↦ u x * G (x_hat - xK)) K.closedInterior volume :=
      (haGK_cont.continuousOn.integrableOn_compact hK_comp).congr_fun
        (fun x hx ↦ by dsimp only; rw [ha hx]) hK_meas
    refine ⟨hint_uG, ?_⟩
    have hquad_eq :
        (volume K.closedInterior).toReal * G (x_hat - xK) *
          (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j)) =
          ∫ x in K.closedInterior, u x * G (x_hat - xK) := by
      have hverts : ∑ j : Fin (d + 1), u (K.points j) = ∑ j : Fin (d + 1), a (K.points j) :=
        Finset.sum_congr rfl fun j _ ↦ ha (K.point_mem_closedInterior j)
      rw [setIntegral_congr_fun hK_meas fun x hx ↦ by rw [ha hx], integral_mul_const,
        setIntegral_affine_closedInterior K a, hverts, vertex_avg_eq_barycenter_of_affine K a]
      ring
    rw [hquad_eq, ← integral_sub hint_uG hint_uGK]
    have hdiff_int : IntegrableOn (fun x ↦ u x * G (x_hat - x) - u x * G (x_hat - xK))
        K.closedInterior volume := hint_uG.sub hint_uGK
    calc
      |∫ x in K.closedInterior, (u x * G (x_hat - x) - u x * G (x_hat - xK))|
        ≤ ∫ x in K.closedInterior, |u x * G (x_hat - x) - u x * G (x_hat - xK)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x in K.closedInterior, (L_G * M_u * FiniteElement.simplexMeshDiam mesh) := by
          refine setIntegral_mono_on hdiff_int.abs
            (continuousOn_const.integrableOn_compact hK_comp) hK_meas fun x hx ↦ ?_
          rw [← mul_sub, abs_mul]
          have hu_le : |u x| ≤ M_u := hu_bdd x (hmesh.closedInterior_subset_closure hK hx)
          have hdist_le : ‖(x_hat - x) - (x_hat - xK)‖ ≤ FiniteElement.simplexMeshDiam mesh := by
            have hsub_eq : (x_hat - x) - (x_hat - xK) = xK - x := by abel
            rw [hsub_eq, ← dist_eq_norm]
            exact (Metric.dist_le_diam_of_mem hK_comp.isBounded hxK_mem hx).trans
              (FiniteElement.le_simplexMeshDiam hK)
          have hG_le : |G (x_hat - x) - G (x_hat - xK)| ≤
              L_G * FiniteElement.simplexMeshDiam mesh :=
            (hG_lip _ _).trans (mul_le_mul_of_nonneg_left hdist_le hL_G)
          calc
            |u x| * |G (x_hat - x) - G (x_hat - xK)|
              ≤ M_u * (L_G * FiniteElement.simplexMeshDiam mesh) :=
                mul_le_mul hu_le hG_le (abs_nonneg _) hM_u
            _ = L_G * M_u * FiniteElement.simplexMeshDiam mesh := by ring
      _ = L_G * M_u * FiniteElement.simplexMeshDiam mesh * (volume K.closedInterior).toReal := by
          simp only [setIntegral_const, smul_eq_mul, Measure.real_def]
          ring
  have hint_cl : IntegrableOn (fun x ↦ u x * G (x_hat - x)) (closure Ω) volume := by
    rw [← hmesh.iUnion_closedInterior]
    exact integrableOn_finset_iUnion.mpr fun K hK ↦ (hpiece K hK).1
  have hvol_sum : ∑ K ∈ mesh, (volume K.closedInterior).toReal = (volume Ω).toReal := by
    have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) Ω volume :=
      (continuousOn_const.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
    have h1 := hmesh.setIntegral_eq_sum_closedInterior hint_one
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
    exact h1.symm
  rw [nonlocalObsOp_def, simplexCentroidQuad_def,
    hmesh.setIntegral_eq_sum_closedInterior (hint_cl.mono_set subset_closure),
    ← Finset.sum_sub_distrib]
  calc
    |∑ K ∈ mesh, ((∫ x in K.closedInterior, u x * G (x_hat - x)) -
        (volume K.closedInterior).toReal * G (x_hat - FiniteElement.simplexBarycenter K) *
          (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j)))|
      ≤ ∑ K ∈ mesh, |(∫ x in K.closedInterior, u x * G (x_hat - x)) -
          (volume K.closedInterior).toReal * G (x_hat - FiniteElement.simplexBarycenter K) *
            (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ mesh,
          L_G * M_u * FiniteElement.simplexMeshDiam mesh * (volume K.closedInterior).toReal :=
        Finset.sum_le_sum fun K hK ↦ (hpiece K hK).2
    _ = L_G * M_u * FiniteElement.simplexMeshDiam mesh * (volume Ω).toReal := by
        rw [← Finset.mul_sum, hvol_sum]

/-! ### 2. Normalized $d$-Dimensional Gaussian Kernel -/

/-- Normalized $d$-dimensional Gaussian convolution kernel
$$G_{\delta}(\mathbf{x}) = \frac{1}{(\sqrt{2\pi}\,\delta)^d}
  \exp\!\left(-\frac{\|\mathbf{x}\|^2}{2\delta^2}\right).$$ -/
noncomputable def gaussianKernel {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Real.sqrt (2 * Real.pi) * δ) ^ d)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * δ ^ 2))

theorem gaussianKernel_def {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel δ x =
      ((Real.sqrt (2 * Real.pi) * δ) ^ d)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * δ ^ 2)) := by
  rfl

/-- For $\delta > 0$, `gaussianKernel δ x` is strictly positive everywhere on $\mathbb{R}^d$. -/
theorem gaussianKernel_pos {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernel δ x := by
  rw [gaussianKernel_def]
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hc : 0 < Real.sqrt (2 * Real.pi) * δ := mul_pos (Real.sqrt_pos.mpr hpi) hδ
  positivity

/-- Radial evenness of `gaussianKernel`: $G_{\delta}(-\mathbf{x}) = G_{\delta}(\mathbf{x})$. -/
@[simp, grind =]
theorem gaussianKernel_neg {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel δ (-x) = gaussianKernel δ x := by
  simp [gaussianKernel_def]

/-- Peak value of `gaussianKernel` at the origin $\mathbf{x} = 0$. -/
@[simp, grind =]
theorem gaussianKernel_zero {d : ℕ} (δ : ℝ) :
    gaussianKernel δ (0 : EuclideanSpace ℝ (Fin d)) =
      ((Real.sqrt (2 * Real.pi) * δ) ^ d)⁻¹ := by
  simp [gaussianKernel_def]

/-- For $\delta > 0$, `gaussianKernel δ` attains its global maximum at $\mathbf{x} = 0$. -/
theorem gaussianKernel_le_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel δ x ≤ gaussianKernel δ (0 : EuclideanSpace ℝ (Fin d)) := by
  rw [gaussianKernel_def, gaussianKernel_zero]
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hc : 0 ≤ ((Real.sqrt (2 * Real.pi) * δ) ^ d)⁻¹ := by
    have : 0 < Real.sqrt (2 * Real.pi) * δ := mul_pos (Real.sqrt_pos.mpr hpi) hδ
    positivity
  have hexp : Real.exp (-‖x‖ ^ 2 / (2 * δ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact mul_le_of_le_one_right hc hexp

/-- For $\delta > 0$ and $\mathbf{x} \ne 0$, `gaussianKernel δ x` is strictly below its peak value
at the origin. -/
theorem gaussianKernel_lt_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    gaussianKernel δ x < gaussianKernel δ (0 : EuclideanSpace ℝ (Fin d)) := by
  rw [gaussianKernel_def, gaussianKernel_zero]
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hc : 0 < ((Real.sqrt (2 * Real.pi) * δ) ^ d)⁻¹ := by
    have : 0 < Real.sqrt (2 * Real.pi) * δ := mul_pos (Real.sqrt_pos.mpr hpi) hδ
    positivity
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hexp : Real.exp (-‖x‖ ^ 2 / (2 * δ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hx_pos) (by positivity))
  exact mul_lt_of_lt_one_right hc hexp

private lemma gaussianKernel_eq_prod_coord {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel δ x =
      ∏ i : Fin d,
        ((Real.sqrt (2 * Real.pi) * δ)⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * (x.ofLp i) ^ 2)) := by
  rw [gaussianKernel_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  ring

/-- For $\delta > 0$, `gaussianKernel δ` is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_gaussianKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (gaussianKernel δ : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi) * δ)⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * t ^ 2)
  have hg : Integrable g volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * δ ^ 2))).const_mul _
  have hprod : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g (y i)) volume :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ hg
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hemp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : Integrable ((fun y : Fin d → ℝ ↦ ∏ i : Fin d, g (y i)) ∘ e) volume :=
    (hemp.integrable_comp_emb e.measurableEmbedding).mpr hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [Function.comp_def, e, g] using (gaussianKernel_eq_prod_coord δ x).symm

/-- For $\delta > 0$, the normalized $d$-dimensional Gaussian kernel integrates to $1$ over
`EuclideanSpace ℝ (Fin d)`:
$$\int_{\mathbb{R}^d} G_{\delta}(\mathbf{x})\,d\mathbf{x} = 1.$$ -/
theorem integral_gaussianKernel_eq_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianKernel δ x = 1 := by
  let g : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi) * δ)⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * t ^ 2)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hemp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have heq : (gaussianKernel δ : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ ∏ i : Fin d, g (e x i) := by
    ext x
    simpa [e, g] using gaussianKernel_eq_prod_coord δ x
  have hg_int : ∫ t : ℝ, g t = 1 := by
    dsimp only [g]
    rw [integral_const_mul, integral_gaussian (1 / (2 * δ ^ 2))]
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hc_pos : 0 < Real.sqrt (2 * Real.pi) * δ := mul_pos (Real.sqrt_pos.mpr hpi) hδ
    have hrad : Real.pi / (1 / (2 * δ ^ 2)) = (Real.sqrt (2 * Real.pi) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpi.le]
      field_simp
    rw [hrad, Real.sqrt_sq hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
  rw [heq, hemp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g (y i)),
    MeasureTheory.integral_fintype_prod_volume_eq_pow g, hg_int, one_pow]

/-! ### 3. Nonlocal Domain Localization and Anisotropic Metric Neighborhoods -/

/-- Expanded domain-localization radius $r + r_{\mathrm{obs}}$ covering the full support of every
nonlocal observation of support radius $r_{\mathrm{obs}}$ centered within distance $r$. -/
def nonlocalExpandedRadius (r r_obs : ℝ) : ℝ :=
  r + r_obs

theorem nonlocalExpandedRadius_def :
    nonlocalExpandedRadius = fun r r_obs ↦ r + r_obs := by
  rfl

@[simp, grind =]
theorem nonlocalExpandedRadius_apply (r r_obs : ℝ) :
    nonlocalExpandedRadius r r_obs = r + r_obs := by
  rfl

/-- Exact active-observation support patch around $\mathbf{x}$: the base closed ball
$\overline{B}_r(\mathbf{x})$ unioned with the support balls $\overline{B}_{r_{\mathrm{obs}}}
(\hat{\mathbf{x}}_i)$ of only those observations satisfying
$\|\mathbf{x} - \hat{\mathbf{x}}_i\| \le r$. -/
noncomputable def nonlocalExactSupportPatch {d N_y : ℕ}
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (r r_obs : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall x r ∪
    ⋃ i ∈ {i : Fin N_y | ‖x - x_obs i‖ ≤ r}, Metric.closedBall (x_obs i) r_obs

theorem nonlocalExactSupportPatch_def {d N_y : ℕ}
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (r r_obs : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalExactSupportPatch x_obs r r_obs x =
      Metric.closedBall x r ∪
        ⋃ i ∈ {i : Fin N_y | ‖x - x_obs i‖ ≤ r}, Metric.closedBall (x_obs i) r_obs := by
  rfl

@[simp, grind =]
theorem mem_nonlocalExactSupportPatch_iff {d N_y : ℕ}
    {x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)} {r r_obs : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ nonlocalExactSupportPatch x_obs r r_obs x ↔
      y ∈ Metric.closedBall x r ∨
        ∃ i : Fin N_y, ‖x - x_obs i‖ ≤ r ∧ y ∈ Metric.closedBall (x_obs i) r_obs := by
  simp [nonlocalExactSupportPatch_def]

/-- If a kernel $G$ is supported inside $\overline{B}_{r_{\mathrm{obs}}}(0)$ and an observation
center $\hat{\mathbf{x}}$ lies within distance $r$ of $\mathbf{x}$, then the shifted kernel
$\mathbf{y} \mapsto G(\hat{\mathbf{x}} - \mathbf{y})$ is supported inside the expanded closed ball
$\overline{B}_{r + r_{\mathrm{obs}}}(\mathbf{x})$. -/
theorem support_subset_closedBall_nonlocalExpandedRadius {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} {r r_obs : ℝ}
    {x x_hat : EuclideanSpace ℝ (Fin d)}
    (hsupp : Function.support G ⊆ Metric.closedBall 0 r_obs)
    (hcenter : ‖x - x_hat‖ ≤ r) :
    Function.support (fun y ↦ G (x_hat - y)) ⊆
      Metric.closedBall x (nonlocalExpandedRadius r r_obs) := by
  intro y hy
  have hmem : x_hat - y ∈ Metric.closedBall 0 r_obs := hsupp hy
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [Metric.mem_closedBall, dist_eq_norm, nonlocalExpandedRadius_apply]
  calc
    ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    _ = ‖(x - x_hat) + (x_hat - y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - x_hat‖ + ‖x_hat - y‖ := norm_add_le _ _
    _ ≤ r + r_obs := add_le_add hcenter hmem

/-- For $r_{\mathrm{obs}} \ge 0$, the exact active-observation support patch around $\mathbf{x}$
is contained in the expanded closed ball $\overline{B}_{r + r_{\mathrm{obs}}}(\mathbf{x})$. -/
theorem nonlocalExactSupportPatch_subset_closedBall {d N_y : ℕ}
    {x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)} {r r_obs : ℝ} (hr_obs : 0 ≤ r_obs)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalExactSupportPatch x_obs r r_obs x ⊆
      Metric.closedBall x (nonlocalExpandedRadius r r_obs) := by
  intro y hy
  rw [mem_nonlocalExactSupportPatch_iff] at hy
  rcases hy with hy_base | ⟨i, hi_dist, hy_obs⟩
  · exact Metric.closedBall_subset_closedBall (by simp [hr_obs]) hy_base
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy_obs ⊢
    rw [nonlocalExpandedRadius_apply]
    calc
      ‖y - x‖ = ‖(y - x_obs i) + (x_obs i - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x_obs i‖ + ‖x_obs i - x‖ := norm_add_le _ _
      _ = ‖y - x_obs i‖ + ‖x - x_obs i‖ := by rw [norm_sub_rev (x_obs i) x]
      _ ≤ r_obs + r := add_le_add hy_obs hi_dist
      _ = r + r_obs := add_comm _ _

/-- Concrete $2$-dimensional witness ($d = 2$, $N_y = 1$, $r = 1$, $r_{\mathrm{obs}} = 1/2$)
with an active observation inside the base localization ball for which
`nonlocalExactSupportPatch` is a strict subset of the uniformly expanded closed ball
$\overline{B}_{r + r_{\mathrm{obs}}}(\mathbf{x})$. -/
theorem exists_strictSubset_nonlocalExactSupportPatch :
    ∃ (x_obs : Fin 1 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      ‖x - x_obs 0‖ ≤ 1 ∧
        nonlocalExactSupportPatch x_obs 1 (1 / 2) x ⊂
          Metric.closedBall x (nonlocalExpandedRadius 1 (1 / 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let x_obs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  let y : EuclideanSpace ℝ (Fin 2) := (-(3 / 2 : ℝ)) • e0
  refine ⟨x_obs, 0, ?_, ?_⟩
  · simp [x_obs, he0_norm]
  · refine Set.ssubset_iff_exists.mpr
      ⟨nonlocalExactSupportPatch_subset_closedBall (by norm_num) 0, y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, nonlocalExpandedRadius_apply]
      simp [y, norm_smul, he0_norm]
      norm_num
    · rw [mem_nonlocalExactSupportPatch_iff]
      push Not
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp [y, norm_smul, he0_norm]
        norm_num
      · intro _
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : y - x_obs i = (-(5 / 2 : ℝ)) • e0 := by
          dsimp only [y, x_obs]
          conv_lhs => arg 2; rw [← one_smul ℝ e0]
          rw [← sub_smul]
          norm_num
        rw [hsub, norm_smul, he0_norm]
        norm_num

/-- Anisotropic metric-tensor localization neighborhood
$$N(\mathbf{x}_i; r_i, \mathbb{M}_i) =
  \left\{\mathbf{x} \in \mathbb{R}^d \;\middle|\;
    (\mathbf{x} - \mathbf{x}_i)^{\mathsf{T}} \mathbb{M}_i (\mathbf{x} - \mathbf{x}_i)
    < r_i\right\}.$$ -/
def anisotropicMetricNeighborhood {d : ℕ} (M_i : Matrix (Fin d) (Fin d) ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | dotProduct (x - x_i).ofLp (M_i *ᵥ (x - x_i).ofLp) < r_i}

theorem anisotropicMetricNeighborhood_def {d : ℕ} (M_i : Matrix (Fin d) (Fin d) ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) :
    anisotropicMetricNeighborhood M_i x_i r_i =
      {x | dotProduct (x - x_i).ofLp (M_i *ᵥ (x - x_i).ofLp) < r_i} := by
  rfl

@[simp, grind =]
theorem mem_anisotropicMetricNeighborhood_iff {d : ℕ} {M_i : Matrix (Fin d) (Fin d) ℝ}
    {x_i x : EuclideanSpace ℝ (Fin d)} {r_i : ℝ} :
    x ∈ anisotropicMetricNeighborhood M_i x_i r_i ↔
      dotProduct (x - x_i).ofLp (M_i *ᵥ (x - x_i).ofLp) < r_i := by
  rfl

/-- For $r_i > 0$, the center $\mathbf{x}_i$ belongs to
`anisotropicMetricNeighborhood M_i x_i r_i`. -/
theorem center_mem_anisotropicMetricNeighborhood {d : ℕ} (M_i : Matrix (Fin d) (Fin d) ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) {r_i : ℝ} (hr : 0 < r_i) :
    x_i ∈ anisotropicMetricNeighborhood M_i x_i r_i := by
  simp [hr]

/-- Mutual symmetry of `anisotropicMetricNeighborhood` under swapping the center and query point
for a fixed matrix $\mathbb{M}_i$. -/
theorem anisotropicMetricNeighborhood_symm {d : ℕ} (M_i : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) :
    x ∈ anisotropicMetricNeighborhood M_i y r_i ↔
      y ∈ anisotropicMetricNeighborhood M_i x r_i := by
  rw [mem_anisotropicMetricNeighborhood_iff, mem_anisotropicMetricNeighborhood_iff]
  have hneg : (y - x).ofLp = -(x - y).ofLp := by
    rw [← neg_sub x y, WithLp.ofLp_neg]
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Every anisotropic metric-tensor neighborhood `anisotropicMetricNeighborhood M_i x_i r_i` is an
open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_anisotropicMetricNeighborhood {d : ℕ} (M_i : Matrix (Fin d) (Fin d) ℝ)
    (x_i : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) :
    IsOpen (anisotropicMetricNeighborhood M_i x_i r_i) := by
  have hsum_cont : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j ∈ s, Continuous (g j)) → Continuous (fun x ↦ ∑ j ∈ s, g j x) := by
    intro s g hg
    induction s using Finset.cons_induction_on with
    | empty => simpa using continuous_const
    | cons _ _ _ ih =>
      rw [Finset.forall_mem_cons] at hg
      simp_rw [Finset.sum_cons]
      exact hg.1.add (ih hg.2)
  have hcont_coord : ∀ j : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x - x_i).ofLp j) := fun j ↦ by
    have heq_j : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x - x_i).ofLp j) =
        fun x ↦ x.ofLp j - x_i.ofLp j := by ext x; simp
    rw [heq_j]
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sub continuous_const
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      dotProduct (x - x_i).ofLp (M_i *ᵥ (x - x_i).ofLp)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        dotProduct (x - x_i).ofLp (M_i *ᵥ (x - x_i).ofLp)) =
        fun x ↦ ∑ j : Fin d, (x - x_i).ofLp j * ∑ k : Fin d, M_i j k * (x - x_i).ofLp k := by
      ext x
      simp [dotProduct, Matrix.mulVec]
    rw [heq]
    exact hsum_cont _ _ fun j _ ↦
      (hcont_coord j).mul (hsum_cont _ _ fun k _ ↦
        continuous_const.mul (hcont_coord k))
  exact isOpen_Iio.preimage hcont

/-- When $\mathbb{M}_i$ is positive semidefinite, `anisotropicMetricNeighborhood M_i x_i r_i` is
convex. -/
theorem convex_anisotropicMetricNeighborhood {d : ℕ} {M_i : Matrix (Fin d) (Fin d) ℝ}
    (hM : M_i.PosSemidef) (x_i : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) :
    Convex ℝ (anisotropicMetricNeighborhood M_i x_i r_i) := by
  intro x hx y hy a b ha hb hab
  rw [mem_anisotropicMetricNeighborhood_iff] at hx hy ⊢
  let u : Fin d → ℝ := (x - x_i).ofLp
  let v : Fin d → ℝ := (y - x_i).ofLp
  have hcomb : (a • x + b • y - x_i).ofLp = a • u + b • v := by
    have hvec : a • x + b • y - x_i = a • (x - x_i) + b • (y - x_i) := by
      calc
        a • x + b • y - x_i = a • x + b • y - (a + b) • x_i := by rw [hab, one_smul]
        _ = a • (x - x_i) + b • (y - x_i) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hvec, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  rw [hcomb]
  have hident :
      a * dotProduct u (M_i *ᵥ u) + b * dotProduct v (M_i *ᵥ v) -
        dotProduct (a • u + b • v) (M_i *ᵥ (a • u + b • v)) =
        a * b * dotProduct (u - v) (M_i *ᵥ (u - v)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct,
      smul_eq_mul]
    rw [show b = 1 - a by linarith]
    ring
  have hnonneg : 0 ≤ a * b * dotProduct (u - v) (M_i *ᵥ (u - v)) :=
    mul_nonneg (mul_nonneg ha hb) (by simpa using hM.dotProduct_mulVec_nonneg (u - v))
  have hq_le : dotProduct (a • u + b • v) (M_i *ᵥ (a • u + b • v)) ≤
      a * dotProduct u (M_i *ᵥ u) + b * dotProduct v (M_i *ᵥ v) := by linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    linarith
  · have hlt1 : a * dotProduct u (M_i *ᵥ u) < a * r_i := mul_lt_mul_of_pos_left hx ha_pos
    have hle2 : b * dotProduct v (M_i *ᵥ v) ≤ b * r_i := mul_le_mul_of_nonneg_left hy.le hb
    calc
      dotProduct (a • u + b • v) (M_i *ᵥ (a • u + b • v))
        ≤ a * dotProduct u (M_i *ᵥ u) + b * dotProduct v (M_i *ᵥ v) := hq_le
      _ < a * r_i + b * r_i := add_lt_add_of_lt_of_le hlt1 hle2
      _ = (a + b) * r_i := (add_mul a b r_i).symm
      _ = r_i := by rw [hab, one_mul]

/-- At the identity metric tensor $\mathbb{M}_i = I$ with $r_i > 0$,
`anisotropicMetricNeighborhood 1 x_i r_i` reduces to the Euclidean ball
$B_{\sqrt{r_i}}(\mathbf{x}_i)$. -/
theorem anisotropicMetricNeighborhood_one_eq_ball {d : ℕ}
    (x_i : EuclideanSpace ℝ (Fin d)) {r_i : ℝ} (hr : 0 < r_i) :
    anisotropicMetricNeighborhood (1 : Matrix (Fin d) (Fin d) ℝ) x_i r_i =
      Metric.ball x_i (Real.sqrt r_i) := by
  ext x
  rw [mem_anisotropicMetricNeighborhood_iff, Metric.mem_ball, dist_eq_norm, Matrix.one_mulVec]
  have hnorm_sq : dotProduct (x - x_i).ofLp (x - x_i).ofLp = ‖x - x_i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm_sq]
  conv_lhs => rw [← Real.sq_sqrt hr.le]
  exact sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Loewner-order antitonicity of `anisotropicMetricNeighborhood`: if $\mathbb{M}_2 - \mathbb{M}_1$
is positive semidefinite, then increasing the metric tensor shrinks the localization
neighborhood. -/
theorem anisotropicMetricNeighborhood_anti_loewner {d : ℕ}
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (hM : (M₂ - M₁).PosSemidef)
    (x_i : EuclideanSpace ℝ (Fin d)) (r_i : ℝ) :
    anisotropicMetricNeighborhood M₂ x_i r_i ⊆
      anisotropicMetricNeighborhood M₁ x_i r_i := by
  intro x hx
  rw [mem_anisotropicMetricNeighborhood_iff] at hx ⊢
  have hdiff : 0 ≤ dotProduct (x - x_i).ofLp ((M₂ - M₁) *ᵥ (x - x_i).ofLp) := by
    simpa using hM.dotProduct_mulVec_nonneg (x - x_i).ofLp
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hdiff
  linarith

end Papers.arxiv_2502_09754
