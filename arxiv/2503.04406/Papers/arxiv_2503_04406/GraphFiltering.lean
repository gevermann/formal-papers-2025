module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park,
   Won-Yong Shin, "Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal
   Recommendation", arXiv:2503.04406 (v3), https://arxiv.org/abs/2503.04406. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Preliminaries on Graph Signal Processing and Graph Filtering

This module formalizes Section 3.1 of `arXiv:2503.04406v3` ("Training-free Adjustable Polynomial
Graph Filtering for Ultra-fast Multimodal Recommendation" by Roh, Kim, Park, and Shin) under
standard Lean axioms.

## Source Correspondence
- **Eq. (1) (Graph smoothness)**: `simpleGraphSmoothness` and `weightedGraphSmoothness` measure
  the total squared variation `∑ i j, A i j * (x i - x j) ^ 2` of a graph signal `x`. We prove
  `simpleGraphSmoothness_eq_two_mul_dotProduct_lapMatrix` and
  `weightedGraphSmoothness_eq_two_mul_dotProduct_outLaplacian`, showing that the double sum over
  ordered pairs equals `2 * (x ⬝ᵥ (L *ᵥ x))`. The paper's Eq. (1) omits this factor of `2` (or
  equivalently sums over unordered edges `{i, j}`);
  `dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset` and `eq_one_smoothness_counterexample` document
  this discrepancy on `K₂`.
- **Graph Fourier Transform (GFT)**: `graphFourierTransform` (`Uᵀ *ᵥ x`) and
  `inverseGraphFourierTransform` (`U *ᵥ xhat`) from the orthogonal eigenbasis `U` of a real
  Hermitian matrix `L`, together with inversion
  (`inverseGraphFourierTransform_graphFourierTransform`,
  `graphFourierTransform_inverseGraphFourierTransform`), Parseval's identity
  (`dotProduct_graphFourierTransform`), and `spectral_decomp_laplacian`.
- **Definition 1 (Graph filter)**: `graphFilter` realizes `U * diagonal (h ∘ λ) * Uᵀ`, proved
  equal to Mathlib's continuous functional calculus `cfc h L` (`graphFilter_eq_cfc`), yielding
  Hermiticity, algebraic homomorphism identities, polynomial bridge `aeval_eq_graphFilter`,
  spectral mapping `eigenvalues_graphFilter`, and trace/eigenvector formulas.
- **Definition 2 (Graph convolution)**: `graphConv` defines `graphFilter hL h *ᵥ x`, shown
  equal to the spectral-domain multiplication form (`graphConv_eq_inverseGFT`) and `cfc h L *ᵥ x`.
-/

public section

namespace Papers.arxiv_2503_04406

open Matrix
open scoped Polynomial

section Smoothness

variable {V : Type*} [Fintype V]

/-- Double-sum quadratic smoothness of a real signal `x` on a finite simple graph `G`, weighted by
its adjacency matrix `G.adjMatrix ℝ`. -/
def simpleGraphSmoothness (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (x i - x j) ^ 2

/-- Definitional expansion of `simpleGraphSmoothness`. -/
theorem simpleGraphSmoothness_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    simpleGraphSmoothness G x = ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (x i - x j) ^ 2 := by
  rfl

/-- Indicator-sum formula for `simpleGraphSmoothness`. -/
@[simp]
theorem simpleGraphSmoothness_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    simpleGraphSmoothness G x = ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
  simp [simpleGraphSmoothness_def]

/-- Graph smoothness on a simple graph is always nonnegative. -/
theorem simpleGraphSmoothness_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ simpleGraphSmoothness G x := by
  rw [simpleGraphSmoothness_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> positivity

/-- Double-sum quadratic smoothness of a real signal `x` with respect to a real weight matrix
`A`. -/
def weightedGraphSmoothness (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2

/-- Definitional expansion of `weightedGraphSmoothness`. -/
theorem weightedGraphSmoothness_def (A : Matrix V V ℝ) (x : V → ℝ) :
    weightedGraphSmoothness A x = ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 := by
  rfl

/-- Simple-graph smoothness agrees with weighted smoothness for the adjacency matrix. -/
theorem simpleGraphSmoothness_eq_weightedGraphSmoothness (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    simpleGraphSmoothness G x = weightedGraphSmoothness (G.adjMatrix ℝ) x := by
  rfl

/-- Weighted graph smoothness is nonnegative whenever all edge weights are nonnegative. -/
theorem weightedGraphSmoothness_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (x : V → ℝ) :
    0 ≤ weightedGraphSmoothness A x := by
  rw [weightedGraphSmoothness_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (sq_nonneg _)

/-- The ordered double-sum smoothness on a simple graph equals twice the Laplacian quadratic
form `x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)`. -/
theorem simpleGraphSmoothness_eq_two_mul_dotProduct_lapMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    simpleGraphSmoothness G x = 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
  rw [simpleGraphSmoothness_apply, G.dotProduct_lapMatrix_mulVec_eq_half_sum x]
  ring

/-- For a symmetric weight matrix `A`, the ordered double-sum smoothness equals twice the
out-Laplacian quadratic form `x ⬝ᵥ (A.outLaplacian *ᵥ x)`. -/
theorem weightedGraphSmoothness_eq_two_mul_dotProduct_outLaplacian [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    weightedGraphSmoothness A x = 2 * (x ⬝ᵥ (A.outLaplacian *ᵥ x)) := by
  rw [weightedGraphSmoothness_def,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hA.isWeightBalanced x]
  ring

/-- The Laplacian quadratic form `x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)` equals the unordered sum over
edges `{u, v}` of `(x u - x v) ^ 2`. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩ e :=
  G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x

/-- The ordered double-sum smoothness equals twice the unordered edge sum of squared signal
differences. -/
theorem simpleGraphSmoothness_eq_two_mul_sum_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    simpleGraphSmoothness G x =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩ e := by
  classical
  rw [simpleGraphSmoothness_eq_two_mul_dotProduct_lapMatrix,
    dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset]

/-- Explicit two-vertex counterexample showing that the ordered double-sum smoothness equals twice
the Laplacian quadratic form and strictly differs from the unscaled quadratic form. -/
theorem eq_one_smoothness_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → ℝ := ![1, 0]
    simpleGraphSmoothness G x = 2 ∧
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 1 ∧
      simpleGraphSmoothness G x ≠ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  intro G x
  have hsmooth : simpleGraphSmoothness G x = 2 := by
    rw [simpleGraphSmoothness_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [G, x]
    norm_num
  have hquad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 1 := by
    have h2 := simpleGraphSmoothness_eq_two_mul_dotProduct_lapMatrix G x
    linarith
  exact ⟨hsmooth, hquad, by linarith⟩

end Smoothness

section GraphFourierTransform

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian)

/-- Graph Fourier transform (GFT) of a signal `x : V → ℝ` with respect to an orthonormal
eigenbasis `hL.eigenvectorUnitary` of a real Hermitian matrix `L`. -/
noncomputable def graphFourierTransform (x : V → ℝ) : V → ℝ :=
  (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x

/-- Definitional expansion of `graphFourierTransform`. -/
theorem graphFourierTransform_def (x : V → ℝ) :
    graphFourierTransform hL x = (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x := by
  rfl

/-- Inverse graph Fourier transform of a spectral-domain signal `xhat : V → ℝ` with respect to an
orthonormal eigenbasis `hL.eigenvectorUnitary` of a real Hermitian matrix `L`. -/
noncomputable def inverseGraphFourierTransform (xhat : V → ℝ) : V → ℝ :=
  (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ xhat

/-- Definitional expansion of `inverseGraphFourierTransform`. -/
theorem inverseGraphFourierTransform_def (xhat : V → ℝ) :
    inverseGraphFourierTransform hL xhat = (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ xhat := by
  rfl

private theorem eigenvectorUnitary_mul_transpose :
    (hL.eigenvectorUnitary : Matrix V V ℝ) * (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
  have hstar : (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ =
      star (hL.eigenvectorUnitary : Matrix V V ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  exact Unitary.coe_mul_star_self hL.eigenvectorUnitary

private theorem eigenvectorUnitary_transpose_mul :
    (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ * (hL.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
  have hstar : (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ =
      star (hL.eigenvectorUnitary : Matrix V V ℝ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  exact Unitary.coe_star_mul_self hL.eigenvectorUnitary

/-- Applying the inverse graph Fourier transform after the graph Fourier transform recovers the
original graph signal. -/
theorem inverseGraphFourierTransform_graphFourierTransform (x : V → ℝ) :
    inverseGraphFourierTransform hL (graphFourierTransform hL x) = x := by
  rw [inverseGraphFourierTransform_def, graphFourierTransform_def, Matrix.mulVec_mulVec,
    eigenvectorUnitary_mul_transpose, Matrix.one_mulVec]

/-- Applying the graph Fourier transform after the inverse graph Fourier transform recovers the
spectral-domain signal. -/
theorem graphFourierTransform_inverseGraphFourierTransform (xhat : V → ℝ) :
    graphFourierTransform hL (inverseGraphFourierTransform hL xhat) = xhat := by
  rw [graphFourierTransform_def, inverseGraphFourierTransform_def, Matrix.mulVec_mulVec,
    eigenvectorUnitary_transpose_mul, Matrix.one_mulVec]

/-- Parseval identity: the graph Fourier transform preserves Euclidean inner products. -/
theorem dotProduct_graphFourierTransform (x y : V → ℝ) :
    graphFourierTransform hL x ⬝ᵥ graphFourierTransform hL y = x ⬝ᵥ y := by
  simp_rw [graphFourierTransform_def]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    eigenvectorUnitary_mul_transpose, Matrix.one_mulVec]

/-- Parseval identity for the inverse graph Fourier transform. -/
theorem dotProduct_inverseGraphFourierTransform (xhat yhat : V → ℝ) :
    inverseGraphFourierTransform hL xhat ⬝ᵥ inverseGraphFourierTransform hL yhat =
      xhat ⬝ᵥ yhat := by
  calc
    inverseGraphFourierTransform hL xhat ⬝ᵥ inverseGraphFourierTransform hL yhat
        = graphFourierTransform hL (inverseGraphFourierTransform hL xhat) ⬝ᵥ
            graphFourierTransform hL (inverseGraphFourierTransform hL yhat) :=
      (dotProduct_graphFourierTransform hL _ _).symm
    _ = xhat ⬝ᵥ yhat := by
      simp_rw [graphFourierTransform_inverseGraphFourierTransform]

/-- Real spectral decomposition `L = U * Λ * Uᵀ` of a real Hermitian matrix `L`. -/
theorem spectral_decomp_laplacian :
    L = (hL.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hL.eigenvalues *
      (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  conv_lhs => rw [hL.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp

end GraphFourierTransform

section GraphFilterAndConv

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian)

/-- Spectral graph filter `H(L) = U * diag(h(λ₁), ..., h(λₙ)) * Uᵀ` associated with a real
Hermitian matrix `L` and frequency response function `h : ℝ → ℝ`. -/
noncomputable def graphFilter (h : ℝ → ℝ) : Matrix V V ℝ :=
  (hL.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal (fun i ↦ h (hL.eigenvalues i)) *
    (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ

/-- Definitional expansion of `graphFilter`. -/
theorem graphFilter_def (h : ℝ → ℝ) :
    graphFilter hL h =
      (hL.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal (fun i ↦ h (hL.eigenvalues i)) *
        (hL.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  rfl

/-- Bridge between the spectral graph filter `graphFilter hL h` and Mathlib's continuous
functional calculus `cfc h L`. -/
theorem graphFilter_eq_cfc (h : ℝ → ℝ) : graphFilter hL h = cfc h L := by
  rw [Matrix.IsHermitian.cfc_eq hL h, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, graphFilter_def]
  simp [Function.comp_def]

private theorem continuousOn_spectrum_real (L : Matrix V V ℝ) (h : ℝ → ℝ) :
    ContinuousOn h (spectrum ℝ L) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- Every graph filter of a real Hermitian matrix is Hermitian. -/
theorem isHermitian_graphFilter (h : ℝ → ℝ) : (graphFilter hL h).IsHermitian := by
  rw [graphFilter_eq_cfc]
  exact cfc_predicate h L

/-- Every graph filter of a real Hermitian matrix is symmetric. -/
theorem isSymm_graphFilter (h : ℝ → ℝ) : (graphFilter hL h).IsSymm :=
  (isHermitian_graphFilter hL h).isSymm

/-- Graph filters depend only on the values of the frequency response on `spectrum ℝ L`. -/
theorem graphFilter_congr {f g : ℝ → ℝ} (hfg : ∀ t ∈ spectrum ℝ L, f t = g t) :
    graphFilter hL f = graphFilter hL g := by
  rw [graphFilter_eq_cfc, graphFilter_eq_cfc]
  exact cfc_congr hfg

/-- Graph filters depend only on the values of the frequency response at `hL.eigenvalues`. -/
theorem graphFilter_congr_eigenvalues {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hL.eigenvalues i) = g (hL.eigenvalues i)) :
    graphFilter hL f = graphFilter hL g := by
  rw [graphFilter_def, graphFilter_def]
  congr 2
  ext i j
  simp [hfg]

/-- The zero frequency response produces the zero matrix. -/
theorem graphFilter_zero : graphFilter hL (fun _ ↦ 0) = 0 := by
  rw [graphFilter_eq_cfc, cfc_const_zero]

/-- The constant-one frequency response produces the identity matrix. -/
theorem graphFilter_one : graphFilter hL (fun _ ↦ 1) = 1 := by
  rw [graphFilter_eq_cfc]
  exact cfc_const_one ℝ L

/-- A constant frequency response produces a scalar multiple of the identity matrix. -/
theorem graphFilter_const (c : ℝ) : graphFilter hL (fun _ ↦ c) = c • (1 : Matrix V V ℝ) := by
  rw [graphFilter_eq_cfc, cfc_const c L hL.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- The identity frequency response `id` recovers the matrix `L`. -/
theorem graphFilter_id : graphFilter hL id = L := by
  rw [graphFilter_eq_cfc]
  exact cfc_id ℝ L

/-- The linear frequency response `fun t ↦ t` recovers the matrix `L`. -/
theorem graphFilter_id' : graphFilter hL (fun t ↦ t) = L :=
  graphFilter_id hL

/-- Pointwise addition of frequency responses corresponds to matrix addition of graph filters. -/
theorem graphFilter_add (f g : ℝ → ℝ) :
    graphFilter hL (fun t ↦ f t + g t) = graphFilter hL f + graphFilter hL g := by
  simp_rw [graphFilter_eq_cfc]
  exact cfc_add L f g (continuousOn_spectrum_real L f) (continuousOn_spectrum_real L g)

/-- Pointwise subtraction of frequency responses corresponds to matrix subtraction of filters. -/
theorem graphFilter_sub (f g : ℝ → ℝ) :
    graphFilter hL (fun t ↦ f t - g t) = graphFilter hL f - graphFilter hL g := by
  simp_rw [graphFilter_eq_cfc]
  exact cfc_sub f g L (continuousOn_spectrum_real L f) (continuousOn_spectrum_real L g)

/-- Pointwise negation of frequency responses corresponds to matrix negation of graph filters. -/
theorem graphFilter_neg (f : ℝ → ℝ) :
    graphFilter hL (fun t ↦ -f t) = -graphFilter hL f := by
  simp_rw [graphFilter_eq_cfc]
  exact cfc_neg f L

/-- Scalar multiplication of a frequency response corresponds to scalar multiplication of the
graph filter. -/
theorem graphFilter_smul (c : ℝ) (f : ℝ → ℝ) :
    graphFilter hL (fun t ↦ c * f t) = c • graphFilter hL f := by
  simp_rw [graphFilter_eq_cfc]
  exact cfc_const_mul c f L (continuousOn_spectrum_real L f)

/-- Pointwise multiplication of frequency responses corresponds to matrix multiplication of graph
filters. -/
theorem graphFilter_mul (f g : ℝ → ℝ) :
    graphFilter hL (fun t ↦ f t * g t) = graphFilter hL f * graphFilter hL g := by
  simp_rw [graphFilter_eq_cfc]
  exact cfc_mul f g L (continuousOn_spectrum_real L f) (continuousOn_spectrum_real L g)

/-- Raising a graph filter to power `k` corresponds to raising its frequency response to power
`k`. -/
theorem graphFilter_pow (h : ℝ → ℝ) (k : ℕ) :
    (graphFilter hL h) ^ k = graphFilter hL (fun t ↦ (h t) ^ k) := by
  simp_rw [graphFilter_eq_cfc]
  exact (cfc_pow h k L (continuousOn_spectrum_real L h) hL.isSelfAdjoint).symm

/-- Finite sums of graph filters equal the graph filter of the pointwise sum of responses. -/
theorem graphFilter_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    ∑ k ∈ s, graphFilter hL (f k) = graphFilter hL (fun t ↦ ∑ k ∈ s, f k t) := by
  induction s using Finset.cons_induction with
  | empty => simp [graphFilter_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, ih]
    simp only [Finset.sum_cons]
    rw [← graphFilter_add]

/-- Polynomial combinations of powers of `graphFilter hL g` equal the graph filter of the
corresponding polynomial combination of frequency responses. -/
theorem graphFilter_sum (s : Finset ℕ) (c : ℕ → ℝ) (g : ℝ → ℝ) :
    ∑ k ∈ s, c k • (graphFilter hL g) ^ k =
      graphFilter hL (fun t ↦ ∑ k ∈ s, c k * (g t) ^ k) := by
  have hterm : ∀ k : ℕ, c k • (graphFilter hL g) ^ k = graphFilter hL (fun t ↦ c k * (g t) ^ k) :=
    fun k ↦ by rw [graphFilter_pow, graphFilter_smul]
  simp_rw [hterm]
  exact graphFilter_finset_sum hL s (fun k t ↦ c k * (g t) ^ k)

/-- Matrix polynomial evaluation `Polynomial.aeval L p` equals the graph filter with frequency
response `p.eval`. -/
theorem aeval_eq_graphFilter (p : ℝ[X]) :
    Polynomial.aeval L p = graphFilter hL (fun t ↦ p.eval t) := by
  rw [graphFilter_eq_cfc]
  exact (cfc_polynomial p L hL.isSelfAdjoint).symm

/-- Graph convolution of a graph signal `x : V → ℝ` by the spectral graph filter `graphFilter hL
h`. -/
noncomputable def graphConv (h : ℝ → ℝ) (x : V → ℝ) : V → ℝ :=
  graphFilter hL h *ᵥ x

/-- Definitional expansion of `graphConv`. -/
theorem graphConv_def (h : ℝ → ℝ) (x : V → ℝ) :
    graphConv hL h x = graphFilter hL h *ᵥ x := by
  rfl

/-- Spectral-domain representation of graph convolution using the GFT and inverse GFT. -/
theorem graphConv_eq_inverseGFT (h : ℝ → ℝ) (x : V → ℝ) :
    graphConv hL h x =
      inverseGraphFourierTransform hL
        (Matrix.diagonal (fun i ↦ h (hL.eigenvalues i)) *ᵥ graphFourierTransform hL x) := by
  rw [graphConv_def, graphFilter_def, inverseGraphFourierTransform_def, graphFourierTransform_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Applying the graph Fourier transform to `graphConv hL h x` multiplies each spectral
coefficient by `h (hL.eigenvalues i)`. -/
theorem graphFourierTransform_graphConv (h : ℝ → ℝ) (x : V → ℝ) :
    graphFourierTransform hL (graphConv hL h x) =
      Matrix.diagonal (fun i ↦ h (hL.eigenvalues i)) *ᵥ graphFourierTransform hL x := by
  rw [graphConv_eq_inverseGFT, graphFourierTransform_inverseGraphFourierTransform]

/-- Graph convolution expressed via Mathlib's continuous functional calculus `cfc h L`. -/
theorem graphConv_eq_cfc_mulVec (h : ℝ → ℝ) (x : V → ℝ) :
    graphConv hL h x = cfc h L *ᵥ x := by
  rw [graphConv_def, graphFilter_eq_cfc]

/-- The real spectrum of `graphFilter hL h` is the image of `spectrum ℝ L` under `h`. -/
theorem spectrum_graphFilter (h : ℝ → ℝ) :
    spectrum ℝ (graphFilter hL h) = h '' spectrum ℝ L := by
  rw [graphFilter_eq_cfc]
  exact cfc_map_spectrum (ha := hL.isSelfAdjoint) (hf := continuousOn_spectrum_real L h)

/-- The real spectrum of `graphFilter hL h` equals `{h (hL.eigenvalues i) | i : V}`. -/
theorem eigenvalues_graphFilter (h : ℝ → ℝ) :
    spectrum ℝ (graphFilter hL h) = h '' Set.range hL.eigenvalues := by
  rw [spectrum_graphFilter, hL.spectrum_real_eq_range_eigenvalues]

/-- The trace of a graph filter equals the sum of the transformed eigenvalues. -/
theorem trace_graphFilter (h : ℝ → ℝ) :
    (graphFilter hL h).trace = ∑ i, h (hL.eigenvalues i) := by
  rw [graphFilter_eq_cfc]
  exact hL.trace_cfc h

/-- The characteristic polynomial of `graphFilter hL h` splits over the filtered eigenvalues. -/
theorem charpoly_graphFilter (h : ℝ → ℝ) :
    (graphFilter hL h).charpoly = ∏ i, (Polynomial.X - Polynomial.C (h (hL.eigenvalues i))) := by
  rw [graphFilter_eq_cfc]
  exact hL.charpoly_cfc_eq h

/-- Each orthonormal eigenvector `hL.eigenvectorBasis i` of `L` is an eigenvector of
`graphFilter hL h` with eigenvalue `h (hL.eigenvalues i)`. -/
theorem graphFilter_mulVec_eigenvectorBasis (h : ℝ → ℝ) (i : V) :
    graphFilter hL h *ᵥ ⇑(hL.eigenvectorBasis i) =
      h (hL.eigenvalues i) • ⇑(hL.eigenvectorBasis i) := by
  rw [graphFilter_eq_cfc]
  have heig : Matrix.toEuclideanLin L (hL.eigenvectorBasis i) =
      hL.eigenvalues i • hL.eigenvectorBasis i := by
    ext j
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul]
    exact congrFun (hL.mulVec_eigenvectorBasis i) j
  have hcfc := hL.toEuclideanLin_cfc_apply_of_apply_eq_smul h heig
  ext j
  have hj := congrFun (congrArg WithLp.ofLp hcfc) j
  rw [Matrix.toLpLin_apply, WithLp.ofLp_smul] at hj
  exact hj

end GraphFilterAndConv

end Papers.arxiv_2503_04406

end
