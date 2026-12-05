module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Sule, Wojciech Czaja, "Neumann
   eigenmaps for landmark embedding", arXiv:2502.06689 (v1), https://arxiv.org/abs/2502.06689.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2502_06689.NeumannEigenmaps
public import Papers.arxiv_2502_06689.NeumannSpectrum

import Mathlib.Tactic.FinCases

/-!
# Benchmark Subgraphs, Joint Non-Vacuity Witness, and Sharpness Counterexamples

This module constructs explicit positive-weight connected graph benchmarks for *Neumann eigenmaps
for landmark embedding* (`arXiv:2502.06689v1`), verifies joint intended-domain non-vacuity of all
spectral, boundary, and Markov-chain hypotheses and conclusions, and establishes concrete
counterexamples documenting formula discrepancies in Section 3, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06689.supportGraph`, `Papers.arxiv_2502_06689.triangleLandmarkWeight`,
  `Papers.arxiv_2502_06689.triangleLandmarkSet`: asymmetric positive-weight complete $3$-vertex
  graph with landmark subset $S = \{0, 1\}$ and boundary $\delta S = \{2\}$, together with exact
  degrees, reflecting transition matrix entries, Neumann eigenvalues
  $(\sigma_0, \sigma_1) = (1, -7/18)$, and $\lambda_1^N = 25/18$.
* `Papers.arxiv_2502_06689.triangleInitialLaw`, `Papers.arxiv_2502_06689.triangleChainLaw`,
  `Papers.arxiv_2502_06689.exists_joint_neumann_eigenmap_witness`: explicit path-space Markov
  chain realization confirming joint satisfiability of all graph, variational, spectral, and
  conditional-probability diffusion distance hypotheses with positive diffusion distance
  $245/1944$ at $t = 1$.
* `Papers.arxiv_2502_06689.counterexample_unsquared_diffusion_distance`,
  `Papers.arxiv_2502_06689.counterexample_leftMap_ne_diffusion_distances`: explicit evaluations
  on `(triangleLandmarkWeight, triangleLandmarkSet)` showing that un-squared transition differences
  are strictly negative and that left-eigenvector coordinates $Y = T_S^{1/2} U$ yield squared
  distance $98/135$, differing from the forward diffusion distance $245/1944$ and both column sums
  $55/243$ and $25/27$.
* `Papers.arxiv_2502_06689.counterexample_sqrtDeg_rescaling_eigenproblem`,
  `Papers.arxiv_2502_06689.completeFourWeight`,
  `Papers.arxiv_2502_06689.completeFourLandmarkSet`,
  `Papers.arxiv_2502_06689.ambientDegExtend`,
  `Papers.arxiv_2502_06689.counterexample_ambient_degree_extension_not_neumann`,
  `Papers.arxiv_2502_06689.counterexample_unscaled_nystrom_ne_rescaledNeumannExtend`: explicit
  checks for the Remark 3.2 eigenvector rescaling $T_S^{-1/2} g$ versus $T_S^{1/2} g$ and the
  boundary-degree ratio $d(x) / \partial d(x) = 3/2$ on $K_4$ when $\partial d(x) < d(x)$.

## Source correspondence

* Section 2, Theorem 2.1, and Section 3, Propositions 3.1–3.2, Definition 3.3, Theorem 3.3,
  Remark 3.2, and Appendix D (`main.tex` lines 70–135, 211–266, 383–395).
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2502_06689

/-! ### Support Graph and Asymmetric Positive-Weight $K_3$ Benchmark -/

section AsymmetricTriangleBenchmark

/-- Support simple graph on $V$ whose edges join distinct vertices with positive weight in $W$ or
$W^\top$. -/
@[expose] def supportGraph {V : Type*} (W : Matrix V V ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j ↦ 0 < W i j

/-- Definitional unfolding of `supportGraph`. -/
theorem supportGraph_def {V : Type*} (W : Matrix V V ℝ) :
    supportGraph W = SimpleGraph.fromRel fun i j ↦ 0 < W i j := rfl

/-- Adjacency characterization for `supportGraph W`. -/
@[simp, grind =]
theorem supportGraph_adj {V : Type*} (W : Matrix V V ℝ) (i j : V) :
    (supportGraph W).Adj i j ↔ i ≠ j ∧ (0 < W i j ∨ 0 < W j i) :=
  SimpleGraph.fromRel_adj _ i j

/-- Asymmetric positive-weight complete $3$-vertex matrix on `Fin 3` with loopless diagonal and
off-diagonal edge weights $W(0, 1) = 1$, $W(0, 2) = 1$, and $W(1, 2) = 2$. -/
@[expose] def triangleLandmarkWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
    else 1

/-- Definitional unfolding of `triangleLandmarkWeight`. -/
theorem triangleLandmarkWeight_def :
    triangleLandmarkWeight =
      Matrix.of fun i j ↦
        if i = j then 0
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
        else 1 := rfl

/-- Diagonal entries of `triangleLandmarkWeight` vanish. -/
@[simp, grind =]
theorem triangleLandmarkWeight_diag_zero (i : Fin 3) :
    triangleLandmarkWeight i i = 0 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 0 1 = 1`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_zero_one : triangleLandmarkWeight 0 1 = 1 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 1 0 = 1`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_one_zero : triangleLandmarkWeight 1 0 = 1 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 0 2 = 1`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_zero_two : triangleLandmarkWeight 0 2 = 1 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 2 0 = 1`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_two_zero : triangleLandmarkWeight 2 0 = 1 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 1 2 = 2`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_one_two : triangleLandmarkWeight 1 2 = 2 := by
  simp [triangleLandmarkWeight]

/-- Off-diagonal entry `triangleLandmarkWeight 2 1 = 2`. -/
@[simp, grind =]
theorem triangleLandmarkWeight_two_one : triangleLandmarkWeight 2 1 = 2 := by
  simp [triangleLandmarkWeight]

/-- Symmetry of `triangleLandmarkWeight`. -/
theorem isSymm_triangleLandmarkWeight : triangleLandmarkWeight.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise nonnegativity of `triangleLandmarkWeight`. -/
theorem triangleLandmarkWeight_nonneg (i j : Fin 3) : 0 ≤ triangleLandmarkWeight i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Strict positivity of all off-diagonal entries of `triangleLandmarkWeight`. -/
theorem triangleLandmarkWeight_offDiag_pos (i j : Fin 3) (hij : i ≠ j) :
    0 < triangleLandmarkWeight i j := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The support graph of `triangleLandmarkWeight` is the complete graph `⊤` on `Fin 3`. -/
theorem supportGraph_triangleLandmarkWeight :
    supportGraph triangleLandmarkWeight = (⊤ : SimpleGraph (Fin 3)) := by
  ext i j
  rw [supportGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, Or.inl (triangleLandmarkWeight_offDiag_pos i j hij)⟩⟩

/-- Connectedness of `supportGraph triangleLandmarkWeight`. -/
theorem connected_supportGraph_triangleLandmarkWeight :
    (supportGraph triangleLandmarkWeight).Connected := by
  rw [supportGraph_triangleLandmarkWeight]
  exact SimpleGraph.connected_top

/-- Two-vertex landmark subset $S = \{0, 1\} \subseteq \mathrm{Fin}\; 3$. -/
@[expose] def triangleLandmarkSet : Finset (Fin 3) := {0, 1}

/-- Definitional unfolding of `triangleLandmarkSet`. -/
theorem triangleLandmarkSet_def : triangleLandmarkSet = ({0, 1} : Finset (Fin 3)) := rfl

/-- Cardinality $|S| = 2$ of `triangleLandmarkSet`. -/
@[simp, grind =]
theorem card_triangleLandmarkSet : triangleLandmarkSet.card = 2 := by
  decide

private theorem sum_triangleLandmarkSet (f : triangleLandmarkSet → ℝ) :
    ∑ x : triangleLandmarkSet, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset triangleLandmarkSet) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp [triangleLandmarkSet] at hx <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

/-- Ambient degree $d(0) = 2$ in `triangleLandmarkWeight`. -/
@[simp, grind =]
theorem vertexDegree_triangleLandmarkWeight_zero :
    vertexDegree triangleLandmarkWeight 0 = 2 := by
  rw [vertexDegree_eq_sum, Fin.sum_univ_three]
  norm_num

/-- Ambient degree $d(1) = 3$ in `triangleLandmarkWeight`. -/
@[simp, grind =]
theorem vertexDegree_triangleLandmarkWeight_one :
    vertexDegree triangleLandmarkWeight 1 = 3 := by
  rw [vertexDegree_eq_sum, Fin.sum_univ_three]
  norm_num

/-- Ambient degree $d(2) = 3$ in `triangleLandmarkWeight`. -/
@[simp, grind =]
theorem vertexDegree_triangleLandmarkWeight_two :
    vertexDegree triangleLandmarkWeight 2 = 3 := by
  rw [vertexDegree_eq_sum, Fin.sum_univ_three]
  norm_num

/-- Strict positivity of ambient degrees on `triangleLandmarkSet`. -/
theorem vertexDegree_triangleLandmarkWeight_pos :
    ∀ x ∈ triangleLandmarkSet, 0 < vertexDegree triangleLandmarkWeight x := by
  intro x hx
  fin_cases x <;> simp [triangleLandmarkSet] at hx <;> norm_num

/-- Non-constant ambient vertex degrees ($2 \ne 3$) on `triangleLandmarkSet`. -/
theorem vertexDegree_triangleLandmarkWeight_ne :
    vertexDegree triangleLandmarkWeight 0 ≠ vertexDegree triangleLandmarkWeight 1 := by
  norm_num

/-- Subgraph volume $\mathrm{vol}(S) = 5$ of `triangleLandmarkSet` in `triangleLandmarkWeight`. -/
@[simp, grind =]
theorem subgraphVol_triangleLandmark :
    subgraphVol triangleLandmarkWeight triangleLandmarkSet = 5 := by
  rw [subgraphVol_def, sum_triangleLandmarkSet]
  norm_num

/-- Active boundary vertex set $\delta S = \{2\}$ for
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
theorem boundaryVertices_triangleLandmark :
    boundaryVertices triangleLandmarkWeight triangleLandmarkSet = {2} := by
  ext y
  rw [IsSymm.mem_boundaryVertices_iff isSymm_triangleLandmarkWeight]
  fin_cases y <;> simp [triangleLandmarkSet]

/-- Nonemptiness of `boundaryVertices triangleLandmarkWeight triangleLandmarkSet`. -/
theorem nonempty_boundaryVertices_triangleLandmark :
    (boundaryVertices triangleLandmarkWeight triangleLandmarkSet).Nonempty := by
  rw [boundaryVertices_triangleLandmark]
  exact Finset.singleton_nonempty 2

/-- Extended vertex set $V^* = S \cup \delta S = \mathrm{Finset.univ}$ for
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
theorem extendedVertices_triangleLandmark :
    extendedVertices triangleLandmarkWeight triangleLandmarkSet = Finset.univ := by
  rw [extendedVertices_def, boundaryVertices_triangleLandmark]
  ext x
  fin_cases x <;> simp [triangleLandmarkSet]

/-- Vertex $2$ belongs to `boundaryVertices triangleLandmarkWeight triangleLandmarkSet`. -/
theorem mem_boundaryVertices_triangleLandmark_two :
    (2 : Fin 3) ∈ boundaryVertices triangleLandmarkWeight triangleLandmarkSet := by
  rw [boundaryVertices_triangleLandmark]
  simp

private theorem sum_boundaryVertices_triangleLandmark
    (f : boundaryVertices triangleLandmarkWeight triangleLandmarkSet → ℝ) :
    ∑ y : boundaryVertices triangleLandmarkWeight triangleLandmarkSet, f y =
      f ⟨2, mem_boundaryVertices_triangleLandmark_two⟩ := by
  have huniv :
      (Finset.univ : Finset (boundaryVertices triangleLandmarkWeight triangleLandmarkSet)) =
        {⟨2, mem_boundaryVertices_triangleLandmark_two⟩} := by
    ext ⟨y, hy⟩
    have hy2 : y = 2 := by
      rw [boundaryVertices_triangleLandmark, Finset.mem_singleton] at hy
      exact hy
    subst hy2
    simp
  rw [huniv, Finset.sum_singleton]

/-- Active boundary degree $\partial d(2) = 3$ on `boundaryVertices` of `triangleLandmarkSet`. -/
theorem boundaryDegVec_triangleLandmark :
    boundaryDegVec triangleLandmarkWeight triangleLandmarkSet
      ⟨2, mem_boundaryVertices_triangleLandmark_two⟩ = 3 := by
  rw [boundaryDegVec_apply, sum_triangleLandmarkSet]
  norm_num

/-- Entry $R(0, 0) = \frac{1}{6}$ of `neumannWalkMatrix` on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannWalkMatrix_triangleLandmark_zero_zero :
    neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 6 := by
  rw [neumannWalkMatrix_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
    vertexDegree_triangleLandmarkWeight_pos, sum_boundaryVertices_triangleLandmark,
    boundaryDegVec_triangleLandmark]
  norm_num

/-- Entry $R(0, 1) = \frac{5}{6}$ of `neumannWalkMatrix` on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannWalkMatrix_triangleLandmark_zero_one :
    neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet
      ⟨0, by decide⟩ ⟨1, by decide⟩ = 5 / 6 := by
  rw [neumannWalkMatrix_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
    vertexDegree_triangleLandmarkWeight_pos, sum_boundaryVertices_triangleLandmark,
    boundaryDegVec_triangleLandmark]
  norm_num

/-- Entry $R(1, 0) = \frac{5}{9}$ of `neumannWalkMatrix` on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannWalkMatrix_triangleLandmark_one_zero :
    neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet
      ⟨1, by decide⟩ ⟨0, by decide⟩ = 5 / 9 := by
  rw [neumannWalkMatrix_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
    vertexDegree_triangleLandmarkWeight_pos, sum_boundaryVertices_triangleLandmark,
    boundaryDegVec_triangleLandmark]
  norm_num

/-- Entry $R(1, 1) = \frac{4}{9}$ of `neumannWalkMatrix` on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannWalkMatrix_triangleLandmark_one_one :
    neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet
      ⟨1, by decide⟩ ⟨1, by decide⟩ = 4 / 9 := by
  rw [neumannWalkMatrix_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
    vertexDegree_triangleLandmarkWeight_pos, sum_boundaryVertices_triangleLandmark,
    boundaryDegVec_triangleLandmark]
  norm_num

/-- Strict positivity of every transition probability in
`neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet`. -/
theorem neumannWalkMatrix_triangleLandmark_pos (x z : triangleLandmarkSet) :
    0 < neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x z := by
  rcases x with ⟨x, hx⟩
  rcases z with ⟨z, hz⟩
  fin_cases x <;> fin_cases z <;>
    simp [triangleLandmarkSet] at hx hz <;>
    norm_num [neumannWalkMatrix_triangleLandmark_zero_zero,
      neumannWalkMatrix_triangleLandmark_zero_one,
      neumannWalkMatrix_triangleLandmark_one_zero,
      neumannWalkMatrix_triangleLandmark_one_one]

/-- Leading walk eigenvalue $\sigma_0 = 1$ on `(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannSigma_triangleLandmark_zero :
    neumannSigma triangleLandmarkWeight triangleLandmarkSet ⟨0, by decide⟩ = 1 :=
  neumannSigma_zero isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
    vertexDegree_triangleLandmarkWeight_pos (by decide)

private theorem rightEigvec_one_relations_triangleLandmark :
    let V := neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet
    let x₀ : triangleLandmarkSet := ⟨0, by decide⟩
    let x₁ : triangleLandmarkSet := ⟨1, by decide⟩
    let j₁ : Fin triangleLandmarkSet.card := ⟨1, by decide⟩
    2 * V x₀ j₁ + 3 * V x₁ j₁ = 0 ∧
      2 * (V x₀ j₁) ^ 2 + 3 * (V x₁ j₁) ^ 2 = 1 ∧
      (V x₀ j₁) ^ 2 = 3 / 10 ∧
      (V x₀ j₁ - V x₁ j₁) ^ 2 = 5 / 6 := by
  intro V x₀ x₁ j₁
  let j₀ : Fin triangleLandmarkSet.card := ⟨0, by decide⟩
  have hj01 : j₀ ≠ j₁ := by decide
  have horth_mat :=
    congr_fun (congr_fun
      (transpose_neumannLeftEigvecs_mul_rightEigvecs vertexDegree_triangleLandmarkWeight_pos)
      j₀) j₁
  rw [Matrix.mul_apply, sum_triangleLandmarkSet, Matrix.one_apply_ne hj01] at horth_mat
  dsimp only [j₀, Matrix.transpose_apply] at horth_mat
  rw [neumannLeftEigvecs_zero_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
      vertexDegree_triangleLandmarkWeight_pos (by decide),
    neumannLeftEigvecs_zero_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
      vertexDegree_triangleLandmarkWeight_pos (by decide),
    subgraphVol_triangleLandmark, vertexDegree_triangleLandmarkWeight_zero,
    vertexDegree_triangleLandmarkWeight_one] at horth_mat
  have hsqrt5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlin : 2 * V x₀ j₁ + 3 * V x₁ j₁ = 0 := by
    have hmul : (2 * V x₀ j₁ + 3 * V x₁ j₁) / Real.sqrt 5 = 0 := by
      dsimp only [V, x₀, x₁]
      linear_combination horth_mat
    exact (div_eq_zero_iff.mp hmul).resolve_right hsqrt5
  have hnorm_mat :=
    congr_fun (congr_fun
      (transpose_neumannRightEigvecs_mul_deg_mul_self vertexDegree_triangleLandmarkWeight_pos)
      j₁) j₁
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_triangleLandmarkSet, Matrix.one_apply_eq] at hnorm_mat
  simp only [Matrix.transpose_apply, subgraphDegMatrix_eq_diagonal, Matrix.diagonal_mul,
    vertexDegree_triangleLandmarkWeight_zero, vertexDegree_triangleLandmarkWeight_one] at hnorm_mat
  have hquad : 2 * (V x₀ j₁) ^ 2 + 3 * (V x₁ j₁) ^ 2 = 1 := by
    dsimp only [V, x₀, x₁]
    linarith
  have hv1 : V x₁ j₁ = -(2 / 3) * V x₀ j₁ := by linarith
  have hv0_sq : (V x₀ j₁) ^ 2 = 3 / 10 := by
    rw [hv1] at hquad
    nlinarith
  have hdiff_sq : (V x₀ j₁ - V x₁ j₁) ^ 2 = 5 / 6 := by
    rw [hv1]
    nlinarith [hv0_sq]
  exact ⟨hlin, hquad, hv0_sq, hdiff_sq⟩

/-- Non-stationary walk eigenvalue $\sigma_1 = -\frac{7}{18}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannSigma_triangleLandmark_one :
    neumannSigma triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ = -7 / 18 := by
  let x₀ : triangleLandmarkSet := ⟨0, by decide⟩
  let x₁ : triangleLandmarkSet := ⟨1, by decide⟩
  let j₁ : Fin triangleLandmarkSet.card := ⟨1, by decide⟩
  obtain ⟨hlin, _, hv0_sq, _⟩ := rightEigvec_one_relations_triangleLandmark
  have hv0_ne : neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ ≠ 0 := by
    intro h0
    rw [h0] at hv0_sq
    norm_num at hv0_sq
  have heig :=
    congr_fun (congr_fun
      (neumannWalkMatrix_mul_rightEigvecs isSymm_triangleLandmarkWeight
        triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos)
      x₀) j₁
  rw [Matrix.mul_apply, sum_triangleLandmarkSet, neumannSigmaDiag_def,
    Matrix.mul_diagonal] at heig
  rw [neumannWalkMatrix_triangleLandmark_zero_zero,
    neumannWalkMatrix_triangleLandmark_zero_one] at heig
  have hv1 : neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₁ j₁ =
      -(2 / 3) * neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ := by
    linarith
  rw [hv1] at heig
  have hfactor :
      (neumannSigma triangleLandmarkWeight triangleLandmarkSet j₁ + 7 / 18) *
        neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ = 0 := by
    linarith
  linarith [(mul_eq_zero.mp hfactor).resolve_right hv0_ne]

/-- First nontrivial Neumann eigenvalue $\lambda_1^N = \frac{25}{18}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
@[simp, grind =]
theorem neumannEigenvalue₁_triangleLandmark :
    neumannEigenvalue₁ triangleLandmarkWeight triangleLandmarkSet = 25 / 18 := by
  rw [neumannEigenvalue₁_eq_one_sub_sigma isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos (by decide)]
  change 1 - neumannSigma triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ = 25 / 18
  rw [neumannSigma_triangleLandmark_one]
  norm_num

end AsymmetricTriangleBenchmark

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- Uniform initial probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on
`triangleLandmarkSet`. -/
@[expose] noncomputable def triangleInitialLaw : Measure triangleLandmarkSet :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ⟨0, by decide⟩ + Measure.dirac ⟨1, by decide⟩)

/-- Definitional unfolding of `triangleInitialLaw`. -/
theorem triangleInitialLaw_def :
    triangleInitialLaw =
      (2 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (⟨0, by decide⟩ : triangleLandmarkSet) +
          Measure.dirac ⟨1, by decide⟩) := rfl

/-- `triangleInitialLaw` is a probability measure on `triangleLandmarkSet`. -/
theorem isProbabilityMeasure_triangleInitialLaw : IsProbabilityMeasure triangleInitialLaw := by
  refine ⟨?_⟩
  rw [triangleInitialLaw_def, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

local instance : IsProbabilityMeasure triangleInitialLaw :=
  isProbabilityMeasure_triangleInitialLaw

/-- Homogeneous Markov chain path law on `ℕ → triangleLandmarkSet` with initial distribution
`triangleInitialLaw` and transition kernel `neumannWalkKernel`. -/
@[expose] noncomputable def triangleChainLaw : Measure (ℕ → triangleLandmarkSet) :=
  TauCeti.Probability.markovChainLaw triangleInitialLaw
    (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
      vertexDegree_triangleLandmarkWeight_pos)

/-- Definitional unfolding of `triangleChainLaw`. -/
theorem triangleChainLaw_def :
    triangleChainLaw =
      TauCeti.Probability.markovChainLaw triangleInitialLaw
        (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
          vertexDegree_triangleLandmarkWeight_pos) := rfl

/-- Time-zero marginal mass `triangleChainLaw {ω | ω 0 = x₀} = 1 / 2`. -/
theorem triangleChainLaw_eval_zero_zero :
    triangleChainLaw {ω | ω 0 = (⟨0, by decide⟩ : triangleLandmarkSet)} = 1 / 2 := by
  let x₀ : triangleLandmarkSet := ⟨0, by decide⟩
  let x₁ : triangleLandmarkSet := ⟨1, by decide⟩
  have hmap :=
    congr_arg (fun μ : Measure triangleLandmarkSet ↦ μ {x₀})
      (TauCeti.Probability.markovChainLaw_map_eval_zero triangleInitialLaw
        (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
          vertexDegree_triangleLandmarkWeight_pos))
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x₀)] at hmap
  change triangleChainLaw {ω | ω 0 = x₀} = triangleInitialLaw {x₀} at hmap
  have hx10 : x₁ ∉ ({x₀} : Set triangleLandmarkSet) := by decide
  rw [hmap, triangleInitialLaw_def, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton x₀),
    Measure.dirac_apply' x₁ (measurableSet_singleton x₀),
    Set.indicator_of_notMem hx10,
    add_zero, smul_eq_mul, mul_one, one_div]

/-- Time-zero marginal mass `triangleChainLaw {ω | ω 0 = x₁} = 1 / 2`. -/
theorem triangleChainLaw_eval_zero_one :
    triangleChainLaw {ω | ω 0 = (⟨1, by decide⟩ : triangleLandmarkSet)} = 1 / 2 := by
  let x₀ : triangleLandmarkSet := ⟨0, by decide⟩
  let x₁ : triangleLandmarkSet := ⟨1, by decide⟩
  have hmap :=
    congr_arg (fun μ : Measure triangleLandmarkSet ↦ μ {x₁})
      (TauCeti.Probability.markovChainLaw_map_eval_zero triangleInitialLaw
        (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
          vertexDegree_triangleLandmarkWeight_pos))
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x₁)] at hmap
  change triangleChainLaw {ω | ω 0 = x₁} = triangleInitialLaw {x₁} at hmap
  have hx01 : x₀ ∉ ({x₁} : Set triangleLandmarkSet) := by decide
  rw [hmap, triangleInitialLaw_def, smul_apply, add_apply,
    Measure.dirac_apply' x₀ (measurableSet_singleton x₁),
    Set.indicator_of_notMem hx01,
    Measure.dirac_apply_of_mem (Set.mem_singleton x₁),
    zero_add, smul_eq_mul, mul_one, one_div]

/-- Forward one-step squared diffusion distance $\frac{245}{1944}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
theorem forward_sq_diffusion_sum_triangleLandmark :
    ∑ x_j : triangleLandmarkSet,
      (neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet ⟨0, by decide⟩ x_j -
        neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ x_j) ^ 2 *
        (vertexDegree triangleLandmarkWeight x_j.1)⁻¹ = 245 / 1944 := by
  rw [sum_triangleLandmarkSet]
  norm_num

/-- Combined intended-domain non-vacuity witness confirming that
`(triangleLandmarkWeight, triangleLandmarkSet)` together with the homogeneous Markov chain
`triangleChainLaw` jointly satisfies all graph, boundary, variational Neumann eigenproblem,
row-stochasticity, and conditional-probability diffusion distance hypotheses with strictly
positive eigenvalue $\lambda_1^N = \frac{25}{18}$ and diffusion distance $\frac{245}{1944}$. -/
theorem exists_joint_neumann_eigenmap_witness :
    let W := triangleLandmarkWeight
    let S := triangleLandmarkSet
    let x₀ : S := ⟨0, by decide⟩
    let x₁ : S := ⟨1, by decide⟩
    let X : ℕ → (ℕ → S) → S := fun n ω ↦ ω n
    (W.IsSymm ∧
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i, W i i = 0) ∧
      (∀ i j, i ≠ j → 0 < W i j) ∧
      (supportGraph W).Connected ∧
      2 ≤ S.card ∧
      (boundaryVertices W S).Nonempty ∧
      (∀ x ∈ S, 0 < vertexDegree W x) ∧
      vertexDegree W 0 ≠ vertexDegree W 1) ∧
    (neumannEigenvalue₁ W S = 25 / 18 ∧
      0 < neumannEigenvalue₁ W S ∧
      neumannEigenfunction₁ W S ∈ neumannAdmissibleSet W S ∧
      (∀ x : S,
        (lapMatrix (subgraphWeight W (extendedVertices W S)) *ᵥ neumannEigenfunction₁ W S)
          ⟨x.1, mem_extendedVertices_of_mem x.2⟩ =
          neumannEigenvalue₁ W S * vertexDegree W x.1 *
            neumannEigenfunction₁ W S ⟨x.1, mem_extendedVertices_of_mem x.2⟩) ∧
      SatisfiesNeumannBoundary W S (neumannEigenfunction₁ W S)) ∧
    (neumannWalkMatrix W S ∈ Matrix.rowStochastic ℝ S ∧
      ∀ x z : S, 0 < neumannWalkMatrix W S x z) ∧
    (IsProbabilityMeasure triangleChainLaw ∧
      HasLaw (fun ω n ↦ X n ω)
        (TauCeti.Probability.markovChainLaw triangleInitialLaw
          (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
            vertexDegree_triangleLandmarkWeight_pos))
        triangleChainLaw ∧
      triangleChainLaw {ω | X 0 ω = x₀} = 1 / 2 ∧
      triangleChainLaw {ω | X 0 ω = x₁} = 1 / 2 ∧
      triangleChainLaw {ω | X 0 ω = x₀} ≠ 0 ∧
      triangleChainLaw {ω | X 0 ω = x₁} ≠ 0 ∧
      ∑ x_j : S,
        ((triangleChainLaw[{ω | X 1 ω = x_j} | {ω | X 0 ω = x₀}]).toReal -
          (triangleChainLaw[{ω | X 1 ω = x_j} | {ω | X 0 ω = x₁}]).toReal) ^ 2 *
          (vertexDegree W x_j.1)⁻¹ = 245 / 1944 ∧
      ‖neumannMap W S (S.card - 1) 1 x₀ - neumannMap W S (S.card - 1) 1 x₁‖ ^ 2 =
        245 / 1944) := by
  intro W S x₀ x₁ X
  have hS : 2 ≤ S.card := by decide
  have hadm := neumannEigenfunction₁_mem_admissibleSet isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos hS
  obtain ⟨hint, hnb, _⟩ := neumann_eigenfunction₁_main isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos hS
  have hprob : IsProbabilityMeasure triangleChainLaw := by
    rw [triangleChainLaw_def]
    infer_instance
  have hlaw : HasLaw (fun ω n ↦ X n ω)
      (TauCeti.Probability.markovChainLaw triangleInitialLaw
        (neumannWalkKernel isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
          vertexDegree_triangleLandmarkWeight_pos))
      triangleChainLaw := by
    rw [triangleChainLaw_def]
    exact hasLaw_coord_neumannWalk isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg
      vertexDegree_triangleLandmarkWeight_pos triangleInitialLaw
  have hx0_eq : triangleChainLaw {ω | X 0 ω = x₀} = 1 / 2 := triangleChainLaw_eval_zero_zero
  have hx1_eq : triangleChainLaw {ω | X 0 ω = x₁} = 1 / 2 := triangleChainLaw_eval_zero_one
  have hx0_ne : triangleChainLaw {ω | X 0 ω = x₀} ≠ 0 := by
    rw [hx0_eq]
    norm_num
  have hx1_ne : triangleChainLaw {ω | X 0 ω = x₁} ≠ 0 := by
    rw [hx1_eq]
    norm_num
  have hmat := neumann_diffusion_distance_matrix isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos 1 x₀ x₁
  simp only [pow_one] at hmat
  have hmap_val :
      ‖neumannMap W S (S.card - 1) 1 x₀ - neumannMap W S (S.card - 1) 1 x₁‖ ^ 2 = 245 / 1944 := by
    rw [← hmat]
    exact forward_sq_diffusion_sum_triangleLandmark
  have hcond := neumann_diffusion_distance_condProb isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos hlaw 1 hx0_ne hx1_ne
  refine ⟨⟨isSymm_triangleLandmarkWeight, triangleLandmarkWeight_nonneg,
      triangleLandmarkWeight_diag_zero, triangleLandmarkWeight_offDiag_pos,
      connected_supportGraph_triangleLandmarkWeight, hS,
      nonempty_boundaryVertices_triangleLandmark, vertexDegree_triangleLandmarkWeight_pos,
      vertexDegree_triangleLandmarkWeight_ne⟩,
    ⟨neumannEigenvalue₁_triangleLandmark, by rw [neumannEigenvalue₁_triangleLandmark]; norm_num,
      hadm, hint, hnb⟩,
    ⟨neumannWalkMatrix_mem_rowStochastic isSymm_triangleLandmarkWeight
        triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos,
      neumannWalkMatrix_triangleLandmark_pos⟩,
    ⟨hprob, hlaw, hx0_eq, hx1_eq, hx0_ne, hx1_ne, hcond.trans hmap_val, hmap_val⟩⟩

end JointNonVacuityWitness

/-! ### Discrepancies 1A and 1B: Un-Squared Sums and Left vs Right Neumann Map Coordinates -/

section DiffusionDistanceCounterexamples

/-- Un-squared inverse-degree-weighted column transition difference on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, equal to $-\frac{8}{27} < 0$. -/
theorem unsquared_col_diffusion_sum_triangleLandmark :
    ∑ x_j : triangleLandmarkSet,
      (neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨0, by decide⟩ -
        neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨1, by decide⟩) *
        (vertexDegree triangleLandmarkWeight x_j.1)⁻¹ = -8 / 27 := by
  rw [sum_triangleLandmarkSet]
  norm_num

/-- Un-squared inverse-degree-weighted row transition difference on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, equal to $-\frac{7}{108} < 0$. -/
theorem unsquared_row_diffusion_sum_triangleLandmark :
    ∑ x_j : triangleLandmarkSet,
      (neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet ⟨0, by decide⟩ x_j -
        neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ x_j) *
        (vertexDegree triangleLandmarkWeight x_j.1)⁻¹ = -7 / 108 := by
  rw [sum_triangleLandmarkSet]
  norm_num

/-- Counterexample to the un-squared diffusion-distance expression: on the connected positive-weight
graph `(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, both the un-squared column sum and
the un-squared row sum are strictly negative, hence unequal to the squared Euclidean distance of
`neumannLeftMap` and `neumannMap` at every embedding dimension $d \in \mathbb{N}$ (including
$d = |S| = 2$ and $d = |S| - 1 = 1$). -/
theorem counterexample_unsquared_diffusion_distance (d : ℕ) :
    let W := triangleLandmarkWeight
    let S := triangleLandmarkSet
    let x₀ : S := ⟨0, by decide⟩
    let x₁ : S := ⟨1, by decide⟩
    let colSum := ∑ x_j : S,
      (neumannWalkMatrix W S x_j x₀ - neumannWalkMatrix W S x_j x₁) *
        (vertexDegree W x_j.1)⁻¹
    let rowSum := ∑ x_j : S,
      (neumannWalkMatrix W S x₀ x_j - neumannWalkMatrix W S x₁ x_j) *
        (vertexDegree W x_j.1)⁻¹
    colSum < 0 ∧
      rowSum < 0 ∧
      colSum ≠ ‖neumannLeftMap W S d 1 x₀ - neumannLeftMap W S d 1 x₁‖ ^ 2 ∧
      colSum ≠ ‖neumannMap W S d 1 x₀ - neumannMap W S d 1 x₁‖ ^ 2 ∧
      rowSum ≠ ‖neumannLeftMap W S d 1 x₀ - neumannLeftMap W S d 1 x₁‖ ^ 2 ∧
      rowSum ≠ ‖neumannMap W S d 1 x₀ - neumannMap W S d 1 x₁‖ ^ 2 := by
  intro W S x₀ x₁ colSum rowSum
  have hcol : colSum = -8 / 27 := unsquared_col_diffusion_sum_triangleLandmark
  have hrow : rowSum = -7 / 108 := unsquared_row_diffusion_sum_triangleLandmark
  have hnn_left : 0 ≤ ‖neumannLeftMap W S d 1 x₀ - neumannLeftMap W S d 1 x₁‖ ^ 2 := sq_nonneg _
  have hnn_right : 0 ≤ ‖neumannMap W S d 1 x₀ - neumannMap W S d 1 x₁‖ ^ 2 := sq_nonneg _
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem leftEigvec_one_diff_sq_triangleLandmark :
    (neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet
        ⟨0, by decide⟩ ⟨1, by decide⟩ -
      neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet
        ⟨1, by decide⟩ ⟨1, by decide⟩) ^ 2 = 24 / 5 := by
  let x₀ : triangleLandmarkSet := ⟨0, by decide⟩
  let x₁ : triangleLandmarkSet := ⟨1, by decide⟩
  let j₁ : Fin triangleLandmarkSet.card := ⟨1, by decide⟩
  obtain ⟨hlin, _, hv0_sq, _⟩ := rightEigvec_one_relations_triangleLandmark
  have hy0 : neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ =
      2 * neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ := by
    rw [neumannLeftEigvecs_apply, neumannRightEigvecs_apply,
      vertexDegree_triangleLandmarkWeight_zero]
    have hsq2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      Real.sqrt 2 * neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₀
          = (Real.sqrt 2 * Real.sqrt 2) *
              ((Real.sqrt 2)⁻¹ *
                neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₀) := by
            field_simp [hs2_ne]
      _ = 2 * ((Real.sqrt 2)⁻¹ *
            neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₀) := by
            rw [← hsq2]
  have hy1 : neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet x₁ j₁ =
      3 * neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₁ j₁ := by
    rw [neumannLeftEigvecs_apply, neumannRightEigvecs_apply,
      vertexDegree_triangleLandmarkWeight_one]
    have hsq3 : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      Real.sqrt 3 * neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₁
          = (Real.sqrt 3 * Real.sqrt 3) *
              ((Real.sqrt 3)⁻¹ *
                neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₁) := by
            field_simp [hs3_ne]
      _ = 3 * ((Real.sqrt 3)⁻¹ *
            neumannBasis triangleLandmarkWeight triangleLandmarkSet j₁ x₁) := by
            rw [← hsq3]
  change (neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ -
    neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet x₁ j₁) ^ 2 = 24 / 5
  rw [hy0, hy1]
  have hv1 : neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₁ j₁ =
      -(2 / 3) * neumannRightEigvecs triangleLandmarkWeight triangleLandmarkSet x₀ j₁ := by
    linarith
  rw [hv1]
  nlinarith [hv0_sq]

/-- For every embedding dimension $d \ge 1$, the squared Euclidean distance of `neumannLeftMap` on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$ equals $\frac{98}{135}$. -/
theorem norm_sq_neumannLeftMap_triangleLandmark_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    ‖neumannLeftMap triangleLandmarkWeight triangleLandmarkSet d 1 ⟨0, by decide⟩ -
      neumannLeftMap triangleLandmarkWeight triangleLandmarkSet d 1 ⟨1, by decide⟩‖ ^ 2 =
      98 / 135 := by
  let k₀ : Fin d := ⟨0, by omega⟩
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single k₀]
  · have hk : k₀.1 + 1 < triangleLandmarkSet.card := by
      rw [card_triangleLandmarkSet]
      dsimp [k₀]
      omega
    simp only [PiLp.sub_apply, neumannLeftMap_apply, hk, ↓reduceDIte, pow_one]
    change (neumannSigma triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ *
        neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet
          ⟨0, by decide⟩ ⟨1, by decide⟩ -
      neumannSigma triangleLandmarkWeight triangleLandmarkSet ⟨1, by decide⟩ *
        neumannLeftEigvecs triangleLandmarkWeight triangleLandmarkSet
          ⟨1, by decide⟩ ⟨1, by decide⟩) ^ 2 = 98 / 135
    rw [← mul_sub, mul_pow, neumannSigma_triangleLandmark_one,
      leftEigvec_one_diff_sq_triangleLandmark]
    norm_num
  · intro k _ hk_ne
    have hk0 : k.1 ≠ 0 := fun h ↦ hk_ne (Fin.ext h)
    have hnotlt : ¬ (k.1 + 1 < triangleLandmarkSet.card) := by
      rw [card_triangleLandmarkSet]
      omega
    simp only [PiLp.sub_apply, neumannLeftMap_apply, hnotlt, ↓reduceDIte, sub_self,
      zero_pow two_ne_zero]
  · intro hk₀
    exact (hk₀ (Finset.mem_univ k₀)).elim

/-- At $d = 1 = |S| - 1$ and $t = 1$, `neumannLeftMap` has squared distance $\frac{98}{135}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
theorem norm_sq_neumannLeftMap_one_triangleLandmark :
    ‖neumannLeftMap triangleLandmarkWeight triangleLandmarkSet 1 1 ⟨0, by decide⟩ -
      neumannLeftMap triangleLandmarkWeight triangleLandmarkSet 1 1 ⟨1, by decide⟩‖ ^ 2 =
      98 / 135 :=
  norm_sq_neumannLeftMap_triangleLandmark_of_one_le le_rfl

/-- At $d = 2 = |S|$ and $t = 1$, `neumannLeftMap` has squared distance $\frac{98}{135}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`. -/
theorem norm_sq_neumannLeftMap_two_triangleLandmark :
    ‖neumannLeftMap triangleLandmarkWeight triangleLandmarkSet 2 1 ⟨0, by decide⟩ -
      neumannLeftMap triangleLandmarkWeight triangleLandmarkSet 2 1 ⟨1, by decide⟩‖ ^ 2 =
      98 / 135 :=
  norm_sq_neumannLeftMap_triangleLandmark_of_one_le (by decide)

/-- At $d = 1 = |S| - 1$ and $t = 1$, `neumannMap` has squared distance $\frac{245}{1944}$ on
`(triangleLandmarkWeight, triangleLandmarkSet)`, matching the forward squared diffusion distance. -/
theorem norm_sq_neumannMap_one_triangleLandmark :
    ‖neumannMap triangleLandmarkWeight triangleLandmarkSet 1 1 ⟨0, by decide⟩ -
      neumannMap triangleLandmarkWeight triangleLandmarkSet 1 1 ⟨1, by decide⟩‖ ^ 2 =
      245 / 1944 := by
  have hmat := neumann_diffusion_distance_matrix isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos 1
    ⟨0, by decide⟩ ⟨1, by decide⟩
  simp only [pow_one] at hmat
  have hcard : triangleLandmarkSet.card - 1 = 1 := by decide
  rw [hcard] at hmat
  rw [← hmat]
  exact forward_sq_diffusion_sum_triangleLandmark

/-- Inverse-degree-weighted squared column difference on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, equal to $\frac{55}{243}$. -/
theorem invDeg_col_sq_diffusion_sum_triangleLandmark :
    ∑ x_j : triangleLandmarkSet,
      (neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨0, by decide⟩ -
        neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨1, by decide⟩) ^ 2 *
        (vertexDegree triangleLandmarkWeight x_j.1)⁻¹ = 55 / 243 := by
  rw [sum_triangleLandmarkSet]
  norm_num

/-- Direct-degree-weighted squared column difference on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, equal to $\frac{25}{27}$. -/
theorem deg_col_sq_diffusion_sum_triangleLandmark :
    ∑ x_j : triangleLandmarkSet,
      (neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨0, by decide⟩ -
        neumannWalkMatrix triangleLandmarkWeight triangleLandmarkSet x_j ⟨1, by decide⟩) ^ 2 *
        vertexDegree triangleLandmarkWeight x_j.1 = 25 / 27 := by
  rw [sum_triangleLandmarkSet]
  norm_num

/-- Squared Euclidean distance $\frac{25}{27}$ of `neumannFullLeftMap` on
`(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$. -/
theorem norm_sq_neumannFullLeftMap_triangleLandmark :
    ‖neumannFullLeftMap triangleLandmarkWeight triangleLandmarkSet 1 ⟨0, by decide⟩ -
      neumannFullLeftMap triangleLandmarkWeight triangleLandmarkSet 1 ⟨1, by decide⟩‖ ^ 2 =
      25 / 27 := by
  have hcol := neumann_column_distance_fullLeftMap isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos 1
    ⟨0, by decide⟩ ⟨1, by decide⟩
  simp only [pow_one] at hcol
  rw [← hcol]
  exact deg_col_sq_diffusion_sum_triangleLandmark

/-- Counterexample showing that on `(triangleLandmarkWeight, triangleLandmarkSet)` at $t = 1$, for
both $d = 1$ ($|S| - 1$) and $d = 2$ ($|S|$), the squared Euclidean distance $\frac{98}{135}$ of the
left-eigenvector coordinate map `neumannLeftMap` differs from the forward squared diffusion distance
$\frac{245}{1944}$, the inverse-degree squared column sum $\frac{55}{243}$, and the direct-degree
squared column sum $\frac{25}{27}$. -/
theorem counterexample_leftMap_ne_diffusion_distances :
    let W := triangleLandmarkWeight
    let S := triangleLandmarkSet
    let x₀ : S := ⟨0, by decide⟩
    let x₁ : S := ⟨1, by decide⟩
    let fwdSum := ∑ x_j : S,
      (neumannWalkMatrix W S x₀ x_j - neumannWalkMatrix W S x₁ x_j) ^ 2 *
        (vertexDegree W x_j.1)⁻¹
    let colInvSum := ∑ x_j : S,
      (neumannWalkMatrix W S x_j x₀ - neumannWalkMatrix W S x_j x₁) ^ 2 *
        (vertexDegree W x_j.1)⁻¹
    let colDegSum := ∑ x_j : S,
      (neumannWalkMatrix W S x_j x₀ - neumannWalkMatrix W S x_j x₁) ^ 2 *
        vertexDegree W x_j.1
    (‖neumannLeftMap W S 1 1 x₀ - neumannLeftMap W S 1 1 x₁‖ ^ 2 ≠ fwdSum ∧
      ‖neumannLeftMap W S 1 1 x₀ - neumannLeftMap W S 1 1 x₁‖ ^ 2 ≠ colInvSum ∧
      ‖neumannLeftMap W S 1 1 x₀ - neumannLeftMap W S 1 1 x₁‖ ^ 2 ≠ colDegSum) ∧
    (‖neumannLeftMap W S 2 1 x₀ - neumannLeftMap W S 2 1 x₁‖ ^ 2 ≠ fwdSum ∧
      ‖neumannLeftMap W S 2 1 x₀ - neumannLeftMap W S 2 1 x₁‖ ^ 2 ≠ colInvSum ∧
      ‖neumannLeftMap W S 2 1 x₀ - neumannLeftMap W S 2 1 x₁‖ ^ 2 ≠ colDegSum) := by
  intro W S x₀ x₁ fwdSum colInvSum colDegSum
  have h1 : ‖neumannLeftMap W S 1 1 x₀ - neumannLeftMap W S 1 1 x₁‖ ^ 2 = 98 / 135 :=
    norm_sq_neumannLeftMap_one_triangleLandmark
  have h2 : ‖neumannLeftMap W S 2 1 x₀ - neumannLeftMap W S 2 1 x₁‖ ^ 2 = 98 / 135 :=
    norm_sq_neumannLeftMap_two_triangleLandmark
  have hfwd : fwdSum = 245 / 1944 := forward_sq_diffusion_sum_triangleLandmark
  have hcinv : colInvSum = 55 / 243 := invDeg_col_sq_diffusion_sum_triangleLandmark
  have hcdeg : colDegSum = 25 / 27 := deg_col_sq_diffusion_sum_triangleLandmark
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith

end DiffusionDistanceCounterexamples

/-! ### Discrepancy 2: Eigenvector Rescaling and Boundary-vs-Ambient Degree Extension -/

section RescalingAndExtensionCounterexamples

private theorem neumannLapMatrix_triangleLandmark_entries :
    let W := triangleLandmarkWeight
    let S := triangleLandmarkSet
    let x₀ : S := ⟨0, by decide⟩
    let x₁ : S := ⟨1, by decide⟩
    neumannLapMatrix W S x₀ x₀ = 5 / 3 ∧
      neumannLapMatrix W S x₀ x₁ = -5 / 3 ∧
      neumannLapMatrix W S x₁ x₀ = -5 / 3 ∧
      neumannLapMatrix W S x₁ x₁ = 5 / 3 := by
  intro W S x₀ x₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [neumannLapMatrix_apply isSymm_triangleLandmarkWeight triangleLandmarkWeight_nonneg,
        dirichletLapMatrix_eq_sub, Matrix.sub_apply, sum_boundaryVertices_triangleLandmark,
        boundaryDegVec_triangleLandmark]
      simp [S, x₀, x₁]
      norm_num

/-- Counterexample for generalized Neumann eigenvector rescaling on
`(triangleLandmarkWeight, triangleLandmarkSet)`: for the unit eigenvector
$g = u_1$ of `normNeumannLapMatrix` with eigenvalue $\frac{25}{18}$, neither $T_S^{1/2} g$ nor $g$
satisfies $L_S^N w = \frac{25}{18} T_S w$, whereas $u = T_S^{-1/2} g$ satisfies
$L_S^N u = \frac{25}{18} T_S u$. -/
theorem counterexample_sqrtDeg_rescaling_eigenproblem :
    let W := triangleLandmarkWeight
    let S := triangleLandmarkSet
    let g : S → ℝ := ⇑(neumannBasis W S ⟨1, by decide⟩)
    normNeumannLapMatrix W S *ᵥ g = (25 / 18 : ℝ) • g ∧
      neumannLapMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ g) ≠
        (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ g)) ∧
      neumannLapMatrix W S *ᵥ g ≠
        (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ g) ∧
      neumannLapMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g) =
        (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g)) := by
  intro W S g
  let x₀ : S := ⟨0, by decide⟩
  let x₁ : S := ⟨1, by decide⟩
  let j₁ : Fin S.card := ⟨1, by decide⟩
  have heig_g : normNeumannLapMatrix W S *ᵥ g = (25 / 18 : ℝ) • g := by
    have h := normNeumannLapMatrix_mulVec_neumannBasis isSymm_triangleLandmarkWeight
      triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos j₁
    rw [neumannSigma_triangleLandmark_one] at h
    norm_num at h
    exact h
  have heig_inv :
      neumannLapMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g) =
        (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g)) :=
    neumannLapMatrix_mulVec_invSqrt_of_normNeumannLapMatrix
      vertexDegree_triangleLandmarkWeight_pos heig_g
  obtain ⟨hl00, hl01, _, _⟩ := neumannLapMatrix_triangleLandmark_entries
  have horth := sum_sqrt_vertexDegree_mul_neumannBasis_eq_zero isSymm_triangleLandmarkWeight
    triangleLandmarkWeight_nonneg vertexDegree_triangleLandmarkWeight_pos (j := j₁) (by decide)
  rw [sum_triangleLandmarkSet] at horth
  simp only [vertexDegree_triangleLandmarkWeight_zero,
    vertexDegree_triangleLandmarkWeight_one] at horth
  have hnorm : ‖neumannBasis W S j₁‖ ^ 2 = 1 := by
    rw [(neumannBasis W S).orthonormal.1 j₁, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, sum_triangleLandmarkSet] at hnorm
  have hg0_ne : g x₀ ≠ 0 := by
    intro hg0
    change g x₀ ^ 2 + g x₁ ^ 2 = 1 at hnorm
    change Real.sqrt 2 * g x₀ + Real.sqrt 3 * g x₁ = 0 at horth
    rw [hg0, mul_zero, zero_add] at horth
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hg1 : g x₁ = 0 := (mul_eq_zero.mp horth).resolve_left hs3
    rw [hg0, hg1] at hnorm
    norm_num at hnorm
  have hne_sqrt :
      neumannLapMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ g) ≠
        (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ g)) := by
    intro heq
    have hx0 := congr_fun heq x₀
    dsimp only [W, S, x₀] at hx0
    rw [Pi.smul_apply, smul_eq_mul, subgraphDegMatrix_mulVec_apply,
      sqrtSubgraphDegMatrix_mulVec_apply, vertexDegree_triangleLandmarkWeight_zero,
      Matrix.mulVec, dotProduct, sum_triangleLandmarkSet,
      sqrtSubgraphDegMatrix_mulVec_apply, sqrtSubgraphDegMatrix_mulVec_apply,
      vertexDegree_triangleLandmarkWeight_zero, vertexDegree_triangleLandmarkWeight_one] at hx0
    change neumannLapMatrix W S x₀ x₀ * (Real.sqrt 2 * g x₀) +
        neumannLapMatrix W S x₀ x₁ * (Real.sqrt 3 * g x₁) =
      25 / 18 * (2 * (Real.sqrt 2 * g x₀)) at hx0
    rw [hl00, hl01] at hx0
    change Real.sqrt 2 * g x₀ + Real.sqrt 3 * g x₁ = 0 at horth
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hprod : Real.sqrt 2 * g x₀ = 0 := by linarith
    exact hg0_ne ((mul_eq_zero.mp hprod).resolve_left hs2_ne)
  have hne_raw : neumannLapMatrix W S *ᵥ g ≠ (25 / 18 : ℝ) • (subgraphDegMatrix W S *ᵥ g) := by
    intro heq
    have hx0 := congr_fun heq x₀
    dsimp only [W, S, x₀] at hx0
    rw [Pi.smul_apply, smul_eq_mul, subgraphDegMatrix_mulVec_apply,
      vertexDegree_triangleLandmarkWeight_zero,
      Matrix.mulVec, dotProduct, sum_triangleLandmarkSet] at hx0
    change neumannLapMatrix W S x₀ x₀ * g x₀ + neumannLapMatrix W S x₀ x₁ * g x₁ =
      25 / 18 * (2 * g x₀) at hx0
    rw [hl00, hl01] at hx0
    have hg1 : g x₁ = -(2 / 3) * g x₀ := by linarith
    change Real.sqrt 2 * g x₀ + Real.sqrt 3 * g x₁ = 0 at horth
    rw [hg1] at horth
    have hrad : (Real.sqrt 2 - 2 / 3 * Real.sqrt 3) * g x₀ = 0 := by linarith
    have hrad_eq : Real.sqrt 2 = 2 / 3 * Real.sqrt 3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hrad).resolve_right hg0_ne)
    have hsq := congr_arg (fun r : ℝ ↦ r ^ 2) hrad_eq
    change (Real.sqrt 2) ^ 2 = (2 / 3 * Real.sqrt 3) ^ 2 at hsq
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨heig_g, hne_sqrt, hne_raw, heig_inv⟩

/-- Adjacency weight matrix of the unit-weight complete graph $K_4$ on `Fin 4`. -/
@[expose] def completeFourWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ

/-- Definitional unfolding of `completeFourWeight`. -/
theorem completeFourWeight_def :
    completeFourWeight = (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ := rfl

/-- Symmetry of `completeFourWeight`. -/
theorem isSymm_completeFourWeight : completeFourWeight.IsSymm := by
  ext i j
  simp [completeFourWeight, eq_comm]

/-- Entrywise nonnegativity of `completeFourWeight`. -/
theorem completeFourWeight_nonneg (i j : Fin 4) : 0 ≤ completeFourWeight i j := by
  rw [completeFourWeight_def, SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- Zero diagonal of `completeFourWeight`. -/
@[simp, grind =]
theorem completeFourWeight_diag_zero (i : Fin 4) : completeFourWeight i i = 0 := by
  simp [completeFourWeight]

/-- Unit off-diagonal weights of `completeFourWeight`. -/
theorem completeFourWeight_offDiag_eq_one (i j : Fin 4) (hij : i ≠ j) :
    completeFourWeight i j = 1 := by
  simp [completeFourWeight, hij]

/-- Support graph of `completeFourWeight` equals `⊤ : SimpleGraph (Fin 4)`. -/
theorem supportGraph_completeFourWeight :
    supportGraph completeFourWeight = (⊤ : SimpleGraph (Fin 4)) := by
  ext i j
  rw [supportGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, Or.inl ?_⟩⟩
  rw [completeFourWeight_offDiag_eq_one i j hij]
  norm_num

/-- Connectedness of `supportGraph completeFourWeight`. -/
theorem connected_supportGraph_completeFourWeight :
    (supportGraph completeFourWeight).Connected := by
  rw [supportGraph_completeFourWeight]
  exact SimpleGraph.connected_top

/-- Two-vertex landmark subset $S = \{0, 1\} \subseteq \mathrm{Fin}\; 4$ in $K_4$. -/
@[expose] def completeFourLandmarkSet : Finset (Fin 4) := {0, 1}

/-- Definitional unfolding of `completeFourLandmarkSet`. -/
theorem completeFourLandmarkSet_def :
    completeFourLandmarkSet = ({0, 1} : Finset (Fin 4)) := rfl

/-- Cardinality $|S| = 2$ of `completeFourLandmarkSet`. -/
@[simp, grind =]
theorem card_completeFourLandmarkSet : completeFourLandmarkSet.card = 2 := by
  decide

private theorem sum_completeFourLandmarkSet (f : completeFourLandmarkSet → ℝ) :
    ∑ x : completeFourLandmarkSet, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset completeFourLandmarkSet) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp [completeFourLandmarkSet] at hx <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

/-- Every vertex in `completeFourWeight` has ambient degree $d(x) = 3$. -/
@[simp, grind =]
theorem vertexDegree_completeFourWeight (x : Fin 4) :
    vertexDegree completeFourWeight x = 3 := by
  rw [vertexDegree_eq_sum, Fin.sum_univ_four]
  fin_cases x <;> simp [completeFourWeight] <;> norm_num

/-- Strict positivity of ambient degrees on `completeFourLandmarkSet`. -/
theorem vertexDegree_completeFourWeight_pos :
    ∀ x ∈ completeFourLandmarkSet, 0 < vertexDegree completeFourWeight x := by
  intro x _
  rw [vertexDegree_completeFourWeight]
  norm_num

/-- Subgraph volume $\mathrm{vol}(S) = 6$ of `completeFourLandmarkSet` in $K_4$. -/
@[simp, grind =]
theorem subgraphVol_completeFourLandmark :
    subgraphVol completeFourWeight completeFourLandmarkSet = 6 := by
  rw [subgraphVol_def, sum_completeFourLandmarkSet]
  norm_num

/-- Active boundary $\delta S = \{2, 3\}$ of `completeFourLandmarkSet` in $K_4$. -/
theorem boundaryVertices_completeFourLandmark :
    boundaryVertices completeFourWeight completeFourLandmarkSet = {2, 3} := by
  ext y
  rw [IsSymm.mem_boundaryVertices_iff isSymm_completeFourWeight]
  fin_cases y <;> simp [completeFourLandmarkSet, completeFourWeight]

/-- Extended vertex set $V^* = S \cup \delta S = \mathrm{Finset.univ}$ for
`(completeFourWeight, completeFourLandmarkSet)`. -/
theorem extendedVertices_completeFourLandmark :
    extendedVertices completeFourWeight completeFourLandmarkSet = Finset.univ := by
  rw [extendedVertices_def, boundaryVertices_completeFourLandmark]
  ext x
  fin_cases x <;> simp [completeFourLandmarkSet]

/-- Vertex $2$ belongs to `boundaryVertices completeFourWeight completeFourLandmarkSet`. -/
theorem mem_boundaryVertices_completeFour_two :
    (2 : Fin 4) ∈ boundaryVertices completeFourWeight completeFourLandmarkSet := by
  rw [boundaryVertices_completeFourLandmark]
  simp

/-- Every boundary vertex $y \in \delta S = \{2, 3\}$ in $K_4$ has active boundary degree
$\partial d(y) = 2$ into $S = \{0, 1\}$. -/
theorem boundaryDegVec_completeFourLandmark
    (y : boundaryVertices completeFourWeight completeFourLandmarkSet) :
    boundaryDegVec completeFourWeight completeFourLandmarkSet y = 2 := by
  rcases y with ⟨y, hy⟩
  have hy23 : y = 2 ∨ y = 3 := by
    rw [boundaryVertices_completeFourLandmark] at hy
    simpa using hy
  rw [boundaryDegVec_apply, sum_completeFourLandmarkSet]
  rcases hy23 with rfl | rfl <;>
    simp [completeFourWeight_offDiag_eq_one] <;> norm_num

/-- Strict gap $\partial d(y) = 2 < 3 = d(y)$ between active boundary degree and ambient degree on
`(completeFourWeight, completeFourLandmarkSet)`. -/
theorem boundaryDegVec_lt_vertexDegree_completeFourLandmark
    (y : boundaryVertices completeFourWeight completeFourLandmarkSet) :
    boundaryDegVec completeFourWeight completeFourLandmarkSet y <
      vertexDegree completeFourWeight y.1 := by
  rw [boundaryDegVec_completeFourLandmark, vertexDegree_completeFourWeight]
  norm_num

/-- Ambient-degree boundary extension of $u : S \to \mathbb{R}$ to $V^* = S \cup \delta S$,
dividing the boundary sum $\sum_{y \in S} W(x, y) u(y)$ by the full ambient degree $d(x)$ rather
than the active boundary degree $\partial d(x)$. -/
@[expose] noncomputable def ambientDegExtend {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : extendedVertices W S) : ℝ :=
  if hx : x.1 ∈ S then u ⟨x.1, hx⟩
  else (vertexDegree W x.1)⁻¹ * ∑ y : S, W x.1 y.1 * u y

/-- Definitional unfolding of `ambientDegExtend`. -/
theorem ambientDegExtend_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : extendedVertices W S) :
    ambientDegExtend W S u x =
      if hx : x.1 ∈ S then u ⟨x.1, hx⟩
      else (vertexDegree W x.1)⁻¹ * ∑ y : S, W x.1 y.1 * u y := rfl

/-- Evaluation of `ambientDegExtend` on an interior vertex $x \in S$. -/
@[simp, grind =]
theorem ambientDegExtend_apply_mem {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : S) :
    ambientDegExtend W S u ⟨x.1, mem_extendedVertices_of_mem x.2⟩ = u x := by
  simp [ambientDegExtend, x.2]

/-- Evaluation of `ambientDegExtend` on an active boundary vertex $x \in \delta S$. -/
@[simp, grind =]
theorem ambientDegExtend_apply_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ) (x : boundaryVertices W S) :
    ambientDegExtend W S u ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ =
      (vertexDegree W x.1)⁻¹ * ∑ y : S, W x.1 y.1 * u y := by
  have hxS : x.1 ∉ S := ((mem_boundaryVertices_iff W S x.1).mp x.2).1
  simp [ambientDegExtend, hxS]

/-- Counterexample on unit-weight $K_4$ with $S = \{0, 1\}$: the constant positive vector
$u = \mathbf{1}$ solves $0 \cdot T_S u = L_S^N u$, yet extending $u$ to $\delta S = \{2, 3\}$ via
ambient degree $d(x)^{-1}$ (`ambientDegExtend`, equal to $\frac{2}{3}$ on $\delta S$) violates
`SatisfiesNeumannBoundary`. -/
theorem counterexample_ambient_degree_extension_not_neumann :
    let W := completeFourWeight
    let S := completeFourLandmarkSet
    let u : S → ℝ := 1
    let vAmb := ambientDegExtend W S u
    (∀ x : S, 0 < u x) ∧
      (0 : ℝ) • (subgraphDegMatrix W S *ᵥ u) = neumannLapMatrix W S *ᵥ u ∧
      (∀ x : boundaryVertices W S,
        vAmb ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ = 2 / 3) ∧
      ¬ SatisfiesNeumannBoundary W S vAmb := by
  intro W S u vAmb
  have hu_pos : ∀ x : S, 0 < u x := fun _ ↦ zero_lt_one
  have heig : (0 : ℝ) • (subgraphDegMatrix W S *ᵥ u) = neumannLapMatrix W S *ᵥ u := by
    rw [zero_smul, neumannLapMatrix_mulVec_one isSymm_completeFourWeight completeFourWeight_nonneg]
  have hv_bdry : ∀ x : boundaryVertices W S,
      vAmb ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ = 2 / 3 := by
    intro x
    dsimp only [vAmb, W, S, u]
    rw [ambientDegExtend_apply_boundary, vertexDegree_completeFourWeight]
    have hsum :
        ∑ y : completeFourLandmarkSet,
          completeFourWeight x.1 y.1 * (1 : completeFourLandmarkSet → ℝ) y =
          boundaryDegVec completeFourWeight completeFourLandmarkSet x := by
      rw [boundaryDegVec_apply]
      exact Finset.sum_congr rfl fun y _ ↦ mul_one _
    rw [hsum, boundaryDegVec_completeFourLandmark]
    norm_num
  have hnot_nb : ¬ SatisfiesNeumannBoundary W S vAmb := by
    intro hnb
    let b₂ : boundaryVertices W S := ⟨2, mem_boundaryVertices_completeFour_two⟩
    have hb2 := (satisfiesNeumannBoundary_def W S vAmb).mp hnb b₂
    rw [hv_bdry b₂] at hb2
    dsimp only [W, S, vAmb, u, b₂] at hb2
    rw [sum_completeFourLandmarkSet, ambientDegExtend_apply_mem, ambientDegExtend_apply_mem,
      Pi.one_apply, Pi.one_apply,
      completeFourWeight_offDiag_eq_one 2 0 (by decide),
      completeFourWeight_offDiag_eq_one 2 1 (by decide)] at hb2
    norm_num at hb2
  exact ⟨hu_pos, heig, hv_bdry, hnot_nb⟩

/-- Counterexample on unit-weight $K_4$ with $S = \{0, 1\}$: for the stationary normalized basis
vector $g = u_0$ and boundary vertex $2 \in \delta S$, the unscaled Nyström sum
$\sum_{y \in S} \frac{W(2, y)}{\sqrt{d(2) d(y)}} g(y)$ equals $\frac{2}{3} \sqrt{\frac{1}{2}}$,
whereas `rescaledNeumannExtend` equals $\sqrt{\frac{1}{2}} = \frac{3}{2}$ times the unscaled sum
and is therefore strictly unequal to it. -/
theorem counterexample_unscaled_nystrom_ne_rescaledNeumannExtend :
    let W := completeFourWeight
    let S := completeFourLandmarkSet
    let g : S → ℝ := ⇑(neumannBasis W S ⟨0, by decide⟩)
    let b₂ : boundaryVertices W S := ⟨2, mem_boundaryVertices_completeFour_two⟩
    let nystromSum := ∑ y : S,
      (W 2 y.1 / Real.sqrt (vertexDegree W 2 * vertexDegree W y.1)) * g y
    nystromSum = (2 / 3) * Real.sqrt (1 / 2) ∧
      rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ =
        (3 / 2) * nystromSum ∧
      rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ =
        Real.sqrt (1 / 2) ∧
      nystromSum ≠ rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ := by
  intro W S g b₂ nystromSum
  have hg_val : ∀ y : S, g y = Real.sqrt (1 / 2) := by
    intro y
    change neumannBasis W S ⟨0, by decide⟩ y = Real.sqrt (1 / 2)
    rw [neumannBasis_zero_apply isSymm_completeFourWeight completeFourWeight_nonneg
      vertexDegree_completeFourWeight_pos (by decide),
      vertexDegree_completeFourWeight, subgraphVol_completeFourLandmark]
    norm_num
  have hsqrt9 : Real.sqrt (3 * 3 : ℝ) = 3 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hnys : nystromSum = (2 / 3) * Real.sqrt (1 / 2) := by
    dsimp only [nystromSum, W, S]
    rw [sum_completeFourLandmarkSet, hg_val ⟨0, by decide⟩, hg_val ⟨1, by decide⟩,
      vertexDegree_completeFourWeight, vertexDegree_completeFourWeight,
      vertexDegree_completeFourWeight,
      completeFourWeight_offDiag_eq_one 2 0 (by decide),
      completeFourWeight_offDiag_eq_one 2 1 (by decide), hsqrt9]
    ring
  have hd2_pos : 0 < vertexDegree W 2 := by
    rw [vertexDegree_completeFourWeight]
    norm_num
  have hresc_ratio :
      rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ =
        (3 / 2) * nystromSum := by
    have h := rescaledNeumannExtend_boundary_apply g b₂ hd2_pos
    have hratio : vertexDegree W b₂.1 / boundaryDegVec W S b₂ = 3 / 2 := by
      dsimp only [W, S, b₂]
      rw [vertexDegree_completeFourWeight 2,
        boundaryDegVec_completeFourLandmark ⟨2, mem_boundaryVertices_completeFour_two⟩]
    rw [hratio] at h
    exact h
  have hresc_val :
      rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ =
        Real.sqrt (1 / 2) := by
    rw [hresc_ratio, hnys]
    ring
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hne :
      nystromSum ≠
        rescaledNeumannExtend W S g ⟨2, mem_extendedVertices_of_mem_boundary b₂.2⟩ := by
    rw [hnys, hresc_val]
    linarith
  exact ⟨hnys, hresc_ratio, hresc_val, hne⟩

end RescalingAndExtensionCounterexamples

end Papers.arxiv_2502_06689
