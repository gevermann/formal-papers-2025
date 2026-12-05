module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15534.Isomorphism

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tracial Quantum Graphs with One Quantum Edge and Loopfree Classification on $M_2$

Classification of one-edge directed quantum graphs on the tracial quantum set
$(M_2(\mathbb{C}), \tau)$, explicit $2 \times 2$ spanning generators, $4 \times 4$ Kronecker
quantum adjacency matrices, spectra, and KMS/GNS-undirectedness, reflexivity, and loopfreeness
characterizations of $\mathcal{G}^{(1A)}$ and $\mathcal{G}_{\alpha,\beta}^{(1B)}$, together with
the classification of undirected one-edge quantum graphs and all loopfree tracial quantum graphs on
$(M_2(\mathbb{C}), \tau)$ under standard Lean axioms (`arXiv:2507.15534v2`, Sections 1 and 5).

## Main declarations
* `Papers.arxiv_2507_15534.edgeSpace1A`, `Papers.arxiv_2507_15534.edgeSpace1B`,
  `Papers.arxiv_2507_15534.classification_tracial_one_edge`: canonical one-edge tracial quantum
  graphs $\mathcal{G}^{(1A)}$ and $\mathcal{G}_{\alpha,\beta}^{(1B)}$ and their isomorphism
  classification on $(M_2(\mathbb{C}), \tau)$.
* `Papers.arxiv_2507_15534.genMat1B`, `Papers.arxiv_2507_15534.adjMat1BExplicit`,
  `Papers.arxiv_2507_15534.adjKroneckerMatrix_span_genMat1B`,
  `Papers.arxiv_2507_15534.spectrum_edgeSpace1B`,
  `Papers.arxiv_2507_15534.isKMSUndirected_edgeSpace1B_iff`,
  `Papers.arxiv_2507_15534.isGNSUndirected_edgeSpace1B_iff`,
  `Papers.arxiv_2507_15534.not_isReflexive_edgeSpace1B`,
  `Papers.arxiv_2507_15534.isLoopfree_edgeSpace1B_iff`: explicit matrix model, spectrum, and
  graph-theoretic properties of $\mathcal{G}_{\alpha,\beta}^{(1B)}$.
* `Papers.arxiv_2507_15534.classification_tracial_undirected_one_edge`,
  `Papers.arxiv_2507_15534.classification_tracial_undirected_refl_or_loopfree_one_edge`,
  `Papers.arxiv_2507_15534.classification_tracial_undirected_loopfree_one_edge`,
  `Papers.arxiv_2507_15534.edgeSpace1B_one_zero_undirected_not_iso_1A_or_zero`,
  `Papers.arxiv_2507_15534.adjMat1BExplicit_zero_zero`: undirected one-edge classification and
  swap adjacency matrix $A_{0,0}^{(1B)}$.
* `Papers.arxiv_2507_15534.completeLoopfreeEdgeSpace`,
  `Papers.arxiv_2507_15534.classification_loopfree_tracial_one_edge`,
  `Papers.arxiv_2507_15534.classification_loopfree_tracial_two_edges`,
  `Papers.arxiv_2507_15534.classification_loopfree_tracial_three_edges`,
  `Papers.arxiv_2507_15534.classification_loopfree_tracial_M2`: complete loopfree quantum graph
  and full classification of loopfree quantum graphs on $(M_2(\mathbb{C}), \tau)$ with $1$, $2$,
  and $3$ quantum edges.

## Source correspondence
* `\label{t1e::thm:classification_of_1te_qgraphs}`
  (`Chapter/5_tracial_1edge.tex`, lines 270–292): `edgeSpace1A`,
  `edgeSpace1A_eq_trivialEdgeSpace`, `edgeSpace1B`,
  `not_isIsomorphicEdgeSpace_tauM2_edgeSpace1A_edgeSpace1B`,
  `isIsomorphicEdgeSpace_tauM2_edgeSpace1B_iff`, `classification_tracial_one_edge`.
* `\label{t1e::prop:properties_of_G_alpha,beta^(1B)}`
  (`Chapter/5_tracial_1edge.tex`, lines 299–429): `genMat1B`, `adjMat1BExplicit`,
  `adjKroneckerMatrix_span_genMat1B`, `spectrum_edgeSpace1B`,
  `isKMSUndirected_edgeSpace1B_iff`, `isGNSUndirected_edgeSpace1B_iff`,
  `not_isReflexive_edgeSpace1B`, `isLoopfree_edgeSpace1B_iff`.
* Concluding remark of Section 5 (`Chapter/5_tracial_1edge.tex`, lines 432–444):
  `classification_tracial_undirected_one_edge`,
  `classification_tracial_undirected_refl_or_loopfree_one_edge`,
  `classification_tracial_undirected_loopfree_one_edge`, `adjMat1BExplicit_zero_zero`.
* First theorem of Section 1 (`Chapter/1_introduction.tex`, lines 33–54):
  `completeLoopfreeEdgeSpace`, `adjMat1BExplicit_zero`, `isKMSUndirected_edgeSpace1B_zero_iff`,
  `spectrum_edgeSpace1B_zero`, `classification_loopfree_tracial_one_edge`,
  `classification_loopfree_tracial_two_edges`, `classification_loopfree_tracial_three_edges`,
  `classification_loopfree_tracial_M2`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `Chapter/5_tracial_1edge.tex`, lines 433–434 (concluding remark of
  Section 5), the prose summarizes the undirected specialization as leaving only two undirected
  quantum graphs on $(M_2, \tau)$ up to isomorphism ($\mathcal{G}^{(1A)}$ and
  $\mathcal{G}_{0,0}^{(1B)}$), omitting both the one-edge restriction and Matsuda's
  reflexive-or-loopfree hypothesis: for every real $\alpha > 0$ (for instance $\alpha = 1$ in
  `edgeSpace1B_one_zero_undirected_not_iso_1A_or_zero`), $\mathcal{G}_{\alpha,0}^{(1B)}$ has one
  quantum edge and is both GNS- and KMS-undirected (`isGNSUndirected_edgeSpace1B_iff`), yet is
  neither reflexive nor loopfree and hence isomorphic to neither $\mathcal{G}^{(1A)}$ nor
  $\mathcal{G}_{0,0}^{(1B)}$. Both the unrestricted one-edge undirected family
  (`classification_tracial_undirected_one_edge`) and the reflexive-or-loopfree two-class
  specialization (`classification_tracial_undirected_refl_or_loopfree_one_edge`) are proved below.
-/

public section
noncomputable section

open Matrix Complex
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

/-! ### 1. Canonical One-Edge Tracial Quantum Graphs and Classification -/

section ClassificationOneEdge

/-- The tracial functional $\tau = 2\mathrm{Tr}$ turns $M_2(\mathbb{C})$ into a quantum set. -/
theorem tauM2_isQuantumSet : IsQuantumSet tauM2 := by
  rw [tauM2_def]
  exact psiQ_isQuantumSet one_pos

/-- Canonical one-edge tracial quantum graph $\mathcal{G}^{(1A)}$ on $(M_2(\mathbb{C}), \tau)$ with
Pauli space $V^{(1A)} = \mathrm{span}_{\mathbb{C}}\{e_1\}$. -/
def edgeSpace1A : Submodule ℂ (Mat 2) :=
  edgeSpaceOfPauliSpace pauliSpace1A

/-- Definitional formula for `edgeSpace1A`. -/
theorem edgeSpace1A_def : edgeSpace1A = edgeSpaceOfPauliSpace pauliSpace1A := by rfl

/-- The Pauli space of `edgeSpace1A` is `pauliSpace1A`. -/
@[simp, grind =]
theorem pauliSpace_edgeSpace1A : pauliSpace edgeSpace1A = pauliSpace1A := by
  rw [edgeSpace1A_def, pauliSpace_edgeSpaceOfPauliSpace]

/-- Membership characterization for `edgeSpace1A`. -/
@[simp, grind =]
theorem mem_edgeSpace1A_iff {X : Mat 2} :
    X ∈ edgeSpace1A ↔ pauliLinearEquiv.symm X ∈ pauliSpace1A := by
  rw [edgeSpace1A_def, mem_edgeSpaceOfPauliSpace_iff]

/-- `edgeSpace1A` coincides with the trivial quantum graph $\mathbb{C} I_2$ on $M_2(\mathbb{C})$. -/
theorem edgeSpace1A_eq_trivialEdgeSpace : edgeSpace1A = trivialEdgeSpace 2 := by
  rw [edgeSpace1A_def, edgeSpaceOfPauliSpace_def, pauliSpace1A_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, pauliLinearEquiv_pauliVec1A, trivialEdgeSpace_def]

/-- The Pauli space of `trivialEdgeSpace 2` is `pauliSpace1A`. -/
@[simp, grind =]
theorem pauliSpace_trivialEdgeSpace_two : pauliSpace (trivialEdgeSpace 2) = pauliSpace1A := by
  rw [← edgeSpace1A_eq_trivialEdgeSpace, pauliSpace_edgeSpace1A]

/-- `edgeSpace1A` has exactly one quantum edge. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpace1A : numQuantumEdges edgeSpace1A = 1 := by
  rw [edgeSpace1A_def, numQuantumEdges_edgeSpaceOfPauliSpace, finrank_pauliSpace1A]

/-- `edgeSpace1A` is reflexive. -/
theorem isReflexive_edgeSpace1A : IsReflexiveEdgeSpace edgeSpace1A := by
  rw [edgeSpace1A_eq_trivialEdgeSpace]
  exact isReflexiveEdgeSpace_trivialEdgeSpace

/-- `edgeSpace1A` is KMS-undirected. -/
theorem isKMSUndirected_edgeSpace1A : IsKMSUndirectedEdgeSpace edgeSpace1A := by
  rw [edgeSpace1A_eq_trivialEdgeSpace]
  exact isKMSUndirectedEdgeSpace_trivialEdgeSpace

/-- `edgeSpace1A` is GNS-undirected on $(M_2(\mathbb{C}), \tau)$. -/
theorem isGNSUndirected_edgeSpace1A :
    IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A := by
  rw [edgeSpace1A_eq_trivialEdgeSpace]
  exact isGNSUndirectedEdgeSpace_trivialEdgeSpace tauM2 tauM2_isFaithfulPosFunctional

/-- `edgeSpace1A` is not loopfree on $(M_2(\mathbb{C}), \tau)$. -/
theorem not_isLoopfree_edgeSpace1A :
    ¬ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A := by
  rw [isLoopfreeEdgeSpace_tauM2_iff_pauliSpace, pauliSpace_edgeSpace1A]
  intro h
  have h0 := h pauliVec1A (by rw [pauliSpace1A_def]; exact Submodule.subset_span rfl)
  simp at h0

/-- A quantum edge space on $(M_2(\mathbb{C}), \tau)$ is isomorphic to `edgeSpace1A` on the left if
and only if it equals `edgeSpace1A`. -/
@[grind =]
theorem isIsomorphicEdgeSpace_tauM2_edgeSpace1A_left_iff {S : Submodule ℂ (Mat 2)} :
    IsIsomorphicEdgeSpace tauM2 edgeSpace1A S ↔ S = edgeSpace1A := by
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace1A]
  refine ⟨fun ⟨R, hR⟩ ↦ pauliSpace_injective ?_,
    fun h ↦ ⟨1, by rw [h, pauliSpace_edgeSpace1A, map_blockDiag1SO3_pauliSpace1A]⟩⟩
  rw [← hR, map_blockDiag1SO3_pauliSpace1A, pauliSpace_edgeSpace1A]

/-- A quantum edge space on $(M_2(\mathbb{C}), \tau)$ is isomorphic to `edgeSpace1A` on the right if
and only if it equals `edgeSpace1A`. -/
@[grind =]
theorem isIsomorphicEdgeSpace_tauM2_edgeSpace1A_right_iff {S : Submodule ℂ (Mat 2)} :
    IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ↔ S = edgeSpace1A :=
  ⟨fun h ↦ isIsomorphicEdgeSpace_tauM2_edgeSpace1A_left_iff.mp h.symm,
    fun h ↦ h ▸ IsIsomorphicEdgeSpace.refl tauM2 edgeSpace1A⟩

/-- Isomorphism to `edgeSpace1A` on $(M_2(\mathbb{C}), \tau)$ is equivalent to equality with
`trivialEdgeSpace 2`. -/
theorem isIsomorphicEdgeSpace_tauM2_edgeSpace1A_iff_trivialEdgeSpace {S : Submodule ℂ (Mat 2)} :
    IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ↔ S = trivialEdgeSpace 2 := by
  rw [isIsomorphicEdgeSpace_tauM2_edgeSpace1A_right_iff, edgeSpace1A_eq_trivialEdgeSpace]

/-- Canonical one-edge tracial quantum graph $\mathcal{G}_{\alpha,\beta}^{(1B)}$ on
$(M_2(\mathbb{C}), \tau)$ with Pauli space
$V_{\alpha,\beta}^{(1B)} = \mathrm{span}_{\mathbb{C}}\{(\alpha, 1, i\beta, 0)^t\}$. -/
def edgeSpace1B (α : ℂ) (β : ℝ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfPauliSpace (pauliSpace1B α β)

/-- Definitional formula for `edgeSpace1B`. -/
theorem edgeSpace1B_def (α : ℂ) (β : ℝ) :
    edgeSpace1B α β = edgeSpaceOfPauliSpace (pauliSpace1B α β) := by rfl

/-- The Pauli space of `edgeSpace1B α β` is `pauliSpace1B α β`. -/
@[simp, grind =]
theorem pauliSpace_edgeSpace1B (α : ℂ) (β : ℝ) :
    pauliSpace (edgeSpace1B α β) = pauliSpace1B α β := by
  rw [edgeSpace1B_def, pauliSpace_edgeSpaceOfPauliSpace]

/-- Membership characterization for `edgeSpace1B α β`. -/
@[simp, grind =]
theorem mem_edgeSpace1B_iff {α : ℂ} {β : ℝ} {X : Mat 2} :
    X ∈ edgeSpace1B α β ↔ pauliLinearEquiv.symm X ∈ pauliSpace1B α β := by
  rw [edgeSpace1B_def, mem_edgeSpaceOfPauliSpace_iff]

/-- `edgeSpace1B α β` has exactly one quantum edge for all $\alpha \in \mathbb{C}$ and
$\beta \in \mathbb{R}$. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpace1B (α : ℂ) (β : ℝ) :
    numQuantumEdges (edgeSpace1B α β) = 1 := by
  rw [edgeSpace1B_def, numQuantumEdges_edgeSpaceOfPauliSpace, finrank_pauliSpace1B]

/-- `edgeSpace1A` is never isomorphic to `edgeSpace1B α β` on $(M_2(\mathbb{C}), \tau)$. -/
theorem not_isIsomorphicEdgeSpace_tauM2_edgeSpace1A_edgeSpace1B (α : ℂ) (β : ℝ) :
    ¬ IsIsomorphicEdgeSpace tauM2 edgeSpace1A (edgeSpace1B α β) := by
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace1A, pauliSpace_edgeSpace1B]
  rintro ⟨R, hR⟩
  exact map_blockDiag1SO3_pauliSpace1A_ne_pauliSpace1B R α β hR

/-- `edgeSpace1B α β` is never isomorphic to `edgeSpace1A` on $(M_2(\mathbb{C}), \tau)$. -/
theorem not_isIsomorphicEdgeSpace_tauM2_edgeSpace1B_edgeSpace1A (α : ℂ) (β : ℝ) :
    ¬ IsIsomorphicEdgeSpace tauM2 (edgeSpace1B α β) edgeSpace1A :=
  fun h ↦ not_isIsomorphicEdgeSpace_tauM2_edgeSpace1A_edgeSpace1B α β h.symm

/-- Two canonical one-edge tracial quantum graphs `edgeSpace1B α β` and `edgeSpace1B α' β'` with
parameters in $J^{(1B)}$ are isomorphic on $(M_2(\mathbb{C}), \tau)$ if and only if
$(\alpha, \beta) = (\alpha', \beta')$. -/
theorem isIsomorphicEdgeSpace_tauM2_edgeSpace1B_iff {α α' : ℂ} {β β' : ℝ}
    (h : InIndexSet1B α β) (h' : InIndexSet1B α' β') :
    IsIsomorphicEdgeSpace tauM2 (edgeSpace1B α β) (edgeSpace1B α' β') ↔ α = α' ∧ β = β' := by
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace1B, pauliSpace_edgeSpace1B]
  exact pauliSpace1B_orbit_eq_iff h h'

/-- **Classification of tracial quantum graphs with one quantum edge on $(M_2(\mathbb{C}), \tau)$**:
every quantum graph $S \le M_2(\mathbb{C})$ with one quantum edge is isomorphic either to the
trivial quantum graph `edgeSpace1A` (in which case $S = \mathrm{trivialEdgeSpace}\;2$ and $S$ is not
isomorphic to any `edgeSpace1B α β`) or to `edgeSpace1B α β` for a unique parameter pair
$(\alpha, \beta) \in J^{(1B)}$. -/
theorem classification_tracial_one_edge
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 1) :
    (IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ↔
      ¬ ∃ α β, InIndexSet1B α β ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B α β)) ∧
    (IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ∨
      ∃! p : ℂ × ℝ, InIndexSet1B p.1 p.2 ∧
        IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B p.1 p.2)) := by
  have hdim : Module.finrank ℂ (pauliSpace S) = 1 := by rw [finrank_pauliSpace, hS]
  obtain ⟨hiff, hor⟩ := classification_of_lines_C4_so3 (pauliSpace S) hdim
  have h1A : IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ↔ pauliSpace S = pauliSpace1A := by
    rw [isIsomorphicEdgeSpace_tauM2_edgeSpace1A_right_iff, ← pauliSpace_injective.eq_iff,
      pauliSpace_edgeSpace1A]
  have h1B : ∀ α β, IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B α β) ↔
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (pauliSpace S).map (blockDiag1SO3 R).toLinearMap = pauliSpace1B α β := fun α β ↦ by
    rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace1B]
  simp_rw [h1A, h1B]
  exact ⟨hiff, hor⟩

end ClassificationOneEdge

/-! ### 2. Matrices, Spectrum, and Structural Properties of $\mathcal{G}_{\alpha,\beta}^{(1B)}$ -/

section Properties1B

/-- Explicit $2 \times 2$ spanning generator
$T_{\alpha,\beta} = \begin{pmatrix} \alpha & 1 + \beta \\ 1 - \beta & \alpha \end{pmatrix}$ for
$\mathcal{G}_{\alpha,\beta}^{(1B)}$. -/
def genMat1B (α : ℂ) (β : ℝ) : Mat 2 :=
  Matrix.of ![![α, ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), α]]

/-- Definitional formula for `genMat1B`. -/
theorem genMat1B_def (α : ℂ) (β : ℝ) :
    genMat1B α β = Matrix.of ![![α, ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), α]] := by rfl

/-- Entry `(0, 0)` of `genMat1B α β`. -/
@[simp, grind =] theorem genMat1B_zero_zero (α : ℂ) (β : ℝ) : genMat1B α β 0 0 = α := by rfl

/-- Entry `(0, 1)` of `genMat1B α β`. -/
@[simp, grind =]
theorem genMat1B_zero_one (α : ℂ) (β : ℝ) : genMat1B α β 0 1 = ((1 + β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 0)` of `genMat1B α β`. -/
@[simp, grind =]
theorem genMat1B_one_zero (α : ℂ) (β : ℝ) : genMat1B α β 1 0 = ((1 - β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 1)` of `genMat1B α β`. -/
@[simp, grind =] theorem genMat1B_one_one (α : ℂ) (β : ℝ) : genMat1B α β 1 1 = α := by rfl

/-- `pauliLinearEquiv` maps `pauliVec1B α β` to `genMat1B α β`. -/
@[simp, grind =] theorem pauliLinearEquiv_pauliVec1B (α : ℂ) (β : ℝ) :
    pauliLinearEquiv (pauliVec1B α β) = genMat1B α β := by
  rw [pauliLinearEquiv_apply, genMat1B_def]
  simp only [pauliVec1B_zero, pauliVec1B_one, pauliVec1B_two, pauliVec1B_three,
    one_smul, zero_smul, add_zero, pauliMat_zero_def, pauliMat_one_def, pauliMat_two_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp; linear_combination -(β : ℂ) * Complex.I_sq
  · simp; linear_combination (β : ℂ) * Complex.I_sq
  · simp

/-- Explicit spanning generator form of `edgeSpace1B α β`. -/
theorem edgeSpace1B_eq_span (α : ℂ) (β : ℝ) :
    edgeSpace1B α β = Submodule.span ℂ {genMat1B α β} := by
  rw [edgeSpace1B_def, edgeSpaceOfPauliSpace_def, pauliSpace1B_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, pauliLinearEquiv_pauliVec1B]

/-- Explicit $4 \times 4$ Kronecker quantum adjacency matrix $A_{\alpha,\beta}^{(1B)}$ of
$\mathcal{G}_{\alpha,\beta}^{(1B)}$ with normalization constant $c = |\alpha|^2 + 1 + \beta^2$. -/
def adjMat1BExplicit (α : ℂ) (β : ℝ) : Mat 4 :=
  (((Complex.normSq α + 1 + β ^ 2)⁻¹ : ℝ) : ℂ) •
    Matrix.of
      ![![(Complex.normSq α : ℂ), α * ((1 + β : ℝ) : ℂ),
          star α * ((1 + β : ℝ) : ℂ), (((1 + β) ^ 2 : ℝ) : ℂ)],
        ![α * ((1 - β : ℝ) : ℂ), (Complex.normSq α : ℂ),
          (((1 - β) * (1 + β) : ℝ) : ℂ), star α * ((1 + β : ℝ) : ℂ)],
        ![star α * ((1 - β : ℝ) : ℂ), (((1 - β) * (1 + β) : ℝ) : ℂ),
          (Complex.normSq α : ℂ), α * ((1 + β : ℝ) : ℂ)],
        ![(((1 - β) ^ 2 : ℝ) : ℂ), star α * ((1 - β : ℝ) : ℂ),
          α * ((1 - β : ℝ) : ℂ), (Complex.normSq α : ℂ)]]

/-- Definitional formula for `adjMat1BExplicit`. -/
theorem adjMat1BExplicit_def (α : ℂ) (β : ℝ) :
    adjMat1BExplicit α β =
      (((Complex.normSq α + 1 + β ^ 2)⁻¹ : ℝ) : ℂ) •
        Matrix.of
          ![![(Complex.normSq α : ℂ), α * ((1 + β : ℝ) : ℂ),
              star α * ((1 + β : ℝ) : ℂ), (((1 + β) ^ 2 : ℝ) : ℂ)],
            ![α * ((1 - β : ℝ) : ℂ), (Complex.normSq α : ℂ),
              (((1 - β) * (1 + β) : ℝ) : ℂ), star α * ((1 + β : ℝ) : ℂ)],
            ![star α * ((1 - β : ℝ) : ℂ), (((1 - β) * (1 + β) : ℝ) : ℂ),
              (Complex.normSq α : ℂ), α * ((1 + β : ℝ) : ℂ)],
            ![(((1 - β) ^ 2 : ℝ) : ℂ), star α * ((1 - β : ℝ) : ℂ),
              α * ((1 - β : ℝ) : ℂ), (Complex.normSq α : ℂ)]] := by rfl

private theorem tauM2_rpow_conj_cancel (M : Mat 2) :
    densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (-(1 / 4 : ℝ)) * M *
      densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (1 / 4 : ℝ) = M := by
  rw [rpow_densityMatrix_tauM2, rpow_densityMatrix_tauM2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h1c : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    exact_mod_cast h1
  rw [h1c, one_smul]

private theorem adjKroneckerMatrix_tauM2_span_singleton {T : Mat 2} {c : ℝ} (hc : 0 < c)
    (hinner : kmsInvInner tauM2 tauM2_isFaithfulPosFunctional T T = (c : ℂ)) :
    adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional (Submodule.span ℂ {T}) =
      ((c⁻¹ : ℝ) : ℂ) •
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * ·) T (T.map star)) := by
  let s : ℝ := c ^ (-(1 / 2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hc _
  have hs_sq : s * s = c⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_add hc, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let X : Fin 1 → Mat 2 := fun _ ↦ (s : ℂ) • T
  have hONB : IsKMSInvONB tauM2 tauM2_isFaithfulPosFunctional (Submodule.span ℂ {T}) X := by
    rw [isKMSInvONB_def]
    refine ⟨fun _ ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self T), fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j
      simp only [X, ↓reduceIte, kmsInvInner_smul_left, kmsInvInner_smul_right, hinner,
        Complex.star_def, Complex.conj_ofReal]
      have h1r : s * s * c = 1 := by rw [hs_sq]; exact inv_mul_cancel₀ hc.ne'
      rw [← mul_assoc]
      exact_mod_cast h1r
    · have hrng : Set.range X = {(s : ℂ) • T} := by
        ext M; simp [X]
      rw [hrng]
      exact Submodule.span_singleton_smul_eq hs_ne.isUnit T
  rw [adjKroneckerMatrix_eq_sum_map_star_of_isKMSInvONB hONB, Fintype.sum_unique]
  change Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·)
      (densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (-(1 / 4 : ℝ)) * ((s : ℂ) • T) *
        densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (1 / 4 : ℝ))
      ((densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (-(1 / 4 : ℝ)) * ((s : ℂ) • T) *
        densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (1 / 4 : ℝ)).map star)) = _
  rw [tauM2_rpow_conj_cancel]
  ext i j
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Complex.star_def, smul_eq_mul, map_mul,
    Complex.conj_ofReal]
  have hsc : (s : ℂ) * (s : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by exact_mod_cast hs_sq
  linear_combination T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    (starRingEnd ℂ) (T (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) * hsc

private theorem finProdFinEquiv_two_apply :
    finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) ∧
    finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) ∧
    finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) ∧
    finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of
$\mathrm{span}_{\mathbb{C}}\{T_{\alpha,\beta}\}$ on $(M_2(\mathbb{C}), \tau)$ equals
`adjMat1BExplicit α β`. -/
theorem adjKroneckerMatrix_span_genMat1B (α : ℂ) (β : ℝ) :
    adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional (Submodule.span ℂ {genMat1B α β}) =
      adjMat1BExplicit α β := by
  let c : ℝ := Complex.normSq α + 1 + β ^ 2
  have hc : 0 < c := by
    have hnn : 0 ≤ Complex.normSq α := Complex.normSq_nonneg α
    positivity
  have hinner : kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (genMat1B α β) (genMat1B α β) =
      (c : ℂ) := by
    rw [kmsInvInner_tauM2_apply, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      genMat1B_zero_zero, genMat1B_zero_one, genMat1B_one_zero, genMat1B_one_one,
      Complex.star_def, Complex.conj_ofReal, c]
    have hns : (starRingEnd ℂ) α * α = (Complex.normSq α : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    push_cast
    linear_combination hns
  rw [adjKroneckerMatrix_tauM2_span_singleton hc hinner, adjMat1BExplicit_def]
  congr 1
  obtain ⟨hf00, hf01, hf10, hf11⟩ := finProdFinEquiv_two_apply
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply]
  have hns : α * (starRingEnd ℂ) α = (Complex.normSq α : ℂ) := Complex.mul_conj α
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, hf00, hf01, hf10, hf11, genMat1B_zero_zero,
      genMat1B_zero_one, genMat1B_one_zero, genMat1B_one_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Complex.star_def, Complex.conj_ofReal, hns] <;>
    (push_cast; ring)

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of `edgeSpace1B α β` equals
`adjMat1BExplicit α β`. -/
theorem adjKroneckerMatrix_edgeSpace1B (α : ℂ) (β : ℝ) :
    adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β) =
      adjMat1BExplicit α β := by
  rw [edgeSpace1B_eq_span, adjKroneckerMatrix_span_genMat1B]

private theorem inner_pauliVec1B_self (α : ℂ) (β : ℝ) :
    ⟪pauliVec1B α β, pauliVec1B α β⟫_ℂ = ((Complex.normSq α + 1 + β ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [pauliVec1B_zero, pauliVec1B_one, pauliVec1B_two, pauliVec1B_three,
    RCLike.inner_apply, map_zero, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_zero,
    add_zero, mul_one]
  have hns : (starRingEnd ℂ) α * α = (Complex.normSq α : ℂ) := by rw [mul_comm, Complex.mul_conj]
  push_cast
  linear_combination hns - ((β : ℂ) ^ 2) * Complex.I_sq

private theorem edgeSpace1B_eq_span_pauliLinearEquiv (α : ℂ) (β : ℝ) :
    edgeSpace1B α β = Submodule.span ℂ {pauliLinearEquiv (pauliVec1B α β)} := by
  rw [edgeSpace1B_def, edgeSpaceOfPauliSpace_def, pauliSpace1B_def, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe]

private theorem trace_pauliMat_aux (k : Fin 4) :
    (pauliMat k).trace = if k = 0 then 2 else 0 := by
  have h := trace_pauliMat_mul_pauliMat k 0
  rwa [pauliMat_zero_def, mul_one] at h

private theorem pauliMat_one_two_diag_zero_aux :
    (pauliMat 1 0 0 = 0 ∧ pauliMat 1 1 1 = 0) ∧
      (pauliMat 2 0 0 = 0 ∧ pauliMat 2 1 1 = 0) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  let Rneg : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨Matrix.of ![![-1, 0], ![0, -1]], by rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp⟩
  let g := (quantumSetAutPsiQEquivSO2 hq0 hq1).symm Rneg
  have hpsi : ∀ X : Mat 2,
      pauliActionSO2 Rneg X = -X → X.trace = 0 → X 0 0 = 0 ∧ X 1 1 = 0 := fun X hact htr ↦ by
    have h1 : psiQ (1 / 2) (g.1 X) = psiQ (1 / 2) X :=
      (mem_quantumSetAut_iff_isQuantumSetIso.mp g.2).apply X
    rw [quantumSetAutPsiQEquivSO2_symm_apply, hact, map_neg, psiQ_apply] at h1
    norm_num at h1; rw [Matrix.trace_fin_two] at htr
    exact ⟨by linear_combination -(2 / 15 : ℂ) * h1 - (1 / 3 : ℂ) * htr,
      by linear_combination (2 / 15 : ℂ) * h1 + (4 / 3 : ℂ) * htr⟩
  exact ⟨hpsi (pauliMat 1) (by simpa [Rneg] using pauliActionSO2_pauliSum Rneg 0 1 0 0)
    (by simpa using trace_pauliMat_aux 1),
    hpsi (pauliMat 2) (by simpa [Rneg] using pauliActionSO2_pauliSum Rneg 0 0 1 0)
      (by simpa using trace_pauliMat_aux 2)⟩

private theorem pauliLinearEquiv_pauliVec1B_entries (α : ℂ) (β : ℝ) :
    let T := pauliLinearEquiv (pauliVec1B α β)
    T 0 0 = α ∧ T 1 1 = α ∧ T 0 1 * T 1 0 = ((1 - β ^ 2 : ℝ) : ℂ) := by
  obtain ⟨⟨h100, h111⟩, ⟨h200, h211⟩⟩ := pauliMat_one_two_diag_zero_aux
  let u : ℂ := pauliMat 1 0 1
  let w : ℂ := pauliMat 2 0 1
  have h1_10 : pauliMat 1 1 0 = star u := by
    have h := congrFun (congrFun (star_pauliMat 1) 1) 0
    simpa [u, star_eq_conjTranspose] using h.symm
  have h2_10 : pauliMat 2 1 0 = star w := by
    have h := congrFun (congrFun (star_pauliMat 2) 1) 0
    simpa [w, star_eq_conjTranspose] using h.symm
  have huu : u * star u = 1 := by
    have h := trace_pauliMat_mul_pauliMat 1 1
    rw [Matrix.trace_fin_two] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h100, h111, h1_10, ↓reduceIte] at h
    change (0 * 0 + u * star u) + (star u * u + 0 * 0) = 2 at h
    linear_combination h / 2
  have hww : w * star w = 1 := by
    have h := trace_pauliMat_mul_pauliMat 2 2
    rw [Matrix.trace_fin_two] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h200, h211, h2_10, ↓reduceIte] at h
    change (0 * 0 + w * star w) + (star w * w + 0 * 0) = 2 at h
    linear_combination h / 2
  have huw : u * star w + star u * w = 0 := by
    have h := trace_pauliMat_mul_pauliMat 1 2
    rw [Matrix.trace_fin_two] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h100, h111, h200, h211, h1_10, h2_10,
      Fin.isValue] at h
    change (0 * 0 + u * star w) + (star u * w + 0 * 0) = 0 at h
    linear_combination h
  dsimp only
  have hT : pauliLinearEquiv (pauliVec1B α β) =
      α • (1 : Mat 2) + pauliMat 1 + (Complex.I * (β : ℂ)) • pauliMat 2 := by
    rw [pauliLinearEquiv_apply, pauliMat_zero_def]
    simp
  rw [hT]
  refine ⟨by simp [h100, h200], by simp [h111, h211], ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, h1_10, h2_10, smul_eq_mul, mul_zero, zero_add]
  change (u + Complex.I * (β : ℂ) * w) * (star u + Complex.I * (β : ℂ) * star w) = _
  push_cast
  linear_combination huu + Complex.I * (β : ℂ) * huw - (β : ℂ) ^ 2 * hww +
    ((β : ℂ) ^ 2 * w * star w) * Complex.I_sq

private theorem det_fin_four_expand (A : Mat 4) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 -
        A 1 3 * A 2 2 * A 3 1 - A 1 2 * A 2 1 * A 3 3 - A 1 1 * A 2 3 * A 3 2) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 -
        A 1 3 * A 2 2 * A 3 0 - A 1 2 * A 2 0 * A 3 3 - A 1 0 * A 2 3 * A 3 2) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 -
        A 1 3 * A 2 1 * A 3 0 - A 1 1 * A 2 0 * A 3 3 - A 1 0 * A 2 3 * A 3 1) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 -
        A 1 2 * A 2 1 * A 3 0 - A 1 1 * A 2 0 * A 3 2 - A 1 0 * A 2 2 * A 3 1) := by
  rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  have h01 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h02 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h03 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h12 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h13 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h23 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32, hs2,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private theorem det_sub_kronecker_map_star {M : Mat 2} {α : ℂ} {r : ℝ}
    (h00 : M 0 0 = α) (h11 : M 1 1 = α) (hpq : M 0 1 * M 1 0 = (r : ℂ) ^ 2) (z : ℂ) :
    (z • (1 : Mat 4) -
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * ·) M (M.map star))).det =
      (z - (α + (r : ℂ)) * (star α + (r : ℂ))) *
        (z - (α - (r : ℂ)) * (star α + (r : ℂ))) *
        (z - (α - (r : ℂ)) * (star α - (r : ℂ))) *
        (z - (α + (r : ℂ)) * (star α - (r : ℂ))) := by
  let p := M 0 1
  let q := M 1 0
  let pb := star p
  let qb := star q
  let rc : ℂ := (r : ℂ)
  have hbpq : pb * qb = rc ^ 2 := by
    dsimp only [pb, qb, p, q, rc]
    have hst := congrArg star hpq
    rw [mul_comm]
    simpa [star_mul, star_pow] using hst
  let K : Mat 4 := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) M (M.map star))
  have hK : z • (1 : Mat 4) - K =
      Matrix.of
        ![![z - α * star α, -(α * pb), -(p * star α), -(p * pb)],
          ![-(α * qb), z - α * star α, -(p * qb), -(p * star α)],
          ![-(q * star α), -(q * pb), z - α * star α, -(α * pb)],
          ![-(q * qb), -(q * star α), -(α * qb), z - α * star α]] := by
    obtain ⟨hf00, hf01, hf10, hf11⟩ := finProdFinEquiv_two_apply
    ext i j
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [p, q, pb, qb, h00, h11, hf00, hf01, hf10, hf11]
  rw [hK, det_fin_four_expand]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  by_cases hp : p = 0
  · have hrc0 : rc = 0 := sq_eq_zero_iff.mp (by simpa [p, rc, hp] using hpq.symm)
    have hpb0 : pb = 0 := by simp [pb, hp]
    change _ =
      (z - (α + rc) * (star α + rc)) * (z - (α - rc) * (star α + rc)) *
        (z - (α - rc) * (star α - rc)) * (z - (α + rc) * (star α - rc))
    rw [hp, hpb0, hrc0]
    ring
  · have hpb : pb ≠ 0 := star_ne_zero.mpr hp
    have hq : q = rc ^ 2 * p⁻¹ := by
      calc q = p⁻¹ * (p * q) := by field_simp [hp]
        _ = rc ^ 2 * p⁻¹ := by rw [hpq, mul_comm]
    have hqb : qb = rc ^ 2 * pb⁻¹ := by
      calc qb = pb⁻¹ * (pb * qb) := by field_simp [hpb]
        _ = rc ^ 2 * pb⁻¹ := by rw [hbpq, mul_comm]
    change _ =
      (z - (α + rc) * (star α + rc)) * (z - (α - rc) * (star α + rc)) *
        (z - (α - rc) * (star α - rc)) * (z - (α + rc) * (star α - rc))
    rw [hq, hqb]
    field_simp [hp, hpb]
    ring

private theorem spectrum_smul_kronecker_map_star {M : Mat 2} {α : ℂ} {β c : ℝ}
    (hc : 0 < c) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h00 : M 0 0 = α) (h11 : M 1 1 = α) (hpq : M 0 1 * M 1 0 = ((1 - β ^ 2 : ℝ) : ℂ)) :
    let s : ℂ := (Real.sqrt (1 - β ^ 2) : ℂ)
    spectrum ℂ (((c⁻¹ : ℝ) : ℂ) •
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * ·) M (M.map star))) =
      { ((c⁻¹ : ℝ) : ℂ) * ((‖α + s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α - s) * (star α + s)), ((c⁻¹ : ℝ) : ℂ) * ((‖α - s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α + s) * (star α - s)) } := by
  let r : ℝ := Real.sqrt (1 - β ^ 2)
  have h1b : 0 ≤ 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hr_sq : (r : ℂ) ^ 2 = ((1 - β ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1b]
  have hpq' : M 0 1 * M 1 0 = (r : ℂ) ^ 2 := hpq.trans hr_sq.symm
  have hnorm_plus : (α + (r : ℂ)) * (star α + (r : ℂ)) = ((‖α + (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hst : star α + (r : ℂ) = star (α + (r : ℂ)) := by simp
    rw [hst, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnorm_minus : (α - (r : ℂ)) * (star α - (r : ℂ)) = ((‖α - (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hst : star α - (r : ℂ) = star (α - (r : ℂ)) := by simp
    rw [hst, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  let K : Mat 4 := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) M (M.map star))
  have hci_ne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hc.ne')
  have hci_mul : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  dsimp only
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hfactor : μ • (1 : Mat 4) - ((c⁻¹ : ℝ) : ℂ) • K =
      ((c⁻¹ : ℝ) : ℂ) • (((c : ℂ) * μ) • (1 : Mat 4) - K) := by
    rw [smul_sub, smul_smul, ← mul_assoc, hci_mul, one_mul]
  rw [hfactor, Matrix.det_smul, Fintype.card_fin, mul_eq_zero,
    det_sub_kronecker_map_star h00 h11 hpq' ((c : ℂ) * μ), hnorm_plus, hnorm_minus]
  have hpow_ne : ((c⁻¹ : ℝ) : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hci_ne
  have hroot : ∀ w : ℂ, (c : ℂ) * μ - w = 0 ↔ μ = ((c⁻¹ : ℝ) : ℂ) * w := fun w ↦ by
    rw [sub_eq_zero]
    exact ⟨fun h ↦ by rw [← h, ← mul_assoc, hci_mul, one_mul],
      fun h ↦ by rw [h, ← mul_assoc, mul_comm (c : ℂ), hci_mul, one_mul]⟩
  simp only [hpow_ne, false_or, mul_eq_zero, hroot, Set.mem_insert_iff, Set.mem_singleton_iff, r]
  tauto

/-- **Spectrum of `adjMat1BExplicit α β`** for $\beta \in [0, 1]$. -/
theorem spectrum_adjMat1BExplicit (α : ℂ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    let c : ℝ := Complex.normSq α + 1 + β ^ 2
    let s : ℂ := (Real.sqrt (1 - β ^ 2) : ℂ)
    spectrum ℂ (adjMat1BExplicit α β) =
      { ((c⁻¹ : ℝ) : ℂ) * ((‖α + s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α - s) * (star α + s)), ((c⁻¹ : ℝ) : ℂ) * ((‖α - s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α + s) * (star α - s)) } := by
  let c : ℝ := Complex.normSq α + 1 + β ^ 2
  have hc : 0 < c := by have := Complex.normSq_nonneg α; positivity
  have hkr : adjMat1BExplicit α β = ((c⁻¹ : ℝ) : ℂ) •
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (genMat1B α β) ((genMat1B α β).map star)) := by
    rw [← adjKroneckerMatrix_span_genMat1B]
    refine adjKroneckerMatrix_tauM2_span_singleton hc ?_
    rw [kmsInvInner_tauM2_apply, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      genMat1B_zero_zero, genMat1B_zero_one, genMat1B_one_zero, genMat1B_one_one,
      Complex.star_def, Complex.conj_ofReal, c]
    have hns : (starRingEnd ℂ) α * α = (Complex.normSq α : ℂ) := by rw [mul_comm, Complex.mul_conj]
    push_cast
    linear_combination hns
  dsimp only
  rw [hkr]
  exact spectrum_smul_kronecker_map_star hc hβ rfl rfl (by simp; ring)

/-- **Spectrum of the quantum adjacency matrix of `edgeSpace1B α β`** on $(M_2(\mathbb{C}), \tau)$
for $\beta \in [0, 1]$. -/
theorem spectrum_edgeSpace1B (α : ℂ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    let c : ℝ := Complex.normSq α + 1 + β ^ 2
    let s : ℂ := (Real.sqrt (1 - β ^ 2) : ℂ)
    spectrum ℂ (edgeSpaceToAdjMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β)) =
      { ((c⁻¹ : ℝ) : ℂ) * ((‖α + s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α - s) * (star α + s)), ((c⁻¹ : ℝ) : ℂ) * ((‖α - s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α + s) * (star α - s)) } := by
  let c : ℝ := Complex.normSq α + 1 + β ^ 2
  have hc : 0 < c := by have := Complex.normSq_nonneg α; positivity
  let T : Mat 2 := pauliLinearEquiv (pauliVec1B α β)
  have hinner : kmsInvInner tauM2 tauM2_isFaithfulPosFunctional T T = (c : ℂ) := by
    dsimp only [T, c]; rw [kmsInvInner_tauM2_pauliLinearEquiv, inner_pauliVec1B_self]
  obtain ⟨h00, h11, hpq⟩ := pauliLinearEquiv_pauliVec1B_entries α β
  dsimp only
  rw [spectrum_edgeSpaceToAdjMatrix_eq, edgeSpace1B_eq_span_pauliLinearEquiv,
    adjKroneckerMatrix_tauM2_span_singleton hc hinner]
  exact spectrum_smul_kronecker_map_star hc hβ h00 h11 hpq

/-- **Spectrum of `adjKroneckerMatrix` for `edgeSpace1B α β`** on $(M_2(\mathbb{C}), \tau)$ for
$\beta \in [0, 1]$. -/
theorem spectrum_adjKroneckerMatrix_edgeSpace1B (α : ℂ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    let c : ℝ := Complex.normSq α + 1 + β ^ 2
    let s : ℂ := (Real.sqrt (1 - β ^ 2) : ℂ)
    spectrum ℂ (adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β)) =
      { ((c⁻¹ : ℝ) : ℂ) * ((‖α + s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α - s) * (star α + s)), ((c⁻¹ : ℝ) : ℂ) * ((‖α - s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α + s) * (star α - s)) } := by
  dsimp only
  rw [← spectrum_edgeSpaceToAdjMatrix_eq]
  exact spectrum_edgeSpace1B α hβ

/-- Specialization of `spectrum_edgeSpace1B` to canonical parameters
$(\alpha, \beta) \in J^{(1B)}$. -/
theorem spectrum_edgeSpace1B_of_inIndexSet1B {α : ℂ} {β : ℝ} (h : InIndexSet1B α β) :
    let c : ℝ := Complex.normSq α + 1 + β ^ 2
    let s : ℂ := (Real.sqrt (1 - β ^ 2) : ℂ)
    spectrum ℂ (edgeSpaceToAdjMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β)) =
      { ((c⁻¹ : ℝ) : ℂ) * ((‖α + s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α - s) * (star α + s)), ((c⁻¹ : ℝ) : ℂ) * ((‖α - s‖ ^ 2 : ℝ) : ℂ),
        ((c⁻¹ : ℝ) : ℂ) * ((α + s) * (star α - s)) } :=
  spectrum_edgeSpace1B α ((inIndexSet1B_def α β).mp h).1

/-- `edgeSpace1B α β` is KMS-undirected if and only if $\mathrm{Im}\,\alpha = 0$ and $\beta = 0$. -/
@[grind =]
theorem isKMSUndirected_edgeSpace1B_iff (α : ℂ) (β : ℝ) :
    IsKMSUndirectedEdgeSpace (edgeSpace1B α β) ↔ α.im = 0 ∧ β = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_pauliSpace_conj, pauliSpace_edgeSpace1B]
  constructor
  · intro h
    have hv : pauliVec1B α β ∈ pauliSpace1B α β := by
      rw [pauliSpace1B_def]; exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := (mem_pauliSpace1B_iff α β _).mp (h (pauliVec1B α β) hv)
    have hc1 : c = 1 := by
      simpa using congrArg (fun v : Euc4 ↦ v 1) hc
    subst hc1
    have h0 : α = star α := by
      simpa using congrArg (fun v : Euc4 ↦ v 0) hc
    have h2 : Complex.I * (β : ℂ) = star (Complex.I * (β : ℂ)) := by
      simpa using congrArg (fun v : Euc4 ↦ v 2) hc
    have him : α.im = 0 := by
      have h := congrArg Complex.im h0
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have hβ0 : β = 0 := by
      have h := congrArg Complex.im h2
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im] at h
      linarith
    exact ⟨him, hβ0⟩
  · rintro ⟨him, rfl⟩ v hv
    obtain ⟨c, rfl⟩ := (mem_pauliSpace1B_iff α 0 v).mp hv
    refine (mem_pauliSpace1B_iff α 0 _).mpr ⟨star c, ?_⟩
    have hα : star α = α := Complex.conj_eq_iff_im.mpr him
    ext i
    fin_cases i <;> simp [hα]

/-- `edgeSpace1B α β` is GNS-undirected on $(M_2(\mathbb{C}), \tau)$ if and only if
$\mathrm{Im}\,\alpha = 0$ and $\beta = 0$. -/
@[grind =]
theorem isGNSUndirected_edgeSpace1B_iff (α : ℂ) (β : ℝ) :
    IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β) ↔
      α.im = 0 ∧ β = 0 := by
  rw [isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial
    tauM2 tauM2_isFaithfulPosFunctional tauM2_isTracial, isKMSUndirected_edgeSpace1B_iff]

/-- `edgeSpace1B α β` is never reflexive. -/
theorem not_isReflexive_edgeSpace1B (α : ℂ) (β : ℝ) :
    ¬ IsReflexiveEdgeSpace (edgeSpace1B α β) := by
  rw [isReflexiveEdgeSpace_iff_pauliVec1A_mem, pauliSpace_edgeSpace1B, mem_pauliSpace1B_iff]
  rintro ⟨c, hc⟩
  have h1 : c = 0 := by simpa using congrArg (fun v : Euc4 ↦ v 1) hc
  have h0 : c * α = 1 := by simpa using congrArg (fun v : Euc4 ↦ v 0) hc
  simp [h1] at h0

/-- `edgeSpace1B α β` is loopfree on $(M_2(\mathbb{C}), \tau)$ if and only if $\alpha = 0$. -/
@[grind =]
theorem isLoopfree_edgeSpace1B_iff (α : ℂ) (β : ℝ) :
    IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β) ↔ α = 0 := by
  rw [isLoopfreeEdgeSpace_tauM2_iff_pauliSpace, pauliSpace_edgeSpace1B]
  constructor
  · intro h
    have hv : pauliVec1B α β ∈ pauliSpace1B α β := by
      rw [pauliSpace1B_def]; exact Submodule.subset_span rfl
    simpa using h (pauliVec1B α β) hv
  · rintro rfl v hv
    obtain ⟨c, rfl⟩ := (mem_pauliSpace1B_iff 0 β v).mp hv
    simp

end Properties1B

/-! ### 3. Undirected One-Edge Quantum Graphs on $(M_2(\mathbb{C}), \tau)$ -/

section UndirectedOneEdge

/-- Characterization of `(r : ℂ)` at $\beta = 0$ in the canonical index set $J^{(1B)}$. -/
@[grind =]
theorem inIndexSet1B_ofReal_zero_iff {r : ℝ} : InIndexSet1B (r : ℂ) 0 ↔ 0 ≤ r := by
  rw [inIndexSet1B_def]
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h01o : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
  have hne1 : (0 : ℝ) ≠ 1 := zero_ne_one
  simp [h01, h01o, hne1, inArgHalfPlane_iff]

/-- **Classification of KMS- or GNS-undirected one-edge quantum graphs on
$(M_2(\mathbb{C}), \tau)$**: for any quantum graph $S \le M_2(\mathbb{C})$ with one quantum edge,
GNS-undirectedness and KMS-undirectedness coincide, and hold if and only if either
$S = \mathrm{edgeSpace1A}$ or $S$ is isomorphic on $(M_2(\mathbb{C}), \tau)$ to
`edgeSpace1B (α : ℂ) 0` for a unique real parameter $\alpha \ge 0$ (with the two branches mutually
exclusive). -/
theorem classification_tracial_undirected_one_edge
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 1) :
    (IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S ↔
      IsKMSUndirectedEdgeSpace S) ∧
    ¬ (S = edgeSpace1A ∧
      ∃ α : ℝ, 0 ≤ α ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B (α : ℂ) 0)) ∧
    (IsKMSUndirectedEdgeSpace S ↔
      S = edgeSpace1A ∨
        ∃! α : ℝ, 0 ≤ α ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B (α : ℂ) 0)) := by
  have hgns := isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial
    tauM2 tauM2_isFaithfulPosFunctional tauM2_isTracial S
  have hdisj : ¬ (S = edgeSpace1A ∧
      ∃ α : ℝ, 0 ≤ α ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B (α : ℂ) 0)) := by
    rintro ⟨rfl, α, -, hiso⟩
    exact not_isIsomorphicEdgeSpace_tauM2_edgeSpace1A_edgeSpace1B (α : ℂ) 0 hiso
  refine ⟨hgns, hdisj, ⟨fun hundir ↦ ?_, fun hbr ↦ ?_⟩⟩
  · obtain ⟨-, hor⟩ := classification_tracial_one_edge S hS
    rcases hor with hisoA | ⟨⟨α, β⟩, ⟨hJ, hisoB⟩, huniq⟩
    · exact Or.inl (isIsomorphicEdgeSpace_tauM2_edgeSpace1A_right_iff.mp hisoA)
    · have hundirB : IsKMSUndirectedEdgeSpace (edgeSpace1B α β) :=
        hisoB.isKMSUndirectedEdgeSpace_iff.mp hundir
      obtain ⟨him, rfl⟩ := (isKMSUndirected_edgeSpace1B_iff α β).mp hundirB
      have hα_eq : (α.re : ℂ) = α :=
        Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)
      rw [← hα_eq] at hJ hisoB
      have hα_nonneg : 0 ≤ α.re := inIndexSet1B_ofReal_zero_iff.mp hJ
      refine Or.inr ⟨α.re, ⟨hα_nonneg, hisoB⟩, fun r ⟨hr, hiso_r⟩ ↦ ?_⟩
      have hJr : InIndexSet1B (r : ℂ) 0 := inIndexSet1B_ofReal_zero_iff.mpr hr
      have hp := huniq (r, 0) ⟨hJr, hiso_r⟩
      have hfst : (r : ℂ) = α := congrArg Prod.fst hp
      rw [← hα_eq] at hfst
      exact Complex.ofReal_injective hfst
  · rcases hbr with rfl | ⟨α, ⟨-, hiso⟩, -⟩
    · exact isKMSUndirected_edgeSpace1A
    · exact hiso.isKMSUndirectedEdgeSpace_iff.mpr
        ((isKMSUndirected_edgeSpace1B_iff (α : ℂ) 0).mpr ⟨Complex.ofReal_im α, rfl⟩)

/-- **Undirected non-loopfree non-reflexive one-edge witness on $(M_2(\mathbb{C}), \tau)$**: the
quantum graph $\mathcal{G}_{1,0}^{(1B)}$ has one quantum edge and is both KMS- and GNS-undirected,
yet is isomorphic to neither $\mathcal{G}^{(1A)}$ nor $\mathcal{G}_{0,0}^{(1B)}$. -/
theorem edgeSpace1B_one_zero_undirected_not_iso_1A_or_zero :
    numQuantumEdges (edgeSpace1B 1 0) = 1 ∧
      IsKMSUndirectedEdgeSpace (edgeSpace1B 1 0) ∧
      IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 1 0) ∧
      ¬ IsIsomorphicEdgeSpace tauM2 (edgeSpace1B 1 0) edgeSpace1A ∧
      ¬ IsIsomorphicEdgeSpace tauM2 (edgeSpace1B 1 0) (edgeSpace1B 0 0) := by
  have h10 : InIndexSet1B 1 0 := by
    simpa using (inIndexSet1B_ofReal_zero_iff (r := 1)).mpr zero_le_one
  have h00 : InIndexSet1B 0 0 := (inIndexSet1B_def 0 0).mpr
    ⟨⟨le_refl 0, zero_le_one⟩, fun _ ↦ isNonnegRealComplex_zero, fun _ ↦ inArgHalfPlane_zero⟩
  refine ⟨numQuantumEdges_edgeSpace1B 1 0,
    (isKMSUndirected_edgeSpace1B_iff 1 0).mpr ⟨by simp, rfl⟩,
    (isGNSUndirected_edgeSpace1B_iff 1 0).mpr ⟨by simp, rfl⟩,
    not_isIsomorphicEdgeSpace_tauM2_edgeSpace1B_edgeSpace1A 1 0, fun hiso ↦ ?_⟩
  have heq := (isIsomorphicEdgeSpace_tauM2_edgeSpace1B_iff h10 h00).mp hiso
  exact one_ne_zero heq.1

/-- **Reflexive-or-loopfree specialization of undirected one-edge quantum graphs on
$(M_2(\mathbb{C}), \tau)$**: among one-edge quantum graphs that are either reflexive or loopfree,
up to isomorphism the only KMS- or GNS-undirected graphs are `edgeSpace1A` and `edgeSpace1B 0 0`. -/
theorem classification_tracial_undirected_refl_or_loopfree_one_edge
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 1)
    (hRL : IsReflexiveEdgeSpace S ∨ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S) :
    IsKMSUndirectedEdgeSpace S ↔
      S = edgeSpace1A ∨ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B 0 0) := by
  obtain ⟨-, -, hiff⟩ := classification_tracial_undirected_one_edge S hS
  rw [hiff]
  refine or_congr_right ⟨?_, fun hiso ↦ ?_⟩
  · rintro ⟨α, ⟨-, hiso⟩, -⟩
    rcases hRL with hR | hL
    · exact absurd (hiso.isReflexiveEdgeSpace_iff.mp hR) (not_isReflexive_edgeSpace1B (α : ℂ) 0)
    · have hL' := (hiso.isLoopfreeEdgeSpace_iff tauM2_isFaithfulPosFunctional).mp hL
      have hα0 : (α : ℂ) = 0 := (isLoopfree_edgeSpace1B_iff (α : ℂ) 0).mp hL'
      rwa [hα0] at hiso
  · refine ⟨0, ⟨le_refl 0, by simpa using hiso⟩, fun α ⟨hα, hiso'⟩ ↦ ?_⟩
    have h00 : InIndexSet1B ((0 : ℝ) : ℂ) 0 := inIndexSet1B_ofReal_zero_iff.mpr (le_refl 0)
    have hα0 : InIndexSet1B (α : ℂ) 0 := inIndexSet1B_ofReal_zero_iff.mpr hα
    have htrans :
        IsIsomorphicEdgeSpace tauM2 (edgeSpace1B (α : ℂ) 0) (edgeSpace1B ((0 : ℝ) : ℂ) 0) :=
      hiso'.symm.trans (by simpa using hiso)
    exact Complex.ofReal_injective
      ((isIsomorphicEdgeSpace_tauM2_edgeSpace1B_iff hα0 h00).mp htrans).1

/-- **Unique loopfree undirected one-edge quantum graph on $(M_2(\mathbb{C}), \tau)$**: a loopfree
one-edge quantum graph $S$ on $(M_2(\mathbb{C}), \tau)$ is KMS-undirected (equivalently
GNS-undirected) if and only if $S$ is isomorphic to `edgeSpace1B 0 0`. -/
theorem classification_tracial_undirected_loopfree_one_edge
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 1)
    (hL : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S) :
    IsKMSUndirectedEdgeSpace S ↔ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B 0 0) := by
  rw [classification_tracial_undirected_refl_or_loopfree_one_edge S hS (Or.inr hL)]
  exact ⟨fun h ↦ h.resolve_left (fun hA ↦ not_isLoopfree_edgeSpace1A (hA ▸ hL)), Or.inr⟩

/-- Explicit anti-diagonal swap matrix formula for `adjMat1BExplicit 0 0`. -/
theorem adjMat1BExplicit_zero_zero :
    adjMat1BExplicit 0 0 =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjMat1BExplicit]

/-- Explicit $4 \times 4$ matrix formula for `adjMat1BExplicit 0 β`. -/
theorem adjMat1BExplicit_zero (β : ℝ) :
    adjMat1BExplicit 0 β =
      (((1 + β ^ 2)⁻¹ : ℝ) : ℂ) •
        Matrix.of
          ![![0, 0, 0, (((1 + β) ^ 2 : ℝ) : ℂ)],
            ![0, 0, ((1 - β ^ 2 : ℝ) : ℂ), 0],
            ![0, ((1 - β ^ 2 : ℝ) : ℂ), 0, 0],
            ![(((1 - β) ^ 2 : ℝ) : ℂ), 0, 0, 0]] := by
  rw [adjMat1BExplicit_def, Complex.normSq_zero, zero_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end UndirectedOneEdge

/-! ### 4. Complete Classification of Loopfree Quantum Graphs on $(M_2(\mathbb{C}), \tau)$ -/

section LoopfreeClassification

/-- The **complete loopfree quantum graph** $(\mathbb{C} I_n)^\perp$ on
$(M_n(\mathbb{C}), \psi)$. -/
def completeLoopfreeEdgeSpace {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) :
    Submodule ℂ (Mat n) :=
  complementEdgeSpace ψ hψ (trivialEdgeSpace n)

/-- Definitional formula for `completeLoopfreeEdgeSpace`. -/
theorem completeLoopfreeEdgeSpace_def {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) :
    completeLoopfreeEdgeSpace ψ hψ = complementEdgeSpace ψ hψ (trivialEdgeSpace n) := by rfl

/-- Membership characterization for `completeLoopfreeEdgeSpace ψ hψ`. -/
@[simp, grind =]
theorem mem_completeLoopfreeEdgeSpace_iff {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ}
    {hψ : IsFaithfulPosFunctional ψ} {Y : Mat n} :
    Y ∈ completeLoopfreeEdgeSpace ψ hψ ↔ kmsInvInner ψ hψ 1 Y = 0 := by
  rw [completeLoopfreeEdgeSpace_def, mem_complementEdgeSpace_iff]
  refine ⟨fun h ↦ h 1 (by rw [trivialEdgeSpace_def]; exact Submodule.mem_span_singleton_self 1),
    fun h X hX ↦ ?_⟩
  rw [trivialEdgeSpace_def, Submodule.mem_span_singleton] at hX
  obtain ⟨c, rfl⟩ := hX
  rw [kmsInvInner_smul_left, h, mul_zero]

/-- `completeLoopfreeEdgeSpace ψ hψ` is loopfree on $(M_n(\mathbb{C}), \psi)$. -/
theorem isLoopfreeEdgeSpace_completeLoopfreeEdgeSpace {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) :
    IsLoopfreeEdgeSpace ψ hψ (completeLoopfreeEdgeSpace ψ hψ) := by
  rw [completeLoopfreeEdgeSpace_def, isLoopfreeEdgeSpace_complementEdgeSpace_iff]
  exact isReflexiveEdgeSpace_trivialEdgeSpace

/-- `completeLoopfreeEdgeSpace ψ hψ` has $n^2 - 1$ quantum edges ($n \ge 1$). -/
@[simp, grind =]
theorem numQuantumEdges_completeLoopfreeEdgeSpace {n : ℕ} [NeZero n] (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) :
    numQuantumEdges (completeLoopfreeEdgeSpace ψ hψ) = n * n - 1 := by
  rw [completeLoopfreeEdgeSpace_def, numQuantumEdges_complementEdgeSpace,
    numQuantumEdges_trivialEdgeSpace]

/-- Every loopfree quantum edge space on $(M_n(\mathbb{C}), \psi)$ is contained in
`completeLoopfreeEdgeSpace ψ hψ`. -/
theorem le_completeLoopfreeEdgeSpace_of_isLoopfree {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ}
    {hψ : IsFaithfulPosFunctional ψ} {S : Submodule ℂ (Mat n)}
    (hL : IsLoopfreeEdgeSpace ψ hψ S) :
    S ≤ completeLoopfreeEdgeSpace ψ hψ :=
  fun Y hY ↦ mem_completeLoopfreeEdgeSpace_iff.mpr ((isLoopfreeEdgeSpace_iff ψ hψ).mp hL Y hY)

/-- A loopfree quantum graph on $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$) has $n^2 - 1$ quantum edges
if and only if it equals `completeLoopfreeEdgeSpace ψ hψ`. -/
theorem numQuantumEdges_eq_pred_mul_self_iff_of_isLoopfree {n : ℕ} [NeZero n]
    {ψ : Mat n →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ} {S : Submodule ℂ (Mat n)}
    (hL : IsLoopfreeEdgeSpace ψ hψ S) :
    numQuantumEdges S = n * n - 1 ↔ S = completeLoopfreeEdgeSpace ψ hψ := by
  refine ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq (le_completeLoopfreeEdgeSpace_of_isLoopfree hL)
    ?_, fun h ↦ by rw [h, numQuantumEdges_completeLoopfreeEdgeSpace]⟩
  rw [← numQuantumEdges_def, ← numQuantumEdges_def, h, numQuantumEdges_completeLoopfreeEdgeSpace]

/-- Membership of `(0, β)` in $J^{(1B)}$ is equivalent to $\beta \in [0, 1]$. -/
@[grind =]
theorem inIndexSet1B_zero_iff {β : ℝ} : InIndexSet1B 0 β ↔ β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [inIndexSet1B_def]
  exact ⟨fun h ↦ h.1, fun hβ ↦ ⟨hβ, fun _ ↦ isNonnegRealComplex_zero, fun _ ↦ inArgHalfPlane_zero⟩⟩

/-- `edgeSpace1B 0 β` is KMS-undirected if and only if $\beta = 0$. -/
@[grind =]
theorem isKMSUndirected_edgeSpace1B_zero_iff (β : ℝ) :
    IsKMSUndirectedEdgeSpace (edgeSpace1B 0 β) ↔ β = 0 := by
  rw [isKMSUndirected_edgeSpace1B_iff]
  simp

/-- `edgeSpace1B 0 β` is GNS-undirected on $(M_2(\mathbb{C}), \tau)$ if and only if $\beta = 0$. -/
@[grind =]
theorem isGNSUndirected_edgeSpace1B_zero_iff (β : ℝ) :
    IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β) ↔ β = 0 := by
  rw [isGNSUndirected_edgeSpace1B_iff]
  simp

/-- **Spectrum of the loopfree one-edge quantum graph `edgeSpace1B 0 β`** on
$(M_2(\mathbb{C}), \tau)$ for $\beta \in [0, 1]$. -/
theorem spectrum_edgeSpace1B_zero {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    spectrum ℂ (edgeSpaceToAdjMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β)) =
      { (((1 - β ^ 2) / (1 + β ^ 2) : ℝ) : ℂ), (((β ^ 2 - 1) / (1 + β ^ 2) : ℝ) : ℂ) } := by
  rw [spectrum_edgeSpace1B 0 hβ]
  let r : ℝ := Real.sqrt (1 - β ^ 2)
  have h1b : 0 ≤ 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hr_sq : r ^ 2 = 1 - β ^ 2 := Real.sq_sqrt h1b
  have hnorm_pos : ‖(r : ℂ)‖ ^ 2 = 1 - β ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hr_sq]
  have hnorm_neg : ‖-(r : ℂ)‖ ^ 2 = 1 - β ^ 2 := by rw [norm_neg, hnorm_pos]
  have hprod : ((r : ℂ)) * (-(r : ℂ)) = ((β ^ 2 - 1 : ℝ) : ℂ) := by
    have h1 : (r : ℂ) * (-(r : ℂ)) = -((r : ℂ) ^ 2) := by ring
    rw [h1, ← Complex.ofReal_pow, hr_sq]
    push_cast; ring
  have hprod' : (-(r : ℂ)) * (r : ℂ) = ((β ^ 2 - 1 : ℝ) : ℂ) := by
    rw [mul_comm, hprod]
  let c₀ : ℝ := Complex.normSq (0 : ℂ) + 1 + β ^ 2
  change { ((c₀⁻¹ : ℝ) : ℂ) * ((‖(0 : ℂ) + (r : ℂ)‖ ^ 2 : ℝ) : ℂ),
      ((c₀⁻¹ : ℝ) : ℂ) * (((0 : ℂ) - (r : ℂ)) * (star (0 : ℂ) + (r : ℂ))),
      ((c₀⁻¹ : ℝ) : ℂ) * ((‖(0 : ℂ) - (r : ℂ)‖ ^ 2 : ℝ) : ℂ),
      ((c₀⁻¹ : ℝ) : ℂ) * (((0 : ℂ) + (r : ℂ)) * (star (0 : ℂ) - (r : ℂ))) } = _
  simp only [c₀, Complex.normSq_zero, zero_add, zero_sub, star_zero, hnorm_pos, hnorm_neg, hprod,
    hprod', ← Complex.ofReal_mul]
  have ha : (1 + β ^ 2)⁻¹ * (1 - β ^ 2) = (1 - β ^ 2) / (1 + β ^ 2) := by ring
  have hb : (1 + β ^ 2)⁻¹ * (β ^ 2 - 1) = (β ^ 2 - 1) / (1 + β ^ 2) := by ring
  rw [ha, hb]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Classification of loopfree one-edge tracial quantum graphs on $(M_2(\mathbb{C}), \tau)$**:
every loopfree quantum graph $S \le M_2(\mathbb{C})$ with one quantum edge is isomorphic to
`edgeSpace1B 0 β` for a unique $\beta \in [0, 1]$. -/
theorem classification_loopfree_tracial_one_edge
    {S : Submodule ℂ (Mat 2)} (hL : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S)
    (hS : numQuantumEdges S = 1) :
    ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B 0 β) := by
  obtain ⟨-, hor⟩ := classification_tracial_one_edge S hS
  rcases hor with hisoA | ⟨⟨α, β⟩, ⟨hJ, hisoB⟩, huniq⟩
  · exact absurd ((hisoA.isLoopfreeEdgeSpace_iff tauM2_isFaithfulPosFunctional).mp hL)
      not_isLoopfree_edgeSpace1A
  · have hLB := (hisoB.isLoopfreeEdgeSpace_iff tauM2_isFaithfulPosFunctional).mp hL
    have hα0 : α = 0 := (isLoopfree_edgeSpace1B_iff α β).mp hLB
    subst hα0
    refine ⟨β, ⟨inIndexSet1B_zero_iff.mp hJ, hisoB⟩, fun β' ⟨hβ', hisoB'⟩ ↦ ?_⟩
    exact congrArg Prod.snd (huniq (0, β') ⟨inIndexSet1B_zero_iff.mpr hβ', hisoB'⟩)

/-- **Classification of loopfree two-edge tracial quantum graphs on $(M_2(\mathbb{C}), \tau)$**:
every loopfree quantum graph $S \le M_2(\mathbb{C})$ with two quantum edges is isomorphic to the
loopfree complement of `edgeSpace1B 0 β` for a unique $\beta \in [0, 1]$. -/
theorem classification_loopfree_tracial_two_edges
    {S : Submodule ℂ (Mat 2)} (hL : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S)
    (hS : numQuantumEdges S = 2) :
    ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧
      IsIsomorphicEdgeSpace tauM2 S
        (loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β)) := by
  let S' := loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S
  have hLS' : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S' :=
    isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S
  have hEdgesS' : numQuantumEdges S' = 1 := by
    dsimp only [S']
    rw [numQuantumEdges_loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional hL, hS]
  have hiff : ∀ β : ℝ,
      IsIsomorphicEdgeSpace tauM2 S
        (loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β)) ↔
      IsIsomorphicEdgeSpace tauM2 S' (edgeSpace1B 0 β) := fun β ↦ by
    have hL0 : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β) :=
      (isLoopfree_edgeSpace1B_iff 0 β).mpr rfl
    have hLC0 := isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace
      tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β)
    rw [← isIsomorphicEdgeSpace_loopfreeComplementEdgeSpace_iff
      tauM2 tauM2_isFaithfulPosFunctional hL hLC0,
      loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace
        tauM2 tauM2_isFaithfulPosFunctional hL0]
  obtain ⟨β, ⟨hβ, hiso⟩, huniq⟩ := classification_loopfree_tracial_one_edge hLS' hEdgesS'
  exact ⟨β, ⟨hβ, (hiff β).mpr hiso⟩, fun β' ⟨hβ', hiso'⟩ ↦ huniq β' ⟨hβ', (hiff β').mp hiso'⟩⟩

/-- **Classification of loopfree three-edge tracial quantum graphs on $(M_2(\mathbb{C}), \tau)$**:
the unique loopfree quantum graph with three quantum edges is `completeLoopfreeEdgeSpace`. -/
theorem classification_loopfree_tracial_three_edges
    {S : Submodule ℂ (Mat 2)} (hL : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S)
    (hS : numQuantumEdges S = 3) :
    S = completeLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional :=
  (numQuantumEdges_eq_pred_mul_self_iff_of_isLoopfree hL).mp hS

/-- **Complete classification of loopfree quantum graphs on $(M_2(\mathbb{C}), \tau)$**:
for any loopfree quantum graph $S$ on $(M_2(\mathbb{C}), \tau)$:
1. If $S$ has $1$ quantum edge, then $S$ is isomorphic to `edgeSpace1B 0 β` for a unique
   $\beta \in [0, 1]$, where `edgeSpace1B 0 β` is KMS- or GNS-undirected iff $\beta = 0$ and has
   spectrum $\{(1 - \beta^2)/(1 + \beta^2), (\beta^2 - 1)/(1 + \beta^2)\}$.
2. If $S$ has $2$ quantum edges, then $S$ is isomorphic to the loopfree complement of
   `edgeSpace1B 0 β` for a unique $\beta \in [0, 1]$.
3. If $S$ has $3$ quantum edges, then $S$ equals the complete loopfree quantum graph
   `complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (trivialEdgeSpace 2)`. -/
theorem classification_loopfree_tracial_M2
    (S : Submodule ℂ (Mat 2))
    (hL : IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S) :
    (numQuantumEdges S = 1 →
      (∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B 0 β)) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (IsKMSUndirectedEdgeSpace (edgeSpace1B 0 β) ↔ β = 0) ∧
        (IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β) ↔
          β = 0) ∧
        spectrum ℂ
          (edgeSpaceToAdjMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β)) =
          { (((1 - β ^ 2) / (1 + β ^ 2) : ℝ) : ℂ), (((β ^ 2 - 1) / (1 + β ^ 2) : ℝ) : ℂ) }) ∧
    (numQuantumEdges S = 2 →
      ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧
        IsIsomorphicEdgeSpace tauM2 S
          (loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B 0 β))) ∧
    (numQuantumEdges S = 3 →
      S = complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (trivialEdgeSpace 2)) :=
  ⟨fun h1 ↦ ⟨classification_loopfree_tracial_one_edge hL h1, fun β hβ ↦
    ⟨isKMSUndirected_edgeSpace1B_zero_iff β, isGNSUndirected_edgeSpace1B_zero_iff β,
      spectrum_edgeSpace1B_zero hβ⟩⟩,
    classification_loopfree_tracial_two_edges hL,
    fun h3 ↦ by
      rw [← completeLoopfreeEdgeSpace_def]
      exact classification_loopfree_tracial_three_edges hL h3⟩

end LoopfreeClassification

end Papers.arxiv_2507_15534
