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

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Rpow

/-!
# Non-Loopfree Tracial Quantum Graphs with Two Quantum Edges

Classification and structural properties of non-loopfree directed quantum graphs with two quantum
edges on the tracial quantum set $(M_2(\mathbb{C}), \tau) = (M_2(\mathbb{C}), 2\mathrm{Tr})$,
together with the classification of reflexive two-edge tracial quantum graphs and explicit
$4 \times 4$ Kronecker quantum adjacency matrices under standard Lean axioms
(`arXiv:2507.15534v2`, Section 6).

## Main declarations
* `Papers.arxiv_2507_15534.edgeSpace2`, `Papers.arxiv_2507_15534.pauliSpace_edgeSpace2`,
  `Papers.arxiv_2507_15534.numQuantumEdges_edgeSpace2`,
  `Papers.arxiv_2507_15534.not_isLoopfree_edgeSpace2`: canonical two-edge non-loopfree tracial
  quantum edge spaces $\mathcal{G}^{(2)}_{\beta,\gamma,\delta}$ reconstructed from
  $V^{(2)}_{\beta,\gamma,\delta}$.
* `Papers.arxiv_2507_15534.not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero_one_I`,
  `Papers.arxiv_2507_15534.not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero`: concrete
  non-loopfree two-edge quantum graphs on $(M_2(\mathbb{C}), \tau)$ with no isomorphic
  representative in the literal printed index set `InPaperLiteralIndexSet2`.
* `Papers.arxiv_2507_15534.isIsomorphicEdgeSpace_edgeSpace2_iff`,
  `Papers.arxiv_2507_15534.classification_tracial_nonloopfree_two_edges`: unique isomorphism
  classification of non-loopfree two-edge quantum graphs on $(M_2(\mathbb{C}), \tau)$ over the
  repaired parameter set `InIndexSet2`.
* `Papers.arxiv_2507_15534.genMat2Fst`, `Papers.arxiv_2507_15534.genMat2Snd`,
  `Papers.arxiv_2507_15534.adjMat2Explicit`: explicit $2 \times 2$ spanning matrices and
  $4 \times 4$ Kronecker quantum adjacency matrices for $\mathcal{G}^{(2)}_{\beta,\gamma,\delta}$.
* `Papers.arxiv_2507_15534.isKMSUndirected_edgeSpace2_iff`,
  `Papers.arxiv_2507_15534.isGNSUndirected_edgeSpace2_iff`,
  `Papers.arxiv_2507_15534.inIndexSet2_undirected_iff`,
  `Papers.arxiv_2507_15534.isReflexive_edgeSpace2_iff`: undirectedness and reflexivity
  characterizations for `edgeSpace2 β γ δ`.
* `Papers.arxiv_2507_15534.classification_tracial_reflexive_two_edges`,
  `Papers.arxiv_2507_15534.isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_kmsUndirected`,
  `Papers.arxiv_2507_15534.adjMat2Explicit_zero_zero`,
  `Papers.arxiv_2507_15534.adjMat2Explicit_half_ne_remark`,
  `Papers.arxiv_2507_15534.adjMat2Explicit_zero_zero_zero`: classification and explicit adjacency
  matrices of reflexive and reflexive undirected two-edge quantum graphs on
  $(M_2(\mathbb{C}), \tau)$.

## Source correspondence
* `\label{t2e::thm:classification_of_t2e_qgraphs}`
  (`Chapter/6_tracial_2edges.tex`, lines 229–259): `edgeSpace2`,
  `pauliSpace_edgeSpace2`, `numQuantumEdges_edgeSpace2`, `not_isLoopfree_edgeSpace2`,
  `not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero_one_I`,
  `not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero`,
  `isIsomorphicEdgeSpace_edgeSpace2_iff`, `classification_tracial_nonloopfree_two_edges`.
* `\label{t2e::prop:properties_of_G_alpha,beta,delta^(2)}`
  (`Chapter/6_tracial_2edges.tex`, lines 268–447): `genMat2Fst`, `genMat2Snd`, `adjMat2Explicit`,
  `adjKroneckerMatrix_span_genMat2`, `isKMSUndirected_edgeSpace2_iff`,
  `isGNSUndirected_edgeSpace2_iff`, `inIndexSet2_undirected_iff`,
  `isGNSUndirected_edgeSpace2_iff_of_inIndexSet2`, `isReflexive_edgeSpace2_iff`.
* Closing remark (`Chapter/6_tracial_2edges.tex`, lines 450–473):
  `classification_tracial_reflexive_two_edges`,
  `isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_kmsUndirected`,
  `isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_gnsUndirected`,
  `adjMat2Explicit_zero_zero`, `adjMat2Explicit_half_ne_remark`,
  `adjMat2Explicit_zero_zero_zero`.

## Formalization Notes
* In `arXiv:2507.15534v2`, `\label{t2e::thm:classification_of_t2e_qgraphs}`
  (`Chapter/6_tracial_2edges.tex`, lines 229–246) inherits the $\beta = 0$ phase typo
  $\arg(\delta) = \arg(\gamma) + \pi$ from `\label{tra::eq:J^(2)}` (`lines 34–38`): both
  `edgeSpace2 0 1 Complex.I` and `edgeSpace2 0 0 0` are genuine non-loopfree two-edge quantum
  graphs on $(M_2(\mathbb{C}), \tau)$ admitting no isomorphic representative in
  `InPaperLiteralIndexSet2` (`not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero_one_I`,
  `not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero`). Replacing the index set by the
  proof's $\delta = i \eta \gamma$ ($\eta \in [0, 1]$) parameterization `InIndexSet2` restores
  exact existence and uniqueness (`classification_tracial_nonloopfree_two_edges`).
* In the closing remark of Section 6 (`Chapter/6_tracial_2edges.tex`, lines 455–460), the
  displayed matrix $A^{(2)}_{\beta,0,0}$ writes $(1 \pm \beta)/(1 \mp \beta)$ in entries $(0, 3)$
  and $(3, 0)$ and $1$ in entries $(1, 2)$ and $(2, 1)$, whereas specializing the general formula
  of `\label{t2e::prop:properties_of_G_alpha,beta,delta^(2)}` (`lines 287–307`) at
  $\gamma = \delta = 0$ ($c_1 = 1 + \beta^2$, $c_2 = 1$) yields $(1 \pm \beta)^2 / (1 + \beta^2)$
  and $(1 - \beta^2) / (1 + \beta^2)$ (`adjMat2Explicit_zero_zero`, witnessed at $\beta = 1/2$ by
  `adjMat2Explicit_half_ne_remark`).
-/

public section
noncomputable section

open Matrix Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

/-! ### 1. Classification of Non-Loopfree Two-Edge Tracial Quantum Graphs -/

section Classification

/-- Canonical non-loopfree two-edge quantum edge space $S^{(2)}_{\beta,\gamma,\delta} \subseteq
M_2(\mathbb{C})$ on $(M_2(\mathbb{C}), \tau)$ with Pauli space $V^{(2)}_{\beta,\gamma,\delta}$. -/
def edgeSpace2 (β : ℝ) (γ δ : ℂ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfPauliSpace (pauliSpace2 β γ δ)

/-- Definitional formula for `edgeSpace2`. -/
theorem edgeSpace2_def (β : ℝ) (γ δ : ℂ) :
    edgeSpace2 β γ δ = edgeSpaceOfPauliSpace (pauliSpace2 β γ δ) := by rfl

/-- Membership characterization for `edgeSpace2 β γ δ` via `pauliLinearEquiv.symm`. -/
@[simp, grind =]
theorem mem_edgeSpace2_iff {β : ℝ} {γ δ : ℂ} {X : Mat 2} :
    X ∈ edgeSpace2 β γ δ ↔ pauliLinearEquiv.symm X ∈ pauliSpace2 β γ δ := by
  rw [edgeSpace2_def, mem_edgeSpaceOfPauliSpace_iff]

/-- The Pauli space of `edgeSpace2 β γ δ` is `pauliSpace2 β γ δ`. -/
@[simp, grind =]
theorem pauliSpace_edgeSpace2 (β : ℝ) (γ δ : ℂ) :
    pauliSpace (edgeSpace2 β γ δ) = pauliSpace2 β γ δ := by
  rw [edgeSpace2_def, pauliSpace_edgeSpaceOfPauliSpace]

/-- Every quantum edge space `edgeSpace2 β γ δ` has exactly $2$ quantum edges. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpace2 (β : ℝ) (γ δ : ℂ) :
    numQuantumEdges (edgeSpace2 β γ δ) = 2 := by
  rw [edgeSpace2_def, numQuantumEdges_edgeSpaceOfPauliSpace, finrank_pauliSpace2]

/-- Every quantum edge space `edgeSpace2 β γ δ` on $(M_2(\mathbb{C}), \tau)$ is non-loopfree. -/
theorem not_isLoopfree_edgeSpace2 (β : ℝ) (γ δ : ℂ) :
    ¬ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace2 β γ δ) := by
  rw [isLoopfreeEdgeSpace_tauM2_iff_pauliSpace, pauliSpace_edgeSpace2]
  exact not_forall_inner_pauliVec1A_eq_zero_pauliSpace2 β γ δ

/-- Quantum-graph counterexample 1 for the literal printed index set: the non-loopfree two-edge
quantum graph `edgeSpace2 0 1 Complex.I` on $(M_2(\mathbb{C}), \tau)$ is not isomorphic to
`edgeSpace2 β γ δ` for any $(\beta, \gamma, \delta)$ satisfying `InPaperLiteralIndexSet2`. -/
theorem not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero_one_I :
    ¬ ∃ (β : ℝ) (γ δ : ℂ), InPaperLiteralIndexSet2 β γ δ ∧
      IsIsomorphicEdgeSpace tauM2 (edgeSpace2 0 1 Complex.I) (edgeSpace2 β γ δ) := by
  rintro ⟨β, γ, δ, hlit, hiso⟩
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace2, pauliSpace_edgeSpace2] at hiso
  exact not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero_one_I ⟨β, γ, δ, hlit, hiso⟩

/-- Quantum-graph counterexample 2 for the literal printed index set: the reflexive undirected
two-edge quantum graph `edgeSpace2 0 0 0` on $(M_2(\mathbb{C}), \tau)$ is not isomorphic to
`edgeSpace2 β γ δ` for any $(\beta, \gamma, \delta)$ satisfying `InPaperLiteralIndexSet2`. -/
theorem not_exists_paperLiteralIndexSet2_iso_edgeSpace2_zero :
    ¬ ∃ (β : ℝ) (γ δ : ℂ), InPaperLiteralIndexSet2 β γ δ ∧
      IsIsomorphicEdgeSpace tauM2 (edgeSpace2 0 0 0) (edgeSpace2 β γ δ) := by
  rintro ⟨β, γ, δ, hlit, hiso⟩
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace2, pauliSpace_edgeSpace2] at hiso
  exact not_exists_inPaperLiteralIndexSet2_pauliSpace2_zero ⟨β, γ, δ, hlit, hiso⟩

/-- Two canonical two-edge quantum graphs `edgeSpace2 β γ δ` and `edgeSpace2 β' γ' δ'` with
parameters in `InIndexSet2` are isomorphic on $(M_2(\mathbb{C}), \tau)$ if and only if
$(\beta, \gamma, \delta) = (\beta', \gamma', \delta')$. -/
theorem isIsomorphicEdgeSpace_edgeSpace2_iff {β β' : ℝ} {γ δ γ' δ' : ℂ}
    (h : InIndexSet2 β γ δ) (h' : InIndexSet2 β' γ' δ') :
    IsIsomorphicEdgeSpace tauM2 (edgeSpace2 β γ δ) (edgeSpace2 β' γ' δ') ↔
      β = β' ∧ γ = γ' ∧ δ = δ' := by
  rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace2, pauliSpace_edgeSpace2]
  exact pauliSpace2_orbit_eq_iff h h'

/-- **Classification of non-loopfree tracial quantum graphs with two quantum edges**: every
non-loopfree quantum graph $S \subseteq M_2(\mathbb{C})$ on $(M_2(\mathbb{C}), \tau)$ with two
quantum edges is isomorphic to `edgeSpace2 β γ δ` for a unique parameter triple
$(\beta, \gamma, \delta)$ satisfying `InIndexSet2`. -/
theorem classification_tracial_nonloopfree_two_edges
    (S : Submodule ℂ (Mat 2))
    (hedges : numQuantumEdges S = 2)
    (hnotloop : ¬ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S) :
    ∃! p : ℝ × ℂ × ℂ, InIndexSet2 p.1 p.2.1 p.2.2 ∧
      IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 p.1 p.2.1 p.2.2) := by
  have hdim : Module.finrank ℂ (pauliSpace S) = 2 := by
    rw [finrank_pauliSpace, hedges]
  have hnotperp : ∃ w ∈ pauliSpace S, ⟪pauliVec1A, w⟫_ℂ ≠ 0 := by
    rw [isLoopfreeEdgeSpace_tauM2_iff_pauliSpace] at hnotloop
    push Not at hnotloop
    exact hnotloop
  have hequiv : ∀ p : ℝ × ℂ × ℂ,
      IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 p.1 p.2.1 p.2.2) ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (pauliSpace S).map (blockDiag1SO3 R).toLinearMap =
            pauliSpace2 p.1 p.2.1 p.2.2 := fun p ↦ by
    rw [isIsomorphicEdgeSpace_tauM2_iff, pauliSpace_edgeSpace2]
  simp_rw [hequiv]
  exact classification_of_planes_C4_so3 (pauliSpace S) hdim hnotperp

end Classification

/-! ### 2. Spanning Matrices, Explicit Adjacency Matrix, and Structural Properties -/

section PropertiesAndAdjacency

/-- First $2 \times 2$ spanning matrix
$T_1 = \begin{pmatrix} 0 & 1 + \beta \\ 1 - \beta & 0 \end{pmatrix}$ for
$\mathcal{G}^{(2)}_{\beta,\gamma,\delta}$. -/
def genMat2Fst (β : ℝ) : Mat 2 :=
  Matrix.of ![![(0 : ℂ), ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), 0]]

/-- Definitional formula for `genMat2Fst`. -/
theorem genMat2Fst_def (β : ℝ) :
    genMat2Fst β = Matrix.of ![![(0 : ℂ), ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), 0]] := by
  rfl

/-- Entry `(0, 0)` of `genMat2Fst β`. -/
@[simp, grind =]
theorem genMat2Fst_apply_zero_zero (β : ℝ) : genMat2Fst β 0 0 = 0 := by rfl

/-- Entry `(0, 1)` of `genMat2Fst β`. -/
@[simp, grind =]
theorem genMat2Fst_apply_zero_one (β : ℝ) : genMat2Fst β 0 1 = ((1 + β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 0)` of `genMat2Fst β`. -/
@[simp, grind =]
theorem genMat2Fst_apply_one_zero (β : ℝ) : genMat2Fst β 1 0 = ((1 - β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 1)` of `genMat2Fst β`. -/
@[simp, grind =]
theorem genMat2Fst_apply_one_one (β : ℝ) : genMat2Fst β 1 1 = 0 := by rfl

/-- Second $2 \times 2$ spanning matrix
$T_2 = \begin{pmatrix} 1 + \delta & -i\gamma(1 - \beta) \\ i\gamma(1 + \beta) & 1 - \delta
\end{pmatrix}$ for $\mathcal{G}^{(2)}_{\beta,\gamma,\delta}$. -/
def genMat2Snd (β : ℝ) (γ δ : ℂ) : Mat 2 :=
  Matrix.of ![![1 + δ, -Complex.I * γ * ((1 - β : ℝ) : ℂ)],
    ![Complex.I * γ * ((1 + β : ℝ) : ℂ), 1 - δ]]

/-- Definitional formula for `genMat2Snd`. -/
theorem genMat2Snd_def (β : ℝ) (γ δ : ℂ) :
    genMat2Snd β γ δ =
      Matrix.of ![![1 + δ, -Complex.I * γ * ((1 - β : ℝ) : ℂ)],
        ![Complex.I * γ * ((1 + β : ℝ) : ℂ), 1 - δ]] := by rfl

/-- Entry `(0, 0)` of `genMat2Snd β γ δ`. -/
@[simp, grind =]
theorem genMat2Snd_apply_zero_zero (β : ℝ) (γ δ : ℂ) :
    genMat2Snd β γ δ 0 0 = 1 + δ := by rfl

/-- Entry `(0, 1)` of `genMat2Snd β γ δ`. -/
@[simp, grind =]
theorem genMat2Snd_apply_zero_one (β : ℝ) (γ δ : ℂ) :
    genMat2Snd β γ δ 0 1 = -Complex.I * γ * ((1 - β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 0)` of `genMat2Snd β γ δ`. -/
@[simp, grind =]
theorem genMat2Snd_apply_one_zero (β : ℝ) (γ δ : ℂ) :
    genMat2Snd β γ δ 1 0 = Complex.I * γ * ((1 + β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 1)` of `genMat2Snd β γ δ`. -/
@[simp, grind =]
theorem genMat2Snd_apply_one_one (β : ℝ) (γ δ : ℂ) :
    genMat2Snd β γ δ 1 1 = 1 - δ := by rfl

/-- `pauliLinearEquiv` maps `pauliVec2Fst β` to `genMat2Fst β`. -/
@[simp, grind =]
theorem pauliLinearEquiv_pauliVec2Fst (β : ℝ) :
    pauliLinearEquiv (pauliVec2Fst β) = genMat2Fst β := by
  rw [pauliLinearEquiv_apply, genMat2Fst_def]
  simp only [pauliVec2Fst_zero, pauliVec2Fst_one, pauliVec2Fst_two, pauliVec2Fst_three,
    zero_smul, one_smul, zero_add, add_zero, pauliMat_one_def, pauliMat_two_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp; linear_combination -(β : ℂ) * Complex.I_sq
  · simp; linear_combination (β : ℂ) * Complex.I_sq
  · simp

/-- `pauliLinearEquiv` maps `pauliVec2Snd β γ δ` to `genMat2Snd β γ δ`. -/
@[simp, grind =]
theorem pauliLinearEquiv_pauliVec2Snd (β : ℝ) (γ δ : ℂ) :
    pauliLinearEquiv (pauliVec2Snd β γ δ) = genMat2Snd β γ δ := by
  rw [pauliLinearEquiv_apply, genMat2Snd_def]
  simp only [pauliVec2Snd_zero, pauliVec2Snd_one, pauliVec2Snd_two, pauliVec2Snd_three,
    one_smul, pauliMat_zero_def, pauliMat_one_def, pauliMat_two_def, pauliMat_three_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit spanning generator form of `edgeSpace2 β γ δ`. -/
theorem edgeSpace2_eq_span (β : ℝ) (γ δ : ℂ) :
    edgeSpace2 β γ δ = Submodule.span ℂ {genMat2Fst β, genMat2Snd β γ δ} := by
  rw [edgeSpace2_def, edgeSpaceOfPauliSpace_def, pauliSpace2_def, Submodule.map_span,
    Set.image_pair]
  simp [pauliLinearEquiv_pauliVec2Fst, pauliLinearEquiv_pauliVec2Snd]

/-- Explicit $4 \times 4$ Kronecker quantum adjacency matrix $A^{(2)}_{\beta,\gamma,\delta}$
associated to the spanning matrices `genMat2Fst β` and `genMat2Snd β γ δ`. -/
def adjMat2Explicit (β : ℝ) (γ δ : ℂ) : Mat 4 :=
  let βp : ℂ := (1 + β : ℝ)
  let βm : ℂ := (1 - β : ℝ)
  let δp : ℂ := 1 + δ
  let δm : ℂ := 1 - δ
  let c₁ : ℝ := 1 + β ^ 2
  let c₂ : ℝ := 1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2)
  ((c₁⁻¹ : ℝ) : ℂ) • Matrix.of
      ![![0, 0, 0, βp ^ 2],
        ![0, 0, βm * βp, 0],
        ![0, βm * βp, 0, 0],
        ![βm ^ 2, 0, 0, 0]] +
    ((c₂⁻¹ : ℝ) : ℂ) • Matrix.of
      ![![(Complex.normSq δp : ℂ), Complex.I * star γ * βm * δp,
          -Complex.I * γ * βm * star δp, (Complex.normSq γ : ℂ) * βm ^ 2],
        ![-Complex.I * star γ * βp * δp, δp * star δm,
          -(Complex.normSq γ : ℂ) * βm * βp, -Complex.I * γ * βm * star δm],
        ![Complex.I * γ * βp * star δp, -(Complex.normSq γ : ℂ) * βm * βp,
          star δp * δm, Complex.I * star γ * βm * δm],
        ![(Complex.normSq γ : ℂ) * βp ^ 2, Complex.I * γ * βp * star δm,
          -Complex.I * star γ * βp * δm, (Complex.normSq δm : ℂ)]]

/-- Definitional formula for `adjMat2Explicit`. -/
theorem adjMat2Explicit_def (β : ℝ) (γ δ : ℂ) :
    adjMat2Explicit β γ δ =
      let βp : ℂ := (1 + β : ℝ)
      let βm : ℂ := (1 - β : ℝ)
      let δp : ℂ := 1 + δ
      let δm : ℂ := 1 - δ
      let c₁ : ℝ := 1 + β ^ 2
      let c₂ : ℝ := 1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2)
      ((c₁⁻¹ : ℝ) : ℂ) • Matrix.of
          ![![0, 0, 0, βp ^ 2],
            ![0, 0, βm * βp, 0],
            ![0, βm * βp, 0, 0],
            ![βm ^ 2, 0, 0, 0]] +
        ((c₂⁻¹ : ℝ) : ℂ) • Matrix.of
          ![![(Complex.normSq δp : ℂ), Complex.I * star γ * βm * δp,
              -Complex.I * γ * βm * star δp, (Complex.normSq γ : ℂ) * βm ^ 2],
            ![-Complex.I * star γ * βp * δp, δp * star δm,
              -(Complex.normSq γ : ℂ) * βm * βp, -Complex.I * γ * βm * star δm],
            ![Complex.I * γ * βp * star δp, -(Complex.normSq γ : ℂ) * βm * βp,
              star δp * δm, Complex.I * star γ * βm * δm],
            ![(Complex.normSq γ : ℂ) * βp ^ 2, Complex.I * γ * βp * star δm,
              -Complex.I * star γ * βp * δm, (Complex.normSq δm : ℂ)]] := by rfl

/-- Entrywise application formula for `adjMat2Explicit`. -/
@[simp, grind =]
theorem adjMat2Explicit_apply (β : ℝ) (γ δ : ℂ) (i j : Fin 4) :
    adjMat2Explicit β γ δ i j =
      (((1 + β ^ 2)⁻¹ : ℝ) : ℂ) *
        Matrix.of
          ![![(0 : ℂ), 0, 0, ((1 + β : ℝ) : ℂ) ^ 2],
            ![0, 0, ((1 - β : ℝ) : ℂ) * ((1 + β : ℝ) : ℂ), 0],
            ![0, ((1 - β : ℝ) : ℂ) * ((1 + β : ℝ) : ℂ), 0, 0],
            ![((1 - β : ℝ) : ℂ) ^ 2, 0, 0, 0]] i j +
      (((1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2))⁻¹ : ℝ) : ℂ) *
        Matrix.of
          ![![(Complex.normSq (1 + δ) : ℂ),
              Complex.I * star γ * ((1 - β : ℝ) : ℂ) * (1 + δ),
              -Complex.I * γ * ((1 - β : ℝ) : ℂ) * star (1 + δ),
              (Complex.normSq γ : ℂ) * ((1 - β : ℝ) : ℂ) ^ 2],
            ![-Complex.I * star γ * ((1 + β : ℝ) : ℂ) * (1 + δ),
              (1 + δ) * star (1 - δ),
              -(Complex.normSq γ : ℂ) * ((1 - β : ℝ) : ℂ) * ((1 + β : ℝ) : ℂ),
              -Complex.I * γ * ((1 - β : ℝ) : ℂ) * star (1 - δ)],
            ![Complex.I * γ * ((1 + β : ℝ) : ℂ) * star (1 + δ),
              -(Complex.normSq γ : ℂ) * ((1 - β : ℝ) : ℂ) * ((1 + β : ℝ) : ℂ),
              star (1 + δ) * (1 - δ),
              Complex.I * star γ * ((1 - β : ℝ) : ℂ) * (1 - δ)],
            ![(Complex.normSq γ : ℂ) * ((1 + β : ℝ) : ℂ) ^ 2,
              Complex.I * γ * ((1 + β : ℝ) : ℂ) * star (1 - δ),
              -Complex.I * star γ * ((1 + β : ℝ) : ℂ) * (1 - δ),
              (Complex.normSq (1 - δ) : ℂ)]] i j := by
  rw [adjMat2Explicit_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem kmsInvInner_tauM2_genMat2Fst_self (β : ℝ) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (genMat2Fst β) (genMat2Fst β) =
      ((1 + β ^ 2 : ℝ) : ℂ) := by
  rw [kmsInvInner_tauM2_apply, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
    genMat2Fst_apply_zero_zero, genMat2Fst_apply_zero_one, genMat2Fst_apply_one_zero,
    genMat2Fst_apply_one_one, Complex.star_def, map_zero, conj_ofReal]
  push_cast
  ring

private theorem kmsInvInner_tauM2_genMat2Snd_self (β : ℝ) (γ δ : ℂ) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (genMat2Snd β γ δ) (genMat2Snd β γ δ) =
      ((1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2) : ℝ) : ℂ) := by
  rw [kmsInvInner_tauM2_apply, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
    genMat2Snd_apply_zero_zero, genMat2Snd_apply_zero_one, genMat2Snd_apply_one_zero,
    genMat2Snd_apply_one_one]
  apply Complex.ext <;> simp [Complex.normSq_apply, sq] <;> ring

private theorem kmsInvInner_tauM2_genMat2Fst_genMat2Snd (β : ℝ) (γ δ : ℂ) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (genMat2Fst β) (genMat2Snd β γ δ) = 0 := by
  rw [kmsInvInner_tauM2_apply, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
    genMat2Fst_apply_zero_zero, genMat2Fst_apply_zero_one, genMat2Fst_apply_one_zero,
    genMat2Fst_apply_one_one, genMat2Snd_apply_zero_zero, genMat2Snd_apply_zero_one,
    genMat2Snd_apply_one_zero, genMat2Snd_apply_one_one, Complex.star_def, map_zero, conj_ofReal]
  push_cast
  ring

private theorem kmsInvInner_tauM2_genMat2Snd_genMat2Fst (β : ℝ) (γ δ : ℂ) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (genMat2Snd β γ δ) (genMat2Fst β) = 0 := by
  rw [← kmsInvInner_conj_symm tauM2 tauM2_isFaithfulPosFunctional,
    kmsInvInner_tauM2_genMat2Fst_genMat2Snd, star_zero]

private theorem rpow_densityMatrix_tauM2_conj (Y : Mat 2) :
    densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (-(1 / 4 : ℝ)) * Y *
      densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ (1 / 4 : ℝ) = Y := by
  rw [rpow_densityMatrix_tauM2, rpow_densityMatrix_tauM2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have h1c : (((2 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ)) = 1 := by
    exact_mod_cast h1
  rw [mul_comm, h1c, one_smul]

/-- The Kronecker quantum adjacency matrix of $\mathrm{span}_{\mathbb{C}}\{T_1, T_2\}$ on
$(M_2(\mathbb{C}), \tau)$ equals `adjMat2Explicit β γ δ`. -/
theorem adjKroneckerMatrix_span_genMat2 (β : ℝ) (γ δ : ℂ) :
    adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional
        (Submodule.span ℂ {genMat2Fst β, genMat2Snd β γ δ}) =
      adjMat2Explicit β γ δ := by
  let c₁ : ℝ := 1 + β ^ 2
  let c₂ : ℝ := 1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]
    have hδ0 : 0 ≤ Complex.normSq δ := Complex.normSq_nonneg δ
    have hγ0 : 0 ≤ Complex.normSq γ * (1 + β ^ 2) :=
      mul_nonneg (Complex.normSq_nonneg γ) (by positivity)
    linarith
  let s₁ : ℝ := (Real.sqrt c₁)⁻¹
  let s₂ : ℝ := (Real.sqrt c₂)⁻¹
  have hs₁_ne : (s₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hc₁).ne')
  have hs₂_ne : (s₂ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hc₂).ne')
  have hs₁_sq : s₁ * s₁ = c₁⁻¹ := by
    dsimp only [s₁]
    rw [← mul_inv, Real.mul_self_sqrt hc₁.le]
  have hs₂_sq : s₂ * s₂ = c₂⁻¹ := by
    dsimp only [s₂]
    rw [← mul_inv, Real.mul_self_sqrt hc₂.le]
  let S : Submodule ℂ (Mat 2) := Submodule.span ℂ {genMat2Fst β, genMat2Snd β γ δ}
  let X : Fin 2 → Mat 2 := ![(s₁ : ℂ) • genMat2Fst β, (s₂ : ℂ) • genMat2Snd β γ δ]
  have hX0 : X 0 = (s₁ : ℂ) • genMat2Fst β := rfl
  have hX1 : X 1 = (s₂ : ℂ) • genMat2Snd β γ δ := rfl
  have hONB : IsKMSInvONB tauM2 tauM2_isFaithfulPosFunctional S X := by
    rw [isKMSInvONB_def]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
    · fin_cases i
      · exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · fin_cases i <;> fin_cases j
      · change kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (X 0) (X 0) =
          if (0 : Fin 2) = 0 then 1 else 0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hX0, kmsInvInner_smul_left,
          kmsInvInner_smul_right, kmsInvInner_tauM2_genMat2Fst_self, Complex.star_def,
          conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs₁_sq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc₁.ne', Complex.ofReal_one]
      · change kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (X 0) (X 1) =
          if (0 : Fin 2) = 1 then 1 else 0
        rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hX0, hX1, kmsInvInner_smul_left,
          kmsInvInner_smul_right, kmsInvInner_tauM2_genMat2Fst_genMat2Snd, mul_zero, mul_zero]
      · change kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (X 1) (X 0) =
          if (1 : Fin 2) = 0 then 1 else 0
        rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hX1, hX0, kmsInvInner_smul_left,
          kmsInvInner_smul_right, kmsInvInner_tauM2_genMat2Snd_genMat2Fst, mul_zero, mul_zero]
      · change kmsInvInner tauM2 tauM2_isFaithfulPosFunctional (X 1) (X 1) =
          if (1 : Fin 2) = 1 then 1 else 0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hX1, kmsInvInner_smul_left,
          kmsInvInner_smul_right, kmsInvInner_tauM2_genMat2Snd_self, Complex.star_def,
          conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hs₂_sq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc₂.ne', Complex.ofReal_one]
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        · exact S.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      · rw [Submodule.span_le]
        rintro M (rfl | rfl)
        · have hmem : X 0 ∈ Submodule.span ℂ (Set.range X) := Submodule.subset_span ⟨0, rfl⟩
          have hsmul : (s₁ : ℂ)⁻¹ • X 0 = genMat2Fst β := by
            rw [hX0, inv_smul_smul₀ hs₁_ne]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hmem
        · have hmem : X 1 ∈ Submodule.span ℂ (Set.range X) := Submodule.subset_span ⟨1, rfl⟩
          have hsmul : (s₂ : ℂ)⁻¹ • X 1 = genMat2Snd β γ δ := by
            rw [hX1, inv_smul_smul₀ hs₂_ne]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hmem
  rw [adjKroneckerMatrix_eq_sum_map_star_of_isKMSInvONB hONB, Fin.sum_univ_two,
    rpow_densityMatrix_tauM2_conj, rpow_densityMatrix_tauM2_conj, hX0, hX1]
  ext idx₁ idx₂
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul, conj_ofReal]
  have hsq1 : (s₁ : ℂ) * (s₁ : ℂ) = ((c₁⁻¹ : ℝ) : ℂ) := by exact_mod_cast hs₁_sq
  have hsq2 : (s₂ : ℂ) * (s₂ : ℂ) = ((c₂⁻¹ : ℝ) : ℂ) := by exact_mod_cast hs₂_sq
  have hrew : ∀ a b u v : ℂ,
      (s₁ : ℂ) * a * ((s₁ : ℂ) * b) + (s₂ : ℂ) * u * ((s₂ : ℂ) * v) =
        ((c₁⁻¹ : ℝ) : ℂ) * (a * b) + ((c₂⁻¹ : ℝ) : ℂ) * (u * v) := fun a b u v ↦ by
    calc (s₁ : ℂ) * a * ((s₁ : ℂ) * b) + (s₂ : ℂ) * u * ((s₂ : ℂ) * v)
        = ((s₁ : ℂ) * (s₁ : ℂ)) * (a * b) + ((s₂ : ℂ) * (s₂ : ℂ)) * (u * v) := by ring
      _ = ((c₁⁻¹ : ℝ) : ℂ) * (a * b) + ((c₂⁻¹ : ℝ) : ℂ) * (u * v) := by rw [hsq1, hsq2]
  refine (hrew _ _ _ _).trans ?_
  rw [adjMat2Explicit_apply]
  dsimp only [c₁, c₂]
  generalize (1 + β ^ 2)⁻¹ = r₁
  generalize (1 + Complex.normSq δ + Complex.normSq γ * (1 + β ^ 2))⁻¹ = r₂
  have hf00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have hf01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := rfl
  have hf10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := rfl
  have hf11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := rfl
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    (apply Complex.ext <;>
      simp [hf00, hf01, hf10, hf11, Complex.normSq_apply, sq,
        -mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring)

/-- The $4 \times 4$ Kronecker quantum adjacency matrix of `edgeSpace2 β γ δ` equals
`adjMat2Explicit β γ δ`. -/
theorem adjKroneckerMatrix_edgeSpace2 (β : ℝ) (γ δ : ℂ) :
    adjKroneckerMatrix tauM2 tauM2_isFaithfulPosFunctional (edgeSpace2 β γ δ) =
      adjMat2Explicit β γ δ := by
  rw [edgeSpace2_eq_span, adjKroneckerMatrix_span_genMat2]

/-- `edgeSpace2 β γ δ` is KMS-undirected if and only if $\beta = 0$ and $\gamma, \delta \in
\mathbb{R}$. -/
theorem isKMSUndirected_edgeSpace2_iff (β : ℝ) (γ δ : ℂ) :
    IsKMSUndirectedEdgeSpace (edgeSpace2 β γ δ) ↔ β = 0 ∧ γ.im = 0 ∧ δ.im = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_pauliSpace_conj, pauliSpace_edgeSpace2]
  constructor
  · intro hconj
    have hfst_mem : pauliVec2Fst β ∈ pauliSpace2 β γ δ := by
      rw [pauliSpace2_def]
      exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨μ₁, ν₁, h1⟩ := (mem_pauliSpace2_iff β γ δ _).mp (hconj _ hfst_mem)
    have hν₁ : ν₁ = 0 := by
      simpa using congrArg (fun v : Euc4 ↦ v 0) h1
    have hμ₁ : μ₁ = 1 := by
      simpa [hν₁] using congrArg (fun v : Euc4 ↦ v 1) h1
    have hβ0 : β = 0 := by
      have h2 := congrArg (fun v : Euc4 ↦ (v 2).im) h1
      simp only [hμ₁, hν₁, one_smul, zero_smul, add_zero, pauliVec2Fst_two,
        Complex.star_def, map_mul, conj_I, conj_ofReal, neg_mul, mul_im, I_re, ofReal_im,
        mul_zero, I_im, ofReal_re, one_mul, add_zero, neg_im] at h2
      linarith
    subst hβ0
    have hsnd_mem : pauliVec2Snd 0 γ δ ∈ pauliSpace2 0 γ δ := by
      rw [pauliSpace2_def]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨μ₂, ν₂, h2⟩ := (mem_pauliSpace2_iff 0 γ δ _).mp (hconj _ hsnd_mem)
    have hν₂ : ν₂ = 1 := by
      simpa using congrArg (fun v : Euc4 ↦ v 0) h2
    have hμ₂ : μ₂ = 0 := by
      simpa [hν₂] using congrArg (fun v : Euc4 ↦ v 1) h2
    have hγ : conj γ = γ := by
      simpa [hμ₂, hν₂] using (congrArg (fun v : Euc4 ↦ v 2) h2).symm
    have hδ : conj δ = δ := by
      simpa [hμ₂, hν₂] using (congrArg (fun v : Euc4 ↦ v 3) h2).symm
    exact ⟨rfl, Complex.conj_eq_iff_im.mp hγ, Complex.conj_eq_iff_im.mp hδ⟩
  · rintro ⟨rfl, hγ_im, hδ_im⟩ v hv
    have hγ_conj : star γ = γ := Complex.conj_eq_iff_im.mpr hγ_im
    have hδ_conj : star δ = δ := Complex.conj_eq_iff_im.mpr hδ_im
    obtain ⟨c₁, c₂, rfl⟩ := (mem_pauliSpace2_iff 0 γ δ v).mp hv
    refine (mem_pauliSpace2_iff 0 γ δ _).mpr ⟨star c₁, star c₂, ?_⟩
    ext i
    fin_cases i <;> simp [hγ_conj, hδ_conj]

/-- `edgeSpace2 β γ δ` is GNS-undirected on $(M_2(\mathbb{C}), \tau)$ if and only if $\beta = 0$
and $\gamma, \delta \in \mathbb{R}$. -/
theorem isGNSUndirected_edgeSpace2_iff (β : ℝ) (γ δ : ℂ) :
    IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace2 β γ δ) ↔
      β = 0 ∧ γ.im = 0 ∧ δ.im = 0 := by
  rw [isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial
    tauM2 tauM2_isFaithfulPosFunctional tauM2_isTracial, isKMSUndirected_edgeSpace2_iff]

/-- Within `InIndexSet2`, the undirectedness condition $\beta = 0 \land \mathrm{Im}(\gamma) = 0
\land \mathrm{Im}(\delta) = 0$ is equivalent to $\beta = 0$, $\gamma \in [0, \infty)$, and
$\delta = 0$. -/
theorem inIndexSet2_undirected_iff {β : ℝ} {γ δ : ℂ} (hJ : InIndexSet2 β γ δ) :
    (β = 0 ∧ γ.im = 0 ∧ δ.im = 0) ↔ β = 0 ∧ IsNonnegRealComplex γ ∧ δ = 0 := by
  refine ⟨fun ⟨hβ0, hγ_im, hδ_im⟩ ↦ ?_,
    fun ⟨hβ0, hγ_nn, hδ0⟩ ↦ ⟨hβ0, ((isNonnegRealComplex_def γ).mp hγ_nn).1, by simp [hδ0]⟩⟩
  subst hβ0
  obtain ⟨-, h0, -, -⟩ := (inIndexSet2_def 0 γ δ).mp hJ
  obtain ⟨η, hη, hδ_eq, hη1, hηlt⟩ := h0 rfl
  have hγ_nn : IsNonnegRealComplex γ := by
    by_cases h1 : η = 1
    · exact (hη1 h1).isNonnegRealComplex
    · have hhalf := hηlt (lt_of_le_of_ne hη.2 h1)
      rcases (inArgHalfPlane_iff γ).mp hhalf with hpos | hnn
      · linarith
      · exact (isNonnegRealComplex_def γ).mpr hnn
  have hδ0 : δ = 0 := by
    have him : δ.im = η * γ.re := by
      rw [hδ_eq]
      simp [hγ_im]
    rw [hδ_im] at him
    rcases mul_eq_zero.mp him.symm with hη0 | hγ_re0
    · simp [hδ_eq, hη0]
    · have hγ0 : γ = 0 := Complex.ext hγ_re0 hγ_im
      simp [hδ_eq, hγ0]
  exact ⟨rfl, hγ_nn, hδ0⟩

/-- Specialization of KMS-undirectedness for `edgeSpace2 β γ δ` when $(\beta, \gamma, \delta)$
satisfies `InIndexSet2`. -/
theorem isKMSUndirected_edgeSpace2_iff_of_inIndexSet2 {β : ℝ} {γ δ : ℂ}
    (hJ : InIndexSet2 β γ δ) :
    IsKMSUndirectedEdgeSpace (edgeSpace2 β γ δ) ↔
      β = 0 ∧ IsNonnegRealComplex γ ∧ δ = 0 :=
  (isKMSUndirected_edgeSpace2_iff β γ δ).trans (inIndexSet2_undirected_iff hJ)

/-- Specialization of GNS-undirectedness for `edgeSpace2 β γ δ` on $(M_2(\mathbb{C}), \tau)$ when
$(\beta, \gamma, \delta)$ satisfies `InIndexSet2`. -/
theorem isGNSUndirected_edgeSpace2_iff_of_inIndexSet2 {β : ℝ} {γ δ : ℂ}
    (hJ : InIndexSet2 β γ δ) :
    IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace2 β γ δ) ↔
      β = 0 ∧ IsNonnegRealComplex γ ∧ δ = 0 :=
  (isGNSUndirected_edgeSpace2_iff β γ δ).trans (inIndexSet2_undirected_iff hJ)

private theorem inner_pauliVec2Fst_self_eq (β : ℝ) :
    ⟪pauliVec2Fst β, pauliVec2Fst β⟫_ℂ = (1 : ℂ) + (β : ℂ) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [pauliVec2Fst_zero, pauliVec2Fst_one, pauliVec2Fst_two, pauliVec2Fst_three,
    RCLike.inner_apply, map_zero, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination -((β : ℂ) ^ 2) * Complex.I_sq

/-- `edgeSpace2 β γ δ` is reflexive if and only if $\delta = 0$ and $\gamma = 0$. -/
theorem isReflexive_edgeSpace2_iff (β : ℝ) (γ δ : ℂ) :
    IsReflexiveEdgeSpace (edgeSpace2 β γ δ) ↔ δ = 0 ∧ γ = 0 := by
  rw [isReflexiveEdgeSpace_iff_pauliVec1A_mem, pauliSpace_edgeSpace2, mem_pauliSpace2_iff]
  constructor
  · rintro ⟨μ, ν, heq⟩
    have hν : ν = 1 := by
      simpa using congrArg (fun v : Euc4 ↦ v 0) heq
    rw [hν, one_smul] at heq
    have hinner : ⟪pauliVec2Fst β, μ • pauliVec2Fst β + pauliVec2Snd β γ δ⟫_ℂ =
        ⟪pauliVec2Fst β, pauliVec1A⟫_ℂ := congrArg (⟪pauliVec2Fst β, ·⟫_ℂ) heq
    rw [inner_add_right, inner_smul_right, inner_pauliVec2Fst_self_eq,
      inner_pauliVec2Fst_pauliVec2Snd, add_zero, ← inner_conj_symm, inner_pauliVec1A_apply,
      pauliVec2Fst_zero, map_zero] at hinner
    have hne : ((1 : ℂ) + (β : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < 1 + β ^ 2 by positivity).ne'
    have hμ : μ = 0 := (mul_eq_zero.mp hinner).resolve_right hne
    rw [hμ, zero_smul, zero_add] at heq
    have hγ : γ = 0 := by simpa using congrArg (fun v : Euc4 ↦ v 2) heq
    have hδ : δ = 0 := by simpa using congrArg (fun v : Euc4 ↦ v 3) heq
    exact ⟨hδ, hγ⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, 1, ?_⟩
    ext i
    fin_cases i <;> simp

end PropertiesAndAdjacency

/-! ### 3. Reflexive Two-Edge Tracial Quantum Graphs and Remark Erratum -/

section ReflexiveTwoEdges

/-- **Classification of reflexive tracial quantum graphs with two quantum edges**: every reflexive
quantum graph $S \subseteq M_2(\mathbb{C})$ on $(M_2(\mathbb{C}), \tau)$ with two quantum edges is
isomorphic to `edgeSpace2 β 0 0` for a unique $\beta \in [0, 1]$. -/
theorem classification_tracial_reflexive_two_edges
    (S : Submodule ℂ (Mat 2))
    (hedges : numQuantumEdges S = 2)
    (hrefl : IsReflexiveEdgeSpace S) :
    ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 β 0 0) := by
  have hnotloop : ¬ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S := fun hloop ↦ by
    have h10 : kmsInvInner tauM2 tauM2_isFaithfulPosFunctional 1 1 = 0 :=
      ((isLoopfreeEdgeSpace_iff tauM2 tauM2_isFaithfulPosFunctional).mp hloop) 1
        (isReflexiveEdgeSpace_iff.mp hrefl)
    exact (one_ne_zero : (1 : Mat 2) ≠ 0)
      ((kmsInvInner_self_eq_zero_iff tauM2 tauM2_isFaithfulPosFunctional).mp h10)
  obtain ⟨⟨β, γ, δ⟩, ⟨hJ, hiso⟩, huniq⟩ :=
    classification_tracial_nonloopfree_two_edges S hedges hnotloop
  have hrefl2 : IsReflexiveEdgeSpace (edgeSpace2 β γ δ) :=
    hiso.isReflexiveEdgeSpace_iff.mp hrefl
  obtain ⟨hδ0, hγ0⟩ := (isReflexive_edgeSpace2_iff β γ δ).mp hrefl2
  subst hδ0 hγ0
  refine ⟨β, ⟨((inIndexSet2_def β 0 0).mp hJ).1, hiso⟩, fun β' ⟨hβ', hiso'⟩ ↦ ?_⟩
  have hJ' : InIndexSet2 β' 0 0 := (inIndexSet2_zero_right β').mpr hβ'
  exact congrArg Prod.fst (huniq (β', 0, 0) ⟨hJ', hiso'⟩)

/-- `edgeSpace2 0 0 0` is the unique (up to isomorphism) reflexive KMS-undirected quantum graph on
$(M_2(\mathbb{C}), \tau)$ with two quantum edges. -/
theorem isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_kmsUndirected
    (S : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 0 0 0) ↔
      numQuantumEdges S = 2 ∧ IsReflexiveEdgeSpace S ∧ IsKMSUndirectedEdgeSpace S := by
  constructor
  · intro hiso
    refine ⟨hiso.numQuantumEdges_eq.trans (numQuantumEdges_edgeSpace2 0 0 0),
      hiso.isReflexiveEdgeSpace_iff.mpr ((isReflexive_edgeSpace2_iff 0 0 0).mpr ⟨rfl, rfl⟩),
      hiso.isKMSUndirectedEdgeSpace_iff.mpr
        ((isKMSUndirected_edgeSpace2_iff 0 0 0).mpr ⟨rfl, Complex.zero_im, Complex.zero_im⟩)⟩
  · rintro ⟨hedges, hrefl, hkms⟩
    obtain ⟨β, ⟨_, hiso⟩, -⟩ := classification_tracial_reflexive_two_edges S hedges hrefl
    have hkms2 : IsKMSUndirectedEdgeSpace (edgeSpace2 β 0 0) :=
      hiso.isKMSUndirectedEdgeSpace_iff.mp hkms
    have hβ0 : β = 0 := ((isKMSUndirected_edgeSpace2_iff β 0 0).mp hkms2).1
    rwa [hβ0] at hiso

/-- `edgeSpace2 0 0 0` is the unique (up to isomorphism) reflexive GNS-undirected quantum graph on
$(M_2(\mathbb{C}), \tau)$ with two quantum edges. -/
theorem isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_gnsUndirected
    (S : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 0 0 0) ↔
      numQuantumEdges S = 2 ∧ IsReflexiveEdgeSpace S ∧
        IsGNSUndirectedEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S := by
  rw [isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial
    tauM2 tauM2_isFaithfulPosFunctional tauM2_isTracial,
    isIsomorphicEdgeSpace_edgeSpace2_zero_iff_reflexive_kmsUndirected]

/-- Explicit $4 \times 4$ adjacency matrix formula for the reflexive subfamily
$(\beta, 0, 0)$: entries $(0, 3)$ and $(3, 0)$ equal $(1 \pm \beta)^2 / (1 + \beta^2)$ and entries
$(1, 2)$ and $(2, 1)$ equal $(1 - \beta^2) / (1 + \beta^2)$. -/
theorem adjMat2Explicit_zero_zero (β : ℝ) :
    adjMat2Explicit β 0 0 =
      Matrix.of
        ![![1, 0, 0, (((1 + β) ^ 2 / (1 + β ^ 2) : ℝ) : ℂ)],
          ![0, 1, (((1 - β ^ 2) / (1 + β ^ 2) : ℝ) : ℂ), 0],
          ![0, (((1 - β ^ 2) / (1 + β ^ 2) : ℝ) : ℂ), 1, 0],
          ![(((1 - β) ^ 2 / (1 + β ^ 2) : ℝ) : ℂ), 0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjMat2Explicit_apply, div_eq_mul_inv] <;> ring

/-- Concrete source-erratum witness at $\beta = 1/2$: `adjMat2Explicit (1 / 2) 0 0` differs from
the printed display matrix with entries $(1 \pm \beta)/(1 \mp \beta)$ and $1$. -/
theorem adjMat2Explicit_half_ne_remark :
    let β : ℝ := 1 / 2
    adjMat2Explicit β 0 0 ≠
      Matrix.of
        ![![1, 0, 0, (((1 + β) / (1 - β) : ℝ) : ℂ)],
          ![0, 1, 1, 0],
          ![0, 1, 1, 0],
          ![(((1 - β) / (1 + β) : ℝ) : ℂ), 0, 0, 1]] := by
  intro β heq
  have h12 := congrArg Complex.re (congrFun (congrFun heq 1) 2)
  rw [adjMat2Explicit_zero_zero] at h12
  norm_num [β] at h12

/-- At $\beta = 0$, `adjMat2Explicit 0 0 0` equals the symmetric $4 \times 4$ matrix with $1$s on
both diagonals. -/
theorem adjMat2Explicit_zero_zero_zero :
    adjMat2Explicit 0 0 0 =
      Matrix.of
        ![![1, 0, 0, 1],
          ![0, 1, 1, 0],
          ![0, 1, 1, 0],
          ![1, 0, 0, 1]] := by
  rw [adjMat2Explicit_zero_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

end ReflexiveTwoEdges

end Papers.arxiv_2507_15534
