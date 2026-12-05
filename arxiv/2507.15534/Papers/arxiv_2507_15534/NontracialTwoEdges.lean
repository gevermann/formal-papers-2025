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

public import Papers.arxiv_2507_15534.NontracialLoopfree
public import Papers.arxiv_2507_15534.NontracialOneEdge
public import Papers.arxiv_2507_15534.TracialOneEdge
public import Papers.arxiv_2507_15534.TracialTwoEdges

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Loopfree Nontracial Two-Edge Quantum Graphs and Complete Classification on $M_2$

Classification and structural properties of non-loopfree directed quantum graphs with two quantum
edges on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$), including both the generic non-degenerate
family $\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$ ($\sigma_3^{(q)} \notin S$) and the
two degenerate families ($\sigma_3^{(q)} \in S$) omitted in `arXiv:2507.15534v2` Section 8,
followed by the complete five-stratum ($0$ to $4$ quantum edges) classification of directed
quantum graphs on $(M_2(\mathbb{C}), \tau)$, $(M_2(\mathbb{C}), \psi_q)$, and arbitrary quantum
sets $(M_2(\mathbb{C}), \psi)$ under standard Lean axioms (`arXiv:2507.15534v2`, Sections 8–9).

## Main declarations
* `edgeSpaceQ2`, `isIsomorphicEdgeSpace_edgeSpaceQ2_iff`,
  `not_isLoopfree_edgeSpaceQ2`: canonical non-degenerate two-edge nontracial quantum graphs
  $\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$.
* `edgeSpaceQ2Diag`, `edgeSpaceQ2DiagOff`, `not_exists_iso_edgeSpaceQ2_for_edgeSpaceQ2Diag`:
  the two degenerate two-edge families ($\sigma_3^{(q)} \in S$) and a concrete counterexample
  showing $\mathcal{G}^{(q,2)}_{\mathrm{diag}} = \mathrm{span}\{I_2, \sigma_3^{(q)}\}$ is
  non-loopfree (reflexive and GNS-undirected) yet not isomorphic to any
  $\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$.
* `classification_nontracial_nonloopfree_two_edges_nondeg`,
  `classification_nontracial_nonloopfree_two_edges`: Theorem 8.2 in both its non-degenerate
  ($\sigma_3^{(q)} \notin S$) form and its unconditional trichotomy over all non-loopfree
  two-edge quantum graphs on $(M_2(\mathbb{C}), \psi_q)$.
* `genMatQ2Fst`, `genMatQ2Snd`, `edgeSpaceQ2_eq_span`, `not_isGNSUndirected_edgeSpaceQ2`,
  `isKMSUndirected_edgeSpaceQ2_iff`, `isReflexive_edgeSpaceQ2_iff`,
  `classification_nontracial_reflexive_two_edges`: Proposition 8.3 and reflexive two-edge
  classification on $(M_2(\mathbb{C}), \psi_q)$.
* `classification_tracial_three_edges`, `classification_nontracial_three_edges`,
  `complete_classification_tracial_M2`, `complete_classification_nontracial_M2`,
  `exists_quantumGraphIso_psiQ_of_isQuantumSet`, `nonvacuity_nontracial_two_edges_and_complete`:
  Section 9 complete classification across $0 \dots 4$ quantum edges, arbitrary quantum-set
  reduction via unitary equivalence, and intended-domain non-vacuity checks.

## Source correspondence
* `\label{ntg::thm:classification_of_nontracial_qgraphs_with_two_edges}`
  (`Chapter/8_nontracial_2edges.tex`, lines 180–197): `edgeSpaceQ2`, `edgeSpaceQ2Diag`,
  `edgeSpaceQ2DiagOff`, `not_exists_iso_edgeSpaceQ2_for_edgeSpaceQ2Diag`,
  `classification_nontracial_nonloopfree_two_edges_nondeg`,
  `classification_nontracial_nonloopfree_two_edges`.
* `\label{ntg::prop:qgraph_G_alpha,beta,gamma,delta_with_two_edges}`
  (`Chapter/8_nontracial_2edges.tex`, lines 203–314): `genMatQ2Fst`, `genMatQ2Snd`,
  `edgeSpaceQ2_eq_span`, `not_isGNSUndirected_edgeSpaceQ2`,
  `isKMSUndirected_edgeSpaceQ2_iff`, `isReflexive_edgeSpaceQ2_iff`.
* Section 9 & Tables 1–2 (`Chapter/9_complete_classification.tex`, lines 1–201):
  `classification_tracial_three_edges`, `classification_nontracial_three_edges`,
  `complete_classification_tracial_M2`, `complete_classification_nontracial_M2`,
  `exists_quantumGraphIso_psiQ_of_isQuantumSet`.
-/

public section
noncomputable section

open Matrix Complex
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

/-! ### 1. Canonical Non-Degenerate Two-Edge Nontracial Quantum Graphs -/

section NondegTwoEdges

/-- Canonical non-degenerate two-edge nontracial quantum edge space
$S^{(q,2)}_{\alpha,\beta,\gamma,\delta} \le M_2(\mathbb{C})$ reconstructed from
$V^{(q,2)}_{\alpha,\beta,\gamma,\delta}$. -/
def edgeSpaceQ2 {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 (qPauliSpace2 α β γ δ)

/-- Definitional formula for `edgeSpaceQ2`. -/
theorem edgeSpaceQ2_def {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    edgeSpaceQ2 hq0 α β γ δ = edgeSpaceOfQPauliSpace hq0 (qPauliSpace2 α β γ δ) := by rfl

/-- The $q$-adjusted Pauli space of `edgeSpaceQ2 hq0 α β γ δ` is `qPauliSpace2 α β γ δ`. -/
@[simp, grind =]
theorem qPauliSpace_edgeSpaceQ2 {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliSpace hq0 (edgeSpaceQ2 hq0 α β γ δ) = qPauliSpace2 α β γ δ := by
  rw [edgeSpaceQ2_def, qPauliSpace_edgeSpaceOfQPauliSpace]

/-- Membership characterization for `edgeSpaceQ2`. -/
@[simp, grind =]
theorem mem_edgeSpaceQ2_iff {q : ℝ} {hq0 : 0 < q} {α : ℂ} {β : ℝ} {γ δ : ℂ} {X : Mat 2} :
    X ∈ edgeSpaceQ2 hq0 α β γ δ ↔ (qPauliLinearEquiv hq0).symm X ∈ qPauliSpace2 α β γ δ := by
  rw [edgeSpaceQ2_def, mem_edgeSpaceOfQPauliSpace_iff]

/-- `edgeSpaceQ2 hq0 α β γ δ` has $2$ quantum edges. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpaceQ2 {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    numQuantumEdges (edgeSpaceQ2 hq0 α β γ δ) = 2 := by
  rw [edgeSpaceQ2_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace2]

/-- `edgeSpaceQ2 hq0 α β γ δ` is never loopfree on $(M_2(\mathbb{C}), \psi_q)$. -/
theorem not_isLoopfree_edgeSpaceQ2 {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ2 hq0 α β γ δ) := by
  rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0, qPauliSpace_edgeSpaceQ2]
  push Not
  exact exists_mem_qPauliSpace2_inner_qPauliVec1A_ne_zero α β γ δ

/-- Parameter uniqueness within the non-degenerate two-edge nontracial family: for
$(\alpha, \beta, \gamma, \delta), (\alpha', \beta', \gamma', \delta') \in J^{(q,2)}$ and
$q \in (0, 1)$, `edgeSpaceQ2 hq0 α β γ δ` and `edgeSpaceQ2 hq0 α' β' γ' δ'` are isomorphic on
$(M_2(\mathbb{C}), \psi_q)$ if and only if all four parameters coincide. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ2_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α α' : ℂ} {β β' : ℝ} {γ γ' δ δ' : ℂ}
    (h : InIndexSetQ2 α β γ δ) (h' : InIndexSetQ2 α' β' γ' δ') :
    IsIsomorphicEdgeSpace (psiQ q)
        (edgeSpaceQ2 hq0 α β γ δ) (edgeSpaceQ2 hq0 α' β' γ' δ') ↔
      α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ' := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2,
    qPauliSpace_edgeSpaceQ2]
  exact qPauliSpace2_orbit_eq_iff h h'

end NondegTwoEdges

/-! ### 2. Degenerate Two-Edge Nontracial Families ($\sigma_3^{(q)} \in S$) & Erratum Witness -/

section DegenerateTwoEdges

private lemma densityQ_conj_apply {q : ℝ} (hq0 : 0 < q) (X : Mat 2) :
    densityMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0) * X *
      (densityMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq0))⁻¹ =
      Matrix.of
        ![![X 0 0, ((q⁻¹ ^ 2 : ℝ) : ℂ) * X 0 1], ![((q ^ 2 : ℝ) : ℂ) * X 1 0, X 1 1]] := by
  rw [densityMatrix_psiQ hq0, densityQ_inv hq0, densityQ_def]
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 :=
    by exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.of_apply]; push_cast; field_simp [hq', h1q]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; push_cast; field_simp [hq', h1q]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; push_cast; field_simp [hq', h1q]
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.mk_one,
      Matrix.cons_val_one, Matrix.of_apply]; push_cast; field_simp [h1q]

/-- Diagonal two-edge nontracial quantum edge space
$S^{(q,2)}_{\mathrm{diag}} = \mathrm{span}\{I_2, \sigma_3^{(q)}\} \le M_2(\mathbb{C})$
reconstructed from `qPauliSpace2Diag`. -/
def edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 qPauliSpace2Diag

/-- Definitional formula for `edgeSpaceQ2Diag`. -/
theorem edgeSpaceQ2Diag_def {q : ℝ} (hq0 : 0 < q) :
    edgeSpaceQ2Diag hq0 = edgeSpaceOfQPauliSpace hq0 qPauliSpace2Diag := by rfl

/-- The $q$-adjusted Pauli space of `edgeSpaceQ2Diag hq0` is `qPauliSpace2Diag`. -/
@[simp, grind =]
theorem qPauliSpace_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    qPauliSpace hq0 (edgeSpaceQ2Diag hq0) = qPauliSpace2Diag := by
  rw [edgeSpaceQ2Diag_def, qPauliSpace_edgeSpaceOfQPauliSpace]

/-- Membership characterization for `edgeSpaceQ2Diag`. -/
@[simp, grind =]
theorem mem_edgeSpaceQ2Diag_iff {q : ℝ} {hq0 : 0 < q} {X : Mat 2} :
    X ∈ edgeSpaceQ2Diag hq0 ↔ (qPauliLinearEquiv hq0).symm X ∈ qPauliSpace2Diag := by
  rw [edgeSpaceQ2Diag_def, mem_edgeSpaceOfQPauliSpace_iff]

/-- `edgeSpaceQ2Diag hq0` has $2$ quantum edges. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    numQuantumEdges (edgeSpaceQ2Diag hq0) = 2 := by
  rw [edgeSpaceQ2Diag_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace2Diag]

private lemma qPauliLinearEquiv_e4 {q : ℝ} (hq0 : 0 < q) :
    qPauliLinearEquiv hq0 (WithLp.toLp 2 ![0, 0, 0, 1]) = sigma3Q q := by
  rw [qPauliLinearEquiv_apply]; simp

/-- Explicit spanning generator form $S^{(q,2)}_{\mathrm{diag}} = \mathrm{span}\{I_2,
\sigma_3^{(q)}\}$. -/
theorem edgeSpaceQ2Diag_eq_span {q : ℝ} (hq0 : 0 < q) :
    edgeSpaceQ2Diag hq0 = Submodule.span ℂ {(1 : Mat 2), sigma3Q q} := by
  rw [edgeSpaceQ2Diag_def, edgeSpaceOfQPauliSpace_def, qPauliSpace2Diag_def, Submodule.map_span,
    Set.image_pair]
  simp [qPauliLinearEquiv_e4]

/-- `edgeSpaceQ2Diag hq0` is reflexive. -/
theorem isReflexive_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    IsReflexiveEdgeSpace (edgeSpaceQ2Diag hq0) := by
  rw [isReflexiveEdgeSpace_iff_qPauliVec1A_mem hq0, qPauliSpace_edgeSpaceQ2Diag]
  exact (mem_qPauliSpace2Diag_iff qPauliVec1A).mpr ⟨by simp, by simp⟩

/-- `edgeSpaceQ2Diag hq0` is not loopfree on $(M_2(\mathbb{C}), \psi_q)$. -/
theorem not_isLoopfree_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ2Diag hq0) := by
  rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0, qPauliSpace_edgeSpaceQ2Diag]
  push Not
  exact exists_mem_qPauliSpace2Diag_inner_qPauliVec1A_ne_zero

/-- `edgeSpaceQ2Diag hq0` is KMS-undirected. -/
theorem isKMSUndirected_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    IsKMSUndirectedEdgeSpace (edgeSpaceQ2Diag hq0) := by
  rw [isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj hq0, qPauliSpace_edgeSpaceQ2Diag]
  intro v hv
  obtain ⟨h1, h2⟩ := (mem_qPauliSpace2Diag_iff v).mp hv
  exact (mem_qPauliSpace2Diag_iff _).mpr ⟨by simp [h1], by simp [h2]⟩

/-- `edgeSpaceQ2Diag hq0` is GNS-undirected on $(M_2(\mathbb{C}), \psi_q)$. -/
theorem isGNSUndirected_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) :
    IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ2Diag hq0) := by
  rw [isGNSUndirectedEdgeSpace_iff]
  refine ⟨isKMSUndirected_edgeSpaceQ2Diag hq0, fun X hX ↦ ?_⟩
  rw [edgeSpaceQ2Diag_eq_span hq0, Submodule.mem_span_pair] at hX ⊢
  obtain ⟨c₁, c₂, rfl⟩ := hX
  refine ⟨c₁, c₂, ?_⟩
  rw [densityQ_conj_apply hq0]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A quantum edge space on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) is isomorphic to
`edgeSpaceQ2Diag hq0` if and only if it equals `edgeSpaceQ2Diag hq0`. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ2Diag_right_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2Diag hq0) ↔ S = edgeSpaceQ2Diag hq0 := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2Diag]
  refine ⟨fun ⟨R, hR⟩ ↦ qPauliSpace_injective hq0 ?_, fun h ↦ ⟨1, by rw [h]; simp⟩⟩
  have hinv : qPauliSpace2Diag.map (blockDiag1SO21 R⁻¹).toLinearMap = qPauliSpace hq0 S := by
    rw [← hR, ← Submodule.map_comp]
    have hid : (blockDiag1SO21 R⁻¹).toLinearMap.comp (blockDiag1SO21 R).toLinearMap =
        LinearMap.id := LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, ← blockDiag1SO21_symm]
      exact (blockDiag1SO21 R).symm_apply_apply u
    rw [hid, Submodule.map_id]
  rw [map_blockDiag1SO21_qPauliSpace2Diag] at hinv
  rw [qPauliSpace_edgeSpaceQ2Diag, hinv]

/-- Concrete source-erratum counterexample to literal Theorem 8.2 and Table 2:
`edgeSpaceQ2Diag hq0` ($\mathrm{span}\{I_2, \sigma_3^{(q)}\}$) is a non-loopfree (reflexive,
GNS-undirected) quantum graph on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) with $2$ quantum
edges that is not isomorphic to `edgeSpaceQ2 hq0 α β γ δ` for any parameters
$\alpha, \beta, \gamma, \delta$. -/
theorem not_exists_iso_edgeSpaceQ2_for_edgeSpaceQ2Diag {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    numQuantumEdges (edgeSpaceQ2Diag hq0) = 2 ∧
      ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (edgeSpaceQ2Diag hq0) ∧
      ¬ ∃ (α : ℂ) (β : ℝ) (γ δ : ℂ),
        IsIsomorphicEdgeSpace (psiQ q) (edgeSpaceQ2Diag hq0) (edgeSpaceQ2 hq0 α β γ δ) := by
  refine ⟨numQuantumEdges_edgeSpaceQ2Diag hq0, not_isLoopfree_edgeSpaceQ2Diag hq0, ?_⟩
  rintro ⟨α, β, γ, δ, hiso⟩
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2Diag,
    qPauliSpace_edgeSpaceQ2] at hiso
  obtain ⟨R, hR⟩ := hiso
  exact not_exists_qPauliSpace2_for_qPauliSpace2Diag.2.2 ⟨α, β, γ, δ, R, hR⟩

/-- Second spanning matrix
$\begin{pmatrix} 1 & \kappa(1 + \beta) \\ \kappa(1 - \beta) & 1 \end{pmatrix}$ of the degenerate
off-diagonal two-edge family `edgeSpaceQ2DiagOff hq0 κ β`. -/
def genMatQ2DiagOff (κ : ℂ) (β : ℝ) : Mat 2 :=
  Matrix.of ![![1, κ * ((1 + β : ℝ) : ℂ)], ![κ * ((1 - β : ℝ) : ℂ), 1]]

/-- Definitional formula for `genMatQ2DiagOff`. -/
theorem genMatQ2DiagOff_def (κ : ℂ) (β : ℝ) :
    genMatQ2DiagOff κ β =
      Matrix.of ![![1, κ * ((1 + β : ℝ) : ℂ)], ![κ * ((1 - β : ℝ) : ℂ), 1]] := by rfl

/-- Entry `(0, 0)` of `genMatQ2DiagOff κ β`. -/
@[simp, grind =] theorem genMatQ2DiagOff_apply_zero_zero (κ : ℂ) (β : ℝ) :
    genMatQ2DiagOff κ β 0 0 = 1 := by rfl

/-- Entry `(0, 1)` of `genMatQ2DiagOff κ β`. -/
@[simp, grind =] theorem genMatQ2DiagOff_apply_zero_one (κ : ℂ) (β : ℝ) :
    genMatQ2DiagOff κ β 0 1 = κ * ((1 + β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 0)` of `genMatQ2DiagOff κ β`. -/
@[simp, grind =] theorem genMatQ2DiagOff_apply_one_zero (κ : ℂ) (β : ℝ) :
    genMatQ2DiagOff κ β 1 0 = κ * ((1 - β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 1)` of `genMatQ2DiagOff κ β`. -/
@[simp, grind =] theorem genMatQ2DiagOff_apply_one_one (κ : ℂ) (β : ℝ) :
    genMatQ2DiagOff κ β 1 1 = 1 := by rfl

/-- `qPauliLinearEquiv hq0` maps `qPauliVec2DiagOff κ β` to `genMatQ2DiagOff κ β`. -/
@[simp, grind =]
theorem qPauliLinearEquiv_qPauliVec2DiagOff {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    qPauliLinearEquiv hq0 (qPauliVec2DiagOff κ β) = genMatQ2DiagOff κ β := by
  rw [qPauliLinearEquiv_apply, genMatQ2DiagOff_def]
  simp only [qPauliVec2DiagOff_zero, qPauliVec2DiagOff_one, qPauliVec2DiagOff_two,
    qPauliVec2DiagOff_three, one_smul, zero_smul, add_zero, pauliMat_zero_def, pauliMat_one_def,
    pauliMat_two_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp; linear_combination -(β : ℂ) * κ * Complex.I_sq
  · simp; linear_combination (β : ℂ) * κ * Complex.I_sq
  · simp

/-- Degenerate off-diagonal two-edge nontracial quantum edge space
$S^{(q,2)}_{\mathrm{diagOff}}(\kappa, \beta) =
\mathrm{span}\{\sigma_3^{(q)}, \mathrm{genMatQ2DiagOff}\;\kappa\;\beta\} \le M_2(\mathbb{C})$. -/
def edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) : Submodule ℂ (Mat 2) :=
  edgeSpaceOfQPauliSpace hq0 (qPauliSpace2DiagOff κ β)

/-- Definitional formula for `edgeSpaceQ2DiagOff`. -/
theorem edgeSpaceQ2DiagOff_def {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    edgeSpaceQ2DiagOff hq0 κ β = edgeSpaceOfQPauliSpace hq0 (qPauliSpace2DiagOff κ β) := by rfl

/-- The $q$-adjusted Pauli space of `edgeSpaceQ2DiagOff hq0 κ β` is `qPauliSpace2DiagOff κ β`. -/
@[simp, grind =]
theorem qPauliSpace_edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    qPauliSpace hq0 (edgeSpaceQ2DiagOff hq0 κ β) = qPauliSpace2DiagOff κ β := by
  rw [edgeSpaceQ2DiagOff_def, qPauliSpace_edgeSpaceOfQPauliSpace]

/-- Membership characterization for `edgeSpaceQ2DiagOff`. -/
@[simp, grind =]
theorem mem_edgeSpaceQ2DiagOff_iff {q : ℝ} {hq0 : 0 < q} {κ : ℂ} {β : ℝ} {X : Mat 2} :
    X ∈ edgeSpaceQ2DiagOff hq0 κ β ↔
      (qPauliLinearEquiv hq0).symm X ∈ qPauliSpace2DiagOff κ β := by
  rw [edgeSpaceQ2DiagOff_def, mem_edgeSpaceOfQPauliSpace_iff]

/-- `edgeSpaceQ2DiagOff hq0 κ β` has $2$ quantum edges. -/
@[simp, grind =]
theorem numQuantumEdges_edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    numQuantumEdges (edgeSpaceQ2DiagOff hq0 κ β) = 2 := by
  rw [edgeSpaceQ2DiagOff_def, numQuantumEdges_edgeSpaceOfQPauliSpace, finrank_qPauliSpace2DiagOff]

/-- Explicit spanning generator form of `edgeSpaceQ2DiagOff hq0 κ β`. -/
theorem edgeSpaceQ2DiagOff_eq_span {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    edgeSpaceQ2DiagOff hq0 κ β = Submodule.span ℂ {sigma3Q q, genMatQ2DiagOff κ β} := by
  rw [edgeSpaceQ2DiagOff_def, edgeSpaceOfQPauliSpace_def, qPauliSpace2DiagOff_def,
    Submodule.map_span, Set.image_pair]
  simp [qPauliLinearEquiv_e4, qPauliLinearEquiv_qPauliVec2DiagOff]

/-- `edgeSpaceQ2DiagOff hq0 κ β` is never loopfree on $(M_2(\mathbb{C}), \psi_q)$. -/
theorem not_isLoopfree_edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) (κ : ℂ) (β : ℝ) :
    ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ2DiagOff hq0 κ β) := by
  rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0, qPauliSpace_edgeSpaceQ2DiagOff]
  push Not
  exact exists_mem_qPauliSpace2DiagOff_inner_qPauliVec1A_ne_zero κ β

/-- For $\kappa \neq 0$, `edgeSpaceQ2DiagOff hq0 κ β` is not reflexive. -/
theorem not_isReflexive_edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) {κ : ℂ} (hκ : κ ≠ 0) (β : ℝ) :
    ¬ IsReflexiveEdgeSpace (edgeSpaceQ2DiagOff hq0 κ β) := by
  rw [isReflexiveEdgeSpace_iff_qPauliVec1A_mem hq0, qPauliSpace_edgeSpaceQ2DiagOff,
    mem_qPauliSpace2DiagOff_iff]
  rintro ⟨h1, -⟩
  exact hκ (by simpa using h1.symm)

/-- For $\kappa \neq 0$, `edgeSpaceQ2DiagOff hq0 κ β` is KMS-undirected if and only if
$\beta = 0$ and $\kappa \in \mathbb{R}$. -/
theorem isKMSUndirected_edgeSpaceQ2DiagOff_iff {q : ℝ} (hq0 : 0 < q) {κ : ℂ} (hκ : κ ≠ 0)
    (β : ℝ) :
    IsKMSUndirectedEdgeSpace (edgeSpaceQ2DiagOff hq0 κ β) ↔ β = 0 ∧ κ.im = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj hq0, qPauliSpace_edgeSpaceQ2DiagOff]
  refine ⟨fun hconj ↦ ?_, fun ⟨hβ0, hκ_im⟩ v hv ↦ ?_⟩
  · have hmem : qPauliVec2DiagOff κ β ∈ qPauliSpace2DiagOff κ β :=
      (mem_qPauliSpace2DiagOff_iff κ β _).mpr ⟨by simp, by simp⟩
    obtain ⟨h1, h2⟩ := (mem_qPauliSpace2DiagOff_iff κ β _).mp (hconj _ hmem)
    simp only [qPauliVec2DiagOff_zero, qPauliVec2DiagOff_one, qPauliVec2DiagOff_two,
      star_one, mul_one, star_mul'] at h1 h2
    have hκ_im : κ.im = 0 := Complex.conj_eq_iff_im.mp h1
    rw [h1] at h2
    have hβ0 : β = 0 := by
      have hsum : (2 : ℂ) * Complex.I * (β : ℂ) * κ = 0 := by
        simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal] at h2
        linear_combination -h2
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hβc : (β : ℂ) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hκ)).resolve_left h2i
      exact Complex.ofReal_eq_zero.mp hβc
    exact ⟨hβ0, hκ_im⟩
  · subst hβ0
    have hκ_star : star κ = κ := Complex.conj_eq_iff_im.mpr hκ_im
    obtain ⟨hv1, hv2⟩ := (mem_qPauliSpace2DiagOff_iff κ 0 v).mp hv
    refine (mem_qPauliSpace2DiagOff_iff κ 0 _).mpr ⟨?_, ?_⟩
    · simp [hv1, hκ_star]
    · simp [hv2]

/-- For $q \in (0, 1)$ and $\kappa \neq 0$, `edgeSpaceQ2DiagOff hq0 κ β` is never
GNS-undirected on $(M_2(\mathbb{C}), \psi_q)$. -/
theorem not_isGNSUndirected_edgeSpaceQ2DiagOff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {κ : ℂ} (hκ : κ ≠ 0) (β : ℝ) :
    ¬ IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ2DiagOff hq0 κ β) := by
  intro hgns
  obtain ⟨hkms, hconj⟩ :=
    (isGNSUndirectedEdgeSpace_iff (psiQ q) (psiQ_isFaithfulPosFunctional hq0)).mp hgns
  obtain ⟨rfl, -⟩ := (isKMSUndirected_edgeSpaceQ2DiagOff_iff hq0 hκ β).mp hkms
  have hmem : genMatQ2DiagOff κ 0 ∈ edgeSpaceQ2DiagOff hq0 κ 0 := by
    rw [edgeSpaceQ2DiagOff_eq_span hq0]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hρ_mem := hconj (genMatQ2DiagOff κ 0) hmem
  rw [densityQ_conj_apply hq0, edgeSpaceQ2DiagOff_eq_span hq0, Submodule.mem_span_pair] at hρ_mem
  obtain ⟨c₁, c₂, hc⟩ := hρ_mem
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h01 := congrFun (congrFun hc 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sigma3Q_apply_zero_zero,
    sigma3Q_apply_one_one, genMatQ2DiagOff_apply_zero_zero, genMatQ2DiagOff_apply_zero_one,
    genMatQ2DiagOff_apply_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, Complex.ofReal_one, mul_one] at h00 h11 h01
  have hc1 : c₁ = 0 := by
    have hsub : c₁ * (((q⁻¹ ^ 2 : ℝ) : ℂ) + 1) = 0 := by linear_combination h00 - h11
    have hpos : (((q⁻¹ ^ 2 : ℝ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < q⁻¹ ^ 2 + 1).ne'
    exact (mul_eq_zero.mp hsub).resolve_right hpos
  have hc2 : c₂ = 1 := by linear_combination h11 + hc1
  rw [hc1, hc2, zero_mul, one_mul, zero_add] at h01
  have hq_inv : ((q⁻¹ ^ 2 : ℝ) : ℂ) = 1 := by
    have hdiff : (((q⁻¹ ^ 2 : ℝ) : ℂ) - 1) * κ = 0 := by linear_combination -h01
    have h0 := (mul_eq_zero.mp hdiff).resolve_right hκ
    linear_combination h0
  have hqR : q⁻¹ ^ 2 = 1 := by exact_mod_cast hq_inv
  have hmul : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp [hq0.ne']
  rw [hqR, mul_one] at hmul
  nlinarith

/-- Parameter uniqueness within the degenerate off-diagonal two-edge family: for
$(\kappa, \beta), (\kappa', \beta') \in \mathrm{InIndexSetQ2DiagOff}$ and $q \in (0, 1)$,
`edgeSpaceQ2DiagOff hq0 κ β` and `edgeSpaceQ2DiagOff hq0 κ' β'` are isomorphic on
$(M_2(\mathbb{C}), \psi_q)$ if and only if $(\kappa, \beta) = (\kappa', \beta')$. -/
theorem isIsomorphicEdgeSpace_edgeSpaceQ2DiagOff_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {κ κ' : ℂ} {β β' : ℝ}
    (h : InIndexSetQ2DiagOff κ β) (h' : InIndexSetQ2DiagOff κ' β') :
    IsIsomorphicEdgeSpace (psiQ q)
        (edgeSpaceQ2DiagOff hq0 κ β) (edgeSpaceQ2DiagOff hq0 κ' β') ↔
      κ = κ' ∧ β = β' := by
  rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2DiagOff,
    qPauliSpace_edgeSpaceQ2DiagOff]
  exact qPauliSpace2DiagOff_orbit_eq_iff h h'

end DegenerateTwoEdges

/-! ### 3. Theorem 8.2: Classification of Non-Loopfree Two-Edge Nontracial Quantum Graphs -/

section ClassificationTwoEdges

/-- $\sigma_3^{(q)} \in S$ if and only if $e_4 = (0, 0, 0, 1)^t \in V^{(q)}(S)$. -/
theorem sigma3Q_mem_iff_e4_mem_qPauliSpace {q : ℝ} (hq0 : 0 < q) (S : Submodule ℂ (Mat 2)) :
    sigma3Q q ∈ S ↔ (WithLp.toLp 2 ![0, 0, 0, 1] : Euc4) ∈ qPauliSpace hq0 S := by
  rw [mem_qPauliSpace_iff, qPauliLinearEquiv_e4 hq0]

/-- **Theorem 8.2 (non-degenerate case $\sigma_3^{(q)} \notin S$)**: for $q \in (0, 1)$, every
non-loopfree quantum graph $S \le M_2(\mathbb{C})$ on $(M_2(\mathbb{C}), \psi_q)$ with two
quantum edges and $\sigma_3^{(q)} \notin S$ is isomorphic to
`edgeSpaceQ2 hq0 α β γ δ` for a unique parameter tuple $(\alpha, \beta, \gamma, \delta) \in
J^{(q,2)}$. -/
theorem classification_nontracial_nonloopfree_two_edges_nondeg
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2))
    (hedges : numQuantumEdges S = 2)
    (hnotloop : ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S)
    (hnondeg : sigma3Q q ∉ S) :
    ∃! p : ℂ × ℝ × ℂ × ℂ,
      InIndexSetQ2 p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hdim : Module.finrank ℂ (qPauliSpace hq0 S) = 2 := by rw [finrank_qPauliSpace, hedges]
  have hnotperp : ∃ w ∈ qPauliSpace hq0 S, ⟪qPauliVec1A, w⟫_ℂ ≠ 0 := by
    rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0] at hnotloop
    push Not at hnotloop
    exact hnotloop
  have he4 : (WithLp.toLp 2 ![0, 0, 0, 1] : Euc4) ∉ qPauliSpace hq0 S := by
    rwa [← sigma3Q_mem_iff_e4_mem_qPauliSpace hq0 S]
  have hequiv : ∀ p : ℂ × ℝ × ℂ × ℂ,
      IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2) ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          (qPauliSpace hq0 S).map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun p ↦ by
    rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2]
  simp_rw [hequiv]
  exact classification_of_planes_C4_so2_nondeg hdim hnotperp he4

/-- **Complete classification of non-loopfree two-edge nontracial quantum graphs on
$(M_2(\mathbb{C}), \psi_q)$** ($q \in (0, 1)$): every non-loopfree quantum edge space
$S \le M_2(\mathbb{C})$ with `numQuantumEdges S = 2` satisfies exclusively one of:
1. $S = \mathrm{edgeSpaceQ2Diag}\;hq0$ ($\mathrm{span}\{I_2, \sigma_3^{(q)}\}$);
2. $S$ is isomorphic to `edgeSpaceQ2DiagOff hq0 κ β` for a unique
   $(\kappa, \beta) \in \mathrm{InIndexSetQ2DiagOff}$; or
3. $S$ is isomorphic to `edgeSpaceQ2 hq0 α β γ δ` for a unique
   $(\alpha, \beta, \gamma, \delta) \in J^{(q,2)}$. -/
theorem classification_nontracial_nonloopfree_two_edges
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2))
    (hedges : numQuantumEdges S = 2)
    (hnotloop : ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S) :
    (S = edgeSpaceQ2Diag hq0 ∧
      (¬ ∃ p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2)) ∧
      (¬ ∃ p : ℂ × ℝ × ℂ × ℂ,
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2))) ∨
    ((∃! p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2)) ∧
      S ≠ edgeSpaceQ2Diag hq0 ∧
      (¬ ∃ p : ℂ × ℝ × ℂ × ℂ,
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2))) ∨
    ((∃! p : ℂ × ℝ × ℂ × ℂ, InIndexSetQ2 p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
      S ≠ edgeSpaceQ2Diag hq0 ∧
      (¬ ∃ p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2))) := by
  have hdim : Module.finrank ℂ (qPauliSpace hq0 S) = 2 := by rw [finrank_qPauliSpace, hedges]
  have hnotperp : ∃ w ∈ qPauliSpace hq0 S, ⟪qPauliVec1A, w⟫_ℂ ≠ 0 := by
    rw [isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace hq0] at hnotloop
    push Not at hnotloop
    exact hnotloop
  have hdiag_eq : S = edgeSpaceQ2Diag hq0 ↔ qPauliSpace hq0 S = qPauliSpace2Diag := by
    refine ⟨fun h ↦ by rw [h, qPauliSpace_edgeSpaceQ2Diag],
      fun h ↦ qPauliSpace_injective hq0 (h.trans (qPauliSpace_edgeSpaceQ2Diag hq0).symm)⟩
  have hoff_iso : ∀ p : ℂ × ℝ,
      IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2) ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          (qPauliSpace hq0 S).map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2DiagOff p.1 p.2 := fun p ↦ by
    rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2DiagOff]
  have hq2_iso : ∀ p : ℂ × ℝ × ℂ × ℂ,
      IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2) ↔
        ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          (qPauliSpace hq0 S).map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun p ↦ by
    rw [isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace hq0 hq1, qPauliSpace_edgeSpaceQ2]
  have hnot_off :
      (¬ ∃ p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2)) ↔
      (¬ ∃ (p : ℂ × ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        InIndexSetQ2DiagOff p.1 p.2 ∧
          (qPauliSpace hq0 S).map (blockDiag1SO21 R).toLinearMap =
            qPauliSpace2DiagOff p.1 p.2) := by
    simp_rw [hoff_iso, exists_and_left]
  simp_rw [ne_eq, hdiag_eq, hnot_off, hoff_iso, hq2_iso, ← ne_eq]
  exact classification_of_planes_C4_so2_complete hdim hnotperp

end ClassificationTwoEdges

/-! ### 4. Proposition 8.3: Generators & Properties of $\mathcal{G}^{(q,2)}$ -/

section PropertiesQ2

/-- First $2 \times 2$ spanning matrix
$T_1 = \begin{pmatrix} q^{-2}\delta & 1 + \beta \\ 1 - \beta & -\delta \end{pmatrix}$ of
$\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$. -/
def genMatQ2Fst (q : ℝ) (β : ℝ) (δ : ℂ) : Mat 2 :=
  Matrix.of ![![((q⁻¹ ^ 2 : ℝ) : ℂ) * δ, ((1 + β : ℝ) : ℂ)], ![((1 - β : ℝ) : ℂ), -δ]]

/-- Definitional formula for `genMatQ2Fst`. -/
theorem genMatQ2Fst_def (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ =
      Matrix.of ![![((q⁻¹ ^ 2 : ℝ) : ℂ) * δ, ((1 + β : ℝ) : ℂ)],
        ![((1 - β : ℝ) : ℂ), -δ]] := by rfl

/-- Entry `(0, 0)` of `genMatQ2Fst q β δ`. -/
@[simp, grind =] theorem genMatQ2Fst_apply_zero_zero (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ 0 0 = ((q⁻¹ ^ 2 : ℝ) : ℂ) * δ := by rfl

/-- Entry `(0, 1)` of `genMatQ2Fst q β δ`. -/
@[simp, grind =] theorem genMatQ2Fst_apply_zero_one (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ 0 1 = ((1 + β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 0)` of `genMatQ2Fst q β δ`. -/
@[simp, grind =] theorem genMatQ2Fst_apply_one_zero (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ 1 0 = ((1 - β : ℝ) : ℂ) := by rfl

/-- Entry `(1, 1)` of `genMatQ2Fst q β δ`. -/
@[simp, grind =] theorem genMatQ2Fst_apply_one_one (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ 1 1 = -δ := by rfl

/-- Second $2 \times 2$ spanning matrix
$T_2 = \begin{pmatrix} 1 + q^{-2}\gamma & i\alpha(\beta - 1) - \gamma\overline{\delta} \\
i\alpha(\beta + 1) - \gamma\overline{\delta} & 1 - \gamma \end{pmatrix}$ of
$\mathcal{G}^{(q,2)}_{\alpha,\beta,\gamma,\delta}$. -/
def genMatQ2Snd (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) : Mat 2 :=
  Matrix.of
    ![![1 + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ, Complex.I * α * ((β - 1 : ℝ) : ℂ) - γ * star δ],
      ![Complex.I * α * ((β + 1 : ℝ) : ℂ) - γ * star δ, 1 - γ]]

/-- Definitional formula for `genMatQ2Snd`. -/
theorem genMatQ2Snd_def (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    genMatQ2Snd q α β γ δ =
      Matrix.of
        ![![1 + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ, Complex.I * α * ((β - 1 : ℝ) : ℂ) - γ * star δ],
          ![Complex.I * α * ((β + 1 : ℝ) : ℂ) - γ * star δ, 1 - γ]] := by rfl

/-- Entry `(0, 0)` of `genMatQ2Snd q α β γ δ`. -/
@[simp, grind =] theorem genMatQ2Snd_apply_zero_zero (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    genMatQ2Snd q α β γ δ 0 0 = 1 + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ := by rfl

/-- Entry `(0, 1)` of `genMatQ2Snd q α β γ δ`. -/
@[simp, grind =] theorem genMatQ2Snd_apply_zero_one (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    genMatQ2Snd q α β γ δ 0 1 = Complex.I * α * ((β - 1 : ℝ) : ℂ) - γ * star δ := by rfl

/-- Entry `(1, 0)` of `genMatQ2Snd q α β γ δ`. -/
@[simp, grind =] theorem genMatQ2Snd_apply_one_zero (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    genMatQ2Snd q α β γ δ 1 0 = Complex.I * α * ((β + 1 : ℝ) : ℂ) - γ * star δ := by rfl

/-- Entry `(1, 1)` of `genMatQ2Snd q α β γ δ`. -/
@[simp, grind =] theorem genMatQ2Snd_apply_one_one (q : ℝ) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    genMatQ2Snd q α β γ δ 1 1 = 1 - γ := by rfl

/-- `qPauliLinearEquiv hq0` maps `qPauliVec2Fst β δ` to `genMatQ2Fst q β δ`. -/
@[simp, grind =]
theorem qPauliLinearEquiv_qPauliVec2Fst {q : ℝ} (hq0 : 0 < q) (β : ℝ) (δ : ℂ) :
    qPauliLinearEquiv hq0 (qPauliVec2Fst β δ) = genMatQ2Fst q β δ := by
  rw [qPauliLinearEquiv_apply, genMatQ2Fst_def]
  simp only [qPauliVec2Fst_zero, qPauliVec2Fst_one, qPauliVec2Fst_two, qPauliVec2Fst_three,
    zero_smul, one_smul, zero_add, pauliMat_one_def, pauliMat_two_def, sigma3Q_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp; ring
  · simp; linear_combination -(β : ℂ) * Complex.I_sq
  · simp; linear_combination (β : ℂ) * Complex.I_sq
  · simp

/-- `qPauliLinearEquiv hq0` maps `qPauliVec2Snd α β γ δ` to `genMatQ2Snd q α β γ δ`. -/
@[simp, grind =]
theorem qPauliLinearEquiv_qPauliVec2Snd {q : ℝ} (hq0 : 0 < q)
    (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    qPauliLinearEquiv hq0 (qPauliVec2Snd α β γ δ) = genMatQ2Snd q α β γ δ := by
  rw [qPauliLinearEquiv_apply, genMatQ2Snd_def]
  simp only [qPauliVec2Snd_zero, qPauliVec2Snd_one, qPauliVec2Snd_two, qPauliVec2Snd_three,
    one_smul, pauliMat_zero_def, pauliMat_one_def, pauliMat_two_def, sigma3Q_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring

/-- Explicit $2 \times 2$ spanning generator formula for `edgeSpaceQ2 hq0 α β γ δ`
(Proposition 8.3). -/
theorem edgeSpaceQ2_eq_span {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    edgeSpaceQ2 hq0 α β γ δ =
      Submodule.span ℂ {genMatQ2Fst q β δ, genMatQ2Snd q α β γ δ} := by
  rw [edgeSpaceQ2_def, edgeSpaceOfQPauliSpace_def, qPauliSpace2_def, Submodule.map_span,
    Set.image_pair]
  simp [qPauliLinearEquiv_qPauliVec2Fst, qPauliLinearEquiv_qPauliVec2Snd]

/-- `edgeSpaceQ2 hq0 α β γ δ` is KMS-undirected if and only if $\beta = 0$ and
$\alpha, \gamma, \delta \in \mathbb{R}$ (Proposition 8.3). -/
theorem isKMSUndirected_edgeSpaceQ2_iff {q : ℝ} (hq0 : 0 < q)
    (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    IsKMSUndirectedEdgeSpace (edgeSpaceQ2 hq0 α β γ δ) ↔
      β = 0 ∧ α.im = 0 ∧ γ.im = 0 ∧ δ.im = 0 := by
  rw [isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj hq0, qPauliSpace_edgeSpaceQ2]
  constructor
  · intro hconj
    have hfst : qPauliVec2Fst β δ ∈ qPauliSpace2 α β γ δ := by
      rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨μ₁, ν₁, h1⟩ := (mem_qPauliSpace2_iff α β γ δ _).mp (hconj _ hfst)
    have hν₁ : ν₁ = 0 := by simpa using congrArg (fun u : Euc4 ↦ u 0) h1
    have hμ₁ : μ₁ = 1 := by simpa [hν₁] using congrArg (fun u : Euc4 ↦ u 1) h1
    have hβ0 : β = 0 := by
      have h2 := congrArg (fun u : Euc4 ↦ (u 2).im) h1
      simp only [hμ₁, hν₁, one_smul, zero_smul, add_zero, qPauliVec2Fst_two,
        Complex.star_def, map_mul, conj_I, conj_ofReal, neg_mul, mul_im,
        I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, add_zero, neg_im] at h2
      linarith
    subst hβ0
    have hδ_star : star δ = δ := by
      simpa [hμ₁, hν₁] using (congrArg (fun u : Euc4 ↦ u 3) h1).symm
    have hδ_im : δ.im = 0 := Complex.conj_eq_iff_im.mp hδ_star
    have hsnd : qPauliVec2Snd α 0 γ δ ∈ qPauliSpace2 α 0 γ δ := by
      rw [qPauliSpace2_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨μ₂, ν₂, h2⟩ := (mem_qPauliSpace2_iff α 0 γ δ _).mp (hconj _ hsnd)
    have hν₂ : ν₂ = 1 := by simpa using congrArg (fun u : Euc4 ↦ u 0) h2
    have hα_star : star α = α := by
      simpa [hν₂] using (congrArg (fun u : Euc4 ↦ u 2) h2).symm
    have hα_im : α.im = 0 := Complex.conj_eq_iff_im.mp hα_star
    have hc1 := congrArg (fun u : Euc4 ↦ u 1) h2
    have hc3 := congrArg (fun u : Euc4 ↦ u 3) h2
    simp only [hν₂, one_smul, PiLp.add_apply, PiLp.smul_apply, qPauliVec2Fst_one,
      qPauliVec2Snd_one, qPauliVec2Fst_three, qPauliVec2Snd_three, smul_eq_mul, mul_one,
      Complex.ofReal_zero, mul_zero, zero_sub] at hc1 hc3
    simp only [hδ_star, star_neg, star_mul'] at hc1
    have hμ₂_eq : μ₂ = (γ - star γ) * δ := by linear_combination hc1
    have hγ_diff : star γ - γ = μ₂ * δ := by linear_combination -hc3
    have hμ₂_zero : μ₂ = 0 := by
      have hfac : μ₂ * (1 + δ ^ 2) = 0 := by
        calc μ₂ * (1 + δ ^ 2) = μ₂ + (μ₂ * δ) * δ := by ring
          _ = μ₂ + (star γ - γ) * δ := by rw [← hγ_diff]
          _ = 0 := by linear_combination hμ₂_eq
      have hδ_eq : δ = (δ.re : ℂ) := by apply Complex.ext <;> simp [hδ_im]
      have h1d : (1 : ℂ) + δ ^ 2 ≠ 0 := by
        rw [hδ_eq]
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + δ.re ^ 2).ne'
      exact (mul_eq_zero.mp hfac).resolve_right h1d
    have hγ_star : star γ = γ := by linear_combination hγ_diff + δ * hμ₂_zero
    exact ⟨rfl, hα_im, Complex.conj_eq_iff_im.mp hγ_star, hδ_im⟩
  · rintro ⟨rfl, hα_im, hγ_im, hδ_im⟩ u hu
    have hα : star α = α := Complex.conj_eq_iff_im.mpr hα_im
    have hγ : star γ = γ := Complex.conj_eq_iff_im.mpr hγ_im
    have hδ : star δ = δ := Complex.conj_eq_iff_im.mpr hδ_im
    obtain ⟨c₁, c₂, rfl⟩ := (mem_qPauliSpace2_iff α 0 γ δ u).mp hu
    refine (mem_qPauliSpace2_iff α 0 γ δ _).mpr ⟨star c₁, star c₂, ?_⟩
    ext i; fin_cases i <;> simp [hα, hγ, hδ]

/-- For $q \in (0, 1)$, `edgeSpaceQ2 hq0 α β γ δ` is never GNS-undirected on
$(M_2(\mathbb{C}), \psi_q)$ (Proposition 8.3). -/
theorem not_isGNSUndirected_edgeSpaceQ2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    ¬ IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
      (edgeSpaceQ2 hq0 α β γ δ) := by
  intro hgns
  obtain ⟨hkms, hconj⟩ :=
    (isGNSUndirectedEdgeSpace_iff (psiQ q) (psiQ_isFaithfulPosFunctional hq0)).mp hgns
  obtain ⟨rfl, -, -, -⟩ := (isKMSUndirected_edgeSpaceQ2_iff hq0 α β γ δ).mp hkms
  have hmem : genMatQ2Fst q 0 δ ∈ edgeSpaceQ2 hq0 α 0 γ δ := by
    rw [edgeSpaceQ2_eq_span hq0]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hρ_mem := hconj (genMatQ2Fst q 0 δ) hmem
  rw [densityQ_conj_apply hq0, edgeSpaceQ2_eq_span hq0, Submodule.mem_span_pair] at hρ_mem
  obtain ⟨μ, ν, hc⟩ := hρ_mem
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, genMatQ2Fst_apply_zero_zero,
    genMatQ2Fst_apply_zero_one, genMatQ2Fst_apply_one_zero, genMatQ2Fst_apply_one_one,
    genMatQ2Snd_apply_zero_zero, genMatQ2Snd_apply_zero_one, genMatQ2Snd_apply_one_zero,
    genMatQ2Snd_apply_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_one, add_zero, sub_zero, mul_one, zero_sub, zero_add] at h00 h11 h01 h10
  have hν : ν = 0 := by
    have hcomb : ν * (1 + ((q⁻¹ ^ 2 : ℝ) : ℂ)) = 0 := by
      calc ν * (1 + ((q⁻¹ ^ 2 : ℝ) : ℂ))
          = (μ * (((q⁻¹ ^ 2 : ℝ) : ℂ) * δ) + ν * (1 + ((q⁻¹ ^ 2 : ℝ) : ℂ) * γ)) +
              ((q⁻¹ ^ 2 : ℝ) : ℂ) * (μ * (-δ) + ν * (1 - γ)) -
              ((q⁻¹ ^ 2 : ℝ) : ℂ) * δ - ((q⁻¹ ^ 2 : ℝ) : ℂ) * (-δ) := by ring
        _ = 0 := by rw [h00, h11]; ring
    have hpos : (1 : ℂ) + ((q⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + q⁻¹ ^ 2).ne'
    exact (mul_eq_zero.mp hcomb).resolve_right hpos
  rw [hν, zero_mul, add_zero] at h01 h10
  have hq_eq : ((q⁻¹ ^ 2 : ℝ) : ℂ) = ((q ^ 2 : ℝ) : ℂ) := h01.symm.trans h10
  have hqR : q⁻¹ ^ 2 = q ^ 2 := by exact_mod_cast hq_eq
  have hmul : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp [hq0.ne']
  rw [hqR] at hmul
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq4 : q ^ 2 * q ^ 2 < 1 * 1 := mul_lt_mul'' hq2 hq2 (sq_nonneg q) (sq_nonneg q)
  linarith

/-- `edgeSpaceQ2 hq0 α β γ δ` is reflexive if and only if $\alpha = 0$ and $\gamma = 0$
(Proposition 8.3). -/
theorem isReflexive_edgeSpaceQ2_iff {q : ℝ} (hq0 : 0 < q) (α : ℂ) (β : ℝ) (γ δ : ℂ) :
    IsReflexiveEdgeSpace (edgeSpaceQ2 hq0 α β γ δ) ↔ α = 0 ∧ γ = 0 := by
  rw [isReflexiveEdgeSpace_iff_qPauliVec1A_mem hq0, qPauliSpace_edgeSpaceQ2,
    mem_qPauliSpace2_iff]
  constructor
  · rintro ⟨μ, ν, heq⟩
    have hν : ν = 1 := by simpa using congrArg (fun u : Euc4 ↦ u 0) heq
    rw [hν, one_smul] at heq
    have hinner : ⟪qPauliVec2Fst β δ, μ • qPauliVec2Fst β δ + qPauliVec2Snd α β γ δ⟫_ℂ =
        ⟪qPauliVec2Fst β δ, qPauliVec1A⟫_ℂ := congrArg (⟪qPauliVec2Fst β δ, ·⟫_ℂ) heq
    rw [inner_add_right, inner_smul_right, inner_qPauliVec2Fst_qPauliVec2Snd, add_zero,
      ← inner_conj_symm (qPauliVec2Fst β δ) qPauliVec1A, inner_qPauliVec1A_right,
      qPauliVec2Fst_zero, map_zero, mul_eq_zero, inner_self_eq_zero] at hinner
    have hμ : μ = 0 := hinner.resolve_right (qPauliVec2Fst_ne_zero β δ)
    rw [hμ, zero_smul, zero_add] at heq
    exact ⟨by simpa using congrArg (fun u : Euc4 ↦ u 2) heq,
      by simpa using congrArg (fun u : Euc4 ↦ u 3) heq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, 1, ?_⟩
    ext i; fin_cases i <;> simp

/-- **Classification of reflexive two-edge nontracial quantum graphs on
$(M_2(\mathbb{C}), \psi_q)$** ($q \in (0, 1)$): every reflexive quantum graph
$S \le M_2(\mathbb{C})$ with two quantum edges is either `edgeSpaceQ2Diag hq0` (the unique
reflexive GNS-undirected two-edge quantum graph) or isomorphic to `edgeSpaceQ2 hq0 0 β 0 δ` for a
unique pair $(\beta, \delta)$ with `InIndexSetQ2 0 β 0 δ`. -/
theorem classification_nontracial_reflexive_two_edges
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2))
    (hedges : numQuantumEdges S = 2)
    (hrefl : IsReflexiveEdgeSpace S) :
    S = edgeSpaceQ2Diag hq0 ∨
      (S ≠ edgeSpaceQ2Diag hq0 ∧
        ∃! p : ℝ × ℂ, InIndexSetQ2 0 p.1 0 p.2 ∧
          IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 0 p.1 0 p.2)) := by
  have hnotloop : ¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S := by
    intro hloop
    have h10 := (isLoopfreeEdgeSpace_iff (psiQ q) (psiQ_isFaithfulPosFunctional hq0)).mp hloop
      1 (isReflexiveEdgeSpace_iff.mp hrefl)
    exact (one_ne_zero : (1 : Mat 2) ≠ 0)
      ((kmsInvInner_self_eq_zero_iff (psiQ q) (psiQ_isFaithfulPosFunctional hq0)).mp h10)
  rcases classification_nontracial_nonloopfree_two_edges hq0 hq1 S hedges hnotloop with
    ⟨hdiag, -, -⟩ | ⟨⟨⟨κ, β⟩, ⟨hJoff, hiso⟩, -⟩, -, -⟩ |
    ⟨⟨⟨α, β, γ, δ⟩, ⟨hJ, hiso⟩, huniq⟩, hne, -⟩
  · exact Or.inl hdiag
  · exact absurd (hiso.isReflexiveEdgeSpace_iff.mp hrefl)
      (not_isReflexive_edgeSpaceQ2DiagOff hq0 ((inIndexSetQ2DiagOff_def κ β).mp hJoff).1 β)
  · obtain ⟨hα0, hγ0⟩ := (isReflexive_edgeSpaceQ2_iff hq0 α β γ δ).mp
      (hiso.isReflexiveEdgeSpace_iff.mp hrefl)
    subst hα0 hγ0
    refine Or.inr ⟨hne, (β, δ), ⟨hJ, hiso⟩, fun ⟨β', δ'⟩ ⟨hJ', hiso'⟩ ↦ ?_⟩
    have heq := huniq (0, β', 0, δ') ⟨hJ', hiso'⟩
    exact Prod.ext (congrArg (fun x ↦ x.2.1) heq) (congrArg (fun x ↦ x.2.2.2) heq)

end PropertiesQ2

/-! ### 5. Section 9: Complete Classification of Directed Quantum Graphs on $M_2$ -/

section CompleteClassification

/-- Every quantum edge space $S \le M_2(\mathbb{C})$ has at most $4$ quantum edges. -/
theorem numQuantumEdges_le_four (S : Submodule ℂ (Mat 2)) : numQuantumEdges S ≤ 4 := by
  rw [numQuantumEdges_def]
  have h := Submodule.finrank_le S
  rwa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h

/-- **Classification of tracial three-edge quantum graphs on $(M_2(\mathbb{C}), \tau)$**: every
quantum graph $S \le M_2(\mathbb{C})$ with three quantum edges is isomorphic either to
`(edgeSpace1A)⊥` or to `(edgeSpace1B α β)⊥` for a unique parameter pair
$(\alpha, \beta) \in J^{(1B)}$. -/
theorem classification_tracial_three_edges
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 3) :
    (IsIsomorphicEdgeSpace tauM2 S
        (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A) ↔
      ¬ ∃ α β, InIndexSet1B α β ∧
        IsIsomorphicEdgeSpace tauM2 S
          (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β))) ∧
    (IsIsomorphicEdgeSpace tauM2 S
        (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A) ∨
      ∃! p : ℂ × ℝ, InIndexSet1B p.1 p.2 ∧
        IsIsomorphicEdgeSpace tauM2 S
          (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B p.1 p.2))) := by
  let hτ := tauM2_isFaithfulPosFunctional
  let S' := complementEdgeSpace tauM2 hτ S
  have hS'1 : numQuantumEdges S' = 1 := by
    dsimp only [S']; rw [numQuantumEdges_complementEdgeSpace, hS]
  have hiso_iff : ∀ U : Submodule ℂ (Mat 2),
      IsIsomorphicEdgeSpace tauM2 S (complementEdgeSpace tauM2 hτ U) ↔
        IsIsomorphicEdgeSpace tauM2 S' U := fun U ↦ by
    rw [← complementEdgeSpace_complementEdgeSpace tauM2 hτ S]
    exact isIsomorphicEdgeSpace_complementEdgeSpace_iff tauM2 hτ S' U
  simp_rw [hiso_iff]
  exact classification_tracial_one_edge S' hS'1

/-- **Classification of nontracial three-edge quantum graphs on $(M_2(\mathbb{C}), \psi_q)$**
($q \in (0, 1)$): every quantum graph $S \le M_2(\mathbb{C})$ with three quantum edges satisfies
exclusively one of:
1. $S = (\mathrm{trivialEdgeSpace}\;2)^\perp$;
2. $S$ is isomorphic to `(edgeSpaceQ1B hq0 α)⊥` for a unique $\alpha \in \mathbb{C}$; or
3. $S$ is isomorphic to `(edgeSpaceQ1C hq0 α β γ)⊥` for a unique
   $(\alpha, \beta, \gamma) \in J^{(q,1C)}$. -/
theorem classification_nontracial_three_edges
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S : Submodule ℂ (Mat 2)) (hS : numQuantumEdges S = 3) :
    (S = complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (trivialEdgeSpace 2) ∧
      (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
        (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (edgeSpaceQ1B hq0 α))) ∧
      (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
        (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)))) ∨
    ((∃! α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
        (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (edgeSpaceQ1B hq0 α))) ∧
      S ≠ complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (trivialEdgeSpace 2) ∧
      (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
        (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)))) ∨
    ((∃! p : ℂ × ℝ × ℂ, InIndexSetQ1C p.1 p.2.1 p.2.2 ∧
        IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∧
      S ≠ complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) (trivialEdgeSpace 2) ∧
      (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
        (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (edgeSpaceQ1B hq0 α)))) := by
  let hψ := psiQ_isFaithfulPosFunctional hq0
  let S' := complementEdgeSpace (psiQ q) hψ S
  have hS'1 : numQuantumEdges S' = 1 := by
    dsimp only [S']; rw [numQuantumEdges_complementEdgeSpace, hS]
  have hS_inv := complementEdgeSpace_complementEdgeSpace (psiQ q) hψ S
  have heq_triv : S = complementEdgeSpace (psiQ q) hψ (trivialEdgeSpace 2) ↔
      S' = trivialEdgeSpace 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ hS_inv.symm.trans (congrArg (complementEdgeSpace (psiQ q) hψ) h)⟩
    simpa [S', complementEdgeSpace_complementEdgeSpace] using
      congrArg (complementEdgeSpace (psiQ q) hψ) h
  have hiso_iff : ∀ U : Submodule ℂ (Mat 2),
      IsIsomorphicEdgeSpace (psiQ q) S (complementEdgeSpace (psiQ q) hψ U) ↔
        IsIsomorphicEdgeSpace (psiQ q) S' U := fun U ↦ by
    rw [← hS_inv]
    exact isIsomorphicEdgeSpace_complementEdgeSpace_iff (psiQ q) hψ S' U
  simp_rw [ne_eq, heq_triv, hiso_iff]
  exact classification_nontracial_one_edge hq0 hq1 hS'1

/-- **Complete classification of directed quantum graphs on $(M_2(\mathbb{C}), \tau)$**
(Section 9, Table 1): every quantum edge space $S \le M_2(\mathbb{C})$ has
`numQuantumEdges S ≤ 4` and is classified up to quantum graph isomorphism in each edge-count
stratum $k \in \{0, 1, 2, 3, 4\}$. -/
theorem complete_classification_tracial_M2 (S : Submodule ℂ (Mat 2)) :
    numQuantumEdges S ≤ 4 ∧
    (numQuantumEdges S = 0 → S = emptyEdgeSpace 2) ∧
    (numQuantumEdges S = 1 →
      (IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ↔
        ¬ ∃ α β, InIndexSet1B α β ∧ IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B α β)) ∧
      (IsIsomorphicEdgeSpace tauM2 S edgeSpace1A ∨
        ∃! p : ℂ × ℝ, InIndexSet1B p.1 p.2 ∧
          IsIsomorphicEdgeSpace tauM2 S (edgeSpace1B p.1 p.2))) ∧
    (numQuantumEdges S = 2 →
      (IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S →
        ∃! β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 ∧
          IsIsomorphicEdgeSpace tauM2 S
            (loopfreeComplementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional
              (edgeSpace1B 0 β))) ∧
      (¬ IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S →
        ∃! p : ℝ × ℂ × ℂ, InIndexSet2 p.1 p.2.1 p.2.2 ∧
          IsIsomorphicEdgeSpace tauM2 S (edgeSpace2 p.1 p.2.1 p.2.2))) ∧
    (numQuantumEdges S = 3 →
      (IsIsomorphicEdgeSpace tauM2 S
          (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A) ↔
        ¬ ∃ α β, InIndexSet1B α β ∧
          IsIsomorphicEdgeSpace tauM2 S
            (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B α β))) ∧
      (IsIsomorphicEdgeSpace tauM2 S
          (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional edgeSpace1A) ∨
        ∃! p : ℂ × ℝ, InIndexSet1B p.1 p.2 ∧
          IsIsomorphicEdgeSpace tauM2 S
            (complementEdgeSpace tauM2 tauM2_isFaithfulPosFunctional (edgeSpace1B p.1 p.2)))) ∧
    (numQuantumEdges S = 4 → S = completeEdgeSpace 2) :=
  ⟨numQuantumEdges_le_four S,
    numQuantumEdges_eq_zero_iff.mp,
    classification_tracial_one_edge S,
    fun h2 ↦ ⟨fun hL ↦ classification_loopfree_tracial_two_edges hL h2,
      fun hnotL ↦ classification_tracial_nonloopfree_two_edges S h2 hnotL⟩,
    classification_tracial_three_edges S,
    fun h4 ↦ numQuantumEdges_eq_mul_self_iff.mp h4⟩

/-- **Complete classification of directed quantum graphs on $(M_2(\mathbb{C}), \psi_q)$**
($q \in (0, 1)$, Section 9, repaired Table 2): every quantum edge space $S \le M_2(\mathbb{C})$ has
`numQuantumEdges S ≤ 4` and is classified up to quantum graph isomorphism in each edge-count
stratum $k \in \{0, 1, 2, 3, 4\}$. -/
theorem complete_classification_nontracial_M2
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (S : Submodule ℂ (Mat 2)) :
    numQuantumEdges S ≤ 4 ∧
    (numQuantumEdges S = 0 → S = emptyEdgeSpace 2) ∧
    (numQuantumEdges S = 1 →
      (S = trivialEdgeSpace 2 ∧
        (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α)) ∧
        (¬ ∃ p : ℂ × ℝ × ℂ,
          IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∨
      ((∃! α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α)) ∧
        S ≠ trivialEdgeSpace 2 ∧
        (¬ ∃ p : ℂ × ℝ × ℂ,
          IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∨
      ((∃! p : ℂ × ℝ × ℂ, InIndexSetQ1C p.1 p.2.1 p.2.2 ∧
          IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)) ∧
        S ≠ trivialEdgeSpace 2 ∧
        (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ1B hq0 α)))) ∧
    (numQuantumEdges S = 2 →
      (IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S →
        (S = loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (edgeSpaceQ1B hq0 0) ∧
          ¬ ∃ p : ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
              (loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
                (edgeSpaceQ1C hq0 0 p.1 p.2))) ∨
        (S ≠ loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (edgeSpaceQ1B hq0 0) ∧
          ∃! p : ℝ × ℂ, InIndexSetQ1C 0 p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S
              (loopfreeComplementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
                (edgeSpaceQ1C hq0 0 p.1 p.2)))) ∧
      (¬ IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S →
        (S = edgeSpaceQ2Diag hq0 ∧
          (¬ ∃ p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2)) ∧
          (¬ ∃ p : ℂ × ℝ × ℂ × ℂ,
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2))) ∨
        ((∃! p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2)) ∧
          S ≠ edgeSpaceQ2Diag hq0 ∧
          (¬ ∃ p : ℂ × ℝ × ℂ × ℂ,
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2))) ∨
        ((∃! p : ℂ × ℝ × ℂ × ℂ, InIndexSetQ2 p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2 hq0 p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
          S ≠ edgeSpaceQ2Diag hq0 ∧
          (¬ ∃ p : ℂ × ℝ, InIndexSetQ2DiagOff p.1 p.2 ∧
            IsIsomorphicEdgeSpace (psiQ q) S (edgeSpaceQ2DiagOff hq0 p.1 p.2))))) ∧
    (numQuantumEdges S = 3 →
      (S = complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (trivialEdgeSpace 2) ∧
        (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1B hq0 α))) ∧
        (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)))) ∨
      ((∃! α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1B hq0 α))) ∧
        S ≠ complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (trivialEdgeSpace 2) ∧
        (¬ ∃ p : ℂ × ℝ × ℂ, IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2)))) ∨
      ((∃! p : ℂ × ℝ × ℂ, InIndexSetQ1C p.1 p.2.1 p.2.2 ∧
          IsIsomorphicEdgeSpace (psiQ q) S
            (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
              (edgeSpaceQ1C hq0 p.1 p.2.1 p.2.2))) ∧
        S ≠ complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
          (trivialEdgeSpace 2) ∧
        (¬ ∃ α : ℂ, IsIsomorphicEdgeSpace (psiQ q) S
          (complementEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
            (edgeSpaceQ1B hq0 α))))) ∧
    (numQuantumEdges S = 4 → S = completeEdgeSpace 2) :=
  ⟨numQuantumEdges_le_four S,
    numQuantumEdges_eq_zero_iff.mp,
    fun h1 ↦ classification_nontracial_one_edge hq0 hq1 h1,
    fun h2 ↦ ⟨fun hL ↦ (classification_loopfree_nontracial_M2 hq0 hq1 hL).2.2.1 h2,
      fun hnotL ↦ classification_nontracial_nonloopfree_two_edges hq0 hq1 S h2 hnotL⟩,
    classification_nontracial_three_edges hq0 hq1 S,
    fun h4 ↦ numQuantumEdges_eq_mul_self_iff.mp h4⟩

/-- **Reduction of arbitrary quantum graphs on $(M_2(\mathbb{C}), \psi)$ to
$(M_2(\mathbb{C}), \tau)$ or $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$)**: for every quantum set
functional $\psi$ on $M_2(\mathbb{C})$ and every quantum edge space $S \le M_2(\mathbb{C})$, there
exists a unique $q \in (0, 1]$ and a unitary conjugation $\pi = \mathrm{Ad}_U$ transporting
$(M_2(\mathbb{C}), \psi, S)$ isomorphically to $(M_2(\mathbb{C}), \psi_q, \pi(S))$ (with
$\psi_1 = \tau$ when $q = 1$). -/
theorem exists_quantumGraphIso_psiQ_of_isQuantumSet
    (ψ : Mat 2 →ₗ[ℂ] ℂ) (hψ : IsQuantumSet ψ) (S : Submodule ℂ (Mat 2)) :
    ∃! q : ℝ, q ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ),
        let π := Unitary.conjStarAlgAut ℂ (Mat 2) U
        IsQuantumGraphIsoEdgeSpace ψ (psiQ q) S (S.map π.toAlgEquiv.toLinearMap) π ∧
          (q = 1 → IsQuantumGraphIsoEdgeSpace ψ tauM2 S (S.map π.toAlgEquiv.toLinearMap) π) := by
  obtain ⟨q, ⟨hq_ioc, hU_eq⟩, huniq⟩ := existsUnique_psiQ_unitaryEquiv ψ hψ
  rw [isUnitaryEquivFunctional_def] at hU_eq
  obtain ⟨U, hU⟩ := hU_eq
  refine ⟨q, ⟨hq_ioc, U, isQuantumGraphIsoEdgeSpace_iff.mpr ⟨hU, rfl⟩,
    fun hq1 ↦ ?_⟩, ?_⟩
  · subst hq1
    rw [tauM2_def]
    exact isQuantumGraphIsoEdgeSpace_iff.mpr ⟨hU, rfl⟩
  · rintro r ⟨hr_ioc, W, hW, -⟩
    refine huniq r ⟨hr_ioc, ?_⟩
    rw [isUnitaryEquivFunctional_def]
    exact ⟨W, (isQuantumGraphIsoEdgeSpace_iff.mp hW).1⟩

/-- Intended-domain joint non-vacuity check for Sections 8 and 9: at $q = 1 / 2 \in (0, 1)$,
the reflexive KMS-undirected non-degenerate two-edge graph `edgeSpaceQ2 hq0 0 0 0 0`, the
reflexive GNS-undirected diagonal two-edge graph `edgeSpaceQ2Diag hq0`, and the off-diagonal
degenerate two-edge graph `edgeSpaceQ2DiagOff hq0 1 0` inhabit all parameter and structural
hypotheses of Theorems 8.2–8.3 and Section 9. -/
theorem nonvacuity_nontracial_two_edges_and_complete :
    let q : ℝ := 1 / 2
    have hq0 : 0 < q := by norm_num
    q < 1 ∧
      InIndexSetQ2 0 0 0 0 ∧
      numQuantumEdges (edgeSpaceQ2 hq0 0 0 0 0) = 2 ∧
      IsReflexiveEdgeSpace (edgeSpaceQ2 hq0 0 0 0 0) ∧
      IsKMSUndirectedEdgeSpace (edgeSpaceQ2 hq0 0 0 0 0) ∧
      ¬ IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ2 hq0 0 0 0 0) ∧
      InIndexSetQ2DiagOff 1 0 ∧
      numQuantumEdges (edgeSpaceQ2Diag hq0) = 2 ∧
      IsGNSUndirectedEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0)
        (edgeSpaceQ2Diag hq0) := by
  intro q hq0
  have hq1 : q < 1 := by norm_num
  refine ⟨hq1, ?_, numQuantumEdges_edgeSpaceQ2 hq0 0 0 0 0,
    (isReflexive_edgeSpaceQ2_iff hq0 0 0 0 0).mpr ⟨rfl, rfl⟩,
    (isKMSUndirected_edgeSpaceQ2_iff hq0 0 0 0 0).mpr
      ⟨rfl, Complex.zero_im, Complex.zero_im, Complex.zero_im⟩,
    not_isGNSUndirected_edgeSpaceQ2 hq0 hq1 0 0 0 0,
    ?_, numQuantumEdges_edgeSpaceQ2Diag hq0, isGNSUndirected_edgeSpaceQ2Diag hq0⟩
  · rw [inIndexSetQ2_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun ⟨h1, _⟩ ↦ by norm_num at h1,
      fun _ ↦ isNonnegRealComplex_zero, fun ⟨_, h2⟩ ↦ by norm_num at h2,
      fun _ ↦ isNonnegRealComplex_zero.inArgHalfPlane⟩
  · rw [inIndexSetQ2DiagOff_def]
    refine ⟨one_ne_zero, ⟨by norm_num, by norm_num⟩, fun h ↦ by norm_num at h, fun _ ↦ ?_⟩
    rw [inArgHalfPlane_iff]
    exact Or.inr ⟨rfl, by norm_num⟩

end CompleteClassification

end Papers.arxiv_2507_15534
