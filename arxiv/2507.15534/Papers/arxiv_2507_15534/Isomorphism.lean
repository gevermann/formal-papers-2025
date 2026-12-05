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

public import Papers.arxiv_2507_15534.M2QuantumSets
public import Papers.arxiv_2507_15534.NontracialPauliSpaces
public import Papers.arxiv_2507_15534.QuantumGraphProps
public import Papers.arxiv_2507_15534.TracialPauliSpaces

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quantum Graph Isomorphisms, Pauli Spaces, and Complements

Quantum graph isomorphisms across the quantum edge space, quantum adjacency matrix, and quantum
edge projection pictures, tracial and $q$-adjusted Pauli space representations on
$M_2(\mathbb{C})$, and orthogonal and loopfree complements on $(M_n(\mathbb{C}), \psi)$ under
standard Lean axioms (`arXiv:2507.15534v2`, Section 3).

## Main declarations
* `Papers.arxiv_2507_15534.IsQuantumGraphIsoEdgeSpace`,
  `Papers.arxiv_2507_15534.IsQuantumGraphIsoAdjMatrix`,
  `Papers.arxiv_2507_15534.IsQuantumGraphIsoEdgeProj`,
  `Papers.arxiv_2507_15534.isQuantumGraphIsoEdgeSpace_iff_adjMatrix`,
  `Papers.arxiv_2507_15534.isQuantumGraphIsoEdgeSpace_iff_edgeProj`,
  `Papers.arxiv_2507_15534.IsIsomorphicEdgeSpace`, `Papers.arxiv_2507_15534.edgeSpaceIsoSetoid`.
* `Papers.arxiv_2507_15534.pauliLinearEquiv`, `Papers.arxiv_2507_15534.pauliSpace`,
  `Papers.arxiv_2507_15534.edgeSpaceOfPauliSpace`,
  `Papers.arxiv_2507_15534.isIsomorphicEdgeSpace_tauM2_iff`,
  `Papers.arxiv_2507_15534.isLoopfreeEdgeSpace_tauM2_iff_pauliSpace`.
* `Papers.arxiv_2507_15534.sigma3Q`, `Papers.arxiv_2507_15534.qPauliLinearEquiv`,
  `Papers.arxiv_2507_15534.qPauliSpace`, `Papers.arxiv_2507_15534.edgeSpaceOfQPauliSpace`,
  `Papers.arxiv_2507_15534.isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace`,
  `Papers.arxiv_2507_15534.isIsomorphicEdgeSpace_psiQ_iff_pauliSpace`,
  `Papers.arxiv_2507_15534.isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace`.
* `Papers.arxiv_2507_15534.complementEdgeSpace`,
  `Papers.arxiv_2507_15534.loopfreeComplementEdgeSpace`,
  `Papers.arxiv_2507_15534.complementIsoClassEquiv`,
  `Papers.arxiv_2507_15534.loopfreeComplementIsoClassEquiv`.

## Source correspondence
* `\label{pre::def:isomorphism_of_qgraphs}` and following proposition (`Chapter/3_isomorphism.tex`,
  lines 10–105): `IsQuantumGraphIsoEdgeSpace`, `IsQuantumGraphIsoAdjMatrix`,
  `IsQuantumGraphIsoEdgeProj`, `isQuantumGraphIsoEdgeSpace_iff_adjMatrix`,
  `isQuantumGraphIsoEdgeSpace_iff_edgeProj`, `IsIsomorphicEdgeSpace`, `edgeSpaceIsoSetoid`.
* `\label{pau::def:pauli_space_of_qgraph}`,
  `\label{pau::lemma:Pauli_spaces_of_isomorphic_quantum_graphs}` (`lines 128–168`):
  `pauliLinearEquiv`, `pauliSpace`, `edgeSpaceOfPauliSpace`, `isIsomorphicEdgeSpace_tauM2_iff`,
  `isLoopfreeEdgeSpace_tauM2_iff_pauliSpace`.
* `\label{pre::def:q_adjusted_Pauli_space}`,
  `\label{pau::lemma:q_adjusted_Pauli_spaces_of_isomorphic_nontracial_qgraphs}` (`lines 173–259`):
  `sigma3Q`, `qPauliLinearEquiv`, `qPauliSpace`, `edgeSpaceOfQPauliSpace`,
  `isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace`, `isIsomorphicEdgeSpace_psiQ_iff_pauliSpace`,
  `isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace`.
* `\label{pre::def:(looopfree)_complement_of_qgraphs}`,
  `\label{iso::remark:complete_classification}` (`lines 276–330`): `complementEdgeSpace`,
  `edgeSpaceToAdjMatrix_complementEdgeSpace`, `loopfreeComplementEdgeSpace`,
  `complementIsoClassEquiv`, `loopfreeComplementIsoClassEquiv`, `numQuantumEdges_eq_zero_iff`,
  `numQuantumEdges_eq_mul_self_iff`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Matrix Complex
open scoped TensorProduct InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

/-! ### 1. Quantum Graph Isomorphisms and Equivalence on $M_n(\mathbb{C})$ -/

section QuantumGraphIsomorphism
section GeneralDefs
variable {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [Ring B'] [StarRing B'] [Algebra ℂ B']

/-- Quantum graph isomorphism $\pi : B \simeq_{\ast} B'$ in the quantum edge space picture. -/
def IsQuantumGraphIsoEdgeSpace (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (S : Submodule ℂ B) (S' : Submodule ℂ B') (π : B ≃⋆ₐ[ℂ] B') : Prop :=
  IsQuantumSetIso ψ ψ' π ∧ S.map π.toAlgEquiv.toLinearMap = S'
/-- Definitional formula for `IsQuantumGraphIsoEdgeSpace`. -/
theorem isQuantumGraphIsoEdgeSpace_def (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (S : Submodule ℂ B) (S' : Submodule ℂ B') (π : B ≃⋆ₐ[ℂ] B') :
    IsQuantumGraphIsoEdgeSpace ψ ψ' S S' π =
      (IsQuantumSetIso ψ ψ' π ∧ S.map π.toAlgEquiv.toLinearMap = S') := by rfl
/-- Characterization of `IsQuantumGraphIsoEdgeSpace`. -/
@[simp, grind =] theorem isQuantumGraphIsoEdgeSpace_iff {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ}
    {S : Submodule ℂ B} {S' : Submodule ℂ B'} {π : B ≃⋆ₐ[ℂ] B'} :
    IsQuantumGraphIsoEdgeSpace ψ ψ' S S' π ↔
      IsQuantumSetIso ψ ψ' π ∧ S.map π.toAlgEquiv.toLinearMap = S' := Iff.rfl
/-- Quantum graph isomorphism $\pi : B \simeq_{\ast} B'$ in the adjacency matrix picture. -/
def IsQuantumGraphIsoAdjMatrix (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (A : B →ₗ[ℂ] B) (A' : B' →ₗ[ℂ] B') (π : B ≃⋆ₐ[ℂ] B') : Prop :=
  IsQuantumSetIso ψ ψ' π ∧ π.toAlgEquiv.toLinearMap.comp A = A'.comp π.toAlgEquiv.toLinearMap
/-- Definitional formula for `IsQuantumGraphIsoAdjMatrix`. -/
theorem isQuantumGraphIsoAdjMatrix_def (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (A : B →ₗ[ℂ] B) (A' : B' →ₗ[ℂ] B') (π : B ≃⋆ₐ[ℂ] B') :
    IsQuantumGraphIsoAdjMatrix ψ ψ' A A' π =
      (IsQuantumSetIso ψ ψ' π ∧
        π.toAlgEquiv.toLinearMap.comp A = A'.comp π.toAlgEquiv.toLinearMap) := by rfl
/-- Characterization of `IsQuantumGraphIsoAdjMatrix`. -/
@[simp, grind =] theorem isQuantumGraphIsoAdjMatrix_iff {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ}
    {A : B →ₗ[ℂ] B} {A' : B' →ₗ[ℂ] B'} {π : B ≃⋆ₐ[ℂ] B'} :
    IsQuantumGraphIsoAdjMatrix ψ ψ' A A' π ↔
      IsQuantumSetIso ψ ψ' π ∧
        π.toAlgEquiv.toLinearMap.comp A = A'.comp π.toAlgEquiv.toLinearMap := Iff.rfl
/-- Quantum graph isomorphism $\pi : B \simeq_{\ast} B'$ in the quantum edge projection picture. -/
def IsQuantumGraphIsoEdgeProj (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (P : B ⊗[ℂ] Bᵐᵒᵖ) (P' : B' ⊗[ℂ] B'ᵐᵒᵖ) (π : B ≃⋆ₐ[ℂ] B') : Prop :=
  IsQuantumSetIso ψ ψ' π ∧
    TensorProduct.map π.toAlgEquiv.toLinearMap (AlgEquiv.op π.toAlgEquiv).toLinearMap P = P'
/-- Definitional formula for `IsQuantumGraphIsoEdgeProj`. -/
theorem isQuantumGraphIsoEdgeProj_def (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ)
    (P : B ⊗[ℂ] Bᵐᵒᵖ) (P' : B' ⊗[ℂ] B'ᵐᵒᵖ) (π : B ≃⋆ₐ[ℂ] B') :
    IsQuantumGraphIsoEdgeProj ψ ψ' P P' π =
      (IsQuantumSetIso ψ ψ' π ∧ TensorProduct.map π.toAlgEquiv.toLinearMap
        (AlgEquiv.op π.toAlgEquiv).toLinearMap P = P') := by rfl
/-- Characterization of `IsQuantumGraphIsoEdgeProj`. -/
@[simp, grind =] theorem isQuantumGraphIsoEdgeProj_iff {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ}
    {P : B ⊗[ℂ] Bᵐᵒᵖ} {P' : B' ⊗[ℂ] B'ᵐᵒᵖ} {π : B ≃⋆ₐ[ℂ] B'} :
    IsQuantumGraphIsoEdgeProj ψ ψ' P P' π ↔
      IsQuantumSetIso ψ ψ' π ∧ TensorProduct.map π.toAlgEquiv.toLinearMap
        (AlgEquiv.op π.toAlgEquiv).toLinearMap P = P' := Iff.rfl
/-- When $B = B'$, the opposite action in `IsQuantumGraphIsoEdgeProj` agrees with `opMapLinear`. -/
theorem isQuantumGraphIsoEdgeProj_iff_opMapLinear {ψ ψ' : B →ₗ[ℂ] ℂ}
    {P P' : B ⊗[ℂ] Bᵐᵒᵖ} {π : B ≃⋆ₐ[ℂ] B} :
    IsQuantumGraphIsoEdgeProj ψ ψ' P P' π ↔
      IsQuantumSetIso ψ ψ' π ∧ TensorProduct.map π.toAlgEquiv.toLinearMap
        (opMapLinear π.toAlgEquiv.toLinearMap) P = P' := by
  have hop : (AlgEquiv.op π.toAlgEquiv).toLinearMap = opMapLinear π.toAlgEquiv.toLinearMap :=
    LinearMap.ext fun bOp ↦ by
      obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp; simp [opMapLinear_op]
  rw [isQuantumGraphIsoEdgeProj_iff, hop]
/-- Isomorphism relation $\pi(S_1) = S_2$ ($\pi \in \mathrm{Aut}(B, \psi)$) on edge spaces. -/
def IsIsomorphicEdgeSpace (ψ : B →ₗ[ℂ] ℂ) (S₁ S₂ : Submodule ℂ B) : Prop :=
  ∃ π ∈ QuantumSetAut B ψ, S₁.map π.toAlgEquiv.toLinearMap = S₂
/-- Definitional formula for `IsIsomorphicEdgeSpace`. -/
theorem isIsomorphicEdgeSpace_def (ψ : B →ₗ[ℂ] ℂ) (S₁ S₂ : Submodule ℂ B) :
    IsIsomorphicEdgeSpace ψ S₁ S₂ =
      (∃ π ∈ QuantumSetAut B ψ, S₁.map π.toAlgEquiv.toLinearMap = S₂) := by rfl
/-- Characterization of `IsIsomorphicEdgeSpace`. -/
@[simp, grind =] theorem isIsomorphicEdgeSpace_iff {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ : Submodule ℂ B} :
    IsIsomorphicEdgeSpace ψ S₁ S₂ ↔
      ∃ π ∈ QuantumSetAut B ψ, S₁.map π.toAlgEquiv.toLinearMap = S₂ := Iff.rfl
/-- Equivalence between `IsIsomorphicEdgeSpace` and existence of a quantum graph automorphism. -/
theorem isIsomorphicEdgeSpace_iff_exists_iso {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ : Submodule ℂ B} :
    IsIsomorphicEdgeSpace ψ S₁ S₂ ↔
      ∃ π : B ≃⋆ₐ[ℂ] B, IsQuantumGraphIsoEdgeSpace ψ ψ S₁ S₂ π := by
  simp_rw [isIsomorphicEdgeSpace_iff, mem_quantumSetAut_iff_isQuantumSetIso,
    isQuantumGraphIsoEdgeSpace_iff]
/-- Reflexivity of `IsIsomorphicEdgeSpace`. -/
@[refl] theorem IsIsomorphicEdgeSpace.refl (ψ : B →ₗ[ℂ] ℂ) (S : Submodule ℂ B) :
    IsIsomorphicEdgeSpace ψ S S := ⟨1, Subgroup.one_mem _, Submodule.map_id S⟩
/-- Symmetry of `IsIsomorphicEdgeSpace`. -/
@[symm] theorem IsIsomorphicEdgeSpace.symm {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ : Submodule ℂ B}
    (h : IsIsomorphicEdgeSpace ψ S₁ S₂) : IsIsomorphicEdgeSpace ψ S₂ S₁ := by
  obtain ⟨π, hπ, rfl⟩ := h; refine ⟨π⁻¹, Subgroup.inv_mem _ hπ, ?_⟩
  have hid : (π⁻¹ : B ≃⋆ₐ[ℂ] B).toAlgEquiv.toLinearMap.comp π.toAlgEquiv.toLinearMap =
      LinearMap.id := LinearMap.ext fun x ↦ π.symm_apply_apply x
  rw [← Submodule.map_comp, hid, Submodule.map_id]
/-- Transitivity of `IsIsomorphicEdgeSpace`. -/
@[trans] theorem IsIsomorphicEdgeSpace.trans {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ S₃ : Submodule ℂ B}
    (h₁₂ : IsIsomorphicEdgeSpace ψ S₁ S₂) (h₂₃ : IsIsomorphicEdgeSpace ψ S₂ S₃) :
    IsIsomorphicEdgeSpace ψ S₁ S₃ := by
  obtain ⟨π₁, hπ₁, rfl⟩ := h₁₂; obtain ⟨π₂, hπ₂, rfl⟩ := h₂₃
  refine ⟨π₂ * π₁, Subgroup.mul_mem _ hπ₂ hπ₁, ?_⟩; rw [← Submodule.map_comp]; rfl
/-- Setoid of quantum edge spaces on $(B, \psi)$ up to quantum graph isomorphism. -/
def edgeSpaceIsoSetoid (ψ : B →ₗ[ℂ] ℂ) : Setoid (Submodule ℂ B) where
  r := IsIsomorphicEdgeSpace ψ
  iseqv := ⟨IsIsomorphicEdgeSpace.refl ψ, IsIsomorphicEdgeSpace.symm, IsIsomorphicEdgeSpace.trans⟩
/-- Relation of `edgeSpaceIsoSetoid ψ` is `IsIsomorphicEdgeSpace ψ`. -/
@[simp] theorem edgeSpaceIsoSetoid_rel {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ : Submodule ℂ B} :
    (edgeSpaceIsoSetoid ψ).r S₁ S₂ ↔ IsIsomorphicEdgeSpace ψ S₁ S₂ := Iff.rfl
/-- Quantum graph isomorphism preserves the number of quantum edges. -/
theorem numQuantumEdges_eq_of_iso {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ}
    {S₁ : Submodule ℂ B} {S₂ : Submodule ℂ B'} {π : B ≃⋆ₐ[ℂ] B'}
    (h : IsQuantumGraphIsoEdgeSpace ψ ψ' S₁ S₂ π) : numQuantumEdges S₁ = numQuantumEdges S₂ := by
  rw [← h.2, numQuantumEdges_def, numQuantumEdges_def]
  exact (LinearEquiv.finrank_map_eq π.toAlgEquiv.toLinearEquiv S₁).symm
/-- Isomorphic quantum edge spaces on $(B, \psi)$ have the same number of quantum edges. -/
theorem IsIsomorphicEdgeSpace.numQuantumEdges_eq {ψ : B →ₗ[ℂ] ℂ} {S₁ S₂ : Submodule ℂ B}
    (h : IsIsomorphicEdgeSpace ψ S₁ S₂) : numQuantumEdges S₁ = numQuantumEdges S₂ := by
  obtain ⟨π, hπ⟩ := isIsomorphicEdgeSpace_iff_exists_iso.mp h; exact numQuantumEdges_eq_of_iso hπ
end GeneralDefs

section MatrixEquivalenceAndInvariance
private theorem trace_starAlgEquiv_apply {n : ℕ} [NeZero n] (π : Mat n ≃⋆ₐ[ℂ] Mat n) (X : Mat n) :
    (π X).trace = X.trace := by
  obtain ⟨U, rfl⟩ := exists_unitary_conj_of_starAlgEquiv π
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
/-- A quantum set isomorphism on $M_n(\mathbb{C})$ ($n \ge 1$) maps `densityMatrix ψ hψ` to
`densityMatrix ψ' hψ'`. -/
theorem map_densityMatrix_of_isQuantumSetIso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ') {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (hπ : IsQuantumSetIso ψ ψ' π) : π (densityMatrix ψ hψ) = densityMatrix ψ' hψ' := by
  apply eq_densityMatrix_of_traceFunctional_eq hψ'; refine LinearMap.ext fun Y ↦ ?_
  rw [traceFunctional_apply, ← π.apply_symm_apply Y, ← map_mul, trace_starAlgEquiv_apply,
    trace_densityMatrix_mul, ← hπ.apply, StarAlgEquiv.apply_symm_apply]
/-- A quantum set isomorphism on $M_n(\mathbb{C})$ ($n \ge 1$) maps `(densityMatrix ψ hψ)⁻¹` to
`(densityMatrix ψ' hψ')⁻¹`. -/
theorem map_inv_densityMatrix_of_isQuantumSetIso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ') {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (hπ : IsQuantumSetIso ψ ψ' π) : π (densityMatrix ψ hψ)⁻¹ = (densityMatrix ψ' hψ')⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (densityMatrix_posDef ψ hψ).isUnit
  have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp (densityMatrix_posDef ψ' hψ').isUnit
  have hmul : densityMatrix ψ' hψ' * π (densityMatrix ψ hψ)⁻¹ = 1 := by
    rw [← map_densityMatrix_of_isQuantumSetIso hψ hψ' hπ, ← map_mul,
      Matrix.mul_nonsing_inv _ hdet, map_one]
  calc π (densityMatrix ψ hψ)⁻¹
      = (densityMatrix ψ' hψ')⁻¹ * (densityMatrix ψ' hψ' * π (densityMatrix ψ hψ)⁻¹) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet', one_mul]
    _ = (densityMatrix ψ' hψ')⁻¹ := by rw [hmul, mul_one]
/-- A quantum set isomorphism on $M_n(\mathbb{C})$ ($n \ge 1$) intertwines all real powers of
density matrices. -/
theorem map_rpow_densityMatrix_of_isQuantumSetIso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ') {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (hπ : IsQuantumSetIso ψ ψ' π) (t : ℝ) :
    π (densityMatrix ψ hψ ^ t) = densityMatrix ψ' hψ' ^ t := by
  have hρ := map_densityMatrix_of_isQuantumSetIso hψ hψ' hπ
  obtain ⟨U, rfl⟩ := exists_unitary_conj_of_starAlgEquiv π
  rw [← hρ, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact (Matrix.PosSemidef.rpow_unitary_conj (densityMatrix_posDef ψ hψ).posSemidef U.2 t).symm
/-- A quantum set isomorphism on $M_n(\mathbb{C})$ ($n \ge 1$) preserves `kmsInvInner`. -/
theorem kmsInvInner_map_of_isQuantumSetIso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ') {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (hπ : IsQuantumSetIso ψ ψ' π) (X Y : Mat n) :
    kmsInvInner ψ' hψ' (π X) (π Y) = kmsInvInner ψ hψ X Y := by
  rw [kmsInvInner_def, kmsInvInner_def, ← map_star,
    ← map_rpow_densityMatrix_of_isQuantumSetIso hψ hψ' hπ, ← map_mul, ← map_mul, ← map_mul,
    trace_starAlgEquiv_apply]
private theorem isKMSInvONB_map_of_isQuantumSetIso {n : ℕ} [NeZero n] {ι : Type*} [DecidableEq ι]
    {ψ ψ' : Mat n →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    {S : Submodule ℂ (Mat n)} {X : ι → Mat n} {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (hπ : IsQuantumSetIso ψ ψ' π) (hONB : IsKMSInvONB ψ hψ S X) :
    IsKMSInvONB ψ' hψ' (S.map π.toAlgEquiv.toLinearMap) (fun i ↦ π (X i)) := by
  rw [isKMSInvONB_def] at hONB ⊢
  refine ⟨fun i ↦ Submodule.mem_map_of_mem (hONB.1 i),
    fun i j ↦ by rw [kmsInvInner_map_of_isQuantumSetIso hψ hψ' hπ, hONB.2.1], ?_⟩
  change Submodule.span ℂ (Set.range (π.toAlgEquiv.toLinearMap ∘ X)) = _
  rw [Set.range_comp, ← Submodule.map_span, hONB.2.2]
private theorem comp_edgeSpaceToAdjMatrix_of_isQuantumSetIso {n : ℕ} [NeZero n]
    {ψ ψ' : Mat n →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S : Submodule ℂ (Mat n)) {π : Mat n ≃⋆ₐ[ℂ] Mat n} (hπ : IsQuantumSetIso ψ ψ' π) :
    π.toAlgEquiv.toLinearMap.comp (edgeSpaceToAdjMatrix ψ hψ S) =
      (edgeSpaceToAdjMatrix ψ' hψ' (S.map π.toAlgEquiv.toLinearMap)).comp
        π.toAlgEquiv.toLinearMap := by
  obtain ⟨X, hONB, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  have hONB' := isKMSInvONB_map_of_isQuantumSetIso hψ hψ' hπ hONB; refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]
  rw [edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB x,
    edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB' (π x), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [map_mul, map_star, map_rpow_densityMatrix_of_isQuantumSetIso hψ hψ' hπ]
private theorem tensorOpEquivMatrix_sum_single {n : ℕ} (A C B D : Mat n) (p q r s : Fin n) :
    tensorOpEquivMatrix n (∑ k : Fin n, ∑ l : Fin n,
        (A * Matrix.single k l (1 : ℂ) * C) ⊗ₜ[ℂ]
          MulOpposite.op (B * Matrix.single l k (1 : ℂ) * D)) (p, q) (r, s) =
      (A * D) p q * (B * C) s r := by
  have hmul : ∀ (M N : Mat n) (a b u v : Fin n),
      (M * Matrix.single a b (1 : ℂ) * N) u v = M u a * N b v := fun M N a b u v ↦ by
    simp only [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul]
    rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm])
      (by simp), Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy.symm]) (by simp)]; simp
  simp only [map_sum, Matrix.sum_apply, tensorOpEquivMatrix_tmul_op, hmul]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem map_edgeSpaceToEdgeProj_of_isQuantumSetIso {n : ℕ} [NeZero n]
    {ψ ψ' : Mat n →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S : Submodule ℂ (Mat n)) {π : Mat n ≃⋆ₐ[ℂ] Mat n} (hπ : IsQuantumSetIso ψ ψ' π) :
    TensorProduct.map π.toAlgEquiv.toLinearMap (AlgEquiv.op π.toAlgEquiv).toLinearMap
        (edgeSpaceToEdgeProj ψ hψ S) =
      edgeSpaceToEdgeProj ψ' hψ' (S.map π.toAlgEquiv.toLinearMap) := by
  obtain ⟨X, hONB, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  have hONB' := isKMSInvONB_map_of_isQuantumSetIso hψ hψ' hπ hONB
  have hρ := map_rpow_densityMatrix_of_isQuantumSetIso hψ hψ' hπ (-(1 / 4 : ℝ))
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_starAlgEquiv π; let Um : Mat n := U
  have hU_ms : Um * star Um = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB hONB,
    edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB hONB', map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hop : ∀ M : Mat n, (AlgEquiv.op π.toAlgEquiv).toLinearMap (MulOpposite.op M) =
      MulOpposite.op (π M) := fun _ ↦ rfl
  simp only [map_sum, TensorProduct.map_tmul, hop, AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv, map_mul, map_star, hρ]
  let C := densityMatrix ψ' hψ' ^ (-(1 / 4 : ℝ))
  have hπs : ∀ a b : Fin n, π (Matrix.single a b 1) = Um * Matrix.single a b 1 * star Um :=
    fun a b ↦ by rw [hU]; rfl
  simp_rw [hπs]; refine (tensorOpEquivMatrix n).injective ?_
  change tensorOpEquivMatrix n _ = tensorOpEquivMatrix n _; ext ⟨p, q⟩ ⟨r, s⟩
  have hL : (∑ k : Fin n, ∑ l : Fin n,
        (C * π (X i) * (Um * Matrix.single k l (1 : ℂ) * star Um) * C) ⊗ₜ[ℂ]
          MulOpposite.op (C * star (π (X i)) * (Um * Matrix.single l k (1 : ℂ) * star Um) * C)) =
      ∑ k : Fin n, ∑ l : Fin n,
        ((C * π (X i) * Um) * Matrix.single k l (1 : ℂ) * (star Um * C)) ⊗ₜ[ℂ]
          MulOpposite.op
            ((C * star (π (X i)) * Um) * Matrix.single l k (1 : ℂ) * (star Um * C)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_assoc]
  rw [hL, tensorOpEquivMatrix_sum_single, tensorOpEquivMatrix_sum_single]
  have hU_c : ∀ M : Mat n, (M * Um) * (star Um * C) = M * C := fun M ↦ by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc M Um, hU_ms, mul_one]
  rw [hU_c, hU_c]
/-- Equivalence between quantum graph isomorphism in the edge space and adjacency matrix pictures
on $M_n(\mathbb{C})$ ($n \ge 1$). -/
theorem isQuantumGraphIsoEdgeSpace_iff_adjMatrix {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S S' : Submodule ℂ (Mat n)) (π : Mat n ≃⋆ₐ[ℂ] Mat n) :
    IsQuantumGraphIsoEdgeSpace ψ ψ' S S' π ↔ IsQuantumGraphIsoAdjMatrix ψ ψ'
      (edgeSpaceToAdjMatrix ψ hψ S) (edgeSpaceToAdjMatrix ψ' hψ' S') π := by
  rw [isQuantumGraphIsoEdgeSpace_iff, isQuantumGraphIsoAdjMatrix_iff]
  refine and_congr_right fun hπ ↦ ?_
  rw [comp_edgeSpaceToAdjMatrix_of_isQuantumSetIso hψ hψ' S hπ]
  refine ⟨fun hS ↦ by rw [hS], fun hcomp ↦ edgeSpaceToAdjMatrix_injective ψ' hψ' ?_⟩
  exact LinearMap.ext fun y ↦ by simpa using LinearMap.congr_fun hcomp (π.symm y)
/-- Equivalence between quantum graph isomorphism in the edge space and edge projection pictures
on $M_n(\mathbb{C})$ ($n \ge 1$). -/
theorem isQuantumGraphIsoEdgeSpace_iff_edgeProj {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S S' : Submodule ℂ (Mat n)) (π : Mat n ≃⋆ₐ[ℂ] Mat n) :
    IsQuantumGraphIsoEdgeSpace ψ ψ' S S' π ↔ IsQuantumGraphIsoEdgeProj ψ ψ'
      (edgeSpaceToEdgeProj ψ hψ S) (edgeSpaceToEdgeProj ψ' hψ' S') π := by
  rw [isQuantumGraphIsoEdgeSpace_iff, isQuantumGraphIsoEdgeProj_iff]
  refine and_congr_right fun hπ ↦ ?_
  rw [map_edgeSpaceToEdgeProj_of_isQuantumSetIso hψ hψ' S hπ,
    (edgeSpaceToEdgeProj_injective ψ' hψ').eq_iff]
/-- Reflexivity of quantum edge spaces on $M_n(\mathbb{C})$ is invariant under isomorphism. -/
theorem isReflexiveEdgeSpace_iff_of_iso {n : ℕ} {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    {S₁ S₂ : Submodule ℂ (Mat n)} {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (h : IsQuantumGraphIsoEdgeSpace ψ ψ' S₁ S₂ π) :
    IsReflexiveEdgeSpace S₁ ↔ IsReflexiveEdgeSpace S₂ := by
  rw [← h.2, isReflexiveEdgeSpace_iff, isReflexiveEdgeSpace_iff, Submodule.mem_map]
  exact ⟨fun h1 ↦ ⟨1, h1, map_one π⟩,
    fun ⟨x, hx, hx1⟩ ↦ by rwa [← π.injective (hx1.trans (map_one π).symm)]⟩
/-- Reflexivity is invariant across `IsIsomorphicEdgeSpace`. -/
theorem IsIsomorphicEdgeSpace.isReflexiveEdgeSpace_iff {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ}
    {S₁ S₂ : Submodule ℂ (Mat n)} (h : IsIsomorphicEdgeSpace ψ S₁ S₂) :
    IsReflexiveEdgeSpace S₁ ↔ IsReflexiveEdgeSpace S₂ := by
  obtain ⟨π, hπ⟩ := isIsomorphicEdgeSpace_iff_exists_iso.mp h
  exact isReflexiveEdgeSpace_iff_of_iso hπ
/-- Loopfreeness on $M_n(\mathbb{C})$ ($n \ge 1$) is invariant under quantum graph isomorphism. -/
theorem isLoopfreeEdgeSpace_iff_of_iso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    {S₁ S₂ : Submodule ℂ (Mat n)} {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (h : IsQuantumGraphIsoEdgeSpace ψ ψ' S₁ S₂ π) :
    IsLoopfreeEdgeSpace ψ hψ S₁ ↔ IsLoopfreeEdgeSpace ψ' hψ' S₂ := by
  obtain ⟨hπ, rfl⟩ := h
  simp only [isLoopfreeEdgeSpace_iff, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]
  refine forall₂_congr fun x _ ↦ ?_
  have h1 := kmsInvInner_map_of_isQuantumSetIso hψ hψ' hπ 1 x; rw [map_one] at h1; rw [h1]
/-- Loopfreeness is invariant across `IsIsomorphicEdgeSpace` on $M_n(\mathbb{C})$ ($n \ge 1$). -/
theorem IsIsomorphicEdgeSpace.isLoopfreeEdgeSpace_iff {n : ℕ} [NeZero n] {ψ : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {S₁ S₂ : Submodule ℂ (Mat n)}
    (h : IsIsomorphicEdgeSpace ψ S₁ S₂) :
    IsLoopfreeEdgeSpace ψ hψ S₁ ↔ IsLoopfreeEdgeSpace ψ hψ S₂ := by
  obtain ⟨π, hπ⟩ := isIsomorphicEdgeSpace_iff_exists_iso.mp h
  exact isLoopfreeEdgeSpace_iff_of_iso hψ hψ hπ
/-- KMS-undirectedness on $M_n(\mathbb{C})$ is invariant under quantum graph isomorphism. -/
theorem isKMSUndirectedEdgeSpace_iff_of_iso {n : ℕ} {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    {S₁ S₂ : Submodule ℂ (Mat n)} {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (h : IsQuantumGraphIsoEdgeSpace ψ ψ' S₁ S₂ π) :
    IsKMSUndirectedEdgeSpace S₁ ↔ IsKMSUndirectedEdgeSpace S₂ := by
  rw [← h.2, isKMSUndirectedEdgeSpace_iff, isKMSUndirectedEdgeSpace_iff]; constructor
  · rintro hS _ ⟨x, hx, rfl⟩; exact ⟨star x, hS x hx, map_star π x⟩
  · intro hS x hx
    obtain ⟨y, hy, hyx⟩ := hS (π x) (Submodule.mem_map_of_mem hx)
    rwa [← π.injective (hyx.trans (map_star π x).symm)]
/-- KMS-undirectedness is invariant across `IsIsomorphicEdgeSpace`. -/
theorem IsIsomorphicEdgeSpace.isKMSUndirectedEdgeSpace_iff {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ}
    {S₁ S₂ : Submodule ℂ (Mat n)} (h : IsIsomorphicEdgeSpace ψ S₁ S₂) :
    IsKMSUndirectedEdgeSpace S₁ ↔ IsKMSUndirectedEdgeSpace S₂ := by
  obtain ⟨π, hπ⟩ := isIsomorphicEdgeSpace_iff_exists_iso.mp h
  exact isKMSUndirectedEdgeSpace_iff_of_iso hπ
/-- GNS-undirectedness on $M_n(\mathbb{C})$ ($n \ge 1$) is invariant under isomorphism. -/
theorem isGNSUndirectedEdgeSpace_iff_of_iso {n : ℕ} [NeZero n] {ψ ψ' : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    {S₁ S₂ : Submodule ℂ (Mat n)} {π : Mat n ≃⋆ₐ[ℂ] Mat n}
    (h : IsQuantumGraphIsoEdgeSpace ψ ψ' S₁ S₂ π) :
    IsGNSUndirectedEdgeSpace ψ hψ S₁ ↔ IsGNSUndirectedEdgeSpace ψ' hψ' S₂ := by
  rw [isGNSUndirectedEdgeSpace_iff, isGNSUndirectedEdgeSpace_iff]
  refine and_congr (isKMSUndirectedEdgeSpace_iff_of_iso h) ?_; obtain ⟨hπ, rfl⟩ := h
  have hρ := map_densityMatrix_of_isQuantumSetIso hψ hψ' hπ
  have hρinv := map_inv_densityMatrix_of_isQuantumSetIso hψ hψ' hπ; constructor
  · rintro hconj _ ⟨x, hx, rfl⟩
    refine ⟨densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹, hconj x hx, ?_⟩
    simp only [AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv, map_mul, hρ, hρinv]
  · intro hconj x hx
    obtain ⟨y, hy, hyx⟩ := hconj (π x) (Submodule.mem_map_of_mem hx)
    have hmap : π (densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹) =
        densityMatrix ψ' hψ' * π x * (densityMatrix ψ' hψ')⁻¹ := by simp only [map_mul, hρ, hρinv]
    rwa [← π.injective (hyx.trans hmap.symm)]
/-- GNS-undirectedness is invariant across `IsIsomorphicEdgeSpace` ($n \ge 1$). -/
theorem IsIsomorphicEdgeSpace.isGNSUndirectedEdgeSpace_iff {n : ℕ} [NeZero n] {ψ : Mat n →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {S₁ S₂ : Submodule ℂ (Mat n)}
    (h : IsIsomorphicEdgeSpace ψ S₁ S₂) :
    IsGNSUndirectedEdgeSpace ψ hψ S₁ ↔ IsGNSUndirectedEdgeSpace ψ hψ S₂ := by
  obtain ⟨π, hπ⟩ := isIsomorphicEdgeSpace_iff_exists_iso.mp h
  exact isGNSUndirectedEdgeSpace_iff_of_iso hψ hψ hπ
end MatrixEquivalenceAndInvariance
end QuantumGraphIsomorphism

/-! ### 2. Tracial Pauli Spaces of Quantum Graphs on $(M_2(\mathbb{C}), \tau)$ -/

section TracialPauliSpace
private theorem map_comap_linearEquiv_eq_iff {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (e : E ≃ₗ[ℂ] F) (f : E →ₗ[ℂ] E) (g : F →ₗ[ℂ] F)
    (hfg : ∀ v, e (f v) = g (e v)) (S₁ S₂ : Submodule ℂ F) :
    (S₁.comap e.toLinearMap).map f = S₂.comap e.toLinearMap ↔ S₁.map g = S₂ := by
  have hlin : e.toLinearMap.comp f = g.comp e.toLinearMap := LinearMap.ext hfg
  have h1 : ∀ S : Submodule ℂ F, (S.comap e.toLinearMap).map e.toLinearMap = S := fun S ↦ by
    ext x; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact ⟨fun ⟨v, hv, hx⟩ ↦ hx ▸ hv, fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
  rw [← (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective).eq_iff,
    ← Submodule.map_comp, hlin, Submodule.map_comp, h1 S₁, h1 S₂]
private theorem trace_pauliMat (k : Fin 4) : (pauliMat k).trace = if k = 0 then 2 else 0 := by
  have h := trace_pauliMat_mul_pauliMat k 0; rwa [pauliMat_zero_def, mul_one] at h
private theorem pauliActionSO3_star (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X : Mat 2) :
    pauliActionSO3 R (star X) = star (pauliActionSO3 R X) := by
  rw [← quantumSetAutTauEquivSO3_symm_apply, ← quantumSetAutTauEquivSO3_symm_apply, map_star]
/-- Each Pauli matrix $\sigma_k \in M_2(\mathbb{C})$ ($k \in \{0, 1, 2, 3\}$) is Hermitian. -/
@[simp, grind =] theorem star_pauliMat (k : Fin 4) : star (pauliMat k) = pauliMat k := by
  have h1 : star (pauliMat 1) = pauliMat 1 := by
    let R₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨Matrix.diagonal ![(1 : ℝ), -1, -1], by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three], by simp [Fin.prod_univ_three]⟩⟩
    have hfix1 : pauliActionSO3 R₁ (pauliMat 1) = pauliMat 1 := by
      simpa [R₁] using pauliActionSO3_pauliSum R₁ 0 1 0 0
    let Y := star (pauliMat 1)
    have hfixY : pauliActionSO3 R₁ Y = Y := by dsimp only [Y]; rw [pauliActionSO3_star, hfix1]
    have hYsum : Y = pauliCoords Y 0 • pauliMat 0 + pauliCoords Y 1 • pauliMat 1 +
        pauliCoords Y 2 • pauliMat 2 + pauliCoords Y 3 • pauliMat 3 := by
      simpa [Fin.sum_univ_four, add_assoc] using (sum_pauliCoords_smul_pauliMat Y).symm
    have hactY : pauliActionSO3 R₁ Y = ∑ l : Fin 4,
        ![pauliCoords Y 0, pauliCoords Y 1, -pauliCoords Y 2, -pauliCoords Y 3] l • pauliMat l := by
      conv_lhs => rw [hYsum]
      rw [pauliActionSO3_pauliSum]; simp [R₁, Fin.sum_univ_four, add_assoc]
    have hc2 : pauliCoords Y 2 = 0 := by
      have h := congrArg (fun M ↦ pauliCoords M 2) (hactY.symm.trans hfixY)
      rw [pauliCoords_sum_smul] at h; change -pauliCoords Y 2 = pauliCoords Y 2 at h
      linear_combination -h / 2
    have hc3 : pauliCoords Y 3 = 0 := by
      have h := congrArg (fun M ↦ pauliCoords M 3) (hactY.symm.trans hfixY)
      rw [pauliCoords_sum_smul] at h; change -pauliCoords Y 3 = pauliCoords Y 3 at h
      linear_combination -h / 2
    have hc0 : pauliCoords Y 0 = 0 := by
      rw [pauliCoords_def, pauliMat_zero_def, one_mul, show Y = star (pauliMat 1) from rfl,
        star_eq_conjTranspose, Matrix.trace_conjTranspose, trace_pauliMat]; simp
    let c := pauliCoords Y 1
    have hYeq : star (pauliMat 1) = c • pauliMat 1 := by
      change Y = c • pauliMat 1; rw [hYsum, hc0, hc2, hc3]; simp [c]
    have hne : pauliMat 1 ≠ 0 := fun h0 ↦ by
      have := trace_pauliMat_mul_pauliMat 1 1; simp [h0] at this
    have htau : tauM2 (star (pauliMat 1) * pauliMat 1) = 4 * c := by
      rw [tauM2_eq_two_smul_trace, hYeq, smul_mul_assoc, Matrix.trace_smul,
        trace_pauliMat_mul_pauliMat]; simp; ring
    have hre_pos : 0 < c.re := by
      simpa [htau] using tauM2_isFaithfulPosFunctional.re_star_mul_self_pos hne
    have him0 : c.im = 0 := by
      simpa [htau] using tauM2_isFaithfulPosFunctional.im_star_mul_self_eq_zero (pauliMat 1)
    have hnorm : star c * c = 1 := by
      have hst : pauliMat 1 = (star c * c) • pauliMat 1 :=
        calc pauliMat 1 = star (star (pauliMat 1)) := (star_star _).symm
          _ = (star c * c) • pauliMat 1 := by rw [hYeq, star_smul, hYeq, smul_smul]
      have htr := congrArg (fun M ↦ (M * pauliMat 1).trace) hst
      simp only [smul_mul_assoc, Matrix.trace_smul, trace_pauliMat_mul_pauliMat, ↓reduceIte,
        smul_eq_mul] at htr; linear_combination -htr / 2
    have hcre : c.re = 1 := by
      have hre := congrArg Complex.re hnorm
      simp only [Complex.star_def, mul_re, conj_re, conj_im, him0, neg_zero, mul_zero, sub_zero,
        one_re] at hre; nlinarith
    rw [hYeq, (Complex.ext hcre him0 : c = 1), one_smul]
  let Rcyc : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three], by simp [Matrix.det_fin_three]⟩⟩
  have hact1 : pauliActionSO3 Rcyc (pauliMat 1) = pauliMat 2 := by
    simpa [Rcyc] using pauliActionSO3_pauliSum Rcyc 0 1 0 0
  have hact2 : pauliActionSO3 Rcyc (pauliMat 2) = pauliMat 3 := by
    simpa [Rcyc] using pauliActionSO3_pauliSum Rcyc 0 0 1 0
  have h2 : star (pauliMat 2) = pauliMat 2 := by rw [← hact1, ← pauliActionSO3_star, h1]
  have h3 : star (pauliMat 3) = pauliMat 3 := by rw [← hact2, ← pauliActionSO3_star, h2]
  match k with
  | 0 => rw [pauliMat_zero_def, star_one] | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
/-- Linear isomorphism $\mathbb{C}^4 \simeq_{\mathbb{C}} M_2(\mathbb{C})$ in the Pauli basis. -/
def pauliLinearEquiv : Euc4 ≃ₗ[ℂ] Mat 2 where
  toFun v := v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • pauliMat 3
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' _ _ := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun X := WithLp.toLp 2 (pauliCoords X)
  left_inv v := by
    apply WithLp.ofLp_injective 2; ext k
    change pauliCoords (v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 +
      v 3 • pauliMat 3) k = v k
    have hsum : v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • pauliMat 3 =
        ∑ l : Fin 4, v l • pauliMat l := by simp [Fin.sum_univ_four, add_assoc]
    rw [hsum, pauliCoords_sum_smul]
  right_inv X := by simpa [Fin.sum_univ_four, add_assoc] using sum_pauliCoords_smul_pauliMat X
/-- Definitional formula for `pauliLinearEquiv`. -/
theorem pauliLinearEquiv_def (v : Euc4) : pauliLinearEquiv v =
    v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • pauliMat 3 := by rfl
/-- Application formula for `pauliLinearEquiv`. -/
theorem pauliLinearEquiv_apply (v : Euc4) : pauliLinearEquiv v =
    v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • pauliMat 3 := by rfl
/-- Inverse formula for `pauliLinearEquiv`. -/
theorem pauliLinearEquiv_symm_apply (X : Mat 2) :
    pauliLinearEquiv.symm X = WithLp.toLp 2 (pauliCoords X) := by rfl
/-- `pauliLinearEquiv` maps `pauliVec1A` ($e_1$) to $I_2$. -/
@[simp, grind =] theorem pauliLinearEquiv_pauliVec1A :
    pauliLinearEquiv pauliVec1A = (1 : Mat 2) := by simp [pauliLinearEquiv_apply, pauliMat_zero_def]
/-- The **Pauli space** $V \subseteq \mathbb{C}^4$ of a quantum edge space $S \subseteq M_2$. -/
def pauliSpace (S : Submodule ℂ (Mat 2)) : Submodule ℂ Euc4 := S.comap pauliLinearEquiv.toLinearMap
/-- Definitional formula for `pauliSpace`. -/
theorem pauliSpace_def (S : Submodule ℂ (Mat 2)) :
    pauliSpace S = S.comap pauliLinearEquiv.toLinearMap := by rfl
/-- Membership characterization for `pauliSpace`. -/
@[simp, grind =] theorem mem_pauliSpace_iff {S : Submodule ℂ (Mat 2)} {v : Euc4} :
    v ∈ pauliSpace S ↔ pauliLinearEquiv v ∈ S := Iff.rfl
/-- Quantum edge space $S \subseteq M_2(\mathbb{C})$ reconstructed from its Pauli space $V$. -/
def edgeSpaceOfPauliSpace (V : Submodule ℂ Euc4) : Submodule ℂ (Mat 2) :=
  V.map pauliLinearEquiv.toLinearMap
/-- Definitional formula for `edgeSpaceOfPauliSpace`. -/
theorem edgeSpaceOfPauliSpace_def (V : Submodule ℂ Euc4) :
    edgeSpaceOfPauliSpace V = V.map pauliLinearEquiv.toLinearMap := by rfl
/-- Membership characterization for `edgeSpaceOfPauliSpace`. -/
@[simp, grind =] theorem mem_edgeSpaceOfPauliSpace_iff {V : Submodule ℂ Euc4} {X : Mat 2} :
    X ∈ edgeSpaceOfPauliSpace V ↔ pauliLinearEquiv.symm X ∈ V := by
  rw [edgeSpaceOfPauliSpace_def, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, hX⟩ ↦ ?_, fun h ↦ ⟨_, h, pauliLinearEquiv.apply_symm_apply X⟩⟩
  rw [← hX]; exact (pauliLinearEquiv.symm_apply_apply v).symm ▸ hv
/-- Round-trip identity `pauliSpace (edgeSpaceOfPauliSpace V) = V`. -/
@[simp, grind =] theorem pauliSpace_edgeSpaceOfPauliSpace (V : Submodule ℂ Euc4) :
    pauliSpace (edgeSpaceOfPauliSpace V) = V := by ext v; simp
/-- Round-trip identity `edgeSpaceOfPauliSpace (pauliSpace S) = S`. -/
@[simp, grind =] theorem edgeSpaceOfPauliSpace_pauliSpace (S : Submodule ℂ (Mat 2)) :
    edgeSpaceOfPauliSpace (pauliSpace S) = S := by ext X; simp
/-- Injectivity of `edgeSpaceOfPauliSpace`. -/
theorem edgeSpaceOfPauliSpace_injective : Function.Injective edgeSpaceOfPauliSpace :=
  Function.LeftInverse.injective pauliSpace_edgeSpaceOfPauliSpace
/-- Injectivity of `pauliSpace`. -/
theorem pauliSpace_injective : Function.Injective pauliSpace :=
  Function.LeftInverse.injective edgeSpaceOfPauliSpace_pauliSpace
/-- Number of quantum edges of `edgeSpaceOfPauliSpace V` equals $\dim_{\mathbb{C}} V$. -/
@[simp, grind =] theorem numQuantumEdges_edgeSpaceOfPauliSpace (V : Submodule ℂ Euc4) :
    numQuantumEdges (edgeSpaceOfPauliSpace V) = Module.finrank ℂ V := by
  rw [numQuantumEdges_def, edgeSpaceOfPauliSpace_def]
  exact LinearEquiv.finrank_map_eq pauliLinearEquiv V
/-- Complex dimension of `pauliSpace S` equals `numQuantumEdges S`. -/
@[simp] theorem finrank_pauliSpace (S : Submodule ℂ (Mat 2)) :
    Module.finrank ℂ (pauliSpace S) = numQuantumEdges S := by
  rw [← numQuantumEdges_edgeSpaceOfPauliSpace, edgeSpaceOfPauliSpace_pauliSpace]
/-- Density matrix of $\tau = 2\mathrm{Tr}$ on $M_2(\mathbb{C})$ is $2 I_2$. -/
@[simp, grind =] theorem densityMatrix_tauM2 :
    densityMatrix tauM2 tauM2_isFaithfulPosFunctional = (2 : ℂ) • (1 : Mat 2) :=
  (eq_densityMatrix_of_traceFunctional_eq tauM2_isFaithfulPosFunctional <|
    LinearMap.ext fun X ↦ by simp [tauM2_eq_two_smul_trace]).symm
private theorem rpow_two_smul_one (t : ℝ) :
    ((2 : ℂ) • (1 : Mat 2)) ^ t = ((2 ^ t : ℝ) : ℂ) • (1 : Mat 2) := by
  let d : Fin 2 → ℝ := fun _ ↦ 2
  have hd : ((2 : ℂ) • (1 : Mat 2)) = Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hrpow := Matrix.rpow_diagonal_ofReal (n := Fin 2) (𝕜 := ℂ) (d := d) (fun _ ↦ by norm_num) t
  change (Matrix.diagonal fun i : Fin 2 ↦ (d i : ℂ)) ^ t =
    Matrix.diagonal fun i : Fin 2 ↦ ((d i ^ t : ℝ) : ℂ) at hrpow
  rw [hd, hrpow]; ext i j; fin_cases i <;> fin_cases j <;> simp [d]
/-- Explicit real power formula for `densityMatrix tauM2`. -/
@[grind =] theorem rpow_densityMatrix_tauM2 (t : ℝ) :
    densityMatrix tauM2 tauM2_isFaithfulPosFunctional ^ t = ((2 ^ t : ℝ) : ℂ) • (1 : Mat 2) := by
  rw [densityMatrix_tauM2, rpow_two_smul_one]
/-- Trace formula for `kmsInvInner tauM2` on $(M_2(\mathbb{C}), \tau)$. -/
@[simp, grind =] theorem kmsInvInner_tauM2_apply (X Y : Mat 2) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional X Y = (1 / 2 : ℂ) * (star X * Y).trace := by
  rw [kmsInvInner_def, rpow_densityMatrix_tauM2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.trace_smul, smul_eq_mul]
  have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hpowC : (((2 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((2 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hpow]; norm_num
  rw [← mul_assoc, hpowC]
/-- `pauliLinearEquiv` is an isometry from `EuclideanSpace ℂ (Fin 4)` onto `kmsInvInner tauM2`. -/
@[grind =] theorem kmsInvInner_tauM2_pauliLinearEquiv (u v : Euc4) :
    kmsInvInner tauM2 tauM2_isFaithfulPosFunctional
        (pauliLinearEquiv u) (pauliLinearEquiv v) = ⟪u, v⟫_ℂ := by
  have hu : pauliLinearEquiv u = ∑ k : Fin 4, u k • pauliMat k := by
    simp [pauliLinearEquiv_apply, Fin.sum_univ_four, add_assoc]
  have hv : pauliLinearEquiv v = ∑ l : Fin 4, v l • pauliMat l := by
    simp [pauliLinearEquiv_apply, Fin.sum_univ_four, add_assoc]
  rw [kmsInvInner_tauM2_apply, hu, hv, star_sum, PiLp.inner_apply]
  simp only [star_smul, star_pauliMat, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, trace_pauliMat_mul_pauliMat, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (by simp)]
  simp only [↓reduceIte, RCLike.inner_apply, Complex.star_def]; ring
/-- Intertwining between `blockDiag1SO3 R` on $\mathbb{C}^4$ and `pauliActionSO3 R` on $M_2$. -/
@[simp, grind =] theorem pauliLinearEquiv_blockDiag1SO3
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Euc4) :
    pauliLinearEquiv (blockDiag1SO3 R v) = pauliActionSO3 R (pauliLinearEquiv v) := by
  rw [pauliLinearEquiv_apply, pauliLinearEquiv_apply, pauliActionSO3_pauliSum]
  have hs : ∀ i : Fin 3, blockDiag1SO3 R v i.succ =
      (R.1 i 0 : ℂ) * v 1 + (R.1 i 1 : ℂ) * v 2 + (R.1 i 2 : ℂ) * v 3 := fun i ↦ by
    rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
    simp [add_assoc]
  change blockDiag1SO3 R v 0 • pauliMat 0 + blockDiag1SO3 R v (0 : Fin 3).succ • pauliMat 1 +
      blockDiag1SO3 R v (1 : Fin 3).succ • pauliMat 2 +
      blockDiag1SO3 R v (2 : Fin 3).succ • pauliMat 3 = _
  rw [blockDiag1SO3_apply_zero, hs 0, hs 1, hs 2]
/-- Two quantum graphs on $(M_2(\mathbb{C}), \tau)$ are isomorphic iff their Pauli spaces are
related by $\mathrm{diag}(1, R)$ for some $R \in \mathrm{SO}(3)$. -/
theorem isIsomorphicEdgeSpace_tauM2_iff (S₁ S₂ : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace tauM2 S₁ S₂ ↔
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (pauliSpace S₁).map (blockDiag1SO3 R).toLinearMap = pauliSpace S₂ := by
  have hcomm : ∀ (g : QuantumSetAut (Mat 2) tauM2) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      (∀ X, g.1 X = pauliActionSO3 R X) →
      ((pauliSpace S₁).map (blockDiag1SO3 R).toLinearMap = pauliSpace S₂ ↔
        S₁.map g.1.toAlgEquiv.toLinearMap = S₂) := fun g R hgR ↦
    map_comap_linearEquiv_eq_iff pauliLinearEquiv (blockDiag1SO3 R).toLinearMap
      g.1.toAlgEquiv.toLinearMap (fun v ↦ (pauliLinearEquiv_blockDiag1SO3 R v).trans (hgR _).symm)
      S₁ S₂
  refine ⟨fun ⟨π, hπ, hmap⟩ ↦ ⟨quantumSetAutTauEquivSO3 ⟨π, hπ⟩,
    (hcomm ⟨π, hπ⟩ _ (quantumSetAutTau_apply ⟨π, hπ⟩)).mpr hmap⟩, fun ⟨R, hmap⟩ ↦ ?_⟩
  let g := quantumSetAutTauEquivSO3.symm R
  exact ⟨g.1, g.2, (hcomm g R (quantumSetAutTauEquivSO3_symm_apply R)).mp hmap⟩
/-- Loopfreeness on $(M_2(\mathbb{C}), \tau)$ iff `pauliSpace S` is orthogonal to `pauliVec1A`. -/
theorem isLoopfreeEdgeSpace_tauM2_iff_pauliSpace (S : Submodule ℂ (Mat 2)) :
    IsLoopfreeEdgeSpace tauM2 tauM2_isFaithfulPosFunctional S ↔
      ∀ v ∈ pauliSpace S, ⟪pauliVec1A, v⟫_ℂ = 0 := by
  rw [isLoopfreeEdgeSpace_iff]; refine ⟨fun h v hv ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [← kmsInvInner_tauM2_pauliLinearEquiv, pauliLinearEquiv_pauliVec1A]
    exact h (pauliLinearEquiv v) hv
  · have h0 := h (pauliLinearEquiv.symm X) (by simpa using hX)
    rwa [← kmsInvInner_tauM2_pauliLinearEquiv, pauliLinearEquiv_pauliVec1A,
      LinearEquiv.apply_symm_apply] at h0
/-- Reflexivity on $M_2(\mathbb{C})$ iff `pauliVec1A ∈ pauliSpace S`. -/
theorem isReflexiveEdgeSpace_iff_pauliVec1A_mem (S : Submodule ℂ (Mat 2)) :
    IsReflexiveEdgeSpace S ↔ pauliVec1A ∈ pauliSpace S := by simp [isReflexiveEdgeSpace_iff]
/-- Adjoint of `pauliLinearEquiv v` equals coordinatewise conjugation in $\mathbb{C}^4$. -/
@[simp, grind =] theorem star_pauliLinearEquiv (v : Euc4) :
    star (pauliLinearEquiv v) = pauliLinearEquiv (WithLp.toLp 2 fun i ↦ star (v i)) := by
  simp [pauliLinearEquiv_apply, star_add, star_smul]
/-- KMS-undirectedness on $M_2(\mathbb{C})$ iff `pauliSpace S` is closed under conjugation. -/
theorem isKMSUndirectedEdgeSpace_iff_pauliSpace_conj (S : Submodule ℂ (Mat 2)) :
    IsKMSUndirectedEdgeSpace S ↔
      ∀ v ∈ pauliSpace S, (WithLp.toLp 2 fun i ↦ star (v i)) ∈ pauliSpace S := by
  rw [isKMSUndirectedEdgeSpace_iff]; refine ⟨fun h v hv ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [mem_pauliSpace_iff, ← star_pauliLinearEquiv]; exact h (pauliLinearEquiv v) hv
  · have hst := h (pauliLinearEquiv.symm X) (by simpa using hX)
    rwa [mem_pauliSpace_iff, ← star_pauliLinearEquiv, LinearEquiv.apply_symm_apply] at hst
end TracialPauliSpace

/-! ### 3. $q$-Adjusted Pauli Spaces of Nontracial Quantum Graphs on $(M_2(\mathbb{C}), \psi_q)$ -/

section NontracialQPauliSpace
private theorem pauliMat_one_two_diag_zero :
    (pauliMat 1 0 0 = 0 ∧ pauliMat 1 1 1 = 0) ∧ (pauliMat 2 0 0 = 0 ∧ pauliMat 2 1 1 = 0) := by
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
    (by simpa using trace_pauliMat 1),
    hpsi (pauliMat 2) (by simpa [Rneg] using pauliActionSO2_pauliSum Rneg 0 0 1 0)
      (by simpa using trace_pauliMat 2)⟩
/-- The $q$-adjusted diagonal Pauli matrix $\sigma_3^{(q)} = \mathrm{diag}(q^{-2}, -1)$. -/
def sigma3Q (q : ℝ) : Mat 2 := Matrix.diagonal ![((q⁻¹ ^ 2 : ℝ) : ℂ), -1]
/-- Definitional formula for `sigma3Q`. -/
theorem sigma3Q_def (q : ℝ) : sigma3Q q = Matrix.diagonal ![((q⁻¹ ^ 2 : ℝ) : ℂ), -1] := by rfl
/-- Entry `(0, 0)` of `sigma3Q q`. -/
@[simp, grind =] theorem sigma3Q_apply_zero_zero (q : ℝ) :
    sigma3Q q 0 0 = ((q⁻¹ ^ 2 : ℝ) : ℂ) := by simp [sigma3Q]
/-- Entry `(1, 1)` of `sigma3Q q`. -/
@[simp, grind =] theorem sigma3Q_apply_one_one (q : ℝ) : sigma3Q q 1 1 = -1 := by simp [sigma3Q]
/-- Entry `(0, 1)` of `sigma3Q q`. -/
@[simp, grind =] theorem sigma3Q_apply_zero_one (q : ℝ) : sigma3Q q 0 1 = 0 := by simp [sigma3Q]
/-- Entry `(1, 0)` of `sigma3Q q`. -/
@[simp, grind =] theorem sigma3Q_apply_one_zero (q : ℝ) : sigma3Q q 1 0 = 0 := by simp [sigma3Q]
/-- $\sigma_3^{(q)}$ is Hermitian for every $q \in \mathbb{R}$. -/
@[simp, grind =] theorem star_sigma3Q (q : ℝ) : star (sigma3Q q) = sigma3Q q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem sigma3Q_eq_pauliSum (q : ℝ) :
    sigma3Q q = pauliCoords (sigma3Q q) 0 • pauliMat 0 +
      pauliCoords (sigma3Q q) 3 • pauliMat 3 := by
  obtain ⟨⟨h100, h111⟩, ⟨h200, h211⟩⟩ := pauliMat_one_two_diag_zero
  have hc1 : pauliCoords (sigma3Q q) 1 = 0 := by
    rw [pauliCoords_def, sigma3Q_def, Matrix.trace_fin_two, Matrix.mul_diagonal]; simp [h100, h111]
  have hc2 : pauliCoords (sigma3Q q) 2 = 0 := by
    rw [pauliCoords_def, sigma3Q_def, Matrix.trace_fin_two, Matrix.mul_diagonal]; simp [h200, h211]
  have hrec := (sum_pauliCoords_smul_pauliMat (sigma3Q q)).symm
  rw [Fin.sum_univ_four, hc1, hc2] at hrec; simpa using hrec
private theorem qPauliSum_eq (q : ℝ) (v₀ v₁ v₂ v₃ : ℂ) :
    v₀ • pauliMat 0 + v₁ • pauliMat 1 + v₂ • pauliMat 2 + v₃ • sigma3Q q =
      (v₀ + pauliCoords (sigma3Q q) 0 * v₃) • pauliMat 0 + v₁ • pauliMat 1 +
        v₂ • pauliMat 2 + (pauliCoords (sigma3Q q) 3 * v₃) • pauliMat 3 := by
  have h3 : v₃ • sigma3Q q = (pauliCoords (sigma3Q q) 0 * v₃) • pauliMat 0 +
      (pauliCoords (sigma3Q q) 3 * v₃) • pauliMat 3 := by
    conv_lhs => rw [sigma3Q_eq_pauliSum q]
    rw [smul_add, smul_smul, smul_smul, mul_comm v₃, mul_comm v₃]
  rw [h3, add_smul]; abel
private theorem pauliCoords_sigma3Q_three_ne_zero {q : ℝ} (hq : 0 < q) :
    pauliCoords (sigma3Q q) 3 ≠ 0 := fun h3 ↦ by
  have hpos : 0 < q⁻¹ ^ 2 := by positivity
  have heq : sigma3Q q = pauliCoords (sigma3Q q) 0 • (1 : Mat 2) := by
    conv_lhs => rw [sigma3Q_eq_pauliSum q]
    rw [h3, zero_smul, add_zero, pauliMat_zero_def]
  have h00 := congrFun (congrFun heq 0) 0; have h11 := congrFun (congrFun heq 1) 1
  simp only [sigma3Q_apply_zero_zero, sigma3Q_apply_one_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  have hre := congrArg Complex.re (h00.trans h11.symm)
  simp only [ofReal_re, neg_re, one_re] at hre; linarith
/-- Linear isomorphism $\mathbb{C}^4 \simeq_{\mathbb{C}} M_2(\mathbb{C})$ in the $q$-adjusted Pauli
basis $v_0 \sigma_0 + v_1 \sigma_1 + v_2 \sigma_2 + v_3 \sigma_3^{(q)}$. -/
def qPauliLinearEquiv {q : ℝ} (hq : 0 < q) : Euc4 ≃ₗ[ℂ] Mat 2 where
  toFun v := v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • sigma3Q q
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' _ _ := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun X := WithLp.toLp 2
    ![pauliCoords X 0 -
        pauliCoords (sigma3Q q) 0 * (pauliCoords (sigma3Q q) 3)⁻¹ * pauliCoords X 3,
      pauliCoords X 1, pauliCoords X 2, (pauliCoords (sigma3Q q) 3)⁻¹ * pauliCoords X 3]
  left_inv v := by
    let c₀ := pauliCoords (sigma3Q q) 0; let c₃ := pauliCoords (sigma3Q q) 3
    have ha₃ : c₃ ≠ 0 := pauliCoords_sigma3Q_three_ne_zero hq
    let M := v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • sigma3Q q
    have hM : M = ∑ l : Fin 4, ![v 0 + c₀ * v 3, v 1, v 2, c₃ * v 3] l • pauliMat l := by
      dsimp only [M, c₀, c₃]; rw [qPauliSum_eq]; simp [Fin.sum_univ_four, add_assoc]
    have hc : ∀ k : Fin 4, pauliCoords M k = ![v 0 + c₀ * v 3, v 1, v 2, c₃ * v 3] k :=
      fun k ↦ by rw [hM, pauliCoords_sum_smul]
    apply WithLp.ofLp_injective 2; ext i
    change (![pauliCoords M 0 - c₀ * c₃⁻¹ * pauliCoords M 3, pauliCoords M 1,
      pauliCoords M 2, c₃⁻¹ * pauliCoords M 3] : Fin 4 → ℂ) i = v.ofLp i
    rw [hc 0, hc 1, hc 2, hc 3]
    match i with
    | 0 => change v 0 + c₀ * v 3 - c₀ * c₃⁻¹ * (c₃ * v 3) = v 0; field_simp [ha₃]; ring
    | 1 | 2 => rfl
    | 3 => change c₃⁻¹ * (c₃ * v 3) = v 3; field_simp [ha₃]
  right_inv X := by
    let c₀ := pauliCoords (sigma3Q q) 0; let c₃ := pauliCoords (sigma3Q q) 3
    have ha₃ : c₃ ≠ 0 := pauliCoords_sigma3Q_three_ne_zero hq
    change (pauliCoords X 0 - c₀ * c₃⁻¹ * pauliCoords X 3) • pauliMat 0 +
      pauliCoords X 1 • pauliMat 1 + pauliCoords X 2 • pauliMat 2 +
      (c₃⁻¹ * pauliCoords X 3) • sigma3Q q = X
    have h0 : pauliCoords X 0 - c₀ * c₃⁻¹ * pauliCoords X 3 +
        c₀ * (c₃⁻¹ * pauliCoords X 3) = pauliCoords X 0 := by ring
    have h3 : c₃ * (c₃⁻¹ * pauliCoords X 3) = pauliCoords X 3 := by field_simp [ha₃]
    rw [qPauliSum_eq, h0, h3]
    simpa [Fin.sum_univ_four, add_assoc] using sum_pauliCoords_smul_pauliMat X
/-- Definitional formula for `qPauliLinearEquiv`. -/
theorem qPauliLinearEquiv_def {q : ℝ} (hq : 0 < q) (v : Euc4) : qPauliLinearEquiv hq v =
    v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • sigma3Q q := by rfl
/-- Application formula for `qPauliLinearEquiv`. -/
theorem qPauliLinearEquiv_apply {q : ℝ} (hq : 0 < q) (v : Euc4) : qPauliLinearEquiv hq v =
    v 0 • pauliMat 0 + v 1 • pauliMat 1 + v 2 • pauliMat 2 + v 3 • sigma3Q q := by rfl
/-- `qPauliLinearEquiv hq` maps `qPauliVec1A` ($e_1$) to $I_2$. -/
@[simp, grind =] theorem qPauliLinearEquiv_qPauliVec1A {q : ℝ} (hq : 0 < q) :
    qPauliLinearEquiv hq qPauliVec1A = (1 : Mat 2) := by
  simp [qPauliLinearEquiv_apply, pauliMat_zero_def]
/-- The **$q$-adjusted Pauli space** $V^{(q)} \subseteq \mathbb{C}^4$ of an edge space $S$. -/
def qPauliSpace {q : ℝ} (hq : 0 < q) (S : Submodule ℂ (Mat 2)) : Submodule ℂ Euc4 :=
  S.comap (qPauliLinearEquiv hq).toLinearMap
/-- Definitional formula for `qPauliSpace`. -/
theorem qPauliSpace_def {q : ℝ} (hq : 0 < q) (S : Submodule ℂ (Mat 2)) :
    qPauliSpace hq S = S.comap (qPauliLinearEquiv hq).toLinearMap := by rfl
/-- Membership characterization for `qPauliSpace`. -/
@[simp, grind =] theorem mem_qPauliSpace_iff {q : ℝ} {hq : 0 < q} {S : Submodule ℂ (Mat 2)}
    {v : Euc4} : v ∈ qPauliSpace hq S ↔ qPauliLinearEquiv hq v ∈ S := Iff.rfl
/-- Edge space $S \subseteq M_2(\mathbb{C})$ reconstructed from its $q$-adjusted Pauli space. -/
def edgeSpaceOfQPauliSpace {q : ℝ} (hq : 0 < q) (V : Submodule ℂ Euc4) : Submodule ℂ (Mat 2) :=
  V.map (qPauliLinearEquiv hq).toLinearMap
/-- Definitional formula for `edgeSpaceOfQPauliSpace`. -/
theorem edgeSpaceOfQPauliSpace_def {q : ℝ} (hq : 0 < q) (V : Submodule ℂ Euc4) :
    edgeSpaceOfQPauliSpace hq V = V.map (qPauliLinearEquiv hq).toLinearMap := by rfl
/-- Membership characterization for `edgeSpaceOfQPauliSpace`. -/
@[simp, grind =] theorem mem_edgeSpaceOfQPauliSpace_iff {q : ℝ} {hq : 0 < q}
    {V : Submodule ℂ Euc4} {X : Mat 2} :
    X ∈ edgeSpaceOfQPauliSpace hq V ↔ (qPauliLinearEquiv hq).symm X ∈ V := by
  rw [edgeSpaceOfQPauliSpace_def, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, hX⟩ ↦ ?_, fun h ↦ ⟨_, h, (qPauliLinearEquiv hq).apply_symm_apply X⟩⟩
  rw [← hX]; exact ((qPauliLinearEquiv hq).symm_apply_apply v).symm ▸ hv
/-- Round-trip identity `qPauliSpace hq (edgeSpaceOfQPauliSpace hq V) = V`. -/
@[simp, grind =] theorem qPauliSpace_edgeSpaceOfQPauliSpace {q : ℝ} (hq : 0 < q)
    (V : Submodule ℂ Euc4) : qPauliSpace hq (edgeSpaceOfQPauliSpace hq V) = V := by ext v; simp
/-- Round-trip identity `edgeSpaceOfQPauliSpace hq (qPauliSpace hq S) = S`. -/
@[simp, grind =] theorem edgeSpaceOfQPauliSpace_qPauliSpace {q : ℝ} (hq : 0 < q)
    (S : Submodule ℂ (Mat 2)) : edgeSpaceOfQPauliSpace hq (qPauliSpace hq S) = S := by ext X; simp
/-- Injectivity of `edgeSpaceOfQPauliSpace hq`. -/
theorem edgeSpaceOfQPauliSpace_injective {q : ℝ} (hq : 0 < q) :
    Function.Injective (edgeSpaceOfQPauliSpace hq) :=
  Function.LeftInverse.injective (qPauliSpace_edgeSpaceOfQPauliSpace hq)
/-- Injectivity of `qPauliSpace hq`. -/
theorem qPauliSpace_injective {q : ℝ} (hq : 0 < q) : Function.Injective (qPauliSpace hq) :=
  Function.LeftInverse.injective (edgeSpaceOfQPauliSpace_qPauliSpace hq)
/-- Number of quantum edges of `edgeSpaceOfQPauliSpace hq V` equals $\dim_{\mathbb{C}} V$. -/
@[simp, grind =] theorem numQuantumEdges_edgeSpaceOfQPauliSpace {q : ℝ} (hq : 0 < q)
    (V : Submodule ℂ Euc4) :
    numQuantumEdges (edgeSpaceOfQPauliSpace hq V) = Module.finrank ℂ V := by
  rw [numQuantumEdges_def, edgeSpaceOfQPauliSpace_def]; exact LinearEquiv.finrank_map_eq _ V
/-- Complex dimension of `qPauliSpace hq S` equals `numQuantumEdges S`. -/
@[simp] theorem finrank_qPauliSpace {q : ℝ} (hq : 0 < q) (S : Submodule ℂ (Mat 2)) :
    Module.finrank ℂ (qPauliSpace hq S) = numQuantumEdges S := by
  rw [← numQuantumEdges_edgeSpaceOfQPauliSpace hq, edgeSpaceOfQPauliSpace_qPauliSpace]
/-- For $q > 0$, the density matrix of `psiQ q` is `densityQ q`. -/
@[simp, grind =] theorem densityMatrix_psiQ {q : ℝ} (hq : 0 < q) :
    densityMatrix (psiQ q) (psiQ_isFaithfulPosFunctional hq) = densityQ q :=
  (eq_densityMatrix_of_traceFunctional_eq (psiQ_isFaithfulPosFunctional hq) (psiQ_def q).symm).symm
/-- Explicit diagonal inverse formula for `densityQ q` ($q > 0$). -/
@[simp, grind =] theorem densityQ_inv {q : ℝ} (hq : 0 < q) :
    (densityQ q)⁻¹ =
      Matrix.diagonal ![((q ^ 2 / (1 + q ^ 2) : ℝ) : ℂ), (((1 + q ^ 2)⁻¹ : ℝ) : ℂ)] := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h1q : ((1 + q ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + q ^ 2).ne'
  let Dinv := Matrix.diagonal ![((q ^ 2 / (1 + q ^ 2) : ℝ) : ℂ), (((1 + q ^ 2)⁻¹ : ℝ) : ℂ)]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (densityQ_posDef hq).isUnit
  have hmul : densityQ q * Dinv = 1 := by
    rw [densityQ_def, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq]
      push_cast; field_simp [hq', h1q]
    · simp
    · simp
    · simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq]
      push_cast; field_simp [h1q]
  calc (densityQ q)⁻¹ = (densityQ q)⁻¹ * (densityQ q * Dinv) := by rw [hmul, mul_one]
    _ = Dinv := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
private theorem densityQ_rpow_eq {q : ℝ} (hq : 0 < q) (t : ℝ) :
    densityQ q ^ t = Matrix.diagonal ![((((1 + q ^ 2) ^ t * q ^ (-(2 * t)) : ℝ)) : ℂ),
        (((1 + q ^ 2) ^ t : ℝ) : ℂ)] := by
  let d : Fin 2 → ℝ := ![(1 + q ^ 2) * q⁻¹ ^ 2, 1 + q ^ 2]
  have hd : densityQ q = Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℂ)) := by
    rw [densityQ_def]; congr 1; ext i; fin_cases i <;> rfl
  have hnn : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> (dsimp [d]; positivity)
  have hrpow := Matrix.rpow_diagonal_ofReal (n := Fin 2) (𝕜 := ℂ) (d := d) hnn t
  change (Matrix.diagonal fun i : Fin 2 ↦ (d i : ℂ)) ^ t =
    Matrix.diagonal fun i : Fin 2 ↦ ((d i ^ t : ℝ) : ℂ) at hrpow
  rw [hd, hrpow]; congr 1; ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, d]; congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast q⁻¹ 2,
      ← Real.rpow_mul (inv_nonneg.mpr hq.le), Real.inv_rpow hq.le,
      ← Real.rpow_neg hq.le, Nat.cast_ofNat]
  · simp [d]
/-- Explicit diagonal formula for `densityQ q ^ (-(1 / 2 : ℝ))` ($q > 0$). -/
@[grind =] theorem densityQ_rpow_neg_half {q : ℝ} (hq : 0 < q) :
    densityQ q ^ (-(1 / 2 : ℝ)) =
      Matrix.diagonal ![(((1 + q ^ 2) ^ (-(1 / 2 : ℝ)) * q : ℝ) : ℂ),
        (((1 + q ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)] := by
  rw [densityQ_rpow_eq hq (-(1 / 2 : ℝ)), show -(2 * -(1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
/-- Explicit diagonal formula for `densityQ q ^ (-(1 / 4 : ℝ))` ($q > 0$). -/
@[grind =] theorem densityQ_rpow_neg_quarter {q : ℝ} (hq : 0 < q) :
    densityQ q ^ (-(1 / 4 : ℝ)) =
      Matrix.diagonal ![(((1 + q ^ 2) ^ (-(1 / 4 : ℝ)) * q ^ (1 / 2 : ℝ) : ℝ) : ℂ),
        (((1 + q ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)] := by
  rw [densityQ_rpow_eq hq (-(1 / 4 : ℝ)), show -(2 * -(1 / 4 : ℝ)) = 1 / 2 by norm_num]
/-- Explicit diagonal formula for `densityQ q ^ (1 / 4 : ℝ)` ($q > 0$). -/
@[grind =] theorem densityQ_rpow_quarter {q : ℝ} (hq : 0 < q) :
    densityQ q ^ (1 / 4 : ℝ) =
      Matrix.diagonal ![(((1 + q ^ 2) ^ (1 / 4 : ℝ) * q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
        (((1 + q ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ)] := by
  rw [densityQ_rpow_eq hq (1 / 4 : ℝ), show -(2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
/-- Simplified conjugation formula for $\rho_q^{-1/4} X \rho_q^{1/4}$ ($q > 0$). -/
theorem densityQ_rpow_neg_quarter_mul_mul_quarter {q : ℝ} (hq : 0 < q) (X : Mat 2) :
    densityQ q ^ (-(1 / 4 : ℝ)) * X * densityQ q ^ (1 / 4 : ℝ) =
      Matrix.diagonal ![((q ^ (1 / 2 : ℝ) : ℝ) : ℂ), 1] * X *
        Matrix.diagonal ![((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), 1] := by
  let a : ℝ := (1 + q ^ 2) ^ (-(1 / 4 : ℝ)); let b : ℝ := (1 + q ^ 2) ^ (1 / 4 : ℝ)
  have habR : a * b = 1 := by
    dsimp only [a, b]
    rw [← Real.rpow_add (by positivity : 0 < 1 + q ^ 2), neg_add_cancel, Real.rpow_zero]
  have hab : (a : ℂ) * (b : ℂ) = 1 := by exact_mod_cast habR
  rw [densityQ_rpow_neg_quarter hq, densityQ_rpow_quarter hq]
  change Matrix.diagonal ![((a * q ^ (1 / 2 : ℝ) : ℝ) : ℂ), (a : ℂ)] * X *
      Matrix.diagonal ![((b * q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ), (b : ℂ)] = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
  · linear_combination ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * X 0 0 * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hab
  · linear_combination ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * X 0 1 * hab
  · linear_combination X 1 0 * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hab
  · linear_combination X 1 1 * hab
/-- Explicit entrywise formula for `kmsInvInner (psiQ q)` ($q > 0$). -/
theorem kmsInvInner_psiQ_apply {q : ℝ} (hq : 0 < q) (X Y : Mat 2) :
    kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq) X Y =
      (((1 + q ^ 2)⁻¹ : ℝ) : ℂ) * (((q ^ 2 : ℝ) : ℂ) * (star (X 0 0) * Y 0 0) +
        (q : ℂ) * (star (X 0 1) * Y 0 1 + star (X 1 0) * Y 1 0) + star (X 1 1) * Y 1 1) := by
  let c : ℝ := (1 + q ^ 2) ^ (-(1 / 2 : ℝ))
  have hsqR : c * c = (1 + q ^ 2)⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_add (by positivity : 0 < 1 + q ^ 2),
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hsq : (c : ℂ) * (c : ℂ) = (((1 + q ^ 2)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsqR
  have hq2 : ((q ^ 2 : ℝ) : ℂ) = (q : ℂ) ^ 2 := by push_cast; rfl
  rw [kmsInvInner_def, densityMatrix_psiQ hq, densityQ_rpow_neg_half hq, hq2]
  change (star X * Matrix.diagonal ![((c * q : ℝ) : ℂ), (c : ℂ)] * Y *
      Matrix.diagonal ![((c * q : ℝ) : ℂ), (c : ℂ)]).trace = _
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, star_eq_conjTranspose,
    conjTranspose_apply, Complex.ofReal_mul]
  linear_combination (((q : ℂ) ^ 2 * (star (X 0 0) * Y 0 0) +
    (q : ℂ) * (star (X 0 1) * Y 0 1 + star (X 1 0) * Y 1 0) + star (X 1 1) * Y 1 1)) * hsq
/-- Intertwining between `blockDiag1SO21 R` and `pauliActionSO2 R` via `pauliLinearEquiv`. -/
@[simp, grind =] theorem pauliLinearEquiv_blockDiag1SO21
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : Euc4) :
    pauliLinearEquiv (blockDiag1SO21 R v) = pauliActionSO2 R (pauliLinearEquiv v) := by
  simp [pauliLinearEquiv_apply, pauliActionSO2_pauliSum]
/-- Intertwining between `blockDiag1SO21 R` and `pauliActionSO2 R` via `qPauliLinearEquiv hq0`. -/
@[simp, grind =] theorem qPauliLinearEquiv_blockDiag1SO21 {q : ℝ} (hq0 : 0 < q)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : Euc4) :
    qPauliLinearEquiv hq0 (blockDiag1SO21 R v) = pauliActionSO2 R (qPauliLinearEquiv hq0 v) := by
  rw [qPauliLinearEquiv_apply, qPauliLinearEquiv_apply, qPauliSum_eq, qPauliSum_eq,
    pauliActionSO2_pauliSum]; simp
/-- Two quantum graphs on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) are isomorphic iff their
$q$-adjusted Pauli spaces are related by $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$). -/
theorem isIsomorphicEdgeSpace_psiQ_iff_qPauliSpace {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S₁ S₂ : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace (psiQ q) S₁ S₂ ↔ ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (qPauliSpace hq0 S₁).map (blockDiag1SO21 R).toLinearMap = qPauliSpace hq0 S₂ := by
  have hcomm : ∀ (g : QuantumSetAut (Mat 2) (psiQ q))
      (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ), (∀ X, g.1 X = pauliActionSO2 R X) →
      ((qPauliSpace hq0 S₁).map (blockDiag1SO21 R).toLinearMap = qPauliSpace hq0 S₂ ↔
        S₁.map g.1.toAlgEquiv.toLinearMap = S₂) := fun g R hgR ↦
    map_comap_linearEquiv_eq_iff (qPauliLinearEquiv hq0) (blockDiag1SO21 R).toLinearMap
      g.1.toAlgEquiv.toLinearMap
      (fun v ↦ (qPauliLinearEquiv_blockDiag1SO21 hq0 R v).trans (hgR _).symm) S₁ S₂
  refine ⟨fun ⟨π, hπ, hmap⟩ ↦ ⟨quantumSetAutPsiQEquivSO2 hq0 hq1 ⟨π, hπ⟩,
    (hcomm ⟨π, hπ⟩ _ (quantumSetAutPsiQ_apply hq0 hq1 ⟨π, hπ⟩)).mpr hmap⟩, fun ⟨R, hmap⟩ ↦ ?_⟩
  let g := (quantumSetAutPsiQEquivSO2 hq0 hq1).symm R
  exact ⟨g.1, g.2, (hcomm g R (quantumSetAutPsiQEquivSO2_symm_apply hq0 hq1 R)).mp hmap⟩
/-- Two quantum graphs on $(M_2(\mathbb{C}), \psi_q)$ ($q \in (0, 1)$) are isomorphic iff their
standard Pauli spaces are related by $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$). -/
theorem isIsomorphicEdgeSpace_psiQ_iff_pauliSpace {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (S₁ S₂ : Submodule ℂ (Mat 2)) :
    IsIsomorphicEdgeSpace (psiQ q) S₁ S₂ ↔ ∃ R : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (pauliSpace S₁).map (blockDiag1SO21 R).toLinearMap = pauliSpace S₂ := by
  have hcomm : ∀ (g : QuantumSetAut (Mat 2) (psiQ q))
      (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ), (∀ X, g.1 X = pauliActionSO2 R X) →
      ((pauliSpace S₁).map (blockDiag1SO21 R).toLinearMap = pauliSpace S₂ ↔
        S₁.map g.1.toAlgEquiv.toLinearMap = S₂) := fun g R hgR ↦
    map_comap_linearEquiv_eq_iff pauliLinearEquiv (blockDiag1SO21 R).toLinearMap
      g.1.toAlgEquiv.toLinearMap (fun v ↦ (pauliLinearEquiv_blockDiag1SO21 R v).trans (hgR _).symm)
      S₁ S₂
  refine ⟨fun ⟨π, hπ, hmap⟩ ↦ ⟨quantumSetAutPsiQEquivSO2 hq0 hq1 ⟨π, hπ⟩,
    (hcomm ⟨π, hπ⟩ _ (quantumSetAutPsiQ_apply hq0 hq1 ⟨π, hπ⟩)).mpr hmap⟩, fun ⟨R, hmap⟩ ↦ ?_⟩
  let g := (quantumSetAutPsiQEquivSO2 hq0 hq1).symm R
  exact ⟨g.1, g.2, (hcomm g R (quantumSetAutPsiQEquivSO2_symm_apply hq0 hq1 R)).mp hmap⟩
/-- Pairing with $I_2$ under `kmsInvInner (psiQ q)` extracts the $e_1$-component of a $q$-adjusted
Pauli vector. -/
@[simp, grind =] theorem kmsInvInner_psiQ_one_left_qPauliLinearEquiv {q : ℝ} (hq0 : 0 < q)
    (v : Euc4) :
    kmsInvInner (psiQ q) (psiQ_isFaithfulPosFunctional hq0) 1 (qPauliLinearEquiv hq0 v) =
      ⟪qPauliVec1A, v⟫_ℂ := by
  obtain ⟨⟨h100, h111⟩, ⟨h200, h211⟩⟩ := pauliMat_one_two_diag_zero
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : ((1 + q ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + q ^ 2).ne'
  rw [kmsInvInner_one_left, densityMatrix_psiQ hq0, densityQ_inv hq0, inner_qPauliVec1A_right,
    qPauliLinearEquiv_apply, pauliMat_zero_def]
  simp only [Matrix.trace_fin_two, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, sigma3Q_apply_zero_zero, sigma3Q_apply_one_one, h100, h111, h200, h211,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, mul_neg]
  push_cast; field_simp [hq', h1q]; ring
/-- Loopfreeness on $(M_2(\mathbb{C}), \psi_q)$ ($q > 0$) iff `qPauliSpace hq0 S` is orthogonal to
`qPauliVec1A`. -/
theorem isLoopfreeEdgeSpace_psiQ_iff_qPauliSpace {q : ℝ} (hq0 : 0 < q) (S : Submodule ℂ (Mat 2)) :
    IsLoopfreeEdgeSpace (psiQ q) (psiQ_isFaithfulPosFunctional hq0) S ↔
      ∀ v ∈ qPauliSpace hq0 S, ⟪qPauliVec1A, v⟫_ℂ = 0 := by
  rw [isLoopfreeEdgeSpace_iff]; refine ⟨fun h v hv ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [← kmsInvInner_psiQ_one_left_qPauliLinearEquiv hq0]; exact h (qPauliLinearEquiv hq0 v) hv
  · have h0 := h ((qPauliLinearEquiv hq0).symm X) (by simpa using hX)
    rwa [← kmsInvInner_psiQ_one_left_qPauliLinearEquiv hq0, LinearEquiv.apply_symm_apply] at h0
/-- Reflexivity on $M_2(\mathbb{C})$ iff `qPauliVec1A ∈ qPauliSpace hq0 S`. -/
theorem isReflexiveEdgeSpace_iff_qPauliVec1A_mem {q : ℝ} (hq0 : 0 < q) (S : Submodule ℂ (Mat 2)) :
    IsReflexiveEdgeSpace S ↔ qPauliVec1A ∈ qPauliSpace hq0 S := by simp [isReflexiveEdgeSpace_iff]
/-- Adjoint of `qPauliLinearEquiv hq0 v` equals coordinatewise conjugation in $\mathbb{C}^4$. -/
@[simp, grind =] theorem star_qPauliLinearEquiv {q : ℝ} (hq0 : 0 < q) (v : Euc4) :
    star (qPauliLinearEquiv hq0 v) = qPauliLinearEquiv hq0 (WithLp.toLp 2 fun i ↦ star (v i)) := by
  simp [qPauliLinearEquiv_apply, star_add, star_smul]
/-- KMS-undirectedness on $M_2(\mathbb{C})$ iff `qPauliSpace hq0 S` is closed under conjugation. -/
theorem isKMSUndirectedEdgeSpace_iff_qPauliSpace_conj {q : ℝ} (hq0 : 0 < q)
    (S : Submodule ℂ (Mat 2)) :
    IsKMSUndirectedEdgeSpace S ↔
      ∀ v ∈ qPauliSpace hq0 S, (WithLp.toLp 2 fun i ↦ star (v i)) ∈ qPauliSpace hq0 S := by
  rw [isKMSUndirectedEdgeSpace_iff]; refine ⟨fun h v hv ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [mem_qPauliSpace_iff, ← star_qPauliLinearEquiv hq0]; exact h (qPauliLinearEquiv hq0 v) hv
  · have hst := h ((qPauliLinearEquiv hq0).symm X) (by simpa using hX)
    rwa [mem_qPauliSpace_iff, ← star_qPauliLinearEquiv hq0, LinearEquiv.apply_symm_apply] at hst
end NontracialQPauliSpace

/-! ### 4. Complements and Loopfree Complements of Quantum Graphs on $(M_n(\mathbb{C}), \psi)$ -/

section Complements
private theorem rpow_densityMatrix_mul_neg {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (t : ℝ) :
    densityMatrix ψ hψ ^ t * densityMatrix ψ hψ ^ (-t) = 1 := by
  have hρ := densityMatrix_posDef ψ hψ
  rw [← CFC.rpow_add hρ.isUnit, add_neg_cancel, CFC.rpow_zero _ hρ.posSemidef.nonneg]
private theorem rpow_conj_cancel {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (t : ℝ) (M : Mat n) :
    densityMatrix ψ hψ ^ t * (densityMatrix ψ hψ ^ (-t) * M * densityMatrix ψ hψ ^ (-t)) *
      densityMatrix ψ hψ ^ t = M := by
  have h1 := rpow_densityMatrix_mul_neg ψ hψ t
  have h2 : densityMatrix ψ hψ ^ (-t) * densityMatrix ψ hψ ^ t = 1 := by
    simpa using rpow_densityMatrix_mul_neg ψ hψ (-t)
  calc _ = (densityMatrix ψ hψ ^ t * densityMatrix ψ hψ ^ (-t)) * M *
      (densityMatrix ψ hψ ^ (-t) * densityMatrix ψ hψ ^ t) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, one_mul, mul_one]
private def kmsInvWeightEquiv {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) :
    Mat n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun X := WithLp.toLp 2 fun pq : Fin n × Fin n ↦
    (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X * densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) pq.1 pq.2
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext pq; simp [mul_add, add_mul]
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext pq; simp
  invFun u := densityMatrix ψ hψ ^ (1 / 4 : ℝ) *
    (Matrix.of fun p q ↦ u.ofLp (p, q)) * densityMatrix ψ hψ ^ (1 / 4 : ℝ)
  left_inv X := rpow_conj_cancel ψ hψ (1 / 4 : ℝ) X
  right_inv u := by
    apply WithLp.ofLp_injective 2; ext ⟨p, q⟩
    have hM := rpow_conj_cancel ψ hψ (-(1 / 4 : ℝ)) (Matrix.of fun i j ↦ u.ofLp (i, j))
    rw [neg_neg] at hM; exact congrFun (congrFun hM p) q
private theorem inner_kmsInvWeightEquiv {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (X Y : Mat n) :
    ⟪kmsInvWeightEquiv ψ hψ X, kmsInvWeightEquiv ψ hψ Y⟫_ℂ = kmsInvInner ψ hψ X Y := by
  let ρ := densityMatrix ψ hψ; have hρ := densityMatrix_posDef ψ hψ; let c := ρ ^ (-(1 / 4 : ℝ))
  have hc_star : star c = c := (hρ.rpow_posDef (-(1 / 4 : ℝ))).isHermitian.eq
  have hc_sq : c * c = ρ ^ (-(1 / 2 : ℝ)) := by
    dsimp only [c, ρ]; rw [← CFC.rpow_add hρ.isUnit]; norm_num
  let U := c * X * c; let V := c * Y * c
  have htr : ⟪kmsInvWeightEquiv ψ hψ X, kmsInvWeightEquiv ψ hψ Y⟫_ℂ = (star U * V).trace := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [kmsInvWeightEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, ← Complex.star_def, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, U, V, c, ρ]
    exact Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hstarU : star U = c * star X * c := by
    dsimp only [U]; rw [star_mul, star_mul, hc_star, Matrix.mul_assoc]
  rw [htr, kmsInvInner_def]
  calc (star U * V).trace
      = (c * (star X * (c * c) * Y * c)).trace := by rw [hstarU]; simp only [V, Matrix.mul_assoc]
    _ = (star X * (c * c) * Y * (c * c)).trace := by
        rw [Matrix.trace_mul_comm c]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc_sq]
/-- Every quantum edge space on $M_n(\mathbb{C})$ has at most $n^2$ quantum edges. -/
theorem numQuantumEdges_le_mul_self {n : ℕ} (S : Submodule ℂ (Mat n)) :
    numQuantumEdges S ≤ n * n := by
  rw [numQuantumEdges_def]
  exact (Submodule.finrank_le S).trans
    (by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one])

section ComplementDefsAndProps
variable {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
/-- Orthogonal complement $S^\perp \subseteq M_n(\mathbb{C})$ with respect to `kmsInvInner ψ hψ`. -/
def complementEdgeSpace (S : Submodule ℂ (Mat n)) : Submodule ℂ (Mat n) where
  carrier := {Y | ∀ X ∈ S, kmsInvInner ψ hψ X Y = 0}
  add_mem' {Y₁ Y₂} h₁ h₂ X hX := by rw [kmsInvInner_add_right, h₁ X hX, h₂ X hX, add_zero]
  zero_mem' X _ := kmsInvInner_zero_right ψ hψ X
  smul_mem' c {Y} hY X hX := by rw [kmsInvInner_smul_right, hY X hX, mul_zero]
/-- Definitional formula for `complementEdgeSpace`. -/
theorem complementEdgeSpace_def (S : Submodule ℂ (Mat n)) :
    (complementEdgeSpace ψ hψ S : Set (Mat n)) = {Y | ∀ X ∈ S, kmsInvInner ψ hψ X Y = 0} := by rfl
/-- Membership characterization for `complementEdgeSpace`. -/
@[simp, grind =] theorem mem_complementEdgeSpace_iff {S : Submodule ℂ (Mat n)} {Y : Mat n} :
    Y ∈ complementEdgeSpace ψ hψ S ↔ ∀ X ∈ S, kmsInvInner ψ hψ X Y = 0 := Iff.rfl
private theorem map_kmsInvWeightEquiv_complementEdgeSpace (S : Submodule ℂ (Mat n)) :
    (complementEdgeSpace ψ hψ S).map (kmsInvWeightEquiv ψ hψ).toLinearMap =
      (S.map (kmsInvWeightEquiv ψ hψ).toLinearMap)ᗮ := by
  let φ := kmsInvWeightEquiv ψ hψ; ext u; rw [Submodule.mem_map, Submodule.mem_orthogonal]
  refine ⟨?_, fun hu ↦ ⟨φ.symm u, fun X hX ↦ ?_, φ.apply_symm_apply u⟩⟩
  · rintro ⟨Y, hY, rfl⟩ _ ⟨X, hX, rfl⟩
    simp only [LinearEquiv.coe_coe]; rw [inner_kmsInvWeightEquiv]; exact hY X hX
  · rw [← inner_kmsInvWeightEquiv, φ.apply_symm_apply]
    exact hu (φ X) (Submodule.mem_map_of_mem hX)
/-- Double-complement involution $(S^\perp)^\perp = S$ on $M_n(\mathbb{C})$. -/
@[simp, grind =] theorem complementEdgeSpace_complementEdgeSpace (S : Submodule ℂ (Mat n)) :
    complementEdgeSpace ψ hψ (complementEdgeSpace ψ hψ S) = S := by
  apply Submodule.map_injective_of_injective (kmsInvWeightEquiv ψ hψ).injective
  rw [map_kmsInvWeightEquiv_complementEdgeSpace, map_kmsInvWeightEquiv_complementEdgeSpace,
    Submodule.orthogonal_orthogonal]
/-- Injectivity of `complementEdgeSpace ψ hψ`. -/
theorem complementEdgeSpace_injective : Function.Injective (complementEdgeSpace ψ hψ) :=
  Function.LeftInverse.injective (complementEdgeSpace_complementEdgeSpace ψ hψ)
/-- Dimension identity $\dim_{\mathbb{C}} S + \dim_{\mathbb{C}} S^\perp = n^2$. -/
theorem numQuantumEdges_add_complementEdgeSpace (S : Submodule ℂ (Mat n)) :
    numQuantumEdges S + numQuantumEdges (complementEdgeSpace ψ hψ S) = n * n := by
  let φ := kmsInvWeightEquiv ψ hψ; let W := S.map φ.toLinearMap
  have h1 : numQuantumEdges S = Module.finrank ℂ W := by
    rw [numQuantumEdges_def]; exact (LinearEquiv.finrank_map_eq φ S).symm
  have h2 : numQuantumEdges (complementEdgeSpace ψ hψ S) = Module.finrank ℂ Wᗮ := by
    rw [numQuantumEdges_def, ← LinearEquiv.finrank_map_eq φ,
      map_kmsInvWeightEquiv_complementEdgeSpace]
  rw [h1, h2, Submodule.finrank_add_finrank_orthogonal W, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin]
/-- Number of quantum edges of $S^\perp$ equals $n^2 - \dim_{\mathbb{C}} S$. -/
@[simp, grind =] theorem numQuantumEdges_complementEdgeSpace (S : Submodule ℂ (Mat n)) :
    numQuantumEdges (complementEdgeSpace ψ hψ S) = n * n - numQuantumEdges S := by
  have h := numQuantumEdges_add_complementEdgeSpace ψ hψ S; omega
/-- Orthogonal direct sum decomposition $S \oplus S^\perp = M_n(\mathbb{C})$. -/
theorem sup_complementEdgeSpace_eq_top (S : Submodule ℂ (Mat n)) :
    S ⊔ complementEdgeSpace ψ hψ S = ⊤ := by
  have hdisj : Disjoint S (complementEdgeSpace ψ hψ S) :=
    Submodule.disjoint_def.mpr fun X hXS hXC ↦ (kmsInvInner_self_eq_zero_iff ψ hψ).mp (hXC X hXS)
  apply Submodule.eq_top_of_finrank_eq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (complementEdgeSpace ψ hψ S)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup; simp_rw [← numQuantumEdges_def] at hsup
  rw [numQuantumEdges_add_complementEdgeSpace ψ hψ S, numQuantumEdges_def] at hsup
  rw [hsup, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
/-- $S^\perp$ is reflexive if and only if $S$ is loopfree. -/
@[grind =] theorem isReflexiveEdgeSpace_complementEdgeSpace_iff (S : Submodule ℂ (Mat n)) :
    IsReflexiveEdgeSpace (complementEdgeSpace ψ hψ S) ↔ IsLoopfreeEdgeSpace ψ hψ S := by
  rw [isReflexiveEdgeSpace_iff, mem_complementEdgeSpace_iff, isLoopfreeEdgeSpace_iff_right]
/-- $S^\perp$ is loopfree if and only if $S$ is reflexive. -/
@[grind =] theorem isLoopfreeEdgeSpace_complementEdgeSpace_iff (S : Submodule ℂ (Mat n)) :
    IsLoopfreeEdgeSpace ψ hψ (complementEdgeSpace ψ hψ S) ↔ IsReflexiveEdgeSpace S := by
  rw [← isReflexiveEdgeSpace_complementEdgeSpace_iff ψ hψ, complementEdgeSpace_complementEdgeSpace]
/-- Quantum adjacency matrix of $S^\perp$ equals $J - A_S$. -/
theorem edgeSpaceToAdjMatrix_complementEdgeSpace (S : Submodule ℂ (Mat n)) :
    edgeSpaceToAdjMatrix ψ hψ (complementEdgeSpace ψ hψ S) =
      edgeSpaceToAdjMatrix ψ hψ (completeEdgeSpace n) - edgeSpaceToAdjMatrix ψ hψ S := by
  obtain ⟨X, hONB_S, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  obtain ⟨Y, hONB_C, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ (complementEdgeSpace ψ hψ S)
  have hONB_top : IsKMSInvONB ψ hψ (completeEdgeSpace n) (Sum.elim X Y) := by
    rw [isKMSInvONB_def] at hONB_S hONB_C ⊢
    refine ⟨fun _ ↦ by rw [completeEdgeSpace_def]; exact Submodule.mem_top, fun a b ↦ ?_, ?_⟩
    · rcases a with i | j <;> rcases b with i' | j'
      · simpa using hONB_S.2.1 i i'
      · simpa using (hONB_C.1 j') (X i) (hONB_S.1 i)
      · have h0 : kmsInvInner ψ hψ (X i') (Y j) = 0 := (hONB_C.1 j) (X i') (hONB_S.1 i')
        simpa using (kmsInvInner_conj_symm ψ hψ (X i') (Y j)).symm.trans (by simp [h0])
      · simpa using hONB_C.2.1 j j'
    · rw [Set.Sum.elim_range, Submodule.span_union, hONB_S.2.2, hONB_C.2.2,
        sup_complementEdgeSpace_eq_top ψ hψ S, completeEdgeSpace_def]
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.sub_apply, edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB_top z,
    edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB_S z,
    edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB_C z, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left]
/-- **Loopfree complement** $S' = S^\perp \cap (\mathbb{C} I_n)^\perp \subseteq M_n(\mathbb{C})$. -/
def loopfreeComplementEdgeSpace (S : Submodule ℂ (Mat n)) : Submodule ℂ (Mat n) :=
  complementEdgeSpace ψ hψ S ⊓ complementEdgeSpace ψ hψ (trivialEdgeSpace n)
/-- Definitional formula for `loopfreeComplementEdgeSpace`. -/
theorem loopfreeComplementEdgeSpace_def (S : Submodule ℂ (Mat n)) :
    loopfreeComplementEdgeSpace ψ hψ S =
      complementEdgeSpace ψ hψ S ⊓ complementEdgeSpace ψ hψ (trivialEdgeSpace n) := by rfl
/-- Membership characterization for `loopfreeComplementEdgeSpace`. -/
@[simp, grind =] theorem mem_loopfreeComplementEdgeSpace_iff
    {S : Submodule ℂ (Mat n)} {Y : Mat n} :
    Y ∈ loopfreeComplementEdgeSpace ψ hψ S ↔
      (∀ X ∈ S, kmsInvInner ψ hψ X Y = 0) ∧ kmsInvInner ψ hψ 1 Y = 0 := by
  rw [loopfreeComplementEdgeSpace_def, Submodule.mem_inf, mem_complementEdgeSpace_iff,
    mem_complementEdgeSpace_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h 1 ?_, fun h Z hZ ↦ ?_⟩
  · rw [trivialEdgeSpace_def]; exact Submodule.mem_span_singleton_self _
  · rw [trivialEdgeSpace_def, Submodule.mem_span_singleton] at hZ
    obtain ⟨c, rfl⟩ := hZ; rw [kmsInvInner_smul_left, h, mul_zero]
/-- `loopfreeComplementEdgeSpace ψ hψ S` is always loopfree. -/
theorem isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace (S : Submodule ℂ (Mat n)) :
    IsLoopfreeEdgeSpace ψ hψ (loopfreeComplementEdgeSpace ψ hψ S) := by
  rw [isLoopfreeEdgeSpace_iff]
  exact fun _ hY ↦ ((mem_loopfreeComplementEdgeSpace_iff ψ hψ).mp hY).2
/-- `kmsInvInner` orthogonality between `loopfreeComplementEdgeSpace` and `trivialEdgeSpace`. -/
theorem kmsInvInner_eq_zero_of_mem_loopfreeComplementEdgeSpace_of_mem_trivial
    {S : Submodule ℂ (Mat n)} {Y Z : Mat n}
    (hY : Y ∈ loopfreeComplementEdgeSpace ψ hψ S) (hZ : Z ∈ trivialEdgeSpace n) :
    kmsInvInner ψ hψ Y Z = 0 := by
  rw [← kmsInvInner_conj_symm ψ hψ Z Y, hY.2 Z hZ, star_zero]
/-- `loopfreeComplementEdgeSpace ψ hψ S` and `trivialEdgeSpace n` intersect trivially. -/
theorem disjoint_loopfreeComplementEdgeSpace_trivial (S : Submodule ℂ (Mat n)) :
    Disjoint (loopfreeComplementEdgeSpace ψ hψ S) (trivialEdgeSpace n) :=
  Submodule.disjoint_def.mpr fun _ hX1 hX2 ↦ (kmsInvInner_self_eq_zero_iff ψ hψ).mp
    (kmsInvInner_eq_zero_of_mem_loopfreeComplementEdgeSpace_of_mem_trivial ψ hψ hX1 hX2)
/-- Orthogonal decomposition $S^\perp = S' \oplus \mathbb{C} I_n$ for loopfree $S$ ($n \ge 1$). -/
theorem complementEdgeSpace_eq_sup_trivial [NeZero n]
    {S : Submodule ℂ (Mat n)} (hS : IsLoopfreeEdgeSpace ψ hψ S) :
    complementEdgeSpace ψ hψ S = loopfreeComplementEdgeSpace ψ hψ S ⊔ trivialEdgeSpace n := by
  have h1mem : (1 : Mat n) ∈ complementEdgeSpace ψ hψ S :=
    isReflexiveEdgeSpace_iff.mp ((isReflexiveEdgeSpace_complementEdgeSpace_iff ψ hψ S).mpr hS)
  have htriv_le : trivialEdgeSpace n ≤ complementEdgeSpace ψ hψ S := by
    rw [trivialEdgeSpace_def, Submodule.span_singleton_le_iff_mem]; exact h1mem
  refine le_antisymm (fun Z hZ ↦ ?_) (sup_le inf_le_left htriv_le)
  have h1ne : kmsInvInner ψ hψ 1 1 ≠ 0 :=
    (kmsInvInner_self_eq_zero_iff ψ hψ).not.mpr (one_ne_zero : (1 : Mat n) ≠ 0)
  let α : ℂ := kmsInvInner ψ hψ 1 Z / kmsInvInner ψ hψ 1 1
  have hsub : Z - α • 1 ∈ loopfreeComplementEdgeSpace ψ hψ S := by
    rw [mem_loopfreeComplementEdgeSpace_iff]
    refine ⟨(mem_complementEdgeSpace_iff ψ hψ).mp <|
      (complementEdgeSpace ψ hψ S).sub_mem hZ ((complementEdgeSpace ψ hψ S).smul_mem α h1mem), ?_⟩
    rw [kmsInvInner_sub_right, kmsInvInner_smul_right, div_mul_cancel₀ _ h1ne, sub_self]
  have hsmul : α • (1 : Mat n) ∈ trivialEdgeSpace n := by
    rw [trivialEdgeSpace_def, Submodule.mem_span_singleton]; exact ⟨α, rfl⟩
  simpa using Submodule.add_mem_sup hsub hsmul
private theorem complementEdgeSpace_sup (S T : Submodule ℂ (Mat n)) :
    complementEdgeSpace ψ hψ (S ⊔ T) =
      complementEdgeSpace ψ hψ S ⊓ complementEdgeSpace ψ hψ T := by
  ext Y; simp only [Submodule.mem_inf, mem_complementEdgeSpace_iff]
  refine ⟨fun h ↦ ⟨fun X hX ↦ h X (Submodule.mem_sup_left hX),
    fun X hX ↦ h X (Submodule.mem_sup_right hX)⟩, fun ⟨h1, h2⟩ X hX ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hX
  rw [kmsInvInner_add_left, h1 x hx, h2 y hy, add_zero]
/-- Double-loopfree-complement involution $(S')' = S$ for loopfree $S$ ($n \ge 1$). -/
@[grind =] theorem loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace [NeZero n]
    {S : Submodule ℂ (Mat n)} (hS : IsLoopfreeEdgeSpace ψ hψ S) :
    loopfreeComplementEdgeSpace ψ hψ (loopfreeComplementEdgeSpace ψ hψ S) = S := by
  have hdecomp := congrArg (complementEdgeSpace ψ hψ) (complementEdgeSpace_eq_sup_trivial ψ hψ hS)
  rw [complementEdgeSpace_complementEdgeSpace, complementEdgeSpace_sup,
    ← loopfreeComplementEdgeSpace_def] at hdecomp; exact hdecomp.symm
private theorem numQuantumEdges_add_loopfreeComplementEdgeSpace [NeZero n]
    {S : Submodule ℂ (Mat n)} (hS : IsLoopfreeEdgeSpace ψ hψ S) :
    numQuantumEdges S + numQuantumEdges (loopfreeComplementEdgeSpace ψ hψ S) + 1 = n * n := by
  have hsum := numQuantumEdges_add_complementEdgeSpace ψ hψ S
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (loopfreeComplementEdgeSpace ψ hψ S) (trivialEdgeSpace n)
  rw [(disjoint_loopfreeComplementEdgeSpace_trivial ψ hψ S).eq_bot, finrank_bot, add_zero,
    ← complementEdgeSpace_eq_sup_trivial ψ hψ hS] at hsup
  simp_rw [← numQuantumEdges_def] at hsup; rw [numQuantumEdges_trivialEdgeSpace n] at hsup; omega
/-- Every loopfree edge space on $M_n(\mathbb{C})$ ($n \ge 1$) has at most $n^2 - 1$ edges. -/
theorem numQuantumEdges_le_pred_mul_self_of_isLoopfree [NeZero n]
    {S : Submodule ℂ (Mat n)} (hS : IsLoopfreeEdgeSpace ψ hψ S) :
    numQuantumEdges S ≤ n * n - 1 := by
  have h := numQuantumEdges_add_loopfreeComplementEdgeSpace ψ hψ hS; omega
/-- Number of quantum edges of $S'$ equals $n^2 - \dim_{\mathbb{C}} S - 1$ for loopfree $S$. -/
@[grind =] theorem numQuantumEdges_loopfreeComplementEdgeSpace [NeZero n]
    {S : Submodule ℂ (Mat n)} (hS : IsLoopfreeEdgeSpace ψ hψ S) :
    numQuantumEdges (loopfreeComplementEdgeSpace ψ hψ S) = n * n - numQuantumEdges S - 1 := by
  have h := numQuantumEdges_add_loopfreeComplementEdgeSpace ψ hψ hS; omega
/-- KMS-undirectedness is preserved under `complementEdgeSpace`. -/
@[grind =] theorem isKMSUndirectedEdgeSpace_complementEdgeSpace_iff
    (S : Submodule ℂ (Mat n)) :
    IsKMSUndirectedEdgeSpace (complementEdgeSpace ψ hψ S) ↔ IsKMSUndirectedEdgeSpace S := by
  have hfwd : ∀ T : Submodule ℂ (Mat n),
      IsKMSUndirectedEdgeSpace T → IsKMSUndirectedEdgeSpace (complementEdgeSpace ψ hψ T) := by
    intro T hT; rw [isKMSUndirectedEdgeSpace_iff] at hT ⊢
    intro Y hY; rw [mem_complementEdgeSpace_iff] at hY ⊢; intro X hX
    have h1 : kmsInvInner ψ hψ (star X) Y = 0 := hY (star X) (hT X hX)
    calc kmsInvInner ψ hψ X (star Y)
        = kmsInvInner ψ hψ (star (star X)) (star Y) := by rw [star_star]
      _ = kmsInvInner ψ hψ Y (star X) := kmsInvInner_star_star ψ hψ (star X) Y
      _ = star (kmsInvInner ψ hψ (star X) Y) := (kmsInvInner_conj_symm ψ hψ (star X) Y).symm
      _ = 0 := by rw [h1, star_zero]
  exact ⟨fun h ↦ complementEdgeSpace_complementEdgeSpace ψ hψ S ▸ hfwd _ h, hfwd S⟩
end ComplementDefsAndProps

section ComplementIsoCorrespondences
private theorem map_complementEdgeSpace_of_isQuantumSetIso {n : ℕ} [NeZero n]
    {ψ ψ' : Mat n →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S : Submodule ℂ (Mat n)) {π : Mat n ≃⋆ₐ[ℂ] Mat n} (hπ : IsQuantumSetIso ψ ψ' π) :
    (complementEdgeSpace ψ hψ S).map π.toAlgEquiv.toLinearMap =
      complementEdgeSpace ψ' hψ' (S.map π.toAlgEquiv.toLinearMap) := by
  ext Y; rw [Submodule.mem_map, mem_complementEdgeSpace_iff]; constructor
  · rintro ⟨Z, hZ, rfl⟩ _ ⟨X, hX, rfl⟩
    simp only [AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]
    rw [kmsInvInner_map_of_isQuantumSetIso hψ hψ' hπ]; exact hZ X hX
  · intro hY; refine ⟨π.symm Y, fun X hX ↦ ?_, π.apply_symm_apply Y⟩
    rw [← kmsInvInner_map_of_isQuantumSetIso hψ hψ' hπ, π.apply_symm_apply]
    exact hY (π X) (Submodule.mem_map_of_mem hX)
private theorem map_loopfreeComplementEdgeSpace_of_isQuantumSetIso {n : ℕ} [NeZero n]
    {ψ ψ' : Mat n →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (hψ' : IsFaithfulPosFunctional ψ')
    (S : Submodule ℂ (Mat n)) {π : Mat n ≃⋆ₐ[ℂ] Mat n} (hπ : IsQuantumSetIso ψ ψ' π) :
    (loopfreeComplementEdgeSpace ψ hψ S).map π.toAlgEquiv.toLinearMap =
      loopfreeComplementEdgeSpace ψ' hψ' (S.map π.toAlgEquiv.toLinearMap) := by
  have htriv : (trivialEdgeSpace n).map π.toAlgEquiv.toLinearMap = trivialEdgeSpace n := by
    rw [trivialEdgeSpace_def, Submodule.map_span, Set.image_singleton]; simp
  rw [loopfreeComplementEdgeSpace_def, Submodule.map_inf _ π.injective,
    map_complementEdgeSpace_of_isQuantumSetIso hψ hψ' S hπ,
    map_complementEdgeSpace_of_isQuantumSetIso hψ hψ' (trivialEdgeSpace n) hπ, htriv,
    ← loopfreeComplementEdgeSpace_def]
/-- Two quantum graphs on $(M_n(\mathbb{C}), \psi)$ are isomorphic iff their complements are. -/
@[grind =] theorem isIsomorphicEdgeSpace_complementEdgeSpace_iff {n : ℕ}
    (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (S₁ S₂ : Submodule ℂ (Mat n)) :
    IsIsomorphicEdgeSpace ψ (complementEdgeSpace ψ hψ S₁) (complementEdgeSpace ψ hψ S₂) ↔
      IsIsomorphicEdgeSpace ψ S₁ S₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ U V : Submodule ℂ (Mat 0), IsIsomorphicEdgeSpace ψ U V := fun _ _ ↦
      ⟨1, Subgroup.one_mem _, Submodule.ext fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
    exact ⟨fun _ ↦ h0 _ _, fun _ ↦ h0 _ _⟩
  · have _ : NeZero n := ⟨hn.ne'⟩
    have hfwd : ∀ U V : Submodule ℂ (Mat n), IsIsomorphicEdgeSpace ψ U V →
        IsIsomorphicEdgeSpace ψ (complementEdgeSpace ψ hψ U) (complementEdgeSpace ψ hψ V) := by
      rintro U V ⟨π, hπ, rfl⟩
      exact ⟨π, hπ, map_complementEdgeSpace_of_isQuantumSetIso hψ hψ U
        (mem_quantumSetAut_iff_isQuantumSetIso.mp hπ)⟩
    refine ⟨fun h ↦ ?_, hfwd S₁ S₂⟩
    simpa [complementEdgeSpace_complementEdgeSpace] using
      hfwd (complementEdgeSpace ψ hψ S₁) (complementEdgeSpace ψ hψ S₂) h
/-- Two loopfree quantum graphs on $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$) are isomorphic iff their
loopfree complements are isomorphic. -/
theorem isIsomorphicEdgeSpace_loopfreeComplementEdgeSpace_iff {n : ℕ} [NeZero n]
    (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) {S₁ S₂ : Submodule ℂ (Mat n)}
    (hS₁ : IsLoopfreeEdgeSpace ψ hψ S₁) (hS₂ : IsLoopfreeEdgeSpace ψ hψ S₂) :
    IsIsomorphicEdgeSpace ψ
        (loopfreeComplementEdgeSpace ψ hψ S₁) (loopfreeComplementEdgeSpace ψ hψ S₂) ↔
      IsIsomorphicEdgeSpace ψ S₁ S₂ := by
  have hfwd : ∀ U V : Submodule ℂ (Mat n), IsIsomorphicEdgeSpace ψ U V →
      IsIsomorphicEdgeSpace ψ
        (loopfreeComplementEdgeSpace ψ hψ U) (loopfreeComplementEdgeSpace ψ hψ V) := by
    rintro U V ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, map_loopfreeComplementEdgeSpace_of_isQuantumSetIso hψ hψ U
      (mem_quantumSetAut_iff_isQuantumSetIso.mp hπ)⟩
  refine ⟨fun h ↦ ?_, hfwd S₁ S₂⟩
  simpa [loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace ψ hψ hS₁,
    loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace ψ hψ hS₂] using
    hfwd (loopfreeComplementEdgeSpace ψ hψ S₁) (loopfreeComplementEdgeSpace ψ hψ S₂) h
/-- Subtype of quantum edge spaces on $(M_n(\mathbb{C}), \psi)$ with $k$ quantum edges. -/
@[expose] def EdgeSpaceWithEdges {n : ℕ} (_ψ : Mat n →ₗ[ℂ] ℂ) (k : ℕ) : Type :=
  {S : Submodule ℂ (Mat n) // numQuantumEdges S = k}
/-- Setoid on `EdgeSpaceWithEdges ψ k` induced by `edgeSpaceIsoSetoid ψ`. -/
def edgeSpaceWithEdgesSetoid {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (k : ℕ) :
    Setoid (EdgeSpaceWithEdges ψ k) := Setoid.comap Subtype.val (edgeSpaceIsoSetoid ψ)
/-- Isomorphism classes of quantum graphs on $(M_n(\mathbb{C}), \psi)$ with $k$ quantum edges. -/
def EdgeSpaceIsoClass {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (k : ℕ) : Type :=
  Quotient (edgeSpaceWithEdgesSetoid ψ k)
/-- Quotient projection into `EdgeSpaceIsoClass ψ k`. -/
def EdgeSpaceIsoClass.mk {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) {k : ℕ}
    (S : Submodule ℂ (Mat n)) (hS : numQuantumEdges S = k) :
    EdgeSpaceIsoClass ψ k := Quotient.mk (edgeSpaceWithEdgesSetoid ψ k) ⟨S, hS⟩
/-- Equality of classes in `EdgeSpaceIsoClass ψ k` iff `IsIsomorphicEdgeSpace ψ`. -/
@[simp, grind =] theorem EdgeSpaceIsoClass.mk_eq_mk_iff {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ} {k : ℕ}
    {S₁ S₂ : Submodule ℂ (Mat n)} {h₁ : numQuantumEdges S₁ = k} {h₂ : numQuantumEdges S₂ = k} :
    EdgeSpaceIsoClass.mk ψ S₁ h₁ = EdgeSpaceIsoClass.mk ψ S₂ h₂ ↔
      IsIsomorphicEdgeSpace ψ S₁ S₂ := Quotient.eq
/-- Subtype of loopfree quantum edge spaces on $(M_n(\mathbb{C}), \psi)$ with $k$ quantum edges. -/
@[expose] def LoopfreeEdgeSpaceWithEdges {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (k : ℕ) : Type :=
  {S : Submodule ℂ (Mat n) // IsLoopfreeEdgeSpace ψ hψ S ∧ numQuantumEdges S = k}
/-- Setoid on `LoopfreeEdgeSpaceWithEdges ψ hψ k` induced by `edgeSpaceIsoSetoid ψ`. -/
def loopfreeEdgeSpaceWithEdgesSetoid {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (k : ℕ) : Setoid (LoopfreeEdgeSpaceWithEdges ψ hψ k) :=
  Setoid.comap Subtype.val (edgeSpaceIsoSetoid ψ)
/-- Isomorphism classes of loopfree quantum graphs on $(M_n(\mathbb{C}), \psi)$ with $k$ edges. -/
def LoopfreeEdgeSpaceIsoClass {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    (k : ℕ) : Type := Quotient (loopfreeEdgeSpaceWithEdgesSetoid ψ hψ k)
/-- Quotient projection into `LoopfreeEdgeSpaceIsoClass ψ hψ k`. -/
def LoopfreeEdgeSpaceIsoClass.mk {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    {k : ℕ} (S : Submodule ℂ (Mat n)) (hL : IsLoopfreeEdgeSpace ψ hψ S)
    (hS : numQuantumEdges S = k) : LoopfreeEdgeSpaceIsoClass ψ hψ k :=
  Quotient.mk (loopfreeEdgeSpaceWithEdgesSetoid ψ hψ k) ⟨S, hL, hS⟩
/-- Equality of classes in `LoopfreeEdgeSpaceIsoClass ψ hψ k` iff `IsIsomorphicEdgeSpace ψ`. -/
@[simp, grind =] theorem LoopfreeEdgeSpaceIsoClass.mk_eq_mk_iff {n : ℕ} {ψ : Mat n →ₗ[ℂ] ℂ}
    {hψ : IsFaithfulPosFunctional ψ} {k : ℕ} {S₁ S₂ : Submodule ℂ (Mat n)}
    {hL₁ : IsLoopfreeEdgeSpace ψ hψ S₁} {hS₁ : numQuantumEdges S₁ = k}
    {hL₂ : IsLoopfreeEdgeSpace ψ hψ S₂} {hS₂ : numQuantumEdges S₂ = k} :
    LoopfreeEdgeSpaceIsoClass.mk ψ hψ S₁ hL₁ hS₁ =
        LoopfreeEdgeSpaceIsoClass.mk ψ hψ S₂ hL₂ hS₂ ↔
      IsIsomorphicEdgeSpace ψ S₁ S₂ := Quotient.eq
/-- Bijection $S \mapsto S^\perp$ between isomorphism classes of quantum graphs with $k$ and with
$n^2 - k$ quantum edges on $(M_n(\mathbb{C}), \psi)$ ($k \le n^2$). -/
def complementIsoClassEquiv {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    {k : ℕ} (hk : k ≤ n * n) : EdgeSpaceIsoClass ψ k ≃ EdgeSpaceIsoClass ψ (n * n - k) where
  toFun := Quotient.lift
    (fun S : EdgeSpaceWithEdges ψ k ↦ EdgeSpaceIsoClass.mk ψ (complementEdgeSpace ψ hψ S.1)
      (by rw [numQuantumEdges_complementEdgeSpace, S.2]))
    (fun S₁ S₂ h ↦ EdgeSpaceIsoClass.mk_eq_mk_iff.mpr
      ((isIsomorphicEdgeSpace_complementEdgeSpace_iff ψ hψ S₁.1 S₂.1).mpr h))
  invFun := Quotient.lift
    (fun T : EdgeSpaceWithEdges ψ (n * n - k) ↦ EdgeSpaceIsoClass.mk ψ
      (complementEdgeSpace ψ hψ T.1) (by rw [numQuantumEdges_complementEdgeSpace, T.2]; omega))
    (fun T₁ T₂ h ↦ EdgeSpaceIsoClass.mk_eq_mk_iff.mpr
      ((isIsomorphicEdgeSpace_complementEdgeSpace_iff ψ hψ T₁.1 T₂.1).mpr h))
  left_inv := Quotient.ind fun ⟨S, _⟩ ↦ EdgeSpaceIsoClass.mk_eq_mk_iff.mpr <|
    by rw [complementEdgeSpace_complementEdgeSpace]
  right_inv := Quotient.ind fun ⟨T, _⟩ ↦ EdgeSpaceIsoClass.mk_eq_mk_iff.mpr <|
    by rw [complementEdgeSpace_complementEdgeSpace]
/-- Action of `complementIsoClassEquiv` on `EdgeSpaceIsoClass.mk`. -/
@[simp, grind =] theorem complementIsoClassEquiv_mk {n : ℕ} (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) {k : ℕ} (hk : k ≤ n * n)
    (S : Submodule ℂ (Mat n)) (hS : numQuantumEdges S = k) :
    complementIsoClassEquiv ψ hψ hk (EdgeSpaceIsoClass.mk ψ S hS) =
      EdgeSpaceIsoClass.mk ψ (complementEdgeSpace ψ hψ S)
        (by rw [numQuantumEdges_complementEdgeSpace, hS]) := by rfl
/-- Bijection $S \mapsto S'$ between isomorphism classes of loopfree quantum graphs with $k$ and
with $n^2 - k - 1$ quantum edges on $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$, $k \le n^2 - 1$). -/
def loopfreeComplementIsoClassEquiv {n : ℕ} [NeZero n] (ψ : Mat n →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) {k : ℕ} (hk : k ≤ n * n - 1) :
    LoopfreeEdgeSpaceIsoClass ψ hψ k ≃ LoopfreeEdgeSpaceIsoClass ψ hψ (n * n - k - 1) where
  toFun := Quotient.lift
    (fun S : LoopfreeEdgeSpaceWithEdges ψ hψ k ↦
      LoopfreeEdgeSpaceIsoClass.mk ψ hψ (loopfreeComplementEdgeSpace ψ hψ S.1)
        (isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace ψ hψ S.1)
        (by rw [numQuantumEdges_loopfreeComplementEdgeSpace ψ hψ S.2.1, S.2.2]))
    (fun S₁ S₂ h ↦ LoopfreeEdgeSpaceIsoClass.mk_eq_mk_iff.mpr
      ((isIsomorphicEdgeSpace_loopfreeComplementEdgeSpace_iff ψ hψ S₁.2.1 S₂.2.1).mpr h))
  invFun := Quotient.lift
    (fun T : LoopfreeEdgeSpaceWithEdges ψ hψ (n * n - k - 1) ↦
      LoopfreeEdgeSpaceIsoClass.mk ψ hψ (loopfreeComplementEdgeSpace ψ hψ T.1)
        (isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace ψ hψ T.1)
        (by have hn1 : 1 ≤ n * n := Nat.mul_pos (NeZero.pos n) (NeZero.pos n)
            rw [numQuantumEdges_loopfreeComplementEdgeSpace ψ hψ T.2.1, T.2.2]; omega))
    (fun T₁ T₂ h ↦ LoopfreeEdgeSpaceIsoClass.mk_eq_mk_iff.mpr
      ((isIsomorphicEdgeSpace_loopfreeComplementEdgeSpace_iff ψ hψ T₁.2.1 T₂.2.1).mpr h))
  left_inv := Quotient.ind fun ⟨S, hL, _⟩ ↦ Quotient.sound <| by
    change IsIsomorphicEdgeSpace ψ
      (loopfreeComplementEdgeSpace ψ hψ (loopfreeComplementEdgeSpace ψ hψ S)) S
    rw [loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace ψ hψ hL]
  right_inv := Quotient.ind fun ⟨T, hL, _⟩ ↦ Quotient.sound <| by
    change IsIsomorphicEdgeSpace ψ
      (loopfreeComplementEdgeSpace ψ hψ (loopfreeComplementEdgeSpace ψ hψ T)) T
    rw [loopfreeComplementEdgeSpace_loopfreeComplementEdgeSpace ψ hψ hL]
/-- Action of `loopfreeComplementIsoClassEquiv` on `LoopfreeEdgeSpaceIsoClass.mk`. -/
@[simp, grind =] theorem loopfreeComplementIsoClassEquiv_mk {n : ℕ} [NeZero n]
    (ψ : Mat n →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) {k : ℕ} (hk : k ≤ n * n - 1)
    (S : Submodule ℂ (Mat n)) (hL : IsLoopfreeEdgeSpace ψ hψ S) (hS : numQuantumEdges S = k) :
    loopfreeComplementIsoClassEquiv ψ hψ hk (LoopfreeEdgeSpaceIsoClass.mk ψ hψ S hL hS) =
      LoopfreeEdgeSpaceIsoClass.mk ψ hψ (loopfreeComplementEdgeSpace ψ hψ S)
        (isLoopfreeEdgeSpace_loopfreeComplementEdgeSpace ψ hψ S)
        (by rw [numQuantumEdges_loopfreeComplementEdgeSpace ψ hψ hL, hS]) := by rfl
/-- The empty quantum graph is the unique quantum edge space on $M_n(\mathbb{C})$ with $0$ edges. -/
@[simp, grind =] theorem numQuantumEdges_eq_zero_iff {n : ℕ} {S : Submodule ℂ (Mat n)} :
    numQuantumEdges S = 0 ↔ S = emptyEdgeSpace n := by
  rw [numQuantumEdges_def, emptyEdgeSpace_def, Submodule.finrank_eq_zero]
/-- The complete quantum graph is the unique edge space on $M_n(\mathbb{C})$ with $n^2$ edges. -/
@[simp, grind =] theorem numQuantumEdges_eq_mul_self_iff {n : ℕ} {S : Submodule ℂ (Mat n)} :
    numQuantumEdges S = n * n ↔ S = completeEdgeSpace n := by
  rw [numQuantumEdges_def, completeEdgeSpace_def]
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq ?_, fun h ↦ by
    rw [h, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]⟩
  rw [h, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
end ComplementIsoCorrespondences
end Complements

end Papers.arxiv_2507_15534
