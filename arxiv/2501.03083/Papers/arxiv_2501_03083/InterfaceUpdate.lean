module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Interface Location Estimation and X-Mesh Update

Formalization (under standard Lean axioms) of Section 3.3 ("Interface location estimation and
mesh update", lines 520–647) of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and
Jean-François Remacle, *Solving the Porous Medium Equation with the eXtreme Mesh deformation
approach (X-Mesh)* (`arXiv:2501.03083v1`).

## Main declarations

* Nodal partition & `localize_interface`: `nodalPhaseSet`, `nodalEmptySet`,
  `interfaceCandidateNodes`, `disjoint_nodalPhaseSet_nodalEmptySet`,
  `nodalPhaseSet_union_nodalEmptySet`, `interfaceCandidateNodes_subset_nodalEmptySet`,
  `mem_interfaceCandidateNodes_iff_of_nonneg`.
* Patch neighbors & interface condition: `searchNeighborNodes`, `self_notMem_searchNeighborNodes`,
  `patchInterfaceState`, `nodeOnDiscreteInterface`.
* Edge search & bisection uniqueness (`\label{eq:pbLocInterface}`, line 593):
  `translateNodeCoord`, `IsInterfaceTranslation`,
  `edgeVector`, `edgeSubproblemResidual`, `IsEdgeInterfaceRoot`,
  `existsUnique_edgeInterfaceRoot_of_strictMono`, `existsUnique_edgeInterfaceRoot_of_strictAnti`.
* Minimal deformation target & damping (`\label{eq:qp}`, `α = 0.6`):
  `IsMinimalDeformationTarget`, `exists_isMinimalDeformationTarget`, `minDeformationTarget`,
  `minDeformationEdgeStep`, `xmeshDampingFactor`, `dampedEdgeTranslation`.
* Simplex orientation, flattening (`fix_inverted_elements`), and Algorithm 3:
  `simplexEdgeMatrix`, `simplexJacobianDet`,
  `simplexSignedVolume`, `IsInvertedSimplex`, `IsFlattenedSimplex`,
  `isFlattenedSimplex_update_zero_eq_one`, `exists_flattening_step_of_isInvertedSimplex`,
  `updateInterfaceSweep`, `updateInterfaceStep`, `not_isInvertedSimplex_updateInterfaceStep`.
* Concrete 1D 3-node witness: `fin3Coord0`, `fin3State`, `fin3Adj`, `fin3Residual`,
  `fin3UpdateInterface_witness`, `fin3Inverted_flattening_witness`.

## Source correspondence

* Section 3.3 (`manuscript.tex`, lines 520–647):
  * Lines 523–539 (`localize_interface`): `nodalPhaseSet`, `nodalEmptySet`,
    `interfaceCandidateNodes` and partition/subset lemmas.
  * Lines 550–564:
    `searchNeighborNodes`, `patchInterfaceState`, `nodeOnDiscreteInterface`.
  * Lines 566–593 (`\label{eq:pbLocInterface}`, bisection uniqueness): `translateNodeCoord`,
    `IsInterfaceTranslation`, `edgeVector`, `edgeSubproblemResidual`, `IsEdgeInterfaceRoot`,
    `existsUnique_edgeInterfaceRoot_of_strictMono`, `existsUnique_edgeInterfaceRoot_of_strictAnti`.
  * Lines 594–611 (`\label{eq:qp}`, `α = 0.6`): `IsMinimalDeformationTarget`,
    `exists_isMinimalDeformationTarget`, `minDeformationEdgeStep`, `xmeshDampingFactor`,
    `dampedEdgeTranslation`.
  * Lines 613–646 (`fix_inverted_elements`):
    `simplexJacobianDet`, `simplexSignedVolume`, `IsInvertedSimplex`, `IsFlattenedSimplex`,
    `exists_flattening_step_of_isInvertedSimplex`, `updateInterfaceStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2501_03083

/-- Mesh vertex coordinate map `X : ι → ℝ^d`. -/
abbrev CoordField (ι : Type*) (d : ℕ) := ι → EuclideanSpace ℝ (Fin d)

/-- Discrete nodal residual `r(φ_p, U_{n+1}, X_{n+1}, U_n, X_n)` at a single test function `φ_p`. -/
abbrev NodalResidual (ι : Type*) (d : ℕ) :=
  (ι → ℝ) → CoordField ι d → (ι → ℝ) → CoordField ι d → ℝ

/-! ### 1. Nodal Phase Partition and Interface Candidate Selection (`localize_interface`) -/

section NodeSelection

variable {ι : Type*} [Fintype ι]

/-- Active phase node set `𝒩_𝒫 = {i ∈ 𝒩 | U i > 0}` at `t_{n+1}` (`manuscript.tex`, line 527). -/
def nodalPhaseSet (U : ι → ℝ) : Finset ι :=
  let _ := Classical.decPred fun i : ι ↦ 0 < U i
  Finset.univ.filter fun i ↦ 0 < U i

theorem nodalPhaseSet_def (U : ι → ℝ) :
    nodalPhaseSet U =
      @Finset.filter ι (fun i ↦ 0 < U i) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_nodalPhaseSet_iff {U : ι → ℝ} {i : ι} : i ∈ nodalPhaseSet U ↔ 0 < U i := by
  rw [nodalPhaseSet, Finset.mem_filter]; simp

/-- Empty-region node set `𝒩_𝒬 = 𝒩 \ 𝒩_𝒫` at `t_{n+1}` (`manuscript.tex`, line 528). -/
def nodalEmptySet [DecidableEq ι] (U : ι → ℝ) : Finset ι := Finset.univ \ nodalPhaseSet U

theorem nodalEmptySet_def [DecidableEq ι] (U : ι → ℝ) :
    nodalEmptySet U = Finset.univ \ nodalPhaseSet U := rfl

@[simp, grind =]
theorem mem_nodalEmptySet_iff [DecidableEq ι] {U : ι → ℝ} {i : ι} :
    i ∈ nodalEmptySet U ↔ U i ≤ 0 := by
  simp [nodalEmptySet, not_lt]

/-- `𝒩_𝒫` and `𝒩_𝒬` are disjoint. -/
theorem disjoint_nodalPhaseSet_nodalEmptySet [DecidableEq ι] (U : ι → ℝ) :
    Disjoint (nodalPhaseSet U) (nodalEmptySet U) := Finset.disjoint_sdiff

/-- `𝒩_𝒫` and `𝒩_𝒬` partition the entire finite node set `𝒩`. -/
@[simp]
theorem nodalPhaseSet_union_nodalEmptySet [DecidableEq ι] (U : ι → ℝ) :
    nodalPhaseSet U ∪ nodalEmptySet U = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_nodalPhaseSet_iff, mem_nodalEmptySet_iff, Finset.mem_univ,
    iff_true]
  exact lt_or_ge 0 (U i)

/-- When `U ≥ 0` (`∀ i, 0 ≤ U i`), `𝒩_𝒬` consists precisely of the zero nodes `{i | U i = 0}`. -/
theorem mem_nodalEmptySet_iff_eq_zero_of_nonneg [DecidableEq ι] {U : ι → ℝ}
    (hU : ∀ i, 0 ≤ U i) {i : ι} : i ∈ nodalEmptySet U ↔ U i = 0 := by
  rw [mem_nodalEmptySet_iff]
  exact ⟨fun hi ↦ le_antisymm hi (hU i), fun hi ↦ hi.le⟩

/-- Interface candidate node set `𝒩(Γ^h_{n+1}) = {i ∈ 𝒩_𝒬 | ∃ j ∈ 𝒩_𝒫, adj i j}` computed by
`localize_interface` (`manuscript.tex`, line 534). -/
def interfaceCandidateNodes [DecidableEq ι] (adj : ι → ι → Prop) (U : ι → ℝ) : Finset ι :=
  let _ := Classical.decPred fun i : ι ↦ ∃ j ∈ nodalPhaseSet U, adj i j
  (nodalEmptySet U).filter fun i ↦ ∃ j ∈ nodalPhaseSet U, adj i j

theorem interfaceCandidateNodes_def [DecidableEq ι] (adj : ι → ι → Prop) (U : ι → ℝ) :
    interfaceCandidateNodes adj U =
      let _ := Classical.decPred fun i : ι ↦ ∃ j ∈ nodalPhaseSet U, adj i j
      (nodalEmptySet U).filter fun i ↦ ∃ j ∈ nodalPhaseSet U, adj i j := rfl

@[simp, grind =]
theorem mem_interfaceCandidateNodes_iff [DecidableEq ι] {adj : ι → ι → Prop}
    {U : ι → ℝ} {i : ι} :
    i ∈ interfaceCandidateNodes adj U ↔ U i ≤ 0 ∧ ∃ j, 0 < U j ∧ adj i j := by
  unfold interfaceCandidateNodes
  rw [@Finset.mem_filter ι _ (Classical.decPred _), mem_nodalEmptySet_iff]
  simp

/-- Every interface candidate node belongs to `𝒩_𝒬`. -/
theorem interfaceCandidateNodes_subset_nodalEmptySet [DecidableEq ι]
    (adj : ι → ι → Prop) (U : ι → ℝ) : interfaceCandidateNodes adj U ⊆ nodalEmptySet U :=
  @Finset.filter_subset ι _ (Classical.decPred _) _

/-- `𝒩(Γ^h_{n+1})` is disjoint from `𝒩_𝒫`. -/
theorem disjoint_interfaceCandidateNodes_nodalPhaseSet [DecidableEq ι]
    (adj : ι → ι → Prop) (U : ι → ℝ) :
    Disjoint (interfaceCandidateNodes adj U) (nodalPhaseSet U) :=
  (disjoint_nodalPhaseSet_nodalEmptySet U).symm.mono_left
    (interfaceCandidateNodes_subset_nodalEmptySet adj U)

/-- When `U ≥ 0`, `i ∈ 𝒩(Γ^h_{n+1})` iff `U i = 0` and `i` is adjacent to some `j`
with `U j > 0`. -/
theorem mem_interfaceCandidateNodes_iff_of_nonneg [DecidableEq ι] {adj : ι → ι → Prop}
    {U : ι → ℝ} (hU : ∀ i, 0 ≤ U i) {i : ι} :
    i ∈ interfaceCandidateNodes adj U ↔ U i = 0 ∧ ∃ j, 0 < U j ∧ adj i j := by
  rw [mem_interfaceCandidateNodes_iff, ← mem_nodalEmptySet_iff,
    mem_nodalEmptySet_iff_eq_zero_of_nonneg hU]

/-- If `U ≤ 0` everywhere (`𝒩_𝒫 = ∅`), no interface candidate nodes are selected. -/
theorem interfaceCandidateNodes_eq_empty_of_nonpos [DecidableEq ι] (adj : ι → ι → Prop)
    {U : ι → ℝ} (hU : ∀ i, U i ≤ 0) : interfaceCandidateNodes adj U = ∅ := by
  ext i
  simp only [mem_interfaceCandidateNodes_iff, Finset.notMem_empty, iff_false, not_and, not_exists]
  exact fun _ j hj ↦ absurd hj (not_lt.mpr (hU j))

end NodeSelection

/-! ### 2. Patch Search Neighbors and Discrete Interface Condition -/

section PatchInterface

variable {ι : Type*} [DecidableEq ι] {d : ℕ}

/-- Search neighbor set `𝒩̄^p = 𝒩^p \ 𝒩(Γ^h_{n+1})` (`manuscript.tex`, line 550). -/
def searchNeighborNodes (patchNodes gammaNodes : Finset ι) : Finset ι := patchNodes \ gammaNodes

theorem searchNeighborNodes_def (patchNodes gammaNodes : Finset ι) :
    searchNeighborNodes patchNodes gammaNodes = patchNodes \ gammaNodes := rfl

@[simp, grind =]
theorem mem_searchNeighborNodes_iff {patchNodes gammaNodes : Finset ι} {j : ι} :
    j ∈ searchNeighborNodes patchNodes gammaNodes ↔ j ∈ patchNodes ∧ j ∉ gammaNodes :=
  Finset.mem_sdiff

/-- Any flagged interface node `p ∈ 𝒩(Γ^h_{n+1})` is excluded from `𝒩̄^p`. -/
theorem self_notMem_searchNeighborNodes {patchNodes gammaNodes : Finset ι} {p : ι}
    (hp : p ∈ gammaNodes) : p ∉ searchNeighborNodes patchNodes gammaNodes := by simp [hp]

/-- Modified patch nodal vector `Ũ_{n+1}` with `Ũ_{n+1}^p = 0` and `Ũ_{n+1}^i = U_{n+1}^i` for
`i ≠ p` (`\label{eq:patchSolVal}`, lines 551–559). -/
def patchInterfaceState (U : ι → ℝ) (p : ι) : ι → ℝ := Function.update U p 0

theorem patchInterfaceState_def (U : ι → ℝ) (p : ι) :
    patchInterfaceState U p = Function.update U p 0 := rfl

@[simp, grind =]
theorem patchInterfaceState_self (U : ι → ℝ) (p : ι) : patchInterfaceState U p p = 0 := by
  simp [patchInterfaceState]

@[simp, grind =]
theorem patchInterfaceState_of_ne {U : ι → ℝ} {p i : ι} (h : i ≠ p) :
    patchInterfaceState U p i = U i := by simp [patchInterfaceState, h]

/-- If `U p = 0` already holds, `patchInterfaceState U p = U`. -/
theorem patchInterfaceState_eq_self_of_eq_zero {U : ι → ℝ} {p : ι} (hp : U p = 0) :
    patchInterfaceState U p = U := by
  ext i
  by_cases hi : i = p
  · subst hi; simp [hp]
  · simp [hi]

/-- Discrete interface condition `r(φ_p, Ũ_{n+1}, X_{n+1}, U_n, X_n) = 0`
(`\label{eq:nodeBelongsInterface}`, line 562). -/
def nodeOnDiscreteInterface (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d) (p : ι) : Prop :=
  rNode (patchInterfaceState U_next p) X_next U_prev X_prev = 0

theorem nodeOnDiscreteInterface_def (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d) (p : ι) :
    nodeOnDiscreteInterface rNode U_next X_next U_prev X_prev p ↔
      rNode (patchInterfaceState U_next p) X_next U_prev X_prev = 0 := Iff.rfl

end PatchInterface

/-! ### 3. Edge Search Subproblems and Bisection Existence/Uniqueness -/

section EdgeSubproblems

variable {ι : Type*} {d : ℕ}

/-- Translated vertex coordinates `X̃_{n+1}^v` obtained by translating node `p` by `v ∈ ℝ^d`
(`manuscript.tex`, line 566). -/
def translateNodeCoord [DecidableEq ι] (X : CoordField ι d)
    (p : ι) (v : EuclideanSpace ℝ (Fin d)) : CoordField ι d :=
  Function.update X p (X p + v)

theorem translateNodeCoord_def [DecidableEq ι] (X : CoordField ι d)
    (p : ι) (v : EuclideanSpace ℝ (Fin d)) :
    translateNodeCoord X p v = Function.update X p (X p + v) := rfl

@[simp, grind =]
theorem translateNodeCoord_self [DecidableEq ι] (X : CoordField ι d)
    (p : ι) (v : EuclideanSpace ℝ (Fin d)) :
    translateNodeCoord X p v p = X p + v := by simp [translateNodeCoord]

@[simp, grind =]
theorem translateNodeCoord_of_ne [DecidableEq ι] {X : CoordField ι d}
    {p i : ι} (v : EuclideanSpace ℝ (Fin d)) (h : i ≠ p) :
    translateNodeCoord X p v i = X i := by simp [translateNodeCoord, h]

@[simp, grind =]
theorem translateNodeCoord_zero [DecidableEq ι] (X : CoordField ι d) (p : ι) :
    translateNodeCoord X p 0 = X := by
  ext i
  by_cases hi : i = p
  · subst hi; simp
  · simp [hi]

/-- Interface-relocation condition `r(φ_p, Ũ_{n+1}, X̃_{n+1}^v, U_n, X_n) = 0`
(`\label{eq:pbLocInterface}`, line 568). -/
def IsInterfaceTranslation [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p : ι) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  rNode (patchInterfaceState U_next p) (translateNodeCoord X_next p v) U_prev X_prev = 0

theorem isInterfaceTranslation_def [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p : ι) (v : EuclideanSpace ℝ (Fin d)) :
    IsInterfaceTranslation rNode U_next X_next U_prev X_prev p v ↔
      rNode (patchInterfaceState U_next p) (translateNodeCoord X_next p v) U_prev X_prev = 0 :=
  Iff.rfl

/-- Edge search vector `v_{pj} = X_{n+1}(j) - X_{n+1}(p)` (`\label{eq:defVsearch}`, line 575). -/
def edgeVector (X : CoordField ι d) (p j : ι) : EuclideanSpace ℝ (Fin d) := X j - X p

theorem edgeVector_def (X : CoordField ι d) (p j : ι) :
    edgeVector X p j = X j - X p := rfl

@[simp, grind =]
theorem edgeVector_self (X : CoordField ι d) (p : ι) : edgeVector X p p = 0 := sub_self _

/-- Endpoint evaluation at `η = 1`: translating node `p` by `1 • edgeVector X p j` moves `p`
to `X j`. -/
theorem translateNodeCoord_one_smul_edgeVector [DecidableEq ι] (X : CoordField ι d) (p j : ι) :
    translateNodeCoord X p ((1 : ℝ) • edgeVector X p j) p = X j := by simp [edgeVector]

/-- One-dimensional edge subproblem residual
`r(η) = r(φ_p, Ũ_{n+1}, X̃_{n+1}^{η v_{pj}}, U_n, X_n)` (`\label{eq:pbLocInterfaceSub}`,
line 587). -/
def edgeSubproblemResidual [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p j : ι) (η : ℝ) : ℝ :=
  rNode (patchInterfaceState U_next p)
    (translateNodeCoord X_next p (η • edgeVector X_next p j)) U_prev X_prev

theorem edgeSubproblemResidual_def [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p j : ι) (η : ℝ) :
    edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j η =
      rNode (patchInterfaceState U_next p)
        (translateNodeCoord X_next p (η • edgeVector X_next p j)) U_prev X_prev := rfl

/-- Edge subproblem root predicate `η ∈ [0, 1]` and `edgeSubproblemResidual ... η = 0`
(`\label{eq:pbLocInterfaceSub}`, lines 586–588). -/
def IsEdgeInterfaceRoot [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p j : ι) (η : ℝ) : Prop :=
  η ∈ Set.Icc (0 : ℝ) 1 ∧ edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j η = 0

theorem isEdgeInterfaceRoot_def [DecidableEq ι] (rNode : NodalResidual ι d) (U_next : ι → ℝ)
    (X_next : CoordField ι d) (U_prev : ι → ℝ) (X_prev : CoordField ι d)
    (p j : ι) (η : ℝ) :
    IsEdgeInterfaceRoot rNode U_next X_next U_prev X_prev p j η ↔
      η ∈ Set.Icc (0 : ℝ) 1 ∧
        edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j η = 0 := Iff.rfl

/-- Any root of the edge subproblem solves `\label{eq:pbLocInterface}` with
`v = η • edgeVector X_next p j`. -/
theorem IsEdgeInterfaceRoot.isInterfaceTranslation [DecidableEq ι]
    {rNode : NodalResidual ι d} {U_next : ι → ℝ} {X_next : CoordField ι d}
    {U_prev : ι → ℝ} {X_prev : CoordField ι d} {p j : ι} {η : ℝ}
    (h : IsEdgeInterfaceRoot rNode U_next X_next U_prev X_prev p j η) :
    IsInterfaceTranslation rNode U_next X_next U_prev X_prev p
      (η • edgeVector X_next p j) := h.2

/-- Bisection existence and uniqueness on `[0, 1]` for a continuous, strictly increasing scalar
function with `f 0 ≤ 0 ≤ f 1`. -/
theorem existsUnique_root_Icc_of_strictMonoOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hmono : StrictMonoOn f (Set.Icc 0 1))
    (hf0 : f 0 ≤ 0) (hf1 : 0 ≤ f 1) : ∃! η ∈ Set.Icc (0 : ℝ) 1, f η = 0 := by
  obtain ⟨η, hη, hfη⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hcont ⟨hf0, hf1⟩
  refine ⟨η, ⟨hη, hfη⟩, fun η' ⟨hη', hfη'⟩ ↦ ?_⟩
  rcases lt_trichotomy η' η with hlt | rfl | hgt
  · exact absurd (hfη'.trans hfη.symm) (ne_of_lt (hmono hη' hη hlt))
  · rfl
  · exact absurd (hfη.trans hfη'.symm) (ne_of_lt (hmono hη hη' hgt))

/-- Bisection existence and uniqueness on `[0, 1]` for a continuous, strictly decreasing scalar
function with `f 1 ≤ 0 ≤ f 0`. -/
theorem existsUnique_root_Icc_of_strictAntiOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hanti : StrictAntiOn f (Set.Icc 0 1))
    (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0) : ∃! η ∈ Set.Icc (0 : ℝ) 1, f η = 0 := by
  obtain ⟨η, ⟨hη, hfη⟩, huniq⟩ := existsUnique_root_Icc_of_strictMonoOn
    hcont.neg hanti.neg (neg_nonpos.mpr hf0) (neg_nonneg.mpr hf1)
  refine ⟨η, ⟨hη, neg_eq_zero.mp hfη⟩, fun η' ⟨hη', hfη'⟩ ↦ ?_⟩
  exact huniq η' ⟨hη', show (-f) η' = 0 from neg_eq_zero.mpr hfη'⟩

/-- Existence and uniqueness of `η_{pj} ∈ [0, 1]` solving `\label{eq:pbLocInterfaceSub}` when
`r(η)` is continuous and strictly increasing on `[0, 1]` with `r(0) ≤ 0 ≤ r(1)`
(`manuscript.tex`, line 593). -/
theorem existsUnique_edgeInterfaceRoot_of_strictMono [DecidableEq ι]
    (rNode : NodalResidual ι d) (U_next : ι → ℝ) (X_next : CoordField ι d)
    (U_prev : ι → ℝ) (X_prev : CoordField ι d) (p j : ι)
    (hcont : ContinuousOn
      (edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j) (Set.Icc 0 1))
    (hmono : StrictMonoOn
      (edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j) (Set.Icc 0 1))
    (hr0 : edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j 0 ≤ 0)
    (hr1 : 0 ≤ edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j 1) :
    ∃! η : ℝ, IsEdgeInterfaceRoot rNode U_next X_next U_prev X_prev p j η := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_root_Icc_of_strictMonoOn hcont hmono hr0 hr1
  exact ⟨η, hη, fun η' hη' ↦ huniq η' hη'⟩

/-- Existence and uniqueness of `η_{pj} ∈ [0, 1]` solving `\label{eq:pbLocInterfaceSub}` when
`r(η)` is continuous and strictly decreasing on `[0, 1]` with `r(1) ≤ 0 ≤ r(0)`
(`manuscript.tex`, line 593). -/
theorem existsUnique_edgeInterfaceRoot_of_strictAnti [DecidableEq ι]
    (rNode : NodalResidual ι d) (U_next : ι → ℝ) (X_next : CoordField ι d)
    (U_prev : ι → ℝ) (X_prev : CoordField ι d) (p j : ι)
    (hcont : ContinuousOn
      (edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j) (Set.Icc 0 1))
    (hanti : StrictAntiOn
      (edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j) (Set.Icc 0 1))
    (hr0 : 0 ≤ edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j 0)
    (hr1 : edgeSubproblemResidual rNode U_next X_next U_prev X_prev p j 1 ≤ 0) :
    ∃! η : ℝ, IsEdgeInterfaceRoot rNode U_next X_next U_prev X_prev p j η := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_root_Icc_of_strictAntiOn hcont hanti hr0 hr1
  exact ⟨η, hη, fun η' hη' ↦ huniq η' hη'⟩

end EdgeSubproblems

/-! ### 4. Minimal Deformation Target Selection and Damping (`eq:qp`, `α = 0.6`) -/

section TargetSelectionAndDamping

variable {ι : Type*} {d : ℕ}

/-- Target optimality predicate `q_p ∈ argmin_{j ∈ C} ‖η_j • v_{pj}‖` (`\label{eq:qp}`,
line 596). -/
def IsMinimalDeformationTarget (X : CoordField ι d) (p : ι) (C : Finset ι)
    (η : ι → ℝ) (q : ι) : Prop :=
  q ∈ C ∧ ∀ j ∈ C, ‖η q • edgeVector X p q‖ ≤ ‖η j • edgeVector X p j‖

theorem isMinimalDeformationTarget_def (X : CoordField ι d) (p : ι) (C : Finset ι)
    (η : ι → ℝ) (q : ι) :
    IsMinimalDeformationTarget X p C η q ↔
      q ∈ C ∧ ∀ j ∈ C, ‖η q • edgeVector X p q‖ ≤ ‖η j • edgeVector X p j‖ := Iff.rfl

/-- Existence of a minimal-deformation target node `q_p` whenever the finite set `C` of solvable
edge candidates is nonempty (`\label{eq:qp}`, line 596). -/
theorem exists_isMinimalDeformationTarget (X : CoordField ι d) (p : ι) {C : Finset ι}
    (hC : C.Nonempty) (η : ι → ℝ) : ∃ q : ι, IsMinimalDeformationTarget X p C η q :=
  Finset.exists_min_image C (fun j ↦ ‖η j • edgeVector X p j‖) hC

/-- Selected minimal-deformation target node `q_p` for a nonempty candidate set `C`. -/
def minDeformationTarget (X : CoordField ι d) (p : ι) {C : Finset ι} (hC : C.Nonempty)
    (η : ι → ℝ) : ι :=
  Classical.choose (exists_isMinimalDeformationTarget X p hC η)

theorem minDeformationTarget_spec (X : CoordField ι d) (p : ι) {C : Finset ι} (hC : C.Nonempty)
    (η : ι → ℝ) : IsMinimalDeformationTarget X p C η (minDeformationTarget X p hC η) :=
  Classical.choose_spec (exists_isMinimalDeformationTarget X p hC η)

/-- Minimal-deformation edge translation `η_{q_p} • v_{p q_p}` (`\label{eq:qp}`, line 596). -/
def minDeformationEdgeStep (X : CoordField ι d) (p : ι) {C : Finset ι} (hC : C.Nonempty)
    (η : ι → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let q := minDeformationTarget X p hC η
  η q • edgeVector X p q

/-- Norm minimality of `minDeformationEdgeStep` over all candidate neighbors `j ∈ C`. -/
theorem norm_minDeformationEdgeStep_le (X : CoordField ι d) (p : ι) {C : Finset ι}
    (hC : C.Nonempty) (η : ι → ℝ) {j : ι} (hj : j ∈ C) :
    ‖minDeformationEdgeStep X p hC η‖ ≤ ‖η j • edgeVector X p j‖ :=
  (minDeformationTarget_spec X p hC η).2 j hj

/-- Default X-Mesh edge translation damping parameter `α = 0.6 = 3 / 5` (`manuscript.tex`,
line 611 and Algorithm 3 line 627). -/
def xmeshDampingFactor : ℝ := 3 / 5

theorem xmeshDampingFactor_def : xmeshDampingFactor = 3 / 5 := rfl

theorem xmeshDampingFactor_pos : 0 < xmeshDampingFactor := by norm_num [xmeshDampingFactor]

theorem xmeshDampingFactor_lt_one : xmeshDampingFactor < 1 := by norm_num [xmeshDampingFactor]

/-- Damped edge translation `v = min(η, α) • v_{pj}` (`manuscript.tex`, line 611). -/
def dampedEdgeTranslation (α η : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := min η α • v

theorem dampedEdgeTranslation_def (α η : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dampedEdgeTranslation α η v = min η α • v := rfl

@[simp, grind =]
theorem dampedEdgeTranslation_zero_vec (α η : ℝ) :
    dampedEdgeTranslation α η (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [dampedEdgeTranslation]

theorem dampedEdgeTranslation_eq_of_le {α η : ℝ} (h : η ≤ α) (v : EuclideanSpace ℝ (Fin d)) :
    dampedEdgeTranslation α η v = η • v := by rw [dampedEdgeTranslation, min_eq_left h]

theorem dampedEdgeTranslation_eq_of_ge {α η : ℝ} (h : α ≤ η) (v : EuclideanSpace ℝ (Fin d)) :
    dampedEdgeTranslation α η v = α • v := by rw [dampedEdgeTranslation, min_eq_right h]

/-- For `0 ≤ α` and `0 ≤ η`, the damped displacement norm is bounded above by `α * ‖v‖`. -/
theorem norm_dampedEdgeTranslation_le_mul {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (v : EuclideanSpace ℝ (Fin d)) : ‖dampedEdgeTranslation α η v‖ ≤ α * ‖v‖ := by
  rw [dampedEdgeTranslation, norm_smul, Real.norm_of_nonneg (le_min hη hα)]
  exact mul_le_mul_of_nonneg_right (min_le_right η α) (norm_nonneg v)

end TargetSelectionAndDamping

/-! ### 5. Simplex Orientation, Flattening Rectification, and Algorithm 3 (`alg:updateInterface`) -/

section MeshUpdateAndSimplex

variable {ι : Type*} {d : ℕ}

/-- Edge-difference Jacobian matrix `J(x_0, ..., x_d) ∈ ℝ^{d × d}` whose `k`-th column is
`x_{k+1} - x_0` for a `d`-simplex in `ℝ^d`. -/
def simplexEdgeMatrix (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦ (verts k.succ - verts 0) i

theorem simplexEdgeMatrix_def (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexEdgeMatrix verts = Matrix.of fun i k ↦ (verts k.succ - verts 0) i := rfl

/-- Oriented Jacobian determinant `det J(x_0, ..., x_d)` of a `d`-simplex (`\label{eq:condX}`,
line 223). -/
def simplexJacobianDet (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (simplexEdgeMatrix verts).det

theorem simplexJacobianDet_def (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexJacobianDet verts = (simplexEdgeMatrix verts).det := rfl

/-- Signed volume `det J / d!` of a `d`-simplex in `ℝ^d`. -/
def simplexSignedVolume (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  simplexJacobianDet verts / (Nat.factorial d : ℝ)

theorem simplexSignedVolume_def (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexSignedVolume verts = simplexJacobianDet verts / (Nat.factorial d : ℝ) := rfl

/-- A `d`-simplex is inverted when its Jacobian determinant is strictly negative
(`manuscript.tex`, line 613). -/
def IsInvertedSimplex (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  simplexJacobianDet verts < 0

theorem isInvertedSimplex_def (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsInvertedSimplex verts ↔ simplexJacobianDet verts < 0 := Iff.rfl

/-- A `d`-simplex is flattened (null measure) when its Jacobian determinant vanishes
(`manuscript.tex`, line 613). -/
def IsFlattenedSimplex (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  simplexJacobianDet verts = 0

theorem isFlattenedSimplex_def (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsFlattenedSimplex verts ↔ simplexJacobianDet verts = 0 := Iff.rfl

/-- A flattened simplex is not inverted. -/
theorem IsFlattenedSimplex.not_isInvertedSimplex
    {verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (h : IsFlattenedSimplex verts) :
    ¬ IsInvertedSimplex verts := by rw [IsInvertedSimplex, h]; exact lt_irrefl 0

/-- Translating vertex `0` of a positive-dimensional `d`-simplex onto vertex `1` produces a
zero edge column and therefore flattens the simplex (`det J = 0`). -/
theorem isFlattenedSimplex_update_zero_eq_one [NeZero d]
    (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsFlattenedSimplex (Function.update verts 0 (verts 1)) := by
  rw [IsFlattenedSimplex, simplexJacobianDet, simplexEdgeMatrix]
  let k0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  refine Matrix.det_eq_zero_of_column_eq_zero k0 fun i ↦ ?_
  have hk0 : k0.succ = (1 : Fin (d + 1)) := by ext; simp [k0]
  simp [hk0]

private lemma continuous_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, Continuous (g a)) : Continuous fun τ ↦ ∑ a ∈ s, g a τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, Continuous (g a)) : Continuous fun τ ↦ ∏ a ∈ s, g a τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_simplexJacobianDet_update
    (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin (d + 1)) (w : EuclideanSpace ℝ (Fin d)) :
    Continuous fun τ : ℝ ↦
      simplexJacobianDet (Function.update verts k (verts k + τ • w)) := by
  simp only [simplexJacobianDet, simplexEdgeMatrix, Matrix.det_apply]
  refine continuous_finset_sum_real _ _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_finset_prod_real _ _ fun j _ ↦ ?_
  have hentry : ∀ m : Fin (d + 1),
      Continuous fun τ : ℝ ↦ (Function.update verts k (verts k + τ • w) m) (σ j) := by
    intro m
    by_cases hm : m = k
    · subst hm
      simp only [Function.update_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [Function.update_of_ne hm]
      exact continuous_const
  exact (hentry j.succ).sub (hentry 0)

/-- Intermediate-value flattening rectification (`fix_inverted_elements`, line 613): if vertex `k`
of an inverted simplex can be moved along `w` to a non-inverted configuration at `τ = 1`, there
exists `τ ∈ [0, 1]` producing a flattened simplex with null measure (`det J = 0`). -/
theorem exists_flattening_step_of_isInvertedSimplex
    {verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hinv : IsInvertedSimplex verts)
    (k : Fin (d + 1)) (w : EuclideanSpace ℝ (Fin d))
    (hnoninv : 0 ≤ simplexJacobianDet (Function.update verts k (verts k + w))) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      IsFlattenedSimplex (Function.update verts k (verts k + τ • w)) := by
  let g : ℝ → ℝ := fun τ ↦ simplexJacobianDet (Function.update verts k (verts k + τ • w))
  have hg0 : g 0 ≤ 0 := by
    have h0 : Function.update verts k (verts k + (0 : ℝ) • w) = verts := by simp
    dsimp [g]; rw [h0]; exact le_of_lt hinv
  have hg1 : 0 ≤ g 1 := by
    have h1 : Function.update verts k (verts k + (1 : ℝ) • w) =
        Function.update verts k (verts k + w) := by simp
    dsimp [g]; rw [h1]; exact hnoninv
  obtain ⟨τ, hτ, hgτ⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (continuous_simplexJacobianDet_update verts k w).continuousOn ⟨hg0, hg1⟩
  exact ⟨τ, hτ, hgτ⟩

/-- Sequential mesh update sweep in Algorithm 3 (`\label{alg:updateInterface}`, lines 640–643):
starting from `X_k`, apply `p ↦ fixInverted (translateNodeCoord X p (v p))` along `order`. -/
def updateInterfaceSweep [DecidableEq ι] (fixInverted : CoordField ι d → CoordField ι d)
    (v : CoordField ι d) (X_k : CoordField ι d) (order : List ι) : CoordField ι d :=
  order.foldl (fun X p ↦ fixInverted (translateNodeCoord X p (v p))) X_k

theorem updateInterfaceSweep_def [DecidableEq ι] (fixInverted : CoordField ι d → CoordField ι d)
    (v : CoordField ι d) (X_k : CoordField ι d) (order : List ι) :
    updateInterfaceSweep fixInverted v X_k order =
      order.foldl (fun X p ↦ fixInverted (translateNodeCoord X p (v p))) X_k := rfl

/-- Without element inversion (`fixInverted = id`), any node `i ∉ order` remains at `X_k i`. -/
theorem updateInterfaceSweep_id_of_notMem [DecidableEq ι]
    (v : CoordField ι d) (X_k : CoordField ι d) :
    ∀ (order : List ι) {i : ι}, i ∉ order → updateInterfaceSweep id v X_k order i = X_k i
  | [], _, _ => rfl
  | p :: ps, i, hi => by
    simp only [List.mem_cons, not_or] at hi
    rw [updateInterfaceSweep, List.foldl_cons, id_eq, ← updateInterfaceSweep,
      updateInterfaceSweep_id_of_notMem v _ ps hi.2, translateNodeCoord_of_ne (v p) hi.1]

/-- Without element inversion (`fixInverted = id`), along a duplicate-free node list `order`,
every node `p ∈ order` is translated by `v p`. -/
theorem updateInterfaceSweep_id_of_mem_nodup [DecidableEq ι]
    (v : CoordField ι d) (X_k : CoordField ι d) :
    ∀ {order : List ι}, order.Nodup → ∀ {p : ι}, p ∈ order →
      updateInterfaceSweep id v X_k order p = X_k p + v p
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: qs, hnodup, p, hp => by
    rw [List.nodup_cons] at hnodup
    rw [updateInterfaceSweep, List.foldl_cons, id_eq, ← updateInterfaceSweep]
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [updateInterfaceSweep_id_of_notMem v _ qs hnodup.1, translateNodeCoord_self]
    · have hpq : p ≠ q := fun h_eq ↦ hnodup.1 (h_eq ▸ hp')
      rw [updateInterfaceSweep_id_of_mem_nodup v _ hnodup.2 hp',
        translateNodeCoord_of_ne (v q) hpq]

/-- Full Algorithm 3 (`\label{alg:updateInterface}`, lines 624–646) mesh coordinate update step:
nodes outside `gammaNodes` receive zero displacement, nodes `p ∈ gammaNodes` receive `stepOf p`
(zero when `𝒮_p = ∅` and damped minimal-deformation displacement otherwise), and the sweep updates
`X_k` sequentially with `fixInverted`. -/
def updateInterfaceStep [DecidableEq ι] (gammaNodes : Finset ι) (stepOf : CoordField ι d)
    (fixInverted : CoordField ι d → CoordField ι d)
    (X_k : CoordField ι d) (order : List ι) : CoordField ι d :=
  updateInterfaceSweep fixInverted
    (fun p ↦ if p ∈ gammaNodes then stepOf p else 0) X_k order

theorem updateInterfaceStep_def [DecidableEq ι] (gammaNodes : Finset ι) (stepOf : CoordField ι d)
    (fixInverted : CoordField ι d → CoordField ι d)
    (X_k : CoordField ι d) (order : List ι) :
    updateInterfaceStep gammaNodes stepOf fixInverted X_k order =
      updateInterfaceSweep fixInverted
        (fun p ↦ if p ∈ gammaNodes then stepOf p else 0) X_k order := rfl

/-- If `fixInverted` eliminates all element inversions after each nodal translation step, then
`updateInterfaceStep` produces an updated mesh `X_{n+1}^{k+1}` with zero inverted simplices. -/
theorem not_isInvertedSimplex_updateInterfaceStep [DecidableEq ι]
    (gammaNodes : Finset ι) (stepOf : CoordField ι d)
    (fixInverted : CoordField ι d → CoordField ι d) (mesh : Finset (Fin (d + 1) → ι))
    (hfix : ∀ X, ∀ e ∈ mesh, ¬ IsInvertedSimplex (fixInverted X ∘ e))
    {X_k : CoordField ι d} (hX_k : ∀ e ∈ mesh, ¬ IsInvertedSimplex (X_k ∘ e)) (order : List ι) :
    ∀ e ∈ mesh, ¬ IsInvertedSimplex
      (updateInterfaceStep gammaNodes stepOf fixInverted X_k order ∘ e) := by
  rw [updateInterfaceStep_def, updateInterfaceSweep_def]
  induction order generalizing X_k with
  | nil => exact hX_k
  | cons p ps ih =>
    rw [List.foldl_cons]
    exact ih (hfix _)

end MeshUpdateAndSimplex

/-! ### 6. Concrete 1D 3-Node Interface Update Witness -/

section Fin3Witness

/-- Initial 1D 3-node mesh coordinates `(0, 1/2, 1)` on `[0, 1]`. -/
def iuFin3Coord0 : CoordField (Fin 3) 1
  | 0 => EuclideanSpace.single 0 0
  | 1 => EuclideanSpace.single 0 (1 / 2)
  | 2 => EuclideanSpace.single 0 1

/-- Nodal discrete solution `(1, 0, 0)` on the 3-node mesh (`U^0 = 1 > 0`, `U^1 = U^2 = 0`). -/
def iuFin3State : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- 1D chain adjacency `0 ~ 1 ~ 2` on `Fin 3`. -/
def iuFin3Adj (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Nodal interface residual `r(φ_1, Ũ, X̃, U_n, X_n) = X̃(1)_0 - 3 / 4` locating the free boundary
at `x = 3 / 4`. -/
def iuFin3Residual (_U : Fin 3 → ℝ) (X : CoordField (Fin 3) 1)
    (_U_prev : Fin 3 → ℝ) (_X_prev : CoordField (Fin 3) 1) : ℝ :=
  X 1 0 - 3 / 4

/-- Left 1D element `(0, 1)` of the 3-node mesh. -/
def iuFin3ElemLeft : Fin 2 → Fin 3 := ![0, 1]

/-- Right 1D element `(1, 2)` of the 3-node mesh. -/
def iuFin3ElemRight : Fin 2 → Fin 3 := ![1, 2]

/-- Complete verification of Section 3.3 on the 1D 3-node mesh:
`𝒩_𝒫 = {0}`, `𝒩_𝒬 = {1, 2}`, `𝒩(Γ^h_{n+1}) = {1}`, `𝒩̄^1 = {0, 2}`, `η = 1/2` uniquely solves
`\label{eq:pbLocInterfaceSub}` on edge `1 → 2`, and Algorithm 3 (`updateInterfaceStep`) moves
node `1` from `1/2` to `3/4` with positive element Jacobians (`3/4` and `1/4`). -/
theorem fin3UpdateInterface_witness :
    nodalPhaseSet iuFin3State = ({0} : Finset (Fin 3)) ∧
    nodalEmptySet iuFin3State = ({1, 2} : Finset (Fin 3)) ∧
    interfaceCandidateNodes iuFin3Adj iuFin3State = ({1} : Finset (Fin 3)) ∧
    searchNeighborNodes ({0, 1, 2} : Finset (Fin 3))
      (interfaceCandidateNodes iuFin3Adj iuFin3State) = ({0, 2} : Finset (Fin 3)) ∧
    IsEdgeInterfaceRoot iuFin3Residual iuFin3State iuFin3Coord0 iuFin3State iuFin3Coord0
      1 2 (1 / 2) ∧
    (let X1 := updateInterfaceStep
        (interfaceCandidateNodes iuFin3Adj iuFin3State)
        (fun _ ↦ dampedEdgeTranslation xmeshDampingFactor (1 / 2)
          (edgeVector iuFin3Coord0 1 2))
        id iuFin3Coord0 [1];
      simplexJacobianDet (X1 ∘ iuFin3ElemLeft) = 3 / 4 ∧
      simplexJacobianDet (X1 ∘ iuFin3ElemRight) = 1 / 4 ∧
      nodeOnDiscreteInterface iuFin3Residual iuFin3State X1 iuFin3State iuFin3Coord0 1) := by
  have hP : nodalPhaseSet iuFin3State = ({0} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [iuFin3State]
  have hQ : nodalEmptySet iuFin3State = ({1, 2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [iuFin3State]
  have hG : interfaceCandidateNodes iuFin3Adj iuFin3State = ({1} : Finset (Fin 3)) := by
    ext i; fin_cases i
    · simp [iuFin3State]
    · simp only [mem_interfaceCandidateNodes_iff, iuFin3State, le_refl, Finset.mem_singleton,
        true_and]
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, by simp, by simp [iuFin3Adj]⟩⟩
    · simp [iuFin3State, iuFin3Adj]
  have hNbar : searchNeighborNodes ({0, 1, 2} : Finset (Fin 3))
      (interfaceCandidateNodes iuFin3Adj iuFin3State) = ({0, 2} : Finset (Fin 3)) := by
    rw [hG]; ext i; fin_cases i <;> simp
  have hroot : IsEdgeInterfaceRoot iuFin3Residual iuFin3State iuFin3Coord0
      iuFin3State iuFin3Coord0 1 2 (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp [edgeSubproblemResidual, iuFin3Residual, edgeVector, iuFin3Coord0]; norm_num
  refine ⟨hP, hQ, hG, hNbar, hroot, ?_⟩
  dsimp only
  set step := dampedEdgeTranslation xmeshDampingFactor (1 / 2) (edgeVector iuFin3Coord0 1 2)
  have hX1_0 : updateInterfaceStep (interfaceCandidateNodes iuFin3Adj iuFin3State)
      (fun _ ↦ step) id iuFin3Coord0 [1] 0 = iuFin3Coord0 0 :=
    updateInterfaceSweep_id_of_notMem _ _ [1] (by simp)
  have hX1_2 : updateInterfaceStep (interfaceCandidateNodes iuFin3Adj iuFin3State)
      (fun _ ↦ step) id iuFin3Coord0 [1] 2 = iuFin3Coord0 2 :=
    updateInterfaceSweep_id_of_notMem _ _ [1] (by simp)
  have hX1_1 : updateInterfaceStep (interfaceCandidateNodes iuFin3Adj iuFin3State)
      (fun _ ↦ step) id iuFin3Coord0 [1] 1 = iuFin3Coord0 1 + step := by
    rw [updateInterfaceStep_def,
      updateInterfaceSweep_id_of_mem_nodup _ _ (by simp) (by simp), hG]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [simplexJacobianDet, simplexEdgeMatrix, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Function.comp_apply, iuFin3ElemLeft, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, hX1_0, hX1_1]
    simp [step, iuFin3Coord0, dampedEdgeTranslation, xmeshDampingFactor, edgeVector]; norm_num
  · rw [simplexJacobianDet, simplexEdgeMatrix, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Function.comp_apply, iuFin3ElemRight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, hX1_1, hX1_2]
    simp [step, iuFin3Coord0, dampedEdgeTranslation, xmeshDampingFactor, edgeVector]; norm_num
  · rw [nodeOnDiscreteInterface, iuFin3Residual, hX1_1]
    simp [step, iuFin3Coord0, dampedEdgeTranslation, xmeshDampingFactor, edgeVector]; norm_num

/-- Concrete 1D inverted-element and flattening witness: moving node `1` past node `2` to `5/4`
inverts element `(1, 2)` (`det J = -1/4 < 0`), and translating node `1` onto node `2` flattens
element `(1, 2)` (`det J = 0`). -/
theorem fin3Inverted_flattening_witness :
    let X_inv := translateNodeCoord iuFin3Coord0 1 (EuclideanSpace.single 0 (3 / 4));
    IsInvertedSimplex (X_inv ∘ iuFin3ElemRight) ∧
    IsFlattenedSimplex
      (Function.update (X_inv ∘ iuFin3ElemRight) 0 ((X_inv ∘ iuFin3ElemRight) 1)) := by
  dsimp only
  refine ⟨?_, isFlattenedSimplex_update_zero_eq_one _⟩
  simp [IsInvertedSimplex, simplexJacobianDet, simplexEdgeMatrix, iuFin3ElemRight, iuFin3Coord0]
  norm_num

end Fin3Witness

end Papers.arxiv_2501_03083
