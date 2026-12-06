module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_03326.Homology

/-!
# Subcomplex Carrying and Homologous Chains (`arXiv:2511.03326`, Section 6.2)

Formalization of the subcomplex-carrying and homologous-chain definitions, remarks, and worked
examples in Section 6 (*Computation of Homology Group of Simplicial Complex*,
`5HomologyGroups.tex`, lines 1767–1830) of Sanjay Mishra,
*Simplicial Homology Groups* (`arXiv:2511.03326`).

## Main declarations

- **Subcomplex carrying (Definition 6.1, *Chain carried by Subcomplex*, & Example 6.4)**:
  - `Papers.arxiv_2511_03326.carriedBy_iff_vanishing_outside`,
    `Papers.arxiv_2511_03326.twoEdgeCombo`,
    `Papers.arxiv_2511_03326.twoEdgeCombo_def`,
    `Papers.arxiv_2511_03326.twoEdgeCombo_eval_e20`,
    `Papers.arxiv_2511_03326.twoEdgeCombo_isCarriedBy_twoEdgeSubcomplex`,
    `Papers.arxiv_2511_03326.twoEdgeCombo_mem_includeSubcomplex_range`,
    `Papers.arxiv_2511_03326.triangleCycle1_not_isCarriedBy_twoEdgeSubcomplex`.
- **Homologous chains (Definition 6.2, Remark 6.3, and triangle examples)**:
  - `Papers.arxiv_2511_03326.homologous_iff_boundary_sub`,
    `Papers.arxiv_2511_03326.homologousToZero_iff_boundary`,
    `Papers.arxiv_2511_03326.homologous_iff_homologyClass_eq`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain_def`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain_eq_boundary`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain_isHomologous_zero`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain_isHomologousToZero`,
    `Papers.arxiv_2511_03326.filledTriangleCycleChain_homologyClass_eq_zero`,
    `Papers.arxiv_2511_03326.triangleCycle1_not_isHomologousToZero`,
    `Papers.arxiv_2511_03326.filledTrianglePathChain`,
    `Papers.arxiv_2511_03326.filledTrianglePathChain_def`,
    `Papers.arxiv_2511_03326.filledTrianglePathChain_ne_zero`,
    `Papers.arxiv_2511_03326.filledTriangleEdge02_ne_zero`,
    `Papers.arxiv_2511_03326.filledTrianglePathChain_isHomologous_edge02`.

## Source correspondence

- `5HomologyGroups.tex` (lines 1767–1830):
  - Definition 6.1 (*Chain carried by Subcomplex*, lines 1767–1769):
    `carriedBy_iff_vanishing_outside`.
  - Example 6.4 (lines 1771–1786):
    `twoEdgeCombo`, `twoEdgeCombo_eval_e20`, `twoEdgeCombo_isCarriedBy_twoEdgeSubcomplex`,
    `twoEdgeCombo_mem_includeSubcomplex_range`, `triangleCycle1_not_isCarriedBy_twoEdgeSubcomplex`.
  - Definition 6.2 (*Homologous Chains*) & Remark 6.3 (lines 1788–1796):
    `homologous_iff_boundary_sub`, `homologousToZero_iff_boundary`,
    `homologous_iff_homologyClass_eq`.
  - Example 6.5 (lines 1798–1808) & Example 6.7 (*Chain Homologous to Zero*,
    lines 1822–1830):
    `filledTriangleCycleChain`, `filledTriangleCycleChain_eq_boundary`,
    `filledTriangleCycleChain_isHomologous_zero`,
    `filledTriangleCycleChain_isHomologousToZero`,
    `filledTriangleCycleChain_homologyClass_eq_zero`,
    `triangleCycle1_not_isHomologousToZero`.
  - Example 6.6 (*Non-zero Homologous 1-Chains*, lines 1810–1820):
    `filledTrianglePathChain`, `filledTrianglePathChain_ne_zero`,
    `filledTriangleEdge02_ne_zero`, `filledTrianglePathChain_isHomologous_edge02`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### Private helpers -/

private lemma notMem_twoEdgeSubcomplex_face_of_eq_02 {σ : triangleBoundaryComplex.OrientedSimplex 1}
    (h : σ.face.1.1 = {0, 2}) : σ.face.1.1 ∉ twoEdgeSubcomplex := by
  rw [h]
  exact pair_zero_two_notMem_twoEdgeSubcomplex

private lemma filledTri_e01_face : filledTriE01.face.1.1 = {0, 1} := by
  rw [filledTriE01_def, OrientedSimplex.ofTuple_face]
  decide

private lemma filledTri_e12_face : filledTriE12.face.1.1 = {1, 2} := by
  rw [filledTriE12_def, OrientedSimplex.ofTuple_face]
  decide

private lemma filledTri_e02_face : filledTriE02.face.1.1 = {0, 2} := by
  rw [filledTriE02_def, OrientedSimplex.ofTuple_face]
  decide

private lemma elem_zero_fin3 {K : AbstractSimplicialComplex (Fin 3)}
    {σ τ : K.OrientedSimplex 1} {s t : Finset (Fin 3)}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (ht.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans hs))

/-! ### 1. Chains carried by a subcomplex -/

section SubcomplexCarry

universe u

/-- A `p`-chain `c ∈ K.OrientedChain p` is carried by a subcomplex `L ≤ K` if and only if
`c σ = 0` for every oriented `p`-simplex `σ` whose underlying face does not belong to `L`. -/
theorem carriedBy_iff_vanishing_outside {ι : Type u} {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) {p : ℕ} (c : K.OrientedChain p) :
    c.IsCarriedBy L ↔
      (∀ σ : K.OrientedSimplex p, σ.face.1.1 ∉ L → c σ = 0) ∧
        c ∈ (includeSubcomplex hLK p).range := by
  rw [includeSubcomplex_range hLK p, mem_carriedSubgroup_iff, OrientedChain.isCarriedBy_iff,
    and_self]

/-- The `1`-chain `2[0, 1] + 3[1, 2]` on `triangleBoundaryComplex`, assigning coefficient `0` to
the third edge `[2, 0]`. -/
@[nolint defsWithUnderscore]
noncomputable def twoEdgeCombo : triangleBoundaryComplex.OrientedChain 1 :=
  2 • elementaryChain triBdryE01 + 3 • elementaryChain triBdryE12

/-- Definitional formula for `twoEdgeCombo`. -/
theorem twoEdgeCombo_def :
    twoEdgeCombo = 2 • elementaryChain triBdryE01 + 3 • elementaryChain triBdryE12 := by rfl

/-- `twoEdgeCombo` evaluates to `0` on `triBdryE20 = [2, 0]`. -/
theorem twoEdgeCombo_eval_e20 : twoEdgeCombo triBdryE20 = 0 := by
  rw [twoEdgeCombo_def]
  simp [elem_zero_fin3 triBdryE01_face triBdryE20_face (by decide),
    elem_zero_fin3 triBdryE12_face triBdryE20_face (by decide)]

/-- `twoEdgeCombo` is carried by the two-edge subcomplex `twoEdgeSubcomplex`. -/
theorem twoEdgeCombo_isCarriedBy_twoEdgeSubcomplex :
    twoEdgeCombo.IsCarriedBy twoEdgeSubcomplex := by
  rw [OrientedChain.isCarriedBy_iff]
  intro σ hσ
  rcases mem_triangleBoundaryComplex_card_two_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h
  · exfalso; apply hσ; rw [h]; exact pair_zero_one_mem_twoEdgeSubcomplex
  · exfalso; apply hσ; rw [h]; exact pair_one_two_mem_twoEdgeSubcomplex
  · have h01 : σ.face ≠ triBdryE01.face := fun heq ↦
      (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1})
        (h.symm.trans ((congrArg (fun c ↦ c.1.1) heq).trans triBdryE01_face))
    have h12 : σ.face ≠ triBdryE12.face := fun heq ↦
      (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2})
        (h.symm.trans ((congrArg (fun c ↦ c.1.1) heq).trans triBdryE12_face))
    rw [twoEdgeCombo_def]
    simp [elementaryChain_apply_of_ne_face h01, elementaryChain_apply_of_ne_face h12]

/-- Equivalently, `twoEdgeCombo` lies in the image of `includeSubcomplex` from
`twoEdgeSubcomplex` into `triangleBoundaryComplex`. -/
theorem twoEdgeCombo_mem_includeSubcomplex_range :
    twoEdgeCombo ∈
      (includeSubcomplex twoEdgeSubcomplex_le_triangleBoundaryComplex 1).range := by
  rw [includeSubcomplex_range twoEdgeSubcomplex_le_triangleBoundaryComplex 1,
    mem_carriedSubgroup_iff]
  exact twoEdgeCombo_isCarriedBy_twoEdgeSubcomplex

/-- Negative check: the fundamental `1`-cycle `triangleCycle1 = [0, 1] + [1, 2] + [2, 0]` is not
carried by `twoEdgeSubcomplex`, since its coefficient on `[2, 0] ∉ twoEdgeSubcomplex` is `1 ≠ 0`.
-/
theorem triangleCycle1_not_isCarriedBy_twoEdgeSubcomplex :
    ¬ triangleCycle1.IsCarriedBy twoEdgeSubcomplex := by
  rw [OrientedChain.isCarriedBy_iff]
  intro h
  have heval := h triBdryE20 (notMem_twoEdgeSubcomplex_face_of_eq_02 triBdryE20_face)
  rw [triangleCycle1_def, OrientedChain.add_apply, OrientedChain.add_apply,
    elem_zero_fin3 triBdryE01_face triBdryE20_face (by decide),
    elem_zero_fin3 triBdryE12_face triBdryE20_face (by decide),
    elementaryChain_apply_self] at heval
  norm_num at heval

end SubcomplexCarry

/-! ### 2. Homologous chains and filled-triangle examples -/

section HomologousChains

universe u

/-- Two `p`-chains `c₁, c₂ ∈ K.OrientedChain p` are homologous if and only if
`c₁ - c₂ = orientedBoundary K p d` for some `(p + 1)`-chain `d`. -/
theorem homologous_iff_boundary_sub {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ : K.OrientedChain p) :
    c₁.IsHomologous c₂ ↔
      ∃ d : K.OrientedChain (p + 1), c₁ - c₂ = orientedBoundary K p d := by
  rw [OrientedChain.isHomologous_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- A `p`-chain `c` is homologous to zero if and only if `c = orientedBoundary K p d` for some
`(p + 1)`-chain `d`. -/
theorem homologousToZero_iff_boundary {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) :
    c.IsHomologousToZero ↔
      ∃ d : K.OrientedChain (p + 1), c = orientedBoundary K p d := by
  rw [OrientedChain.isHomologousToZero_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Two `p`-cycles `z₁, z₂ ∈ K.orientedCycles p` represent the same homology class in
`K.OrientedHomology p` if and only if they are homologous. -/
theorem homologous_iff_homologyClass_eq {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z₁ z₂ : K.orientedCycles p) :
    z₁.1.IsHomologous z₂.1 ↔ orientedHomologyClass z₁ = orientedHomologyClass z₂ :=
  (orientedHomologyClass_eq_iff_isHomologous z₁ z₂).symm

/-- The boundary `1`-chain `c = [1, 2] - [0, 2] + [0, 1]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def filledTriangleCycleChain : filledTriangleComplex.OrientedChain 1 :=
  elementaryChain filledTriE12 - elementaryChain filledTriE02 + elementaryChain filledTriE01

/-- Definitional formula for `filledTriangleCycleChain`. -/
theorem filledTriangleCycleChain_def :
    filledTriangleCycleChain =
      elementaryChain filledTriE12 - elementaryChain filledTriE02 +
        elementaryChain filledTriE01 := by rfl

/-- `filledTriangleCycleChain` equals `∂₂([0, 1, 2])` in `filledTriangleComplex`. -/
theorem filledTriangleCycleChain_eq_boundary :
    filledTriangleCycleChain =
      orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle012) :=
  boundary_filledTriangle_012.symm

/-- On `filledTriangleComplex`, `c = [1, 2] - [0, 2] + [0, 1]` and `c' = 0` are homologous
`1`-chains since `c - 0 = ∂₂([0, 1, 2])`. -/
theorem filledTriangleCycleChain_isHomologous_zero :
    filledTriangleCycleChain.IsHomologous (0 : filledTriangleComplex.OrientedChain 1) := by
  rw [OrientedChain.isHomologous_iff, sub_zero]
  exact ⟨elementaryChain orientedTriangle012, filledTriangleCycleChain_eq_boundary.symm⟩

/-- On `filledTriangleComplex`, `c = [1, 2] - [0, 2] + [0, 1]` is homologous to zero. -/
theorem filledTriangleCycleChain_isHomologousToZero :
    filledTriangleCycleChain.IsHomologousToZero :=
  (OrientedChain.isHomologous_zero_right filledTriangleCycleChain).mp
    filledTriangleCycleChain_isHomologous_zero

/-- As a `1`-cycle in `filledTriangleComplex`, `filledTriangleCycleChain` represents the zero
class in `H_1(filledTriangleComplex)`. -/
theorem filledTriangleCycleChain_homologyClass_eq_zero :
    orientedHomologyClass (K := filledTriangleComplex) (p := 1)
      ⟨filledTriangleCycleChain, by
        rw [mem_orientedCycles_succ_iff, filledTriangleCycleChain_eq_boundary]
        exact orientedBoundary_orientedBoundary filledTriangleComplex 0
          (elementaryChain orientedTriangle012)⟩ = 0 := by
  rw [orientedHomologyClass_eq_zero_iff]
  exact filledTriangleCycleChain_isHomologousToZero

/-- By contrast, on the hollow triangle `triangleBoundaryComplex`, the fundamental `1`-cycle
`triangleCycle1` is not homologous to zero and defines a nonzero homology class in
`H_1(triangleBoundaryComplex)`. -/
theorem triangleCycle1_not_isHomologousToZero :
    ¬ triangleCycle1.IsHomologousToZero ∧
      orientedHomologyClass (K := triangleBoundaryComplex) (p := 1)
        ⟨triangleCycle1, triangleCycle1_mem_cycles.1⟩ ≠ 0 := by
  have hnot : ¬ triangleCycle1.IsHomologousToZero := by
    intro h
    have heq : triangleCycle1 = 0 := by
      have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
        isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
      have hbot := orientedBoundaries_eq_bot_of_isEmpty triangleBoundaryComplex 1
      rw [OrientedChain.isHomologousToZero_def, hbot, AddSubgroup.mem_bot] at h
      exact h
    have hev := congrArg (fun c : triangleBoundaryComplex.OrientedChain 1 ↦ c triBdryE01) heq
    rw [triangleCycle1_def, OrientedChain.add_apply, OrientedChain.add_apply,
      elementaryChain_apply_self, elem_zero_fin3 triBdryE12_face triBdryE01_face (by decide),
      elem_zero_fin3 triBdryE20_face triBdryE01_face (by decide),
      OrientedChain.zero_apply] at hev
    norm_num at hev
  refine ⟨hnot, ?_⟩
  rw [ne_eq, orientedHomologyClass_eq_zero_iff]
  exact hnot

/-- The open two-edge `1`-chain `[1, 2] + [0, 1]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def filledTrianglePathChain : filledTriangleComplex.OrientedChain 1 :=
  elementaryChain filledTriE12 + elementaryChain filledTriE01

/-- Definitional formula for `filledTrianglePathChain`. -/
theorem filledTrianglePathChain_def :
    filledTrianglePathChain = elementaryChain filledTriE12 + elementaryChain filledTriE01 := by rfl

/-- `filledTrianglePathChain` is nonzero. -/
theorem filledTrianglePathChain_ne_zero : filledTrianglePathChain ≠ 0 := by
  intro h
  have hev := congrArg (fun c : filledTriangleComplex.OrientedChain 1 ↦ c filledTriE12) h
  rw [filledTrianglePathChain_def, OrientedChain.add_apply, elementaryChain_apply_self,
    elem_zero_fin3 filledTri_e01_face filledTri_e12_face (by decide),
    OrientedChain.zero_apply] at hev
  norm_num at hev

/-- `elementaryChain filledTriE02` is nonzero. -/
theorem filledTriangleEdge02_ne_zero : elementaryChain filledTriE02 ≠ 0 :=
  elementaryChain_ne_zero filledTriE02

/-- On `filledTriangleComplex`, the two nonzero `1`-chains `[1, 2] + [0, 1]` and `[0, 2]` are
homologous since `([1, 2] + [0, 1]) - [0, 2] = ∂₂([0, 1, 2])`. -/
theorem filledTrianglePathChain_isHomologous_edge02 :
    filledTrianglePathChain.IsHomologous (elementaryChain filledTriE02) := by
  rw [OrientedChain.isHomologous_iff]
  refine ⟨elementaryChain orientedTriangle012, ?_⟩
  rw [boundary_filledTriangle_012, filledTrianglePathChain_def]
  abel

end HomologousChains

end Papers.arxiv_2511_03326
