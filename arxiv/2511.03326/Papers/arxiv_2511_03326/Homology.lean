module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Homology
public import Papers.arxiv_2511_03326.Boundary

import Mathlib.Data.Fin.VecNotation

/-!
# Oriented Homology Groups, Cycles, and Boundaries (`arXiv:2511.03326`, Section 5)

Formalization of Section 5 (*Homology Groups*) of Sanjay Mishra, *Simplicial Homology Groups*
(`5HomologyGroups.tex`, `arXiv:2511.03326`). Develops oriented
`p`-cycles `Z_p(K)`, oriented `p`-boundaries `B_p(K)`, the inclusion `B_p(K) ≤ Z_p(K)`, the
quotient homology group `H_p(K) = Z_p(K) / B_p(K)` as an abelian group, the worked `1`-cycle and
`2`-cycle examples on the triangle and tetrahedron, the `1`-boundary group on the filled triangle,
erratum analysis for the tetrahedron `2`-boundaries example, and the topological interpretation
witnesses `H_0(⊥) ≃+ ℤ × ℤ`, `H_1(∂Δ²) ≃+ ℤ`, and `H_2(∂Δ³) ≃+ ℤ`.

## Main declarations

- **Cycles, boundaries, and homology groups**:
  - `Papers.arxiv_2511_03326.isCycle_iff_boundary_eq_zero`,
    `Papers.arxiv_2511_03326.cycleGroup_eq_ker`,
    `Papers.arxiv_2511_03326.cycleGroupInt_eq_ker`,
    `Papers.arxiv_2511_03326.boundaryGroup_eq_range`,
    `Papers.arxiv_2511_03326.boundaryGroup_le_cycleGroup`,
    `Papers.arxiv_2511_03326.boundaryGroupInt_le_cycleGroupInt`,
    `Papers.arxiv_2511_03326.homologyGroup_wellDefined`,
    `Papers.arxiv_2511_03326.homologyGroup_eq_quotient`.
- **Worked cycle examples**:
  - `Papers.arxiv_2511_03326.triangleCycle1`,
    `Papers.arxiv_2511_03326.triangleCycle1_def`,
    `Papers.arxiv_2511_03326.boundary_triangleCycle1_eq_zero`,
    `Papers.arxiv_2511_03326.triangleCycle1_mem_cycles`,
    `Papers.arxiv_2511_03326.boundary_triBdryE01_ne_flipped`,
    `Papers.arxiv_2511_03326.filledTriangleCycle1_mem_cycles`,
    `Papers.arxiv_2511_03326.tetrahedronCycle2`,
    `Papers.arxiv_2511_03326.tetrahedronCycle2_def`,
    `Papers.arxiv_2511_03326.boundary_tetrahedronCycle2_eq_zero`,
    `Papers.arxiv_2511_03326.tetrahedronCycle2_mem_cycles`.
- **Worked boundary examples and tetrahedron erratum checks**:
  - `Papers.arxiv_2511_03326.boundary_filledTriangle_012_in_edges`,
    `Papers.arxiv_2511_03326.filledTriangle_boundaries1_eq_span`,
    `Papers.arxiv_2511_03326.filledTriangle_boundaries1_eq_zsmul`,
    `Papers.arxiv_2511_03326.tetFaceBoundarySum1`,
    `Papers.arxiv_2511_03326.tetFaceBoundary1_cyclic`,
    `Papers.arxiv_2511_03326.tetrahedron_boundaries2_eq_zsmul`,
    `Papers.arxiv_2511_03326.tetrahedronBoundaries2EquivInt`,
    `Papers.arxiv_2511_03326.tetrahedron_boundaries1_not_cyclic`,
    `Papers.arxiv_2511_03326.tetrahedron_boundaries1_span_eq_boundaries1`.
- **Topological interpretation witnesses**:
  - `Papers.arxiv_2511_03326.botFin2Homology0Equiv`,
    `Papers.arxiv_2511_03326.triangleBoundaryHomology1Equiv`,
    `Papers.arxiv_2511_03326.tetrahedronBoundaryComplex`,
    `Papers.arxiv_2511_03326.tetrahedronBoundaryComplex_def`,
    `Papers.arxiv_2511_03326.mem_tetrahedronBoundaryComplex_iff`,
    `Papers.arxiv_2511_03326.tetrahedronBoundary_boundaries2_eq_bot`,
    `Papers.arxiv_2511_03326.tetrahedronBoundary_cycles2_eq_zsmul`,
    `Papers.arxiv_2511_03326.tetrahedronBoundaryHomology2Equiv`.

## Source correspondence

- `5HomologyGroups.tex`
  (Section 5, *Homology Groups*, lines 1098–1330):
  - Definition 5.1 (*$p$-cycles*, lines 1100–1106):
    `isCycle_iff_boundary_eq_zero`.
  - Definition 5.2 (*Cycle Group of $p$-cycles*) and Remark 5.3 (lines 1117–1127):
    `cycleGroup_eq_ker`, `cycleGroupInt_eq_ker`.
  - Example 5.1 (*1-Cycle*, lines 1129–1145):
    `triangleCycle1`, `boundary_triangleCycle1_eq_zero`, `triangleCycle1_mem_cycles`,
    `boundary_triBdryE01_ne_flipped`, `filledTriangleCycle1_mem_cycles`.
  - Example 5.2 (*2-Cycle*, lines 1147–1191):
    `tetrahedronCycle2`, `boundary_tetrahedronCycle2_eq_zero`, `tetrahedronCycle2_mem_cycles`.
  - Definition 5.4 (*Group of $p$-Boundaries*, lines 1193–1198):
    `boundaryGroup_eq_range`.
  - Example 5.3 (*1-Boundary on a Triangle*, lines 1200–1225):
    `boundary_filledTriangle_012_in_edges`, `filledTriangle_boundaries1_eq_span`,
    `filledTriangle_boundaries1_eq_zsmul`.
  - Example 5.4 (*2-Boundaries of a Tetrahedron*, lines 1227–1249):
    `tetFaceBoundarySum1`, `tetFaceBoundary1_cyclic`,
    `tetrahedron_boundaries2_eq_zsmul`, `tetrahedronBoundaries2EquivInt`,
    `tetrahedron_boundaries1_not_cyclic`, `tetrahedron_boundaries1_span_eq_boundaries1`.
  - Theorem 5.5 (*$B_p(K) \subseteq Z_p(K)$*, lines 1251–1270):
    `boundaryGroup_le_cycleGroup`, `boundaryGroupInt_le_cycleGroupInt`.
  - Definition 5.6 (*Homology Group*) and Theorem 5.7 (lines 1272–1281,
    1312–1330):
    `homologyGroup_wellDefined`, `homologyGroup_eq_quotient`.
  - Answer and Figure 3 (*Interpretation of Homology Group $H_p(K)$*, lines 1288–1308):
    `botFin2Homology0Equiv`, `triangleBoundaryHomology1Equiv`,
    `tetrahedronBoundaryComplex`, `tetrahedronBoundaryHomology2Equiv`.

## Formalization Notes

- In Example 5.1 (*1-Cycle*, lines 1130–1144), the source refers to a triangle on
  $\{\mathbf{a}_0, \mathbf{a}_1, \mathbf{a}_2\}$ as a tetrahedron, prints
  $\partial_1([\mathbf{a}_i, \mathbf{a}_j]) = [\mathbf{a}_i] - [\mathbf{a}_j]$ with opposite
  signs to the boundary definition (`boundary_triBdryE01_ne_flipped`), and writes $c \in Z_2(K)$
  for the `1`-chain $c = \sigma_1 + \sigma_2 + \sigma_3$; $c$ lies in $Z_1(K) \subseteq C_1(K)$
  (`triangleCycle1_mem_cycles`), whereas $c$ does not even inhabit the `2`-chain group $C_2(K)$
  (and on `triangleBoundaryComplex`, $C_2$ is `Subsingleton`).
- In Example 5.4 (*2-Boundaries of a Tetrahedron*, lines 1227–1249), the source computes
  $\partial_2(\sigma_i)$ on the four `2`-faces $\sigma_1, \dots, \sigma_4$ of the tetrahedron and
  labels their integer span in $C_1(K)$ as the `2`-boundary group $B_2(K)$ instead of the
  `1`-boundary group $B_1(K)$ (`tetrahedron_boundaries1_span_eq_boundaries1`). On
  `tetrahedronComplex`, the true `2`-boundary group $B_2(K) = \mathrm{im}(\partial_3)$ is
  isomorphic to `ℤ` generated by the `2`-cycle `∂_3([0, 1, 2, 3])`
  (`tetrahedronBoundaries2EquivInt`), whereas the span of $\partial_2(\sigma_1), \dots,
  \partial_2(\sigma_4)$ equals $B_1(K)$ and is not cyclic
  (`tetrahedron_boundaries1_not_cyclic`).
- In Definition 5.4 (*Group of $p$-Boundaries*, line 1195), $\partial_{P+1}$ capitalizes the degree
  index $p$.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

universe u

/-! ### Private helpers -/

private lemma orientedSimplex_eq_or_opp_of_face {ι : Type*}
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    {σ τ : K.OrientedSimplex p} (hface : σ.face = τ.face) :
    σ = τ ∨ σ = τ.opposite hp := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  rcases SimplexOrientation.eq_or_eq_opposite hp ω ω' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma orientedSimplex_zero_eq_of_face {ι : Type*}
    {K : AbstractSimplicialComplex ι} {σ τ : K.OrientedSimplex 0}
    (hface : σ.face = τ.face) : σ = τ := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω')

private lemma elem_zero_of_face {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (ht.symm.trans ((congrArg (fun x ↦ x.1.1) h).trans hs))

private lemma ofTuple_comp_eq' {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p : ℕ} {g₁ g₂ : Fin (p + 1) → ι}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K)
    (h : ∀ i : Fin (p + 1), g₁ i = g₂ i) :
    OrientedSimplex.ofTuple K g₁ hg₁ hK₁ = OrientedSimplex.ofTuple K g₂ hg₂ hK₂ :=
  (OrientedSimplex.ofTuple_eq_ofTuple_iff K hg₁ hg₂ hK₁ hK₂).mpr
    ⟨1, Subgroup.one_mem _, funext h⟩

private lemma ofTuple_eq_opp_swap01 {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {x y : ι} (injxy : Function.Injective ![x, y]) (hxy : Finset.univ.image ![x, y] ∈ K)
    (injyx : Function.Injective ![y, x]) (hyx : Finset.univ.image ![y, x] ∈ K) :
    OrientedSimplex.ofTuple K ![y, x] injyx hyx =
      (OrientedSimplex.ofTuple K ![x, y] injxy hxy).opposite (by omega) := by
  rw [OrientedSimplex.opposite_ofTuple]
  exact ofTuple_comp_eq' K _ _ _ _ fun i ↦ by fin_cases i <;> rfl

/-! ### 1. Cycles, boundaries, and homology groups -/

section DefinitionsAndWellDefinedness

variable {ι : Type u}

/-- A `p`-chain `c ∈ C_p(K)` is a `p`-cycle (`c ∈ Z_p(K)`) iff its boundary is zero (`∂_p(c) = 0`,
vacuously true in degree `p = 0`). -/
theorem isCycle_iff_boundary_eq_zero (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.OrientedChain p) :
    c ∈ K.orientedCycles p ↔
      match p with
      | 0 => True
      | q + 1 => orientedBoundary K q c = 0 := by
  cases p with
  | zero => exact iff_of_true (K.mem_orientedCycles_zero c) trivial
  | succ q => exact K.mem_orientedCycles_succ_iff c

/-- The cycle group `Z_p(K)` is the kernel of `orientedBoundary K q` in positive degree
`p = q + 1`, and equals `⊤` in degree `0`. -/
theorem cycleGroup_eq_ker (K : AbstractSimplicialComplex ι) (q : ℕ) :
    K.orientedCycles (q + 1) = (orientedBoundary K q).ker ∧
      K.orientedCycles 0 = ⊤ :=
  ⟨K.orientedCycles_succ q, K.orientedCycles_zero⟩

/-- In the `ℤ`-graded formulation, `Z_p(K) = ker(orientedBoundaryInt K p)` for every `p : ℤ`. -/
theorem cycleGroupInt_eq_ker (K : AbstractSimplicialComplex ι) (p : ℤ) :
    K.orientedCyclesInt p = (orientedBoundaryInt K p).ker :=
  K.orientedCyclesInt_def p

/-- The group of `p`-boundaries `B_p(K)` is the range (image) of `orientedBoundary K p`. -/
theorem boundaryGroup_eq_range (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p = (orientedBoundary K p).range :=
  K.orientedBoundaries_def p

/-- Every `p`-boundary is a `p`-cycle (`B_p(K) ≤ Z_p(K)`) for all `p : ℕ`. -/
theorem boundaryGroup_le_cycleGroup (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p ≤ K.orientedCycles p :=
  K.orientedBoundaries_le_orientedCycles p

/-- Every `ℤ`-graded `p`-boundary is a `p`-cycle (`B_p(K) ≤ Z_p(K)`) for all `p : ℤ`. -/
theorem boundaryGroupInt_le_cycleGroupInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    K.orientedBoundariesInt p ≤ K.orientedCyclesInt p :=
  K.orientedBoundariesInt_le_orientedCyclesInt p

/-- Well-definedness of `H_p(K) = Z_p(K) / B_p(K)`: `B_p(K) ≤ Z_p(K)` (`∂_p ∘ ∂_{p+1} = 0`),
`H_p(K)` carries a canonical abelian group structure, and `orientedHomologyClassHom K p` is a
surjective group homomorphism with kernel `B_p(K)`. -/
theorem homologyGroup_wellDefined (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p ≤ K.orientedCycles p ∧
      Function.Surjective (orientedHomologyClassHom K p) ∧
      (∀ z : K.orientedCycles p,
        orientedHomologyClassHom K p z = 0 ↔ z.1 ∈ K.orientedBoundaries p) :=
  ⟨K.orientedBoundaries_le_orientedCycles p,
   K.orientedHomologyClass_surjective p,
   fun z ↦ K.orientedHomologyClass_eq_zero_iff z⟩

/-- Every element of `K.OrientedHomology p` is a coset `orientedHomologyClass z` for some
`z ∈ K.orientedCycles p`, and two cycles give the same homology class iff their difference is in
`K.orientedBoundaries p`. -/
theorem homologyGroup_eq_quotient (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (∀ x : K.OrientedHomology p, ∃ z : K.orientedCycles p, orientedHomologyClass z = x) ∧
      (∀ z₁ z₂ : K.orientedCycles p,
        orientedHomologyClass z₁ = orientedHomologyClass z₂ ↔
          z₁.1 - z₂.1 ∈ K.orientedBoundaries p) :=
  ⟨K.orientedHomologyClass_surjective p,
   fun z₁ z₂ ↦ K.orientedHomologyClass_eq_iff z₁ z₂⟩

end DefinitionsAndWellDefinedness

/-! ### 2. Worked `1`-cycle and `2`-cycle examples -/

section CycleExamples

/-- The triangle boundary `1`-chain `[0, 1] + [1, 2] + [2, 0]` on `triangleBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleCycle1 : triangleBoundaryComplex.OrientedChain 1 :=
  elementaryChain triBdryE01 + elementaryChain triBdryE12 + elementaryChain triBdryE20

/-- Definitional formula for `triangleCycle1`. -/
theorem triangleCycle1_def :
    triangleCycle1 =
      elementaryChain triBdryE01 + elementaryChain triBdryE12 + elementaryChain triBdryE20 := by rfl

private lemma boundary_triBdryE01 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE01) =
      elementaryChain triBdryV1 - elementaryChain triBdryV0 := by
  have hm0 : Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 3)) = {0} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  have hm1 : Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 3)) = {1} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  rw [triBdryE01_def, orientedBoundary_elementaryChain_zero_succ triangleBoundaryComplex ![0, 1]
    (by decide) _ hm1 hm0]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV1_face]; decide))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV0_face]; decide))))

private lemma boundary_triBdryE12 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE12) =
      elementaryChain triBdryV2 - elementaryChain triBdryV1 := by
  have hm1 : Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 3)) = {1} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  have hm2 : Finset.univ.image (fun _ : Fin 1 ↦ (2 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (2 : Fin 3)) = {2} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  rw [triBdryE12_def, orientedBoundary_elementaryChain_zero_succ triangleBoundaryComplex ![1, 2]
    (by decide) _ hm2 hm1]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV2_face]; decide))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV1_face]; decide))))

private lemma boundary_triBdryE20 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE20) =
      elementaryChain triBdryV0 - elementaryChain triBdryV2 := by
  have hm0 : Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 3)) = {0} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  have hm2 : Finset.univ.image (fun _ : Fin 1 ↦ (2 : Fin 3)) ∈ triangleBoundaryComplex := by
    rw [show Finset.univ.image (fun _ : Fin 1 ↦ (2 : Fin 3)) = {2} from by decide,
      mem_triangleBoundaryComplex_iff]; decide
  rw [triBdryE20_def, orientedBoundary_elementaryChain_zero_succ triangleBoundaryComplex ![2, 0]
    (by decide) _ hm0 hm2]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV0_face]; decide))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face _ _ _ _).trans
        (by rw [triBdryV2_face]; decide))))

/-- On `triangleBoundaryComplex`, `∂₁([0, 1] + [1, 2] + [2, 0]) = 0`. -/
theorem boundary_triangleCycle1_eq_zero :
    orientedBoundary triangleBoundaryComplex 0 triangleCycle1 = 0 := by
  rw [triangleCycle1_def, map_add, map_add, boundary_triBdryE01, boundary_triBdryE12,
    boundary_triBdryE20]
  abel

/-- `triangleCycle1` is a `1`-cycle (`c ∈ Z_1(triangleBoundaryComplex)`), whereas
`triangleBoundaryComplex.OrientedChain 2` is trivial (`Subsingleton`), documenting the degree-index
slip writing `$c \in Z_2(K)$` in Example 5.1 (*1-Cycle*). -/
theorem triangleCycle1_mem_cycles :
    triangleCycle1 ∈ triangleBoundaryComplex.orientedCycles 1 ∧
      Subsingleton (triangleBoundaryComplex.OrientedChain 2) := by
  refine ⟨(triangleBoundaryComplex.mem_orientedCycles_succ_iff triangleCycle1).mpr
      boundary_triangleCycle1_eq_zero, ?_⟩
  have := isEmpty_realizationCell_triangleBoundaryComplex (n := 2) (le_refl 2)
  exact subsingleton_orientedChain_of_isEmpty triangleBoundaryComplex 2

/-- The boundary `∂₁([0, 1]) = [1] - [0]` does not equal `[0] - [1]` (the flipped termwise signs
printed in Example 5.1 (*1-Cycle*) before cancelling to `0`). -/
theorem boundary_triBdryE01_ne_flipped :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE01) ≠
      elementaryChain triBdryV0 - elementaryChain triBdryV1 := by
  intro h
  have hev := congrArg (fun c : triangleBoundaryComplex.OrientedChain 0 ↦ c triBdryV0) h
  rw [boundary_triBdryE01] at hev
  simp [elem_zero_of_face triBdryV1_face triBdryV0_face (by decide)] at hev

/-- The corresponding `1`-chain `[0, 1] + [1, 2] - [0, 2]` on `filledTriangleComplex` is also a
`1`-cycle (`Z_1(filledTriangleComplex)`), matching `∂₂([0, 1, 2])`. -/
theorem filledTriangleCycle1_mem_cycles :
    elementaryChain filledTriE01 + elementaryChain filledTriE12 - elementaryChain filledTriE02 ∈
      filledTriangleComplex.orientedCycles 1 := by
  rw [← show orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle012) =
      elementaryChain filledTriE01 + elementaryChain filledTriE12 -
        elementaryChain filledTriE02 by rw [boundary_filledTriangle_012]; abel]
  exact filledTriangleComplex.orientedBoundaries_le_orientedCycles 1 ⟨_, rfl⟩

/-- The tetrahedron boundary `2`-chain `[0, 1, 2] - [0, 1, 3] + [0, 2, 3] - [1, 2, 3]` on
`tetrahedronComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetrahedronCycle2 : tetrahedronComplex.OrientedChain 2 :=
  elementaryChain tetF012 - elementaryChain tetF013 +
    elementaryChain tetF023 - elementaryChain tetF123

/-- Definitional formula for `tetrahedronCycle2`. -/
theorem tetrahedronCycle2_def :
    tetrahedronCycle2 =
      elementaryChain tetF012 - elementaryChain tetF013 +
        elementaryChain tetF023 - elementaryChain tetF123 := by rfl

private lemma boundary_tetF012 :
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) =
      elementaryChain tetE12 - elementaryChain tetE02 + elementaryChain tetE01 := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((![0, 1, 2] : Fin 3 → Fin 4) ∘ i.succAbove) ∈ tetrahedronComplex :=
    fun _ ↦ by rw [mem_tetrahedronComplex_iff]; exact Finset.univ_nonempty.image _
  rw [tetF012_def,
    orientedBoundary_elementaryChain_ofTuple tetrahedronComplex ![0, 1, 2] (by decide) _ hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = tetE12 from by
      rw [tetE12_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = tetE02 from by
      rw [tetE02_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = tetE01 from by
      rw [tetE01_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma boundary_tetF013 :
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) =
      elementaryChain tetE13 - elementaryChain tetE03 + elementaryChain tetE01 := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((![0, 1, 3] : Fin 3 → Fin 4) ∘ i.succAbove) ∈ tetrahedronComplex :=
    fun _ ↦ by rw [mem_tetrahedronComplex_iff]; exact Finset.univ_nonempty.image _
  rw [tetF013_def,
    orientedBoundary_elementaryChain_ofTuple tetrahedronComplex ![0, 1, 3] (by decide) _ hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 3] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = tetE13 from by
      rw [tetE13_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 3] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = tetE03 from by
      rw [tetE03_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 3] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = tetE01 from by
      rw [tetE01_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma boundary_tetF023 :
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF023) =
      elementaryChain tetE23 - elementaryChain tetE03 + elementaryChain tetE02 := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((![0, 2, 3] : Fin 3 → Fin 4) ∘ i.succAbove) ∈ tetrahedronComplex :=
    fun _ ↦ by rw [mem_tetrahedronComplex_iff]; exact Finset.univ_nonempty.image _
  rw [tetF023_def,
    orientedBoundary_elementaryChain_ofTuple tetrahedronComplex ![0, 2, 3] (by decide) _ hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 2, 3] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = tetE23 from by
      rw [tetE23_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 2, 3] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = tetE03 from by
      rw [tetE03_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 2, 3] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = tetE02 from by
      rw [tetE02_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma boundary_tetF123 :
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF123) =
      elementaryChain tetE23 - elementaryChain tetE13 + elementaryChain tetE12 := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((![1, 2, 3] : Fin 3 → Fin 4) ∘ i.succAbove) ∈ tetrahedronComplex :=
    fun _ ↦ by rw [mem_tetrahedronComplex_iff]; exact Finset.univ_nonempty.image _
  rw [tetF123_def,
    orientedBoundary_elementaryChain_ofTuple tetrahedronComplex ![1, 2, 3] (by decide) _ hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple tetrahedronComplex
        (![1, 2, 3] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = tetE23 from by
      rw [tetE23_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![1, 2, 3] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = tetE13 from by
      rw [tetE13_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![1, 2, 3] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = tetE12 from by
      rw [tetE12_def]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

/-- On `tetrahedronComplex`, `∂₂([0, 1, 2] - [0, 1, 3] + [0, 2, 3] - [1, 2, 3]) = 0`. -/
theorem boundary_tetrahedronCycle2_eq_zero :
    orientedBoundary tetrahedronComplex 1 tetrahedronCycle2 = 0 := by
  rw [tetrahedronCycle2_def, map_sub, map_add, map_sub, boundary_tetF012, boundary_tetF013,
    boundary_tetF023, boundary_tetF123]
  abel

/-- `tetrahedronCycle2` belongs to the `2`-cycle group `Z_2(tetrahedronComplex)`. -/
theorem tetrahedronCycle2_mem_cycles :
    tetrahedronCycle2 ∈ tetrahedronComplex.orientedCycles 2 :=
  (tetrahedronComplex.mem_orientedCycles_succ_iff tetrahedronCycle2).mpr
    boundary_tetrahedronCycle2_eq_zero

end CycleExamples

/-! ### 3. Worked boundary examples and tetrahedron erratum checks -/

section BoundaryExamples

private lemma filledTriangle_simplices_two_eq_or
    (σ : filledTriangleComplex.OrientedSimplex 2) :
    σ = orientedTriangle012 ∨ σ = orientedTriangle012.opposite (by omega) := by
  have hface : σ.face = orientedTriangle012.face :=
    RealizationCell.ext
      ((mem_filledTriangleComplex_card_three_iff.mp ⟨σ.face.1.2, σ.face.2⟩).trans
        orientedTriangle012_face.symm)
  exact orientedSimplex_eq_or_opp_of_face (by omega) hface

private lemma filledTriangle_chain2_eq_zsmul (d : filledTriangleComplex.OrientedChain 2) :
    d = d orientedTriangle012 • elementaryChain orientedTriangle012 := by
  refine OrientedChain.ext_apply fun σ ↦ ?_
  rw [OrientedChain.zsmul_apply, smul_eq_mul]
  rcases filledTriangle_simplices_two_eq_or σ with rfl | rfl
  · simp
  · rw [OrientedChain.map_opposite_eq_neg, elementaryChain_apply_opposite (by omega)]
    ring

/-- On `filledTriangleComplex`, using `[0, 2] = -[2, 0]`, the boundary of `[0, 1, 2]` equals
`σ₁ + σ₂ + σ₃ = [0, 1] + [1, 2] + [2, 0]`. -/
theorem boundary_filledTriangle_012_in_edges :
    let e20 := OrientedSimplex.ofTuple filledTriangleComplex ![2, 0] (by decide)
      (by rw [mem_filledTriangleComplex_iff]; decide)
    e20 = filledTriE02.opposite (by omega) ∧
      orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle012) =
        elementaryChain filledTriE01 + elementaryChain filledTriE12 + elementaryChain e20 := by
  intro e20
  have hopp : e20 = filledTriE02.opposite (by omega) := by
    rw [filledTriE02_def]
    exact ofTuple_eq_opp_swap01 filledTriangleComplex _ _ _ _
  refine ⟨hopp, ?_⟩
  rw [hopp, elementaryChain_opposite (by omega), boundary_filledTriangle_012]
  abel

/-- On `filledTriangleComplex`, the `1`-boundary group `B_1(filledTriangleComplex)` equals the
cyclic subgroup `{ n • ([0, 1] + [1, 2] + [2, 0]) | n ∈ ℤ }`. -/
theorem filledTriangle_boundaries1_eq_zsmul :
    let e20 := OrientedSimplex.ofTuple filledTriangleComplex ![2, 0] (by decide)
      (by rw [mem_filledTriangleComplex_iff]; decide)
    ∀ c : filledTriangleComplex.OrientedChain 1,
      c ∈ filledTriangleComplex.orientedBoundaries 1 ↔
        ∃ n : ℤ, c = n • (elementaryChain filledTriE01 + elementaryChain filledTriE12 +
          elementaryChain e20) := by
  intro e20 c
  obtain ⟨_, hbd⟩ := boundary_filledTriangle_012_in_edges
  rw [mem_orientedBoundaries_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨d orientedTriangle012, ?_⟩
    conv_lhs => rw [filledTriangle_chain2_eq_zsmul d]
    rw [map_zsmul, hbd]
  · rintro ⟨n, rfl⟩
    exact ⟨n • elementaryChain orientedTriangle012, by rw [map_zsmul, hbd]⟩

/-- Subgroup-span form of `B_1(filledTriangleComplex)`. -/
theorem filledTriangle_boundaries1_eq_span :
    let e20 := OrientedSimplex.ofTuple filledTriangleComplex ![2, 0] (by decide)
      (by rw [mem_filledTriangleComplex_iff]; decide)
    (filledTriangleComplex.orientedBoundaries 1).toIntSubmodule =
      Submodule.span ℤ
        {elementaryChain filledTriE01 + elementaryChain filledTriE12 + elementaryChain e20} := by
  intro e20
  ext c
  change c ∈ filledTriangleComplex.orientedBoundaries 1 ↔ _
  rw [filledTriangle_boundaries1_eq_zsmul, Submodule.mem_span_singleton]
  dsimp only [e20]
  simp only [eq_comm]

private lemma tetrahedron_simplices_three_eq_or
    (σ : tetrahedronComplex.OrientedSimplex 3) :
    σ = tetS0123 ∨ σ = tetS0123.opposite (by omega) := by
  have hface : σ.face = tetS0123.face :=
    RealizationCell.ext
      ((mem_tetrahedronComplex_card_four_iff.mp ⟨σ.face.1.2, σ.face.2⟩).trans
        tetS0123_face.symm)
  exact orientedSimplex_eq_or_opp_of_face (by omega) hface

private lemma tetrahedron_chain3_eq_zsmul (d : tetrahedronComplex.OrientedChain 3) :
    d = d tetS0123 • elementaryChain tetS0123 := by
  refine OrientedChain.ext_apply fun σ ↦ ?_
  rw [OrientedChain.zsmul_apply, smul_eq_mul]
  rcases tetrahedron_simplices_three_eq_or σ with rfl | rfl
  · simp
  · rw [OrientedChain.map_opposite_eq_neg, elementaryChain_apply_opposite (by omega)]
    ring

private lemma tetrahedron_simplices_two_eq_or (σ : tetrahedronComplex.OrientedSimplex 2) :
    (σ = tetF012 ∨ σ = tetF012.opposite (by omega)) ∨
    (σ = tetF013 ∨ σ = tetF013.opposite (by omega)) ∨
    (σ = tetF023 ∨ σ = tetF023.opposite (by omega)) ∨
    (σ = tetF123 ∨ σ = tetF123.opposite (by omega)) := by
  rcases mem_tetrahedronComplex_card_three_iff.mp ⟨σ.face.1.2, σ.face.2⟩ with h | h | h | h
  · exact Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetF012_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetF013_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetF023_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetF123_face.symm)))))

/-- Explicit boundary of the tetrahedron `2`-faces and their sum `n₁∂₂σ₁ + n₂∂₂σ₂ + n₃∂₂σ₃ +
n₄∂₂σ₄` inside `C_1(tetrahedronComplex)`. -/
@[nolint defsWithUnderscore]
noncomputable def tetFaceBoundarySum1 (n₁ n₂ n₃ n₄ : ℤ) : tetrahedronComplex.OrientedChain 1 :=
  n₁ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) +
  n₂ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) +
  n₃ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF023) +
  n₄ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF123)

/-- Definitional equation for `tetFaceBoundarySum1`. -/
theorem tetFaceBoundarySum1_def (n₁ n₂ n₃ n₄ : ℤ) :
    tetFaceBoundarySum1 n₁ n₂ n₃ n₄ =
      n₁ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) +
      n₂ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) +
      n₃ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF023) +
      n₄ • orientedBoundary tetrahedronComplex 1 (elementaryChain tetF123) := by rfl

/-- Explicit `2`-boundaries on `tetrahedronComplex`:
`B_2(tetrahedronComplex) = { n • (-tetrahedronCycle2) | n ∈ ℤ }`, generated by
`∂₃([0, 1, 2, 3])`. -/
theorem tetrahedron_boundaries2_eq_zsmul (c : tetrahedronComplex.OrientedChain 2) :
    c ∈ tetrahedronComplex.orientedBoundaries 2 ↔
      ∃ n : ℤ, c = n • (-tetrahedronCycle2) := by
  have hbd : orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123) =
      -tetrahedronCycle2 := by
    rw [boundary_tetrahedron_0123, tetrahedronCycle2_def]
    abel
  rw [mem_orientedBoundaries_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨d tetS0123, ?_⟩
    conv_lhs => rw [tetrahedron_chain3_eq_zsmul d]
    rw [map_zsmul, hbd]
  · rintro ⟨n, rfl⟩
    exact ⟨n • elementaryChain tetS0123, by rw [map_zsmul, hbd]⟩

/-- The true `2`-boundary group `B_2(tetrahedronComplex)` is cyclic (isomorphic to `ℤ`). -/
@[nolint defsWithUnderscore]
noncomputable def tetrahedronBoundaries2EquivInt :
    tetrahedronComplex.orientedBoundaries 2 ≃+ ℤ :=
  { toFun := fun b ↦ -b.1 tetF012
    invFun := fun n ↦
      ⟨n • (-tetrahedronCycle2), (tetrahedron_boundaries2_eq_zsmul _).mpr ⟨n, rfl⟩⟩
    left_inv := fun b ↦ by
      obtain ⟨n, hn⟩ := (tetrahedron_boundaries2_eq_zsmul b.1).mp b.2
      refine Subtype.ext ?_
      change (-b.1 tetF012) • (-tetrahedronCycle2) = b.1
      have hb012 : b.1 tetF012 = -n := by
        rw [hn, OrientedChain.zsmul_apply, OrientedChain.neg_apply, tetrahedronCycle2_def]
        simp [elem_zero_of_face tetF013_face tetF012_face (by decide),
          elem_zero_of_face tetF023_face tetF012_face (by decide),
          elem_zero_of_face tetF123_face tetF012_face (by decide)]
      rw [hb012, neg_neg, hn]
    right_inv := fun n ↦ by
      dsimp only
      rw [OrientedChain.zsmul_apply, OrientedChain.neg_apply, tetrahedronCycle2_def]
      simp [elem_zero_of_face tetF013_face tetF012_face (by decide),
        elem_zero_of_face tetF023_face tetF012_face (by decide),
        elem_zero_of_face tetF123_face tetF012_face (by decide)]
    map_add' := fun b₁ b₂ ↦ by simp; ring }

private lemma tetChain2_eval_of_eq (d : tetrahedronComplex.OrientedChain 2)
    (σ : tetrahedronComplex.OrientedSimplex 2) :
    (d tetF012 • elementaryChain tetF012 + d tetF013 • elementaryChain tetF013 +
      d tetF023 • elementaryChain tetF023 + d tetF123 • elementaryChain tetF123) σ = d σ := by
  rcases tetrahedron_simplices_two_eq_or σ with
      (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · simp [elem_zero_of_face tetF013_face tetF012_face (by decide),
      elem_zero_of_face tetF023_face tetF012_face (by decide),
      elem_zero_of_face tetF123_face tetF012_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetF013_face tetF012_face (by decide),
      elem_zero_of_face tetF023_face tetF012_face (by decide),
      elem_zero_of_face tetF123_face tetF012_face (by decide)]
  · simp [elem_zero_of_face tetF012_face tetF013_face (by decide),
      elem_zero_of_face tetF023_face tetF013_face (by decide),
      elem_zero_of_face tetF123_face tetF013_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetF012_face tetF013_face (by decide),
      elem_zero_of_face tetF023_face tetF013_face (by decide),
      elem_zero_of_face tetF123_face tetF013_face (by decide)]
  · simp [elem_zero_of_face tetF012_face tetF023_face (by decide),
      elem_zero_of_face tetF013_face tetF023_face (by decide),
      elem_zero_of_face tetF123_face tetF023_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetF012_face tetF023_face (by decide),
      elem_zero_of_face tetF013_face tetF023_face (by decide),
      elem_zero_of_face tetF123_face tetF023_face (by decide)]
  · simp [elem_zero_of_face tetF012_face tetF123_face (by decide),
      elem_zero_of_face tetF013_face tetF123_face (by decide),
      elem_zero_of_face tetF023_face tetF123_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetF012_face tetF123_face (by decide),
      elem_zero_of_face tetF013_face tetF123_face (by decide),
      elem_zero_of_face tetF023_face tetF123_face (by decide)]

/-- Applying `∂₂` to the four `2`-faces of `tetrahedronComplex` gives the exact `1`-boundaries
computed in `Example` (*2-Boundaries of a Tetrahedron*), and the integer span of those four
boundaries equals `B_1(tetrahedronComplex)`. -/
theorem tetrahedron_boundaries1_span_eq_boundaries1 :
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) =
      elementaryChain tetE12 - elementaryChain tetE02 + elementaryChain tetE01 ∧
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) =
      elementaryChain tetE13 - elementaryChain tetE03 + elementaryChain tetE01 ∧
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF023) =
      elementaryChain tetE23 - elementaryChain tetE03 + elementaryChain tetE02 ∧
    orientedBoundary tetrahedronComplex 1 (elementaryChain tetF123) =
      elementaryChain tetE23 - elementaryChain tetE13 + elementaryChain tetE12 ∧
    ∀ c : tetrahedronComplex.OrientedChain 1,
      c ∈ tetrahedronComplex.orientedBoundaries 1 ↔
        ∃ n₁ n₂ n₃ n₄ : ℤ, c = tetFaceBoundarySum1 n₁ n₂ n₃ n₄ := by
  refine ⟨boundary_tetF012, boundary_tetF013, boundary_tetF023, boundary_tetF123, fun c ↦ ?_⟩
  rw [mem_orientedBoundaries_iff]
  constructor
  · rintro ⟨d, rfl⟩
    have hdecomp : d =
        d tetF012 • elementaryChain tetF012 + d tetF013 • elementaryChain tetF013 +
        d tetF023 • elementaryChain tetF023 + d tetF123 • elementaryChain tetF123 :=
      (OrientedChain.ext_apply fun σ ↦ tetChain2_eval_of_eq d σ).symm
    refine ⟨d tetF012, d tetF013, d tetF023, d tetF123, ?_⟩
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_zsmul, tetFaceBoundarySum1_def]
  · rintro ⟨n₁, n₂, n₃, n₄, rfl⟩
    refine ⟨n₁ • elementaryChain tetF012 + n₂ • elementaryChain tetF013 +
      n₃ • elementaryChain tetF023 + n₄ • elementaryChain tetF123, ?_⟩
    simp only [map_add, map_zsmul, tetFaceBoundarySum1_def]

/-- Cyclic generator verification for `B_2(tetrahedronComplex)`: every element of
`B_2(tetrahedronComplex)` is an integer multiple of `∂₃([0, 1, 2, 3])`. -/
theorem tetFaceBoundary1_cyclic :
    ∀ b : tetrahedronComplex.orientedBoundaries 2,
      b = (-b.1 tetF012) • ⟨orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123),
        ⟨elementaryChain tetS0123, rfl⟩⟩ := by
  intro b
  have hb := congrArg (fun x : tetrahedronComplex.orientedBoundaries 2 ↦ x.1)
    (tetrahedronBoundaries2EquivInt.left_inv b)
  have hbd : orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123) =
      -tetrahedronCycle2 := by
    rw [boundary_tetrahedron_0123, tetrahedronCycle2_def]
    abel
  refine Subtype.ext ?_
  change b.1 = (-b.1 tetF012) • orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123)
  rw [hbd]
  exact hb.symm

/-- The `1`-boundary group `B_1(tetrahedronComplex)` (the span of `∂₂(σ₁), …, ∂₂(σ₄)`) is not
generated by any single element, and therefore cannot be isomorphic to `B_2(tetrahedronComplex)`. -/
theorem tetrahedron_boundaries1_not_cyclic :
    (¬ ∃ g : tetrahedronComplex.orientedBoundaries 1,
        ∀ b : tetrahedronComplex.orientedBoundaries 1, ∃ k : ℤ, b = k • g) ∧
      IsEmpty (tetrahedronComplex.orientedBoundaries 1 ≃+
        tetrahedronComplex.orientedBoundaries 2) := by
  have hnot : ¬ ∃ g : tetrahedronComplex.orientedBoundaries 1,
      ∀ b : tetrahedronComplex.orientedBoundaries 1, ∃ k : ℤ, b = k • g := by
    rintro ⟨g, hg⟩
    have hb1 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) ∈
        tetrahedronComplex.orientedBoundaries 1 := ⟨elementaryChain tetF012, rfl⟩
    have hb2 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) ∈
        tetrahedronComplex.orientedBoundaries 1 := ⟨elementaryChain tetF013, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hg ⟨_, hb1⟩
    obtain ⟨k₂, hk₂⟩ := hg ⟨_, hb2⟩
    have h1 := congrArg (fun x : tetrahedronComplex.orientedBoundaries 1 ↦ x.1 tetE02) hk₁
    have h2 := congrArg (fun x : tetrahedronComplex.orientedBoundaries 1 ↦ x.1 tetE02) hk₂
    have h3 := congrArg (fun x : tetrahedronComplex.orientedBoundaries 1 ↦ x.1 tetE03) hk₁
    have h4 := congrArg (fun x : tetrahedronComplex.orientedBoundaries 1 ↦ x.1 tetE03) hk₂
    have hb1_02 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) tetE02 = -1 := by
      rw [boundary_tetF012]
      simp [elem_zero_of_face tetE12_face tetE02_face (by decide),
        elem_zero_of_face tetE01_face tetE02_face (by decide)]
    have hb2_02 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) tetE02 = 0 := by
      rw [boundary_tetF013]
      simp [elem_zero_of_face tetE13_face tetE02_face (by decide),
        elem_zero_of_face tetE03_face tetE02_face (by decide),
        elem_zero_of_face tetE01_face tetE02_face (by decide)]
    have hb1_03 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) tetE03 = 0 := by
      rw [boundary_tetF012]
      simp [elem_zero_of_face tetE12_face tetE03_face (by decide),
        elem_zero_of_face tetE02_face tetE03_face (by decide),
        elem_zero_of_face tetE01_face tetE03_face (by decide)]
    have hb2_03 : orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) tetE03 = -1 := by
      rw [boundary_tetF013]
      simp [elem_zero_of_face tetE13_face tetE03_face (by decide),
        elem_zero_of_face tetE01_face tetE03_face (by decide)]
    change orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) tetE02 =
      k₁ * g.1 tetE02 at h1
    change orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) tetE02 =
      k₂ * g.1 tetE02 at h2
    change orientedBoundary tetrahedronComplex 1 (elementaryChain tetF012) tetE03 =
      k₁ * g.1 tetE03 at h3
    change orientedBoundary tetrahedronComplex 1 (elementaryChain tetF013) tetE03 =
      k₂ * g.1 tetE03 at h4
    rw [hb1_02] at h1
    rw [hb2_02] at h2
    rw [hb1_03] at h3
    rw [hb2_03] at h4
    have hk₁_ne : k₁ ≠ 0 := by intro h; rw [h, zero_mul] at h1; omega
    have hk₂_ne : k₂ ≠ 0 := by intro h; rw [h, zero_mul] at h4; omega
    have hg02 : g.1 tetE02 = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact (hk₂_ne h).elim
      · exact h
    rw [hg02, mul_zero] at h1
    omega
  refine ⟨hnot, ⟨fun e ↦ hnot ⟨e.symm (tetrahedronBoundaries2EquivInt.symm 1), fun b ↦ ?_⟩⟩⟩
  refine ⟨tetrahedronBoundaries2EquivInt (e b), ?_⟩
  apply e.injective
  rw [map_zsmul, e.apply_symm_apply]
  have hgen : ∀ x : tetrahedronComplex.orientedBoundaries 2,
      x = tetrahedronBoundaries2EquivInt x • tetrahedronBoundaries2EquivInt.symm 1 := by
    intro x
    apply tetrahedronBoundaries2EquivInt.injective
    rw [map_zsmul, tetrahedronBoundaries2EquivInt.apply_symm_apply, smul_eq_mul, mul_one]
  exact hgen (e b)

end BoundaryExamples

/-! ### 4. Topological interpretation witnesses -/

section TopologicalInterpretation

private lemma botFin2_simplices_zero_eq_or
    (σ : (⊥ : AbstractSimplicialComplex (Fin 2)).OrientedSimplex 0) :
    σ = OrientedSimplex.ofTuple (⊥ : AbstractSimplicialComplex (Fin 2)) (fun _ ↦ (0 : Fin 2))
        (fun _ _ _ ↦ Fin.ext (by omega))
        (by rw [TauCeti.AbstractSimplicialComplex.mem_bot]; exact ⟨0, by decide⟩) ∨
    σ = OrientedSimplex.ofTuple (⊥ : AbstractSimplicialComplex (Fin 2)) (fun _ ↦ (1 : Fin 2))
        (fun _ _ _ ↦ Fin.ext (by omega))
        (by rw [TauCeti.AbstractSimplicialComplex.mem_bot]; exact ⟨1, by decide⟩) := by
  obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp σ.face.1.2
  have hfin : ∀ k : Fin 2, Finset.univ.image (fun _ : Fin (0 + 1) ↦ k) = {k} := fun k ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · left
    refine orientedSimplex_zero_eq_of_face (RealizationCell.ext ?_)
    exact hv.trans ((OrientedSimplex.ofTuple_face _ _ _ _).trans (hfin 0)).symm
  · right
    refine orientedSimplex_zero_eq_of_face (RealizationCell.ext ?_)
    exact hv.trans ((OrientedSimplex.ofTuple_face _ _ _ _).trans (hfin 1)).symm

/-- A `2`-vertex discrete complex `⊥ : AbstractSimplicialComplex (Fin 2)` has two connected
components, witnessed by `H_0(⊥) ≃+ ℤ × ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def botFin2Homology0Equiv :
    (⊥ : AbstractSimplicialComplex (Fin 2)).OrientedHomology 0 ≃+ (ℤ × ℤ) := by
  let K : AbstractSimplicialComplex (Fin 2) := ⊥
  have hempty1 : IsEmpty (K.RealizationCell 1) := ⟨fun c ↦ by
    obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp c.1.2
    have hcard := congrArg Finset.card hv
    rw [Finset.card_singleton, c.2] at hcard
    omega⟩
  have h0m : Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 2)) ∈ K := by
    rw [TauCeti.AbstractSimplicialComplex.mem_bot]
    exact ⟨0, by decide⟩
  have h1m : Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 2)) ∈ K := by
    rw [TauCeti.AbstractSimplicialComplex.mem_bot]
    exact ⟨1, by decide⟩
  let v0 : K.OrientedSimplex 0 :=
    OrientedSimplex.ofTuple K (fun _ ↦ 0) (fun _ _ _ ↦ Fin.ext (by omega)) h0m
  let v1 : K.OrientedSimplex 0 :=
    OrientedSimplex.ofTuple K (fun _ ↦ 1) (fun _ _ _ ↦ Fin.ext (by omega)) h1m
  have hv0f : v0.face.1.1 = {0} :=
    (OrientedSimplex.ofTuple_face K _ _ _).trans (by decide)
  have hv1f : v1.face.1.1 = {1} :=
    (OrientedSimplex.ofTuple_face K _ _ _).trans (by decide)
  have eZ : K.orientedCycles 0 ≃+ (ℤ × ℤ) :=
    { toFun := fun z ↦ (z.1 v0, z.1 v1)
      invFun := fun p ↦ ⟨p.1 • elementaryChain v0 + p.2 • elementaryChain v1, trivial⟩
      left_inv := fun z ↦ by
        refine Subtype.ext (OrientedChain.ext_apply fun σ ↦ ?_)
        rcases botFin2_simplices_zero_eq_or σ with hσ | hσ
        · rw [show σ = v0 from hσ]
          simp [elem_zero_of_face hv1f hv0f (by decide)]
        · rw [show σ = v1 from hσ]
          simp [elem_zero_of_face hv0f hv1f (by decide)]
      right_inv := fun ⟨a, b⟩ ↦ by
        ext <;> simp [elem_zero_of_face hv1f hv0f (by decide),
          elem_zero_of_face hv0f hv1f (by decide)]
      map_add' := fun z₁ z₂ ↦ by ext <;> rfl }
  exact (@orientedHomologyEquivCyclesOfIsEmpty (Fin 2) K 0 hempty1).trans eZ

/-- The hollow triangle `triangleBoundaryComplex` detects one `1`-dimensional hole:
`H_1(triangleBoundaryComplex) ≃+ ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryHomology1Equiv :
    triangleBoundaryComplex.OrientedHomology 1 ≃+ ℤ := by
  have heq : triangleBoundaryComplex = standardSuccSimplexBoundary 1 := by
    ext s
    change s ∈ triangleBoundaryComplex ↔ s ∈ standardSuccSimplexBoundary 1
    rw [mem_triangleBoundaryComplex_iff, mem_standardSuccSimplexBoundary_iff]
    constructor
    · rintro ⟨hne, hcard⟩
      refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
      have hc := congrArg Finset.card h
      rw [Finset.card_fin] at hc
      omega
    · rintro ⟨hne, hss⟩
      refine ⟨hne, ?_⟩
      have hlt := Finset.card_lt_card hss
      rw [Finset.card_fin] at hlt
      omega
  rw [heq]
  exact orientedHomologyStandardSuccSimplexBoundaryOneOne

/-- The hollow tetrahedron complex `∂Δ³` on `Fin 4`, consisting of all `14` nonempty proper
subsets of `{0, 1, 2, 3}` (`4` vertices, `6` edges, and `4` triangles, with no `3`-simplex). -/
@[nolint defsWithUnderscore]
def tetrahedronBoundaryComplex : AbstractSimplicialComplex (Fin 4) :=
  standardSuccSimplexBoundary 2

/-- Definitional equation for `tetrahedronBoundaryComplex`. -/
theorem tetrahedronBoundaryComplex_def :
    tetrahedronBoundaryComplex = standardSuccSimplexBoundary 2 := by rfl

/-- Membership characterization for `tetrahedronBoundaryComplex`: a nonempty proper subset of
`Fin 4` (equivalently `σ.Nonempty ∧ σ.card ≤ 3`). -/
@[simp, grind =]
theorem mem_tetrahedronBoundaryComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ tetrahedronBoundaryComplex ↔ σ.Nonempty ∧ σ.card ≤ 3 := by
  rw [tetrahedronBoundaryComplex_def, mem_standardSuccSimplexBoundary_iff]
  constructor
  · rintro ⟨hne, hss⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_fin] at hlt
    exact ⟨hne, by omega⟩
  · rintro ⟨hne, hcard⟩
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    have hc := congrArg Finset.card h
    rw [Finset.card_fin] at hc
    omega

/-- `tetrahedronBoundaryComplex` has no `n`-cells for `n ≥ 3`. -/
theorem isEmpty_realizationCell_tetrahedronBoundaryComplex {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (tetrahedronBoundaryComplex.RealizationCell n) :=
  ⟨fun c ↦ by have := (mem_tetrahedronBoundaryComplex_iff.mp c.1.2).2; have := c.2; omega⟩

/-- On the hollow tetrahedron `∂Δ³`, `B_2(∂Δ³) = ⊥` since there are no `3`-simplices. -/
theorem tetrahedronBoundary_boundaries2_eq_bot :
    tetrahedronBoundaryComplex.orientedBoundaries 2 = ⊥ := by
  have : IsEmpty (tetrahedronBoundaryComplex.RealizationCell 3) :=
    isEmpty_realizationCell_tetrahedronBoundaryComplex (le_refl 3)
  exact orientedBoundaries_eq_bot_of_isEmpty tetrahedronBoundaryComplex 2

/-- Oriented `2`-simplex `[0, 1, 2]` on `tetrahedronBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetBdryF012 : tetrahedronBoundaryComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 1, 2] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)

/-- Definitional equation for `tetBdryF012`. -/
theorem tetBdryF012_def :
    tetBdryF012 = OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 1, 2] (by decide)
      (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) := by rfl

@[simp] theorem tetBdryF012_face : tetBdryF012.face.1.1 = {0, 1, 2} := by
  rw [tetBdryF012_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[0, 1, 3]` on `tetrahedronBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetBdryF013 : tetrahedronBoundaryComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 1, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)

/-- Definitional equation for `tetBdryF013`. -/
theorem tetBdryF013_def :
    tetBdryF013 = OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 1, 3] (by decide)
      (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) := by rfl

@[simp] theorem tetBdryF013_face : tetBdryF013.face.1.1 = {0, 1, 3} := by
  rw [tetBdryF013_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[0, 2, 3]` on `tetrahedronBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetBdryF023 : tetrahedronBoundaryComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 2, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)

/-- Definitional equation for `tetBdryF023`. -/
theorem tetBdryF023_def :
    tetBdryF023 = OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 2, 3] (by decide)
      (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) := by rfl

@[simp] theorem tetBdryF023_face : tetBdryF023.face.1.1 = {0, 2, 3} := by
  rw [tetBdryF023_def, OrientedSimplex.ofTuple_face]; decide

/-- Oriented `2`-simplex `[1, 2, 3]` on `tetrahedronBoundaryComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def tetBdryF123 : tetrahedronBoundaryComplex.OrientedSimplex 2 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![1, 2, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)

/-- Definitional equation for `tetBdryF123`. -/
theorem tetBdryF123_def :
    tetBdryF123 = OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![1, 2, 3] (by decide)
      (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) := by rfl

@[simp] theorem tetBdryF123_face : tetBdryF123.face.1.1 = {1, 2, 3} := by
  rw [tetBdryF123_def, OrientedSimplex.ofTuple_face]; decide

private noncomputable def tetBdryE01 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 1] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE01_face : tetBdryE01.face.1.1 = {0, 1} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private noncomputable def tetBdryE02 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 2] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE02_face : tetBdryE02.face.1.1 = {0, 2} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private noncomputable def tetBdryE03 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![0, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE03_face : tetBdryE03.face.1.1 = {0, 3} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private noncomputable def tetBdryE12 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![1, 2] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE12_face : tetBdryE12.face.1.1 = {1, 2} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private noncomputable def tetBdryE13 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![1, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE13_face : tetBdryE13.face.1.1 = {1, 3} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private noncomputable def tetBdryE23 : tetrahedronBoundaryComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![2, 3] (by decide)
    (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
private lemma tetBdryE23_face : tetBdryE23.face.1.1 = {2, 3} :=
  (OrientedSimplex.ofTuple_face _ _ _ _).trans (by decide)

private lemma tetBdry_simplices_two_eq_or
    (σ : tetrahedronBoundaryComplex.OrientedSimplex 2) :
    (σ = tetBdryF012 ∨ σ = tetBdryF012.opposite (by omega)) ∨
    (σ = tetBdryF013 ∨ σ = tetBdryF013.opposite (by omega)) ∨
    (σ = tetBdryF023 ∨ σ = tetBdryF023.opposite (by omega)) ∨
    (σ = tetBdryF123 ∨ σ = tetBdryF123.opposite (by omega)) := by
  have hmem : ∀ s : Finset (Fin 4), s.Nonempty ∧ s.card ≤ 3 ∧ s.card = 3 →
      s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3} := by decide
  have hm := mem_tetrahedronBoundaryComplex_iff.mp σ.face.1.2
  rcases hmem σ.face.1.1 ⟨hm.1, hm.2, σ.face.2⟩ with h | h | h | h
  · exact Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetBdryF012_face.symm)))
  · exact Or.inr (Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetBdryF013_face.symm))))
  · exact Or.inr (Or.inr (Or.inl (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetBdryF023_face.symm)))))
  · exact Or.inr (Or.inr (Or.inr (orientedSimplex_eq_or_opp_of_face (by omega)
      (RealizationCell.ext (h.trans tetBdryF123_face.symm)))))

private lemma tetBdry_chain2_eval_of_eq (z : tetrahedronBoundaryComplex.OrientedChain 2)
    (σ : tetrahedronBoundaryComplex.OrientedSimplex 2) :
    (z tetBdryF012 • elementaryChain tetBdryF012 + z tetBdryF013 • elementaryChain tetBdryF013 +
      z tetBdryF023 • elementaryChain tetBdryF023 +
      z tetBdryF123 • elementaryChain tetBdryF123) σ = z σ := by
  rcases tetBdry_simplices_two_eq_or σ with
      (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · simp [elem_zero_of_face tetBdryF013_face tetBdryF012_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF012_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF012_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetBdryF013_face tetBdryF012_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF012_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF012_face (by decide)]
  · simp [elem_zero_of_face tetBdryF012_face tetBdryF013_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF013_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF013_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetBdryF012_face tetBdryF013_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF013_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF013_face (by decide)]
  · simp [elem_zero_of_face tetBdryF012_face tetBdryF023_face (by decide),
      elem_zero_of_face tetBdryF013_face tetBdryF023_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF023_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetBdryF012_face tetBdryF023_face (by decide),
      elem_zero_of_face tetBdryF013_face tetBdryF023_face (by decide),
      elem_zero_of_face tetBdryF123_face tetBdryF023_face (by decide)]
  · simp [elem_zero_of_face tetBdryF012_face tetBdryF123_face (by decide),
      elem_zero_of_face tetBdryF013_face tetBdryF123_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF123_face (by decide)]
  · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
    simp [elem_zero_of_face tetBdryF012_face tetBdryF123_face (by decide),
      elem_zero_of_face tetBdryF013_face tetBdryF123_face (by decide),
      elem_zero_of_face tetBdryF023_face tetBdryF123_face (by decide)]

private lemma boundary_tetBdry_triple {a b c : Fin 4}
    (inj : Function.Injective ![a, b, c])
    (hm : Finset.univ.image ![a, b, c] ∈ tetrahedronBoundaryComplex)
    {ebc eac eab : tetrahedronBoundaryComplex.OrientedSimplex 1}
    (injbc : Function.Injective ![b, c])
    (hbc_mem : Finset.univ.image ![b, c] ∈ tetrahedronBoundaryComplex)
    (injac : Function.Injective ![a, c])
    (hac_mem : Finset.univ.image ![a, c] ∈ tetrahedronBoundaryComplex)
    (injab : Function.Injective ![a, b])
    (hab_mem : Finset.univ.image ![a, b] ∈ tetrahedronBoundaryComplex)
    (ebc_eq : OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![b, c] injbc hbc_mem = ebc)
    (eac_eq : OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![a, c] injac hac_mem = eac)
    (eab_eq : OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![a, b] injab hab_mem = eab) :
    orientedBoundary tetrahedronBoundaryComplex 1
        (elementaryChain (OrientedSimplex.ofTuple tetrahedronBoundaryComplex ![a, b, c] inj hm)) =
      elementaryChain ebc - elementaryChain eac + elementaryChain eab := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image (![a, b, c] ∘ i.succAbove) ∈ tetrahedronBoundaryComplex := fun i ↦ by
    rw [mem_tetrahedronBoundaryComplex_iff]
    refine ⟨Finset.univ_nonempty.image _, (Finset.card_image_le).trans (by decide)⟩
  rw [orientedBoundary_elementaryChain_ofTuple tetrahedronBoundaryComplex ![a, b, c] inj hm hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple tetrahedronBoundaryComplex
        (![a, b, c] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = ebc from by
      rw [← ebc_eq]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronBoundaryComplex
        (![a, b, c] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = eac from by
      rw [← eac_eq]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronBoundaryComplex
        (![a, b, c] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = eab from by
      rw [← eab_eq]; exact ofTuple_comp_eq' _ _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma boundary_tetBdryF012 :
    orientedBoundary tetrahedronBoundaryComplex 1 (elementaryChain tetBdryF012) =
      elementaryChain tetBdryE12 - elementaryChain tetBdryE02 + elementaryChain tetBdryE01 := by
  rw [tetBdryF012_def]
  exact boundary_tetBdry_triple (by decide) _
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) rfl rfl rfl

private lemma boundary_tetBdryF013 :
    orientedBoundary tetrahedronBoundaryComplex 1 (elementaryChain tetBdryF013) =
      elementaryChain tetBdryE13 - elementaryChain tetBdryE03 + elementaryChain tetBdryE01 := by
  rw [tetBdryF013_def]
  exact boundary_tetBdry_triple (by decide) _
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) rfl rfl rfl

private lemma boundary_tetBdryF023 :
    orientedBoundary tetrahedronBoundaryComplex 1 (elementaryChain tetBdryF023) =
      elementaryChain tetBdryE23 - elementaryChain tetBdryE03 + elementaryChain tetBdryE02 := by
  rw [tetBdryF023_def]
  exact boundary_tetBdry_triple (by decide) _
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) rfl rfl rfl

private lemma boundary_tetBdryF123 :
    orientedBoundary tetrahedronBoundaryComplex 1 (elementaryChain tetBdryF123) =
      elementaryChain tetBdryE23 - elementaryChain tetBdryE13 + elementaryChain tetBdryE12 := by
  rw [tetBdryF123_def]
  exact boundary_tetBdry_triple (by decide) _
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide)
    (by decide) (by rw [mem_tetrahedronBoundaryComplex_iff]; decide) rfl rfl rfl

/-- Every `2`-cycle on the hollow tetrahedron `∂Δ³` is an integer multiple of the fundamental
class `[0, 1, 2] - [0, 1, 3] + [0, 2, 3] - [1, 2, 3]`. -/
theorem tetrahedronBoundary_cycles2_eq_zsmul (z : tetrahedronBoundaryComplex.OrientedChain 2) :
    z ∈ tetrahedronBoundaryComplex.orientedCycles 2 ↔
      ∃ n : ℤ, z = n • (elementaryChain tetBdryF012 - elementaryChain tetBdryF013 +
        elementaryChain tetBdryF023 - elementaryChain tetBdryF123) := by
  let z₀ : tetrahedronBoundaryComplex.OrientedChain 2 :=
    elementaryChain tetBdryF012 - elementaryChain tetBdryF013 +
      elementaryChain tetBdryF023 - elementaryChain tetBdryF123
  have hz₀_bd : orientedBoundary tetrahedronBoundaryComplex 1 z₀ = 0 := by
    dsimp only [z₀]
    rw [map_sub, map_add, map_sub, boundary_tetBdryF012, boundary_tetBdryF013,
      boundary_tetBdryF023, boundary_tetBdryF123]
    abel
  rw [mem_orientedCycles_succ_iff]
  constructor
  · intro hz
    have hdecomp : z =
        z tetBdryF012 • elementaryChain tetBdryF012 + z tetBdryF013 • elementaryChain tetBdryF013 +
        z tetBdryF023 • elementaryChain tetBdryF023 + z tetBdryF123 • elementaryChain tetBdryF123 :=
      (OrientedChain.ext_apply fun σ ↦ tetBdry_chain2_eval_of_eq z σ).symm
    have hbd := congrArg (orientedBoundary tetrahedronBoundaryComplex 1) hdecomp
    rw [hz, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      boundary_tetBdryF012, boundary_tetBdryF013, boundary_tetBdryF023, boundary_tetBdryF123] at hbd
    have hev01 := congrArg (fun c : tetrahedronBoundaryComplex.OrientedChain 1 ↦ c tetBdryE01) hbd
    have hev02 := congrArg (fun c : tetrahedronBoundaryComplex.OrientedChain 1 ↦ c tetBdryE02) hbd
    have hev12 := congrArg (fun c : tetrahedronBoundaryComplex.OrientedChain 1 ↦ c tetBdryE12) hbd
    have h01 : z tetBdryF012 + z tetBdryF013 = 0 := by
      simpa [elem_zero_of_face tetBdryE12_face tetBdryE01_face (by decide),
        elem_zero_of_face tetBdryE02_face tetBdryE01_face (by decide),
        elem_zero_of_face tetBdryE13_face tetBdryE01_face (by decide),
        elem_zero_of_face tetBdryE03_face tetBdryE01_face (by decide),
        elem_zero_of_face tetBdryE23_face tetBdryE01_face (by decide)] using hev01.symm
    have h02 : -z tetBdryF012 + z tetBdryF023 = 0 := by
      simpa [elem_zero_of_face tetBdryE12_face tetBdryE02_face (by decide),
        elem_zero_of_face tetBdryE01_face tetBdryE02_face (by decide),
        elem_zero_of_face tetBdryE13_face tetBdryE02_face (by decide),
        elem_zero_of_face tetBdryE03_face tetBdryE02_face (by decide),
        elem_zero_of_face tetBdryE23_face tetBdryE02_face (by decide)] using hev02.symm
    have h12 : z tetBdryF012 + z tetBdryF123 = 0 := by
      simpa [elem_zero_of_face tetBdryE02_face tetBdryE12_face (by decide),
        elem_zero_of_face tetBdryE01_face tetBdryE12_face (by decide),
        elem_zero_of_face tetBdryE13_face tetBdryE12_face (by decide),
        elem_zero_of_face tetBdryE03_face tetBdryE12_face (by decide),
        elem_zero_of_face tetBdryE23_face tetBdryE12_face (by decide)] using hev12.symm
    refine ⟨z tetBdryF012, ?_⟩
    conv_lhs =>
      rw [hdecomp, show z tetBdryF013 = -z tetBdryF012 by omega,
        show z tetBdryF023 = z tetBdryF012 by omega,
        show z tetBdryF123 = -z tetBdryF012 by omega]
    simp only [neg_smul, smul_sub, smul_add]
    abel
  · rintro ⟨n, rfl⟩
    rw [map_zsmul, hz₀_bd, smul_zero]

private lemma tetBdry_z0_eval :
    (elementaryChain tetBdryF012 - elementaryChain tetBdryF013 +
      elementaryChain tetBdryF023 - elementaryChain tetBdryF123) tetBdryF012 = 1 := by
  simp [elem_zero_of_face tetBdryF013_face tetBdryF012_face (by decide),
    elem_zero_of_face tetBdryF023_face tetBdryF012_face (by decide),
    elem_zero_of_face tetBdryF123_face tetBdryF012_face (by decide)]

/-- The hollow tetrahedron `∂Δ³` detects one `2`-dimensional void:
`H_2(tetrahedronBoundaryComplex) ≃+ ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def tetrahedronBoundaryHomology2Equiv :
    tetrahedronBoundaryComplex.OrientedHomology 2 ≃+ ℤ := by
  have : IsEmpty (tetrahedronBoundaryComplex.RealizationCell 3) :=
    isEmpty_realizationCell_tetrahedronBoundaryComplex (le_refl 3)
  let z₀ : tetrahedronBoundaryComplex.OrientedChain 2 :=
    elementaryChain tetBdryF012 - elementaryChain tetBdryF013 +
      elementaryChain tetBdryF023 - elementaryChain tetBdryF123
  have hz₀ : z₀ ∈ tetrahedronBoundaryComplex.orientedCycles 2 :=
    (tetrahedronBoundary_cycles2_eq_zsmul z₀).mpr ⟨1, (one_smul ℤ z₀).symm⟩
  let eZ : tetrahedronBoundaryComplex.orientedCycles 2 ≃+ ℤ :=
    { toFun := fun z ↦ z.1 tetBdryF012
      invFun := fun n ↦ ⟨n • z₀, (tetrahedronBoundaryComplex.orientedCycles 2).zsmul_mem hz₀ n⟩
      left_inv := fun z ↦ by
        obtain ⟨n, hn⟩ := (tetrahedronBoundary_cycles2_eq_zsmul z.1).mp z.2
        refine Subtype.ext ?_
        change (z.1 tetBdryF012) • z₀ = z.1
        have hval : z.1 tetBdryF012 = n := by
          rw [hn, OrientedChain.zsmul_apply]
          change n * z₀ tetBdryF012 = n
          rw [show z₀ tetBdryF012 = 1 from tetBdry_z0_eval, mul_one]
        rw [hval, ← hn]
      right_inv := fun n ↦ by
        change (n • z₀) tetBdryF012 = n
        rw [OrientedChain.zsmul_apply, show z₀ tetBdryF012 = 1 from tetBdry_z0_eval,
          smul_eq_mul, mul_one]
      map_add' := fun z₁ z₂ ↦ rfl }
  exact (orientedHomologyEquivCyclesOfIsEmpty tetrahedronBoundaryComplex 2).trans eZ

end TopologicalInterpretation

end Papers.arxiv_2511_03326
