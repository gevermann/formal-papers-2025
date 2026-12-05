module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.PID
public import Papers.arxiv_2511_03326.Homology

/-!
# Homology Computation Algorithm and Triangle Boundary (`arXiv:2511.03326`, Section 6.1)

Formalization of the finite-complex homology computation algorithm and the triangle-boundary worked
example in Section 6 (*Computation of Homology Group of Simplicial Complex*,
`5HomologyGroups.tex`, lines 1332–1472) of Sanjay Mishra,
*Simplicial Homology Groups* (`arXiv:2511.03326`). For the square boundary and triangulated
square computations, see `Papers.arxiv_2511_03326.SquareBoundary` and
`Papers.arxiv_2511_03326.TriangulatedSquare`.

## Main declarations

- **General finite-complex algorithm**:
  - `Papers.arxiv_2511_03326.algorithm_finite_cells`,
    `Papers.arxiv_2511_03326.algorithm_chain_basis`,
    `Papers.arxiv_2511_03326.algorithm_boundaryMatrix_eq`,
    `Papers.arxiv_2511_03326.algorithm_mem_cycles_iff_mulVec_eq_zero`,
    `Papers.arxiv_2511_03326.algorithm_homology_finite`,
    `Papers.arxiv_2511_03326.algorithm_homology_decomposition`,
    `Papers.arxiv_2511_03326.algorithm_homology_order_invariant`.
- **Boundary of triangle**:
  - `Papers.arxiv_2511_03326.triBdryOrient0`,
    `Papers.arxiv_2511_03326.triangleBoundaryChain2_subsingleton`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e01`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e12`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e20`,
    `Papers.arxiv_2511_03326.triangleBoundaryMatrix1`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_matrix_eq`,
    `Papers.arxiv_2511_03326.orientedBoundaryMatrix_triBdry_eq`,
    `Papers.arxiv_2511_03326.triangleBoundary_cycles1_iff`,
    `Papers.arxiv_2511_03326.triangleBoundary_cycles1_equiv_int`,
    `Papers.arxiv_2511_03326.triangleBoundary_boundaries1_eq_bot`,
    `Papers.arxiv_2511_03326.triangleBoundary_homology1_equiv_int`,
    `Papers.arxiv_2511_03326.triangleBoundary_homology0_equiv_int`,
    `Papers.arxiv_2511_03326.triangleBoundary_homology_ge_two_subsingleton`.

## Source correspondence

- `5HomologyGroups.tex`
  (`\label{s:Computation of Homology Group of Simplicial Complex}`, lines 1332–1472):
  - `Algorithm` (lines 1334–1373): `algorithm_finite_cells`, `algorithm_chain_basis`,
    `algorithm_boundaryMatrix_eq`, `algorithm_mem_cycles_iff_mulVec_eq_zero`,
    `algorithm_homology_finite`, `algorithm_homology_decomposition`,
    `algorithm_homology_order_invariant`.
  - `\label{eg:Homology Group of Boundary of Triangle}` (lines 1377–1472): `triBdryOrient0`,
    `triangleBoundaryChain2_subsingleton`, `triangleBoundary_d1_e01`–`triangleBoundary_d1_e20`,
    `triangleBoundaryMatrix1`, `triangleBoundary_d1_matrix_eq`,
    `orientedBoundaryMatrix_triBdry_eq`, `triangleBoundary_cycles1_iff`,
    `triangleBoundary_cycles1_equiv_int`, `triangleBoundary_boundaries1_eq_bot`,
    `triangleBoundary_homology1_equiv_int`, `triangleBoundary_homology0_equiv_int`,
    `triangleBoundary_homology_ge_two_subsingleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### Private helpers -/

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
    hne (ht.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans hs))

private lemma cell_ne {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : s ≠ t) : σ.face ≠ τ.face :=
  fun h ↦ hne (hs.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans ht))

private lemma boundary_edge_ofTuple {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {a b : ι}
    (inj : Function.Injective ![a, b]) (hm : Finset.univ.image ![a, b] ∈ K)
    {va vb : K.OrientedSimplex 0} (hva : va.face.1.1 = {a}) (hvb : vb.face.1.1 = {b}) :
    orientedBoundary K 0 (elementaryChain (OrientedSimplex.ofTuple K ![a, b] inj hm)) =
      elementaryChain vb - elementaryChain va := by
  have hmem : ∀ x : ι, Finset.univ.image (fun _ : Fin 1 ↦ x) ∈ K := fun x ↦ by
    have hs : Finset.univ.image (fun _ : Fin 1 ↦ x) = {x} := by ext y; simp
    rw [hs]; exact K.singleton_mem x
  rw [orientedBoundary_elementaryChain_zero_succ K ![a, b] inj hm (hmem b) (hmem a)]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hvb]; ext y; simp [Matrix.cons_val_one, Matrix.cons_val_fin_one]))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hva]; ext y; simp [Matrix.cons_val_zero]))))

/-! ### 1. General finite-complex homology algorithm -/

section GeneralAlgorithm

open scoped DirectSum

universe u

/-- Step 1 of the algorithm: on a finite simplicial complex `K` (`K.faces.Finite`), both the cell
set `K.RealizationCell p` and the oriented `p`-simplex set `K.OrientedSimplex p` are finite in
every degree `p`. -/
theorem algorithm_finite_cells {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) :
    Finite (K.RealizationCell p) ∧ Finite (K.OrientedSimplex p) :=
  ⟨finite_realizationCell_of_finite_faces hK p, OrientedSimplex.finite_of_finite_faces hK p⟩

/-- Step 2 of the algorithm: every orientation choice `ω : K.OrientationChoice p` provides a
`ℤ`-basis of `K.OrientedChain p` and a linear equivalence with finitely supported integer
functions on `K.RealizationCell p`. -/
noncomputable def algorithm_chain_basis {ι : Type u} (K : AbstractSimplicialComplex ι) (p : ℕ)
    (ω : K.OrientationChoice p) :
    Module.Basis (K.RealizationCell p) ℤ (K.OrientedChain p) ×
      (K.OrientedChain p ≃ₗ[ℤ] (K.RealizationCell p →₀ ℤ)) :=
  (orientedChainBasis ω, orientedChainEquivFinsupp ω)

/-- Step 3 of the algorithm: relative to orientation choices `ω₁` and `ω₀`, the boundary
linear map `∂_{p+1}` has matrix `orientedBoundaryMatrix ω₁ ω₀` with all entries in
`{-1, 0, 1}`. -/
theorem algorithm_boundaryMatrix_eq {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Finite (K.RealizationCell p)] [Fintype (K.RealizationCell (p + 1))]
    [DecidableEq (K.RealizationCell (p + 1))] :
    LinearMap.toMatrix (orientedChainBasis ω₁) (orientedChainBasis ω₀)
        (orientedBoundaryLinearMap K p) = orientedBoundaryMatrix ω₁ ω₀ ∧
      ∀ d c, orientedBoundaryMatrix ω₁ ω₀ d c = 1 ∨
        orientedBoundaryMatrix ω₁ ω₀ d c = -1 ∨ orientedBoundaryMatrix ω₁ ω₀ d c = 0 :=
  ⟨orientedBoundaryMatrix_eq_toMatrix ω₁ ω₀, orientedBoundaryMatrix_entry_mem ω₁ ω₀⟩

/-- Step 4 of the algorithm: a `(p + 1)`-chain `z` is a cycle (`z ∈ Z_{p+1}(K)`) if and only if
its coordinate vector lies in the kernel of `orientedBoundaryMatrix ω₁ ω₀`. -/
theorem algorithm_mem_cycles_iff_mulVec_eq_zero {ι : Type u} {K : AbstractSimplicialComplex ι}
    {p : ℕ} (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Fintype (K.RealizationCell (p + 1))] (z : K.OrientedChain (p + 1)) :
    z ∈ K.orientedCycles (p + 1) ↔
      (orientedBoundaryMatrix ω₁ ω₀).mulVec (fun c ↦ orientedChainEquivFinsupp ω₁ z c) = 0 := by
  rw [mem_orientedCycles_succ_iff, orientedBoundaryMatrix_mulVec]
  constructor
  · intro hz; ext d; rw [hz, map_zero]; rfl
  · intro hvec
    apply (orientedChainEquivFinsupp ω₀).injective
    ext d
    exact (congrFun hvec d).trans (by rw [map_zero]; rfl)

/-- Step 5 finiteness: on a finite simplicial complex `K`, every oriented homology group
`K.OrientedHomology p` is a finitely generated `ℤ`-module (`AddCommGroup`). -/
theorem algorithm_homology_finite {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) : Module.Finite ℤ (K.OrientedHomology p) := by
  have : Finite (K.RealizationCell p) := finite_realizationCell_of_finite_faces hK p
  let ω : K.OrientationChoice p := Classical.choice (nonempty_orientationChoice K p)
  have : Module.Finite ℤ (K.OrientedChain p) := Module.Finite.of_basis (orientedChainBasis ω)
  have : IsNoetherian ℤ (K.OrientedChain p) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ (K.OrientedChain p)
  have hcyc : Module.Finite ℤ (K.orientedCycles p).toIntSubmodule :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact Module.Finite.of_surjective (hM := hcyc)
    (orientedHomologyClassHom K p).toIntLinearMap (K.orientedHomologyClass_surjective p)

/-- Step 5 direct-sum classification: on a finite simplicial complex `K`, `K.OrientedHomology p`
decomposes into a free `ℤ`-factor `Fin β_p →₀ ℤ` (Betti rank) and a finite direct sum of cyclic
prime-power torsion summands `ℤ ⧸ Ideal.span {q i ^ e i}`. -/
theorem algorithm_homology_decomposition {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) :
    ∃ (β : ℕ) (κ : Type) (_ : Fintype κ) (q : κ → ℤ) (_ : ∀ i, Irreducible (q i)) (e : κ → ℕ),
      Nonempty (K.OrientedHomology p ≃ₗ[ℤ]
        (Fin β →₀ ℤ) × (⨁ i : κ, ℤ ⧸ Ideal.span {q i ^ e i})) := by
  have hfin : Module.Finite ℤ (K.OrientedHomology p) := algorithm_homology_finite hK p
  exact Module.equiv_free_prod_directSum ℤ (K.OrientedHomology p) (h' := hfin)

/-- Step 5 and topological invariance: `K.OrientedHomology p` matches ordered simplicial homology
for every linear order on `ι` and is invariant across choices of vertex ordering. -/
noncomputable def algorithm_homology_order_invariant {ι : Type u}
    (h₁ h₂ : LinearOrder ι) (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (@AbstractSimplicialComplex.SimplicialHomology ι h₁ K ℤ inferInstance p ≃+
        K.OrientedHomology p) ×
      (@AbstractSimplicialComplex.SimplicialHomology ι h₁ K ℤ inferInstance p ≃+
        @AbstractSimplicialComplex.SimplicialHomology ι h₂ K ℤ inferInstance p) :=
  ((@orientedHomologyEquivOrdered ι h₁ K p).symm,
    simplicialHomologyEquivOfLinearOrder h₁ h₂ K p)

end GeneralAlgorithm

/-! ### 2. Boundary of a triangle -/

section TriangleBoundaryExample

/-- Orientation choice on `0`-cells of `triangleBoundaryComplex` selecting `triBdryV0`,
`triBdryV1`, and `triBdryV2`. -/
noncomputable def triBdryOrient0 : triangleBoundaryComplex.OrientationChoice 0 := fun c ↦ by
  classical
  exact
    if h0 : c = triBdryV0.face then h0 ▸ triBdryV0.orient
    else if h1 : c = triBdryV1.face then h1 ▸ triBdryV1.orient
    else
      have h2 : c = triBdryV2.face := by
        rcases mem_triangleBoundaryComplex_card_one_iff.mp ⟨c.1.2, c.2⟩ with h | h | h
        · exact (h0 (RealizationCell.ext (h.trans triBdryV0_face.symm))).elim
        · exact (h1 (RealizationCell.ext (h.trans triBdryV1_face.symm))).elim
        · exact RealizationCell.ext (h.trans triBdryV2_face.symm)
      h2 ▸ triBdryV2.orient

private lemma triBdryOrient0_simplex_eq {σ : triangleBoundaryComplex.OrientedSimplex 0}
    (h : triBdryOrient0 σ.face = σ.orient) : triBdryOrient0.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma triBdryOrient0_simplex_0 : triBdryOrient0.simplex triBdryV0.face = triBdryV0 :=
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0])

private lemma triBdryOrient0_simplex_1 : triBdryOrient0.simplex triBdryV1.face = triBdryV1 :=
  have hne := cell_ne triBdryV1_face triBdryV0_face (by decide)
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0, hne])

private lemma triBdryOrient0_simplex_2 : triBdryOrient0.simplex triBdryV2.face = triBdryV2 :=
  have hne0 := cell_ne triBdryV2_face triBdryV0_face (by decide)
  have hne1 := cell_ne triBdryV2_face triBdryV1_face (by decide)
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0, hne0, hne1])

/-- `triangleBoundaryComplex` has trivial (`Subsingleton`) `2`-chain group. -/
theorem triangleBoundaryChain2_subsingleton :
    Subsingleton (triangleBoundaryComplex.OrientedChain 2) := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact subsingleton_orientedChain_of_isEmpty triangleBoundaryComplex 2

/-- On `triangleBoundaryComplex`, `∂₁([0, 1]) = [1] - [0]`. -/
theorem triangleBoundary_d1_e01 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE01) =
      elementaryChain triBdryV1 - elementaryChain triBdryV0 := by
  rw [triBdryE01_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV0_face triBdryV1_face

/-- On `triangleBoundaryComplex`, `∂₁([1, 2]) = [2] - [1]`. -/
theorem triangleBoundary_d1_e12 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE12) =
      elementaryChain triBdryV2 - elementaryChain triBdryV1 := by
  rw [triBdryE12_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV1_face triBdryV2_face

/-- On `triangleBoundaryComplex`, `∂₁([2, 0]) = [0] - [2]`. -/
theorem triangleBoundary_d1_e20 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE20) =
      elementaryChain triBdryV0 - elementaryChain triBdryV2 := by
  rw [triBdryE20_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV2_face triBdryV0_face

/-- The `3 × 3` boundary matrix `[∂₁]` for `triangleBoundaryComplex` relative to
`([0, 1], [1, 2], [2, 0])` and `([0], [1], [2])`. -/
def triangleBoundaryMatrix1 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![ ![-1, 0, 1], ![1, -1, 0], ![0, 1, -1] ]

/-- `triangleBoundaryMatrix1` computes `∂₁` under `triangleBoundaryChain1Equiv` and
`triangleBoundaryChain0Equiv`. -/
theorem triangleBoundary_d1_matrix_eq (v : Fin 3 → ℤ) :
    triangleBoundaryChain0Equiv
        (orientedBoundary triangleBoundaryComplex 0 (triangleBoundaryChain1Equiv.symm v)) =
      triangleBoundaryMatrix1.mulVec v := by
  have hexp : orientedBoundary triangleBoundaryComplex 0 (triangleBoundaryChain1Equiv.symm v) =
      (v 2 - v 0) • elementaryChain triBdryV0 + (v 0 - v 1) • elementaryChain triBdryV1 +
        (v 1 - v 2) • elementaryChain triBdryV2 := by
    rw [triangleBoundaryChain1Equiv_symm_apply, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      triangleBoundary_d1_e01, triangleBoundary_d1_e12, triangleBoundary_d1_e20]
    simp only [smul_sub, sub_smul]; abel
  have h01 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
  rw [hexp]
  ext i
  fin_cases i <;>
    simp [triangleBoundaryChain0Equiv_apply, triangleBoundaryMatrix1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, elem_zero_of_face h01 h1 (by decide),
      elem_zero_of_face h01 h2 (by decide), elem_zero_of_face h1 h01 (by decide),
      elem_zero_of_face h1 h2 (by decide), elem_zero_of_face h2 h01 (by decide),
      elem_zero_of_face h2 h1 (by decide)] <;> ring

/-- Entrywise comparison between `orientedBoundaryMatrix triBdryOrient1 triBdryOrient0` and
`triangleBoundaryMatrix1`. -/
theorem orientedBoundaryMatrix_triBdry_eq (i j : Fin 3) :
    let vCell : Fin 3 → triangleBoundaryComplex.RealizationCell 0 :=
      ![triBdryV0.face, triBdryV1.face, triBdryV2.face]
    let eCell : Fin 3 → triangleBoundaryComplex.RealizationCell 1 :=
      ![triBdryE01.face, triBdryE12.face, triBdryE20.face]
    orientedBoundaryMatrix triBdryOrient1 triBdryOrient0 (vCell i) (eCell j) =
      triangleBoundaryMatrix1 i j := by
  intro vCell eCell
  rw [orientedBoundaryMatrix_apply]
  have h01 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
  fin_cases j
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE01.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_01, triangleBoundary_d1_e01]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h1 h01 (by decide), elem_zero_of_face h01 h1 (by decide),
      elem_zero_of_face h1 h2 (by decide), elem_zero_of_face h01 h2 (by decide)]
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE12.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_12, triangleBoundary_d1_e12]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h2 h01 (by decide), elem_zero_of_face h1 h01 (by decide),
      elem_zero_of_face h2 h1 (by decide), elem_zero_of_face h1 h2 (by decide)]
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE20.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_20, triangleBoundary_d1_e20]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h01 h1 (by decide), elem_zero_of_face h2 h1 (by decide),
      elem_zero_of_face h01 h2 (by decide), elem_zero_of_face h2 h01 (by decide)]

/-- `1`-cycles on `triangleBoundaryComplex` are precisely integer multiples of
`[0, 1] + [1, 2] + [2, 0]`. -/
theorem triangleBoundary_cycles1_iff (z : triangleBoundaryComplex.OrientedChain 1) :
    z ∈ triangleBoundaryComplex.orientedCycles 1 ↔
      ∃ x : ℤ, z = x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20) := by
  rw [mem_orientedCycles_succ_iff]
  constructor
  · intro hz
    let v := triangleBoundaryChain1Equiv z
    have hmul : triangleBoundaryMatrix1.mulVec v = 0 := by
      rw [← triangleBoundary_d1_matrix_eq v,
        show triangleBoundaryChain1Equiv.symm v = z from
          triangleBoundaryChain1Equiv.symm_apply_apply z,
        hz, map_zero]
    have hx1 : v 2 - v 0 = 0 := by
      have h := congrFun hmul 0
      simp [triangleBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      omega
    have hx2 : v 0 - v 1 = 0 := by
      have h := congrFun hmul 1
      simp [triangleBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      omega
    refine ⟨v 0, ?_⟩
    have hv1 : v 1 = v 0 := (sub_eq_zero.mp hx2).symm
    have hv2 : v 2 = v 0 := sub_eq_zero.mp hx1
    calc
      z = triangleBoundaryChain1Equiv.symm v :=
          (triangleBoundaryChain1Equiv.symm_apply_apply z).symm
      _ = v 0 • elementaryChain triBdryE01 + v 1 • elementaryChain triBdryE12 +
            v 2 • elementaryChain triBdryE20 := rfl
      _ = v 0 • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
            elementaryChain triBdryE20) := by rw [hv1, hv2, smul_add, smul_add]
  · rintro ⟨x, rfl⟩
    rw [map_zsmul, map_add, map_add, triangleBoundary_d1_e01, triangleBoundary_d1_e12,
      triangleBoundary_d1_e20]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel

/-- `triangleBoundaryComplex.orientedCycles 1` is isomorphic to `ℤ`. -/
noncomputable def triangleBoundary_cycles1_equiv_int :
    triangleBoundaryComplex.orientedCycles 1 ≃+ ℤ :=
  { toFun := fun z ↦ z.1 triBdryE01
    invFun := fun x ↦ ⟨x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20),
      (triangleBoundary_cycles1_iff _).mpr ⟨x, rfl⟩⟩
    left_inv := fun z ↦ by
      obtain ⟨x, hx⟩ := (triangleBoundary_cycles1_iff z.1).mp z.2
      refine Subtype.ext ?_
      change (z.1 triBdryE01) • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20) = z.1
      have hev : z.1 triBdryE01 = x := by
        rw [hx, OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
          elementaryChain_apply_self, elem_zero_of_face triBdryE12_face triBdryE01_face (by decide),
          elem_zero_of_face triBdryE20_face triBdryE01_face (by decide),
          add_zero, add_zero, smul_eq_mul, mul_one]
      rw [hev, ← hx]
    right_inv := fun x ↦ by
      change (x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
          elementaryChain triBdryE20)) triBdryE01 = x
      rw [OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
        elementaryChain_apply_self, elem_zero_of_face triBdryE12_face triBdryE01_face (by decide),
        elem_zero_of_face triBdryE20_face triBdryE01_face (by decide),
        add_zero, add_zero, smul_eq_mul, mul_one]
    map_add' := fun _ _ ↦ rfl }

/-- On `triangleBoundaryComplex`, `B_1 = ⊥`. -/
theorem triangleBoundary_boundaries1_eq_bot :
    triangleBoundaryComplex.orientedBoundaries 1 = ⊥ := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact orientedBoundaries_eq_bot_of_isEmpty triangleBoundaryComplex 1

/-- On `triangleBoundaryComplex`, `H_1(K) ≃+ ℤ` computed directly from `ker ∂₁ / im ∂₂`. -/
noncomputable def triangleBoundary_homology1_equiv_int :
    triangleBoundaryComplex.OrientedHomology 1 ≃+ ℤ := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact (orientedHomologyEquivCyclesOfIsEmpty triangleBoundaryComplex 1).trans
    triangleBoundary_cycles1_equiv_int

/-- On `triangleBoundaryComplex`, `H_0(K) ≃+ ℤ` (vertex `0` is a star vertex). -/
noncomputable def triangleBoundary_homology0_equiv_int :
    triangleBoundaryComplex.OrientedHomology 0 ≃+ ℤ :=
  orientedHomologyZeroEquivIntOfStar triangleBoundaryComplex 0 fun w hw ↦ by
    rw [mem_triangleBoundaryComplex_iff]
    exact ⟨Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp)⟩

/-- On `triangleBoundaryComplex`, `H_p(K)` vanishes (`Subsingleton`) for all `p ≥ 2`. -/
theorem triangleBoundary_homology_ge_two_subsingleton {p : ℕ} (hp : 2 ≤ p) :
    Subsingleton (triangleBoundaryComplex.OrientedHomology p) := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell p) :=
    isEmpty_realizationCell_triangleBoundaryComplex hp
  exact subsingleton_orientedHomology_of_isEmpty triangleBoundaryComplex p

end TriangleBoundaryExample

end Papers.arxiv_2511_03326
