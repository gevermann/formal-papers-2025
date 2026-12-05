module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.MatrixPerturbation
public import Papers.arxiv_2506_21352.PerturbationBounds

import Papers.arxiv_2506_21352.VertexInsertionAndWitnesses
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Block-Decomposition and Two-Vertex Counterexamples for `arXiv:2506.21352v1`

Compiling counterexamples on genuine `Matrix` and `AbstractSimplicialComplex` carriers for
statement discrepancies in `main.tex` (`arXiv:2506.21352v1`):

1. **Lemma 3.2 (`\label{lem:block}`, lines 300–313 & 354–366) — Direct sum and non-orthogonality
   of `u / ‖u‖₂`**:
   - `erratum_lem_block_non_direct_sum`: when `σ = \{0, 2\}` closes the 2-edge path `0 - 1 - 2`
     on `Fin 3`, `∂_1 σ ∈ U_0(K)` and `dim U_0(K') = 2 ≠ 2 + 1`.
   - `erratum_lem_block_non_orthogonal`: when `σ = \{1, 2\}` is attached to `{0, 1} ⊔ \{2\}` on
     `Fin 3`, `∂_1 σ ∉ U_0(K)` yet `⟪∂_1 σ, ∂_1 \{0, 1\}⟫ = -1 ≠ 0`, so `u / ‖u‖₂` is not
     orthogonal to `U_0(K)`.
2. **Sections 3.1–3.2 / Figure 4 (`\label{fig:sharpness}`, lines 282–289 & 651) — Edge boundary
   norm and sharpness claim (`erratum_klee_stamps_two_vertex_norm`)**:
   on the two-vertex complex `K = ⊥ : AbstractSimplicialComplex (Fin 2)` with edge `σ = \{0, 1\}`,
   `‖∂_1 σ‖₂ = √2 ≠ 1` (`‖∂_1 σ‖₂² = 2`); duplicating the edge (`L + u uᵀ = 2 • L`) shifts the
   spectrum from `(0, 2)` to `(0, 4)` with displacement `2 < 2 √2 = 2 ‖∂_1 σ‖₂`, and inserting
   `σ` into `K` gives `upDim K' 0 = 1` and `upEigenvalues K' 0 0 = 2 < 2 ‖∂_1 σ‖₂`.

## Main declarations

- `Papers.arxiv_2506_21352.erratum_lem_block_non_direct_sum`,
- `Papers.arxiv_2506_21352.erratum_lem_block_non_orthogonal`,
- `Papers.arxiv_2506_21352.erratum_klee_stamps_two_vertex_norm`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Lemma 3.2 (`\label{lem:block}`, lines 300–313, 354–366):
    `erratum_lem_block_non_direct_sum`, `erratum_lem_block_non_orthogonal`.
  - Sections 3.1–3.2 / Figure 4 (`\label{fig:sharpness}`, lines 282–289, 651):
    `erratum_klee_stamps_two_vertex_norm`.

## Formalization Notes

All items above document and refute literal claims in `arXiv:2506.21352v1` on genuine carriers;
see `README.md#formalization-notes` for full details.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

section LemmaBlockAndFigureFour

private lemma vertexEmbedding_edge {V : Type*} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (c : K.RealizationCell 1)
    {u v : V} (huv : u < v) (hset : c.1.1 = {u, v}) :
    c.vertexEmbedding 0 = u ∧ c.vertexEmbedding 1 = v := by
  have h0 : c.vertexEmbedding 0 < c.vertexEmbedding 1 := c.strictMono_vertexEmbedding (by decide)
  have m0 : c.vertexEmbedding 0 ∈ ({u, v} : Finset V) := hset ▸ c.vertexEmbedding_mem 0
  have m1 : c.vertexEmbedding 1 ∈ ({u, v} : Finset V) := hset ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1
  rcases m0 with h0u | h0v <;> rcases m1 with h1u | h1v
  · rw [h0u, h1u] at h0; exact absurd h0 (lt_irrefl _)
  · exact ⟨h0u, h1v⟩
  · rw [h0v, h1u] at h0; exact absurd (huv.trans h0) (lt_irrefl _)
  · rw [h0v, h1v] at h0; exact absurd h0 (lt_irrefl _)

private lemma hilbertBasis_vertex_apply {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (a b : V) :
    K.hilbertBasis 0 (RealizationCell.vertex K a) (RealizationCell.vertex K b) =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : RealizationCell.vertex K a ≠ RealizationCell.vertex K b := fun h ↦ by
      have hset := congrArg (fun c : K.RealizationCell 0 ↦ c.1.1) h
      rw [RealizationCell.vertex_val, RealizationCell.vertex_val] at hset
      exact hab (Finset.singleton_injective hset)
    rw [ite_eq_right hab, K.hilbertBasis_apply_of_ne 0 hne.symm]

private lemma chainBoundary_zero_edge {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    {u v : V} (huv : u < v) (hmem : ({u, v} : Finset V) ∈ K) :
    let c : K.RealizationCell 1 := ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv.ne⟩
    chainBoundary K 0 (K.hilbertBasis 1 c) =
      K.hilbertBasis 0 (RealizationCell.vertex K v) -
        K.hilbertBasis 0 (RealizationCell.vertex K u) := by
  intro c
  rw [chainBoundary_hilbertBasis K 0 c, Fin.sum_univ_two]
  obtain ⟨hu_eq, hv_eq⟩ := vertexEmbedding_edge c huv rfl
  have hf0 : c.face 0 = RealizationCell.vertex K v :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [RealizationCell.face_val, RealizationCell.vertex_val]
      simp only [c, hu_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ huv.ne', Or.inr h⟩⟩)
  have hf1 : c.face 1 = RealizationCell.vertex K u :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [RealizationCell.face_val, RealizationCell.vertex_val]
      simp only [c, hv_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ huv.ne, Or.inl h⟩⟩)
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]

private lemma boundaryChain_zero_edge {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V)
    {u v : V} (huv : u < v) (hcard : ({u, v} : Finset V).card = 0 + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ ({u, v} : Finset V) → τ ∈ K) :
    boundaryChain K ({u, v} : Finset V) hcard hfaces =
      K.hilbertBasis 0 (RealizationCell.vertex K v) -
        K.hilbertBasis 0 (RealizationCell.vertex K u) := by
  rw [boundaryChain_def K ({u, v} : Finset V) hcard hfaces, Fin.sum_univ_two]
  have h0 : ({u, v} : Finset V).orderEmbOfFin hcard 0 <
      ({u, v} : Finset V).orderEmbOfFin hcard 1 :=
    (({u, v} : Finset V).orderEmbOfFin hcard).strictMono (by decide)
  have m0 := Finset.orderEmbOfFin_mem ({u, v} : Finset V) hcard 0
  have m1 := Finset.orderEmbOfFin_mem ({u, v} : Finset V) hcard 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1
  have hu_eq : ({u, v} : Finset V).orderEmbOfFin hcard 0 = u := by
    rcases m0 with h0u | h0v <;> rcases m1 with h1u | h1v
    · exact h0u
    · exact h0u
    · rw [h0v, h1u] at h0; exact absurd (huv.trans h0) (lt_irrefl _)
    · rw [h0v, h1v] at h0; exact absurd h0 (lt_irrefl _)
  have hv_eq : ({u, v} : Finset V).orderEmbOfFin hcard 1 = v := by
    rcases m0 with h0u | h0v <;> rcases m1 with h1u | h1v
    · rw [h0u, h1u] at h0; exact absurd h0 (lt_irrefl _)
    · exact h1v
    · rw [h0v, h1u] at h0; exact absurd (huv.trans h0) (lt_irrefl _)
    · exact h1v
  have hf0 : insertFaceCell K ({u, v} : Finset V) hcard hfaces 0 =
      RealizationCell.vertex K v :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [insertFaceCell_val, RealizationCell.vertex_val, hu_eq]
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ huv.ne', Or.inr h⟩⟩)
  have hf1 : insertFaceCell K ({u, v} : Finset V) hcard hfaces 1 =
      RealizationCell.vertex K u :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [insertFaceCell_val, RealizationCell.vertex_val, hv_eq]
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ huv.ne, Or.inl h⟩⟩)
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]

private lemma finite_face_fin3 (K : AbstractSimplicialComplex (Fin 3)) :
    Finite (TauCeti.SetLike.Face K) := by
  have hfin : K.faces.Finite := Set.toFinite _
  exact hfin

/-- **Direct-sum counterexample when `∂_1 σ ∈ U_0(K)`**: when `σ = \{0, 2\}` closes the two-edge
path `0 - 1 - 2` on `Fin 3`, `∂_1 σ ∈ U_0(K)` and
`dim U_0(K') = dim U_0(K) = 2 ≠ dim U_0(K) + 1`. -/
theorem erratum_lem_block_non_direct_sum :
    ∃ (K : AbstractSimplicialComplex (Fin 3))
      (_ : Finite (TauCeti.SetLike.Face K))
      (σ : Finset (Fin 3)) (hcard : σ.card = 0 + 2)
      (hfaces : ∀ τ, τ.Nonempty → τ ⊂ σ → τ ∈ K),
      let K' := insertSimplex K σ (Finset.card_pos.mp (by omega)) hfaces
      σ ∉ K ∧
      boundaryChain K σ hcard hfaces ∈ upImageSubmodule K 0 ∧
      upDim K' 0 = upDim K 0 ∧ upDim K' 0 ≠ upDim K 0 + 1 := by
  let P3 : AbstractSimplicialComplex (Fin 3) :=
    { faces := {τ : Finset (Fin 3) | τ.Nonempty ∧ (τ ⊆ {0, 1} ∨ τ ⊆ {1, 2})}
      isRelLowerSet_faces := by
        rintro ρ ⟨hρ, hsub⟩
        refine ⟨hρ, fun τ hτσ hτ ↦ ?_⟩
        rcases hsub with h01 | h12
        · exact ⟨hτ, Or.inl (hτσ.trans h01)⟩
        · exact ⟨hτ, Or.inr (hτσ.trans h12)⟩
      singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩ }
  let := finite_face_fin3 P3
  let σ : Finset (Fin 3) := {0, 2}
  have hcard : σ.card = 0 + 2 := by decide
  have hnotMem : σ ∉ P3 := by
    change σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2}) → False
    decide
  have hfaces : ∀ τ : Finset (Fin 3), τ.Nonempty → τ ⊂ σ → τ ∈ P3 := by
    intro τ hτne hτss
    have hlt : τ.card < 0 + 2 := hcard ▸ Finset.card_lt_card hτss
    have h1 : τ.card = 1 := by have := Finset.card_pos.mpr hτne; omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    exact P3.singleton_mem w
  have hu : boundaryChain P3 σ hcard hfaces ∈ upImageSubmodule P3 0 := by
    have he01 : ({0, 1} : Finset (Fin 3)) ∈ P3 := ⟨by decide, Or.inl Finset.Subset.rfl⟩
    have he12 : ({1, 2} : Finset (Fin 3)) ∈ P3 := ⟨by decide, Or.inr Finset.Subset.rfl⟩
    let c01 : P3.RealizationCell 1 :=
      ⟨⟨{0, 1}, he01⟩, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)⟩
    let c12 : P3.RealizationCell 1 :=
      ⟨⟨{1, 2}, he12⟩, Finset.card_pair (by decide : (1 : Fin 3) ≠ 2)⟩
    refine ⟨P3.hilbertBasis 1 c01 + P3.hilbertBasis 1 c12, ?_⟩
    have hcb01 := chainBoundary_zero_edge P3 (by decide : (0 : Fin 3) < 1) he01
    have hcb12 := chainBoundary_zero_edge P3 (by decide : (1 : Fin 3) < 2) he12
    dsimp at hcb01 hcb12
    rw [ContinuousLinearMap.coe_coe, map_add, hcb01, hcb12,
      boundaryChain_zero_edge P3 (by decide : (0 : Fin 3) < 2) hcard hfaces]
    abel
  obtain ⟨hdim, _⟩ := upEigenvalues_insertSimplex_sub_le_of_mem P3 σ hcard hnotMem hfaces hu
  exact ⟨P3, finite_face_fin3 P3, σ, hcard, hfaces, hnotMem, hu, hdim, by omega⟩

/-- **Non-orthogonality counterexample when `∂_1 σ ∉ U_0(K)`**: on `Fin 3`, let `K` consist of
the single edge `\{0, 1\}` and isolated vertex `\{2\}`, and insert `σ = \{1, 2\}`. Then
`u = ∂_1 σ ∉ U_0(K)`, yet `⟪u, ∂_1 \{0, 1\}⟫ = -1 ≠ 0`, so `u / ‖u‖₂` is not orthogonal to
`U_0(K)`. -/
theorem erratum_lem_block_non_orthogonal :
    ∃ (K : AbstractSimplicialComplex (Fin 3))
      (_ : Finite (TauCeti.SetLike.Face K))
      (σ : Finset (Fin 3)) (hcard : σ.card = 0 + 2)
      (hfaces : ∀ τ, τ.Nonempty → τ ⊂ σ → τ ∈ K),
      σ ∉ K ∧
      boundaryChain K σ hcard hfaces ∉ upImageSubmodule K 0 ∧
      ∃ v ∈ upImageSubmodule K 0, ⟪boundaryChain K σ hcard hfaces, v⟫_ℝ ≠ 0 := by
  let K1 : AbstractSimplicialComplex (Fin 3) :=
    { faces := {τ : Finset (Fin 3) | τ.Nonempty ∧ (τ ⊆ {0, 1} ∨ τ = {2})}
      isRelLowerSet_faces := by
        rintro ρ ⟨hρ, hsub⟩
        refine ⟨hρ, fun τ hτσ hτ ↦ ?_⟩
        rcases hsub with h01 | h2
        · exact ⟨hτ, Or.inl (hτσ.trans h01)⟩
        · subst h2
          exact ⟨hτ, Or.inr (hτ.subset_singleton_iff.mp hτσ)⟩
      singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩ }
  let := finite_face_fin3 K1
  let σ : Finset (Fin 3) := {1, 2}
  have hcard : σ.card = 0 + 2 := by decide
  have hnotMem : σ ∉ K1 := by
    change σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ = {2}) → False
    decide
  have hfaces : ∀ τ : Finset (Fin 3), τ.Nonempty → τ ⊂ σ → τ ∈ K1 := by
    intro τ hτne hτss
    have hlt : τ.card < 0 + 2 := hcard ▸ Finset.card_lt_card hτss
    have h1 : τ.card = 1 := by have := Finset.card_pos.mpr hτne; omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    exact K1.singleton_mem w
  have he01 : ({0, 1} : Finset (Fin 3)) ∈ K1 := ⟨by decide, Or.inl Finset.Subset.rfl⟩
  let c01 : K1.RealizationCell 1 :=
    ⟨⟨{0, 1}, he01⟩, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)⟩
  have hc01_uniq : ∀ c : K1.RealizationCell 1, c = c01 := by
    intro c
    have hmem := c.1.2
    change c.1.1.Nonempty ∧ (c.1.1 ⊆ {0, 1} ∨ c.1.1 = {2}) at hmem
    rcases hmem.2 with h01 | h2
    · exact RealizationCell.ext (Finset.eq_of_subset_of_card_le h01 (by rw [c.2, c01.2]))
    · have hc2 := c.2
      rw [h2, Finset.card_singleton] at hc2
      omega
  have hu_eq : boundaryChain K1 σ hcard hfaces =
      K1.hilbertBasis 0 (RealizationCell.vertex K1 2) -
        K1.hilbertBasis 0 (RealizationCell.vertex K1 1) :=
    boundaryChain_zero_edge K1 (by decide : (1 : Fin 3) < 2) hcard hfaces
  have hu_notMem : boundaryChain K1 σ hcard hfaces ∉ upImageSubmodule K1 0 := by
    rintro ⟨y, hy⟩
    have hy01 : y = y c01 • K1.hilbertBasis 1 c01 := by
      ext c
      rw [hc01_uniq c, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        K1.hilbertBasis_apply_self, mul_one]
    have hcb01 := chainBoundary_zero_edge K1 (by decide : (0 : Fin 3) < 1) he01
    dsimp at hcb01
    have h2_eq : chainBoundary K1 0 y (RealizationCell.vertex K1 2) = 0 := by
      rw [hy01, map_smul, hcb01, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hilbertBasis_vertex_apply, hilbertBasis_vertex_apply]
      norm_num
    have h2_val := congrArg (fun x : K1.HilbertChain 0 ↦ x (RealizationCell.vertex K1 2)) hy
    rw [ContinuousLinearMap.coe_coe, h2_eq, hu_eq, lp.coeFn_sub, Pi.sub_apply,
      hilbertBasis_vertex_apply, hilbertBasis_vertex_apply] at h2_val
    norm_num at h2_val
  let v := chainBoundary K1 0 (K1.hilbertBasis 1 c01)
  have hv_mem : v ∈ upImageSubmodule K1 0 := ⟨K1.hilbertBasis 1 c01, rfl⟩
  have hv_eq : v = K1.hilbertBasis 0 (RealizationCell.vertex K1 1) -
      K1.hilbertBasis 0 (RealizationCell.vertex K1 0) :=
    chainBoundary_zero_edge K1 (by decide : (0 : Fin 3) < 1) he01
  have hinner : ⟪boundaryChain K1 σ hcard hfaces, v⟫_ℝ = -1 := by
    rw [hu_eq, hv_eq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [K1.inner_hilbertBasis_left, hilbertBasis_vertex_apply]
    norm_num
  exact ⟨K1, finite_face_fin3 K1, σ, hcard, hfaces, hnotMem, hu_notMem, v, hv_mem,
    by rw [hinner]; norm_num⟩

/-- **Two-vertex graph edge boundary norm and sharpness counterexample**: on the two-vertex
complex `K = ⊥ : AbstractSimplicialComplex (Fin 2)`, inserting the single edge `σ = \{0, 1\}`
gives `‖∂₁ σ‖₂ = √2 ≠ 1` (`‖∂₁ σ‖₂² = 2`), `upDim K' 0 = 1`, and `upEigenvalues K' 0 0 = 2`.
For the corresponding graph Laplacian `L = Matrix.vecMulVec ![1, -1] ![1, -1]`, the ascending
eigenvalues of `L` are `(0, 2)`, and duplicating the edge (`L + u uᵀ = 2 • L`) produces ascending
eigenvalues `(0, 4)`, yielding an eigenvalue displacement
`|4 - 2| = 2 = ‖∂₁ σ‖₂² < 2 √2 = 2 ‖∂₁ σ‖₂`. -/
theorem erratum_klee_stamps_two_vertex_norm :
    let K : AbstractSimplicialComplex (Fin 2) := ⊥
    let σ : Finset (Fin 2) := {0, 1}
    have hcard : σ.card = 0 + 2 := by decide
    have hfaces : ∀ τ : Finset (Fin 2), τ.Nonempty → τ ⊂ σ → τ ∈ K := by
      intro τ hτne hτss
      have hlt : τ.card < 0 + 2 := hcard ▸ Finset.card_lt_card hτss
      have h1 : τ.card = 1 := by have := Finset.card_pos.mpr hτne; omega
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      exact K.singleton_mem w
    let K' := insertSimplex K σ (Finset.card_pos.mp (by omega)) hfaces
    let u : Fin 2 → ℝ := ![1, -1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u u
    let hL := isHermitian_vecMulVec_self u
    let hL2 := hL.add (isHermitian_vecMulVec_self u)
    ‖boundaryChain K σ hcard hfaces‖ = Real.sqrt 2 ∧
      ‖boundaryChain K σ hcard hfaces‖ ≠ 1 ∧
      u ⬝ᵥ u = 2 ∧
      L + Matrix.vecMulVec u u = (2 : ℝ) • L ∧
      hL.eigenvaluesInc 0 = 0 ∧
      hL.eigenvaluesInc 1 = 2 ∧
      hL2.eigenvaluesInc 0 = 0 ∧
      hL2.eigenvaluesInc 1 = 4 ∧
      |hL2.eigenvaluesInc 1 - hL.eigenvaluesInc 1| < 2 * ‖boundaryChain K σ hcard hfaces‖ ∧
      ∃ hdim : upDim K' 0 = 1,
        upEigenvalues K' 0 (Fin.cast hdim.symm ⟨0, by simp⟩) = 2 ∧
        |upEigenvalues K' 0 (Fin.cast hdim.symm ⟨0, by simp⟩) - 0| <
          2 * ‖boundaryChain K σ hcard hfaces‖ := by
  intro K σ hcard hfaces K' u L hL hL2
  have hnorm_sq : ‖boundaryChain K σ hcard hfaces‖ ^ 2 = 2 := by
    rw [norm_sq_boundaryChain K σ hcard hfaces]
    norm_num
  have hnorm : ‖boundaryChain K σ hcard hfaces‖ = Real.sqrt 2 := by
    rw [norm_boundaryChain K σ hcard hfaces]
    norm_num
  have hnorm_ne1 : ‖boundaryChain K σ hcard hfaces‖ ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hnorm_sq
    norm_num at hnorm_sq
  have hu_dot : u ⬝ᵥ u = 2 := by
    simp [u, dotProduct, Fin.sum_univ_two]
    norm_num
  have hL2_eq : L + Matrix.vecMulVec u u = (2 : ℝ) • L := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, u] <;> norm_num
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -s else s
  have hU_unitary : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> rw [hs_sq] <;> norm_num
  have hdiagL : Uᴴ * L * U = Matrix.diagonal (![0, 2] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, L, u, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf; rw [hs_sq]; norm_num
  have hdiagL2 : Uᴴ * (L + Matrix.vecMulVec u u) * U =
      Matrix.diagonal (![0, 4] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, L, u, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf; rw [hs_sq]; norm_num
  let hD1 : (Matrix.diagonal (![0, 2] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  let hD2 : (Matrix.diagonal (![0, 4] : Fin 2 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have hmono1 : Monotone (![0, 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmono2 : Monotone (![0, 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hconj1 : (Matrix.isHermitian_conjTranspose_mul_mul U hL).eigenvaluesInc =
      hL.eigenvaluesInc := funext fun i ↦
    hL.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU_unitary i
  have hconj2 : (Matrix.isHermitian_conjTranspose_mul_mul U hL2).eigenvaluesInc =
      hL2.eigenvaluesInc := funext fun i ↦
    hL2.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU_unitary i
  have heigL0 : hL.eigenvaluesInc 0 = 0 := by
    rw [← hconj1, Matrix.IsHermitian.eigenvaluesInc_congr hdiagL
      (Matrix.isHermitian_conjTranspose_mul_mul U hL) hD1,
      hD1.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono1 0]
    rfl
  have heigL1 : hL.eigenvaluesInc 1 = 2 := by
    rw [← hconj1, Matrix.IsHermitian.eigenvaluesInc_congr hdiagL
      (Matrix.isHermitian_conjTranspose_mul_mul U hL) hD1,
      hD1.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono1 1]
    rfl
  have heigL20 : hL2.eigenvaluesInc 0 = 0 := by
    rw [← hconj2, Matrix.IsHermitian.eigenvaluesInc_congr hdiagL2
      (Matrix.isHermitian_conjTranspose_mul_mul U hL2) hD2,
      hD2.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono2 0]
    rfl
  have heigL21 : hL2.eigenvaluesInc 1 = 4 := by
    rw [← hconj2, Matrix.IsHermitian.eigenvaluesInc_congr hdiagL2
      (Matrix.isHermitian_conjTranspose_mul_mul U hL2) hD2,
      hD2.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono2 1]
    rfl
  have hlt : (2 : ℝ) < 2 * ‖boundaryChain K σ hcard hfaces‖ := by
    rw [hnorm]
    refine (sq_lt_sq₀ (by norm_num) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt_mat : |hL2.eigenvaluesInc 1 - hL.eigenvaluesInc 1| <
      2 * ‖boundaryChain K σ hcard hfaces‖ := by
    rw [heigL21, heigL1, show |(4 : ℝ) - 2| = 2 by norm_num]
    exact hlt
  have hK_eq : K = standardSuccSimplexBoundary 0 := by
    apply SetLike.ext
    intro τ
    rw [mem_standardSuccSimplexBoundary_iff]
    change τ ∈ (⊥ : AbstractSimplicialComplex (Fin 2)) ↔
      τ.Nonempty ∧ τ ⊂ (Finset.univ : Finset (Fin 2))
    rw [TauCeti.AbstractSimplicialComplex.mem_bot, Finset.ssubset_univ_iff]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩
    · rintro ⟨hne, hne_univ⟩
      have hle : τ.card ≤ 2 := by simpa using Finset.card_le_univ τ
      have hne2 : τ.card ≠ 2 := fun h2 ↦
        hne_univ (Finset.eq_univ_of_card τ (by simpa using h2))
      have h1 : τ.card = 1 := by have := Finset.card_pos.mpr hne; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨v, rfl⟩
  let K0 := insertSimplex (standardSuccSimplexBoundary 0)
    (Finset.univ : Finset (Fin 2)) (Finset.univ_nonempty)
    (fun τ hτne hτss ↦ mem_standardSuccSimplexBoundary_iff.mpr ⟨hτne, hτss⟩)
  obtain ⟨hdim0, _, heig0, _⟩ := simplexBoundary_sharpness_witness 0
  have hK'_eq : K' = K0 := by
    apply SetLike.ext
    intro τ
    change τ ∈ K' ↔ τ ∈ K0
    rw [mem_insertSimplex_iff, mem_insertSimplex_iff, ← hK_eq]
    have hσ_univ : σ = (Finset.univ : Finset (Fin 2)) := by decide
    rw [hσ_univ]
  have hcongr : ∀ {A B : AbstractSimplicialComplex (Fin 2)}
      [Finite (TauCeti.SetLike.Face A)] [Finite (TauCeti.SetLike.Face B)]
      (h : A = B), ∃ hdimAB : upDim A 0 = upDim B 0,
        ∀ j : Fin (upDim A 0), upEigenvalues A 0 j = upEigenvalues B 0 (Fin.cast hdimAB j) := by
    intro A B _ _ h
    subst h
    exact ⟨rfl, fun _ ↦ rfl⟩
  obtain ⟨hdimAB, heigAB⟩ := hcongr hK'_eq
  have hdim : upDim K' 0 = 1 := hdimAB.trans hdim0
  have heigK' : upEigenvalues K' 0 (Fin.cast hdim.symm ⟨0, by simp⟩) = 2 := by
    have h2 : ((0 : ℕ) + 2 : ℝ) = 2 := by norm_num
    rw [h2] at heig0
    have hspec := heigAB (Fin.cast hdim.symm ⟨0, by simp⟩)
    have hcast : Fin.cast hdimAB (Fin.cast hdim.symm ⟨0, by simp⟩) =
        Fin.cast hdim0.symm ⟨0, by simp⟩ := Fin.ext rfl
    rw [hcast] at hspec
    exact hspec.trans heig0
  have hlt_simp : |upEigenvalues K' 0 (Fin.cast hdim.symm ⟨0, by simp⟩) - 0| <
      2 * ‖boundaryChain K σ hcard hfaces‖ := by
    rw [heigK', sub_zero, abs_of_pos (by norm_num)]
    exact hlt
  exact ⟨hnorm, hnorm_ne1, hu_dot, hL2_eq, heigL0, heigL1, heigL20, heigL21, hlt_mat,
    hdim, heigK', hlt_simp⟩

end LemmaBlockAndFigureFour

end Papers.arxiv_2506_21352
