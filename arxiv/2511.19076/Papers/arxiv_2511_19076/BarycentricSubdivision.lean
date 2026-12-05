module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.Basic
public import Papers.arxiv_2511_19076.SetCompositions
public import Papers.arxiv_2511_19076.DecoratedSetCompositions
public import Papers.arxiv_2511_19076.SimplicialComplexes

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barycentric Subdivisions of Simplices, Face Counts, and Concrete Examples

Formalizes Section 2.4 (`\eqref{eq:fiDelta}`) and the worked simplicial examples of Konvalinka
and Petersen, *The Eulerian numbers can D.I.E.* (`arXiv:2511.19076`, `sec:topology`):
- The standard $(n - 1)$-simplex `simplexComplex n`, its boundary `simplexBoundaryComplex n`,
  and their barycentric subdivisions $\Delta_n$ (`barycentricSimplex n`) and $\Delta'_n$
  (`barycentricSimplexBoundary n`).
- Bijection between `i`-vertex flags of $\Delta'_n$ and `SetComposition n (i + 1)`
  (`augFaceBarycentricBoundaryEquivSetComp`), proving
  $\tilde{f}_i(\Delta'_n) = \genfrac{\{}{\}}{0pt}{}{n}{i + 1} (i + 1)!$ and
  $\tilde{f}_i(\Delta_n) = \genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1} i!$
  (`augFaceCount_barycentricSimplex`, Equation `\eqref{eq:fiDelta}`).
- Worked examples from Figures `fig:nonpure` (`nonpureExampleComplex`) and `fig:pure`
  (`pureExampleComplex`), plus the three alternating-sum identities for
  $\langle \begin{smallmatrix} 5 \\ 2 \end{smallmatrix} \rangle = 66$.

## Main declarations

- `Papers.«arxiv-2511.19076».simplexComplex`, `Papers.«arxiv-2511.19076».barycentricSimplex`,
  `Papers.«arxiv-2511.19076».simplexBoundaryComplex`,
  `Papers.«arxiv-2511.19076».barycentricSimplexBoundary`: the $(n - 1)$-simplex, its boundary,
  and their barycentric subdivisions $\Delta_n$ and $\Delta'_n$.
- `Papers.«arxiv-2511.19076».augFaceCount_barycentricSimplexBoundary`,
  `Papers.«arxiv-2511.19076».augFaceCount_barycentricSimplex`: face counts of $\Delta'_n$ and
  $\Delta_n$ (Equation `\eqref{eq:fiDelta}`).

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Introduction (lines 149–160): `eulerianNumber_five_two_eq1`, `eulerianNumber_five_two_eq2`,
  `eulerianNumber_five_two_eq3`.
- Section 2.2 (lines 459–529, Figure `fig:nonpure`): `nonpureExampleComplex`,
  `nonpureExample_not_isPure`.
- Section 2.2 (lines 544–626, Figure `fig:pure`): `pureExampleComplex`, `pureExample_isPure`,
  `pureExamplePartition`.
- Section 2.4 (lines 661–845, `\eqref{eq:fiDelta}`): `barycentricSimplex`,
  `barycentricSimplexBoundary`, `augFaceCount_barycentricSimplexBoundary`,
  `augFaceCount_barycentricSimplex`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. Cardinality-First Linear Order on Simplicial Faces -/

section FaceOrder

/-- Lexicographic `(card, sorted vertices)` key used to linearly order simplicial faces. -/
noncomputable def faceSortKey {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (S : TauCeti.SetLike.Face K) : ℕ ×ₗ List (Fin n) :=
  toLex (S.1.card, S.1.sort (· ≤ ·))

lemma faceSortKey_injective {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} :
    Function.Injective (faceSortKey (K := K)) := by
  intro S₁ S₂ h
  have hlist : S₁.1.sort (· ≤ ·) = S₂.1.sort (· ≤ ·) :=
    (Prod.mk.inj (toLex.injective h)).2
  apply Subtype.ext
  ext x
  rw [← Finset.mem_sort (r := (· ≤ ·)), hlist, Finset.mem_sort]

/-- Wrapper around a face of `K` endowed with the cardinality-first linear order (avoiding
collision with the subset partial order on `TauCeti.SetLike.Face K`). -/
@[ext]
structure OrderedFace {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) where
  /-- The underlying face of `K`. -/
  face : TauCeti.SetLike.Face K

lemma orderedFace_face_injective {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} :
    Function.Injective (OrderedFace.face (K := K)) :=
  fun _ _ h ↦ OrderedFace.ext h

/-- `DecidableEq` on `OrderedFace K` inherited from `TauCeti.SetLike.Face K`. -/
@[instance_reducible]
noncomputable def instDecidableEqOrderedFace {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    DecidableEq (OrderedFace K) :=
  orderedFace_face_injective.decidableEq

/-- Cardinality-first linear order on `OrderedFace K`, so `S₁.1 ⊂ S₂.1` implies `⟨S₁⟩ < ⟨S₂⟩`. -/
@[instance_reducible]
noncomputable def faceLinearOrder {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    LinearOrder (OrderedFace K) :=
  LinearOrder.lift' (fun x : OrderedFace K ↦ faceSortKey x.face)
    (faceSortKey_injective.comp orderedFace_face_injective)

scoped[OrderedFaceOrder] attribute [instance] Papers.arxiv_2511_19076.instDecidableEqOrderedFace
scoped[OrderedFaceOrder] attribute [instance] Papers.arxiv_2511_19076.faceLinearOrder

lemma faceLinearOrder_lt_of_ssubset {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {S₁ S₂ : TauCeti.SetLike.Face K} (hsub : S₁.1 ⊂ S₂.1) :
    (faceLinearOrder K).lt ⟨S₁⟩ ⟨S₂⟩ :=
  show faceSortKey S₁ < faceSortKey S₂ from Prod.Lex.left _ _ (Finset.card_lt_card hsub)

lemma faceLinearOrder_ssubset_of_lt_of_nested {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {S₁ S₂ : TauCeti.SetLike.Face K}
    (hlt : (faceLinearOrder K).lt ⟨S₁⟩ ⟨S₂⟩) (hnest : S₁.1 ⊆ S₂.1 ∨ S₂.1 ⊆ S₁.1) :
    S₁.1 ⊂ S₂.1 := by
  change faceSortKey S₁ < faceSortKey S₂ at hlt
  rcases hnest with h12 | h21
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun heq ↦ ?_⟩
    have : S₁ = S₂ := Subtype.ext heq
    subst this
    exact lt_irrefl (faceSortKey S₁) hlt
  · exfalso
    have hcard : S₂.1.card ≤ S₁.1.card := Finset.card_le_card h21
    have hlex : faceSortKey S₁ < faceSortKey S₂ := hlt
    rw [Prod.Lex.lt_iff] at hlex
    rcases hlex with hlt_card | ⟨hcard_eq, _⟩
    · have hlt' : S₁.1.card < S₂.1.card := hlt_card
      omega
    · have : S₁ = S₂ := Subtype.ext (Finset.eq_of_subset_of_card_le h21 (le_of_eq hcard_eq)).symm
      subst this
      exact lt_irrefl (faceSortKey S₁) hlt

end FaceOrder

/-! ### 2. Simplex, Boundary Simplex, and Barycentric Subdivisions `Δ_n` and `Δ'_n` -/

section BarycentricSimplex

open scoped OrderedFaceOrder

/-- The standard `(n - 1)`-simplex `Σ_n` on vertex set `Fin n`. -/
def simplexComplex (n : ℕ) : PreAbstractSimplicialComplex (Fin n) :=
  PreAbstractSimplicialComplex.simplex Finset.univ

/-- The boundary complex `∂Σ_n` of the `(n - 1)`-simplex on vertex set `Fin n`. -/
def simplexBoundaryComplex (n : ℕ) : PreAbstractSimplicialComplex (Fin n) :=
  PreAbstractSimplicialComplex.simplexBoundary Finset.univ

/-- The barycentric subdivision `Δ_n` of the `(n - 1)`-simplex `Σ_n`. -/
noncomputable def barycentricSimplex (n : ℕ) :
    AbstractSimplicialComplex (TauCeti.SetLike.Face (simplexComplex n)) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n)

/-- The barycentric subdivision `Δ'_n` of the boundary complex `∂Σ_n`. -/
noncomputable def barycentricSimplexBoundary (n : ℕ) :
    AbstractSimplicialComplex (TauCeti.SetLike.Face (simplexBoundaryComplex n)) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexBoundaryComplex n)

/-- Ordered tuples of `m` nonempty pairwise-disjoint blocks partitioning
`Finset.univ : Finset (Fin n)`. -/
@[ext]
structure OrderedBlockTuple (n m : ℕ) where
  /-- The `m` ordered nonempty blocks `B_0, ..., B_{m-1}`. -/
  block : Fin m → Finset (Fin n)
  /-- Every block is nonempty. -/
  nonempty : ∀ b : Fin m, (block b).Nonempty
  /-- Distinct blocks are disjoint. -/
  disjoint : ∀ b₁ b₂ : Fin m, b₁ ≠ b₂ → Disjoint (block b₁) (block b₂)
  /-- The union of all blocks is `Finset.univ`. -/
  biUnion_univ : Finset.univ.biUnion block = Finset.univ

lemma orderedBlockTuple_block_injective {n m : ℕ} (B : OrderedBlockTuple n m) :
    Function.Injective B.block := by
  intro b₁ b₂ heq
  by_contra hne
  obtain ⟨x, hx⟩ := B.nonempty b₁
  have hx₂ : x ∈ B.block b₂ := heq ▸ hx
  exact Finset.disjoint_left.mp (B.disjoint b₁ b₂ hne) hx hx₂

/-- Forward map from `OrderedBlockTuple n m` to ordered `Finpartition`s of `Finset.univ`. -/
noncomputable def orderedBlockTupleToOrderedFinpartition {n m : ℕ} (B : OrderedBlockTuple n m) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = m} × Equiv.Perm (Fin m) :=
  let parts : Finset (Finset (Fin n)) := Finset.univ.image B.block
  have hparts_card : #parts = m := by
    rw [Finset.card_image_of_injective _ (orderedBlockTuple_block_injective B),
      Finset.card_univ, Fintype.card_fin]
  let P : Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := parts
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA C hC hne
        rcases Finset.mem_image.mp hA with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨b₂, _, rfl⟩
        exact B.disjoint b₁ b₂ fun h ↦ hne (congrArg B.block h)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
        have hx : x ∈ Finset.univ.biUnion B.block := by
          rw [B.biUnion_univ]
          exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx with ⟨b, _, hxb⟩
        exact ⟨B.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hxb⟩
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]
        rintro ⟨b, _, hb⟩
        exact (Finset.nonempty_iff_ne_empty.mp (B.nonempty b)) hb }
  let eParts : Fin m ≃ P.parts :=
    { toFun := fun b ↦ ⟨B.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
      invFun := fun A ↦ Classical.choose (Finset.mem_image.mp A.2)
      left_inv := fun b ↦
        orderedBlockTuple_block_injective B
          (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩ :
              B.block b ∈ P.parts))).2
      right_inv := fun A ↦
        Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp A.2)).2 }
  let σ : Equiv.Perm (Fin m) :=
    eParts.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hparts_card))
  ⟨⟨P, hparts_card⟩, σ⟩

/-- Inverse map from ordered `Finpartition`s of `Finset.univ` to `OrderedBlockTuple n m`. -/
noncomputable def orderedBlockTupleOfOrderedFinpartition {n m : ℕ}
    (p : {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = m} × Equiv.Perm (Fin m)) :
    OrderedBlockTuple n m :=
  let P := p.1.1
  have hP : #P.parts = m := p.1.2
  let ordEquiv : Fin m ≃ P.parts :=
    p.2.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)).symm
  { block := fun b ↦ (ordEquiv b).1
    nonempty := fun b ↦ P.nonempty_of_mem_parts (ordEquiv b).2
    disjoint := fun b₁ b₂ hne ↦
      P.disjoint (ordEquiv b₁).2 (ordEquiv b₂).2 fun h ↦ hne (ordEquiv.injective (Subtype.ext h))
    biUnion_univ := by
      have h1 : (Finset.univ.biUnion fun b : Fin m ↦ (ordEquiv b).1) = P.parts.sup id := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sup, id_eq]
        exact ⟨fun ⟨b, hb⟩ ↦ ⟨(ordEquiv b).1, (ordEquiv b).2, hb⟩,
          fun ⟨A, hA, hx⟩ ↦ ⟨ordEquiv.symm ⟨A, hA⟩, by simpa using hx⟩⟩
      exact h1.trans P.sup_parts }

/-- Equivalence between `OrderedBlockTuple n m` and ordered `Finpartition`s of `Finset.univ` into
`m` nonempty parts. -/
noncomputable def orderedBlockTupleEquivOrderedFinpartition (n m : ℕ) :
    OrderedBlockTuple n m ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = m} × Equiv.Perm (Fin m) where
  toFun := orderedBlockTupleToOrderedFinpartition
  invFun := orderedBlockTupleOfOrderedFinpartition
  left_inv B := by
    apply OrderedBlockTuple.ext
    funext b
    dsimp only [orderedBlockTupleOfOrderedFinpartition, orderedBlockTupleToOrderedFinpartition,
      Equiv.trans_apply]
    simp
  right_inv p := by
    obtain ⟨⟨P, hP⟩, σ⟩ := p
    have hP_eq :
        (orderedBlockTupleToOrderedFinpartition
          (orderedBlockTupleOfOrderedFinpartition ⟨⟨P, hP⟩, σ⟩)).1.1 = P := by
      ext A
      dsimp only [orderedBlockTupleToOrderedFinpartition, orderedBlockTupleOfOrderedFinpartition]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      let ordEquiv : Fin m ≃ P.parts :=
        σ.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)).symm
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (ordEquiv b).2,
        fun hA ↦ ⟨ordEquiv.symm ⟨A, hA⟩, congrArg Subtype.val (ordEquiv.apply_symm_apply ⟨A, hA⟩)⟩⟩
    have h1 :
        (orderedBlockTupleToOrderedFinpartition
          (orderedBlockTupleOfOrderedFinpartition ⟨⟨P, hP⟩, σ⟩)).1 = ⟨P, hP⟩ :=
      Subtype.ext hP_eq
    refine Prod.ext h1 ?_
    ext b
    suffices h :
        ∀ (s₁ s₂ : {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = m})
          (hs : s₁ = s₂) (x₁ : s₁.1.parts) (x₂ : s₂.1.parts),
          x₁.1 = x₂.1 →
          Fintype.equivFinOfCardEq ((Fintype.card_coe s₁.1.parts).trans s₁.2) x₁ =
          Fintype.equivFinOfCardEq ((Fintype.card_coe s₂.1.parts).trans s₂.2) x₂ by
      let ordEquiv : Fin m ≃ P.parts :=
        σ.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)).symm
      have hb := h _ ⟨P, hP⟩ h1
        ⟨(ordEquiv b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
        (ordEquiv b) rfl
      have h_rhs :
          (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP) (ordEquiv b) : ℕ) =
            (σ b : ℕ) := by
        dsimp only [ordEquiv]
        simp
      dsimp only [orderedBlockTupleToOrderedFinpartition, orderedBlockTupleOfOrderedFinpartition,
        Equiv.trans_apply, ordEquiv]
      exact (congrArg Fin.val hb).trans h_rhs
    rintro s₁ _ rfl x₁ x₂ hx
    cases Subtype.ext hx
    rfl

/-- Union of the first `j + 1` blocks `B_0 ∪ ... ∪ B_j` of an ordered block tuple. -/
def prefixBlockSet {n m : ℕ} (B : OrderedBlockTuple n (m + 1)) (j : Fin m) :
    Finset (Fin n) :=
  (Finset.univ.filter fun b : Fin (m + 1) ↦ (b : ℕ) ≤ j).biUnion B.block

lemma prefixBlockSet_mem_boundary {n m : ℕ} (B : OrderedBlockTuple n (m + 1)) (j : Fin m) :
    prefixBlockSet B j ∈ simplexBoundaryComplex n := by
  rw [simplexBoundaryComplex, PreAbstractSimplicialComplex.mem_simplexBoundary]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := B.nonempty ⟨0, Nat.zero_lt_succ m⟩
    refine ⟨x, Finset.mem_biUnion.mpr ⟨⟨0, Nat.zero_lt_succ m⟩, ?_, hx⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    obtain ⟨x, hx⟩ := B.nonempty ⟨m, Nat.lt_succ_self m⟩
    have hx_pre : x ∈ prefixBlockSet B j := heq.symm ▸ Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx_pre with ⟨b, hb, hxb⟩
    have hb_le : (b : ℕ) ≤ j := (Finset.mem_filter.mp hb).2
    have hne : b ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    exact Finset.disjoint_left.mp (B.disjoint b ⟨m, Nat.lt_succ_self m⟩ hne) hxb hx

/-- The `j`-th prefix union `B_0 ∪ ... ∪ B_j` viewed as a vertex of `Δ'_n`. -/
def prefixBlockVertex {n m : ℕ} (B : OrderedBlockTuple n (m + 1)) (j : Fin m) :
    TauCeti.SetLike.Face (simplexBoundaryComplex n) :=
  ⟨prefixBlockSet B j, prefixBlockSet_mem_boundary B j⟩

lemma prefixBlockSet_ssubset_of_lt {n m : ℕ} (B : OrderedBlockTuple n (m + 1))
    {j₁ j₂ : Fin m} (hj : j₁ < j₂) :
    prefixBlockSet B j₁ ⊂ prefixBlockSet B j₂ := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, fun heq ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    have hb_le : (b : ℕ) ≤ j₁ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hb_le (le_of_lt hj)⟩, hxb⟩
  · obtain ⟨x, hx⟩ := B.nonempty ⟨(j₂ : ℕ), Nat.lt_succ_of_lt j₂.isLt⟩
    have hx₂ : x ∈ prefixBlockSet B j₂ :=
      Finset.mem_biUnion.mpr ⟨⟨(j₂ : ℕ), Nat.lt_succ_of_lt j₂.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hx⟩
    have hx₁ : x ∈ prefixBlockSet B j₁ := heq ▸ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨b, hb, hxb⟩
    have hb_le : (b : ℕ) ≤ j₁ := (Finset.mem_filter.mp hb).2
    have hne : b ≠ ⟨(j₂ : ℕ), Nat.lt_succ_of_lt j₂.isLt⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; have := Fin.lt_def.mp hj; omega
    exact Finset.disjoint_left.mp
      (B.disjoint b ⟨(j₂ : ℕ), Nat.lt_succ_of_lt j₂.isLt⟩ hne) hxb hx

/-- Forward map from `i`-vertex augmented faces of `Δ'_n` to `OrderedBlockTuple n (i + 1)`. -/
noncomputable def augFaceToOrderedBlockTuple {n i : ℕ} (hi : i < n)
    (ρ : {ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex //
      ρ.1.card = i}) :
    OrderedBlockTuple n (i + 1) :=
    let ρOrd : Finset (OrderedFace (simplexBoundaryComplex n)) := ρ.1.1.image (fun S ↦ ⟨S⟩)
    have hρOrd_card : ρOrd.card = i := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ OrderedFace.mk.inj h), ρ.2]
    let iso : Fin i ≃o ↥ρOrd := Finset.orderIsoOfFin ρOrd hρOrd_card
    let chain (a : Fin i) : TauCeti.SetLike.Face (simplexBoundaryComplex n) := (iso a).1.face
    let flagSet (m : ℕ) : Finset (Fin n) :=
      if hm : m < i then (chain ⟨m, hm⟩).1 else Finset.univ
    have hchain_mem : ∀ a : Fin i, chain a ∈ ρ.1.1 := by
      intro a
      obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp (iso a).2
      have hEq' : S = chain a := congrArg OrderedFace.face hEq
      exact hEq' ▸ hS
    have hchain_lt : ∀ {a b : Fin i}, a < b →
        (faceLinearOrder (simplexBoundaryComplex n)).lt ⟨chain a⟩ ⟨chain b⟩ :=
      fun hab ↦ iso.strictMono hab
    have hchain_ssub : ∀ {a b : Fin i}, a < b → (chain a).1 ⊂ (chain b).1 := by
      intro a b hab
      have hρ_mem : ρ.1.1 ∈ barycentricSimplexBoundary n := by
        rcases ρ.1.2 with hemp | hmem
        · exfalso
          have h0 : ρ.1.1.card = 0 := Finset.card_eq_zero.mpr hemp
          have ha : 0 < i := Nat.zero_lt_of_lt a.isLt
          omega
        · exact hmem
      have hnest :=
        TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ_mem (hchain_mem a) (hchain_mem b)
      exact faceLinearOrder_ssubset_of_lt_of_nested (hchain_lt hab) hnest
    have hflag_ssub : ∀ {m : ℕ}, m < i → flagSet m ⊂ flagSet (m + 1) := by
      intro m hm
      dsimp only [flagSet]
      rw [dite_eq_left hm]
      by_cases hm1 : m + 1 < i
      · rw [dite_eq_left hm1]
        exact hchain_ssub (Fin.lt_def.mpr (Nat.lt_succ_self m) : (⟨m, hm⟩ : Fin i) < ⟨m + 1, hm1⟩)
      · rw [dite_eq_right hm1]
        exact (PreAbstractSimplicialComplex.mem_simplexBoundary.mp (chain ⟨m, hm⟩).2).2
    { block := fun b ↦
        if (b : ℕ) = 0 then flagSet 0 else flagSet (b : ℕ) \ flagSet ((b : ℕ) - 1)
      nonempty := fun b ↦ by
        by_cases hb0 : (b : ℕ) = 0
        · rw [ite_eq_left hb0]
          dsimp only [flagSet]
          by_cases hi0 : 0 < i
          · rw [dite_eq_left hi0]
            exact (PreAbstractSimplicialComplex.mem_simplexBoundary.mp (chain ⟨0, hi0⟩).2).1
          · rw [dite_eq_right hi0]
            exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · rw [ite_eq_right hb0]
          have hsub : flagSet ((b : ℕ) - 1) ⊂ flagSet (b : ℕ) := by
            have hlt : (b : ℕ) - 1 < i := by have := b.isLt; omega
            have heq : (b : ℕ) - 1 + 1 = (b : ℕ) := by omega
            simpa [heq] using hflag_ssub hlt
          exact Finset.sdiff_nonempty.mpr fun hsub' ↦
            (Nat.not_le_of_gt (Finset.card_lt_card hsub)) (Finset.card_le_card hsub')
      disjoint := fun b₁ b₂ hne ↦ by
        have hflag_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → flagSet m₁ ⊆ flagSet m₂ := by
          intro m₁ m₂ hle
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          induction d with
          | zero => simp
          | succ d ih =>
            by_cases hm : m₁ + d < i
            · exact (ih (Nat.le_add_right _ _)).trans (le_of_lt (hflag_ssub hm))
            · have h1 : flagSet (m₁ + d) = Finset.univ := dite_eq_right hm
              have h2 : flagSet (m₁ + d + 1) = Finset.univ := dite_eq_right (by omega)
              have hadd : m₁ + (d + 1) = m₁ + d + 1 := by omega
              rw [hadd, h2]
              exact Finset.subset_univ _
        wlog hlt : b₁ < b₂ generalizing b₁ b₂
        · exact (this b₂ b₁ hne.symm
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))).symm
        have hb2_pos : (b₂ : ℕ) ≠ 0 := by have := Fin.lt_def.mp hlt; omega
        rw [ite_eq_right hb2_pos, Finset.disjoint_left]
        intro x hx₁ hx₂
        have hx_not : x ∉ flagSet ((b₂ : ℕ) - 1) := (Finset.mem_sdiff.mp hx₂).2
        have hx_in : x ∈ flagSet (b₁ : ℕ) := by
          by_cases hb1 : (b₁ : ℕ) = 0
          · have hx₁' := hx₁
            rw [ite_eq_left hb1] at hx₁'
            rwa [hb1]
          · rw [ite_eq_right hb1] at hx₁
            exact (Finset.mem_sdiff.mp hx₁).1
        have hle : (b₁ : ℕ) ≤ (b₂ : ℕ) - 1 := by have := Fin.lt_def.mp hlt; omega
        exact hx_not (hflag_mono hle hx_in)
      biUnion_univ := by
        have hpre : ∀ (m : ℕ) (hm : m ≤ i),
            (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m).biUnion
              (fun b ↦ if (b : ℕ) = 0 then flagSet 0
                else flagSet (b : ℕ) \ flagSet ((b : ℕ) - 1)) = flagSet m := by
          intro m
          induction m with
          | zero =>
            intro _
            have hsing :
                (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ 0) =
                  {⟨0, Nat.zero_lt_succ i⟩} := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              omega
            rw [hsing, Finset.singleton_biUnion]
            simp
          | succ m ih =>
            intro hm
            have hsplit :
                (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m + 1) =
                  insert ⟨m + 1, Nat.lt_succ_of_le hm⟩
                    (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            rw [hsplit, Finset.biUnion_insert, ih (Nat.le_of_succ_le hm)]
            dsimp only
            rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
            have hsub : flagSet m ⊆ flagSet (m + 1) := le_of_lt (hflag_ssub hm)
            exact Finset.sdiff_union_of_subset hsub
        have hall : (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ i) = Finset.univ := by
          ext b
          simp [Nat.le_of_lt_succ b.isLt]
        have h1 := hpre i le_rfl
        rw [hall] at h1
        rw [h1]
        exact dite_eq_right (Nat.lt_irrefl i) }

/-- Inverse map from `OrderedBlockTuple n (i + 1)` to `i`-vertex augmented faces of `Δ'_n`. -/
noncomputable def orderedBlockTupleToAugFace {n i : ℕ} (_hi : i < n)
    (B : OrderedBlockTuple n (i + 1)) :
    {ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex // ρ.1.card = i} :=
  let ρ : Finset (TauCeti.SetLike.Face (simplexBoundaryComplex n)) :=
    Finset.univ.image (prefixBlockVertex B)
  have hinj : Function.Injective (prefixBlockVertex B) := fun j₁ j₂ h ↦ by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exfalso
      have hss := prefixBlockSet_ssubset_of_lt B hlt
      have hval : prefixBlockSet B j₁ = prefixBlockSet B j₂ := congrArg Subtype.val h
      rw [hval] at hss
      exact ssubset_irrefl _ hss
    · rfl
    · exfalso
      have hss := prefixBlockSet_ssubset_of_lt B hgt
      have hval : prefixBlockSet B j₁ = prefixBlockSet B j₂ := congrArg Subtype.val h
      rw [hval] at hss
      exact ssubset_irrefl _ hss
  have hcard : ρ.card = i := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have haug : IsAugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex ρ := by
    rcases i with _ | m
    · left
      exact Finset.card_eq_zero.mp hcard
    · right
      change ρ ∈
        TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexBoundaryComplex n)
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨Finset.card_pos.mp (by omega), ?_⟩
      intro S₁ hS₁ S₂ hS₂
      rcases Finset.mem_image.mp hS₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨j₂, _, rfl⟩
      rcases le_total j₁ j₂ with hle | hle
      · left
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Finset.Subset.rfl
        · exact le_of_lt (prefixBlockSet_ssubset_of_lt B hlt)
      · right
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Finset.Subset.rfl
        · exact le_of_lt (prefixBlockSet_ssubset_of_lt B hlt)
  ⟨⟨ρ, haug⟩, hcard⟩

/-- Equivalence between `i`-vertex augmented faces of `Δ'_n` (`barycentricSimplexBoundary n`) and
`OrderedBlockTuple n (i + 1)` (`1 ≤ n`, `i < n`). -/
noncomputable def augFaceBarycentricBoundaryEquivOrderedBlockTuple {n i : ℕ}
    (_hn : 1 ≤ n) (hi : i < n) :
    {ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex // ρ.1.card = i} ≃
      OrderedBlockTuple n (i + 1) where
  toFun := augFaceToOrderedBlockTuple hi
  invFun := orderedBlockTupleToAugFace hi
  left_inv ρ := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [augFaceToOrderedBlockTuple, orderedBlockTupleToAugFace]
    let ρOrd : Finset (OrderedFace (simplexBoundaryComplex n)) := ρ.1.1.image (fun S ↦ ⟨S⟩)
    have hρOrd_card : ρOrd.card = i := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ OrderedFace.mk.inj h), ρ.2]
    let iso : Fin i ≃o ↥ρOrd := Finset.orderIsoOfFin ρOrd hρOrd_card
    let chain (a : Fin i) : TauCeti.SetLike.Face (simplexBoundaryComplex n) := (iso a).1.face
    let flagSet (m : ℕ) : Finset (Fin n) :=
      if hm : m < i then (chain ⟨m, hm⟩).1 else Finset.univ
    have hchain_mem : ∀ a : Fin i, chain a ∈ ρ.1.1 := by
      intro a
      obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp (iso a).2
      have hEq' : S = chain a := congrArg OrderedFace.face hEq
      exact hEq' ▸ hS
    have hchain_lt : ∀ {a b : Fin i}, a < b →
        (faceLinearOrder (simplexBoundaryComplex n)).lt ⟨chain a⟩ ⟨chain b⟩ :=
      fun hab ↦ iso.strictMono hab
    have hchain_ssub : ∀ {a b : Fin i}, a < b → (chain a).1 ⊂ (chain b).1 := by
      intro a b hab
      have hρ_mem : ρ.1.1 ∈ barycentricSimplexBoundary n := by
        rcases ρ.1.2 with hemp | hmem
        · exfalso
          have h0 : ρ.1.1.card = 0 := Finset.card_eq_zero.mpr hemp
          have ha : 0 < i := Nat.zero_lt_of_lt a.isLt
          omega
        · exact hmem
      have hnest :=
        TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ_mem (hchain_mem a) (hchain_mem b)
      exact faceLinearOrder_ssubset_of_lt_of_nested (hchain_lt hab) hnest
    have hflag_ssub : ∀ {m : ℕ}, m < i → flagSet m ⊂ flagSet (m + 1) := by
      intro m hm
      dsimp only [flagSet]
      rw [dite_eq_left hm]
      by_cases hm1 : m + 1 < i
      · rw [dite_eq_left hm1]
        exact hchain_ssub (Fin.lt_def.mpr (Nat.lt_succ_self m) : (⟨m, hm⟩ : Fin i) < ⟨m + 1, hm1⟩)
      · rw [dite_eq_right hm1]
        exact (PreAbstractSimplicialComplex.mem_simplexBoundary.mp (chain ⟨m, hm⟩).2).2
    have hpre : ∀ (m : ℕ) (hm : m ≤ i),
        (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m).biUnion
          (fun b ↦ if (b : ℕ) = 0 then flagSet 0
            else flagSet (b : ℕ) \ flagSet ((b : ℕ) - 1)) = flagSet m := by
      intro m
      induction m with
      | zero =>
        intro _
        have hsing :
            (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ 0) =
              {⟨0, Nat.zero_lt_succ i⟩} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hsing, Finset.singleton_biUnion]
        simp
      | succ m ih =>
        intro hm
        have hsplit :
            (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m + 1) =
              insert ⟨m + 1, Nat.lt_succ_of_le hm⟩
                (Finset.univ.filter fun b : Fin (i + 1) ↦ (b : ℕ) ≤ m) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit, Finset.biUnion_insert, ih (Nat.le_of_succ_le hm)]
        dsimp only
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
        exact Finset.sdiff_union_of_subset (le_of_lt (hflag_ssub hm))
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj_eq : prefixBlockVertex (augFaceToOrderedBlockTuple hi ρ) j = chain j := by
        apply Subtype.ext
        dsimp only [augFaceToOrderedBlockTuple, prefixBlockVertex, prefixBlockSet]
        rw [hpre (j : ℕ) (le_of_lt j.isLt)]
        dsimp only [flagSet]
        rw [dite_eq_left j.isLt]
      change prefixBlockVertex (augFaceToOrderedBlockTuple hi ρ) j ∈ ρ.1.1
      rw [hj_eq]
      exact hchain_mem j
    · intro hS
      let S' : ↥ρOrd :=
        ⟨⟨S⟩, Finset.mem_image_of_mem (fun S ↦ (⟨S⟩ : OrderedFace _)) hS⟩
      let j : Fin i := iso.symm S'
      refine ⟨j, ?_⟩
      apply Subtype.ext
      dsimp only [prefixBlockVertex, prefixBlockSet]
      rw [hpre (j : ℕ) (le_of_lt j.isLt)]
      dsimp only [flagSet]
      rw [dite_eq_left j.isLt]
      exact congrArg (fun x : ↥ρOrd ↦ x.1.face.1) (iso.apply_symm_apply S')
  right_inv B := by
    apply OrderedBlockTuple.ext
    funext b
    dsimp only [augFaceToOrderedBlockTuple, orderedBlockTupleToAugFace]
    let ρOrd : Finset (OrderedFace (simplexBoundaryComplex n)) :=
      Finset.image (fun S ↦ (⟨S⟩ : OrderedFace (simplexBoundaryComplex n)))
        (Finset.image (prefixBlockVertex B) Finset.univ)
    have hmono : ∀ {j₁ j₂ : Fin i}, j₁ < j₂ →
        (⟨prefixBlockVertex B j₁⟩ : OrderedFace (simplexBoundaryComplex n)) <
          ⟨prefixBlockVertex B j₂⟩ := fun hlt ↦
      faceLinearOrder_lt_of_ssubset (prefixBlockSet_ssubset_of_lt B hlt)
    have hinj_v : Function.Injective (prefixBlockVertex B) := fun j₁ j₂ h ↦ by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have hss := prefixBlockSet_ssubset_of_lt B hlt
        have hval : prefixBlockSet B j₁ = prefixBlockSet B j₂ := congrArg Subtype.val h
        rw [hval] at hss
        exact ssubset_irrefl _ hss
      · rfl
      · exfalso
        have hss := prefixBlockSet_ssubset_of_lt B hgt
        have hval : prefixBlockSet B j₁ = prefixBlockSet B j₂ := congrArg Subtype.val h
        rw [hval] at hss
        exact ssubset_irrefl _ hss
    have hinj : Function.Injective (fun j : Fin i ↦
        (⟨prefixBlockVertex B j⟩ : OrderedFace (simplexBoundaryComplex n))) :=
      fun _ _ h ↦ hinj_v (congrArg OrderedFace.face h)
    have hcard : ρOrd.card = i := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ OrderedFace.mk.inj h),
        Finset.card_image_of_injective _ hinj_v, Finset.card_univ, Fintype.card_fin]
    let iso : Fin i ≃o ↥ρOrd := Finset.orderIsoOfFin ρOrd hcard
    have hchain_eq : ∀ j : Fin i, (iso j).1.face = prefixBlockVertex B j := by
      let f : Fin i → ↥ρOrd := fun j ↦
        ⟨⟨prefixBlockVertex B j⟩,
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
        hinj (congrArg Subtype.val h)
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, by simp [hcard]⟩
      let e : Fin i ≃o ↥ρOrd :=
        { toEquiv := Equiv.ofBijective f hf_bij
          map_rel_iff' := fun {a b} ↦ by
            change f a ≤ f b ↔ a ≤ b
            constructor
            · intro hle
              by_contra hlt
              exact not_lt_of_ge hle (hmono (lt_of_not_ge hlt))
            · intro hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact le_rfl
              · exact le_of_lt (hmono hlt) }
      have heq : iso = e := by
        apply RelIso.ext
        intro k
        have h_id : ∀ (m : ℕ) (hm : m < i), (iso.trans e.symm) ⟨m, hm⟩ = ⟨m, hm⟩ := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm
            let g := iso.trans e.symm
            have hg_mono : StrictMono g := g.strictMono
            have hle1 : m ≤ (g ⟨m, hm⟩ : ℕ) := by
              by_contra hlt
              have hlt' : (g ⟨m, hm⟩ : ℕ) < m := by omega
              have hfix : g (g ⟨m, hm⟩) = g ⟨m, hm⟩ := ih _ hlt' (g ⟨m, hm⟩).isLt
              exact absurd (hg_mono.injective hfix) (by
                intro h
                have := congrArg Fin.val h
                dsimp only at this
                omega)
            have hle2 : (g ⟨m, hm⟩ : ℕ) ≤ m := by
              let u : Fin i := g.symm ⟨m, hm⟩
              by_contra hgt
              have hu_lt : (u : ℕ) < m := by
                by_contra hu_ge
                have hle_u : (⟨m, hm⟩ : Fin i) ≤ u := Fin.le_def.mpr (by dsimp only; omega)
                have := hg_mono.monotone hle_u
                have hgu : g u = ⟨m, hm⟩ := g.apply_symm_apply ⟨m, hm⟩
                rw [hgu] at this
                have hle_m : (g ⟨m, hm⟩ : ℕ) ≤ m := Fin.le_def.mp this
                omega
              have hfix : g u = u := ih (u : ℕ) hu_lt u.isLt
              have hgu : g u = ⟨m, hm⟩ := g.apply_symm_apply ⟨m, hm⟩
              rw [hgu] at hfix
              have heq_m : (u : ℕ) = m := (congrArg Fin.val hfix).symm
              omega
            exact Fin.ext (le_antisymm hle2 hle1)
        have h1 := congrArg e (h_id (k : ℕ) k.isLt)
        exact (e.apply_symm_apply (iso k)).symm.trans h1
      intro j
      rw [heq]
      rfl
    have hflag_eq : ∀ (m : ℕ) (hm : m < i),
        (if hm' : m < i then (iso ⟨m, hm'⟩).1.face.1 else Finset.univ) =
          prefixBlockSet B ⟨m, hm⟩ := by
      intro m hm
      rw [dite_eq_left hm, hchain_eq ⟨m, hm⟩]
      rfl
    by_cases hb0 : (b : ℕ) = 0
    · rw [ite_eq_left hb0]
      rcases i with _ | m
      · have hb : b = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hb0
        subst hb
        have hsing : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_succ 0⟩} := by
          ext x
          simp only [Finset.mem_univ, true_iff, Finset.mem_singleton, Fin.ext_iff]
          omega
        have hu := B.biUnion_univ
        rw [hsing, Finset.singleton_biUnion] at hu
        rw [dite_eq_right (Nat.lt_irrefl 0), ← hu]
      · rw [hflag_eq 0 (Nat.zero_lt_succ m)]
        dsimp only [prefixBlockSet]
        have hsing :
            (Finset.univ.filter fun c : Fin (m + 2) ↦ (c : ℕ) ≤ 0) =
              {⟨0, Nat.zero_lt_succ (m + 1)⟩} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hsing, Finset.singleton_biUnion]
        have hb : b = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hb0
        rw [hb]
    · rw [ite_eq_right hb0]
      have hb_pos : 0 < (b : ℕ) := Nat.pos_of_ne_zero hb0
      have hb1_lt : (b : ℕ) - 1 < i := by have := b.isLt; omega
      rw [hflag_eq ((b : ℕ) - 1) hb1_lt]
      have hpre_prev :
          prefixBlockSet B ⟨(b : ℕ) - 1, hb1_lt⟩ =
            (Finset.univ.filter fun c : Fin (i + 1) ↦ (c : ℕ) < (b : ℕ)).biUnion B.block := by
        dsimp only [prefixBlockSet]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hpre_prev]
      by_cases hbi : (b : ℕ) < i
      · rw [hflag_eq (b : ℕ) hbi]
        dsimp only [prefixBlockSet]
        have hsplit :
            (Finset.univ.filter fun c : Fin (i + 1) ↦ (c : ℕ) ≤ (b : ℕ)) =
              insert b (Finset.univ.filter fun c : Fin (i + 1) ↦ (c : ℕ) < (b : ℕ)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit, Finset.biUnion_insert, Finset.union_sdiff_cancel_right]
        rw [Finset.disjoint_biUnion_right]
        intro c hc
        have hc_lt : (c : ℕ) < (b : ℕ) := (Finset.mem_filter.mp hc).2
        exact B.disjoint b c fun h ↦ by have := congrArg Fin.val h; omega
      · have hbe : (b : ℕ) = i := by have := b.isLt; omega
        rw [dite_eq_right hbi, ← B.biUnion_univ]
        have hsplit :
            (Finset.univ : Finset (Fin (i + 1))) =
              insert b (Finset.univ.filter fun c : Fin (i + 1) ↦ (c : ℕ) < (b : ℕ)) := by
          ext c
          simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_filter,
            true_and, Fin.ext_iff]
          have := c.isLt
          omega
        conv_lhs =>
          arg 1
          rw [hsplit, Finset.biUnion_insert]
        rw [Finset.union_sdiff_cancel_right]
        rw [Finset.disjoint_biUnion_right]
        intro c hc
        have hc_lt : (c : ℕ) < (b : ℕ) := (Finset.mem_filter.mp hc).2
        exact B.disjoint b c fun h ↦ by have := congrArg Fin.val h; omega

/-- Bijection between `i`-vertex augmented faces of `Δ'_n` (`barycentricSimplexBoundary n`) and
`SetComposition n (i + 1)` (`1 ≤ n`, `i < n`). -/
noncomputable def augFaceBarycentricBoundaryEquivSetComp {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) :
    {ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex // ρ.1.card = i} ≃
      SetComposition n (i + 1) :=
  ((augFaceBarycentricBoundaryEquivOrderedBlockTuple hn hi).trans
    (orderedBlockTupleEquivOrderedFinpartition n (i + 1))).trans
    (setCompositionEquivOrderedFinpartition hn).symm

/-- For `1 ≤ n` and `i < n`, the `i`-th augmented face count of `Δ'_n` equals
$\genfrac{\{}{\}}{0pt}{}{n}{i + 1} (i + 1)!$. -/
theorem augFaceCount_barycentricSimplexBoundary {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) :
    (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex.augFaceCount i =
      Nat.stirlingSecond n (i + 1) * (i + 1).factorial := by
  classical
  rw [← card_augFace_eq_augFaceCount, ← Fintype.card_subtype,
    Fintype.card_congr (augFaceBarycentricBoundaryEquivSetComp hn hi),
    card_setComposition hn (i + 1)]

/-- The top vertex `Finset.univ` of the barycentric subdivision `Δ_n` (`1 ≤ n`). -/
def topSimplexVertex {n : ℕ} (hn : 1 ≤ n) : TauCeti.SetLike.Face (simplexComplex n) :=
  ⟨Finset.univ, PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, Finset.Subset.rfl⟩⟩

@[simp]
lemma topSimplexVertex_val {n : ℕ} (hn : 1 ≤ n) :
    (topSimplexVertex hn).1 = Finset.univ :=
  rfl

/-- Canonical embedding of vertices of `Δ'_n` (proper nonempty subsets of `Fin n`) into vertices
of `Δ_n` (nonempty subsets of `Fin n`). -/
def boundaryVertexToSimplexVertex {n : ℕ}
    (S : TauCeti.SetLike.Face (simplexBoundaryComplex n)) :
    TauCeti.SetLike.Face (simplexComplex n) :=
  ⟨S.1, PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨(PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).1, Finset.subset_univ _⟩⟩

@[simp]
lemma boundaryVertexToSimplexVertex_val {n : ℕ}
    (S : TauCeti.SetLike.Face (simplexBoundaryComplex n)) :
    (boundaryVertexToSimplexVertex S).1 = S.1 :=
  rfl

private lemma stirlingSecond_succ_one (m : ℕ) : Nat.stirlingSecond (m + 1) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, zero_add, one_mul, add_zero, ih]

/-- **Equation `\eqref{eq:fiDelta}`**: for `1 ≤ n` and `0 ≤ i ≤ n`, the `i`-th augmented face count
of the barycentric subdivision `Δ_n` of the `(n - 1)`-simplex satisfies
$$\tilde{f}_i(\Delta_n) = \genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1} i!.$$ -/
theorem augFaceCount_barycentricSimplex {n i : ℕ} (hn : 1 ≤ n) (hin : i ≤ n) :
    (barycentricSimplex n).toPreAbstractSimplicialComplex.augFaceCount i =
      Nat.stirlingSecond (n + 1) (i + 1) * i.factorial := by
  classical
  rw [← card_augFace_eq_augFaceCount]
  let allFaces := Finset.univ.filter
    fun ρ : AugFace (barycentricSimplex n).toPreAbstractSimplicialComplex ↦ ρ.1.card = i
  let withoutTop := allFaces.filter fun ρ ↦ topSimplexVertex hn ∉ ρ.1
  let withTop := allFaces.filter fun ρ ↦ topSimplexVertex hn ∈ ρ.1
  have hsdiff : allFaces \ withTop = withoutTop := by
    ext ρ
    simp only [Finset.mem_sdiff, withTop, withoutTop, Finset.mem_filter]
    tauto
  have hsplit : allFaces.card = withoutTop.card + withTop.card := by
    rw [← hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ allFaces)]
  have hlift_inj : Function.Injective (boundaryVertexToSimplexVertex (n := n)) :=
    fun S₁ S₂ h ↦ Subtype.ext (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) h)
  have hwithout :
      withoutTop.card =
        if hi : i < n then Nat.stirlingSecond n (i + 1) * (i + 1).factorial else 0 := by
    by_cases hi : i < n
    · rw [dite_eq_left hi, ← augFaceCount_barycentricSimplexBoundary hn hi,
        ← card_augFace_eq_augFaceCount]
      refine (Finset.card_bij (t := withoutTop)
        (fun ρ _ ↦ ⟨ρ.1.image boundaryVertexToSimplexVertex, by
          rcases ρ.2 with hemp | hmem
          · left; simp [hemp]
          · right
            have hmem' : ρ.1 ∈
                TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
                  (simplexBoundaryComplex n) := hmem
            change ρ.1.image boundaryVertexToSimplexVertex ∈
              TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n)
            rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hmem' ⊢
            refine ⟨hmem'.1.image _, ?_⟩
            intro U hU V hV
            rcases Finset.mem_image.mp hU with ⟨S₁, hS₁, rfl⟩
            rcases Finset.mem_image.mp hV with ⟨S₂, hS₂, rfl⟩
            exact hmem'.2 S₁ hS₁ S₂ hS₂⟩) ?_ ?_ ?_).symm
      · intro ρ hρ
        have hcard : ρ.1.card = i := (Finset.mem_filter.mp hρ).2
        simp only [withoutTop, allFaces, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_image_of_injective _ hlift_inj, hcard]
        rw [Finset.mem_image]
        rintro ⟨S, _, hS_top⟩
        have hS_univ : S.1 = Finset.univ :=
          congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hS_top
        exact (Finset.ssubset_iff_subset_ne.mp
          (PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).2).2 hS_univ
      · intro ρ₁ _ ρ₂ _ h
        apply Subtype.ext
        exact Finset.image_injective hlift_inj
          (congrArg (fun τ : AugFace _ ↦ τ.1) h)
      · intro ρ' hρ'
        rcases Finset.mem_filter.mp hρ' with ⟨hρ'_all, hnot_top⟩
        have hcard' : ρ'.1.card = i := (Finset.mem_filter.mp hρ'_all).2
        have hsub_bnd : ∀ U ∈ ρ'.1, U.1 ⊂ Finset.univ := by
          intro U hU
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun hU_univ ↦ hnot_top ?_⟩
          have : U = topSimplexVertex hn := Subtype.ext hU_univ
          rwa [← this]
        let ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex :=
          ⟨ρ'.1.attach.image fun U ↦
            ⟨U.1.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
              ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.1.2).1, hsub_bnd U.1 U.2⟩⟩, by
            rcases ρ'.2 with hemp | hmem
            · left; simp [hemp]
            · right
              have hmem' : ρ'.1 ∈
                  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n) :=
                hmem
              change ρ'.1.attach.image _ ∈
                TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
                  (simplexBoundaryComplex n)
              rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hmem' ⊢
              refine ⟨hmem'.1.attach.image _, ?_⟩
              intro S₁ hS₁ S₂ hS₂
              rcases Finset.mem_image.mp hS₁ with ⟨U₁, _, rfl⟩
              rcases Finset.mem_image.mp hS₂ with ⟨U₂, _, rfl⟩
              exact hmem'.2 U₁.1 U₁.2 U₂.1 U₂.2⟩
        have hinj_att :
            Function.Injective (fun U : {U // U ∈ ρ'.1} ↦
              (⟨U.1.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
                ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.1.2).1, hsub_bnd U.1 U.2⟩⟩ :
                TauCeti.SetLike.Face (simplexBoundaryComplex n))) := by
          intro U₁ U₂ h
          exact Subtype.ext (Subtype.ext
            (congrArg (fun x : TauCeti.SetLike.Face (simplexBoundaryComplex n) ↦ x.1) h))
        refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [ρ]
          rw [Finset.card_image_of_injective _ hinj_att, Finset.card_attach, hcard']
        · apply Subtype.ext
          ext U
          simp only [ρ, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨V, rfl⟩, hV_eq⟩
            have hVU : V.1 = U := Subtype.ext
              (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hV_eq)
            exact hVU ▸ V.2
          · intro hU
            exact ⟨⟨U.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
              ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.2).1, hsub_bnd U hU⟩⟩,
              ⟨⟨U, hU⟩, rfl⟩, Subtype.ext rfl⟩
    · rw [dite_eq_right hi]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ hρ hnot_top
      have hcard : ρ.1.card = i := (Finset.mem_filter.mp hρ).2
      have hni : n ≤ i := Nat.not_lt.mp hi
      have hpos : 0 < ρ.1.card := by omega
      have hmem : ρ.1 ∈ barycentricSimplex n :=
        ρ.2.resolve_left (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hpos))
      have hmem' :
          ρ.1 ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n) :=
        hmem
      have hchain :=
        (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hmem').2
      have hinj_card :
          Set.InjOn (fun U : TauCeti.SetLike.Face (simplexComplex n) ↦ U.1.card) ρ.1 := by
        intro U hU V hV hcard_eq
        rcases hchain U hU V hV with hUV | hVU
        · exact Subtype.ext (Finset.eq_of_subset_of_card_le hUV (le_of_eq hcard_eq.symm))
        · exact Subtype.ext (Finset.eq_of_subset_of_card_le hVU (le_of_eq hcard_eq)).symm
      have him_sub : ρ.1.image (fun U : TauCeti.SetLike.Face (simplexComplex n) ↦ U.1.card) ⊆
          Finset.Icc 1 n := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨U, _, rfl⟩
        have hne : U.1.Nonempty := (PreAbstractSimplicialComplex.mem_simplex.mp U.2).1
        have hle_n : U.1.card ≤ n := by
          have := Finset.card_le_univ U.1
          rwa [Fintype.card_fin] at this
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, hle_n⟩
      have him_eq : ρ.1.image (fun U : TauCeti.SetLike.Face (simplexComplex n) ↦ U.1.card) =
          Finset.Icc 1 n := by
        apply Finset.eq_of_subset_of_card_le him_sub
        rw [Finset.card_image_of_injOn hinj_card, Nat.card_Icc]
        omega
      have hn_mem : n ∈ ρ.1.image (fun U : TauCeti.SetLike.Face (simplexComplex n) ↦ U.1.card) := by
        rw [him_eq]
        exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      rcases Finset.mem_image.mp hn_mem with ⟨U, hU, hU_card⟩
      have hU_univ : U.1 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_fin]
        exact hU_card
      have hU_top : U = topSimplexVertex hn := Subtype.ext hU_univ
      exact hnot_top (hU_top ▸ hU)
  have hwith :
      withTop.card =
        if hi0 : 1 ≤ i then Nat.stirlingSecond n i * i.factorial else 0 := by
    by_cases hi0 : 1 ≤ i
    · rw [dite_eq_left hi0]
      have hi1_lt : i - 1 < n := by omega
      have hi1_eq : i - 1 + 1 = i := by omega
      conv_rhs => rw [← hi1_eq]
      rw [← augFaceCount_barycentricSimplexBoundary hn hi1_lt,
        ← card_augFace_eq_augFaceCount]
      refine (Finset.card_bij (t := withTop)
        (fun ρ _ ↦ ⟨insert (topSimplexVertex hn) (ρ.1.image boundaryVertexToSimplexVertex), by
          right
          change insert (topSimplexVertex hn) (ρ.1.image boundaryVertexToSimplexVertex) ∈
            TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n)
          rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
          refine ⟨Finset.insert_nonempty _ _, ?_⟩
          intro U hU V hV
          rcases Finset.mem_insert.mp hU with rfl | hU_im <;>
            rcases Finset.mem_insert.mp hV with rfl | hV_im
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inr (Finset.subset_univ _)
          · exact Or.inl (Finset.subset_univ _)
          · rcases Finset.mem_image.mp hU_im with ⟨S₁, hS₁, rfl⟩
            rcases Finset.mem_image.mp hV_im with ⟨S₂, hS₂, rfl⟩
            have hmem := ρ.2.resolve_left (by
              intro hemp
              have : ρ.1.card = 0 := Finset.card_eq_zero.mpr hemp
              have := Finset.card_pos.mpr ⟨S₁, hS₁⟩
              omega)
            have hmem' : ρ.1 ∈
                TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
                  (simplexBoundaryComplex n) := hmem
            exact (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp
              hmem').2 S₁ hS₁ S₂ hS₂⟩) ?_ ?_ ?_).symm
      · intro ρ hρ
        have hcard : ρ.1.card = i - 1 := (Finset.mem_filter.mp hρ).2
        have hnot_top : topSimplexVertex hn ∉ ρ.1.image boundaryVertexToSimplexVertex := by
          rw [Finset.mem_image]
          rintro ⟨S, _, hS_top⟩
          have hS_univ : S.1 = Finset.univ :=
            congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hS_top
          exact (Finset.ssubset_iff_subset_ne.mp
            (PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).2).2 hS_univ
        simp only [withTop, allFaces, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_insert_of_notMem hnot_top,
          Finset.card_image_of_injective _ hlift_inj, Finset.mem_insert, true_or, and_true]
        rw [hcard]
        omega
      · intro ρ₁ _ ρ₂ _ h
        have hnot₁ : topSimplexVertex hn ∉ ρ₁.1.image boundaryVertexToSimplexVertex := by
          rw [Finset.mem_image]
          rintro ⟨S, _, hS_top⟩
          exact (Finset.ssubset_iff_subset_ne.mp
            (PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).2).2
            (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hS_top)
        have hnot₂ : topSimplexVertex hn ∉ ρ₂.1.image boundaryVertexToSimplexVertex := by
          rw [Finset.mem_image]
          rintro ⟨S, _, hS_top⟩
          exact (Finset.ssubset_iff_subset_ne.mp
            (PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).2).2
            (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hS_top)
        have him_eq :
            ρ₁.1.image boundaryVertexToSimplexVertex =
              ρ₂.1.image boundaryVertexToSimplexVertex := by
          have h1 := congrArg (fun τ : AugFace _ ↦ τ.1.erase (topSimplexVertex hn)) h
          dsimp only at h1
          rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at h1
        exact Subtype.ext (Finset.image_injective hlift_inj him_eq)
      · intro ρ' hρ'
        rcases Finset.mem_filter.mp hρ' with ⟨hρ'_all, htop⟩
        have hcard' : ρ'.1.card = i := (Finset.mem_filter.mp hρ'_all).2
        let ρ₀ := ρ'.1.erase (topSimplexVertex hn)
        have hsub_bnd : ∀ U ∈ ρ₀, U.1 ⊂ Finset.univ := by
          intro U hU
          rcases Finset.mem_erase.mp hU with ⟨hne_top, _⟩
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun hU_univ ↦ hne_top (Subtype.ext hU_univ)⟩
        let ρ : AugFace (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex :=
          ⟨ρ₀.attach.image fun U ↦
            ⟨U.1.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
              ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.1.2).1, hsub_bnd U.1 U.2⟩⟩, by
            rcases ρ₀.eq_empty_or_nonempty with hemp | hne
            · left; simp [hemp]
            · right
              change ρ₀.attach.image _ ∈
                TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
                  (simplexBoundaryComplex n)
              rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
              refine ⟨hne.attach.image _, ?_⟩
              intro S₁ hS₁ S₂ hS₂
              rcases Finset.mem_image.mp hS₁ with ⟨U₁, _, rfl⟩
              rcases Finset.mem_image.mp hS₂ with ⟨U₂, _, rfl⟩
              have hmem' : ρ'.1 ∈
                  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n) :=
                ρ'.2.resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨_, htop⟩)
              exact (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp
                hmem').2 U₁.1 (Finset.mem_of_mem_erase U₁.2) U₂.1 (Finset.mem_of_mem_erase U₂.2)⟩
        have hinj_att :
            Function.Injective (fun U : {U // U ∈ ρ₀} ↦
              (⟨U.1.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
                ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.1.2).1, hsub_bnd U.1 U.2⟩⟩ :
                TauCeti.SetLike.Face (simplexBoundaryComplex n))) := by
          intro U₁ U₂ h
          exact Subtype.ext (Subtype.ext
            (congrArg (fun x : TauCeti.SetLike.Face (simplexBoundaryComplex n) ↦ x.1) h))
        refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [ρ, ρ₀]
          rw [Finset.card_image_of_injective _ hinj_att, Finset.card_attach,
            Finset.card_erase_of_mem htop, hcard']
        · apply Subtype.ext
          ext U
          simp only [ρ, ρ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro (rfl | ⟨_, ⟨V, rfl⟩, hV_eq⟩)
            · exact htop
            · have hVU : V.1 = U := Subtype.ext
                (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hV_eq)
              exact (Finset.mem_erase.mp (hVU ▸ V.2)).2
          · intro hU
            by_cases hU_top : U = topSimplexVertex hn
            · exact Or.inl hU_top
            · exact Or.inr ⟨⟨U.1, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
                ⟨(PreAbstractSimplicialComplex.mem_simplex.mp U.2).1,
                  hsub_bnd U (Finset.mem_erase.mpr ⟨hU_top, hU⟩)⟩⟩,
                ⟨⟨U, Finset.mem_erase.mpr ⟨hU_top, hU⟩⟩, rfl⟩, Subtype.ext rfl⟩
    · rw [dite_eq_right hi0]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ hρ htop
      have hcard : ρ.1.card = i := (Finset.mem_filter.mp hρ).2
      have hpos : 0 < ρ.1.card := Finset.card_pos.mpr ⟨_, htop⟩
      omega
  rw [hsplit, hwithout, hwith]
  rcases i with _ | j
  · have hn0 : n ≠ 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp [stirlingSecond_succ_one]
  · by_cases hj : j + 1 < n
    · rw [dite_eq_left hj, dite_eq_left (by omega : 1 ≤ j + 1),
        Nat.mul_comm (Nat.stirlingSecond (n + 1) (j + 1 + 1)),
        stirlingSecond_succ_succ_mul_factorial n (j + 1)]
    · have heq : j + 1 = n := by omega
      subst heq
      rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_left hn, zero_add,
        Nat.stirlingSecond_self, Nat.stirlingSecond_self, one_mul]

/-! ### 3. Worked Examples from Figures `fig:nonpure`, `fig:pure`, and `⟨5 / 2⟩ = 66` -/

/-- The nonpure `2`-dimensional simplicial complex of Figure `fig:nonpure` on `Fin 5`
(`a=0, b=1, c=2, d=3, e=4`), with triangle `{0, 1, 2}` and edges `{1, 3}`, `{2, 4}`, `{3, 4}`. -/
def nonpureExampleComplex : PreAbstractSimplicialComplex (Fin 5) :=
  PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 5)) ⊔
  PreAbstractSimplicialComplex.simplex ({1, 3} : Finset (Fin 5)) ⊔
  PreAbstractSimplicialComplex.simplex ({2, 4} : Finset (Fin 5)) ⊔
  PreAbstractSimplicialComplex.simplex ({3, 4} : Finset (Fin 5))

/-- Figure `fig:nonpure` is not pure of dimension `2`: the edge `{3, 4}` is not contained in any
`3`-vertex face. -/
theorem nonpureExample_not_isPure : ¬ nonpureExampleComplex.IsPure 2 := by
  intro hpure
  rw [PreAbstractSimplicialComplex.isPure_iff] at hpure
  have hmem : ({3, 4} : Finset (Fin 5)) ∈ nonpureExampleComplex := by
    simp [nonpureExampleComplex]
  obtain ⟨τ, hτ, hsub, hcard⟩ := hpure {3, 4} hmem
  have hτ_cases :
      τ ⊆ ({0, 1, 2} : Finset (Fin 5)) ∨ τ ⊆ ({1, 3} : Finset (Fin 5)) ∨
        τ ⊆ ({2, 4} : Finset (Fin 5)) ∨ τ ⊆ ({3, 4} : Finset (Fin 5)) := by
    simp only [nonpureExampleComplex, PreAbstractSimplicialComplex.mem_sup,
      PreAbstractSimplicialComplex.mem_simplex] at hτ
    rcases hτ with (((h | h) | h) | h)
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr (Or.inl h.2))
    · exact Or.inr (Or.inr (Or.inr h.2))
  rcases hτ_cases with h | h | h | h
  · have : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := h (hsub (by simp))
    revert this; decide
  · have : τ.card ≤ 2 := (Finset.card_le_card h).trans (by decide)
    omega
  · have : τ.card ≤ 2 := (Finset.card_le_card h).trans (by decide)
    omega
  · have : τ.card ≤ 2 := (Finset.card_le_card h).trans (by decide)
    omega

/-- The pure `2`-dimensional simplicial complex of Figure `fig:pure` on `Fin 5`
(`a=0, b=1, c=2, d=3, e=4`), with three triangles `{0, 1, 2}`, `{1, 2, 3}`, `{2, 3, 4}`. -/
def pureExampleComplex : PreAbstractSimplicialComplex (Fin 5) :=
  PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 5)) ⊔
  PreAbstractSimplicialComplex.simplex ({1, 2, 3} : Finset (Fin 5)) ⊔
  PreAbstractSimplicialComplex.simplex ({2, 3, 4} : Finset (Fin 5))

/-- Figure `fig:pure` is pure of dimension `2`. -/
theorem pureExample_isPure : pureExampleComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  simp only [pureExampleComplex, PreAbstractSimplicialComplex.mem_sup,
    PreAbstractSimplicialComplex.mem_simplex] at hσ
  rcases hσ with (⟨_, hsub⟩ | ⟨_, hsub⟩) | ⟨_, hsub⟩
  · exact ⟨{0, 1, 2}, by simp [pureExampleComplex], hsub, by decide⟩
  · exact ⟨{1, 2, 3}, by simp [pureExampleComplex], hsub, by decide⟩
  · exact ⟨{2, 3, 4}, by simp [pureExampleComplex], hsub, by decide⟩

/-- The interval partition of Figure `fig:pure` into `[∅, {0,1,2}]`, `[{3}, {1,2,3}]`, and
`[{4}, {2,3,4}]`, giving `h_0 = 1, h_1 = 2, h_2 = 0, h_3 = 0`. -/
def pureExamplePartition : ComplexPartition pureExampleComplex 3 where
  facets := {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}}
  facet_spec := by
    intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl <;> simp [pureExampleComplex]
  anchor := fun F ↦
    if F = {1, 2, 3} then {3} else if F = {2, 3, 4} then {4} else ∅
  anchor_subset := by
    intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl <;> decide
  partition_unique := by
    intro G hG
    have hG_sub : G ⊆ ({0, 1, 2} : Finset (Fin 5)) ∨ G ⊆ ({1, 2, 3} : Finset (Fin 5)) ∨
        G ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
      rcases hG with rfl | hmem
      · exact Or.inl (Finset.empty_subset _)
      · simp only [pureExampleComplex, PreAbstractSimplicialComplex.mem_sup,
          PreAbstractSimplicialComplex.mem_simplex] at hmem
        rcases hmem with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    by_cases h4 : (4 : Fin 5) ∈ G
    · refine ⟨{2, 3, 4}, ⟨by simp, ?_, ?_⟩, ?_⟩
      · simp only [ite_eq_right (by decide : ({2, 3, 4} : Finset (Fin 5)) ≠ {1, 2, 3}),
          ite_true, Finset.singleton_subset_iff]
        exact h4
      · rcases hG_sub with h | h | h
        · exfalso; have := h h4; revert this; decide
        · exfalso; have := h h4; revert this; decide
        · exact h
      · intro F ⟨hF, _, hGF⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl | rfl
        · exfalso; have := hGF h4; revert this; decide
        · exfalso; have := hGF h4; revert this; decide
        · rfl
    · by_cases h3 : (3 : Fin 5) ∈ G
      · refine ⟨{1, 2, 3}, ⟨by simp, ?_, ?_⟩, ?_⟩
        · simp only [ite_true, Finset.singleton_subset_iff]
          exact h3
        · rcases hG_sub with h | h | h
          · exfalso; have := h h3; revert this; decide
          · exact h
          · intro x hx
            have hx' := h hx
            have hxne4 : x ≠ 4 := fun h4x ↦ h4 (h4x ▸ hx)
            fin_cases x <;> simp_all
        · intro F ⟨hF, haF, hGF⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl | rfl
          · exfalso; have := hGF h3; revert this; decide
          · rfl
          · exfalso
            simp only [ite_eq_right (by decide : ({2, 3, 4} : Finset (Fin 5)) ≠ {1, 2, 3}),
              ite_true, Finset.singleton_subset_iff] at haF
            exact h4 haF
      · refine ⟨{0, 1, 2}, ⟨by simp, ?_, ?_⟩, ?_⟩
        · simp only [ite_eq_right (by decide : ({0, 1, 2} : Finset (Fin 5)) ≠ {1, 2, 3}),
            ite_eq_right (by decide : ({0, 1, 2} : Finset (Fin 5)) ≠ {2, 3, 4}),
            Finset.empty_subset]
        · rcases hG_sub with h | h | h
          · exact h
          · intro x hx
            have hx' := h hx
            have hxne3 : x ≠ 3 := fun h3x ↦ h3 (h3x ▸ hx)
            fin_cases x <;> simp_all
          · intro x hx
            have hx' := h hx
            have hxne3 : x ≠ 3 := fun h3x ↦ h3 (h3x ▸ hx)
            have hxne4 : x ≠ 4 := fun h4x ↦ h4 (h4x ▸ hx)
            fin_cases x <;> simp_all
        · intro F ⟨hF, haF, _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl | rfl
          · rfl
          · exfalso
            simp only [ite_true, Finset.singleton_subset_iff] at haF
            exact h3 haF
          · exfalso
            simp only [ite_eq_right (by decide : ({2, 3, 4} : Finset (Fin 5)) ≠ {1, 2, 3}),
              ite_true, Finset.singleton_subset_iff] at haF
            exact h4 haF

/-- Verification of the three alternating-sum identities for `⟨5 / 2⟩ = 66` (Introduction,
lines 149–160):
1. `∑_{i = 0}^2 (-1)^i \binom{6}{i} (3 - i)^5 = 243 - 192 + 15 = 66`. -/
theorem eulerianNumber_five_two_eq1 :
    ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * ((6 : ℕ).choose i : ℤ) * ((3 - i : ℕ) : ℤ) ^ 5 =
      66 := by
  decide

/-- 2. `∑_{i = 1}^3 (-1)^{3 - i} \binom{5 - i}{3 - i} \st{5}{i} i! = 6 - 90 + 150 = 66`. -/
theorem eulerianNumber_five_two_eq2 :
    ∑ i ∈ Finset.Icc 1 3,
      (-1 : ℤ) ^ (3 - i) * ((5 - i).choose (3 - i) : ℤ) *
        ((Nat.stirlingSecond 5 i * i.factorial : ℕ) : ℤ) = 66 := by
  decide

/-- 3. `∑_{i = 0}^2 (-1)^{2 - i} \binom{5 - i}{2 - i} \st{6}{i + 1} i! = 10 - 124 + 180 = 66`. -/
theorem eulerianNumber_five_two_eq3 :
    ∑ i ∈ Finset.range 3,
      (-1 : ℤ) ^ (2 - i) * ((5 - i).choose (2 - i) : ℤ) *
        ((Nat.stirlingSecond 6 (i + 1) * i.factorial : ℕ) : ℤ) = 66 := by
  decide

end BarycentricSimplex

end Papers.arxiv_2511_19076
