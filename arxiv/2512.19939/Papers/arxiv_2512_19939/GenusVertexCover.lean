/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.ChordDiagrams
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Genus and Vertex Cover Number of Intersection Graphs

Formalization of the parity of the $\mathbb{F}_2$-adjacency rank $\mathrm{rank}_2(G)$, the
relationship between the genus $\gamma(D)$ and the vertex cover number $\beta(G)$ of the
intersection graph $G$ of a linear chord diagram $D$, the complete-graph comparison on $K_k$ and
$K_3$, and genus invariance under single-chord and multi-chord segment reduction under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2512_19939.even_modTwoRank`, `Papers.arxiv_2512_19939.two_mul_genus`:
  evenness of $\mathrm{rank}_2(G)$ for any finite simple graph $G$ and exactness of the integer
  division $\gamma(D) = \mathrm{rank}_2(G)/2$, i.e., $2\gamma(D) = \mathrm{rank}_2(G)$.
- `Papers.arxiv_2512_19939.modTwoRank_eq_two_mul_vertexCoverNum_of_isAcyclic`,
  `Papers.arxiv_2512_19939.genus_eq_vertexCoverNum_of_isAcyclic`:
  for any finite acyclic simple graph $G$, $\mathrm{rank}_2(G) = 2\beta(G)$, and hence
  $\gamma(D) = \beta(G)$ whenever the intersection graph $G$ of $D$ is acyclic.
- `Papers.arxiv_2512_19939.modTwoRank_completeGraph_of_even`,
  `Papers.arxiv_2512_19939.modTwoRank_completeGraph_of_odd`,
  `Papers.arxiv_2512_19939.vertexCoverNum_completeGraph_toNat`,
  `Papers.arxiv_2512_19939.half_modTwoRank_le_vertexCoverNum_completeGraph`,
  `Papers.arxiv_2512_19939.vertexCoverNum_sub_half_modTwoRank_completeGraph_int`,
  `Papers.arxiv_2512_19939.vertexCoverNum_sub_half_modTwoRank_completeGraph`:
  for complete graphs $K_k$ with $k \ge 1$,
  $\beta(K_k) - \mathrm{rank}_2(K_k)/2 = k - \lfloor k/2 \rfloor - 1$.
- `Papers.arxiv_2512_19939.k3ChordDiagram`,
  `Papers.arxiv_2512_19939.k3IntersectionGraphIso`,
  `Papers.arxiv_2512_19939.genus_k3ChordDiagram`,
  `Papers.arxiv_2512_19939.vertexCoverNum_intersectionGraph_k3ChordDiagram`,
  `Papers.arxiv_2512_19939.not_isAcyclic_intersectionGraph_k3ChordDiagram`,
  `Papers.arxiv_2512_19939.not_forall_isAcyclic_genus_ne_vertexCoverNum`:
  the 3-crossing chord diagram $\{(0,3),(1,4),(2,5)\}$ whose cyclic intersection graph is
  isomorphic to $K_3$, satisfying $\gamma(D) = 1 < 2 = \beta(G)$, and explicit refutation of
  the Remark 2.7 slip claiming $\gamma(G) \neq \beta(G)$ for acyclic graphs.
- `Papers.arxiv_2512_19939.areCrossing_iff_of_segStep`,
  `Papers.arxiv_2512_19939.areCrossing_iff_of_segRel`,
  `Papers.arxiv_2512_19939.adjMatrix_row_eq_of_segRel`,
  `Papers.arxiv_2512_19939.deleteArc`,
  `Papers.arxiv_2512_19939.mem_arcs_deleteArc_iff`,
  `Papers.arxiv_2512_19939.intersectionGraph_deleteArc_iso`,
  `Papers.arxiv_2512_19939.genus_deleteArc_eq_of_segRel`,
  `Papers.arxiv_2512_19939.genus_deleteChords_eq_of_forall_segment_inter_nonempty`,
  `Papers.arxiv_2512_19939.genus_deleteChords_erase_of_isUnobstructedNesting`:
  chords in the same segment have identical crossing neighborhoods and identical rows in the
  $\mathbb{F}_2$-adjacency matrix, so deleting redundant chords while retaining at least one chord
  in every segment—in particular, deleting `C.erase c₁` from any nonempty unobstructed
  nesting `C`—preserves $\gamma(D)$.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Section 2.1):
  - `\label{def:genus}`: `even_modTwoRank`, `two_mul_genus`.
  - `\label{thm:genusvertexcover}`: `modTwoRank_eq_two_mul_vertexCoverNum_of_isAcyclic`,
    `genus_eq_vertexCoverNum_of_isAcyclic`.
  - Remark 2.7: `modTwoRank_completeGraph_of_even`, `modTwoRank_completeGraph_of_odd`,
    `vertexCoverNum_completeGraph_toNat`, `half_modTwoRank_le_vertexCoverNum_completeGraph`,
    `vertexCoverNum_sub_half_modTwoRank_completeGraph_int`,
    `vertexCoverNum_sub_half_modTwoRank_completeGraph`, `k3ChordDiagram`,
    `k3IntersectionGraphIso`, `genus_k3ChordDiagram`,
    `vertexCoverNum_intersectionGraph_k3ChordDiagram`,
    `not_isAcyclic_intersectionGraph_k3ChordDiagram`,
    `not_forall_isAcyclic_genus_ne_vertexCoverNum`.
  - Section 2.1 unobstructed-nesting remark: `areCrossing_iff_of_segStep`,
    `areCrossing_iff_of_segRel`, `adjMatrix_row_eq_of_segRel`, `deleteArc`,
    `mem_arcs_deleteArc_iff`, `intersectionGraph_deleteArc_iso`, `genus_deleteArc_eq_of_segRel`,
    `genus_deleteChords_eq_of_forall_segment_inter_nonempty`,
    `genus_deleteChords_erase_of_isUnobstructedNesting`.

## Formalization notes

- In `arXiv:2512.19939v1` (Section 2.1, Remark 2.7), the opening sentence reads *"In general, for
  acyclic graphs $\gamma(G)\neq \beta(G)$"* immediately after `\label{thm:genusvertexcover}` proves
  $\gamma(D) = \beta(G)$ for acyclic intersection graphs; *"acyclic"* is a prose slip for
  non-acyclic (cyclic) graphs, as witnessed by complete graphs $K_k$ ($k \ge 3$) and the cyclic
  $K_3$ chord diagram (`not_isAcyclic_intersectionGraph_k3ChordDiagram`, `genus_k3ChordDiagram`,
  `vertexCoverNum_intersectionGraph_k3ChordDiagram`). In the second sentence of Remark 2.7, the
  formula $\beta(K_n) - \gamma(K_n) = k - \lfloor k/2 \rfloor - 1$ mixes subscripts $n$ and $k$;
  indexing uniformly by $k \ge 1$ yields
  $\beta(K_k) - \mathrm{rank}_2(K_k)/2 = k - \lfloor k/2 \rfloor - 1$
  (`vertexCoverNum_sub_half_modTwoRank_completeGraph_int` and
  `vertexCoverNum_sub_half_modTwoRank_completeGraph`, where $1 \le k$ excludes $k = 0$ at which the
  integer difference is $0 \neq -1$).
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset Matrix SimpleGraph TauCeti

/-! ### Linear algebra helpers and evenness of $\mathbb{F}_2$-adjacency rank -/

section MatrixHelpers

/-- Deleting a vertex `ℓ` whose row in a symmetric matrix `A` duplicates the row of a retained
vertex `u` preserves matrix rank. -/
private theorem rank_submatrix_eq_of_duplicate_row {V K : Type*} [Fintype V] [CommSemiring K]
    [StrongRankCondition K] (A : Matrix V V K) (hSymm : A.IsSymm) (p : V → Prop)
    [Fintype {x : V // p x}] (ℓ u : V) (hu : p u) (hp_excl : ∀ x, ¬ p x → x = ℓ)
    (hrow : A.row ℓ = A.row u) :
    (A.submatrix (Subtype.val : {x : V // p x} → V)
      (Subtype.val : {x : V // p x} → V)).rank = A.rank := by
  classical
  let f : V → {x : V // p x} := fun x ↦ if hx : p x then ⟨x, hx⟩ else ⟨u, hu⟩
  have hcol : ∀ x : V, A x ℓ = A x u := fun x ↦ by
    rw [← hSymm.apply x ℓ, ← hSymm.apply x u]
    exact congrFun hrow x
  have hrow' : ∀ y : V, A ℓ y = A u y := fun y ↦ congrFun hrow y
  have hf_entry : ∀ x y : V, A (f x).1 (f y).1 = A x y := by
    intro x y
    by_cases hx : p x <;> by_cases hy : p y <;> simp only [f, hx, hy, ↓reduceDIte]
    · rw [hp_excl y hy, ← hcol x]
    · rw [hp_excl x hx, ← hrow' y]
    · rw [hp_excl x hx, hp_excl y hy, hrow' ℓ, hcol u]
  let inc : {x : V // p x} → V := Subtype.val
  have hsub : A = (A.submatrix inc inc).submatrix f f := by
    ext x y
    exact (hf_entry x y).symm
  refine le_antisymm (Matrix.rank_submatrix_le A inc inc) ?_
  calc A.rank = ((A.submatrix inc inc).submatrix f f).rank := congrArg Matrix.rank hsub
    _ ≤ (A.submatrix inc inc).rank := Matrix.rank_submatrix_le _ f f

/-- Block elimination around the `2 × 2` swap block `J` over `ZMod 2`: the rank of
`fromBlocks A' B Bᵀ J` equals `(A' - B * J * Bᵀ).rank + 2`. -/
private theorem rank_fromBlocks_swap_two {V' : Type*} [Fintype V']
    (A' : Matrix V' V' (ZMod 2)) (B : Matrix V' (Fin 2) (ZMod 2)) :
    (Matrix.fromBlocks A' B Bᵀ
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1)).rank =
      (A' - B * (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1) * Bᵀ).rank + 2 := by
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hJJ : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hBJ : B * J * J = B := by
    rw [Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hJB : J * J * Bᵀ = Bᵀ := by
    rw [hJJ, Matrix.one_mul]
  have hJ_unit : IsUnit J := ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
  have hJ_rank : J.rank = 2 := by
    simpa using Matrix.rank_of_isUnit J hJ_unit
  calc (Matrix.fromBlocks A' B Bᵀ J).rank
      = (A' - B * J * Bᵀ).rank + J.rank := Matrix.rank_fromBlocks_of_mul_eq₂₂ A' hBJ hJB
    _ = (A' - B * J * Bᵀ).rank + 2 := by rw [hJ_rank]

/-- Gaussian elimination over `ZMod 2` for a bordered block matrix whose border attaches solely to
the first vertex of the `2 × 2` swap block: rank increases by `2`. -/
private theorem rank_fromBlocks_border_two {V' : Type*} [Fintype V']
    (A' : Matrix V' V' (ZMod 2)) (c : V' → ZMod 2) :
    (Matrix.fromBlocks A' (Matrix.of fun x (i : Fin 2) ↦ if i = 0 then c x else 0)
      (Matrix.of fun x (i : Fin 2) ↦ if i = 0 then c x else 0)ᵀ
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1)).rank = A'.rank + 2 := by
  let B : Matrix V' (Fin 2) (ZMod 2) := Matrix.of fun x i ↦ if i = 0 then c x else 0
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hBJB : B * J * Bᵀ = 0 := by
    ext x y
    simp only [Matrix.mul_apply, B, J, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_two]
    ring_nf
    simp
  rw [rank_fromBlocks_swap_two A' B]
  change (A' - B * J * Bᵀ).rank + 2 = A'.rank + 2
  rw [hBJB, sub_zero]

/-- Every finite symmetric matrix over `ZMod 2` with zero diagonal has even rank. -/
private theorem even_rank_of_isSymm_diag_zero_zmod2 {V : Type*} [Fintype V]
    (A : Matrix V V (ZMod 2)) (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    Even A.rank := by
  have zmod2_eq_one : ∀ {z : ZMod 2}, z ≠ 0 → z = 1 := by
    intro z hz
    fin_cases z
    · exact (hz rfl).elim
    · rfl
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    classical
    by_cases hA0 : A = 0
    · subst hA0
      simp
    · have hex : ∃ u v : V, A u v ≠ 0 := by
        by_contra! hall
        exact hA0 (Matrix.ext fun u v ↦ hall u v)
      obtain ⟨u, v, huv_ne⟩ := hex
      have hne : u ≠ v := by
        rintro rfl
        exact huv_ne (hDiag u)
      have huv1 : A u v = 1 := zmod2_eq_one huv_ne
      have hvu1 : A v u = 1 := (hSymm.apply u v).trans huv1
      let V'' := {x : V // x ≠ u ∧ x ≠ v}
      let e : V'' ⊕ Fin 2 ≃ V :=
        { toFun := fun s ↦ match s with
            | Sum.inl x => x.1
            | Sum.inr 0 => u
            | Sum.inr 1 => v
          invFun := fun x ↦
            if hu : x = u then Sum.inr 0
            else if hv : x = v then Sum.inr 1
            else Sum.inl ⟨x, hu, hv⟩
          left_inv := fun s ↦ by
            rcases s with ⟨x, hxu, hxv⟩ | i
            · simp [hxu, hxv]
            · fin_cases i
              · simp
              · simp [hne.symm]
          right_inv := fun x ↦ by
            dsimp only
            split_ifs with hu hv
            · exact hu.symm
            · exact hv.symm
            · rfl }
      let A'' : Matrix V'' V'' (ZMod 2) := A.submatrix Subtype.val Subtype.val
      let B : Matrix V'' (Fin 2) (ZMod 2) :=
        Matrix.of fun x i ↦ if i = 0 then A x.1 u else A x.1 v
      let J : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
      have hblock : A.submatrix e e = Matrix.fromBlocks A'' B Bᵀ J := by
        ext s t
        rcases s with x | i <;> rcases t with y | j
        · rfl
        · fin_cases j <;> simp [e, B]
        · fin_cases i
          · simp [e, B, hSymm.apply y.1 u]
          · simp [e, B, hSymm.apply y.1 v]
        · fin_cases i <;> fin_cases j
          · simp [e, J, hDiag u]
          · simp [e, J, huv1]
          · simp [e, J, hvu1]
          · simp [e, J, hDiag v]
      let S : Matrix V'' V'' (ZMod 2) := A'' - B * J * Bᵀ
      have hJ_symm : Jᵀ = J := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      have hS_symm : S.IsSymm := by
        change (A'' - B * J * Bᵀ)ᵀ = A'' - B * J * Bᵀ
        rw [Matrix.transpose_sub, hSymm.submatrix Subtype.val, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hJ_symm, Matrix.mul_assoc]
      have hS_diag : ∀ x : V'', S x x = 0 := by
        intro x
        simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          A'', J, Matrix.of_apply, Matrix.submatrix_apply, hDiag x.1]
        generalize B x 0 = b0
        generalize B x 1 = b1
        fin_cases b0 <;> fin_cases b1 <;> decide
      have hlt : Fintype.card V'' < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p := fun x ↦ x ≠ u ∧ x ≠ v) (x := u) (by simp)
      obtain ⟨k, hk⟩ := ih _ hlt S hS_symm hS_diag rfl
      have hrank : A.rank = S.rank + 2 := by
        rw [← Matrix.rank_submatrix A e e, hblock]
        exact rank_fromBlocks_swap_two A'' B
      exact ⟨k + 1, by omega⟩

/-- Data-isomorphic simple graphs have equal `ZMod 2`-adjacency rank. -/
private theorem modTwoRank_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) :
    modTwoRank G₁ = modTwoRank G₂ := by
  classical
  have hadj : G₁.adjMatrix (ZMod 2) =
      (G₂.adjMatrix (ZMod 2)).submatrix f.toEquiv f.toEquiv := by
    ext x y
    simp only [Matrix.submatrix_apply, RelIso.coe_fn_toEquiv, SimpleGraph.adjMatrix_apply]
    by_cases h : G₁.Adj x y
    · have h' : G₂.Adj (f x) (f y) := f.map_rel_iff.mpr h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ G₂.Adj (f x) (f y) := fun hc ↦ h (f.map_rel_iff.mp hc)
      simp only [h, h', ↓reduceIte]
  rw [modTwoRank_def, modTwoRank_def, hadj, Matrix.rank_submatrix]

/-- The $\mathbb{F}_2$-rank `modTwoRank G` of the adjacency matrix of any finite simple graph `G`
is even. -/
theorem even_modTwoRank {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Even (modTwoRank G) := by
  classical
  rw [modTwoRank_def]
  exact even_rank_of_isSymm_diag_zero_zmod2 (G.adjMatrix (ZMod 2))
    G.isSymm_adjMatrix (fun i ↦ by simp [SimpleGraph.adjMatrix_apply])

/-- Twice the genus $\gamma(D)$ of a linear chord diagram `D` equals the $\mathbb{F}_2$-rank of the
adjacency matrix of its intersection graph: $2\gamma(D) = \mathrm{rank}_2(G)$. -/
theorem two_mul_genus {n b : ℕ} (D : TauCeti.PartialMatching n b) :
    2 * genus D = modTwoRank (intersectionGraph D) := by
  rw [genus_def]
  obtain ⟨k, hk⟩ := even_modTwoRank (intersectionGraph D)
  omega

end MatrixHelpers

/-! ### Genus and vertex cover number for acyclic intersection graphs -/

section AcyclicVertexCover

/-- Every non-empty finite acyclic graph contains a leaf vertex `ℓ` with a unique neighbor `v`. -/
private theorem exists_leaf_of_isAcyclic_ne_bot {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ ℓ v : V, G.Adj v ℓ ∧ ∀ w : V, G.Adj ℓ w ↔ w = v := by
  classical
  have hex : ∃ x y : V, G.Adj x y := by
    by_contra! hbot
    exact hne (eq_bot_iff_forall_not_adj.mpr hbot)
  obtain ⟨x₀, y₀, hadj₀⟩ := hex
  have hneV : Nonempty V := ⟨x₀⟩
  obtain ⟨u₀, ℓ, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hpos : 0 < p.length := by
    have h1 := hmax x₀ y₀ (Walk.cons hadj₀ .nil)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj₀.ne]))
    have h1' : 1 ≤ p.length := by simpa using h1
    omega
  have hnil : ¬ p.Nil := by
    rw [← Walk.length_eq_zero_iff]
    omega
  refine ⟨ℓ, p.penultimate, p.adj_penultimate hnil, fun w ↦ ?_⟩
  refine ⟨fun hadj ↦ ?_, fun hw ↦ hw ▸ (p.adj_penultimate hnil).symm⟩
  have hsupp : w ∈ p.support := by
    by_contra hw_not
    have hconcat := hmax u₀ w (p.concat hadj) (hp.concat hw_not hadj)
    rw [Walk.length_concat] at hconcat
    omega
  exact hG.eq_penultimate_of_adj_end hp hadj hsupp

/-- Case 1 (rank): if `v` has two distinct leaf neighbors `ℓ` and `ℓ₂`, deleting `ℓ` preserves
`modTwoRank`. -/
private theorem modTwoRank_induce_compl_leaf_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v ℓ ℓ₂ : V} (hne : ℓ₂ ≠ ℓ) (hℓ : ∀ w, G.Adj ℓ w ↔ w = v)
    (hℓ₂ : ∀ w, G.Adj ℓ₂ w ↔ w = v) [Fintype {x : V | x ≠ ℓ}] :
    modTwoRank (G.induce {x : V | x ≠ ℓ}) = modTwoRank G := by
  classical
  have hrow : (G.adjMatrix (ZMod 2)).row ℓ = (G.adjMatrix (ZMod 2)).row ℓ₂ := by
    ext x
    simp [SimpleGraph.adjMatrix_apply, hℓ x, hℓ₂ x]
  have hsub : (G.induce {x : V | x ≠ ℓ}).adjMatrix (ZMod 2) =
      (G.adjMatrix (ZMod 2)).submatrix (Subtype.val : {x : V // x ≠ ℓ} → V) Subtype.val := by
    ext a b
    simp [SimpleGraph.adjMatrix_apply]
  rw [modTwoRank_def, modTwoRank_def, hsub]
  exact rank_submatrix_eq_of_duplicate_row (G.adjMatrix (ZMod 2))
    G.isSymm_adjMatrix (fun x ↦ x ≠ ℓ) ℓ ℓ₂ hne
    (fun x hx ↦ Classical.not_not.mp hx) hrow

/-- Case 1 (vertex cover): if `v` has two distinct leaf neighbors `ℓ` and `ℓ₂`, deleting `ℓ`
preserves `vertexCoverNum`. -/
private theorem vertexCoverNum_induce_compl_leaf_eq {V : Type*} (G : SimpleGraph V)
    {v ℓ ℓ₂ : V} (hne : ℓ₂ ≠ ℓ) (hvℓ : G.Adj v ℓ) (hvℓ₂ : G.Adj v ℓ₂)
    (hℓ : ∀ w, G.Adj ℓ w ↔ w = v) (hℓ₂ : ∀ w, G.Adj ℓ₂ w ↔ w = v) :
    (G.induce {x : V | x ≠ ℓ}).vertexCoverNum = G.vertexCoverNum := by
  let G' := G.induce {x : V | x ≠ ℓ}
  refine le_antisymm
    (SimpleGraph.Embedding.induce {x : V | x ≠ ℓ}).isContained.vertexCoverNum_le_vertexCoverNum ?_
  obtain ⟨s', hs'_card, hs'_cov⟩ := G'.vertexCoverNum_exists
  let s : Set V := Subtype.val '' s'
  have hs_encard : s.encard = G'.vertexCoverNum := by
    rw [Subtype.val_injective.encard_image, hs'_card]
  have hv_ne_ℓ : v ≠ ℓ := hvℓ.ne
  by_cases hvs : v ∈ s
  · have hcov : G.IsVertexCover s := by
      intro a b hab
      by_cases ha : a = ℓ
      · subst ha; exact Or.inr (((hℓ b).mp hab) ▸ hvs)
      · by_cases hb : b = ℓ
        · subst hb; exact Or.inl (((hℓ a).mp hab.symm) ▸ hvs)
        · rcases hs'_cov (show G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) with ha' | hb'
          · exact Or.inl ⟨⟨a, ha⟩, ha', rfl⟩
          · exact Or.inr ⟨⟨b, hb⟩, hb', rfl⟩
    exact hs_encard ▸ hcov.vertexCoverNum_le
  · have hℓ₂_mem : ℓ₂ ∈ s := by
      rcases hs'_cov (show G'.Adj ⟨v, hv_ne_ℓ⟩ ⟨ℓ₂, hne⟩ from hvℓ₂) with hv' | hℓ₂'
      · exact absurd ⟨⟨v, hv_ne_ℓ⟩, hv', rfl⟩ hvs
      · exact ⟨⟨ℓ₂, hne⟩, hℓ₂', rfl⟩
    let s'' : Set V := insert v (s \ {ℓ₂})
    have hcov : G.IsVertexCover s'' := by
      intro a b hab
      by_cases ha : a = ℓ
      · subst ha; exact Or.inr (((hℓ b).mp hab) ▸ Set.mem_insert v _)
      · by_cases hb : b = ℓ
        · subst hb; exact Or.inl (((hℓ a).mp hab.symm) ▸ Set.mem_insert v _)
        · rcases hs'_cov (show G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) with ha' | hb'
          · have has : a ∈ s := ⟨⟨a, ha⟩, ha', rfl⟩
            by_cases ha2 : a = ℓ₂
            · subst ha2; exact Or.inr (((hℓ₂ b).mp hab) ▸ Set.mem_insert v _)
            · exact Or.inl (Set.mem_insert_of_mem _ ⟨has, ha2⟩)
          · have hbs : b ∈ s := ⟨⟨b, hb⟩, hb', rfl⟩
            by_cases hb2 : b = ℓ₂
            · subst hb2; exact Or.inl (((hℓ₂ a).mp hab.symm) ▸ Set.mem_insert v _)
            · exact Or.inr (Set.mem_insert_of_mem _ ⟨hbs, hb2⟩)
    have hcard_le : s''.encard ≤ s.encard := by
      have h1 : s''.encard ≤ (s \ {ℓ₂}).encard + 1 := Set.encard_insert_le (s \ {ℓ₂}) v
      have h2 : (s \ {ℓ₂}).encard + 1 = s.encard :=
        Set.encard_sdiff_singleton_add_one hℓ₂_mem
      exact h1.trans_eq h2
    exact (hcov.vertexCoverNum_le.trans hcard_le).trans_eq hs_encard

/-- Case 2 (rank): deleting a leaf `ℓ` together with its unique neighbor `v` decreases
`modTwoRank` by `2`. -/
private theorem modTwoRank_eq_induce_compl_pair_add_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v ℓ : V} (hvℓ : G.Adj v ℓ) (hℓ : ∀ w, G.Adj ℓ w ↔ w = v)
    [Fintype {x : V | x ≠ v ∧ x ≠ ℓ}] :
    modTwoRank G = modTwoRank (G.induce {x : V | x ≠ v ∧ x ≠ ℓ}) + 2 := by
  classical
  let V'' := {x : V | x ≠ v ∧ x ≠ ℓ}
  let G'' := G.induce {x : V | x ≠ v ∧ x ≠ ℓ}
  let e : V'' ⊕ Fin 2 ≃ V :=
    { toFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr 0 => v
        | Sum.inr 1 => ℓ
      invFun := fun x ↦
        if hv : x = v then Sum.inr 0
        else if hℓx : x = ℓ then Sum.inr 1
        else Sum.inl ⟨x, ⟨hv, hℓx⟩⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, hxv, hxℓ⟩ | i
        · simp [hxv, hxℓ]
        · fin_cases i
          · simp
          · simp [hvℓ.ne']
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with hv hℓx
        · exact hv.symm
        · exact hℓx.symm
        · rfl }
  let A'' : Matrix V'' V'' (ZMod 2) := G''.adjMatrix (ZMod 2)
  let c : V'' → ZMod 2 := fun x ↦ if G.Adj x.1 v then 1 else 0
  let B : Matrix V'' (Fin 2) (ZMod 2) := Matrix.of fun x i ↦ if i = 0 then c x else 0
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hblock : (G.adjMatrix (ZMod 2)).submatrix e e = Matrix.fromBlocks A'' B Bᵀ J := by
    ext s t
    rcases s with x | i <;> rcases t with y | j
    · simp [e, A'', G'', SimpleGraph.adjMatrix_apply]
    · fin_cases j
      · simp [e, B, c, SimpleGraph.adjMatrix_apply]
      · have hno : ¬ G.Adj x.1 ℓ := fun h ↦ x.2.1 ((hℓ x.1).mp h.symm)
        simp [e, B, hno, SimpleGraph.adjMatrix_apply]
    · fin_cases i
      · simp [e, B, c, SimpleGraph.adjMatrix_apply, adj_comm]
      · have hno : ¬ G.Adj ℓ y.1 := fun h ↦ y.2.1 ((hℓ y.1).mp h)
        simp [e, B, hno, SimpleGraph.adjMatrix_apply]
    · fin_cases i <;> fin_cases j
      · simp [e, J, SimpleGraph.adjMatrix_apply]
      · simp [e, J, hvℓ, SimpleGraph.adjMatrix_apply]
      · simp [e, J, hvℓ.symm, SimpleGraph.adjMatrix_apply]
      · simp [e, J, SimpleGraph.adjMatrix_apply]
  rw [modTwoRank_def, modTwoRank_def, ← Matrix.rank_submatrix (G.adjMatrix (ZMod 2)) e e, hblock]
  exact rank_fromBlocks_border_two A'' c

/-- Case 2 (vertex cover): deleting a leaf `ℓ` together with its unique neighbor `v` decreases
`vertexCoverNum` by `1`. -/
private theorem vertexCoverNum_eq_induce_compl_pair_add_one {V : Type*}
    (G : SimpleGraph V) {v ℓ : V} (hvℓ : G.Adj v ℓ) (hℓ : ∀ w, G.Adj ℓ w ↔ w = v) :
    G.vertexCoverNum = (G.induce {x : V | x ≠ v ∧ x ≠ ℓ}).vertexCoverNum + 1 := by
  let G'' := G.induce {x : V | x ≠ v ∧ x ≠ ℓ}
  refine le_antisymm ?_ ?_
  · obtain ⟨s'', hs''_card, hs''_cov⟩ := G''.vertexCoverNum_exists
    let s : Set V := insert v (Subtype.val '' s'')
    have hv_not_mem : v ∉ (Subtype.val '' s'' : Set V) := by
      rintro ⟨x, _, hxv⟩
      exact x.2.1 hxv
    have hs_encard : s.encard = G''.vertexCoverNum + 1 := by
      rw [Set.encard_insert_of_notMem hv_not_mem, Subtype.val_injective.encard_image, hs''_card]
    have hcov : G.IsVertexCover s := by
      intro a b hab
      by_cases hav : a = v
      · exact Or.inl (hav ▸ Set.mem_insert v _)
      · by_cases hbv : b = v
        · exact Or.inr (hbv ▸ Set.mem_insert v _)
        · have haℓ : a ≠ ℓ := fun ha ↦ hbv ((hℓ b).mp (ha ▸ hab))
          have hbℓ : b ≠ ℓ := fun hb ↦ hav ((hℓ a).mp (hb ▸ hab.symm))
          rcases hs''_cov (show G''.Adj ⟨a, ⟨hav, haℓ⟩⟩ ⟨b, ⟨hbv, hbℓ⟩⟩ from hab) with ha' | hb'
          · exact Or.inl (Set.mem_insert_of_mem _ ⟨⟨a, ⟨hav, haℓ⟩⟩, ha', rfl⟩)
          · exact Or.inr (Set.mem_insert_of_mem _ ⟨⟨b, ⟨hbv, hbℓ⟩⟩, hb', rfl⟩)
    exact hs_encard ▸ hcov.vertexCoverNum_le
  · obtain ⟨s, hs_card, hs_cov⟩ := G.vertexCoverNum_exists
    let s'' : Set {x : V | x ≠ v ∧ x ≠ ℓ} := Subtype.val ⁻¹' s
    have hcov'' : G''.IsVertexCover s'' := fun a b hab ↦ hs_cov hab
    have himg_eq : (Subtype.val '' s'' : Set V) = s \ {v, ℓ} := by
      ext x
      simp only [s'', Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_ofPred_eq,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
    have hs''_encard : s''.encard = (s \ {v, ℓ}).encard := by
      rw [← Subtype.val_injective.encard_image s'', himg_eq]
    have h_step : (s \ {v, ℓ}).encard + 1 ≤ s.encard := by
      rcases hs_cov hvℓ with hv_mem | hℓ_mem
      · by_cases hℓ_mem : ℓ ∈ s
        · have hsub : insert v (insert ℓ (s \ {v, ℓ})) ⊆ s := by
            intro x hx
            rcases hx with rfl | rfl | hx
            · exact hv_mem
            · exact hℓ_mem
            · exact hx.1
          have hv_n : v ∉ insert ℓ (s \ {v, ℓ}) := by simp [hvℓ.ne]
          have hℓ_n : ℓ ∉ s \ {v, ℓ} := by simp
          calc (s \ {v, ℓ}).encard + 1
              ≤ (s \ {v, ℓ}).encard + 1 + 1 := le_self_add
            _ = (insert v (insert ℓ (s \ {v, ℓ}))).encard := by
                rw [Set.encard_insert_of_notMem hv_n, Set.encard_insert_of_notMem hℓ_n]
            _ ≤ s.encard := Set.encard_le_encard hsub
        · have hdiff : s \ {v, ℓ} = s \ {v} := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            grind
          rw [hdiff, Set.encard_sdiff_singleton_add_one hv_mem]
      · by_cases hv_mem : v ∈ s
        · have hsub : insert v (insert ℓ (s \ {v, ℓ})) ⊆ s := by
            intro x hx
            rcases hx with rfl | rfl | hx
            · exact hv_mem
            · exact hℓ_mem
            · exact hx.1
          have hv_n : v ∉ insert ℓ (s \ {v, ℓ}) := by simp [hvℓ.ne]
          have hℓ_n : ℓ ∉ s \ {v, ℓ} := by simp
          calc (s \ {v, ℓ}).encard + 1
              ≤ (s \ {v, ℓ}).encard + 1 + 1 := le_self_add
            _ = (insert v (insert ℓ (s \ {v, ℓ}))).encard := by
                rw [Set.encard_insert_of_notMem hv_n, Set.encard_insert_of_notMem hℓ_n]
            _ ≤ s.encard := Set.encard_le_encard hsub
        · have hdiff : s \ {v, ℓ} = s \ {ℓ} := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            grind
          rw [hdiff, Set.encard_sdiff_singleton_add_one hℓ_mem]
    calc G''.vertexCoverNum + 1
        ≤ s''.encard + 1 := add_le_add_left hcov''.vertexCoverNum_le 1
      _ = (s \ {v, ℓ}).encard + 1 := by rw [hs''_encard]
      _ ≤ s.encard := h_step
      _ = G.vertexCoverNum := hs_card

/-- For any finite acyclic simple graph `G`, the $\mathbb{F}_2$-rank of its adjacency matrix equals
twice its vertex cover number: $\mathrm{rank}_2(G) = 2\beta(G)$. -/
theorem modTwoRank_eq_two_mul_vertexCoverNum_of_isAcyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    modTwoRank G = 2 * G.vertexCoverNum.toNat := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    classical
    by_cases hbot : G = ⊥
    · subst hbot
      rw [modTwoRank_def]
      simp
    · obtain ⟨ℓ, v, hvℓ, hℓ⟩ := exists_leaf_of_isAcyclic_ne_bot G hG hbot
      by_cases hleaf2 : ∃ ℓ₂ : V, ℓ₂ ≠ ℓ ∧ G.Adj v ℓ₂ ∧ ∀ w : V, G.Adj ℓ₂ w ↔ w = v
      · obtain ⟨ℓ₂, hne, hvℓ₂, hℓ₂⟩ := hleaf2
        let G' := G.induce {x : V | x ≠ ℓ}
        have hlt : Fintype.card {x : V | x ≠ ℓ} < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (p := fun x ↦ x ≠ ℓ) (x := ℓ) (by simp)
        have h_ih := ih _ hlt G' (hG.induce _) rfl
        rw [← modTwoRank_induce_compl_leaf_eq G hne hℓ hℓ₂,
          ← vertexCoverNum_induce_compl_leaf_eq G hne hvℓ hvℓ₂ hℓ hℓ₂]
        exact h_ih
      · let G'' := G.induce {x : V | x ≠ v ∧ x ≠ ℓ}
        have hlt : Fintype.card {x : V | x ≠ v ∧ x ≠ ℓ} < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (p := fun x ↦ x ≠ v ∧ x ≠ ℓ) (x := v) (by simp)
        have h_ih := ih _ hlt G'' (hG.induce _) rfl
        have hvc := vertexCoverNum_eq_induce_compl_pair_add_one G hvℓ hℓ
        have hvc_toNat : G.vertexCoverNum.toNat = G''.vertexCoverNum.toNat + 1 := by
          rw [hvc, ENat.toNat_add G''.vertexCoverNum_ne_top_of_finite (by simp), ENat.toNat_one]
        rw [modTwoRank_eq_induce_compl_pair_add_two G hvℓ hℓ, h_ih, hvc_toNat]
        omega

/-- If the intersection graph `G` of a linear chord diagram `D` is acyclic, then
$\gamma(D) = \beta(G)$. -/
theorem genus_eq_vertexCoverNum_of_isAcyclic {n b : ℕ} (D : TauCeti.PartialMatching n b)
    (hG : (intersectionGraph D).IsAcyclic) :
    genus D = (intersectionGraph D).vertexCoverNum.toNat := by
  rw [genus_def, modTwoRank_eq_two_mul_vertexCoverNum_of_isAcyclic _ hG,
    Nat.mul_div_cancel_left _ Nat.zero_lt_two]

end AcyclicVertexCover

/-! ### Complete graphs $K_k$ and the $K_3$ chord diagram -/

section CompleteGraphComparison

/-- For even `k`, the $\mathbb{F}_2$-adjacency matrix `A` of the complete graph `K_k` satisfies
`A * A = 1`, hence has full rank `k`. -/
theorem modTwoRank_completeGraph_of_even {k : ℕ} (hk : Even k) :
    modTwoRank (completeGraph (Fin k)) = k := by
  classical
  let A : Matrix (Fin k) (Fin k) (ZMod 2) := (completeGraph (Fin k)).adjMatrix (ZMod 2)
  have hAA : A * A = 1 := by
    ext i j
    simp only [A, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, top_adj, ne_eq, Matrix.one_apply]
    have hsum : (∑ x : Fin k, (if i = x then (0 : ZMod 2) else 1) *
        if x = j then (0 : ZMod 2) else 1) =
        (((Finset.univ.filter fun x : Fin k ↦ x ≠ i ∧ x ≠ j).card : ℕ) : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_ne x i with rfl | hxi
      · simp
      · rcases eq_or_ne x j with rfl | hxj
        · simp [hxi, hxi.symm]
        · simp [hxi, hxi.symm, hxj]
    have hlhs : (∑ x : Fin k, (if ¬i = x then (1 : ZMod 2) else 0) *
        if ¬x = j then (1 : ZMod 2) else 0) =
        ∑ x : Fin k, (if i = x then (0 : ZMod 2) else 1) *
        if x = j then (0 : ZMod 2) else 1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxi : i = x <;> by_cases hxj : x = j <;> simp [hxi, hxj]
    rw [hlhs, hsum]
    by_cases hij : i = j
    · subst hij
      have hcard : (Finset.univ.filter fun x : Fin k ↦ x ≠ i ∧ x ≠ i).card = k - 1 := by
        have heq : (Finset.univ.filter fun x : Fin k ↦ x ≠ i ∧ x ≠ i) =
            Finset.univ.erase i := by
          ext x; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [↓reduceIte, hcard]
      obtain ⟨m, rfl⟩ := hk
      rcases m with _ | m
      · exact Fin.elim0 i
      · have hodd : Odd (m + 1 + (m + 1) - 1) := ⟨m, by omega⟩
        exact hodd.natCast_zmod_two
    · have hcard : (Finset.univ.filter fun x : Fin k ↦ x ≠ i ∧ x ≠ j).card = k - 2 := by
        have heq : (Finset.univ.filter fun x : Fin k ↦ x ≠ i ∧ x ≠ j) =
            (Finset.univ.erase i).erase j := by
          ext x; simp [and_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      simp only [hij, ↓reduceIte, hcard]
      obtain ⟨m, rfl⟩ := hk
      have hev : Even (m + m - 2) := ⟨m - 1, by omega⟩
      exact hev.natCast_zmod_two
  have hunit : IsUnit A := ⟨⟨A, A, hAA, hAA⟩, rfl⟩
  rw [modTwoRank_def]
  simpa [A] using Matrix.rank_of_isUnit A hunit

/-- For odd `k`, the $\mathbb{F}_2$-adjacency matrix of the complete graph `K_k` has rank
`k - 1`. -/
theorem modTwoRank_completeGraph_of_odd {k : ℕ} (hk : Odd k) :
    modTwoRank (completeGraph (Fin k)) = k - 1 := by
  classical
  obtain ⟨m, rfl⟩ := hk
  have hle_top : modTwoRank (completeGraph (Fin (2 * m + 1))) ≤ 2 * m + 1 := by
    rw [modTwoRank_def]
    exact Matrix.rank_le_width _
  obtain ⟨r, hr⟩ := even_modTwoRank (completeGraph (Fin (2 * m + 1)))
  have hle : modTwoRank (completeGraph (Fin (2 * m + 1))) ≤ 2 * m := by omega
  have hge : 2 * m ≤ modTwoRank (completeGraph (Fin (2 * m + 1))) := by
    rw [modTwoRank_def]
    set A := (completeGraph (Fin (2 * m + 1))).adjMatrix (ZMod 2)
    have hsub : A.submatrix Fin.castSucc Fin.castSucc =
        (completeGraph (Fin (2 * m))).adjMatrix (ZMod 2) := by
      ext i j
      simp [A, SimpleGraph.adjMatrix_apply]
    have heven_rank : ((completeGraph (Fin (2 * m))).adjMatrix (ZMod 2)).rank = 2 * m := by
      rw [← modTwoRank_def]
      exact modTwoRank_completeGraph_of_even ⟨m, by omega⟩
    calc 2 * m = ((completeGraph (Fin (2 * m))).adjMatrix (ZMod 2)).rank := heven_rank.symm
      _ = (A.submatrix Fin.castSucc Fin.castSucc).rank := congrArg Matrix.rank hsub.symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A Fin.castSucc Fin.castSucc
  omega

/-- The vertex cover number of the complete graph `K_k` is `k - 1`. -/
theorem vertexCoverNum_completeGraph_toNat (k : ℕ) :
    (completeGraph (Fin k)).vertexCoverNum.toNat = k - 1 := by
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  cases k with
  | zero => simp
  | succ k =>
    have h1 : ((k + 1 : ℕ) : ℕ∞) - 1 = (k : ℕ∞) := by
      change ((k + 1 : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) = (k : ℕ∞)
      rw [← ENat.natCast_sub, Nat.add_sub_cancel]
    rw [h1, ENat.toNat_natCast]
    omega

/-- For `k ≥ 1`, half the $\mathbb{F}_2$-adjacency rank of `K_k` is at most its vertex cover
number: $\mathrm{rank}_2(K_k) / 2 \le \beta(K_k)$. -/
theorem half_modTwoRank_le_vertexCoverNum_completeGraph {k : ℕ} (hk : 1 ≤ k) :
    modTwoRank (completeGraph (Fin k)) / 2 ≤ (completeGraph (Fin k)).vertexCoverNum.toNat := by
  rw [vertexCoverNum_completeGraph_toNat]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [modTwoRank_completeGraph_of_even ⟨m, rfl⟩]
    omega
  · rw [modTwoRank_completeGraph_of_odd ⟨m, rfl⟩]
    omega

/-- Over $\mathbb{Z}$, for `k ≥ 1`, the difference between the vertex cover number of `K_k` and
half its $\mathbb{F}_2$-adjacency rank equals $k - \lfloor k/2 \rfloor - 1$. -/
theorem vertexCoverNum_sub_half_modTwoRank_completeGraph_int {k : ℕ} (hk : 1 ≤ k) :
    ((completeGraph (Fin k)).vertexCoverNum.toNat : ℤ) -
      (modTwoRank (completeGraph (Fin k)) / 2 : ℤ) = (k : ℤ) - (k / 2 : ℤ) - 1 := by
  rw [vertexCoverNum_completeGraph_toNat]
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · rw [modTwoRank_completeGraph_of_even hk_ev]
    omega
  · rw [modTwoRank_completeGraph_of_odd hk_odd]
    obtain ⟨m, rfl⟩ := hk_odd
    omega

/-- For `k ≥ 1`, the natural-number gap between the vertex cover number of `K_k` and half its
$\mathbb{F}_2$-adjacency rank is
$\beta(K_k) - \mathrm{rank}_2(K_k)/2 = k - \lfloor k/2 \rfloor - 1$. -/
theorem vertexCoverNum_sub_half_modTwoRank_completeGraph {k : ℕ} (hk : 1 ≤ k) :
    (completeGraph (Fin k)).vertexCoverNum.toNat - modTwoRank (completeGraph (Fin k)) / 2 =
      k - k / 2 - 1 := by
  have hint := vertexCoverNum_sub_half_modTwoRank_completeGraph_int hk
  have hle := half_modTwoRank_le_vertexCoverNum_completeGraph hk
  omega

/-- At `k = 0`, the empty complete graph `K_0` has vertex cover number `0` and $\mathbb{F}_2$-rank
`0`, whereas $k - \lfloor k/2 \rfloor - 1 = -1$ over $\mathbb{Z}$, showing why `1 ≤ k` is
required in `vertexCoverNum_sub_half_modTwoRank_completeGraph_int`. -/
theorem completeGraph_zero_remark_discrepancy :
    ((completeGraph (Fin 0)).vertexCoverNum.toNat : ℤ) -
      (modTwoRank (completeGraph (Fin 0)) / 2 : ℤ) = 0 ∧
      ((0 : ℕ) : ℤ) - ((0 : ℕ) / 2 : ℤ) - 1 = -1 := by
  rw [vertexCoverNum_completeGraph_toNat, modTwoRank_completeGraph_of_even ⟨0, rfl⟩]
  norm_num

/-- The 3-crossing linear chord diagram `{(0, 3), (1, 4), (2, 5)}` on `Fin 6`, whose intersection
graph is isomorphic to `K_3`. -/
def k3ChordDiagram : TauCeti.PartialMatching 6 3 :=
  ⟨Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 4 * Equiv.swap (2 : Fin 6) 5,
    fun x ↦ by fin_cases x <;> rfl,
    by
      rw [Finset.card_eq_three]
      refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
      ext x
      fin_cases x <;> decide⟩

private theorem mem_arcs_k3ChordDiagram_iff (c : Fin 6 × Fin 6) :
    c ∈ k3ChordDiagram.arcs ↔ c = (0, 3) ∨ c = (1, 4) ∨ c = (2, 5) := by
  rcases c with ⟨u, v⟩
  rw [mem_arcs_iff_lt_val]
  fin_cases u <;> fin_cases v <;> decide

/-- The intersection graph of `k3ChordDiagram` is isomorphic to `completeGraph (Fin 3)`. -/
def k3IntersectionGraphIso : intersectionGraph k3ChordDiagram ≃g completeGraph (Fin 3) where
  toFun c := ⟨c.1.1.1 % 3, Nat.mod_lt _ (by decide)⟩
  invFun i :=
    ⟨(⟨i.1, by omega⟩, ⟨i.1 + 3, by omega⟩), by
      fin_cases i <;> decide⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    rcases (mem_arcs_k3ChordDiagram_iff c).mp hc with rfl | rfl | rfl <;> rfl
  right_inv i := by
    fin_cases i <;> rfl
  map_rel_iff' {c₁ c₂} := by
    rcases c₁ with ⟨p₁, hc₁⟩
    rcases c₂ with ⟨p₂, hc₂⟩
    simp only [Equiv.coe_fn_mk, top_adj, ne_eq, Fin.ext_iff, intersectionGraph_adj,
      areCrossing_def]
    rcases (mem_arcs_k3ChordDiagram_iff p₁).mp hc₁ with rfl | rfl | rfl <;>
      rcases (mem_arcs_k3ChordDiagram_iff p₂).mp hc₂ with rfl | rfl | rfl <;> decide

/-- For the `K_3` chord diagram `k3ChordDiagram`, $\gamma(D) = 1$. -/
theorem genus_k3ChordDiagram : genus k3ChordDiagram = 1 := by
  rw [genus_def, modTwoRank_congr k3IntersectionGraphIso, modTwoRank_completeGraph_of_odd ⟨1, rfl⟩]
  rfl

/-- For the `K_3` chord diagram `k3ChordDiagram`, $\beta(G) = 2 \neq \gamma(D)$. -/
theorem vertexCoverNum_intersectionGraph_k3ChordDiagram :
    (intersectionGraph k3ChordDiagram).vertexCoverNum.toNat = 2 := by
  rw [SimpleGraph.vertexCoverNum_congr k3IntersectionGraphIso, vertexCoverNum_completeGraph_toNat]

/-- The intersection graph of `k3ChordDiagram` is not acyclic (it contains a 3-cycle transported
from `completeGraph (Fin 3)` along `k3IntersectionGraphIso.symm`). -/
theorem not_isAcyclic_intersectionGraph_k3ChordDiagram :
    ¬ (intersectionGraph k3ChordDiagram).IsAcyclic := by
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (completeGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (completeGraph (Fin 3)).Adj 2 0 := by decide
  let w : (completeGraph (Fin 3)).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    simp
  intro hacyc
  exact hacyc (w.map k3IntersectionGraphIso.symm.toHom)
    (hw.map k3IntersectionGraphIso.symm.injective)

/-- Explicit refutation of the opening sentence of Remark 2.7 in `arXiv:2512.19939v1`
(*"In general, for acyclic graphs $\gamma(G)\neq \beta(G)$"*): by
`genus_eq_vertexCoverNum_of_isAcyclic`, no acyclic chord diagram satisfies
$\gamma(D) \neq \beta(G)$. -/
theorem not_forall_isAcyclic_genus_ne_vertexCoverNum :
    ¬ ∀ {n b : ℕ} (D : TauCeti.PartialMatching n b),
      (intersectionGraph D).IsAcyclic →
      genus D ≠ (intersectionGraph D).vertexCoverNum.toNat := by
  intro h
  let D₁ : TauCeti.PartialMatching 2 1 :=
    ⟨Equiv.swap (0 : Fin 2) 1,
      fun x ↦ by fin_cases x <;> rfl,
      by
        rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext x
        fin_cases x <;> decide⟩
  have hacyc : (intersectionGraph D₁).IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ hadj _ =>
      exact (intersectionGraph D₁).ne_of_adj hadj
        (Subtype.ext (Finset.card_le_one.mp D₁.card_arcs_eq.le v.1 v.2 w.1 w.2))
  exact h D₁ hacyc (genus_eq_vertexCoverNum_of_isAcyclic D₁ hacyc)

end CompleteGraphComparison

/-! ### Unobstructed-nesting genus invariance -/

section UnobstructedNestingGenusInvariance

/-- Two adjacent chords `u, v` in a segment (`SegStep D u v`) cross the exact same chords
`w ∈ D.arcs`. -/
theorem areCrossing_iff_of_segStep {n b : ℕ} {D : TauCeti.PartialMatching n b}
    {u v w : Fin n × Fin n} (huv : SegStep D u v) (hw : w ∈ D.arcs) :
    AreCrossing u w ↔ AreCrossing v w := by
  rw [segStep_def] at huv
  obtain ⟨huD, hvD, hlu, hrv, hunobs⟩ := huv
  by_cases hwu : w = u
  · subst hwu
    refine ⟨fun h ↦ absurd h (not_areCrossing_self w), fun h ↦ ?_⟩
    exact absurd (areNesting_def w v |>.mpr (Or.inl ⟨hlu, left_lt_right_of_mem_arcs hvD, hrv⟩))
      (not_areNesting_of_areCrossing h.symm)
  by_cases hwv : w = v
  · subst hwv
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (not_areCrossing_self w)⟩
    exact absurd (areNesting_def u w |>.mpr (Or.inl ⟨hlu, left_lt_right_of_mem_arcs hw, hrv⟩))
      (not_areNesting_of_areCrossing h)
  rw [isChordObstructed_def] at hunobs
  have hwl_u : w.1 ∉ Set.uIoo u.1 v.1 := fun hmem ↦
    hunobs ⟨w, hw, Or.inl ((mem_chordBetweenSet_iff u v w.1).mpr (Or.inl hmem))⟩
  have hwl_v : w.1 ∉ Set.uIoo u.2 v.2 := fun hmem ↦
    hunobs ⟨w, hw, Or.inl ((mem_chordBetweenSet_iff u v w.1).mpr (Or.inr hmem))⟩
  have hwr_u : w.2 ∉ Set.uIoo u.1 v.1 := fun hmem ↦
    hunobs ⟨w, hw, Or.inr ((mem_chordBetweenSet_iff u v w.2).mpr (Or.inl hmem))⟩
  have hwr_v : w.2 ∉ Set.uIoo u.2 v.2 := fun hmem ↦
    hunobs ⟨w, hw, Or.inr ((mem_chordBetweenSet_iff u v w.2).mpr (Or.inr hmem))⟩
  rw [Set.uIoo_of_lt hlu, Set.mem_Ioo, not_and_or] at hwl_u hwr_u
  rw [Set.uIoo_of_gt hrv, Set.mem_Ioo, not_and_or] at hwl_v hwr_v
  have hwl_ne_u1 := fst_ne_fst_of_mem_arcs_ne hw huD hwu
  have hwl_ne_v1 := fst_ne_fst_of_mem_arcs_ne hw hvD hwv
  have hwl_ne_v2 := fst_ne_snd_of_mem_arcs hw hvD
  have hwr_ne_u2 := snd_ne_snd_of_mem_arcs_ne hw huD hwu
  have hwr_ne_v1 := (fst_ne_snd_of_mem_arcs hvD hw).symm
  have hwr_ne_v2 := snd_ne_snd_of_mem_arcs_ne hw hvD hwv
  rw [areCrossing_def, areCrossing_def]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine Or.inl ⟨?_, ?_, hrv.trans h3⟩
      · rcases hwl_u with hle | hge
        · exact absurd h1 hle
        · exact lt_of_le_of_ne (not_lt.mp hge) hwl_ne_v1.symm
      · rcases hwl_v with hle | hge
        · exact lt_of_le_of_ne (not_lt.mp hle) hwl_ne_v2
        · exact absurd h2 hge
    · refine Or.inr ⟨h1.trans hlu, ?_, ?_⟩
      · rcases hwr_u with hle | hge
        · exact absurd h2 hle
        · exact lt_of_le_of_ne (not_lt.mp hge) hwr_ne_v1.symm
      · rcases hwr_v with hle | hge
        · exact lt_of_le_of_ne (not_lt.mp hle) hwr_ne_v2
        · exact absurd h3 hge
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine Or.inl ⟨hlu.trans h1, h2.trans hrv, ?_⟩
      rcases hwr_v with hle | hge
      · exact absurd h3 hle
      · exact lt_of_le_of_ne (not_lt.mp hge) hwr_ne_u2.symm
    · refine Or.inr ⟨?_, hlu.trans h2, h3.trans hrv⟩
      rcases hwl_u with hle | hge
      · exact lt_of_le_of_ne (not_lt.mp hle) hwl_ne_u1
      · exact absurd h1 hge

/-- Any two chords in the same segment (`(segSetoid D).r c₁ c₂`) cross the exact same chords
`w ∈ D.arcs`. -/
theorem areCrossing_iff_of_segRel {n b : ℕ} {D : TauCeti.PartialMatching n b}
    {c₁ c₂ w : Fin n × Fin n} (hrel : (segSetoid D).r c₁ c₂) (hw : w ∈ D.arcs) :
    AreCrossing c₁ w ↔ AreCrossing c₂ w := by
  rw [segSetoid_r_iff] at hrel
  induction hrel with
  | rel a b hab => exact areCrossing_iff_of_segStep hab hw
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Chords belonging to the same segment have identical rows in the $\mathbb{F}_2$-adjacency
matrix of `intersectionGraph D`. -/
theorem adjMatrix_row_eq_of_segRel {n b : ℕ} (D : TauCeti.PartialMatching n b)
    [DecidableRel (intersectionGraph D).Adj]
    {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs)
    (hrel : (segSetoid D).r c₁ c₂) :
    ((intersectionGraph D).adjMatrix (ZMod 2)).row ⟨c₁, hc₁⟩ =
      ((intersectionGraph D).adjMatrix (ZMod 2)).row ⟨c₂, hc₂⟩ := by
  ext w
  simp only [Matrix.row_apply, SimpleGraph.adjMatrix_apply, intersectionGraph_adj]
  by_cases h1 : AreCrossing c₁ w.1
  · have h2 : AreCrossing c₂ w.1 := (areCrossing_iff_of_segRel hrel w.2).mp h1
    simp [h1, h2]
  · have h2 : ¬ AreCrossing c₂ w.1 := fun h ↦ h1 ((areCrossing_iff_of_segRel hrel w.2).mpr h)
    simp [h1, h2]

/-- Delete a chord `c ∈ D.arcs` from a partial matching `D : TauCeti.PartialMatching n b` by
composing `D.val` with `Equiv.swap c.1 c.2`, yielding a `TauCeti.PartialMatching n (b - 1)`. -/
def deleteArc {n b : ℕ} (D : TauCeti.PartialMatching n b) (c : Fin n × Fin n)
    (hc : c ∈ D.arcs) : TauCeti.PartialMatching n (b - 1) where
  val := D.val * Equiv.swap c.1 c.2
  involutive x := by
    simp only [Equiv.Perm.mul_apply]
    by_cases hx1 : x = c.1
    · subst hx1
      simp [val_snd_eq_fst_of_mem_arcs hc]
    · by_cases hx2 : x = c.2
      · subst hx2
        simp [val_fst_eq_snd_of_mem_arcs hc]
      · have hdx1 : D.val x ≠ c.1 := fun h ↦ hx2 (by
          rw [← val_fst_eq_snd_of_mem_arcs hc, ← h, D.apply_apply])
        have hdx2 : D.val x ≠ c.2 := fun h ↦ hx1 (by
          rw [← val_snd_eq_fst_of_mem_arcs hc, ← h, D.apply_apply])
        simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hdx1 hdx2,
          D.apply_apply]
  card_openers := by
    have hopen : (Finset.univ.filter fun x : Fin n ↦
        x < (D.val * Equiv.swap c.1 c.2) x) = D.openers.erase c.1 := by
      ext x
      rw [Finset.mem_filter, Finset.mem_erase, PartialMatching.mem_openers_iff]
      simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      by_cases hx1 : x = c.1
      · subst hx1
        simp [val_snd_eq_fst_of_mem_arcs hc]
      · by_cases hx2 : x = c.2
        · subst hx2
          simp [val_fst_eq_snd_of_mem_arcs hc, val_snd_eq_fst_of_mem_arcs hc,
            (left_lt_right_of_mem_arcs hc).le, hx1]
        · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1]
    have hc1_mem : c.1 ∈ D.openers :=
      (PartialMatching.mem_openers_iff D c.1).mpr
        ((val_fst_eq_snd_of_mem_arcs hc).symm ▸ left_lt_right_of_mem_arcs hc)
    rw [hopen, Finset.card_erase_of_mem hc1_mem, D.card_openers_eq]

/-- Characterization of the chords of `deleteArc D c hc`. -/
theorem mem_arcs_deleteArc_iff {n b : ℕ} (D : TauCeti.PartialMatching n b) (c : Fin n × Fin n)
    (hc : c ∈ D.arcs) (p : Fin n × Fin n) :
    p ∈ (deleteArc D c hc).arcs ↔ p ∈ D.arcs ∧ p ≠ c := by
  simp only [PartialMatching.mem_arcs_iff, deleteArc, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨hlt, heq⟩
    have hp1_ne1 : p.1 ≠ c.1 := by
      intro h; rw [h, Equiv.swap_apply_left, val_snd_eq_fst_of_mem_arcs hc] at heq
      exact lt_irrefl _ (heq ▸ h ▸ hlt)
    have hp1_ne2 : p.1 ≠ c.2 := by
      intro h; rw [h, Equiv.swap_apply_right, val_fst_eq_snd_of_mem_arcs hc] at heq
      exact lt_irrefl _ (heq ▸ h ▸ hlt)
    rw [Equiv.swap_apply_of_ne_of_ne hp1_ne1 hp1_ne2] at heq
    exact ⟨⟨hlt, heq⟩, fun hpc ↦ hp1_ne1 (congrArg Prod.fst hpc)⟩
  · rintro ⟨⟨hlt, heq⟩, hne⟩
    have hp_mem : p ∈ D.arcs := (PartialMatching.mem_arcs_iff D p).mpr ⟨hlt, heq⟩
    have hp1_ne1 : p.1 ≠ c.1 := fst_ne_fst_of_mem_arcs_ne hp_mem hc hne
    have hp1_ne2 : p.1 ≠ c.2 := fst_ne_snd_of_mem_arcs hp_mem hc
    rw [Equiv.swap_apply_of_ne_of_ne hp1_ne1 hp1_ne2]
    exact ⟨hlt, heq⟩

/-- The intersection graph of `deleteArc D c hc` is isomorphic to the induced subgraph of
`intersectionGraph D` obtained by deleting vertex `c`. -/
def intersectionGraph_deleteArc_iso {n b : ℕ} (D : TauCeti.PartialMatching n b)
    (c : Fin n × Fin n) (hc : c ∈ D.arcs) :
    intersectionGraph (deleteArc D c hc) ≃g
      (intersectionGraph D).induce {x : D.arcs | x.1 ≠ c} where
  toFun p := ⟨⟨p.1, ((mem_arcs_deleteArc_iff D c hc p.1).mp p.2).1⟩,
    ((mem_arcs_deleteArc_iff D c hc p.1).mp p.2).2⟩
  invFun x := ⟨x.1.1, (mem_arcs_deleteArc_iff D c hc x.1.1).mpr ⟨x.1.2, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    simp [intersectionGraph_adj]

/-- If two distinct chords `c₁ ≠ c₂` belong to the same segment of `D`, deleting `c₂` preserves
the genus $\gamma(D)$. -/
theorem genus_deleteArc_eq_of_segRel {n b : ℕ} (D : TauCeti.PartialMatching n b)
    {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs) (hne : c₁ ≠ c₂)
    (hrel : (segSetoid D).r c₁ c₂) :
    genus (deleteArc D c₂ hc₂) = genus D := by
  classical
  let G := intersectionGraph D
  let G' := G.induce {x : D.arcs | x.1 ≠ c₂}
  have hadj_ind : G'.adjMatrix (ZMod 2) =
      (G.adjMatrix (ZMod 2)).submatrix
        (Subtype.val : {x : D.arcs // x.1 ≠ c₂} → D.arcs) Subtype.val := by
    ext x y
    simp [G', SimpleGraph.adjMatrix_apply]
  have hrow := adjMatrix_row_eq_of_segRel D hc₂ hc₁ ((segSetoid D).symm hrel)
  have hrank : modTwoRank (intersectionGraph (deleteArc D c₂ hc₂)) = modTwoRank G := by
    rw [modTwoRank_congr (intersectionGraph_deleteArc_iso D c₂ hc₂),
      modTwoRank_def, modTwoRank_def, hadj_ind]
    exact rank_submatrix_eq_of_duplicate_row (G.adjMatrix (ZMod 2))
      G.isSymm_adjMatrix (fun x : D.arcs ↦ x.1 ≠ c₂) ⟨c₂, hc₂⟩ ⟨c₁, hc₁⟩ hne
      (fun x hx ↦ Subtype.ext (Classical.not_not.mp hx)) hrow
  rw [genus_def, genus_def, hrank]

/-- Deleting any set of chords `R` that leaves at least one surviving chord in every segment of
`D` preserves the genus $\gamma(D)$. -/
theorem genus_deleteChords_eq_of_forall_segment_inter_nonempty {n b : ℕ}
    (D : TauCeti.PartialMatching n b) (R : Finset (Fin n × Fin n))
    (hkeep : ∀ S ∈ (segmentPartition D).parts, (S \ R).Nonempty) :
    genus (deleteChords D R) = genus D := by
  let D' := deleteChords D R
  have hrank : modTwoRank (intersectionGraph D') = modTwoRank (intersectionGraph D) := by
    rw [modTwoRank_def, modTwoRank_def]
    set A' := (intersectionGraph D').adjMatrix (ZMod 2)
    set A := (intersectionGraph D).adjMatrix (ZMod 2)
    let ι : D'.arcs → D.arcs := fun p ↦
      ⟨p.1, (Finset.mem_sdiff.mp (mem_arcs_deleteChords_iff.mp p.2)).1⟩
    have hA'_sub : A' = A.submatrix ι ι := by
      ext p q
      simp [A', A, ι, SimpleGraph.adjMatrix_apply]
    let u : D.arcs → Fin n × Fin n := fun c ↦
      (hkeep ((segmentPartition D).part c.1) ((segmentPartition D).part_mem.2 c.2)).choose
    have hu_mem : ∀ c : D.arcs, u c ∈ (segmentPartition D).part c.1 \ R := fun c ↦
      (hkeep ((segmentPartition D).part c.1) ((segmentPartition D).part_mem.2 c.2)).choose_spec
    have hu_part : ∀ c : D.arcs, u c ∈ D.arcs ∧ (segSetoid D).r c.1 (u c) := by
      intro c
      have hS : (segmentPartition D).part c.1 ∈ (segmentPartition D).parts :=
        (segmentPartition D).part_mem.2 c.2
      have hcS : c.1 ∈ (segmentPartition D).part c.1 := (segmentPartition D).mem_part c.2
      obtain ⟨huD, hrel⟩ :=
        (mem_part_segmentPartition_iff hS hcS (u c)).mp (Finset.mem_sdiff.mp (hu_mem c)).1
      exact ⟨huD, (segSetoid_r_iff D c.1 (u c)).mpr hrel⟩
    let ρ : D.arcs → D'.arcs := fun c ↦
      ⟨u c, mem_arcs_deleteChords_iff.mpr
        (Finset.mem_sdiff.mpr ⟨(hu_part c).1, (Finset.mem_sdiff.mp (hu_mem c)).2⟩)⟩
    have hcross_ρ : ∀ c₁ c₂ : D.arcs, AreCrossing c₁.1 c₂.1 ↔ AreCrossing (ρ c₁).1 (ρ c₂).1 := by
      intro c₁ c₂
      have h1 : AreCrossing c₁.1 c₂.1 ↔ AreCrossing (u c₁) c₂.1 :=
        areCrossing_iff_of_segRel (hu_part c₁).2 c₂.2
      have h2 : AreCrossing c₂.1 (u c₁) ↔ AreCrossing (u c₂) (u c₁) :=
        areCrossing_iff_of_segRel (hu_part c₂).2 (hu_part c₁).1
      exact ⟨fun h ↦ (h2.mp (h1.mp h).symm).symm, fun h ↦ h1.mpr (h2.mpr h.symm).symm⟩
    have hA_sub : A = A'.submatrix ρ ρ := by
      ext c₁ c₂
      simp only [A, A', Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, intersectionGraph_adj]
      by_cases h1 : AreCrossing c₁.1 c₂.1
      · have h2 : AreCrossing (ρ c₁).1 (ρ c₂).1 := (hcross_ρ c₁ c₂).mp h1
        simp [h1, h2]
      · have h2 : ¬ AreCrossing (ρ c₁).1 (ρ c₂).1 := fun h ↦ h1 ((hcross_ρ c₁ c₂).mpr h)
        simp [h1, h2]
    refine le_antisymm ?_ ?_
    · rw [hA'_sub]
      exact Matrix.rank_submatrix_le A ι ι
    · calc A.rank = (A'.submatrix ρ ρ).rank := congrArg Matrix.rank hA_sub
        _ ≤ A'.rank := Matrix.rank_submatrix_le A' ρ ρ
  rw [genus_def, genus_def, hrank]

/-- Removing `r - 1` chords `C.erase c₁` from any nonempty unobstructed $r$-nesting
`C ⊆ D.arcs` preserves the genus $\gamma(D)$ (`arXiv:2512.19939v1`, Section 2.1, line 240). -/
theorem genus_deleteChords_erase_of_isUnobstructedNesting {n b : ℕ}
    (D : TauCeti.PartialMatching n b) {C : Finset (Fin n × Fin n)}
    (hC : IsUnobstructedNesting D C) {c₁ : Fin n × Fin n} (hc₁ : c₁ ∈ C) :
    genus (deleteChords D (C.erase c₁)) = genus D := by
  have hchain : ∀ (d : ℕ) (u v : Fin n × Fin n), u ∈ C → v ∈ C → u.1 < v.1 →
      v.1.1 - u.1.1 = d → Relation.ReflTransGen (SegStep D) u v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u v hu hv huv hd
      by_cases hex : ∃ z ∈ C, u.1 < z.1 ∧ z.1 < v.1
      · obtain ⟨z, hz, huz, hzv⟩ := hex
        have huz' : u.1.1 < z.1.1 := huz
        have hzv' : z.1.1 < v.1.1 := hzv
        exact (ih (z.1.1 - u.1.1) (by omega) u z hu hz huz rfl).trans
          (ih (v.1.1 - z.1.1) (by omega) z v hz hv hzv rfl)
      · have hconsec : ∀ c ∈ C, c.1 ≤ u.1 ∨ v.1 ≤ c.1 := by
          intro c hc
          rcases le_or_gt c.1 u.1 with h1 | h1
          · exact Or.inl h1
          · rcases le_or_gt v.1 c.1 with h2 | h2
            · exact Or.inr h2
            · exact absurd ⟨c, hc, h1, h2⟩ hex
        have hunobs : ¬ IsChordObstructed D u v := hC.2.2.2 u hu v hv huv hconsec
        have hnest : AreNesting u v :=
          hC.2.2.1 u hu v hv (fun h ↦ lt_irrefl _ (h ▸ huv))
        exact Relation.ReflTransGen.single
          (segStep_of_areNesting_not_obstructed (hC.2.1 hu) (hC.2.1 hv) huv hnest hunobs)
  have to_eqvGen : ∀ {u v : Fin n × Fin n},
      Relation.ReflTransGen (SegStep D) u v → Relation.EqvGen (SegStep D) u v := by
    intro u v huv
    induction huv with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)
  have hrel_c₁ : ∀ x ∈ C, Relation.EqvGen (SegStep D) c₁ x := by
    intro x hx
    rcases eq_or_ne c₁ x with rfl | hne
    · exact Relation.EqvGen.refl _
    · rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne (hC.2.1 hc₁) (hC.2.1 hx) hne) with
        hlt | hgt
      · exact to_eqvGen (hchain _ c₁ x hc₁ hx hlt rfl)
      · exact Relation.EqvGen.symm _ _ (to_eqvGen (hchain _ x c₁ hx hc₁ hgt rfl))
  refine genus_deleteChords_eq_of_forall_segment_inter_nonempty D (C.erase c₁) fun S hS ↦ ?_
  by_cases hinter : ∃ x, x ∈ S ∧ x ∈ C.erase c₁
  · obtain ⟨x, hxS, hxE⟩ := hinter
    have hxC : x ∈ C := (Finset.mem_erase.mp hxE).2
    have hc₁S : c₁ ∈ S :=
      (mem_part_segmentPartition_iff hS hxS c₁).mpr
        ⟨hC.2.1 hc₁, Relation.EqvGen.symm _ _ (hrel_c₁ x hxC)⟩
    exact ⟨c₁, Finset.mem_sdiff.mpr ⟨hc₁S, fun hmem ↦ (Finset.mem_erase.mp hmem).1 rfl⟩⟩
  · obtain ⟨x, hxS⟩ := (mem_segmentPartition_iff.mp hS).1.1
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxS, fun hxE ↦ hinter ⟨x, hxS, hxE⟩⟩⟩

end UnobstructedNestingGenusInvariance

end Papers.arxiv_2512_19939
