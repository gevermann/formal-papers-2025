module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.SymmDiff

import TauCeti.InformationTheory.Hamming

/-!
# Community Codes and Disjoint-Clique Graph Encodings

This module formalizes the binary upper-triangular adjacency representation of simple undirected
graphs, disjoint-clique cluster graphs with minimum cluster size `m`, the community codes
`C_{n,m}` of Beemer and Bolkema (`arXiv:2507.16583v1`), and the complete classification of
`C_{4,1}` and `C_{4,2}` under standard Lean axioms.

## Main declarations

* `UpperTriIndex`, `card_upperTriIndex`, `upperTriEquivFin`: strict upper-triangular index pairs
  on `Fin n` and their cardinality `n.choose 2`.
* `graphUpperEquiv`, `graphUpperEquiv_apply`, `graphUpperEquiv_apply_eq_adjMatrix`,
  `graphUpperEquiv_symm_adj`, `graphUpperEquiv_bot`, `graphUpperEquiv_top`,
  `graphUpperEquiv_symmDiff`, `hammingNorm_graphUpperEquiv`: equivalence between
  `SimpleGraph (Fin n)` and binary upper-half adjacency vectors in `Fin (n.choose 2) → ZMod 2`.
* `IsClusterGraph`, `isClusterGraph_iff_exists_pairwise_isClique`, `IsP3Free`,
  `isClusterGraph_iff_isP3Free`, `clusterGraph`, `clusterPartitionEquiv`,
  `edgeFinset_card_clusterGraph`: vertex-partition and clique characterizations, together with
  `P₃`-free equivalence, for cluster graphs with minimum clique size `m`.
* `communityCode`, `communityCodeFinset`, `communityCodeFinset_card_eq_card_finpartition`,
  `one_mem_communityCode`, `communityCode_nonempty`, `communityCode_antitone`,
  `communityCode_nontrivial`, `communityCode_eq_singleton_one`: the community code `C_{n,m}` and
  its structural properties.
* `completeGraph4Family`, `twoDisjointEdges4Family`, `triangleIsolated4Family`,
  `singleEdge4Family`, `emptyGraph4Family`, `communityCodeFinset_four_one_card`,
  `communityCodeFinset_four_two_card`, `mem_communityCode_four_two_iff_no_isolated`: explicit
  classification of the 15 codewords of `C_{4,1}` into five families and the 4 codewords of
  `C_{4,2}` into `K₄` and `2K₂`.

## Source correspondence

* Section II (`sec:prelims`, Definition 2.1): `graphUpperEquiv`, `IsClusterGraph`,
  `communityCode`, `communityCodeFinset`.
* Section II (Example 2.2, Figure 1 `C_41.tex`): `communityCodeFinset_four_one_card`,
  `communityCodeFinset_four_two_card`, `mem_communityCode_four_two_iff_no_isolated`, and the
  five cluster-graph families on `Fin 4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_16583

open Finset Function
open scoped symmDiff

/-! ### Upper-half adjacency matrix encoding -/

/-- Index type for the strict upper-triangular entries `(i, j)` with `i < j` in `Fin n`. -/
abbrev UpperTriIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

private def upperTriToSym2NotDiag (n : ℕ) (p : UpperTriIndex n) :
    {e : Sym2 (Fin n) // ¬e.IsDiag} :=
  ⟨s(p.1.1, p.1.2), by simp [Sym2.mk_isDiag_iff, p.2.ne]⟩

private lemma upperTriToSym2NotDiag_bijective (n : ℕ) :
    Bijective (upperTriToSym2NotDiag n) := by
  refine ⟨fun p q h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have heq : s(p.1.1, p.1.2) = s(q.1.1, q.1.2) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have hp := p.2
      rw [h1, h2] at hp
      exact lt_asymm hp q.2
  · induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff] at he
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨⟨(a, b), hab⟩, rfl⟩
      · exact (he rfl).elim
      · exact ⟨⟨(b, a), hba⟩, Subtype.ext Sym2.eq_swap⟩

private noncomputable def upperTriEquivSym2NotDiag (n : ℕ) :
    UpperTriIndex n ≃ {e : Sym2 (Fin n) // ¬e.IsDiag} :=
  Equiv.ofBijective _ (upperTriToSym2NotDiag_bijective n)

/-- There are `n.choose 2` strict upper-triangular pairs on `Fin n`. -/
theorem card_upperTriIndex (n : ℕ) : Fintype.card (UpperTriIndex n) = n.choose 2 := by
  rw [Fintype.card_congr (upperTriEquivSym2NotDiag n), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

/-- Equivalence between strict upper-triangular pairs on `Fin n` and `Fin (n.choose 2)`. -/
noncomputable def upperTriEquivFin (n : ℕ) : UpperTriIndex n ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (card_upperTriIndex n)

private lemma zmod2_ite_eq_one_iff (P : Prop) [Decidable P] :
    ((if P then (1 : ZMod 2) else 0) = 1) ↔ P := by
  by_cases hP : P <;> simp [hP]

/-- Equivalence between simple graphs on `Fin n` and binary vectors of length `n.choose 2`
recording the strict upper-triangular half of the adjacency matrix. -/
noncomputable def graphUpperEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ (Fin (n.choose 2) → ZMod 2) where
  toFun G k :=
    @ite _ (G.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2)
      (Classical.propDecidable _) 1 0
  invFun w :=
    { Adj := fun u v ↦
        if h : u < v then w (upperTriEquivFin n ⟨(u, v), h⟩) = 1
        else if h' : v < u then w (upperTriEquivFin n ⟨(v, u), h'⟩) = 1
        else False
      symm := ⟨fun u v h ↦ by
        split_ifs at h ⊢ with h1 h2 <;>
          first | exact h | exact absurd h2 (lt_asymm h1)⟩
      loopless := ⟨fun u h ↦ by simp at h⟩ }
  left_inv G := by
    classical
    ext u v
    dsimp only
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [dite_eq_left huv, Equiv.symm_apply_apply]
      exact zmod2_ite_eq_one_iff _
    · rw [dite_eq_right (lt_irrefl u), dite_eq_right (lt_irrefl u)]
      simp
    · rw [dite_eq_right hvu.not_gt, dite_eq_left hvu, Equiv.symm_apply_apply, zmod2_ite_eq_one_iff]
      exact G.adj_comm v u
  right_inv w := by
    ext k
    have hlt : ((upperTriEquivFin n).symm k).1.1 < ((upperTriEquivFin n).symm k).1.2 :=
      ((upperTriEquivFin n).symm k).2
    dsimp only
    have hiff :
        (if h : ((upperTriEquivFin n).symm k).1.1 < ((upperTriEquivFin n).symm k).1.2
          then w (upperTriEquivFin n ⟨(_, _), h⟩) = 1
          else if h' : ((upperTriEquivFin n).symm k).1.2 < ((upperTriEquivFin n).symm k).1.1
          then w (upperTriEquivFin n ⟨(_, _), h'⟩) = 1 else False) ↔ w k = 1 := by
      rw [dite_eq_left hlt]
      have heq : (⟨(_, _), hlt⟩ : UpperTriIndex n) = (upperTriEquivFin n).symm k := rfl
      rw [heq, Equiv.apply_symm_apply]
    by_cases hw : w k = 1
    · rw [ite_eq_left (hiff.2 hw), hw]
    · have h01 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      rw [ite_eq_right (mt hiff.1 hw), h01 (w k) hw]

@[simp]
theorem graphUpperEquiv_apply (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin (n.choose 2)) :
    graphUpperEquiv n G k =
      if G.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2
      then 1 else 0 := by
  change (@ite _ (G.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2)
    (Classical.propDecidable _) (1 : ZMod 2) 0) = _
  split_ifs <;> rfl

/-- The `k`-th coordinate of `graphUpperEquiv n G` agrees with the corresponding strict
upper-triangular entry of `G.adjMatrix (ZMod 2)`. -/
theorem graphUpperEquiv_apply_eq_adjMatrix (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin (n.choose 2)) :
    graphUpperEquiv n G k =
      G.adjMatrix (ZMod 2) ((upperTriEquivFin n).symm k).1.1
        ((upperTriEquivFin n).symm k).1.2 := by
  rw [graphUpperEquiv_apply, SimpleGraph.adjMatrix_apply]

@[simp]
theorem graphUpperEquiv_symm_adj (n : ℕ) (w : Fin (n.choose 2) → ZMod 2) (u v : Fin n) :
    ((graphUpperEquiv n).symm w).Adj u v ↔
      if h : u < v then w (upperTriEquivFin n ⟨(u, v), h⟩) = 1
      else if h' : v < u then w (upperTriEquivFin n ⟨(v, u), h'⟩) = 1
      else False :=
  Iff.rfl

theorem graphUpperEquiv_symm_adj_of_lt {n : ℕ} {w : Fin (n.choose 2) → ZMod 2}
    {u v : Fin n} (h : u < v) :
    ((graphUpperEquiv n).symm w).Adj u v ↔ w (upperTriEquivFin n ⟨(u, v), h⟩) = 1 := by
  simp [h]

/-- Adjacency in `(graphUpperEquiv n).symm w` is decidable. -/
noncomputable instance instDecidableRelGraphUpperEquivSymmAdj (n : ℕ)
    (w : Fin (n.choose 2) → ZMod 2) :
    DecidableRel ((graphUpperEquiv n).symm w).Adj :=
  fun u v ↦ decidable_of_iff' _ (graphUpperEquiv_symm_adj n w u v)

@[simp]
theorem graphUpperEquiv_bot (n : ℕ) : graphUpperEquiv n ⊥ = 0 := by
  ext k
  simp [graphUpperEquiv_apply]

@[simp]
theorem graphUpperEquiv_top (n : ℕ) : graphUpperEquiv n ⊤ = 1 := by
  ext k
  have hne : ((upperTriEquivFin n).symm k).1.1 ≠ ((upperTriEquivFin n).symm k).1.2 :=
    ((upperTriEquivFin n).symm k).2.ne
  simp [graphUpperEquiv_apply, hne]

@[simp]
theorem graphUpperEquiv_symmDiff (n : ℕ) (G H : SimpleGraph (Fin n)) :
    graphUpperEquiv n (G ∆ H) = graphUpperEquiv n G + graphUpperEquiv n H := by
  classical
  ext k
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [graphUpperEquiv_apply, Pi.add_apply, symmDiff_def, SimpleGraph.sup_adj,
    SimpleGraph.sdiff_adj]
  by_cases hG : G.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2 <;>
    by_cases hH : H.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2 <;>
    simp [hG, hH, h11]

@[simp]
theorem hammingNorm_graphUpperEquiv (n : ℕ) (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    hammingNorm (graphUpperEquiv n G) = G.edgeFinset.card := by
  classical
  rw [hammingNorm, SimpleGraph.edgeFinset_card, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨(upperTriToSym2NotDiag n ((upperTriEquivFin n).symm k)).1, ?_⟩
      invFun := fun ⟨e, he⟩ ↦
        ⟨upperTriEquivFin n ((upperTriEquivSym2NotDiag n).symm
          ⟨e, G.not_isDiag_of_mem_edgeSet he⟩), ?_⟩
      left_inv := fun ⟨k, _⟩ ↦ by
        ext1
        simp [upperTriEquivSym2NotDiag]
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val
          ((upperTriEquivSym2NotDiag n).apply_symm_apply ⟨e, G.not_isDiag_of_mem_edgeSet he⟩) }
  · simp only [graphUpperEquiv_apply] at hk
    have hadj : G.Adj ((upperTriEquivFin n).symm k).1.1 ((upperTriEquivFin n).symm k).1.2 := by
      by_contra hnot
      simp [hnot] at hk
    simpa [upperTriToSym2NotDiag] using hadj
  · simp only [graphUpperEquiv_apply, Equiv.symm_apply_apply]
    set p := (upperTriEquivSym2NotDiag n).symm ⟨e, G.not_isDiag_of_mem_edgeSet he⟩
    have hp : s(p.1.1, p.1.2) = e :=
      congrArg Subtype.val ((upperTriEquivSym2NotDiag n).apply_symm_apply
        ⟨e, G.not_isDiag_of_mem_edgeSet he⟩)
    have hadj : G.Adj p.1.1 p.1.2 := by
      rw [← SimpleGraph.mem_edgeSet, hp]
      exact he
    simp [hadj]

/-! ### Cluster graphs and vertex partitions -/

/-- A simple graph on a finite vertex type `V` is an `m`-cluster graph if it is a disjoint union
of cliques each of cardinality at least `m`. -/
def IsClusterGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset V),
    (∀ B ∈ P.parts, m ≤ B.card) ∧ ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ P.part u = P.part v

theorem isClusterGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) :
    IsClusterGraph G m ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        (∀ B ∈ P.parts, m ≤ B.card) ∧ ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ P.part u = P.part v :=
  Iff.rfl

/-- The disjoint-clique graph on `V` induced by a partition `P` of `Finset.univ`. -/
def clusterGraph {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ P.part u = P.part v
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem clusterGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (u v : V) :
    (clusterGraph P).Adj u v ↔ u ≠ v ∧ P.part u = P.part v :=
  Iff.rfl

/-- Adjacency in `clusterGraph P` is decidable. -/
instance instDecidableRelClusterGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) : DecidableRel (clusterGraph P).Adj :=
  fun u v ↦ decidable_of_iff' _ (clusterGraph_adj P u v)

theorem isClusterGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) :
    IsClusterGraph G m ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        (∀ B ∈ P.parts, m ≤ B.card) ∧ clusterGraph P = G := by
  refine ⟨fun ⟨P, hP, hadj⟩ ↦ ⟨P, hP, ?_⟩, fun ⟨P, hP, hG⟩ ↦ ⟨P, hP, fun u v ↦ ?_⟩⟩
  · ext u v
    exact (hadj u v).symm
  · rw [← hG, clusterGraph_adj]

/-- An `m`-cluster graph is equivalently characterized by a partition of `Finset.univ` into
cliques of cardinality at least `m` with no edges between distinct parts. -/
theorem isClusterGraph_iff_exists_pairwise_isClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) :
    IsClusterGraph G m ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        (∀ B ∈ P.parts, m ≤ B.card ∧ G.IsClique (B : Set V)) ∧
        (∀ u v : V, G.Adj u v → P.part u = P.part v) := by
  constructor
  · rintro ⟨P, hP, hadj⟩
    refine ⟨P, fun B hB ↦ ⟨hP B hB, fun x hx y hy hxy ↦ ?_⟩, fun u v huv ↦ ((hadj u v).1 huv).2⟩
    exact (hadj x y).2 ⟨hxy, (P.part_eq_of_mem hB hx).trans (P.part_eq_of_mem hB hy).symm⟩
  · rintro ⟨P, hP, hpart⟩
    refine ⟨P, fun B hB ↦ (hP B hB).1, fun u v ↦ ?_⟩
    refine ⟨fun huv ↦ ⟨huv.ne, hpart u v huv⟩, fun ⟨hne, heq⟩ ↦ ?_⟩
    have hB : P.part u ∈ P.parts := P.part_mem.2 (mem_univ u)
    exact (hP (P.part u) hB).2 (P.mem_part (mem_univ u)) (heq ▸ P.mem_part (mem_univ v)) hne

/-- The cluster graph of a partition whose parts have size at least `m` is an `m`-cluster graph. -/
theorem isClusterGraph_clusterGraph {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {m : ℕ}
    (hP : ∀ B ∈ P.parts, m ≤ B.card) : IsClusterGraph (clusterGraph P) m :=
  ⟨P, hP, fun _ _ ↦ Iff.rfl⟩

/-- Distinct partitions of `Finset.univ` induce distinct cluster graphs. -/
theorem clusterGraph_injective {V : Type*} [Fintype V] [DecidableEq V] :
    Function.Injective (clusterGraph (V := V)) := by
  intro P Q hPQ
  have hpart : ∀ u : V, P.part u = Q.part u := fun u ↦ by
    ext v
    rw [P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u),
      Q.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)]
    by_cases hvu : v = u
    · simp [hvu]
    · have hadj := congrArg (fun G : SimpleGraph V ↦ G.Adj v u) hPQ
      simpa [clusterGraph_adj, hvu] using hadj
  ext B
  constructor <;> intro hB
  · obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hu, hpart u]
    exact Q.part_mem.2 (mem_univ u)
  · obtain ⟨u, hu⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hu, ← hpart u]
    exact P.part_mem.2 (mem_univ u)

/-- A simple graph is `P₃`-free if adjacency is transitive on distinct vertices. -/
def IsP3Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

theorem isP3Free_def {V : Type*} (G : SimpleGraph V) :
    IsP3Free G ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w :=
  Iff.rfl

/-- Being `P₃`-free is decidable on a finite graph with decidable adjacency. -/
instance instDecidableIsP3Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsP3Free G) :=
  decidable_of_iff' _ (isP3Free_def G)

/-- A finite graph is an `m`-cluster graph if and only if it is `P₃`-free and every closed
neighborhood has cardinality at least `m`. -/
theorem isClusterGraph_iff_isP3Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    IsClusterGraph G m ↔ IsP3Free G ∧ ∀ u : V, m ≤ #{v : V | v = u ∨ G.Adj u v} := by
  constructor
  · rintro ⟨P, hP, hadj⟩
    refine ⟨fun u v w huv hvw huw ↦ ?_, fun u ↦ ?_⟩
    · rw [hadj] at huv hvw ⊢
      exact ⟨huw, huv.2.trans hvw.2⟩
    · have hsub : ({v : V | v = u ∨ G.Adj u v} : Finset V) = P.part u := by
        ext v
        rw [mem_filter, P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)]
        simp only [mem_univ, true_and, hadj u v]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · rfl
          · exact h.symm
        · intro h
          by_cases hvu : v = u
          · exact Or.inl hvu
          · exact Or.inr ⟨Ne.symm hvu, h.symm⟩
      rw [hsub]
      exact hP _ (P.part_mem.2 (mem_univ u))
  · rintro ⟨hP3, hdeg⟩
    let r : V → V → Prop := fun u v ↦ u = v ∨ G.Adj u v
    have hr : Equivalence r :=
      { refl := fun _ ↦ Or.inl rfl
        symm := fun {_ _} h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)
        trans := fun {u _ w} h1 h2 ↦ by
          rcases h1 with rfl | huv
          · exact h2
          · rcases h2 with rfl | hvw
            · exact Or.inr huv
            · by_cases huw : u = w
              · exact Or.inl huw
              · exact Or.inr (hP3 _ _ _ huv hvw huw) }
    let s : Setoid V := ⟨r, hr⟩
    let _ : DecidableRel s.r := fun u v ↦ inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
    refine ⟨Finpartition.ofSetoid s, fun B hB ↦ ?_, fun u v ↦ ?_⟩
    · simp only [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, mem_image,
        mem_univ, true_and] at hB
      obtain ⟨a, rfl⟩ := hB
      have heq :
          {b ∈ (Finset.univ : Finset V) | s.r a b} = ({v : V | v = a ∨ G.Adj a v} : Finset V) := by
        ext b
        simp only [mem_filter, mem_univ, true_and]
        change (a = b ∨ G.Adj a b) ↔ (b = a ∨ G.Adj a b)
        rw [eq_comm]
      rw [heq]
      exact hdeg a
    · rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ u) (mem_univ v),
        Finpartition.mem_part_ofSetoid_iff_rel]
      change G.Adj u v ↔ u ≠ v ∧ (v = u ∨ G.Adj v u)
      constructor
      · intro huv
        exact ⟨huv.ne, Or.inr huv.symm⟩
      · rintro ⟨hne, rfl | hvu⟩
        · exact (hne rfl).elim
        · exact hvu.symm

/-- Being an `m`-cluster graph is decidable on a finite graph with decidable adjacency. -/
instance instDecidableIsClusterGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Decidable (IsClusterGraph G m) :=
  decidable_of_iff _ (isClusterGraph_iff_isP3Free G m).symm

/-- Equivalence between partitions of `V` into parts of size at least `m` and `m`-cluster
graphs on `V`. -/
noncomputable def clusterPartitionEquiv {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) :
    {P : Finpartition (Finset.univ : Finset V) // ∀ B ∈ P.parts, m ≤ B.card} ≃
      {G : SimpleGraph V // IsClusterGraph G m} := by
  classical
  refine
    { toFun := fun P ↦ ⟨clusterGraph (V := V) P.1, isClusterGraph_clusterGraph P.2⟩
      invFun := fun G ↦
        ⟨Classical.choose ((isClusterGraph_iff G.1 m).1 G.2),
          (Classical.choose_spec ((isClusterGraph_iff G.1 m).1 G.2)).1⟩
      left_inv := fun P ↦ by
        apply Subtype.ext
        apply clusterGraph_injective
        exact (Classical.choose_spec ((isClusterGraph_iff (clusterGraph P.1) m).1
          (isClusterGraph_clusterGraph P.2))).2
      right_inv := fun G ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec ((isClusterGraph_iff G.1 m).1 G.2)).2 }

@[simp]
theorem clusterPartitionEquiv_apply {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (P : {P : Finpartition (Finset.univ : Finset V) // ∀ B ∈ P.parts, m ≤ B.card}) :
    (clusterPartitionEquiv m P : SimpleGraph V) = clusterGraph P.1 :=
  rfl

@[simp]
theorem clusterGraph_clusterPartitionEquiv_symm {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (G : {G : SimpleGraph V // IsClusterGraph G m}) :
    clusterGraph ((clusterPartitionEquiv m).symm G).1 = G.1 :=
  congrArg Subtype.val ((clusterPartitionEquiv m).apply_symm_apply G)

/-- The number of edges in `clusterGraph P` is the sum of `B.card.choose 2` over its parts. -/
theorem edgeFinset_card_clusterGraph {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    (clusterGraph P).edgeFinset.card = ∑ B ∈ P.parts, B.card.choose 2 := by
  have hedge : (clusterGraph P).edgeFinset =
      P.parts.biUnion fun B ↦ B.offDiag.image Sym2.mk.uncurry := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, clusterGraph_adj,
        mem_biUnion, mem_image, mem_offDiag, Prod.exists]
      constructor
      · rintro ⟨hne, heq⟩
        refine ⟨P.part u, P.part_mem.2 (mem_univ u), u, v, ?_, rfl⟩
        refine ⟨P.mem_part (mem_univ u), ?_, hne⟩
        rw [heq]
        exact P.mem_part (mem_univ v)
      · rintro ⟨B, hB, x, y, ⟨hx, hy, hxy⟩, hpair⟩
        change s(x, y) = s(u, v) at hpair
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, (P.part_eq_of_mem hB hx).trans (P.part_eq_of_mem hB hy).symm⟩
        · exact ⟨hxy.symm, (P.part_eq_of_mem hB hy).trans (P.part_eq_of_mem hB hx).symm⟩
  rw [hedge, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun B _ ↦ Sym2.card_image_offDiag B
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [mem_image, mem_offDiag, Prod.exists] at he₁ he₂
    obtain ⟨u₁, v₁, ⟨hu₁, _, _⟩, rfl⟩ := he₁
    obtain ⟨u₂, v₂, ⟨hu₂, hv₂, _⟩, hpair⟩ := he₂
    change s(u₂, v₂) = s(u₁, v₁) at hpair
    rw [Sym2.eq_iff] at hpair
    have hu₁B₂ : u₁ ∈ B₂ := by
      rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
    exact Finset.disjoint_left.1 (P.disjoint hB₁ hB₂ hne) hu₁ hu₁B₂

/-! ### Community code `C_{n,m}` (Definition 2.1) -/

/-- The community code `C_{n,m}` in `Fin (n.choose 2) → ZMod 2`, consisting of upper-half
adjacency vectors of `m`-cluster graphs on `n` vertices. -/
noncomputable def communityCode (n m : ℕ) : Set (Fin (n.choose 2) → ZMod 2) :=
  {w | IsClusterGraph ((graphUpperEquiv n).symm w) m}

theorem communityCode_def (n m : ℕ) :
    communityCode n m = {w | IsClusterGraph ((graphUpperEquiv n).symm w) m} :=
  rfl

@[simp]
theorem mem_communityCode_iff (n m : ℕ) (w : Fin (n.choose 2) → ZMod 2) :
    w ∈ communityCode n m ↔ IsClusterGraph ((graphUpperEquiv n).symm w) m :=
  Iff.rfl

/-- The community code `C_{n,m}` as a finite subset of `Fin (n.choose 2) → ZMod 2`. -/
noncomputable def communityCodeFinset (n m : ℕ) : Finset (Fin (n.choose 2) → ZMod 2) := by
  classical
  exact Finset.univ.filter fun w ↦ w ∈ communityCode n m

@[simp]
theorem coe_communityCodeFinset (n m : ℕ) :
    (communityCodeFinset n m : Set (Fin (n.choose 2) → ZMod 2)) = communityCode n m := by
  classical
  ext w
  simp [communityCodeFinset]

@[simp]
theorem mem_communityCodeFinset (n m : ℕ) (w : Fin (n.choose 2) → ZMod 2) :
    w ∈ communityCodeFinset n m ↔ w ∈ communityCode n m := by
  rw [← Finset.mem_coe, coe_communityCodeFinset]

/-- The community code `C_{n,m}` is finite. -/
theorem communityCode_finite (n m : ℕ) : (communityCode n m).Finite :=
  Set.toFinite _

/-- The cardinality of `C_{n,m}` equals the number of partitions of `Fin n` into parts of
cardinality at least `m`. -/
theorem communityCodeFinset_card_eq_card_finpartition (n m : ℕ) :
    (communityCodeFinset n m).card =
      #{P : Finpartition (Finset.univ : Finset (Fin n)) | ∀ B ∈ P.parts, m ≤ B.card} := by
  rw [← Fintype.card_coe, ← Fintype.card_subtype]
  have e₁ : (communityCodeFinset n m : Type) ≃
      {G : SimpleGraph (Fin n) // IsClusterGraph G m} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨(graphUpperEquiv n).symm w, (mem_communityCodeFinset n m w).1 hw⟩
      invFun := fun ⟨G, hG⟩ ↦
        ⟨graphUpperEquiv n G, (mem_communityCodeFinset n m _).2 (by simpa using hG)⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext ((graphUpperEquiv n).apply_symm_apply w)
      right_inv := fun ⟨G, _⟩ ↦ Subtype.ext ((graphUpperEquiv n).symm_apply_apply G) }
  exact Fintype.card_congr (e₁.trans (clusterPartitionEquiv m).symm)

/-- The all-ones word (representing the complete graph `K_n`) belongs to `C_{n,m}` whenever
`m ≤ n`. -/
theorem one_mem_communityCode {n m : ℕ} (hm : m ≤ n) :
    (1 : Fin (n.choose 2) → ZMod 2) ∈ communityCode n m := by
  rw [mem_communityCode_iff, ← graphUpperEquiv_top n, Equiv.symm_apply_apply]
  refine ⟨⊤, fun B hB ↦ ?_, fun u v ↦ ?_⟩
  · by_cases hn : (Finset.univ : Finset (Fin n)) = ⊥
    · exact False.elim ((⊤ : Finpartition (Finset.univ : Finset (Fin n))).ne_bot hB
        (le_bot_iff.1 (((⊤ : Finpartition _).le hB).trans_eq hn)))
    · have hmem := Finpartition.parts_top_subset (Finset.univ : Finset (Fin n)) hB
      rw [Finset.mem_singleton.1 hmem, Finset.card_univ, Fintype.card_fin]
      exact hm
  · simp only [SimpleGraph.top_adj]
    refine ⟨fun hne ↦ ⟨hne, ?_⟩, fun h ↦ h.1⟩
    have hmemu := Finpartition.parts_top_subset _
      ((⊤ : Finpartition (Finset.univ : Finset (Fin n))).part_mem.2 (mem_univ u))
    have hmemv := Finpartition.parts_top_subset _
      ((⊤ : Finpartition (Finset.univ : Finset (Fin n))).part_mem.2 (mem_univ v))
    rw [Finset.mem_singleton.1 hmemu, Finset.mem_singleton.1 hmemv]

/-- The community code `C_{n,m}` is nonempty whenever `m ≤ n`. -/
theorem communityCode_nonempty {n m : ℕ} (hm : m ≤ n) : (communityCode n m).Nonempty :=
  ⟨1, one_mem_communityCode hm⟩

/-- Increasing the minimum clique size shrinks the community code `C_{n,m}`. -/
theorem communityCode_antitone (n : ℕ) : Antitone (communityCode n) := by
  intro m₁ m₂ hm w ⟨P, hP, hadj⟩
  exact ⟨P, fun B hB ↦ hm.trans (hP B hB), hadj⟩

/-- When `1 ≤ m` and `2 * m ≤ n`, `C_{n,m}` contains at least two distinct codewords. -/
theorem communityCode_nontrivial {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    (communityCode n m).Nontrivial := by
  refine ⟨1, one_mem_communityCode (by omega), ?_⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  let B : Finset (Fin n) := Finset.univ \ A
  have hAcard : A.card = m := by
    have hinj : Injective (Fin.castLE (by omega : m ≤ n)) := Fin.castLE_injective _
    have himg : A = Finset.univ.image (Fin.castLE (by omega : m ≤ n)) := by
      ext i
      simp only [A, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hAcard]
  have hAne : A ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, hAcard]
    exact hm
  have hBne : B ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, hBcard]
    omega
  let P : Finpartition (Finset.univ : Finset (Fin n)) :=
    (Finpartition.indiscrete hAne).extend hBne disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (subset_univ A))
  refine ⟨graphUpperEquiv n (clusterGraph P), ?_, ?_⟩
  · rw [mem_communityCode_iff, Equiv.symm_apply_apply]
    refine isClusterGraph_clusterGraph fun C hC ↦ ?_
    simp only [P, Finpartition.extend_parts, Finpartition.indiscrete_parts, mem_insert,
      mem_singleton] at hC
    rcases hC with rfl | rfl <;> omega
  · intro h1
    rw [← graphUpperEquiv_top n] at h1
    have htop : clusterGraph P = ⊤ := (graphUpperEquiv n).injective h1.symm
    let v0 : Fin n := ⟨0, by omega⟩
    let vm : Fin n := ⟨m, by omega⟩
    have hv0A : v0 ∈ A := by
      simp only [A, mem_filter, mem_univ, true_and, v0]
      exact hm
    have hvmB : vm ∈ B := by simp [B, A, vm]
    have hPA : P.part v0 = A := P.part_eq_of_mem (by simp [P]) hv0A
    have hPB : P.part vm = B := P.part_eq_of_mem (by simp [P]) hvmB
    have hadj : (clusterGraph P).Adj v0 vm := by
      rw [htop, SimpleGraph.top_adj]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [v0, vm] at hval
      omega
    rw [clusterGraph_adj, hPA, hPB] at hadj
    exact Finset.disjoint_left.1 disjoint_sdiff_self_right hv0A (hadj.2 ▸ hv0A)

/-- When `1 ≤ m ≤ n < 2 * m`, the complete graph is the unique `m`-cluster graph, so
`C_{n,m} = {1}`. -/
theorem communityCode_eq_singleton_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n < 2 * m) :
    communityCode n m = {1} := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨P, hP, hadj⟩ := hw
    have hpart_le : P.parts.card ≤ 1 := by
      by_contra hgt
      rw [not_le, Finset.one_lt_card] at hgt
      obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := hgt
      have hdisj : Disjoint B₁ B₂ := P.disjoint hB₁ hB₂ hne
      have hsum : 2 * m ≤ (B₁ ∪ B₂).card := by
        rw [Finset.card_union_of_disjoint hdisj]
        have h1 := hP B₁ hB₁
        have h2 := hP B₂ hB₂
        omega
      have hle := Finset.card_le_univ (B₁ ∪ B₂)
      rw [Fintype.card_fin] at hle
      omega
    have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
      rw [bot_eq_empty, ← Finset.nonempty_iff_ne_empty, Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.1 (lt_of_lt_of_le hm hmn)
    have hpart_pos : 1 ≤ P.parts.card := Finset.card_pos.2 (P.parts_nonempty huniv_ne)
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 (le_antisymm hpart_le hpart_pos)
    have hBuniv : B = Finset.univ := by
      have hsup := P.sup_parts
      rw [hB, Finset.sup_singleton, id_eq] at hsup
      exact hsup
    have htop : (graphUpperEquiv n).symm w = ⊤ := by
      ext u v
      rw [hadj u v, SimpleGraph.top_adj]
      have hu : P.part u = Finset.univ := by
        have := P.part_mem.2 (mem_univ u)
        rw [hB, mem_singleton] at this
        exact this.trans hBuniv
      have hv : P.part v = Finset.univ := by
        have := P.part_mem.2 (mem_univ v)
        rw [hB, mem_singleton] at this
        exact this.trans hBuniv
      simp [hu, hv]
    rw [Set.mem_singleton_iff]
    apply (graphUpperEquiv n).symm.injective
    rw [htop, ← graphUpperEquiv_top n, Equiv.symm_apply_apply]
  · rw [Set.mem_singleton_iff.1 hw]
    exact one_mem_communityCode hmn

/-! ### Example 2.2 and Figure 1 (`C_41.tex`) -/

/-- Among cluster graphs on `n` vertices, having minimum clique size at least `2` is equivalent
to having no isolated vertices. -/
theorem mem_communityCode_two_iff_no_isolated {n : ℕ} {w : Fin (n.choose 2) → ZMod 2}
    (hw : w ∈ communityCode n 1) :
    w ∈ communityCode n 2 ↔ ∀ v : Fin n, ∃ u : Fin n, ((graphUpperEquiv n).symm w).Adj v u := by
  classical
  set G := (graphUpperEquiv n).symm w
  rw [mem_communityCode_iff, isClusterGraph_iff_isP3Free] at hw ⊢
  constructor
  · intro ⟨_, hdeg⟩ v
    have h2 := hdeg v
    by_contra hno
    push Not at hno
    have hsub : ({u : Fin n | u = v ∨ G.Adj v u} : Finset (Fin n)) = {v} := by
      ext u
      simp [hno u]
    rw [hsub, Finset.card_singleton] at h2
    omega
  · intro hnoiso
    refine ⟨hw.1, fun v ↦ ?_⟩
    obtain ⟨u, huv⟩ := hnoiso v
    have hsub : ({v, u} : Finset (Fin n)) ⊆
        Finset.univ.filter fun x : Fin n ↦ x = v ∨ G.Adj v x := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter]
      refine ⟨mem_univ x, ?_⟩
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr huv
    have hcard : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.ne
    exact le_trans hcard.ge (Finset.card_le_card hsub)

/-- Among codewords in `C_{4,1}`, membership in `C_{4,2}` is equivalent to having no isolated
vertices. -/
theorem mem_communityCode_four_two_iff_no_isolated {w : Fin (Nat.choose 4 2) → ZMod 2}
    (hw : w ∈ communityCode 4 1) :
    w ∈ communityCode 4 2 ↔ ∀ v : Fin 4, ∃ u : Fin 4, ((graphUpperEquiv 4).symm w).Adj v u :=
  mem_communityCode_two_iff_no_isolated hw

/-- The graph on `Fin 4` consisting of a triangle on `{v}ᶜ` and an isolated vertex `v`. -/
def triangleWithIsolated (v : Fin 4) : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

@[simp]
theorem triangleWithIsolated_adj (v x y : Fin 4) :
    (triangleWithIsolated v).Adj x y ↔ x ≠ y ∧ x ≠ v ∧ y ≠ v :=
  Iff.rfl

/-- The `K₄` family of cluster graphs on `Fin 4` (1 graph, 6 edges). -/
def completeGraph4Family : Set (SimpleGraph (Fin 4)) :=
  {⊤}

/-- The `2K₂` family of cluster graphs on `Fin 4` consisting of two disjoint edges
(3 graphs, 2 edges each). -/
def twoDisjointEdges4Family : Set (SimpleGraph (Fin 4)) :=
  {SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3,
    SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3,
    SimpleGraph.edge 0 3 ⊔ SimpleGraph.edge 1 2}

/-- The `K₃ ⊔ K₁` family of cluster graphs on `Fin 4` consisting of a triangle and an isolated
vertex (4 graphs, 3 edges each). -/
def triangleIsolated4Family : Set (SimpleGraph (Fin 4)) :=
  Set.range triangleWithIsolated

/-- The `K₂ ⊔ K̄₂` family of cluster graphs on `Fin 4` consisting of a single edge and two
isolated vertices (6 graphs, 1 edge each). -/
def singleEdge4Family : Set (SimpleGraph (Fin 4)) :=
  Set.range fun p : UpperTriIndex 4 ↦ SimpleGraph.edge p.1.1 p.1.2

/-- The `K̄₄` family of cluster graphs on `Fin 4` consisting of the empty graph
(1 graph, 0 edges). -/
def emptyGraph4Family : Set (SimpleGraph (Fin 4)) :=
  {⊥}

private lemma exists_ne_pair_fin4 (a b : Fin 4) : ∃ u : Fin 4, u ≠ a ∧ u ≠ b := by
  have hpos : 0 < (Finset.univ \ ({a, b} : Finset (Fin 4))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hu
  exact ⟨u, hu.2.1, hu.2.2⟩

private lemma triangleWithIsolated_injective : Injective triangleWithIsolated := by
  intro v₁ v₂ h
  by_contra hne
  obtain ⟨u, hu1, hu2⟩ := exists_ne_pair_fin4 v₁ v₂
  have hadj2 : (triangleWithIsolated v₂).Adj v₁ u := ⟨hu1.symm, hne, hu2⟩
  rw [← h] at hadj2
  exact hadj2.2.1 rfl

private lemma singleEdge_injective :
    Injective fun p : UpperTriIndex 4 ↦ SimpleGraph.edge p.1.1 p.1.2 := by
  intro p q h
  dsimp only at h
  have hadj : (SimpleGraph.edge q.1.1 q.1.2).Adj p.1.1 p.1.2 := by
    rw [← h, SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, p.2.ne⟩
  rw [SimpleGraph.edge_adj] at hadj
  rcases hadj.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exfalso
    have hp := p.2
    rw [h1, h2] at hp
    exact lt_asymm hp q.2

theorem completeGraph4Family_ncard : completeGraph4Family.ncard = 1 := by
  simp [completeGraph4Family]

theorem emptyGraph4Family_ncard : emptyGraph4Family.ncard = 1 := by
  simp [emptyGraph4Family]

theorem triangleIsolated4Family_ncard : triangleIsolated4Family.ncard = 4 := by
  rw [triangleIsolated4Family, Set.ncard_range_of_injective triangleWithIsolated_injective,
    Nat.card_fin]

theorem singleEdge4Family_ncard : singleEdge4Family.ncard = 6 := by
  rw [singleEdge4Family, Set.ncard_range_of_injective singleEdge_injective,
    Nat.card_eq_fintype_card, card_upperTriIndex 4]
  decide

theorem twoDisjointEdges4Family_ncard : twoDisjointEdges4Family.ncard = 3 := by
  let G₁ : SimpleGraph (Fin 4) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3
  let G₂ : SimpleGraph (Fin 4) := SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3
  let G₃ : SimpleGraph (Fin 4) := SimpleGraph.edge 0 3 ⊔ SimpleGraph.edge 1 2
  have h12 : G₁ ≠ G₂ := fun h ↦ by
    have h01 : G₂.Adj 0 1 := h ▸ (by simp [G₁, SimpleGraph.edge_adj])
    simp [G₂, SimpleGraph.edge_adj] at h01
  have h13 : G₁ ≠ G₃ := fun h ↦ by
    have h01 : G₃.Adj 0 1 := h ▸ (by simp [G₁, SimpleGraph.edge_adj])
    simp [G₃, SimpleGraph.edge_adj] at h01
  have h23 : G₂ ≠ G₃ := fun h ↦ by
    have h02 : G₃.Adj 0 2 := h ▸ (by simp [G₂, SimpleGraph.edge_adj])
    simp [G₃, SimpleGraph.edge_adj] at h02
  change ({G₁, G₂, G₃} : Set (SimpleGraph (Fin 4))).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]

private lemma partition_pair_of_two_disjoint (A C : Finset (Fin 4))
    (hdisj : Disjoint A C) (hunion : A ∪ C = Finset.univ) (hAne : A ≠ ∅) (hCne : C ≠ ∅) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      P.parts = {A, C} ∧
      ∀ x y : Fin 4, (clusterGraph P).Adj x y ↔ x ≠ y ∧ (x ∈ A ↔ y ∈ A) := by
  let P : Finpartition (Finset.univ : Finset (Fin 4)) :=
    (Finpartition.indiscrete hAne).extend hCne hdisj hunion
  refine ⟨P, by simp [P, Finset.pair_comm], fun x y ↦ ?_⟩
  rw [clusterGraph_adj]
  have hpart : ∀ z : Fin 4, P.part z = if z ∈ A then A else C := fun z ↦ by
    split_ifs with hzA
    · exact P.part_eq_of_mem (by simp [P]) hzA
    · have hzC : z ∈ C := by
        have := hunion ▸ mem_univ z
        exact (mem_union.1 this).resolve_left hzA
      exact P.part_eq_of_mem (by simp [P]) hzC
  have hACne : A ≠ C := fun h ↦ by
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hAne
    exact Finset.disjoint_left.1 hdisj ha (h ▸ ha)
  rw [hpart x, hpart y]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, hACne, hACne.symm]

private lemma twoDisjointEdges_has_partition {G : SimpleGraph (Fin 4)}
    (hG : G ∈ twoDisjointEdges4Family) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      (∀ B ∈ P.parts, B.card = 2) ∧ clusterGraph P = G := by
  have mkP : ∀ i : Fin 4, i ≠ 0 →
      ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
        (∀ B ∈ P.parts, B.card = 2) ∧
        ∀ x y : Fin 4, (clusterGraph P).Adj x y ↔
          x ≠ y ∧ (x ∈ ({0, i} : Finset (Fin 4)) ↔ y ∈ ({0, i} : Finset (Fin 4))) := by
    intro i hi
    let A : Finset (Fin 4) := {0, i}
    let C : Finset (Fin 4) := Finset.univ \ A
    have hAc : A.card = 2 := Finset.card_pair hi.symm
    have hCc : C.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hAc]
    obtain ⟨P, hparts, hadj⟩ := partition_pair_of_two_disjoint A C disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (subset_univ A)) (by simp [A])
      (by rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, hCc]; omega)
    refine ⟨P, fun B hB ↦ ?_, hadj⟩
    rw [hparts, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl <;> assumption
  rcases hG with rfl | rfl | rfl
  · obtain ⟨P, hP, hadj⟩ := mkP 1 (by decide)
    refine ⟨P, hP, SimpleGraph.ext (funext₂ fun x y ↦ propext ?_)⟩
    rw [hadj x y]
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.edge_adj]
  · obtain ⟨P, hP, hadj⟩ := mkP 2 (by decide)
    refine ⟨P, hP, SimpleGraph.ext (funext₂ fun x y ↦ propext ?_)⟩
    rw [hadj x y]
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.edge_adj]
  · obtain ⟨P, hP, hadj⟩ := mkP 3 (by decide)
    refine ⟨P, hP, SimpleGraph.ext (funext₂ fun x y ↦ propext ?_)⟩
    rw [hadj x y]
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.edge_adj]

private lemma triangleWithIsolated_has_partition (v : Fin 4) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      P.parts = {{v}, Finset.univ \ {v}} ∧ clusterGraph P = triangleWithIsolated v := by
  have hCc : (Finset.univ \ {v} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  obtain ⟨P, hparts, hadj⟩ := partition_pair_of_two_disjoint {v} (Finset.univ \ {v})
    disjoint_sdiff_self_right (sup_sdiff_cancel_right (subset_univ _)) (by simp)
    (by rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, hCc]; omega)
  refine ⟨P, hparts, ?_⟩
  ext x y
  rw [hadj x y, triangleWithIsolated_adj]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hxy, heq⟩
    refine ⟨hxy, fun hxv ↦ ?_, fun hyv ↦ ?_⟩
    · exact hxy (hxv.trans (heq.1 hxv).symm)
    · exact hxy ((heq.2 hyv).trans hyv.symm)
  · rintro ⟨hxy, hxv, hyv⟩
    exact ⟨hxy, fun h ↦ (hxv h).elim, fun h ↦ (hyv h).elim⟩

private lemma card_edgeFinset_mem_family {G : SimpleGraph (Fin 4)} [Fintype G.edgeSet] :
    (G ∈ completeGraph4Family → G.edgeFinset.card = 6) ∧
    (G ∈ twoDisjointEdges4Family → G.edgeFinset.card = 2) ∧
    (G ∈ triangleIsolated4Family → G.edgeFinset.card = 3) ∧
    (G ∈ singleEdge4Family → G.edgeFinset.card = 1) ∧
    (G ∈ emptyGraph4Family → G.edgeFinset.card = 0) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · change G = ⊤ at h
    subst h
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 4)
    rw [Fintype.card_fin]
    rfl
  · obtain ⟨P, hP, rfl⟩ := twoDisjointEdges_has_partition h
    convert edgeFinset_card_clusterGraph P
    have hsum : ∑ B ∈ P.parts, B.card.choose 2 = ∑ B ∈ P.parts, 1 :=
      Finset.sum_congr rfl fun B hB ↦ by rw [hP B hB]; rfl
    have hpc : P.parts.card = 2 := by
      have hs := P.sum_card_parts
      rw [Finset.sum_congr rfl hP, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_fin] at hs
      omega
    rw [hsum, Finset.sum_const, smul_eq_mul, hpc]
  · obtain ⟨v, rfl⟩ := h
    obtain ⟨P, hparts, hPG⟩ := triangleWithIsolated_has_partition v
    have hcard_eq :
        (triangleWithIsolated v).edgeFinset.card = (clusterGraph P).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hPG]
    rw [hcard_eq, edgeFinset_card_clusterGraph P]
    have hne : ({v} : Finset (Fin 4)) ≠ Finset.univ \ {v} := fun heq ↦ by
      have : v ∈ Finset.univ \ ({v} : Finset (Fin 4)) := heq ▸ mem_singleton_self v
      simp at this
    rw [hparts, Finset.sum_pair hne, Finset.card_singleton,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
    rfl
  · obtain ⟨p, rfl⟩ := h
    rw [SimpleGraph.edgeFinset_card, ← Set.toFinset_card]
    have hset : (SimpleGraph.edge p.1.1 p.1.2).edgeSet = {s(p.1.1, p.1.2)} :=
      SimpleGraph.edgeSet_edge_of_ne p.2.ne
    simp [hset]
  · change G = ⊥ at h
    subst h
    simp

private lemma isClusterGraph_four_one_of_twoDisjointEdges {G : SimpleGraph (Fin 4)}
    (hG : G ∈ twoDisjointEdges4Family) : IsClusterGraph G 1 := by
  obtain ⟨P, hP, rfl⟩ := twoDisjointEdges_has_partition hG
  exact isClusterGraph_clusterGraph fun B hB ↦ by rw [hP B hB]; omega

private lemma clusterGraph_fin4_two_parts_one_three
    (P : Finpartition (Finset.univ : Finset (Fin 4)))
    (A : Finset (Fin 4)) (hA : A ∈ P.parts) (hA1 : A.card = 1) (hcard : P.parts.card = 2) :
    clusterGraph P ∈ triangleIsolated4Family := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hA1
  have her : (P.parts.erase {v}).card = 1 := by
    rw [Finset.card_erase_of_mem hA, hcard]
  obtain ⟨C, hC⟩ := Finset.card_eq_one.1 her
  have hPv : P.part v = {v} := P.part_eq_of_mem hA (mem_singleton_self v)
  refine ⟨v, Eq.symm ?_⟩
  ext x y
  rw [clusterGraph_adj, triangleWithIsolated_adj]
  have hx_iff : ∀ z : Fin 4, P.part z = {v} ↔ z = v := fun z ↦ by
    rw [← hPv, ← P.mem_part_iff_part_eq_part (mem_univ z) (mem_univ v), hPv, mem_singleton]
  have hother : ∀ z₁ z₂ : Fin 4, z₁ ≠ v → z₂ ≠ v → P.part z₁ = P.part z₂ := fun z₁ z₂ hz1 hz2 ↦ by
    have hz₁m : P.part z₁ ∈ P.parts.erase {v} :=
      Finset.mem_erase.2 ⟨(hx_iff z₁).not.2 hz1, P.part_mem.2 (mem_univ z₁)⟩
    have hz₂m : P.part z₂ ∈ P.parts.erase {v} :=
      Finset.mem_erase.2 ⟨(hx_iff z₂).not.2 hz2, P.part_mem.2 (mem_univ z₂)⟩
    rw [hC, mem_singleton] at hz₁m hz₂m
    exact hz₁m.trans hz₂m.symm
  constructor
  · rintro ⟨hxy, heq⟩
    refine ⟨hxy, fun hxv ↦ ?_, fun hyv ↦ ?_⟩
    · exact hxy (hxv.trans ((hx_iff y).1 (by rw [← heq, hxv, hPv])).symm)
    · exact hxy (((hx_iff x).1 (by rw [heq, hyv, hPv])).trans hyv.symm)
  · rintro ⟨hxy, hxv, hyv⟩
    exact ⟨hxy, hother x y hxv hyv⟩

private lemma clusterGraph_fin4_two_parts_two_two (P : Finpartition (Finset.univ : Finset (Fin 4)))
    (B₁ B₂ : Finset (Fin 4)) (hparts : P.parts = {B₁, B₂})
    (hc₁ : B₁.card = 2) (hc₂ : B₂.card = 2) :
    clusterGraph P ∈ twoDisjointEdges4Family := by
  have hdisj : Disjoint B₁ B₂ := P.disjoint (by simp [hparts]) (by simp [hparts]) (by
    intro heq
    have hsum := P.sum_card_parts
    rw [hparts, heq, Finset.pair_eq_singleton, Finset.sum_singleton, hc₂] at hsum
    simp at hsum)
  have hunion : B₁ ∪ B₂ = Finset.univ := by
    have := P.biUnion_parts
    rw [hparts] at this
    simpa using this
  suffices h : ∀ A C : Finset (Fin 4), P.parts = {A, C} → A.card = 2 → C.card = 2 →
      Disjoint A C → A ∪ C = Finset.univ → (0 : Fin 4) ∈ A →
      clusterGraph P ∈ twoDisjointEdges4Family by
    rcases mem_union.1 (hunion ▸ mem_univ (0 : Fin 4)) with h0 | h0
    · exact h B₁ B₂ hparts hc₁ hc₂ hdisj hunion h0
    · exact h B₂ B₁ (by rw [hparts, Finset.pair_comm]) hc₂ hc₁ hdisj.symm
        (by rw [Finset.union_comm, hunion]) h0
  intro A C hPAC hAc hCc hACdisj hACunion h0A
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem h0A, hAc])
  have hAeq : A = {0, i} := by rw [← Finset.insert_erase h0A, hi]
  have hi0 : i ≠ 0 := by
    intro h0
    have : i ∈ A.erase 0 := by simp [hi]
    rw [h0] at this
    exact Finset.notMem_erase 0 A this
  have hCeq : C = Finset.univ \ A := by
    ext x
    rw [Finset.mem_sdiff]
    have hx := hACunion ▸ Finset.mem_univ x
    rw [Finset.mem_union] at hx
    exact ⟨fun hxC ↦ ⟨mem_univ x, Finset.disjoint_right.1 hACdisj hxC⟩,
      fun ⟨_, hxA⟩ ↦ hx.resolve_left hxA⟩
  have hpart_spec : ∀ x : Fin 4, P.part x = if x ∈ A then A else C := fun x ↦ by
    split_ifs with hxA
    · exact P.part_eq_of_mem (by simp [hPAC]) hxA
    · have hxC : x ∈ C := hCeq ▸ Finset.mem_sdiff.2 ⟨mem_univ x, hxA⟩
      exact P.part_eq_of_mem (by simp [hPAC]) hxC
  have hACne : A ≠ C := fun h ↦ Finset.disjoint_left.1 hACdisj h0A (h ▸ h0A)
  have hpart_iff : ∀ u v : Fin 4, P.part u = P.part v ↔ (u ∈ A ↔ v ∈ A) := fun u v ↦ by
    rw [hpart_spec u, hpart_spec v]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, hACne, hACne.symm]
  have hfin4 : ∀ G : SimpleGraph (Fin 4),
      (∀ u v : Fin 4, u ≠ v → ((u ∈ A ↔ v ∈ A) ↔ G.Adj u v)) → clusterGraph P = G := by
    intro G hG
    ext u v
    rw [clusterGraph_adj, hpart_iff]
    by_cases huv : u = v
    · simp [huv]
    · simp [huv, hG u v huv]
  fin_cases i
  · exact (hi0 rfl).elim
  · left
    refine hfin4 _ fun u v huv ↦ ?_
    rw [hAeq]
    have hdec : ∀ x y : Fin 4, x ≠ y →
        ((x ∈ ({0, 1} : Finset (Fin 4)) ↔ y ∈ ({0, 1} : Finset (Fin 4))) ↔
          (SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3).Adj x y) := by
      intro x y
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, mem_insert, mem_singleton]
      revert x y
      decide
    exact hdec u v huv
  · right; left
    refine hfin4 _ fun u v huv ↦ ?_
    rw [hAeq]
    have hdec : ∀ x y : Fin 4, x ≠ y →
        ((x ∈ ({0, 2} : Finset (Fin 4)) ↔ y ∈ ({0, 2} : Finset (Fin 4))) ↔
          (SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).Adj x y) := by
      intro x y
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, mem_insert, mem_singleton]
      revert x y
      decide
    exact hdec u v huv
  · right; right
    refine hfin4 _ fun u v huv ↦ ?_
    rw [hAeq]
    have hdec : ∀ x y : Fin 4, x ≠ y →
        ((x ∈ ({0, 3} : Finset (Fin 4)) ↔ y ∈ ({0, 3} : Finset (Fin 4))) ↔
          (SimpleGraph.edge 0 3 ⊔ SimpleGraph.edge 1 2).Adj x y) := by
      intro x y
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, mem_insert, mem_singleton]
      revert x y
      decide
    exact hdec u v huv

private lemma clusterGraph_fin4_three_parts (P : Finpartition (Finset.univ : Finset (Fin 4)))
    (hcard : P.parts.card = 3) : clusterGraph P ∈ singleEdge4Family := by
  have hsum : ∑ B ∈ P.parts, B.card = 4 := by simpa using P.sum_card_parts
  have hge1 : ∀ B ∈ P.parts, 1 ≤ B.card := fun B hB ↦ Finset.card_pos.2 (P.nonempty_of_mem_parts hB)
  have hex : ∃ B₀ ∈ P.parts, 2 ≤ B₀.card := by
    by_contra hle1
    push Not at hle1
    have hall1 : ∀ B ∈ P.parts, B.card = 1 := fun B hB ↦
      le_antisymm (Nat.lt_succ_iff.1 (hle1 B hB)) (hge1 B hB)
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, hcard] at hsum
    omega
  obtain ⟨B₀, hB₀, h2⟩ := hex
  have herase : (P.parts.erase B₀).card = 2 := by rw [Finset.card_erase_of_mem hB₀, hcard]
  obtain ⟨B₁, B₂, hB12, hparts_er⟩ := Finset.card_eq_two.1 herase
  have hB₁ : B₁ ∈ P.parts :=
    Finset.mem_of_mem_erase (hparts_er ▸ Finset.mem_insert_self B₁ {B₂})
  have hB₂ : B₂ ∈ P.parts :=
    Finset.mem_of_mem_erase (hparts_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂))
  have hsum_er : B₀.card + (B₁.card + B₂.card) = 4 := by
    rw [← Finset.add_sum_erase P.parts Finset.card hB₀, hparts_er, Finset.sum_pair hB12] at hsum
    exact hsum
  have hc1 := hge1 B₁ hB₁
  have hc2 := hge1 B₂ hB₂
  have hB₀card : B₀.card = 2 := by omega
  have hother1 : ∀ B ∈ P.parts, B ≠ B₀ → B.card = 1 := fun B hB hne ↦ by
    have hmem : B ∈ P.parts.erase B₀ := Finset.mem_erase.2 ⟨hne, hB⟩
    rw [hparts_er, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hB₀card
  have hsub : ∀ x y : Fin 4, (clusterGraph P).Adj x y ↔ (SimpleGraph.edge a b).Adj x y := by
    intro x y
    rw [clusterGraph_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨hxy, heq⟩
      refine ⟨?_, hxy⟩
      have h2card : 2 ≤ (P.part x).card := by
        refine Finset.one_lt_card.2 ⟨x, P.mem_part (mem_univ x), y, ?_, hxy⟩
        rwa [P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x), eq_comm]
      have hPxB : P.part x = {a, b} := by
        by_contra hne
        have := hother1 _ (P.part_mem.2 (mem_univ x)) hne
        omega
      have hxab : x ∈ ({a, b} : Finset (Fin 4)) := hPxB ▸ P.mem_part (mem_univ x)
      have hyab : y ∈ ({a, b} : Finset (Fin 4)) := hPxB ▸ (heq ▸ P.mem_part (mem_univ y))
      simp only [mem_insert, mem_singleton] at hxab hyab
      rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    · rintro ⟨hpair, hxy⟩
      refine ⟨hxy, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact (P.part_eq_of_mem hB₀ (by simp)).trans (P.part_eq_of_mem hB₀ (by simp)).symm
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact ⟨⟨(a, b), hlt⟩, SimpleGraph.ext (funext₂ fun x y ↦ propext (hsub x y).symm)⟩
  · exact (hab heq).elim
  · refine ⟨⟨(b, a), hgt⟩, SimpleGraph.ext (funext₂ fun x y ↦ propext ?_)⟩
    dsimp only
    rw [SimpleGraph.edge_comm]
    exact (hsub x y).symm

/-- Complete classification of `1`-cluster graphs on `Fin 4` into the five families displayed
in Figure 1 (`C_41.tex`). -/
theorem isClusterGraph_four_one_iff (G : SimpleGraph (Fin 4)) :
    IsClusterGraph G 1 ↔
      G ∈ completeGraph4Family ∨
      G ∈ twoDisjointEdges4Family ∨
      G ∈ triangleIsolated4Family ∨
      G ∈ singleEdge4Family ∨
      G ∈ emptyGraph4Family := by
  classical
  constructor
  · rintro hw
    obtain ⟨P, _, rfl⟩ := (isClusterGraph_iff G 1).1 hw
    have huniv_ne : (Finset.univ : Finset (Fin 4)) ≠ ⊥ := by
      simp [Finset.univ_nonempty.ne_empty]
    have hpos : 1 ≤ P.parts.card := Finset.card_pos.2 (P.parts_nonempty huniv_ne)
    have hle : P.parts.card ≤ 4 := by simpa using P.card_parts_le_card
    have hsum : ∑ B ∈ P.parts, B.card = 4 := by simpa using P.sum_card_parts
    have hge1 : ∀ B ∈ P.parts, 1 ≤ B.card := fun B hB ↦
      Finset.card_pos.2 (P.nonempty_of_mem_parts hB)
    rcases (by omega : P.parts.card = 1 ∨ P.parts.card = 2 ∨ P.parts.card = 3 ∨ P.parts.card = 4)
      with hcard | hcard | hcard | hcard
    · left
      obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hcard
      rw [completeGraph4Family, Set.mem_singleton_iff]
      ext u v
      have hu : P.part u = B := by simpa [hB] using P.part_mem.2 (mem_univ u)
      have hv : P.part v = B := by simpa [hB] using P.part_mem.2 (mem_univ v)
      simp [clusterGraph_adj, hu, hv]
    · obtain ⟨B₁, B₂, hne, hparts⟩ := Finset.card_eq_two.1 hcard
      rw [hparts, Finset.sum_pair hne] at hsum
      have hc1 : 1 ≤ B₁.card := hge1 B₁ (by simp [hparts])
      have hc2 : 1 ≤ B₂.card := hge1 B₂ (by simp [hparts])
      rcases (by omega : (B₁.card = 1 ∧ B₂.card = 3) ∨ (B₁.card = 3 ∧ B₂.card = 1) ∨
          (B₁.card = 2 ∧ B₂.card = 2)) with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h2a, h2b⟩
      · exact Or.inr (Or.inr (Or.inl (clusterGraph_fin4_two_parts_one_three P B₁
          (by simp [hparts]) h1 hcard)))
      · exact Or.inr (Or.inr (Or.inl (clusterGraph_fin4_two_parts_one_three P B₂
          (by simp [hparts]) h1 hcard)))
      · exact Or.inr (Or.inl (clusterGraph_fin4_two_parts_two_two P B₁ B₂ hparts h2a h2b))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (clusterGraph_fin4_three_parts P hcard))))
    · right; right; right; right
      have hall1 : ∀ B ∈ P.parts, B.card = 1 := fun B hB ↦ by
        by_contra hne
        have h2 : 2 ≤ B.card := by have := hge1 B hB; omega
        have herase : (P.parts.erase B).card = 3 := by rw [Finset.card_erase_of_mem hB, hcard]
        have hsum_er : ∑ C ∈ P.parts.erase B, C.card ≥ 3 := by
          calc
            3 = ∑ _ ∈ P.parts.erase B, 1 := by simp [herase]
            _ ≤ ∑ C ∈ P.parts.erase B, C.card :=
              Finset.sum_le_sum fun C hC ↦ hge1 C (Finset.mem_of_mem_erase hC)
        rw [← Finset.add_sum_erase P.parts Finset.card hB] at hsum
        omega
      rw [emptyGraph4Family, Set.mem_singleton_iff]
      ext u v
      simp only [clusterGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro huv heq
      have h2 : 2 ≤ (P.part u).card := by
        refine Finset.one_lt_card.2 ⟨u, P.mem_part (mem_univ u), v, ?_, huv⟩
        rwa [P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u), eq_comm]
      have h1 := hall1 _ (P.part_mem.2 (mem_univ u))
      omega
  · rintro (h | h | h | h | h)
    · change G = ⊤ at h
      have h1 := one_mem_communityCode (n := 4) (m := 1) (by omega)
      rw [mem_communityCode_iff, ← graphUpperEquiv_top 4, Equiv.symm_apply_apply] at h1
      rwa [h]
    · exact isClusterGraph_four_one_of_twoDisjointEdges h
    · obtain ⟨v, rfl⟩ := h
      rw [isClusterGraph_iff_isP3Free]
      refine ⟨fun x y z ⟨_, hx, _⟩ ⟨_, _, hz⟩ hxz ↦ ⟨hxz, hx, hz⟩,
        fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩
    · obtain ⟨p, rfl⟩ := h
      rw [isClusterGraph_iff_isP3Free]
      refine ⟨fun u v w huv hvw huw ↦ ?_, fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩
      rw [SimpleGraph.edge_adj] at huv hvw
      rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hvw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp_all
    · change G = ⊥ at h
      rw [h, isClusterGraph_iff_isP3Free]
      exact ⟨fun _ _ _ hadj ↦ False.elim hadj, fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩

/-- The `C_{4,2}` cluster graphs on `Fin 4` are precisely the `K₄` and `2K₂` families
(the dashed region in Figure 1 / `C_41.tex`). -/
theorem isClusterGraph_four_two_iff (G : SimpleGraph (Fin 4)) :
    IsClusterGraph G 2 ↔ G ∈ completeGraph4Family ∨ G ∈ twoDisjointEdges4Family := by
  classical
  constructor
  · intro hG
    have hG1 : IsClusterGraph G 1 := by
      obtain ⟨P, hP, hadj⟩ := hG
      exact ⟨P, fun B hB ↦ le_trans (by decide) (hP B hB), hadj⟩
    have hnoiso : ∀ v : Fin 4, ∃ u : Fin 4, G.Adj v u := by
      have hw := (mem_communityCode_four_two_iff_no_isolated
        ((mem_communityCode_iff 4 1 (graphUpperEquiv 4 G)).2 (by simpa using hG1))).1
        ((mem_communityCode_iff 4 2 (graphUpperEquiv 4 G)).2 (by simpa using hG))
      simpa using hw
    rcases (isClusterGraph_four_one_iff G).1 hG1 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨v, rfl⟩ := h
      obtain ⟨u, hadj⟩ := hnoiso v
      exact hadj.2.1 rfl
    · exfalso
      obtain ⟨p, rfl⟩ := h
      obtain ⟨v, hv1, hv2⟩ := exists_ne_pair_fin4 p.1.1 p.1.2
      obtain ⟨u, hadj⟩ := hnoiso v
      rw [SimpleGraph.edge_adj] at hadj
      rcases hadj.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv1 h1
      · exact hv2 h1
    · exfalso
      change G = ⊥ at h
      subst h
      obtain ⟨u, hadj⟩ := hnoiso 0
      exact hadj
  · rintro (h | h)
    · change G = ⊤ at h
      have h1 := one_mem_communityCode (n := 4) (m := 2) (by omega)
      rw [mem_communityCode_iff, ← graphUpperEquiv_top 4, Equiv.symm_apply_apply] at h1
      rwa [h]
    · obtain ⟨P, hP, rfl⟩ := twoDisjointEdges_has_partition h
      exact isClusterGraph_clusterGraph fun B hB ↦ (hP B hB).ge

/-- The size of the community code `C_{4,1}` is `15 = 1 + 3 + 4 + 6 + 1`. -/
theorem communityCodeFinset_four_one_card : (communityCodeFinset 4 1).card = 15 := by
  classical
  have hcode : communityCode 4 1 = graphUpperEquiv 4 ''
      (completeGraph4Family ∪ twoDisjointEdges4Family ∪ triangleIsolated4Family ∪
        singleEdge4Family ∪ emptyGraph4Family) := by
    ext w
    rw [mem_communityCode_iff, isClusterGraph_four_one_iff]
    constructor
    · intro hw
      refine ⟨(graphUpperEquiv 4).symm w, ?_, (graphUpperEquiv 4).apply_symm_apply w⟩
      simp only [Set.mem_union]
      tauto
    · rintro ⟨G, hG, rfl⟩
      rw [Equiv.symm_apply_apply]
      simp only [Set.mem_union] at hG
      tauto
  rw [← Set.ncard_coe_finset, coe_communityCodeFinset, hcode,
    Set.ncard_image_of_injective _ (graphUpperEquiv 4).injective]
  have hdisj : ∀ (S T : Set (SimpleGraph (Fin 4))) (kS kT : ℕ),
      (∀ G ∈ S, G.edgeFinset.card = kS) → (∀ G ∈ T, G.edgeFinset.card = kT) →
      kS ≠ kT → Disjoint S T := by
    intro S T kS kT hS hT hne
    rw [Set.disjoint_left]
    intro G hGS hGT
    exact hne ((hS G hGS).symm.trans (hT G hGT))
  have hcK4 : ∀ G ∈ completeGraph4Family, G.edgeFinset.card = 6 :=
    fun G hG ↦ (card_edgeFinset_mem_family (G := G)).1 hG
  have hc2K2 : ∀ G ∈ twoDisjointEdges4Family, G.edgeFinset.card = 2 :=
    fun G hG ↦ (card_edgeFinset_mem_family (G := G)).2.1 hG
  have hcK3 : ∀ G ∈ triangleIsolated4Family, G.edgeFinset.card = 3 :=
    fun G hG ↦ (card_edgeFinset_mem_family (G := G)).2.2.1 hG
  have hcK2 : ∀ G ∈ singleEdge4Family, G.edgeFinset.card = 1 :=
    fun G hG ↦ (card_edgeFinset_mem_family (G := G)).2.2.2.1 hG
  have hcK0 : ∀ G ∈ emptyGraph4Family, G.edgeFinset.card = 0 :=
    fun G hG ↦ (card_edgeFinset_mem_family (G := G)).2.2.2.2 hG
  have hd1 : Disjoint completeGraph4Family twoDisjointEdges4Family :=
    hdisj _ _ 6 2 hcK4 hc2K2 (by omega)
  have hd2 : Disjoint (completeGraph4Family ∪ twoDisjointEdges4Family) triangleIsolated4Family :=
    Disjoint.union_left (hdisj _ _ 6 3 hcK4 hcK3 (by omega)) (hdisj _ _ 2 3 hc2K2 hcK3 (by omega))
  have hd3 : Disjoint
      (completeGraph4Family ∪ twoDisjointEdges4Family ∪ triangleIsolated4Family)
      singleEdge4Family :=
    Disjoint.union_left (Disjoint.union_left (hdisj _ _ 6 1 hcK4 hcK2 (by omega))
      (hdisj _ _ 2 1 hc2K2 hcK2 (by omega))) (hdisj _ _ 3 1 hcK3 hcK2 (by omega))
  have hd4 : Disjoint
      (completeGraph4Family ∪ twoDisjointEdges4Family ∪ triangleIsolated4Family ∪
        singleEdge4Family) emptyGraph4Family :=
    Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (hdisj _ _ 6 0 hcK4 hcK0 (by omega)) (hdisj _ _ 2 0 hc2K2 hcK0 (by omega)))
      (hdisj _ _ 3 0 hcK3 hcK0 (by omega))) (hdisj _ _ 1 0 hcK2 hcK0 (by omega))
  rw [Set.ncard_union_eq hd4 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd3 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
    completeGraph4Family_ncard, twoDisjointEdges4Family_ncard,
    triangleIsolated4Family_ncard, singleEdge4Family_ncard, emptyGraph4Family_ncard]

/-- The size of the community code `C_{4,2}` is `4 = 1 + 3`. -/
theorem communityCodeFinset_four_two_card : (communityCodeFinset 4 2).card = 4 := by
  classical
  have hcode : communityCode 4 2 =
      graphUpperEquiv 4 '' (completeGraph4Family ∪ twoDisjointEdges4Family) := by
    ext w
    rw [mem_communityCode_iff, isClusterGraph_four_two_iff]
    constructor
    · intro hw
      refine ⟨(graphUpperEquiv 4).symm w, hw, (graphUpperEquiv 4).apply_symm_apply w⟩
    · rintro ⟨G, hG, rfl⟩
      rwa [Equiv.symm_apply_apply]
  have hd : Disjoint completeGraph4Family twoDisjointEdges4Family := by
    rw [Set.disjoint_left]
    intro G h1 h2
    have c1 := (card_edgeFinset_mem_family (G := G)).1 h1
    have c2 := (card_edgeFinset_mem_family (G := G)).2.1 h2
    omega
  rw [← Set.ncard_coe_finset, coe_communityCodeFinset, hcode,
    Set.ncard_image_of_injective _ (graphUpperEquiv 4).injective,
    Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    completeGraph4Family_ncard, twoDisjointEdges4Family_ncard]

end Papers.arxiv_2507_16583
