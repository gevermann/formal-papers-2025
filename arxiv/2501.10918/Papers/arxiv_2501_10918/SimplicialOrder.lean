module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Siyue Liu, R. Ravi,
   "A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs", arXiv:2501.10918,
   https://arxiv.org/abs/2501.10918, DOI: https://doi.org/10.1002/jgt.70076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Dicut
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.KChordal

/-!
# Arc-Reversal Symmetry, Simplicial Neighborhood Tournament Ordering, and Dicut Preservation

This module formalizes Section 2.1 and Section 2.2 of Cornuéjols, Liu, and Ravi,
*"Packing Dijoins in Weighted Chordal Digraphs"* (`arXiv:2501.10918`):

1. **Arc-reversal symmetry (`reverseWeight`, `hasEdmondsGilesProperty_reverse_iff`)**:
   reversing all arcs of a weighted digraph `(D, w)` preserves the minimum dicut weight
   `minDicutWeight`, compact dijoin packings, and `HasEdmondsGilesProperty`, justifying the
   w.l.o.g. orientation assumption $\sum_{i=1}^s u_i \le \sum_{i=s+1}^k u_i$ at a simplicial
   vertex $v$.
2. **Simplicial neighborhood tournament ordering and split index (`nbhdOrder`, `splitIndex`)**:
   in an acyclic digraph $D$ whose underlying graph is chordal, the neighborhood $N(v)$ of any
   simplicial vertex $v$ induces a transitive tournament $v_0 \to v_1 \to \dots \to v_{k-1}$, and
   there is a unique split index $s \in \{0, \dots, k\}$ such that $(v_i, v) \in A(D)$ for
   $i < s$ and $(v, v_i) \in A(D)$ for $s \le i$.
3. **Dicut preservation (`isDicutOf_deleteVertex_lift`, Lemma 3)**:
   every dicut $\delta^+_{D'}(U')$ of $D' = D - v$ is the restriction to $A(D')$ of a dicut of
   $D$ (specifically $\delta^+_D(U' \cup \{v\})$ when $U'$ contains some $v_i$ with $s \le i$, and
   $\delta^+_D(U')$ otherwise).
4. **Weight transfer and Northwest-corner acyclic $u'$-matching (`transferredIncWeight`,
   `matchingMult`, `transferWeight`, Theorem 4)**:
   constructs the transferred incident capacities $u'$, an explicit acyclic bipartite
   $u'$-matching $M$ via interval overlap (Northwest-corner rule) whose support has size at most
   $k - 1$, and the modified weights $w'$ on $D'$, proving that the minimum dicut weight under
   $w'$ is at least $\tau(D, w)$.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`fig:simplicial`): `nbhdOrder`, `splitIndex`, `adj_v_of_lt_splitIndex`,
    `v_adj_of_splitIndex_le`.
  - Lemma 3 (`lemma:dicut_preserve`): `isDicutOf_deleteVertex_lift`.
  - Section 2.2 (`eq:w'-matching`, `eq:new_weight`): `transferredIncWeight`, `matchingMult`,
    `matchingMult_support_card_le`, `transferWeight`.
  - Theorem 4 (`thm:weight_tau`): `le_minDicutWeight_transferWeight`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

/-! ### 1. Arc-Reversal Symmetry for Weighted Dicuts and Dijoin Packings -/

section ReverseSymmetry

variable {V : Type*}

/-- Reversed arc weight function `(x, y) ↦ w (y, x)`. -/
def reverseWeight (w : V × V → ℕ) (e : V × V) : ℕ :=
  w (e.2, e.1)

@[simp] theorem reverseWeight_apply (w : V × V → ℕ) (x y : V) :
    reverseWeight w (x, y) = w (y, x) := rfl

@[simp] theorem reverseWeight_reverseWeight (w : V × V → ℕ) :
    reverseWeight (reverseWeight w) = w := by
  ext ⟨x, y⟩
  rfl

/-- Reversing all arcs maps `D.reverse.outArcSet U` to `Prod.swap ⁻¹' D.outArcSet Uᶜ`. -/
theorem reverse_outArcSet_eq (D : Digraph V) (U : Set V) :
    D.reverse.outArcSet U = Prod.swap ⁻¹' D.outArcSet Uᶜ := by
  ext ⟨x, y⟩
  simp only [Digraph.outArcSet_def, Digraph.reverse_adj, Set.mem_ofPred_eq, Set.mem_preimage,
    Prod.swap_prod_mk, Set.mem_compl_iff]
  tauto

/-- Arc reversal preserves `Digraph.IsDijoin` via `Prod.swap`. -/
theorem isDijoin_reverse_iff (D : Digraph V) (J : Set (V × V)) :
    D.reverse.IsDijoin J ↔ D.IsDijoin (Prod.swap ⁻¹' J) := by
  rw [Digraph.isDijoin_iff, Digraph.isDijoin_iff]
  refine and_congr
    ⟨fun h ⟨x, y⟩ hxy ↦ h hxy, fun h ⟨x, y⟩ hxy ↦ h (show (y, x) ∈ Prod.swap ⁻¹' J from hxy)⟩
    ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · have hU' : D.reverse.IsDicutOf Uᶜ :=
      Digraph.isDicutOf_reverse_compl_iff.mpr (by simpa using hU)
    obtain ⟨⟨x, y⟩, hxyJ, hxyOut⟩ := h hU'
    refine ⟨(y, x), hxyJ, ?_⟩
    rw [reverse_outArcSet_eq, compl_compl] at hxyOut
    exact hxyOut
  · have hU' : D.IsDicutOf Uᶜ := Digraph.isDicutOf_reverse_compl_iff.mp (by simpa using hU)
    obtain ⟨⟨x, y⟩, hxyJ, hxyOut⟩ := h hU'
    refine ⟨(y, x), hxyJ, ?_⟩
    rw [reverse_outArcSet_eq]
    exact hxyOut

section FiniteReverse

variable [Fintype V]

/-- Reversing all arcs sends `D.reverse.dicutWeight (reverseWeight w) U` to
`D.dicutWeight w Uᶜ`. -/
theorem reverse_dicutWeight_eq (D : Digraph V) (w : V × V → ℕ) (U : Set V) :
    D.reverse.dicutWeight (reverseWeight w) U = D.dicutWeight w Uᶜ := by
  classical
  rw [Digraph.dicutWeight_eq_sum_outArcSet, Digraph.dicutWeight_eq_sum_outArcSet]
  refine Finset.sum_bij (fun e _ ↦ Prod.swap e) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_outArcSet_eq,
      Set.mem_preimage] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro ⟨x, y⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_outArcSet_eq,
      Set.mem_preimage]
    exact he
  · intro ⟨x, y⟩ _
    rfl

/-- Arc reversal preserves `Digraph.minDicutWeight`. -/
theorem reverse_minDicutWeight_eq (D : Digraph V) (w : V × V → ℕ) :
    D.reverse.minDicutWeight (reverseWeight w) = D.minDicutWeight w := by
  apply le_antisymm
  · rw [Digraph.le_minDicutWeight_iff]
    intro U hU
    have hU' : D.reverse.IsDicutOf Uᶜ :=
      Digraph.isDicutOf_reverse_compl_iff.mpr (by simpa using hU)
    have hle := Digraph.minDicutWeight_le_dicutWeight (w := reverseWeight w) hU'
    rwa [reverse_dicutWeight_eq, compl_compl] at hle
  · rw [Digraph.le_minDicutWeight_iff]
    intro U hU
    have hU' : D.IsDicutOf Uᶜ := Digraph.isDicutOf_reverse_compl_iff.mp (by simpa using hU)
    rw [reverse_dicutWeight_eq]
    exact Digraph.minDicutWeight_le_dicutWeight hU'

/-- Arc reversal preserves `Digraph.HasEdmondsGilesProperty`. -/
theorem hasEdmondsGilesProperty_reverse_iff (D : Digraph V) (w : V × V → ℕ) :
    D.reverse.HasEdmondsGilesProperty (reverseWeight w) ↔ D.HasEdmondsGilesProperty w := by
  suffices h : ∀ (D₀ : Digraph V) (w₀ : V × V → ℕ),
      D₀.HasEdmondsGilesProperty w₀ →
        D₀.reverse.HasEdmondsGilesProperty (reverseWeight w₀) by
    refine ⟨fun hr ↦ ?_, h D w⟩
    simpa [Digraph.reverse_reverse, reverseWeight_reverseWeight] using
      h D.reverse (reverseWeight w) hr
  intro D₀ w₀ hEG
  rw [Digraph.hasEdmondsGilesProperty_iff] at hEG ⊢
  intro k hk
  rw [reverse_minDicutWeight_eq] at hk
  obtain ⟨J, hJ⟩ := hEG k hk
  refine ⟨fun i ↦ Prod.swap ⁻¹' J i, fun i ↦ ?_, fun ⟨x, y⟩ hxy ↦ ?_⟩
  · rw [isDijoin_reverse_iff]
    simpa [Set.preimage_preimage] using hJ.1 i
  · have hset : {i : Fin k | (x, y) ∈ Prod.swap ⁻¹' J i} = {i : Fin k | (y, x) ∈ J i} := by
      ext i
      simp
    rw [hset]
    exact hJ.2 (y, x) hxy

end FiniteReverse

end ReverseSymmetry

/-! ### 2. Vertex Deletion, Neighborhood Tournament Ordering, and Split Index -/

section VertexDeletion

variable {V : Type*}

/-- Subtype of vertices remaining after deleting `v : V`. -/
abbrev DeletedVertex (V : Type*) (v : V) := {x : V // x ≠ v}

/-- Digraph obtained by deleting a vertex `v : V` from `D`. -/
def deleteVertex (D : Digraph V) (v : V) : Digraph (DeletedVertex V v) :=
  D.induce {x | x ≠ v}

/-- Lift an arc of `deleteVertex D v` back to `V × V`. -/
def liftArc (v : V) (e : DeletedVertex V v × DeletedVertex V v) : V × V :=
  (e.1.1, e.2.1)

/-- Lift a set of arcs of `deleteVertex D v` to `Set (V × V)`. -/
def liftArcSet (v : V) (J' : Set (DeletedVertex V v × DeletedVertex V v)) : Set (V × V) :=
  liftArc v '' J'

/-- Restriction of `w : V × V → ℕ` to arcs of `deleteVertex D v`. -/
def restrictedWeight (w : V × V → ℕ) (v : V)
    (e : DeletedVertex V v × DeletedVertex V v) : ℕ :=
  w (liftArc v e)

@[simp] theorem deleteVertex_adj (D : Digraph V) (v : V) (x y : DeletedVertex V v) :
    (deleteVertex D v).Adj x y ↔ D.Adj x.1 y.1 :=
  Digraph.induce_adj

@[simp] theorem mem_liftArcSet_iff {v : V} {J' : Set (DeletedVertex V v × DeletedVertex V v)}
    {x y : DeletedVertex V v} :
    (x.1, y.1) ∈ liftArcSet v J' ↔ (x, y) ∈ J' := by
  refine ⟨?_, fun h ↦ ⟨(x, y), h, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hab, heq⟩
  cases Prod.mk.inj heq with
  | intro ha hb =>
    cases Subtype.ext ha
    cases Subtype.ext hb
    exact hab

theorem liftArcSet_subset_arcSet {D : Digraph V} {v : V}
    {J' : Set (DeletedVertex V v × DeletedVertex V v)} (hJ' : J' ⊆ (deleteVertex D v).arcSet) :
    liftArcSet v J' ⊆ D.arcSet := by
  rintro _ ⟨e, he, rfl⟩
  exact (deleteVertex_adj D v e.1 e.2).mp (hJ' he)

private lemma transGen_deleteVertex {D : Digraph V} {v : V} {x y : DeletedVertex V v}
    (h : Relation.TransGen (deleteVertex D v).Adj x y) : Relation.TransGen D.Adj x.1 y.1 := by
  induction h with
  | single hxy => exact .single ((deleteVertex_adj D v _ _).mp hxy)
  | tail _ hyz ih => exact ih.tail ((deleteVertex_adj D v _ _).mp hyz)

/-- Deleting a vertex preserves acyclicity. -/
theorem IsAcyclic.deleteVertex {D : Digraph V} (hacyc : D.IsAcyclic) (v : V) :
    (deleteVertex D v).IsAcyclic := fun x hx ↦ hacyc x.1 (transGen_deleteVertex hx)

/-- The inclusive underlying graph of `deleteVertex D v` is the induced subgraph on `{x | x ≠ v}`.
-/
theorem toSimpleGraphInclusive_deleteVertex (D : Digraph V) (v : V) :
    (deleteVertex D v).toSimpleGraphInclusive =
      D.toSimpleGraphInclusive.induce {x | x ≠ v} := by
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, deleteVertex_adj,
    SimpleGraph.comap_adj, Function.Embedding.subtype_apply, ne_eq, Subtype.ext_iff]

/-- Finite arc finset of a digraph `D` on a `Fintype` vertex set. -/
noncomputable def arcFinset [Fintype V] (D : Digraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun e ↦ D.Adj e.1 e.2

@[simp] theorem mem_arcFinset [Fintype V] {D : Digraph V} {e : V × V} :
    e ∈ arcFinset D ↔ D.Adj e.1 e.2 := by
  classical
  simp [arcFinset]

/-- Subtype of neighbors of `v` in `D.toSimpleGraphInclusive`. -/
def NbhdVertex (D : Digraph V) (v : V) :=
  {x : V // D.toSimpleGraphInclusive.Adj v x}

noncomputable instance instFintypeNbhdVertex [Fintype V] (D : Digraph V) (v : V) :
    Fintype (NbhdVertex D v) := by
  classical
  dsimp only [NbhdVertex]
  infer_instance

/-- Number of neighbors of `v` in `D.toSimpleGraphInclusive`. -/
noncomputable def nbhdCard [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  Fintype.card (NbhdVertex D v)

noncomputable instance instFintypeDeletedVertex [Fintype V] (v : V) :
    Fintype (DeletedVertex V v) := by
  classical
  dsimp only [DeletedVertex]
  infer_instance

/-- Deleting `v` from an acyclic digraph removes at least `deg_{G}(v)` arcs. -/
theorem arcFinset_card_deleteVertex_add_nbhdCard_le [Fintype V]
    (D : Digraph V) (v : V) :
    (arcFinset (deleteVertex D v)).card + nbhdCard D v ≤ (arcFinset D).card := by
  classical
  let A' : Finset (V × V) := (arcFinset (deleteVertex D v)).map
    ⟨liftArc v, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      cases Prod.mk.inj h with
      | intro ha hb => exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)⟩
  let Av : Finset (V × V) := (Finset.univ : Finset (NbhdVertex D v)).image
    (fun u ↦ if D.Adj u.1 v then (u.1, v) else (v, u.1))
  have hdisj : Disjoint A' Av := by
    rw [Finset.disjoint_left]
    intro e heA' heAv
    rcases Finset.mem_map.mp heA' with ⟨⟨x, y⟩, _, rfl⟩
    rcases Finset.mem_image.mp heAv with ⟨u, _, hu⟩
    split_ifs at hu
    · exact y.2 (Prod.mk.inj hu).2.symm
    · exact x.2 (Prod.mk.inj hu).1.symm
  have hsub : A' ∪ Av ⊆ arcFinset D := by
    intro e he
    rcases Finset.mem_union.mp he with heA' | heAv
    · rcases Finset.mem_map.mp heA' with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_arcFinset] at hxy ⊢
      exact (deleteVertex_adj D v x y).mp hxy
    · rcases Finset.mem_image.mp heAv with ⟨u, _, rfl⟩
      have hu := u.2
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hu
      rw [mem_arcFinset]
      split_ifs with huv
      · exact huv
      · exact hu.2.resolve_right huv
  have hAv_card : Av.card = nbhdCard D v := by
    unfold nbhdCard
    rw [Finset.card_image_of_injOn, Finset.card_univ]
    intro u₁ _ u₂ _ heq
    have hu₁ := u₁.2
    have hu₂ := u₂.2
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hu₁ hu₂
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · exact Subtype.ext (Prod.mk.inj heq).1
    · exact False.elim (hu₁.1 (Prod.mk.inj heq).1.symm)
    · exact False.elim (hu₂.1 (Prod.mk.inj heq).1)
    · exact Subtype.ext (Prod.mk.inj heq).2
  calc
    (arcFinset (deleteVertex D v)).card + nbhdCard D v
        = A'.card + Av.card := by rw [Finset.card_map, hAv_card]
    _ = (A' ∪ Av).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (arcFinset D).card := Finset.card_le_card hsub

end VertexDeletion

/-! ### 3. Tournament Ordering on `N(v)` and Split Index `s` -/

section SimplicialTournament

variable {V : Type*}

private lemma nbhd_adj_or_adj {D : Digraph V} {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {x y : NbhdVertex D v} (hne : x ≠ y) : D.Adj x.1 y.1 ∨ D.Adj y.1 x.1 := by
  have hadj := hv x.2 y.2 (fun h ↦ hne (Subtype.ext h))
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
  exact hadj.2

private lemma nbhd_adj_trans {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {x y z : NbhdVertex D v} (hxy : D.Adj x.1 y.1) (hyz : D.Adj y.1 z.1) : D.Adj x.1 z.1 := by
  have hxz_ne : x ≠ z := fun h ↦ by
    subst h
    exact hacyc x.1 (.tail (.single hxy) hyz)
  rcases nbhd_adj_or_adj hv hxz_ne with hxz | hzx
  · exact hxz
  · exact (hacyc x.1 (.tail (.tail (.single hxy) hyz) hzx)).elim

/-- Strict tournament linear order on `NbhdVertex D v` when `D` is acyclic and `v` is simplicial. -/
@[instance_reducible]
noncomputable def nbhdLinearOrder {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) : LinearOrder (NbhdVertex D v) where
  le x y := x = y ∨ D.Adj x.1 y.1
  lt x y := D.Adj x.1 y.1
  le_refl x := .inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact .inr hxy
      · exact .inr (nbhd_adj_trans hacyc hv hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (hacyc x.1 (.tail (.single hxy) hyx)).elim
  le_total x y := by
    by_cases hxy : x = y
    · exact .inl (.inl hxy)
    · rcases nbhd_adj_or_adj hv hxy with h1 | h2
      · exact .inl (.inr h1)
      · exact .inr (.inr h2)
  lt_iff_le_not_ge x y := by
    refine ⟨fun hxy ↦ ⟨.inr hxy, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
    · rintro (heq | hyx)
      · rw [heq] at hxy
        exact hacyc _ (.single hxy)
      · exact hacyc _ (.tail (.single hxy) hyx)
    · rcases hle with rfl | hxy
      · exact (hnot (.inl rfl)).elim
      · exact hxy
  toDecidableLE := Classical.decRel _

/-- Canonical bijection `Fin (nbhdCard D v) ≃ NbhdVertex D v` induced by `nbhdLinearOrder`. -/
noncomputable def nbhdOrderEquiv [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    Fin (nbhdCard D v) ≃ NbhdVertex D v := by
  classical
  let _ := nbhdLinearOrder hacyc hv
  exact (Fintype.orderIsoFinOfCardEq (NbhdVertex D v) rfl).toEquiv

/-- Unique topological tournament ordering `Fin (nbhdCard D v) ↪ DeletedVertex V v` (landing on
the neighbors of `v`) such that `D.Adj (nbhdOrder i).1 (nbhdOrder j).1 ↔ i < j`. -/
noncomputable def nbhdOrder [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    Fin (nbhdCard D v) ↪ DeletedVertex V v := by
  let e := nbhdOrderEquiv D hacyc hv
  refine ⟨fun i ↦ ⟨(e i).1, ?_⟩, fun i j h ↦ ?_⟩
  · have hadj := (e i).2
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
    exact hadj.1.symm
  · exact e.injective (Subtype.ext (Subtype.mk.inj h))

theorem nbhdOrder_mem_neighborSet [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    D.toSimpleGraphInclusive.Adj v (nbhdOrder D hacyc hv i).1 :=
  (nbhdOrderEquiv D hacyc hv i).2

theorem exists_nbhdOrder_of_adj_v [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {x : V}
    (hx : D.toSimpleGraphInclusive.Adj v x) :
    ∃ i : Fin (nbhdCard D v), (nbhdOrder D hacyc hv i).1 = x := by
  let e := nbhdOrderEquiv D hacyc hv
  let y : NbhdVertex D v := ⟨x, hx⟩
  refine ⟨e.symm y, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

/-- Tournament orientation characterization along `nbhdOrder`: `(v_i, v_j) ∈ A(D)` iff `i < j`. -/
theorem nbhdOrder_adj_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i j : Fin (nbhdCard D v)) :
    D.Adj (nbhdOrder D hacyc hv i).1 (nbhdOrder D hacyc hv j).1 ↔ i < j := by
  classical
  let ord := nbhdLinearOrder hacyc hv
  exact @OrderIso.lt_iff_lt (Fin (nbhdCard D v)) (NbhdVertex D v) _ ord.toPreorder
    (Fintype.orderIsoFinOfCardEq (NbhdVertex D v) rfl) i j

variable [Fintype V]

/-- Number of incoming neighbors `v_i → v` among `N(v)`. -/
noncomputable def splitIndex (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) : ℕ := by
  classical
  exact #{i : Fin (nbhdCard D v) | D.Adj (nbhdOrder D hacyc hv i).1 v}

theorem splitIndex_le (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    splitIndex D hacyc hv ≤ nbhdCard D v := by
  classical
  unfold splitIndex
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every neighbor `v_i` of `v` either sends an arc to `v` or receives an arc from `v` (not both).
-/
theorem nbhdOrder_adj_v_xor {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    (D.Adj (nbhdOrder D hacyc hv i).1 v ∧ ¬ D.Adj v (nbhdOrder D hacyc hv i).1) ∨
      (¬ D.Adj (nbhdOrder D hacyc hv i).1 v ∧ D.Adj v (nbhdOrder D hacyc hv i).1) := by
  have hadj := nbhdOrder_mem_neighborSet D hacyc hv i
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with hvi | hiv
  · exact .inr ⟨fun hiv' ↦ hacyc v (.tail (.single hvi) hiv'), hvi⟩
  · exact .inl ⟨hiv, fun hvi' ↦ hacyc v (.tail (.single hvi') hiv)⟩

/-- Monotonicity of incoming arcs: if `i < j` and `v_j → v`, then `v_i → v`. -/
theorem adj_v_of_lt_of_adj_v {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {i j : Fin (nbhdCard D v)}
    (hij : i < j) (hjv : D.Adj (nbhdOrder D hacyc hv j).1 v) :
    D.Adj (nbhdOrder D hacyc hv i).1 v := by
  have hij_adj : D.Adj (nbhdOrder D hacyc hv i).1 (nbhdOrder D hacyc hv j).1 :=
    (nbhdOrder_adj_iff hacyc hv i j).mpr hij
  rcases nbhdOrder_adj_v_xor hacyc hv i with ⟨hiv, _⟩ | ⟨_, hvi⟩
  · exact hiv
  · exact (hacyc v (.tail (.tail (.single hvi) hij_adj) hjv)).elim

/-- `i.1 < splitIndex D hacyc hv` iff `(v_i, v) ∈ A(D)`. -/
theorem lt_splitIndex_iff {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    i.1 < splitIndex D hacyc hv ↔ D.Adj (nbhdOrder D hacyc hv i).1 v := by
  classical
  let S : Finset (Fin (nbhdCard D v)) :=
    Finset.univ.filter (fun j ↦ D.Adj (nbhdOrder D hacyc hv j).1 v)
  have hs_eq : splitIndex D hacyc hv = S.card := rfl
  rw [hs_eq]
  constructor
  · intro hi
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin (nbhdCard D v) ↦ j.1 < i.1) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hij : i ≤ j := Fin.le_def.mpr (Nat.not_lt.mp hge)
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact hnot hj.2
      · exact hnot (adj_v_of_lt_of_adj_v hacyc hv hlt hj.2)
    have hcard_le : S.card ≤ i.1 := by
      calc
        S.card ≤ #{j : Fin (nbhdCard D v) | j.1 < i.1} := Finset.card_le_card hsub
        _ = i.1 := by
          have hbij : #{j : Fin (nbhdCard D v) | j.1 < i.1} = (Finset.range i.1).card := by
            refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j₁ _ j₂ _ h
              exact Fin.ext h
            · intro a ha
              have ha' := Finset.mem_range.mp ha
              refine ⟨⟨a, ha'.trans i.2⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ha'
          rw [hbij, Finset.card_range]
    omega
  · intro hiv
    have hsub : Finset.univ.filter (fun j : Fin (nbhdCard D v) ↦ j.1 ≤ i.1) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases eq_or_lt_of_le (Fin.le_def.mpr hj.2) with rfl | hlt
      · exact hiv
      · exact adj_v_of_lt_of_adj_v hacyc hv hlt hiv
    have hcard_le : i.1 + 1 ≤ S.card := by
      calc
        i.1 + 1 = (Finset.range (i.1 + 1)).card := (Finset.card_range _).symm
        _ = #{j : Fin (nbhdCard D v) | j.1 ≤ i.1} := by
          refine Finset.card_bij
            (fun a ha ↦ ⟨a, (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans_lt i.2⟩)
            ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          · intro a₁ _ a₂ _ h
            exact Fin.mk.inj h
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            exact ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), Fin.ext rfl⟩
        _ ≤ S.card := Finset.card_le_card hsub
    omega

/-- `splitIndex D hacyc hv ≤ i.1` iff `(v, v_i) ∈ A(D)`. -/
theorem splitIndex_le_iff {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    splitIndex D hacyc hv ≤ i.1 ↔ D.Adj v (nbhdOrder D hacyc hv i).1 := by
  rw [← not_lt, lt_splitIndex_iff]
  rcases nbhdOrder_adj_v_xor hacyc hv i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h ↦ (h h1).elim, fun h ↦ (h2 h).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

end SimplicialTournament

/-! ### 4. Lemma 3: Dicut Preservation Under Simplicial Vertex Deletion -/

section DicutPreservation

variable {V : Type*} [Fintype V]

/-- **Lemma 3 (`arXiv:2501.10918`, `lemma:dicut_preserve`)**: every dicut shore `U'` of
`D' = deleteVertex D v` lifts to a dicut shore `U` of `D` (namely `insert v (Subtype.val '' U')`
when `U'` meets `{v_s, ..., v_{k-1}}`, and `Subtype.val '' U'` otherwise) whose dicut restricts
on `A(D')` to `(deleteVertex D v).outArcSet U'`. -/
theorem isDicutOf_deleteVertex_lift {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {U' : Set (DeletedVertex V v)} (hU' : (deleteVertex D v).IsDicutOf U') :
    let U₀ : Set V := Subtype.val '' U'
    let U : Set V :=
      @ite _ (∃ i : Fin (nbhdCard D v), splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U')
        (Classical.propDecidable _) (insert v U₀) U₀
    D.IsDicutOf U ∧
      (∀ e : DeletedVertex V v × DeletedVertex V v,
        e ∈ (deleteVertex D v).outArcSet U' ↔ liftArc v e ∈ D.outArcSet U) := by
  classical
  dsimp only
  set U₀ : Set V := Subtype.val '' U'
  by_cases hex :
      ∃ i : Fin (nbhdCard D v), splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U'
  · simp only [hex, ↓reduceIte]
    refine ⟨?_, fun e ↦ ?_⟩
    · rw [Digraph.isDicutOf_iff_forall_not_adj] at hU' ⊢
      obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hnot'⟩ := hU'
      refine ⟨⟨v, Or.inl rfl⟩, ⟨y'.1, ?_⟩, fun a b ha hb hadj ↦ ?_⟩
      · rintro (heq | ⟨z', hz', heq⟩)
        · exact y'.2 heq
        · exact hy' (Subtype.ext heq ▸ hz')
      · by_cases hbv : b = v
        · rw [hbv] at hadj
          have hav : a ≠ v := fun h ↦ by rw [h] at hadj; exact hacyc v (.single hadj)
          have hnb : D.toSimpleGraphInclusive.Adj v a := by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨hav.symm, .inr hadj⟩
          obtain ⟨j, hj⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
          have hjs : j.1 < splitIndex D hacyc hv := by
            rw [lt_splitIndex_iff]
            rwa [hj]
          obtain ⟨i, his, hiU'⟩ := hex
          have hji : j < i := Fin.lt_def.mpr (hjs.trans_le his)
          have hadj_ji : (deleteVertex D v).Adj (nbhdOrder D hacyc hv j) (nbhdOrder D hacyc hv i) :=
            (deleteVertex_adj D v _ _).mpr ((nbhdOrder_adj_iff hacyc hv j i).mpr hji)
          have hj_not : nbhdOrder D hacyc hv j ∉ U' := fun hjU' ↦
            ha (Or.inr ⟨nbhdOrder D hacyc hv j, hjU', hj⟩)
          exact hnot' hj_not hiU' hadj_ji
        · obtain ⟨b', hbU', rfl⟩ := hb.resolve_left hbv
          have hav : a ≠ v := fun h ↦ by
            rw [h] at ha
            exact ha (Or.inl rfl)
          have ha_not : (⟨a, hav⟩ : DeletedVertex V v) ∉ U' := fun haU' ↦
            ha (Or.inr ⟨⟨a, hav⟩, haU', rfl⟩)
          exact hnot' ha_not hbU' ((deleteVertex_adj D v ⟨a, hav⟩ b').mpr hadj)
    · simp only [Digraph.mem_outArcSet_iff, deleteVertex_adj, liftArc, Set.mem_insert_iff]
      refine ⟨fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, Or.inr ⟨e.1, h1, rfl⟩, ?_⟩, fun ⟨hadj, h1, h2⟩ ↦ ?_⟩
      · rintro (heq | ⟨z', hz', heqz⟩)
        · exact e.2.2 heq
        · exact h2 (Subtype.ext heqz ▸ hz')
      · refine ⟨hadj, ?_, fun h2' ↦ h2 (Or.inr ⟨e.2, h2', rfl⟩)⟩
        rcases h1 with heq | ⟨z', hz', heqz⟩
        · exact (e.1.2 heq).elim
        · exact Subtype.ext heqz ▸ hz'
  · simp only [hex, ↓reduceIte]
    refine ⟨?_, fun e ↦ ?_⟩
    · rw [Digraph.isDicutOf_iff_forall_not_adj] at hU' ⊢
      obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hnot'⟩ := hU'
      refine ⟨⟨x'.1, x', hx', rfl⟩, ⟨v, ?_⟩, fun a b ha hb hadj ↦ ?_⟩
      · rintro ⟨z', _, heq⟩
        exact z'.2 heq
      · obtain ⟨b', hbU', rfl⟩ := hb
        by_cases hav : a = v
        · rw [hav] at hadj
          have hnb : D.toSimpleGraphInclusive.Adj v b'.1 := by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨b'.2.symm, .inl hadj⟩
          obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
          have his : splitIndex D hacyc hv ≤ i.1 := by
            rw [splitIndex_le_iff]
            rwa [hi]
          have hiU' : nbhdOrder D hacyc hv i ∈ U' := by
            have : nbhdOrder D hacyc hv i = b' := Subtype.ext hi
            rwa [this]
          exact hex ⟨i, his, hiU'⟩
        · have ha_not : (⟨a, hav⟩ : DeletedVertex V v) ∉ U' := fun haU' ↦
            ha ⟨⟨a, hav⟩, haU', rfl⟩
          exact hnot' ha_not hbU' ((deleteVertex_adj D v ⟨a, hav⟩ b').mpr hadj)
    · simp only [Digraph.mem_outArcSet_iff, deleteVertex_adj, liftArc]
      refine ⟨fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, ⟨e.1, h1, rfl⟩, ?_⟩, fun ⟨hadj, h1, h2⟩ ↦ ?_⟩
      · rintro ⟨z', hz', heqz⟩
        exact h2 (Subtype.ext heqz ▸ hz')
      · obtain ⟨z', hz', heqz⟩ := h1
        exact ⟨hadj, Subtype.ext heqz ▸ hz', fun h2' ↦ h2 ⟨e.2, h2', rfl⟩⟩

end DicutPreservation


end Papers.arxiv_2501_10918
