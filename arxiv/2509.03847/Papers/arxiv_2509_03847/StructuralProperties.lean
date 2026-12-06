module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Trong Hoang, Vadim E. Levit, Eugen
   Mandrescu, "Structural properties and characterizations of $\mathbf{W}_{p}$ class",
   arXiv:2509.03847, https://arxiv.org/abs/2509.03847. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WellCoveredLocalization
public import PaperLib.Combinatorics.SimpleGraph.WpClass
public import PaperLib.Combinatorics.SimpleGraph.WpOperations
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Structural Properties and Basic Characterizations of $\mathbf{W}_p$ Graphs

This module formalizes Sections 1 and 2 of Hoang, Levit, and Mandrescu (`arXiv:2509.03847v1`,
`WpGraphs_Sep_03.tex:64-299`) on canonical `SimpleGraph` carriers under standard Lean
axioms:

1. **Critical edges, $\alpha$-critical graphs, local triangle-freeness, and monotone differential**:
   - `IsCriticalEdge` and its equivalences with $\alpha(G - ab) = \alpha(G) + 1$ and
     $\alpha(G_{ab}) = \alpha(G) - 1$.
   - `IsAlphaCritical`, `LocallyTriangleFree` (and `LocallyTriangleFree.of_cliqueFree_three`), and
     `IsMonotoneDifferential`.
2. **Fundamental structural properties of well-covered and $\mathbf{W}_p$ graphs**:
   - Recursive single-vertex localization characterization (`lemma_CP88a`) and independent-set
     localization stability (`lemma_CP88b`).
   - Commutativity $(G_S)_T \simeq_g G_{S \cup T} \simeq_g (G_T)_S$ (`lemmaCommutativity`,
     `lemmaCommutativitySymm`).
   - Full 4-way equivalence for when $G - v$ remains well-covered (`theorem_G_minus_v`).
   - Full equivalences for $\mathbf{W}_2$ (`theorem_th12`, `theorem_th12_a_iff_e`) with boundary
     witness $K_2$ (`not_forall_localizeVertex_isWpGraph_two_top_fin_two`).
   - Single-vertex and $(p - 1)$-subset deletion characterizations of $\mathbf{W}_p$
     (`theorem_lem_equiv_a`, `theorem_lem_equiv_b`, `theorem_lem_equiv`) with sharpness witness
     $K_2$ at $p = 4$ (`not_theorem_lem_equiv_b_card_lt_sub_one`).
   - Order bound $n(G) \ge p \cdot \alpha(G)$, equality characterization, and minimum degree bound
     (`lemma_lem_key_a_le`, `lemma_lem_key_a_eq`, `lemma_lem_key_b`).
   - Disjoint extension and localization stability (`theorem_th1_a`, `theorem_th1_b`,
     `theorem_th1`, `lemma_key2_a`, `lemma_key2_b`).

## Main declarations

* `IsCriticalEdge`, `indepNum_le_indepNum_deleteEdges_singleton`,
  `indepNum_deleteEdges_singleton_le_add_one`, `isCriticalEdge_iff_indepNum_deleteEdges_eq`,
  `indepNum_edgeLocalize_add_two_le_deleteEdges`,
  `isCriticalEdge_iff_indepNum_eq_edgeLocalize_add_one`,
  `isCriticalEdge_iff_indepNum_edgeLocalize_eq_sub_one`.
* `IsAlphaCritical`, `LocallyTriangleFree`, `LocallyTriangleFree.of_cliqueFree_three`,
  `IsMonotoneDifferential`.
* `lemma_CP88a`, `lemma_CP88b`, `disjoint_setClosedNeighborSet_symm`, `lemmaCommutativity`,
  `lemmaCommutativitySymm`, `theorem_G_minus_v`, `theorem_th12`, `theorem_th12_a_iff_e`,
  `not_forall_localizeVertex_isWpGraph_two_top_fin_two`, `theorem_lem_equiv_a`,
  `theorem_lem_equiv_b`, `theorem_lem_equiv`, `not_theorem_lem_equiv_b_card_lt_sub_one`,
  `lemma_lem_key_a_le`, `lemma_lem_key_a_eq`, `lemma_lem_key_b`, `theorem_th1_a`,
  `theorem_th1_b`, `theorem_th1`, `lemma_key2_a`, `lemma_key2_b`.

## Source correspondence

Formalizes Section 1 (`WpGraphs_Sep_03.tex:64-138`) and Section 2 (`WpGraphs_Sep_03.tex:140-299`):
- Lemma 2.1 (`WpGraphs_Sep_03.tex:147-151`): `Papers.arxiv_2509_03847.lemma_CP88a`
- Lemma 2.2 (`WpGraphs_Sep_03.tex:156-160`): `Papers.arxiv_2509_03847.lemma_CP88b`
- Lemma 2.3 (`WpGraphs_Sep_03.tex:163-170`): `Papers.arxiv_2509_03847.lemmaCommutativity`,
  `lemmaCommutativitySymm`
- Theorem 2.4 (`WpGraphs_Sep_03.tex:189-204`): `Papers.arxiv_2509_03847.theorem_G_minus_v`
- Theorem 2.5 (`WpGraphs_Sep_03.tex:212-229`): `Papers.arxiv_2509_03847.theorem_th12`,
  `theorem_th12_a_iff_e`
- Theorem 2.6 (`WpGraphs_Sep_03.tex:234-245`): `Papers.arxiv_2509_03847.theorem_lem_equiv_a`,
  `theorem_lem_equiv_b`, `theorem_lem_equiv`
- Lemma 2.7 (`WpGraphs_Sep_03.tex:255-267`): `Papers.arxiv_2509_03847.lemma_lem_key_a_le`,
  `lemma_lem_key_a_eq`, `lemma_lem_key_b`
- Theorem 2.8 (`WpGraphs_Sep_03.tex:270-281`): `Papers.arxiv_2509_03847.theorem_th1_a`,
  `theorem_th1_b`, `theorem_th1`
- Lemma 2.9 (`WpGraphs_Sep_03.tex:286-298`): `Papers.arxiv_2509_03847.lemma_key2_a`, `lemma_key2_b`

## Formalization Notes

Theorem 2.5 part `(e)` (`WpGraphs_Sep_03.tex:226-227`) omits $\alpha(G) > 1$ (disproved on $K_2$ by
`not_forall_localizeVertex_isWpGraph_two_top_fin_two`), and Theorem 2.6 part `(b)`
(`WpGraphs_Sep_03.tex:241-243`) omits $|V(G)| \ge p - 1$ (disproved on $K_2$ at $p = 4$ by
`not_theorem_lem_equiv_b_card_lt_sub_one`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_03847

open SimpleGraph Finset

/-! ### 1. Critical Edges, Local Triangle-Freeness, and Monotone Differential -/

section Predicates

variable {V : Type*}

/-- An edge `ab` of `G` is *critical* if `G.Adj a b` and $\alpha(G - ab) > \alpha(G)$. -/
@[expose] def IsCriticalEdge (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ G.indepNum < (G.deleteEdges {s(a, b)}).indepNum

theorem isCriticalEdge_def (G : SimpleGraph V) (a b : V) :
    IsCriticalEdge G a b ↔ G.Adj a b ∧ G.indepNum < (G.deleteEdges {s(a, b)}).indepNum :=
  Iff.rfl

/-- Deleting a single edge cannot decrease the independence number:
$\alpha(G) \le \alpha(G - ab)$. -/
theorem indepNum_le_indepNum_deleteEdges_singleton [Finite V] (G : SimpleGraph V) (a b : V) :
    G.indepNum ≤ (G.deleteEdges {s(a, b)}).indepNum := by
  obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
  rw [← maximumIndepSet_card_eq_indepNum M hM]
  refine (?_ : (G.deleteEdges {s(a, b)}).IsIndepSet (M : Set V)).card_le_indepNum
  intro x hx y hy hxy hadj
  exact hM.isIndepSet hx hy hxy ((deleteEdges_le {s(a, b)}) hadj)

/-- Deleting a single edge increases the independence number by at most `1`:
$\alpha(G - ab) \le \alpha(G) + 1$. -/
theorem indepNum_deleteEdges_singleton_le_add_one [Finite V] (G : SimpleGraph V) (a b : V) :
    (G.deleteEdges {s(a, b)}).indepNum ≤ G.indepNum + 1 := by
  classical
  obtain ⟨M, hM⟩ := (G.deleteEdges {s(a, b)}).maximumIndepSet_exists
  have herase_ind : G.IsIndepSet ((M.erase a : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hx hy
    have hne_pair : s(x, y) ∉ ({s(a, b)} : Set (Sym2 V)) := by
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hx.2 rfl
      · exact hy.2 rfl
    exact hM.isIndepSet hx.1 hy.1 hxy (deleteEdges_adj.mpr ⟨hadj, hne_pair⟩)
  have hle := herase_ind.card_le_indepNum
  have hcard : M.card ≤ (M.erase a).card + 1 := by
    by_cases haM : a ∈ M
    · rw [Finset.card_erase_of_mem haM]
      have := Finset.card_pos.mpr ⟨a, haM⟩
      omega
    · rw [Finset.erase_eq_of_notMem haM]
      omega
  rw [← maximumIndepSet_card_eq_indepNum M hM]
  omega

/-- An edge `ab` is critical if and only if $\alpha(G - ab) = \alpha(G) + 1$. -/
theorem isCriticalEdge_iff_indepNum_deleteEdges_eq [Finite V] {G : SimpleGraph V} {a b : V} :
    IsCriticalEdge G a b ↔ G.Adj a b ∧ (G.deleteEdges {s(a, b)}).indepNum = G.indepNum + 1 := by
  have hle1 := indepNum_le_indepNum_deleteEdges_singleton G a b
  have hle2 := indepNum_deleteEdges_singleton_le_add_one G a b
  rw [isCriticalEdge_def]
  constructor
  · rintro ⟨hab, hlt⟩
    exact ⟨hab, by omega⟩
  · rintro ⟨hab, heq⟩
    exact ⟨hab, by omega⟩

/-- For any edge `ab`, any independent set of $G_{ab} = G - (N_G(a) \cup N_G(b))$ extends by
`{a, b}` to an independent set of $G - ab$, giving $\alpha(G_{ab}) + 2 \le \alpha(G - ab)$. -/
theorem indepNum_edgeLocalize_add_two_le_deleteEdges [Finite V] {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) :
    (G.edgeLocalize a b).indepNum + 2 ≤ (G.deleteEdges {s(a, b)}).indepNum := by
  classical
  obtain ⟨I, hI⟩ := (G.edgeLocalize a b).maximumIndepSet_exists
  let IG : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have ha_not_IG : a ∉ IG := by
    simp only [IG, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ hua
    have hbu : G.Adj b u.1 := hua.symm ▸ hab.symm
    exact u.2 (Or.inr hbu)
  have hb_not_IG : b ∉ IG := by
    simp only [IG, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ hub
    have hau : G.Adj a u.1 := hub.symm ▸ hab
    exact u.2 (Or.inl hau)
  let S : Finset V := insert a (insert b IG)
  have hS_card : S.card = I.card + 2 := by
    have ha_not_ins : a ∉ insert b IG := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hab.ne, ha_not_IG⟩
    rw [Finset.card_insert_of_notMem ha_not_ins, Finset.card_insert_of_notMem hb_not_IG,
      Finset.card_map]
  have hS_ind : (G.deleteEdges {s(a, b)}).IsIndepSet (S : Set V) := by
    intro x hx y hy hxy hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, IG, Finset.coe_map,
      Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | rfl | ⟨u, huI, rfl⟩ <;> rcases hy with rfl | rfl | ⟨w, hwI, rfl⟩
    · exact hxy rfl
    · exact hadj.2 rfl
    · exact w.2 (Or.inl hadj.1)
    · exact hadj.2 Sym2.eq_swap
    · exact hxy rfl
    · exact w.2 (Or.inr hadj.1)
    · exact u.2 (Or.inl hadj.1.symm)
    · exact u.2 (Or.inr hadj.1.symm)
    · exact hI.isIndepSet huI hwI (fun h ↦ hxy (congrArg Subtype.val h)) hadj.1
  have hle := hS_ind.card_le_indepNum
  rw [hS_card, maximumIndepSet_card_eq_indepNum I hI] at hle
  exact hle

/-- An edge `ab` is critical if and only if $\alpha(G) = \alpha(G_{ab}) + 1$. -/
theorem isCriticalEdge_iff_indepNum_eq_edgeLocalize_add_one [Finite V] {G : SimpleGraph V}
    {a b : V} :
    IsCriticalEdge G a b ↔ G.Adj a b ∧ G.indepNum = (G.edgeLocalize a b).indepNum + 1 := by
  classical
  rw [isCriticalEdge_iff_indepNum_deleteEdges_eq]
  constructor
  · rintro ⟨hab, hdel⟩
    have hle1 := indepNum_edgeLocalize_add_two_le_deleteEdges hab
    obtain ⟨M, hM⟩ := (G.deleteEdges {s(a, b)}).maximumIndepSet_exists
    have hMcard : M.card = G.indepNum + 1 := by
      rw [maximumIndepSet_card_eq_indepNum M hM, hdel]
    have haM : a ∈ M := by
      by_contra haM
      have hMind : G.IsIndepSet (M : Set V) := by
        intro x hx y hy hxy hadj
        have hne_pair : s(x, y) ∉ ({s(a, b)} : Set (Sym2 V)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact haM hx
          · exact haM hy
        exact hM.isIndepSet hx hy hxy (deleteEdges_adj.mpr ⟨hadj, hne_pair⟩)
      have hle := hMind.card_le_indepNum
      omega
    have hbM : b ∈ M := by
      by_contra hbM
      have hMind : G.IsIndepSet (M : Set V) := by
        intro x hx y hy hxy hadj
        have hne_pair : s(x, y) ∉ ({s(a, b)} : Set (Sym2 V)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
          · exact hbM hy
          · exact hbM hx
        exact hM.isIndepSet hx hy hxy (deleteEdges_adj.mpr ⟨hadj, hne_pair⟩)
      have hle := hMind.card_le_indepNum
      omega
    let M0 : Finset V := (M.erase a).erase b
    have hM0_sub : ∀ x ∈ M0, x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      rcases hx with ⟨hxb, hxa, hxM⟩
      simp only [Set.mem_compl_iff, Set.mem_union, mem_neighborSet, not_or]
      refine ⟨fun hax ↦ ?_, fun hbx ↦ ?_⟩
      · have hne_pair : s(a, x) ∉ ({s(a, b)} : Set (Sym2 V)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hxb h2
          · exact hab.ne h1
        exact hM.isIndepSet haM hxM (Ne.symm hxa) (deleteEdges_adj.mpr ⟨hax, hne_pair⟩)
      · have hne_pair : s(b, x) ∉ ({s(a, b)} : Set (Sym2 V)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hab.ne h1.symm
          · exact hxa h2
        exact hM.isIndepSet hbM hxM (Ne.symm hxb) (deleteEdges_adj.mpr ⟨hbx, hne_pair⟩)
    let M_loc : Finset {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ} :=
      M0.subtype (fun x ↦ x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ)
    have hMloc_ind : (G.edgeLocalize a b).IsIndepSet
        (M_loc : Set {x : V // x ∈ (G.neighborSet a ∪ G.neighborSet b)ᶜ}) := by
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase, Finset.mem_erase] at hu hv
      have hne_pair : s(u.1, v.1) ∉ ({s(a, b)} : Set (Sym2 V)) := by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hu.2.1 h1
        · exact hv.2.1 h2
      exact hM.isIndepSet hu.2.2 hv.2.2 (fun h ↦ huv (Subtype.ext h))
        (deleteEdges_adj.mpr ⟨hadj, hne_pair⟩)
    have hb_in_erase : b ∈ M.erase a := Finset.mem_erase.mpr ⟨hab.ne.symm, hbM⟩
    have hMloc_card : M_loc.card = G.indepNum - 1 := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem hM0_sub]
      dsimp only [M0]
      rw [Finset.card_erase_of_mem hb_in_erase, Finset.card_erase_of_mem haM]
      omega
    have hα_pos : 1 ≤ G.indepNum :=
      (by simp : G.IsIndepSet (({a} : Finset V) : Set V)).card_le_indepNum
    have hle2 := hMloc_ind.card_le_indepNum
    rw [hMloc_card] at hle2
    exact ⟨hab, by omega⟩
  · rintro ⟨hab, hα⟩
    have hle1 := indepNum_edgeLocalize_add_two_le_deleteEdges hab
    have hle2 := indepNum_deleteEdges_singleton_le_add_one G a b
    exact ⟨hab, by omega⟩

/-- An edge `ab` is critical if and only if $\alpha(G_{ab}) = \alpha(G) - 1$. -/
theorem isCriticalEdge_iff_indepNum_edgeLocalize_eq_sub_one [Finite V] {G : SimpleGraph V}
    {a b : V} :
    IsCriticalEdge G a b ↔ G.Adj a b ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1 := by
  rw [isCriticalEdge_iff_indepNum_eq_edgeLocalize_add_one]
  constructor
  · rintro ⟨hab, hα⟩
    exact ⟨hab, by omega⟩
  · rintro ⟨hab, hα⟩
    have hα_pos : 1 ≤ G.indepNum :=
      (by simp : G.IsIndepSet (({a} : Finset V) : Set V)).card_le_indepNum
    exact ⟨hab, by omega⟩

/-- A simple graph `G` is *$\alpha$-critical* if every edge of `G` is critical. -/
@[expose] def IsAlphaCritical (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b → IsCriticalEdge G a b

theorem isAlphaCritical_def (G : SimpleGraph V) :
    IsAlphaCritical G ↔ ∀ ⦃a b : V⦄, G.Adj a b → IsCriticalEdge G a b :=
  Iff.rfl

/-- A simple graph `G` is *locally triangle-free* if for every vertex `x`, the localized graph
$G_x = G - N_G[x]$ is triangle-free. -/
@[expose] def LocallyTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ x : V, (G.localizeVertex x).CliqueFree 3

theorem locallyTriangleFree_def (G : SimpleGraph V) :
    LocallyTriangleFree G ↔ ∀ x : V, (G.localizeVertex x).CliqueFree 3 :=
  Iff.rfl

/-- Every triangle-free graph is locally triangle-free. -/
theorem LocallyTriangleFree.of_cliqueFree_three {G : SimpleGraph V} (h : G.CliqueFree 3) :
    LocallyTriangleFree G := by
  classical
  intro x t ht
  refine h (t.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · rw [Finset.coe_map, Function.Embedding.coeFn_mk] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨w, hw, rfl⟩
    exact ht.1 hu hw (fun h' ↦ hab (congrArg Subtype.val h'))
  · rw [Finset.card_map, ht.2]

/-- A finite simple graph `G` has *monotone differential* on $\mathrm{Ind}(G)$ if
$\partial(A) \le \partial(B)$ whenever $A \subseteq B$ and $B$ is independent in `G`. -/
@[expose] def IsMonotoneDifferential [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃A B : Finset V⦄, G.IsIndepSet (B : Set V) → A ⊆ B → G.differential A ≤ G.differential B

theorem isMonotoneDifferential_def [Finite V] (G : SimpleGraph V) :
    IsMonotoneDifferential G ↔
      ∀ ⦃A B : Finset V⦄, G.IsIndepSet (B : Set V) → A ⊆ B → G.differential A ≤ G.differential B :=
  Iff.rfl

end Predicates

/-! ### 2. Structural Properties of Well-Covered and $\mathbf{W}_p$ Graphs -/

section SectionTwo

variable {V : Type*}

/-- Let `G` be a finite graph with $\alpha(G) > 1$. Then `G` is well-covered if and only if $G_v$
is well-covered and $\alpha(G_v) = \alpha(G) - 1$ for every $v \in V(G)$. -/
theorem lemma_CP88a [Finite V] {G : SimpleGraph V} (hα : 1 < G.indepNum) :
    G.IsWellCovered ↔
      ∀ v : V, (G.localizeVertex v).IsWellCovered ∧
        (G.localizeVertex v).indepNum = G.indepNum - 1 :=
  isWellCovered_iff_forall_localizeVertex hα

/-- If `G` is a well-covered finite graph and `S` is an independent set with $|S| < \alpha(G)$,
then $G_S$ is well-covered and $\alpha(G_S) + |S| = \alpha(G)$. -/
theorem lemma_CP88b [Finite V] {G : SimpleGraph V} (hwc : G.IsWellCovered)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hcard : S.card < G.indepNum) :
    (G.localize (S : Set V)).IsWellCovered ∧
      (G.localize (S : Set V)).indepNum + S.card = G.indepNum :=
  hwc.localize hS hcard

/-- Symmetry of $N_G[S] \cap T = \emptyset$ in an undirected simple graph. -/
theorem disjoint_setClosedNeighborSet_symm {G : SimpleGraph V} {S T : Set V}
    (hST : Disjoint (G.setClosedNeighborSet S) T) :
    Disjoint (G.setClosedNeighborSet T) S := by
  rw [Set.disjoint_left] at hST ⊢
  intro x hxT hxS
  rw [mem_setClosedNeighborSet] at hxT
  rcases hxT with hxT | ⟨u, huT, hux⟩
  · exact hST ((G.mem_setClosedNeighborSet _ _).mpr (Or.inl hxS)) hxT
  · exact hST ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨x, hxS, hux.symm⟩)) huT

/-- If $S, T \subseteq V(G)$ satisfy $N_G[S] \cap T = \emptyset$, then
$(G_S)_T \simeq_g G_{S \cup T}$. -/
def lemmaCommutativity {G : SimpleGraph V} {S T : Set V}
    (hST : Disjoint (G.setClosedNeighborSet S) T) :
    (G.localize S).localize {x : {y : V // y ∈ (G.setClosedNeighborSet S)ᶜ} | x.1 ∈ T} ≃g
      G.localize (S ∪ T) :=
  localizeCommIso hST

/-- Symmetric commutativity of localization: $(G_S)_T \simeq_g (G_T)_S$ whenever
$N_G[S] \cap T = \emptyset$. -/
def lemmaCommutativitySymm {G : SimpleGraph V} {S T : Set V}
    (hST : Disjoint (G.setClosedNeighborSet S) T) :
    (G.localize S).localize {x : {y : V // y ∈ (G.setClosedNeighborSet S)ᶜ} | x.1 ∈ T} ≃g
      (G.localize T).localize {x : {y : V // y ∈ (G.setClosedNeighborSet T)ᶜ} | x.1 ∈ S} := by
  refine (localizeCommIso hST).trans (?_ : G.localize (S ∪ T) ≃g G.localize (T ∪ S)) |>.trans
    (localizeCommIso (disjoint_setClosedNeighborSet_symm hST)).symm
  exact
    { toFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Set.mem_compl_iff] at hx ⊢
        rw [Set.union_comm]
        exact hx⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [Set.mem_compl_iff] at hx ⊢
        rw [Set.union_comm]
        exact hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }

private lemma not_mem_setClosedNeighborSet_of_localizeVertex_subset {G : SimpleGraph V} {v : V}
    (S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) :
    v ∈ (G.setClosedNeighborSet
      (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ := by
  simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_image, Finset.mem_coe, not_or,
    not_exists, not_and]
  refine ⟨fun u _ huv ↦ u.2 (by simp [huv]), fun x hx huv ↦ ?_⟩
  rcases hx with ⟨u, _, rfl⟩
  exact u.2 (Or.inr huv.symm)

private lemma localize_isIsolated_iff_sdiff_eq_empty {G : SimpleGraph V} {v : V}
    (S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) :
    (∀ hv_loc : v ∈ (G.setClosedNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ,
      (G.localize
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).IsIsolated
        ⟨v, hv_loc⟩) ↔
      (G.neighborSet v \ G.openNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))) = ∅ := by
  have hv_loc : v ∈ (G.setClosedNeighborSet
      (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ :=
    not_mem_setClosedNeighborSet_of_localizeVertex_subset S
  rw [Set.sdiff_eq_empty]
  constructor
  · intro hiso z hz
    rw [mem_neighborSet] at hz
    rw [mem_openNeighborSet_iff]
    have hz_not_img : z ∉ Subtype.val ''
        (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) := by
      rintro ⟨u, _, rfl⟩
      exact u.2 (Or.inr hz)
    refine ⟨hz_not_img, ?_⟩
    by_contra hno
    push Not at hno
    have hz_loc : z ∈ (G.setClosedNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ := by
      simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, not_or, not_exists, not_and]
      exact ⟨hz_not_img, fun u hu huz ↦ hno u hu huz⟩
    exact hiso hv_loc ⟨z, hz_loc⟩ hz
  · intro hsub hv_loc' z hzv
    have hz_open := hsub hzv
    rw [mem_openNeighborSet_iff] at hz_open
    rcases hz_open with ⟨_, u, hu, huz⟩
    exact z.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨u, hu, huz⟩))

/-- Let `G` be a well-covered finite graph and `v` a non-isolated vertex of `G`. Then the
following four conditions are equivalent:
- `(a)` $G - v$ is well-covered;
- `(b)` $|N_G(v) \setminus N_G(S)| \ge 1$ for every independent set `S` of $G_v$;
- `(c)` there is no independent set $S \subseteq V(G_v)$ such that `v` is isolated in $G_S$;
- `(d)` `v` is a shedding vertex of `G`. -/
theorem theorem_G_minus_v [Finite V] {G : SimpleGraph V} (hwc : G.IsWellCovered)
    {v : V} (hv : ¬ G.IsIsolated v) :
    ((G.deleteVertex v).IsWellCovered ↔
      ∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) →
        1 ≤ (G.neighborSet v \ G.openNeighborSet
          (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).ncard) ∧
    ((∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) →
        1 ≤ (G.neighborSet v \ G.openNeighborSet
          (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).ncard) ↔
      ¬ ∃ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) ∧
        ∀ hv_loc : v ∈ (G.setClosedNeighborSet
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ,
          (G.localize
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).IsIsolated
            ⟨v, hv_loc⟩) ∧
    ((¬ ∃ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) ∧
        ∀ hv_loc : v ∈ (G.setClosedNeighborSet
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ,
          (G.localize
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).IsIsolated
            ⟨v, hv_loc⟩) ↔
      G.IsShedding v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hbc :
      (∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) →
        1 ≤ (G.neighborSet v \ G.openNeighborSet
          (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).ncard) ↔
      ¬ ∃ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) ∧
        ∀ hv_loc : v ∈ (G.setClosedNeighborSet
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ,
          (G.localize
            (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).IsIsolated
            ⟨v, hv_loc⟩ := by
    push Not
    refine forall_congr' fun S ↦ ?_
    have h_iso_iff := not_iff_not.mpr (localize_isIsolated_iff_sdiff_eq_empty S)
    push Not at h_iso_iff
    rw [h_iso_iff]
    constructor
    · intro h hS
      have h1 := h hS
      exact (Set.ncard_pos (s := G.neighborSet v \ G.openNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))).mp
        (by omega)
    · intro h hS
      exact (Set.ncard_pos (s := G.neighborSet v \ G.openNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))).mpr
        (h hS)
  have hbd :
      (∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) →
        1 ≤ (G.neighborSet v \ G.openNeighborSet
          (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).ncard) ↔
      G.IsShedding v := by
    constructor
    · intro h T hT_sub hT_ind
      let T_fin : Finset V := T.toFinset
      let S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ} :=
        T_fin.subtype (fun x ↦ x ∈ (G.closedNeighborSet v)ᶜ)
      have hS_ind : (G.localizeVertex v).IsIndepSet
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_subtype, Set.mem_toFinset] at ha hb
        exact hT_ind ha hb (fun h' ↦ hab (Subtype.ext h'))
      have himg_eq : Subtype.val ''
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) = T := by
        ext x
        simp only [S, Finset.mem_coe, Finset.mem_subtype, Set.mem_image, Set.mem_toFinset, T_fin]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hx
          exact ⟨⟨x, hT_sub hx⟩, hx, rfl⟩
      have h1 := h S hS_ind
      rw [himg_eq] at h1
      obtain ⟨u, hvu, hu_not⟩ := (Set.ncard_pos (s := G.neighborSet v \ G.openNeighborSet T)).mp h1
      rw [mem_openNeighborSet_iff] at hu_not
      refine ⟨u, hvu, fun a ha b hb hab ↦ ?_⟩
      simp only [Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · intro hub
        exact hu_not ⟨fun huT ↦ hT_sub huT (Or.inr hvu), b, hb, hub.symm⟩
      · intro hau
        exact hu_not ⟨fun huT ↦ hT_sub huT (Or.inr hvu), a, ha, hau⟩
      · exact hT_ind ha hb hab
    · intro hshed S hS_ind
      have hSG_sub : Subtype.val ''
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) ⊆
          (G.closedNeighborSet v)ᶜ := by
        rintro _ ⟨u, _, rfl⟩
        exact u.2
      have hSG_ind : G.IsIndepSet (Subtype.val ''
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})) := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hab
        exact hS_ind hu hw (fun h' ↦ hab (congrArg Subtype.val h'))
      obtain ⟨u, hvu, hu_ind⟩ := hshed
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))
        hSG_sub hSG_ind
      have hu_mem : u ∈ G.neighborSet v \ G.openNeighborSet
          (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})) := by
        refine ⟨hvu, ?_⟩
        rw [mem_openNeighborSet_iff]
        rintro ⟨-, w, hw, hwu⟩
        exact hu_ind (Set.mem_insert u _) (Set.mem_insert_of_mem _ hw)
          (G.ne_of_adj hwu.symm) hwu.symm
      exact (Set.ncard_pos (s := G.neighborSet v \ G.openNeighborSet
        (Subtype.val '' (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))).mpr
        ⟨u, hu_mem⟩
  have had := isWellCovered_deleteVertex_iff hwc hv
  exact ⟨had.trans hbd.symm, hbc, hbc.symm.trans hbd⟩

private noncomputable def neighborFinsetOfFinite [Finite V] (G : SimpleGraph V) (v : V) :
    Finset V :=
  @Set.toFinset V (G.neighborSet v) (Fintype.ofFinite _)

private lemma mem_neighborFinsetOfFinite_iff [Finite V] {G : SimpleGraph V} {v w : V} :
    w ∈ neighborFinsetOfFinite G v ↔ G.Adj v w := by
  rw [neighborFinsetOfFinite, @Set.mem_toFinset V (G.neighborSet v) (Fintype.ofFinite _),
    mem_neighborSet]

private lemma openNeighborFinset_insert_eq_union [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {v : V} {A : Finset V} (hA_sub : (A : Set V) ⊆ (G.closedNeighborSet v)ᶜ) :
    G.openNeighborFinset (insert v A) =
      G.openNeighborFinset A ∪ (neighborFinsetOfFinite G v \ G.openNeighborFinset A) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_openNeighborFinset_iff,
    mem_neighborFinsetOfFinite_iff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨hzv, hzA⟩, u, rfl | huA, huz⟩
    · by_cases hz_open : z ∉ A ∧ ∃ w ∈ A, G.Adj w z
      · exact Or.inl hz_open
      · exact Or.inr ⟨huz, hz_open⟩
    · exact Or.inl ⟨hzA, u, huA, huz⟩
  · rintro (⟨hzA, u, huA, huz⟩ | ⟨hvz, _⟩)
    · have hzv : z ≠ v := by
        rintro rfl
        exact hA_sub huA (Or.inr huz.symm)
      exact ⟨⟨hzv, hzA⟩, u, Or.inr huA, huz⟩
    · have hzv : z ≠ v := G.ne_of_adj hvz.symm
      have hzA : z ∉ A := fun hzA ↦ hA_sub hzA (Or.inr hvz)
      exact ⟨⟨hzv, hzA⟩, v, Or.inl rfl, hvz⟩

private lemma differential_le_differential_insert_iff [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {A : Finset V}
    (hA_sub : (A : Set V) ⊆ (G.closedNeighborSet v)ᶜ) :
    G.differential A ≤ G.differential (insert v A) ↔
      1 ≤ (neighborFinsetOfFinite G v \ G.openNeighborFinset A).card := by
  have hvA : v ∉ A := fun hvA ↦ hA_sub hvA (Or.inl rfl)
  have hunion := openNeighborFinset_insert_eq_union G hA_sub
  have hdisj : Disjoint (G.openNeighborFinset A)
      (neighborFinsetOfFinite G v \ G.openNeighborFinset A) :=
    Finset.disjoint_sdiff
  have hcard_open : (G.openNeighborFinset (insert v A)).card =
      (G.openNeighborFinset A).card +
        (neighborFinsetOfFinite G v \ G.openNeighborFinset A).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_ins : (insert v A).card = A.card + 1 := Finset.card_insert_of_notMem hvA
  change ((G.openNeighborFinset A).card : ℤ) - (A.card : ℤ) ≤
    ((G.openNeighborFinset (insert v A)).card : ℤ) - ((insert v A).card : ℤ) ↔
    1 ≤ (neighborFinsetOfFinite G v \ G.openNeighborFinset A).card
  rw [hcard_open, hcard_ins]
  omega

private lemma isMonotoneDifferential_iff_forall_isShedding [Finite V] (G : SimpleGraph V) :
    IsMonotoneDifferential G ↔ ∀ v : V, G.IsShedding v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hmon v S hS_sub hS_ind
    let S_fin : Finset V := S.toFinset
    have hS_fin_sub : (S_fin : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
      simpa [S_fin] using hS_sub
    have hS_fin_ind : G.IsIndepSet (S_fin : Set V) := by
      simpa [S_fin] using hS_ind
    have hins_ind : G.IsIndepSet ((insert v S_fin : Finset V) : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact fun hvb ↦ hS_fin_sub hb (Or.inr hvb)
      · exact fun hav ↦ hS_fin_sub ha (Or.inr hav.symm)
      · exact hS_fin_ind ha hb hab
    have hdiff := hmon hins_ind (Finset.subset_insert v S_fin)
    rw [differential_le_differential_insert_iff hS_fin_sub] at hdiff
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 <
      (neighborFinsetOfFinite G v \ G.openNeighborFinset S_fin).card)
    rw [Finset.mem_sdiff, mem_neighborFinsetOfFinite_iff, mem_openNeighborFinset_iff] at hu
    refine ⟨u, hu.1, fun a ha b hb hab ↦ ?_⟩
    simp only [Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · intro hub
      exact hu.2 ⟨fun huS ↦ hS_sub (Set.mem_toFinset.mp huS) (Or.inr hu.1),
        b, Set.mem_toFinset.mpr hb, hub.symm⟩
    · intro hau
      exact hu.2 ⟨fun huS ↦ hS_sub (Set.mem_toFinset.mp huS) (Or.inr hu.1),
        a, Set.mem_toFinset.mpr ha, hau⟩
    · exact hS_ind ha hb hab
  · intro hshed A B hBind hAB
    have haux : ∀ D : Finset V, Disjoint A D →
        G.IsIndepSet ((A ∪ D : Finset V) : Set V) →
        G.differential A ≤ G.differential (A ∪ D) := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro _ _
        simp
      | @insert v D' hvD' ih =>
        intro hdisj hAD_ind
        have hvA : v ∉ A := (Finset.disjoint_insert_right.mp hdisj).1
        have hdisj' : Disjoint A D' := (Finset.disjoint_insert_right.mp hdisj).2
        have hsub' : A ∪ D' ⊆ A ∪ insert v D' :=
          Finset.union_subset_union_right (Finset.subset_insert v D')
        have hAD'_ind : G.IsIndepSet ((A ∪ D' : Finset V) : Set V) :=
          hAD_ind.mono (Finset.coe_subset.mpr hsub')
        have hstep1 := ih hdisj' hAD'_ind
        have hAD'_sub : ((A ∪ D' : Finset V) : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
          intro x hx
          rw [Finset.mem_coe] at hx
          have hxv : x ≠ v := by
            rintro rfl
            rcases Finset.mem_union.mp hx with hxA | hxD'
            · exact hvA hxA
            · exact hvD' hxD'
          simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
          refine ⟨hxv, fun hvx ↦ ?_⟩
          have hv_mem : v ∈ ((A ∪ insert v D' : Finset V) : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_self v D'))
          have hx_mem : x ∈ ((A ∪ insert v D' : Finset V) : Set V) :=
            Finset.mem_coe.mpr (hsub' hx)
          exact hAD_ind hv_mem hx_mem hxv.symm hvx
        obtain ⟨u, hvu, hu_ind⟩ := hshed v ((A ∪ D' : Finset V) : Set V) hAD'_sub hAD'_ind
        have hu_mem : u ∈ neighborFinsetOfFinite G v \ G.openNeighborFinset (A ∪ D') := by
          rw [Finset.mem_sdiff, mem_neighborFinsetOfFinite_iff, mem_openNeighborFinset_iff]
          refine ⟨hvu, ?_⟩
          rintro ⟨-, w, hw, hwu⟩
          exact hu_ind (Set.mem_insert u _)
            (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hw))
            (G.ne_of_adj hwu.symm) hwu.symm
        have hstep2 : G.differential (A ∪ D') ≤ G.differential (insert v (A ∪ D')) := by
          rw [differential_le_differential_insert_iff hAD'_sub]
          exact Finset.card_pos.mpr ⟨u, hu_mem⟩
        have hins_eq : insert v (A ∪ D') = A ∪ insert v D' := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [hins_eq] at hstep2
        exact hstep1.trans hstep2
    have hB_eq : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
    have hres := haux (B \ A) Finset.disjoint_sdiff (by rwa [hB_eq])
    rwa [hB_eq] at hres

/-- Let `G` be a nonempty well-covered finite graph without isolated vertices. Then the
following assertions are equivalent:
- `(a)` $G \in \mathbf{W}_2$;
- `(b)` the differential function $\partial$ is monotone on $\mathrm{Ind}(G)$;
- `(c)` $\mathrm{Shed}(G) = V(G)$;
- `(d)` no independent set $S \subseteq V(G)$ leaves an isolated vertex in $G_S$. -/
theorem theorem_th12 [Finite V] [Nonempty V] {G : SimpleGraph V} (hwc : G.IsWellCovered)
    (hnoiso : ∀ v : V, ¬ G.IsIsolated v) :
    (G.IsWpGraph 2 ↔ IsMonotoneDifferential G) ∧
    (IsMonotoneDifferential G ↔ G.sheddingSet = Set.univ) ∧
    (G.sheddingSet = Set.univ ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        ∀ x : {y : V // y ∈ (G.setClosedNeighborSet (S : Set V))ᶜ},
          ¬ (G.localize (S : Set V)).IsIsolated x) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hac : G.IsWpGraph 2 ↔ G.sheddingSet = Set.univ := by
    rw [isWpGraph_iff_forall_deleteVertex G le_rfl]
    constructor
    · intro h
      ext v
      refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
      obtain ⟨hGv, -⟩ := h v
      change G.IsShedding v
      rw [← isWellCovered_deleteVertex_iff hwc (hnoiso v)]
      have hex : ∃ w, G.Adj v w := by
        by_contra hno
        push Not at hno
        exact hnoiso v hno
      obtain ⟨w, hvw⟩ := hex
      have hne_v : Nonempty {x : V // x ≠ v} := ⟨⟨w, (G.ne_of_adj hvw).symm⟩⟩
      exact (@isWpGraph_one_iff_isWellCovered _ _ hne_v (G.deleteVertex v)).mp hGv
    · intro hshed v
      have hv_shed : G.IsShedding v := by
        have hv_mem : v ∈ G.sheddingSet := by rw [hshed]; exact Set.mem_univ v
        exact hv_mem
      have hwc_v : (G.deleteVertex v).IsWellCovered :=
        (isWellCovered_deleteVertex_iff hwc (hnoiso v)).mpr hv_shed
      have hne_v : Nonempty {x : V // x ≠ v} := by
        have hex : ∃ w, G.Adj v w := by
          by_contra hno
          push Not at hno
          exact hnoiso v hno
        obtain ⟨w, hvw⟩ := hex
        exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩⟩
      exact ⟨(@isWpGraph_one_iff_isWellCovered _ _ hne_v (G.deleteVertex v)).mpr hwc_v,
        hwc.indepNum_deleteVertex_eq (hnoiso v)⟩
  have hbc : IsMonotoneDifferential G ↔ G.sheddingSet = Set.univ := by
    rw [isMonotoneDifferential_iff_forall_isShedding]
    constructor
    · intro h
      ext v
      exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ h v⟩
    · intro h v
      have hv_mem : v ∈ G.sheddingSet := by rw [h]; exact Set.mem_univ v
      exact hv_mem
  have had : G.IsWpGraph 2 ↔
      ∀ S : Finset V, G.IsIndepSet (S : Set V) →
        ∀ x : {y : V // y ∈ (G.setClosedNeighborSet (S : Set V))ᶜ},
          ¬ (G.localize (S : Set V)).IsIsolated x := by
    constructor
    · intro hW2 S hS x
      have hS_lt : S.card < G.indepNum := by
        by_contra hge
        have hS_eq : S.card = G.indepNum := le_antisymm hS.card_le_indepNum (by omega)
        have hx_not_S : x.1 ∉ S := fun hxS ↦
          x.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inl hxS))
        have hins_ind : G.IsIndepSet ((insert x.1 S : Finset V) : Set V) := by
          intro a ha b hb hab
          rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact fun hxa ↦
              x.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨b, hb, hxa.symm⟩))
          · exact fun hax ↦
              x.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨a, ha, hax⟩))
          · exact hS ha hb hab
        have hle := hins_ind.card_le_indepNum
        rw [Finset.card_insert_of_notMem hx_not_S, hS_eq] at hle
        omega
      obtain ⟨hWp_S, -⟩ := hW2.localize hS hS_lt
      exact hWp_S.not_isIsolated le_rfl x
    · intro h
      rw [hac]
      ext v
      refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
      change G.IsShedding v
      have hcd := (theorem_G_minus_v hwc (hnoiso v)).2.2
      rw [← hcd]
      rintro ⟨S, hS_ind, hiso⟩
      let SG : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSG_coe : (SG : Set V) = Subtype.val ''
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) := by
        ext z; simp [SG]
      have hSG_ind : G.IsIndepSet (SG : Set V) := by
        intro a ha b hb hab
        rw [hSG_coe] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨w, hw, rfl⟩
        exact hS_ind hu hw (fun h' ↦ hab (congrArg Subtype.val h'))
      have hv_loc : v ∈ (G.setClosedNeighborSet (SG : Set V))ᶜ := by
        rw [hSG_coe]
        exact not_mem_setClosedNeighborSet_of_localizeVertex_subset S
      have hiso' : (G.localize (SG : Set V)).IsIsolated ⟨v, hv_loc⟩ := by
        have hv_loc0 : v ∈ (G.setClosedNeighborSet (Subtype.val ''
            (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ :=
          hSG_coe ▸ hv_loc
        have hiso0 := hiso hv_loc0
        intro y hy
        exact hiso0 ⟨y.1, hSG_coe ▸ y.2⟩ hy
      exact h SG hSG_ind ⟨v, hv_loc⟩ hiso'
  exact ⟨hac.trans hbc.symm, hbc, hac.symm.trans had⟩

/-- For a nonempty well-covered finite graph `G` without isolated vertices and with $\alpha(G) > 1$,
$G \in \mathbf{W}_2$ if and only if $G_v \in \mathbf{W}_2$ for every $v \in V(G)$. -/
theorem theorem_th12_a_iff_e [Finite V] [Nonempty V] {G : SimpleGraph V} (hwc : G.IsWellCovered)
    (hnoiso : ∀ v : V, ¬ G.IsIsolated v) (hα : 1 < G.indepNum) :
    G.IsWpGraph 2 ↔ ∀ v : V, (G.localizeVertex v).IsWpGraph 2 := by
  constructor
  · intro hW2 v
    exact hW2.localizeVertex hα v
  · intro hloc
    rw [isWpGraph_iff_forall_deleteVertex G le_rfl]
    intro v
    have hα_del : (G.deleteVertex v).indepNum = G.indepNum :=
      hwc.indepNum_deleteVertex_eq (hnoiso v)
    have hα_del_gt1 : 1 < (G.deleteVertex v).indepNum := by omega
    have hne_del : Nonempty {x : V // x ≠ v} := by
      have hex : ∃ w, G.Adj v w := by
        by_contra hno
        push Not at hno
        exact hnoiso v hno
      obtain ⟨w, hvw⟩ := hex
      exact ⟨⟨w, (G.ne_of_adj hvw).symm⟩⟩
    have hwc_del : (G.deleteVertex v).IsWellCovered := by
      rw [isWellCovered_iff_forall_localizeVertex hα_del_gt1]
      intro x
      obtain ⟨hwc_x, hα_x⟩ := (lemma_CP88a hα).mp hwc x.1
      by_cases hvx : G.Adj v x.1
      · let eIso := localizeDeleteVertexIsoOfAdj hvx
        refine ⟨eIso.isWellCovered_iff.mpr hwc_x, ?_⟩
        rw [((G.deleteVertex v).localizeVertex x).indepNum_congr eIso, hα_x, hα_del]
      · have hv_not : v ∉ G.closedNeighborSet x.1 := by
          simp only [mem_closedNeighborSet, not_or]
          exact ⟨fun h ↦ x.2 h.symm, fun h ↦ hvx h.symm⟩
        let eIso := localizeDeleteVertexIsoOfNotAdj hv_not
        obtain ⟨hWp_del_x, hα_del_x⟩ := (hloc x.1).deleteVertex le_rfl ⟨v, hv_not⟩
        have hne_del_x : Nonempty
            {z : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} // z ≠ ⟨v, hv_not⟩} := by
          have hcard_del_x := hWp_del_x.le_natCard
          exact (Nat.card_pos_iff.mp (by omega)).1
        have hwc_del_x : ((G.localizeVertex x.1).deleteVertex ⟨v, hv_not⟩).IsWellCovered :=
          (@isWpGraph_one_iff_isWellCovered _ _ hne_del_x _).mp hWp_del_x
        refine ⟨eIso.isWellCovered_iff.mpr hwc_del_x, ?_⟩
        rw [((G.deleteVertex v).localizeVertex x).indepNum_congr eIso, hα_del_x, hα_x, hα_del]
    exact ⟨(@isWpGraph_one_iff_isWellCovered _ _ hne_del (G.deleteVertex v)).mpr hwc_del, hα_del⟩

/-- Boundary witness for the vertex-localization condition in $\mathbf{W}_2$ characterizations:
$K_2$ is well-covered, has no isolated vertices, and lies in $\mathbf{W}_2$ (with
$\alpha(K_2) = 1$), yet every vertex localization $(K_2)_v$ is empty and therefore not in
$\mathbf{W}_2$. -/
theorem not_forall_localizeVertex_isWpGraph_two_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsWellCovered ∧
      (∀ v : Fin 2, ¬ (⊤ : SimpleGraph (Fin 2)).IsIsolated v) ∧
      (⊤ : SimpleGraph (Fin 2)).IsWpGraph 2 ∧
      ¬ ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).localizeVertex v).IsWpGraph 2 := by
  refine ⟨isWellCovered_top, ?_, isWpGraph_completeGraph (by omega) (by simp), ?_⟩
  · intro v hiso
    have h1v : (⊤ : SimpleGraph (Fin 2)).Adj v (1 - v) := by
      rw [top_adj]
      fin_cases v <;> decide
    exact hiso (1 - v) h1v
  · intro h
    have hle := (h 0).le_natCard
    have hemp :
        IsEmpty {x : Fin 2 // x ∈ ((⊤ : SimpleGraph (Fin 2)).closedNeighborSet 0)ᶜ} := by
      refine ⟨fun ⟨val, prop⟩ ↦ prop ?_⟩
      fin_cases val
      · exact Or.inl rfl
      · exact Or.inr (by decide)
    rw [@Nat.card_of_isEmpty _ hemp] at hle
    omega

/-- Single-vertex deletion characterization: for a nonempty finite graph `G` and $p \ge 2$,
$G \in \mathbf{W}_p$ if and only if $G - v \in \mathbf{W}_{p-1}$ and $\alpha(G - v) = \alpha(G)$
for every $v \in V(G)$. -/
theorem theorem_lem_equiv_a [Finite V] [Nonempty V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p) :
    G.IsWpGraph p ↔
      ∀ v : V, (G.deleteVertex v).IsWpGraph (p - 1) ∧
        (G.deleteVertex v).indepNum = G.indepNum :=
  isWpGraph_iff_forall_deleteVertex G hp

/-- Subset deletion characterization: for a finite graph `G` with $p \ge 2$ and
$|V(G)| \ge p - 1$, $G \in \mathbf{W}_p$ if and only if for every subset $A \subseteq V(G)$ of
size $p - 1$, $G - A$ is well-covered with $\alpha(G - A) = \alpha(G)$. -/
theorem theorem_lem_equiv_b [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p)
    (hpV : p - 1 ≤ Nat.card V) :
    G.IsWpGraph p ↔
      ∀ A : Finset V, A.card = p - 1 →
        (G.deleteVertices (A : Set V)).IsWellCovered ∧
          (G.deleteVertices (A : Set V)).indepNum = G.indepNum :=
  isWpGraph_iff_forall_deleteVertices_card G hp hpV

/-- Combined single-vertex and $(p - 1)$-subset deletion characterization of $\mathbf{W}_p$ for
$p \ge 2$ and $|V(G)| \ge p - 1$. -/
theorem theorem_lem_equiv [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p)
    (hpV : p - 1 ≤ Nat.card V) :
    (G.IsWpGraph p ↔
      ∀ v : V, (G.deleteVertex v).IsWpGraph (p - 1) ∧
        (G.deleteVertex v).indepNum = G.indepNum) ∧
    (G.IsWpGraph p ↔
      ∀ A : Finset V, A.card = p - 1 →
        (G.deleteVertices (A : Set V)).IsWellCovered ∧
          (G.deleteVertices (A : Set V)).indepNum = G.indepNum) := by
  have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  exact ⟨theorem_lem_equiv_a G hp, theorem_lem_equiv_b G hp hpV⟩

/-- Sharpness witness for the $(p - 1)$-subset deletion characterization when $|V(G)| < p - 1$:
for $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) and $p = 4$, there are no $3$-element vertex subsets of
$K_2$, so the subset-deletion condition holds vacuously while $K_2 \notin \mathbf{W}_4$. -/
theorem not_theorem_lem_equiv_b_card_lt_sub_one :
    let G : SimpleGraph (Fin 2) := ⊤
    (∀ A : Finset (Fin 2), A.card = 3 →
      (G.deleteVertices (A : Set (Fin 2))).IsWellCovered ∧
        (G.deleteVertices (A : Set (Fin 2))).indepNum = G.indepNum) ∧
      ¬ G.IsWpGraph 4 := by
  intro G
  refine ⟨fun A hA ↦ ?_, fun hW4 ↦ ?_⟩
  · have hle : A.card ≤ 2 := by
      simpa using (Finset.card_le_univ A)
    omega
  · have hcard := hW4.le_natCard
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

/-- Order bound for $\mathbf{W}_p$: if $G \in \mathbf{W}_p$, then $p \cdot \alpha(G) \le n(G)$. -/
theorem lemma_lem_key_a_le [Finite V] {G : SimpleGraph V} {p : ℕ} (hG : G.IsWpGraph p) :
    p * G.indepNum ≤ Nat.card V :=
  hG.mul_indepNum_le_card

/-- Order-equality characterization for $\mathbf{W}_p$: for $G \in \mathbf{W}_p$,
$n(G) = p \cdot \alpha(G)$ if and only if `G` is the disjoint union of $\alpha(G)$ complete
graphs, each on $p$ vertices. -/
theorem lemma_lem_key_a_eq [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hG : G.IsWpGraph p) :
    Nat.card V = p * G.indepNum ↔
      ∃ f : V ≃ Fin G.indepNum × Fin p,
        ∀ u v : V, G.Adj u v ↔ (f u).1 = (f v).1 ∧ (f u).2 ≠ (f v).2 := by
  classical
  constructor
  · intro hcard
    have hne : Nonempty V := hG.nonempty
    have : Fintype V := Fintype.ofFinite V
    set α := G.indepNum
    obtain ⟨S₀, hS₀⟩ := G.maximumIndepSet_exists
    have hS₀_card : S₀.card = α := maximumIndepSet_card_eq_indepNum S₀ hS₀
    have hα_pos : 1 ≤ α := by
      obtain ⟨v₀⟩ := hne
      exact (by simp : G.IsIndepSet (({v₀} : Finset V) : Set V)).card_le_indepNum
    let eS₀ : Fin α ≃ S₀ := Fintype.equivOfCardEq (by simp [hS₀_card])
    let T : Fin α → Finset V := fun k ↦ S₀.erase (eS₀ k).1
    have hT_ind : ∀ k, G.IsIndepSet (T k : Set V) := fun k ↦
      hS₀.isIndepSet.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    have hT_card : ∀ k, (T k).card = α - 1 := fun k ↦ by
      rw [Finset.card_erase_of_mem (eS₀ k).2, hS₀_card]
    have hT_lt : ∀ k, (T k).card < α := fun k ↦ by
      rw [hT_card k]; omega
    have hloc_props : ∀ k, (G.localize (T k : Set V)).IsWpGraph p ∧
        (G.localize (T k : Set V)).indepNum = 1 := fun k ↦ by
      obtain ⟨hWp_k, hα_k⟩ := hG.localize (hT_ind k) (hT_lt k)
      rw [hT_card k] at hα_k
      exact ⟨hWp_k, by omega⟩
    let C : Fin α → Finset V := fun k ↦
      Finset.univ.filter fun y : V ↦ y ∈ (G.setClosedNeighborSet (T k : Set V))ᶜ
    have hC_card_ge : ∀ k, p ≤ (C k).card := fun k ↦ by
      have hle := (hloc_props k).1.le_natCard
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle
      exact hle
    have hC_clique : ∀ k, G.IsClique (C k : Set V) := fun k u hu v hv huv ↦ by
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      let P : Finset {y : V // y ∈ (G.setClosedNeighborSet (T k : Set V))ᶜ} :=
        {⟨u, hu.2⟩, ⟨v, hv.2⟩}
      have hP_ne : (⟨u, hu.2⟩ : {y : V // y ∈ (G.setClosedNeighborSet (T k : Set V))ᶜ}) ≠
          ⟨v, hv.2⟩ :=
        fun h ↦ huv (congrArg Subtype.val h)
      have hP_ind : (G.localize (T k : Set V)).IsIndepSet
          (P : Set {y : V // y ∈ (G.setClosedNeighborSet (T k : Set V))ᶜ}) := by
        intro a ha b hb hab
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hnot
        · exact fun h ↦ hnot h.symm
        · exact (hab rfl).elim
      have hle := hP_ind.card_le_indepNum
      rw [Finset.card_pair hP_ne, (hloc_props k).2] at hle
      omega
    have hC_disj : Pairwise (Function.onFun Disjoint C) := fun k₁ k₂ hne_k ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_filter] at hy1 hy2
      have hy_not_S₀ : y ∉ S₀ := by
        intro hyS₀
        let j : Fin α := eS₀.symm ⟨y, hyS₀⟩
        have hjy : (eS₀ j).1 = y := by simp [j]
        by_cases hjk1 : j = k₁
        · subst hjk1
          have hyT2 : y ∈ T k₂ := Finset.mem_erase.mpr
            ⟨fun h ↦ hne_k (eS₀.injective (Subtype.ext (hjy.trans h))), hyS₀⟩
          exact hy2.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inl hyT2))
        · have hyT1 : y ∈ T k₁ := Finset.mem_erase.mpr
            ⟨fun h ↦ hjk1 (eS₀.injective (Subtype.ext (hjy.trans h))), hyS₀⟩
          exact hy1.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inl hyT1))
      have hins_ind : G.IsIndepSet ((insert y S₀ : Finset V) : Set V) := by
        intro a ha b hb hab
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        have hno_nbr : ∀ z ∈ S₀, ¬ G.Adj y z := by
          intro z hzS₀ hyz
          let j : Fin α := eS₀.symm ⟨z, hzS₀⟩
          have hjz : (eS₀ j).1 = z := by simp [j]
          by_cases hjk1 : j = k₁
          · subst hjk1
            have hzT2 : z ∈ T k₂ := Finset.mem_erase.mpr
              ⟨fun h ↦ hne_k (eS₀.injective (Subtype.ext (hjz.trans h))), hzS₀⟩
            exact hy2.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨z, hzT2, hyz.symm⟩))
          · have hzT1 : z ∈ T k₁ := Finset.mem_erase.mpr
              ⟨fun h ↦ hjk1 (eS₀.injective (Subtype.ext (hjz.trans h))), hzS₀⟩
            exact hy1.2 ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨z, hzT1, hyz.symm⟩))
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hno_nbr b hb
        · exact fun h ↦ hno_nbr a ha h.symm
        · exact hS₀.isIndepSet ha hb hab
      have hle := hins_ind.card_le_indepNum
      rw [Finset.card_insert_of_notMem hy_not_S₀, hS₀_card] at hle
      omega
    have hcard_fintype : Fintype.card V = p * α := by
      rw [← Nat.card_eq_fintype_card, hcard]
    have hsum_eq : ∑ k : Fin α, (C k).card = α * p := by
      have hle_univ : (Finset.univ.biUnion C).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hC_disj hij), hcard_fintype,
        Nat.mul_comm p α] at hle_univ
      have hge_sum : α * p ≤ ∑ k : Fin α, (C k).card := by
        have h1 : ∑ _k : Fin α, p ≤ ∑ k : Fin α, (C k).card :=
          Finset.sum_le_sum fun k _ ↦ hC_card_ge k
        simpa using h1
      omega
    have hC_card : ∀ k, (C k).card = p := by
      intro k
      by_contra hne_p
      have hlt : p < (C k).card := Nat.lt_of_le_of_ne (hC_card_ge k) (Ne.symm hne_p)
      have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hC_card_ge i) ⟨k, Finset.mem_univ k, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have hbiUnion_univ : Finset.univ.biUnion C = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hC_disj hij), hsum_eq,
        hcard_fintype, mul_comm]
    have hex_C : ∀ y : V, ∃ k : Fin α, y ∈ C k := fun y ↦ by
      have hy : y ∈ Finset.univ.biUnion C := by rw [hbiUnion_univ]; exact Finset.mem_univ y
      rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyk⟩
      exact ⟨k, hyk⟩
    have huniq_C : ∀ {y : V} {k₁ k₂ : Fin α}, y ∈ C k₁ → y ∈ C k₂ → k₁ = k₂ := by
      intro y k₁ k₂ hy1 hy2
      by_contra hne_k
      exact Finset.disjoint_left.mp (hC_disj hne_k) hy1 hy2
    have hno_cross : ∀ {k : Fin α} {u v : V}, u ∈ C k → G.Adj u v → v ∈ C k := by
      intro k u v hu huv
      by_cases hα1 : α = 1
      · obtain ⟨k', hvk'⟩ := hex_C v
        have hkk' : k' = k := by
          have : Subsingleton (Fin α) := Fin.subsingleton_iff_le_one.mpr (by omega)
          exact Subsingleton.elim k' k
        rwa [hkk'] at hvk'
      · have hα_gt1 : 1 < G.indepNum := by omega
        have hwc : G.IsWellCovered :=
          (@isWpGraph_one_iff_isWellCovered _ _ hne G).mp (hG.anti le_rfl hG.one_le)
        obtain ⟨_, hα_u⟩ := (lemma_CP88a hα_gt1).mp hwc u
        have hWp_u : (G.localizeVertex u).IsWpGraph p := hG.localizeVertex hα_gt1 u
        have hmul_u := hWp_u.mul_indepNum_le_card
        have hα_eq : α = G.indepNum := rfl
        rw [hα_u, ← hα_eq, Nat.card_eq_fintype_card, Fintype.card_subtype] at hmul_u
        let Nu : Finset V := Finset.univ.filter fun w : V ↦ w ∈ G.closedNeighborSet u
        have hpart_u : Nu.card +
            (Finset.univ.filter fun w : V ↦ w ∈ (G.closedNeighborSet u)ᶜ).card = p * α := by
          have hc : (Finset.univ.filter fun w : V ↦ w ∈ (G.closedNeighborSet u)ᶜ) =
              Finset.univ.filter fun w : V ↦ ¬ w ∈ G.closedNeighborSet u := by
            ext w; simp
          rw [hc,
            Finset.card_filter_add_card_filter_not (fun w : V ↦ w ∈ G.closedNeighborSet u),
            Finset.card_univ, hcard_fintype, Nat.mul_comm]
        have hNu_le : Nu.card ≤ p := by
          have hmul_eq : p * (α - 1) + p = p * α := by
            obtain ⟨m, hm⟩ : ∃ m, α = m + 1 := ⟨α - 1, by omega⟩
            rw [hm]
            simp [Nat.mul_add]
          have hle_sum : Nu.card + p * (α - 1) ≤ p * α := by
            calc Nu.card + p * (α - 1)
                ≤ Nu.card + (Finset.univ.filter fun w : V ↦
                    w ∈ (G.closedNeighborSet u)ᶜ).card := Nat.add_le_add_left hmul_u _
              _ = p * α := hpart_u
          linarith
        have hCk_sub_Nu : C k ⊆ Nu := by
          intro w hw
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr (hC_clique k hu hw (Ne.symm hwu))
        have hCk_eq_Nu : C k = Nu :=
          Finset.eq_of_subset_of_card_le hCk_sub_Nu (by rw [hC_card k]; exact hNu_le)
        rw [hCk_eq_Nu, Finset.mem_filter]
        exact ⟨Finset.mem_univ v, Or.inr huv⟩
    choose row hrow using hex_C
    let eC : ∀ k : Fin α, Fin p ≃ C k := fun k ↦
      Fintype.equivOfCardEq (by simp [hC_card k])
    let col : V → Fin p := fun y ↦ (eC (row y)).symm ⟨y, hrow y⟩
    have hcol_spec : ∀ (k : Fin α) (j : Fin p),
        row (eC k j).1 = k ∧ col (eC k j).1 = j := by
      intro k j
      have hk : row (eC k j).1 = k := huniq_C (hrow (eC k j).1) (eC k j).2
      refine ⟨hk, ?_⟩
      have haux : ∀ (k' : Fin α) (y : C k'),
          y.1 = (eC k j).1 → k' = k → (eC k').symm y = j := by
        rintro k' y hy rfl
        have hy_eq : y = eC k' j := Subtype.ext hy
        rw [hy_eq]
        exact (eC k').symm_apply_apply j
      exact haux (row (eC k j).1) ⟨(eC k j).1, hrow (eC k j).1⟩ rfl hk
    let f : V ≃ Fin α × Fin p :=
      { toFun := fun y ↦ (row y, col y)
        invFun := fun q ↦ (eC q.1 q.2).1
        left_inv := fun y ↦ by
          dsimp only [col]
          exact congrArg Subtype.val ((eC (row y)).apply_symm_apply ⟨y, hrow y⟩)
        right_inv := fun ⟨k, j⟩ ↦
          Prod.ext (hcol_spec k j).1 (hcol_spec k j).2 }
    refine ⟨f, fun u v ↦ ?_⟩
    constructor
    · intro huv
      have hv_row : v ∈ C (row u) := hno_cross (hrow u) huv
      have hrow_eq : row u = row v := huniq_C hv_row (hrow v)
      refine ⟨hrow_eq, fun hcol ↦ G.ne_of_adj huv ?_⟩
      have hfeq : f u = f v := Prod.ext hrow_eq hcol
      exact f.injective hfeq
    · rintro ⟨hrow_eq, hcol_ne⟩
      have hv_row : v ∈ C (row u) := by
        have h1 : (f u).1 = (f v).1 := hrow_eq
        dsimp only [f, Equiv.coe_fn_mk] at h1
        rw [h1]
        exact hrow v
      have huv_ne : u ≠ v := by
        rintro rfl
        exact hcol_ne rfl
      exact hC_clique (row u) (hrow u) hv_row huv_ne
  · rintro ⟨f, _⟩
    rw [Nat.card_congr f, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Minimum degree bound for connected non-complete graphs in $\mathbf{W}_p$: if $p \ge 2$ and
$G \in \mathbf{W}_p$ is connected and non-complete, then every vertex of `G` has degree at
least `p`. -/
theorem lemma_lem_key_b [Finite V] {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p)
    (hG : G.IsWpGraph p) (hconn : G.Connected) (hneTop : G ≠ ⊤)
    (v : V) [Fintype (G.neighborSet v)] :
    p ≤ G.degree v :=
  hG.le_degree_of_connected_of_ne_top hp hconn hneTop v

/-- Disjoint extension by complementary independent sets: if $G \in \mathbf{W}_p$ and `A` is a
non-maximum independent set in `G`, there exist `p` pairwise disjoint independent sets
$B_1, \ldots, B_p$ disjoint from `A` such that $A \cup B_i$ is a maximum independent set of `G`
for each `i`. -/
theorem theorem_th1_a [Finite V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ} (hG : G.IsWpGraph p)
    {A : Finset V} (hAind : G.IsIndepSet (A : Set V)) (hAlt : A.card < G.indepNum) :
    ∃ B : Fin p → Finset V,
      Pairwise (Function.onFun Disjoint B) ∧
      ∀ i, Disjoint A (B i) ∧ G.IsNIndepSet G.indepNum (A ∪ B i) :=
  hG.exists_pairwiseDisjoint_sup_isNIndepSet hAind hAlt

/-- Disjoint avoidance by maximum independent sets: if $p \ge 2$, $G \in \mathbf{W}_p$, and `A`
is a non-maximum independent set in `G`, there exist $p - 1$ pairwise disjoint maximum independent
sets $S_1, \ldots, S_{p-1}$ disjoint from `A`. -/
theorem theorem_th1_b [Finite V] {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p)
    (hG : G.IsWpGraph p) {A : Finset V} (hAind : G.IsIndepSet (A : Set V))
    (hAlt : A.card < G.indepNum) :
    ∃ S : Fin (p - 1) → Finset V,
      (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      ∀ i, Disjoint A (S i) :=
  hG.exists_pairwiseDisjoint_disjoint_isNIndepSet hp hAind hAlt

/-- Combined disjoint-extension and disjoint-avoidance theorems for non-maximum independent sets in
$\mathbf{W}_p$ graphs ($p \ge 2$). -/
theorem theorem_th1 [Finite V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p)
    (hG : G.IsWpGraph p) {A : Finset V} (hAind : G.IsIndepSet (A : Set V))
    (hAlt : A.card < G.indepNum) :
    (∃ B : Fin p → Finset V,
      Pairwise (Function.onFun Disjoint B) ∧
      ∀ i, Disjoint A (B i) ∧ G.IsNIndepSet G.indepNum (A ∪ B i)) ∧
    (∃ S : Fin (p - 1) → Finset V,
      (∀ i, G.IsNIndepSet G.indepNum (S i)) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      ∀ i, Disjoint A (S i)) :=
  ⟨theorem_th1_a hG hAind hAlt, theorem_th1_b hp hG hAind hAlt⟩

/-- Single-vertex localization stability for $\mathbf{W}_p$: if $G \in \mathbf{W}_p$ and
$\alpha(G) > 1$, then $G_x \in \mathbf{W}_p$ for every $x \in V(G)$. -/
theorem lemma_key2_a [Finite V] {G : SimpleGraph V} {p : ℕ} (hG : G.IsWpGraph p)
    (hα : 1 < G.indepNum) (x : V) :
    (G.localizeVertex x).IsWpGraph p :=
  hG.localizeVertex hα x

/-- Independent-set localization stability for $\mathbf{W}_p$: if $G \in \mathbf{W}_p$ and `S` is
an independent set of `G` with $|S| < \alpha(G)$, then $G_S \in \mathbf{W}_p$ with
$\alpha(G_S) + |S| = \alpha(G)$, and if $p > 1$ then $G_S$ has no isolated vertices. -/
theorem lemma_key2_b [Finite V] {G : SimpleGraph V} {p : ℕ} (hG : G.IsWpGraph p)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hcard : S.card < G.indepNum) :
    (G.localize (S : Set V)).IsWpGraph p ∧
      (G.localize (S : Set V)).indepNum + S.card = G.indepNum ∧
      (1 < p → ∀ x : {y : V // y ∈ (G.setClosedNeighborSet (S : Set V))ᶜ},
        ¬ (G.localize (S : Set V)).IsIsolated x) := by
  obtain ⟨hWp, hα⟩ := hG.localize hS hcard
  exact ⟨hWp, hα, fun hp x ↦ hWp.not_isIsolated hp x⟩

end SectionTwo

end Papers.arxiv_2509_03847
