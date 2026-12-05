module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00149.Defs
public import Papers.arxiv_2510_00149.OddTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# General Upper Bounds on Color Reversal and Bicoloration Transformation

This module formalizes under standard Lean axioms the general upper bounds on color reversal
numbers and arbitrary bicoloration transformations in bicolored graphs under local inversions
(`arXiv:2510.00149v1`, Section 3):

* **Induced-$P_3$ and single-vertex reversals**: 8-move endpoint reversal
  `localInversionSeq_inducedP3_ends` ($B_{cabababc} = B^{\{a, b\}}$), 7-move single-endpoint
  reversal `localInversionSeq_inducedP3_end` ($B_{cabacba} = B^a$), and universal 7-move
  single-vertex reversal `exists_localInversionSeq_single_seven` on connected graphs of order
  $n \ge 3$.
* **Induced odd trees**: exact $(4|S| - 4)$-move selective color reversal of any induced odd tree
  $S$ on at least $4$ vertices ending (`exists_localInversionSeq_inducedOddTree_end`) or starting
  (`exists_localInversionSeq_inducedOddTree_start`) at a prescribed vertex $r \in S$.
* **Connected induced subgraphs**: $(4|S| - 4)$-move selective color reversal of even-order
  connected induced subgraphs (`exists_localInversionSeq_even_induced_end`,
  `exists_localInversionSeq_even_induced_start`) via Scott's Perfect Forest Theorem, and
  $(4|S| - 3)$-move selective color reversal of odd-order connected induced subgraphs on at least
  $5$ vertices (`exists_localInversionSeq_odd_induced`).
* **Global color reversal bounds**: $\mathrm{cr}(G) \le 4n - 4$ for even $n \ge 2$
  (`colorReversalNumber_le_of_even`), $\mathrm{cr}(G) \le 4n - 3$ for odd $n \ge 2$
  (`colorReversalNumber_le_of_odd`), their combined statement `colorReversalNumber_le_main`, and
  $\mathrm{cr}(G) \le 4n - 3t$ for graphs without isolated vertices on $t \ge 2$ components
  (`colorReversalNumber_le_of_no_isolated`).
* **Arbitrary bicoloration transformations**: transforming $(G, \beta)$ into $(G, \beta')$ in at
  most $\lfloor (11n - 3)/2 \rfloor$ local inversions on connected graphs of order $n \ge 2$
  (`exists_localInversionSeq_transform`, `exists_localInversionSeq_transform_bicolored`) and at
  most $\lfloor (11n - 3t)/2 \rfloor$ local inversions on graphs without isolated vertices
  (`exists_localInversionSeq_transform_of_no_isolated`).
* **Sharpness witness on $K_4$**: potential-invariant proof that flipping two vertices on $K_4$
  requires at least $6$ local inversions
  (`not_exists_localInversionSeq_completeGraph_fin4_pair_le_five`,
  `exists_localInversionSeq_completeGraph_fin4_pair_six`).

## Main declarations

* `Papers.arxiv_2510_00149.localInversionSeq_inducedP3_ends`
* `Papers.arxiv_2510_00149.localInversionSeq_inducedP3_end`
* `Papers.arxiv_2510_00149.exists_localInversionSeq_single_seven`
* `Papers.arxiv_2510_00149.exists_localInversionSeq_inducedOddTree_end`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_inducedOddTree_start`
* `Papers.arxiv_2510_00149.exists_localInversionSeq_even_induced_end`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_even_induced_start`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_odd_induced`
* `Papers.arxiv_2510_00149.colorReversalNumber_le_of_even`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_of_odd`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_main`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_of_no_isolated`
* `Papers.arxiv_2510_00149.exists_localInversionSeq_transform`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_transform_bicolored`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_transform_of_no_isolated`
* `Papers.arxiv_2510_00149.not_exists_localInversionSeq_completeGraph_fin4_pair_le_five`,
  `Papers.arxiv_2510_00149.exists_localInversionSeq_completeGraph_fin4_pair_six`

## Source correspondence

* `arXiv:2510.00149v1`, Section 3 (`\label{Section_3}`, lines 326–710).
* `\label{color_reversal_path_ends}`: `localInversionSeq_inducedP3_ends`.
* `\label{p_3_end_reversal}`: `localInversionSeq_inducedP3_end`.
* `\label{single}`: `exists_localInversionSeq_single_seven`.
* `\label{lem_T_r_end}`: `exists_localInversionSeq_inducedOddTree_end`.
* `\label{lem_T_r_start}`: `exists_localInversionSeq_inducedOddTree_start`.
* `\label{lemma:even_v_end}`: `exists_localInversionSeq_even_induced_end`.
* `\label{lemma:even_v_start}`: `exists_localInversionSeq_even_induced_start`.
* `\label{lemma:odd}`: `exists_localInversionSeq_odd_induced`.
* `\label{thm:main}`: `colorReversalNumber_le_of_even`, `colorReversalNumber_le_of_odd`,
  `colorReversalNumber_le_main`.
* `\label{main:cor}`: `colorReversalNumber_le_of_no_isolated`.
* `\label{transform}`: `exists_localInversionSeq_transform`,
  `exists_localInversionSeq_transform_bicolored`.
* `\label{cor:transform}`: `exists_localInversionSeq_transform_of_no_isolated`.

## Formalization Notes

* In `arXiv:2510.00149v1`, Section 3, proof of `\label{transform}` (lines 674–678), the
  intermediate Strategy (1) bound writes $p \le 7 i_1 + \max\{4(n_1 - i_1) - 3, 0\}$ by applying
  `\label{thm:main}` to $G_1 - I_1$ inside $G$, whereas `\label{thm:main}` bounds global color
  reversal of standalone graphs (lifting to an ambient graph only for edge-closed subsets, while
  `\label{lemma:even_v_end}` and `\label{lemma:odd}` for non-edge-closed connected induced
  subgraphs require even order $\ge 4$ or odd order $\ge 5$, leaving non-isolated components $C$ of
  $G_1$ of order $2$ or $3$ uncovered by $4|V(C)| - 3$). On $G = K_4$ with $V_0 = \{0, 3\}$ and
  $V_1 = \{1, 2\}$ ($n = 4$, $n_0 = n_1 = 2$, $i_1 = 0$), that intermediate expression evaluates to
  $5$, whereas `not_exists_localInversionSeq_completeGraph_fin4_pair_le_five` and
  `exists_localInversionSeq_completeGraph_fin4_pair_six` show the minimum local-inversion word
  length is $6$. Meanwhile, the outer bound $p \le 7 n_1$ holds directly via `\label{single}`, so
  `\label{transform}` and `\label{cor:transform}` hold unchanged.
-/

public section

namespace Papers.arxiv_2510_00149

/-! ### 1. Induced-$P_3$ Reversal and Single-Vertex 7-Move Reversal -/

section InducedP3AndSingle

/-- In any bicolored graph `B`, if `c` is adjacent to distinct non-adjacent vertices `a` and `b`
(so `a - c - b` is an induced $P_3$), the 8-move word `[c, a, b, a, b, a, b, c]` flips the colors
of `a` and `b` while preserving the underlying graph: `B_{cabababc} = B^{{a, b}}`. -/
theorem localInversionSeq_inducedP3_ends {V : Type*} (B : BicoloredGraph V) {a b c : V}
    (hab_ne : a ≠ b) (hca : B.graph.Adj c a) (hcb : B.graph.Adj c b)
    (hnab : ¬ B.graph.Adj a b) :
    B.localInversionSeq [c, a, b, a, b, a, b, c] = B.colorFlip {a, b} := by
  have hab' : (B.localInversion c).graph.Adj a b := by
    rw [localInversion_graph, localComplement_adj]
    exact ⟨hab_ne, ⟨fun h ↦ False.elim (hnab h), fun h ↦ False.elim (h ⟨hca, hcb⟩)⟩⟩
  change ((B.localInversion c).localInversionSeq ([a, b, a, b, a, b] ++ [c])) = B.colorFlip {a, b}
  rw [localInversionSeq_concat, localInversionSeq_edge_reversal _ hab', localInversion_colorFlip,
    localInversion_localInversion]

/-- In any bicolored graph `B`, if `c` is adjacent to distinct non-adjacent vertices `a` and `b`
(so `a - c - b` is an induced $P_3$), the 7-move word `[c, a, b, a, c, b, a]` flips only the color
of `a` while preserving all other colors and the underlying graph: `B_{cabacba} = B^a`. -/
theorem localInversionSeq_inducedP3_end {V : Type*} (B : BicoloredGraph V) {a b c : V}
    (hab_ne : a ≠ b) (hca : B.graph.Adj c a) (hcb : B.graph.Adj c b)
    (hnab : ¬ B.graph.Adj a b) :
    B.localInversionSeq [c, a, b, a, c, b, a] = B.colorFlipVertex a := by
  have hab' : (B.localInversion c).graph.Adj a b := by
    rw [localInversion_graph, localComplement_adj]
    exact ⟨hab_ne, ⟨fun h ↦ False.elim (hnab h), fun h ↦ False.elim (h ⟨hca, hcb⟩)⟩⟩
  have hbc' : (B.localInversion c).graph.Adj b c := by simpa using hcb.symm
  have hac' : (B.localInversion c).graph.Adj a c := by simpa using hca.symm
  calc
    B.localInversionSeq [c, a, b, a, c, b, a]
      = B.localInversionSeq ([c, a, b, a, c, b, a] ++ [c, c] ++ []) := by
        rw [localInversionSeq_cancel_dup]; simp
    _ = ((B.localInversion c).localInversionSeq [a, b, a, c, b, a, c]).localInversion c := by
        simp [List.cons_append]
    _ = B.colorFlipVertex a := by
        rw [localInversionSeq_triangle_reversal _ hab' hbc' hac', colorFlipVertex_def,
          localInversion_colorFlip, localInversion_localInversion, ← colorFlipVertex_def]

private lemma localInversion_eq_colorFlipVertex_of_unique_neighbor {V : Type*}
    (B : BicoloredGraph V) {a c : V} (hca : B.graph.Adj c a)
    (huniq : ∀ b : V, B.graph.Adj c b → b = a) :
    B.localInversion c = B.colorFlipVertex a := by
  refine BicoloredGraph.ext ?_ (funext fun x ↦ ?_)
  · ext x y
    rw [localInversion_graph, colorFlipVertex_def, colorFlip_graph, localComplement_adj]
    exact ⟨fun ⟨hne, hiff⟩ ↦
        hiff.mpr fun ⟨hcx, hcy⟩ ↦ hne ((huniq x hcx).trans (huniq y hcy).symm),
      fun hxy ↦ ⟨hxy.ne,
        ⟨fun _ ⟨hcx, hcy⟩ ↦ hxy.ne ((huniq x hcx).trans (huniq y hcy).symm), fun _ ↦ hxy⟩⟩⟩
  · rw [localInversion_coloring, colorFlipVertex_def, colorFlip_coloring]
    by_cases hxa : x = a
    · subst hxa
      rw [bicolorationStep_of_adj _ hca, colorFlipMap_of_mem _ (Set.mem_singleton x)]
    · rw [bicolorationStep_of_not_adj _ fun hcx ↦ hxa (huniq x hcx),
        colorFlipMap_of_not_mem _ (by simpa using hxa)]

private lemma exists_localInversionSeq_single_seven_of_two_le {V : Type*} [Fintype V]
    (B : BicoloredGraph V) (hconn : B.graph.Connected) (hcard : 2 ≤ Fintype.card V) (a : V) :
    ∃ w : List V, w.length = 7 ∧ B.localInversionSeq w = B.colorFlipVertex a := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨c, hac⟩ := hconn.preconnected.exists_adj_of_nontrivial a
  have hca : B.graph.Adj c a := hac.symm
  by_cases hother : ∃ b : V, b ≠ a ∧ B.graph.Adj c b
  · obtain ⟨b, hba, hcb⟩ := hother
    by_cases hab : B.graph.Adj a b
    · exact ⟨[a, b, a, c, b, a, c], rfl, localInversionSeq_triangle_reversal B hab hcb.symm hac⟩
    · exact ⟨[c, a, b, a, c, b, a], rfl, localInversionSeq_inducedP3_end B hba.symm hca hcb hab⟩
  · have huniq : ∀ b : V, B.graph.Adj c b → b = a := fun b hcb ↦ by
      by_contra hne
      exact hother ⟨b, hne, hcb⟩
    refine ⟨[c, c, c, c, c, c, c], rfl, ?_⟩
    simpa using localInversion_eq_colorFlipVertex_of_unique_neighbor B hca huniq

/-- In any connected graph on at least `3` vertices, the color of any chosen vertex `a` can be
reversed in exactly `7` local inversions while preserving all other colors and the underlying
graph. -/
theorem exists_localInversionSeq_single_seven {V : Type*} [Fintype V] (B : BicoloredGraph V)
    (hconn : B.graph.Connected) (hcard : 3 ≤ Fintype.card V) (a : V) :
    ∃ w : List V, w.length = 7 ∧ B.localInversionSeq w = B.colorFlipVertex a :=
  exists_localInversionSeq_single_seven_of_two_le B hconn (Nat.le_of_succ_le hcard) a

end InducedP3AndSingle

/-! ### 2. Selective Color Reversal of Induced Odd Trees -/

private lemma biUnion_list_cons {α β : Type*} (a : α) (l : List α) (f : α → Set β) :
    (⋃ x ∈ a :: l, f x) = f a ∪ (⋃ x ∈ l, f x) := by
  ext y
  rw [Set.mem_iUnion₂, Set.mem_union]
  constructor
  · rintro ⟨x, hx, hy⟩
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact Or.inl hy
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxl, hy⟩)
  · rintro (hy | hy)
    · exact ⟨a, List.mem_cons_self, hy⟩
    · obtain ⟨x, hxl, hy⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨x, List.mem_cons_of_mem a hxl, hy⟩

section InducedOddTree

private def p3PieceWord {V : Type*} {S : Set V} {k : ℕ} (p3 : Fin k → S × S × S) (i : Fin k) :
    List V :=
  [(p3 i).2.1.1, (p3 i).1.1, (p3 i).2.2.1, (p3 i).1.1,
    (p3 i).2.2.1, (p3 i).1.1, (p3 i).2.2.1, (p3 i).2.1.1]

private def p3PieceEndsSet {V : Type*} {S : Set V} {k : ℕ} (p3 : Fin k → S × S × S) (i : Fin k) :
    Set V :=
  {(p3 i).1.1, (p3 i).2.2.1}

private lemma p3PieceWord_length {V : Type*} {S : Set V} {k : ℕ} (p3 : Fin k → S × S × S)
    (i : Fin k) :
    (p3PieceWord p3 i).length = 8 := rfl

private lemma p3PieceWord_mem {V : Type*} {S : Set V} {k : ℕ} (p3 : Fin k → S × S × S) (i : Fin k)
    {u : V} (hu : u ∈ p3PieceWord p3 i) :
    u ∈ S := by
  simp only [p3PieceWord, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(p3 i).2.1.2, (p3 i).1.2, (p3 i).2.2.2, (p3 i).1.2,
    (p3 i).2.2.2, (p3 i).1.2, (p3 i).2.2.2, (p3 i).2.1.2]

private lemma localInversionSeq_p3PieceWord {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hacyc : (B.graph.induce S).IsAcyclic) {r' v' : S}
    {p3 : Fin ((Nat.card S - 2) / 2) → S × S × S}
    (hP : IsOddTreeP3Partition (B.graph.induce S) r' v' p3)
    (i : Fin ((Nat.card S - 2) / 2)) :
    B.localInversionSeq (p3PieceWord p3 i) = B.colorFlip (p3PieceEndsSet p3 i) := by
  have hne : (p3 i).1.1 ≠ (p3 i).2.2.1 := fun h ↦ hP.ends_ne i (Subtype.ext h)
  have hcx : B.graph.Adj (p3 i).2.1.1 (p3 i).1.1 := (hP.isTreeChild_left i).1
  have hcy : B.graph.Adj (p3 i).2.1.1 (p3 i).2.2.1 := (hP.isTreeChild_right i).1
  have hnxy : ¬ B.graph.Adj (p3 i).1.1 (p3 i).2.2.1 := hP.not_adj_ends hacyc i
  exact localInversionSeq_inducedP3_ends B hne hcx hcy hnxy

private lemma disjoint_p3PieceEndsSet {V : Type*} {G : SimpleGraph V} {S : Set V} {r' v' : S}
    {p3 : Fin ((Nat.card S - 2) / 2) → S × S × S}
    (hP : IsOddTreeP3Partition (G.induce S) r' v' p3)
    {i j : Fin ((Nat.card S - 2) / 2)} (hij : i ≠ j) :
    Disjoint (p3PieceEndsSet p3 i) (p3PieceEndsSet p3 j) := by
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ hij ?_
  have hzS : z ∈ S := by
    rcases hzi with rfl | hzy
    · exact (p3 i).1.2
    · exact Set.mem_singleton_iff.mp hzy ▸ (p3 i).2.2.2
  have hi' : (⟨z, hzS⟩ : S) ∈ p3PartitionPieceEnds r' v' p3 (some i) := by
    rw [p3PartitionPieceEnds_some]
    simpa [p3PieceEndsSet, Subtype.ext_iff] using hzi
  have hj' : (⟨z, hzS⟩ : S) ∈ p3PartitionPieceEnds r' v' p3 (some j) := by
    rw [p3PartitionPieceEnds_some]
    simpa [p3PieceEndsSet, Subtype.ext_iff] using hzj
  exact Option.some.inj ((hP.existsUnique_piece_of_end ⟨z, hzS⟩).unique hi' hj')

private lemma disjoint_rootEnds_p3PieceEndsSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    {r' v' : S} {p3 : Fin ((Nat.card S - 2) / 2) → S × S × S}
    (hP : IsOddTreeP3Partition (G.induce S) r' v' p3)
    (i : Fin ((Nat.card S - 2) / 2)) :
    Disjoint ({r'.1, v'.1} : Set V) (p3PieceEndsSet p3 i) := by
  refine Set.disjoint_left.mpr fun z hzr hzi ↦ ?_
  have hzS : z ∈ S := by
    rcases hzr with rfl | hzv
    · exact r'.2
    · exact Set.mem_singleton_iff.mp hzv ▸ v'.2
  have hnone : (⟨z, hzS⟩ : S) ∈ p3PartitionPieceEnds r' v' p3 none := by
    rw [p3PartitionPieceEnds_none]
    simpa [Subtype.ext_iff] using hzr
  have hsome : (⟨z, hzS⟩ : S) ∈ p3PartitionPieceEnds r' v' p3 (some i) := by
    rw [p3PartitionPieceEnds_some]
    simpa [p3PieceEndsSet, Subtype.ext_iff] using hzi
  exact Option.some_ne_none i ((hP.existsUnique_piece_of_end ⟨z, hzS⟩).unique hsome hnone)

private lemma localInversionSeq_flatMap_p3PieceWord {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hacyc : (B.graph.induce S).IsAcyclic) {r' v' : S}
    {p3 : Fin ((Nat.card S - 2) / 2) → S × S × S}
    (hP : IsOddTreeP3Partition (B.graph.induce S) r' v' p3) :
    ∀ (l : List (Fin ((Nat.card S - 2) / 2))), l.Nodup →
      (∀ u ∈ l.flatMap (p3PieceWord p3), u ∈ S) ∧
        (l.flatMap (p3PieceWord p3)).length = 8 * l.length ∧
        B.localInversionSeq (l.flatMap (p3PieceWord p3)) =
          B.colorFlip (⋃ i ∈ l, p3PieceEndsSet p3 i)
  | [], _ => by
    have hempty : (⋃ i ∈ ([] : List (Fin ((Nat.card S - 2) / 2))), p3PieceEndsSet p3 i) = ∅ :=
      Set.Subset.antisymm
        (fun x hx ↦ by
          obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp hx
          exact False.elim (List.not_mem_nil hi))
        (Set.empty_subset _)
    refine ⟨by simp, by simp, ?_⟩
    rw [List.flatMap_nil, localInversionSeq_nil, hempty, colorFlip_empty]
  | i :: l, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases localInversionSeq_flatMap_p3PieceWord B hacyc hP l hnodup.2 with ⟨hmem, hlen, hseq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [List.flatMap_cons, List.mem_append] at hu
      exact hu.elim (p3PieceWord_mem p3 i) (hmem u)
    · rw [List.flatMap_cons, List.length_append, p3PieceWord_length, hlen, List.length_cons]
      lia
    · have hdisj : Disjoint (p3PieceEndsSet p3 i) (⋃ j ∈ l, p3PieceEndsSet p3 j) :=
        Set.disjoint_iUnion₂_right.mpr fun j hj ↦
          disjoint_p3PieceEndsSet hP fun hij ↦ hnodup.1 (hij.symm ▸ hj)
      rw [List.flatMap_cons, localInversionSeq_append, localInversionSeq_p3PieceWord B hacyc hP i,
        localInversionSeq_colorFlip, hseq, colorFlip_colorFlip_of_disjoint B hdisj.symm,
        Set.union_comm, ← biUnion_list_cons]

private lemma exists_center_root_or_partner {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hT : IsOddTree (G.induce S)) (hcard : 4 ≤ S.ncard) {r' v' : S}
    {p3 : Fin ((Nat.card S - 2) / 2) → S × S × S}
    (hP : IsOddTreeP3Partition (G.induce S) r' v' p3) :
    ∃ i₀ : Fin ((Nat.card S - 2) / 2), (p3 i₀).2.1 = r' ∨ (p3 i₀).2.1 = v' := by
  have hrv : r' ≠ v' := hP.adj_root.ne
  have hex_edge : ∃ (a z : S), (a = r' ∨ a = v') ∧ z ≠ r' ∧ z ≠ v' ∧
      (G.induce S).Adj a z := by
    by_contra hno
    push Not at hno
    have hall : ∀ u : S, u = r' ∨ u = v' := by
      intro u
      obtain ⟨p⟩ := hT.isTree.connected r' u
      have hwalk : ∀ {x y : S} (q : (G.induce S).Walk x y),
          (x = r' ∨ x = v') → (y = r' ∨ y = v') := by
        intro x y q hx
        induction q with
        | nil => exact hx
        | @cons x w y hxw q' ih =>
          refine ih ?_
          by_contra hw
          push Not at hw
          exact hno x w hx hw.1 hw.2 hxw
      exact hwalk p (Or.inl rfl)
    have hsub : S ⊆ {r'.1, v'.1} := by
      intro x hx
      rcases hall ⟨x, hx⟩ with h1 | h2
      · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_of_eq (congrArg Subtype.val h2))
    have hle : S.ncard ≤ ({r'.1, v'.1} : Set V).ncard := Set.ncard_le_ncard hsub
    have hpair : ({r'.1, v'.1} : Set V).ncard ≤ 2 := by
      simpa [Set.ncard_singleton] using Set.ncard_insert_le r'.1 {v'.1}
    lia
  obtain ⟨a, z, ha, hzr, hzv, hadj⟩ := hex_edge
  obtain ⟨p, hp, -⟩ :=
    hP.existsUnique_piece_of_mem_edgeSet (show s(a, z) ∈ (G.induce S).edgeSet from hadj)
  rcases p with _ | i₀
  · simp only [p3PartitionPieceEdges_none, Set.mem_singleton_iff, Sym2.eq_iff] at hp
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact False.elim (hzv rfl)
    · exact False.elim (hzr rfl)
  · refine ⟨i₀, ?_⟩
    have ha_not_end : a ∉ p3PartitionPieceEnds r' v' p3 (some i₀) := by
      intro hmem
      have ha_none : a ∈ p3PartitionPieceEnds r' v' p3 none := by
        rw [p3PartitionPieceEnds_none]
        simpa using ha
      exact Option.some_ne_none i₀ ((hP.existsUnique_piece_of_end a).unique hmem ha_none)
    simp only [p3PartitionPieceEdges_some, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with heq | heq
    · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left a z) with hac | ha1
      · exact ha.imp (fun h ↦ hac.symm.trans h) (fun h ↦ hac.symm.trans h)
      · exact False.elim (ha_not_end (by rw [p3PartitionPieceEnds_some]; simp [ha1]))
    · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left a z) with hac | ha2
      · exact ha.imp (fun h ↦ hac.symm.trans h) (fun h ↦ hac.symm.trans h)
      · exact False.elim (ha_not_end (by rw [p3PartitionPieceEnds_some]; simp [ha2]))

/-- Every induced odd tree `S` of a bicolored graph `B` on at least `4` vertices can be selectively
color-reversed by a word `w` of vertices in `S` of exact length `4 * S.ncard - 4` ending at any
prescribed root vertex `r ∈ S`, while preserving the underlying graph `B.graph` and all colors
outside `S`. -/
theorem exists_localInversionSeq_inducedOddTree_end {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hT : IsOddTree (B.graph.induce S)) (hcard : 4 ≤ S.ncard) {r : V} (hr : r ∈ S) :
    ∃ w : List V, (∀ u ∈ w, u ∈ S) ∧ w.length = 4 * S.ncard - 4 ∧
      B.localInversionSeq w = B.colorFlip S ∧ w.getLast? = some r := by
  have hfinS : S.Finite := Set.finite_of_ncard_pos (by lia)
  have : Finite S := hfinS.to_subtype
  let r' : S := ⟨r, hr⟩
  obtain ⟨v', p3, hP⟩ := exists_isOddTreeP3Partition hT r'
  obtain ⟨i₀, hi₀⟩ := exists_center_root_or_partner hT hcard hP
  let k : ℕ := (Nat.card S - 2) / 2
  have hnatS : Nat.card S = S.ncard := rfl
  rcases hT.even_natCard with ⟨m, hm⟩
  have hk_val : 2 * k + 2 = S.ncard := by dsimp [k]; lia
  have hk_pos : 1 ≤ k := by lia
  let l : List (Fin k) := (List.finRange k).erase i₀
  have hl_nodup : l.Nodup := (List.nodup_finRange k).erase i₀
  have hi₀_mem_range : i₀ ∈ List.finRange k := List.mem_finRange i₀
  have hl_len : l.length = k - 1 := by
    rw [List.length_erase_of_mem hi₀_mem_range, List.length_finRange]
  have hl_mem_iff : ∀ j : Fin k, j ∈ l ↔ j ≠ i₀ := fun j ↦ by
    rw [(List.nodup_finRange k).mem_erase_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, List.mem_finRange j⟩⟩
  let w' : List V := l.flatMap (p3PieceWord p3)
  rcases localInversionSeq_flatMap_p3PieceWord B hT.isTree.isAcyclic hP l hl_nodup with
    ⟨hw'_mem, hw'_len, hw'_seq⟩
  let x : V := (p3 i₀).1.1
  let y : V := (p3 i₀).2.2.1
  let v : V := v'.1
  have hxy_ne : x ≠ y := fun h ↦ hP.ends_ne i₀ (Subtype.ext h)
  have hnxy : ¬ B.graph.Adj x y := hP.not_adj_ends hT.isTree.isAcyclic i₀
  have hvr : B.graph.Adj v r := hP.adj_root.symm
  have htail : ∃ w'' : List V, (∀ u ∈ w'', u ∈ S) ∧ w''.length = 12 ∧
      w''.getLast? = some r ∧
      ∀ B' : BicoloredGraph V, B'.graph = B.graph →
        B'.localInversionSeq w'' = B'.colorFlip ({r, v} ∪ p3PieceEndsSet p3 i₀) := by
    rcases hi₀ with hcr | hcv
    · refine ⟨[v, r, v, r, v, x, y, x, y, x, y, r], ?_, rfl, rfl, fun B' hgr ↦ ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [v'.2, hr, v'.2, hr, v'.2, (p3 i₀).1.2, (p3 i₀).2.2.2,
          (p3 i₀).1.2, (p3 i₀).2.2.2, (p3 i₀).1.2, (p3 i₀).2.2.2, hr]
      · have hvr' : B'.graph.Adj v r := hgr ▸ hvr
        have hrx' : B'.graph.Adj r x := by
          have hc : B.graph.Adj (p3 i₀).2.1.1 x := (hP.isTreeChild_left i₀).1
          rw [congrArg Subtype.val hcr] at hc
          rwa [hgr]
        have hry' : B'.graph.Adj r y := by
          have hc : B.graph.Adj (p3 i₀).2.1.1 y := (hP.isTreeChild_right i₀).1
          rw [congrArg Subtype.val hcr] at hc
          rwa [hgr]
        have hnxy' : ¬ B'.graph.Adj x y := hgr ▸ hnxy
        have hdisj0 : Disjoint ({v, r} : Set V) (p3PieceEndsSet p3 i₀) := by
          rw [Set.pair_comm v r]
          exact disjoint_rootEnds_p3PieceEndsSet hP i₀
        calc
          B'.localInversionSeq [v, r, v, r, v, x, y, x, y, x, y, r]
            = B'.localInversionSeq ([v, r, v, r, v] ++ [r, r] ++ [x, y, x, y, x, y, r]) :=
              (localInversionSeq_cancel_dup B' [v, r, v, r, v] [x, y, x, y, x, y, r] r).symm
          _ = (B'.localInversionSeq [v, r, v, r, v, r]).localInversionSeq
                [r, x, y, x, y, x, y, r] :=
              localInversionSeq_append B' [v, r, v, r, v, r] [r, x, y, x, y, x, y, r]
          _ = B'.colorFlip ({r, v} ∪ p3PieceEndsSet p3 i₀) := by
              rw [localInversionSeq_edge_reversal B' hvr', localInversionSeq_colorFlip,
                localInversionSeq_inducedP3_ends B' hxy_ne hrx' hry' hnxy']
              change (B'.colorFlip (p3PieceEndsSet p3 i₀)).colorFlip {v, r} = _
              rw [colorFlip_colorFlip_of_disjoint B' hdisj0.symm, Set.union_comm, Set.pair_comm v r]
    · refine ⟨[v, x, y, x, y, x, y, r, v, r, v, r], ?_, rfl, rfl, fun B' hgr ↦ ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [v'.2, (p3 i₀).1.2, (p3 i₀).2.2.2, (p3 i₀).1.2, (p3 i₀).2.2.2,
          (p3 i₀).1.2, (p3 i₀).2.2.2, hr, v'.2, hr, v'.2, hr]
      · have hvr' : B'.graph.Adj v r := hgr ▸ hvr
        have hvx' : B'.graph.Adj v x := by
          have hc : B.graph.Adj (p3 i₀).2.1.1 x := (hP.isTreeChild_left i₀).1
          rw [congrArg Subtype.val hcv] at hc
          rwa [hgr]
        have hvy' : B'.graph.Adj v y := by
          have hc : B.graph.Adj (p3 i₀).2.1.1 y := (hP.isTreeChild_right i₀).1
          rw [congrArg Subtype.val hcv] at hc
          rwa [hgr]
        have hnxy' : ¬ B'.graph.Adj x y := hgr ▸ hnxy
        have hdisj0 : Disjoint ({v, r} : Set V) (p3PieceEndsSet p3 i₀) := by
          rw [Set.pair_comm v r]
          exact disjoint_rootEnds_p3PieceEndsSet hP i₀
        calc
          B'.localInversionSeq [v, x, y, x, y, x, y, r, v, r, v, r]
            = B'.localInversionSeq ([v, x, y, x, y, x, y] ++ [v, v] ++ [r, v, r, v, r]) :=
              (localInversionSeq_cancel_dup B' [v, x, y, x, y, x, y] [r, v, r, v, r] v).symm
          _ = (B'.localInversionSeq [v, x, y, x, y, x, y, v]).localInversionSeq
                [v, r, v, r, v, r] :=
              localInversionSeq_append B' [v, x, y, x, y, x, y, v] [v, r, v, r, v, r]
          _ = B'.colorFlip ({r, v} ∪ p3PieceEndsSet p3 i₀) := by
              rw [localInversionSeq_inducedP3_ends B' hxy_ne hvx' hvy' hnxy',
                localInversionSeq_colorFlip, localInversionSeq_edge_reversal B' hvr']
              change (B'.colorFlip {v, r}).colorFlip (p3PieceEndsSet p3 i₀) = _
              rw [colorFlip_colorFlip_of_disjoint B' hdisj0, Set.pair_comm v r]
  obtain ⟨w'', hw''_mem, hw''_len, hw''_last, hw''_seq⟩ := htail
  refine ⟨w' ++ w'', ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [List.mem_append] at hu
    exact hu.elim (hw'_mem u) (hw''_mem u)
  · rw [List.length_append, hw'_len, hl_len, hw''_len]
    lia
  · have hdisj_all :
        Disjoint (⋃ j ∈ l, p3PieceEndsSet p3 j) ({r, v} ∪ p3PieceEndsSet p3 i₀) := by
      refine Set.disjoint_iUnion₂_left.mpr fun j hj ↦ Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact (disjoint_rootEnds_p3PieceEndsSet hP j).symm
      · exact disjoint_p3PieceEndsSet hP ((hl_mem_iff j).mp hj)
    have hunion_eq : (⋃ j ∈ l, p3PieceEndsSet p3 j) ∪ ({r, v} ∪ p3PieceEndsSet p3 i₀) = S := by
      ext z
      constructor
      · rintro (hz_l | hrv_z | hzi₀)
        · obtain ⟨j, -, hjz⟩ := Set.mem_iUnion₂.mp hz_l
          rcases hjz with rfl | hzy
          · exact (p3 j).1.2
          · exact Set.mem_singleton_iff.mp hzy ▸ (p3 j).2.2.2
        · rcases hrv_z with rfl | hzv
          · exact hr
          · exact Set.mem_singleton_iff.mp hzv ▸ v'.2
        · rcases hzi₀ with rfl | hzy
          · exact (p3 i₀).1.2
          · exact Set.mem_singleton_iff.mp hzy ▸ (p3 i₀).2.2.2
      · intro hzS
        obtain ⟨p, hp, -⟩ := hP.existsUnique_piece_of_end ⟨z, hzS⟩
        rcases p with _ | j
        · refine Or.inr (Or.inl ?_)
          rw [p3PartitionPieceEnds_none] at hp
          simpa [Subtype.ext_iff] using hp
        · by_cases hji₀ : j = i₀
          · subst hji₀
            refine Or.inr (Or.inr ?_)
            rw [p3PartitionPieceEnds_some] at hp
            simpa [p3PieceEndsSet, Subtype.ext_iff] using hp
          · refine Or.inl (Set.mem_iUnion₂.mpr ⟨j, (hl_mem_iff j).mpr hji₀, ?_⟩)
            rw [p3PartitionPieceEnds_some] at hp
            simpa [p3PieceEndsSet, Subtype.ext_iff] using hp
    rw [localInversionSeq_append, hw'_seq, hw''_seq _ (colorFlip_graph _ _),
      colorFlip_colorFlip_of_disjoint B hdisj_all, hunion_eq]
  · have hne : w'' ≠ [] := fun h ↦ by simp [h] at hw''_len
    rwa [List.getLast?_append_of_ne_nil w' hne]

/-- Every induced odd tree `S` of a bicolored graph `B` on at least `4` vertices can be selectively
color-reversed by a word `w` of vertices in `S` of exact length `4 * S.ncard - 4` starting at any
prescribed root vertex `r ∈ S`, while preserving the underlying graph `B.graph` and all colors
outside `S`. -/
theorem exists_localInversionSeq_inducedOddTree_start {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hT : IsOddTree (B.graph.induce S)) (hcard : 4 ≤ S.ncard) {r : V} (hr : r ∈ S) :
    ∃ w : List V, (∀ u ∈ w, u ∈ S) ∧ w.length = 4 * S.ncard - 4 ∧
      B.localInversionSeq w = B.colorFlip S ∧ w.head? = some r := by
  obtain ⟨w, hwS, hlen, hseq, hlast⟩ :=
    exists_localInversionSeq_inducedOddTree_end B hT hcard hr
  exact ⟨w.reverse, fun u hu ↦ hwS u (List.mem_reverse.mp hu), by simp [hlen],
    localInversionSeq_reverse_eq_colorFlip hseq, by rwa [List.head?_reverse]⟩

end InducedOddTree

/-! ### 3. Connected Induced Subgraphs of Even and Odd Order -/

section ConnectedInducedSubgraphs

private lemma ncard_sum_connectedComponents {W : Type*} [Finite W] (H : SimpleGraph W)
    (l : List H.ConnectedComponent) (hl : l.Nodup) :
    (l.map fun C ↦ C.supp.ncard).sum = {x : W | H.connectedComponentMk x ∈ l}.ncard := by
  induction l with
  | nil => simp
  | cons C l ih =>
    rw [List.nodup_cons] at hl
    have hdisj : Disjoint C.supp {x : W | H.connectedComponentMk x ∈ l} :=
      Set.disjoint_left.mpr fun x hxC hxl ↦
        hl.1 ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC ▸ hxl)
    have hunion : {x : W | H.connectedComponentMk x ∈ C :: l} =
        C.supp ∪ {x : W | H.connectedComponentMk x ∈ l} := by
      ext x
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm]
    rw [List.map_cons, List.sum_cons, ih hl.2, hunion, Set.ncard_union_eq hdisj]

private def liftCompSupp {V : Type*} {S : Set V} {F : SimpleGraph S} (C : F.ConnectedComponent) :
    Set V :=
  {x : V | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ C.supp}

private def liftCompIso {V : Type*} (G : SimpleGraph V) {S : Set V} {F : SimpleGraph S}
    (C : F.ConnectedComponent) :
    (G.induce S).induce C.supp ≃g G.induce (liftCompSupp C) where
  toFun u := ⟨u.1.1, ⟨u.1.2, u.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.elim fun hx _ ↦ hx⟩, x.2.elim fun _ hc ↦ hc⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma liftCompSupp_subset {V : Type*} {S : Set V} {F : SimpleGraph S}
    (C : F.ConnectedComponent) :
    liftCompSupp C ⊆ S :=
  fun _ ⟨hx, _⟩ ↦ hx

private lemma liftCompSupp_ncard {V : Type*} {S : Set V} {F : SimpleGraph S}
    (C : F.ConnectedComponent) :
    (liftCompSupp C).ncard = C.supp.ncard :=
  (Nat.card_congr (liftCompIso (⊥ : SimpleGraph V) C).toEquiv).symm

private lemma disjoint_liftCompSupp {V : Type*} {S : Set V} {F : SimpleGraph S}
    {C D : F.ConnectedComponent} (hCD : C ≠ D) :
    Disjoint (liftCompSupp C) (liftCompSupp D) :=
  Set.disjoint_left.mpr fun _ ⟨hx, hc⟩ ⟨_, hd⟩ ↦
    hCD (((SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨_, hx⟩).mp hc).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff D ⟨_, hx⟩).mp hd))

private lemma exists_comp_word_end {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hfinS : S.Finite) {F : SimpleGraph S} (hF : IsPerfectForest (B.graph.induce S) F)
    (C : F.ConnectedComponent) {z : V} (hz : z ∈ liftCompSupp C) :
    ∃ w : List V, (∀ u ∈ w, u ∈ liftCompSupp C) ∧ w ≠ [] ∧
      w.length + 2 ≤ 4 * (liftCompSupp C).ncard ∧
      ((4 ≤ (liftCompSupp C).ncard) → w.length = 4 * (liftCompSupp C).ncard - 4) ∧
      B.localInversionSeq w = B.colorFlip (liftCompSupp C) ∧
      w.getLast? = some z := by
  have : Finite S := hfinS.to_subtype
  let S_C : Set V := liftCompSupp C
  have hfinC : S_C.Finite := hfinS.subset (liftCompSupp_subset C)
  have : Finite S_C := hfinC.to_subtype
  have hodd_sub : IsOddTree ((B.graph.induce S).induce C.supp) := by
    have := (hF.2.2 C).2
    rwa [(hF.2.2 C).1] at this
  have hoddC : IsOddTree (B.graph.induce S_C) :=
    (IsOddTree.congr (liftCompIso B.graph C)).mp hodd_sub
  have h2le : 2 ≤ S_C.ncard := hoddC.two_le_natCard
  rcases hoddC.even_natCard with ⟨m, hm⟩
  have hm_ncard : S_C.ncard = m + m := hm
  by_cases h4 : 4 ≤ S_C.ncard
  · obtain ⟨w, hwC, hlen, hseq, hlast⟩ :=
      exists_localInversionSeq_inducedOddTree_end B hoddC h4 hz
    have hne : w ≠ [] := fun h ↦ by simp [h] at hlast
    exact ⟨w, hwC, hne, by lia, fun _ ↦ hlen, hseq, hlast⟩
  · have h2eq : S_C.ncard = 2 := by lia
    have hntC : Nontrivial S_C := by
      cases nonempty_fintype S_C
      have hcardF : Fintype.card S_C = 2 := by simpa [Nat.card_eq_fintype_card] using h2eq
      exact Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨u', hadj_zu⟩ :=
      hoddC.isTree.connected.preconnected.exists_adj_of_nontrivial (⟨z, hz⟩ : S_C)
    have huz : B.graph.Adj u'.1 z := hadj_zu.symm
    have hpair_eq : ({u'.1, z} : Set V) = S_C :=
      Set.eq_of_subset_of_ncard_le
        (fun x hx ↦ by
          rcases hx with rfl | hxz
          · exact u'.2
          · exact Set.mem_singleton_iff.mp hxz ▸ hz)
        (by rw [h2eq, Set.ncard_pair huz.ne])
    refine ⟨[u'.1, z, u'.1, z, u'.1, z], ?_, by simp, by simp; lia, fun h ↦ absurd h h4, ?_, rfl⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact u'.2; exact hz; exact u'.2;
        exact hz; exact u'.2; exact hz]
    · rw [localInversionSeq_edge_reversal B huz, hpair_eq]

private lemma concat_comp_words {V : Type*} (B : BicoloredGraph V) {S : Set V} {F : SimpleGraph S}
    (w_of : F.ConnectedComponent → List V)
    (hw_mem : ∀ C u, u ∈ w_of C → u ∈ liftCompSupp C)
    (hw_len : ∀ C, (w_of C).length + 2 ≤ 4 * C.supp.ncard)
    (hw_seq : ∀ C, B.localInversionSeq (w_of C) = B.colorFlip (liftCompSupp C)) :
    ∀ (l : List F.ConnectedComponent), l.Nodup →
      (∀ u ∈ l.flatMap w_of, u ∈ S) ∧
        (l.flatMap w_of).length + 2 * l.length ≤ 4 * (l.map fun C ↦ C.supp.ncard).sum ∧
        B.localInversionSeq (l.flatMap w_of) = B.colorFlip (⋃ C ∈ l, liftCompSupp C)
  | [], _ => ⟨by simp, by simp, by simp⟩
  | C :: l, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases concat_comp_words B w_of hw_mem hw_len hw_seq l hnodup.2 with ⟨hmem, hlen, hseq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [List.flatMap_cons, List.mem_append] at hu
      exact hu.elim (fun h ↦ liftCompSupp_subset C (hw_mem C u h)) (hmem u)
    · rw [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have hC := hw_len C
      lia
    · have hdisj : Disjoint (liftCompSupp C) (⋃ D ∈ l, liftCompSupp D) :=
        Set.disjoint_iUnion₂_right.mpr fun D hD ↦
          disjoint_liftCompSupp fun hCD ↦ hnodup.1 (hCD ▸ hD)
      rw [List.flatMap_cons, localInversionSeq_append, hw_seq C, localInversionSeq_colorFlip, hseq,
        colorFlip_colorFlip_of_disjoint B hdisj.symm, Set.union_comm, ← biUnion_list_cons]

/-- Every connected induced subgraph `S` of even order `S.ncard ≥ 4` in a bicolored graph `B` can be
selectively color-reversed by a word `w` of vertices in `S` of length at most `4 * S.ncard - 4`
ending at any prescribed vertex `v ∈ S`, while preserving `B.graph` and all colors outside `S`. -/
theorem exists_localInversionSeq_even_induced_end {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hconn : (B.graph.induce S).Connected) (hcard : 4 ≤ S.ncard) (heven : Even S.ncard)
    {v : V} (hv : v ∈ S) :
    ∃ w : List V, (∀ u ∈ w, u ∈ S) ∧ w.length ≤ 4 * S.ncard - 4 ∧
      B.localInversionSeq w = B.colorFlip S ∧ w.getLast? = some v := by
  classical
  have hfinS : S.Finite := Set.finite_of_ncard_pos (by lia)
  have : Finite S := hfinS.to_subtype
  cases nonempty_fintype S
  obtain ⟨F, hF⟩ := exists_isPerfectForest_of_even_natCard hconn heven
  cases nonempty_fintype F.ConnectedComponent
  let v' : S := ⟨v, hv⟩
  let C₀ : F.ConnectedComponent := F.connectedComponentMk v'
  have hvC₀ : v ∈ liftCompSupp C₀ := ⟨hv, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hex : ∀ C : F.ConnectedComponent,
      ∃ w : List V, (∀ u ∈ w, u ∈ liftCompSupp C) ∧ w ≠ [] ∧
        w.length + 2 ≤ 4 * C.supp.ncard ∧
        ((4 ≤ C.supp.ncard) → w.length = 4 * C.supp.ncard - 4) ∧
        B.localInversionSeq w = B.colorFlip (liftCompSupp C) ∧
        (C = C₀ → w.getLast? = some v) := by
    intro C
    by_cases hC : C = C₀
    · subst hC
      obtain ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩ := exists_comp_word_end B hfinS hF C₀ hvC₀
      rw [liftCompSupp_ncard] at hw3 hw4
      exact ⟨w, hw1, hw2, hw3, hw4, hw5, fun _ ↦ hw6⟩
    · obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
      have huC : u₀.1 ∈ liftCompSupp C := ⟨u₀.2, hu₀⟩
      obtain ⟨w, hw1, hw2, hw3, hw4, hw5, _⟩ := exists_comp_word_end B hfinS hF C huC
      rw [liftCompSupp_ncard] at hw3 hw4
      exact ⟨w, hw1, hw2, hw3, hw4, hw5, fun h ↦ absurd h hC⟩
  choose w_of hw_mem hw_ne hw_len hw_len4 hw_seq hw_last using hex
  let rest : List F.ConnectedComponent := (Finset.univ.erase C₀).toList
  let cs : List F.ConnectedComponent := rest ++ [C₀]
  have hcs_nodup : cs.Nodup := by
    rw [List.nodup_append]
    exact ⟨Finset.nodup_toList _, List.nodup_singleton C₀, fun D hD E hE hDE ↦ by
      rw [List.mem_singleton] at hE
      subst hDE hE
      exact (Finset.mem_erase.mp (Finset.mem_toList.mp hD)).1 rfl⟩
  have hcs_all : ∀ C : F.ConnectedComponent, C ∈ cs := by
    intro C
    by_cases hC : C = C₀
    · simp [cs, hC]
    · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hC,
        Finset.mem_univ C⟩))
  rcases concat_comp_words B w_of hw_mem hw_len hw_seq cs hcs_nodup with ⟨hmem, hlen, hseq⟩
  have hsum_S : (cs.map fun C ↦ C.supp.ncard).sum = S.ncard := by
    rw [ncard_sum_connectedComponents F cs hcs_nodup]
    have huniv : {x : S | F.connectedComponentMk x ∈ cs} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ hcs_all (F.connectedComponentMk x)
    rw [huniv, Set.ncard_univ]
    rfl
  have hunion_S : (⋃ C ∈ cs, liftCompSupp C) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, -, hxC⟩ := Set.mem_iUnion₂.mp hx
      exact liftCompSupp_subset C hxC
    · intro hxS
      exact Set.mem_iUnion₂.mpr
        ⟨F.connectedComponentMk ⟨x, hxS⟩, hcs_all _,
          ⟨hxS, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩
  refine ⟨cs.flatMap w_of, hmem, ?_, by rwa [hunion_S] at hseq, ?_⟩
  · by_cases hrest : rest = []
    · have hcs_eq : cs = [C₀] := by simp [cs, hrest]
      have hC₀_card : C₀.supp.ncard = S.ncard := by simpa [hcs_eq] using hsum_S
      have hlen0 : (cs.flatMap w_of).length = (w_of C₀).length := by simp [hcs_eq]
      rw [hlen0, hw_len4 C₀ (by lia), hC₀_card]
    · have hrest_pos : 1 ≤ rest.length := List.length_pos_iff.mpr hrest
      have hcs_len : 2 ≤ cs.length := by simp [cs]; lia
      rw [hsum_S] at hlen
      lia
  · simp only [cs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.getLast?_append_of_ne_nil _ (hw_ne C₀)]
    exact hw_last C₀ rfl

/-- Every connected induced subgraph `S` of even order `S.ncard ≥ 4` in a bicolored graph `B` can be
selectively color-reversed by a word `w` of vertices in `S` of length at most `4 * S.ncard - 4`
starting at any prescribed vertex `v ∈ S`, while preserving `B.graph` and all colors outside `S`. -/
theorem exists_localInversionSeq_even_induced_start {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hconn : (B.graph.induce S).Connected) (hcard : 4 ≤ S.ncard) (heven : Even S.ncard)
    {v : V} (hv : v ∈ S) :
    ∃ w : List V, (∀ u ∈ w, u ∈ S) ∧ w.length ≤ 4 * S.ncard - 4 ∧
      B.localInversionSeq w = B.colorFlip S ∧ w.head? = some v := by
  obtain ⟨w, hwS, hlen, hseq, hlast⟩ :=
    exists_localInversionSeq_even_induced_end B hconn hcard heven hv
  exact ⟨w.reverse, fun u hu ↦ hwS u (List.mem_reverse.mp hu), by simp [hlen],
    localInversionSeq_reverse_eq_colorFlip hseq, by rwa [List.head?_reverse]⟩

private lemma exists_noncut_vertex_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (hcard : 2 ≤ S.ncard) :
    ∃ a ∈ S, (G.induce (S \ {a})).Connected := by
  classical
  have hfinS : S.Finite := Set.finite_of_ncard_pos (by lia)
  have : Finite S := hfinS.to_subtype
  cases nonempty_fintype S
  obtain ⟨r₀⟩ := hconn.nonempty
  obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image Finset.univ
    (fun x : S ↦ (G.induce S).dist r₀ x) ⟨r₀, Finset.mem_univ r₀⟩
  have hntS : Nontrivial S := by
    have hcardF : 2 ≤ Fintype.card S := by simpa [Nat.card_eq_fintype_card] using hcard
    exact Fintype.one_lt_card_iff_nontrivial.mp hcardF
  obtain ⟨z₀, hz₀⟩ := exists_ne r₀
  have hd_pos : 0 < (G.induce S).dist r₀ a :=
    lt_of_lt_of_le (hconn.pos_dist_of_ne hz₀.symm) (ha_max z₀ (Finset.mem_univ z₀))
  have hra : r₀ ≠ a := fun h ↦ by subst h; simp at hd_pos
  let S' : Set V := S \ {a.1}
  have hrS' : r₀.1 ∈ S' := ⟨r₀.2, fun h ↦ hra (Subtype.ext h)⟩
  refine ⟨a.1, a.2, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r₀.1, hrS'⟩, ?_⟩⟩
  rintro ⟨y, hyS, hya⟩
  let y' : S := ⟨y, hyS⟩
  obtain ⟨p, -, hplen⟩ := hconn.exists_path_of_dist r₀ y'
  have ha_not_mem : a ∉ p.support := by
    intro hmem
    let p₁ := p.takeUntil a hmem
    let p₂ := p.dropUntil a hmem
    have happ : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hmem
    have hlen_sum : p₁.length + p₂.length = (G.induce S).dist r₀ y' := by
      rw [← SimpleGraph.Walk.length_append, happ, hplen]
    have hay : a ≠ y' := fun h ↦ hya (congrArg Subtype.val h).symm
    have hp₂_pos : 1 ≤ p₂.length := by
      have hpos : ∀ {z : S} (q : (G.induce S).Walk a z), a ≠ z → 1 ≤ q.length := by
        rintro _ (_ | _) hne
        · exact False.elim (hne rfl)
        · simp
      exact hpos p₂ hay
    have hd1 : (G.induce S).dist r₀ a ≤ p₁.length := SimpleGraph.dist_le p₁
    have hd2 : (G.induce S).dist r₀ y' ≤ (G.induce S).dist r₀ a := ha_max y' (Finset.mem_univ y')
    lia
  have hwalk : ∀ {u w : S} (q : (G.induce S).Walk u w),
      (∀ z ∈ q.support, z ≠ a) → (hu : u.1 ∈ S') → (hw : w.1 ∈ S') →
      (G.induce S').Reachable ⟨u.1, hu⟩ ⟨w.1, hw⟩ := by
    intro u w q hna hu hw
    induction q with
    | nil => exact .rfl
    | @cons u x w hux q' ih =>
      have hxa : x ≠ a := hna x (by simp)
      have hxS' : x.1 ∈ S' := ⟨x.2, fun h ↦ hxa (Subtype.ext h)⟩
      have hux' : (G.induce S').Adj ⟨u.1, hu⟩ ⟨x.1, hxS'⟩ := hux
      exact hux'.reachable.trans (ih (fun z hz ↦ hna z (by simp [hz])) hxS' hw)
  exact hwalk p (fun z hz hza ↦ ha_not_mem (hza ▸ hz)) hrS' ⟨hyS, hya⟩

/-- Every connected induced subgraph `S` of odd order `S.ncard ≥ 5` in a bicolored graph `B` can be
selectively color-reversed by a word `w` of vertices in `S` of length at most `4 * S.ncard - 3`,
while preserving `B.graph` and all colors outside `S`. -/
theorem exists_localInversionSeq_odd_induced {V : Type*} (B : BicoloredGraph V) {S : Set V}
    (hconn : (B.graph.induce S).Connected) (hcard : 5 ≤ S.ncard) (hodd : Odd S.ncard) :
    ∃ w : List V, (∀ u ∈ w, u ∈ S) ∧ w.length ≤ 4 * S.ncard - 3 ∧
      B.localInversionSeq w = B.colorFlip S := by
  classical
  have hfinS : S.Finite := Set.finite_of_ncard_pos (by lia)
  have : Finite S := hfinS.to_subtype
  cases nonempty_fintype S
  obtain ⟨a, haS, hconnS'⟩ := exists_noncut_vertex_induce hconn (by lia)
  let S' : Set V := S \ {a}
  have hcard_add : S'.ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one haS
  have hcardS' : 4 ≤ S'.ncard := by lia
  rcases hodd with ⟨m, hm⟩
  have hevenS' : Even S'.ncard := ⟨m, by lia⟩
  have hdisjS' : Disjoint S' ({a} : Set V) :=
    Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
  have hunionS' : S' ∪ {a} = S := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr haS)
  by_cases htri : ∃ b ∈ S', ∃ c ∈ S', B.graph.Adj a b ∧ B.graph.Adj b c ∧ B.graph.Adj a c
  · obtain ⟨b, hbS', c, hcS', hab, hbc, hac⟩ := htri
    obtain ⟨w₂, hw₂S', hw₂len, hw₂seq, hw₂head⟩ :=
      exists_localInversionSeq_even_induced_start B hconnS' hcardS' hevenS' hcS'
    rcases w₂ with _ | ⟨x, w₂'⟩
    · simp at hw₂head
    · simp only [List.head?_cons, Option.some.injEq] at hw₂head
      subst x
      let w : List V := [a, b, a, c, b, a] ++ w₂'
      refine ⟨w, ?_, ?_, ?_⟩
      · intro u hu
        simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl) | hu'
        exacts [haS, hbS'.1, haS, hcS'.1, hbS'.1, haS, (hw₂S' u (List.mem_cons_of_mem c hu')).1]
      · simp only [w, List.length_append, List.length_cons, List.length_nil] at hw₂len ⊢
        lia
      · calc
          B.localInversionSeq w
            = B.localInversionSeq ([a, b, a, c, b, a] ++ [c, c] ++ w₂') :=
              (localInversionSeq_cancel_dup B [a, b, a, c, b, a] w₂' c).symm
          _ = (B.localInversionSeq [a, b, a, c, b, a, c]).localInversionSeq (c :: w₂') :=
              localInversionSeq_append B [a, b, a, c, b, a, c] (c :: w₂')
          _ = B.colorFlip S := by
              rw [localInversionSeq_triangle_reversal B hab hbc hac, colorFlipVertex_def,
                localInversionSeq_colorFlip, hw₂seq,
                colorFlip_colorFlip_of_disjoint B hdisjS', hunionS']
  · have hntS : Nontrivial S := by
      have hcardF : 5 ≤ Fintype.card S := by simpa [Nat.card_eq_fintype_card] using hcard
      exact Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨c', hac'⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨a, haS⟩
    let c : V := c'.1
    have hcS' : c ∈ S' := ⟨c'.2, fun hca ↦ hac'.ne (Subtype.ext hca.symm)⟩
    have hca : B.graph.Adj c a := hac'.symm
    have hfinS' : S'.Finite := hfinS.subset Set.sdiff_subset
    have : Finite S' := hfinS'.to_subtype
    cases nonempty_fintype S'
    have hntS' : Nontrivial S' := by
      have hcardF' : 4 ≤ Fintype.card S' := by simpa [Nat.card_eq_fintype_card] using hcardS'
      exact Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨b', hcb'⟩ := hconnS'.preconnected.exists_adj_of_nontrivial ⟨c, hcS'⟩
    let b : V := b'.1
    have hbS' : b ∈ S' := b'.2
    have hcb : B.graph.Adj c b := hcb'
    have hab_ne : a ≠ b := fun h ↦ hbS'.2 h.symm
    have hnab : ¬ B.graph.Adj a b := fun hab ↦ htri ⟨b, hbS', c, hcS', hab, hcb.symm, hac'⟩
    obtain ⟨w₂, hw₂S', hw₂len, hw₂seq, hw₂last⟩ :=
      exists_localInversionSeq_even_induced_end B hconnS' hcardS' hevenS' hcS'
    have hw₂_ne : w₂ ≠ [] := fun h ↦ by simp [h] at hw₂last
    have hw₂_eq : w₂.dropLast ++ [c] = w₂ := by
      have hget : w₂.getLast hw₂_ne = c :=
        Option.some.inj ((List.getLast?_eq_getLast_of_ne_nil hw₂_ne).symm.trans hw₂last)
      simpa [hget] using List.dropLast_append_getLast hw₂_ne
    let w : List V := w₂.dropLast ++ [a, b, a, c, b, a]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro u hu
      simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu' | (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [(hw₂S' u (List.dropLast_subset w₂ hu')).1, haS, hbS'.1, haS, hcS'.1, hbS'.1, haS]
    · have hlen_split : w₂.dropLast.length + 1 = w₂.length := by
        simpa using congrArg List.length hw₂_eq
      simp only [w, List.length_append, List.length_cons, List.length_nil]
      lia
    · calc
        B.localInversionSeq w
          = B.localInversionSeq (w₂.dropLast ++ [c, c] ++ [a, b, a, c, b, a]) :=
            (localInversionSeq_cancel_dup B w₂.dropLast [a, b, a, c, b, a] c).symm
        _ = (B.localInversionSeq (w₂.dropLast ++ [c])).localInversionSeq
              [c, a, b, a, c, b, a] := by simp
        _ = B.colorFlip S := by
            rw [hw₂_eq, hw₂seq, localInversionSeq_colorFlip,
              localInversionSeq_inducedP3_end B hab_ne hca hcb hnab, colorFlipVertex_def,
              colorFlip_colorFlip_of_disjoint B hdisjS'.symm, Set.union_comm, hunionS']

end ConnectedInducedSubgraphs

/-! ### 4. Main Global Color Reversal Bounds -/

section MainGlobalBounds

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toFun u := u.1
  invFun v := ⟨v, trivial⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma connected_induce_univ {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    (G.induce (Set.univ : Set V)).Connected :=
  (induceUnivIso G).symm.connected_iff.mp hconn

/-- Every connected graph `G` of even order `n ≥ 2` has color reversal number at most `4n - 4`. -/
theorem colorReversalNumber_le_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (heven : Even (Fintype.card V)) :
    colorReversalNumber G ≤ (4 * Fintype.card V - 4 : ℕ) := by
  rcases heven with ⟨m, hm⟩
  by_cases h2 : Fintype.card V = 2
  · have hle2 : colorReversalNumber G ≤ ((2 : ℕ) : ℕ∞) :=
      colorReversalNumber_le_two_of_card_eq_two hconn h2
    refine hle2.trans (Nat.cast_le.mpr ?_)
    lia
  · have h4 : 4 ≤ Fintype.card V := by lia
    rw [colorReversalNumber_le_iff]
    intro β
    obtain ⟨v⟩ := hconn.nonempty
    have hncard : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    obtain ⟨w, -, hlen, hseq, -⟩ :=
      exists_localInversionSeq_even_induced_end (BicoloredGraph.mk G β)
        (connected_induce_univ hconn) (hncard ▸ h4) (hncard ▸ ⟨m, hm⟩) (Set.mem_univ v)
    exact ⟨w, hncard ▸ hlen, hseq⟩

/-- Every connected graph `G` of odd order `n ≥ 2` has color reversal number at most `4n - 3`. -/
theorem colorReversalNumber_le_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) :
    colorReversalNumber G ≤ (4 * Fintype.card V - 3 : ℕ) := by
  rcases hodd with ⟨m, hm⟩
  by_cases h3 : Fintype.card V = 3
  · have hle9 : colorReversalNumber G ≤ ((9 : ℕ) : ℕ∞) :=
      colorReversalNumber_le_nine_of_card_eq_three hconn h3
    refine hle9.trans (Nat.cast_le.mpr ?_)
    lia
  · have h5 : 5 ≤ Fintype.card V := by lia
    rw [colorReversalNumber_le_iff]
    intro β
    have hncard : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    obtain ⟨w, -, hlen, hseq⟩ :=
      exists_localInversionSeq_odd_induced (BicoloredGraph.mk G β)
        (connected_induce_univ hconn) (hncard ▸ h5) (hncard ▸ ⟨m, hm⟩)
    exact ⟨w, hncard ▸ hlen, hseq⟩

/-- Combined parity-refined upper bound on the color reversal number of a connected graph `G` on
`n ≥ 2` vertices: `\mathrm{cr}(G) ≤ 4n - 4` when `n` is even and `\mathrm{cr}(G) ≤ 4n - 3` when `n`
is odd. -/
theorem colorReversalNumber_le_main {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (Even (Fintype.card V) → colorReversalNumber G ≤ (4 * Fintype.card V - 4 : ℕ)) ∧
      (Odd (Fintype.card V) → colorReversalNumber G ≤ (4 * Fintype.card V - 3 : ℕ)) :=
  ⟨colorReversalNumber_le_of_even hconn hcard, colorReversalNumber_le_of_odd hconn hcard⟩

private lemma colorReversalNumber_le_four_mul_sub_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    colorReversalNumber G ≤ (4 * Fintype.card V - 3 : ℕ) := by
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · exact (colorReversalNumber_le_of_even hconn hcard hev).trans (Nat.cast_le.mpr (by lia))
  · exact colorReversalNumber_le_of_odd hconn hcard hodd

private lemma connected_induce_compSupp {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨v₀, hv₀⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨p⟩ := C.reachable_of_mem_supp hv₀ hw
  have hwalk : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
      (G.induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q hx hy
    induction q with
    | nil => exact .rfl
    | @cons x z y hadj q' ih =>
      have hz : z ∈ C.supp := C.mem_supp_of_adj_mem_supp hx hadj
      have hadj' : (G.induce C.supp).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj
      exact hadj'.reachable.trans (ih hz hy)
  exact hwalk p hv₀ hw

private lemma two_le_ncard_compSupp_of_no_isolated {V : Type*} [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ∃ u : V, G.Adj v u) (C : G.ConnectedComponent) :
    2 ≤ C.supp.ncard := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  obtain ⟨u, hadj⟩ := hiso v
  have hu : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hadj
  have hsub : ({v, u} : Set V) ⊆ C.supp := fun x hx ↦ by
    rcases hx with rfl | hxu
    · exact hv
    · exact Set.mem_singleton_iff.mp hxu ▸ hu
  exact (Set.ncard_pair hadj.ne).symm.trans_le (Set.ncard_le_ncard hsub)

private lemma concat_global_comp_words {V : Type*} (B : BicoloredGraph V)
    (w_of : B.graph.ConnectedComponent → List V)
    (hw_len : ∀ C, (w_of C).length + 3 ≤ 4 * C.supp.ncard)
    (hw_seq : ∀ C, B.localInversionSeq (w_of C) = B.colorFlip C.supp) :
    ∀ (l : List B.graph.ConnectedComponent), l.Nodup →
      (l.flatMap w_of).length + 3 * l.length ≤ 4 * (l.map fun C ↦ C.supp.ncard).sum ∧
        B.localInversionSeq (l.flatMap w_of) = B.colorFlip (⋃ C ∈ l, C.supp)
  | [], _ => ⟨by simp, by simp⟩
  | C :: l, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases concat_global_comp_words B w_of hw_len hw_seq l hnodup.2 with ⟨hlen, hseq⟩
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have hC := hw_len C
      lia
    · have hdisj : Disjoint C.supp (⋃ D ∈ l, D.supp) :=
        Set.disjoint_iUnion₂_right.mpr fun D hD ↦
          Set.disjoint_left.mpr fun x hxC hxD ↦ hnodup.1
            ((((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC).symm.trans
              ((SimpleGraph.ConnectedComponent.mem_supp_iff D x).mp hxD)) ▸ hD)
      rw [List.flatMap_cons, localInversionSeq_append, hw_seq C, localInversionSeq_colorFlip, hseq,
        colorFlip_colorFlip_of_disjoint B hdisj.symm, Set.union_comm, ← biUnion_list_cons]

/-- Every finite graph `G` without isolated vertices having `t ≥ 2` connected components has color
reversal number at most `4n - 3t`, where `n = Fintype.card V` and `t = Nat.card
G.ConnectedComponent`. -/
theorem colorReversalNumber_le_of_no_isolated {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ht : 2 ≤ Nat.card G.ConnectedComponent) (hiso : ∀ v : V, ∃ u : V, G.Adj v u) :
    colorReversalNumber G ≤ (4 * Fintype.card V - 3 * Nat.card G.ConnectedComponent : ℕ) := by
  classical
  cases nonempty_fintype G.ConnectedComponent
  have htF : 2 ≤ Fintype.card G.ConnectedComponent := by
    rwa [← Nat.card_eq_fintype_card]
  have hntC : Nontrivial G.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp htF
  obtain ⟨C₁, C₂, hne12⟩ := exists_pair_ne G.ConnectedComponent
  rw [colorReversalNumber_le_iff]
  intro β
  let B : BicoloredGraph V := BicoloredGraph.mk G β
  have hex : ∀ C : G.ConnectedComponent,
      ∃ w : List V, w.length + 3 ≤ 4 * C.supp.ncard ∧
        B.localInversionSeq w = B.colorFlip C.supp := by
    intro C
    cases nonempty_fintype C.supp
    have h2 : 2 ≤ Fintype.card C.supp := by
      simpa [← Nat.card_eq_fintype_card] using two_le_ncard_compSupp_of_no_isolated hiso C
    have hcr := colorReversalNumber_le_four_mul_sub_three (connected_induce_compSupp C) h2
    rw [colorReversalNumber_le_iff] at hcr
    obtain ⟨wC, hwC_len, hwC_seq⟩ := hcr (fun u : C.supp ↦ β u.1)
    have hedge : ∀ ⦃x y : V⦄, x ∈ C.supp → G.Adj x y → y ∈ C.supp :=
      fun _ _ hx hadj ↦ C.mem_supp_of_adj_mem_supp hx hadj
    refine ⟨wC.map Subtype.val, ?_, localInversionSeq_map_val_eq_colorFlip hedge hwC_seq⟩
    rw [List.length_map]
    have hncardC : C.supp.ncard = Fintype.card C.supp := Nat.card_eq_fintype_card
    lia
  choose w_of hw_len hw_seq using hex
  let tail : Finset G.ConnectedComponent := (Finset.univ.erase C₁).erase C₂
  let cs : List G.ConnectedComponent := C₁ :: C₂ :: tail.toList
  have hC₁_not_tail : C₁ ∉ tail.toList := by
    rw [Finset.mem_toList]
    exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hC₂_not_tail : C₂ ∉ tail.toList := by
    rw [Finset.mem_toList]
    exact fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hcs_nodup : cs.Nodup :=
    List.nodup_cons.mpr ⟨by simp [hne12, hC₁_not_tail],
      List.nodup_cons.mpr ⟨hC₂_not_tail, Finset.nodup_toList tail⟩⟩
  have hcs_all : ∀ C : G.ConnectedComponent, C ∈ cs := by
    intro C
    by_cases h1 : C = C₁
    · simp [cs, h1]
    · by_cases h2 : C = C₂
      · simp [cs, h2]
      · exact List.mem_cons_of_mem C₁ (List.mem_cons_of_mem C₂
          (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
            ⟨h1, Finset.mem_univ C⟩⟩)))
  have hcs_len : cs.length = Nat.card G.ConnectedComponent := by
    have hcard_tail : tail.card + 2 = Fintype.card G.ConnectedComponent := by
      have hmem2 : C₂ ∈ Finset.univ.erase C₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
      have hc1 := Finset.card_erase_add_one (Finset.mem_univ C₁)
      rw [Finset.card_univ] at hc1
      have hc2 := Finset.card_erase_add_one hmem2
      dsimp [tail]
      lia
    simp only [cs, List.length_cons, Finset.length_toList, Nat.card_eq_fintype_card]
    lia
  rcases concat_global_comp_words B w_of hw_len hw_seq cs hcs_nodup with ⟨hlen, hseq⟩
  have hsum_V : (cs.map fun C ↦ C.supp.ncard).sum = Fintype.card V := by
    rw [ncard_sum_connectedComponents G cs hcs_nodup]
    have huniv : {x : V | G.connectedComponentMk x ∈ cs} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ hcs_all (G.connectedComponentMk x)
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hunion_V : (⋃ C ∈ cs, C.supp) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion₂.mpr ⟨G.connectedComponentMk x, hcs_all _,
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  rw [hcs_len, hsum_V] at hlen
  rw [hunion_V] at hseq
  exact ⟨cs.flatMap w_of, by lia, hseq⟩

end MainGlobalBounds

/-! ### 5. Arbitrary Bicoloration Transformation Bounds -/

section TransformationBounds

private lemma exists_localInversionSeq_colorFlip_subset_seven {V : Type*} [Fintype V]
    (B : BicoloredGraph V) (hconn : B.graph.Connected) (hcard : 2 ≤ Fintype.card V) (A : Set V) :
    ∃ w : List V, w.length ≤ 7 * A.ncard ∧ B.localInversionSeq w = B.colorFlip A := by
  classical
  let l : List V := A.toFinset.toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  have hl_len : l.length = A.ncard := by
    rw [Finset.length_toList, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hl_set : {x : V | x ∈ l} = A := by ext x; simp [l]
  suffices ∀ m : List V, m.Nodup →
      ∃ w : List V, w.length ≤ 7 * m.length ∧
        B.localInversionSeq w = B.colorFlip {x : V | x ∈ m} by
    obtain ⟨w, hlen, hseq⟩ := this l hl_nodup
    exact ⟨w, hl_len ▸ hlen, hl_set ▸ hseq⟩
  intro m hm
  induction m with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a m ih =>
    rw [List.nodup_cons] at hm
    obtain ⟨w₁, hw₁_len, hw₁_seq⟩ := exists_localInversionSeq_single_seven_of_two_le B hconn hcard a
    obtain ⟨w₂, hw₂_len, hw₂_seq⟩ := ih hm.2
    have hdisj : Disjoint ({a} : Set V) {x : V | x ∈ m} :=
      Set.disjoint_singleton_left.mpr hm.1
    have hunion : ({a} : Set V) ∪ {x : V | x ∈ m} = {x : V | x ∈ a :: m} := by
      ext x
      simp [eq_comm]
    refine ⟨w₁ ++ w₂, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      lia
    · rw [localInversionSeq_append, hw₁_seq, colorFlipVertex_def, localInversionSeq_colorFlip,
        hw₂_seq, colorFlip_colorFlip_of_disjoint B hdisj.symm, Set.union_comm, hunion]

private lemma units_int_neg_of_ne {u v : ℤˣ} (hne : u ≠ v) : -u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl
  · exact False.elim (hne rfl)
  · rfl
  · rfl
  · exact False.elim (hne rfl)

private lemma colorFlip_diffSet_left {V : Type*} (G : SimpleGraph V) (β β' : Bicoloration V) :
    (BicoloredGraph.mk G β).colorFlip {v : V | β v ≠ β' v} = BicoloredGraph.mk G β' := by
  refine BicoloredGraph.ext rfl (funext fun v ↦ ?_)
  by_cases h : β v = β' v
  · rw [colorFlip_coloring, colorFlipMap_of_not_mem _ (by simp [h])]
    exact h
  · rw [colorFlip_coloring, colorFlipMap_of_mem _ h]
    exact units_int_neg_of_ne h

/-- On any connected graph `G` with `n ≥ 2` vertices, any bicoloration `β` can be transformed into
any target bicoloration `β'` (preserving `G`) using at most `(11 * n - 3) / 2` local inversions. -/
theorem exists_localInversionSeq_transform {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (β β' : Bicoloration V) :
    ∃ w : List V, w.length ≤ (11 * Fintype.card V - 3) / 2 ∧
      (BicoloredGraph.mk G β).localInversionSeq w = BicoloredGraph.mk G β' := by
  let B : BicoloredGraph V := BicoloredGraph.mk G β
  let V₀ : Set V := {v : V | β v = β' v}
  let V₁ : Set V := {v : V | β v ≠ β' v}
  have hcompl : V₀ᶜ = V₁ := by ext v; simp [V₀, V₁]
  have hpart : V₀.ncard + V₁.ncard = Fintype.card V := by
    rw [← hcompl, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  obtain ⟨w₁, hw₁_len, hw₁_seq⟩ := exists_localInversionSeq_colorFlip_subset_seven B hconn hcard V₁
  obtain ⟨w₀, hw₀_len, hw₀_seq⟩ := exists_localInversionSeq_colorFlip_subset_seven B hconn hcard V₀
  have hcr := colorReversalNumber_le_four_mul_sub_three hconn hcard
  rw [colorReversalNumber_le_iff] at hcr
  obtain ⟨w_all, hwall_len, hwall_seq⟩ := hcr β
  have hsymm : symmDiff (Set.univ : Set V) V₀ = V₁ := by
    ext v
    simp [V₀, V₁, Set.mem_symmDiff]
  have hw₁_eq : B.localInversionSeq w₁ = BicoloredGraph.mk G β' :=
    hw₁_seq.trans (colorFlip_diffSet_left G β β')
  have hw₂_eq : B.localInversionSeq (w₀ ++ w_all) = BicoloredGraph.mk G β' := by
    rw [localInversionSeq_append, hw₀_seq, localInversionSeq_colorFlip, hwall_seq,
      colorFlip_colorFlip, hsymm, colorFlip_diffSet_left]
  by_cases hcmp : 7 * V₁.ncard ≤ 7 * V₀.ncard + (4 * Fintype.card V - 3)
  · refine ⟨w₁, ?_, hw₁_eq⟩
    lia
  · refine ⟨w₀ ++ w_all, ?_, hw₂_eq⟩
    rw [List.length_append]
    lia

/-- Bicolored-graph formulation of `exists_localInversionSeq_transform`: any two bicolored graphs
`B, B'` sharing the same connected underlying graph on `n ≥ 2` vertices are connected by a sequence
of at most `(11 * n - 3) / 2` local inversions. -/
theorem exists_localInversionSeq_transform_bicolored {V : Type*} [Fintype V]
    (B B' : BicoloredGraph V) (hgraph : B.graph = B'.graph) (hconn : B.graph.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ w : List V, w.length ≤ (11 * Fintype.card V - 3) / 2 ∧
      B.localInversionSeq w = B' := by
  obtain ⟨w, hlen, hseq⟩ := exists_localInversionSeq_transform hconn hcard B.coloring B'.coloring
  refine ⟨w, hlen, ?_⟩
  cases B; cases B'; subst hgraph; exact hseq

private lemma transform_across_components {V : Type*} {G : SimpleGraph V} (β β' : Bicoloration V)
    (w_of : ∀ C : G.ConnectedComponent, List C.supp)
    (hw_len : ∀ C, 2 * (w_of C).length + 3 ≤ 11 * C.supp.ncard)
    (hw_seq : ∀ C,
      (BicoloredGraph.mk (G.induce C.supp) (fun u : C.supp ↦ β u.1)).localInversionSeq (w_of C) =
        BicoloredGraph.mk (G.induce C.supp) (fun u : C.supp ↦ β' u.1)) :
    ∀ (l : List G.ConnectedComponent), l.Nodup →
      ∀ B₁ : BicoloredGraph V, B₁.graph = G →
        (∀ C ∈ l, ∀ x ∈ C.supp, B₁.coloring x = β x) →
        let w := l.flatMap fun C ↦ (w_of C).map Subtype.val
        2 * w.length + 3 * l.length ≤ 11 * (l.map fun C ↦ C.supp.ncard).sum ∧
          (B₁.localInversionSeq w).graph = G ∧
          (∀ C ∈ l, ∀ x ∈ C.supp, (B₁.localInversionSeq w).coloring x = β' x) ∧
          (∀ x, G.connectedComponentMk x ∉ l → (B₁.localInversionSeq w).coloring x = B₁.coloring x)
  | [], _, B₁, hgr, _ => ⟨by simp, hgr, by simp, fun _ _ ↦ rfl⟩
  | C :: l, hnodup, B₁, hgr, hcol => by
    rw [List.nodup_cons] at hnodup
    have hedge : ∀ ⦃x y : V⦄, x ∈ C.supp → B₁.graph.Adj x y → y ∈ C.supp := by
      rw [hgr]; exact fun _ _ hx hadj ↦ C.mem_supp_of_adj_mem_supp hx hadj
    have hB₁_ind :
        BicoloredGraph.mk (B₁.graph.induce C.supp) (fun u : C.supp ↦ B₁.coloring u.1) =
          BicoloredGraph.mk (G.induce C.supp) (fun u : C.supp ↦ β u.1) := by
      refine BicoloredGraph.ext (by rw [hgr]) (funext fun u ↦ hcol C (List.mem_cons_self) u.1 u.2)
    have hwC' :
        (BicoloredGraph.mk (B₁.graph.induce C.supp)
            (fun u : C.supp ↦ B₁.coloring u.1)).localInversionSeq (w_of C) =
          BicoloredGraph.mk (B₁.graph.induce C.supp) (fun u : C.supp ↦ β' u.1) := by
      rw [hB₁_ind, hw_seq C, hgr]
    rcases localInversionSeq_map_val_eq_of_induce hedge hwC' with ⟨hgr2, hin2, hout2⟩
    let B₂ : BicoloredGraph V := B₁.localInversionSeq ((w_of C).map Subtype.val)
    have hgr2' : B₂.graph = G := hgr2.trans hgr
    have hcol2 : ∀ D ∈ l, ∀ x ∈ D.supp, B₂.coloring x = β x := by
      intro D hD x hxD
      have hx_notC : x ∉ C.supp := fun hxC ↦ hnodup.1
        ((((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff D x).mp hxD)) ▸ hD)
      exact (hout2 x hx_notC).trans (hcol D (List.mem_cons_of_mem C hD) x hxD)
    rcases transform_across_components β β' w_of hw_len hw_seq l hnodup.2 B₂ hgr2' hcol2 with
      ⟨hlen, hgr3, hin3, hout3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        List.map_cons, List.sum_cons]
      have hC := hw_len C
      lia
    · simpa [B₂] using hgr3
    · intro D hD x hxD
      rw [List.flatMap_cons, localInversionSeq_append]
      rcases List.mem_cons.mp hD with rfl | hDl
      · have hnotl : G.connectedComponentMk x ∉ l := by
          rw [(SimpleGraph.ConnectedComponent.mem_supp_iff D x).mp hxD]; exact hnodup.1
        exact (hout3 x hnotl).trans (hin2 x hxD)
      · exact hin3 D hDl x hxD
    · intro x hnot
      rw [List.mem_cons, not_or] at hnot
      have hx_notC : x ∉ C.supp :=
        fun hxC ↦ hnot.1 ((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hxC)
      rw [List.flatMap_cons, localInversionSeq_append]
      exact (hout3 x hnot.2).trans (hout2 x hx_notC)

/-- On any finite graph `G` without isolated vertices, any bicoloration `β` can be transformed into
any target bicoloration `β'` (preserving `G`) using at most `(11 * n - 3 * t) / 2` local
inversions, where `n = Fintype.card V` and `t = Nat.card G.ConnectedComponent`. -/
theorem exists_localInversionSeq_transform_of_no_isolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ∃ u : V, G.Adj v u) (β β' : Bicoloration V) :
    ∃ w : List V, w.length ≤ (11 * Fintype.card V - 3 * Nat.card G.ConnectedComponent) / 2 ∧
      (BicoloredGraph.mk G β).localInversionSeq w = BicoloredGraph.mk G β' := by
  classical
  cases nonempty_fintype G.ConnectedComponent
  have hex : ∀ C : G.ConnectedComponent,
      ∃ w : List C.supp, 2 * w.length + 3 ≤ 11 * C.supp.ncard ∧
        (BicoloredGraph.mk (G.induce C.supp) (fun u : C.supp ↦ β u.1)).localInversionSeq w =
          BicoloredGraph.mk (G.induce C.supp) (fun u : C.supp ↦ β' u.1) := by
    intro C
    cases nonempty_fintype C.supp
    have h2 : 2 ≤ Fintype.card C.supp := by
      simpa [← Nat.card_eq_fintype_card] using two_le_ncard_compSupp_of_no_isolated hiso C
    obtain ⟨wC, hwC_len, hwC_seq⟩ :=
      exists_localInversionSeq_transform (connected_induce_compSupp C) h2
        (fun u : C.supp ↦ β u.1) (fun u : C.supp ↦ β' u.1)
    have hncardC : C.supp.ncard = Fintype.card C.supp := Nat.card_eq_fintype_card
    exact ⟨wC, by lia, hwC_seq⟩
  choose w_of hw_len hw_seq using hex
  let cs : List G.ConnectedComponent := (Finset.univ : Finset G.ConnectedComponent).toList
  have hcs_nodup : cs.Nodup := Finset.nodup_toList _
  have hcs_all : ∀ C : G.ConnectedComponent, C ∈ cs :=
    fun C ↦ Finset.mem_toList.mpr (Finset.mem_univ C)
  have hcs_len : cs.length = Nat.card G.ConnectedComponent := by
    rw [Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]
  rcases transform_across_components β β' w_of hw_len hw_seq cs hcs_nodup (BicoloredGraph.mk G β)
      rfl (fun _ _ _ _ ↦ rfl) with ⟨hlen, hgr, hin, -⟩
  have hsum_V : (cs.map fun C ↦ C.supp.ncard).sum = Fintype.card V := by
    rw [ncard_sum_connectedComponents G cs hcs_nodup]
    have huniv : {x : V | G.connectedComponentMk x ∈ cs} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ hcs_all (G.connectedComponentMk x)
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hcs_len, hsum_V] at hlen
  refine ⟨cs.flatMap fun C ↦ (w_of C).map Subtype.val, by lia, ?_⟩
  refine BicoloredGraph.ext hgr (funext fun x ↦ ?_)
  exact hin (G.connectedComponentMk x) (hcs_all _) x
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem

end TransformationBounds

/-! ### 6. Potential-Invariant Sharpness Witness on $K_4$ -/

section CompleteGraphFin4Witness

private def fin4Star (v : Fin 4) : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x = v ∨ y = v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def k4OrbitGraph : Option (Fin 4) → SimpleGraph (Fin 4)
  | none => SimpleGraph.completeGraph (Fin 4)
  | some v => fin4Star v

private def k4NextState : Option (Fin 4) → Fin 4 → Option (Fin 4)
  | none, a => some a
  | some v, a => if a = v then none else some v

private def k4Potential : Option (Fin 4) → Bicoloration (Fin 4) → ℕ
  | none, β => (if β 1 = 1 then 3 else 0) + (if β 2 = 1 then 3 else 0)
  | some v, β =>
      let γ : Fin 4 → ℤˣ := fun x ↦ if x = v then β x else -β x
      1 + (if γ 1 = 1 then (if v = 1 then 1 else 3) else 0) +
        (if γ 2 = 1 then (if v = 2 then 1 else 3) else 0)

private lemma localComplement_k4OrbitGraph (s : Option (Fin 4)) (a : Fin 4) :
    localComplement (k4OrbitGraph s) a = k4OrbitGraph (k4NextState s a) := by
  ext x y
  rcases s with _ | v
  · simp only [k4OrbitGraph, k4NextState, localComplement_adj, SimpleGraph.completeGraph,
      SimpleGraph.top_adj, fin4Star, ne_eq]
    revert x y a; decide
  · by_cases hav : a = v
    · subst hav
      simp only [k4OrbitGraph, k4NextState, ite_true, localComplement_adj,
        SimpleGraph.completeGraph, SimpleGraph.top_adj, fin4Star, ne_eq]
      revert x y a; decide
    · simp only [k4OrbitGraph, k4NextState, hav, ite_false, localComplement_adj, fin4Star, ne_eq]
      revert hav x y a v; decide

private lemma k4OrbitGraph_eq_none_of_completeGraph {s : Option (Fin 4)}
    (h : k4OrbitGraph s = SimpleGraph.completeGraph (Fin 4)) :
    s = none := by
  rcases s with _ | v
  · rfl
  · exfalso
    fin_cases v
    · have hadj : (fin4Star 0).Adj 1 2 := by
        simpa [k4OrbitGraph] using congrArg (fun G ↦ G.Adj 1 2) h
      exact (by decide : ¬ ((1 : Fin 4) = 0 ∨ (2 : Fin 4) = 0)) hadj.2
    · have hadj : (fin4Star 1).Adj 0 2 := by
        simpa [k4OrbitGraph] using congrArg (fun G ↦ G.Adj 0 2) h
      exact (by decide : ¬ ((0 : Fin 4) = 1 ∨ (2 : Fin 4) = 1)) hadj.2
    · have hadj : (fin4Star 2).Adj 0 1 := by
        simpa [k4OrbitGraph] using congrArg (fun G ↦ G.Adj 0 1) h
      exact (by decide : ¬ ((0 : Fin 4) = 2 ∨ (1 : Fin 4) = 2)) hadj.2
    · have hadj : (fin4Star 3).Adj 0 1 := by
        simpa [k4OrbitGraph] using congrArg (fun G ↦ G.Adj 0 1) h
      exact (by decide : ¬ ((0 : Fin 4) = 3 ∨ (1 : Fin 4) = 3)) hadj.2

private lemma bicolorationStep_completeGraph_fin4 (β : Bicoloration (Fin 4)) (a x : Fin 4) :
    bicolorationStep (SimpleGraph.completeGraph (Fin 4)) β a x =
      if x = a then β x else -β x := by
  by_cases hxa : x = a
  · subst hxa; simp
  · simp only [hxa, ite_false]
    exact bicolorationStep_of_adj β (Ne.symm hxa)

private lemma bicolorationStep_fin4Star_self (β : Bicoloration (Fin 4)) (v x : Fin 4) :
    bicolorationStep (fin4Star v) β v x = if x = v then β x else -β x := by
  by_cases hxv : x = v
  · subst hxv; simp
  · simp only [hxv, ite_false]
    exact bicolorationStep_of_adj β ⟨Ne.symm hxv, Or.inl rfl⟩

private lemma bicolorationStep_fin4Star_ne (β : Bicoloration (Fin 4)) {v a : Fin 4} (hav : a ≠ v)
    (x : Fin 4) :
    bicolorationStep (fin4Star v) β a x = if x = v then -β x else β x := by
  by_cases hxv : x = v
  · subst hxv
    simp only [ite_true]; exact bicolorationStep_of_adj β ⟨hav, Or.inr rfl⟩
  · simp only [hxv, ite_false]
    refine bicolorationStep_of_not_adj β ?_
    rintro ⟨-, rfl | rfl⟩
    exacts [hav rfl, hxv rfl]

private lemma k4Potential_step (s : Option (Fin 4)) (β : Bicoloration (Fin 4)) (a : Fin 4) :
    k4Potential s β ≤
      k4Potential (k4NextState s a) (bicolorationStep (k4OrbitGraph s) β a) + 1 := by
  rcases s with _ | v
  · simp only [k4OrbitGraph, k4NextState, k4Potential, bicolorationStep_completeGraph_fin4]
    have hinv : ∀ x : Fin 4,
        (if x = a then (if x = a then β x else -β x) else -(if x = a then β x else -β x)) =
          β x := fun x ↦ by by_cases hxa : x = a <;> simp [hxa]
    rw [hinv 1, hinv 2]
    fin_cases a <;> split_ifs <;> lia
  · by_cases hav : a = v
    · subst hav
      simp only [k4OrbitGraph, k4NextState, ite_true, k4Potential, bicolorationStep_fin4Star_self]
      split_ifs <;> lia
    · simp only [k4OrbitGraph, k4NextState, hav, ite_false, k4Potential,
        bicolorationStep_fin4Star_ne β hav]
      have hother : ∀ x : Fin 4, x ≠ v →
          (if x = v then (if x = v then -β x else β x) else -(if x = v then -β x else β x)) =
            (if x = v then β x else -β x) := fun x hxv ↦ by simp [hxv]
      fin_cases v
      · rw [hother 1 (by decide), hother 2 (by decide)]; lia
      · rw [hother 2 (by decide)]; split_ifs <;> lia
      · rw [hother 1 (by decide)]; split_ifs <;> lia
      · rw [hother 1 (by decide), hother 2 (by decide)]; lia

private lemma k4Potential_localInversionSeq :
    ∀ (w : List (Fin 4)) (s : Option (Fin 4)) (B : BicoloredGraph (Fin 4)),
      B.graph = k4OrbitGraph s →
      ∃ s' : Option (Fin 4),
        (B.localInversionSeq w).graph = k4OrbitGraph s' ∧
        k4Potential s B.coloring ≤ k4Potential s' (B.localInversionSeq w).coloring + w.length
  | [], s, B, hgr => ⟨s, hgr, by simp⟩
  | a :: w, s, B, hgr => by
    have hgr1 : (B.localInversion a).graph = k4OrbitGraph (k4NextState s a) := by
      rw [localInversion_graph, hgr, localComplement_k4OrbitGraph]
    obtain ⟨s', hgr', hpot'⟩ := k4Potential_localInversionSeq w (k4NextState s a)
      (B.localInversion a) hgr1
    refine ⟨s', hgr', ?_⟩
    have hstep : k4Potential s B.coloring ≤
        k4Potential (k4NextState s a) (B.localInversion a).coloring + 1 := by
      rw [localInversion_coloring, hgr]
      exact k4Potential_step s B.coloring a
    simp only [localInversionSeq_cons, List.length_cons] at hpot' ⊢
    lia

/-- On the 4-vertex complete graph `K_4`, no local-inversion word of length at most `5` selectively
flips the two vertices `{1, 2}` while restoring `K_4`. -/
theorem not_exists_localInversionSeq_completeGraph_fin4_pair_le_five :
    ¬ ∃ w : List (Fin 4), w.length ≤ 5 ∧
      (BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 4)) (fun _ ↦ 1)).localInversionSeq w =
        (BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 4)) (fun _ ↦ 1)).colorFlip
          ({1, 2} : Set (Fin 4)) := by
  rintro ⟨w, hlen, hseq⟩
  let B₀ : BicoloredGraph (Fin 4) :=
    BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 4)) (fun _ ↦ 1)
  obtain ⟨s', hgr', hpot⟩ := k4Potential_localInversionSeq w none B₀ rfl
  have hs' : s' = none := by
    apply k4OrbitGraph_eq_none_of_completeGraph
    rw [← hgr', hseq, colorFlip_graph]
  subst hs'
  have hinit : k4Potential none B₀.coloring = 6 := by decide
  have htarget : k4Potential none (B₀.colorFlip ({1, 2} : Set (Fin 4))).coloring = 0 := by
    have hc1 : (B₀.colorFlip ({1, 2} : Set (Fin 4))).coloring 1 = -1 := by
      rw [colorFlip_coloring, colorFlipMap_of_mem _ (by simp)]
    have hc2 : (B₀.colorFlip ({1, 2} : Set (Fin 4))).coloring 2 = -1 := by
      rw [colorFlip_coloring, colorFlipMap_of_mem _ (by simp)]
    simp [k4Potential, hc1, hc2]
  rw [hseq, hinit, htarget] at hpot
  lia

/-- On the 4-vertex complete graph `K_4`, the 6-move alternating word `[1, 2, 1, 2, 1, 2]`
selectively flips the two vertices `{1, 2}` while restoring `K_4`. -/
theorem exists_localInversionSeq_completeGraph_fin4_pair_six :
    ∃ w : List (Fin 4), w.length = 6 ∧
      (BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 4)) (fun _ ↦ 1)).localInversionSeq w =
        (BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 4)) (fun _ ↦ 1)).colorFlip
          ({1, 2} : Set (Fin 4)) :=
  ⟨[1, 2, 1, 2, 1, 2], rfl, localInversionSeq_edge_reversal _ (by decide)⟩

end CompleteGraphFin4Witness

end Papers.arxiv_2510_00149
