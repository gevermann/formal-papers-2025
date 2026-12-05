module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "On Coalition Graphs and Coalition Count of Graphs", arXiv:2511.21112 (v1),
   https://arxiv.org/abs/2511.21112. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import PaperLib.Combinatorics.Domination.Domatic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coalition Count, Domatic Partitions, and Benchmark Graphs

Foundational definitions, structural bridges, and concrete benchmark evaluations for
*On Coalition Graphs and Coalition Count of Graphs* (`arXiv:2511.21112v1`) by Swathi Shetty,
Sayinath Udupa N. V., and B. R. Rakshith, formalized under standard Lean axioms on canonical
Mathlib `SimpleGraph` and `Finpartition` carriers, using `SimpleGraph.IsDomaticPartition` and
`SimpleGraph.domaticNumber` from `PaperLib.Combinatorics.Domination.Domatic`.

## Main declarations

- **Unordered coalitions and coalition count**:
  `Papers.arxiv_2511_21112.coalitionsInPartition`,
  `Papers.arxiv_2511_21112.mem_coalitionsInPartition_iff`,
  `Papers.arxiv_2511_21112.partitionCoalitionCount`,
  `Papers.arxiv_2511_21112.coalitionsInPartitionEquivEdgeSet`,
  `Papers.arxiv_2511_21112.partitionCoalitionCount_eq_ncard_edgeSet`,
  `Papers.arxiv_2511_21112.partitionCoalitionCount_eq_card_edgeFinset`,
  `Papers.arxiv_2511_21112.coalitionCount`,
  `Papers.arxiv_2511_21112.exists_isCoalitionPartition_partitionCoalitionCount_eq`,
  `Papers.arxiv_2511_21112.coalitionCount_eq_sSup_card_edgeFinset`,
  `Papers.arxiv_2511_21112.exists_isCoalitionPartition_card_edgeFinset_eq`.
- **Full (universal) vertices, domatic number, and SP-graphs**:
  `Papers.arxiv_2511_21112.isDominatingSet_singleton_iff_isUniversal`,
  `Papers.arxiv_2511_21112.isDominatingSet_singleton_iff_degree_eq_card_sub_one`,
  `Papers.arxiv_2511_21112.singleton_mem_parts_of_isUniversal`,
  `Papers.arxiv_2511_21112.universalVerts_ncard_ne_card_sub_one`,
  `Papers.arxiv_2511_21112.universalVerts_ncard_le_coalitionNumber`,
  `Papers.arxiv_2511_21112.universalVerts_ncard_le_domaticNumber`,
  `Papers.arxiv_2511_21112.IsSingletonCoalitionPartition`,
  `Papers.arxiv_2511_21112.IsSPGraph`,
  `Papers.arxiv_2511_21112.isSPGraph_iff_isCoalitionPartition_bot`,
  `Papers.arxiv_2511_21112.isSPGraph_iff_coalitionNumber_eq_card`.
- **Benchmark graphs ($K_n$, $C_4$, $P_4$, $P_6$)**:
  `Papers.arxiv_2511_21112.coalitionCount_top`,
  `Papers.arxiv_2511_21112.coalitionCount_cycleGraph_four`,
  `Papers.arxiv_2511_21112.coalitionNumber_pathGraph_four`,
  `Papers.arxiv_2511_21112.coalitionCount_pathGraph_four`,
  `Papers.arxiv_2511_21112.coalitionNumber_and_coalitionCount_incomparable`,
  `Papers.arxiv_2511_21112.pathSixPi2`,
  `Papers.arxiv_2511_21112.coalitionNumber_pathGraph_six`,
  `Papers.arxiv_2511_21112.pathSixPrintedPi3`,
  `Papers.arxiv_2511_21112.pathSixOptimalPi3`,
  `Papers.arxiv_2511_21112.forall_card_eq_five_partitionCoalitionCount_lt_five`,
  `Papers.arxiv_2511_21112.coalitionCount_pathGraph_six`.

## Source correspondence

Corresponds to `arXiv:2511.21112v1`:
- Section 1 (lines 140–151): coalition count $c(G)$ and Example 1.1 on $C_4$.
- Section 3 Observations 1–3 (lines 184–188): incomparability of $C(G)$ and $c(G)$ via $K_n$,
  $C_4$, and $P_4$; distinctness of $C(P_6)$-partitions and $c(P_6)$-achieving partitions on $P_6$;
  interpretation of $c(G)$ as the maximum edge count over coalition graphs $CG(G, \pi)$.
- Section 3 definitions (lines 189–190, 221–222): domatic partitions, domatic number $d(G)$, full
  vertices, singleton coalition partitions, and singleton-partition graphs (SP-graphs).
-/

public section

namespace Papers.arxiv_2511_21112

/-! ### 1. Unordered Coalitions in a Partition and Coalition Count -/

section CoalitionCount

variable {V W : Type*}

/-- The finset of unordered 2-element subsets `{A, B}` of `π.parts` whose parts form a dominating
coalition in `G`. -/
noncomputable def coalitionsInPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Finset (Finset (Finset V)) := by
  classical
  exact (π.parts.powersetCard 2).filter fun P ↦
    ∃ A ∈ P, ∃ B ∈ P, G.IsCoalition ((A : Finset V) : Set V) ((B : Finset V) : Set V)

/-- Unfolding equation for `coalitionsInPartition` on a finite decidable graph. -/
lemma coalitionsInPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    coalitionsInPartition G π =
      (π.parts.powersetCard 2).filter fun P ↦
        ∃ A ∈ P, ∃ B ∈ P, G.IsCoalition ((A : Finset V) : Set V) ((B : Finset V) : Set V) := by
  ext P; classical simp [coalitionsInPartition]

/-- A subset `P` belongs to `coalitionsInPartition G π` iff `P = {A, B}` for two parts `A, B` of
`π` that form a coalition in `G`. -/
@[simp, grind =]
lemma mem_coalitionsInPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) {P : Finset (Finset V)} :
    P ∈ coalitionsInPartition G π ↔
      ∃ A ∈ π.parts, ∃ B ∈ π.parts, G.IsCoalition (A : Set V) (B : Set V) ∧ P = {A, B} := by
  classical
  simp only [coalitionsInPartition, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hsub, hcard⟩, A, hAP, B, hBP, hcoal⟩
    have hAB : A ≠ B := fun h ↦ hcoal.ne (Finset.coe_inj.mpr h)
    have hpair_sub : ({A, B} : Finset (Finset V)) ⊆ P := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have hpair_eq : ({A, B} : Finset (Finset V)) = P :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard, Finset.card_pair hAB])
    exact ⟨A, hsub hAP, B, hsub hBP, hcoal, hpair_eq.symm⟩
  · rintro ⟨A, hA, B, hB, hcoal, rfl⟩
    have hAB : A ≠ B := fun h ↦ hcoal.ne (Finset.coe_inj.mpr h)
    refine ⟨⟨?_, Finset.card_pair hAB⟩, A, by simp, B, by simp, hcoal⟩
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption

/-- The number of distinct unordered coalitions among the parts of a partition `π` in `G`. -/
noncomputable def partitionCoalitionCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : ℕ :=
  (coalitionsInPartition G π).card

/-- Unfolding equation for `partitionCoalitionCount`. -/
lemma partitionCoalitionCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount G π = (coalitionsInPartition G π).card := by rfl

/-- Decidability of adjacency in the coalition graph `G.coalitionGraph π` when `G.Adj` is
decidable. -/
scoped instance instDecidableRelCoalitionGraphAdj [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    DecidableRel (G.coalitionGraph π).Adj := fun A B ↦
  decidable_of_iff' (G.IsCoalition (A.1 : Set V) (B : Set V))
    (G.coalitionGraph_adj_iff π A B)

private def edgeSetToCoalitionsInPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    (G.coalitionGraph π).edgeSet → coalitionsInPartition G π := fun ⟨e, he⟩ ↦
  ⟨(e.map Subtype.val).toFinset, by
    induction e with | h A B =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.coalitionGraph_adj_iff] at he
      change s(A.1, B.1).toFinset ∈ coalitionsInPartition G π
      rw [Sym2.toFinset_mk_eq, mem_coalitionsInPartition_iff]
      exact ⟨A.1, A.2, B.1, B.2, he, rfl⟩⟩

private lemma bijective_edgeSetToCoalitionsInPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) :
    Function.Bijective (edgeSetToCoalitionsInPartition G π) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    have hval := congrArg Subtype.val h
    dsimp only [edgeSetToCoalitionsInPartition] at hval
    induction e₁ with | h A B =>
      induction e₂ with | h C D =>
        change s(A.1, B.1).toFinset = s(C.1, D.1).toFinset at hval
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hval
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.coalitionGraph_adj_iff] at he₁
        have hAB : A.1 ≠ B.1 := fun hab ↦ he₁.ne (Finset.coe_inj.mpr hab)
        have hAmem : A.1 ∈ ({C.1, D.1} : Finset (Finset V)) := hval ▸ by simp
        have hBmem : B.1 ∈ ({C.1, D.1} : Finset (Finset V)) := hval ▸ by simp
        have hCmem : C.1 ∈ ({A.1, B.1} : Finset (Finset V)) := hval.symm ▸ by simp
        have hDmem : D.1 ∈ ({A.1, B.1} : Finset (Finset V)) := hval.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hAmem hBmem hCmem hDmem
        apply Subtype.ext
        dsimp only
        rw [Sym2.eq_iff]
        rcases hAmem with hAC | hAD <;> rcases hBmem with hBC | hBD
        · exact absurd (hAC.trans hBC.symm) hAB
        · exact Or.inl ⟨Subtype.ext hAC, Subtype.ext hBD⟩
        · exact Or.inr ⟨Subtype.ext hAD, Subtype.ext hBC⟩
        · exact absurd (hAD.trans hBD.symm) hAB
  · rintro ⟨P, hP⟩
    obtain ⟨A, hA, B, hB, hcoal, rfl⟩ := (mem_coalitionsInPartition_iff G π).mp hP
    refine ⟨⟨s(⟨A, hA⟩, ⟨B, hB⟩), ?_⟩, ?_⟩
    · rwa [SimpleGraph.mem_edgeSet, SimpleGraph.coalitionGraph_adj_iff]
    · apply Subtype.ext
      change s(A, B).toFinset = {A, B}
      exact Sym2.toFinset_mk_eq

/-- Canonical bijection between the unordered coalitions in `π` and the edge set of the coalition
graph `G.coalitionGraph π`. -/
noncomputable def coalitionsInPartitionEquivEdgeSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) :
    coalitionsInPartition G π ≃ (G.coalitionGraph π).edgeSet :=
  (Equiv.ofBijective (edgeSetToCoalitionsInPartition G π)
    (bijective_edgeSetToCoalitionsInPartition G π)).symm

/-- The number of coalitions in `π` equals the cardinality of the edge set of `G.coalitionGraph π`.
-/
theorem partitionCoalitionCount_eq_ncard_edgeSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount G π = (G.coalitionGraph π).edgeSet.ncard := by
  rw [partitionCoalitionCount_def, ← Set.ncard_coe_finset (coalitionsInPartition G π)]
  change Nat.card (coalitionsInPartition G π) = Nat.card (G.coalitionGraph π).edgeSet
  exact Nat.card_congr (coalitionsInPartitionEquivEdgeSet G π)

/-- The number of coalitions in `π` equals `(G.coalitionGraph π).edgeFinset.card`. -/
@[simp]
theorem partitionCoalitionCount_eq_card_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : Finpartition (Finset.univ : Finset V))
    [DecidableRel (G.coalitionGraph π).Adj] :
    partitionCoalitionCount G π = (G.coalitionGraph π).edgeFinset.card := by
  rw [partitionCoalitionCount_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- A partition `π` with `k` parts determines at most `k.choose 2` coalitions. -/
lemma partitionCoalitionCount_le_choose_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount G π ≤ π.parts.card.choose 2 := by
  classical
  rw [partitionCoalitionCount_def, ← Finset.card_powersetCard 2 π.parts]
  exact Finset.card_le_card (by
    intro P hP
    rw [mem_coalitionsInPartition_iff] at hP
    obtain ⟨A, hA, B, hB, hcoal, rfl⟩ := hP
    have hAB : A ≠ B := fun h ↦ hcoal.ne (Finset.coe_inj.mpr h)
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hAB⟩
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption)

/-- Any vertex partition of `G` determines at most `(Fintype.card V).choose 2` coalitions. -/
lemma partitionCoalitionCount_le_card_choose_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount G π ≤ (Fintype.card V).choose 2 :=
  (partitionCoalitionCount_le_choose_two G π).trans
    (Nat.choose_le_choose 2 (π.card_parts_le_card.trans_eq Finset.card_univ))

/-- Transporting a vertex partition along a graph isomorphism preserves its coalition count. -/
lemma partitionCoalitionCount_mapFinpartition [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount H (e.mapFinpartition π) = partitionCoalitionCount G π := by
  classical
  rw [partitionCoalitionCount_eq_card_edgeFinset, partitionCoalitionCount_eq_card_edgeFinset]
  exact (e.coalitionGraphIso π).symm.card_edgeFinset_eq

/-- The **coalition count** $c(G)$ of a finite graph `G`: the maximum number of distinct coalitions
over all coalition partitions of `G`. -/
noncomputable def coalitionCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {m | ∃ π : Finpartition (Finset.univ : Finset V),
    G.IsCoalitionPartition π ∧ partitionCoalitionCount G π = m}

/-- Unfolding equation for `coalitionCount`. -/
lemma coalitionCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    coalitionCount G =
      sSup {m | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsCoalitionPartition π ∧ partitionCoalitionCount G π = m} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {m | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @SimpleGraph.IsCoalitionPartition V _ inst G π ∧
        @partitionCoalitionCount V _ inst G π = m}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

private lemma bddAbove_coalitionPartition_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {m | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ partitionCoalitionCount G π = m} :=
  ⟨(Fintype.card V).choose 2, fun _ ⟨π, _, hm⟩ ↦
    hm ▸ partitionCoalitionCount_le_card_choose_two G π⟩

/-- Every finite graph admits a coalition partition attaining `coalitionCount G`. -/
theorem exists_isCoalitionPartition_partitionCoalitionCount_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ partitionCoalitionCount G π = coalitionCount G := by
  rw [coalitionCount_def]
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  exact Nat.sSup_mem
    (s := {m | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ partitionCoalitionCount G π = m})
    ⟨partitionCoalitionCount G π, π, hπ, rfl⟩ (bddAbove_coalitionPartition_count G)

/-- Every coalition partition of `G` has at most `coalitionCount G` coalitions. -/
lemma partitionCoalitionCount_le_coalitionCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) : partitionCoalitionCount G π ≤ coalitionCount G := by
  rw [coalitionCount_def]
  exact le_csSup (bddAbove_coalitionPartition_count G) ⟨π, hπ, rfl⟩

/-- The coalition count of a graph on `n` vertices is at most `n.choose 2`. -/
lemma coalitionCount_le_choose_two [Fintype V] (G : SimpleGraph V) :
    coalitionCount G ≤ (Fintype.card V).choose 2 := by
  classical
  obtain ⟨π, _, hcount⟩ := exists_isCoalitionPartition_partitionCoalitionCount_eq G
  exact hcount ▸ partitionCoalitionCount_le_card_choose_two G π

/-- Isomorphic finite graphs have equal coalition count. -/
lemma coalitionCount_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : coalitionCount G = coalitionCount H := by
  classical
  rw [coalitionCount_def, coalitionCount_def]; congr 1; ext m
  refine ⟨fun ⟨π, hπ, hm⟩ ↦ ?_, fun ⟨σ, hσ, hm⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (e.isCoalitionPartition_map_iff π).mpr hπ,
      (partitionCoalitionCount_mapFinpartition e π).trans hm⟩
  · exact ⟨e.symm.mapFinpartition σ, (e.symm.isCoalitionPartition_map_iff σ).mpr hσ,
      (partitionCoalitionCount_mapFinpartition e.symm σ).trans hm⟩

/-- The coalition count `coalitionCount G` equals the supremum of edge counts over all coalition
graphs `G.coalitionGraph π` of coalition partitions `π` of `G`. -/
theorem coalitionCount_eq_sSup_card_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    coalitionCount G =
      sSup {m | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsCoalitionPartition π ∧ (G.coalitionGraph π).edgeFinset.card = m} := by
  rw [coalitionCount_def]; simp

/-- Every finite decidable graph admits a coalition partition `π` whose coalition graph has
`coalitionCount G` edges. -/
theorem exists_isCoalitionPartition_card_edgeFinset_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ (G.coalitionGraph π).edgeFinset.card = coalitionCount G := by
  simpa using exists_isCoalitionPartition_partitionCoalitionCount_eq G

end CoalitionCount

/-! ### 2. Full (Universal) Vertices, Domatic Partitions, and SP-Graphs -/

section DomaticAndSP

variable {V W : Type*}

/-- A singleton `{v}` dominates `G` if and only if `v` is a universal (full) vertex of `G`. -/
lemma isDominatingSet_singleton_iff_isUniversal (G : SimpleGraph V) (v : V) :
    G.IsDominatingSet ({v} : Set V) ↔ G.IsUniversal v := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine ⟨fun h w hvw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨u, hu, hadj⟩ := h w (by simpa [eq_comm] using hvw)
    exact ((Set.mem_singleton_iff.mp hu) ▸ hadj).symm
  · exact ⟨v, Set.mem_singleton v, (h (by simpa [eq_comm] using hw)).symm⟩

/-- On a finite decidable graph, `{v}` dominates `G` iff `v` has degree `Fintype.card V - 1`. -/
lemma isDominatingSet_singleton_iff_degree_eq_card_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.IsDominatingSet ({v} : Set V) ↔ G.degree v = Fintype.card V - 1 := by
  rw [isDominatingSet_singleton_iff_isUniversal, G.degree_eq_card_sub_one]

/-- Every universal vertex of `G` forms a singleton part `{u}` in every coalition partition of `G`.
-/
lemma singleton_mem_parts_of_isUniversal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π) {u : V}
    (hu : G.IsUniversal u) : ({u} : Finset V) ∈ π.parts := by
  obtain ⟨A, hA, huA⟩ := π.exists_mem (Finset.mem_univ u)
  have hdom_u : G.IsDominatingSet ({u} : Set V) :=
    (isDominatingSet_singleton_iff_isUniversal G u).mpr hu
  have hdom_A : G.IsDominatingSet (A : Set V) :=
    hdom_u.mono (Set.singleton_subset_iff.mpr huA)
  have hcard : A.card = 1 := ((G.isCoalitionPartition_iff π).mp hπ).2 A hA hdom_A
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  rwa [Finset.mem_singleton.mp huA]

/-- A finite graph on `V` has at most `Fintype.card V` universal vertices. -/
lemma universalVerts_ncard_le_card [Fintype V] (G : SimpleGraph V) :
    G.universalVerts.ncard ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ G.universalVerts)).trans_eq (by simp)

/-- On a nonempty finite graph, the number of universal vertices cannot equal `Fintype.card V - 1`
(if `n - 1` vertices are adjacent to every other vertex, the remaining vertex is also universal). -/
theorem universalVerts_ncard_ne_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.universalVerts.ncard ≠ Fintype.card V - 1 := by
  intro h
  have hsum : G.universalVerts.ncard + G.universalVertsᶜ.ncard = Fintype.card V := by
    simpa using Set.ncard_add_ncard_compl G.universalVerts
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hc1 : G.universalVertsᶜ.ncard = 1 := by omega
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc1
  have hx_not : ¬ G.IsUniversal x := by
    have hxmem : x ∈ G.universalVertsᶜ := hx ▸ Set.mem_singleton x
    exact hxmem
  apply hx_not
  intro w hxw
  have hw_not_compl : w ∉ G.universalVertsᶜ := by
    rw [hx, Set.mem_singleton_iff]
    exact hxw.symm
  have hw_univ : G.IsUniversal w := Set.notMem_compl_iff.mp hw_not_compl
  exact (hw_univ hxw.symm).symm

/-- The number of universal vertices of `G` is at most its coalition number `G.coalitionNumber`. -/
theorem universalVerts_ncard_le_coalitionNumber [Fintype V] (G : SimpleGraph V) :
    G.universalVerts.ncard ≤ G.coalitionNumber := by
  classical
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  refine le_trans ?_ (G.card_le_coalitionNumber_of_isCoalitionPartition hπ)
  have hsub : (singleton : V → Finset V) '' G.universalVerts ⊆ (π.parts : Set (Finset V)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact singleton_mem_parts_of_isUniversal hπ hu
  calc
    G.universalVerts.ncard
      = ((singleton : V → Finset V) '' G.universalVerts).ncard :=
          (Set.ncard_image_of_injective G.universalVerts Finset.singleton_injective).symm
    _ ≤ (π.parts : Set (Finset V)).ncard := Set.ncard_le_ncard hsub
    _ = π.parts.card := Set.ncard_coe_finset π.parts

/-- The number of universal vertices of `G` is at most its domatic number `G.domaticNumber`. -/
theorem universalVerts_ncard_le_domaticNumber [Fintype V] (G : SimpleGraph V) :
    G.universalVerts.ncard ≤ G.domaticNumber := by
  classical
  let U : Finset V := Finset.univ.filter fun u : V ↦ G.IsUniversal u
  have hU_eq : (U : Set V) = G.universalVerts := by ext u; simp [U, SimpleGraph.universalVerts]
  have hU_ncard : G.universalVerts.ncard = U.card := by
    rw [← hU_eq, Set.ncard_coe_finset]
  rw [hU_ncard]
  let R : Finset V := Finset.univ \ U
  by_cases hR : R = ∅
  · have hU_univ : U = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hv
      exact Finset.notMem_empty v (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
    have hbot : G.IsDomaticPartition ⊥ := by
      rw [SimpleGraph.isDomaticPartition_iff]
      intro A hA
      obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have huU : u ∈ U := hU_univ ▸ Finset.mem_univ u
      rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
      exact (Finset.mem_filter.mp huU).2
    rw [hU_univ]
    simpa [Finpartition.card_bot] using G.card_le_domaticNumber_of_isDomaticPartition hbot
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
    have hRdom : G.IsDominatingSet (R : Set V) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro x hx
      have hxU : x ∈ U := by
        by_contra hxnotU
        exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotU⟩)
      obtain ⟨r, hrR⟩ := hRne
      have hxr : x ≠ r := fun heq ↦ (Finset.mem_sdiff.mp hrR).2 (heq ▸ hxU)
      exact ⟨r, hrR, (Finset.mem_filter.mp hxU).2 hxr⟩
    let partOf : Bool → Finset V | true => R | false => U
    let POf : ∀ b : Bool, Finpartition (partOf b)
      | true => Finpartition.indiscrete hRne.ne_empty
      | false => ⊥
    let P : Finpartition (Finset.univ : Finset V) :=
      (Finpartition.combine (I := (Finset.univ : Finset Bool)) POf (by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro b₁ _ b₂ _ hb
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · exact disjoint_sdiff_self_left.symm
        · exact disjoint_sdiff_self_left
        · exact absurd rfl hb)).copy (by
        rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
          Finset.sup_insert, Finset.sup_singleton]
        simp [partOf, R])
    have hP_dom : G.IsDomaticPartition P := by
      rw [SimpleGraph.isDomaticPartition_iff]
      intro A hA
      simp only [P, Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Bool.exists_bool, POf, Finpartition.mem_bot_iff,
        Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
      rcases hA with ⟨u, huU, rfl⟩ | rfl
      · rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
        exact (Finset.mem_filter.mp huU).2
      · exact hRdom
    have hU_sub : U.map ⟨singleton, Finset.singleton_injective⟩ ⊆ P.parts := by
      intro A hA
      obtain ⟨u, huU, rfl⟩ := Finset.mem_map.mp hA
      simp only [P, Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Bool.exists_bool, POf, Finpartition.mem_bot_iff]
      exact Or.inl ⟨u, huU, rfl⟩
    calc
      U.card = (U.map ⟨singleton, Finset.singleton_injective⟩).card := (Finset.card_map _).symm
      _ ≤ P.parts.card := Finset.card_le_card hU_sub
      _ ≤ G.domaticNumber := G.card_le_domaticNumber_of_isDomaticPartition hP_dom

private lemma finpartition_eq_bot_of_forall_card_eq_one [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} (h : ∀ A ∈ π.parts, A.card = 1) :
    π = ⊥ := by
  ext A
  rw [Finpartition.mem_bot_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨u, hu, hAu⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (h A hA)
    exact ⟨u, Finset.mem_univ u, rfl⟩
  · subst hAu
    obtain ⟨B, hB, huB⟩ := π.exists_mem hu
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h B hB)
    rw [Finset.mem_singleton.mp huB]
    exact hB

private lemma finpartition_eq_bot_of_card_parts_eq_card [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} (hcard : π.parts.card = Fintype.card V) :
    π = ⊥ := by
  apply finpartition_eq_bot_of_forall_card_eq_one
  have hge : ∀ A ∈ π.parts, 1 ≤ A.card := fun A hA ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
  have hsum : ∑ A ∈ π.parts, A.card = ∑ _ ∈ π.parts, 1 := by
    rw [π.sum_card_parts, Finset.card_univ, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  exact fun A hA ↦ ((Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm A hA).symm

/-- A vertex partition `π` is a **singleton coalition partition** of `G` if `π` is a coalition
partition and every part of `π` has cardinality `1`. -/
def IsSingletonCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  G.IsCoalitionPartition π ∧ ∀ A ∈ π.parts, A.card = 1

/-- Unfolding equation for `IsSingletonCoalitionPartition`. -/
lemma isSingletonCoalitionPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSingletonCoalitionPartition G π =
      (G.IsCoalitionPartition π ∧ ∀ A ∈ π.parts, A.card = 1) := by rfl

/-- Characterization of `IsSingletonCoalitionPartition`. -/
@[simp, grind =]
lemma isSingletonCoalitionPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSingletonCoalitionPartition G π ↔
      G.IsCoalitionPartition π ∧ ∀ A ∈ π.parts, A.card = 1 := by rfl

/-- A finite graph `G` is a **singleton-partition graph** (**SP-graph**) if it admits a singleton
coalition partition. -/
def IsSPGraph [Fintype V] (G : SimpleGraph V) : Prop := by
  classical exact ∃ π : Finpartition (Finset.univ : Finset V), IsSingletonCoalitionPartition G π

/-- Unfolding equation for `IsSPGraph`. -/
lemma isSPGraph_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsSPGraph G =
      (∃ π : Finpartition (Finset.univ : Finset V), IsSingletonCoalitionPartition G π) := by
  let f : DecidableEq V → Prop := fun inst ↦
    ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsSingletonCoalitionPartition V _ inst G π
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

/-- Existential characterization of `IsSPGraph`. -/
@[grind =]
lemma isSPGraph_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsSPGraph G ↔
      ∃ π : Finpartition (Finset.univ : Finset V), IsSingletonCoalitionPartition G π := by
  rw [isSPGraph_def]

/-- `G` is an SP-graph if and only if the discrete partition `⊥` is a coalition partition of `G`. -/
@[simp]
theorem isSPGraph_iff_isCoalitionPartition_bot [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsSPGraph G ↔ G.IsCoalitionPartition ⊥ := by
  rw [isSPGraph_iff]
  refine ⟨fun ⟨π, hπ, hsing⟩ ↦ ?_, fun hbot ↦ ⟨⊥, hbot, fun A hA ↦ ?_⟩⟩
  · rwa [finpartition_eq_bot_of_forall_card_eq_one hsing] at hπ
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp

/-- `G` is an SP-graph if and only if `G.coalitionNumber = Fintype.card V`. -/
theorem isSPGraph_iff_coalitionNumber_eq_card [Fintype V] (G : SimpleGraph V) :
    IsSPGraph G ↔ G.coalitionNumber = Fintype.card V := by
  classical
  rw [isSPGraph_iff_isCoalitionPartition_bot]
  refine ⟨fun hbot ↦ le_antisymm G.coalitionNumber_le_card ?_, fun hcard ↦ ?_⟩
  · simpa [Finpartition.card_bot] using G.card_le_coalitionNumber_of_isCoalitionPartition hbot
  · obtain ⟨π, hπ, hc⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
    rwa [finpartition_eq_bot_of_card_parts_eq_card (hc.trans hcard)] at hπ

/-- Graph isomorphism preserves the SP-graph property. -/
lemma isSPGraph_iso_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsSPGraph G ↔ IsSPGraph H := by
  rw [isSPGraph_iff_coalitionNumber_eq_card, isSPGraph_iff_coalitionNumber_eq_card,
    e.coalitionNumber_eq, Fintype.card_congr e.toEquiv]

end DomaticAndSP

/-! ### 3. Benchmark Graphs: Complete Graphs, $C_4$, $P_4$, and $P_6$ -/

section Benchmarks

variable {V : Type*}

/-- Every nonempty part of a partition on $K_V$ dominates $K_V$, so no coalitions exist in any
partition of $K_V$. -/
@[simp]
lemma coalitionsInPartition_top [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    coalitionsInPartition (⊤ : SimpleGraph V) π = ∅ := by
  ext P
  simp only [mem_coalitionsInPartition_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro A hA _ _ hcoal _
  obtain ⟨u, huA⟩ := π.nonempty_of_mem_parts hA
  have hu_dom : (⊤ : SimpleGraph V).IsDominatingSet ({u} : Set V) := by
    rw [isDominatingSet_singleton_iff_isUniversal]
    exact fun _ hne ↦ hne
  exact hcoal.not_isDominatingSet_left (hu_dom.mono (Set.singleton_subset_iff.mpr huA))

/-- Every partition of $K_V$ has `0` coalitions. -/
lemma partitionCoalitionCount_top [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    partitionCoalitionCount (⊤ : SimpleGraph V) π = 0 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_top, Finset.card_empty]

/-- The coalition count of the complete graph $K_V$ is `0`. -/
@[simp]
theorem coalitionCount_top [Fintype V] : coalitionCount (⊤ : SimpleGraph V) = 0 := by
  classical
  obtain ⟨π, _, hcount⟩ :=
    exists_isCoalitionPartition_partitionCoalitionCount_eq (⊤ : SimpleGraph V)
  rw [← hcount, partitionCoalitionCount_top]

/-- On the 4-cycle $C_4$, the discrete partition `⊥` into singletons is a singleton coalition
partition. -/
theorem isSingletonCoalitionPartition_cycleGraph_four_bot :
    IsSingletonCoalitionPartition (SimpleGraph.cycleGraph 4) ⊥ := by
  rw [isSingletonCoalitionPartition_iff, SimpleGraph.isCoalitionPartition_iff]
  refine ⟨⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩, fun A hA ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    have hex : ∀ x : Fin 4, ∃ y : Fin 4,
        (SimpleGraph.cycleGraph 4).IsCoalition (({x} : Finset (Fin 4)) : Set (Fin 4))
          (({y} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    obtain ⟨v, hv⟩ := hex u
    exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp

/-- The discrete singleton partition `⊥` of $C_4$ produces `6` coalitions. -/
theorem partitionCoalitionCount_cycleGraph_four_bot :
    partitionCoalitionCount (SimpleGraph.cycleGraph 4) ⊥ = 6 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_def]
  decide

/-- The coalition count of the 4-cycle $C_4$ equals `6`. -/
theorem coalitionCount_cycleGraph_four : coalitionCount (SimpleGraph.cycleGraph 4) = 6 := by
  refine le_antisymm ?_ ?_
  · exact (coalitionCount_le_choose_two (SimpleGraph.cycleGraph 4)).trans_eq (by decide)
  · exact partitionCoalitionCount_cycleGraph_four_bot ▸
      partitionCoalitionCount_le_coalitionCount isSingletonCoalitionPartition_cycleGraph_four_bot.1

private lemma isCoalitionPartition_pathGraph_four_bot :
    (SimpleGraph.pathGraph 4).IsCoalitionPartition ⊥ := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    have hex : ∀ x : Fin 4, ∃ y : Fin 4,
        (SimpleGraph.pathGraph 4).IsCoalition (({x} : Finset (Fin 4)) : Set (Fin 4))
          (({y} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    obtain ⟨v, hv⟩ := hex u
    exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp

private lemma partitionCoalitionCount_pathGraph_four_bot :
    partitionCoalitionCount (SimpleGraph.pathGraph 4) ⊥ = 4 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_def]
  decide

/-- The coalition number of the 4-vertex path $P_4$ is `4`. -/
theorem coalitionNumber_pathGraph_four : (SimpleGraph.pathGraph 4).coalitionNumber = 4 := by
  refine le_antisymm ((SimpleGraph.pathGraph 4).coalitionNumber_le_card.trans_eq (by simp)) ?_
  simpa [Finpartition.card_bot] using
    (SimpleGraph.pathGraph 4).card_le_coalitionNumber_of_isCoalitionPartition
      isCoalitionPartition_pathGraph_four_bot

/-- The coalition count of the 4-vertex path $P_4$ is `4`. -/
theorem coalitionCount_pathGraph_four : coalitionCount (SimpleGraph.pathGraph 4) = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, _, hcount⟩ :=
      exists_isCoalitionPartition_partitionCoalitionCount_eq (SimpleGraph.pathGraph 4)
    rw [← hcount]
    have hle4 : π.parts.card ≤ 4 := π.card_parts_le_card.trans_eq (by simp)
    by_cases hcard4 : π.parts.card = 4
    · rw [finpartition_eq_bot_of_card_parts_eq_card hcard4,
        partitionCoalitionCount_pathGraph_four_bot]
    · have hle3 : π.parts.card ≤ 3 := by omega
      exact (partitionCoalitionCount_le_choose_two _ π).trans
        ((Nat.choose_le_choose 2 hle3).trans (by decide))
  · calc 4 = partitionCoalitionCount (SimpleGraph.pathGraph 4) ⊥ :=
          partitionCoalitionCount_pathGraph_four_bot.symm
      _ ≤ coalitionCount (SimpleGraph.pathGraph 4) :=
          partitionCoalitionCount_le_coalitionCount isCoalitionPartition_pathGraph_four_bot

/-- The coalition number $C(G)$ and coalition count $c(G)$ are incomparable across finite graphs:
$c(K_4) < C(K_4)$, $C(C_4) < c(C_4)$, and $c(P_4) = C(P_4)$. -/
theorem coalitionNumber_and_coalitionCount_incomparable :
    coalitionCount (⊤ : SimpleGraph (Fin 4)) < (⊤ : SimpleGraph (Fin 4)).coalitionNumber ∧
      (SimpleGraph.cycleGraph 4).coalitionNumber < coalitionCount (SimpleGraph.cycleGraph 4) ∧
      coalitionCount (SimpleGraph.pathGraph 4) = (SimpleGraph.pathGraph 4).coalitionNumber := by
  rw [coalitionCount_top, SimpleGraph.coalitionNumber_top,
    SimpleGraph.coalitionNumber_cycleGraph_four, coalitionCount_cycleGraph_four,
    coalitionCount_pathGraph_four, coalitionNumber_pathGraph_four]
  simp

/-- The 5-part vertex partition `{{1}, {3}, {0, 5}, {2}, {4}}` of $P_6$ (`0`-indexed for
$\pi_2 = \{\{v_2\}, \{v_4\}, \{v_1, v_6\}, \{v_3\}, \{v_5\}\}$). -/
def pathSixPi2 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{1}, {3}, {0, 5}, {2}, {4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Parts of `pathSixPi2`. -/
@[simp]
lemma parts_pathSixPi2 :
    pathSixPi2.parts = ({{1}, {3}, {0, 5}, {2}, {4}} : Finset (Finset (Fin 6))) := by rfl

/-- `pathSixPi2` is a coalition partition of $P_6$. -/
theorem isCoalitionPartition_pathSixPi2 :
    (SimpleGraph.pathGraph 6).IsCoalitionPartition pathSixPi2 := by
  rw [SimpleGraph.isCoalitionPartition_iff, parts_pathSixPi2]
  decide

/-- `pathSixPi2` has `5` parts. -/
theorem card_parts_pathSixPi2 : pathSixPi2.parts.card = 5 := by
  rw [parts_pathSixPi2]
  decide

/-- `pathSixPi2` determines `3` coalitions in $P_6$. -/
theorem partitionCoalitionCount_pathSixPi2 :
    partitionCoalitionCount (SimpleGraph.pathGraph 6) pathSixPi2 = 3 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_def, parts_pathSixPi2]
  decide

/-- The coalition number of the 6-vertex path $P_6$ is `5`. -/
theorem coalitionNumber_pathGraph_six : (SimpleGraph.pathGraph 6).coalitionNumber = 5 := by
  refine le_antisymm ?_ ?_
  · have hle6 : (SimpleGraph.pathGraph 6).coalitionNumber ≤ 6 :=
      (SimpleGraph.pathGraph 6).coalitionNumber_le_card.trans_eq (by simp)
    have hne6 : (SimpleGraph.pathGraph 6).coalitionNumber ≠ 6 := by
      intro heq
      have hsp : IsSPGraph (SimpleGraph.pathGraph 6) :=
        (isSPGraph_iff_coalitionNumber_eq_card (SimpleGraph.pathGraph 6)).mpr heq
      have hbot : (SimpleGraph.pathGraph 6).IsCoalitionPartition ⊥ :=
        (isSPGraph_iff_isCoalitionPartition_bot (SimpleGraph.pathGraph 6)).mp hsp
      have h0mem : ({(0 : Fin 6)} : Finset (Fin 6)) ∈
          (⊥ : Finpartition (Finset.univ : Finset (Fin 6))).parts :=
        Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      have h0notdom : ¬ (SimpleGraph.pathGraph 6).IsDominatingSet
          (({(0 : Fin 6)} : Finset (Fin 6)) : Set (Fin 6)) := by decide
      obtain ⟨B, hB, hcoal⟩ := ((SimpleGraph.pathGraph 6).isCoalitionPartition_iff ⊥).mp hbot |>.1
        {0} h0mem h0notdom
      obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      have hno : ∀ w : Fin 6, ¬ (SimpleGraph.pathGraph 6).IsCoalition
          (({(0 : Fin 6)} : Finset (Fin 6)) : Set (Fin 6))
          (({w} : Finset (Fin 6)) : Set (Fin 6)) := by decide
      exact hno v hcoal
    omega
  · rw [← card_parts_pathSixPi2]
    exact (SimpleGraph.pathGraph 6).card_le_coalitionNumber_of_isCoalitionPartition
      isCoalitionPartition_pathSixPi2

/-- The printed 4-part partition `{{1, 3}, {5}, {0, 2}, {4}}` of $P_6$ (`0`-indexed for
$\pi_3 = \{\{v_2, v_4\}, \{v_6\}, \{v_1, v_3\}, \{v_5\}\}$). -/
def pathSixPrintedPi3 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{1, 3}, {5}, {0, 2}, {4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Parts of `pathSixPrintedPi3`. -/
@[simp]
lemma parts_pathSixPrintedPi3 :
    pathSixPrintedPi3.parts = ({{1, 3}, {5}, {0, 2}, {4}} : Finset (Finset (Fin 6))) := by rfl

/-- `pathSixPrintedPi3` is a coalition partition of $P_6$. -/
theorem isCoalitionPartition_pathSixPrintedPi3 :
    (SimpleGraph.pathGraph 6).IsCoalitionPartition pathSixPrintedPi3 := by
  rw [SimpleGraph.isCoalitionPartition_iff, parts_pathSixPrintedPi3]
  decide

/-- `pathSixPrintedPi3` determines `4` coalitions in $P_6$ (`{1, 3} ∪ {0, 2}` misses vertex `5`). -/
theorem partitionCoalitionCount_pathSixPrintedPi3 :
    partitionCoalitionCount (SimpleGraph.pathGraph 6) pathSixPrintedPi3 = 4 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_def, parts_pathSixPrintedPi3]
  decide

/-- The 4-part partition `{{0, 4}, {1, 5}, {2}, {3}}` of $P_6$ attaining $c(P_6) = 5$. -/
def pathSixOptimalPi3 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0, 4}, {1, 5}, {2}, {3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Parts of `pathSixOptimalPi3`. -/
@[simp]
lemma parts_pathSixOptimalPi3 :
    pathSixOptimalPi3.parts = ({{0, 4}, {1, 5}, {2}, {3}} : Finset (Finset (Fin 6))) := by rfl

/-- `pathSixOptimalPi3` is a coalition partition of $P_6$. -/
theorem isCoalitionPartition_pathSixOptimalPi3 :
    (SimpleGraph.pathGraph 6).IsCoalitionPartition pathSixOptimalPi3 := by
  rw [SimpleGraph.isCoalitionPartition_iff, parts_pathSixOptimalPi3]
  decide

/-- `pathSixOptimalPi3` determines `5` coalitions in $P_6$. -/
theorem partitionCoalitionCount_pathSixOptimalPi3 :
    partitionCoalitionCount (SimpleGraph.pathGraph 6) pathSixOptimalPi3 = 5 := by
  rw [partitionCoalitionCount_def, coalitionsInPartition_def, parts_pathSixOptimalPi3]
  decide

private lemma isCoalition_singleton_pathGraph_six_iff (u v : Fin 6) :
    (SimpleGraph.pathGraph 6).IsCoalition (({u} : Finset (Fin 6)) : Set (Fin 6))
        (({v} : Finset (Fin 6)) : Set (Fin 6)) ↔
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  revert u v; decide

private lemma parts_eq_insert_of_card_eq_five
    {π : Finpartition (Finset.univ : Finset (Fin 6))} (hcard : π.parts.card = 5) :
    ∃ M ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
      π.parts = insert M ((Finset.univ \ M).image singleton) := by
  have hge : ∀ A ∈ π.parts, 1 ≤ A.card := fun A hA ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
  have hsum : ∑ A ∈ π.parts, A.card = 6 := by simpa using π.sum_card_parts
  have hex2 : ∃ M ∈ π.parts, 2 ≤ M.card := by
    by_contra hall
    push Not at hall
    have heq1 : ∀ A ∈ π.parts, A.card = 1 := fun A hA ↦ by
      have := hge A hA; have := hall A hA; omega
    have : ∑ A ∈ π.parts, A.card = 5 := by
      rw [Finset.sum_congr rfl heq1, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    omega
  obtain ⟨M, hM, hM2⟩ := hex2
  have hcard_erase : (π.parts.erase M).card = 4 := by
    have := Finset.card_erase_add_one hM; omega
  have hsum_erase : ∑ A ∈ π.parts.erase M, A.card + M.card = 6 := by
    simpa using Finset.sum_erase_add π.parts Finset.card hM |>.trans hsum
  have hge_erase : ∑ A ∈ π.parts.erase M, 1 ≤ ∑ A ∈ π.parts.erase M, A.card :=
    Finset.sum_le_sum fun A hA ↦ hge A (Finset.mem_of_mem_erase hA)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_erase] at hge_erase
  have hM_card : M.card = 2 := by omega
  have hsum_erase_eq : ∑ A ∈ π.parts.erase M, A.card = ∑ _ ∈ π.parts.erase M, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_erase]; omega
  have hall1 : ∀ A ∈ π.parts.erase M, A.card = 1 := fun A hA ↦
    ((Finset.sum_eq_sum_iff_of_le fun B hB ↦ hge B (Finset.mem_of_mem_erase hB)).mp
      hsum_erase_eq.symm A hA).symm
  refine ⟨M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hM_card⟩, ?_⟩
  have herase_eq : π.parts.erase M = (Finset.univ \ M).image singleton := by
    ext A
    refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hall1 A hA)
      have hne : ({u} : Finset (Fin 6)) ≠ M := (Finset.mem_erase.mp hA).1
      have hu_notM : u ∉ M := fun huM ↦
        Finset.disjoint_left.mp (π.disjoint (Finset.mem_of_mem_erase hA) hM hne)
          (Finset.mem_singleton_self u) huM
      exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notM⟩, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
      have hu_notM : u ∉ M := (Finset.mem_sdiff.mp hu).2
      obtain ⟨B, hB, huB⟩ := π.exists_mem (Finset.mem_univ u)
      have hBM : B ≠ M := fun heq ↦ hu_notM (heq ▸ huB)
      have hBerase : B ∈ π.parts.erase M := Finset.mem_erase.mpr ⟨hBM, hB⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hall1 B hBerase)
      rwa [Finset.mem_singleton.mp huB]
  rw [← Finset.insert_erase hM, herase_eq]

/-- No 5-part partition of $P_6$ achieves `5` coalitions (in fact, every 5-part partition of $P_6$
determines at most `3` coalitions), so no $C(P_6)$-partition achieves $c(P_6)$. -/
theorem forall_card_eq_five_partitionCoalitionCount_lt_five
    (π : Finpartition (Finset.univ : Finset (Fin 6)))
    (hcard : π.parts.card = 5) :
    partitionCoalitionCount (SimpleGraph.pathGraph 6) π < 5 := by
  obtain ⟨M, hM, hparts⟩ := parts_eq_insert_of_card_eq_five hcard
  rw [partitionCoalitionCount_def, coalitionsInPartition_def, hparts]
  have hbound : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
      (((insert S ((Finset.univ \ S).image singleton)).powersetCard 2).filter fun P ↦
        ∃ A ∈ P, ∃ B ∈ P, (SimpleGraph.pathGraph 6).IsCoalition
          ((A : Finset (Fin 6)) : Set (Fin 6)) ((B : Finset (Fin 6)) : Set (Fin 6))).card < 5 := by
    decide
  exact hbound M hM

private lemma partitionCoalitionCount_le_five_of_card_eq_four
    (π : Finpartition (Finset.univ : Finset (Fin 6))) (hcard : π.parts.card = 4) :
    partitionCoalitionCount (SimpleGraph.pathGraph 6) π ≤ 5 := by
  have hle6 : partitionCoalitionCount (SimpleGraph.pathGraph 6) π ≤ 6 :=
    (partitionCoalitionCount_le_choose_two _ π).trans (by rw [hcard]; decide)
  by_contra hgt
  have heq6 : (coalitionsInPartition (SimpleGraph.pathGraph 6) π).card = 6 := by
    rw [← partitionCoalitionCount_def]; omega
  have hpow6 : (π.parts.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, hcard]; decide
  have hsub : coalitionsInPartition (SimpleGraph.pathGraph 6) π ⊆ π.parts.powersetCard 2 := by
    intro P hP
    rw [coalitionsInPartition_def] at hP
    exact (Finset.mem_filter.mp hP).1
  have hall_eq : coalitionsInPartition (SimpleGraph.pathGraph 6) π = π.parts.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hall_coal : ∀ A ∈ π.parts, ∀ B ∈ π.parts, A ≠ B →
      (SimpleGraph.pathGraph 6).IsCoalition (A : Set (Fin 6)) (B : Set (Fin 6)) := by
    intro A hA B hB hAB
    have hmem : ({A, B} : Finset (Finset (Fin 6))) ∈ π.parts.powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hAB⟩
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    rw [← hall_eq, mem_coalitionsInPartition_iff] at hmem
    obtain ⟨C, _, D, _, hCD, hpair⟩ := hmem
    have hC : C = A ∨ C = B := by
      simpa using (hpair ▸ Finset.mem_insert_self C {D} : C ∈ ({A, B} : Finset _))
    have hD : D = A ∨ D = B := by
      simpa using (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self D) :
        D ∈ ({A, B} : Finset _))
    have hCDne : C ≠ D := fun h ↦ hCD.ne (Finset.coe_inj.mpr h)
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hCDne
    · exact hCD
    · exact hCD.symm
    · exact absurd rfl hCDne
  let sing := π.parts.filter fun A ↦ A.card = 1
  have hsing_sub : sing ⊆ π.parts := Finset.filter_subset _ π.parts
  have hsing_ge2 : 2 ≤ sing.card := by
    by_contra hlt2
    have hbig : 3 ≤ (π.parts \ sing).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsing_sub
      omega
    have hsum_split :=
      (Finset.sum_sdiff (s₁ := sing) (s₂ := π.parts) (f := Finset.card) hsing_sub).symm
    have hsum6 : ∑ A ∈ π.parts, A.card = 6 := by simpa using π.sum_card_parts
    have hge2 : ∀ A ∈ π.parts \ sing, 2 ≤ A.card := by
      intro A hA
      have hA_mem := (Finset.mem_sdiff.mp hA).1
      have hA_ne1 : A.card ≠ 1 := fun h1 ↦
        (Finset.mem_sdiff.mp hA).2 (Finset.mem_filter.mpr ⟨hA_mem, h1⟩)
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA_mem)
      omega
    have hsum_big : 6 ≤ ∑ A ∈ π.parts \ sing, A.card := by
      calc 6 = 3 * 2 := rfl
        _ ≤ (π.parts \ sing).card * 2 := Nat.mul_le_mul_right 2 hbig
        _ = ∑ _ ∈ π.parts \ sing, 2 := by simp
        _ ≤ ∑ A ∈ π.parts \ sing, A.card := Finset.sum_le_sum hge2
    by_cases hs : sing = ∅
    · rw [hs, Finset.sdiff_empty] at hge2
      have : 8 ≤ ∑ A ∈ π.parts, A.card := by
        calc 8 = 4 * 2 := rfl
          _ = ∑ _ ∈ π.parts, 2 := by simp [hcard]
          _ ≤ ∑ A ∈ π.parts, A.card := Finset.sum_le_sum hge2
      omega
    · obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hA1 : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts (hsing_sub hA))
      have hpos : 1 ≤ ∑ B ∈ sing, B.card :=
        hA1.trans (Finset.single_le_sum (f := Finset.card) (fun _ _ ↦ Nat.zero_le _) hA)
      omega
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < sing.card)
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2
  have hu_mem : ({u} : Finset (Fin 6)) ∈ π.parts := (Finset.mem_filter.mp hS₁).1
  have hv_mem : ({v} : Finset (Fin 6)) ∈ π.parts := (Finset.mem_filter.mp hS₂).1
  have hcoal_uv := hall_coal {u} hu_mem {v} hv_mem hS₁₂
  have huv_cases := (isCoalition_singleton_pathGraph_six_iff u v).mp hcoal_uv
  have h1_mem : ({(1 : Fin 6)} : Finset (Fin 6)) ∈ π.parts := by
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h4_mem : ({(4 : Fin 6)} : Finset (Fin 6)) ∈ π.parts := by
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let A5 := π.part (5 : Fin 6)
  have hA5_mem : A5 ∈ π.parts := π.part_mem.mpr (Finset.mem_univ 5)
  have h5_in_A5 : (5 : Fin 6) ∈ A5 := π.mem_part (Finset.mem_univ 5)
  have hA5_ne1 : A5 ≠ {1} := fun h ↦ by
    have : (5 : Fin 6) ∈ ({(1 : Fin 6)} : Finset (Fin 6)) := h ▸ h5_in_A5; simp at this
  have hA5_ne4 : A5 ≠ {4} := fun h ↦ by
    have : (5 : Fin 6) ∈ ({(4 : Fin 6)} : Finset (Fin 6)) := h ▸ h5_in_A5; simp at this
  have h14_ne : ({(1 : Fin 6)} : Finset (Fin 6)) ≠ {4} := by decide
  let rem := ((π.parts.erase {1}).erase {4}).erase A5
  have hrem_card : rem.card = 1 := by
    have c1 := Finset.card_erase_add_one h1_mem
    have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h14_ne.symm, h4_mem⟩)
    have c3 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hA5_ne4, Finset.mem_erase.mpr ⟨hA5_ne1, hA5_mem⟩⟩)
    dsimp only [rem]; omega
  obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hB_in_rem : B ∈ rem := hB_eq ▸ Finset.mem_singleton_self B
  have hB_ne_A5 : B ≠ A5 := (Finset.mem_erase.mp hB_in_rem).1
  have hB_in2 := (Finset.mem_erase.mp hB_in_rem).2
  have hB_ne4 : B ≠ {4} := (Finset.mem_erase.mp hB_in2).1
  have hB_in1 := (Finset.mem_erase.mp hB_in2).2
  have hB_ne1 : B ≠ {1} := (Finset.mem_erase.mp hB_in1).1
  have hB_mem : B ∈ π.parts := (Finset.mem_erase.mp hB_in1).2
  have hcoal_1B := hall_coal {1} h1_mem B hB_mem hB_ne1.symm
  have hdom_1B := hcoal_1B.isDominatingSet_union
  have h5_not_B : (5 : Fin 6) ∉ B :=
    Finset.disjoint_right.mp (π.disjoint hB_mem hA5_mem hB_ne_A5) h5_in_A5
  have h4_not_B : (4 : Fin 6) ∉ B :=
    Finset.disjoint_right.mp (π.disjoint hB_mem h4_mem hB_ne4) (Finset.mem_singleton_self 4)
  have h5_not_union : (5 : Fin 6) ∉ (({(1 : Fin 6)} : Finset (Fin 6)) : Set (Fin 6)) ∪ B := by
    simp [h5_not_B]
  obtain ⟨w, hw_union, hadj5w⟩ :=
    ((SimpleGraph.pathGraph 6).isDominatingSet_iff _).mp hdom_1B 5 h5_not_union
  have hadj_imp : ∀ x : Fin 6, (SimpleGraph.pathGraph 6).Adj 5 x → x = 4 := by decide
  have hw4 : w = 4 := hadj_imp w hadj5w
  rcases hw_union with hw1 | hwB
  · subst hw4; simp at hw1
  · exact h4_not_B (hw4 ▸ hwB)

/-- The coalition count of the 6-vertex path $P_6$ equals `5`. -/
theorem coalitionCount_pathGraph_six : coalitionCount (SimpleGraph.pathGraph 6) = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ, hcount⟩ :=
      exists_isCoalitionPartition_partitionCoalitionCount_eq (SimpleGraph.pathGraph 6)
    rw [← hcount]
    have hle5 : π.parts.card ≤ 5 :=
      coalitionNumber_pathGraph_six ▸
        (SimpleGraph.pathGraph 6).card_le_coalitionNumber_of_isCoalitionPartition hπ
    by_cases hc5 : π.parts.card = 5
    · exact Nat.le_of_lt (forall_card_eq_five_partitionCoalitionCount_lt_five π hc5)
    · by_cases hc4 : π.parts.card = 4
      · exact partitionCoalitionCount_le_five_of_card_eq_four π hc4
      · have hle3 : π.parts.card ≤ 3 := by omega
        exact (partitionCoalitionCount_le_choose_two _ π).trans
          ((Nat.choose_le_choose 2 hle3).trans (by decide))
  · exact partitionCoalitionCount_pathSixOptimalPi3 ▸
      partitionCoalitionCount_le_coalitionCount isCoalitionPartition_pathSixOptimalPi3

end Benchmarks

end Papers.arxiv_2511_21112
