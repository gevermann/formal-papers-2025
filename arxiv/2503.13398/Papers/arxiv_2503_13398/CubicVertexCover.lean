module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.Basic
public import Papers.arxiv_2503_13398.KIPGraph
public import PaperLib.Computability.Complexity.SetCover
public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Cubic Vertex Cover to $(3,2)$-Set-Cover Reduction

Formalizes the polynomial-time dual incidence reduction from Vertex Cover on $3$-regular (cubic)
finite simple graphs (`cubicVertexCoverLanguage`) to $(3,2)$-Set-Cover (`threeTwoSetCoverLanguage`)
cited at the beginning of Section 3 of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna
(`arXiv:2503.13398v1`, line 432, Garey–Johnson–Stockmeyer 1976), together with explicit yes- and
no-witnesses on $K_4$.

## Main declarations

- `Papers.arxiv_2503_13398.IsCubicFinGraph`,
  `Papers.arxiv_2503_13398.cubicVertexCoverLanguage`
- `Papers.arxiv_2503_13398.graphEdgeList`,
  `Papers.arxiv_2503_13398.graphToDualSetCover`,
  `Papers.arxiv_2503_13398.cubicVertexCoverToThreeTwoSetCover`
- `Papers.arxiv_2503_13398.isThreeTwoSetCover_cubicVertexCoverToThreeTwoSetCover`,
  `Papers.arxiv_2503_13398.cubicVertexCoverToThreeTwoSetCover_mem_iff`
- `Papers.arxiv_2503_13398.k4FinGraph`,
  `Papers.arxiv_2503_13398.k4_mem_cubicVertexCoverLanguage`,
  `Papers.arxiv_2503_13398.k4_not_mem_cubicVertexCoverLanguage`

## Source correspondence

- `main.tex` (Section 3, line 432).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-- A finite simple graph `G` is cubic (`3`-regular) if every vertex has degree `3`. -/
def IsCubicFinGraph (G : SimpleGraph.FinGraph) : Prop :=
  have : DecidableRel G.2.Adj := Classical.decRel G.2.Adj
  G.2.IsRegularOfDegree 3

/-- Decision language `CubicVertexCover`: pairs `(G, τ)` where `G` is a `3`-regular finite simple
graph admitting a vertex cover of cardinality at most `τ`. -/
def cubicVertexCoverLanguage : Set IndependentSetInstance :=
  {I | IsCubicFinGraph I.1 ∧
    ∃ s : Finset (Fin I.1.1), I.1.2.IsVertexCover (s : Set (Fin I.1.1)) ∧ s.card ≤ I.2}

/-- Canonical ascending list of undirected edges `(u, v)` (`u < v`) of a finite simple graph. -/
noncomputable def graphEdgeList (G : SimpleGraph.FinGraph) : List (Fin G.1 × Fin G.1) :=
  have : DecidableRel G.2.Adj := Classical.decRel G.2.Adj
  (List.finRange G.1).flatMap fun u ↦
    (List.finRange G.1).filterMap fun v ↦
      if u < v ∧ G.2.Adj u v then some (u, v) else none

lemma graphEdgeList_nodup (G : SimpleGraph.FinGraph) : (graphEdgeList G).Nodup := by
  classical
  rw [graphEdgeList, List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange G.1).filterMap ?_
    intro v₁ v₂ p hp₁ hp₂
    split_ifs at hp₁ hp₂ with h₁ h₂
    · simp only [Option.mem_def, Option.some.injEq] at hp₁ hp₂
      exact (Prod.mk.inj (hp₁.trans hp₂.symm)).2
    · simp at hp₂
    · simp at hp₁
    · simp at hp₁
  · refine (List.nodup_finRange G.1).imp fun hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
    obtain ⟨v₁, hv₁⟩ := hp₁
    obtain ⟨v₂, hv₂⟩ := hp₂
    split_ifs at hv₁ hv₂ with h₁ h₂
    · simp only [Option.some.injEq] at hv₁ hv₂
      exact hne (Prod.mk.inj (hv₁.trans hv₂.symm)).1

lemma mem_graphEdgeList_iff {G : SimpleGraph.FinGraph} {p : Fin G.1 × Fin G.1} :
    p ∈ graphEdgeList G ↔ p.1 < p.2 ∧ G.2.Adj p.1 p.2 := by
  classical
  simp only [graphEdgeList, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, hv⟩
    split_ifs at hv with h
    cases hv
    exact h
  · rintro ⟨hlt, hadj⟩
    exact ⟨p.1, p.2, by simp [hlt, hadj]⟩

/-- Vertex-incidence edge set `S_v` in `Fin (graphEdgeList G).length`. -/
noncomputable def dualVertexEdgeSet (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    Finset (Fin (graphEdgeList G).length) :=
  Finset.univ.filter fun idx : Fin (graphEdgeList G).length ↦
    let e := (graphEdgeList G)[idx.1]'idx.2
    e.1 = v ∨ e.2 = v

lemma mem_dualVertexEdgeSet_iff {G : SimpleGraph.FinGraph} (v : Fin G.1)
    (idx : Fin (graphEdgeList G).length) :
    idx ∈ dualVertexEdgeSet G v ↔
      ((graphEdgeList G)[idx.1]'idx.2).1 = v ∨ ((graphEdgeList G)[idx.1]'idx.2).2 = v :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma dualVertexEdgeSet_card_eq_three {G : SimpleGraph.FinGraph} (hG : IsCubicFinGraph G)
    (v : Fin G.1) :
    (dualVertexEdgeSet G v).card = 3 := by
  classical
  have hdeg : G.2.degree v = 3 := by
    convert hG v
  rw [← hdeg]
  dsimp only [SimpleGraph.degree]
  let otherEnd : Fin (graphEdgeList G).length → Fin G.1 := fun idx ↦
    let e := (graphEdgeList G)[idx.1]'idx.2
    if e.1 = v then e.2 else e.1
  refine Finset.card_bij (fun idx _ ↦ otherEnd idx) ?_ ?_ ?_
  · intro idx hidx
    rw [mem_dualVertexEdgeSet_iff] at hidx
    have hmem : (graphEdgeList G)[idx.1]'idx.2 ∈ graphEdgeList G := List.getElem_mem idx.2
    obtain ⟨_, hadj⟩ := mem_graphEdgeList_iff.mp hmem
    simp only [SimpleGraph.mem_neighborFinset, otherEnd]
    rcases hidx with h1 | h2
    · simp only [h1, ↓reduceIte]; rw [← h1]; exact hadj
    · have hne : ((graphEdgeList G)[idx.1]'idx.2).1 ≠ v := fun h1 ↦ hadj.ne (h1.trans h2.symm)
      simp only [hne, ↓reduceIte]; rw [← h2]; exact hadj.symm
  · intro idx₁ hidx₁ idx₂ hidx₂ heq
    rw [mem_dualVertexEdgeSet_iff] at hidx₁ hidx₂
    have hmem₁ : (graphEdgeList G)[idx₁.1]'idx₁.2 ∈ graphEdgeList G := List.getElem_mem idx₁.2
    have hmem₂ : (graphEdgeList G)[idx₂.1]'idx₂.2 ∈ graphEdgeList G := List.getElem_mem idx₂.2
    obtain ⟨hlt₁, _⟩ := mem_graphEdgeList_iff.mp hmem₁
    obtain ⟨hlt₂, _⟩ := mem_graphEdgeList_iff.mp hmem₂
    have he_eq : (graphEdgeList G)[idx₁.1]'idx₁.2 = (graphEdgeList G)[idx₂.1]'idx₂.2 := by
      dsimp only [otherEnd] at heq
      rcases hidx₁ with h1₁ | h1₂ <;> rcases hidx₂ with h2₁ | h2₂
      · simp only [h1₁, h2₁, ↓reduceIte] at heq
        ext <;> simp [h1₁, h2₁, heq]
      · have h2₁' : ((graphEdgeList G)[idx₂.1]'idx₂.2).1 ≠ v := by omega
        simp only [h1₁, h2₁', ↓reduceIte] at heq
        omega
      · have h1₁' : ((graphEdgeList G)[idx₁.1]'idx₁.2).1 ≠ v := by omega
        simp only [h1₁', h2₁, ↓reduceIte] at heq
        omega
      · have h1₁' : ((graphEdgeList G)[idx₁.1]'idx₁.2).1 ≠ v := by omega
        have h2₁' : ((graphEdgeList G)[idx₂.1]'idx₂.2).1 ≠ v := by omega
        simp only [h1₁', h2₁', ↓reduceIte] at heq
        ext <;> simp [h1₂, h2₂, heq]
    exact (List.nodup_iff_injective_getElem.mp (graphEdgeList_nodup G)) he_eq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hne : v ≠ w := hw.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (v, w) ∈ graphEdgeList G := mem_graphEdgeList_iff.mpr ⟨hlt, hw⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, ?_, ?_⟩
      · rw [mem_dualVertexEdgeSet_iff]; simp [hget]
      · simp [otherEnd, hget]
    · have hmem : (w, v) ∈ graphEdgeList G := mem_graphEdgeList_iff.mpr ⟨hgt, hw.symm⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, ?_, ?_⟩
      · rw [mem_dualVertexEdgeSet_iff]; simp [hget]
      · simp [otherEnd, hget, Fin.ne_of_lt hgt]

lemma dualVertexEdgeSet_elem_freq_eq_two (G : SimpleGraph.FinGraph)
    (idx : Fin (graphEdgeList G).length) :
    (Finset.univ.filter fun v : Fin G.1 ↦ idx ∈ dualVertexEdgeSet G v).card = 2 := by
  let e := (graphEdgeList G)[idx.1]'idx.2
  have hmem : e ∈ graphEdgeList G := List.getElem_mem idx.2
  obtain ⟨hlt, _⟩ := mem_graphEdgeList_iff.mp hmem
  have hset : (Finset.univ.filter fun v : Fin G.1 ↦ idx ∈ dualVertexEdgeSet G v) =
      ({e.1, e.2} : Finset (Fin G.1)) := by
    ext v
    rw [Finset.mem_filter, mem_dualVertexEdgeSet_iff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, e]
    tauto
  rw [hset, Finset.card_pair (Fin.ne_of_lt hlt)]

/-- Dual incidence `SetCoverInstance` of a finite simple graph `G`: elements are edges in
`graphEdgeList G` and sets are vertex incidence stars `S_v = {e | v ∈ e}`. -/
noncomputable def graphToDualSetCover (G : SimpleGraph.FinGraph) : SetCoverInstance where
  numElems := (graphEdgeList G).length
  numSets := G.1
  sets := dualVertexEdgeSet G

lemma graphToDualSetCover_isCover_iff {G : SimpleGraph.FinGraph} (s : Finset (Fin G.1)) :
    (graphToDualSetCover G).IsCover s ↔ G.2.IsVertexCover (s : Set (Fin G.1)) := by
  dsimp only [graphToDualSetCover]
  rw [SetCoverInstance.isCover_iff]
  constructor
  · intro hcov u w hadj
    have hne : u ≠ w := hadj.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (u, w) ∈ graphEdgeList G := mem_graphEdgeList_iff.mpr ⟨hlt, hadj⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨v, hvs, hvinc⟩ := hcov ⟨k, hk⟩
      rw [mem_dualVertexEdgeSet_iff] at hvinc
      simp only [hget] at hvinc
      rcases hvinc with rfl | rfl
      · left; exact hvs
      · right; exact hvs
    · have hmem : (w, u) ∈ graphEdgeList G := mem_graphEdgeList_iff.mpr ⟨hgt, hadj.symm⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨v, hvs, hvinc⟩ := hcov ⟨k, hk⟩
      rw [mem_dualVertexEdgeSet_iff] at hvinc
      simp only [hget] at hvinc
      rcases hvinc with rfl | rfl
      · right; exact hvs
      · left; exact hvs
  · intro hvc idx
    have hmem : (graphEdgeList G)[idx.1]'idx.2 ∈ graphEdgeList G := List.getElem_mem idx.2
    obtain ⟨_, hadj⟩ := mem_graphEdgeList_iff.mp hmem
    rcases hvc hadj with hu | hw
    · refine ⟨((graphEdgeList G)[idx.1]'idx.2).1, hu, ?_⟩
      rw [mem_dualVertexEdgeSet_iff]; left; rfl
    · refine ⟨((graphEdgeList G)[idx.1]'idx.2).2, hw, ?_⟩
      rw [mem_dualVertexEdgeSet_iff]; right; rfl

/-- The complete graph $K_4$ on `4` vertices as a canonical cubic finite simple graph. -/
def k4FinGraph : SimpleGraph.FinGraph :=
  ⟨4, ⊤⟩

lemma isCubicFinGraph_k4FinGraph : IsCubicFinGraph k4FinGraph := by
  dsimp only [IsCubicFinGraph, k4FinGraph]
  intro v
  have hcard : (Finset.univ.erase v).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [SimpleGraph.degree, ← hcard]
  refine Finset.card_bij (fun w _ ↦ w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hw
    simp [hw.symm]
  · intro _ _ _ _ h; exact h
  · intro w hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    refine ⟨w, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.symm

lemma k4_mem_cubicVertexCoverLanguage :
    (⟨k4FinGraph, 3⟩ : IndependentSetInstance) ∈ cubicVertexCoverLanguage := by
  refine ⟨isCubicFinGraph_k4FinGraph, ({0, 1, 2} : Finset (Fin 4)), ?_, by decide⟩
  intro u w hadj
  have hmem : ∀ x : Fin 4, x ∈ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∨ x = 3 := by
    intro x; fin_cases x <;> decide
  rcases hmem u with hu | rfl
  · left; exact hu
  · rcases hmem w with hw | rfl
    · right; exact hw
    · simp [k4FinGraph] at hadj

lemma k4_not_mem_cubicVertexCoverLanguage :
    (⟨k4FinGraph, 2⟩ : IndependentSetInstance) ∉ cubicVertexCoverLanguage := by
  rintro ⟨_, s, hvc, hcard⟩
  have hcompl : 2 ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    dsimp only [k4FinGraph] at hcard ⊢
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ s).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
  rcases hvc (show k4FinGraph.2.Adj u v from huv) with h1 | h2
  · exact hu h1
  · exact hv h2

/-- Polynomial-time reduction from `cubicVertexCoverLanguage` to `threeTwoSetCoverLanguage`,
normalizing degenerate budgets (`τ = 0` or `τ > |V(G)|`) onto `k4FinGraph` so `1 ≤ τ ≤ m`. -/
noncomputable def cubicVertexCoverToThreeTwoSetCover (I : IndependentSetInstance) :
    SetCoverDecisionInstance :=
  if 1 ≤ I.2 ∧ I.2 ≤ I.1.1 then
    ⟨graphToDualSetCover I.1, I.2⟩
  else if I.1.1 ≤ I.2 then
    ⟨graphToDualSetCover k4FinGraph, 3⟩
  else
    ⟨graphToDualSetCover k4FinGraph, 2⟩

/-- Every cubic finite simple graph `I.1` maps under `cubicVertexCoverToThreeTwoSetCover` to a
valid $(3,2)$-Set-Cover instance. -/
theorem isThreeTwoSetCover_cubicVertexCoverToThreeTwoSetCover {I : IndependentSetInstance}
    (hG : IsCubicFinGraph I.1) :
    IsThreeTwoSetCover (cubicVertexCoverToThreeTwoSetCover I) := by
  dsimp only [cubicVertexCoverToThreeTwoSetCover]
  split_ifs with h1 h2
  · rw [isThreeTwoSetCover_iff]; dsimp only [graphToDualSetCover]
    exact ⟨h1.1, h1.2, dualVertexEdgeSet_card_eq_three hG,
      dualVertexEdgeSet_elem_freq_eq_two I.1⟩
  · rw [isThreeTwoSetCover_iff]; dsimp only [graphToDualSetCover]
    exact ⟨by omega, by decide, dualVertexEdgeSet_card_eq_three isCubicFinGraph_k4FinGraph,
      dualVertexEdgeSet_elem_freq_eq_two k4FinGraph⟩
  · rw [isThreeTwoSetCover_iff]; dsimp only [graphToDualSetCover]
    exact ⟨by omega, by decide, dualVertexEdgeSet_card_eq_three isCubicFinGraph_k4FinGraph,
      dualVertexEdgeSet_elem_freq_eq_two k4FinGraph⟩

/-- On cubic finite simple graphs, `cubicVertexCoverToThreeTwoSetCover` preserves membership
between `cubicVertexCoverLanguage` and `setCoverLanguage`. -/
theorem cubicVertexCoverToThreeTwoSetCover_mem_iff {I : IndependentSetInstance}
    (hG : IsCubicFinGraph I.1) :
    cubicVertexCoverToThreeTwoSetCover I ∈ setCoverLanguage ↔ I ∈ cubicVertexCoverLanguage := by
  dsimp only [cubicVertexCoverToThreeTwoSetCover]
  split_ifs with h1 h2
  · rw [mem_setCoverLanguage_iff]
    simp only [cubicVertexCoverLanguage, Set.mem_ofPred_eq, hG, true_and]
    constructor
    · rintro ⟨s, hcov, hcard⟩
      exact ⟨s, (graphToDualSetCover_isCover_iff s).mp hcov, hcard⟩
    · rintro ⟨s, hvc, hcard⟩
      exact ⟨s, (graphToDualSetCover_isCover_iff s).mpr hvc, hcard⟩
  · constructor
    · intro _
      refine ⟨hG, Finset.univ, ?_, ?_⟩
      · simp
      · simpa using h2
    · intro _
      obtain ⟨_, s, hvc, hcard⟩ := k4_mem_cubicVertexCoverLanguage
      exact mem_setCoverLanguage_iff.mpr ⟨s, (graphToDualSetCover_isCover_iff s).mpr hvc, hcard⟩
  · constructor
    · intro hmem
      obtain ⟨s, hcov, hcard⟩ := mem_setCoverLanguage_iff.mp hmem
      exfalso
      exact k4_not_mem_cubicVertexCoverLanguage
        ⟨isCubicFinGraph_k4FinGraph, s, (graphToDualSetCover_isCover_iff s).mp hcov, hcard⟩
    · intro hmem
      obtain ⟨_, s, hvc, hcard⟩ := hmem
      have hpos : 0 < I.1.1 := by omega
      have hzero : I.2 = 0 := by omega
      classical
      have hdeg : I.1.2.degree ⟨0, hpos⟩ = 3 := by
        convert hG ⟨0, hpos⟩
      obtain ⟨w, hw⟩ := (I.1.2.degree_pos_iff_exists_adj ⟨0, hpos⟩).mp (by omega)
      have hsempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
      rcases hvc hw with h0 | hw'
      · simp [hsempty] at h0
      · simp [hsempty] at hw'

end Papers.arxiv_2503_13398
