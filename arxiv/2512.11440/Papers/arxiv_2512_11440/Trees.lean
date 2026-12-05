module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Restrained Coalition Partitions of Trees (`arXiv:2512.11440v1`, Section 3)

Lean 4 formalization of Section 3 ("Restrained coalition partitions of trees") of
Andrey A. Dobrynin, Aleksey N. Glebov, and H. Golmohammadi,
*On restrained coalitions in graphs: bounds and exact values* (`arXiv:2512.11440v1`), covering
the $\delta(G) = 1$ upper bound, pendant-part uniqueness and star characterization of tree coalition
graphs, and the exact evaluation and coalition graphs of paths $P_n$. (Trees realizing
$S_{\Delta + 2}$ and arbitrary $C(T) - RC(T)$ gaps are formalized in companion modules
`Papers.arxiv_2512_11440.TreeRealizations` and `Papers.arxiv_2512_11440.TreeGaps`.)

## Main declarations

- **Upper bound for graphs with a pendant vertex**:
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_maxDegree_add_two_of_minDegree_eq_one`,
  `restrainedCoalitionNumber_le_maxDegree_add_two_of_connected_of_minDegree_eq_one`
  (in `Papers.arxiv_2512_11440`),
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_maxDegree_add_two_of_isTree`.
- **Tree pendant-part uniqueness and star coalition graph**:
  `Papers.arxiv_2512_11440.isRDCoalition_of_mem_degree_eq_one`,
  `Papers.arxiv_2512_11440.not_isDominatingSet_of_forall_isRDCoalition`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_card_eq_two`,
  `Papers.arxiv_2512_11440.exists_part_forall_degree_eq_one_mem_of_isTree`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree_of_three_le`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq`,
  `Papers.arxiv_2512_11440.isTree_of_parent_lt`.
- **Exact restrained coalition numbers and coalition graphs of paths**:
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_le_three`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_le_five`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_two_of_pathGraph_le_five`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_six_le`,
  `Papers.arxiv_2512_11440.exists_isRDPartition_pathGraph_rcg_iso_starGraph_three`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_three_of_pathGraph_six_le`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_pathGraph_iso_starGraph_two_or_three`.

## Source correspondence

Corresponds to Section 3 (lines 334–351; `\label{Tree1}` and `\label{PropCRC-2}` are formalized in
`Papers.arxiv_2512_11440.TreeRealizations` and `Papers.arxiv_2512_11440.TreeGaps`) of
`Restrained_coalition.tex` (`arXiv:2512.11440v1`):
- `\label{CNdeg1}`:
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_le_maxDegree_add_two_of_minDegree_eq_one`,
  `restrainedCoalitionNumber_le_maxDegree_add_two_of_connected_of_minDegree_eq_one`
  (in `Papers.arxiv_2512_11440`).
- Lines 349–351:
  `Papers.arxiv_2512_11440.exists_part_forall_degree_eq_one_mem_of_isTree`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree_of_three_le`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree`.
- `\label{CNpath}`:
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_le_five`,
  `Papers.arxiv_2512_11440.restrainedCoalitionNumber_pathGraph_of_six_le`,
  `Papers.arxiv_2512_11440.restrainedCoalitionGraph_pathGraph_iso_starGraph_two_or_three`.

## Formalization notes

None in the results formalized in this file. See the `## Formalization Notes` section of
`Papers/arxiv_2512_11440/README.md` and `Papers.arxiv_2512_11440.TreeRealizations` for
Proposition `\label{Tree1}`.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

/-! ### 1. RD-Partition Structural Helpers and Upper Bound for Pendant-Vertex Graphs -/

section MinDegreeOne

variable {V : Type*}

private lemma two_le_card_parts_of_isRDPartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsRDPartition π) : 2 ≤ π.parts.card := by
  have hne : (Finset.univ : Finset V) ≠ ∅ := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty hne)
  by_contra hlt
  obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (by omega : π.parts.card = 1)
  have hAuniv : A = Finset.univ := by simpa [hA] using π.sup_parts
  have hcard1 : A.card = 1 := hπ.2 A (by simp [hA]) (by simp [hAuniv])
  rw [hAuniv, Finset.card_univ] at hcard1; omega

private lemma not_isRestrainedDominatingSet_singleton_of_degree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 1) (x : V) :
    ¬ G.IsRestrainedDominatingSet ({x} : Set V) := by
  classical
  intro hrd
  have hvx : v ∈ ({x} : Set V) := G.mem_of_degree_eq_one_of_isRestrainedDominatingSet hv hrd
  have hxv : x = v := hvx.symm
  subst hxv
  have hle_card : 2 ≤ Fintype.card V := by
    have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := fun w hw ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      G.card_neighborFinset_eq_degree, hv] at hcard
    omega
  by_cases hV2 : Fintype.card V = 2
  · have herase1 : (Finset.univ.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase1
    have hwx : w ≠ x := (Finset.mem_erase.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
    obtain ⟨u, hu, hadj⟩ := hrd.2 w (by simpa using hwx)
    have hu_erase : u ∈ Finset.univ.erase x :=
      Finset.mem_erase.mpr ⟨by simpa using hu, Finset.mem_univ u⟩
    rw [hw, Finset.mem_singleton] at hu_erase
    exact G.loopless.irrefl w (hu_erase ▸ hadj)
  · have hsub : Finset.univ.erase x ⊆ G.neighborFinset x := by
      intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨y, hy, hadj⟩ := hrd.1 w (by simpa using hw.1)
      rw [G.mem_neighborFinset]
      exact (by simpa using hy : y = x) ▸ hadj.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      G.card_neighborFinset_eq_degree, hv] at hcard
    omega

/-- In an RD-partition `π` of a finite graph, every part `Q ≠ P_v` forms an RD-coalition with the
part `P_v` containing a pendant vertex `v`. -/
theorem isRDCoalition_of_mem_degree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π)
    {P_v Q : Finset V} (hPv : P_v ∈ π.parts) (hvPv : v ∈ P_v)
    (hQ : Q ∈ π.parts) (hQP : Q ≠ P_v) :
    G.IsRDCoalition (P_v : Set V) (Q : Set V) := by
  have hnQ : ¬ G.IsRestrainedDominatingSet (Q : Set V) := by
    intro hrd
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hπ.2 Q hQ hrd)
    exact not_isRestrainedDominatingSet_singleton_of_degree_eq_one hv x (by simpa [hx] using hrd)
  obtain ⟨R, hR, hcoal⟩ := hπ.1 Q hQ hnQ
  have hvQR : v ∈ (Q : Set V) ∪ (R : Set V) :=
    G.mem_of_degree_eq_one_of_isRestrainedDominatingSet hv hcoal.isRestrainedDominatingSet_union
  have hvQ : v ∉ Q := fun hmem ↦ hQP (π.eq_of_mem_parts hQ hPv hmem hvPv)
  have hvR : v ∈ R := by
    rcases hvQR with h | h
    · exact absurd h hvQ
    · exact h
  have hRPv : R = P_v := π.eq_of_mem_parts hR hPv hvR hvPv
  exact (hRPv ▸ hcoal).symm

/-- If a part `P_w` of a partition `π` with at least `3` parts forms an RD-coalition with every
other part of `π`, then `P_w` is not a dominating set of `G`. -/
theorem not_isDominatingSet_of_forall_isRDCoalition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)} {P_w : Finset V}
    (hPw : P_w ∈ π.parts) (h3 : 3 ≤ π.parts.card)
    (hcoal : ∀ Q ∈ π.parts.erase P_w, G.IsRDCoalition (P_w : Set V) (Q : Set V)) :
    ¬ G.IsDominatingSet (P_w : Set V) := by
  intro hdom
  have hne : (π.parts.erase P_w).Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_erase_add_one hPw; omega
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hres : ∃ z, z ∉ P_w ∧ ∀ u, G.Adj z u → u ∈ P_w := by
    by_contra hnone; push Not at hnone
    exact (hcoal Q₀ hQ₀).not_isRestrainedDominatingSet_left ⟨hdom, fun z hz ↦ by
      obtain ⟨u, hadj, hu⟩ := hnone z hz; exact ⟨u, hu, hadj⟩⟩
  obtain ⟨z, hzPw, hzN⟩ := hres
  have hzQ : ∀ Q ∈ π.parts.erase P_w, z ∈ Q := fun Q hQ ↦ by
    by_contra hzQ'
    obtain ⟨u, hu, hadj⟩ := (hcoal Q hQ).isRestrainedDominatingSet_union.2 z (by simp [hzPw, hzQ'])
    exact hu (Or.inl (hzN u hadj))
  have hle1 : (π.parts.erase P_w).card ≤ 1 := Finset.card_le_one.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦
    π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁) (Finset.erase_subset _ _ hQ₂)
      (hzQ Q₁ hQ₁) (hzQ Q₂ hQ₂)
  have := Finset.card_erase_add_one hPw
  omega

private lemma card_parts_le_maxDegree_add_two_of_degree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 1)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π) :
    π.parts.card ≤ G.maxDegree + 2 := by
  by_cases hV : Fintype.card V ≤ 2
  · exact π.card_parts_le_card.trans (by rw [Finset.card_univ]; omega)
  · obtain ⟨P_v, hPv, hvPv⟩ := π.exists_mem (Finset.mem_univ v)
    have hcoal_all : ∀ Q ∈ π.parts.erase P_v, G.IsRDCoalition (P_v : Set V) (Q : Set V) := by
      intro Q hQ
      rw [Finset.mem_erase] at hQ
      exact isRDCoalition_of_mem_degree_eq_one hv hπ hPv hvPv hQ.2 hQ.1
    by_cases hdom : G.IsDominatingSet (P_v : Set V)
    · have hnrd : ¬ G.IsRestrainedDominatingSet (P_v : Set V) := by
        intro hrd
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hπ.2 P_v hPv hrd)
        exact not_isRestrainedDominatingSet_singleton_of_degree_eq_one hv x
          (by simpa [hx] using hrd)
      have hres : ∃ z, z ∉ P_v ∧ ∀ u, G.Adj z u → u ∈ P_v := by
        by_contra hnone; push Not at hnone
        exact hnrd ⟨hdom, fun z hz ↦ by
          obtain ⟨u, hadj, hu⟩ := hnone z hz; exact ⟨u, hu, hadj⟩⟩
      obtain ⟨z, hzPv, hzN⟩ := hres
      have hzQ : ∀ Q ∈ π.parts.erase P_v, z ∈ Q := by
        intro Q hQ
        by_contra hzQ'
        have hPQ := hcoal_all Q hQ
        obtain ⟨u, hu, hadj⟩ := hPQ.isRestrainedDominatingSet_union.2 z (by simp [hzPv, hzQ'])
        exact hu (Or.inl (hzN u hadj))
      have hsub_le : (π.parts.erase P_v).card ≤ 1 := Finset.card_le_one.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦
        π.eq_of_mem_parts (Finset.erase_subset _ _ hQ₁) (Finset.erase_subset _ _ hQ₂)
          (hzQ Q₁ hQ₁) (hzQ Q₂ hQ₂)
      have hc := Finset.card_erase_add_one hPv
      omega
    · rw [isDominatingSet_iff] at hdom; push Not at hdom
      obtain ⟨z, hzPv, hzN⟩ := hdom
      obtain ⟨P_z, hPz, hzPz⟩ := π.exists_mem (Finset.mem_univ z)
      have hPz_ne : P_z ≠ P_v := fun heq ↦ hzPv (heq ▸ hzPz)
      let rest := (π.parts.erase P_v).erase P_z
      have hinj : ∀ Q ∈ rest, ∃ w ∈ G.neighborFinset z, w ∈ Q := by
        intro Q hQ
        have hQ_erase : Q ∈ π.parts.erase P_v := Finset.erase_subset _ _ hQ
        have hQ_parts : Q ∈ π.parts := Finset.erase_subset _ _ hQ_erase
        have hQPz : Q ≠ P_z := (Finset.mem_erase.mp hQ).1
        have hPQ := hcoal_all Q hQ_erase
        have hzQ : z ∉ Q := fun hmem ↦ hQPz (π.eq_of_mem_parts hQ_parts hPz hmem hzPz)
        obtain ⟨w, hw, hadj⟩ := hPQ.isRestrainedDominatingSet_union.1 z (by simp [hzPv, hzQ])
        rcases hw with hwPv | hwQ
        · exact absurd hadj (hzN w hwPv)
        · exact ⟨w, (G.mem_neighborFinset z w).mpr hadj, hwQ⟩
      choose f hfN hfQ using hinj
      let g : Finset V → V := fun Q ↦ if hQ : Q ∈ rest then f Q hQ else z
      have hg_apply : ∀ {Q : Finset V} (hQ : Q ∈ rest), g Q = f Q hQ := fun hQ ↦ by
        dsimp only [g]; split_ifs; rfl
      have hcard_rest : rest.card ≤ (G.neighborFinset z).card := by
        refine Finset.card_le_card_of_injOn g
          (fun Q hQ ↦ by rw [hg_apply (Finset.mem_coe.mp hQ)]; exact hfN Q hQ)
          (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ ?_)
        rw [hg_apply (Finset.mem_coe.mp hQ₁), hg_apply (Finset.mem_coe.mp hQ₂)] at heq
        exact π.eq_of_mem_parts (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ₁))
          (Finset.erase_subset _ _ (Finset.erase_subset _ _ hQ₂)) (hfQ Q₁ hQ₁) (heq ▸ hfQ Q₂ hQ₂)
      rw [G.card_neighborFinset_eq_degree] at hcard_rest
      have hdegz := G.degree_le_maxDegree z
      have hPz_erase : P_z ∈ π.parts.erase P_v := Finset.mem_erase.mpr ⟨hPz_ne, hPz⟩
      have hc1 := Finset.card_erase_add_one hPv; have hc2 := Finset.card_erase_add_one hPz_erase
      dsimp only [rest] at hcard_rest; omega

/-- **Upper bound for graphs with minimum degree one**: every finite nonempty simple graph `G`
with $\delta(G) = 1$ satisfies $RC(G) \le \Delta(G) + 2$. -/
theorem restrainedCoalitionNumber_le_maxDegree_add_two_of_minDegree_eq_one
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : G.minDegree = 1) :
    G.restrainedCoalitionNumber ≤ G.maxDegree + 2 := by
  classical
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hδ] at hv
  obtain ⟨π, _, hcard⟩ := G.exists_isRDPartition_card_eq_restrainedCoalitionNumber
  exact hcard ▸ card_parts_le_maxDegree_add_two_of_degree_eq_one hv.symm ‹_›

/-- **Connected version of the minimum-degree-one bound**: every finite connected simple graph `G`
with $\delta(G) = 1$ satisfies $RC(G) \le \Delta(G) + 2$. -/
theorem restrainedCoalitionNumber_le_maxDegree_add_two_of_connected_of_minDegree_eq_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hδ : G.minDegree = 1) :
    G.restrainedCoalitionNumber ≤ G.maxDegree + 2 :=
  let _ : Nonempty V := hconn.nonempty
  restrainedCoalitionNumber_le_maxDegree_add_two_of_minDegree_eq_one G hδ

/-- Every finite tree `T` satisfies $RC(T) \le \Delta(T) + 2$. -/
theorem restrainedCoalitionNumber_le_maxDegree_add_two_of_isTree
    [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.restrainedCoalitionNumber ≤ T.maxDegree + 2 := by
  by_cases hnt : Nontrivial V
  · exact restrainedCoalitionNumber_le_maxDegree_add_two_of_connected_of_minDegree_eq_one
      hT.connected hT.minDegree_eq_one_of_nontrivial
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnt
    exact T.restrainedCoalitionNumber_le_card.trans (by omega)

end MinDegreeOne

/-! ### 2. Pendant-Part Uniqueness and Star Structure of Tree Coalition Graphs -/

section TreeStarStructure

variable {V : Type*}

/-- Every RD-partition with exactly `2` parts has restrained coalition graph isomorphic to
$S_2 = K_2$. -/
theorem restrainedCoalitionGraph_iso_starGraph_of_card_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsRDPartition π) (hcard : π.parts.card = 2) :
    Nonempty (G.restrainedCoalitionGraph π ≃g starGraph (0 : Fin 2)) := by
  obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hcard
  have hA : A ∈ π.parts := by simp [hparts]
  have hB : B ∈ π.parts := by simp [hparts]
  have hnotRD : ∀ X ∈ π.parts, ¬ G.IsRestrainedDominatingSet (X : Set V) := fun X hX hrd ↦ by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hπ.2 X hX hrd)
    have hX_mem : {x} = A ∨ {x} = B := by simpa [hparts] using hX
    have hother : ∃ Y ∈ π.parts, Y ≠ {x} ∧ ∀ P ∈ π.parts, P ≠ {x} → P = Y := by
      rcases hX_mem with h | h
      · refine ⟨B, hB, h ▸ hAB.symm, fun P hP hPx ↦ ?_⟩
        exact (by simpa [hparts] using hP : P = A ∨ P = B).resolve_left (h ▸ hPx)
      · refine ⟨A, hA, h ▸ hAB, fun P hP hPx ↦ ?_⟩
        exact (by simpa [hparts] using hP : P = A ∨ P = B).resolve_right (h ▸ hPx)
    obtain ⟨Y, hY, hYX, huniq⟩ := hother
    have hYnotRD : ¬ G.IsRestrainedDominatingSet (Y : Set V) := fun hYrd ↦ by
      have hxY : x ∉ Y := Finset.disjoint_right.mp (π.disjoint hY hX hYX)
        (Finset.mem_singleton_self x)
      obtain ⟨u, hu, hadj⟩ := hYrd.2 x hxY
      have huX : u ∈ ({x} : Finset V) := by
        by_contra huX'
        obtain ⟨P, hP, huP⟩ := π.exists_mem (Finset.mem_univ u)
        exact hu (huniq P hP (fun heq ↦ huX' (heq ▸ huP)) ▸ huP)
      exact G.loopless.irrefl x ((Finset.mem_singleton.mp huX) ▸ hadj)
    obtain ⟨Z, hZ, hcoal⟩ := hπ.1 Y hY hYnotRD
    exact hcoal.ne (congrArg (fun S : Finset V ↦ (S : Set V))
      (huniq Z hZ (fun heq ↦ hcoal.not_isRestrainedDominatingSet_right (heq ▸ hrd))).symm)
  obtain ⟨C, hC, hcoalAC⟩ := hπ.1 A hA (hnotRD A hA)
  have hCB : C = B := by
    rcases (by simpa [hparts] using hC : C = A ∨ C = B) with rfl | rfl
    · exact absurd rfl hcoalAC.ne
    · rfl
  have hcoalAB : G.IsRDCoalition (A : Set V) (B : Set V) := hCB ▸ hcoalAC
  have hPm_eq : ∀ X : π.parts, X = ⟨A, hA⟩ ∨ X = ⟨B, hB⟩ := fun X ↦ by
    rcases (by simpa [hparts] using X.2 : X.1 = A ∨ X.1 = B) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let f : π.parts → Fin 2 := fun P ↦ if P.1 = A then 0 else 1
  have hbij : Function.Bijective f := by
    refine ⟨fun P Q hPQ ↦ ?_, fun i ↦ ?_⟩
    · rcases hPm_eq P with rfl | rfl <;> rcases hPm_eq Q with rfl | rfl
      · rfl
      · simp only [f, ↓reduceIte, hAB.symm] at hPQ; exact absurd hPQ (by decide)
      · simp only [f, ↓reduceIte, hAB.symm] at hPQ; exact absurd hPQ (by decide)
      · rfl
    · fin_cases i
      · exact ⟨⟨A, hA⟩, by simp [f]⟩
      · exact ⟨⟨B, hB⟩, by simp [f, hAB.symm]⟩
  refine ⟨{ Equiv.ofBijective f hbij with map_rel_iff' := ?_ }⟩
  intro P Q
  have hfA : Equiv.ofBijective f hbij ⟨A, hA⟩ = 0 := by simp [f]
  have hfB : Equiv.ofBijective f hbij ⟨B, hB⟩ = 1 := by simp [f, hAB.symm]
  rcases hPm_eq P with rfl | rfl <;> rcases hPm_eq Q with rfl | rfl <;>
    rw [starGraph_adj, restrainedCoalitionGraph_adj_iff]
  · refine iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.ne rfl)
  · refine iff_of_true ?_ hcoalAB
    rw [hfA, hfB]; exact ⟨by decide, Or.inl rfl⟩
  · refine iff_of_true ?_ hcoalAB.symm
    rw [hfA, hfB]; exact ⟨by decide, Or.inr rfl⟩
  · refine iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.ne rfl)

/-- In any finite tree `T` with an RD-partition `π` of at least `3` parts, there is a unique part
`P ∈ π.parts` containing every pendant vertex (`T.degree v = 1`). -/
theorem exists_part_forall_degree_eq_one_mem_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsRDPartition π)
    (hcard : 3 ≤ π.parts.card) :
    ∃! P ∈ π.parts, ∀ v : V, T.degree v = 1 → v ∈ P := by
  have hV3 : 3 ≤ Fintype.card V := hcard.trans (π.card_parts_le_card.trans_eq Finset.card_univ)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, _, _, hu₀, _⟩ := hT.exists_ne_and_degree_eq_one
  have hnrd : ∀ X ∈ π.parts, ¬ T.IsRestrainedDominatingSet (X : Set V) := fun X hX hrd ↦ by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hπ.2 X hX hrd)
    exact not_isRestrainedDominatingSet_singleton_of_degree_eq_one hu₀ x (by simpa using hrd)
  have hall : ∀ a b : V, T.degree a = 1 → T.degree b = 1 → π.part a = π.part b := fun a b ha hb ↦ by
    by_contra hne
    have haP := π.part_mem.mpr (Finset.mem_univ a); have hbP := π.part_mem.mpr (Finset.mem_univ b)
    obtain ⟨R, hR⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one haP
      have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hne, hbP⟩)
      omega : 0 < ((π.parts.erase (π.part a)).erase (π.part b)).card)
    have hRmem := Finset.erase_subset _ _ (Finset.erase_subset _ _ hR)
    obtain ⟨S, hS, hcoal⟩ := hπ.1 R hRmem (hnrd R hRmem)
    have haS : a ∈ S :=
      (T.mem_of_degree_eq_one_of_isRestrainedDominatingSet ha
        hcoal.isRestrainedDominatingSet_union).resolve_left fun h ↦
          (Finset.mem_erase.mp (Finset.erase_subset _ _ hR)).1 (π.part_eq_of_mem hRmem h).symm
    have hbS : b ∈ S :=
      (T.mem_of_degree_eq_one_of_isRestrainedDominatingSet hb
        hcoal.isRestrainedDominatingSet_union).resolve_left fun h ↦
          (Finset.mem_erase.mp hR).1 (π.part_eq_of_mem hRmem h).symm
    exact hne ((π.part_eq_of_mem hS haS).trans (π.part_eq_of_mem hS hbS).symm)
  refine ⟨π.part u₀, ⟨π.part_mem.mpr (Finset.mem_univ u₀), fun v hv ↦ ?_⟩,
    fun Q ⟨hQ, hQdeg⟩ ↦ (π.part_eq_of_mem hQ (hQdeg u₀ hu₀)).symm⟩
  rw [hall u₀ v hu₀ hv]; exact π.mem_part (Finset.mem_univ v)

/-- For any finite tree `T` and RD-partition `π` with `3 ≤ π.parts.card`, the restrained coalition
graph $RCG(T, \pi)$ is isomorphic to the star graph on `Fin π.parts.card`. -/
theorem restrainedCoalitionGraph_iso_starGraph_of_isTree_of_three_le [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsRDPartition π)
    (hcard : 3 ≤ π.parts.card) :
    Nonempty (T.restrainedCoalitionGraph π ≃g
      starGraph (⟨0, Nat.lt_of_lt_of_le (by omega) hcard⟩ : Fin π.parts.card)) := by
  classical
  have hV3 : 3 ≤ Fintype.card V := hcard.trans (π.card_parts_le_card.trans_eq Finset.card_univ)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨P_w, ⟨hPw, hPw_deg⟩, _⟩ := exists_part_forall_degree_eq_one_mem_of_isTree hT hπ hcard
  have hu₀Pw : u₀ ∈ P_w := hPw_deg u₀ hu₀
  have hcoal_eq : ∀ A B : π.parts,
      T.IsRDCoalition (A.1 : Set V) (B.1 : Set V) ↔
        A ≠ B ∧ (A = ⟨P_w, hPw⟩ ∨ B = ⟨P_w, hPw⟩) := fun A B ↦ by
    refine ⟨fun hcoal ↦ ⟨fun h ↦ hcoal.ne (congrArg (fun X : π.parts ↦ (X.1 : Set V)) h), ?_⟩,
      fun ⟨hne, hor⟩ ↦ ?_⟩
    · rcases T.mem_of_degree_eq_one_of_isRestrainedDominatingSet hu₀
        hcoal.isRestrainedDominatingSet_union with h | h
      · exact Or.inl (Subtype.ext (π.eq_of_mem_parts A.2 hPw h hu₀Pw))
      · exact Or.inr (Subtype.ext (π.eq_of_mem_parts B.2 hPw h hu₀Pw))
    · rcases hor with rfl | rfl
      · exact isRDCoalition_of_mem_degree_eq_one hu₀ hπ hPw hu₀Pw B.2
          (fun h ↦ hne (Subtype.ext h.symm))
      · exact (isRDCoalition_of_mem_degree_eq_one hu₀ hπ hPw hu₀Pw A.2
          (fun h ↦ hne (Subtype.ext h))).symm
  let r₀ : Fin π.parts.card := ⟨0, Nat.lt_of_lt_of_le (by omega) hcard⟩
  let e : π.parts ≃ Fin π.parts.card :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)).trans
      (Equiv.swap ((Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)) ⟨P_w, hPw⟩) r₀)
  have he_center : e ⟨P_w, hPw⟩ = r₀ := by simp [e]
  refine ⟨⟨e, by
    intro A B
    simp only [starGraph_adj, restrainedCoalitionGraph_adj_iff, hcoal_eq]
    change (e A ≠ e B ∧ (e A = r₀ ∨ e B = r₀)) ↔ _
    rw [← he_center, e.injective.ne_iff, e.apply_eq_iff_eq, e.apply_eq_iff_eq]⟩⟩

/-- For any finite tree `T` on at least `2` vertices and any RD-partition `π` of `T`,
$RCG(T, \pi)$ is isomorphic to a star graph. -/
theorem restrainedCoalitionGraph_iso_starGraph_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsRDPartition π) :
    ∃ hpos : 0 < π.parts.card,
      Nonempty (T.restrainedCoalitionGraph π ≃g starGraph (⟨0, hpos⟩ : Fin π.parts.card)) := by
  have h2 : 2 ≤ π.parts.card := two_le_card_parts_of_isRDPartition hV hπ
  refine ⟨by omega, ?_⟩
  rcases eq_or_lt_of_le h2 with h2eq | h3le
  · obtain ⟨f⟩ := restrainedCoalitionGraph_iso_starGraph_of_card_eq_two hπ h2eq.symm
    let eFin : Fin 2 ≃ Fin π.parts.card := finCongr h2eq
    have he0 : eFin 0 = ⟨0, by omega⟩ := rfl
    let g : starGraph (0 : Fin 2) ≃g starGraph (⟨0, by omega⟩ : Fin π.parts.card) :=
      { eFin with map_rel_iff' := by intro a b; simp [starGraph_adj, ← he0] }
    exact ⟨f.trans g⟩
  · exact restrainedCoalitionGraph_iso_starGraph_of_isTree_of_three_le hT hπ h3le

/-- Specialization of `Papers.arxiv_2512_11440.restrainedCoalitionGraph_iso_starGraph_of_isTree`
to an explicit part count `k` (`[NeZero k]`). -/
theorem restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : T.IsRDPartition π)
    {k : ℕ} [NeZero k] (hk : π.parts.card = k) :
    Nonempty (T.restrainedCoalitionGraph π ≃g starGraph (0 : Fin k)) := by
  obtain ⟨hpos, ⟨f⟩⟩ := restrainedCoalitionGraph_iso_starGraph_of_isTree hT hV hπ
  let eFin : Fin π.parts.card ≃ Fin k := finCongr hk
  have he0 : eFin ⟨0, hpos⟩ = (0 : Fin k) := Fin.ext rfl
  exact ⟨f.trans { eFin with map_rel_iff' := by intro a b; simp [starGraph_adj, ← he0] }⟩

end TreeStarStructure

/-! ### 3. Restrained Coalition Numbers and Graphs of Paths -/

section PathGraphs

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨1, by omega⟩, by dsimp only; rw [pathGraph_adj]; left; rfl, fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [pathGraph_adj] at hw
  ext; dsimp only at hw ⊢; omega

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨n - 2, by omega⟩, by dsimp only; rw [pathGraph_adj]; right; dsimp only; omega,
    fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [pathGraph_adj] at hw
  have hlt := w.isLt
  ext; dsimp only at hw ⊢; omega

private lemma card_parts_pathGraph_le_three {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : (pathGraph n).IsRDPartition π) :
    π.parts.card ≤ 3 := by
  by_contra h4
  have h4le : 4 ≤ π.parts.card := by omega
  have hn4 : 4 ≤ n := by
    have hle := π.card_parts_le_card
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  obtain ⟨P_w, ⟨hPw, hPw_deg⟩, _⟩ :=
    exists_part_forall_degree_eq_one_mem_of_isTree hT hπ (by omega : 3 ≤ π.parts.card)
  let v₀ : Fin n := ⟨0, by omega⟩
  let vlast : Fin n := ⟨n - 1, by omega⟩
  have hv₀_deg : (pathGraph n).degree v₀ = 1 := degree_pathGraph_zero (by omega)
  have hv₀ : v₀ ∈ P_w := hPw_deg v₀ hv₀_deg
  have hvlast : vlast ∈ P_w := hPw_deg vlast (degree_pathGraph_last (by omega))
  have hcoal : ∀ Q ∈ π.parts.erase P_w,
      (pathGraph n).IsRDCoalition (P_w : Set (Fin n)) (Q : Set (Fin n)) := by
    intro Q hQ
    rw [Finset.mem_erase] at hQ
    exact isRDCoalition_of_mem_degree_eq_one hv₀_deg hπ hPw hv₀ hQ.2 hQ.1
  have hndom : ¬ (pathGraph n).IsDominatingSet (P_w : Set (Fin n)) :=
    not_isDominatingSet_of_forall_isRDCoalition hPw (by omega) hcoal
  rw [isDominatingSet_iff] at hndom; push Not at hndom
  obtain ⟨x, hxPw, hxN⟩ := hndom
  have hx0 : 0 < x.val := by
    by_contra h0; exact hxPw ((Fin.ext (by dsimp only [v₀]; omega) : x = v₀) ▸ hv₀)
  have hxlast : x.val + 1 < n := by
    by_contra hlast; have hlt := x.isLt
    exact hxPw ((Fin.ext (by dsimp only [vlast]; omega) : x = vlast) ▸ hvlast)
  let xL : Fin n := ⟨x.val - 1, by omega⟩; let xR : Fin n := ⟨x.val + 1, by omega⟩
  have hxLPw : xL ∉ P_w := fun h ↦ hxN xL h (by rw [pathGraph_adj]; right; dsimp only [xL]; omega)
  have hxRPw : xR ∉ P_w := fun h ↦ hxN xR h (by rw [pathGraph_adj]; left; rfl)
  let A := π.part xL; let B := π.part x; let C := π.part xR
  have hmem_erase : ∀ v : Fin n, v ∉ P_w → π.part v ∈ π.parts.erase P_w := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ π.mem_part (Finset.mem_univ v)),
      π.part_mem.mpr (Finset.mem_univ v)⟩
  have hsub : π.parts.erase P_w ⊆ {A, B, C} := fun Q hQ ↦ by
    have hQp := Finset.erase_subset _ _ hQ
    by_cases hxQ : x ∈ Q
    · simp [B, π.part_eq_of_mem hQp hxQ]
    · obtain ⟨y, hy, hadj⟩ := (hcoal Q hQ).isRestrainedDominatingSet_union.1 x (by simp [hxPw, hxQ])
      rcases hy with hyPw | hyQ
      · exact absurd hadj (hxN y hyPw)
      · rw [pathGraph_adj] at hadj
        rcases hadj with hy1 | hy1
        · simp [C, π.part_eq_of_mem hQp ((Fin.ext hy1.symm : y = xR) ▸ hyQ)]
        · simp [A, π.part_eq_of_mem hQp ((Fin.ext (by dsimp only [xL]; omega) : y = xL) ▸ hyQ)]
  have hcard_ABC : ({A, B, C} : Finset (Finset (Fin n))).card = 3 := by
    have := Finset.card_erase_add_one hPw
    have h1 := (by omega : 3 ≤ (π.parts.erase P_w).card).trans (Finset.card_le_card hsub)
    have h2 := Finset.card_le_three (a := A) (b := B) (c := C); omega
  have hne_sub : ∀ {X Y U V : Finset (Fin n)}, X = Y →
      (∀ S ∈ ({A, B, C} : Finset (Finset (Fin n))), S ∈ ({U, V} : Finset _)) → False := by
    intro _ _ U V _ h'; have := Finset.card_le_card h'; have := Finset.card_le_two (a := U) (b := V)
    omega
  have hAB : A ≠ B := fun h ↦ hne_sub h (U := B) (V := C) fun S hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
    rcases hS with rfl | rfl | rfl <;> simp [h]
  have hAC : A ≠ C := fun h ↦ hne_sub h (U := B) (V := C) fun S hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
    rcases hS with rfl | rfl | rfl <;> simp [h]
  have hBC : B ≠ C := fun h ↦ hne_sub h (U := A) (V := C) fun S hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
    rcases hS with rfl | rfl | rfl <;> simp [h]
  have hstep : ∀ k : ℕ, ∃ (u v w : Fin n) (X Y Z : Finset (Fin n)),
      X ∈ π.parts.erase P_w ∧ Y ∈ π.parts.erase P_w ∧ Z ∈ π.parts.erase P_w ∧
      X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ u ∈ X ∧ v ∈ Y ∧ w ∈ Z ∧
      u.val + 1 = v.val ∧ v.val + 1 = w.val ∧ x.val + 1 + k ≤ w.val := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨xL, x, xR, A, B, C, hmem_erase xL hxLPw, hmem_erase x (by simpa using hxPw),
        hmem_erase xR hxRPw, hAB, hAC, hBC, π.mem_part (Finset.mem_univ xL),
        π.mem_part (Finset.mem_univ x), π.mem_part (Finset.mem_univ xR),
        by dsimp only [xL]; omega, rfl, by dsimp only [xR]; omega⟩
    | succ k ih =>
      obtain ⟨u, v, w, X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ, huX, hvY, hwZ, huv, hvw, hk⟩ := ih
      have hXp := Finset.erase_subset _ _ hX; have hYp := Finset.erase_subset _ _ hY
      have hZp := Finset.erase_subset _ _ hZ
      have hwP : w ∉ P_w := fun h ↦ (Finset.mem_erase.mp hZ).1 (π.eq_of_mem_parts hZp hPw hwZ h)
      have hwY : w ∉ Y := fun h ↦ hYZ.symm (π.eq_of_mem_parts hZp hYp hwZ h)
      have hwX : w ∉ X := fun h ↦ hXZ.symm (π.eq_of_mem_parts hZp hXp hwZ h)
      obtain ⟨y, hy, hadjwy⟩ := (hcoal Y hY).isRestrainedDominatingSet_union.2 w
        (by simp [hwP, hwY])
      have hy_succ : w.val + 1 = y.val := by
        rw [pathGraph_adj] at hadjwy
        rcases hadjwy with h | h
        · exact h
        · exact absurd ((Fin.ext (by omega) : y = v) ▸ hvY) (fun h ↦ hy (Or.inr h))
      obtain ⟨z, hz, hadjwz⟩ := (hcoal X hX).isRestrainedDominatingSet_union.1 w
        (by simp [hwP, hwX])
      have hz_succ : w.val + 1 = z.val := by
        rw [pathGraph_adj] at hadjwz
        rcases hadjwz with h | h
        · exact h
        · rcases hz with hzP | hzX
          · exact absurd ((Fin.ext (by omega) : z = v) ▸ hvY)
              (fun h ↦ (Finset.mem_erase.mp hY).1 (π.eq_of_mem_parts hYp hPw h hzP))
          · exact absurd ((Fin.ext (by omega) : z = v) ▸ hvY)
              (fun h ↦ hXY (π.eq_of_mem_parts hXp hYp hzX h))
      have hyX : y ∈ X := ((Fin.ext (by omega) : z = y) ▸ hz).resolve_left (fun h ↦ hy (Or.inl h))
      exact ⟨v, w, y, Y, Z, X, hY, hZ, hX, hYZ, hXY.symm, hXZ.symm,
        hvY, hwZ, hyX, hvw, hy_succ, by omega⟩
  obtain ⟨_, _, w, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcontra⟩ := hstep n
  have hlt := w.isLt; omega

/-- Every path graph satisfies $RC(P_n) \le 3$. -/
theorem restrainedCoalitionNumber_pathGraph_le_three (n : ℕ) :
    (pathGraph n).restrainedCoalitionNumber ≤ 3 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := (pathGraph n).exists_isRDPartition_card_eq_restrainedCoalitionNumber
  exact hcard ▸ card_parts_pathGraph_le_three hπ

/-- For `2 ≤ n ≤ 5`, the path graph $P_n$ has $RC(P_n) = 2$. -/
theorem restrainedCoalitionNumber_pathGraph_of_le_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (pathGraph n).restrainedCoalitionNumber = 2 := by
  classical
  refine le_antisymm ?_
    ((pathGraph n).two_le_restrainedCoalitionNumber_of_two_le_card (by simp; omega))
  obtain ⟨π, hπ, hcard⟩ := (pathGraph n).exists_isRDPartition_card_eq_restrainedCoalitionNumber
  rw [← hcard]; by_contra hlt
  have h3 : 3 ≤ π.parts.card := by omega
  have hn3 : 3 ≤ n := h3.trans (π.card_parts_le_card.trans_eq (by simp))
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  obtain ⟨P_w, ⟨hPw, hPw_deg⟩, _⟩ := exists_part_forall_degree_eq_one_mem_of_isTree hT hπ h3
  let v₀ : Fin n := ⟨0, by omega⟩; let vlast : Fin n := ⟨n - 1, by omega⟩
  have hv₀_deg : (pathGraph n).degree v₀ = 1 := degree_pathGraph_zero hn2
  have hv₀ : v₀ ∈ P_w := hPw_deg v₀ hv₀_deg
  have hvlast : vlast ∈ P_w := hPw_deg vlast (degree_pathGraph_last hn2)
  have hv0last : v₀ ≠ vlast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [v₀, vlast] at this; omega
  have hPw_ge2 : 2 ≤ P_w.card := (Finset.card_pair hv0last).symm.trans_le
    (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
  have hcompl_le3 : (Finset.univ \ P_w).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P_w), Finset.card_univ, Fintype.card_fin]
    omega
  have hQ_eq1 : ∀ Q ∈ π.parts.erase P_w, Q.card = 1 ∧ (Finset.univ \ P_w).card = 3 := by
    intro Q hQ
    have hQp := Finset.erase_subset _ _ hQ
    have hQP := (Finset.mem_erase.mp hQ).1
    have hcoal := isRDCoalition_of_mem_degree_eq_one hv₀_deg hπ hPw hv₀ hQp hQP
    have hrem : ((π.parts.erase P_w).erase Q).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_erase_add_one hPw; have := Finset.card_erase_add_one hQ; omega
    obtain ⟨R, hR⟩ := hrem
    have hR_er := Finset.erase_subset _ _ hR
    have hRp := Finset.erase_subset _ _ hR_er
    obtain ⟨z, hzR⟩ := π.nonempty_of_mem_parts hRp
    have hzPQ : z ∉ (P_w : Set (Fin n)) ∪ (Q : Set (Fin n)) := by
      rintro (hzP | hzQ)
      · exact (Finset.mem_erase.mp hR_er).1 (π.eq_of_mem_parts hRp hPw hzR hzP)
      · exact (Finset.mem_erase.mp hR).1 (π.eq_of_mem_parts hRp hQp hzR hzQ)
    obtain ⟨z', hz'PQ, hadj⟩ := hcoal.isRestrainedDominatingSet_union.2 z hzPQ
    have h2_compl : 2 ≤ (Finset.univ \ (P_w ∪ Q)).card :=
      (Finset.card_pair ((pathGraph n).ne_of_adj hadj)).symm.trans_le
        (Finset.card_le_card fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [Finset.mem_sdiff, Finset.mem_union]
          rcases ha with rfl | rfl
          · exact ⟨Finset.mem_univ _, by simpa using hzPQ⟩
          · exact ⟨Finset.mem_univ _, by simpa using hz'PQ⟩)
    have hdisj : Disjoint P_w Q := π.disjoint hPw hQp hQP.symm
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin] at h2_compl
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hQpos := Finset.card_pos.mpr (π.nonempty_of_mem_parts hQp)
    omega
  obtain ⟨Q₀, hQ₀⟩ := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hPw; omega : 0 < (π.parts.erase P_w).card)
  have hc3 := (hQ_eq1 Q₀ hQ₀).2
  have hn5eq : n = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P_w), Finset.card_univ,
      Fintype.card_fin] at hc3; omega
  subst hn5eq
  have hPw_eq : P_w = {v₀, vlast} := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P_w), Finset.card_univ,
      Fintype.card_fin] at hc3
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hv0last]; omega
  have hv2_not : (⟨2, by omega⟩ : Fin 5) ∉ P_w := by
    rw [hPw_eq]; intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h
    dsimp only [v₀, vlast] at h; omega
  let Q2 := π.part ⟨2, by omega⟩
  have hQ2p : Q2 ∈ π.parts := π.part_mem.mpr (Finset.mem_univ _)
  have hQ2_er : Q2 ∈ π.parts.erase P_w := Finset.mem_erase.mpr
    ⟨fun h ↦ hv2_not (h ▸ π.mem_part (Finset.mem_univ _)), hQ2p⟩
  have hQ2_eq : Q2 = {⟨2, by omega⟩} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hQ_eq1 Q2 hQ2_er).1
    have h2mem := π.mem_part (Finset.mem_univ (⟨2, by omega⟩ : Fin 5))
    change (⟨2, by omega⟩ : Fin 5) ∈ Q2 at h2mem
    rw [ha, Finset.mem_singleton] at h2mem; exact ha.trans (by rw [h2mem])
  have hcoal2 := isRDCoalition_of_mem_degree_eq_one hv₀_deg hπ hPw hv₀ hQ2p
    (Finset.mem_erase.mp hQ2_er).1
  have hv1_not : (⟨1, by omega⟩ : Fin 5) ∉ (P_w : Set (Fin 5)) ∪ (Q2 : Set (Fin 5)) := by
    rw [hPw_eq, hQ2_eq]; intro h
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at h
    dsimp only [v₀, vlast] at h; omega
  obtain ⟨u, hu, hadj⟩ := hcoal2.isRestrainedDominatingSet_union.2 ⟨1, by omega⟩ hv1_not
  rw [pathGraph_adj] at hadj
  rcases hadj with h | h
  · exact hu (Or.inr (by rw [hQ2_eq]; exact Finset.mem_singleton.mpr (Fin.ext (by
      dsimp only at h ⊢; omega))))
  · exact hu (Or.inl ((Fin.ext (by dsimp only [v₀] at h ⊢; omega) : u = v₀) ▸ hv₀))

/-- For `2 ≤ n ≤ 5`, every RD-partition of $P_n$ has restrained coalition graph isomorphic to
$S_2$. -/
theorem restrainedCoalitionGraph_iso_starGraph_two_of_pathGraph_le_five {n : ℕ}
    (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (π : Finpartition (Finset.univ : Finset (Fin n)))
    (hπ : (pathGraph n).IsRDPartition π) :
    Nonempty ((pathGraph n).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 2)) := by
  have h2 : 2 ≤ π.parts.card := two_le_card_parts_of_isRDPartition (by simp; omega) hπ
  have hle : π.parts.card ≤ 2 :=
    (card_le_restrainedCoalitionNumber_of_isRDPartition hπ).trans_eq
      (restrainedCoalitionNumber_pathGraph_of_le_five hn2 hn5)
  exact restrainedCoalitionGraph_iso_starGraph_of_card_eq_two hπ (by omega)

private lemma exists_pathSixGePartition {n : ℕ} (hn : 6 ≤ n) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      (pathGraph n).IsRDPartition π ∧ π.parts.card = 3 := by
  classical
  let B : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩}
  let C : Finset (Fin n) := {⟨3, by omega⟩, ⟨4, by omega⟩}
  let A : Finset (Fin n) := Finset.univ \ (B ∪ C)
  have hdisj_AB : Disjoint A B := disjoint_sdiff_self_left.mono_right Finset.subset_union_left
  have hdisj_AC : Disjoint A C := disjoint_sdiff_self_left.mono_right Finset.subset_union_right
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    simp only [B, C, Finset.mem_insert, Finset.mem_singleton] at hxB hxC
    rcases hxB with rfl | rfl <;> rcases hxC with h | h <;>
      · rw [Fin.ext_iff] at h; simp at h
  have hAne : A ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ ⟨0, by omega⟩, by simp [B, C, Fin.ext_iff]⟩)
  have huniq : ∀ x (P Q : Finset (Fin n)), P ∈ ({A, B, C} : Finset (Finset (Fin n))) →
      Q ∈ ({A, B, C} : Finset (Finset (Fin n))) → x ∈ P → x ∈ Q → P = Q := by
    intro x P Q hP hQ hxP hxQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;>
      first | rfl | exact absurd hxP (Finset.disjoint_left.mp hdisj_AB · hxQ |>.elim) |
        exact absurd hxQ (Finset.disjoint_left.mp hdisj_AB · hxP |>.elim) |
        exact absurd hxP (Finset.disjoint_left.mp hdisj_AC · hxQ |>.elim) |
        exact absurd hxQ (Finset.disjoint_left.mp hdisj_AC · hxP |>.elim) |
        exact absurd hxP (Finset.disjoint_left.mp hdisj_BC · hxQ |>.elim) |
        exact absurd hxQ (Finset.disjoint_left.mp hdisj_BC · hxP |>.elim)
  let π : Finpartition (Finset.univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique {A, B, C} (fun _ _ ↦ Finset.subset_univ _) (fun x _ ↦ by
      by_cases hxB : x ∈ B
      · exact ⟨B, ⟨by simp, hxB⟩, fun P ⟨hP, hxP⟩ ↦ huniq x P B hP (by simp) hxP hxB⟩
      · by_cases hxC : x ∈ C
        · exact ⟨C, ⟨by simp, hxC⟩, fun P ⟨hP, hxP⟩ ↦ huniq x P C hP (by simp) hxP hxC⟩
        · exact ⟨A, ⟨by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxB, hxC]⟩⟩,
            fun P ⟨hP, hxP⟩ ↦ huniq x P A hP (by simp) hxP
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxB, hxC]⟩)⟩)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hAne.symm, (Finset.insert_ne_empty _ _).symm, (Finset.insert_ne_empty _ _).symm⟩)
  have h12 : A ≠ B := fun h ↦ Finset.disjoint_left.mp hdisj_AB
    (by rw [h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have h13 : A ≠ C := fun h ↦ Finset.disjoint_left.mp hdisj_AC
    (by rw [h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have h23 : B ≠ C := fun h ↦ Finset.disjoint_left.mp hdisj_BC
    (Finset.mem_insert_self _ _) (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hcard : π.parts.card = 3 := by
    change ({A, B, C} : Finset (Finset (Fin n))).card = 3
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩),
      Finset.card_pair h23]
  have hv₀_deg : (pathGraph n).degree ⟨0, by omega⟩ = 1 := degree_pathGraph_zero (by omega)
  have hv₀A : (⟨0, by omega⟩ : Fin n) ∈ A := by simp [A, B, C, Fin.ext_iff]
  have hnA : ¬ (pathGraph n).IsRestrainedDominatingSet (A : Set (Fin n)) := fun hrd ↦ by
    obtain ⟨w, hw, hadj⟩ := hrd.1 ⟨2, by omega⟩ (by simp [A, B, C])
    rw [pathGraph_adj] at hadj; have hwA : w ∈ A := hw
    simp only [A, B, C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hwA
    dsimp only at hadj hwA; omega
  have hnB : ¬ (pathGraph n).IsRestrainedDominatingSet (B : Set (Fin n)) := fun hrd ↦
    (by simp [B, Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ∉ B)
      ((pathGraph n).mem_of_degree_eq_one_of_isRestrainedDominatingSet hv₀_deg hrd)
  have hnC : ¬ (pathGraph n).IsRestrainedDominatingSet (C : Set (Fin n)) := fun hrd ↦
    (by simp [C, Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ∉ C)
      ((pathGraph n).mem_of_degree_eq_one_of_isRestrainedDominatingSet hv₀_deg hrd)
  have mem_other : ∀ {S₁ S₂ : Finset (Fin n)} (hS : ∀ u, u ∈ A ∨ u ∈ S₁ ∨ u ∈ S₂)
      {u : Fin n}, u ∉ (A : Set (Fin n)) ∪ (S₁ : Set (Fin n)) → u ∈ S₂ := fun hS u hu ↦
    ((hS u).resolve_left (fun h ↦ hu (Or.inl h))).resolve_left (fun h ↦ hu (Or.inr h))
  have hS_AB : ∀ u : Fin n, u ∈ A ∨ u ∈ B ∨ u ∈ C := fun u ↦ by
    by_cases h1 : u ∈ B <;> by_cases h2 : u ∈ C <;> simp [A, h1, h2]
  have hAB : (pathGraph n).IsRDCoalition (A : Set (Fin n)) (B : Set (Fin n)) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj_AB, hnA, hnB, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩
    · rcases (by simpa [C] using mem_other hS_AB hu :
          u = ⟨3, by omega⟩ ∨ u = ⟨4, by omega⟩) with rfl | rfl
      · exact ⟨⟨2, by omega⟩, Or.inr (by simp [B]), by rw [pathGraph_adj]; right; rfl⟩
      · exact ⟨⟨5, by omega⟩, Or.inl (by simp [A, B, C, Fin.ext_iff]),
          by rw [pathGraph_adj]; left; rfl⟩
    · rcases (by simpa [C] using mem_other hS_AB hu :
          u = ⟨3, by omega⟩ ∨ u = ⟨4, by omega⟩) with rfl | rfl
      · refine ⟨⟨4, by omega⟩, fun h ↦ ?_, by rw [pathGraph_adj]; left; rfl⟩
        rcases h with h | h <;> simp [A, B, C, Fin.ext_iff] at h
      · refine ⟨⟨3, by omega⟩, fun h ↦ ?_, by rw [pathGraph_adj]; right; rfl⟩
        rcases h with h | h <;> simp [A, B, C, Fin.ext_iff] at h
  have hS_AC : ∀ u : Fin n, u ∈ A ∨ u ∈ C ∨ u ∈ B := fun u ↦ by
    have := hS_AB u; tauto
  have hAC : (pathGraph n).IsRDCoalition (A : Set (Fin n)) (C : Set (Fin n)) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj_AC, hnA, hnC, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩⟩
    · rcases (by simpa [B] using mem_other hS_AC hu :
          u = ⟨1, by omega⟩ ∨ u = ⟨2, by omega⟩) with rfl | rfl
      · exact ⟨⟨0, by omega⟩, Or.inl hv₀A, by rw [pathGraph_adj]; right; rfl⟩
      · exact ⟨⟨3, by omega⟩, Or.inr (by simp [C]), by rw [pathGraph_adj]; left; rfl⟩
    · rcases (by simpa [B] using mem_other hS_AC hu :
          u = ⟨1, by omega⟩ ∨ u = ⟨2, by omega⟩) with rfl | rfl
      · refine ⟨⟨2, by omega⟩, fun h ↦ ?_, by rw [pathGraph_adj]; left; rfl⟩
        rcases h with h | h <;> simp [A, B, C, Fin.ext_iff] at h
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_, by rw [pathGraph_adj]; right; rfl⟩
        rcases h with h | h <;> simp [A, B, C, Fin.ext_iff] at h
  refine ⟨π, ⟨fun X hX _ ↦ ?_, fun X hX hrdX ↦ ?_⟩, hcard⟩
  · change X ∈ ({A, B, C} : Finset (Finset (Fin n))) at hX
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨B, by simp [π], hAB⟩
    · exact ⟨A, by simp [π], hAB.symm⟩
    · exact ⟨A, by simp [π], hAC.symm⟩
  · change X ∈ ({A, B, C} : Finset (Finset (Fin n))) at hX
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> contradiction

/-- For `6 ≤ n`, the path graph $P_n$ has $RC(P_n) = 3$. -/
theorem restrainedCoalitionNumber_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    (pathGraph n).restrainedCoalitionNumber = 3 := by
  refine le_antisymm (restrainedCoalitionNumber_pathGraph_le_three n) ?_
  obtain ⟨π, hπ, hcard⟩ := exists_pathSixGePartition hn
  exact hcard ▸ card_le_restrainedCoalitionNumber_of_isRDPartition hπ

/-- For `6 ≤ n`, there exists an RD-partition `π` of $P_n$ whose restrained coalition graph is
isomorphic to $S_3$. -/
theorem exists_isRDPartition_pathGraph_rcg_iso_starGraph_three {n : ℕ} (hn : 6 ≤ n) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      (pathGraph n).IsRDPartition π ∧
        Nonempty ((pathGraph n).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 3)) := by
  obtain ⟨π, hπ, hcard⟩ := exists_pathSixGePartition hn
  exact ⟨π, hπ, restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq
    (isTree_pathGraph.mpr (by omega)) (by simp; omega) hπ hcard⟩

/-- For `6 ≤ n`, every optimal RD-partition `π` of $P_n$ has restrained coalition graph isomorphic
to $S_3$. -/
theorem restrainedCoalitionGraph_iso_starGraph_three_of_pathGraph_six_le {n : ℕ} (hn : 6 ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : (pathGraph n).IsRDPartition π)
    (hopt : π.parts.card = (pathGraph n).restrainedCoalitionNumber) :
    Nonempty ((pathGraph n).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 3)) :=
  restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq
    (isTree_pathGraph.mpr (by omega)) (by simp; omega) hπ
    (hopt.trans (restrainedCoalitionNumber_pathGraph_of_six_le hn))

/-- For every `2 ≤ n` and every RD-partition `π` of $P_n$, the restrained coalition graph
$RCG(P_n, \pi)$ is isomorphic either to $S_2$ or to $S_3$. -/
theorem restrainedCoalitionGraph_pathGraph_iso_starGraph_two_or_three {n : ℕ} (hn : 2 ≤ n)
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hπ : (pathGraph n).IsRDPartition π) :
    Nonempty ((pathGraph n).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 2)) ∨
      Nonempty ((pathGraph n).restrainedCoalitionGraph π ≃g starGraph (0 : Fin 3)) := by
  have h2 : 2 ≤ π.parts.card := two_le_card_parts_of_isRDPartition (by simp; omega) hπ
  have h3 : π.parts.card ≤ 3 := card_parts_pathGraph_le_three hπ
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  rcases eq_or_lt_of_le h2 with h2eq | h3ge
  · exact Or.inl (restrainedCoalitionGraph_iso_starGraph_of_card_eq_two hπ h2eq.symm)
  · exact Or.inr (restrainedCoalitionGraph_iso_starGraph_of_isTree_of_card_eq hT
      (by simp; omega) hπ (by omega : π.parts.card = 3))

end PathGraphs

/-! ### 4. Parent-Defined Finite Trees Helper -/

section ParentTreeHelper

/-- Any finite graph on `Fin n` (`0 < n`) defined by connecting each positive vertex `x` strictly
to a smaller parent `p x < x` is a tree. -/
theorem isTree_of_parent_lt {n : ℕ} (hn : 0 < n) (p : ℕ → ℕ) (hp_lt : ∀ x, 0 < x → p x < x)
    {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ (0 < x.val ∧ p x.val = y.val) ∨
      (0 < y.val ∧ p y.val = x.val)) :
    G.IsTree := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hreach0 : ∀ k : ℕ, ∀ x : Fin n, x.val ≤ k → G.Reachable x ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero =>
        intro x hx
        exact (Fin.ext (by dsimp only; omega) : x = ⟨0, hn⟩) ▸ Reachable.refl _
      | succ k ih =>
        intro x hx
        by_cases hx0 : x.val = 0
        · exact (Fin.ext hx0 : x = ⟨0, hn⟩) ▸ Reachable.refl _
        · have hlt := hp_lt x.val (by omega)
          let px : Fin n := ⟨p x.val, by omega⟩
          exact ((hadj x px).mpr (Or.inl ⟨by omega, rfl⟩)).reachable.trans
            (ih px (by dsimp only [px]; omega))
    exact (hreach0 n a (by omega)).trans (hreach0 n b (by omega)).symm
  · refine isAcyclic_of_forall_adj_le_eq (fun x : Fin n ↦ x.val) fun v u w hvu hvw huv hwv ↦ ?_
    rw [hadj] at hvu hvw
    rcases hvu with ⟨_, hpu⟩ | ⟨hu0, _⟩
    · rcases hvw with ⟨_, hpw⟩ | ⟨hw0, _⟩
      · exact Fin.ext (hpu.symm.trans hpw)
      · exact absurd (hp_lt w.val hw0) (by omega)
    · exact absurd (hp_lt u.val hu0) (by omega)

end ParentTreeHelper

end Papers.arxiv_2512_11440
