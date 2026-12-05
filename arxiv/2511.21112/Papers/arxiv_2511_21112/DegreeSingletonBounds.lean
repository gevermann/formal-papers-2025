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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2511_21112.Defs
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Minimum-Degree One Coalition Structure and Singleton-Partition Bounds

Coalition count formulas, coalition graph isomorphisms, handshaking lower bounds, and
singleton-partition independence bounds for *On Coalition Graphs and Coalition Count of Graphs*
(`arXiv:2511.21112v1`) by Swathi Shetty, Sayinath Udupa N. V., and B. R. Rakshith, formalized in
standard Lean axioms on canonical Mathlib `SimpleGraph` and `Finpartition` carriers.

## Main declarations

- **Graphs with one full vertex and minimum degree one**:
  `Papers.arxiv_2511_21112.three_le_card_of_universalVerts_eq_one_of_minDegree_eq_one`,
  `Papers.arxiv_2511_21112.three_le_coalitionNumber_of_universalVerts_eq_one_of_minDegree_eq_one`,
  `Papers.arxiv_2511_21112.partitionCoalitionCount_eq_sub_two_of_universalVerts_eq_one`,
  `Papers.arxiv_2511_21112.coalitionGraph_iso_of_isCoalitionPartition`,
  `Papers.arxiv_2511_21112.coalitionCount_eq_sub_two_of_universalVerts_eq_one`,
  `Papers.arxiv_2511_21112.coalitionCount_eq_coalitionNumber_sub_two`,
  `Papers.arxiv_2511_21112.coalitionGraph_iso_star_of_universalVerts_eq_one`,
  `Papers.arxiv_2511_21112.pendantPlusPathThreeGraph`.
- **General lower bound from coalition number and full vertices**:
  `Papers.arxiv_2511_21112.div_two_coalitionNumber_sub_universalVerts_le_coalitionCount`,
  `Papers.arxiv_2511_21112.ceil_coalitionNumber_sub_universalVerts_div_two_le_coalitionCount`.
- **Singleton-partition independence bound (counterexample at order two, sharp repair, and iff)**:
  `Papers.arxiv_2511_21112.not_indepNum_le_coalitionCount_bot_fin_two`,
  `Papers.arxiv_2511_21112.indepNum_le_coalitionCount_of_isSPGraph`,
  `Papers.arxiv_2511_21112.indepNum_le_coalitionCount_of_isSPGraph_of_ncard_eq_zero`,
  `Papers.arxiv_2511_21112.indepNum_le_coalitionCount_of_isSPGraph_of_not_isIsolated`,
  `Papers.arxiv_2511_21112.indepNum_le_coalitionCount_iff_card_ne_two_of_isSPGraph`,
  `Papers.arxiv_2511_21112.indepNum_le_coalitionCount_completeBipartiteGraph_two_four`.

## Source correspondence

Corresponds to `arXiv:2511.21112v1` Section 3 (lines 215–233):
- Lines 215–220: coalition count $c(G) = C(G) - 2$ and coalition graph isomorphism
  $CG(G, \pi) \cong K_1 \cup K_{1, s-2}$ for graphs with one full vertex and $\delta(G) = 1$.
- Lines 224–226: lower bound $c(G) \ge \lceil (C(G) - f) / 2 \rceil$ for any finite graph with
  $f$ full vertices.
- Lines 227–232: independence bound $c(G) \ge \alpha(G)$ for SP-graphs with no full vertices.
-/

public section

namespace Papers.arxiv_2511_21112

/-! ### 1. Graphs with One Full Vertex and Minimum Degree One -/

section DegreeOneUniversal

variable {V : Type*}

private lemma exists_unique_universal_and_pendant [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1) (hδ : G.minDegree = 1) :
    ∃ u₁ u₂ : V, G.universalVerts = {u₁} ∧ G.IsUniversal u₁ ∧ G.degree u₂ = 1 ∧
      u₂ ≠ u₁ ∧ G.Adj u₂ u₁ := by
  classical
  obtain ⟨u₁, hu₁_eq⟩ := Set.ncard_eq_one.mp hU
  have hu₁ : G.IsUniversal u₁ := by
    change u₁ ∈ G.universalVerts
    rw [hu₁_eq]
    exact Set.mem_singleton u₁
  have : Nonempty V := ⟨u₁⟩
  obtain ⟨u₂, hu₂_min⟩ := G.exists_minimal_degree_vertex
  have hu₂_deg : G.degree u₂ = 1 := hu₂_min.symm.trans hδ
  have hu₂_ne : u₂ ≠ u₁ := by
    intro heq
    subst heq
    have hu₁_deg : G.degree u₂ = Fintype.card V - 1 :=
      (isDominatingSet_singleton_iff_degree_eq_card_sub_one G u₂).mp
        ((isDominatingSet_singleton_iff_isUniversal G u₂).mpr hu₁)
    have hcard2 : Fintype.card V = 2 := by
      have hlt := G.degree_lt_card_verts u₂
      omega
    obtain ⟨w, hw, _⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu₂_deg
    have hne_uw : u₂ ≠ w := hw.ne
    have hw_univ : w ∈ G.universalVerts := by
      intro x hwx
      have hcard_univ : (Finset.univ : Finset V).card = 2 := by simp [hcard2]
      have hpair : ({u₂, w} : Finset V) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [hcard_univ, Finset.card_pair hne_uw])
      have hx_mem : x ∈ ({u₂, w} : Finset V) := hpair ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_mem with rfl | hx_w
      · exact hw.symm
      · exact absurd (Finset.mem_singleton.mp hx_w).symm hwx
    rw [hu₁_eq, Set.mem_singleton_iff] at hw_univ
    exact hne_uw hw_univ.symm
  exact ⟨u₁, u₂, hu₁_eq, hu₁, hu₂_deg, hu₂_ne, (hu₁ hu₂_ne.symm).symm⟩

/-- A finite graph with exactly one universal vertex and minimum degree `1` has at least `3`
vertices. -/
theorem three_le_card_of_universalVerts_eq_one_of_minDegree_eq_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) : 3 ≤ Fintype.card V := by
  obtain ⟨u₁, u₂, _, _, _, hu₂_ne, _⟩ := exists_unique_universal_and_pendant G hU hδ
  have : Nonempty V := ⟨u₁⟩
  have hne_sub := universalVerts_ncard_ne_card_sub_one G
  have hge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₁, u₂, hu₂_ne.symm⟩
  omega

/-- A finite graph with exactly one universal vertex and minimum degree `1` has coalition number at
least `3`. -/
theorem three_le_coalitionNumber_of_universalVerts_eq_one_of_minDegree_eq_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) : 3 ≤ G.coalitionNumber := by
  classical
  obtain ⟨u₁, u₂, _, hu₁, hu₂_deg, hu₂_ne, hadj₂₁⟩ :=
    exists_unique_universal_and_pendant G hU hδ
  have hcard3 : 3 ≤ Fintype.card V :=
    three_le_card_of_universalVerts_eq_one_of_minDegree_eq_one G hU hδ
  let R : Finset V := (Finset.univ.erase u₁).erase u₂
  have hR_card : R.card = Fintype.card V - 2 := by
    have h1 : u₂ ∈ Finset.univ.erase u₁ :=
      Finset.mem_erase.mpr ⟨hu₂_ne, Finset.mem_univ u₂⟩
    have c1 := Finset.card_erase_add_one h1
    have c2 := Finset.card_erase_add_one (Finset.mem_univ u₁)
    rw [Finset.card_univ] at c2
    dsimp only [R]
    omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hu₂_only : ∀ w : V, G.Adj u₂ w → w = u₁ := by
    obtain ⟨w₀, _, hw₀_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu₂_deg
    have hw₀_eq : w₀ = u₁ := (hw₀_uniq u₁ hadj₂₁).symm
    subst hw₀_eq
    exact fun w hw ↦ hw₀_uniq w hw
  have hu₂_not_dom : ¬ G.IsDominatingSet (({u₂} : Finset V) : Set V) := by
    obtain ⟨r, hr⟩ := hR_ne
    have hr_ne₂ : r ≠ u₂ := (Finset.mem_erase.mp hr).1
    have hr_ne₁ : r ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [SimpleGraph.isDominatingSet_iff]
    intro hdom
    obtain ⟨v, hv, hadj⟩ := hdom r (by simpa using hr_ne₂)
    have hv₂ : v = u₂ := by simpa using hv
    subst hv₂
    exact hr_ne₁ (hu₂_only r hadj.symm)
  have hR_not_dom : ¬ G.IsDominatingSet (R : Set V) := by
    rw [SimpleGraph.isDominatingSet_iff]
    intro hdom
    have hu₂_notR : u₂ ∉ (R : Set V) := by simp [R]
    obtain ⟨v, hvR, hadj⟩ := hdom u₂ hu₂_notR
    have hv₁ : v = u₁ := hu₂_only v hadj
    have hu₁R : u₁ ∈ R := hv₁ ▸ hvR
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁R).2).1 rfl
  have hcoal : G.IsCoalition (({u₂} : Finset V) : Set V) (R : Set V) := by
    rw [SimpleGraph.isCoalition_iff]
    refine ⟨?_, hu₂_not_dom, hR_not_dom, ?_⟩
    · rw [Finset.coe_singleton, Set.disjoint_singleton_left]
      simp [R]
    · rw [SimpleGraph.isDominatingSet_iff]
      intro x hx
      by_cases hx₁ : x = u₁
      · subst hx₁
        exact ⟨u₂, Set.mem_union_left _ (by simp), hadj₂₁.symm⟩
      · by_cases hx₂ : x = u₂
        · subst hx₂
          exact absurd (Set.mem_union_left _ (by simp)) hx
        · have hxR : x ∈ R :=
            Finset.mem_erase.mpr ⟨hx₂, Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ x⟩⟩
          exact absurd (Set.mem_union_right _ hxR) hx
  let π : Finpartition (Finset.univ : Finset V) :=
    { parts := {{u₁}, {u₂}, R}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA hB
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton.mpr hu₂_ne.symm
        · exact Finset.disjoint_singleton_left.mpr (by simp [R])
        · exact Finset.disjoint_singleton.mpr hu₂_ne
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton_left.mpr (by simp [R])
        · exact Finset.disjoint_singleton_right.mpr (by simp [R])
        · exact Finset.disjoint_singleton_right.mpr (by simp [R])
        · exact absurd rfl hAB
      sup_parts := by
        ext x
        simp only [Finset.sup_insert, Finset.sup_singleton, id_eq, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hx₁ : x = u₁
        · exact Or.inl hx₁
        · by_cases hx₂ : x = u₂
          · exact Or.inr (Or.inl hx₂)
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hx₂, Finset.mem_erase.mpr ⟨hx₁,
              Finset.mem_univ x⟩⟩))
      bot_notMem := by
        simp [hR_ne.ne_empty.symm] }
  have hπ : G.IsCoalitionPartition π := by
    rw [SimpleGraph.isCoalitionPartition_iff]
    refine ⟨fun A hA hnA ↦ ?_, fun A hA hdomA ↦ ?_⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact absurd ((isDominatingSet_singleton_iff_isUniversal G u₁).mpr hu₁)
          (by simpa using hnA)
      · exact ⟨R, by simp [π], hcoal⟩
      · exact ⟨{u₂}, by simp [π], hcoal.symm⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hdomA hR_not_dom
  have hπ_card : π.parts.card = 3 := by
    have h12 : ({u₁} : Finset V) ≠ {u₂} := by simp [hu₂_ne.symm]
    have h1R : ({u₁} : Finset V) ≠ R := fun h ↦ by
      have : u₁ ∈ R := h ▸ Finset.mem_singleton_self u₁
      simp [R] at this
    have h2R : ({u₂} : Finset V) ≠ R := fun h ↦ by
      have : u₂ ∈ R := h ▸ Finset.mem_singleton_self u₂
      simp [R] at this
    change ({{u₁}, {u₂}, R} : Finset (Finset V)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [h12, h1R]), Finset.card_pair h2R]
  exact hπ_card ▸ G.card_le_coalitionNumber_of_isCoalitionPartition hπ

private lemma coalitionGraph_adj_characterization [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) :
    ∃ u₁ : V, ({u₁} : Finset V) ∈ π.parts ∧
      ∃ V₁ ∈ π.parts, V₁ ≠ {u₁} ∧
        ∀ A ∈ π.parts, ∀ B ∈ π.parts,
          G.IsCoalition (A : Set V) (B : Set V) ↔
            A ≠ B ∧ A ≠ {u₁} ∧ B ≠ {u₁} ∧ (A = V₁ ∨ B = V₁) := by
  obtain ⟨u₁, u₂, hu₁_eq, hu₁, hu₂_deg, hu₂_ne, hadj₂₁⟩ :=
    exists_unique_universal_and_pendant G hU hδ
  have hu₁_mem : ({u₁} : Finset V) ∈ π.parts := singleton_mem_parts_of_isUniversal hπ hu₁
  let V₁ : Finset V := π.part u₂
  have hV₁_mem : V₁ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ u₂)
  have hu₂_V₁ : u₂ ∈ V₁ := π.mem_part (Finset.mem_univ u₂)
  have hV₁_ne : V₁ ≠ {u₁} := fun h ↦ hu₂_ne (Finset.mem_singleton.mp (h ▸ hu₂_V₁))
  have hu₁_dom : G.IsDominatingSet (({u₁} : Finset V) : Set V) := by
    rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal]
    exact hu₁
  have hnondom : ∀ A ∈ π.parts, A ≠ {u₁} → ¬ G.IsDominatingSet (A : Set V) := by
    intro A hA hAne hdom
    have hcard1 : A.card = 1 := ((G.isCoalitionPartition_iff π).mp hπ).2 A hA hdom
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hv_univ : v ∈ G.universalVerts := by
      change G.IsUniversal v
      rwa [← isDominatingSet_singleton_iff_isUniversal, ← Finset.coe_singleton]
    rw [hu₁_eq, Set.mem_singleton_iff] at hv_univ
    exact hAne (hv_univ ▸ rfl)
  have hu₂_only : ∀ w : V, G.Adj u₂ w → w = u₁ := by
    obtain ⟨w₀, _, hw₀_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu₂_deg
    have hw₀_eq : w₀ = u₁ := (hw₀_uniq u₁ hadj₂₁).symm
    subst hw₀_eq
    exact fun w hw ↦ hw₀_uniq w hw
  have hno_other_coal : ∀ A ∈ π.parts, ∀ B ∈ π.parts,
      A ≠ {u₁} → B ≠ {u₁} → A ≠ V₁ → B ≠ V₁ → ¬ G.IsCoalition (A : Set V) (B : Set V) := by
    intro A hA B hB hAu₁ hBu₁ hAV₁ hBV₁ hcoal
    have hu₂_notA : u₂ ∉ A :=
      Finset.disjoint_right.mp (π.disjoint hA hV₁_mem hAV₁) hu₂_V₁
    have hu₂_notB : u₂ ∉ B :=
      Finset.disjoint_right.mp (π.disjoint hB hV₁_mem hBV₁) hu₂_V₁
    have hu₁_notA : u₁ ∉ A :=
      Finset.disjoint_right.mp (π.disjoint hA hu₁_mem hAu₁) (Finset.mem_singleton_self u₁)
    have hu₁_notB : u₁ ∉ B :=
      Finset.disjoint_right.mp (π.disjoint hB hu₁_mem hBu₁) (Finset.mem_singleton_self u₁)
    have hu₂_not_union : u₂ ∉ (A : Set V) ∪ (B : Set V) := by
      simp [hu₂_notA, hu₂_notB]
    obtain ⟨w, hw_union, hadj⟩ :=
      (G.isDominatingSet_iff _).mp hcoal.isDominatingSet_union u₂ hu₂_not_union
    have hw_eq : w = u₁ := hu₂_only w hadj
    subst hw_eq
    rcases hw_union with hwA | hwB
    · exact hu₁_notA hwA
    · exact hu₁_notB hwB
  have hcoal_with_V₁ : ∀ A ∈ π.parts, A ≠ {u₁} → A ≠ V₁ →
      G.IsCoalition (A : Set V) (V₁ : Set V) := by
    intro A hA hAu₁ hAV₁
    obtain ⟨B, hB, hcoal⟩ := ((G.isCoalitionPartition_iff π).mp hπ).1 A hA (hnondom A hA hAu₁)
    have hBu₁ : B ≠ {u₁} := fun h ↦ hcoal.not_isDominatingSet_right (h ▸ hu₁_dom)
    by_cases hBV₁ : B = V₁
    · exact hBV₁ ▸ hcoal
    · exact absurd hcoal (hno_other_coal A hA B hB hAu₁ hBu₁ hAV₁ hBV₁)
  refine ⟨u₁, hu₁_mem, V₁, hV₁_mem, hV₁_ne, fun A hA B hB ↦ ⟨fun hcoal ↦ ?_, fun h ↦ ?_⟩⟩
  · have hAB : A ≠ B := fun heq ↦ hcoal.ne (Finset.coe_inj.mpr heq)
    have hAu₁ : A ≠ {u₁} := fun heq ↦ hcoal.not_isDominatingSet_left (heq ▸ hu₁_dom)
    have hBu₁ : B ≠ {u₁} := fun heq ↦ hcoal.not_isDominatingSet_right (heq ▸ hu₁_dom)
    refine ⟨hAB, hAu₁, hBu₁, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hno_other_coal A hA B hB hAu₁ hBu₁ hnot.1 hnot.2 hcoal
  · rcases h with ⟨hAB, hAu₁, hBu₁, rfl | rfl⟩
    · exact (hcoal_with_V₁ B hB hBu₁ hAB.symm).symm
    · exact hcoal_with_V₁ A hA hAu₁ hAB

/-- For every coalition partition `π` of a graph `G` with one universal vertex and minimum degree
`1`, the coalition graph `G.coalitionGraph π` is isomorphic to $K_1 \cup K_{1, |\pi| - 2}$. -/
theorem coalitionGraph_iso_of_isCoalitionPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) :
    Nonempty (G.coalitionGraph π ≃g
      (⊤ : SimpleGraph (Fin 1)) ⊕g SimpleGraph.starGraph (0 : Fin (π.parts.card - 2 + 1))) := by
  obtain ⟨u₁, hu₁_mem, V₁, hV₁_mem, hV₁_ne, hadj_iff⟩ :=
    coalitionGraph_adj_characterization G hU hδ hπ
  have hcard3 : 3 ≤ Fintype.card V :=
    three_le_card_of_universalVerts_eq_one_of_minDegree_eq_one G hU hδ
  have hparts_ge2 : 2 ≤ π.parts.card :=
    G.two_le_card_parts_of_isCoalitionPartition (by omega) hπ
  let rem : Finset (Finset V) := (π.parts.erase {u₁}).erase V₁
  have hrem_card : rem.card = π.parts.card - 2 := by
    have c1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hV₁_ne, hV₁_mem⟩)
    have c2 := Finset.card_erase_add_one hu₁_mem
    dsimp only [rem]
    omega
  let eRem : rem ≃ Fin (π.parts.card - 2) :=
    (Fintype.equivFinOfCardEq (by simp [hrem_card]))
  let fwd : π.parts → Fin 1 ⊕ Fin (π.parts.card - 2 + 1) := fun A ↦
    if h1 : A.1 = {u₁} then Sum.inl 0
    else if h2 : A.1 = V₁ then Sum.inr 0
    else Sum.inr (eRem ⟨A.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, A.2⟩⟩⟩).succ
  let bwd : Fin 1 ⊕ Fin (π.parts.card - 2 + 1) → π.parts
    | Sum.inl _ => ⟨{u₁}, hu₁_mem⟩
    | Sum.inr i =>
        Fin.cases ⟨V₁, hV₁_mem⟩
          (fun j ↦ ⟨(eRem.symm j).1,
            Finset.erase_subset _ _ (Finset.erase_subset _ _ (eRem.symm j).2)⟩) i
  have hf_u₁ : ∀ A : π.parts, A.1 = {u₁} → fwd A = Sum.inl 0 := by
    intro A h; simp [fwd, h]
  have hf_V₁ : ∀ A : π.parts, A.1 = V₁ → fwd A = Sum.inr 0 := by
    intro A h; simp [fwd, h, hV₁_ne]
  have hf_rem : ∀ (A : π.parts) (h1 : A.1 ≠ {u₁}) (h2 : A.1 ≠ V₁),
      fwd A =
        Sum.inr (eRem ⟨A.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, A.2⟩⟩⟩).succ := by
    intro A h1 h2; simp [fwd, h1, h2]
  have hleft : Function.LeftInverse bwd fwd := by
    intro A
    by_cases h1 : A.1 = {u₁}
    · rw [hf_u₁ A h1]; exact Subtype.ext h1.symm
    · by_cases h2 : A.1 = V₁
      · rw [hf_V₁ A h2]; dsimp only [bwd]; rw [Fin.cases_zero]; exact Subtype.ext h2.symm
      · rw [hf_rem A h1 h2]; dsimp only [bwd]; rw [Fin.cases_succ]; apply Subtype.ext; simp
  have hright : Function.RightInverse bwd fwd := by
    rintro (i | i)
    · fin_cases i
      exact hf_u₁ (bwd (Sum.inl 0)) rfl
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hf_V₁ (bwd (Sum.inr 0)) (by dsimp only [bwd]; rw [Fin.cases_zero])
      · have hj_val : (bwd (Sum.inr j.succ)).1 = (eRem.symm j).1 := by
          dsimp only [bwd]; rw [Fin.cases_succ]
        have hj_mem := (eRem.symm j).2
        have hj_ne_V₁ : (bwd (Sum.inr j.succ)).1 ≠ V₁ := hj_val ▸ (Finset.mem_erase.mp hj_mem).1
        have hj_ne_u₁ : (bwd (Sum.inr j.succ)).1 ≠ {u₁} :=
          hj_val ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).1
        rw [hf_rem (bwd (Sum.inr j.succ)) hj_ne_u₁ hj_ne_V₁]
        congr 2
        have hsub_eq :
            (⟨(bwd (Sum.inr j.succ)).1,
              Finset.mem_erase.mpr ⟨hj_ne_V₁, Finset.mem_erase.mpr ⟨hj_ne_u₁,
                (bwd (Sum.inr j.succ)).2⟩⟩⟩ : rem) = eRem.symm j :=
          Subtype.ext hj_val
        rw [hsub_eq, eRem.apply_symm_apply]
  let eqv : π.parts ≃ Fin 1 ⊕ Fin (π.parts.card - 2 + 1) :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright }
  refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
  intro A B
  rw [SimpleGraph.coalitionGraph_adj_iff, hadj_iff A.1 A.2 B.1 B.2]
  change ((⊤ : SimpleGraph (Fin 1)) ⊕g SimpleGraph.starGraph 0).Adj (fwd A) (fwd B) ↔ _
  by_cases hA1 : A.1 = {u₁}
  · rw [hf_u₁ A hA1]
    rcases fwd B with i | i
    · fin_cases i; simp [hA1]
    · simp [hA1]
  · by_cases hA2 : A.1 = V₁
    · rw [hf_V₁ A hA2]
      by_cases hB1 : B.1 = {u₁}
      · rw [hf_u₁ B hB1]; simp [hB1]
      · by_cases hB2 : B.1 = V₁
        · rw [hf_V₁ B hB2]
          have hAB : A.1 = B.1 := hA2.trans hB2.symm
          simp [hAB]
        · rw [hf_rem B hB1 hB2]
          simp only [SimpleGraph.sum_adj_inr, SimpleGraph.starGraph_adj, Fin.succ_ne_zero, ne_eq,
            not_false_eq_true, eq_comm (a := (0 : Fin _)), true_or, and_true, true_iff]
          exact ⟨fun h ↦ hB2 (h.symm.trans hA2), hA1, hB1, Or.inl hA2⟩
    · rw [hf_rem A hA1 hA2]
      by_cases hB1 : B.1 = {u₁}
      · rw [hf_u₁ B hB1]; simp [hB1]
      · by_cases hB2 : B.1 = V₁
        · rw [hf_V₁ B hB2]
          simp only [SimpleGraph.sum_adj_inr, SimpleGraph.starGraph_adj, Fin.succ_ne_zero, ne_eq,
            not_false_eq_true, false_or, true_and, true_iff]
          exact ⟨fun h ↦ hA2 (h.trans hB2), hA1, hB1, Or.inr hB2⟩
        · rw [hf_rem B hB1 hB2]
          simp only [SimpleGraph.sum_adj_inr, SimpleGraph.starGraph_adj, Fin.succ_ne_zero, or_self,
            and_false, false_iff]
          rintro ⟨_, _, _, h1 | h2⟩
          · exact hA2 h1
          · exact hB2 h2

/-- In a graph `G` with one universal vertex and minimum degree `1`, every coalition partition `π`
produces `π.parts.card - 2` coalitions. -/
theorem partitionCoalitionCount_eq_sub_two_of_universalVerts_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) :
    partitionCoalitionCount G π = π.parts.card - 2 := by
  obtain ⟨iso⟩ := coalitionGraph_iso_of_isCoalitionPartition G hU hδ hπ
  let k := π.parts.card - 2
  let S : SimpleGraph (Fin (k + 1)) := SimpleGraph.starGraph 0
  let H : SimpleGraph (Fin 1 ⊕ Fin (k + 1)) := (⊤ : SimpleGraph (Fin 1)) ⊕g S
  have htop_edges : Fintype.card (⊤ : SimpleGraph (Fin 1)).edgeSet = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
    induction e with | h a b =>
      fin_cases a; fin_cases b; simp at he
  have hS_sum := S.sum_degrees_eq_twice_card_edges
  have hS_deg0 : S.degree 0 = k := by
    simpa [S] using SimpleGraph.degree_starGraph_center (V := Fin (k + 1)) (r := 0)
  have hS_deg_succ : ∀ j : Fin k, S.degree j.succ = 1 :=
    fun j ↦ SimpleGraph.degree_starGraph_of_ne_center (Fin.succ_ne_zero j)
  have hS_sum_val : ∑ v : Fin (k + 1), S.degree v = 2 * k := by
    rw [Fin.sum_univ_succ, hS_deg0, Finset.sum_congr rfl fun j _ ↦ hS_deg_succ j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hS_edges : Fintype.card S.edgeSet = k := by
    have h2 : 2 * S.edgeFinset.card = 2 * k := hS_sum.symm.trans hS_sum_val
    have hfin : S.edgeFinset.card = Fintype.card S.edgeSet := Set.toFinset_card S.edgeSet
    omega
  have hedges_H : H.edgeFinset.card = k := by
    have hfin : H.edgeFinset.card = Fintype.card H.edgeSet := Set.toFinset_card H.edgeSet
    have heqv := Fintype.card_congr
      (SimpleGraph.edgeSetSumEquiv (G := (⊤ : SimpleGraph (Fin 1))) (H := S))
    rw [Fintype.card_sum, htop_edges, zero_add, hS_edges] at heqv
    exact hfin.trans heqv
  rw [partitionCoalitionCount_eq_card_edgeFinset, iso.card_edgeFinset_eq]
  exact hedges_H

/-- If `G` has exactly one universal vertex, minimum degree `1`, and coalition number `s ≥ 2`, then
`coalitionCount G = s - 2`. -/
theorem coalitionCount_eq_sub_two_of_universalVerts_eq_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) {s : ℕ} (hs : G.coalitionNumber = s) (hs2 : 2 ≤ s) :
    coalitionCount G = s - 2 := by
  classical
  refine Nat.add_right_cancel (m := 2) ?_
  rw [Nat.sub_add_cancel hs2]
  have hcc : coalitionCount G = G.coalitionNumber - 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨π, hπ, hcount⟩ := exists_isCoalitionPartition_partitionCoalitionCount_eq G
      rw [← hcount, partitionCoalitionCount_eq_sub_two_of_universalVerts_eq_one G hU hδ hπ]
      have hle : π.parts.card ≤ G.coalitionNumber :=
        G.card_le_coalitionNumber_of_isCoalitionPartition hπ
      omega
    · obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
      have hval : partitionCoalitionCount G π = G.coalitionNumber - 2 := by
        rw [partitionCoalitionCount_eq_sub_two_of_universalVerts_eq_one G hU hδ hπ, hcard]
      exact hval ▸ partitionCoalitionCount_le_coalitionCount hπ
  omega

/-- If `G` has exactly one universal vertex and minimum degree `1`, then
`coalitionCount G = G.coalitionNumber - 2`. -/
theorem coalitionCount_eq_coalitionNumber_sub_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) :
    coalitionCount G = G.coalitionNumber - 2 := by
  have hs3 := three_le_coalitionNumber_of_universalVerts_eq_one_of_minDegree_eq_one G hU hδ
  exact coalitionCount_eq_sub_two_of_universalVerts_eq_one G hU hδ rfl (by omega)

/-- For any $C(G)$-partition `π` of cardinality `s` on a graph `G` with one universal vertex and
minimum degree `1`, the coalition graph `G.coalitionGraph π` is isomorphic to
$K_1 \cup K_{1, s - 2}$. -/
theorem coalitionGraph_iso_star_of_universalVerts_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hU : G.universalVerts.ncard = 1)
    (hδ : G.minDegree = 1) {s : ℕ} (hs : G.coalitionNumber = s) (hs2 : 2 ≤ s)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    (hcard : π.parts.card = s) :
    Nonempty (G.coalitionGraph π ≃g
      (⊤ : SimpleGraph (Fin 1)) ⊕g SimpleGraph.starGraph (0 : Fin (s - 2 + 1))) := by
  obtain ⟨iso⟩ := coalitionGraph_iso_of_isCoalitionPartition G hU hδ hπ
  have hle : π.parts.card ≤ s := hs ▸ G.card_le_coalitionNumber_of_isCoalitionPartition hπ
  have heq : π.parts.card - 2 + 1 = s - 2 + 1 := by
    have : s - 2 + 2 = s := Nat.sub_add_cancel hs2
    have : π.parts.card = s := le_antisymm hle hcard.ge
    omega
  refine ⟨iso.trans (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl ?_)⟩
  exact
    { toEquiv := finCongr heq
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.starGraph_adj, finCongr_apply, ne_eq, ← Fin.val_inj,
          Fin.val_cast, Fin.val_zero] }

/-- Non-star intended-domain witness on `Fin 5`: vertex `0` is universal (`deg 0 = 4`), vertex `1`
is a pendant leaf attached only to `0` (`deg 1 = 1`), and `{2, 3, 4}` induces the path `2 - 3 - 4`.
This graph has `1` universal vertex, minimum degree `1`, coalition number `4`, and coalition count
`2`. -/
def pendantPlusPathThreeGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦
    u = 0 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

/-- Explicit adjacency characterization for `pendantPlusPathThreeGraph`. -/
@[simp, grind =]
lemma pendantPlusPathThreeGraph_adj {u v : Fin 5} :
    pendantPlusPathThreeGraph.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)) ∨
        (v = 0 ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4))) := by
  rfl

/-- Decidable adjacency instance for `pendantPlusPathThreeGraph`. -/
scoped instance instDecidableRelPendantPlusPathThreeGraphAdj :
    DecidableRel pendantPlusPathThreeGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ pendantPlusPathThreeGraph_adj

/-- `pendantPlusPathThreeGraph` has exactly one universal vertex (`0`). -/
theorem universalVerts_ncard_pendantPlusPathThreeGraph :
    pendantPlusPathThreeGraph.universalVerts.ncard = 1 := by
  have heq : pendantPlusPathThreeGraph.universalVerts = {(0 : Fin 5)} := by
    ext x
    simp only [SimpleGraph.universalVerts, Set.mem_ofPred_eq, SimpleGraph.IsUniversal,
      Set.mem_singleton_iff]
    revert x
    decide
  rw [heq, Set.ncard_singleton]

/-- `pendantPlusPathThreeGraph` has minimum degree `1` (attained at vertex `1`). -/
theorem minDegree_pendantPlusPathThreeGraph :
    pendantPlusPathThreeGraph.minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · have hdeg1 : pendantPlusPathThreeGraph.degree 1 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : pendantPlusPathThreeGraph.neighborFinset 1 = {0} := by
        ext x; rw [SimpleGraph.mem_neighborFinset]; revert x; decide
      rw [hnb, Finset.card_singleton]
    exact (pendantPlusPathThreeGraph.minDegree_le_degree 1).trans_eq hdeg1
  · refine pendantPlusPathThreeGraph.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_le_card]
    by_cases hv : v = 0
    · subst hv
      exact ⟨1, (SimpleGraph.mem_neighborFinset _ 0 1).mpr (by decide)⟩
    · exact ⟨0, (SimpleGraph.mem_neighborFinset _ v 0).mpr
        (pendantPlusPathThreeGraph_adj.mpr ⟨hv, Or.inr (Or.inl rfl)⟩)⟩

/-- The 4-part coalition partition `{{0}, {1}, {3}, {2, 4}}` of `pendantPlusPathThreeGraph`. -/
def pendantPlusPathThreePartition : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0}, {1}, {3}, {2, 4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Parts of `pendantPlusPathThreePartition`. -/
@[simp]
lemma parts_pendantPlusPathThreePartition :
    pendantPlusPathThreePartition.parts =
      ({{0}, {1}, {3}, {2, 4}} : Finset (Finset (Fin 5))) := by rfl

/-- `pendantPlusPathThreePartition` is a coalition partition of `pendantPlusPathThreeGraph`. -/
theorem isCoalitionPartition_pendantPlusPathThreePartition :
    pendantPlusPathThreeGraph.IsCoalitionPartition pendantPlusPathThreePartition := by
  rw [SimpleGraph.isCoalitionPartition_iff, parts_pendantPlusPathThreePartition]
  decide

/-- `pendantPlusPathThreeGraph` has coalition number `4` (exercising the `s ≥ 4` regime). -/
theorem coalitionNumber_pendantPlusPathThreeGraph :
    pendantPlusPathThreeGraph.coalitionNumber = 4 := by
  refine le_antisymm ?_ ?_
  · have hle5 : pendantPlusPathThreeGraph.coalitionNumber ≤ 5 :=
      pendantPlusPathThreeGraph.coalitionNumber_le_card.trans_eq (by simp)
    have hne5 : pendantPlusPathThreeGraph.coalitionNumber ≠ 5 := by
      intro heq
      have hsp : IsSPGraph pendantPlusPathThreeGraph :=
        (isSPGraph_iff_coalitionNumber_eq_card pendantPlusPathThreeGraph).mpr heq
      have hbot : pendantPlusPathThreeGraph.IsCoalitionPartition ⊥ :=
        (isSPGraph_iff_isCoalitionPartition_bot pendantPlusPathThreeGraph).mp hsp
      have h2mem : ({(2 : Fin 5)} : Finset (Fin 5)) ∈
          (⊥ : Finpartition (Finset.univ : Finset (Fin 5))).parts :=
        Finpartition.mem_bot_iff.mpr ⟨2, Finset.mem_univ 2, rfl⟩
      have h2notdom : ¬ pendantPlusPathThreeGraph.IsDominatingSet
          (({(2 : Fin 5)} : Finset (Fin 5)) : Set (Fin 5)) := by decide
      obtain ⟨B, hB, hcoal⟩ :=
        ((pendantPlusPathThreeGraph.isCoalitionPartition_iff ⊥).mp hbot).1 {2} h2mem h2notdom
      obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      have hno : ∀ w : Fin 5, ¬ pendantPlusPathThreeGraph.IsCoalition
          (({(2 : Fin 5)} : Finset (Fin 5)) : Set (Fin 5))
          (({w} : Finset (Fin 5)) : Set (Fin 5)) := by decide
      exact hno v hcoal
    omega
  · have hcard4 : pendantPlusPathThreePartition.parts.card = 4 := by
      rw [parts_pendantPlusPathThreePartition]; decide
    exact hcard4 ▸ pendantPlusPathThreeGraph.card_le_coalitionNumber_of_isCoalitionPartition
      isCoalitionPartition_pendantPlusPathThreePartition

/-- `pendantPlusPathThreeGraph` has coalition count `2` (`= 4 - 2`). -/
theorem coalitionCount_pendantPlusPathThreeGraph :
    coalitionCount pendantPlusPathThreeGraph = 2 := by
  rw [coalitionCount_eq_coalitionNumber_sub_two pendantPlusPathThreeGraph
      universalVerts_ncard_pendantPlusPathThreeGraph minDegree_pendantPlusPathThreeGraph,
    coalitionNumber_pendantPlusPathThreeGraph]

/-- The coalition graph of `pendantPlusPathThreeGraph` with respect to
`pendantPlusPathThreePartition` is isomorphic to $K_1 \cup K_{1, 2}$. -/
theorem coalitionGraph_pendantPlusPathThreeGraph_iso :
    Nonempty (pendantPlusPathThreeGraph.coalitionGraph pendantPlusPathThreePartition ≃g
      (⊤ : SimpleGraph (Fin 1)) ⊕g SimpleGraph.starGraph (0 : Fin 3)) :=
  coalitionGraph_iso_star_of_universalVerts_eq_one pendantPlusPathThreeGraph
    universalVerts_ncard_pendantPlusPathThreeGraph minDegree_pendantPlusPathThreeGraph
    coalitionNumber_pendantPlusPathThreeGraph (by omega)
    isCoalitionPartition_pendantPlusPathThreePartition
    (by rw [parts_pendantPlusPathThreePartition]; decide)

end DegreeOneUniversal

/-! ### 2. General Lower Bound Relating Coalition Number and Coalition Count -/

section HandshakingLowerBound

variable {V : Type*}

/-- Natural-number form of the general coalition-count lower bound: for every finite graph `G`,
`(G.coalitionNumber - G.universalVerts.ncard + 1) / 2 ≤ coalitionCount G`. -/
theorem div_two_coalitionNumber_sub_universalVerts_le_coalitionCount [Fintype V]
    (G : SimpleGraph V) :
    (G.coalitionNumber - G.universalVerts.ncard + 1) / 2 ≤ coalitionCount G := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  let CG := G.coalitionGraph π
  let U : Finset V := Finset.univ.filter fun u : V ↦ G.IsUniversal u
  have hU_eq : (U : Set V) = G.universalVerts := by
    ext u
    simp [U, SimpleGraph.universalVerts]
  have hU_ncard : G.universalVerts.ncard = U.card := by
    rw [← hU_eq, Set.ncard_coe_finset]
  let domParts : Finset π.parts := Finset.univ.filter fun A : π.parts ↦
    G.IsDominatingSet (A.1 : Set V)
  let nonDomParts : Finset π.parts := Finset.univ \ domParts
  have hdom_card_le : domParts.card ≤ U.card := by
    let toUniv : π.parts → Finset V := Subtype.val
    have hsub : domParts.image toUniv ⊆ U.image singleton := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      have hdomB : G.IsDominatingSet (B.1 : Set V) := (Finset.mem_filter.mp hB).2
      have hcard1 : B.1.card = 1 := ((G.isCoalitionPartition_iff π).mp hπ).2 B.1 B.2 hdomB
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have hu_univ : G.IsUniversal u := by
        rw [← isDominatingSet_singleton_iff_isUniversal, ← Finset.coe_singleton, ← hu_eq]
        exact hdomB
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_univ⟩, hu_eq.symm⟩
    have hinj : Function.Injective toUniv := Subtype.val_injective
    calc
      domParts.card = (domParts.image toUniv).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (U.image singleton).card := Finset.card_le_card hsub
      _ = U.card := Finset.card_image_of_injective _ Finset.singleton_injective
  have hnondom_deg : ∀ A ∈ nonDomParts, 1 ≤ CG.degree A := by
    intro A hA
    have hnA : ¬ G.IsDominatingSet (A.1 : Set V) := by
      have hnot := (Finset.mem_sdiff.mp hA).2
      simpa [domParts] using hnot
    obtain ⟨B, hB, hcoal⟩ := ((G.isCoalitionPartition_iff π).mp hπ).1 A.1 A.2 hnA
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨B, hB⟩, (SimpleGraph.mem_neighborFinset CG A ⟨B, hB⟩).mpr hcoal⟩
  have hsum_deg : nonDomParts.card ≤ 2 * CG.edgeFinset.card := by
    calc
      nonDomParts.card = ∑ _ ∈ nonDomParts, 1 := by simp
      _ ≤ ∑ A ∈ nonDomParts, CG.degree A := Finset.sum_le_sum hnondom_deg
      _ ≤ ∑ A : π.parts, CG.degree A :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * CG.edgeFinset.card := CG.sum_degrees_eq_twice_card_edges
  have hparts_split : nonDomParts.card + domParts.card = G.coalitionNumber := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun A : π.parts ↦ G.IsDominatingSet (A.1 : Set V)) Finset.univ)
    simpa [nonDomParts, domParts, hcard] using h
  have hedges_le : CG.edgeFinset.card ≤ coalitionCount G := by
    rw [← partitionCoalitionCount_eq_card_edgeFinset]
    exact partitionCoalitionCount_le_coalitionCount hπ
  omega

/-- For any finite graph `G` with `G.universalVerts.ncard` full vertices,
`⌈(G.coalitionNumber - G.universalVerts.ncard) / 2⌉₊ ≤ coalitionCount G`. -/
theorem ceil_coalitionNumber_sub_universalVerts_div_two_le_coalitionCount [Fintype V]
    (G : SimpleGraph V) :
    ⌈((G.coalitionNumber : ℚ) - (G.universalVerts.ncard : ℚ)) / 2⌉₊ ≤ coalitionCount G := by
  have hle_f : G.universalVerts.ncard ≤ G.coalitionNumber :=
    universalVerts_ncard_le_coalitionNumber G
  have hnat := div_two_coalitionNumber_sub_universalVerts_le_coalitionCount G
  rw [Nat.ceil_le]
  have h2 : (2 : ℚ) * ((G.coalitionNumber - G.universalVerts.ncard + 1) / 2 : ℕ) ≥
      (G.coalitionNumber : ℚ) - (G.universalVerts.ncard : ℚ) := by
    set d := G.coalitionNumber - G.universalVerts.ncard
    have hd_cast : (d : ℚ) = (G.coalitionNumber : ℚ) - (G.universalVerts.ncard : ℚ) :=
      Nat.cast_sub hle_f
    rw [← hd_cast]
    have hd_nat : d ≤ 2 * ((d + 1) / 2) := by omega
    exact_mod_cast hd_nat
  have hle_q : (((G.coalitionNumber - G.universalVerts.ncard + 1) / 2 : ℕ) : ℚ) ≤
      (coalitionCount G : ℚ) := by exact_mod_cast hnat
  linarith

end HandshakingLowerBound

/-! ### 3. Independence Lower Bound for SP-Graphs -/

section SPGraphIndepBound

variable {V : Type*}

/-- Counterexample at order `2`: on $\overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`), the graph is an
SP-graph with no universal vertices (`universalVerts = ∅`), yet `indepNum = 2` while
`coalitionCount = 1`. -/
theorem not_indepNum_le_coalitionCount_bot_fin_two :
    IsSPGraph (⊥ : SimpleGraph (Fin 2)) ∧
      (⊥ : SimpleGraph (Fin 2)).universalVerts = ∅ ∧
      Fintype.card (Fin 2) = 2 ∧
      (⊥ : SimpleGraph (Fin 2)).indepNum = 2 ∧
      coalitionCount (⊥ : SimpleGraph (Fin 2)) = 1 ∧
      ¬ ((⊥ : SimpleGraph (Fin 2)).indepNum ≤ coalitionCount (⊥ : SimpleGraph (Fin 2))) := by
  have hbot_cp : (⊥ : SimpleGraph (Fin 2)).IsCoalitionPartition ⊥ := by
    rw [SimpleGraph.isCoalitionPartition_iff]
    refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 2, ∃ y : Fin 2,
          (⊥ : SimpleGraph (Fin 2)).IsCoalition (({x} : Finset (Fin 2)) : Set (Fin 2))
            (({y} : Finset (Fin 2)) : Set (Fin 2)) := by decide
      obtain ⟨v, hv⟩ := hex u
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  have hsp : IsSPGraph (⊥ : SimpleGraph (Fin 2)) :=
    (isSPGraph_iff_isCoalitionPartition_bot (⊥ : SimpleGraph (Fin 2))).mpr hbot_cp
  have huniv : (⊥ : SimpleGraph (Fin 2)).universalVerts = ∅ := by
    ext x
    simp only [SimpleGraph.universalVerts, Set.mem_ofPred_eq, SimpleGraph.IsUniversal,
      Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases x
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have hindep : (⊥ : SimpleGraph (Fin 2)).indepNum = 2 := by
    rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top, Nat.card_fin]
  have hcc : coalitionCount (⊥ : SimpleGraph (Fin 2)) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (coalitionCount_le_choose_two (⊥ : SimpleGraph (Fin 2))).trans_eq (by decide)
    · have hp : partitionCoalitionCount (⊥ : SimpleGraph (Fin 2)) ⊥ = 1 := by
        rw [partitionCoalitionCount_def, coalitionsInPartition_def]
        decide
      exact hp ▸ partitionCoalitionCount_le_coalitionCount hbot_cp
  exact ⟨hsp, huniv, Fintype.card_fin 2, hindep, hcc, by omega⟩

private lemma coalitionCount_le_one_of_card_eq_two [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 2) : coalitionCount G ≤ 1 :=
  (coalitionCount_le_choose_two G).trans_eq (by rw [hcard]; decide)

private lemma eq_bot_of_universalVerts_eq_empty_of_card_eq_two [Fintype V]
    {G : SimpleGraph V} (hU : G.universalVerts = ∅) (hcard : Fintype.card V = 2) :
    G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hne : u ≠ v := hadj.ne
  have hu_univ : u ∈ G.universalVerts := by
    intro w hwu
    classical
    have hcard_univ : (Finset.univ : Finset V).card = 2 := by simp [hcard]
    have hpair : ({u, v} : Finset V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [hcard_univ, Finset.card_pair hne])
    have hw_mem : w ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ w
    rcases Finset.mem_insert.mp hw_mem with rfl | hw_v
    · exact absurd rfl hwu
    · exact (Finset.mem_singleton.mp hw_v) ▸ hadj
  rw [hU] at hu_univ
  exact hu_univ

/-- Sharp repaired independence bound for SP-graphs: for every finite SP-graph `G` with no
universal vertices and `Fintype.card V ≠ 2`, `G.indepNum ≤ coalitionCount G`. -/
theorem indepNum_le_coalitionCount_of_isSPGraph [Fintype V] {G : SimpleGraph V}
    (hSP : IsSPGraph G) (hU : G.universalVerts = ∅) (hcard : Fintype.card V ≠ 2) :
    G.indepNum ≤ coalitionCount G := by
  classical
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    rw [← SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_of_isEmpty]
    exact Nat.zero_le _
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV0)
  have hne1 : Fintype.card V ≠ 1 := by
    intro h1
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv : v ∈ G.universalVerts := SimpleGraph.IsUniversal.of_subsingleton
    rw [hU] at hv
    exact hv
  have hbot : G.IsCoalitionPartition ⊥ := (isSPGraph_iff_isCoalitionPartition_bot G).mp hSP
  have hcn : G.coalitionNumber = Fintype.card V := (isSPGraph_iff_coalitionNumber_eq_card G).mp hSP
  have hU0 : G.universalVerts.ncard = 0 := by simp [hU]
  have hhalf : (Fintype.card V + 1) / 2 ≤ coalitionCount G := by
    have h := div_two_coalitionNumber_sub_universalVerts_le_coalitionCount G
    rwa [hcn, hU0, Nat.sub_zero] at h
  by_cases hα_small : G.indepNum ≤ (Fintype.card V + 1) / 2
  · exact hα_small.trans hhalf
  · have hα_gt : (Fintype.card V + 1) / 2 < G.indepNum := Nat.lt_of_not_ge hα_small
    have hcard_ge3 : 3 ≤ Fintype.card V := by omega
    have hα_ge3 : 3 ≤ G.indepNum := by omega
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hI_indep : G.IsIndepSet (I : Set V) := hI.isIndepSet
    have hI_card : I.card = G.indepNum := hI.card_eq
    have hnondom : ∀ x : V, ¬ G.IsDominatingSet (({x} : Finset V) : Set V) := by
      intro x hdom
      rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal] at hdom
      have hx : x ∈ G.universalVerts := hdom
      rw [hU] at hx
      exact hx
    have hpartner_outside : ∀ u ∈ I, ∃ w : V, w ∉ I ∧
        G.IsCoalition (({u} : Finset V) : Set V) (({w} : Finset V) : Set V) := by
      intro u hu
      have hu_mem : ({u} : Finset V) ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts :=
        Finpartition.mem_bot_iff.mpr ⟨u, Finset.mem_univ u, rfl⟩
      obtain ⟨B, hB, hcoal⟩ := ((G.isCoalitionPartition_iff ⊥).mp hbot).1 {u} hu_mem (hnondom u)
      obtain ⟨w, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      refine ⟨w, ?_, hcoal⟩
      intro hwI
      obtain ⟨x, hxI, hxu, hxw⟩ : ∃ x ∈ I, x ≠ u ∧ x ≠ w := by
        have hc : 1 < (I.erase u).card := by
          have := Finset.card_erase_add_one hu
          omega
        obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp hc
        by_cases hx₁w : x₁ = w
        · exact ⟨x₂, Finset.mem_of_mem_erase hx₂, (Finset.mem_erase.mp hx₂).1,
            fun h ↦ hx₁₂ (hx₁w.trans h.symm)⟩
        · exact ⟨x₁, Finset.mem_of_mem_erase hx₁, (Finset.mem_erase.mp hx₁).1, hx₁w⟩
      have hx_not_union : x ∉ (({u} : Finset V) : Set V) ∪ (({w} : Finset V) : Set V) := by
        simp [hxu, hxw]
      obtain ⟨y, hy_union, hadj⟩ :=
        (G.isDominatingSet_iff _).mp hcoal.isDominatingSet_union x hx_not_union
      rcases hy_union with hyu | hyw
      · have hy_eq : y = u := by simpa using hyu
        subst hy_eq
        exact hI_indep hxI hu hxu hadj
      · have hy_eq : y = w := by simpa using hyw
        subst hy_eq
        exact hI_indep hxI hwI hxw hadj
    let partner : I → V := fun u ↦ (hpartner_outside u.1 u.2).choose
    have hpartner_notI : ∀ u : I, partner u ∉ I :=
      fun u ↦ (hpartner_outside u.1 u.2).choose_spec.1
    have hpartner_coal : ∀ u : I,
        G.IsCoalition (({u.1} : Finset V) : Set V) (({partner u} : Finset V) : Set V) :=
      fun u ↦ (hpartner_outside u.1 u.2).choose_spec.2
    let pairOf : I → Finset (Finset V) := fun u ↦ {{u.1}, {partner u}}
    have hpair_mem : ∀ u : I, pairOf u ∈ coalitionsInPartition G ⊥ := by
      intro u
      rw [mem_coalitionsInPartition_iff]
      exact ⟨{u.1}, Finpartition.mem_bot_iff.mpr ⟨u.1, Finset.mem_univ _, rfl⟩,
        {partner u}, Finpartition.mem_bot_iff.mpr ⟨partner u, Finset.mem_univ _, rfl⟩,
        hpartner_coal u, rfl⟩
    have hpair_inj : Function.Injective pairOf := by
      intro u₁ u₂ heq
      have hmem1 : ({u₁.1} : Finset V) ∈ pairOf u₂ := heq ▸ by simp [pairOf]
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hmem1
      rcases hmem1 with h | h
      · exact Subtype.ext h
      · exact absurd (h ▸ u₁.2) (hpartner_notI u₂)
    have hcard_le : I.card ≤ partitionCoalitionCount G ⊥ := by
      rw [partitionCoalitionCount_def]
      have hsub : I.attach.image pairOf ⊆ coalitionsInPartition G ⊥ := by
        intro P hP
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hP
        exact hpair_mem u
      calc
        I.card = I.attach.card := Finset.card_attach.symm
        _ = (I.attach.image pairOf).card := (Finset.card_image_of_injective _ hpair_inj).symm
        _ ≤ (coalitionsInPartition G ⊥).card := Finset.card_le_card hsub
    exact hI_card ▸ hcard_le.trans (partitionCoalitionCount_le_coalitionCount hbot)

/-- Cardinality-zero formulation of `indepNum_le_coalitionCount_of_isSPGraph`. -/
theorem indepNum_le_coalitionCount_of_isSPGraph_of_ncard_eq_zero [Fintype V] {G : SimpleGraph V}
    (hSP : IsSPGraph G) (hU : G.universalVerts.ncard = 0) (hcard : Fintype.card V ≠ 2) :
    G.indepNum ≤ coalitionCount G :=
  indepNum_le_coalitionCount_of_isSPGraph hSP ((Set.ncard_eq_zero G.universalVerts.toFinite).mp hU)
    hcard

/-- Isolate-free SP-graphs with no universal vertices satisfy `G.indepNum ≤ coalitionCount G`
without any vertex-count restriction (since an isolate-free graph of order `2` is $K_2$, whose
vertices are universal). -/
theorem indepNum_le_coalitionCount_of_isSPGraph_of_not_isIsolated [Fintype V] {G : SimpleGraph V}
    (hSP : IsSPGraph G) (hU : G.universalVerts = ∅) (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    G.indepNum ≤ coalitionCount G := by
  refine indepNum_le_coalitionCount_of_isSPGraph hSP hU ?_
  intro hcard2
  have hbot : G = ⊥ := eq_bot_of_universalVerts_eq_empty_of_card_eq_two hU hcard2
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  subst hbot
  exact hiso v SimpleGraph.IsIsolated.bot

/-- Exact characterization for SP-graphs with no universal vertices:
`G.indepNum ≤ coalitionCount G` holds if and only if `Fintype.card V ≠ 2`. -/
theorem indepNum_le_coalitionCount_iff_card_ne_two_of_isSPGraph [Fintype V] {G : SimpleGraph V}
    (hSP : IsSPGraph G) (hU : G.universalVerts = ∅) :
    G.indepNum ≤ coalitionCount G ↔ Fintype.card V ≠ 2 := by
  refine ⟨fun hle hcard2 ↦ ?_, indepNum_le_coalitionCount_of_isSPGraph hSP hU⟩
  have hbot : G = ⊥ := eq_bot_of_universalVerts_eq_empty_of_card_eq_two hU hcard2
  subst hbot
  have hindep2 : (⊥ : SimpleGraph V).indepNum = 2 := by
    rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top,
      Nat.card_eq_fintype_card, hcard2]
  have hcc1 : coalitionCount (⊥ : SimpleGraph V) ≤ 1 :=
    coalitionCount_le_one_of_card_eq_two ⊥ hcard2
  omega

/-- Connected intended-domain witness $K_{2, 4}$: `completeBipartiteGraph (Fin 2) (Fin 4)` is an
SP-graph with no universal vertices and no isolated vertices, independence number `4` (strictly
exceeding `⌈6 / 2⌉ = 3`), and `indepNum ≤ coalitionCount`. -/
theorem isSPGraph_completeBipartiteGraph_two_four :
    IsSPGraph (completeBipartiteGraph (Fin 2) (Fin 4)) := by
  rw [isSPGraph_iff_isCoalitionPartition_bot, SimpleGraph.isCoalitionPartition_iff]
  have hnondom : ∀ x : Fin 2 ⊕ Fin 4,
      ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsDominatingSet
        (({x} : Finset (Fin 2 ⊕ Fin 4)) : Set (Fin 2 ⊕ Fin 4)) := by
    rintro (i | j) hdom
    · rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal] at hdom
      have hne : Sum.inl i ≠ (Sum.inl (i + 1) : Fin 2 ⊕ Fin 4) := by fin_cases i <;> decide
      exact absurd (hdom hne) (by simp)
    · rw [Finset.coe_singleton, isDominatingSet_singleton_iff_isUniversal] at hdom
      have hne : Sum.inr j ≠ (Sum.inr (j + 1) : Fin 2 ⊕ Fin 4) := by fin_cases j <;> decide
      exact absurd (hdom hne) (by simp)
  have hcoal_lr : ∀ (i : Fin 2) (j : Fin 4),
      (completeBipartiteGraph (Fin 2) (Fin 4)).IsCoalition
        (({Sum.inl i} : Finset (Fin 2 ⊕ Fin 4)) : Set (Fin 2 ⊕ Fin 4))
        (({Sum.inr j} : Finset (Fin 2 ⊕ Fin 4)) : Set (Fin 2 ⊕ Fin 4)) := by
    intro i j
    rw [SimpleGraph.isCoalition_iff]
    refine ⟨by simp, hnondom (Sum.inl i), hnondom (Sum.inr j), ?_⟩
    rw [SimpleGraph.isDominatingSet_iff]
    rintro (i' | j') _
    · exact ⟨Sum.inr j, Set.mem_union_right _ (by simp), by simp⟩
    · exact ⟨Sum.inl i, Set.mem_union_left _ (by simp), by simp⟩
  refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    rcases u with i | j
    · exact ⟨{Sum.inr 0}, Finpartition.mem_bot_iff.mpr ⟨Sum.inr 0, Finset.mem_univ _, rfl⟩,
        hcoal_lr i 0⟩
    · exact ⟨{Sum.inl 0}, Finpartition.mem_bot_iff.mpr ⟨Sum.inl 0, Finset.mem_univ _, rfl⟩,
        (hcoal_lr 0 j).symm⟩
  · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp

/-- $K_{2, 4}$ has no universal vertices. -/
theorem universalVerts_completeBipartiteGraph_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).universalVerts = ∅ := by
  ext x
  simp only [SimpleGraph.universalVerts, Set.mem_ofPred_eq, SimpleGraph.IsUniversal,
    Set.mem_empty_iff_false, iff_false, not_forall]
  rcases x with i | j
  · refine ⟨Sum.inl (i + 1), ?_, by simp⟩
    fin_cases i <;> decide
  · refine ⟨Sum.inr (j + 1), ?_, by simp⟩
    fin_cases j <;> decide

/-- $K_{2, 4}$ has no isolated vertices. -/
theorem not_isIsolated_completeBipartiteGraph_two_four (v : Fin 2 ⊕ Fin 4) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 4)).IsIsolated v := by
  rcases v with i | j
  · exact fun h ↦ h (Sum.inr 0) (by simp)
  · exact fun h ↦ h (Sum.inl 0) (by simp)

/-- The right part of $K_{2, 4}$ witnesses `4 ≤ indepNum (completeBipartiteGraph (Fin 2) (Fin 4))`
(in fact `indepNum = 4 > ⌈6 / 2⌉ = 3`, exercising the large-independence branch). -/
theorem indepNum_completeBipartiteGraph_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).indepNum = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (completeBipartiteGraph (Fin 2) (Fin 4)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_cases hleft : ∃ i : Fin 2, Sum.inl i ∈ I
    · obtain ⟨i, hi⟩ := hleft
      have hsub : I ⊆ (Finset.univ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro x hx
        rcases x with i' | j'
        · simp
        · exact absurd (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (Sum.inl i)
            (Sum.inr j')) (hI.isIndepSet hi hx (by simp))
      exact (Finset.card_le_card hsub).trans (by simp)
    · push Not at hleft
      have hsub : I ⊆ (Finset.univ : Finset (Fin 4)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro x hx
        rcases x with i' | j'
        · exact absurd hx (hleft i')
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
  · let R : Finset (Fin 2 ⊕ Fin 4) :=
      (Finset.univ : Finset (Fin 4)).map ⟨Sum.inr, Sum.inr_injective⟩
    have hR_indep : (completeBipartiteGraph (Fin 2) (Fin 4)).IsIndepSet (R : Set _) := by
      intro x hx y hy _
      obtain ⟨jx, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨jy, _, rfl⟩ := Finset.mem_map.mp hy
      simp
    simpa [R] using hR_indep.card_le_indepNum

/-- Non-vacuous intended-domain witness for `indepNum_le_coalitionCount_of_isSPGraph`: on
$K_{2, 4}$, `4 ≤ indepNum` and `indepNum ≤ coalitionCount`. -/
theorem indepNum_le_coalitionCount_completeBipartiteGraph_two_four :
    4 ≤ (completeBipartiteGraph (Fin 2) (Fin 4)).indepNum ∧
      (completeBipartiteGraph (Fin 2) (Fin 4)).indepNum ≤
        coalitionCount (completeBipartiteGraph (Fin 2) (Fin 4)) :=
  ⟨indepNum_completeBipartiteGraph_two_four.ge,
    indepNum_le_coalitionCount_of_isSPGraph_of_not_isIsolated
      isSPGraph_completeBipartiteGraph_two_four
      universalVerts_completeBipartiteGraph_two_four
      not_isIsolated_completeBipartiteGraph_two_four⟩

end SPGraphIndepBound

end Papers.arxiv_2511_21112
