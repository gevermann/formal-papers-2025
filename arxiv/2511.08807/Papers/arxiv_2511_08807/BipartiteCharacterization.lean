module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Montellano-Ballesteros,
   Christian Rubio-Montiel, "On the dib-chromatic number of a digraph", arXiv:2511.08807v1,
   https://arxiv.org/abs/2511.08807. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Papers.arxiv_2511_08807.Defs

/-!
# Bipartite Characterizations for `dib(D) > 2`, Counterexample, Repair, and Figure 1

This module formalizes the bipartite characterizations and examples from Section 3 and Section 4 of
Juan José Montellano-Ballesteros and Christian Rubio-Montiel,
*On the dib-chromatic number of a digraph* (`arXiv:2511.08807v1`), under standard Lean axioms:

* Theorem 9 (`\label{teo9}`, lines 162–183): characterization of `2 < dibChromaticNumber D` for
  disconnected bipartite digraphs `D` with `2 ≤ D.minSemidegree`
  (`two_lt_dibChromaticNumber_iff_of_disconnected`).
* Theorem 10, Part 1 (`\label{teo10}`, lines 187–199): necessary union-non-neighborhood cover
  condition for weakly connected bipartite digraphs with `2 < dibChromaticNumber D`
  (`unionNonNeighborSet_cover_of_two_lt_dibChromaticNumber`).
* Theorem 10, Part 2 counterexample (`teo10Counterexample`,
  `teo10Counterexample_disproves_literal_part2`, `not_literal_teo10_part2`): an 8-vertex strongly
  connected bipartite digraph with `minSemidegree = 2` satisfying both intersection-non-neighborhood
  cover conditions yet having `dibChromaticNumber = 2`.
* Theorem 10, Part 2 sharp repair
  (`two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_strict_preconnected`,
  `two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_isSymmetric`): strengthening weak
  connectivity to preconnectedness of the digon graph `D.toSimpleGraphStrict` (which coincides with
  weak connectivity for symmetric digraphs) makes the paper's proof go through verbatim.
* Figure 1 (`\label{Fig1}`, lines 405–410): the 17-vertex 3-component bipartite digraph
  `fig1Digraph` with `minOutDegree = 1`, `minInDegree = 1`, and `dibChromaticNumber = 2`
  (`fig1Digraph_properties`).
-/

public section

namespace Papers.arxiv_2511_08807

open Set Finset Relation

variable {V : Type*}

/-! ### Helper Lemmas for Components, Degrees, and Acyclicity -/

private theorem nonempty_of_two_le_minSemidegree [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) : Nonempty V := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have h0 : D.minSemidegree = 0 := by
    simp [Digraph.minSemidegree_def, Digraph.minOutDegree_def, Set.range_eq_empty]
  omega

private theorem two_le_card_wcc_of_not_preconnected [Fintype V] {D : Digraph V}
    (hdeg : 2 ≤ D.minSemidegree) (hdisc : ¬ D.toSimpleGraphInclusive.Preconnected) :
    2 ≤ Nat.card D.WCC := by
  have _ : Nonempty V := nonempty_of_two_le_minSemidegree hdeg
  have _ : Finite D.WCC := Finite.of_surjective D.toWCC D.toWCC_surjective
  have := Fintype.ofFinite D.WCC
  rw [SimpleGraph.Preconnected] at hdisc; push Not at hdisc
  obtain ⟨u, v, huv⟩ := hdisc
  have _ : Nontrivial D.WCC :=
    ⟨⟨D.toWCC u, D.toWCC v, fun h => huv (Digraph.toWCC_eq_iff_reachable.mp h)⟩⟩
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private theorem outDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.outDegree v = (Finset.univ.filter fun w : V => D.Adj v w).card := by
  classical
  rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]

private theorem inDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.inDegree v = (Finset.univ.filter fun w : V => D.Adj w v).card := by
  classical
  rw [Digraph.inDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  congr 1; ext w; simp [Digraph.mem_inNeighborSet_iff]

private theorem exists_two_outNeighbors [Fintype V] {D : Digraph V} {u : V}
    (hu : 2 ≤ D.outDegree u) : ∃ b₁ b₂ : V, D.Adj u b₁ ∧ D.Adj u b₂ ∧ b₁ ≠ b₂ := by
  classical
  have hcard : 1 < (D.outNeighborSet u).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card', ← Digraph.outDegree_eq_ncard]; omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨b₁, b₂, by simpa [Digraph.mem_outNeighborSet_iff] using hb₁,
    by simpa [Digraph.mem_outNeighborSet_iff] using hb₂, hne⟩

private theorem exists_two_inNeighbors [Fintype V] {D : Digraph V} {u : V}
    (hu : 2 ≤ D.inDegree u) : ∃ b₁ b₂ : V, D.Adj b₁ u ∧ D.Adj b₂ u ∧ b₁ ≠ b₂ :=
  exists_two_outNeighbors (D := D.reverse) (by simpa [Digraph.outDegree_reverse] using hu)

private theorem exists_outNeighbor_ne [Fintype V] {D : Digraph V} {u a : V}
    (hu : 2 ≤ D.outDegree u) : ∃ b : V, D.Adj u b ∧ b ≠ a := by
  obtain ⟨b₁, b₂, h1, h2, hne⟩ := exists_two_outNeighbors hu
  by_cases h : b₁ = a
  · exact ⟨b₂, h2, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨b₁, h1, h⟩

private theorem exists_inNeighbor_ne [Fintype V] {D : Digraph V} {u a : V}
    (hu : 2 ≤ D.inDegree u) : ∃ b : V, D.Adj b u ∧ b ≠ a :=
  exists_outNeighbor_ne (D := D.reverse) (by simpa [Digraph.outDegree_reverse] using hu)

private theorem isAcyclic_induce_of_wcc_induce {D : Digraph V} {S : Set V}
    (h : ∀ C : D.WCC, (D.induce (S ∩ C.carrier)).IsAcyclic) : (D.induce S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro ⟨x, hx⟩ hcyc
  let C : D.WCC := D.toWCC x
  have hlift : ∀ u v : S, TransGen (D.induce S).Adj u v →
      ∀ huC : u.1 ∈ C.carrier, ∃ hvC : v.1 ∈ C.carrier,
        TransGen (D.induce (S ∩ C.carrier)).Adj ⟨u.1, u.2, huC⟩ ⟨v.1, v.2, hvC⟩ := by
    intro u v huv
    induction huv with
    | @single z hadj =>
      intro huC; have hadj' : D.Adj u.1 z.1 := Digraph.induce_adj.mp hadj
      exact ⟨C.mem_carrier_of_adj_left huC hadj', TransGen.single (Digraph.induce_adj.mpr hadj')⟩
    | @tail w z _ hadj ih =>
      intro huC; obtain ⟨hwC, hwalk⟩ := ih huC
      have hadj' : D.Adj w.1 z.1 := Digraph.induce_adj.mp hadj
      exact ⟨C.mem_carrier_of_adj_left hwC hadj',
        TransGen.tail hwalk (Digraph.induce_adj.mpr hadj')⟩
  have hxC : x ∈ C.carrier := Digraph.WCC.mem_carrier_self D x
  obtain ⟨_, hwalk⟩ := hlift ⟨x, hx⟩ ⟨x, hx⟩ hcyc hxC
  exact (Digraph.isAcyclic_iff.mp (h C)) ⟨x, hx, hxC⟩ hwalk

private theorem not_same_color_of_digon {D : Digraph V} {α : Type*} {c : V → α}
    (hac : D.IsAcyclicColoring c) {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u) :
    c u ≠ c v := by
  intro hEq
  have hacyc := Digraph.isAcyclic_iff.mp ((Digraph.isAcyclicColoring_iff.mp hac) (c u))
  exact hacyc ⟨u, rfl⟩
    (TransGen.tail (TransGen.single (Digraph.induce_adj.mpr huv))
      (Digraph.induce_adj.mpr hvu : (D.induce (c ⁻¹' {c u})).Adj ⟨v, hEq.symm⟩ ⟨u, rfl⟩))

private theorem isAcyclic_induce_pair_of_not_digon {D : Digraph V} (hloop : D.IsLoopless)
    {u v : V} (hnd : D.Adj u v → ¬ D.Adj v u) : (D.induce ({u, v} : Set V)).IsAcyclic := by
  have hsing : ∀ x : V, (D.induce ({x} : Set V)).IsAcyclic := fun x => by
    rw [Digraph.isAcyclic_iff]; intro a haa
    cases haa with
    | single hadj => exact hloop.not_adj_self a.1 (Digraph.induce_adj.mp hadj)
    | @tail w _ _ hadj =>
      have h' : D.Adj w.1 a.1 := Digraph.induce_adj.mp hadj
      rw [show w.1 = x from w.2, show a.1 = x from a.2] at h'
      exact hloop.not_adj_self x h'
  by_cases huv : D.Adj u v
  · refine isAcyclic_induce_of_sink_in (v := v) (fun w hw hvw => ?_)
      (isAcyclic_induce_subset (fun x hx => hx.1.resolve_right hx.2) (hsing u))
    rcases hw with h | h
    · exact hnd huv (h ▸ hvw)
    · exact hloop.not_adj_self v (h ▸ hvw)
  · refine isAcyclic_induce_of_sink_in (v := u) (fun w hw huw => ?_)
      (isAcyclic_induce_subset (fun x hx => hx.1.resolve_left hx.2) (hsing v))
    rcases hw with h | h
    · exact hloop.not_adj_self u (h ▸ huw)
    · exact huv (h ▸ huw)

private theorem isAcyclic_wcc_of_monochromatic_part {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {α : Type*} {c : V → α} {C : D.WCC} {i : α}
    (hA : ∀ v ∈ C.carrier, v ∈ A → c v = i) (hB : ∀ v ∈ C.carrier, v ∈ B → c v ≠ i)
    (j : α) : (D.induce (c ⁻¹' {j} ∩ C.carrier)).IsAcyclic := by
  rcases eq_or_ne j i with rfl | hj
  · exact hbip.isAcyclic_induce_of_subset_left fun v ⟨hvj, hvC⟩ =>
      (hbip.mem_or_mem v).resolve_right fun hvB => hB v hvC hvB hvj
  · exact hbip.isAcyclic_induce_of_subset_right fun v ⟨hvj, hvC⟩ =>
      (hbip.mem_or_mem v).resolve_left fun hvA => hj ((hA v hvC hvA).symm.trans hvj).symm

/-! ### Section 1: Theorem 9 (`\label{teo9}`, lines 162–183) -/

private theorem exists_other_two_fin3 (i : Fin 3) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ ∧ ∀ j : Fin 3, j ≠ i → j = j₁ ∨ j = j₂ := by
  fin_cases i <;> decide

private theorem exists_bVertex_coloring_on_wcc [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hdeg : 2 ≤ D.minSemidegree) (C : D.WCC) (i : Fin 3) :
    ∃ (f : V → Fin 3) (u : V),
      u ∈ C.carrier ∧ f u = i ∧
      (∀ v ∈ C.carrier, v ∈ A → f v = i) ∧
      (∀ v ∈ C.carrier, v ∈ B → f v ≠ i) ∧
      ∀ c : V → Fin 3, (∀ v ∈ C.carrier, c v = f v) → IsBVertex D c u := by
  classical
  obtain ⟨x₀, hx₀⟩ := C.carrier_nonempty
  obtain ⟨u, huC, huA⟩ : ∃ u : V, u ∈ C.carrier ∧ u ∈ A := by
    rcases hbip.mem_or_mem x₀ with hxA | hxB
    · exact ⟨x₀, hx₀, hxA⟩
    · obtain ⟨u, _, hxu, _, _⟩ :=
        exists_two_outNeighbors (le_trans hdeg (D.minSemidegree_le_outDegree x₀))
      exact ⟨u, C.mem_carrier_of_adj_left hx₀ hxu, hbip.mem_left_of_adj_right hxB hxu⟩
  obtain ⟨b₁, b₂, hub₁, hub₂, hb₁₂⟩ :=
    exists_two_outNeighbors (le_trans hdeg (D.minSemidegree_le_outDegree u))
  obtain ⟨b₃, b₄, hb₃u, hb₄u, hb₃₄⟩ :=
    exists_two_inNeighbors (le_trans hdeg (D.minSemidegree_le_inDegree u))
  obtain ⟨j₁, j₂, hj₁i, hj₂i, _, hother⟩ := exists_other_two_fin3 i
  have hS_ex : ∃ S₁ : Set V,
      (∃ w ∈ S₁, D.Adj u w) ∧ (∃ w ∉ S₁, D.Adj u w) ∧
      (∃ w ∈ S₁, D.Adj w u) ∧ (∃ w ∉ S₁, D.Adj w u) := by
    by_cases h1 : D.Adj b₁ u
    · obtain ⟨b', hb'u, hb'ne⟩ :=
        exists_inNeighbor_ne (a := b₁) (le_trans hdeg (D.minSemidegree_le_inDegree u))
      exact ⟨{b₁}, ⟨b₁, rfl, hub₁⟩, ⟨b₂, hb₁₂.symm, hub₂⟩, ⟨b₁, rfl, h1⟩, ⟨b', hb'ne, hb'u⟩⟩
    · by_cases h2 : D.Adj b₂ u
      · obtain ⟨b', hb'u, hb'ne⟩ :=
          exists_inNeighbor_ne (a := b₂) (le_trans hdeg (D.minSemidegree_le_inDegree u))
        exact ⟨{b₂}, ⟨b₂, rfl, hub₂⟩, ⟨b₁, hb₁₂, hub₁⟩, ⟨b₂, rfl, h2⟩, ⟨b', hb'ne, hb'u⟩⟩
      · refine ⟨{b₁, b₃}, ⟨b₁, Or.inl rfl, hub₁⟩, ⟨b₂, ?_, hub₂⟩,
          ⟨b₃, Or.inr rfl, hb₃u⟩, ⟨b₄, ?_, hb₄u⟩⟩
        · rintro (rfl | rfl) <;> first | exact hb₁₂ rfl | exact h2 hb₃u
        · rintro (rfl | rfl) <;> first | exact h1 hb₄u | exact hb₃₄ rfl
  obtain ⟨S₁, ⟨w₁, hw₁S, huw₁⟩, ⟨w₂, hw₂S, huw₂⟩, ⟨z₁, hz₁S, hz₁u⟩, ⟨z₂, hz₂S, hz₂u⟩⟩ := hS_ex
  let f : V → Fin 3 := fun v => if v ∈ A then i else if v ∈ S₁ then j₁ else j₂
  refine ⟨f, u, huC, by simp [f, huA], fun v _ hvA => by simp [f, hvA], ?_, ?_⟩
  · intro v _ hvB; have hnot : v ∉ A := hbip.not_mem_left hvB
    dsimp only [f]; split_ifs <;> assumption
  · intro c hc
    have hcu : c u = i := by rw [hc u huC]; simp [f, huA]
    rw [isBVertex_iff, isBPlusVertex_iff, isBMinusVertex_iff]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases hother j (by simpa [hcu] using hj) with rfl | rfl
      · exact ⟨w₁, huw₁, by
          rw [hc w₁ (C.mem_carrier_of_adj_left huC huw₁)]
          simp [f, hbip.not_mem_left (hbip.mem_right_of_adj_left huA huw₁), hw₁S]⟩
      · exact ⟨w₂, huw₂, by
          rw [hc w₂ (C.mem_carrier_of_adj_left huC huw₂)]
          simp [f, hbip.not_mem_left (hbip.mem_right_of_adj_left huA huw₂), hw₂S]⟩
    · rcases hother j (by simpa [hcu] using hj) with rfl | rfl
      · exact ⟨z₁, hz₁u, by
          rw [hc z₁ (C.mem_carrier_of_adj_right huC hz₁u)]
          simp [f, hbip.not_mem_left (hbip.mem_right_of_adj_right huA hz₁u), hz₁S]⟩
      · exact ⟨z₂, hz₂u, by
          rw [hc z₂ (C.mem_carrier_of_adj_right huC hz₂u)]
          simp [f, hbip.not_mem_left (hbip.mem_right_of_adj_right huA hz₂u), hz₂S]⟩

private theorem color_eq_of_isBPlusVertex_in_completeSymmetricBipartite {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) {k : ℕ} (hk : 3 ≤ k) {c : V → Fin k}
    (hac : D.IsAcyclicColoring c) {C : D.WCC}
    (hcomp : IsCompleteSymmetricBipartiteOn D A B C.carrier)
    {x y : V} (hxC : x ∈ C.carrier) (hyC : y ∈ C.carrier)
    (hxp : IsBPlusVertex D c x) (hyp : IsBPlusVertex D c y) : c x = c y := by
  have hside : ∀ {P Q : Set V}, IsBipartiteWith D P Q →
      IsCompleteSymmetricBipartiteOn D P Q C.carrier →
      ∀ {u v : V}, u ∈ C.carrier → v ∈ C.carrier → u ∈ P →
      IsBPlusVertex D c u → IsBPlusVertex D c v → c u = c v := by
    intro P Q hPQ hcompPQ u v huC hvC huP hup hvp
    have hnoShared : ∀ p ∈ C.carrier ∩ P, ∀ q ∈ C.carrier ∩ Q, c p ≠ c q := fun p hp q hq => by
      obtain ⟨hpq, hqp⟩ := (isCompleteSymmetricBipartiteOn_iff.mp hcompPQ) p hp q hq
      exact not_same_color_of_digon hac hpq hqp
    have hallP : ∀ p ∈ C.carrier ∩ P, c p = c u := fun p hp => by
      by_contra hne
      obtain ⟨w, huw, hcw⟩ := (isBPlusVertex_iff.mp hup) (c p) hne
      exact hnoShared p hp w
        ⟨C.mem_carrier_of_adj_left huC huw, hPQ.mem_right_of_adj_left huP huw⟩ hcw.symm
    rcases hPQ.mem_or_mem v with hvP | hvQ
    · exact (hallP v ⟨hvC, hvP⟩).symm
    · by_contra hne
      have hlt : ({c u, c v} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
        have := Finset.card_le_two (a := c u) (b := c v)
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      obtain ⟨w, hvw, hcw⟩ := (isBPlusVertex_iff.mp hvp) j hjnot.2
      exact hjnot.1 (hcw.symm.trans (hallP w
        ⟨C.mem_carrier_of_adj_left hvC hvw, hPQ.mem_left_of_adj_right hvQ hvw⟩))
  rcases hbip.mem_or_mem x with hxA | hxB
  · exact hside hbip hcomp hxC hyC hxA hxp hyp
  · exact hside hbip.symm
      (isCompleteSymmetricBipartiteOn_iff.mpr fun b hb a ha =>
        ((isCompleteSymmetricBipartiteOn_iff.mp hcomp) a ha b hb).symm)
      hxC hyC hxB hxp hyp

private theorem exists_bPlus_in_nonComplete_wcc [Fintype V] {D : Digraph V} {P Q : Set V}
    (hPQ : IsBipartiteWith D P Q) (hdeg : 2 ≤ D.minSemidegree) {C₁ : D.WCC}
    {u v : V} (hvC : v ∈ C₁.carrier) (hvQ : v ∈ Q)
    {c : V → Fin 3} {col1 col2 : Fin 3} (hcol1 : col1 ≠ 0) (hcol2 : col2 ≠ 0) (h12 : col1 ≠ col2)
    (hcv : c v = 0)
    (hcP : ∀ x ∈ C₁.carrier, x ∈ P → x ≠ u → c x = col1)
    (hcQ : ∀ y ∈ C₁.carrier, y ∈ Q → y ≠ v → c y = col2) :
    ∃ x : V, c x = col1 ∧ IsBPlusVertex D c x := by
  obtain ⟨x, hxv, hxu⟩ := exists_inNeighbor_ne (a := u)
    (le_trans hdeg (D.minSemidegree_le_inDegree v))
  have hxC : x ∈ C₁.carrier := C₁.mem_carrier_of_adj_right hvC hxv
  have hxP : x ∈ P := hPQ.mem_left_of_adj_left hvQ hxv
  have hcx : c x = col1 := hcP x hxC hxP hxu
  obtain ⟨y, hxy, hyv⟩ := exists_outNeighbor_ne (a := v)
    (le_trans hdeg (D.minSemidegree_le_outDegree x))
  have hcy : c y = col2 :=
    hcQ y (C₁.mem_carrier_of_adj_left hxC hxy) (hPQ.mem_right_of_adj_left hxP hxy) hyv
  refine ⟨x, hcx, isBPlusVertex_iff.mpr fun col hcol => ?_⟩
  have hne : col ≠ col1 := by rwa [← hcx]
  have hcases : col = 0 ∨ col = col2 := by
    fin_cases col <;> fin_cases col1 <;> fin_cases col2 <;> simp_all
  rcases hcases with rfl | rfl
  · exact ⟨v, hxv, hcv⟩
  · exact ⟨y, hxy, hcy⟩

/-- Theorem 9 (`\label{teo9}`, lines 162–183): let `D = (A, B)` be a finite disconnected bipartite
digraph with `2 ≤ D.minSemidegree`. Then `2 < dibChromaticNumber D` if and only if either `D` has
at least `3` weak components, or `D` has exactly `2` weak components and at least one of them is
not a complete symmetric bipartite digraph. -/
theorem two_lt_dibChromaticNumber_iff_of_disconnected [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hdeg : 2 ≤ D.minSemidegree)
    (hdisc : ¬ D.toSimpleGraphInclusive.Preconnected) :
    2 < dibChromaticNumber D ↔
      3 ≤ Nat.card D.WCC ∨
        (Nat.card D.WCC = 2 ∧ ∃ C : D.WCC, ¬ IsCompleteSymmetricBipartiteOn D A B C.carrier) := by
  classical
  have _ : Finite D.WCC := Finite.of_surjective D.toWCC D.toWCC_surjective
  have := Fintype.ofFinite D.WCC
  have h2wcc : 2 ≤ Nat.card D.WCC := two_le_card_wcc_of_not_preconnected hdeg hdisc
  constructor
  · intro hgt
    by_cases h3 : 3 ≤ Nat.card D.WCC
    · exact Or.inl h3
    · refine Or.inr ⟨by omega, ?_⟩
      by_contra hall; push Not at hall
      obtain ⟨c, hcab⟩ := acyclicBColorable_iff.mp
        (acyclicBColorable_dibChromaticNumber hbip.isLoopless)
      obtain ⟨hac, hbc⟩ := isAcyclicBColoring_iff.mp hcab
      choose bp hbp_col hbp_plus using fun i : Fin (dibChromaticNumber D) =>
        (isBColoring_iff.mp hbc i).1
      have hinj : Function.Injective (fun i : Fin (dibChromaticNumber D) => D.toWCC (bp i)) := by
        intro i₁ i₂ hEq
        have hcol := color_eq_of_isBPlusVertex_in_completeSymmetricBipartite hbip hgt hac
          (hall (D.toWCC (bp i₁))) (Digraph.WCC.mem_carrier_self D (bp i₁))
          (Digraph.WCC.mem_carrier.mpr hEq.symm) (hbp_plus i₁) (hbp_plus i₂)
        rwa [hbp_col i₁, hbp_col i₂] at hcol
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle; omega
  · rintro (h3 | ⟨h2, C₁, hnc⟩)
    · have hcard3 : 3 ≤ Fintype.card D.WCC := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨e⟩ := Fintype.truncEquivFin D.WCC
      let comp : Fin 3 → D.WCC := fun i => e.symm ⟨i.1, by omega⟩
      choose f u huC hucol hfA hfB hb using fun i : Fin 3 =>
        exists_bVertex_coloring_on_wcc hbip hdeg (comp i) i
      let c : V → Fin 3 := fun v =>
        if h : (e (D.toWCC v)).1 < 3 then f ⟨(e (D.toWCC v)).1, h⟩ v
        else if v ∈ A then 0 else 1
      have hci : ∀ (i : Fin 3), ∀ v ∈ (comp i).carrier, c v = f i v := fun i v hv => by
        have hW : e (D.toWCC v) = ⟨i.1, by omega⟩ := by
          rw [Digraph.WCC.mem_carrier.mp hv]; simp [comp]
        have hlt : (e (D.toWCC v)).1 < 3 := by rw [hW]; exact i.2
        simp only [c, dite_eq_left hlt]; congr 1; exact Fin.ext (by simp [hW])
      have hac : D.IsAcyclicColoring c := by
        rw [Digraph.isAcyclicColoring_iff]; intro j
        refine isAcyclic_induce_of_wcc_induce fun C => ?_
        by_cases hlt : (e C).1 < 3
        · let i : Fin 3 := ⟨(e C).1, hlt⟩
          have hCi : C = comp i := by apply e.injective; simp [comp, i]
          rw [hCi]
          exact isAcyclic_wcc_of_monochromatic_part hbip
            (fun v hv hvA => by rw [hci i v hv]; exact hfA i v hv hvA)
            (fun v hv hvB => by rw [hci i v hv]; exact hfB i v hv hvB) j
        · exact isAcyclic_wcc_of_monochromatic_part hbip (i := 0)
            (fun v hv hvA => by
              have hW : D.toWCC v = C := Digraph.WCC.mem_carrier.mp hv
              simp [c, hW, hlt, hvA])
            (fun v hv hvB => by
              have hW : D.toWCC v = C := Digraph.WCC.mem_carrier.mp hv
              simp [c, hW, hlt, hbip.not_mem_left hvB]) j
      have hbc : IsBColoring D c := isBColoring_iff.mpr fun i =>
        ⟨⟨u i, by rw [hci i (u i) (huC i), hucol i], (isBVertex_iff.mp (hb i c (hci i))).1⟩,
          ⟨u i, by rw [hci i (u i) (huC i), hucol i], (isBVertex_iff.mp (hb i c (hci i))).2⟩⟩
      exact lt_of_lt_of_le (by decide : 2 < 3)
        (le_dibChromaticNumber_of_acyclicBColorable
          (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hac, hbc⟩⟩))
    · have hcard2 : Fintype.card D.WCC = 2 := by rwa [← Nat.card_eq_fintype_card]
      have _ : Nontrivial D.WCC := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨C₂, hC₂ne⟩ := exists_ne C₁
      have hC_or : ∀ C : D.WCC, C = C₁ ∨ C = C₂ := fun C => by
        by_contra h; push Not at h
        have hsub : ({C, C₁, C₂} : Finset D.WCC).card ≤ Fintype.card D.WCC := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hC₂ne.symm] at hsub
        omega
      rw [isCompleteSymmetricBipartiteOn_iff] at hnc; push Not at hnc
      obtain ⟨u, ⟨huC₁, huA⟩, v, ⟨hvC₁, hvB⟩, hnd⟩ := hnc
      obtain ⟨f₂, u₂, hu₂C, hu₂col, hf₂A, hf₂B, hb₂⟩ :=
        exists_bVertex_coloring_on_wcc hbip hdeg C₂ 0
      let c : V → Fin 3 := fun x =>
        if D.toWCC x = C₁ then if x = u ∨ x = v then 0 else if x ∈ A then 1 else 2 else f₂ x
      have hc₂ : ∀ x ∈ C₂.carrier, c x = f₂ x := fun x hx => by
        simp [c, Digraph.WCC.mem_carrier.mp hx, hC₂ne]
      have hcu : c u = 0 := by simp [c, Digraph.WCC.mem_carrier.mp huC₁]
      have hcv : c v = 0 := by simp [c, Digraph.WCC.mem_carrier.mp hvC₁]
      have hcA : ∀ x ∈ C₁.carrier, x ∈ A → x ≠ u → c x = 1 := fun x hxC hxA hxu => by
        have hxv : x ≠ v := fun h => hbip.not_mem_right hxA (h ▸ hvB)
        simp [c, Digraph.WCC.mem_carrier.mp hxC, hxu, hxv, hxA]
      have hcB : ∀ x ∈ C₁.carrier, x ∈ B → x ≠ v → c x = 2 := fun x hxC hxB hxv => by
        have hxu : x ≠ u := fun h => hbip.not_mem_left hxB (h ▸ huA)
        simp [c, Digraph.WCC.mem_carrier.mp hxC, hxu, hxv, hbip.not_mem_left hxB]
      have hac : D.IsAcyclicColoring c := by
        rw [Digraph.isAcyclicColoring_iff]; intro j
        refine isAcyclic_induce_of_wcc_induce fun C => ?_
        rcases hC_or C with hC | hC
        · rw [hC]; fin_cases j
          · refine isAcyclic_induce_subset ?_
              (isAcyclic_induce_pair_of_not_digon hbip.isLoopless hnd)
            intro x ⟨hx0, hxC⟩
            have hW : D.toWCC x = C₁ := Digraph.WCC.mem_carrier.mp hxC
            have hx0' : c x = 0 := hx0
            by_contra hnot
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            simp only [c, hW, ↓reduceIte, hnot.1, hnot.2, or_self] at hx0'
            split_ifs at hx0' <;> simp at hx0'
          · refine hbip.isAcyclic_induce_of_subset_left fun x ⟨hx1, hxC⟩ => ?_
            have hW : D.toWCC x = C₁ := Digraph.WCC.mem_carrier.mp hxC
            have hx1' : c x = 1 := hx1; simp only [c, hW, ↓reduceIte] at hx1'
            split_ifs at hx1' with _ h2 <;> first | exact h2 | simp at hx1'
          · refine hbip.isAcyclic_induce_of_subset_right fun x ⟨hx2, hxC⟩ => ?_
            have hW : D.toWCC x = C₁ := Digraph.WCC.mem_carrier.mp hxC
            have hx2' : c x = 2 := hx2; simp only [c, hW, ↓reduceIte] at hx2'
            split_ifs at hx2' with _ h2 <;>
              first | exact (hbip.mem_or_mem x).resolve_left h2 | simp at hx2'
        · rw [hC]
          exact isAcyclic_wcc_of_monochromatic_part hbip
            (fun x hx hxA => by rw [hc₂ x hx]; exact hf₂A x hx hxA)
            (fun x hx hxB => by rw [hc₂ x hx]; exact hf₂B x hx hxB) j
      have hC₁_rev : (D.wccReverseEquiv.symm C₁).carrier = C₁.carrier := by
        simpa using (D.carrier_wccReverseEquiv (D.wccReverseEquiv.symm C₁)).symm
      have hdeg_rev : 2 ≤ D.reverse.minSemidegree := by rwa [Digraph.minSemidegree_reverse]
      have hbc : IsBColoring D c := isBColoring_iff.mpr fun j => by
        fin_cases j
        · exact ⟨⟨u₂, by rw [hc₂ u₂ hu₂C, hu₂col]; rfl, (isBVertex_iff.mp (hb₂ c hc₂)).1⟩,
            ⟨u₂, by rw [hc₂ u₂ hu₂C, hu₂col]; rfl, (isBVertex_iff.mp (hb₂ c hc₂)).2⟩⟩
        · refine ⟨exists_bPlus_in_nonComplete_wcc hbip hdeg hvC₁ hvB
              (by decide) (by decide) (by decide) hcv hcA hcB, ?_⟩
          obtain ⟨y, hcy, hyp⟩ := exists_bPlus_in_nonComplete_wcc (D := D.reverse) hbip.reverse
            hdeg_rev (C₁ := D.wccReverseEquiv.symm C₁) (hC₁_rev.symm ▸ hvC₁) hvB
            (by decide) (by decide) (by decide) hcv
            (fun x hx => hcA x (hC₁_rev ▸ hx)) (fun y hy => hcB y (hC₁_rev ▸ hy))
          exact ⟨y, hcy, isBPlusVertex_reverse_iff.mp hyp⟩
        · refine ⟨exists_bPlus_in_nonComplete_wcc hbip.symm hdeg huC₁ huA
              (by decide) (by decide) (by decide) hcu hcB hcA, ?_⟩
          obtain ⟨y, hcy, hyp⟩ := exists_bPlus_in_nonComplete_wcc (D := D.reverse)
            hbip.reverse.symm hdeg_rev (C₁ := D.wccReverseEquiv.symm C₁) (hC₁_rev.symm ▸ huC₁) huA
            (by decide) (by decide) (by decide) hcu
            (fun x hx => hcB x (hC₁_rev ▸ hx)) (fun y hy => hcA y (hC₁_rev ▸ hy))
          exact ⟨y, hcy, isBPlusVertex_reverse_iff.mp hyp⟩
      exact lt_of_lt_of_le (by decide : 2 < 3)
        (le_dibChromaticNumber_of_acyclicBColorable
          (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hac, hbc⟩⟩))

/-! ### Section 2: Theorem 10 (`\label{teo10}`, lines 187–209) -/

/-- Theorem 10, Part 1 (`\label{teo10}`, lines 187–199): if `D = (A, B)` is a finite weakly
connected bipartite digraph with `2 ≤ D.minSemidegree` and `2 < dibChromaticNumber D`, then
either `A ⊆ ⋃ v ∈ B, unionNonNeighborSet D v` or `B ⊆ ⋃ v ∈ A, unionNonNeighborSet D v`. -/
theorem unionNonNeighborSet_cover_of_two_lt_dibChromaticNumber [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B)
    (_hconn : D.toSimpleGraphInclusive.Preconnected) (_hdeg : 2 ≤ D.minSemidegree)
    (hgt : 2 < dibChromaticNumber D) :
    A ⊆ ⋃ v ∈ B, unionNonNeighborSet D v ∨ B ⊆ ⋃ v ∈ A, unionNonNeighborSet D v := by
  obtain ⟨c, hcab⟩ := acyclicBColorable_iff.mp
    (acyclicBColorable_dibChromaticNumber hbip.isLoopless)
  obtain ⟨hac, hbc⟩ := isAcyclicBColoring_iff.mp hcab
  have hcover : ∀ {P Q : Set V}, IsBipartiteWith D P Q → c '' P = Set.univ →
      Q ⊆ ⋃ v ∈ P, unionNonNeighborSet D v := by
    intro P Q hPQ hP w hwQ
    obtain ⟨v, hvP, hcv⟩ : c w ∈ c '' P := by rw [hP]; trivial
    refine Set.mem_iUnion₂.mpr ⟨v, hvP, mem_unionNonNeighborSet.mpr ⟨?_,
      fun h => hPQ.not_mem_right hvP (h ▸ hwQ)⟩⟩
    by_contra hboth; push Not at hboth
    exact not_same_color_of_digon hac hboth.1 hboth.2 hcv
  rcases exists_all_colors_and_pred_colors_of_isBColoring hbip hgt hbc with ⟨hA, _⟩ | ⟨hB, _⟩
  · exact Or.inr (hcover hbip hA)
  · exact Or.inl (hcover hbip.symm hB)

/-! #### Theorem 10, Part 2 Counterexample -/

/-- Bipartition part `A = {0, 1, 4, 5}` of `teo10Counterexample`. -/
def teo10A : Set (Fin 8) := {0, 1, 4, 5}

/-- Definitional unfolding of `teo10A`. -/
lemma teo10A_def : teo10A = ({0, 1, 4, 5} : Set (Fin 8)) := by rfl

/-- Bipartition part `B = {2, 3, 6, 7}` of `teo10Counterexample`. -/
def teo10B : Set (Fin 8) := {2, 3, 6, 7}

/-- Definitional unfolding of `teo10B`. -/
lemma teo10B_def : teo10B = ({2, 3, 6, 7} : Set (Fin 8)) := by rfl

/-- An 8-vertex strongly connected bipartite digraph consisting of two complete symmetric `K_{2,2}`
copies (`{0,1} ↔ {2,3}` and `{4,5} ↔ {6,7}`) joined by the two arcs `0 → 6` and `4 → 2`. It
satisfies all hypotheses of Theorem 10, Part 2 yet has
`dibChromaticNumber = 2`. -/
def teo10Counterexample : Digraph (Fin 8) :=
  ⟨fun u v =>
    ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1)) ∨
    ((u = 4 ∨ u = 5) ∧ (v = 6 ∨ v = 7)) ∨ ((u = 6 ∨ u = 7) ∧ (v = 4 ∨ v = 5)) ∨
    (u = 0 ∧ v = 6) ∨ (u = 4 ∧ v = 2)⟩

/-- Definitional unfolding of `teo10Counterexample`. -/
lemma teo10Counterexample_def :
    teo10Counterexample =
      ⟨fun u v =>
        ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1)) ∨
        ((u = 4 ∨ u = 5) ∧ (v = 6 ∨ v = 7)) ∨ ((u = 6 ∨ u = 7) ∧ (v = 4 ∨ v = 5)) ∨
        (u = 0 ∧ v = 6) ∨ (u = 4 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization of `teo10Counterexample`. -/
@[simp]
theorem teo10Counterexample_adj (u v : Fin 8) :
    teo10Counterexample.Adj u v ↔
      ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1)) ∨
      ((u = 4 ∨ u = 5) ∧ (v = 6 ∨ v = 7)) ∨ ((u = 6 ∨ u = 7) ∧ (v = 4 ∨ v = 5)) ∨
      (u = 0 ∧ v = 6) ∨ (u = 4 ∧ v = 2) := by rfl

private instance instDecidableRelTeo10 : DecidableRel teo10Counterexample.Adj := fun u v =>
  decidable_of_iff _ (teo10Counterexample_adj u v).symm

private theorem isBipartiteWith_teo10Counterexample :
    IsBipartiteWith teo10Counterexample teo10A teo10B where
  disjoint := Set.disjoint_left.mpr fun x hxA hxB => by
    fin_cases x <;> simp [teo10A, teo10B] at hxA hxB
  union_eq := by ext x; fin_cases x <;> simp [teo10A, teo10B]
  adj_mem u v huv := by fin_cases u <;> fin_cases v <;> simp [teo10A, teo10B] at huv ⊢

private theorem isStronglyConnected_teo10Counterexample :
    teo10Counterexample.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have s1 : ∀ a b : Fin 8, teo10Counterexample.Adj a b →
      ReflTransGen teo10Counterexample.Adj a b := fun _ _ h => ReflTransGen.single h
  have hfrom0 : ∀ v : Fin 8, ReflTransGen teo10Counterexample.Adj 0 v := fun v => by
    fin_cases v
    · exact ReflTransGen.refl
    · exact (s1 0 2 (by decide)).trans (s1 2 1 (by decide))
    · exact s1 0 2 (by decide)
    · exact s1 0 3 (by decide)
    · exact (s1 0 6 (by decide)).trans (s1 6 4 (by decide))
    · exact (s1 0 6 (by decide)).trans (s1 6 5 (by decide))
    · exact s1 0 6 (by decide)
    · exact ((s1 0 6 (by decide)).trans (s1 6 4 (by decide))).trans (s1 4 7 (by decide))
  have hto0 : ∀ u : Fin 8, ReflTransGen teo10Counterexample.Adj u 0 := fun u => by
    fin_cases u
    · exact ReflTransGen.refl
    · exact (s1 1 2 (by decide)).trans (s1 2 0 (by decide))
    · exact s1 2 0 (by decide)
    · exact s1 3 0 (by decide)
    · exact (s1 4 2 (by decide)).trans (s1 2 0 (by decide))
    · exact ((s1 5 6 (by decide)).trans (s1 6 4 (by decide))).trans
        ((s1 4 2 (by decide)).trans (s1 2 0 (by decide)))
    · exact ((s1 6 4 (by decide)).trans (s1 4 2 (by decide))).trans (s1 2 0 (by decide))
    · exact ((s1 7 4 (by decide)).trans (s1 4 2 (by decide))).trans (s1 2 0 (by decide))
  exact fun u v => (hto0 u).trans (hfrom0 v)

private theorem minSemidegree_teo10Counterexample : teo10Counterexample.minSemidegree = 2 := by
  have hge : 2 ≤ teo10Counterexample.minSemidegree := by
    rw [Digraph.le_minSemidegree_iff]
    intro v; rw [outDegree_eq_card_filter, inDegree_eq_card_filter]; fin_cases v <;> decide
  have hle : teo10Counterexample.minSemidegree ≤ 2 := by
    have h1 := teo10Counterexample.minSemidegree_le_outDegree 1
    rw [outDegree_eq_card_filter] at h1; exact le_trans h1 (by decide)
  omega

private theorem teo10_not_acyclicBColorable_three :
    ¬ AcyclicBColorable teo10Counterexample 3 := by
  intro hab
  obtain ⟨c, hcab⟩ := acyclicBColorable_iff.mp hab
  obtain ⟨hac, hbc⟩ := isAcyclicBColoring_iff.mp hcab
  have hbc' := isBColoring_iff.mp hbc
  have hdig : ∀ u v : Fin 8, teo10Counterexample.Adj u v → teo10Counterexample.Adj v u →
      c u ≠ c v := fun _ _ h1 h2 => not_same_color_of_digon hac h1 h2
  have hpair : ∀ a b d e : Fin 3, a ≠ d → a ≠ e → b ≠ d → b ≠ e → a = b ∨ d = e := by decide
  have hex3 : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by decide
  have hno_bp : ∀ u a b : Fin 8, (∀ w, teo10Counterexample.Adj u w → w = a ∨ w = b) →
      c a = c b → ¬ IsBPlusVertex teo10Counterexample c u := fun u a b hnb heq hup => by
    obtain ⟨j, hju, hja⟩ := hex3 (c u) (c a)
    obtain ⟨w, huw, hcw⟩ := (isBPlusVertex_iff.mp hup) j hju
    rcases hnb w huw with rfl | rfl
    · exact hja hcw.symm
    · exact hja (hcw.symm.trans heq.symm)
  have hno_bm : ∀ v a b : Fin 8, (∀ w, teo10Counterexample.Adj w v → w = a ∨ w = b) →
      c a = c b → ¬ IsBMinusVertex teo10Counterexample c v := fun v a b hnb heq hvm => by
    obtain ⟨j, hjv, hja⟩ := hex3 (c v) (c a)
    obtain ⟨w, hwv, hcw⟩ := (isBMinusVertex_iff.mp hvm) j hjv
    rcases hnb w hwv with rfl | rfl
    · exact hja hcw.symm
    · exact hja (hcw.symm.trans heq.symm)
  have hno_bp_two : ∀ a b : Fin 3,
      (∀ u : Fin 8, IsBPlusVertex teo10Counterexample c u → c u = a ∨ c u = b) → False := by
    intro a b hall; obtain ⟨j, hja, hjb⟩ := hex3 a b; obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc' j
    rcases hall x hxp with h | h <;> exact absurd (hcx.symm.trans h) (by assumption)
  have hno_bm_two : ∀ a b : Fin 3,
      (∀ v : Fin 8, IsBMinusVertex teo10Counterexample c v → c v = a ∨ c v = b) → False := by
    intro a b hall; obtain ⟨j, hja, hjb⟩ := hex3 a b; obtain ⟨_, ⟨y, hcy, hym⟩⟩ := hbc' j
    rcases hall y hym with h | h <;> exact absurd (hcy.symm.trans h) (by assumption)
  have h02 := hdig 0 2 (by decide) (by decide)
  have h46 := hdig 4 6 (by decide) (by decide)
  rcases hpair (c 0) (c 1) (c 2) (c 3) h02 (hdig 0 3 (by decide) (by decide))
      (hdig 1 2 (by decide) (by decide)) (hdig 1 3 (by decide) (by decide)) with h01 | h23 <;>
    rcases hpair (c 4) (c 5) (c 6) (c 7) h46 (hdig 4 7 (by decide) (by decide))
      (hdig 5 6 (by decide) (by decide)) (hdig 5 7 (by decide) (by decide)) with h45 | h67
  · refine hno_bp_two (c 0) (c 4) fun x hxp => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inl h01.symm
      · exact False.elim (hno_bp 2 0 1 (by decide) h01 hxp)
      · exact False.elim (hno_bp 3 0 1 (by decide) h01 hxp)
      · exact Or.inr rfl
      · exact Or.inr h45.symm
      · exact False.elim (hno_bp 6 4 5 (by decide) h45 hxp)
      · exact False.elim (hno_bp 7 4 5 (by decide) h45 hxp)
  · have hset : ∀ x : Fin 8, IsBPlusVertex teo10Counterexample c x →
        c x = c 0 ∨ c x = c 6 ∨ x = 4 := fun x hxp => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inl h01.symm
      · exact False.elim (hno_bp 2 0 1 (by decide) h01 hxp)
      · exact False.elim (hno_bp 3 0 1 (by decide) h01 hxp)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hno_bp 5 6 7 (by decide) h67 hxp)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl h67.symm)
    have h06 : c 0 ≠ c 6 := fun hEq => hno_bp_two (c 0) (c 4) fun x hxp => by
      rcases hset x hxp with h | h | rfl
      · exact Or.inl h
      · exact Or.inl (h.trans hEq.symm)
      · exact Or.inr rfl
    obtain ⟨j, hj0, hj6⟩ := hex3 (c 0) (c 6)
    obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc' j
    have hx4 : x = 4 := by
      rcases hset x hxp with h | h | rfl
      · exact False.elim (hj0 (hcx.symm.trans h))
      · exact False.elim (hj6 (hcx.symm.trans h))
      · rfl
    subst hx4
    obtain ⟨w, h4w, hcw⟩ := (isBPlusVertex_iff.mp hxp) (c 0) (by rw [hcx]; exact hj0.symm)
    fin_cases w <;> simp at h4w
    · exact h02 hcw.symm
    · exact h06 hcw.symm
    · exact h06 (h67.trans hcw).symm
  · have hset : ∀ x : Fin 8, IsBPlusVertex teo10Counterexample c x →
        c x = c 2 ∨ c x = c 4 ∨ x = 0 := fun x hxp => by
      fin_cases x
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hno_bp 1 2 3 (by decide) h23 hxp)
      · exact Or.inl rfl
      · exact Or.inl h23.symm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl h45.symm)
      · exact False.elim (hno_bp 6 4 5 (by decide) h45 hxp)
      · exact False.elim (hno_bp 7 4 5 (by decide) h45 hxp)
    have h24 : c 2 ≠ c 4 := fun hEq => hno_bp_two (c 0) (c 4) fun x hxp => by
      rcases hset x hxp with h | h | rfl
      · exact Or.inr (h.trans hEq)
      · exact Or.inr h
      · exact Or.inl rfl
    obtain ⟨j, hj2, hj4⟩ := hex3 (c 2) (c 4)
    obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc' j
    have hx0 : x = 0 := by
      rcases hset x hxp with h | h | rfl
      · exact False.elim (hj2 (hcx.symm.trans h))
      · exact False.elim (hj4 (hcx.symm.trans h))
      · rfl
    subst hx0
    obtain ⟨w, h0w, hcw⟩ := (isBPlusVertex_iff.mp hxp) (c 4) (by rw [hcx]; exact hj4.symm)
    fin_cases w <;> simp at h0w
    · exact h24 hcw
    · exact h24 (h23.trans hcw)
    · exact h46 hcw.symm
  · refine hno_bm_two (c 2) (c 6) fun y hym => by
      fin_cases y
      · exact False.elim (hno_bm 0 2 3 (by decide) h23 hym)
      · exact False.elim (hno_bm 1 2 3 (by decide) h23 hym)
      · exact Or.inl rfl
      · exact Or.inl h23.symm
      · exact False.elim (hno_bm 4 6 7 (by decide) h67 hym)
      · exact False.elim (hno_bm 5 6 7 (by decide) h67 hym)
      · exact Or.inr rfl
      · exact Or.inr h67.symm

private theorem dibChromaticNumber_teo10Counterexample :
    dibChromaticNumber teo10Counterexample = 2 := by
  have hge : 2 ≤ dibChromaticNumber teo10Counterexample :=
    two_le_dibChromaticNumber_of_two_le_minSemidegree isBipartiteWith_teo10Counterexample
      (by rw [minSemidegree_teo10Counterexample])
  have hle : dibChromaticNumber teo10Counterexample ≤ 2 := by
    refine dibChromaticNumber_le_of_forall fun k hk => ?_
    by_contra hgt
    have hk4 : k ≤ 4 := le_trans (le_dibChromaticNumber_of_acyclicBColorable hk)
      (dibChromaticNumber_le_of_forall_outDegree_le fun v => by
        rw [outDegree_eq_card_filter]; fin_cases v <;> decide)
    rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hlt
    · exact teo10_not_acyclicBColorable_three hk
    · have hk_eq : k = 4 := by omega
      subst hk_eq
      obtain ⟨c, hcab⟩ := acyclicBColorable_iff.mp hk
      obtain ⟨_, hbc⟩ := isAcyclicBColoring_iff.mp hcab
      choose bp hbp_col hbp_plus using fun i : Fin 4 => (isBColoring_iff.mp hbc i).1
      have hmem : ∀ i : Fin 4, bp i ∈ ({0, 4} : Finset (Fin 8)) := fun i => by
        have h3 : 3 ≤ teo10Counterexample.outDegree (bp i) := (hbp_plus i).pred_le_outDegree
        rw [outDegree_eq_card_filter] at h3; generalize bp i = v at h3 ⊢
        fin_cases v <;> first | decide | exact absurd h3 (by decide)
      have hinj : Function.Injective bp := fun i j hEq => by
        have := congrArg c hEq; rwa [hbp_col i, hbp_col j] at this
      have hcard := Finset.card_le_card (s := Finset.univ.image bp)
        (t := ({0, 4} : Finset (Fin 8))) fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      exact absurd hcard (by decide)
  omega

/-- Full verification that `teo10Counterexample` satisfies every standing and local hypothesis of
Theorem 10, Part 2 (`\label{teo10}`, lines 187–194) — including strong connectivity and both
intersection-non-neighborhood cover inclusions — yet has `dibChromaticNumber = 2`. -/
theorem teo10Counterexample_disproves_literal_part2 :
    IsBipartiteWith teo10Counterexample teo10A teo10B ∧
    teo10Counterexample.IsStronglyConnected ∧
    teo10Counterexample.toSimpleGraphInclusive.Preconnected ∧
    teo10Counterexample.minSemidegree = 2 ∧
    (teo10A ⊆ ⋃ v ∈ teo10B, interNonNeighborSet teo10Counterexample v) ∧
    (teo10B ⊆ ⋃ v ∈ teo10A, interNonNeighborSet teo10Counterexample v) ∧
    dibChromaticNumber teo10Counterexample = 2 ∧
    ¬ (2 < dibChromaticNumber teo10Counterexample) := by
  refine ⟨isBipartiteWith_teo10Counterexample, isStronglyConnected_teo10Counterexample,
    isStronglyConnected_teo10Counterexample.preconnected, minSemidegree_teo10Counterexample,
    ?_, ?_, dibChromaticNumber_teo10Counterexample,
    by rw [dibChromaticNumber_teo10Counterexample]; decide⟩
  · intro u hu; fin_cases u <;> simp [teo10A] at hu <;>
      first
      | exact Set.mem_iUnion₂.mpr ⟨7, by simp [teo10B], by rw [mem_interNonNeighborSet]; decide⟩
      | exact Set.mem_iUnion₂.mpr ⟨3, by simp [teo10B], by rw [mem_interNonNeighborSet]; decide⟩
  · intro u hu; fin_cases u <;> simp [teo10B] at hu <;>
      first
      | exact Set.mem_iUnion₂.mpr ⟨5, by simp [teo10A], by rw [mem_interNonNeighborSet]; decide⟩
      | exact Set.mem_iUnion₂.mpr ⟨1, by simp [teo10A], by rw [mem_interNonNeighborSet]; decide⟩

/-- Refutation of the literal universally quantified statement of Theorem 10, Part 2
(`\label{teo10}`, lines 187–194) on `Fin 8`. -/
theorem not_literal_teo10_part2 :
    ¬ (∀ (D : Digraph (Fin 8)) (A B : Set (Fin 8)),
      IsBipartiteWith D A B →
      D.toSimpleGraphInclusive.Preconnected →
      2 ≤ D.minSemidegree →
      (A ⊆ ⋃ v ∈ B, interNonNeighborSet D v ∨ B ⊆ ⋃ v ∈ A, interNonNeighborSet D v) →
      2 < dibChromaticNumber D) := by
  intro h
  obtain ⟨hbip, _, hconn, hdeg, hcovA, _, _, hnot⟩ := teo10Counterexample_disproves_literal_part2
  exact hnot (h teo10Counterexample teo10A teo10B hbip hconn (by omega) (Or.inl hcovA))

/-! #### Theorem 10, Part 2 Sharp Repair -/

private theorem no_mixed_class_of_acyclic_two_coloring_of_strict_preconnected {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B)
    (hstrict : D.toSimpleGraphStrict.Preconnected)
    {c : V → Fin 2} (hac : D.IsAcyclicColoring c) (i : Fin 2) :
    ¬ ((∃ a ∈ A, c a = i) ∧ (∃ b ∈ B, c b = i)) := by
  classical
  let g : V → Bool := fun v => xor (decide (c v = 0)) (decide (v ∈ A))
  have hstep : ∀ ⦃u v : V⦄, D.toSimpleGraphStrict.Adj u v → g u = g v := by
    intro u v huv
    have hcne : c u ≠ c v := not_same_color_of_digon hac huv.2.1 huv.2.2
    have hflip_c : decide (c u = 0) = !decide (c v = 0) := by
      generalize c u = x at hcne ⊢; generalize c v = y at hcne ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    have hflip_A : decide (u ∈ A) = !decide (v ∈ A) := by
      rcases hbip.adj_mem huv.2.1 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · simp [huA, hbip.not_mem_left hvB]
      · simp [hvA, hbip.not_mem_left huB]
    change xor (decide (c u = 0)) (decide (u ∈ A)) = xor (decide (c v = 0)) (decide (v ∈ A))
    rw [hflip_c, hflip_A]; cases decide (c v = 0) <;> cases decide (v ∈ A) <;> rfl
  have hwalk : ∀ ⦃u v : V⦄, D.toSimpleGraphStrict.Walk u v → g u = g v := fun _ _ p => by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  rintro ⟨⟨a, haA, hca⟩, ⟨b, hbB, hcb⟩⟩
  obtain ⟨p⟩ := hstrict a b
  have hgab : g a = g b := hwalk p
  have hca_eq : decide (c a = 0) = decide (c b = 0) := by rw [hca, hcb]
  simp only [g, hca_eq, decide_eq_true haA, decide_eq_false (hbip.not_mem_left hbB)] at hgab
  cases decide (c b = 0) <;> simp at hgab

private theorem exists_greedy_interNonNeighbor_partition [DecidableEq V] {D : Digraph V} :
    ∀ (n : ℕ) (R U : Finset V), R.card = n →
      (∀ w ∈ R, ∃ v ∈ U, w ∈ interNonNeighborSet D v) →
      ∃ (t : ℕ) (f : Fin t → V) (g : Fin t → Finset V),
        (∀ i, f i ∈ U) ∧ Function.Injective f ∧ (∀ i, (g i).Nonempty) ∧ (∀ i, g i ⊆ R) ∧
        (∀ i, ∀ w ∈ g i, w ∈ interNonNeighborSet D (f i)) ∧
        Pairwise (fun i j : Fin t => Disjoint (g i) (g j)) ∧
        Finset.univ.biUnion g = R := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R U hcard hinv
    rcases R.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀R⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp⟩
    · obtain ⟨v₀, hv₀U, hw₀v₀⟩ := hinv w₀ hw₀R
      let S₀ : Finset V := R.filter fun w => w ∈ interNonNeighborSet D v₀
      have hw₀S₀ : w₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hw₀R, hw₀v₀⟩
      have hS₀sub : S₀ ⊆ R := Finset.filter_subset _ R
      have hlt : (R \ S₀).card < n := by
        rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hS₀sub ⟨w₀, hw₀S₀⟩)
      have hinv' : ∀ w ∈ R \ S₀, ∃ v ∈ U.erase v₀, w ∈ interNonNeighborSet D v := fun w hw => by
        obtain ⟨hwR, hwS₀⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨v, hvU, hwv⟩ := hinv w hwR
        exact ⟨v, Finset.mem_erase.mpr
          ⟨fun hEq => hwS₀ (Finset.mem_filter.mpr ⟨hwR, hEq ▸ hwv⟩), hvU⟩, hwv⟩
      obtain ⟨t', f', g', hf'U, hf'inj, hg'ne, hg'sub, hg'nn, hg'disj, hg'bi⟩ :=
        ih (R \ S₀).card hlt (R \ S₀) (U.erase v₀) rfl hinv'
      refine ⟨t' + 1, Fin.cons v₀ f', Fin.cons S₀ g',
        fun i => Fin.cases hv₀U (fun j => Finset.mem_of_mem_erase (hf'U j)) i, ?_,
        fun i => Fin.cases ⟨w₀, hw₀S₀⟩ hg'ne i,
        fun i => Fin.cases hS₀sub (fun j => (hg'sub j).trans Finset.sdiff_subset) i,
        fun i => Fin.cases (fun w hw => (Finset.mem_filter.mp hw).2) hg'nn i, ?_, ?_⟩
      · intro i j
        refine Fin.cases (Fin.cases (fun _ => rfl) (fun j' h =>
          False.elim ((Finset.mem_erase.mp (hf'U j')).1 h.symm)) j) (fun i' =>
          Fin.cases (fun h => False.elim ((Finset.mem_erase.mp (hf'U i')).1 h))
            (fun j' h => congrArg Fin.succ (hf'inj h)) j) i
      · intro i j
        refine Fin.cases (Fin.cases (fun h => False.elim (h rfl)) (fun j' _ =>
          Finset.disjoint_of_subset_right (hg'sub j') Finset.sdiff_disjoint.symm) j) (fun i' =>
          Fin.cases (fun _ => Finset.disjoint_of_subset_left (hg'sub i') Finset.sdiff_disjoint)
            (fun j' h => hg'disj fun hEq => h (congrArg Fin.succ hEq)) j) i
      · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ => Fin.cases (fun h => hS₀sub h)
          (fun j h => Finset.sdiff_subset (hg'sub j h)) i hi, fun hxR => ?_⟩
        by_cases hxS₀ : x ∈ S₀
        · exact ⟨0, hxS₀⟩
        · have hxR' : x ∈ R \ S₀ := Finset.mem_sdiff.mpr ⟨hxR, hxS₀⟩
          rw [← hg'bi, Finset.mem_biUnion] at hxR'
          obtain ⟨j, _, hxj⟩ := hxR'; exact ⟨j.succ, hxj⟩

private theorem two_lt_dibChromaticNumber_of_many_mixed_classes [Finite V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B)
    (hstrict : D.toSimpleGraphStrict.Preconnected) :
    ∀ k : ℕ, 3 ≤ k →
      ∀ c : V → Fin k, D.IsAcyclicColoring c →
        k - 1 ≤ {i : Fin k | (∃ a ∈ A, c a = i) ∧ (∃ b ∈ B, c b = i)}.ncard →
        2 < dibChromaticNumber D := by
  classical
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro h3 c hac hmixed
    by_cases hbc : IsBColoring D c
    · exact lt_of_lt_of_le (by omega : 2 < m + 1)
        (le_dibChromaticNumber_of_acyclicBColorable
          (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hac, hbc⟩⟩))
    · rw [isBColoring_iff] at hbc; push Not at hbc
      obtain ⟨i₀, hi₀⟩ := hbc
      obtain ⟨c', hac', hsub⟩ := exists_dissolve_color_of_not_hasBPlus_or_not_hasBMinus hac
        fun ⟨h1, y, hy, hym⟩ => hi₀ h1 y hy hym
      let e : {j : Fin (m + 1) // j ≠ i₀} ≃ Fin m :=
        Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
      let c'' : V → Fin m := e ∘ c'
      have hac'' : D.IsAcyclicColoring c'' := hac'.comp_injective e.injective
      let S : Set (Fin (m + 1)) := {i | (∃ a ∈ A, c a = i) ∧ (∃ b ∈ B, c b = i)}
      let S'' : Set (Fin m) := {i | (∃ a ∈ A, c'' a = i) ∧ (∃ b ∈ B, c'' b = i)}
      have hcard_le : (S.toFinset.erase i₀).card ≤ S''.toFinset.card := by
        let φ : Fin (m + 1) → Fin m := fun j => if h : j = i₀ then ⟨0, by omega⟩ else e ⟨j, h⟩
        have hsub' : (S.toFinset.erase i₀).image φ ⊆ S''.toFinset := by
          intro j' hj'
          obtain ⟨j, hjM, rfl⟩ := Finset.mem_image.mp hj'
          have hne : j ≠ i₀ := Finset.ne_of_mem_erase hjM
          obtain ⟨⟨a, haA, hca⟩, ⟨b, hbB, hcb⟩⟩ :=
            Set.mem_toFinset.mp (Finset.mem_of_mem_erase hjM)
          exact Set.mem_toFinset.mpr
            ⟨⟨a, haA, by simp [c'', φ, hne, show c' a = ⟨j, hne⟩ from hsub ⟨j, hne⟩ hca]⟩,
              ⟨b, hbB, by simp [c'', φ, hne, show c' b = ⟨j, hne⟩ from hsub ⟨j, hne⟩ hcb]⟩⟩
        have hinj : Set.InjOn φ (S.toFinset.erase i₀ : Set (Fin (m + 1))) := by
          intro j₁ hj₁ j₂ hj₂ hEq
          have h1 : j₁ ≠ i₀ := Finset.ne_of_mem_erase hj₁
          have h2 : j₂ ≠ i₀ := Finset.ne_of_mem_erase hj₂
          simp only [φ, dite_eq_right h1, dite_eq_right h2] at hEq
          exact congrArg Subtype.val (e.injective hEq)
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub'
      have hS_card : m ≤ S.toFinset.card := by
        have h1 : m ≤ S.ncard := hmixed; rwa [Set.ncard_eq_toFinset_card'] at h1
      have hmixed'' : m - 1 ≤ S''.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        have := Finset.pred_card_le_card_erase (s := S.toFinset) (a := i₀); omega
      rcases eq_or_lt_of_le (show 2 ≤ m by omega) with rfl | hm3
      · rw [Set.ncard_eq_toFinset_card'] at hmixed''
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S''.toFinset.card)
        exact False.elim (no_mixed_class_of_acyclic_two_coloring_of_strict_preconnected
          hbip hstrict hac'' i (Set.mem_toFinset.mp hi))
      · exact ih hm3 c'' hac'' hmixed''

private theorem two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_right [Fintype V]
    {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hstrict : D.toSimpleGraphStrict.Preconnected)
    (hdeg : 2 ≤ D.minSemidegree) (hcovB : B ⊆ ⋃ v ∈ A, interNonNeighborSet D v) :
    2 < dibChromaticNumber D := by
  classical
  have hBne : B.Nonempty := by
    obtain ⟨x⟩ := nonempty_of_two_le_minSemidegree hdeg
    rcases hbip.mem_or_mem x with hxA | hxB
    · obtain ⟨b, _, hxb, _, _⟩ :=
        exists_two_outNeighbors (le_trans hdeg (D.minSemidegree_le_outDegree x))
      exact ⟨b, hbip.mem_right_of_adj_left hxA hxb⟩
    · exact ⟨x, hxB⟩
  obtain ⟨t, f, g, hfA, hfinj, hgne, hgsub, hgnn, hgdisj, hgbi⟩ :=
    exists_greedy_interNonNeighbor_partition (D := D) B.toFinset.card B.toFinset A.toFinset rfl
      fun w hw => by
        obtain ⟨v, hvA, hwv⟩ := Set.mem_iUnion₂.mp (hcovB (Set.mem_toFinset.mp hw))
        exact ⟨v, Set.mem_toFinset.mpr hvA, hwv⟩
  have ht_pos : 0 < t := by
    by_contra h0; have ht0 : t = 0 := by omega
    subst ht0; obtain ⟨b, hbB⟩ := hBne
    have hb : b ∈ B.toFinset := Set.mem_toFinset.mpr hbB; rw [← hgbi] at hb; simp at hb
  have ht2 : 2 ≤ t := by
    by_contra hlt; have ht1 : t = 1 := by omega
    subst ht1
    obtain ⟨b, _, hv₀b, _, _⟩ :=
      exists_two_outNeighbors (le_trans hdeg (D.minSemidegree_le_outDegree (f 0)))
    have hbB : b ∈ B.toFinset := Set.mem_toFinset.mpr
      (hbip.mem_right_of_adj_left (Set.mem_toFinset.mp (hfA 0)) hv₀b)
    rw [← hgbi, Finset.mem_biUnion] at hbB; obtain ⟨i, _, hbi⟩ := hbB
    exact (mem_interNonNeighborSet.mp (hgnn 0 b (Fin.eq_zero i ▸ hbi))).1 hv₀b
  have hidxB : ∀ w : V, w ∈ B → ∃ i : Fin t, w ∈ g i := fun w hwB => by
    have hw : w ∈ B.toFinset := Set.mem_toFinset.mpr hwB
    rw [← hgbi, Finset.mem_biUnion] at hw; obtain ⟨i, _, hwi⟩ := hw; exact ⟨i, hwi⟩
  have huniqB : ∀ {w : V} {i j : Fin t}, w ∈ g i → w ∈ g j → i = j := fun hi hj => by
    by_contra hne; exact Finset.disjoint_left.mp (hgdisj hne) hi hj
  have hclass_acyc : ∀ i : Fin t, (D.induce (insert (f i) (g i : Set V))).IsAcyclic := fun i => by
    rw [Digraph.isAcyclic_iff]; intro ⟨x, hx⟩ hcyc
    have hno : ∀ u v : ↑(insert (f i) (g i : Set V)),
        ¬ (D.induce (insert (f i) (g i : Set V))).Adj u v := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      have hadj' : D.Adj u v := Digraph.induce_adj.mp hadj
      rcases hu with rfl | hug <;> rcases hv with rfl | hvg
      · exact hbip.isLoopless.not_adj_self _ hadj'
      · exact (mem_interNonNeighborSet.mp (hgnn i v hvg)).1 hadj'
      · exact (mem_interNonNeighborSet.mp (hgnn i u hug)).2.1 hadj'
      · exact hbip.not_adj_right (Set.mem_toFinset.mp (hgsub i hug))
          (Set.mem_toFinset.mp (hgsub i hvg)) hadj'
    cases hcyc with
    | single hadj => exact hno _ _ hadj
    | tail _ hadj => exact hno _ _ hadj
  by_cases hrem : (A.toFinset \ Finset.univ.image f).Nonempty
  · let c₀ : V → Fin (t + 1) := fun x =>
      if hA : x ∈ A then
        if hf : ∃ i : Fin t, f i = x then hf.choose.castSucc else Fin.last t
      else (hidxB x ((hbip.mem_or_mem x).resolve_left hA)).choose.castSucc
    have hc₀_f : ∀ i : Fin t, c₀ (f i) = i.castSucc := fun i => by
      have hex : ∃ j : Fin t, f j = f i := ⟨i, rfl⟩
      simp only [c₀, dite_eq_left (Set.mem_toFinset.mp (hfA i)), dite_eq_left hex]
      exact congrArg Fin.castSucc (hfinj hex.choose_spec)
    have hc₀_g : ∀ i : Fin t, ∀ w ∈ g i, c₀ w = i.castSucc := fun i w hw => by
      have hwnotA : w ∉ A := hbip.not_mem_left (Set.mem_toFinset.mp (hgsub i hw))
      simp only [c₀, dite_eq_right hwnotA]
      exact congrArg Fin.castSucc
        (huniqB (hidxB w ((hbip.mem_or_mem w).resolve_left hwnotA)).choose_spec hw)
    have hac₀ : D.IsAcyclicColoring c₀ := by
      rw [Digraph.isAcyclicColoring_iff]; intro col
      refine Fin.lastCases ?_ (fun i => ?_) col
      · refine hbip.isAcyclic_induce_of_subset_left fun x hx => ?_
        by_contra hxnotA
        obtain ⟨i, hxi⟩ := hidxB x ((hbip.mem_or_mem x).resolve_left hxnotA)
        exact Fin.castSucc_ne_last i ((hc₀_g i x hxi).symm.trans hx)
      · refine isAcyclic_induce_subset ?_ (hclass_acyc i)
        intro x hx; have hcx : c₀ x = i.castSucc := hx
        by_cases hxA : x ∈ A
        · by_cases hex : ∃ j : Fin t, f j = x
          · obtain ⟨j, rfl⟩ := hex; rw [hc₀_f j] at hcx
            exact Or.inl (congrArg f (Fin.castSucc_injective t hcx))
          · simp only [c₀, dite_eq_left hxA, dite_eq_right hex] at hcx
            exact False.elim (Fin.castSucc_ne_last i hcx.symm)
        · obtain ⟨j, hxj⟩ := hidxB x ((hbip.mem_or_mem x).resolve_left hxA)
          rw [hc₀_g j x hxj] at hcx; exact Or.inr (Fin.castSucc_injective t hcx ▸ hxj)
    refine two_lt_dibChromaticNumber_of_many_mixed_classes hbip hstrict (t + 1)
      (by omega) c₀ hac₀ ?_
    rw [Set.ncard_eq_toFinset_card']
    have hle := Finset.card_le_card (s := Finset.univ.image (Fin.castSucc : Fin t → Fin (t + 1)))
      (t := {col : Fin (t + 1) | (∃ a ∈ A, c₀ a = col) ∧ (∃ b ∈ B, c₀ b = col)}.toFinset)
      fun col hcol => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcol; obtain ⟨w, hw⟩ := hgne i
        exact Set.mem_toFinset.mpr
          ⟨⟨f i, Set.mem_toFinset.mp (hfA i), hc₀_f i⟩,
            ⟨w, Set.mem_toFinset.mp (hgsub i hw), hc₀_g i w hw⟩⟩
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective t), Finset.card_univ,
      Fintype.card_fin] at hle; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hrem
    have hAsurj : ∀ a ∈ A, ∃ i : Fin t, f i = a := fun a haA => by
      by_contra hnot
      have ha_rem : a ∈ A.toFinset \ Finset.univ.image f :=
        Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr haA, by simpa using hnot⟩
      rw [hrem] at ha_rem; exact Finset.notMem_empty a ha_rem
    have ht3 : 3 ≤ t := by
      let i0 : Fin t := ⟨0, ht_pos⟩; obtain ⟨w₀, hw₀⟩ := hgne i0
      have hw₀B : w₀ ∈ B := Set.mem_toFinset.mp (hgsub i0 hw₀)
      obtain ⟨a₁, a₂, ha₁w, ha₂w, ha₁₂⟩ :=
        exists_two_inNeighbors (le_trans hdeg (D.minSemidegree_le_inDegree w₀))
      have hne1 : a₁ ≠ f i0 := fun h => (mem_interNonNeighborSet.mp (hgnn i0 w₀ hw₀)).1 (h ▸ ha₁w)
      have hne2 : a₂ ≠ f i0 := fun h => (mem_interNonNeighborSet.mp (hgnn i0 w₀ hw₀)).1 (h ▸ ha₂w)
      have hle := Finset.card_le_card (s := ({f i0, a₁, a₂} : Finset V)) (t := Finset.univ.image f)
        fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩
          · obtain ⟨j, rfl⟩ := hAsurj _ (hbip.mem_left_of_adj_left hw₀B ha₁w)
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          · obtain ⟨j, rfl⟩ := hAsurj _ (hbip.mem_left_of_adj_left hw₀B ha₂w)
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]), Finset.card_pair ha₁₂,
        Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    let c₀ : V → Fin t := fun x =>
      if hA : x ∈ A then (hAsurj x hA).choose
      else (hidxB x ((hbip.mem_or_mem x).resolve_left hA)).choose
    have hc₀_f : ∀ i : Fin t, c₀ (f i) = i := fun i => by
      have hfiA : f i ∈ A := Set.mem_toFinset.mp (hfA i)
      simp only [c₀, dite_eq_left hfiA]; exact hfinj (hAsurj (f i) hfiA).choose_spec
    have hc₀_g : ∀ i : Fin t, ∀ w ∈ g i, c₀ w = i := fun i w hw => by
      have hwnotA : w ∉ A := hbip.not_mem_left (Set.mem_toFinset.mp (hgsub i hw))
      simp only [c₀, dite_eq_right hwnotA]
      exact huniqB (hidxB w ((hbip.mem_or_mem w).resolve_left hwnotA)).choose_spec hw
    have hac₀ : D.IsAcyclicColoring c₀ := by
      rw [Digraph.isAcyclicColoring_iff]; intro i
      refine isAcyclic_induce_subset ?_ (hclass_acyc i)
      intro x hx; have hcx : c₀ x = i := hx
      by_cases hxA : x ∈ A
      · obtain ⟨j, rfl⟩ := hAsurj x hxA; rw [hc₀_f j] at hcx; exact Or.inl (congrArg f hcx)
      · obtain ⟨j, hxj⟩ := hidxB x ((hbip.mem_or_mem x).resolve_left hxA)
        rw [hc₀_g j x hxj] at hcx; exact Or.inr (hcx ▸ hxj)
    refine two_lt_dibChromaticNumber_of_many_mixed_classes hbip hstrict t ht3 c₀ hac₀ ?_
    have hall : {i : Fin t | (∃ a ∈ A, c₀ a = i) ∧ (∃ b ∈ B, c₀ b = i)} = Set.univ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := hgne i
      exact ⟨⟨f i, Set.mem_toFinset.mp (hfA i), hc₀_f i⟩,
        ⟨w, Set.mem_toFinset.mp (hgsub i hw), hc₀_g i w hw⟩⟩
    rw [hall, Set.ncard_univ, Nat.card_fin]; omega

/-- Theorem 10, Part 2 (sharp repair): if `D = (A, B)` is a finite bipartite digraph whose digon
graph `D.toSimpleGraphStrict` is preconnected, with `2 ≤ D.minSemidegree`, and either
`A ⊆ ⋃ v ∈ B, interNonNeighborSet D v` or `B ⊆ ⋃ v ∈ A, interNonNeighborSet D v`, then
`2 < dibChromaticNumber D`. -/
theorem two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_strict_preconnected
    [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hstrict : D.toSimpleGraphStrict.Preconnected)
    (hdeg : 2 ≤ D.minSemidegree)
    (hcov : A ⊆ ⋃ v ∈ B, interNonNeighborSet D v ∨ B ⊆ ⋃ v ∈ A, interNonNeighborSet D v) :
    2 < dibChromaticNumber D := by
  rcases hcov with hcovA | hcovB
  · exact two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_right hbip.symm hstrict hdeg hcovA
  · exact two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_right hbip hstrict hdeg hcovB

/-- Theorem 10, Part 2 for symmetric digraphs: when `D` is symmetric and weakly connected, its
digon graph coincides with `D.toSimpleGraphInclusive`, so the intersection-non-neighborhood cover
condition implies `2 < dibChromaticNumber D`. -/
theorem two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_isSymmetric
    [Fintype V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hsymm : D.IsSymmetric)
    (hconn : D.toSimpleGraphInclusive.Preconnected) (hdeg : 2 ≤ D.minSemidegree)
    (hcov : A ⊆ ⋃ v ∈ B, interNonNeighborSet D v ∨ B ⊆ ⋃ v ∈ A, interNonNeighborSet D v) :
    2 < dibChromaticNumber D := by
  have hEq : D.toSimpleGraphStrict = D.toSimpleGraphInclusive := by
    ext u v
    constructor
    · rintro ⟨hne, huv, _⟩; exact ⟨hne, Or.inl huv⟩
    · rintro ⟨hne, huv | hvu⟩
      · exact ⟨hne, huv, hsymm huv⟩
      · exact ⟨hne, hsymm hvu, hvu⟩
  exact two_lt_dibChromaticNumber_of_interNonNeighborSet_cover_of_strict_preconnected hbip
    (hEq.symm ▸ hconn) hdeg hcov

/-! ### Section 3: Figure 1 (`\label{Fig1}`, lines 405–410) -/

/-- The 22 directed arcs of the 17-vertex 3-component bipartite digraph from Figure 1. -/
def fig1Arcs : Finset (Fin 17 × Fin 17) :=
  {(2, 1), (1, 0), (0, 3), (3, 4), (4, 5), (5, 2), (3, 6), (6, 5),
   (8, 9), (9, 7), (8, 10), (10, 7), (7, 11), (11, 8), (7, 12), (12, 8),
   (13, 16), (16, 13), (14, 15), (15, 14), (13, 14), (15, 16)}

/-- Definitional unfolding of `fig1Arcs`. -/
lemma fig1Arcs_def :
    fig1Arcs =
      ({(2, 1), (1, 0), (0, 3), (3, 4), (4, 5), (5, 2), (3, 6), (6, 5),
        (8, 9), (9, 7), (8, 10), (10, 7), (7, 11), (11, 8), (7, 12), (12, 8),
        (13, 16), (16, 13), (14, 15), (15, 14), (13, 14), (15, 16)} :
        Finset (Fin 17 × Fin 17)) := by rfl

/-- The 17-vertex 3-component bipartite digraph depicted in Figure 1 (`\label{Fig1}`,
`Fig1.pdf`). -/
def fig1Digraph : Digraph (Fin 17) :=
  ⟨fun u v => (u, v) ∈ fig1Arcs⟩

/-- Definitional unfolding of `fig1Digraph`. -/
lemma fig1Digraph_def : fig1Digraph = ⟨fun u v => (u, v) ∈ fig1Arcs⟩ := by rfl

/-- Adjacency characterization of `fig1Digraph`. -/
@[simp]
theorem fig1Digraph_adj (u v : Fin 17) : fig1Digraph.Adj u v ↔ (u, v) ∈ fig1Arcs := by rfl

private instance instDecidableRelFig1 : DecidableRel fig1Digraph.Adj := fun u v =>
  decidable_of_iff _ (fig1Digraph_adj u v).symm

/-- First bipartition class `{1, 3, 5, 7, 8, 13, 15}` of `fig1Digraph`. -/
def fig1A : Set (Fin 17) := {1, 3, 5, 7, 8, 13, 15}

/-- Definitional unfolding of `fig1A`. -/
lemma fig1A_def : fig1A = ({1, 3, 5, 7, 8, 13, 15} : Set (Fin 17)) := by rfl

/-- Second bipartition class `{0, 2, 4, 6, 9, 10, 11, 12, 14, 16}` of `fig1Digraph`. -/
def fig1B : Set (Fin 17) := {0, 2, 4, 6, 9, 10, 11, 12, 14, 16}

/-- Definitional unfolding of `fig1B`. -/
lemma fig1B_def : fig1B = ({0, 2, 4, 6, 9, 10, 11, 12, 14, 16} : Set (Fin 17)) := by rfl

private theorem isBipartiteWith_fig1Digraph : IsBipartiteWith fig1Digraph fig1A fig1B where
  disjoint := Set.disjoint_left.mpr fun x hxA hxB => by
    fin_cases x <;> simp [fig1A, fig1B] at hxA hxB
  union_eq := by ext x; fin_cases x <;> simp [fig1A, fig1B]
  adj_mem u v huv := by
    have hfin : ∀ a b : Fin 17, fig1Digraph.Adj a b →
        (a ∈ ({1, 3, 5, 7, 8, 13, 15} : Finset (Fin 17)) ∧
          b ∈ ({0, 2, 4, 6, 9, 10, 11, 12, 14, 16} : Finset (Fin 17))) ∨
        (a ∈ ({0, 2, 4, 6, 9, 10, 11, 12, 14, 16} : Finset (Fin 17)) ∧
          b ∈ ({1, 3, 5, 7, 8, 13, 15} : Finset (Fin 17))) := by decide
    simpa [fig1A, fig1B] using hfin u v huv

private theorem card_wcc_fig1Digraph : Nat.card fig1Digraph.WCC = 3 := by
  let comp : Fin 17 → Fin 3 := fun v => if v.1 < 7 then 0 else if v.1 < 13 then 1 else 2
  have hcomp_adj : ∀ u v : Fin 17, fig1Digraph.Adj u v → comp u = comp v := by decide
  have hcomp_reach : ∀ {u v : Fin 17},
      fig1Digraph.toSimpleGraphInclusive.Reachable u v → comp u = comp v := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      rcases hadj.2 with h1 | h2
      · exact (hcomp_adj _ _ h1).trans ih
      · exact (hcomp_adj _ _ h2).symm.trans ih
  let repV : Fin 3 → Fin 17 := fun | 0 => 0 | 1 => 7 | 2 => 13
  let rep : Fin 3 → fig1Digraph.WCC := fun i => fig1Digraph.toWCC (repV i)
  have e : ∀ a b : Fin 17, fig1Digraph.Adj a b →
      fig1Digraph.toWCC a = fig1Digraph.toWCC b := fun _ _ h => Digraph.toWCC_eq_of_adj h
  have hrep : ∀ v : Fin 17, fig1Digraph.toWCC v = rep (comp v) := fun v => by
    fin_cases v <;> simp only [comp, rep, repV]
    · rfl
    · exact e 1 0 (by decide)
    · exact (e 2 1 (by decide)).trans (e 1 0 (by decide))
    · exact (e 0 3 (by decide)).symm
    · exact ((e 0 3 (by decide)).trans (e 3 4 (by decide))).symm
    · exact ((e 0 3 (by decide)).trans ((e 3 4 (by decide)).trans (e 4 5 (by decide)))).symm
    · exact ((e 0 3 (by decide)).trans (e 3 6 (by decide))).symm
    · rfl
    · exact (e 8 9 (by decide)).trans (e 9 7 (by decide))
    · exact e 9 7 (by decide)
    · exact e 10 7 (by decide)
    · exact (e 7 11 (by decide)).symm
    · exact (e 7 12 (by decide)).symm
    · rfl
    · exact (e 13 14 (by decide)).symm
    · exact ((e 13 14 (by decide)).trans (e 14 15 (by decide))).symm
    · exact (e 13 16 (by decide)).symm
  have hbij : Function.Bijective rep := by
    refine ⟨fun i j hEq => ?_, fun C => ?_⟩
    · have hc := hcomp_reach (Digraph.toWCC_eq_iff_reachable.mp hEq)
      fin_cases i <;> fin_cases j <;> simp [repV, comp] at hc ⊢
    · obtain ⟨v, rfl⟩ := fig1Digraph.toWCC_surjective C; exact ⟨comp v, (hrep v).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective rep hbij), Nat.card_fin]

private theorem minDegrees_fig1Digraph :
    fig1Digraph.minOutDegree = 1 ∧ fig1Digraph.minInDegree = 1 := by
  have hout_ge : 1 ≤ fig1Digraph.minOutDegree := by
    rw [Digraph.le_minOutDegree_iff]; intro v; rw [outDegree_eq_card_filter]; fin_cases v <;> decide
  have hout_le : fig1Digraph.minOutDegree ≤ 1 := by
    have h0 := fig1Digraph.minOutDegree_le 0
    rw [outDegree_eq_card_filter] at h0; exact le_trans h0 (by decide)
  have hin_ge : 1 ≤ fig1Digraph.minInDegree := by
    rw [Digraph.le_minInDegree_iff]; intro v; rw [inDegree_eq_card_filter]; fin_cases v <;> decide
  have hin_le : fig1Digraph.minInDegree ≤ 1 := by
    have h0 := fig1Digraph.minInDegree_le 0
    rw [inDegree_eq_card_filter] at h0; exact le_trans h0 (by decide)
  exact ⟨by omega, by omega⟩

private theorem fig1_not_acyclicBColorable_three : ¬ AcyclicBColorable fig1Digraph 3 := by
  intro hab
  obtain ⟨c, hcab⟩ := acyclicBColorable_iff.mp hab
  obtain ⟨_, hbc⟩ := isAcyclicBColoring_iff.mp hcab
  have hbc' := isBColoring_iff.mp hbc
  have hcover_eq : ∀ u v x y : Fin 3,
      (∀ j : Fin 3, j ≠ u → j = x ∨ j = y) →
      (∀ j : Fin 3, j ≠ v → j = x ∨ j = y) → u = v := by decide
  have hcover_ne : ∀ u x y : Fin 3,
      (∀ j : Fin 3, j ≠ u → j = x ∨ j = y) → u ≠ x ∧ u ≠ y := by decide
  have hex3 : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by decide
  have hbp_mem : ∀ u : Fin 17, IsBPlusVertex fig1Digraph c u →
      u = 3 ∨ u = 7 ∨ u = 8 ∨ u = 13 ∨ u = 15 := fun u hup => by
    have h2 : 2 ≤ fig1Digraph.outDegree u := hup.pred_le_outDegree
    rw [outDegree_eq_card_filter] at h2
    fin_cases u <;> first | decide | exact absurd h2 (by decide)
  have hbm_mem : ∀ v : Fin 17, IsBMinusVertex fig1Digraph c v →
      v = 5 ∨ v = 7 ∨ v = 8 ∨ v = 14 ∨ v = 16 := fun v hvm => by
    have h2 : 2 ≤ fig1Digraph.inDegree v := hvm.pred_le_inDegree
    rw [inDegree_eq_card_filter] at h2
    fin_cases v <;> first | decide | exact absurd h2 (by decide)
  have hout2 : ∀ u a b : Fin 17, (∀ w : Fin 17, fig1Digraph.Adj u w → w = a ∨ w = b) →
      IsBPlusVertex fig1Digraph c u → ∀ j ≠ c u, j = c a ∨ j = c b := fun u a b hnb h j hj => by
    obtain ⟨w, hw, hcw⟩ := (isBPlusVertex_iff.mp h) j hj
    rcases hnb w hw with rfl | rfl <;> simp [hcw]
  have hin2 : ∀ v a b : Fin 17, (∀ w : Fin 17, fig1Digraph.Adj w v → w = a ∨ w = b) →
      IsBMinusVertex fig1Digraph c v → ∀ j ≠ c v, j = c a ∨ j = c b := fun v a b hnb h j hj => by
    obtain ⟨w, hw, hcw⟩ := (isBMinusVertex_iff.mp h) j hj
    rcases hnb w hw with rfl | rfl <;> simp [hcw]
  have h3_out := hout2 3 4 6 (by decide); have h5_in := hin2 5 4 6 (by decide)
  have h7_out := hout2 7 11 12 (by decide); have h8_in := hin2 8 11 12 (by decide)
  have h8_out := hout2 8 9 10 (by decide); have h7_in := hin2 7 9 10 (by decide)
  have h13_out := hout2 13 14 16 (by decide); have h15_out := hout2 15 14 16 (by decide)
  have h14_in := hin2 14 13 15 (by decide); have h16_in := hin2 16 13 15 (by decide)
  have hcomp1 : ∃ α : Fin 3, (IsBPlusVertex fig1Digraph c 3 → c 3 = α) ∧
      (IsBMinusVertex fig1Digraph c 5 → c 5 = α) := by
    by_cases h3 : IsBPlusVertex fig1Digraph c 3
    · exact ⟨c 3, fun _ => rfl, fun h5 =>
        (hcover_eq (c 3) (c 5) (c 4) (c 6) (h3_out h3) (h5_in h5)).symm⟩
    · exact ⟨c 5, fun h => False.elim (h3 h), fun _ => rfl⟩
  have hcomp2_bp : IsBPlusVertex fig1Digraph c 7 ∨ IsBPlusVertex fig1Digraph c 8 := by
    by_contra hno; push Not at hno
    obtain ⟨δ, h13δ, h15δ⟩ : ∃ δ : Fin 3, (IsBPlusVertex fig1Digraph c 13 → c 13 = δ) ∧
        (IsBPlusVertex fig1Digraph c 15 → c 15 = δ) := by
      by_cases h13 : IsBPlusVertex fig1Digraph c 13
      · exact ⟨c 13, fun _ => rfl, fun h15 =>
          (hcover_eq (c 13) (c 15) (c 14) (c 16) (h13_out h13) (h15_out h15)).symm⟩
      · exact ⟨c 15, fun h => False.elim (h13 h), fun _ => rfl⟩
    obtain ⟨j, hj3, hjδ⟩ := hex3 (c 3) δ; obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc' j
    rcases hbp_mem x hxp with rfl | rfl | rfl | rfl | rfl
    · exact hj3 hcx.symm
    · exact hno.1 hxp
    · exact hno.2 hxp
    · exact hjδ (hcx.symm.trans (h13δ hxp))
    · exact hjδ (hcx.symm.trans (h15δ hxp))
  have hcomp2_bm : IsBMinusVertex fig1Digraph c 7 ∨ IsBMinusVertex fig1Digraph c 8 := by
    by_contra hno; push Not at hno
    obtain ⟨δ, h14δ, h16δ⟩ : ∃ δ : Fin 3, (IsBMinusVertex fig1Digraph c 14 → c 14 = δ) ∧
        (IsBMinusVertex fig1Digraph c 16 → c 16 = δ) := by
      by_cases h14 : IsBMinusVertex fig1Digraph c 14
      · exact ⟨c 14, fun _ => rfl, fun h16 =>
          (hcover_eq (c 14) (c 16) (c 13) (c 15) (h14_in h14) (h16_in h16)).symm⟩
      · exact ⟨c 16, fun h => False.elim (h14 h), fun _ => rfl⟩
    obtain ⟨j, hj5, hjδ⟩ := hex3 (c 5) δ; obtain ⟨_, ⟨y, hcy, hym⟩⟩ := hbc' j
    rcases hbm_mem y hym with rfl | rfl | rfl | rfl | rfl
    · exact hj5 hcy.symm
    · exact hno.1 hym
    · exact hno.2 hym
    · exact hjδ (hcy.symm.trans (h14δ hym))
    · exact hjδ (hcy.symm.trans (h16δ hym))
  have hcomp2 : ∃ β : Fin 3,
      (IsBPlusVertex fig1Digraph c 7 → c 7 = β) ∧ (IsBPlusVertex fig1Digraph c 8 → c 8 = β) ∧
      (IsBMinusVertex fig1Digraph c 7 → c 7 = β) ∧ (IsBMinusVertex fig1Digraph c 8 → c 8 = β) := by
    by_cases h78 : c 7 = c 8
    · exact ⟨c 7, fun _ => rfl, fun _ => h78.symm, fun _ => rfl, fun _ => h78.symm⟩
    · rcases hcomp2_bp with h7p | h8p
      · have h8m_no : ¬ IsBMinusVertex fig1Digraph c 8 := fun h8m =>
          h78 (hcover_eq (c 7) (c 8) (c 11) (c 12) (h7_out h7p) (h8_in h8m))
        have h7m : IsBMinusVertex fig1Digraph c 7 := hcomp2_bm.resolve_right h8m_no
        have h8p_no : ¬ IsBPlusVertex fig1Digraph c 8 := fun h8p =>
          h78 (hcover_eq (c 7) (c 8) (c 9) (c 10) (h7_in h7m) (h8_out h8p))
        exact ⟨c 7, fun _ => rfl, fun h => False.elim (h8p_no h),
          fun _ => rfl, fun h => False.elim (h8m_no h)⟩
      · have h7m_no : ¬ IsBMinusVertex fig1Digraph c 7 := fun h7m =>
          h78 (hcover_eq (c 7) (c 8) (c 9) (c 10) (h7_in h7m) (h8_out h8p))
        have h8m : IsBMinusVertex fig1Digraph c 8 := hcomp2_bm.resolve_left h7m_no
        have h7p_no : ¬ IsBPlusVertex fig1Digraph c 7 := fun h7p =>
          h78 (hcover_eq (c 7) (c 8) (c 11) (c 12) (h7_out h7p) (h8_in h8m))
        exact ⟨c 8, fun h => False.elim (h7p_no h), fun _ => rfl,
          fun h => False.elim (h7m_no h), fun _ => rfl⟩
  obtain ⟨α, h3α, h5α⟩ := hcomp1; obtain ⟨β, h7pβ, h8pβ, h7mβ, h8mβ⟩ := hcomp2
  obtain ⟨γ, hγα, hγβ⟩ := hex3 α β; obtain ⟨⟨x, hcx, hxp⟩, ⟨y, hcy, hym⟩⟩ := hbc' γ
  have hx3 : x = 13 ∨ x = 15 := by
    rcases hbp_mem x hxp with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hγα (hcx.symm.trans (h3α hxp)))
    · exact False.elim (hγβ (hcx.symm.trans (h7pβ hxp)))
    · exact False.elim (hγβ (hcx.symm.trans (h8pβ hxp)))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy3 : y = 14 ∨ y = 16 := by
    rcases hbm_mem y hym with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hγα (hcy.symm.trans (h5α hym)))
    · exact False.elim (hγβ (hcy.symm.trans (h7mβ hym)))
    · exact False.elim (hγβ (hcy.symm.trans (h8mβ hym)))
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hγ14, hγ16⟩ := hcover_ne γ (c 14) (c 16) (by
    rcases hx3 with rfl | rfl <;> rw [← hcx]
    · exact h13_out hxp
    · exact h15_out hxp)
  rcases hy3 with rfl | rfl
  · exact hγ14 hcy.symm
  · exact hγ16 hcy.symm

/-- Figure 1 (`\label{Fig1}`, lines 405–410): `fig1Digraph` is a 17-vertex bipartite digraph with
`3` weak components, `minOutDegree = 1`, `minInDegree = 1`, and `dibChromaticNumber = 2`. -/
theorem fig1Digraph_properties :
    IsBipartiteWith fig1Digraph fig1A fig1B ∧
    Nat.card fig1Digraph.WCC = 3 ∧
    fig1Digraph.minOutDegree = 1 ∧
    fig1Digraph.minInDegree = 1 ∧
    dibChromaticNumber fig1Digraph = 2 := by
  refine ⟨isBipartiteWith_fig1Digraph, card_wcc_fig1Digraph,
    minDegrees_fig1Digraph.1, minDegrees_fig1Digraph.2, ?_⟩
  have hge : 2 ≤ dibChromaticNumber fig1Digraph := by
    classical
    let c : Fin 17 → Fin 2 := fun v => if v ∈ fig1A then 0 else 1
    have hac : fig1Digraph.IsAcyclicColoring c := by
      rw [Digraph.isAcyclicColoring_iff]; intro i; fin_cases i
      · refine isBipartiteWith_fig1Digraph.isAcyclic_induce_of_subset_left fun v hv => ?_
        have hv' : c v = 0 := hv; by_contra hnot; simp [c, hnot] at hv'
      · refine isBipartiteWith_fig1Digraph.isAcyclic_induce_of_subset_right fun v hv => ?_
        have hv' : c v = 1 := hv
        exact (isBipartiteWith_fig1Digraph.mem_or_mem v).resolve_left fun hvA => by
          simp [c, hvA] at hv'
    have hbc : IsBColoring fig1Digraph c := isBColoring_iff.mpr fun i => by
      fin_cases i
      · refine ⟨⟨3, by simp [c, fig1A], isBPlusVertex_iff.mpr fun j hj => ?_⟩,
          ⟨3, by simp [c, fig1A], isBMinusVertex_iff.mpr fun j hj => ?_⟩⟩
        · fin_cases j
          · exact False.elim (hj (by simp [c, fig1A]))
          · exact ⟨4, by decide, by simp [c, fig1A]⟩
        · fin_cases j
          · exact False.elim (hj (by simp [c, fig1A]))
          · exact ⟨0, by decide, by simp [c, fig1A]⟩
      · refine ⟨⟨0, by simp [c, fig1A], isBPlusVertex_iff.mpr fun j hj => ?_⟩,
          ⟨0, by simp [c, fig1A], isBMinusVertex_iff.mpr fun j hj => ?_⟩⟩
        · fin_cases j
          · exact ⟨3, by decide, by simp [c, fig1A]⟩
          · exact False.elim (hj (by simp [c, fig1A]))
        · fin_cases j
          · exact ⟨1, by decide, by simp [c, fig1A]⟩
          · exact False.elim (hj (by simp [c, fig1A]))
    exact le_dibChromaticNumber_of_acyclicBColorable
      (acyclicBColorable_iff.mpr ⟨c, isAcyclicBColoring_iff.mpr ⟨hac, hbc⟩⟩)
  have hle : dibChromaticNumber fig1Digraph ≤ 2 := by
    refine dibChromaticNumber_le_of_forall fun k hk => ?_
    have hk3 : k ≤ 3 := le_trans (le_dibChromaticNumber_of_acyclicBColorable hk)
      (dibChromaticNumber_le_of_forall_outDegree_le fun v => by
        rw [outDegree_eq_card_filter]; fin_cases v <;> decide)
    by_contra hgt
    have hkeq : k = 3 := by omega
    subst hkeq; exact fig1_not_acyclicBColorable_three hk
  omega

end Papers.arxiv_2511_08807
