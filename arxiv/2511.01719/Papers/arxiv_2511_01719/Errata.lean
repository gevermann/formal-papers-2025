module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01719.BipartiteConstruction
public import Papers.arxiv_2511_01719.FischermannConstruction
public import Papers.arxiv_2511_01719.GammaTwo
public import Papers.arxiv_2511_01719.OrderThreeGamma

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Compiling counterexamples for the two compiled-source discrepancies in Garrison Koch and Darren
Narayan, *Maximal bipartite graphs with a unique minimum dominating set* (`arXiv:2511.01719v1`,
`PaperDraft.tex`), together with joint intended-domain non-vacuity
witnesses for all main theorems:

1. **Printed cutoff excess $\Phi_{\mathrm{printed}}(n, \gamma)$**: at $(n, \gamma) = (16, 4)$,
   `bipartiteDomBoundPrinted 16 4 = 31 < 37 = bipartiteDomBound 16 4`, and the bipartite extremal
   graph `bipartiteExtremalGraph 16 4` (transferred to `Fin 16`) satisfies every hypothesis of
   Conjecture 1 while having `37 > 31` edges (`not_bipartiteUniqueDominationConjecturePrinted`).
2. **Omitted no-isolated-vertices assumption in the $n = 3\gamma$ bound**:
   for $(n, \gamma) = (9, 3)$, the disjoint union $K_1 \sqcup B_{8,2}$ is a bipartite graph on
   $9 = 3 \cdot 3$ vertices with domination number $3$ and a unique minimum dominating set, yet has
   $12 > 10 = m(9, 3)$ edges (`exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound`).
3. **Joint intended-domain non-vacuity**: concrete non-degenerate graphs satisfying all hypotheses
   simultaneously for $(n, \gamma) \in \{(10, 3), (8, 2), (9, 3)\}$ and for Fischermann's bound.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Erratum 1 counterexample**: `bipartiteExcessPrinted_sixteen_four_lt`,
  `bipartiteDomBoundPrinted_sixteen_four_lt`, `not_bipartiteUniqueDominationConjecturePrinted`.
- **Erratum 2 counterexample**: `EightTwoVert`, `isolatedPlusBipartiteEightTwoGraph`,
  `isolatedPlusEquivFinNine`, `isolatedPlusBipartiteEightTwoFinGraph`,
  `exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound`.
- **Joint intended-domain non-vacuity witnesses**: `nonvacuity_figure_ten_three`,
  `nonvacuity_gamma_two_eight`, `nonvacuity_order_three_gamma_nine`,
  `nonvacuity_fischermann_ten_three`.

## Source correspondence

Corresponds to `PaperDraft.tex`:
- Section 1 (`ll. 145–148`) and Section 2.1 (`ll. 177–183, 483–486`): Erratum 1 counterexample
  `not_bipartiteUniqueDominationConjecturePrinted`.
- Section 2.3 (`ll. 680–682`): Erratum 2 counterexample
  `exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound`.
- Figure 1 (`ll. 492–518`), Section 2.2 (`ll. 582–587`), Section 2.3
  (`ll. 680–682`), and Section 2.4 (`ll. 1033–1035`): joint
  intended-domain non-vacuity witnesses.

## Formalization Notes

See the two items documented above and in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Erratum 1: Printed Excess Formula $\Phi_{\mathrm{printed}}$ for $\gamma \ge 4$ -/

section ErratumOne

/-- At $(n, \gamma) = (16, 4)$, the printed excess formula gives `0`, whereas the actual excess
is `1`. -/
theorem bipartiteExcessPrinted_sixteen_four_lt :
    bipartiteExcessPrinted 16 4 < bipartiteExcess 16 4 := by
  decide

/-- At $(n, \gamma) = (16, 4)$, the printed bound gives `31`, strictly less than `37`. -/
theorem bipartiteDomBoundPrinted_sixteen_four_lt :
    bipartiteDomBoundPrinted 16 4 < bipartiteDomBound 16 4 := by
  decide

/-- Counterexample to the verbatim printed Conjecture 1 at
$(n, \gamma) = (16, 4)$: the bipartite extremal graph `bipartiteExtremalGraph 16 4` transferred to
`Fin 16` is bipartite, has no isolated vertices, has domination number `4`, has a unique minimum
dominating set, and has `37 > 31 = bipartiteDomBoundPrinted 16 4` edges. -/
theorem not_bipartiteUniqueDominationConjecturePrinted :
    ¬ BipartiteUniqueDominationConjecturePrinted := by
  intro hconj
  let eVert := bipartiteExtremalVertEquiv 16 4 (by decide)
  let G₀ := bipartiteExtremalGraph 4 (min (16 - 3 * 4) (bipartiteCaseTwoCap 4))
    (bipartiteExcess 16 4)
  let e : G₀ ≃g G₀.map eVert := Iso.map eVert G₀
  have hbip : (G₀.map eVert).IsBipartite :=
    (bipartiteExtremalGraph_isBipartite 4 _ _).of_hom e.symm.toHom
  have hnoiso : ∀ v, ∃ u, (G₀.map eVert).Adj v u := fun v ↦ by
    obtain ⟨u₀, hu₀⟩ := bipartiteExtremalGraph_no_isolated (by decide : 2 ≤ 4)
      (c := min (16 - 3 * 4) (bipartiteCaseTwoCap 4)) (r := bipartiteExcess 16 4) (e.symm v)
    refine ⟨e u₀, ?_⟩
    simpa [e.apply_symm_apply v] using e.map_adj_iff.mpr hu₀
  have hdom : (G₀.map eVert).dominationNumber = 4 :=
    e.dominationNumber_eq.symm.trans
      (bipartiteExtremalGraph_dominationNumber (by decide : 2 ≤ 4) _ _)
  have hU : (G₀.map eVert).HasUniqueMinDominatingSet :=
    e.hasUniqueMinDominatingSet_iff.mp
      (bipartiteExtremalGraph_hasUniqueMinDominatingSet (by decide : 2 ≤ 4) _ _)
  have hle := hconj 16 4 (by decide) (by decide) (G₀.map eVert) hbip hnoiso hdom hU
  have hcard : (G₀.map eVert).edgeSet.ncard = bipartiteDomBound 16 4 := by
    have hmap : (G₀.map eVert).edgeSet.ncard = G₀.edgeSet.ncard := by
      simp only [Set.ncard_def]
      exact Nat.card_congr e.mapEdgeSet.symm
    exact hmap.trans (bipartiteExtremalGraph_ncard_edgeSet (by decide : 2 ≤ 4) (by decide))
  have hlt := bipartiteDomBoundPrinted_sixteen_four_lt
  omega

end ErratumOne

/-! ### 2. Erratum 2: Omitted No-Isolated-Vertices Assumption in Theorem 12 (`n = 3γ`) -/

section ErratumTwo

/-- Vertex type of the 8-vertex bipartite extremal graph $B_{8,2}$. -/
abbrev EightTwoVert : Type :=
  BipartiteExtremalVert 2 (min (8 - 3 * 2) (bipartiteCaseTwoCap 2)) (bipartiteExcess 8 2)

/-- The 8-vertex bipartite extremal graph $B_{8,2}$. -/
abbrev eightTwoGraph : SimpleGraph EightTwoVert :=
  bipartiteExtremalGraph 2 (min (8 - 3 * 2) (bipartiteCaseTwoCap 2)) (bipartiteExcess 8 2)

/-- Canonical minimum dominating set of $B_{8,2}$. -/
abbrev eightTwoDomSet : Finset EightTwoVert :=
  bipartiteExtremalDomSet 2 (min (8 - 3 * 2) (bipartiteCaseTwoCap 2)) (bipartiteExcess 8 2)

/-- Disjoint union $K_1 \sqcup B_{8,2}$ on `Unit ⊕ EightTwoVert` (9 vertices), demonstrating that
allowing isolated vertices falsifies the $n = 3\gamma$ edge bound at $(n, \gamma) = (9, 3)$. -/
def isolatedPlusBipartiteEightTwoGraph : SimpleGraph (Unit ⊕ EightTwoVert) where
  Adj
    | .inr u, .inr v => eightTwoGraph.Adj u v
    | _, _ => False
  symm.symm u v h := by
    rcases u with ⟨⟩ | u <;> rcases v with ⟨⟩ | v
    · exact h
    · exact h
    · exact h
    · exact eightTwoGraph.symm.symm u v h
  loopless.irrefl u h := by
    rcases u with ⟨⟩ | u
    · exact h
    · exact eightTwoGraph.loopless.irrefl u h

private noncomputable def isolatedPlusDomSet : Finset (Unit ⊕ EightTwoVert) := by
  classical
  exact insert (.inl ()) (eightTwoDomSet.map ⟨Sum.inr, Sum.inr_injective⟩)

private lemma isolatedPlusDomSet_card : isolatedPlusDomSet.card = 3 := by
  classical
  have hnot : (Sum.inl () : Unit ⊕ EightTwoVert) ∉
      eightTwoDomSet.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    simp
  have heq : isolatedPlusDomSet =
      insert (.inl ()) (eightTwoDomSet.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    simp [isolatedPlusDomSet]
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, card_bipartiteExtremalDomSet]

private lemma isolatedPlusBipartiteEightTwoGraph_isBipartite :
    isolatedPlusBipartiteEightTwoGraph.IsBipartite := by
  obtain ⟨col⟩ := bipartiteExtremalGraph_isBipartite 2
    (min (8 - 3 * 2) (bipartiteCaseTwoCap 2)) (bipartiteExcess 8 2)
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) col) ?_⟩
  intro u v huv
  rcases u with ⟨⟩ | u <;> rcases v with ⟨⟩ | v
  · exact absurd huv id
  · exact absurd huv id
  · exact absurd huv id
  · exact col.valid huv

private lemma isolatedPlusDomSet_isDominatingSet :
    isolatedPlusBipartiteEightTwoGraph.IsDominatingSet
      (isolatedPlusDomSet : Set (Unit ⊕ EightTwoVert)) := by
  classical
  have hdom8 := (bipartiteExtremalGraph_isPerfectDominatingSet (by decide : 2 ≤ 2)
    (c := min (8 - 3 * 2) (bipartiteCaseTwoCap 2)) (r := bipartiteExcess 8 2)).1
  have heq : isolatedPlusDomSet =
      insert (.inl ()) (eightTwoDomSet.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    simp [isolatedPlusDomSet]
  intro v hv
  simp only [heq, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
    Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, not_or, not_exists, not_and] at hv
  rcases v with ⟨⟩ | w
  · exact absurd rfl hv.1
  · have hw : w ∉ (eightTwoDomSet : Set EightTwoVert) := fun h ↦ hv.2 w h rfl
    obtain ⟨d, hd, hwd⟩ := hdom8 w hw
    refine ⟨.inr d, ?_, hwd⟩
    simp only [heq, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
    exact Or.inr ⟨d, hd, rfl⟩

private lemma dominationNumber_le_three :
    isolatedPlusBipartiteEightTwoGraph.dominationNumber ≤ 3 :=
  (isolatedPlusBipartiteEightTwoGraph.dominationNumber_le_of_isDominatingSet
    isolatedPlusDomSet_isDominatingSet).trans_eq isolatedPlusDomSet_card

private lemma le_card_of_isDominatingSet {K : Finset (Unit ⊕ EightTwoVert)}
    (hK : isolatedPlusBipartiteEightTwoGraph.IsDominatingSet
      (K : Set (Unit ⊕ EightTwoVert))) :
    Sum.inl () ∈ K ∧
      eightTwoGraph.IsDominatingSet
        ((K.preimage Sum.inr Sum.inr_injective.injOn : Finset EightTwoVert) :
          Set EightTwoVert) := by
  have hinl : (Sum.inl () : Unit ⊕ EightTwoVert) ∈ K := by
    by_contra hnot
    obtain ⟨z, _, hzk⟩ := hK (.inl ()) hnot
    rcases z with ⟨⟩ | w <;> exact absurd hzk id
  refine ⟨hinl, fun w hw ↦ ?_⟩
  have hwK : (Sum.inr w : Unit ⊕ EightTwoVert) ∉ K := fun h ↦ by
    apply hw
    simpa using h
  obtain ⟨z, hzK, hwz⟩ := hK (.inr w) hwK
  rcases z with ⟨⟩ | d
  · exact absurd hwz id
  · refine ⟨d, ?_, hwz⟩
    simpa using hzK

private lemma three_le_dominationNumber :
    3 ≤ isolatedPlusBipartiteEightTwoGraph.dominationNumber := by
  classical
  obtain ⟨K, hK, hKcard⟩ :=
    isolatedPlusBipartiteEightTwoGraph.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hKcard]
  obtain ⟨hinl, hK8⟩ := le_card_of_isDominatingSet hK
  have hdom8_num : eightTwoGraph.dominationNumber = 2 :=
    bipartiteExtremalGraph_dominationNumber (by decide : 2 ≤ 2) _ _
  have h2 : 2 ≤ (K.preimage Sum.inr Sum.inr_injective.injOn).card := by
    rw [← hdom8_num]
    exact eightTwoGraph.dominationNumber_le_of_isDominatingSet hK8
  have himg_sub : insert (.inl ())
      ((K.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) ⊆ K := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage] at hz
    rcases hz with rfl | ⟨w, hw, rfl⟩
    · exact hinl
    · exact hw
  have hnot_mem : (Sum.inl () : Unit ⊕ EightTwoVert) ∉
      (K.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    simp
  have hcard_le := Finset.card_le_card himg_sub
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map] at hcard_le
  omega

private lemma isolatedPlusBipartiteEightTwoGraph_dominationNumber :
    isolatedPlusBipartiteEightTwoGraph.dominationNumber = 3 :=
  le_antisymm dominationNumber_le_three three_le_dominationNumber

private lemma isolatedPlusBipartiteEightTwoGraph_hasUniqueMinDominatingSet :
    isolatedPlusBipartiteEightTwoGraph.HasUniqueMinDominatingSet := by
  classical
  rw [hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet]
  refine ⟨isolatedPlusDomSet, ⟨isolatedPlusDomSet_isDominatingSet,
    isolatedPlusDomSet_card.trans isolatedPlusBipartiteEightTwoGraph_dominationNumber.symm⟩,
    fun K hK ↦ ?_⟩
  obtain ⟨hinl, hK8⟩ := le_card_of_isDominatingSet hK.isDominatingSet
  have hdom8_num : eightTwoGraph.dominationNumber = 2 :=
    bipartiteExtremalGraph_dominationNumber (by decide : 2 ≤ 2) _ _
  have hU8 : eightTwoGraph.IsUniqueMinDominatingSet eightTwoDomSet :=
    bipartiteExtremalGraph_isUniqueMinDominatingSet (by decide : 2 ≤ 2) _ _
  have h2_le : 2 ≤ (K.preimage Sum.inr Sum.inr_injective.injOn).card := by
    rw [← hdom8_num]
    exact eightTwoGraph.dominationNumber_le_of_isDominatingSet hK8
  have himg_sub : insert (.inl ())
      ((K.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) ⊆ K := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage] at hz
    rcases hz with rfl | ⟨w, hw, rfl⟩
    · exact hinl
    · exact hw
  have hnot_mem : (Sum.inl () : Unit ⊕ EightTwoVert) ∉
      (K.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    simp
  have hcard_le := Finset.card_le_card himg_sub
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, hK.card_eq,
    isolatedPlusBipartiteEightTwoGraph_dominationNumber] at hcard_le
  have hpre_card : (K.preimage Sum.inr Sum.inr_injective.injOn).card = 2 := by omega
  have hpre_eq : K.preimage Sum.inr Sum.inr_injective.injOn = eightTwoDomSet :=
    hU8.unique ⟨hK8, hpre_card.trans hdom8_num.symm⟩
  have heq : isolatedPlusDomSet =
      insert (.inl ()) (eightTwoDomSet.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    simp [isolatedPlusDomSet]
  have hsub_K : isolatedPlusDomSet ⊆ K := by
    rw [heq, ← hpre_eq]
    exact himg_sub
  exact (Finset.eq_of_subset_of_card_le hsub_K
    (by rw [isolatedPlusDomSet_card, hK.card_eq,
      isolatedPlusBipartiteEightTwoGraph_dominationNumber])).symm

private lemma isolatedPlusBipartiteEightTwoGraph_ncard_edgeSet :
    isolatedPlusBipartiteEightTwoGraph.edgeSet.ncard = 12 := by
  have hedge_eq : isolatedPlusBipartiteEightTwoGraph.edgeSet =
      Sym2.map Sum.inr '' eightTwoGraph.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, Set.mem_image]
      refine ⟨fun huv ↦ ?_, ?_⟩
      · rcases u with ⟨⟩ | u <;> rcases v with ⟨⟩ | v
        · exact absurd huv id
        · exact absurd huv id
        · exact absurd huv id
        · exact ⟨s(u, v), huv, rfl⟩
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change s(Sum.inr a, Sum.inr b) = s(u, v) at heq
          simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact eightTwoGraph.symm.symm _ _ he'
  rw [hedge_eq, Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective),
    bipartiteExtremalGraph_ncard_edgeSet (by decide : 2 ≤ 2) (by decide)]
  decide

/-- Canonical equivalence identifying `Unit ⊕ EightTwoVert` with `Fin 9`. -/
noncomputable def isolatedPlusEquivFinNine : (Unit ⊕ EightTwoVert) ≃ Fin 9 :=
  (Equiv.sumCongr (Fintype.equivFin Unit) (bipartiteExtremalVertEquiv 8 2 (by decide))).trans
    (finSumFinEquiv.trans (finCongr (by decide)))

/-- The counterexample graph $K_1 \sqcup B_{8,2}$ transferred to `Fin 9`. -/
noncomputable def isolatedPlusBipartiteEightTwoFinGraph : SimpleGraph (Fin 9) :=
  isolatedPlusBipartiteEightTwoGraph.map isolatedPlusEquivFinNine

/-- Counterexample to the literal statement of Theorem 12 when isolated
vertices are not excluded: `isolatedPlusBipartiteEightTwoFinGraph` is a bipartite graph on `9`
vertices (`9 = 3 * 3`) with domination number `3` and a unique minimum dominating set, yet has
`12 > 10 = bipartiteDomBound 9 3` edges. -/
theorem exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound :
    ∃ G : SimpleGraph (Fin 9),
      G.IsBipartite ∧
      G.dominationNumber = 3 ∧
      G.HasUniqueMinDominatingSet ∧
      Fintype.card (Fin 9) = 3 * G.dominationNumber ∧
      bipartiteDomBound 9 3 < G.edgeSet.ncard := by
  let e : isolatedPlusBipartiteEightTwoGraph ≃g isolatedPlusBipartiteEightTwoFinGraph :=
    Iso.map isolatedPlusEquivFinNine isolatedPlusBipartiteEightTwoGraph
  refine ⟨isolatedPlusBipartiteEightTwoFinGraph, ?_, ?_, ?_, ?_, ?_⟩
  · exact isolatedPlusBipartiteEightTwoGraph_isBipartite.of_hom e.symm.toHom
  · exact e.dominationNumber_eq.symm.trans isolatedPlusBipartiteEightTwoGraph_dominationNumber
  · exact e.hasUniqueMinDominatingSet_iff.mp
      isolatedPlusBipartiteEightTwoGraph_hasUniqueMinDominatingSet
  · rw [e.dominationNumber_eq.symm.trans isolatedPlusBipartiteEightTwoGraph_dominationNumber]
    decide
  · have hmap : isolatedPlusBipartiteEightTwoFinGraph.edgeSet.ncard =
        isolatedPlusBipartiteEightTwoGraph.edgeSet.ncard := by
      simp only [Set.ncard_def]
      exact Nat.card_congr e.mapEdgeSet.symm
    rw [hmap, isolatedPlusBipartiteEightTwoGraph_ncard_edgeSet]
    decide

end ErratumTwo

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity check on Figure 1:
`bipartiteExtremalTenThreeGraph` on `Fin 10` is bipartite, has no isolated vertices, has domination
number `3`, has a unique minimum dominating set, is perfectly dominated, and attains
`bipartiteDomBound 10 3 = 15`. -/
theorem nonvacuity_figure_ten_three :
    bipartiteExtremalTenThreeGraph.IsBipartite ∧
      (∀ v, ∃ u, bipartiteExtremalTenThreeGraph.Adj v u) ∧
      bipartiteExtremalTenThreeGraph.dominationNumber = 3 ∧
      bipartiteExtremalTenThreeGraph.HasUniqueMinDominatingSet ∧
      bipartiteExtremalTenThreeGraph.IsPerfectlyDominated ∧
      bipartiteExtremalTenThreeGraph.edgeSet.ncard = 15 :=
  bipartiteExtremalTenThreeGraph_properties

/-- Joint non-vacuity check for the $\gamma = 2$ bound (Section 2.2) at $n = 8$: there exists a
bipartite graph on `Fin 8` without isolated vertices, with domination number `2` and a unique
minimum dominating set, attaining equality `12 = bipartiteDomBound 8 2`. -/
theorem nonvacuity_gamma_two_eight :
    ∃ G : SimpleGraph (Fin 8),
      G.IsBipartite ∧
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = 2 ∧
      G.HasUniqueMinDominatingSet ∧
      G.edgeSet.ncard = bipartiteDomBound 8 2 ∧
      G.edgeSet.ncard = 12 := by
  obtain ⟨G, hbip, hnoiso, hdom, hU, hedge⟩ :=
    exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound (by decide : 2 ≤ 2)
      (by decide : 3 * 2 ≤ 8)
  exact ⟨G, hbip, hnoiso, hdom, hU, hedge, hedge.trans (by decide)⟩

/-- Joint non-vacuity check for the $n = 3\gamma$ bound (Theorem 12) at
$(n, \gamma) = (9, 3)$: there exists a bipartite graph on `Fin 9` without isolated vertices, with
domination number `3` and a unique minimum dominating set, attaining equality `10 = m(9, 3)`. -/
theorem nonvacuity_order_three_gamma_nine :
    ∃ G : SimpleGraph (Fin 9),
      G.IsBipartite ∧
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = 3 ∧
      G.HasUniqueMinDominatingSet ∧
      G.edgeSet.ncard = bipartiteDomBound 9 3 ∧
      G.edgeSet.ncard = 10 := by
  obtain ⟨G, hbip, hnoiso, hdom, hU, hedge⟩ :=
    exists_isBipartite_hasUniqueMinDominatingSet_bipartiteDomBound (by decide : 2 ≤ 3)
      (by decide : 3 * 3 ≤ 9)
  exact ⟨G, hbip, hnoiso, hdom, hU, hedge, hedge.trans (by decide)⟩

/-- Joint non-vacuity check for Theorem 13 at
$(n, \gamma) = (10, 3)$: there exists a perfectly dominated, uniquely dominatable graph on `Fin 10`
without isolated vertices and with domination number `3`, attaining Fischermann's bound
`18 = fischermannBound 10 3`. -/
theorem nonvacuity_fischermann_ten_three :
    ∃ G : SimpleGraph (Fin 10),
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = 3 ∧
      G.HasUniqueMinDominatingSet ∧
      G.IsPerfectlyDominated ∧
      G.edgeSet.ncard = fischermannBound 10 3 ∧
      G.edgeSet.ncard = 18 := by
  obtain ⟨G, hnoiso, hdom, hU, hperf, hedge⟩ :=
    exists_isPerfectlyDominated_hasUniqueMinDominatingSet_fischermannBound (by decide : 2 ≤ 3)
      (by decide : 3 * 3 ≤ 10)
  exact ⟨G, hnoiso, hdom, hU, hperf, hedge, hedge.trans (by decide)⟩

end NonVacuity

end Papers.arxiv_2511_01719
