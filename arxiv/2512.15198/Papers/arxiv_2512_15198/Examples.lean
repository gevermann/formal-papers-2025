module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Nafar, Michael Römer, Lin Xie, "A
   Clustering-Based Variable Ordering Framework for Relaxed Decision Diagrams for Maximum
   Weighted Independent Set Problem", arXiv:2512.15198 (v1), https://arxiv.org/abs/2512.15198v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15198.ClusteringOrdering

/-!
# Worked Examples, Joint Non-Vacuity Witnesses, and Erratum Counterexample

This module formalizes concrete worked instances from Nafar, Römer, and Xie (`arXiv:2512.15198v1`):

- **Section 2.1, Fig. 1 (`figures/example.png`)**: The 5-vertex weighted graph `exampleGraph`
  (`v_1..v_5` as `0..4 : Fin 5`) with weights `![2, 3, 4, 5, 1]` and edges
  `{0,1}, {0,3}, {1,3}, {1,4}, {2,4}, {3,4}`, proving `{2, 3}` is the unique MWIS of weight `9`.
- **Section 2.1, Fig. 2 (`figures/exact_relax.png`)**: Exact top-down DD layers (widths
  `1, 2, 3, 3, 2, 1`), the canonical exact `MDD` (`width = 3`, `shortestValue = toDual 9`), the
  `W = 2` relaxed `MDD` `exampleRelaxedValid.toMDD`, and the diagram-exact `exampleRelaxedMDD`
  (via `exampleRelaxedDom`) under ordering `(0, 1, 4, 2, 3)` with walk `exampleRelaxedMDDPath`
  (`[false, true, true, true, true]`), node potential bound `≤ 13`, and `shortestValue = toDual 13`.
- **Sections 3 & 4 non-vacuity checks**: Joint witnesses for KMeans Voronoi clustering, `CbC`,
  `PaS`, `PaS-VO`, `minBaselineCompile`, Lloyd WCSS descent, `mwispPartialObjRelaxedMDD`,
  `mwispSortObjRestrictedMDD`, `mwispRestrictedWeightSortedMDD`, and `adaptiveClusterCount 100 100`.
- **Section 3.3 (line 390) erratum counterexamples**: For `W = 3` and `n = 4` on `erratumGraph`
  (`{0, 2}, {1, 3}`), `4 ≤ 2 * ⌈log₂ 3⌉` holds yet layer 2 and exact `MDD` width equal `4 > 3`,
  refuting exactness of `mwispSortObjRelaxedMDD` (for all `score`), `mwispPartialObjRelaxedMDD`,
  and `mwispSortObjRestrictedMDD`.

## Main declarations

- `exampleGraph`, `exampleWeights`, `exampleOptSet`, `exampleOptSet_isIndepSet`,
  `exampleOptSet_weight`, `exampleGraph_maxIndepSetWeight`, `exampleOptSet_unique`: Fig. 1.
- `exampleOrder`, `exampleExactLayers`, `exampleExactLayers_eq_unrelaxed`,
  `exampleExactMDD_isExact`, `exampleExactMDD_shortestValue`, `exampleExactMDD_width`: Fig. 2 exact.
- `exampleRelaxedLayers`, `exampleRelaxedValid`, `exampleRelaxed_isRelaxed`, `exampleRelaxed_width`,
  `exampleRelaxedPath`, `exampleRelaxedPath_weight`, `exampleRelaxed_dual_bound_witness`,
  `exampleRelaxedDom`, `exampleRelaxedMDD`, `exampleRelaxedMDDPath`, `exampleRelaxedMDDPath_labels`,
  `exampleRelaxedMDDPath_weight`, `exampleRelaxedMDD_isRelaxed`, `exampleRelaxedMDD_width`,
  `exampleRelaxedMDD_path_weight_le`, `exampleRelaxedMDD_shortestValue`: Fig. 2 `W = 2` relaxed.
- `examplePartition`, `exampleKMeansCenters`, `exampleKMeansPartition`,
  `exampleKMeansPartition_card_le`, `exampleKMeansPartition_nontrivial`, `example_cbc_nonvacuous`,
  `example_pas_and_pasvo_nonvacuous`, `adaptiveClusterCount_100_100`,
  `example_minBaseline_nonvacuous`, `example_kmeans_cbc_pas_nonvacuous`,
  `example_partialObj_and_restricted_nonvacuous`: joint non-vacuity checks for Sections 3 and 4.
- `erratum_w3_n4_condition_holds`, `erratumGraph`, `erratum_w3_n4_layer2_width`,
  `erratum_w3_n4_exceeds_W`, `erratum_w3_n4_exactMDD_width_gt`,
  `erratum_w3_n4_standing_hyps_witness`, `erratum_w3_n4_sortObj_not_isExact_forall`,
  `erratum_w3_n4_sortObj_not_isExact`, `erratum_w3_n4_partialObj_not_isExact`,
  `erratum_w3_n4_sortObjRestrict_not_isExact`: Section 3.3 (line 390) counterexamples.

## Source correspondence

Compiled source in `main.tex` (`arXiv:2512.15198v1`):

- Section 2.1, Fig. 1 (`figures/example.png`, lines 211–213): `exampleGraph`, `exampleWeights`,
  `exampleOptSet`, `exampleGraph_maxIndepSetWeight`, `exampleOptSet_unique`.
- Section 2.1, Fig. 2 (`figures/exact_relax.png`, lines 226–251): `exampleOrder`,
  `exampleExactLayers`, `exampleExactMDD_width`, `exampleRelaxedValid`, `exampleRelaxedDom`,
  `exampleRelaxedMDD`, `exampleRelaxedMDDPath_weight`, `exampleRelaxedMDD_shortestValue`.
- Sections 3.1–3.3 & Section 4 (lines 265–398, 405): `exampleKMeansPartition`,
  `example_cbc_nonvacuous`, `example_pas_and_pasvo_nonvacuous`, `example_minBaseline_nonvacuous`,
  `example_kmeans_cbc_pas_nonvacuous`, `example_partialObj_and_restricted_nonvacuous`,
  `adaptiveClusterCount_100_100`.
- Section 3.3 (line 390): `erratum_w3_n4_condition_holds`, `erratum_w3_n4_exceeds_W`,
  `erratum_w3_n4_exactMDD_width_gt`, `erratum_w3_n4_standing_hyps_witness`,
  `erratum_w3_n4_sortObj_not_isExact_forall`, `erratum_w3_n4_sortObj_not_isExact`,
  `erratum_w3_n4_partialObj_not_isExact`, `erratum_w3_n4_sortObjRestrict_not_isExact`.

## Formalization notes

See `Papers/arxiv_2512_15198/README.md` (`## Formalization Notes`) for the Section 3.3 (line 390)
bound `n ≤ 2 * ⌈log₂ W⌉` refuted by `erratum_w3_n4_exceeds_W`, `erratum_w3_n4_exactMDD_width_gt`,
`erratum_w3_n4_sortObj_not_isExact_forall`, `erratum_w3_n4_sortObj_not_isExact`,
`erratum_w3_n4_partialObj_not_isExact`, and `erratum_w3_n4_sortObjRestrict_not_isExact`.
-/

public section

namespace Papers.arxiv_2512_15198

open Optimization Optimization.DecisionDiagram

/-! ### Worked 5-Vertex Instance (Section 2.1, Fig. 1) -/

/-- Adjacency predicate for the 5-vertex graph in Fig. 1 (`0..4` correspond to `v_1..v_5`), with
edges `{0,1}, {0,3}, {1,3}, {1,4}, {2,4}, {3,4}`. -/
def exampleAdj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3)

/-- The 5-vertex weighted graph `G` from Fig. 1 (`figures/example.png`). -/
def exampleGraph : SimpleGraph (Fin 5) where
  Adj u v := exampleAdj u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

instance : DecidableRel exampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exampleAdj u v = true))

/-- Vertex weights `[w(v_1), w(v_2), w(v_3), w(v_4), w(v_5)] = [2, 3, 4, 5, 1]` from Fig. 1. -/
def exampleWeights : Fin 5 → ℕ := ![2, 3, 4, 5, 1]

/-- The optimal independent set `{v_3, v_4}` (`{2, 3} : Finset (Fin 5)`) in Fig. 1. -/
def exampleOptSet : Finset (Fin 5) := {2, 3}

/-- `{2, 3}` is an independent set in `exampleGraph`. -/
theorem exampleOptSet_isIndepSet : exampleGraph.IsIndepSet (exampleOptSet : Set (Fin 5)) := by
  intro u hu v hv huv hadj
  fin_cases u <;> fin_cases v <;> simp_all [exampleOptSet, exampleGraph, exampleAdj]

/-- The weight of `exampleOptSet` is `w(v_3) + w(v_4) = 4 + 5 = 9`. -/
theorem exampleOptSet_weight : mwispWeight exampleWeights exampleOptSet = 9 := by
  rw [mwispWeight_def]; decide

/-- The maximum weighted independent set value of `exampleGraph` is `9` (Section 2.1, line 226). -/
theorem exampleGraph_maxIndepSetWeight : exampleGraph.maxIndepSetWeight exampleWeights = 9 := by
  apply le_antisymm
  · rw [SimpleGraph.maxIndepSetWeight_le_iff]
    intro I hI
    have hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → exampleAdj u v = false :=
      fun u hu v hv huv ↦ by simpa [exampleGraph] using hI hu hv huv
    revert I; decide
  · rw [← exampleOptSet_weight]
    exact mwispWeight_le_maxIndepSetWeight exampleWeights exampleOptSet_isIndepSet

/-- `{v_3, v_4}` (`{2, 3}`) is the unique independent set of `exampleGraph` attaining weight `9`. -/
theorem exampleOptSet_unique (I : Finset (Fin 5))
    (hI : exampleGraph.IsIndepSet (I : Set (Fin 5)))
    (hw : mwispWeight exampleWeights I = 9) : I = exampleOptSet := by
  rw [mwispWeight_def] at hw
  have hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → exampleAdj u v = false :=
    fun u hu v hv huv ↦ by simpa [exampleGraph] using hI hu hv huv
  revert I; decide

/-! ### Exact and Width-`2` Relaxed Decision Diagrams (Section 2.1, Fig. 2) -/

/-- Variable ordering `(x_1, x_2, x_3, x_4, x_5) = (v_1, v_2, v_5, v_3, v_4)` (`(0, 1, 4, 2, 3)`)
used in Fig. 2 (`figures/exact_relax.png`). -/
def exampleOrder : Fin 5 ≃ Fin 5 where
  toFun := ![0, 1, 4, 2, 3]
  invFun := ![0, 1, 3, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- Exact DD layers `0..5` shown on the left side of Fig. 2 (widths `1, 2, 3, 3, 2, 1`). -/
def exampleExactLayers : Fin 6 → Finset (Finset (Fin 5))
  | 0 => {{0, 1, 2, 3, 4}}
  | 1 => {{1, 2, 3, 4}, {2, 4}}
  | 2 => {{2, 3, 4}, {2}, {2, 4}}
  | 3 => {{2, 3}, ∅, {2}}
  | 4 => {{3}, ∅}
  | 5 => {∅}

/-- The unrelaxed top-down DP compilation of `mwispDP exampleGraph exampleWeights exampleOrder`
matches `exampleExactLayers` at every layer `0..5`. -/
theorem exampleExactLayers_eq_unrelaxed (k : Fin 6) :
    (mwispDP exampleGraph exampleWeights exampleOrder).compileTopDownStates
      5 (fun S ↦ S) k.1 (Nat.lt_succ_iff.mp k.2) = exampleExactLayers k := by
  fin_cases k
  · rw [DPFormulation.compileTopDownStates_zero]; rfl
  all_goals
    simp only [DPFormulation.compileTopDownStates_succ, DPFormulation.compileTopDownStates_zero,
      DPFormulation.buildLayerStates_def, RecursiveFormulation.rawNextStates_def]
    decide

/-- The canonical exact `MDD` for the Fig. 2 instance is an exact MDD for MWISP. -/
theorem exampleExactMDD_isExact :
    (mwispDP exampleGraph exampleWeights exampleOrder).exactMDD.IsExact
      (mwispFeasibleSet exampleGraph exampleOrder)
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights exampleOrder) :=
  mwispDP_exactMDD_isExact exampleGraph exampleWeights exampleOrder

/-- The shortest-path value of the exact `MDD` for the Fig. 2 instance equals `toDual 9`. -/
theorem exampleExactMDD_shortestValue :
    (mwispDP exampleGraph exampleWeights exampleOrder).exactMDD.shortestValue =
      ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  rw [mwispDP_exactMDD_shortestValue_eq, exampleGraph_maxIndepSetWeight]

private lemma list_idxOf_injOn {α : Type*} [DecidableEq α] (S : Finset α) :
    Set.InjOn (fun s ↦ S.toList.idxOf s) S := fun a ha b hb heq ↦ by
  have hga := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr ha))
  have hgb := List.getElem_idxOf (List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hb))
  rw [← hga, ← hgb]; simp only [heq]

private lemma mwispDP_exactMDD_layerWidth_eq {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (σ : Fin n ≃ V) (i : Fin (n + 1)) :
    (mwispDP G w σ).exactMDD.layerWidth i =
      (if hlt : i.1 < n then (mwispDP G w σ).compileTopDownStates n id i.1 (Nat.le_of_lt hlt)
       else {(Finset.univ : Finset V)}).card := by
  let dp := mwispDP G w σ
  have hlw : dp.exactMDD.layerWidth i = ((dp.exactLayers).layers i).card :=
    @ValidRelaxedLayers.toMDDWith_layerWidth_eq n (Finset V) ℕ _ _ _ dp
      (Classical.typeDecidableEq ℕ) dp.exactLayers _ _ (fun _ ↦ list_idxOf_injOn _) i
  rw [hlw, DPFormulation.exactLayers_layers_eq]
  by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt, dite_eq_left hlt,
      mwispDP_compileTopDownStates_id_eq G w σ 0 i.1 (Nat.le_of_lt hlt),
      mwispDP_compileTopDownStates_id_eq G w σ n i.1 (Nat.le_of_lt hlt)]
  · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl

private lemma exampleExactMDD_layerWidth (i : Fin 6) :
    (mwispDP exampleGraph exampleWeights exampleOrder).exactMDD.layerWidth i =
      (exampleExactLayers i).card := by
  rw [mwispDP_exactMDD_layerWidth_eq]
  by_cases hlt : i.1 < 5
  · rw [dite_eq_left hlt]; exact congrArg Finset.card (exampleExactLayers_eq_unrelaxed i)
  · have hi5 : i = 5 := Fin.ext (by omega)
    subst hi5; rw [dite_eq_right hlt]; decide

/-- The exact `MDD` for the Fig. 2 instance has maximum layer width `3`. -/
theorem exampleExactMDD_width :
    (mwispDP exampleGraph exampleWeights exampleOrder).exactMDD.width = 3 := by
  rw [MDD.width_def]
  have hsup : (Finset.univ.sup
      (mwispDP exampleGraph exampleWeights exampleOrder).exactMDD.layerWidth) =
      (Finset.univ.sup fun i : Fin 6 ↦ (exampleExactLayers i).card) :=
    Finset.sup_congr rfl fun i _ ↦ exampleExactMDD_layerWidth i
  rw [hsup]; decide

/-- Width-`W = 2` relaxed DD layers `0..5` shown on the right side of Fig. 2 (widths
`1, 2, 2, 2, 1, 1`). -/
def exampleRelaxedLayers : Fin 6 → Finset (Finset (Fin 5))
  | 0 => {{0, 1, 2, 3, 4}}
  | 1 => {{1, 2, 3, 4}, {2, 4}}
  | 2 => {{2, 3, 4}, {2, 4}}
  | 3 => {{2, 3}, {2}}
  | 4 => {{3}}
  | 5 => {∅}

/-- Every layer of `exampleRelaxedLayers` has width at most `W = 2`. -/
theorem exampleRelaxedLayers_width_le_two (k : Fin 6) : (exampleRelaxedLayers k).card ≤ 2 := by
  fin_cases k <;> decide

private lemma exampleRelaxed_step_sub :
    ∀ (k : Fin 5) (s : Finset (Fin 5)), s ∈ exampleRelaxedLayers k.castSucc →
      ∀ d ∈ (mwispDP exampleGraph exampleWeights exampleOrder).feasibleActions k s,
        ∃ s' ∈ exampleRelaxedLayers k.succ,
          (mwispDP exampleGraph exampleWeights exampleOrder).transition k s d ⊆ s' := by
  simp only [mwispDP_feasibleActions, mwispDP_transition]; decide

/-- Certificate that `exampleRelaxedLayers` defines valid relaxed layers for
`mwispDP exampleGraph exampleWeights exampleOrder` (Fig. 2, right side). -/
def exampleRelaxedValid :
    ValidRelaxedLayers (mwispDP exampleGraph exampleWeights exampleOrder) where
  layers := exampleRelaxedLayers
  terminalState := ∅
  root_eq := by decide
  terminal_eq := by decide
  step_valid k s hs d hd := by
    obtain ⟨s', hs'mem, hsub⟩ := exampleRelaxed_step_sub k s hs d hd
    exact ⟨s', hs'mem, mwispDP_stepDominatesAt_of_subset
      exampleGraph exampleWeights exampleOrder (k.1 + 1) hsub⟩

/-- The `W = 2` relaxed `MDD` from Fig. 2 is a valid relaxed MDD for MWISP under `exampleOrder`. -/
theorem exampleRelaxed_isRelaxed :
    exampleRelaxedValid.toMDD.IsRelaxed
      (mwispFeasibleSet exampleGraph exampleOrder)
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights exampleOrder) := by
  rw [← mwispDP_feasibleSet_eq exampleGraph exampleWeights exampleOrder,
    ← mwispDP_objectiveFn_eq exampleGraph exampleWeights exampleOrder]
  exact exampleRelaxedValid.isRelaxed

/-- The `W = 2` relaxed `MDD` from Fig. 2 has maximum layer width `2`. -/
theorem exampleRelaxed_width : exampleRelaxedValid.toMDD.width = 2 := by
  rw [MDD.width_def]
  have hsup : Finset.univ.sup exampleRelaxedValid.toMDD.layerWidth =
      Finset.univ.sup (fun i : Fin 6 ↦ (exampleRelaxedLayers i).card) :=
    Finset.sup_congr rfl fun i _ ↦ ValidRelaxedLayers.toMDD_layerWidth_eq exampleRelaxedValid i
  rw [hsup]; decide

private noncomputable def exampleRelaxedVertex (m : Fin 6) (s : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers m) : exampleRelaxedValid.toMDD.Vertex :=
  ⟨(m, (exampleRelaxedLayers m).toList.idxOf s),
    exampleRelaxedValid.toMDD.mem_vertexFinset_of_mem_nodes (Finset.mem_image_of_mem _ hs)⟩

private lemma exampleRelaxed_arc_mem (k : Fin 5) (s s' : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers k.castSucc)
    (d : Bool) (hd : d ∈ (mwispDP exampleGraph exampleWeights exampleOrder).feasibleActions k s)
    (hs' : s' ∈ exampleRelaxedLayers k.succ)
    (hsub : (mwispDP exampleGraph exampleWeights exampleOrder).transition k s d ⊆ s') :
    (⟨(exampleRelaxedLayers k.castSucc).toList.idxOf s,
      (exampleRelaxedLayers k.succ).toList.idxOf s', d,
      OrderDual.toDual ((mwispDP exampleGraph exampleWeights exampleOrder).reward k s d)⟩ :
      MDArc Bool ℕᵒᵈ) ∈ exampleRelaxedValid.toMDD.arcs k := by
  let dp := mwispDP exampleGraph exampleWeights exampleOrder
  let nid : Fin 6 → Finset (Fin 5) → ℕ := fun i u ↦ (exampleRelaxedValid.layers i).toList.idxOf u
  let dom : Fin 5 → Finset (Fin 5) → Finset (Fin 5) → Bool :=
    fun j t u' ↦ @decide (dp.StepDominatesAt (j.1 + 1) t u') (Classical.propDecidable _)
  have harc : (⟨nid k.castSucc s, nid k.succ s', d,
      OrderDual.toDual (dp.reward k s d)⟩ : MDArc Bool ℕᵒᵈ) ∈
      (@ValidRelaxedLayers.toMDDWith 5 (Finset (Fin 5)) ℕ _ _ _ dp
        (Classical.typeDecidableEq ℕ) exampleRelaxedValid nid dom).arcs k := by
    rw [@ValidRelaxedLayers.mem_toMDDWith_arcs_iff 5 (Finset (Fin 5)) ℕ _ _ _ dp
      (Classical.typeDecidableEq ℕ) exampleRelaxedValid nid dom k]
    refine ⟨s, hs, d, hd, s', hs', ?_, rfl⟩
    exact @decide_eq_true _ (Classical.propDecidable _)
      (mwispDP_stepDominatesAt_of_subset exampleGraph exampleWeights exampleOrder (k.1 + 1) hsub)
  exact harc

private noncomputable def exampleRelaxedStep (k : Fin 5) (s s' : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers k.castSucc)
    (d : Bool) (hd : d ∈ (mwispDP exampleGraph exampleWeights exampleOrder).feasibleActions k s)
    (hs' : s' ∈ exampleRelaxedLayers k.succ)
    (hsub : (mwispDP exampleGraph exampleWeights exampleOrder).transition k s d ⊆ s') :
    exampleRelaxedVertex k.castSucc s hs ⟶ exampleRelaxedVertex k.succ s' hs' :=
  MDD.Arrow.mk' k _ (exampleRelaxed_arc_mem k s s' hs d hd hs' hsub) rfl rfl

private lemma exampleRelaxed_root_eq :
    exampleRelaxedVertex 0 {0, 1, 2, 3, 4} (by decide) = exampleRelaxedValid.toMDD.rootNode :=
  Subtype.ext (Prod.ext rfl rfl)

private lemma exampleRelaxed_term_eq :
    exampleRelaxedVertex 5 ∅ (by decide) = exampleRelaxedValid.toMDD.termNode :=
  Subtype.ext (Prod.ext rfl rfl)

private noncomputable def exampleRelaxedWalk :
    Quiver.Path (exampleRelaxedVertex 0 {0, 1, 2, 3, 4} (by decide))
      (exampleRelaxedVertex 5 ∅ (by decide)) :=
  let e0 := exampleRelaxedStep 0 {0, 1, 2, 3, 4} {1, 2, 3, 4}
    (by decide) false (by decide) (by decide) (by decide)
  let e1 := exampleRelaxedStep 1 {1, 2, 3, 4} {2, 3, 4} (by decide) true
    (by decide) (by decide) (by decide)
  let e2 := exampleRelaxedStep 2 {2, 3, 4} {2, 3} (by decide) true
    (by decide) (by decide) (by decide)
  let e3 := exampleRelaxedStep 3 {2, 3} {3} (by decide) true (by decide) (by decide) (by decide)
  let e4 := exampleRelaxedStep 4 {3} ∅ (by decide) true (by decide) (by decide) (by decide)
  ((((Quiver.Path.nil.cons e0).cons e1).cons e2).cons e3).cons e4

/-- The `r-t` walk `[x_1=false, x_2=true, x_3=true, x_4=true, x_5=true]` in the `W = 2` relaxed
`MDD` of Fig. 2 (right side) achieving dual bound `13`. -/
noncomputable def exampleRelaxedPath :
    Quiver.Path exampleRelaxedValid.toMDD.rootNode exampleRelaxedValid.toMDD.termNode :=
  exampleRelaxed_root_eq ▸ exampleRelaxed_term_eq ▸ exampleRelaxedWalk

private lemma addWeight_cast {V : Type*} [Quiver V] {W : Type*} [AddCommMonoid W]
    (wt : ∀ {u v : V}, (u ⟶ v) → W) {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : Quiver.Path u₁ v₁) :
    (hu ▸ hv ▸ p : Quiver.Path u₂ v₂).addWeight wt = p.addWeight wt := by
  subst hu; subst hv; rfl

/-- The walk `exampleRelaxedPath` in the `W = 2` relaxed `MDD` has weight `13` (Section 2.2,
line 250). -/
theorem exampleRelaxedPath_weight :
    OrderDual.ofDual (exampleRelaxedPath.addWeight exampleRelaxedValid.toMDD.arcWeight) = 13 := by
  have hcast : exampleRelaxedPath.addWeight exampleRelaxedValid.toMDD.arcWeight =
      exampleRelaxedWalk.addWeight exampleRelaxedValid.toMDD.arcWeight :=
    addWeight_cast (fun {u v} ↦ exampleRelaxedValid.toMDD.arcWeight)
      exampleRelaxed_root_eq exampleRelaxed_term_eq exampleRelaxedWalk
  rw [hcast]; dsimp only [exampleRelaxedWalk, exampleRelaxedStep]
  simp only [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil]; decide

/-- The walk `exampleRelaxedPath` witnesses the dual upper bound `9 ≤ 13` on `exampleGraph`
(Section 2.2, line 250). -/
theorem exampleRelaxed_dual_bound_witness :
    9 ≤ OrderDual.ofDual (exampleRelaxedPath.addWeight exampleRelaxedValid.toMDD.arcWeight) := by
  rw [exampleRelaxedPath_weight]; decide

/-- Exact arc-redirection predicate for the `W = 2` relaxed `MDD` in Fig. 2 (right side):
redirects `{2}` to `{2, 3, 4}` at layer `1 → 2`, redirects `∅` to `{2, 3}` at layer `2 → 3`, and
allows all layer-`3, 4` transitions into the singleton target layers `{{3}}` and `{∅}`. -/
def exampleRelaxedDom : Fin 5 → Finset (Fin 5) → Finset (Fin 5) → Bool
  | 0, t, s' => decide (t = s')
  | 1, t, s' => if t = {2} then decide (s' = {2, 3, 4}) else decide (t = s')
  | 2, t, s' => if t = ∅ then decide (s' = {2, 3}) else decide (t = s')
  | 3, _, _ => true
  | 4, _, _ => true

/-- The exact `W = 2` relaxed `MDD` from Fig. 2 (right side), built with `exampleRelaxedDom` so
its arc set matches the diagram exactly. -/
noncomputable def exampleRelaxedMDD : MDD 5 Bool ℕᵒᵈ :=
  exampleRelaxedValid.toMDDWith (fun i s ↦ (exampleRelaxedLayers i).toList.idxOf s)
    exampleRelaxedDom

private noncomputable def exampleRelaxedMDDVertex (m : Fin 6) (s : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers m) : exampleRelaxedMDD.Vertex :=
  ⟨(m, (exampleRelaxedLayers m).toList.idxOf s),
    exampleRelaxedMDD.mem_vertexFinset_of_mem_nodes (Finset.mem_image_of_mem _ hs)⟩

private lemma exampleRelaxedMDD_arc_mem (k : Fin 5) (s s' : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers k.castSucc)
    (d : Bool) (hd : d ∈ (mwispDP exampleGraph exampleWeights exampleOrder).feasibleActions k s)
    (hs' : s' ∈ exampleRelaxedLayers k.succ)
    (hdom : exampleRelaxedDom k
      ((mwispDP exampleGraph exampleWeights exampleOrder).transition k s d) s' = true) :
    (⟨(exampleRelaxedLayers k.castSucc).toList.idxOf s,
      (exampleRelaxedLayers k.succ).toList.idxOf s', d,
      OrderDual.toDual ((mwispDP exampleGraph exampleWeights exampleOrder).reward k s d)⟩ :
      MDArc Bool ℕᵒᵈ) ∈ exampleRelaxedMDD.arcs k := by
  rw [exampleRelaxedMDD, ValidRelaxedLayers.mem_toMDDWith_arcs_iff]
  exact ⟨s, hs, d, hd, s', hs', hdom, rfl⟩

private noncomputable def exampleRelaxedMDDStep (k : Fin 5) (s s' : Finset (Fin 5))
    (hs : s ∈ exampleRelaxedLayers k.castSucc)
    (d : Bool) (hd : d ∈ (mwispDP exampleGraph exampleWeights exampleOrder).feasibleActions k s)
    (hs' : s' ∈ exampleRelaxedLayers k.succ)
    (hdom : exampleRelaxedDom k
      ((mwispDP exampleGraph exampleWeights exampleOrder).transition k s d) s' = true) :
    exampleRelaxedMDDVertex k.castSucc s hs ⟶ exampleRelaxedMDDVertex k.succ s' hs' :=
  MDD.Arrow.mk' k _ (exampleRelaxedMDD_arc_mem k s s' hs d hd hs' hdom) rfl rfl

private lemma exampleRelaxedMDD_root_eq :
    exampleRelaxedMDDVertex 0 {0, 1, 2, 3, 4} (by decide) = exampleRelaxedMDD.rootNode :=
  Subtype.ext (Prod.ext rfl rfl)

private lemma exampleRelaxedMDD_term_eq :
    exampleRelaxedMDDVertex 5 ∅ (by decide) = exampleRelaxedMDD.termNode :=
  Subtype.ext (Prod.ext rfl rfl)

private noncomputable def exampleRelaxedMDDWalk :
    Quiver.Path (exampleRelaxedMDDVertex 0 {0, 1, 2, 3, 4} (by decide))
      (exampleRelaxedMDDVertex 5 ∅ (by decide)) :=
  let e0 := exampleRelaxedMDDStep 0 {0, 1, 2, 3, 4} {1, 2, 3, 4}
    (by decide) false (by decide) (by decide) (by decide)
  let e1 := exampleRelaxedMDDStep 1 {1, 2, 3, 4} {2, 3, 4} (by decide) true
    (by decide) (by decide) (by decide)
  let e2 := exampleRelaxedMDDStep 2 {2, 3, 4} {2, 3} (by decide) true
    (by decide) (by decide) (by decide)
  let e3 := exampleRelaxedMDDStep 3 {2, 3} {3} (by decide) true (by decide) (by decide) (by decide)
  let e4 := exampleRelaxedMDDStep 4 {3} ∅ (by decide) true (by decide) (by decide) (by decide)
  ((((Quiver.Path.nil.cons e0).cons e1).cons e2).cons e3).cons e4

/-- The `r-t` walk `[false, true, true, true, true]` in `exampleRelaxedMDD` (Fig. 2, right side)
achieving dual upper bound `13`. -/
noncomputable def exampleRelaxedMDDPath :
    Quiver.Path exampleRelaxedMDD.rootNode exampleRelaxedMDD.termNode :=
  exampleRelaxedMDD_root_eq ▸ exampleRelaxedMDD_term_eq ▸ exampleRelaxedMDDWalk

private lemma pathLabels_cast {n : ℕ} {L K : Type*} (M : MDD n L K)
    {u₁ u₂ v₁ v₂ : M.Vertex} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Quiver.Path u₁ v₁) :
    M.pathLabels (hu ▸ hv ▸ p : Quiver.Path u₂ v₂) = M.pathLabels p := by
  subst hu; subst hv; rfl

/-- The walk `exampleRelaxedMDDPath` carries labels `[false, true, true, true, true]`. -/
theorem exampleRelaxedMDDPath_labels :
    exampleRelaxedMDD.pathLabels exampleRelaxedMDDPath = [false, true, true, true, true] := by
  rw [exampleRelaxedMDDPath, pathLabels_cast exampleRelaxedMDD exampleRelaxedMDD_root_eq
    exampleRelaxedMDD_term_eq exampleRelaxedMDDWalk]
  simp only [exampleRelaxedMDDWalk, exampleRelaxedMDDStep, MDD.pathLabels_cons, MDD.pathLabels_nil]
  rfl

/-- The walk `exampleRelaxedMDDPath` in `exampleRelaxedMDD` has weight `13` (`main.tex:250`). -/
theorem exampleRelaxedMDDPath_weight :
    OrderDual.ofDual (exampleRelaxedMDDPath.addWeight exampleRelaxedMDD.arcWeight) = 13 := by
  have hcast : exampleRelaxedMDDPath.addWeight exampleRelaxedMDD.arcWeight =
      exampleRelaxedMDDWalk.addWeight exampleRelaxedMDD.arcWeight :=
    addWeight_cast (fun {u v} ↦ exampleRelaxedMDD.arcWeight)
      exampleRelaxedMDD_root_eq exampleRelaxedMDD_term_eq exampleRelaxedMDDWalk
  rw [hcast]; dsimp only [exampleRelaxedMDDWalk, exampleRelaxedMDDStep]
  simp only [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil]; decide

/-- `exampleRelaxedMDD` is a valid relaxed `MDD` for MWISP under `exampleOrder`. -/
theorem exampleRelaxedMDD_isRelaxed :
    exampleRelaxedMDD.IsRelaxed
      (mwispFeasibleSet exampleGraph exampleOrder)
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights exampleOrder) := by
  let dp := mwispDP exampleGraph exampleWeights exampleOrder
  let nid : Fin 6 → Finset (Fin 5) → ℕ := fun i s ↦ (exampleRelaxedLayers i).toList.idxOf s
  let dom' : Fin 5 → Finset (Fin 5) → Finset (Fin 5) → Bool :=
    fun k t s' ↦ exampleRelaxedDom k t s' && decide (t ⊆ s' ∨ k.1 + 1 = 5)
  have hEq : exampleRelaxedValid.toMDDWith nid dom' = exampleRelaxedMDD := by
    refine MDD.ext rfl rfl rfl rfl rfl (funext fun k ↦ Finset.ext fun a ↦ ?_)
    simp only [exampleRelaxedMDD, ValidRelaxedLayers.mem_toMDDWith_arcs_iff]
    constructor
    · rintro ⟨s, hs, d, hd, s', hs', hdom, rfl⟩
      exact ⟨s, hs, d, hd, s', hs', (Bool.and_eq_true _ _).mp hdom |>.1, rfl⟩
    · rintro ⟨s, hs, d, hd, s', hs', hdom, rfl⟩
      have hok : ∀ (j : Fin 5), ∀ u ∈ exampleRelaxedLayers j.castSucc,
          ∀ b ∈ dp.feasibleActions j u, ∀ v ∈ exampleRelaxedLayers j.succ,
          exampleRelaxedDom j (dp.transition j u b) v = true →
            dp.transition j u b ⊆ v ∨ j.1 + 1 = 5 := by
        simp only [dp, mwispDP_feasibleActions, mwispDP_transition]; decide
      exact ⟨s, hs, d, hd, s', hs',
        (Bool.and_eq_true _ _).mpr ⟨hdom, decide_eq_true (hok k s hs d hd s' hs' hdom)⟩, rfl⟩
  rw [← hEq, ← mwispDP_feasibleSet_eq exampleGraph exampleWeights exampleOrder,
    ← mwispDP_objectiveFn_eq exampleGraph exampleWeights exampleOrder]
  refine exampleRelaxedValid.toMDDWith_isRelaxed nid dom' ?_ ?_
  · intro k t s' h
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2 with hsub | hlast
    · exact mwispDP_stepDominatesAt_of_subset _ _ _ _ hsub
    · rw [hlast]; exact DPFormulation.stepDominatesAt_last _ _ _
  · intro k s hs d hd
    have hstep : ∀ (j : Fin 5), ∀ u ∈ exampleRelaxedLayers j.castSucc,
        ∀ b ∈ dp.feasibleActions j u, ∃ v ∈ exampleRelaxedLayers j.succ,
          dom' j (dp.transition j u b) v = true := by
      simp only [dom', dp, mwispDP_feasibleActions, mwispDP_transition]; decide
    exact hstep k s hs d hd

/-- `exampleRelaxedMDD` has maximum layer width `2`. -/
theorem exampleRelaxedMDD_width : exampleRelaxedMDD.width = 2 := by
  rw [MDD.width_def]
  have hsup : Finset.univ.sup exampleRelaxedMDD.layerWidth =
      Finset.univ.sup (fun i : Fin 6 ↦ (exampleRelaxedLayers i).card) :=
    Finset.sup_congr rfl fun i _ ↦ ValidRelaxedLayers.toMDDWith_layerWidth_eq
      exampleRelaxedValid _ _ (fun _ ↦ list_idxOf_injOn _) i
  rw [hsup]; decide

private def exampleRelaxedPotential : Fin 6 → Finset (Fin 5) → ℕ
  | 0, _ => 0
  | 1, s => if s = {2, 4} then 2 else 0
  | 2, s => if s = {2, 3, 4} then 3 else 2
  | 3, s => if s = {2, 3} then 4 else 2
  | 4, _ => 8
  | 5, _ => 13

private lemma exampleRelaxedMDD_path_potential_le {u : exampleRelaxedMDD.Vertex}
    (q : Quiver.Path exampleRelaxedMDD.rootNode u) :
    ∃ s ∈ exampleRelaxedLayers u.1.1,
      u.1.2 = (exampleRelaxedLayers u.1.1).toList.idxOf s ∧
        OrderDual.ofDual (q.addWeight exampleRelaxedMDD.arcWeight) ≤
          exampleRelaxedPotential u.1.1 s := by
  let dp := mwispDP exampleGraph exampleWeights exampleOrder
  have hpot : ∀ (k : Fin 5), ∀ s ∈ exampleRelaxedLayers k.castSucc,
      ∀ d ∈ dp.feasibleActions k s, ∀ s' ∈ exampleRelaxedLayers k.succ,
      exampleRelaxedDom k (dp.transition k s d) s' = true →
        exampleRelaxedPotential k.castSucc s + dp.reward k s d ≤
          exampleRelaxedPotential k.succ s' := by
    simp only [dp, mwispDP_feasibleActions, mwispDP_transition, mwispDP_reward]; decide
  induction q with
  | nil => refine ⟨{0, 1, 2, 3, 4}, by decide, rfl, by simp [Quiver.Path.addWeight_nil]⟩
  | @cons u v q e ih =>
      rcases ih with ⟨s₀, hs₀, hu_eq, hw_q⟩
      let k : Fin 5 := exampleRelaxedMDD.arrowStep e
      have hcast : k.castSucc = u.1.1 := congrArg Prod.fst (exampleRelaxedMDD.arrow_castSucc_src e)
      have hsucc : k.succ = v.1.1 := congrArg Prod.fst (exampleRelaxedMDD.arrow_succ_dst e)
      obtain ⟨s, hs, d, hd, s', hs', hdom, harc⟩ :=
        (exampleRelaxedValid.mem_toMDDWith_arcs_iff _ exampleRelaxedDom k
          (exampleRelaxedMDD.arrowArc e)).mp (exampleRelaxedMDD.arrowArc_mem e)
      obtain rfl : s = s₀ := list_idxOf_injOn (exampleRelaxedLayers k.castSucc) hs (hcast ▸ hs₀)
        (by have h1 : (exampleRelaxedLayers k.castSucc).toList.idxOf s = u.1.2 := by
              have h1' := congrArg Prod.snd (exampleRelaxedMDD.arrow_castSucc_src e)
              rwa [← harc] at h1'
            dsimp only; rw [h1, hu_eq, hcast])
      have hdst : (exampleRelaxedLayers k.succ).toList.idxOf s' = v.1.2 := by
        have h1 := congrArg Prod.snd (exampleRelaxedMDD.arrow_succ_dst e); rwa [← harc] at h1
      have hw_e : OrderDual.ofDual (exampleRelaxedMDD.arcWeight e) = dp.reward k s d := by
        change OrderDual.ofDual (exampleRelaxedMDD.arrowArc e).val = dp.reward k s d
        rw [← harc]; rfl
      refine ⟨s', hsucc ▸ hs', by rw [← hdst, hsucc], ?_⟩
      rw [Quiver.Path.addWeight_cons]
      change OrderDual.ofDual (q.addWeight exampleRelaxedMDD.arcWeight) +
          OrderDual.ofDual (exampleRelaxedMDD.arcWeight e) ≤ exampleRelaxedPotential v.1.1 s'
      rw [hw_e, ← hsucc]; rw [← hcast] at hw_q
      exact (Nat.add_le_add_right hw_q _).trans (hpot k s hs d hd s' hs' hdom)

/-- Every root-to-terminal walk in `exampleRelaxedMDD` has weight at most `13`. -/
theorem exampleRelaxedMDD_path_weight_le
    (p : Quiver.Path exampleRelaxedMDD.rootNode exampleRelaxedMDD.termNode) :
    OrderDual.ofDual (p.addWeight exampleRelaxedMDD.arcWeight) ≤ 13 := by
  obtain ⟨s, _, _, hle⟩ := exampleRelaxedMDD_path_potential_le p
  have hterm : exampleRelaxedMDD.termNode.1.1 = 5 := by
    have hFull : exampleRelaxedMDD.IsFull :=
      exampleRelaxedValid.toMDDWith_isFull _ exampleRelaxedDom
    rw [MDD.termNode_val, hFull.termLayer_eq]; rfl
  rw [hterm] at hle; exact hle

/-- The shortest-path value of `exampleRelaxedMDD` equals `toDual 13` (`main.tex:250`). -/
theorem exampleRelaxedMDD_shortestValue :
    exampleRelaxedMDD.shortestValue = ((OrderDual.toDual 13 : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  apply le_antisymm
  · rw [← exampleRelaxedMDDPath_weight]
    exact exampleRelaxedMDD.shortestValue_le_pathWeight exampleRelaxedMDDPath
  · rw [MDD.shortestValue_def, MDD.shortestDist_def]
    exact (exampleRelaxedMDD.isConservativeWeight.le_shortestPathDist_iff).mpr fun p ↦
      WithTop.coe_le_coe.mpr (OrderDual.toDual_le_toDual.mpr (exampleRelaxedMDD_path_weight_le p))


/-! ### Joint Non-Vacuity Witnesses for KMeans, CbC, PaS, PaS-VO, and Cluster Policies -/

/-- Non-trivial 2-cluster partition `{{0, 1, 2}, {3, 4}}` of `Finset.univ : Finset (Fin 5)`. -/
def examplePartition : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 1, 2}, {3, 4}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Two Euclidean feature centers `(2, 2)` and `(3, 5)` in `EuclideanSpace ℝ (Fin 2)` for
clustering `exampleGraph` under `mwispFeaturePoint`. -/
noncomputable def exampleKMeansCenters : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 2],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 5]]

/-- Voronoi `Finpartition` of `exampleGraph` induced by `exampleKMeansCenters`. -/
noncomputable def exampleKMeansPartition : Finpartition (Finset.univ : Finset (Fin 5)) :=
  mwispVoronoiFinpartition exampleGraph exampleWeights exampleKMeansCenters

/-- The KMeans Voronoi partition `exampleKMeansPartition` has at most `2` nonempty clusters. -/
theorem exampleKMeansPartition_card_le : exampleKMeansPartition.parts.card ≤ 2 :=
  mwispVoronoiFinpartition_card_le exampleGraph exampleWeights exampleKMeansCenters

private lemma dist_sq_fin2 (a b c d : ℝ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] -
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![c, d]‖ ^ 2 =
      (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma mem_mwispVoronoiFinpartition_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) {k : ℕ}
    (μ : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (c : Fin (k + 1)) (v : V)
    (hv : mwispVoronoiAssign G w μ v = c) :
    ProbabilityTheory.voronoiCluster (Finset.univ : Finset V) (mwispVoronoiAssign G w μ) c ∈
      (mwispVoronoiFinpartition G w μ).parts := by
  have hv_mem : v ∈ ProbabilityTheory.voronoiCluster (Finset.univ : Finset V)
      (mwispVoronoiAssign G w μ) c :=
    (ProbabilityTheory.mem_voronoiCluster_iff _ _ _ _).mpr ⟨Finset.mem_univ v, hv⟩
  rw [mwispVoronoiFinpartition_parts]
  exact Finset.mem_erase.mpr ⟨Finset.Nonempty.ne_empty ⟨v, hv_mem⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩

/-- The KMeans Voronoi partition `exampleKMeansPartition` is non-trivial (`1 < parts.card`). -/
theorem exampleKMeansPartition_nontrivial : 1 < exampleKMeansPartition.parts.card := by
  have hc0 : exampleKMeansCenters 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 2] := rfl
  have hc1 : exampleKMeansCenters 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 5] := rfl
  have h0 : mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters 0 = 0 := by
    have hmin := mwispVoronoiAssign_minimal exampleGraph exampleWeights exampleKMeansCenters 0 0
    have hfp0 : mwispFeaturePoint exampleGraph exampleWeights 0 =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 2] := by
      simp [mwispFeaturePoint_def, show exampleGraph.degree 0 = 2 by decide,
        show exampleWeights 0 = 2 by decide]
    rcases Fin.exists_fin_two.mp
        ⟨mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters 0, rfl⟩ with ha | ha
    · exact ha
    · rw [ha, hfp0, hc0, hc1, dist_sq_fin2, dist_sq_fin2] at hmin; norm_num at hmin
  have h3 : mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters 3 = 1 := by
    have hmin := mwispVoronoiAssign_minimal exampleGraph exampleWeights exampleKMeansCenters 3 1
    have hfp3 : mwispFeaturePoint exampleGraph exampleWeights 3 =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 5] := by
      simp [mwispFeaturePoint_def, show exampleGraph.degree 3 = 3 by decide,
        show exampleWeights 3 = 5 by decide]
    rcases Fin.exists_fin_two.mp
        ⟨mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters 3, rfl⟩ with ha | ha
    · rw [ha, hfp3, hc0, hc1, dist_sq_fin2, dist_sq_fin2] at hmin; norm_num at hmin
    · exact ha
  let C₀ := ProbabilityTheory.voronoiCluster (Finset.univ : Finset (Fin 5))
    (mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters) 0
  let C₁ := ProbabilityTheory.voronoiCluster (Finset.univ : Finset (Fin 5))
    (mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters) 1
  have hne : C₀ ≠ C₁ := fun heq ↦ by
    have h0_mem : (0 : Fin 5) ∈ C₀ :=
      (ProbabilityTheory.mem_voronoiCluster_iff _ _ _ _).mpr ⟨Finset.mem_univ 0, h0⟩
    have h01 := ((ProbabilityTheory.mem_voronoiCluster_iff _ _ _ _).mp (heq ▸ h0_mem)).2
    rw [h0] at h01; exact absurd h01 (by decide)
  exact Finset.one_lt_card.mpr ⟨C₀, mem_mwispVoronoiFinpartition_parts _ _ _ 0 0 h0,
    C₁, mem_mwispVoronoiFinpartition_parts _ _ _ 1 3 h3, hne⟩

/-- Joint non-vacuity check for `CbC`: on `exampleGraph` and `examplePartition` with `W = 2`,
`cbcCompile` visits all `5` vertices without duplicates, maintains final layer width `≤ 2`, and
compiles via `cbcCompileMDD` to a valid relaxed `MDD` of width `≤ 2`. -/
theorem example_cbc_nonvacuous :
    let relax := sortObjRelax 2 (mwispWeight exampleWeights)
    let hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S' := subset_of_mem_sortObjRelax 2 _
    (cbcCompile exampleGraph exampleWeights 2 relax examplePartition).1.length = 5 ∧
    (cbcCompile exampleGraph exampleWeights 2 relax examplePartition).1.Nodup ∧
    (cbcCompile exampleGraph exampleWeights 2 relax examplePartition).2.card ≤ 2 ∧
    (cbcCompileMDD exampleGraph exampleWeights 2 relax examplePartition hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (cbcOrdering exampleGraph exampleWeights 2 relax
        examplePartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (cbcOrdering exampleGraph exampleWeights 2
        relax examplePartition)) ∧
    (cbcCompileMDD exampleGraph exampleWeights 2 relax examplePartition hsub).width ≤ 2 := by
  intro relax hsub
  exact ⟨cbcCompile_length _ _ _ _ _, cbcCompile_nodup _ _ _ _ _,
    cbcCompile_final_card_le _ _ _ _ (by decide) (fun M ↦ card_sortObjRelax_le (by decide) _ M) _,
    cbcCompileMDD_isRelaxed _ _ _ _ _ hsub,
    cbcCompileMDD_width_le _ _ _ _ (by decide) (fun M ↦ card_sortObjRelax_le (by decide) _ M) _
      hsub⟩

/-- Joint non-vacuity check for `PaS` (`.byWeight`) and `PaS-VO` (`.byHeuristic`) on
`exampleGraph` and `examplePartition` with `W = 2`: both visit all `5` vertices and compile via
`pasCompileMDD` to valid relaxed `MDD`s of width `≤ 2`. -/
theorem example_pas_and_pasvo_nonvacuous :
    let relax := sortObjRelax 2 (mwispWeight exampleWeights)
    let hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S' := subset_of_mem_sortObjRelax 2 _
    (pasCompile exampleGraph exampleWeights .byWeight 2 relax examplePartition).1.length = 5 ∧
    (pasCompile exampleGraph exampleWeights .byHeuristic 2 relax examplePartition).1.length = 5 ∧
    (pasCompileMDD exampleGraph exampleWeights .byWeight 2 relax examplePartition hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (pasOrdering exampleGraph exampleWeights .byWeight 2 relax
        examplePartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (pasOrdering exampleGraph exampleWeights
        .byWeight 2 relax examplePartition)) ∧
    (pasCompileMDD exampleGraph exampleWeights .byWeight 2 relax examplePartition hsub).width ≤
      2 ∧
    (pasCompileMDD exampleGraph exampleWeights .byHeuristic 2 relax examplePartition
      hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (pasOrdering exampleGraph exampleWeights .byHeuristic 2 relax
        examplePartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (pasOrdering exampleGraph exampleWeights
        .byHeuristic 2 relax examplePartition)) ∧
    (pasCompileMDD exampleGraph exampleWeights .byHeuristic 2 relax examplePartition hsub).width ≤
      2 := by
  intro relax hsub
  exact ⟨pasCompile_length _ _ .byWeight _ _ _, pasCompile_length _ _ .byHeuristic _ _ _,
    pasCompileMDD_isRelaxed _ _ .byWeight _ _ _ hsub,
    pasCompileMDD_width_le _ _ .byWeight _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) _ hsub,
    pasCompileMDD_isRelaxed _ _ .byHeuristic _ _ _ hsub,
    pasCompileMDD_width_le _ _ .byHeuristic _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) _ hsub⟩

/-- On the Section 4 benchmark setting (`W = 100`, `n' = 100`), `⌈log₂ 100⌉ = 7`, `R = 7`, and
`adaptiveClusterCount 100 100 = 3`. -/
theorem adaptiveClusterCount_100_100 : adaptiveClusterCount 100 100 = 3 := by
  rw [adaptiveClusterCount_def]; decide

/-- Joint non-vacuity check for `minBaselineCompile` and `minBaselineCompileMDD` on `exampleGraph`
with `W = 2`, together with the indiscrete single-cluster equivalence with `cbcCompile`. -/
theorem example_minBaseline_nonvacuous :
    let relax := sortObjRelax 2 (mwispWeight exampleWeights)
    let hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S' := subset_of_mem_sortObjRelax 2 _
    (minBaselineCompile exampleGraph 2 relax).1.length = 5 ∧
    (minBaselineCompile exampleGraph 2 relax).1.Nodup ∧
    (minBaselineCompile exampleGraph 2 relax).2.card ≤ 2 ∧
    (minBaselineCompileMDD exampleGraph exampleWeights 2 relax hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (minBaselineOrdering exampleGraph 2 relax))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights
        (minBaselineOrdering exampleGraph 2 relax)) ∧
    (minBaselineCompileMDD exampleGraph exampleWeights 2 relax hsub).width ≤ 2 ∧
    (minBaselineCompileMDD exampleGraph exampleWeights 2 relax hsub).shortestValue ≤
      ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ∧
    cbcCompile exampleGraph exampleWeights 2 relax
        (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      minBaselineCompile exampleGraph 2 relax := by
  intro relax hsub
  exact ⟨minBaselineCompile_length _ _ _, minBaselineCompile_nodup _ _ _,
    minBaselineCompile_final_card_le _ _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M),
    minBaselineCompileMDD_isRelaxed _ _ _ _ hsub,
    minBaselineCompileMDD_width_le _ _ _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) hsub,
    exampleGraph_maxIndepSetWeight ▸ minBaselineCompileMDD_dual_bound _ _ _ _ hsub,
    cbcCompile_indiscrete_eq_minBaselineCompile _ _ _ _⟩

/-- Joint non-vacuity check connecting the nontrivial KMeans Voronoi partition
`exampleKMeansPartition` and Lloyd WCSS descent (`mwisp_lloydStep_wcss_le`) directly with
`cbcCompileMDD`, `pasCompileMDD .byWeight`, and `pasCompileMDD .byHeuristic` on `exampleGraph` at
width `W = 2`. -/
theorem example_kmeans_cbc_pas_nonvacuous :
    let relax := sortObjRelax 2 (mwispWeight exampleWeights)
    let hsub : ∀ M, ∀ S ∈ M, ∃ S' ∈ relax M, S ⊆ S' := subset_of_mem_sortObjRelax 2 _
    let K : Fin 2 → Finset (Fin 5) := fun c ↦ if c = 0 then {0, 1, 2} else {3, 4}
    1 < exampleKMeansPartition.parts.card ∧
    exampleKMeansPartition.parts.card ≤ 2 ∧
    ProbabilityTheory.partitionWCSS (Finset.univ : Finset (Fin 2))
        (ProbabilityTheory.voronoiCluster Finset.univ
          (mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters))
        (mwispFeaturePoint exampleGraph exampleWeights)
        (fun c ↦ (ProbabilityTheory.voronoiCluster Finset.univ
          (mwispVoronoiAssign exampleGraph exampleWeights exampleKMeansCenters) c).centroid
            ℝ (mwispFeaturePoint exampleGraph exampleWeights)) ≤
      ProbabilityTheory.partitionWCSS (Finset.univ : Finset (Fin 2)) K
        (mwispFeaturePoint exampleGraph exampleWeights) exampleKMeansCenters ∧
    (cbcCompileMDD exampleGraph exampleWeights 2 relax exampleKMeansPartition hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (cbcOrdering exampleGraph exampleWeights 2 relax
        exampleKMeansPartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (cbcOrdering exampleGraph exampleWeights 2
        relax exampleKMeansPartition)) ∧
    (cbcCompileMDD exampleGraph exampleWeights 2 relax exampleKMeansPartition hsub).width ≤ 2 ∧
    (cbcCompileMDD exampleGraph exampleWeights 2 relax exampleKMeansPartition hsub).shortestValue ≤
      ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ∧
    (pasCompileMDD exampleGraph exampleWeights .byWeight 2 relax exampleKMeansPartition
      hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (pasOrdering exampleGraph exampleWeights .byWeight 2 relax
        exampleKMeansPartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (pasOrdering exampleGraph exampleWeights
        .byWeight 2 relax exampleKMeansPartition)) ∧
    (pasCompileMDD exampleGraph exampleWeights .byWeight 2 relax exampleKMeansPartition
      hsub).width ≤ 2 ∧
    (pasCompileMDD exampleGraph exampleWeights .byWeight 2 relax exampleKMeansPartition
      hsub).shortestValue ≤ ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ∧
    (pasCompileMDD exampleGraph exampleWeights .byHeuristic 2 relax exampleKMeansPartition
      hsub).IsRelaxed
      (mwispFeasibleSet exampleGraph (pasOrdering exampleGraph exampleWeights .byHeuristic 2 relax
        exampleKMeansPartition))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights (pasOrdering exampleGraph exampleWeights
        .byHeuristic 2 relax exampleKMeansPartition)) ∧
    (pasCompileMDD exampleGraph exampleWeights .byHeuristic 2 relax exampleKMeansPartition
      hsub).width ≤ 2 ∧
    (pasCompileMDD exampleGraph exampleWeights .byHeuristic 2 relax exampleKMeansPartition
      hsub).shortestValue ≤ ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
  intro relax hsub K
  have hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 5))
      (Finset.univ : Finset (Fin 2)) K := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨by decide, fun i _ j _ hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  exact ⟨exampleKMeansPartition_nontrivial, exampleKMeansPartition_card_le,
    mwisp_lloydStep_wcss_le exampleGraph exampleWeights hK exampleKMeansCenters,
    cbcCompileMDD_isRelaxed _ _ _ _ _ hsub,
    cbcCompileMDD_width_le _ _ _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) _ hsub,
    exampleGraph_maxIndepSetWeight ▸ cbcCompileMDD_dual_bound _ _ _ _ _ hsub,
    pasCompileMDD_isRelaxed _ _ .byWeight _ _ _ hsub,
    pasCompileMDD_width_le _ _ .byWeight _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) _ hsub,
    exampleGraph_maxIndepSetWeight ▸ pasCompileMDD_dual_bound _ _ .byWeight _ _ _ hsub,
    pasCompileMDD_isRelaxed _ _ .byHeuristic _ _ _ hsub,
    pasCompileMDD_width_le _ _ .byHeuristic _ _ (by decide)
      (fun M ↦ card_sortObjRelax_le (by decide) _ M) _ hsub,
    exampleGraph_maxIndepSetWeight ▸ pasCompileMDD_dual_bound _ _ .byHeuristic _ _ _ hsub⟩

/-- Joint non-vacuity check for Section 4 `SortObj` partial-objective relaxed MDD
(`mwispPartialObjRelaxedMDD`), `SortObj`-restricted MDD (`mwispSortObjRestrictedMDD`), and
weight-sorted restricted MDD (`mwispRestrictedWeightSortedMDD`) on `exampleGraph` at `W = 2`. -/
theorem example_partialObj_and_restricted_nonvacuous :
    (mwispPartialObjRelaxedMDD exampleGraph exampleWeights exampleOrder 2).IsRelaxed
      (mwispFeasibleSet exampleGraph exampleOrder)
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights exampleOrder) ∧
    (mwispPartialObjRelaxedMDD exampleGraph exampleWeights exampleOrder 2).width ≤ 2 ∧
    (mwispPartialObjRelaxedMDD exampleGraph exampleWeights exampleOrder 2).shortestValue ≤
      ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ∧
    (mwispSortObjRestrictedMDD exampleGraph exampleWeights exampleOrder 2
      (mwispWeight exampleWeights)).IsRestricted
      (mwispFeasibleSet exampleGraph exampleOrder)
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights exampleOrder) ∧
    (mwispSortObjRestrictedMDD exampleGraph exampleWeights exampleOrder 2
      (mwispWeight exampleWeights)).width ≤ 2 ∧
    ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ≤
      (mwispSortObjRestrictedMDD exampleGraph exampleWeights exampleOrder 2
        (mwispWeight exampleWeights)).shortestValue ∧
    (mwispRestrictedWeightSortedMDD exampleGraph exampleWeights 2
      (mwispWeight exampleWeights)).IsRestricted
      (mwispFeasibleSet exampleGraph (nonIncreasingWeightOrder exampleWeights))
      (OrderDual.toDual ∘ mwispObjectiveFn exampleWeights
        (nonIncreasingWeightOrder exampleWeights)) ∧
    (mwispRestrictedWeightSortedMDD exampleGraph exampleWeights 2
      (mwispWeight exampleWeights)).width ≤ 2 ∧
    ((OrderDual.toDual 9 : ℕᵒᵈ) : WithTop ℕᵒᵈ) ≤
      (mwispRestrictedWeightSortedMDD exampleGraph exampleWeights 2
        (mwispWeight exampleWeights)).shortestValue ∧
    (∀ i j : Fin 5, i ≤ j →
      exampleWeights (nonIncreasingWeightOrder exampleWeights j) ≤
        exampleWeights (nonIncreasingWeightOrder exampleWeights i)) :=
  ⟨mwispPartialObjRelaxedMDD_isRelaxed _ _ _ _,
    mwispPartialObjRelaxedMDD_width_le _ _ _ (by decide),
    exampleGraph_maxIndepSetWeight ▸ mwispPartialObjRelaxedMDD_shortestValue_le _ _ _ _,
    mwispSortObjRestrictedMDD_isRestricted _ _ _ _ _,
    mwispSortObjRestrictedMDD_width_le _ _ _ (by decide) _,
    exampleGraph_maxIndepSetWeight ▸ mwispSortObjRestrictedMDD_dual_bound _ _ _ _ _,
    mwispRestrictedWeightSortedMDD_isRestricted _ _ _ _,
    mwispRestrictedWeightSortedMDD_width_le _ _ (by decide) _,
    exampleGraph_maxIndepSetWeight ▸ mwispRestrictedWeightSortedMDD_dual_bound _ _ _ _,
    nonIncreasingWeightOrder_antitone exampleWeights⟩

/-! ### Counterexample to Section 3.3 (Line 390) Bound `n ≤ 2 * ⌈log₂ W⌉` -/

/-- For `W = 3` and `n = 4`, the condition `n ≤ 2 * ⌈log₂ W⌉` stated in Section 3.3 (line 390)
holds (`4 ≤ 2 * 2 = 4`). -/
theorem erratum_w3_n4_condition_holds : 4 ≤ 2 * Nat.clog 2 3 := by
  decide

/-- 4-vertex matching graph with edges `{0, 2}` and `{1, 3}` realizing the worst-case layer-2
width `4 = 2^2` on `n = 4` vertices. -/
def erratumGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u == 0 && v == 2) || (u == 2 && v == 0) ||
      (u == 1 && v == 3) || (u == 3 && v == 1)) = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

instance : DecidableRel erratumGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u == 0 && v == 2) || (u == 2 && v == 0) ||
      (u == 1 && v == 3) || (u == 3 && v == 1)) = true))

/-- On `erratumGraph` with identity variable order `Equiv.refl (Fin 4)`, the unrelaxed top-down DD
layer at depth `2` consists of all `4` subsets `{{2, 3}, {2}, {3}, ∅}` and thus has width `4`. -/
theorem erratum_w3_n4_layer2_width :
    ((mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).compileTopDownStates
      4 (fun S ↦ S) 2 (by decide)).card = 4 := by
  simp only [DPFormulation.compileTopDownStates_succ, DPFormulation.compileTopDownStates_zero,
    DPFormulation.buildLayerStates_def, RecursiveFormulation.rawNextStates_def]
  decide

/-- Consequently, for `W = 3` and `n = 4`, `n ≤ 2 * ⌈log₂ W⌉` holds yet the DD layer at depth `2`
has width `4 > 3 = W`, refuting the unguarded exactness claim in Section 3.3 (line 390) whenever `W`
is not a power of `2` (the sharp condition being `n ≤ 2 * ⌊log₂ W⌋ + 1`). -/
theorem erratum_w3_n4_exceeds_W :
    4 ≤ 2 * Nat.clog 2 3 ∧
      3 < ((mwispDP erratumGraph (fun _ ↦ 1)
        (Equiv.refl (Fin 4))).compileTopDownStates 4 (fun S ↦ S) 2 (by decide)).card :=
  ⟨erratum_w3_n4_condition_holds, by rw [erratum_w3_n4_layer2_width]; decide⟩

/-- The canonical exact `MDD` on `erratumGraph` with identity ordering has width strictly greater
than `W = 3`, witnessing the same counterexample at the `MDD` level. -/
theorem erratum_w3_n4_exactMDD_width_gt :
    3 < (mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).exactMDD.width := by
  have hlw2 : (mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).exactMDD.layerWidth 2 =
      4 := by
    rw [mwispDP_exactMDD_layerWidth_eq, dite_eq_left (by decide)]; exact erratum_w3_n4_layer2_width
  calc 3 < 4 := by decide
    _ = (mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).exactMDD.layerWidth 2 := hlw2.symm
    _ ≤ (mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).exactMDD.width :=
        (mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))).exactMDD.layerWidth_le_width 2

/-- Non-vacuity witness certifying that the `W = 3, n = 4` counterexample satisfies all standing
hypotheses (`1 ≤ W`, positive vertex weights, and `n ≤ 2 * ⌈log₂ W⌉`). -/
theorem erratum_w3_n4_standing_hyps_witness :
    1 ≤ 3 ∧ (∀ v : Fin 4, 0 < (fun _ : Fin 4 ↦ (1 : ℕ)) v) ∧ 4 ≤ 2 * Nat.clog 2 3 :=
  ⟨by decide, fun _ ↦ Nat.zero_lt_one, erratum_w3_n4_condition_holds⟩

private abbrev erratumDP : DPFormulation 4 (Finset (Fin 4)) ℕ :=
  mwispDP erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))

private lemma erratum_raw0 : erratumDP.rawNextStates 0 {{0, 1, 2, 3}} = {{1, 2, 3}, {1, 3}} := by
  simp only [erratumDP, RecursiveFormulation.rawNextStates_def, mwispDP_feasibleActions]; decide

private lemma erratum_raw1 :
    erratumDP.rawNextStates 1 {{1, 2, 3}, {1, 3}} = {{2, 3}, {2}, {3}, ∅} := by
  simp only [erratumDP, RecursiveFormulation.rawNextStates_def, mwispDP_feasibleActions]; decide

private lemma erratum_raw2_card_le {L : Finset (Finset (Fin 4))}
    (hL : ∀ S ∈ L, S ⊆ ({2, 3} : Finset (Fin 4))) : (erratumDP.rawNextStates 2 L).card ≤ 3 := by
  have hsub : ∀ T ∈ erratumDP.rawNextStates 2 L, T ⊆ ({3} : Finset (Fin 4)) := by
    intro T hT; obtain ⟨S, hS, d, _, rfl⟩ := RecursiveFormulation.mem_rawNextStates_iff.mp hT
    intro x hx; simp only [erratumDP, mwispDP_transition, Equiv.refl_apply] at hx
    have hmem : x ∈ S ∧ x ≠ 2 := by
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_erase] at hx; exact ⟨hx.2, hx.1⟩
      · simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_erase] at hx; exact ⟨hx.1.2, hx.1.1⟩
    exact (Finset.mem_insert.mp (hL S hS hmem.1)).resolve_left hmem.2
  exact (Finset.card_le_card fun T hT ↦ Finset.mem_powerset.mpr (hsub T hT)).trans (by decide)

private lemma subset_of_mem_sortObjRelax_of_subset {V : Type*} [DecidableEq V]
    (W : ℕ) (score : Finset V → ℕ) {L : Finset (Finset V)} {A : Finset V}
    (hL : ∀ S ∈ L, S ⊆ A) {S' : Finset V} (hS' : S' ∈ sortObjRelax W score L) : S' ⊆ A := by
  have hfold : ∀ (l : List (Finset V)) (init : Finset V), init ⊆ A → (∀ S ∈ l, S ⊆ A) →
      l.foldl (· ∪ ·) init ⊆ A := fun l ↦ by
    induction l with
    | nil => exact fun _ hi _ ↦ hi
    | cons hd tl ih => exact fun _ hi hl ↦ ih _ (Finset.union_subset hi
        (hl hd List.mem_cons_self)) (fun S hS ↦ hl S (List.mem_cons_of_mem _ hS))
  rw [sortObjRelax_def] at hS'; split_ifs at hS' with hcard
  · exact hL S' hS'
  · rcases Finset.mem_union.mp hS' with hkept | hmerged
    · exact hL S' (Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp
        ((List.take_append_drop (W - 1) _).symm ▸
          List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hkept)))))
    · rw [Finset.mem_singleton] at hmerged; subst hmerged
      exact hfold _ ∅ (Finset.empty_subset _) fun T hT ↦ hL T (Finset.mem_toList.mp
        ((List.mergeSort_perm _ _).mem_iff.mp ((List.take_append_drop (W - 1) _).symm ▸
          List.mem_append.mpr (Or.inr hT))))

private lemma erratum_sortObj_merged_witness (score : Finset (Fin 4) → ℕ) :
    let raw2 : Finset (Finset (Fin 4)) := {{2, 3}, {2}, {3}, ∅}
    ∃ U ∈ sortObjRelax 3 score raw2, ∃ t ∈ raw2, ∃ v ∈ U,
      v ∉ t ∧ (v = 2 ∨ v = 3) ∧ sortObjTarget 3 score raw2 t U = true := by
  intro raw2
  let sorted := raw2.toList.mergeSort (fun S₁ S₂ ↦ decide (score S₂ ≤ score S₁))
  let U := (sorted.drop 2).foldl (· ∪ ·) ∅
  have hgt : 3 < raw2.card := by decide
  have hU_mem : U ∈ sortObjRelax 3 score raw2 :=
    (sortObjRelax_merged_mem_and_subset score raw2 hgt).1
  have hU_sub : ∀ T ∈ sorted.drop 2, T ⊆ U :=
    (sortObjRelax_merged_mem_and_subset score raw2 hgt).2
  have hlen : sorted.length = 4 :=
    (List.mergeSort_perm _ _).length_eq.trans (by rw [Finset.length_toList]; decide)
  obtain ⟨A, B, hdrop⟩ := List.length_eq_two.mp (show (sorted.drop 2).length = 2 by
    rw [List.length_drop, hlen])
  have hnd_app : (sorted.take 2 ++ [A, B]).Nodup := by
    rw [← hdrop, List.take_append_drop]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hAB : A ≠ B := by
    have h := (List.nodup_append.mp hnd_app).2.1
    rw [List.nodup_cons, List.mem_singleton] at h; exact h.1
  have hdisj := (List.nodup_append.mp hnd_app).2.2
  have ht_ex : ∃ t ∈ raw2, t ⊆ U ∧ t ≠ U ∧ t ∉ (sorted.take 2).toFinset := by
    by_cases hAU : A = U
    · have hB_drop : B ∈ sorted.drop 2 := by rw [hdrop]; simp
      have hB_s : B ∈ sorted := by
        rw [← List.take_append_drop 2 sorted]; exact List.mem_append_right _ hB_drop
      exact ⟨B, Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hB_s), hU_sub B hB_drop,
        fun h ↦ hAB (hAU.trans h.symm), fun hm ↦ hdisj B (List.mem_toFinset.mp hm) B (by simp) rfl⟩
    · have hA_drop : A ∈ sorted.drop 2 := by rw [hdrop]; simp
      have hA_s : A ∈ sorted := by
        rw [← List.take_append_drop 2 sorted]; exact List.mem_append_right _ hA_drop
      exact ⟨A, Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hA_s), hU_sub A hA_drop,
        hAU, fun hm ↦ hdisj A (List.mem_toFinset.mp hm) A (by simp) rfl⟩
  obtain ⟨t, ht_raw2, ht_sub, ht_ne, ht_not_take⟩ := ht_ex
  have htarget : sortObjTarget 3 score raw2 t U = true := by
    rw [sortObjTarget_def, ite_eq_left ht_raw2, ite_eq_right (by decide : ¬ raw2.card ≤ 3)]
    dsimp only; rw [ite_eq_right ht_not_take, decide_eq_true_eq]
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦
    ht_ne (Finset.Subset.antisymm ht_sub (Finset.sdiff_eq_empty_iff_subset.mp h))
  rw [Finset.mem_sdiff] at hv
  have hv23 : v = 2 ∨ v = 3 := by
    have hmem := subset_of_mem_sortObjRelax_of_subset 3 score (A := ({2, 3} : Finset (Fin 4)))
      (by decide) hU_mem hv.1
    rcases Finset.mem_insert.mp hmem with rfl | hv3
    · exact Or.inl rfl
    · rw [Finset.mem_singleton] at hv3; exact Or.inr hv3
  exact ⟨U, hU_mem, t, ht_raw2, v, hv.1, hv.2, hv23, htarget⟩

private lemma mdd4_pathAssign_comp_eq {K : Type*} {M : MDD 4 Bool K} (hFull : M.IsFull)
    {u : M.Vertex} (q₁ : Quiver.Path M.rootNode u) (q₂ : Quiver.Path u M.termNode)
    {d₀ d₁ d₂ d₃ : Bool} (h₁ : M.pathLabels q₁ = [d₀, d₁]) (h₂ : M.pathLabels q₂ = [d₂, d₃]) :
    M.pathAssign hFull (q₁.comp q₂) 0 = d₀ ∧ M.pathAssign hFull (q₁.comp q₂) 1 = d₁ ∧
      M.pathAssign hFull (q₁.comp q₂) 2 = d₂ ∧ M.pathAssign hFull (q₁.comp q₂) 3 = d₃ := by
  have hlist : List.ofFn (M.pathAssign hFull (q₁.comp q₂)) = [d₀, d₁, d₂, d₃] := by
    rw [M.ofFn_pathAssign hFull (q₁.comp q₂), M.pathLabels_comp, h₁, h₂]; rfl
  exact ⟨by have h := congrArg (fun l ↦ l[0]?) hlist; simpa using h,
    by have h := congrArg (fun l ↦ l[1]?) hlist; simpa using h,
    by have h := congrArg (fun l ↦ l[2]?) hlist; simpa using h,
    by have h := congrArg (fun l ↦ l[3]?) hlist; simpa using h⟩

private noncomputable def erratumDom (VRL : ValidRelaxedLayers erratumDP)
    (scoreOf : Fin 4 → Finset (Fin 4) → ℕ) (k : Fin 4) (t s' : Finset (Fin 4)) : Bool :=
  if k.1 + 1 < 4 then
    sortObjTarget 3 (scoreOf k) (erratumDP.rawNextStates k (VRL.layers k.castSucc)) t s'
  else true

private noncomputable def erratumMDD (VRL : ValidRelaxedLayers erratumDP)
    (scoreOf : Fin 4 → Finset (Fin 4) → ℕ) : MDD 4 Bool ℕᵒᵈ :=
  VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (erratumDom VRL scoreOf)

private noncomputable def erratumVRLVertex
    (VRL : ValidRelaxedLayers erratumDP) (scoreOf : Fin 4 → Finset (Fin 4) → ℕ)
    (m : Fin 5) (s : Finset (Fin 4)) (hs : s ∈ VRL.layers m) :
    (erratumMDD VRL scoreOf).Vertex :=
  ⟨(m, (VRL.layers m).toList.idxOf s),
    (erratumMDD VRL scoreOf).mem_vertexFinset_of_mem_nodes (Finset.mem_image_of_mem _ hs)⟩

private noncomputable def erratumVRLEdge
    (VRL : ValidRelaxedLayers erratumDP) (scoreOf : Fin 4 → Finset (Fin 4) → ℕ)
    (k : Fin 4) (s s' : Finset (Fin 4)) (hs : s ∈ VRL.layers k.castSucc)
    (d : Bool) (hd : d ∈ erratumDP.feasibleActions k s) (hs' : s' ∈ VRL.layers k.succ)
    (hdom : erratumDom VRL scoreOf k (erratumDP.transition k s d) s' = true) :
    erratumVRLVertex VRL scoreOf k.castSucc s hs ⟶
      erratumVRLVertex VRL scoreOf k.succ s' hs' :=
  MDD.Arrow.mk' k _ ((VRL.mem_toMDDWith_arcs_iff _ (erratumDom VRL scoreOf) k _).mpr
    ⟨s, hs, d, hd, s', hs', hdom, rfl⟩) rfl rfl

private lemma erratum_sortObj_pref
    (VRL : ValidRelaxedLayers erratumDP) (scoreOf : Fin 4 → Finset (Fin 4) → ℕ)
    (hL0 : VRL.layers 0 = {{0, 1, 2, 3}}) (hL1 : VRL.layers 1 = {{1, 2, 3}, {1, 3}})
    {U t : Finset (Fin 4)} (hU_mem : U ∈ VRL.layers 2)
    (ht_raw2 : t ∈ ({{2, 3}, {2}, {3}, ∅} : Finset (Finset (Fin 4))))
    {v : Fin 4} (hvt : v ∉ t) (hv23 : v = 2 ∨ v = 3)
    (htar : sortObjTarget 3 (scoreOf 1) (erratumDP.rawNextStates 1 (VRL.layers 1)) t U = true) :
    ∃ (qPref : Quiver.Path (erratumMDD VRL scoreOf).rootNode
        (erratumVRLVertex VRL scoreOf 2 U hU_mem)) (d₀ d₁ : Bool),
      (erratumMDD VRL scoreOf).pathLabels qPref = [d₀, d₁] ∧
        (v = 2 → d₀ = true) ∧ (v = 3 → d₁ = true) := by
  have hraw1 : erratumDP.rawNextStates 0 (VRL.layers 0) = {{1, 2, 3}, {1, 3}} := by
    rw [hL0]; exact erratum_raw0
  have h0_mem : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ VRL.layers 0 := by rw [hL0]; decide
  have hroot_eq : erratumVRLVertex VRL scoreOf 0 {0, 1, 2, 3} h0_mem =
      (erratumMDD VRL scoreOf).rootNode := by
    apply Subtype.ext; apply Prod.ext rfl; congr 1
  have mkPref (d₀ d₁ : Bool) (s₁ : Finset (Fin 4))
      (hd₀ : d₀ ∈ erratumDP.feasibleActions 0 {0, 1, 2, 3})
      (htr0 : erratumDP.transition 0 {0, 1, 2, 3} d₀ = s₁)
      (hs₁_raw : s₁ ∈ ({{1, 2, 3}, {1, 3}} : Finset (Finset (Fin 4))))
      (hd₁ : d₁ ∈ erratumDP.feasibleActions 1 s₁) (htr1 : erratumDP.transition 1 s₁ d₁ = t) :
      ∃ q : Quiver.Path (erratumMDD VRL scoreOf).rootNode
        (erratumVRLVertex VRL scoreOf 2 U hU_mem),
        (erratumMDD VRL scoreOf).pathLabels q = [d₀, d₁] := by
    have hs₁ : s₁ ∈ VRL.layers 1 := by rw [hL1]; exact hs₁_raw
    have hdom0 : erratumDom VRL scoreOf 0 (erratumDP.transition 0 {0, 1, 2, 3} d₀) s₁ = true := by
      dsimp only [erratumDom]
      rw [ite_eq_left (by decide), show VRL.layers (0 : Fin 4).castSucc = VRL.layers 0 from rfl,
        htr0, sortObjTarget_eq_decide_of_card_le (scoreOf 0) (by rw [hraw1]; decide)
          (by rw [hraw1]; exact hs₁_raw)]
      exact decide_eq_true rfl
    have hdom1 : erratumDom VRL scoreOf 1 (erratumDP.transition 1 s₁ d₁) U = true := by
      dsimp only [erratumDom]; rw [ite_eq_left (by decide), htr1]; exact htar
    let q := (Quiver.Path.nil.cons (erratumVRLEdge VRL scoreOf 0 {0, 1, 2, 3} s₁ h0_mem d₀ hd₀
      hs₁ hdom0)).cons (erratumVRLEdge VRL scoreOf 1 s₁ U hs₁ d₁ hd₁ hU_mem hdom1)
    refine ⟨hroot_eq ▸ q, ?_⟩
    rw [pathLabels_cast (erratumMDD VRL scoreOf) hroot_eq rfl q]
    simp only [q, erratumVRLEdge, MDD.pathLabels_cons, MDD.pathLabels_nil]; rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht_raw2
  rcases ht_raw2 with rfl | rfl | rfl | rfl
  · exfalso; rcases hv23 with rfl | rfl <;> exact hvt (by decide)
  · have hv3 : v = 3 := by
      rcases hv23 with rfl | rfl <;> first | rfl | exact absurd (by decide) hvt
    obtain ⟨q, hq⟩ := mkPref false true {1, 2, 3} (by decide) (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨q, false, true, hq, fun h ↦ absurd (h.symm.trans hv3) (by decide), fun _ ↦ rfl⟩
  · have hv2 : v = 2 := by
      rcases hv23 with rfl | rfl <;> first | rfl | exact absurd (by decide) hvt
    obtain ⟨q, hq⟩ := mkPref true false {1, 3} (by decide) (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨q, true, false, hq, fun _ ↦ rfl, fun h ↦ absurd (h.symm.trans hv2) (by decide)⟩
  · obtain ⟨q, hq⟩ := mkPref true true {1, 3} (by decide) (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨q, true, true, hq, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma erratum_sortObj_suff
    (VRL : ValidRelaxedLayers erratumDP) (scoreOf : Fin 4 → Finset (Fin 4) → ℕ)
    (hL3 : VRL.layers 3 = erratumDP.rawNextStates 2 (VRL.layers 2)) (hL4 : VRL.layers 4 = {∅})
    (hraw3_card : (erratumDP.rawNextStates 2 (VRL.layers 2)).card ≤ 3)
    {U : Finset (Fin 4)} (hU_mem : U ∈ VRL.layers 2)
    {v : Fin 4} (hvU : v ∈ U) (hv23 : v = 2 ∨ v = 3) :
    ∃ (qSuff : Quiver.Path (erratumVRLVertex VRL scoreOf 2 U hU_mem)
        (erratumMDD VRL scoreOf).termNode) (d₂ d₃ : Bool),
      (erratumMDD VRL scoreOf).pathLabels qSuff = [d₂, d₃] ∧
        (v = 2 → d₂ = true) ∧ (v = 3 → d₃ = true) := by
  have h4_mem : (∅ : Finset (Fin 4)) ∈ VRL.layers 4 := by rw [hL4]; decide
  have hterm_eq : erratumVRLVertex VRL scoreOf 4 ∅ h4_mem = (erratumMDD VRL scoreOf).termNode := by
    have hterm : VRL.terminalState = ∅ :=
      Finset.singleton_injective (VRL.terminal_eq.symm.trans hL4)
    refine Subtype.ext (Prod.ext rfl ?_)
    change (VRL.layers 4).toList.idxOf ∅ = (VRL.layers (Fin.last 4)).toList.idxOf VRL.terminalState
    rw [hterm]; rfl
  have mkSuff (d₂ d₃ : Bool) (hd₂ : d₂ ∈ erratumDP.feasibleActions 2 U)
      (hd₃ : d₃ ∈ erratumDP.feasibleActions 3 (erratumDP.transition 2 U d₂)) :
      ∃ q : Quiver.Path (erratumVRLVertex VRL scoreOf 2 U hU_mem)
        (erratumMDD VRL scoreOf).termNode,
        (erratumMDD VRL scoreOf).pathLabels q = [d₂, d₃] := by
    let s3 := erratumDP.transition 2 U d₂
    have hs3_raw : s3 ∈ erratumDP.rawNextStates 2 (VRL.layers 2) :=
      RecursiveFormulation.mem_rawNextStates_iff.mpr ⟨U, hU_mem, d₂, hd₂, rfl⟩
    have hs3_mem : s3 ∈ VRL.layers 3 := by rw [hL3]; exact hs3_raw
    have hdom2 : erratumDom VRL scoreOf 2 (erratumDP.transition 2 U d₂) s3 = true := by
      dsimp only [erratumDom]
      rw [ite_eq_left (by decide), show VRL.layers (2 : Fin 4).castSucc = VRL.layers 2 from rfl,
        sortObjTarget_eq_decide_of_card_le (scoreOf 2) hraw3_card hs3_raw]
      exact decide_eq_true rfl
    let q := (Quiver.Path.nil.cons (erratumVRLEdge VRL scoreOf 2 U s3 hU_mem d₂ hd₂ hs3_mem
      hdom2)).cons (erratumVRLEdge VRL scoreOf 3 s3 ∅ hs3_mem d₃ hd₃ h4_mem rfl)
    refine ⟨hterm_eq ▸ q, ?_⟩
    rw [pathLabels_cast (erratumMDD VRL scoreOf) rfl hterm_eq q]
    simp only [q, erratumVRLEdge, MDD.pathLabels_cons, MDD.pathLabels_nil]; rfl
  rcases hv23 with rfl | rfl
  · have hact2 : true ∈ erratumDP.feasibleActions 2 U := by
      simp only [erratumDP, mwispDP_feasibleActions, Equiv.refl_apply, hvU, ↓reduceIte]; decide
    have hact3 : false ∈ erratumDP.feasibleActions 3 (erratumDP.transition 2 U true) := by
      simp only [erratumDP, mwispDP_feasibleActions]; split_ifs <;> decide
    obtain ⟨q, hq⟩ := mkSuff true false hact2 hact3
    exact ⟨q, true, false, hq, fun _ ↦ rfl, fun h ↦ absurd h (by decide)⟩
  · have hact2 : false ∈ erratumDP.feasibleActions 2 U := by
      simp only [erratumDP, mwispDP_feasibleActions]; split_ifs <;> decide
    have h3 : (3 : Fin 4) ∈ erratumDP.transition 2 U false := by
      simp only [erratumDP, mwispDP_transition, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_erase]
      exact ⟨by decide, hvU⟩
    have hact3 : true ∈ erratumDP.feasibleActions 3 (erratumDP.transition 2 U false) := by
      simp only [erratumDP, mwispDP_feasibleActions, Equiv.refl_apply, h3, ↓reduceIte]; decide
    obtain ⟨q, hq⟩ := mkSuff false true hact2 hact3
    exact ⟨q, false, true, hq, fun h ↦ absurd h (by decide), fun _ ↦ rfl⟩

private lemma erratum_w3_n4_sortObj_not_isExact_aux
    (VRL : ValidRelaxedLayers erratumDP) (scoreOf : Fin 4 → Finset (Fin 4) → ℕ)
    (hL0 : VRL.layers 0 = {{0, 1, 2, 3}}) (hL1 : VRL.layers 1 = {{1, 2, 3}, {1, 3}})
    (hL2 : VRL.layers 2 = sortObjRelax 3 (scoreOf 1) (erratumDP.rawNextStates 1 (VRL.layers 1)))
    (hL3 : VRL.layers 3 = erratumDP.rawNextStates 2 (VRL.layers 2)) (hL4 : VRL.layers 4 = {∅}) :
    ¬ (erratumMDD VRL scoreOf).IsExact (mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)))
        (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) (Equiv.refl (Fin 4))) := by
  intro hExact
  have hraw2 : erratumDP.rawNextStates 1 (VRL.layers 1) = {{2, 3}, {2}, {3}, ∅} := by
    rw [hL1]; exact erratum_raw1
  have hL2_sub : ∀ S ∈ VRL.layers 2, S ⊆ ({2, 3} : Finset (Fin 4)) := fun S hS ↦
    subset_of_mem_sortObjRelax_of_subset 3 (scoreOf 1) (by rw [hraw2]; decide) (hL2 ▸ hS)
  obtain ⟨U, hU_raw, t, ht_raw2, v, hvU, hvt, hv23, htarget⟩ :=
    erratum_sortObj_merged_witness (scoreOf 1)
  have hU_mem : U ∈ VRL.layers 2 := by rw [hL2, hraw2]; exact hU_raw
  obtain ⟨qPref, d₀, d₁, hlabPref, hd0, hd1⟩ := erratum_sortObj_pref VRL scoreOf hL0 hL1 hU_mem
    ht_raw2 hvt hv23 (by rw [hraw2]; exact htarget)
  obtain ⟨qSuff, d₂, d₃, hlabSuff, hd2, hd3⟩ := erratum_sortObj_suff VRL scoreOf hL3 hL4
    (erratum_raw2_card_le hL2_sub) hU_mem hvU hv23
  have hFull := hExact.isFull
  have hfeas := ((hExact.2 hFull).1 (qPref.comp qSuff)).1
  rw [mem_mwispFeasibleSet_iff, selectionOfOrder_isIndepSet_iff] at hfeas
  obtain ⟨ha0, ha1, ha2, ha3⟩ := mdd4_pathAssign_comp_eq hFull qPref qSuff hlabPref hlabSuff
  rcases hv23 with rfl | rfl
  · exact hfeas 0 2 (by decide) (ha0.trans (hd0 rfl)) (ha2.trans (hd2 rfl)) (by decide)
  · exact hfeas 1 3 (by decide) (ha1.trans (hd1 rfl)) (ha3.trans (hd3 rfl)) (by decide)

private noncomputable def erratumSortObjVRL (score : Finset (Fin 4) → ℕ) :
    ValidRelaxedLayers erratumDP :=
  mwispSortObjRelaxedLayers erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3 score

/-- On `erratumGraph` with `W = 3, n = 4`, `mwispSortObjRelaxedMDD` fails exactness for every
state scoring function `score : Finset (Fin 4) → ℕ`. -/
theorem erratum_w3_n4_sortObj_not_isExact_forall :
    ∀ score : Finset (Fin 4) → ℕ,
      ¬ (mwispSortObjRelaxedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3 score).IsExact
          (mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)))
          (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) (Equiv.refl (Fin 4))) := by
  intro score
  have hlt (m : ℕ) (hm : m < 4) : (erratumSortObjVRL score).layers ⟨m, Nat.lt_succ_of_lt hm⟩ =
      erratumDP.compileTopDownStates 3 (sortObjRelax 3 score) m (Nat.le_of_lt hm) := dite_eq_left hm
  have hL0 : (erratumSortObjVRL score).layers 0 = {{0, 1, 2, 3}} := by
    rw [(erratumSortObjVRL score).root_eq]; decide
  have hL1 : (erratumSortObjVRL score).layers 1 = {{1, 2, 3}, {1, 3}} := by
    change (erratumSortObjVRL score).layers ⟨1, by decide⟩ = _
    rw [hlt 1 (by decide), DPFormulation.compileTopDownStates_succ,
      DPFormulation.compileTopDownStates_zero, DPFormulation.buildLayerStates_def]
    change (if 3 < (erratumDP.rawNextStates 0 {erratumDP.initState}).card then
      sortObjRelax 3 score (erratumDP.rawNextStates 0 {erratumDP.initState}) else
      erratumDP.rawNextStates 0 {erratumDP.initState}) = _
    have h0' : ({erratumDP.initState} : Finset (Finset (Fin 4))) = {{0, 1, 2, 3}} := by decide
    rw [h0', erratum_raw0]; exact ite_eq_right (by decide)
  have hL2 : (erratumSortObjVRL score).layers 2 =
      sortObjRelax 3 score (erratumDP.rawNextStates 1 ((erratumSortObjVRL score).layers 1)) := by
    change (erratumSortObjVRL score).layers ⟨2, by decide⟩ = _
    rw [hlt 2 (by decide), DPFormulation.compileTopDownStates_succ,
      DPFormulation.buildLayerStates_def, ← hlt 1 (by decide)]
    change (if 3 < (erratumDP.rawNextStates 1 ((erratumSortObjVRL score).layers 1)).card then
      sortObjRelax 3 score (erratumDP.rawNextStates 1 ((erratumSortObjVRL score).layers 1)) else
      erratumDP.rawNextStates 1 ((erratumSortObjVRL score).layers 1)) = _
    rw [hL1, erratum_raw1]; exact ite_eq_left (by decide)
  have hL3 : (erratumSortObjVRL score).layers 3 =
      erratumDP.rawNextStates 2 ((erratumSortObjVRL score).layers 2) := by
    change (erratumSortObjVRL score).layers ⟨3, by decide⟩ = _
    rw [hlt 3 (by decide), DPFormulation.compileTopDownStates_succ,
      DPFormulation.buildLayerStates_def, ← hlt 2 (by decide)]
    have hnot : ¬ 3 < (erratumDP.rawNextStates 2 ((erratumSortObjVRL score).layers 2)).card :=
      Nat.not_lt.mpr (erratum_raw2_card_le fun S hS ↦ by
        rw [hL2, hL1, erratum_raw1] at hS; exact subset_of_mem_sortObjRelax_of_subset 3 score
          (by decide) hS)
    exact ite_eq_right fun h ↦ absurd h hnot
  have hM : mwispSortObjRelaxedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3 score =
      erratumMDD (erratumSortObjVRL score) (fun _ ↦ score) := by
    change (erratumSortObjVRL score).toMDDWith
        (fun i s ↦ ((erratumSortObjVRL score).layers i).toList.idxOf s)
        (fun k t s' ↦ if k.1 + 1 < 4 then sortObjTarget 3 score
          (erratumDP.rawNextStates k ((erratumSortObjVRL score).layers k.castSucc)) t s'
          else true) =
      (erratumSortObjVRL score).toMDDWith
        (fun i s ↦ ((erratumSortObjVRL score).layers i).toList.idxOf s)
        (erratumDom (erratumSortObjVRL score) (fun _ ↦ score))
    exact congrArg ((erratumSortObjVRL score).toMDDWith
      (fun i s ↦ ((erratumSortObjVRL score).layers i).toList.idxOf s))
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  rw [hM]
  exact erratum_w3_n4_sortObj_not_isExact_aux (erratumSortObjVRL score) (fun _ ↦ score)
    hL0 hL1 hL2 hL3 (erratumSortObjVRL score).terminal_eq

/-- On `erratumGraph` with `W = 3, n = 4`, the `SortObj` relaxed `MDD` using vertex-weight
scoring `mwispWeight (fun _ ↦ 1)` is not exact. -/
theorem erratum_w3_n4_sortObj_not_isExact :
    ¬ (mwispSortObjRelaxedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3
        (mwispWeight (fun _ ↦ 1))).IsExact
        (mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)))
        (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) (Equiv.refl (Fin 4))) :=
  erratum_w3_n4_sortObj_not_isExact_forall (mwispWeight (fun _ ↦ 1))

/-- On `erratumGraph` with `W = 3, n = 4`, the Section 4 partial-objective `SortObj` relaxed `MDD`
(`mwispPartialObjRelaxedMDD`) is not exact. -/
theorem erratum_w3_n4_partialObj_not_isExact :
    ¬ (mwispPartialObjRelaxedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3).IsExact
        (mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)))
        (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) (Equiv.refl (Fin 4))) := by
  let VRL := mwispPartialObjRelaxedLayers erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3
  let lvVal (k : Fin 4) := mwispPartialObjLayersVal erratumGraph (fun _ ↦ 1)
    (Equiv.refl (Fin 4)) 3 k.1 (Nat.le_of_lt k.isLt)
  let scoreOf : Fin 4 → Finset (Fin 4) → ℕ := fun k ↦ mwispPartialObjRawVal erratumGraph
    (fun _ ↦ 1) (Equiv.refl (Fin 4)) k (VRL.layers k.castSucc) (lvVal k).2
  have hcast (k : Fin 4) : (lvVal k).1 = VRL.layers k.castSucc := by
    change (lvVal k).1 = if hlt : (k.castSucc).1 < 4 then
      (mwispPartialObjLayersVal erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3
        (k.castSucc).1 (Nat.le_of_lt hlt)).1 else _
    rw [dite_eq_left (by simp only [Fin.val_castSucc]; exact k.isLt)]
    simp only [Fin.val_castSucc]; rfl
  have hsucc (k : Fin 4) (hlt : k.1 + 1 < 4) : VRL.layers k.succ = sortObjRelax 3 (scoreOf k)
      (erratumDP.rawNextStates k (VRL.layers k.castSucc)) := by
    change (if h' : (k.succ).1 < 4 then
        (mwispPartialObjLayersVal erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3
          (k.succ).1 (Nat.le_of_lt h')).1 else _) = _
    rw [dite_eq_left (by simp only [Fin.val_succ]; exact hlt)]
    simp only [Fin.val_succ, mwispPartialObjLayersVal_succ, mwispPartialObjStep_def]
    change sortObjRelax 3 (mwispPartialObjRawVal erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) k
        (lvVal k).1 (lvVal k).2) (erratumDP.rawNextStates k (lvVal k).1) = _
    rw [hcast k]
  have hL0 : VRL.layers 0 = {{0, 1, 2, 3}} := by rw [VRL.root_eq]; decide
  have hL1 : VRL.layers 1 = {{1, 2, 3}, {1, 3}} := by
    rw [show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hsucc 0 (by decide),
      show (0 : Fin 4).castSucc = 0 from rfl, hL0, erratum_raw0]
    exact sortObjRelax_of_card_le _ (by decide)
  have hL2 : VRL.layers 2 = sortObjRelax 3 (scoreOf 1) (erratumDP.rawNextStates 1 (VRL.layers 1)) :=
    hsucc 1 (by decide)
  have hL3 : VRL.layers 3 = erratumDP.rawNextStates 2 (VRL.layers 2) := by
    rw [show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hsucc 2 (by decide)]
    exact sortObjRelax_of_card_le _ (erratum_raw2_card_le fun S hS ↦ by
      rw [show (2 : Fin 4).castSucc = 2 from rfl] at hS
      rw [hL2, hL1, erratum_raw1] at hS
      exact subset_of_mem_sortObjRelax_of_subset 3 (scoreOf 1) (by decide) hS)
  have hM : mwispPartialObjRelaxedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3 =
      erratumMDD VRL scoreOf := by
    change VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s)
        (fun k t s' ↦ if k.1 + 1 < 4 then
          sortObjTarget 3 (mwispPartialObjRawVal erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))
            k (lvVal k).1 (lvVal k).2) (erratumDP.rawNextStates k (lvVal k).1) t s' else true) =
      VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s) (erratumDom VRL scoreOf)
    refine congrArg (VRL.toMDDWith (fun i s ↦ (VRL.layers i).toList.idxOf s))
      (funext fun k ↦ funext fun t ↦ funext fun s' ↦ ?_)
    dsimp only [erratumDom]
    split_ifs
    · change sortObjTarget 3 (mwispPartialObjRawVal erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4))
        k (lvVal k).1 (lvVal k).2) (erratumDP.rawNextStates k (lvVal k).1) t s' = _
      rw [hcast k]
    · rfl
  rw [hM]
  exact erratum_w3_n4_sortObj_not_isExact_aux VRL scoreOf hL0 hL1 hL2 hL3 VRL.terminal_eq

private lemma mdd_path_length_four_cases {L K : Type*} {M : MDD 4 L K} (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) :
    ∃ (u₁ u₂ u₃ : M.Vertex) (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ u₃)
      (e₃ : u₃ ⟶ M.termNode), p = (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂).cons e₃ ∧
      u₁.1.1 = 1 ∧ u₂.1.1 = 2 ∧ u₃.1.1 = 3 := by
  have hp_len : p.length = 4 := by
    have h := M.path_length_add_layer p
    rw [M.rootNode_val, M.termNode_val, hFull.rootLayer_eq, hFull.termLayer_eq] at h; simpa using h
  obtain ⟨u₃, p₃, e₃, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
  have hu₃_1 : u₃.1.1.1 = 3 := by
    have hs := M.arrow_layer_succ e₃; rw [M.termNode_val, hFull.termLayer_eq] at hs
    change (4 : ℕ) = u₃.1.1.1 + 1 at hs; omega
  rw [Quiver.Path.length_cons] at hp_len
  obtain ⟨u₂, p₂, e₂, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₃).mp (by omega)
  have hu₂_1 : u₂.1.1.1 = 2 := by have := M.arrow_layer_succ e₂; omega
  rw [Quiver.Path.length_cons] at hp_len
  obtain ⟨u₁, p₁, e₁, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₂).mp (by omega)
  have hu₁_1 : u₁.1.1.1 = 1 := by have := M.arrow_layer_succ e₁; omega
  rw [Quiver.Path.length_cons] at hp_len
  obtain ⟨_, p₀, e₀, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by omega)
  rw [Quiver.Path.length_cons] at hp_len
  obtain rfl := Quiver.Path.eq_of_length_zero p₀ (by omega)
  obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ (by omega)
  exact ⟨u₁, u₂, u₃, e₀, e₁, e₂, e₃, rfl, Fin.ext hu₁_1, Fin.ext hu₂_1, Fin.ext hu₃_1⟩

private lemma mdd4_pathAssign_labels {K : Type*} {M : MDD 4 Bool K} (hFull : M.IsFull)
    {u₁ u₂ u₃ : M.Vertex} (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ u₃)
    (e₃ : u₃ ⟶ M.termNode) {x : Fin 4 → Bool}
    (hp : M.pathAssign hFull ((((Quiver.Path.nil.cons e₀).cons e₁).cons e₂).cons e₃) = x) :
    (M.arrowArc e₀).label = x 0 ∧ (M.arrowArc e₁).label = x 1 := by
  have hof := M.ofFn_pathAssign hFull ((((Quiver.Path.nil.cons e₀).cons e₁).cons e₂).cons e₃)
  rw [hp] at hof
  exact ⟨by have h := (congrArg (fun l ↦ l[0]?) hof).symm
            simpa [MDD.pathLabels_cons, MDD.pathLabels_nil] using h,
    by have h := (congrArg (fun l ↦ l[1]?) hof).symm
       simpa [MDD.pathLabels_cons, MDD.pathLabels_nil] using h⟩

private lemma erratum_x01_feasible :
    (![true, true, false, false] : Fin 4 → Bool) ∈
      mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)) := by
  rw [mem_mwispFeasibleSet_iff, selectionOfOrder_isIndepSet_iff]; decide

private lemma erratum_restrictLayers_1 (score : Finset (Fin 4) → ℕ) :
    erratumDP.restrictLayers 3 (fun _ ↦ sortObjRestrict 3 score) 1 (by decide) =
      {{1, 2, 3}, {1, 3}} := by
  change (if (1 : ℕ) < 4 then
      let next := erratumDP.rawNextStates 0 {erratumDP.initState}
      if 3 < next.card then sortObjRestrict 3 score next else next
    else {erratumDP.initState}) = _
  rw [ite_eq_left (by decide)]
  have h0' : ({erratumDP.initState} : Finset (Finset (Fin 4))) = {{0, 1, 2, 3}} := by decide
  dsimp only; rw [h0', erratum_raw0]; exact ite_eq_right (by decide)

private lemma erratum_restrictLayers_2 (score : Finset (Fin 4) → ℕ) :
    erratumDP.restrictLayers 3 (fun _ ↦ sortObjRestrict 3 score) 2 (by decide) =
      sortObjRestrict 3 score {{2, 3}, {2}, {3}, ∅} := by
  change (if (2 : ℕ) < 4 then
      let next := erratumDP.rawNextStates 1
        (erratumDP.restrictLayers 3 (fun _ ↦ sortObjRestrict 3 score) 1 (by decide))
      if 3 < next.card then sortObjRestrict 3 score next else next
    else {erratumDP.initState}) = _
  rw [ite_eq_left (by decide)]; dsimp only; rw [erratum_restrictLayers_1 score, erratum_raw1]
  exact ite_eq_left (by decide : 3 < ({{2, 3}, {2}, {3}, ∅} : Finset (Finset (Fin 4))).card)

/-- On `erratumGraph` with `W = 3, n = 4`, the `SortObj`-restricted `MDD` using
`mwispWeight (fun _ ↦ 1)` drops the optimal-suffix state `∅` at layer `2` and fails exactness
(losing the feasible independent set `{0, 1}`). -/
theorem erratum_w3_n4_sortObjRestrict_not_isExact :
    ¬ (mwispSortObjRestrictedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3
        (mwispWeight (fun _ ↦ 1))).IsExact
        (mwispFeasibleSet erratumGraph (Equiv.refl (Fin 4)))
        (OrderDual.toDual ∘ mwispObjectiveFn (fun _ ↦ 1) (Equiv.refl (Fin 4))) := by
  intro hExact
  let score := mwispWeight (fun _ : Fin 4 ↦ (1 : ℕ))
  let M := mwispSortObjRestrictedMDD erratumGraph (fun _ ↦ 1) (Equiv.refl (Fin 4)) 3 score
  let layers : Fin 5 → Finset (Finset (Fin 4)) := fun i ↦
    erratumDP.restrictLayers 3 (fun _ ↦ sortObjRestrict 3 score) i.1 (Nat.le_of_lt_succ i.isLt)
  have hFull : M.IsFull := hExact.isFull
  obtain ⟨p, hp, _⟩ := (hExact.2 hFull).2 ![true, true, false, false] erratum_x01_feasible
  obtain ⟨u₁, u₂, u₃, e₀, e₁, e₂, e₃, rfl, hu₁, _, _⟩ := mdd_path_length_four_cases hFull p
  obtain ⟨hl0, hl1⟩ := mdd4_pathAssign_labels hFull e₀ e₁ e₂ e₃ hp
  have hstep0 : M.arrowStep e₀ = 0 := by
    have hs : (M.arrowStep e₀).castSucc = M.rootLayer :=
      (congrArg Prod.fst (M.arrow_castSucc_src e₀)).trans (congrArg Prod.fst M.rootNode_val)
    rw [hFull.rootLayer_eq] at hs
    exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hs)
  have hstep1 : M.arrowStep e₁ = 1 := by
    have hs : (M.arrowStep e₁).castSucc = u₁.1.1 := congrArg Prod.fst (M.arrow_castSucc_src e₁)
    rw [hu₁] at hs; exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hs)
  have harc0 := M.arrowArc_mem e₀; have harc1 := M.arrowArc_mem e₁
  rw [hstep0] at harc0; rw [hstep1] at harc1
  change M.arrowArc e₀ ∈ (@DPFormulation.buildMDD 4 (Finset (Fin 4)) ℕ erratumDP
    (Classical.typeDecidableEq ℕ) layers erratumDP.initState (fun i s ↦ (layers i).toList.idxOf s)
    (fun k s d s' ↦ if k.1 + 1 < 4 then decide (erratumDP.transition k s d = s') else true)).arcs 0
    at harc0
  change M.arrowArc e₁ ∈ (@DPFormulation.buildMDD 4 (Finset (Fin 4)) ℕ erratumDP
    (Classical.typeDecidableEq ℕ) layers erratumDP.initState (fun i s ↦ (layers i).toList.idxOf s)
    (fun k s d s' ↦ if k.1 + 1 < 4 then decide (erratumDP.transition k s d = s') else true)).arcs 1
    at harc1
  rw [@DPFormulation.mem_buildMDD_arcs_iff 4 (Finset (Fin 4)) ℕ erratumDP
    (Classical.typeDecidableEq ℕ)] at harc0 harc1
  obtain ⟨s₀, hs₀, d₀, _, s₁, hs₁, hcond0, ha0⟩ := harc0
  obtain ⟨s₁', hs₁', d₁, _, s₂, hs₂, hcond1, ha1⟩ := harc1
  have hlab0 : d₀ = true := (congrArg MDArc.label ha0).trans hl0
  have hlab1 : d₁ = true := (congrArg MDArc.label ha1).trans hl1
  have hs0_eq : s₀ = {0, 1, 2, 3} := by
    have h0 : layers (0 : Fin 4).castSucc = {{0, 1, 2, 3}} := by decide
    rw [h0, Finset.mem_singleton] at hs₀; exact hs₀
  have hs1_eq : s₁ = {1, 3} := by
    rw [ite_eq_left (by decide), decide_eq_true_eq] at hcond0
    rw [← hcond0, hs0_eq, hlab0]; simp only [mwispDP_transition, Equiv.refl_apply]; decide
  have hs1'_eq : s₁' = {1, 3} := by
    have hu1_1 := (congrArg MDArc.src ha1).trans (congrArg Prod.snd e₁.2.1)
    have hu1_2 := (congrArg MDArc.dst ha0).trans (congrArg Prod.snd e₀.2.2)
    exact (list_idxOf_injOn (layers 1) hs₁' hs₁ (hu1_1.trans hu1_2.symm)).trans hs1_eq
  have hs2_eq : s₂ = ∅ := by
    rw [ite_eq_left (by decide), decide_eq_true_eq] at hcond1
    rw [← hcond1, hs1'_eq, hlab1]; simp only [mwispDP_transition, Equiv.refl_apply]; decide
  have hs2_mem : (∅ : Finset (Fin 4)) ∈ sortObjRestrict 3 score {{2, 3}, {2}, {3}, ∅} := by
    rw [← erratum_restrictLayers_2 score, ← hs2_eq]; exact hs₂
  have hnot_sub : ¬ ({{2, 3}, {2}, {3}, ∅} : Finset (Finset (Fin 4))) ⊆
      sortObjRestrict 3 score {{2, 3}, {2}, {3}, ∅} := fun hsub ↦
    absurd ((Finset.card_le_card hsub).trans (card_sortObjRestrict_le 3 score _)) (by decide)
  obtain ⟨T, hT_raw, hT_not⟩ := Finset.not_subset.mp hnot_sub
  have hle := sortObjRestrict_kept_score_ge score {{2, 3}, {2}, {3}, ∅} (by decide) ∅ hs2_mem T
    (Finset.mem_sdiff.mpr ⟨hT_raw, hT_not⟩)
  obtain rfl : T = ∅ := Finset.card_eq_zero.mp (by simpa [score, mwispWeight_def] using hle)
  exact hT_not hs2_mem

end Papers.arxiv_2512_15198
