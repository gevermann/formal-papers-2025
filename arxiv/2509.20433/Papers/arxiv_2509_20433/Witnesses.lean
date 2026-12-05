module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.SmDG
public import Papers.arxiv_2509_20433.ObsEquivSelectedToMarg
public import Papers.arxiv_2509_20433.ObsEquivSpecialEdge
public import Papers.arxiv_2509_20433.ObsEquivRemoveSel
public import Papers.arxiv_2509_20433.SmSeparation
import Papers.arxiv_2509_20433.ObsEquivNoColliders
import PaperLib.Probability.GraphicalModel.BayesianNetwork
import Mathlib.Tactic.FinCases

/-!
# Unconditional Joint-Hypothesis Non-Vacuity Witnesses

Provides concrete, non-degenerate finite-graph witnesses (`Fin 2`–`Fin 4`) proving that the
hypotheses of main theorems carrying paper-local predicates (`canDAG_slp_rmvRed_nonVisIso`,
`canGraph_slp_nonVisIso`, `obsEquiv_addMargFace_of_selectedToMarginal`,
`obsEquiv_removeSelfLoop_of_ancestors_in_district`, `obsEquiv_removeSelFace_of_smDGSplit`, and
`SmDG.isSmSeparated_implies_configCondIndep`) are jointly satisfiable under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See `WitnessesProp10` for Proposition 10.

## Main declarations

- `Papers.«arxiv-2509.20433».prop6_repaired_fin3_witness`
- `Papers.«arxiv-2509.20433».prop7_1_figRunningObsEx1a_witness`
- `Papers.«arxiv-2509.20433».cor1_repaired_fin2_witness`
- `Papers.«arxiv-2509.20433».prop9_figExUnshielded_witness`
- `Papers.«arxiv-2509.20433».thm2_smSeparation_fin3_witness`

## Source correspondence

- `arXiv:2509.20433`: Proposition 6 (`prop:inverse_slp_inverts_slp`), Proposition 7.1
  (`prop:selected-to-marginal`, `fig_running_obs_ex1a`), Corollary 1
  (`prop:self-loop-smo-equivalent`), Proposition 9 (`prop:smDG-split`, `fig_ex_unshielded`), and
  Theorem 2 (`sec:sm-sep`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe v

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-! ### 1. Proposition 6 repaired left-inverse witness (`Fin 3`) -/

private abbrev prop6WitnessDAG : CausalDAG (Fin 3) :=
  let g : Digraph (CausalVertex (Fin 3) (Fin 2) (Fin 2)) :=
    { Adj := fun u w ↦ match u, w with
        | .marg 0, .vis _ => True
        | .marg 1, .vis 2 => True
        | .marg 1, .sel 0 => True
        | .vis 0, .sel 0 => True
        | .vis 0, .sel 1 => True
        | .vis 1, .sel 1 => True
        | _, _ => False }
  { M := Fin 2
    S := Fin 2
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u m ↦ by cases u <;> simp [g])
      (fun s w ↦ by cases w <;> simp [g])
      Digraph.isAcyclic_bot (fun _ _ h ↦ by simp [g] at h) }

/-- Unconditional `Fin 3` joint-hypothesis witness for repaired Proposition 6
(`canDAG_slp_rmvRed_nonVisIso` and `canGraph_slp_nonVisIso`): a canonical DAG with special edge
`0 → 2`, marginal face `{0, 1, 2}`, and selected face `{0, 1}` satisfying `hToSpec`, `hIrred`,
`hNoIso`, `hNoDup`, and `hNoCov`. -/
theorem prop6_repaired_fin3_witness :
    ∃ D : CausalDAG (Fin 3),
      D.toCausalGraph.IsToSpecial ∧
      D.toCausalGraph.IsIrredundant ∧
      ((∀ m : D.M, (D.children (.marg m)).Nonempty) ∧
        (∀ s : D.S, (D.parents (.sel s)).Nonempty)) ∧
      (∀ m₁ s₁ m₂ s₂, D.graph.Adj (.marg m₁) (.sel s₁) →
        D.graph.Adj (.marg m₂) (.sel s₂) →
        D.visParentsSel s₁ = D.visParentsSel s₂ →
        D.visChildrenMarg m₁ = D.visChildrenMarg m₂ → m₁ = m₂ ∧ s₁ = s₂) ∧
      (∀ e : (slpOfGraph D.toCausalGraph).SpecialEdgeType,
        {e.1.2} ∉ (slpOfGraph D.toCausalGraph).margSys.nonemptyMaxFaces ∧
          {e.1.1} ∉ (slpOfGraph D.toCausalGraph).selSys.nonemptyMaxFaces) ∧
      Nonempty (D.toCausalGraph.NonVisIso (slpOfGraph D.toCausalGraph).canGraph) := by
  let D := prop6WitnessDAG
  have hExogTerm : D.toCausalGraph.IsExogTerm := by
    rw [CausalGraph.isExogTerm_def]
    refine ⟨fun u m ↦ ?_, fun s w ↦ ?_⟩
    · cases u <;> simp [D]
    · cases w <;> simp [D]
  have hMerged : D.toCausalGraph.IsMerged := by
    refine ⟨hExogTerm, fun m₁ m₂ ⟨s, h1, h2⟩ ↦ ?_, fun s₁ s₂ ⟨m, h1, h2⟩ ↦ ?_⟩
    · rcases fin2_cases m₁ with rfl | rfl <;> rcases fin2_cases m₂ with rfl | rfl <;>
        rcases fin2_cases s with rfl | rfl <;>
        first | rfl | simp [D] at h1 h2
    · rcases fin2_cases s₁ with rfl | rfl <;> rcases fin2_cases s₂ with rfl | rfl <;>
        rcases fin2_cases m with rfl | rfl <;>
        first | rfl | simp [D] at h1 h2
  have hSplit : D.toCausalGraph.IsSplit := by
    refine ⟨hMerged, fun m s hms ↦ ?_⟩
    rcases fin2_cases m with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
    · exact absurd hms (by simp [D])
    · exact absurd hms (by simp [D])
    · refine ⟨hms,
        ⟨0, CausalGraph.mem_visParentsSel_iff.mpr (by simp [D]), fun y hy ↦ ?_⟩,
        ⟨2, CausalGraph.mem_visChildrenMarg_iff.mpr (by simp [D]), fun y hy ↦ ?_⟩⟩
      · dsimp only at hy
        rw [CausalGraph.mem_visParentsSel_iff] at hy
        rcases fin3_cases y with rfl | rfl | rfl <;>
          first | rfl | exact absurd hy (by simp [D])
      · dsimp only at hy
        rw [CausalGraph.mem_visChildrenMarg_iff] at hy
        rcases fin3_cases y with rfl | rfl | rfl <;>
          first | rfl | exact absurd hy (by simp [D])
    · exact absurd hms (by simp [D])
  have hToSpec : D.toCausalGraph.IsToSpecial :=
    ⟨hSplit, fun a b ⟨hab, _⟩ ↦ by simp [D] at hab⟩
  have hIrred : D.toCausalGraph.IsIrredundant := by
    refine ⟨fun m₁ m₂ hsub ↦ ?_, fun s₁ s₂ hsub ↦ ?_⟩
    · rcases fin2_cases m₁ with rfl | rfl <;> rcases fin2_cases m₂ with rfl | rfl
      · rfl
      · have h0 : (CausalVertex.vis 0 : D.Vertex) ∈ D.children (.marg 0) :=
          CausalGraph.mem_children_iff.mpr (by simp [D])
        have h0' := hsub h0
        rw [CausalGraph.mem_children_iff] at h0'
        simp [D] at h0'
      · have hs : (CausalVertex.sel 0 : D.Vertex) ∈ D.children (.marg 1) :=
          CausalGraph.mem_children_iff.mpr (by simp [D])
        have hs' := hsub hs
        rw [CausalGraph.mem_children_iff] at hs'
        simp [D] at hs'
      · rfl
    · rcases fin2_cases s₁ with rfl | rfl <;> rcases fin2_cases s₂ with rfl | rfl
      · rfl
      · have hm : (CausalVertex.marg 1 : D.Vertex) ∈ D.parents (.sel 0) :=
          CausalGraph.mem_parents_iff.mpr (by simp [D])
        have hm' := hsub hm
        rw [CausalGraph.mem_parents_iff] at hm'
        simp [D] at hm'
      · have hv1 : (CausalVertex.vis 1 : D.Vertex) ∈ D.parents (.sel 1) :=
          CausalGraph.mem_parents_iff.mpr (by simp [D])
        have hv1' := hsub hv1
        rw [CausalGraph.mem_parents_iff] at hv1'
        simp [D] at hv1'
      · rfl
  have hNoIso : (∀ m : D.M, (D.children (.marg m)).Nonempty) ∧
      (∀ s : D.S, (D.parents (.sel s)).Nonempty) := by
    refine ⟨fun m ↦ ?_, fun s ↦ ?_⟩
    · rcases fin2_cases m with rfl | rfl
      · exact ⟨.vis 0, CausalGraph.mem_children_iff.mpr (by simp [D])⟩
      · exact ⟨.vis 2, CausalGraph.mem_children_iff.mpr (by simp [D])⟩
    · rcases fin2_cases s with rfl | rfl
      · exact ⟨.vis 0, CausalGraph.mem_parents_iff.mpr (by simp [D])⟩
      · exact ⟨.vis 0, CausalGraph.mem_parents_iff.mpr (by simp [D])⟩
  have hNoDup : ∀ m₁ s₁ m₂ s₂, D.graph.Adj (.marg m₁) (.sel s₁) →
      D.graph.Adj (.marg m₂) (.sel s₂) →
      D.visParentsSel s₁ = D.visParentsSel s₂ →
      D.visChildrenMarg m₁ = D.visChildrenMarg m₂ → m₁ = m₂ ∧ s₁ = s₂ := by
    intro m₁ s₁ m₂ s₂ h1 h2 _ _
    rcases fin2_cases m₁ with rfl | rfl <;> rcases fin2_cases s₁ with rfl | rfl <;>
      rcases fin2_cases m₂ with rfl | rfl <;> rcases fin2_cases s₂ with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | simp [D] at h1 h2
  have hNoCov : ∀ e : (slpOfGraph D.toCausalGraph).SpecialEdgeType,
      {e.1.2} ∉ (slpOfGraph D.toCausalGraph).margSys.nonemptyMaxFaces ∧
        {e.1.1} ∉ (slpOfGraph D.toCausalGraph).selSys.nonemptyMaxFaces := by
    intro e
    have hUnivM : Set.univ ∈ (slpOfGraph D.toCausalGraph).margSys :=
      IndependenceSystem.mem_ofGenerator_iff.mpr <| .inr ⟨D.visChildrenMarg 0, ⟨0, rfl⟩,
        fun v _ ↦ CausalGraph.mem_visChildrenMarg_iff.mpr (by simp [D])⟩
    have h01S : ({0, 1} : Set (Fin 3)) ∈ (slpOfGraph D.toCausalGraph).selSys :=
      IndependenceSystem.mem_ofGenerator_iff.mpr <| .inr ⟨D.visParentsSel 1, ⟨1, rfl⟩,
        fun v hv ↦ CausalGraph.mem_visParentsSel_iff.mpr
          (by rcases hv with rfl | rfl <;> simp [D])⟩
    refine ⟨fun hm ↦ ?_, fun hs ↦ ?_⟩
    · have hMax := (IndependenceSystem.mem_maximalFaces_iff.mp
        (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp hm).1).2 hUnivM (Set.subset_univ _)
      have h01 : (0 : Fin 3) = 1 :=
        (Set.mem_singleton_iff.mp (hMax (Set.mem_univ 0))).trans
          (Set.mem_singleton_iff.mp (hMax (Set.mem_univ 1))).symm
      exact absurd h01 (by decide)
    · have ha : e.1.1 = 0 := by
        obtain ⟨hdir, _, _⟩ := SmDG.isSpecialEdge_iff.mp e.2
        rcases hdir with hadj | ⟨m, s, has, hms, _⟩
        · exact False.elim (by simp [D] at hadj)
        · rcases fin2_cases m with rfl | rfl <;> rcases fin2_cases s with rfl | rfl
          · exact False.elim (by simp [D] at hms)
          · exact False.elim (by simp [D] at hms)
          · generalize ha_eq : e.1.1 = a at has ⊢
            rcases fin3_cases a with rfl | rfl | rfl <;>
              first | rfl | exact absurd has (by simp [D])
          · exact False.elim (by simp [D] at hms)
      rw [ha] at hs
      have hMax := (IndependenceSystem.mem_maximalFaces_iff.mp
        (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp hs).1).2 h01S
        (Set.singleton_subset_iff.mpr (Or.inl rfl))
      exact absurd (Set.mem_singleton_iff.mp (hMax (Or.inr rfl))) (by decide)
  exact ⟨D, hToSpec, hIrred, hNoIso, hNoDup, hNoCov,
    canGraph_slp_nonVisIso D hToSpec hIrred hNoIso hNoDup hNoCov⟩

/-! ### 2. Proposition 7.1 witness (`fig_running_obs_ex1a` on `Fin 4`) -/

/-- `fig_running_obs_ex1a` (`smdag_arXiv.tex:1324-1359`): `V = {0,1,2,3}` (`a,b,c,d`), directed
edges `1 → 0` and `0 → 0`, `margSys = cl({0,1},{2},{3})`, `selSys = cl({0,1,2},{2,3})`. -/
@[expose] def figRunningObsEx1a : SmDG (Fin 4) where
  dirGraph := { Adj := fun u w ↦ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 0) }
  margSys := IndependenceSystem.ofGenerator {{0, 1}, {2}, {3}}
  selSys := IndependenceSystem.ofGenerator {{0, 1, 2}, {2, 3}}

/-- Unconditional `Fin 4` joint-hypothesis witness for Proposition 7.1
(`obsEquiv_addMargFace_of_selectedToMarginal`) on `fig_running_obs_ex1a` with `V_s = {0, 1, 2}`. -/
theorem prop7_1_figRunningObsEx1a_witness :
    ∃ (G : SmDG (Fin 4)) (hLift : G.IsLiftable) (V_s : Set (Fin 4))
      (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys),
      V_s ∈ G.selSys.maximalFaces ∧
      (∀ a ∈ V_s, G.parents a ⊆ V_s) ∧
      (∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s) ∧
      (∀ (α : Fin 4 → Type v) [∀ a, Fintype (α a)],
        SmDG.ObsEquiv G (addMargFace G V_s) hLift
          (isLiftable_addMargFace_of_selectedToMarginal G hLift V_s hMargCov) α) := by
  let G := figRunningObsEx1a
  let V_s : Set (Fin 4) := {0, 1, 2}
  have hOrdEmpty : ∀ a b : Fin 4, ¬ G.IsOrdinaryEdge a b := by
    intro a b h
    rw [SmDG.isOrdinaryEdge_iff] at h
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> apply h.2 <;>
      exact ⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1, 2}, .inl rfl, by simp⟩),
        IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, by simp⟩)⟩
  have hLift : G.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
    intro v hv
    cases hv with | single h => exact hOrdEmpty _ _ h | tail _ h => exact hOrdEmpty _ _ h
  have hVs_sel : V_s ∈ G.selSys.maximalFaces := by
    rw [IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1, 2}, .inl rfl, .rfl⟩),
      fun C hC hVC ↦ ?_⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, rfl | rfl, hCD⟩
    · exact Set.empty_subset _
    · exact hCD
    · have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hCD (hVC (by simp [V_s]))
      exact absurd h0 (by decide)
  have hPaSub : ∀ a ∈ V_s, G.parents a ⊆ V_s := by
    intro a _ u hu
    rw [SmDG.mem_parents_iff] at hu
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V_s]
  have hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, by simp⟩)
    · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, by simp⟩)
    · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr (.inl rfl), by simp⟩)
  have hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s := by
    intro V_m hVm ⟨w, hwVs, hwVm⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hVm with rfl | ⟨D, rfl | rfl | rfl, hVD⟩
    · exact False.elim hwVm
    · exact fun x hx ↦ by rcases hVD hx with rfl | rfl <;> simp [V_s]
    · exact fun x hx ↦ by rcases hVD hx with rfl; simp [V_s]
    · have h3 : w = 3 := hVD hwVm; subst h3; exact absurd hwVs (by decide)
  refine ⟨G, hLift, V_s, hMargCov, hVs_sel, hPaSub, hDisj, fun α _ ↦ ?_⟩
  exact obsEquiv_addMargFace_of_selectedToMarginal G hLift V_s hVs_sel hPaSub hMargCov hDisj α

/-! ### 3. Corollary 1 repaired witness (`Fin 2`) -/

/-- Unconditional `Fin 2` joint-hypothesis witness for sharp repaired Corollary 1
(`obsEquiv_removeSelfLoop_of_ancestors_in_district`): `0 → 1`, `1 → 1`, `L = cl({0, 1})`,
`S = cl({1})`. -/
theorem cor1_repaired_fin2_witness :
    ∃ (G : SmDG (Fin 2)) (hLift : G.IsLiftable) (V_m : Set (Fin 2)),
      G.IsSpecialEdge 1 1 ∧
      V_m ∈ G.margSys.nonemptyMaxFaces ∧
      (∀ v ∈ (removeEdge G 1 1).dirGraph.ancestralClosure {1},
        ∀ A ∈ (removeEdge G 1 1).margSys, v ∈ A → A ⊆ V_m) ∧
      (∀ v ∈ (removeEdge G 1 1).dirGraph.ancestralClosure {1},
        ∀ u, ¬ (removeEdge G 1 1).IsSpecialEdge u v) ∧
      (∀ (α : Fin 2 → Type v) [∀ a, Fintype (α a)],
        SmDG.ObsEquiv G (removeEdge G 1 1) hLift (isLiftable_removeEdge G hLift 1 1) α) := by
  let G : SmDG (Fin 2) :=
    { dirGraph := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 1) }
      margSys := IndependenceSystem.ofGenerator {{0, 1}}
      selSys := IndependenceSystem.ofGenerator {{1}} }
  have hSpec : G.IsSpecialEdge 1 1 := G.isSpecialEdge_iff.mpr ⟨.inr ⟨rfl, rfl⟩,
    IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{1}, rfl, .rfl⟩),
    IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, rfl, by simp⟩)⟩
  have hLift : G.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic]
    refine isAcyclic_of_lt fun u v huv ↦ ?_
    rcases (G.isOrdinaryEdge_iff.mp huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · exact absurd hSpec (fun h ↦ (G.isOrdinaryEdge_iff.mp huv).2 ⟨(G.isSpecialEdge_iff.mp h).2.1,
        (G.isSpecialEdge_iff.mp h).2.2⟩)
  have hVm : ({0, 1} : Set (Fin 2)) ∈ G.margSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    exact ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, rfl, .rfl⟩),
      fun C _ _ x _ ↦ by fin_cases x <;> simp⟩, ⟨0, by simp⟩⟩
  have hAncMarg : ∀ v ∈ (removeEdge G 1 1).dirGraph.ancestralClosure {1},
      ∀ A ∈ (removeEdge G 1 1).margSys, v ∈ A → A ⊆ ({0, 1} : Set (Fin 2)) := by
    intro _ _ A hA _ x _; fin_cases x <;> simp
  have hAncSpec : ∀ v ∈ (removeEdge G 1 1).dirGraph.ancestralClosure {1},
      ∀ u, ¬ (removeEdge G 1 1).IsSpecialEdge u v := by
    intro v _ u hsp
    obtain ⟨hGsp, hne⟩ := (removeEdge_isSpecialEdge_iff G 1 1 u v).mp hsp
    rcases (G.isSpecialEdge_iff.mp hGsp).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 : ({0} : Set (Fin 2)) ∈ G.selSys := (G.isSpecialEdge_iff.mp hGsp).2.1
      rcases IndependenceSystem.mem_ofGenerator_iff.mp h0 with h | ⟨_, rfl, hs⟩
      · exact Set.singleton_ne_empty _ h
      · exact absurd (hs rfl : (0 : Fin 2) ∈ ({1} : Set (Fin 2))) (by decide)
    · exact hne ⟨rfl, rfl⟩
  exact ⟨G, hLift, {0, 1}, hSpec, hVm, hAncMarg, hAncSpec, fun α _ ↦
    obsEquiv_removeSelfLoop_of_ancestors_in_district G hLift 1 hSpec {0, 1} hVm
      hAncMarg hAncSpec α⟩

/-! ### 4. Proposition 9 witness (`fig_ex_unshielded` on `Fin 4`) -/

/-- `fig_ex_unshielded` (`smdag_arXiv.tex:1523-1569`): `V = {0,1,2,3}` (`a,b,c,d`), edges
`0 → 2`, `1 → 2`, `2 → 3`, `margSys = cl({0,1})`, `selSys = cl({2,3})`. -/
@[expose] def figExUnshielded : SmDG (Fin 4) where
  dirGraph := { Adj := fun u w ↦ (u = 0 ∧ w = 2) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 3) }
  margSys := IndependenceSystem.ofGenerator {{0, 1}}
  selSys := IndependenceSystem.ofGenerator {{2, 3}}

/-- Unconditional `Fin 4` joint-hypothesis witness for Proposition 9
(`obsEquiv_removeSelFace_of_smDGSplit`) on `fig_ex_unshielded` (`V_s = {2, 3}`). -/
theorem prop9_figExUnshielded_witness :
    ∃ (G : SmDG (Fin 4)) (V_s : Set (Fin 4))
      (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s),
      V_s.Nonempty ∧
      (∀ (α : Fin 4 → Type v) [∀ a, Fintype (α a)],
        SmDG.ObsEquiv G (G.removeSelFace V_s) hLift
          (G.isLiftable_removeSelFace hLift hCond) α) := by
  let G := figExUnshielded
  let V_s : Set (Fin 4) := {2, 3}
  have hOrdLt : ∀ u v : Fin 4, G.dirGraph.Adj u v → u < v := by
    intro u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hLift : G.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic]
    exact isAcyclic_of_lt fun u v huv ↦ hOrdLt u v (G.isOrdinaryEdge_iff.mp huv).1
  have hCond : G.SatisfiesRemoveSelConds V_s := by
    rw [SmDG.satisfiesRemoveSelConds_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [IndependenceSystem.mem_maximalFaces_iff]
      refine ⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2, 3}, rfl, .rfl⟩),
        fun C hC hVC ↦ ?_⟩
      rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨_, rfl, hCD⟩
      · exact Set.empty_subset _
      · exact hCD
    · refine Digraph.Hom.isAcyclic_of_codomain
        ({ toFun := fun x ↦ x.1, map_rel' := fun h ↦ Digraph.induce_adj.mp h } :
          Digraph.Hom (G.dirGraph.induce _) G.dirGraph) (isAcyclic_of_lt hOrdLt)
    · intro u _ v _ huv hpair
      rcases hpair with ⟨w, _, huw, hvw⟩ | ⟨B, hB, huB, hvB⟩
      · have hM01 : ({0, 1} : Set (Fin 4)) ∈ G.margSys :=
          IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, rfl, .rfl⟩)
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hvw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact absurd rfl huv
        · exact .inr (.inr ⟨{0, 1}, hM01, by simp, by simp⟩)
        · exact absurd h (by decide)
        · exact .inr (.inr ⟨{0, 1}, hM01, by simp, by simp⟩)
        · exact absurd rfl huv
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd rfl huv
      · rcases IndependenceSystem.mem_ofGenerator_iff.mp hB with rfl | ⟨_, rfl, hSub⟩
        · exact False.elim huB
        · rcases hSub huB with rfl | rfl <;> rcases hSub hvB with rfl | rfl
          · exact absurd rfl huv
          · exact .inl (.inr (.inr ⟨rfl, rfl⟩))
          · exact .inr (.inl (.inr (.inr ⟨rfl, rfl⟩)))
          · exact absurd rfl huv
    · intro M₁ hM₁ M₂ hM₂ _ _ _
      have hMaxEq : ∀ M ∈ G.margSys.maximalFaces, M = ({0, 1} : Set (Fin 4)) := by
        intro M hM
        rw [IndependenceSystem.mem_maximalFaces_iff] at hM
        have h01 : ({0, 1} : Set (Fin 4)) ∈ G.margSys :=
          IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, rfl, .rfl⟩)
        rcases IndependenceSystem.mem_ofGenerator_iff.mp hM.1 with rfl | ⟨_, rfl, hSub⟩
        · exact absurd (hM.2 h01 (Set.empty_subset _) (by simp : (0 : Fin 4) ∈ _)) (by simp)
        · exact Set.Subset.antisymm hSub (hM.2 h01 hSub)
      rw [hMaxEq M₁ hM₁, hMaxEq M₂ hM₂]
    · intro M hM _ u v hu hv huv
      rcases IndependenceSystem.mem_ofGenerator_iff.mp
        (IndependenceSystem.mem_maximalFaces_iff.mp hM).1 with rfl | ⟨_, rfl, hSub⟩
      · exact False.elim hv
      · rcases hSub hv with rfl | rfl <;>
          rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  exact ⟨G, V_s, hLift, hCond, ⟨2, by simp [V_s]⟩, fun α _ ↦
    obsEquiv_removeSelFace_of_smDGSplit G V_s hLift hCond α⟩

/-! ### 5. Theorem 2 (`sm`-separation and Markov soundness) witness (`Fin 3`) -/

/-- Unconditional `Fin 3` joint-hypothesis witness for Theorem 2
(`isSmSeparated_iff_canGraph_isCapDSeparated` and `SmDG.isSmSeparated_implies_configCondIndep`)
on the collider `0 → 1 ← 2` with `L = cl({0}, {1}, {2})` and `S = cl({0})`: `{0}` and `{2}` are
`sm`-separated given `∅` and conditionally independent under a positive-selection binary model. -/
theorem thm2_smSeparation_fin3_witness :
    ∃ (G : SmDG (Fin 3)) (hLift : G.IsLiftable)
      (P : CausalParam (G.canDAG hLift).toCausalGraph (fun _ ↦ Fin 2))
      (hpos : 0 < smoSelProb P),
      Disjoint ({0} : Set (Fin 3)) {2} ∧ G.IsSmSeparated {0} {2} ∅ ∧
      G.canGraph.IsCapDSeparated {0} {2} ∅ ∧
      ProbabilityTheory.configCondIndep
        (isProbMass_iff_isProbDist.mp (isProbMass_smoDist hpos))
        {0} {2} ∅ := by
  classical
  let G : SmDG (Fin 3) :=
    { dirGraph := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) }
      margSys := IndependenceSystem.ofGenerator {{0}, {1}, {2}}
      selSys := IndependenceSystem.ofGenerator {{0}} }
  have hLift : G.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
    intro v h
    have hstep : ∀ {a b : Fin 3},
        Relation.TransGen ({ Adj := G.IsOrdinaryEdge } : Digraph (Fin 3)).Adj a b →
        (a = 0 ∨ a = 2) ∧ b = 1 := by
      intro a b hab
      induction hab with
      | single h1 =>
        rcases (G.isOrdinaryEdge_iff.mp h1).1 with ⟨h0, h1'⟩ | ⟨h2, h1'⟩
        · exact ⟨.inl h0, h1'⟩
        · exact ⟨.inr h2, h1'⟩
      | tail _ h2 ih =>
        rcases (G.isOrdinaryEdge_iff.mp h2).1 with ⟨h0, _⟩ | ⟨h2', _⟩
        · exact absurd (ih.2.symm.trans h0) (by decide)
        · exact absurd (ih.2.symm.trans h2') (by decide)
    rcases hstep h with ⟨rfl | rfl, h1⟩ <;> exact absurd h1 (by decide)
  have hXY : Disjoint ({0} : Set (Fin 3)) {2} := by simp
  have hFuncDet : G.canGraph.funcDetClosure ∅ = ∅ := by
    rw [← smDG_funcDetClosure_eq_canGraph G ∅]
    ext v
    rw [SmDG.mem_funcDetClosure_iff]
    refine ⟨fun h ↦ ?_, False.elim⟩
    induction h with
    | mem hv => exact hv
    | @det v' hNoM _ =>
      apply hNoM
      rcases fin3_cases v' with rfl | rfl | rfl
      · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0}, .inl rfl, .rfl⟩)
      · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{1}, .inr (.inl rfl), .rfl⟩)
      · exact IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr (.inr rfl), .rfl⟩)
  have hCap : G.canGraph.IsCapDSeparated {0} {2} ∅ := by
    rw [CausalGraph.isCapDSeparated_iff, hFuncDet, Set.image_empty, Set.empty_union,
      Digraph.dSeparated_iff]
    intro a ha b hb p hp
    obtain rfl : a = .vis 0 := by simpa using ha
    obtain rfl : b = .vis 2 := by simpa using hb
    have h1_out : ∀ w : G.canGraph.Vertex, ¬ G.canGraph.graph.Adj (.vis 1) w := by
      intro w hw
      rcases w with c | (sp | A) | (sp | B)
      · rcases (G.isOrdinaryEdge_iff.mp hw).1 with ⟨h10, _⟩ | ⟨h12, _⟩
        · exact absurd h10 (by decide)
        · exact absurd h12 (by decide)
      · exact False.elim hw
      · exact False.elim hw
      · have hsp : G.IsSpecialEdge sp.1.1 sp.1.2 := sp.2
        have he1 : sp.1.1 = 1 := hw.symm
        have h1sel : ({1} : Set (Fin 3)) ∈ G.selSys := he1 ▸ (G.isSpecialEdge_iff.mp hsp).2.1
        rcases IndependenceSystem.mem_ofGenerator_iff.mp h1sel with h0 | ⟨_, rfl, hs⟩
        · exact Set.singleton_ne_empty _ h0
        · exact absurd (hs rfl : (1 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
      · have h1B : (1 : Fin 3) ∈ B.1 := hw
        have hBsel : B.1 ∈ G.selSys := (IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).1
        rcases IndependenceSystem.mem_ofGenerator_iff.mp hBsel with h0 | ⟨_, rfl, hs⟩
        · exact False.elim (show (1 : Fin 3) ∈ (∅ : Set (Fin 3)) from h0 ▸ h1B)
        · exact absurd (hs h1B : (1 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
    obtain ⟨hwa, hpth⟩ := hp.reverse
    generalize p.reverse = q at hwa hpth
    cases q with
    | @cons _ u₁ _ h01 q₁ =>
      rcases h01.2 with h2u | hu2
      · rcases u₁ with c | (sp | A) | (sp | B)
        · rcases (G.isOrdinaryEdge_iff.mp h2u).1 with ⟨h20, _⟩ | ⟨_, rfl⟩
          · exact absurd h20 (by decide)
          · cases q₁ with
            | @cons _ u₂ _ h12 q₂ =>
              have hu2_adj : G.canGraph.graph.Adj u₂ (.vis 1) :=
                h12.2.resolve_left (h1_out u₂)
              have hlen : 0 + 1 <
                  (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 q₂)).length := by
                simp
              have hcol := (hwa.2.2 0 hlen).1
              simp only [Nat.zero_add, SimpleGraph.Walk.getVert_cons_succ,
                SimpleGraph.Walk.getVert_zero] at hcol
              have hcol' := hcol ⟨h2u, hu2_adj⟩
              rw [Digraph.mem_ancestralClosure_iff] at hcol'
              obtain ⟨s, hs, hrt⟩ := hcol'
              rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨w, hw, _⟩
              · rcases hs with ⟨s', hs'⟩; exact absurd hs' (by simp)
              · exact h1_out w hw
        · exact False.elim h2u
        · exact False.elim h2u
        · have hsp : G.IsSpecialEdge sp.1.1 sp.1.2 := sp.2
          have he1 : sp.1.1 = 2 := h2u.symm
          have h2sel : ({2} : Set (Fin 3)) ∈ G.selSys := he1 ▸ (G.isSpecialEdge_iff.mp hsp).2.1
          rcases IndependenceSystem.mem_ofGenerator_iff.mp h2sel with h0 | ⟨_, rfl, hs⟩
          · exact Set.singleton_ne_empty _ h0
          · exact absurd (hs rfl : (2 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
        · have h2B : (2 : Fin 3) ∈ B.1 := h2u
          have hBsel : B.1 ∈ G.selSys := (IndependenceSystem.mem_maximalFaces_iff.mp
            (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).1
          rcases IndependenceSystem.mem_ofGenerator_iff.mp hBsel with h0 | ⟨_, rfl, hs⟩
          · exact False.elim (show (2 : Fin 3) ∈ (∅ : Set (Fin 3)) from h0 ▸ h2B)
          · exact absurd (hs h2B : (2 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
      · rcases u₁ with c | (sp | A) | (sp | B)
        · rcases (G.isOrdinaryEdge_iff.mp hu2).1 with ⟨_, h21⟩ | ⟨_, h21⟩ <;>
            exact absurd h21 (by decide)
        · have hsp : G.IsSpecialEdge sp.1.1 sp.1.2 := sp.2
          have he2 : sp.1.2 = 2 := hu2.symm
          rcases (G.isSpecialEdge_iff.mp hsp).1 with ⟨_, h21⟩ | ⟨_, h21⟩ <;>
            exact absurd (he2.symm.trans h21) (by decide)
        · have h2A : (2 : Fin 3) ∈ A.1 := hu2
          cases q₁ with
          | @cons _ u₂ _ h12 q₂ =>
            have hA_in : ∀ w : G.canGraph.Vertex, ¬ G.canGraph.graph.Adj w (.marg (.inr A)) := by
              intro w hw; rcases w with _ | (_ | _) | _ <;> exact False.elim hw
            have hAu : G.canGraph.graph.Adj (.marg (.inr A)) u₂ :=
              h12.2.resolve_right (hA_in u₂)
            have hu₂_eq : u₂ = .vis 2 := by
              rcases u₂ with d | (sp | A') | (sp | B)
              · have hdA : d ∈ A.1 := hAu
                have hAmarg : A.1 ∈ G.margSys := (IndependenceSystem.mem_maximalFaces_iff.mp
                  (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).1
                rcases IndependenceSystem.mem_ofGenerator_iff.mp hAmarg with
                    h0 | ⟨D, rfl | rfl | rfl, hSub⟩
                · exact False.elim (show (2 : Fin 3) ∈ (∅ : Set (Fin 3)) from h0 ▸ h2A)
                · exact absurd (hSub h2A : (2 : Fin 3) ∈ ({0} : Set (Fin 3))) (by decide)
                · exact absurd (hSub h2A : (2 : Fin 3) ∈ ({1} : Set (Fin 3))) (by decide)
                · obtain rfl : d = 2 := hSub hdA; rfl
              · exact False.elim hAu
              · exact False.elim hAu
              · exact False.elim hAu
              · exact False.elim hAu
            have hnodup := hpth.support_nodup
            have hmem : (CausalVertex.vis 2 : G.canGraph.Vertex) ∈
                (SimpleGraph.Walk.cons h12 q₂).support := by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              exact .inr (hu₂_eq ▸ SimpleGraph.Walk.start_mem_support q₂)
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 hmem
        · exact False.elim hu2
        · exact False.elim hu2
  have hSep : G.IsSmSeparated {0} {2} ∅ :=
    (isSmSeparated_iff_canGraph_isCapDSeparated hLift _ _ _).mpr hCap
  let P : CausalParam (G.canDAG hLift).toCausalGraph (fun _ ↦ Fin 2) :=
    @CausalParam.ofKernels _ (G.canDAG hLift).toCausalGraph (fun _ ↦ Fin 2) _
      (fun _ ↦ ULift (Fin 2)) _ _ (fun _ ↦ ULift (Fin 2)) _ (fun _ ↦ ULift.up 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ unifDist _) (fun _ _ ↦ unifDist _)
      (fun _ _ ↦ isProbDist_unifDist _) (fun _ _ ↦ isProbDist_unifDist _)
  have hpos : 0 < smoSelProb P := by
    rw [smoSelProb_def, tsum_fintype]
    refine Finset.sum_pos' (fun xV _ ↦ smoJointWeight_nonneg P xV) ⟨fun _ ↦ 0,
      Finset.mem_univ _, ?_⟩
    rw [smoJointWeight_def, tsum_fintype]
    refine Finset.sum_pos' (fun xM _ ↦ bayesianJointDist_nonneg P.isCPT _)
      ⟨fun _ ↦ ULift.up 0, Finset.mem_univ _, ?_⟩
    rw [bayesianJointDist_apply]
    refine Finset.prod_pos fun w _ ↦ ?_
    cases w with
    | vis a =>
      rw [P.K_vis_apply, P.mkAssign_vis, nc_ofKernels_visFun]
      dsimp only [P]
      rw [indEq_self]; exact zero_lt_one
    | marg m =>
      dsimp only [P]
      rw [CausalParam.ofKernelsK_marg, unifDist_apply]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    | sel s =>
      dsimp only [P]
      rw [CausalParam.ofKernelsK_sel, unifDist_apply]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨G, hLift, P, hpos, hXY, hSep, hCap,
    SmDG.isSmSeparated_implies_configCondIndep hLift P hpos hXY hSep⟩

end Papers.arxiv_2509_20433
